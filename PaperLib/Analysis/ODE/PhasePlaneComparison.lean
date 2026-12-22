/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NonlinearComparison
public import PaperLib.Analysis.ODE.DampedOscillator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Planar Phase-Plane Comparison, Damped Saddles, and Shifted Harmonic Oscillators

Reusable planar phase-plane ordinary differential equation tools on real intervals for damped
hyperbolic saddles, underdamped shifted harmonic oscillators, phase-angle velocity estimates,
singular elapsed-time bounds, quadratic elliptic integrals, and barrier-graph comparisons:

1. **Damped hyperbolic saddles (`s' = w`, `w' = -ν * w + c * s`)**: roots `ODE.saddlePosRoot` and
   `ODE.saddleNegRoot`, Vieta and quadratic laws, root monotonicity, eigen-coordinates
   `ODE.saddlePosCoord` and `ODE.saddleNegCoord`, exponential evolution, closed forms, the constant
   positivity dichotomy `ODE.saddle_pos_forall_nonneg_iff` with zero time `ODE.saddleZeroTime`, and
   variable-coefficient comparisons `ODE.saddle_var_pos_of_ge` and
   `ODE.saddle_var_exists_zero_of_lt`.
2. **Underdamped shifted harmonic oscillators (`s'' + ν * s' + c * s = 1`)**: reduced frequency
   `ODE.underdampedFreq`, `ODE.shiftedUnderdampedSol`, and `ODE.shiftedUnderdampedVel` built on
   `PaperLib.ODE.dampedModeMotion`, derivatives, uniqueness on `[0, T]` and `ℝ` via
   `PaperLib.ODE.eq_of_hasDerivAt_damped_second_order`, half-period reflection at `π / ω_d`, and
   strict velocity sign and monotonicity on `(0, π / ω_d)` when `w₀ = 0`.
3. **Planar phase-angle monotonicity, singular elapsed-time bounds, and elliptic integrals**:
   `arctan` phase derivatives with uniform speed lower bound `√c₀` and transit bound
   `π / (2 * √c₀)`, singular elapsed-time comparison `T ≤ ∫ u in s(T)..s₀, 1 / √(2 * P u)`, and
   `∫ s in (2 / c - a)..a, 1 / √((a - s) * (c * (a + s) - 2)) = π / √c` via `arcsin`.
4. **Planar barrier-graph comparison and `[Nontrivial]` witnesses**: forward/backward,
   weak/strict barrier comparisons wrapping `ODE.ode_comparison_*`, plus concrete witnesses.

## Main declarations

* `ODE.saddlePosRoot`, `ODE.saddleNegRoot`, `ODE.saddlePosCoord`, `ODE.saddleNegCoord`,
  `ODE.saddleZeroTime`, `ODE.saddle_closed_form`, `ODE.saddle_pos_forall_nonneg_iff`,
  `ODE.saddle_var_pos_of_ge`, `ODE.saddle_var_exists_zero_of_lt`.
* `ODE.underdampedFreq`, `ODE.shiftedUnderdampedSol`, `ODE.shiftedUnderdampedVel`,
  `ODE.hasDerivAt_shiftedUnderdampedSol`, `ODE.hasDerivAt_shiftedUnderdampedVel`,
  `ODE.eq_shiftedUnderdampedSol_on_Icc`, `ODE.eq_shiftedUnderdampedSol_univ`,
  `ODE.shiftedUnderdampedSol_halfPeriod_sub`, `ODE.shiftedUnderdampedVel_halfPeriod`,
  `ODE.shiftedUnderdampedVel_neg_on_Ioo_of_gt`, `ODE.shiftedUnderdampedVel_pos_on_Ioo_of_lt`,
  `ODE.strictAntiOn_shiftedUnderdampedSol_of_gt`, `ODE.strictMonoOn_shiftedUnderdampedSol_of_lt`.
* `ODE.hasDerivAt_arctan_vel_div_pos`, `ODE.hasDerivAt_arctan_scaled_vel_div_pos`,
  `ODE.hasDerivAt_arctan_scaled_pos_div_vel`, `ODE.sqrt_le_deriv_arctan_scaled_pos_div_vel`,
  `ODE.time_le_pi_div_two_sqrt_of_pos_vel`, `ODE.time_le_integral_inv_sqrt_two_mul`,
  `ODE.time_le_integral_zero_inv_sqrt_two_mul`, `ODE.integral_inv_sqrt_quad_elliptic`,
  `ODE.integral_zero_inv_sqrt_quad_elliptic_le`.
* `ODE.planar_barrier_le_of_le`, `ODE.planar_barrier_lt_of_lt`, `ODE.planar_barrier_ge_of_ge`,
  `ODE.planar_barrier_gt_of_gt`, `ODE.planar_barrier_le_of_backward`,
  `ODE.planar_barrier_lt_of_backward`, `ODE.planar_barrier_ge_of_backward`,
  `ODE.planar_barrier_gt_of_backward`.
* `ODE.exists_saddle_threshold_and_zero_witness`, `ODE.shiftedUnderdamped_unit_witness`,
  `ODE.integral_inv_sqrt_two_sub_mul_self`.

## References

* Daria Bolbot, Dimitrios Mitsotakis, Athanasios E. Tzavaras, *Dispersive shocks in
  diffusive-dispersive approximations of elasticity and quantum-hydrodynamics*, arXiv:2301.00197
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology intervalIntegral

namespace ODE

/-! ### 1. Damped Hyperbolic Saddle Systems -/

section HyperbolicSaddle

/-- Positive root `(-ν + √(ν ^ 2 + 4 * c)) / 2` of `λ ^ 2 + ν * λ - c = 0`. -/
def saddlePosRoot (ν c : ℝ) : ℝ := (-ν + √(ν ^ 2 + 4 * c)) / 2

theorem saddlePosRoot_def (ν : ℝ) : saddlePosRoot ν = fun c ↦ (-ν + √(ν ^ 2 + 4 * c)) / 2 := rfl

@[simp, grind =]
theorem saddlePosRoot_apply (ν c : ℝ) : saddlePosRoot ν c = (-ν + √(ν ^ 2 + 4 * c)) / 2 := rfl

/-- Negative root `(-ν - √(ν ^ 2 + 4 * c)) / 2` of `λ ^ 2 + ν * λ - c = 0`. -/
def saddleNegRoot (ν c : ℝ) : ℝ := (-ν - √(ν ^ 2 + 4 * c)) / 2

theorem saddleNegRoot_def (ν : ℝ) : saddleNegRoot ν = fun c ↦ (-ν - √(ν ^ 2 + 4 * c)) / 2 := rfl

@[simp, grind =]
theorem saddleNegRoot_apply (ν c : ℝ) : saddleNegRoot ν c = (-ν - √(ν ^ 2 + 4 * c)) / 2 := rfl

/-- Unstable eigen-coordinate `w - saddleNegRoot ν c * s` of `s' = w`, `w' = -ν * w + c * s`. -/
def saddlePosCoord (ν c s w : ℝ) : ℝ := w - saddleNegRoot ν c * s

theorem saddlePosCoord_def (ν c s : ℝ) :
    saddlePosCoord ν c s = fun w ↦ w - saddleNegRoot ν c * s := rfl

@[simp, grind =]
theorem saddlePosCoord_apply (ν c s w : ℝ) : saddlePosCoord ν c s w = w - saddleNegRoot ν c * s :=
  rfl

/-- Stable eigen-coordinate `w - saddlePosRoot ν c * s` of `s' = w`, `w' = -ν * w + c * s`. -/
def saddleNegCoord (ν c s w : ℝ) : ℝ := w - saddlePosRoot ν c * s

theorem saddleNegCoord_def (ν c s : ℝ) :
    saddleNegCoord ν c s = fun w ↦ w - saddlePosRoot ν c * s := rfl

@[simp, grind =]
theorem saddleNegCoord_apply (ν c s w : ℝ) : saddleNegCoord ν c s w = w - saddlePosRoot ν c * s :=
  rfl

/-- Root gap `λ_+ - λ_- = √(ν ^ 2 + 4 * c)`. -/
theorem saddlePosRoot_sub_saddleNegRoot (ν c : ℝ) :
    saddlePosRoot ν c - saddleNegRoot ν c = √(ν ^ 2 + 4 * c) := by
  simp only [saddlePosRoot_apply, saddleNegRoot_apply]; ring

/-- Eigen-coordinate gap `ξ_+ - ξ_- = √(ν ^ 2 + 4 * c) * s`. -/
theorem saddlePosCoord_sub_saddleNegCoord (ν c s w : ℝ) :
    saddlePosCoord ν c s w - saddleNegCoord ν c s w = √(ν ^ 2 + 4 * c) * s := by
  rw [saddlePosCoord_apply, saddleNegCoord_apply, ← saddlePosRoot_sub_saddleNegRoot]; ring

/-- Vieta sum `λ_+ + λ_- = -ν`. -/
theorem saddlePosRoot_add_saddleNegRoot (ν c : ℝ) :
    saddlePosRoot ν c + saddleNegRoot ν c = -ν := by
  simp only [saddlePosRoot_apply, saddleNegRoot_apply]; ring

/-- Vieta product `λ_+ * λ_- = -c` when `0 ≤ ν ^ 2 + 4 * c`. -/
theorem saddlePosRoot_mul_saddleNegRoot {ν c : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c) :
    saddlePosRoot ν c * saddleNegRoot ν c = -c := by
  simp only [saddlePosRoot_apply, saddleNegRoot_apply]
  nlinarith [Real.sq_sqrt hdisc]

/-- Characteristic quadratic identity for `ODE.saddlePosRoot` when `0 ≤ ν ^ 2 + 4 * c`. -/
theorem saddlePosRoot_sq_add_mul_sub {ν c : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c) :
    saddlePosRoot ν c ^ 2 + ν * saddlePosRoot ν c - c = 0 := by
  simp only [saddlePosRoot_apply]; nlinarith [Real.sq_sqrt hdisc]

/-- Characteristic quadratic identity for `ODE.saddleNegRoot` when `0 ≤ ν ^ 2 + 4 * c`. -/
theorem saddleNegRoot_sq_add_mul_sub {ν c : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c) :
    saddleNegRoot ν c ^ 2 + ν * saddleNegRoot ν c - c = 0 := by
  simp only [saddleNegRoot_apply]; nlinarith [Real.sq_sqrt hdisc]

/-- Strict positivity `0 < saddlePosRoot ν c` for `c > 0`. -/
theorem saddlePosRoot_pos {ν c : ℝ} (hc : 0 < c) : 0 < saddlePosRoot ν c := by
  rw [saddlePosRoot_apply]
  have hlt : ν < √(ν ^ 2 + 4 * c) := by
    rcases le_or_gt 0 ν with _hν | hν
    · exact Real.lt_sqrt_of_sq_lt (by linarith)
    · exact hν.trans_le (Real.sqrt_nonneg _)
  linarith

/-- Strict negativity `saddleNegRoot ν c < 0` for `c > 0`. -/
theorem saddleNegRoot_neg {ν c : ℝ} (hc : 0 < c) : saddleNegRoot ν c < 0 := by
  rw [saddleNegRoot_apply]
  have hlt : -ν < √(ν ^ 2 + 4 * c) := by
    rcases le_or_gt 0 (-ν) with _hν | hν
    · exact Real.lt_sqrt_of_sq_lt (by nlinarith)
    · exact hν.trans_le (Real.sqrt_nonneg _)
  linarith

/-- Strict root ordering `saddleNegRoot ν c < saddlePosRoot ν c` when `0 < c`. -/
theorem saddleNegRoot_lt_saddlePosRoot {ν c : ℝ} (hc : 0 < c) :
    saddleNegRoot ν c < saddlePosRoot ν c :=
  (saddleNegRoot_neg hc).trans (saddlePosRoot_pos hc)

/-- Strict monotonicity of `c ↦ saddlePosRoot ν c` where `0 ≤ ν ^ 2 + 4 * c₁`. -/
theorem saddlePosRoot_strictMono_right {ν c₁ c₂ : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c₁)
    (hc : c₁ < c₂) : saddlePosRoot ν c₁ < saddlePosRoot ν c₂ := by
  simp only [saddlePosRoot_apply]
  linarith [Real.sqrt_lt_sqrt hdisc (by linarith : ν ^ 2 + 4 * c₁ < ν ^ 2 + 4 * c₂)]

/-- Monotonicity of `c ↦ saddlePosRoot ν c` for `0 ≤ ν ^ 2 + 4 * c₁` and `c₁ ≤ c₂`. -/
theorem saddlePosRoot_mono_right {ν c₁ c₂ : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c₁)
    (hc : c₁ ≤ c₂) : saddlePosRoot ν c₁ ≤ saddlePosRoot ν c₂ := by
  rcases hc.eq_or_lt with rfl | hlt; exacts [le_rfl, (saddlePosRoot_strictMono_right hdisc hlt).le]

/-- Strict antitonicity of `c ↦ saddleNegRoot ν c` where `0 ≤ ν ^ 2 + 4 * c₁`. -/
theorem saddleNegRoot_strictAnti_right {ν c₁ c₂ : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c₁)
    (hc : c₁ < c₂) : saddleNegRoot ν c₂ < saddleNegRoot ν c₁ := by
  simp only [saddleNegRoot_apply]
  linarith [Real.sqrt_lt_sqrt hdisc (by linarith : ν ^ 2 + 4 * c₁ < ν ^ 2 + 4 * c₂)]

/-- Antitonicity of `c ↦ saddleNegRoot ν c` for `0 ≤ ν ^ 2 + 4 * c₁` and `c₁ ≤ c₂`. -/
theorem saddleNegRoot_anti_right {ν c₁ c₂ : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c₁)
    (hc : c₁ ≤ c₂) : saddleNegRoot ν c₂ ≤ saddleNegRoot ν c₁ := by
  rcases hc.eq_or_lt with rfl | hlt; exacts [le_rfl, (saddleNegRoot_strictAnti_right hdisc hlt).le]

/-- Strict antitonicity of `ν ↦ saddlePosRoot ν c` for `c > 0` and `ν₁ < ν₂`. -/
theorem saddlePosRoot_strictAnti_left {ν₁ ν₂ c : ℝ} (hc : 0 < c) (hν : ν₁ < ν₂) :
    saddlePosRoot ν₂ c < saddlePosRoot ν₁ c := by
  have hd₁ : 0 < ν₁ ^ 2 + 4 * c := by positivity
  have hd₂ : 0 < ν₂ ^ 2 + 4 * c := by positivity
  have hden₁ : 0 < ν₁ + √(ν₁ ^ 2 + 4 * c) := by
    have h := saddleNegRoot_neg (ν := ν₁) hc; rw [saddleNegRoot_apply] at h; linarith
  have hden₂ : 0 < ν₂ + √(ν₂ ^ 2 + 4 * c) := by
    have h := saddleNegRoot_neg (ν := ν₂) hc; rw [saddleNegRoot_apply] at h; linarith
  have hrat (ν : ℝ) (hd : 0 ≤ ν ^ 2 + 4 * c) (hden : ν + √(ν ^ 2 + 4 * c) ≠ 0) :
      saddlePosRoot ν c = 2 * c / (ν + √(ν ^ 2 + 4 * c)) := by
    rw [saddlePosRoot_apply, eq_div_iff hden]; nlinarith [Real.sq_sqrt hd]
  rw [hrat ν₂ hd₂.le hden₂.ne', hrat ν₁ hd₁.le hden₁.ne']
  refine div_lt_div_of_pos_left (by positivity) hden₁ ?_
  by_contra hle; push Not at hle
  have hsub : √(ν₁ ^ 2 + 4 * c) - √(ν₂ ^ 2 + 4 * c) ≥ ν₂ - ν₁ := by linarith
  have hsum : √(ν₁ ^ 2 + 4 * c) + √(ν₂ ^ 2 + 4 * c) > |ν₁ + ν₂| :=
    (abs_add_le ν₁ ν₂).trans_lt (add_lt_add
      (Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith))
      (Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)))
  have hprod : (√(ν₁ ^ 2 + 4 * c) - √(ν₂ ^ 2 + 4 * c)) *
      (√(ν₁ ^ 2 + 4 * c) + √(ν₂ ^ 2 + 4 * c)) = ν₁ ^ 2 - ν₂ ^ 2 := by
    nlinarith [Real.sq_sqrt hd₁.le, Real.sq_sqrt hd₂.le]
  have h1 : (ν₂ - ν₁) * |ν₁ + ν₂| < ν₁ ^ 2 - ν₂ ^ 2 := by
    rw [← hprod]
    exact (mul_lt_mul_of_pos_left hsum (sub_pos.mpr hν)).trans_le
      (mul_le_mul_of_nonneg_right hsub (by positivity))
  nlinarith [neg_le_abs (ν₁ + ν₂)]

/-- Strict antitonicity of `ν ↦ saddleNegRoot ν c` on `[0, ∞)` for `c > 0`. -/
theorem saddleNegRoot_strictAnti_left {ν₁ ν₂ c : ℝ} (hν₁ : 0 ≤ ν₁) (hc : 0 < c)
    (hν : ν₁ < ν₂) : saddleNegRoot ν₂ c < saddleNegRoot ν₁ c := by
  simp only [saddleNegRoot_apply]
  have hlt : ν₁ ^ 2 + 4 * c < ν₂ ^ 2 + 4 * c := by nlinarith
  linarith [Real.sqrt_lt_sqrt (by positivity : 0 ≤ ν₁ ^ 2 + 4 * c) hlt]

/-- Pointwise derivative of `ODE.saddlePosCoord` along `s' = w`, `w' = -ν * w + c(t) * s`. -/
theorem hasDerivAt_saddlePosCoord_var {ν c₀ : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c₀)
    {c s w : ℝ → ℝ} {t : ℝ} (hs : HasDerivAt s (w t) t)
    (hw : HasDerivAt w (-ν * w t + c t * s t) t) :
    HasDerivAt (fun τ ↦ saddlePosCoord ν c₀ (s τ) (w τ))
      (saddlePosRoot ν c₀ * saddlePosCoord ν c₀ (s t) (w t) + (c t - c₀) * s t) t := by
  have hsum := saddlePosRoot_add_saddleNegRoot ν c₀
  have hmul := saddlePosRoot_mul_saddleNegRoot hdisc
  refine (hw.sub (hs.const_mul (saddleNegRoot ν c₀))).congr_deriv ?_
  rw [saddlePosCoord_apply]
  linear_combination -w t * hsum + s t * hmul

/-- Pointwise derivative of `ODE.saddleNegCoord` along `s' = w`, `w' = -ν * w + c(t) * s`. -/
theorem hasDerivAt_saddleNegCoord_var {ν c₀ : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c₀)
    {c s w : ℝ → ℝ} {t : ℝ} (hs : HasDerivAt s (w t) t)
    (hw : HasDerivAt w (-ν * w t + c t * s t) t) :
    HasDerivAt (fun τ ↦ saddleNegCoord ν c₀ (s τ) (w τ))
      (saddleNegRoot ν c₀ * saddleNegCoord ν c₀ (s t) (w t) + (c t - c₀) * s t) t := by
  have hsum := saddlePosRoot_add_saddleNegRoot ν c₀
  have hmul := saddlePosRoot_mul_saddleNegRoot hdisc
  refine (hw.sub (hs.const_mul (saddlePosRoot ν c₀))).congr_deriv ?_
  rw [saddleNegCoord_apply]
  linear_combination -w t * hsum + s t * hmul

/-- Pointwise derivative of `ODE.saddlePosCoord` for constant-coefficient saddles. -/
theorem hasDerivAt_saddlePosCoord {ν c : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c)
    {s w : ℝ → ℝ} {t : ℝ} (hs : HasDerivAt s (w t) t)
    (hw : HasDerivAt w (-ν * w t + c * s t) t) :
    HasDerivAt (fun τ ↦ saddlePosCoord ν c (s τ) (w τ))
      (saddlePosRoot ν c * saddlePosCoord ν c (s t) (w t)) t := by
  simpa using hasDerivAt_saddlePosCoord_var hdisc (c := fun _ ↦ c) hs hw

/-- Pointwise derivative of `ODE.saddleNegCoord` for constant-coefficient saddles. -/
theorem hasDerivAt_saddleNegCoord {ν c : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c)
    {s w : ℝ → ℝ} {t : ℝ} (hs : HasDerivAt s (w t) t)
    (hw : HasDerivAt w (-ν * w t + c * s t) t) :
    HasDerivAt (fun τ ↦ saddleNegCoord ν c (s τ) (w τ))
      (saddleNegRoot ν c * saddleNegCoord ν c (s t) (w t)) t := by
  simpa using hasDerivAt_saddleNegCoord_var hdisc (c := fun _ ↦ c) hs hw

/-- **Exact exponential evolution of `ODE.saddlePosCoord`.** -/
theorem saddlePosCoord_eq_mul_exp {ν c : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c) {s w : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt s (w t) t) (hw : ∀ t, HasDerivAt w (-ν * w t + c * s t) t) (t : ℝ) :
    saddlePosCoord ν c (s t) (w t) =
      saddlePosCoord ν c (s 0) (w 0) * exp (saddlePosRoot ν c * t) := by
  have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
    (g := fun _ ↦ saddlePosRoot ν c) continuousOn_const
    (P := fun τ ↦ saddlePosCoord ν c (s τ) (w τ))
    (fun τ _ ↦ (hasDerivAt_saddlePosCoord hdisc (hs τ) (hw τ)).hasDerivWithinAt)
    (mem_univ 0) (mem_univ t)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using heq

/-- **Exact exponential evolution of `ODE.saddleNegCoord`.** -/
theorem saddleNegCoord_eq_mul_exp {ν c : ℝ} (hdisc : 0 ≤ ν ^ 2 + 4 * c) {s w : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt s (w t) t) (hw : ∀ t, HasDerivAt w (-ν * w t + c * s t) t) (t : ℝ) :
    saddleNegCoord ν c (s t) (w t) =
      saddleNegCoord ν c (s 0) (w 0) * exp (saddleNegRoot ν c * t) := by
  have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
    (g := fun _ ↦ saddleNegRoot ν c) continuousOn_const
    (P := fun τ ↦ saddleNegCoord ν c (s τ) (w τ))
    (fun τ _ ↦ (hasDerivAt_saddleNegCoord hdisc (hs τ) (hw τ)).hasDerivWithinAt)
    (mem_univ 0) (mem_univ t)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using heq

/-- **Explicit closed-form position and velocity for the constant-coefficient damped saddle.** -/
theorem saddle_closed_form {ν c : ℝ} (hc : 0 < c) {s w : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt s (w t) t) (hw : ∀ t, HasDerivAt w (-ν * w t + c * s t) t) (t : ℝ) :
    s t = (saddlePosCoord ν c (s 0) (w 0) * exp (saddlePosRoot ν c * t) -
        saddleNegCoord ν c (s 0) (w 0) * exp (saddleNegRoot ν c * t)) / √(ν ^ 2 + 4 * c) ∧
      w t = (saddlePosRoot ν c * saddlePosCoord ν c (s 0) (w 0) * exp (saddlePosRoot ν c * t) -
        saddleNegRoot ν c * saddleNegCoord ν c (s 0) (w 0) * exp (saddleNegRoot ν c * t)) /
          √(ν ^ 2 + 4 * c) := by
  have hdisc_pos : 0 < ν ^ 2 + 4 * c := by positivity
  have hsqrt_ne : √(ν ^ 2 + 4 * c) ≠ 0 := (Real.sqrt_pos.mpr hdisc_pos).ne'
  have hpos := saddlePosCoord_eq_mul_exp hdisc_pos.le hs hw t
  have hneg := saddleNegCoord_eq_mul_exp hdisc_pos.le hs hw t
  have hdiff := saddlePosRoot_sub_saddleNegRoot ν c
  constructor
  · rw [← hpos, ← hneg, saddlePosCoord_sub_saddleNegCoord, mul_div_cancel_left₀ _ hsqrt_ne]
  · have h1 : saddlePosRoot ν c * saddlePosCoord ν c (s 0) (w 0) * exp (saddlePosRoot ν c * t) =
        saddlePosRoot ν c * saddlePosCoord ν c (s t) (w t) := by rw [mul_assoc, ← hpos]
    have h2 : saddleNegRoot ν c * saddleNegCoord ν c (s 0) (w 0) * exp (saddleNegRoot ν c * t) =
        saddleNegRoot ν c * saddleNegCoord ν c (s t) (w t) := by rw [mul_assoc, ← hneg]
    rw [h1, h2, eq_div_iff hsqrt_ne]
    have halg : saddlePosRoot ν c * saddlePosCoord ν c (s t) (w t) -
        saddleNegRoot ν c * saddleNegCoord ν c (s t) (w t) =
        w t * (saddlePosRoot ν c - saddleNegRoot ν c) := by
      rw [saddlePosCoord_apply, saddleNegCoord_apply]; ring
    rw [halg, hdiff]

/-- Explicit finite-time zero `log ((w₀ - λ_+ s₀) / (w₀ - λ_- s₀)) / √(ν^2 + 4c)` of the
constant-coefficient damped saddle in the super-critical regime `w₀ < λ_- * s₀`. -/
def saddleZeroTime (ν c s₀ w₀ : ℝ) : ℝ :=
  Real.log (saddleNegCoord ν c s₀ w₀ / saddlePosCoord ν c s₀ w₀) / √(ν ^ 2 + 4 * c)

theorem saddleZeroTime_def (ν c s₀ : ℝ) :
    saddleZeroTime ν c s₀ = fun w₀ ↦
      Real.log (saddleNegCoord ν c s₀ w₀ / saddlePosCoord ν c s₀ w₀) / √(ν ^ 2 + 4 * c) := rfl

@[simp, grind =]
theorem saddleZeroTime_apply (ν c s₀ w₀ : ℝ) :
    saddleZeroTime ν c s₀ w₀ =
      Real.log (saddleNegCoord ν c s₀ w₀ / saddlePosCoord ν c s₀ w₀) / √(ν ^ 2 + 4 * c) := rfl

/-- When `c > 0`, `s₀ > 0`, and `w₀ < saddleNegRoot ν c * s₀`, `saddleZeroTime ν c s₀ w₀ > 0`
is the unique positive root of the constant-coefficient saddle trajectory `s(t)`. -/
theorem saddleZeroTime_pos_and_eq_zero {ν c : ℝ} (hc : 0 < c) {s w : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt s (w t) t) (hw : ∀ t, HasDerivAt w (-ν * w t + c * s t) t)
    (hs₀ : 0 < s 0) (hw₀ : w 0 < saddleNegRoot ν c * s 0) :
    0 < saddleZeroTime ν c (s 0) (w 0) ∧
      s (saddleZeroTime ν c (s 0) (w 0)) = 0 ∧
      ∀ t ∈ Ico 0 (saddleZeroTime ν c (s 0) (w 0)), 0 < s t := by
  have hdisc_pos : 0 < ν ^ 2 + 4 * c := by positivity
  have hsqrt_pos : 0 < √(ν ^ 2 + 4 * c) := Real.sqrt_pos.mpr hdisc_pos
  set ξp := saddlePosCoord ν c (s 0) (w 0)
  set ξn := saddleNegCoord ν c (s 0) (w 0)
  have hξp_neg : ξp < 0 := by simp only [ξp, saddlePosCoord_apply]; linarith
  have hξdiff : ξp - ξn = √(ν ^ 2 + 4 * c) * s 0 :=
    saddlePosCoord_sub_saddleNegCoord ν c (s 0) (w 0)
  have hξn_lt : ξn < ξp := by nlinarith
  have hquot_gt : 1 < ξn / ξp := (one_lt_div_of_neg hξp_neg).mpr hξn_lt
  have hquot_pos : 0 < ξn / ξp := zero_lt_one.trans hquot_gt
  set tStar := saddleZeroTime ν c (s 0) (w 0)
  have htStar_pos : 0 < tStar := div_pos (Real.log_pos hquot_gt) hsqrt_pos
  have hdiff_t (t : ℝ) :
      (saddlePosRoot ν c - saddleNegRoot ν c) * t = √(ν ^ 2 + 4 * c) * t := by
    rw [saddlePosRoot_sub_saddleNegRoot]
  refine ⟨htStar_pos, ?_, fun t ht ↦ ?_⟩
  · rw [(saddle_closed_form hc hs hw tStar).1]
    have hexp_diff : exp ((saddlePosRoot ν c - saddleNegRoot ν c) * tStar) = ξn / ξp := by
      rw [hdiff_t, show √(ν ^ 2 + 4 * c) * tStar = Real.log (ξn / ξp) by
        simp only [tStar, saddleZeroTime_apply, ξp, ξn]; exact mul_div_cancel₀ _ hsqrt_pos.ne']
      exact Real.exp_log hquot_pos
    have hrel : ξp * exp (saddlePosRoot ν c * tStar) =
        ξn * exp (saddleNegRoot ν c * tStar) := by
      have h1 : exp (saddlePosRoot ν c * tStar) =
          (ξn / ξp) * exp (saddleNegRoot ν c * tStar) := by
        rw [← hexp_diff, ← Real.exp_add]; congr 1; ring
      rw [h1, ← mul_assoc, mul_div_cancel₀ _ hξp_neg.ne]
    change (ξp * exp (saddlePosRoot ν c * tStar) -
      ξn * exp (saddleNegRoot ν c * tStar)) / √(ν ^ 2 + 4 * c) = 0
    rw [hrel, sub_self, zero_div]
  · rw [(saddle_closed_form hc hs hw t).1]
    refine div_pos ?_ hsqrt_pos
    have hlt_log : (saddlePosRoot ν c - saddleNegRoot ν c) * t < Real.log (ξn / ξp) := by
      rw [hdiff_t]
      simpa only [tStar, saddleZeroTime_apply, ξp, ξn, mul_div_cancel₀ _ hsqrt_pos.ne'] using
        mul_lt_mul_of_pos_left ht.2 hsqrt_pos
    have hexp_lt : exp ((saddlePosRoot ν c - saddleNegRoot ν c) * t) < ξn / ξp := by
      rw [← Real.exp_log hquot_pos]; exact Real.exp_lt_exp.mpr hlt_log
    have hmul_lt : ξn < ξp * exp ((saddlePosRoot ν c - saddleNegRoot ν c) * t) := by
      have h := mul_lt_mul_of_neg_left hexp_lt hξp_neg
      rwa [mul_div_cancel₀ _ hξp_neg.ne] at h
    have hpos_diff : 0 < (ξp * exp ((saddlePosRoot ν c - saddleNegRoot ν c) * t) - ξn) *
        exp (saddleNegRoot ν c * t) := mul_pos (sub_pos.mpr hmul_lt) (exp_pos _)
    have hexp_sum : exp ((saddlePosRoot ν c - saddleNegRoot ν c) * t) *
        exp (saddleNegRoot ν c * t) = exp (saddlePosRoot ν c * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rwa [sub_mul, mul_assoc, hexp_sum] at hpos_diff

/-- **Sharp constant-coefficient damped saddle positivity dichotomy.**
For `c > 0` and `s(0) > 0`, a global solution of `s' = w`, `w' = -ν * w + c * s` satisfies
`s(t) > 0` for all `t ≥ 0` if and only if `w(0) ≥ saddleNegRoot ν c * s(0)`. -/
theorem saddle_pos_forall_nonneg_iff {ν c : ℝ} (hc : 0 < c) {s w : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt s (w t) t) (hw : ∀ t, HasDerivAt w (-ν * w t + c * s t) t)
    (hs₀ : 0 < s 0) :
    (∀ t ≥ 0, 0 < s t) ↔ saddleNegRoot ν c * s 0 ≤ w 0 := by
  constructor
  · intro hall; by_contra hlt; push Not at hlt
    obtain ⟨htStar_pos, hzero, -⟩ := saddleZeroTime_pos_and_eq_zero hc hs hw hs₀ hlt
    exact (hall _ htStar_pos.le).ne' hzero
  · intro hge t ht
    have hdisc_pos : 0 < ν ^ 2 + 4 * c := by positivity
    rw [(saddle_closed_form hc hs hw t).1]
    refine div_pos ?_ (Real.sqrt_pos.mpr hdisc_pos)
    have hξp_nonneg : 0 ≤ saddlePosCoord ν c (s 0) (w 0) := by
      simp only [saddlePosCoord_apply]; linarith
    have hexp_le : exp (saddleNegRoot ν c * t) ≤ exp (saddlePosRoot ν c * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (saddleNegRoot_lt_saddlePosRoot hc).le ht)
    calc 0 < √(ν ^ 2 + 4 * c) * s 0 * exp (saddleNegRoot ν c * t) := by positivity
      _ = (saddlePosCoord ν c (s 0) (w 0) - saddleNegCoord ν c (s 0) (w 0)) *
            exp (saddleNegRoot ν c * t) := by rw [saddlePosCoord_sub_saddleNegCoord]
      _ ≤ saddlePosCoord ν c (s 0) (w 0) * exp (saddlePosRoot ν c * t) -
            saddleNegCoord ν c (s 0) (w 0) * exp (saddleNegRoot ν c * t) := by
          nlinarith [mul_le_mul_of_nonneg_left hexp_le hξp_nonneg]

/-- **Variable-coefficient saddle sub-critical comparison (super-solution barrier).**
Along `s' = w`, `w' = -ν * w + c(t) * s` on `[0, T]` with `0 < c_min ≤ c(t)`, if `s(0) > 0`
and `w(0) ≥ saddleNegRoot ν c_min * s(0)`, then `s(t) ≥ s(0) * exp (saddleNegRoot ν c_min * t) > 0`
and `w(t) ≥ saddleNegRoot ν c_min * s(t)` for all `t ∈ [0, T]`. -/
theorem saddle_var_pos_of_ge {ν c_min T : ℝ} (hc_min : 0 < c_min)
    {c s w : ℝ → ℝ} (hs_cont : ContinuousOn s (Icc 0 T)) (hw_cont : ContinuousOn w (Icc 0 T))
    (hs : ∀ t ∈ Ioo 0 T, HasDerivAt s (w t) t)
    (hw : ∀ t ∈ Ioo 0 T, HasDerivAt w (-ν * w t + c t * s t) t)
    (hc_lo : ∀ t ∈ Ioo 0 T, c_min ≤ c t)
    (hs₀ : 0 < s 0) (hw₀ : saddleNegRoot ν c_min * s 0 ≤ w 0) :
    ∀ t ∈ Icc 0 T, s 0 * exp (saddleNegRoot ν c_min * t) ≤ s t ∧
      0 < s t ∧ saddleNegRoot ν c_min * s t ≤ w t := by
  have hdisc : 0 ≤ ν ^ 2 + 4 * c_min := by positivity
  have hstep : ∀ τ ∈ Icc 0 T, (∀ r ∈ Ioo 0 τ, 0 ≤ s r) →
      s 0 * exp (saddleNegRoot ν c_min * τ) ≤ s τ ∧
        saddleNegRoot ν c_min * s τ ≤ w τ := by
    intro τ hτ hs_nn
    have hsub_cc : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
    have hsub_oo : Ioo 0 τ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hτ.2
    let ξ : ℝ → ℝ := fun r ↦ saddlePosCoord ν c_min (s r) (w r)
    have hξ_cont : ContinuousOn ξ (Icc 0 τ) :=
      (hw_cont.mono hsub_cc).sub (continuousOn_const.mul (hs_cont.mono hsub_cc))
    have hξ_ge : ∀ r ∈ Icc 0 τ, 0 ≤ ξ r := fun r hr ↦ by
      have hsub_r : Ioo 0 r ⊆ Ioo 0 τ := Ioo_subset_Ioo_right hr.2
      have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hr.1
        (f := ξ) (f' := fun u ↦ saddlePosRoot ν c_min * ξ u + (c u - c_min) * s u)
        (q := fun _ ↦ -saddlePosRoot ν c_min)
        (hξ_cont.mono (Icc_subset_Icc_right hr.2)) continuousOn_const intervalIntegrable_const
        (fun u hu ↦ hasDerivAt_saddlePosCoord_var hdisc
          (hs u (hsub_oo (hsub_r hu))) (hw u (hsub_oo (hsub_r hu))))
        (fun u hu ↦ by nlinarith [hc_lo u (hsub_oo (hsub_r hu)), hs_nn u (hsub_r hu)])
      exact (mul_nonneg (by simp only [ξ, saddlePosCoord_apply]; linarith) (exp_pos _).le).trans
        hcomp
    have hs_comp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hτ.1
      (f := s) (f' := w) (q := fun _ ↦ -saddleNegRoot ν c_min)
      (hs_cont.mono hsub_cc) continuousOn_const intervalIntegrable_const
      (fun u hu ↦ hs u (hsub_oo hu))
      (fun u hu ↦ by
        have hξu := hξ_ge u (Ioo_subset_Icc_self hu)
        simp only [ξ, saddlePosCoord_apply] at hξu; linarith)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      show -(τ * -saddleNegRoot ν c_min) = saddleNegRoot ν c_min * τ by ring] at hs_comp
    have hξτ := hξ_ge τ ⟨hτ.1, le_rfl⟩
    simp only [ξ, saddlePosCoord_apply] at hξτ
    exact ⟨hs_comp, by linarith⟩
  have hs_pos_all : ∀ t ∈ Icc 0 T, 0 < s t := by
    by_contra hnot; push Not at hnot
    let Z : Set ℝ := Icc 0 T ∩ s ⁻¹' Iic 0
    have hZ_closed : IsClosed Z := hs_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZ_ne : Z.Nonempty := by obtain ⟨t, ht, hle⟩ := hnot; exact ⟨t, ht, hle⟩
    have hZ_bdd : BddBelow Z := ⟨0, fun _ hz ↦ hz.1.1⟩
    let t₁ : ℝ := sInf Z
    have ht₁_mem : t₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have hpos_before : ∀ r ∈ Ioo 0 t₁, 0 ≤ s r := fun r hr ↦ by
      by_contra hneg; push Not at hneg
      exact hr.2.not_ge (csInf_le hZ_bdd ⟨⟨hr.1.le, hr.2.le.trans ht₁_mem.1.2⟩, hneg.le⟩)
    exact ((mul_pos hs₀ (exp_pos _)).trans_le (hstep t₁ ht₁_mem.1 hpos_before).1).not_ge ht₁_mem.2
  intro t ht
  obtain ⟨h1, h2⟩ := hstep t ht (fun r hr ↦ (hs_pos_all r ⟨hr.1.le, hr.2.le.trans ht.2⟩).le)
  exact ⟨h1, hs_pos_all t ht, h2⟩

/-- **Variable-coefficient saddle super-critical finite-time zero (sub-solution barrier).**
For `s' = w`, `w' = -ν * w + c(t) * s` on `[0, ∞)` with `0 < c_min ≤ c(t) ≤ c_max`, if `s(0) > 0`
and `w(0) < saddleNegRoot ν c_max * s(0)`, there exists `t_* > 0` with `s(t_*) = 0`. -/
theorem saddle_var_exists_zero_of_lt {ν c_min c_max : ℝ} (hc_min : 0 < c_min)
    (hc_le : c_min ≤ c_max) {c s w : ℝ → ℝ}
    (hs : ∀ t ≥ 0, HasDerivAt s (w t) t)
    (hw : ∀ t ≥ 0, HasDerivAt w (-ν * w t + c t * s t) t)
    (hc_bounds : ∀ t ≥ 0, c_min ≤ c t ∧ c t ≤ c_max)
    (hs₀ : 0 < s 0) (hw₀ : w 0 < saddleNegRoot ν c_max * s 0) :
    ∃ tStar > 0, s tStar = 0 := by
  have hc_max : 0 < c_max := hc_min.trans_le hc_le
  have hdisc_min : 0 ≤ ν ^ 2 + 4 * c_min := by positivity
  have hdisc_max : 0 ≤ ν ^ 2 + 4 * c_max := by positivity
  have hs_cont : ContinuousOn s (Ici 0) := fun t ht ↦ (hs t ht).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (Ici 0) := fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt
  by_contra hno_zero; push Not at hno_zero
  have hs_pos : ∀ t ≥ 0, 0 < s t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos; · exact hs₀
    by_contra hle; push Not at hle
    obtain ⟨τ, hτ, hsτ⟩ := intermediate_value_Icc' ht_pos.le
      (hs_cont.mono Icc_subset_Ici_self) ⟨hle, hs₀.le⟩
    exact hno_zero τ (by rcases hτ.1.eq_or_lt with rfl | hgt <;> linarith) hsτ
  let ξp : ℝ → ℝ := fun t ↦ saddlePosCoord ν c_max (s t) (w t)
  let ξn : ℝ → ℝ := fun t ↦ saddleNegCoord ν c_min (s t) (w t)
  have hξp_bound : ∀ t ≥ 0, ξp t ≤ ξp 0 * exp (saddlePosRoot ν c_max * t) := fun t ht ↦ by
    have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht (f := ξp)
      (f' := fun u ↦ saddlePosRoot ν c_max * ξp u + (c u - c_max) * s u)
      (q := fun _ ↦ saddlePosRoot ν c_max)
      ((hw_cont.sub (continuousOn_const.mul hs_cont)).mono Icc_subset_Ici_self)
      continuousOn_const intervalIntegrable_const
      (fun u hu ↦ hasDerivAt_saddlePosCoord_var hdisc_max (hs u hu.1.le) (hw u hu.1.le))
      (fun u hu ↦ by nlinarith [(hc_bounds u hu.1.le).2, hs_pos u hu.1.le])
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hcomp
  have hξn_bound : ∀ t ≥ 0, ξn 0 * exp (saddleNegRoot ν c_min * t) ≤ ξn t := fun t ht ↦ by
    have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht (f := ξn)
      (f' := fun u ↦ saddleNegRoot ν c_min * ξn u + (c u - c_min) * s u)
      (q := fun _ ↦ -saddleNegRoot ν c_min)
      ((hw_cont.sub (continuousOn_const.mul hs_cont)).mono Icc_subset_Ici_self)
      continuousOn_const intervalIntegrable_const
      (fun u hu ↦ hasDerivAt_saddleNegCoord_var hdisc_min (hs u hu.1.le) (hw u hu.1.le))
      (fun u hu ↦ by nlinarith [(hc_bounds u hu.1.le).1, hs_pos u hu.1.le])
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      show -(t * -saddleNegRoot ν c_min) = saddleNegRoot ν c_min * t by ring] at hcomp
  have hξp0_neg : ξp 0 < 0 := by simp only [ξp, saddlePosCoord_apply]; linarith
  have hlam_pos : 0 < saddlePosRoot ν c_max := saddlePosRoot_pos hc_max
  have hlam_neg : saddleNegRoot ν c_min < 0 := saddleNegRoot_neg hc_min
  have hgap_pos : 0 < saddlePosRoot ν c_min - saddleNegRoot ν c_max :=
    sub_pos.mpr ((saddleNegRoot_neg hc_max).trans (saddlePosRoot_pos hc_min))
  let M : ℝ := (|ξn 0| + 1) / (-ξp 0)
  let T : ℝ := max 1 (M / saddlePosRoot ν c_max)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_T : M < exp (saddlePosRoot ν c_max * T) := by
    have h1 : M ≤ saddlePosRoot ν c_max * T := by
      have h := mul_le_mul_of_nonneg_left (le_max_right 1 (M / saddlePosRoot ν c_max)) hlam_pos.le
      rwa [mul_div_cancel₀ _ hlam_pos.ne'] at h
    exact h1.trans_lt (lt_of_lt_of_le (lt_add_one _) (Real.add_one_le_exp _))
  have hupper_T : ξp 0 * exp (saddlePosRoot ν c_max * T) < -(|ξn 0| + 1) := by
    have h := mul_lt_mul_of_neg_left hexp_T hξp0_neg
    rwa [show ξp 0 * M = -(|ξn 0| + 1) by simp only [M]; field_simp [hξp0_neg.ne]] at h
  have hlower_T : -|ξn 0| ≤ ξn 0 * exp (saddleNegRoot ν c_min * T) := by
    have hexp_le_one : exp (saddleNegRoot ν c_min * T) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlam_neg.le hT_pos.le)
    rcases le_or_gt 0 (ξn 0) with h0 | h0
    · exact (neg_nonpos.mpr (abs_nonneg _)).trans (mul_nonneg h0 (exp_pos _).le)
    · rw [abs_of_neg h0, neg_neg]; nlinarith [exp_pos (saddleNegRoot ν c_min * T)]
  have hs_id : (saddlePosRoot ν c_min - saddleNegRoot ν c_max) * s T = ξp T - ξn T := by
    simp only [ξp, ξn, saddlePosCoord_apply, saddleNegCoord_apply]; ring
  have hcontra : (saddlePosRoot ν c_min - saddleNegRoot ν c_max) * s T < 0 := by
    rw [hs_id]; linarith [hξp_bound T hT_pos.le, hξn_bound T hT_pos.le]
  exact hcontra.not_ge (mul_nonneg hgap_pos.le (hs_pos T hT_pos.le).le)

end HyperbolicSaddle

/-! ### 2. Underdamped Shifted Harmonic Oscillators -/

section ShiftedUnderdamped

/-- Reduced angular frequency `√(c - ν ^ 2 / 4)` of `s'' + ν * s' + c * s = 1`. -/
def underdampedFreq (ν c : ℝ) : ℝ := √(c - ν ^ 2 / 4)

theorem underdampedFreq_def (ν : ℝ) : underdampedFreq ν = fun c ↦ √(c - ν ^ 2 / 4) := rfl

@[simp, grind =]
theorem underdampedFreq_apply (ν c : ℝ) : underdampedFreq ν c = √(c - ν ^ 2 / 4) := rfl

/-- Strict positivity `0 < underdampedFreq ν c` for `0 ≤ ν < 2 * √c`. -/
theorem underdampedFreq_pos {ν c : ℝ} (hν_nonneg : 0 ≤ ν) (hν_lt : ν < 2 * √c) :
    0 < underdampedFreq ν c := by
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle; linarith [Real.sqrt_eq_zero_of_nonpos hle]
  have h := mul_lt_mul' hν_lt.le hν_lt hν_nonneg (by positivity)
  have hcsq : (2 * √c) * (2 * √c) = 4 * c := by
    calc (2 * √c) * (2 * √c) = 4 * √c ^ 2 := by ring
      _ = 4 * c := by rw [Real.sq_sqrt hc_pos.le]
  rw [underdampedFreq_apply]; exact Real.sqrt_pos.mpr (by nlinarith)

/-- Position `1 / c + PaperLib.ODE.dampedModeMotion (ν / 2) √c (s₀ - 1 / c) w₀ t` solving
`s'' + ν * s' + c * s = 1` with initial state `(s₀, w₀)`. -/
def shiftedUnderdampedSol (ν c s₀ w₀ t : ℝ) : ℝ :=
  1 / c + PaperLib.ODE.dampedModeMotion (ν / 2) √c (s₀ - 1 / c) w₀ t

theorem shiftedUnderdampedSol_def (ν c s₀ w₀ : ℝ) :
    shiftedUnderdampedSol ν c s₀ w₀ =
      fun t ↦ 1 / c + PaperLib.ODE.dampedModeMotion (ν / 2) √c (s₀ - 1 / c) w₀ t := rfl

@[simp, grind =]
theorem shiftedUnderdampedSol_apply (ν c s₀ w₀ t : ℝ) :
    shiftedUnderdampedSol ν c s₀ w₀ t =
      1 / c + PaperLib.ODE.dampedModeMotion (ν / 2) √c (s₀ - 1 / c) w₀ t := rfl

/-- Velocity `PaperLib.ODE.dampedModeMotion (ν / 2) √c w₀ (-ν * w₀ - c * (s₀ - 1 / c)) t` of
`ODE.shiftedUnderdampedSol`. -/
def shiftedUnderdampedVel (ν c s₀ w₀ t : ℝ) : ℝ :=
  PaperLib.ODE.dampedModeMotion (ν / 2) √c w₀ (-ν * w₀ - c * (s₀ - 1 / c)) t

theorem shiftedUnderdampedVel_def (ν c s₀ w₀ : ℝ) :
    shiftedUnderdampedVel ν c s₀ w₀ =
      fun t ↦ PaperLib.ODE.dampedModeMotion (ν / 2) √c w₀ (-ν * w₀ - c * (s₀ - 1 / c)) t := rfl

@[simp, grind =]
theorem shiftedUnderdampedVel_apply (ν c s₀ w₀ t : ℝ) :
    shiftedUnderdampedVel ν c s₀ w₀ t =
      PaperLib.ODE.dampedModeMotion (ν / 2) √c w₀ (-ν * w₀ - c * (s₀ - 1 / c)) t := rfl

@[grind =]
theorem shiftedUnderdampedSol_zero (ν c s₀ w₀ : ℝ) : shiftedUnderdampedSol ν c s₀ w₀ 0 = s₀ := by
  simp [shiftedUnderdampedSol_apply]

@[grind =]
theorem shiftedUnderdampedVel_zero (ν c s₀ w₀ : ℝ) : shiftedUnderdampedVel ν c s₀ w₀ 0 = w₀ := by
  simp [shiftedUnderdampedVel_apply]

/-- Pointwise time derivative of `ODE.shiftedUnderdampedSol` for `c ≥ 0`. -/
theorem hasDerivAt_shiftedUnderdampedSol {ν c : ℝ} (hc : 0 ≤ c) (s₀ w₀ t : ℝ) :
    HasDerivAt (shiftedUnderdampedSol ν c s₀ w₀) (shiftedUnderdampedVel ν c s₀ w₀ t) t := by
  rw [shiftedUnderdampedSol_def]
  refine ((PaperLib.ODE.hasDerivAt_dampedModeMotion (ν / 2) √c (s₀ - 1 / c) w₀ t).const_add
    (1 / c)).congr_deriv ?_
  rw [shiftedUnderdampedVel_apply]
  refine congrArg (fun x ↦ PaperLib.ODE.dampedModeMotion (ν / 2) √c w₀ x t) ?_
  rw [smul_eq_mul, smul_eq_mul, Real.sq_sqrt hc]
  ring

/-- Pointwise time derivative of `ODE.shiftedUnderdampedVel` for `c > 0`. -/
theorem hasDerivAt_shiftedUnderdampedVel {ν c : ℝ} (hc : 0 < c) (s₀ w₀ t : ℝ) :
    HasDerivAt (shiftedUnderdampedVel ν c s₀ w₀)
      (-ν * shiftedUnderdampedVel ν c s₀ w₀ t -
        c * shiftedUnderdampedSol ν c s₀ w₀ t + 1) t := by
  rw [shiftedUnderdampedVel_def]
  have hd := PaperLib.ODE.hasDerivAt_dampedModeMotion_second (ν / 2) √c (s₀ - 1 / c) w₀ t
  have hinit : -(2 * (ν / 2)) • w₀ - (√c ^ 2) • (s₀ - 1 / c) = -ν * w₀ - c * (s₀ - 1 / c) := by
    rw [smul_eq_mul, smul_eq_mul, Real.sq_sqrt hc.le]; ring
  rw [hinit] at hd
  refine hd.congr_deriv ?_
  simp only [shiftedUnderdampedSol_apply, smul_eq_mul, Real.sq_sqrt hc.le]
  field_simp [hc.ne']
  ring

/-- **Global Cauchy uniqueness for `s'' + ν * s' + c * s = 1` on `ℝ`** via
`PaperLib.ODE.eq_of_hasDerivAt_damped_second_order`. -/
theorem eq_shiftedUnderdampedSol_univ {ν c : ℝ} (hc : 0 < c) {s w : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt s (w t) t)
    (hw : ∀ t, HasDerivAt w (-ν * w t - c * s t + 1) t) :
    (∀ t, s t = shiftedUnderdampedSol ν c (s 0) (w 0) t) ∧
      (∀ t, w t = shiftedUnderdampedVel ν c (s 0) (w 0) t) := by
  let D : ℝ →L[ℝ] ℝ := ν • ContinuousLinearMap.id ℝ ℝ
  let A : ℝ →L[ℝ] ℝ := (-c) • ContinuousLinearMap.id ℝ ℝ
  let u : ℝ → ℝ := fun t ↦ s t - 1 / c
  let u2 : ℝ → ℝ := fun t ↦ shiftedUnderdampedSol ν c (s 0) (w 0) t - 1 / c
  let w2 : ℝ → ℝ := shiftedUnderdampedVel ν c (s 0) (w 0)
  have hAD (p q : ℝ) : -ν * q - c * (p + 1 / c) + 1 = A p - D q := by
    simp only [A, D, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    field_simp [hc.ne']; ring
  have heq := PaperLib.ODE.eq_of_hasDerivAt_damped_second_order (D := D) (A := A)
    (u := u) (u' := w) (w := u2) (w' := w2)
    (fun t ↦ (hs t).sub_const (1 / c))
    (fun t ↦ (hw t).congr_deriv (by simpa only [u, sub_add_cancel] using hAD (u t) (w t)))
    (fun t ↦ (hasDerivAt_shiftedUnderdampedSol hc.le (s 0) (w 0) t).sub_const (1 / c))
    (fun t ↦ (hasDerivAt_shiftedUnderdampedVel hc (s 0) (w 0) t).congr_deriv
      (by simpa only [u2, w2, sub_add_cancel] using hAD (u2 t) (w2 t)))
    (t₀ := 0) (by simp [u, u2]) (by simp [w2])
  exact ⟨fun t ↦ by have ht := congrFun heq.1 t; simp only [u, u2] at ht; linarith,
    fun t ↦ congrFun heq.2 t⟩

/-- **Compact-interval Cauchy uniqueness on `[0, T]` for `s'' + ν * s' + c * s = 1`.** -/
theorem eq_shiftedUnderdampedSol_on_Icc {ν c T : ℝ} (hc : 0 < c) {s w : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Icc 0 T)) (hw_cont : ContinuousOn w (Icc 0 T))
    (hs : ∀ t ∈ Ico 0 T, HasDerivWithinAt s (w t) (Ici t) t)
    (hw : ∀ t ∈ Ico 0 T, HasDerivWithinAt w (-ν * w t - c * s t + 1) (Ici t) t) :
    ∀ t ∈ Icc 0 T, s t = shiftedUnderdampedSol ν c (s 0) (w 0) t ∧
      w t = shiftedUnderdampedVel ν c (s 0) (w 0) t := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-c) • ContinuousLinearMap.fst ℝ ℝ ℝ - ν • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p ↦ L p + (0, 1)
  have hv_lip : ∀ t ∈ Ico 0 T, LipschitzOnWith ‖L‖₊ (v t) univ := fun _ _ ↦
    LipschitzWith.lipschitzOnWith fun p q ↦ by
      simpa only [v, edist_add_right] using L.lipschitzWith p q
  let sSol := shiftedUnderdampedSol ν c (s 0) (w 0)
  let wSol := shiftedUnderdampedVel ν c (s 0) (w 0)
  have hsSol_d (t : ℝ) : HasDerivAt sSol (wSol t) t :=
    hasDerivAt_shiftedUnderdampedSol hc.le (s 0) (w 0) t
  have hwSol_d (t : ℝ) : HasDerivAt wSol (-ν * wSol t - c * sSol t + 1) t :=
    hasDerivAt_shiftedUnderdampedVel hc (s 0) (w 0) t
  have hsSol_c : Continuous sSol :=
    continuous_iff_continuousAt.mpr fun t ↦ (hsSol_d t).continuousAt
  have hwSol_c : Continuous wSol :=
    continuous_iff_continuousAt.mpr fun t ↦ (hwSol_d t).continuousAt
  have hv_eq (r p q : ℝ) : v r (p, q) = (q, -ν * q - c * p + 1) := by
    ext <;> simp [v, L]; ring
  have h1 : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun r ↦ (s r, w r)) (v t (s t, w t)) (Ici t) t :=
    fun t ht ↦ by rw [hv_eq t]; exact HasDerivWithinAt.prodMk (hs t ht) (hw t ht)
  have h2 : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun r ↦ (sSol r, wSol r)) (v t (sSol t, wSol t)) (Ici t) t :=
    fun t _ ↦ by rw [hv_eq t]; exact (HasDerivAt.prodMk (hsSol_d t) (hwSol_d t)).hasDerivWithinAt
  have heq := ODE_solution_unique_of_mem_Icc_right hv_lip
    (hs_cont.prodMk hw_cont) h1 (fun _ _ ↦ trivial)
    (hsSol_c.continuousOn.prodMk hwSol_c.continuousOn) h2 (fun _ _ ↦ trivial)
    (Prod.ext (by simp [sSol]) (by simp [wSol]))
  intro t ht
  exact ⟨congrArg Prod.fst (heq ht), congrArg Prod.snd (heq ht)⟩

/-- Explicit trigonometric representation of `ODE.shiftedUnderdampedSol` for `0 ≤ ν < 2 * √c`. -/
theorem shiftedUnderdampedSol_eq_underdamped {ν c : ℝ} (hν_nonneg : 0 ≤ ν) (hν_lt : ν < 2 * √c)
    (s₀ w₀ t : ℝ) :
    shiftedUnderdampedSol ν c s₀ w₀ t =
      1 / c + exp (-(ν / 2) * t) *
        (cos (underdampedFreq ν c * t) * (s₀ - 1 / c) +
          sin (underdampedFreq ν c * t) / underdampedFreq ν c *
            (w₀ + ν / 2 * (s₀ - 1 / c))) := by
  have hωd := underdampedFreq_pos hν_nonneg hν_lt
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle; linarith [Real.sqrt_eq_zero_of_nonpos hle]
  have hsq_le : (ν / 2) ^ 2 ≤ √c ^ 2 := by
    rw [Real.sq_sqrt hc_pos.le]
    have h := hωd; rw [underdampedFreq_apply, Real.sqrt_pos] at h; linarith
  have hfreq_eq : √(√c ^ 2 - (ν / 2) ^ 2) = underdampedFreq ν c := by
    rw [underdampedFreq_apply, Real.sq_sqrt hc_pos.le]; congr 1; ring
  rw [shiftedUnderdampedSol_apply, PaperLib.ODE.dampedModeMotion_of_sq_le hsq_le, hfreq_eq,
    TauCeti.normalModeMotion_of_ne_zero hωd.ne']
  simp only [smul_eq_mul]

/-- Explicit trigonometric representation of `ODE.shiftedUnderdampedVel` for `0 ≤ ν < 2 * √c`. -/
theorem shiftedUnderdampedVel_eq_underdamped {ν c : ℝ} (hν_nonneg : 0 ≤ ν) (hν_lt : ν < 2 * √c)
    (s₀ w₀ t : ℝ) :
    shiftedUnderdampedVel ν c s₀ w₀ t =
      exp (-(ν / 2) * t) *
        (cos (underdampedFreq ν c * t) * w₀ -
          sin (underdampedFreq ν c * t) / underdampedFreq ν c *
            (ν / 2 * w₀ + c * (s₀ - 1 / c))) := by
  have hωd := underdampedFreq_pos hν_nonneg hν_lt
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle; linarith [Real.sqrt_eq_zero_of_nonpos hle]
  have hsq_le : (ν / 2) ^ 2 ≤ √c ^ 2 := by
    rw [Real.sq_sqrt hc_pos.le]
    have h := hωd; rw [underdampedFreq_apply, Real.sqrt_pos] at h; linarith
  have hfreq_eq : √(√c ^ 2 - (ν / 2) ^ 2) = underdampedFreq ν c := by
    rw [underdampedFreq_apply, Real.sq_sqrt hc_pos.le]; congr 1; ring
  rw [shiftedUnderdampedVel_apply, PaperLib.ODE.dampedModeMotion_of_sq_le hsq_le, hfreq_eq,
    TauCeti.normalModeMotion_of_ne_zero hωd.ne']
  simp only [smul_eq_mul]; ring

/-- **Exact half-period position reflection** at `t = π / underdampedFreq ν c`. -/
theorem shiftedUnderdampedSol_halfPeriod_sub {ν c : ℝ} (hν_nonneg : 0 ≤ ν) (hν_lt : ν < 2 * √c)
    (s₀ w₀ : ℝ) :
    shiftedUnderdampedSol ν c s₀ w₀ (π / underdampedFreq ν c) - 1 / c =
      -exp (-(ν / 2) * (π / underdampedFreq ν c)) * (s₀ - 1 / c) := by
  have hωd := underdampedFreq_pos hν_nonneg hν_lt
  rw [shiftedUnderdampedSol_eq_underdamped hν_nonneg hν_lt, mul_div_cancel₀ _ hωd.ne',
    Real.cos_pi, Real.sin_pi]; ring

/-- **Exact half-period velocity reflection** at `t = π / underdampedFreq ν c`. -/
theorem shiftedUnderdampedVel_halfPeriod {ν c : ℝ} (hν_nonneg : 0 ≤ ν) (hν_lt : ν < 2 * √c)
    (s₀ w₀ : ℝ) :
    shiftedUnderdampedVel ν c s₀ w₀ (π / underdampedFreq ν c) =
      -exp (-(ν / 2) * (π / underdampedFreq ν c)) * w₀ := by
  have hωd := underdampedFreq_pos hν_nonneg hν_lt
  rw [shiftedUnderdampedVel_eq_underdamped hν_nonneg hν_lt, mul_div_cancel₀ _ hωd.ne',
    Real.cos_pi, Real.sin_pi]; ring

/-- Rest-release (`w₀ = 0`) velocity formula in the underdamped regime. -/
theorem shiftedUnderdampedVel_zero_init {ν c : ℝ} (hν_nonneg : 0 ≤ ν) (hν_lt : ν < 2 * √c)
    (s₀ t : ℝ) :
    shiftedUnderdampedVel ν c s₀ 0 t =
      -(c * (s₀ - 1 / c) / underdampedFreq ν c) *
        exp (-(ν / 2) * t) * sin (underdampedFreq ν c * t) := by
  rw [shiftedUnderdampedVel_eq_underdamped hν_nonneg hν_lt]; ring

/-- On `(0, π / ω_d)`, rest-release from `s₀ > 1 / c` has `w(t) < 0`. -/
theorem shiftedUnderdampedVel_neg_on_Ioo_of_gt {ν c s₀ t : ℝ} (hν_nonneg : 0 ≤ ν)
    (hν_lt : ν < 2 * √c) (hs₀ : 1 / c < s₀) (ht : t ∈ Ioo 0 (π / underdampedFreq ν c)) :
    shiftedUnderdampedVel ν c s₀ 0 t < 0 := by
  have hωd := underdampedFreq_pos hν_nonneg hν_lt
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle; linarith [Real.sqrt_eq_zero_of_nonpos hle]
  have hsin : 0 < sin (underdampedFreq ν c * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hωd ht.1)
      ((mul_lt_mul_of_pos_left ht.2 hωd).trans_eq (mul_div_cancel₀ _ hωd.ne'))
  rw [shiftedUnderdampedVel_zero_init hν_nonneg hν_lt]
  have _hsub : 0 < s₀ - 1 / c := sub_pos.mpr hs₀
  have hpos : 0 < (c * (s₀ - 1 / c) / underdampedFreq ν c) *
      exp (-(ν / 2) * t) * sin (underdampedFreq ν c * t) := by positivity
  linarith

/-- On `(0, π / ω_d)`, rest-release from `s₀ < 1 / c` has `w(t) > 0`. -/
theorem shiftedUnderdampedVel_pos_on_Ioo_of_lt {ν c s₀ t : ℝ} (hν_nonneg : 0 ≤ ν)
    (hν_lt : ν < 2 * √c) (hs₀ : s₀ < 1 / c) (ht : t ∈ Ioo 0 (π / underdampedFreq ν c)) :
    0 < shiftedUnderdampedVel ν c s₀ 0 t := by
  have hωd := underdampedFreq_pos hν_nonneg hν_lt
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle; linarith [Real.sqrt_eq_zero_of_nonpos hle]
  have hsin : 0 < sin (underdampedFreq ν c * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hωd ht.1)
      ((mul_lt_mul_of_pos_left ht.2 hωd).trans_eq (mul_div_cancel₀ _ hωd.ne'))
  rw [shiftedUnderdampedVel_zero_init hν_nonneg hν_lt,
    show -(c * (s₀ - 1 / c) / underdampedFreq ν c) = c * (1 / c - s₀) / underdampedFreq ν c by ring]
  have _hsub : 0 < 1 / c - s₀ := sub_pos.mpr hs₀
  positivity

/-- Strict decrease of `t ↦ shiftedUnderdampedSol ν c s₀ 0 t` across `[0, π / ω_d]` when
`s₀ > 1 / c`. -/
theorem strictAntiOn_shiftedUnderdampedSol_of_gt {ν c s₀ : ℝ} (hν_nonneg : 0 ≤ ν)
    (hν_lt : ν < 2 * √c) (hs₀ : 1 / c < s₀) :
    StrictAntiOn (shiftedUnderdampedSol ν c s₀ 0) (Icc 0 (π / underdampedFreq ν c)) := by
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle; linarith [Real.sqrt_eq_zero_of_nonpos hle]
  have hd (t : ℝ) := hasDerivAt_shiftedUnderdampedSol (ν := ν) hc_pos.le s₀ 0 t
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht; rw [(hd t).deriv]
  exact shiftedUnderdampedVel_neg_on_Ioo_of_gt hν_nonneg hν_lt hs₀ ht

/-- Strict increase of `t ↦ shiftedUnderdampedSol ν c s₀ 0 t` across `[0, π / ω_d]` when
`s₀ < 1 / c`. -/
theorem strictMonoOn_shiftedUnderdampedSol_of_lt {ν c s₀ : ℝ} (hν_nonneg : 0 ≤ ν)
    (hν_lt : ν < 2 * √c) (hs₀ : s₀ < 1 / c) :
    StrictMonoOn (shiftedUnderdampedSol ν c s₀ 0) (Icc 0 (π / underdampedFreq ν c)) := by
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle; linarith [Real.sqrt_eq_zero_of_nonpos hle]
  have hd (t : ℝ) := hasDerivAt_shiftedUnderdampedSol (ν := ν) hc_pos.le s₀ 0 t
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht; rw [(hd t).deriv]
  exact shiftedUnderdampedVel_pos_on_Ioo_of_lt hν_nonneg hν_lt hs₀ ht

end ShiftedUnderdamped

/-! ### 3. Planar Phase-Angle Velocity, Singular Time-Elapsed Bounds, and Elliptic Integral -/

section PhaseAngleAndElliptic

private lemma hasDerivAt_arctan_div {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hv_ne : v t ≠ 0) :
    HasDerivAt (fun τ ↦ arctan (u τ / v τ))
      ((u' * v t - u t * v') / (v t ^ 2 + u t ^ 2)) t := by
  have hquot : HasDerivAt (fun τ ↦ u τ / v τ) ((u' * v t - u t * v') / v t ^ 2) t :=
    hu.div hv hv_ne
  refine ((Real.hasDerivAt_arctan (u t / v t)).comp t hquot).congr_deriv ?_
  have hpos : 0 < v t ^ 2 + u t ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv_ne) (sq_nonneg _)
  field_simp [hv_ne, hpos.ne']

/-- Pointwise derivative of `arctan (w τ / (s τ - 1 / c₀))` along `s' = w`,
`w' = -ν * w - c(t) * s + 1` wherever `s(t) ≠ 1 / c₀`. -/
theorem hasDerivAt_arctan_vel_div_pos {ν c₀ : ℝ} {c s w : ℝ → ℝ} {t : ℝ}
    (hs : HasDerivAt s (w t) t) (hw : HasDerivAt w (-ν * w t - c t * s t + 1) t)
    (hne : s t - 1 / c₀ ≠ 0) :
    HasDerivAt (fun τ ↦ arctan (w τ / (s τ - 1 / c₀)))
      (((s t - 1 / c₀) * (-ν * w t - c t * s t + 1) - w t ^ 2) /
        ((s t - 1 / c₀) ^ 2 + w t ^ 2)) t :=
  (hasDerivAt_arctan_div hw (hs.sub_const (1 / c₀)) hne).congr_deriv (by ring)

/-- Pointwise derivative of `arctan (w τ / (√c₀ * (s τ - 1 / c₀)))` along `s' = w`,
`w' = -ν * w - c(t) * s + 1` wherever `c₀ > 0` and `s(t) ≠ 1 / c₀`. -/
theorem hasDerivAt_arctan_scaled_vel_div_pos {ν c₀ : ℝ} (hc₀ : 0 < c₀)
    {c s w : ℝ → ℝ} {t : ℝ} (hs : HasDerivAt s (w t) t)
    (hw : HasDerivAt w (-ν * w t - c t * s t + 1) t) (hne : s t - 1 / c₀ ≠ 0) :
    HasDerivAt (fun τ ↦ arctan (w τ / (√c₀ * (s τ - 1 / c₀))))
      (-√c₀ - √c₀ * (s t - 1 / c₀) * (ν * w t + (c t - c₀) * s t) /
        (c₀ * (s t - 1 / c₀) ^ 2 + w t ^ 2)) t := by
  have hsqrt_pos : 0 < √c₀ := Real.sqrt_pos.mpr hc₀
  have hsq : √c₀ ^ 2 = c₀ := Real.sq_sqrt hc₀.le
  refine (hasDerivAt_arctan_div hw ((hs.sub_const (1 / c₀)).const_mul √c₀)
    (mul_ne_zero hsqrt_pos.ne' hne)).congr_deriv ?_
  have hpos_den : 0 < c₀ * (s t - 1 / c₀) ^ 2 + w t ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos hc₀ (sq_pos_of_ne_zero hne)) (sq_nonneg _)
  rw [mul_pow, hsq]
  set D := c₀ * (s t - 1 / c₀) ^ 2 + w t ^ 2
  have hD : D ≠ 0 := hpos_den.ne'
  field_simp [hD]
  simp only [D]
  field_simp [hc₀.ne']
  ring

/-- Pointwise derivative of `arctan (√c₀ * (s τ - 1 / c₀) / w τ)` along `s' = w`,
`w' = -ν * w - c(t) * s + 1` wherever `c₀ > 0` and `w(t) ≠ 0`. -/
theorem hasDerivAt_arctan_scaled_pos_div_vel {ν c₀ : ℝ} (hc₀ : 0 < c₀)
    {c s w : ℝ → ℝ} {t : ℝ} (hs : HasDerivAt s (w t) t)
    (hw : HasDerivAt w (-ν * w t - c t * s t + 1) t) (hw_ne : w t ≠ 0) :
    HasDerivAt (fun τ ↦ arctan (√c₀ * (s τ - 1 / c₀) / w τ))
      (√c₀ + √c₀ * (s t - 1 / c₀) * (ν * w t + (c t - c₀) * s t) /
        (w t ^ 2 + c₀ * (s t - 1 / c₀) ^ 2)) t := by
  have hsq : √c₀ ^ 2 = c₀ := Real.sq_sqrt hc₀.le
  refine (hasDerivAt_arctan_div ((hs.sub_const (1 / c₀)).const_mul √c₀) hw hw_ne).congr_deriv ?_
  have hpos_den : 0 < w t ^ 2 + c₀ * (s t - 1 / c₀) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hw_ne) (by positivity)
  rw [mul_pow, hsq]
  field_simp [hpos_den.ne', hc₀.ne']
  ring

/-- **Uniform angular speed lower bound** on `s(t) ≥ 1 / c₀`, `w(t) > 0` when `ν ≥ 0` and
`c(t) ≥ c₀ > 0`. -/
theorem sqrt_le_deriv_arctan_scaled_pos_div_vel {ν c₀ : ℝ} (hν : 0 ≤ ν) (hc₀ : 0 < c₀)
    {c s w : ℝ → ℝ} {t : ℝ} (hc : c₀ ≤ c t) (hs_ge : 1 / c₀ ≤ s t) (hw_pos : 0 < w t) :
    √c₀ ≤ √c₀ + √c₀ * (s t - 1 / c₀) * (ν * w t + (c t - c₀) * s t) /
      (w t ^ 2 + c₀ * (s t - 1 / c₀) ^ 2) := by
  have hs_pos : 0 < s t := (one_div_pos.mpr hc₀).trans_le hs_ge
  have _hsub_nn : 0 ≤ s t - 1 / c₀ := sub_nonneg.mpr hs_ge
  have _hc_nn : 0 ≤ c t - c₀ := sub_nonneg.mpr hc
  have hterm_nn : 0 ≤ √c₀ * (s t - 1 / c₀) * (ν * w t + (c t - c₀) * s t) /
      (w t ^ 2 + c₀ * (s t - 1 / c₀) ^ 2) := by positivity
  linarith

/-- **Quadrant transit-time upper bound `T ≤ π / (2 * √c₀)`.** -/
theorem time_le_pi_div_two_sqrt_of_pos_vel {ν c₀ T : ℝ} (hν : 0 ≤ ν) (hc₀ : 0 < c₀) (hT : 0 ≤ T)
    {c s w : ℝ → ℝ} (hs_cont : ContinuousOn s (Icc 0 T)) (hw_cont : ContinuousOn w (Icc 0 T))
    (hs : ∀ t ∈ Ioo 0 T, HasDerivAt s (w t) t)
    (hw : ∀ t ∈ Ioo 0 T, HasDerivAt w (-ν * w t - c t * s t + 1) t)
    (hc : ∀ t ∈ Ioo 0 T, c₀ ≤ c t)
    (hs_ge : ∀ t ∈ Icc 0 T, 1 / c₀ ≤ s t)
    (hw_pos : ∀ t ∈ Icc 0 T, 0 < w t) :
    T ≤ π / (2 * √c₀) := by
  have _hsqrt_pos : 0 < √c₀ := Real.sqrt_pos.mpr hc₀
  let θ : ℝ → ℝ := fun τ ↦ arctan (√c₀ * (s τ - 1 / c₀) / w τ)
  let g : ℝ → ℝ := fun τ ↦ θ τ - √c₀ * τ
  have hθ_cont : ContinuousOn θ (Icc 0 T) :=
    Real.continuous_arctan.comp_continuousOn
      ((continuousOn_const.mul (hs_cont.sub continuousOn_const)).div hw_cont
        fun τ hτ ↦ (hw_pos τ hτ).ne')
  have hg_mono : MonotoneOn g (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (hθ_cont.sub (continuousOn_const.mul continuousOn_id))
      (f' := fun t ↦ √c₀ + √c₀ * (s t - 1 / c₀) * (ν * w t + (c t - c₀) * s t) /
        (w t ^ 2 + c₀ * (s t - 1 / c₀) ^ 2) - √c₀)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have hdθ := hasDerivAt_arctan_scaled_pos_div_vel hc₀ (hs t ht) (hw t ht)
        (hw_pos t (Ioo_subset_Icc_self ht)).ne'
      have hdlin : HasDerivAt (fun τ : ℝ ↦ √c₀ * τ) √c₀ t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul √c₀
      exact (hdθ.sub hdlin).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have ht_cc := Ioo_subset_Icc_self ht
      linarith [sqrt_le_deriv_arctan_scaled_pos_div_vel hν hc₀ (hc t ht)
        (hs_ge t ht_cc) (hw_pos t ht_cc)]
  have hg_ineq := hg_mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hθ0_nn : 0 ≤ θ 0 := Real.arctan_nonneg.mpr <| by
    have hsub : 0 ≤ s 0 - 1 / c₀ := sub_nonneg.mpr (hs_ge 0 (left_mem_Icc.mpr hT))
    have hw0 : 0 < w 0 := hw_pos 0 (left_mem_Icc.mpr hT)
    positivity
  have hθT_lt : θ T < π / 2 := Real.arctan_lt_pi_div_two _
  simp only [g, mul_zero, sub_zero] at hg_ineq
  rw [le_div_iff₀ (by positivity : 0 < 2 * √c₀)]; linarith

/-- **Singular time-elapsed comparison bound `T ≤ ∫ u in s(T)..s₀, 1 / √(2 * P u)`.** -/
theorem time_le_integral_inv_sqrt_two_mul {T s₀ : ℝ} (hT : 0 ≤ T) (hs₀ : 0 < s₀)
    {P s s' : ℝ → ℝ} (hs_cont : ContinuousOn s (Icc 0 T)) (hs0_eq : s 0 = s₀)
    (hs_pos : ∀ t ∈ Ico 0 T, 0 < s t)
    (hs_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt s (s' t) t)
    (hs'_le : ∀ t ∈ Ioo 0 T, s' t ≤ -√(2 * P (s t)))
    (hP_cont : ContinuousOn P (Ioc 0 s₀)) (hP_pos : ∀ u ∈ Ioc 0 s₀, 0 < P u)
    (hint : IntervalIntegrable (fun u ↦ 1 / √(2 * P u)) volume (s T) s₀) :
    0 ≤ s T ∧ s T ≤ s₀ ∧ T ≤ ∫ u in s T..s₀, 1 / √(2 * P u) := by
  have hs_anti : AntitoneOn s (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hs_cont
      (fun r hr ↦ (hs_deriv r (by rwa [interior_Icc] at hr)).hasDerivWithinAt)
      (fun r hr ↦ (hs'_le r (by rwa [interior_Icc] at hr)).trans
        (neg_nonpos.mpr (Real.sqrt_nonneg _)))
  have hs_strictAnti : StrictAntiOn s (Icc 0 T) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 T) hs_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hst_pos : 0 < s t := hs_pos t ⟨ht.1.le, ht.2⟩
    have hst_le : s t ≤ s₀ :=
      hs0_eq ▸ hs_anti (left_mem_Icc.mpr hT) (Ioo_subset_Icc_self ht) ht.1.le
    rw [(hs_deriv t ht).deriv]
    have hP_st : 0 < P (s t) := hP_pos (s t) ⟨hst_pos, hst_le⟩
    exact (hs'_le t ht).trans_lt (neg_neg_of_pos (Real.sqrt_pos.mpr (by positivity)))
  have hs_le_s₀ : ∀ t ∈ Icc 0 T, s t ≤ s₀ := fun t ht ↦
    hs0_eq ▸ hs_anti (left_mem_Icc.mpr hT) ht ht.1
  have hsT_le : s T ≤ s₀ := hs_le_s₀ T (right_mem_Icc.mpr hT)
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp only [hs0_eq, intervalIntegral.integral_same]
    exact ⟨hs₀.le, le_rfl, le_rfl⟩
  have hneBot_oo : (𝓝[Ioo 0 T] T).NeBot := right_nhdsWithin_Ioo_neBot hT_pos
  have htend_s : Tendsto s (𝓝[Ioo 0 T] T) (𝓝 (s T)) :=
    (hs_cont T ⟨hT_pos.le, le_rfl⟩).mono_left (nhdsWithin_mono T Ioo_subset_Icc_self)
  have hsT_nn : 0 ≤ s T := ge_of_tendsto htend_s
    (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hs_pos τ ⟨hτ.1.le, hτ.2⟩).le)
  refine ⟨hsT_nn, hsT_le, ?_⟩
  let g : ℝ → ℝ := fun u ↦ 1 / √(2 * P u)
  have hg_cont : ContinuousOn g (Ioc 0 s₀) :=
    continuousOn_const.div
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hP_cont)) fun u hu ↦
        (Real.sqrt_pos.mpr (mul_pos two_pos (hP_pos u hu))).ne'
  have hsub_bound : ∀ τ ∈ Ioo 0 T, τ ≤ ∫ u in s τ..s₀, g u := fun τ hτ ↦ by
    have hsτ_pos : 0 < s τ := hs_pos τ ⟨hτ.1.le, hτ.2⟩
    let G : ℝ → ℝ := fun y ↦ -(∫ u in s₀..y, g u)
    have hG_eq : ∀ y, G y = ∫ u in y..s₀, g u := fun y ↦ by
      simp only [G, intervalIntegral.integral_symm y s₀, neg_neg]
    have hG_cont : ContinuousOn G (Icc (s τ) s₀) := by
      have hsub_u : uIcc s₀ (s τ) ⊆ Ioc 0 s₀ := by
        rw [uIcc_comm, uIcc_of_le (hs_le_s₀ τ ⟨hτ.1.le, hτ.2.le⟩)]
        exact fun u hu ↦ ⟨hsτ_pos.trans_le hu.1, hu.2⟩
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        ((hg_cont.mono hsub_u).intervalIntegrable (μ := volume)) left_mem_uIcc
      rw [uIcc_comm, uIcc_of_le (hs_le_s₀ τ ⟨hτ.1.le, hτ.2.le⟩)] at hprim
      exact hprim.neg
    have hG_deriv : ∀ y ∈ Ioo 0 s₀, HasDerivAt G (-g y) y := fun y hy ↦ by
      have hsub_u : uIcc s₀ y ⊆ Ioc 0 s₀ := by
        rw [uIcc_comm, uIcc_of_le hy.2.le]
        exact fun u hu ↦ ⟨hy.1.trans_le hu.1, hu.2⟩
      have hg_oo : ContinuousOn g (Ioo 0 s₀) := hg_cont.mono Ioo_subset_Ioc_self
      exact (intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono hsub_u).intervalIntegrable (μ := volume))
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hg_oo y hy)
        (hg_oo.continuousAt (Ioo_mem_nhds hy.1 hy.2))).neg
    let H : ℝ → ℝ := fun t ↦ G (s t) - t
    have hH_cont : ContinuousOn H (Icc 0 τ) :=
      (hG_cont.comp (hs_cont.mono (Icc_subset_Icc_right hτ.2.le)) fun t ht ↦
        ⟨hs_anti ⟨ht.1, ht.2.trans hτ.2.le⟩ ⟨hτ.1.le, hτ.2.le⟩ ht.2,
          hs_le_s₀ t ⟨ht.1, ht.2.trans hτ.2.le⟩⟩).sub continuousOn_id
    have hH_mono : MonotoneOn H (Icc 0 τ) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ) hH_cont
        (f' := fun t ↦ -g (s t) * s' t - 1) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Icc] at ht
        have ht_oo : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hτ.2⟩
        have hst_oo : s t ∈ Ioo 0 s₀ := ⟨hs_pos t ⟨ht.1.le, ht_oo.2⟩,
          hs0_eq ▸ hs_strictAnti (left_mem_Icc.mpr hT) (Ioo_subset_Icc_self ht_oo) ht.1⟩
        exact (((hG_deriv (s t) hst_oo).comp t (hs_deriv t ht_oo)).sub
          (hasDerivAt_id t)).hasDerivWithinAt
      · rw [interior_Icc] at ht
        have ht_oo : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hτ.2⟩
        have hsqrt_pos : 0 < √(2 * P (s t)) := Real.sqrt_pos.mpr (mul_pos two_pos
          (hP_pos (s t) ⟨hs_pos t ⟨ht.1.le, ht_oo.2⟩, hs_le_s₀ t (Ioo_subset_Icc_self ht_oo)⟩))
        have h := div_le_div_of_nonneg_right (by linarith [hs'_le t ht_oo] : √(2 * P (s t)) ≤ -s' t)
          hsqrt_pos.le
        rw [div_self hsqrt_pos.ne'] at h
        linarith [h.trans_eq (by simp only [g]; ring : -s' t / √(2 * P (s t)) = -g (s t) * s' t)]
    have h0_le := hH_mono (left_mem_Icc.mpr hτ.1.le) (right_mem_Icc.mpr hτ.1.le) hτ.1.le
    simp only [H, hG_eq, hs0_eq, intervalIntegral.integral_same, sub_zero] at h0_le
    linarith
  have hprim_cont : ContinuousOn (fun y ↦ ∫ u in y..s₀, g u) (Icc (s T) s₀) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint.symm left_mem_uIcc
    rw [uIcc_comm, uIcc_of_le hsT_le] at hprim
    exact hprim.neg.congr fun y _ ↦ by
      simp only [Pi.neg_apply, g, intervalIntegral.integral_symm y s₀, neg_neg]
  have htend_s_Icc : Tendsto s (𝓝[Ioo 0 T] T) (𝓝[Icc (s T) s₀] (s T)) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend_s, eventually_nhdsWithin_of_forall fun τ hτ ↦
      ⟨hs_anti ⟨hτ.1.le, hτ.2.le⟩ ⟨hT_pos.le, le_rfl⟩ hτ.2.le,
        hs_le_s₀ τ ⟨hτ.1.le, hτ.2.le⟩⟩⟩
  have htend_int : Tendsto (fun τ ↦ ∫ u in s τ..s₀, g u) (𝓝[Ioo 0 T] T)
      (𝓝 (∫ u in s T..s₀, g u)) :=
    (hprim_cont (s T) (left_mem_Icc.mpr hsT_le)).tendsto.comp htend_s_Icc
  exact le_of_tendsto_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) htend_int
    (eventually_nhdsWithin_of_forall hsub_bound)

/-- **Singular time-elapsed comparison bound on `[0, s₀]`.** -/
theorem time_le_integral_zero_inv_sqrt_two_mul {T s₀ : ℝ} (hT : 0 ≤ T) (hs₀ : 0 < s₀)
    {P s s' : ℝ → ℝ} (hs_cont : ContinuousOn s (Icc 0 T)) (hs0_eq : s 0 = s₀)
    (hs_pos : ∀ t ∈ Ico 0 T, 0 < s t)
    (hs_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt s (s' t) t)
    (hs'_le : ∀ t ∈ Ioo 0 T, s' t ≤ -√(2 * P (s t)))
    (hP_cont : ContinuousOn P (Ioc 0 s₀)) (hP_pos : ∀ u ∈ Ioc 0 s₀, 0 < P u)
    (hint₀ : IntervalIntegrable (fun u ↦ 1 / √(2 * P u)) volume 0 s₀) :
    T ≤ ∫ u in (0 : ℝ)..s₀, 1 / √(2 * P u) := by
  have hs_anti : AntitoneOn s (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hs_cont
      (fun r hr ↦ (hs_deriv r (by rwa [interior_Icc] at hr)).hasDerivWithinAt)
      (fun r hr ↦ (hs'_le r (by rwa [interior_Icc] at hr)).trans
        (neg_nonpos.mpr (Real.sqrt_nonneg _)))
  have hsT_le : s T ≤ s₀ := hs0_eq ▸ hs_anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hsT_nn : 0 ≤ s T := by
    rcases hT.eq_or_lt with rfl | hT_pos
    · exact hs0_eq ▸ hs₀.le
    · have hneBot_oo : (𝓝[Ioo 0 T] T).NeBot := right_nhdsWithin_Ioo_neBot hT_pos
      exact ge_of_tendsto
        ((hs_cont T ⟨hT_pos.le, le_rfl⟩).mono_left (nhdsWithin_mono T Ioo_subset_Icc_self))
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hs_pos τ ⟨hτ.1.le, hτ.2⟩).le)
  have hsub_right : IntervalIntegrable (fun u ↦ 1 / √(2 * P u)) volume (s T) s₀ :=
    hint₀.mono_set <| by
      rw [uIcc_of_le hsT_le, uIcc_of_le hs₀.le]; exact Icc_subset_Icc_left hsT_nn
  have hsub_left : IntervalIntegrable (fun u ↦ 1 / √(2 * P u)) volume 0 (s T) :=
    hint₀.mono_set <| by
      rw [uIcc_of_le hsT_nn, uIcc_of_le hs₀.le]; exact Icc_subset_Icc_right hsT_le
  obtain ⟨-, -, hT_le⟩ := time_le_integral_inv_sqrt_two_mul hT hs₀ hs_cont hs0_eq hs_pos
    hs_deriv hs'_le hP_cont hP_pos hsub_right
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..s T, 1 / √(2 * P u) :=
    intervalIntegral.integral_nonneg hsT_nn fun u _ ↦ by positivity
  linarith [intervalIntegral.integral_add_adjacent_intervals hsub_left hsub_right]

private lemma hasDerivAt_elliptic_antideriv {c a : ℝ} (hc : 0 < c) (ha : 1 / c < a) :
    let b := 2 / c - a
    let F := fun s ↦ Real.arcsin ((c * s - 1) / (c * a - 1)) / √c
    b < a ∧ ContinuousOn F (Icc b a) ∧
      ∀ s ∈ Ioo b a, HasDerivAt F (1 / √((a - s) * (c * (a + s) - 2))) s := by
  dsimp only
  have hca : 0 < c * a - 1 := by linarith [(div_lt_iff₀ hc).mp ha]
  have hba : 2 / c - a < a := by
    have h : 2 / c < 2 * a := by rw [show (2 : ℝ) / c = 2 * (1 / c) by ring]; linarith
    linarith
  have hsqrt_c : 0 < √c := Real.sqrt_pos.mpr hc
  have hsq_c : √c ^ 2 = c := Real.sq_sqrt hc.le
  refine ⟨hba,
    (Real.continuous_arcsin.comp (by fun_prop)).continuousOn.div_const √c, fun s hs ↦ ?_⟩
  set u := (c * s - 1) / (c * a - 1)
  have hus_gt : -1 < u := by
    simp only [u]; rw [lt_div_iff₀ hca]
    have hmul := mul_lt_mul_of_pos_left hs.1 hc
    have h2 : c * (2 / c - a) = 2 - c * a := by field_simp [hc.ne']
    linarith
  have hus_lt : u < 1 := by simp only [u]; rw [div_lt_iff₀ hca]; nlinarith [hs.2]
  have hu_deriv : HasDerivAt (fun r ↦ (c * r - 1) / (c * a - 1)) (c / (c * a - 1)) s := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id s).const_mul c).sub_const 1).div_const
      (c * a - 1)
  refine (((Real.hasDerivAt_arcsin hus_gt.ne' hus_lt.ne).comp s hu_deriv).div_const
    √c).congr_deriv ?_
  have h1_pos : 0 < 1 - u ^ 2 := by nlinarith [hus_gt, hus_lt]
  have hquad_eq : (a - s) * (c * (a + s) - 2) =
      ((c * a - 1) / √c) ^ 2 * (1 - u ^ 2) := by
    have hca2 : (c * a - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hca.ne'
    have hmul : (c * a - 1) ^ 2 / c * ((c * s - 1) ^ 2 / (c * a - 1) ^ 2) =
        (c * s - 1) ^ 2 / c := by
      rw [div_mul_div_comm, mul_comm ((c * a - 1) ^ 2), mul_div_mul_right _ _ hca2]
    symm
    simp only [u, div_pow, hsq_c]
    rw [mul_sub, mul_one, hmul]
    field_simp [hc.ne']
    ring
  rw [hquad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsqrt1_ne : √(1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_pos).ne'
  field_simp [hca.ne', hsqrt_c.ne', hsqrt1_ne]
  nlinarith [hsq_c]

/-- Interval integrability of `s ↦ 1 / √((a - s) * (c * (a + s) - 2))` across `[2 / c - a, a]`. -/
theorem intervalIntegrable_inv_sqrt_quad_elliptic {c a : ℝ} (hc : 0 < c) (ha : 1 / c < a) :
    IntervalIntegrable (fun s ↦ 1 / √((a - s) * (c * (a + s) - 2))) volume (2 / c - a) a := by
  obtain ⟨hba, hF_cont, hF_deriv⟩ := hasDerivAt_elliptic_antideriv hc ha
  rw [intervalIntegrable_iff, uIoc_of_le hba.le]
  exact intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv fun _ _ ↦ by positivity

/-- **Exact quadratic elliptic integral**: for `c > 0` and `a > 1 / c`,
`∫ s in (2 / c - a)..a, 1 / √((a - s) * (c * (a + s) - 2)) = π / √c`. -/
theorem integral_inv_sqrt_quad_elliptic {c a : ℝ} (hc : 0 < c) (ha : 1 / c < a) :
    ∫ s in (2 / c - a)..a, 1 / √((a - s) * (c * (a + s) - 2)) = π / √c := by
  have hca : 0 < c * a - 1 := by linarith [(div_lt_iff₀ hc).mp ha]
  obtain ⟨hba, hF_cont, hF_deriv⟩ := hasDerivAt_elliptic_antideriv hc ha
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hba.le hF_cont hF_deriv
    (intervalIntegrable_inv_sqrt_quad_elliptic hc ha)]
  have hua : (c * a - 1) / (c * a - 1) = 1 := div_self hca.ne'
  have hub : (c * (2 / c - a) - 1) / (c * a - 1) = -1 := by
    rw [div_eq_iff hca.ne']; field_simp [hc.ne']; ring
  rw [hua, hub, Real.arcsin_one, Real.arcsin_neg_one]; ring

/-- **Truncated elliptic integral upper bound on `[0, a]` when `a ≥ 2 / c`.** -/
theorem integral_zero_inv_sqrt_quad_elliptic_le {c a : ℝ} (hc : 0 < c) (ha : 2 / c ≤ a) :
    IntervalIntegrable (fun s ↦ 1 / √((a - s) * (c * (a + s) - 2))) volume 0 a ∧
      (∫ s in (0 : ℝ)..a, 1 / √((a - s) * (c * (a + s) - 2))) ≤ π / √c := by
  have ha_gt : 1 / c < a := (div_lt_div_of_pos_right one_lt_two hc).trans_le ha
  have ha_pos : 0 < a := (one_div_pos.mpr hc).trans ha_gt
  have hb_nonpos : 2 / c - a ≤ 0 := sub_nonpos.mpr ha
  have hint_full := intervalIntegrable_inv_sqrt_quad_elliptic hc ha_gt
  have hint_right : IntervalIntegrable
      (fun s ↦ 1 / √((a - s) * (c * (a + s) - 2))) volume 0 a :=
    hint_full.mono_set <| by
      rw [uIcc_of_le ha_pos.le, uIcc_of_le (hb_nonpos.trans ha_pos.le)]
      exact Icc_subset_Icc_left hb_nonpos
  have hint_left : IntervalIntegrable
      (fun s ↦ 1 / √((a - s) * (c * (a + s) - 2))) volume (2 / c - a) 0 :=
    hint_full.mono_set <| by
      rw [uIcc_of_le hb_nonpos, uIcc_of_le (hb_nonpos.trans ha_pos.le)]
      exact Icc_subset_Icc_right ha_pos.le
  refine ⟨hint_right, ?_⟩
  have hnn : 0 ≤ ∫ s in (2 / c - a)..0, 1 / √((a - s) * (c * (a + s) - 2)) :=
    intervalIntegral.integral_nonneg hb_nonpos fun s _ ↦ by positivity
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  rw [integral_inv_sqrt_quad_elliptic hc ha_gt] at hadd; linarith

end PhaseAngleAndElliptic

/-! ### 4. Planar Trajectory-Curve Barrier Comparison and Concrete Witnesses -/

section BarrierComparisonAndWitnesses

/-- **Forward nonstrict upper barrier-graph comparison (`w ≤ Φ ∘ s`).** -/
theorem planar_barrier_le_of_le {a b K : ℝ} {G : ℝ → ℝ → ℝ} {s w w' Φ Φ' : ℝ → ℝ}
    (hK : 0 ≤ K) (hw : ContinuousOn w (Icc a b)) (hΦs : ContinuousOn (fun t ↦ Φ (s t)) (Icc a b))
    (hs' : ∀ t ∈ Ioo a b, HasDerivAt s (w t) t) (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hΦ' : ∀ t ∈ Ioo a b, HasDerivAt Φ (Φ' (s t)) (s t))
    (hG_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, y₂ ≤ y₁ → G t y₁ - G t y₂ ≤ K * (y₁ - y₂))
    (hw_le : ∀ t ∈ Ioo a b, w' t ≤ G t (w t))
    (hΦ_ge : ∀ t ∈ Ioo a b, G t (Φ (s t)) ≤ Φ' (s t) * w t)
    (hinit : w a ≤ Φ (s a)) :
    ∀ t ∈ Icc a b, w t ≤ Φ (s t) :=
  ode_comparison_le_of_le hK hw hΦs hw' (fun t ht ↦ (hΦ' t ht).comp t (hs' t ht))
    hG_lip hw_le hΦ_ge hinit

/-- **Forward strict upper barrier-graph comparison (`w < Φ ∘ s`).** -/
theorem planar_barrier_lt_of_lt {a b K : ℝ} {G : ℝ → ℝ → ℝ} {s w w' Φ Φ' : ℝ → ℝ}
    (hK : 0 ≤ K) (hw : ContinuousOn w (Icc a b)) (hΦs : ContinuousOn (fun t ↦ Φ (s t)) (Icc a b))
    (hs' : ∀ t ∈ Ioo a b, HasDerivAt s (w t) t) (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hΦ' : ∀ t ∈ Ioo a b, HasDerivAt Φ (Φ' (s t)) (s t))
    (hG_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |G t y₁ - G t y₂| ≤ K * |y₁ - y₂|)
    (hw_le : ∀ t ∈ Ioo a b, w' t ≤ G t (w t))
    (hΦ_ge : ∀ t ∈ Ioo a b, G t (Φ (s t)) ≤ Φ' (s t) * w t)
    (hinit : w a < Φ (s a)) :
    ∀ t ∈ Icc a b, w t < Φ (s t) :=
  ode_comparison_lt_of_lt hK hw hΦs hw' (fun t ht ↦ (hΦ' t ht).comp t (hs' t ht))
    hG_lip hw_le hΦ_ge hinit

/-- **Forward nonstrict lower barrier-graph comparison (`Φ ∘ s ≤ w`).** -/
theorem planar_barrier_ge_of_ge {a b K : ℝ} {G : ℝ → ℝ → ℝ} {s w w' Φ Φ' : ℝ → ℝ}
    (hK : 0 ≤ K) (hΦs : ContinuousOn (fun t ↦ Φ (s t)) (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hs' : ∀ t ∈ Ioo a b, HasDerivAt s (w t) t) (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hΦ' : ∀ t ∈ Ioo a b, HasDerivAt Φ (Φ' (s t)) (s t))
    (hG_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, y₂ ≤ y₁ → G t y₁ - G t y₂ ≤ K * (y₁ - y₂))
    (hΦ_le : ∀ t ∈ Ioo a b, Φ' (s t) * w t ≤ G t (Φ (s t)))
    (hw_ge : ∀ t ∈ Ioo a b, G t (w t) ≤ w' t)
    (hinit : Φ (s a) ≤ w a) :
    ∀ t ∈ Icc a b, Φ (s t) ≤ w t :=
  ode_comparison_le_of_le hK hΦs hw (fun t ht ↦ (hΦ' t ht).comp t (hs' t ht))
    hw' hG_lip hΦ_le hw_ge hinit

/-- **Forward strict lower barrier-graph comparison (`Φ ∘ s < w`).** -/
theorem planar_barrier_gt_of_gt {a b K : ℝ} {G : ℝ → ℝ → ℝ} {s w w' Φ Φ' : ℝ → ℝ}
    (hK : 0 ≤ K) (hΦs : ContinuousOn (fun t ↦ Φ (s t)) (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hs' : ∀ t ∈ Ioo a b, HasDerivAt s (w t) t) (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hΦ' : ∀ t ∈ Ioo a b, HasDerivAt Φ (Φ' (s t)) (s t))
    (hG_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |G t y₁ - G t y₂| ≤ K * |y₁ - y₂|)
    (hΦ_le : ∀ t ∈ Ioo a b, Φ' (s t) * w t ≤ G t (Φ (s t)))
    (hw_ge : ∀ t ∈ Ioo a b, G t (w t) ≤ w' t)
    (hinit : Φ (s a) < w a) :
    ∀ t ∈ Icc a b, Φ (s t) < w t :=
  ode_comparison_lt_of_lt hK hΦs hw (fun t ht ↦ (hΦ' t ht).comp t (hs' t ht))
    hw' hG_lip hΦ_le hw_ge hinit

/-- **Backward nonstrict upper barrier-graph comparison (`w ≤ Φ ∘ s` from `w b ≤ Φ (s b)`).** -/
theorem planar_barrier_le_of_backward {a b K : ℝ} {G : ℝ → ℝ → ℝ} {s w w' Φ Φ' : ℝ → ℝ}
    (hK : 0 ≤ K) (hΦs : ContinuousOn (fun t ↦ Φ (s t)) (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hs' : ∀ t ∈ Ioo a b, HasDerivAt s (w t) t) (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hΦ' : ∀ t ∈ Ioo a b, HasDerivAt Φ (Φ' (s t)) (s t))
    (hG_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |G t y₁ - G t y₂| ≤ K * |y₁ - y₂|)
    (hΦ_le : ∀ t ∈ Ioo a b, Φ' (s t) * w t ≤ G t (Φ (s t)))
    (hw_ge : ∀ t ∈ Ioo a b, G t (w t) ≤ w' t)
    (hinit : w b ≤ Φ (s b)) :
    ∀ t ∈ Icc a b, w t ≤ Φ (s t) :=
  ode_comparison_ge_of_backward hK hΦs hw (fun t ht ↦ (hΦ' t ht).comp t (hs' t ht))
    hw' hG_lip hΦ_le hw_ge hinit

/-- **Backward strict upper barrier-graph comparison (`w < Φ ∘ s` from `w b < Φ (s b)`).** -/
theorem planar_barrier_lt_of_backward {a b K : ℝ} {G : ℝ → ℝ → ℝ} {s w w' Φ Φ' : ℝ → ℝ}
    (hK : 0 ≤ K) (hΦs : ContinuousOn (fun t ↦ Φ (s t)) (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hs' : ∀ t ∈ Ioo a b, HasDerivAt s (w t) t) (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hΦ' : ∀ t ∈ Ioo a b, HasDerivAt Φ (Φ' (s t)) (s t))
    (hG_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |G t y₁ - G t y₂| ≤ K * |y₁ - y₂|)
    (hΦ_le : ∀ t ∈ Ioo a b, Φ' (s t) * w t ≤ G t (Φ (s t)))
    (hw_ge : ∀ t ∈ Ioo a b, G t (w t) ≤ w' t)
    (hinit : w b < Φ (s b)) :
    ∀ t ∈ Icc a b, w t < Φ (s t) :=
  ode_comparison_gt_of_backward hK hΦs hw (fun t ht ↦ (hΦ' t ht).comp t (hs' t ht))
    hw' hG_lip hΦ_le hw_ge hinit

/-- **Backward nonstrict lower barrier-graph comparison (`Φ ∘ s ≤ w` from `Φ (s b) ≤ w b`).** -/
theorem planar_barrier_ge_of_backward {a b K : ℝ} {G : ℝ → ℝ → ℝ} {s w w' Φ Φ' : ℝ → ℝ}
    (hK : 0 ≤ K) (hw : ContinuousOn w (Icc a b)) (hΦs : ContinuousOn (fun t ↦ Φ (s t)) (Icc a b))
    (hs' : ∀ t ∈ Ioo a b, HasDerivAt s (w t) t) (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hΦ' : ∀ t ∈ Ioo a b, HasDerivAt Φ (Φ' (s t)) (s t))
    (hG_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |G t y₁ - G t y₂| ≤ K * |y₁ - y₂|)
    (hw_le : ∀ t ∈ Ioo a b, w' t ≤ G t (w t))
    (hΦ_ge : ∀ t ∈ Ioo a b, G t (Φ (s t)) ≤ Φ' (s t) * w t)
    (hinit : Φ (s b) ≤ w b) :
    ∀ t ∈ Icc a b, Φ (s t) ≤ w t :=
  ode_comparison_ge_of_backward hK hw hΦs hw' (fun t ht ↦ (hΦ' t ht).comp t (hs' t ht))
    hG_lip hw_le hΦ_ge hinit

/-- **Backward strict lower barrier-graph comparison (`Φ ∘ s < w` from `Φ (s b) < w b`).** -/
theorem planar_barrier_gt_of_backward {a b K : ℝ} {G : ℝ → ℝ → ℝ} {s w w' Φ Φ' : ℝ → ℝ}
    (hK : 0 ≤ K) (hw : ContinuousOn w (Icc a b)) (hΦs : ContinuousOn (fun t ↦ Φ (s t)) (Icc a b))
    (hs' : ∀ t ∈ Ioo a b, HasDerivAt s (w t) t) (hw' : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hΦ' : ∀ t ∈ Ioo a b, HasDerivAt Φ (Φ' (s t)) (s t))
    (hG_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |G t y₁ - G t y₂| ≤ K * |y₁ - y₂|)
    (hw_le : ∀ t ∈ Ioo a b, w' t ≤ G t (w t))
    (hΦ_ge : ∀ t ∈ Ioo a b, G t (Φ (s t)) ≤ Φ' (s t) * w t)
    (hinit : Φ (s b) < w b) :
    ∀ t ∈ Icc a b, Φ (s t) < w t :=
  ode_comparison_gt_of_backward hK hw hΦs hw' (fun t ht ↦ (hΦ' t ht).comp t (hs' t ht))
    hG_lip hw_le hΦ_ge hinit

/-- **Concrete `[Nontrivial]` saddle threshold and finite-time zero witness** (`ν = 0`, `c = 1`,
`s₀ = 1`): `w₀ = -1` yields global positivity `s₁(t) = exp (-t) > 0`, whereas `w₀ = -2 < -1`
hits zero at `t_* = log 3 / 2 > 0`. -/
theorem exists_saddle_threshold_and_zero_witness :
    saddlePosRoot 0 1 = 1 ∧ saddleNegRoot 0 1 = -1 ∧
      (∃ s₁ w₁ s₂ w₂ : ℝ → ℝ,
        (∀ t, HasDerivAt s₁ (w₁ t) t) ∧ (∀ t, HasDerivAt w₁ (-(0 : ℝ) * w₁ t + 1 * s₁ t) t) ∧
        s₁ 0 = 1 ∧ w₁ 0 = -1 ∧ (∀ t ≥ 0, 0 < s₁ t) ∧
        (∀ t, HasDerivAt s₂ (w₂ t) t) ∧ (∀ t, HasDerivAt w₂ (-(0 : ℝ) * w₂ t + 1 * s₂ t) t) ∧
        s₂ 0 = 1 ∧ w₂ 0 = -2 ∧
        0 < saddleZeroTime 0 1 1 (-2) ∧
        saddleZeroTime 0 1 1 (-2) = Real.log 3 / 2 ∧
        s₂ (saddleZeroTime 0 1 1 (-2)) = 0) := by
  have hsqrt4 : √((0 : ℝ) ^ 2 + 4 * 1) = 2 := by
    rw [show (0 : ℝ) ^ 2 + 4 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hpos_root : saddlePosRoot 0 1 = 1 := by rw [saddlePosRoot_apply, hsqrt4]; ring
  have hneg_root : saddleNegRoot 0 1 = -1 := by rw [saddleNegRoot_apply, hsqrt4]; ring
  refine ⟨hpos_root, hneg_root, ?_⟩
  let s₁ : ℝ → ℝ := fun t ↦ exp (-t)
  let w₁ : ℝ → ℝ := fun t ↦ -exp (-t)
  let s₂ : ℝ → ℝ := fun t ↦ 3 / 2 * exp (-t) - 1 / 2 * exp t
  let w₂ : ℝ → ℝ := fun t ↦ -(3 / 2) * exp (-t) - 1 / 2 * exp t
  have hs₁ : ∀ t, HasDerivAt s₁ (w₁ t) t := fun t ↦
    ((hasDerivAt_neg t).exp).congr_deriv (by simp [w₁])
  have hw₁ : ∀ t, HasDerivAt w₁ (-(0 : ℝ) * w₁ t + 1 * s₁ t) t := fun t ↦
    (((hasDerivAt_neg t).exp).neg).congr_deriv (by simp [s₁, w₁])
  have hs₂ : ∀ t, HasDerivAt s₂ (w₂ t) t := fun t ↦
    ((((hasDerivAt_neg t).exp).const_mul (3 / 2)).sub
      ((hasDerivAt_exp t).const_mul (1 / 2))).congr_deriv (by simp only [w₂]; ring)
  have hw₂ : ∀ t, HasDerivAt w₂ (-(0 : ℝ) * w₂ t + 1 * s₂ t) t := fun t ↦
    ((((hasDerivAt_neg t).exp).const_mul (-(3 / 2))).sub
      ((hasDerivAt_exp t).const_mul (1 / 2))).congr_deriv (by simp only [s₂]; ring)
  have hs₁0 : s₁ 0 = 1 := by simp [s₁]
  have hw₁0 : w₁ 0 = -1 := by simp [w₁]
  have hs₂0 : s₂ 0 = 1 := by simp only [s₂, neg_zero, exp_zero]; ring
  have hw₂0 : w₂ 0 = -2 := by simp only [w₂, neg_zero, exp_zero]; ring
  have hs₁_pos : ∀ t ≥ 0, 0 < s₁ t :=
    (saddle_pos_forall_nonneg_iff zero_lt_one hs₁ hw₁ (by rw [hs₁0]; exact zero_lt_one)).mpr
      (by rw [hneg_root, hs₁0, hw₁0]; norm_num)
  obtain ⟨htStar_pos, hs₂_zero, -⟩ := saddleZeroTime_pos_and_eq_zero zero_lt_one hs₂ hw₂
    (by rw [hs₂0]; exact zero_lt_one) (by rw [hneg_root, hs₂0, hw₂0]; norm_num)
  rw [hs₂0, hw₂0] at htStar_pos hs₂_zero
  have htStar_val : saddleZeroTime 0 1 1 (-2) = Real.log 3 / 2 := by
    rw [saddleZeroTime_apply, saddleNegCoord_apply, saddlePosCoord_apply,
      hpos_root, hneg_root, hsqrt4]
    norm_num
  exact ⟨s₁, w₁, s₂, w₂, hs₁, hw₁, hs₁0, hw₁0, hs₁_pos, hs₂, hw₂, hs₂0, hw₂0,
    htStar_pos, htStar_val, hs₂_zero⟩

/-- **Concrete `[Nontrivial]` underdamped half-period witness** (`ν = 0`, `c = 1`, `s₀ = 2`,
`w₀ = 0`): `ω_d = 1`, `s(π) = 0`, `w(π) = 0`, and `w(t) < 0` on `(0, π)`. -/
theorem shiftedUnderdamped_unit_witness :
    underdampedFreq 0 1 = 1 ∧
      shiftedUnderdampedSol 0 1 2 0 0 = 2 ∧
      shiftedUnderdampedSol 0 1 2 0 π = 0 ∧
      shiftedUnderdampedVel 0 1 2 0 π = 0 ∧
      ∀ t ∈ Ioo 0 π, shiftedUnderdampedVel 0 1 2 0 t < 0 := by
  have hω : underdampedFreq 0 1 = 1 := by rw [underdampedFreq_apply]; norm_num
  have hlt : (0 : ℝ) < 2 * √1 := by norm_num
  have hsol_pi : shiftedUnderdampedSol 0 1 2 0 π = 0 := by
    have h := shiftedUnderdampedSol_halfPeriod_sub le_rfl hlt 2 0
    rw [hω, div_one] at h
    simp only [one_div, inv_one, neg_zero, zero_div, zero_mul, exp_zero] at h
    linarith
  have hvel_pi : shiftedUnderdampedVel 0 1 2 0 π = 0 := by
    have h := shiftedUnderdampedVel_halfPeriod le_rfl hlt 2 0
    rwa [hω, div_one, mul_zero] at h
  refine ⟨hω, shiftedUnderdampedSol_zero 0 1 2 0, hsol_pi, hvel_pi, fun t ht ↦ ?_⟩
  refine shiftedUnderdampedVel_neg_on_Ioo_of_gt le_rfl hlt (by norm_num) ?_
  rwa [hω, div_one]

/-- **Concrete `[Nontrivial]` elliptic integral evaluation** (`c = 1`, `a = 2`):
`∫ s in (0 : ℝ)..2, 1 / √((2 - s) * s) = π`. -/
theorem integral_inv_sqrt_two_sub_mul_self :
    ∫ s in (0 : ℝ)..2, 1 / √((2 - s) * s) = π := by
  have h := integral_inv_sqrt_quad_elliptic (c := 1) (a := 2) zero_lt_one (by norm_num)
  norm_num at h
  refine Eq.trans (intervalIntegral.integral_congr fun s _ ↦ ?_) h
  rw [one_div, show (2 - s) * s = (2 - s) * (2 + s - 2) by ring]

end BarrierComparisonAndWitnesses

end ODE

end
