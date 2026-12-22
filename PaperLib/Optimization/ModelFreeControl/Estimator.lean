/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.ModelFreeControl.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sliding-Window Algebraic and Closed-Loop Boxcar Estimators for Model-Free Control

This module formalizes the two real-time remainder estimators `Fhat` for the first-order
ultra-local model `y' = F + α * u` and their low-pass filtering properties:

1. **Quadratic probability kernel and sliding-window algebraic estimator**:
   `Dynamics.mfcAlgebraicKernel` (`w_τ(s) = 6 s (τ - s) / τ ^ 3`) and
   `Dynamics.mfcAlgebraicEst` over `[t - τ, t]`, together with the equivalent unshifted-variable
   representation (`Dynamics.mfcAlgebraicEst_eq_intervalIntegral`), unit-mass and lag-moment
   identities, exact control cancellation (`Dynamics.mfcAlgebraicEst_eq_kernel_integral`), exact
   constant-`F` recovery (`Dynamics.mfcAlgebraicEst_eq_const`), `L^∞` unit gain, `L`-Lipschitz
   tracking error `≤ L * τ / 2`, and quadratic `O(1 / (ω * τ)^2)` sinusoidal roll-off
   (`Dynamics.abs_mfcAlgebraicEst_sin_le`).
2. **Boxcar moving-average filter and closed-loop iP estimator**:
   `Dynamics.boxcarFilter` and `Dynamics.mfcBoxcarEst`, exact closed-loop residual identity
   `Dynamics.mfcBoxcarEst_eq_boxcarFilter_sub`, ideal closed-loop cancellation
   `Dynamics.mfcBoxcarEst_eq_boxcarFilter_of_closedLoop`, constant recovery, `L^∞` unit gain,
   `L`-Lipschitz error `≤ L * τ / 2`, and `O(1 / (|ω| * τ))` sinusoidal attenuation
   (`Dynamics.abs_boxcarFilter_sin_le`).
3. **Non-vacuity witness**:
   `Dynamics.exists_mfcAlgebraicEst_linear_witness` verifying exact cancellation and exact
   `1`-Lipschitz bias `τ / 2` on `y(t) = t ^ 2 / 2 + 3 * t` (`F(t) = t`, `α = 3`, `u ≡ 1`).

## Main declarations

* `Dynamics.mfcAlgebraicKernel`, `Dynamics.mfcAlgebraicKernel_def`,
  `Dynamics.mfcAlgebraicKernel_apply`, `Dynamics.continuous_mfcAlgebraicKernel`,
  `Dynamics.mfcAlgebraicKernel_nonneg`, `Dynamics.integral_mfcAlgebraicKernel_eq_one`,
  `Dynamics.integral_tau_sub_mul_mfcAlgebraicKernel`.
* `Dynamics.mfcAlgebraicEst`, `Dynamics.mfcAlgebraicEst_def`, `Dynamics.mfcAlgebraicEst_apply`,
  `Dynamics.mfcAlgebraicEst_eq_intervalIntegral`, `Dynamics.mfcAlgebraicEst_eq_at_window`,
  `Dynamics.mfcAlgebraicEst_eq_kernel_integral`, `Dynamics.mfcAlgebraicEst_eq_const`,
  `Dynamics.abs_mfcAlgebraicEst_le`, `Dynamics.abs_mfcAlgebraicEst_sub_le_of_lipschitz`,
  `Dynamics.abs_mfcAlgebraicEst_sin_le`.
* `Dynamics.boxcarFilter`, `Dynamics.boxcarFilter_def`, `Dynamics.boxcarFilter_apply`,
  `Dynamics.mfcBoxcarEst`, `Dynamics.mfcBoxcarEst_def`, `Dynamics.mfcBoxcarEst_apply`,
  `Dynamics.mfcBoxcarEst_eq_boxcarFilter_sub`,
  `Dynamics.mfcBoxcarEst_eq_boxcarFilter_of_closedLoop`,
  `Dynamics.mfcBoxcarEst_eq_const_of_closedLoop`, `Dynamics.boxcarFilter_const`,
  `Dynamics.abs_boxcarFilter_le`, `Dynamics.abs_boxcarFilter_sub_le_of_lipschitz`,
  `Dynamics.abs_boxcarFilter_sin_le`.
* `Dynamics.exists_mfcAlgebraicEst_linear_witness`.

## References

* Ouassim Bara, Mohammad Olama, Seddik Djouadi, Teja Kuruganti, Michel Fliess, et al.,
  *Model-free Load Control for High Penetration of Solar Photovoltaic Generation*,
  arXiv:1707.02518 (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set

namespace Dynamics

/-! ### 1. Quadratic Estimation Kernel and Algebraic Estimator -/

section AlgebraicEstimator

/-- Quadratic probability kernel `w_τ(s) = 6 * s * (τ - s) / τ ^ 3` on `[0, τ]`. -/
noncomputable def mfcAlgebraicKernel (τ s : ℝ) : ℝ :=
  6 * s * (τ - s) / τ ^ 3

/-- Definitional expression for `Dynamics.mfcAlgebraicKernel`. -/
theorem mfcAlgebraicKernel_def (τ s : ℝ) :
    mfcAlgebraicKernel τ s = 6 * s * (τ - s) / τ ^ 3 := by rfl

/-- Pointwise evaluation of `Dynamics.mfcAlgebraicKernel`. -/
@[simp, grind =]
lemma mfcAlgebraicKernel_apply (τ s : ℝ) :
    mfcAlgebraicKernel τ s = 6 * s * (τ - s) / τ ^ 3 := by rfl

/-- Continuity of `s ↦ Dynamics.mfcAlgebraicKernel τ s` on `ℝ`. -/
@[fun_prop]
theorem continuous_mfcAlgebraicKernel (τ : ℝ) : Continuous (mfcAlgebraicKernel τ) := by
  have hfun : mfcAlgebraicKernel τ = fun s ↦ 6 * s * (τ - s) / τ ^ 3 := rfl
  rw [hfun]
  fun_prop

/-- Nonnegativity of `Dynamics.mfcAlgebraicKernel τ s` on `[0, τ]` when `0 < τ`. -/
theorem mfcAlgebraicKernel_nonneg {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Icc 0 τ) :
    0 ≤ mfcAlgebraicKernel τ s := by
  rw [mfcAlgebraicKernel_apply]
  have hs0 : 0 ≤ s := hs.1
  have hsτ : 0 ≤ τ - s := sub_nonneg.mpr hs.2
  positivity

/-- Unit mass of `Dynamics.mfcAlgebraicKernel τ` on `[0, τ]` for every `τ ≠ 0`. -/
theorem integral_mfcAlgebraicKernel_eq_one {τ : ℝ} (hτ : τ ≠ 0) :
    ∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s = 1 := by
  let P : ℝ → ℝ := fun s ↦ (3 * τ * s ^ 2 - 2 * s ^ 3) / τ ^ 3
  have hP : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt P (mfcAlgebraicKernel τ s) s := fun s _ ↦ by
    have hd : HasDerivAt P
        ((3 * τ * ((2 : ℕ) * s ^ (2 - 1)) - 2 * ((3 : ℕ) * s ^ (3 - 1))) / τ ^ 3) s :=
      ((((hasDerivAt_pow 2 s).const_mul (3 * τ)).sub
        ((hasDerivAt_pow 3 s).const_mul 2)).div_const (τ ^ 3))
    refine hd.congr_deriv ?_
    rw [mfcAlgebraicKernel_apply]
    ring
  have hint : IntervalIntegrable (mfcAlgebraicKernel τ) volume 0 τ :=
    (continuous_mfcAlgebraicKernel τ).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint]
  dsimp only [P]
  field_simp [hτ]
  ring

/-- First lag moment of `Dynamics.mfcAlgebraicKernel τ` on `[0, τ]`:
`∫ s in 0..τ, (τ - s) * mfcAlgebraicKernel τ s = τ / 2`. -/
theorem integral_tau_sub_mul_mfcAlgebraicKernel {τ : ℝ} (hτ : τ ≠ 0) :
    ∫ s in (0 : ℝ)..τ, (τ - s) * mfcAlgebraicKernel τ s = τ / 2 := by
  let P : ℝ → ℝ := fun s ↦ (3 * τ ^ 2 * s ^ 2 - 4 * τ * s ^ 3 + (3 / 2 : ℝ) * s ^ 4) / τ ^ 3
  have hP : ∀ s ∈ uIcc (0 : ℝ) τ,
      HasDerivAt P ((τ - s) * mfcAlgebraicKernel τ s) s := fun s _ ↦ by
    have hd : HasDerivAt P
        ((3 * τ ^ 2 * ((2 : ℕ) * s ^ (2 - 1)) - 4 * τ * ((3 : ℕ) * s ^ (3 - 1)) +
          (3 / 2 : ℝ) * ((4 : ℕ) * s ^ (4 - 1))) / τ ^ 3) s :=
      ((((hasDerivAt_pow 2 s).const_mul (3 * τ ^ 2)).sub
        ((hasDerivAt_pow 3 s).const_mul (4 * τ))).add
        ((hasDerivAt_pow 4 s).const_mul (3 / 2 : ℝ))).div_const (τ ^ 3)
    refine hd.congr_deriv ?_
    rw [mfcAlgebraicKernel_apply]
    ring
  have hint : IntervalIntegrable (fun s ↦ (τ - s) * mfcAlgebraicKernel τ s) volume 0 τ :=
    ((continuous_const.sub continuous_id).mul
      (continuous_mfcAlgebraicKernel τ)).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint]
  dsimp only [P]
  field_simp [hτ]
  ring

/-- **Sliding-window algebraic remainder estimator** over `[t - τ, t]`:
`mfcAlgebraicEst α τ y u t = -(6 / τ ^ 3) * ∫ s in 0..τ, (τ - 2 * s) * y (t - τ + s) +
  α * s * (τ - s) * u (t - τ + s)`. -/
noncomputable def mfcAlgebraicEst (α τ : ℝ) (y u : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(6 / τ ^ 3) *
    ∫ s in (0 : ℝ)..τ, (τ - 2 * s) * y (t - τ + s) + α * s * (τ - s) * u (t - τ + s)

/-- Definitional expression for `Dynamics.mfcAlgebraicEst`. -/
theorem mfcAlgebraicEst_def (α τ : ℝ) (y u : ℝ → ℝ) (t : ℝ) :
    mfcAlgebraicEst α τ y u t =
      -(6 / τ ^ 3) *
        ∫ s in (0 : ℝ)..τ, (τ - 2 * s) * y (t - τ + s) + α * s * (τ - s) * u (t - τ + s) := by
  rfl

/-- Pointwise evaluation of `Dynamics.mfcAlgebraicEst`. -/
@[simp, grind =]
lemma mfcAlgebraicEst_apply (α τ : ℝ) (y u : ℝ → ℝ) (t : ℝ) :
    mfcAlgebraicEst α τ y u t =
      -(6 / τ ^ 3) *
        ∫ s in (0 : ℝ)..τ, (τ - 2 * s) * y (t - τ + s) + α * s * (τ - s) * u (t - τ + s) := by
  rfl

/-- Equivalent unshifted-variable window representation of `Dynamics.mfcAlgebraicEst` on
`[t - τ, t]`. -/
theorem mfcAlgebraicEst_eq_intervalIntegral (α τ : ℝ) (y u : ℝ → ℝ) (t : ℝ) :
    mfcAlgebraicEst α τ y u t =
      -(6 / τ ^ 3) *
        ∫ σ in (t - τ)..t,
          (2 * t - τ - 2 * σ) * y σ + α * (σ - t + τ) * (t - σ) * u σ := by
  rw [mfcAlgebraicEst_apply]
  congr 1
  let g : ℝ → ℝ := fun σ ↦ (2 * t - τ - 2 * σ) * y σ + α * (σ - t + τ) * (t - σ) * u σ
  have hsub := intervalIntegral.integral_comp_add_left g (t - τ) (a := (0 : ℝ)) (b := τ)
  have hfun : (fun s : ℝ ↦ g (t - τ + s)) =
      fun s ↦ (τ - 2 * s) * y (t - τ + s) + α * s * (τ - s) * u (t - τ + s) := by
    ext s
    dsimp only [g]
    ring_nf
  rw [hfun] at hsub
  dsimp only [g] at hsub
  simpa only [add_zero, sub_add_cancel] using hsub

/-- At `t = τ`, `Dynamics.mfcAlgebraicEst` reduces to the origin-anchored `[0, τ]` formula. -/
theorem mfcAlgebraicEst_eq_at_window (α τ : ℝ) (y u : ℝ → ℝ) :
    mfcAlgebraicEst α τ y u τ =
      -(6 / τ ^ 3) * ∫ σ in (0 : ℝ)..τ, (τ - 2 * σ) * y σ + α * σ * (τ - σ) * u σ := by
  rw [mfcAlgebraicEst_apply]
  simp only [sub_self, zero_add]

private lemma intervalIntegrable_shift_add {g : ℝ → ℝ} {t τ : ℝ}
    (hg : IntervalIntegrable g volume (t - τ) t) :
    IntervalIntegrable (fun s ↦ g (t - τ + s)) volume 0 τ := by
  have h1 := hg.comp_add_right (t - τ)
  have hfun : (fun s : ℝ ↦ g (s + (t - τ))) = fun s ↦ g (t - τ + s) := by
    ext s; rw [add_comm]
  rw [hfun] at h1
  simpa only [sub_self, sub_sub_cancel] using h1

/-- **Control cancellation and kernel average identity**: if `0 < τ`, `y` is continuous on
`[t - τ, t]`, `IsUltraLocalSolOn F α u y (Ioo (t - τ) t)`, and both `F` and `u` are interval
integrable on `[t - τ, t]`, then
`mfcAlgebraicEst α τ y u t = ∫ s in 0..τ, mfcAlgebraicKernel τ s * F (t - τ + s)`. -/
theorem mfcAlgebraicEst_eq_kernel_integral {F u y : ℝ → ℝ} {α τ t : ℝ} (hτ : 0 < τ)
    (hy_cont : ContinuousOn y (Icc (t - τ) t))
    (hy_sol : IsUltraLocalSolOn F α u y (Ioo (t - τ) t))
    (hF_int : IntervalIntegrable F volume (t - τ) t)
    (hu_int : IntervalIntegrable u volume (t - τ) t) :
    mfcAlgebraicEst α τ y u t =
      ∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * F (t - τ + s) := by
  have hy_shift_cont : ContinuousOn (fun s ↦ y (t - τ + s)) (Icc 0 τ) := by
    refine hy_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦ ?_
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hF_shift_int : IntervalIntegrable (fun s ↦ F (t - τ + s)) volume 0 τ :=
    intervalIntegrable_shift_add hF_int
  have hu_shift_int : IntervalIntegrable (fun s ↦ u (t - τ + s)) volume 0 τ :=
    intervalIntegrable_shift_add hu_int
  let q : ℝ → ℝ := fun s ↦ s * (τ - s) * y (t - τ + s)
  have hq_cont : ContinuousOn q (Icc 0 τ) :=
    ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn).mul hy_shift_cont
  have hq_deriv : ∀ s ∈ Ioo (0 : ℝ) τ, HasDerivAt q
      ((τ - 2 * s) * y (t - τ + s) +
        s * (τ - s) * (F (t - τ + s) + α * u (t - τ + s))) s := fun s hs ↦ by
    have hp : HasDerivAt (fun r : ℝ ↦ r * (τ - r)) (τ - 2 * s) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r) 1 s := hasDerivAt_id s
      have h2 : HasDerivAt (fun r : ℝ ↦ τ - r) (-1) s := by
        simpa using (hasDerivAt_const s τ).fun_sub (hasDerivAt_id s)
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hy_s : HasDerivAt (fun r : ℝ ↦ y (t - τ + r)) (F (t - τ + s) + α * u (t - τ + s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ t - τ + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add (t - τ)
      have hmem : t - τ + s ∈ Ioo (t - τ) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa only [Function.comp_def, mul_one] using (hy_sol (t - τ + s) hmem).comp s hlin
    exact hp.mul hy_s
  have h1_int : IntervalIntegrable (fun s ↦ (τ - 2 * s) * y (t - τ + s)) volume 0 τ :=
    (((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn).mul
      hy_shift_cont).intervalIntegrable_of_Icc hτ.le
  have hF_mul_int : IntervalIntegrable (fun s ↦ s * (τ - s) * F (t - τ + s)) volume 0 τ :=
    hF_shift_int.continuousOn_mul (by fun_prop)
  have hu_mul_int : IntervalIntegrable (fun s ↦ α * s * (τ - s) * u (t - τ + s)) volume 0 τ := by
    have hmul : IntervalIntegrable (fun s ↦ (α * s * (τ - s)) * u (t - τ + s)) volume 0 τ :=
      hu_shift_int.continuousOn_mul (g := fun s ↦ α * s * (τ - s)) (by fun_prop)
    simpa only [mul_assoc] using hmul
  have hq'_int : IntervalIntegrable
      (fun s ↦ (τ - 2 * s) * y (t - τ + s) +
        s * (τ - s) * (F (t - τ + s) + α * u (t - τ + s))) volume 0 τ := by
    rw [show (fun s ↦ (τ - 2 * s) * y (t - τ + s) +
          s * (τ - s) * (F (t - τ + s) + α * u (t - τ + s))) =
        fun s ↦ (τ - 2 * s) * y (t - τ + s) +
          (s * (τ - s) * F (t - τ + s) + α * s * (τ - s) * u (t - τ + s)) from
        funext fun s ↦ by ring]
    exact h1_int.add (hF_mul_int.add hu_mul_int)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le hq_cont hq_deriv hq'_int
  have hq0 : q 0 = 0 := by simp [q]
  have hqτ : q τ = 0 := by simp [q]
  rw [hqτ, hq0, sub_zero] at hftc
  have hsplit :
      (∫ s in (0 : ℝ)..τ, (τ - 2 * s) * y (t - τ + s) +
          s * (τ - s) * (F (t - τ + s) + α * u (t - τ + s))) =
        (∫ s in (0 : ℝ)..τ, (τ - 2 * s) * y (t - τ + s) + α * s * (τ - s) * u (t - τ + s)) +
          ∫ s in (0 : ℝ)..τ, s * (τ - s) * F (t - τ + s) := by
    have hcongr :
        (fun s ↦ (τ - 2 * s) * y (t - τ + s) +
            s * (τ - s) * (F (t - τ + s) + α * u (t - τ + s))) =
          fun s ↦ ((τ - 2 * s) * y (t - τ + s) + α * s * (τ - s) * u (t - τ + s)) +
            s * (τ - s) * F (t - τ + s) := funext fun s ↦ by ring
    rw [hcongr]
    exact intervalIntegral.integral_add (h1_int.add hu_mul_int) hF_mul_int
  have hneg :
      (∫ s in (0 : ℝ)..τ, (τ - 2 * s) * y (t - τ + s) + α * s * (τ - s) * u (t - τ + s)) =
        -(∫ s in (0 : ℝ)..τ, s * (τ - s) * F (t - τ + s)) := by
    linarith [hftc, hsplit]
  rw [mfcAlgebraicEst_apply, hneg, mul_neg, neg_mul, neg_neg,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [mfcAlgebraicKernel_apply]
  ring

/-- **Exact recovery of constant remainder `Φ`**: if `0 < τ`, `y` is continuous on `[t - τ, t]`,
`IsUltraLocalSolOn (fun _ ↦ Φ) α u y (Ioo (t - τ) t)`, and `u` is interval integrable on
`[t - τ, t]`, then `mfcAlgebraicEst α τ y u t = Φ`. -/
theorem mfcAlgebraicEst_eq_const {u y : ℝ → ℝ} {Φ α τ t : ℝ} (hτ : 0 < τ)
    (hy_cont : ContinuousOn y (Icc (t - τ) t))
    (hy_sol : IsUltraLocalSolOn (fun _ ↦ Φ) α u y (Ioo (t - τ) t))
    (hu_int : IntervalIntegrable u volume (t - τ) t) :
    mfcAlgebraicEst α τ y u t = Φ := by
  rw [mfcAlgebraicEst_eq_kernel_integral hτ hy_cont hy_sol intervalIntegrable_const hu_int,
    intervalIntegral.integral_mul_const, integral_mfcAlgebraicKernel_eq_one hτ.ne', one_mul]

/-- **Unit `L^∞` low-pass gain of `mfcAlgebraicEst`**: under the hypotheses of
`mfcAlgebraicEst_eq_kernel_integral`, if `|F σ| ≤ M` on `[t - τ, t]`, then
`|mfcAlgebraicEst α τ y u t| ≤ M`. -/
theorem abs_mfcAlgebraicEst_le {F u y : ℝ → ℝ} {α τ t M : ℝ} (hτ : 0 < τ)
    (hy_cont : ContinuousOn y (Icc (t - τ) t))
    (hy_sol : IsUltraLocalSolOn F α u y (Ioo (t - τ) t))
    (hF_int : IntervalIntegrable F volume (t - τ) t)
    (hu_int : IntervalIntegrable u volume (t - τ) t)
    (hM : ∀ σ ∈ Icc (t - τ) t, |F σ| ≤ M) :
    |mfcAlgebraicEst α τ y u t| ≤ M := by
  rw [mfcAlgebraicEst_eq_kernel_integral hτ hy_cont hy_sol hF_int hu_int]
  have hF_shift_int : IntervalIntegrable (fun s ↦ F (t - τ + s)) volume 0 τ :=
    intervalIntegrable_shift_add hF_int
  have hk_int : IntervalIntegrable (fun s ↦ mfcAlgebraicKernel τ s * F (t - τ + s)) volume 0 τ :=
    hF_shift_int.continuousOn_mul (by fun_prop)
  have hM_int : IntervalIntegrable (fun s ↦ mfcAlgebraicKernel τ s * M) volume 0 τ :=
    (by fun_prop : Continuous fun s ↦ mfcAlgebraicKernel τ s * M).intervalIntegrable 0 τ
  have hmono :
      (∫ s in (0 : ℝ)..τ, |mfcAlgebraicKernel τ s * F (t - τ + s)|) ≤
        ∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * M := by
    refine intervalIntegral.integral_mono_on hτ.le hk_int.abs hM_int fun s hs ↦ ?_
    have hk_nn := mfcAlgebraicKernel_nonneg hτ hs
    rw [abs_mul, abs_of_nonneg hk_nn]
    exact mul_le_mul_of_nonneg_left (hM (t - τ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩) hk_nn
  have hM_eval : (∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * M) = M := by
    rw [intervalIntegral.integral_mul_const, integral_mfcAlgebraicKernel_eq_one hτ.ne', one_mul]
  calc |∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * F (t - τ + s)|
    _ ≤ ∫ s in (0 : ℝ)..τ, |mfcAlgebraicKernel τ s * F (t - τ + s)| :=
        intervalIntegral.abs_integral_le_integral_abs hτ.le
    _ ≤ M := hmono.trans_eq hM_eval

/-- **`L`-Lipschitz estimation error bound `≤ L * τ / 2` for `mfcAlgebraicEst`**: under the
hypotheses of `mfcAlgebraicEst_eq_kernel_integral`, if `|F σ - F t| ≤ L * (t - σ)` on
`[t - τ, t]`, then `|mfcAlgebraicEst α τ y u t - F t| ≤ L * τ / 2`. -/
theorem abs_mfcAlgebraicEst_sub_le_of_lipschitz {F u y : ℝ → ℝ} {α τ t L : ℝ} (hτ : 0 < τ)
    (hy_cont : ContinuousOn y (Icc (t - τ) t))
    (hy_sol : IsUltraLocalSolOn F α u y (Ioo (t - τ) t))
    (hF_int : IntervalIntegrable F volume (t - τ) t)
    (hu_int : IntervalIntegrable u volume (t - τ) t)
    (hL : ∀ σ ∈ Icc (t - τ) t, |F σ - F t| ≤ L * (t - σ)) :
    |mfcAlgebraicEst α τ y u t - F t| ≤ L * τ / 2 := by
  rw [mfcAlgebraicEst_eq_kernel_integral hτ hy_cont hy_sol hF_int hu_int]
  have hF_shift_int : IntervalIntegrable (fun s ↦ F (t - τ + s)) volume 0 τ :=
    intervalIntegrable_shift_add hF_int
  have hk_int : IntervalIntegrable (fun s ↦ mfcAlgebraicKernel τ s * F (t - τ + s)) volume 0 τ :=
    hF_shift_int.continuousOn_mul (by fun_prop)
  have hconst_int : IntervalIntegrable (fun s ↦ mfcAlgebraicKernel τ s * F t) volume 0 τ :=
    (by fun_prop : Continuous fun s ↦ mfcAlgebraicKernel τ s * F t).intervalIntegrable 0 τ
  have hFt_eq : F t = ∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * F t := by
    rw [intervalIntegral.integral_mul_const, integral_mfcAlgebraicKernel_eq_one hτ.ne', one_mul]
  have hdiff :
      (∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * F (t - τ + s)) - F t =
        ∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * (F (t - τ + s) - F t) := by
    conv_lhs => rhs; rw [hFt_eq]
    rw [← intervalIntegral.integral_sub hk_int hconst_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  have hdiff_int : IntervalIntegrable
      (fun s ↦ mfcAlgebraicKernel τ s * (F (t - τ + s) - F t)) volume 0 τ := by
    rw [show (fun s ↦ mfcAlgebraicKernel τ s * (F (t - τ + s) - F t)) =
        fun s ↦ mfcAlgebraicKernel τ s * F (t - τ + s) - mfcAlgebraicKernel τ s * F t from
        funext fun s ↦ by ring]
    exact hk_int.sub hconst_int
  have hdom_int : IntervalIntegrable
      (fun s ↦ L * ((τ - s) * mfcAlgebraicKernel τ s)) volume 0 τ :=
    (by fun_prop : Continuous fun s ↦ L * ((τ - s) * mfcAlgebraicKernel τ s)).intervalIntegrable 0 τ
  have hmono :
      (∫ s in (0 : ℝ)..τ, |mfcAlgebraicKernel τ s * (F (t - τ + s) - F t)|) ≤
        ∫ s in (0 : ℝ)..τ, L * ((τ - s) * mfcAlgebraicKernel τ s) := by
    refine intervalIntegral.integral_mono_on hτ.le hdiff_int.abs hdom_int fun s hs ↦ ?_
    have hk_nn := mfcAlgebraicKernel_nonneg hτ hs
    rw [abs_mul, abs_of_nonneg hk_nn]
    have hmem : t - τ + s ∈ Icc (t - τ) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hstep := hL (t - τ + s) hmem
    have hsub : t - (t - τ + s) = τ - s := by ring
    rw [hsub] at hstep
    calc mfcAlgebraicKernel τ s * |F (t - τ + s) - F t|
      _ ≤ mfcAlgebraicKernel τ s * (L * (τ - s)) := mul_le_mul_of_nonneg_left hstep hk_nn
      _ = L * ((τ - s) * mfcAlgebraicKernel τ s) := by ring
  have hdom_eval :
      (∫ s in (0 : ℝ)..τ, L * ((τ - s) * mfcAlgebraicKernel τ s)) = L * τ / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_tau_sub_mul_mfcAlgebraicKernel hτ.ne']
    ring
  rw [hdiff]
  calc |∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * (F (t - τ + s) - F t)|
    _ ≤ ∫ s in (0 : ℝ)..τ, |mfcAlgebraicKernel τ s * (F (t - τ + s) - F t)| :=
        intervalIntegral.abs_integral_le_integral_abs hτ.le
    _ ≤ L * τ / 2 := hmono.trans_eq hdom_eval

/-- **High-frequency sinusoidal attenuation for `mfcAlgebraicEst` (low-pass property)**:
if `0 < τ`, `ω ≠ 0`, `F σ = A * Real.sin (ω * σ + φ)`, and `y` solves `IsUltraLocalSolOn F α u y`
on `(t - τ, t)` with `y` continuous on `[t - τ, t]` and `u` interval integrable on `[t - τ, t]`,
then `|mfcAlgebraicEst α τ y u t|` is bounded simultaneously by `|A|`, `3 * |A| / (|ω| * τ)`,
and `24 * |A| / (ω ^ 2 * τ ^ 2)`. -/
theorem abs_mfcAlgebraicEst_sin_le {u y : ℝ → ℝ} {α τ t A ω φ : ℝ} (hτ : 0 < τ) (hω : ω ≠ 0)
    (hy_cont : ContinuousOn y (Icc (t - τ) t))
    (hy_sol : IsUltraLocalSolOn (fun σ ↦ A * Real.sin (ω * σ + φ)) α u y (Ioo (t - τ) t))
    (hu_int : IntervalIntegrable u volume (t - τ) t) :
    |mfcAlgebraicEst α τ y u t| ≤ |A| ∧
      |mfcAlgebraicEst α τ y u t| ≤ 3 * |A| / (|ω| * τ) ∧
      |mfcAlgebraicEst α τ y u t| ≤ 24 * |A| / (ω ^ 2 * τ ^ 2) := by
  let F : ℝ → ℝ := fun σ ↦ A * Real.sin (ω * σ + φ)
  have hF_int : IntervalIntegrable F volume (t - τ) t :=
    (by fun_prop : Continuous F).intervalIntegrable (t - τ) t
  have hb1 : |mfcAlgebraicEst α τ y u t| ≤ |A| :=
    abs_mfcAlgebraicEst_le hτ hy_cont hy_sol hF_int hu_int fun σ _ ↦ by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg A) (Real.abs_sin_le_one _)
  have hker := mfcAlgebraicEst_eq_kernel_integral hτ hy_cont hy_sol hF_int hu_int
  let w' : ℝ → ℝ := fun s ↦ 6 * (τ - 2 * s) / τ ^ 3
  let h : ℝ → ℝ := fun s ↦ -(mfcAlgebraicKernel τ s) * (A / ω) * Real.cos (ω * (t - τ + s) + φ)
  have hw_deriv : ∀ s : ℝ, HasDerivAt (mfcAlgebraicKernel τ) (w' s) s := fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ (6 * τ * r - 6 * r ^ 2) / τ ^ 3)
        ((6 * τ * 1 - 6 * ((2 : ℕ) * s ^ (2 - 1))) / τ ^ 3) s :=
      ((((hasDerivAt_id s).const_mul (6 * τ)).fun_sub
        ((hasDerivAt_pow 2 s).const_mul 6)).div_const (τ ^ 3))
    have hfun : (fun r : ℝ ↦ (6 * τ * r - 6 * r ^ 2) / τ ^ 3) = mfcAlgebraicKernel τ :=
      funext fun r ↦ by rw [mfcAlgebraicKernel_apply]; ring
    rw [hfun] at hd
    refine hd.congr_deriv ?_
    dsimp only [w']
    ring
  have hh_deriv : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt h
      (-w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ) +
        mfcAlgebraicKernel τ s * (A * Real.sin (ω * (t - τ + s) + φ))) s := fun s _ ↦ by
    have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (ω * (t - τ + r) + φ))
        (-Real.sin (ω * (t - τ + s) + φ) * ω) s := by
      have harg : HasDerivAt (fun r : ℝ ↦ ω * (t - τ + r) + φ) ω s := by
        simpa using ((((hasDerivAt_id s).const_add (t - τ)).const_mul ω).add_const φ)
      exact (Real.hasDerivAt_cos _).comp s harg
    have hleft : HasDerivAt (fun r : ℝ ↦ -(mfcAlgebraicKernel τ r) * (A / ω))
        (-w' s * (A / ω)) s := by
      have hconst := (hw_deriv s).const_mul (-(A / ω))
      have hfun : (fun r : ℝ ↦ -(A / ω) * mfcAlgebraicKernel τ r) =
          fun r : ℝ ↦ -(mfcAlgebraicKernel τ r) * (A / ω) :=
        funext fun r ↦ by ring
      rw [hfun] at hconst
      refine hconst.congr_deriv ?_
      ring
    have hprod := hleft.mul hcos
    refine hprod.congr_deriv ?_
    field_simp [hω]
  have h1_eq : (∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * (A * Real.sin (ω * (t - τ + s) + φ))) =
      ∫ s in (0 : ℝ)..τ, w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ) := by
    have hint_h' : IntervalIntegrable
        (fun s ↦ -w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ) +
          mfcAlgebraicKernel τ s * (A * Real.sin (ω * (t - τ + s) + φ))) volume 0 τ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv hint_h'
    have hh0 : h 0 = 0 := by simp [h, mfcAlgebraicKernel_apply]
    have hhτ : h τ = 0 := by simp [h, mfcAlgebraicKernel_apply]
    rw [hhτ, hh0, sub_zero] at hftc
    have hint_neg : IntervalIntegrable
        (fun s ↦ -(w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ))) volume 0 τ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 τ
    have hint_pos : IntervalIntegrable
        (fun s ↦ mfcAlgebraicKernel τ s * (A * Real.sin (ω * (t - τ + s) + φ))) volume 0 τ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 τ
    have hcongr : (fun s ↦ -w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ) +
          mfcAlgebraicKernel τ s * (A * Real.sin (ω * (t - τ + s) + φ))) =
        fun s ↦ -(w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ)) +
          mfcAlgebraicKernel τ s * (A * Real.sin (ω * (t - τ + s) + φ)) :=
      funext fun s ↦ by ring
    rw [hcongr, intervalIntegral.integral_add hint_neg hint_pos,
      intervalIntegral.integral_neg] at hftc
    linarith
  have hw'_abs_int : (∫ s in (0 : ℝ)..τ, |w' s|) = 3 / τ := by
    have hsplit : (∫ s in (0 : ℝ)..τ / 2, |w' s|) + (∫ s in (τ / 2)..τ, |w' s|) =
        ∫ s in (0 : ℝ)..τ, |w' s| :=
      intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun s ↦ |w' s|).intervalIntegrable 0 (τ / 2))
        ((by fun_prop : Continuous fun s ↦ |w' s|).intervalIntegrable (τ / 2) τ)
    have hL : (∫ s in (0 : ℝ)..τ / 2, |w' s|) = 3 / (2 * τ) := by
      have hcongr : (∫ s in (0 : ℝ)..τ / 2, |w' s|) = ∫ s in (0 : ℝ)..τ / 2, w' s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ τ / 2)] at hs
        have hnn : 0 ≤ w' s := by
          dsimp only [w']
          have : 0 ≤ τ - 2 * s := by linarith [hs.2]
          positivity
        exact abs_of_nonneg hnn
      rw [hcongr, integral_eq_sub_of_hasDerivAt_w' (τ := τ) 0 (τ / 2) hτ.ne',
        mfcAlgebraicKernel_apply, mfcAlgebraicKernel_apply]
      field_simp [hτ.ne']
      ring
    have hR : (∫ s in (τ / 2)..τ, |w' s|) = 3 / (2 * τ) := by
      have hcongr : (∫ s in (τ / 2)..τ, |w' s|) = ∫ s in (τ / 2)..τ, -w' s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by linarith : τ / 2 ≤ τ)] at hs
        have hnp : w' s ≤ 0 := by
          dsimp only [w']
          have h1 : τ - 2 * s ≤ 0 := by linarith [hs.1]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h1)
            (by positivity)
        exact abs_of_nonpos hnp
      rw [hcongr, intervalIntegral.integral_neg,
        integral_eq_sub_of_hasDerivAt_w' (τ := τ) (τ / 2) τ hτ.ne', mfcAlgebraicKernel_apply,
        mfcAlgebraicKernel_apply]
      field_simp [hτ.ne']
      ring
    rw [← hsplit, hL, hR]
    field_simp [hτ.ne']
    ring
  have hb2 : |∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * F (t - τ + s)| ≤
      3 * |A| / (|ω| * τ) := by
    have hcongr : (∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * F (t - τ + s)) =
        ∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * (A * Real.sin (ω * (t - τ + s) + φ)) := rfl
    rw [hcongr, h1_eq]
    have hint1 : IntervalIntegrable
        (fun s ↦ w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ)) volume 0 τ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 τ
    have hint2 : IntervalIntegrable (fun s ↦ |w' s| * (|A| / |ω|)) volume 0 τ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 τ
    have hmono :
        (∫ s in (0 : ℝ)..τ, |w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ)|) ≤
          ∫ s in (0 : ℝ)..τ, |w' s| * (|A| / |ω|) := by
      refine intervalIntegral.integral_mono_on hτ.le hint1.abs hint2 fun s _ ↦ ?_
      rw [abs_mul, abs_mul, show |A / ω| = |A| / |ω| from abs_div A ω]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    calc |∫ s in (0 : ℝ)..τ, w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ)|
      _ ≤ ∫ s in (0 : ℝ)..τ, |w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ)| :=
          intervalIntegral.abs_integral_le_integral_abs hτ.le
      _ ≤ ∫ s in (0 : ℝ)..τ, |w' s| * (|A| / |ω|) := hmono
      _ = (∫ s in (0 : ℝ)..τ, |w' s|) * (|A| / |ω|) := intervalIntegral.integral_mul_const _ _
      _ = (3 / τ) * (|A| / |ω|) := by rw [hw'_abs_int]
      _ = 3 * |A| / (|ω| * τ) := by ring
  let g : ℝ → ℝ := fun s ↦ w' s * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ)
  have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt g
      (-(12 / τ ^ 3) * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ) +
        w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ)) s := fun s _ ↦ by
    have hw'd : HasDerivAt w' (-(12 / τ ^ 3)) s := by
      have hd : HasDerivAt (fun r : ℝ ↦ (6 * τ - 12 * r) / τ ^ 3) (-12 / τ ^ 3) s := by
        simpa using (((hasDerivAt_const s (6 * τ)).sub
          ((hasDerivAt_id s).const_mul 12)).div_const (τ ^ 3))
      have hfun : (fun r : ℝ ↦ (6 * τ - 12 * r) / τ ^ 3) = w' := funext fun r ↦ by
        dsimp only [w']; ring
      rw [hfun] at hd
      refine hd.congr_deriv ?_
      ring
    have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (ω * (t - τ + r) + φ))
        (Real.cos (ω * (t - τ + s) + φ) * ω) s := by
      have harg : HasDerivAt (fun r : ℝ ↦ ω * (t - τ + r) + φ) ω s := by
        simpa using ((((hasDerivAt_id s).const_add (t - τ)).const_mul ω).add_const φ)
      exact (Real.hasDerivAt_sin _).comp s harg
    refine ((hw'd.mul_const (A / ω ^ 2)).mul hsin).congr_deriv ?_
    field_simp [hω]
  have h2_eq : (∫ s in (0 : ℝ)..τ, w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ)) =
      g τ - g 0 +
        ∫ s in (0 : ℝ)..τ, (12 / τ ^ 3) * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ) := by
    have hint_g' : IntervalIntegrable
        (fun s ↦ -(12 / τ ^ 3) * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ) +
          w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ)) volume 0 τ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_g'
    have hint_a : IntervalIntegrable
        (fun s ↦ -((12 / τ ^ 3) * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ))) volume 0 τ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 τ
    have hint_b : IntervalIntegrable
        (fun s ↦ w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ)) volume 0 τ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 τ
    have hcongr : (fun s ↦ -(12 / τ ^ 3) * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ) +
          w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ)) =
        fun s ↦ -((12 / τ ^ 3) * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ)) +
          w' s * (A / ω) * Real.cos (ω * (t - τ + s) + φ) :=
      funext fun s ↦ by ring
    rw [hcongr, intervalIntegral.integral_add hint_a hint_b, intervalIntegral.integral_neg] at hftc
    linarith
  have hg_bd : |g τ - g 0| ≤ 12 * |A| / (ω ^ 2 * τ ^ 2) := by
    have hw'_0 : |w' 0| = 6 / τ ^ 2 := by
      dsimp only [w']
      have h0 : 6 * (τ - 2 * 0) / τ ^ 3 = 6 / τ ^ 2 := by field_simp [hτ.ne']; ring
      rw [h0, abs_of_pos (by positivity)]
    have hw'_τ : |w' τ| = 6 / τ ^ 2 := by
      dsimp only [w']
      have hτe : 6 * (τ - 2 * τ) / τ ^ 3 = -(6 / τ ^ 2) := by field_simp [hτ.ne']; ring
      rw [hτe, abs_neg, abs_of_pos (by positivity)]
    have hg0 : |g 0| ≤ 6 * |A| / (ω ^ 2 * τ ^ 2) := by
      dsimp only [g]
      rw [abs_mul, abs_mul, hw'_0, abs_div, abs_sq]
      calc (6 / τ ^ 2) * (|A| / ω ^ 2) * |Real.sin (ω * (t - τ + 0) + φ)|
        _ ≤ (6 / τ ^ 2) * (|A| / ω ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = 6 * |A| / (ω ^ 2 * τ ^ 2) := by ring
    have hgτ : |g τ| ≤ 6 * |A| / (ω ^ 2 * τ ^ 2) := by
      dsimp only [g]
      rw [abs_mul, abs_mul, hw'_τ, abs_div, abs_sq]
      calc (6 / τ ^ 2) * (|A| / ω ^ 2) * |Real.sin (ω * (t - τ + τ) + φ)|
        _ ≤ (6 / τ ^ 2) * (|A| / ω ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = 6 * |A| / (ω ^ 2 * τ ^ 2) := by ring
    calc |g τ - g 0| ≤ |g τ| + |g 0| := abs_sub _ _
      _ ≤ 6 * |A| / (ω ^ 2 * τ ^ 2) + 6 * |A| / (ω ^ 2 * τ ^ 2) := add_le_add hgτ hg0
      _ = 12 * |A| / (ω ^ 2 * τ ^ 2) := by ring
  have hint_tail :
      |∫ s in (0 : ℝ)..τ, (12 / τ ^ 3) * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ)| ≤
        12 * |A| / (ω ^ 2 * τ ^ 2) := by
    have hnorm : ‖∫ s in (0 : ℝ)..τ, (12 / τ ^ 3) * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ)‖ ≤
        ((12 / τ ^ 3) * (|A| / ω ^ 2)) * |τ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 12 / τ ^ 3),
        abs_div, abs_sq]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hτ] at hnorm
    calc |∫ s in (0 : ℝ)..τ, (12 / τ ^ 3) * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ)|
      _ ≤ ((12 / τ ^ 3) * (|A| / ω ^ 2)) * τ := hnorm
      _ = 12 * |A| / (ω ^ 2 * τ ^ 2) := by field_simp [hτ.ne']
  have hb3 : |∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * F (t - τ + s)| ≤
      24 * |A| / (ω ^ 2 * τ ^ 2) := by
    have hcongr : (∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * F (t - τ + s)) =
        ∫ s in (0 : ℝ)..τ, mfcAlgebraicKernel τ s * (A * Real.sin (ω * (t - τ + s) + φ)) := rfl
    rw [hcongr, h1_eq, h2_eq]
    calc
      |g τ - g 0 +
          ∫ s in (0 : ℝ)..τ, (12 / τ ^ 3) * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ)|
      _ ≤ |g τ - g 0| +
            |∫ s in (0 : ℝ)..τ, (12 / τ ^ 3) * (A / ω ^ 2) * Real.sin (ω * (t - τ + s) + φ)| :=
          abs_add_le _ _
      _ ≤ 12 * |A| / (ω ^ 2 * τ ^ 2) + 12 * |A| / (ω ^ 2 * τ ^ 2) := add_le_add hg_bd hint_tail
      _ = 24 * |A| / (ω ^ 2 * τ ^ 2) := by ring
  rw [hker]
  exact ⟨by rwa [← hker], hb2, hb3⟩
where
  integral_eq_sub_of_hasDerivAt_w' (τ a b : ℝ) (hτ : τ ≠ 0) :
      ∫ s in a..b, 6 * (τ - 2 * s) / τ ^ 3 = mfcAlgebraicKernel τ b - mfcAlgebraicKernel τ a := by
    have hP : ∀ s ∈ uIcc a b, HasDerivAt (mfcAlgebraicKernel τ) (6 * (τ - 2 * s) / τ ^ 3) s :=
      fun s _ ↦ by
        have hd : HasDerivAt (fun r : ℝ ↦ (6 * τ * r - 6 * r ^ 2) / τ ^ 3)
            ((6 * τ * 1 - 6 * ((2 : ℕ) * s ^ (2 - 1))) / τ ^ 3) s :=
          ((((hasDerivAt_id s).const_mul (6 * τ)).fun_sub
            ((hasDerivAt_pow 2 s).const_mul 6)).div_const (τ ^ 3))
        have hfun : (fun r : ℝ ↦ (6 * τ * r - 6 * r ^ 2) / τ ^ 3) = mfcAlgebraicKernel τ :=
          funext fun r ↦ by rw [mfcAlgebraicKernel_apply]; ring
        rw [hfun] at hd
        refine hd.congr_deriv ?_
        field_simp [hτ]
        ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hP
      ((by fun_prop : Continuous fun s ↦ 6 * (τ - 2 * s) / τ ^ 3).intervalIntegrable a b)

end AlgebraicEstimator

/-! ### 2. Boxcar Moving-Average Filter and Closed-Loop Estimator -/

section BoxcarEstimator

/-- Uniform boxcar moving-average filter `(1 / τ) * ∫ σ in (t - τ)..t, g σ`. -/
noncomputable def boxcarFilter (τ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / τ) * ∫ σ in (t - τ)..t, g σ

/-- Definitional expression for `Dynamics.boxcarFilter`. -/
theorem boxcarFilter_def (τ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    boxcarFilter τ g t = (1 / τ) * ∫ σ in (t - τ)..t, g σ := by rfl

/-- Pointwise evaluation of `Dynamics.boxcarFilter`. -/
@[simp, grind =]
lemma boxcarFilter_apply (τ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    boxcarFilter τ g t = (1 / τ) * ∫ σ in (t - τ)..t, g σ := by rfl

/-- **Closed-loop iP boxcar remainder estimator**:
`mfcBoxcarEst α K_P y_ref y u t τ = (1 / τ) * ∫ σ in (t - τ)..t,
  (deriv y_ref σ - α * u σ - K_P * (y σ - y_ref σ))`. -/
noncomputable def mfcBoxcarEst (α K_P : ℝ) (y_ref y u : ℝ → ℝ) (t τ : ℝ) : ℝ :=
  (1 / τ) * ∫ σ in (t - τ)..t, (deriv y_ref σ - α * u σ - K_P * (y σ - y_ref σ))

/-- Definitional expression for `Dynamics.mfcBoxcarEst`. -/
theorem mfcBoxcarEst_def (α K_P : ℝ) (y_ref y u : ℝ → ℝ) (t τ : ℝ) :
    mfcBoxcarEst α K_P y_ref y u t τ =
      (1 / τ) * ∫ σ in (t - τ)..t, (deriv y_ref σ - α * u σ - K_P * (y σ - y_ref σ)) := by
  rfl

/-- Pointwise evaluation of `Dynamics.mfcBoxcarEst`. -/
@[simp, grind =]
lemma mfcBoxcarEst_apply (α K_P : ℝ) (y_ref y u : ℝ → ℝ) (t τ : ℝ) :
    mfcBoxcarEst α K_P y_ref y u t τ =
      (1 / τ) * ∫ σ in (t - τ)..t, (deriv y_ref σ - α * u σ - K_P * (y σ - y_ref σ)) := by
  rfl

/-- **Closed-loop residual identity**: along any ultra-local solution `IsUltraLocalSolOn F α u y`
on `(t - τ, t)` with `y_ref` differentiable on `(t - τ, t)`,
`mfcBoxcarEst α K_P y_ref y u t τ = boxcarFilter τ (fun σ ↦ F σ - (deriv (y - y_ref) σ +
  K_P * (y σ - y_ref σ))) t`. -/
theorem mfcBoxcarEst_eq_boxcarFilter_sub {F u y y_ref : ℝ → ℝ} {α K_P t τ : ℝ} (hτ : 0 < τ)
    (hy_sol : IsUltraLocalSolOn F α u y (Ioo (t - τ) t))
    (hy_ref_diff : ∀ σ ∈ Ioo (t - τ) t, DifferentiableAt ℝ y_ref σ) :
    mfcBoxcarEst α K_P y_ref y u t τ =
      boxcarFilter τ (fun σ ↦ F σ - (deriv (y - y_ref) σ + K_P * (y σ - y_ref σ))) t := by
  rw [mfcBoxcarEst_apply, boxcarFilter_apply]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hmem : ∀ᵐ σ ∂volume, σ ∈ uIoc (t - τ) t → σ ∈ Ioo (t - τ) t := by
    filter_upwards [volume.ae_ne t] with σ hne hσ
    rw [uIoc_of_le (by linarith)] at hσ
    exact ⟨hσ.1, lt_of_le_of_ne hσ.2 hne⟩
  filter_upwards [hmem] with σ hσ hmem_uIoc
  have hIoo := hσ hmem_uIoc
  have hy_d := hy_sol σ hIoo
  have href_d := (hy_ref_diff σ hIoo).hasDerivAt
  have hsub_d := hy_d.sub href_d
  have hdy : deriv y σ = F σ + α * u σ := hy_d.deriv
  have hde : deriv (y - y_ref) σ = deriv y σ - deriv y_ref σ := by
    rw [hsub_d.deriv, hdy, href_d.deriv]
  rw [hde, hdy]
  ring

/-- **Ideal closed-loop recovery**: when the closed-loop tracking error satisfies
`deriv (y - y_ref) σ + K_P * (y σ - y_ref σ) = 0` on `(t - τ, t)`, `mfcBoxcarEst` reduces to the
boxcar average `boxcarFilter τ F t`. -/
theorem mfcBoxcarEst_eq_boxcarFilter_of_closedLoop {F u y y_ref : ℝ → ℝ} {α K_P t τ : ℝ}
    (hτ : 0 < τ) (hy_sol : IsUltraLocalSolOn F α u y (Ioo (t - τ) t))
    (hy_ref_diff : ∀ σ ∈ Ioo (t - τ) t, DifferentiableAt ℝ y_ref σ)
    (he_cl : ∀ σ ∈ Ioo (t - τ) t, deriv (y - y_ref) σ + K_P * (y σ - y_ref σ) = 0) :
    mfcBoxcarEst α K_P y_ref y u t τ = boxcarFilter τ F t := by
  rw [mfcBoxcarEst_eq_boxcarFilter_sub hτ hy_sol hy_ref_diff, boxcarFilter_apply,
    boxcarFilter_apply]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hmem : ∀ᵐ σ ∂volume, σ ∈ uIoc (t - τ) t → σ ∈ Ioo (t - τ) t := by
    filter_upwards [volume.ae_ne t] with σ hne hσ
    rw [uIoc_of_le (by linarith)] at hσ
    exact ⟨hσ.1, lt_of_le_of_ne hσ.2 hne⟩
  filter_upwards [hmem] with σ hσ hmem_uIoc
  have hIoo := hσ hmem_uIoc
  rw [he_cl σ hIoo, sub_zero]

/-- Constant signals are fixed by `Dynamics.boxcarFilter` when `τ ≠ 0`. -/
theorem boxcarFilter_const {τ t c : ℝ} (hτ : τ ≠ 0) :
    boxcarFilter τ (fun _ ↦ c) t = c := by
  rw [boxcarFilter_apply, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hτ]
  ring

/-- Ideal closed-loop `mfcBoxcarEst` recovers constant `F ≡ Φ` identically when `0 < τ`. -/
theorem mfcBoxcarEst_eq_const_of_closedLoop {u y y_ref : ℝ → ℝ} {Φ α K_P t τ : ℝ} (hτ : 0 < τ)
    (hy_sol : IsUltraLocalSolOn (fun _ ↦ Φ) α u y (Ioo (t - τ) t))
    (hy_ref_diff : ∀ σ ∈ Ioo (t - τ) t, DifferentiableAt ℝ y_ref σ)
    (he_cl : ∀ σ ∈ Ioo (t - τ) t, deriv (y - y_ref) σ + K_P * (y σ - y_ref σ) = 0) :
    mfcBoxcarEst α K_P y_ref y u t τ = Φ := by
  rw [mfcBoxcarEst_eq_boxcarFilter_of_closedLoop hτ hy_sol hy_ref_diff he_cl,
    boxcarFilter_const hτ.ne']

/-- **Unit `L^∞` low-pass gain of `boxcarFilter`**: if `0 < τ` and `|g σ| ≤ M` on `[t - τ, t]`,
then `|boxcarFilter τ g t| ≤ M`. -/
theorem abs_boxcarFilter_le {g : ℝ → ℝ} {τ t M : ℝ} (hτ : 0 < τ)
    (hM : ∀ σ ∈ Icc (t - τ) t, |g σ| ≤ M) :
    |boxcarFilter τ g t| ≤ M := by
  rw [boxcarFilter_apply, abs_mul, abs_of_pos (one_div_pos.mpr hτ)]
  have hnorm : ‖∫ σ in (t - τ)..t, g σ‖ ≤ M * |t - (t - τ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ by
      rw [uIoc_of_le (by linarith)] at hσ
      rw [Real.norm_eq_abs]
      exact hM σ ⟨hσ.1.le, hσ.2⟩
  rw [Real.norm_eq_abs] at hnorm
  have hlen : |t - (t - τ)| = τ := by
    rw [show t - (t - τ) = τ by ring, abs_of_pos hτ]
  rw [hlen] at hnorm
  calc (1 / τ) * |∫ σ in (t - τ)..t, g σ|
    _ ≤ (1 / τ) * (M * τ) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = M := by field_simp [hτ.ne']

/-- **`L`-Lipschitz tracking error bound `≤ L * τ / 2` for `boxcarFilter`**. -/
theorem abs_boxcarFilter_sub_le_of_lipschitz {g : ℝ → ℝ} {τ t L : ℝ} (hτ : 0 < τ)
    (hg_int : IntervalIntegrable g volume (t - τ) t)
    (hL : ∀ σ ∈ Icc (t - τ) t, |g σ - g t| ≤ L * (t - σ)) :
    |boxcarFilter τ g t - g t| ≤ L * τ / 2 := by
  have hdiff : boxcarFilter τ g t - g t = (1 / τ) * ∫ σ in (t - τ)..t, (g σ - g t) := by
    rw [boxcarFilter_apply, intervalIntegral.integral_sub hg_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have hlen : t - (t - τ) = τ := by ring
    rw [hlen]
    field_simp [hτ.ne']
  have hint_sub : IntervalIntegrable (fun σ ↦ g σ - g t) volume (t - τ) t :=
    hg_int.sub intervalIntegrable_const
  have hint_dom : IntervalIntegrable (fun σ ↦ L * (t - σ)) volume (t - τ) t :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable (t - τ) t
  have hmono : (∫ σ in (t - τ)..t, |g σ - g t|) ≤ ∫ σ in (t - τ)..t, L * (t - σ) :=
    intervalIntegral.integral_mono_on (by linarith) hint_sub.abs hint_dom fun σ hσ ↦ hL σ hσ
  have hdom_eval : (∫ σ in (t - τ)..t, L * (t - σ)) = L * τ ^ 2 / 2 := by
    let P : ℝ → ℝ := fun σ ↦ -(L / 2) * (t - σ) ^ 2
    have hP : ∀ σ ∈ uIcc (t - τ) t, HasDerivAt P (L * (t - σ)) σ := fun σ _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ t - r) (-1) σ := by
        simpa using (hasDerivAt_const σ t).fun_sub (hasDerivAt_id σ)
      have hsq : HasDerivAt (fun r : ℝ ↦ (t - r) ^ 2) ((2 : ℕ) * (t - σ) ^ (2 - 1) * (-1)) σ :=
        (hasDerivAt_pow 2 (t - σ)).comp σ hlin
      refine (hsq.const_mul (-(L / 2))).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint_dom]
    dsimp only [P]
    ring
  rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hτ)]
  have h1 : |∫ σ in (t - τ)..t, (g σ - g t)| ≤ L * τ ^ 2 / 2 :=
    (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans (hmono.trans_eq hdom_eval)
  calc (1 / τ) * |∫ σ in (t - τ)..t, (g σ - g t)|
    _ ≤ (1 / τ) * (L * τ ^ 2 / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = L * τ / 2 := by field_simp [hτ.ne']

/-- **High-frequency sinusoidal attenuation for `boxcarFilter`**: for `0 < τ` and `ω ≠ 0`,
`|boxcarFilter τ (fun σ ↦ A * sin (ω * σ + φ)) t|` is bounded by both `|A|` and
`2 * |A| / (|ω| * τ)`. -/
theorem abs_boxcarFilter_sin_le {τ t A ω φ : ℝ} (hτ : 0 < τ) (hω : ω ≠ 0) :
    |boxcarFilter τ (fun σ ↦ A * Real.sin (ω * σ + φ)) t| ≤ |A| ∧
      |boxcarFilter τ (fun σ ↦ A * Real.sin (ω * σ + φ)) t| ≤ 2 * |A| / (|ω| * τ) := by
  let g : ℝ → ℝ := fun σ ↦ A * Real.sin (ω * σ + φ)
  have hg_int : IntervalIntegrable g volume (t - τ) t :=
    (by fun_prop : Continuous g).intervalIntegrable (t - τ) t
  have hb1 : |boxcarFilter τ g t| ≤ |A| :=
    abs_boxcarFilter_le hτ fun σ _ ↦ by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg A) (Real.abs_sin_le_one _)
  let P : ℝ → ℝ := fun σ ↦ -(A / ω) * Real.cos (ω * σ + φ)
  have hP : ∀ σ ∈ uIcc (t - τ) t, HasDerivAt P (g σ) σ := fun σ _ ↦ by
    have harg : HasDerivAt (fun r : ℝ ↦ ω * r + φ) ω σ := by
      simpa using ((hasDerivAt_id σ).const_mul ω).add_const φ
    have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (ω * r + φ))
        (-Real.sin (ω * σ + φ) * ω) σ := (Real.hasDerivAt_cos _).comp σ harg
    refine (hcos.const_mul (-(A / ω))).congr_deriv ?_
    dsimp only [g]
    field_simp [hω]
  have heval : (∫ σ in (t - τ)..t, g σ) =
      (A / ω) * (Real.cos (ω * (t - τ) + φ) - Real.cos (ω * t + φ)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hg_int]
    dsimp only [P]
    ring
  have hcos_bd : |Real.cos (ω * (t - τ) + φ) - Real.cos (ω * t + φ)| ≤ 2 := by
    have h1 := Real.abs_cos_le_one (ω * (t - τ) + φ)
    have h2 := Real.abs_cos_le_one (ω * t + φ)
    exact (abs_sub _ _).trans (by linarith)
  have hb2 : |boxcarFilter τ g t| ≤ 2 * |A| / (|ω| * τ) := by
    rw [boxcarFilter_apply, heval, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hτ), abs_div]
    calc (1 / τ) * ((|A| / |ω|) * |Real.cos (ω * (t - τ) + φ) - Real.cos (ω * t + φ)|)
      _ ≤ (1 / τ) * ((|A| / |ω|) * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos_bd (by positivity))
            (by positivity)
      _ = 2 * |A| / (|ω| * τ) := by ring
  exact ⟨hb1, hb2⟩

end BoxcarEstimator

/-! ### 3. Algebraic Estimator Non-Vacuity Witness -/

section EstimatorWitnesses

/-- Non-vacuity witness for `Dynamics.mfcAlgebraicEst`: for `F(t) = t`, `α = 3`, `u ≡ 1`, and
`y(t) = t ^ 2 / 2 + 3 * t`, `y` solves `y' = F + α * u`, and for every `τ > 0` and `t : ℝ`,
`mfcAlgebraicEst 3 τ y u t = t - τ / 2`, attaining the `1`-Lipschitz bias bound `τ / 2`. -/
theorem exists_mfcAlgebraicEst_linear_witness :
    ∃ (F u y : ℝ → ℝ) (α : ℝ),
      α = 3 ∧ IsUltraLocalSol F α u y ∧
      ∀ τ t : ℝ, 0 < τ →
        mfcAlgebraicEst α τ y u t = t - τ / 2 ∧
        |mfcAlgebraicEst α τ y u t - F t| = 1 * τ / 2 := by
  let F : ℝ → ℝ := id
  let u : ℝ → ℝ := fun _ ↦ 1
  let y : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + 3 * t
  have hy_sol : IsUltraLocalSol F 3 u y := fun t ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) (((2 : ℕ) * t ^ (2 - 1)) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have hd2 : HasDerivAt (fun r : ℝ ↦ 3 * r) 3 t := by
      simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
    refine (hd1.add hd2).congr_deriv ?_
    change ((2 : ℕ) * t ^ (2 - 1)) / 2 + 3 = t + 3 * 1
    norm_num
  refine ⟨F, u, y, 3, rfl, hy_sol, fun τ t hτ ↦ ?_⟩
  have hy_cont : ContinuousOn y (Icc (t - τ) t) := (by fun_prop : Continuous y).continuousOn
  have hF_int : IntervalIntegrable F volume (t - τ) t :=
    (by fun_prop : Continuous F).intervalIntegrable (t - τ) t
  have hu_int : IntervalIntegrable u volume (t - τ) t := intervalIntegrable_const
  rw [mfcAlgebraicEst_eq_kernel_integral hτ hy_cont (fun s _ ↦ hy_sol s) hF_int hu_int]
  have hcongr : (fun s ↦ mfcAlgebraicKernel τ s * F (t - τ + s)) =
      fun s ↦ t * mfcAlgebraicKernel τ s - (τ - s) * mfcAlgebraicKernel τ s :=
    funext fun s ↦ by
      change mfcAlgebraicKernel τ s * (t - τ + s) =
        t * mfcAlgebraicKernel τ s - (τ - s) * mfcAlgebraicKernel τ s
      ring
  rw [hcongr, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s ↦ t * mfcAlgebraicKernel τ s).intervalIntegrable 0 τ)
    ((by fun_prop : Continuous fun s ↦ (τ - s) * mfcAlgebraicKernel τ s).intervalIntegrable 0 τ),
    intervalIntegral.integral_const_mul, integral_mfcAlgebraicKernel_eq_one hτ.ne',
    integral_tau_sub_mul_mfcAlgebraicKernel hτ.ne', mul_one]
  refine ⟨rfl, ?_⟩
  have hsub : (t - τ / 2) - F t = -(τ / 2) := by
    change (t - τ / 2) - t = -(τ / 2)
    ring
  rw [hsub, abs_neg, abs_of_pos (half_pos hτ), one_mul]

end EstimatorWitnesses

end Dynamics
