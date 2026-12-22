/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Authors: The PaperLib contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Predefined-Time Stability, Time-Scale Normalizing Functions, and Lyapunov Comparison

Foundational mathematical theory of predefined-time stability for continuous-time dynamical systems
and piecewise-smooth trajectories: permanent-zero settling-time functionals in `ℝ≥0∞`, normalized
time-scale kernels and dual generators, exact scalar time-scale ODEs, piecewise-$C^1$ Lyapunov
comparison theorems, and active and sharpness witnesses.

## Main definitions

* `PaperLib.ODE.settlingTime`: permanent-zero settling-time functional in `ℝ≥0∞` for a trajectory
  `x : ℝ → E` from initial time `t₀`.
* `PaperLib.ODE.IsLyapunovStableAtZero`, `PaperLib.ODE.IsAsymptoticallyStableAtZero`,
  `PaperLib.ODE.IsFiniteTimeStableAtZero`, `PaperLib.ODE.IsFixedTimeStableWith`: Lyapunov,
  global asymptotic, finite-time, and fixed-time stability with uniform upper bound of the settling
  time (UBST) `Tmax`.
* `PaperLib.ODE.IsTimeScaleFunc`: normalized predefined-time scale kernel `Φ` on `(0, ∞)` with
  `∫ z in Ioi 0, Φ z = 1`.
* `PaperLib.ODE.timeScalePsi`, `PaperLib.ODE.timeScaleOmega`, `PaperLib.ODE.IsDualGenerator`,
  `PaperLib.ODE.timeScaleIntegral`, `PaperLib.ODE.timeScaleInv`: odd normalizing feedback, dual
  generator, cumulative time-scale primitive `[0, ∞) → [0, 1)`, and its inverse.
* `PaperLib.ODE.timeScaleSol`: exact scalar predefined-time trajectory solving
  `x'(t) = -(1 / T_c) * timeScalePsi Φ (x t)` with hitting time
  `t₀ + T_c * timeScaleIntegral Φ |x₀|`.

## Main results

* `PaperLib.ODE.settlingTime_le_of_forall_ge_eq_zero`, `PaperLib.ODE.settlingTime_lt_top_iff`,
  `PaperLib.ODE.settlingTime_le_iff_forall_ge_eq_zero`,
  `PaperLib.ODE.settlingTime_eq_of_first_zero`: permanent-zero settling-time characterization,
  continuity equivalence, and first-zero evaluation.
* `PaperLib.ODE.timeScaleSol_unique_before_zero`,
  `PaperLib.ODE.timeScaleSol_unique_of_forward_invariant`, `PaperLib.ODE.settlingTime_timeScaleSol`,
  `PaperLib.ODE.sSup_settlingTime_timeScaleSol`,
  `PaperLib.ODE.isAsymptoticallyStableAtZero_timeScaleSol`,
  `PaperLib.ODE.isFiniteTimeStableAtZero_timeScaleSol`,
  `PaperLib.ODE.isFixedTimeStableWith_timeScaleSol`: pre-zero and global uniqueness, exact settling
  time, sharp supremum `T_c`, and finite- and fixed-time stability of the scalar time-scale ODE.
* `PaperLib.ODE.predefinedTime_scalar_decay_of_piecewise`,
  `PaperLib.ODE.predefinedTime_scalar_decay`,
  `PaperLib.ODE.settlingTime_le_of_lyapunov_of_piecewise`,
  `PaperLib.ODE.settlingTime_le_of_lyapunov`,
  `PaperLib.ODE.isFixedTimeStableWith_of_lyapunov_of_piecewise`,
  `PaperLib.ODE.isFixedTimeStableWith_of_lyapunov`: piecewise-$C^1$ and smooth predefined-time
  Lyapunov comparison theorems and radial-unboundedness stability criteria.
* `PaperLib.ODE.isTimeScaleFunc_exp_neg`, `PaperLib.ODE.timeScaleIntegral_exp_neg`,
  `PaperLib.ODE.timeScaleInv_exp_neg`, `PaperLib.ODE.settlingTime_timeScaleSol_exp_neg`,
  `PaperLib.ODE.sSup_settlingTime_exp_neg`,
  `PaperLib.ODE.isFixedTimeStableWith_timeScaleSol_exp_neg`,
  `PaperLib.ODE.not_isFixedTimeStableWith_exp_neg_of_lt`, plus oscillatory, finite-not-fixed,
  and unnormalized-kernel separation witnesses.

## References

* M. Vidyasagar, *Nonlinear Systems Analysis*, SIAM, 2002.
  DOI: `10.1137/1.9780898719185`
* S. Sastry, *Nonlinear Systems*, Springer New York, 1999.
  DOI: `10.1007/978-1-4757-3108-8`
* V. Lakshmikantham, S. Leela, and A. A. Martynyuk, *Stability Analysis of Nonlinear Systems*,
  Springer International Publishing, 2015.
  DOI: `10.1007/978-3-319-27200-9`
* S. P. Bhat and D. S. Bernstein, *Finite-Time Stability of Continuous Autonomous Systems*,
  SIAM Journal on Control and Optimization, 2000.
  DOI: `10.1137/s0363012997321358`
* J. D. Sánchez-Torres, D. Gómez-Gutiérrez, E. López, and A. G. Loukianov,
  *A class of predefined-time stable dynamical systems*,
  IMA Journal of Mathematical Control and Information, 2017.
  DOI: `10.1093/imamci/dnx004`
* E. Jimenez-Rodriguez, A. J. Munoz-Vazquez, J. D. Sanchez-Torres, M. Defoort, and
  A. G. Loukianov, *A Lyapunov-Like Characterization of Predefined-Time Stability*,
  IEEE Transactions on Automatic Control, 2020.
  DOI: `10.1109/tac.2020.2967555`
* R. Aldana-López, D. Gómez-Gutiérrez, E. Jiménez-Rodríguez, J. D. Sánchez-Torres, A. G.
  Loukianov, *On predefined-time consensus protocols for dynamic networks*, arXiv:1910.08450
  (2019) (CC BY 4.0). -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ODE

/-! ### 1. Settling-Time Function and Fixed-Time Stability -/

section SettlingAndStability

/-- **Settling-time function** of a trajectory `x : ℝ → E` from initial time `t₀` in `ℝ≥0∞`:
`⨅ (τ : ℝ≥0) (_ : ∀ t, t₀ + (τ : ℝ) ≤ t → x t = 0), (τ : ℝ≥0∞)`. -/
noncomputable def settlingTime {E : Type*} [Zero E] (x : ℝ → E) (t₀ : ℝ) : ℝ≥0∞ :=
  ⨅ (τ : ℝ≥0) (_ : ∀ t, t₀ + (τ : ℝ) ≤ t → x t = 0), (τ : ℝ≥0∞)

/-- Explicit defining formula for `PaperLib.ODE.settlingTime`. -/
theorem settlingTime_def {E : Type*} [Zero E] (x : ℝ → E) (t₀ : ℝ) : settlingTime x t₀ =
    ⨅ (τ : ℝ≥0) (_ : ∀ t, t₀ + (τ : ℝ) ≤ t → x t = 0), (τ : ℝ≥0∞) := by rfl

/-- If `∀ t, t₀ + (τ : ℝ) ≤ t → x t = 0`, then `PaperLib.ODE.settlingTime x t₀ ≤ (τ : ℝ≥0∞)`. -/
theorem settlingTime_le_coe {E : Type*} [Zero E] {x : ℝ → E} {t₀ : ℝ} {τ : ℝ≥0}
    (hzero : ∀ t, t₀ + (τ : ℝ) ≤ t → x t = 0) : settlingTime x t₀ ≤ (τ : ℝ≥0∞) :=
  iInf₂_le τ hzero

/-- If `x` vanishes identically on `[ξ, ∞)` with `t₀ ≤ ξ`, then
`PaperLib.ODE.settlingTime x t₀ ≤ ENNReal.ofReal (ξ - t₀)`. -/
theorem settlingTime_le_of_forall_ge_eq_zero {E : Type*} [Zero E] {x : ℝ → E} {t₀ ξ : ℝ}
    (hξ : t₀ ≤ ξ) (hzero : ∀ t ≥ ξ, x t = 0) :
    settlingTime x t₀ ≤ ENNReal.ofReal (ξ - t₀) := by
  rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hξ)]
  exact settlingTime_le_coe fun t ht ↦ hzero t (by rw [NNReal.coe_mk] at ht; linarith)

/-- If `x` vanishes identically on `[t₀, ∞)`, then `PaperLib.ODE.settlingTime x t₀ = 0`. -/
theorem settlingTime_eq_zero_of_forall_ge_eq_zero {E : Type*} [Zero E] {x : ℝ → E} {t₀ : ℝ}
    (hzero : ∀ t ≥ t₀, x t = 0) : settlingTime x t₀ = 0 :=
  le_antisymm (by simpa using settlingTime_le_of_forall_ge_eq_zero le_rfl hzero) (by simp)

/-- `PaperLib.ODE.settlingTime x t₀ < ⊤` iff `x` vanishes identically after some `τ : ℝ≥0`. -/
theorem settlingTime_lt_top_iff {E : Type*} [Zero E] {x : ℝ → E} {t₀ : ℝ} :
    settlingTime x t₀ < ⊤ ↔ ∃ τ : ℝ≥0, ∀ t, t₀ + (τ : ℝ) ≤ t → x t = 0 := by
  refine ⟨fun hlt ↦ ?_, fun ⟨τ, hτ⟩ ↦ (settlingTime_le_coe hτ).trans_lt ENNReal.coe_lt_top⟩
  by_contra hnot
  push Not at hnot
  refine hlt.ne ?_
  rw [settlingTime_def, iInf_eq_top]
  refine fun τ ↦ iInf_eq_top.mpr fun hτ ↦ ?_
  obtain ⟨t, ht, hne⟩ := hnot τ
  exact absurd (hτ t ht) hne

/-- `PaperLib.ODE.settlingTime x t₀ = ⊤` iff for every `τ : ℝ≥0`, `x t ≠ 0` at some `t ≥ t₀ + τ`. -/
theorem settlingTime_eq_top_iff {E : Type*} [Zero E] {x : ℝ → E} {t₀ : ℝ} :
    settlingTime x t₀ = ⊤ ↔ ∀ τ : ℝ≥0, ∃ t ≥ t₀ + (τ : ℝ), x t ≠ 0 := by
  rw [← top_le_iff, ← not_lt, settlingTime_lt_top_iff]
  push Not; rfl

/-- Any time `t ≥ t₀` strictly past `t₀ + settlingTime x t₀` satisfies `x t = 0`. -/
theorem eq_zero_of_settlingTime_lt {E : Type*} [Zero E] {x : ℝ → E} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hlt : settlingTime x t₀ < ENNReal.ofReal (t - t₀)) : x t = 0 := by
  rw [settlingTime_def, iInf_lt_iff] at hlt
  obtain ⟨τ, hτ_lt⟩ := hlt
  rw [iInf_lt_iff] at hτ_lt
  obtain ⟨hτ, hτ_lt⟩ := hτ_lt
  rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr ht), ENNReal.coe_lt_coe] at hτ_lt
  have hlt' : (τ : ℝ) < t - t₀ := by simpa using NNReal.coe_lt_coe.mpr hτ_lt
  exact hτ t (by linarith)

/-- If `0 ≤ T` and `settlingTime x t₀ ≤ ENNReal.ofReal T`, then `x t = 0` for all `t > t₀ + T`. -/
theorem forall_gt_eq_zero_of_settlingTime_le {E : Type*} [Zero E] {x : ℝ → E} {t₀ T : ℝ}
    (hT : 0 ≤ T) (hle : settlingTime x t₀ ≤ ENNReal.ofReal T) {t : ℝ} (ht : t₀ + T < t) :
    x t = 0 :=
  eq_zero_of_settlingTime_lt (by linarith)
    (hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (by linarith))).mpr (by linarith)))

/-- If `x` is continuous on `[t₀, ∞)` into a `T2Space`, `0 ≤ T`, and
`settlingTime x t₀ ≤ ENNReal.ofReal T`, then `x t = 0` for all `t ≥ t₀ + T`. -/
theorem forall_ge_eq_zero_of_settlingTime_le_of_continuousOn
    {E : Type*} [TopologicalSpace E] [T2Space E] [Zero E] {x : ℝ → E} {t₀ T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn x (Ici t₀)) (hle : settlingTime x t₀ ≤ ENNReal.ofReal T) :
    ∀ t ≥ t₀ + T, x t = 0 := fun t ht ↦ by
  rcases ht.eq_or_lt with rfl | hgt
  · have hcr : Tendsto x (𝓝[Ioi (t₀ + T)] (t₀ + T)) (𝓝 (x (t₀ + T))) :=
      (hcont (t₀ + T) (le_add_of_nonneg_right hT)).mono_left
        (nhdsWithin_mono _ fun _ hs ↦ (le_add_of_nonneg_right hT).trans hs.le)
    have hzr : Tendsto x (𝓝[Ioi (t₀ + T)] (t₀ + T)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
        (forall_gt_eq_zero_of_settlingTime_le hT hle hs).symm)
    exact tendsto_nhds_unique hcr hzr
  · exact forall_gt_eq_zero_of_settlingTime_le hT hle hgt

/-- Equivalence for continuous trajectories on `[t₀, ∞)` in a `T2Space`:
`settlingTime x t₀ ≤ ENNReal.ofReal T ↔ ∀ t ≥ t₀ + T, x t = 0` (`0 ≤ T`). -/
theorem settlingTime_le_iff_forall_ge_eq_zero
    {E : Type*} [TopologicalSpace E] [T2Space E] [Zero E] {x : ℝ → E} {t₀ T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn x (Ici t₀)) :
    settlingTime x t₀ ≤ ENNReal.ofReal T ↔ ∀ t ≥ t₀ + T, x t = 0 :=
  ⟨forall_ge_eq_zero_of_settlingTime_le_of_continuousOn hT hcont, fun h ↦ by
    simpa only [add_sub_cancel_left] using
      settlingTime_le_of_forall_ge_eq_zero (le_add_of_nonneg_right hT) h⟩

/-- **First-zero settling-time formula**: if `t₀ ≤ ξ`, `x` does not vanish on `[t₀, ξ)`, and
`x` remains `0` on `[ξ, ∞)`, then `settlingTime x t₀ = ENNReal.ofReal (ξ - t₀)`. -/
theorem settlingTime_eq_of_first_zero {E : Type*} [Zero E] {x : ℝ → E} {t₀ ξ : ℝ} (hξ : t₀ ≤ ξ)
    (hne : ∀ t ∈ Ico t₀ ξ, x t ≠ 0) (hzero : ∀ t ≥ ξ, x t = 0) :
    settlingTime x t₀ = ENNReal.ofReal (ξ - t₀) := by
  refine le_antisymm (settlingTime_le_of_forall_ge_eq_zero hξ hzero) ?_
  rw [settlingTime_def, le_iInf_iff]; intro τ; rw [le_iInf_iff]; intro hτ
  have hle : ξ - t₀ ≤ (τ : ℝ) := by
    by_contra hlt
    have hlt' : (τ : ℝ) < ξ - t₀ := not_le.mp hlt
    exact hne (t₀ + (τ : ℝ)) ⟨le_add_of_nonneg_right τ.val_nonneg, by linarith⟩ (hτ (t₀ +
      (τ : ℝ)) le_rfl)
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal

/-- **Lyapunov stability at the origin** of a trajectory family `sols x₀ t₀ t`. -/
def IsLyapunovStableAtZero {E : Type*} [NormedAddCommGroup E] (sols : E → ℝ → ℝ → E) : Prop :=
  ∀ t₀ : ℝ, ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x₀ : E, ‖x₀‖ < δ → ∀ t, t₀ ≤ t → ‖sols x₀ t₀ t‖ < ε

/-- Explicit defining formula for `PaperLib.ODE.IsLyapunovStableAtZero`. -/
theorem isLyapunovStableAtZero_def {E : Type*} [NormedAddCommGroup E] (sols : E → ℝ → ℝ → E) :
    IsLyapunovStableAtZero sols = (∀ t₀ : ℝ, ∀ ε, 0 < ε →
      ∃ δ, 0 < δ ∧ ∀ x₀ : E, ‖x₀‖ < δ → ∀ t, t₀ ≤ t → ‖sols x₀ t₀ t‖ < ε) := by rfl

/-- Characterization of `PaperLib.ODE.IsLyapunovStableAtZero`. -/
@[grind =]
theorem isLyapunovStableAtZero_iff {E : Type*} [NormedAddCommGroup E] {sols : E → ℝ → ℝ → E} :
    IsLyapunovStableAtZero sols ↔ ∀ t₀ : ℝ, ∀ ε, 0 < ε →
      ∃ δ, 0 < δ ∧ ∀ x₀ : E, ‖x₀‖ < δ → ∀ t, t₀ ≤ t → ‖sols x₀ t₀ t‖ < ε := by rfl

/-- **Global asymptotic stability at the origin** of a trajectory family `sols x₀ t₀ t`. -/
def IsAsymptoticallyStableAtZero {E : Type*} [NormedAddCommGroup E] (sols : E → ℝ → ℝ → E) : Prop :=
  IsLyapunovStableAtZero sols ∧ ∀ x₀ : E, ∀ t₀ : ℝ, Tendsto (sols x₀ t₀) atTop (𝓝 0)

/-- Explicit defining formula for `PaperLib.ODE.IsAsymptoticallyStableAtZero`. -/
theorem isAsymptoticallyStableAtZero_def {E : Type*} [NormedAddCommGroup E] (sols : E → ℝ → ℝ → E) :
    IsAsymptoticallyStableAtZero sols =
      (IsLyapunovStableAtZero sols ∧ ∀ x₀ : E, ∀ t₀ : ℝ, Tendsto (sols x₀ t₀) atTop (𝓝 0)) := by rfl

/-- Characterization of `PaperLib.ODE.IsAsymptoticallyStableAtZero`. -/
@[grind =]
theorem isAsymptoticallyStableAtZero_iff {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} : IsAsymptoticallyStableAtZero sols ↔
      (∀ t₀ : ℝ, ∀ ε, 0 < ε →
        ∃ δ, 0 < δ ∧ ∀ x₀ : E, ‖x₀‖ < δ → ∀ t, t₀ ≤ t → ‖sols x₀ t₀ t‖ < ε) ∧
        ∀ x₀ : E, ∀ t₀ : ℝ, Tendsto (sols x₀ t₀) atTop (𝓝 0) := by rfl

/-- Global asymptotic stability implies Lyapunov stability at `0`. -/
theorem IsAsymptoticallyStableAtZero.isLyapunovStableAtZero {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} (h : IsAsymptoticallyStableAtZero sols) :
    IsLyapunovStableAtZero sols := h.1

/-- Global asymptotic stability yields `Tendsto (sols x₀ t₀) atTop (𝓝 0)`. -/
theorem IsAsymptoticallyStableAtZero.tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} (h : IsAsymptoticallyStableAtZero sols) (x₀ : E) (t₀ : ℝ) :
    Tendsto (sols x₀ t₀) atTop (𝓝 0) := h.2 x₀ t₀

/-- **Global finite-time stability at the origin** of a trajectory family `sols x₀ t₀ t`. -/
def IsFiniteTimeStableAtZero {E : Type*} [NormedAddCommGroup E] (sols : E → ℝ → ℝ → E) : Prop :=
  IsLyapunovStableAtZero sols ∧ ∀ x₀ : E, ∀ t₀ : ℝ, settlingTime (sols x₀ t₀) t₀ < ⊤

/-- Explicit defining formula for `PaperLib.ODE.IsFiniteTimeStableAtZero`. -/
theorem isFiniteTimeStableAtZero_def {E : Type*} [NormedAddCommGroup E] (sols : E → ℝ → ℝ → E) :
    IsFiniteTimeStableAtZero sols = (IsLyapunovStableAtZero sols ∧
      ∀ x₀ : E, ∀ t₀ : ℝ, settlingTime (sols x₀ t₀) t₀ < ⊤) := by rfl

/-- Characterization of `PaperLib.ODE.IsFiniteTimeStableAtZero`. -/
@[grind =]
theorem isFiniteTimeStableAtZero_iff {E : Type*} [NormedAddCommGroup E] {sols : E → ℝ → ℝ → E} :
    IsFiniteTimeStableAtZero sols ↔
      (∀ t₀ : ℝ, ∀ ε, 0 < ε →
        ∃ δ, 0 < δ ∧ ∀ x₀ : E, ‖x₀‖ < δ → ∀ t, t₀ ≤ t → ‖sols x₀ t₀ t‖ < ε) ∧
        ∀ x₀ : E, ∀ t₀ : ℝ, settlingTime (sols x₀ t₀) t₀ < ⊤ := by rfl

/-- Global finite-time stability implies Lyapunov stability at `0`. -/
theorem IsFiniteTimeStableAtZero.isLyapunovStableAtZero {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} (h : IsFiniteTimeStableAtZero sols) :
    IsLyapunovStableAtZero sols := h.1

/-- Global finite-time stability yields `settlingTime (sols x₀ t₀) t₀ < ⊤`. -/
theorem IsFiniteTimeStableAtZero.settlingTime_lt_top {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} (h : IsFiniteTimeStableAtZero sols) (x₀ : E) (t₀ : ℝ) :
    settlingTime (sols x₀ t₀) t₀ < ⊤ := h.2 x₀ t₀

/-- Global finite-time stability yields a finite time `τ : ℝ≥0` after which `sols` vanishes. -/
theorem IsFiniteTimeStableAtZero.exists_forall_ge_eq_zero {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} (h : IsFiniteTimeStableAtZero sols) (x₀ : E) (t₀ : ℝ) :
    ∃ τ : ℝ≥0, ∀ t, t₀ + (τ : ℝ) ≤ t → sols x₀ t₀ t = 0 :=
  settlingTime_lt_top_iff.mp (h.2 x₀ t₀)

/-- Global finite-time stability implies global asymptotic stability at `0`. -/
theorem IsFiniteTimeStableAtZero.isAsymptoticallyStableAtZero {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} (h : IsFiniteTimeStableAtZero sols) :
    IsAsymptoticallyStableAtZero sols := by
  refine ⟨h.1, fun x₀ t₀ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := h.exists_forall_ge_eq_zero x₀ t₀
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (t₀ + (τ : ℝ))] with t ht
  exact (hτ t ht).symm

/-- **Fixed-time stability with upper bound of the settling time (`UBST`) `Tmax`**. -/
def IsFixedTimeStableWith {E : Type*} [NormedAddCommGroup E]
    (sols : E → ℝ → ℝ → E) (Tmax : ℝ) : Prop :=
  0 < Tmax ∧ IsLyapunovStableAtZero sols ∧
    ∀ x₀ : E, ∀ t₀ : ℝ, ∀ t, t₀ + Tmax ≤ t → sols x₀ t₀ t = 0

/-- Explicit defining formula for `PaperLib.ODE.IsFixedTimeStableWith`. -/
theorem isFixedTimeStableWith_def {E : Type*} [NormedAddCommGroup E]
    (sols : E → ℝ → ℝ → E) (Tmax : ℝ) : IsFixedTimeStableWith sols Tmax =
      (0 < Tmax ∧ IsLyapunovStableAtZero sols ∧
        ∀ x₀ : E, ∀ t₀ : ℝ, ∀ t, t₀ + Tmax ≤ t → sols x₀ t₀ t = 0) := by rfl

/-- Characterization of `PaperLib.ODE.IsFixedTimeStableWith`. -/
@[grind =]
theorem isFixedTimeStableWith_iff {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} {Tmax : ℝ} : IsFixedTimeStableWith sols Tmax ↔ 0 < Tmax ∧
      (∀ t₀ : ℝ, ∀ ε, 0 < ε →
        ∃ δ, 0 < δ ∧ ∀ x₀ : E, ‖x₀‖ < δ → ∀ t, t₀ ≤ t → ‖sols x₀ t₀ t‖ < ε) ∧
      ∀ x₀ : E, ∀ t₀ : ℝ, ∀ t, t₀ + Tmax ≤ t → sols x₀ t₀ t = 0 := by rfl

/-- Fixed-time stability implies positivity of the UBST `Tmax`. -/
theorem IsFixedTimeStableWith.pos {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} {Tmax : ℝ} (h : IsFixedTimeStableWith sols Tmax) : 0 < Tmax := h.1

/-- Fixed-time stability implies Lyapunov stability at `0`. -/
theorem IsFixedTimeStableWith.isLyapunovStableAtZero {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} {Tmax : ℝ} (h : IsFixedTimeStableWith sols Tmax) :
    IsLyapunovStableAtZero sols := h.2.1

/-- Fixed-time stability gives `sols x₀ t₀ t = 0` for all `t ≥ t₀ + Tmax`. -/
theorem IsFixedTimeStableWith.eq_zero_of_le {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} {Tmax : ℝ} (h : IsFixedTimeStableWith sols Tmax)
    (x₀ : E) (t₀ : ℝ) {t : ℝ} (ht : t₀ + Tmax ≤ t) : sols x₀ t₀ t = 0 := h.2.2 x₀ t₀ t ht

/-- Fixed-time stability gives `PaperLib.ODE.settlingTime (sols x₀ t₀) t₀ ≤ ENNReal.ofReal Tmax`
for all `x₀` and `t₀`. -/
theorem IsFixedTimeStableWith.settlingTime_le {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} {Tmax : ℝ} (h : IsFixedTimeStableWith sols Tmax)
    (x₀ : E) (t₀ : ℝ) : settlingTime (sols x₀ t₀) t₀ ≤ ENNReal.ofReal Tmax := by
  simpa only [add_sub_cancel_left] using
    settlingTime_le_of_forall_ge_eq_zero (le_add_of_nonneg_right h.pos.le) (h.2.2 x₀ t₀)

/-- Fixed-time stability implies global finite-time stability at `0`. -/
theorem IsFixedTimeStableWith.isFiniteTimeStableAtZero {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} {Tmax : ℝ} (h : IsFixedTimeStableWith sols Tmax) :
    IsFiniteTimeStableAtZero sols :=
  ⟨h.2.1, fun x₀ t₀ ↦ (h.settlingTime_le x₀ t₀).trans_lt ENNReal.ofReal_lt_top⟩

/-- Fixed-time stability implies global asymptotic stability at `0`. -/
theorem IsFixedTimeStableWith.isAsymptoticallyStableAtZero {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} {Tmax : ℝ} (h : IsFixedTimeStableWith sols Tmax) :
    IsAsymptoticallyStableAtZero sols :=
  h.isFiniteTimeStableAtZero.isAsymptoticallyStableAtZero

/-- Monotonicity of `PaperLib.ODE.IsFixedTimeStableWith` in the UBST `Tmax`. -/
theorem IsFixedTimeStableWith.mono {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} {Tmax Tmax' : ℝ} (h : IsFixedTimeStableWith sols Tmax)
    (hle : Tmax ≤ Tmax') : IsFixedTimeStableWith sols Tmax' :=
  ⟨h.1.trans_le hle, h.2.1, fun x₀ t₀ t ht ↦ h.2.2 x₀ t₀ t (by linarith)⟩

/-- Continuous trajectory families satisfying Lyapunov stability and a uniform settling-time bound
`settlingTime (sols x₀ t₀) t₀ ≤ ENNReal.ofReal Tmax` are fixed-time stable with UBST `Tmax`. -/
theorem isFixedTimeStableWith_of_settlingTime_le {E : Type*} [NormedAddCommGroup E]
    {sols : E → ℝ → ℝ → E} {Tmax : ℝ} (hT : 0 < Tmax)
    (hcont : ∀ x₀ t₀, ContinuousOn (sols x₀ t₀) (Ici t₀))
    (hlyap : IsLyapunovStableAtZero sols)
    (hle : ∀ x₀ t₀, settlingTime (sols x₀ t₀) t₀ ≤ ENNReal.ofReal Tmax) :
    IsFixedTimeStableWith sols Tmax :=
  ⟨hT, hlyap, fun x₀ t₀ ↦
    forall_ge_eq_zero_of_settlingTime_le_of_continuousOn hT.le (hcont x₀ t₀) (hle x₀ t₀)⟩

end SettlingAndStability

/-! ### 2. Predefined-Time Time-Scale Normalizing Functions -/

section TimeScaleFunc

/-- A **predefined-time time-scale normalizing function** `Φ : ℝ → ℝ` is continuous and
strictly positive on `(0, ∞)`, Lebesgue integrable on `(0, ∞)`, and satisfies
`∫ z in Ioi 0, Φ z = 1`. -/
def IsTimeScaleFunc (Φ : ℝ → ℝ) : Prop :=
  ContinuousOn Φ (Ioi 0) ∧ (∀ z, 0 < z → 0 < Φ z) ∧
    IntegrableOn Φ (Ioi 0) ∧ (∫ z in Ioi (0 : ℝ), Φ z) = 1

/-- Explicit defining formula for `PaperLib.ODE.IsTimeScaleFunc`. -/
theorem isTimeScaleFunc_def (Φ : ℝ → ℝ) :
    IsTimeScaleFunc Φ =
      (ContinuousOn Φ (Ioi 0) ∧ (∀ z, 0 < z → 0 < Φ z) ∧
        IntegrableOn Φ (Ioi 0) ∧ (∫ z in Ioi (0 : ℝ), Φ z) = 1) := by rfl

/-- Characterization of `PaperLib.ODE.IsTimeScaleFunc`. -/
@[grind =]
theorem isTimeScaleFunc_iff {Φ : ℝ → ℝ} :
    IsTimeScaleFunc Φ ↔
      ContinuousOn Φ (Ioi 0) ∧ (∀ z, 0 < z → 0 < Φ z) ∧
        IntegrableOn Φ (Ioi 0) ∧ (∫ z in Ioi (0 : ℝ), Φ z) = 1 := Iff.rfl

namespace IsTimeScaleFunc

variable {Φ : ℝ → ℝ}

/-- A time-scale normalizing function is continuous on `(0, ∞)`. -/
theorem continuousOn (hΦ : IsTimeScaleFunc Φ) : ContinuousOn Φ (Ioi 0) := hΦ.1

/-- A time-scale normalizing function is strictly positive on `(0, ∞)`. -/
theorem pos (hΦ : IsTimeScaleFunc Φ) {z : ℝ} (hz : 0 < z) : 0 < Φ z := hΦ.2.1 z hz

/-- A time-scale normalizing function is integrable on `(0, ∞)`. -/
theorem integrableOn (hΦ : IsTimeScaleFunc Φ) : IntegrableOn Φ (Ioi 0) := hΦ.2.2.1

/-- A time-scale normalizing function integrates to `1` over `(0, ∞)`. -/
theorem integral_eq_one (hΦ : IsTimeScaleFunc Φ) : (∫ z in Ioi (0 : ℝ), Φ z) = 1 := hΦ.2.2.2

end IsTimeScaleFunc

/-- The odd scalar time-scale feedback `Ψ(z) = (Φ |z|)⁻¹ * Real.sign z` (with `Ψ(0) = 0`)
induced by a time-scale normalizing function `Φ`. -/
noncomputable def timeScalePsi (Φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z = 0 then 0 else (Φ |z|)⁻¹ * Real.sign z

/-- Explicit defining formula for `PaperLib.ODE.timeScalePsi`. -/
theorem timeScalePsi_def (Φ : ℝ → ℝ) (z : ℝ) :
    timeScalePsi Φ z = if z = 0 then 0 else (Φ |z|)⁻¹ * Real.sign z := by rfl

@[simp, grind =]
theorem timeScalePsi_zero (Φ : ℝ → ℝ) : timeScalePsi Φ 0 = 0 := by
  simp [timeScalePsi_def]

@[simp, grind =]
theorem timeScalePsi_neg (Φ : ℝ → ℝ) (z : ℝ) :
    timeScalePsi Φ (-z) = -timeScalePsi Φ z := by
  by_cases hz : z = 0
  · subst hz; simp
  · simp [timeScalePsi_def, hz, neg_eq_zero, abs_neg, Real.sign_neg]

/-- Evaluation of `PaperLib.ODE.timeScalePsi Φ z` at `z > 0`. -/
theorem timeScalePsi_of_pos {Φ : ℝ → ℝ} {z : ℝ} (hz : 0 < z) :
    timeScalePsi Φ z = (Φ z)⁻¹ := by
  rw [timeScalePsi_def, ite_eq_right hz.ne', abs_of_pos hz, Real.sign_of_pos hz, mul_one]

/-- Evaluation of `PaperLib.ODE.timeScalePsi Φ z` at `z < 0`. -/
theorem timeScalePsi_of_neg {Φ : ℝ → ℝ} {z : ℝ} (hz : z < 0) :
    timeScalePsi Φ z = -(Φ (-z))⁻¹ := by
  rw [timeScalePsi_def, ite_eq_right hz.ne, abs_of_neg hz, Real.sign_of_neg hz, mul_neg_one]

/-- Positivity of `PaperLib.ODE.timeScalePsi Φ z` for `z > 0` when `Φ` is a time-scale function. -/
theorem timeScalePsi_pos_of_pos {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {z : ℝ} (hz : 0 < z) :
    0 < timeScalePsi Φ z := by
  rw [timeScalePsi_of_pos hz]
  exact inv_pos.mpr (hΦ.pos hz)

/-- Negativity of `PaperLib.ODE.timeScalePsi Φ z` for `z < 0` when `Φ` is a time-scale function. -/
theorem timeScalePsi_neg_of_neg {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {z : ℝ} (hz : z < 0) :
    timeScalePsi Φ z < 0 := by
  rw [timeScalePsi_of_neg hz]
  exact neg_lt_zero.mpr (inv_pos.mpr (hΦ.pos (neg_pos.mpr hz)))

/-- Dual generator `Ω(z) = z * (Φ z)⁻¹` for `z > 0` (`0` for `z ≤ 0`) associated to `Φ`. -/
noncomputable def timeScaleOmega (Φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else z * (Φ z)⁻¹

/-- Explicit defining formula for `PaperLib.ODE.timeScaleOmega`. -/
theorem timeScaleOmega_def (Φ : ℝ → ℝ) (z : ℝ) :
    timeScaleOmega Φ z = if z ≤ 0 then 0 else z * (Φ z)⁻¹ := by rfl

@[simp, grind =]
theorem timeScaleOmega_zero (Φ : ℝ → ℝ) : timeScaleOmega Φ 0 = 0 := by simp [timeScaleOmega_def]

/-- Evaluation of `PaperLib.ODE.timeScaleOmega Φ z` at `z > 0`. -/
theorem timeScaleOmega_of_pos {Φ : ℝ → ℝ} {z : ℝ} (hz : 0 < z) :
    timeScaleOmega Φ z = z * (Φ z)⁻¹ := by rw [timeScaleOmega_def, ite_eq_right hz.not_ge]

/-- Nonnegativity of `PaperLib.ODE.timeScaleOmega Φ z` when `Φ` is a time-scale function. -/
theorem timeScaleOmega_nonneg {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) (z : ℝ) :
    0 ≤ timeScaleOmega Φ z := by
  rw [timeScaleOmega_def]
  split_ifs with hz
  · exact le_rfl
  · exact mul_nonneg (not_le.mp hz).le (inv_nonneg.mpr (hΦ.pos (not_le.mp hz)).le)

/-- Dual-generator identity `z⁻¹ * timeScaleOmega Φ z = (Φ z)⁻¹` for `z > 0`. -/
theorem inv_mul_timeScaleOmega (Φ : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    z⁻¹ * timeScaleOmega Φ z = (Φ z)⁻¹ := by
  rw [timeScaleOmega_of_pos hz, ← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul]

/-- Dual-generator link `z⁻¹ * timeScaleOmega Φ z = timeScalePsi Φ z` for `z > 0`. -/
theorem inv_mul_timeScaleOmega_eq_timeScalePsi (Φ : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    z⁻¹ * timeScaleOmega Φ z = timeScalePsi Φ z := by
  rw [inv_mul_timeScaleOmega Φ hz, timeScalePsi_of_pos hz]

/-- `Ω : ℝ → ℝ` is a **dual generator** of `Φ` on `[0, ∞)` if `Ω 0 = 0`, `Ω ≥ 0` on `[0, ∞)`,
and `z⁻¹ * Ω z = (Φ z)⁻¹` for all `z > 0`. -/
def IsDualGenerator (Φ Ω : ℝ → ℝ) : Prop :=
  Ω 0 = 0 ∧ (∀ z, 0 ≤ z → 0 ≤ Ω z) ∧ ∀ z, 0 < z → z⁻¹ * Ω z = (Φ z)⁻¹

/-- Explicit defining formula for `PaperLib.ODE.IsDualGenerator`. -/
theorem isDualGenerator_def (Φ Ω : ℝ → ℝ) : IsDualGenerator Φ Ω =
    (Ω 0 = 0 ∧ (∀ z, 0 ≤ z → 0 ≤ Ω z) ∧ ∀ z, 0 < z → z⁻¹ * Ω z = (Φ z)⁻¹) := by rfl

/-- Characterization of `PaperLib.ODE.IsDualGenerator`. -/
@[grind =]
theorem isDualGenerator_iff {Φ Ω : ℝ → ℝ} : IsDualGenerator Φ Ω ↔
    Ω 0 = 0 ∧ (∀ z, 0 ≤ z → 0 ≤ Ω z) ∧ ∀ z, 0 < z → z⁻¹ * Ω z = (Φ z)⁻¹ := by rfl

/-- `PaperLib.ODE.timeScaleOmega Φ` is a dual generator of `Φ` whenever `IsTimeScaleFunc Φ`. -/
theorem isDualGenerator_timeScaleOmega {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    IsDualGenerator Φ (timeScaleOmega Φ) :=
  ⟨timeScaleOmega_zero Φ, fun z _ ↦ timeScaleOmega_nonneg hΦ z,
    fun _ hz ↦ inv_mul_timeScaleOmega Φ hz⟩

/-- Any dual generator `Ω` of `Φ` agrees with `PaperLib.ODE.timeScaleOmega Φ` on `[0, ∞)`. -/
theorem IsDualGenerator.eq_timeScaleOmega {Φ Ω : ℝ → ℝ} (hΩ : IsDualGenerator Φ Ω)
    {z : ℝ} (hz : 0 ≤ z) : Ω z = timeScaleOmega Φ z := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · rw [hΩ.1, timeScaleOmega_zero]
  · rw [timeScaleOmega_of_pos hz_pos, ← hΩ.2.2 z hz_pos, ← mul_assoc,
      mul_inv_cancel₀ hz_pos.ne', one_mul]

/-- Any dual generator `Ω` of `Φ` satisfies `z⁻¹ * Ω z = timeScalePsi Φ z` for `z > 0`. -/
theorem IsDualGenerator.inv_mul_eq_timeScalePsi {Φ Ω : ℝ → ℝ} (hΩ : IsDualGenerator Φ Ω)
    {z : ℝ} (hz : 0 < z) : z⁻¹ * Ω z = timeScalePsi Φ z := by
  rw [hΩ.2.2 z hz, timeScalePsi_of_pos hz]

/-- The cumulative time-scale integral `∫ z in 0..r, Φ z`. -/
noncomputable def timeScaleIntegral (Φ : ℝ → ℝ) (r : ℝ) : ℝ := ∫ z in (0 : ℝ)..r, Φ z

/-- Explicit defining formula for `PaperLib.ODE.timeScaleIntegral`. -/
theorem timeScaleIntegral_def (Φ : ℝ → ℝ) (r : ℝ) :
    timeScaleIntegral Φ r = ∫ z in (0 : ℝ)..r, Φ z := by rfl

@[simp, grind =]
theorem timeScaleIntegral_zero (Φ : ℝ → ℝ) : timeScaleIntegral Φ 0 = 0 :=
  intervalIntegral.integral_same

/-- For `0 ≤ r`, `PaperLib.ODE.timeScaleIntegral Φ r` equals the set integral over `Set.Ioc 0 r`. -/
theorem timeScaleIntegral_eq_setIntegral {Φ : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    timeScaleIntegral Φ r = ∫ z in Ioc 0 r, Φ z := intervalIntegral.integral_of_le hr

/-- Interval integrability of `Φ` between any two nonnegative points `0 ≤ a` and `0 ≤ b`. -/
theorem intervalIntegrable_timeScaleFunc {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable Φ volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hΦ.integrableOn.mono_set fun _ hz ↦ ha.trans_lt hz.1)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr
      (hΦ.integrableOn.mono_set fun _ hz ↦ hb.trans_lt hz.1)).symm

/-- Nonnegativity of `PaperLib.ODE.timeScaleIntegral Φ r` for `0 ≤ r`. -/
theorem timeScaleIntegral_nonneg {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ timeScaleIntegral Φ r := by
  rw [timeScaleIntegral_eq_setIntegral hr]
  exact setIntegral_nonneg measurableSet_Ioc fun _ hz ↦ (hΦ.pos hz.1).le

/-- Strict positivity of `PaperLib.ODE.timeScaleIntegral Φ r` for `0 < r`. -/
theorem timeScaleIntegral_pos {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {r : ℝ} (hr : 0 < r) :
    0 < timeScaleIntegral Φ r :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_timeScaleFunc hΦ le_rfl hr.le) (fun _ hz ↦ hΦ.pos hz.1) hr

/-- Strict upper bound `PaperLib.ODE.timeScaleIntegral Φ r < 1` for all `0 ≤ r`. -/
theorem timeScaleIntegral_lt_one {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {r : ℝ} (hr : 0 ≤ r) :
    timeScaleIntegral Φ r < 1 := by
  have hint_r : IntegrableOn Φ (Ioi r) := hΦ.integrableOn.mono_set (Ioi_subset_Ioi hr)
  have hint_r1 : IntegrableOn Φ (Ioi (r + 1)) :=
    hΦ.integrableOn.mono_set (Ioi_subset_Ioi (by linarith))
  have hsum : timeScaleIntegral Φ r + ∫ z in Ioi r, Φ z = 1 := by
    rw [timeScaleIntegral_def, ← hΦ.integral_eq_one]
    exact intervalIntegral.integral_interval_add_Ioi hΦ.integrableOn hint_r
  have htail : (∫ z in r..(r + 1), Φ z) + ∫ z in Ioi (r + 1), Φ z = ∫ z in Ioi r, Φ z :=
    intervalIntegral.integral_interval_add_Ioi hint_r hint_r1
  have hpos_seg : 0 < ∫ z in r..(r + 1), Φ z := intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_timeScaleFunc hΦ hr (by linarith))
    (fun _ hz ↦ hΦ.pos (hr.trans_lt hz.1)) (lt_add_one r)
  have hnn_tail : 0 ≤ ∫ z in Ioi (r + 1), Φ z :=
    setIntegral_nonneg measurableSet_Ioi fun z (hz : r + 1 < z) ↦ (hΦ.pos (by linarith)).le
  linarith

/-- `PaperLib.ODE.timeScaleIntegral Φ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_timeScaleIntegral {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    StrictMonoOn (timeScaleIntegral Φ) (Ici 0) := fun x hx y hy hxy ↦ by
  have hsub := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_timeScaleFunc hΦ le_rfl hx) (intervalIntegrable_timeScaleFunc hΦ hx hy)
  have hpos : 0 < ∫ z in x..y, Φ z := intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_timeScaleFunc hΦ hx hy) (fun _ hz ↦ hΦ.pos (hx.trans_lt hz.1)) hxy
  rw [timeScaleIntegral_def, timeScaleIntegral_def]; linarith

/-- `PaperLib.ODE.timeScaleIntegral Φ` is continuous on `[0, ∞)`. -/
theorem continuousOn_timeScaleIntegral {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    ContinuousOn (timeScaleIntegral Φ) (Ici 0) := fun r hr ↦ by
  have hint : IntervalIntegrable Φ volume 0 (r + 1) :=
    intervalIntegrable_timeScaleFunc hΦ le_rfl (by linarith [mem_Ici.mp hr])
  have hcont_Icc : ContinuousOn (timeScaleIntegral Φ) (Icc 0 (r + 1)) := by
    have heq : uIcc (0 : ℝ) (r + 1) = Icc 0 (r + 1) := uIcc_of_le (by linarith [mem_Ici.mp hr])
    change ContinuousOn (fun b ↦ ∫ z in (0 : ℝ)..b, Φ z) (Icc 0 (r + 1))
    simpa only [heq] using intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  exact (hcont_Icc r ⟨hr, (lt_add_one r).le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio (r + 1), isOpen_Iio, lt_add_one r,
      fun s (hs : s ∈ Iio (r + 1) ∩ Ici 0) ↦ ⟨mem_Ici.mp hs.2, (mem_Iio.mp hs.1).le⟩⟩)

/-- `PaperLib.ODE.timeScaleIntegral Φ` is differentiable at every `r > 0` with derivative `Φ r`. -/
theorem hasDerivAt_timeScaleIntegral {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (timeScaleIntegral Φ) (Φ r) r :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_timeScaleFunc hΦ le_rfl hr.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hΦ.continuousOn r hr)
    (hΦ.continuousOn.continuousAt (Ioi_mem_nhds hr))

/-- `PaperLib.ODE.timeScaleIntegral Φ r → 1` as `r → +∞`. -/
theorem tendsto_timeScaleIntegral_atTop {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    Tendsto (timeScaleIntegral Φ) atTop (𝓝 1) := by
  change Tendsto (fun r ↦ ∫ z in (0 : ℝ)..r, Φ z) atTop (𝓝 1)
  simpa only [id_eq, hΦ.integral_eq_one] using
    intervalIntegral_tendsto_integral_Ioi 0 hΦ.integrableOn tendsto_id

/-- Inverse time-scale integral `PaperLib.ODE.timeScaleInv Φ u` on `[0, 1)`, returning `0` for
`u ≤ 0` and `sSup {r : ℝ | 0 ≤ r ∧ timeScaleIntegral Φ r ≤ u}` otherwise. -/
noncomputable def timeScaleInv (Φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else sSup {r : ℝ | 0 ≤ r ∧ timeScaleIntegral Φ r ≤ u}

/-- Explicit defining formula for `PaperLib.ODE.timeScaleInv`. -/
theorem timeScaleInv_def (Φ : ℝ → ℝ) (u : ℝ) : timeScaleInv Φ u =
    if u ≤ 0 then 0 else sSup {r : ℝ | 0 ≤ r ∧ timeScaleIntegral Φ r ≤ u} := by rfl

@[simp, grind =]
theorem timeScaleInv_zero (Φ : ℝ → ℝ) : timeScaleInv Φ 0 = 0 := by simp [timeScaleInv_def]

/-- `PaperLib.ODE.timeScaleInv Φ u = 0` for every `u ≤ 0`. -/
theorem timeScaleInv_of_nonpos (Φ : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) : timeScaleInv Φ u = 0 := by
  rw [timeScaleInv_def, ite_eq_left hu]

/-- `PaperLib.ODE.timeScaleInv Φ u` is always nonnegative. -/
theorem timeScaleInv_nonneg (Φ : ℝ → ℝ) (u : ℝ) : 0 ≤ timeScaleInv Φ u := by
  rw [timeScaleInv_def]; split_ifs
  · exact le_rfl
  · exact Real.sSup_nonneg fun _ h ↦ h.1

/-- Right-inverse law: `timeScaleIntegral Φ (timeScaleInv Φ u) = u` for all `u ∈ [0, 1)`. -/
theorem timeScaleIntegral_timeScaleInv {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {u : ℝ}
    (hu : u ∈ Ico 0 1) : timeScaleIntegral Φ (timeScaleInv Φ u) = u := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp
  · obtain ⟨R, hRu, hR0⟩ := (((tendsto_timeScaleIntegral_atTop hΦ).eventually
      (lt_mem_nhds hu.2)).and (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc hR0
      ((continuousOn_timeScaleIntegral hΦ).mono Icc_subset_Ici_self)
      (by rw [timeScaleIntegral_zero]; exact ⟨hu0.le, hRu.le⟩)
    let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ timeScaleIntegral Φ r ≤ u}
    have hS_ub : ∀ r ∈ S, r ≤ r₀ := fun r hr ↦
      (strictMonoOn_timeScaleIntegral hΦ).le_iff_le hr.1 hr₀_mem.1 |>.mp
        (hr.2.trans_eq hr₀_eq.symm)
    have hsSup_eq : sSup S = r₀ := le_antisymm
      (csSup_le ⟨r₀, hr₀_mem.1, hr₀_eq.le⟩ hS_ub) (le_csSup ⟨r₀, hS_ub⟩ ⟨hr₀_mem.1, hr₀_eq.le⟩)
    rw [timeScaleInv_def, ite_eq_right hu0.not_ge]
    change timeScaleIntegral Φ (sSup S) = u
    rw [hsSup_eq, hr₀_eq]

/-- Strict positivity of `PaperLib.ODE.timeScaleInv Φ u` for `u ∈ (0, 1)`. -/
theorem timeScaleInv_pos_of_pos {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {u : ℝ}
    (hu : u ∈ Ioo 0 1) : 0 < timeScaleInv Φ u := by
  rcases (timeScaleInv_nonneg Φ u).eq_or_lt with h0 | hpos
  · have heq := timeScaleIntegral_timeScaleInv hΦ (Ioo_subset_Ico_self hu)
    rw [← h0, timeScaleIntegral_zero] at heq; exact absurd heq hu.1.ne
  · exact hpos

/-- Left-inverse law: `timeScaleInv Φ (timeScaleIntegral Φ r) = r` for all `0 ≤ r`. -/
theorem timeScaleInv_timeScaleIntegral {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {r : ℝ}
    (hr : 0 ≤ r) : timeScaleInv Φ (timeScaleIntegral Φ r) = r :=
  (strictMonoOn_timeScaleIntegral hΦ).injOn (timeScaleInv_nonneg Φ _) hr
    (timeScaleIntegral_timeScaleInv hΦ
      ⟨timeScaleIntegral_nonneg hΦ hr, timeScaleIntegral_lt_one hΦ hr⟩)

/-- `PaperLib.ODE.timeScaleInv Φ` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_timeScaleInv {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    StrictMonoOn (timeScaleInv Φ) (Ico 0 1) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
  by_contra hnot
  have himg := (strictMonoOn_timeScaleIntegral hΦ).monotoneOn
    (timeScaleInv_nonneg Φ u₂) (timeScaleInv_nonneg Φ u₁) (not_lt.mp hnot)
  rw [timeScaleIntegral_timeScaleInv hΦ hu₁, timeScaleIntegral_timeScaleInv hΦ hu₂] at himg
  exact hlt.not_ge himg

/-- `PaperLib.ODE.timeScaleInv Φ` is continuous on `[0, 1)`. -/
theorem continuousOn_timeScaleInv {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) :
    ContinuousOn (timeScaleInv Φ) (Ico 0 1) := fun u hu ↦ by
  rcases hu.1.eq_or_lt with rfl | hu0
  · refine ((strictMonoOn_timeScaleInv hΦ).continuousWithinAt_right_of_surjOn
      (Ico_mem_nhdsGE zero_lt_one) fun r hr ↦ ?_).mono Ico_subset_Ici_self
    rw [timeScaleInv_zero] at hr
    exact ⟨timeScaleIntegral Φ r,
      ⟨timeScaleIntegral_nonneg hΦ hr.le, timeScaleIntegral_lt_one hΦ hr.le⟩,
      timeScaleInv_timeScaleIntegral hΦ hr.le⟩
  · have himg_eq : timeScaleInv Φ '' Ioo 0 1 = Ioi 0 := by
      ext r
      exact ⟨fun ⟨_, hv, hr⟩ ↦ hr ▸ timeScaleInv_pos_of_pos hΦ hv, fun hr ↦
        ⟨timeScaleIntegral Φ r, ⟨timeScaleIntegral_pos hΦ hr, timeScaleIntegral_lt_one hΦ hr.le⟩,
          timeScaleInv_timeScaleIntegral hΦ hr.le⟩⟩
    exact (((strictMonoOn_timeScaleInv hΦ).mono Ioo_subset_Ico_self).continuousAt_of_image_mem_nhds
      (Ioo_mem_nhds hu0 hu.2)
      (himg_eq ▸ Ioi_mem_nhds (timeScaleInv_pos_of_pos hΦ ⟨hu0, hu.2⟩))).continuousWithinAt

/-- At every `u ∈ (0, 1)`, `PaperLib.ODE.timeScaleInv Φ` has derivative
`(Φ (timeScaleInv Φ u))⁻¹`. -/
theorem hasDerivAt_timeScaleInv {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt (timeScaleInv Φ) (Φ (timeScaleInv Φ u))⁻¹ u := by
  have hr : 0 < timeScaleInv Φ u := timeScaleInv_pos_of_pos hΦ hu
  rw [mem_Ioo] at hu
  exact (hasDerivAt_timeScaleIntegral hΦ hr).of_local_left_inverse
    ((continuousOn_timeScaleInv hΦ).continuousAt (Ico_mem_nhds hu.1 hu.2)) (hΦ.pos hr).ne'
    (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) fun _ hy ↦
      timeScaleIntegral_timeScaleInv hΦ (Ioo_subset_Ico_self hy))

end TimeScaleFunc

/-! ### 3. Exact Scalar Predefined-Time Time-Scale ODE -/

section TimeScaleODE

private lemma sign_mul_abs_eq_self (x : ℝ) : Real.sign x * |x| = x := by
  obtain hn | rfl | hp := lt_trichotomy x 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

private lemma abs_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

private lemma sign_mul_pos {x r : ℝ} (hx : x ≠ 0) (hr : 0 < r) :
    Real.sign (Real.sign x * r) = Real.sign x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · rw [Real.sign_of_neg hn, neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr hr)]
  · rw [Real.sign_of_pos hp, one_mul, Real.sign_of_pos hr]

/-- Exact scalar trajectory family `(x₀, t₀, t) ↦ x(t; x₀, t₀)` solving
`x' = -(1 / T_c) * timeScalePsi Φ x` with `x(t₀) = x₀` and hitting `0` at
`t₀ + T_c * timeScaleIntegral Φ |x₀|`. Argument order `(x₀, t₀, t)` matches
`PaperLib.ODE.IsFixedTimeStableWith`. -/
noncomputable def timeScaleSol (Φ : ℝ → ℝ) (T_c x₀ t₀ t : ℝ) : ℝ :=
  Real.sign x₀ *
    if t - t₀ < T_c * timeScaleIntegral Φ |x₀| then
      timeScaleInv Φ (timeScaleIntegral Φ |x₀| - (t - t₀) / T_c)
    else 0

/-- Explicit defining formula for `PaperLib.ODE.timeScaleSol`. -/
theorem timeScaleSol_def (Φ : ℝ → ℝ) (T_c x₀ t₀ t : ℝ) :
    timeScaleSol Φ T_c x₀ t₀ t =
      Real.sign x₀ *
        if t - t₀ < T_c * timeScaleIntegral Φ |x₀| then
          timeScaleInv Φ (timeScaleIntegral Φ |x₀| - (t - t₀) / T_c)
        else 0 := by rfl

@[simp, grind =]
theorem timeScaleSol_zero_init (Φ : ℝ → ℝ) (T_c t₀ t : ℝ) :
    timeScaleSol Φ T_c 0 t₀ t = 0 := by
  simp [timeScaleSol_def]

/-- Initial value `PaperLib.ODE.timeScaleSol Φ T_c x₀ t₀ t₀ = x₀`. -/
@[grind =]
theorem timeScaleSol_init {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c : ℝ} (hT : 0 < T_c)
    (x₀ t₀ : ℝ) :
    timeScaleSol Φ T_c x₀ t₀ t₀ = x₀ := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀; simp
  · have hpos : 0 < T_c * timeScaleIntegral Φ |x₀| :=
      mul_pos hT (timeScaleIntegral_pos hΦ (abs_pos.mpr hx₀))
    rw [timeScaleSol_def, sub_self, ite_eq_left hpos, zero_div, sub_zero,
      timeScaleInv_timeScaleIntegral hΦ (abs_nonneg x₀), sign_mul_abs_eq_self]

/-- Extinction after the hitting time: `t₀ + T_c * timeScaleIntegral Φ |x₀| ≤ t` implies
`PaperLib.ODE.timeScaleSol Φ T_c x₀ t₀ t = 0`. -/
theorem timeScaleSol_eq_zero_of_ge {Φ : ℝ → ℝ} {T_c x₀ t₀ t : ℝ}
    (ht : t₀ + T_c * timeScaleIntegral Φ |x₀| ≤ t) : timeScaleSol Φ T_c x₀ t₀ t = 0 := by
  rw [timeScaleSol_def, ite_eq_right (not_lt.mpr (by linarith)), mul_zero]

/-- Strict nonvanishing prior to the hitting time: for
`t ∈ [t₀, t₀ + T_c * timeScaleIntegral Φ |x₀|)`, `PaperLib.ODE.timeScaleSol Φ T_c x₀ t₀ t ≠ 0`. -/
theorem timeScaleSol_ne_zero_of_lt {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c : ℝ} (hT : 0 < T_c)
    {x₀ t₀ t : ℝ} (ht : t ∈ Ico t₀ (t₀ + T_c * timeScaleIntegral Φ |x₀|)) :
    timeScaleSol Φ T_c x₀ t₀ t ≠ 0 := by
  have hx₀ : x₀ ≠ 0 := by
    rintro rfl; simp only [abs_zero, timeScaleIntegral_zero, mul_zero, add_zero] at ht
    exact (ht.1.trans_lt ht.2).false
  have hu : timeScaleIntegral Φ |x₀| - (t - t₀) / T_c ∈ Ioo 0 1 :=
    ⟨sub_pos.mpr ((div_lt_iff₀ hT).mpr (by linarith [ht.2])),
      (sub_le_self _ (div_nonneg (sub_nonneg.mpr ht.1) hT.le)).trans_lt
        (timeScaleIntegral_lt_one hΦ (abs_nonneg x₀))⟩
  rw [timeScaleSol_def, ite_eq_left (sub_lt_iff_lt_add'.mpr ht.2)]
  exact mul_ne_zero (Real.sign_eq_zero_iff.not.mpr hx₀) (timeScaleInv_pos_of_pos hΦ hu).ne'

/-- Norm monotonicity along `PaperLib.ODE.timeScaleSol`: `|timeScaleSol Φ T_c x₀ t₀ t| ≤ |x₀|`
for all `t ≥ t₀`. -/
theorem abs_timeScaleSol_le {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c : ℝ} (hT : 0 < T_c)
    {x₀ t₀ t : ℝ} (ht : t₀ ≤ t) : |timeScaleSol Φ T_c x₀ t₀ t| ≤ |x₀| := by
  by_cases hlt : t < t₀ + T_c * timeScaleIntegral Φ |x₀|
  · have hx₀ : x₀ ≠ 0 := by
      rintro rfl; simp only [abs_zero, timeScaleIntegral_zero, mul_zero, add_zero] at hlt
      exact (ht.trans_lt hlt).false
    have hu₀ : timeScaleIntegral Φ |x₀| ∈ Ico 0 1 :=
      ⟨timeScaleIntegral_nonneg hΦ (abs_nonneg x₀), timeScaleIntegral_lt_one hΦ (abs_nonneg x₀)⟩
    have hu : timeScaleIntegral Φ |x₀| - (t - t₀) / T_c ∈ Ico 0 1 :=
      ⟨sub_nonneg.mpr ((div_le_iff₀ hT).mpr (by linarith)),
        (sub_le_self _ (div_nonneg (sub_nonneg.mpr ht) hT.le)).trans_lt hu₀.2⟩
    rw [timeScaleSol_def, ite_eq_left (sub_lt_iff_lt_add'.mpr hlt), abs_mul,
      abs_sign_of_ne_zero hx₀, one_mul, abs_of_nonneg (timeScaleInv_nonneg Φ _)]
    calc timeScaleInv Φ (timeScaleIntegral Φ |x₀| - (t - t₀) / T_c)
        ≤ timeScaleInv Φ (timeScaleIntegral Φ |x₀|) := (strictMonoOn_timeScaleInv hΦ).monotoneOn
          hu hu₀ (sub_le_self _ (div_nonneg (sub_nonneg.mpr ht) hT.le))
      _ = |x₀| := timeScaleInv_timeScaleIntegral hΦ (abs_nonneg x₀)
  · rw [timeScaleSol_eq_zero_of_ge (not_lt.mp hlt), abs_zero]; exact abs_nonneg x₀

private lemma timeScaleSol_eq_max {Φ : ℝ → ℝ} {T_c : ℝ} (hT : 0 < T_c) (x₀ t₀ t : ℝ) :
    timeScaleSol Φ T_c x₀ t₀ t =
      Real.sign x₀ * timeScaleInv Φ (max (timeScaleIntegral Φ |x₀| - (t - t₀) / T_c) 0) := by
  rw [timeScaleSol_def]; congr 1; split_ifs with hlt
  · rw [max_eq_left (sub_pos.mpr ((div_lt_iff₀ hT).mpr (by linarith))).le]
  · rw [max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hT).mpr (by linarith [not_lt.mp hlt]))),
      timeScaleInv_zero]

/-- Forward continuity of `PaperLib.ODE.timeScaleSol Φ T_c x₀ t₀` on `[t₀, ∞)`. -/
theorem continuousOn_timeScaleSol {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c : ℝ} (hT : 0 < T_c)
    (x₀ t₀ : ℝ) : ContinuousOn (timeScaleSol Φ T_c x₀ t₀) (Ici t₀) := by
  have hcomp : ContinuousOn (fun t ↦ Real.sign x₀ *
      timeScaleInv Φ (max (timeScaleIntegral Φ |x₀| - (t - t₀) / T_c) 0)) (Ici t₀) := by
    refine continuousOn_const.mul ((continuousOn_timeScaleInv hΦ).comp
      (Continuous.continuousOn (by fun_prop)) fun t ht ↦ ⟨le_max_right _ _, max_lt ?_ zero_lt_one⟩)
    exact (sub_le_self _ (div_nonneg (sub_nonneg.mpr ht) hT.le)).trans_lt
      (timeScaleIntegral_lt_one hΦ (abs_nonneg x₀))
  exact hcomp.congr fun t _ ↦ timeScaleSol_eq_max hT x₀ t₀ t

/-- Exact ODE identity prior to hitting `0`: on `(t₀, t₀ + T_c * timeScaleIntegral Φ |x₀|)`,
`PaperLib.ODE.timeScaleSol Φ T_c x₀ t₀` has derivative
`-(1 / T_c) * timeScalePsi Φ (timeScaleSol ...)`. -/
theorem hasDerivAt_timeScaleSol_of_lt {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c : ℝ} (hT : 0 < T_c)
    {x₀ t₀ t : ℝ} (ht : t ∈ Ioo t₀ (t₀ + T_c * timeScaleIntegral Φ |x₀|)) :
    HasDerivAt (timeScaleSol Φ T_c x₀ t₀)
      (-(1 / T_c) * timeScalePsi Φ (timeScaleSol Φ T_c x₀ t₀ t)) t := by
  have hx₀ : x₀ ≠ 0 := by
    rintro rfl; simp only [abs_zero, timeScaleIntegral_zero, mul_zero, add_zero] at ht
    exact (ht.1.trans ht.2).false
  let u : ℝ → ℝ := fun s ↦ timeScaleIntegral Φ |x₀| - (s - t₀) / T_c
  have hu_mem : u t ∈ Ioo 0 1 :=
    ⟨sub_pos.mpr ((div_lt_iff₀ hT).mpr (by linarith [ht.2])),
      (sub_le_self _ (div_nonneg (sub_nonneg.mpr ht.1.le) hT.le)).trans_lt
        (timeScaleIntegral_lt_one hΦ (abs_nonneg x₀))⟩
  have hu_deriv : HasDerivAt u (-(1 / T_c)) t := by
    simpa [u] using (((hasDerivAt_id t).sub_const t₀).div_const T_c).const_sub
      (timeScaleIntegral Φ |x₀|)
  have hinv_deriv := ((hasDerivAt_timeScaleInv hΦ hu_mem).comp t hu_deriv).const_mul (Real.sign x₀)
  have heq : timeScaleSol Φ T_c x₀ t₀ =ᶠ[𝓝 t] fun s ↦ Real.sign x₀ * timeScaleInv Φ (u s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [timeScaleSol_def, ite_eq_left (by linarith [hs.2])]
  have hr_pos : 0 < timeScaleInv Φ (u t) := timeScaleInv_pos_of_pos hΦ hu_mem
  have hpsi : timeScalePsi Φ (timeScaleSol Φ T_c x₀ t₀ t) =
      (Φ (timeScaleInv Φ (u t)))⁻¹ * Real.sign x₀ := by
    rw [heq.eq_of_nhds, timeScalePsi_def,
      ite_eq_right (mul_ne_zero (Real.sign_eq_zero_iff.not.mpr hx₀) hr_pos.ne'),
      abs_mul, abs_sign_of_ne_zero hx₀, one_mul, abs_of_pos hr_pos, sign_mul_pos hx₀ hr_pos]
  refine (hinv_deriv.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hpsi]; ring

/-- Exact ODE identity after hitting `0`: for `t₀ + T_c * timeScaleIntegral Φ |x₀| < t`,
`PaperLib.ODE.timeScaleSol Φ T_c x₀ t₀` has derivative `0 = -(1 / T_c) * timeScalePsi Φ 0`. -/
theorem hasDerivAt_timeScaleSol_of_gt {Φ : ℝ → ℝ} {T_c x₀ t₀ t : ℝ}
    (ht : t₀ + T_c * timeScaleIntegral Φ |x₀| < t) :
    HasDerivAt (timeScaleSol Φ T_c x₀ t₀)
      (-(1 / T_c) * timeScalePsi Φ (timeScaleSol Φ T_c x₀ t₀ t)) t := by
  have hzero : timeScaleSol Φ T_c x₀ t₀ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact timeScaleSol_eq_zero_of_ge hs.le
  rw [hzero.eq_of_nhds, timeScalePsi_zero, mul_zero]
  exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero

private lemma timeScaleIntegral_abs_sub_eq_of_ne_zero {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c : ℝ} (hT : 0 < T_c) {y : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hy_cont : ContinuousOn y (Icc a b)) (hy_ne : ∀ t ∈ Icc a b, y t ≠ 0)
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (-(1 / T_c) * timeScalePsi Φ (y t)) t) :
    timeScaleIntegral Φ |y b| = timeScaleIntegral Φ |y a| - (b - a) / T_c := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let w : ℝ → ℝ := fun t ↦ timeScaleIntegral Φ |y t| + t / T_c
  have hw_cont : ContinuousOn w (Icc a b) :=
    ((continuousOn_timeScaleIntegral hΦ).comp hy_cont.abs fun _ _ ↦ abs_nonneg _).add
      (Continuous.continuousOn (by fun_prop))
  have hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w 0 t := fun t ht ↦ by
    have hyt_ne : y t ≠ 0 := hy_ne t (Ioo_subset_Icc_self ht)
    have hct : ContinuousAt y t := hy_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have habs_deriv : HasDerivAt (fun s ↦ |y s|) (-(1 / T_c) * (Φ |y t|)⁻¹) t := by
      rcases lt_or_gt_of_ne hyt_ne with hneg | hpos
      · have heq := (hct.tendsto.eventually (Iio_mem_nhds hneg)).mono fun _ hs ↦ abs_of_neg hs
        refine ((hy_deriv t ht).fun_neg.congr_of_eventuallyEq heq).congr_deriv ?_
        rw [timeScalePsi_of_neg hneg, abs_of_neg hneg]; ring
      · have heq := (hct.tendsto.eventually (Ioi_mem_nhds hpos)).mono fun _ hs ↦ abs_of_pos hs
        refine ((hy_deriv t ht).congr_of_eventuallyEq heq).congr_deriv ?_
        rw [timeScalePsi_of_pos hpos, abs_of_pos hpos]
    have hΦ_pos : Φ |y t| ≠ 0 := (hΦ.pos (abs_pos.mpr hyt_ne)).ne'
    have hmul : Φ |y t| * (-(1 / T_c) * (Φ |y t|)⁻¹) = -(1 / T_c) := by field_simp [hΦ_pos]
    have hw_int := ((hasDerivAt_timeScaleIntegral hΦ (abs_pos.mpr hyt_ne)).comp t
      habs_deriv).congr_deriv hmul
    exact (hw_int.add ((hasDerivAt_id t).div_const T_c)).congr_deriv (by ring)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) hlt hw_cont hw_deriv
  have hwb : w b = w a := by
    have hdiv : (w b - w a) / (b - a) = 0 := hc.symm
    rw [div_eq_zero_iff] at hdiv
    exact hdiv.elim (fun h ↦ by linarith) fun h ↦ absurd h (sub_ne_zero.mpr hlt.ne')
  dsimp only [w] at hwb; linarith [show b / T_c - a / T_c = (b - a) / T_c by ring]

private lemma timeScaleIntegral_abs_tendsto_sub {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c t₀ x₀ b : ℝ} (hbt : t₀ < b) {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Ici t₀))
    (h_eq : ∀ t ∈ Ioo t₀ b,
      timeScaleIntegral Φ |y t| = timeScaleIntegral Φ |x₀| - (t - t₀) / T_c) :
    timeScaleIntegral Φ |y b| = timeScaleIntegral Φ |x₀| - (b - t₀) / T_c := by
  have hcw : ContinuousWithinAt (fun s ↦ timeScaleIntegral Φ |y s|) (Ioo t₀ b) b :=
    ((continuousOn_timeScaleIntegral hΦ).comp hy_cont.abs fun _ _ ↦ abs_nonneg _)
      b hbt.le |>.mono fun _ h ↦ h.1.le
  have hcr : ContinuousWithinAt
      (fun s ↦ timeScaleIntegral Φ |x₀| - (s - t₀) / T_c) (Ioo t₀ b) b :=
    Continuous.continuousWithinAt (by fun_prop)
  have hne : (𝓝[Ioo t₀ b] b).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hbt]; infer_instance
  exact tendsto_nhds_unique_of_eventuallyEq hcw hcr (eventually_nhdsWithin_of_forall h_eq)

/-- **Pre-zero uniqueness for `x' = -(1 / T_c) * timeScalePsi Φ x`**: any continuous trajectory
`y` on `[t₀, ∞)` with `y t₀ = x₀` solving `y'(t) = -(1 / T_c) * timeScalePsi Φ (y t)` whenever
`t > t₀` and `y t ≠ 0` coincides with `PaperLib.ODE.timeScaleSol Φ T_c x₀ t₀` on
`[t₀, t₀ + T_c * timeScaleIntegral Φ |x₀|]` and vanishes at `t₀ + T_c * timeScaleIntegral Φ |x₀|`.
-/
theorem timeScaleSol_unique_before_zero {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c : ℝ}
    (hT : 0 < T_c) {x₀ t₀ : ℝ} {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Ici t₀))
    (hy_init : y t₀ = x₀)
    (hy_deriv : ∀ t, t₀ < t → y t ≠ 0 → HasDerivAt y (-(1 / T_c) * timeScalePsi Φ (y t)) t) :
    (∀ t ∈ Icc t₀ (t₀ + T_c * timeScaleIntegral Φ |x₀|), y t = timeScaleSol Φ T_c x₀ t₀ t) ∧
    y (t₀ + T_c * timeScaleIntegral Φ |x₀|) = 0 := by
  let Tstar : ℝ := t₀ + T_c * timeScaleIntegral Φ |x₀|
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    have hTstar : Tstar = t₀ := by simp [Tstar]
    refine ⟨fun t ht ↦ ?_, by rw [abs_zero, timeScaleIntegral_zero, mul_zero, add_zero, hy_init]⟩
    have : t = t₀ := le_antisymm (hTstar ▸ ht.2) ht.1; subst this; simp [hy_init]
  · have hTstar_gt : t₀ < Tstar := by
      dsimp only [Tstar]; linarith [mul_pos hT (timeScaleIntegral_pos hΦ (abs_pos.mpr hx₀))]
    have hne_before : ∀ t ∈ Ico t₀ Tstar, y t ≠ 0 := fun t ht hyt ↦ by
      let Z : Set ℝ := {s ∈ Icc t₀ Tstar | y s = 0}
      have hZc : IsClosed Z := (hy_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
      have hZ_bdd : BddBelow Z := ⟨t₀, fun _ h ↦ h.1.1⟩
      let s₀ := sInf Z
      have hs₀ : s₀ ∈ Z := hZc.csInf_mem ⟨t, ⟨ht.1, ht.2.le⟩, hyt⟩ hZ_bdd
      have hs₀_gt : t₀ < s₀ := lt_of_le_of_ne hs₀.1.1 fun h ↦ hx₀ (hy_init ▸ h ▸ hs₀.2)
      have hne_s₀ : ∀ s ∈ Ico t₀ s₀, y s ≠ 0 := fun s hs hys ↦ (not_le_of_gt hs.2)
        (csInf_le hZ_bdd ⟨⟨hs.1, hs.2.le.trans hs₀.1.2⟩, hys⟩)
      have heq_s₀ := timeScaleIntegral_abs_tendsto_sub hΦ hs₀_gt hy_cont fun b hb ↦ by
        have hres := timeScaleIntegral_abs_sub_eq_of_ne_zero hΦ hT hb.1.le
          (hy_cont.mono fun _ h ↦ h.1) (fun s hs ↦ hne_s₀ s ⟨hs.1, hs.2.trans_lt hb.2⟩)
          (fun s hs ↦ hy_deriv s hs.1 (hne_s₀ s ⟨hs.1.le, hs.2.trans hb.2⟩))
        rwa [hy_init] at hres
      rw [hs₀.2, abs_zero, timeScaleIntegral_zero] at heq_s₀
      have hs₀_eq : s₀ = Tstar := by
        dsimp only [Tstar]
        have hmul : (s₀ - t₀) / T_c = timeScaleIntegral Φ |x₀| := by linarith
        linarith [(div_eq_iff hT.ne').mp hmul]
      exact ((csInf_le hZ_bdd ⟨⟨ht.1, ht.2.le⟩, hyt⟩).trans_lt ht.2).ne hs₀_eq
    have hw_Ico : ∀ t ∈ Ico t₀ Tstar,
        timeScaleIntegral Φ |y t| = timeScaleIntegral Φ |x₀| - (t - t₀) / T_c := fun t ht ↦ by
      have hres := timeScaleIntegral_abs_sub_eq_of_ne_zero hΦ hT ht.1
        (hy_cont.mono fun _ h ↦ h.1) (fun s hs ↦ hne_before s ⟨hs.1, hs.2.trans_lt ht.2⟩)
        (fun s hs ↦ hy_deriv s hs.1 (hne_before s ⟨hs.1.le, hs.2.trans ht.2⟩))
      rwa [hy_init] at hres
    have hw_Tstar := timeScaleIntegral_abs_tendsto_sub hΦ hTstar_gt hy_cont
      fun b hb ↦ hw_Ico b (Ioo_subset_Ico_self hb)
    have hw_Tstar_zero : timeScaleIntegral Φ |y Tstar| = 0 := by
      dsimp only [Tstar] at hw_Tstar ⊢
      have hdiv : (t₀ + T_c * timeScaleIntegral Φ |x₀| - t₀) / T_c =
          timeScaleIntegral Φ |x₀| := by field_simp [hT.ne']; ring
      linarith
    have hy_Tstar : y Tstar = 0 := abs_eq_zero.mp ((strictMonoOn_timeScaleIntegral hΦ).injOn
      (abs_nonneg _) le_rfl (hw_Tstar_zero.trans (timeScaleIntegral_zero Φ).symm))
    refine ⟨fun t ht ↦ ?_, hy_Tstar⟩
    rcases ht.2.eq_or_lt with rfl | ht_lt
    · rw [hy_Tstar, timeScaleSol_eq_zero_of_ge le_rfl]
    · have hsign_eq : Real.sign (y t) = Real.sign x₀ := by
        have h0_nm : ∀ s ∈ Icc t₀ t, y s ≠ 0 :=
          fun s hs ↦ hne_before s ⟨hs.1, hs.2.trans_lt ht_lt⟩
        have hy_sub : ContinuousOn y (Icc t₀ t) := hy_cont.mono fun _ h ↦ h.1
        rcases lt_or_gt_of_ne hx₀ with hneg | hpos
        · have hyt : y t < 0 := by
            by_contra hnot
            obtain ⟨s, hs, hys⟩ := intermediate_value_Icc ht.1 hy_sub
              ⟨hy_init ▸ hneg.le, not_lt.mp hnot⟩
            exact h0_nm s hs hys
          rw [Real.sign_of_neg hyt, Real.sign_of_neg hneg]
        · have hyt : 0 < y t := by
            by_contra hnot
            obtain ⟨s, hs, hys⟩ := intermediate_value_Icc' ht.1 hy_sub
              ⟨not_lt.mp hnot, hy_init ▸ hpos.le⟩
            exact h0_nm s hs hys
          rw [Real.sign_of_pos hyt, Real.sign_of_pos hpos]
      have habs_eq : |y t| = timeScaleInv Φ (timeScaleIntegral Φ |x₀| - (t - t₀) / T_c) := by
        rw [← hw_Ico t ⟨ht.1, ht_lt⟩, timeScaleInv_timeScaleIntegral hΦ (abs_nonneg _)]
      rw [timeScaleSol_def, ite_eq_left (show t - t₀ < T_c * timeScaleIntegral Φ |x₀| by
        linarith [ht_lt]), ← habs_eq, ← hsign_eq, sign_mul_abs_eq_self]

/-- **Global uniqueness for `x' = -(1 / T_c) * timeScalePsi Φ x` with forward invariance at `0`**:
if `y` additionally remains `0` once `0` is reached, then `y` coincides with `timeScaleSol` on
all of `[t₀, ∞)`. -/
theorem timeScaleSol_unique_of_forward_invariant {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c : ℝ} (hT : 0 < T_c) {x₀ t₀ : ℝ} {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Ici t₀))
    (hy_init : y t₀ = x₀)
    (hy_deriv : ∀ t, t₀ < t → y t ≠ 0 → HasDerivAt y (-(1 / T_c) * timeScalePsi Φ (y t)) t)
    (hy_inv : ∀ s t, t₀ ≤ s → s ≤ t → y s = 0 → y t = 0) :
    ∀ t ≥ t₀, y t = timeScaleSol Φ T_c x₀ t₀ t := by
  have hpre := timeScaleSol_unique_before_zero hΦ hT hy_cont hy_init hy_deriv
  have hTstar_ge : t₀ ≤ t₀ + T_c * timeScaleIntegral Φ |x₀| :=
    le_add_of_nonneg_right (mul_nonneg hT.le (timeScaleIntegral_nonneg hΦ (abs_nonneg x₀)))
  intro t ht
  rcases le_or_gt t (t₀ + T_c * timeScaleIntegral Φ |x₀|) with hle | hgt
  · exact hpre.1 t ⟨ht, hle⟩
  · rw [hy_inv _ t hTstar_ge hgt.le hpre.2, timeScaleSol_eq_zero_of_ge hgt.le]

/-- Exact settling time of `PaperLib.ODE.timeScaleSol Φ T_c x₀ t₀`:
`settlingTime (timeScaleSol Φ T_c x₀ t₀) t₀ = ENNReal.ofReal (T_c * timeScaleIntegral Φ |x₀|)`. -/
theorem settlingTime_timeScaleSol {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c : ℝ} (hT : 0 < T_c)
    (x₀ t₀ : ℝ) :
    settlingTime (timeScaleSol Φ T_c x₀ t₀) t₀ =
      ENNReal.ofReal (T_c * timeScaleIntegral Φ |x₀|) := by
  have hnn : t₀ ≤ t₀ + T_c * timeScaleIntegral Φ |x₀| :=
    le_add_of_nonneg_right (mul_nonneg hT.le (timeScaleIntegral_nonneg hΦ (abs_nonneg x₀)))
  simpa only [add_sub_cancel_left] using
    settlingTime_eq_of_first_zero hnn
      (fun _ ht ↦ timeScaleSol_ne_zero_of_lt hΦ hT ht)
      (fun _ ht ↦ timeScaleSol_eq_zero_of_ge ht)

/-- Exact supremum of settling times across all initial states `x₀ : ℝ` equals
`ENNReal.ofReal T_c`. -/
theorem sSup_settlingTime_timeScaleSol {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c : ℝ}
    (hT : 0 < T_c) (t₀ : ℝ) :
    sSup (Set.range fun x₀ : ℝ ↦ settlingTime (timeScaleSol Φ T_c x₀ t₀) t₀) =
      ENNReal.ofReal T_c := by
  simp_rw [settlingTime_timeScaleSol hΦ hT _ t₀]
  refine le_antisymm (sSup_le ?_) (le_of_forall_lt fun a ha ↦ ?_)
  · rintro _ ⟨x₀, rfl⟩
    exact ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hT.le (timeScaleIntegral_lt_one hΦ (abs_nonneg x₀)).le)
  · have ha_ne_top : a ≠ ⊤ := (ha.trans ENNReal.ofReal_lt_top).ne
    have ha_real : a.toReal < T_c :=
      ((ENNReal.toReal_lt_toReal ha_ne_top ENNReal.ofReal_ne_top).mpr ha).trans_eq
        (ENNReal.toReal_ofReal hT.le)
    have hlim : Tendsto (fun r : ℝ ↦ T_c * timeScaleIntegral Φ r) atTop (𝓝 T_c) := by
      simpa only [mul_one] using tendsto_const_nhds.mul (tendsto_timeScaleIntegral_atTop hΦ)
    obtain ⟨r, hr_gt, hr0⟩ :=
      ((hlim.eventually (lt_mem_nhds ha_real)).and (eventually_ge_atTop (0 : ℝ))).exists
    have hr_abs : T_c * timeScaleIntegral Φ |r| = T_c * timeScaleIntegral Φ r := by
      rw [abs_of_nonneg hr0]
    have hpos : 0 < T_c * timeScaleIntegral Φ |r| := hr_abs ▸ ENNReal.toReal_nonneg.trans_lt hr_gt
    have hlt : a < ENNReal.ofReal (T_c * timeScaleIntegral Φ |r|) := by
      rw [← ENNReal.ofReal_toReal ha_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (hr_abs ▸ hr_gt)
    exact hlt.trans_le (le_sSup ⟨r, rfl⟩)

/-- Fixed-time stability of `PaperLib.ODE.timeScaleSol Φ T_c` with exact least UBST `T_c`. -/
theorem isFixedTimeStableWith_timeScaleSol {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c : ℝ} (hT : 0 < T_c) :
    IsFixedTimeStableWith (timeScaleSol Φ T_c) T_c := by
  refine ⟨hT, fun t₀ ε hε ↦ ⟨ε, hε, fun x₀ hx₀ t ht ↦ ?_⟩, fun x₀ t₀ t ht ↦ ?_⟩
  · exact (abs_timeScaleSol_le hΦ hT ht).trans_lt hx₀
  · have hle : t₀ + T_c * timeScaleIntegral Φ |x₀| ≤ t := by
      have hlt : timeScaleIntegral Φ |x₀| < 1 := timeScaleIntegral_lt_one hΦ (abs_nonneg x₀)
      nlinarith
    exact timeScaleSol_eq_zero_of_ge hle

/-- Global finite-time stability of `PaperLib.ODE.timeScaleSol Φ T_c`. -/
theorem isFiniteTimeStableAtZero_timeScaleSol {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c : ℝ} (hT : 0 < T_c) :
    IsFiniteTimeStableAtZero (timeScaleSol Φ T_c) :=
  (isFixedTimeStableWith_timeScaleSol hΦ hT).isFiniteTimeStableAtZero

/-- Global asymptotic stability of `PaperLib.ODE.timeScaleSol Φ T_c`. -/
theorem isAsymptoticallyStableAtZero_timeScaleSol {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c : ℝ} (hT : 0 < T_c) :
    IsAsymptoticallyStableAtZero (timeScaleSol Φ T_c) :=
  (isFixedTimeStableWith_timeScaleSol hΦ hT).isAsymptoticallyStableAtZero

end TimeScaleODE

/-! ### 4. Predefined-Time Lyapunov Comparison Theorem -/

section LyapunovComparison

private lemma antitone_endpoint_of_piecewise_hasDerivAt_nonpos {f : ℝ → ℝ} (B : Finset ℝ)
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ B → ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ 0) : f b ≤ f a := by
  classical
  induction B using Finset.induction_on generalizing a b with
  | empty =>
    have hanti : AntitoneOn f (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hf ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        obtain ⟨_, hdt, _⟩ := hd t ht (by simp); exact hdt.differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        obtain ⟨d, hdt, hd0⟩ := hd t ht (by simp); rwa [hdt.deriv]
    exact hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | @insert x B _ ih =>
    by_cases hx : x ∈ Ioo a b
    · have h1 := ih hx.1.le (hf.mono (Icc_subset_Icc_right hx.2.le))
        fun t ht htB ↦ hd t ⟨ht.1, ht.2.trans hx.2⟩ (by simp [ht.2.ne, htB])
      have h2 := ih hx.2.le (hf.mono (Icc_subset_Icc_left hx.1.le))
        fun t ht htB ↦ hd t ⟨hx.1.trans ht.1, ht.2⟩ (by simp [ht.1.ne', htB])
      exact h2.trans h1
    · exact ih hab hf fun t ht htB ↦ hd t ht (by simp [show t ≠ x from fun h ↦ hx (h ▸ ht), htB])

private lemma exists_last_le_of_continuousOn {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hga : g a ≤ c) (hgb : c < g b) :
    ∃ tstar ∈ Ico a b, g tstar = c ∧ ∀ s ∈ Ioc tstar b, c < g s := by
  let Z : Set ℝ := {s ∈ Icc a b | g s ≤ c}
  have hZ_closed : IsClosed Z := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup Z
  have hmem : tstar ∈ Z := hZ_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hga⟩ ⟨b, fun _ h ↦ h.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hgt : ∀ s ∈ Ioc tstar b, c < g s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
  have hge : c ≤ g tstar := by
    have hcont : ContinuousWithinAt g (Ioc tstar b) tstar :=
      (hg tstar hmem.1).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    have hne : (𝓝[Ioc tstar b] tstar).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).le)
  exact ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, hgt⟩

/-- **Master scalar piecewise-$C^1$ predefined-time decay theorem**:
if `v` is continuous and nonnegative on `[t₀, ∞)` and satisfies
`v'(t) ≤ -(1 / T_c) * timeScalePsi Φ (v t)` wherever `v t > 0` outside a locally finite set `S`,
then `v` is antitone on `[t₀, ∞)`, drops by `(b - a) / T_c` in `timeScaleIntegral Φ (v ·)` while
positive, and vanishes for `t ≥ t₀ + T_c * timeScaleIntegral Φ (v t₀)` and `t ≥ t₀ + T_c`. -/
theorem predefinedTime_scalar_decay_of_piecewise {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c t₀ : ℝ} (hT : 0 < T_c) {v : ℝ → ℝ} {S : Set ℝ}
    (hS : ∀ b, t₀ ≤ b → (S ∩ Icc t₀ b).Finite) (hv_cont : ContinuousOn v (Ici t₀))
    (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t) (hv_deriv : ∀ t ∈ Ioi t₀ \ S, 0 < v t →
      ∃ v', HasDerivAt v v' t ∧ v' ≤ -(1 / T_c) * timeScalePsi Φ (v t)) :
    AntitoneOn v (Ici t₀) ∧
      (∀ ⦃a b⦄, t₀ ≤ a → a ≤ b → (∀ t ∈ Icc a b, 0 < v t) →
        timeScaleIntegral Φ (v b) ≤ timeScaleIntegral Φ (v a) - (b - a) / T_c) ∧
      (∀ t ≥ t₀ + T_c * timeScaleIntegral Φ (v t₀), v t = 0) ∧
      (∀ t ≥ t₀ + T_c, v t = 0) := by
  have hanti : AntitoneOn v (Ici t₀) := fun a ha b hb hab ↦ by
    by_contra hnot
    obtain ⟨c, hc, hvc, hgt⟩ := exists_last_le_of_continuousOn hab
      (hv_cont.mono fun _ hr ↦ ha.trans hr.1) le_rfl (lt_of_not_ge hnot)
    have hB : (S ∩ Icc t₀ b).Finite := hS b hb
    have hle : v b ≤ v c := antitone_endpoint_of_piecewise_hasDerivAt_nonpos hB.toFinset hc.2.le
      (hv_cont.mono fun _ hr ↦ ha.trans (hc.1.trans hr.1)) fun t ht htB ↦ by
        have ht_pos : 0 < v t := (hv_nonneg a ha).trans_lt (hgt t ⟨ht.1, ht.2.le⟩)
        obtain ⟨v', hvd, hvle⟩ := hv_deriv t ⟨ha.trans_lt (hc.1.trans_lt ht.1), fun htS ↦
          htB (hB.mem_toFinset.mpr ⟨htS, ha.trans (hc.1.trans ht.1.le), ht.2.le⟩)⟩ ht_pos
        exact ⟨v', hvd, hvle.trans (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (one_div_nonneg.mpr hT.le)) (timeScalePsi_pos_of_pos hΦ ht_pos).le)⟩
    linarith
  have hdrop : ∀ ⦃a b⦄, t₀ ≤ a → a ≤ b → (∀ t ∈ Icc a b, 0 < v t) →
      timeScaleIntegral Φ (v b) ≤ timeScaleIntegral Φ (v a) - (b - a) / T_c :=
    fun a b ha hab hv_pos ↦ by
      let g : ℝ → ℝ := fun t ↦ timeScaleIntegral Φ (v t) + t / T_c
      have hg_cont : ContinuousOn g (Icc a b) :=
        ((continuousOn_timeScaleIntegral hΦ).comp
          (hv_cont.mono fun _ (hr : _ ∈ Icc a b) ↦ ha.trans hr.1)
          fun t (ht : t ∈ Icc a b) ↦ hv_nonneg t (ha.trans ht.1)).add
          (Continuous.continuousOn (by fun_prop))
      have hB : (S ∩ Icc t₀ b).Finite := hS b (ha.trans hab)
      have hgb_le : g b ≤ g a := antitone_endpoint_of_piecewise_hasDerivAt_nonpos hB.toFinset hab
        hg_cont fun t ht htB ↦ by
          have ht_pos : 0 < v t := hv_pos t (Ioo_subset_Icc_self ht)
          obtain ⟨v', hvd, hvle⟩ := hv_deriv t ⟨ha.trans_lt ht.1, fun htS ↦
            htB (hB.mem_toFinset.mpr ⟨htS, ha.trans ht.1.le, ht.2.le⟩)⟩ ht_pos
          have hΦ_pos : 0 < Φ (v t) := hΦ.pos ht_pos
          rw [timeScalePsi_of_pos ht_pos] at hvle
          have hmul := mul_le_mul_of_nonneg_left hvle hΦ_pos.le
          have hcancel : Φ (v t) * (-(1 / T_c) * (Φ (v t))⁻¹) = -(1 / T_c) := by
            field_simp [hΦ_pos.ne']
          exact ⟨Φ (v t) * v' + 1 / T_c,
            ((hasDerivAt_timeScaleIntegral hΦ ht_pos).comp t hvd).add
              ((hasDerivAt_id t).div_const T_c), by linarith⟩
      dsimp only [g] at hgb_le
      linarith [show b / T_c - a / T_c = (b - a) / T_c by ring]
  have hzero_star : ∀ t ≥ t₀ + T_c * timeScaleIntegral Φ (v t₀), v t = 0 := by
    let Tstar : ℝ := t₀ + T_c * timeScaleIntegral Φ (v t₀)
    have hTstar_ge : t₀ ≤ Tstar :=
      le_add_of_nonneg_right (mul_nonneg hT.le (timeScaleIntegral_nonneg hΦ (hv_nonneg t₀ le_rfl)))
    have hTstar_zero : v Tstar = 0 := by
      by_contra hne
      have hpos : 0 < v Tstar := lt_of_le_of_ne (hv_nonneg Tstar hTstar_ge) (Ne.symm hne)
      have hle := hdrop le_rfl hTstar_ge fun s hs ↦ hpos.trans_le (hanti hs.1 hTstar_ge hs.2)
      have hsub : (Tstar - t₀) / T_c = timeScaleIntegral Φ (v t₀) := by
        dsimp only [Tstar]; field_simp [hT.ne']; ring
      rw [hsub, sub_self] at hle
      exact (timeScaleIntegral_pos hΦ hpos).not_ge hle
    exact fun t ht ↦ le_antisymm (hTstar_zero ▸ hanti hTstar_ge (hTstar_ge.trans ht) ht)
      (hv_nonneg t (hTstar_ge.trans ht))
  have hzero_Tc : ∀ t ≥ t₀ + T_c, v t = 0 := fun t ht ↦ by
    have hlt : timeScaleIntegral Φ (v t₀) < 1 := timeScaleIntegral_lt_one hΦ (hv_nonneg t₀ le_rfl)
    exact hzero_star t (by nlinarith)
  exact ⟨hanti, hdrop, hzero_star, hzero_Tc⟩

/-- **Smooth scalar predefined-time decay theorem**: specialization with `S = ∅`. -/
theorem predefinedTime_scalar_decay {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c t₀ : ℝ} (hT : 0 < T_c) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Ici t₀)) (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t)
    (hv_deriv : ∀ t, t₀ < t → 0 < v t →
      ∃ v', HasDerivAt v v' t ∧ v' ≤ -(1 / T_c) * timeScalePsi Φ (v t)) :
    AntitoneOn v (Ici t₀) ∧
      (∀ ⦃a b⦄, t₀ ≤ a → a ≤ b → (∀ t ∈ Icc a b, 0 < v t) →
        timeScaleIntegral Φ (v b) ≤ timeScaleIntegral Φ (v a) - (b - a) / T_c) ∧
      (∀ t ≥ t₀ + T_c * timeScaleIntegral Φ (v t₀), v t = 0) ∧
      (∀ t ≥ t₀ + T_c, v t = 0) :=
  predefinedTime_scalar_decay_of_piecewise hΦ hT (S := ∅) (fun _ _ ↦ by simp)
    hv_cont hv_nonneg (fun t ht hv ↦ hv_deriv t ht.1 hv)

/-- **Single-trajectory predefined-time Lyapunov decay (piecewise-$C^1$)**:
for positive-definite continuous `V : E → ℝ` satisfying
`(V ∘ x)' t ≤ -(1 / T_c) * timeScalePsi Φ (V (x t))` away from `0` outside a locally finite `S`,
`x` settles by `t₀ + T_c * timeScaleIntegral Φ (V (x t₀))` and `< T_c`. -/
theorem settlingTime_le_of_lyapunov_of_piecewise {E : Type*} [TopologicalSpace E] [Zero E]
    {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c t₀ : ℝ} (hT : 0 < T_c)
    {V : E → ℝ} (hV_cont : Continuous V) (hV_zero : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    {x : ℝ → E} {S : Set ℝ} (hS : ∀ b, t₀ ≤ b → (S ∩ Icc t₀ b).Finite)
    (hx_cont : ContinuousOn x (Ici t₀)) (hx_deriv : ∀ t ∈ Ioi t₀ \ S, x t ≠ 0 →
      ∃ v', HasDerivAt (V ∘ x) v' t ∧ v' ≤ -(1 / T_c) * timeScalePsi Φ (V (x t))) :
    (∀ t ≥ t₀ + T_c * timeScaleIntegral Φ (V (x t₀)), x t = 0) ∧
      settlingTime x t₀ ≤ ENNReal.ofReal (T_c * timeScaleIntegral Φ (V (x t₀))) ∧
      settlingTime x t₀ < ENNReal.ofReal T_c := by
  have hV_nonneg : ∀ y : E, 0 ≤ V y := fun y ↦ by
    by_cases hy : y = 0; · simp [hy, hV_zero]
    · exact (hV_pos y hy).le
  have hdec := predefinedTime_scalar_decay_of_piecewise hΦ hT hS
    (hV_cont.comp_continuousOn hx_cont) (fun t _ ↦ hV_nonneg (x t))
    fun t ht hv ↦ hx_deriv t ht fun hx0 ↦ by simp [hx0, hV_zero] at hv
  have hx_zero : ∀ t ≥ t₀ + T_c * timeScaleIntegral Φ (V (x t₀)), x t = 0 := fun t ht ↦ by
    by_contra hxne; exact (hV_pos (x t) hxne).ne' (hdec.2.2.1 t ht)
  have hTstar_ge : t₀ ≤ t₀ + T_c * timeScaleIntegral Φ (V (x t₀)) :=
    le_add_of_nonneg_right (mul_nonneg hT.le (timeScaleIntegral_nonneg hΦ (hV_nonneg (x t₀))))
  have hset_le : settlingTime x t₀ ≤ ENNReal.ofReal (T_c * timeScaleIntegral Φ (V (x t₀))) := by
    simpa only [add_sub_cancel_left] using settlingTime_le_of_forall_ge_eq_zero hTstar_ge hx_zero
  have hlt_Tc : ENNReal.ofReal (T_c * timeScaleIntegral Φ (V (x t₀))) < ENNReal.ofReal T_c :=
    (ENNReal.ofReal_lt_ofReal_iff hT).mpr
      ((mul_lt_iff_lt_one_right hT).mpr (timeScaleIntegral_lt_one hΦ (hV_nonneg (x t₀))))
  exact ⟨hx_zero, hset_le, hset_le.trans_lt hlt_Tc⟩

/-- **Single-trajectory predefined-time Lyapunov decay (smooth)**: specialization with `S = ∅`. -/
theorem settlingTime_le_of_lyapunov {E : Type*} [TopologicalSpace E] [Zero E]
    {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ) {T_c t₀ : ℝ} (hT : 0 < T_c)
    {V : E → ℝ} (hV_cont : Continuous V) (hV_zero : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Ici t₀)) (hx_deriv : ∀ t, t₀ < t → x t ≠ 0 →
      ∃ v', HasDerivAt (V ∘ x) v' t ∧ v' ≤ -(1 / T_c) * timeScalePsi Φ (V (x t))) :
    (∀ t ≥ t₀ + T_c * timeScaleIntegral Φ (V (x t₀)), x t = 0) ∧
      settlingTime x t₀ ≤ ENNReal.ofReal (T_c * timeScaleIntegral Φ (V (x t₀))) ∧
      settlingTime x t₀ < ENNReal.ofReal T_c :=
  settlingTime_le_of_lyapunov_of_piecewise hΦ hT hV_cont hV_zero hV_pos (S := ∅)
    (fun _ _ ↦ by simp) hx_cont (fun t ht hne ↦ hx_deriv t ht.1 hne)

private lemma exists_pos_le_of_radiallyUnbounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} (hV_cont : Continuous V)
    (hV_pos : ∀ x ≠ 0, 0 < V x) (hV_rad : ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ V x)
    {ε : ℝ} (hε : 0 < ε) : ∃ c > 0, ∀ y : E, ε ≤ ‖y‖ → c ≤ V y := by
  obtain ⟨R, hR⟩ := hV_rad 1
  let A : Set E := Metric.closedBall 0 (max R ε) ∩ (Metric.ball 0 ε)ᶜ
  have hA_compact : IsCompact A :=
    (isCompact_closedBall (0 : E) (max R ε)).inter_right Metric.isOpen_ball.isClosed_compl
  by_cases hA : A.Nonempty
  · obtain ⟨xmin, hxmin_mem, hxmin_min⟩ := hA_compact.exists_isMinOn hA hV_cont.continuousOn
    have hxmin_ne : xmin ≠ 0 := fun h0 ↦ hxmin_mem.2 (by simp [h0, hε] : xmin ∈ Metric.ball 0 ε)
    refine ⟨min (V xmin) 1, lt_min (hV_pos xmin hxmin_ne) zero_lt_one, fun y hy ↦ ?_⟩
    rcases le_or_gt ‖y‖ (max R ε) with hyR | hyR
    · exact (min_le_left _ _).trans (hxmin_min ⟨by simpa [dist_zero_right] using hyR,
        by simpa [Metric.mem_ball, dist_zero_right] using hy⟩)
    · exact (min_le_right _ _).trans (hR y ((le_max_left R ε).trans hyR.le))
  · refine ⟨1, zero_lt_one, fun y hy ↦ hR y ((le_max_left R ε).trans (le_of_not_gt fun hlt ↦
      hA ⟨y, by simpa [dist_zero_right] using hlt.le,
        by simpa [Metric.mem_ball, dist_zero_right] using hy⟩))⟩

/-- **Lyapunov characterization for fixed-time stability with predefined UBST `T_c`
(piecewise-$C^1$)**: on a finite-dimensional real normed space `E`, continuous positive-definite
radially unbounded `V` satisfying the comparison inequality implies
`PaperLib.ODE.IsFixedTimeStableWith sols T_c`. -/
theorem isFixedTimeStableWith_of_lyapunov_of_piecewise {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c : ℝ} (hT : 0 < T_c) {V : E → ℝ} (hV_cont : Continuous V) (hV_zero : V 0 = 0)
    (hV_pos : ∀ x ≠ 0, 0 < V x) (hV_rad : ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ V x)
    {sols : E → ℝ → ℝ → E} {S : E → ℝ → Set ℝ}
    (hS : ∀ x₀ t₀ b, t₀ ≤ b → (S x₀ t₀ ∩ Icc t₀ b).Finite)
    (hsols_init : ∀ x₀ t₀, sols x₀ t₀ t₀ = x₀)
    (hsols_cont : ∀ x₀ t₀, ContinuousOn (sols x₀ t₀) (Ici t₀))
    (hsols_deriv : ∀ x₀ t₀, ∀ t ∈ Ioi t₀ \ S x₀ t₀, sols x₀ t₀ t ≠ 0 →
      ∃ v', HasDerivAt (V ∘ sols x₀ t₀) v' t ∧
        v' ≤ -(1 / T_c) * timeScalePsi Φ (V (sols x₀ t₀ t))) :
    IsFixedTimeStableWith sols T_c := by
  have hV_nonneg : ∀ y : E, 0 ≤ V y := fun y ↦ by
    by_cases hy : y = 0 <;> [simp [hy, hV_zero]; exact (hV_pos y hy).le]
  have hlyap : IsLyapunovStableAtZero sols := fun t₀ ε hε ↦ by
    obtain ⟨c, hc, hV_lb⟩ := exists_pos_le_of_radiallyUnbounded hV_cont hV_pos hV_rad hε
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp
      (show Tendsto V (𝓝 (0 : E)) (𝓝 0) from hV_zero ▸ hV_cont.continuousAt.tendsto) c hc
    refine ⟨δ, hδ, fun x₀ hx₀ t ht ↦ ?_⟩
    have hdec := predefinedTime_scalar_decay_of_piecewise hΦ hT (hS x₀ t₀)
      (hV_cont.comp_continuousOn (hsols_cont x₀ t₀)) (fun s _ ↦ hV_nonneg _)
      fun s hs hv ↦ hsols_deriv x₀ t₀ s hs fun h0 ↦ by simp [h0, hV_zero] at hv
    have hV_lt : V (sols x₀ t₀ t) < c :=
      (hdec.1 le_rfl ht ht).trans_lt (by
        have hd : dist (V x₀) 0 < c := hδ_lt (by simpa [dist_zero_right] using hx₀)
        rw [Real.dist_eq, sub_zero] at hd
        simpa [hsols_init] using (le_abs_self _).trans_lt hd)
    by_contra hnot; exact (hV_lb _ (not_lt.mp hnot)).not_gt hV_lt
  have htraj := fun x₀ t₀ ↦ settlingTime_le_of_lyapunov_of_piecewise hΦ hT hV_cont hV_zero hV_pos
    (hS x₀ t₀) (hsols_cont x₀ t₀) (hsols_deriv x₀ t₀)
  refine ⟨hT, hlyap, fun x₀ t₀ t ht ↦ (htraj x₀ t₀).1 t ?_⟩
  nlinarith [timeScaleIntegral_lt_one hΦ (hV_nonneg (sols x₀ t₀ t₀))]

/-- **Lyapunov characterization for fixed-time stability with predefined UBST `T_c` (smooth)**:
specialization with `S = ∅`. -/
theorem isFixedTimeStableWith_of_lyapunov {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Φ : ℝ → ℝ} (hΦ : IsTimeScaleFunc Φ)
    {T_c : ℝ} (hT : 0 < T_c) {V : E → ℝ} (hV_cont : Continuous V) (hV_zero : V 0 = 0)
    (hV_pos : ∀ x ≠ 0, 0 < V x) (hV_rad : ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ V x)
    {sols : E → ℝ → ℝ → E} (hsols_init : ∀ x₀ t₀, sols x₀ t₀ t₀ = x₀)
    (hsols_cont : ∀ x₀ t₀, ContinuousOn (sols x₀ t₀) (Ici t₀))
    (hsols_deriv : ∀ x₀ t₀, ∀ t, t₀ < t → sols x₀ t₀ t ≠ 0 →
      ∃ v', HasDerivAt (V ∘ sols x₀ t₀) v' t ∧
        v' ≤ -(1 / T_c) * timeScalePsi Φ (V (sols x₀ t₀ t))) :
    IsFixedTimeStableWith sols T_c :=
  isFixedTimeStableWith_of_lyapunov_of_piecewise hΦ hT hV_cont hV_zero hV_pos hV_rad
    (S := fun _ _ ↦ ∅) (fun _ _ _ _ ↦ by simp) hsols_init hsols_cont
    (fun x₀ t₀ t ht hne ↦ hsols_deriv x₀ t₀ t ht.1 hne)

end LyapunovComparison

/-! ### 5. Active and Sharpness Witnesses -/

section Witnesses

/-- The exponential density `Φ(z) = Real.exp (-z)` is a time-scale normalizing function. -/
theorem isTimeScaleFunc_exp_neg : IsTimeScaleFunc (fun z ↦ Real.exp (-z)) :=
  ⟨(Real.continuous_exp.comp continuous_neg).continuousOn,
    fun _ _ ↦ Real.exp_pos _, integrableOn_exp_neg_Ioi 0, integral_exp_neg_Ioi_zero⟩

/-- Exact time-scale integral for `Φ(z) = Real.exp (-z)`:
`timeScaleIntegral (fun z ↦ Real.exp (-z)) r = 1 - Real.exp (-r)`. -/
theorem timeScaleIntegral_exp_neg (r : ℝ) :
    timeScaleIntegral (fun z ↦ Real.exp (-z)) r = 1 - Real.exp (-r) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) r, HasDerivAt (fun z ↦ -Real.exp (-z)) (Real.exp (-x)) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).neg.exp).fun_neg
  have hint : IntervalIntegrable (fun z ↦ Real.exp (-z)) volume 0 r :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 r
  rw [timeScaleIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [neg_zero, Real.exp_zero]; ring

/-- Exact inverse time-scale integral for `Φ(z) = Real.exp (-z)` on `[0, 1)`:
`timeScaleInv (fun z ↦ Real.exp (-z)) u = -Real.log (1 - u)`. -/
theorem timeScaleInv_exp_neg {u : ℝ} (hu : u ∈ Ico 0 1) :
    timeScaleInv (fun z ↦ Real.exp (-z)) u = -Real.log (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hr : 0 ≤ -Real.log (1 - u) := neg_nonneg.mpr (Real.log_nonpos h1u.le (sub_le_self 1 hu.1))
  have heq : timeScaleIntegral (fun z ↦ Real.exp (-z)) (-Real.log (1 - u)) = u := by
    rw [timeScaleIntegral_exp_neg, neg_neg, Real.exp_log h1u]; ring
  nth_rw 1 [← heq]; rw [timeScaleInv_timeScaleIntegral isTimeScaleFunc_exp_neg hr]

/-- Exact settling time of `timeScaleSol (fun z ↦ Real.exp (-z)) T_c x₀ t₀`:
`settlingTime = ENNReal.ofReal (T_c * (1 - Real.exp (-|x₀|)))`. -/
theorem settlingTime_timeScaleSol_exp_neg {T_c : ℝ} (hT : 0 < T_c) (x₀ t₀ : ℝ) :
    settlingTime (timeScaleSol (fun z ↦ Real.exp (-z)) T_c x₀ t₀) t₀ =
      ENNReal.ofReal (T_c * (1 - Real.exp (-|x₀|))) := by
  rw [settlingTime_timeScaleSol isTimeScaleFunc_exp_neg hT x₀ t₀, timeScaleIntegral_exp_neg]

/-- Exact supremum of settling times for `Φ(z) = Real.exp (-z)` equals `ENNReal.ofReal T_c`. -/
theorem sSup_settlingTime_exp_neg {T_c : ℝ} (hT : 0 < T_c) (t₀ : ℝ) :
    sSup (Set.range fun x₀ : ℝ ↦
      settlingTime (timeScaleSol (fun z ↦ Real.exp (-z)) T_c x₀ t₀) t₀) = ENNReal.ofReal T_c :=
  sSup_settlingTime_timeScaleSol isTimeScaleFunc_exp_neg hT t₀

/-- Active witness: `timeScaleSol (fun z ↦ Real.exp (-z)) T_c` is fixed-time stable with UBST
`T_c` for every `0 < T_c`. -/
theorem isFixedTimeStableWith_timeScaleSol_exp_neg {T_c : ℝ} (hT : 0 < T_c) :
    IsFixedTimeStableWith (timeScaleSol (fun z ↦ Real.exp (-z)) T_c) T_c :=
  isFixedTimeStableWith_timeScaleSol isTimeScaleFunc_exp_neg hT

/-- Sharpness witness: no `T' < T_c` is a valid UBST for
`timeScaleSol (fun z ↦ Real.exp (-z)) T_c`. -/
theorem not_isFixedTimeStableWith_exp_neg_of_lt {T_c T' : ℝ} (hT : 0 < T_c) (hT' : T' < T_c) :
    ¬ IsFixedTimeStableWith (timeScaleSol (fun z ↦ Real.exp (-z)) T_c) T' := by
  intro h
  have hle : sSup (Set.range fun x₀ : ℝ ↦
      settlingTime (timeScaleSol (fun z ↦ Real.exp (-z)) T_c x₀ 0) 0) ≤ ENNReal.ofReal T' :=
    sSup_le (Set.forall_mem_range.mpr fun x₀ ↦ h.settlingTime_le x₀ 0)
  rw [sSup_settlingTime_exp_neg hT 0] at hle
  exact hT'.not_ge ((ENNReal.ofReal_le_ofReal_iff h.pos.le).mp hle)

/-- Doubling the exponential density to `2 * Real.exp (-z)` violates unit normalization. -/
theorem not_isTimeScaleFunc_double_exp_neg : ¬ IsTimeScaleFunc (fun z ↦ 2 * Real.exp (-z)) := by
  intro h
  have hi : (∫ z in Ioi (0 : ℝ), (2 : ℝ) * Real.exp (-z)) = 2 := by
    rw [integral_const_mul, isTimeScaleFunc_exp_neg.integral_eq_one, mul_one]
  linarith [h.integral_eq_one]

/-- Exact horizon-doubling identity: running `timeScaleSol` with the doubled kernel
`fun z ↦ 2 * Real.exp (-z)` and `T_c` equals running `fun z ↦ Real.exp (-z)` with `2 * T_c`. -/
theorem timeScaleSol_double_exp_neg (T_c x₀ t₀ t : ℝ) :
    timeScaleSol (fun z ↦ 2 * Real.exp (-z)) T_c x₀ t₀ t =
      timeScaleSol (fun z ↦ Real.exp (-z)) (2 * T_c) x₀ t₀ t := by
  have hint : ∀ r : ℝ, timeScaleIntegral (fun z ↦ 2 * Real.exp (-z)) r =
      2 * timeScaleIntegral (fun z ↦ Real.exp (-z)) r := fun r ↦ by
    simp [timeScaleIntegral_def, intervalIntegral.integral_const_mul]
  have hinv : ∀ w : ℝ, timeScaleInv (fun z ↦ 2 * Real.exp (-z)) (2 * w) =
      timeScaleInv (fun z ↦ Real.exp (-z)) w := fun w ↦ by
    by_cases hw : w ≤ 0
    · rw [timeScaleInv_of_nonpos _ (by linarith), timeScaleInv_of_nonpos _ hw]
    · simp only [timeScaleInv_def, show ¬ (2 * w ≤ 0) by linarith, hw, ↓reduceIte, hint]
      congr 2; ext r; exact and_congr_right fun _ ↦ mul_le_mul_iff_right₀ two_pos
  have hmul : T_c * (2 * timeScaleIntegral (fun z ↦ Real.exp (-z)) |x₀|) =
      2 * T_c * timeScaleIntegral (fun z ↦ Real.exp (-z)) |x₀| := by ring
  have harg : 2 * timeScaleIntegral (fun z ↦ Real.exp (-z)) |x₀| - (t - t₀) / T_c =
      2 * (timeScaleIntegral (fun z ↦ Real.exp (-z)) |x₀| - (t - t₀) / (2 * T_c)) := by ring
  simp only [timeScaleSol_def, hint, hmul, harg, hinv]

/-- Sharpness of unit normalization: the doubled non-normalized kernel `fun z ↦ 2 * Real.exp (-z)`
fails fixed-time stability with prescribed UBST `T_c` for every `0 < T_c`. -/
theorem not_isFixedTimeStableWith_double_exp_neg {T_c : ℝ} (hT : 0 < T_c) :
    ¬ IsFixedTimeStableWith (timeScaleSol (fun z ↦ 2 * Real.exp (-z)) T_c) T_c := by
  have heq : timeScaleSol (fun z ↦ 2 * Real.exp (-z)) T_c =
      timeScaleSol (fun z ↦ Real.exp (-z)) (2 * T_c) := by
    ext x₀ t₀ t; exact timeScaleSol_double_exp_neg T_c x₀ t₀ t
  rw [heq]; exact not_isFixedTimeStableWith_exp_neg_of_lt (by positivity) (by linarith)

/-- Oscillatory asymptotic-stability separation witness: the damped cosine family
`x₀ * Real.exp (-(t - t₀)) * Real.cos (Real.pi / 2 * (t - t₀))` is globally asymptotically stable
at `0`, yet for every `x₀ ≠ 0` has `settlingTime = ⊤` and fails finite- and fixed-time stability. -/
theorem isAsymptoticallyStableAtZero_dampedCos_and_not_finiteTime :
    let sols : ℝ → ℝ → ℝ → ℝ :=
      fun x₀ t₀ t ↦ x₀ * Real.exp (-(t - t₀)) * Real.cos (Real.pi / 2 * (t - t₀))
    IsAsymptoticallyStableAtZero sols ∧ (∀ x₀ ≠ 0, ∀ t₀, settlingTime (sols x₀ t₀) t₀ = ⊤) ∧
      ¬ IsFiniteTimeStableAtZero sols ∧ ∀ Tmax, ¬ IsFixedTimeStableWith sols Tmax := by
  intro sols
  have hbound : ∀ x₀ t₀ t, |sols x₀ t₀ t| ≤ |x₀| * Real.exp (-(t - t₀)) := fun x₀ t₀ t ↦ by
    simpa [sols, abs_mul, abs_of_pos (Real.exp_pos _), mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Real.pi / 2 * (t - t₀)))
        (mul_nonneg (abs_nonneg x₀) (Real.exp_pos _).le)
  have hasymp : IsAsymptoticallyStableAtZero sols := by
    refine ⟨fun t₀ ε hε ↦ ⟨ε, hε, fun x₀ hx₀ t ht ↦ ?_⟩, fun x₀ t₀ ↦ ?_⟩
    · have hexp : Real.exp (-(t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hle : |sols x₀ t₀ t| ≤ |x₀| * 1 := (hbound x₀ t₀ t).trans (by gcongr)
      simpa [Real.norm_eq_abs] using hle.trans_lt (by simpa [Real.norm_eq_abs] using hx₀)
    · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun t ↦ |x₀| *
        Real.exp (-(t - t₀))) (fun _ ↦ norm_nonneg _) (fun t ↦ hbound x₀ t₀ t) ?_)
      have hlim : Tendsto (fun t : ℝ ↦ -(t - t₀)) atTop atBot :=
        tendsto_atBot.2 fun b ↦ eventually_atTop.2 ⟨t₀ - b, fun t ht ↦ by linarith⟩
      simpa only [Function.comp_def, mul_zero] using
        tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlim)
  have htop : ∀ x₀ ≠ 0, ∀ t₀, settlingTime (sols x₀ t₀) t₀ = ⊤ := fun x₀ hx₀ t₀ ↦ by
    rw [settlingTime_eq_top_iff]; intro τ; obtain ⟨k, hk⟩ := exists_nat_ge ((τ : ℝ) / 2)
    refine ⟨t₀ + 2 * (k : ℝ), by linarith, ?_⟩
    have hcos : Real.cos (Real.pi / 2 * (t₀ + 2 * (k : ℝ) - t₀)) = (-1) ^ k := by
      rw [show Real.pi / 2 * (t₀ + 2 * (k : ℝ) - t₀) = (k : ℝ) * Real.pi by ring,
        Real.cos_nat_mul_pi]
    simp only [sols, hcos]
    exact mul_ne_zero (mul_ne_zero hx₀ (Real.exp_pos _).ne') (pow_ne_zero k (by norm_num))
  exact ⟨hasymp, htop, fun hfin ↦ by simpa [htop 1 one_ne_zero 0] using hfin.2 1 0,
    fun _ hfix ↦ ENNReal.ofReal_ne_top (top_le_iff.mp
      ((htop 1 one_ne_zero 0) ▸ hfix.settlingTime_le 1 0))⟩

/-- Finite-time without fixed-time separation witness: for `T_c > 0`, the radial square-root
trajectory `Real.sign x₀ * (max (Real.sqrt |x₀| - (t - t₀) / T_c) 0) ^ 2` is finite-time stable
with `settlingTime = ENNReal.ofReal (T_c * Real.sqrt |x₀|)`, yet fails fixed-time stability
for every `Tmax`. -/
theorem isFiniteTimeStableAtZero_sqrt_and_not_fixedTime {T_c : ℝ} (hT : 0 < T_c) :
    let sols : ℝ → ℝ → ℝ → ℝ := fun x₀ t₀ t ↦
      Real.sign x₀ * (max (Real.sqrt |x₀| - (t - t₀) / T_c) 0) ^ 2
    IsFiniteTimeStableAtZero sols ∧
      (∀ x₀ t₀, settlingTime (sols x₀ t₀) t₀ = ENNReal.ofReal (T_c * Real.sqrt |x₀|)) ∧
      ∀ Tmax, ¬ IsFixedTimeStableWith sols Tmax := by
  intro sols
  have hset : ∀ x₀ t₀, settlingTime (sols x₀ t₀) t₀ = ENNReal.ofReal (T_c * Real.sqrt |x₀|) :=
    fun x₀ t₀ ↦ by
      have hnn : t₀ ≤ t₀ + T_c * Real.sqrt |x₀| :=
        le_add_of_nonneg_right (mul_nonneg hT.le (Real.sqrt_nonneg _))
      have h := settlingTime_eq_of_first_zero hnn (x := sols x₀ t₀) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · simpa only [add_sub_cancel_left] using h
      · have hx₀ : x₀ ≠ 0 := by
          rintro rfl; simp only [abs_zero, Real.sqrt_zero, mul_zero, add_zero] at ht
          exact (ht.1.trans_lt ht.2).false
        have hpos : 0 < Real.sqrt |x₀| - (t - t₀) / T_c :=
          sub_pos.mpr ((div_lt_iff₀ hT).mpr (by linarith [ht.2]))
        simp only [sols, max_eq_left hpos.le]
        exact mul_ne_zero (Real.sign_eq_zero_iff.not.mpr hx₀) (pow_ne_zero 2 hpos.ne')
      · have hle : Real.sqrt |x₀| - (t - t₀) / T_c ≤ 0 :=
          sub_nonpos.mpr ((le_div_iff₀ hT).mpr (by linarith))
        simp [sols, max_eq_right hle]
  have hfin : IsFiniteTimeStableAtZero sols := by
    refine ⟨fun t₀ ε hε ↦ ⟨ε, hε, fun x₀ hx₀ t ht ↦ ?_⟩,
      fun x₀ t₀ ↦ by rw [hset]; exact ENNReal.ofReal_lt_top⟩
    have h1 : max (Real.sqrt |x₀| - (t - t₀) / T_c) 0 ≤ Real.sqrt |x₀| :=
      max_le (sub_le_self _ (div_nonneg (sub_nonneg.mpr ht) hT.le)) (Real.sqrt_nonneg _)
    have hsign : |Real.sign x₀| ≤ 1 := by rcases Real.sign_apply_eq x₀ with h | h | h <;> simp [h]
    have hsq : (max (Real.sqrt |x₀| - (t - t₀) / T_c) 0) ^ 2 ≤ (Real.sqrt |x₀|) ^ 2 := by gcongr
    have hmul : |Real.sign x₀| * (max (Real.sqrt |x₀| - (t - t₀) / T_c) 0) ^ 2 ≤ |x₀| :=
      (mul_le_mul hsign hsq (sq_nonneg _) zero_le_one).trans_eq
        (by rw [one_mul, Real.sq_sqrt (abs_nonneg _)])
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    exact hmul.trans_lt (by simpa [Real.norm_eq_abs] using hx₀)
  refine ⟨hfin, hset, fun Tmax hfix ↦ ?_⟩
  let x₀ : ℝ := (max Tmax 0 / T_c + 1) ^ 2
  have hle := hfix.settlingTime_le x₀ 0
  rw [hset, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)] at hle
  have hgt : Tmax < T_c * (max Tmax 0 / T_c + 1) := by
    rw [show T_c * (max Tmax 0 / T_c + 1) = max Tmax 0 + T_c by field_simp [hT.ne']]
    linarith [le_max_left Tmax 0]
  exact hgt.not_ge ((ENNReal.ofReal_le_ofReal_iff hfix.pos.le).mp hle)

end Witnesses
end PaperLib.ODE
