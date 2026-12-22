/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.LaplaceTransform.Truncated
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Ultra-Local Models, Intelligent Proportional Controllers, and Operational Laplace Identities

This module develops the continuous-time foundations of SISO first-order model-free control
(MFC) on canonical `Mathlib` and `TauCeti` types:

1. **Ultra-local models and intelligent proportional (iP) control**:
   `Dynamics.IsUltraLocalSolOn`, `Dynamics.IsUltraLocalSol`, and `Dynamics.ipControl`, with
   complete definitional and `@[simp]` evaluation APIs.
2. **Exact cancellation, exponential stability, ISS, and CICS**:
   - Exact closed-loop error ODE `e' = -K_P e + (F - Fhat)` and F-cancellation
     `e' + K_P e = 0` (`Dynamics.hasDerivAt_sub_of_ipControl`,
     `Dynamics.hasDerivAt_sub_of_ipControl_exact`).
   - Exact exponential solution `e t = e t₀ * exp (-K_P * (t - t₀))` and bidirectional stability
     characterization `Tendsto e atTop (𝓝 0) ↔ 0 < K_P` (`Dynamics.eq_mul_exp_of_hasDerivAt`,
     `Dynamics.tendsto_zero_iff_pos_of_hasDerivAt`).
   - Perturbed variation-of-constants identity, exponential Input-to-State Stability (ISS),
     positively invariant tracking-error corridor, and Converging-Input Converging-State (CICS)
     theorem (`Dynamics.eq_variationOfConstants_scalar`, `Dynamics.abs_le_iss_scalar`,
     `Dynamics.abs_le_of_iss_corridor`, `Dynamics.tendsto_zero_of_ipControl_cics`).
3. **Laplace-domain operational identities**:
   using `TauCeti.integrableOn_mul_cexp_neg_mul` and
   `TauCeti.differentiableOn_integral_mul_cexp_neg_mul`, establishes linear growth, half-plane
   integrability, the first operational equation `z * Y(z) = Φ / z + α * U(z) + y(0)`
   (`Dynamics.laplaceTransform_ultraLocal_eq`), and holomorphic differentiation
   `Y(z) + z * deriv Y z = -Φ / z ^ 2 + α * deriv U z`
   (`Dynamics.laplaceTransform_ultraLocal_deriv_eq`).
4. **Non-vacuity and sharpness witnesses**:
   closed-form active iP tracking trajectory for `F(t) = sin t` and sharpness counterexample for
   `K_P = 0`.

## Main declarations

* `Dynamics.IsUltraLocalSolOn`, `Dynamics.isUltraLocalSolOn_def`, `Dynamics.isUltraLocalSolOn_iff`,
  `Dynamics.IsUltraLocalSol`, `Dynamics.isUltraLocalSol_def`, `Dynamics.isUltraLocalSol_iff`.
* `Dynamics.ipControl`, `Dynamics.ipControl_def`, `Dynamics.ipControl_apply`,
  `Dynamics.ipControl_eq_of_hasDerivAt`, `Dynamics.hasDerivAt_sub_of_ipControl`,
  `Dynamics.hasDerivAt_sub_of_ipControl_exact`, `Dynamics.eq_mul_exp_of_hasDerivAt`,
  `Dynamics.tendsto_zero_iff_pos_of_hasDerivAt`.
* `Dynamics.eq_variationOfConstants_scalar`, `Dynamics.abs_le_iss_scalar`,
  `Dynamics.abs_le_of_iss_corridor`, `Dynamics.tendsto_zero_of_ipControl_cics`.
* `Dynamics.laplaceTransform`, `Dynamics.laplaceTransform_def`, `Dynamics.laplaceTransform_apply`,
  `Dynamics.laplaceTransform_ultraLocal_eq`, `Dynamics.laplaceTransform_ultraLocal_deriv_eq`.
* `Dynamics.exists_ipControl_sin_witness_and_sharpness`.

## References

* Ouassim Bara, Mohammad Olama, Seddik Djouadi, Teja Kuruganti, Michel Fliess, et al.,
  *Model-free Load Control for High Penetration of Solar Photovoltaic Generation*,
  arXiv:1707.02518 (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology
open scoped Interval

namespace Dynamics

/-! ### 1. Ultra-Local Models and Intelligent Proportional Controllers -/

section UltraLocalAndIP

/-- Output signal `y : ℝ → ℝ` is a classical **ultra-local solution** of `y' = F + α * u` on `s`
when `HasDerivAt y (F t + α * u t) t` holds for every `t ∈ s`. -/
def IsUltraLocalSolOn (F : ℝ → ℝ) (α : ℝ) (u y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt y (F t + α * u t) t

/-- Definitional unfolding of `Dynamics.IsUltraLocalSolOn`. -/
theorem isUltraLocalSolOn_def (F : ℝ → ℝ) (α : ℝ) (u y : ℝ → ℝ) (s : Set ℝ) :
    IsUltraLocalSolOn F α u y s = (∀ t ∈ s, HasDerivAt y (F t + α * u t) t) := by rfl

/-- Equational characterization of `Dynamics.IsUltraLocalSolOn`. -/
@[simp, grind =]
theorem isUltraLocalSolOn_iff {F : ℝ → ℝ} {α : ℝ} {u y : ℝ → ℝ} {s : Set ℝ} :
    IsUltraLocalSolOn F α u y s ↔ ∀ t ∈ s, HasDerivAt y (F t + α * u t) t := by rfl

/-- Output signal `y : ℝ → ℝ` is a global classical **ultra-local solution** of `y' = F + α * u`. -/
def IsUltraLocalSol (F : ℝ → ℝ) (α : ℝ) (u y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt y (F t + α * u t) t

/-- Definitional unfolding of `Dynamics.IsUltraLocalSol`. -/
theorem isUltraLocalSol_def (F : ℝ → ℝ) (α : ℝ) (u y : ℝ → ℝ) :
    IsUltraLocalSol F α u y = (∀ t : ℝ, HasDerivAt y (F t + α * u t) t) := by rfl

/-- Equational characterization of `Dynamics.IsUltraLocalSol`. -/
@[simp, grind =]
theorem isUltraLocalSol_iff {F : ℝ → ℝ} {α : ℝ} {u y : ℝ → ℝ} :
    IsUltraLocalSol F α u y ↔ ∀ t : ℝ, HasDerivAt y (F t + α * u t) t := by rfl

/-- Global `IsUltraLocalSol` is equivalent to `IsUltraLocalSolOn ... Set.univ`. -/
theorem isUltraLocalSolOn_univ {F : ℝ → ℝ} {α : ℝ} {u y : ℝ → ℝ} :
    IsUltraLocalSolOn F α u y univ ↔ IsUltraLocalSol F α u y := by
  simp only [isUltraLocalSolOn_iff, isUltraLocalSol_iff, mem_univ, forall_const]

/-- **Intelligent proportional (iP) controller** for a first-order ultra-local model:
`u_iP(t) = -(Fhat(t) - deriv y_ref t + K_P * (y t - y_ref t)) / α`. -/
noncomputable def ipControl (α K_P : ℝ) (y_ref Fhat y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(Fhat t - deriv y_ref t + K_P * (y t - y_ref t)) / α

/-- Definitional expression for `Dynamics.ipControl`. -/
theorem ipControl_def (α K_P : ℝ) (y_ref Fhat y : ℝ → ℝ) (t : ℝ) :
    ipControl α K_P y_ref Fhat y t =
      -(Fhat t - deriv y_ref t + K_P * (y t - y_ref t)) / α := by rfl

/-- Pointwise evaluation of `Dynamics.ipControl`. -/
@[simp, grind =]
lemma ipControl_apply (α K_P : ℝ) (y_ref Fhat y : ℝ → ℝ) (t : ℝ) :
    ipControl α K_P y_ref Fhat y t =
      -(Fhat t - deriv y_ref t + K_P * (y t - y_ref t)) / α := by rfl

/-- Explicit derivative substitution for `Dynamics.ipControl` when `HasDerivAt y_ref dy_ref t`. -/
theorem ipControl_eq_of_hasDerivAt {α K_P : ℝ} {y_ref Fhat y : ℝ → ℝ} {t dy_ref : ℝ}
    (hy_ref : HasDerivAt y_ref dy_ref t) :
    ipControl α K_P y_ref Fhat y t = -(Fhat t - dy_ref + K_P * (y t - y_ref t)) / α := by
  rw [ipControl_apply, hy_ref.deriv]

/-- **Perturbed closed-loop error ODE**: if `α ≠ 0`, `y_ref` is differentiable at `t`, and
`HasDerivAt y (F t + α * ipControl α K_P y_ref Fhat y t) t`, then the tracking error `e = y - y_ref`
satisfies `HasDerivAt (y - y_ref) (-K_P * (y t - y_ref t) + (F t - Fhat t)) t`. -/
theorem hasDerivAt_sub_of_ipControl {F Fhat y y_ref : ℝ → ℝ} {α K_P t : ℝ} (hα : α ≠ 0)
    (hy_ref : DifferentiableAt ℝ y_ref t)
    (hy : HasDerivAt y (F t + α * ipControl α K_P y_ref Fhat y t) t) :
    HasDerivAt (y - y_ref) (-K_P * (y t - y_ref t) + (F t - Fhat t)) t := by
  refine (hy.sub hy_ref.hasDerivAt).congr_deriv ?_
  rw [ipControl_apply, mul_div_cancel₀ _ hα]
  ring

/-- **Exact remainder cancellation**: when `Fhat t = F t` and `α ≠ 0`, the iP controller reduces the
error equation to `HasDerivAt (y - y_ref) (-K_P * (y t - y_ref t)) t` (equivalently
`deriv (y - y_ref) t + K_P * (y t - y_ref t) = 0`). -/
theorem hasDerivAt_sub_of_ipControl_exact {F Fhat y y_ref : ℝ → ℝ} {α K_P t : ℝ} (hα : α ≠ 0)
    (hF : Fhat t = F t) (hy_ref : DifferentiableAt ℝ y_ref t)
    (hy : HasDerivAt y (F t + α * ipControl α K_P y_ref Fhat y t) t) :
    HasDerivAt (y - y_ref) (-K_P * (y t - y_ref t)) t := by
  simpa only [hF, sub_self, add_zero] using hasDerivAt_sub_of_ipControl hα hy_ref hy

/-- **Integrating factor closed form**: any global solution of `e'(t) = -K_P * e(t)` satisfies
`e t = e t₀ * Real.exp (-K_P * (t - t₀))` for all `t₀, t : ℝ`. -/
theorem eq_mul_exp_of_hasDerivAt {K_P : ℝ} {e : ℝ → ℝ}
    (he : ∀ s : ℝ, HasDerivAt e (-K_P * e s) s) (t₀ t : ℝ) :
    e t = e t₀ * Real.exp (-K_P * (t - t₀)) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (K_P * s) * e s
  have hψ : ∀ s : ℝ, HasDerivAt ψ 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (K_P * r)) (K_P * Real.exp (K_P * s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ K_P * r) K_P s := by
        simpa using (hasDerivAt_id s).const_mul K_P
      simpa [mul_comm] using hlin.exp
    refine (hexp.mul (he s)).congr_deriv ?_
    ring
  have hconst : ψ t = ψ t₀ := is_const_of_deriv_eq_zero
    (fun s ↦ (hψ s).differentiableAt) (fun s ↦ (hψ s).deriv) t t₀
  have hmul := congrArg (fun v : ℝ ↦ Real.exp (-K_P * t) * v) hconst
  dsimp only [ψ] at hmul
  have hL : Real.exp (-K_P * t) * (Real.exp (K_P * t) * e t) = e t := by
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  have hR : Real.exp (-K_P * t) * (Real.exp (K_P * t₀) * e t₀) =
      e t₀ * Real.exp (-K_P * (t - t₀)) := by
    rw [← mul_assoc, ← Real.exp_add, mul_comm (Real.exp _)]
    congr 2
    ring
  rw [hL, hR] at hmul
  exact hmul

/-- **Exact gain criterion for asymptotic tracking**: if `∀ s, HasDerivAt e (-K_P * e s) s` and
`e t₀ ≠ 0`, then `e t → 0` as `t → ∞` if and only if `0 < K_P`. -/
theorem tendsto_zero_iff_pos_of_hasDerivAt {K_P t₀ : ℝ} {e : ℝ → ℝ}
    (he : ∀ s : ℝ, HasDerivAt e (-K_P * e s) s) (ht₀ : e t₀ ≠ 0) :
    Tendsto e atTop (𝓝 0) ↔ 0 < K_P := by
  have hform : e = fun t ↦ e t₀ * Real.exp (-K_P * (t - t₀)) :=
    funext (eq_mul_exp_of_hasDerivAt he t₀)
  constructor
  · intro hlim
    by_contra hle
    push Not at hle
    rw [hform, Metric.tendsto_atTop] at hlim
    obtain ⟨T, hT⟩ := hlim |e t₀| (abs_pos.mpr ht₀)
    have ht : t₀ ≤ max t₀ T := le_max_left t₀ T
    have hge_one : 1 ≤ Real.exp (-K_P * (max t₀ T - t₀)) :=
      Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hle) (sub_nonneg.mpr ht))
    have hlt := hT (max t₀ T) (le_max_right t₀ T)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)] at hlt
    have hle_prod : |e t₀| ≤ |e t₀| * Real.exp (-K_P * (max t₀ T - t₀)) :=
      le_mul_of_one_le_right (abs_nonneg _) hge_one
    linarith
  · intro hKp
    rw [hform]
    have hsub : Tendsto (fun t : ℝ ↦ K_P * (t - t₀)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop hKp
    have harg : Tendsto (fun t : ℝ ↦ -(K_P * (t - t₀))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hsub
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-K_P * (t - t₀))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
    simpa only [mul_zero] using hexp.const_mul (e t₀)

end UltraLocalAndIP

/-! ### 2. Variation of Constants, Exponential ISS, and CICS Robustness -/

section ScalarISSAndCICS

/-- **Scalar variation-of-constants identity**: if `t₀ ≤ t`, `e` is continuous on `[t₀, t]`,
`HasDerivAt e (-K_P * e s + d s) s` holds on `(t₀, t)`, and `d` is interval integrable on
`[t₀, t]`, then `e t = e t₀ * exp (-K_P * (t - t₀)) + ∫ s in t₀..t, exp (-K_P * (t - s)) * d s`.
-/
theorem eq_variationOfConstants_scalar {K_P t₀ t : ℝ} {e d : ℝ → ℝ} (ht : t₀ ≤ t)
    (he_cont : ContinuousOn e (Icc t₀ t))
    (he_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt e (-K_P * e s + d s) s)
    (hd_int : IntervalIntegrable d volume t₀ t) :
    e t = e t₀ * Real.exp (-K_P * (t - t₀)) +
      ∫ s in t₀..t, Real.exp (-K_P * (t - s)) * d s := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (K_P * s) * e s
  have hψ_cont : ContinuousOn ψ (Icc t₀ t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul he_cont
  have hψ_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt ψ (Real.exp (K_P * s) * d s) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (K_P * r)) (K_P * Real.exp (K_P * s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ K_P * r) K_P s := by
        simpa using (hasDerivAt_id s).const_mul K_P
      simpa [mul_comm] using hlin.exp
    refine (hexp.mul (he_deriv s hs)).congr_deriv ?_
    ring
  have hψ_int : IntervalIntegrable (fun s ↦ Real.exp (K_P * s) * d s) volume t₀ t :=
    hd_int.continuousOn_mul (g := fun s ↦ Real.exp (K_P * s)) (by fun_prop)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hψ_cont hψ_deriv hψ_int
  have hmul := congrArg (fun v : ℝ ↦ Real.exp (-K_P * t) * v) hftc
  have hint_pull :
      Real.exp (-K_P * t) * ∫ s in t₀..t, Real.exp (K_P * s) * d s =
        ∫ s in t₀..t, Real.exp (-K_P * (t - s)) * d s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hL : Real.exp (-K_P * t) * (ψ t - ψ t₀) = e t - e t₀ * Real.exp (-K_P * (t - t₀)) := by
    dsimp only [ψ]
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul,
      ← mul_assoc, ← Real.exp_add, mul_comm (Real.exp _)]
    congr 3
    ring
  rw [hint_pull, hL] at hmul
  linarith

/-- **Exponential ISS under bounded perturbation**: when `0 < K_P` and `|d s| ≤ η` on `(t₀, t]`,
the error obeys
`|e t| ≤ |e t₀| * exp (-K_P * (t - t₀)) + (η / K_P) * (1 - exp (-K_P * (t - t₀)))`. -/
theorem abs_le_iss_scalar {K_P t₀ t η : ℝ} {e d : ℝ → ℝ} (hKp : 0 < K_P) (ht : t₀ ≤ t)
    (he_cont : ContinuousOn e (Icc t₀ t))
    (he_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt e (-K_P * e s + d s) s)
    (hd_int : IntervalIntegrable d volume t₀ t) (hη : 0 ≤ η)
    (hd_le : ∀ s ∈ Ioc t₀ t, |d s| ≤ η) :
    |e t| ≤ |e t₀| * Real.exp (-K_P * (t - t₀)) +
        (η / K_P) * (1 - Real.exp (-K_P * (t - t₀))) ∧
      |e t| ≤ |e t₀| * Real.exp (-K_P * (t - t₀)) + η / K_P := by
  have hvoc := eq_variationOfConstants_scalar ht he_cont he_deriv hd_int
  have hpt : ∀ s ∈ Ioc t₀ t, ‖Real.exp (-K_P * (t - s)) * d s‖ ≤ η * Real.exp (-K_P * (t - s)) :=
    fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hd_le s hs) (Real.exp_pos _).le
  have hdom_int : IntervalIntegrable (fun s ↦ η * Real.exp (-K_P * (t - s))) volume t₀ t :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable t₀ t
  have hint_norm : ‖∫ s in t₀..t, Real.exp (-K_P * (t - s)) * d s‖ ≤
      ∫ s in t₀..t, η * Real.exp (-K_P * (t - s)) :=
    intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall hpt) hdom_int
  have hdom_eval :
      (∫ s in t₀..t, η * Real.exp (-K_P * (t - s))) =
        (η / K_P) * (1 - Real.exp (-K_P * (t - t₀))) := by
    let F : ℝ → ℝ := fun s ↦ (η / K_P) * Real.exp (-K_P * (t - s))
    have hF : ∀ s ∈ uIcc t₀ t, HasDerivAt F (η * Real.exp (-K_P * (t - s))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -K_P * (t - r)) K_P s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-K_P)
      refine (hlin.exp.const_mul (η / K_P)).congr_deriv ?_
      field_simp [hKp.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hdom_int]
    dsimp only [F]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    ring
  have h1 : |e t₀ * Real.exp (-K_P * (t - t₀))| = |e t₀| * Real.exp (-K_P * (t - t₀)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h2 : |e t| ≤ |e t₀ * Real.exp (-K_P * (t - t₀))| +
      |∫ s in t₀..t, Real.exp (-K_P * (t - s)) * d s| := by
    rw [hvoc]
    exact abs_add_le _ _
  have h3 : |e t| ≤ |e t₀| * Real.exp (-K_P * (t - t₀)) +
      (η / K_P) * (1 - Real.exp (-K_P * (t - t₀))) := by
    rw [Real.norm_eq_abs, hdom_eval] at hint_norm
    linarith [h1, h2, hint_norm]
  have h4 : (η / K_P) * (1 - Real.exp (-K_P * (t - t₀))) ≤ η / K_P := by
    have hpos : 0 ≤ (η / K_P) * Real.exp (-K_P * (t - t₀)) := by positivity
    linarith
  exact ⟨h3, by linarith [h3, h4]⟩

/-- **Positively invariant error corridor**: if `0 < K_P`, `0 ≤ δ`, `|e t₀| ≤ δ`, and
`|d s| ≤ K_P * δ` on `(t₀, t]`, then `|e t| ≤ δ`. -/
theorem abs_le_of_iss_corridor {K_P t₀ t δ : ℝ} {e d : ℝ → ℝ} (hKp : 0 < K_P) (hδ : 0 ≤ δ)
    (ht : t₀ ≤ t) (he_cont : ContinuousOn e (Icc t₀ t))
    (he_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt e (-K_P * e s + d s) s)
    (hd_int : IntervalIntegrable d volume t₀ t) (he₀ : |e t₀| ≤ δ)
    (hd_le : ∀ s ∈ Ioc t₀ t, |d s| ≤ K_P * δ) :
    |e t| ≤ δ := by
  have hiss := (abs_le_iss_scalar hKp ht he_cont he_deriv hd_int (by positivity) hd_le).1
  have hdiv : (K_P * δ) / K_P = δ := mul_div_cancel_left₀ δ hKp.ne'
  rw [hdiv] at hiss
  have hexp_pos : 0 ≤ Real.exp (-K_P * (t - t₀)) := (Real.exp_pos _).le
  nlinarith [hiss, he₀, hexp_pos]

/-- **Converging-input converging-state (CICS) theorem for iP control**: if `0 < K_P`, `α ≠ 0`,
`y_ref` is globally differentiable, `y` solves `y'(t) = F t + α * ipControl α K_P y_ref Fhat y t`
globally, `F - Fhat` is locally interval integrable, and `F t - Fhat t → 0`, then
`y t - y_ref t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_ipControl_cics {F Fhat y y_ref : ℝ → ℝ} {α K_P : ℝ} (hα : α ≠ 0)
    (hKp : 0 < K_P) (hy_ref : Differentiable ℝ y_ref)
    (hy : ∀ t : ℝ, HasDerivAt y (F t + α * ipControl α K_P y_ref Fhat y t) t)
    (hd_int : ∀ a b : ℝ, IntervalIntegrable (F - Fhat) volume a b)
    (hd_lim : Tendsto (F - Fhat) atTop (𝓝 0)) :
    Tendsto (y - y_ref) atTop (𝓝 0) := by
  have he_deriv : ∀ s : ℝ, HasDerivAt (y - y_ref) (-K_P * (y - y_ref) s + (F - Fhat) s) s :=
    fun s ↦ hasDerivAt_sub_of_ipControl hα (hy_ref s) (hy s)
  have he_cont : Continuous (y - y_ref) :=
    continuous_iff_continuousAt.mpr fun s ↦ (he_deriv s).continuousAt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hd_lim (K_P * ε / 2) (by positivity)
  have hT_bound : ∀ s ∈ Ici T, |(F - Fhat) s| ≤ K_P * ε / 2 := fun s hs ↦ by
    simpa only [Real.dist_eq, sub_zero] using (hT s hs).le
  have harg : Tendsto (fun t : ℝ ↦ |(y - y_ref) T| * Real.exp (-K_P * (t - T))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ K_P * (t - T)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop hKp
    have hneg : Tendsto (fun t : ℝ ↦ -(K_P * (t - T))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hsub
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-K_P * (t - T))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp hneg
    simpa only [mul_zero] using hexp.const_mul |(y - y_ref) T|
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp harg (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left T T₁).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right T T₁).trans ht
  have hiss := (abs_le_iss_scalar hKp htT he_cont.continuousOn (fun s _ ↦ he_deriv s)
    (hd_int T t) (by positivity) fun s hs ↦ hT_bound s hs.1.le).2
  have hexp_lt : |(y - y_ref) T| * Real.exp (-K_P * (t - T)) < ε / 2 := by
    have hnn : 0 ≤ |(y - y_ref) T| * Real.exp (-K_P * (t - T)) := by positivity
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hT₁ t htT₁
  have hdiv : K_P * ε / 2 / K_P = ε / 2 := by field_simp [hKp.ne']
  rw [Real.dist_eq, sub_zero]
  linarith [hiss, hexp_lt, hdiv]

end ScalarISSAndCICS

/-! ### 3. Laplace-Domain Operational Equations for Constant Remainders -/

section OperationalLaplace

/-- One-sided Laplace transform `ℒ[f](z) = ∫ t in [0, ∞), f(t) * exp (-z * t)`. -/
noncomputable def laplaceTransform (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ici (0 : ℝ), f t * cexp (-z * t)

/-- Definitional expression for `Dynamics.laplaceTransform`. -/
theorem laplaceTransform_def (f : ℝ → ℂ) (z : ℂ) :
    laplaceTransform f z = ∫ t in Ici (0 : ℝ), f t * cexp (-z * t) := by rfl

/-- Pointwise evaluation of `Dynamics.laplaceTransform`. -/
@[simp, grind =]
lemma laplaceTransform_apply (f : ℝ → ℂ) (z : ℂ) :
    laplaceTransform f z = ∫ t in Ici (0 : ℝ), f t * cexp (-z * t) := by rfl

private lemma ultraLocal_linear_growth {Φ α M : ℝ} {u y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt y (Φ + α * u t) t)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ici 0)))
    (hu_bound : ∀ t ∈ Ici (0 : ℝ), |u t| ≤ M) :
    ∀ t ∈ Ici (0 : ℝ), |y t| ≤ |y 0| + (|Φ| + |α| * M) * t := by
  intro t ht
  have hM : 0 ≤ M := (abs_nonneg (u 0)).trans (hu_bound 0 (mem_Ici.mpr le_rfl))
  have hC : 0 ≤ |Φ| + |α| * M := by positivity
  have hu_int : IntervalIntegrable (fun s ↦ Φ + α * u s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine Integrable.mono'
      ((integrableOn_const (C := |Φ| + |α| * M) (hs := measure_Ioc_lt_top.ne))) ?_ ?_
    · exact aestronglyMeasurable_const.add
        ((hu_meas.mono_measure (Measure.restrict_mono
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) le_rfl)).const_mul α)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      gcongr
      exact hu_bound s (mem_Ici.mpr hs.1.le)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hy_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hy_deriv s hs.1) hu_int
  have hnorm : ‖∫ s in (0 : ℝ)..t, (Φ + α * u s)‖ ≤ (|Φ| + |α| * M) * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le ht] at hs
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    gcongr
    exact hu_bound s (mem_Ici.mpr hs.1.le)
  rw [sub_zero, abs_of_nonneg ht, hftc, Real.norm_eq_abs] at hnorm
  have htri : |y t| ≤ |y 0| + |y t - y 0| := by
    simpa only [add_sub_cancel] using abs_add_le (y 0) (y t - y 0)
  linarith

private lemma integrableOn_linearGrowth_mul_cexp_neg_mul {A B : ℝ} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ A + B * t) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ f t * cexp (-z * t)) (Ici 0) := by
  let r : ℝ := z.re / 2
  have hr : 0 < r := half_pos hz
  have hdom_int : IntegrableOn (fun t : ℝ ↦ (max A 0 + max B 0 / r) * Real.exp (-r * t)) (Ici 0) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (exp_neg_integrableOn_Ioi 0 hr)).const_mul _
  refine Integrable.mono' hdom_int
    (hf.mul (by fun_prop : Continuous fun t : ℝ ↦ cexp (-z * t)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ ?_)
  have ht0 : 0 ≤ t := ht
  have hexp_ge : r * t + 1 ≤ Real.exp (r * t) := by linarith [Real.add_one_le_exp (r * t)]
  have ht_le : t * Real.exp (-z.re * t) ≤ (1 / r) * Real.exp (-r * t) := by
    have hmul : r * t ≤ Real.exp (r * t) := by linarith
    have h1 : t ≤ (1 / r) * Real.exp (r * t) := by
      calc t = (r * t) / r := by field_simp [hr.ne']
        _ ≤ Real.exp (r * t) / r := div_le_div_of_nonneg_right hmul hr.le
        _ = (1 / r) * Real.exp (r * t) := by ring
    calc t * Real.exp (-z.re * t)
      _ ≤ ((1 / r) * Real.exp (r * t)) * Real.exp (-z.re * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (1 / r) * Real.exp (-r * t) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; dsimp [r]; ring
  have hexp_le : Real.exp (-z.re * t) ≤ Real.exp (-r * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [r]; linarith) ht0)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  calc ‖f t‖ * Real.exp (-z.re * t)
    _ ≤ (A + B * t) * Real.exp (-z.re * t) :=
        mul_le_mul_of_nonneg_right (hbound t ht) (Real.exp_pos _).le
    _ = A * Real.exp (-z.re * t) + B * (t * Real.exp (-z.re * t)) := by ring
    _ ≤ max A 0 * Real.exp (-r * t) + max B 0 * ((1 / r) * Real.exp (-r * t)) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (le_max_left A 0) hexp_le (Real.exp_pos _).le (le_max_right A 0)
        · exact mul_le_mul (le_max_left B 0) ht_le (by positivity) (le_max_right B 0)
    _ = (max A 0 + max B 0 / r) * Real.exp (-r * t) := by ring

private lemma tendsto_linearGrowth_mul_cexp_neg_mul {A B : ℝ} {f : ℝ → ℂ}
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ A + B * t) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun t : ℝ ↦ f t * cexp (-z * t)) atTop (𝓝 0) := by
  let r : ℝ := z.re / 2
  have hr : 0 < r := half_pos hz
  have hlim : Tendsto (fun t : ℝ ↦ (max A 0 + max B 0 / r) * Real.exp (-r * t)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ r * t) atTop atTop := tendsto_id.const_mul_atTop hr
    have harg : Tendsto (fun t : ℝ ↦ -(r * t)) atTop atBot := tendsto_neg_atTop_atBot.comp hsub
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
    simpa only [mul_zero] using hexp.const_mul (max A 0 + max B 0 / r)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hexp_ge : r * t + 1 ≤ Real.exp (r * t) := by linarith [Real.add_one_le_exp (r * t)]
  have ht_le : t * Real.exp (-z.re * t) ≤ (1 / r) * Real.exp (-r * t) := by
    have hmul : r * t ≤ Real.exp (r * t) := by linarith
    have h1 : t ≤ (1 / r) * Real.exp (r * t) := by
      calc t = (r * t) / r := by field_simp [hr.ne']
        _ ≤ Real.exp (r * t) / r := div_le_div_of_nonneg_right hmul hr.le
        _ = (1 / r) * Real.exp (r * t) := by ring
    calc t * Real.exp (-z.re * t)
      _ ≤ ((1 / r) * Real.exp (r * t)) * Real.exp (-z.re * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (1 / r) * Real.exp (-r * t) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; dsimp [r]; ring
  have hexp_le : Real.exp (-z.re * t) ≤ Real.exp (-r * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [r]; linarith) ht)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  calc ‖f t‖ * Real.exp (-z.re * t)
    _ ≤ (A + B * t) * Real.exp (-z.re * t) :=
        mul_le_mul_of_nonneg_right (hbound t ht) (Real.exp_pos _).le
    _ = A * Real.exp (-z.re * t) + B * (t * Real.exp (-z.re * t)) := by ring
    _ ≤ max A 0 * Real.exp (-r * t) + max B 0 * ((1 / r) * Real.exp (-r * t)) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (le_max_left A 0) hexp_le (Real.exp_pos _).le (le_max_right A 0)
        · exact mul_le_mul (le_max_left B 0) ht_le (by positivity) (le_max_right B 0)
    _ = (max A 0 + max B 0 / r) * Real.exp (-r * t) := by ring

/-- **First Laplace-domain operational equation (`s Y = Φ/s + α U + y(0)`)**:
for any constant-remainder trajectory `y'(t) = Φ + α u(t)` on `(0, ∞)` with `y` continuous on
`[0, ∞)` and `u` strongly measurable and uniformly bounded on `[0, ∞)`, both `y(t) e^{-zt}` and
`u(t) e^{-zt}` are integrable on `[0, ∞)` and `z * Y(z) = Φ / z + α * U(z) + y(0)` holds on the
open right half-plane `0 < z.re`. -/
theorem laplaceTransform_ultraLocal_eq {Φ α M : ℝ} {u y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt y (Φ + α * u t) t)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ici 0)))
    (hu_bound : ∀ t ∈ Ici (0 : ℝ), |u t| ≤ M) {z : ℂ} (hz : 0 < z.re) :
    z * laplaceTransform (Complex.ofReal ∘ y) z =
      (Φ : ℂ) / z + (α : ℂ) * laplaceTransform (Complex.ofReal ∘ u) z + (y 0 : ℂ) := by
  have hy_growth := ultraLocal_linear_growth hy_cont hy_deriv hu_meas hu_bound
  have hu_C_meas : AEStronglyMeasurable (Complex.ofReal ∘ u) (volume.restrict (Ici 0)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hu_meas
  have hu_C_bound : ∀ t ∈ Ici (0 : ℝ), ‖(Complex.ofReal ∘ u) t‖ ≤ M := fun t ht ↦ by
    simpa [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hu_bound t ht
  have hy_C_meas : AEStronglyMeasurable (Complex.ofReal ∘ y) (volume.restrict (Ici 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn hy_cont).aestronglyMeasurable measurableSet_Ici
  have hy_C_bound : ∀ t ∈ Ici (0 : ℝ), ‖(Complex.ofReal ∘ y) t‖ ≤ |y 0| + (|Φ| + |α| * M) * t :=
    fun t ht ↦ by
      simpa [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hy_growth t ht
  have hu_int := TauCeti.integrableOn_mul_cexp_neg_mul hu_C_meas hu_C_bound hz
  have hy_int := integrableOn_linearGrowth_mul_cexp_neg_mul hy_C_meas hy_C_bound hz
  have h1_int := TauCeti.integrableOn_mul_cexp_neg_mul
    (f := fun _ : ℝ ↦ (1 : ℂ)) aestronglyMeasurable_const (M := 1) (fun _ _ ↦ by simp) hz
  have h1_eval : ∫ t in Ici (0 : ℝ), (1 : ℂ) * cexp (-z * t) = z⁻¹ := by
    have htend : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (1 : ℂ) * cexp (-z * t))
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), (1 : ℂ) * cexp (-z * t))) :=
      intervalIntegral_tendsto_integral_Ioi 0
        ((integrableOn_Ici_iff_integrableOn_Ioi).mp h1_int) tendsto_id
    have htrunc : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (1 : ℂ) * cexp (-z * t)) =
        fun T : ℝ ↦ (1 - cexp (-z * T)) / z := funext fun T ↦ by
      have hz0 : z ≠ 0 := fun h0 ↦ by subst h0; exact lt_irrefl 0 hz
      let F : ℝ → ℂ := fun t ↦ -cexp (-z * t) / z
      have hF : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt F ((1 : ℂ) * cexp (-z * t)) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
        refine ((hlin.cexp.neg).div_const z).congr_deriv ?_
        field_simp [hz0]
      have hint_T : IntervalIntegrable (fun t : ℝ ↦ (1 : ℂ) * cexp (-z * t)) volume 0 T :=
        (by fun_prop : Continuous fun t : ℝ ↦ (1 : ℂ) * cexp (-z * t)).intervalIntegrable 0 T
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_T]
      dsimp only [F]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    have hexp_lim : Tendsto (fun T : ℝ ↦ (1 - cexp (-z * T)) / z) atTop (𝓝 (z⁻¹)) := by
      have hsub : Tendsto (fun T : ℝ ↦ z.re * T) atTop atTop := tendsto_id.const_mul_atTop hz
      have harg : Tendsto (fun T : ℝ ↦ -(z.re * T)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hsub
      have hcexp : Tendsto (fun T : ℝ ↦ cexp (-z * T)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun T : ℝ ↦ ‖cexp (-z * T)‖) = fun T : ℝ ↦ Real.exp (-z.re * T) :=
          funext fun T ↦ by rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
        rw [hnorm]
        simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
      simpa only [sub_zero, one_div] using
        ((tendsto_const_nhds (x := (1 : ℂ))).sub hcexp).div_const z
    rw [htrunc] at htend
    rw [integral_Ici_eq_integral_Ioi]
    exact tendsto_nhds_unique htend hexp_lim
  have htrunc_eq : ∀ T : ℝ, 0 ≤ T →
      (y T : ℂ) * cexp (-z * T) - (y 0 : ℂ) =
        (Φ : ℂ) * (∫ t in (0 : ℝ)..T, (1 : ℂ) * cexp (-z * t)) +
          (α : ℂ) * (∫ t in (0 : ℝ)..T, (u t : ℂ) * cexp (-z * t)) -
          z * (∫ t in (0 : ℝ)..T, (y t : ℂ) * cexp (-z * t)) := fun T hT ↦ by
    let ψ : ℝ → ℂ := fun t ↦ (y t : ℂ) * cexp (-z * t)
    have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
      (Complex.continuous_ofReal.comp_continuousOn (hy_cont.mono Icc_subset_Ici_self)).mul
        (by fun_prop : Continuous fun t : ℝ ↦ cexp (-z * t)).continuousOn
    have hψ_deriv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt ψ
        ((Φ : ℂ) * ((1 : ℂ) * cexp (-z * t)) + (α : ℂ) * ((u t : ℂ) * cexp (-z * t)) -
          z * ((y t : ℂ) * cexp (-z * t))) t := fun t ht ↦ by
      have hyC : HasDerivAt (fun s : ℝ ↦ (y s : ℂ)) ((Φ : ℂ) + (α : ℂ) * (u t : ℂ)) t := by
        have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy_deriv t ht.1)
        change HasDerivAt (fun s : ℝ ↦ (y s : ℂ)) ((Φ + α * u t : ℝ) : ℂ) t at h
        simpa only [Complex.ofReal_add, Complex.ofReal_mul] using h
      have hexp : HasDerivAt (fun s : ℝ ↦ cexp (-z * s)) (cexp (-z * t) * (-z)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
        exact hlin.cexp
      refine (hyC.mul hexp).congr_deriv ?_
      ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 : ℂ) * cexp (-z * t)) volume 0 T :=
      (by fun_prop : Continuous fun t : ℝ ↦ (1 : ℂ) * cexp (-z * t)).intervalIntegrable 0 T
    have hiu : IntervalIntegrable (fun t : ℝ ↦ (u t : ℂ) * cexp (-z * t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hu_int.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))
    have hiy : IntervalIntegrable (fun t : ℝ ↦ (y t : ℂ) * cexp (-z * t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hy_int.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hψ_cont hψ_deriv
      (((hi1.const_mul (Φ : ℂ)).add (hiu.const_mul (α : ℂ))).sub (hiy.const_mul z))
    rw [intervalIntegral.integral_sub ((hi1.const_mul (Φ : ℂ)).add (hiu.const_mul (α : ℂ)))
      (hiy.const_mul z), intervalIntegral.integral_add (hi1.const_mul (Φ : ℂ))
      (hiu.const_mul (α : ℂ))] at hftc
    have hmul1 : (∫ t in (0 : ℝ)..T, (Φ : ℂ) * ((1 : ℂ) * cexp (-z * t))) =
        (Φ : ℂ) * ∫ t in (0 : ℝ)..T, (1 : ℂ) * cexp (-z * t) :=
      intervalIntegral.integral_const_mul _ _
    have hmulu : (∫ t in (0 : ℝ)..T, (α : ℂ) * ((u t : ℂ) * cexp (-z * t))) =
        (α : ℂ) * ∫ t in (0 : ℝ)..T, (u t : ℂ) * cexp (-z * t) :=
      intervalIntegral.integral_const_mul _ _
    have hmuly : (∫ t in (0 : ℝ)..T, z * ((y t : ℂ) * cexp (-z * t))) =
        z * ∫ t in (0 : ℝ)..T, (y t : ℂ) * cexp (-z * t) :=
      intervalIntegral.integral_const_mul _ _
    rw [hmul1, hmulu, hmuly] at hftc
    simpa only [ψ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using hftc.symm
  have hlhs_lim : Tendsto (fun T : ℝ ↦ (y T : ℂ) * cexp (-z * T) - (y 0 : ℂ))
      atTop (𝓝 (-(y 0 : ℂ))) := by
    have ht : Tendsto (fun T : ℝ ↦ (y T : ℂ) * cexp (-z * T)) atTop (𝓝 0) :=
      tendsto_linearGrowth_mul_cexp_neg_mul hy_C_bound hz
    simpa only [zero_sub] using ht.sub tendsto_const_nhds
  have hrhs_lim : Tendsto (fun T : ℝ ↦
      (Φ : ℂ) * (∫ t in (0 : ℝ)..T, (1 : ℂ) * cexp (-z * t)) +
        (α : ℂ) * (∫ t in (0 : ℝ)..T, (u t : ℂ) * cexp (-z * t)) -
        z * (∫ t in (0 : ℝ)..T, (y t : ℂ) * cexp (-z * t)))
      atTop (𝓝 ((Φ : ℂ) / z + (α : ℂ) * laplaceTransform (Complex.ofReal ∘ u) z -
        z * laplaceTransform (Complex.ofReal ∘ y) z)) := by
    have hL1 : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (1 : ℂ) * cexp (-z * t))
        atTop (𝓝 (z⁻¹)) := by
      rw [← h1_eval, integral_Ici_eq_integral_Ioi]
      exact intervalIntegral_tendsto_integral_Ioi 0
        ((integrableOn_Ici_iff_integrableOn_Ioi).mp h1_int) tendsto_id
    have hLu : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (u t : ℂ) * cexp (-z * t))
        atTop (𝓝 (laplaceTransform (Complex.ofReal ∘ u) z)) := by
      rw [laplaceTransform_apply, integral_Ici_eq_integral_Ioi]
      exact intervalIntegral_tendsto_integral_Ioi 0
        ((integrableOn_Ici_iff_integrableOn_Ioi).mp hu_int) tendsto_id
    have hLy : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (y t : ℂ) * cexp (-z * t))
        atTop (𝓝 (laplaceTransform (Complex.ofReal ∘ y) z)) := by
      rw [laplaceTransform_apply, integral_Ici_eq_integral_Ioi]
      exact intervalIntegral_tendsto_integral_Ioi 0
        ((integrableOn_Ici_iff_integrableOn_Ioi).mp hy_int) tendsto_id
    simpa only [div_eq_mul_inv] using
      (((hL1.const_mul (Φ : ℂ)).add (hLu.const_mul (α : ℂ))).sub (hLy.const_mul z))
  have hlim_eq : Tendsto (fun T : ℝ ↦ (y T : ℂ) * cexp (-z * T) - (y 0 : ℂ))
      atTop (𝓝 ((Φ : ℂ) / z + (α : ℂ) * laplaceTransform (Complex.ofReal ∘ u) z -
        z * laplaceTransform (Complex.ofReal ∘ y) z)) :=
    hrhs_lim.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; exact (htrunc_eq T hT).symm)
  have heq := tendsto_nhds_unique hlhs_lim hlim_eq
  rw [div_eq_mul_inv]
  linear_combination heq

/-- **Holomorphicity and derivative operational equation (`Y + z Y' = -Φ/z^2 + α U'`)**:
under the hypotheses of `laplaceTransform_ultraLocal_eq`, both `U` and `Y` are complex
differentiable on `{z | 0 < z.re}` and satisfy
`Y z + z * deriv Y z = -(Φ : ℂ) / z ^ 2 + (α : ℂ) * deriv U z`. -/
theorem laplaceTransform_ultraLocal_deriv_eq {Φ α M : ℝ} {u y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt y (Φ + α * u t) t)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ici 0)))
    (hu_bound : ∀ t ∈ Ici (0 : ℝ), |u t| ≤ M) :
    DifferentiableOn ℂ (laplaceTransform (Complex.ofReal ∘ u)) {z : ℂ | 0 < z.re} ∧
      DifferentiableOn ℂ (laplaceTransform (Complex.ofReal ∘ y)) {z : ℂ | 0 < z.re} ∧
      ∀ z : ℂ, 0 < z.re →
        laplaceTransform (Complex.ofReal ∘ y) z +
          z * deriv (laplaceTransform (Complex.ofReal ∘ y)) z =
            -(Φ : ℂ) / z ^ 2 + (α : ℂ) * deriv (laplaceTransform (Complex.ofReal ∘ u)) z := by
  let U : ℂ → ℂ := laplaceTransform (Complex.ofReal ∘ u)
  let Y : ℂ → ℂ := laplaceTransform (Complex.ofReal ∘ y)
  have hu_C_bound : ∀ t ∈ Ici (0 : ℝ), ‖(Complex.ofReal ∘ u) t‖ ≤ M := fun t ht ↦ by
    simpa [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hu_bound t ht
  have hU_diff : DifferentiableOn ℂ U {z : ℂ | 0 < z.re} :=
    TauCeti.differentiableOn_integral_mul_cexp_neg_mul hu_C_bound
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hY_eq : ∀ z ∈ {w : ℂ | 0 < w.re},
      Y z = ((Φ : ℂ) / z + (α : ℂ) * U z + (y 0 : ℂ)) / z := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h0 ↦ by
      rw [Set.mem_ofPred_eq, h0, Complex.zero_re] at hz
      exact lt_irrefl 0 hz
    exact eq_div_of_mul_eq hz0 (by
      rw [mul_comm]
      exact laplaceTransform_ultraLocal_eq hy_cont hy_deriv hu_meas hu_bound hz)
  have hY_diffAt : ∀ z ∈ {w : ℂ | 0 < w.re}, DifferentiableAt ℂ Y z := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h0 ↦ by
      rw [Set.mem_ofPred_eq, h0, Complex.zero_re] at hz
      exact lt_irrefl 0 hz
    have hUz : DifferentiableAt ℂ U z := hU_diff.differentiableAt (hopen.mem_nhds hz)
    have hrhs : DifferentiableAt ℂ (fun w : ℂ ↦ ((Φ : ℂ) / w + (α : ℂ) * U w + (y 0 : ℂ)) / w) z :=
      ((((differentiableAt_const (Φ : ℂ)).div differentiableAt_id hz0).add
        (hUz.const_mul (α : ℂ))).add_const (y 0 : ℂ)).div differentiableAt_id hz0
    exact hrhs.congr_of_eventuallyEq (Filter.mem_of_superset (hopen.mem_nhds hz) hY_eq)
  refine ⟨hU_diff, fun z hz ↦ (hY_diffAt z hz).differentiableWithinAt, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := fun h0 ↦ by subst h0; exact lt_irrefl 0 hz
  have hUz : DifferentiableAt ℂ U z := hU_diff.differentiableAt (hopen.mem_nhds hz)
  have hYz : DifferentiableAt ℂ Y z := hY_diffAt z hz
  have hL : HasDerivAt (fun w : ℂ ↦ w * Y w) (1 * Y z + z * deriv Y z) z :=
    (hasDerivAt_id z).mul hYz.hasDerivAt
  have hR : HasDerivAt (fun w : ℂ ↦ (Φ : ℂ) / w + (α : ℂ) * U w + (y 0 : ℂ))
      (-(Φ : ℂ) / z ^ 2 + (α : ℂ) * deriv U z) z := by
    have hinv : HasDerivAt (fun w : ℂ ↦ (Φ : ℂ) / w) (-(Φ : ℂ) / z ^ 2) z := by
      have hd := (hasDerivAt_inv hz0).const_mul (Φ : ℂ)
      refine hd.congr_deriv ?_
      ring
    exact (hinv.add (hUz.hasDerivAt.const_mul (α : ℂ))).add_const (y 0 : ℂ)
  have heq_on : (fun w : ℂ ↦ w * Y w) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ (Φ : ℂ) / w + (α : ℂ) * U w + (y 0 : ℂ)) :=
    Filter.mem_of_superset (hopen.mem_nhds hz) fun w hw ↦
      laplaceTransform_ultraLocal_eq hy_cont hy_deriv hu_meas hu_bound hw
  have hL' : HasDerivAt (fun w : ℂ ↦ w * Y w) (-(Φ : ℂ) / z ^ 2 + (α : ℂ) * deriv U z) z :=
    hR.congr_of_eventuallyEq heq_on
  simpa only [one_mul] using hL.unique hL'

end OperationalLaplace

/-! ### 4. Non-Vacuity and Gain Sharpness Witnesses -/

section BasicWitnesses

/-- Concrete active iP tracking witness (`F t = sin t`, `α = 3`, `K_P = 2`, `y_ref = 1`,
`y t = 1 + exp (-2 * t)`) together with the `K_P = 0` sharpness counterexample showing non-vanishing
steady error `e ≡ 1`. -/
theorem exists_ipControl_sin_witness_and_sharpness :
    (∃ (F y y_ref : ℝ → ℝ) (α K_P : ℝ),
      α = 3 ∧ K_P = 2 ∧ α ≠ 0 ∧ 0 < K_P ∧
      (∀ t : ℝ, HasDerivAt y (F t + α * ipControl α K_P y_ref F y t) t) ∧
      (∀ t : ℝ, HasDerivAt (y - y_ref) (-K_P * (y t - y_ref t)) t) ∧
      Tendsto (y - y_ref) atTop (𝓝 0)) ∧
    (∃ (e : ℝ → ℝ) (K_P : ℝ),
      K_P = 0 ∧ (∀ s : ℝ, HasDerivAt e (-K_P * e s) s) ∧ e 0 ≠ 0 ∧ ¬ Tendsto e atTop (𝓝 0)) := by
  let F : ℝ → ℝ := Real.sin
  let y_ref : ℝ → ℝ := fun _ ↦ 1
  let y : ℝ → ℝ := fun t ↦ 1 + Real.exp (-2 * t)
  have hy_ref_deriv : ∀ t : ℝ, HasDerivAt y_ref 0 t := fun t ↦ hasDerivAt_const t (1 : ℝ)
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (-2 * Real.exp (-2 * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      simpa [mul_comm] using (hlin.exp.const_add (1 : ℝ))
    exact hexp
  have hy_ul : ∀ t : ℝ, HasDerivAt y (F t + 3 * ipControl 3 2 y_ref F y t) t := fun t ↦ by
    refine (hy_deriv t).congr_deriv ?_
    rw [ipControl_eq_of_hasDerivAt (hy_ref_deriv t)]
    dsimp only [y, y_ref]
    ring
  have he_ode : ∀ t : ℝ, HasDerivAt (y - y_ref) (-2 * (y t - y_ref t)) t := fun t ↦
    hasDerivAt_sub_of_ipControl_exact (by norm_num) rfl (hy_ref_deriv t).differentiableAt (hy_ul t)
  have he_lim : Tendsto (y - y_ref) atTop (𝓝 0) :=
    (tendsto_zero_iff_pos_of_hasDerivAt (t₀ := 0) he_ode (by simp [y, y_ref])).mpr (by norm_num)
  refine ⟨⟨F, y, y_ref, 3, 2, rfl, rfl, by norm_num, by norm_num, hy_ul, he_ode, he_lim⟩,
    ⟨fun _ ↦ 1, 0, rfl, fun s ↦ by
      rw [neg_zero, zero_mul]
      exact hasDerivAt_const s (1 : ℝ), one_ne_zero, ?_⟩⟩
  rw [tendsto_zero_iff_pos_of_hasDerivAt (t₀ := 0)
    (fun s ↦ by rw [neg_zero, zero_mul]; exact hasDerivAt_const s (1 : ℝ)) one_ne_zero]
  exact lt_irrefl 0

end BasicWitnesses

end Dynamics
