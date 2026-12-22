/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Forward Euler Truncation and Global Error on Invariant Domains

Butcher-tableau realization, subset Lipschitz step stability, sharp second-order local truncation
error without second-derivative hypotheses, subset discrete Grönwall and Atkinson global error
bounds valid uniformly down to `L_V = 0`, together with quadratic sharpness and
subset-invariance counterexamples for the explicit Forward Euler method on normed vector spaces.

## Main results

- `NumericalAnalysis.forwardEulerTableau_explicitStages_apply`,
  `NumericalAnalysis.isStageSolution_forwardEulerTableau_iff`,
  `NumericalAnalysis.forwardEulerTableau_stageOut_const`,
  `NumericalAnalysis.forwardEulerTableau_explicitStep_eq_forwardEulerStep`,
  `NumericalAnalysis.forwardEulerTableau_explicitRollout_const_step_eq_iterate`,
  `NumericalAnalysis.oneStepIncrement_forwardEulerStep_of_ne_zero`,
  `NumericalAnalysis.forwardEulerStep_iterate_mem_of_mapsTo`,
  `NumericalAnalysis.forwardEulerStep_eq_rkStep`,
  `NumericalAnalysis.hasLipschitzIncrement_forwardEulerStep`,
  `NumericalAnalysis.norm_forwardEulerStep_sub_le_abs_of_mem`,
  `NumericalAnalysis.norm_forwardEulerStep_sub_le_of_mem`:
  identification of `forwardEulerStep` with `forwardEulerTableau` and subset step stability.
- `NumericalAnalysis.norm_trajectory_sub_le_of_hasDerivWithinAt`,
  `NumericalAnalysis.norm_trajectory_sub_le_of_hasDerivAt`,
  `NumericalAnalysis.norm_forwardEulerStep_local_error_le_of_hasDerivWithinAt`,
  `NumericalAnalysis.norm_localTruncationDefect_forwardEulerStep_le`,
  `NumericalAnalysis.norm_forwardEulerStep_local_error_le_of_subset`,
  `NumericalAnalysis.norm_forwardEulerStep_local_error_le_of_hasDerivAt`:
  chord displacement and sharp `L_V * M_V / 2 * h ^ 2` local truncation bounds on subsets.
- `NumericalAnalysis.mul_gronwallEnvelope`,
  `NumericalAnalysis.norm_forwardEulerStep_iterate_sub_le_geom_sum`,
  `NumericalAnalysis.norm_forwardEulerStep_iterate_sub_le_gronwallEnvelope`,
  `NumericalAnalysis.norm_forwardEulerStep_iterate_sub_le_exp`,
  `NumericalAnalysis.norm_forwardEulerStep_iterate_exact_init_sub_le_exp`,
  `NumericalAnalysis.norm_forwardEulerStep_iterate_sub_le_geom_sum_of_hasDerivAt`,
  `NumericalAnalysis.norm_forwardEulerStep_iterate_sub_le_gronwallEnvelope_of_hasDerivAt`,
  `NumericalAnalysis.norm_forwardEulerStep_iterate_sub_le_exp_of_hasDerivAt`,
  `NumericalAnalysis.norm_forwardEulerStep_iterate_exact_init_sub_le_exp_of_hasDerivAt`,
  `NumericalAnalysis.norm_forwardEulerStep_iterate_sub_le_exp_of_mapsTo`,
  `NumericalAnalysis.norm_forwardEulerStep_iterate_exact_init_sub_le_exp_of_mapsTo`:
  subset discrete Grönwall and Atkinson exponential global error bounds.
- `NumericalAnalysis.forwardEulerStep_id_iterate`,
  `NumericalAnalysis.forwardEulerStep_sq_subset_invariance_counterexample`:
  closed-form linear iterates and a concrete `ℝ` counterexample showing
  the necessity of discrete subset invariance.

## References

- E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer-Verlag, Berlin, 1993, `doi:10.1007/978-3-540-78862-1`.
- A. Iserles, *A First Course in the Numerical Analysis of Differential Equations*, 2nd ed.,
  Cambridge University Press, 2008, `doi:10.1017/cbo9780511995569`.
- R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations:
  Steady-State and Time-Dependent Problems*, Society for Industrial and Applied Mathematics
  (SIAM), Philadelphia, PA, 2007, `doi:10.1137/1.9780898717839`.
* Nathan Gaby, Xiaojing Ye, Haomin Zhou, *Neural Control of Parametric Solutions for
  High-dimensional Evolution PDEs*, arXiv:2302.00045 (2023) (source licensed under CC BY 4.0).

## Tags

Forward Euler, Butcher tableau, local truncation error, discrete Grönwall, global error
-/

public section

namespace NumericalAnalysis

/-! ### Forward Euler Butcher Tableau Identification and Subset Step Stability -/

section ForwardEulerTableauBridge

section Module
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Every stage component of `forwardEulerTableau.explicitStages v h y` equals `y`. -/
@[grind =] theorem forwardEulerTableau_explicitStages_apply (v : E → E) (h : ℝ) (y : E)
    (i : Fin 1) : forwardEulerTableau.explicitStages v h y i = y := by
  rw [Fin.eq_zero i]
  exact forwardEulerTableau.explicitStages_zero v h y

/-- Characterization of stage solutions of `forwardEulerTableau` over any real module `E`. -/
theorem isStageSolution_forwardEulerTableau_iff (v : E → E) (h : ℝ) (y : E) (Y : Fin 1 → E) :
    forwardEulerTableau.IsStageSolution v h y Y ↔ Y 0 = y := by
  refine ⟨fun hY ↦ ?_, fun h0 ↦ ?_⟩
  · rw [forwardEulerTableau.eq_explicitStages_of_isStageSolution forwardEulerTableau_isExplicit hY]
    exact forwardEulerTableau.explicitStages_zero v h y
  · have hEq : Y = forwardEulerTableau.explicitStages v h y := by
      ext i
      rw [Fin.eq_zero i, h0, forwardEulerTableau.explicitStages_zero]
    rw [hEq]
    exact forwardEulerTableau.isStageSolution_explicitStages forwardEulerTableau_isExplicit v h y

end Module

section Group
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Stage readout of `forwardEulerTableau` on the constant stage tuple `fun _ ↦ y` equals
`forwardEulerStep v h y`. -/
theorem forwardEulerTableau_stageOut_const (v : E → E) (h : ℝ) (y : E) :
    forwardEulerTableau.stageOut v h y (fun _ ↦ y) = forwardEulerStep v h y := by
  rw [ButcherTableau.stageOut_apply, Fin.sum_univ_one, forwardEulerTableau_weights_apply, one_smul,
    forwardEulerStep_apply]

/-- The explicit Butcher step `forwardEulerTableau.explicitStep v h y` coincides with
`forwardEulerStep v h y` over every real vector space `E`. -/
theorem forwardEulerTableau_explicitStep_eq_forwardEulerStep (v : E → E) (h : ℝ) (y : E) :
    forwardEulerTableau.explicitStep v h y = forwardEulerStep v h y := by
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_one, forwardEulerTableau_weights_apply,
    forwardEulerTableau.explicitStages_zero, one_smul, forwardEulerStep_apply]

/-- Constant-step `ButcherTableau.explicitRollout` for `forwardEulerTableau` coincides with
`Function.iterate` of `forwardEulerStep v h`. -/
theorem forwardEulerTableau_explicitRollout_const_step_eq_iterate (v : E → E) (h : ℝ) (y₀ : E)
    (n : ℕ) :
    forwardEulerTableau.explicitRollout v (fun _ ↦ h) y₀ n = (forwardEulerStep v h)^[n] y₀ := by
  have hstep : forwardEulerTableau.explicitStep v h = forwardEulerStep v h :=
    funext (forwardEulerTableau_explicitStep_eq_forwardEulerStep v h)
  rw [forwardEulerTableau.explicitRollout_const_step, hstep]

/-- For every nonzero step size `h ≠ 0`, `oneStepIncrement (forwardEulerStep v) h y = v y`. -/
theorem oneStepIncrement_forwardEulerStep_of_ne_zero (v : E → E) {h : ℝ} (hh : h ≠ 0) (y : E) :
    oneStepIncrement (forwardEulerStep v) h y = v y := by
  rw [oneStepIncrement_of_ne_zero _ hh, forwardEulerStep_apply, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ hh, one_smul]

/-- Forward invariance of a subset `s : Set E` under iterated Forward Euler steps whenever `y₀ ∈ s`
and `forwardEulerStep v h` maps `s` into `s`. -/
theorem forwardEulerStep_iterate_mem_of_mapsTo {v : E → E} {s : Set E} {h : ℝ} {y₀ : E}
    (hy₀ : y₀ ∈ s) (hmaps : ∀ x ∈ s, forwardEulerStep v h x ∈ s) (k : ℕ) :
    (forwardEulerStep v h)^[k] y₀ ∈ s :=
  (show Set.MapsTo (forwardEulerStep v h) s s from fun _ hx ↦ hmaps _ hx).iterate k hy₀

end Group

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a Banach space `E`, when `|h| * forwardEulerTableau.rowSumNorm * L ≤ θ < 1`,
`forwardEulerStep v h y` coincides with the contraction Runge–Kutta step
`forwardEulerTableau.rkStep`. -/
theorem forwardEulerStep_eq_rkStep [CompleteSpace E] {v : E → E} {L θ h : ℝ}
    (hv : ∀ x z : E, ‖v x - v z‖ ≤ L * ‖x - z‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * forwardEulerTableau.rowSumNorm * L ≤ θ) (y : E) :
    forwardEulerStep v h y = forwardEulerTableau.rkStep hv hL hθ hh y := by
  rw [← forwardEulerTableau_explicitStep_eq_forwardEulerStep,
    forwardEulerTableau.rkStep_eq_explicitStep forwardEulerTableau_isExplicit hv hL hθ hh y]

/-- If `v : E → E` is globally `L_V`-Lipschitz, then `forwardEulerStep v` has Lipschitz increment
constant `L_V` on `(0, h₀]` for every `h₀ : ℝ`. -/
theorem hasLipschitzIncrement_forwardEulerStep {v : E → E} {L_V : ℝ}
    (hv : ∀ x z : E, ‖v x - v z‖ ≤ L_V * ‖x - z‖) (h₀ : ℝ) :
    HasLipschitzIncrement (forwardEulerStep v) h₀ L_V := by
  rw [hasLipschitzIncrement_iff]
  intro h hh x z
  rw [oneStepIncrement_forwardEulerStep_of_ne_zero v hh.1.ne',
    oneStepIncrement_forwardEulerStep_of_ne_zero v hh.1.ne']
  exact hv x z

/-- Subset one-step Lipschitz stability of `forwardEulerStep` at arbitrary step size `h : ℝ`: if
`v` is `L_V`-Lipschitz on `s : Set E`, then for `x, z ∈ s`,
`‖forwardEulerStep v h x - forwardEulerStep v h z‖ ≤ (1 + |h| * L_V) * ‖x - z‖`. -/
theorem norm_forwardEulerStep_sub_le_abs_of_mem {v : E → E} {s : Set E} {L_V : ℝ}
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) (h : ℝ) {x z : E}
    (hx : x ∈ s) (hz : z ∈ s) :
    ‖forwardEulerStep v h x - forwardEulerStep v h z‖ ≤ (1 + |h| * L_V) * ‖x - z‖ := by
  have hsplit : forwardEulerStep v h x - forwardEulerStep v h z =
      (x - z) + h • (v x - v z) := by
    rw [forwardEulerStep_apply, forwardEulerStep_apply, smul_sub]
    abel
  have htri := hsplit ▸ norm_add_le (x - z) (h • (v x - v z))
  rw [norm_smul, Real.norm_eq_abs] at htri
  linarith [mul_le_mul_of_nonneg_left (hv x hx z hz) (abs_nonneg h)]

/-- Subset one-step Lipschitz stability of `forwardEulerStep` at non-negative step size `0 ≤ h`: if
`v` is `L_V`-Lipschitz on `s : Set E`, then for `x, z ∈ s`,
`‖forwardEulerStep v h x - forwardEulerStep v h z‖ ≤ (1 + h * L_V) * ‖x - z‖`. -/
theorem norm_forwardEulerStep_sub_le_of_mem {v : E → E} {s : Set E} {L_V h : ℝ} (hh : 0 ≤ h)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) {x z : E} (hx : x ∈ s) (hz : z ∈ s) :
    ‖forwardEulerStep v h x - forwardEulerStep v h z‖ ≤ (1 + h * L_V) * ‖x - z‖ := by
  simpa only [abs_of_nonneg hh] using norm_forwardEulerStep_sub_le_abs_of_mem hv h hx hz

end Normed

end ForwardEulerTableauBridge

/-! ### Chord Displacement and Sharp Second-Order Local Truncation Error -/

section ForwardEulerLocalError
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chord displacement bound on `Set.Icc t (t + h)`: if `y` remains in `s`, satisfies
`HasDerivWithinAt y (v (y τ)) (Set.Icc t (t + h)) τ` on `Set.Icc t (t + h)`, and `‖v x‖ ≤ M_V` on
`s`, then `‖y τ - y t‖ ≤ M_V * (τ - t)` for all `τ ∈ Set.Icc t (t + h)`. -/
theorem norm_trajectory_sub_le_of_hasDerivWithinAt {v : E → E} {s : Set E} {y : ℝ → E}
    {t h M_V : ℝ} (hy_mem : ∀ τ ∈ Set.Icc t (t + h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc t (t + h), HasDerivWithinAt y (v (y τ)) (Set.Icc t (t + h)) τ)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V) :
    ∀ τ ∈ Set.Icc t (t + h), ‖y τ - y t‖ ≤ M_V * (τ - t) :=
  norm_image_sub_le_of_norm_deriv_le_segment' hy_ode
    (fun τ hτ ↦ hM (y τ) (hy_mem τ (Set.Ico_subset_Icc_self hτ)))

/-- `HasDerivAt` specialization of the chord displacement bound on `Set.Icc t (t + h)`. -/
theorem norm_trajectory_sub_le_of_hasDerivAt {v : E → E} {s : Set E} {y : ℝ → E} {t h M_V : ℝ}
    (hy_mem : ∀ τ ∈ Set.Icc t (t + h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc t (t + h), HasDerivAt y (v (y τ)) τ)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V) :
    ∀ τ ∈ Set.Icc t (t + h), ‖y τ - y t‖ ≤ M_V * (τ - t) :=
  norm_trajectory_sub_le_of_hasDerivWithinAt hy_mem (fun τ hτ ↦ (hy_ode τ hτ).hasDerivWithinAt) hM

/-- Sharp second-order local truncation error for `forwardEulerStep` on a subset `s : Set E`
requiring neither `CompleteSpace E` nor second derivatives of `y`: if `0 ≤ h`, `0 ≤ L_V`, `y`
remains in `s` and solves `y' = v ∘ y` within `Set.Icc t (t + h)`, `‖v x‖ ≤ M_V` on `s`, and `v`
is `L_V`-Lipschitz on `s`, then
`‖forwardEulerStep v h (y t) - y (t + h)‖ ≤ L_V * M_V / 2 * h ^ 2`. -/
theorem norm_forwardEulerStep_local_error_le_of_hasDerivWithinAt {v : E → E} {s : Set E}
    {y : ℝ → E} {t h L_V M_V : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc t (t + h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc t (t + h), HasDerivWithinAt y (v (y τ)) (Set.Icc t (t + h)) τ)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖forwardEulerStep v h (y t) - y (t + h)‖ ≤ L_V * M_V / 2 * h ^ 2 := by
  -- Step 1: Bound chord displacement on `[t, t + h]` and set up affine-defect fencing.
  have hchord := norm_trajectory_sub_le_of_hasDerivWithinAt hy_mem hy_ode hM
  let g : ℝ → E := fun τ ↦ y t + (τ - t) • v (y t) - y τ
  let B : ℝ → ℝ := fun τ ↦ L_V * M_V / 2 * (τ - t) ^ 2
  have hg : ∀ τ ∈ Set.Icc t (t + h),
      HasDerivWithinAt g (v (y t) - v (y τ)) (Set.Icc t (t + h)) τ := fun τ hτ ↦ by
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ (u - t) • v (y t)) ((1 : ℝ) • v (y t))
        (Set.Icc t (t + h)) τ :=
      ((hasDerivWithinAt_id τ (Set.Icc t (t + h))).sub_const t).smul_const (v (y t))
    exact ((hlin.const_add (y t)).sub (hy_ode τ hτ)).congr_deriv (by rw [one_smul])
  have hB : ∀ τ : ℝ, HasDerivAt B (L_V * M_V * (τ - t)) τ := fun τ ↦
    ((((hasDerivAt_id τ).sub_const t).pow 2).const_mul (L_V * M_V / 2)).congr_deriv
      (by dsimp only [id]; push_cast; ring)
  -- Step 2: Apply scalar right-derivative fencing and evaluate at `t + h`.
  have ht_mem : t ∈ Set.Icc t (t + h) := ⟨le_rfl, le_add_of_nonneg_right hh⟩
  have hth_mem : t + h ∈ Set.Icc t (t + h) := ⟨le_add_of_nonneg_right hh, le_rfl⟩
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun τ hτ ↦ (hg τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hg τ (Set.Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ))
    (by simp [g, B]) hB
    (fun τ hτ ↦ by
      have hτ_mem : τ ∈ Set.Icc t (t + h) := Set.Ico_subset_Icc_self hτ
      calc
        ‖v (y t) - v (y τ)‖ ≤ L_V * ‖y t - y τ‖ :=
          hv (y t) (hy_mem t ht_mem) (y τ) (hy_mem τ hτ_mem)
        _ = L_V * ‖y τ - y t‖ := by rw [norm_sub_rev]
        _ ≤ L_V * (M_V * (τ - t)) := mul_le_mul_of_nonneg_left (hchord τ hτ_mem) hL
        _ = L_V * M_V * (τ - t) := by ring)
    hth_mem
  have hg_end : g (t + h) = forwardEulerStep v h (y t) - y (t + h) := by
    simp [g, forwardEulerStep_apply]
  have hB_end : B (t + h) = L_V * M_V / 2 * h ^ 2 := by simp [B]
  rwa [hg_end, hB_end] at hres

/-- Reformulation of `norm_forwardEulerStep_local_error_le_of_hasDerivWithinAt` in terms of
`localTruncationDefect` relative to any reference family `φ` advancing `y t` to `y (t + h)`. -/
theorem norm_localTruncationDefect_forwardEulerStep_le {v : E → E} {φ : ℝ → E → E} {s : Set E}
    {y : ℝ → E} {t h L_V M_V : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L_V) (hφ : φ h (y t) = y (t + h))
    (hy_mem : ∀ τ ∈ Set.Icc t (t + h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc t (t + h), HasDerivWithinAt y (v (y τ)) (Set.Icc t (t + h)) τ)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖localTruncationDefect (forwardEulerStep v) φ h (y t)‖ ≤ L_V * M_V / 2 * h ^ 2 := by
  rw [localTruncationDefect_apply, hφ]
  exact norm_forwardEulerStep_local_error_le_of_hasDerivWithinAt hh hL hy_mem hy_ode hM hv

/-- Subinterval corollary of `norm_forwardEulerStep_local_error_le_of_hasDerivWithinAt` when `y`
remains in `s` and solves `y' = v ∘ y` within an ambient set `I : Set ℝ` containing
`Set.Icc t (t + h)`. -/
theorem norm_forwardEulerStep_local_error_le_of_subset {v : E → E} {s : Set E} {I : Set ℝ}
    {y : ℝ → E} {t h L_V M_V : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L_V) (hsub : Set.Icc t (t + h) ⊆ I)
    (hy_mem : ∀ τ ∈ I, y τ ∈ s)
    (hy_ode : ∀ τ ∈ I, HasDerivWithinAt y (v (y τ)) I τ)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖forwardEulerStep v h (y t) - y (t + h)‖ ≤ L_V * M_V / 2 * h ^ 2 :=
  norm_forwardEulerStep_local_error_le_of_hasDerivWithinAt hh hL
    (fun τ hτ ↦ hy_mem τ (hsub hτ)) (fun τ hτ ↦ (hy_ode τ (hsub hτ)).mono hsub) hM hv

/-- `HasDerivAt` specialization of the sharp second-order local truncation error bound for
`forwardEulerStep` on a subset `s : Set E`. -/
theorem norm_forwardEulerStep_local_error_le_of_hasDerivAt {v : E → E} {s : Set E} {y : ℝ → E}
    {t h L_V M_V : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc t (t + h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc t (t + h), HasDerivAt y (v (y τ)) τ)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖forwardEulerStep v h (y t) - y (t + h)‖ ≤ L_V * M_V / 2 * h ^ 2 :=
  norm_forwardEulerStep_local_error_le_of_hasDerivWithinAt hh hL hy_mem
    (fun τ hτ ↦ (hy_ode τ hτ).hasDerivWithinAt) hM hv

end ForwardEulerLocalError

/-! ### Subset Discrete Grönwall and Atkinson Global Error Bounds -/

section ForwardEulerGlobalError

/-- Universal algebraic identity `Λ * gronwallEnvelope Λ t = exp (Λ * t) - 1`, valid for all
`Λ, t : ℝ` including `Λ = 0`. -/
theorem mul_gronwallEnvelope (Λ t : ℝ) :
    Λ * gronwallEnvelope Λ t = Real.exp (Λ * t) - 1 := by
  by_cases hΛ : Λ = 0
  · simp [hΛ]
  · rw [gronwallEnvelope_of_ne_zero hΛ, mul_div_cancel₀ _ hΛ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subset discrete Grönwall global error bound for `forwardEulerStep` (finite geometric-sum form)
along a solution `y` of `y' = v ∘ y` on `Set.Icc 0 (n * h)` remaining in `s : Set E` whose first
`n` Forward Euler iterates from `y₀` remain in `s`. -/
theorem norm_forwardEulerStep_iterate_sub_le_geom_sum {v : E → E} {s : Set E} {y : ℝ → E}
    {h L_V M_V : ℝ} {n : ℕ} (y₀ : E) (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivWithinAt y (v (y τ)) (Set.Icc 0 (n * h)) τ)
    (hiter_mem : ∀ k < n, (forwardEulerStep v h)^[k] y₀ ∈ s)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖(forwardEulerStep v h)^[n] y₀ - y (n * h)‖ ≤
      (1 + h * L_V) ^ n * ‖y₀ - y 0‖ +
        L_V * M_V / 2 * h ^ 2 * ∑ j ∈ Finset.range n, (1 + h * L_V) ^ j := by
  induction n with
  | zero => simp
  | succ m ih =>
    -- Step 1: Restrict hypotheses to `[0, m * h]` and `[m * h, m * h + h]`.
    have hsub_prev : Set.Icc 0 ((m : ℝ) * h) ⊆ Set.Icc 0 (((m + 1 : ℕ) : ℝ) * h) :=
      fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (by push_cast; linarith)⟩
    have hsub_step :
        Set.Icc ((m : ℝ) * h) ((m : ℝ) * h + h) ⊆ Set.Icc 0 (((m + 1 : ℕ) : ℝ) * h) :=
      fun τ hτ ↦ ⟨(mul_nonneg (Nat.cast_nonneg m) hh).trans hτ.1,
        hτ.2.trans_eq (by push_cast; ring)⟩
    have hm_ih := ih (fun τ hτ ↦ hy_mem τ (hsub_prev hτ))
      (fun τ hτ ↦ (hy_ode τ (hsub_prev hτ)).mono hsub_prev)
      (fun k hk ↦ hiter_mem k (Nat.lt_succ_of_lt hk))
    have hloc : ‖forwardEulerStep v h (y (m * h)) - y (m * h + h)‖ ≤ L_V * M_V / 2 * h ^ 2 :=
      norm_forwardEulerStep_local_error_le_of_subset hh hL hsub_step hy_mem hy_ode hM hv
    have hum_mem : (forwardEulerStep v h)^[m] y₀ ∈ s := hiter_mem m (Nat.lt_succ_self m)
    have hym_mem : y (m * h) ∈ s :=
      hy_mem (m * h) (hsub_prev ⟨mul_nonneg (Nat.cast_nonneg m) hh, le_rfl⟩)
    -- Step 2: Combine subset step stability, local truncation defect, and induction hypothesis.
    have hstab := norm_forwardEulerStep_sub_le_of_mem hh hv hum_mem hym_mem
    have htime : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
    rw [Function.iterate_succ_apply', htime]
    have hsplit : forwardEulerStep v h ((forwardEulerStep v h)^[m] y₀) - y (m * h + h) =
        (forwardEulerStep v h ((forwardEulerStep v h)^[m] y₀) -
          forwardEulerStep v h (y (m * h))) +
        (forwardEulerStep v h (y (m * h)) - y (m * h + h)) := by abel
    calc
      ‖forwardEulerStep v h ((forwardEulerStep v h)^[m] y₀) - y (m * h + h)‖
          ≤ ‖forwardEulerStep v h ((forwardEulerStep v h)^[m] y₀) -
                forwardEulerStep v h (y (m * h))‖ +
              ‖forwardEulerStep v h (y (m * h)) - y (m * h + h)‖ :=
            hsplit ▸ norm_add_le _ _
      _ ≤ (1 + h * L_V) * ‖(forwardEulerStep v h)^[m] y₀ - y (m * h)‖ +
            L_V * M_V / 2 * h ^ 2 := add_le_add hstab hloc
      _ ≤ (1 + h * L_V) * ((1 + h * L_V) ^ m * ‖y₀ - y 0‖ +
            L_V * M_V / 2 * h ^ 2 * ∑ j ∈ Finset.range m, (1 + h * L_V) ^ j) +
          L_V * M_V / 2 * h ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hm_ih (by positivity)) le_rfl
      _ = (1 + h * L_V) ^ (m + 1) * ‖y₀ - y 0‖ +
            L_V * M_V / 2 * h ^ 2 * ∑ j ∈ Finset.range (m + 1), (1 + h * L_V) ^ j := by
            rw [Finset.sum_range_succ']
            simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
            ring

/-- Subset discrete Grönwall global error bound for `forwardEulerStep` in `gronwallEnvelope` form,
valid uniformly for all `0 ≤ L_V` including `L_V = 0`. -/
theorem norm_forwardEulerStep_iterate_sub_le_gronwallEnvelope {v : E → E} {s : Set E}
    {y : ℝ → E} {h L_V M_V : ℝ} {n : ℕ} (y₀ : E) (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivWithinAt y (v (y τ)) (Set.Icc 0 (n * h)) τ)
    (hiter_mem : ∀ k < n, (forwardEulerStep v h)^[k] y₀ ∈ s)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖(forwardEulerStep v h)^[n] y₀ - y (n * h)‖ ≤
      Real.exp (L_V * (n * h)) * ‖y₀ - y 0‖ +
        h * L_V * M_V / 2 * gronwallEnvelope L_V (n * h) := by
  have hgeom := norm_forwardEulerStep_iterate_sub_le_geom_sum y₀ hh hL hy_mem hy_ode
    hiter_mem hM hv
  have hM_nn : 0 ≤ M_V :=
    (norm_nonneg _).trans (hM (y 0) (hy_mem 0 ⟨le_rfl, mul_nonneg (Nat.cast_nonneg n) hh⟩))
  have hpow := PaperLib.NumericalAnalysis.pow_one_add_mul_le_exp hh hL n
  calc
    ‖(forwardEulerStep v h)^[n] y₀ - y (n * h)‖
        ≤ (1 + h * L_V) ^ n * ‖y₀ - y 0‖ +
            (h * L_V * M_V / 2) * (h * ∑ j ∈ Finset.range n, (1 + h * L_V) ^ j) :=
          hgeom.trans_eq (by ring)
    _ ≤ Real.exp (L_V * (n * h)) * ‖y₀ - y 0‖ +
          h * L_V * M_V / 2 * gronwallEnvelope L_V (n * h) :=
      add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        (mul_le_mul_of_nonneg_left
          (PaperLib.NumericalAnalysis.mul_geom_sum_le_gronwallEnvelope hh hL n)
          (by positivity))

/-- Classical Atkinson exponential global error bound for `forwardEulerStep` on subsets, valid for
all `0 ≤ L_V` including `L_V = 0`:
`‖(forwardEulerStep v h)^[n] y₀ - y (n * h)‖ ≤ exp (L_V * (n * h)) * ‖y₀ - y 0‖ +
  h * M_V / 2 * (exp (L_V * (n * h)) - 1)`. -/
theorem norm_forwardEulerStep_iterate_sub_le_exp {v : E → E} {s : Set E} {y : ℝ → E}
    {h L_V M_V : ℝ} {n : ℕ} (y₀ : E) (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivWithinAt y (v (y τ)) (Set.Icc 0 (n * h)) τ)
    (hiter_mem : ∀ k < n, (forwardEulerStep v h)^[k] y₀ ∈ s)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖(forwardEulerStep v h)^[n] y₀ - y (n * h)‖ ≤
      Real.exp (L_V * (n * h)) * ‖y₀ - y 0‖ +
        h * M_V / 2 * (Real.exp (L_V * (n * h)) - 1) := by
  refine (norm_forwardEulerStep_iterate_sub_le_gronwallEnvelope y₀ hh hL hy_mem hy_ode
    hiter_mem hM hv).trans_eq ?_
  rw [← mul_gronwallEnvelope L_V (n * h)]
  ring

/-- Exact-initial-value (`y₀ = y 0`) global error bound for `forwardEulerStep` on subsets, valid
for all `0 ≤ L_V` including `L_V = 0`:
`‖(forwardEulerStep v h)^[n] (y 0) - y (n * h)‖ ≤ h * M_V / 2 * (exp (L_V * (n * h)) - 1)`. -/
theorem norm_forwardEulerStep_iterate_exact_init_sub_le_exp {v : E → E} {s : Set E} {y : ℝ → E}
    {h L_V M_V : ℝ} {n : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivWithinAt y (v (y τ)) (Set.Icc 0 (n * h)) τ)
    (hiter_mem : ∀ k < n, (forwardEulerStep v h)^[k] (y 0) ∈ s)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖(forwardEulerStep v h)^[n] (y 0) - y (n * h)‖ ≤
      h * M_V / 2 * (Real.exp (L_V * (n * h)) - 1) := by
  simpa using norm_forwardEulerStep_iterate_sub_le_exp (y 0) hh hL hy_mem hy_ode hiter_mem hM hv

/-- `HasDerivAt` convenience wrapper for `norm_forwardEulerStep_iterate_sub_le_geom_sum`. -/
theorem norm_forwardEulerStep_iterate_sub_le_geom_sum_of_hasDerivAt {v : E → E} {s : Set E}
    {y : ℝ → E} {h L_V M_V : ℝ} {n : ℕ} (y₀ : E) (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivAt y (v (y τ)) τ)
    (hiter_mem : ∀ k < n, (forwardEulerStep v h)^[k] y₀ ∈ s)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖(forwardEulerStep v h)^[n] y₀ - y (n * h)‖ ≤
      (1 + h * L_V) ^ n * ‖y₀ - y 0‖ +
        L_V * M_V / 2 * h ^ 2 * ∑ j ∈ Finset.range n, (1 + h * L_V) ^ j :=
  norm_forwardEulerStep_iterate_sub_le_geom_sum y₀ hh hL hy_mem
    (fun τ hτ ↦ (hy_ode τ hτ).hasDerivWithinAt) hiter_mem hM hv

/-- `HasDerivAt` convenience wrapper for `norm_forwardEulerStep_iterate_sub_le_gronwallEnvelope`. -/
theorem norm_forwardEulerStep_iterate_sub_le_gronwallEnvelope_of_hasDerivAt {v : E → E} {s : Set E}
    {y : ℝ → E} {h L_V M_V : ℝ} {n : ℕ} (y₀ : E) (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivAt y (v (y τ)) τ)
    (hiter_mem : ∀ k < n, (forwardEulerStep v h)^[k] y₀ ∈ s)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖(forwardEulerStep v h)^[n] y₀ - y (n * h)‖ ≤
      Real.exp (L_V * (n * h)) * ‖y₀ - y 0‖ +
        h * L_V * M_V / 2 * gronwallEnvelope L_V (n * h) :=
  norm_forwardEulerStep_iterate_sub_le_gronwallEnvelope y₀ hh hL hy_mem
    (fun τ hτ ↦ (hy_ode τ hτ).hasDerivWithinAt) hiter_mem hM hv

/-- `HasDerivAt` convenience wrapper for `norm_forwardEulerStep_iterate_sub_le_exp`. -/
theorem norm_forwardEulerStep_iterate_sub_le_exp_of_hasDerivAt {v : E → E} {s : Set E}
    {y : ℝ → E} {h L_V M_V : ℝ} {n : ℕ} (y₀ : E) (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivAt y (v (y τ)) τ)
    (hiter_mem : ∀ k < n, (forwardEulerStep v h)^[k] y₀ ∈ s)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖(forwardEulerStep v h)^[n] y₀ - y (n * h)‖ ≤
      Real.exp (L_V * (n * h)) * ‖y₀ - y 0‖ +
        h * M_V / 2 * (Real.exp (L_V * (n * h)) - 1) :=
  norm_forwardEulerStep_iterate_sub_le_exp y₀ hh hL hy_mem
    (fun τ hτ ↦ (hy_ode τ hτ).hasDerivWithinAt) hiter_mem hM hv

/-- `HasDerivAt` convenience wrapper for `norm_forwardEulerStep_iterate_exact_init_sub_le_exp`. -/
theorem norm_forwardEulerStep_iterate_exact_init_sub_le_exp_of_hasDerivAt {v : E → E} {s : Set E}
    {y : ℝ → E} {h L_V M_V : ℝ} {n : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivAt y (v (y τ)) τ)
    (hiter_mem : ∀ k < n, (forwardEulerStep v h)^[k] (y 0) ∈ s)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖(forwardEulerStep v h)^[n] (y 0) - y (n * h)‖ ≤
      h * M_V / 2 * (Real.exp (L_V * (n * h)) - 1) :=
  norm_forwardEulerStep_iterate_exact_init_sub_le_exp hh hL hy_mem
    (fun τ hτ ↦ (hy_ode τ hτ).hasDerivWithinAt) hiter_mem hM hv

/-- Exponential global error bound on a forward-invariant domain `s : Set E`
(`∀ x ∈ s, forwardEulerStep v h x ∈ s`) for initial state `y₀ ∈ s`. -/
theorem norm_forwardEulerStep_iterate_sub_le_exp_of_mapsTo {v : E → E} {s : Set E} {y : ℝ → E}
    {h L_V M_V : ℝ} {n : ℕ} {y₀ : E} (hy₀ : y₀ ∈ s) (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivWithinAt y (v (y τ)) (Set.Icc 0 (n * h)) τ)
    (hmaps : ∀ x ∈ s, forwardEulerStep v h x ∈ s)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖(forwardEulerStep v h)^[n] y₀ - y (n * h)‖ ≤
      Real.exp (L_V * (n * h)) * ‖y₀ - y 0‖ +
        h * M_V / 2 * (Real.exp (L_V * (n * h)) - 1) :=
  norm_forwardEulerStep_iterate_sub_le_exp y₀ hh hL hy_mem hy_ode
    (fun k _ ↦ (show Set.MapsTo (forwardEulerStep v h) s s from
      fun _ hx ↦ hmaps _ hx).iterate k hy₀) hM hv

/-- Exact-initial-value exponential global error bound on a forward-invariant domain `s : Set E`
(`∀ x ∈ s, forwardEulerStep v h x ∈ s`), discharging `y 0 ∈ s` from `hy_mem`. -/
theorem norm_forwardEulerStep_iterate_exact_init_sub_le_exp_of_mapsTo {v : E → E} {s : Set E}
    {y : ℝ → E} {h L_V M_V : ℝ} {n : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L_V)
    (hy_mem : ∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s)
    (hy_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivWithinAt y (v (y τ)) (Set.Icc 0 (n * h)) τ)
    (hmaps : ∀ x ∈ s, forwardEulerStep v h x ∈ s)
    (hM : ∀ x ∈ s, ‖v x‖ ≤ M_V)
    (hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ L_V * ‖x - z‖) :
    ‖(forwardEulerStep v h)^[n] (y 0) - y (n * h)‖ ≤
      h * M_V / 2 * (Real.exp (L_V * (n * h)) - 1) := by
  have hy0 : y 0 ∈ s := hy_mem 0 ⟨le_rfl, mul_nonneg (Nat.cast_nonneg n) hh⟩
  simpa using norm_forwardEulerStep_iterate_sub_le_exp_of_mapsTo hy0 hh hL hy_mem hy_ode hmaps hM hv

end ForwardEulerGlobalError

/-! ### Asymptotic Constant Sharpness and Subset-Invariance Counterexample -/

section ForwardEulerExamples

/-- Closed-form iterates of `forwardEulerStep id h` on any real vector space `E`:
`(forwardEulerStep id h)^[n] x = (1 + h) ^ n • x`. -/
theorem forwardEulerStep_id_iterate {E : Type*} [AddCommGroup E] [Module ℝ E] (h : ℝ) (n : ℕ)
    (x : E) : (forwardEulerStep id h)^[n] x = (1 + h) ^ n • x := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, forwardEulerStep_apply, id_eq, smul_smul, ← add_smul,
      pow_succ]
    congr 1
    ring

/-- On every nontrivial real normed space `E`, for any `0 < h` and `n : ℕ`, there exists `e₀ ≠ 0`
such that the exponential trajectory `y t = exp t • e₀` of `y' = id ∘ y` on the closed ball of
radius `exp (n * h) * ‖e₀‖` satisfies all subset boundedness, Lipschitz, and iterate-invariance
hypotheses, while `(forwardEulerStep id h)^[1] e₀ ≠ exp h • e₀` with sharp quadratic lower bound
`h ^ 2 / 2 * ‖e₀‖ ≤ ‖(forwardEulerStep id h)^[1] e₀ - exp h • e₀‖`. -/
private theorem forwardEulerStep_linear_exp_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∃ e₀ : E, e₀ ≠ 0 ∧
      let M_V : ℝ := Real.exp (n * h) * ‖e₀‖
      let s : Set E := Metric.closedBall 0 M_V
      let y : ℝ → E := fun t ↦ Real.exp t • e₀
      (∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s) ∧
        (∀ τ : ℝ, HasDerivAt y (id (y τ)) τ) ∧
        (∀ k ≤ n, (forwardEulerStep id h)^[k] e₀ ∈ s) ∧
        (∀ x ∈ s, ‖id x‖ ≤ M_V) ∧
        (∀ x ∈ s, ∀ z ∈ s, ‖id x - id z‖ ≤ 1 * ‖x - z‖) ∧
        (forwardEulerStep id h)^[1] e₀ ≠ Real.exp h • e₀ ∧
        h ^ 2 / 2 * ‖e₀‖ ≤ ‖(forwardEulerStep id h)^[1] e₀ - Real.exp h • e₀‖ ∧
        ‖(forwardEulerStep id h)^[n] e₀ - y (n * h)‖ ≤
          h * M_V / 2 * (Real.exp (1 * (n * h)) - 1) := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  refine ⟨e₀, he₀, ?_⟩
  dsimp only
  -- Step 1: Verify trajectory, ODE, iterate-invariance, bound, and Lipschitz hypotheses.
  let M_V : ℝ := Real.exp (n * h) * ‖e₀‖
  let s : Set E := Metric.closedBall 0 M_V
  let y : ℝ → E := fun t ↦ Real.exp t • e₀
  have hy_mem : ∀ τ ∈ Set.Icc 0 (n * h), y τ ∈ s := fun τ hτ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos τ)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hτ.2) (norm_nonneg e₀)
  have hy_ode : ∀ τ : ℝ, HasDerivAt y (id (y τ)) τ := fun τ ↦ (Real.hasDerivAt_exp τ).smul_const e₀
  have hiter_mem : ∀ k ≤ n, (forwardEulerStep id h)^[k] e₀ ∈ s := fun k hk ↦ by
    rw [forwardEulerStep_id_iterate, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) k)]
    have hpow : (1 + h) ^ k ≤ Real.exp (n * h) := by
      have hk_le := PaperLib.NumericalAnalysis.pow_one_add_mul_le_exp hh.le zero_le_one k
      rw [mul_one, one_mul] at hk_le
      exact hk_le.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le))
    exact mul_le_mul_of_nonneg_right hpow (norm_nonneg e₀)
  have hM : ∀ x ∈ s, ‖id x‖ ≤ M_V := fun x hx ↦ by
    simpa [s, Metric.mem_closedBall, dist_zero_right] using hx
  have hv : ∀ x ∈ s, ∀ z ∈ s, ‖id x - id z‖ ≤ 1 * ‖x - z‖ := fun x _ z _ ↦ by simp
  -- Step 2: Establish the sharp quadratic single-step lower bound and non-equality.
  have hquad_exp : 1 + h + h ^ 2 / 2 ≤ Real.exp h := by
    have hsum := Real.sum_le_exp_of_nonneg hh.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat, pow_zero, pow_one] at hsum
    linarith
  have herr_norm : ‖(forwardEulerStep id h)^[1] e₀ - Real.exp h • e₀‖ =
      (Real.exp h - (1 + h)) * ‖e₀‖ := by
    rw [forwardEulerStep_id_iterate, pow_one, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_neg (by linarith [Real.add_one_lt_exp hh.ne'])]
    ring
  have hne : (forwardEulerStep id h)^[1] e₀ ≠ Real.exp h • e₀ := fun hEq ↦ by
    have hzero : ‖(forwardEulerStep id h)^[1] e₀ - Real.exp h • e₀‖ = 0 := by
      rw [hEq, sub_self, norm_zero]
    rw [herr_norm] at hzero
    have hpos : 0 < (Real.exp h - (1 + h)) * ‖e₀‖ :=
      mul_pos (by linarith [Real.add_one_lt_exp hh.ne']) (norm_pos_iff.mpr he₀)
    linarith
  have hlower : h ^ 2 / 2 * ‖e₀‖ ≤ ‖(forwardEulerStep id h)^[1] e₀ - Real.exp h • e₀‖ := by
    rw [herr_norm]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg e₀)
  -- Step 3: Apply the Atkinson global error theorem to the exact-initial-value trajectory.
  have hglob : ‖(forwardEulerStep id h)^[n] e₀ - y (n * h)‖ ≤
      h * M_V / 2 * (Real.exp (1 * (n * h)) - 1) := by
    have hy0 : e₀ = y 0 := by simp [y]
    nth_rw 1 [hy0]
    exact norm_forwardEulerStep_iterate_exact_init_sub_le_exp_of_hasDerivAt hh.le zero_le_one
      hy_mem (fun τ _ ↦ hy_ode τ) (fun k hk ↦ by rw [← hy0]; exact hiter_mem k hk.le) hM hv
  exact ⟨hy_mem, hy_ode, hiter_mem, hM, hv, hne, hlower, hglob⟩

/-- Concrete `ℝ` counterexample (`v x = x ^ 2` on `s = [-2, 0]`, `y t = -2 / (2 * t + 1)`, `h = 1`,
`L_V = 4`, `M_V = 4`, `n = 6`, and exact initial value `y₀ = y 0 = -2 ∈ s`) showing that omitting
the discrete subset invariance hypothesis `∀ k < n, (forwardEulerStep v h)^[k] y₀ ∈ s` invalidates
the global Forward Euler error bound when `v` is only locally Lipschitz on `s`. -/
theorem forwardEulerStep_sq_subset_invariance_counterexample :
    let v : ℝ → ℝ := fun x ↦ x ^ 2
    let s : Set ℝ := Set.Icc (-2) 0
    let y : ℝ → ℝ := fun t ↦ -2 / (2 * t + 1)
    y 0 ∈ s ∧
      (∀ τ ∈ Set.Icc 0 (6 * (1 : ℝ)), y τ ∈ s) ∧
      (∀ τ ∈ Set.Icc 0 (6 * (1 : ℝ)), HasDerivAt y (v (y τ)) τ) ∧
      (∀ x ∈ s, ‖v x‖ ≤ 4) ∧
      (∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ 4 * ‖x - z‖) ∧
      (forwardEulerStep v 1)^[1] (y 0) ∉ s ∧
      (1 : ℝ) * 4 / 2 * (Real.exp (4 * (6 * 1)) - 1) <
        ‖(forwardEulerStep v 1)^[6] (y 0) - y (6 * 1)‖ := by
  dsimp only
  -- Step 1: Verify trajectory containment, ODE, bound, and Lipschitz constant on `[-2, 0]`.
  let v : ℝ → ℝ := fun x ↦ x ^ 2
  let s : Set ℝ := Set.Icc (-2) 0
  let y : ℝ → ℝ := fun t ↦ -2 / (2 * t + 1)
  have hy0_eq : y 0 = -2 := by norm_num [y]
  have hy0_mem : y 0 ∈ s := by norm_num [s, hy0_eq]
  have hy_mem : ∀ τ ∈ Set.Icc 0 (6 * (1 : ℝ)), y τ ∈ s := fun τ hτ ↦ by
    have hden : 0 < 2 * τ + 1 := by linarith [hτ.1]
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le⟩
    rw [le_div_iff₀ hden]
    linarith [hτ.1]
  have hy_ode : ∀ τ ∈ Set.Icc 0 (6 * (1 : ℝ)), HasDerivAt y (v (y τ)) τ := fun τ hτ ↦ by
    have hden : 2 * τ + 1 ≠ 0 := by linarith [hτ.1]
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 τ := by
      simpa using ((hasDerivAt_id τ).const_mul (2 : ℝ)).add_const 1
    exact ((hlin.inv hden).const_mul (-2 : ℝ)).congr_deriv (by dsimp only [v, y]; field_simp)
  have hM : ∀ x ∈ s, ‖v x‖ ≤ 4 := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    nlinarith [hx.1, hx.2]
  have hv : ∀ x ∈ s, ∀ z ∈ s, ‖v x - v z‖ ≤ 4 * ‖x - z‖ := fun x hx z hz ↦ by
    dsimp only [v]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show x ^ 2 - z ^ 2 = (x + z) * (x - z) by ring,
      abs_mul]
    have hsum : |x + z| ≤ 4 := abs_le.mpr ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg (x - z))
  -- Step 2: Check escape at step 1 and compute the 6-step iterate.
  have hnot_mem : (forwardEulerStep v 1)^[1] (y 0) ∉ s := by
    rw [Function.iterate_one, hy0_eq, forwardEulerStep_apply]
    norm_num [v, s]
  have hiter6 : (forwardEulerStep v 1)^[6] (y 0) = 10650056950806 := by
    rw [hy0_eq]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, forwardEulerStep_apply,
      one_smul, v]
    norm_num
  -- Step 3: Upper-bound `exp 24` via `exp 1 ≤ 27 / 8` and confirm the bound fails at `n = 6`.
  have hexp1 : Real.exp 1 ≤ 27 / 8 := by
    have h13 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
      linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
    have hcube : (8 / 27 : ℝ) ≤ Real.exp (-1) := calc
      (8 / 27 : ℝ) = (2 / 3 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp (-1 / 3)) ^ 3 := pow_le_pow_left₀ (by norm_num) h13 3
      _ = Real.exp (-1) := by rw [← Real.exp_natCast_mul]; norm_num
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)] at hcube
    exact hcube.trans_eq (by norm_num)
  have hexp24 : Real.exp (4 * (6 * 1)) ≤ (27 / 8 : ℝ) ^ 24 := calc
    Real.exp (4 * (6 * 1)) = Real.exp ((24 : ℕ) * 1) := by norm_num
    _ = (Real.exp 1) ^ 24 := Real.exp_natCast_mul 24 1
    _ ≤ (27 / 8 : ℝ) ^ 24 := pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1 24
  have hblowup : (1 : ℝ) * 4 / 2 * (Real.exp (4 * (6 * 1)) - 1) <
      ‖(forwardEulerStep v 1)^[6] (y 0) - y (6 * 1)‖ := by
    rw [hiter6, Real.norm_eq_abs]
    have hy6 : y (6 * 1) = -2 / 13 := by norm_num [y]
    rw [hy6]
    have habs : |(10650056950806 : ℝ) - (-2 / 13)| = 10650056950806 + 2 / 13 := by
      rw [abs_of_pos (by norm_num)]
      ring
    rw [habs]
    calc
      (1 : ℝ) * 4 / 2 * (Real.exp (4 * (6 * 1)) - 1)
          ≤ (1 : ℝ) * 4 / 2 * ((27 / 8 : ℝ) ^ 24 - 1) := by gcongr
      _ < 10650056950806 + 2 / 13 := by norm_num
  exact ⟨hy0_mem, hy_mem, hy_ode, hM, hv, hnot_mem, hblowup⟩

end ForwardEulerExamples

end NumericalAnalysis
