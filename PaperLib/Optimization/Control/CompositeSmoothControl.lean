/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.StateTriggered
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Composite Smooth Control and Hyperbolic Tangent Smoothing

Reusable optimization and control theory, proved unconditionally under standard Lean axioms, for
hyperbolic tangent smoothing (HTS) of piecewise-smooth switching laws, box-constrained saturation
clamps, multi-mode state-triggered control blends, and smooth temporal window indicators.

## Main definitions

- `PaperLib.Optimization.htsActivation`, `PaperLib.Optimization.htsStep`: hyperbolic tangent
  smoothing activation and Heaviside step functions approximating `1_{g < 0}` and `1_{s > 0}`.
- `PaperLib.Optimization.cscClamp`: three-mode composite smooth saturation clamp approximating the
  Euclidean interval projection `Set.projIcc l u hlu.le`.
- `PaperLib.Optimization.compositeControl`, `PaperLib.Optimization.normalizedCompositeControl`:
  multi-mode composite smooth control and normalized convex-combination blending over finite
  dependent constraint families.
- `PaperLib.Optimization.htsWindow`: smooth time-window / box-constraint indicator on `[a, b]`.

## Main results

- `PaperLib.Optimization.htsStep_neg`, `PaperLib.Optimization.htsActivation_neg`,
  `PaperLib.Optimization.htsStep_add_htsActivation`, `PaperLib.Optimization.htsActivation_pos`,
  `PaperLib.Optimization.htsActivation_lt_one`, `PaperLib.Optimization.htsActivation_mem_Ioo`,
  `PaperLib.Optimization.htsStep_mem_Ioo`,
  `PaperLib.Optimization.htsActivation_eq_inv_one_add_exp`,
  `PaperLib.Optimization.htsStep_eq_inv_one_add_exp`,
  `PaperLib.Optimization.strictAnti_htsActivation`, `PaperLib.Optimization.strictMono_htsStep`,
  `PaperLib.Optimization.half_lt_htsStep_iff`, `PaperLib.Optimization.htsStep_lt_half_iff`,
  `PaperLib.Optimization.hasDerivAt_htsStep`, `PaperLib.Optimization.hasDerivAt_htsActivation`,
  `PaperLib.Optimization.contDiff_htsActivation`, `PaperLib.Optimization.contDiff_htsStep`,
  `PaperLib.Optimization.lipschitzWith_htsStep`,
  `PaperLib.Optimization.lipschitzWith_htsActivation`,
  `PaperLib.Optimization.one_sub_htsActivation_le`, `PaperLib.Optimization.htsActivation_le_exp`,
  `PaperLib.Optimization.one_sub_htsStep_le`, `PaperLib.Optimization.htsStep_le_exp`,
  `PaperLib.Optimization.htsActivation_mul_one_sub_le_exp`,
  `PaperLib.Optimization.abs_htsActivation_sub_step_le`,
  `PaperLib.Optimization.tendsto_htsActivation_nhdsGT_zero`,
  `PaperLib.Optimization.tendsto_htsStep_nhdsGT_zero`: algebraic identities, logistic exponential
  forms, strict `(0, 1)` bounds, strict monotonicity, exact derivatives, $C^\infty$ smoothness,
  global `(2 * ρ)⁻¹`-Lipschitz bounds, exponential tail and overlap bounds, and `ρ → 0⁺`
  pointwise limits for `htsActivation` and `htsStep`.
- `PaperLib.Optimization.cscClamp_weights_sum`, `PaperLib.Optimization.cscClamp_sub_id`,
  `PaperLib.Optimization.contDiff_cscClamp`, `PaperLib.Optimization.abs_cscClamp_sub_projIcc_le`,
  `PaperLib.Optimization.exists_pos_abs_cscClamp_sub_projIcc_le`,
  `PaperLib.Optimization.tendstoUniformly_cscClamp`, `PaperLib.Optimization.cscClamp_degenerate_eq`,
  `PaperLib.Optimization.not_tendsto_cscClamp_degenerate`: exact weight-sum and deviation
  identities, $C^\infty$ regularity, quantitative global uniform $O(\rho)$ convergence to
  `Set.projIcc`, and degenerate-interval sharpness.
- `PaperLib.Optimization.prod_htsActivation_eq_cscSigmoid`,
  `PaperLib.Optimization.compositeControl_eq_sum_cscSigmoid`,
  `PaperLib.Optimization.cscClamp_eq_compositeControl`,
  `PaperLib.Optimization.contDiff_compositeControl`,
  `PaperLib.Optimization.tendsto_compositeControl_nhdsGT_zero`,
  `PaperLib.Optimization.normalizedCompositeControl_mem_convexHull`,
  `PaperLib.Optimization.contDiff_normalizedCompositeControl`,
  `PaperLib.Optimization.tendsto_normalizedCompositeControl_nhdsGT_zero`: equivalence with
  `Optimization.cscSigmoid`, clamp recovery, smoothness, convex-hull invariance, and `ρ → 0⁺`
  channel selection.
- `PaperLib.Optimization.htsWindow_neg`, `PaperLib.Optimization.htsWindow_pos`,
  `PaperLib.Optimization.htsWindow_lt_one`, `PaperLib.Optimization.contDiff_htsWindow`,
  `PaperLib.Optimization.one_sub_htsWindow_le`,
  `PaperLib.Optimization.one_sub_htsWindow_le_two_mul`,
  `PaperLib.Optimization.htsWindow_le_exp_max`,
  `PaperLib.Optimization.tendsto_htsWindow_nhdsGT_zero`,
  `PaperLib.Optimization.htsWindow_degenerate_eq`: strict `(0, 1)` bounds, reflection symmetry,
  $C^\infty$ regularity, exponential interior/exterior bounds, pointwise convergence, and
  coincident-endpoint degeneracy.

## References

- J. T. Betts, *Practical Methods for Optimal Control and Estimation Using Nonlinear Programming*,
  2nd ed., SIAM, 2010, `doi:10.1137/1.9780898718577`.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
- A. Miele, M. W. Weeks, and M. Ciarcià, *Optimal Trajectories for Spacecraft Rendezvous*,
  J. Optim. Theory Appl. (2007), `doi:10.1007/s10957-007-9166-4`.
- S. Kameswaran and L. T. Biegler, *Convergence rates for direct transcription of optimal control
  problems using collocation at Radau points*, Comput. Optim. Appl. (2007),
  `doi:10.1007/s10589-007-9098-9`.
* Ehsan Taheri, John L. Junkins, Ilya Kolmanovsky, Anouck Girard, *A Novel Approach for Optimal
  Trajectory Design with Multiple Operation Modes of Propulsion System, Part 1*,
  arXiv:1910.09109 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Metric Set
open Optimization
open scoped Topology

namespace PaperLib.Optimization

/-! ### 1. Hyperbolic tangent smoothing (HTS) activation and step functions -/

section HTSActivationAndStep

/-- Hyperbolic tangent smoothing (HTS) constraint-activation function
`σ_act(g, ρ) = (1 / 2) * (1 - tanh (g / ρ))`, smoothly approximating `1_{g < 0}` (with midpoint
`1 / 2` at `g = 0` or `ρ = 0`) as `ρ → 0⁺`. -/
@[expose]
noncomputable def htsActivation (g ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.tanh (g / ρ))

/-- Definitional unfolding of `PaperLib.Optimization.htsActivation`. -/
lemma htsActivation_def (g ρ : ℝ) :
    htsActivation g ρ = (1 / 2 : ℝ) * (1 - Real.tanh (g / ρ)) := rfl

/-- Hyperbolic tangent smoothing (HTS) Heaviside step function
`σ_step(s, ρ) = (1 / 2) * (1 + tanh (s / ρ))`, smoothly approximating `1_{s > 0}` (with midpoint
`1 / 2` at `s = 0` or `ρ = 0`) as `ρ → 0⁺`. -/
@[expose]
noncomputable def htsStep (s ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.tanh (s / ρ))

/-- Definitional unfolding of `PaperLib.Optimization.htsStep`. -/
lemma htsStep_def (s ρ : ℝ) :
    htsStep s ρ = (1 / 2 : ℝ) * (1 + Real.tanh (s / ρ)) := rfl

/-- Reflection symmetry `htsStep (-s) ρ = htsActivation s ρ`. -/
@[simp, grind =]
theorem htsStep_neg (s ρ : ℝ) : htsStep (-s) ρ = htsActivation s ρ := by
  rw [htsStep_def, htsActivation_def, neg_div, Real.tanh_neg]
  ring

/-- Reflection symmetry `htsActivation (-g) ρ = htsStep g ρ`. -/
@[simp, grind =]
theorem htsActivation_neg (g ρ : ℝ) : htsActivation (-g) ρ = htsStep g ρ := by
  rw [← htsStep_neg, neg_neg]

/-- Partition-of-unity identity `htsStep x ρ + htsActivation x ρ = 1`. -/
@[simp, grind =]
theorem htsStep_add_htsActivation (x ρ : ℝ) :
    htsStep x ρ + htsActivation x ρ = 1 := by
  rw [htsStep_def, htsActivation_def]
  ring

/-- Partition-of-unity identity `htsActivation x ρ + htsStep x ρ = 1`. -/
@[simp, grind =]
theorem htsActivation_add_htsStep (x ρ : ℝ) :
    htsActivation x ρ + htsStep x ρ = 1 := by
  rw [add_comm, htsStep_add_htsActivation]

/-- Complement identity `1 - htsActivation g ρ = htsStep g ρ`. -/
theorem one_sub_htsActivation (g ρ : ℝ) :
    1 - htsActivation g ρ = htsStep g ρ := by
  linarith [htsStep_add_htsActivation g ρ]

/-- Complement identity `1 - htsStep s ρ = htsActivation s ρ`. -/
theorem one_sub_htsStep (s ρ : ℝ) :
    1 - htsStep s ρ = htsActivation s ρ := by
  linarith [htsStep_add_htsActivation s ρ]

/-- Midpoint evaluation of `htsActivation` at `g = 0`. -/
@[simp, grind =]
theorem htsActivation_zero_left (ρ : ℝ) : htsActivation 0 ρ = 1 / 2 := by
  rw [htsActivation_def, zero_div, Real.tanh_zero]
  ring

/-- Midpoint evaluation of `htsStep` at `s = 0`. -/
@[simp, grind =]
theorem htsStep_zero_left (ρ : ℝ) : htsStep 0 ρ = 1 / 2 := by
  rw [htsStep_def, zero_div, Real.tanh_zero]
  ring

/-- Degenerate evaluation of `htsActivation` at `ρ = 0`. -/
@[simp, grind =]
theorem htsActivation_zero_right (g : ℝ) : htsActivation g 0 = 1 / 2 := by
  rw [htsActivation_def, div_zero, Real.tanh_zero]
  ring

/-- Degenerate evaluation of `htsStep` at `ρ = 0`. -/
@[simp, grind =]
theorem htsStep_zero_right (s : ℝ) : htsStep s 0 = 1 / 2 := by
  rw [htsStep_def, div_zero, Real.tanh_zero]
  ring

/-- Strict positivity `0 < htsActivation g ρ` for all `g, ρ : ℝ`. -/
theorem htsActivation_pos (g ρ : ℝ) : 0 < htsActivation g ρ := by
  rw [htsActivation_def]
  linarith [Real.tanh_lt_one (g / ρ)]

/-- Strict upper bound `htsActivation g ρ < 1` for all `g, ρ : ℝ`. -/
theorem htsActivation_lt_one (g ρ : ℝ) : htsActivation g ρ < 1 := by
  rw [htsActivation_def]
  linarith [Real.neg_one_lt_tanh (g / ρ)]

/-- Strict positivity `0 < htsStep s ρ` for all `s, ρ : ℝ`. -/
theorem htsStep_pos (s ρ : ℝ) : 0 < htsStep s ρ := by
  rw [← htsActivation_neg]
  exact htsActivation_pos (-s) ρ

/-- Strict upper bound `htsStep s ρ < 1` for all `s, ρ : ℝ`. -/
theorem htsStep_lt_one (s ρ : ℝ) : htsStep s ρ < 1 := by
  rw [← htsActivation_neg]
  exact htsActivation_lt_one (-s) ρ

/-- Open unit-interval membership `htsActivation g ρ ∈ Set.Ioo 0 1` for all `g, ρ : ℝ`. -/
theorem htsActivation_mem_Ioo (g ρ : ℝ) : htsActivation g ρ ∈ Ioo (0 : ℝ) 1 :=
  ⟨htsActivation_pos g ρ, htsActivation_lt_one g ρ⟩

/-- Open unit-interval membership `htsStep s ρ ∈ Set.Ioo 0 1` for all `s, ρ : ℝ`. -/
theorem htsStep_mem_Ioo (s ρ : ℝ) : htsStep s ρ ∈ Ioo (0 : ℝ) 1 :=
  ⟨htsStep_pos s ρ, htsStep_lt_one s ρ⟩

/-- Logistic exponential representation of `htsStep` for `ρ ≠ 0`:
`htsStep s ρ = (1 + Real.exp (-2 * s / ρ))⁻¹`. -/
theorem htsStep_eq_inv_one_add_exp (s : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    htsStep s ρ = (1 + Real.exp (-2 * s / ρ))⁻¹ := by
  rw [htsStep_def, Real.tanh_eq]
  have h1 : 0 < Real.exp (s / ρ) + Real.exp (-(s / ρ)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hexp : Real.exp (s / ρ) * Real.exp (-2 * s / ρ) = Real.exp (-(s / ρ)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hρ]
    ring
  have hne1 : Real.exp (s / ρ) + Real.exp (-(s / ρ)) ≠ 0 := h1.ne'
  have hmul :
      (1 / 2 : ℝ) * (1 + (Real.exp (s / ρ) - Real.exp (-(s / ρ))) /
          (Real.exp (s / ρ) + Real.exp (-(s / ρ)))) *
        (1 + Real.exp (-2 * s / ρ)) = 1 := by
    have hnum :
        1 + (Real.exp (s / ρ) - Real.exp (-(s / ρ))) /
          (Real.exp (s / ρ) + Real.exp (-(s / ρ))) =
        2 * Real.exp (s / ρ) / (Real.exp (s / ρ) + Real.exp (-(s / ρ))) := by
      field_simp [hne1]
      ring
    rw [hnum, one_div_mul_eq_div, div_div, mul_comm (Real.exp (s / ρ) + Real.exp (-(s / ρ))) 2,
      mul_div_mul_left _ _ two_ne_zero, div_mul_eq_mul_div, div_eq_one_iff_eq hne1]
    linarith [hexp]
  exact eq_inv_of_mul_eq_one_left hmul

/-- Logistic exponential representation of `htsActivation` for `ρ ≠ 0`:
`htsActivation g ρ = (1 + Real.exp (2 * g / ρ))⁻¹`. -/
theorem htsActivation_eq_inv_one_add_exp (g : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    htsActivation g ρ = (1 + Real.exp (2 * g / ρ))⁻¹ := by
  rw [← htsStep_neg, htsStep_eq_inv_one_add_exp (-g) hρ,
    show -2 * -g / ρ = 2 * g / ρ by ring]

/-- For `0 < ρ`, `g ↦ htsActivation g ρ` is strictly antitone on `ℝ`. -/
theorem strictAnti_htsActivation {ρ : ℝ} (hρ : 0 < ρ) :
    StrictAnti (fun g ↦ htsActivation g ρ) := by
  intro g₁ g₂ hg
  dsimp only
  rw [htsActivation_def, htsActivation_def]
  have htanh : Real.tanh (g₁ / ρ) < Real.tanh (g₂ / ρ) :=
    Real.tanh_strictMono (div_lt_div_of_pos_right hg hρ)
  linarith

/-- For `0 < ρ`, `s ↦ htsStep s ρ` is strictly monotone on `ℝ`. -/
theorem strictMono_htsStep {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMono (fun s ↦ htsStep s ρ) := by
  intro s₁ s₂ hs
  dsimp only
  rw [← htsActivation_neg, ← htsActivation_neg]
  exact strictAnti_htsActivation hρ (neg_lt_neg hs)

/-- Sign characterization: for `0 < ρ`, `1 / 2 < htsStep s ρ ↔ 0 < s`. -/
theorem half_lt_htsStep_iff (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    1 / 2 < htsStep s ρ ↔ 0 < s := by
  rw [← htsStep_zero_left ρ]
  exact (strictMono_htsStep hρ).lt_iff_lt

/-- Sign characterization: for `0 < ρ`, `htsStep s ρ < 1 / 2 ↔ s < 0`. -/
theorem htsStep_lt_half_iff (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    htsStep s ρ < 1 / 2 ↔ s < 0 := by
  rw [← htsStep_zero_left ρ]
  exact (strictMono_htsStep hρ).lt_iff_lt

private lemma hasDerivAt_real_tanh (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x ^ 2)⁻¹) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_ne
  have hfun : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  have hid : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have := Real.cosh_sq_sub_sinh_sq x
    nlinarith
  rw [hid, one_div]

/-- Exact derivative of `s ↦ htsStep s ρ` for `ρ ≠ 0`. -/
theorem hasDerivAt_htsStep (s : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun t ↦ htsStep t ρ) ((2 * ρ * Real.cosh (s / ρ) ^ 2)⁻¹) s := by
  have hlin : HasDerivAt (fun t ↦ t / ρ) ρ⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const ρ⁻¹
  have htanh : HasDerivAt (fun t ↦ Real.tanh (t / ρ))
      ((Real.cosh (s / ρ) ^ 2)⁻¹ * ρ⁻¹) s := by
    have hcomp := (hasDerivAt_real_tanh (s / ρ)).comp s hlin
    simpa [Function.comp_def] using hcomp
  have hstep : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * (1 + Real.tanh (t / ρ)))
      ((1 / 2 : ℝ) * ((Real.cosh (s / ρ) ^ 2)⁻¹ * ρ⁻¹)) s :=
    ((hasDerivAt_const s (1 : ℝ)).add htanh).const_mul (1 / 2) |>.congr_deriv (by ring)
  have hfun : (fun t ↦ (1 / 2 : ℝ) * (1 + Real.tanh (t / ρ))) = fun t ↦ htsStep t ρ := rfl
  rw [hfun] at hstep
  refine hstep.congr_deriv ?_
  have hc : Real.cosh (s / ρ) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hρ, hc]

/-- Exact derivative of `g ↦ htsActivation g ρ` for `ρ ≠ 0`. -/
theorem hasDerivAt_htsActivation (g : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun t ↦ htsActivation t ρ) (-((2 * ρ * Real.cosh (g / ρ) ^ 2)⁻¹)) g := by
  have h1 : HasDerivAt (fun t ↦ 1 - htsStep t ρ)
      (0 - (2 * ρ * Real.cosh (g / ρ) ^ 2)⁻¹) g :=
    (hasDerivAt_const g (1 : ℝ)).sub (hasDerivAt_htsStep g hρ)
  have hfun : (fun t ↦ 1 - htsStep t ρ) = fun t ↦ htsActivation t ρ := by
    funext t
    exact one_sub_htsStep t ρ
  rw [hfun] at h1
  exact h1.congr_deriv (by ring)

/-- Smoothness (`ContDiff ℝ n`) of `g ↦ htsActivation g ρ` for any order `n : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_htsActivation {n : WithTop ℕ∞} (ρ : ℝ) :
    ContDiff ℝ n (fun g ↦ htsActivation g ρ) := by
  simp_rw [htsActivation_def]
  exact contDiff_const.mul (contDiff_const.sub (Real.contDiff_tanh.comp (contDiff_id.div_const ρ)))

/-- Smoothness (`ContDiff ℝ n`) of `s ↦ htsStep s ρ` for any order `n : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_htsStep {n : WithTop ℕ∞} (ρ : ℝ) :
    ContDiff ℝ n (fun s ↦ htsStep s ρ) := by
  simp_rw [htsStep_def]
  exact contDiff_const.mul (contDiff_const.add (Real.contDiff_tanh.comp (contDiff_id.div_const ρ)))

private lemma one_le_cosh_sq (x : ℝ) : 1 ≤ Real.cosh x ^ 2 := by
  rw [Real.cosh_sq']
  linarith [sq_nonneg (Real.sinh x)]

/-- Global Lipschitz bound for `s ↦ htsStep s ρ` with constant `(2 * ρ)⁻¹` for `0 < ρ`. -/
theorem lipschitzWith_htsStep {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (1 / (2 * ρ)).toNNReal (fun s ↦ htsStep s ρ) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun s ↦ (hasDerivAt_htsStep s hρ.ne').differentiableAt) fun s ↦ ?_
  rw [(hasDerivAt_htsStep s hρ.ne').deriv]
  have h2ρ : 0 < 2 * ρ := by positivity
  have hc : 1 ≤ Real.cosh (s / ρ) ^ 2 := one_le_cosh_sq (s / ρ)
  have hden : 2 * ρ ≤ 2 * ρ * Real.cosh (s / ρ) ^ 2 := by nlinarith
  have hpos : 0 < (2 * ρ * Real.cosh (s / ρ) ^ 2)⁻¹ := by positivity
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hpos,
    Real.coe_toNNReal _ (by positivity), one_div]
  exact inv_anti₀ h2ρ hden

/-- Global Lipschitz bound for `g ↦ htsActivation g ρ` with constant `(2 * ρ)⁻¹` for `0 < ρ`. -/
theorem lipschitzWith_htsActivation {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (1 / (2 * ρ)).toNNReal (fun g ↦ htsActivation g ρ) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun g ↦ (hasDerivAt_htsActivation g hρ.ne').differentiableAt) fun g ↦ ?_
  rw [(hasDerivAt_htsActivation g hρ.ne').deriv]
  have h2ρ : 0 < 2 * ρ := by positivity
  have hc : 1 ≤ Real.cosh (g / ρ) ^ 2 := one_le_cosh_sq (g / ρ)
  have hden : 2 * ρ ≤ 2 * ρ * Real.cosh (g / ρ) ^ 2 := by nlinarith
  have hpos : 0 < (2 * ρ * Real.cosh (g / ρ) ^ 2)⁻¹ := by positivity
  rw [← NNReal.coe_le_coe, coe_nnNorm, norm_neg, Real.norm_eq_abs, abs_of_pos hpos,
    Real.coe_toNNReal _ (by positivity), one_div]
  exact inv_anti₀ h2ρ hden

/-- Exponential tail bound for `1 - htsActivation g ρ`:
`1 - htsActivation g ρ ≤ Real.exp (2 * g / ρ)` for all `g, ρ : ℝ`. -/
theorem one_sub_htsActivation_le (g ρ : ℝ) :
    1 - htsActivation g ρ ≤ Real.exp (2 * g / ρ) := by
  rw [htsActivation_def]
  have hle : 1 + Real.tanh (g / ρ) ≤ 2 * Real.exp (2 * (g / ρ)) :=
    Real.one_add_tanh_le (g / ρ)
  rw [mul_div_assoc'] at hle
  linarith

/-- Exponential tail bound for `htsActivation g ρ`:
`htsActivation g ρ ≤ Real.exp (-2 * g / ρ)` for all `g, ρ : ℝ`. -/
theorem htsActivation_le_exp (g ρ : ℝ) :
    htsActivation g ρ ≤ Real.exp (-2 * g / ρ) := by
  rw [htsActivation_def]
  have hle : 1 - Real.tanh (g / ρ) ≤ 2 * Real.exp (-(2 * (g / ρ))) :=
    Real.one_sub_tanh_le (g / ρ)
  rw [show -(2 * (g / ρ)) = -2 * g / ρ by ring] at hle
  linarith

/-- Exponential tail bound for `1 - htsStep s ρ`:
`1 - htsStep s ρ ≤ Real.exp (-2 * s / ρ)` for all `s, ρ : ℝ`. -/
theorem one_sub_htsStep_le (s ρ : ℝ) :
    1 - htsStep s ρ ≤ Real.exp (-2 * s / ρ) := by
  rw [one_sub_htsStep]
  exact htsActivation_le_exp s ρ

/-- Exponential tail bound for `htsStep s ρ`:
`htsStep s ρ ≤ Real.exp (2 * s / ρ)` for all `s, ρ : ℝ`. -/
theorem htsStep_le_exp (s ρ : ℝ) :
    htsStep s ρ ≤ Real.exp (2 * s / ρ) := by
  rw [← one_sub_htsActivation]
  exact one_sub_htsActivation_le s ρ

/-- Uniform-in-`x` AM-GM overlap bound: for `0 < ρ` and `b < a`, every `x : ℝ` satisfies
`htsActivation (a - x) ρ * (1 - htsActivation (b - x) ρ) ≤ Real.exp (-2 * (a - b) / ρ)`. -/
theorem htsActivation_mul_one_sub_le_exp {a b ρ : ℝ} (hρ : 0 < ρ) (hab : b < a) (x : ℝ) :
    htsActivation (a - x) ρ * (1 - htsActivation (b - x) ρ) ≤ Real.exp (-2 * (a - b) / ρ) := by
  have h1 : htsActivation (a - x) ρ = (1 + Real.exp (2 * (a - x) / ρ))⁻¹ :=
    htsActivation_eq_inv_one_add_exp (a - x) hρ.ne'
  have h2 : 1 - htsActivation (b - x) ρ = (1 + Real.exp (-2 * (b - x) / ρ))⁻¹ := by
    rw [one_sub_htsActivation, htsStep_eq_inv_one_add_exp (b - x) hρ.ne']
  rw [h1, h2]
  have hE1 : 0 < Real.exp (2 * (a - x) / ρ) := Real.exp_pos _
  have hE2 : 0 < Real.exp (-2 * (b - x) / ρ) := Real.exp_pos _
  have hprod : Real.exp (2 * (a - x) / ρ) * Real.exp (-2 * (b - x) / ρ) =
      Real.exp (2 * (a - b) / ρ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hgap : 1 < Real.exp (2 * (a - b) / ρ) :=
    Real.one_lt_exp_iff.mpr (div_pos (by linarith) hρ)
  have hden : Real.exp (2 * (a - b) / ρ) ≤
      (1 + Real.exp (2 * (a - x) / ρ)) * (1 + Real.exp (-2 * (b - x) / ρ)) := by
    nlinarith [hprod]
  calc (1 + Real.exp (2 * (a - x) / ρ))⁻¹ * (1 + Real.exp (-2 * (b - x) / ρ))⁻¹
      = ((1 + Real.exp (2 * (a - x) / ρ)) * (1 + Real.exp (-2 * (b - x) / ρ)))⁻¹ :=
        (mul_inv _ _).symm
    _ ≤ (Real.exp (2 * (a - b) / ρ))⁻¹ := inv_anti₀ (lt_trans zero_lt_one hgap) hden
    _ = Real.exp (-2 * (a - b) / ρ) := by
        rw [← Real.exp_neg]
        congr 1
        ring

/-- Unified exponential approximation bound for `htsActivation g ρ` relative to the midpoint
step function `1_{g < 0}` (`1` for `g < 0`, `1 / 2` for `g = 0`, `0` for `0 < g`). -/
theorem abs_htsActivation_sub_step_le (g ρ : ℝ) :
    |htsActivation g ρ - (if g < 0 then 1 else if g = 0 then 1 / 2 else 0)| ≤
      Real.exp (-2 * |g| / ρ) := by
  split_ifs with hg0 hg1
  · rw [abs_of_neg (sub_neg.mpr (htsActivation_lt_one g ρ)), abs_of_neg hg0, neg_sub]
    have h := one_sub_htsActivation_le g ρ
    rwa [show 2 * g / ρ = -2 * -g / ρ by ring] at h
  · subst hg1
    simp
  · have hgpos : 0 < g := lt_of_le_of_ne (not_lt.mp hg0) (Ne.symm hg1)
    rw [sub_zero, abs_of_pos (htsActivation_pos g ρ), abs_of_pos hgpos]
    exact htsActivation_le_exp g ρ

private lemma tendsto_exp_neg_two_mul_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ ↦ Real.exp (-2 * c / ρ)) (𝓝[>] 0) (𝓝 0) := by
  have hneg : -2 * c < 0 := by linarith
  have hdiv : Tendsto (fun ρ : ℝ ↦ (-2 * c) * ρ⁻¹) (𝓝[>] 0) atBot :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hneg
  simpa only [Function.comp_def, div_eq_mul_inv] using Real.tendsto_exp_atBot.comp hdiv

/-- Pointwise convergence of `htsActivation g ρ` as `ρ → 0⁺` to the midpoint indicator
`if g < 0 then 1 else if g = 0 then 1 / 2 else 0`. -/
theorem tendsto_htsActivation_nhdsGT_zero (g : ℝ) :
    Tendsto (fun ρ ↦ htsActivation g ρ) (𝓝[>] 0)
      (𝓝 (if g < 0 then 1 else if g = 0 then 1 / 2 else 0)) := by
  by_cases hg0 : g = 0
  · subst hg0
    simp
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun ρ ↦ norm_nonneg _)
      (Eventually.of_forall fun ρ ↦ abs_htsActivation_sub_step_le g ρ)
      (tendsto_exp_neg_two_mul_div_nhdsGT_zero (abs_pos.mpr hg0))

/-- Pointwise limit `htsActivation g ρ → 1` as `ρ → 0⁺` when `g < 0`. -/
theorem tendsto_htsActivation_nhdsGT_zero_of_neg {g : ℝ} (hg : g < 0) :
    Tendsto (fun ρ ↦ htsActivation g ρ) (𝓝[>] 0) (𝓝 1) := by
  simpa [hg] using tendsto_htsActivation_nhdsGT_zero g

/-- Pointwise limit `htsActivation g ρ → 0` as `ρ → 0⁺` when `0 < g`. -/
theorem tendsto_htsActivation_nhdsGT_zero_of_pos {g : ℝ} (hg : 0 < g) :
    Tendsto (fun ρ ↦ htsActivation g ρ) (𝓝[>] 0) (𝓝 0) := by
  simpa [not_lt.mpr hg.le, hg.ne'] using tendsto_htsActivation_nhdsGT_zero g

/-- Pointwise convergence of `htsStep s ρ` as `ρ → 0⁺` to the midpoint Heaviside function
`if 0 < s then 1 else if s = 0 then 1 / 2 else 0`. -/
theorem tendsto_htsStep_nhdsGT_zero (s : ℝ) :
    Tendsto (fun ρ ↦ htsStep s ρ) (𝓝[>] 0)
      (𝓝 (if 0 < s then 1 else if s = 0 then 1 / 2 else 0)) := by
  have h := tendsto_htsActivation_nhdsGT_zero (-s)
  simp_rw [htsActivation_neg] at h
  have htarget :
      (if -s < 0 then (1 : ℝ) else if -s = 0 then 1 / 2 else 0) =
        if 0 < s then 1 else if s = 0 then 1 / 2 else 0 := by
    simp [neg_eq_zero]
  rwa [htarget] at h

/-- Pointwise limit `htsStep s ρ → 1` as `ρ → 0⁺` when `0 < s`. -/
theorem tendsto_htsStep_nhdsGT_zero_of_pos {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ρ ↦ htsStep s ρ) (𝓝[>] 0) (𝓝 1) := by
  simpa [hs] using tendsto_htsStep_nhdsGT_zero s

/-- Pointwise limit `htsStep s ρ → 0` as `ρ → 0⁺` when `s < 0`. -/
theorem tendsto_htsStep_nhdsGT_zero_of_neg {s : ℝ} (hs : s < 0) :
    Tendsto (fun ρ ↦ htsStep s ρ) (𝓝[>] 0) (𝓝 0) := by
  simpa [not_lt.mpr hs.le, hs.ne] using tendsto_htsStep_nhdsGT_zero s

end HTSActivationAndStep

/-! ### 2. Three-mode composite smooth clamp and uniform convergence -/

section CompositeSmoothClamp

/-- Three-mode composite smooth saturation clamp
`cscClamp l u x ρ = σ_act(x - l, ρ) * l + σ_act(l - x, ρ) * σ_act(x - u, ρ) * x +`
`σ_act(u - x, ρ) * u`, smoothly approximating the Euclidean interval projection
`Set.projIcc l u hlu.le x` when `l < u` and `ρ → 0⁺`. -/
@[expose]
noncomputable def cscClamp (l u x ρ : ℝ) : ℝ :=
  htsActivation (x - l) ρ * l +
    (htsActivation (l - x) ρ * htsActivation (x - u) ρ) * x +
    htsActivation (u - x) ρ * u

/-- Definitional unfolding of `PaperLib.Optimization.cscClamp`. -/
lemma cscClamp_def (l u x ρ : ℝ) :
    cscClamp l u x ρ =
      htsActivation (x - l) ρ * l +
        (htsActivation (l - x) ρ * htsActivation (x - u) ρ) * x +
        htsActivation (u - x) ρ * u := rfl

/-- Degenerate evaluation of `cscClamp` at `ρ = 0`. -/
@[simp, grind =]
theorem cscClamp_zero_right (l u x : ℝ) :
    cscClamp l u x 0 = (1 / 2 : ℝ) * l + (1 / 4 : ℝ) * x + (1 / 2 : ℝ) * u := by
  rw [cscClamp_def, htsActivation_zero_right, htsActivation_zero_right,
    htsActivation_zero_right, htsActivation_zero_right]
  ring

private lemma cscClamp_eq_weights (l u x ρ : ℝ) :
    cscClamp l u x ρ =
      htsActivation (x - l) ρ * l +
        ((1 - htsActivation (x - l) ρ) * (1 - htsActivation (u - x) ρ)) * x +
        htsActivation (u - x) ρ * u := by
  rw [cscClamp_def, ← neg_sub x l, htsActivation_neg, ← one_sub_htsActivation,
    ← neg_sub u x, htsActivation_neg, ← one_sub_htsActivation]

/-- Exact weight-sum identity for `cscClamp`: `w₁ + w₂ + w₃ = 1 + w₁ * w₃`. -/
theorem cscClamp_weights_sum (l u x ρ : ℝ) :
    htsActivation (x - l) ρ + htsActivation (l - x) ρ * htsActivation (x - u) ρ +
        htsActivation (u - x) ρ =
      1 + htsActivation (x - l) ρ * htsActivation (u - x) ρ := by
  rw [← neg_sub x l, htsActivation_neg, ← one_sub_htsActivation,
    ← neg_sub u x, htsActivation_neg, ← one_sub_htsActivation]
  ring

/-- Exact deviation identity `cscClamp l u x ρ - x = w₁ * (l - x) + w₃ * (u - x) + w₁ * w₃ * x`.
-/
theorem cscClamp_sub_id (l u x ρ : ℝ) :
    cscClamp l u x ρ - x =
      htsActivation (x - l) ρ * (l - x) + htsActivation (u - x) ρ * (u - x) +
        htsActivation (x - l) ρ * htsActivation (u - x) ρ * x := by
  rw [cscClamp_eq_weights]
  ring

private lemma cscClamp_sub_left (l u x ρ : ℝ) :
    cscClamp l u x ρ - l =
      (1 - htsActivation (x - l) ρ) * (x - l) + htsActivation (u - x) ρ * (u - x) +
        htsActivation (x - l) ρ * htsActivation (u - x) ρ * x := by
  rw [cscClamp_eq_weights]
  ring

private lemma cscClamp_sub_right (l u x ρ : ℝ) :
    cscClamp l u x ρ - u =
      htsActivation (x - l) ρ * (l - x) + (1 - htsActivation (u - x) ρ) * (x - u) +
        htsActivation (x - l) ρ * htsActivation (u - x) ρ * x := by
  rw [cscClamp_eq_weights]
  ring

/-- Smoothness (`ContDiff ℝ n`) of `x ↦ cscClamp l u x ρ` on `ℝ` for every `l, u, ρ : ℝ`. -/
@[fun_prop]
theorem contDiff_cscClamp {n : WithTop ℕ∞} (l u ρ : ℝ) :
    ContDiff ℝ n (fun x ↦ cscClamp l u x ρ) := by
  simp_rw [cscClamp_def]
  have h1 : ContDiff ℝ n (fun x ↦ htsActivation (x - l) ρ) :=
    (contDiff_htsActivation ρ).comp (contDiff_id.sub contDiff_const)
  have h2a : ContDiff ℝ n (fun x ↦ htsActivation (l - x) ρ) :=
    (contDiff_htsActivation ρ).comp (contDiff_const.sub contDiff_id)
  have h2b : ContDiff ℝ n (fun x ↦ htsActivation (x - u) ρ) :=
    (contDiff_htsActivation ρ).comp (contDiff_id.sub contDiff_const)
  have h3 : ContDiff ℝ n (fun x ↦ htsActivation (u - x) ρ) :=
    (contDiff_htsActivation ρ).comp (contDiff_const.sub contDiff_id)
  exact ((h1.mul contDiff_const).add ((h2a.mul h2b).mul contDiff_id)).add
    (h3.mul contDiff_const)

private lemma mul_exp_neg_le_inv_exp_one (y : ℝ) :
    y * Real.exp (-y) ≤ (Real.exp 1)⁻¹ := by
  have h : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
  have hexp : Real.exp (y - 1) = Real.exp y * (Real.exp 1)⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  calc
    y * Real.exp (-y) ≤ (Real.exp y * (Real.exp 1)⁻¹) * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right (h.trans_eq hexp) (Real.exp_pos _).le
    _ = (Real.exp y * Real.exp (-y)) * (Real.exp 1)⁻¹ := by ring
    _ = (Real.exp 1)⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma mul_exp_neg_two_mul_div_le (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    a * Real.exp (-2 * a / ρ) ≤ ρ / (2 * Real.exp 1) := by
  have h := mul_le_mul_of_nonneg_left (mul_exp_neg_le_inv_exp_one (2 * a / ρ))
    (by positivity : 0 ≤ ρ / 2)
  have h1 : (ρ / 2) * ((2 * a / ρ) * Real.exp (-(2 * a / ρ))) =
      a * Real.exp (-2 * a / ρ) := by
    have hne : ρ ≠ 0 := hρ.ne'
    rw [show -(2 * a / ρ) = -2 * a / ρ by ring]
    field_simp
  have h2 : (ρ / 2) * (Real.exp 1)⁻¹ = ρ / (2 * Real.exp 1) := by ring
  linarith

private lemma const_mul_exp_neg_two_mul_div_le {c d ρ : ℝ}
    (hc : 0 ≤ c) (hd : 0 < d) (hρ : 0 < ρ) :
    c * Real.exp (-2 * d / ρ) ≤ (c / d) * (ρ / (2 * Real.exp 1)) := by
  have hexp : Real.exp (-2 * d / ρ) ≤ (1 / d) * (ρ / (2 * Real.exp 1)) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hd, mul_comm]
    exact mul_exp_neg_two_mul_div_le d hρ
  calc
    c * Real.exp (-2 * d / ρ) ≤ c * ((1 / d) * (ρ / (2 * Real.exp 1))) :=
      mul_le_mul_of_nonneg_left hexp hc
    _ = (c / d) * (ρ / (2 * Real.exp 1)) := by ring

private lemma htsActivation_mul_le {g ρ : ℝ} (hg : 0 ≤ g) (hρ : 0 < ρ) :
    htsActivation g ρ * g ≤ ρ / (2 * Real.exp 1) := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (htsActivation_le_exp g ρ) hg).trans
    (mul_exp_neg_two_mul_div_le g hρ)

private lemma one_sub_htsActivation_mul_neg_le {g ρ : ℝ} (hg : g ≤ 0) (hρ : 0 < ρ) :
    (1 - htsActivation g ρ) * (-g) ≤ ρ / (2 * Real.exp 1) := by
  rw [mul_comm]
  have h1 := mul_le_mul_of_nonneg_left (one_sub_htsActivation_le g ρ) (neg_nonneg.mpr hg)
  rw [show 2 * g / ρ = -2 * (-g) / ρ by ring] at h1
  exact h1.trans (mul_exp_neg_two_mul_div_le (-g) hρ)

private lemma abs_htsActivation_mul_of_nonneg {g c ρ : ℝ}
    (hg : 0 ≤ g) (hc : |c| = g) (hρ : 0 < ρ) :
    |htsActivation g ρ * c| ≤ ρ / (2 * Real.exp 1) := by
  rw [abs_mul, abs_of_nonneg (htsActivation_pos g ρ).le, hc]
  exact htsActivation_mul_le hg hρ

private lemma abs_one_sub_htsActivation_mul_of_nonpos {g ρ : ℝ}
    (hg : g ≤ 0) (hρ : 0 < ρ) :
    |(1 - htsActivation g ρ) * g| ≤ ρ / (2 * Real.exp 1) := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (htsActivation_lt_one g ρ).le),
    abs_of_nonpos hg]
  exact one_sub_htsActivation_mul_neg_le hg hρ

private lemma abs_prod_htsActivation_mul_const_le {a b x l u ρ : ℝ}
    (hprod : htsActivation a ρ * htsActivation b ρ ≤ Real.exp (-2 * (u - l) / ρ))
    (hx : |x| ≤ |l| + |u|) (hul : 0 < u - l) (hρ : 0 < ρ) :
    |htsActivation a ρ * htsActivation b ρ * x| ≤
      ((|l| + |u|) / (u - l)) * (ρ / (2 * Real.exp 1)) := by
  rw [abs_mul, abs_mul, abs_of_nonneg (htsActivation_pos _ _).le,
    abs_of_nonneg (htsActivation_pos _ _).le]
  calc
    htsActivation a ρ * htsActivation b ρ * |x|
        ≤ Real.exp (-2 * (u - l) / ρ) * (|l| + |u|) :=
          mul_le_mul hprod hx (abs_nonneg x) (Real.exp_pos _).le
    _ = (|l| + |u|) * Real.exp (-2 * (u - l) / ρ) := mul_comm _ _
    _ ≤ ((|l| + |u|) / (u - l)) * (ρ / (2 * Real.exp 1)) :=
          const_mul_exp_neg_two_mul_div_le (by positivity) hul hρ

/-- **Quantitative global uniform $O(\rho)$ convergence of `cscClamp` to `Set.projIcc`.**
For any nondegenerate interval `l < u`, every `x : ℝ`, and every `ρ > 0`,
`|cscClamp l u x ρ - (Set.projIcc l u hlu.le x : ℝ)| ≤`
`((4 + (|l| + |u|) / (u - l)) / (2 * Real.exp 1)) * ρ`. -/
theorem abs_cscClamp_sub_projIcc_le {l u : ℝ} (hlu : l < u) (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    |cscClamp l u x ρ - (Set.projIcc l u hlu.le x : ℝ)| ≤
      ((4 + (|l| + |u|) / (u - l)) / (2 * Real.exp 1)) * ρ := by
  set E : ℝ := ρ / (2 * Real.exp 1)
  have hE : 0 < E := by positivity
  have hul : 0 < u - l := sub_pos.mpr hlu
  rw [show ((4 + (|l| + |u|) / (u - l)) / (2 * Real.exp 1)) * ρ =
      (4 + (|l| + |u|) / (u - l)) * E by dsimp only [E]; ring]
  set w₁ : ℝ := htsActivation (x - l) ρ
  set w₃ : ℝ := htsActivation (u - x) ρ
  have hw₁0 : 0 ≤ w₁ := (htsActivation_pos _ _).le
  have hw₁1 : w₁ ≤ 1 := (htsActivation_lt_one _ _).le
  have hw₃0 : 0 ≤ w₃ := (htsActivation_pos _ _).le
  have hw₃1 : w₃ ≤ 1 := (htsActivation_lt_one _ _).le
  rcases lt_or_ge x l with hxl | hxl
  · -- Step 1: Left exterior regime `x < l` (`projIcc x = l`).
    rw [Set.projIcc_of_le_left hlu.le hxl.le]
    have hdev : cscClamp l u x ρ - l =
        (1 - w₁) * (x - l) + w₃ * (u - x) + w₁ * w₃ * (x - l) + w₁ * w₃ * l := by
      rw [cscClamp_sub_left]; ring
    rw [hdev]
    have ht1 : |(1 - w₁) * (x - l)| ≤ E :=
      abs_one_sub_htsActivation_mul_of_nonpos (sub_nonpos.mpr hxl.le) hρ
    have ht2 : |w₃ * (u - x)| ≤ E :=
      abs_htsActivation_mul_of_nonneg (by linarith) (abs_of_nonneg (by linarith)) hρ
    have ht3 : |w₁ * w₃ * (x - l)| ≤ E := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw₁0, abs_of_nonneg hw₃0,
        abs_of_nonpos (sub_nonpos.mpr hxl.le), neg_sub]
      have hle : w₁ * w₃ * (l - x) ≤ 1 * w₃ * (u - x) := by gcongr
      exact hle.trans (by simpa [w₃] using htsActivation_mul_le (by linarith : 0 ≤ u - x) hρ)
    have hw13 : w₁ * w₃ ≤ Real.exp (-2 * (u - l) / ρ) :=
      calc w₁ * w₃ ≤ 1 * w₃ := mul_le_mul_of_nonneg_right hw₁1 hw₃0
        _ = w₃ := one_mul _
        _ ≤ Real.exp (-2 * (u - x) / ρ) := htsActivation_le_exp (u - x) ρ
        _ ≤ Real.exp (-2 * (u - l) / ρ) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hρ.le)
    have ht4 : |w₁ * w₃ * l| ≤ ((|l| + |u|) / (u - l)) * E :=
      abs_prod_htsActivation_mul_const_le hw13
        (le_add_of_nonneg_right (abs_nonneg u)) hul hρ
    have htri := abs_add_le ((1 - w₁) * (x - l) + w₃ * (u - x) + w₁ * w₃ * (x - l)) (w₁ * w₃ * l)
    have htri2 := abs_add_le ((1 - w₁) * (x - l) + w₃ * (u - x)) (w₁ * w₃ * (x - l))
    have htri3 := abs_add_le ((1 - w₁) * (x - l)) (w₃ * (u - x))
    linarith
  · rcases le_or_gt x u with hxu | hxu
    · -- Step 2: Interior regime `l ≤ x ≤ u` (`projIcc x = x`).
      rw [Set.projIcc_of_mem hlu.le ⟨hxl, hxu⟩, cscClamp_sub_id]
      change |w₁ * (l - x) + w₃ * (u - x) + w₁ * w₃ * x| ≤ _
      have ht1 : |w₁ * (l - x)| ≤ E :=
        abs_htsActivation_mul_of_nonneg (sub_nonneg.mpr hxl)
          (by rw [abs_of_nonpos (sub_nonpos.mpr hxl), neg_sub]) hρ
      have ht2 : |w₃ * (u - x)| ≤ E :=
        abs_htsActivation_mul_of_nonneg (sub_nonneg.mpr hxu)
          (abs_of_nonneg (sub_nonneg.mpr hxu)) hρ
      have hw13 : w₁ * w₃ ≤ Real.exp (-2 * (u - l) / ρ) := by
        have hprod := mul_le_mul (htsActivation_le_exp (x - l) ρ)
          (htsActivation_le_exp (u - x) ρ) hw₃0 (Real.exp_pos _).le
        rwa [← Real.exp_add,
          show -2 * (x - l) / ρ + -2 * (u - x) / ρ = -2 * (u - l) / ρ by ring] at hprod
      have hxabs : |x| ≤ |l| + |u| :=
        abs_le.mpr ⟨by linarith [neg_abs_le l, abs_nonneg u],
          by linarith [le_abs_self u, abs_nonneg l]⟩
      have ht3 : |w₁ * w₃ * x| ≤ ((|l| + |u|) / (u - l)) * E :=
        abs_prod_htsActivation_mul_const_le hw13 hxabs hul hρ
      have htri := abs_add_le (w₁ * (l - x) + w₃ * (u - x)) (w₁ * w₃ * x)
      have htri2 := abs_add_le (w₁ * (l - x)) (w₃ * (u - x))
      linarith
    · -- Step 3: Right exterior regime `u < x` (`projIcc x = u`).
      rw [Set.projIcc_of_right_le hlu.le hxu.le]
      have hdev : cscClamp l u x ρ - u =
          w₁ * (l - x) + (1 - w₃) * (x - u) + w₁ * w₃ * (x - u) + w₁ * w₃ * u := by
        rw [cscClamp_sub_right]; ring
      rw [hdev]
      have ht1 : |w₁ * (l - x)| ≤ E :=
        abs_htsActivation_mul_of_nonneg (by linarith) (by rw [abs_of_nonpos (by linarith), neg_sub])
          hρ
      have ht2 : |(1 - w₃) * (x - u)| ≤ E := by
        rw [show (1 - w₃) * (x - u) = -((1 - w₃) * (u - x)) by ring, abs_neg]
        exact abs_one_sub_htsActivation_mul_of_nonpos (sub_nonpos.mpr hxu.le) hρ
      have ht3 : |w₁ * w₃ * (x - u)| ≤ E := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw₁0, abs_of_nonneg hw₃0,
          abs_of_nonneg (sub_nonneg.mpr hxu.le)]
        have hle : w₁ * w₃ * (x - u) ≤ w₁ * 1 * (x - l) := by gcongr
        exact hle.trans (by simpa [w₁] using htsActivation_mul_le (by linarith : 0 ≤ x - l) hρ)
      have hw13 : w₁ * w₃ ≤ Real.exp (-2 * (u - l) / ρ) :=
        calc w₁ * w₃ ≤ w₁ * 1 := mul_le_mul_of_nonneg_left hw₃1 hw₁0
          _ = w₁ := mul_one _
          _ ≤ Real.exp (-2 * (x - l) / ρ) := htsActivation_le_exp (x - l) ρ
          _ ≤ Real.exp (-2 * (u - l) / ρ) :=
              Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hρ.le)
      have ht4 : |w₁ * w₃ * u| ≤ ((|l| + |u|) / (u - l)) * E :=
        abs_prod_htsActivation_mul_const_le hw13
          (le_add_of_nonneg_left (abs_nonneg l)) hul hρ
      have htri := abs_add_le (w₁ * (l - x) + (1 - w₃) * (x - u) + w₁ * w₃ * (x - u)) (w₁ * w₃ * u)
      have htri2 := abs_add_le (w₁ * (l - x) + (1 - w₃) * (x - u)) (w₁ * w₃ * (x - u))
      have htri3 := abs_add_le (w₁ * (l - x)) ((1 - w₃) * (x - u))
      linarith

/-- Existential form of the global uniform `O(ρ)` error bound for `cscClamp`: for `l < u`,
there exists a uniform constant `C > 0` independent of `x` and `ρ` with
`|cscClamp l u x ρ - (Set.projIcc l u hlu.le x : ℝ)| ≤ C * ρ` for all `x : ℝ` and `ρ > 0`. -/
theorem exists_pos_abs_cscClamp_sub_projIcc_le {l u : ℝ} (hlu : l < u) :
    ∃ C > 0, ∀ x : ℝ, ∀ {ρ : ℝ}, 0 < ρ →
      |cscClamp l u x ρ - (Set.projIcc l u hlu.le x : ℝ)| ≤ C * ρ :=
  ⟨(4 + (|l| + |u|) / (u - l)) / (2 * Real.exp 1), by positivity,
    fun x _ hρ ↦ abs_cscClamp_sub_projIcc_le hlu x hρ⟩

/-- **Global uniform convergence of `cscClamp` to `Set.projIcc` on `ℝ` as `ρ → 0⁺`.** -/
theorem tendstoUniformly_cscClamp {l u : ℝ} (hlu : l < u) :
    TendstoUniformly (fun ρ x ↦ cscClamp l u x ρ)
      (fun x ↦ (Set.projIcc l u hlu.le x : ℝ)) (𝓝[>] 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_pos_abs_cscClamp_sub_projIcc_le hlu
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hmem : Set.Ioo (0 : ℝ) (ε / C) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hε hC)))
  filter_upwards [hmem] with ρ hρ x
  rw [Real.dist_eq, abs_sub_comm]
  have hlt : C * ρ < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hρ.2
  exact (hbound x hρ.1).trans_lt hlt

/-- Degenerate-interval sharpness witness: at `l = u = 1` and `x = 1`, `cscClamp 1 1 1 ρ = 5 / 4`
for every `ρ : ℝ`, showing `l < u` is sharp for convergence to `Set.projIcc 1 1 le_rfl 1 = 1`. -/
theorem cscClamp_degenerate_eq (ρ : ℝ) : cscClamp 1 1 1 ρ = 5 / 4 := by
  rw [cscClamp_def, sub_self, htsActivation_zero_left]
  ring

/-- Non-convergence of `cscClamp 1 1 1 ρ` to `Set.projIcc 1 1 le_rfl 1 = 1` as `ρ → 0⁺`. -/
theorem not_tendsto_cscClamp_degenerate :
    ¬ Tendsto (fun ρ ↦ cscClamp 1 1 1 ρ) (𝓝[>] 0)
      (𝓝 (Set.projIcc (1 : ℝ) 1 le_rfl 1 : ℝ)) := by
  simp_rw [cscClamp_degenerate_eq]
  rw [Set.projIcc_of_mem le_rfl ⟨le_rfl, le_rfl⟩]
  dsimp only
  intro h
  have hne : (1 : ℝ) ≠ 5 / 4 := by norm_num
  exact hne (tendsto_nhds_unique h (tendsto_const_nhds (x := (5 / 4 : ℝ))))

end CompositeSmoothClamp

/-! ### 3. Multi-mode composite smooth control and normalized convex blending -/

section MultiModeCompositeControl

/-- Multi-mode composite smooth control over a finite channel index set `ι`, where each channel
`i : ι` has finite constraint index set `κ i`, control value `u i`, and constraint guards
`g i : κ i → ℝ`: `∑ i, (∏ j, htsActivation (g i j) ρ) * u i`. -/
@[expose]
noncomputable def compositeControl {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] (u : ι → ℝ) (g : (i : ι) → κ i → ℝ) (ρ : ℝ) : ℝ :=
  ∑ i : ι, (∏ j : κ i, htsActivation (g i j) ρ) * u i

/-- Definitional unfolding of `PaperLib.Optimization.compositeControl`. -/
lemma compositeControl_def {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] (u : ι → ℝ) (g : (i : ι) → κ i → ℝ) (ρ : ℝ) :
    compositeControl κ u g ρ = ∑ i : ι, (∏ j : κ i, htsActivation (g i j) ρ) * u i := rfl

/-- Degenerate evaluation of `compositeControl` at `ρ = 0`. -/
@[simp, grind =]
theorem compositeControl_zero_right {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] (u : ι → ℝ) (g : (i : ι) → κ i → ℝ) :
    compositeControl κ u g 0 = ∑ i : ι, (2 : ℝ)⁻¹ ^ Fintype.card (κ i) * u i := by
  rw [compositeControl_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [htsActivation_zero_right]

/-- Bridge between finite products of `htsActivation` and `Optimization.cscSigmoid`:
`∏ j, htsActivation (g j) ρ = cscSigmoid g ρ⁻¹` for all `g : ι → ℝ` and `ρ : ℝ`. -/
theorem prod_htsActivation_eq_cscSigmoid {ι : Type*} [Fintype ι] (g : ι → ℝ) (ρ : ℝ) :
    (∏ j : ι, htsActivation (g j) ρ) = cscSigmoid g ρ⁻¹ := by
  rw [cscSigmoid_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [htsActivation_def, show g j / ρ = ρ⁻¹ * g j by ring]

/-- Representation of `compositeControl` via `Optimization.cscSigmoid`. -/
theorem compositeControl_eq_sum_cscSigmoid {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] (u : ι → ℝ) (g : (i : ι) → κ i → ℝ) (ρ : ℝ) :
    compositeControl κ u g ρ = ∑ i : ι, cscSigmoid (g i) ρ⁻¹ * u i := by
  rw [compositeControl_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prod_htsActivation_eq_cscSigmoid (g i) ρ]

/-- Recovery of `cscClamp l u x ρ` as a 3-channel instance of `compositeControl` over `Fin 3`. -/
theorem cscClamp_eq_compositeControl (l u x ρ : ℝ) :
    cscClamp l u x ρ =
      compositeControl (fun i : Fin 3 ↦ Fin (if i = 1 then 2 else 1)) ![l, x, u]
        (fun i : Fin 3 ↦
          match i with
          | ⟨0, _⟩ => fun _ ↦ x - l
          | ⟨1, _⟩ => ![l - x, x - u]
          | ⟨2, _⟩ => fun _ ↦ u - x)
        ρ := by
  rw [cscClamp_def, compositeControl_def, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change htsActivation (x - l) ρ * l +
      (htsActivation (l - x) ρ * htsActivation (x - u) ρ) * x +
      htsActivation (u - x) ρ * u =
    (∏ _ : Fin 1, htsActivation (x - l) ρ) * l +
      (∏ x_1 : Fin 2, htsActivation (![l - x, x - u] x_1) ρ) * x +
      (∏ _ : Fin 1, htsActivation (u - x) ρ) * u
  rw [Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_one]
  rfl

private lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {ι : Type*} {f : ι → E → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, ContDiff ℝ n (fun x ↦ f i x)) :
    ContDiff ℝ n (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | insert i s hi IH =>
    simp only [hi, Finset.prod_insert, not_false_eq_true]
    exact (h i (Finset.mem_insert_self i s)).mul
      (IH fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Smoothness (`ContDiff ℝ n`) of `x ↦ compositeControl κ (fun i ↦ u i x) (fun i j ↦ g i j x) ρ`
when every `u i` and `g i j` is `ContDiff ℝ n`. -/
@[fun_prop]
theorem contDiff_compositeControl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {u : ι → E → ℝ} {g : (i : ι) → κ i → E → ℝ}
    (hu : ∀ i, ContDiff ℝ n (u i)) (hg : ∀ i j, ContDiff ℝ n (g i j)) (ρ : ℝ) :
    ContDiff ℝ n (fun x ↦ compositeControl κ (fun i ↦ u i x) (fun i j ↦ g i j x) ρ) := by
  simp_rw [compositeControl_def]
  refine ContDiff.sum fun i _ ↦ ?_
  refine (contDiff_finset_prod fun j _ ↦ ?_).mul (hu i)
  exact (contDiff_htsActivation ρ).comp (hg i j)

/-- **Pointwise channel-selection limit of `compositeControl` as `ρ → 0⁺`.**
If channel `i₀` is strictly active (`∀ j, g i₀ j < 0`) and every other channel `i ≠ i₀` has at
least one strictly violated constraint (`∃ j, 0 < g i j`), then
`compositeControl κ u g ρ → u i₀` as `ρ → 0⁺`. -/
theorem tendsto_compositeControl_nhdsGT_zero {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] (u : ι → ℝ) (g : (i : ι) → κ i → ℝ) {i₀ : ι}
    (hactive : ∀ j : κ i₀, g i₀ j < 0) (hinactive : ∀ i : ι, i ≠ i₀ → ∃ j : κ i, 0 < g i j) :
    Tendsto (fun ρ ↦ compositeControl κ u g ρ) (𝓝[>] 0) (𝓝 (u i₀)) := by
  classical
  simp_rw [compositeControl_eq_sum_cscSigmoid]
  have hsum : (∑ i : ι, (if i = i₀ then u i₀ else 0)) = u i₀ := by
    simp
  rw [← hsum]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    split_ifs with h_eq
    · have hlim : Tendsto (fun ρ : ℝ ↦ cscSigmoid (g i) ρ⁻¹) (𝓝[>] 0) (𝓝 1) :=
        (tendsto_cscSigmoid_atTop_one_of_neg hactive).comp tendsto_inv_nhdsGT_zero
      simpa using hlim.mul_const (u i)
    · exact absurd rfl h_eq
  · split_ifs
    have hlim : Tendsto (fun ρ : ℝ ↦ cscSigmoid (g i) ρ⁻¹) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_cscSigmoid_atTop_zero_of_pos (hinactive i hi)).comp tendsto_inv_nhdsGT_zero
    simpa using hlim.mul_const (u i)

/-- Normalized convex-combination composite smooth control over a finite channel index set `ι`
with values in a real vector space `E`, using `Optimization.normalizedSigmoidWeight`. -/
@[expose]
noncomputable def normalizedCompositeControl {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ι → E) (g : (i : ι) → κ i → ℝ) (ρ : ℝ) : E :=
  ∑ i : ι, normalizedSigmoidWeight (fun m ↦ ∏ j : κ m, htsActivation (g m j) ρ) i • u i

/-- Definitional unfolding of `PaperLib.Optimization.normalizedCompositeControl`. -/
lemma normalizedCompositeControl_def {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ι → E) (g : (i : ι) → κ i → ℝ) (ρ : ℝ) :
    normalizedCompositeControl κ u g ρ =
      ∑ i : ι, normalizedSigmoidWeight (fun m ↦ ∏ j : κ m, htsActivation (g m j) ρ) i • u i :=
  rfl

/-- Representation of `normalizedCompositeControl` via `Optimization.cscSigmoid`. -/
theorem normalizedCompositeControl_eq_sum_cscSigmoid {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ι → E) (g : (i : ι) → κ i → ℝ) (ρ : ℝ) :
    normalizedCompositeControl κ u g ρ =
      ∑ i : ι, normalizedSigmoidWeight (fun m ↦ cscSigmoid (g m) ρ⁻¹) i • u i := by
  rw [normalizedCompositeControl_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw : (fun m ↦ ∏ j : κ m, htsActivation (g m j) ρ) = fun m ↦ cscSigmoid (g m) ρ⁻¹ :=
    funext fun m ↦ prod_htsActivation_eq_cscSigmoid (g m) ρ
  rw [hw]

/-- Scalar quotient identity relating `normalizedCompositeControl` and `compositeControl`. -/
theorem normalizedCompositeControl_real_eq_div {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] (u : ι → ℝ) (g : (i : ι) → κ i → ℝ) (ρ : ℝ) :
    normalizedCompositeControl κ u g ρ =
      compositeControl κ u g ρ / ∑ m : ι, ∏ j : κ m, htsActivation (g m j) ρ := by
  rw [normalizedCompositeControl_def, compositeControl_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normalizedSigmoidWeight_apply, smul_eq_mul, div_mul_eq_mul_div]

/-- For any nonempty channel index set `ι`, `normalizedCompositeControl κ u g ρ` always lies in
`convexHull ℝ (Set.range u)`. -/
theorem normalizedCompositeControl_mem_convexHull {ι : Type*} [Fintype ι] [Nonempty ι]
    (κ : ι → Type*) [∀ i, Fintype (κ i)] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ι → E) (g : (i : ι) → κ i → ℝ) (ρ : ℝ) :
    normalizedCompositeControl κ u g ρ ∈ convexHull ℝ (Set.range u) := by
  rw [normalizedCompositeControl_def]
  refine sum_normalizedSigmoidWeight_smul_mem_convexHull (fun m ↦ ?_) ?_ u
  · exact Finset.prod_nonneg fun j _ ↦ (htsActivation_pos (g m j) ρ).le
  · exact (Finset.sum_pos
      (fun m _ ↦ Finset.prod_pos fun j _ ↦ htsActivation_pos (g m j) ρ)
      Finset.univ_nonempty).ne'

/-- Smoothness (`ContDiff ℝ n`) of
`x ↦ normalizedCompositeControl κ (fun i ↦ u i x) (fun i j ↦ g i j x) ρ`
when `ι` is nonempty and `u` and `g` are `ContDiff ℝ n`. -/
@[fun_prop]
theorem contDiff_normalizedCompositeControl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {ι : Type*} [Fintype ι]
    [Nonempty ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {u : ι → E → F} {g : (i : ι) → κ i → E → ℝ}
    (hu : ∀ i, ContDiff ℝ n (u i)) (hg : ∀ i j, ContDiff ℝ n (g i j)) (ρ : ℝ) :
    ContDiff ℝ n
      (fun x ↦ normalizedCompositeControl κ (fun i ↦ u i x) (fun i j ↦ g i j x) ρ) := by
  simp_rw [normalizedCompositeControl_def, normalizedSigmoidWeight_apply]
  have hw : ∀ i, ContDiff ℝ n (fun x ↦ ∏ j : κ i, htsActivation (g i j x) ρ) := fun i ↦
    contDiff_finset_prod fun j _ ↦ (contDiff_htsActivation ρ).comp (hg i j)
  have hden : ContDiff ℝ n (fun x ↦ ∑ m : ι, ∏ j : κ m, htsActivation (g m j x) ρ) :=
    ContDiff.sum fun m _ ↦ hw m
  have hden_ne : ∀ x, (∑ m : ι, ∏ j : κ m, htsActivation (g m j x) ρ) ≠ 0 := fun x ↦
    (Finset.sum_pos
      (fun m _ ↦ Finset.prod_pos fun j _ ↦ htsActivation_pos (g m j x) ρ)
      Finset.univ_nonempty).ne'
  refine ContDiff.sum fun i _ ↦ ?_
  exact ((hw i).div hden hden_ne).smul (hu i)

/-- **Pointwise channel-selection limit of `normalizedCompositeControl` as `ρ → 0⁺`.** -/
theorem tendsto_normalizedCompositeControl_nhdsGT_zero {ι : Type*} [Fintype ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ι → E) (g : (i : ι) → κ i → ℝ) {i₀ : ι}
    (hactive : ∀ j : κ i₀, g i₀ j < 0) (hinactive : ∀ i : ι, i ≠ i₀ → ∃ j : κ i, 0 < g i j) :
    Tendsto (fun ρ ↦ normalizedCompositeControl κ u g ρ) (𝓝[>] 0) (𝓝 (u i₀)) := by
  classical
  simp_rw [normalizedCompositeControl_eq_sum_cscSigmoid]
  have hchan : ∀ i : ι,
      Tendsto (fun ρ : ℝ ↦ cscSigmoid (g i) ρ⁻¹) (𝓝[>] 0)
        (𝓝 (if i = i₀ then (1 : ℝ) else 0)) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      split_ifs with h_eq
      · exact (tendsto_cscSigmoid_atTop_one_of_neg hactive).comp tendsto_inv_nhdsGT_zero
      · exact absurd rfl h_eq
    · split_ifs
      exact (tendsto_cscSigmoid_atTop_zero_of_pos (hinactive i hi)).comp tendsto_inv_nhdsGT_zero
  have hden : Tendsto (fun ρ : ℝ ↦ ∑ m : ι, cscSigmoid (g m) ρ⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h1 : (∑ m : ι, (if m = i₀ then (1 : ℝ) else 0)) = 1 := by simp
    rw [← h1]
    exact tendsto_finsetSum Finset.univ fun m _ ↦ hchan m
  have hsum : (∑ i : ι, (if i = i₀ then (1 : ℝ) else 0) • u i) = u i₀ := by
    simp
  rw [← hsum]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  simp_rw [normalizedSigmoidWeight_apply]
  have hwt : Tendsto
      (fun ρ : ℝ ↦ cscSigmoid (g i) ρ⁻¹ / ∑ m : ι, cscSigmoid (g m) ρ⁻¹)
      (𝓝[>] 0) (𝓝 ((if i = i₀ then (1 : ℝ) else 0) / 1)) :=
    (hchan i).div hden one_ne_zero
  rw [div_one] at hwt
  exact hwt.smul_const (u i)

end MultiModeCompositeControl

/-! ### 4. Smooth time-window and box-constraint indicator -/

section SmoothTimeWindow

/-- Smooth time-window / box-constraint indicator
`htsWindow a b t ρ = htsStep (t - a) ρ * htsActivation (t - b) ρ`, approximating the indicator
of the interval `[a, b]` (with midpoint `1 / 2` at distinct endpoints `a < b`) as `ρ → 0⁺`. -/
@[expose]
noncomputable def htsWindow (a b t ρ : ℝ) : ℝ :=
  htsStep (t - a) ρ * htsActivation (t - b) ρ

/-- Definitional unfolding of `PaperLib.Optimization.htsWindow`. -/
lemma htsWindow_def (a b t ρ : ℝ) :
    htsWindow a b t ρ = htsStep (t - a) ρ * htsActivation (t - b) ρ := rfl

/-- Symmetric product form `htsWindow a b t ρ = htsActivation (a - t) ρ * htsActivation (t - b) ρ`.
-/
theorem htsWindow_eq_mul_htsActivation (a b t ρ : ℝ) :
    htsWindow a b t ρ = htsActivation (a - t) ρ * htsActivation (t - b) ρ := by
  rw [htsWindow_def, ← neg_sub a t, htsStep_neg]

/-- Degenerate evaluation of `htsWindow` at `ρ = 0`. -/
@[simp, grind =]
theorem htsWindow_zero_right (a b t : ℝ) : htsWindow a b t 0 = 1 / 4 := by
  rw [htsWindow_def, htsStep_zero_right, htsActivation_zero_right]
  ring

/-- Reflection symmetry `htsWindow (-b) (-a) (-t) ρ = htsWindow a b t ρ`. -/
theorem htsWindow_neg (a b t ρ : ℝ) :
    htsWindow (-b) (-a) (-t) ρ = htsWindow a b t ρ := by
  rw [htsWindow_def, htsWindow_def,
    show -t - -b = -(t - b) by ring, show -t - -a = -(t - a) by ring,
    htsStep_neg, htsActivation_neg, mul_comm]

/-- Strict positivity `0 < htsWindow a b t ρ` for all `a, b, t, ρ : ℝ`. -/
theorem htsWindow_pos (a b t ρ : ℝ) : 0 < htsWindow a b t ρ :=
  mul_pos (htsStep_pos (t - a) ρ) (htsActivation_pos (t - b) ρ)

/-- Strict upper bound `htsWindow a b t ρ < 1` for all `a, b, t, ρ : ℝ`. -/
theorem htsWindow_lt_one (a b t ρ : ℝ) : htsWindow a b t ρ < 1 := by
  rw [htsWindow_def]
  nlinarith [htsStep_pos (t - a) ρ, htsStep_lt_one (t - a) ρ,
    htsActivation_pos (t - b) ρ, htsActivation_lt_one (t - b) ρ]

/-- Smoothness (`ContDiff ℝ n`) of `t ↦ htsWindow a b t ρ` for any order `n : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_htsWindow {n : WithTop ℕ∞} (a b ρ : ℝ) :
    ContDiff ℝ n (fun t ↦ htsWindow a b t ρ) := by
  simp_rw [htsWindow_def]
  exact ((contDiff_htsStep ρ).comp (contDiff_id.sub contDiff_const)).mul
    ((contDiff_htsActivation ρ).comp (contDiff_id.sub contDiff_const))

/-- Exponential error bound for `1 - htsWindow a b t ρ` (which decays inside `(a, b)` as
`ρ → 0⁺`):
`1 - htsWindow a b t ρ ≤ Real.exp (-2 * (t - a) / ρ) + Real.exp (-2 * (b - t) / ρ)`. -/
theorem one_sub_htsWindow_le (a b t ρ : ℝ) :
    1 - htsWindow a b t ρ ≤ Real.exp (-2 * (t - a) / ρ) + Real.exp (-2 * (b - t) / ρ) := by
  rw [htsWindow_eq_mul_htsActivation]
  set u₁ : ℝ := htsActivation (a - t) ρ
  set u₂ : ℝ := htsActivation (t - b) ρ
  have h1u₂ : 0 ≤ 1 - u₂ := sub_nonneg.mpr (htsActivation_lt_one _ _).le
  have hle1 : 1 - u₁ ≤ Real.exp (-2 * (t - a) / ρ) := by
    have h := one_sub_htsActivation_le (a - t) ρ
    rwa [show 2 * (a - t) / ρ = -2 * (t - a) / ρ by ring] at h
  have hle2 : 1 - u₂ ≤ Real.exp (-2 * (b - t) / ρ) := by
    have h := one_sub_htsActivation_le (t - b) ρ
    rwa [show 2 * (t - b) / ρ = -2 * (b - t) / ρ by ring] at h
  have hprod : u₁ * (1 - u₂) ≤ 1 * Real.exp (-2 * (b - t) / ρ) :=
    mul_le_mul (htsActivation_lt_one _ _).le hle2 h1u₂ zero_le_one
  linarith

/-- Symmetric minimum-margin exponential error bound for `1 - htsWindow a b t ρ` when `0 < ρ`:
`1 - htsWindow a b t ρ ≤ 2 * Real.exp (-2 * min (t - a) (b - t) / ρ)`. -/
theorem one_sub_htsWindow_le_two_mul (a b t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    1 - htsWindow a b t ρ ≤ 2 * Real.exp (-2 * min (t - a) (b - t) / ρ) := by
  have h1 : Real.exp (-2 * (t - a) / ρ) ≤ Real.exp (-2 * min (t - a) (b - t) / ρ) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith [min_le_left (t - a) (b - t)]) hρ.le)
  have h2 : Real.exp (-2 * (b - t) / ρ) ≤ Real.exp (-2 * min (t - a) (b - t) / ρ) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith [min_le_right (t - a) (b - t)]) hρ.le)
  linarith [one_sub_htsWindow_le a b t ρ]

/-- Left exterior exponential tail bound for `htsWindow`:
`htsWindow a b t ρ ≤ Real.exp (-2 * (a - t) / ρ)` (decaying exponentially for `t < a`, `0 < ρ`).
-/
theorem htsWindow_le_exp_left (a b t ρ : ℝ) :
    htsWindow a b t ρ ≤ Real.exp (-2 * (a - t) / ρ) := by
  rw [htsWindow_eq_mul_htsActivation]
  have hprod : htsActivation (a - t) ρ * htsActivation (t - b) ρ ≤ htsActivation (a - t) ρ * 1 :=
    mul_le_mul_of_nonneg_left (htsActivation_lt_one _ _).le (htsActivation_pos _ _).le
  rw [mul_one] at hprod
  exact hprod.trans (htsActivation_le_exp (a - t) ρ)

/-- Right exterior exponential tail bound for `htsWindow`:
`htsWindow a b t ρ ≤ Real.exp (-2 * (t - b) / ρ)` (decaying exponentially for `b < t`, `0 < ρ`).
-/
theorem htsWindow_le_exp_right (a b t ρ : ℝ) :
    htsWindow a b t ρ ≤ Real.exp (-2 * (t - b) / ρ) := by
  rw [htsWindow_eq_mul_htsActivation]
  have hprod : htsActivation (a - t) ρ * htsActivation (t - b) ρ ≤ 1 * htsActivation (t - b) ρ :=
    mul_le_mul_of_nonneg_right (htsActivation_lt_one _ _).le (htsActivation_pos _ _).le
  rw [one_mul] at hprod
  exact hprod.trans (htsActivation_le_exp (t - b) ρ)

/-- Unified exterior exponential tail bound for `htsWindow`:
`htsWindow a b t ρ ≤ Real.exp (-2 * max (a - t) (t - b) / ρ)`. -/
theorem htsWindow_le_exp_max (a b t ρ : ℝ) :
    htsWindow a b t ρ ≤ Real.exp (-2 * max (a - t) (t - b) / ρ) := by
  rcases le_total (a - t) (t - b) with h | h
  · rw [max_eq_right h]
    exact htsWindow_le_exp_right a b t ρ
  · rw [max_eq_left h]
    exact htsWindow_le_exp_left a b t ρ

/-- Pointwise limit `htsWindow a b t ρ → 1` as `ρ → 0⁺` for `t ∈ Set.Ioo a b`. -/
theorem tendsto_htsWindow_nhdsGT_zero_of_mem_Ioo {a b t : ℝ} (ht : t ∈ Set.Ioo a b) :
    Tendsto (fun ρ ↦ htsWindow a b t ρ) (𝓝[>] 0) (𝓝 1) := by
  simp_rw [htsWindow_def]
  have h1 := tendsto_htsStep_nhdsGT_zero_of_pos (sub_pos.mpr ht.1)
  have h2 := tendsto_htsActivation_nhdsGT_zero_of_neg (sub_neg.mpr ht.2)
  simpa using h1.mul h2

/-- Pointwise limit `htsWindow a b a ρ → 1 / 2` as `ρ → 0⁺` at the left endpoint when `a < b`. -/
theorem tendsto_htsWindow_nhdsGT_zero_left {a b : ℝ} (hab : a < b) :
    Tendsto (fun ρ ↦ htsWindow a b a ρ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  simp_rw [htsWindow_def, sub_self, htsStep_zero_left]
  have h2 := tendsto_htsActivation_nhdsGT_zero_of_neg (sub_neg.mpr hab)
  simpa using tendsto_const_nhds.mul h2

/-- Pointwise limit `htsWindow a b b ρ → 1 / 2` as `ρ → 0⁺` at the right endpoint when `a < b`. -/
theorem tendsto_htsWindow_nhdsGT_zero_right {a b : ℝ} (hab : a < b) :
    Tendsto (fun ρ ↦ htsWindow a b b ρ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  simp_rw [htsWindow_def, sub_self, htsActivation_zero_left]
  have h1 := tendsto_htsStep_nhdsGT_zero_of_pos (sub_pos.mpr hab)
  simpa using h1.mul tendsto_const_nhds

/-- Pointwise limit `htsWindow a b t ρ → 0` as `ρ → 0⁺` for `t ∉ Set.Icc a b`. -/
theorem tendsto_htsWindow_nhdsGT_zero_of_notMem_Icc {a b t : ℝ} (ht : t ∉ Set.Icc a b) :
    Tendsto (fun ρ ↦ htsWindow a b t ρ) (𝓝[>] 0) (𝓝 0) := by
  have hpos : 0 < max (a - t) (t - b) := by
    by_contra hle
    push Not at hle
    have h1 : a ≤ t := by linarith [le_max_left (a - t) (t - b)]
    have h2 : t ≤ b := by linarith [le_max_right (a - t) (t - b)]
    exact ht ⟨h1, h2⟩
  refine squeeze_zero' (Eventually.of_forall fun ρ ↦ (htsWindow_pos a b t ρ).le)
    (Eventually.of_forall fun ρ ↦ htsWindow_le_exp_max a b t ρ)
    (tendsto_exp_neg_two_mul_div_nhdsGT_zero hpos)

/-- Complete pointwise convergence of `htsWindow a b t ρ` as `ρ → 0⁺` for `a < b`:
converges to `1` on `(a, b)`, `1 / 2` at the distinct endpoints `a` and `b`, and `0` off `[a, b]`.
-/
theorem tendsto_htsWindow_nhdsGT_zero {a b : ℝ} (hab : a < b) (t : ℝ) :
    Tendsto (fun ρ ↦ htsWindow a b t ρ) (𝓝[>] 0)
      (𝓝 (if t ∈ Set.Ioo a b then 1 else if t = a ∨ t = b then 1 / 2 else 0)) := by
  split_ifs with hIoo hEnd
  · exact tendsto_htsWindow_nhdsGT_zero_of_mem_Ioo hIoo
  · rcases hEnd with rfl | rfl
    · exact tendsto_htsWindow_nhdsGT_zero_left hab
    · exact tendsto_htsWindow_nhdsGT_zero_right hab
  · have hnotIcc : t ∉ Set.Icc a b := by
      rintro ⟨ha, hb⟩
      rcases eq_or_lt_of_le ha with rfl | hat
      · exact hEnd (Or.inl rfl)
      · rcases eq_or_lt_of_le hb with rfl | htb
        · exact hEnd (Or.inr rfl)
        · exact hIoo ⟨hat, htb⟩
    exact tendsto_htsWindow_nhdsGT_zero_of_notMem_Icc hnotIcc

/-- Coincident-endpoint degeneracy witness: at `a = b = t`, `htsWindow a a a ρ = 1 / 4` for all
`ρ : ℝ`, showing `a < b` is sharp for the `1 / 2` boundary limit. -/
theorem htsWindow_degenerate_eq (a ρ : ℝ) : htsWindow a a a ρ = 1 / 4 := by
  rw [htsWindow_def, sub_self, htsStep_zero_left, htsActivation_zero_left]
  ring

end SmoothTimeWindow

/-! ### 5. Benchmark non-vacuity and sharpness witnesses -/

section Witnesses

private theorem cscClamp_benchmark_witnesses :
    (∀ x : ℝ, ∀ {ρ : ℝ}, 0 < ρ →
      |cscClamp (-1) 3 x ρ - (Set.projIcc (-1 : ℝ) 3 (by norm_num) x : ℝ)| ≤
        (5 / (2 * Real.exp 1)) * ρ) ∧
      (∀ {ρ : ℝ}, 0 < ρ → |cscClamp (-1) 3 (-1) ρ - (-1)| ≤ (5 / (2 * Real.exp 1)) * ρ) ∧
      (∀ ρ : ℝ, cscClamp 1 1 1 ρ = 5 / 4 ∧
        cscClamp 1 1 1 ρ ≠ (Set.projIcc (1 : ℝ) 1 le_rfl 1 : ℝ)) := by
  have hbound : ∀ x : ℝ, ∀ {ρ : ℝ}, 0 < ρ →
      |cscClamp (-1) 3 x ρ - (Set.projIcc (-1 : ℝ) 3 (by norm_num) x : ℝ)| ≤
        (5 / (2 * Real.exp 1)) * ρ := by
    intro x ρ hρ
    have h := abs_cscClamp_sub_projIcc_le (l := (-1 : ℝ)) (u := 3) (by norm_num) x hρ
    have hc : (4 + (|(-1 : ℝ)| + |(3 : ℝ)|) / (3 - (-1))) / (2 * Real.exp 1) =
        5 / (2 * Real.exp 1) := by
      norm_num
    rwa [hc] at h
  refine ⟨hbound, fun hρ ↦ ?_, fun ρ ↦ ⟨cscClamp_degenerate_eq ρ, ?_⟩⟩
  · have hcorner : (Set.projIcc (-1 : ℝ) 3 (by norm_num) (-1) : ℝ) = -1 := by
      rw [Set.projIcc_of_mem (by norm_num) ⟨le_rfl, by norm_num⟩]
    simpa [hcorner] using hbound (-1) hρ
  · rw [cscClamp_degenerate_eq, Set.projIcc_of_mem le_rfl ⟨le_rfl, le_rfl⟩]
    dsimp only
    norm_num

private theorem compositeControl_and_window_witnesses (ρ : ℝ) :
    normalizedCompositeControl (fun _ ↦ Fin 1 : Fin 2 → Type) ![(0 : ℝ), 4]
        (fun i _ ↦ ![(-1 : ℝ), 2] i) ρ ∈ convexHull ℝ (Set.range ![(0 : ℝ), 4]) ∧
      Tendsto
        (fun r ↦ compositeControl (fun _ ↦ Fin 1 : Fin 2 → Type) ![(0 : ℝ), 4]
          (fun i _ ↦ ![(-1 : ℝ), 2] i) r)
        (𝓝[>] 0) (𝓝 0) ∧
      (0 < htsWindow 1 3 2 ρ ∧ htsWindow 1 3 2 ρ < 1) ∧
      htsWindow (-3) (-1) (-2) ρ = htsWindow 1 3 2 ρ ∧
      Tendsto (fun r ↦ htsWindow 1 3 2 r) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r ↦ htsWindow 1 3 1 r) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun r ↦ htsWindow 1 3 5 r) (𝓝[>] 0) (𝓝 0) ∧
      htsWindow 2 2 2 ρ = 1 / 4 := by
  refine ⟨?_, ?_, ⟨htsWindow_pos 1 3 2 ρ, htsWindow_lt_one 1 3 2 ρ⟩,
    htsWindow_neg 1 3 2 ρ, ?_, ?_, ?_, htsWindow_degenerate_eq 2 ρ⟩
  · exact normalizedCompositeControl_mem_convexHull _ ![(0 : ℝ), 4] (fun i _ ↦ ![(-1 : ℝ), 2] i) ρ
  · have hlim := tendsto_compositeControl_nhdsGT_zero
      (fun _ ↦ Fin 1 : Fin 2 → Type) ![(0 : ℝ), 4] (fun i _ ↦ ![(-1 : ℝ), 2] i) (i₀ := 0)
      (fun _ ↦ by norm_num) (fun i hi ↦ ⟨0, by fin_cases i <;> [exact absurd rfl hi; norm_num]⟩)
    simpa using hlim
  · exact tendsto_htsWindow_nhdsGT_zero_of_mem_Ioo ⟨by norm_num, by norm_num⟩
  · exact tendsto_htsWindow_nhdsGT_zero_left (by norm_num)
  · exact tendsto_htsWindow_nhdsGT_zero_of_notMem_Icc (by norm_num)

end Witnesses

end PaperLib.Optimization
