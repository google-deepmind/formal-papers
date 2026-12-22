/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.InverseOptimality.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic CLF Inverse Optimality, Minimum-Modulus Switching, and Witnesses

This module develops inverse optimal stabilization and control-effort reduction for quadratic
control Lyapunov functions ($\dot{V}(u) = \phi(u) + \beta(u) v - v^2$) together with concrete
non-vacuity and hypothesis-sharpness witnesses:

1. **Quadratic CLF inverse optimality and minimum-modulus switching**:
   `Dynamics.quadLyapunovTheta`, `Dynamics.quadLyapunovKappa`,
   `Dynamics.quadLyapunovOptKappa`, `Dynamics.quadLyapunovDualKappa`,
   `Dynamics.quadLyapunovSwitchKappa`, `Dynamics.quadInvWeight`, `Dynamics.quadStateCost`,
   `Dynamics.quadStageCost`, `Dynamics.quadCost`, closed-form square-root and rationalized
   switching formulas, exact input-modulus comparisons, continuity off $\{\beta = 0\}$ and
   jump discontinuity along $\{\beta = 0\}$, stage-cost positive definiteness and infinite
   zero-state penalty, and complete almost-everywhere minimizer characterization.
2. **Concrete non-vacuity and hypothesis-sharpness witnesses**:
   explicit closed-form scalar trajectories witnessing joint satisfiability of all hypotheses in
   both the Cardano--Lyapunov and quadratic switching inverse-optimality theorems (with a 4x
   control-effort reduction), together with counterexamples illustrating failure of state-cost
   nonnegativity at `m = 1` (below the gain lower bound), failure of depressed-cubic root
   uniqueness when `0 < α vVal ∨ β = 0` fails, and failure of switching modulus minimality
   at `m = 0`.

## Main declarations

- `Dynamics.quadLyapunovTheta`, `Dynamics.quadLyapunovKappa`,
  `Dynamics.quadLyapunovOptKappa`, `Dynamics.quadLyapunovDualKappa`,
  `Dynamics.quadLyapunovSwitchKappa`, `Dynamics.quadInvWeight`, `Dynamics.quadStateCost`,
  `Dynamics.quadStageCost`, `Dynamics.quadCost`.
- `Dynamics.quadLyapunovOptKappa_eq`, `Dynamics.quadLyapunovDualKappa_eq`,
  `Dynamics.quadLyapunovOptKappa_eq_half`, `Dynamics.quadLyapunovDualKappa_eq_half`,
  `Dynamics.quadLyapunovOptKappa_quad_eq`, `Dynamics.quadLyapunovDualKappa_quad_eq`,
  `Dynamics.quadLyapunovSwitchKappa_quad_eq`, `Dynamics.quad_dissipation_le_of_quad_eq`,
  `Dynamics.quadStageCost_pos_of_ne`, `Dynamics.tendsto_invNonneg_quadInvWeight_atTop`,
  `Dynamics.quadLyapunovSwitchKappa_eq_rational`, `Dynamics.abs_quadLyapunovSwitchKappa_eq_min`,
  `Dynamics.continuousAt_quadLyapunovSwitchKappa_of_ne`,
  `Dynamics.not_continuousAt_quadLyapunovSwitchKappa_of_zero`,
  `Dynamics.quadCost_eq_add_excess`, `Dynamics.quadCost_minimal`,
  `Dynamics.quadCost_eq_iff_ae_mem`.
- `Dynamics.cardanoCLFWitness_trajectory`, `Dynamics.quadSwitchCLFWitness_trajectories`,
  `Dynamics.sharpness_cardanoStateCost_m_lt_two`,
  `Dynamics.sharpness_quadStateCost_m_lt_two`,
  `Dynamics.sharpness_depressedCubic_two_roots_of_degenerate`,
  `Dynamics.sharpness_quadLyapunovSwitchKappa_m_zero`.

## References

* Mohamed Camil Belhadjoudja, Miroslav Krstic, Mohamed Maghenem, Emmanuel Witrant, *Inverse
  Optimal Cardano-Lyapunov Feedback for PDEs with Convection*, arXiv:2404.00370 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Dynamics

/-! ### 3. Quadratic CLF Inverse Optimality and Minimum-Norm Switching -/

section QuadraticLyapunov

/-- Auxiliary quadratic CLF function `θ(φ, v_val) = |φ| + α v_val`. -/
noncomputable def quadLyapunovTheta (φ vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  |φ| + α vVal

/-- Definitional unfolding of `Dynamics.quadLyapunovTheta`. -/
theorem quadLyapunovTheta_def (φ vVal : ℝ) (α : ℝ → ℝ) :
    quadLyapunovTheta φ vVal α = |φ| + α vVal :=
  rfl

/-- Unscaled quadratic CLF feedback `κ_q(φ, β, v_val) = (β + √(β ^ 2 + 4 * θ)) / 2`. -/
noncomputable def quadLyapunovKappa (φ β vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  (β + √(β ^ 2 + 4 * quadLyapunovTheta φ vVal α)) / 2

/-- Definitional unfolding of `Dynamics.quadLyapunovKappa`. -/
theorem quadLyapunovKappa_def (φ β vVal : ℝ) (α : ℝ → ℝ) :
    quadLyapunovKappa φ β vVal α = (β + √(β ^ 2 + 4 * quadLyapunovTheta φ vVal α)) / 2 :=
  rfl

/-- Scaled inverse-optimal quadratic CLF feedback
`κ_q*(φ, β, v_val) = m * κ_q(φ, β / m, v_val)`. -/
noncomputable def quadLyapunovOptKappa (m φ β vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  m * quadLyapunovKappa φ (β / m) vVal α

/-- Definitional unfolding of `Dynamics.quadLyapunovOptKappa`. -/
theorem quadLyapunovOptKappa_def (m φ β vVal : ℝ) (α : ℝ → ℝ) :
    quadLyapunovOptKappa m φ β vVal α = m * quadLyapunovKappa φ (β / m) vVal α :=
  rfl

/-- Companion inverse-optimal feedback `β - κ_q*`. -/
noncomputable def quadLyapunovDualKappa (m φ β vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  β - quadLyapunovOptKappa m φ β vVal α

/-- Definitional unfolding of `Dynamics.quadLyapunovDualKappa`. -/
theorem quadLyapunovDualKappa_def (m φ β vVal : ℝ) (α : ℝ → ℝ) :
    quadLyapunovDualKappa m φ β vVal α = β - quadLyapunovOptKappa m φ β vVal α :=
  rfl

/-- Minimum-modulus switching feedback `κ_s*`, choosing `κ_q*` when `β ≤ 0` and `β - κ_q*` when
`β > 0`. -/
noncomputable def quadLyapunovSwitchKappa (m φ β vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  if β ≤ 0 then quadLyapunovOptKappa m φ β vVal α else quadLyapunovDualKappa m φ β vVal α

/-- Definitional unfolding of `Dynamics.quadLyapunovSwitchKappa`. -/
theorem quadLyapunovSwitchKappa_def (m φ β vVal : ℝ) (α : ℝ → ℝ) :
    quadLyapunovSwitchKappa m φ β vVal α =
      if β ≤ 0 then quadLyapunovOptKappa m φ β vVal α else quadLyapunovDualKappa m φ β vVal α :=
  rfl

/-- Inverse control penalty weight `R_q(u)⁻¹ = m * θ(u)`. -/
noncomputable def quadInvWeight (m φ vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  m * quadLyapunovTheta φ vVal α

/-- Definitional unfolding of `Dynamics.quadInvWeight`. -/
theorem quadInvWeight_def (m φ vVal : ℝ) (α : ℝ → ℝ) :
    quadInvWeight m φ vVal α = m * quadLyapunovTheta φ vVal α :=
  rfl

/-- State running cost `L_q(u) = -2 * m * (φ(u) - R_q(u)⁻¹) + m * (m - 2) * R_q(u)⁻¹`. -/
noncomputable def quadStateCost (m φ vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  -2 * m * (φ - quadInvWeight m φ vVal α) + m * (m - 2) * quadInvWeight m φ vVal α

/-- Definitional unfolding of `Dynamics.quadStateCost`. -/
theorem quadStateCost_def (m φ vVal : ℝ) (α : ℝ → ℝ) :
    quadStateCost m φ vVal α =
      -2 * m * (φ - quadInvWeight m φ vVal α) + m * (m - 2) * quadInvWeight m φ vVal α :=
  rfl

/-- Instantaneous extended-nonnegative Lagrangian `L_q(u) + R_q(u) * (β(u) - v) ^ 2 * v ^ 2`. -/
noncomputable def quadStageCost (m φ β vVal : ℝ) (α : ℝ → ℝ) (v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (quadStateCost m φ vVal α) +
    invNonneg (quadInvWeight m φ vVal α) * ENNReal.ofReal ((β - v) ^ 2 * v ^ 2)

/-- Definitional unfolding of `Dynamics.quadStageCost`. -/
theorem quadStageCost_def (m φ β vVal : ℝ) (α : ℝ → ℝ) (v : ℝ) :
    quadStageCost m φ β vVal α v =
      ENNReal.ofReal (quadStateCost m φ vVal α) +
        invNonneg (quadInvWeight m φ vVal α) * ENNReal.ofReal ((β - v) ^ 2 * v ^ 2) :=
  rfl

/-- Infinite-horizon quadratic-CLF inverse optimal cost functional `J_q(u, v)` in `ℝ≥0∞`. -/
noncomputable def quadCost {E : Type*} (m : ℝ) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (u : ℝ → E) (v : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), quadStageCost m (φ (u t)) (β (u t)) (V (u t)) α (v t)

/-- Definitional unfolding of `Dynamics.quadCost`. -/
theorem quadCost_def {E : Type*} (m : ℝ) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (u : ℝ → E) (v : ℝ → ℝ) :
    quadCost m V φ β α u v =
      ∫⁻ t in Ioi (0 : ℝ), quadStageCost m (φ (u t)) (β (u t)) (V (u t)) α (v t) :=
  rfl

/-- Closed-form expression `κ_q* = (β + √(β ^ 2 + 4 * m ^ 2 * θ)) / 2` for `m > 0`. -/
theorem quadLyapunovOptKappa_eq {m φ β vVal : ℝ} {α : ℝ → ℝ} (hm : 0 < m) :
    quadLyapunovOptKappa m φ β vVal α =
      (β + √(β ^ 2 + 4 * m ^ 2 * quadLyapunovTheta φ vVal α)) / 2 := by
  rw [quadLyapunovOptKappa_def, quadLyapunovKappa_def]
  have hrad : m ^ 2 * ((β / m) ^ 2 + 4 * quadLyapunovTheta φ vVal α) =
      β ^ 2 + 4 * m ^ 2 * quadLyapunovTheta φ vVal α := by
    field_simp [hm.ne']
  rw [← hrad, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  field_simp [hm.ne']

/-- Closed-form expression `β - κ_q* = (β - √(β ^ 2 + 4 * m ^ 2 * θ)) / 2` for `m > 0`. -/
theorem quadLyapunovDualKappa_eq {m φ β vVal : ℝ} {α : ℝ → ℝ} (hm : 0 < m) :
    quadLyapunovDualKappa m φ β vVal α =
      (β - √(β ^ 2 + 4 * m ^ 2 * quadLyapunovTheta φ vVal α)) / 2 := by
  rw [quadLyapunovDualKappa_def, quadLyapunovOptKappa_eq hm]
  ring

/-- Scaled square-root decomposition `κ_q* = β / 2 + (m / 2) * √((β / m) ^ 2 + 4 * θ)` for
`m ≠ 0`. -/
theorem quadLyapunovOptKappa_eq_half {m φ β vVal : ℝ} {α : ℝ → ℝ} (hm : m ≠ 0) :
    quadLyapunovOptKappa m φ β vVal α =
      β / 2 + m / 2 * √((β / m) ^ 2 + 4 * quadLyapunovTheta φ vVal α) := by
  rw [quadLyapunovOptKappa_def, quadLyapunovKappa_def]
  field_simp [hm]

/-- Scaled square-root decomposition
`β - κ_q* = β / 2 - (m / 2) * √((β / m) ^ 2 + 4 * θ)` for `m ≠ 0`. -/
theorem quadLyapunovDualKappa_eq_half {m φ β vVal : ℝ} {α : ℝ → ℝ} (hm : m ≠ 0) :
    quadLyapunovDualKappa m φ β vVal α =
      β / 2 - m / 2 * √((β / m) ^ 2 + 4 * quadLyapunovTheta φ vVal α) := by
  rw [quadLyapunovDualKappa_def, quadLyapunovOptKappa_eq_half hm]
  ring

/-- Quadratic identity `β * κ_q* - (κ_q*) ^ 2 = -m ^ 2 * θ` for `m ≥ 0` and `0 ≤ α vVal`. -/
theorem quadLyapunovOptKappa_quad_eq {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 0 ≤ m) (hα : 0 ≤ α vVal) :
    β * quadLyapunovOptKappa m φ β vVal α - quadLyapunovOptKappa m φ β vVal α ^ 2 =
      -m ^ 2 * quadLyapunovTheta φ vVal α := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · simp [quadLyapunovOptKappa_def]
  · rw [quadLyapunovOptKappa_eq hm_pos]
    have hθ : 0 ≤ quadLyapunovTheta φ vVal α := add_nonneg (abs_nonneg φ) hα
    have hrad : 0 ≤ β ^ 2 + 4 * m ^ 2 * quadLyapunovTheta φ vVal α := by positivity
    calc
      β * ((β + √(β ^ 2 + 4 * m ^ 2 * quadLyapunovTheta φ vVal α)) / 2) -
          ((β + √(β ^ 2 + 4 * m ^ 2 * quadLyapunovTheta φ vVal α)) / 2) ^ 2
          = (β ^ 2 - (√(β ^ 2 + 4 * m ^ 2 * quadLyapunovTheta φ vVal α)) ^ 2) / 4 := by ring
      _ = (β ^ 2 - (β ^ 2 + 4 * m ^ 2 * quadLyapunovTheta φ vVal α)) / 4 := by
            rw [Real.sq_sqrt hrad]
      _ = -m ^ 2 * quadLyapunovTheta φ vVal α := by ring

/-- Quadratic identity `β * (β - κ_q*) - (β - κ_q*) ^ 2 = -m ^ 2 * θ`. -/
theorem quadLyapunovDualKappa_quad_eq {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 0 ≤ m) (hα : 0 ≤ α vVal) :
    β * quadLyapunovDualKappa m φ β vVal α - quadLyapunovDualKappa m φ β vVal α ^ 2 =
      -m ^ 2 * quadLyapunovTheta φ vVal α := by
  rw [quadLyapunovDualKappa_def]
  calc
    β * (β - quadLyapunovOptKappa m φ β vVal α) -
        (β - quadLyapunovOptKappa m φ β vVal α) ^ 2
        = β * quadLyapunovOptKappa m φ β vVal α -
            quadLyapunovOptKappa m φ β vVal α ^ 2 := by ring
    _ = -m ^ 2 * quadLyapunovTheta φ vVal α := quadLyapunovOptKappa_quad_eq hm hα

/-- Quadratic identity `β * κ_s* - (κ_s*) ^ 2 = -m ^ 2 * θ` for the switching feedback. -/
theorem quadLyapunovSwitchKappa_quad_eq {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 0 ≤ m) (hα : 0 ≤ α vVal) :
    β * quadLyapunovSwitchKappa m φ β vVal α - quadLyapunovSwitchKappa m φ β vVal α ^ 2 =
      -m ^ 2 * quadLyapunovTheta φ vVal α := by
  rw [quadLyapunovSwitchKappa_def]
  split_ifs
  · exact quadLyapunovOptKappa_quad_eq hm hα
  · exact quadLyapunovDualKappa_quad_eq hm hα

/-- Control penalty factor identity `(β - v) ^ 2 * v ^ 2 = m ^ 4 * θ ^ 2` whenever
`β * v - v ^ 2 = -m ^ 2 * θ`. -/
theorem quadControlFactor_eq_of_quad_eq {m φ β vVal v : ℝ} {α : ℝ → ℝ}
    (hv : β * v - v ^ 2 = -m ^ 2 * quadLyapunovTheta φ vVal α) :
    (β - v) ^ 2 * v ^ 2 = m ^ 4 * quadLyapunovTheta φ vVal α ^ 2 := by
  calc
    (β - v) ^ 2 * v ^ 2 = (β * v - v ^ 2) ^ 2 := by ring
    _ = (-m ^ 2 * quadLyapunovTheta φ vVal α) ^ 2 := by rw [hv]
    _ = m ^ 4 * quadLyapunovTheta φ vVal α ^ 2 := by ring

/-- Dissipation inequality `φ + β * v - v ^ 2 ≤ -α vVal` for any `v` satisfying
`β * v - v ^ 2 = -m ^ 2 * θ` with `m ≥ 2` and `0 ≤ α vVal`. -/
theorem quad_dissipation_le_of_quad_eq {m φ β vVal v : ℝ} {α : ℝ → ℝ}
    (hm : 2 ≤ m) (hα : 0 ≤ α vVal)
    (hv : β * v - v ^ 2 = -m ^ 2 * quadLyapunovTheta φ vVal α) :
    φ + β * v - v ^ 2 ≤ -α vVal := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have h1 : φ ≤ m ^ 2 * |φ| :=
    le_trans (le_abs_self φ) (le_mul_of_one_le_left (abs_nonneg φ) hm2)
  have h2 : α vVal ≤ m ^ 2 * α vVal := le_mul_of_one_le_left hα hm2
  rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, hv, quadLyapunovTheta_def]
  linarith

/-- Nonnegativity of `quadStateCost` when `m ≥ 2` and `0 ≤ α vVal`. -/
theorem quadStateCost_nonneg {m φ vVal : ℝ} {α : ℝ → ℝ}
    (hm : 2 ≤ m) (hα : 0 ≤ α vVal) :
    0 ≤ quadStateCost m φ vVal α := by
  rw [quadStateCost_def, quadInvWeight_def, quadLyapunovTheta_def]
  have h1 : 2 * |φ| ≤ m * |φ| := by nlinarith [abs_nonneg φ]
  have h2 : φ ≤ |φ| := le_abs_self φ
  have h3 : 2 * α vVal ≤ m * α vVal := by nlinarith
  have hsub : 0 ≤ m * (|φ| + α vVal) - φ := by linarith [abs_nonneg φ]
  have ht1 : 0 ≤ 2 * m * (m * (|φ| + α vVal) - φ) := by positivity
  have ht2 : 0 ≤ m * (m - 2) * (m * (|φ| + α vVal)) := by positivity
  linarith

private lemma quadStateCost_pos_of_pos_sum {m φ vVal : ℝ} {α : ℝ → ℝ}
    (hm : 2 ≤ m) (hα : 0 ≤ α vVal) (hsum : 0 < |φ| + α vVal) :
    0 < quadStateCost m φ vVal α ∧ 0 < quadInvWeight m φ vVal α := by
  have hm_pos : 0 < m := by linarith
  have hR_pos : 0 < quadInvWeight m φ vVal α := by
    rw [quadInvWeight_def, quadLyapunovTheta_def]
    exact mul_pos hm_pos hsum
  refine ⟨?_, hR_pos⟩
  rw [quadStateCost_def, quadInvWeight_def, quadLyapunovTheta_def]
  have h1 : 2 * |φ| ≤ m * |φ| := by nlinarith [abs_nonneg φ]
  have h2 : φ ≤ |φ| := le_abs_self φ
  have h3 : 2 * α vVal ≤ m * α vVal := by nlinarith
  have hsub : 0 < m * (|φ| + α vVal) - φ := by linarith
  have ht1 : 0 < 2 * m * (m * (|φ| + α vVal) - φ) := mul_pos (by linarith) hsub
  have ht2 : 0 ≤ m * (m - 2) * (m * (|φ| + α vVal)) := by positivity
  linarith

/-- Strict positivity of `quadStateCost` and `quadInvWeight` when `m ≥ 2` and `0 < α vVal`. -/
theorem quadStateCost_pos_of_pos {m φ vVal : ℝ} {α : ℝ → ℝ}
    (hm : 2 ≤ m) (hα : 0 < α vVal) :
    0 < quadStateCost m φ vVal α ∧ 0 < quadInvWeight m φ vVal α :=
  quadStateCost_pos_of_pos_sum hm hα.le (by positivity)

/-- Vanishing of `quadStageCost` at the origin `(0, 0)`. -/
@[simp, grind =]
theorem quadStageCost_zero (m : ℝ) {α : ℝ → ℝ} (hα0 : α 0 = 0) :
    quadStageCost m 0 0 0 α 0 = 0 := by
  rw [quadStageCost_def, quadStateCost_def, quadInvWeight_def, quadLyapunovTheta_def]
  simp [hα0]

/-- Infinite control penalty at zero state for nonzero control `v ≠ 0`:
`quadStageCost m 0 0 0 α v = ⊤`. -/
theorem quadStageCost_zero_state (m : ℝ) {α : ℝ → ℝ} (hα0 : α 0 = 0) {v : ℝ} (hv : v ≠ 0) :
    quadStageCost m 0 0 0 α v = ⊤ := by
  have hR0 : quadInvWeight m 0 0 α = 0 := by
    simp [quadInvWeight_def, quadLyapunovTheta_def, hα0]
  have hpos : 0 < ((0 : ℝ) - v) ^ 2 * v ^ 2 := by positivity [sq_pos_of_ne_zero hv]
  have hne : ENNReal.ofReal (((0 : ℝ) - v) ^ 2 * v ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [quadStageCost_def, hR0, invNonneg_zero, ENNReal.top_mul hne, add_top]

/-- Positive definiteness of `quadStageCost` in `ℝ≥0∞` whenever `(φ, v) ≠ (0, 0)` (with `β = 0`
when `φ = 0` and `α vVal = 0`) or `0 < α vVal` (for `m ≥ 2` and `0 ≤ α vVal`). -/
theorem quadStageCost_pos_of_ne {m φ β vVal v : ℝ} {α : ℝ → ℝ}
    (hm : 2 ≤ m) (hα : 0 ≤ α vVal) (hne : 0 < α vVal ∨ φ ≠ 0 ∨ (β = 0 ∧ v ≠ 0)) :
    0 < quadStageCost m φ β vVal α v := by
  have hm_pos : 0 < m := by linarith
  by_cases hR : quadInvWeight m φ vVal α = 0
  · have hθ0 : quadLyapunovTheta φ vVal α = 0 := by
      rw [quadInvWeight_def] at hR
      exact (mul_eq_zero.mp hR).resolve_left hm_pos.ne'
    have hφ0 : φ = 0 := by
      have hle : |φ| ≤ 0 := by
        rw [quadLyapunovTheta_def] at hθ0
        linarith
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    have hα0 : α vVal = 0 := by
      rw [quadLyapunovTheta_def, hφ0] at hθ0
      simpa using hθ0
    rcases hne with h | h | ⟨rfl, hv_ne⟩
    · linarith
    · exact absurd hφ0 h
    · rw [quadStageCost_def, hR, invNonneg_zero]
      have hq_pos : 0 < ((0 : ℝ) - v) ^ 2 * v ^ 2 := by positivity [sq_pos_of_ne_zero hv_ne]
      have hne0 : ENNReal.ofReal (((0 : ℝ) - v) ^ 2 * v ^ 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hq_pos).ne'
      rw [ENNReal.top_mul hne0, add_top]
      simp
  · have hR_nn : 0 ≤ quadInvWeight m φ vVal α :=
      mul_nonneg hm_pos.le (add_nonneg (abs_nonneg φ) hα)
    have hR_pos : 0 < quadInvWeight m φ vVal α := lt_of_le_of_ne hR_nn (Ne.symm hR)
    rw [quadInvWeight_def] at hR_pos
    have hsum : 0 < quadLyapunovTheta φ vVal α := pos_of_mul_pos_right hR_pos hm_pos.le
    rw [quadLyapunovTheta_def] at hsum
    rw [quadStageCost_def]
    exact lt_of_lt_of_le
      (ENNReal.ofReal_pos.mpr (quadStateCost_pos_of_pos_sum hm hα hsum).1) le_self_add

/-- Vanishing of the quadratic-CLF control penalty weight `R_q(u) = (R_q(u)⁻¹)⁻¹` as
`V(u) → +∞`. -/
theorem tendsto_invNonneg_quadInvWeight_atTop {ι : Type*} {l : Filter ι}
    (m : ℝ) (hm : 0 < m) (φ vVal : ι → ℝ) {α : ℝ → ℝ}
    (hα : ODE.IsClassKInf α) (hV : Tendsto vVal l atTop) :
    Tendsto (fun i ↦ invNonneg (quadInvWeight m (φ i) (vVal i) α)) l (𝓝 0) := by
  refine tendsto_invNonneg_atTop.comp ?_
  rw [tendsto_atTop]
  intro b
  filter_upwards [tendsto_atTop.mp ((hα.tendsto_atTop.comp hV).const_mul_atTop hm) b] with i hi
  rw [quadInvWeight_def, quadLyapunovTheta_def]
  dsimp only [Function.comp_def] at hi
  nlinarith [abs_nonneg (φ i)]

/-- Rationalized closed-form formula for the switching controller `κ_s*` when `m > 0` and `β ≠ 0`:
`κ_s* = -Real.sign β * (2 * m ^ 2 * θ) / (|β| + √(β ^ 2 + 4 * m ^ 2 * θ))`. -/
theorem quadLyapunovSwitchKappa_eq_rational {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 0 < m) (hα : 0 ≤ α vVal) (hβ : β ≠ 0) :
    quadLyapunovSwitchKappa m φ β vVal α =
      -Real.sign β * (2 * m ^ 2 * quadLyapunovTheta φ vVal α) /
        (|β| + √(β ^ 2 + 4 * m ^ 2 * quadLyapunovTheta φ vVal α)) := by
  set θ := quadLyapunovTheta φ vVal α
  have hθ : 0 ≤ θ := add_nonneg (abs_nonneg φ) hα
  set s := √(β ^ 2 + 4 * m ^ 2 * θ)
  have hs_sq : s ^ 2 = β ^ 2 + 4 * m ^ 2 * θ := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity [sq_pos_of_ne_zero hβ])
  have hden_pos : 0 < |β| + s := add_pos_of_nonneg_of_pos (abs_nonneg β) hs_pos
  rw [quadLyapunovSwitchKappa_def]
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · have hden_pos' : 0 < -β + s := by simpa [abs_of_neg hlt] using hden_pos
    rw [ite_eq_left hlt.le, quadLyapunovOptKappa_eq hm, Real.sign_of_neg hlt, abs_of_neg hlt]
    change (β + s) / 2 = -(-1) * (2 * m ^ 2 * θ) / (-β + s)
    rw [div_eq_div_iff (by norm_num) hden_pos'.ne']
    nlinarith [hs_sq]
  · have hden_pos' : 0 < β + s := by simpa [abs_of_pos hgt] using hden_pos
    rw [ite_eq_right (not_le_of_gt hgt), quadLyapunovDualKappa_eq hm, Real.sign_of_pos hgt,
      abs_of_pos hgt]
    change (β - s) / 2 = -1 * (2 * m ^ 2 * θ) / (β + s)
    rw [div_eq_div_iff (by norm_num) hden_pos'.ne']
    nlinarith [hs_sq]

/-- Input-modulus comparison and exact minimality of the switching controller `κ_s*` over
`{κ_q*, β - κ_q*}` for `m > 0`. -/
theorem abs_quadLyapunovSwitchKappa_eq_min {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 0 < m) (hα : 0 ≤ α vVal) :
    |quadLyapunovSwitchKappa m φ β vVal α| =
        min |quadLyapunovOptKappa m φ β vVal α| |quadLyapunovDualKappa m φ β vVal α| ∧
      (β ≤ 0 → |quadLyapunovOptKappa m φ β vVal α| ≤ |quadLyapunovDualKappa m φ β vVal α|) ∧
      (0 ≤ β → |quadLyapunovDualKappa m φ β vVal α| ≤ |quadLyapunovOptKappa m φ β vVal α|) := by
  set θ := quadLyapunovTheta φ vVal α
  have hθ : 0 ≤ θ := add_nonneg (abs_nonneg φ) hα
  set s := √(β ^ 2 + 4 * m ^ 2 * θ)
  have hs_ge : |β| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ 4 * m ^ 2 * θ by positivity])
  have hopt_nn : 0 ≤ (β + s) / 2 := by linarith [neg_abs_le β, hs_ge]
  have hdual_np : (β - s) / 2 ≤ 0 := by linarith [le_abs_self β, hs_ge]
  have h1 : |quadLyapunovOptKappa m φ β vVal α| = (s + β) / 2 := by
    rw [quadLyapunovOptKappa_eq hm, abs_of_nonneg hopt_nn]
    ring
  have h2 : |quadLyapunovDualKappa m φ β vVal α| = (s - β) / 2 := by
    rw [quadLyapunovDualKappa_eq hm, abs_of_nonpos hdual_np]
    ring
  refine ⟨?_, fun hle ↦ by linarith, fun hge ↦ by linarith⟩
  rw [quadLyapunovSwitchKappa_def]
  split_ifs with hle
  · exact (min_eq_left (by linarith)).symm
  · exact (min_eq_right (by linarith)).symm

/-- Strict control-effort reduction of `κ_s*` over `β - κ_q*` when `β < 0`, and over `κ_q*` when
`0 < β` (for `0 < m`). -/
theorem abs_quadLyapunovSwitchKappa_strict_lt {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 0 < m) (hα : 0 ≤ α vVal) :
    (β < 0 → |quadLyapunovOptKappa m φ β vVal α| < |quadLyapunovDualKappa m φ β vVal α|) ∧
      (0 < β → |quadLyapunovDualKappa m φ β vVal α| < |quadLyapunovOptKappa m φ β vVal α|) := by
  set θ := quadLyapunovTheta φ vVal α
  have hθ : 0 ≤ θ := add_nonneg (abs_nonneg φ) hα
  set s := √(β ^ 2 + 4 * m ^ 2 * θ)
  have hs_ge : |β| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ 4 * m ^ 2 * θ by positivity])
  have hopt_nn : 0 ≤ (β + s) / 2 := by linarith [neg_abs_le β, hs_ge]
  have hdual_np : (β - s) / 2 ≤ 0 := by linarith [le_abs_self β, hs_ge]
  have h1 : |quadLyapunovOptKappa m φ β vVal α| = (s + β) / 2 := by
    rw [quadLyapunovOptKappa_eq hm, abs_of_nonneg hopt_nn]
    ring
  have h2 : |quadLyapunovDualKappa m φ β vVal α| = (s - β) / 2 := by
    rw [quadLyapunovDualKappa_eq hm, abs_of_nonpos hdual_np]
    ring
  exact ⟨fun hlt ↦ by linarith, fun hgt ↦ by linarith⟩

/-- Values of the two optimal branches at `β = 0`: `κ_q* = m * √θ` and `β - κ_q* = -m * √θ`
(assuming `0 ≤ θ`). -/
theorem quadLyapunovKappa_at_beta_zero {m φ vVal : ℝ} {α : ℝ → ℝ}
    (hα : 0 ≤ α vVal) :
    quadLyapunovOptKappa m φ 0 vVal α = m * √(quadLyapunovTheta φ vVal α) ∧
      quadLyapunovDualKappa m φ 0 vVal α = -m * √(quadLyapunovTheta φ vVal α) := by
  have hθ : 0 ≤ quadLyapunovTheta φ vVal α := add_nonneg (abs_nonneg φ) hα
  have h1 : quadLyapunovOptKappa m φ 0 vVal α = m * √(quadLyapunovTheta φ vVal α) := by
    rw [quadLyapunovOptKappa_def, quadLyapunovKappa_def, zero_div, zero_pow two_ne_zero, zero_add,
      zero_add, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  refine ⟨h1, ?_⟩
  rw [quadLyapunovDualKappa_def, h1]
  ring

/-- Continuity of the switching feedback `u ↦ κ_s*(u)` away from the switching surface
`{u | β u = 0}` whenever `0 < m` and `φ, β, α ∘ V` are continuous at `u₀`. -/
theorem continuousAt_quadLyapunovSwitchKappa_of_ne {E : Type*} [TopologicalSpace E]
    (m : ℝ) (hm : 0 < m) {V φ β : E → ℝ} {α : ℝ → ℝ} {u₀ : E}
    (hφ : ContinuousAt φ u₀) (hβ : ContinuousAt β u₀) (hα : ContinuousAt (α ∘ V) u₀)
    (hβ_ne : β u₀ ≠ 0) :
    ContinuousAt (fun u ↦ quadLyapunovSwitchKappa m (φ u) (β u) (V u) α) u₀ := by
  have hrad : ContinuousAt (fun u ↦ √(β u ^ 2 + 4 * m ^ 2 * (|φ u| + α (V u)))) u₀ :=
    ((hβ.pow 2).add (continuousAt_const.mul (hφ.abs.add hα))).sqrt
  rcases lt_or_gt_of_ne hβ_ne with hlt | hgt
  · have hev : (fun u ↦ quadLyapunovSwitchKappa m (φ u) (β u) (V u) α) =ᶠ[𝓝 u₀]
        fun u ↦ (β u + √(β u ^ 2 + 4 * m ^ 2 * (|φ u| + α (V u)))) / 2 := by
      filter_upwards [hβ.tendsto (Iio_mem_nhds hlt)] with u hu
      rw [quadLyapunovSwitchKappa_def, ite_eq_left (le_of_lt hu), quadLyapunovOptKappa_eq hm,
        quadLyapunovTheta_def]
    exact ContinuousAt.congr_of_eventuallyEq
      (ContinuousAt.div_const (ContinuousAt.add hβ hrad) 2) hev
  · have hev : (fun u ↦ quadLyapunovSwitchKappa m (φ u) (β u) (V u) α) =ᶠ[𝓝 u₀]
        fun u ↦ (β u - √(β u ^ 2 + 4 * m ^ 2 * (|φ u| + α (V u)))) / 2 := by
      filter_upwards [hβ.tendsto (Ioi_mem_nhds hgt)] with u hu
      rw [quadLyapunovSwitchKappa_def, ite_eq_right (not_le_of_gt hu),
        quadLyapunovDualKappa_eq hm, quadLyapunovTheta_def]
    exact ContinuousAt.congr_of_eventuallyEq
      (ContinuousAt.div_const (ContinuousAt.sub hβ hrad) 2) hev

/-- Discontinuity of `β ↦ quadLyapunovSwitchKappa m φ β vVal α` at `β = 0` whenever `0 < m` and
`0 < quadLyapunovTheta φ vVal α` (jump of `2 * m * √θ` across `β = 0`). -/
theorem not_continuousAt_quadLyapunovSwitchKappa_of_zero {m φ vVal : ℝ} {α : ℝ → ℝ}
    (hm : 0 < m) (hα : 0 ≤ α vVal) (hθ : 0 < quadLyapunovTheta φ vVal α) :
    ¬ ContinuousAt (fun β ↦ quadLyapunovSwitchKappa m φ β vVal α) 0 := by
  rw [Metric.continuousAt_iff]
  push Not
  have hs0 : 0 < √(quadLyapunovTheta φ vVal α) := Real.sqrt_pos.mpr hθ
  have hm_pos : 0 < m * √(quadLyapunovTheta φ vVal α) := mul_pos hm hs0
  refine ⟨m * √(quadLyapunovTheta φ vVal α), hm_pos, fun δ hδ ↦ ⟨δ / 2, ?_, ?_⟩⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  · have hhalf : 0 < δ / 2 := half_pos hδ
    have h0 : quadLyapunovSwitchKappa m φ 0 vVal α = m * √(quadLyapunovTheta φ vVal α) := by
      rw [quadLyapunovSwitchKappa_def, ite_eq_left le_rfl]
      exact (quadLyapunovKappa_at_beta_zero hα).1
    have hpos : quadLyapunovSwitchKappa m φ (δ / 2) vVal α < 0 := by
      rw [quadLyapunovSwitchKappa_def, ite_eq_right (not_le_of_gt hhalf),
        quadLyapunovDualKappa_eq hm]
      have hlt : δ / 2 < √((δ / 2) ^ 2 + 4 * m ^ 2 * quadLyapunovTheta φ vVal α) :=
        Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right ((δ / 2) ^ 2) (by positivity))
      linarith
    have hneg : quadLyapunovSwitchKappa m φ (δ / 2) vVal α -
        quadLyapunovSwitchKappa m φ 0 vVal α < 0 := by linarith
    rw [Real.dist_eq, abs_of_neg hneg]
    linarith

/-- Exact `ℝ≥0∞` representation of `quadCost` along any asymptotically stabilizing CLF
trajectory:
`J_q(u, v) = ofReal (2 * m * V (u 0)) + ∫⁻ t in Ioi 0, R_q(u t) * ofReal ((v t - κ_q*(u t)) ^ 2 *
  (β u t - κ_q*(u t) - v t) ^ 2)`. -/
theorem quadCost_eq_add_excess {E : Type*} (m : ℝ) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hm : 2 ≤ m) (hV_nonneg : ∀ x, 0 ≤ V x) (hα_nonneg : ∀ r ≥ 0, 0 ≤ α r)
    {u : ℝ → E} {v : ℝ → ℝ}
    (htraj : IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u v)
    (hV_tendsto : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0))
    (hmφ : Measurable (fun t ↦ φ (u t)))
    (hmβ : Measurable (fun t ↦ β (u t))) (hmv : Measurable v)
    (hmαV : Measurable (fun t ↦ α (V (u t)))) :
    quadCost m V φ β α u v =
      ENNReal.ofReal (2 * m * V (u 0)) +
        ∫⁻ t in Ioi (0 : ℝ),
          invNonneg (quadInvWeight m (φ (u t)) (V (u t)) α) *
            ENNReal.ofReal
              ((v t - quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) ^ 2 *
                (quadLyapunovDualKappa m (φ (u t)) (β (u t)) (V (u t)) α - v t) ^ 2) := by
  have hm_pos : 0 < m := by linarith
  have hm_nonneg : 0 ≤ m := hm_pos.le
  let L : E → ℝ → ℝ := fun x _ ↦ quadStateCost m (φ x) (V x) α
  let q : E → ℝ → ℝ := fun x w ↦ (β x - w) ^ 2 * w ^ 2
  let Rinv : E → ℝ := fun x ↦ quadInvWeight m (φ x) (V x) α
  let E_ex : E → ℝ → ℝ := fun x w ↦
    (w - quadLyapunovOptKappa m (φ x) (β x) (V x) α) ^ 2 *
      (quadLyapunovDualKappa m (φ x) (β x) (V x) α - w) ^ 2
  have hL_nn : ∀ x w, 0 ≤ L x w := fun x _ ↦
    quadStateCost_nonneg hm (hα_nonneg (V x) (hV_nonneg x))
  have hR_nn : ∀ x, 0 ≤ Rinv x := fun x ↦
    mul_nonneg hm_nonneg (add_nonneg (abs_nonneg (φ x)) (hα_nonneg (V x) (hV_nonneg x)))
  have hq_nn : ∀ x w, 0 ≤ q x w := fun x w ↦ by positivity
  have hE_nn : ∀ x w, 0 ≤ E_ex x w := fun x w ↦ by positivity
  have hpoly : ∀ x w,
      (w - quadLyapunovOptKappa m (φ x) (β x) (V x) α) *
          (quadLyapunovDualKappa m (φ x) (β x) (V x) α - w) =
        β x * w - w ^ 2 + m * Rinv x := by
    intro x w
    have hqeq := quadLyapunovOptKappa_quad_eq (φ := φ x) (β := β x) (vVal := V x)
      hm_nonneg (hα_nonneg (V x) (hV_nonneg x))
    rw [quadLyapunovDualKappa_def]
    simp only [Rinv, quadInvWeight_def]
    linear_combination -hqeq
  have hid : ∀ x w, 0 < Rinv x →
      L x w + (Rinv x)⁻¹ * q x w = -2 * m * (φ x + (β x * w - w ^ 2)) + (Rinv x)⁻¹ * E_ex x w := by
    intro x w hRx
    have hE_eq : E_ex x w = (β x * w - w ^ 2 + m * Rinv x) ^ 2 := by
      simp only [E_ex]
      rw [← mul_pow, hpoly x w]
    simp only [L, q, Rinv] at hRx ⊢
    rw [hE_eq, quadStateCost_def]
    set R := quadInvWeight m (φ x) (V x) α
    have halg : (β x * w - w ^ 2 + m * R) ^ 2 =
        (β x - w) ^ 2 * w ^ 2 + m ^ 2 * R ^ 2 + 2 * m * (β x * w - w ^ 2) * R := by ring
    rw [halg]
    field_simp [hRx.ne']
    ring
  have hzero : ∀ x w, Rinv x = 0 →
      L x w = 0 ∧ (q x w = 0 → φ x + (β x * w - w ^ 2) = 0 ∧ E_ex x w = 0) ∧
        (0 < q x w → 0 < E_ex x w) := by
    intro x w hRx
    have hαx : 0 ≤ α (V x) := hα_nonneg (V x) (hV_nonneg x)
    have hθ0 : quadLyapunovTheta (φ x) (V x) α = 0 := by
      dsimp only [Rinv] at hRx
      rw [quadInvWeight_def] at hRx
      exact (mul_eq_zero.mp hRx).resolve_left hm_pos.ne'
    have hφ0 : φ x = 0 := by
      have hle : |φ x| ≤ 0 := by
        rw [quadLyapunovTheta_def] at hθ0
        linarith
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    have hE_eq : E_ex x w = q x w := by
      have hp := hpoly x w
      rw [hRx, mul_zero, add_zero] at hp
      calc
        E_ex x w = ((w - quadLyapunovOptKappa m (φ x) (β x) (V x) α) *
            (quadLyapunovDualKappa m (φ x) (β x) (V x) α - w)) ^ 2 := by
              simp only [E_ex]; ring
        _ = (β x * w - w ^ 2) ^ 2 := by rw [hp]
        _ = q x w := by simp only [q]; ring
    refine ⟨?_, ?_, ?_⟩
    · change quadStateCost m (φ x) (V x) α = 0
      rw [quadStateCost_def, show quadInvWeight m (φ x) (V x) α = 0 from hRx, hφ0]
      ring
    · intro hq0
      have hbw : β x * w - w ^ 2 = 0 := by
        have hsq : (β x * w - w ^ 2) ^ 2 = 0 := by
          calc
            (β x * w - w ^ 2) ^ 2 = q x w := by simp only [q]; ring
            _ = 0 := hq0
        exact eq_zero_of_pow_eq_zero hsq
      exact ⟨by linarith, hE_eq.trans hq0⟩
    · intro hqpos
      rwa [hE_eq]
  have hmφ_abs : Measurable (fun t ↦ |φ (u t)|) := continuous_abs.measurable.comp hmφ
  have hmR : Measurable (fun t ↦ Rinv (u t)) := by
    simp only [Rinv, quadInvWeight_def, quadLyapunovTheta_def]
    exact measurable_const.mul (hmφ_abs.add hmαV)
  have hmL : Measurable (fun t ↦ L (u t) (v t)) := by
    simp only [L, quadStateCost_def]
    exact (measurable_const.mul (hmφ.sub hmR)).add (measurable_const.mul hmR)
  have hmq : Measurable (fun t ↦ q (u t) (v t)) := by
    simp only [q]
    exact ((hmβ.sub hmv).pow_const 2).mul (hmv.pow_const 2)
  have hm_opt : Measurable (fun t ↦
      quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) := by
    have heq : (fun t ↦ quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) =
        fun t ↦ (β (u t) + √(β (u t) ^ 2 + 4 * m ^ 2 * (|φ (u t)| + α (V (u t))))) / 2 :=
      funext fun t ↦ quadLyapunovOptKappa_eq hm_pos
    rw [heq]
    exact (hmβ.add (((hmβ.pow_const 2).add
      (measurable_const.mul (hmφ_abs.add hmαV))).sqrt)).div_const 2
  have hmE : Measurable (fun t ↦ E_ex (u t) (v t)) := by
    simp only [E_ex, quadLyapunovDualKappa_def]
    exact ((hmv.sub hm_opt).pow_const 2).mul (((hmβ.sub hm_opt).sub hmv).pow_const 2)
  rw [quadCost_def]
  simpa only [quadStageCost_def] using
    lintegral_cost_eq_of_isCLFTrajectory hm_nonneg hL_nn hR_nn hq_nn hE_nn hid hzero
      htraj (fun t _ ↦ hV_nonneg (u t)) hV_tendsto hmL hmR hmq hmE

/-- **Inverse optimality of `κ_q*`, `β - κ_q*`, and `κ_s*`**: every asymptotically stabilizing
quadratic-CLF trajectory has cost at least `ENNReal.ofReal (2 * m * V (u 0))`, and any trajectory
selecting from `{κ_q*(u t), β(u t) - κ_q*(u t)}` (in particular `κ_q*`, `β - κ_q*`, or `κ_s*`)
attains this minimum. -/
theorem quadCost_minimal {E : Type*} (m : ℝ) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hm : 2 ≤ m) (hV_nonneg : ∀ x, 0 ≤ V x) (hα_nonneg : ∀ r ≥ 0, 0 ≤ α r)
    {u : ℝ → E} {v : ℝ → ℝ}
    (htraj : IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u v)
    (hV_tendsto : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0))
    (hmφ : Measurable (fun t ↦ φ (u t)))
    (hmβ : Measurable (fun t ↦ β (u t))) (hmv : Measurable v)
    (hmαV : Measurable (fun t ↦ α (V (u t)))) :
    ENNReal.ofReal (2 * m * V (u 0)) ≤ quadCost m V φ β α u v ∧
      ((∀ t ∈ Ioi (0 : ℝ),
          v t = quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α ∨
            v t = quadLyapunovDualKappa m (φ (u t)) (β (u t)) (V (u t)) α) →
        quadCost m V φ β α u v = ENNReal.ofReal (2 * m * V (u 0))) := by
  have hid := quadCost_eq_add_excess m V φ β α hm hV_nonneg hα_nonneg htraj hV_tendsto
    hmφ hmβ hmv hmαV
  refine ⟨hid ▸ le_self_add, fun hfb ↦ ?_⟩
  rw [hid]
  have hzero : ∫⁻ t in Ioi (0 : ℝ),
      invNonneg (quadInvWeight m (φ (u t)) (V (u t)) α) *
        ENNReal.ofReal
          ((v t - quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) ^ 2 *
            (quadLyapunovDualKappa m (φ (u t)) (β (u t)) (V (u t)) α - v t) ^ 2) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ ?_
    rcases hfb t ht with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [hzero, add_zero]

/-- **Complete minimizer characterization for `quadCost`**: an asymptotically stabilizing
quadratic-CLF trajectory attains `ENNReal.ofReal (2 * m * V (u 0))` if and only if
`v t ∈ {κ_q*(u t), β(u t) - κ_q*(u t)}` Lebesgue-almost everywhere on `(0, ∞)`. -/
theorem quadCost_eq_iff_ae_mem {E : Type*} (m : ℝ) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hm : 2 ≤ m) (hV_nonneg : ∀ x, 0 ≤ V x) (hα_nonneg : ∀ r ≥ 0, 0 ≤ α r)
    {u : ℝ → E} {v : ℝ → ℝ}
    (htraj : IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u v)
    (hV_tendsto : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0))
    (hmφ : Measurable (fun t ↦ φ (u t)))
    (hmβ : Measurable (fun t ↦ β (u t))) (hmv : Measurable v)
    (hmαV : Measurable (fun t ↦ α (V (u t)))) :
    quadCost m V φ β α u v = ENNReal.ofReal (2 * m * V (u 0)) ↔
      ∀ᵐ t ∂(volume.restrict (Ioi 0)),
        v t = quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α ∨
          v t = quadLyapunovDualKappa m (φ (u t)) (β (u t)) (V (u t)) α := by
  have hm_pos : 0 < m := by linarith
  rw [quadCost_eq_add_excess m V φ β α hm hV_nonneg hα_nonneg htraj hV_tendsto
    hmφ hmβ hmv hmαV]
  nth_rw 2 [← add_zero (ENNReal.ofReal (2 * m * V (u 0)))]
  rw [ENNReal.add_right_inj ENNReal.ofReal_ne_top]
  have hmφ_abs : Measurable (fun t ↦ |φ (u t)|) := continuous_abs.measurable.comp hmφ
  have hm_opt : Measurable (fun t ↦
      quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) := by
    have heq : (fun t ↦ quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) =
        fun t ↦ (β (u t) + √(β (u t) ^ 2 + 4 * m ^ 2 * (|φ (u t)| + α (V (u t))))) / 2 :=
      funext fun t ↦ quadLyapunovOptKappa_eq hm_pos
    rw [heq]
    exact (hmβ.add (((hmβ.pow_const 2).add
      (measurable_const.mul (hmφ_abs.add hmαV))).sqrt)).div_const 2
  have hmR : Measurable (fun t ↦ quadInvWeight m (φ (u t)) (V (u t)) α) := by
    simp only [quadInvWeight_def, quadLyapunovTheta_def]
    exact measurable_const.mul (hmφ_abs.add hmαV)
  have hm_ex : Measurable (fun t ↦
      invNonneg (quadInvWeight m (φ (u t)) (V (u t)) α) *
        ENNReal.ofReal
          ((v t - quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) ^ 2 *
            (quadLyapunovDualKappa m (φ (u t)) (β (u t)) (V (u t)) α - v t) ^ 2)) := by
    simp only [quadLyapunovDualKappa_def]
    exact (measurable_invNonneg hmR).mul (ENNReal.measurable_ofReal.comp
      (((hmv.sub hm_opt).pow_const 2).mul (((hmβ.sub hm_opt).sub hmv).pow_const 2)))
  rw [lintegral_eq_zero_iff hm_ex]
  refine eventually_congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  simp only [Pi.zero_apply]
  have hR_pos : 0 < invNonneg (quadInvWeight m (φ (u t)) (V (u t)) α) := invNonneg_pos _
  rw [mul_eq_zero, or_iff_right hR_pos.ne', ENNReal.ofReal_eq_zero]
  constructor
  · intro hle
    have hmul_zero :
        (v t - quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) ^ 2 *
          (quadLyapunovDualKappa m (φ (u t)) (β (u t)) (V (u t)) α - v t) ^ 2 = 0 :=
      le_antisymm hle (by positivity)
    rcases mul_eq_zero.mp hmul_zero with h1 | h2
    · exact Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1))
    · exact Or.inr (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)).symm
  · rintro (h1 | h2) <;> [simp [h1]; simp [h2]]

end QuadraticLyapunov

/-! ### 4. Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness for Cardano--Lyapunov inverse optimality**: on `E = ℝ` with
`V x = x ^ 6`, `φ x = 3 * x ^ 6`, `β x = 0`, `α r = 5 * r`, and `m = 2`, all standing hypotheses
of `cardanoCost_minimal` and `cardanoCost_eq_iff_ae_eq` hold, and the closed-loop trajectory
`u t = Real.exp (-(61 / 6 : ℝ) * t)` driven by `v t = κ_c*(u t) = -4 * (u t) ^ 2` satisfies
`IsCLFTrajectory` with `V (u 0) = 1 > 0`, `Tendsto (V ∘ u) atTop (𝓝 0)`, and
`cardanoCost 2 V φ β α u v = ENNReal.ofReal 4`. -/
theorem cardanoCLFWitness_trajectory :
    let V : ℝ → ℝ := fun x ↦ x ^ 6
    let φ : ℝ → ℝ := fun x ↦ 3 * x ^ 6
    let β : ℝ → ℝ := fun _ ↦ 0
    let α : ℝ → ℝ := fun r ↦ 5 * r
    let u : ℝ → ℝ := fun t ↦ Real.exp (-(61 / 6 : ℝ) * t)
    let v : ℝ → ℝ := fun t ↦ cardanoLyapunovOptKappa 2 (φ (u t)) (β (u t)) (V (u t)) α
    (∀ x ≠ 0, 0 < V x) ∧ (∀ x, 0 ≤ V x) ∧ φ 0 = 0 ∧ β 0 = 0 ∧ ODE.IsClassKInf α ∧
      V (u 0) = 1 ∧ IsCLFTrajectory V φ (fun x w ↦ β x * w + w ^ 3) u v ∧
      Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) ∧
      cardanoCost 2 V φ β α u v = ENNReal.ofReal 4 := by
  intro V φ β α u v
  have hV_pos : ∀ x ≠ 0, 0 < V x := fun x hx ↦ pow_pos (sq_pos_of_ne_zero hx) 3 |>.trans_eq
    (by ring)
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ by
    dsimp only [V]
    rw [show x ^ 6 = (x ^ 2) ^ 3 by ring]
    exact pow_nonneg (sq_nonneg x) 3
  have hα : ODE.IsClassKInf α := ODE.isClassKInf_mul_left (by norm_num)
  have hu0 : V (u 0) = 1 := by simp [V, u]
  have hv_eq : ∀ t, v t = -4 * (u t) ^ 2 := by
    intro t
    have hq : cardanoLyapunovQ (φ (u t)) (β (u t) / 2 ^ 2) (V (u t)) α = (2 * (u t) ^ 2) ^ 3 := by
      simp only [cardanoLyapunovQ_def, V, φ, β, α]
      rw [abs_of_nonneg (by positivity [hV_nn (u t)])]
      ring
    rw [show v t = cardanoLyapunovOptKappa 2 (φ (u t)) (β (u t)) (V (u t)) α from rfl,
      cardanoLyapunovOptKappa_def, cardanoLyapunovKappa_def, hq]
    dsimp only [β]
    rw [zero_div, Real.cardanoRoot_def, Real.depressedCubicRadicand_def,
      zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero]
    have hnonneg : 0 ≤ (2 * (u t) ^ 2) ^ 3 := by positivity
    rw [show (((2 * (u t) ^ 2) ^ 3) ^ 2 / 4 : ℝ) = ((2 * (u t) ^ 2) ^ 3 / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    have h1 : -((2 * (u t) ^ 2) ^ 3) / 2 + (2 * (u t) ^ 2) ^ 3 / 2 = 0 := by ring
    have h2 : -((2 * (u t) ^ 2) ^ 3) / 2 - (2 * (u t) ^ 2) ^ 3 / 2 = (-2 * (u t) ^ 2) ^ 3 := by ring
    rw [h1, h2, Real.signedCbrt_zero, Real.signedCbrt_cube, zero_add]
    ring
  have hu_cont : Continuous u :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hV_cont : ContinuousOn (fun t ↦ V (u t)) (Ici 0) :=
    (hu_cont.pow 6).continuousOn
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s ↦ V (u s)) (φ (u t) + (β (u t) * v t + v t ^ 3)) t := by
    intro t _
    have hu_d : HasDerivAt u (-(61 / 6 : ℝ) * u t) t := by
      simpa [u, Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-(61 / 6 : ℝ) * t)).comp t
          ((hasDerivAt_id t).const_mul (-(61 / 6 : ℝ)))
    have hV_d : HasDerivAt (fun s ↦ V (u s)) (6 * (u t) ^ 5 * (-(61 / 6 : ℝ) * u t)) t := by
      dsimp only [V]
      convert hu_d.pow 6 using 1
    convert hV_d using 1
    rw [hv_eq t]
    simp only [φ, β]
    ring
  have hii : ∀ T > 0,
      IntervalIntegrable (fun t ↦ φ (u t) + (β (u t) * v t + v t ^ 3)) volume 0 T := by
    intro T _
    have hcont : Continuous (fun t ↦ φ (u t) + (β (u t) * v t + v t ^ 3)) := by
      have heq : (fun t ↦ φ (u t) + (β (u t) * v t + v t ^ 3)) = fun t ↦ -61 * (u t) ^ 6 := by
        ext t
        rw [hv_eq t]
        simp only [φ, β]
        ring
      rw [heq]
      exact continuous_const.mul (hu_cont.pow 6)
    exact hcont.intervalIntegrable 0 T
  have htraj : IsCLFTrajectory V φ (fun x w ↦ β x * w + w ^ 3) u v := ⟨hV_cont, hderiv, hii⟩
  have hlim : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) := by
    have hu_lim : Tendsto u atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    simpa [V] using hu_lim.pow 6
  have hmφ : Measurable (fun t ↦ φ (u t)) := (continuous_const.mul (hu_cont.pow 6)).measurable
  have hmβ : Measurable (fun t ↦ β (u t)) := measurable_const
  have hmv : Measurable v := by
    rw [show v = fun t ↦ -4 * (u t) ^ 2 from funext hv_eq]
    exact (continuous_const.mul (hu_cont.pow 2)).measurable
  have hmαV : Measurable (fun t ↦ α (V (u t))) :=
    (continuous_const.mul (hu_cont.pow 6)).measurable
  have hmin := (cardanoCost_minimal 2 V φ β α le_rfl hV_nn
    (fun _ hr ↦ hα.isClassK.nonneg hr) htraj hlim hmφ hmβ hmv hmαV).2 (fun _ _ ↦ rfl)
  rw [hu0, show (2 : ℝ) * 2 * 1 = 4 by norm_num] at hmin
  exact ⟨hV_pos, hV_nn, by simp [φ], rfl, hα, hu0, htraj, hlim, hmin⟩

/-- **Non-vacuity and effort-reduction witness for quadratic switching control**: on `E = ℝ` with
the Pythagorean-triple parameters `V x = x ^ 2`, `φ x = 0`, `β x = 3 * x`, `α r = r`, and
`m = 2`, along `u t = Real.exp (-2 * t)` (where `β (u t) = 3 * Real.exp (-2 * t) > 0`), both the
nominal controller `v₁ t = κ_q*(u t) = 4 * Real.exp (-2 * t)` and the switching controller
`v₂ t = κ_s*(u t) = -Real.exp (-2 * t)` form valid `IsCLFTrajectory` pairs achieving the same
minimum cost `ENNReal.ofReal 4`, while `|v₂ t| = Real.exp (-2 * t) < 4 * Real.exp (-2 * t) = |v₁ t|`
for every `t ∈ ℝ`. -/
theorem quadSwitchCLFWitness_trajectories :
    let V : ℝ → ℝ := fun x ↦ x ^ 2
    let φ : ℝ → ℝ := fun _ ↦ 0
    let β : ℝ → ℝ := fun x ↦ 3 * x
    let α : ℝ → ℝ := id
    let u : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
    let v₁ : ℝ → ℝ := fun t ↦ quadLyapunovOptKappa 2 (φ (u t)) (β (u t)) (V (u t)) α
    let v₂ : ℝ → ℝ := fun t ↦ quadLyapunovSwitchKappa 2 (φ (u t)) (β (u t)) (V (u t)) α
    IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u v₁ ∧
      IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u v₂ ∧
      Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) ∧
      quadCost 2 V φ β α u v₁ = ENNReal.ofReal 4 ∧
      quadCost 2 V φ β α u v₂ = ENNReal.ofReal 4 ∧
      ∀ t, |v₂ t| < |v₁ t| := by
  intro V φ β α u v₁ v₂
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ sq_nonneg x
  have hα : ODE.IsClassKInf α := ODE.isClassKInf_id
  have hu_pos : ∀ t, 0 < u t := fun t ↦ Real.exp_pos (-2 * t)
  have hv₁_eq : ∀ t, v₁ t = 4 * u t := by
    intro t
    have hθ : quadLyapunovTheta (φ (u t)) (V (u t)) α = (u t) ^ 2 := by
      simp [quadLyapunovTheta_def, φ, V, α]
    have hrad : √(β (u t) ^ 2 + 4 * (2 : ℝ) ^ 2 * quadLyapunovTheta (φ (u t)) (V (u t)) α) =
        5 * u t := by
      rw [hθ]
      have hsq : β (u t) ^ 2 + 4 * (2 : ℝ) ^ 2 * (u t) ^ 2 = (5 * u t) ^ 2 := by
        simp only [β]
        ring
      rw [hsq, Real.sqrt_sq (by positivity [hu_pos t])]
    rw [show v₁ t = quadLyapunovOptKappa 2 (φ (u t)) (β (u t)) (V (u t)) α from rfl,
      quadLyapunovOptKappa_eq (by norm_num), hrad]
    simp only [β]
    ring
  have hv₂_eq : ∀ t, v₂ t = -u t := by
    intro t
    have hβ_pos : 0 < β (u t) := by simpa [β] using mul_pos (by norm_num : (0 : ℝ) < 3) (hu_pos t)
    have hv1t : quadLyapunovOptKappa 2 (φ (u t)) (β (u t)) (V (u t)) α = 4 * u t := hv₁_eq t
    rw [show v₂ t = quadLyapunovSwitchKappa 2 (φ (u t)) (β (u t)) (V (u t)) α from rfl,
      quadLyapunovSwitchKappa_def, ite_eq_right (not_le_of_gt hβ_pos),
      quadLyapunovDualKappa_def, hv1t]
    simp only [β]
    ring
  have hu_cont : Continuous u := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hV_cont : ContinuousOn (fun t ↦ V (u t)) (Ici 0) := (hu_cont.pow 2).continuousOn
  have hV_deriv : ∀ t, HasDerivAt (fun s ↦ V (u s)) (-4 * (u t) ^ 2) t := by
    intro t
    have hu_d : HasDerivAt u (-2 * u t) t := by
      simpa [u, Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2 : ℝ))
    dsimp only [V]
    convert hu_d.pow 2 using 1
    ring
  have htraj₁ : IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u v₁ := by
    refine ⟨hV_cont, fun t _ ↦ ?_, fun T _ ↦ ?_⟩
    · convert hV_deriv t using 1
      rw [hv₁_eq t]
      simp only [φ, β]
      ring
    · have heq : (fun t ↦ φ (u t) + (β (u t) * v₁ t - v₁ t ^ 2)) = fun t ↦ -4 * (u t) ^ 2 := by
        ext t
        rw [hv₁_eq t]
        simp only [φ, β]
        ring
      rw [heq]
      exact (continuous_const.mul (hu_cont.pow 2)).intervalIntegrable 0 T
  have htraj₂ : IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u v₂ := by
    refine ⟨hV_cont, fun t _ ↦ ?_, fun T _ ↦ ?_⟩
    · convert hV_deriv t using 1
      rw [hv₂_eq t]
      simp only [φ, β]
      ring
    · have heq : (fun t ↦ φ (u t) + (β (u t) * v₂ t - v₂ t ^ 2)) = fun t ↦ -4 * (u t) ^ 2 := by
        ext t
        rw [hv₂_eq t]
        simp only [φ, β]
        ring
      rw [heq]
      exact (continuous_const.mul (hu_cont.pow 2)).intervalIntegrable 0 T
  have hlim : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) := by
    have hu_lim : Tendsto u atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    simpa [V] using hu_lim.pow 2
  have hmφ : Measurable (fun t ↦ φ (u t)) := measurable_const
  have hmβ : Measurable (fun t ↦ β (u t)) := (continuous_const.mul hu_cont).measurable
  have hmαV : Measurable (fun t ↦ α (V (u t))) := (hu_cont.pow 2).measurable
  have hmv₁ : Measurable v₁ := by
    rw [show v₁ = fun t ↦ 4 * u t from funext hv₁_eq]
    exact (continuous_const.mul hu_cont).measurable
  have hmv₂ : Measurable v₂ := by
    rw [show v₂ = fun t ↦ -u t from funext hv₂_eq]
    exact hu_cont.neg.measurable
  have hu0 : (2 : ℝ) * 2 * V (u 0) = 4 := by
    dsimp only [V, u]
    norm_num
  have hc₁ : quadCost 2 V φ β α u v₁ = ENNReal.ofReal 4 := by
    rw [← hu0]
    exact (quadCost_minimal 2 V φ β α le_rfl hV_nn
      (fun _ hr ↦ hα.isClassK.nonneg hr) htraj₁ hlim hmφ hmβ hmv₁ hmαV).2
      (fun _ _ ↦ Or.inl rfl)
  have hc₂ : quadCost 2 V φ β α u v₂ = ENNReal.ofReal 4 := by
    rw [← hu0]
    refine (quadCost_minimal 2 V φ β α le_rfl hV_nn
      (fun _ hr ↦ hα.isClassK.nonneg hr) htraj₂ hlim hmφ hmβ hmv₂ hmαV).2 fun t _ ↦ ?_
    have hβ_pos : 0 < β (u t) := by simpa [β] using mul_pos (by norm_num : (0 : ℝ) < 3) (hu_pos t)
    exact Or.inr (by
      dsimp only [v₂]
      rw [quadLyapunovSwitchKappa_def, ite_eq_right (not_le_of_gt hβ_pos)])
  have heff : ∀ t, |v₂ t| < |v₁ t| := by
    intro t
    rw [hv₁_eq t, hv₂_eq t, abs_neg, abs_mul, abs_of_pos (hu_pos t),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [hu_pos t]
  exact ⟨htraj₁, htraj₂, hlim, hc₁, hc₂, heff⟩

/-- **Sharpness of `2 ≤ m` for `cardanoStateCost`**: at `m = 1 < 2`, `cardanoStateCost` can be
strictly negative (`cardanoStateCost 1 1 0 0 id = -1 < 0`). -/
theorem sharpness_cardanoStateCost_m_lt_two :
    cardanoStateCost 1 1 0 0 id = -1 ∧ cardanoStateCost 1 1 0 0 id < 0 := by
  have h : cardanoStateCost 1 1 0 0 id = -1 := by
    simp [cardanoStateCost_def, cardanoInvWeight_def, cardanoLyapunovQ_def]
    norm_num
  exact ⟨h, by linarith⟩

/-- **Sharpness of `2 ≤ m` for `quadStateCost`**: at `m = 1 < 2`, `quadStateCost` can be strictly
negative (`quadStateCost 1 1 0 id = -1 < 0`). -/
theorem sharpness_quadStateCost_m_lt_two :
    quadStateCost 1 1 0 id = -1 ∧ quadStateCost 1 1 0 id < 0 := by
  have h : quadStateCost 1 1 0 id = -1 := by
    simp [quadStateCost_def, quadInvWeight_def, quadLyapunovTheta_def]
    norm_num
  exact ⟨h, by linarith⟩

/-- **Sharpness of `0 < α vVal ∨ β = 0` in `depressedCubic_cardano_eq_zero_iff`**: when `β = -3`
and `α vVal = 0` (`m = 2, φ = 0`), the depressed cubic `v ^ 3 + β * v - β * κ_c* - (κ_c*) ^ 3 = 0`
admits both `v = -2 = κ_c*` and the distinct real root `v = 1 ≠ -2`. -/
theorem sharpness_depressedCubic_two_roots_of_degenerate :
    let vstar : ℝ := cardanoLyapunovOptKappa 2 0 (-3) 0 id
    vstar = -2 ∧
      ((1 : ℝ) ^ 3 + (-3) * 1 - (-3) * vstar - vstar ^ 3 = 0) ∧
      ((1 : ℝ) ≠ vstar) := by
  intro vstar
  have hq : cardanoLyapunovQ 0 ((-3 : ℝ) / 2 ^ 2) 0 id = 1 / 4 := by
    rw [cardanoLyapunovQ_def]
    have habs : |(-3 : ℝ) / 2 ^ 2| = 3 / 4 := by norm_num
    have hpow : ((3 : ℝ) / 4) ^ ((3 : ℝ) / 2) = 3 * √3 / 8 := by
      calc
        ((3 : ℝ) / 4) ^ ((3 : ℝ) / 2)
            = ((3 : ℝ) / 4) ^ (1 + (1 : ℝ) / 2) := by norm_num
        _ = (3 / 4) * ((3 : ℝ) / 4) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one]
        _ = (3 / 4) * (√3 / √4) := by
              rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
        _ = (3 / 4) * (√3 / 2) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ = 3 * √3 / 8 := by ring
    rw [abs_zero, zero_add, habs, hpow, id_eq, add_zero]
    have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hvstar : vstar = -2 := by
    rw [show vstar = cardanoLyapunovOptKappa 2 0 (-3) 0 id from rfl,
      cardanoLyapunovOptKappa_def, cardanoLyapunovKappa_def, hq, Real.cardanoRoot_def]
    have hrad : Real.depressedCubicRadicand ((-3 : ℝ) / 2 ^ 2) (1 / 4) = 0 := by
      rw [Real.depressedCubicRadicand_def]
      norm_num
    rw [hrad, Real.sqrt_zero, add_zero, sub_zero]
    have hneg : -(1 / 4 : ℝ) / 2 = (-1 / 2 : ℝ) ^ 3 := by norm_num
    rw [hneg, Real.signedCbrt_cube]
    norm_num
  refine ⟨hvstar, ?_, ?_⟩ <;> rw [hvstar] <;> norm_num

/-- **Sharpness of `0 < m` in `abs_quadLyapunovSwitchKappa_eq_min`**: at `m = 0` (`φ = 0`, `β = 1`,
`vVal = 1`, `α = id`), `κ_q* = 0`, `β - κ_q* = 1`, and `κ_s* = 1`, so `|κ_s*| = 1 ≠ 0`. -/
theorem sharpness_quadLyapunovSwitchKappa_m_zero :
    |quadLyapunovSwitchKappa 0 0 1 1 id| = 1 ∧
      min |quadLyapunovOptKappa 0 0 1 1 id| |quadLyapunovDualKappa 0 0 1 1 id| = 0 := by
  have h1 : quadLyapunovOptKappa 0 0 1 1 id = 0 := by simp [quadLyapunovOptKappa_def]
  have h2 : quadLyapunovDualKappa 0 0 1 1 id = 1 := by simp [quadLyapunovDualKappa_def, h1]
  have h3 : quadLyapunovSwitchKappa 0 0 1 1 id = 1 := by
    rw [quadLyapunovSwitchKappa_def, ite_eq_right (by norm_num), h2]
  simp [h1, h2, h3]

end Witnesses

end Dynamics
