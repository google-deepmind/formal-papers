/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Whole-Line Green's Kernel and Resolvent Operator for `-u'' - v u' + α u = h`

This module constructs under standard Lean axioms the characteristic roots, Green's kernel,
and whole-line resolvent integral operator for the constant-coefficient second-order elliptic
equation with drift
$$-u''(x) - v u'(x) + \alpha u(x) = h(x) \qquad (x \in \mathbb{R}, \; v \in \mathbb{R}, \;
\alpha > 0).$$

## Main declarations

* **Characteristic roots and decay rate**: `ODE.driftGap`, `ODE.driftRootNeg`,
  `ODE.driftRootPos`, `ODE.driftDecayRate`, together with positivity, sign, Vieta,
  characteristic-polynomial, and reflection identities.
* **Green's kernel**: `ODE.driftGreenKernel`, nonnegativity/strict positivity, continuity
  (`ODE.continuous_driftGreenKernel`), exponential decay bound
  (`ODE.driftGreenKernel_le_exp_neg_decayRate`), integrability (`ODE.integrable_driftGreenKernel`),
  and exact integral formulas (`ODE.integral_driftGreenKernel`,
  `ODE.integral_driftGreenKernel_mul_exp_abs`).
* **Whole-line resolvent operator**: `ODE.driftResolvent`, integrability for subcritical
  exponentially bounded forcing (`ODE.integrable_driftGreenKernel_mul_of_abs_le_exp`), linearity,
  monotonicity (`ODE.driftResolvent_mono`), constant evaluation (`ODE.driftResolvent_const`),
  uniform bound `‖h‖ / α` (`ODE.abs_driftResolvent_le_of_bound`), exponential-decay preservation
  (`ODE.abs_driftResolvent_le_expDecay`), `C²` regularity
  (`ODE.contDiff_driftResolvent_of_abs_le_exp`), uniform gradient bound `(2 / driftGap v α) * M`
  (`ODE.abs_deriv_driftResolvent_le_of_bound`), exact differential equation
  (`ODE.ode_driftResolvent_of_abs_le_exp`), and the `BoundedContinuousFunction` map
  `ODE.driftResolventBCF` (`α⁻¹`-Lipschitz in `h` and globally Lipschitz in `x`).

## References

* Léna Kläy, Léo Girardin, Vincent Calvez, Florence Débarre, *Pulled, pushed or failed: the
  demographic impact of a gene drive can change the nature of its spatial spread*,
  arXiv:2210.13935 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction NNReal

namespace ODE

/-! ### 1. Characteristic Roots and Spectral Gap -/

section Roots

/-- Spectral gap `√(v² + 4 α)` separating the characteristic roots of `-u'' - v u' + α u = 0`. -/
def driftGap (v α : ℝ) : ℝ := Real.sqrt (v ^ 2 + 4 * α)

theorem driftGap_def (v α : ℝ) : driftGap v α = Real.sqrt (v ^ 2 + 4 * α) := rfl

/-- Negative characteristic root `(-v - √(v² + 4 α)) / 2` of `λ² + v λ - α = 0`. -/
def driftRootNeg (v α : ℝ) : ℝ := (-v - driftGap v α) / 2

theorem driftRootNeg_def (v α : ℝ) : driftRootNeg v α = (-v - driftGap v α) / 2 := rfl

/-- Positive characteristic root `(-v + √(v² + 4 α)) / 2` of `λ² + v λ - α = 0`. -/
def driftRootPos (v α : ℝ) : ℝ := (-v + driftGap v α) / 2

theorem driftRootPos_def (v α : ℝ) : driftRootPos v α = (-v + driftGap v α) / 2 := rfl

/-- Exponential decay rate `min (-λ⁻) λ⁺` of the Green's kernel for `-u'' - v u' + α u = 0`. -/
def driftDecayRate (v α : ℝ) : ℝ := min (-driftRootNeg v α) (driftRootPos v α)

theorem driftDecayRate_def (v α : ℝ) :
    driftDecayRate v α = min (-driftRootNeg v α) (driftRootPos v α) := rfl

/-- Nonnegativity of `ODE.driftGap`. -/
theorem driftGap_nonneg (v α : ℝ) : 0 ≤ driftGap v α := Real.sqrt_nonneg _

/-- Strict positivity of `ODE.driftGap` when `0 < α`. -/
theorem driftGap_pos {v α : ℝ} (hα : 0 < α) : 0 < driftGap v α :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v])

/-- Square identity `(driftGap v α)² = v² + 4 α` when `0 ≤ α`. -/
theorem driftGap_sq {v α : ℝ} (hα : 0 ≤ α) : driftGap v α ^ 2 = v ^ 2 + 4 * α :=
  Real.sq_sqrt (by nlinarith [sq_nonneg v])

/-- Strict inequality `|v| < driftGap v α` when `0 < α`. -/
theorem abs_lt_driftGap {v α : ℝ} (hα : 0 < α) : |v| < driftGap v α := by
  have hsq : |v| ^ 2 < driftGap v α ^ 2 := by
    rw [sq_abs, driftGap_sq hα.le]
    linarith
  exact (sq_lt_sq₀ (abs_nonneg v) (driftGap_nonneg v α)).mp hsq

/-- Strict negativity of `ODE.driftRootNeg` when `0 < α`. -/
theorem driftRootNeg_neg {v α : ℝ} (hα : 0 < α) : driftRootNeg v α < 0 := by
  have h := abs_lt_driftGap (v := v) hα
  rw [abs_lt] at h
  rw [driftRootNeg_def]
  linarith

/-- Strict positivity of `ODE.driftRootPos` when `0 < α`. -/
theorem driftRootPos_pos {v α : ℝ} (hα : 0 < α) : 0 < driftRootPos v α := by
  have h := abs_lt_driftGap (v := v) hα
  rw [abs_lt] at h
  rw [driftRootPos_def]
  linarith

/-- Separation identity `λ⁺ - λ⁻ = driftGap v α`. -/
theorem driftRootPos_sub_driftRootNeg (v α : ℝ) :
    driftRootPos v α - driftRootNeg v α = driftGap v α := by
  rw [driftRootPos_def, driftRootNeg_def]
  ring

/-- Vieta sum identity `λ⁺ + λ⁻ = -v`. -/
theorem driftRootPos_add_driftRootNeg (v α : ℝ) :
    driftRootPos v α + driftRootNeg v α = -v := by
  rw [driftRootPos_def, driftRootNeg_def]
  ring

/-- Vieta product identity `λ⁺ * λ⁻ = -α` when `0 ≤ α`. -/
theorem driftRootPos_mul_driftRootNeg {v α : ℝ} (hα : 0 ≤ α) :
    driftRootPos v α * driftRootNeg v α = -α := by
  rw [driftRootPos_def, driftRootNeg_def]
  have hsq : driftGap v α ^ 2 = v ^ 2 + 4 * α := driftGap_sq hα
  nlinarith

/-- Characteristic equation `(λ⁻)² + v * λ⁻ - α = 0` when `0 ≤ α`. -/
theorem driftRootNeg_sq_add_mul_sub {v α : ℝ} (hα : 0 ≤ α) :
    driftRootNeg v α ^ 2 + v * driftRootNeg v α - α = 0 := by
  rw [driftRootNeg_def]
  have hsq : driftGap v α ^ 2 = v ^ 2 + 4 * α := driftGap_sq hα
  nlinarith

/-- Characteristic equation `(λ⁺)² + v * λ⁺ - α = 0` when `0 ≤ α`. -/
theorem driftRootPos_sq_add_mul_sub {v α : ℝ} (hα : 0 ≤ α) :
    driftRootPos v α ^ 2 + v * driftRootPos v α - α = 0 := by
  rw [driftRootPos_def]
  have hsq : driftGap v α ^ 2 = v ^ 2 + 4 * α := driftGap_sq hα
  nlinarith

/-- Strict positivity of `ODE.driftDecayRate` when `0 < α`. -/
theorem driftDecayRate_pos {v α : ℝ} (hα : 0 < α) : 0 < driftDecayRate v α :=
  lt_min (neg_pos.mpr (driftRootNeg_neg hα)) (driftRootPos_pos hα)

/-- Upper bound `driftDecayRate v α ≤ -driftRootNeg v α`. -/
theorem driftDecayRate_le_neg_driftRootNeg (v α : ℝ) :
    driftDecayRate v α ≤ -driftRootNeg v α :=
  min_le_left _ _

/-- Upper bound `driftDecayRate v α ≤ driftRootPos v α`. -/
theorem driftDecayRate_le_driftRootPos (v α : ℝ) :
    driftDecayRate v α ≤ driftRootPos v α :=
  min_le_right _ _

/-- Closed formula `driftDecayRate v α = (driftGap v α - |v|) / 2`. -/
theorem driftDecayRate_eq_half_sub_abs (v α : ℝ) :
    driftDecayRate v α = (driftGap v α - |v|) / 2 := by
  rw [driftDecayRate_def, driftRootNeg_def, driftRootPos_def]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv, min_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos hv, min_eq_left (by linarith)]
    ring

/-- Reciprocal root-sum identity `(-λ⁻)⁻¹ + (λ⁺)⁻¹ = driftGap v α / α` when `0 < α`. -/
theorem inv_neg_driftRootNeg_add_inv_driftRootPos {v α : ℝ} (hα : 0 < α) :
    (-driftRootNeg v α)⁻¹ + (driftRootPos v α)⁻¹ = driftGap v α / α := by
  have hneg : -driftRootNeg v α ≠ 0 := (neg_pos.mpr (driftRootNeg_neg hα)).ne'
  have hpos : driftRootPos v α ≠ 0 := (driftRootPos_pos hα).ne'
  have hprod : (-driftRootNeg v α) * driftRootPos v α = α := by
    linarith [driftRootPos_mul_driftRootNeg (v := v) hα.le]
  have hsum : driftRootPos v α + (-driftRootNeg v α) = driftGap v α := by
    linarith [driftRootPos_sub_driftRootNeg v α]
  refine (eq_div_iff hα.ne').mpr ?_
  calc
    ((-driftRootNeg v α)⁻¹ + (driftRootPos v α)⁻¹) * α
        = ((-driftRootNeg v α)⁻¹ + (driftRootPos v α)⁻¹) *
            ((-driftRootNeg v α) * driftRootPos v α) := by rw [hprod]
    _ = ((-driftRootNeg v α)⁻¹ * (-driftRootNeg v α)) * driftRootPos v α +
            (-driftRootNeg v α) * ((driftRootPos v α)⁻¹ * driftRootPos v α) := by ring
    _ = driftGap v α := by
      rw [inv_mul_cancel₀ hneg, inv_mul_cancel₀ hpos, one_mul, mul_one]
      exact hsum

@[simp]
theorem driftGap_neg (v α : ℝ) : driftGap (-v) α = driftGap v α := by
  simp only [driftGap_def, neg_sq]

@[simp]
theorem driftRootNeg_neg_drift (v α : ℝ) : driftRootNeg (-v) α = -driftRootPos v α := by
  rw [driftRootNeg_def, driftRootPos_def, driftGap_neg]
  ring

@[simp]
theorem driftRootPos_neg_drift (v α : ℝ) : driftRootPos (-v) α = -driftRootNeg v α := by
  rw [driftRootPos_def, driftRootNeg_def, driftGap_neg]
  ring

@[simp]
theorem driftDecayRate_neg_drift (v α : ℝ) : driftDecayRate (-v) α = driftDecayRate v α := by
  simp only [driftDecayRate_def, driftRootNeg_neg_drift, driftRootPos_neg_drift, neg_neg, min_comm]

end Roots

/-! ### 2. Green's Kernel -/

section Kernel

/-- Whole-line Green's kernel for `-u'' - v u' + α u = h`:
`G_{v, α}(r) = (driftGap v α)⁻¹ * exp (λ⁻ r)` for `r ≥ 0` and
`(driftGap v α)⁻¹ * exp (λ⁺ r)` for `r < 0`. -/
def driftGreenKernel (v α r : ℝ) : ℝ :=
  (driftGap v α)⁻¹ *
    (if 0 ≤ r then Real.exp (driftRootNeg v α * r) else Real.exp (driftRootPos v α * r))

theorem driftGreenKernel_def (v α : ℝ) :
    driftGreenKernel v α = fun r ↦
      (driftGap v α)⁻¹ *
        (if 0 ≤ r then Real.exp (driftRootNeg v α * r) else Real.exp (driftRootPos v α * r)) :=
  rfl

@[simp, grind =]
theorem driftGreenKernel_apply (v α r : ℝ) :
    driftGreenKernel v α r =
      (driftGap v α)⁻¹ *
        (if 0 ≤ r then Real.exp (driftRootNeg v α * r) else Real.exp (driftRootPos v α * r)) :=
  rfl

/-- Kernel formula on `[0, ∞)`. -/
theorem driftGreenKernel_of_nonneg (v α : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    driftGreenKernel v α r = (driftGap v α)⁻¹ * Real.exp (driftRootNeg v α * r) := by
  simp [hr]

/-- Kernel formula on `(-∞, 0)`. -/
theorem driftGreenKernel_of_neg (v α : ℝ) {r : ℝ} (hr : r < 0) :
    driftGreenKernel v α r = (driftGap v α)⁻¹ * Real.exp (driftRootPos v α * r) := by
  simp [hr.not_ge]

theorem driftGreenKernel_zero (v α : ℝ) :
    driftGreenKernel v α 0 = (driftGap v α)⁻¹ := by
  simp [driftGreenKernel_apply]

/-- Nonnegativity of `ODE.driftGreenKernel` for all `v, α, r : ℝ`. -/
theorem driftGreenKernel_nonneg (v α r : ℝ) : 0 ≤ driftGreenKernel v α r := by
  rw [driftGreenKernel_apply]
  refine mul_nonneg (inv_nonneg.mpr (driftGap_nonneg v α)) ?_
  split_ifs <;> exact (Real.exp_pos _).le

/-- Strict positivity of `ODE.driftGreenKernel` when `0 < α`. -/
theorem driftGreenKernel_pos {v α : ℝ} (hα : 0 < α) (r : ℝ) : 0 < driftGreenKernel v α r := by
  rw [driftGreenKernel_apply]
  refine mul_pos (inv_pos.mpr (driftGap_pos hα)) ?_
  split_ifs <;> exact Real.exp_pos _

/-- Continuity of `ODE.driftGreenKernel v α` on `ℝ` (the two branches match at `0`). -/
theorem continuous_driftGreenKernel (v α : ℝ) : Continuous (driftGreenKernel v α) := by
  rw [driftGreenKernel_def]
  refine continuous_const.mul (continuous_if_le continuous_const continuous_id
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ?_)
  intro r hr
  have hr0 : r = 0 := hr.symm
  simp [hr0]

/-- Two-sided exponential decay bound
`G_{v, α}(r) ≤ (driftGap v α)⁻¹ * exp (-driftDecayRate v α * |r|)`. -/
theorem driftGreenKernel_le_exp_neg_decayRate (v α r : ℝ) :
    driftGreenKernel v α r ≤ (driftGap v α)⁻¹ * Real.exp (-driftDecayRate v α * |r|) := by
  rw [driftGreenKernel_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (driftGap_nonneg v α))
  split_ifs with hr
  · rw [Real.exp_le_exp, abs_of_nonneg hr]
    have hle : driftRootNeg v α ≤ -driftDecayRate v α := by
      linarith [driftDecayRate_le_neg_driftRootNeg v α]
    exact mul_le_mul_of_nonneg_right hle hr
  · have hr' : r < 0 := lt_of_not_ge hr
    rw [Real.exp_le_exp, abs_of_neg hr', mul_neg, neg_mul, neg_neg]
    exact mul_le_mul_of_nonpos_right (driftDecayRate_le_driftRootPos v α) hr'.le

/-- Weighted exponential bound for `G_{v, α}(r) * exp (ρ * |r|)`. -/
theorem driftGreenKernel_mul_exp_abs_le (v α ρ r : ℝ) :
    driftGreenKernel v α r * Real.exp (ρ * |r|) ≤
      (driftGap v α)⁻¹ * Real.exp (-(driftDecayRate v α - ρ) * |r|) := by
  calc
    driftGreenKernel v α r * Real.exp (ρ * |r|)
        ≤ ((driftGap v α)⁻¹ * Real.exp (-driftDecayRate v α * |r|)) * Real.exp (ρ * |r|) :=
      mul_le_mul_of_nonneg_right (driftGreenKernel_le_exp_neg_decayRate v α r) (Real.exp_pos _).le
    _ = (driftGap v α)⁻¹ * Real.exp (-(driftDecayRate v α - ρ) * |r|) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Integrability of `r ↦ G_{v, α}(r) * exp (ρ * |r|)` for every subcritical rate
`ρ < driftDecayRate v α`. -/
theorem integrable_driftGreenKernel_mul_exp_abs {v α ρ : ℝ}
    (hρ : ρ < driftDecayRate v α) :
    Integrable (fun r : ℝ ↦ driftGreenKernel v α r * Real.exp (ρ * |r|)) := by
  have ha : 0 < driftDecayRate v α - ρ := sub_pos.mpr hρ
  have hdom : Integrable (fun r : ℝ ↦
      (driftGap v α)⁻¹ * Real.exp (-(driftDecayRate v α - ρ) * |r|)) := by
    simpa only [neg_mul] using (TauCeti.integrable_exp_neg_mul_abs ha).const_mul (driftGap v α)⁻¹
  refine hdom.mono' (((continuous_driftGreenKernel v α).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable) ?_
  filter_upwards with r
  rw [Real.norm_of_nonneg (mul_nonneg (driftGreenKernel_nonneg v α r) (Real.exp_pos _).le)]
  exact driftGreenKernel_mul_exp_abs_le v α ρ r

/-- Integrability of `ODE.driftGreenKernel v α` on `ℝ` when `0 < α`. -/
theorem integrable_driftGreenKernel {v α : ℝ} (hα : 0 < α) :
    Integrable (driftGreenKernel v α) := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    @integrable_driftGreenKernel_mul_exp_abs v α 0 (driftDecayRate_pos hα)

/-- Exact weighted kernel integral for every subcritical rate `ρ < driftDecayRate v α`. -/
theorem integral_driftGreenKernel_mul_exp_abs {v α ρ : ℝ} (hρ : ρ < driftDecayRate v α) :
    ∫ r : ℝ, driftGreenKernel v α r * Real.exp (ρ * |r|) =
      (driftGap v α)⁻¹ * ((-driftRootNeg v α - ρ)⁻¹ + (driftRootPos v α - ρ)⁻¹) := by
  have hint := integrable_driftGreenKernel_mul_exp_abs hρ
  have hneg : 0 < driftRootPos v α - ρ :=
    sub_pos.mpr (lt_of_lt_of_le hρ (driftDecayRate_le_driftRootPos v α))
  have hpos : driftRootNeg v α + ρ < 0 := by
    linarith [driftDecayRate_le_neg_driftRootNeg v α]
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (hint.integrableOn (s := Iic 0))
    (hint.integrableOn (s := Ioi 0))
  have hIic : (∫ r in Iic (0 : ℝ), driftGreenKernel v α r * Real.exp (ρ * |r|)) =
      (driftGap v α)⁻¹ * (driftRootPos v α - ρ)⁻¹ := by
    have hcongr : Set.EqOn (fun r : ℝ ↦ driftGreenKernel v α r * Real.exp (ρ * |r|))
        (fun r : ℝ ↦ (driftGap v α)⁻¹ * Real.exp ((driftRootPos v α - ρ) * r)) (Iic 0) := by
      intro r hr
      dsimp only
      rcases lt_or_eq_of_le hr with hrlt | rfl
      · rw [driftGreenKernel_of_neg v α hrlt, abs_of_neg hrlt, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      · simp
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      integral_exp_mul_Iic hneg 0, mul_zero, Real.exp_zero, one_div]
  have hIoi : (∫ r in Ioi (0 : ℝ), driftGreenKernel v α r * Real.exp (ρ * |r|)) =
      (driftGap v α)⁻¹ * (-driftRootNeg v α - ρ)⁻¹ := by
    have hcongr : Set.EqOn (fun r : ℝ ↦ driftGreenKernel v α r * Real.exp (ρ * |r|))
        (fun r : ℝ ↦ (driftGap v α)⁻¹ * Real.exp ((driftRootNeg v α + ρ) * r)) (Ioi 0) := by
      intro r hr
      have hr0 : 0 ≤ r := (Set.mem_Ioi.mp hr).le
      dsimp only
      rw [driftGreenKernel_of_nonneg v α hr0, abs_of_nonneg hr0, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_exp_mul_Ioi hpos 0, mul_zero, Real.exp_zero, neg_div, div_eq_mul_inv, one_mul]
    congr 1
    have hpos_ne : driftRootNeg v α + ρ ≠ 0 := hpos.ne
    have hsub_ne : -driftRootNeg v α - ρ ≠ 0 := by linarith
    field_simp [hpos_ne, hsub_ne]
    ring
  rw [← hsplit, hIic, hIoi]
  ring

/-- Exact whole-line integral `∫ r, driftGreenKernel v α r = α⁻¹` when `0 < α`. -/
theorem integral_driftGreenKernel {v α : ℝ} (hα : 0 < α) :
    ∫ r : ℝ, driftGreenKernel v α r = α⁻¹ := by
  have h := @integral_driftGreenKernel_mul_exp_abs v α 0 (driftDecayRate_pos hα)
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero] at h
  rw [h, inv_neg_driftRootNeg_add_inv_driftRootPos hα, ← mul_div_assoc,
    inv_mul_cancel₀ (driftGap_pos hα).ne', one_div]

end Kernel

/-! ### 3. Whole-Line Resolvent Operator -/

section Resolvent

/-- Whole-line resolvent convolution operator `(G_{v, α} * h)(x) = ∫ t, G_{v, α}(x - t) h(t) dt`
solving `-u'' - v u' + α u = h` for `α > 0`. -/
def driftResolvent (v α : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, driftGreenKernel v α (x - t) * h t

theorem driftResolvent_def (v α : ℝ) (h : ℝ → ℝ) :
    driftResolvent v α h = fun x ↦ ∫ t : ℝ, driftGreenKernel v α (x - t) * h t := rfl

@[simp, grind =]
theorem driftResolvent_apply (v α : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    driftResolvent v α h x = ∫ t : ℝ, driftGreenKernel v α (x - t) * h t := rfl

/-- Integrability of `t ↦ G_{v, α}(x - t) * h t` when `|h t| ≤ C * exp (μ * |t|)` for any
subcritical rate `μ < driftDecayRate v α` and `0 < α`. -/
theorem integrable_driftGreenKernel_mul_of_abs_le_exp {v α C μ : ℝ} (hα : 0 < α)
    (hμ : μ < driftDecayRate v α) {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) (x : ℝ) :
    Integrable (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h t) := by
  set μ' : ℝ := max μ 0
  have hμ'0 : 0 ≤ μ' := le_max_right μ 0
  have hμ' : μ' < driftDecayRate v α := max_lt hμ (driftDecayRate_pos hα)
  have hC : 0 ≤ C := by
    have h0 := hbdd 0
    simpa using (abs_nonneg (h 0)).trans h0
  have hker : Integrable (fun t : ℝ ↦
      driftGreenKernel v α (x - t) * Real.exp (μ' * |x - t|)) :=
    (integrable_driftGreenKernel_mul_exp_abs hμ').comp_sub_left x
  have hdom : Integrable (fun t : ℝ ↦
      (C * Real.exp (μ' * |x|)) *
        (driftGreenKernel v α (x - t) * Real.exp (μ' * |x - t|))) :=
    hker.const_mul _
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h t) volume :=
    (((continuous_driftGreenKernel v α).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hm
  refine hdom.mono' hmeas (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (driftGreenKernel_nonneg v α (x - t))]
  have htri : |t| ≤ |x| + |x - t| := by
    calc
      |t| = |x - (x - t)| := by ring_nf
      _ ≤ |x| + |x - t| := abs_sub _ _
  have hht : |h t| ≤ C * Real.exp (μ' * |x|) * Real.exp (μ' * |x - t|) := by
    calc
      |h t| ≤ C * Real.exp (μ * |t|) := hbdd t
      _ ≤ C * Real.exp (μ' * |t|) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left μ 0) (abs_nonneg t))) hC
      _ ≤ C * Real.exp (μ' * (|x| + |x - t|)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hμ'0)) hC
      _ = C * Real.exp (μ' * |x|) * Real.exp (μ' * |x - t|) := by
        rw [mul_add, Real.exp_add, mul_assoc]
  calc
    driftGreenKernel v α (x - t) * |h t|
        ≤ driftGreenKernel v α (x - t) * (C * Real.exp (μ' * |x|) * Real.exp (μ' * |x - t|)) :=
      mul_le_mul_of_nonneg_left hht (driftGreenKernel_nonneg v α (x - t))
    _ = (C * Real.exp (μ' * |x|)) * (driftGreenKernel v α (x - t) * Real.exp (μ' * |x - t|)) := by
      ring

/-- Integrability of `t ↦ G_{v, α}(x - t) * h t` for uniformly bounded `h`. -/
theorem integrable_driftGreenKernel_mul_of_bound {v α M : ℝ} (hα : 0 < α) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) (hbdd : ∀ t : ℝ, |h t| ≤ M) (x : ℝ) :
    Integrable (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h t) :=
  integrable_driftGreenKernel_mul_of_abs_le_exp hα (driftDecayRate_pos hα) hm
    (fun t ↦ by simpa using hbdd t) x

theorem driftResolvent_zero (v α x : ℝ) : driftResolvent v α 0 x = 0 := by
  simp [driftResolvent_apply]

/-- Scaling invariance of `ODE.driftResolvent`. -/
theorem driftResolvent_const_mul (v α c : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    driftResolvent v α (fun t ↦ c * h t) x = c * driftResolvent v α h x := by
  simp only [driftResolvent_apply]
  rw [← integral_const_mul]
  congr 1
  ext t
  ring

theorem driftResolvent_smul (v α c : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    driftResolvent v α (c • h) x = c * driftResolvent v α h x :=
  driftResolvent_const_mul v α c h x

theorem driftResolvent_neg (v α : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    driftResolvent v α (-h) x = -driftResolvent v α h x := by
  simpa using driftResolvent_const_mul v α (-1) h x

/-- Additivity of `ODE.driftResolvent` when both kernel products are integrable. -/
theorem driftResolvent_add {v α : ℝ} {h₁ h₂ : ℝ → ℝ} {x : ℝ}
    (hi₁ : Integrable (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h₁ t))
    (hi₂ : Integrable (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h₂ t)) :
    driftResolvent v α (h₁ + h₂) x = driftResolvent v α h₁ x + driftResolvent v α h₂ x := by
  simp only [driftResolvent_apply, Pi.add_apply, mul_add]
  exact integral_add hi₁ hi₂

/-- Subtractivity of `ODE.driftResolvent` when both kernel products are integrable. -/
theorem driftResolvent_sub {v α : ℝ} {h₁ h₂ : ℝ → ℝ} {x : ℝ}
    (hi₁ : Integrable (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h₁ t))
    (hi₂ : Integrable (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h₂ t)) :
    driftResolvent v α (h₁ - h₂) x = driftResolvent v α h₁ x - driftResolvent v α h₂ x := by
  simp only [driftResolvent_apply, Pi.sub_apply, mul_sub]
  exact integral_sub hi₁ hi₂

/-- Pointwise monotonicity of `ODE.driftResolvent` when `h₁ ≤ h₂` and both products are
integrable. -/
theorem driftResolvent_mono {v α : ℝ} {h₁ h₂ : ℝ → ℝ} {x : ℝ}
    (hi₁ : Integrable (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h₁ t))
    (hi₂ : Integrable (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h₂ t))
    (hle : ∀ t : ℝ, h₁ t ≤ h₂ t) :
    driftResolvent v α h₁ x ≤ driftResolvent v α h₂ x := by
  refine integral_mono hi₁ hi₂ fun t ↦ ?_
  exact mul_le_mul_of_nonneg_left (hle t) (driftGreenKernel_nonneg v α (x - t))

/-- Exact evaluation of `ODE.driftResolvent` on constant forcing functions. -/
theorem driftResolvent_const {v α : ℝ} (hα : 0 < α) (c x : ℝ) :
    driftResolvent v α (fun _ ↦ c) x = c / α := by
  simp only [driftResolvent_apply, mul_comm _ c, integral_const_mul,
    integral_sub_left_eq_self (driftGreenKernel v α) volume x, integral_driftGreenKernel hα]
  ring

/-- Uniform supremum bound `|driftResolvent v α h x| ≤ M / α` for bounded `h`. -/
theorem abs_driftResolvent_le_of_bound {v α M : ℝ} (hα : 0 < α) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) (hbdd : ∀ t : ℝ, |h t| ≤ M) (x : ℝ) :
    |driftResolvent v α h x| ≤ M / α := by
  rw [driftResolvent_apply]
  have hint : Integrable (fun t : ℝ ↦ driftGreenKernel v α (x - t) * M) :=
    (integrable_driftGreenKernel hα).comp_sub_left x |>.mul_const M
  have hle : (∫ t : ℝ, ‖driftGreenKernel v α (x - t) * h t‖) ≤
      ∫ t : ℝ, driftGreenKernel v α (x - t) * M := by
    refine integral_mono ((integrable_driftGreenKernel_mul_of_bound hα hm hbdd x).norm) hint
      fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (driftGreenKernel_nonneg v α (x - t))]
    exact mul_le_mul_of_nonneg_left (hbdd t) (driftGreenKernel_nonneg v α (x - t))
  calc
    |∫ t : ℝ, driftGreenKernel v α (x - t) * h t|
        ≤ ∫ t : ℝ, ‖driftGreenKernel v α (x - t) * h t‖ := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h t)
    _ ≤ ∫ t : ℝ, driftGreenKernel v α (x - t) * M := hle
    _ = M / α := by
      rw [integral_mul_const, integral_sub_left_eq_self (driftGreenKernel v α) volume x,
        integral_driftGreenKernel hα, div_eq_mul_inv, mul_comm]

/-- Preservation of subcritical exponential decay under `ODE.driftResolvent`:
if `|h t| ≤ C * exp (-ρ * |t|)` with `0 ≤ ρ < driftDecayRate v α`, then
`|driftResolvent v α h x| ≤ C * (∫ r, G_{v, α}(r) exp (ρ |r|)) * exp (-ρ * |x|)`. -/
theorem abs_driftResolvent_le_expDecay {v α C ρ : ℝ} (hα : 0 < α) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < driftDecayRate v α) {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (-ρ * |t|)) (x : ℝ) :
    |driftResolvent v α h x| ≤
      C * ((driftGap v α)⁻¹ * ((-driftRootNeg v α - ρ)⁻¹ + (driftRootPos v α - ρ)⁻¹)) *
        Real.exp (-ρ * |x|) := by
  have hint_ker : Integrable (fun t : ℝ ↦
      driftGreenKernel v α (x - t) * Real.exp (ρ * |x - t|)) :=
    (integrable_driftGreenKernel_mul_exp_abs hρ).comp_sub_left x
  have hint_dom : Integrable (fun t : ℝ ↦
      (C * Real.exp (-ρ * |x|)) * (driftGreenKernel v α (x - t) * Real.exp (ρ * |x - t|))) :=
    hint_ker.const_mul _
  have hint_h : Integrable (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h t) :=
    integrable_driftGreenKernel_mul_of_abs_le_exp hα
      (lt_of_le_of_lt (neg_nonpos.mpr hρ0) (driftDecayRate_pos hα)) hm
      (fun t ↦ by simpa [neg_mul] using hbdd t) x
  have htri : ∀ t : ℝ, |x| ≤ |t| + |x - t| := fun t ↦ by
    simpa [sub_eq_add_neg] using abs_add_le t (x - t)
  have hle : (∫ t : ℝ, ‖driftGreenKernel v α (x - t) * h t‖) ≤
      ∫ t : ℝ, (C * Real.exp (-ρ * |x|)) *
        (driftGreenKernel v α (x - t) * Real.exp (ρ * |x - t|)) := by
    refine integral_mono hint_h.norm hint_dom fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (driftGreenKernel_nonneg v α (x - t))]
    have hpow : -ρ * |t| ≤ -ρ * |x| + ρ * |x - t| := by
      have := mul_le_mul_of_nonneg_left (htri t) hρ0
      linarith
    have hexp : |h t| ≤ C * Real.exp (-ρ * |x|) * Real.exp (ρ * |x - t|) := by
      calc
        |h t| ≤ C * Real.exp (-ρ * |t|) := hbdd t
        _ ≤ C * Real.exp (-ρ * |x| + ρ * |x - t|) := by
          have hC : 0 ≤ C := by simpa using (abs_nonneg (h 0)).trans (hbdd 0)
          gcongr
        _ = C * Real.exp (-ρ * |x|) * Real.exp (ρ * |x - t|) := by rw [Real.exp_add, mul_assoc]
    calc
      driftGreenKernel v α (x - t) * |h t|
          ≤ driftGreenKernel v α (x - t) * (C * Real.exp (-ρ * |x|) * Real.exp (ρ * |x - t|)) :=
        mul_le_mul_of_nonneg_left hexp (driftGreenKernel_nonneg v α (x - t))
      _ = (C * Real.exp (-ρ * |x|)) *
            (driftGreenKernel v α (x - t) * Real.exp (ρ * |x - t|)) := by ring
  calc
    |driftResolvent v α h x|
        ≤ ∫ t : ℝ, ‖driftGreenKernel v α (x - t) * h t‖ := by
      simpa [driftResolvent_apply, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h t)
    _ ≤ ∫ t : ℝ, (C * Real.exp (-ρ * |x|)) *
          (driftGreenKernel v α (x - t) * Real.exp (ρ * |x - t|)) := hle
    _ = C * Real.exp (-ρ * |x|) *
          ∫ r : ℝ, driftGreenKernel v α r * Real.exp (ρ * |r|) := by
      rw [integral_const_mul, integral_sub_left_eq_self
        (fun r ↦ driftGreenKernel v α r * Real.exp (ρ * |r|)) volume x]
    _ = C * ((driftGap v α)⁻¹ * ((-driftRootNeg v α - ρ)⁻¹ + (driftRootPos v α - ρ)⁻¹)) *
          Real.exp (-ρ * |x|) := by
      rw [integral_driftGreenKernel_mul_exp_abs hρ]
      ring

/-! ### 4. Half-Line Splitting, Smoothness (`C²`), and ODE Identity -/

private lemma integrableOn_exp_neg_rootNeg_mul_Iic {v α C μ : ℝ} (hα : 0 < α)
    (hμ : μ < driftDecayRate v α) {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-driftRootNeg v α * t) * h t) (Iic x) := by
  set μ' : ℝ := max μ 0
  have hμ' : μ' < driftDecayRate v α := max_lt hμ (driftDecayRate_pos hα)
  have hrate : 0 < -driftRootNeg v α - μ' :=
    sub_pos.mpr (lt_of_lt_of_le hμ' (driftDecayRate_le_neg_driftRootNeg v α))
  have hC : 0 ≤ C := by simpa using (abs_nonneg (h 0)).trans (hbdd 0)
  have hmeas_all : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-driftRootNeg v α * t) * h t)
      volume :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hm
  have hIic0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-driftRootNeg v α * t) * h t) (Iic 0) := by
    refine ((integrableOn_exp_mul_Iic hrate 0).const_mul C).mono' hmeas_all.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hht : |h t| ≤ C * Real.exp (μ' * (-t)) := by
      refine (hbdd t).trans ?_
      rw [abs_of_nonpos ht0]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left μ 0) (neg_nonneg.mpr ht0))) hC
    calc
      Real.exp (-driftRootNeg v α * t) * |h t|
          ≤ Real.exp (-driftRootNeg v α * t) * (C * Real.exp (μ' * (-t))) :=
        mul_le_mul_of_nonneg_left hht (Real.exp_pos _).le
      _ = C * Real.exp ((-driftRootNeg v α - μ') * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  have hIcc : IntegrableOn (fun t : ℝ ↦ Real.exp (-driftRootNeg v α * t) * h t) (Icc 0 x) := by
    have hbound : ∀ t ∈ Icc (0 : ℝ) x, ‖Real.exp (-driftRootNeg v α * t) * h t‖ ≤
        Real.exp (-driftRootNeg v α * max 0 x) * (C * Real.exp (μ' * max 0 x)) := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-driftRootNeg v α * t) ≤ Real.exp (-driftRootNeg v α * max 0 x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans (le_max_right 0 x))
          (neg_pos.mpr (driftRootNeg_neg hα)).le)
      have h2 : |h t| ≤ C * Real.exp (μ' * max 0 x) := by
        refine (hbdd t).trans ?_
        rw [abs_of_nonneg ht.1]
        have hexp1 : μ * t ≤ μ' * t := mul_le_mul_of_nonneg_right (le_max_left μ 0) ht.1
        have hexp2 : μ' * t ≤ μ' * max 0 x :=
          mul_le_mul_of_nonneg_left (ht.2.trans (le_max_right 0 x)) (le_max_right μ 0)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexp1.trans hexp2)) hC
      exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top hmeas_all.restrict
      (Real.exp (-driftRootNeg v α * max 0 x) * (C * Real.exp (μ' * max 0 x))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hbound t ht
  exact (hIic0.union hIcc).mono_set fun t ht ↦
    (le_or_gt t 0).elim Or.inl fun hpos ↦ Or.inr ⟨hpos.le, ht⟩

private lemma integrableOn_exp_neg_rootPos_mul_Ioi {v α C μ : ℝ} (hα : 0 < α)
    (hμ : μ < driftDecayRate v α) {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-driftRootPos v α * t) * h t) (Ioi x) := by
  set μ' : ℝ := max μ 0
  have hμ' : μ' < driftDecayRate v α := max_lt hμ (driftDecayRate_pos hα)
  have hrate : -driftRootPos v α + μ' < 0 := by
    linarith [driftDecayRate_le_driftRootPos v α]
  have hC : 0 ≤ C := by simpa using (abs_nonneg (h 0)).trans (hbdd 0)
  have hmeas_all : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-driftRootPos v α * t) * h t)
      volume :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hm
  have hIoi0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-driftRootPos v α * t) * h t) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi hrate 0).const_mul C).mono' hmeas_all.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hht : |h t| ≤ C * Real.exp (μ' * t) := by
      refine (hbdd t).trans ?_
      rw [abs_of_nonneg (Set.mem_Ioi.mp ht0).le]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left μ 0)
          (Set.mem_Ioi.mp ht0).le)) hC
    calc
      Real.exp (-driftRootPos v α * t) * |h t|
          ≤ Real.exp (-driftRootPos v α * t) * (C * Real.exp (μ' * t)) :=
        mul_le_mul_of_nonneg_left hht (Real.exp_pos _).le
      _ = C * Real.exp ((-driftRootPos v α + μ') * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  have hIcc : IntegrableOn (fun t : ℝ ↦ Real.exp (-driftRootPos v α * t) * h t) (Icc x 0) := by
    have hbound : ∀ t ∈ Icc x (0 : ℝ), ‖Real.exp (-driftRootPos v α * t) * h t‖ ≤
        Real.exp (-driftRootPos v α * min x 0) * (C * Real.exp (μ' * max (-x) 0)) := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-driftRootPos v α * t) ≤ Real.exp (-driftRootPos v α * min x 0) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ((min_le_left x 0).trans ht.1)
          (neg_lt_zero.mpr (driftRootPos_pos hα)).le)
      have h2 : |h t| ≤ C * Real.exp (μ' * max (-x) 0) := by
        refine (hbdd t).trans ?_
        rw [abs_of_nonpos ht.2]
        have hexp1 : μ * (-t) ≤ μ' * (-t) :=
          mul_le_mul_of_nonneg_right (le_max_left μ 0) (neg_nonneg.mpr ht.2)
        have hexp2 : μ' * (-t) ≤ μ' * max (-x) 0 :=
          mul_le_mul_of_nonneg_left ((neg_le_neg ht.1).trans (le_max_left (-x) 0))
            (le_max_right μ 0)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexp1.trans hexp2)) hC
      exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top hmeas_all.restrict
      (Real.exp (-driftRootPos v α * min x 0) * (C * Real.exp (μ' * max (-x) 0))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hbound t ht
  exact (hIoi0.union hIcc).mono_set fun t ht ↦
    (lt_or_ge 0 t).elim Or.inl fun hnonpos ↦ Or.inr ⟨(Set.mem_Ioi.mp ht).le, hnonpos⟩

private lemma driftResolvent_eq_split {v α C μ : ℝ} (hα : 0 < α) (hμ : μ < driftDecayRate v α)
    {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) (x : ℝ) :
    driftResolvent v α h x = (driftGap v α)⁻¹ *
      (Real.exp (driftRootNeg v α * x) *
          ((∫ t in Iic (0 : ℝ), Real.exp (-driftRootNeg v α * t) * h t) +
            ∫ t in (0 : ℝ)..x, Real.exp (-driftRootNeg v α * t) * h t) +
        Real.exp (driftRootPos v α * x) *
          ((∫ t in Ioi (0 : ℝ), Real.exp (-driftRootPos v α * t) * h t) -
            ∫ t in (0 : ℝ)..x, Real.exp (-driftRootPos v α * t) * h t)) := by
  have hint_all := integrable_driftGreenKernel_mul_of_abs_le_exp hα hμ hm hbdd x
  have hint_neg := integrableOn_exp_neg_rootNeg_mul_Iic hα hμ hm hbdd
  have hint_pos := integrableOn_exp_neg_rootPos_mul_Ioi hα hμ hm hbdd
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (hint_all.integrableOn (s := Iic x))
    (hint_all.integrableOn (s := Ioi x))
  have hIic : (∫ t in Iic x, driftGreenKernel v α (x - t) * h t) =
      (driftGap v α)⁻¹ * Real.exp (driftRootNeg v α * x) *
        ((∫ t in Iic (0 : ℝ), Real.exp (-driftRootNeg v α * t) * h t) +
          ∫ t in (0 : ℝ)..x, Real.exp (-driftRootNeg v α * t) * h t) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h t)
        (fun t : ℝ ↦ (driftGap v α)⁻¹ * Real.exp (driftRootNeg v α * x) *
          (Real.exp (-driftRootNeg v α * t) * h t)) (Iic x) := by
      intro t ht
      have hsub : 0 ≤ x - t := sub_nonneg.mpr ht
      dsimp only
      rw [driftGreenKernel_of_nonneg v α hsub, mul_assoc, mul_assoc, ← mul_assoc (Real.exp _),
        ← Real.exp_add]
      congr 3
      ring
    have hsplit_neg : (∫ t in Iic x, Real.exp (-driftRootNeg v α * t) * h t) =
        (∫ t in Iic (0 : ℝ), Real.exp (-driftRootNeg v α * t) * h t) +
          ∫ t in (0 : ℝ)..x, Real.exp (-driftRootNeg v α * t) * h t := by
      rw [← intervalIntegral.integral_Iic_sub_Iic (hint_neg 0) (hint_neg x), add_sub_cancel]
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul, hsplit_neg]
  have hIoi : (∫ t in Ioi x, driftGreenKernel v α (x - t) * h t) =
      (driftGap v α)⁻¹ * Real.exp (driftRootPos v α * x) *
        ((∫ t in Ioi (0 : ℝ), Real.exp (-driftRootPos v α * t) * h t) -
          ∫ t in (0 : ℝ)..x, Real.exp (-driftRootPos v α * t) * h t) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ driftGreenKernel v α (x - t) * h t)
        (fun t : ℝ ↦ (driftGap v α)⁻¹ * Real.exp (driftRootPos v α * x) *
          (Real.exp (-driftRootPos v α * t) * h t)) (Ioi x) := by
      intro t ht
      have hsub : x - t < 0 := sub_neg.mpr ht
      dsimp only
      rw [driftGreenKernel_of_neg v α hsub, mul_assoc, mul_assoc, ← mul_assoc (Real.exp _),
        ← Real.exp_add]
      congr 3
      ring
    have hsplit_pos : (∫ t in Ioi x, Real.exp (-driftRootPos v α * t) * h t) =
        (∫ t in Ioi (0 : ℝ), Real.exp (-driftRootPos v α * t) * h t) -
          ∫ t in (0 : ℝ)..x, Real.exp (-driftRootPos v α * t) * h t := by
      rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hint_pos 0) (hint_pos x), sub_sub_cancel]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hsplit_pos]
  rw [driftResolvent_apply, ← hsplit, hIic, hIoi]
  ring

/-- Continuity of `ODE.driftResolvent v α h` for any measurable subcritical forcing `h`. -/
theorem continuous_driftResolvent_of_abs_le_exp {v α C μ : ℝ} (hα : 0 < α)
    (hμ : μ < driftDecayRate v α) {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) :
    Continuous (driftResolvent v α h) := by
  have hint_neg := integrableOn_exp_neg_rootNeg_mul_Iic hα hμ hm hbdd
  have hint_pos := integrableOn_exp_neg_rootPos_mul_Ioi hα hμ hm hbdd
  have hii_neg : ∀ a b : ℝ, IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-driftRootNeg v α * t) * h t) volume a b := fun a b ↦
    ((hint_neg (max a b)).mono_set fun t ht ↦ by
      rcases le_total a b with hab | hab
      · rw [uIcc_of_le hab] at ht; exact ht.2.trans (le_max_right a b)
      · rw [uIcc_of_ge hab] at ht; exact ht.2.trans (le_max_left a b)).intervalIntegrable
  have hii_pos : ∀ a b : ℝ, IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-driftRootPos v α * t) * h t) volume a b := fun a b ↦
    ((hint_pos (min a b - 1)).mono_set fun t ht ↦ by
      have : min a b ≤ t := by
        rcases le_total a b with hab | hab
        · rw [uIcc_of_le hab] at ht; exact (min_le_left a b).trans ht.1
        · rw [uIcc_of_ge hab] at ht; exact (min_le_right a b).trans ht.1
      exact Set.mem_Ioi.mpr (by linarith)).intervalIntegrable
  have hcont_neg : Continuous fun x : ℝ ↦
      ∫ t in (0 : ℝ)..x, Real.exp (-driftRootNeg v α * t) * h t :=
    intervalIntegral.continuous_primitive hii_neg 0
  have hcont_pos : Continuous fun x : ℝ ↦
      ∫ t in (0 : ℝ)..x, Real.exp (-driftRootPos v α * t) * h t :=
    intervalIntegral.continuous_primitive hii_pos 0
  have hfun : driftResolvent v α h = fun x : ℝ ↦ (driftGap v α)⁻¹ *
      (Real.exp (driftRootNeg v α * x) *
          ((∫ t in Iic (0 : ℝ), Real.exp (-driftRootNeg v α * t) * h t) +
            ∫ t in (0 : ℝ)..x, Real.exp (-driftRootNeg v α * t) * h t) +
        Real.exp (driftRootPos v α * x) *
          ((∫ t in Ioi (0 : ℝ), Real.exp (-driftRootPos v α * t) * h t) -
            ∫ t in (0 : ℝ)..x, Real.exp (-driftRootPos v α * t) * h t)) :=
    funext (driftResolvent_eq_split hα hμ hm hbdd)
  rw [hfun]
  refine continuous_const.mul (Continuous.add ?_ ?_)
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add hcont_neg)
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub hcont_pos)

/-- First derivative of `ODE.driftResolvent v α h` for continuous subcritical forcing `h`. -/
theorem hasDerivAt_driftResolvent_of_abs_le_exp {v α C μ : ℝ} (hα : 0 < α)
    (hμ : μ < driftDecayRate v α) {h : ℝ → ℝ} (hc : Continuous h)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) (x : ℝ) :
    HasDerivAt (driftResolvent v α h)
      ((driftGap v α)⁻¹ *
        (driftRootNeg v α * (Real.exp (driftRootNeg v α * x) *
            ((∫ t in Iic (0 : ℝ), Real.exp (-driftRootNeg v α * t) * h t) +
              ∫ t in (0 : ℝ)..x, Real.exp (-driftRootNeg v α * t) * h t)) +
          driftRootPos v α * (Real.exp (driftRootPos v α * x) *
            ((∫ t in Ioi (0 : ℝ), Real.exp (-driftRootPos v α * t) * h t) -
              ∫ t in (0 : ℝ)..x, Real.exp (-driftRootPos v α * t) * h t)))) x := by
  set cNeg := ∫ t in Iic (0 : ℝ), Real.exp (-driftRootNeg v α * t) * h t
  set cPos := ∫ t in Ioi (0 : ℝ), Real.exp (-driftRootPos v α * t) * h t
  set fNeg : ℝ → ℝ := fun t ↦ Real.exp (-driftRootNeg v α * t) * h t
  set fPos : ℝ → ℝ := fun t ↦ Real.exp (-driftRootPos v α * t) * h t
  have hcfNeg : Continuous fNeg :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc
  have hcfPos : Continuous fPos :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc
  have hA : HasDerivAt (fun y ↦ cNeg + ∫ t in (0 : ℝ)..y, fNeg t) (fNeg x) x := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hcfNeg.intervalIntegrable 0 x)
      (hcfNeg.stronglyMeasurableAtFilter volume (𝓝 x)) hcfNeg.continuousAt).const_add cNeg
  have hB : HasDerivAt (fun y ↦ cPos - ∫ t in (0 : ℝ)..y, fPos t) (-fPos x) x := by
    simpa using (hasDerivAt_const x cPos).fun_sub
      (intervalIntegral.integral_hasDerivAt_right (hcfPos.intervalIntegrable 0 x)
        (hcfPos.stronglyMeasurableAtFilter volume (𝓝 x)) hcfPos.continuousAt)
  have hexpNeg : HasDerivAt (fun y ↦ Real.exp (driftRootNeg v α * y))
      (driftRootNeg v α * Real.exp (driftRootNeg v α * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (driftRootNeg v α)).exp
  have hexpPos : HasDerivAt (fun y ↦ Real.exp (driftRootPos v α * y))
      (driftRootPos v α * Real.exp (driftRootPos v α * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (driftRootPos v α)).exp
  have huNeg : HasDerivAt (fun y ↦ Real.exp (driftRootNeg v α * y) *
        (cNeg + ∫ t in (0 : ℝ)..y, fNeg t))
      (driftRootNeg v α * (Real.exp (driftRootNeg v α * x) * (cNeg + ∫ t in (0 : ℝ)..x, fNeg t)) +
        h x) x := by
    refine (hexpNeg.mul hA).congr_deriv ?_
    simp only [fNeg, ← mul_assoc, ← Real.exp_add]
    rw [show driftRootNeg v α * x + -driftRootNeg v α * x = 0 by ring, Real.exp_zero, one_mul]
  have huPos : HasDerivAt (fun y ↦ Real.exp (driftRootPos v α * y) *
        (cPos - ∫ t in (0 : ℝ)..y, fPos t))
      (driftRootPos v α * (Real.exp (driftRootPos v α * x) * (cPos - ∫ t in (0 : ℝ)..x, fPos t)) -
        h x) x := by
    refine (hexpPos.mul hB).congr_deriv ?_
    simp only [fPos, mul_neg, ← mul_assoc, ← Real.exp_add]
    rw [show driftRootPos v α * x + -driftRootPos v α * x = 0 by ring, Real.exp_zero, one_mul]
    ring
  have hfun : driftResolvent v α h = fun y : ℝ ↦ (driftGap v α)⁻¹ *
      (Real.exp (driftRootNeg v α * y) * (cNeg + ∫ t in (0 : ℝ)..y, fNeg t) +
        Real.exp (driftRootPos v α * y) * (cPos - ∫ t in (0 : ℝ)..y, fPos t)) :=
    funext (driftResolvent_eq_split hα hμ hc.aestronglyMeasurable hbdd)
  rw [hfun]
  refine ((huNeg.add huPos).const_mul (driftGap v α)⁻¹).congr_deriv ?_
  dsimp only [fNeg, fPos]
  ring

/-- Integral representation of `deriv (driftResolvent v α h) x` for continuous subcritical `h`. -/
theorem deriv_driftResolvent_eq_of_abs_le_exp {v α C μ : ℝ} (hα : 0 < α)
    (hμ : μ < driftDecayRate v α) {h : ℝ → ℝ} (hc : Continuous h)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) (x : ℝ) :
    deriv (driftResolvent v α h) x =
      (driftGap v α)⁻¹ *
        (driftRootNeg v α * (∫ t in Iic x, Real.exp (driftRootNeg v α * (x - t)) * h t) +
          driftRootPos v α * (∫ t in Ioi x, Real.exp (driftRootPos v α * (x - t)) * h t)) := by
  have hd := (hasDerivAt_driftResolvent_of_abs_le_exp hα hμ hc hbdd x).deriv
  have hint_neg := integrableOn_exp_neg_rootNeg_mul_Iic hα hμ hc.aestronglyMeasurable hbdd
  have hint_pos := integrableOn_exp_neg_rootPos_mul_Ioi hα hμ hc.aestronglyMeasurable hbdd
  have h1 : (∫ t in Iic x, Real.exp (driftRootNeg v α * (x - t)) * h t) =
      Real.exp (driftRootNeg v α * x) *
        ((∫ t in Iic (0 : ℝ), Real.exp (-driftRootNeg v α * t) * h t) +
          ∫ t in (0 : ℝ)..x, Real.exp (-driftRootNeg v α * t) * h t) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ Real.exp (driftRootNeg v α * (x - t)) * h t)
        (fun t : ℝ ↦ Real.exp (driftRootNeg v α * x) *
          (Real.exp (-driftRootNeg v α * t) * h t)) (Iic x) := by
      intro t _
      dsimp only
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      ← intervalIntegral.integral_Iic_sub_Iic (hint_neg 0) (hint_neg x), add_sub_cancel]
  have h2 : (∫ t in Ioi x, Real.exp (driftRootPos v α * (x - t)) * h t) =
      Real.exp (driftRootPos v α * x) *
        ((∫ t in Ioi (0 : ℝ), Real.exp (-driftRootPos v α * t) * h t) -
          ∫ t in (0 : ℝ)..x, Real.exp (-driftRootPos v α * t) * h t) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ Real.exp (driftRootPos v α * (x - t)) * h t)
        (fun t : ℝ ↦ Real.exp (driftRootPos v α * x) *
          (Real.exp (-driftRootPos v α * t) * h t)) (Ioi x) := by
      intro t _
      dsimp only
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      ← intervalIntegral.integral_Ioi_sub_Ioi' (hint_pos 0) (hint_pos x), sub_sub_cancel]
  rw [hd, h1, h2]

/-- Uniform gradient bound `|deriv (driftResolvent v α h) x| ≤ (2 / driftGap v α) * M`
for bounded continuous `h`. -/
theorem abs_deriv_driftResolvent_le_of_bound {v α M : ℝ} (hα : 0 < α) {h : ℝ → ℝ}
    (hc : Continuous h) (hbdd : ∀ t : ℝ, |h t| ≤ M) (x : ℝ) :
    |deriv (driftResolvent v α h) x| ≤ (2 / driftGap v α) * M := by
  have hM : 0 ≤ M := (abs_nonneg (h 0)).trans (hbdd 0)
  rw [deriv_driftResolvent_eq_of_abs_le_exp hα (driftDecayRate_pos hα) hc
    (fun t ↦ by simpa using hbdd t) x]
  have hint_neg :
      IntegrableOn (fun t : ℝ ↦ Real.exp (driftRootNeg v α * (x - t)) * h t) (Iic x) := by
    have h1 := integrableOn_exp_neg_rootNeg_mul_Iic (v := v) hα (driftDecayRate_pos hα)
      hc.aestronglyMeasurable (fun t ↦ by simpa using hbdd t) x
    have hcongr : Set.EqOn (fun t : ℝ ↦ Real.exp (driftRootNeg v α * (x - t)) * h t)
        (fun t : ℝ ↦ Real.exp (driftRootNeg v α * x) *
          (Real.exp (-driftRootNeg v α * t) * h t)) (Iic x) := fun t _ ↦ by
      dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    exact (h1.const_mul (Real.exp (driftRootNeg v α * x))).congr
      (ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ (hcongr ht).symm)
  have hint_pos :
      IntegrableOn (fun t : ℝ ↦ Real.exp (driftRootPos v α * (x - t)) * h t) (Ioi x) := by
    have h1 := integrableOn_exp_neg_rootPos_mul_Ioi (v := v) hα (driftDecayRate_pos hα)
      hc.aestronglyMeasurable (fun t ↦ by simpa using hbdd t) x
    have hcongr : Set.EqOn (fun t : ℝ ↦ Real.exp (driftRootPos v α * (x - t)) * h t)
        (fun t : ℝ ↦ Real.exp (driftRootPos v α * x) *
          (Real.exp (-driftRootPos v α * t) * h t)) (Ioi x) := fun t _ ↦ by
      dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    exact (h1.const_mul (Real.exp (driftRootPos v α * x))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hcongr ht).symm)
  have hdom_neg : IntegrableOn (fun t : ℝ ↦ Real.exp (driftRootNeg v α * (x - t)) * M) (Iic x) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ Real.exp (driftRootNeg v α * (x - t)) * M)
        (fun t : ℝ ↦ (Real.exp (driftRootNeg v α * x) * M) *
          Real.exp (-driftRootNeg v α * t)) (Iic x) := fun t _ ↦ by
      dsimp only; rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
    exact ((integrableOn_exp_mul_Iic (neg_pos.mpr (driftRootNeg_neg (v := v) hα)) x).const_mul
      _).congr (ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ (hcongr ht).symm)
  have hdom_pos : IntegrableOn (fun t : ℝ ↦ Real.exp (driftRootPos v α * (x - t)) * M) (Ioi x) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ Real.exp (driftRootPos v α * (x - t)) * M)
        (fun t : ℝ ↦ (Real.exp (driftRootPos v α * x) * M) *
          Real.exp (-driftRootPos v α * t)) (Ioi x) := fun t _ ↦ by
      dsimp only; rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
    exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (driftRootPos_pos (v := v) hα)) x).const_mul
      _).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hcongr ht).symm)
  have hbound_neg : (-driftRootNeg v α) *
      |∫ t in Iic x, Real.exp (driftRootNeg v α * (x - t)) * h t| ≤ M := by
    have hle : |∫ t in Iic x, Real.exp (driftRootNeg v α * (x - t)) * h t| ≤
        ∫ t in Iic x, Real.exp (driftRootNeg v α * (x - t)) * M := by
      refine (norm_integral_le_integral_norm
        (fun t : ℝ ↦ Real.exp (driftRootNeg v α * (x - t)) * h t)).trans_eq' ?_ |>.trans
        (integral_mono hint_neg.norm hdom_neg ?_)
      · rw [Real.norm_eq_abs]
      · intro t
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hbdd t) (Real.exp_pos _).le
    have heval : (∫ t in Iic x, Real.exp (driftRootNeg v α * (x - t)) * M) =
        M / (-driftRootNeg v α) := by
      have hcongr : Set.EqOn (fun t : ℝ ↦ Real.exp (driftRootNeg v α * (x - t)) * M)
          (fun t : ℝ ↦ (Real.exp (driftRootNeg v α * x) * M) *
            Real.exp (-driftRootNeg v α * t)) (Iic x) := fun t _ ↦ by
        dsimp only; rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      have hexp : Real.exp (driftRootNeg v α * x) * Real.exp (-driftRootNeg v α * x) = 1 := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
        integral_exp_mul_Iic (neg_pos.mpr (driftRootNeg_neg hα)) x]
      calc
        Real.exp (driftRootNeg v α * x) * M * (Real.exp (-driftRootNeg v α * x) / -driftRootNeg v α)
            = (Real.exp (driftRootNeg v α * x) * Real.exp (-driftRootNeg v α * x)) * M /
                (-driftRootNeg v α) := by ring
        _ = M / (-driftRootNeg v α) := by rw [hexp, one_mul]
    have hne : -driftRootNeg v α ≠ 0 := (neg_pos.mpr (driftRootNeg_neg hα)).ne'
    calc
      (-driftRootNeg v α) * |∫ t in Iic x, Real.exp (driftRootNeg v α * (x - t)) * h t|
          ≤ (-driftRootNeg v α) * (M / (-driftRootNeg v α)) := by
        gcongr
        · exact (neg_pos.mpr (driftRootNeg_neg hα)).le
        · exact hle.trans_eq heval
      _ = M := mul_div_cancel₀ M hne
  have hbound_pos : driftRootPos v α *
      |∫ t in Ioi x, Real.exp (driftRootPos v α * (x - t)) * h t| ≤ M := by
    have hle : |∫ t in Ioi x, Real.exp (driftRootPos v α * (x - t)) * h t| ≤
        ∫ t in Ioi x, Real.exp (driftRootPos v α * (x - t)) * M := by
      refine (norm_integral_le_integral_norm
        (fun t : ℝ ↦ Real.exp (driftRootPos v α * (x - t)) * h t)).trans_eq' ?_ |>.trans
        (integral_mono hint_pos.norm hdom_pos ?_)
      · rw [Real.norm_eq_abs]
      · intro t
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hbdd t) (Real.exp_pos _).le
    have heval : (∫ t in Ioi x, Real.exp (driftRootPos v α * (x - t)) * M) =
        M / driftRootPos v α := by
      have hcongr : Set.EqOn (fun t : ℝ ↦ Real.exp (driftRootPos v α * (x - t)) * M)
          (fun t : ℝ ↦ (Real.exp (driftRootPos v α * x) * M) *
            Real.exp (-driftRootPos v α * t)) (Ioi x) := fun t _ ↦ by
        dsimp only; rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      have hexp : Real.exp (driftRootPos v α * x) * Real.exp (-driftRootPos v α * x) = 1 := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_exp_mul_Ioi (neg_lt_zero.mpr (driftRootPos_pos hα)) x, neg_div_neg_eq]
      calc
        Real.exp (driftRootPos v α * x) * M * (Real.exp (-driftRootPos v α * x) / driftRootPos v α)
            = (Real.exp (driftRootPos v α * x) * Real.exp (-driftRootPos v α * x)) * M /
                driftRootPos v α := by ring
        _ = M / driftRootPos v α := by rw [hexp, one_mul]
    have hne : driftRootPos v α ≠ 0 := (driftRootPos_pos hα).ne'
    calc
      driftRootPos v α * |∫ t in Ioi x, Real.exp (driftRootPos v α * (x - t)) * h t|
          ≤ driftRootPos v α * (M / driftRootPos v α) := by
        gcongr
        · exact (driftRootPos_pos hα).le
        · exact hle.trans_eq heval
      _ = M := mul_div_cancel₀ M hne
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (driftGap_nonneg v α))]
  calc
    (driftGap v α)⁻¹ *
        |driftRootNeg v α * (∫ t in Iic x, Real.exp (driftRootNeg v α * (x - t)) * h t) +
          driftRootPos v α * (∫ t in Ioi x, Real.exp (driftRootPos v α * (x - t)) * h t)|
        ≤ (driftGap v α)⁻¹ *
            (|driftRootNeg v α| * |∫ t in Iic x, Real.exp (driftRootNeg v α * (x - t)) * h t| +
              |driftRootPos v α| *
                |∫ t in Ioi x, Real.exp (driftRootPos v α * (x - t)) * h t|) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (driftGap_nonneg v α))
      calc
        |driftRootNeg v α * (∫ t in Iic x, Real.exp (driftRootNeg v α * (x - t)) * h t) +
            driftRootPos v α * (∫ t in Ioi x, Real.exp (driftRootPos v α * (x - t)) * h t)|
            ≤ |driftRootNeg v α * (∫ t in Iic x, Real.exp (driftRootNeg v α * (x - t)) * h t)| +
              |driftRootPos v α * (∫ t in Ioi x, Real.exp (driftRootPos v α * (x - t)) * h t)| :=
          abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul]
    _ ≤ (driftGap v α)⁻¹ * (M + M) := by
      rw [abs_of_neg (driftRootNeg_neg hα), abs_of_pos (driftRootPos_pos hα)]
      exact mul_le_mul_of_nonneg_left (add_le_add hbound_neg hbound_pos)
        (inv_nonneg.mpr (driftGap_nonneg v α))
    _ = (2 / driftGap v α) * M := by ring

/-- Second derivative of `ODE.driftResolvent v α h` for continuous subcritical forcing `h`. -/
theorem hasDerivAt_deriv_driftResolvent_of_abs_le_exp {v α C μ : ℝ} (hα : 0 < α)
    (hμ : μ < driftDecayRate v α) {h : ℝ → ℝ} (hc : Continuous h)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) (x : ℝ) :
    HasDerivAt (deriv (driftResolvent v α h))
      (-v * deriv (driftResolvent v α h) x + α * driftResolvent v α h x - h x) x := by
  set cNeg := ∫ t in Iic (0 : ℝ), Real.exp (-driftRootNeg v α * t) * h t
  set cPos := ∫ t in Ioi (0 : ℝ), Real.exp (-driftRootPos v α * t) * h t
  set fNeg : ℝ → ℝ := fun t ↦ Real.exp (-driftRootNeg v α * t) * h t
  set fPos : ℝ → ℝ := fun t ↦ Real.exp (-driftRootPos v α * t) * h t
  set uNeg : ℝ → ℝ := fun y ↦ Real.exp (driftRootNeg v α * y) * (cNeg + ∫ t in (0 : ℝ)..y, fNeg t)
  set uPos : ℝ → ℝ := fun y ↦ Real.exp (driftRootPos v α * y) * (cPos - ∫ t in (0 : ℝ)..y, fPos t)
  have hcfNeg : Continuous fNeg :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc
  have hcfPos : Continuous fPos :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc
  have huNeg : HasDerivAt uNeg (driftRootNeg v α * uNeg x + h x) x := by
    have hA : HasDerivAt (fun y ↦ cNeg + ∫ t in (0 : ℝ)..y, fNeg t) (fNeg x) x := by
      simpa using (intervalIntegral.integral_hasDerivAt_right (hcfNeg.intervalIntegrable 0 x)
        (hcfNeg.stronglyMeasurableAtFilter volume (𝓝 x)) hcfNeg.continuousAt).const_add cNeg
    have hexp : HasDerivAt (fun y ↦ Real.exp (driftRootNeg v α * y))
        (driftRootNeg v α * Real.exp (driftRootNeg v α * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (driftRootNeg v α)).exp
    refine (hexp.mul hA).congr_deriv ?_
    simp only [uNeg, fNeg, ← mul_assoc, ← Real.exp_add]
    rw [show driftRootNeg v α * x + -driftRootNeg v α * x = 0 by ring, Real.exp_zero, one_mul]
  have huPos : HasDerivAt uPos (driftRootPos v α * uPos x - h x) x := by
    have hB : HasDerivAt (fun y ↦ cPos - ∫ t in (0 : ℝ)..y, fPos t) (-fPos x) x := by
      simpa using (hasDerivAt_const x cPos).fun_sub
        (intervalIntegral.integral_hasDerivAt_right (hcfPos.intervalIntegrable 0 x)
          (hcfPos.stronglyMeasurableAtFilter volume (𝓝 x)) hcfPos.continuousAt)
    have hexp : HasDerivAt (fun y ↦ Real.exp (driftRootPos v α * y))
        (driftRootPos v α * Real.exp (driftRootPos v α * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (driftRootPos v α)).exp
    refine (hexp.mul hB).congr_deriv ?_
    simp only [uPos, fPos, mul_neg, ← mul_assoc, ← Real.exp_add]
    rw [show driftRootPos v α * x + -driftRootPos v α * x = 0 by ring, Real.exp_zero, one_mul]
    ring
  have hdeq : deriv (driftResolvent v α h) = fun y ↦
      (driftGap v α)⁻¹ * (driftRootNeg v α * uNeg y + driftRootPos v α * uPos y) :=
    funext fun y ↦ (hasDerivAt_driftResolvent_of_abs_le_exp hα hμ hc hbdd y).deriv
  rw [hdeq]
  refine (((huNeg.const_mul (driftRootNeg v α)).add
    (huPos.const_mul (driftRootPos v α))).const_mul (driftGap v α)⁻¹).congr_deriv ?_
  have husplit : driftResolvent v α h x = (driftGap v α)⁻¹ * (uNeg x + uPos x) :=
    driftResolvent_eq_split hα hμ hc.aestronglyMeasurable hbdd x
  rw [husplit]
  have hneg_eq : driftRootNeg v α ^ 2 + v * driftRootNeg v α - α = 0 :=
    driftRootNeg_sq_add_mul_sub hα.le
  have hpos_eq : driftRootPos v α ^ 2 + v * driftRootPos v α - α = 0 :=
    driftRootPos_sq_add_mul_sub hα.le
  have hgap : (driftGap v α)⁻¹ * (driftRootNeg v α - driftRootPos v α) = -1 := by
    rw [show driftRootNeg v α - driftRootPos v α = -(driftRootPos v α - driftRootNeg v α) by ring,
      driftRootPos_sub_driftRootNeg, mul_neg, inv_mul_cancel₀ (driftGap_pos hα).ne']
  calc
    (driftGap v α)⁻¹ * (driftRootNeg v α * (driftRootNeg v α * uNeg x + h x) +
        driftRootPos v α * (driftRootPos v α * uPos x - h x))
        = (driftGap v α)⁻¹ * ((driftRootNeg v α ^ 2 * uNeg x + driftRootPos v α ^ 2 * uPos x) +
            (driftRootNeg v α - driftRootPos v α) * h x) := by ring
    _ = (driftGap v α)⁻¹ * ((-v * driftRootNeg v α + α) * uNeg x +
            (-v * driftRootPos v α + α) * uPos x) +
          (driftGap v α)⁻¹ * (driftRootNeg v α - driftRootPos v α) * h x := by
      have hn : driftRootNeg v α ^ 2 = -v * driftRootNeg v α + α := by linarith
      have hp : driftRootPos v α ^ 2 = -v * driftRootPos v α + α := by linarith
      rw [hn, hp]
      ring
    _ = -v * ((driftGap v α)⁻¹ * (driftRootNeg v α * uNeg x + driftRootPos v α * uPos x)) +
          α * ((driftGap v α)⁻¹ * (uNeg x + uPos x)) - h x := by
      rw [hgap]
      ring

/-- `C²` regularity of `ODE.driftResolvent v α h` for continuous subcritical forcing `h`. -/
theorem contDiff_driftResolvent_of_abs_le_exp {v α C μ : ℝ} (hα : 0 < α)
    (hμ : μ < driftDecayRate v α) {h : ℝ → ℝ} (hc : Continuous h)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) :
    ContDiff ℝ 2 (driftResolvent v α h) := by
  have hd1 : Differentiable ℝ (driftResolvent v α h) := fun x ↦
    (hasDerivAt_driftResolvent_of_abs_le_exp hα hμ hc hbdd x).differentiableAt
  have hd2 : ∀ x, HasDerivAt (deriv (driftResolvent v α h))
      (-v * deriv (driftResolvent v α h) x + α * driftResolvent v α h x - h x) x :=
    hasDerivAt_deriv_driftResolvent_of_abs_le_exp hα hμ hc hbdd
  have hcont_u : Continuous (driftResolvent v α h) :=
    continuous_driftResolvent_of_abs_le_exp hα hμ hc.aestronglyMeasurable hbdd
  have hcont_du : Continuous (deriv (driftResolvent v α h)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hd2 x).continuousAt
  have hcont_ddu : Continuous (deriv (deriv (driftResolvent v α h))) := by
    have heq : deriv (deriv (driftResolvent v α h)) =
        fun x ↦ -v * deriv (driftResolvent v α h) x + α * driftResolvent v α h x - h x :=
      funext fun x ↦ (hd2 x).deriv
    rw [heq]
    exact ((continuous_const.mul hcont_du).add (continuous_const.mul hcont_u)).sub hc
  have hcd1 : ContDiff ℝ 1 (deriv (driftResolvent v α h)) :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd2 x).differentiableAt, hcont_ddu⟩
  change ContDiff ℝ (1 + 1) (driftResolvent v α h)
  rw [contDiff_succ_iff_deriv]
  exact ⟨hd1, fun h1 ↦ by simp at h1, hcd1⟩

/-- Exact ODE identity `-u''(x) - v * u'(x) + α * u(x) = h(x)` for `u = driftResolvent v α h`. -/
theorem ode_driftResolvent_of_abs_le_exp {v α C μ : ℝ} (hα : 0 < α)
    (hμ : μ < driftDecayRate v α) {h : ℝ → ℝ} (hc : Continuous h)
    (hbdd : ∀ t : ℝ, |h t| ≤ C * Real.exp (μ * |t|)) (x : ℝ) :
    -deriv (deriv (driftResolvent v α h)) x - v * deriv (driftResolvent v α h) x +
      α * driftResolvent v α h x = h x := by
  have hd2 := (hasDerivAt_deriv_driftResolvent_of_abs_le_exp hα hμ hc hbdd x).deriv
  linarith

/-! ### 5. `BoundedContinuousFunction` Resolvent Wrapper -/

/-- Resolvent operator `h ↦ G_{v, α} * h` as a map `(ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ)` when `0 < α`. -/
def driftResolventBCF (v α : ℝ) (hα : 0 < α) (h : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (driftResolvent v α h)
    (continuous_driftResolvent_of_abs_le_exp (C := ‖h‖) (μ := 0) hα (driftDecayRate_pos hα)
      h.continuous.aestronglyMeasurable fun t ↦ by
        simpa [Real.norm_eq_abs] using h.norm_coe_le_norm t)
    (‖h‖ / α) fun x ↦ by
      simpa [Real.norm_eq_abs] using
        abs_driftResolvent_le_of_bound hα h.continuous.aestronglyMeasurable
          (fun t ↦ by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm t) x

theorem driftResolventBCF_def (v α : ℝ) (hα : 0 < α) (h : ℝ →ᵇ ℝ) :
    (driftResolventBCF v α hα h : ℝ → ℝ) = driftResolvent v α h := rfl

@[simp, grind =]
theorem driftResolventBCF_apply (v α : ℝ) (hα : 0 < α) (h : ℝ →ᵇ ℝ) (x : ℝ) :
    driftResolventBCF v α hα h x = driftResolvent v α h x := rfl

@[simp]
theorem driftResolventBCF_zero (v α : ℝ) (hα : 0 < α) :
    driftResolventBCF v α hα 0 = 0 := by
  ext x
  simp

/-- Additivity of `ODE.driftResolventBCF`. -/
@[simp]
theorem driftResolventBCF_add (v α : ℝ) (hα : 0 < α) (h₁ h₂ : ℝ →ᵇ ℝ) :
    driftResolventBCF v α hα (h₁ + h₂) =
      driftResolventBCF v α hα h₁ + driftResolventBCF v α hα h₂ := by
  ext x
  simp only [driftResolventBCF_apply, FunLike.coe_add, Pi.add_apply]
  exact driftResolvent_add
    (integrable_driftGreenKernel_mul_of_bound (v := v) hα h₁.continuous.aestronglyMeasurable
      (fun t ↦ h₁.norm_coe_le_norm t) x)
    (integrable_driftGreenKernel_mul_of_bound (v := v) hα h₂.continuous.aestronglyMeasurable
      (fun t ↦ h₂.norm_coe_le_norm t) x)

/-- Subtractivity of `ODE.driftResolventBCF`. -/
@[simp]
theorem driftResolventBCF_sub (v α : ℝ) (hα : 0 < α) (h₁ h₂ : ℝ →ᵇ ℝ) :
    driftResolventBCF v α hα (h₁ - h₂) =
      driftResolventBCF v α hα h₁ - driftResolventBCF v α hα h₂ := by
  ext x
  simp only [driftResolventBCF_apply, FunLike.coe_sub, Pi.sub_apply]
  exact driftResolvent_sub
    (integrable_driftGreenKernel_mul_of_bound (v := v) hα h₁.continuous.aestronglyMeasurable
      (fun t ↦ h₁.norm_coe_le_norm t) x)
    (integrable_driftGreenKernel_mul_of_bound (v := v) hα h₂.continuous.aestronglyMeasurable
      (fun t ↦ h₂.norm_coe_le_norm t) x)

@[simp]
theorem driftResolventBCF_neg (v α : ℝ) (hα : 0 < α) (h : ℝ →ᵇ ℝ) :
    driftResolventBCF v α hα (-h) = -driftResolventBCF v α hα h := by
  ext x
  simp only [driftResolventBCF_apply, neg_apply,
    show (⇑(-h) : ℝ → ℝ) = -⇑h from rfl, driftResolvent_neg]

@[simp]
theorem driftResolventBCF_smul (v α : ℝ) (hα : 0 < α) (c : ℝ) (h : ℝ →ᵇ ℝ) :
    driftResolventBCF v α hα (c • h) = c • driftResolventBCF v α hα h := by
  ext x
  simp only [driftResolventBCF_apply, smul_apply, smul_eq_mul,
    show (⇑(c • h) : ℝ → ℝ) = c • ⇑h from rfl, driftResolvent_smul]

@[simp]
theorem driftResolventBCF_const (v α : ℝ) (hα : 0 < α) (c : ℝ) :
    driftResolventBCF v α hα (BoundedContinuousFunction.const ℝ c) =
      BoundedContinuousFunction.const ℝ (c / α) := by
  ext x
  simp only [driftResolventBCF_apply, BoundedContinuousFunction.const_apply]
  exact driftResolvent_const hα c x

/-- Pointwise monotonicity of `ODE.driftResolventBCF`. -/
theorem driftResolventBCF_mono {v α : ℝ} (hα : 0 < α) {h₁ h₂ : ℝ →ᵇ ℝ}
    (hle : ∀ t : ℝ, h₁ t ≤ h₂ t) (x : ℝ) :
    driftResolventBCF v α hα h₁ x ≤ driftResolventBCF v α hα h₂ x := by
  rw [driftResolventBCF_apply, driftResolventBCF_apply]
  exact driftResolvent_mono
    (integrable_driftGreenKernel_mul_of_bound (v := v) hα h₁.continuous.aestronglyMeasurable
      (fun t ↦ h₁.norm_coe_le_norm t) x)
    (integrable_driftGreenKernel_mul_of_bound (v := v) hα h₂.continuous.aestronglyMeasurable
      (fun t ↦ h₂.norm_coe_le_norm t) x)
    hle

/-- Supremum norm bound `‖driftResolventBCF v α hα h‖ ≤ ‖h‖ / α`. -/
theorem norm_driftResolventBCF_le (v α : ℝ) (hα : 0 < α) (h : ℝ →ᵇ ℝ) :
    ‖driftResolventBCF v α hα h‖ ≤ ‖h‖ / α := by
  refine (BoundedContinuousFunction.norm_le (div_nonneg (norm_nonneg h) hα.le)).mpr fun x ↦ ?_
  simpa [Real.norm_eq_abs, driftResolventBCF_apply] using
    abs_driftResolvent_le_of_bound hα h.continuous.aestronglyMeasurable
      (fun t ↦ h.norm_coe_le_norm t) x

/-- Operator-metric bound `dist (T h₁) (T h₂) ≤ dist h₁ h₂ / α`. -/
theorem dist_driftResolventBCF_le (v α : ℝ) (hα : 0 < α) (h₁ h₂ : ℝ →ᵇ ℝ) :
    dist (driftResolventBCF v α hα h₁) (driftResolventBCF v α hα h₂) ≤ dist h₁ h₂ / α := by
  rw [dist_eq_norm, dist_eq_norm, ← driftResolventBCF_sub]
  exact norm_driftResolventBCF_le v α hα (h₁ - h₂)

/-- Global `α⁻¹`-Lipschitz continuity of `h ↦ driftResolventBCF v α hα h` on `ℝ →ᵇ ℝ`. -/
theorem lipschitzWith_driftResolventBCF (v α : ℝ) (hα : 0 < α) :
    LipschitzWith ⟨α⁻¹, inv_nonneg.mpr hα.le⟩ (driftResolventBCF v α hα) := by
  refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
  change dist (driftResolventBCF v α hα h₁) (driftResolventBCF v α hα h₂) ≤ α⁻¹ * dist h₁ h₂
  rw [mul_comm, ← div_eq_mul_inv]
  exact dist_driftResolventBCF_le v α hα h₁ h₂

/-- Continuity of `h ↦ driftResolventBCF v α hα h` on `ℝ →ᵇ ℝ`. -/
theorem continuous_driftResolventBCF (v α : ℝ) (hα : 0 < α) :
    Continuous (driftResolventBCF v α hα) :=
  (lipschitzWith_driftResolventBCF v α hα).continuous

/-- Global spatial Lipschitz continuity of `driftResolventBCF v α hα h` with constant
`(2 / driftGap v α) * ‖h‖`. -/
theorem lipschitzWith_driftResolventBCF_apply (v α : ℝ) (hα : 0 < α) (h : ℝ →ᵇ ℝ) :
    LipschitzWith (⟨(2 / driftGap v α) * ‖h‖,
      mul_nonneg (div_nonneg zero_le_two (driftGap_nonneg v α)) (norm_nonneg h)⟩ : ℝ≥0)
      (driftResolventBCF v α hα h) := by
  rw [driftResolventBCF_def]
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ ?_) (fun x ↦ ?_)
  · exact (hasDerivAt_driftResolvent_of_abs_le_exp hα (driftDecayRate_pos hα) h.continuous
      (fun t ↦ by simpa using h.norm_coe_le_norm t) x).differentiableAt
  · change (‖deriv (driftResolvent v α h) x‖₊ : ℝ) ≤ (2 / driftGap v α) * ‖h‖
    rw [coe_nnNorm, Real.norm_eq_abs]
    exact abs_deriv_driftResolvent_le_of_bound hα h.continuous (fun t ↦ h.norm_coe_le_norm t) x

/-- `C²` regularity of `driftResolventBCF v α hα h` on `ℝ`. -/
theorem contDiff_driftResolventBCF (v α : ℝ) (hα : 0 < α) (h : ℝ →ᵇ ℝ) :
    ContDiff ℝ 2 (driftResolventBCF v α hα h) := by
  rw [driftResolventBCF_def]
  exact contDiff_driftResolvent_of_abs_le_exp hα (driftDecayRate_pos hα) h.continuous
    (fun t ↦ by simpa using h.norm_coe_le_norm t)

/-- Exact ODE identity `-u''(x) - v * u'(x) + α * u(x) = h(x)` for
`u = driftResolventBCF v α hα h`. -/
theorem ode_driftResolventBCF (v α : ℝ) (hα : 0 < α) (h : ℝ →ᵇ ℝ) (x : ℝ) :
    -deriv (deriv (driftResolventBCF v α hα h)) x -
      v * deriv (driftResolventBCF v α hα h) x +
      α * driftResolventBCF v α hα h x = h x := by
  rw [driftResolventBCF_def]
  exact ode_driftResolvent_of_abs_le_exp hα (driftDecayRate_pos hα) h.continuous
    (fun t ↦ by simpa using h.norm_coe_le_norm t) x

end Resolvent

end ODE
