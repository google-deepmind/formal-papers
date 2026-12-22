module

public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.BrownianMotion.Filtered

import TauCeti.MeasureTheory.Measure.Stieltjes
import TauCeti.Probability.BrownianMotion.RunningMaximum

/-!
# Finite-Fuel Singular Stochastic Control

Measure-theoretic foundations of finite-fuel singular stochastic control and optimal stopping on a
filtered probability space $(\Omega, \mathcal{F}, \mathbb{P})$, built directly on native
`StieltjesFunction ℝ≥0`, `Filtration ℝ≥0 mΩ`, `Adapted`, `IsStoppingTime`, and
`TauCeti.Probability.IsFilteredPreBrownianReal` without proxy structures.

## Main declarations

* `ProbabilityTheory.IsFiniteFuelControl`, `ProbabilityTheory.IsMonotoneFiniteFuelControl`:
  admissible finite-fuel and monotone (downward-only) singular controls.
* `ProbabilityTheory.zeroStieltjes`, `ProbabilityTheory.stepStieltjes`,
  `ProbabilityTheory.measure_stepStieltjes_of_pos`, `ProbabilityTheory.adapted_stepStieltjes`,
  `ProbabilityTheory.isMonotoneFiniteFuelControl_stepStieltjes`: zero and step impulse controls.
* `ProbabilityTheory.stieltjesDiscountedCostENNReal`, `ProbabilityTheory.stieltjesDiscountedCost`,
  `ProbabilityTheory.stieltjesDiscountedCostENNReal_stepStieltjes`,
  `ProbabilityTheory.stieltjesDiscountedCost_stepStieltjes`,
  `ProbabilityTheory.ofReal_exp_mul_sub_le_setLIntegral_Ioc`,
  `ProbabilityTheory.sum_le_stieltjesDiscountedCost_coe`: discounted Lebesgue--Stieltjes fuel cost.
* `ProbabilityTheory.controlledPosition`, `ProbabilityTheory.remainingFuel`,
  `ProbabilityTheory.runningQuadraticCostENNReal`,
  `ProbabilityTheory.terminalQuadraticCostENNReal`, `ProbabilityTheory.finiteFuelPathCostENNReal`,
  `ProbabilityTheory.expectedFiniteFuelCostENNReal`, `ProbabilityTheory.expectedFiniteFuelCost`,
  `ProbabilityTheory.expectedFiniteFuelCost_eq_integral`: controlled state and discounted costs.
* `ProbabilityTheory.finiteFuelValueENNReal`, `ProbabilityTheory.finiteFuelValue`,
  `ProbabilityTheory.monotoneFiniteFuelValueENNReal`, `ProbabilityTheory.monotoneFiniteFuelValue`:
  value functions, terminal bounds, ordering, and reflection symmetry.
* `ProbabilityTheory.lintegral_iSup_sq_lt_top`: running-maximum $L^2$ domination for Brownian
  motion.
* `ProbabilityTheory.exists_nontrivial_isFiniteFuelControl`,
  `ProbabilityTheory.exists_not_isFiniteFuelControl`,
  `ProbabilityTheory.exists_nontrivial_isMonotoneFiniteFuelControl`,
  `ProbabilityTheory.exists_not_isMonotoneFiniteFuelControl`: nontrivial witnesses on `Bool`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Admissible finite-fuel singular controls -/

section Controls

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {c c' : ℝ} {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0}

/-- A pair of adapted, nonnegative, increasing, right-continuous processes $(\xi^+, \xi^-)$ on
$\mathbb{R}_{\ge 0}$ is an admissible finite-fuel singular control with fuel budget $c$ if
$\xi^+_t + \xi^-_t \le c$ for all $t \ge 0$, almost surely under $P$. -/
structure IsFiniteFuelControl (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (c : ℝ)
    (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0) : Prop where
  /-- The upward control is adapted to `ℱ`. -/
  adaptedPos : Adapted ℱ (fun t ω ↦ ξPos ω t)
  /-- The downward control is adapted to `ℱ`. -/
  adaptedNeg : Adapted ℱ (fun t ω ↦ ξNeg ω t)
  /-- The upward control is nonnegative at time `0`. -/
  nonneg_zeroPos : ∀ ω, 0 ≤ ξPos ω 0
  /-- The downward control is nonnegative at time `0`. -/
  nonneg_zeroNeg : ∀ ω, 0 ≤ ξNeg ω 0
  /-- The total cumulative fuel spent stays below `c` almost surely at all times. -/
  fuel_bound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξPos ω t + ξNeg ω t ≤ c

theorem isFiniteFuelControl_iff :
    IsFiniteFuelControl ℱ P c ξPos ξNeg ↔
      Adapted ℱ (fun t ω ↦ ξPos ω t) ∧ Adapted ℱ (fun t ω ↦ ξNeg ω t) ∧
      (∀ ω, 0 ≤ ξPos ω 0) ∧ (∀ ω, 0 ≤ ξNeg ω 0) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξPos ω t + ξNeg ω t ≤ c :=
  ⟨fun h ↦ ⟨h.adaptedPos, h.adaptedNeg, h.nonneg_zeroPos, h.nonneg_zeroNeg, h.fuel_bound⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsFiniteFuelControl

theorem nonneg_pos (h : IsFiniteFuelControl ℱ P c ξPos ξNeg) (ω : Ω) (t : ℝ≥0) : 0 ≤ ξPos ω t :=
  (h.nonneg_zeroPos ω).trans ((ξPos ω).mono (by positivity))

theorem nonneg_neg (h : IsFiniteFuelControl ℱ P c ξPos ξNeg) (ω : Ω) (t : ℝ≥0) : 0 ≤ ξNeg ω t :=
  (h.nonneg_zeroNeg ω).trans ((ξNeg ω).mono (by positivity))

theorem ae_le_fuel_pos (h : IsFiniteFuelControl ℱ P c ξPos ξNeg) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξPos ω t ≤ c :=
  h.fuel_bound.mono fun ω hω t ↦ by linarith [h.nonneg_neg ω t, hω t]

theorem ae_le_fuel_neg (h : IsFiniteFuelControl ℱ P c ξPos ξNeg) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξNeg ω t ≤ c :=
  h.fuel_bound.mono fun ω hω t ↦ by linarith [h.nonneg_pos ω t, hω t]

theorem ae_abs_sub_le_fuel (h : IsFiniteFuelControl ℱ P c ξPos ξNeg) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |ξPos ω t - ξNeg ω t| ≤ c :=
  h.fuel_bound.mono fun ω hω t ↦
    abs_le.mpr ⟨by linarith [h.nonneg_pos ω t, hω t], by linarith [h.nonneg_neg ω t, hω t]⟩

/-- Swapping the upward and downward controls preserves finite-fuel admissibility. -/
theorem swap (h : IsFiniteFuelControl ℱ P c ξPos ξNeg) : IsFiniteFuelControl ℱ P c ξNeg ξPos :=
  ⟨h.adaptedNeg, h.adaptedPos, h.nonneg_zeroNeg, h.nonneg_zeroPos,
    h.fuel_bound.mono fun _ hω t ↦ by rw [add_comm]; exact hω t⟩

theorem mono_fuel (h : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hc : c ≤ c') :
    IsFiniteFuelControl ℱ P c' ξPos ξNeg :=
  ⟨h.adaptedPos, h.adaptedNeg, h.nonneg_zeroPos, h.nonneg_zeroNeg,
    h.fuel_bound.mono fun _ hω t ↦ (hω t).trans hc⟩

/-- Zero-fuel reduction: for `c ≤ 0`, both control components vanish almost surely. -/
theorem ae_eq_zero_of_fuel_nonpos (h : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hc : c ≤ 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξPos ω t = 0 ∧ ξNeg ω t = 0 :=
  h.fuel_bound.mono fun ω hω t ↦
    ⟨by linarith [h.nonneg_pos ω t, h.nonneg_neg ω t, (hω t).trans hc],
     by linarith [h.nonneg_pos ω t, h.nonneg_neg ω t, (hω t).trans hc]⟩

theorem ae_eq_zero_of_fuel_eq_zero (h : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hc : c = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξPos ω t = 0 ∧ ξNeg ω t = 0 := h.ae_eq_zero_of_fuel_nonpos hc.le

end IsFiniteFuelControl

/-- A finite-fuel singular control is monotone (downward-only) when `ξPos` vanishes identically. -/
def IsMonotoneFiniteFuelControl (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (c : ℝ)
    (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0) : Prop :=
  IsFiniteFuelControl ℱ P c ξPos ξNeg ∧ ∀ ω t, ξPos ω t = 0

@[simp] theorem isMonotoneFiniteFuelControl_iff :
    IsMonotoneFiniteFuelControl ℱ P c ξPos ξNeg ↔
      IsFiniteFuelControl ℱ P c ξPos ξNeg ∧ ∀ ω t, ξPos ω t = 0 := Iff.rfl

theorem IsMonotoneFiniteFuelControl.isFiniteFuelControl
    (h : IsMonotoneFiniteFuelControl ℱ P c ξPos ξNeg) : IsFiniteFuelControl ℱ P c ξPos ξNeg := h.1

theorem IsMonotoneFiniteFuelControl.pos_eq_zero
    (h : IsMonotoneFiniteFuelControl ℱ P c ξPos ξNeg) (ω : Ω) (t : ℝ≥0) : ξPos ω t = 0 := h.2 ω t

/-- The identically zero `StieltjesFunction ℝ≥0`. -/
def zeroStieltjes : StieltjesFunction ℝ≥0 := 0

theorem zeroStieltjes_def : zeroStieltjes = (0 : StieltjesFunction ℝ≥0) := rfl

@[simp] theorem zeroStieltjes_apply (t : ℝ≥0) : zeroStieltjes t = 0 := rfl

@[simp] theorem measure_zeroStieltjes : zeroStieltjes.measure = 0 := StieltjesFunction.measure_zero

/-- The pair of zero controls is an admissible finite-fuel control whenever `0 ≤ c`. -/
theorem isFiniteFuelControl_zero (hc : 0 ≤ c) :
    IsFiniteFuelControl ℱ P c (fun _ ↦ zeroStieltjes) (fun _ ↦ zeroStieltjes) :=
  ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    Eventually.of_forall fun _ _ ↦ by simpa using hc⟩

/-- The pair of zero controls is an admissible monotone finite-fuel control whenever `0 ≤ c`. -/
theorem isMonotoneFiniteFuelControl_zero (hc : 0 ≤ c) :
    IsMonotoneFiniteFuelControl ℱ P c (fun _ ↦ zeroStieltjes) (fun _ ↦ zeroStieltjes) :=
  ⟨isFiniteFuelControl_zero hc, fun _ _ ↦ rfl⟩

/-- Single-impulse step `StieltjesFunction ℝ≥0` of height `a ≥ 0` jumping at `σ : WithTop ℝ≥0`:
equals `a` for `t ≥ σ` and `0` for `t < σ` (identically `0` if `σ = ⊤`). -/
def stepStieltjes (a : ℝ) (ha : 0 ≤ a) (σ : WithTop ℝ≥0) : StieltjesFunction ℝ≥0 where
  toFun t := if σ ≤ (t : WithTop ℝ≥0) then a else 0
  mono' s t hst := by
    dsimp only; split_ifs with hs ht ht
    · exact le_rfl
    · exact absurd (hs.trans (WithTop.coe_le_coe.mpr hst)) ht
    · exact ha
    · exact le_rfl
  right_continuous' x := by
    by_cases hx : σ ≤ (x : WithTop ℝ≥0)
    · exact continuousWithinAt_const.congr
        (fun _ ht ↦ ite_eq_left (hx.trans (WithTop.coe_le_coe.mpr ht))) (ite_eq_left hx)
    · cases σ with
      | top =>
        exact continuousWithinAt_const.congr
          (fun t _ ↦ ite_eq_right (WithTop.coe_lt_top t).not_ge) (ite_eq_right hx)
      | coe s =>
        have hxs : x < s := by simpa only [not_le, WithTop.coe_lt_coe] using hx
        refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (ite_eq_right hx)
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hxs)] with t ht
        exact ite_eq_right (not_le.mpr (WithTop.coe_lt_coe.mpr (show t < s from ht)))

section StepStieltjes
variable (a : ℝ) (ha : 0 ≤ a)

@[simp] theorem stepStieltjes_apply (σ : WithTop ℝ≥0) (t : ℝ≥0) :
    stepStieltjes a ha σ t = if σ ≤ (t : WithTop ℝ≥0) then a else 0 := rfl

theorem stepStieltjes_apply_of_le {σ : WithTop ℝ≥0} {t : ℝ≥0} (h : σ ≤ (t : WithTop ℝ≥0)) :
    stepStieltjes a ha σ t = a := ite_eq_left h

theorem stepStieltjes_apply_of_lt {σ : WithTop ℝ≥0} {t : ℝ≥0} (h : (t : WithTop ℝ≥0) < σ) :
    stepStieltjes a ha σ t = 0 := ite_eq_right (not_le.mpr h)

@[simp] theorem stepStieltjes_top : stepStieltjes a ha ⊤ = zeroStieltjes := by
  ext t; rw [stepStieltjes_apply, zeroStieltjes_apply, ite_eq_right (WithTop.coe_lt_top t).not_ge]

@[simp] theorem stepStieltjes_zero :
    stepStieltjes a ha (0 : WithTop ℝ≥0) = StieltjesFunction.const ℝ≥0 a := by
  ext t; rw [stepStieltjes_apply, StieltjesFunction.const_apply, ← WithTop.coe_zero,
    ite_eq_left (WithTop.coe_le_coe.mpr (by positivity))]

theorem stepStieltjes_nonneg (σ : WithTop ℝ≥0) (t : ℝ≥0) : 0 ≤ stepStieltjes a ha σ t := by
  rw [stepStieltjes_apply]; split_ifs <;> linarith

theorem stepStieltjes_le (σ : WithTop ℝ≥0) (t : ℝ≥0) : stepStieltjes a ha σ t ≤ a := by
  rw [stepStieltjes_apply]; split_ifs <;> linarith

/-- For a strictly positive jump time `0 < s`, the Lebesgue--Stieltjes measure of
`stepStieltjes a ha s` is `ENNReal.ofReal a • Measure.dirac s`. -/
theorem measure_stepStieltjes_of_pos {s : ℝ≥0} (hs : 0 < s) :
    (stepStieltjes a ha (s : WithTop ℝ≥0)).measure = ENNReal.ofReal a • Measure.dirac s := by
  have : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac s) := ⟨by simp⟩
  refine (Measure.ext_of_Iic _ (stepStieltjes a ha (s : WithTop ℝ≥0)).measure fun t ↦ ?_).symm
  rw [StieltjesFunction.measure_Iic_nnreal, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iic, stepStieltjes_apply, stepStieltjes_apply,
    ite_eq_right (not_le.mpr (WithTop.coe_lt_coe.mpr hs)), sub_zero]
  by_cases hst : s ≤ t
  · rw [ite_eq_left (WithTop.coe_le_coe.mpr hst), indicator_of_mem hst, Pi.one_apply, mul_one]
  · rw [ite_eq_right (by simpa only [WithTop.coe_le_coe] using hst),
      indicator_of_notMem hst, mul_zero, ENNReal.ofReal_zero]

/-- Evaluating a single-impulse step Stieltjes function at a stopping time yields an adapted
process. -/
theorem adapted_stepStieltjes {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) :
    Adapted ℱ (fun t ω ↦ stepStieltjes a ha (σ ω) t) := fun t ↦ by
  have heq : (fun ω ↦ stepStieltjes a ha (σ ω) t) =
      Set.indicator {ω | σ ω ≤ (t : WithTop ℝ≥0)} (fun _ ↦ a) := by
    ext ω; rw [stepStieltjes_apply, Set.indicator]; simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl
  change Measurable[ℱ t] (fun ω ↦ stepStieltjes a ha (σ ω) t)
  rw [heq]; exact measurable_const.indicator (hσ.measurableSet_le t)

/-- A single-impulse step at a stopping time `σ` with size `a ∈ [0, c]` defines an admissible
monotone finite-fuel singular control. -/
theorem isMonotoneFiniteFuelControl_stepStieltjes (hac : a ≤ c) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) :
    IsMonotoneFiniteFuelControl ℱ P c (fun _ ↦ zeroStieltjes)
      (fun ω ↦ stepStieltjes a ha (σ ω)) :=
  ⟨⟨fun _ ↦ measurable_const, adapted_stepStieltjes a ha hσ, fun _ ↦ le_rfl,
    fun ω ↦ stepStieltjes_nonneg a ha (σ ω) 0, Eventually.of_forall fun ω t ↦ by
      simp only [zeroStieltjes_apply, zero_add]
      exact (stepStieltjes_le a ha (σ ω) t).trans hac⟩, fun _ _ ↦ rfl⟩

end StepStieltjes
end Controls

/-! ### Discounted Lebesgue--Stieltjes fuel cost -/

section StieltjesCost

/-- Extended-nonnegative discounted Lebesgue--Stieltjes fuel cost of `f : StieltjesFunction ℝ≥0`
up to horizon `τ : WithTop ℝ≥0`, including the initial jump `f 0` at time `0`. -/
def stieltjesDiscountedCostENNReal (α : ℝ) (f : StieltjesFunction ℝ≥0) (τ : WithTop ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (f 0) + match τ with
    | (t : ℝ≥0) =>
      ∫⁻ u in Set.Ioc (0 : ℝ≥0) t, ENNReal.ofReal (Real.exp (-α * (u : ℝ))) ∂f.measure
    | ⊤ => ∫⁻ u in Set.Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (-α * (u : ℝ))) ∂f.measure

theorem stieltjesDiscountedCostENNReal_def (α : ℝ) (f : StieltjesFunction ℝ≥0) (τ : WithTop ℝ≥0) :
    stieltjesDiscountedCostENNReal α f τ = ENNReal.ofReal (f 0) + match τ with
      | (t : ℝ≥0) =>
        ∫⁻ u in Set.Ioc (0 : ℝ≥0) t, ENNReal.ofReal (Real.exp (-α * (u : ℝ))) ∂f.measure
      | ⊤ => ∫⁻ u in Set.Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (-α * (u : ℝ))) ∂f.measure := rfl

theorem stieltjesDiscountedCostENNReal_coe (α : ℝ) (f : StieltjesFunction ℝ≥0) (t : ℝ≥0) :
    stieltjesDiscountedCostENNReal α f (t : WithTop ℝ≥0) = ENNReal.ofReal (f 0) +
      ∫⁻ u in Set.Ioc (0 : ℝ≥0) t, ENNReal.ofReal (Real.exp (-α * (u : ℝ))) ∂f.measure := rfl

@[simp] theorem stieltjesDiscountedCostENNReal_top (α : ℝ) (f : StieltjesFunction ℝ≥0) :
    stieltjesDiscountedCostENNReal α f ⊤ = ENNReal.ofReal (f 0) +
      ∫⁻ u in Set.Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (-α * (u : ℝ))) ∂f.measure := rfl

@[simp] theorem stieltjesDiscountedCostENNReal_zero (α : ℝ) (f : StieltjesFunction ℝ≥0) :
    stieltjesDiscountedCostENNReal α f 0 = ENNReal.ofReal (f 0) := by
  rw [← WithTop.coe_zero, stieltjesDiscountedCostENNReal_coe]; simp

/-- Real-valued discounted Lebesgue--Stieltjes fuel cost. Guard finiteness via
`stieltjesDiscountedCostENNReal_coe_lt_top` or `stieltjesDiscountedCostENNReal_le_of_nonneg`. -/
def stieltjesDiscountedCost (α : ℝ) (f : StieltjesFunction ℝ≥0) (τ : WithTop ℝ≥0) : ℝ :=
  (stieltjesDiscountedCostENNReal α f τ).toReal

theorem stieltjesDiscountedCost_def (α : ℝ) (f : StieltjesFunction ℝ≥0) (τ : WithTop ℝ≥0) :
    stieltjesDiscountedCost α f τ = (stieltjesDiscountedCostENNReal α f τ).toReal := rfl

theorem stieltjesDiscountedCost_nonneg (α : ℝ) (f : StieltjesFunction ℝ≥0) (τ : WithTop ℝ≥0) :
    0 ≤ stieltjesDiscountedCost α f τ := ENNReal.toReal_nonneg

@[simp] theorem stieltjesDiscountedCostENNReal_zeroStieltjes (α : ℝ) (τ : WithTop ℝ≥0) :
    stieltjesDiscountedCostENNReal α zeroStieltjes τ = 0 := by
  cases τ with | top => simp | coe t => rw [stieltjesDiscountedCostENNReal_coe]; simp

@[simp] theorem stieltjesDiscountedCost_zeroStieltjes (α : ℝ) (τ : WithTop ℝ≥0) :
    stieltjesDiscountedCost α zeroStieltjes τ = 0 := by simp [stieltjesDiscountedCost_def]

/-- The extended discounted fuel cost is monotone in the stopping horizon `τ`. -/
theorem stieltjesDiscountedCostENNReal_mono (α : ℝ) (f : StieltjesFunction ℝ≥0) :
    Monotone (stieltjesDiscountedCostENNReal α f) := fun τ₁ τ₂ hτ ↦ by
  rcases τ₁ with _ | t₁ <;> rcases τ₂ with _ | t₂
  · exact le_rfl
  · exact absurd hτ (WithTop.coe_lt_top t₂).not_ge
  · exact add_le_add le_rfl (lintegral_mono_set Ioc_subset_Ioi_self)
  · exact add_le_add le_rfl
      (lintegral_mono_set (Ioc_subset_Ioc_right (WithTop.coe_le_coe.mp hτ)))

private lemma ofReal_exp_neg_mul_le_one {α : ℝ} (hα : 0 ≤ α) (u : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-α * (u : ℝ))) ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg]))

private lemma stieltjesDiscountedCostENNReal_coe_le_add {α : ℝ} (hα : 0 ≤ α)
    (f : StieltjesFunction ℝ≥0) (t : ℝ≥0) :
    stieltjesDiscountedCostENNReal α f (t : WithTop ℝ≥0) ≤
      ENNReal.ofReal (f 0) + ENNReal.ofReal (f t - f 0) :=
  (add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioc fun u _ ↦
    ofReal_exp_neg_mul_le_one hα u)).trans_eq (by
      rw [setLIntegral_one, StieltjesFunction.measure_Ioc])

/-- For `0 ≤ α` and `0 ≤ f 0`, the finite-horizon discounted fuel cost is at most `ofReal (f t)`. -/
theorem stieltjesDiscountedCostENNReal_coe_le_of_nonneg {α : ℝ} (hα : 0 ≤ α)
    {f : StieltjesFunction ℝ≥0} (hf0 : 0 ≤ f 0) (t : ℝ≥0) :
    stieltjesDiscountedCostENNReal α f (t : WithTop ℝ≥0) ≤ ENNReal.ofReal (f t) :=
  (stieltjesDiscountedCostENNReal_coe_le_add hα f t).trans_eq <| by
    rw [← ENNReal.ofReal_add hf0 (sub_nonneg.mpr (f.mono (by positivity))), add_sub_cancel]

/-- For `0 ≤ α` and any finite time `t : ℝ≥0`, the discounted fuel cost is strictly finite. -/
theorem stieltjesDiscountedCostENNReal_coe_lt_top {α : ℝ} (hα : 0 ≤ α)
    (f : StieltjesFunction ℝ≥0) (t : ℝ≥0) :
    stieltjesDiscountedCostENNReal α f (t : WithTop ℝ≥0) < ∞ :=
  (stieltjesDiscountedCostENNReal_coe_le_add hα f t).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

/-- Uniform upper bound on the discounted fuel cost for arbitrary (possibly infinite) horizon `τ`
when `f` is bounded above by `M`, `0 ≤ α`, and `0 ≤ f 0`. -/
theorem stieltjesDiscountedCostENNReal_le_of_nonneg {α M : ℝ} (hα : 0 ≤ α)
    {f : StieltjesFunction ℝ≥0} (hf0 : 0 ≤ f 0) (hM : ∀ u : ℝ≥0, f u ≤ M) (τ : WithTop ℝ≥0) :
    stieltjesDiscountedCostENNReal α f τ ≤ ENNReal.ofReal M := by
  cases τ with
  | coe t =>
    exact (stieltjesDiscountedCostENNReal_coe_le_of_nonneg hα hf0 t).trans
      (ENNReal.ofReal_le_ofReal (hM t))
  | top =>
    have hbdd : BddAbove (range f) := ⟨M, by rintro _ ⟨u, rfl⟩; exact hM u⟩
    have hl : Tendsto f atTop (𝓝 (⨆ u, f u)) := tendsto_atTop_ciSup f.mono hbdd
    calc _ ≤ ENNReal.ofReal (f 0) + ∫⁻ _ in Set.Ioi (0 : ℝ≥0), (1 : ℝ≥0∞) ∂f.measure :=
          add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioi fun u _ ↦
            ofReal_exp_neg_mul_le_one hα u)
      _ = ENNReal.ofReal (f 0) + ENNReal.ofReal ((⨆ u, f u) - f 0) := by
          rw [setLIntegral_one, f.measure_Ioi hl]
      _ = ENNReal.ofReal (⨆ u, f u) := by
          rw [← ENNReal.ofReal_add hf0 (sub_nonneg.mpr (le_ciSup hbdd 0)), add_sub_cancel]
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (le_of_tendsto hl (Eventually.of_forall hM))

theorem stieltjesDiscountedCost_le_of_nonneg {α M : ℝ} (hα : 0 ≤ α)
    {f : StieltjesFunction ℝ≥0} (hf0 : 0 ≤ f 0) (hM : ∀ u : ℝ≥0, f u ≤ M) (τ : WithTop ℝ≥0) :
    stieltjesDiscountedCost α f τ ≤ M := by
  rw [stieltjesDiscountedCost_def, ← ENNReal.toReal_ofReal (hf0.trans (hM 0))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (stieltjesDiscountedCostENNReal_le_of_nonneg hα hf0 hM τ)

/-- Exact single-interval lower bound for the discounted Stieltjes integral over `(s, t]`. -/
theorem ofReal_exp_mul_sub_le_setLIntegral_Ioc {α : ℝ} (hα : 0 ≤ α)
    (f : StieltjesFunction ℝ≥0) (s t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-α * (t : ℝ)) * (f t - f s)) ≤
      ∫⁻ u in Set.Ioc s t, ENNReal.ofReal (Real.exp (-α * (u : ℝ))) ∂f.measure :=
  calc _ = ENNReal.ofReal (Real.exp (-α * (t : ℝ))) * ENNReal.ofReal (f t - f s) :=
        ENNReal.ofReal_mul (Real.exp_pos _).le
    _ = ∫⁻ _ in Set.Ioc s t, ENNReal.ofReal (Real.exp (-α * (t : ℝ))) ∂f.measure := by
        rw [setLIntegral_const, StieltjesFunction.measure_Ioc]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun _ hu ↦ ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_le_coe.mpr hu.2]))

private lemma sum_setLIntegral_Ioc_eq {μ : Measure ℝ≥0} (g : ℝ≥0 → ℝ≥0∞)
    {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫⁻ u in Set.Ioc (t k) (t (k + 1)), g u ∂μ =
      ∫⁻ u in Set.Ioc (t 0) (t n), g u ∂μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih,
      ← Set.Ioc_union_Ioc_eq_Ioc (ht (Nat.zero_le k)) (ht (Nat.le_succ k)),
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]

/-- Finite-partition telescoping lower bound in `ℝ≥0∞` for any monotone grid starting at `t 0 = 0`
with `(t n : WithTop ℝ≥0) ≤ τ`. -/
theorem ofReal_sum_le_stieltjesDiscountedCostENNReal {α : ℝ} (hα : 0 ≤ α)
    {f : StieltjesFunction ℝ≥0} (hf0 : 0 ≤ f 0) {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0)
    {n : ℕ} {τ : WithTop ℝ≥0} (hτ : (t n : WithTop ℝ≥0) ≤ τ) :
    ENNReal.ofReal (f 0 + ∑ k ∈ Finset.range n,
      Real.exp (-α * (t (k + 1) : ℝ)) * (f (t (k + 1)) - f (t k))) ≤
      stieltjesDiscountedCostENNReal α f τ := by
  have hterm : ∀ k ∈ Finset.range n,
      0 ≤ Real.exp (-α * (t (k + 1) : ℝ)) * (f (t (k + 1)) - f (t k)) := fun k _ ↦
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (f.mono (ht (Nat.le_succ k))))
  rw [ENNReal.ofReal_add hf0 (Finset.sum_nonneg hterm), ENNReal.ofReal_sum_of_nonneg hterm]
  have hsum := (Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦
    ofReal_exp_mul_sub_le_setLIntegral_Ioc hα f (t k) (t (k + 1))).trans_eq
    ((sum_setLIntegral_Ioc_eq _ ht n).trans (by rw [ht0]))
  exact (add_le_add le_rfl hsum).trans (stieltjesDiscountedCostENNReal_mono α f hτ)

/-- Real-valued telescoping lower bound whenever the discounted cost at horizon `τ` is finite. -/
theorem sum_le_stieltjesDiscountedCost_of_ne_top {α : ℝ} (hα : 0 ≤ α)
    {f : StieltjesFunction ℝ≥0} (hf0 : 0 ≤ f 0) {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0)
    {n : ℕ} {τ : WithTop ℝ≥0} (hτ : (t n : WithTop ℝ≥0) ≤ τ)
    (hfin : stieltjesDiscountedCostENNReal α f τ ≠ ∞) :
    f 0 + ∑ k ∈ Finset.range n,
      Real.exp (-α * (t (k + 1) : ℝ)) * (f (t (k + 1)) - f (t k)) ≤
      stieltjesDiscountedCost α f τ := by
  rw [stieltjesDiscountedCost_def, ← ENNReal.toReal_ofReal (add_nonneg hf0 (Finset.sum_nonneg
    fun k _ ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (f.mono (ht (Nat.le_succ k))))))]
  exact ENNReal.toReal_mono hfin (ofReal_sum_le_stieltjesDiscountedCostENNReal hα hf0 ht ht0 hτ)

/-- Finite-horizon real-valued telescoping lower bound (no global upper bound on `f` needed). -/
theorem sum_le_stieltjesDiscountedCost_coe {α : ℝ} (hα : 0 ≤ α)
    {f : StieltjesFunction ℝ≥0} (hf0 : 0 ≤ f 0) {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0)
    {n : ℕ} {u : ℝ≥0} (hu : t n ≤ u) :
    f 0 + ∑ k ∈ Finset.range n,
      Real.exp (-α * (t (k + 1) : ℝ)) * (f (t (k + 1)) - f (t k)) ≤
      stieltjesDiscountedCost α f (u : WithTop ℝ≥0) :=
  sum_le_stieltjesDiscountedCost_of_ne_top hα hf0 ht ht0 (WithTop.coe_le_coe.mpr hu)
    (stieltjesDiscountedCostENNReal_coe_lt_top hα f u).ne

/-- General-horizon real-valued telescoping lower bound when `f` is bounded above by `M`. -/
theorem sum_le_stieltjesDiscountedCost_of_bddAbove {α M : ℝ} (hα : 0 ≤ α)
    {f : StieltjesFunction ℝ≥0} (hf0 : 0 ≤ f 0) (hM : ∀ u : ℝ≥0, f u ≤ M)
    {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0)
    {n : ℕ} {τ : WithTop ℝ≥0} (hτ : (t n : WithTop ℝ≥0) ≤ τ) :
    f 0 + ∑ k ∈ Finset.range n,
      Real.exp (-α * (t (k + 1) : ℝ)) * (f (t (k + 1)) - f (t k)) ≤
      stieltjesDiscountedCost α f τ :=
  sum_le_stieltjesDiscountedCost_of_ne_top hα hf0 ht ht0 hτ
    ((stieltjesDiscountedCostENNReal_le_of_nonneg hα hf0 hM τ).trans_lt ENNReal.ofReal_lt_top).ne

/-- Exact evaluation of the extended discounted fuel cost for a single-impulse step function
`stepStieltjes a ha σ` at any horizon `τ : WithTop ℝ≥0`. -/
theorem stieltjesDiscountedCostENNReal_stepStieltjes (α a : ℝ) (ha : 0 ≤ a) (σ τ : WithTop ℝ≥0) :
    stieltjesDiscountedCostENNReal α (stepStieltjes a ha σ) τ =
      if σ ≤ τ then match σ with
        | (s : ℝ≥0) => ENNReal.ofReal (Real.exp (-α * (s : ℝ)) * a)
        | ⊤ => 0
      else 0 := by
  cases σ with
  | top => simp
  | coe s =>
    by_cases hs : s = 0
    · subst hs
      rw [ite_eq_left (by rw [WithTop.coe_zero]; exact bot_le)]
      cases τ with
      | top => rw [stieltjesDiscountedCostENNReal_top, WithTop.coe_zero]; simp
      | coe t => rw [stieltjesDiscountedCostENNReal_coe, WithTop.coe_zero]; simp
    · have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs
      have hmeas : Measurable fun u : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-α * (u : ℝ))) :=
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable
      have hf0 : stepStieltjes a ha (s : WithTop ℝ≥0) 0 = 0 :=
        stepStieltjes_apply_of_lt a ha (WithTop.coe_lt_coe.mpr hs_pos)
      have hint : ∀ (S : Set ℝ≥0) [Decidable (s ∈ S)], MeasurableSet S →
          ∫⁻ u in S, ENNReal.ofReal (Real.exp (-α * (u : ℝ))) ∂(stepStieltjes a ha s).measure =
            S.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ)) * a)) s :=
        fun S _ hS ↦ by
          rw [measure_stepStieltjes_of_pos a ha hs_pos, Measure.restrict_smul,
            lintegral_smul_measure, smul_eq_mul, setLIntegral_dirac' hmeas hS]
          by_cases h : s ∈ S
          · rw [ite_eq_left h, indicator_of_mem h, ← ENNReal.ofReal_mul ha, mul_comm a]
          · rw [ite_eq_right h, indicator_of_notMem h, mul_zero]
      cases τ with
      | top =>
        rw [stieltjesDiscountedCostENNReal_top, hf0, ENNReal.ofReal_zero, zero_add,
          hint _ measurableSet_Ioi, indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ≥0) from hs_pos),
          ite_eq_left le_top]
      | coe t =>
        rw [stieltjesDiscountedCostENNReal_coe, hf0, ENNReal.ofReal_zero, zero_add,
          hint _ measurableSet_Ioc]
        by_cases hst : s ≤ t
        · rw [indicator_of_mem (show s ∈ Set.Ioc (0 : ℝ≥0) t from ⟨hs_pos, hst⟩),
            ite_eq_left (WithTop.coe_le_coe.mpr hst)]
        · rw [indicator_of_notMem (show s ∉ Set.Ioc (0 : ℝ≥0) t from fun h ↦ hst h.2),
            ite_eq_right (by simpa only [WithTop.coe_le_coe] using hst)]

/-- Exact evaluation of the real-valued discounted fuel cost for a single-impulse step function
`stepStieltjes a ha σ` at any horizon `τ : WithTop ℝ≥0`. -/
theorem stieltjesDiscountedCost_stepStieltjes (α a : ℝ) (ha : 0 ≤ a) (σ τ : WithTop ℝ≥0) :
    stieltjesDiscountedCost α (stepStieltjes a ha σ) τ =
      if σ ≤ τ then match σ with
        | (s : ℝ≥0) => Real.exp (-α * (s : ℝ)) * a
        | ⊤ => 0
      else 0 := by
  rw [stieltjesDiscountedCost_def, stieltjesDiscountedCostENNReal_stepStieltjes]
  cases σ with
  | top => split_ifs <;> simp
  | coe s => split_ifs <;> simp [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le ha)]

end StieltjesCost

/-! ### Controlled state, pathwise cost, expected cost, and value functions -/

section CostAndValue

variable {Ω : Type*} {α lam delta x c : ℝ} {W Y : ℝ≥0 → Ω → ℝ}
  {ξPos ξNeg : Ω → StieltjesFunction ℝ≥0}

/-- Controlled state process `Y_t = x + W_t + ξ⁺_t - ξ⁻_t` starting from initial position `x`. -/
def controlledPosition (x : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + W t ω + ξPos ω t - ξNeg ω t

theorem controlledPosition_def (t : ℝ≥0) (ω : Ω) :
    controlledPosition x W ξPos ξNeg t ω = x + W t ω + ξPos ω t - ξNeg ω t := rfl

@[simp] theorem controlledPosition_zero_controls (t : ℝ≥0) (ω : Ω) :
    controlledPosition x W (fun _ ↦ zeroStieltjes) (fun _ ↦ zeroStieltjes) t ω = x + W t ω := by
  simp [controlledPosition_def]

theorem controlledPosition_neg_symm (t : ℝ≥0) (ω : Ω) :
    controlledPosition (-x) (fun s ω' ↦ -W s ω') ξNeg ξPos t ω =
      -controlledPosition x W ξPos ξNeg t ω := by simp only [controlledPosition_def]; ring

/-- Remaining fuel process `C_t = c - (ξ⁺_t + ξ⁻_t)`. -/
def remainingFuel (c : ℝ) (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  c - (ξPos ω t + ξNeg ω t)

theorem remainingFuel_def (t : ℝ≥0) (ω : Ω) :
    remainingFuel c ξPos ξNeg t ω = c - (ξPos ω t + ξNeg ω t) := rfl

theorem remainingFuel_swap (t : ℝ≥0) (ω : Ω) :
    remainingFuel c ξNeg ξPos t ω = remainingFuel c ξPos ξNeg t ω := by
  simp only [remainingFuel_def, add_comm]

theorem remainingFuel_antitone (ω : Ω) : Antitone (fun t ↦ remainingFuel c ξPos ξNeg t ω) :=
  fun _ _ hst ↦ sub_le_sub_left (add_le_add ((ξPos ω).mono hst) ((ξNeg ω).mono hst)) c

section AdaptedState
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

theorem adapted_controlledPosition (hW : Adapted ℱ W)
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) :
    Adapted ℱ (controlledPosition x W ξPos ξNeg) := fun t ↦
  ((measurable_const.add (hW t)).add (hξ.adaptedPos t)).sub (hξ.adaptedNeg t)

theorem adapted_remainingFuel (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) :
    Adapted ℱ (remainingFuel c ξPos ξNeg) := fun t ↦
  measurable_const.sub ((hξ.adaptedPos t).add (hξ.adaptedNeg t))

theorem remainingFuel_ae_nonneg (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ remainingFuel c ξPos ξNeg t ω :=
  hξ.fuel_bound.mono fun _ hω t ↦ sub_nonneg.mpr (hω t)
end AdaptedState

/-- Pathwise extended-nonnegative discounted running quadratic cost. -/
def runningQuadraticCostENNReal (α lam : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : WithTop ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  match τ with
  | (t : ℝ≥0) => ∫⁻ s in Set.Ioc (0 : ℝ) (t : ℝ),
      ENNReal.ofReal (Real.exp (-α * s) * lam * Y s.toNNReal ω ^ 2)
  | ⊤ => ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-α * s) * lam * Y s.toNNReal ω ^ 2)

theorem runningQuadraticCostENNReal_def (τ : WithTop ℝ≥0) (ω : Ω) :
    runningQuadraticCostENNReal α lam Y τ ω = match τ with
      | (t : ℝ≥0) => ∫⁻ s in Set.Ioc (0 : ℝ) (t : ℝ),
          ENNReal.ofReal (Real.exp (-α * s) * lam * Y s.toNNReal ω ^ 2)
      | ⊤ => ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-α * s) * lam * Y s.toNNReal ω ^ 2) := rfl

theorem runningQuadraticCostENNReal_coe (t : ℝ≥0) (ω : Ω) :
    runningQuadraticCostENNReal α lam Y (t : WithTop ℝ≥0) ω = ∫⁻ s in Set.Ioc (0 : ℝ) (t : ℝ),
      ENNReal.ofReal (Real.exp (-α * s) * lam * Y s.toNNReal ω ^ 2) := rfl

@[simp] theorem runningQuadraticCostENNReal_top (ω : Ω) :
    runningQuadraticCostENNReal α lam Y ⊤ ω = ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-α * s) * lam * Y s.toNNReal ω ^ 2) := rfl

@[simp] theorem runningQuadraticCostENNReal_zero (ω : Ω) :
    runningQuadraticCostENNReal α lam Y 0 ω = 0 := by
  rw [← WithTop.coe_zero, runningQuadraticCostENNReal_coe]; simp

theorem runningQuadraticCostENNReal_neg (τ : WithTop ℝ≥0) (ω : Ω) :
    runningQuadraticCostENNReal α lam (fun t ω' ↦ -Y t ω') τ ω =
      runningQuadraticCostENNReal α lam Y τ ω := by
  cases τ with
  | top => simp
  | coe t => rw [runningQuadraticCostENNReal_coe, runningQuadraticCostENNReal_coe]; simp

/-- Pathwise extended-nonnegative discounted terminal quadratic cost (`0` when `τ = ⊤`). -/
def terminalQuadraticCostENNReal (α delta : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : WithTop ℝ≥0) (ω : Ω) :
    ℝ≥0∞ :=
  match τ with
  | (t : ℝ≥0) => ENNReal.ofReal (Real.exp (-α * (t : ℝ)) * delta * Y t ω ^ 2)
  | ⊤ => 0

theorem terminalQuadraticCostENNReal_def (τ : WithTop ℝ≥0) (ω : Ω) :
    terminalQuadraticCostENNReal α delta Y τ ω = match τ with
      | (t : ℝ≥0) => ENNReal.ofReal (Real.exp (-α * (t : ℝ)) * delta * Y t ω ^ 2)
      | ⊤ => 0 := rfl

theorem terminalQuadraticCostENNReal_coe (t : ℝ≥0) (ω : Ω) :
    terminalQuadraticCostENNReal α delta Y (t : WithTop ℝ≥0) ω =
      ENNReal.ofReal (Real.exp (-α * (t : ℝ)) * delta * Y t ω ^ 2) := rfl

@[simp] theorem terminalQuadraticCostENNReal_top (ω : Ω) :
    terminalQuadraticCostENNReal α delta Y ⊤ ω = 0 := rfl

@[simp] theorem terminalQuadraticCostENNReal_zero (ω : Ω) :
    terminalQuadraticCostENNReal α delta Y 0 ω = ENNReal.ofReal (delta * Y 0 ω ^ 2) := by
  rw [← WithTop.coe_zero, terminalQuadraticCostENNReal_coe]; simp

theorem terminalQuadraticCostENNReal_neg (τ : WithTop ℝ≥0) (ω : Ω) :
    terminalQuadraticCostENNReal α delta (fun t ω' ↦ -Y t ω') τ ω =
      terminalQuadraticCostENNReal α delta Y τ ω := by
  cases τ with
  | top => simp
  | coe t => rw [terminalQuadraticCostENNReal_coe, terminalQuadraticCostENNReal_coe]; simp

/-- Total pathwise extended-nonnegative discounted cost combining running quadratic penalty,
upward and downward fuel expenditure costs, and terminal quadratic penalty. -/
def finiteFuelPathCostENNReal (α lam delta x : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  runningQuadraticCostENNReal α lam (controlledPosition x W ξPos ξNeg) (τ ω) ω +
    stieltjesDiscountedCostENNReal α (ξPos ω) (τ ω) +
    stieltjesDiscountedCostENNReal α (ξNeg ω) (τ ω) +
    terminalQuadraticCostENNReal α delta (controlledPosition x W ξPos ξNeg) (τ ω) ω

theorem finiteFuelPathCostENNReal_def (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    finiteFuelPathCostENNReal α lam delta x W ξPos ξNeg τ ω =
      runningQuadraticCostENNReal α lam (controlledPosition x W ξPos ξNeg) (τ ω) ω +
        stieltjesDiscountedCostENNReal α (ξPos ω) (τ ω) +
        stieltjesDiscountedCostENNReal α (ξNeg ω) (τ ω) +
        terminalQuadraticCostENNReal α delta (controlledPosition x W ξPos ξNeg) (τ ω) ω := rfl

@[simp] theorem finiteFuelPathCostENNReal_zero_stop (ω : Ω) :
    finiteFuelPathCostENNReal α lam delta x W
      (fun _ ↦ zeroStieltjes) (fun _ ↦ zeroStieltjes) (fun _ ↦ 0) ω =
      ENNReal.ofReal (delta * (x + W 0 ω) ^ 2) := by simp [finiteFuelPathCostENNReal_def]

/-- Pathwise reflection symmetry: negating `(x, W)` and swapping `(ξPos, ξNeg)` preserves the
pathwise finite-fuel cost. -/
theorem finiteFuelPathCostENNReal_neg_symm (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    finiteFuelPathCostENNReal α lam delta (-x) (fun t ω' ↦ -W t ω') ξNeg ξPos τ ω =
      finiteFuelPathCostENNReal α lam delta x W ξPos ξNeg τ ω := by
  have hY : controlledPosition (-x) (fun t ω' ↦ -W t ω') ξNeg ξPos =
      fun t ω' ↦ -controlledPosition x W ξPos ξNeg t ω' := by
    ext t ω'; exact controlledPosition_neg_symm t ω'
  simp only [finiteFuelPathCostENNReal_def, hY, runningQuadraticCostENNReal_neg,
    terminalQuadraticCostENNReal_neg]; ac_rfl

section ExpectedAndValue
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {τ : Ω → WithTop ℝ≥0}

/-- Expected extended-nonnegative discounted cost `∫⁻ ω, finiteFuelPathCostENNReal ... ω ∂P`. -/
def expectedFiniteFuelCostENNReal (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (α lam delta x : ℝ)
    (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0) (τ : Ω → WithTop ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, finiteFuelPathCostENNReal α lam delta x W ξPos ξNeg τ ω ∂P

theorem expectedFiniteFuelCostENNReal_def :
    expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ =
      ∫⁻ ω, finiteFuelPathCostENNReal α lam delta x W ξPos ξNeg τ ω ∂P := rfl

/-- Real-valued expected discounted cost `(expectedFiniteFuelCostENNReal ...).toReal`. -/
def expectedFiniteFuelCost (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (α lam delta x : ℝ)
    (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0) (τ : Ω → WithTop ℝ≥0) : ℝ :=
  (expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ).toReal

theorem expectedFiniteFuelCost_def : expectedFiniteFuelCost P W α lam delta x ξPos ξNeg τ =
    (expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ).toReal := rfl

theorem expectedFiniteFuelCost_nonneg :
    0 ≤ expectedFiniteFuelCost P W α lam delta x ξPos ξNeg τ := ENNReal.toReal_nonneg

/-- Reflection symmetry of the expected extended-nonnegative cost. -/
theorem expectedFiniteFuelCostENNReal_neg_symm :
    expectedFiniteFuelCostENNReal P (fun t ω ↦ -W t ω) α lam delta (-x) ξNeg ξPos τ =
      expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ :=
  lintegral_congr fun ω ↦ finiteFuelPathCostENNReal_neg_symm τ ω

/-- Reflection symmetry of the real-valued expected cost. -/
theorem expectedFiniteFuelCost_neg_symm :
    expectedFiniteFuelCost P (fun t ω ↦ -W t ω) α lam delta (-x) ξNeg ξPos τ =
      expectedFiniteFuelCost P W α lam delta x ξPos ξNeg τ := by
  simp only [expectedFiniteFuelCost_def, expectedFiniteFuelCostENNReal_neg_symm]

/-- Expected cost of immediate stopping at `τ = 0` with zero controls when `W 0 = 0` a.s. -/
theorem expectedFiniteFuelCostENNReal_zero_stop [IsProbabilityMeasure P] (hW0 : W 0 =ᵐ[P] 0) :
    expectedFiniteFuelCostENNReal P W α lam delta x
      (fun _ ↦ zeroStieltjes) (fun _ ↦ zeroStieltjes) (fun _ ↦ 0) =
      ENNReal.ofReal (delta * x ^ 2) := by
  rw [expectedFiniteFuelCostENNReal_def, lintegral_congr_ae (hW0.mono fun ω hω ↦ by
    rw [finiteFuelPathCostENNReal_zero_stop, show W 0 ω = 0 from hω, add_zero])]
  simp

/-- Bridge to Bochner integration for `AEMeasurable`, a.s. finite pathwise costs. -/
theorem expectedFiniteFuelCost_eq_integral
    (hmeas : AEMeasurable (finiteFuelPathCostENNReal α lam delta x W ξPos ξNeg τ) P)
    (hfin : ∀ᵐ ω ∂P, finiteFuelPathCostENNReal α lam delta x W ξPos ξNeg τ ω < ∞) :
    expectedFiniteFuelCost P W α lam delta x ξPos ξNeg τ =
      ∫ ω, (finiteFuelPathCostENNReal α lam delta x W ξPos ξNeg τ ω).toReal ∂P := by
  rw [expectedFiniteFuelCost_def, expectedFiniteFuelCostENNReal_def, integral_toReal hmeas hfin]

/-- Bridge to Bochner integration for an integrable nonnegative real-valued representation `f`. -/
theorem expectedFiniteFuelCost_eq_integral_of_integrable {f : Ω → ℝ}
    (hf_int : Integrable f P) (hf_nn : 0 ≤ᵐ[P] f)
    (hf_eq : ∀ᵐ ω ∂P,
      finiteFuelPathCostENNReal α lam delta x W ξPos ξNeg τ ω = ENNReal.ofReal (f ω)) :
    expectedFiniteFuelCost P W α lam delta x ξPos ξNeg τ = ∫ ω, f ω ∂P := by
  rw [expectedFiniteFuelCost_def, expectedFiniteFuelCostENNReal_def, lintegral_congr_ae hf_eq,
    ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hf_nn)]

/-- Extended-nonnegative value function of the finite-fuel singular control problem. -/
def finiteFuelValueENNReal (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (α lam delta x c : ℝ) : ℝ≥0∞ :=
  ⨅ (ξPos : Ω → StieltjesFunction ℝ≥0) (ξNeg : Ω → StieltjesFunction ℝ≥0)
    (_ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (τ : Ω → WithTop ℝ≥0) (_ : IsStoppingTime ℱ τ),
    expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ

theorem finiteFuelValueENNReal_def : finiteFuelValueENNReal ℱ P W α lam delta x c =
    ⨅ (ξPos : Ω → StieltjesFunction ℝ≥0) (ξNeg : Ω → StieltjesFunction ℝ≥0)
      (_ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (τ : Ω → WithTop ℝ≥0) (_ : IsStoppingTime ℱ τ),
      expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ := rfl

/-- Real-valued value function `(finiteFuelValueENNReal ...).toReal`. -/
def finiteFuelValue (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (α lam delta x c : ℝ) : ℝ :=
  (finiteFuelValueENNReal ℱ P W α lam delta x c).toReal

theorem finiteFuelValue_def : finiteFuelValue ℱ P W α lam delta x c =
    (finiteFuelValueENNReal ℱ P W α lam delta x c).toReal := rfl

theorem finiteFuelValue_nonneg : 0 ≤ finiteFuelValue ℱ P W α lam delta x c := ENNReal.toReal_nonneg

/-- Extended-nonnegative value function restricted to monotone (downward-only) controls. -/
def monotoneFiniteFuelValueENNReal (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (α lam delta x c : ℝ) : ℝ≥0∞ :=
  ⨅ (ξPos : Ω → StieltjesFunction ℝ≥0) (ξNeg : Ω → StieltjesFunction ℝ≥0)
    (_ : IsMonotoneFiniteFuelControl ℱ P c ξPos ξNeg) (τ : Ω → WithTop ℝ≥0)
    (_ : IsStoppingTime ℱ τ), expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ

theorem monotoneFiniteFuelValueENNReal_def : monotoneFiniteFuelValueENNReal ℱ P W α lam delta x c =
    ⨅ (ξPos : Ω → StieltjesFunction ℝ≥0) (ξNeg : Ω → StieltjesFunction ℝ≥0)
      (_ : IsMonotoneFiniteFuelControl ℱ P c ξPos ξNeg) (τ : Ω → WithTop ℝ≥0)
      (_ : IsStoppingTime ℱ τ), expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ := rfl

/-- Real-valued value function restricted to monotone (downward-only) finite-fuel controls. -/
def monotoneFiniteFuelValue (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (α lam delta x c : ℝ) : ℝ :=
  (monotoneFiniteFuelValueENNReal ℱ P W α lam delta x c).toReal

theorem monotoneFiniteFuelValue_def : monotoneFiniteFuelValue ℱ P W α lam delta x c =
    (monotoneFiniteFuelValueENNReal ℱ P W α lam delta x c).toReal := rfl

theorem monotoneFiniteFuelValue_nonneg :
    0 ≤ monotoneFiniteFuelValue ℱ P W α lam delta x c := ENNReal.toReal_nonneg

theorem finiteFuelValueENNReal_le_expectedFiniteFuelCostENNReal
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ) :
    finiteFuelValueENNReal ℱ P W α lam delta x c ≤
      expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ :=
  iInf_le_of_le ξPos <| iInf_le_of_le ξNeg <| iInf_le_of_le hξ <| iInf_le_of_le τ <| iInf_le _ hτ

theorem le_finiteFuelValueENNReal {v : ℝ≥0∞}
    (hv : ∀ ξPos ξNeg, IsFiniteFuelControl ℱ P c ξPos ξNeg → ∀ τ, IsStoppingTime ℱ τ →
        v ≤ expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ) :
    v ≤ finiteFuelValueENNReal ℱ P W α lam delta x c :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hξ ↦ le_iInf fun _ ↦ le_iInf fun hτ ↦ hv _ _ hξ _ hτ

theorem monotoneFiniteFuelValueENNReal_le_expectedFiniteFuelCostENNReal
    (hξ : IsMonotoneFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ) :
    monotoneFiniteFuelValueENNReal ℱ P W α lam delta x c ≤
      expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ :=
  iInf_le_of_le ξPos <| iInf_le_of_le ξNeg <| iInf_le_of_le hξ <| iInf_le_of_le τ <| iInf_le _ hτ

theorem le_monotoneFiniteFuelValueENNReal {v : ℝ≥0∞}
    (hv : ∀ ξPos ξNeg, IsMonotoneFiniteFuelControl ℱ P c ξPos ξNeg → ∀ τ, IsStoppingTime ℱ τ →
        v ≤ expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ) :
    v ≤ monotoneFiniteFuelValueENNReal ℱ P W α lam delta x c :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hξ ↦ le_iInf fun _ ↦ le_iInf fun hτ ↦ hv _ _ hξ _ hτ

theorem finiteFuelValueENNReal_le_monotoneFiniteFuelValueENNReal :
    finiteFuelValueENNReal ℱ P W α lam delta x c ≤
      monotoneFiniteFuelValueENNReal ℱ P W α lam delta x c :=
  le_monotoneFiniteFuelValueENNReal fun _ _ hξ _ hτ ↦
    finiteFuelValueENNReal_le_expectedFiniteFuelCostENNReal hξ.isFiniteFuelControl hτ

/-- Immediate stopping gives the terminal upper bound on `monotoneFiniteFuelValueENNReal`. -/
theorem monotoneFiniteFuelValueENNReal_le_terminal [IsProbabilityMeasure P]
    (hW0 : W 0 =ᵐ[P] 0) (hc : 0 ≤ c) :
    monotoneFiniteFuelValueENNReal ℱ P W α lam delta x c ≤ ENNReal.ofReal (delta * x ^ 2) :=
  (monotoneFiniteFuelValueENNReal_le_expectedFiniteFuelCostENNReal
    (isMonotoneFiniteFuelControl_zero hc) (by
      simpa only [WithTop.coe_zero] using isStoppingTime_const ℱ (0 : ℝ≥0))).trans_eq
    (expectedFiniteFuelCostENNReal_zero_stop hW0)

/-- Immediate stopping gives `finiteFuelValueENNReal ≤ ENNReal.ofReal (delta * x ^ 2)` (`< ∞`). -/
theorem finiteFuelValueENNReal_le_terminal [IsProbabilityMeasure P]
    (hW0 : W 0 =ᵐ[P] 0) (hc : 0 ≤ c) :
    finiteFuelValueENNReal ℱ P W α lam delta x c ≤ ENNReal.ofReal (delta * x ^ 2) :=
  finiteFuelValueENNReal_le_monotoneFiniteFuelValueENNReal.trans
    (monotoneFiniteFuelValueENNReal_le_terminal hW0 hc)

/-- Real-valued terminal upper bound `finiteFuelValue ≤ delta * x ^ 2`. -/
theorem finiteFuelValue_le_terminal [IsProbabilityMeasure P]
    (hW0 : W 0 =ᵐ[P] 0) (hdelta : 0 ≤ delta) (hc : 0 ≤ c) :
    finiteFuelValue ℱ P W α lam delta x c ≤ delta * x ^ 2 := by
  rw [finiteFuelValue_def, ← ENNReal.toReal_ofReal (mul_nonneg hdelta (sq_nonneg x))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (finiteFuelValueENNReal_le_terminal hW0 hc)

theorem finiteFuelValue_le_expectedFiniteFuelCost
    (hξ : IsFiniteFuelControl ℱ P c ξPos ξNeg) (hτ : IsStoppingTime ℱ τ)
    (hfin : expectedFiniteFuelCostENNReal P W α lam delta x ξPos ξNeg τ ≠ ∞) :
    finiteFuelValue ℱ P W α lam delta x c ≤
      expectedFiniteFuelCost P W α lam delta x ξPos ξNeg τ :=
  ENNReal.toReal_mono hfin (finiteFuelValueENNReal_le_expectedFiniteFuelCostENNReal hξ hτ)

/-- Real-valued comparison `finiteFuelValue ≤ monotoneFiniteFuelValue` under `0 ≤ c` and
`W 0 = 0` a.s. on a probability space. -/
theorem finiteFuelValue_le_monotoneFiniteFuelValue [IsProbabilityMeasure P]
    (hW0 : W 0 =ᵐ[P] 0) (hc : 0 ≤ c) :
    finiteFuelValue ℱ P W α lam delta x c ≤ monotoneFiniteFuelValue ℱ P W α lam delta x c :=
  ENNReal.toReal_mono
    ((monotoneFiniteFuelValueENNReal_le_terminal hW0 hc).trans_lt ENNReal.ofReal_lt_top).ne
    finiteFuelValueENNReal_le_monotoneFiniteFuelValueENNReal

/-- Reflection symmetry of the extended value function under `(x, W) ↦ (-x, -W)`. -/
theorem finiteFuelValueENNReal_neg_symm :
    finiteFuelValueENNReal ℱ P (fun t ω ↦ -W t ω) α lam delta (-x) c =
      finiteFuelValueENNReal ℱ P W α lam delta x c :=
  le_antisymm
    (le_finiteFuelValueENNReal fun _ _ hξ _ hτ ↦
      (finiteFuelValueENNReal_le_expectedFiniteFuelCostENNReal hξ.swap hτ).trans_eq
        expectedFiniteFuelCostENNReal_neg_symm)
    (le_finiteFuelValueENNReal fun _ _ hξ _ hτ ↦
      (finiteFuelValueENNReal_le_expectedFiniteFuelCostENNReal hξ.swap hτ).trans_eq
        expectedFiniteFuelCostENNReal_neg_symm.symm)

/-- Reflection symmetry of the real-valued value function under `(x, W) ↦ (-x, -W)`. -/
theorem finiteFuelValue_neg_symm :
    finiteFuelValue ℱ P (fun t ω ↦ -W t ω) α lam delta (-x) c =
      finiteFuelValue ℱ P W α lam delta x c := by
  simp only [finiteFuelValue_def, finiteFuelValueENNReal_neg_symm]

end ExpectedAndValue
end CostAndValue

/-! ### Running-maximum $L^2$ domination for continuous Brownian motion -/

section BrownianDomination

open TauCeti.Probability

private lemma sq_le_four_mul_exp_add_exp_neg (w : ℝ) :
    w ^ 2 ≤ 4 * (Real.exp w + Real.exp (-w)) := by
  have hnn : ∀ u : ℝ, 0 ≤ u → u ^ 2 ≤ 4 * Real.exp u := fun u hu ↦ by
    have hsq := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (u / 2)) 2
    rw [show Real.exp (u / 2) ^ 2 = Real.exp u by rw [sq, ← Real.exp_add, add_halves]] at hsq
    nlinarith
  rcases le_total 0 w with hw | hw
  · linarith [hnn w hw, Real.exp_pos (-w)]
  · have := hnn (-w) (neg_nonneg.mpr hw); rw [neg_sq] at this; linarith [Real.exp_pos w]

/-- Running-maximum $L^2$ domination for a right-continuous filtered pre-Brownian motion `W`:
for every finite horizon `T : ℝ≥0`, `∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (W t ω ^ 2) ∂P < ∞`. -/
theorem lintegral_iSup_sq_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {T : ℝ≥0}
    (hcont : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ W u ω) (Set.Ioi t) t) :
    ∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (W t ω ^ 2) ∂P < ∞ := by
  have hbound : ∀ ω, ∀ t ≤ T, W t ω ^ 2 ≤ 4 * Real.exp ((T : ℝ) / 2) *
      (exponentialMartingale 1 W t ω + exponentialMartingale (-1) W t ω) := fun ω t ht ↦ by
    have hexp : ∀ r : ℝ, r ^ 2 = 1 →
        Real.exp (r * W t ω) ≤ Real.exp ((T : ℝ) / 2) * exponentialMartingale r W t ω :=
      fun r hr ↦ by
        rw [exponentialMartingale_def, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by rw [hr]; linarith [NNReal.coe_le_coe.mpr ht])
    have h1 := hexp 1 (by norm_num); have h2 := hexp (-1) (by norm_num)
    simp only [one_mul, neg_mul] at h1 h2
    linarith [sq_le_four_mul_exp_add_exp_neg (W t ω)]
  have hmeas_sup : AEMeasurable
      (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale 1 W t ω)) P :=
    aemeasurable_iSup_le_ofReal
      (fun t ↦ ((hW.martingale_exponentialMartingale 1).stronglyAdapted t).mono
        (ℱ.le t) |>.aemeasurable)
      (hcont.mono fun ω hω t ht ↦ by
        simp_rw [exponentialMartingale_def]
        exact (((hω t ht).const_mul _).sub
          (((NNReal.continuous_coe.const_mul _).div_const _).continuousWithinAt)).rexp)
  calc ∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (W t ω ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (4 * Real.exp ((T : ℝ) / 2)) *
          ((⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale 1 W t ω)) +
            (⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale (-1) W t ω))) ∂P := by
        refine lintegral_mono fun ω ↦ iSup₂_le fun t ht ↦ ?_
        refine (ENNReal.ofReal_le_ofReal (hbound ω t ht)).trans ?_
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (exponentialMartingale_pos 1 W t ω).le
            (exponentialMartingale_pos (-1) W t ω).le]
        exact mul_le_mul_right (add_le_add
          (le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ≤ T) ↦
            ENNReal.ofReal (exponentialMartingale 1 W t ω)) t ht)
          (le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ≤ T) ↦
            ENNReal.ofReal (exponentialMartingale (-1) W t ω)) t ht)) _
    _ = ENNReal.ofReal (4 * Real.exp ((T : ℝ) / 2)) *
          ((∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale 1 W t ω) ∂P) +
            (∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale (-1) W t ω) ∂P)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmeas_sup]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨hW.lintegral_iSup_exponentialMartingale_lt_top hcont 1,
          hW.lintegral_iSup_exponentialMartingale_lt_top hcont (-1)⟩)

end BrownianDomination

/-! ### Positive and negative `[Nontrivial]` non-vacuity witnesses -/

section Witnesses

private def boolTopFiltration : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) :=
  ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

private def boolStepTime (b : Bool) : WithTop ℝ≥0 :=
  if b then ((1 : ℝ≥0) : WithTop ℝ≥0) else ((2 : ℝ≥0) : WithTop ℝ≥0)

private def boolStepNeg (b : Bool) : StieltjesFunction ℝ≥0 :=
  stepStieltjes 1 zero_le_one (boolStepTime b)

private lemma isMonotone_boolStep : IsMonotoneFiniteFuelControl boolTopFiltration
    (Measure.dirac true) 1 (fun _ ↦ zeroStieltjes) boolStepNeg :=
  isMonotoneFiniteFuelControl_stepStieltjes 1 zero_le_one le_rfl fun _ ↦ trivial

/-- Positive non-vacuity witness for `ProbabilityTheory.IsFiniteFuelControl` on `Bool`. -/
theorem exists_nontrivial_isFiniteFuelControl :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (c : ℝ)
      (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0),
      IsFiniteFuelControl ℱ P c ξPos ξNeg ∧ ∃ ω t, ξNeg ω t ≠ 0 :=
  ⟨Bool, inferInstance, ⊤, boolTopFiltration, Measure.dirac true, inferInstance, 1,
    fun _ ↦ zeroStieltjes, boolStepNeg, isMonotone_boolStep.isFiniteFuelControl,
    ⟨true, 1, by simp [boolStepNeg, boolStepTime]⟩⟩

/-- Negative witness showing `ProbabilityTheory.IsFiniteFuelControl` fails on `Bool` when the fuel
budget is exceeded on a positive-mass atom. -/
theorem exists_not_isFiniteFuelControl :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (c : ℝ)
      (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0), ¬ IsFiniteFuelControl ℱ P c ξPos ξNeg := by
  refine ⟨Bool, inferInstance, ⊤, boolTopFiltration, Measure.dirac true, inferInstance, 1,
    fun _ ↦ zeroStieltjes, fun _ ↦ stepStieltjes 2 (by norm_num) (0 : WithTop ℝ≥0), fun h ↦ ?_⟩
  have hm : MeasurableSet[⊤] {ω : Bool |
      ∀ t : ℝ≥0, zeroStieltjes t + stepStieltjes 2 (by norm_num) (0 : WithTop ℝ≥0) t ≤ 1} := trivial
  have h0 := (ae_dirac_iff hm).mp h.fuel_bound 0
  rw [zeroStieltjes_apply, zero_add, ← WithTop.coe_zero, stepStieltjes_apply_of_le _ _ le_rfl] at h0
  norm_num at h0

/-- Positive non-vacuity witness for `ProbabilityTheory.IsMonotoneFiniteFuelControl` on `Bool`. -/
theorem exists_nontrivial_isMonotoneFiniteFuelControl :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (c : ℝ)
      (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0),
      IsMonotoneFiniteFuelControl ℱ P c ξPos ξNeg ∧ ∃ ω₁ ω₂ t, ξNeg ω₁ t ≠ ξNeg ω₂ t :=
  ⟨Bool, inferInstance, ⊤, boolTopFiltration, Measure.dirac true, inferInstance, 1,
    fun _ ↦ zeroStieltjes, boolStepNeg, isMonotone_boolStep,
    ⟨true, false, 1, by simp [boolStepNeg, boolStepTime]⟩⟩

/-- Negative witness on `Bool` showing `ProbabilityTheory.IsMonotoneFiniteFuelControl` is strictly
stronger than `ProbabilityTheory.IsFiniteFuelControl`. -/
theorem exists_not_isMonotoneFiniteFuelControl :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (c : ℝ)
      (ξPos ξNeg : Ω → StieltjesFunction ℝ≥0),
      IsFiniteFuelControl ℱ P c ξPos ξNeg ∧ ¬ IsMonotoneFiniteFuelControl ℱ P c ξPos ξNeg :=
  ⟨Bool, inferInstance, ⊤, boolTopFiltration, Measure.dirac true, inferInstance, 1,
    boolStepNeg, fun _ ↦ zeroStieltjes, isMonotone_boolStep.isFiniteFuelControl.swap,
    fun hm ↦ by have h1 := hm.pos_eq_zero true 1; simp [boolStepNeg, boolStepTime] at h1⟩

end Witnesses

end ProbabilityTheory
