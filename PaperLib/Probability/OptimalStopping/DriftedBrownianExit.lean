module

public import PaperLib.Probability.OptimalStopping.BrownianExitTimes

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Probability.Process.StoppedValue

/-!
# Drifted Brownian Exit Times, Exponential Integrability, and Laplace Transforms

One-sided and two-sided hitting stopping times for `driftedProcess W μ t ω = W t ω + μ * t`,
pathwise specifications, raw-filtration stopping-time and measurability theorems, almost-sure
finiteness, critical exponential integrability on `(a, b)`, and exact two-sided, one-sided, and
critical-parameter Laplace transforms for `IsFilteredPreBrownianReal ℱ W P`.

## Main declarations (`ProbabilityTheory`)

* `driftedProcess`, `driftedLowerHitTime`, `driftedUpperHitTime`, `driftedExitIntervalTime`,
  `_def`/`@[simp] _apply`/`_of_le`/`_eq_upperHitTime_neg` API, stopping-time, measurability, and
  pathwise specification theorems.
* `ae_driftedExitIntervalTime_lt_top`, `integrable_exp_half_sq_driftedExitIntervalTime`,
  `integral_indicator_exp_neg_mul_driftedLowerHitTime`,
  `ae_driftedLowerHitTime_lt_top_of_nonpos`, `ae_driftedLowerHitTime_lt_top`,
  `ae_driftedUpperHitTime_lt_top_of_nonneg`, `ae_driftedUpperHitTime_lt_top`.
* `integral_exp_mul_driftedUpperHitTime_lt_lower`,
  `integral_exp_mul_driftedLowerHitTime_lt_upper`, `integrable_exp_mul_driftedLowerHitTime`,
  `integral_exp_mul_driftedLowerHitTime`, `integral_exp_half_sq_driftedUpperHitTime_lt_lower`.
* `driftedHitTime_linear_witness`.

## References

* Shuqing Jiang, Zongxia Liang, Weiming Wu, *Stock loan with Automatic termination clause, cap
  and margin*, arXiv:1005.1357 (2010) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Drifted Process and Exit Stopping Times -/

section ProcessAndStopping

variable {Ω : Type*}

/-- Drifted process `t ↦ W t ω + μ * (t : ℝ)`. -/
def driftedProcess (W : ℝ≥0 → Ω → ℝ) (μ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := W t ω + μ * (t : ℝ)

lemma driftedProcess_def (W : ℝ≥0 → Ω → ℝ) (μ : ℝ) :
    driftedProcess W μ = fun t ω ↦ W t ω + μ * (t : ℝ) := by rfl

@[simp] theorem driftedProcess_apply (W : ℝ≥0 → Ω → ℝ) (μ : ℝ) (t : ℝ≥0) (ω : Ω) :
    driftedProcess W μ t ω = W t ω + μ * (t : ℝ) := by rfl

/-- Initial value of `driftedProcess` at `t = 0`. -/
theorem driftedProcess_zero (W : ℝ≥0 → Ω → ℝ) (μ : ℝ) (ω : Ω) :
    driftedProcess W μ 0 ω = W 0 ω := by simp

/-- Sample-path continuity of `driftedProcess` from path continuity of `W`. -/
theorem continuous_driftedProcess {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (μ : ℝ) : Continuous (driftedProcess W μ · ω) := by
  simp_rw [driftedProcess_def]; exact hcont.add (continuous_const.mul NNReal.continuous_coe)

/-- Adaptedness of `driftedProcess` on any filtration `ℱ` when `W` is adapted. -/
theorem adapted_driftedProcess {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) (μ : ℝ) : Adapted ℱ (driftedProcess W μ) := fun t ↦ by
  simp_rw [driftedProcess_def]; exact (hW t).add measurable_const

/-- Strong adaptedness of `driftedProcess` on any filtration `ℱ` when `W` is adapted. -/
theorem stronglyAdapted_driftedProcess {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) (μ : ℝ) : StronglyAdapted ℱ (driftedProcess W μ) :=
  (adapted_driftedProcess hW μ).stronglyAdapted

/-- Lower hitting time `inf {t ≥ 0 : x + W_t + μ t ≤ a}` for `a ≤ x`. -/
def driftedLowerHitTime (W : ℝ≥0 → Ω → ℝ) (μ x a : ℝ) : Ω → WithTop ℝ≥0 :=
  lowerHitTime (driftedProcess W μ) x a

lemma driftedLowerHitTime_def (W : ℝ≥0 → Ω → ℝ) (μ x a : ℝ) :
    driftedLowerHitTime W μ x a = lowerHitTime (driftedProcess W μ) x a := by rfl

@[simp] theorem driftedLowerHitTime_apply (W : ℝ≥0 → Ω → ℝ) (μ x a : ℝ) (ω : Ω) :
    driftedLowerHitTime W μ x a ω = lowerHitTime (driftedProcess W μ) x a ω := by rfl

/-- Upper hitting time `inf {t ≥ 0 : x + W_t + μ t ≥ b}` for `x ≤ b`. -/
def driftedUpperHitTime (W : ℝ≥0 → Ω → ℝ) (μ x b : ℝ) : Ω → WithTop ℝ≥0 :=
  upperHitTime (driftedProcess W μ) x b

lemma driftedUpperHitTime_def (W : ℝ≥0 → Ω → ℝ) (μ x b : ℝ) :
    driftedUpperHitTime W μ x b = upperHitTime (driftedProcess W μ) x b := by rfl

@[simp] theorem driftedUpperHitTime_apply (W : ℝ≥0 → Ω → ℝ) (μ x b : ℝ) (ω : Ω) :
    driftedUpperHitTime W μ x b ω = upperHitTime (driftedProcess W μ) x b ω := by rfl

/-- Two-sided interval exit time for `x + W_t + μ t` from `(a, b)`. -/
def driftedExitIntervalTime (W : ℝ≥0 → Ω → ℝ) (μ x a b : ℝ) : Ω → WithTop ℝ≥0 :=
  exitIntervalTime (driftedProcess W μ) x a b

lemma driftedExitIntervalTime_def (W : ℝ≥0 → Ω → ℝ) (μ x a b : ℝ) :
    driftedExitIntervalTime W μ x a b = exitIntervalTime (driftedProcess W μ) x a b := by rfl

@[simp] theorem driftedExitIntervalTime_apply (W : ℝ≥0 → Ω → ℝ) (μ x a b : ℝ) (ω : Ω) :
    driftedExitIntervalTime W μ x a b ω = exitIntervalTime (driftedProcess W μ) x a b ω := by
  rfl

/-- Negation symmetry relating `driftedLowerHitTime` and `driftedUpperHitTime`. -/
theorem driftedLowerHitTime_eq_upperHitTime_neg (W : ℝ≥0 → Ω → ℝ) (μ x a : ℝ) :
    driftedLowerHitTime W μ x a = driftedUpperHitTime (fun t ω ↦ -W t ω) (-μ) (-x) (-a) := by
  have h : (fun t ω ↦ -driftedProcess W μ t ω) = driftedProcess (fun t ω ↦ -W t ω) (-μ) := by
    ext t ω; simp; ring
  ext ω; simp only [driftedLowerHitTime_apply, driftedUpperHitTime_apply,
    lowerHitTime_eq_upperHitTime_neg, h]

/-- Immediate lower hitting when `x ≤ a` and `W 0 ω = 0`. -/
theorem driftedLowerHitTime_of_le {W : ℝ≥0 → Ω → ℝ} {μ x a : ℝ} {ω : Ω}
    (h0 : W 0 ω = 0) (hxa : x ≤ a) : driftedLowerHitTime W μ x a ω = 0 := by
  rw [driftedLowerHitTime_apply]; exact lowerHitTime_of_le (by simp [h0]) hxa

/-- Immediate upper hitting when `b ≤ x` and `W 0 ω = 0`. -/
theorem driftedUpperHitTime_of_le {W : ℝ≥0 → Ω → ℝ} {μ x b : ℝ} {ω : Ω}
    (h0 : W 0 ω = 0) (hbx : b ≤ x) : driftedUpperHitTime W μ x b ω = 0 := by
  rw [driftedUpperHitTime_apply]; exact upperHitTime_of_le (by simp [h0]) hbx

/-- `driftedLowerHitTime` is an `ℱ`-stopping time for any continuous adapted `W`. -/
theorem isStoppingTime_driftedLowerHitTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω)) (μ x a : ℝ) :
    IsStoppingTime ℱ (driftedLowerHitTime W μ x a) :=
  isStoppingTime_lowerHitTime (adapted_driftedProcess hW μ)
    (fun ω ↦ continuous_driftedProcess (hcont ω) μ) x a

/-- `driftedUpperHitTime` is an `ℱ`-stopping time for any continuous adapted `W`. -/
theorem isStoppingTime_driftedUpperHitTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω)) (μ x b : ℝ) :
    IsStoppingTime ℱ (driftedUpperHitTime W μ x b) :=
  isStoppingTime_upperHitTime (adapted_driftedProcess hW μ)
    (fun ω ↦ continuous_driftedProcess (hcont ω) μ) x b

/-- `driftedExitIntervalTime` is an `ℱ`-stopping time for any continuous adapted `W`. -/
theorem isStoppingTime_driftedExitIntervalTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω)) (μ x a b : ℝ) :
    IsStoppingTime ℱ (driftedExitIntervalTime W μ x a b) :=
  isStoppingTime_exitIntervalTime (adapted_driftedProcess hW μ)
    (fun ω ↦ continuous_driftedProcess (hcont ω) μ) x a b

/-- Ambient measurability of `driftedLowerHitTime`. -/
theorem measurable_driftedLowerHitTime [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) (μ x a : ℝ) :
    Measurable (driftedLowerHitTime W μ x a) :=
  measurable_lowerHitTime (fun t ↦ (hW t).add measurable_const)
    (fun ω ↦ continuous_driftedProcess (hcont ω) μ) x a

/-- Ambient measurability of `driftedUpperHitTime`. -/
theorem measurable_driftedUpperHitTime [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) (μ x b : ℝ) :
    Measurable (driftedUpperHitTime W μ x b) :=
  measurable_upperHitTime (fun t ↦ (hW t).add measurable_const)
    (fun ω ↦ continuous_driftedProcess (hcont ω) μ) x b

/-- Ambient measurability of `driftedExitIntervalTime`. -/
theorem measurable_driftedExitIntervalTime [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) (μ x a b : ℝ) :
    Measurable (driftedExitIntervalTime W μ x a b) :=
  measurable_exitIntervalTime (fun t ↦ (hW t).add measurable_const)
    (fun ω ↦ continuous_driftedProcess (hcont ω) μ) x a b

/-- Pathwise specification of `driftedLowerHitTime` when finite. -/
theorem driftedLowerHitTime_spec_of_lt_top {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {μ x a : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hax : a ≤ x)
    (hfin : driftedLowerHitTime W μ x a ω < ⊤) :
    x + driftedProcess W μ ((driftedLowerHitTime W μ x a ω).untopD 0) ω = a ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ driftedLowerHitTime W μ x a ω →
        a ≤ x + driftedProcess W μ t ω := by
  rw [driftedLowerHitTime_apply] at hfin ⊢
  exact lowerHitTime_spec_of_lt_top (continuous_driftedProcess hcont μ) (by simp [h0]) hax hfin

/-- Pathwise specification of `driftedUpperHitTime` when finite. -/
theorem driftedUpperHitTime_spec_of_lt_top {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {μ x b : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hxb : x ≤ b)
    (hfin : driftedUpperHitTime W μ x b ω < ⊤) :
    x + driftedProcess W μ ((driftedUpperHitTime W μ x b ω).untopD 0) ω = b ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ driftedUpperHitTime W μ x b ω →
        x + driftedProcess W μ t ω ≤ b := by
  rw [driftedUpperHitTime_apply] at hfin ⊢
  exact upperHitTime_spec_of_lt_top (continuous_driftedProcess hcont μ) (by simp [h0]) hxb hfin

/-- Before `driftedExitIntervalTime`, `x + driftedProcess W μ t ω` remains inside `[a, b]`. -/
theorem driftedExitIntervalTime_bounds_of_le {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {μ x a b : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hax : a ≤ x) (hxb : x ≤ b)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ driftedExitIntervalTime W μ x a b ω) :
    a ≤ x + driftedProcess W μ t ω ∧ x + driftedProcess W μ t ω ≤ b := by
  rw [driftedExitIntervalTime_apply] at ht
  exact exitIntervalTime_bounds_of_le (continuous_driftedProcess hcont μ) (by simp [h0]) hax hxb ht

/-- When `a < b` and `driftedExitIntervalTime < ⊤`, the two hitting times are distinct. -/
theorem driftedLowerHitTime_ne_driftedUpperHitTime_of_lt {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {μ a x b : ℝ} (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hax : a ≤ x) (hxb : x ≤ b)
    (hab : a < b) (hfin : driftedExitIntervalTime W μ x a b ω < ⊤) :
    driftedLowerHitTime W μ x a ω ≠ driftedUpperHitTime W μ x b ω := by
  intro heq
  have hlo_lt : driftedLowerHitTime W μ x a ω < ⊤ := by
    rw [driftedExitIntervalTime_apply, exitIntervalTime_def] at hfin
    simpa [← driftedLowerHitTime_apply, ← driftedUpperHitTime_apply, heq] using hfin
  have h1 := (driftedLowerHitTime_spec_of_lt_top hcont h0 hax hlo_lt).1
  have h2 := (driftedUpperHitTime_spec_of_lt_top hcont h0 hxb (heq ▸ hlo_lt)).1
  rw [heq] at h1; linarith

end ProcessAndStopping

/-! ### 2. Exponential Martingale Bridge, Integrability, and A.S. Finiteness -/

section IntegrabilityAndFiniteness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma continuous_exponentialMartingale {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (θ : ℝ) : Continuous (exponentialMartingale θ W · ω) := by
  simp_rw [exponentialMartingale_def]
  exact Real.continuous_exp.comp
    ((continuous_const.mul hcont).sub ((continuous_const.mul NNReal.continuous_coe).div_const 2))

private lemma exponentialMartingale_eq_drifted (W : ℝ≥0 → Ω → ℝ) {μ lam θ : ℝ}
    (hquad : θ ^ 2 + 2 * μ * θ + 2 * lam = 0) (t : ℝ≥0) (ω : Ω) :
    exponentialMartingale θ W t ω = Real.exp (θ * driftedProcess W μ t ω + lam * (t : ℝ)) := by
  rw [exponentialMartingale_def, driftedProcess_apply,
    show θ ^ 2 = -2 * μ * θ - 2 * lam by linarith]
  congr 1; ring

private lemma untopA_min_eq_untopD (τ : Ω → WithTop ℝ≥0) (N : ℕ) (ω : Ω) :
    (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA =
      (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 := by
  cases h : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) with
  | top => exact False.elim (WithTop.not_top_le_coe (N : ℝ≥0) (h ▸ min_le_right _ _))
  | coe _ => rfl

private lemma untopA_min_le (τ : Ω → WithTop ℝ≥0) (N : ℕ) (ω : Ω) :
    ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA : WithTop ℝ≥0) ≤ τ ω := by
  cases h : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) with
  | top => exact False.elim (WithTop.not_top_le_coe (N : ℝ≥0) (h ▸ min_le_right _ _))
  | coe _ => exact h ▸ min_le_left _ _

private lemma aesm_exp_mul_untopD (μ : Measure Ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : Measurable τ) (c : ℝ) :
    AEStronglyMeasurable (fun ω ↦ Real.exp (c * (((τ ω).untopD 0 : ℝ≥0) : ℝ))) μ :=
  (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
    (hτ.untopD 0)).stronglyMeasurable).aestronglyMeasurable

private lemma integral_stoppedValue_min_expMartingale (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (θ : ℝ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (N : ℕ) :
    Integrable (stoppedValue (exponentialMartingale θ W)
        (fun ω ↦ min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0))) P ∧
      ∫ ω, stoppedValue (exponentialMartingale θ W)
        (fun ω ↦ min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)) ω ∂P = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Z, hZ_int, hZ_bd⟩ := exists_integrable_bound_exponentialMartingale hW hcont θ (N : ℝ≥0)
  have hs := integral_stoppedValue_min_eq_of_dominated (hW.martingale_exponentialMartingale θ)
    (fun ω ↦ continuous_exponentialMartingale (hcont ω) θ) hτ (N : ℝ≥0) hZ_int hZ_bd
  exact ⟨hs.1, hs.2.trans (hW.integral_exponentialMartingale θ 0)⟩

private lemma integrable_and_ae_lt_top_driftedExit_of_ne_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ : ℝ} (hμ : μ ≠ 0) {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    (∀ᵐ ω ∂P, driftedExitIntervalTime W μ x a b ω < ⊤) ∧
      Integrable (fun ω ↦ Real.exp ((μ ^ 2 / 2) *
        (((driftedExitIntervalTime W μ x a b ω).untopD 0 : ℝ≥0) : ℝ))) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := driftedExitIntervalTime W μ x a b
  have hτ_st := isStoppingTime_driftedExitIntervalTime hW.adapted hcont μ x a b
  have hτ_meas : Measurable τ := hτ_st.measurable'
  have hM_eq : ∀ (t : ℝ≥0) (ω : Ω), exponentialMartingale (-μ) W t ω =
      Real.exp (-μ * driftedProcess W μ t ω + (μ ^ 2 / 2) * (t : ℝ)) :=
    fun t ω ↦ exponentialMartingale_eq_drifted W (by ring) t ω
  let c : ℝ := min (-μ * (a - x)) (-μ * (b - x))
  let cap : ℕ → Ω → ℝ≥0 := fun N ω ↦ (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA
  let f : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ENNReal.ofReal (Real.exp ((μ ^ 2 / 2) * (cap N ω : ℝ)))
  let F : Ω → ℝ≥0∞ := fun ω ↦ match τ ω with
    | (u : ℝ≥0) => ENNReal.ofReal (Real.exp ((μ ^ 2 / 2) * (u : ℝ))) | ⊤ => ⊤
  have hf_meas : ∀ N : ℕ, AEMeasurable (f N) P := fun N ↦ by
    have hcap_m : Measurable (cap N) := by
      simp_rw [cap, untopA_min_eq_untopD]; exact (hτ_meas.min measurable_const).untopD 0
    exact (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
      hcap_m).ennreal_ofReal).aemeasurable
  have hf_mono : ∀ ω, Monotone (fun N ↦ f N ω) := fun ω j k hjk ↦ ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (WithTop.untopA_mono
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
      (min_le_min_left (τ ω) (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hjk))))) (by positivity)))
  have hf_lim : ∀ ω, Tendsto (fun N ↦ f N ω) atTop (𝓝 (F ω)) := fun ω ↦ by
    cases hval : τ ω with
    | coe u =>
      simp only [F, hval]
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
      have huN : u ≤ (N : ℝ≥0) := NNReal.coe_le_coe.mp
        (show (u : ℝ) ≤ (N : ℝ) from (Nat.le_ceil (u : ℝ)).trans (Nat.cast_le.mpr hN))
      have hmin : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = (u : WithTop ℝ≥0) := by
        rw [hval, min_eq_left (WithTop.coe_le_coe.mpr huN)]
      have hcap : cap N ω = u := by
        change (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA = u; rw [hmin]; rfl
      simp only [f, hcap]
    | top =>
      simp only [F, hval]; simp_rw [f, show ∀ N : ℕ, cap N ω = (N : ℝ≥0) by
        intro N; dsimp [cap]; rw [hval, min_eq_right le_top]; rfl, NNReal.coe_natCast]
      exact ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos (sq_pos_of_ne_zero hμ) two_pos)))
  have hf_bdd : ∀ N : ℕ, ∫⁻ ω, f N ω ∂P ≤ ENNReal.ofReal (Real.exp (-c)) := fun N ↦ by
    obtain ⟨hopt1, hopt2⟩ := integral_stoppedValue_min_expMartingale hW hcont (-μ) hτ_st N
    have hpt : ∀ ω, f N ω ≤ ENNReal.ofReal (Real.exp (-c) * stoppedValue (exponentialMartingale
        (-μ) W) (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω) := fun ω ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      change Real.exp ((μ ^ 2 / 2) * (cap N ω : ℝ)) ≤
        Real.exp (-c) * exponentialMartingale (-μ) W (cap N ω) ω
      rw [hM_eq, ← Real.exp_add, Real.exp_le_exp]
      have hbds := driftedExitIntervalTime_bounds_of_le (hcont ω) (h0 ω) hax hxb
        (untopA_min_le τ N ω)
      cases le_total 0 (-μ) <;> nlinarith [min_le_left (-μ * (a - x)) (-μ * (b - x)),
        min_le_right (-μ * (a - x)) (-μ * (b - x)), hbds.1, hbds.2]
    refine (lintegral_mono hpt).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hopt1.const_mul _) (Eventually.of_forall fun ω ↦
      mul_nonneg (Real.exp_pos _).le (exponentialMartingale_pos _ _ _ _).le),
      integral_const_mul, hopt2, mul_one]
  have hF_meas := aemeasurable_of_tendsto_metrizable_ae atTop hf_meas (Eventually.of_forall hf_lim)
  have hF_lt : ∫⁻ ω, F ω ∂P < ⊤ := (le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone hf_meas
    (Eventually.of_forall hf_mono) (Eventually.of_forall hf_lim))
    (Eventually.of_forall hf_bdd)).trans_lt ENNReal.ofReal_lt_top
  have hF_le : ∀ ω, ‖Real.exp ((μ ^ 2 / 2) * (((τ ω).untopD 0 : ℝ≥0) : ℝ))‖ₑ ≤ F ω := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]; dsimp only [F]
    cases hval : τ ω with | top => exact le_top | coe u => rw [WithTop.untopD_coe]
  refine ⟨(ae_lt_top' hF_meas hF_lt.ne).mono fun ω hω ↦ ?_,
    aesm_exp_mul_untopD P hτ_meas (μ ^ 2 / 2),
    by rw [hasFiniteIntegral_iff_eNorm]; exact (lintegral_mono hF_le).trans_lt hF_lt⟩
  by_contra htop; have htop' : τ ω = ⊤ := top_le_iff.mp (not_lt.mp htop)
  simp only [F, htop'] at hω; exact hω.false

/-- Almost-sure finiteness of `driftedExitIntervalTime` for any `μ : ℝ` when `a ≤ x ≤ b`. -/
theorem ae_driftedExitIntervalTime_lt_top
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (μ : ℝ) {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    ∀ᵐ ω ∂P, driftedExitIntervalTime W μ x a b ω < ⊤ := by
  by_cases hμ : μ = 0
  · subst hμ; have heq : driftedExitIntervalTime W 0 x a b = exitIntervalTime W x a b := by
      ext ω; simp only [driftedExitIntervalTime_apply, exitIntervalTime_def, lowerHitTime_def,
        upperHitTime_def]; congr 2 <;> ext t <;> simp
    rw [heq]; exact ae_exitIntervalTime_lt_top hW hcont h0 hax
  · exact (integrable_and_ae_lt_top_driftedExit_of_ne_zero hW hcont h0 hμ hax hxb).1

/-- Critical exponential integrability of `driftedExitIntervalTime` for any `μ : ℝ` and
`a ≤ x ≤ b`: `exp ((μ^2 / 2) * τ)` is integrable. -/
theorem integrable_exp_half_sq_driftedExitIntervalTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (μ : ℝ) {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    Integrable (fun ω ↦ Real.exp ((μ ^ 2 / 2) *
      (((driftedExitIntervalTime W μ x a b ω).untopD 0 : ℝ≥0) : ℝ))) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  by_cases hμ : μ = 0
  · subst hμ; simp only [zero_pow two_ne_zero, zero_div, zero_mul, Real.exp_zero]
    exact integrable_const 1
  · exact (integrable_and_ae_lt_top_driftedExit_of_ne_zero hW hcont h0 hμ hax hxb).2

/-- All-drift one-sided downward Laplace transform for drifted Brownian motion: for any `μ : ℝ`,
`0 < α`, and `a ≤ x`,
`∫ 1_{τ_a < ∞} exp (-α * τ_a) dP = exp ((μ + √(μ^2 + 2 * α)) * (a - x))`. -/
theorem integral_indicator_exp_neg_mul_driftedLowerHitTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (μ : ℝ) {α : ℝ} (hα : 0 < α) {a x : ℝ} (hax : a ≤ x) :
    ∫ ω, {ω' | driftedLowerHitTime W μ x a ω' < ⊤}.indicator
        (fun ω' ↦ Real.exp (-α * (((driftedLowerHitTime W μ x a ω').untopD 0 : ℝ≥0) : ℝ)))
        ω ∂P = Real.exp ((μ + Real.sqrt (μ ^ 2 + 2 * α)) * (a - x)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := driftedLowerHitTime W μ x a
  have hτ_st := isStoppingTime_driftedLowerHitTime hW.adapted hcont μ x a
  let θ : ℝ := -μ - Real.sqrt (μ ^ 2 + 2 * α)
  have hθ_neg : θ < 0 := by
    have := Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg μ] : (-μ) ^ 2 < μ ^ 2 + 2 * α)
    dsimp [θ]; linarith
  have hquad : θ ^ 2 + 2 * μ * θ + 2 * (-α) = 0 := by
    have := Real.sq_sqrt (by nlinarith [sq_nonneg μ] : 0 ≤ μ ^ 2 + 2 * α)
    dsimp [θ]; linarith [show (-μ - Real.sqrt (μ ^ 2 + 2 * α)) ^ 2 +
      2 * μ * (-μ - Real.sqrt (μ ^ 2 + 2 * α)) + 2 * (-α) =
      Real.sqrt (μ ^ 2 + 2 * α) ^ 2 - (μ ^ 2 + 2 * α) by ring]
  have hZ_eq : ∀ (t : ℝ≥0) (ω : Ω),
      exponentialMartingale θ W t ω = Real.exp (θ * driftedProcess W μ t ω - α * (t : ℝ)) :=
    fun t ω ↦ by simpa [sub_eq_add_neg, neg_mul] using exponentialMartingale_eq_drifted W hquad t ω
  let fn : ℕ → Ω → ℝ := fun N ω ↦
    stoppedValue (exponentialMartingale θ W) (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω
  have hstep := fun N ↦ integral_stoppedValue_min_expMartingale hW hcont θ hτ_st N
  have hdom : ∀ N : ℕ, ∀ᵐ ω ∂P, ‖fn N ω‖ ≤ Real.exp (θ * (a - x)) := fun N ↦
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [fn, stoppedValue]
      rw [hZ_eq, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hlo := le_add_of_le_lowerHitTime (continuous_driftedProcess (hcont ω) μ)
        (by simp [h0 ω]) hax (untopA_min_le τ N ω)
      nlinarith [((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA).coe_nonneg]
  let g : Ω → ℝ := fun ω ↦ {ω' | τ ω' < ⊤}.indicator
    (fun ω' ↦ Real.exp (θ * (a - x) - α * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) ω
  have hlim : ∀ ω, Tendsto (fun N ↦ fn N ω) atTop (𝓝 (g ω)) := fun ω ↦ by
    cases hval : τ ω with
    | coe u =>
      have hfin : τ ω < ⊤ := hval ▸ WithTop.coe_lt_top u
      have hspec := (driftedLowerHitTime_spec_of_lt_top (hcont ω) (h0 ω) hax hfin).1
      change x + driftedProcess W μ ((τ ω).untopD 0) ω = a at hspec
      rw [hval, WithTop.untopD_coe] at hspec
      simp only [g, indicator_of_mem (show ω ∈ {ω' | τ ω' < ⊤} from hfin), hval, WithTop.untopD_coe]
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
      have hmin : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = (u : WithTop ℝ≥0) := by
        have huN : u ≤ (N : ℝ≥0) := NNReal.coe_le_coe.mp
          (show (u : ℝ) ≤ (N : ℝ) from (Nat.le_ceil (u : ℝ)).trans (Nat.cast_le.mpr hN))
        rw [hval, min_eq_left (WithTop.coe_le_coe.mpr huN)]
      dsimp only [fn]; rw [stoppedValue_of_eq (τ := fun ω' ↦ min (τ ω') _) hmin, hZ_eq,
        show driftedProcess W μ u ω = a - x by linarith]
    | top =>
      simp only [g, indicator_of_notMem (show ω ∉ {ω' | τ ω' < ⊤} from fun h ↦ h.ne hval)]
      have hfn_eq : (fun N ↦ fn N ω) =
          fun N : ℕ ↦ Real.exp (θ * driftedProcess W μ (N : ℝ≥0) ω - α * (N : ℝ)) := by
        ext N; dsimp only [fn]; rw [stoppedValue_of_eq (τ := fun ω' ↦ min (τ ω') _)
          (by rw [hval, min_eq_right le_top]), hZ_eq, NNReal.coe_natCast]
      rw [hfn_eq]
      refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono (f := fun N : ℕ ↦ θ * (a - x) - α * N)
        (fun N ↦ ?_) (tendsto_const_nhds.add_atBot
          (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα))))
      have hle : ((N : ℝ≥0) : WithTop ℝ≥0) ≤ lowerHitTime (driftedProcess W μ) x a ω := by
        change ((N : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω; rw [hval]; exact le_top
      have hlo := le_add_of_le_lowerHitTime (continuous_driftedProcess (hcont ω) μ)
        (by simp [h0 ω]) hax hle
      nlinarith
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (θ * (a - x)))
    (fun N ↦ (hstep N).1.aestronglyMeasurable) (integrable_const _) hdom (Eventually.of_forall hlim)
  simp_rw [fun N ↦ (hstep N).2] at hint_lim
  have hg_fac : ∀ ω, g ω = Real.exp (θ * (a - x)) * {ω' | τ ω' < ⊤}.indicator
      (fun ω' ↦ Real.exp (-α * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) ω := fun ω ↦ by
    dsimp only [g]; by_cases hω : ω ∈ {ω' | τ ω' < ⊤}
    · rw [indicator_of_mem hω, indicator_of_mem hω, ← Real.exp_add]; ring_nf
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]
  have hg_int := tendsto_nhds_unique hint_lim tendsto_const_nhds
  simp_rw [hg_fac] at hg_int; rw [integral_const_mul] at hg_int
  rw [eq_inv_of_mul_eq_one_right hg_int, ← Real.exp_neg]; congr 1; dsimp only [θ]; ring

/-- Almost-sure finiteness of `driftedLowerHitTime` when `μ ≤ 0` and `a ≤ x`. -/
theorem ae_driftedLowerHitTime_lt_top_of_nonpos (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {μ : ℝ} (hμ : μ ≤ 0) {a x : ℝ} (hax : a ≤ x) :
    ∀ᵐ ω ∂P, driftedLowerHitTime W μ x a ω < ⊤ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := driftedLowerHitTime W μ x a
  have hτ_m := measurable_driftedLowerHitTime
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont μ x a
  have hset : MeasurableSet {ω | τ ω < ⊤} := measurableSet_lt hτ_m measurable_const
  let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp [seq]; positivity
  have hseq_lim : Tendsto seq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let g : ℕ → Ω → ℝ := fun n ω ↦
    {ω' | τ ω' < ⊤}.indicator (fun ω' ↦ Real.exp (-seq n * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) ω
  let g0 : Ω → ℝ := {ω' | τ ω' < ⊤}.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) P := fun n ↦
    (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
      (hτ_m.untopD 0)).indicator hset).aestronglyMeasurable
  have hg_dom : ∀ n, ∀ᵐ ω ∂P, ‖g n ω‖ ≤ 1 := fun n ↦ Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; dsimp [g]; by_cases hω : ω ∈ {ω' | τ ω' < ⊤}
    · rw [indicator_of_mem hω, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hseq_pos n).le) (NNReal.coe_nonneg _)
    · rw [indicator_of_notMem hω, abs_zero]; exact zero_le_one
  have hg_lim : ∀ ω, Tendsto (fun n ↦ g n ω) atTop (𝓝 (g0 ω)) := fun ω ↦ by
    dsimp [g, g0]; by_cases hω : ω ∈ {ω' | τ ω' < ⊤}
    · rw [indicator_of_mem hω]; simp_rw [indicator_of_mem hω]
      simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp
        (by simpa using hseq_lim.neg.mul_const (((τ ω).untopD 0 : ℝ≥0) : ℝ))
    · rw [indicator_of_notMem hω]; simp_rw [indicator_of_notMem hω]; exact tendsto_const_nhds
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hg_meas (integrable_const 1) hg_dom (Eventually.of_forall hg_lim)
  have hg_eq : ∀ n, ∫ ω, g n ω ∂P =
      Real.exp ((μ + Real.sqrt (μ ^ 2 + 2 * seq n)) * (a - x)) := fun n ↦
    integral_indicator_exp_neg_mul_driftedLowerHitTime hW hcont h0 μ (hseq_pos n) hax
  simp_rw [hg_eq] at hint_lim
  have hrhs : Tendsto (fun n ↦ Real.exp ((μ + Real.sqrt (μ ^ 2 + 2 * seq n)) * (a - x)))
      atTop (𝓝 1) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (μ ^ 2 + 2 * seq n)) atTop (𝓝 (-μ)) := by
      have h1 := ((hseq_lim.const_mul 2).const_add (μ ^ 2)).sqrt
      rwa [mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos hμ] at h1
    simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp
      (by simpa using (hsqrt.const_add μ).mul_const (a - x))
  have hint_g0 := tendsto_nhds_unique hint_lim hrhs
  rw [integral_indicator_const (1 : ℝ) hset, smul_eq_mul, mul_one] at hint_g0
  exact (mem_ae_iff_prob_eq_one hset).mpr ((ENNReal.toReal_eq_one_iff _).mp hint_g0)

/-- Almost-sure finiteness of `driftedLowerHitTime` when `μ < 0` and `a ≤ x`. -/
theorem ae_driftedLowerHitTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {μ : ℝ} (hμ : μ < 0) {a x : ℝ} (hax : a ≤ x) :
    ∀ᵐ ω ∂P, driftedLowerHitTime W μ x a ω < ⊤ :=
  ae_driftedLowerHitTime_lt_top_of_nonpos hW hcont h0 hμ.le hax

/-- Almost-sure finiteness of `driftedUpperHitTime` when `0 ≤ μ` and `x ≤ b`. -/
theorem ae_driftedUpperHitTime_lt_top_of_nonneg (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {μ : ℝ} (hμ : 0 ≤ μ) {x b : ℝ} (hxb : x ≤ b) :
    ∀ᵐ ω ∂P, driftedUpperHitTime W μ x b ω < ⊤ := by
  have heq : driftedUpperHitTime W μ x b =
      driftedLowerHitTime (fun t ω ↦ -W t ω) (-μ) (-x) (-b) := by
    rw [driftedLowerHitTime_eq_upperHitTime_neg, neg_neg, neg_neg, neg_neg]
    congr 2; ext t ω; ring
  rw [heq]; exact ae_driftedLowerHitTime_lt_top_of_nonpos (isFilteredPreBrownianReal_neg hW)
    (fun ω ↦ (hcont ω).neg) (fun ω ↦ by simp [h0 ω]) (neg_nonpos.mpr hμ) (neg_le_neg hxb)

/-- Almost-sure finiteness of `driftedUpperHitTime` when `0 < μ` and `x ≤ b`. -/
theorem ae_driftedUpperHitTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {μ : ℝ} (hμ : 0 < μ) {x b : ℝ} (hxb : x ≤ b) :
    ∀ᵐ ω ∂P, driftedUpperHitTime W μ x b ω < ⊤ :=
  ae_driftedUpperHitTime_lt_top_of_nonneg hW hcont h0 hμ.le hxb

end IntegrabilityAndFiniteness

/-! ### 3. Two-Sided, One-Sided, and Critical Laplace Transforms -/

section LaplaceTransforms

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integral_stopped_exponentialMartingale_driftedExit
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ lam θ : ℝ} (hquad : θ ^ 2 + 2 * μ * θ + 2 * lam = 0)
    (hdisc : 0 ≤ μ ^ 2 - 2 * lam) {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    Integrable (stoppedValueReal (exponentialMartingale θ W)
        (driftedExitIntervalTime W μ x a b)) P ∧
      ∫ ω, stoppedValueReal (exponentialMartingale θ W)
        (driftedExitIntervalTime W μ x a b) ω ∂P = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := driftedExitIntervalTime W μ x a b
  have hτ_st := isStoppingTime_driftedExitIntervalTime hW.adapted hcont μ x a b
  have hfin := ae_driftedExitIntervalTime_lt_top hW hcont h0 μ hax hxb
  let K : ℝ := |θ| * max |a - x| |b - x|
  let Y : Ω → ℝ := fun ω ↦ Real.exp K * Real.exp ((μ ^ 2 / 2) * (((τ ω).untopD 0 : ℝ≥0) : ℝ))
  have hY := (integrable_exp_half_sq_driftedExitIntervalTime hW hcont h0 μ hax hxb).const_mul
    (Real.exp K)
  have hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      |exponentialMartingale θ W t ω| ≤ Y ω := hfin.mono fun ω hω t ht ↦ by
    rw [abs_of_pos (exponentialMartingale_pos _ _ _ _),
      exponentialMartingale_eq_drifted W hquad t ω]
    dsimp only [Y]; rw [← Real.exp_add, Real.exp_le_exp]
    have hbds := driftedExitIntervalTime_bounds_of_le (hcont ω) (h0 ω) hax hxb ht
    have hX_abs : |driftedProcess W μ t ω| ≤ max |a - x| |b - x| := abs_le.mpr
      ⟨by linarith [neg_abs_le (a - x), le_max_left |a - x| |b - x|],
       by linarith [le_abs_self (b - x), le_max_right |a - x| |b - x|]⟩
    have hθX : θ * driftedProcess W μ t ω ≤ K := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hX_abs (abs_nonneg _))
    have ht_le : (t : ℝ) ≤ ((τ ω).untopD 0 : ℝ≥0) := by
      cases hval : τ ω with
      | top => exact absurd hval hω.ne
      | coe u => rw [hval] at ht; rw [WithTop.untopD_coe]; exact_mod_cast WithTop.coe_le_coe.mp ht
    have hlam_le : lam * (t : ℝ) ≤ (μ ^ 2 / 2) * ((τ ω).untopD 0 : ℝ≥0) :=
      (mul_le_mul_of_nonneg_right (by linarith) t.coe_nonneg).trans
        (mul_le_mul_of_nonneg_left ht_le (by positivity))
    linarith
  have hos := integral_stoppedValueReal_eq_of_dominated (hW.martingale_exponentialMartingale θ)
    (fun ω ↦ continuous_exponentialMartingale (hcont ω) θ) hτ_st hfin
    (fun T ↦ exists_integrable_bound_exponentialMartingale hW hcont θ T) hY hdom
  exact ⟨hos.1, hos.2.trans (hW.integral_exponentialMartingale θ 0)⟩

private lemma two_sided_exit_linear_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ lam θ : ℝ} (hquad : θ ^ 2 + 2 * μ * θ + 2 * lam = 0)
    (hdisc : 0 ≤ μ ^ 2 - 2 * lam) {a x b : ℝ} (hax : a < x) (hxb : x < b) :
    Real.exp (θ * (a - x)) *
        ∫ ω in {ω | driftedLowerHitTime W μ x a ω < driftedUpperHitTime W μ x b ω},
          Real.exp (lam * (((driftedLowerHitTime W μ x a ω).untopD 0 : ℝ≥0) : ℝ)) ∂P +
      Real.exp (θ * (b - x)) *
        ∫ ω in {ω | driftedUpperHitTime W μ x b ω < driftedLowerHitTime W μ x a ω},
          Real.exp (lam * (((driftedUpperHitTime W μ x b ω).untopD 0 : ℝ≥0) : ℝ)) ∂P = 1 := by
  let τa := driftedLowerHitTime W μ x a; let τb := driftedUpperHitTime W μ x b
  let τ := driftedExitIntervalTime W μ x a b
  let Aa : Set Ω := {ω | τa ω < τb ω}; let Ab : Set Ω := {ω | τb ω < τa ω}
  have hτa_m := measurable_driftedLowerHitTime
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont μ x a
  have hτb_m := measurable_driftedUpperHitTime
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont μ x b
  have hAa_m : MeasurableSet Aa := measurableSet_lt hτa_m hτb_m
  have hAb_m : MeasurableSet Ab := measurableSet_lt hτb_m hτa_m
  have hfin := ae_driftedExitIntervalTime_lt_top hW hcont h0 μ hax.le hxb.le
  have hos := integral_stopped_exponentialMartingale_driftedExit hW hcont h0 hquad hdisc
    hax.le hxb.le
  have hunion : (Aa ∪ Ab : Set Ω) =ᵐ[P] univ := Filter.eventuallyEqSet_iff.mpr
    (hfin.mono fun ω hω ↦ by
      simp only [mem_union, mem_univ, iff_true]
      exact lt_or_gt_of_ne (driftedLowerHitTime_ne_driftedUpperHitTime_of_lt (hcont ω) (h0 ω)
        hax.le hxb.le (hax.trans hxb) hω))
  have hsplit : ∫ ω, stoppedValueReal (exponentialMartingale θ W) τ ω ∂P =
      (∫ ω in Aa, stoppedValueReal (exponentialMartingale θ W) τ ω ∂P) +
        ∫ ω in Ab, stoppedValueReal (exponentialMartingale θ W) τ ω ∂P := by
    rw [← setIntegral_univ, ← Measure.restrict_congr_set hunion]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : τa _ < τb _) (h2 : τb _ < τa _) ↦
      lt_asymm h1 h2) hAb_m hos.1.integrableOn hos.1.integrableOn
  have hAa_eq : ∀ᵐ ω ∂P, ω ∈ Aa → stoppedValueReal (exponentialMartingale θ W) τ ω =
      Real.exp (θ * (a - x)) * Real.exp (lam * (((τa ω).untopD 0 : ℝ≥0) : ℝ)) := by
    filter_upwards [hfin] with ω _ hmem
    have hτeq : τ ω = τa ω := min_eq_left (le_of_lt hmem)
    have hfin_a : τa ω < ⊤ := by rwa [← hτeq]
    cases hval : τa ω with
    | top => exact absurd hval hfin_a.ne
    | coe u =>
      have hspec := (driftedLowerHitTime_spec_of_lt_top (hcont ω) (h0 ω) hax.le hfin_a).1
      change x + driftedProcess W μ ((τa ω).untopD 0) ω = a at hspec
      rw [hval, WithTop.untopD_coe] at hspec
      rw [stoppedValueReal_coe _ τ (hτeq.trans hval), exponentialMartingale_eq_drifted W hquad u ω,
        WithTop.untopD_coe, ← Real.exp_add, show driftedProcess W μ u ω = a - x by linarith]
  have hAb_eq : ∀ᵐ ω ∂P, ω ∈ Ab → stoppedValueReal (exponentialMartingale θ W) τ ω =
      Real.exp (θ * (b - x)) * Real.exp (lam * (((τb ω).untopD 0 : ℝ≥0) : ℝ)) := by
    filter_upwards [hfin] with ω _ hmem
    have hτeq : τ ω = τb ω := min_eq_right (le_of_lt hmem)
    have hfin_b : τb ω < ⊤ := by rwa [← hτeq]
    cases hval : τb ω with
    | top => exact absurd hval hfin_b.ne
    | coe u =>
      have hspec := (driftedUpperHitTime_spec_of_lt_top (hcont ω) (h0 ω) hxb.le hfin_b).1
      change x + driftedProcess W μ ((τb ω).untopD 0) ω = b at hspec
      rw [hval, WithTop.untopD_coe] at hspec
      rw [stoppedValueReal_coe _ τ (hτeq.trans hval), exponentialMartingale_eq_drifted W hquad u ω,
        WithTop.untopD_coe, ← Real.exp_add, show driftedProcess W μ u ω = b - x by linarith]
  rw [hos.2, setIntegral_congr_ae hAa_m hAa_eq, setIntegral_congr_ae hAb_m hAb_eq,
    integral_const_mul, integral_const_mul] at hsplit
  exact hsplit.symm

/-- Two-sided upper-exit Laplace transform for drifted Brownian motion: for `a < x < b` and
`0 < μ^2 - 2 * lam` (putting `β = √(μ^2 - 2 * lam)`),
`∫_{τ_b < τ_a} exp (lam * τ_b) dP = exp (μ * (b - x)) * (exp (β(x - a)) - exp (-β(x - a))) /
(exp (β(b - a)) - exp (-β(b - a)))`. -/
theorem integral_exp_mul_driftedUpperHitTime_lt_lower
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ lam : ℝ} (hdisc : 0 < μ ^ 2 - 2 * lam)
    {a x b : ℝ} (hax : a < x) (hxb : x < b) :
    ∫ ω in {ω | driftedUpperHitTime W μ x b ω < driftedLowerHitTime W μ x a ω},
        Real.exp (lam * (((driftedUpperHitTime W μ x b ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      Real.exp (μ * (b - x)) *
          (Real.exp (Real.sqrt (μ ^ 2 - 2 * lam) * (x - a)) -
            Real.exp (-Real.sqrt (μ ^ 2 - 2 * lam) * (x - a))) /
        (Real.exp (Real.sqrt (μ ^ 2 - 2 * lam) * (b - a)) -
          Real.exp (-Real.sqrt (μ ^ 2 - 2 * lam) * (b - a))) := by
  let β : ℝ := Real.sqrt (μ ^ 2 - 2 * lam)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hdisc
  have hβ_sq : β ^ 2 = μ ^ 2 - 2 * lam := Real.sq_sqrt hdisc.le
  have hq1 : (-μ + β) ^ 2 + 2 * μ * (-μ + β) + 2 * lam = 0 := by linarith [hβ_sq,
    show (-μ + β) ^ 2 + 2 * μ * (-μ + β) + 2 * lam = β ^ 2 - (μ ^ 2 - 2 * lam) by ring]
  have hq2 : (-μ - β) ^ 2 + 2 * μ * (-μ - β) + 2 * lam = 0 := by linarith [hβ_sq,
    show (-μ - β) ^ 2 + 2 * μ * (-μ - β) + 2 * lam = β ^ 2 - (μ ^ 2 - 2 * lam) by ring]
  have heq1 := two_sided_exit_linear_eq hW hcont h0 hq1 hdisc.le hax hxb
  have heq2 := two_sided_exit_linear_eq hW hcont h0 hq2 hdisc.le hax hxb
  set Ia : ℝ := ∫ ω in {ω | driftedLowerHitTime W μ x a ω < driftedUpperHitTime W μ x b ω},
    Real.exp (lam * (((driftedLowerHitTime W μ x a ω).untopD 0 : ℝ≥0) : ℝ)) ∂P
  set Ib : ℝ := ∫ ω in {ω | driftedUpperHitTime W μ x b ω < driftedLowerHitTime W μ x a ω},
    Real.exp (lam * (((driftedUpperHitTime W μ x b ω).untopD 0 : ℝ≥0) : ℝ)) ∂P
  have hden_pos : 0 < Real.exp (β * (b - a)) - Real.exp (-β * (b - a)) := by
    linarith [Real.exp_lt_exp.mpr (by nlinarith : -β * (b - a) < β * (b - a))]
  rw [eq_div_iff hden_pos.ne']
  refine mul_left_cancel₀ (Real.exp_pos (-μ * (a + b - 2 * x))).ne' ?_
  have h1 : Real.exp ((-μ - β) * (a - x)) * Real.exp ((-μ + β) * (b - x)) -
      Real.exp ((-μ + β) * (a - x)) * Real.exp ((-μ - β) * (b - x)) =
      Real.exp (-μ * (a + b - 2 * x)) * (Real.exp (β * (b - a)) - Real.exp (-β * (b - a))) := by
    simp only [mul_sub, ← Real.exp_add]
    exact congrArg₂ (· - ·) (congrArg Real.exp (by ring)) (congrArg Real.exp (by ring))
  have h2 : Real.exp ((-μ - β) * (a - x)) - Real.exp ((-μ + β) * (a - x)) =
      Real.exp (-μ * (a + b - 2 * x)) *
        (Real.exp (μ * (b - x)) * (Real.exp (β * (x - a)) - Real.exp (-β * (x - a)))) := by
    simp only [mul_sub, ← Real.exp_add]
    exact congrArg₂ (· - ·) (congrArg Real.exp (by ring)) (congrArg Real.exp (by ring))
  calc Real.exp (-μ * (a + b - 2 * x)) *
          (Ib * (Real.exp (β * (b - a)) - Real.exp (-β * (b - a))))
      = (Real.exp (-μ * (a + b - 2 * x)) *
          (Real.exp (β * (b - a)) - Real.exp (-β * (b - a)))) * Ib := by ring
    _ = (Real.exp ((-μ - β) * (a - x)) * Real.exp ((-μ + β) * (b - x)) -
          Real.exp ((-μ + β) * (a - x)) * Real.exp ((-μ - β) * (b - x))) * Ib := by rw [← h1]
    _ = Real.exp ((-μ - β) * (a - x)) *
          (Real.exp ((-μ + β) * (a - x)) * Ia + Real.exp ((-μ + β) * (b - x)) * Ib) -
        Real.exp ((-μ + β) * (a - x)) *
          (Real.exp ((-μ - β) * (a - x)) * Ia + Real.exp ((-μ - β) * (b - x)) * Ib) := by ring
    _ = Real.exp ((-μ - β) * (a - x)) - Real.exp ((-μ + β) * (a - x)) := by
        rw [heq1, heq2, mul_one, mul_one]
    _ = Real.exp (-μ * (a + b - 2 * x)) *
          (Real.exp (μ * (b - x)) * (Real.exp (β * (x - a)) - Real.exp (-β * (x - a)))) := h2

/-- Two-sided lower-exit Laplace transform for drifted Brownian motion: for `a < x < b` and
`0 < μ^2 - 2 * lam` (putting `β = √(μ^2 - 2 * lam)`),
`∫_{τ_a < τ_b} exp (lam * τ_a) dP = exp (μ * (a - x)) * (exp (β(b - x)) - exp (-β(b - x))) /
(exp (β(b - a)) - exp (-β(b - a)))`. -/
theorem integral_exp_mul_driftedLowerHitTime_lt_upper
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ lam : ℝ} (hdisc : 0 < μ ^ 2 - 2 * lam)
    {a x b : ℝ} (hax : a < x) (hxb : x < b) :
    ∫ ω in {ω | driftedLowerHitTime W μ x a ω < driftedUpperHitTime W μ x b ω},
        Real.exp (lam * (((driftedLowerHitTime W μ x a ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      Real.exp (μ * (a - x)) *
          (Real.exp (Real.sqrt (μ ^ 2 - 2 * lam) * (b - x)) -
            Real.exp (-Real.sqrt (μ ^ 2 - 2 * lam) * (b - x))) /
        (Real.exp (Real.sqrt (μ ^ 2 - 2 * lam) * (b - a)) -
          Real.exp (-Real.sqrt (μ ^ 2 - 2 * lam) * (b - a))) := by
  have hneg := integral_exp_mul_driftedUpperHitTime_lt_lower
    (isFilteredPreBrownianReal_neg hW) (fun ω ↦ (hcont ω).neg) (fun ω ↦ by simp [h0 ω])
    (μ := -μ) (lam := lam) (by simpa using hdisc) (neg_lt_neg hxb) (neg_lt_neg hax)
  have hlo := (driftedLowerHitTime_eq_upperHitTime_neg W μ x a).symm
  have hhi : driftedLowerHitTime (fun t ω ↦ -W t ω) (-μ) (-x) (-b) =
      driftedUpperHitTime W μ x b := by
    rw [driftedLowerHitTime_eq_upperHitTime_neg, neg_neg, neg_neg, neg_neg]; congr 2; ext t ω; ring
  rw [hlo, hhi] at hneg; convert hneg using 2 <;> ring_nf

private lemma integrable_and_integral_exp_mul_driftedLowerHitTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ lam : ℝ} (hμ : μ < 0) (hdisc : 0 < μ ^ 2 - 2 * lam)
    {a x : ℝ} (hax : a ≤ x) :
    Integrable (fun ω ↦ Real.exp (lam *
        (((driftedLowerHitTime W μ x a ω).untopD 0 : ℝ≥0) : ℝ))) P ∧
      ∫ ω, Real.exp (lam * (((driftedLowerHitTime W μ x a ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
        Real.exp ((μ + Real.sqrt (μ ^ 2 - 2 * lam)) * (a - x)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τa := driftedLowerHitTime W μ x a
  rcases eq_or_lt_of_le hax with rfl | hax_lt
  · have heq : (fun ω ↦ Real.exp (lam * (((driftedLowerHitTime W μ a a ω).untopD 0 : ℝ≥0) : ℝ))) =
        fun _ ↦ 1 := by ext ω; rw [driftedLowerHitTime_of_le (h0 ω) le_rfl]; simp
    rw [heq]; exact ⟨integrable_const _, by simp⟩
  · let β : ℝ := Real.sqrt (μ ^ 2 - 2 * lam)
    have hβ_pos : 0 < β := Real.sqrt_pos.mpr hdisc
    let b : ℕ → ℝ := fun n ↦ x + ((n : ℝ) + 1)
    have hb_gt : ∀ n, x < b n := fun n ↦ by dsimp [b]; linarith
    let A : ℕ → Set Ω := fun n ↦ {ω | τa ω < driftedUpperHitTime W μ x (b n) ω}
    let f : ℕ → Ω → ℝ := fun n ω ↦ (A n).indicator
      (fun ω' ↦ Real.exp (lam * (((τa ω').untopD 0 : ℝ≥0) : ℝ))) ω
    have hτa_m := measurable_driftedLowerHitTime
      (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont μ x a
    have hA_m : ∀ n, MeasurableSet (A n) := fun n ↦ measurableSet_lt hτa_m
      (measurable_driftedUpperHitTime (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl)
        hcont μ x (b n))
    have hf_int : ∀ n, Integrable (f n) P := fun n ↦ by
      refine (integrable_exp_half_sq_driftedExitIntervalTime hW hcont h0 μ hax_lt.le
        (hb_gt n).le).mono' ((aesm_exp_mul_untopD P hτa_m lam).indicator (hA_m n))
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [f]; by_cases hω : ω ∈ A n
      · rw [indicator_of_mem hω, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          show driftedExitIntervalTime W μ x a (b n) ω = τa ω from min_eq_left (le_of_lt hω),
          Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_right (by linarith) (NNReal.coe_nonneg _)
      · rw [indicator_of_notMem hω, norm_zero]; exact (Real.exp_pos _).le
    have hf_nn : ∀ n ω, 0 ≤ f n ω := fun n ω ↦ by
      dsimp only [f]; by_cases hω : ω ∈ A n
      · rw [indicator_of_mem hω]; exact (Real.exp_pos _).le
      · rw [indicator_of_notMem hω]
    have hA_mono : ∀ ⦃m n⦄, m ≤ n → A m ⊆ A n :=
        fun m n hmn ω (hω : τa ω < driftedUpperHitTime W μ x (b m) ω) ↦
      hω.trans_le (by simp only [driftedUpperHitTime_apply, upperHitTime_def]; exact
        Function.hittingAfter_set_antitone _ 0 (Set.Ici_subset_Ici.mpr (by dsimp [b]; gcongr)))
    have hf_mono : ∀ ω, Monotone (fun n ↦ f n ω) := fun ω m n hmn ↦ by
      dsimp only [f]; by_cases hω : ω ∈ A m
      · rw [indicator_of_mem hω, indicator_of_mem (hA_mono hmn hω)]
      · rw [indicator_of_notMem hω]; exact hf_nn n ω
    have hf_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop
        (𝓝 (Real.exp (lam * (((τa ω).untopD 0 : ℝ≥0) : ℝ)))) :=
      (ae_driftedLowerHitTime_lt_top hW hcont h0 hμ hax_lt.le).mono fun ω hω ↦ by
        cases hval : τa ω with
        | top => exact absurd hval hω.ne
        | coe u =>
          obtain ⟨t0, _, ht0_max⟩ := isCompact_Icc.exists_isMaxOn
            (nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ u))
            (continuous_driftedProcess (hcont ω) μ).continuousOn
          obtain ⟨N, hN⟩ := exists_nat_gt (driftedProcess W μ t0 ω)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hlt : (u : WithTop ℝ≥0) < driftedUpperHitTime W μ x (b n) ω := by
            rw [driftedUpperHitTime_apply, upperHitTime_def]; by_contra hnot
            obtain ⟨t, ht_icc, ht_mem⟩ := (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
              (continuous_driftedProcess (hcont ω) μ).isRightContinuous).mp (not_lt.mp hnot)
            have h1 : driftedProcess W μ t ω ≤ driftedProcess W μ t0 ω := ht0_max ht_icc
            have h2 : b n - x ≤ driftedProcess W μ t ω := ht_mem
            have h3 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            dsimp [b] at h2; linarith
          dsimp only [f]
          rw [indicator_of_mem (show ω ∈ A n by change τa ω < _; rw [hval]; exact hlt),
            hval, WithTop.untopD_coe]
    have hf_int_eq : ∀ n, ∫ ω, f n ω ∂P = Real.exp (μ * (a - x)) *
        (Real.exp (β * (b n - x)) - Real.exp (-β * (b n - x))) /
          (Real.exp (β * (b n - a)) - Real.exp (-β * (b n - a))) := fun n ↦ by
      rw [integral_indicator (hA_m n)]
      exact integral_exp_mul_driftedLowerHitTime_lt_upper hW hcont h0 hdisc hax_lt (hb_gt n)
    let L : ℝ := Real.exp ((μ + β) * (a - x))
    have hfac : ∀ n, Real.exp (μ * (a - x)) *
        (Real.exp (β * (b n - x)) - Real.exp (-β * (b n - x))) =
        L * Real.exp (β * (b n - a)) * (1 - Real.exp (-2 * β * (b n - x))) := fun n ↦ by
      dsimp only [L]; simp only [mul_sub, mul_one, ← Real.exp_add]
      exact congrArg₂ (· - ·) (congrArg Real.exp (by ring)) (congrArg Real.exp (by ring))
    have hfac_d : ∀ n, Real.exp (β * (b n - a)) - Real.exp (-β * (b n - a)) =
        Real.exp (β * (b n - a)) * (1 - Real.exp (-2 * β * (b n - a))) := fun n ↦ by
      simp only [mul_sub, mul_one, ← Real.exp_add]
      exact congrArg₂ (· - ·) (congrArg Real.exp (by ring)) (congrArg Real.exp (by ring))
    have hf_bdd : ∀ n, ∫ ω, f n ω ∂P ≤ L := fun n ↦ by
      rw [hf_int_eq n]
      have hden : 0 < Real.exp (β * (b n - a)) - Real.exp (-β * (b n - a)) := by
        linarith [Real.exp_lt_exp.mpr (by nlinarith [hb_gt n] : -β * (b n - a) < β * (b n - a))]
      refine (div_le_iff₀ hden).mpr ?_
      rw [hfac n, hfac_d n, ← mul_assoc]
      have he := Real.exp_le_exp.mpr (by nlinarith : -2 * β * (b n - a) ≤ -2 * β * (b n - x))
      exact mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hf_int_lim : Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 L) := by
      have hb_lim : ∀ c : ℝ, Tendsto (fun n : ℕ ↦ -2 * β * (b n - c)) atTop atBot := fun c ↦ by
        rw [show (fun n : ℕ ↦ -2 * β * (b n - c)) =
            fun n : ℕ ↦ -(2 * β * ((n : ℝ) + (1 + x - c))) by ext n; dsimp [b]; ring]
        exact tendsto_neg_atTop_atBot.comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
            (by positivity))
      have hfrac := ((tendsto_const_nhds (x := L)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp (hb_lim x)))).div ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp (hb_lim a))) (by norm_num)
      rw [sub_zero, mul_one, div_one] at hfrac
      refine hfrac.congr fun n ↦ ?_; simp only [Pi.div_apply, Function.comp_def]
      rw [hf_int_eq n, hfac n, hfac_d n, mul_div_assoc, mul_assoc L, mul_div_assoc]
      exact congrArg (L * ·)
        (mul_div_mul_left _ _ (Real.exp_pos (β * (b n - a))).ne').symm
    let F := fun ω ↦ Real.exp (lam * (((τa ω).untopD 0 : ℝ≥0) : ℝ))
    have haesm := aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hf_int n).aestronglyMeasurable) hf_lim
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≤ ENNReal.ofReal L := le_of_tendsto
      (lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hf_int n).aemeasurable.ennreal_ofReal)
        (Eventually.of_forall fun ω _ _ h ↦ ENNReal.ofReal_le_ofReal (hf_mono ω h))
        (hf_lim.mono fun ω hω ↦ (ENNReal.continuous_ofReal.tendsto (F ω)).comp hω))
      (Eventually.of_forall fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (Eventually.of_forall (hf_nn n))]
        exact ENNReal.ofReal_le_ofReal (hf_bdd n))
    have hF_fin : HasFiniteIntegral F P := by
      have heq : (fun ω ↦ ‖F ω‖ₑ) =ᵐ[P] fun ω ↦ ENNReal.ofReal (F ω) :=
        Eventually.of_forall fun ω ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le
      rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae heq]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    exact ⟨⟨haesm, hF_fin⟩, tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone
      hf_int ⟨haesm, hF_fin⟩ (Eventually.of_forall hf_mono) hf_lim) hf_int_lim⟩

/-- Integrability of `exp (lam * driftedLowerHitTime)` when `μ < 0`, `a ≤ x`, and
`0 < μ^2 - 2 * lam`. -/
theorem integrable_exp_mul_driftedLowerHitTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ lam : ℝ} (hμ : μ < 0) (hdisc : 0 < μ ^ 2 - 2 * lam)
    {a x : ℝ} (hax : a ≤ x) :
    Integrable (fun ω ↦ Real.exp (lam *
      (((driftedLowerHitTime W μ x a ω).untopD 0 : ℝ≥0) : ℝ))) P :=
  (integrable_and_integral_exp_mul_driftedLowerHitTime hW hcont h0 hμ hdisc hax).1

/-- One-sided downward Laplace transform for drifted Brownian motion: for `μ < 0`, `a ≤ x`, and
`0 < μ^2 - 2 * lam` (putting `β = √(μ^2 - 2 * lam)`),
`E[exp (lam * τ_a)] = exp ((μ + β) * (a - x))`. -/
theorem integral_exp_mul_driftedLowerHitTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ lam : ℝ} (hμ : μ < 0) (hdisc : 0 < μ ^ 2 - 2 * lam)
    {a x : ℝ} (hax : a ≤ x) :
    ∫ ω, Real.exp (lam * (((driftedLowerHitTime W μ x a ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      Real.exp ((μ + Real.sqrt (μ ^ 2 - 2 * lam)) * (a - x)) :=
  (integrable_and_integral_exp_mul_driftedLowerHitTime hW hcont h0 hμ hdisc hax).2

/-- Degenerate critical-parameter two-sided upper-exit identity (`lam = μ^2 / 2`): for `μ : ℝ`
and `a < x < b`,
`∫_{τ_b < τ_a} exp ((μ^2 / 2) * τ_b) dP = exp (μ * (b - x)) * ((x - a) / (b - a))`. -/
theorem integral_exp_half_sq_driftedUpperHitTime_lt_lower
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (μ : ℝ) {a x b : ℝ} (hax : a < x) (hxb : x < b) :
    ∫ ω in {ω | driftedUpperHitTime W μ x b ω < driftedLowerHitTime W μ x a ω},
        Real.exp ((μ ^ 2 / 2) * (((driftedUpperHitTime W μ x b ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      Real.exp (μ * (b - x)) * ((x - a) / (b - a)) := by
  let τa := driftedLowerHitTime W μ x a; let τb := driftedUpperHitTime W μ x b
  let Ab : Set Ω := {ω | τb ω < τa ω}
  let β : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let lam : ℕ → ℝ := fun n ↦ (μ ^ 2 - (β n) ^ 2) / 2
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ by dsimp [β]; positivity
  have hβ_lim : Tendsto β atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdisc : ∀ n, 0 < μ ^ 2 - 2 * lam n := fun n ↦ by
    rw [show μ ^ 2 - 2 * lam n = (β n) ^ 2 by dsimp [lam]; ring]; exact sq_pos_of_pos (hβ_pos n)
  have hsqrt : ∀ n, Real.sqrt (μ ^ 2 - 2 * lam n) = β n := fun n ↦ by
    rw [show μ ^ 2 - 2 * lam n = (β n) ^ 2 by dsimp [lam]; ring, Real.sqrt_sq (hβ_pos n).le]
  let f : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (lam n * (((τb ω).untopD 0 : ℝ≥0) : ℝ))
  let Y : Ω → ℝ := fun ω ↦ Real.exp ((μ ^ 2 / 2) *
    (((driftedExitIntervalTime W μ x a b ω).untopD 0 : ℝ≥0) : ℝ))
  have hτb_m := measurable_driftedUpperHitTime
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont μ x b
  have hAb_m : MeasurableSet Ab := measurableSet_lt hτb_m
    (measurable_driftedLowerHitTime (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont μ x a)
  have hf_dom : ∀ n, ∀ᵐ ω ∂(P.restrict Ab), ‖f n ω‖ ≤ Y ω := fun n ↦ by
    rw [ae_restrict_iff' hAb_m]; refine Eventually.of_forall fun ω hmem ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; dsimp only [f, Y]
    rw [show driftedExitIntervalTime W μ x a b ω = τb ω from min_eq_right (le_of_lt hmem),
      Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by dsimp [lam]; nlinarith [sq_nonneg (β n)])
      (NNReal.coe_nonneg _)
  have hlam_lim : Tendsto lam atTop (𝓝 (μ ^ 2 / 2)) := by
    simpa [lam] using ((tendsto_const_nhds (x := μ ^ 2)).sub (hβ_lim.pow 2)).div_const 2
  have hint_lim := tendsto_integral_of_dominated_convergence Y
    (fun n ↦ aesm_exp_mul_untopD (P.restrict Ab) hτb_m (lam n))
    (integrable_exp_half_sq_driftedExitIntervalTime hW hcont h0 μ hax.le hxb.le).integrableOn
    hf_dom (Eventually.of_forall fun ω ↦
      (Real.continuous_exp.tendsto _).comp (hlam_lim.mul_const _))
  have hf_eq : ∀ n, ∫ ω, f n ω ∂(P.restrict Ab) =
      Real.exp (μ * (b - x)) * (Real.exp (β n * (x - a)) - Real.exp (-β n * (x - a))) /
        (Real.exp (β n * (b - a)) - Real.exp (-β n * (b - a))) := fun n ↦ by
    have h := integral_exp_mul_driftedUpperHitTime_lt_lower hW hcont h0 (hdisc n) hax hxb
    simpa [f, Ab, τa, τb, hsqrt n] using h
  have hslope : ∀ c : ℝ, Tendsto
      (fun n ↦ (Real.exp (β n * c) - Real.exp (-β n * c)) / β n) atTop (𝓝 (2 * c)) := fun c ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * c) - Real.exp (-t * c)) (2 * c) 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const c).exp
      have h2 := (((hasDerivAt_id' (0 : ℝ)).neg).mul_const c).exp
      convert h1.sub h2 using 1; norm_num; ring
    refine (hd.tendsto_slope_zero_right.comp (tendsto_nhdsWithin_iff.mpr ⟨hβ_lim,
      Eventually.of_forall fun n ↦ mem_Ioi.mpr (hβ_pos n)⟩)).congr fun n ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hrhs : Tendsto (fun n ↦ Real.exp (μ * (b - x)) *
      (Real.exp (β n * (x - a)) - Real.exp (-β n * (x - a))) /
        (Real.exp (β n * (b - a)) - Real.exp (-β n * (b - a)))) atTop
      (𝓝 (Real.exp (μ * (b - x)) * ((x - a) / (b - a)))) := by
    have hlim := (tendsto_const_nhds (x := Real.exp (μ * (b - x)))).mul
      ((hslope (x - a)).div (hslope (b - a)) (by linarith))
    rw [show Real.exp (μ * (b - x)) * (2 * (x - a) / (2 * (b - a))) =
      Real.exp (μ * (b - x)) * ((x - a) / (b - a)) by congr 1; field_simp] at hlim
    refine hlim.congr fun n ↦ ?_
    simp only [Pi.div_apply]; have hne : β n ≠ 0 := (hβ_pos n).ne'; field_simp
  exact tendsto_nhds_unique (hint_lim.congr fun n ↦ hf_eq n) hrhs

end LaplaceTransforms

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Deterministic witness on `Ω = Bool`: with `μ = 1`, `W t true = 2 * t` hits upper level `3`
at `t = 1` without hitting `-1` (`⊤`), while `W t false = -2 * t` hits lower level `-1` at `t = 1`
without hitting `3` (`⊤`). -/
theorem driftedHitTime_linear_witness :
    let W : ℝ≥0 → Bool → ℝ := fun t b ↦ if b then 2 * (t : ℝ) else -2 * (t : ℝ)
    driftedUpperHitTime W 1 0 3 true = ((1 : ℝ≥0) : WithTop ℝ≥0) ∧
      driftedLowerHitTime W 1 0 (-1) true = ⊤ ∧
      driftedLowerHitTime W 1 0 (-1) false = ((1 : ℝ≥0) : WithTop ℝ≥0) ∧
      driftedUpperHitTime W 1 0 3 false = ⊤ ∧
      driftedExitIntervalTime W 1 0 (-1) 3 true = ((1 : ℝ≥0) : WithTop ℝ≥0) ∧
      driftedExitIntervalTime W 1 0 (-1) 3 false = ((1 : ℝ≥0) : WithTop ℝ≥0) := by
  intro W
  have hup_t : driftedUpperHitTime W 1 0 3 true = ((1 : ℝ≥0) : WithTop ℝ≥0) := by
    rw [driftedUpperHitTime_apply, upperHitTime_def]
    refine le_antisymm (Function.hittingAfter_le_of_mem zero_le (by simp [W]; norm_num)) ?_
    rw [hittingAfter_eq_iInf]; refine le_iInf fun t ↦ le_iInf fun ht ↦ WithTop.coe_le_coe.mpr ?_
    have hle : (3 : ℝ) ≤ 2 * (t : ℝ) + 1 * (t : ℝ) := by simpa [W] using ht.2
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (t : ℝ))
  have hlo_t : driftedLowerHitTime W 1 0 (-1) true = ⊤ := by
    rw [driftedLowerHitTime_apply, lowerHitTime_def, Function.hittingAfter_eq_top_iff]
    intro t _ ht; simp [W] at ht; linarith [t.coe_nonneg]
  have hlo_f : driftedLowerHitTime W 1 0 (-1) false = ((1 : ℝ≥0) : WithTop ℝ≥0) := by
    rw [driftedLowerHitTime_apply, lowerHitTime_def]
    refine le_antisymm (Function.hittingAfter_le_of_mem zero_le (by simp [W]; norm_num)) ?_
    rw [hittingAfter_eq_iInf (X := fun t b ↦ -driftedProcess W 1 t b)]
    refine le_iInf fun t ↦ le_iInf fun ht ↦ WithTop.coe_le_coe.mpr ?_
    have hle : (1 : ℝ) ≤ -(-2 * (t : ℝ) + 1 * (t : ℝ)) := by simpa [W] using ht.2
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (t : ℝ))
  have hup_f : driftedUpperHitTime W 1 0 3 false = ⊤ := by
    rw [driftedUpperHitTime_apply, upperHitTime_def, Function.hittingAfter_eq_top_iff]
    intro t _ ht; simp [W] at ht; linarith [t.coe_nonneg]
  refine ⟨hup_t, hlo_t, hlo_f, hup_f, ?_, ?_⟩ <;>
    simp [driftedExitIntervalTime_apply, exitIntervalTime_def, ← driftedLowerHitTime_apply,
      ← driftedUpperHitTime_apply, hlo_t, hup_t, hlo_f, hup_f]

end Witnesses

end ProbabilityTheory
