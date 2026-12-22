module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Basic

/-!
# Exponential Functionals of Drifted Brownian Motion: Pathwise Theory, Scaling, and Positive Moments

This module develops pathwise regularity, two-sided extremal bounds, diffusive scaling, closed-form
first and second moments, variance, exponential moment growth, and all-order real moment finiteness
for Yor's exponential functional of drifted Brownian motion in Lean with standard axioms:

`expBrownianFunctional μ B t ω = ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * (B s.toNNReal ω + μ * s))`

built directly on `IsPreBrownianReal` / `IsBrownianReal` and `geometricBrownianMotion`.

## Main declarations

* `ProbabilityTheory.expBrownianFunctional`,
  `ProbabilityTheory.expBrownianFunctional_eq_integral_geometricBrownianMotion`.
* `ProbabilityTheory.expBrownianFunctional_nonneg`, `ProbabilityTheory.expBrownianFunctional_pos`,
  `ProbabilityTheory.strictMono_expBrownianFunctional`,
  `ProbabilityTheory.continuous_expBrownianFunctional`,
  `ProbabilityTheory.hasDerivWithinAt_expBrownianFunctional`,
  `ProbabilityTheory.contDiffOn_one_expBrownianFunctional`,
  `ProbabilityTheory.hasDerivAt_expBrownianFunctional`,
  `ProbabilityTheory.mul_exp_two_mul_sInf_le_expBrownianFunctional`,
  `ProbabilityTheory.expBrownianFunctional_le_mul_exp_two_mul_sSup`.
* `ProbabilityTheory.IsPreBrownianReal.scale`, `ProbabilityTheory.IsBrownianReal.scale`,
  `ProbabilityTheory.IsBrownianReal.inv_scale`, `ProbabilityTheory.IsBrownianReal.neg_scale`,
  `ProbabilityTheory.integral_exp_two_mul_eq_expBrownianFunctional`,
  `ProbabilityTheory.integral_exp_neg_two_mul_eq_expBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.aemeasurable_expBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.ae_pos_expBrownianFunctional`.
* `ProbabilityTheory.IsBrownianReal.integrable_expBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.integral_expBrownianFunctional_of_ne_neg_one`,
  `ProbabilityTheory.IsBrownianReal.integral_expBrownianFunctional_neg_one`,
  `ProbabilityTheory.IsBrownianReal.integral_expBrownianFunctional_zero_drift`,
  `ProbabilityTheory.IsBrownianReal.integral_sq_expBrownianFunctional_zero_drift`,
  `ProbabilityTheory.IsBrownianReal.variance_expBrownianFunctional_zero_drift`,
  `ProbabilityTheory.IsBrownianReal.tendsto_sqrt_mul_integral_sq_expBrownianFunctional_atTop`,
  `ProbabilityTheory.IsBrownianReal.integrable_rpow_expBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.memLp_expBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.integral_rpow_expBrownianFunctional_pos`.

## References

* Jared C. Bronski, Lingyun Ding, Richard M. McLaughlin, *Correlation function of a random
  scalar field evolving with a rapidly fluctuating Gaussian process*, arXiv:2202.11223 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Nat

namespace ProbabilityTheory

/-! ### Core carrier and geometric Brownian motion bridge -/

section Definition

variable {Ω : Type*}

/-- Yor's **exponential functional** of a real-valued process `B : ℝ≥0 → Ω → ℝ` with drift `μ : ℝ`,
defined pathwise by
`expBrownianFunctional μ B t ω = ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * (B s.toNNReal ω + μ * s))`.
-/
def expBrownianFunctional (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * (B s.toNNReal ω + μ * s))

theorem expBrownianFunctional_def (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    expBrownianFunctional μ B = fun (t : ℝ≥0) ω ↦
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * (B s.toNNReal ω + μ * s)) := rfl

@[grind =]
theorem expBrownianFunctional_apply (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    expBrownianFunctional μ B t ω =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * (B s.toNNReal ω + μ * s)) := rfl

@[simp, grind =]
theorem expBrownianFunctional_zero (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    expBrownianFunctional μ B 0 ω = 0 := by simp [expBrownianFunctional]

/-- **Bridge to geometric Brownian motion**: `expBrownianFunctional μ B t ω` is the pathwise time
integral on `[0, t]` of `TauCeti.Probability.geometricBrownianMotion 1 (2 * μ + 2) 2 B`. -/
theorem expBrownianFunctional_eq_integral_geometricBrownianMotion (μ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    expBrownianFunctional μ B t ω =
      ∫ s in (0 : ℝ)..(t : ℝ),
        TauCeti.Probability.geometricBrownianMotion 1 (2 * μ + 2) 2 B s.toNNReal ω := by
  rw [expBrownianFunctional_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
  rw [TauCeti.Probability.geometricBrownianMotion_def, one_mul, Real.coe_toNNReal s hs.1]
  congr 1; ring

end Definition

/-! ### Pathwise regularity, positivity, monotonicity, and deterministic scaling -/

section Pathwise

variable {Ω : Type*}

private lemma continuous_exp_drift {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (μ : ℝ) (hcont : Continuous (B · ω)) :
    Continuous (fun s : ℝ ↦ Real.exp (2 * (B s.toNNReal ω + μ * s))) :=
  Real.continuous_exp.comp (continuous_const.mul
    ((hcont.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)))

private lemma integral_pos_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < f s) :
    0 < ∫ s in a..b, f s := by
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf
  have hle : ∫ _ in a..b, f s₀ ≤ ∫ s in a..b, f s :=
    intervalIntegral.integral_mono_on hab.le (continuous_const.intervalIntegrable a b)
      (hf.intervalIntegrable_of_Icc hab.le) hs₀_min
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) (hpos s₀ hs₀_mem)) hle

/-- Yor's exponential functional is unconditionally nonnegative. -/
theorem expBrownianFunctional_nonneg (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ expBrownianFunctional μ B t ω :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun _ _ ↦ (Real.exp_pos _).le

/-- If `s ↦ B s ω` is continuous and `0 < t`, then `0 < expBrownianFunctional μ B t ω`. -/
theorem expBrownianFunctional_pos {μ : ℝ} {B : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (ht : 0 < t) (hcont : Continuous (B · ω)) :
    0 < expBrownianFunctional μ B t ω :=
  integral_pos_of_continuousOn (NNReal.coe_pos.mpr ht) (continuous_exp_drift μ hcont).continuousOn
    fun _ _ ↦ Real.exp_pos _

/-- If `s ↦ B s ω` is continuous, then `t ↦ expBrownianFunctional μ B t ω` is strictly increasing
on `ℝ≥0`. -/
theorem strictMono_expBrownianFunctional {μ : ℝ} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) :
    StrictMono (fun t : ℝ≥0 ↦ expBrownianFunctional μ B t ω) := by
  intro t₁ t₂ ht
  have hg := continuous_exp_drift μ hcont
  have hsplit : expBrownianFunctional μ B t₂ ω = expBrownianFunctional μ B t₁ ω +
      ∫ s in (t₁ : ℝ)..(t₂ : ℝ), Real.exp (2 * (B s.toNNReal ω + μ * s)) := by
    simpa [expBrownianFunctional_apply] using
      (intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 t₁) (hg.intervalIntegrable t₁ t₂)).symm
  linarith [integral_pos_of_continuousOn (NNReal.coe_lt_coe.mpr ht) hg.continuousOn
    fun _ _ ↦ Real.exp_pos _]

/-- If `s ↦ B s ω` is continuous, then `t ↦ expBrownianFunctional μ B t ω` is continuous on
`ℝ≥0`. -/
theorem continuous_expBrownianFunctional {μ : ℝ} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) :
    Continuous (fun t : ℝ≥0 ↦ expBrownianFunctional μ B t ω) :=
  (intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_exp_drift μ hcont).intervalIntegrable a b) 0).comp NNReal.continuous_coe

/-- If `s ↦ B s ω` is continuous, then `u ↦ expBrownianFunctional μ B u.toNNReal ω` has derivative
`Real.exp (2 * (B t ω + μ * t))` within `[0, ∞)` at every `t : ℝ≥0`. -/
theorem hasDerivWithinAt_expBrownianFunctional {μ : ℝ} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (t : ℝ≥0) :
    HasDerivWithinAt (fun u : ℝ ↦ expBrownianFunctional μ B u.toNNReal ω)
      (Real.exp (2 * (B t ω + μ * (t : ℝ)))) (Ici (0 : ℝ)) (t : ℝ) := by
  have hg := continuous_exp_drift μ hcont
  have hfc := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  simp only [Real.toNNReal_coe] at hfc
  exact (hfc.hasDerivWithinAt (s := Ici (0 : ℝ))).congr
    (fun u hu ↦ by simp [expBrownianFunctional_apply, Real.coe_toNNReal u hu])
    (by simp [expBrownianFunctional_apply])

/-- If `s ↦ B s ω` is continuous, then `u ↦ expBrownianFunctional μ B u.toNNReal ω` is `C¹` on
`[0, ∞)`. -/
theorem contDiffOn_one_expBrownianFunctional {μ : ℝ} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) :
    ContDiffOn ℝ 1 (fun u : ℝ ↦ expBrownianFunctional μ B u.toNNReal ω) (Ici (0 : ℝ)) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * (B s.toNNReal ω + μ * s))
  have hg : Continuous g := continuous_exp_drift μ hcont
  have hfc : ContDiff ℝ 1 (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g s) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun r ↦ (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).differentiableAt, ?_⟩
    have hderiv : deriv (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g s) = g :=
      funext fun r ↦ (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).deriv
    rwa [hderiv]
  exact hfc.contDiffOn.congr fun u hu ↦ by
    simp [expBrownianFunctional_apply, g, Real.coe_toNNReal u hu]

/-- If `s ↦ B s ω` is continuous and `0 < t`, then `u ↦ expBrownianFunctional μ B u.toNNReal ω` has
two-sided derivative `Real.exp (2 * (B t ω + μ * t))` at `(t : ℝ)`. -/
theorem hasDerivAt_expBrownianFunctional {μ : ℝ} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) {t : ℝ≥0} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ expBrownianFunctional μ B u.toNNReal ω)
      (Real.exp (2 * (B t ω + μ * (t : ℝ)))) (t : ℝ) :=
  (hasDerivWithinAt_expBrownianFunctional hcont t).hasDerivAt
    (Ici_mem_nhds (NNReal.coe_pos.mpr ht))

/-- **Pathwise extremal lower bound**: if `s ↦ B s ω` is continuous, then
`t * exp(2 * sInf_{0 ≤ s ≤ t} (B_s + μ s)) ≤ expBrownianFunctional μ B t ω`. -/
theorem mul_exp_two_mul_sInf_le_expBrownianFunctional (μ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (t : ℝ≥0) {ω : Ω} (hcont : Continuous (B · ω)) :
    (t : ℝ) * Real.exp (2 * sInf ((fun s : ℝ ↦ B s.toNNReal ω + μ * s) '' Icc 0 (t : ℝ))) ≤
      expBrownianFunctional μ B t ω := by
  let h : ℝ → ℝ := fun s ↦ B s.toNNReal ω + μ * s
  have hh : Continuous h :=
    (hcont.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)
  have hbdd : BddBelow (h '' Icc 0 (t : ℝ)) :=
    (isCompact_Icc.image hh).bddBelow
  have hle : ∫ _ in (0 : ℝ)..(t : ℝ), Real.exp (2 * sInf (h '' Icc 0 (t : ℝ))) ≤
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * h s) :=
    intervalIntegral.integral_mono_on (NNReal.coe_nonneg t)
      (continuous_const.intervalIntegrable 0 t)
      ((continuous_exp_drift μ hcont).intervalIntegrable 0 t)
      fun s hs ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨s, hs, rfl⟩) zero_le_two)
  simpa [expBrownianFunctional_apply, h] using hle

/-- **Pathwise extremal upper bound**: if `s ↦ B s ω` is continuous, then
`expBrownianFunctional μ B t ω ≤ t * exp(2 * sSup_{0 ≤ s ≤ t} (B_s + μ s))`. -/
theorem expBrownianFunctional_le_mul_exp_two_mul_sSup (μ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (t : ℝ≥0) {ω : Ω} (hcont : Continuous (B · ω)) :
    expBrownianFunctional μ B t ω ≤
      (t : ℝ) * Real.exp (2 * sSup ((fun s : ℝ ↦ B s.toNNReal ω + μ * s) '' Icc 0 (t : ℝ))) := by
  let h : ℝ → ℝ := fun s ↦ B s.toNNReal ω + μ * s
  have hh : Continuous h :=
    (hcont.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)
  have hbdd : BddAbove (h '' Icc 0 (t : ℝ)) :=
    (isCompact_Icc.image hh).bddAbove
  have hle : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * h s) ≤
      ∫ _ in (0 : ℝ)..(t : ℝ), Real.exp (2 * sSup (h '' Icc 0 (t : ℝ))) :=
    intervalIntegral.integral_mono_on (NNReal.coe_nonneg t)
      ((continuous_exp_drift μ hcont).intervalIntegrable 0 t)
      (continuous_const.intervalIntegrable 0 t)
      fun s hs ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, hs, rfl⟩) zero_le_two)
  simpa [expBrownianFunctional_apply, h] using hle

/-- **Pathwise deterministic scaling identity**: for every nonzero real `c ≠ 0` and drift `ν : ℝ`,
changing variables via `u = c² s` expresses `∫₀ᵗ exp(2 (c B_s + ν s)) ds` as `c⁻²` times
`expBrownianFunctional (ν / c²) B̃ ((c²).toNNReal * t)` for `B̃ u ω = c * B ((c⁻²).toNNReal * u) ω`.
-/
theorem integral_exp_two_mul_eq_expBrownianFunctional {c : ℝ} (hc : c ≠ 0) (ν : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * (c * B s.toNNReal ω + ν * s))) =
      c⁻¹ ^ 2 * expBrownianFunctional (ν / c ^ 2)
        (fun u ω' ↦ c * B ((c⁻¹ ^ 2).toNNReal * u) ω')
        ((c ^ 2).toNNReal * t) ω := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  let f : ℝ → ℝ := fun u ↦
    Real.exp (2 * (c * B ((c⁻¹ ^ 2).toNNReal * u.toNNReal) ω + (ν / c ^ 2) * u))
  have hcongr : (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * (c * B s.toNNReal ω + ν * s))) =
      ∫ s in (0 : ℝ)..(t : ℝ), f (c ^ 2 * s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs; dsimp only [f]
    have htime : (c⁻¹ ^ 2).toNNReal * (c ^ 2 * s).toNNReal = s.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
        Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) hs.1), Real.coe_toNNReal _ hs.1]
      field_simp [hc]
    have hdrift : (ν / c ^ 2) * (c ^ 2 * s) = ν * s := by field_simp [hc2]
    rw [htime, hdrift]
  have htop : c ^ 2 * (t : ℝ) = (((c ^ 2).toNNReal * t : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg c)]
  rw [hcongr, intervalIntegral.integral_comp_mul_left f hc2, smul_eq_mul, mul_zero,
    ← inv_pow c 2, htop]
  rfl

/-- **Zero-drift negative-exponent scaling identity**: for every `g ≠ 0`,
`∫₀ᵗ exp(-2 g B_s) ds = g⁻² * expBrownianFunctional 0 B̃ ((g²).toNNReal * t)` where
`B̃ u ω = -g * B ((g⁻²).toNNReal * u) ω`. -/
theorem integral_exp_neg_two_mul_eq_expBrownianFunctional {g : ℝ} (hg : g ≠ 0)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-2 * g * B s.toNNReal ω)) =
      g⁻¹ ^ 2 * expBrownianFunctional 0
        (fun u ω' ↦ -g * B ((g⁻¹ ^ 2).toNNReal * u) ω')
        ((g ^ 2).toNNReal * t) ω := by
  have h := integral_exp_two_mul_eq_expBrownianFunctional (neg_ne_zero.mpr hg) 0 B t ω
  have hlhs : (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-2 * g * B s.toNNReal ω)) =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * ((-g) * B s.toNNReal ω + 0 * s)) :=
    intervalIntegral.integral_congr fun s _ ↦ by congr 1; ring
  have hinv_sq : (-g)⁻¹ ^ 2 = g⁻¹ ^ 2 := by ring
  have hsq : (-g) ^ 2 = g ^ 2 := by ring
  rw [hlhs, h, zero_div, hinv_sq, hsq]

end Pathwise

/-! ### Brownian scaling invariance and measurability -/

section BrownianScalingAndMeasurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Real diffusive scaling of pre-Brownian motion**: for any `c ≠ 0` (positive or negative),
`u ↦ c * B ((c⁻²).toNNReal * u)` is a pre-Brownian motion under `P`. -/
theorem IsPreBrownianReal.scale (hB : IsPreBrownianReal B P) {c : ℝ} (hc : c ≠ 0) :
    IsPreBrownianReal (fun u ω ↦ c * B ((c⁻¹ ^ 2).toNNReal * u) ω) P := by
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun _ ↦ ?_) (fun s t hst ↦ ?_)
  · exact (hB.isGaussianProcess.comp_right ((c⁻¹ ^ 2).toNNReal * ·)).smul (fun _ ↦ c)
  · rw [integral_const_mul, hB.integral_eval, mul_zero]
  · have hle : (c⁻¹ ^ 2).toNNReal * s ≤ (c⁻¹ ^ 2).toNNReal * t := mul_le_mul_right hst _
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval,
      min_eq_left hle, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
    field_simp [hc]

/-- **Reciprocal real diffusive scaling of pre-Brownian motion**: for any `c ≠ 0`,
`u ↦ c⁻¹ * B ((c²).toNNReal * u)` is a pre-Brownian motion under `P`. -/
theorem IsPreBrownianReal.inv_scale (hB : IsPreBrownianReal B P) {c : ℝ} (hc : c ≠ 0) :
    IsPreBrownianReal (fun u ω ↦ c⁻¹ * B ((c ^ 2).toNNReal * u) ω) P := by
  simpa only [inv_inv] using hB.scale (inv_ne_zero hc)

/-- **Real diffusive scaling of Brownian motion**: for any `c ≠ 0` (positive or negative),
`u ↦ c * B ((c⁻²).toNNReal * u)` is a Brownian motion under `P`. -/
theorem IsBrownianReal.scale (hB : IsBrownianReal B P) {c : ℝ} (hc : c ≠ 0) :
    IsBrownianReal (fun u ω ↦ c * B ((c⁻¹ ^ 2).toNNReal * u) ω) P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.scale hc
  cont := by filter_upwards [hB.cont] with ω h; fun_prop

/-- **Reciprocal real diffusive scaling of Brownian motion**: for any `c ≠ 0`,
`u ↦ c⁻¹ * B ((c²).toNNReal * u)` is a Brownian motion under `P`. -/
theorem IsBrownianReal.inv_scale (hB : IsBrownianReal B P) {c : ℝ} (hc : c ≠ 0) :
    IsBrownianReal (fun u ω ↦ c⁻¹ * B ((c ^ 2).toNNReal * u) ω) P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.inv_scale hc
  cont := by filter_upwards [hB.cont] with ω h; fun_prop

/-- **Sign-flipped real diffusive scaling of Brownian motion**: for any `g ≠ 0`,
`u ↦ -g * B ((g⁻²).toNNReal * u)` is a Brownian motion under `P`. -/
theorem IsBrownianReal.neg_scale (hB : IsBrownianReal B P) {g : ℝ} (hg : g ≠ 0) :
    IsBrownianReal (fun u ω ↦ -g * B ((g⁻¹ ^ 2).toNNReal * u) ω) P := by
  have hinv : (-g)⁻¹ ^ 2 = g⁻¹ ^ 2 := by ring
  simpa only [hinv] using hB.scale (neg_ne_zero.mpr hg)

private lemma grid_subinterval_mem {t δ : ℝ} (ht : 0 ≤ t) {n : ℕ}
    (hstep_lt : t / ((n : ℝ) + 1) < δ) {i : ℕ} (hi : i < n + 1) {s : ℝ}
    (hs : s ∈ Icc ((i : ℝ) * t / ((n : ℝ) + 1)) (((i + 1 : ℕ) : ℝ) * t / ((n : ℝ) + 1))) :
    (i : ℝ) * t / ((n : ℝ) + 1) ∈ Icc 0 t ∧ s ∈ Icc 0 t ∧
      dist ((i : ℝ) * t / ((n : ℝ) + 1)) s < δ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hai : (i : ℝ) * t / ((n : ℝ) + 1) ∈ Icc 0 t := ⟨by positivity, by
    rw [div_le_iff₀ hn1]; have : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hi.le
    nlinarith⟩
  have hstep : ((i + 1 : ℕ) : ℝ) * t / ((n : ℝ) + 1) - (i : ℝ) * t / ((n : ℝ) + 1) =
      t / ((n : ℝ) + 1) := by push_cast; ring
  refine ⟨hai, ⟨hai.1.trans hs.1, hs.2.trans ?_⟩, ?_⟩
  · rw [div_le_iff₀ hn1]; have : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hi
    nlinarith
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1)]
    linarith [sub_le_sub_right hs.2 ((i : ℝ) * t / ((n : ℝ) + 1)), hstep, hstep_lt]

private lemma tendsto_leftRiemannSum_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1),
        ((t : ℝ) / ((n : ℝ) + 1)) * f ((i : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), f s)) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · simp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
  rw [Metric.tendsto_atTop]; intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) t) hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (t : ℝ))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a (i : ℕ) : ℝ := (i : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a (n + 1) = (t : ℝ) := by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp
  have hstep (i : ℕ) : a (i + 1) - a i = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hn1]
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ s in (0 : ℝ)..(t : ℝ), f s =
      ∑ i ∈ Finset.range (n + 1), ∫ s in a i..a (i + 1), f s := by
    rw [← ha0, ← haN]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      fun i _ ↦ hf.intervalIntegrable (a i) (a (i + 1))).symm
  have hsum_int : ∑ i ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * f (a i) =
      ∑ i ∈ Finset.range (n + 1), ∫ _ in a i..a (i + 1), f (a i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul, hstep i]
  rw [Real.dist_eq, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      |(∫ _ in a i..a (i + 1), f (a i)) - ∫ s in a i..a (i + 1), f s| ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hle_ai : a i ≤ a (i + 1) := by linarith [hstep i, div_nonneg htR.le hn1.le]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a i) (b := a (i + 1))
      (f := fun s ↦ f (a i) - f s) (C := ε / (2 * (t : ℝ))) (fun s hs ↦ by
        rw [uIoc_of_le hle_ai] at hs
        have hinfo := grid_subinterval_mem htR.le hstep_lt (Finset.mem_range.mp hi) ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hδ (a i) hinfo.1 s hinfo.2.1 hinfo.2.2).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_ai), hstep i] at hnorm; linarith
  calc
    |∑ i ∈ Finset.range (n + 1),
        ((∫ _ in a i..a (i + 1), f (a i)) - ∫ s in a i..a (i + 1), f s)|
        ≤ ∑ _i ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)
    _ = ε / 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    _ < ε := half_lt_self hε

private def expRiemannApprox (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    ((t : ℝ) / ((n : ℝ) + 1)) *
      TauCeti.Probability.geometricBrownianMotion 1 (2 * μ + 2) 2 B
        ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω

private lemma expRiemannApprox_nonneg (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    0 ≤ expRiemannApprox μ B t n ω :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (TauCeti.Probability.geometricBrownianMotion_pos zero_lt_one _ _ _ _ _).le

private lemma tendsto_expRiemannApprox_of_continuous {μ : ℝ} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (t : ℝ≥0) :
    Tendsto (fun n ↦ expRiemannApprox μ B t n ω) atTop (𝓝 (expBrownianFunctional μ B t ω)) := by
  rw [expBrownianFunctional_eq_integral_geometricBrownianMotion]
  let f : ℝ → ℝ := fun s ↦
    TauCeti.Probability.geometricBrownianMotion 1 (2 * μ + 2) 2 B s.toNNReal ω
  have hf : Continuous f := by
    simp_rw [f, TauCeti.Probability.geometricBrownianMotion_def]
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (NNReal.continuous_coe.comp continuous_real_toNNReal)).add
        (continuous_const.mul (hcont.comp continuous_real_toNNReal))))
  refine (tendsto_leftRiemannSum_of_continuous hf t).congr fun n ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f, expRiemannApprox]; congr 2
  apply NNReal.eq; rw [Real.coe_toNNReal _ (by positivity)]; simp

private lemma aemeasurable_expRiemannApprox (hB : IsPreBrownianReal B P) (μ : ℝ) (t : ℝ≥0)
    (n : ℕ) : AEMeasurable (expRiemannApprox μ B t n) P :=
  Finset.aemeasurable_fun_sum (Finset.range (n + 1)) fun i _ ↦
    (hB.integrable_geometricBrownianMotion 1 (2 * μ + 2) 2
      ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1))).aestronglyMeasurable.aemeasurable.const_mul _

/-- For any Brownian motion `B` under `P`, `expBrownianFunctional μ B t` is `P`-almost-everywhere
measurable (requiring no joint measurability of `(s, ω) ↦ B s ω`). -/
theorem IsBrownianReal.aemeasurable_expBrownianFunctional (hB : IsBrownianReal B P) (μ : ℝ)
    (t : ℝ≥0) : AEMeasurable (expBrownianFunctional μ B t) P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n ↦ aemeasurable_expRiemannApprox hB.toIsPreBrownianReal μ t n) ?_
  filter_upwards [hB.cont] with ω hcont using tendsto_expRiemannApprox_of_continuous hcont t

/-- For any Brownian motion `B` under `P` and `0 < t`, `expBrownianFunctional μ B t` is almost
surely strictly positive. -/
theorem IsBrownianReal.ae_pos_expBrownianFunctional (hB : IsBrownianReal B P) (μ : ℝ)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, 0 < expBrownianFunctional μ B t ω := by
  filter_upwards [hB.cont] with ω hcont using expBrownianFunctional_pos ht hcont

end BrownianScalingAndMeasurability

/-! ### Closed-form positive moments, all-order moment finiteness, and exponential growth -/

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma integral_eq_of_tendsto_ae_of_sq_bdd [IsProbabilityMeasure P]
    {X_seq : ℕ → Ω → ℝ} {X : Ω → ℝ} {L M : ℝ}
    (hmeas : ∀ n, AEMeasurable (X_seq n) P) (hnonneg : ∀ n ω, 0 ≤ X_seq n ω)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X_seq n ω) atTop (𝓝 (X ω)))
    (hsq_int : ∀ n, Integrable (fun ω ↦ (X_seq n ω) ^ 2) P)
    (hsq_bdd : ∀ n, ∫ ω, (X_seq n ω) ^ 2 ∂P ≤ M)
    (hlim : Tendsto (fun n ↦ ∫ ω, X_seq n ω ∂P) atTop (𝓝 L)) :
    Integrable X P ∧ ∫ ω, X ω ∂P = L := by
  have hX_meas : AEMeasurable X P := aemeasurable_of_tendsto_metrizable_ae atTop hmeas htend
  have hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω := by
    filter_upwards [htend] with ω hω using ge_of_tendsto' hω fun n ↦ hnonneg n ω
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ 2) ∂P ≤ ENNReal.ofReal (max M 0) := by
    have hae : ∀ᵐ ω ∂P, ENNReal.ofReal ((X ω) ^ 2) ≤
        liminf (fun n ↦ ENNReal.ofReal ((X_seq n ω) ^ 2)) atTop := by
      filter_upwards [htend] with ω hω
      have hc : Continuous (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      exact le_of_eq (((hc.tendsto (X ω)).comp hω).liminf_eq.symm)
    refine (lintegral_mono_ae hae).trans ((lintegral_liminf_le' fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable ((hmeas n).pow_const 2)).trans ?_)
    refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun n ↦ ?_))
    dsimp only [Function.comp_def]
    rw [← ofReal_integral_eq_lintegral_ofReal (hsq_int n)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((hsq_bdd n).trans (le_max_left M 0))
  have hX_sq_int : Integrable (fun ω ↦ (X ω) ^ 2) P := by
    refine ⟨(hX_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    have heq : (fun ω ↦ ‖(X ω) ^ 2‖ₑ) = fun ω ↦ ENNReal.ofReal ((X ω) ^ 2) :=
      funext fun ω ↦ Real.eNorm_of_nonneg (sq_nonneg _)
    rw [HasFiniteIntegral, heq]; exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have h_one_add_sq {Y : Ω → ℝ} (hYm : AEMeasurable Y P) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) P) :
      Integrable Y P :=
    ((integrable_const (1 : ℝ)).add hY2).mono' hYm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]; nlinarith [sq_abs (Y ω), abs_nonneg (Y ω)])
  have hX_int : Integrable X P := h_one_add_sq hX_meas hX_sq_int
  refine ⟨hX_int, eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let K : ℝ := 4 * M' / ε
  have hK_pos : 0 < K := by positivity
  have htail {Y : Ω → ℝ} (hYi : Integrable Y P) (hYnn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
      (hY2i : Integrable (fun ω ↦ (Y ω) ^ 2) P) (hY2b : ∫ ω, (Y ω) ^ 2 ∂P ≤ M') :
      |∫ ω, Y ω ∂P - ∫ ω, min (Y ω) K ∂P| ≤ ε / 4 := by
    have hmin_i : Integrable (fun ω ↦ min (Y ω) K) P := by
      refine (integrable_const K).mono'
        (hYi.aestronglyMeasurable.aemeasurable.min aemeasurable_const).aestronglyMeasurable ?_
      filter_upwards [hYnn] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hω hK_pos.le)]; exact min_le_right _ _
    have hineq : ∀ᵐ ω ∂P, 0 ≤ Y ω - min (Y ω) K ∧ Y ω - min (Y ω) K ≤ (Y ω) ^ 2 / K := by
      filter_upwards [hYnn] with ω hx
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      rcases le_or_gt (Y ω) K with hxK | hKx
      · rw [min_eq_left hxK, sub_self]; positivity
      · rw [min_eq_right hKx.le, le_div_iff₀ hK_pos]; nlinarith
    rw [← integral_sub hYi hmin_i, abs_of_nonneg (integral_nonneg_of_ae (hineq.mono fun _ h ↦ h.1))]
    calc
      ∫ ω, (Y ω - min (Y ω) K) ∂P ≤ ∫ ω, (Y ω) ^ 2 / K ∂P :=
        integral_mono_ae (hYi.sub hmin_i) (hY2i.div_const K) (hineq.mono fun _ h ↦ h.2)
      _ = (∫ ω, (Y ω) ^ 2 ∂P) / K := integral_div K _
      _ ≤ M' / K := div_le_div_of_nonneg_right hY2b hK_pos.le
      _ = ε / 4 := by dsimp [K]; field_simp
  have hX_sq_le : ∫ ω, (X ω) ^ 2 ∂P ≤ M' := by
    have h1 : ∫ ω, (X ω) ^ 2 ∂P ≤ max M 0 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (le_max_right M 0),
        ofReal_integral_eq_lintegral_ofReal hX_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact hfatou
    exact h1.trans (max_le_max_left _ zero_le_one)
  have hmin_lim : Tendsto (fun n ↦ ∫ ω, min (X_seq n ω) K ∂P) atTop
      (𝓝 (∫ ω, min (X ω) K ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun n ↦ ((hmeas n).min aemeasurable_const).aestronglyMeasurable) (integrable_const K)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnonneg n ω) hK_pos.le)]
        exact min_le_right _ _) ?_
    filter_upwards [htend] with ω hω using hω.min tendsto_const_nhds
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hmin_lim (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity)
  let N := max N₁ N₂
  have h1 := (hN₁ N (le_max_left _ _)).le
  have h2 := (hN₂ N (le_max_right _ _)).le
  have h3 := htail hX_int hX_nonneg hX_sq_int hX_sq_le
  have h4 := htail (h_one_add_sq (hmeas N) (hsq_int N)) (Eventually.of_forall (hnonneg N))
    (hsq_int N) ((hsq_bdd N).trans (le_max_left M 1))
  rw [Real.dist_eq] at h1 h2 ⊢
  linarith [abs_sub_le (∫ ω, X ω ∂P) (∫ ω, min (X ω) K ∂P) L,
    abs_sub_le (∫ ω, min (X ω) K ∂P) (∫ ω, min (X_seq N ω) K ∂P) L,
    abs_sub_le (∫ ω, min (X_seq N ω) K ∂P) (∫ ω, X_seq N ω ∂P) L,
    abs_sub_comm (∫ ω, min (X_seq N ω) K ∂P) (∫ ω, min (X ω) K ∂P),
    abs_sub_comm (∫ ω, min (X_seq N ω) K ∂P) (∫ ω, X_seq N ω ∂P)]

private lemma pow_two_pow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (m : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ m) ≤ (s.card : ℝ) ^ (2 ^ m - 1) * ∑ i ∈ s, (f i) ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcs (g : ι → ℝ) : (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) g
    have h1 : (∑ i ∈ s, f i) ^ (2 ^ (m + 1)) = ((∑ i ∈ s, f i) ^ (2 ^ m)) ^ 2 := by
      rw [pow_succ, pow_mul]
    have h2 := pow_le_pow_left₀ (pow_nonneg (Finset.sum_nonneg hf) _) ih 2
    rw [mul_pow] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (hcs _) (sq_nonneg _))
    have hpow : ((s.card : ℝ) ^ (2 ^ m - 1)) ^ 2 * (s.card : ℝ) =
        (s.card : ℝ) ^ (2 ^ (m + 1) - 1) := by
      rw [← pow_mul, ← pow_succ]; congr 1
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    rw [h1]; refine h3.trans_eq ?_
    rw [← mul_assoc, hpow]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_succ]

private lemma integral_pow_two_pow_expRiemannApprox_le (hB : IsPreBrownianReal B P) (μ : ℝ)
    (t : ℝ≥0) (n : ℕ) {m : ℕ} :
    Integrable (fun ω ↦ (expRiemannApprox μ B t n ω) ^ (2 ^ m)) P ∧
      ∫ ω, (expRiemannApprox μ B t n ω) ^ (2 ^ m) ∂P ≤
        (t : ℝ) ^ (2 ^ m) *
          Real.exp (|((2 ^ m : ℕ) : ℝ) * (2 * μ + 2) +
            ((2 ^ m : ℕ) : ℝ) * (((2 ^ m : ℕ) : ℝ) - 1) * 2 ^ 2 / 2| * (t : ℝ)) := by
  let k : ℕ := 2 ^ m
  have hk_pos : 1 ≤ k := Nat.one_le_two_pow
  let grid (i : ℕ) : ℝ≥0 := (i : ℝ≥0) * t / ((n : ℝ≥0) + 1)
  have hpt (ω : Ω) : (expRiemannApprox μ B t n ω) ^ k ≤
      ((t : ℝ) ^ k / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1),
        (TauCeti.Probability.geometricBrownianMotion 1 (2 * μ + 2) 2 B (grid i) ω) ^ (k : ℝ) := by
    dsimp only [expRiemannApprox, grid]
    rw [← Finset.mul_sum, mul_pow]
    have hcs := pow_two_pow_sum_le (Finset.range (n + 1))
      (fun i ↦ TauCeti.Probability.geometricBrownianMotion 1 (2 * μ + 2) 2 B (grid i) ω)
      (fun _ _ ↦ (TauCeti.Probability.geometricBrownianMotion_pos zero_lt_one _ _ _ _ _).le) m
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
    have h1 := mul_le_mul_of_nonneg_left hcs
      (pow_nonneg (by positivity : 0 ≤ (t : ℝ) / ((n : ℝ) + 1)) k)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hcoef : ((t : ℝ) / ((n : ℝ) + 1)) ^ k * ((n : ℝ) + 1) ^ (k - 1) =
        (t : ℝ) ^ k / ((n : ℝ) + 1) := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero k hn1) hn1, mul_assoc,
        ← pow_succ, Nat.sub_add_cancel hk_pos]
    change ((t : ℝ) / ((n : ℝ) + 1)) ^ k * _ ≤
      ((t : ℝ) / ((n : ℝ) + 1)) ^ k * (((n : ℝ) + 1) ^ (k - 1) * _) at h1
    rw [← mul_assoc, hcoef] at h1
    exact h1.trans_eq (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ k).symm))
  have hrhs_int : Integrable (fun ω ↦ ((t : ℝ) ^ k / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1),
      (TauCeti.Probability.geometricBrownianMotion 1 (2 * μ + 2) 2 B (grid i) ω) ^ (k : ℝ)) P :=
    (integrable_finsetSum _ fun i _ ↦
      hB.integrable_rpow_geometricBrownianMotion 1 (2 * μ + 2) 2 (k : ℝ) (grid i)).const_mul _
  have hint : Integrable (fun ω ↦ (expRiemannApprox μ B t n ω) ^ k) P :=
    hrhs_int.mono' ((aemeasurable_expRiemannApprox hB μ t n).pow_const k).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (expRiemannApprox_nonneg μ B t n ω) k)]; exact hpt ω)
  refine ⟨hint, (integral_mono hint hrhs_int hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    hB.integrable_rpow_geometricBrownianMotion 1 (2 * μ + 2) 2 (k : ℝ) (grid i)]
  let E_bd : ℝ := Real.exp
    (|(k : ℝ) * (2 * μ + 2) + (k : ℝ) * ((k : ℝ) - 1) * 2 ^ 2 / 2| * (t : ℝ))
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      (∫ ω, TauCeti.Probability.geometricBrownianMotion 1 (2 * μ + 2) 2 B (grid i) ω ^ (k : ℝ)
        ∂P) ≤ E_bd := by
    rw [hB.integral_rpow_geometricBrownianMotion, Real.one_rpow, one_mul]
    have hgi_le : (grid i : ℝ) ≤ t := by
      dsimp [grid]; push_cast
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.mp hi).le
      nlinarith [NNReal.coe_nonneg t]
    exact Real.exp_le_exp.mpr (mul_le_mul (le_abs_self _) hgi_le (NNReal.coe_nonneg _)
      (abs_nonneg _))
  calc
    ((t : ℝ) ^ k / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1),
        ∫ ω, TauCeti.Probability.geometricBrownianMotion 1 (2 * μ + 2) 2 B (grid i) ω ^ (k : ℝ) ∂P
        ≤ ((t : ℝ) ^ k / ((n : ℝ) + 1)) * ∑ _i ∈ Finset.range (n + 1), E_bd :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (t : ℝ) ^ k * E_bd := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn1]

private lemma integrable_expBrownianFunctional_and_integral (hB : IsBrownianReal B P) (μ : ℝ)
    (t : ℝ≥0) :
    Integrable (expBrownianFunctional μ B t) P ∧
      ∫ ω, expBrownianFunctional μ B t ω ∂P =
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((2 * μ + 2) * s) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  refine integral_eq_of_tendsto_ae_of_sq_bdd
    (fun n ↦ aemeasurable_expRiemannApprox hB.toIsPreBrownianReal μ t n)
    (fun n ω ↦ expRiemannApprox_nonneg μ B t n ω)
    (by filter_upwards [hB.cont] with ω hcont using tendsto_expRiemannApprox_of_continuous hcont t)
    (fun n ↦ (integral_pow_two_pow_expRiemannApprox_le hB.toIsPreBrownianReal μ t n (m := 1)).1)
    (fun n ↦ (integral_pow_two_pow_expRiemannApprox_le hB.toIsPreBrownianReal μ t n (m := 1)).2) ?_
  have hmean (n : ℕ) : (∫ ω, expRiemannApprox μ B t n ω ∂P) =
      ∑ i ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) *
        Real.exp ((2 * μ + 2) * ((i : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) := by
    dsimp only [expRiemannApprox]
    rw [integral_finsetSum _ fun i _ ↦
      (hB.toIsPreBrownianReal.integrable_geometricBrownianMotion 1 (2 * μ + 2) 2 _).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hB.toIsPreBrownianReal.integral_geometricBrownianMotion, one_mul]; simp
  simp_rw [hmean]; exact tendsto_leftRiemannSum_of_continuous (by fun_prop) t

/-- Yor's exponential functional `expBrownianFunctional μ B t` is `P`-integrable for all `μ : ℝ`
and `t : ℝ≥0`. -/
theorem IsBrownianReal.integrable_expBrownianFunctional (hB : IsBrownianReal B P) (μ : ℝ)
    (t : ℝ≥0) : Integrable (expBrownianFunctional μ B t) P :=
  (integrable_expBrownianFunctional_and_integral hB μ t).1

/-- **Closed-form first moment for `μ ≠ -1`**:
`E[expBrownianFunctional μ B t] = (exp((2μ + 2) t) - 1) / (2μ + 2)`. -/
theorem IsBrownianReal.integral_expBrownianFunctional_of_ne_neg_one (hB : IsBrownianReal B P)
    {μ : ℝ} (hμ : μ ≠ -1) (t : ℝ≥0) :
    ∫ ω, expBrownianFunctional μ B t ω ∂P =
      (Real.exp ((2 * μ + 2) * (t : ℝ)) - 1) / (2 * μ + 2) := by
  have hc : 2 * μ + 2 ≠ 0 := by intro h; apply hμ; linarith
  rw [(integrable_expBrownianFunctional_and_integral hB μ t).2,
    intervalIntegral.integral_comp_mul_left Real.exp hc, integral_exp, mul_zero, Real.exp_zero,
    smul_eq_mul, div_eq_inv_mul]

/-- **Closed-form first moment at critical drift `μ = -1`**:
`E[expBrownianFunctional (-1) B t] = t`. -/
theorem IsBrownianReal.integral_expBrownianFunctional_neg_one (hB : IsBrownianReal B P)
    (t : ℝ≥0) : ∫ ω, expBrownianFunctional (-1) B t ω ∂P = (t : ℝ) := by
  rw [(integrable_expBrownianFunctional_and_integral hB (-1) t).2]; simp

/-- **Closed-form first moment at zero drift**:
`E[expBrownianFunctional 0 B t] = (exp(2 t) - 1) / 2`. -/
theorem IsBrownianReal.integral_expBrownianFunctional_zero_drift (hB : IsBrownianReal B P)
    (t : ℝ≥0) :
    ∫ ω, expBrownianFunctional 0 B t ω ∂P = (Real.exp (2 * (t : ℝ)) - 1) / 2 := by
  simpa using hB.integral_expBrownianFunctional_of_ne_neg_one (by norm_num : (0 : ℝ) ≠ -1) t

private lemma integrable_and_integral_exp_two_add_two (hB : IsPreBrownianReal B P) (s u : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (2 * B s ω + 2 * B u ω)) P ∧
      ∫ ω, Real.exp (2 * B s ω + 2 * B u ω) ∂P =
        Real.exp (2 * (s : ℝ) + 4 * min (s : ℝ) (u : ℝ) + 2 * (u : ℝ)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let Z : Ω → ℝ := (2 : ℝ) • B s + (2 : ℝ) • B u
  have hZ_gauss : HasGaussianLaw Z P :=
    (hB.isGaussianProcess.smul (fun _ ↦ (2 : ℝ))).hasGaussianLaw_add
  have hms : MemLp (B s) 2 P := (hB.hasLaw_eval s).memLp (memLp_id_gaussianReal 2)
  have hmu : MemLp (B u) 2 P := (hB.hasLaw_eval u).memLp (memLp_id_gaussianReal 2)
  have hZ_mean : P[Z] = 0 := by
    simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((hB.integrable_eval s).const_mul 2) ((hB.integrable_eval u).const_mul 2),
      integral_const_mul, integral_const_mul, hB.integral_eval, hB.integral_eval]; ring
  have hZ_var : Var[Z; P] = 4 * (s : ℝ) + 8 * min (s : ℝ) (u : ℝ) + 4 * (u : ℝ) := by
    rw [← covariance_self hZ_gauss.aemeasurable]; dsimp [Z]
    rw [covariance_add_left (hms.const_smul 2) (hmu.const_smul 2)
        ((hms.const_smul 2).add (hmu.const_smul 2)),
      covariance_add_right (hms.const_smul 2) (hms.const_smul 2) (hmu.const_smul 2),
      covariance_add_right (hmu.const_smul 2) (hms.const_smul 2) (hmu.const_smul 2)]
    simp only [covariance_smul_left, covariance_smul_right, hB.covariance_eval, min_self,
      NNReal.coe_min]
    rw [min_comm (u : ℝ) (s : ℝ)]; ring
  have hlaw : HasLaw Z (gaussianReal 0 (Var[Z; P]).toNNReal) P := by
    refine ⟨hZ_gauss.aemeasurable, ?_⟩
    have h := hZ_gauss.isGaussian_map.eq_gaussianReal
    have hm : (P.map Z)[id] = 0 := by
      rw [integral_map hZ_gauss.aemeasurable measurable_id.aestronglyMeasurable]; exact hZ_mean
    have hv : Var[id; P.map Z] = Var[Z; P] := by
      rw [variance_map measurable_id.aemeasurable hZ_gauss.aemeasurable]; rfl
    rwa [hm, hv] at h
  have hmgf := mgf_gaussianReal hlaw 1
  have hint : Integrable (fun ω ↦ Real.exp (1 * Z ω)) P :=
    mgf_pos_iff.mp (hmgf ▸ Real.exp_pos _)
  simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mgf, one_mul, mul_one, one_pow] at hmgf
  simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] at hint
  refine ⟨hint, ?_⟩
  rw [hmgf, Real.coe_toNNReal _ (variance_nonneg _ _), hZ_var]; congr 1; ring

private lemma inner_integral_exp_min {t u : ℝ} (hu : u ∈ Icc (0 : ℝ) t) :
    (∫ v in (0 : ℝ)..t, Real.exp (2 * u + 4 * min u v + 2 * v)) =
      (-2 * Real.exp (8 * u) - Real.exp (2 * u) + 3 * Real.exp (2 * t) * Real.exp (6 * u)) / 6 := by
  have hcont : Continuous (fun v : ℝ ↦ Real.exp (2 * u + 4 * min u v + 2 * v)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 u) (hcont.intervalIntegrable u t)]
  have h1 : (∫ v in (0 : ℝ)..u, Real.exp (2 * u + 4 * min u v + 2 * v)) =
      Real.exp (2 * u) * ∫ v in (0 : ℝ)..u, Real.exp (6 * v) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hu.1] at hv; rw [min_eq_right hv.2, ← Real.exp_add]; congr 1; ring
  have h2 : (∫ v in u..t, Real.exp (2 * u + 4 * min u v + 2 * v)) =
      Real.exp (6 * u) * ∫ v in u..t, Real.exp (2 * v) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hu.2] at hv; rw [min_eq_left hv.1, ← Real.exp_add]; congr 1; ring
  rw [h1, h2, intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (6 : ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (2 : ℝ) ≠ 0),
    integral_exp, integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, smul_eq_mul]
  have h8 : Real.exp (2 * u) * Real.exp (6 * u) = Real.exp (8 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have h8' : Real.exp (6 * u) * Real.exp (2 * u) = Real.exp (8 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (1 / 6) * h8 - (1 / 2) * h8'

private lemma double_integral_exp_min (t : ℝ≥0) :
    (∫ u in (0 : ℝ)..(t : ℝ), ∫ v in (0 : ℝ)..(t : ℝ),
      Real.exp (2 * u + 4 * min u v + 2 * v)) =
      (Real.exp (8 * (t : ℝ)) - 4 * Real.exp (2 * (t : ℝ)) + 3) / 24 := by
  have hcongr : (∫ u in (0 : ℝ)..(t : ℝ), ∫ v in (0 : ℝ)..(t : ℝ),
      Real.exp (2 * u + 4 * min u v + 2 * v)) =
      ∫ u in (0 : ℝ)..(t : ℝ),
        ((-2 * Real.exp (8 * u) - Real.exp (2 * u) +
          3 * Real.exp (2 * (t : ℝ)) * Real.exp (6 * u)) / 6) :=
    intervalIntegral.integral_congr fun u hu ↦ inner_integral_exp_min
      (by rwa [uIcc_of_le (NNReal.coe_nonneg t)] at hu)
  rw [hcongr, intervalIntegral.integral_div,
    intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) _ _).sub
        (Continuous.intervalIntegrable (by fun_prop) _ _))
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (8 : ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (2 : ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (6 : ℝ) ≠ 0),
    integral_exp, integral_exp, integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  have h8 : Real.exp (2 * (t : ℝ)) * Real.exp (6 * (t : ℝ)) = Real.exp (8 * (t : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (1 / 12) * h8

private lemma continuous_intervalIntegral_snd {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    {a b : ℝ} (hab : a ≤ b) : Continuous (fun u : ℝ ↦ ∫ v in a..b, F (u, v)) := by
  rcases eq_or_lt_of_le hab with rfl | h_lt
  · simp [continuous_const]
  rw [Metric.continuous_iff]; intro u₀ η hη
  have hlen : 0 < b - a := sub_pos.mpr h_lt
  have huc := (isCompact_Icc (a := u₀ - 1) (b := u₀ + 1) |>.prod
    (isCompact_Icc (a := a) (b := b))).uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ', hδ'_pos, hδ'⟩ := huc (η / (2 * (b - a))) (by positivity)
  refine ⟨min δ' 1, lt_min hδ'_pos zero_lt_one, fun u hu ↦ ?_⟩
  have hsub := intervalIntegral.integral_sub (a := a) (b := b) (μ := volume)
    (f := fun v ↦ F (u, v)) (g := fun v ↦ F (u₀, v))
    (Continuous.intervalIntegrable (by fun_prop) a b)
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [Real.dist_eq, ← hsub]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun v ↦ F (u, v) - F (u₀, v)) (C := η / (2 * (b - a))) (fun v hv ↦ by
      rw [uIoc_of_le hab] at hv
      have h1 := abs_lt.mp (lt_min_iff.mp hu).2
      have hd : dist (u, v) (u₀, v) < δ' := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact (lt_min_iff.mp hu).1
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hδ' (u, v) ⟨⟨by linarith, by linarith⟩, hv.1.le, hv.2⟩ (u₀, v)
        ⟨⟨by linarith, by linarith⟩, hv.1.le, hv.2⟩ hd).le)
  rw [Real.norm_eq_abs, abs_of_nonneg hlen.le] at hnorm
  have hcancel : η / (2 * (b - a)) * (b - a) = η / 2 := by field_simp [hlen.ne']
  linarith

private lemma tendsto_double_leftRiemannSum_of_continuous {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (t : ℝ≥0) :
    Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 *
          F ((i : ℝ) * (t : ℝ) / ((n : ℝ) + 1), (j : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), ∫ v in (0 : ℝ)..(t : ℝ), F (u, v))) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · simp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
  let G : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..(t : ℝ), F (u, v)
  have hG1 := tendsto_leftRiemannSum_of_continuous
    (continuous_intervalIntegral_snd hF (NNReal.coe_nonneg t)) t
  suffices hdiff : Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 *
          F ((i : ℝ) * (t : ℝ) / ((n : ℝ) + 1), (j : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) -
        ∑ i ∈ Finset.range (n + 1),
          ((t : ℝ) / ((n : ℝ) + 1)) * G ((i : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 0) by
    simpa only [zero_add] using (hdiff.add hG1).congr fun n ↦ sub_add_cancel _ _
  rw [Metric.tendsto_atTop]; intro ε hε
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := t) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := t))).uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (t : ℝ) ^ 2)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a (i : ℕ) : ℝ := (i : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a (n + 1) = (t : ℝ) := by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp
  have hstep (i : ℕ) : a (i + 1) - a i = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hle_a (i : ℕ) : a i ≤ a (i + 1) := by linarith [hstep i, div_nonneg htR.le hn1.le]
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hn1]
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  rw [Real.dist_eq, sub_zero, ← Finset.sum_sub_distrib]
  have hrow (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      |(∑ j ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 * F (a i, a j)) -
          ((t : ℝ) / ((n : ℝ) + 1)) * G (a i)| ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * ((t : ℝ) * (ε / (2 * (t : ℝ) ^ 2))) := by
    have hai : a i ∈ Icc (0 : ℝ) t := (grid_subinterval_mem htR.le hstep_lt
      (Finset.mem_range.mp hi) ⟨le_rfl, hle_a i⟩).1
    have hG_split : G (a i) = ∑ j ∈ Finset.range (n + 1), ∫ v in a j..a (j + 1), F (a i, v) := by
      dsimp only [G]; rw [← ha0, ← haN]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
        Continuous.intervalIntegrable (by fun_prop) (μ := volume) _ _).symm
    have hF_sum : (∑ j ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 * F (a i, a j)) =
        ((t : ℝ) / ((n : ℝ) + 1)) *
          ∑ j ∈ Finset.range (n + 1), ∫ _v in a j..a (j + 1), F (a i, a j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, hstep j]; ring
    rw [hF_sum, hG_split, ← mul_sub, abs_mul, abs_of_pos (div_pos htR hn1),
      ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    have hcell (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
        |(∫ _v in a j..a (j + 1), F (a i, a j)) - ∫ v in a j..a (j + 1), F (a i, v)| ≤
          ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ) ^ 2)) := by
      have hsub_v := intervalIntegral.integral_sub (a := a j) (b := a (j + 1)) (μ := volume)
        (f := fun _v ↦ F (a i, a j)) (g := fun v ↦ F (a i, v))
        (continuous_const.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [← hsub_v]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a j) (b := a (j + 1))
        (f := fun v ↦ F (a i, a j) - F (a i, v)) (C := ε / (2 * (t : ℝ) ^ 2)) (fun v hv ↦ by
          rw [uIoc_of_le (hle_a j)] at hv
          have hv_info := grid_subinterval_mem htR.le hstep_lt (Finset.mem_range.mp hj)
            ⟨hv.1.le, hv.2⟩
          have hd : dist (a i, a j) (a i, v) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hv_info.2.2
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hδ (a i, a j) ⟨hai, hv_info.1⟩ (a i, v) ⟨hai, hv_info.2.1⟩ hd).le)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hle_a j)), hstep j] at hnorm; linarith
    refine (Finset.sum_le_sum hcell).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  calc
    |∑ i ∈ Finset.range (n + 1),
        ((∑ j ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 * F (a i, a j)) -
          ((t : ℝ) / ((n : ℝ) + 1)) * G (a i))|
        ≤ ∑ _i ∈ Finset.range (n + 1),
            ((t : ℝ) / ((n : ℝ) + 1)) * ((t : ℝ) * (ε / (2 * (t : ℝ) ^ 2))) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hrow)
    _ = ε / 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    _ < ε := half_lt_self hε

private lemma integrable_sq_and_integral_sq_expBrownianFunctional_zero_drift
    (hB : IsBrownianReal B P) (t : ℝ≥0) :
    Integrable (fun ω ↦ (expBrownianFunctional 0 B t ω) ^ 2) P ∧
      ∫ ω, (expBrownianFunctional 0 B t ω) ^ 2 ∂P =
        (Real.exp (8 * (t : ℝ)) - 4 * Real.exp (2 * (t : ℝ)) + 3) / 24 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hpow4 (n : ℕ) :=
    integral_pow_two_pow_expRiemannApprox_le hB.toIsPreBrownianReal 0 t n (m := 2)
  have hsq_sq (n : ℕ) : (fun ω ↦ ((expRiemannApprox 0 B t n ω) ^ 2) ^ 2) =
      fun ω ↦ (expRiemannApprox 0 B t n ω) ^ (2 ^ 2) := funext fun _ ↦ by ring
  refine integral_eq_of_tendsto_ae_of_sq_bdd
    (fun n ↦ (aemeasurable_expRiemannApprox hB.toIsPreBrownianReal 0 t n).pow_const 2)
    (fun n ω ↦ sq_nonneg _)
    (by filter_upwards [hB.cont] with ω hcont
        exact (tendsto_expRiemannApprox_of_continuous hcont t).pow 2)
    (fun n ↦ by rw [hsq_sq n]; exact (hpow4 n).1)
    (fun n ↦ by rw [hsq_sq n]; exact (hpow4 n).2) ?_
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (2 * p.1 + 4 * min p.1 p.2 + 2 * p.2)
  have hmean_sq (n : ℕ) : (∫ ω, (expRiemannApprox 0 B t n ω) ^ 2 ∂P) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 *
          F ((i : ℝ) * (t : ℝ) / ((n : ℝ) + 1), (j : ℝ) * (t : ℝ) / ((n : ℝ) + 1)) := by
    let grid (i : ℕ) : ℝ≥0 := (i : ℝ≥0) * t / ((n : ℝ≥0) + 1)
    have hexpand (ω : Ω) : (expRiemannApprox 0 B t n ω) ^ 2 =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 * Real.exp (2 * B (grid i) ω + 2 * B (grid j) ω) := by
      simp_rw [expRiemannApprox, TauCeti.Probability.geometricBrownianMotion_def]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (((t : ℝ) / ((n : ℝ) + 1)) * (1 * Real.exp ((2 * 0 + 2 - 2 ^ 2 / 2) * (grid i : ℝ) +
          2 * B (grid i) ω))) *
        (((t : ℝ) / ((n : ℝ) + 1)) * (1 * Real.exp ((2 * 0 + 2 - 2 ^ 2 / 2) * (grid j : ℝ) +
          2 * B (grid j) ω))) =
        ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 * Real.exp (2 * B (grid i) ω + 2 * B (grid j) ω)
      have hexp : Real.exp ((2 * 0 + 2 - 2 ^ 2 / 2) * (grid i : ℝ) + 2 * B (grid i) ω) *
          Real.exp ((2 * 0 + 2 - 2 ^ 2 / 2) * (grid j : ℝ) + 2 * B (grid j) ω) =
          Real.exp (2 * B (grid i) ω + 2 * B (grid j) ω) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (((t : ℝ) / ((n : ℝ) + 1)) ^ 2) * hexp
    simp_rw [hexpand]
    have hint_ij (i j : ℕ) :=
      (integrable_and_integral_exp_two_add_two hB.toIsPreBrownianReal (grid i) (grid j)).1.const_mul
        (((t : ℝ) / ((n : ℝ) + 1)) ^ 2)
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul,
      (integrable_and_integral_exp_two_add_two hB.toIsPreBrownianReal (grid i) (grid j)).2]
    dsimp [F, grid]; simp
  simp_rw [hmean_sq, ← double_integral_exp_min t]
  exact tendsto_double_leftRiemannSum_of_continuous (by dsimp [F]; fun_prop) t

/-- Square-integrability of `expBrownianFunctional 0 B t` under `P`. -/
theorem IsBrownianReal.integrable_sq_expBrownianFunctional_zero_drift
    (hB : IsBrownianReal B P) (t : ℝ≥0) :
    Integrable (fun ω ↦ (expBrownianFunctional 0 B t ω) ^ 2) P :=
  (integrable_sq_and_integral_sq_expBrownianFunctional_zero_drift hB t).1

/-- **Closed-form second moment at zero drift**:
`E[(expBrownianFunctional 0 B t)²] = (exp(8 t) - 4 exp(2 t) + 3) / 24`. -/
theorem IsBrownianReal.integral_sq_expBrownianFunctional_zero_drift
    (hB : IsBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, (expBrownianFunctional 0 B t ω) ^ 2 ∂P =
      (Real.exp (8 * (t : ℝ)) - 4 * Real.exp (2 * (t : ℝ)) + 3) / 24 :=
  (integrable_sq_and_integral_sq_expBrownianFunctional_zero_drift hB t).2

/-- **Closed-form variance at zero drift**:
`Var[expBrownianFunctional 0 B t; P] = (exp(8 t) - 6 exp(4 t) + 8 exp(2 t) - 3) / 24`. -/
theorem IsBrownianReal.variance_expBrownianFunctional_zero_drift
    (hB : IsBrownianReal B P) (t : ℝ≥0) :
    Var[expBrownianFunctional 0 B t; P] =
      (Real.exp (8 * (t : ℝ)) - 6 * Real.exp (4 * (t : ℝ)) +
        8 * Real.exp (2 * (t : ℝ)) - 3) / 24 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hmem : MemLp (expBrownianFunctional 0 B t) 2 P :=
    (memLp_two_iff_integrable_sq
      (hB.aemeasurable_expBrownianFunctional 0 t).aestronglyMeasurable).mpr
      (hB.integrable_sq_expBrownianFunctional_zero_drift t)
  rw [variance_eq_sub hmem, Pi.pow_def,
    hB.integral_sq_expBrownianFunctional_zero_drift t,
    hB.integral_expBrownianFunctional_zero_drift t]
  have hexp4 : Real.exp (2 * (t : ℝ)) ^ 2 = Real.exp (4 * (t : ℝ)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  linear_combination -(1 / 4) * hexp4

/-- **Exponential divergence of positive moments**:
`√t · E[(expBrownianFunctional 0 B t)²] → +∞` as `t → +∞`, showing in Lean with standard axioms
that positive integer moments of `A_t` grow exponentially rather than decaying as `O(t⁻¹/²)`. -/
theorem IsBrownianReal.tendsto_sqrt_mul_integral_sq_expBrownianFunctional_atTop
    (hB : IsBrownianReal B P) :
    Tendsto (fun t : ℝ≥0 ↦ Real.sqrt (t : ℝ) * ∫ ω, (expBrownianFunctional 0 B t ω) ^ 2 ∂P)
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_div_const (by norm_num : (0 : ℝ) < 4))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ≥0)] with t ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht
  rw [hB.integral_sq_expBrownianFunctional_zero_drift t]
  have hsqrt : 1 ≤ Real.sqrt (t : ℝ) := Real.one_le_sqrt.mpr ht1
  have hexp6 : 7 ≤ Real.exp (6 * (t : ℝ)) := by linarith [Real.add_one_le_exp (6 * (t : ℝ))]
  have hexp2 : 2 * (t : ℝ) ≤ Real.exp (2 * (t : ℝ)) := by
    linarith [Real.add_one_le_exp (2 * (t : ℝ))]
  have hexp8 : Real.exp (8 * (t : ℝ)) = Real.exp (2 * (t : ℝ)) * Real.exp (6 * (t : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnum : (t : ℝ) / 4 ≤ (Real.exp (8 * (t : ℝ)) - 4 * Real.exp (2 * (t : ℝ)) + 3) / 24 := by
    rw [hexp8]; nlinarith [Real.exp_pos (2 * (t : ℝ))]
  exact (one_mul ((t : ℝ) / 4)).symm.trans_le
    (mul_le_mul hsqrt hnum (by positivity) (Real.sqrt_nonneg _))

private lemma rpow_tangent_lower_bound {p m u : ℝ} (hp : p ≤ 0 ∨ 1 ≤ p) (hm : 0 < m)
    (hu : 0 < u) : m ^ p + p * m ^ (p - 1) * (u - m) ≤ u ^ p := by
  let g : ℝ → ℝ := fun x ↦ x ^ p - m ^ p - p * m ^ (p - 1) * (x - m)
  have hg_m : g m = 0 := by simp [g]
  have hg_deriv {x : ℝ} (hx : 0 < x) :
      HasDerivAt g (p * x ^ (p - 1) - p * m ^ (p - 1)) x := by
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')
    have h2 : HasDerivAt (fun y : ℝ ↦ m ^ p + p * m ^ (p - 1) * (y - m))
        (p * m ^ (p - 1)) x := by
      simpa using (((hasDerivAt_id x).sub_const m).const_mul (p * m ^ (p - 1))).const_add (m ^ p)
    exact (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp [g]; ring)
  have hsign_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      p * (x ^ (p - 1) - y ^ (p - 1)) ≤ 0 := by
    have hy : 0 < y := hx.trans_le hxy
    have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
    rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy]
    rcases hp with hp0 | hp1
    · exact mul_nonpos_of_nonpos_of_nonneg hp0 (sub_nonneg.mpr
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hlog (by linarith))))
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog (by linarith))))
  suffices 0 ≤ g u by dsimp [g] at this; linarith
  rcases le_total u m with hum | hmu
  · have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u m)
      (fun x hx ↦ (hg_deriv (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv (hu.trans_le (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; linarith [hsign_le (hu.trans hx.1) hx.2.le])
    simpa [hg_m] using hanti ⟨le_rfl, hum⟩ ⟨hum, le_rfl⟩ hum
  · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc m u)
      (fun x hx ↦ (hg_deriv (hm.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv (hm.trans_le (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; linarith [hsign_le hm hx.1.le])
    simpa [hg_m] using hmono ⟨le_rfl, hmu⟩ ⟨hmu, le_rfl⟩ hmu

/-- **All-order real moment finiteness**: for every `hB : IsBrownianReal B P`, drift `μ : ℝ`,
positive time `0 < t`, and real exponent `p : ℝ` (including all negative exponents `p < 0`),
`ω ↦ (expBrownianFunctional μ B t ω) ^ p` is `P`-integrable. -/
theorem IsBrownianReal.integrable_rpow_expBrownianFunctional (hB : IsBrownianReal B P)
    (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) (p : ℝ) :
    Integrable (fun ω ↦ (expBrownianFunctional μ B t ω) ^ p) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have haemeas : AEMeasurable (fun ω ↦ (expBrownianFunctional μ B t ω) ^ p) P :=
    (hB.aemeasurable_expBrownianFunctional μ t).pow_const p
  rcases eq_or_ne p 0 with rfl | hp_ne
  · simp
  by_cases hp_conv : p ≤ 0 ∨ 1 ≤ p
  · let B_p : ℝ≥0 → Ω → ℝ := fun u ω ↦ p * B ((p⁻¹ ^ 2).toNNReal * u) ω
    have hmaj_int : Integrable (fun ω ↦ ((t : ℝ) ^ (p - 1) * p⁻¹ ^ 2) *
        expBrownianFunctional ((p * μ) / p ^ 2) B_p ((p ^ 2).toNNReal * t) ω) P :=
      ((hB.scale hp_ne).integrable_expBrownianFunctional ((p * μ) / p ^ 2)
        ((p ^ 2).toNNReal * t)).const_mul ((t : ℝ) ^ (p - 1) * p⁻¹ ^ 2)
    refine hmaj_int.mono' haemeas.aestronglyMeasurable ?_
    filter_upwards [hB.cont] with ω hcont
    have hA_pos : 0 < expBrownianFunctional μ B t ω := expBrownianFunctional_pos ht hcont
    let m : ℝ := expBrownianFunctional μ B t ω / (t : ℝ)
    have hm_pos : 0 < m := div_pos hA_pos htR
    let u_fn : ℝ → ℝ := fun s ↦ Real.exp (2 * (B s.toNNReal ω + μ * s))
    have hu_cont : Continuous u_fn := continuous_exp_drift μ hcont
    have hint_le : ∫ s in (0 : ℝ)..(t : ℝ), (m ^ p + p * m ^ (p - 1) * (u_fn s - m)) ≤
        ∫ s in (0 : ℝ)..(t : ℝ), (u_fn s) ^ p :=
      intervalIntegral.integral_mono_on htR.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((hu_cont.rpow_const fun _ ↦ Or.inl (Real.exp_pos _).ne').intervalIntegrable _ _)
        fun s _ ↦ rpow_tangent_lower_bound hp_conv hm_pos (Real.exp_pos _)
    have hlhs : ∫ s in (0 : ℝ)..(t : ℝ), (m ^ p + p * m ^ (p - 1) * (u_fn s - m)) =
        (t : ℝ) * m ^ p := by
      have hadd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := (t : ℝ)) (μ := volume)
        (f := fun _ ↦ m ^ p) (g := fun s ↦ p * m ^ (p - 1) * (u_fn s - m))
        (continuous_const.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := (t : ℝ)) (μ := volume)
        (f := u_fn) (g := fun _ ↦ m) (hu_cont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      rw [hadd, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hsub,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      change (t : ℝ) * m ^ p +
        p * m ^ (p - 1) * (expBrownianFunctional μ B t ω - (t : ℝ) * m) = (t : ℝ) * m ^ p
      rw [mul_div_cancel₀ _ htR.ne', sub_self, mul_zero, add_zero]
    have hrhs : ∫ s in (0 : ℝ)..(t : ℝ), (u_fn s) ^ p =
        p⁻¹ ^ 2 * expBrownianFunctional ((p * μ) / p ^ 2) B_p ((p ^ 2).toNNReal * t) ω := by
      have hcongr : (∫ s in (0 : ℝ)..(t : ℝ), (u_fn s) ^ p) =
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * (p * B s.toNNReal ω + (p * μ) * s)) :=
        intervalIntegral.integral_congr fun s _ ↦ by
          dsimp [u_fn]; rw [← Real.exp_mul]; congr 1; ring
      rw [hcongr, integral_exp_two_mul_eq_expBrownianFunctional hp_ne (p * μ) B t ω]
    rw [hlhs, hrhs] at hint_le
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hA_pos p).le]
    have hAp : (expBrownianFunctional μ B t ω) ^ p = (t : ℝ) ^ (p - 1) * ((t : ℝ) * m ^ p) := by
      have htm : expBrownianFunctional μ B t ω = (t : ℝ) * m := (mul_div_cancel₀ _ htR.ne').symm
      conv_lhs => rw [htm]
      rw [Real.mul_rpow htR.le hm_pos.le, ← mul_assoc, ← Real.rpow_add_one htR.ne', sub_add_cancel]
    rw [hAp, mul_assoc ((t : ℝ) ^ (p - 1)) (p⁻¹ ^ 2)]
    exact mul_le_mul_of_nonneg_left hint_le (Real.rpow_pos_of_pos htR (p - 1)).le
  · push Not at hp_conv
    refine ((integrable_const (1 : ℝ)).add (hB.integrable_expBrownianFunctional μ t)).mono'
      haemeas.aestronglyMeasurable ?_
    filter_upwards [hB.cont] with ω hcont
    have hA_pos : 0 < expBrownianFunctional μ B t ω := expBrownianFunctional_pos ht hcont
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hA_pos p).le, Real.rpow_def_of_pos hA_pos]
    rcases le_or_gt (expBrownianFunctional μ B t ω) 1 with hle1 | hgt1
    · linarith [Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hA_pos.le hle1) hp_conv.1.le)]
    · have hexp_le : Real.exp (Real.log (expBrownianFunctional μ B t ω) * p) ≤
          expBrownianFunctional μ B t ω := by
        conv_rhs => rw [← Real.exp_log hA_pos]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.log_pos hgt1, hp_conv.2])
      linarith

/-- Yor's exponential functional `expBrownianFunctional μ B t` belongs to `L^p(P)` for every
`μ : ℝ`, `t : ℝ≥0`, and finite `p : ℝ≥0∞` (`p ≠ ∞`). -/
theorem IsBrownianReal.memLp_expBrownianFunctional (hB : IsBrownianReal B P) (μ : ℝ)
    (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (expBrownianFunctional μ B t) p P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have haesm : AEStronglyMeasurable (expBrownianFunctional μ B t) P :=
    (hB.aemeasurable_expBrownianFunctional μ t).aestronglyMeasurable
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp [expBrownianFunctional_def]
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff.mpr ⟨haesm, measure_lt_top P _⟩
  · refine (integrable_norm_rpow_iff haesm hp0 hp).mp ?_
    refine (hB.integrable_rpow_expBrownianFunctional μ ht p.toReal).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (expBrownianFunctional_nonneg μ B t ω)]

/-- For every Brownian motion `B`, drift `μ`, positive time `0 < t`, and real exponent `p : ℝ`,
`E[(expBrownianFunctional μ B t)^p] > 0`. -/
theorem IsBrownianReal.integral_rpow_expBrownianFunctional_pos
    (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) (p : ℝ) :
    0 < ∫ ω, (expBrownianFunctional μ B t ω) ^ p ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let f : Ω → ℝ := fun ω ↦ (expBrownianFunctional μ B t ω) ^ p
  have hf_int : Integrable f P := hB.integrable_rpow_expBrownianFunctional μ ht p
  have hf_pos : ∀ᵐ ω ∂P, 0 < f ω := by
    filter_upwards [hB.ae_pos_expBrownianFunctional μ ht] with ω hpos
    exact Real.rpow_pos_of_pos hpos p
  rw [integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hf_int]
  have hsupp : (Function.support f : Set Ω) =ᵐ[P] (univ : Set Ω) := by
    filter_upwards [hf_pos] with ω hpos using by simp [Function.mem_support, hpos.ne']
  rw [measure_congr hsupp, measure_univ]; exact zero_lt_one

end Moments

end ProbabilityTheory
