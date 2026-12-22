module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Truncated Exponential Laws and Extreme-Drift Limits of Truncated Normal Distributions

This module develops interval-truncated exponential densities and probability laws on `ℝ` for
arbitrary real lower cutoffs `a : ℝ` and extended upper cutoffs `b : EReal` (`(a : EReal) < b`),
and proves continuous-time, sequential, `L¹(ℝ)`, and finite-product density convergence of
truncated normal laws `TauCeti.Probability.truncatedNormalPDFReal` in the extreme negative-drift
regime where the Gaussian mean scales as `-rate * t` and the variance scales as `t + c` as
`t → ∞`.

## Main declarations

* `ProbabilityTheory.expNegUpper`, `ProbabilityTheory.expNegUpper_def`,
  `ProbabilityTheory.expNegUpper_coe`, `ProbabilityTheory.expNegUpper_top`,
  `ProbabilityTheory.expNegUpper_bot`, `ProbabilityTheory.expNegUpper_nonneg`,
  `ProbabilityTheory.expNegUpper_lt_exp_neg_mul`, `ProbabilityTheory.sub_expNegUpper_pos`:
  extended upper-endpoint exponential factor on `EReal` unifying finite two-sided intervals and
  semi-infinite upper rays.
* `ProbabilityTheory.truncatedExpPDFReal`, `ProbabilityTheory.truncatedExpPDFReal_def`,
  `ProbabilityTheory.truncatedExpPDF`, `ProbabilityTheory.truncatedExpPDF_def`,
  `ProbabilityTheory.truncatedExpMeasure`, `ProbabilityTheory.truncatedExpMeasure_def`:
  real and `ℝ≥0∞`-valued densities and Lebesgue-weighted Borel measure of the interval-truncated
  exponential distribution.
* `ProbabilityTheory.truncatedExpPDFReal_of_mem`,
  `ProbabilityTheory.truncatedExpPDFReal_of_notMem`,
  `ProbabilityTheory.truncatedExpPDFReal_of_nonpos_rate`,
  `ProbabilityTheory.truncatedExpPDFReal_of_not_lt`,
  `ProbabilityTheory.truncatedExpPDFReal_coe_of_mem`,
  `ProbabilityTheory.truncatedExpPDFReal_top_of_mem`,
  `ProbabilityTheory.truncatedExpPDFReal_one_coe`,
  `ProbabilityTheory.truncatedExpPDFReal_one_top`,
  `ProbabilityTheory.truncatedExpPDFReal_one_coe_eq_indicator`,
  `ProbabilityTheory.truncatedExpPDFReal_one_top_eq_indicator`,
  `ProbabilityTheory.truncatedExpPDFReal_nonneg`, `ProbabilityTheory.toReal_truncatedExpPDF`,
  `ProbabilityTheory.truncatedExpPDFReal_pos_of_mem`,
  `ProbabilityTheory.support_truncatedExpPDFReal`,
  `ProbabilityTheory.measurable_truncatedExpPDFReal`,
  `ProbabilityTheory.measurable_truncatedExpPDF`,
  `ProbabilityTheory.rnDeriv_truncatedExpMeasure`,
  `ProbabilityTheory.integrable_truncatedExpPDFReal`,
  `ProbabilityTheory.integral_truncatedExpPDFReal`,
  `ProbabilityTheory.lintegral_truncatedExpPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_truncatedExpMeasure`,
  `ProbabilityTheory.truncatedExpMeasure_eq_preimage_Ioc`,
  `ProbabilityTheory.truncatedExpMeasure_eq_cond_expMeasure`,
  `ProbabilityTheory.support_truncatedExpMeasure`:
  pointwise, measurability, Radon–Nikodym, normalization, conditional-law, and topological-support
  properties of interval-truncated exponential laws.
* `ProbabilityTheory.tendsto_gaussianPDFReal_drift_div_origin`,
  `ProbabilityTheory.tendsto_gaussianQ_drift_div_origin`,
  `ProbabilityTheory.tendsto_measureReal_gaussianReal_drift_div_origin`:
  rescaled extreme-drift asymptotics of Gaussian densities, upper tails, and interval probabilities
  via Mills' ratio.
* `ProbabilityTheory.tendsto_truncatedNormalPDFReal_atTop`,
  `ProbabilityTheory.tendsto_truncatedNormalPDFReal_natCast`,
  `ProbabilityTheory.tendsto_truncatedNormalPDFReal_neg_natCast_Ico`,
  `ProbabilityTheory.tendsto_truncatedNormalPDFReal_neg_natCast_Ico_of_mem`,
  `ProbabilityTheory.tendsto_truncatedNormalPDFReal_neg_natCast_Ioc`,
  `ProbabilityTheory.tendsto_truncatedNormalPDFReal_neg_natCast_Ioc_of_mem`,
  `ProbabilityTheory.tendsto_truncatedNormalPDFReal_neg_natCast_Ici`,
  `ProbabilityTheory.tendsto_truncatedNormalPDFReal_neg_natCast_Ici_of_mem`,
  `ProbabilityTheory.tendsto_truncatedNormalPDFReal_neg_natCast_Ioi`,
  `ProbabilityTheory.tendsto_truncatedNormalPDFReal_neg_natCast_Ioi_of_mem`,
  `ProbabilityTheory.tendsto_integral_norm_sub_truncatedNormalPDFReal_atTop`,
  `ProbabilityTheory.tendsto_integral_norm_sub_truncatedNormalPDFReal_natCast`,
  `ProbabilityTheory.support_truncatedNormalPDFReal`,
  `ProbabilityTheory.support_prod_truncatedExpPDFReal`,
  `ProbabilityTheory.support_prod_truncatedNormalPDFReal`,
  `ProbabilityTheory.support_prod_truncatedNormalPDFReal_eq_truncatedExpPDFReal`,
  `ProbabilityTheory.tendsto_prod_truncatedNormalPDFReal_natCast`,
  `ProbabilityTheory.tendsto_integral_norm_sub_prod_truncatedNormalPDFReal_natCast`:
  extreme-drift exponential limits of truncated normal densities, unit-rate interval
  specializations, `L¹` convergence via Scheffé's lemma, and finite-product density convergence
  with exact pointwise support invariance.
* `ProbabilityTheory.truncatedExpPDFReal_one_zero_top_Ici`,
  `ProbabilityTheory.truncatedExpMeasure_one_zero_top_Ici`,
  `ProbabilityTheory.tendsto_truncatedNormalPDFReal_zero_drift_Ico`,
  `ProbabilityTheory.indicator_Ico_zero_one_ne_truncatedExpPDFReal`:
  standard exponential recovery on `[0, ∞)` and zero-drift uniform limit contrast on `[0, 1)`.

## References

* Jonas Moss, *Infinite Diameter Confidence Sets in Hedges' Publication Bias Model*,
  arXiv:1912.09180 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Interval-truncated exponential density and measure -/

/-- Extended upper-endpoint exponential factor $E_\lambda(b)$ on `EReal`: equals
$\exp(-\lambda x)$ at a finite real endpoint $b = (x : \mathbb{R})$, and $0$ at $\bot$ or $\top$. -/
def expNegUpper (rate : ℝ) : EReal → ℝ :=
  EReal.rec 0 (fun x ↦ Real.exp (-rate * x)) 0

/-- Defining recursor formula for `ProbabilityTheory.expNegUpper`. -/
theorem expNegUpper_def (rate : ℝ) (b : EReal) :
    expNegUpper rate b = EReal.rec 0 (fun x ↦ Real.exp (-rate * x)) 0 b := by
  rfl

/-- At a finite real endpoint $x$, `expNegUpper rate x` equals $\exp(-\text{rate} \cdot x)$. -/
@[simp, grind =]
theorem expNegUpper_coe (rate x : ℝ) :
    expNegUpper rate (x : EReal) = Real.exp (-rate * x) := by
  rfl

/-- At $+\infty$, `expNegUpper` vanishes. -/
@[simp, grind =]
theorem expNegUpper_top (rate : ℝ) : expNegUpper rate ⊤ = 0 := by
  rfl

/-- At $-\infty$, `expNegUpper` vanishes. -/
@[simp, grind =]
theorem expNegUpper_bot (rate : ℝ) : expNegUpper rate ⊥ = 0 := by
  rfl

/-- The extended upper-endpoint exponential factor is nonnegative for all parameters. -/
theorem expNegUpper_nonneg (rate : ℝ) (b : EReal) : 0 ≤ expNegUpper rate b := by
  induction b with
  | bot => exact le_rfl
  | coe x => exact Real.exp_nonneg _
  | top => exact le_rfl

/-- For positive `rate` and `(a : EReal) < b`, the upper-endpoint exponential factor is strictly
smaller than $\exp(-\text{rate} \cdot a)$. -/
theorem expNegUpper_lt_exp_neg_mul {rate a : ℝ} {b : EReal} (hrate : 0 < rate)
    (hab : (a : EReal) < b) : expNegUpper rate b < Real.exp (-rate * a) := by
  induction b with
  | bot => exact absurd hab not_lt_bot
  | coe y =>
    have hay : a < y := EReal.coe_lt_coe_iff.mp hab
    rw [expNegUpper_coe]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  | top =>
    rw [expNegUpper_top]
    exact Real.exp_pos _

/-- For positive `rate` and `(a : EReal) < b`, the normalizing denominator
$\exp(-\text{rate} \cdot a) - E_{\text{rate}}(b)$ is strictly positive. -/
theorem sub_expNegUpper_pos {rate a : ℝ} {b : EReal} (hrate : 0 < rate)
    (hab : (a : EReal) < b) : 0 < Real.exp (-rate * a) - expNegUpper rate b :=
  sub_pos.mpr (expNegUpper_lt_exp_neg_mul hrate hab)

/-- Real-valued Lebesgue density of the interval-truncated exponential distribution with rate
`rate`, lower bound `a : ℝ`, extended upper bound `b : EReal`, and truncation set `s : Set ℝ`.
When `0 < rate` and `(a : EReal) < b`, it equals
`rate * exp (-rate * x) / (exp (-rate * a) - expNegUpper rate b)` on `s`, and `0` otherwise. -/
def truncatedExpPDFReal (rate a : ℝ) (b : EReal) (s : Set ℝ) (x : ℝ) : ℝ :=
  if 0 < rate ∧ (a : EReal) < b then
    s.indicator
      (fun y ↦ rate * Real.exp (-rate * y) / (Real.exp (-rate * a) - expNegUpper rate b)) x
  else 0

/-- Defining formula for `ProbabilityTheory.truncatedExpPDFReal`. -/
theorem truncatedExpPDFReal_def (rate a : ℝ) (b : EReal) (s : Set ℝ) (x : ℝ) :
    truncatedExpPDFReal rate a b s x =
      if 0 < rate ∧ (a : EReal) < b then
        s.indicator
          (fun y ↦ rate * Real.exp (-rate * y) / (Real.exp (-rate * a) - expNegUpper rate b)) x
      else 0 := by
  rfl

/-- Extended nonnegative (`ℝ≥0∞`-valued) Lebesgue density of the interval-truncated exponential
distribution. -/
def truncatedExpPDF (rate a : ℝ) (b : EReal) (s : Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (truncatedExpPDFReal rate a b s x)

/-- Defining formula for `ProbabilityTheory.truncatedExpPDF`. -/
theorem truncatedExpPDF_def (rate a : ℝ) (b : EReal) (s : Set ℝ) (x : ℝ) :
    truncatedExpPDF rate a b s x = ENNReal.ofReal (truncatedExpPDFReal rate a b s x) := by
  rfl

/-- The interval-truncated exponential measure on `ℝ` with rate `rate`, lower bound `a`, extended
upper bound `b`, and truncation set `s`, defined as Lebesgue measure weighted by
`truncatedExpPDF rate a b s`. -/
def truncatedExpMeasure (rate a : ℝ) (b : EReal) (s : Set ℝ) : Measure ℝ :=
  volume.withDensity (truncatedExpPDF rate a b s)

/-- Defining formula for `ProbabilityTheory.truncatedExpMeasure`. -/
theorem truncatedExpMeasure_def (rate a : ℝ) (b : EReal) (s : Set ℝ) :
    truncatedExpMeasure rate a b s = volume.withDensity (truncatedExpPDF rate a b s) := by
  rfl

/-! ### 2. Analytic, measure-theoretic, conditional, and support API -/

@[simp, grind =]
theorem truncatedExpPDFReal_of_mem {rate a x : ℝ} {b : EReal} {s : Set ℝ}
    (hrate : 0 < rate) (hab : (a : EReal) < b) (hx : x ∈ s) :
    truncatedExpPDFReal rate a b s x =
      rate * Real.exp (-rate * x) / (Real.exp (-rate * a) - expNegUpper rate b) := by
  rw [truncatedExpPDFReal_def, ite_eq_left ⟨hrate, hab⟩, indicator_of_mem hx]

@[simp, grind =]
theorem truncatedExpPDFReal_of_notMem {rate a x : ℝ} {b : EReal} {s : Set ℝ} (hx : x ∉ s) :
    truncatedExpPDFReal rate a b s x = 0 := by
  rw [truncatedExpPDFReal_def]
  split_ifs
  · exact indicator_of_notMem hx _
  · rfl

@[simp, grind =]
theorem truncatedExpPDFReal_of_nonpos_rate {rate : ℝ} (hrate : rate ≤ 0) (a : ℝ) (b : EReal)
    (s : Set ℝ) (x : ℝ) : truncatedExpPDFReal rate a b s x = 0 := by
  rw [truncatedExpPDFReal_def, ite_eq_right]
  exact fun h ↦ not_lt_of_ge hrate h.1

@[simp, grind =]
theorem truncatedExpPDFReal_of_not_lt {a : ℝ} {b : EReal} (hab : ¬ (a : EReal) < b)
    (rate : ℝ) (s : Set ℝ) (x : ℝ) : truncatedExpPDFReal rate a b s x = 0 := by
  rw [truncatedExpPDFReal_def, ite_eq_right]
  exact fun h ↦ hab h.2

/-- Closed-form density on `s` for positive `rate` and finite upper bound `b > a`. -/
theorem truncatedExpPDFReal_coe_of_mem {rate a b x : ℝ} {s : Set ℝ}
    (hrate : 0 < rate) (hab : a < b) (hx : x ∈ s) :
    truncatedExpPDFReal rate a b s x =
      rate * Real.exp (-rate * x) / (Real.exp (-rate * a) - Real.exp (-rate * b)) := by
  rw [truncatedExpPDFReal_of_mem hrate (EReal.coe_lt_coe_iff.mpr hab) hx, expNegUpper_coe]

/-- Closed-form shifted exponential density on `s` for positive `rate` and infinite upper bound
`b = ⊤`. -/
theorem truncatedExpPDFReal_top_of_mem {rate a x : ℝ} {s : Set ℝ}
    (hrate : 0 < rate) (hx : x ∈ s) :
    truncatedExpPDFReal rate a ⊤ s x = rate * Real.exp (-rate * (x - a)) := by
  rw [truncatedExpPDFReal_of_mem hrate (EReal.coe_lt_top a) hx, expNegUpper_top, sub_zero,
    mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

/-- Unit-rate truncated exponential density on `s` for a finite upper bound `b > a`. -/
theorem truncatedExpPDFReal_one_coe {a b x : ℝ} {s : Set ℝ} (hab : a < b) (hx : x ∈ s) :
    truncatedExpPDFReal 1 a b s x = Real.exp (-x) / (Real.exp (-a) - Real.exp (-b)) := by
  simpa using truncatedExpPDFReal_coe_of_mem one_pos hab hx

/-- Unit-rate shifted exponential density on `s` for `b = ⊤` and arbitrary `a : ℝ`. -/
theorem truncatedExpPDFReal_one_top {a x : ℝ} {s : Set ℝ} (hx : x ∈ s) :
    truncatedExpPDFReal 1 a ⊤ s x = Real.exp (-(x - a)) := by
  simpa using truncatedExpPDFReal_top_of_mem one_pos hx

/-- Indicator representation of the unit-rate truncated exponential density with finite upper bound
`b > a`. -/
theorem truncatedExpPDFReal_one_coe_eq_indicator {a b : ℝ} (hab : a < b) (s : Set ℝ) (x : ℝ) :
    truncatedExpPDFReal 1 a b s x =
      s.indicator (fun y ↦ Real.exp (-y) / (Real.exp (-a) - Real.exp (-b))) x := by
  by_cases hx : x ∈ s
  · rw [truncatedExpPDFReal_one_coe hab hx, indicator_of_mem hx]
  · rw [truncatedExpPDFReal_of_notMem hx, indicator_of_notMem hx]

/-- Indicator representation of the unit-rate shifted exponential density with `b = ⊤`. -/
theorem truncatedExpPDFReal_one_top_eq_indicator (a : ℝ) (s : Set ℝ) (x : ℝ) :
    truncatedExpPDFReal 1 a ⊤ s x = s.indicator (fun y ↦ Real.exp (-(y - a))) x := by
  by_cases hx : x ∈ s
  · rw [truncatedExpPDFReal_one_top hx, indicator_of_mem hx]
  · rw [truncatedExpPDFReal_of_notMem hx, indicator_of_notMem hx]

/-- The real truncated exponential density is everywhere nonnegative. -/
theorem truncatedExpPDFReal_nonneg (rate a : ℝ) (b : EReal) (s : Set ℝ) (x : ℝ) :
    0 ≤ truncatedExpPDFReal rate a b s x := by
  rw [truncatedExpPDFReal_def]
  split_ifs with h
  · refine indicator_nonneg (fun y _ ↦ ?_) x
    exact div_nonneg (mul_nonneg h.1.le (Real.exp_nonneg _))
      (sub_expNegUpper_pos h.1 h.2).le
  · exact le_rfl

@[simp, grind =]
theorem toReal_truncatedExpPDF (rate a : ℝ) (b : EReal) (s : Set ℝ) (x : ℝ) :
    (truncatedExpPDF rate a b s x).toReal = truncatedExpPDFReal rate a b s x := by
  rw [truncatedExpPDF_def, ENNReal.toReal_ofReal (truncatedExpPDFReal_nonneg rate a b s x)]

/-- For positive `rate` and `(a : EReal) < b`, the truncated exponential density is strictly
positive at every point of `s`. -/
theorem truncatedExpPDFReal_pos_of_mem {rate a x : ℝ} {b : EReal} {s : Set ℝ}
    (hrate : 0 < rate) (hab : (a : EReal) < b) (hx : x ∈ s) :
    0 < truncatedExpPDFReal rate a b s x := by
  rw [truncatedExpPDFReal_of_mem hrate hab hx]
  exact div_pos (mul_pos hrate (Real.exp_pos _)) (sub_expNegUpper_pos hrate hab)

/-- For positive `rate` and `(a : EReal) < b`, the pointwise support of `truncatedExpPDFReal`
equals `s`. -/
@[simp]
theorem support_truncatedExpPDFReal {rate a : ℝ} {b : EReal}
    (hrate : 0 < rate) (hab : (a : EReal) < b) (s : Set ℝ) :
    Function.support (truncatedExpPDFReal rate a b s) = s := by
  ext x
  by_cases hx : x ∈ s
  · exact iff_of_true (truncatedExpPDFReal_pos_of_mem hrate hab hx).ne' hx
  · exact iff_of_false (not_not.mpr (truncatedExpPDFReal_of_notMem hx)) hx

/-- Borel measurability of `truncatedExpPDFReal` for a measurable truncation set `s`. -/
@[fun_prop]
theorem measurable_truncatedExpPDFReal (rate a : ℝ) (b : EReal) {s : Set ℝ}
    (hs : MeasurableSet s) : Measurable (truncatedExpPDFReal rate a b s) := by
  unfold truncatedExpPDFReal
  split_ifs
  · refine Measurable.indicator ?_ hs
    fun_prop
  · exact measurable_const

/-- Borel measurability of `truncatedExpPDF` for a measurable truncation set `s`. -/
@[fun_prop]
theorem measurable_truncatedExpPDF (rate a : ℝ) (b : EReal) {s : Set ℝ}
    (hs : MeasurableSet s) : Measurable (truncatedExpPDF rate a b s) :=
  (measurable_truncatedExpPDFReal rate a b hs).ennreal_ofReal

/-- The Radon–Nikodym derivative of `truncatedExpMeasure` with respect to Lebesgue measure on a
measurable truncation set `s` equals `truncatedExpPDF` almost everywhere. -/
theorem rnDeriv_truncatedExpMeasure (rate a : ℝ) (b : EReal) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (truncatedExpMeasure rate a b s).rnDeriv volume =ᵐ[volume] truncatedExpPDF rate a b s := by
  rw [truncatedExpMeasure_def]
  exact Measure.rnDeriv_withDensity volume (measurable_truncatedExpPDF rate a b hs)

private lemma ae_eq_preimage_Ioo_volume {l r : EReal} {s : Set ℝ}
    (hs₁ : Real.toEReal ⁻¹' Ioo l r ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc l r) :
    s =ᵐ[volume] Real.toEReal ⁻¹' Ioo l r :=
  (volume.ae_eq_preimage_Ioc hs₁ hs₂).trans
    (volume.ae_eq_preimage_Ioc subset_rfl (preimage_mono Ioo_subset_Icc_self)).symm

private lemma truncatedExpPDFReal_ae_eq_preimage_Ioo (rate a : ℝ) (b : EReal) {s : Set ℝ}
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) :
    truncatedExpPDFReal rate a b s =ᵐ[volume]
      truncatedExpPDFReal rate a b (Real.toEReal ⁻¹' Ioo a b) := by
  filter_upwards [ae_eq_preimage_Ioo_volume hs₁ hs₂] with x hx
  have hmem : x ∈ s ↔ x ∈ Real.toEReal ⁻¹' Ioo a b := hx
  by_cases hxs : x ∈ s
  · have hxo : x ∈ Real.toEReal ⁻¹' Ioo a b := hmem.mp hxs
    simp only [truncatedExpPDFReal_def, indicator_of_mem hxs, indicator_of_mem hxo]
  · have hxo : x ∉ Real.toEReal ⁻¹' Ioo a b := fun h ↦ hxs (hmem.mpr h)
    rw [truncatedExpPDFReal_of_notMem hxs, truncatedExpPDFReal_of_notMem hxo]

private lemma hasDerivAt_neg_exp_neg_mul (rate x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -Real.exp (-rate * u)) (rate * Real.exp (-rate * x)) x := by
  refine (((hasDerivAt_id x).const_mul (-rate)).exp.fun_neg).congr_deriv ?_
  simp only [id_eq]
  ring

private lemma integrableOn_rate_mul_exp_preimage_Ioo {rate a : ℝ} {b : EReal}
    (hrate : 0 < rate) :
    IntegrableOn (fun x : ℝ ↦ rate * Real.exp (-rate * x)) (Real.toEReal ⁻¹' Ioo a b) volume := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ rate * Real.exp (-rate * x)) (Ioi a) volume :=
    (exp_neg_integrableOn_Ioi a hrate).const_mul rate
  exact hIoi.mono_set fun x hx ↦ EReal.coe_lt_coe_iff.mp hx.1

private lemma setIntegral_rate_mul_exp_preimage_Ioo {rate a : ℝ} {b : EReal}
    (hrate : 0 < rate) (hab : (a : EReal) < b) :
    ∫ x in Real.toEReal ⁻¹' Ioo a b, rate * Real.exp (-rate * x) =
      Real.exp (-rate * a) - expNegUpper rate b := by
  induction b with
  | bot => exact absurd hab not_lt_bot
  | coe y =>
    have hay : a < y := EReal.coe_lt_coe_iff.mp hab
    rw [EReal.preimage_coe_Ioo, expNegUpper_coe, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hay.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_neg_exp_neg_mul rate x)
        ((by fun_prop : Continuous fun x : ℝ ↦ rate * Real.exp (-rate * x)).intervalIntegrable a y)]
    ring
  | top =>
    have hpre : Real.toEReal ⁻¹' Ioo (a : EReal) ⊤ = Ioi a := by
      ext x
      simp
    have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-rate * x)) atTop (𝓝 (-0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate))).neg
    rw [hpre, expNegUpper_top,
      integral_Ioi_of_hasDerivAt_of_nonneg'
        (fun x _ ↦ hasDerivAt_neg_exp_neg_mul rate x)
        (fun x _ ↦ mul_nonneg hrate.le (Real.exp_nonneg _)) hlim]
    ring

/-- Any truncation set sandwiched between the open and closed extended intervals `(a, b)` and
`[a, b]` yields a Lebesgue-integrable `truncatedExpPDFReal` (without requiring `s` itself to be
Borel measurable). -/
theorem integrable_truncatedExpPDFReal {rate a : ℝ} {b : EReal} {s : Set ℝ}
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) :
    Integrable (truncatedExpPDFReal rate a b s) volume := by
  refine Integrable.congr ?_ (truncatedExpPDFReal_ae_eq_preimage_Ioo rate a b hs₁ hs₂).symm
  unfold truncatedExpPDFReal
  split_ifs with h
  · have hmeas : MeasurableSet (Real.toEReal ⁻¹' Ioo (a : EReal) b) :=
      (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
    have hint : IntegrableOn
        (fun y : ℝ ↦ rate * Real.exp (-rate * y) / (Real.exp (-rate * a) - expNegUpper rate b))
        (Real.toEReal ⁻¹' Ioo a b) volume :=
      (integrableOn_rate_mul_exp_preimage_Ioo (b := b) h.1).div_const _
    exact hint.integrable_indicator hmeas
  · exact integrable_zero _ _ _

/-- For `0 < rate`, `(a : EReal) < b`, and `s` sandwiched between the open and closed extended
intervals, `truncatedExpPDFReal rate a b s` integrates to `1` over `ℝ`. -/
theorem integral_truncatedExpPDFReal {rate a : ℝ} {b : EReal} {s : Set ℝ}
    (hrate : 0 < rate) (hab : (a : EReal) < b)
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) :
    ∫ x, truncatedExpPDFReal rate a b s x = 1 := by
  rw [integral_congr_ae (truncatedExpPDFReal_ae_eq_preimage_Ioo rate a b hs₁ hs₂)]
  have hmeas : MeasurableSet (Real.toEReal ⁻¹' Ioo (a : EReal) b) :=
    (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  have hfun : truncatedExpPDFReal rate a b (Real.toEReal ⁻¹' Ioo a b) =
      (Real.toEReal ⁻¹' Ioo a b).indicator
        (fun y ↦ rate * Real.exp (-rate * y) / (Real.exp (-rate * a) - expNegUpper rate b)) := by
    ext x
    rw [truncatedExpPDFReal_def, ite_eq_left ⟨hrate, hab⟩]
  rw [hfun, integral_indicator hmeas, integral_div,
    setIntegral_rate_mul_exp_preimage_Ioo hrate hab,
    div_self (sub_expNegUpper_pos hrate hab).ne']

/-- For `0 < rate`, `(a : EReal) < b`, and `s` sandwiched between the open and closed extended
intervals, the lower Lebesgue integral of `truncatedExpPDF rate a b s` equals `1`. -/
theorem lintegral_truncatedExpPDF_eq_one {rate a : ℝ} {b : EReal} {s : Set ℝ}
    (hrate : 0 < rate) (hab : (a : EReal) < b)
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) :
    ∫⁻ x, truncatedExpPDF rate a b s x = 1 := by
  have hint := integrable_truncatedExpPDFReal (rate := rate) hs₁ hs₂
  have hnn : 0 ≤ᵐ[volume] truncatedExpPDFReal rate a b s :=
    ae_of_all _ (truncatedExpPDFReal_nonneg rate a b s)
  rw [show truncatedExpPDF rate a b s = fun x ↦ ENNReal.ofReal (truncatedExpPDFReal rate a b s x)
      from funext (truncatedExpPDF_def rate a b s),
    ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_truncatedExpPDFReal hrate hab hs₁ hs₂, ENNReal.ofReal_one]

/-- `truncatedExpMeasure rate a b s` is a probability measure whenever `0 < rate`,
`(a : EReal) < b`, and `s` lies between the open and closed extended intervals. -/
theorem isProbabilityMeasure_truncatedExpMeasure {rate a : ℝ} {b : EReal} {s : Set ℝ}
    (hrate : 0 < rate) (hab : (a : EReal) < b)
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) :
    IsProbabilityMeasure (truncatedExpMeasure rate a b s) := by
  refine ⟨?_⟩
  rw [truncatedExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_truncatedExpPDF_eq_one hrate hab hs₁ hs₂

/-- Endpoint conventions do not affect `truncatedExpMeasure`: any set between the open and closed
extended intervals yields the same measure as the half-open interval `(a, b]`. -/
theorem truncatedExpMeasure_eq_preimage_Ioc (rate a : ℝ) (b : EReal) {s : Set ℝ}
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) :
    truncatedExpMeasure rate a b s = truncatedExpMeasure rate a b (Real.toEReal ⁻¹' Ioc a b) := by
  have hae₁ := truncatedExpPDFReal_ae_eq_preimage_Ioo rate a b hs₁ hs₂
  have hae₂ := truncatedExpPDFReal_ae_eq_preimage_Ioo rate a b
    (preimage_mono Ioo_subset_Ioc_self) (preimage_mono Ioc_subset_Icc_self)
  rw [truncatedExpMeasure_def, truncatedExpMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [hae₁.trans hae₂.symm] with x hx
  rw [truncatedExpPDF_def, truncatedExpPDF_def, hx]

/-- When `0 ≤ a`, `0 < rate`, `(a : EReal) < b`, and `s` lies between the open and closed extended
intervals, `truncatedExpMeasure rate a b s` coincides with Mathlib's `expMeasure rate` conditioned
on `s`. -/
theorem truncatedExpMeasure_eq_cond_expMeasure {rate a : ℝ} {b : EReal} {s : Set ℝ}
    (hrate : 0 < rate) (ha : 0 ≤ a) (hab : (a : EReal) < b)
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) :
    truncatedExpMeasure rate a b s = cond (expMeasure rate) s := by
  let U : Set ℝ := Real.toEReal ⁻¹' Ioo a b
  have hU_meas : MeasurableSet U := (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  have hU_ae_exp : s =ᵐ[expMeasure rate] U :=
    ((expMeasure rate).ae_eq_preimage_Ioc hs₁ hs₂).trans
      ((expMeasure rate).ae_eq_preimage_Ioc subset_rfl (preimage_mono Ioo_subset_Icc_self)).symm
  have hExp_eq : truncatedExpMeasure rate a b s = truncatedExpMeasure rate a b U := by
    rw [truncatedExpMeasure_eq_preimage_Ioc rate a b hs₁ hs₂,
      truncatedExpMeasure_eq_preimage_Ioc rate a b subset_rfl
        (preimage_mono Ioo_subset_Icc_self)]
  rw [hExp_eq, cond_congr_ae hU_ae_exp]
  have hexp_on_U : U.indicator (exponentialPDF rate) =
      U.indicator (fun x ↦ ENNReal.ofReal (rate * Real.exp (-rate * x))) := by
    ext x
    by_cases hx : x ∈ U
    · have hax : a < x := EReal.coe_lt_coe_iff.mp hx.1
      have hx0 : 0 ≤ x := ha.trans hax.le
      rw [indicator_of_mem hx, indicator_of_mem hx, exponentialPDF_of_nonneg hx0,
        show -(rate * x) = -rate * x by ring]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hmass : expMeasure rate U =
      ENNReal.ofReal (Real.exp (-rate * a) - expNegUpper rate b) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ hU_meas,
      ← lintegral_indicator hU_meas, hexp_on_U, lintegral_indicator hU_meas,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_rate_mul_exp_preimage_Ioo (a := a) (b := b) hrate)
        (ae_of_all _ fun x ↦ mul_nonneg hrate.le (Real.exp_nonneg _)),
      setIntegral_rate_mul_exp_preimage_Ioo hrate hab]
  have hZ_pos : 0 < Real.exp (-rate * a) - expNegUpper rate b := sub_expNegUpper_pos hrate hab
  have hpdf : truncatedExpPDF rate a b U =
      U.indicator (ENNReal.ofReal (Real.exp (-rate * a) - expNegUpper rate b)⁻¹ •
        exponentialPDF rate) := by
    ext x
    by_cases hx : x ∈ U
    · have hax : a < x := EReal.coe_lt_coe_iff.mp hx.1
      have hx0 : 0 ≤ x := ha.trans hax.le
      rw [truncatedExpPDF_def, truncatedExpPDFReal_of_mem hrate hab hx, indicator_of_mem hx,
        Pi.smul_apply, smul_eq_mul, exponentialPDF_of_nonneg hx0, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), show -(rate * x) = -rate * x by ring]
    · rw [truncatedExpPDF_def, truncatedExpPDFReal_of_notMem hx, ENNReal.ofReal_zero,
        indicator_of_notMem hx]
  have hmeas_exp : Measurable (exponentialPDF rate) :=
    (measurable_exponentialPDFReal rate).ennreal_ofReal
  rw [truncatedExpMeasure_def, hpdf, withDensity_indicator hU_meas,
    withDensity_smul _ hmeas_exp, ← restrict_withDensity hU_meas,
    ← TauCeti.Probability.expMeasure_eq_withDensity, ProbabilityTheory.cond, hmass,
    ENNReal.ofReal_inv_of_pos hZ_pos]

/-- For `0 < rate`, `(a : EReal) < b`, and `s` sandwiched between the open and closed extended
intervals, the topological support of `truncatedExpMeasure rate a b s` is the closed extended
interval `Real.toEReal ⁻¹' Icc a b`. -/
theorem support_truncatedExpMeasure {rate a : ℝ} {b : EReal} {s : Set ℝ}
    (hrate : 0 < rate) (hab : (a : EReal) < b)
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) :
    (truncatedExpMeasure rate a b s).support = Real.toEReal ⁻¹' Icc a b := by
  let U : Set ℝ := Real.toEReal ⁻¹' Ioo a b
  have hU_open : IsOpen U := isOpen_Ioo.preimage continuous_coe_real_ereal
  have hEq : truncatedExpMeasure rate a b s = truncatedExpMeasure rate a b U := by
    rw [truncatedExpMeasure_eq_preimage_Ioc rate a b hs₁ hs₂,
      truncatedExpMeasure_eq_preimage_Ioc rate a b subset_rfl
        (preimage_mono Ioo_subset_Icc_self)]
  have hsupp_pdf : Function.support (truncatedExpPDF rate a b U) = U := by
    ext x
    by_cases hx : x ∈ U
    · exact iff_of_true
        (ENNReal.ofReal_pos.mpr (truncatedExpPDFReal_pos_of_mem hrate hab hx)).ne' hx
    · have h0 : truncatedExpPDF rate a b U x = 0 := by
        rw [truncatedExpPDF_def, truncatedExpPDFReal_of_notMem hx, ENNReal.ofReal_zero]
      exact iff_of_false (not_not.mpr h0) hx
  rw [hEq, truncatedExpMeasure_def,
    Measure.support_withDensity_eq_closure
      (measurable_truncatedExpPDF rate a b hU_open.measurableSet) hU_open hsupp_pdf,
    ← EReal.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_coe_real_ereal,
    closure_Ioo hab.ne]

/-! ### 3. Extreme-drift asymptotics of Gaussian tails and truncated normal densities -/

private lemma toNNReal_ne_zero_of_pos {u : ℝ} (hu : 0 < u) : Real.toNNReal u ≠ 0 :=
  (Real.toNNReal_pos.mpr hu).ne'

/-- **Extreme-drift rescaling of the Gaussian density.** For `rate, c, y : ℝ`, the Gaussian
density with mean `-rate * t` and variance `Real.toNNReal (t + c)` at `y`, divided by
`gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) 0 / rate`, converges to
`rate * exp (-rate * y)` as `t → ∞`. -/
theorem tendsto_gaussianPDFReal_drift_div_origin (rate c y : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) y /
          (gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) 0 / rate))
      atTop (𝓝 (rate * Real.exp (-rate * y))) := by
  have harg : Tendsto (fun t : ℝ ↦ -rate * y + (2 * rate * c * y - y ^ 2) / (2 * (t + c)))
      atTop (𝓝 (-rate * y + 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
    exact Tendsto.const_mul_atTop two_pos (tendsto_id.atTop_add tendsto_const_nhds)
  rw [add_zero] at harg
  have hexp : Tendsto
      (fun t : ℝ ↦ rate * Real.exp (-rate * y + (2 * rate * c * y - y ^ 2) / (2 * (t + c))))
      atTop (𝓝 (rate * Real.exp (-rate * y))) :=
    (Real.continuous_exp.tendsto _).comp harg |>.const_mul rate
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (-c)] with t ht
  have htc : 0 < t + c := by linarith
  have hv_coe : ((Real.toNNReal (t + c) : ℝ≥0) : ℝ) = t + c := Real.coe_toNNReal (t + c) htc.le
  have hpref : (Real.sqrt (2 * Real.pi * (t + c)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  symm
  rw [gaussianPDFReal_def]
  dsimp only
  rw [hv_coe, div_div_eq_mul_div, mul_comm _ rate, mul_div_assoc]
  congr 1
  rw [mul_div_mul_left _ _ hpref, ← Real.exp_sub]
  congr 1
  field_simp [htc.ne']
  ring

/-- **Extreme-drift rescaling of the standard Gaussian upper tail.** For `rate > 0` and `c, y : ℝ`,
the standardized upper tail `gaussianQ ((y + rate * t) / √(t + c))`, divided by
`gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) 0 / rate`, converges to `exp (-rate * y)` as
`t → ∞`. -/
theorem tendsto_gaussianQ_drift_div_origin {rate : ℝ} (hrate : 0 < rate) (c y : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        gaussianQ ((y + rate * t) / Real.sqrt (t + c)) /
          (gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) 0 / rate))
      atTop (𝓝 (Real.exp (-rate * y))) := by
  let z : ℝ → ℝ := fun t ↦ (y + rate * t) / Real.sqrt (t + c)
  have hz_atTop : Tendsto z atTop atTop := by
    have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (t + c)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun t : ℝ ↦ rate * Real.sqrt (t + c)) atTop atTop :=
      Tendsto.const_mul_atTop hrate hsqrt
    have h2 : Tendsto (fun t : ℝ ↦ (y - rate * c) / Real.sqrt (t + c)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    refine (h1.atTop_add h2).congr' ?_
    filter_upwards [eventually_gt_atTop (-c)] with t ht
    have htc : 0 < t + c := by linarith
    have hs_ne : Real.sqrt (t + c) ≠ 0 := (Real.sqrt_pos.mpr htc).ne'
    dsimp only [z]
    rw [eq_div_iff hs_ne]
    calc
      (rate * Real.sqrt (t + c) + (y - rate * c) / Real.sqrt (t + c)) * Real.sqrt (t + c)
        = rate * (Real.sqrt (t + c)) ^ 2 +
            (y - rate * c) / Real.sqrt (t + c) * Real.sqrt (t + c) := by ring
      _ = rate * (t + c) + (y - rate * c) := by
          rw [Real.sq_sqrt htc.le, div_mul_cancel₀ _ hs_ne]
      _ = y + rate * t := by ring
  have h1 : Tendsto (fun t : ℝ ↦ z t * millsRatio (z t)) atTop (𝓝 1) :=
    tendsto_mul_millsRatio_atTop.comp hz_atTop
  have h2 : Tendsto (fun t : ℝ ↦ 1 + (rate * c - y) / (rate * t + y)) atTop (𝓝 (1 + 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
    exact (Tendsto.const_mul_atTop hrate tendsto_id).atTop_add tendsto_const_nhds
  rw [add_zero] at h2
  have h3 : Tendsto
      (fun t : ℝ ↦
        (gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) y /
          (gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) 0 / rate)) / rate)
      atTop (𝓝 (rate * Real.exp (-rate * y) / rate)) :=
    (tendsto_gaussianPDFReal_drift_div_origin rate c y).div_const rate
  rw [mul_div_cancel_left₀ _ hrate.ne'] at h3
  have hprod := (h1.mul h2).mul h3
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (-c), hz_atTop.eventually (eventually_gt_atTop 0)]
    with t ht hzt
  have htc : 0 < t + c := by linarith
  have hs_pos : 0 < Real.sqrt (t + c) := Real.sqrt_pos.mpr htc
  have hv_coe : ((Real.toNNReal (t + c) : ℝ≥0) : ℝ) = t + c := Real.coe_toNNReal (t + c) htc.le
  have hv_ne : Real.toNNReal (t + c) ≠ 0 := toNNReal_ne_zero_of_pos htc
  have hy_pos : 0 < y + rate * t := (div_pos_iff_of_pos_right hs_pos).mp hzt
  have hstd := TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one
    (-rate * t) (Real.toNNReal (t + c)) y
  rw [hv_coe, show y - -rate * t = y + rate * t by ring] at hstd
  have hφz : gaussianPDFReal 0 1 (z t) =
      Real.sqrt (t + c) * gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) y := by
    dsimp only [z]
    rw [hstd, mul_div_cancel₀ _ hs_pos.ne']
  have hφ0_ne : gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) 0 ≠ 0 :=
    (gaussianPDFReal_pos (-rate * t) (Real.toNNReal (t + c)) 0 hv_ne).ne'
  symm
  change gaussianQ (z t) / (gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) 0 / rate) =
    z t * millsRatio (z t) * (1 + (rate * c - y) / (rate * t + y)) *
      (gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) y /
        (gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) 0 / rate) / rate)
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, hφz]
  have hrat : 1 + (rate * c - y) / (rate * t + y) =
      rate * (t + c) / (y + rate * t) := by
    have hden : rate * t + y ≠ 0 := by linarith
    have hden' : y + rate * t ≠ 0 := by linarith
    rw [eq_div_iff hden']
    field_simp [hden]
    ring
  rw [hrat]
  have h12 : z t * millsRatio (z t) * (rate * (t + c) / (y + rate * t)) =
      millsRatio (z t) * Real.sqrt (t + c) * rate := by
    have hz_eq : z t = (y + rate * t) / Real.sqrt (t + c) := rfl
    set M := millsRatio (z t)
    calc
      z t * M * (rate * (t + c) / (y + rate * t))
        = ((y + rate * t) / Real.sqrt (t + c)) * M *
            (rate * (Real.sqrt (t + c) ^ 2) / (y + rate * t)) := by
            rw [hz_eq, Real.sq_sqrt htc.le]
      _ = M * Real.sqrt (t + c) * rate := by
            field_simp [hs_pos.ne', hy_pos.ne']
  rw [h12]
  field_simp [hrate.ne', hφ0_ne]

/-- **Extreme-drift rescaling of Gaussian interval probabilities.** For `rate > 0`,
`(a : EReal) < b`, and `s` sandwiched between the open and closed extended intervals, the Gaussian
probability `(gaussianReal (-rate * t) (Real.toNNReal (t + c))).real s` divided by
`gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) 0 / rate` converges to
`exp (-rate * a) - expNegUpper rate b` as `t → ∞`. -/
theorem tendsto_measureReal_gaussianReal_drift_div_origin {rate a : ℝ} {b : EReal} {s : Set ℝ}
    (hrate : 0 < rate) (hab : (a : EReal) < b)
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) (c : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (gaussianReal (-rate * t) (Real.toNNReal (t + c))).real s /
          (gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) 0 / rate))
      atTop (𝓝 (Real.exp (-rate * a) - expNegUpper rate b)) := by
  have hcdf_eq : ∀ {t : ℝ}, -c < t → ∀ u : ℝ,
      (gaussianReal (-rate * t) (Real.toNNReal (t + c))).real
          (Real.toEReal ⁻¹' Iic (u : EReal)) =
        1 - gaussianQ ((u + rate * t) / Real.sqrt (t + c)) := by
    intro t ht u
    have htc : 0 < t + c := by linarith
    have hv_coe : ((Real.toNNReal (t + c) : ℝ≥0) : ℝ) = t + c := Real.coe_toNNReal (t + c) htc.le
    have hv_ne : Real.toNNReal (t + c) ≠ 0 := toNNReal_ne_zero_of_pos htc
    rw [EReal.preimage_coe_Iic, ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv_ne, hv_coe,
      gaussianQ_eq_one_sub_cdf, show u - -rate * t = u + rate * t by ring]
    ring
  induction b with
  | bot => exact absurd hab not_lt_bot
  | coe y =>
    have hsub := (tendsto_gaussianQ_drift_div_origin hrate c a).sub
      (tendsto_gaussianQ_drift_div_origin hrate c y)
    rw [expNegUpper_coe]
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (-c)] with t ht
    have hv_ne : Real.toNNReal (t + c) ≠ 0 := toNNReal_ne_zero_of_pos (by linarith)
    have := nullSingletonClass_gaussianReal (μ := -rate * t) hv_ne
    rw [Measure.measureReal_eq_sub_of_preimage_Ioo_subset hab.le hs₁ hs₂,
      hcdf_eq ht y, hcdf_eq ht a]
    ring
  | top =>
    have ha_lim := tendsto_gaussianQ_drift_div_origin hrate c a
    rw [expNegUpper_top, sub_zero]
    refine ha_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (-c)] with t ht
    have hv_ne : Real.toNNReal (t + c) ≠ 0 := toNNReal_ne_zero_of_pos (by linarith)
    have := nullSingletonClass_gaussianReal (μ := -rate * t) hv_ne
    have htop : Real.toEReal ⁻¹' Iic (⊤ : EReal) = univ := by
      ext u
      simp
    rw [Measure.measureReal_eq_sub_of_preimage_Ioo_subset hab.le hs₁ hs₂,
      htop, probReal_univ, hcdf_eq ht a]
    ring

/-- **Continuous-time extreme-drift exponential limit of truncated normal densities.** For
`rate > 0`, `(a : EReal) < b`, any set `s` sandwiched between the open and closed extended
intervals, and any `c, x : ℝ`, the truncated normal density
`truncatedNormalPDFReal (-rate * t) (Real.toNNReal (t + c)) s x` converges to
`truncatedExpPDFReal rate a b s x` as `t → ∞`. -/
theorem tendsto_truncatedNormalPDFReal_atTop {rate a : ℝ} {b : EReal} {s : Set ℝ}
    (hrate : 0 < rate) (hab : (a : EReal) < b)
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) (c x : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        TauCeti.Probability.truncatedNormalPDFReal (-rate * t) (Real.toNNReal (t + c)) s x)
      atTop (𝓝 (truncatedExpPDFReal rate a b s x)) := by
  by_cases hx : x ∈ s
  · rw [truncatedExpPDFReal_of_mem hrate hab hx]
    have hnum := tendsto_gaussianPDFReal_drift_div_origin rate c x
    have hden := tendsto_measureReal_gaussianReal_drift_div_origin hrate hab hs₁ hs₂ c
    refine (hnum.div hden (sub_expNegUpper_pos hrate hab).ne').congr' ?_
    filter_upwards [eventually_gt_atTop (-c)] with t ht
    have hv_ne : Real.toNNReal (t + c) ≠ 0 := toNNReal_ne_zero_of_pos (by linarith)
    have hW_ne : gaussianPDFReal (-rate * t) (Real.toNNReal (t + c)) 0 / rate ≠ 0 :=
      div_ne_zero (gaussianPDFReal_pos (-rate * t) (Real.toNNReal (t + c)) 0 hv_ne).ne' hrate.ne'
    dsimp only [Pi.div_apply]
    rw [TauCeti.Probability.truncatedNormalPDFReal_of_mem hx, div_div_div_cancel_right₀ hW_ne]
  · rw [truncatedExpPDFReal_of_notMem hx]
    exact tendsto_const_nhds.congr fun t ↦
      (TauCeti.Probability.truncatedNormalPDFReal_of_notMem hx).symm

/-- **Sequential extreme-drift exponential limit of truncated normal densities.** For `rate > 0`,
`(a : EReal) < b`, any set `s` sandwiched between the open and closed extended intervals, and any
`c, x : ℝ`, `truncatedNormalPDFReal (-rate * n) (Real.toNNReal (n + c)) s x` converges to
`truncatedExpPDFReal rate a b s x` as `n → ∞`. -/
theorem tendsto_truncatedNormalPDFReal_natCast {rate a : ℝ} {b : EReal} {s : Set ℝ}
    (hrate : 0 < rate) (hab : (a : EReal) < b)
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) (c x : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        TauCeti.Probability.truncatedNormalPDFReal (-rate * (n : ℝ))
          (Real.toNNReal ((n : ℝ) + c)) s x)
      atTop (𝓝 (truncatedExpPDFReal rate a b s x)) :=
  (tendsto_truncatedNormalPDFReal_atTop hrate hab hs₁ hs₂ c x).comp tendsto_natCast_atTop_atTop

/-- Unit-rate sequential limit of `truncatedNormalPDFReal (-(n : ℝ)) (Real.toNNReal (n + c))` on
the half-open bounded interval `[a, b)` (`a < b`). -/
theorem tendsto_truncatedNormalPDFReal_neg_natCast_Ico {a b : ℝ} (hab : a < b) (c x : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        TauCeti.Probability.truncatedNormalPDFReal (-(n : ℝ))
          (Real.toNNReal ((n : ℝ) + c)) (Ico a b) x)
      atTop
      (𝓝 ((Ico a b).indicator (fun y ↦ Real.exp (-y) / (Real.exp (-a) - Real.exp (-b))) x)) := by
  have h := tendsto_truncatedNormalPDFReal_natCast (s := Ico a b) one_pos
    (EReal.coe_lt_coe_iff.mpr hab)
    (by rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Ico_self)
    (by rw [EReal.preimage_coe_Icc]; exact Ico_subset_Icc_self) c x
  rw [truncatedExpPDFReal_one_coe_eq_indicator hab] at h
  simpa only [neg_one_mul] using h

/-- Pointwise on `[a, b)`, `truncatedNormalPDFReal (-(n : ℝ)) (Real.toNNReal (n + c)) (Ico a b) x`
converges to `exp (-x) / (exp (-a) - exp (-b))`. -/
theorem tendsto_truncatedNormalPDFReal_neg_natCast_Ico_of_mem {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Ico a b) (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        TauCeti.Probability.truncatedNormalPDFReal (-(n : ℝ))
          (Real.toNNReal ((n : ℝ) + c)) (Ico a b) x)
      atTop (𝓝 (Real.exp (-x) / (Real.exp (-a) - Real.exp (-b)))) := by
  simpa only [indicator_of_mem hx] using tendsto_truncatedNormalPDFReal_neg_natCast_Ico hab c x

/-- Unit-rate sequential limit of `truncatedNormalPDFReal (-(n : ℝ)) (Real.toNNReal (n + c))` on
the half-open bounded interval `(a, b]` (`a < b`). -/
theorem tendsto_truncatedNormalPDFReal_neg_natCast_Ioc {a b : ℝ} (hab : a < b) (c x : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        TauCeti.Probability.truncatedNormalPDFReal (-(n : ℝ))
          (Real.toNNReal ((n : ℝ) + c)) (Ioc a b) x)
      atTop
      (𝓝 ((Ioc a b).indicator (fun y ↦ Real.exp (-y) / (Real.exp (-a) - Real.exp (-b))) x)) := by
  have h := tendsto_truncatedNormalPDFReal_natCast (s := Ioc a b) one_pos
    (EReal.coe_lt_coe_iff.mpr hab)
    (by rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Ioc_self)
    (by rw [EReal.preimage_coe_Icc]; exact Ioc_subset_Icc_self) c x
  rw [truncatedExpPDFReal_one_coe_eq_indicator hab] at h
  simpa only [neg_one_mul] using h

/-- Pointwise on `(a, b]`, `truncatedNormalPDFReal (-(n : ℝ)) (Real.toNNReal (n + c)) (Ioc a b) x`
converges to `exp (-x) / (exp (-a) - exp (-b))`. -/
theorem tendsto_truncatedNormalPDFReal_neg_natCast_Ioc_of_mem {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Ioc a b) (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        TauCeti.Probability.truncatedNormalPDFReal (-(n : ℝ))
          (Real.toNNReal ((n : ℝ) + c)) (Ioc a b) x)
      atTop (𝓝 (Real.exp (-x) / (Real.exp (-a) - Real.exp (-b)))) := by
  simpa only [indicator_of_mem hx] using tendsto_truncatedNormalPDFReal_neg_natCast_Ioc hab c x

/-- Unit-rate sequential limit of `truncatedNormalPDFReal (-(n : ℝ)) (Real.toNNReal (n + c))` on
the closed upper ray `[a, ∞)`. -/
theorem tendsto_truncatedNormalPDFReal_neg_natCast_Ici (a c x : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        TauCeti.Probability.truncatedNormalPDFReal (-(n : ℝ))
          (Real.toNNReal ((n : ℝ) + c)) (Ici a) x)
      atTop (𝓝 ((Ici a).indicator (fun y ↦ Real.exp (-(y - a))) x)) := by
  have h := tendsto_truncatedNormalPDFReal_natCast (s := Ici a) one_pos (EReal.coe_lt_top a)
    (fun y hy ↦ (EReal.coe_lt_coe_iff.mp hy.1).le)
    (fun y (hy : a ≤ y) ↦ ⟨EReal.coe_le_coe_iff.mpr hy, le_top⟩) c x
  rw [truncatedExpPDFReal_one_top_eq_indicator] at h
  simpa only [neg_one_mul] using h

/-- Pointwise on `[a, ∞)`, `truncatedNormalPDFReal (-(n : ℝ)) (Real.toNNReal (n + c)) (Ici a) x`
converges to `exp (-(x - a))`. -/
theorem tendsto_truncatedNormalPDFReal_neg_natCast_Ici_of_mem {a x : ℝ} (hx : a ≤ x) (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        TauCeti.Probability.truncatedNormalPDFReal (-(n : ℝ))
          (Real.toNNReal ((n : ℝ) + c)) (Ici a) x)
      atTop (𝓝 (Real.exp (-(x - a)))) := by
  simpa only [indicator_of_mem (s := Ici a) hx] using
    tendsto_truncatedNormalPDFReal_neg_natCast_Ici a c x

/-- Unit-rate sequential limit of `truncatedNormalPDFReal (-(n : ℝ)) (Real.toNNReal (n + c))` on
the open upper ray `(a, ∞)`. -/
theorem tendsto_truncatedNormalPDFReal_neg_natCast_Ioi (a c x : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        TauCeti.Probability.truncatedNormalPDFReal (-(n : ℝ))
          (Real.toNNReal ((n : ℝ) + c)) (Ioi a) x)
      atTop (𝓝 ((Ioi a).indicator (fun y ↦ Real.exp (-(y - a))) x)) := by
  have h := tendsto_truncatedNormalPDFReal_natCast (s := Ioi a) one_pos (EReal.coe_lt_top a)
    (fun y hy ↦ EReal.coe_lt_coe_iff.mp hy.1)
    (fun y (hy : a < y) ↦ ⟨EReal.coe_le_coe_iff.mpr hy.le, le_top⟩) c x
  rw [truncatedExpPDFReal_one_top_eq_indicator] at h
  simpa only [neg_one_mul] using h

/-- Pointwise on `(a, ∞)`, `truncatedNormalPDFReal (-(n : ℝ)) (Real.toNNReal (n + c)) (Ioi a) x`
converges to `exp (-(x - a))`. -/
theorem tendsto_truncatedNormalPDFReal_neg_natCast_Ioi_of_mem {a x : ℝ} (hx : a < x) (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        TauCeti.Probability.truncatedNormalPDFReal (-(n : ℝ))
          (Real.toNNReal ((n : ℝ) + c)) (Ioi a) x)
      atTop (𝓝 (Real.exp (-(x - a)))) := by
  simpa only [indicator_of_mem (s := Ioi a) hx] using
    tendsto_truncatedNormalPDFReal_neg_natCast_Ioi a c x

/-! ### 4. `L¹` convergence and finite-product density convergence -/

private lemma integrable_truncatedNormalPDFReal_of_sandwiched (m : ℝ) (v : ℝ≥0) {l r : EReal}
    {s : Set ℝ} (hs₁ : Real.toEReal ⁻¹' Ioo l r ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc l r) :
    Integrable (TauCeti.Probability.truncatedNormalPDFReal m v s) volume := by
  let U : Set ℝ := Real.toEReal ⁻¹' Ioo l r
  have hU_meas : MeasurableSet U := (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  have hU_int : Integrable
      (fun x ↦ U.indicator (gaussianPDFReal m v) x / (gaussianReal m v).real s) volume :=
    ((integrable_gaussianPDFReal m v).indicator hU_meas).div_const _
  refine hU_int.congr ?_
  filter_upwards [ae_eq_preimage_Ioo_volume hs₁ hs₂] with x hx
  have hmem : x ∈ s ↔ x ∈ U := hx
  rw [TauCeti.Probability.truncatedNormalPDFReal_def]
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs, indicator_of_mem (hmem.mp hxs)]
  · have hxu : x ∉ U := fun hu ↦ hxs (hmem.mpr hu)
    rw [indicator_of_notMem hxs, indicator_of_notMem hxu]

private lemma integral_truncatedNormalPDFReal_eq_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {l r : EReal}
    {s : Set ℝ} (hlr : l < r) (hs₁ : Real.toEReal ⁻¹' Ioo l r ⊆ s)
    (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc l r) :
    ∫ x, TauCeti.Probability.truncatedNormalPDFReal m v s x = 1 := by
  let U : Set ℝ := Real.toEReal ⁻¹' Ioo l r
  have hU_meas : MeasurableSet U := (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  have := nullSingletonClass_gaussianReal (μ := m) hv
  have hU_ae_gauss : s =ᵐ[gaussianReal m v] U :=
    ((gaussianReal m v).ae_eq_preimage_Ioc hs₁ hs₂).trans
      ((gaussianReal m v).ae_eq_preimage_Ioc subset_rfl (preimage_mono Ioo_subset_Icc_self)).symm
  have hmass_eq : (gaussianReal m v).real s = (gaussianReal m v).real U :=
    measureReal_congr hU_ae_gauss
  have hmass_pos : 0 < (gaussianReal m v).real U :=
    TauCeti.Probability.measureReal_gaussianReal_pos m hv hlr subset_rfl
  have hae : TauCeti.Probability.truncatedNormalPDFReal m v s =ᵐ[volume]
      fun x ↦ U.indicator (gaussianPDFReal m v) x / (gaussianReal m v).real U := by
    filter_upwards [ae_eq_preimage_Ioo_volume hs₁ hs₂] with x hx
    have hmem : x ∈ s ↔ x ∈ U := hx
    rw [TauCeti.Probability.truncatedNormalPDFReal_def, hmass_eq]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, indicator_of_mem (hmem.mp hxs)]
    · have hxu : x ∉ U := fun hu ↦ hxs (hmem.mpr hu)
      rw [indicator_of_notMem hxs, indicator_of_notMem hxu]
  have hgauss_int : (gaussianReal m v).real U = ∫ x in U, gaussianPDFReal m v x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral m hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg hU_meas fun x _ ↦ gaussianPDFReal_nonneg m v x)]
  rw [integral_congr_ae hae, integral_div, integral_indicator hU_meas, ← hgauss_int,
    div_self hmass_pos.ne']

/-- **Continuous-time `L¹(ℝ)` convergence of extreme-drift truncated normal densities.** By
Scheffé's lemma, `∫ x, ‖truncatedNormalPDFReal (-rate * t) (Real.toNNReal (t + c)) s x -
truncatedExpPDFReal rate a b s x‖` converges to `0` as `t → ∞`. -/
theorem tendsto_integral_norm_sub_truncatedNormalPDFReal_atTop {rate a : ℝ} {b : EReal}
    {s : Set ℝ} (hrate : 0 < rate) (hab : (a : EReal) < b)
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) (c : ℝ) :
    Tendsto
      (fun t : ℝ ↦ ∫ x,
        ‖TauCeti.Probability.truncatedNormalPDFReal (-rate * t) (Real.toNNReal (t + c)) s x -
          truncatedExpPDFReal rate a b s x‖)
      atTop (𝓝 0) := by
  refine MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral
    (fun t ↦ integrable_truncatedNormalPDFReal_of_sandwiched _ _ hs₁ hs₂)
    (integrable_truncatedExpPDFReal hs₁ hs₂)
    (fun t ↦ ae_of_all _
      (TauCeti.Probability.truncatedNormalPDFReal_nonneg (-rate * t) (Real.toNNReal (t + c)) s))
    (ae_of_all _ fun x ↦ tendsto_truncatedNormalPDFReal_atTop hrate hab hs₁ hs₂ c x) ?_
  rw [integral_truncatedExpPDFReal hrate hab hs₁ hs₂]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (-c)] with t ht
  exact (integral_truncatedNormalPDFReal_eq_one (-rate * t)
    (toNNReal_ne_zero_of_pos (by linarith)) hab hs₁ hs₂).symm

/-- **Sequential `L¹(ℝ)` convergence of extreme-drift truncated normal densities.** As `n → ∞`,
`∫ x, ‖truncatedNormalPDFReal (-rate * n) (Real.toNNReal (n + c)) s x -
truncatedExpPDFReal rate a b s x‖ → 0`. -/
theorem tendsto_integral_norm_sub_truncatedNormalPDFReal_natCast {rate a : ℝ} {b : EReal}
    {s : Set ℝ} (hrate : 0 < rate) (hab : (a : EReal) < b)
    (hs₁ : Real.toEReal ⁻¹' Ioo a b ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc a b) (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ∫ x,
        ‖TauCeti.Probability.truncatedNormalPDFReal (-rate * (n : ℝ))
            (Real.toNNReal ((n : ℝ) + c)) s x -
          truncatedExpPDFReal rate a b s x‖)
      atTop (𝓝 0) :=
  (tendsto_integral_norm_sub_truncatedNormalPDFReal_atTop hrate hab hs₁ hs₂ c).comp
    tendsto_natCast_atTop_atTop

/-- At positive variance, the pointwise support of `TauCeti.Probability.truncatedNormalPDFReal` on
any set containing a nondegenerate open interval `(l, r)` equals `s`. -/
theorem support_truncatedNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {l r : EReal} {s : Set ℝ}
    (hlr : l < r) (hs₁ : Real.toEReal ⁻¹' Ioo l r ⊆ s) :
    Function.support (TauCeti.Probability.truncatedNormalPDFReal m v s) = s := by
  have hmass : 0 < (gaussianReal m v).real s :=
    TauCeti.Probability.measureReal_gaussianReal_pos m hv hlr hs₁
  ext x
  by_cases hx : x ∈ s
  · have hpos : 0 < TauCeti.Probability.truncatedNormalPDFReal m v s x := by
      rw [TauCeti.Probability.truncatedNormalPDFReal_of_mem hx]
      exact div_pos (gaussianPDFReal_pos m v x hv) hmass
    exact iff_of_true hpos.ne' hx
  · exact iff_of_false (not_not.mpr (TauCeti.Probability.truncatedNormalPDFReal_of_notMem hx)) hx

/-- The pointwise support of a finite coordinatewise product of truncated exponential densities is
the Cartesian product `Set.univ.pi s`. -/
theorem support_prod_truncatedExpPDFReal {ι : Type*} [Fintype ι] {rate a : ι → ℝ}
    {b : ι → EReal} (hrate : ∀ i, 0 < rate i) (hab : ∀ i, (a i : EReal) < b i) (s : ι → Set ℝ) :
    Function.support
        (fun x : ι → ℝ ↦ ∏ i, truncatedExpPDFReal (rate i) (a i) (b i) (s i) (x i)) =
      Set.univ.pi s := by
  ext x
  rw [Function.mem_support, Set.mem_univ_pi, Finset.prod_ne_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi : x i ∈ Function.support (truncatedExpPDFReal (rate i) (a i) (b i) (s i)) :=
      h i (Finset.mem_univ i)
    rwa [support_truncatedExpPDFReal (hrate i) (hab i) (s i)] at hi
  · have hmem : x i ∈ Function.support (truncatedExpPDFReal (rate i) (a i) (b i) (s i)) := by
      rw [support_truncatedExpPDFReal (hrate i) (hab i) (s i)]
      exact h i
    exact hmem

/-- At positive variance in every coordinate, the pointwise support of a finite coordinatewise
product of truncated normal densities is `Set.univ.pi s`. -/
theorem support_prod_truncatedNormalPDFReal {ι : Type*} [Fintype ι] (m : ι → ℝ) {v : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) {l r : ι → EReal} {s : ι → Set ℝ} (hlr : ∀ i, l i < r i)
    (hs₁ : ∀ i, Real.toEReal ⁻¹' Ioo (l i) (r i) ⊆ s i) :
    Function.support
        (fun x : ι → ℝ ↦
          ∏ i, TauCeti.Probability.truncatedNormalPDFReal (m i) (v i) (s i) (x i)) =
      Set.univ.pi s := by
  ext x
  rw [Function.mem_support, Set.mem_univ_pi, Finset.prod_ne_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi :
        x i ∈ Function.support (TauCeti.Probability.truncatedNormalPDFReal (m i) (v i) (s i)) :=
      h i (Finset.mem_univ i)
    rwa [support_truncatedNormalPDFReal (m i) (hv i) (hlr i) (hs₁ i)] at hi
  · have hmem :
        x i ∈ Function.support (TauCeti.Probability.truncatedNormalPDFReal (m i) (v i) (s i)) := by
      rw [support_truncatedNormalPDFReal (m i) (hv i) (hlr i) (hs₁ i)]
      exact h i
    exact hmem

/-- Whenever `0 < t + c i` holds for every coordinate `i`, the finite-product extreme-drift
truncated normal density and the limiting finite-product truncated exponential density have
identical pointwise `Function.support` equal to `Set.univ.pi s`. -/
theorem support_prod_truncatedNormalPDFReal_eq_truncatedExpPDFReal {ι : Type*} [Fintype ι]
    {rate a c : ι → ℝ} {b : ι → EReal} {s : ι → Set ℝ}
    (hrate : ∀ i, 0 < rate i) (hab : ∀ i, (a i : EReal) < b i)
    (hs₁ : ∀ i, Real.toEReal ⁻¹' Ioo (a i) (b i) ⊆ s i)
    {t : ℝ} (ht : ∀ i, 0 < t + c i) :
    Function.support
        (fun x : ι → ℝ ↦
          ∏ i, TauCeti.Probability.truncatedNormalPDFReal (-rate i * t)
            (Real.toNNReal (t + c i)) (s i) (x i)) =
      Function.support
        (fun x : ι → ℝ ↦ ∏ i, truncatedExpPDFReal (rate i) (a i) (b i) (s i) (x i)) := by
  rw [support_prod_truncatedNormalPDFReal (fun i ↦ -rate i * t)
      (fun i ↦ toNNReal_ne_zero_of_pos (ht i)) hab hs₁,
    support_prod_truncatedExpPDFReal hrate hab s]

/-- **Pointwise convergence of finite-product extreme-drift truncated normal densities.** On a
finite index type `ι`, the coordinatewise product of extreme-drift truncated normal densities
converges pointwise at every `x : ι → ℝ` to the product of the corresponding truncated exponential
densities. -/
theorem tendsto_prod_truncatedNormalPDFReal_natCast {ι : Type*} [Fintype ι]
    {rate a c : ι → ℝ} {b : ι → EReal} {s : ι → Set ℝ}
    (hrate : ∀ i, 0 < rate i) (hab : ∀ i, (a i : EReal) < b i)
    (hs₁ : ∀ i, Real.toEReal ⁻¹' Ioo (a i) (b i) ⊆ s i)
    (hs₂ : ∀ i, s i ⊆ Real.toEReal ⁻¹' Icc (a i) (b i)) (x : ι → ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ∏ i, TauCeti.Probability.truncatedNormalPDFReal (-rate i * (n : ℝ))
          (Real.toNNReal ((n : ℝ) + c i)) (s i) (x i))
      atTop
      (𝓝 (∏ i, truncatedExpPDFReal (rate i) (a i) (b i) (s i) (x i))) := by
  classical
  refine Finset.induction_on Finset.univ (by simp) fun i u hi ih ↦ ?_
  simp_rw [Finset.prod_insert hi]
  exact (tendsto_truncatedNormalPDFReal_natCast (hrate i) (hab i) (hs₁ i) (hs₂ i) (c i) (x i)).mul
    ih

/-- **`L¹(ℝ^ι)` convergence of finite-product extreme-drift truncated normal densities.** On a
finite index type `ι`, the coordinatewise product of extreme-drift truncated normal densities
converges in `L¹` with respect to product Lebesgue measure `volume` on `ι → ℝ` to the product of
the truncated exponential densities. -/
theorem tendsto_integral_norm_sub_prod_truncatedNormalPDFReal_natCast {ι : Type*} [Fintype ι]
    {rate a c : ι → ℝ} {b : ι → EReal} {s : ι → Set ℝ}
    (hrate : ∀ i, 0 < rate i) (hab : ∀ i, (a i : EReal) < b i)
    (hs₁ : ∀ i, Real.toEReal ⁻¹' Ioo (a i) (b i) ⊆ s i)
    (hs₂ : ∀ i, s i ⊆ Real.toEReal ⁻¹' Icc (a i) (b i)) :
    Tendsto
      (fun n : ℕ ↦ ∫ x : ι → ℝ,
        ‖(∏ i, TauCeti.Probability.truncatedNormalPDFReal (-rate i * (n : ℝ))
            (Real.toNNReal ((n : ℝ) + c i)) (s i) (x i)) -
          ∏ i, truncatedExpPDFReal (rate i) (a i) (b i) (s i) (x i)‖)
      atTop (𝓝 0) := by
  refine MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral
    (fun n ↦ MeasureTheory.Integrable.fintype_prod fun i ↦
      integrable_truncatedNormalPDFReal_of_sandwiched _ _ (hs₁ i) (hs₂ i))
    (MeasureTheory.Integrable.fintype_prod fun i ↦
      integrable_truncatedExpPDFReal (hs₁ i) (hs₂ i))
    (fun n ↦ ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦
      TauCeti.Probability.truncatedNormalPDFReal_nonneg _ _ _ _)
    (ae_of_all _ fun x ↦ tendsto_prod_truncatedNormalPDFReal_natCast hrate hab hs₁ hs₂ x) ?_
  have hg_one :
      (∫ x : ι → ℝ, ∏ i, truncatedExpPDFReal (rate i) (a i) (b i) (s i) (x i)) = 1 := by
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_eq_one fun i _ ↦
      integral_truncatedExpPDFReal (hrate i) (hab i) (hs₁ i) (hs₂ i)
  rw [hg_one]
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i : ι, -(c i) < (n : ℝ) :=
    eventually_all.mpr fun i ↦ tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-(c i)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  symm
  refine Finset.prod_eq_one fun i _ ↦ ?_
  exact integral_truncatedNormalPDFReal_eq_one (-rate i * (n : ℝ))
    (toNNReal_ne_zero_of_pos (by linarith [hn i])) (hab i) (hs₁ i) (hs₂ i)

/-! ### 5. Standard exponential benchmark and zero-drift uniform contrast -/

/-- At `rate = 1`, `a = 0`, `b = ⊤`, and `s = Ici 0`, `truncatedExpPDFReal` equals `exp (-x)` for
all `x ≥ 0`. -/
theorem truncatedExpPDFReal_one_zero_top_Ici {x : ℝ} (hx : 0 ≤ x) :
    truncatedExpPDFReal 1 0 ⊤ (Ici 0) x = Real.exp (-x) := by
  simpa using truncatedExpPDFReal_one_top (a := 0) (s := Ici 0) hx

/-- At `rate = 1`, `a = 0`, `b = ⊤`, and `s = Ici 0`, `truncatedExpMeasure` recovers Mathlib's
standard exponential distribution `expMeasure 1`. -/
theorem truncatedExpMeasure_one_zero_top_Ici :
    truncatedExpMeasure 1 0 ⊤ (Ici 0) = expMeasure 1 := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hcond := truncatedExpMeasure_eq_cond_expMeasure (rate := 1) (a := 0) (b := ⊤) (s := Ici 0)
    one_pos le_rfl (EReal.coe_lt_top 0)
    (fun y hy ↦ (EReal.coe_lt_coe_iff.mp hy.1).le)
    (fun y (hy : 0 ≤ y) ↦ ⟨EReal.coe_le_coe_iff.mpr hy, le_top⟩)
  have hae : (Ici (0 : ℝ) : Set ℝ) =ᵐ[expMeasure 1] univ := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    simp only [mem_Ici, mem_univ, iff_true]
    exact hx.le
  rw [hcond, cond_congr_ae hae, cond_univ]

/-- **Zero-drift contrast on `[0, 1)`.** With zero mean `0` and growing variance `(n : ℝ≥0)` on
`[0, 1)`, `truncatedNormalPDFReal 0 n (Ico 0 1) x` converges as `n → ∞` to the uniform density
`(Ico 0 1).indicator 1 x` rather than a truncated exponential density, demonstrating that the
linear negative drift `-rate * n` is indispensable. -/
theorem tendsto_truncatedNormalPDFReal_zero_drift_Ico (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ TauCeti.Probability.truncatedNormalPDFReal 0 (n : ℝ≥0) (Ico 0 1) x)
      atTop (𝓝 ((Ico (0 : ℝ) 1).indicator 1 x)) := by
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hnum : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * gaussianPDFReal 0 (n : ℝ≥0) x)
        atTop (𝓝 (gaussianPDFReal 0 1 0)) := by
      have hexp : Tendsto (fun n : ℕ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / (2 * n)))
          atTop (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 0)) := by
        refine ((Real.continuous_exp.tendsto 0).comp ?_).const_mul _
        exact tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
      rw [Real.exp_zero, mul_one, ← gaussianPDFReal_zero_one_zero] at hexp
      refine hexp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      symm
      rw [gaussianPDFReal_def]
      dsimp only
      rw [NNReal.coe_natCast, sub_zero, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        mul_inv]
      calc
        Real.sqrt (n : ℝ) *
            (((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) *
              Real.exp (-x ^ 2 / (2 * (n : ℝ))))
          = (Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / (2 * (n : ℝ)))) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / (2 * (n : ℝ))) := by
              rw [mul_inv_cancel₀ hs_ne, one_mul]
        _ = gaussianPDFReal 0 1 0 * Real.exp (-x ^ 2 / (2 * (n : ℝ))) := by
              rw [gaussianPDFReal_zero_one_zero]
    have hden :
        Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (gaussianReal 0 (n : ℝ≥0)).real (Ico 0 1))
          atTop (𝓝 (gaussianPDFReal 0 1 0)) := by
      have hderiv :=
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0).tendsto_slope_zero_right
      have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
      have hcomp := hderiv.comp hinv
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hn_ne
          (by norm_num : (0 : ℝ) ≤ 1) Ioo_subset_Ico_self Ico_subset_Icc_self]
      dsimp only [Function.comp_def]
      simp only [NNReal.coe_natCast, sub_zero, zero_add, zero_div, one_div, smul_eq_mul, inv_inv]
    have hφ0_ne : gaussianPDFReal 0 1 0 ≠ 0 := (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'
    have hdiv := hnum.div hden hφ0_ne
    rw [div_self hφ0_ne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    dsimp only [Pi.div_apply]
    rw [TauCeti.Probability.truncatedNormalPDFReal_of_mem hx, mul_div_mul_left _ _ hs_ne]
  · rw [indicator_of_notMem hx]
    exact tendsto_const_nhds.congr fun n ↦
      (TauCeti.Probability.truncatedNormalPDFReal_of_notMem hx).symm

/-- The uniform density `(Ico 0 1).indicator 1` on `[0, 1)` differs from
`truncatedExpPDFReal rate 0 1 (Ico 0 1)` for every real parameter `rate`. -/
theorem indicator_Ico_zero_one_ne_truncatedExpPDFReal (rate : ℝ) :
    (Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ) ≠
      truncatedExpPDFReal rate 0 (1 : ℝ) (Ico 0 1) := by
  intro hEq
  have h0_mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have h0_val := congr_fun hEq 0
  rw [indicator_of_mem h0_mem, Pi.one_apply] at h0_val
  rcases le_or_gt rate 0 with hrate | hrate
  · rw [truncatedExpPDFReal_of_nonpos_rate hrate] at h0_val
    norm_num at h0_val
  · have hhalf_mem : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
    have hhalf_val := congr_fun hEq (1 / 2)
    rw [indicator_of_mem hhalf_mem, Pi.one_apply] at hhalf_val
    have h01 : (0 : EReal) < ((1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr zero_lt_one
    rw [truncatedExpPDFReal_of_mem hrate h01 h0_mem] at h0_val
    rw [truncatedExpPDFReal_of_mem hrate h01 hhalf_mem] at hhalf_val
    have hZ_ne : (Real.exp (-rate * 0) - expNegUpper rate (1 : ℝ)) ≠ 0 :=
      (sub_expNegUpper_pos hrate h01).ne'
    have hmul : rate * Real.exp (-rate * 0) = rate * Real.exp (-rate * (1 / 2)) := by
      have h1 : rate * Real.exp (-rate * 0) / (Real.exp (-rate * 0) - expNegUpper rate (1 : ℝ)) =
          rate * Real.exp (-rate * (1 / 2)) /
            (Real.exp (-rate * 0) - expNegUpper rate (1 : ℝ)) := by
        rw [← h0_val, ← hhalf_val]
      exact (div_left_inj₀ hZ_ne).mp h1
    rw [mul_zero, Real.exp_zero, mul_one] at hmul
    have hexp_one : Real.exp (-rate * (1 / 2)) = 1 :=
      mul_left_cancel₀ hrate.ne' (by linarith)
    have hneg : -rate * (1 / 2) < 0 := by linarith
    exact (Real.exp_lt_one_iff.mpr hneg).ne hexp_one

end ProbabilityTheory

end
