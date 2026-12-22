module

public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.SteinMethod.NormalEquation.Characterization
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# The Zero-Bias Transformation: Definitions, Moments, Fixed Points, and Equivariance

Goldstein and Reinert's zero-bias transformation for centered square-integrable Borel probability
measures on `ℝ`: the zero-bias relation, the canonical Lebesgue density construction, existence and
uniqueness, raw and absolute moment transfer formulas, the Gaussian fixed-point characterization,
the explicit symmetric Rademacher calculation and non-vacuity witnesses, and scale equivariance.

## Main declarations

* `ProbabilityTheory.IsZeroBiasMeasure`, `ProbabilityTheory.HasZeroBiasLaw`,
  `ProbabilityTheory.zeroBiasDensity`, `ProbabilityTheory.zeroBiasMeasure`: zero-bias relation and
  canonical Lebesgue density construction.
* `ProbabilityTheory.zeroBiasDensity_eq_div_setIntegral_Ioi`,
  `ProbabilityTheory.zeroBiasDensity_eq_neg_div_setIntegral_Iic`,
  `ProbabilityTheory.zeroBiasDensity_nonneg`, `ProbabilityTheory.measurable_zeroBiasDensity`,
  `ProbabilityTheory.integrable_zeroBiasDensity`, `ProbabilityTheory.integral_zeroBiasDensity`,
  `ProbabilityTheory.isProbabilityMeasure_zeroBiasMeasure`: tail formulas, positivity,
  measurability, and unit mass.
* `ProbabilityTheory.integrable_abs_pow_zeroBiasMeasure`,
  `ProbabilityTheory.integral_abs_pow_zeroBiasMeasure`,
  `ProbabilityTheory.integral_pow_zeroBiasMeasure`,
  `ProbabilityTheory.integral_abs_zeroBiasMeasure`,
  `ProbabilityTheory.integral_id_zeroBiasMeasure`: moment transfer identities.
* `ProbabilityTheory.isZeroBiasMeasure_zeroBiasMeasure`,
  `ProbabilityTheory.IsZeroBiasMeasure.eq_zeroBiasMeasure`,
  `ProbabilityTheory.isZeroBiasMeasure_iff_eq_zeroBiasMeasure`: existence and uniqueness.
* `ProbabilityTheory.isZeroBiasMeasure_gaussianReal_self`,
  `ProbabilityTheory.zeroBiasMeasure_gaussianReal`,
  `ProbabilityTheory.zeroBiasMeasure_gaussianReal_zero`,
  `ProbabilityTheory.zeroBiasMeasure_eq_self_iff_eq_gaussianReal`: Gaussian fixed-point
  characterization.
* `ProbabilityTheory.zeroBiasMeasure_rademacher`,
  `ProbabilityTheory.zeroBiasMeasure_rademacher_ne_self`,
  `ProbabilityTheory.exists_isZeroBiasMeasure`, `ProbabilityTheory.exists_not_isZeroBiasMeasure`,
  `ProbabilityTheory.exists_zeroBiasMeasure_eq_self`,
  `ProbabilityTheory.exists_zeroBiasMeasure_ne_self`: Rademacher transform and non-vacuity
  witnesses.
* `ProbabilityTheory.IsZeroBiasMeasure.map_const_mul`,
  `ProbabilityTheory.zeroBiasMeasure_map_const_mul`: scale equivariance.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal MeasureTheory NNReal Topology

namespace ProbabilityTheory
/-! ### Zero-Bias Distribution and Explicit Lebesgue Density -/
section Definitions
/-- A Borel probability measure `ν` on `ℝ` is a zero-bias distribution of a Borel probability
measure `μ` on `ℝ` if `μ` is square-integrable with mean `0` and positive variance
`σ² = ∫ x, x ^ 2 ∂μ > 0`, and `∫ x, x * f x ∂μ = σ² * ∫ y, deriv f y ∂ν` for every `f ∈ C¹(ℝ)` with
bounded derivative. -/
def IsZeroBiasMeasure (μ ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ MemLp id 2 μ ∧
    ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ ∧
    ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
      ∫ x, x * f x ∂μ = (∫ x, x ^ 2 ∂μ) * ∫ y, deriv f y ∂ν

/-- Definitional equation for the zero-bias measure relation `IsZeroBiasMeasure`. -/
lemma isZeroBiasMeasure_def (μ ν : Measure ℝ) :
    IsZeroBiasMeasure μ ν = (IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ MemLp id 2 μ ∧
      ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
        (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ x, x * f x ∂μ = (∫ x, x ^ 2 ∂μ) * ∫ y, deriv f y ∂ν) := rfl

/-- Unfolding characterization of `IsZeroBiasMeasure μ ν`. -/
@[simp, grind =] theorem isZeroBiasMeasure_iff {μ ν : Measure ℝ} :
    IsZeroBiasMeasure μ ν ↔ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ MemLp id 2 μ ∧
      ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
        (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ x, x * f x ∂μ = (∫ x, x ^ 2 ∂μ) * ∫ y, deriv f y ∂ν :=
  Iff.rfl

/-- Random-variable zero-bias relation: `W'` under `P'` has the zero-bias law of `W` under `P` if
both maps are a.e.-measurable and `P'.map W'` is a zero-bias distribution of `P.map W`. -/
def HasZeroBiasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (W : Ω → ℝ) (P : Measure Ω) (W' : Ω' → ℝ) (P' : Measure Ω') : Prop :=
  AEMeasurable W P ∧ AEMeasurable W' P' ∧ IsZeroBiasMeasure (P.map W) (P'.map W')

/-- Definitional equation for the random-variable zero-bias relation `HasZeroBiasLaw`. -/
lemma hasZeroBiasLaw_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (W : Ω → ℝ) (P : Measure Ω) (W' : Ω' → ℝ) (P' : Measure Ω') :
    HasZeroBiasLaw W P W' P' =
      (AEMeasurable W P ∧ AEMeasurable W' P' ∧ IsZeroBiasMeasure (P.map W) (P'.map W')) := rfl

/-- Unfolding characterization of `HasZeroBiasLaw W P W' P'`. -/
@[simp, grind =] theorem hasZeroBiasLaw_iff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {W : Ω → ℝ} {P : Measure Ω} {W' : Ω' → ℝ} {P' : Measure Ω'} :
    HasZeroBiasLaw W P W' P' ↔
      AEMeasurable W P ∧ AEMeasurable W' P' ∧ IsZeroBiasMeasure (P.map W) (P'.map W') := Iff.rfl

/-- Canonical zero-bias Lebesgue density `p_μ^*(y) = (∫ x in Ioi y, x ∂μ) / (∫ x, x ^ 2 ∂μ)` for a
centered square-integrable Borel probability measure `μ` on `ℝ` with positive variance, guarded by
`0` outside that domain. -/
def zeroBiasDensity (μ : Measure ℝ) (y : ℝ) : ℝ := by
  classical
  exact if IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ then
    (∫ x in Ioi y, x ∂μ) / (∫ x, x ^ 2 ∂μ) else 0

/-- Definitional equation for the canonical zero-bias density `zeroBiasDensity`. -/
lemma zeroBiasDensity_def (μ : Measure ℝ) (y : ℝ) :
    zeroBiasDensity μ y = by
      classical
      exact if IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ then
        (∫ x in Ioi y, x ∂μ) / (∫ x, x ^ 2 ∂μ) else 0 := rfl

/-- Upper-tail formula for `zeroBiasDensity μ y` when `μ` is a centered square-integrable
probability measure with positive variance. -/
theorem zeroBiasDensity_eq_div_setIntegral_Ioi {μ : Measure ℝ} [hprob : IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) (y : ℝ) :
    zeroBiasDensity μ y = (∫ x in Ioi y, x ∂μ) / (∫ x, x ^ 2 ∂μ) := by
  have hcond : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ :=
    ⟨hprob, h2, hm, hv⟩
  rw [zeroBiasDensity_def]; simp [hcond]

/-- Outside the centered positive-variance probability domain, `zeroBiasDensity μ` vanishes. -/
theorem zeroBiasDensity_eq_zero_of_not {μ : Measure ℝ}
    (h : ¬ (IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ)) (y : ℝ) :
    zeroBiasDensity μ y = 0 := by rw [zeroBiasDensity_def]; simp [h]

/-- Canonical zero-bias measure `μ^*` on `ℝ` with Lebesgue density `zeroBiasDensity μ`. -/
def zeroBiasMeasure (μ : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (zeroBiasDensity μ y))

/-- Definitional equation for the canonical zero-bias measure `zeroBiasMeasure`. -/
lemma zeroBiasMeasure_def (μ : Measure ℝ) :
    zeroBiasMeasure μ = volume.withDensity (fun y ↦ ENNReal.ofReal (zeroBiasDensity μ y)) := rfl

/-- Outside the centered positive-variance probability domain, `zeroBiasMeasure μ = 0`. -/
theorem zeroBiasMeasure_eq_zero_of_not {μ : Measure ℝ}
    (h : ¬ (IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ)) :
    zeroBiasMeasure μ = 0 := by simp [zeroBiasMeasure_def, zeroBiasDensity_eq_zero_of_not h]

/-- At nonpositive second moment, `zeroBiasMeasure μ = 0`. -/
theorem zeroBiasMeasure_eq_zero_of_not_pos_var {μ : Measure ℝ} (hv : ¬ 0 < ∫ x, x ^ 2 ∂μ) :
    zeroBiasMeasure μ = 0 := zeroBiasMeasure_eq_zero_of_not fun h ↦ hv h.2.2.2

/-- The zero-bias density of the zero measure vanishes identically. -/
@[simp] theorem zeroBiasDensity_zero : zeroBiasDensity 0 = 0 := by
  ext y; exact zeroBiasDensity_eq_zero_of_not (fun h ↦ by simp at h) y

/-- The zero-bias measure of the zero measure is zero. -/
@[simp] theorem zeroBiasMeasure_zero : zeroBiasMeasure 0 = 0 := by simp [zeroBiasMeasure_def]

/-- The zero-bias measure of any Dirac point mass vanishes (zero variance). -/
@[simp] theorem zeroBiasMeasure_dirac (a : ℝ) : zeroBiasMeasure (Measure.dirac a) = 0 := by
  refine zeroBiasMeasure_eq_zero_of_not ?_
  rintro ⟨_, _, hm, hv⟩; simp only [integral_dirac] at hm hv; rw [hm] at hv; norm_num at hv
end Definitions

/-! ### Kernel Calculus, Positivity, Unit Mass, Existence, Uniqueness, and Moments -/
section PropertiesAndMoments
private def zbKernel (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.2 then if p.2 < p.1 then p.1 * g p.2 else 0 else if p.1 ≤ p.2 then (-p.1) * g p.2 else 0

private lemma zbKernel_apply (g : ℝ → ℝ) (p : ℝ × ℝ) :
    zbKernel g p = if 0 ≤ p.2 then if p.2 < p.1 then p.1 * g p.2 else 0
      else if p.1 ≤ p.2 then (-p.1) * g p.2 else 0 := rfl

private lemma measurable_zbKernel {g : ℝ → ℝ} (hg : Measurable g) : Measurable (zbKernel g) := by
  have hdef : zbKernel g = fun p : ℝ × ℝ ↦
      if 0 ≤ p.2 then if p.2 < p.1 then p.1 * g p.2 else 0
      else if p.1 ≤ p.2 then (-p.1) * g p.2 else 0 := funext (zbKernel_apply g)
  rw [hdef]
  exact Measurable.ite (measurableSet_Ici.preimage measurable_snd)
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (measurable_fst.mul (hg.comp measurable_snd)) measurable_const)
    (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (measurable_fst.neg.mul (hg.comp measurable_snd)) measurable_const)

private lemma zbKernel_norm_eq {g : ℝ → ℝ} (p : ℝ × ℝ) :
    ‖zbKernel g p‖ = zbKernel (fun y ↦ |g y|) p := by
  simp only [zbKernel_apply]; split_ifs with h1 h2 h3
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h1.trans h2.le)]
  · simp
  · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonpos (h3.trans (not_le.mp h1).le)]
  · simp

private lemma setIntegral_Ioi_add_Iic {μ : Measure ℝ} (h1 : Integrable id μ) (y : ℝ) :
    (∫ x in Ioi y, x ∂μ) + (∫ x in Iic y, x ∂μ) = ∫ x, x ∂μ := by
  simpa only [compl_Ioi, id_eq] using integral_add_compl (s := Ioi y) measurableSet_Ioi h1

/-- Lower-tail formula `zeroBiasDensity μ y = -(∫ x in Iic y, x ∂μ) / (∫ x, x ^ 2 ∂μ)` for a
centered square-integrable probability measure `μ` with positive variance. -/
theorem zeroBiasDensity_eq_neg_div_setIntegral_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) (y : ℝ) :
    zeroBiasDensity μ y = -(∫ x in Iic y, x ∂μ) / (∫ x, x ^ 2 ∂μ) := by
  have hsum := setIntegral_Ioi_add_Iic (h2.integrable one_le_two) y; rw [hm] at hsum
  rw [zeroBiasDensity_eq_div_setIntegral_Ioi h2 hm hv,
    show ∫ x in Ioi y, x ∂μ = -∫ x in Iic y, x ∂μ by linarith]

/-- The canonical zero-bias density is everywhere nonnegative on `ℝ`. -/
theorem zeroBiasDensity_nonneg (μ : Measure ℝ) (y : ℝ) : 0 ≤ zeroBiasDensity μ y := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ
  · obtain ⟨hprob, h2, hm, hv⟩ := h; rcases le_or_gt 0 y with hy | hy
    · rw [zeroBiasDensity_eq_div_setIntegral_Ioi h2 hm hv]
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioi fun x (hx : y < x) ↦ hy.trans hx.le)
        hv.le
    · rw [zeroBiasDensity_eq_neg_div_setIntegral_Iic h2 hm hv]
      exact div_nonneg (neg_nonneg.mpr
        (setIntegral_nonpos measurableSet_Iic fun x (hx : x ≤ y) ↦ hx.trans hy.le)) hv.le
  · rw [zeroBiasDensity_eq_zero_of_not h]

/-- `zeroBiasDensity μ` is Borel-measurable for every measure `μ` on `ℝ`. -/
@[fun_prop] theorem measurable_zeroBiasDensity (μ : Measure ℝ) :
    Measurable (zeroBiasDensity μ) := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ
  · obtain ⟨hprob, h2, hm, hv⟩ := h
    have heq : zeroBiasDensity μ =
        fun y ↦ (∫ x, (if y < x then x else 0) ∂μ) / (∫ x, x ^ 2 ∂μ) := by
      ext y; rw [zeroBiasDensity_eq_div_setIntegral_Ioi h2 hm hv]; congr 1
      rw [← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Set.indicator_apply])
    rw [heq]
    exact ((Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_snd measurable_const).stronglyMeasurable.integral_prod_right'.measurable).div_const
      _
  · rw [funext (zeroBiasDensity_eq_zero_of_not h)]; exact measurable_const

private lemma integral_zbKernel_fst {μ : Measure ℝ} (h1 : Integrable id μ)
    (hm : ∫ x, x ∂μ = 0) (g : ℝ → ℝ) (y : ℝ) :
    ∫ x, zbKernel g (x, y) ∂μ = (∫ x in Ioi y, x ∂μ) * g y := by
  have hsum := setIntegral_Ioi_add_Iic h1 y; rw [hm] at hsum
  by_cases hy0 : 0 ≤ y
  · have heq : (fun x ↦ zbKernel g (x, y)) = (Ioi y).indicator (fun x ↦ x * g y) := by
      ext x; simp only [zbKernel_apply, hy0, ↓reduceIte]; split_ifs with hyx
      · rw [Set.indicator_of_mem hyx]
      · rw [Set.indicator_of_notMem hyx]
    rw [heq, integral_indicator measurableSet_Ioi, integral_mul_const]
  · have heq : (fun x ↦ zbKernel g (x, y)) = (Iic y).indicator (fun x ↦ (-x) * g y) := by
      ext x; simp only [zbKernel_apply, hy0, ↓reduceIte]; split_ifs with hxy
      · rw [Set.indicator_of_mem hxy]
      · rw [Set.indicator_of_notMem hxy]
    rw [heq, integral_indicator measurableSet_Iic]
    simp_rw [neg_mul, integral_neg, integral_mul_const, ← neg_mul]; congr 1; linarith

private lemma zbKernel_snd_eq_indicator (g : ℝ → ℝ) (x : ℝ) :
    (0 ≤ x → (fun y ↦ zbKernel g (x, y)) = (Ico 0 x).indicator (fun y ↦ x * g y)) ∧
      (x < 0 → (fun y ↦ zbKernel g (x, y)) = (Ico x 0).indicator (fun y ↦ (-x) * g y)) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> (ext y; simp only [zbKernel_apply])
  · split_ifs with hy0 hyx
    · rw [Set.indicator_of_mem (⟨hy0, hyx⟩ : y ∈ Ico 0 x)]
    · rw [Set.indicator_of_notMem (fun h : y ∈ Ico 0 x ↦ hyx h.2)]
    · linarith
    · rw [Set.indicator_of_notMem (fun h : y ∈ Ico 0 x ↦ hy0 h.1)]
  · split_ifs with hy0 _ hxy
    · linarith
    · rw [Set.indicator_of_notMem (fun h : y ∈ Ico x 0 ↦ hy0.not_gt h.2)]
    · rw [Set.indicator_of_mem (⟨hxy, not_le.mp hy0⟩ : y ∈ Ico x 0)]
    · rw [Set.indicator_of_notMem (fun h : y ∈ Ico x 0 ↦ hxy h.1)]

private lemma integrable_zbKernel_snd {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    Integrable (fun y ↦ zbKernel g (x, y)) volume := by
  rcases le_or_gt 0 x with hx | hx
  · rw [(zbKernel_snd_eq_indicator g x).1 hx, integrable_indicator_iff measurableSet_Ico]
    exact (continuous_const.mul hg).integrableOn_Icc.mono_set Ico_subset_Icc_self
  · rw [(zbKernel_snd_eq_indicator g x).2 hx, integrable_indicator_iff measurableSet_Ico]
    exact (continuous_const.mul hg).integrableOn_Icc.mono_set Ico_subset_Icc_self

private lemma integral_zbKernel_snd_of_hasDerivAt {F g : ℝ → ℝ}
    (hg : Continuous g) (hd : ∀ y, HasDerivAt F (g y) y) (x : ℝ) :
    ∫ y, zbKernel g (x, y) ∂volume = x * (F x - F 0) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [(zbKernel_snd_eq_indicator g x).1 hx, integral_indicator measurableSet_Ico,
      integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y) (hg.intervalIntegrable _ _)]
  · rw [(zbKernel_snd_eq_indicator g x).2 hx, integral_indicator measurableSet_Ico,
      integral_const_mul, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y) (hg.intervalIntegrable _ _)]
    ring

private lemma integral_zbKernel_snd_pow (m : ℕ) (x : ℝ) :
    ∫ y, zbKernel (fun y ↦ y ^ m) (x, y) ∂volume = x ^ (m + 2) / (m + 1 : ℝ) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / (m + 1 : ℝ)) (y ^ m) y := fun y ↦ by
    refine (((hasDerivAt_pow (m + 1) y).div_const (m + 1 : ℝ))).congr_deriv ?_
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hm1]
  rw [integral_zbKernel_snd_of_hasDerivAt (by fun_prop) hd]
  simp only [zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero]; ring

private lemma integral_zbKernel_snd_abs_pow (m : ℕ) (x : ℝ) :
    ∫ y, zbKernel (fun y ↦ |y| ^ m) (x, y) ∂volume = |x| ^ (m + 2) / (m + 1 : ℝ) := by
  rcases le_or_gt 0 x with hx | hx
  · have heq : (fun y ↦ zbKernel (fun y ↦ |y| ^ m) (x, y)) =
        fun y ↦ zbKernel (fun y ↦ y ^ m) (x, y) := by
      ext y; simp only [zbKernel_apply]; split_ifs with hy0
      · rw [abs_of_nonneg hy0]
      · rfl
      · linarith
      · rfl
    rw [heq, integral_zbKernel_snd_pow, abs_of_nonneg hx]
  · have heq : (fun y ↦ zbKernel (fun y ↦ |y| ^ m) (x, y)) =
        fun y ↦ (-1 : ℝ) ^ m * zbKernel (fun y ↦ y ^ m) (x, y) := by
      ext y; simp only [zbKernel_apply]; split_ifs with hy0
      · linarith
      · simp
      · rw [abs_of_neg (not_le.mp hy0), show -y = (-1 : ℝ) * y by ring, mul_pow]; ring
      · simp
    simp_rw [heq]
    rw [integral_const_mul, integral_zbKernel_snd_pow, abs_of_neg hx,
      show -x = (-1 : ℝ) * x by ring, mul_pow,
      show (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m by rw [pow_add]; norm_num]; ring

private lemma integrable_zbKernel {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (h_fst : Integrable (fun x ↦ ∫ y, zbKernel (fun y ↦ |g y|) (x, y) ∂volume) μ) :
    Integrable (zbKernel g) (μ.prod volume) := by
  refine (integrable_prod_iff (measurable_zbKernel hg.measurable).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (integrable_zbKernel_snd hg), ?_⟩
  refine h_fst.congr (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  dsimp only; rw [zbKernel_norm_eq (x, y)]

private lemma integral_withDensity_zeroBiasDensity (μ : Measure ℝ) (g : ℝ → ℝ) :
    ∫ y, g y ∂zeroBiasMeasure μ = ∫ y, zeroBiasDensity μ y * g y ∂volume := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (zeroBiasDensity μ y)) :=
    ENNReal.measurable_ofReal.comp (measurable_zeroBiasDensity μ)
  rw [zeroBiasMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (zeroBiasDensity_nonneg μ y), smul_eq_mul]

private lemma integrable_withDensity_zeroBiasDensity_iff (μ : Measure ℝ) {g : ℝ → ℝ} :
    Integrable g (zeroBiasMeasure μ) ↔
      Integrable (fun y ↦ zeroBiasDensity μ y * g y) volume := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (zeroBiasDensity μ y)) :=
    ENNReal.measurable_ofReal.comp (measurable_zeroBiasDensity μ)
  rw [zeroBiasMeasure_def,
    integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun y ↦ by
    simp only [ENNReal.toReal_ofReal (zeroBiasDensity_nonneg μ y), smul_eq_mul])

private lemma zbKernel_fubini_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) {g : ℝ → ℝ}
    (hprod : Integrable (zbKernel g) (μ.prod volume)) :
    (∫ x, x ^ 2 ∂μ) * ∫ y, g y ∂zeroBiasMeasure μ =
      ∫ x, ∫ y, zbKernel g (x, y) ∂volume ∂μ := by
  have hfub := (integral_prod_symm _ hprod).symm.trans (integral_prod _ hprod)
  have hlhs : (∫ y, ∫ x, zbKernel g (x, y) ∂μ ∂volume) =
      (∫ x, x ^ 2 ∂μ) * ∫ y, g y ∂zeroBiasMeasure μ := by
    simp_rw [integral_zbKernel_fst (h2.integrable one_le_two) hm]
    rw [integral_withDensity_zeroBiasDensity]
    have heq : (fun y ↦ (∫ x in Ioi y, x ∂μ) * g y) =
        fun y ↦ (∫ x, x ^ 2 ∂μ) * (zeroBiasDensity μ y * g y) := by
      ext y; rw [zeroBiasDensity_eq_div_setIntegral_Ioi h2 hm hv]; field_simp [hv.ne']
    rw [heq, integral_const_mul]
  rwa [hlhs] at hfub

private lemma memLp_two_id_of_integrable_abs_pow_add_two {μ : Measure ℝ} [IsFiniteMeasure μ]
    {m : ℕ} (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (m + 2)) μ) : MemLp id 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr ?_
  refine ((integrable_const 1).add hm_int).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs, Pi.add_apply]
  have hnn : 0 ≤ |x| ^ (m + 2) := pow_nonneg (abs_nonneg x) _
  rw [abs_of_nonneg (sq_nonneg |x|)]
  rcases le_or_gt |x| 1 with hx | hx
  · linarith [show |x| ^ 2 ≤ 1 by nlinarith [abs_nonneg x]]
  · linarith [pow_le_pow_right₀ hx.le (by omega : 2 ≤ m + 2)]

private lemma integrable_zbKernel_abs_pow {μ : Measure ℝ} {m : ℕ}
    (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (m + 2)) μ) :
    Integrable (zbKernel (fun y ↦ |y| ^ m)) (μ.prod volume) := by
  refine integrable_zbKernel (by fun_prop) ?_
  have heq : (fun x ↦ ∫ y, zbKernel (fun y ↦ |(|y| ^ m)|) (x, y) ∂volume) =
      fun x ↦ |x| ^ (m + 2) / (m + 1 : ℝ) := by
    ext x
    have habs : (fun y : ℝ ↦ |(|y| ^ m)|) = fun y ↦ |y| ^ m :=
      funext fun y ↦ abs_of_nonneg (pow_nonneg (abs_nonneg y) m)
    rw [habs, integral_zbKernel_snd_abs_pow]
  rw [heq]; exact hm_int.div_const _

/-- If `∫ x, |x| ^ (m + 2) ∂μ < ∞` (`m : ℕ`), then `y ↦ |y| ^ m` is integrable under
`zeroBiasMeasure μ`. -/
theorem integrable_abs_pow_zeroBiasMeasure {μ : Measure ℝ} {m : ℕ}
    (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (m + 2)) μ) :
    Integrable (fun y : ℝ ↦ |y| ^ m) (zeroBiasMeasure μ) := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ
  · obtain ⟨hprob, h2, hm, hv⟩ := h; rw [integrable_withDensity_zeroBiasDensity_iff]
    have hint_y := (integrable_zbKernel_abs_pow hm_int).integral_prod_right
    have heq : (fun y ↦ zeroBiasDensity μ y * |y| ^ m) =
        fun y ↦ (∫ x, zbKernel (fun z ↦ |z| ^ m) (x, y) ∂μ) / (∫ x, x ^ 2 ∂μ) := by
      ext y; rw [zeroBiasDensity_eq_div_setIntegral_Ioi h2 hm hv,
        integral_zbKernel_fst (h2.integrable one_le_two) hm, div_mul_eq_mul_div]
    rw [heq]; exact hint_y.div_const _
  · rw [zeroBiasMeasure_eq_zero_of_not h]; exact integrable_zero_measure

/-- `zeroBiasDensity μ` is Lebesgue-integrable on `ℝ` for every measure `μ`. -/
theorem integrable_zeroBiasDensity (μ : Measure ℝ) : Integrable (zeroBiasDensity μ) volume := by
  classical
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ
  · obtain ⟨hprob, h2, _, _⟩ := h
    have h0 : Integrable (fun y : ℝ ↦ |y| ^ 0) (zeroBiasMeasure μ) :=
      integrable_abs_pow_zeroBiasMeasure (m := 0) (by simpa [sq_abs] using h2.integrable_sq)
    simpa [integrable_withDensity_zeroBiasDensity_iff] using h0
  · rw [funext (zeroBiasDensity_eq_zero_of_not h)]; exact integrable_zero _ _ _

/-- **Absolute Moment Formula for `zeroBiasMeasure`**:
`∫ y, |y| ^ m ∂zeroBiasMeasure μ = (∫ x, |x| ^ (m + 2) ∂μ) / ((m + 1) * ∫ x, x ^ 2 ∂μ)`. -/
theorem integral_abs_pow_zeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) {m : ℕ}
    (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (m + 2)) μ) :
    ∫ y, |y| ^ m ∂zeroBiasMeasure μ =
      (∫ x, |x| ^ (m + 2) ∂μ) / ((m + 1 : ℝ) * ∫ x, x ^ 2 ∂μ) := by
  have h2 := memLp_two_id_of_integrable_abs_pow_add_two hm_int
  have hfub := zbKernel_fubini_eq h2 hm hv (integrable_zbKernel_abs_pow hm_int)
  simp_rw [integral_zbKernel_snd_abs_pow, integral_div] at hfub
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero hm1 hv.ne')]
  have hmul := congrArg (· * (m + 1 : ℝ)) hfub; rw [div_mul_cancel₀ _ hm1] at hmul; linarith

/-- **Raw Moment Formula for `zeroBiasMeasure`**:
`∫ y, y ^ m ∂zeroBiasMeasure μ = (∫ x, x ^ (m + 2) ∂μ) / ((m + 1) * ∫ x, x ^ 2 ∂μ)`. -/
theorem integral_pow_zeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) {m : ℕ}
    (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (m + 2)) μ) :
    ∫ y, y ^ m ∂zeroBiasMeasure μ =
      (∫ x, x ^ (m + 2) ∂μ) / ((m + 1 : ℝ) * ∫ x, x ^ 2 ∂μ) := by
  have h2 := memLp_two_id_of_integrable_abs_pow_add_two hm_int
  have hprod : Integrable (zbKernel (fun y ↦ y ^ m)) (μ.prod volume) := by
    refine integrable_zbKernel (by fun_prop) ?_
    have heq : (fun x ↦ ∫ y, zbKernel (fun y ↦ |y ^ m|) (x, y) ∂volume) =
        fun x ↦ |x| ^ (m + 2) / (m + 1 : ℝ) := by
      ext x; simp_rw [abs_pow]; exact integral_zbKernel_snd_abs_pow m x
    rw [heq]; exact hm_int.div_const _
  have hfub := zbKernel_fubini_eq h2 hm hv hprod
  simp_rw [integral_zbKernel_snd_pow, integral_div] at hfub
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero hm1 hv.ne')]
  have hmul := congrArg (· * (m + 1 : ℝ)) hfub; rw [div_mul_cancel₀ _ hm1] at hmul; linarith

/-- For a centered square-integrable Borel probability measure `μ` with positive variance,
`∫ y, zeroBiasDensity μ y ∂volume = 1`. -/
theorem integral_zeroBiasDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) :
    ∫ y, zeroBiasDensity μ y ∂volume = 1 := by
  have h0 := integral_pow_zeroBiasMeasure hm hv (m := 0) (by simpa [sq_abs] using h2.integrable_sq)
  rw [integral_withDensity_zeroBiasDensity] at h0
  simpa [div_self hv.ne'] using h0

/-- For a centered square-integrable Borel probability measure `μ` with positive variance,
`zeroBiasMeasure μ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_zeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) :
    IsProbabilityMeasure (zeroBiasMeasure μ) := by
  refine ⟨?_⟩
  rw [zeroBiasMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_zeroBiasDensity μ)
      (ae_of_all _ (zeroBiasDensity_nonneg μ)),
    integral_zeroBiasDensity h2 hm hv, ENNReal.ofReal_one]

/-- First absolute moment of `zeroBiasMeasure μ`:
`∫ y, |y| ∂zeroBiasMeasure μ = (∫ x, |x| ^ 3 ∂μ) / (2 * ∫ x, x ^ 2 ∂μ)`. -/
theorem integral_abs_zeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    ∫ y, |y| ∂zeroBiasMeasure μ = (∫ x, |x| ^ 3 ∂μ) / (2 * ∫ x, x ^ 2 ∂μ) := by
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using integral_abs_pow_zeroBiasMeasure hm hv (m := 1) h3

/-- Mean of `zeroBiasMeasure μ`:
`∫ y, y ∂zeroBiasMeasure μ = (∫ x, x ^ 3 ∂μ) / (2 * ∫ x, x ^ 2 ∂μ)`. -/
theorem integral_id_zeroBiasMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    ∫ y, y ∂zeroBiasMeasure μ = (∫ x, x ^ 3 ∂μ) / (2 * ∫ x, x ^ 2 ∂μ) := by
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using integral_pow_zeroBiasMeasure hm hv (m := 1) h3

private lemma abs_sub_apply_zero_le_of_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ}
    (hB : ∀ x, |deriv f x| ≤ B) (x : ℝ) : |f x - f 0| ≤ max 0 B * |x| := by
  set L : ℝ≥0 := ⟨max 0 B, le_max_left 0 B⟩
  have hlip : LipschitzWith L f := lipschitzWith_of_nnNorm_deriv_le hf.differentiable_one fun w ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact (hB w).trans (le_max_right 0 B)
  have hd := hlip.dist_le_mul x 0; rwa [Real.dist_eq, Real.dist_eq, sub_zero] at hd

private lemma integrable_mul_of_contDiff_deriv_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : MemLp id 2 μ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ}
    (hB : ∀ x, |deriv f x| ≤ B) : Integrable (fun x ↦ x * f x) μ := by
  refine (((h2.integrable one_le_two).norm.const_mul |f 0|).add
    (h2.integrable_sq.const_mul (max 0 B))).mono'
    (continuous_id.mul hf.continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
  have hfx : |f x| ≤ |f 0| + max 0 B * |x| := by
    linarith [abs_sub_abs_le_abs_sub (f x) (f 0), abs_sub_apply_zero_le_of_deriv_le hf hB x]
  calc |x| * |f x| ≤ |x| * (|f 0| + max 0 B * |x|) := mul_le_mul_of_nonneg_left hfx (abs_nonneg x)
    _ = |f 0| * |x| + max 0 B * x ^ 2 := by rw [← sq_abs]; ring

/-- **Existence of the Zero-Bias Distribution**: for any centered square-integrable Borel
probability measure `μ` on `ℝ` with positive variance, `zeroBiasMeasure μ` satisfies
`IsZeroBiasMeasure μ (zeroBiasMeasure μ)`. -/
theorem isZeroBiasMeasure_zeroBiasMeasure {μ : Measure ℝ} [hprob : IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) :
    IsZeroBiasMeasure μ (zeroBiasMeasure μ) := by
  refine ⟨hprob, isProbabilityMeasure_zeroBiasMeasure h2 hm hv, h2, hm, hv, ?_⟩
  rintro f hf ⟨B, hB⟩; have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hprod : Integrable (zbKernel (deriv f)) (μ.prod volume) := by
    have haesm : AEStronglyMeasurable
        (fun x ↦ ∫ y, zbKernel (fun y ↦ |deriv f y|) (x, y) ∂volume) μ :=
      (measurable_zbKernel (continuous_abs.comp hdf_cont).measurable).stronglyMeasurable
        |>.integral_prod_right'.aestronglyMeasurable
    refine integrable_zbKernel hdf_cont ((h2.integrable_sq.const_mul (max 0 B)).mono' haesm
      (ae_of_all _ fun x ↦ ?_))
    rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ by rw [← zbKernel_norm_eq]; positivity)]
    have hle : ∀ y, zbKernel (fun y ↦ |deriv f y|) (x, y) ≤
        max 0 B * zbKernel (fun _ ↦ 1) (x, y) := fun y ↦ by
      simp only [zbKernel_apply]; split_ifs with hy0 hyx hxy
      · rw [mul_one, mul_comm (max 0 B)]
        exact mul_le_mul_of_nonneg_left ((hB y).trans (le_max_right 0 B)) (hy0.trans hyx.le)
      · simp
      · rw [mul_one, mul_comm (max 0 B)]
        exact mul_le_mul_of_nonneg_left ((hB y).trans (le_max_right 0 B))
          (neg_nonneg.mpr (hxy.trans (not_le.mp hy0).le))
      · simp
    calc ∫ y, zbKernel (fun y ↦ |deriv f y|) (x, y) ∂volume
        ≤ ∫ y, max 0 B * zbKernel (fun _ ↦ 1) (x, y) ∂volume :=
          integral_mono (integrable_zbKernel_snd (continuous_abs.comp hdf_cont) x)
            ((integrable_zbKernel_snd continuous_const x).const_mul _) hle
      _ = max 0 B * x ^ 2 := by
          rw [integral_const_mul]
          simpa using congrArg (max 0 B * ·) (integral_zbKernel_snd_pow 0 x)
  have hfub := (zbKernel_fubini_eq h2 hm hv hprod).symm
  have hcongr : (fun x ↦ ∫ y, zbKernel (deriv f) (x, y) ∂volume) = fun x ↦ x * f x - f 0 * x := by
    ext x; rw [integral_zbKernel_snd_of_hasDerivAt hdf_cont
      (fun y ↦ (hf.differentiable_one y).hasDerivAt)]; ring
  have hid_int : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
  rwa [hcongr, integral_sub (integrable_mul_of_contDiff_deriv_le h2 hf hB)
    (hid_int.const_mul (f 0)), integral_const_mul, hm, mul_zero, sub_zero] at hfub

private lemma eq_of_forall_contDiff_deriv_integral_eq {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ B, ∀ x, |deriv f x| ≤ B) →
      ∫ y, deriv f y ∂ν₁ = ∫ y, deriv f y ∂ν₂) : ν₁ = ν₂ := by
  have hcont_bdd : ∀ g : ℝ → ℝ, Continuous g → (∃ B, ∀ y, |g y| ≤ B) →
      ∫ y, g y ∂ν₁ = ∫ y, g y ∂ν₂ := by
    rintro g hg ⟨B, hB⟩; let f : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, g y
    have hfd : ∀ x, HasDerivAt f (g x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have hder : deriv f = g := funext fun x ↦ (hfd x).deriv
    have hfc1 : ContDiff ℝ 1 f :=
      contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hfd x).differentiableAt, hder ▸ hg⟩
    simpa only [hder] using heq f hfc1 ⟨B, fun x ↦ by rw [hder]; exact hB x⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_); rw [charFun_apply_real, charFun_apply_real]
  have hexp_eq : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] →
      (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂ρ) =
        ((∫ y, cos (t * y) ∂ρ : ℝ) : ℂ) + ((∫ y, sin (t * y) ∂ρ : ℝ) : ℂ) * Complex.I := by
    intro ρ _
    have hc_int : Integrable (fun y : ℝ ↦ ((cos (t * y) : ℝ) : ℂ)) ρ :=
      (Integrable.of_bound (by fun_prop : Continuous fun y ↦ cos (t * y)).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_cos_le_one (t * y))).ofReal
    have hs_int : Integrable (fun y : ℝ ↦ ((sin (t * y) : ℝ) : ℂ)) ρ :=
      (Integrable.of_bound (by fun_prop : Continuous fun y ↦ sin (t * y)).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_sin_le_one (t * y))).ofReal
    rw [show (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) =
        fun y : ℝ ↦ ((cos (t * y) : ℝ) : ℂ) + ((sin (t * y) : ℝ) : ℂ) * Complex.I from
        funext fun y ↦ by
          rw [show (t : ℂ) * (y : ℂ) * Complex.I = (((t * y : ℝ) : ℂ) * Complex.I) by
            push_cast; ring, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin],
      integral_add hc_int (hs_int.mul_const Complex.I), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal]
  rw [hexp_eq ν₁, hexp_eq ν₂,
    hcont_bdd (fun y ↦ cos (t * y)) (by fun_prop) ⟨1, fun y ↦ abs_cos_le_one (t * y)⟩,
    hcont_bdd (fun y ↦ sin (t * y)) (by fun_prop) ⟨1, fun y ↦ abs_sin_le_one (t * y)⟩]

/-- Two zero-bias distributions of the same measure `μ` coincide. -/
theorem IsZeroBiasMeasure.eq_zeroBiasMeasure {μ ν : Measure ℝ} (h : IsZeroBiasMeasure μ ν) :
    ν = zeroBiasMeasure μ := by
  obtain ⟨hprob_μ, hprob_ν, h2, hm, hv, hid⟩ := h
  have hzb := isZeroBiasMeasure_zeroBiasMeasure h2 hm hv
  have _ : IsProbabilityMeasure (zeroBiasMeasure μ) := hzb.2.1
  exact eq_of_forall_contDiff_deriv_integral_eq fun f hf hB ↦
    mul_left_cancel₀ hv.ne' ((hid f hf hB).symm.trans (hzb.2.2.2.2.2 f hf hB))

/-- **Uniqueness of the Zero-Bias Distribution**: for a centered square-integrable Borel
probability measure `μ` with positive variance, `IsZeroBiasMeasure μ ν ↔ ν = zeroBiasMeasure μ`. -/
theorem isZeroBiasMeasure_iff_eq_zeroBiasMeasure {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) (hv : 0 < ∫ x, x ^ 2 ∂μ) :
    IsZeroBiasMeasure μ ν ↔ ν = zeroBiasMeasure μ :=
  ⟨IsZeroBiasMeasure.eq_zeroBiasMeasure,
    fun h ↦ h ▸ isZeroBiasMeasure_zeroBiasMeasure h2 hm hv⟩
end PropertiesAndMoments

/-! ### Gaussian Fixed Point, Rademacher Law, and Scale Equivariance -/
section FixedPointAndEquivariance
/-- Every nondegenerate centered Gaussian law `gaussianReal 0 v` (`v ≠ 0`) is its own zero-bias
distribution. -/
theorem isZeroBiasMeasure_gaussianReal_self {v : ℝ≥0} (hv : v ≠ 0) :
    IsZeroBiasMeasure (gaussianReal 0 v) (gaussianReal 0 v) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hsq : ∫ x, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v
  refine ⟨inferInstance, inferInstance, h2, by simp, hsq ▸ hv_pos, ?_⟩
  rintro f hf ⟨B, hB⟩; rw [hsq]
  have hdf_int : Integrable (deriv f) (gaussianReal 0 v) :=
    Integrable.of_bound (hf.continuous_deriv le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
  have hxf_int : Integrable (fun x ↦ (x - 0) * f x) (gaussianReal 0 v) := by
    simpa only [sub_zero] using integrable_mul_of_contDiff_deriv_le h2 hf hB
  simpa only [sub_zero] using
    TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal 0 v f
      hf.differentiable_one hxf_int hdf_int

/-- For `v ≠ 0`, `zeroBiasMeasure (gaussianReal 0 v) = gaussianReal 0 v`. -/
theorem zeroBiasMeasure_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    zeroBiasMeasure (gaussianReal 0 v) = gaussianReal 0 v :=
  (isZeroBiasMeasure_gaussianReal_self hv).eq_zeroBiasMeasure.symm

/-- At zero variance, `zeroBiasMeasure (gaussianReal 0 0) = 0`. -/
theorem zeroBiasMeasure_gaussianReal_zero : zeroBiasMeasure (gaussianReal 0 0) = 0 := by
  rw [gaussianReal_zero_var, zeroBiasMeasure_dirac]

/-- **Gaussian Fixed-Point Characterization of `zeroBiasMeasure`**: for `v : ℝ≥0` (`v ≠ 0`) and a
centered Borel probability measure `μ` with `∫ x, x ^ 2 ∂μ = v` (`MemLp id 2 μ`),
`zeroBiasMeasure μ = μ ↔ μ = gaussianReal 0 v`. -/
theorem zeroBiasMeasure_eq_self_iff_eq_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm : ∫ x, x ∂μ = 0) {v : ℝ≥0} (hv : v ≠ 0)
    (hvar : ∫ x, x ^ 2 ∂μ = (v : ℝ)) :
    zeroBiasMeasure μ = μ ↔ μ = gaussianReal 0 v := by
  refine ⟨fun hfix ↦ ?_, fun hμ ↦ hμ ▸ zeroBiasMeasure_gaussianReal hv⟩
  have hv_pos : 0 < ∫ x, x ^ 2 ∂μ := hvar ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hzb : IsZeroBiasMeasure μ μ := by
    have h0 := isZeroBiasMeasure_zeroBiasMeasure h2 hm hv_pos; rwa [hfix] at h0
  rw [eq_gaussianReal_iff_integral_gaussianSteinOp_eq_zero 0 v]
  refine ⟨h2.integrable one_le_two, ?_⟩
  rintro f hf ⟨_, _⟩ ⟨B, hB⟩
  have hdf_int : Integrable (deriv f) μ :=
    Integrable.of_bound (hf.continuous_deriv le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
  have hcongr : (fun x ↦ gaussianSteinOp 0 v f x) = fun x ↦ (v : ℝ) * deriv f x - x * f x := by
    ext x; simp [gaussianSteinOp_apply]
  rw [hcongr, integral_sub (hdf_int.const_mul _) (integrable_mul_of_contDiff_deriv_le h2 hf hB),
    integral_const_mul, hzb.2.2.2.2.2 f hf ⟨B, hB⟩, hvar, sub_self]

private lemma rademacher_moments :
    let μ : Measure ℝ :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ ∫ x, x ^ 2 ∂μ = 1 := by
  intro μ; have h2_lt : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← one_div]
    exact ENNReal.add_halves 1⟩
  have h2 : MemLp id 2 μ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (((integrable_dirac (by simp)).smul_measure h2_lt).add_measure
      ((integrable_dirac (by simp)).smul_measure h2_lt))
  refine ⟨hprob, h2, ?_, ?_⟩ <;>
  · dsimp only [μ]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure h2_lt)
        ((integrable_dirac (by simp)).smul_measure h2_lt),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num [ENNReal.toReal_inv]

/-- Explicit zero-bias transform of the symmetric Rademacher distribution
`2⁻¹ • δ_{-1} + 2⁻¹ • δ_1`: the uniform probability measure `2⁻¹ • volume.restrict (Icc (-1) 1)`. -/
theorem zeroBiasMeasure_rademacher :
    zeroBiasMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) =
      (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1) := by
  let μ : Measure ℝ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have h2_lt : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  obtain ⟨hprob, h2, hm, hvar⟩ := rademacher_moments
  have hv : 0 < ∫ x, x ^ 2 ∂μ := by rw [hvar]; positivity
  have htail : ∀ y : ℝ, zeroBiasDensity μ y =
      (Ico (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) y := fun y ↦ by
    rw [zeroBiasDensity_eq_div_setIntegral_Ioi h2 hm hv, hvar, div_one,
      ← integral_indicator measurableSet_Ioi,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure h2_lt)
        ((integrable_dirac (by simp)).smul_measure h2_lt),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, Set.indicator_apply, mem_Ioi]
    by_cases hy1 : y < -1
    · have h1 : y < 1 := by linarith
      simp only [hy1, h1, ↓reduceIte, not_le.mpr hy1, mem_Ico, false_and]; ring
    · simp only [hy1, ↓reduceIte, not_lt.mp hy1, mem_Ico, true_and]
      by_cases hy2 : y < 1 <;> simp only [hy2, ↓reduceIte] <;> ring
  change zeroBiasMeasure μ = (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1) 1)
  rw [zeroBiasMeasure_def]
  have hdens : (fun y : ℝ ↦ ENNReal.ofReal (zeroBiasDensity μ y)) =
      (Ico (-1 : ℝ) 1).indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) := by
    ext y; rw [htail y]; by_cases hy : y ∈ Ico (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_div,
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
  rw [hdens, withDensity_indicator measurableSet_Ico, withDensity_const,
    Measure.restrict_congr_set Ico_ae_eq_Icc]

/-- The symmetric Rademacher distribution is not a fixed point of `zeroBiasMeasure`. -/
theorem zeroBiasMeasure_rademacher_ne_self :
    let μ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    zeroBiasMeasure μ ≠ μ := by
  intro μ h
  have h1 := congrArg (fun ρ : Measure ℝ ↦ ρ {1}) (zeroBiasMeasure_rademacher.symm.trans h)
  have hlhs : ((2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)) {1} = 0 := by
    simp [Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]
  have hrhs : μ {1} = 2⁻¹ := by
    dsimp only [μ]
    simp [Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), show (-1 : ℝ) ≠ 1 by norm_num]
  rw [hlhs, hrhs] at h1; exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h1.symm

/-- Positive non-vacuity witness for `IsZeroBiasMeasure`. -/
theorem exists_isZeroBiasMeasure : ∃ μ ν : Measure ℝ, IsZeroBiasMeasure μ ν :=
  ⟨gaussianReal 0 1, gaussianReal 0 1, isZeroBiasMeasure_gaussianReal_self one_ne_zero⟩

/-- Negative non-vacuity witness for `IsZeroBiasMeasure` on probability measures. -/
theorem exists_not_isZeroBiasMeasure :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ IsZeroBiasMeasure μ ν := by
  obtain ⟨hprob, _, _, _⟩ := rademacher_moments
  exact ⟨_, _, hprob, hprob,
    fun hzb ↦ zeroBiasMeasure_rademacher_ne_self hzb.eq_zeroBiasMeasure.symm⟩

/-- Positive non-vacuity witness for fixed points of `zeroBiasMeasure` among probability laws. -/
theorem exists_zeroBiasMeasure_eq_self :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ zeroBiasMeasure μ = μ :=
  ⟨gaussianReal 0 1, inferInstance, zeroBiasMeasure_gaussianReal one_ne_zero⟩

/-- Negative non-vacuity witness for fixed points of `zeroBiasMeasure` among centered unit-variance
probability laws. -/
theorem exists_zeroBiasMeasure_ne_self :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧
      ∫ x, x ^ 2 ∂μ = 1 ∧ zeroBiasMeasure μ ≠ μ := by
  obtain ⟨hprob, h2, hm, hvar⟩ := rademacher_moments
  exact ⟨_, hprob, h2, hm, hvar, zeroBiasMeasure_rademacher_ne_self⟩

/-- Positive non-vacuity witness for `HasZeroBiasLaw` on a `[Nontrivial]` probability space. -/
theorem exists_hasZeroBiasLaw :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W W' : Ω → ℝ),
      @HasZeroBiasLaw Ω Ω m₀ m₀ W P W' P :=
  ⟨ℝ, inferInstance, inferInstance, gaussianReal 0 1, inferInstance, id, id,
    aemeasurable_id, aemeasurable_id, by
      simpa only [Measure.map_id] using isZeroBiasMeasure_gaussianReal_self one_ne_zero⟩

/-- Negative non-tautology witness for `HasZeroBiasLaw` on a `[Nontrivial]` probability space. -/
theorem exists_not_hasZeroBiasLaw :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W W' : Ω → ℝ),
      ¬ @HasZeroBiasLaw Ω Ω m₀ m₀ W P W' P := by
  obtain ⟨hprob, _, _, _⟩ := rademacher_moments
  refine ⟨ℝ, inferInstance, inferInstance, _, hprob, id, id, fun h ↦ ?_⟩
  have hzb := h.2.2
  rw [Measure.map_id] at hzb
  exact zeroBiasMeasure_rademacher_ne_self hzb.eq_zeroBiasMeasure.symm

/-- **Scale Equivariance of `IsZeroBiasMeasure`**: if `IsZeroBiasMeasure μ ν` and `c ≠ 0`, then
`IsZeroBiasMeasure (μ.map (c * ·)) (ν.map (c * ·))`. -/
theorem IsZeroBiasMeasure.map_const_mul {μ ν : Measure ℝ} (h : IsZeroBiasMeasure μ ν)
    {c : ℝ} (hc : c ≠ 0) :
    IsZeroBiasMeasure (μ.map (fun x ↦ c * x)) (ν.map (fun y ↦ c * y)) := by
  obtain ⟨hprob_μ, hprob_ν, h2, hm, hv, hid⟩ := h
  have hmeas : Measurable (fun x : ℝ ↦ c * x) := by fun_prop
  have hprob_μc : IsProbabilityMeasure (μ.map (fun x ↦ c * x)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ]; simp⟩
  have hprob_νc : IsProbabilityMeasure (ν.map (fun y ↦ c * y)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ]; simp⟩
  have h2c : MemLp id 2 (μ.map (fun x ↦ c * x)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable]; exact h2.const_mul c
  have hmc : ∫ x, x ∂μ.map (fun x ↦ c * x) = 0 := by
    rw [integral_map hmeas.aemeasurable (by fun_prop), integral_const_mul, hm, mul_zero]
  have hvc_eq : ∫ x, x ^ 2 ∂μ.map (fun x ↦ c * x) = c ^ 2 * ∫ x, x ^ 2 ∂μ := by
    rw [integral_map hmeas.aemeasurable (by fun_prop)]; simp_rw [mul_pow, integral_const_mul]
  refine ⟨hprob_μc, hprob_νc, h2c, hmc, hvc_eq ▸ mul_pos (sq_pos_of_ne_zero hc) hv, ?_⟩
  rintro f hf ⟨B, hB⟩; let g : ℝ → ℝ := fun x ↦ c⁻¹ * f (c * x)
  have hgd : ∀ x, HasDerivAt g (deriv f (c * x)) x := fun x ↦
    (((hf.differentiable_one (c * x)).hasDerivAt.comp x
      (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c))).const_mul c⁻¹).congr_deriv
      (by field_simp [hc])
  have hgder : deriv g = fun x ↦ deriv f (c * x) := funext fun x ↦ (hgd x).deriv
  have hgc1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hgd x).differentiableAt, hgder ▸ (hf.continuous_deriv le_rfl).comp (by fun_prop)⟩
  have hstep := hid g hgc1 ⟨B, fun x ↦ by rw [hgder]; exact hB (c * x)⟩
  have hmul_f : AEStronglyMeasurable (fun x : ℝ ↦ x * f x) (μ.map (fun x ↦ c * x)) :=
    (continuous_id.mul hf.continuous).aestronglyMeasurable
  rw [hvc_eq, integral_map hmeas.aemeasurable hmul_f,
    integral_map hmeas.aemeasurable (hf.continuous_deriv le_rfl).aestronglyMeasurable]
  have heq : (fun x ↦ c * x * f (c * x)) = fun x ↦ c ^ 2 * (x * g x) := by
    ext x; dsimp only [g]; field_simp [hc]
  rw [heq, integral_const_mul, hstep, hgder]; ring

/-- **Scale Equivariance of `zeroBiasMeasure`**: for `c ≠ 0` and any measure `μ` on `ℝ`,
`zeroBiasMeasure (μ.map (c * ·)) = (zeroBiasMeasure μ).map (c * ·)`. -/
theorem zeroBiasMeasure_map_const_mul (μ : Measure ℝ) {c : ℝ} (hc : c ≠ 0) :
    zeroBiasMeasure (μ.map (fun x ↦ c * x)) = (zeroBiasMeasure μ).map (fun y ↦ c * y) := by
  classical
  have hmeas : Measurable (fun x : ℝ ↦ c * x) := by fun_prop
  by_cases h : IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ 0 < ∫ x, x ^ 2 ∂μ
  · obtain ⟨hprob, h2, hm, hv⟩ := h
    exact ((isZeroBiasMeasure_zeroBiasMeasure h2 hm hv).map_const_mul hc).eq_zeroBiasMeasure.symm
  · rw [zeroBiasMeasure_eq_zero_of_not h, Measure.map_zero]
    refine zeroBiasMeasure_eq_zero_of_not fun ⟨hprob_c, h2_c, hm_c, hv_c⟩ ↦ h ?_
    have hinv_map : (μ.map (fun x ↦ c * x)).map (fun y ↦ c⁻¹ * y) = μ := by
      rw [Measure.map_map (by fun_prop) hmeas,
        show (fun y ↦ c⁻¹ * y) ∘ (fun x ↦ c * x) = id from funext fun x ↦ by
          simp [Function.comp_apply, inv_mul_cancel_left₀ hc], Measure.map_id]
    have hzb_inv :=
      (isZeroBiasMeasure_zeroBiasMeasure h2_c hm_c hv_c).map_const_mul (inv_ne_zero hc)
    rw [hinv_map] at hzb_inv
    exact ⟨hzb_inv.1, hzb_inv.2.2.1, hzb_inv.2.2.2.1, hzb_inv.2.2.2.2.1⟩
end FixedPointAndEquivariance
end ProbabilityTheory
