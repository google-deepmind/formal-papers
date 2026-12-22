/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Dependence.BivariateDependence
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import PaperLib.Statistics.Dependence.Concordance.Spearman

import PaperLib.Statistics.Dependence.Concordance.ArchimedeanKendall
import PaperLib.Statistics.Dependence.Copula.SurvivalSklar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Capéraà--Genest Concordance Inequality for Positively Dependent Laws

This module formalizes the Capéraà--Genest concordance identity and inequality comparing
Kendall's `τ` and Spearman's `ρ` for bivariate copulas and continuous bivariate probability
laws under tail-monotonicity and total positivity of order 2 (`TP₂`):

1. **Copula Tail-Monotonicity Predicates**: Left-tail decreasing (`Copula.IsLeftTailDecreasing`)
   and right-tail increasing (`Copula.IsRightTailIncreasing`) copulas, survival-copula duality,
   positive quadrant dominance `Copula.indep ≤ C`, and measure-to-copula bridges via Sklar's
   theorem.
2. **Capéraà--Genest Gap Kernel and Exact Concordance Identity**: The continuous kernel
   `Copula.caperaaGenestGap`, its pointwise nonnegativity and strict interior positivity away
   from independence under `LTD + RTI`, and the exact integral representation
   `(sklarCopula π).spearmanRho - kendallTau π = 8 * ∫ z, G(F₁(z₁), F₂(z₂)) dπ(z)`.
3. **Concordance Bounds and `TP₂` Consequences**: Nonnegativity `0 ≤ kendallTau π` under
   `Copula.indep ≤ sklarCopula π`, the non-strict and strict inequalities
   `0 ≤ kendallTau π ≤ (sklarCopula π).spearmanRho` and
   `0 < kendallTau π < (sklarCopula π).spearmanRho` under `LTD + RTI` and under planar `TP₂`
   densities, together with Farlie--Gumbel--Morgenstern exponential witnesses and sharpness at
   independence and countermonotonicity.

All results in this module hold under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.Copula.IsLeftTailDecreasing`,
  `ProbabilityTheory.Copula.IsRightTailIncreasing`,
  `ProbabilityTheory.Copula.isRightTailIncreasing_iff_survival`: copula tail-monotonicity
  predicates and survival duality.
* `ProbabilityTheory.isLeftTailDecreasing_sklarCopula`,
  `ProbabilityTheory.isRightTailIncreasing_sklarCopula_of_neg`: measure-to-copula tail bridges.
* `ProbabilityTheory.Copula.caperaaGenestGap`,
  `ProbabilityTheory.Copula.caperaaGenestGap_nonneg`,
  `ProbabilityTheory.Copula.exists_pos_caperaaGenestGap`: Capéraà--Genest gap kernel,
  pointwise nonnegativity, and strict interior positivity away from `Copula.indep`.
* `ProbabilityTheory.spearmanRho_sub_kendallTau_eq`: exact Capéraà--Genest integral identity.
* `ProbabilityTheory.kendallTau_nonneg_of_indep_le_sklarCopula`,
  `ProbabilityTheory.kendallTau_le_spearmanRho_of_ltd_rti`,
  `ProbabilityTheory.kendallTau_lt_spearmanRho_of_ltd_rti`,
  `ProbabilityTheory.kendallTau_le_spearmanRho_of_isTP2Density`,
  `ProbabilityTheory.kendallTau_lt_spearmanRho_of_isTP2Density`: main concordance inequalities.
* `ProbabilityTheory.sklarCopula_fgmExpMeasure`,
  `ProbabilityTheory.fgmExpMeasure_kendallTau_lt_spearmanRho`,
  `ProbabilityTheory.caperaaGenest_sharpness_witnesses`: concrete `TP₂` and sharpness witnesses.

## Source correspondence

* Capéraà, P. and Genest, C. (1993), *Spearman's `ρ` is larger than Kendall's `τ` for
  positively dependent random variables*, Journal of Nonparametric Statistics, 2(2), 183--194.
* Nelsen, R. B. (2006), *An Introduction to Copulas*, 2nd ed., Springer.

## References

* Ashok Kumar Pathak, Mohd. Arshad, Qazi J. Azhad, Mukti Khetan, Arvind Pandey, *A Novel
  Bivariate Generalized Weibull Distribution with Properties and Applications*, arXiv:2107.11998
  (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_unitInterval_eq_setIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [← unitInterval.measurePreserving_subtypeVal.map_eq,
    unitInterval.measurableEmbedding_subtypeVal.integral_map]

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_unitInterval_eq_setIntegral, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_linear (a b : ℝ) :
    (∫ x in a..b, x) = (b ^ 2 - a ^ 2) / 2 := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
    simpa using ((hasDerivAt_id x).pow 2).div_const 2
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_id'.intervalIntegrable a b)).trans (sub_div _ _ _).symm

private lemma intervalIntegral_one_sub (a b : ℝ) :
    (∫ x in a..b, (1 - x)) = ((1 - a) ^ 2 - (1 - b) ^ 2) / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable a b), intervalIntegral.integral_const,
    intervalIntegral_linear, smul_eq_mul, mul_one]
  ring

namespace Copula

/-! ### 1. Copula Tail-Monotonicity Predicates -/

/-- A bivariate copula `C` is **left-tail decreasing** (`LTD`) in its first coordinate if
`u ↦ C(u, v) / u` is nonincreasing on `(0, 1]`, expressed in division-free cross-multiplied form
as `C u₂ v * u₁ ≤ C u₁ v * u₂` for `u₁ ≤ u₂`. -/
def IsLeftTailDecreasing (C : Copula) : Prop :=
  ∀ ⦃u₁ u₂ v : unitInterval⦄, u₁ ≤ u₂ → C u₂ v * (u₁ : ℝ) ≤ C u₁ v * (u₂ : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.Copula.IsLeftTailDecreasing`. -/
theorem isLeftTailDecreasing_def (C : Copula) :
    C.IsLeftTailDecreasing ↔
      ∀ ⦃u₁ u₂ v : unitInterval⦄, u₁ ≤ u₂ → C u₂ v * (u₁ : ℝ) ≤ C u₁ v * (u₂ : ℝ) :=
  Iff.rfl

/-- Pointwise cross-multiplied characterization of `Copula.IsLeftTailDecreasing`. -/
@[simp, grind =] theorem isLeftTailDecreasing_iff {C : Copula} :
    C.IsLeftTailDecreasing ↔
      ∀ ⦃u₁ u₂ v : unitInterval⦄, u₁ ≤ u₂ → C u₂ v * (u₁ : ℝ) ≤ C u₁ v * (u₂ : ℝ) :=
  Iff.rfl

/-- A bivariate copula `C` is **right-tail increasing** (`RTI`) in its first coordinate if
`u ↦ (1 - v + C(u, v) - u) / (1 - u)` is nondecreasing on `[0, 1)`, equivalently
`u ↦ (v - C(u, v)) / (1 - u)` is nonincreasing, written in division-free form as
`(v - C u₂ v) * (1 - u₁) ≤ (v - C u₁ v) * (1 - u₂)` for `u₁ ≤ u₂`. -/
def IsRightTailIncreasing (C : Copula) : Prop :=
  ∀ ⦃u₁ u₂ v : unitInterval⦄, u₁ ≤ u₂ →
    ((v : ℝ) - C u₂ v) * (1 - (u₁ : ℝ)) ≤ ((v : ℝ) - C u₁ v) * (1 - (u₂ : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.Copula.IsRightTailIncreasing`. -/
theorem isRightTailIncreasing_def (C : Copula) :
    C.IsRightTailIncreasing ↔ ∀ ⦃u₁ u₂ v : unitInterval⦄, u₁ ≤ u₂ →
      ((v : ℝ) - C u₂ v) * (1 - (u₁ : ℝ)) ≤ ((v : ℝ) - C u₁ v) * (1 - (u₂ : ℝ)) :=
  Iff.rfl

/-- Pointwise cross-multiplied characterization of `Copula.IsRightTailIncreasing`. -/
@[simp, grind =] theorem isRightTailIncreasing_iff {C : Copula} :
    C.IsRightTailIncreasing ↔ ∀ ⦃u₁ u₂ v : unitInterval⦄, u₁ ≤ u₂ →
      ((v : ℝ) - C u₂ v) * (1 - (u₁ : ℝ)) ≤ ((v : ℝ) - C u₁ v) * (1 - (u₂ : ℝ)) :=
  Iff.rfl

/-- Survival duality between right-tail increasing and left-tail decreasing copulas: `C` is
right-tail increasing if and only if its survival copula `C.survival` is left-tail decreasing. -/
theorem isRightTailIncreasing_iff_survival {C : Copula} :
    C.IsRightTailIncreasing ↔ C.survival.IsLeftTailDecreasing := by
  refine ⟨fun h s₁ s₂ t hs ↦ ?_, fun h u₁ u₂ v hu ↦ ?_⟩
  · have hsymm : unitInterval.symm s₂ ≤ unitInterval.symm s₁ := by
      rw [← Subtype.coe_le_coe, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      linarith [Subtype.coe_le_coe.mpr hs]
    have h1 := h (v := unitInterval.symm t) hsymm
    simp only [survival_apply, unitInterval.coe_symm_eq] at h1 ⊢
    nlinarith
  · have hsymm : unitInterval.symm u₂ ≤ unitInterval.symm u₁ := by
      rw [← Subtype.coe_le_coe, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      linarith [Subtype.coe_le_coe.mpr hu]
    have h1 := h (v := unitInterval.symm v) hsymm
    simp only [survival_apply, unitInterval.symm_symm, unitInterval.coe_symm_eq] at h1
    nlinarith

/-- Any left-tail decreasing copula dominates the independence copula pointwise. -/
theorem indep_le_of_isLeftTailDecreasing {C : Copula} (h : C.IsLeftTailDecreasing) :
    indep ≤ C := by
  intro u v
  rw [indep_apply]
  have h1 := h (u₁ := u) (u₂ := 1) (v := v) (unitInterval.le_one u)
  rw [C.one_left, Icc.coe_one, mul_one, mul_comm] at h1
  exact h1

/-- Any right-tail increasing copula dominates the independence copula pointwise. -/
theorem indep_le_of_isRightTailIncreasing {C : Copula} (h : C.IsRightTailIncreasing) :
    indep ≤ C := by
  intro u v
  rw [indep_apply]
  have h0 := h (u₁ := 0) (u₂ := u) (v := v) (unitInterval.nonneg u)
  rw [C.zero_left, Icc.coe_zero, sub_zero, mul_one] at h0
  nlinarith

/-! ### 2. Capéraà--Genest Gap Kernel -/

/-- The **Capéraà--Genest concordance gap kernel** of a copula `C`:
`G_C(u, v) = (∫ t : unitInterval, C t v) - (C u v + (1 - u) * v) / 2`. -/
def caperaaGenestGap (C : Copula) (u v : unitInterval) : ℝ :=
  (∫ t : unitInterval, C t v) - (C u v + (1 - (u : ℝ)) * (v : ℝ)) / 2

/-- Definitional unfolding of `ProbabilityTheory.Copula.caperaaGenestGap`. -/
theorem caperaaGenestGap_def (C : Copula) (u v : unitInterval) :
    C.caperaaGenestGap u v =
      (∫ t : unitInterval, C t v) - (C u v + (1 - (u : ℝ)) * (v : ℝ)) / 2 := (rfl)

private lemma continuous_integral_slice_left (C : Copula) :
    Continuous (fun v : unitInterval ↦ ∫ t : unitInterval, C t v) := by
  have hc (v : unitInterval) : Continuous (fun t : unitInterval ↦ C t v) :=
    C.continuous_uncurry.comp (continuous_id'.prodMk continuous_const)
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun v₁ v₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
    ← integral_sub (integrable_of_continuous_compact (hc v₁))
      (integrable_of_continuous_compact (hc v₂))]
  calc |∫ t : unitInterval, (C t v₁ - C t v₂)|
      ≤ ∫ t : unitInterval, |C t v₁ - C t v₂| := abs_integral_le_integral_abs
    _ ≤ ∫ _ : unitInterval, |(v₁ : ℝ) - v₂| := by
        exact integral_mono (integrable_of_continuous_compact ((hc v₁).sub (hc v₂)).abs)
          (integrable_const _) fun t ↦ C.abs_sub_right t v₂ v₁
    _ = |(v₁ : ℝ) - v₂| := by simp

/-- Joint continuity of the Capéraà--Genest gap kernel on `unitInterval × unitInterval`. -/
theorem continuous_caperaaGenestGap (C : Copula) :
    Continuous (Function.uncurry C.caperaaGenestGap) := by
  have h1 : Continuous (fun p : unitInterval × unitInterval ↦ ∫ t : unitInterval, C t p.2) :=
    (continuous_integral_slice_left C).comp continuous_snd
  have h2 : Continuous (fun p : unitInterval × unitInterval ↦
      (C p.1 p.2 + (1 - (p.1 : ℝ)) * (p.2 : ℝ)) / 2) :=
    (C.continuous_uncurry.add
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
        (continuous_subtypeVal.comp continuous_snd))).div_const 2
  exact h1.sub h2

private lemma continuous_cdf_left (C : Copula) (y : ℝ) : Continuous (fun t : ℝ ↦ C.cdf t y) :=
  C.continuous_uncurry_cdf.comp (continuous_id.prodMk continuous_const)

private lemma mul_div_le_cdf_of_ltd {C : Copula} (hLTD : C.IsLeftTailDecreasing)
    {u v : unitInterval} (hu : 0 < (u : ℝ)) {t : ℝ} (ht0 : 0 ≤ t) (htu : t ≤ u) :
    t * (C u v / u) ≤ C.cdf t v := by
  let t' : unitInterval := ⟨t, ht0, htu.trans u.property.2⟩
  have hcdf : C.cdf t v = C t' v := by
    simpa only [Subtype.eta] using C.cdf_of_mem_Icc ⟨ht0, htu.trans u.property.2⟩ v.property
  rw [hcdf, ← mul_div_assoc, div_le_iff₀ hu, mul_comm t]
  exact hLTD (Subtype.mk_le_mk.mpr htu)

private lemma ltd_intervalIntegral_le {C : Copula} (hLTD : C.IsLeftTailDecreasing)
    (u v : unitInterval) :
    (u : ℝ) * C u v / 2 ≤ ∫ t in (0 : ℝ)..(u : ℝ), C.cdf t v := by
  rcases eq_or_lt_of_le u.property.1 with hu0 | hu_pos
  · rw [← hu0, intervalIntegral.integral_same]; norm_num
  · have hlin : (∫ t in (0 : ℝ)..(u : ℝ), t * (C u v / u)) = (u : ℝ) * C u v / 2 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral_linear]
      have hne : (u : ℝ) ≠ 0 := hu_pos.ne'
      field_simp [hne]; ring
    rw [← hlin]
    exact intervalIntegral.integral_mono_on u.property.1
      ((continuous_id.mul continuous_const).intervalIntegrable 0 u)
      ((continuous_cdf_left C v).intervalIntegrable 0 u)
      fun t ht ↦ mul_div_le_cdf_of_ltd hLTD hu_pos ht.1 ht.2

private lemma rti_intervalIntegral_le {C : Copula} (hRTI : C.IsRightTailIncreasing)
    (u v : unitInterval) :
    (1 - (u : ℝ)) * ((v : ℝ) + C u v) / 2 ≤ ∫ t in (u : ℝ)..1, C.cdf t v := by
  rcases eq_or_lt_of_le u.property.2 with hu1 | hu_lt
  · rw [hu1, intervalIntegral.integral_same]; norm_num
  · have h1u : 0 < 1 - (u : ℝ) := sub_pos.mpr hu_lt
    let slope : ℝ := ((v : ℝ) - C u v) / (1 - (u : ℝ))
    have hlin : (∫ t in (u : ℝ)..1, ((v : ℝ) - (1 - t) * slope)) =
        (1 - (u : ℝ)) * ((v : ℝ) + C u v) / 2 := by
      have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * slope) volume u 1 :=
        ((continuous_const.sub continuous_id').mul continuous_const).intervalIntegrable u 1
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_rhs,
        intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
        intervalIntegral_one_sub, smul_eq_mul]
      dsimp only [slope]
      have hne : 1 - (u : ℝ) ≠ 0 := h1u.ne'
      field_simp [hne]; ring
    rw [← hlin]
    refine intervalIntegral.integral_mono_on u.property.2
      ((continuous_const.sub ((continuous_const.sub continuous_id).mul
        continuous_const)).intervalIntegrable u 1)
      ((continuous_cdf_left C v).intervalIntegrable u 1) fun t ht ↦ ?_
    let t' : unitInterval := ⟨t, u.property.1.trans ht.1, ht.2⟩
    have hcdf : C.cdf t v = C t' v := by
      simpa only [Subtype.eta] using C.cdf_of_mem_Icc ⟨u.property.1.trans ht.1, ht.2⟩ v.property
    have hle := hRTI (u₁ := u) (u₂ := t') (v := v) (Subtype.mk_le_mk.mpr ht.1)
    have hdiv : (v : ℝ) - C t' v ≤ (1 - t) * slope := by
      dsimp only [slope]
      rw [← mul_div_assoc, le_div_iff₀ h1u, mul_comm (1 - t)]
      exact hle
    linarith [hcdf]

/-- **Pointwise nonnegativity of the Capéraà--Genest gap**: if `C` is both left-tail decreasing
and right-tail increasing, then `0 ≤ C.caperaaGenestGap u v` for all `u, v : unitInterval`. -/
theorem caperaaGenestGap_nonneg {C : Copula} (hLTD : C.IsLeftTailDecreasing)
    (hRTI : C.IsRightTailIncreasing) (u v : unitInterval) :
    0 ≤ C.caperaaGenestGap u v := by
  rw [caperaaGenestGap_def]
  have hint_eq : (∫ t : unitInterval, C t v) =
      (∫ t in (0 : ℝ)..(u : ℝ), C.cdf t v) + ∫ t in (u : ℝ)..1, C.cdf t v := by
    have hcoe : (∫ t : unitInterval, C t v) = ∫ t : unitInterval, C.cdf t v :=
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (C.cdf_coe t v).symm)
    rw [hcoe, integral_unitInterval_eq_intervalIntegral (fun t ↦ C.cdf t v),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_cdf_left C v).intervalIntegrable 0 u)
        ((continuous_cdf_left C v).intervalIntegrable u 1)]
  rw [hint_eq]
  linarith [ltd_intervalIntegral_le hLTD u v, rti_intervalIntegral_le hRTI u v]

/-- **Strict interior positivity of the Capéraà--Genest gap**: if `C` is left-tail decreasing,
right-tail increasing, and distinct from `Copula.indep`, then `C.caperaaGenestGap` is strictly
positive at some interior point `(u, v)` with `(u : ℝ) ∈ (0, 1)` and `(v : ℝ) ∈ (0, 1)`. -/
theorem exists_pos_caperaaGenestGap {C : Copula} (hLTD : C.IsLeftTailDecreasing)
    (hRTI : C.IsRightTailIncreasing) (hne : C ≠ Copula.indep) :
    ∃ u v : unitInterval, (u : ℝ) ∈ Set.Ioo 0 1 ∧ (v : ℝ) ∈ Set.Ioo 0 1 ∧
      0 < C.caperaaGenestGap u v := by
  have hex : ∃ u₀ v₀ : unitInterval, indep u₀ v₀ < C u₀ v₀ := by
    by_contra! hle
    exact hne (Copula.ext fun u v ↦
      le_antisymm (hle u v) (indep_le_of_isLeftTailDecreasing hLTD u v))
  rcases hex with ⟨u₀, v₀, hlt⟩
  rw [indep_apply] at hlt
  have hu₀_pos : 0 < (u₀ : ℝ) := by
    rcases eq_or_lt_of_le u₀.property.1 with h0 | hp
    · exfalso; have h0' : u₀ = 0 := Subtype.ext h0.symm; simp [h0'] at hlt
    · exact hp
  have hu₀_lt1 : (u₀ : ℝ) < 1 := by
    rcases eq_or_lt_of_le u₀.property.2 with h1 | hp
    · exfalso; have h1' : u₀ = 1 := Subtype.ext h1; simp [h1'] at hlt
    · exact hp
  have hv₀_pos : 0 < (v₀ : ℝ) := by
    rcases eq_or_lt_of_le v₀.property.1 with h0 | hp
    · exfalso; have h0' : v₀ = 0 := Subtype.ext h0.symm; simp [h0'] at hlt
    · exact hp
  have hv₀_lt1 : (v₀ : ℝ) < 1 := by
    rcases eq_or_lt_of_le v₀.property.2 with h1 | hp
    · exfalso; have h1' : v₀ = 1 := Subtype.ext h1; simp [h1'] at hlt
    · exact hp
  have hC_pos : 0 < C u₀ v₀ := (mul_pos hu₀_pos hv₀_pos).trans hlt
  let r : ℝ := (u₀ : ℝ) * v₀ / C u₀ v₀
  have hr_lt1 : r < 1 := (div_lt_one hC_pos).mpr hlt
  have hu₀_le_r : (u₀ : ℝ) ≤ r := by
    dsimp only [r]
    rw [le_div_iff₀ hC_pos]
    exact mul_le_mul_of_nonneg_left (C.le_right u₀ v₀) hu₀_pos.le
  let u₁_val : ℝ := (r + 1) / 2
  have hu₀_lt_u₁ : (u₀ : ℝ) < u₁_val := by dsimp only [u₁_val]; linarith
  have hr_lt_u₁ : r < u₁_val := by dsimp only [u₁_val]; linarith
  have hu₁_lt1 : u₁_val < 1 := by dsimp only [u₁_val]; linarith
  have hu₁_pos : 0 < u₁_val := hu₀_pos.trans hu₀_lt_u₁
  let u₁ : unitInterval := ⟨u₁_val, hu₁_pos.le, hu₁_lt1.le⟩
  refine ⟨u₁, v₀, ⟨hu₁_pos, hu₁_lt1⟩, ⟨hv₀_pos, hv₀_lt1⟩, ?_⟩
  let g : ℝ → ℝ := fun t ↦ C.cdf t v₀ - t * (C u₁ v₀ / u₁_val)
  have hg_cont : Continuous g :=
    (continuous_cdf_left C v₀).sub (continuous_id.mul continuous_const)
  have hg_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) u₁_val, 0 ≤ g t := fun t ht ↦
    sub_nonneg.mpr (mul_div_le_cdf_of_ltd (u := u₁) hLTD hu₁_pos ht.1.le ht.2)
  have hg_u₀ : 0 < g u₀ := by
    dsimp only [g]
    rw [C.cdf_coe, sub_pos, ← mul_div_assoc, div_lt_iff₀ hu₁_pos, mul_comm (u₀ : ℝ)]
    have hrC : r * C u₀ v₀ = (u₀ : ℝ) * v₀ := div_mul_cancel₀ _ hC_pos.ne'
    calc C u₁ v₀ * u₀ ≤ (v₀ : ℝ) * u₀ :=
          mul_le_mul_of_nonneg_right (C.le_right u₁ v₀) hu₀_pos.le
      _ = r * C u₀ v₀ := by rw [hrC, mul_comm]
      _ < u₁_val * C u₀ v₀ := mul_lt_mul_of_pos_right hr_lt_u₁ hC_pos
      _ = C u₀ v₀ * u₁_val := mul_comm _ _
  have hg_int_pos : 0 < ∫ t in (0 : ℝ)..u₁_val, g t := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae'
      (by rw [Set.uIoc_of_le hu₁_pos.le]
          exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hg_nonneg))
      (hg_cont.intervalIntegrable 0 u₁_val)]
    refine ⟨hu₁_pos, ?_⟩
    have hopen : IsOpen (Function.support g ∩ Set.Ioo (0 : ℝ) u₁_val) :=
      (hg_cont.isOpen_preimage {0}ᶜ isOpen_compl_singleton).inter isOpen_Ioo
    have hne_set : (Function.support g ∩ Set.Ioo (0 : ℝ) u₁_val).Nonempty :=
      ⟨u₀, hg_u₀.ne', hu₀_pos, hu₀_lt_u₁⟩
    exact (hopen.measure_pos volume hne_set).trans_le
      (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
  have hg_eval : (∫ t in (0 : ℝ)..u₁_val, g t) =
      (∫ t in (0 : ℝ)..u₁_val, C.cdf t v₀) - u₁_val * C u₁ v₀ / 2 := by
    dsimp only [g]
    have hint_lin : IntervalIntegrable (fun t : ℝ ↦ t * (C u₁ v₀ / u₁_val)) volume 0 u₁_val :=
      (continuous_id'.mul continuous_const).intervalIntegrable 0 u₁_val
    rw [intervalIntegral.integral_sub ((continuous_cdf_left C v₀).intervalIntegrable 0 u₁_val)
        hint_lin,
      intervalIntegral.integral_mul_const, intervalIntegral_linear]
    have hne1 : u₁_val ≠ 0 := hu₁_pos.ne'
    field_simp [hne1]; ring
  have hsplit : (∫ t : unitInterval, C t v₀) =
      (∫ t in (0 : ℝ)..u₁_val, C.cdf t v₀) + ∫ t in u₁_val..1, C.cdf t v₀ := by
    have hcoe : (∫ t : unitInterval, C t v₀) = ∫ t : unitInterval, C.cdf t v₀ :=
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (C.cdf_coe t v₀).symm)
    rw [hcoe, integral_unitInterval_eq_intervalIntegral (fun t ↦ C.cdf t v₀),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_cdf_left C v₀).intervalIntegrable 0 u₁_val)
        ((continuous_cdf_left C v₀).intervalIntegrable u₁_val 1)]
  rw [caperaaGenestGap_def, hsplit]
  have hrti := rti_intervalIntegral_le hRTI u₁ v₀
  change (1 - u₁_val) * ((v₀ : ℝ) + C u₁ v₀) / 2 ≤ ∫ t in u₁_val..1, C.cdf t v₀ at hrti
  change 0 < ((∫ t in (0 : ℝ)..u₁_val, C.cdf t v₀) + ∫ t in u₁_val..1, C.cdf t v₀) -
    (C u₁ v₀ + (1 - u₁_val) * (v₀ : ℝ)) / 2
  linarith

end Copula

/-! ### 3. Measure-to-Copula Tail Bridges and Exact Concordance Identity -/

/-- If a bivariate probability measure `π` with atom-free marginals satisfies
`IsLeftTailDecreasing π`, then its Sklar copula `sklarCopula π` satisfies
`Copula.IsLeftTailDecreasing`. -/
theorem isLeftTailDecreasing_sklarCopula {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (h : IsLeftTailDecreasing π) :
    (sklarCopula π).IsLeftTailDecreasing := by
  let C : Copula := sklarCopula π
  let Φ : unitInterval × unitInterval × unitInterval → ℝ := fun q ↦
    C (max q.1 q.2.1) q.2.2 * (min q.1 q.2.1 : ℝ) -
      C (min q.1 q.2.1) q.2.2 * (max q.1 q.2.1 : ℝ)
  have hmax_c : Continuous (fun q : unitInterval × unitInterval × unitInterval ↦ max q.1 q.2.1) :=
    continuous_fst.max (continuous_fst.comp continuous_snd)
  have hmin_c : Continuous (fun q : unitInterval × unitInterval × unitInterval ↦ min q.1 q.2.1) :=
    continuous_fst.min (continuous_fst.comp continuous_snd)
  have hΦ_cont : Continuous Φ :=
    ((C.continuous_uncurry.comp (hmax_c.prodMk (continuous_snd.comp continuous_snd))).mul
      (continuous_subtypeVal.comp hmin_c)).sub
      ((C.continuous_uncurry.comp (hmin_c.prodMk (continuous_snd.comp continuous_snd))).mul
        (continuous_subtypeVal.comp hmax_c))
  have hdense : Dense (Set.range (cdfUnit π.fst) ×ˢ
      (Set.range (cdfUnit π.fst) ×ˢ Set.range (cdfUnit π.snd))) :=
    (dense_range_cdfUnit π.fst).prod
      ((dense_range_cdfUnit π.fst).prod (dense_range_cdfUnit π.snd))
  have hmono_u : Monotone (cdfUnit π.fst) := fun a b hab ↦
    Subtype.coe_le_coe.mp (by simpa only [coe_cdfUnit] using monotone_cdf π.fst hab)
  have hsub : Set.range (cdfUnit π.fst) ×ˢ
      (Set.range (cdfUnit π.fst) ×ˢ Set.range (cdfUnit π.snd)) ⊆ {q | Φ q ≤ 0} := by
    rintro ⟨_, _, _⟩ ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩, ⟨y, rfl⟩⟩
    change Φ (cdfUnit π.fst x₁, cdfUnit π.fst x₂, cdfUnit π.snd y) ≤ 0
    dsimp only [Φ, C]
    rw [← hmono_u.map_max, ← hmono_u.map_min, coe_cdfUnit, coe_cdfUnit,
      ← (monotone_cdf π.fst).map_min, ← (monotone_cdf π.fst).map_max,
      ← jointCdf_eq_sklarCopula, ← jointCdf_eq_sklarCopula]
    linarith [isLeftTailDecreasing_iff.mp h (y := y) (min_le_max : min x₁ x₂ ≤ max x₁ x₂)]
  have hall : ∀ q, Φ q ≤ 0 := fun q ↦ by
    have hcl := (isClosed_le hΦ_cont continuous_const).closure_subset_iff.mpr hsub
    rw [hdense.closure_eq] at hcl
    exact hcl (Set.mem_univ q)
  intro u₁ u₂ v hu
  have hq := hall (u₁, u₂, v)
  have hu' : (u₁ : ℝ) ≤ u₂ := Subtype.coe_le_coe.mpr hu
  dsimp only [Φ, C] at hq
  rw [max_eq_right hu, min_eq_left hu, min_eq_left hu', max_eq_right hu'] at hq
  linarith

/-- If the negated law `π.map (Prod.map Neg.neg Neg.neg)` of a bivariate probability measure `π`
with atom-free marginals is left-tail decreasing, then `sklarCopula π` is right-tail
increasing. -/
theorem isRightTailIncreasing_sklarCopula_of_neg {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (h : IsLeftTailDecreasing (π.map (Prod.map Neg.neg Neg.neg))) :
    (sklarCopula π).IsRightTailIncreasing := by
  have hneg : StrictAnti (Neg.neg : ℝ → ℝ) := fun _ _ hxy ↦ neg_lt_neg hxy
  let _ : NullSingletonClass (π.map (Prod.map Neg.neg Neg.neg)).fst :=
    nullSingletonClass_fst_map_prodMap π hneg.antitone.measurable
      hneg.injective hneg.antitone.measurable
  let _ : NullSingletonClass (π.map (Prod.map Neg.neg Neg.neg)).snd :=
    nullSingletonClass_snd_map_prodMap π hneg.antitone.measurable
      hneg.antitone.measurable hneg.injective
  have hcop := sklarCopula_map_prodMap_of_strictAnti π hneg hneg
  rw [survivalCopula_def] at hcop
  have hltd := isLeftTailDecreasing_sklarCopula
    (π := π.map (Prod.map Neg.neg Neg.neg)) h
  rw [hcop] at hltd
  exact Copula.isRightTailIncreasing_iff_survival.mpr hltd

private lemma integral_cdf_marginal (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : (∫ x, cdf ν x ∂ν) = 1 / 2 := by
  have hm := integral_map (μ := ν) (monotone_cdf ν).measurable.aemeasurable aestronglyMeasurable_id
  rw [ν.cdf_map_eq_volume_restrict, ← integral_unitInterval_eq_setIntegral id] at hm
  have hcoe : (∫ u : unitInterval, id (u : ℝ)) = 1 / 2 := by
    rw [integral_unitInterval_eq_intervalIntegral id]
    simpa only [id_eq] using (intervalIntegral_linear 0 1).trans (by norm_num)
  exact hm.symm.trans hcoe

private lemma integral_one_sub_cdf_mul_one_sub_cdf (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    (∫ z, (1 - cdf π.fst z.1) * (1 - cdf π.snd z.2) ∂π) =
      ∫ p : unitInterval × unitInterval, sklarCopula π p.1 p.2 := by
  let E : Set ((ℝ × ℝ) × (unitInterval × unitInterval)) :=
    {q | cdf π.fst q.1.1 ≤ q.2.1 ∧ cdf π.snd q.1.2 ≤ q.2.2}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le ((monotone_cdf π.fst).measurable.comp (measurable_fst.comp measurable_fst))
      (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd))).inter
      (measurableSet_le ((monotone_cdf π.snd).measurable.comp (measurable_snd.comp measurable_fst))
        (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)))
  let Ψ : (ℝ × ℝ) × (unitInterval × unitInterval) → ℝ := E.indicator 1
  have hΨ_int : Integrable Ψ (π.prod (volume : Measure (unitInterval × unitInterval))) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hIci_int (x : unitInterval) :
      (∫ u : unitInterval, (Set.Ici x).indicator (1 : unitInterval → ℝ) u) = 1 - (x : ℝ) := by
    rw [integral_indicator_one measurableSet_Ici, measureReal_def, unitInterval.volume_Ici,
      ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg x)]
  have hΨ_left (z : ℝ × ℝ) : (∫ p : unitInterval × unitInterval, Ψ (z, p)) =
      (1 - cdf π.fst z.1) * (1 - cdf π.snd z.2) := by
    let u₀ : unitInterval := cdfUnit π.fst z.1
    let v₀ : unitInterval := cdfUnit π.snd z.2
    have hprod_ind (p : unitInterval × unitInterval) :
        Ψ (z, p) = (Set.Ici u₀).indicator (1 : unitInterval → ℝ) p.1 *
          (Set.Ici v₀).indicator (1 : unitInterval → ℝ) p.2 := by
      have hu_iff : cdf π.fst z.1 ≤ p.1 ↔ p.1 ∈ Set.Ici u₀ := by
        rw [Set.mem_Ici, ← Subtype.coe_le_coe, coe_cdfUnit]
      have hv_iff : cdf π.snd z.2 ≤ p.2 ↔ p.2 ∈ Set.Ici v₀ := by
        rw [Set.mem_Ici, ← Subtype.coe_le_coe, coe_cdfUnit]
      by_cases hu : p.1 ∈ Set.Ici u₀ <;> by_cases hv : p.2 ∈ Set.Ici v₀ <;>
        simp [Ψ, E, hu, hv, hu_iff, hv_iff]
    simp_rw [hprod_ind]
    rw [Measure.volume_eq_prod unitInterval unitInterval, integral_prod_mul, hIci_int, hIci_int,
      coe_cdfUnit, coe_cdfUnit]
  have hΨ_right (p : unitInterval × unitInterval) :
      (∫ z : ℝ × ℝ, Ψ (z, p) ∂π) = sklarCopula π p.1 p.2 := by
    have hm : MeasurableSet {z : ℝ × ℝ | cdf π.fst z.1 ≤ p.1 ∧ cdf π.snd z.2 ≤ p.2} :=
      (measurableSet_le ((monotone_cdf π.fst).measurable.comp measurable_fst)
        measurable_const).inter
        (measurableSet_le ((monotone_cdf π.snd).measurable.comp measurable_snd) measurable_const)
    exact (integral_indicator_one hm).trans (sklarCopula_apply π p.1 p.2).symm
  calc (∫ z, (1 - cdf π.fst z.1) * (1 - cdf π.snd z.2) ∂π)
      = ∫ z : ℝ × ℝ, (∫ p : unitInterval × unitInterval, Ψ (z, p)) ∂π := by simp_rw [← hΨ_left]
    _ = ∫ p : unitInterval × unitInterval, ∫ z : ℝ × ℝ, Ψ (z, p) ∂π :=
        (integral_prod Ψ hΨ_int).symm.trans (integral_prod_symm Ψ hΨ_int)
    _ = ∫ p : unitInterval × unitInterval, sklarCopula π p.1 p.2 := by simp_rw [hΨ_right]

private lemma integrable_of_measurable_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact hB x)

private lemma integral_cdf_mul_cdf (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    (∫ z, cdf π.fst z.1 * cdf π.snd z.2 ∂π) =
      1 / 4 + (sklarCopula π).spearmanRho / 12 := by
  have hF₁_m : Measurable (fun z : ℝ × ℝ ↦ cdf π.fst z.1) :=
    (monotone_cdf π.fst).measurable.comp measurable_fst
  have hF₂_m : Measurable (fun z : ℝ × ℝ ↦ cdf π.snd z.2) :=
    (monotone_cdf π.snd).measurable.comp measurable_snd
  have hF₁_int : Integrable (fun z : ℝ × ℝ ↦ cdf π.fst z.1) π :=
    integrable_of_measurable_abs_le hF₁_m fun z ↦
      abs_le.mpr ⟨by linarith [cdf_nonneg π.fst z.1], cdf_le_one π.fst z.1⟩
  have hF₂_int : Integrable (fun z : ℝ × ℝ ↦ cdf π.snd z.2) π :=
    integrable_of_measurable_abs_le hF₂_m fun z ↦
      abs_le.mpr ⟨by linarith [cdf_nonneg π.snd z.2], cdf_le_one π.snd z.2⟩
  have hprod_int : Integrable (fun z : ℝ × ℝ ↦ cdf π.fst z.1 * cdf π.snd z.2) π :=
    integrable_of_measurable_abs_le (hF₁_m.mul hF₂_m) fun z ↦ by
      rw [abs_of_nonneg (mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _))]
      exact (mul_le_of_le_one_right (cdf_nonneg _ _) (cdf_le_one _ _)).trans (cdf_le_one _ _)
  have hF₁_eval : (∫ z : ℝ × ℝ, cdf π.fst z.1 ∂π) = 1 / 2 := by
    rw [← integral_map measurable_fst.aemeasurable
      (monotone_cdf π.fst).measurable.aestronglyMeasurable]
    exact integral_cdf_marginal π.fst
  have hF₂_eval : (∫ z : ℝ × ℝ, cdf π.snd z.2 ∂π) = 1 / 2 := by
    rw [← integral_map measurable_snd.aemeasurable
      (monotone_cdf π.snd).measurable.aestronglyMeasurable]
    exact integral_cdf_marginal π.snd
  have hcop := integral_one_sub_cdf_mul_one_sub_cdf π
  have hfun : (fun z : ℝ × ℝ ↦ (1 - cdf π.fst z.1) * (1 - cdf π.snd z.2)) =
      fun z ↦ ((1 - cdf π.fst z.1) - cdf π.snd z.2) + cdf π.fst z.1 * cdf π.snd z.2 :=
    funext fun _ ↦ by ring
  have h1F₁_int : Integrable (fun z : ℝ × ℝ ↦ 1 - cdf π.fst z.1) π :=
    (integrable_const 1).sub hF₁_int
  have h1F₁2_int : Integrable (fun z : ℝ × ℝ ↦ 1 - cdf π.fst z.1 - cdf π.snd z.2) π :=
    h1F₁_int.sub hF₂_int
  rw [hfun, integral_add h1F₁2_int hprod_int,
    integral_sub h1F₁_int hF₂_int,
    integral_sub (integrable_const 1) hF₁_int, integral_const, probReal_univ, one_smul,
    hF₁_eval, hF₂_eval] at hcop
  have hrho := (sklarCopula π).spearmanRho_def
  linarith

/-- **Capéraà--Genest concordance gap identity**: for any bivariate probability measure `π` with
atom-free marginals, the difference between Spearman's `ρ` of its Sklar copula and Kendall's `τ`
equals eight times the `π`-expectation of `(sklarCopula π).caperaaGenestGap` evaluated at the
marginal probability integral transforms. -/
theorem spearmanRho_sub_kendallTau_eq (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    (sklarCopula π).spearmanRho - kendallTau π =
      8 * ∫ z, (sklarCopula π).caperaaGenestGap (cdfUnit π.fst z.1) (cdfUnit π.snd z.2) ∂π := by
  let C : Copula := sklarCopula π
  let g : unitInterval → ℝ := fun v ↦ ∫ t : unitInterval, C t v
  have hg_cont : Continuous g := Copula.continuous_integral_slice_left C
  have hslice_m : Measurable (fun z : ℝ × ℝ ↦ g (cdfUnit π.snd z.2)) := by
    have heq : (fun z : ℝ × ℝ ↦ g (cdfUnit π.snd z.2)) =
        fun z ↦ g (Set.projIcc 0 1 zero_le_one (cdf π.snd z.2)) :=
      funext fun z ↦ by rw [projIcc_cdf]
    rw [heq]
    exact hg_cont.measurable.comp
      (continuous_projIcc.measurable.comp ((monotone_cdf π.snd).measurable.comp measurable_snd))
  have hslice_int : Integrable (fun z : ℝ × ℝ ↦ g (cdfUnit π.snd z.2)) π :=
    integrable_of_measurable_abs_le hslice_m fun z ↦ by
      dsimp only [g]
      calc |∫ t : unitInterval, C t (cdfUnit π.snd z.2)|
          ≤ ∫ t : unitInterval, |C t (cdfUnit π.snd z.2)| := abs_integral_le_integral_abs
        _ ≤ ∫ _ : unitInterval, (1 : ℝ) := by
            refine integral_mono (integrable_of_continuous_compact ?_) (integrable_const 1)
              fun t ↦ abs_le.mpr ⟨by linarith [C.nonneg t (cdfUnit π.snd z.2)],
                C.le_one t (cdfUnit π.snd z.2)⟩
            exact (C.continuous_uncurry.comp (continuous_id.prodMk continuous_const)).abs
        _ = 1 := by simp
  have hslice_eval : (∫ z : ℝ × ℝ, g (cdfUnit π.snd z.2) ∂π) =
      (C.spearmanRho + 3) / 12 := by
    let h : ℝ → ℝ := fun s ↦ g (Set.projIcc 0 1 zero_le_one s)
    have hh_cont : Continuous h := hg_cont.comp continuous_projIcc
    have heq : (fun z : ℝ × ℝ ↦ g (cdfUnit π.snd z.2)) = fun z ↦ h (cdf π.snd z.2) :=
      funext fun z ↦ by dsimp only [h]; rw [projIcc_cdf]
    have hhF_aesm : AEStronglyMeasurable (fun y : ℝ ↦ h (cdf π.snd y)) π.snd :=
      (hh_cont.measurable.comp (monotone_cdf π.snd).measurable).aestronglyMeasurable
    rw [heq, ← integral_map measurable_snd.aemeasurable hhF_aesm,
      ← integral_map (monotone_cdf π.snd).measurable.aemeasurable hh_cont.aestronglyMeasurable,
      show Measure.map Prod.snd π = π.snd from rfl,
      π.snd.cdf_map_eq_volume_restrict, ← integral_unitInterval_eq_setIntegral h]
    have hh_coe : (∫ v : unitInterval, h v) = ∫ v : unitInterval, g v :=
      integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [h]; rw [Set.projIcc_val zero_le_one v])
    rw [hh_coe]
    have hfub : (∫ v : unitInterval, g v) = ∫ p : unitInterval × unitInterval, C p.1 p.2 := by
      dsimp only [g]
      rw [Measure.volume_eq_prod unitInterval unitInterval]
      exact (integral_prod_symm (fun p : unitInterval × unitInterval ↦ C p.1 p.2)
        (integrable_of_continuous_compact C.continuous_uncurry)).symm
    rw [hfub]
    have hrho := C.spearmanRho_def
    linarith
  have hF₁_m : Measurable (fun z : ℝ × ℝ ↦ cdf π.fst z.1) :=
    (monotone_cdf π.fst).measurable.comp measurable_fst
  have hF₂_m : Measurable (fun z : ℝ × ℝ ↦ cdf π.snd z.2) :=
    (monotone_cdf π.snd).measurable.comp measurable_snd
  have hC_m : Measurable (fun z : ℝ × ℝ ↦ jointCdf π z.1 z.2) := by
    have heq : (fun z : ℝ × ℝ ↦ jointCdf π z.1 z.2) =
        fun z ↦ C.cdf (cdf π.fst z.1) (cdf π.snd z.2) :=
      funext fun z ↦ jointCdf_eq_sklarCopula_cdf π z.1 z.2
    rw [heq]
    exact C.continuous_uncurry_cdf.measurable.comp (hF₁_m.prodMk hF₂_m)
  have hC_int : Integrable (fun z : ℝ × ℝ ↦ jointCdf π z.1 z.2) π :=
    integrable_of_measurable_abs_le hC_m fun z ↦
      abs_le.mpr ⟨by linarith [jointCdf_nonneg π z.1 z.2], jointCdf_le_one π z.1 z.2⟩
  have h1F₁F₂_int : Integrable (fun z : ℝ × ℝ ↦ (1 - cdf π.fst z.1) * cdf π.snd z.2) π :=
    integrable_of_measurable_abs_le ((measurable_const.sub hF₁_m).mul hF₂_m) fun z ↦ by
      have h1 : 0 ≤ 1 - cdf π.fst z.1 := sub_nonneg.mpr (cdf_le_one _ _)
      rw [abs_of_nonneg (mul_nonneg h1 (cdf_nonneg _ _))]
      exact (mul_le_of_le_one_right h1 (cdf_le_one _ _)).trans (sub_le_self 1 (cdf_nonneg _ _))
  have h1F₁F₂_eval : (∫ z : ℝ × ℝ, (1 - cdf π.fst z.1) * cdf π.snd z.2 ∂π) =
      1 / 4 - C.spearmanRho / 12 := by
    have hF₂_int : Integrable (fun z : ℝ × ℝ ↦ cdf π.snd z.2) π :=
      integrable_of_measurable_abs_le hF₂_m fun z ↦
        abs_le.mpr ⟨by linarith [cdf_nonneg π.snd z.2], cdf_le_one π.snd z.2⟩
    have hprod_int : Integrable (fun z : ℝ × ℝ ↦ cdf π.fst z.1 * cdf π.snd z.2) π :=
      integrable_of_measurable_abs_le (hF₁_m.mul hF₂_m) fun z ↦ by
        rw [abs_of_nonneg (mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _))]
        exact (mul_le_of_le_one_right (cdf_nonneg _ _) (cdf_le_one _ _)).trans (cdf_le_one _ _)
    have hfun : (fun z : ℝ × ℝ ↦ (1 - cdf π.fst z.1) * cdf π.snd z.2) =
        fun z ↦ cdf π.snd z.2 - cdf π.fst z.1 * cdf π.snd z.2 := funext fun _ ↦ by ring
    have hF₂_eval : (∫ z : ℝ × ℝ, cdf π.snd z.2 ∂π) = 1 / 2 := by
      rw [← integral_map measurable_snd.aemeasurable
        (monotone_cdf π.snd).measurable.aestronglyMeasurable]
      exact integral_cdf_marginal π.snd
    rw [hfun, integral_sub hF₂_int hprod_int, hF₂_eval, integral_cdf_mul_cdf π]
    ring
  have hgap_fun : (fun z : ℝ × ℝ ↦ C.caperaaGenestGap (cdfUnit π.fst z.1) (cdfUnit π.snd z.2)) =
      fun z ↦ g (cdfUnit π.snd z.2) -
        (jointCdf π z.1 z.2 + (1 - cdf π.fst z.1) * cdf π.snd z.2) / 2 := by
    ext z
    dsimp only [Copula.caperaaGenestGap, g]
    rw [← jointCdf_eq_sklarCopula, coe_cdfUnit, coe_cdfUnit]
  have hsum_int : Integrable (fun z : ℝ × ℝ ↦
      jointCdf π z.1 z.2 + (1 - cdf π.fst z.1) * cdf π.snd z.2) π :=
    hC_int.add h1F₁F₂_int
  rw [hgap_fun, integral_sub hslice_int (hsum_int.div_const 2),
    integral_div, integral_add hC_int h1F₁F₂_int, hslice_eval, h1F₁F₂_eval]
  have htau := kendallTau_eq_four_mul_integral_jointCdf_sub_one π
  linarith

/-! ### 4. Main Capéraà--Genest Concordance Inequalities -/

private lemma spearmanRho_div_three_le_kendallTau_of_indep_le {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (h : Copula.indep ≤ sklarCopula π) :
    (sklarCopula π).spearmanRho / 3 ≤ kendallTau π := by
  have hF₁_m : Measurable (fun z : ℝ × ℝ ↦ cdf π.fst z.1) :=
    (monotone_cdf π.fst).measurable.comp measurable_fst
  have hF₂_m : Measurable (fun z : ℝ × ℝ ↦ cdf π.snd z.2) :=
    (monotone_cdf π.snd).measurable.comp measurable_snd
  have hC_m : Measurable (fun z : ℝ × ℝ ↦ jointCdf π z.1 z.2) := by
    have heq : (fun z : ℝ × ℝ ↦ jointCdf π z.1 z.2) =
        fun z ↦ (sklarCopula π).cdf (cdf π.fst z.1) (cdf π.snd z.2) :=
      funext fun z ↦ jointCdf_eq_sklarCopula_cdf π z.1 z.2
    rw [heq]
    exact (sklarCopula π).continuous_uncurry_cdf.measurable.comp (hF₁_m.prodMk hF₂_m)
  have hC_int : Integrable (fun z : ℝ × ℝ ↦ jointCdf π z.1 z.2) π :=
    integrable_of_measurable_abs_le hC_m fun z ↦
      abs_le.mpr ⟨by linarith [jointCdf_nonneg π z.1 z.2], jointCdf_le_one π z.1 z.2⟩
  have hprod_int : Integrable (fun z : ℝ × ℝ ↦ cdf π.fst z.1 * cdf π.snd z.2) π :=
    integrable_of_measurable_abs_le (hF₁_m.mul hF₂_m) fun z ↦ by
      rw [abs_of_nonneg (mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _))]
      exact (mul_le_of_le_one_right (cdf_nonneg _ _) (cdf_le_one _ _)).trans (cdf_le_one _ _)
  have hmono : (∫ z, cdf π.fst z.1 * cdf π.snd z.2 ∂π) ≤ ∫ z, jointCdf π z.1 z.2 ∂π := by
    refine integral_mono hprod_int hC_int fun z ↦ ?_
    rw [jointCdf_eq_sklarCopula]
    simpa only [Copula.indep_apply, coe_cdfUnit] using h (cdfUnit π.fst z.1) (cdfUnit π.snd z.2)
  rw [integral_cdf_mul_cdf π] at hmono
  have htau := kendallTau_eq_four_mul_integral_jointCdf_sub_one π
  linarith

private lemma spearmanRho_pos_of_indep_le_of_ne {C : Copula} (hle : Copula.indep ≤ C)
    (hne : C ≠ Copula.indep) : 0 < C.spearmanRho := by
  have hex : ∃ u₀ v₀ : unitInterval, Copula.indep u₀ v₀ < C u₀ v₀ := by
    by_contra! h
    exact hne (Copula.ext fun u v ↦ le_antisymm (h u v) (hle u v))
  rcases hex with ⟨u₀, v₀, hlt⟩
  rw [Copula.indep_apply] at hlt
  rw [C.spearmanRho_eq_setIntegral]
  have h14 : (∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, z.1 * z.2) = 1 / 4 := by
    have h0 := Copula.spearmanRho_indep
    rw [Copula.spearmanRho_eq_setIntegral] at h0
    have hcongr : (∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, Copula.indep.cdf z.1 z.2) =
        ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, z.1 * z.2 := by
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
      rw [Copula.cdf_of_mem_Icc _ hz.1 hz.2, Copula.indep_apply]
    linarith
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hQ_m : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  let δ : ℝ × ℝ → ℝ := fun z ↦ C.cdf z.1 z.2 - z.1 * z.2
  have hδ_cont : Continuous δ :=
    C.continuous_uncurry_cdf.sub (continuous_fst.mul continuous_snd)
  have hC_int : IntegrableOn (fun z : ℝ × ℝ ↦ C.cdf z.1 z.2) Q volume :=
    (C.continuous_uncurry_cdf.continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hp_int : IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * z.2) Q volume :=
    ((continuous_fst.mul continuous_snd).continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hδ_nn : ∀ z ∈ Q, 0 ≤ δ z := fun z hz ↦ by
    dsimp only [δ]
    rw [C.cdf_of_mem_Icc hz.1 hz.2]
    simpa only [Copula.indep_apply] using sub_nonneg.mpr (hle ⟨z.1, hz.1⟩ ⟨z.2, hz.2⟩)
  have hδ_pos : 0 < ∫ z in Q, δ z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hQ_m).mpr (Filter.Eventually.of_forall hδ_nn)) (hC_int.sub hp_int)]
    have hu₀_Ioo : (u₀ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le u₀.property.1 with h0 | hp
        · exfalso; have h0' : u₀ = 0 := Subtype.ext h0.symm; simp [h0'] at hlt
        · exact hp
      · rcases eq_or_lt_of_le u₀.property.2 with h1 | hp
        · exfalso; have h1' : u₀ = 1 := Subtype.ext h1; simp [h1'] at hlt
        · exact hp
    have hv₀_Ioo : (v₀ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le v₀.property.1 with h0 | hp
        · exfalso; have h0' : v₀ = 0 := Subtype.ext h0.symm; simp [h0'] at hlt
        · exact hp
      · rcases eq_or_lt_of_le v₀.property.2 with h1 | hp
        · exfalso; have h1' : v₀ = 1 := Subtype.ext h1; simp [h1'] at hlt
        · exact hp
    let W : Set (ℝ × ℝ) := Function.support δ ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    have hW_open : IsOpen W :=
      (hδ_cont.isOpen_preimage {0}ᶜ isOpen_compl_singleton).inter (isOpen_Ioo.prod isOpen_Ioo)
    have hW_ne : W.Nonempty := ⟨(u₀, v₀), by
      simp only [W, Set.mem_inter_iff, Function.mem_support, Set.mem_prod, δ]
      rw [C.cdf_coe]
      exact ⟨(sub_pos.mpr hlt).ne', hu₀_Ioo, hv₀_Ioo⟩⟩
    exact (hW_open.measure_pos volume hW_ne).trans_le
      (measure_mono (Set.inter_subset_inter_right _
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)))
  have hsub_eq : (∫ z in Q, δ z) = (∫ z in Q, C.cdf z.1 z.2) - ∫ z in Q, z.1 * z.2 :=
    integral_sub hC_int hp_int
  change 0 < 12 * (∫ z in Q, C.cdf z.1 z.2) - 3
  change (∫ z in Q, z.1 * z.2) = 1 / 4 at h14
  linarith

/-- If the Sklar copula of a bivariate probability measure `π` with atom-free marginals dominates
`Copula.indep`, then Kendall's `τ` is nonnegative. -/
theorem kendallTau_nonneg_of_indep_le_sklarCopula {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (h : Copula.indep ≤ sklarCopula π) :
    0 ≤ kendallTau π := by
  have hrho : 0 ≤ (sklarCopula π).spearmanRho := by
    rw [← Copula.spearmanRho_indep]; exact Copula.spearmanRho_mono h
  linarith [spearmanRho_div_three_le_kendallTau_of_indep_le h]

private lemma integrable_caperaaGenestGap_comp (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    Integrable (fun z : ℝ × ℝ ↦
      (sklarCopula π).caperaaGenestGap (cdfUnit π.fst z.1) (cdfUnit π.snd z.2)) π := by
  let C : Copula := sklarCopula π
  let hproj : ℝ × ℝ → unitInterval × unitInterval := fun z ↦
    (Set.projIcc 0 1 zero_le_one (cdf π.fst z.1), Set.projIcc 0 1 zero_le_one (cdf π.snd z.2))
  have hm : Measurable
      (fun z : ℝ × ℝ ↦ C.caperaaGenestGap (cdfUnit π.fst z.1) (cdfUnit π.snd z.2)) := by
    have heq : (fun z : ℝ × ℝ ↦ C.caperaaGenestGap (cdfUnit π.fst z.1) (cdfUnit π.snd z.2)) =
        (Function.uncurry C.caperaaGenestGap) ∘ hproj :=
      funext fun z ↦ by
        dsimp only [Function.comp_apply, Function.uncurry, hproj]
        rw [projIcc_cdf, projIcc_cdf]
    rw [heq]
    exact C.continuous_caperaaGenestGap.measurable.comp
      ((continuous_projIcc.measurable.comp
        ((monotone_cdf π.fst).measurable.comp measurable_fst)).prodMk
        (continuous_projIcc.measurable.comp
          ((monotone_cdf π.snd).measurable.comp measurable_snd)))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    C.continuous_caperaaGenestGap.continuousOn
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun z ↦ ?_)
  exact hB (cdfUnit π.fst z.1, cdfUnit π.snd z.2) (Set.mem_univ _)

/-- **Capéraà--Genest concordance inequality (non-strict)**: if the Sklar copula of a bivariate
probability measure `π` with atom-free marginals is both left-tail decreasing and right-tail
increasing, then `0 ≤ kendallTau π` and `kendallTau π ≤ (sklarCopula π).spearmanRho`. -/
theorem kendallTau_le_spearmanRho_of_ltd_rti {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (hLTD : (sklarCopula π).IsLeftTailDecreasing)
    (hRTI : (sklarCopula π).IsRightTailIncreasing) :
    0 ≤ kendallTau π ∧ kendallTau π ≤ (sklarCopula π).spearmanRho := by
  refine ⟨kendallTau_nonneg_of_indep_le_sklarCopula (Copula.indep_le_of_isLeftTailDecreasing hLTD),
    ?_⟩
  have hnn : 0 ≤ ∫ z, (sklarCopula π).caperaaGenestGap (cdfUnit π.fst z.1) (cdfUnit π.snd z.2) ∂π :=
    integral_nonneg fun z ↦ Copula.caperaaGenestGap_nonneg hLTD hRTI _ _
  linarith [spearmanRho_sub_kendallTau_eq π]

/-- **Capéraà--Genest concordance inequality (strict)**: if `sklarCopula π` is left-tail
decreasing, right-tail increasing, and distinct from `Copula.indep`, and `π` assigns strictly
positive mass to every open grade rectangle in `(0, 1)²`, then
`0 < kendallTau π < (sklarCopula π).spearmanRho`. -/
theorem kendallTau_lt_spearmanRho_of_ltd_rti {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    (hLTD : (sklarCopula π).IsLeftTailDecreasing)
    (hRTI : (sklarCopula π).IsRightTailIncreasing)
    (hne : sklarCopula π ≠ Copula.indep)
    (hsupp : ∀ ⦃u₁ u₂ v₁ v₂ : ℝ⦄, 0 < u₁ → u₁ < u₂ → u₂ < 1 → 0 < v₁ → v₁ < v₂ → v₂ < 1 →
      0 < π {z | cdf π.fst z.1 ∈ Set.Ioo u₁ u₂ ∧ cdf π.snd z.2 ∈ Set.Ioo v₁ v₂}) :
    0 < kendallTau π ∧ kendallTau π < (sklarCopula π).spearmanRho := by
  have hindep_le := Copula.indep_le_of_isLeftTailDecreasing hLTD
  have htau_pos : 0 < kendallTau π := by
    have hrho_pos := spearmanRho_pos_of_indep_le_of_ne hindep_le hne
    linarith [spearmanRho_div_three_le_kendallTau_of_indep_le hindep_le]
  refine ⟨htau_pos, ?_⟩
  let C : Copula := sklarCopula π
  obtain ⟨u₀, v₀, hu₀, hv₀, hG_pos⟩ := Copula.exists_pos_caperaaGenestGap hLTD hRTI hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp C.continuous_caperaaGenestGap.continuousAt
    (C.caperaaGenestGap u₀ v₀ / 2) (half_pos hG_pos)
  let r : ℝ := min (min (u₀ : ℝ) (1 - (u₀ : ℝ))) (min (min (v₀ : ℝ) (1 - (v₀ : ℝ))) δ) / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    exact half_pos (lt_min (lt_min hu₀.1 (sub_pos.mpr hu₀.2))
      (lt_min (lt_min hv₀.1 (sub_pos.mpr hv₀.2)) hδ_pos))
  have hr_lt_u₀ : r < u₀ := by
    have : 2 * r ≤ (u₀ : ℝ) := by
      dsimp only [r]
      linarith [(min_le_left (min (u₀ : ℝ) (1 - u₀))
        (min (min (v₀ : ℝ) (1 - v₀)) δ)).trans (min_le_left _ _)]
    linarith [hu₀.1]
  have hr_lt_1u₀ : r < 1 - (u₀ : ℝ) := by
    have : 2 * r ≤ 1 - (u₀ : ℝ) := by
      dsimp only [r]
      linarith [(min_le_left (min (u₀ : ℝ) (1 - u₀))
        (min (min (v₀ : ℝ) (1 - v₀)) δ)).trans (min_le_right _ _)]
    linarith [sub_pos.mpr hu₀.2]
  have hr_lt_v₀ : r < v₀ := by
    have : 2 * r ≤ (v₀ : ℝ) := by
      dsimp only [r]
      linarith [((min_le_right (min (u₀ : ℝ) (1 - u₀))
        (min (min (v₀ : ℝ) (1 - v₀)) δ)).trans (min_le_left _ _)).trans (min_le_left _ _)]
    linarith [hv₀.1]
  have hr_lt_1v₀ : r < 1 - (v₀ : ℝ) := by
    have : 2 * r ≤ 1 - (v₀ : ℝ) := by
      dsimp only [r]
      linarith [((min_le_right (min (u₀ : ℝ) (1 - u₀))
        (min (min (v₀ : ℝ) (1 - v₀)) δ)).trans (min_le_left _ _)).trans (min_le_right _ _)]
    linarith [sub_pos.mpr hv₀.2]
  have hr_lt_δ : r < δ := by
    have : 2 * r ≤ δ := by
      dsimp only [r]
      linarith [(min_le_right (min (u₀ : ℝ) (1 - u₀))
        (min (min (v₀ : ℝ) (1 - v₀)) δ)).trans (min_le_right _ _)]
    linarith [hδ_pos]
  let hgap : ℝ × ℝ → ℝ := fun z ↦ C.caperaaGenestGap (cdfUnit π.fst z.1) (cdfUnit π.snd z.2)
  have hint_pos : 0 < ∫ z, hgap z ∂π := by
    rw [integral_pos_iff_support_of_nonneg (fun z ↦ Copula.caperaaGenestGap_nonneg hLTD hRTI _ _)
      (integrable_caperaaGenestGap_comp π)]
    refine (hsupp (u₁ := (u₀ : ℝ) - r) (u₂ := (u₀ : ℝ) + r)
      (v₁ := (v₀ : ℝ) - r) (v₂ := (v₀ : ℝ) + r)
      (sub_pos.mpr hr_lt_u₀) (by linarith) (by linarith)
      (sub_pos.mpr hr_lt_v₀) (by linarith) (by linarith)).trans_le
      (measure_mono fun z hz ↦ ?_)
    rw [Function.mem_support]
    have hdist : dist (cdfUnit π.fst z.1, cdfUnit π.snd z.2) (u₀, v₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
        coe_cdfUnit, coe_cdfUnit]
      exact ⟨(abs_lt.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩).trans hr_lt_δ,
        (abs_lt.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩).trans hr_lt_δ⟩
    have hclose := hδ hdist
    rw [Real.dist_eq] at hclose
    have hpos_z : 0 < hgap z := by
      dsimp only [hgap]; dsimp only [Function.uncurry] at hclose
      linarith [(abs_lt.mp hclose).1]
    exact hpos_z.ne'
  linarith [spearmanRho_sub_kendallTau_eq π]

private lemma map_neg_withDensity_eq {π : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hπ : π = (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p))) :
    π.map (Prod.map Neg.neg Neg.neg) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f (-p.1, -p.2))) := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have he_coe : (⇑e : ℝ × ℝ → ℝ × ℝ) = Prod.map Neg.neg Neg.neg := rfl
  have he_mp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  ext s hs
  rw [← he_coe, Measure.map_apply e.measurable hs, hπ, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  have h1 := he_mp.setLIntegral_comp_emb e.measurableEmbedding
    (fun p ↦ ENNReal.ofReal (f (-p.1, -p.2))) (e ⁻¹' s)
  rw [e.surjective.image_preimage s] at h1
  rw [← h1]
  refine setLIntegral_congr_fun (e.measurable hs) fun ⟨x, y⟩ _ ↦ by simp [he_coe]

private lemma isTP2Density_neg_neg {f : ℝ × ℝ → ℝ} (hf : IsTP2Density f) :
    IsTP2Density (fun p ↦ f (-p.1, -p.2)) := by
  refine isTP2Density_iff.mpr ⟨fun p ↦ hf.nonneg (-p.1, -p.2), fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  rw [mul_comm (f (-x₁, -y₂)), mul_comm (f (-x₁, -y₁))]
  exact hf.mul_le_mul (neg_le_neg hx) (neg_le_neg hy)

/-- **Capéraà--Genest concordance inequality for planar `TP₂` densities (non-strict)**: if a
bivariate probability measure `π` with atom-free marginals has an integrable `TP₂` density `f` on
`ℝ × ℝ`, then `0 ≤ kendallTau π ≤ (sklarCopula π).spearmanRho`. -/
theorem kendallTau_le_spearmanRho_of_isTP2Density {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {f : ℝ × ℝ → ℝ}
    (hπ : π = (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p)))
    (hf_int : Integrable f (volume.prod volume)) (hf_tp2 : IsTP2Density f) :
    0 ≤ kendallTau π ∧ kendallTau π ≤ (sklarCopula π).spearmanRho := by
  have hLTD : (sklarCopula π).IsLeftTailDecreasing :=
    isLeftTailDecreasing_sklarCopula (isLeftTailDecreasing_of_withDensity hπ hf_int hf_tp2)
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have he_mp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  have hf_neg_int : Integrable (fun p : ℝ × ℝ ↦ f (-p.1, -p.2)) (volume.prod volume) :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hf_int
  have hRTI : (sklarCopula π).IsRightTailIncreasing :=
    isRightTailIncreasing_sklarCopula_of_neg (isLeftTailDecreasing_of_withDensity
      (map_neg_withDensity_eq hπ) hf_neg_int (isTP2Density_neg_neg hf_tp2))
  exact kendallTau_le_spearmanRho_of_ltd_rti hLTD hRTI

private lemma exists_pos_cdf_mem_Ioo {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (h0 : cdf ν 0 = 0) {u₁ u₂ : ℝ} (hu₁ : 0 < u₁)
    (hu₁₂ : u₁ < u₂) (hu₂ : u₂ < 1) :
    ∃ x₀ > 0, cdf ν x₀ ∈ Set.Ioo u₁ u₂ := by
  have hev : ∀ᶠ R in atTop, u₂ < cdf ν R :=
    (tendsto_cdf_atTop ν).eventually (Ioi_mem_nhds hu₂)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  let R : ℝ := max 1 R₀
  have hR_pos : 0 ≤ R := zero_le_one.trans (le_max_left 1 R₀)
  have hu₂R : u₂ < cdf ν R := hR₀ R (le_max_right 1 R₀)
  have hmid : (u₁ + u₂) / 2 ∈ Set.Icc (cdf ν 0) (cdf ν R) := by
    rw [h0]; exact ⟨by linarith, by linarith⟩
  obtain ⟨x₀, hx₀_Icc, hx₀_eq⟩ :=
    intermediate_value_Icc hR_pos (Measure.continuous_cdf_of_noAtoms ν).continuousOn hmid
  have hx₀_pos : 0 < x₀ := by
    rcases eq_or_lt_of_le hx₀_Icc.1 with hzero | hp
    · exfalso; rw [← hzero, h0] at hx₀_eq; linarith
    · exact hp
  exact ⟨x₀, hx₀_pos, by rw [hx₀_eq]; constructor <;> linarith⟩

/-- **Capéraà--Genest concordance inequality for planar `TP₂` densities (strict)**: if `π` is a
bivariate probability measure with atom-free marginals given by a `TP₂` density `f` supported on
`(0, ∞) × (0, ∞)` and strictly positive there, and `sklarCopula π ≠ Copula.indep`, then
`0 < kendallTau π < (sklarCopula π).spearmanRho`. -/
theorem kendallTau_lt_spearmanRho_of_isTP2Density {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {f : ℝ × ℝ → ℝ}
    (hπ : π = (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (f p)))
    (hf_pos : ∀ x y, 0 < x → 0 < y → 0 < f (x, y))
    (hf_supp : ∀ x y, x ≤ 0 ∨ y ≤ 0 → f (x, y) = 0)
    (hf_int : Integrable f (volume.prod volume)) (hf_tp2 : IsTP2Density f)
    (hne : sklarCopula π ≠ Copula.indep) :
    0 < kendallTau π ∧ kendallTau π < (sklarCopula π).spearmanRho := by
  have hLTD : (sklarCopula π).IsLeftTailDecreasing :=
    isLeftTailDecreasing_sklarCopula (isLeftTailDecreasing_of_withDensity hπ hf_int hf_tp2)
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have he_mp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  have hf_neg_int : Integrable (fun p : ℝ × ℝ ↦ f (-p.1, -p.2)) (volume.prod volume) :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hf_int
  have hRTI : (sklarCopula π).IsRightTailIncreasing :=
    isRightTailIncreasing_sklarCopula_of_neg (isLeftTailDecreasing_of_withDensity
      (map_neg_withDensity_eq hπ) hf_neg_int (isTP2Density_neg_neg hf_tp2))
  have hcdf_fst_zero : cdf π.fst 0 = 0 := by
    rw [cdf_eq_real, measureReal_def, Measure.fst_apply measurableSet_Iic, ← Set.prod_univ,
      hπ, withDensity_apply _ (measurableSet_Iic.prod MeasurableSet.univ)]
    have h0 : ∫⁻ p in Set.Iic (0 : ℝ) ×ˢ Set.univ, ENNReal.ofReal (f p) ∂(volume.prod volume) =
        ∫⁻ _ in Set.Iic (0 : ℝ) ×ˢ Set.univ, 0 ∂(volume.prod volume) :=
      setLIntegral_congr_fun (measurableSet_Iic.prod MeasurableSet.univ) fun p hp ↦ by
        rw [← Prod.eta p, hf_supp p.1 p.2 (Or.inl hp.1), ENNReal.ofReal_zero]
    rw [h0, lintegral_zero, ENNReal.toReal_zero]
  have hcdf_snd_zero : cdf π.snd 0 = 0 := by
    rw [cdf_eq_real, measureReal_def, Measure.snd_apply measurableSet_Iic, ← Set.univ_prod,
      hπ, withDensity_apply _ (MeasurableSet.univ.prod measurableSet_Iic)]
    have h0 : ∫⁻ p in Set.univ ×ˢ Set.Iic (0 : ℝ), ENNReal.ofReal (f p) ∂(volume.prod volume) =
        ∫⁻ _ in Set.univ ×ˢ Set.Iic (0 : ℝ), 0 ∂(volume.prod volume) :=
      setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Iic) fun p hp ↦ by
        rw [← Prod.eta p, hf_supp p.1 p.2 (Or.inr hp.2), ENNReal.ofReal_zero]
    rw [h0, lintegral_zero, ENNReal.toReal_zero]
  refine kendallTau_lt_spearmanRho_of_ltd_rti hLTD hRTI hne
    fun u₁ u₂ v₁ v₂ hu₁ hu₁₂ hu₂ hv₁ hv₁₂ hv₂ ↦ ?_
  obtain ⟨x₀, hx₀_pos, hx₀_mem⟩ := exists_pos_cdf_mem_Ioo hcdf_fst_zero hu₁ hu₁₂ hu₂
  obtain ⟨y₀, hy₀_pos, hy₀_mem⟩ := exists_pos_cdf_mem_Ioo hcdf_snd_zero hv₁ hv₁₂ hv₂
  let U : Set ℝ := Set.Ioi 0 ∩ cdf π.fst ⁻¹' Set.Ioo u₁ u₂
  let V : Set ℝ := Set.Ioi 0 ∩ cdf π.snd ⁻¹' Set.Ioo v₁ v₂
  have hU_open : IsOpen U :=
    isOpen_Ioi.inter (isOpen_Ioo.preimage (Measure.continuous_cdf_of_noAtoms π.fst))
  have hV_open : IsOpen V :=
    isOpen_Ioi.inter (isOpen_Ioo.preimage (Measure.continuous_cdf_of_noAtoms π.snd))
  let W : Set (ℝ × ℝ) := U ×ˢ V
  have hW_open : IsOpen W := hU_open.prod hV_open
  have hW_ne : W.Nonempty := ⟨(x₀, y₀), ⟨hx₀_pos, hx₀_mem⟩, ⟨hy₀_pos, hy₀_mem⟩⟩
  have hint_pos : 0 < ∫ p in W, f p ∂(volume.prod volume) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun p ↦ hf_tp2.nonneg p) hf_int.integrableOn]
    have hsub_supp : W ⊆ Function.support f ∩ W := fun p hp ↦
      ⟨(hf_pos p.1 p.2 hp.1.1 hp.2.1).ne', hp⟩
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact (hW_open.measure_pos volume hW_ne).trans_le (measure_mono hsub_supp)
  have hπW_pos : 0 < π W := by
    rw [hπ, withDensity_apply _ hW_open.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_tp2.nonneg)]
    exact ENNReal.ofReal_pos.mpr hint_pos
  exact hπW_pos.trans_le (measure_mono fun p hp ↦ ⟨hp.1.2, hp.2.2⟩)

/-! ### 5. Concrete FGM Exponential and Sharpness Witnesses -/

/-- The first marginal of `fgmExpMeasure θ hθ` is atom-free. -/
instance instNullSingletonClassFstFgmExpMeasure (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass (fgmExpMeasure θ hθ).fst := by
  refine ⟨fun x ↦ ?_⟩
  rw [Measure.fst_apply (measurableSet_singleton x), fgmExpMeasure_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [← Set.prod_univ, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The second marginal of `fgmExpMeasure θ hθ` is atom-free. -/
instance instNullSingletonClassSndFgmExpMeasure (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass (fgmExpMeasure θ hθ).snd := by
  refine ⟨fun y ↦ ?_⟩
  rw [Measure.snd_apply (measurableSet_singleton y), fgmExpMeasure_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [← Set.univ_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private def expCdfFun (x : ℝ) : ℝ := if 0 < x then 1 - Real.exp (-x) else 0

private lemma setIntegral_Iic_exp_neg (x : ℝ) :
    (∫ t in Set.Iic x, (Set.Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-u)) t) = expCdfFun x := by
  dsimp only [expCdfFun]; split_ifs with hx
  · rw [← integral_indicator measurableSet_Iic, Set.indicator_indicator,
      Set.inter_comm, Set.Ioi_inter_Iic, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hx.le]
    have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t :=
      fun t _ ↦ ((hasDerivAt_neg' t).exp.neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 x)]
    simp; ring
  · refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    exact indicator_of_notMem (fun ht0 ↦ hx (lt_of_lt_of_le ht0 ht)) _

private lemma setIntegral_Iic_fgm_osc (x : ℝ) :
    (∫ t in Set.Iic x,
      (Set.Ioi (0 : ℝ)).indicator (fun u ↦ (1 - 2 * Real.exp (-u)) * Real.exp (-u)) t) =
      -expCdfFun x * (1 - expCdfFun x) := by
  dsimp only [expCdfFun]; split_ifs with hx
  · rw [← integral_indicator measurableSet_Iic, Set.indicator_indicator,
      Set.inter_comm, Set.Ioi_inter_Iic, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hx.le]
    have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (fun u : ℝ ↦ -Real.exp (-u) + Real.exp (-2 * u))
        ((1 - 2 * Real.exp (-t)) * Real.exp (-t)) t := fun t _ ↦ by
      have h1 := (hasDerivAt_neg' t).exp.neg
      have h2 := ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
      refine (h1.add h2).congr_deriv ?_
      dsimp only [id_eq]
      rw [show (-2 : ℝ) * t = -t + -t by ring, Real.exp_add]; ring
    have hcont : Continuous (fun u : ℝ ↦ (1 - 2 * Real.exp (-u)) * Real.exp (-u)) :=
      (continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).mul
        (Real.continuous_exp.comp continuous_neg)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 x)]
    simp only [neg_zero, mul_zero, Real.exp_zero, neg_add_cancel, sub_zero,
      show (-2 : ℝ) * x = -x + -x by ring, Real.exp_add]
    ring
  · rw [neg_zero, zero_mul]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      indicator_of_notMem (fun ht0 ↦ hx (lt_of_lt_of_le ht0 ht)) _

private lemma integrable_fgm_factor₁ :
    Integrable (Set.Ioi (0 : ℝ) |>.indicator fun u ↦ Real.exp (-u)) volume := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  simpa using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr one_pos) 0

private lemma integrable_fgm_factor₂ :
    Integrable (Set.Ioi (0 : ℝ) |>.indicator fun u ↦ (1 - 2 * Real.exp (-u)) * Real.exp (-u))
      volume := by
  have heq : (Set.Ioi (0 : ℝ)).indicator (fun u ↦ (1 - 2 * Real.exp (-u)) * Real.exp (-u)) =
      fun u ↦ (Set.Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp (-t)) u -
        2 * (Set.Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp (-2 * t)) u := by
    ext u; by_cases hu : u ∈ Set.Ioi (0 : ℝ)
    · simp only [indicator_of_mem hu, show (-2 : ℝ) * u = -u + -u by ring, Real.exp_add]; ring
    · simp [hu]
  rw [heq]
  exact integrable_fgm_factor₁.sub (((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0)).const_mul 2)

private lemma integrable_fgmExpDensity' (θ : ℝ) :
    Integrable (fgmExpDensity θ) (volume.prod volume) := by
  have hfac : fgmExpDensity θ = fun p : ℝ × ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-u)) p.1 *
        (Set.Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-u)) p.2 +
      θ * ((Set.Ioi (0 : ℝ)).indicator (fun u ↦ (1 - 2 * Real.exp (-u)) * Real.exp (-u)) p.1 *
        (Set.Ioi (0 : ℝ)).indicator (fun u ↦ (1 - 2 * Real.exp (-u)) * Real.exp (-u)) p.2) := by
    ext ⟨x, y⟩; rw [fgmExpDensity_def]; split_ifs with hp
    · simp only [indicator_of_mem (Set.mem_Ioi.mpr hp.1), indicator_of_mem (Set.mem_Ioi.mpr hp.2),
        show -x - y = -x + -y by ring, Real.exp_add]; ring
    · rcases not_and_or.mp hp with h | h <;> simp [h]
  rw [hfac]
  exact (integrable_fgm_factor₁.mul_prod integrable_fgm_factor₁).add
    ((integrable_fgm_factor₂.mul_prod integrable_fgm_factor₂).const_mul θ)

private lemma jointCdf_fgmExpMeasure (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (x y : ℝ) :
    jointCdf (fgmExpMeasure θ hθ) x y =
      expCdfFun x * expCdfFun y +
        θ * expCdfFun x * expCdfFun y * (1 - expCdfFun x) * (1 - expCdfFun y) := by
  let φ₁ := (Set.Ioi (0 : ℝ)).indicator fun u ↦ Real.exp (-u)
  let φ₂ := (Set.Ioi (0 : ℝ)).indicator fun u ↦ (1 - 2 * Real.exp (-u)) * Real.exp (-u)
  have hfac : fgmExpDensity θ = fun p : ℝ × ℝ ↦ φ₁ p.1 * φ₁ p.2 + θ * (φ₂ p.1 * φ₂ p.2) := by
    ext ⟨a, b⟩; rw [fgmExpDensity_def]; split_ifs with hp
    · simp only [φ₁, φ₂, indicator_of_mem (Set.mem_Ioi.mpr hp.1),
        indicator_of_mem (Set.mem_Ioi.mpr hp.2), show -a - b = -a + -b by ring, Real.exp_add]
      ring
    · rcases not_and_or.mp hp with h | h <;> simp [φ₁, φ₂, h]
  rw [jointCdf_def, measureReal_def, fgmExpMeasure_def,
    withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_fgmExpDensity' θ).integrableOn
      (ae_of_all _ (fgmExpDensity_nonneg hθ)),
    ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Iic.prod measurableSet_Iic)
      fun p _ ↦ fgmExpDensity_nonneg hθ p), hfac]
  have h1_int : Integrable (fun p : ℝ × ℝ ↦ φ₁ p.1 * φ₁ p.2)
      ((volume.restrict (Set.Iic x)).prod (volume.restrict (Set.Iic y))) :=
    integrable_fgm_factor₁.integrableOn.mul_prod integrable_fgm_factor₁.integrableOn
  have h2_int : Integrable (fun p : ℝ × ℝ ↦ θ * (φ₂ p.1 * φ₂ p.2))
      ((volume.restrict (Set.Iic x)).prod (volume.restrict (Set.Iic y))) :=
    (integrable_fgm_factor₂.integrableOn.mul_prod
      integrable_fgm_factor₂.integrableOn).const_mul θ
  rw [← Measure.prod_restrict, integral_add h1_int h2_int,
    integral_prod_mul, integral_const_mul, integral_prod_mul,
    setIntegral_Iic_exp_neg, setIntegral_Iic_exp_neg,
    setIntegral_Iic_fgm_osc, setIntegral_Iic_fgm_osc]
  ring

/-- The Sklar copula of the bivariate Farlie--Gumbel--Morgenstern exponential probability measure
`fgmExpMeasure θ hθ` is the FGM copula `Copula.fgm θ hθ`. -/
theorem sklarCopula_fgmExpMeasure (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    sklarCopula (fgmExpMeasure θ hθ) = Copula.fgm θ hθ := by
  let π := fgmExpMeasure θ hθ
  have hlim_exp : Tendsto expCdfFun atTop (𝓝 1) := by
    have hev : expCdfFun =ᶠ[atTop] fun y : ℝ ↦ 1 - Real.exp (-y) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      simp [expCdfFun, hy]
    refine Tendsto.congr' hev.symm ?_
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hcdf_fst (x : ℝ) : cdf π.fst x = expCdfFun x := by
    have h1 := tendsto_jointCdf_atTop_right π x
    have h2 : Tendsto (fun y ↦ jointCdf π x y) atTop (𝓝 (expCdfFun x)) := by
      dsimp only [π]
      simp_rw [jointCdf_fgmExpMeasure θ hθ x]
      have hlim : Tendsto (fun y ↦ expCdfFun x * expCdfFun y +
          (θ * expCdfFun x * (1 - expCdfFun x)) * (expCdfFun y * (1 - expCdfFun y))) atTop
          (𝓝 (expCdfFun x * 1 + (θ * expCdfFun x * (1 - expCdfFun x)) * (1 * (1 - 1)))) :=
        (tendsto_const_nhds.mul hlim_exp).add
          (tendsto_const_nhds.mul (hlim_exp.mul (tendsto_const_nhds.sub hlim_exp)))
      rw [show expCdfFun x * 1 + (θ * expCdfFun x * (1 - expCdfFun x)) * (1 * (1 - 1)) =
        expCdfFun x by ring] at hlim
      exact hlim.congr fun y ↦ by ring
    exact tendsto_nhds_unique h1 h2
  have hcdf_snd (y : ℝ) : cdf π.snd y = expCdfFun y := by
    have h1 := tendsto_jointCdf_atTop_left π y
    have h2 : Tendsto (fun x ↦ jointCdf π x y) atTop (𝓝 (expCdfFun y)) := by
      dsimp only [π]
      simp_rw [fun x ↦ jointCdf_fgmExpMeasure θ hθ x y]
      have hlim : Tendsto (fun x ↦ expCdfFun x * expCdfFun y +
          (θ * expCdfFun y * (1 - expCdfFun y)) * (expCdfFun x * (1 - expCdfFun x))) atTop
          (𝓝 (1 * expCdfFun y + (θ * expCdfFun y * (1 - expCdfFun y)) * (1 * (1 - 1)))) :=
        (hlim_exp.mul tendsto_const_nhds).add
          (tendsto_const_nhds.mul (hlim_exp.mul (tendsto_const_nhds.sub hlim_exp)))
      rw [show 1 * expCdfFun y + (θ * expCdfFun y * (1 - expCdfFun y)) * (1 * (1 - 1)) =
        expCdfFun y by ring] at hlim
      exact hlim.congr fun x ↦ by ring
    exact tendsto_nhds_unique h1 h2
  symm
  refine eq_sklarCopula_of_jointCdf_eq π fun x y ↦ ?_
  rw [jointCdf_fgmExpMeasure, Copula.fgm_apply, coe_cdfUnit, coe_cdfUnit, hcdf_fst, hcdf_snd]

/-- **Concrete `TP₂` Capéraà--Genest witness**: for every `θ ∈ (0, 1)`, the bivariate FGM
exponential measure `fgmExpMeasure θ hθ` satisfies
`0 < kendallTau (fgmExpMeasure θ hθ) < (sklarCopula (fgmExpMeasure θ hθ)).spearmanRho = θ / 3`. -/
theorem fgmExpMeasure_kendallTau_lt_spearmanRho {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let hθ : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hθ1.le⟩
    0 < kendallTau (fgmExpMeasure θ hθ) ∧
      kendallTau (fgmExpMeasure θ hθ) < (sklarCopula (fgmExpMeasure θ hθ)).spearmanRho ∧
      (sklarCopula (fgmExpMeasure θ hθ)).spearmanRho = θ / 3 := by
  intro hθ
  have hne : sklarCopula (fgmExpMeasure θ hθ) ≠ Copula.indep := by
    rw [sklarCopula_fgmExpMeasure]
    intro heq
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hval : Copula.fgm θ hθ half half = Copula.indep half half := by rw [heq]
    rw [Copula.fgm_apply, Copula.indep_apply] at hval
    dsimp only [half] at hval
    linarith
  have hlt := kendallTau_lt_spearmanRho_of_isTP2Density (fgmExpMeasure_def θ hθ)
    (fun x y hx hy ↦ fgmExpDensity_pos ⟨by linarith, hθ1⟩ hx hy)
    (fun x y hxy ↦ by
      rw [fgmExpDensity_def, ite_eq_right_iff.mpr fun ⟨hx, hy⟩ ↦ by
        rcases hxy with h | h <;> linarith])
    (integrable_fgmExpDensity' θ) (isTP2Density_fgmExpDensity hθ0.le hθ1) hne
  refine ⟨hlt.1, hlt.2, ?_⟩
  rw [sklarCopula_fgmExpMeasure, Copula.spearmanRho_fgm]

/-- **Sharpness and non-vacuity witnesses for the Capéraà--Genest inequality**:
1. At `θ = 1 / 2`, `fgmExpMeasure` satisfies
   `0 < kendallTau < spearmanRho = 1 / 6`.
2. At `θ = 0` (independence with positive `TP₂` exponential density on `(0, ∞)²`), both
   `kendallTau` and `spearmanRho` vanish, showing that `sklarCopula π ≠ Copula.indep` is
   indispensable for strict inequality.
3. On the countermonotonic `antitheticCoupling` of atom-free exponential marginals, both
   `kendallTau` and `spearmanRho` equal `-1`, showing that positive dependence is indispensable
   for nonnegativity. -/
theorem caperaaGenest_sharpness_witnesses :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let μ₀ : Measure ℝ := (fgmExpMeasure 0 hzero).fst
    (0 < kendallTau (fgmExpMeasure (1 / 2) hhalf) ∧
      kendallTau (fgmExpMeasure (1 / 2) hhalf) <
        (sklarCopula (fgmExpMeasure (1 / 2) hhalf)).spearmanRho ∧
      (sklarCopula (fgmExpMeasure (1 / 2) hhalf)).spearmanRho = 1 / 6) ∧
    (kendallTau (fgmExpMeasure 0 hzero) = 0 ∧
      (sklarCopula (fgmExpMeasure 0 hzero)).spearmanRho = 0) ∧
    (kendallTau (μ₀.antitheticCoupling μ₀) = -1 ∧
      (sklarCopula (μ₀.antitheticCoupling μ₀)).spearmanRho = -1) := by
  intro hhalf hzero μ₀
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ :=
      fgmExpMeasure_kendallTau_lt_spearmanRho (θ := 1 / 2) (by norm_num) (by norm_num)
    exact ⟨h1, h2, h3.trans (by norm_num)⟩
  · have hcop0 : sklarCopula (fgmExpMeasure 0 hzero) = Copula.indep := by
      rw [sklarCopula_fgmExpMeasure]
      ext u v; simp [Copula.fgm_apply, Copula.indep_apply]
    refine ⟨?_, by rw [hcop0, Copula.spearmanRho_indep]⟩
    have hcop_eq : sklarCopula (fgmExpMeasure 0 hzero) = sklarCopula (μ₀.prod μ₀) := by
      rw [hcop0, sklarCopula_prod]
    rw [eq_kendallTau_of_sklarCopula_eq hcop_eq, kendallTau_prod]
  · refine ⟨kendallTau_antitheticCoupling μ₀ μ₀, ?_⟩
    rw [sklarCopula_antitheticCoupling, Copula.spearmanRho_frechetLower]

end ProbabilityTheory
end
