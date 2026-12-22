module

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Cdf

/-!
# Cumulative Distribution Convolutions and Interval-Overlap Expectations

This module develops interval-overlap expectations via cumulative distribution functions and
convolution identities for sums of independent real random variables with densities, building on
`ProbabilityTheory.IsCdf` (`PaperLib.Probability.Cdf.Basic`), `MeasureTheory.Measure.cdf_conv`
(`TauCeti.Probability.Cdf`), `TauCeti.MeasureTheory.integral_withDensity_ofReal`
(`TauCeti.MeasureTheory.Integral.Bochner.WithDensity`), and `TauCeti.Probability.uniformMeasure`
(`TauCeti.Probability.Distributions.Uniform.Basic`):

1. **Interval-overlap length and expected overlap via CDF**:
   `ProbabilityTheory.intervalOverlapLen` measures the intersection length of two centered closed
   intervals `[f₁ - ω₁ / 2, f₁ + ω₁ / 2]` and `[f₂ - ω₂ / 2, f₂ + ω₂ / 2]`, characterized via
   Lebesgue measure (`ProbabilityTheory.volume_Icc_inter_Icc_eq_intervalOverlapLen`) and open
   superlevel sets (`ProbabilityTheory.lt_intervalOverlapLen_iff`), yielding the Fubini–Tonelli CDF
   expectation formula `ProbabilityTheory.integral_intervalOverlapLen_eq_integral_cdf` and its
   closed-form evaluation `ProbabilityTheory.integral_intervalOverlapLen_uniformMeasure` under
   `TauCeti.Probability.uniformMeasure`.
2. **CDF–PDF convolution and finite independent sum CDFs**:
   `ProbabilityTheory.cdfPdfConv` and `ProbabilityTheory.cdfPdfConvList` compute the cumulative
   distribution function of convolutions with Lebesgue-density measures
   (`ProbabilityTheory.cdf_conv_withDensity`) and finite sums of mutually independent random
   variables (`ProbabilityTheory.iIndepFun.cdf_sum_fin_eq_cdfPdfConvList`), complemented by
   half-line density recovery from right-derivatives
   (`ProbabilityTheory.withDensity_eq_measure_of_hasDerivWithinAt_Ioi`), an explicit exponential
   witness (`ProbabilityTheory.exists_withDensity_eq_measure_of_hasDerivWithinAt_Ioi`), and the
   CDF of positively rescaled nonnegative random variables via survival functions
   (`ProbabilityTheory.hasLaw_const_mul_of_survival`).

## Main declarations

* `ProbabilityTheory.intervalOverlapLen`,
  `ProbabilityTheory.volume_Icc_inter_Icc_eq_intervalOverlapLen`,
  `ProbabilityTheory.lt_intervalOverlapLen_iff`,
  `ProbabilityTheory.integral_intervalOverlapLen_eq_integral_cdf`,
  `ProbabilityTheory.integral_intervalOverlapLen_uniformMeasure`: interval-overlap length,
  intersection measure, and CDF expectation formulas.
* `ProbabilityTheory.cdfPdfConv`, `ProbabilityTheory.cdfPdfConvList`,
  `ProbabilityTheory.cdf_conv_withDensity`,
  `ProbabilityTheory.iIndepFun.cdf_sum_fin_eq_cdfPdfConvList`: CDF–PDF convolution and finite
  independent sum CDF formula.
* `ProbabilityTheory.withDensity_eq_measure_of_hasDerivWithinAt_Ioi`,
  `ProbabilityTheory.exists_withDensity_eq_measure_of_hasDerivWithinAt_Ioi`,
  `ProbabilityTheory.hasLaw_const_mul_of_survival`: half-line density recovery from
  right-derivatives and rescaled survival CDF formula.

## References

* Meysam Masoudi, Amin Azari, Emre Altug Yavuz, Cicek Cavdar, *Grant-free Radio Access IoT
  Networks: Scalability Analysis in Coexistence Scenarios*, arXiv:1711.00581 (2017) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### Interval-overlap length and expected overlap via CDF -/

section IntervalOverlap

/-- Overlap length `max 0 (min ω₁ (min ω₂ ((ω₁ + ω₂) / 2 - |f₂ - f₁|)))` of two closed
intervals `[f₁ - ω₁ / 2, f₁ + ω₁ / 2]` and `[f₂ - ω₂ / 2, f₂ + ω₂ / 2]`. -/
def intervalOverlapLen (f₁ ω₁ f₂ ω₂ : ℝ) : ℝ :=
  max 0 (min ω₁ (min ω₂ ((ω₁ + ω₂) / 2 - |f₂ - f₁|)))

/-- Definitional unfolding of `ProbabilityTheory.intervalOverlapLen`. -/
theorem intervalOverlapLen_def (f₁ ω₁ f₂ ω₂ : ℝ) :
    intervalOverlapLen f₁ ω₁ f₂ ω₂ =
      max 0 (min ω₁ (min ω₂ ((ω₁ + ω₂) / 2 - |f₂ - f₁|))) :=
  (rfl)

/-- The interval-overlap length is always nonnegative. -/
theorem intervalOverlapLen_nonneg (f₁ ω₁ f₂ ω₂ : ℝ) :
    0 ≤ intervalOverlapLen f₁ ω₁ f₂ ω₂ :=
  le_max_left _ _

/-- When `0 ≤ ω₁`, the interval-overlap length is bounded above by the first width `ω₁`. -/
theorem intervalOverlapLen_le_left (f₁ : ℝ) {ω₁ : ℝ} (f₂ ω₂ : ℝ) (hω₁ : 0 ≤ ω₁) :
    intervalOverlapLen f₁ ω₁ f₂ ω₂ ≤ ω₁ :=
  max_le hω₁ (min_le_left _ _)

/-- When `0 ≤ ω₂`, the interval-overlap length is bounded above by the second width `ω₂`. -/
theorem intervalOverlapLen_le_right (f₁ ω₁ f₂ : ℝ) {ω₂ : ℝ} (hω₂ : 0 ≤ ω₂) :
    intervalOverlapLen f₁ ω₁ f₂ ω₂ ≤ ω₂ :=
  max_le hω₂ ((min_le_right _ _).trans (min_le_left _ _))

/-- Symmetry of `ProbabilityTheory.intervalOverlapLen` under swapping the two intervals. -/
theorem intervalOverlapLen_comm (f₁ ω₁ f₂ ω₂ : ℝ) :
    intervalOverlapLen f₁ ω₁ f₂ ω₂ = intervalOverlapLen f₂ ω₂ f₁ ω₁ := by
  simp only [intervalOverlapLen_def, add_comm ω₁ ω₂, abs_sub_comm f₂ f₁]
  rw [min_left_comm]

/-- For fixed `f₁`, `ω₁`, `ω₂`, the map `f₂ ↦ intervalOverlapLen f₁ ω₁ f₂ ω₂` is Borel
measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_intervalOverlapLen (f₁ ω₁ ω₂ : ℝ) :
    Measurable (fun f₂ ↦ intervalOverlapLen f₁ ω₁ f₂ ω₂) := by
  have hcont : Continuous (fun f₂ ↦ intervalOverlapLen f₁ ω₁ f₂ ω₂) := by
    simp only [intervalOverlapLen_def]
    fun_prop
  exact hcont.measurable

private lemma min_sub_max_eq (a₁ b₁ a₂ b₂ : ℝ) :
    min b₁ b₂ - max a₁ a₂ = min (b₁ - a₁) (min (b₂ - a₂) (min (b₁ - a₂) (b₂ - a₁))) := by
  apply eq_of_forall_le_iff
  intro z
  simp only [le_sub_iff_add_le, add_max, le_min_iff, max_le_iff]
  tauto

/-- For `0 ≤ ω₁` and `0 ≤ ω₂`, the Lebesgue measure of the intersection of
`[f₁ - ω₁ / 2, f₁ + ω₁ / 2]` and `[f₂ - ω₂ / 2, f₂ + ω₂ / 2]` equals
`ENNReal.ofReal (intervalOverlapLen f₁ ω₁ f₂ ω₂)`. -/
theorem volume_Icc_inter_Icc_eq_intervalOverlapLen (f₁ : ℝ) {ω₁ : ℝ} (f₂ : ℝ) {ω₂ : ℝ}
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) :
    volume (Set.Icc (f₁ - ω₁ / 2) (f₁ + ω₁ / 2) ∩ Set.Icc (f₂ - ω₂ / 2) (f₂ + ω₂ / 2)) =
      ENNReal.ofReal (intervalOverlapLen f₁ ω₁ f₂ ω₂) := by
  rw [Set.Icc_inter_Icc, Real.volume_Icc, min_sub_max_eq]
  have h1 : f₁ + ω₁ / 2 - (f₁ - ω₁ / 2) = ω₁ := by ring
  have h2 : f₂ + ω₂ / 2 - (f₂ - ω₂ / 2) = ω₂ := by ring
  have h3 : f₁ + ω₁ / 2 - (f₂ - ω₂ / 2) = (ω₁ + ω₂) / 2 - (f₂ - f₁) := by ring
  have h4 : f₂ + ω₂ / 2 - (f₁ - ω₁ / 2) = (ω₁ + ω₂) / 2 + (f₂ - f₁) := by ring
  have habs : min ((ω₁ + ω₂) / 2 - (f₂ - f₁)) ((ω₁ + ω₂) / 2 + (f₂ - f₁)) =
      (ω₁ + ω₂) / 2 - |f₂ - f₁| := by
    rcases abs_cases (f₂ - f₁) with ⟨h, hsign⟩ | ⟨h, hsign⟩ <;> rw [h]
    · exact min_eq_left (by linarith)
    · rw [sub_neg_eq_add]
      exact min_eq_right (by linarith)
  rw [h1, h2, h3, h4, habs, intervalOverlapLen_def]
  set d := min ω₁ (min ω₂ ((ω₁ + ω₂) / 2 - |f₂ - f₁|))
  rcases le_total 0 d with hd | hd
  · rw [max_eq_right hd]
  · rcases lt_or_eq_of_le hd with hd_lt | hd_eq
    · have hsep : (ω₁ + ω₂) / 2 ≤ |f₂ - f₁| := by
        by_contra! hlt
        have hpos : 0 ≤ d := le_min hω₁ (le_min hω₂ (sub_nonneg.mpr hlt.le))
        linarith
      have hd' : d ≤ 0 := (min_le_right _ _).trans ((min_le_right _ _).trans (sub_nonpos.mpr hsep))
      rw [max_eq_left hd', ENNReal.ofReal_eq_zero.mpr hd', ENNReal.ofReal_zero]
    · rw [hd_eq, max_self, ENNReal.ofReal_zero]

/-- For `0 < x`, strict exceedance `x < intervalOverlapLen f₁ ω₁ f₂ ω₂` holds if and only if
`x < min ω₁ ω₂` and `f₂` lies in the open interval
`(f₁ - (ω₁ + ω₂) / 2 + x, f₁ + (ω₁ + ω₂) / 2 - x)`. -/
theorem lt_intervalOverlapLen_iff {f₁ ω₁ f₂ ω₂ x : ℝ} (hx : 0 < x) :
    x < intervalOverlapLen f₁ ω₁ f₂ ω₂ ↔
      x < min ω₁ ω₂ ∧ f₁ - (ω₁ + ω₂) / 2 + x < f₂ ∧ f₂ < f₁ + (ω₁ + ω₂) / 2 - x := by
  rw [intervalOverlapLen_def, lt_max_iff, or_iff_right (not_lt.mpr hx.le)]
  simp only [lt_min_iff]
  have habs : x < (ω₁ + ω₂) / 2 - |f₂ - f₁| ↔
      f₁ - (ω₁ + ω₂) / 2 + x < f₂ ∧ f₂ < f₁ + (ω₁ + ω₂) / 2 - x := by
    rw [lt_sub_comm, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [habs, and_assoc]

/-- Expected interval-overlap length against any Borel probability measure `μ` on `ℝ`, expressed
as the interval integral of central probability increments of `ProbabilityTheory.cdf μ`. -/
theorem integral_intervalOverlapLen_eq_integral_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f₁ : ℝ) {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    ∫ f₂ : ℝ, intervalOverlapLen f₁ ω₁ f₂ ω₂ ∂μ =
      ∫ x in (0 : ℝ)..min ω₁ ω₂,
        (cdf μ (f₁ + (ω₁ + ω₂) / 2 - x) - cdf μ (f₁ - (ω₁ + ω₂) / 2 + x)) := by
  let m : ℝ := min ω₁ ω₂
  have hm : 0 < m := lt_min hω₁ hω₂
  let a : ℝ → ℝ := fun x ↦ f₁ - (ω₁ + ω₂) / 2 + x
  let b : ℝ → ℝ := fun x ↦ f₁ + (ω₁ + ω₂) / 2 - x
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Set.Ioo 0 m ∧ p.1 ∈ Set.Ioo (a p.2) (b p.2)}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h2 : MeasurableSet {p : ℝ × ℝ | p.2 < m} :=
      measurableSet_lt measurable_snd measurable_const
    have h3 : MeasurableSet {p : ℝ × ℝ | a p.2 < p.1} :=
      measurableSet_lt (by fun_prop) measurable_fst
    have h4 : MeasurableSet {p : ℝ × ℝ | p.1 < b p.2} :=
      measurableSet_lt measurable_fst (by fun_prop)
    have hSeq : S = {p : ℝ × ℝ | (0 : ℝ) < p.2} ∩ {p : ℝ × ℝ | p.2 < m} ∩
        {p : ℝ × ℝ | a p.2 < p.1} ∩ {p : ℝ × ℝ | p.1 < b p.2} := by
      ext p
      simp only [S, mem_ofPred_eq, mem_Ioo, mem_inter_iff]
      tauto
    rw [hSeq]
    exact ((h1.inter h2).inter h3).inter h4
  have h_layer (f₂ : ℝ) :
      ENNReal.ofReal (intervalOverlapLen f₁ ω₁ f₂ ω₂) =
        ∫⁻ x : ℝ, S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (f₂, x) ∂volume := by
    have hset : (fun x : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (f₂, x)) =
        (Set.Ioo 0 (intervalOverlapLen f₁ ω₁ f₂ ω₂)).indicator 1 := by
      ext x
      have hmem : (f₂, x) ∈ S ↔ x ∈ Set.Ioo 0 (intervalOverlapLen f₁ ω₁ f₂ ω₂) := by
        simp only [S, mem_ofPred_eq, mem_Ioo]
        constructor
        · rintro ⟨⟨hx0, hxm⟩, hax, hxb⟩
          exact ⟨hx0, (lt_intervalOverlapLen_iff hx0).mpr ⟨hxm, hax, hxb⟩⟩
        · rintro ⟨hx0, hlt⟩
          obtain ⟨hxm, hax, hxb⟩ := (lt_intervalOverlapLen_iff hx0).mp hlt
          exact ⟨⟨hx0, hxm⟩, hax, hxb⟩
      simp only [indicator_apply, Pi.one_apply, hmem]
    rw [hset, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, sub_zero]
  have h_int_ov : Integrable (fun f₂ ↦ intervalOverlapLen f₁ ω₁ f₂ ω₂) μ := by
    refine Integrable.of_bound (measurable_intervalOverlapLen f₁ ω₁ ω₂).aestronglyMeasurable ω₁
      (ae_of_all _ fun f₂ ↦ ?_)
    rw [Real.norm_of_nonneg (intervalOverlapLen_nonneg _ _ _ _)]
    exact intervalOverlapLen_le_left f₁ f₂ ω₂ hω₁.le
  have h_tonelli : ∫⁻ f₂, ENNReal.ofReal (intervalOverlapLen f₁ ω₁ f₂ ω₂) ∂μ =
      ∫⁻ x in Set.Ioo 0 m, μ (Set.Ioo (a x) (b x)) ∂volume := by
    simp_rw [h_layer]
    have hS_meas : AEMeasurable
        (Function.uncurry fun f₂ x ↦ S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (f₂, x)) (μ.prod volume) :=
      (measurable_one.indicator hS).aemeasurable
    rw [lintegral_lintegral_swap hS_meas, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.Ioo 0 m
    · rw [indicator_of_mem hx]
      have hslice : (fun f₂ : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (f₂, x)) =
          (Set.Ioo (a x) (b x)).indicator 1 := by
        ext f₂
        simp only [S, mem_ofPred_eq, hx, true_and, indicator_apply, Pi.one_apply]
      rw [hslice, lintegral_indicator_one measurableSet_Ioo]
    · rw [indicator_of_notMem hx]
      have hzero : (fun f₂ : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (f₂, x)) = fun _ ↦ 0 := by
        ext f₂
        have hnot : (f₂, x) ∉ S := fun h ↦ hx h.1
        rw [indicator_of_notMem hnot]
      rw [hzero, lintegral_zero]
  have h_ae_cont : ∀ᵐ x ∂volume, ContinuousAt (cdf μ) (b x) := by
    have hcont : ∀ᵐ z ∂volume, ContinuousAt (cdf μ) z :=
      ae_iff.mpr (by simpa using (monotone_cdf μ).countable_not_continuousAt.measure_zero volume)
    exact (Measure.measurePreserving_sub_left (volume : Measure ℝ)
      (f₁ + (ω₁ + ω₂) / 2)).quasiMeasurePreserving.ae hcont
  have h_ae_eq : (fun x ↦ μ (Set.Ioo (a x) (b x))) =ᵐ[volume.restrict (Set.Ioo 0 m)]
      fun x ↦ ENNReal.ofReal (cdf μ (b x) - cdf μ (a x)) := by
    filter_upwards [ae_restrict_of_ae h_ae_cont, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    have hsing : μ {b x} = 0 := (Measure.continuousAt_cdf_iff μ (b x)).mp hx
    have hx1 : x < ω₁ := lt_of_lt_of_le hxIoo.2 (min_le_left _ _)
    have hx2 : x < ω₂ := lt_of_lt_of_le hxIoo.2 (min_le_right _ _)
    have hab : a x ≤ b x := by dsimp [a, b]; linarith
    have hIoo_Ioc : μ (Set.Ioo (a x) (b x)) = μ (Set.Ioc (a x) (b x)) := by
      refine le_antisymm (measure_mono Ioo_subset_Ioc_self) ?_
      have hsub : Set.Ioc (a x) (b x) ⊆ Set.Ioo (a x) (b x) ∪ {b x} := fun y hy ↦
        hy.2.lt_or_eq.elim (fun hlt ↦ Or.inl ⟨hy.1, hlt⟩) (fun heq ↦ Or.inr heq)
      calc μ (Set.Ioc (a x) (b x))
          ≤ μ (Set.Ioo (a x) (b x) ∪ {b x}) := measure_mono hsub
        _ ≤ μ (Set.Ioo (a x) (b x)) + μ {b x} := measure_union_le _ _
        _ = μ (Set.Ioo (a x) (b x)) := by rw [hsing, add_zero]
    rw [hIoo_Ioc, ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
      Measure.measureReal_Ioc_eq_cdf_sub μ hab]
  let h : ℝ → ℝ := fun x ↦ cdf μ (b x) - cdf μ (a x)
  have hh_meas : Measurable h :=
    ((monotone_cdf μ).measurable.comp (by fun_prop)).sub
      ((monotone_cdf μ).measurable.comp (by fun_prop))
  have hh_int : IntegrableOn h (Set.Ioc 0 m) volume := by
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hh_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    constructor
    · linarith [cdf_le_one μ (b x), cdf_nonneg μ (a x)]
    · linarith [cdf_le_one μ (a x), cdf_nonneg μ (b x)]
  have hh_nn : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 m), 0 ≤ h x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxIoo
    have hx1 : x < ω₁ := lt_of_lt_of_le hxIoo.2 (min_le_left _ _)
    have hx2 : x < ω₂ := lt_of_lt_of_le hxIoo.2 (min_le_right _ _)
    have hab : a x ≤ b x := by dsimp [a, b]; linarith
    exact sub_nonneg.mpr (monotone_cdf μ hab)
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun f₂ ↦ intervalOverlapLen_nonneg _ _ _ _) h_int_ov.aestronglyMeasurable,
    h_tonelli, lintegral_congr_ae h_ae_eq,
    ← integral_eq_lintegral_of_nonneg_ae hh_nn
      (hh_int.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.le]

/-- Expected interval-overlap length when the second interval center follows the uniform law
`TauCeti.Probability.uniformMeasure a b` on an interval containing
`[f₁ - (ω₁ + ω₂) / 2, f₁ + (ω₁ + ω₂) / 2]`. -/
theorem integral_intervalOverlapLen_uniformMeasure {a b f₁ ω₁ ω₂ : ℝ}
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (ha : a < f₁ - (ω₁ + ω₂) / 2)
    (hb : f₁ + (ω₁ + ω₂) / 2 < b) :
    ∫ f₂ : ℝ, intervalOverlapLen f₁ ω₁ f₂ ω₂ ∂TauCeti.Probability.uniformMeasure a b =
      ω₁ * ω₂ / (b - a) := by
  have hab : a < b := by linarith
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [integral_intervalOverlapLen_eq_integral_cdf
    (TauCeti.Probability.uniformMeasure a b) f₁ hω₁ hω₂]
  set m : ℝ := min ω₁ ω₂
  have hm : 0 ≤ m := (lt_min hω₁ hω₂).le
  have hcongr : Set.EqOn
      (fun x ↦ cdf (TauCeti.Probability.uniformMeasure a b) (f₁ + (ω₁ + ω₂) / 2 - x) -
        cdf (TauCeti.Probability.uniformMeasure a b) (f₁ - (ω₁ + ω₂) / 2 + x))
      (fun x ↦ (ω₁ + ω₂ - 2 * x) / (b - a)) (Set.uIcc 0 m) := by
    intro x hx
    rw [Set.uIcc_of_le hm] at hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ ω₁ := hx.2.trans (min_le_left _ _)
    have hx2 : x ≤ ω₂ := hx.2.trans (min_le_right _ _)
    have hu_gt : a < f₁ + (ω₁ + ω₂) / 2 - x := by linarith
    have hu_lt : f₁ + (ω₁ + ω₂) / 2 - x < b := by linarith
    have hv_gt : a < f₁ - (ω₁ + ω₂) / 2 + x := by linarith
    have hv_lt : f₁ - (ω₁ + ω₂) / 2 + x < b := by linarith
    dsimp only
    rw [TauCeti.Probability.cdf_uniformMeasure hab (f₁ + (ω₁ + ω₂) / 2 - x),
      TauCeti.Probability.cdf_uniformMeasure hab (f₁ - (ω₁ + ω₂) / 2 + x),
      ite_eq_right (not_le.mpr hu_gt), ite_eq_right (not_le.mpr hu_lt),
      ite_eq_right (not_le.mpr hv_gt), ite_eq_right (not_le.mpr hv_lt)]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  let G : ℝ → ℝ := fun x ↦ ((ω₁ + ω₂) * x - x ^ 2) / (b - a)
  have hG : ∀ x ∈ Set.uIcc 0 m, HasDerivAt G ((ω₁ + ω₂ - 2 * x) / (b - a)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (ω₁ + ω₂) * t) (ω₁ + ω₂) x := by
      simpa using (hasDerivAt_id x).const_mul (ω₁ + ω₂)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert (h1.sub h2).div_const (b - a) using 1
  have hint : IntervalIntegrable (fun x ↦ (ω₁ + ω₂ - 2 * x) / (b - a)) volume 0 m :=
    Continuous.intervalIntegrable (by fun_prop) 0 m
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero]
  dsimp [G, m]
  rcases le_total ω₁ ω₂ with h | h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h]
    ring

end IntervalOverlap

/-! ### CDF–PDF convolution, finite independent sums, and half-line density recovery -/

section CdfPdfConvolution

/-- Convolution `(F ∗ g)(x) = ∫ y, F (x - y) * g y` of a cumulative distribution function `F`
with a real density `g`. -/
def cdfPdfConv (F g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, F (x - y) * g y

/-- Definitional unfolding of `ProbabilityTheory.cdfPdfConv`. -/
theorem cdfPdfConv_def (F g : ℝ → ℝ) (x : ℝ) :
    cdfPdfConv F g x = ∫ y : ℝ, F (x - y) * g y :=
  (rfl)

/-- Iterated left-folded CDF–PDF convolution `gs.foldl cdfPdfConv F x`. -/
def cdfPdfConvList (F : ℝ → ℝ) (gs : List (ℝ → ℝ)) (x : ℝ) : ℝ :=
  gs.foldl cdfPdfConv F x

/-- Definitional unfolding of `ProbabilityTheory.cdfPdfConvList`. -/
theorem cdfPdfConvList_def (F : ℝ → ℝ) (gs : List (ℝ → ℝ)) (x : ℝ) :
    cdfPdfConvList F gs x = gs.foldl cdfPdfConv F x :=
  (rfl)

/-- Base case of `ProbabilityTheory.cdfPdfConvList` on the empty list of densities. -/
@[simp]
theorem cdfPdfConvList_nil (F : ℝ → ℝ) (x : ℝ) :
    cdfPdfConvList F [] x = F x :=
  (rfl)

/-- Recursive step of `ProbabilityTheory.cdfPdfConvList` on a cons list `g :: gs`. -/
@[simp]
theorem cdfPdfConvList_cons (F g : ℝ → ℝ) (gs : List (ℝ → ℝ)) (x : ℝ) :
    cdfPdfConvList F (g :: gs) x = cdfPdfConvList (cdfPdfConv F g) gs x :=
  (rfl)

/-- The cumulative distribution function of `ν ∗ volume.withDensity (ENNReal.ofReal ∘ g)` equals
`cdfPdfConv (cdf ν) g`. -/
theorem cdf_conv_withDensity (ν : Measure ℝ) [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    (hg_meas : AEMeasurable g volume) (hg_nn : 0 ≤ᵐ[volume] g)
    (hg_prob : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (g y)))
    (x : ℝ) :
    cdf (ν ∗ volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x = cdfPdfConv (cdf ν) g x := by
  let μg : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (g y)
  have hμg : IsProbabilityMeasure μg := hg_prob
  rw [Measure.conv_comm ν μg, Measure.cdf_conv μg ν x,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hg_meas hg_nn (fun y ↦ cdf ν (x - y)),
    cdfPdfConv_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Cumulative distribution function of a finite sum `∑ m : Fin (M + 1), X m` of mutually
independent real random variables where `X 0` has law `μ₀` and each `X k.succ` has Lebesgue density
`g k`. -/
theorem iIndepFun.cdf_sum_fin_eq_cdfPdfConvList {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin (M + 1) → Ω → ℝ}
    (hInd : iIndepFun X P) {μ₀ : Measure ℝ}
    (hX₀ : HasLaw (X 0) μ₀ P) {g : Fin M → ℝ → ℝ}
    (hg_meas : ∀ k, AEMeasurable (g k) volume) (hg_nn : ∀ k, 0 ≤ᵐ[volume] g k)
    (hg_prob : ∀ k, IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (g k y)))
    (hXk : ∀ k : Fin M,
      HasLaw (X k.succ) (volume.withDensity fun y ↦ ENNReal.ofReal (g k y)) P)
    (x : ℝ) :
    cdf (P.map (fun ω ↦ ∑ m : Fin (M + 1), X m ω)) x =
      cdfPdfConvList (cdf μ₀) (List.ofFn g) x := by
  have : IsProbabilityMeasure μ₀ := hX₀.isProbabilityMeasure_iff.mp ‹_›
  induction M generalizing x with
  | zero =>
    have hsum : (fun ω ↦ ∑ m : Fin (0 + 1), X m ω) = X 0 :=
      funext fun ω ↦ Fin.sum_univ_one (fun m ↦ X m ω)
    rw [hsum, hX₀.map_eq, List.ofFn_zero, cdfPdfConvList_nil]
  | succ M ih =>
    let X' : Fin (M + 1) → Ω → ℝ := fun m ↦ X m.castSucc
    let g' : Fin M → ℝ → ℝ := fun k ↦ g k.castSucc
    have hInd' : iIndepFun X' P := hInd.precomp (Fin.castSucc_injective (n := M + 1))
    have hX₀' : HasLaw (X' 0) μ₀ P := by simpa [X'] using hX₀
    have hXk' : ∀ k : Fin M,
        HasLaw (X' k.succ) (volume.withDensity fun y ↦ ENNReal.ofReal (g' k y)) P := by
      intro k
      have hk_eq : k.succ.castSucc = k.castSucc.succ := (Fin.succ_castSucc k).symm
      dsimp only [X', g']
      rw [hk_eq]
      exact hXk k.castSucc
    have hX_meas : ∀ m : Fin (M + 2), AEMeasurable (X m) P :=
      Fin.cases hX₀.aemeasurable fun k ↦ (hXk k).aemeasurable
    let S : Ω → ℝ := fun ω ↦ ∑ m : Fin (M + 1), X' m ω
    have hS_meas : AEMeasurable S P :=
      Finset.aemeasurable_fun_sum Finset.univ fun m _ ↦ hX_meas m.castSucc
    have hNotMem : Fin.last (M + 1) ∉ Finset.univ.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Finset.mem_univ, Fin.castSuccEmb_apply, true_and, not_exists,
        Fin.ext_iff, Fin.val_last]
      exact fun m hm ↦ absurd hm m.isLt.ne
    have hInd_last : IndepFun S (X (Fin.last (M + 1))) P := by
      have h := hInd.indepFun_finsetSum_of_notMem₀ hX_meas hNotMem
      have hfun : (∑ m : Fin (M + 1), X m.castSucc) = S :=
        funext fun ω ↦ Finset.sum_apply ω Finset.univ (fun m : Fin (M + 1) ↦ X m.castSucc)
      simpa [X', Finset.sum_map, hfun] using h
    have hLast_eq : Fin.last (M + 1) = (Fin.last M).succ := Fin.ext rfl
    have hLast_law : HasLaw (X (Fin.last (M + 1)))
        (volume.withDensity fun y ↦ ENNReal.ofReal (g (Fin.last M) y)) P :=
      hLast_eq ▸ hXk (Fin.last M)
    have hLast_prob : IsProbabilityMeasure
        (volume.withDensity fun y ↦ ENNReal.ofReal (g (Fin.last M) y)) :=
      hg_prob (Fin.last M)
    have hSum_law : HasLaw (fun ω ↦ S ω + X (Fin.last (M + 1)) ω)
        ((P.map S) ∗ (volume.withDensity fun y ↦ ENNReal.ofReal (g (Fin.last M) y))) P :=
      hInd_last.hasLaw_fun_add (hasLaw_map hS_meas) hLast_law
    have hSum_eq : (fun ω ↦ ∑ m : Fin (M + 2), X m ω) =
        fun ω ↦ S ω + X (Fin.last (M + 1)) ω := by
      ext ω
      exact Fin.sum_univ_castSucc (fun m ↦ X m ω)
    rw [hSum_eq, hSum_law.map_eq,
      cdf_conv_withDensity (P.map S) (hg_meas (Fin.last M)) (hg_nn (Fin.last M)) hLast_prob x]
    have hIH_fun : cdf (P.map S) = cdfPdfConvList (cdf μ₀) (List.ofFn g') :=
      funext fun z ↦ ih hInd' hX₀' (fun k ↦ hg_meas k.castSucc) (fun k ↦ hg_nn k.castSucc)
        (fun k ↦ hg_prob k.castSucc) hXk' z
    rw [hIH_fun, List.ofFn_succ', List.concat_eq_append, cdfPdfConvList_def, List.foldl_concat]
    rfl

/-- Half-line density recovery: if `F : ℝ → ℝ` is continuous, vanishes on `(-∞, 0]`, tends to
`1` at `+∞`, is monotone, and has nonnegative derivative `g x` within `(0, ∞)` at every `x > 0`,
then `F` satisfies `ProbabilityTheory.IsCdf`, the truncated density
`gPos x = if 0 < x then g x else 0` induces a Lebesgue probability measure, and its cumulative
distribution function equals `F`. -/
theorem withDensity_eq_measure_of_hasDerivWithinAt_Ioi {F g : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_nonpos : ∀ x ≤ 0, F x = 0)
    (hF_top : Filter.Tendsto F Filter.atTop (nhds 1)) (hF_mono : Monotone F)
    (hF_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt F (g x) (Set.Ioi 0) x)
    (hg_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x) :
    let gPos : ℝ → ℝ := fun x ↦ if 0 < x then g x else 0
    IsCdf F ∧
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (gPos x)) ∧
      ∀ x : ℝ, cdf (volume.withDensity fun y ↦ ENNReal.ofReal (gPos y)) x = F x := by
  intro gPos
  have hF_bot : Filter.Tendsto F Filter.atBot (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_atBot.mpr ⟨0, fun x hx ↦ (hF_nonpos x hx).symm⟩)
  have hIsCdf : IsCdf F :=
    ⟨hF_mono, fun x ↦ hF_cont.continuousAt.continuousWithinAt, hF_bot, hF_top⟩
  have hderiv_pos : ∀ x : ℝ, 0 < x → HasDerivAt F (g x) x := fun x hx ↦
    (hF_deriv x hx).hasDerivAt (Ioi_mem_nhds hx)
  have hgPos_eq_deriv : gPos = fun x ↦ if 0 < x then deriv F x else 0 := by
    ext x
    by_cases hx : 0 < x
    · simp only [gPos, hx, ↓reduceIte, (hderiv_pos x hx).deriv]
    · simp only [gPos, hx, ↓reduceIte]
  have hgPos_meas : Measurable gPos := by
    rw [hgPos_eq_deriv]
    exact Measurable.ite measurableSet_Ioi (measurable_deriv F) measurable_const
  have hgPos_ae_deriv : gPos =ᵐ[volume] deriv F := by
    refine ae_iff.mpr (measure_mono_null (t := ({0} : Set ℝ)) (fun x hx ↦ ?_)
      (measure_singleton (0 : ℝ)))
    by_contra hx0
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have h0 : HasDerivAt F 0 x :=
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy ↦ hF_nonpos y hy.le)
      have hg0 : gPos x = 0 := ite_eq_right (not_lt.mpr hlt.le)
      exact hx (hg0.trans h0.deriv.symm)
    · have hg1 : gPos x = g x := ite_eq_left hgt
      exact hx (hg1.trans (hderiv_pos x hgt).deriv.symm)
  have h_int_pos : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∫ x in a..b, gPos x = F b - F a := by
    intro a b ha hab
    have hderiv_ab : ∀ x ∈ Set.uIcc a b, HasDerivAt F (gPos x) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
      simpa only [gPos, hx_pos, ↓reduceIte] using hderiv_pos x hx_pos
    have hint : IntervalIntegrable gPos volume a b :=
      (hF_mono.monotoneOn (Set.uIcc a b)).intervalIntegrable_deriv.congr_ae
        hgPos_ae_deriv.symm.restrict
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ab hint
  have h_int_zero : ∀ b : ℝ, 0 ≤ b → ∫ x in (0 : ℝ)..b, gPos x = F b := by
    intro b hb
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [intervalIntegral.integral_same, hF_nonpos 0 le_rfl]
    · have hint0 : IntervalIntegrable gPos volume 0 b :=
        (hF_mono.monotoneOn (Set.uIcc 0 b)).intervalIntegrable_deriv.congr_ae
          hgPos_ae_deriv.symm.restrict
      have hintIcc : IntegrableOn gPos (Set.uIcc 0 b) volume := by
        rw [Set.uIcc_of_le hb_pos.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (f := gPos) (a := 0) (b := b)
          hb_pos.le (ha := eNorm_ne_top)).mp hint0
      have hcont_left : ContinuousWithinAt (fun a : ℝ ↦ ∫ x in a..b, gPos x) (Set.uIcc 0 b) 0 :=
        (intervalIntegral.continuousOn_primitive_interval_left (a := 0) (b := b)
          hintIcc).continuousWithinAt left_mem_uIcc
      have h_lhs : Filter.Tendsto (fun a : ℝ ↦ ∫ x in a..b, gPos x) (𝓝[>] 0)
          (𝓝 (∫ x in (0 : ℝ)..b, gPos x)) := by
        have hsub : Set.Ioo 0 b ⊆ Set.uIcc 0 b :=
          Set.Ioo_subset_Icc_self.trans_eq (Set.uIcc_of_le hb_pos.le).symm
        rw [← nhdsWithin_Ioo_eq_nhdsGT hb_pos]
        exact hcont_left.mono_left (nhdsWithin_mono 0 hsub)
      have h_rhs : Filter.Tendsto (fun a : ℝ ↦ F b - F a) (𝓝[>] 0) (𝓝 (F b - F 0)) :=
        (tendsto_const_nhds.sub (hF_cont.continuousAt.tendsto)).mono_left nhdsWithin_le_nhds
      have hev : (fun a : ℝ ↦ ∫ x in a..b, gPos x) =ᶠ[𝓝[>] 0] fun a : ℝ ↦ F b - F a := by
        filter_upwards [Ioo_mem_nhdsGT hb_pos] with a ha
        exact h_int_pos ha.1 ha.2.le
      have heq := tendsto_nhds_unique (h_lhs.congr' hev) h_rhs
      rwa [hF_nonpos 0 le_rfl, sub_zero] at heq
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (gPos x)
  have hμ_Iic : ∀ x : ℝ, μ (Set.Iic x) = ENNReal.ofReal (F x) := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [hF_nonpos x hx, ENNReal.ofReal_zero, withDensity_apply _ measurableSet_Iic,
        setLIntegral_eq_zero_iff measurableSet_Iic hgPos_meas.ennreal_ofReal]
      refine ae_of_all _ fun y hy ↦ ?_
      have hy0 : ¬ (0 < y) := not_lt.mpr (hy.trans hx)
      simp [gPos, hy0]
    · have hsplit : Set.Iic x = Set.Iic 0 ∪ Set.Ioc 0 x := (Set.Iic_union_Ioc_eq_Iic hx.le).symm
      have h0 : μ (Set.Iic 0) = 0 := by
        rw [withDensity_apply _ measurableSet_Iic,
          setLIntegral_eq_zero_iff measurableSet_Iic hgPos_meas.ennreal_ofReal]
        refine ae_of_all _ fun y hy ↦ ?_
        simp [gPos, not_lt.mpr hy]
      have hint_Ioc : IntegrableOn gPos (Set.Ioc 0 x) volume := by
        have hint0 : IntervalIntegrable gPos volume 0 x :=
          (hF_mono.monotoneOn (Set.uIcc 0 x)).intervalIntegrable_deriv.congr_ae
            hgPos_ae_deriv.symm.restrict
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp hint0
      have hnn_Ioc : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 x)] gPos := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        simp only [gPos, hy.1, ↓reduceIte]
        exact hg_nonneg y hy.1
      have hpos_meas : μ (Set.Ioc 0 x) = ENNReal.ofReal (F x) := by
        rw [withDensity_apply _ measurableSet_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn_Ioc,
          ← intervalIntegral.integral_of_le hx.le, h_int_zero x hx.le]
      rw [hsplit, measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, h0, zero_add,
        hpos_meas]
  have hμ_univ : μ Set.univ = 1 := by
    have huniv : Set.univ = ⋃ n : ℕ, Set.Iic (n : ℝ) := by
      ext y
      simp only [mem_univ, mem_iUnion, mem_Iic, true_iff]
      exact exists_nat_ge y
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ μ (Set.Iic (n : ℝ))) Filter.atTop (𝓝 (μ Set.univ)) := by
      rw [huniv]
      exact tendsto_measure_iUnion_atTop fun _ _ h ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr h)
    have ht2 : Filter.Tendsto (fun n : ℕ ↦ μ (Set.Iic (n : ℝ))) Filter.atTop (𝓝 1) := by
      simp_rw [hμ_Iic]
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (hF_top.comp tendsto_natCast_atTop_atTop)
    exact tendsto_nhds_unique ht1 ht2
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  refine ⟨hIsCdf, hprob, fun x ↦ ?_⟩
  rw [cdf_eq_real, measureReal_def, hμ_Iic x, ENNReal.toReal_ofReal (hIsCdf.nonneg x)]

/-- Explicit exponential distribution witness demonstrating non-vacuity of
`ProbabilityTheory.withDensity_eq_measure_of_hasDerivWithinAt_Ioi`. -/
theorem exists_withDensity_eq_measure_of_hasDerivWithinAt_Ioi :
    ∃ F g : ℝ → ℝ, Continuous F ∧ (∀ x ≤ 0, F x = 0) ∧
      Filter.Tendsto F Filter.atTop (nhds 1) ∧ Monotone F ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt F (g x) (Set.Ioi 0) x) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x) := by
  let F : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 1 - Real.exp (-x)
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x)
  refine ⟨F, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun x : ℝ ↦ 1 - Real.exp (-x)) := by fun_prop
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact continuousAt_const.congr
        (Filter.Eventually.mono (Iio_mem_nhds hx) fun y hy ↦ (ite_eq_left hy.le).symm)
    · have hF0 : F 0 = 0 := ite_eq_left le_rfl
      rw [ContinuousAt, hF0]
      have hlim : Filter.Tendsto (fun y : ℝ ↦ 1 - Real.exp (-y)) (𝓝 0) (𝓝 0) := by
        simpa using (hcont.tendsto 0)
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with y hy
      by_cases hy0 : y ≤ 0
      · simpa [F, hy0] using hε
      · simpa [F, hy0] using hy
    · exact hcont.continuousAt.congr
        (Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ (ite_eq_right (not_le.mpr hy)).symm)
  · exact fun x hx ↦ ite_eq_left hx
  · have hlim : Filter.Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    exact hlim.congr' (eventually_atTop.mpr ⟨1, fun x hx ↦ (ite_eq_right (by linarith)).symm⟩)
  · intro x y hxy
    dsimp only [F]
    by_cases hx : x ≤ 0
    · rw [ite_eq_left hx]
      by_cases hy : y ≤ 0
      · rw [ite_eq_left hy]
      · rw [ite_eq_right hy]
        have hy_pos : 0 < y := lt_of_not_ge hy
        linarith [Real.exp_le_one_iff.mpr (by linarith : -y ≤ 0)]
    · have hy : ¬ (y ≤ 0) := fun hy' ↦ hx (hxy.trans hy')
      rw [ite_eq_right hx, ite_eq_right hy]
      linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  · intro x hx
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) (Real.exp (-x)) x := by
      simpa using ((hasDerivAt_neg x).exp.const_sub (1 : ℝ))
    refine (hd.hasDerivWithinAt).congr_of_eventuallyEq ?_ (ite_eq_right (not_le.mpr hx))
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx)] with y hy
    exact ite_eq_right (not_le.mpr hy)
  · exact fun x _ ↦ (Real.exp_pos (-x)).le

/-- Cumulative distribution function of a positively rescaled nonnegative random variable `p * γ`
expressed in terms of a continuous survival profile `S` on `[0, ∞)`. -/
theorem hasLaw_const_mul_of_survival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : Ω → ℝ} (hγ : AEMeasurable γ P) (hγ_nn : 0 ≤ᵐ[P] γ)
    {S : ℝ → ℝ} (hS_cont : ContinuousOn S (Set.Ici 0))
    (hS_eq : ∀ t ≥ 0, P.real {ω | t ≤ γ ω} = S t) {p : ℝ} (hp : 0 < p) (x : ℝ) :
    cdf (P.map (fun ω ↦ p * γ ω)) x = if x < 0 then 0 else 1 - S (x / p) := by
  have hmul_meas : AEMeasurable (fun ω ↦ p * γ ω) P := hγ.const_mul p
  rw [Measure.cdf_map P _ hmul_meas x]
  by_cases hx : x < 0
  · rw [ite_eq_left hx]
    have hnull : P ((fun ω ↦ p * γ ω) ⁻¹' Set.Iic x) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hγ_nn] with ω hω
      simp only [mem_preimage, mem_Iic, not_le]
      exact hx.trans_le (mul_nonneg hp.le hω)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  · rw [ite_eq_right hx]
    have hx_nn : 0 ≤ x := le_of_not_gt hx
    let γ' : Ω → ℝ := hγ.mk γ
    have hγ'_meas : Measurable γ' := hγ.measurable_mk
    have hγ'_ae : γ =ᵐ[P] γ' := hγ.ae_eq_mk
    have hpre_ae : ((fun ω ↦ p * γ ω) ⁻¹' Set.Iic x : Set Ω) =ᵐ[P]
        {ω | γ' ω ≤ x / p} := by
      filter_upwards [hγ'_ae] with ω hω
      change p * γ ω ≤ x ↔ γ' ω ≤ x / p
      rw [hω, mul_comm p (γ' ω), ← le_div_iff₀ hp]
    rw [measureReal_congr hpre_ae]
    have hle_meas : MeasurableSet {ω | γ' ω ≤ x / p} := hγ'_meas measurableSet_Iic
    have hcompl : ({ω | γ' ω ≤ x / p} : Set Ω)ᶜ = {ω | x / p < γ' ω} := by
      ext ω
      simp only [mem_compl_iff, mem_ofPred_eq, not_le]
    have hprob_sum : P.real {ω | γ' ω ≤ x / p} = 1 - P.real {ω | x / p < γ' ω} := by
      have h := probReal_compl_eq_one_sub (μ := P) hle_meas
      rw [hcompl] at h
      linarith
    rw [hprob_sum]
    congr 1
    let t : ℝ := x / p
    have ht_nn : 0 ≤ t := div_nonneg hx_nn hp.le
    let u : ℕ → ℝ := fun n : ℕ ↦ t + 1 / ((n : ℝ) + 1)
    have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by positivity
    have hu_mono : Monotone fun n : ℕ ↦ {ω | u n ≤ γ' ω} := by
      intro m n hmn ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have hle : u n ≤ u m := by
        dsimp [u]
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        gcongr
      exact hle.trans hω
    have hiUnion : (⋃ n : ℕ, {ω | u n ≤ γ' ω}) = {ω | t < γ' ω} := by
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        exact ⟨n, by dsimp [u]; linarith⟩
    have h_meas_lim : Filter.Tendsto (fun n : ℕ ↦ P.real {ω | u n ≤ γ' ω}) Filter.atTop
        (𝓝 (P.real {ω | t < γ' ω})) := by
      rw [← hiUnion]
      exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (tendsto_measure_iUnion_atTop hu_mono)
    have h_eq_S : ∀ n : ℕ, P.real {ω | u n ≤ γ' ω} = S (u n) := by
      intro n
      have hae : ({ω | u n ≤ γ' ω} : Set Ω) =ᵐ[P] {ω | u n ≤ γ ω} := by
        filter_upwards [hγ'_ae] with ω hω
        rw [hω]
      rw [measureReal_congr hae, hS_eq (u n) (hu_nn n)]
    have h_u_lim : Filter.Tendsto u Filter.atTop (𝓝[Set.Ici 0] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ hu_nn n⟩
      simpa only [u, add_zero] using
        (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have h_S_lim : Filter.Tendsto (fun n : ℕ ↦ S (u n)) Filter.atTop (𝓝 (S t)) :=
      (hS_cont t ht_nn).tendsto.comp h_u_lim
    simp_rw [h_eq_S] at h_meas_lim
    exact tendsto_nhds_unique h_meas_lim h_S_lim

end CdfPdfConvolution

end ProbabilityTheory
