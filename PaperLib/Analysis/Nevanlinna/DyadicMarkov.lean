module

public import PaperLib.Analysis.Nevanlinna.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Truncated Cauchy Radial Sums, Dyadic Markov Exclusion, and Codiscrete Null Avoidance

This module isolates the radial $L^1$-truncation and Markov exclusion mechanism on dyadic annuli
$[2^m, 2^{m+1}]$ together with codiscrete null-set avoidance lemmas on `ℂ`, supporting pointwise
Nevanlinna growth estimates for finite-order meromorphic functions.

## Main declarations

* `Complex.truncatedCauchyRadialSum`, `Complex.truncatedCauchyRadialSum_def`,
  `Complex.truncatedCauchyRadialSum_apply`, `Complex.truncatedCauchyRadialSum_empty`,
  `Complex.truncatedCauchyRadialSum_zero`, `Complex.truncatedCauchyRadialSum_nonneg`:
  the `δ`-truncated Cauchy radial sum `∑ a ∈ S, 1_{|r - ‖a‖| ≥ δ} w(a) / |r - ‖a‖|` and its
  basic algebraic API.
* `Complex.intervalIntegrable_truncatedCauchyRadialSum`: interval integrability of
  `Complex.truncatedCauchyRadialSum` on arbitrary compact intervals when `0 < δ`.
* `Complex.integral_truncatedCauchyRadialSum_le`: dyadic $L^1$ bound
  `∫ r in 2 ^ m..2 ^ (m + 1), truncatedCauchyRadialSum S w δ r ≤ 2 * (∑ a ∈ S, w a) *
  Real.log (1 + 2 ^ m / δ)`.
* `Complex.exists_measurableSet_dyadic_cauchy_markov`: dyadic Markov exclusion producing a
  measurable subset `E ⊆ [2^m, 2^(m+1)]` with controlled Lebesgue and logarithmic measure outside
  which `|r - ‖a‖| ≥ δ_m`, `truncatedCauchyRadialSum S w δ_m r ≤ M_m`, and
  `∑ a ∈ S, w a / ‖z - a‖ ≤ M_m` on every circle `‖z‖ = r`.
* `MeasureTheory.countable_setOf_not_of_eventually_codiscrete`,
  `MeasureTheory.volume_norm_image_eq_zero_of_eventually_codiscrete`,
  `MeasureTheory.hasFiniteLogMeasure_norm_image_of_eventually_codiscrete`:
  countability and null Lebesgue / finite logarithmic measure of radial projections of
  co-codiscrete exceptional sets in `ℂ`.

## References

* Rachid Bellaama, Benharrat Belaïdi, *Lower Bound Estimates of the Order of Meromorphic
  Solutions to Non-Homogeneous Linear Differential-Difference Equations*, arXiv:2106.00101
  (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Complex

/-- The `δ`-truncated Cauchy radial sum
`∑_{a ∈ S, |r - ‖a‖| ≥ δ} w(a) / |r - ‖a‖|` associated to a finite center set `S ⊂ ℂ` and weight
function `w : ℂ → ℝ`. -/
noncomputable def truncatedCauchyRadialSum (S : Finset ℂ) (w : ℂ → ℝ) (δ r : ℝ) : ℝ :=
  ∑ a ∈ S, if δ ≤ |r - ‖a‖| then w a / |r - ‖a‖| else 0

/-- Definitional expansion of `Complex.truncatedCauchyRadialSum`. -/
theorem truncatedCauchyRadialSum_def (S : Finset ℂ) (w : ℂ → ℝ) (δ r : ℝ) :
    truncatedCauchyRadialSum S w δ r =
      ∑ a ∈ S, if δ ≤ |r - ‖a‖| then w a / |r - ‖a‖| else 0 := by rfl

/-- Pointwise evaluation of `Complex.truncatedCauchyRadialSum`. -/
@[simp, grind =]
theorem truncatedCauchyRadialSum_apply (S : Finset ℂ) (w : ℂ → ℝ) (δ r : ℝ) :
    truncatedCauchyRadialSum S w δ r =
      ∑ a ∈ S, if δ ≤ |r - ‖a‖| then w a / |r - ‖a‖| else 0 := by rfl

/-- Evaluating `Complex.truncatedCauchyRadialSum` on the empty set yields `0`. -/
theorem truncatedCauchyRadialSum_empty (w : ℂ → ℝ) (δ r : ℝ) :
    truncatedCauchyRadialSum ∅ w δ r = 0 := by
  simp

/-- Evaluating `Complex.truncatedCauchyRadialSum` with zero weight function yields `0`. -/
@[simp high]
theorem truncatedCauchyRadialSum_zero (S : Finset ℂ) (δ r : ℝ) :
    truncatedCauchyRadialSum S 0 δ r = 0 := by
  simp

/-- `Complex.truncatedCauchyRadialSum` is non-negative when all weights on `S` are
non-negative. -/
theorem truncatedCauchyRadialSum_nonneg (S : Finset ℂ) {w : ℂ → ℝ} (hw : ∀ a ∈ S, 0 ≤ w a)
    (δ r : ℝ) : 0 ≤ truncatedCauchyRadialSum S w δ r := by
  rw [truncatedCauchyRadialSum_def]
  refine Finset.sum_nonneg fun a ha ↦ ?_
  split_ifs
  · exact div_nonneg (hw a ha) (abs_nonneg _)
  · exact le_rfl

private lemma measurable_singleTruncatedCauchy (x₀ c δ : ℝ) :
    Measurable (fun r : ℝ ↦ if δ ≤ |r - x₀| then c / |r - x₀| else 0) :=
  Measurable.ite
    (measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable)
    (measurable_const.div (continuous_id.sub continuous_const).abs.measurable) measurable_const

private lemma norm_singleTruncatedCauchy_le (x₀ c : ℝ) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    ‖if δ ≤ |r - x₀| then c / |r - x₀| else 0‖ ≤ |c| / δ := by
  split_ifs with h
  · rw [Real.norm_eq_abs, abs_div, abs_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg c) hδ h
  · rw [norm_zero]
    positivity

private lemma intervalIntegrable_singleTruncatedCauchy (x₀ c : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ if δ ≤ |r - x₀| then c / |r - x₀| else 0) volume a b := by
  rw [intervalIntegrable_iff, uIoc]
  exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    (measurable_singleTruncatedCauchy x₀ c δ).aestronglyMeasurable
    (ae_of_all _ fun r ↦ norm_singleTruncatedCauchy_le x₀ c hδ r)

/-- When `0 < δ`, `Complex.truncatedCauchyRadialSum S w δ` is interval integrable on every
interval `a..b`. -/
theorem intervalIntegrable_truncatedCauchyRadialSum (S : Finset ℂ) (w : ℂ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (a b : ℝ) :
    IntervalIntegrable (truncatedCauchyRadialSum S w δ) volume a b := by
  have hfun : truncatedCauchyRadialSum S w δ =
      ∑ c ∈ S, fun r : ℝ ↦ if δ ≤ |r - ‖c‖| then w c / |r - ‖c‖| else 0 := by
    ext r
    simp [Finset.sum_apply]
  rw [hfun]
  exact IntervalIntegrable.sum S fun c _ ↦ intervalIntegrable_singleTruncatedCauchy ‖c‖ (w c) hδ a b

private lemma integral_singleTruncatedCauchy_le (x₀ : ℝ) {δ a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b) :
    ∫ r in a..b, (if δ ≤ |r - x₀| then (1 : ℝ) / |r - x₀| else 0) ≤
      2 * Real.log (1 + (b - a) / δ) := by
  let φ : ℝ → ℝ := fun r ↦ if δ ≤ |r - x₀| then 1 / |r - x₀| else 0
  let p : ℝ := min b (max a (x₀ - δ))
  let q : ℝ := min b (max a (x₀ + δ))
  have hap : a ≤ p := le_min hab (le_max_left a _)
  have hpq : p ≤ q := min_le_min le_rfl (max_le_max_left a (by linarith))
  have hqb : q ≤ b := min_le_left b _
  have hint : ∀ u v : ℝ, IntervalIntegrable φ volume u v := fun u v ↦
    intervalIntegrable_singleTruncatedCauchy x₀ 1 hδ u v
  have hsplit : ∫ r in a..b, φ r =
      (∫ r in a..p, φ r) + (∫ r in p..q, φ r) + (∫ r in q..b, φ r) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hint a p).trans (hint p q)) (hint q b),
      ← intervalIntegral.integral_add_adjacent_intervals (hint a p) (hint p q)]
  have hlog_nn : 0 ≤ Real.log (1 + (b - a) / δ) :=
    Real.log_nonneg
      (by have hdiv : 0 ≤ (b - a) / δ := div_nonneg (sub_nonneg.mpr hab) hδ.le; linarith)
  have hleft : ∫ r in a..p, φ r ≤ Real.log (1 + (b - a) / δ) := by
    rcases hap.eq_or_lt with hpa | hpa
    · rw [← hpa, intervalIntegral.integral_same]
      exact hlog_nn
    · have hax : a < x₀ - δ :=
        (lt_max_iff.mp (hpa.trans_le (min_le_right b _))).resolve_left (lt_irrefl a)
      have hp_le : p ≤ x₀ - δ := (min_le_right b _).trans (max_eq_right hax.le).le
      have hcongr : ∫ r in a..p, φ r = ∫ r in a..p, (x₀ - r)⁻¹ :=
        intervalIntegral.integral_congr_Ioo_of_le hap fun r hr ↦ by
          have hr_ge : δ ≤ x₀ - r := by linarith [hr.2]
          have habs : |r - x₀| = x₀ - r := by
            rw [abs_sub_comm, abs_of_pos (hδ.trans_le hr_ge)]
          dsimp only [φ]
          simp only [habs, hr_ge, ↓reduceIte, one_div]
      rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) x₀,
        integral_inv_of_pos (by linarith) (by linarith)]
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      have hquot : (x₀ - a) / (x₀ - p) = 1 + (p - a) / (x₀ - p) := by
        have hne : x₀ - p ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [hquot]
      refine add_le_add le_rfl (div_le_div₀ ?_ ?_ hδ ?_) <;> linarith
  have hmid : ∫ r in p..q, φ r = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hpq (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_,
      intervalIntegral.integral_zero]
    have hx_lo : x₀ - δ < r := by
      have hmax_lt : max a (x₀ - δ) < b := by
        by_contra! hle
        have hp_eq : p = b := min_eq_left hle
        linarith [hr.1, hr.2.trans_le hqb]
      have hp_eq : p = max a (x₀ - δ) := min_eq_right hmax_lt.le
      linarith [le_max_right a (x₀ - δ), hr.1]
    have hx_hi : r < x₀ + δ := by
      have hlt_max : a < max a (x₀ + δ) :=
        lt_of_le_of_lt hap (hr.1.trans (hr.2.trans_le (min_le_right _ _)))
      have hmax_eq : max a (x₀ + δ) = x₀ + δ :=
        max_eq_right ((lt_max_iff.mp hlt_max).resolve_left (lt_irrefl a)).le
      have hq_le : q ≤ x₀ + δ := (min_le_right b _).trans hmax_eq.le
      linarith [hr.2]
    have hlt : |r - x₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    simp [φ, not_le.mpr hlt]
  have hright : ∫ r in q..b, φ r ≤ Real.log (1 + (b - a) / δ) := by
    rcases hqb.eq_or_lt with hbq | hbq
    · rw [hbq, intervalIntegral.integral_same]
      exact hlog_nn
    · have hq_ge : x₀ + δ ≤ q := by
        have hmax_lt : max a (x₀ + δ) < b := by
          by_contra! hle
          have hq_eq : q = b := min_eq_left hle
          linarith
        exact (le_max_right a (x₀ + δ)).trans_eq (min_eq_right hmax_lt.le).symm
      have hcongr : ∫ r in q..b, φ r = ∫ r in q..b, (r - x₀)⁻¹ :=
        intervalIntegral.integral_congr_Ioo_of_le hqb fun r hr ↦ by
          have hr_ge : δ ≤ r - x₀ := by linarith [hr.1]
          have habs : |r - x₀| = r - x₀ := abs_of_pos (hδ.trans_le hr_ge)
          dsimp only [φ]
          simp only [habs, hr_ge, ↓reduceIte, one_div]
      rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) x₀,
        integral_inv_of_pos (by linarith) (by linarith)]
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      have hquot : (b - x₀) / (q - x₀) = 1 + (b - q) / (q - x₀) := by
        have hne : q - x₀ ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [hquot]
      refine add_le_add le_rfl (div_le_div₀ ?_ ?_ hδ ?_) <;> linarith [hap, hpq]
  change ∫ r in a..b, φ r ≤ 2 * Real.log (1 + (b - a) / δ)
  linarith

/-- Dyadic $L^1$ estimate for `Complex.truncatedCauchyRadialSum`: when `w` is non-negative on `S`
and `0 < δ`, the integral over `[2 ^ m, 2 ^ (m + 1)]` is at most
`2 * (∑ a ∈ S, w a) * Real.log (1 + 2 ^ m / δ)`. -/
theorem integral_truncatedCauchyRadialSum_le (m : ℕ) (S : Finset ℂ) {w : ℂ → ℝ}
    (hw : ∀ a ∈ S, 0 ≤ w a) {δ : ℝ} (hδ : 0 < δ) :
    ∫ r in (2 : ℝ) ^ m..(2 : ℝ) ^ (m + 1), truncatedCauchyRadialSum S w δ r ≤
      2 * (∑ a ∈ S, w a) * Real.log (1 + (2 : ℝ) ^ m / δ) := by
  have hfun : ∀ r : ℝ, truncatedCauchyRadialSum S w δ r =
      ∑ a ∈ S, w a * (if δ ≤ |r - ‖a‖| then (1 : ℝ) / |r - ‖a‖| else 0) := fun r ↦ by
    rw [truncatedCauchyRadialSum_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · rw [mul_one_div]
    · rw [mul_zero]
  simp_rw [hfun]
  rw [intervalIntegral.integral_finsetSum fun a _ ↦
    (intervalIntegrable_singleTruncatedCauchy ‖a‖ 1 hδ _ _).const_mul (w a)]
  have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
    rw [pow_succ]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
  have hsub : (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m = (2 : ℝ) ^ m := by
    rw [pow_succ]; ring
  calc
    ∑ a ∈ S, ∫ r in (2 : ℝ) ^ m..(2 : ℝ) ^ (m + 1),
        w a * (if δ ≤ |r - ‖a‖| then (1 : ℝ) / |r - ‖a‖| else 0)
        = ∑ a ∈ S, w a * ∫ r in (2 : ℝ) ^ m..(2 : ℝ) ^ (m + 1),
            (if δ ≤ |r - ‖a‖| then (1 : ℝ) / |r - ‖a‖| else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ intervalIntegral.integral_const_mul _ _
    _ ≤ ∑ a ∈ S, w a * (2 * Real.log (1 + (2 : ℝ) ^ m / δ)) := by
          refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (hw a ha)
          simpa [hsub] using integral_singleTruncatedCauchy_le ‖a‖ hδ hpow
    _ = 2 * (∑ a ∈ S, w a) * Real.log (1 + (2 : ℝ) ^ m / δ) := by
          rw [← Finset.sum_mul]; ring

/-- Dyadic Markov exclusion on `[2 ^ m, 2 ^ (m + 1)]`: for any finite set `S ⊂ ℂ` and
non-negative weights `w` on `S`, there exists a measurable set `E ⊆ [2 ^ m, 2 ^ (m + 1)]` with
`volume E ≤ ENNReal.ofReal (3 * 2 ^ m / (m + 1) ^ 2)` and
`logMeasure E ≤ ENNReal.ofReal (3 / (m + 1) ^ 2)` outside which every `r ∈ [2 ^ m, 2 ^ (m + 1)]`
avoids all `‖a‖` by at least `δ_m` and controls both `truncatedCauchyRadialSum S w δ_m r` and
`∑ a ∈ S, w a / ‖z - a‖` uniformly on `‖z‖ = r`. -/
theorem exists_measurableSet_dyadic_cauchy_markov (m : ℕ) (S : Finset ℂ) {w : ℂ → ℝ}
    (hw : ∀ a ∈ S, 0 ≤ w a) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) ∧
      MeasureTheory.volume E ≤ ENNReal.ofReal (3 * (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) ∧
      MeasureTheory.logMeasure E ≤ ENNReal.ofReal (3 / ((m : ℝ) + 1) ^ 2) ∧
      ∀ r ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), r ∉ E →
        let δ : ℝ := (2 : ℝ) ^ m / (((m : ℝ) + 1) ^ 2 * ((S.card : ℝ) + 1))
        let W : ℝ := ∑ a ∈ S, w a
        let M : ℝ := 2 * ((m : ℝ) + 1) ^ 2 * W / (2 : ℝ) ^ m *
          Real.log (1 + ((m : ℝ) + 1) ^ 2 * ((S.card : ℝ) + 1))
        (∀ a ∈ S, δ ≤ |r - ‖a‖|) ∧
        truncatedCauchyRadialSum S w δ r ≤ M ∧
        ∀ z : ℂ, ‖z‖ = r → (∑ a ∈ S, w a / ‖z - a‖) ≤ M := by
  let δ : ℝ := (2 : ℝ) ^ m / (((m : ℝ) + 1) ^ 2 * ((S.card : ℝ) + 1))
  let W : ℝ := ∑ a ∈ S, w a
  let M : ℝ := 2 * ((m : ℝ) + 1) ^ 2 * W / (2 : ℝ) ^ m *
    Real.log (1 + ((m : ℝ) + 1) ^ 2 * ((S.card : ℝ) + 1))
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hm1_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  have hlog_pos : 0 < Real.log (1 + ((m : ℝ) + 1) ^ 2 * ((S.card : ℝ) + 1)) := by
    refine Real.log_pos ?_
    have hmul_pos : 0 < ((m : ℝ) + 1) ^ 2 * ((S.card : ℝ) + 1) := mul_pos hm1_pos hcard_pos
    linarith
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  let I : Set ℝ := Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))
  let B : Set ℝ := I ∩ ⋃ a ∈ S, Set.Ioo (‖a‖ - δ) (‖a‖ + δ)
  let F : Set ℝ := {r ∈ I | M < truncatedCauchyRadialSum S w δ r}
  have hB_meas : MeasurableSet B :=
    measurableSet_Icc.inter (MeasurableSet.biUnion S.countable_toSet fun _ _ ↦ measurableSet_Ioo)
  have hsum_meas : Measurable (truncatedCauchyRadialSum S w δ) := by
    have hfun : truncatedCauchyRadialSum S w δ =
        fun r : ℝ ↦ ∑ a ∈ S, if δ ≤ |r - ‖a‖| then w a / |r - ‖a‖| else 0 := by
      ext r; exact truncatedCauchyRadialSum_def S w δ r
    rw [hfun]
    exact Finset.measurable_sum S fun a _ ↦
      Measurable.ite
        (measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable)
        (measurable_const.div (continuous_id.sub continuous_const).abs.measurable) measurable_const
  have hF_meas : MeasurableSet F :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const hsum_meas)
  have hB_vol : volume B ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) := by
    have h1 : volume B ≤ volume (⋃ a ∈ S, Set.Ioo (‖a‖ - δ) (‖a‖ + δ)) :=
      measure_mono Set.inter_subset_right
    have h2 : volume (⋃ a ∈ S, Set.Ioo (‖a‖ - δ) (‖a‖ + δ)) ≤
        ∑ a ∈ S, volume (Set.Ioo (‖a‖ - δ) (‖a‖ + δ)) :=
      measure_biUnion_finset_le S fun a ↦ Set.Ioo (‖a‖ - δ) (‖a‖ + δ)
    have h3 : (∑ a ∈ S, volume (Set.Ioo (‖a‖ - δ) (‖a‖ + δ))) =
        ENNReal.ofReal ((S.card : ℝ) * (2 * δ)) := by
      have hterm : ∀ a : ℂ, volume (Set.Ioo (‖a‖ - δ) (‖a‖ + δ)) = ENNReal.ofReal (2 * δ) :=
        fun a ↦ by rw [Real.volume_Ioo]; congr 1; ring
      simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h4 : (S.card : ℝ) * (2 * δ) ≤ 2 * (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2 := by
      have hcard_le : (S.card : ℝ) / ((S.card : ℝ) + 1) ≤ 1 :=
        (div_le_one hcard_pos).mpr (by linarith)
      have hcalc : (S.card : ℝ) * (2 * δ) =
          ((S.card : ℝ) / ((S.card : ℝ) + 1)) * (2 * (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) := by
        dsimp only [δ]; field_simp [hm1_pos.ne', hcard_pos.ne']
      rw [hcalc]
      exact mul_le_of_le_one_left (by positivity) hcard_le
    exact (h1.trans h2).trans (h3.symm ▸ ENNReal.ofReal_le_ofReal h4)
  have hF_vol : volume F ≤ ENNReal.ofReal ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) := by
    rcases hW_nn.eq_or_lt with hW0 | hW_pos
    · have hw0 : ∀ a ∈ S, w a = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm
      have hM0 : M = 0 := by dsimp only [M]; rw [← hW0]; ring
      have hF_emp : F = ∅ := by
        ext r; simp only [F, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
          not_lt]
        intro _
        rw [hM0, truncatedCauchyRadialSum_def]
        exact le_of_eq (Finset.sum_eq_zero fun a ha ↦ by split_ifs <;> simp [hw0 a ha])
      rw [hF_emp, measure_empty]
      exact bot_le
    · have hM_pos : 0 < M := by dsimp only [M]; positivity
      let μ : Measure ℝ := volume.restrict I
      let G : Set ℝ := {r : ℝ | M ≤ truncatedCauchyRadialSum S w δ r}
      have hF_sub : F ⊆ I ∩ G := fun r ⟨hrI, hrM⟩ ↦ ⟨hrI, hrM.le⟩
      have hvol_le : volume F ≤ μ G := by
        calc volume F ≤ volume (I ∩ G) := measure_mono hF_sub
          _ = μ G := by rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm]
      have hμ_fin : μ G ≠ ∞ := by
        refine ne_top_of_le_ne_top
          (b := volume I) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) ?_
        exact (measure_mono (Set.subset_univ G)).trans_eq (Measure.restrict_apply_univ I)
      have hint_I : Integrable (truncatedCauchyRadialSum S w δ) μ := by
        rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Icc_of_le]
        · exact intervalIntegrable_truncatedCauchyRadialSum S w hδ_pos _ _
        · rw [pow_succ]; linarith
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all μ fun r ↦ truncatedCauchyRadialSum_nonneg S hw δ r) hint_I M
      have hint_eq : ∫ r, truncatedCauchyRadialSum S w δ r ∂μ =
          ∫ r in (2 : ℝ) ^ m..(2 : ℝ) ^ (m + 1), truncatedCauchyRadialSum S w δ r := by
        have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; linarith
        rw [intervalIntegral.integral_of_le hpow, ← integral_Icc_eq_integral_Ioc]
      have h2m_div : (2 : ℝ) ^ m / δ = ((m : ℝ) + 1) ^ 2 * ((S.card : ℝ) + 1) := by
        dsimp only [δ]; field_simp [h2m_pos.ne', hm1_pos.ne', hcard_pos.ne']
      have hint_le : ∫ r, truncatedCauchyRadialSum S w δ r ∂μ ≤
          M * ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) := by
        rw [hint_eq]
        refine (integral_truncatedCauchyRadialSum_le m S hw hδ_pos).trans_eq ?_
        rw [h2m_div]; dsimp only [M, W]
        field_simp [h2m_pos.ne', hm1_pos.ne']
      have hreal_le : μ.real G ≤ (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2 :=
        le_of_mul_le_mul_left (hmarkov.trans hint_le) hM_pos
      calc volume F ≤ μ G := hvol_le
        _ = ENNReal.ofReal (μ.real G) := by rw [measureReal_def, ENNReal.ofReal_toReal hμ_fin]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) := ENNReal.ofReal_le_ofReal hreal_le
  have hvolE : volume (B ∪ F) ≤ ENNReal.ofReal (3 * (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) := by
    refine (measure_union_le B F).trans ((add_le_add hB_vol hF_vol).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  refine ⟨B ∪ F, hB_meas.union hF_meas, Set.union_subset Set.inter_subset_left fun _ hr ↦ hr.1,
    hvolE, ?_, ?_⟩
  · have hE_meas : MeasurableSet (B ∪ F) := hB_meas.union hF_meas
    have hE_sub : B ∪ F ⊆ I := Set.union_subset Set.inter_subset_left fun _ hr ↦ hr.1
    rw [logMeasure_def, withDensity_apply _ hE_meas, Measure.restrict_restrict hE_meas]
    have hmono1 : ∫⁻ r in (B ∪ F) ∩ Set.Ici (2 : ℝ), ENNReal.ofReal r⁻¹ ≤
        ∫⁻ _ in (B ∪ F) ∩ Set.Ici (2 : ℝ), ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) := by
      refine setLIntegral_mono' (hE_meas.inter measurableSet_Ici) fun r hr ↦ ?_
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ h2m_pos (hE_sub hr.1).1)
    have hconst : ∫⁻ _ in (B ∪ F) ∩ Set.Ici (2 : ℝ), ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) =
        ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) * volume ((B ∪ F) ∩ Set.Ici (2 : ℝ)) := by
      rw [setLIntegral_const]
    have hmul_le : ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) * volume ((B ∪ F) ∩ Set.Ici (2 : ℝ)) ≤
        ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal (3 * (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) :=
      mul_le_mul' le_rfl ((measure_mono Set.inter_subset_left).trans hvolE)
    refine (hmono1.trans (hconst.trans_le hmul_le)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [h2m_pos.ne']
  · intro r hrI hrE
    have hrB : r ∉ B := fun h ↦ hrE (Or.inl h)
    have hrF : r ∉ F := fun h ↦ hrE (Or.inr h)
    have hdist : ∀ a ∈ S, δ ≤ |r - ‖a‖| := by
      intro a ha
      by_contra! hlt
      have hmem : r ∈ Set.Ioo (‖a‖ - δ) (‖a‖ + δ) := by
        obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp hlt
        exact ⟨by linarith, by linarith⟩
      exact hrB ⟨hrI, Set.mem_biUnion ha hmem⟩
    have hsum_le : truncatedCauchyRadialSum S w δ r ≤ M := by
      by_contra! hlt
      exact hrF ⟨hrI, hlt⟩
    refine ⟨hdist, hsum_le, fun z hz ↦ ?_⟩
    refine le_trans (Finset.sum_le_sum fun a ha ↦ ?_)
      (truncatedCauchyRadialSum_apply S w δ r ▸ hsum_le)
    have hrev : |r - ‖a‖| ≤ ‖z - a‖ := by
      rw [← hz]; exact abs_norm_sub_norm_le z a
    have ha_ge : δ ≤ |r - ‖a‖| := hdist a ha
    have hdiv : w a / ‖z - a‖ ≤ w a / |r - ‖a‖| :=
      div_le_div_of_nonneg_left (hw a ha) (hδ_pos.trans_le ha_ge) hrev
    simpa [ha_ge] using hdiv

end Complex

namespace MeasureTheory

/-- Any predicate holding eventually along `Filter.codiscrete ℂ` fails on at most countably many
points of `ℂ`. -/
theorem countable_setOf_not_of_eventually_codiscrete {P : ℂ → Prop}
    (hP : ∀ᶠ z in Filter.codiscrete ℂ, P z) : {z : ℂ | ¬ P z}.Countable := by
  have hunion : {z : ℂ | ¬ P z} =
      ⋃ n : ℕ, (Metric.closedBall (0 : ℂ) (n : ℝ) \ {z : ℂ | P z}) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ let ⟨n, hn⟩ := exists_nat_ge ‖z‖; ⟨n, hn, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  rw [hunion]
  refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
  exact (isCompact_closedBall (0 : ℂ) (n : ℝ)).finite_sdiff_of_mem_codiscreteWithin
    (Filter.codiscreteWithin_mono (Set.subset_univ _) hP)

/-- The radial image `{‖z‖ | ¬ P z}` of the failure set of an eventually codiscrete predicate on
`ℂ` has Lebesgue measure zero. -/
theorem volume_norm_image_eq_zero_of_eventually_codiscrete {P : ℂ → Prop}
    (hP : ∀ᶠ z in Filter.codiscrete ℂ, P z) :
    MeasureTheory.volume ((fun z : ℂ ↦ ‖z‖) '' {z : ℂ | ¬ P z}) = 0 :=
  ((countable_setOf_not_of_eventually_codiscrete hP).image _).measure_zero volume

/-- The radial image `{‖z‖ | ¬ P z}` of the failure set of an eventually codiscrete predicate on
`ℂ` has finite logarithmic measure. -/
theorem hasFiniteLogMeasure_norm_image_of_eventually_codiscrete {P : ℂ → Prop}
    (hP : ∀ᶠ z in Filter.codiscrete ℂ, P z) :
    HasFiniteLogMeasure ((fun z : ℂ ↦ ‖z‖) '' {z : ℂ | ¬ P z}) :=
  hasFiniteLogMeasure_of_volume_lt_top
    ((volume_norm_image_eq_zero_of_eventually_codiscrete hP).symm ▸ ENNReal.zero_lt_top)

end MeasureTheory
