/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Robust.TrimmedMean.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Moments.Bernstein.Basic
import TauCeti.Probability.Moments.Bernstein.Freedman
import TauCeti.Probability.Moments.Bernstein.Maximal
import TauCeti.Probability.Moments.Bernstein.Moment
import TauCeti.Probability.Moments.Chebyshev

/-!
# Univariate Trimmed Mean: Indicator Tail Bounds, Population Quantiles, and Clipped Means

This module establishes the probabilistic prerequisites for the Lugosi–Mendelson trimmed mean
estimator: upper and lower Bernstein indicator sum concentration inequalities, Chebyshev outer
quantile bounds and second-moment inner quantile bounds for real laws, bias and variance bounds
for interval-clipped random variables, and finite-sample concentration of empirical averages of
clipped i.i.d. observations.

## Main declarations

* `ProbabilityTheory.measureReal_sum_indicator_ge_le`,
  `ProbabilityTheory.measureReal_sum_indicator_le_three_quarters_le`: one-sided Bernstein
  concentration inequalities for sums of independent indicator events.
* `ProbabilityTheory.quantile_lower_outer_ge`, `ProbabilityTheory.quantile_upper_outer_le`,
  `ProbabilityTheory.quantile_lower_inner_le`, `ProbabilityTheory.quantile_upper_inner_ge`:
  Chebyshev outer and first/second-moment inner bounds on population quantiles.
* `ProbabilityTheory.abs_integral_clipInterval_sub_le`,
  `ProbabilityTheory.integral_clipInterval_sub_sq_le`,
  `ProbabilityTheory.measureReal_abs_avg_clipInterval_sub_gt_le`: bias, variance, and Bernstein
  concentration bounds for empirical averages of interval-clipped i.i.d. random variables.

## References

* Sreejeet Maity, Aritra Mitra, *Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal
  Rates*, arXiv:2509.08933 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Indicator Bernstein inequalities and Cauchy–Schwarz tail integral bound -/

section IndicatorAndCauchy

private lemma integral_abs_mul_indicator_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hW : MemLp W 2 P) (hvar : ∫ ω, W ω ^ 2 ∂P ≤ σ ^ 2)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω in A, |W ω| ∂P ≤ σ * Real.sqrt (P.real A) := by
  have hW_abs : Integrable (fun ω ↦ |W ω|) P := (hW.integrable one_le_two).abs
  have hW2 : Integrable (fun ω ↦ W ω ^ 2) P := hW.integrable_sq
  have hquad : ∀ t : ℝ, 0 < t → 2 * t * ∫ ω in A, |W ω| ∂P ≤ t ^ 2 * σ ^ 2 + P.real A := by
    intro t _
    have hpt : ∀ ω, 2 * t * (A.indicator (fun ω ↦ |W ω|) ω) ≤
        t ^ 2 * W ω ^ 2 + A.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω]; nlinarith [sq_nonneg (t * |W ω| - 1), sq_abs (W ω)]
      · simp only [Set.indicator_of_notMem hω, mul_zero, add_zero]; positivity
    have hint := integral_mono ((hW_abs.indicator hA).const_mul (2 * t))
      ((hW2.const_mul (t ^ 2)).add ((integrable_const 1).indicator hA)) hpt
    have hadd : ∫ x, ((fun x ↦ t ^ 2 * W x ^ 2) + A.indicator fun _ ↦ (1 : ℝ)) x ∂P =
        t ^ 2 * ∫ x, W x ^ 2 ∂P + P.real A := by
      simp_rw [Pi.add_apply]
      rw [integral_add (hW2.const_mul (t ^ 2)) ((integrable_const 1).indicator hA),
        integral_const_mul, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
    rw [integral_const_mul, integral_indicator hA, hadd] at hint
    linarith [mul_le_mul_of_nonneg_left hvar (sq_nonneg t)]
  have hI_nonneg : 0 ≤ ∫ ω in A, |W ω| ∂P := setIntegral_nonneg hA fun ω _ ↦ abs_nonneg (W ω)
  rcases eq_or_lt_of_le measureReal_nonneg with hP0 | hP_pos
  · rw [← hP0, Real.sqrt_zero, mul_zero]; by_contra hlt; push Not at hlt
    obtain ⟨t, ht0, _⟩ := exists_pos_mul_lt hlt (σ ^ 2 + 1)
    have hq := hquad t ht0; rw [← hP0, add_zero] at hq
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : σ ^ 2 ≤ σ ^ 2 + 1) (sq_nonneg t)]
  · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · rw [zero_mul]; by_contra hlt; push Not at hlt
      set t := P.real A / (∫ ω in A, |W ω| ∂P)
      have hq := hquad t (div_pos hP_pos hlt)
      have hmul : t * ∫ ω in A, |W ω| ∂P = P.real A := div_mul_cancel₀ _ hlt.ne'
      nlinarith
    · set t := Real.sqrt (P.real A) / σ
      have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hP_pos) hσ_pos
      have hq := hquad t ht_pos
      have hsq : t ^ 2 * σ ^ 2 = P.real A := by
        dsimp [t]; rw [div_pow, Real.sq_sqrt measureReal_nonneg]; field_simp
      have hdiv : 2 * t * (σ * Real.sqrt (P.real A)) = 2 * P.real A := by
        dsimp [t]
        have hsq2 : Real.sqrt (P.real A) ^ 2 = P.real A := Real.sq_sqrt measureReal_nonneg
        calc 2 * (Real.sqrt (P.real A) / σ) * (σ * Real.sqrt (P.real A))
            = 2 * (Real.sqrt (P.real A) ^ 2) := by field_simp
          _ = 2 * P.real A := by rw [hsq2]
      by_contra hlt; push Not at hlt
      have hlt2 : 2 * t * (σ * Real.sqrt (P.real A)) < 2 * t * ∫ ω in A, |W ω| ∂P :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      linarith

private lemma measureReal_sum_signed_indicator_ge_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → α}
    (hindep : iIndepFun Y P) (hY : ∀ i, Measurable (Y i))
    {S : Fin n → Set α} (hS : ∀ i, MeasurableSet (S i))
    [∀ i, DecidablePred (· ∈ S i)] (s t : ℝ) (hs : |s| ≤ 1) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ i : Fin n,
      s * ((if Y i ω ∈ S i then (1 : ℝ) else 0) - P.real {ω' | Y i ω' ∈ S i})} ≤
      Real.exp (-t ^ 2 / (2 * ((∑ i : Fin n, P.real {ω | Y i ω ∈ S i}) + t / 3))) := by
  let p : Fin n → ℝ := fun i ↦ P.real {ω | Y i ω ∈ S i}
  let ind : Fin n → Ω → ℝ := fun i ω ↦ if Y i ω ∈ S i then (1 : ℝ) else 0
  let g : Fin n → Ω → ℝ := fun i ω ↦ s * (ind i ω - p i)
  have hind_meas : ∀ i, Measurable (ind i) :=
    fun i ↦ Measurable.ite ((hY i) (hS i)) measurable_const measurable_const
  have hind_int : ∀ i, Integrable (ind i) P :=
    fun i ↦ Integrable.of_bound (hind_meas i).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by dsimp [ind]; split_ifs <;> norm_num)
  have hind_mean : ∀ i, ∫ ω, ind i ω ∂P = p i := fun i ↦ by
    have heq : ind i = (Y i ⁻¹' S i).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [ind, Set.indicator]
    rw [heq, integral_indicator ((hY i) (hS i)), setIntegral_const, smul_eq_mul, mul_one]; rfl
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ measurable_const.mul ((hind_meas i).sub_const _)
  have hg_indep : iIndepFun g P := hindep.comp
    (fun i a ↦ s * ((if a ∈ S i then (1 : ℝ) else 0) - p i))
    (fun i ↦
      measurable_const.mul ((Measurable.ite (hS i) measurable_const measurable_const).sub_const _))
  have hP1 : P.real Set.univ = 1 := probReal_univ (μ := P)
  have hg_bound : ∀ i ω, |g i ω| ≤ 1 := fun i ω ↦ by
    have hp0 : 0 ≤ p i := measureReal_nonneg
    have hp1 : p i ≤ 1 := hP1 ▸ measureReal_mono (Set.subset_univ _) (measure_ne_top P _)
    have hdiff : |ind i ω - p i| ≤ 1 := by
      dsimp [ind]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    calc |g i ω| = |s| * |ind i ω - p i| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hs hdiff (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hg_L2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (g i) 2 P := fun i _ ↦
    MemLp.of_bound (hg_meas i).aestronglyMeasurable 1 (.of_forall (hg_bound i))
  have hg_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, g i ω ∂P = 0 := fun i _ ↦ by
    rw [integral_const_mul, integral_sub (hind_int i) (integrable_const (p i)),
      hind_mean i, integral_const, hP1, one_smul, sub_self, mul_zero]
  have hbern := hg_indep.measureReal_sum_ge_le_of_ae_le hg_L2 hg_mean
    (fun i _ ↦ .of_forall fun ω ↦ (le_abs_self _).trans (hg_bound i ω)) ht
  have hv_le : ∑ i : Fin n, ∫ ω, g i ω ^ 2 ∂P ≤ ∑ i : Fin n, p i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hp0 : 0 ≤ p i := measureReal_nonneg
    have hp1 : p i ≤ 1 := hP1 ▸ measureReal_mono (Set.subset_univ _) (measure_ne_top P _)
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs]
    have hind_sq : ∀ ω, (ind i ω - p i) ^ 2 = (1 - 2 * p i) * ind i ω + p i ^ 2 := fun ω ↦ by
      dsimp [ind]; split_ifs <;> ring
    have hint_sq : ∫ ω, (ind i ω - p i) ^ 2 ∂P = p i - p i ^ 2 := by
      simp_rw [hind_sq]
      rw [integral_add ((hind_int i).const_mul _) (integrable_const _), integral_const_mul,
        hind_mean i, integral_const, hP1, one_smul]
      ring
    have hg_sq : ∫ ω, g i ω ^ 2 ∂P = s ^ 2 * (p i - p i ^ 2) := by
      have heq : (fun ω ↦ g i ω ^ 2) = (fun ω ↦ s ^ 2 * (ind i ω - p i) ^ 2) := by
        ext ω; dsimp [g]; ring
      rw [heq, integral_const_mul, hint_sq]
    nlinarith [sq_nonneg (p i), show 0 ≤ p i - p i ^ 2 by nlinarith]
  have hexp_le : Real.exp (-t ^ 2 / (2 * ((∑ i : Fin n, ∫ ω, g i ω ^ 2 ∂P) + 1 * t / 3))) ≤
      Real.exp (-t ^ 2 / (2 * ((∑ i : Fin n, p i) + t / 3))) := by
    rw [Real.exp_le_exp]
    have hv0 : 0 ≤ ∑ i : Fin n, ∫ ω, g i ω ^ 2 ∂P :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hden1 : 0 < 2 * ((∑ i : Fin n, ∫ ω, g i ω ^ 2 ∂P) + 1 * t / 3) := by positivity
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg t) hden1 (by linarith)
  exact hbern.trans hexp_le

/-- Upper Bernstein tail bound for sums of independent event indicators. -/
theorem measureReal_sum_indicator_ge_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → α}
    (hindep : iIndepFun Y P) (hY : ∀ i, Measurable (Y i))
    {S : Fin n → Set α} (hS : ∀ i, MeasurableSet (S i))
    [∀ i, DecidablePred (· ∈ S i)] {p_ub t : ℝ}
    (hp : ∀ i, P.real {ω | Y i ω ∈ S i} ≤ p_ub) (ht : 0 ≤ t) :
    P.real {ω | (n : ℝ) * p_ub + t ≤ ∑ i : Fin n, if Y i ω ∈ S i then (1 : ℝ) else 0} ≤
      Real.exp (-t ^ 2 / (2 * ((n : ℝ) * p_ub + t / 3))) := by
  have hbern := measureReal_sum_signed_indicator_ge_le hindep hY hS 1 t (by norm_num) ht
  have hsp : ∑ i : Fin n, P.real {ω | Y i ω ∈ S i} ≤ (n : ℝ) * p_ub := by
    calc ∑ i : Fin n, P.real {ω | Y i ω ∈ S i} ≤ ∑ _i : Fin n, p_ub :=
          Finset.sum_le_sum fun i _ ↦ hp i
      _ = (n : ℝ) * p_ub := by simp
  have hev : {ω | (n : ℝ) * p_ub + t ≤ ∑ i : Fin n, if Y i ω ∈ S i then (1 : ℝ) else 0} ⊆
      {ω | t ≤ ∑ i : Fin n,
        1 * ((if Y i ω ∈ S i then (1 : ℝ) else 0) - P.real {ω' | Y i ω' ∈ S i})} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, one_mul, Finset.sum_sub_distrib] at hω ⊢; linarith
  have hexp : Real.exp (-t ^ 2 / (2 * ((∑ i : Fin n, P.real {ω | Y i ω ∈ S i}) + t / 3))) ≤
      Real.exp (-t ^ 2 / (2 * ((n : ℝ) * p_ub + t / 3))) := by
    rw [Real.exp_le_exp]
    have hs0 : 0 ≤ ∑ i : Fin n, P.real {ω | Y i ω ∈ S i} :=
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hden1 : 0 < 2 * ((∑ i : Fin n, P.real {ω | Y i ω ∈ S i}) + t / 3) := by positivity
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg t) hden1 (by linarith)
  exact (measureReal_mono hev (measure_ne_top P _)).trans (hbern.trans hexp)

/-- Lower Bernstein tail bound at three-quarters of the expected count for independent
indicators. -/
theorem measureReal_sum_indicator_le_three_quarters_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → α}
    (hindep : iIndepFun Y P) (hY : ∀ i, Measurable (Y i))
    {S : Fin n → Set α} (hS : ∀ i, MeasurableSet (S i))
    [∀ i, DecidablePred (· ∈ S i)] {p_lb : ℝ}
    (hp0 : 0 ≤ p_lb) (hp : ∀ i, p_lb ≤ P.real {ω | Y i ω ∈ S i}) :
    P.real {ω | ∑ i : Fin n, (if Y i ω ∈ S i then (1 : ℝ) else 0) ≤
        (3 / 4 : ℝ) * (n : ℝ) * p_lb} ≤
      Real.exp (-(3 / 104 : ℝ) * ((n : ℝ) * p_lb)) := by
  set μS := ∑ i : Fin n, P.real {ω | Y i ω ∈ S i}
  have hμS_ge : (n : ℝ) * p_lb ≤ μS := by
    calc (n : ℝ) * p_lb = ∑ _i : Fin n, p_lb := by simp
      _ ≤ μS := Finset.sum_le_sum fun i _ ↦ hp i
  have hnp0 : 0 ≤ (n : ℝ) * p_lb := mul_nonneg (Nat.cast_nonneg n) hp0
  set t := μS - (3 / 4 : ℝ) * (n : ℝ) * p_lb
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hbern := measureReal_sum_signed_indicator_ge_le hindep hY hS (-1) t (by norm_num) ht0
  have hev : {ω | ∑ i : Fin n, (if Y i ω ∈ S i then (1 : ℝ) else 0) ≤
        (3 / 4 : ℝ) * (n : ℝ) * p_lb} ⊆
      {ω | t ≤ ∑ i : Fin n,
        (-1) * ((if Y i ω ∈ S i then (1 : ℝ) else 0) - P.real {ω' | Y i ω' ∈ S i})} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, neg_one_mul, neg_sub, Finset.sum_sub_distrib] at hω ⊢
    dsimp [t, μS]; linarith
  have hexp : Real.exp (-t ^ 2 / (2 * (μS + t / 3))) ≤
      Real.exp (-(3 / 104 : ℝ) * ((n : ℝ) * p_lb)) := by
    rw [Real.exp_le_exp]
    rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
    · have hnp_eq : (n : ℝ) * p_lb = 0 := by dsimp [t] at ht_eq; linarith
      simp [← ht_eq, hnp_eq]
    · have hden_pos : 0 < 2 * (μS + t / 3) := by
        have : 0 ≤ μS := le_trans hnp0 hμS_ge; positivity
      rw [neg_div, neg_mul, neg_le_neg_iff]
      set c := (1 / 4 : ℝ) * μS
      have hc0 : 0 ≤ c := by dsimp [c]; linarith
      have hct : c ≤ t := by dsimp [c, t]; linarith
      have hnum : (3 / 104 : ℝ) * ((n : ℝ) * p_lb) * (2 * (μS + t / 3)) ≤ t ^ 2 := by
        have h1 : (3 / 104 : ℝ) * ((n : ℝ) * p_lb) * (2 * (μS + t / 3)) ≤
            (3 / 104 : ℝ) * μS * (2 * (μS + t / 3)) := by gcongr
        have h2 : (3 / 104 : ℝ) * μS * (2 * (μS + t / 3)) =
            (12 / 13 : ℝ) * c ^ 2 + (1 / 13 : ℝ) * c * t := by dsimp [c]; ring
        have h3 : (12 / 13 : ℝ) * c ^ 2 + (1 / 13 : ℝ) * c * t ≤ t ^ 2 := by
          nlinarith [sq_nonneg (t - c), mul_nonneg hc0 ht0]
        linarith
      have hdiv_eq : (3 / 104 : ℝ) * ((n : ℝ) * p_lb) =
          ((3 / 104 : ℝ) * ((n : ℝ) * p_lb) * (2 * (μS + t / 3))) / (2 * (μS + t / 3)) :=
        (mul_div_cancel_right₀ _ hden_pos.ne').symm
      exact hdiv_eq.trans_le (div_le_div_of_nonneg_right hnum hden_pos.le)
  exact (measureReal_mono hev (measure_ne_top P _)).trans (hbern.trans hexp)

end IndicatorAndCauchy

/-! ### Population quantile outer and inner moment bounds -/

section PopulationQuantiles

private lemma measureReal_lt_quantile_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {u : ℝ} (hu0 : 0 < u) : P.real {ω | X₀ ω < (P.map X₀).quantile u} ≤ u := by
  have : IsProbabilityMeasure (P.map X₀) :=
    ⟨by rw [Measure.map_apply hX₀ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h := @Measure.measureReal_Iio_quantile_le u (P.map X₀) inferInstance hu0
  rwa [measureReal_def, Measure.map_apply hX₀ measurableSet_Iio] at h

private lemma le_measureReal_le_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {u : ℝ} (hu1 : u < 1) : u ≤ P.real {ω | X₀ ω ≤ (P.map X₀).quantile u} := by
  have h := Measure.le_cdf_quantile (P.map X₀) hu1
  rwa [cdf_eq_real, measureReal_def, Measure.map_apply hX₀ measurableSet_Iic] at h

private lemma one_sub_le_measureReal_quantile_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {u : ℝ} (hu0 : 0 < u) : 1 - u ≤ P.real {ω | (P.map X₀).quantile u ≤ X₀ ω} := by
  have hc : {ω | (P.map X₀).quantile u ≤ X₀ ω} = {ω | X₀ ω < (P.map X₀).quantile u}ᶜ := by
    ext ω; simp
  have hs : MeasurableSet {ω | X₀ ω < (P.map X₀).quantile u} := hX₀ measurableSet_Iio
  have hP1 : P.real Set.univ = 1 := probReal_univ (μ := P)
  rw [hc, measureReal_compl (μ := P) hs, hP1]
  linarith [measureReal_lt_quantile_le (P := P) hX₀ hu0]

private lemma measureReal_quantile_lt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    {u : ℝ} (hu1 : u < 1) : P.real {ω | (P.map X₀).quantile u < X₀ ω} ≤ 1 - u := by
  have hc : {ω | (P.map X₀).quantile u < X₀ ω} = {ω | X₀ ω ≤ (P.map X₀).quantile u}ᶜ := by
    ext ω; simp
  have hs : MeasurableSet {ω | X₀ ω ≤ (P.map X₀).quantile u} := hX₀ measurableSet_Iic
  have hP1 : P.real Set.univ = 1 := probReal_univ (μ := P)
  rw [hc, measureReal_compl (μ := P) hs, hP1]
  linarith [le_measureReal_le_quantile (P := P) hX₀ hu1]

private lemma chebyshev_tail_lt_quarter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hL2 : MemLp X₀ 2 P)
    {μ σ ζ c : ℝ} (hσ : 0 ≤ σ) (hvar : ∫ ω, (X₀ ω - μ) ^ 2 ∂P ≤ σ ^ 2)
    (hζ0 : 0 < ζ) (hc_gt : (5 / 2 : ℝ) * σ / Real.sqrt ζ < c)
    {A : Set Ω} (hA : A ⊆ {ω | c ≤ ‖X₀ ω - μ‖}) : P.real A < ζ / 4 := by
  have hc_pos : 0 < c := lt_of_le_of_lt (by positivity) hc_gt
  have hnorm_sq : Integrable (fun ω ↦ ‖X₀ ω - μ‖ ^ 2) P := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (hL2.sub (memLp_const μ)).integrable_sq
  have hcheb := TauCeti.meas_ge_le_integral_sq_div_sq hnorm_sq hc_pos
  have hcheb_real : P.real {ω | c ≤ ‖X₀ ω - μ‖} ≤ (∫ ω, (X₀ ω - μ) ^ 2 ∂P) / c ^ 2 := by
    rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    simpa only [Real.norm_eq_abs, sq_abs] using hcheb
  have hdiv_lt : (∫ ω, (X₀ ω - μ) ^ 2 ∂P) / c ^ 2 < ζ / 4 := by
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · have h0 : ∫ ω, (X₀ ω - μ) ^ 2 ∂P ≤ 0 := by simpa using hvar
      linarith [div_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg c)]
    · have hsq_gt : (25 / 4 : ℝ) * σ ^ 2 / ζ < c ^ 2 := by
        have h1 := pow_lt_pow_left₀ hc_gt (by positivity) two_ne_zero
        have h2 : ((5 / 2 : ℝ) * σ / Real.sqrt ζ) ^ 2 = (25 / 4 : ℝ) * σ ^ 2 / ζ := by
          rw [div_pow, mul_pow, Real.sq_sqrt hζ0.le]; norm_num
        linarith
      have hdiv_eq : σ ^ 2 / ((25 / 4 : ℝ) * σ ^ 2 / ζ) = (4 / 25 : ℝ) * ζ := by
        have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ_pos.ne'
        have hζ_ne : ζ ≠ 0 := hζ0.ne'
        have hden : (25 / 4 : ℝ) * σ ^ 2 / ζ ≠ 0 := by positivity
        field_simp
      calc (∫ ω, (X₀ ω - μ) ^ 2 ∂P) / c ^ 2 ≤ σ ^ 2 / c ^ 2 :=
            div_le_div_of_nonneg_right hvar (sq_nonneg c)
        _ < σ ^ 2 / ((25 / 4 : ℝ) * σ ^ 2 / ζ) :=
            div_lt_div_of_pos_left (sq_pos_of_pos hσ_pos) (by positivity) hsq_gt
        _ = (4 / 25 : ℝ) * ζ := hdiv_eq
        _ < ζ / 4 := by linarith
  exact ((measureReal_mono hA (measure_ne_top P _)).trans hcheb_real).trans_lt hdiv_lt

/-- Chebyshev outer lower bound on `(P.map X₀).quantile (ζ / 4)`. -/
theorem quantile_lower_outer_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hL2 : MemLp X₀ 2 P) {μ σ ζ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∫ ω, (X₀ ω - μ) ^ 2 ∂P ≤ σ ^ 2) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) :
    μ - (5 / 2 : ℝ) * σ / Real.sqrt ζ ≤ (P.map X₀).quantile (ζ / 4) := by
  by_contra hlt; push Not at hlt
  set q := (P.map X₀).quantile (ζ / 4)
  have hlt_q := chebyshev_tail_lt_quarter hL2 hσ hvar hζ0
    (by linarith : (5 / 2 : ℝ) * σ / Real.sqrt ζ < μ - q)
    (A := {ω | X₀ ω ≤ q}) fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
      have hneg : -(X₀ ω - μ) ≤ |X₀ ω - μ| := neg_le_abs (X₀ ω - μ)
      linarith
  have hle_q : ζ / 4 ≤ P.real {ω | X₀ ω ≤ q} :=
    le_measureReal_le_quantile hX₀ (by linarith [hζ1] : ζ / 4 < 1)
  linarith

/-- Chebyshev outer upper bound on `(P.map X₀).quantile (1 - ζ / 4)`. -/
theorem quantile_upper_outer_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hL2 : MemLp X₀ 2 P) {μ σ ζ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∫ ω, (X₀ ω - μ) ^ 2 ∂P ≤ σ ^ 2) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) :
    (P.map X₀).quantile (1 - ζ / 4) ≤ μ + (5 / 2 : ℝ) * σ / Real.sqrt ζ := by
  by_contra hlt; push Not at hlt
  set q := (P.map X₀).quantile (1 - ζ / 4)
  have hlt_q := chebyshev_tail_lt_quarter hL2 hσ hvar hζ0
    (by linarith : (5 / 2 : ℝ) * σ / Real.sqrt ζ < q - μ)
    (A := {ω | q ≤ X₀ ω}) fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
      have hpos : X₀ ω - μ ≤ |X₀ ω - μ| := le_abs_self (X₀ ω - μ)
      linarith
  have hle_q : 1 - (1 - ζ / 4) ≤ P.real {ω | q ≤ X₀ ω} :=
    one_sub_le_measureReal_quantile_le hX₀ (by linarith [hζ1] : 0 < 1 - ζ / 4)
  linarith

private lemma inner_quantile_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P)
    {σ ζ d : ℝ} (hσ : 0 ≤ σ) (hd : 0 < d) (hmean : ∫ ω, W ω ∂P = 0)
    (hvar : ∫ ω, W ω ^ 2 ∂P ≤ σ ^ 2) (hζ : ζ ≤ 1 / 4)
    {A : Set Ω} (hA : MeasurableSet A) (hPA : P.real A ≤ 2 * ζ)
    (hAc : ∀ ω ∈ Aᶜ, d ≤ W ω) : d ≤ 2 * Real.sqrt 2 * σ * Real.sqrt ζ := by
  have hP1 : P.real Set.univ = 1 := probReal_univ (μ := P)
  have hPAc : 1 / 2 ≤ P.real Aᶜ := by rw [measureReal_compl (μ := P) hA, hP1]; linarith
  have hW_int : Integrable W P := hW.integrable one_le_two
  have hsum0 : (∫ ω in A, W ω ∂P) + (∫ ω in Aᶜ, W ω ∂P) = 0 := by
    rw [integral_add_compl hA hW_int, hmean]
  have hAc_lb : d * P.real Aᶜ ≤ ∫ ω in Aᶜ, W ω ∂P := by
    simpa only [setIntegral_const, smul_eq_mul, mul_comm (P.real Aᶜ)] using
      setIntegral_mono_on integrableOn_const hW_int.integrableOn hA.compl hAc
  have hA_ub : - ∫ ω in A, W ω ∂P ≤ ∫ ω in A, |W ω| ∂P := by
    rw [← integral_neg]
    exact setIntegral_mono_on hW_int.neg.integrableOn hW_int.abs.integrableOn hA
      fun ω _ ↦ neg_le_abs (W ω)
  have hcs := integral_abs_mul_indicator_le hσ hW hvar hA
  have hsqrt_le : σ * Real.sqrt (P.real A) ≤ σ * Real.sqrt (2 * ζ) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPA) hσ
  have hhalf : (1 / 2 : ℝ) * d ≤ d * P.real Aᶜ := by nlinarith
  have hmul2 : σ * Real.sqrt (2 * ζ) = Real.sqrt 2 * σ * Real.sqrt ζ := by
    rw [Real.sqrt_mul (by norm_num)]; ring
  linarith

/-- Second-moment inner upper bound on `(P.map X₀).quantile (2 * ζ)`. -/
theorem quantile_lower_inner_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hL2 : MemLp X₀ 2 P) {μ σ ζ : ℝ} (hσ : 0 ≤ σ)
    (hmean : ∫ ω, X₀ ω ∂P = μ) (hvar : ∫ ω, (X₀ ω - μ) ^ 2 ∂P ≤ σ ^ 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) :
    (P.map X₀).quantile (2 * ζ) ≤ μ + 2 * Real.sqrt 2 * σ * Real.sqrt ζ := by
  set q := (P.map X₀).quantile (2 * ζ)
  rcases le_or_gt q μ with hqμ | hμq
  · linarith [show 0 ≤ 2 * Real.sqrt 2 * σ * Real.sqrt ζ by positivity]
  · have hP1 : P.real Set.univ = 1 := probReal_univ (μ := P)
    have hmeanW : ∫ ω, (X₀ ω - μ) ∂P = 0 := by
      rw [integral_sub (hL2.integrable one_le_two) (integrable_const μ), hmean,
        integral_const, hP1, one_smul, sub_self]
    have hb := inner_quantile_moment_bound (hL2.sub (memLp_const μ)) hσ (sub_pos.mpr hμq)
      hmeanW hvar hζ1 (hX₀ measurableSet_Iio) (measureReal_lt_quantile_le hX₀ (by linarith))
      fun ω (hω : ω ∈ ({ω | X₀ ω < q} : Set Ω)ᶜ) ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
        dsimp only [Pi.sub_apply]; linarith
    linarith

/-- Second-moment inner lower bound on `(P.map X₀).quantile (1 - 2 * ζ)`. -/
theorem quantile_upper_inner_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hL2 : MemLp X₀ 2 P) {μ σ ζ : ℝ} (hσ : 0 ≤ σ)
    (hmean : ∫ ω, X₀ ω ∂P = μ) (hvar : ∫ ω, (X₀ ω - μ) ^ 2 ∂P ≤ σ ^ 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) :
    μ - 2 * Real.sqrt 2 * σ * Real.sqrt ζ ≤ (P.map X₀).quantile (1 - 2 * ζ) := by
  set q := (P.map X₀).quantile (1 - 2 * ζ)
  rcases le_or_gt μ q with hμq | hqμ
  · linarith [show 0 ≤ 2 * Real.sqrt 2 * σ * Real.sqrt ζ by positivity]
  · have hP1 : P.real Set.univ = 1 := probReal_univ (μ := P)
    have hmeanW : ∫ ω, (μ - X₀ ω) ∂P = 0 := by
      rw [integral_sub (integrable_const μ) (hL2.integrable one_le_two), hmean,
        integral_const, hP1, one_smul, sub_self]
    have hvarW : ∫ ω, (μ - X₀ ω) ^ 2 ∂P ≤ σ ^ 2 := by
      have heq : (fun ω ↦ (μ - X₀ ω) ^ 2) = (fun ω ↦ (X₀ ω - μ) ^ 2) := by ext ω; ring
      rwa [heq]
    have hPA : P.real {ω | q < X₀ ω} ≤ 2 * ζ := by
      have hlt_q := @measureReal_quantile_lt_le Ω _ P _ X₀ hX₀ (1 - 2 * ζ) (by linarith [hζ0])
      linarith
    have hb := inner_quantile_moment_bound ((memLp_const μ).sub hL2) hσ (sub_pos.mpr hqμ)
      hmeanW hvarW hζ1 (hX₀ measurableSet_Ioi) hPA
      fun ω (hω : ω ∈ ({ω | q < X₀ ω} : Set Ω)ᶜ) ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
        dsimp only [Pi.sub_apply]; linarith
    linarith

end PopulationQuantiles

/-! ### Bias, variance, and concentration of interval-clipped averages -/

section ClippedAverages

private lemma setIntegral_const_add_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P)
    {σ ζ : ℝ} (c : ℝ) (hσ : 0 ≤ σ) (hvar : ∫ ω, W ω ^ 2 ∂P ≤ σ ^ 2) (hζ : ζ ≤ 1 / 4)
    (hc_ub : c ≤ 2 * Real.sqrt 2 * σ * Real.sqrt ζ)
    {A : Set Ω} (hA : MeasurableSet A) (hPA : P.real A ≤ 2 * ζ) :
    ∫ ω, A.indicator (fun ω ↦ c + |W ω|) ω ∂P ≤ 2 * Real.sqrt 2 * σ * Real.sqrt ζ := by
  rw [integral_indicator hA,
    integral_add integrableOn_const (hW.integrable one_le_two).abs.integrableOn,
    setIntegral_const, smul_eq_mul, mul_comm (P.real A)]
  have hcs := integral_abs_mul_indicator_le hσ hW hvar hA
  have hsq : σ * Real.sqrt (P.real A) ≤ Real.sqrt 2 * σ * Real.sqrt ζ := by
    calc σ * Real.sqrt (P.real A) ≤ σ * Real.sqrt (2 * ζ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPA) hσ
      _ = Real.sqrt 2 * σ * Real.sqrt ζ := by rw [Real.sqrt_mul (by norm_num)]; ring
  have hprod : c * P.real A ≤ Real.sqrt 2 * σ * Real.sqrt ζ := by
    calc c * P.real A ≤ (2 * Real.sqrt 2 * σ * Real.sqrt ζ) * (2 * ζ) :=
          mul_le_mul hc_ub hPA measureReal_nonneg (by positivity)
      _ ≤ (2 * Real.sqrt 2 * σ * Real.sqrt ζ) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Real.sqrt 2 * σ * Real.sqrt ζ := by ring
  linarith

/-- Mean bias bound for an interval-clipped square-integrable random variable. -/
theorem abs_integral_clipInterval_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hL2 : MemLp X₀ 2 P) {μ σ ζ a b q₂ q₃ : ℝ} (hσ : 0 ≤ σ)
    (hmean : ∫ ω, X₀ ω ∂P = μ) (hvar : ∫ ω, (X₀ ω - μ) ^ 2 ∂P ≤ σ ^ 2)
    (hζ1 : ζ ≤ 1 / 4) (hab : a ≤ b)
    (haq₂ : a ≤ q₂) (hq₂_ub : q₂ ≤ μ + 2 * Real.sqrt 2 * σ * Real.sqrt ζ)
    (hPq₂ : P.real {ω | X₀ ω < q₂} ≤ 2 * ζ)
    (hq₃b : q₃ ≤ b) (hq₃_lb : μ - 2 * Real.sqrt 2 * σ * Real.sqrt ζ ≤ q₃)
    (hPq₃ : P.real {ω | q₃ < X₀ ω} ≤ 2 * ζ) :
    |∫ ω, clipInterval a b (X₀ ω) ∂P - μ| ≤ 4 * Real.sqrt 2 * σ * Real.sqrt ζ := by
  have hC_meas : Measurable (fun ω ↦ clipInterval a b (X₀ ω)) :=
    Measurable.clipInterval measurable_const measurable_const hX₀
  have hC_int : Integrable (fun ω ↦ clipInterval a b (X₀ ω)) P :=
    Integrable.of_bound hC_meas.aestronglyMeasurable (max |a| |b|)
      (.of_forall fun ω ↦ abs_clipInterval_le hab (X₀ ω))
  have hX₀_int : Integrable X₀ P := hL2.integrable one_le_two
  rw [← hmean, ← integral_sub hC_int hX₀_int]
  set A₁ : Set Ω := {ω | X₀ ω < q₂}; set A₂ : Set Ω := {ω | q₃ < X₀ ω}
  have hA₁ : MeasurableSet A₁ := hX₀ measurableSet_Iio
  have hA₂ : MeasurableSet A₂ := hX₀ measurableSet_Ioi
  have hW_L2 : MemLp (fun ω ↦ X₀ ω - μ) 2 P := hL2.sub (memLp_const μ)
  have hW_abs : Integrable (fun ω ↦ |X₀ ω - μ|) P := (hW_L2.integrable one_le_two).abs
  let g₁ : Ω → ℝ := A₁.indicator fun ω ↦ max (q₂ - μ) 0 + |X₀ ω - μ|
  let g₂ : Ω → ℝ := A₂.indicator fun ω ↦ max (μ - q₃) 0 + |X₀ ω - μ|
  have hg₁_int : Integrable g₁ P := ((integrable_const _).add hW_abs).indicator hA₁
  have hg₂_int : Integrable g₂ P := ((integrable_const _).add hW_abs).indicator hA₂
  have hpt : ∀ ω, |clipInterval a b (X₀ ω) - X₀ ω| ≤ g₁ ω + g₂ ω := fun ω ↦ by
    have hg₁_nn : 0 ≤ g₁ ω := Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
    have hg₂_nn : 0 ≤ g₂ ω := Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
    rcases lt_or_ge (X₀ ω) a with hxa | hax
    · rw [clipInterval_eq_left hxa.le, abs_of_pos (sub_pos.mpr hxa)]
      have h1 : a - X₀ ω ≤ g₁ ω := by
        dsimp only [g₁]; rw [Set.indicator_of_mem (lt_of_lt_of_le hxa haq₂)]
        linarith [(sub_le_sub_right haq₂ μ).trans (le_max_left (q₂ - μ) 0), neg_le_abs (X₀ ω - μ)]
      linarith
    · rcases le_or_gt (X₀ ω) b with hxb | hbx
      · rw [clipInterval_eq_self hax hxb, sub_self, abs_zero]; linarith
      · rw [clipInterval_eq_right hab hbx.le, abs_sub_comm, abs_of_pos (sub_pos.mpr hbx)]
        have h2 : X₀ ω - b ≤ g₂ ω := by
          dsimp only [g₂]; rw [Set.indicator_of_mem (lt_of_le_of_lt hq₃b hbx)]
          linarith [(sub_le_sub_left hq₃b μ).trans (le_max_left (μ - q₃) 0), le_abs_self (X₀ ω - μ)]
        linarith
  have hint_le : ∫ ω, |clipInterval a b (X₀ ω) - X₀ ω| ∂P ≤ ∫ ω, g₁ ω ∂P + ∫ ω, g₂ ω ∂P := by
    rw [← integral_add hg₁_int hg₂_int]
    exact integral_mono (hC_int.sub hX₀_int).abs (hg₁_int.add hg₂_int) hpt
  have hg₁_ub := setIntegral_const_add_abs_le hW_L2 (max (q₂ - μ) 0) hσ hvar hζ1
    (max_le (by linarith) (by positivity)) hA₁ hPq₂
  have hg₂_ub := setIntegral_const_add_abs_le hW_L2 (max (μ - q₃) 0) hσ hvar hζ1
    (max_le (by linarith) (by positivity)) hA₂ hPq₃
  exact abs_integral_le_integral_abs.trans (by linarith)

/-- Variance upper bound `Var(clipInterval a b X₀) ≤ 3 σ²` under inner quantile bracketing. -/
theorem integral_clipInterval_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hL2 : MemLp X₀ 2 P) {μ σ ζ a b q₂ q₃ : ℝ}
    (hvar : ∫ ω, (X₀ ω - μ) ^ 2 ∂P ≤ σ ^ 2) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 4) (hab : a ≤ b)
    (haq₂ : a ≤ q₂) (hq₂_ub : q₂ ≤ μ + 2 * Real.sqrt 2 * σ * Real.sqrt ζ)
    (hq₃b : q₃ ≤ b) (hq₃_lb : μ - 2 * Real.sqrt 2 * σ * Real.sqrt ζ ≤ q₃) :
    ∫ ω, (clipInterval a b (X₀ ω) - ∫ ω', clipInterval a b (X₀ ω') ∂P) ^ 2 ∂P ≤ 3 * σ ^ 2 := by
  have hC_meas : Measurable (fun ω ↦ clipInterval a b (X₀ ω)) :=
    Measurable.clipInterval measurable_const measurable_const hX₀
  have hC_L2 : MemLp (fun ω ↦ clipInterval a b (X₀ ω)) 2 P :=
    MemLp.of_bound hC_meas.aestronglyMeasurable (max |a| |b|)
      (.of_forall fun ω ↦ abs_clipInterval_le hab (X₀ ω))
  have hC_int : Integrable (fun ω ↦ clipInterval a b (X₀ ω)) P := hC_L2.integrable one_le_two
  set mC := ∫ ω', clipInterval a b (X₀ ω') ∂P
  have hP1 : P.real Set.univ = 1 := probReal_univ (μ := P)
  have hid_sq : ∀ ω, (clipInterval a b (X₀ ω) - μ) ^ 2 =
      (clipInterval a b (X₀ ω) - mC) ^ 2 + 2 * (mC - μ) * (clipInterval a b (X₀ ω) - mC) +
      (mC - μ) ^ 2 := fun ω ↦ by ring
  have hint_mid : ∫ ω, (clipInterval a b (X₀ ω) - mC) ∂P = 0 := by
    rw [integral_sub hC_int (integrable_const mC), integral_const, hP1, one_smul, sub_self]
  have hint_exp : ∫ ω, (clipInterval a b (X₀ ω) - μ) ^ 2 ∂P =
      ∫ ω, (clipInterval a b (X₀ ω) - mC) ^ 2 ∂P + (mC - μ) ^ 2 := by
    let f1 : Ω → ℝ := fun ω ↦ (clipInterval a b (X₀ ω) - mC) ^ 2
    let f2 : Ω → ℝ := fun ω ↦ 2 * (mC - μ) * (clipInterval a b (X₀ ω) - mC)
    let f3 : Ω → ℝ := fun _ ↦ (mC - μ) ^ 2
    have h1 : Integrable f1 P := (hC_L2.sub (memLp_const mC)).integrable_sq
    have h2 : Integrable f2 P := (hC_int.sub (integrable_const mC)).const_mul _
    have h3 : Integrable f3 P := integrable_const _
    have h12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := h1.add h2
    have hint_eq : ∫ ω, (clipInterval a b (X₀ ω) - μ) ^ 2 ∂P =
        ∫ ω, (f1 ω + f2 ω) + f3 ω ∂P := integral_congr_ae (.of_forall hid_sq)
    rw [hint_eq, integral_add h12 h3, integral_add h1 h2, integral_const_mul, hint_mid,
      mul_zero, add_zero, integral_const, hP1, one_smul]
  have hvar_le_second : ∫ ω, (clipInterval a b (X₀ ω) - mC) ^ 2 ∂P ≤
      ∫ ω, (clipInterval a b (X₀ ω) - μ) ^ 2 ∂P := by linarith [sq_nonneg (mC - μ)]
  have hpt : ∀ ω, (clipInterval a b (X₀ ω) - μ) ^ 2 ≤ (X₀ ω - μ) ^ 2 + 8 * σ ^ 2 * ζ := fun ω ↦ by
    have hsq2 : (2 * Real.sqrt 2 * σ * Real.sqrt ζ) ^ 2 = 8 * σ ^ 2 * ζ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hζ0]; ring
    rcases lt_or_ge (X₀ ω) a with hxa | hax
    · rw [clipInterval_eq_left hxa.le]
      rcases le_or_gt a μ with haμ | hμa
      · have habs : |a - μ| ≤ |X₀ ω - μ| := by
          rw [abs_of_nonpos (sub_nonpos.mpr haμ), abs_of_nonpos (sub_nonpos.mpr (hxa.le.trans haμ))]
          linarith
        have hsq : (a - μ) ^ 2 ≤ (X₀ ω - μ) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        linarith [show 0 ≤ 8 * σ ^ 2 * ζ by positivity]
      · have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hμa.le)
          (by linarith : a - μ ≤ 2 * Real.sqrt 2 * σ * Real.sqrt ζ) 2
        linarith [sq_nonneg (X₀ ω - μ)]
    · rcases le_or_gt (X₀ ω) b with hxb | hbx
      · rw [clipInterval_eq_self hax hxb]; linarith [show 0 ≤ 8 * σ ^ 2 * ζ by positivity]
      · rw [clipInterval_eq_right hab hbx.le]
        rcases le_or_gt μ b with hμb | hbμ
        · have habs : |b - μ| ≤ |X₀ ω - μ| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hμb),
              abs_of_nonneg (sub_nonneg.mpr (hμb.trans hbx.le))]
            linarith
          have hsq : (b - μ) ^ 2 ≤ (X₀ ω - μ) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
          linarith [show 0 ≤ 8 * σ ^ 2 * ζ by positivity]
        · have hsq : (b - μ) ^ 2 ≤ (2 * Real.sqrt 2 * σ * Real.sqrt ζ) ^ 2 := by
            rw [← neg_sub μ b, neg_sq]
            exact pow_le_pow_left₀ (sub_nonneg.mpr hbμ.le) (by linarith) 2
          linarith [sq_nonneg (X₀ ω - μ)]
  have hint_bound : ∫ ω, (clipInterval a b (X₀ ω) - μ) ^ 2 ∂P ≤ 3 * σ ^ 2 := by
    have hint_w : Integrable (fun ω ↦ (X₀ ω - μ) ^ 2) P := by
      simpa only [Pi.sub_apply] using (hL2.sub (memLp_const μ)).integrable_sq
    have hm : ∫ ω, (clipInterval a b (X₀ ω) - μ) ^ 2 ∂P ≤
        ∫ ω, ((X₀ ω - μ) ^ 2 + 8 * σ ^ 2 * ζ) ∂P :=
      integral_mono (hC_L2.sub (memLp_const μ)).integrable_sq
        (hint_w.add (integrable_const (8 * σ ^ 2 * ζ))) hpt
    rw [integral_add hint_w (integrable_const (8 * σ ^ 2 * ζ)), integral_const, hP1, one_smul] at hm
    have h8ζ : 8 * σ ^ 2 * ζ ≤ 2 * σ ^ 2 := by
      calc 8 * σ ^ 2 * ζ = σ ^ 2 * (8 * ζ) := by ring
        _ ≤ σ ^ 2 * 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg σ)
        _ = 2 * σ ^ 2 := by ring
    linarith
  exact hvar_le_second.trans hint_bound

private lemma exp_neg_mul_le_div_16 {c x δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h : 2 * Real.log (4 / δ) ≤ c * x) : Real.exp (-(c * x)) ≤ δ / 16 := by
  have hlog16 : Real.log (16 / δ) ≤ 2 * Real.log (4 / δ) := by
    have h16_le : (16 : ℝ) / δ ≤ (4 / δ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
      nlinarith [mul_nonneg hδ0.le (sub_nonneg.mpr hδ1)]
    simpa [Real.log_pow] using Real.log_le_log (by positivity) h16_le
  calc Real.exp (-(c * x))
      ≤ Real.exp (-Real.log (16 / δ)) := Real.exp_le_exp.mpr (neg_le_neg (hlog16.trans h))
    _ = (Real.exp (Real.log (16 / δ)))⁻¹ := Real.exp_neg _
    _ = δ / 16 := by rw [Real.exp_log (by positivity), inv_div]

/-- Bernstein concentration of empirical averages of interval-clipped i.i.d. observations. -/
theorem measureReal_abs_avg_clipInterval_sub_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K₂ : ℕ} (hK₂ : 0 < K₂) {M : ℕ} (hM : 0 < M) (hM_le : (M : ℝ) ≤ 2 * K₂)
    {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hL2 : MemLp X₀ 2 P)
    {Z : Fin K₂ → Ω → ℝ} (hindepZ : iIndepFun Z P) (hZ : ∀ j, Measurable (Z j))
    (hidentZ : ∀ j, IdentDistrib (Z j) X₀ P P)
    {μ σ δ ζ a b q₁ q₂ q₃ q₄ : ℝ} (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hζ_lb : 128 * Real.log (4 / δ) / M ≤ ζ) (hζ_ub : ζ ≤ 1 / 4)
    (hmean : ∫ ω, X₀ ω ∂P = μ) (hvar : ∫ ω, (X₀ ω - μ) ^ 2 ∂P ≤ σ ^ 2)
    (hab : a ≤ b) (hq₁a : q₁ ≤ a) (haq₂ : a ≤ q₂) (hq₃b : q₃ ≤ b) (hbq₄ : b ≤ q₄)
    (hq₁_lb : μ - (5 / 2 : ℝ) * σ / Real.sqrt ζ ≤ q₁)
    (hq₂_ub : q₂ ≤ μ + 2 * Real.sqrt 2 * σ * Real.sqrt ζ)
    (hq₃_lb : μ - 2 * Real.sqrt 2 * σ * Real.sqrt ζ ≤ q₃)
    (hq₄_ub : q₄ ≤ μ + (5 / 2 : ℝ) * σ / Real.sqrt ζ)
    (hPq₂ : P.real {ω | X₀ ω < q₂} ≤ 2 * ζ) (hPq₃ : P.real {ω | q₃ < X₀ ω} ≤ 2 * ζ) :
    P.real {ω | (4 * Real.sqrt 2 + 3 / 2 : ℝ) * σ * Real.sqrt ζ <
      |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval a b (Z j ω) - μ|} ≤ δ / 8 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlog_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hζ0 : 0 < ζ := lt_of_lt_of_le (by positivity) hζ_lb
  have hbias := abs_integral_clipInterval_sub_le hX₀ hL2 hσ hmean hvar hζ_ub hab
    haq₂ hq₂_ub hPq₂ hq₃b hq₃_lb hPq₃
  have hsec := integral_clipInterval_sub_sq_le hX₀ hL2 hvar hζ0.le hζ_ub hab
    haq₂ hq₂_ub hq₃b hq₃_lb
  set mC := ∫ ω, clipInterval a b (X₀ ω) ∂P
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hq₁₄ : q₁ = μ ∧ q₄ = μ :=
      ⟨by linarith [show μ ≤ q₁ by simpa using hq₁_lb, hq₁a.trans (hab.trans hbq₄)],
       by linarith [show q₄ ≤ μ by simpa using hq₄_ub, hq₁a.trans (hab.trans hbq₄)]⟩
    have hab_eq : a = μ ∧ b = μ := ⟨by linarith, by linarith⟩
    have hclip_eq : ∀ x : ℝ, clipInterval a b x = μ := fun x ↦ by
      rw [hab_eq.1, hab_eq.2]; exact le_antisymm (clipInterval_le le_rfl x) (le_clipInterval μ μ x)
    have hK₂_ne : (K₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK₂.ne'
    have hev_empty : {ω | (4 * Real.sqrt 2 + 3 / 2 : ℝ) * 0 * Real.sqrt ζ <
        |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval a b (Z j ω) - μ|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, mul_zero, zero_mul,
        hclip_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, one_div_mul_cancel hK₂_ne, one_mul, sub_self, abs_zero]
    rw [hev_empty, measureReal_empty]; positivity
  · let U : Fin K₂ → Ω → ℝ := fun j ω ↦ clipInterval a b (Z j ω) - mC
    have hU_meas : ∀ j, Measurable (U j) := fun j ↦
      (Measurable.clipInterval measurable_const measurable_const (hZ j)).sub_const mC
    have hU_indep : iIndepFun U P := hindepZ.comp (fun _ x ↦ clipInterval a b x - mC)
      (fun _ ↦
        (Measurable.clipInterval measurable_const measurable_const measurable_id).sub_const mC)
    have hU_ident : ∀ j, IdentDistrib (U j) (fun ω ↦ clipInterval a b (X₀ ω) - mC) P P :=
      fun j ↦ (hidentZ j).comp
        ((Measurable.clipInterval measurable_const measurable_const measurable_id).sub_const mC)
    have hC_meas : Measurable (fun ω ↦ clipInterval a b (X₀ ω)) :=
      Measurable.clipInterval measurable_const measurable_const hX₀
    have hC_int : Integrable (fun ω ↦ clipInterval a b (X₀ ω)) P :=
      Integrable.of_bound hC_meas.aestronglyMeasurable (max |a| |b|)
        (.of_forall fun ω ↦ abs_clipInterval_le hab (X₀ ω))
    have hU_mean : ∀ j ∈ (Finset.univ : Finset (Fin K₂)), ∫ ω, U j ω ∂P = 0 := fun j _ ↦ by
      rw [(hU_ident j).integral_eq, integral_sub hC_int (integrable_const mC),
        integral_const, probReal_univ (μ := P), one_smul, sub_self]
    set B_bound := (5 : ℝ) * σ / Real.sqrt ζ
    have hba_le : b - a ≤ B_bound := by
      have h5 : (5 / 2 : ℝ) * σ / Real.sqrt ζ + (5 / 2 : ℝ) * σ / Real.sqrt ζ =
          (5 : ℝ) * σ / Real.sqrt ζ := by ring
      dsimp [B_bound]; linarith
    have hU_abs : ∀ j ∈ (Finset.univ : Finset (Fin K₂)), ∀ᵐ ω ∂P, |U j ω| ≤ B_bound :=
      fun j _ ↦ .of_forall fun ω ↦ by
        have h1 := le_clipInterval a b (Z j ω); have h2 := clipInterval_le hab (Z j ω)
        have hm1 : a ≤ mC := by
          simpa [integral_const] using
            integral_mono (integrable_const a) hC_int (fun ω' ↦ le_clipInterval a b (X₀ ω'))
        have hm2 : mC ≤ b := by
          simpa [integral_const] using
            integral_mono hC_int (integrable_const b) (fun ω' ↦ clipInterval_le hab (X₀ ω'))
        rw [abs_le]; exact ⟨by dsimp [U]; linarith, by dsimp [U]; linarith⟩
    set t := (3 / 2 : ℝ) * K₂ * σ * Real.sqrt ζ
    have hbern := hU_indep.measureReal_abs_sum_ge_le_of_abs_le
      (fun j _ ↦ (hU_meas j).aemeasurable) hU_mean hU_abs (ε := t) (by positivity)
    have hv_le : ∑ j : Fin K₂, ∫ ω, U j ω ^ 2 ∂P ≤ 3 * K₂ * σ ^ 2 := by
      have hterm : ∀ j : Fin K₂, ∫ ω, U j ω ^ 2 ∂P ≤ 3 * σ ^ 2 := fun j ↦
        ((hU_ident j).comp (measurable_id.pow_const 2)).integral_eq.le.trans hsec
      calc ∑ j : Fin K₂, ∫ ω, U j ω ^ 2 ∂P
          ≤ ∑ _j : Fin K₂, (3 * σ ^ 2) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 3 * K₂ * σ ^ 2 := by simp; ring
    have hev_sub : {ω | (4 * Real.sqrt 2 + 3 / 2 : ℝ) * σ * Real.sqrt ζ <
        |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval a b (Z j ω) - μ|} ⊆
        {ω | t ≤ |∑ j : Fin K₂, U j ω|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hK₂_pos : (0 : ℝ) < K₂ := Nat.cast_pos.mpr hK₂
      have hsum_eq : ∑ j : Fin K₂, U j ω =
          (∑ j : Fin K₂, clipInterval a b (Z j ω)) - K₂ * mC := by
        simp [U, Finset.sum_sub_distrib]
      have havg_eq : ((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval a b (Z j ω) - mC =
          ((1 : ℝ) / K₂) * ∑ j : Fin K₂, U j ω := by rw [hsum_eq]; field_simp
      have htri : |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval a b (Z j ω) - μ| ≤
          ((1 : ℝ) / K₂) * |∑ j : Fin K₂, U j ω| + |mC - μ| := by
        calc |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval a b (Z j ω) - μ|
            = |(((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval a b (Z j ω) - mC) +
                (mC - μ)| := by ring_nf
          _ ≤ |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval a b (Z j ω) - mC| +
                |mC - μ| := abs_add_le _ _
          _ = ((1 : ℝ) / K₂) * |∑ j : Fin K₂, U j ω| + |mC - μ| := by
                rw [havg_eq, abs_mul, abs_of_nonneg (by positivity)]
      have hlt_avg : (3 / 2 : ℝ) * σ * Real.sqrt ζ <
          ((1 : ℝ) / K₂) * |∑ j : Fin K₂, U j ω| := by linarith
      calc t = K₂ * ((3 / 2 : ℝ) * σ * Real.sqrt ζ) := by dsimp [t]; ring
        _ ≤ K₂ * (((1 : ℝ) / K₂) * |∑ j : Fin K₂, U j ω|) :=
            mul_le_mul_of_nonneg_left hlt_avg.le hK₂_pos.le
        _ = |∑ j : Fin K₂, U j ω| := by field_simp
    have hexp_le : 2 * Real.exp
        (-t ^ 2 / (2 * ((∑ j : Fin K₂, ∫ ω, U j ω ^ 2 ∂P) + B_bound * t / 3))) ≤ δ / 8 := by
      have hK₂_pos : (0 : ℝ) < K₂ := Nat.cast_pos.mpr hK₂
      have hv0 : 0 ≤ ∑ j : Fin K₂, ∫ ω, U j ω ^ 2 ∂P :=
        Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
      have hden_pos : 0 < 2 * ((∑ j : Fin K₂, ∫ ω, U j ω ^ 2 ∂P) + B_bound * t / 3) := by
        positivity
      have hden_ub :
          2 * ((∑ j : Fin K₂, ∫ ω, U j ω ^ 2 ∂P) + B_bound * t / 3) ≤ 11 * K₂ * σ ^ 2 := by
        have hBt : B_bound * t / 3 = (5 / 2 : ℝ) * K₂ * σ ^ 2 := by
          dsimp [B_bound, t]
          have hsq : Real.sqrt ζ ≠ 0 := (Real.sqrt_pos.mpr hζ0).ne'
          field_simp
        linarith
      have ht_sq : t ^ 2 = (9 / 4 : ℝ) * K₂ ^ 2 * σ ^ 2 * ζ := by
        dsimp [t]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hζ0.le]; ring
      have hexp_ge : 2 * Real.log (4 / δ) ≤
          t ^ 2 / (2 * ((∑ j : Fin K₂, ∫ ω, U j ω ^ 2 ∂P) + B_bound * t / 3)) := by
        have h11_pos : (0 : ℝ) < 11 * K₂ * σ ^ 2 := by positivity
        have hden_eq : (11 * (K₂ : ℝ) * σ ^ 2) * ((9 / 44 : ℝ) * K₂ * ζ) = t ^ 2 := by
          rw [ht_sq]; ring
        have h1 : (9 / 44 : ℝ) * K₂ * ζ ≤
            t ^ 2 / (2 * ((∑ j : Fin K₂, ∫ ω, U j ω ^ 2 ∂P) + B_bound * t / 3)) := by
          refine (div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_ub).trans_eq' ?_
          rw [← hden_eq]; field_simp
        have h2 : 2 * Real.log (4 / δ) ≤ (9 / 44 : ℝ) * K₂ * ζ := by
          have hK₂_M : M / 2 ≤ (K₂ : ℝ) := by linarith
          calc 2 * Real.log (4 / δ) ≤ (144 / 11 : ℝ) * Real.log (4 / δ) := by nlinarith
            _ = (9 / 44 : ℝ) * (M / 2) * (128 * Real.log (4 / δ) / M) := by field_simp; norm_num
            _ ≤ (9 / 44 : ℝ) * K₂ * ζ := by gcongr
        exact h2.trans h1
      have h16 := exp_neg_mul_le_div_16 hδ0 hδ1.le (c := 1) (by simpa using hexp_ge)
      rw [one_mul, ← neg_div] at h16; linarith
    exact (measureReal_mono hev_sub (measure_ne_top P _)).trans (hbern.trans hexp_le)

end ClippedAverages

end ProbabilityTheory
