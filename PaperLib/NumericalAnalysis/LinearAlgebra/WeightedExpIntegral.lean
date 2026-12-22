module

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedExpConvolution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Integral Representations and Continuity of Weighted Exponential Sums

This module develops continuity on the probability simplex and recursive integral identities for
the cumulative distribution function `w ↦ P(∑ i, w i * E_i ≤ α)` of weighted sums of
independent unit-rate exponential random variables:

1. **Hyperplane nullness and simplex attainment**: nondegenerate weighted exponential sums assign
   zero probability to any hyperplane, yielding
   `ProbabilityTheory.continuousOn_measureReal_sum_weighted_exp_le` by dominated convergence and
   maximizer attainment `ProbabilityTheory.exists_isMaxOn_sum_weighted_exp_le`.
2. **Convolution integrals and two-weight closed forms**: one-step and two-step conditioning
   identities (`ProbabilityTheory.measureReal_sum_list_eq_add_conv`,
   `ProbabilityTheory.measureReal_sum_list_eq_split_head`,
   `ProbabilityTheory.measureReal_sum_list_eq_double_integral`,
   `ProbabilityTheory.measureReal_sum_list_eq_conv_two`), coordinate permutation invariance
   (`ProbabilityTheory.measureReal_sum_weighted_exp_comp_equiv`), and exact two-weight CDFs
   (`ProbabilityTheory.measureReal_two_exp_eq_self`,
   `ProbabilityTheory.measureReal_two_exp_eq_of_lt`).

## Main declarations

- `ProbabilityTheory.measure_sum_weighted_exp_eq_zero`,
  `ProbabilityTheory.continuousOn_measureReal_sum_weighted_exp_le`,
  `ProbabilityTheory.exists_isMaxOn_sum_weighted_exp_le`,
  `ProbabilityTheory.measureReal_sum_list_eq_add_conv`,
  `ProbabilityTheory.measureReal_sum_list_eq_double_integral`,
  `ProbabilityTheory.measureReal_sum_list_eq_split_head`,
  `ProbabilityTheory.measureReal_two_exp_eq_self`,
  `ProbabilityTheory.measureReal_two_exp_eq_of_lt`,
  `ProbabilityTheory.measureReal_sum_weighted_exp_comp_equiv`,
  `ProbabilityTheory.measureReal_sum_list_eq_conv_two`.

## References

* Noah Amsel, Pratyush Avi, Tyler Chen, Feyza Duman Keles, Chinmay Hegde, et al., *Query
  Efficient Structured Matrix Learning*, arXiv:2507.19290 (2026) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Filter Set Real
open scoped BigOperators ENNReal NNReal Topology Interval

namespace ProbabilityTheory

/-! ### 1. Hyperplane nullness, simplex continuity, and maximizer attainment -/

/-- Any hyperplane `{x : Fin n → ℝ | ∑ i, w i * x i = α}` with a nonzero weight `w i ≠ 0` has
probability zero under independent unit-rate exponential random variables. -/
theorem measure_sum_weighted_exp_eq_zero :
    ∀ {n : ℕ} {w : Fin n → ℝ}, (∃ i, w i ≠ 0) → ∀ α : ℝ,
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) {x : Fin n → ℝ | ∑ i, w i * x i = α} = 0
  | 0, _, ⟨i, _⟩, _ => Fin.elim0 i
  | m + 1, w, ⟨i₀, hi₀⟩, α => by
      have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ expMeasure 1) i₀
      let S : Set (ℝ × (Fin m → ℝ)) :=
        {p | w i₀ * p.1 + ∑ j : Fin m, w (i₀.succAbove j) * p.2 j = α}
      have hS_meas : MeasurableSet S := by
        refine measurableSet_eq_fun ?_ measurable_const
        exact (measurable_fst.const_mul _).add
          (Finset.measurable_sum Finset.univ fun j _ ↦
            ((measurable_pi_apply j).comp measurable_snd).const_mul _)
      have hpre : {x : Fin (m + 1) → ℝ | ∑ i, w i * x i = α} = e ⁻¹' S := by
        ext x
        simp only [mem_ofPred_eq, mem_preimage, S, Fin.sum_univ_succAbove _ i₀]
        rfl
      rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply_symm hS_meas]
      have hslice : ∀ y : Fin m → ℝ, (expMeasure 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' S) = 0 := fun y ↦ by
        have hsub : (fun x : ℝ ↦ (x, y)) ⁻¹' S =
            {(α - ∑ j : Fin m, w (i₀.succAbove j) * y j) / w i₀} := by
          ext t
          simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, S]
          constructor <;> intro ht
          · exact eq_div_of_mul_eq hi₀ (by linarith)
          · rw [ht, mul_div_cancel₀ _ hi₀]; ring
        rw [hsub, measure_singleton]
      simp_rw [hslice]
      simp

/-- For any `n : ℕ` and `α : ℝ`, the cumulative probability `w ↦ P(∑ i, w i * E_i ≤ α)` is
continuous on the standard probability simplex `{w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}`.
-/
theorem continuousOn_measureReal_sum_weighted_exp_le (n : ℕ) (α : ℝ) :
    ContinuousOn (fun w : Fin n → ℝ ↦
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ i, w i * x i ≤ α})
      {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  intro w₀ hw₀
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ expMeasure 1
  have hne0 : ∃ i, w₀ i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : ∑ i : Fin n, w₀ i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    linarith [hw₀.2]
  have hzero : μ {x : Fin n → ℝ | ∑ i, w₀ i * x i = α} = 0 :=
    measure_sum_weighted_exp_eq_zero hne0 α
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun w x ↦ {y : Fin n → ℝ | ∑ i, w i * y i ≤ α}.indicator (1 : (Fin n → ℝ) → ℝ) x
  have heq : (fun w : Fin n → ℝ ↦ μ.real {x | ∑ i, w i * x i ≤ α}) =
      fun w : Fin n → ℝ ↦ ∫ x, F w x ∂μ := by
    ext w
    have hms : MeasurableSet {x : Fin n → ℝ | ∑ i, w i * x i ≤ α} :=
      measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).const_mul _) measurable_const
    rw [← integral_indicator_one hms]
  have hcont_at : ContinuousAt (fun w : Fin n → ℝ ↦ ∫ x, F w x ∂μ) w₀ := by
    refine continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · refine Filter.Eventually.of_forall fun w ↦ ?_
      have hms : MeasurableSet {x : Fin n → ℝ | ∑ i, w i * x i ≤ α} :=
        measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_pi_apply i).const_mul _) measurable_const
      exact (measurable_one.indicator hms).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun w ↦ Filter.Eventually.of_forall fun x ↦ ?_
      dsimp [F]
      by_cases hx : ∑ i, w i * x i ≤ α <;> simp [hx]
    · filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
      have hne : ∑ i, w₀ i * x i ≠ α := hx
      have hsum_cont : Continuous (fun w : Fin n → ℝ ↦ ∑ i, w i * x i) := by fun_prop
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ w in 𝓝 w₀, F w x = 1 := by
          filter_upwards [(isOpen_lt hsum_cont continuous_const).mem_nhds hlt] with w hw
          simp [F, hw.le]
        exact continuousAt_const.congr (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ w in 𝓝 w₀, F w x = 0 := by
          filter_upwards [(isOpen_lt continuous_const hsum_cont).mem_nhds hgt] with w hw
          simp [F, not_le_of_gt hw]
        exact continuousAt_const.congr (hev.mono fun _ h ↦ h.symm)
  rw [heq]
  exact hcont_at.continuousWithinAt

/-- For `1 ≤ n` and any `α : ℝ`, `w ↦ P(∑ i, w i * E_i ≤ α)` attains its maximum on the
standard probability simplex. -/
theorem exists_isMaxOn_sum_weighted_exp_le {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    ∃ w ∈ {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1},
      IsMaxOn (fun u : Fin n → ℝ ↦
        (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ i, u i * x i ≤ α})
        {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} w := by
  let Δ : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hclosed : IsClosed Δ := by
    change IsClosed ({w : Fin n → ℝ | ∀ i, 0 ≤ w i} ∩ {w : Fin n → ℝ | ∑ i, w i = 1})
    refine IsClosed.inter ?_ ?_
    · simpa only [Set.ofPred_forall] using
        isClosed_iInter fun i : Fin n ↦ isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop : Continuous fun w : Fin n → ℝ ↦ ∑ i, w i) continuous_const
  have hsub : Δ ⊆ Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1 := fun w hw i _ ↦
    ⟨hw.1 i, hw.2 ▸ Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)⟩
  have hcomp : IsCompact Δ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
  have hne : Δ.Nonempty := ⟨Pi.single ⟨0, hn⟩ 1, fun i ↦ by
    by_cases hi : i = ⟨0, hn⟩ <;> simp [hi], by simp⟩
  exact hcomp.exists_isMaxOn hne (continuousOn_measureReal_sum_weighted_exp_le n α)

/-! ### 2. Integral representations and two-weight closed forms -/

private lemma withDensity_Iic_real {g : ℝ → ℝ} (hg : Continuous g)
    (hg_nn : ∀ y : ℝ, 0 < y → 0 ≤ g y) {c : ℝ} (hc : 0 ≤ c) :
    ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (g y))).real (Iic c) =
      ∫ y in (0 : ℝ)..c, g y := by
  rw [measureReal_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Ioi_inter_Iic]
  have hint : IntegrableOn g (Ioc 0 c) := hg.integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 c)] g :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hg_nn y hy.1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioc fun y hy ↦ hg_nn y hy.1),
    intervalIntegral.integral_of_le hc]

private lemma measureReal_exp_add_withDensity_Iic_left {u : ℝ} (hu : 0 < u) {h : ℝ → ℝ}
    (hh : Continuous h) (hh_nn : ∀ y : ℝ, 0 < y → 0 ≤ h y)
    (_hprob : IsProbabilityMeasure
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (h y))))
    {c : ℝ} (hc : 0 ≤ c) :
    ((expMeasure (1 / u)).prod
        ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (h y)))).real
        {p : ℝ × ℝ | p.1 + p.2 ≤ c} =
      ∫ y in (0 : ℝ)..c, (1 - Real.exp (-(c - y) / u)) * h y := by
  have : IsProbabilityMeasure (expMeasure (1 / u)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hu)
  let S : Set (ℝ × ℝ) := {p | p.1 + p.2 ≤ c}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  rw [measureReal_def, Measure.prod_apply_symm hS,
    lintegral_withDensity_eq_lintegral_mul₀ (hh.measurable.ennreal_ofReal.aemeasurable.restrict)
      (measurable_measure_prodMk_right hS).aemeasurable]
  dsimp only [Pi.mul_apply]
  have hswap : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (h y) *
      (expMeasure (1 / u)) ((fun x : ℝ ↦ (x, y)) ⁻¹' S)) =
      ∫⁻ y in Ioc (0 : ℝ) c, ENNReal.ofReal ((1 - Real.exp (-(c - y) / u)) * h y) := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
    congr 1
    ext y
    by_cases hy0 : 0 < y
    · by_cases hyc : y ≤ c
      · have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' S = Iic (c - y) := by
          ext x; simp [S, le_sub_iff_add_le]
        have hm : (expMeasure (1 / u)) (Iic (c - y)) =
            ENNReal.ofReal (1 - Real.exp (-(c - y) / u)) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
            ← cdf_eq_real, cdf_expMeasure_eq (one_div_pos.mpr hu)]
          have hcy : 0 ≤ c - y := sub_nonneg.mpr hyc
          have hdiv : -(u⁻¹ * (c - y)) = -(c - y) / u := by ring
          simp [hcy, hdiv]
        have hnn1 : 0 ≤ 1 - Real.exp (-(c - y) / u) := by
          have : -(c - y) / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le
          linarith [Real.exp_le_one_iff.mpr this]
        rw [Set.indicator_of_mem (mem_Ioi.mpr hy0),
          Set.indicator_of_mem (⟨hy0, hyc⟩ : y ∈ Ioc 0 c), hpre, hm, mul_comm,
          ← ENNReal.ofReal_mul hnn1]
      · have hsub : (fun x : ℝ ↦ (x, y)) ⁻¹' S ⊆ {x : ℝ | ¬ (0 < x)} := fun x hx hpos ↦ by
          simp only [mem_preimage, mem_ofPred_eq, S] at hx
          linarith [not_le.mp hyc]
        have hm0 : (expMeasure (1 / u)) ((fun x : ℝ ↦ (x, y)) ⁻¹' S) = 0 :=
          measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure (1 / u)))
        have hnmem : y ∉ Ioc (0 : ℝ) c := fun h ↦ hyc h.2
        rw [Set.indicator_of_mem (mem_Ioi.mpr hy0), Set.indicator_of_notMem hnmem, hm0, mul_zero]
    · have hnmem : y ∉ Ioc (0 : ℝ) c := fun h ↦ hy0 h.1
      rw [Set.indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy0), Set.indicator_of_notMem hnmem]
  rw [hswap]
  have hcont : Continuous (fun y : ℝ ↦ (1 - Real.exp (-(c - y) / u)) * h y) := by fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 c)]
      fun y : ℝ ↦ (1 - Real.exp (-(c - y) / u)) * h y := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ mul_nonneg ?_ (hh_nn y hy.1)
    have : -(c - y) / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hy.2]) hu.le
    linarith [Real.exp_le_one_iff.mpr this]
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun y hy ↦ by
      have : -(c - y) / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hy.2]) hu.le
      exact mul_nonneg (by linarith [Real.exp_le_one_iff.mpr this]) (hh_nn y hy.1)),
    intervalIntegral.integral_of_le hc]

private lemma measureReal_exp_add_withDensity_Iic_right {u : ℝ} (hu : 0 < u) {g : ℝ → ℝ}
    (hg : Continuous g) (hg_nn : ∀ y : ℝ, 0 < y → 0 ≤ g y)
    (_hprob : IsProbabilityMeasure
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (g y))))
    {c : ℝ} (hc : 0 ≤ c) :
    ((expMeasure (1 / u)).prod
        ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (g y)))).real
        {p : ℝ × ℝ | p.1 + p.2 ≤ c} =
      ∫ z in (0 : ℝ)..c, (u⁻¹ * Real.exp (-z / u)) * (∫ s in (0 : ℝ)..(c - z), g s) := by
  let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (g y))
  have hexp_eq : expMeasure (1 / u) = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun z ↦ ENNReal.ofReal (u⁻¹ * Real.exp (-z / u))) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi (1 / u)]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [exponentialPDF_eq]
    simp [hz.le, div_eq_mul_inv, mul_comm z u⁻¹]
  let S : Set (ℝ × ℝ) := {p | p.1 + p.2 ≤ c}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  rw [measureReal_def, Measure.prod_apply hS, hexp_eq,
    lintegral_withDensity_eq_lintegral_mul₀
      (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable.restrict
      (measurable_measure_prodMk_left hS).aemeasurable]
  dsimp only [Pi.mul_apply]
  have hswap : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (u⁻¹ * Real.exp (-z / u)) *
      ν (Prod.mk z ⁻¹' S) =
      ∫⁻ z in Ioc (0 : ℝ) c,
        ENNReal.ofReal ((u⁻¹ * Real.exp (-z / u)) * (∫ s in (0 : ℝ)..(c - z), g s)) := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
    congr 1
    ext z
    by_cases hz0 : 0 < z
    · by_cases hzc : z ≤ c
      · have hpre : Prod.mk z ⁻¹' S = Iic (c - z) := by
          ext y; simp [S, le_sub_iff_add_le, add_comm z y]
        have hcz : 0 ≤ c - z := sub_nonneg.mpr hzc
        have hm : ν (Iic (c - z)) = ENNReal.ofReal (∫ s in (0 : ℝ)..(c - z), g s) := by
          rw [← withDensity_Iic_real hg hg_nn hcz, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
        have hnn_exp : 0 ≤ u⁻¹ * Real.exp (-z / u) := by positivity
        rw [Set.indicator_of_mem (mem_Ioi.mpr hz0),
          Set.indicator_of_mem (⟨hz0, hzc⟩ : z ∈ Ioc 0 c), hpre, hm, ← ENNReal.ofReal_mul hnn_exp]
      · have hpre : Prod.mk z ⁻¹' S = Iic (c - z) := by
          ext y; simp [S, le_sub_iff_add_le, add_comm z y]
        have hempty : Iic (c - z) ∩ Ioi 0 = ∅ := by
          ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false]
          intro ⟨h1, h2⟩; linarith [not_le.mp hzc]
        have hm0 : ν (Prod.mk z ⁻¹' S) = 0 := by
          rw [hpre, withDensity_apply _ measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic, hempty, Measure.restrict_empty,
            lintegral_zero_measure]
        have hnmem : z ∉ Ioc (0 : ℝ) c := fun h ↦ hzc h.2
        rw [Set.indicator_of_mem (mem_Ioi.mpr hz0), Set.indicator_of_notMem hnmem, hm0, mul_zero]
    · have hnmem : z ∉ Ioc (0 : ℝ) c := fun h ↦ hz0 h.1
      rw [Set.indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz0), Set.indicator_of_notMem hnmem]
  rw [hswap]
  have hcont : Continuous
      (fun z : ℝ ↦ (u⁻¹ * Real.exp (-z / u)) * (∫ s in (0 : ℝ)..(c - z), g s)) := by
    refine Continuous.mul (by fun_prop) ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun _ s ↦ g s) (hg.comp continuous_snd) (continuous_const.sub continuous_id)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 c)]
      fun z : ℝ ↦ (u⁻¹ * Real.exp (-z / u)) * (∫ s in (0 : ℝ)..(c - z), g s) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ mul_nonneg (by positivity) ?_
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hz.2)]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hg_nn s hs.1
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun z hz ↦ by
      refine mul_nonneg (by positivity) ?_
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hz.2)]
      exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hg_nn s hs.1),
    intervalIntegral.integral_of_le hc]

private lemma measureReal_sum_list_eq_exp_prod_withDensity {u : ℝ} (hu : 0 < u)
    {ws : List ℝ} (hne : ws ≠ []) (hws : ∀ w ∈ ws, 0 < w) (c : ℝ) :
    (Measure.pi fun _ : Fin (u :: ws).length ↦ expMeasure 1).real
        {x | ∑ i, (u :: ws)[i] * x i ≤ c} =
      ((expMeasure (1 / u)).prod
        ((volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun y ↦ ENNReal.ofReal (weightedExpPDF ws y)))).real {p : ℝ × ℝ | p.1 + p.2 ≤ c} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hlaw := hasLaw_sum_weighted_exp_withDensity ws hne hws
  let m := ws.length
  have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ expMeasure 1) 0
  have hscale : MeasurePreserving (fun t : ℝ ↦ u * t) (expMeasure 1) (expMeasure (1 / u)) :=
    ⟨(continuous_const_mul u).measurable, TauCeti.Probability.expMeasure_map_const_mul hu⟩
  have hmeas_ws : Measurable (fun y : Fin m → ℝ ↦ ∑ i, ws[i] * y i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
  have hmeas_uws : Measurable (fun x : Fin (u :: ws).length → ℝ ↦
      ∑ i, (u :: ws)[i] * x i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
  have hcomp : (fun x : Fin (m + 1) → ℝ ↦ ∑ i, (u :: ws)[i] * x i) =
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
        (Prod.map (fun t : ℝ ↦ u * t) (fun y : Fin m → ℝ ↦ ∑ i, ws[i] * y i)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0) := by
    ext x
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ]
    rfl
  rw [measureReal_def, measureReal_def,
    show {x : Fin (u :: ws).length → ℝ | ∑ i, (u :: ws)[i] * x i ≤ c} =
      (fun x ↦ ∑ i, (u :: ws)[i] * x i) ⁻¹' Iic c from rfl,
    ← Measure.map_apply hmeas_uws measurableSet_Iic]
  change ((Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).map
      (fun x ↦ ∑ i, (u :: ws)[i] * x i) (Iic c)).toReal = _
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) hsplit.measurable, hsplit.map_eq,
    ← Measure.map_prod_map (expMeasure 1) (Measure.pi fun _ : Fin m ↦ expMeasure 1)
      (continuous_const_mul u).measurable hmeas_ws, hscale.map_eq, hlaw.map_eq,
    Measure.map_apply (f := fun p : ℝ × ℝ ↦ p.1 + p.2)
      (measurable_fst.add measurable_snd) measurableSet_Iic]
  rfl

/-- One-step convolution integral representation of the CDF of a weighted exponential sum,
integrating out the second weight `v`. -/
theorem measureReal_sum_list_eq_add_conv {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {ws_rest : List ℝ} (hws : ∀ w ∈ ws_rest, 0 < w) {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin (u :: v :: ws_rest).length ↦ expMeasure 1).real
        {x | ∑ i, (u :: v :: ws_rest)[i] * x i ≤ α} =
      ∫ y in (0 : ℝ)..α, (1 - Real.exp (-(α - y) / v)) * weightedExpPDF (u :: ws_rest) y := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h_uv : ∀ w ∈ u :: v :: ws_rest, 0 < w := fun w hw ↦ by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hu
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact hv
      · exact hws w hw'
  have h_vu : ∀ w ∈ v :: u :: ws_rest, 0 < w := fun w hw ↦ by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hv
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact hu
      · exact hws w hw'
  have h_u : ∀ w ∈ u :: ws_rest, 0 < w := fun w hw ↦ by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hu
    · exact hws w hw
  have hlaw₁ :=
    hasLaw_sum_weighted_exp_withDensity (u :: v :: ws_rest) (List.cons_ne_nil _ _) h_uv
  have hlaw₁_swap := hasLaw_sum_weighted_exp_withDensity (v :: u :: ws_rest)
    (List.cons_ne_nil _ _) h_vu
  have hlaw_u := hasLaw_sum_weighted_exp_withDensity (u :: ws_rest) (List.cons_ne_nil _ _) h_u
  have hprob_u : IsProbabilityMeasure ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun y ↦ ENNReal.ofReal (weightedExpPDF (u :: ws_rest) y))) := by
    rw [← hlaw_u.map_eq]; infer_instance
  have hperm_dens : (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun y ↦ ENNReal.ofReal (weightedExpPDF (u :: v :: ws_rest) y)) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun y ↦ ENNReal.ofReal (weightedExpPDF (v :: u :: ws_rest) y)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [weightedExpPDF_perm (List.Perm.swap v u ws_rest) h_uv hy.le]
  have hmeas_uv : Measurable (fun x : Fin (u :: v :: ws_rest).length → ℝ ↦
      ∑ i, (u :: v :: ws_rest)[i] * x i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
  have hmeas_vu : Measurable (fun x : Fin (v :: u :: ws_rest).length → ℝ ↦
      ∑ i, (v :: u :: ws_rest)[i] * x i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
  have hswap_prob : (Measure.pi fun _ : Fin (u :: v :: ws_rest).length ↦ expMeasure 1).real
      {x | ∑ i, (u :: v :: ws_rest)[i] * x i ≤ α} =
      (Measure.pi fun _ : Fin (v :: u :: ws_rest).length ↦ expMeasure 1).real
        {x | ∑ i, (v :: u :: ws_rest)[i] * x i ≤ α} := by
    rw [measureReal_def, measureReal_def,
      show {x : Fin (u :: v :: ws_rest).length → ℝ |
        ∑ i, (u :: v :: ws_rest)[i] * x i ≤ α} =
        (fun x ↦ ∑ i, (u :: v :: ws_rest)[i] * x i) ⁻¹' Iic α from rfl,
      show {x : Fin (v :: u :: ws_rest).length → ℝ |
        ∑ i, (v :: u :: ws_rest)[i] * x i ≤ α} =
        (fun x ↦ ∑ i, (v :: u :: ws_rest)[i] * x i) ⁻¹' Iic α from rfl,
      ← Measure.map_apply hmeas_uv measurableSet_Iic,
      ← Measure.map_apply hmeas_vu measurableSet_Iic, hlaw₁.map_eq, hlaw₁_swap.map_eq, hperm_dens]
  rw [hswap_prob, measureReal_sum_list_eq_exp_prod_withDensity hv (List.cons_ne_nil _ _) h_u α]
  exact measureReal_exp_add_withDensity_Iic_left hv (continuous_weightedExpPDF _)
    (fun y hy ↦ weightedExpPDF_nonneg h_u hy.le) hprob_u hα

/-- Conditioning on the first summand `u * E_0` writes the CDF of `u :: ws` as an exponential
average of the tail CDFs at `α - z`. -/
theorem measureReal_sum_list_eq_split_head {u : ℝ} (hu : 0 < u) {ws : List ℝ} (hne : ws ≠ [])
    (hws : ∀ w ∈ ws, 0 < w) {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin (u :: ws).length ↦ expMeasure 1).real
        {x | ∑ i, (u :: ws)[i] * x i ≤ α} =
      ∫ z in (0 : ℝ)..α, (u⁻¹ * Real.exp (-z / u)) *
        (Measure.pi fun _ : Fin ws.length ↦ expMeasure 1).real
          {y | ∑ i, ws[i] * y i ≤ α - z} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hlaw := hasLaw_sum_weighted_exp_withDensity ws hne hws
  have hprob : IsProbabilityMeasure ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun y ↦ ENNReal.ofReal (weightedExpPDF ws y))) := by
    rw [← hlaw.map_eq]; infer_instance
  rw [measureReal_sum_list_eq_exp_prod_withDensity hu hne hws α,
    measureReal_exp_add_withDensity_Iic_right hu (continuous_weightedExpPDF _)
      (fun y hy ↦ weightedExpPDF_nonneg hws hy.le) hprob hα]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  have hz_mem : z ∈ Icc 0 α := by rwa [uIcc_of_le hα] at hz
  have hcz : 0 ≤ α - z := sub_nonneg.mpr hz_mem.2
  congr 1
  have hmeas : Measurable (fun y : Fin ws.length → ℝ ↦ ∑ i, ws[i] * y i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
  rw [← withDensity_Iic_real (continuous_weightedExpPDF _)
    (fun y hy ↦ weightedExpPDF_nonneg hws hy.le) hcz, ← hlaw.map_eq,
    measureReal_def, Measure.map_apply hmeas measurableSet_Iic, ← measureReal_def]
  rfl

/-- Double-integral representation of the CDF of a weighted exponential sum isolating the first
two weights `u` and `v`. -/
theorem measureReal_sum_list_eq_double_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {ws_rest : List ℝ} (hne : ws_rest ≠ []) (hws : ∀ w ∈ ws_rest, 0 < w) {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin (u :: v :: ws_rest).length ↦ expMeasure 1).real
        {x | ∑ i, (u :: v :: ws_rest)[i] * x i ≤ α} =
      ∫ z in (0 : ℝ)..α, (u⁻¹ * Real.exp (-z / u)) *
        ∫ s in (0 : ℝ)..(α - z), (1 - Real.exp (-(α - z - s) / v)) *
          weightedExpPDF ws_rest s := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h_v : ∀ w ∈ v :: ws_rest, 0 < w := fun w hw ↦ by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hv
    · exact hws w hw
  have hlaw_rest := hasLaw_sum_weighted_exp_withDensity ws_rest hne hws
  have hprob_rest : IsProbabilityMeasure ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun y ↦ ENNReal.ofReal (weightedExpPDF ws_rest y))) := by
    rw [← hlaw_rest.map_eq]; infer_instance
  rw [measureReal_sum_list_eq_split_head hu (List.cons_ne_nil _ _) h_v hα]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  have hz_mem : z ∈ Icc 0 α := by rwa [uIcc_of_le hα] at hz
  have hcz : 0 ≤ α - z := sub_nonneg.mpr hz_mem.2
  congr 1
  change (Measure.pi fun _ : Fin (v :: ws_rest).length ↦ expMeasure 1).real
      {y | ∑ i, (v :: ws_rest)[i] * y i ≤ α - z} = _
  rw [measureReal_sum_list_eq_exp_prod_withDensity hv hne hws (α - z)]
  exact measureReal_exp_add_withDensity_Iic_left hv (continuous_weightedExpPDF _)
    (fun y hy ↦ weightedExpPDF_nonneg hws hy.le) hprob_rest hcz

/-- Closed-form CDF of `b * E₀ + b * E₁` for `0 < b` and `0 ≤ α`. -/
theorem measureReal_two_exp_eq_self {b : ℝ} (hb : 0 < b) {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {x | ∑ i, ![b, b] i * x i ≤ α} =
      1 - (1 + α / b) * Real.exp (-α / b) := by
  have hconv := measureReal_sum_list_eq_add_conv hb hb (ws_rest := []) (fun _ h ↦ by cases h) hα
  have hlist : (Measure.pi fun _ : Fin ([b, b] : List ℝ).length ↦ expMeasure 1).real
      {x | ∑ i, ([b, b] : List ℝ)[i] * x i ≤ α} =
      (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {x | ∑ i, ![b, b] i * x i ≤ α} := by
    have hset : {x : Fin 2 → ℝ | ∑ i, ([b, b] : List ℝ)[i] * x i ≤ α} =
        {x : Fin 2 → ℝ | ∑ i, ![b, b] i * x i ≤ α} := by
      ext x
      have hi : ∀ i : Fin 2, ([b, b] : List ℝ)[i] = ![b, b] i := fun i ↦ by fin_cases i <;> rfl
      simp only [mem_ofPred_eq, hi]
    exact congrArg (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real hset
  rw [← hlist, hconv]
  let F : ℝ → ℝ := fun y ↦ -Real.exp (-y / b) - b⁻¹ * Real.exp (-α / b) * y
  have hF : ∀ y ∈ [[(0 : ℝ), α]], HasDerivAt F
      ((1 - Real.exp (-(α - y) / b)) * weightedExpPDF [b] y) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun t ↦ -Real.exp (-t / b)) (b⁻¹ * Real.exp (-y / b)) y := by
      have ha := ((hasDerivAt_neg y).div_const b).exp.neg
      exact ha.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ b⁻¹ * Real.exp (-α / b) * t) (b⁻¹ * Real.exp (-α / b)) y := by
      simpa using (hasDerivAt_id' y).const_mul (b⁻¹ * Real.exp (-α / b))
    refine (h1.fun_sub h2).congr_deriv ?_
    rw [weightedExpPDF_singleton]
    have hexp : Real.exp (-(α - y) / b) * Real.exp (-y / b) = Real.exp (-α / b) := by
      rw [← Real.exp_add]; congr 1; ring
    exact (calc (1 - Real.exp (-(α - y) / b)) * (b⁻¹ * Real.exp (-y / b))
        = b⁻¹ * Real.exp (-y / b) -
            b⁻¹ * (Real.exp (-(α - y) / b) * Real.exp (-y / b)) := by ring
      _ = b⁻¹ * Real.exp (-y / b) - b⁻¹ * Real.exp (-α / b) := by rw [hexp]).symm
  have hint : IntervalIntegrable (fun y ↦
      (1 - Real.exp (-(α - y) / b)) * weightedExpPDF [b] y) volume 0 α :=
    ((by fun_prop : Continuous fun y ↦ 1 - Real.exp (-(α - y) / b)).fun_mul
      (continuous_weightedExpPDF [b])).intervalIntegrable 0 α
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp [F]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_zero, sub_zero]
  field_simp [hb.ne']
  ring

/-- Closed-form CDF of `a * E₀ + b * E₁` for `0 < a < b` and `0 ≤ α`. -/
theorem measureReal_two_exp_eq_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {x | ∑ i, ![a, b] i * x i ≤ α} =
      1 - (b * Real.exp (-α / b) - a * Real.exp (-α / a)) / (b - a) := by
  have hb : 0 < b := ha.trans hab
  have hconv := measureReal_sum_list_eq_add_conv ha hb (ws_rest := []) (fun _ h ↦ by cases h) hα
  have hlist : (Measure.pi fun _ : Fin ([a, b] : List ℝ).length ↦ expMeasure 1).real
      {x | ∑ i, ([a, b] : List ℝ)[i] * x i ≤ α} =
      (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {x | ∑ i, ![a, b] i * x i ≤ α} := by
    have hset : {x : Fin 2 → ℝ | ∑ i, ([a, b] : List ℝ)[i] * x i ≤ α} =
        {x : Fin 2 → ℝ | ∑ i, ![a, b] i * x i ≤ α} := by
      ext x
      have hi : ∀ i : Fin 2, ([a, b] : List ℝ)[i] = ![a, b] i := fun i ↦ by fin_cases i <;> rfl
      simp only [mem_ofPred_eq, hi]
    exact congrArg (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real hset
  rw [← hlist, hconv]
  let c : ℝ := 1 / b - 1 / a
  have hc : c ≠ 0 := by
    dsimp [c]; intro h
    have hinv : (b⁻¹ : ℝ) = a⁻¹ := sub_eq_zero.mp (by simpa [one_div] using h)
    linarith [inv_inj.mp hinv]
  let F : ℝ → ℝ := fun y ↦ -Real.exp (-y / a) - (a⁻¹ * Real.exp (-α / b) / c) * Real.exp (c * y)
  have hF : ∀ y ∈ [[(0 : ℝ), α]], HasDerivAt F
      ((1 - Real.exp (-(α - y) / b)) * weightedExpPDF [a] y) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun t ↦ -Real.exp (-t / a)) (a⁻¹ * Real.exp (-y / a)) y := by
      have ha1 := ((hasDerivAt_neg y).div_const a).exp.neg
      exact ha1.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ (a⁻¹ * Real.exp (-α / b) / c) * Real.exp (c * t))
        (a⁻¹ * (Real.exp (-α / b) * Real.exp (c * y))) y := by
      have ha2 := (((hasDerivAt_id' y).const_mul c).exp).const_mul (a⁻¹ * Real.exp (-α / b) / c)
      refine ha2.congr_deriv ?_
      field_simp [hc]
    refine (h1.fun_sub h2).congr_deriv ?_
    rw [weightedExpPDF_singleton]
    have hexp : Real.exp (-(α - y) / b) * Real.exp (-y / a) =
        Real.exp (-α / b) * Real.exp (c * y) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [c]; ring
    exact (calc (1 - Real.exp (-(α - y) / b)) * (a⁻¹ * Real.exp (-y / a))
        = a⁻¹ * Real.exp (-y / a) -
            a⁻¹ * (Real.exp (-(α - y) / b) * Real.exp (-y / a)) := by ring
      _ = a⁻¹ * Real.exp (-y / a) - a⁻¹ * (Real.exp (-α / b) * Real.exp (c * y)) := by
          rw [hexp]).symm
  have hint : IntervalIntegrable (fun y ↦
      (1 - Real.exp (-(α - y) / b)) * weightedExpPDF [a] y) volume 0 α :=
    ((by fun_prop : Continuous fun y ↦ 1 - Real.exp (-(α - y) / b)).fun_mul
      (continuous_weightedExpPDF [a])).intervalIntegrable 0 α
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hexp_α : Real.exp (-α / b) * Real.exp (c * α) = Real.exp (-α / a) := by
    rw [← Real.exp_add]; congr 1; dsimp [c]; ring
  have hc_eq : c = (a - b) / (a * b) := by
    dsimp [c]; field_simp [ha.ne', hb.ne']
  dsimp [F]
  rw [div_mul_eq_mul_div, mul_assoc (a⁻¹), hexp_α, hc_eq]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_zero, mul_one]
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
  field_simp [ha.ne', hb.ne', hab_ne, (sub_pos.mpr hab).ne']
  ring

/-- Reindexing coordinates by a permutation preserves the CDF of a weighted exponential sum. -/
theorem measureReal_sum_weighted_exp_comp_equiv {n : ℕ} (σ : Fin n ≃ Fin n)
    (u : Fin n → ℝ) (α : ℝ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ j, u (σ j) * x j ≤ α} =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ i, u i * x i ≤ α} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin n ↦ expMeasure 1)
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ expMeasure 1) σ
  have hpre : {x : Fin n → ℝ | ∑ j, u (σ j) * x j ≤ α} =
      e ⁻¹' {y : Fin n → ℝ | ∑ i, u i * y i ≤ α} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage]
    have hsum : ∑ i : Fin n, u i * (e x) i = ∑ j : Fin n, u (σ j) * x j := by
      refine (Fintype.sum_equiv σ (fun j ↦ u (σ j) * x j)
        (fun i ↦ u i * (e x) i) fun j ↦ ?_).symm
      have he : (e x) (σ j) = x j := by
        simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      rw [he]
    rw [hsum]
  have hms : MeasurableSet {y : Fin n → ℝ | ∑ i, u i * y i ≤ α} :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).const_mul _) measurable_const
  rw [hpre, hmp.measureReal_preimage hms.nullMeasurableSet]

/-- Two-variable convolution identity writing the CDF of `(u :: v :: ws_rest)` as an integral of
the two-weight CDF against `weightedExpPDF ws_rest`. -/
theorem measureReal_sum_list_eq_conv_two {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {ws_rest : List ℝ} (hne : ws_rest ≠ []) (hws : ∀ w ∈ ws_rest, 0 < w)
    {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin (u :: v :: ws_rest).length ↦ expMeasure 1).real
        {x | ∑ i, (u :: v :: ws_rest)[i] * x i ≤ α} =
      ∫ s in (0 : ℝ)..α,
        (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {z | ∑ i, ![u, v] i * z i ≤ α - s} *
          weightedExpPDF ws_rest s := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let m := ws_rest.length
  let μ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ expMeasure 1
  let μm : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ expMeasure 1
  let g := weightedExpPDF ws_rest
  let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (g s))
  have hlaw_rest := hasLaw_sum_weighted_exp_withDensity ws_rest hne hws
  have hlen : 2 + m = (u :: v :: ws_rest).length := by simp [m]; omega
  let eSum : Fin 2 ⊕ Fin m ≃ Fin (u :: v :: ws_rest).length :=
    finSumFinEquiv.trans (finCongr hlen)
  let e₁ := (MeasurableEquiv.piCongrLeft (fun _ : Fin (u :: v :: ws_rest).length ↦ ℝ) eSum).symm
  let e₂ := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin m ↦ ℝ)
  have hmp₁ : MeasurePreserving e₁ (Measure.pi fun _ ↦ expMeasure 1)
      (Measure.pi fun _ : Fin 2 ⊕ Fin m ↦ expMeasure 1) :=
    (measurePreserving_piCongrLeft (fun _ ↦ expMeasure 1) eSum).symm
  have hmp₂ :
      MeasurePreserving e₂ (Measure.pi fun _ : Fin 2 ⊕ Fin m ↦ expMeasure 1) (μ₂.prod μm) :=
    measurePreserving_sumPiEquivProdPi (fun _ ↦ expMeasure 1)
  have hmeas_rest : Measurable (fun y : Fin m → ℝ ↦ ∑ k, ws_rest[k] * y k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).const_mul _
  have hmp_prod : MeasurePreserving (Prod.map id (fun y : Fin m → ℝ ↦ ∑ k, ws_rest[k] * y k))
      (μ₂.prod μm) (μ₂.prod ν) :=
    MeasurePreserving.prod (MeasurePreserving.id μ₂) ⟨hmeas_rest, hlaw_rest.map_eq⟩
  let Φ := Prod.map id (fun y : Fin m → ℝ ↦ ∑ k, ws_rest[k] * y k) ∘ e₂ ∘ e₁
  have hmpΦ : MeasurePreserving Φ (Measure.pi fun _ ↦ expMeasure 1) (μ₂.prod ν) :=
    hmp_prod.comp (hmp₂.comp hmp₁)
  let S : Set ((Fin 2 → ℝ) × ℝ) := {p | (∑ i, ![u, v] i * p.1 i) + p.2 ≤ α}
  have hS : MeasurableSet S := measurableSet_le
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_fst).const_mul _).add measurable_snd)
    measurable_const
  have hpre : {x : Fin (u :: v :: ws_rest).length → ℝ | ∑ i, (u :: v :: ws_rest)[i] * x i ≤ α} =
      Φ ⁻¹' S := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, S, Φ, Function.comp_apply]
    have hsum : ∑ i, (u :: v :: ws_rest)[i] * x i =
        (∑ i : Fin 2, ![u, v] i * (e₂ (e₁ x)).1 i) +
          ∑ k : Fin m, ws_rest[k] * (e₂ (e₁ x)).2 k := by
      rw [← Fintype.sum_equiv eSum (fun a ↦ (u :: v :: ws_rest)[eSum a] * x (eSum a))
        (fun i ↦ (u :: v :: ws_rest)[i] * x i) fun _ ↦ rfl]
      rw [Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hx : (e₂ (e₁ x)).1 i = x (eSum (.inl i)) := by
          simp [e₁, e₂, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
            MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
        rw [hx]
        fin_cases i <;> simp [eSum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hx : (e₂ (e₁ x)).2 k = x (eSum (.inr k)) := by
          simp [e₁, e₂, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
            MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
        rw [hx]
        simp [eSum]
    rw [hsum]
    rfl
  rw [hpre, hmpΦ.measureReal_preimage hS.nullMeasurableSet, measureReal_def,
    Measure.prod_apply_symm hS, lintegral_withDensity_eq_lintegral_mul₀
      (continuous_weightedExpPDF ws_rest).measurable.ennreal_ofReal.aemeasurable.restrict
      (measurable_measure_prodMk_right hS).aemeasurable]
  dsimp only [Pi.mul_apply]
  have hae_pos : ∀ᵐ z ∂μ₂, 0 < ∑ i : Fin 2, ![u, v] i * z i := by
    have h0 := (measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure 1) 0).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
    have h1 := (measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure 1) 1).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
    filter_upwards [h0, h1] with z hz0 hz1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact add_pos (mul_pos hu hz0) (mul_pos hv hz1)
  have hswap : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s) * μ₂ ((fun z ↦ (z, s)) ⁻¹' S) =
      ∫⁻ s in Ioc (0 : ℝ) α,
        ENNReal.ofReal (μ₂.real {z : Fin 2 → ℝ | ∑ i, ![u, v] i * z i ≤ α - s} * g s) := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext s
    by_cases hs0 : 0 < s
    · by_cases hsα : s ≤ α
      · have hpre_s : (fun z : Fin 2 → ℝ ↦ (z, s)) ⁻¹' S =
            {z | ∑ i, ![u, v] i * z i ≤ α - s} := by
          ext z; simp [S, le_sub_iff_add_le]
        rw [Set.indicator_of_mem (mem_Ioi.mpr hs0),
          Set.indicator_of_mem (⟨hs0, hsα⟩ : s ∈ Ioc 0 α), hpre_s,
          ← ENNReal.ofReal_toReal (measure_ne_top μ₂ _), ← measureReal_def, mul_comm,
          ← ENNReal.ofReal_mul measureReal_nonneg]
      · have hsub : (fun z : Fin 2 → ℝ ↦ (z, s)) ⁻¹' S ⊆
            {z | ¬ (0 < ∑ i : Fin 2, ![u, v] i * z i)} := fun z hz hpos ↦ by
          simp only [mem_preimage, mem_ofPred_eq, S] at hz
          linarith [not_le.mp hsα]
        have hm0 : μ₂ ((fun z ↦ (z, s)) ⁻¹' S) = 0 :=
          measure_mono_null hsub (ae_iff.mp hae_pos)
        rw [Set.indicator_of_mem (mem_Ioi.mpr hs0),
          Set.indicator_of_notMem (fun h ↦ hsα h.2 : s ∉ Ioc 0 α), hm0, mul_zero]
    · rw [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs0),
        Set.indicator_of_notMem (fun h ↦ hs0 h.1 : s ∉ Ioc 0 α)]
  rw [hswap]
  let F : ℝ → ℝ := fun s ↦
    μ₂.real {z : Fin 2 → ℝ | ∑ i, ![u, v] i * z i ≤ α - s} * g s
  have hanti : Antitone (fun s : ℝ ↦ μ₂.real {z : Fin 2 → ℝ | ∑ i, ![u, v] i * z i ≤ α - s}) :=
    fun s₁ s₂ hs ↦ measureReal_mono fun z hz ↦ by dsimp at hz ⊢; linarith
  have hmeas_F : Measurable F :=
    hanti.measurable.mul (continuous_weightedExpPDF ws_rest).measurable
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := α)).exists_bound_of_continuousOn
    (continuous_weightedExpPDF ws_rest).continuousOn
  have hint_F : IntegrableOn F (Ioc 0 α) volume := by
    refine (integrableOn_const (C := max M 0) (hs := measure_Ioc_lt_top.ne)).mono'
      hmeas_F.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hg_nn : 0 ≤ g s := weightedExpPDF_nonneg hws hs.1.le
    have hgs_M : g s ≤ max M 0 := by
      have h1 : ‖weightedExpPDF ws_rest s‖ ≤ M := hM s (Ioc_subset_Icc_self hs)
      rw [Real.norm_of_nonneg hg_nn] at h1
      exact h1.trans (le_max_left M 0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg hg_nn]
    calc μ₂.real {z : Fin 2 → ℝ | ∑ i, ![u, v] i * z i ≤ α - s} * g s
        ≤ 1 * max M 0 := mul_le_mul measureReal_le_one hgs_M hg_nn zero_le_one
      _ = max M 0 := one_mul _
  have hnn_F : 0 ≤ᵐ[volume.restrict (Ioc 0 α)] F :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      mul_nonneg measureReal_nonneg (weightedExpPDF_nonneg hws hs.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_F hnn_F,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      mul_nonneg measureReal_nonneg (weightedExpPDF_nonneg hws hs.1.le)),
    intervalIntegral.integral_of_le hα]

end ProbabilityTheory
