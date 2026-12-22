module

public import PaperLib.Statistics.Nonparametric.OrderStatLEstimator.Basic

import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.Quantile.Map

/-!
# Heavy-Tail Fractional-Moment and Finite-Mean Strong Laws for L-Estimators

standard Lean axioms strong laws of large numbers for `ProbabilityTheory.expectedOrderStatEst` under
heavy-tail fractional-moment and finite-mean hypotheses, together with the Fréchet-scale
fractional-moment integrability criterion for `μ.quantile` against `betaMeasure`.

## Main declarations

- `ProbabilityTheory.integrable_quantile_betaMeasure_of_fractional_moments`,
  `ProbabilityTheory.tendsto_expectedOrderStatEst_ae_of_fractional_moments`,
  `ProbabilityTheory.tendsto_expectedOrderStatEst_ae_of_integrable`.

## References

* Tommaso Lando, Mohammed Es-Salih Benjrada, *A new class of tests for convex-ordered families
  based on expected order statistics*, arXiv:2501.14075 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

private lemma ae_quantile_neg_one_sub (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (a b : ℝ) :
    ∀ᵐ u ∂betaMeasure a b, (ρ.map Neg.neg).quantile (1 - u) = -ρ.quantile u := by
  have hvol : ∀ᵐ v ∂(volume : Measure ℝ),
      v ∈ Set.Ioo (0 : ℝ) 1 → ContinuousWithinAt ρ.quantile (Set.Ioi v) v := by
    filter_upwards [ρ.monotoneOn_quantile.countable_not_continuousWithinAt.ae_notMem volume]
      with v hv hvIoo
    have hc : ContinuousWithinAt ρ.quantile (Set.Ioo (0 : ℝ) 1) v := by
      by_contra h; exact hv ⟨hvIoo, h⟩
    exact (hc.continuousAt (Ioo_mem_nhds hvIoo.1 hvIoo.2)).continuousWithinAt
  filter_upwards [ae_mem_Ioo_betaMeasure a b,
    (withDensity_absolutelyContinuous _ _) hvol] with u hu hcont
  change ρ.neg.quantile (1 - u) = -ρ.quantile u
  have hq := Measure.quantile_neg_of_continuousWithinAt (sub_pos.mpr hu.2) (by linarith [hu.1])
    (by simpa [sub_sub_cancel] using hcont hu)
  rwa [sub_sub_cancel] at hq


/-! ### 4. Heavy-Tail Fractional-Moment SLLN and Finite-Mean SLLN -/

section HeavyTailSLLN

private lemma betaPDFReal_le_inv_beta {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (u : ℝ) :
    betaPDFReal a b u ≤ (beta a b)⁻¹ := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  rw [betaPDFReal]; split_ifs with hu
  · have hprod : u ^ (a - 1) * (1 - u) ^ (b - 1) ≤ 1 :=
      (mul_le_mul (Real.rpow_le_one hu.1.le hu.2.le (by linarith))
        (Real.rpow_le_one (sub_nonneg.mpr hu.2.le) (by linarith [hu.1]) (by linarith))
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _) zero_le_one).trans_eq (mul_one 1)
    rw [one_div, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hprod
      (inv_nonneg.mpr (beta_pos ha0 hb0).le)).trans_eq (mul_one _)
  · exact inv_nonneg.mpr (beta_pos ha0 hb0).le

private lemma max_quantile_zero_le_of_integrable_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ : 0 < γ) (hint : Integrable (fun x : ℝ ↦ (max x 0) ^ γ) μ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    max (μ.quantile u) 0 ≤ ((∫ x, (max x 0) ^ γ ∂μ) / (1 - u)) ^ γ⁻¹ := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hC_nn : 0 ≤ ∫ x, (max x 0) ^ γ ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (le_max_right x 0) γ
  rcases le_or_gt (μ.quantile u) 0 with hq0 | hq_pos
  · rw [max_eq_right hq0]; exact Real.rpow_nonneg (div_nonneg hC_nn h1u.le) _
  · rw [max_eq_left hq_pos.le]
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (max x 0) ^ γ) μ :=
      ((measurable_id.max measurable_const).pow_const γ).aestronglyMeasurable
    have hcomp_int : IntegrableOn (fun v : ℝ ↦ (max (μ.quantile v) 0) ^ γ) (Set.Ioo (0 : ℝ) 1) :=
      (μ.measurePreserving_quantile.integrable_comp hmeas).mpr hint
    have hcomp_eq : ∫ v in Set.Ioo (0 : ℝ) 1, (max (μ.quantile v) 0) ^ γ =
        ∫ x, (max x 0) ^ γ ∂μ := by
      have hm := integral_map (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
        (f := fun x : ℝ ↦ (max x 0) ^ γ) μ.measurable_quantile.aemeasurable
        (by rwa [μ.map_quantile_volume_Ioo])
      rw [μ.map_quantile_volume_Ioo] at hm; exact hm.symm
    have hsub : Set.Ico u 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hv ↦ ⟨hu.1.trans_le hv.1, hv.2⟩
    have hlower : (1 - u) * (μ.quantile u) ^ γ ≤ ∫ x, (max x 0) ^ γ ∂μ := by
      rw [← hcomp_eq]
      calc (1 - u) * (μ.quantile u) ^ γ = ∫ _ in Set.Ico u 1, (μ.quantile u) ^ γ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
              ENNReal.toReal_ofReal h1u.le]
        _ ≤ ∫ v in Set.Ico u 1, (max (μ.quantile v) 0) ^ γ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne))
              (hcomp_int.mono_set hsub) measurableSet_Ico fun _ hv ↦
              Real.rpow_le_rpow hq_pos.le
                ((μ.monotoneOn_quantile hu (hsub hv) hv.1).trans (le_max_left _ _)) hγ.le
        _ ≤ ∫ v in Set.Ioo (0 : ℝ) 1, (max (μ.quantile v) 0) ^ γ :=
            setIntegral_mono_set hcomp_int
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (le_max_right _ _) γ) hsub.eventuallySubset
    calc μ.quantile u = ((μ.quantile u) ^ γ) ^ γ⁻¹ := by
          rw [← Real.rpow_mul hq_pos.le, mul_inv_cancel₀ hγ.ne', Real.rpow_one]
      _ ≤ ((∫ x, (max x 0) ^ γ ∂μ) / (1 - u)) ^ γ⁻¹ := Real.rpow_le_rpow
          (Real.rpow_nonneg hq_pos.le γ) ((le_div_iff₀ h1u).mpr (by linarith))
          (inv_nonneg.mpr hγ.le)

private lemma integrable_posPart_betaMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hright : Integrable (fun x : ℝ ↦ max x 0) μ ∨
      ∃ γ > 0, (1 : ℝ) < b * γ ∧ Integrable (fun x : ℝ ↦ (max x 0) ^ γ) μ) :
    Integrable (fun u : ℝ ↦ max (μ.quantile u) 0) (betaMeasure a b) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  rcases hright with h1 | ⟨γ, hγ, hγb, hintγ⟩
  · rw [integrable_betaMeasure_iff ha0 hb0]; simp_rw [smul_eq_mul]
    have hvol : IntegrableOn (fun u : ℝ ↦ max (μ.quantile u) 0) (Ioo (0 : ℝ) 1) :=
      (μ.measurePreserving_quantile.integrable_comp
        (measurable_id.max measurable_const).aestronglyMeasurable).mpr h1
    refine (((integrable_indicator_iff measurableSet_Ioo).mpr hvol).const_mul (beta a b)⁻¹).mono'
      ((measurable_betaPDFReal a b).mul
        (μ.measurable_quantile.max measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (betaPDFReal_nonneg ha0 hb0 u) (le_max_right _ _))]
      exact mul_le_mul_of_nonneg_right (betaPDFReal_le_inv_beta ha hb u) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hu, mul_zero, betaPDFReal,
        ite_eq_right (fun h ↦ hu ⟨h.1, h.2⟩), zero_mul, norm_zero]
  · have hC_nn : 0 ≤ ∫ x, (max x 0) ^ γ ∂μ :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (le_max_right x 0) γ
    have hbg : 0 < b + (-γ⁻¹) := by have : γ⁻¹ < b := by rw [inv_lt_iff_one_lt_mul₀ hγ]; linarith
                                    linarith
    have hdom : Integrable (fun u : ℝ ↦ (∫ x, (max x 0) ^ γ ∂μ) ^ γ⁻¹ *
        (u ^ (0 : ℝ) * (1 - u) ^ (-γ⁻¹))) (betaMeasure a b) :=
      ((integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha0 hb0).mpr
        ⟨by linarith, hbg⟩).const_mul _
    refine hdom.mono' (μ.measurable_quantile.max measurable_const).aestronglyMeasurable ?_
    filter_upwards [ae_mem_Ioo_betaMeasure a b] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.rpow_zero, one_mul,
      Real.rpow_neg (sub_pos.mpr hu.2).le, ← Real.inv_rpow (sub_pos.mpr hu.2).le,
      ← Real.mul_rpow hC_nn (inv_nonneg.mpr (sub_pos.mpr hu.2).le), ← div_eq_mul_inv]
    exact max_quantile_zero_le_of_integrable_rpow hγ hintγ hu

private lemma integrable_posPart_rpow_map_neg {μ : Measure ℝ} {δ : ℝ}
    (hint : Integrable (fun x : ℝ ↦ (max (-x) 0) ^ δ) μ) :
    Integrable (fun x : ℝ ↦ (max x 0) ^ δ) (μ.map Neg.neg) :=
  (integrable_map_measure (μ := μ)
    (((measurable_id.max measurable_const).pow_const δ).aestronglyMeasurable :
      AEStronglyMeasurable (fun x : ℝ ↦ (max x 0) ^ δ) (μ.map Neg.neg))
    measurable_neg.aemeasurable).mpr hint

private lemma integrable_posPart_map_neg {μ : Measure ℝ}
    (hint : Integrable (fun x : ℝ ↦ max (-x) 0) μ) :
    Integrable (fun x : ℝ ↦ max x 0) (μ.map Neg.neg) :=
  (integrable_map_measure (μ := μ)
    ((measurable_id.max measurable_const).aestronglyMeasurable :
      AEStronglyMeasurable (fun x : ℝ ↦ max x 0) (μ.map Neg.neg))
    measurable_neg.aemeasurable).mpr hint

private lemma integrable_max_neg_of_map_neg (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {a b : ℝ}
    (h : Integrable (fun u : ℝ ↦ max ((ρ.map Neg.neg).quantile u) 0) (betaMeasure b a)) :
    Integrable (fun u : ℝ ↦ max (-ρ.quantile u) 0) (betaMeasure a b) := by
  have hm : AEStronglyMeasurable (fun u : ℝ ↦ max ((ρ.map Neg.neg).quantile u) 0)
      ((betaMeasure a b).map (fun x : ℝ ↦ 1 - x)) :=
    ((ρ.map Neg.neg).measurable_quantile.max measurable_const).aestronglyMeasurable
  rw [← betaMeasure_map_one_sub a b] at h
  exact ((integrable_map_measure hm (by fun_prop : Measurable fun x : ℝ ↦ 1 - x).aemeasurable).mp
    h).congr ((ae_quantile_neg_one_sub ρ a b).mono fun _ hu ↦ by
      simp only [Function.comp_apply, hu])

/-- Under heavy-tail fractional-moment (or finite-mean) conditions on the right and left tails,
`μ.quantile` is integrable against `betaMeasure j (m - j + 1)`. -/
theorem integrable_quantile_betaMeasure_of_fractional_moments {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hright : Integrable (fun x : ℝ ↦ max x 0) μ ∨
      ∃ γ > 0, (1 : ℝ) < ((m - j + 1 : ℕ) : ℝ) * γ ∧ Integrable (fun x : ℝ ↦ (max x 0) ^ γ) μ)
    (hleft : Integrable (fun x : ℝ ↦ max (-x) 0) μ ∨
      ∃ δ > 0, (1 : ℝ) < (j : ℝ) * δ ∧ Integrable (fun x : ℝ ↦ (max (-x) 0) ^ δ) μ) :
    Integrable μ.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)) := by
  have ha1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hb1 : (1 : ℝ) ≤ (m : ℝ) - (j : ℝ) + 1 := by
    have hjm' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    linarith
  have hcast_b : ((m - j + 1 : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hjm, Nat.cast_one]
  have hpos := integrable_posPart_betaMeasure ha1 hb1 (by rwa [hcast_b] at hright)
  have hneg := integrable_max_neg_of_map_neg μ (integrable_posPart_betaMeasure hb1 ha1
    (hleft.elim (fun h1 ↦ Or.inl (integrable_posPart_map_neg h1))
      (fun ⟨δ, hδ, hδj, hintδ⟩ ↦ Or.inr ⟨δ, hδ, hδj, integrable_posPart_rpow_map_neg hintδ⟩)))
  exact (hpos.sub hneg).congr (ae_of_all _ fun u ↦ max_zero_sub_max_neg_zero_eq_self (μ.quantile u))

private lemma tendsto_quantile_of_tendsto_ks {μ : Measure ℝ}
    {ν : ℕ → Measure ℝ}
    (hks : Tendsto (fun n ↦ kolmogorovSmirnovDist (ν n) μ) atTop (𝓝 0))
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousWithinAt μ.quantile (Set.Ioo (0 : ℝ) 1) u) :
    Tendsto (fun n ↦ (ν n).quantile u) atTop (𝓝 (μ.quantile u)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((hcont.continuousAt (Ioo_mem_nhds hu.1 hu.2)).eventually (Metric.ball_mem_nhds _ hε))
  let δ' := min (δ / 2) (min (u / 2) ((1 - u) / 2))
  have hδ' : 0 < δ' := lt_min (half_pos hδ) (lt_min (half_pos hu.1) (half_pos (sub_pos.mpr hu.2)))
  have hδ'_le1 : δ' ≤ u / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'_le2 : δ' ≤ (1 - u) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlo_mem : u - δ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hhi_mem : u + δ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hlo_b : |μ.quantile (u - δ') - μ.quantile u| < ε := by
    simpa [Real.dist_eq] using hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ']
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  have hhi_b : |μ.quantile (u + δ') - μ.quantile u| < ε := by
    simpa [Real.dist_eq] using hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ']
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  filter_upwards [hks.eventually (Iio_mem_nhds hδ')] with n hn
  have hhi_le : (ν n).quantile u ≤ μ.quantile (u + δ') := by
    rw [Measure.quantile_le_iff _ hu.1 hu.2]
    have h1 := abs_cdf_sub_le_kolmogorovSmirnovDist (ν n) μ (μ.quantile (u + δ'))
    linarith [(abs_le.mp (h1.trans hn.le)).1, Measure.le_cdf_quantile μ hhi_mem.2]
  have hlo_le : μ.quantile (u - δ') ≤ (ν n).quantile u := by
    rw [Measure.quantile_le_iff _ hlo_mem.1 hlo_mem.2]
    have h1 := abs_cdf_sub_le_kolmogorovSmirnovDist (ν n) μ ((ν n).quantile u)
    linarith [(abs_le.mp (h1.trans hn.le)).2, Measure.le_cdf_quantile (ν n) hu.2]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hlo_b).1], by linarith [(abs_lt.mp hhi_b).2]⟩

private lemma setIntegral_Ico_right_rpow_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {a b γ η : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hγ : 0 < γ) (hγb : 1 < b * γ)
    (hη0 : 0 < η) (hη1 : η < 1) (hint1 : Integrable (fun x : ℝ ↦ max x 0) ρ)
    (hintγ : Integrable (fun x : ℝ ↦ (max x 0) ^ γ) ρ) :
    ∫ u in Set.Ico (1 - η) 1, max (ρ.quantile u) 0 ∂betaMeasure a b ≤
      (beta a b)⁻¹ * (∫ x, (max x 0) ^ γ ∂ρ) ^ γ⁻¹ * (η ^ (b - γ⁻¹) / (b - γ⁻¹)) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hβ_pos : 0 < (beta a b)⁻¹ := inv_pos.mpr (beta_pos ha0 hb0)
  have hbg : 0 < b - γ⁻¹ := by have : γ⁻¹ < b := by rw [inv_lt_iff_one_lt_mul₀ hγ]; linarith
                               linarith
  have hC_nn : 0 ≤ ∫ x, (max x 0) ^ γ ∂ρ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (le_max_right x 0) γ
  have hpow_int : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (b - 1 - γ⁻¹)) (Set.Ioo (1 - η) 1) := by
    have hI : IntegrableOn (fun v : ℝ ↦ v ^ (b - 1 - γ⁻¹)) (Set.Ioo (0 : ℝ) η) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hη0.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := η) (by linarith))
    have hm1 : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
    have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u)
        (volume.restrict (Set.Ioo (1 - η) 1)) (volume.restrict (Set.Ioo (0 : ℝ) η)) := by
      refine ⟨hm1, Measure.ext fun s hs ↦ ?_⟩
      rw [Measure.map_apply hm1 hs, Measure.restrict_apply (hm1 hs), Measure.restrict_apply hs]
      have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) η) =
          (fun u : ℝ ↦ 1 - u) ⁻¹' s ∩ Set.Ioo (1 - η) 1 := by
        ext u; simp only [mem_preimage, mem_inter_iff, mem_Ioo]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
      rw [← hpre, ← Measure.map_apply hm1 (hs.inter measurableSet_Ioo),
        Measure.map_sub_left_eq_self]
    exact (hmp.integrable_comp_emb (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding).mpr hI
  have hval : ∫ u in Set.Ioo (1 - η) 1, (1 - u) ^ (b - 1 - γ⁻¹) = η ^ (b - γ⁻¹) / (b - γ⁻¹) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 1 - η ≤ 1),
      intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (b - 1 - γ⁻¹)) 1,
      sub_self, sub_sub_cancel, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < b - 1 - γ⁻¹)),
      show b - 1 - γ⁻¹ + 1 = b - γ⁻¹ by ring, Real.zero_rpow hbg.ne', sub_zero]
  have hlhs : ∫ u in Set.Ico (1 - η) 1, max (ρ.quantile u) 0 ∂betaMeasure a b =
      ∫ u in Set.Ioo (1 - η) 1, betaPDFReal a b u * max (ρ.quantile u) 0 := by
    rw [← integral_indicator measurableSet_Ico, integral_betaMeasure_eq ha0 hb0,
      show (fun x ↦ betaPDFReal a b x •
          (Set.Ico (1 - η) 1).indicator (fun u ↦ max (ρ.quantile u) 0) x) =
        (Set.Ico (1 - η) 1).indicator (fun u ↦ betaPDFReal a b u * max (ρ.quantile u) 0) from
        funext fun u ↦ by by_cases h : u ∈ Set.Ico (1 - η) 1 <;> simp [h],
      integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioo]
  rw [hlhs, ← hval, ← integral_const_mul]
  refine setIntegral_mono_on (((integrable_betaMeasure_iff ha0 hb0).mp
    (integrable_posPart_betaMeasure ha hb (Or.inl hint1))).integrableOn)
    (hpow_int.const_mul _) measurableSet_Ioo fun u hu ↦ ?_
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1, hη1], hu.2⟩
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hpdf : betaPDFReal a b u ≤ (beta a b)⁻¹ * (1 - u) ^ (b - 1) := by
    rw [betaPDFReal, ite_eq_left ⟨hu01.1, hu01.2⟩, one_div]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_one hu01.1.le hu01.2.le (by linarith)) hβ_pos.le).trans_eq (mul_one _))
      (Real.rpow_nonneg h1u.le _)
  have hq := max_quantile_zero_le_of_integrable_rpow hγ hintγ hu01
  rw [Real.div_rpow hC_nn h1u.le, div_eq_mul_inv, ← Real.rpow_neg h1u.le] at hq
  calc betaPDFReal a b u * max (ρ.quantile u) 0
      ≤ ((beta a b)⁻¹ * (1 - u) ^ (b - 1)) * ((∫ x, (max x 0) ^ γ ∂ρ) ^ γ⁻¹ * (1 - u) ^ (-γ⁻¹)) :=
        mul_le_mul hpdf hq (le_max_right _ _) (mul_nonneg hβ_pos.le (Real.rpow_nonneg h1u.le _))
    _ = (beta a b)⁻¹ * (∫ x, (max x 0) ^ γ ∂ρ) ^ γ⁻¹ * (1 - u) ^ (b - 1 - γ⁻¹) := by
        rw [show (1 - u) ^ (b - 1 - γ⁻¹) = (1 - u) ^ (b - 1) * (1 - u) ^ (-γ⁻¹) by
          rw [← Real.rpow_add h1u, show b - 1 + -γ⁻¹ = b - 1 - γ⁻¹ by ring]]; ring

private lemma tendsto_setIntegral_Ioo_quantile_posPart {μ : Measure ℝ}
    {ν : ℕ → Measure ℝ}
    (hks : Tendsto (fun n ↦ kolmogorovSmirnovDist (ν n) μ) atTop (𝓝 0))
    {η : ℝ} (hη0 : 0 < η) (ρ_meas : Measure ℝ) (hρ_ac : ρ_meas ≪ volume)
    (hρ_fin : ρ_meas (Set.Ioo (0 : ℝ) (1 - η)) ≠ ∞) :
    Tendsto (fun n ↦ ∫ u in Set.Ioo (0 : ℝ) (1 - η), max ((ν n).quantile u) 0 ∂ρ_meas)
      atTop (𝓝 (∫ u in Set.Ioo (0 : ℝ) (1 - η), max (μ.quantile u) 0 ∂ρ_meas)) := by
  have hhi : 1 - η / 2 < 1 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hks.eventually (Iio_mem_nhds (half_pos hη0)))
  have hvol_ae : ∀ᵐ u ∂(ρ_meas.restrict (Set.Ioo (0 : ℝ) (1 - η))),
      Tendsto (fun n ↦ max ((ν n).quantile u) 0) atTop (𝓝 (max (μ.quantile u) 0)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hρ_ac (μ.monotoneOn_quantile.countable_not_continuousWithinAt.ae_notMem volume)]
      with u hu huIoo
    have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨huIoo.1, huIoo.2.trans (by linarith)⟩
    exact (tendsto_quantile_of_tendsto_ks hks hu01 (by by_contra h; exact hu ⟨hu01, h⟩)).max
      tendsto_const_nhds
  refine (tendsto_add_atTop_iff_nat N).mp (tendsto_integral_of_dominated_convergence
    (fun _ ↦ max (μ.quantile (1 - η / 2)) 0)
    (fun n ↦ ((ν (n + N)).measurable_quantile.max measurable_const).aestronglyMeasurable)
    (integrableOn_const (hs := hρ_fin)) (fun n ↦ ?_)
    (hvol_ae.mono fun _ hu ↦ hu.comp (tendsto_add_atTop_nat N)))
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine ae_of_all _ fun u hu ↦ ?_
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by linarith)⟩
  have hle : (ν (n + N)).quantile u ≤ μ.quantile (1 - η / 2) := by
    rw [Measure.quantile_le_iff _ hu01.1 hu01.2]
    have hd := abs_cdf_sub_le_kolmogorovSmirnovDist (ν (n + N)) μ (μ.quantile (1 - η / 2))
    linarith [(abs_le.mp (hd.trans (hN (n + N) (Nat.le_add_left N n)).le)).1,
      Measure.le_cdf_quantile μ hhi, hu.2]
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact max_le_max hle le_rfl

private lemma tendsto_tail_quantile_posPart_zero {μ : Measure ℝ}
    (ρ_meas : Measure ℝ) (hρ_ae : ∀ᵐ u ∂ρ_meas, u ∈ Set.Ioo (0 : ℝ) 1)
    (hint : Integrable (fun u : ℝ ↦ max (μ.quantile u) 0) ρ_meas) :
    Tendsto (fun η : ℝ ↦ ∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 ∂ρ_meas)
      (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun η : ℝ ↦ ∫ u,
      (Set.Ico (1 - η) 1).indicator (fun t : ℝ ↦ max (μ.quantile t) 0) u ∂ρ_meas)
      (𝓝[>] 0) (𝓝 (∫ u, (0 : ℝ) ∂ρ_meas)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ max (μ.quantile u) 0)
      (Eventually.of_forall fun η ↦
        ((μ.measurable_quantile.max measurable_const).indicator
          measurableSet_Ico).aestronglyMeasurable)
      (Eventually.of_forall fun η ↦ ae_of_all _ fun u ↦ by
        by_cases h : u ∈ Set.Ico (1 - η) 1
        · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        · rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _)
      hint ?_
    filter_upwards [hρ_ae] with u hu
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hu.2)] with η hη
    rw [Set.indicator_of_notMem (fun h ↦ by linarith [h.1, hη.2])]
  rw [integral_zero] at hlim; exact hlim.congr fun η ↦ integral_indicator measurableSet_Ico

private lemma Ioo_union_Ico_eq_Ioo {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    Set.Ioo (0 : ℝ) (1 - η) ∪ Set.Ico (1 - η) 1 = Set.Ioo (0 : ℝ) 1 := by
  ext u; simp only [mem_union, mem_Ioo, mem_Ico]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans (by linarith)⟩)
    (fun h2 ↦ ⟨by linarith [h2.1], h2.2⟩),
    fun ⟨h1, h2⟩ ↦ (lt_or_ge u (1 - η)).elim (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h, h2⟩)⟩

private lemma tail_Ico_small_of_first_moment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b ε : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hε : 0 < ε)
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hks : Tendsto (fun n ↦ kolmogorovSmirnovDist (ν n) μ) atTop (𝓝 0))
    (hν_int : ∀ n, Integrable (fun x : ℝ ↦ max x 0) (ν n))
    (h1 : Integrable (fun x : ℝ ↦ max x 0) μ)
    (hmean : Tendsto (fun n ↦ ∫ x, max x 0 ∂ν n) atTop (𝓝 (∫ x, max x 0 ∂μ)))
    (htail_μ : Tendsto (fun η : ℝ ↦ ∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0
      ∂betaMeasure a b) (𝓝[>] 0) (𝓝 0)) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      (∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 ∂betaMeasure a b < ε / 3) ∧
      ∀ᶠ n in atTop,
        ∫ u in Set.Ico (1 - η) 1, max ((ν n).quantile u) 0 ∂betaMeasure a b < ε / 3 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hβ_pos : 0 < (beta a b)⁻¹ := inv_pos.mpr (beta_pos ha0 hb0)
  have htail_vol := tendsto_tail_quantile_posPart_zero (volume.restrict (Set.Ioo 0 1))
    (ae_restrict_mem measurableSet_Ioo) ((μ.measurePreserving_quantile.integrable_comp
      (measurable_id.max measurable_const).aestronglyMeasurable).mpr h1)
  have hε_v : 0 < ε / (6 * (beta a b)⁻¹) := div_pos hε (by positivity)
  obtain ⟨η, hη, hηβ, hηv⟩ := (show ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 ∂betaMeasure a b < ε / 3) ∧
      (∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 ∂(volume.restrict (Set.Ioo 0 1)) <
        ε / (6 * (beta a b)⁻¹)) by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      htail_μ.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)),
      htail_vol.eventually (Iio_mem_nhds hε_v)] with _ h1' h2' h3'
    exact ⟨h1', h2', h3'⟩).exists
  have hηv' : ∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 < ε / (6 * (beta a b)⁻¹) := by
    rwa [Measure.restrict_restrict measurableSet_Ico, Set.inter_eq_left.mpr
      (show Set.Ico (1 - η) 1 ⊆ Set.Ioo (0 : ℝ) 1 from fun _ hu ↦ ⟨by linarith [hu.1, hη.2], hu.2⟩)]
      at hηv
  refine ⟨η, hη, hηβ, ?_⟩
  have hsplit_vol (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
      (hρ : Integrable (fun x : ℝ ↦ max x 0) ρ) :
      ∫ u in Set.Ico (1 - η) 1, max (ρ.quantile u) 0 =
        (∫ x, max x 0 ∂ρ) - ∫ u in Set.Ioo (0 : ℝ) (1 - η), max (ρ.quantile u) 0 := by
    have hq : IntegrableOn (fun u : ℝ ↦ max (ρ.quantile u) 0) (Set.Ioo (0 : ℝ) 1) :=
      (ρ.measurePreserving_quantile.integrable_comp
        (measurable_id.max measurable_const).aestronglyMeasurable).mpr hρ
    have htot : ∫ u in Set.Ioo (0 : ℝ) 1, max (ρ.quantile u) 0 = ∫ x, max x 0 ∂ρ := by
      have hm := integral_map (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (f := fun x : ℝ ↦ max x 0)
        ρ.measurable_quantile.aemeasurable (measurable_id.max measurable_const).aestronglyMeasurable
      rw [ρ.map_quantile_volume_Ioo] at hm; exact hm.symm
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 - η)) (Set.Ico (1 - η) 1) :=
      Set.disjoint_left.mpr fun _ h1' h2' ↦ h1'.2.not_ge h2'.1
    have hadd := setIntegral_union hdisj measurableSet_Ico
      (hq.mono_set fun _ h ↦ ⟨h.1, h.2.trans (by linarith [hη.1])⟩)
      (hq.mono_set fun _ h ↦ ⟨by linarith [h.1, hη.2], h.2⟩)
    rw [Ioo_union_Ico_eq_Ioo hη.1 hη.2, htot] at hadd; linarith
  have htail_lim : Tendsto (fun n ↦ ∫ u in Set.Ico (1 - η) 1, max ((ν n).quantile u) 0)
      atTop (𝓝 (∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0)) := by
    rw [hsplit_vol μ h1]
    exact (hmean.sub (tendsto_setIntegral_Ioo_quantile_posPart hks hη.1 volume
      Measure.AbsolutelyContinuous.rfl measure_Ioo_lt_top.ne)).congr
      fun n ↦ (hsplit_vol (ν n) (hν_int n)).symm
  have hlt_bd : ∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 < ε / (3 * (beta a b)⁻¹) :=
    hηv'.trans (div_lt_div_of_pos_left hε (by positivity) (by linarith))
  filter_upwards [htail_lim.eventually (Iio_mem_nhds hlt_bd)] with n hn
  have hβ_le : ∫ u in Set.Ico (1 - η) 1, max ((ν n).quantile u) 0 ∂betaMeasure a b ≤
      (beta a b)⁻¹ * ∫ u in Set.Ico (1 - η) 1, max ((ν n).quantile u) 0 := by
    have hq_n0 : IntegrableOn (fun u : ℝ ↦ max ((ν n).quantile u) 0) (Set.Ioo (0 : ℝ) 1) :=
      ((ν n).measurePreserving_quantile.integrable_comp
        (measurable_id.max measurable_const).aestronglyMeasurable).mpr (hν_int n)
    have hq_n : IntegrableOn (fun u : ℝ ↦ max ((ν n).quantile u) 0) (Set.Ico (1 - η) 1) :=
      hq_n0.mono_set fun _ h ↦ ⟨by linarith [h.1, hη.2], h.2⟩
    have hlhs : ∫ u in Set.Ico (1 - η) 1, max ((ν n).quantile u) 0 ∂betaMeasure a b =
        ∫ u in Set.Ico (1 - η) 1, betaPDFReal a b u * max ((ν n).quantile u) 0 := by
      rw [← integral_indicator measurableSet_Ico, integral_betaMeasure_eq ha0 hb0,
        ← integral_indicator measurableSet_Ico]
      congr 1; ext u; by_cases h : u ∈ Set.Ico (1 - η) 1 <;> simp [h]
    rw [hlhs, ← integral_const_mul]
    exact setIntegral_mono_on (((integrable_betaMeasure_iff ha0 hb0).mp
      (integrable_posPart_betaMeasure ha hb (Or.inl (hν_int n)))).integrableOn)
      (hq_n.const_mul _) measurableSet_Ico
      fun u _ ↦ mul_le_mul_of_nonneg_right (betaPDFReal_le_inv_beta ha hb u) (le_max_right _ _)
  have hmul := mul_lt_mul_of_pos_left hn hβ_pos
  have hcancel : (beta a b)⁻¹ * (ε / (3 * (beta a b)⁻¹)) = ε / 3 := by
    field_simp [(beta_pos ha0 hb0).ne']
  linarith

private lemma tail_Ico_small_of_rpow_moment {μ : Measure ℝ}
    {a b ε γ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hε : 0 < ε) (hγ : 0 < γ) (hγb : 1 < b * γ)
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hν_int : ∀ n, Integrable (fun x : ℝ ↦ max x 0) (ν n))
    (hνγ : ∀ n, Integrable (fun x : ℝ ↦ (max x 0) ^ γ) (ν n))
    (hmeanγ : Tendsto (fun n ↦ ∫ x, (max x 0) ^ γ ∂ν n) atTop (𝓝 (∫ x, (max x 0) ^ γ ∂μ)))
    (htail_μ : Tendsto (fun η : ℝ ↦ ∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0
      ∂betaMeasure a b) (𝓝[>] 0) (𝓝 0)) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      (∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 ∂betaMeasure a b < ε / 3) ∧
      ∀ᶠ n in atTop,
        ∫ u in Set.Ico (1 - η) 1, max ((ν n).quantile u) 0 ∂betaMeasure a b < ε / 3 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hβ_pos : 0 < (beta a b)⁻¹ := inv_pos.mpr (beta_pos ha0 hb0)
  have hbg : 0 < b - γ⁻¹ := by have : γ⁻¹ < b := by rw [inv_lt_iff_one_lt_mul₀ hγ]; linarith
                               linarith
  let M₀ : ℝ := (∫ x, (max x 0) ^ γ ∂μ) + 1
  let K : ℝ := (beta a b)⁻¹ * M₀ ^ γ⁻¹ / (b - γ⁻¹)
  have hpow_lim : Tendsto (fun η : ℝ ↦ K * η ^ (b - γ⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun η : ℝ ↦ K * η ^ (b - γ⁻¹)) (𝓝[>] 0) (𝓝 (K * (0 : ℝ) ^ (b - γ⁻¹))) :=
      ((Real.continuousAt_rpow_const 0 (b - γ⁻¹) (Or.inr hbg.le)).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul K
    rwa [Real.zero_rpow hbg.ne', mul_zero] at h
  obtain ⟨η, hη, hηβ, hηK⟩ := (show ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 ∂betaMeasure a b < ε / 3) ∧
      K * η ^ (b - γ⁻¹) < ε / 3 by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      htail_μ.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)),
      hpow_lim.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))] with _ h1 h2 h3
    exact ⟨h1, h2, h3⟩).exists
  refine ⟨η, hη, hηβ, ?_⟩
  filter_upwards [hmeanγ.eventually (Iio_mem_nhds (lt_add_one _))] with n hn
  have hC_nn : 0 ≤ ∫ x, (max x 0) ^ γ ∂ν n :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (le_max_right x 0) γ
  have hβ_le := setIntegral_Ico_right_rpow_le ha hb hγ hγb hη.1 hη.2 (hν_int n) (hνγ n)
  have hbound : (beta a b)⁻¹ * (∫ x, (max x 0) ^ γ ∂ν n) ^ γ⁻¹ * (η ^ (b - γ⁻¹) / (b - γ⁻¹)) ≤
      K * η ^ (b - γ⁻¹) := by
    dsimp [K]
    have hmul := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hC_nn hn.le (inv_nonneg.mpr hγ.le))
      (mul_nonneg hβ_pos.le (div_nonneg (Real.rpow_nonneg hη.1.le (b - γ⁻¹)) hbg.le))
    linarith [show (beta a b)⁻¹ * (∫ x, (max x 0) ^ γ ∂ν n) ^ γ⁻¹ * (η ^ (b - γ⁻¹) / (b - γ⁻¹)) =
        (∫ x, (max x 0) ^ γ ∂ν n) ^ γ⁻¹ * ((beta a b)⁻¹ * (η ^ (b - γ⁻¹) / (b - γ⁻¹))) by ring,
      show M₀ ^ γ⁻¹ * ((beta a b)⁻¹ * (η ^ (b - γ⁻¹) / (b - γ⁻¹))) =
        (beta a b)⁻¹ * M₀ ^ γ⁻¹ / (b - γ⁻¹) * η ^ (b - γ⁻¹) by ring]
  linarith

private lemma tendsto_integral_posPart_of_ks_and_moment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    (hks : Tendsto (fun n ↦ kolmogorovSmirnovDist (ν n) μ) atTop (𝓝 0))
    (hν_int : ∀ n, Integrable (fun x : ℝ ↦ max x 0) (ν n))
    (hright : (Integrable (fun x : ℝ ↦ max x 0) μ ∧
        Tendsto (fun n ↦ ∫ x, max x 0 ∂ν n) atTop (𝓝 (∫ x, max x 0 ∂μ))) ∨
      ∃ γ > 0, (1 : ℝ) < b * γ ∧ Integrable (fun x : ℝ ↦ (max x 0) ^ γ) μ ∧
        (∀ n, Integrable (fun x : ℝ ↦ (max x 0) ^ γ) (ν n)) ∧
        Tendsto (fun n ↦ ∫ x, (max x 0) ^ γ ∂ν n) atTop (𝓝 (∫ x, (max x 0) ^ γ ∂μ))) :
    Tendsto (fun n ↦ ∫ u, max ((ν n).quantile u) 0 ∂betaMeasure a b) atTop
      (𝓝 (∫ u, max (μ.quantile u) 0 ∂betaMeasure a b)) := by
  let β := betaMeasure a b
  have _ : IsProbabilityMeasure β :=
    isProbabilityMeasureBeta (lt_of_lt_of_le zero_lt_one ha) (lt_of_lt_of_le zero_lt_one hb)
  have hqμ_int := integrable_posPart_betaMeasure ha hb (hright.elim (fun h ↦ Or.inl h.1)
    (fun ⟨γ, hγ, hγb, hint, _, _⟩ ↦ Or.inr ⟨γ, hγ, hγb, hint⟩))
  have hqν_int (n : ℕ) := integrable_posPart_betaMeasure ha hb (Or.inl (hν_int n))
  have hsplit (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
      (hρ : Integrable (fun u : ℝ ↦ max (ρ.quantile u) 0) β) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
      ∫ u, max (ρ.quantile u) 0 ∂β =
        (∫ u in Set.Ioo (0 : ℝ) (1 - η), max (ρ.quantile u) 0 ∂β) +
        (∫ u in Set.Ico (1 - η) 1, max (ρ.quantile u) 0 ∂β) := by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 - η)) (Set.Ico (1 - η) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
        ((ae_mem_Ioo_betaMeasure a b).mono fun _ hu h ↦ (h hu).elim),
      ← Ioo_union_Ico_eq_Ioo hη0 hη1,
      setIntegral_union hdisj measurableSet_Ico hρ.integrableOn hρ.integrableOn]
  have htail_μ := tendsto_tail_quantile_posPart_zero β (ae_mem_Ioo_betaMeasure a b) hqμ_int
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨η, hη, hημ, hην⟩ : ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      (∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 ∂β < ε / 3) ∧
      ∀ᶠ n in atTop, ∫ u in Set.Ico (1 - η) 1, max ((ν n).quantile u) 0 ∂β < ε / 3 := by
    rcases hright with ⟨h1, hmean⟩ | ⟨γ, hγ, hγb, _, hνγ, hmeanγ⟩
    · exact tail_Ico_small_of_first_moment ha hb hε hks hν_int h1 hmean htail_μ
    · exact tail_Ico_small_of_rpow_moment ha hb hε hγ hγb hν_int hνγ hmeanγ htail_μ
  have hbulk_β := tendsto_setIntegral_Ioo_quantile_posPart hks hη.1 β
    (withDensity_absolutelyContinuous _ _) (measure_ne_top _ _)
  filter_upwards [hην, Metric.tendsto_nhds.mp hbulk_β (ε / 3) (by positivity)] with n hn_t hn_b
  rw [Real.dist_eq] at hn_b ⊢
  rw [hsplit (ν n) (hqν_int n) η hη.1 hη.2, hsplit μ hqμ_int η hη.1 hη.2]
  have ht1 : 0 ≤ ∫ u in Set.Ico (1 - η) 1, max ((ν n).quantile u) 0 ∂β :=
    setIntegral_nonneg measurableSet_Ico fun _ _ ↦ le_max_right _ _
  have ht2 : 0 ≤ ∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 ∂β :=
    setIntegral_nonneg measurableSet_Ico fun _ _ ↦ le_max_right _ _
  have htri : |((∫ u in Set.Ioo (0 : ℝ) (1 - η), max ((ν n).quantile u) 0 ∂β) +
        ∫ u in Set.Ico (1 - η) 1, max ((ν n).quantile u) 0 ∂β) -
      ((∫ u in Set.Ioo (0 : ℝ) (1 - η), max (μ.quantile u) 0 ∂β) +
        ∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 ∂β)| ≤
      |(∫ u in Set.Ioo (0 : ℝ) (1 - η), max ((ν n).quantile u) 0 ∂β) -
          ∫ u in Set.Ioo (0 : ℝ) (1 - η), max (μ.quantile u) 0 ∂β| +
        |(∫ u in Set.Ico (1 - η) 1, max ((ν n).quantile u) 0 ∂β) -
          ∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 ∂β| := by
    rw [show ∀ w x y z : ℝ, (w + x) - (y + z) = (w - y) + (x - z) by intros; ring]
    exact abs_add_le _ _
  have hdt : |(∫ u in Set.Ico (1 - η) 1, max ((ν n).quantile u) 0 ∂β) -
      ∫ u in Set.Ico (1 - η) 1, max (μ.quantile u) 0 ∂β| < 2 * (ε / 3) := by
    rw [abs_lt]; constructor <;> linarith
  linarith

private lemma kolmogorovSmirnovDist_map_neg (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    kolmogorovSmirnovDist (μ.map Neg.neg) (ν.map Neg.neg) ≤ 2 * kolmogorovSmirnovDist μ ν := by
  rw [kolmogorovSmirnovDist_le_iff]; intro t
  have hcdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      cdf (ρ.map Neg.neg) t = 1 - ρ.real (Set.Iio (-t)) := by
    rw [Measure.cdf_map _ _ measurable_neg.aemeasurable,
      show (Neg.neg ⁻¹' Set.Iic t : Set ℝ) = (Set.Iio (-t))ᶜ by ext y; simp,
      probReal_compl_eq_one_sub measurableSet_Iio]
  rw [hcdf μ, hcdf ν, show (1 - μ.real (Set.Iio (-t))) - (1 - ν.real (Set.Iio (-t))) =
    -(μ.real (Set.Iio (-t)) - ν.real (Set.Iio (-t))) by ring, abs_neg]
  have hlim (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Tendsto (fun k : ℕ ↦ cdf ρ (-t - ((k : ℝ) + 1)⁻¹)) atTop (𝓝 (ρ.real (Set.Iio (-t)))) := by
    have hlt : Tendsto (fun k : ℕ ↦ -t - ((k : ℝ) + 1)⁻¹) atTop (𝓝[<] (-t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)),
        Eventually.of_forall fun _ ↦ Set.mem_Iio.mpr (sub_lt_self _ (by positivity))⟩
    have hl := ((cdf ρ).mono.tendsto_leftLim (-t)).comp hlt; rwa [Measure.leftLim_cdf] at hl
  exact (le_of_tendsto (((hlim μ).sub (hlim ν)).abs) (Eventually.of_forall fun _ ↦
    abs_cdf_sub_le_kolmogorovSmirnovDist μ ν _)).trans
    (by linarith [kolmogorovSmirnovDist_nonneg μ ν])

private lemma integrable_empiricalMeasure (x : ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    Integrable f (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure]
  exact integrable_finsetSum_measure.mpr fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure (by simp)

private lemma slln_empirical_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    {g : ℝ → ℝ} (hg : Measurable g) (hint : Integrable g μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ∫ x, g x ∂(TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n : Measure ℝ))
      atTop (𝓝 (∫ x, g x ∂μ)) := by
  let Y : ℕ → Ω → ℝ := fun k ↦ g ∘ X k
  have hY0 : Integrable (Y 0) P :=
    (integrable_map_measure (by rw [(hlaw 0).map_eq]; exact hint.aestronglyMeasurable)
      (hlaw 0).aemeasurable).mp (by rwa [(hlaw 0).map_eq])
  have hmean : ∫ ω, Y 0 ω ∂P = ∫ x, g x ∂μ := by
    have hm := integral_map (hlaw 0).aemeasurable
      (by rw [(hlaw 0).map_eq]; exact hint.aestronglyMeasurable)
    rw [(hlaw 0).map_eq] at hm; exact hm.symm
  have hsl := strong_law_ae_real Y hY0 (fun i j hij ↦ (hindep.indepFun hij).comp hg hg) fun k ↦
    ⟨hg.aemeasurable.comp_aemeasurable (hlaw k).aemeasurable,
     hg.aemeasurable.comp_aemeasurable (hlaw 0).aemeasurable, by
      dsimp [Y]
      rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hlaw k).aemeasurable,
        ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hlaw 0).aemeasurable,
        (hlaw k).map_eq, (hlaw 0).map_eq]⟩
  rw [hmean] at hsl
  filter_upwards [hsl] with ω hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  dsimp only [Function.comp_apply, Y]
  rw [TauCeti.Probability.integral_empiricalMeasure hg.stronglyMeasurable, smul_eq_mul,
    div_eq_inv_mul]

/-- **Heavy-tail fractional-moment Strong Law of Large Numbers** for `expectedOrderStatEst`:
for i.i.d. real random variables `X : ℕ → Ω → ℝ` with common law `μ` and `1 ≤ j ≤ m`, if the right
tail has a finite first moment or a finite fractional moment of order `γ > 1 / (m - j + 1)` and
the left tail has a finite first moment or a finite fractional moment of order `δ > 1 / j`, then
`expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω) → expectedOrderStat μ j m` almost surely. -/
theorem tendsto_expectedOrderStatEst_ae_of_fractional_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hright : Integrable (fun x : ℝ ↦ max x 0) μ ∨
      ∃ γ > 0, (1 : ℝ) < ((m - j + 1 : ℕ) : ℝ) * γ ∧ Integrable (fun x : ℝ ↦ (max x 0) ^ γ) μ)
    (hleft : Integrable (fun x : ℝ ↦ max (-x) 0) μ ∨
      ∃ δ > 0, (1 : ℝ) < (j : ℝ) * δ ∧ Integrable (fun x : ℝ ↦ (max (-x) 0) ^ δ) μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat μ j m)) := by
  have ha1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hb1 : (1 : ℝ) ≤ (m : ℝ) - (j : ℝ) + 1 := by
    have hjm' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    linarith
  have hcast_b : ((m - j + 1 : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hjm, Nat.cast_one]
  let X' : ℕ → Ω → ℝ := fun k ↦ (hlaw k).aemeasurable.mk (X k)
  have hX'_ae : ∀ k, X k =ᵐ[P] X' k := fun k ↦ (hlaw k).aemeasurable.ae_eq_mk
  have hgc_X : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n : Measure ℝ) μ) atTop (𝓝 0) := by
    filter_upwards [tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae
        (fun k ↦ (hlaw k).aemeasurable.measurable_mk)
        (fun k ↦ (Measure.map_congr (hX'_ae k).symm).trans (hlaw k).map_eq)
        (fun i j hij ↦ (hindep.indepFun hij).congr (hX'_ae i) (hX'_ae j)),
      ae_all_iff.mpr hX'_ae] with ω hω heq
    rwa [show (fun k ↦ X k ω) = (fun k ↦ X' k ω) from funext heq]
  have hright_ae : ∀ᵐ ω ∂P,
      (Integrable (fun x : ℝ ↦ max x 0) μ ∧ Tendsto (fun n ↦ ∫ x, max x 0 ∂
          (TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n : Measure ℝ))
          atTop (𝓝 (∫ x, max x 0 ∂μ))) ∨
      ∃ γ > 0, (1 : ℝ) < ((m : ℝ) - (j : ℝ) + 1) * γ ∧ Integrable (fun x : ℝ ↦ (max x 0) ^ γ) μ ∧
        (∀ n, Integrable (fun x : ℝ ↦ (max x 0) ^ γ)
          (TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n : Measure ℝ)) ∧
        Tendsto (fun n ↦ ∫ x, (max x 0) ^ γ ∂
          (TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n : Measure ℝ))
          atTop (𝓝 (∫ x, (max x 0) ^ γ ∂μ)) := by
    rcases hright with h1 | ⟨γ, hγ, hγb, hintγ⟩
    · exact (slln_empirical_moment hindep hlaw (measurable_id.max measurable_const) h1).mono
        fun _ hω ↦ Or.inl ⟨h1, hω⟩
    · rw [hcast_b] at hγb
      exact (slln_empirical_moment hindep hlaw ((measurable_id.max measurable_const).pow_const γ)
        hintγ).mono fun _ hω ↦
          Or.inr ⟨γ, hγ, hγb, hintγ, fun n ↦ integrable_empiricalMeasure _ n _, hω⟩
  have hleft_ae : ∀ᵐ ω ∂P,
      (Integrable (fun x : ℝ ↦ max x 0) (μ.map Neg.neg) ∧ Tendsto (fun n ↦ ∫ x, max x 0 ∂
          ((TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n : Measure ℝ).map Neg.neg))
          atTop (𝓝 (∫ x, max x 0 ∂(μ.map Neg.neg)))) ∨
      ∃ δ > 0, (1 : ℝ) < (j : ℝ) * δ ∧ Integrable (fun x : ℝ ↦ (max x 0) ^ δ) (μ.map Neg.neg) ∧
        (∀ n, Integrable (fun x : ℝ ↦ (max x 0) ^ δ)
          ((TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n : Measure ℝ).map Neg.neg)) ∧
        Tendsto (fun n ↦ ∫ x, (max x 0) ^ δ ∂
          ((TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n : Measure ℝ).map Neg.neg))
          atTop (𝓝 (∫ x, (max x 0) ^ δ ∂(μ.map Neg.neg))) := by
    have hmap_int (g : ℝ → ℝ) (hg : Measurable g) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
        ∫ x, g x ∂(ρ.map Neg.neg) = ∫ x, g (-x) ∂ρ :=
      integral_map measurable_neg.aemeasurable hg.aestronglyMeasurable
    rcases hleft with h1 | ⟨δ, hδ, hδj, hintδ⟩
    · refine (slln_empirical_moment hindep hlaw (measurable_id.neg.max measurable_const) h1).mono
        fun _ hω ↦ Or.inl ⟨integrable_posPart_map_neg h1, ?_⟩
      rw [hmap_int (fun x ↦ max x 0) (measurable_id.max measurable_const) μ]
      exact hω.congr fun _ ↦
        (hmap_int (fun x ↦ max x 0) (measurable_id.max measurable_const) _).symm
    · refine (slln_empirical_moment hindep hlaw
        ((measurable_id.neg.max measurable_const).pow_const δ) hintδ).mono fun _ hω ↦
        Or.inr ⟨δ, hδ, hδj, integrable_posPart_rpow_map_neg hintδ,
          fun n ↦ integrable_posPart_rpow_map_neg (integrable_empiricalMeasure _ n _), ?_⟩
      rw [hmap_int (fun x ↦ (max x 0) ^ δ) ((measurable_id.max measurable_const).pow_const δ) μ]
      exact hω.congr fun _ ↦
        (hmap_int (fun x ↦ (max x 0) ^ δ) ((measurable_id.max measurable_const).pow_const δ) _).symm
  filter_upwards [hgc_X, hright_ae, hleft_ae] with ω hks_ω hr_ω hl_ω
  let ν : ℕ → Measure ℝ := fun n ↦
    (TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n : Measure ℝ)
  have hν_int (n : ℕ) := integrable_empiricalMeasure (fun k ↦ X k ω) n (fun x ↦ max x 0)
  have hν_neg_int (n : ℕ) :=
    integrable_posPart_map_neg (integrable_empiricalMeasure (fun k ↦ X k ω) n _)
  have hks_neg := squeeze_zero
    (fun n ↦ kolmogorovSmirnovDist_nonneg ((ν n).map Neg.neg) (μ.map Neg.neg))
    (fun n ↦ kolmogorovSmirnovDist_map_neg (ν n) μ)
    (by have h := hks_ω.const_mul (2 : ℝ); rwa [mul_zero] at h)
  have hdecomp (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
      (hρ_pos : Integrable (fun u : ℝ ↦ max (ρ.quantile u) 0)
        (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
      (hρ_neg : Integrable (fun u : ℝ ↦ max ((ρ.map Neg.neg).quantile u) 0)
        (betaMeasure ((m : ℝ) - (j : ℝ) + 1) (j : ℝ))) :
      expectedOrderStat ρ j m =
        (∫ u, max (ρ.quantile u) 0 ∂betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)) -
        (∫ u, max ((ρ.map Neg.neg).quantile u) 0
          ∂betaMeasure ((m : ℝ) - (j : ℝ) + 1) (j : ℝ)) := by
    have hneg_eq :
        ∫ u, max ((ρ.map Neg.neg).quantile u) 0 ∂betaMeasure ((m : ℝ) - (j : ℝ) + 1) (j : ℝ) =
          ∫ u, max (-ρ.quantile u) 0 ∂betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1) := by
      rw [← betaMeasure_map_one_sub (j : ℝ) ((m : ℝ) - (j : ℝ) + 1),
        integral_map (by fun_prop : Measurable fun x : ℝ ↦ 1 - x).aemeasurable
          ((ρ.map Neg.neg).measurable_quantile.max measurable_const).aestronglyMeasurable]
      exact integral_congr_ae
        ((ae_quantile_neg_one_sub ρ _ _).mono fun _ hu ↦ by dsimp only; rw [hu])
    rw [expectedOrderStat_def, hneg_eq,
      ← integral_sub hρ_pos (integrable_max_neg_of_map_neg ρ hρ_neg)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ (max_zero_sub_max_neg_zero_eq_self _).symm)
  rw [hdecomp μ (integrable_posPart_betaMeasure ha1 hb1 (by rwa [hcast_b] at hright))
    (integrable_posPart_betaMeasure hb1 ha1 (hl_ω.elim (fun h ↦ Or.inl h.1)
      (fun ⟨δ, hδ, hδj, hint, _, _⟩ ↦ Or.inr ⟨δ, hδ, hδj, hint⟩)))]
  refine ((tendsto_integral_posPart_of_ks_and_moment ha1 hb1 hks_ω hν_int hr_ω).sub
    (tendsto_integral_posPart_of_ks_and_moment hb1 ha1 hks_neg hν_neg_int hl_ω)).congr fun n ↦ ?_
  have heq_emp : (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω) :
      Measure ℝ) = ν n := by
    dsimp [ν]; rw [TauCeti.Probability.empiricalMeasure_toMeasure,
      TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X k ω))) _
  rw [expectedOrderStatEst_eq_expectedOrderStat_empiricalMeasureOfFintype hj hjm, heq_emp]
  exact (hdecomp (ν n) (integrable_posPart_betaMeasure ha1 hb1 (Or.inl (hν_int n)))
    (integrable_posPart_betaMeasure hb1 ha1 (Or.inl (hν_neg_int n)))).symm

/-- **Finite-mean Strong Law of Large Numbers** for `expectedOrderStatEst`: when `Integrable id μ`,
`expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω) → expectedOrderStat μ j m` almost surely
for every `1 ≤ j ≤ m`. -/
theorem tendsto_expectedOrderStatEst_ae_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    (hint : Integrable id μ) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat μ j m)) :=
  tendsto_expectedOrderStatEst_ae_of_fractional_moments hindep hlaw hj hjm
    (Or.inl hint.pos_part) (Or.inl hint.neg_part)

end HeavyTailSLLN

end ProbabilityTheory
