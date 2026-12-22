module

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw

import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Quantile

/-!
# Threshold Survival Beta Law, Quantitative Tail Bounds, and Ratio Concentration

This module establishes the exact Beta distribution of the threshold order-statistic survival
level `1 - F (thresholdOrderStat X n k)` for i.i.d. samples with continuous common CDF `F`,
quantitative Markov and Chebyshev tail bounds, and intermediate-sequence ratio and logarithmic
reciprocal concentration in probability.

## Main declarations

* `ProbabilityTheory.hasLaw_one_sub_cdf_thresholdOrderStat`:
  exact `betaMeasure (k + 1) (n - k)` law of `1 - F (thresholdOrderStat X n k)`.
* `ProbabilityTheory.measureReal_survival_thresholdOrderStat_ge_le`,
  `ProbabilityTheory.measureReal_thresholdOrderStat_le_le`,
  `ProbabilityTheory.measureReal_abs_survival_thresholdOrderStat_sub_ge_le`,
  `ProbabilityTheory.tendsto_thresholdOrderStat_bound_zero`,
  `ProbabilityTheory.tendsto_prob_thresholdOrderStat_le_zero`:
  quantitative Markov/Chebyshev tail bounds and convergence to `0` under `k m / n m → 0`.
* `ProbabilityTheory.tendsto_prob_survival_thresholdOrderStat_lt_half_ratio`,
  `ProbabilityTheory.tendsto_prob_two_mul_ratio_lt_survival_thresholdOrderStat`,
  `ProbabilityTheory.tendsto_prob_sqrt_mul_inv_neg_log_survival_sub_ge`:
  two-sided ratio concentration and logarithmic reciprocal convergence in probability.

## References

* Stéphane Girard, Cambyse Pakzad, *Functional Extreme-PLS*, arXiv:2410.05517 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Exact Beta Law and Quantitative Tail Bounds -/

section BetaAndBounds

private lemma measurableSet_ge_abs_sub (c d : ℝ) : MeasurableSet {x : ℝ | c ≤ |x - d|} :=
  measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const))

/-- **Exact Beta law of the threshold order-statistic survival level**: for i.i.d. real random
variables `X` with continuous common CDF `F = cdf (P.map (X 0))` and `k < n`, the survival level
`1 - F (thresholdOrderStat X n k)` has law `betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)`. -/
theorem hasLaw_one_sub_cdf_thresholdOrderStat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hkn : k < n) :
    HasLaw (fun ω ↦ 1 - cdf (P.map (X 0)) (thresholdOrderStat X n k ω))
      (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)) P := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  have hunif : μ.map (cdf μ) = uniformMeasure 0 1 := by
    rw [Measure.cdf_map_eq_volume_restrict μ, uniformMeasure_eq_smul]
    norm_num
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  let U : Fin n → Ω → ℝ := fun j ω ↦ cdf μ (X j ω)
  have hindU : iIndepFun U P :=
    (hindep.precomp Fin.val_injective).comp (fun _ ↦ cdf μ) (fun _ ↦ (monotone_cdf μ).measurable)
  have hlawU : ∀ j : Fin n, HasLaw (U j) (uniformMeasure 0 1) P := fun j ↦ by
    have hj : HasLaw (X j) μ P := ⟨(hmeas j).aemeasurable, (hident j).map_eq⟩
    have hmap : HasLaw (cdf μ) (uniformMeasure 0 1) μ :=
      ⟨(monotone_cdf μ).measurable.aemeasurable, hunif⟩
    exact hmap.comp hj
  have hord := hasLaw_orderStatistic_iid_uniformMeasure hindU hlawU ⟨n - k - 1, by omega⟩
  have hcomm : (fun ω ↦ 1 - cdf μ (thresholdOrderStat X n k ω)) =
      fun ω ↦ 1 - TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ (fun j : Fin n ↦ U j ω) := by
    funext ω
    rw [thresholdOrderStat_eq_orderStatistic X hkn ω]
    exact congrArg (1 - ·) (TauCeti.orderStatistic_comp_of_monotone (cdf μ) (monotone_cdf μ)
      ⟨n - k - 1, by omega⟩ (fun j : Fin n ↦ X j ω)).symm
  have hbeta := hord.one_sub_betaMeasure
  have ha : ((n : ℝ) - ((n - k - 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by
    have hle1 : k + 1 ≤ n := by omega
    rw [show n - k - 1 = n - (k + 1) by omega, Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
    ring
  have hb : (((n - k - 1 : ℕ) : ℝ) + 1) = (n : ℝ) - (k : ℝ) := by
    have hle1 : k + 1 ≤ n := by omega
    rw [show n - k - 1 = n - (k + 1) by omega, Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
    ring
  rw [ha, hb] at hbeta
  rwa [← hcomm] at hbeta

/-- Quantitative Markov tail bound on the threshold order-statistic survival level: for i.i.d. `X`
with continuous common CDF `F = cdf (P.map (X 0))`, `k < n`, and `0 < η`,
`P.real {ω | η ≤ 1 - F (thresholdOrderStat X n k ω)} ≤ (k + 1) / ((n + 1) * η)`. -/
theorem measureReal_survival_thresholdOrderStat_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hkn : k < n) {η : ℝ} (hη : 0 < η) :
    P.real {ω | η ≤ 1 - cdf (P.map (X 0)) (thresholdOrderStat X n k ω)} ≤
      ((k : ℝ) + 1) / (((n : ℝ) + 1) * η) := by
  have hlaw := hasLaw_one_sub_cdf_thresholdOrderStat hindep hident hmeas hcont hkn
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkn)
  let _ : IsProbabilityMeasure (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)) :=
    isProbabilityMeasureBeta ha hb
  have hprob : P.real {ω | η ≤ 1 - cdf (P.map (X 0)) (thresholdOrderStat X n k ω)} =
      (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)).real {x | η ≤ x} :=
    hlaw.measureReal_eq measurableSet_Ici
  rw [hprob]
  have hint : Integrable (fun x : ℝ ↦ x) (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)) := by
    simpa only [pow_one] using integrable_pow_betaMeasure ha hb 1
  have hnonneg : 0 ≤ᵐ[betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)] (fun x : ℝ ↦ x) := by
    filter_upwards [ae_mem_Icc_betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)] with x hx
    exact hx.1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg hint η
  rw [integral_id_betaMeasure ha hb, show ((k : ℝ) + 1) + ((n : ℝ) - k) = (n : ℝ) + 1 by ring]
    at hmarkov
  rw [le_div_iff₀ (mul_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) hη)]
  calc
    (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)).real {x | η ≤ x} * (((n : ℝ) + 1) * η) =
        (η * (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)).real {x | η ≤ x}) * ((n : ℝ) + 1) := by
      ring
    _ ≤ (((k : ℝ) + 1) / ((n : ℝ) + 1)) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hmarkov (by positivity)
    _ = (k : ℝ) + 1 := div_mul_cancel₀ _ (by positivity)

/-- Quantitative tail bound on `P.real {ω | thresholdOrderStat X n k ω ≤ x₀}` depending only on
`(n, k)` and `1 - cdf (P.map (X 0)) x₀`. -/
theorem measureReal_thresholdOrderStat_le_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hkn : k < n) {x₀ : ℝ}
    (hx₀ : cdf (P.map (X 0)) x₀ < 1) :
    P.real {ω | thresholdOrderStat X n k ω ≤ x₀} ≤
      ((k : ℝ) + 1) / (((n : ℝ) + 1) * (1 - cdf (P.map (X 0)) x₀)) := by
  have hsub : {ω | thresholdOrderStat X n k ω ≤ x₀} ⊆
      {ω | 1 - cdf (P.map (X 0)) x₀ ≤ 1 - cdf (P.map (X 0)) (thresholdOrderStat X n k ω)} :=
    fun _ hω ↦ sub_le_sub_left (monotone_cdf (P.map (X 0)) hω) 1
  exact (measureReal_mono hsub).trans
    (measureReal_survival_thresholdOrderStat_ge_le hindep hident hmeas hcont hkn (sub_pos.mpr hx₀))

/-- Quantitative Chebyshev deviation bound for the threshold order-statistic survival level
around its exact mean `(k + 1) / (n + 1)`. -/
theorem measureReal_abs_survival_thresholdOrderStat_sub_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hkn : k < n) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ |(1 - cdf (P.map (X 0)) (thresholdOrderStat X n k ω)) -
        ((k : ℝ) + 1) / ((n : ℝ) + 1)|} ≤
      ((k : ℝ) + 1) * ((n : ℝ) - k) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) * δ ^ 2) := by
  have hlaw := hasLaw_one_sub_cdf_thresholdOrderStat hindep hident hmeas hcont hkn
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkn)
  let β := betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k)
  let _ : IsProbabilityMeasure β := isProbabilityMeasureBeta ha hb
  have hmem : MemLp (id : ℝ → ℝ) 2 β :=
    memLp_of_bounded (ae_mem_Icc_betaMeasure _ _) measurable_id.aestronglyMeasurable 2
  have hcheb := meas_ge_le_variance_div_sq hmem hδ
  have hmean : β[id] = ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
    change ∫ x, x ∂β = _
    rw [integral_id_betaMeasure ha hb]; congr 1; ring
  have hvar : Var[id; β] = ((k : ℝ) + 1) * ((n : ℝ) - k) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
    rw [variance_id_betaMeasure ha hb]; congr 2 <;> ring
  have hprob : P.real {ω | δ ≤ |(1 - cdf (P.map (X 0)) (thresholdOrderStat X n k ω)) -
        ((k : ℝ) + 1) / ((n : ℝ) + 1)|} =
      β.real {x | δ ≤ |x - β[id]|} := by
    rw [hmean]
    exact hlaw.measureReal_eq (measurableSet_ge_abs_sub δ _)
  rw [hprob, measureReal_def]
  have hcheb_real : (β {x | δ ≤ |x - β[id]|}).toReal ≤ Var[id; β] / δ ^ 2 := by
    have hnn : 0 ≤ Var[id; β] / δ ^ 2 := div_nonneg (variance_nonneg _ _) (sq_nonneg δ)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq (ENNReal.toReal_ofReal hnn)
  refine hcheb_real.trans_eq ?_
  rw [hvar, div_div]

/-- Convergence of the uniform survival threshold bound `(k m + 1) / ((n m + 1) * η) → 0`
whenever eventually `0 < k m < n m` and `k m / n m → 0`. -/
theorem tendsto_thresholdOrderStat_bound_zero {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m ↦ ((k m : ℝ) + 1) / (((n m : ℝ) + 1) * η)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun m ↦ by positivity) ?_
    (by simpa only [mul_zero] using hkn_zero.const_mul (2 / η))
  filter_upwards [hkn] with m ⟨hk0, hlt⟩
  have hk1 : (1 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hk0
  have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast (hk0.trans hlt)
  have hstep : ((k m : ℝ) + 1) / ((n m : ℝ) + 1) ≤ 2 * ((k m : ℝ) / (n m : ℝ)) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n m : ℝ) + 1)]
    have : ((k m : ℝ) + 1) * (n m : ℝ) ≤ 2 * (k m : ℝ) * ((n m : ℝ) + 1) := by nlinarith
    calc
      (k m : ℝ) + 1 = ((k m : ℝ) + 1) * (n m : ℝ) / (n m : ℝ) := by field_simp
      _ ≤ 2 * (k m : ℝ) * ((n m : ℝ) + 1) / (n m : ℝ) :=
        div_le_div_of_nonneg_right this hn_pos.le
      _ = 2 * ((k m : ℝ) / (n m : ℝ)) * ((n m : ℝ) + 1) := by ring
  calc
    ((k m : ℝ) + 1) / (((n m : ℝ) + 1) * η) =
        (((k m : ℝ) + 1) / ((n m : ℝ) + 1)) / η := by rw [div_div]
    _ ≤ (2 * ((k m : ℝ) / (n m : ℝ))) / η := div_le_div_of_nonneg_right hstep hη.le
    _ = 2 / η * ((k m : ℝ) / (n m : ℝ)) := by ring

/-- Under intermediate order-statistic growth `0 < k m < n m` and `k m / n m → 0`, for any point
`x₀` with `cdf (P.map (X 0)) x₀ < 1`, `P.real {ω | thresholdOrderStat X (n m) (k m) ω ≤ x₀} → 0`. -/
theorem tendsto_prob_thresholdOrderStat_le_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0))
    {x₀ : ℝ} (hx₀ : cdf (P.map (X 0)) x₀ < 1) :
    Tendsto (fun m ↦ P.real {ω | thresholdOrderStat X (n m) (k m) ω ≤ x₀}) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hkn.mono fun _ hm ↦ measureReal_thresholdOrderStat_le_le hindep hident hmeas hcont hm.2 hx₀)
    (tendsto_thresholdOrderStat_bound_zero hkn hkn_zero (sub_pos.mpr hx₀))

end BetaAndBounds

/-! ### 2. Two-Sided Ratio Bounds and Logarithmic Reciprocal Convergence -/

section RatioAndLogAsymptotics

private lemma abs_beta_mean_sub_ratio_le {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    |((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hk0.trans hkn
  have heq : ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / (n : ℝ) =
      ((n : ℝ) - (k : ℝ)) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
    ring
  rw [heq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hkn.le)) (by positivity)),
    div_le_div_iff₀ (by positivity) hn_pos]
  nlinarith

private lemma tendsto_prob_abs_survival_sub_ratio_ge_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_top : Tendsto k atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m ↦ P.real {ω | c * ((k m : ℝ) / (n m : ℝ)) ≤
        |(1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
          (k m : ℝ) / (n m : ℝ)|}) atTop (𝓝 0) := by
  have hk_real_top : Tendsto (fun m ↦ (k m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_top
  have hbd_zero : Tendsto (fun m ↦ (4 / c ^ 2) * (((k m : ℝ) + 1) / (k m : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have hev : (fun m ↦ ((k m : ℝ) + 1) / (k m : ℝ) ^ 2) =ᶠ[atTop]
        fun m ↦ 1 / (k m : ℝ) + 1 / (k m : ℝ) ^ 2 :=
      hkn.mono fun m hm ↦ by
        have hk0 : (k m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.1.ne'
        field_simp [hk0]
    have h1 : Tendsto (fun m ↦ (1 : ℝ) / (k m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hk_real_top
    have h2 : Tendsto (fun m ↦ (1 : ℝ) / (k m : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa only [one_div, inv_pow, zero_pow two_ne_zero] using h1.pow 2
    simpa only [add_zero, mul_zero] using ((h1.add h2).congr' hev.symm).const_mul (4 / c ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbd_zero
  filter_upwards [hkn, hk_real_top.eventually_ge_atTop (2 / c)] with m hm hk_big
  have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
  have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm.1.trans hm.2
  have hδ : (0 : ℝ) < (c / 2) * ((k m : ℝ) / (n m : ℝ)) := by positivity
  have hmean_diff := abs_beta_mean_sub_ratio_le hm.1 hm.2
  have h1n_le : (1 : ℝ) / (n m : ℝ) ≤ (c / 2) * ((k m : ℝ) / (n m : ℝ)) := by
    have hck : 2 ≤ c * (k m : ℝ) := by
      have := (div_le_iff₀ hc).mp hk_big; linarith
    rw [show (c / 2) * ((k m : ℝ) / (n m : ℝ)) = (c * (k m : ℝ) / 2) / (n m : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hsub : {ω | c * ((k m : ℝ) / (n m : ℝ)) ≤
        |(1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
          (k m : ℝ) / (n m : ℝ)|} ⊆
      {ω | (c / 2) * ((k m : ℝ) / (n m : ℝ)) ≤
        |(1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
          ((k m : ℝ) + 1) / ((n m : ℝ) + 1)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri := abs_sub_abs_le_abs_sub
      ((1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) - (k m : ℝ) / (n m : ℝ))
      (((k m : ℝ) + 1) / ((n m : ℝ) + 1) - (k m : ℝ) / (n m : ℝ))
    have hrew : (1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
          (k m : ℝ) / (n m : ℝ) -
        (((k m : ℝ) + 1) / ((n m : ℝ) + 1) - (k m : ℝ) / (n m : ℝ)) =
        (1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
          ((k m : ℝ) + 1) / ((n m : ℝ) + 1) := by ring
    rw [hrew] at htri
    linarith
  have hcheb := measureReal_abs_survival_thresholdOrderStat_sub_ge_le hindep hident hmeas hcont
    hm.2 hδ
  refine (measureReal_mono hsub).trans (hcheb.trans ?_)
  have hle1 : (n m : ℝ) - (k m : ℝ) ≤ (n m : ℝ) + 2 := by linarith
  have hle2 : (n m : ℝ) ^ 2 ≤ ((n m : ℝ) + 1) ^ 2 := by nlinarith
  have hden_pos : 0 < ((n m : ℝ) + 1) ^ 2 * ((n m : ℝ) + 2) *
      ((c / 2) * ((k m : ℝ) / (n m : ℝ))) ^ 2 := by positivity
  rw [show (4 / c ^ 2) * (((k m : ℝ) + 1) / (k m : ℝ) ^ 2) =
      (4 * ((k m : ℝ) + 1)) / (c ^ 2 * (k m : ℝ) ^ 2) by ring,
    div_le_div_iff₀ hden_pos (by positivity)]
  have hsimp : ((n m : ℝ) + 1) ^ 2 * ((n m : ℝ) + 2) *
      ((c / 2) * ((k m : ℝ) / (n m : ℝ))) ^ 2 * (4 * ((k m : ℝ) + 1)) =
      c ^ 2 * (k m : ℝ) ^ 2 * (((k m : ℝ) + 1) * ((n m : ℝ) + 2) *
        (((n m : ℝ) + 1) ^ 2 / (n m : ℝ) ^ 2)) := by
    field_simp [hn_pos.ne']
    ring
  have hge1 : 1 ≤ ((n m : ℝ) + 1) ^ 2 / (n m : ℝ) ^ 2 :=
    (one_le_div (sq_pos_of_pos hn_pos)).mpr hle2
  have hmul : ((k m : ℝ) + 1) * ((n m : ℝ) - (k m : ℝ)) ≤
      ((k m : ℝ) + 1) * ((n m : ℝ) + 2) * (((n m : ℝ) + 1) ^ 2 / (n m : ℝ) ^ 2) := by
    have hstep : ((k m : ℝ) + 1) * ((n m : ℝ) - (k m : ℝ)) ≤
        ((k m : ℝ) + 1) * ((n m : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    exact hstep.trans (le_mul_of_one_le_right (by positivity) hge1)
  nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ c ^ 2 * (k m : ℝ) ^ 2)]

/-- Under intermediate growth `0 < k m < n m` and `k m → ∞`, the probability that the threshold
order-statistic survival level falls below `k m / (2 * n m)` tends to `0`. -/
theorem tendsto_prob_survival_thresholdOrderStat_lt_half_ratio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_top : Tendsto k atTop atTop) :
    Tendsto (fun m ↦ P.real {ω | 1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω) <
        (k m : ℝ) / (2 * (n m : ℝ))}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_abs_survival_sub_ratio_ge_zero hindep hident hmeas hcont hkn hk_top
      (by norm_num : (0 : ℝ) < 1 / 2))
  refine Eventually.of_forall fun m ↦ measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_sub_comm]
  exact (le_abs_self _).trans' (by linarith [show (k m : ℝ) / (n m : ℝ) -
    (k m : ℝ) / (2 * (n m : ℝ)) = 1 / 2 * ((k m : ℝ) / (n m : ℝ)) by ring])

/-- Under intermediate growth `0 < k m < n m` and `k m → ∞`, the probability that the threshold
order-statistic survival level exceeds `2 * (k m / n m)` tends to `0`. -/
theorem tendsto_prob_two_mul_ratio_lt_survival_thresholdOrderStat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_top : Tendsto k atTop atTop) :
    Tendsto (fun m ↦ P.real {ω | 2 * ((k m : ℝ) / (n m : ℝ)) <
        1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_abs_survival_sub_ratio_ge_zero hindep hident hmeas hcont hkn hk_top one_pos)
  refine Eventually.of_forall fun m ↦ measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact (le_abs_self _).trans' (by linarith)

private lemma abs_log_sub_le_two_mul_abs_sub_div {r p : ℝ} (hp : 0 < p) (hr : p / 2 ≤ r) :
    |Real.log r - Real.log p| ≤ 2 * |r - p| / p := by
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hp) hr
  rw [← Real.log_div hr_pos.ne' hp.ne']
  set u : ℝ := r / p
  have hu_ge : (1 : ℝ) / 2 ≤ u := by
    rw [le_div_iff₀ hp]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_ge
  have hlog_u : |Real.log u| ≤ 2 * |u - 1| := by
    rcases le_or_gt 1 u with hge1 | hlt1
    · rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonneg (sub_nonneg.mpr hge1)]
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    · rw [abs_of_nonpos (Real.log_nonpos hu_pos.le hlt1.le),
        abs_of_nonpos (sub_nonpos.mpr hlt1.le)]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at hinv
      have hinv_le : u⁻¹ - 1 ≤ 2 * (1 - u) := by
        rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hu_pos]
        nlinarith
      linarith
  have hu_sub : |u - 1| = |r - p| / p := by
    rw [show u - 1 = (r - p) / p by dsimp [u]; field_simp [hp.ne'], abs_div, abs_of_pos hp]
  rw [hu_sub] at hlog_u
  linarith [show 2 * (|r - p| / p) = 2 * |r - p| / p by ring]

private lemma tendsto_prob_scaled_survival_dev_ge_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    {M : ℕ → ℝ} (hM_top : Tendsto M atTop atTop) :
    Tendsto (fun m ↦ P.real {ω | M m ≤ (n m : ℝ) / √(k m : ℝ) *
        |(1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
          (k m : ℝ) / (n m : ℝ)|}) atTop (𝓝 0) := by
  have hbd : Tendsto (fun m ↦ 8 / (M m) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((hM_top.atTop_mul_atTop₀ hM_top).congr fun m ↦ (sq (M m)).symm)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbd
  filter_upwards [hkn, hM_top.eventually_ge_atTop 2] with m hm hM2
  have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
  have hk1 : (1 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hm.1
  have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm.1.trans hm.2
  have hsq_k : (0 : ℝ) < √(k m : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsq_ge1 : (1 : ℝ) ≤ √(k m : ℝ) := by rw [Real.le_sqrt zero_le_one hk_pos.le]; linarith
  have hδ : (0 : ℝ) < √(k m : ℝ) * M m / (2 * (n m : ℝ)) := by positivity
  have hmean_diff := abs_beta_mean_sub_ratio_le hm.1 hm.2
  have hsub : {ω | M m ≤ (n m : ℝ) / √(k m : ℝ) *
        |(1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
          (k m : ℝ) / (n m : ℝ)|} ⊆
      {ω | √(k m : ℝ) * M m / (2 * (n m : ℝ)) ≤
        |(1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
          ((k m : ℝ) + 1) / ((n m : ℝ) + 1)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : √(k m : ℝ) * M m / (n m : ℝ) ≤
        |(1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
          (k m : ℝ) / (n m : ℝ)| := by
      rw [div_le_iff₀ hn_pos]
      calc
        √(k m : ℝ) * M m ≤ √(k m : ℝ) * ((n m : ℝ) / √(k m : ℝ) *
            |(1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
              (k m : ℝ) / (n m : ℝ)|) :=
          mul_le_mul_of_nonneg_left hω hsq_k.le
        _ = |(1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
              (k m : ℝ) / (n m : ℝ)| * (n m : ℝ) := by field_simp [hsq_k.ne']
    have htri := abs_sub_abs_le_abs_sub
      ((1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) - (k m : ℝ) / (n m : ℝ))
      (((k m : ℝ) + 1) / ((n m : ℝ) + 1) - (k m : ℝ) / (n m : ℝ))
    have hrew : (1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
          (k m : ℝ) / (n m : ℝ) -
        (((k m : ℝ) + 1) / ((n m : ℝ) + 1) - (k m : ℝ) / (n m : ℝ)) =
        (1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)) -
          ((k m : ℝ) + 1) / ((n m : ℝ) + 1) := by ring
    rw [hrew] at htri
    have h1n_le : (1 : ℝ) / (n m : ℝ) ≤ √(k m : ℝ) * M m / (2 * (n m : ℝ)) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have : 2 ≤ √(k m : ℝ) * M m := by nlinarith
      nlinarith
    have hhalf : √(k m : ℝ) * M m / (n m : ℝ) - √(k m : ℝ) * M m / (2 * (n m : ℝ)) =
        √(k m : ℝ) * M m / (2 * (n m : ℝ)) := by ring
    linarith
  have hcheb := measureReal_abs_survival_thresholdOrderStat_sub_ge_le hindep hident hmeas hcont
    hm.2 hδ
  refine (measureReal_mono hsub).trans (hcheb.trans ?_)
  have hden_pos : 0 < ((n m : ℝ) + 1) ^ 2 * ((n m : ℝ) + 2) *
      (√(k m : ℝ) * M m / (2 * (n m : ℝ))) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  have hsimp : ((n m : ℝ) + 1) ^ 2 * ((n m : ℝ) + 2) *
      (√(k m : ℝ) * M m / (2 * (n m : ℝ))) ^ 2 * 8 =
      (M m) ^ 2 * (2 * (k m : ℝ) * ((n m : ℝ) + 2) * (((n m : ℝ) + 1) ^ 2 / (n m : ℝ) ^ 2)) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hk_pos.le]
    field_simp [hn_pos.ne']
    ring
  have hle_k : (k m : ℝ) + 1 ≤ 2 * (k m : ℝ) := by linarith
  have hle_n1 : (n m : ℝ) - (k m : ℝ) ≤ (n m : ℝ) + 2 := by linarith
  have hge1 : 1 ≤ ((n m : ℝ) + 1) ^ 2 / (n m : ℝ) ^ 2 :=
    (one_le_div (sq_pos_of_pos hn_pos)).mpr (by nlinarith)
  have hmul : ((k m : ℝ) + 1) * ((n m : ℝ) - (k m : ℝ)) ≤
      2 * (k m : ℝ) * ((n m : ℝ) + 2) * (((n m : ℝ) + 1) ^ 2 / (n m : ℝ) ^ 2) :=
    (mul_le_mul hle_k hle_n1 (sub_nonneg.mpr (by exact_mod_cast hm.2.le)) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hge1)
  nlinarith [mul_le_mul_of_nonneg_left hmul (sq_nonneg (M m))]

/-- **Logarithmic reciprocal delta-method consequence of Smirnov's asymptotics**:
under `0 < k m < n m`, `k m → ∞`, and `k m / n m → 0`,
`√(k m) * (1 / (-log (1 - F (thresholdOrderStat X (n m) (k m)))) - 1 / (-log (k m / n m))) → 0`
in probability. -/
theorem tendsto_prob_sqrt_mul_inv_neg_log_survival_sub_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ → ℕ}
    (hkn : ∀ᶠ m in atTop, 0 < k m ∧ k m < n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ P.real {ω | ε ≤ Real.sqrt (k m : ℝ) *
        |1 / (-Real.log (1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω))) -
          1 / (-Real.log ((k m : ℝ) / (n m : ℝ)))|}) atTop (𝓝 0) := by
  let R : ℕ → Ω → ℝ := fun m ω ↦ 1 - cdf (P.map (X 0)) (thresholdOrderStat X (n m) (k m) ω)
  let p : ℕ → ℝ := fun m ↦ (k m : ℝ) / (n m : ℝ)
  let M : ℕ → ℝ := fun m ↦ (ε / 2) * (-Real.log (2 * p m)) * (-Real.log (p m))
  have h2p_zero : Tendsto (fun m ↦ 2 * p m) atTop (𝓝 0) := by
    simpa only [mul_zero] using hkn_zero.const_mul 2
  have hp_pos : ∀ᶠ m in atTop, 0 < p m :=
    hkn.mono fun m hm ↦ div_pos (by exact_mod_cast hm.1) (by exact_mod_cast hm.1.trans hm.2)
  have hneg_log_p : Tendsto (fun m ↦ -Real.log (p m)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp <|
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hkn_zero hp_pos)
  have hneg_log_2p : Tendsto (fun m ↦ -Real.log (2 * p m)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp <|
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        h2p_zero (hp_pos.mono fun _ h ↦ mul_pos zero_lt_two h))
  have hM_top : Tendsto M atTop atTop :=
    (hneg_log_2p.const_mul_atTop (half_pos hε)).atTop_mul_atTop₀ hneg_log_p
  have hlo := tendsto_prob_survival_thresholdOrderStat_lt_half_ratio hindep hident hmeas hcont
    hkn hk_top
  have hhi := tendsto_prob_two_mul_ratio_lt_survival_thresholdOrderStat hindep hident hmeas hcont
    hkn hk_top
  have hmid := tendsto_prob_scaled_survival_dev_ge_zero hindep hident hmeas hcont hkn hM_top
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (hlo.add hhi).add hmid)
  filter_upwards [hkn, hkn_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with m hm hp_lt
  have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hm.1
  have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast hm.1.trans hm.2
  have hp_pos_m : 0 < p m := div_pos hk_pos hn_pos
  have h2p_lt1 : 2 * p m < 1 := by linarith
  have hlog2p_neg : Real.log (2 * p m) < 0 := Real.log_neg (by positivity) h2p_lt1
  have hlogp_neg : Real.log (p m) < 0 := Real.log_neg hp_pos_m (by linarith)
  have hsub : {ω | ε ≤ √(k m : ℝ) *
        |1 / (-Real.log (R m ω)) - 1 / (-Real.log (p m))|} ⊆
      ({ω | R m ω < (k m : ℝ) / (2 * (n m : ℝ))} ∪ {ω | 2 * p m < R m ω}) ∪
      {ω | M m ≤ (n m : ℝ) / √(k m : ℝ) * |R m ω - p m|} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_cases h1 : R m ω < (k m : ℝ) / (2 * (n m : ℝ))
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : 2 * p m < R m ω
      · exact Or.inl (Or.inr h2)
      · right
        push Not at h1 h2
        have hlo_r : p m / 2 ≤ R m ω := by
          simpa only [p, div_div, mul_comm (n m : ℝ)] using h1
        have hr_pos : 0 < R m ω := lt_of_lt_of_le (half_pos hp_pos_m) hlo_r
        have hneg_logr_ge : -Real.log (2 * p m) ≤ -Real.log (R m ω) := by
          linarith [Real.log_le_log hr_pos h2]
        have hneg_logr_pos : 0 < -Real.log (R m ω) :=
          lt_of_lt_of_le (neg_pos.mpr hlog2p_neg) hneg_logr_ge
        have hneg_logp_pos : 0 < -Real.log (p m) := neg_pos.mpr hlogp_neg
        have hlog_ratio := abs_log_sub_le_two_mul_abs_sub_div hp_pos_m hlo_r
        have hdiff_eq : |1 / (-Real.log (R m ω)) - 1 / (-Real.log (p m))| =
            |Real.log (R m ω) - Real.log (p m)| / ((-Real.log (R m ω)) * (-Real.log (p m))) := by
          set lr : ℝ := -Real.log (R m ω)
          set lp : ℝ := -Real.log (p m)
          have hsub_eq : 1 / lr - 1 / lp = (Real.log (R m ω) - Real.log (p m)) / (lr * lp) := by
            field_simp [hneg_logr_pos.ne', hneg_logp_pos.ne']
            dsimp only [lr, lp]; ring
          rw [hsub_eq, abs_div, abs_of_pos (mul_pos hneg_logr_pos hneg_logp_pos)]
        have hdenom_ge : (-Real.log (2 * p m)) * (-Real.log (p m)) ≤
            (-Real.log (R m ω)) * (-Real.log (p m)) :=
          mul_le_mul_of_nonneg_right hneg_logr_ge hneg_logp_pos.le
        have hpos_prod : 0 < (-Real.log (2 * p m)) * (-Real.log (p m)) :=
          mul_pos (neg_pos.mpr hlog2p_neg) hneg_logp_pos
        have hbound : √(k m : ℝ) * |1 / (-Real.log (R m ω)) - 1 / (-Real.log (p m))| ≤
            (2 / ((-Real.log (2 * p m)) * (-Real.log (p m)))) *
              ((n m : ℝ) / √(k m : ℝ) * |R m ω - p m|) := by
          rw [hdiff_eq]
          have hstep1 : |Real.log (R m ω) - Real.log (p m)| /
              ((-Real.log (R m ω)) * (-Real.log (p m))) ≤
              (2 * |R m ω - p m| / p m) / ((-Real.log (2 * p m)) * (-Real.log (p m))) :=
            (div_le_div_of_nonneg_right hlog_ratio
              (mul_pos hneg_logr_pos hneg_logp_pos).le).trans
              (div_le_div_of_nonneg_left (by positivity) hpos_prod hdenom_ge)
          refine (mul_le_mul_of_nonneg_left hstep1 (Real.sqrt_nonneg (k m : ℝ))).trans_eq ?_
          dsimp only [p]
          set sk : ℝ := √(k m : ℝ)
          have hsk_pos : 0 < sk := Real.sqrt_pos.mpr hk_pos
          have hsk_sq : sk * sk = (k m : ℝ) := Real.mul_self_sqrt hk_pos.le
          set P_log : ℝ := (-Real.log (2 * ((k m : ℝ) / (n m : ℝ)))) *
            (-Real.log ((k m : ℝ) / (n m : ℝ)))
          have hP_pos : 0 < P_log := hpos_prod
          rw [← hsk_sq]
          field_simp [hsk_pos.ne', hn_pos.ne', hP_pos.ne']
        have hmul_le := mul_le_mul_of_nonneg_left (hω.trans hbound) hpos_prod.le
        have hsimp : (-Real.log (2 * p m)) * (-Real.log (p m)) *
            (2 / ((-Real.log (2 * p m)) * (-Real.log (p m))) *
              ((n m : ℝ) / √(k m : ℝ) * |R m ω - p m|)) =
            2 * ((n m : ℝ) / √(k m : ℝ) * |R m ω - p m|) := by
          set P_log : ℝ := (-Real.log (2 * p m)) * (-Real.log (p m))
          have hP_ne : P_log ≠ 0 := hpos_prod.ne'
          field_simp [hP_ne]
        rw [hsimp] at hmul_le
        dsimp only [M]; linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))

end RatioAndLogAsymptotics

end ProbabilityTheory
