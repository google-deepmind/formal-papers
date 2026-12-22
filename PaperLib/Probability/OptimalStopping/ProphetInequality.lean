module

public import PaperLib.Probability.OptimalStopping.ProphetCascade
public import PaperLib.Probability.OptimalStopping.SnellEnvelope
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Process.StoppedValue

/-!
# Prophet Inequalities for Nonnegative I.I.D. Random Variables

This module proves the `149 / 200 = 0.745` prophet inequality for finite sequences of nonnegative,
integrable, independent and identically distributed random variables under standard Lean axioms,
following Correa, Foncea, Hoeksma, Oosterwijk, and Vredeveld (2017) and Kertz (1986).

## Main declarations

* `ProbabilityTheory.integral_finMax_eq_integral_one_sub_cdf_pow`: layer-cake identity for
  `∫ ω, finMax X n ω ∂P`.
* `ProbabilityTheory.iid_prophet_inequality_threshold`: `149 / 200` prophet inequality for
  `firstExceedanceTime X n (iidProphetThreshold P (X 0) n)`.
* `ProbabilityTheory.iid_prophet_inequality_quantile_threshold`: `149 / 200` prophet inequality for
  `firstExceedanceTime X n (iidQuantileThreshold P (X 0) n)` under
  `[NullSingletonClass (P.map (X 0))]`.
* `ProbabilityTheory.iid_prophet_inequality`,
  `ProbabilityTheory.iid_prophet_inequality_of_iIndepFun`: `149 / 200` prophet inequalities for
  `snellEnvelope X (iidNaturalFiltration X) P (n - 1) 0` and
  `firstOptimalStoppingTime X (iidNaturalFiltration X) P (n - 1) 0`.
* `ProbabilityTheory.exists_iid_prophet_witness_fin_one`,
  `ProbabilityTheory.exists_iid_prophet_witness_fin_two`: explicit Bernoulli product witnesses.

## References

* Aristomenis Tsopelakos, Olgica Milenkovic, *Multiple sequences Prophet Inequality Under
  Observation Constraints*, arXiv:2402.02059 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Layer-cake representation for the finite-horizon maximum -/

section LayercakeMax

/-- Layer-cake representation for the expected finite-horizon maximum of `n ≥ 1` nonnegative,
integrable, independent and identically distributed random variables:
`∫ ω, finMax X n ω ∂P =`
`∫ t in Set.Ioi (0 : ℝ), (1 - (ProbabilityTheory.cdf (P.map (X 0)) t) ^ n)`. -/
theorem integral_finMax_eq_integral_one_sub_cdf_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hX_nonneg : ∀ j < n, ∀ ω, 0 ≤ X j ω) (hX_meas : ∀ j < n, Measurable (X j))
    (hX_int : ∀ j < n, Integrable (X j) P) (hX_indep : iIndepFun X P)
    (hX_id : ∀ j < n, IdentDistrib (X j) (X 0) P P) :
    (∫ ω, finMax X n ω ∂P) =
      ∫ t in Set.Ioi (0 : ℝ), (1 - (ProbabilityTheory.cdf (P.map (X 0)) t) ^ n) := by
  have hint_max := integrable_finMax (fun j hj ↦ ae_of_all P (hX_nonneg j hj)) hX_int
  rw [hint_max.integral_eq_integral_meas_lt
    (ae_of_all P fun ω ↦ finMax_nonneg fun j hj ↦ hX_nonneg j hj ω)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hle_meas : MeasurableSet {ω | finMax X n ω ≤ t} :=
    (measurable_finMax hX_meas) measurableSet_Iic
  have hinter : {ω | finMax X n ω ≤ t} = ⋂ j ∈ Finset.range n, X j ⁻¹' Set.Iic t := by
    ext ω; simp [finMax_le_iff hn]
  have hprod_meas : P {ω | finMax X n ω ≤ t} =
      ENNReal.ofReal ((ProbabilityTheory.cdf (P.map (X 0)) t) ^ n) := by
    rw [hinter, hX_indep.meas_biInter fun _ _ ↦ ⟨Set.Iic t, measurableSet_Iic, rfl⟩]
    have hterm : ∀ j ∈ Finset.range n,
        P (X j ⁻¹' Set.Iic t) = ENNReal.ofReal (ProbabilityTheory.cdf (P.map (X 0)) t) := by
      intro j hj; have hjn := Finset.mem_range.mp hj
      rw [← Measure.map_apply (hX_meas j hjn) measurableSet_Iic, (hX_id j hjn).map_eq,
        ProbabilityTheory.cdf_eq_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range,
      ← ENNReal.ofReal_pow (ProbabilityTheory.cdf_nonneg _ t)]
  rw [show {ω | t < finMax X n ω} = {ω | finMax X n ω ≤ t}ᶜ by ext ω; simp [not_le],
    Measure.real, prob_compl_eq_one_sub hle_meas, hprod_meas,
    ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr
      (pow_le_one₀ (ProbabilityTheory.cdf_nonneg _ t) (ProbabilityTheory.cdf_le_one _ t)))
      ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (pow_nonneg (ProbabilityTheory.cdf_nonneg _ t) n)]

end LayercakeMax

/-! ### Expected reward of deterministic threshold stopping rules -/

section ThresholdEvaluation

private noncomputable def thresholdStepTerm {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℕ → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  (∏ j ∈ Finset.range k, (Set.Iio (t j)).indicator (fun _ ↦ (1 : ℝ)) (X j ω)) *
    (if k < n - 1 then (Set.Ici (t k)).indicator id (X k ω) else X k ω)

private lemma stoppedValue_firstExceedanceTime_eq_sum {Ω : Type*} {X : ℕ → Ω → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (t : ℕ → ℝ) (ω : Ω) :
    stoppedValue X (firstExceedanceTime X n t) ω =
      ∑ k ∈ Finset.range n, thresholdStepTerm X n t k ω := by
  classical
  have hle_n1 := firstExceedanceTime_le X n t ω
  lift firstExceedanceTime X n t ω to ℕ using
    ne_top_of_le_ne_top WithTop.coe_ne_top hle_n1 with k₀ hk₀
  have hk₀_le : k₀ ≤ n - 1 := WithTop.coe_le_coe.mp hle_n1
  have hbefore : ∀ j < k₀, X j ω < t j := fun j hj ↦ by
    by_contra! hge
    have hle_j := (firstExceedanceTime_le_iff (by omega : j < n - 1)).mpr ⟨j, le_rfl, hge⟩
    rw [← hk₀] at hle_j; exact absurd (WithTop.coe_le_coe.mp hle_j) (not_le_of_gt hj)
  have hat_k₀ : k₀ < n - 1 → t k₀ ≤ X k₀ ω := fun hk₀_lt ↦ by
    obtain ⟨k', hk'_le, hk'_ge⟩ :=
      (firstExceedanceTime_le_iff hk₀_lt).mp (by rw [← hk₀]; exact le_rfl)
    by_cases hne : k' = k₀
    · exact hne ▸ hk'_ge
    · exact absurd hk'_ge (not_le_of_gt (hbefore k' (lt_of_le_of_ne hk'_le hne)))
  rw [stoppedValue_of_eq hk₀.symm]; symm
  refine (Finset.sum_eq_single k₀
    (fun k hk hne ↦ by
      have hk_n := Finset.mem_range.mp hk
      rcases lt_trichotomy k k₀ with hlt | rfl | hgt
      · simp [thresholdStepTerm, show k < n - 1 by omega, Set.notMem_Ici.mpr (hbefore k hlt)]
      · exact absurd rfl hne
      · unfold thresholdStepTerm
        rw [Finset.prod_eq_zero (Finset.mem_range.mpr hgt)
          (Set.indicator_of_notMem (Set.notMem_Iio.mpr (hat_k₀ (by omega))) _)]; simp)
    (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega : k₀ < n)) hnot)).trans ?_
  have hprod1 :
      (∏ j ∈ Finset.range k₀, (Set.Iio (t j)).indicator (fun _ ↦ (1 : ℝ)) (X j ω)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp [Set.mem_Iio.mpr (hbefore j (Finset.mem_range.mp hj))]
  simp only [thresholdStepTerm, hprod1, one_mul]
  split_ifs with hk₀_lt <;> [simp [Set.mem_Ici.mpr (hat_k₀ hk₀_lt)]; rfl]

private lemma prod_indicator_Iio_le_one (t Y : ℕ → ℝ) :
    ∀ k : ℕ, (∏ j ∈ Finset.range k, (Set.Iio (t j)).indicator (fun _ ↦ (1 : ℝ)) (Y j)) ≤ 1
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_range_succ]
    by_cases h : Y k ∈ Set.Iio (t k) <;> simp [h, prod_indicator_Iio_le_one t Y k]

private lemma integrable_and_integral_finset_sum {α : Type*} [MeasurableSpace α] {P : Measure α}
    (s : Finset ℕ) (f : ℕ → α → ℝ) (hf : ∀ k ∈ s, Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) P ∧
      (∫ ω, ∑ k ∈ s, f k ω ∂P) = ∑ k ∈ s, ∫ ω, f k ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have ha_int := hf a (Finset.mem_insert_self a s)
    refine ⟨(ha_int.add hint_s).congr (ae_of_all P fun ω ↦ by simp [Finset.sum_insert ha]), ?_⟩
    rw [integral_congr_ae (ae_of_all P fun ω ↦ Finset.sum_insert ha),
      integral_add ha_int hint_s, heq_s, Finset.sum_insert ha]

private noncomputable def thresholdExpectedReward (μ : Measure ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (∏ j ∈ Finset.range k, μ.real (Set.Iio (t j))) *
      (if k < n - 1 then ∫ x, (Set.Ici (t k)).indicator id x ∂μ else ∫ x, x ∂μ)

private lemma integral_stoppedValue_firstExceedanceTime_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hX_meas : ∀ j < n, Measurable (X j)) (hX_int : ∀ j < n, Integrable (X j) P)
    (hX_indep : iIndepFun X P) (hX_id : ∀ j < n, IdentDistrib (X j) (X 0) P P)
    (t : ℕ → ℝ) :
    (∫ ω, stoppedValue X (firstExceedanceTime X n t) ω ∂P) =
      thresholdExpectedReward (P.map (X 0)) t n := by
  let μ : Measure ℝ := P.map (X 0)
  have hint_term : ∀ k ∈ Finset.range n, Integrable (thresholdStepTerm X n t k) P := by
    intro k hk; have hkn := Finset.mem_range.mp hk
    have hmeas : Measurable (thresholdStepTerm X n t k) := by
      unfold thresholdStepTerm
      refine (Finset.measurable_prod _ fun j hj ↦
        (measurable_const.indicator measurableSet_Iio).comp
          (hX_meas j ((Finset.mem_range.mp hj).trans hkn))).mul ?_
      split_ifs
      · exact (measurable_id.indicator measurableSet_Ici).comp (hX_meas k hkn)
      · exact hX_meas k hkn
    refine (hX_int k hkn).norm.mono' hmeas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    let p := ∏ j ∈ Finset.range k, (Set.Iio (t j)).indicator (fun _ ↦ (1 : ℝ)) (X j ω)
    let z := if k < n - 1 then (Set.Ici (t k)).indicator id (X k ω) else X k ω
    have hp0 : 0 ≤ p := Finset.prod_nonneg fun _ _ ↦ by unfold Set.indicator; split_ifs <;> norm_num
    have hp1 : p ≤ 1 := prod_indicator_Iio_le_one t (fun j ↦ X j ω) k
    have hz : ‖z‖ ≤ ‖X k ω‖ := by
      dsimp only [z]; split_ifs
      · unfold Set.indicator; split_ifs <;> simp
      · exact le_rfl
    have hsub : 0 ≤ (1 - p) * ‖z‖ := mul_nonneg (sub_nonneg.mpr hp1) (norm_nonneg _)
    change ‖p * z‖ ≤ ‖X k ω‖; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0, ← Real.norm_eq_abs]
    linarith [show p * ‖z‖ = ‖z‖ - (1 - p) * ‖z‖ by ring]
  rw [funext (stoppedValue_firstExceedanceTime_eq_sum hn t),
    (integrable_and_integral_finset_sum _ _ hint_term).2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn := Finset.mem_range.mp hk
  let g : Fin (k + 1) → ℝ → ℝ := fun i x ↦
    if i.val < k then (Set.Iio (t i.val)).indicator (fun _ ↦ (1 : ℝ)) x
    else if k < n - 1 then (Set.Ici (t k)).indicator id x else x
  have hrew : thresholdStepTerm X n t k = fun ω ↦ ∏ i : Fin (k + 1), g i (X i.val ω) := by
    ext ω; rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceIte, thresholdStepTerm, g]
    rw [← Fin.prod_univ_eq_prod_range]; congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp
        [i.isLt]
  have hg_meas : ∀ i : Fin (k + 1), Measurable (g i) := fun i ↦ by
    dsimp only [g]; split_ifs
    · exact measurable_const.indicator measurableSet_Iio
    · exact measurable_id.indicator measurableSet_Ici
    · exact measurable_id
  rw [hrew, (hX_indep.precomp Fin.val_injective).integral_fun_prod_comp
    (fun i ↦ (hX_meas i.val (by omega)).aemeasurable)
    (fun i ↦ (hg_meas i).aestronglyMeasurable), Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceIte, g]; congr 1
  · rw [← Fin.prod_univ_eq_prod_range]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [i.isLt, ↓reduceIte]
    rw [← integral_map (hX_meas i.val (i.isLt.trans hkn)).aemeasurable
        (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable,
      (hX_id i.val (i.isLt.trans hkn)).map_eq, integral_indicator measurableSet_Iio,
      setIntegral_const, smul_eq_mul, mul_one]
  · have hmap : P.map (X k) = μ := (hX_id k hkn).map_eq
    split_ifs
    · rw [← integral_map (hX_meas k hkn).aemeasurable
          (measurable_id.indicator measurableSet_Ici).aestronglyMeasurable, hmap]
    · rw [← integral_map (f := fun x : ℝ ↦ x) (hX_meas k hkn).aemeasurable
          measurable_id.aestronglyMeasurable, hmap]

private lemma integral_ite_ge_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_int : Integrable id μ) (q V : ℝ) :
    (∫ x, (if q ≤ x then x else V) ∂μ) =
      (∫ x, (Set.Ici q).indicator id x ∂μ) + μ.real (Set.Iio q) * V := by
  have hsplit : (fun x : ℝ ↦ if q ≤ x then x else V) =
      fun x ↦ (Set.Ici q).indicator id x + (Set.Iio q).indicator (fun _ ↦ V) x := by
    ext x; unfold Set.indicator; simp only [Set.mem_Ici, Set.mem_Iio, id_eq]
    split_ifs with h1 h2 h2 <;> [linarith; simp; simp; exact absurd (lt_of_not_ge h1) h2]
  rw [congrArg (integral μ) hsplit, integral_add (hμ_int.indicator measurableSet_Ici)
    ((integrable_const V).indicator measurableSet_Iio),
    integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul]

private lemma thresholdExpectedReward_succ_succ {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_int : Integrable id μ) (t : ℕ → ℝ) (m : ℕ) :
    thresholdExpectedReward μ t (m + 2) =
      ∫ x, (if t 0 ≤ x then x else thresholdExpectedReward μ (fun j ↦ t (j + 1)) (m + 1)) ∂μ := by
  rw [integral_ite_ge_eq hμ_int]; unfold thresholdExpectedReward
  rw [show m + 2 - 1 = m + 1 from rfl, show m + 1 - 1 = m from rfl, Finset.sum_range_succ']
  simp only [Finset.range_zero, Finset.prod_empty, one_mul, Nat.zero_lt_succ, ↓reduceIte, add_comm]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_range_succ', mul_comm _ (μ.real (Set.Iio (t 0))), mul_assoc]
  congr 2; by_cases hkm : k < m <;> simp [hkm, show k + 1 < m + 1 ↔ k < m by omega]

private lemma integrable_id_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X0 : Ω → ℝ} (hX0_meas : Measurable X0) (hX0_int : Integrable X0 P) :
    Integrable id (P.map X0) :=
  (integrable_map_measure aestronglyMeasurable_id hX0_meas.aemeasurable).mpr hX0_int

private lemma thresholdExpectedReward_iidProphetThreshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X0 : Ω → ℝ}
    (hX0_nonneg : ∀ ω, 0 ≤ X0 ω) (hX0_meas : Measurable X0) (hX0_int : Integrable X0 P) :
    ∀ m : ℕ,
      thresholdExpectedReward (P.map X0) (iidProphetThreshold P X0 (m + 1)) (m + 1) =
        iidDpValue (P.map X0) (m + 1)
  | 0 => by
    have hnn : ∀ᵐ x ∂(P.map X0), 0 ≤ x :=
      (ae_map_iff hX0_meas.aemeasurable measurableSet_Ici).mpr (ae_of_all P hX0_nonneg)
    have hmax : (fun x : ℝ ↦ max x 0) =ᵐ[P.map X0] fun x ↦ x := by
      filter_upwards [hnn] with x hx using max_eq_left hx
    simp [thresholdExpectedReward, iidDpValue_succ, iidDpValue_zero, integral_congr_ae hmax]
  | m + 1 => by
    have hshift : (fun j ↦ iidProphetThreshold P X0 (m + 2) (j + 1)) =
        iidProphetThreshold P X0 (m + 1) := by
      ext j; simp only [iidProphetThreshold_def,
        show j + 1 + 1 < m + 2 ↔ j + 1 < m + 1 by omega,
        show m + 2 - 1 - (j + 1) = m + 1 - 1 - j by omega]
    rw [thresholdExpectedReward_succ_succ (integrable_id_map hX0_meas hX0_int), hshift,
      thresholdExpectedReward_iidProphetThreshold hX0_nonneg hX0_meas hX0_int m,
      iidProphetThreshold_of_lt P X0 (by omega : 0 + 1 < m + 2),
      show m + 2 - 1 - 0 = m + 1 by omega]
    generalize hV : iidDpValue (P.map X0) (m + 1) = V
    rw [show (fun x : ℝ ↦ if V ≤ x then x else V) = fun x ↦ max x V by
      ext x; by_cases hle : V ≤ x <;> simp [hle, le_of_not_ge], ← hV]
    exact (iidDpValue_succ (P.map X0) (m + 1)).symm

/-- Explicit dynamic-programming threshold prophet inequality for `n ≥ 1` nonnegative,
integrable, independent and identically distributed random variables: stopping at
`firstExceedanceTime X n (iidProphetThreshold P (X 0) n)` achieves expected reward at least
`(149 / 200) * ∫ ω, finMax X n ω ∂P`. -/
theorem iid_prophet_inequality_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hX_nonneg : ∀ j < n, ∀ ω, 0 ≤ X j ω) (hX_meas : ∀ j < n, Measurable (X j))
    (hX_int : ∀ j < n, Integrable (X j) P) (hX_indep : iIndepFun X P)
    (hX_id : ∀ j < n, IdentDistrib (X j) (X 0) P P) :
    iidProphetRatio * (∫ ω, finMax X n ω ∂P) ≤
      ∫ ω, stoppedValue X (firstExceedanceTime X n (iidProphetThreshold P (X 0) n)) ω ∂P := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [integral_stoppedValue_firstExceedanceTime_eq hn hX_meas hX_int hX_indep hX_id,
    thresholdExpectedReward_iidProphetThreshold (hX_nonneg 0 hn) (hX_meas 0 hn) (hX_int 0 hn) m]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hnn_int : 0 ≤ ∫ ω, finMax X 1 ω ∂P :=
      integral_nonneg fun ω ↦ finMax_nonneg fun j hj ↦ hX_nonneg j hj ω
    rw [show iidDpValue (P.map (X 0)) 1 = ∫ ω, finMax X 1 ω ∂P by
      rw [← thresholdExpectedReward_iidProphetThreshold (hX_nonneg 0 hn) (hX_meas 0 hn)
        (hX_int 0 hn) 0,
        ← integral_stoppedValue_firstExceedanceTime_eq hn hX_meas hX_int hX_indep hX_id]
      simp [stoppedValue]]
    exact mul_le_of_le_one_left hnn_int iidProphetRatio_lt_one.le
  · rw [integral_finMax_eq_integral_one_sub_cdf_pow hn hX_nonneg hX_meas hX_int hX_indep hX_id]
    exact iidDpValue_ge_iidProphetRatio_mul_integral (by omega : 2 ≤ m + 1)
      (integrable_id_map (hX_meas 0 hn) (hX_int 0 hn))

end ThresholdEvaluation

/-! ### Atomless quantile-threshold prophet inequality -/

section QuantileThreshold

private lemma measure_Iio_union_singleton {μ : Measure ℝ} [NullSingletonClass μ] (q : ℝ) :
    μ (Set.Iio q ∪ {q}) = μ (Set.Iio q) :=
  le_antisymm ((measure_union_le _ _).trans (by simp)) (measure_mono Set.subset_union_left)

private lemma measureReal_Iio_quantile_eq_of_nullSingleton {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ_Iio0 : μ (Set.Iio 0) = 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    μ.real (Set.Iio (μ.quantile r)) = r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rw [Measure.quantile_of_nonpos μ le_rfl, Measure.real, hμ_Iio0, ENNReal.toReal_zero]
  · have hreal : μ.real (Set.Iic (μ.quantile r)) = μ.real (Set.Iio (μ.quantile r)) := by
      change (μ (Set.Iic (μ.quantile r))).toReal = (μ (Set.Iio (μ.quantile r))).toReal
      rw [← Set.Iio_union_right, measure_Iio_union_singleton]
    rw [← hreal, ← ProbabilityTheory.cdf_eq_real μ, Measure.cdf_quantile_of_noAtoms μ hr_pos hr1]

private lemma integral_ite_quantile_eq_of_nullSingleton {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ_Iio0 : μ (Set.Iio 0) = 0) (hμ_int : Integrable id μ)
    {r V : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ x, (if μ.quantile r ≤ x then x else V) ∂μ) =
      (∫ t in Set.Ioi (0 : ℝ), min (1 - r) (1 - ProbabilityTheory.cdf μ t)) + r * V := by
  let q := μ.quantile r
  have hq_real := measureReal_Iio_quantile_eq_of_nullSingleton hμ_Iio0 hr0 hr1
  have hq_cdf : ProbabilityTheory.cdf μ q = r := by
    rw [ProbabilityTheory.cdf_eq_real]; change (μ (Set.Iic q)).toReal = r
    rw [← Set.Iio_union_right, measure_Iio_union_singleton]; exact hq_real
  rw [integral_ite_ge_eq hμ_int, hq_real]; congr 1
  let g : ℝ → ℝ := (Set.Ici q).indicator (fun x ↦ max x 0)
  have hnn_ae : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [Set.Iio] using hμ_Iio0
  have hae_g : (Set.Ici q).indicator id =ᵐ[μ] g := by
    filter_upwards [hnn_ae] with x hx
    simp only [g, Set.indicator, id_eq]; split_ifs <;> [exact (max_eq_left hx).symm; rfl]
  have hg_int : Integrable g μ := (hμ_int.sup (integrable_const 0)).indicator measurableSet_Ici
  rw [integral_congr_ae hae_g, hg_int.integral_eq_integral_meas_lt
    (ae_of_all μ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) x)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos := Set.mem_Ioi.mp ht
  have hset : {x : ℝ | t < g x} = Set.Ici q ∩ Set.Ioi t := by
    ext x
    simp only [g, Set.indicator, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
    split_ifs with hqx
    · exact ⟨fun h ↦ ⟨hqx, (lt_max_iff.mp h).resolve_right (not_lt_of_ge ht_pos.le)⟩,
        fun ⟨_, htx⟩ ↦ lt_max_of_lt_left htx⟩
    · exact ⟨fun h ↦ absurd h (not_lt_of_ge ht_pos.le), fun ⟨hqx', _⟩ ↦ absurd hqx' hqx⟩
  rw [hset]; rcases le_or_gt q t with hqt | htq
  · have hcdf_le := (ProbabilityTheory.monotone_cdf μ) hqt
    rw [Set.inter_eq_right.mpr fun _ hx ↦ hqt.trans (le_of_lt (Set.mem_Ioi.mp hx)),
      Measure.measureReal_Ioi_eq_one_sub_cdf μ t, min_eq_right (by linarith)]
  · have hIci_Ioi : μ.real (Set.Ici q) = μ.real (Set.Ioi q) := by
      change (μ (Set.Ici q)).toReal = (μ (Set.Ioi q)).toReal; rw [← Set.Ioi_union_left,
        le_antisymm ((measure_union_le _ _).trans (by simp)) (measure_mono Set.subset_union_left)]
    have hcdf_le := (ProbabilityTheory.monotone_cdf μ) htq.le
    rw [Set.inter_eq_left.mpr fun _ hx ↦ htq.trans_le (Set.mem_Ici.mp hx),
      hIci_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf μ q, hq_cdf, min_eq_left (by linarith)]

private noncomputable def quantileKernelTail (n m : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m,
    (∏ i ∈ Finset.range j, iidContinuationProb n (n - m + i)) *
      min (1 - iidContinuationProb n (n - m + j)) (1 - y)

private lemma one_sub_pow_le_nat_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ k : ℕ, 1 - c ^ k ≤ (k : ℝ) * (1 - c)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.cast_succ, show 1 - c ^ k * c = (1 - c) + c * (1 - c ^ k) by ring]
    linarith [mul_le_mul hc1 (one_sub_pow_le_nat_mul hc0 hc1 k)
      (sub_nonneg.mpr (pow_le_one₀ hc0 hc1)) zero_le_one]

private lemma set_lt_max_zero {t : ℝ} (ht : 0 < t) : {x : ℝ | t < max x 0} = Set.Ioi t := by
  ext x; simp [lt_max_iff, not_lt_of_ge ht.le]

private lemma integrableOn_one_sub_cdf_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_int : Integrable id μ) :
    IntegrableOn (fun t ↦ 1 - ProbabilityTheory.cdf μ t) (Set.Ioi (0 : ℝ)) volume := by
  have hint_pos : Integrable (fun x ↦ max x 0) μ := hμ_int.sup (integrable_const 0)
  have hnn : 0 ≤ᵐ[μ] fun x ↦ max x 0 := ae_of_all μ fun x ↦ le_max_right x 0
  have hlc := lintegral_eq_lintegral_meas_lt μ hnn hint_pos.aemeasurable
  have hmeas_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      μ {x : ℝ | t < max x 0} = ENNReal.ofReal (1 - ProbabilityTheory.cdf μ t) := fun t ht ↦ by
    rw [set_lt_max_zero (Set.mem_Ioi.mp ht), ← Measure.measureReal_Ioi_eq_one_sub_cdf μ t,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hmeas_eq] at hlc
  have hcdf_meas := (ProbabilityTheory.monotone_cdf μ).measurable
  refine ⟨(measurable_const.sub hcdf_meas).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun t ↦ sub_nonneg.mpr (ProbabilityTheory.cdf_le_one μ t))).mpr ?_⟩
  rw [← hlc]; exact (hasFiniteIntegral_iff_ofReal hnn).mp hint_pos.2

private lemma integrableOn_min_one_sub_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_int : Integrable id μ) {r : ℝ} (hr1 : r ≤ 1) :
    IntegrableOn (fun t ↦ min (1 - r) (1 - ProbabilityTheory.cdf μ t))
      (Set.Ioi (0 : ℝ)) volume := by
  have hcdf_meas := (ProbabilityTheory.monotone_cdf μ).measurable
  have hm : Measurable fun t ↦ min (1 - r) (1 - ProbabilityTheory.cdf μ t) := by fun_prop
  refine (integrableOn_one_sub_cdf_Ioi hμ_int).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (le_min (sub_nonneg.mpr hr1)
    (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one μ t)))]
  exact min_le_right _ _

private lemma integrableOn_quantileKernelTail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_int : Integrable id μ) (n m : ℕ) :
    IntegrableOn (fun t ↦ quantileKernelTail n m (ProbabilityTheory.cdf μ t))
      (Set.Ioi (0 : ℝ)) volume := by
  suffices hgen : ∀ (a k : ℕ),
      IntegrableOn (fun t ↦ ∑ j ∈ Finset.range k,
        (∏ i ∈ Finset.range j, iidContinuationProb n (a + i)) *
          min (1 - iidContinuationProb n (a + j)) (1 - ProbabilityTheory.cdf μ t))
        (Set.Ioi (0 : ℝ)) volume from hgen (n - m) m
  intro a k; induction k with
  | zero => simp
  | succ k ih =>
    exact (ih.add ((integrableOn_min_one_sub_cdf hμ_int
      (iidContinuationProb_mem_Icc n (a + k)).2).const_mul _)).congr_fun
      (fun t _ ↦ (Finset.sum_range_succ _ k).symm) measurableSet_Ioi

private lemma setIntegral_one_sub_cdf_eq_integral_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_int : Integrable id μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ x) :
    (∫ t in Set.Ioi (0 : ℝ), (1 - ProbabilityTheory.cdf μ t)) = ∫ x, x ∂μ := by
  have hmax : (fun x : ℝ ↦ max x 0) =ᵐ[μ] id := by
    filter_upwards [hnn] with x hx using max_eq_left hx
  have hint_pos : Integrable (fun x ↦ max x 0) μ := hμ_int.sup (integrable_const 0)
  change (∫ t in Set.Ioi (0 : ℝ), (1 - ProbabilityTheory.cdf μ t)) = ∫ x, id x ∂μ
  rw [← integral_congr_ae hmax,
    hint_pos.integral_eq_integral_meas_lt (ae_of_all μ fun x ↦ le_max_right x 0)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [set_lt_max_zero (Set.mem_Ioi.mp ht), Measure.measureReal_Ioi_eq_one_sub_cdf μ t]

/-- Explicit power-cascade quantile-threshold prophet inequality for `n ≥ 1` nonnegative,
integrable, independent and identically distributed random variables with atomless common law:
stopping at `firstExceedanceTime X n (iidQuantileThreshold P (X 0) n)` achieves expected reward at
least `(149 / 200) * ∫ ω, finMax X n ω ∂P`. -/
theorem iid_prophet_inequality_quantile_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hX_nonneg : ∀ j < n, ∀ ω, 0 ≤ X j ω) (hX_meas : ∀ j < n, Measurable (X j))
    (hX_int : ∀ j < n, Integrable (X j) P) (hX_indep : iIndepFun X P)
    (hX_id : ∀ j < n, IdentDistrib (X j) (X 0) P P)
    [NullSingletonClass (P.map (X 0))] :
    iidProphetRatio * (∫ ω, finMax X n ω ∂P) ≤
      ∫ ω, stoppedValue X (firstExceedanceTime X n (iidQuantileThreshold P (X 0) n)) ω ∂P := by
  let μ : Measure ℝ := P.map (X 0)
  have hμ_int := integrable_id_map (hX_meas 0 hn) (hX_int 0 hn)
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x :=
    (ae_map_iff (hX_meas 0 hn).aemeasurable measurableSet_Ici).mpr (ae_of_all P (hX_nonneg 0 hn))
  have hμ_Iio0 : μ (Set.Iio 0) = 0 := by rw [ae_iff] at hnn; simpa [Set.Iio] using hnn
  rw [integral_stoppedValue_firstExceedanceTime_eq hn hX_meas hX_int hX_indep hX_id]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hnn_int : 0 ≤ ∫ ω, finMax X 1 ω ∂P :=
      integral_nonneg fun ω ↦ finMax_nonneg fun j hj ↦ hX_nonneg j hj ω
    rw [show thresholdExpectedReward μ (iidQuantileThreshold P (X 0) 1) 1 =
        ∫ ω, finMax X 1 ω ∂P by
      rw [← integral_stoppedValue_firstExceedanceTime_eq hn hX_meas hX_int hX_indep hX_id]
      simp [stoppedValue]]
    exact mul_le_of_le_one_left hnn_int iidProphetRatio_lt_one.le
  · have h_ind : ∀ m, 1 ≤ m → m ≤ n →
        (∫ t in Set.Ioi (0 : ℝ), quantileKernelTail n m (ProbabilityTheory.cdf μ t)) ≤
          thresholdExpectedReward μ (fun j ↦ iidQuantileThreshold P (X 0) n (n - m + j)) m := by
      intro m hm1; induction m, hm1 using Nat.le_induction with
      | base =>
        intro _
        simpa [quantileKernelTail, thresholdExpectedReward] using (setIntegral_mono_on
          (integrableOn_min_one_sub_cdf hμ_int (iidContinuationProb_mem_Icc n (n - 1)).2)
          (integrableOn_one_sub_cdf_Ioi hμ_int) measurableSet_Ioi fun t _ ↦ min_le_right _ _
          ).trans_eq (setIntegral_one_sub_cdf_eq_integral_id hμ_int hnn)
      | succ m hm1 ih =>
        intro hmn; let r := iidContinuationProb n (n - (m + 1))
        have hr0 := (iidContinuationProb_mem_Icc n (n - (m + 1))).1
        have hr1 := iidContinuationProb_lt_one n (n - (m + 1))
        have hrec : ∀ y, quantileKernelTail n (m + 1) y =
            min (1 - r) (1 - y) + r * quantileKernelTail n m y := fun y ↦ by
          have hidx : ∀ i, n - (m + 1) + (i + 1) = n - m + i := fun i ↦ by omega
          dsimp only [quantileKernelTail]
          rw [Finset.sum_range_succ', Finset.prod_range_zero, one_mul, Nat.add_zero,
            Finset.mul_sum, add_comm]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.prod_range_succ', Finset.prod_congr rfl fun i _ ↦ by rw [hidx],
            hidx, Nat.add_zero]; dsimp only [r]; ring
        have hshift_t :
            (fun j ↦ iidQuantileThreshold P (X 0) n (n - (m + 1) + (j + 1))) =
              fun j ↦ iidQuantileThreshold P (X 0) n (n - m + j) := by ext j; congr 1; omega
        have ht0 : iidQuantileThreshold P (X 0) n (n - (m + 1) + 0) = μ.quantile r := by
          rw [iidQuantileThreshold_def, ite_eq_left (by omega : n - (m + 1) + 0 + 1 < n)]; rfl
        rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hrec (ProbabilityTheory.cdf μ t),
          integral_add (integrableOn_min_one_sub_cdf hμ_int hr1.le)
            ((integrableOn_quantileKernelTail hμ_int n m).const_mul r),
          integral_const_mul, show m + 1 = (m - 1) + 2 by omega,
          thresholdExpectedReward_succ_succ hμ_int, show m - 1 + 2 = m + 1 by omega,
          show (m - 1) + 1 = m by omega, ht0, hshift_t,
          integral_ite_quantile_eq_of_nullSingleton hμ_Iio0 hμ_int hr0 hr1]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hmn)) hr0) _
    have hfull : (∫ t in Set.Ioi (0 : ℝ), quantileKernelTail n n (ProbabilityTheory.cdf μ t)) ≤
        thresholdExpectedReward μ (iidQuantileThreshold P (X 0) n) n := by
      simpa [quantileKernelTail] using h_ind n hn le_rfl
    have hint_pow :
        IntegrableOn (fun t ↦ 1 - (ProbabilityTheory.cdf μ t) ^ n) (Set.Ioi (0 : ℝ)) volume := by
      have hcdf_meas := (ProbabilityTheory.monotone_cdf μ).measurable
      have hm : Measurable fun t ↦ 1 - (ProbabilityTheory.cdf μ t) ^ n := by fun_prop
      refine ((integrableOn_one_sub_cdf_Ioi hμ_int).const_mul (n : ℝ)).mono'
        hm.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
      have hc0 := ProbabilityTheory.cdf_nonneg μ t; have hc1 := ProbabilityTheory.cdf_le_one μ t
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hc0 hc1))]
      exact one_sub_pow_le_nat_mul hc0 hc1 n
    have hker :
        (∫ t in Set.Ioi (0 : ℝ), iidProphetRatio * (1 - (ProbabilityTheory.cdf μ t) ^ n)) ≤
          ∫ t in Set.Ioi (0 : ℝ), quantileKernelTail n n (ProbabilityTheory.cdf μ t) := by
      refine setIntegral_mono_on (hint_pow.const_mul iidProphetRatio)
        (integrableOn_quantileKernelTail hμ_int n n) measurableSet_Ioi fun t _ ↦ ?_
      simpa [quantileKernelTail] using prophet_kernel_bound hn2
        ⟨ProbabilityTheory.cdf_nonneg μ t, ProbabilityTheory.cdf_le_one μ t⟩
    rw [integral_finMax_eq_integral_one_sub_cdf_pow hn hX_nonneg hX_meas hX_int hX_indep hX_id,
      ← integral_const_mul]
    exact hker.trans hfull

end QuantileThreshold

/-! ### Snell-envelope and optimal-stopping prophet inequalities -/

section SnellProphet

/-- **I.I.D. Prophet Inequality (Snell envelope and first optimal stopping time)**:
for any `n ≥ 1` nonnegative, integrable, independent and identically distributed random variables
`X 0, ..., X (n - 1)` on a probability space `(Ω, m0, P)`, both the expected Snell envelope at date
`0` and the expected reward at `firstOptimalStoppingTime X (iidNaturalFiltration X) P (n - 1) 0`
are at least `(149 / 200) * ∫ ω, finMax X n ω ∂P`. -/
theorem iid_prophet_inequality {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hX_nonneg : ∀ j < n, ∀ ω, 0 ≤ X j ω) (hX_meas : ∀ j < n, Measurable (X j))
    (hX_int : ∀ j < n, Integrable (X j) P) (hX_indep : iIndepFun X P)
    (hX_id : ∀ j < n, IdentDistrib (X j) (X 0) P P) :
    iidProphetRatio * (∫ ω, finMax X n ω ∂P) ≤
      ∫ ω, snellEnvelope X (iidNaturalFiltration X) P (n - 1) 0 ω ∂P ∧
    iidProphetRatio * (∫ ω, finMax X n ω ∂P) ≤
      ∫ ω, stoppedValue X (firstOptimalStoppingTime X (iidNaturalFiltration X) P (n - 1) 0)
        ω ∂P := by
  have hZ_meas : ∀ k ≤ n - 1, StronglyMeasurable[iidNaturalFiltration X k] (X k) :=
    fun k hk ↦ stronglyMeasurable_iidNaturalFiltration_of_le (N := n - 1)
      (fun j hj ↦ hX_meas j (by omega)) hk
  have hsnell : iidProphetRatio * (∫ ω, finMax X n ω ∂P) ≤
      ∫ ω, snellEnvelope X (iidNaturalFiltration X) P (n - 1) 0 ω ∂P :=
    (iid_prophet_inequality_threshold hn hX_nonneg hX_meas hX_int hX_indep hX_id).trans
      (integral_stoppedValue_le_snellEnvelope (Nat.zero_le (n - 1))
        (isAdmissibleStoppingTime_firstExceedanceTime (X := X) (n := n)
          (fun j hj ↦ hX_meas j (by omega)) (iidProphetThreshold P (X 0) n))
        hZ_meas fun k hk ↦ hX_int k (by omega))
  exact ⟨hsnell, hsnell.trans_eq (integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime
    (Nat.zero_le (n - 1)) hZ_meas fun k hk ↦ hX_int k (by omega))⟩

/-- Global-sequence specialization of `ProbabilityTheory.iid_prophet_inequality` for an infinite
sequence `X : ℕ → Ω → ℝ` of nonnegative, integrable, mutually independent and identically
distributed random variables. -/
theorem iid_prophet_inequality_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hX_nonneg : ∀ j ω, 0 ≤ X j ω) (hX_meas : ∀ j, Measurable (X j))
    (hX_int : ∀ j, Integrable (X j) P) (hX_indep : iIndepFun X P)
    (hX_id : ∀ j, IdentDistrib (X j) (X 0) P P) :
    iidProphetRatio * (∫ ω, finMax X n ω ∂P) ≤
      ∫ ω, snellEnvelope X (iidNaturalFiltration X) P (n - 1) 0 ω ∂P ∧
    iidProphetRatio * (∫ ω, finMax X n ω ∂P) ≤
      ∫ ω, stoppedValue X (firstOptimalStoppingTime X (iidNaturalFiltration X) P (n - 1) 0)
        ω ∂P :=
  iid_prophet_inequality hn (fun j _ ω ↦ hX_nonneg j ω) (fun j _ ↦ hX_meas j)
    (fun j _ ↦ hX_int j) hX_indep (fun j _ ↦ hX_id j)

end SnellProphet

/-! ### Explicit Bernoulli product witnesses on `Fin 1 → Bool` and `Fin 2 → Bool` -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

private instance instIsProbabilityMeasureFairBool : IsProbabilityMeasure fairBoolMeasure := by
  unfold fairBoolMeasure; infer_instance

private lemma fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = (1 / 2 : ℝ≥0∞) := by
  unfold fairBoolMeasure
  cases b <;> rw [bernoulliMeasure_apply _ (MeasurableSet.singleton _)] <;>
    simp only [Set.mem_singleton_iff, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
      one_div] <;>
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_inj] <;>
    ext <;> simp [unitInterval.symm]; norm_num

private noncomputable def finFairCoinMeasure (m : ℕ) : Measure (Fin m → Bool) :=
  Measure.pi fun _ ↦ fairBoolMeasure

private instance instIsProbabilityMeasureFinFairCoin (m : ℕ) :
    IsProbabilityMeasure (finFairCoinMeasure m) := by
  unfold finFairCoinMeasure; infer_instance

private def boolReward (b : Bool) : ℝ := if b then 2 else 0

private def coinReward (m j : ℕ) (ω : Fin m → Bool) : ℝ :=
  if h : j < m then boolReward (ω ⟨j, h⟩) else 0

private lemma measurable_coinReward (m j : ℕ) : Measurable (coinReward m j) := by
  unfold coinReward; split_ifs with h
  · exact (Measurable.of_discrete (f := boolReward)).comp (measurable_pi_apply (⟨j, h⟩ : Fin m))
  · exact measurable_const

private lemma iIndepFun_coinReward (m : ℕ) : iIndepFun (coinReward m) (finFairCoinMeasure m) := by
  classical
  have hpi : iIndepFun (fun (i : Fin m) (ω : Fin m → Bool) ↦ boolReward (ω i))
      (finFairCoinMeasure m) := iIndepFun_pi (X := fun _ ↦ boolReward) fun _ ↦
    (Measurable.of_discrete (f := boolReward)).aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  by_cases h0 : ∃ j ∈ S, m ≤ j ∧ (0 : ℝ) ∉ sets j
  · obtain ⟨j₀, hj₀S, hj₀m, hj₀_not⟩ := h0
    have hemp : coinReward m j₀ ⁻¹' sets j₀ = ∅ := by
      ext ω; simp [coinReward, not_lt_of_ge hj₀m, hj₀_not]
    have hlhs : finFairCoinMeasure m (⋂ j ∈ S, coinReward m j ⁻¹' sets j) = 0 :=
      measure_mono_null (Set.biInter_subset_of_mem hj₀S) (by simp [hemp])
    have hrhs : ∏ j ∈ S, finFairCoinMeasure m (coinReward m j ⁻¹' sets j) = 0 :=
      Finset.prod_eq_zero hj₀S (by simp [hemp])
    rw [hlhs, hrhs]
  · push Not at h0
    let emb : {x // x ∈ S.filter (· < m)} ↪ Fin m :=
      ⟨fun j ↦ ⟨j.val, (Finset.mem_filter.mp j.property).2⟩, fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩
    let S' : Finset (Fin m) := (S.filter (· < m)).attach.map emb
    have hInter_eq : (⋂ j ∈ S, coinReward m j ⁻¹' sets j) =
        ⋂ i ∈ S', (fun ω : Fin m → Bool ↦ boolReward (ω i)) ⁻¹' sets i.val := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, S', Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_filter]
      refine ⟨fun h i ⟨j, ⟨hjS, hjm⟩, hi⟩ ↦ ?_, fun h j hjS ↦ ?_⟩
      · have h1 : emb ⟨j, Finset.mem_filter.mpr ⟨hjS, hjm⟩⟩ = ⟨j, hjm⟩ := rfl
        rw [← hi, h1]; simpa [coinReward, hjm] using h j hjS
      · by_cases hjm : j < m
        · simpa [coinReward, hjm] using h ⟨j, hjm⟩ ⟨j, ⟨hjS, hjm⟩, rfl⟩
        · simpa [coinReward, hjm] using h0 j hjS (not_lt.mp hjm)
    have hProd_eq : (∏ j ∈ S, finFairCoinMeasure m (coinReward m j ⁻¹' sets j)) =
        ∏ i ∈ S', finFairCoinMeasure m
          ((fun ω : Fin m → Bool ↦ boolReward (ω i)) ⁻¹' sets i.val) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (· < m)]
      have hge_one : (∏ j ∈ S.filter (fun j ↦ ¬ j < m),
          finFairCoinMeasure m (coinReward m j ⁻¹' sets j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          obtain ⟨hjS, hnjm⟩ := Finset.mem_filter.mp hj
          have huniv : coinReward m j ⁻¹' sets j = Set.univ := by
            ext ω; simp [coinReward, hnjm, h0 j hjS (not_lt.mp hnjm)]
          rw [huniv, measure_univ]
      rw [hge_one, mul_one, Finset.prod_map, ← Finset.prod_attach]
      refine Finset.prod_congr rfl fun j _ ↦ congrArg (finFairCoinMeasure m) ?_
      have hjm : j.val < m := (Finset.mem_filter.mp j.property).2
      have h1 : emb j = ⟨j.val, hjm⟩ := rfl; rw [h1]; ext ω; simp [coinReward, hjm]
    rw [hInter_eq, hProd_eq, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpi) S' fun i hi ↦ by
      obtain ⟨j, _, rfl⟩ :=
          Finset.mem_map.mp hi; exact hsets j.val (Finset.mem_filter.mp j.property).1]

private lemma identDistrib_coinReward {m j : ℕ} (hj : j < m) :
    IdentDistrib (coinReward m j) (coinReward m 0)
      (finFairCoinMeasure m) (finFairCoinMeasure m) where
  aemeasurable_fst := (measurable_coinReward m j).aemeasurable
  aemeasurable_snd := (measurable_coinReward m 0).aemeasurable
  map_eq := by
    have hm0 := Nat.zero_lt_of_lt hj
    have hpi : ∀ i : Fin m, (finFairCoinMeasure m).map (fun ω : Fin m → Bool ↦ ω i) =
        fairBoolMeasure := fun i ↦
      (measurePreserving_eval (fun _ : Fin m ↦ fairBoolMeasure) i).map_eq
    have hfn : ∀ {k : ℕ} (hk : k < m),
        coinReward m k = boolReward ∘ (fun ω : Fin m → Bool ↦ ω ⟨k, hk⟩) :=
      fun hk ↦ by ext ω; simp [coinReward, hk]
    rw [hfn hj, hfn hm0, ← Measure.map_map (Measurable.of_discrete (f := boolReward))
      (measurable_pi_apply (⟨j, hj⟩ : Fin m)),
      ← Measure.map_map (Measurable.of_discrete (f := boolReward))
        (measurable_pi_apply (⟨0, hm0⟩ : Fin m)), hpi ⟨j, hj⟩, hpi ⟨0, hm0⟩]

private lemma finFairCoinMeasure_singleton {m : ℕ} (ω : Fin m → Bool) :
    (finFairCoinMeasure m).real {ω} = ((1 / 2 : ℝ) ^ m) := by
  rw [Measure.real, finFairCoinMeasure,
    show ({ω} : Set (Fin m → Bool)) = Set.univ.pi fun i ↦ {ω i} by ext ω'; simp [funext_iff],
    Measure.pi_pi]; simp [fairBoolMeasure_singleton, ENNReal.toReal_pow]

private lemma integral_finOne_coinReward (f : (Fin 1 → Bool) → ℝ) :
    (∫ ω, f ω ∂finFairCoinMeasure 1) =
      (1 / 2 : ℝ) * f (fun _ ↦ true) + (1 / 2 : ℝ) * f (fun _ ↦ false) := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
    (fun ω ↦ (finFairCoinMeasure 1).real {ω} • f ω) (fun b ↦ (1 / 2 : ℝ) * f (fun _ ↦ b))
    (fun ω ↦ by simp only [finFairCoinMeasure_singleton, pow_one, smul_eq_mul,
      Equiv.funUnique_apply]; congr 2; ext i; fin_cases i; rfl)]; simp

private lemma integral_finTwo_coinReward (f : (Fin 2 → Bool) → ℝ) :
    (∫ ω, f ω ∂finFairCoinMeasure 2) =
      (1 / 4 : ℝ) *
        (f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false]) := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_equiv (finTwoArrowEquiv Bool)
    (fun ω ↦ (finFairCoinMeasure 2).real {ω} • f ω)
    (fun p : Bool × Bool ↦ (1 / 4 : ℝ) * f ![p.1, p.2]) (fun ω ↦ by
      simp only [finFairCoinMeasure_singleton, smul_eq_mul, finTwoArrowEquiv_apply]
      rw [show (![((piFinTwoEquiv fun _ ↦ Bool).toFun ω).1,
        ((piFinTwoEquiv fun _ ↦ Bool).toFun ω).2] : Fin 2 → Bool) = ω by
        ext i; fin_cases i <;> rfl]; norm_num)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring

private lemma coinReward_witness_of_eval {m : ℕ} {v : ℝ} (hv : 0 < v)
    (hmax : (∫ ω, finMax (coinReward m) m ω ∂finFairCoinMeasure m) = v)
    (hsnell : (∫ ω, snellEnvelope (coinReward m) (iidNaturalFiltration (coinReward m))
      (finFairCoinMeasure m) (m - 1) 0 ω ∂finFairCoinMeasure m) = v) :
    ∃ (P : Measure (Fin m → Bool)) (X : ℕ → (Fin m → Bool) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ j < m, ∀ ω, 0 ≤ X j ω) ∧ (∀ j < m, Measurable (X j)) ∧
      (∀ j < m, Integrable (X j) P) ∧ iIndepFun X P ∧
      (∀ j < m, IdentDistrib (X j) (X 0) P P) ∧
      (∫ ω, finMax X m ω ∂P) = v ∧
      (∫ ω, snellEnvelope X (iidNaturalFiltration X) P (m - 1) 0 ω ∂P) = v ∧
      (∫ ω, stoppedValue X (firstOptimalStoppingTime X (iidNaturalFiltration X) P (m - 1) 0)
        ω ∂P) = v ∧
      iidProphetRatio * (∫ ω, finMax X m ω ∂P) <
        ∫ ω, snellEnvelope X (iidNaturalFiltration X) P (m - 1) 0 ω ∂P := by
  refine ⟨finFairCoinMeasure m, coinReward m, inferInstance,
    fun j _ ω ↦ by unfold coinReward boolReward; split_ifs <;> norm_num,
    fun j _ ↦ measurable_coinReward m j, fun _ _ ↦ Integrable.of_finite,
    iIndepFun_coinReward m, fun _ hj ↦ identDistrib_coinReward hj, hmax, hsnell, ?_, ?_⟩
  · rw [← integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime (Nat.zero_le _)
      (fun k hk ↦ stronglyMeasurable_iidNaturalFiltration_of_le (N := m - 1)
        (fun j _ ↦ measurable_coinReward m j) hk) (fun _ _ ↦ Integrable.of_finite)]
    exact hsnell
  · rw [hmax, hsnell]; exact mul_lt_of_lt_one_left hv iidProphetRatio_lt_one

/-- Explicit one-step Bernoulli witness on `Fin 1 → Bool`: verifies all hypotheses of
`ProbabilityTheory.iid_prophet_inequality` for `n = 1` with expected maximum reward, Snell
envelope, and optimal stopped reward all equal to `1 > 149 / 200`. -/
theorem exists_iid_prophet_witness_fin_one :
    ∃ (P : Measure (Fin 1 → Bool)) (X : ℕ → (Fin 1 → Bool) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ j < 1, ∀ ω, 0 ≤ X j ω) ∧ (∀ j < 1, Measurable (X j)) ∧
      (∀ j < 1, Integrable (X j) P) ∧ iIndepFun X P ∧
      (∀ j < 1, IdentDistrib (X j) (X 0) P P) ∧
      (∫ ω, finMax X 1 ω ∂P) = 1 ∧
      (∫ ω, snellEnvelope X (iidNaturalFiltration X) P 0 0 ω ∂P) = 1 ∧
      (∫ ω, stoppedValue X (firstOptimalStoppingTime X (iidNaturalFiltration X) P 0 0) ω ∂P) = 1 ∧
      iidProphetRatio * (∫ ω, finMax X 1 ω ∂P) <
        ∫ ω, snellEnvelope X (iidNaturalFiltration X) P 0 0 ω ∂P := by
  refine coinReward_witness_of_eval zero_lt_one ?_ ?_
  · rw [integral_finOne_coinReward]; norm_num [coinReward, boolReward]
  · rw [funext (snellEnvelope_self (coinReward 1) (iidNaturalFiltration (coinReward 1))
      (finFairCoinMeasure 1) 0), integral_finOne_coinReward]; norm_num [coinReward, boolReward]

/-- Explicit two-step Bernoulli product witness on `Fin 2 → Bool`: verifies all hypotheses of
`ProbabilityTheory.iid_prophet_inequality` for `n = 2` with expected finite-horizon maximum
`3 / 2`, expected Snell envelope and optimal stopped reward both equal to `3 / 2`, and
`(149 / 200) * (3 / 2) < 3 / 2`. -/
theorem exists_iid_prophet_witness_fin_two :
    ∃ (P : Measure (Fin 2 → Bool)) (X : ℕ → (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ j < 2, ∀ ω, 0 ≤ X j ω) ∧ (∀ j < 2, Measurable (X j)) ∧
      (∀ j < 2, Integrable (X j) P) ∧ iIndepFun X P ∧
      (∀ j < 2, IdentDistrib (X j) (X 0) P P) ∧
      (∫ ω, finMax X 2 ω ∂P) = 3 / 2 ∧
      (∫ ω, snellEnvelope X (iidNaturalFiltration X) P 1 0 ω ∂P) = 3 / 2 ∧
      (∫ ω, stoppedValue X (firstOptimalStoppingTime X (iidNaturalFiltration X) P 1 0) ω ∂P) =
        3 / 2 ∧
      iidProphetRatio * (∫ ω, finMax X 2 ω ∂P) <
        ∫ ω, snellEnvelope X (iidNaturalFiltration X) P 1 0 ω ∂P := by
  let P := finFairCoinMeasure 2; let X := coinReward 2
  have hF0 : iidNaturalFiltration X 0 = MeasurableSpace.comap (X 0) inferInstance := by
    rw [iidNaturalFiltration_eq_iSup fun j _ ↦ measurable_coinReward 2 j]
    exact le_antisymm (iSup₂_le fun j hj ↦ by obtain rfl := Nat.eq_zero_of_le_zero hj; exact le_rfl)
      (le_iSup₂_of_le 0 le_rfl le_rfl)
  have hce := condExp_indep_eq
    (m₁ := MeasurableSpace.comap (X 1) inferInstance) (m₂ := iidNaturalFiltration X 0)
    (measurable_coinReward 2 1).comap_le ((iidNaturalFiltration X).le' 0)
    (by
      let : MeasurableSpace (Fin 2 → Bool) := MeasurableSpace.comap (X 1) inferInstance
      exact (Measurable.of_comap_le le_rfl).stronglyMeasurable)
    (by rw [hF0]; exact (iIndepFun_coinReward 2).indepFun (by norm_num : (1 : ℕ) ≠ 0))
  refine coinReward_witness_of_eval (by norm_num) ?_ ?_
  · rw [integral_finTwo_coinReward]
    simp only [X, finMax_succ X zero_lt_one, finMax_one, coinReward, boolReward]; norm_num
  · have hae : snellEnvelope X (iidNaturalFiltration X) P 1 0 =ᵐ[P] fun ω ↦ max (X 0 ω) 1 := by
      filter_upwards [hce] with ω hω
      rw [snellEnvelope_of_lt X (iidNaturalFiltration X) P zero_lt_one ω, zero_add,
        funext (snellEnvelope_self X (iidNaturalFiltration X) P 1), hω,
        show (∫ ω, X 1 ω ∂P) = 1 by
          rw [integral_finTwo_coinReward]; norm_num [X, coinReward, boolReward]]
    rw [integral_congr_ae hae, integral_finTwo_coinReward]; norm_num [X, coinReward, boolReward]

end Witnesses

end ProbabilityTheory
