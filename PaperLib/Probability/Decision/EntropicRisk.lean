module

public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Entropic Value-at-Risk, Radon–Nikodym CVaR Duality, and KL Chain Inequalities

This module develops Radon–Nikodym density ambiguity budgets (`ProbabilityTheory.rnRiskBudget`,
`ProbabilityTheory.finRnAmbiguitySet`), the Radon–Nikodym dual representation of Expected Shortfall
and discrete $\mathrm{CVaR}$, single-stage robust $\mathrm{CVaR}$ equivalence under Radon–Nikodym
ambiguity, Kullback–Leibler ambiguity budgets (`ProbabilityTheory.klRiskBudget`,
`ProbabilityTheory.finKlAmbiguitySet`), Entropic Value-at-Risk
(`ProbabilityTheory.entropicValueAtRisk`, `ProbabilityTheory.finEVaR`) and its Ahmadi–Javid /
Donsker–Varadhan relative-entropy dual representation, coherence and
$\mathrm{CVaR} \le \mathrm{EVaR}$ comparison, the relative-entropy chain inequality under bounded
Radon–Nikodym derivatives (`ProbabilityTheory.finKlDiv_le_of_rn_le`), and `Fin 2` witnesses.

## Main declarations

* `ProbabilityTheory.rnRiskBudget`, `ProbabilityTheory.finRnAmbiguitySet`,
  `ProbabilityTheory.isGreatest_integral_rnRiskBudget`,
  `ProbabilityTheory.rvExpectedShortfall_eq_sSup_rnRiskBudget`,
  `ProbabilityTheory.isGreatest_sum_mul_finRnAmbiguitySet`,
  `ProbabilityTheory.finCVaR_eq_sSup_finRnAmbiguitySet`,
  `ProbabilityTheory.sSup_rnRiskBudget_rvExpectedShortfall_eq`,
  `ProbabilityTheory.isGreatest_finRnAmbiguitySet_finCVaR`,
  `ProbabilityTheory.sSup_finRnAmbiguitySet_finCVaR_eq`.
* `ProbabilityTheory.klRiskBudget`, `ProbabilityTheory.finKlDiv`,
  `ProbabilityTheory.finKlAmbiguitySet`, `ProbabilityTheory.entropicValueAtRisk`,
  `ProbabilityTheory.finEVaR`, `ProbabilityTheory.bcfEntropicValueAtRisk`,
  `ProbabilityTheory.entropicValueAtRisk_eq_sSup_klRiskBudget`,
  `ProbabilityTheory.finEVaR_eq_sSup_finKlAmbiguitySet`,
  `ProbabilityTheory.isCoherentRiskMeasure_bcfEntropicValueAtRisk`,
  `ProbabilityTheory.rvExpectedShortfall_le_entropicValueAtRisk`,
  `ProbabilityTheory.finKlDiv_le_of_rn_le`, `ProbabilityTheory.finCVaR_lt_finEVaR_fin2`,
  `ProbabilityTheory.exists_finKlDiv_gt_neg_log_add_inv_mul`.

## References

* Xinyi Ni, Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with Conditional
  Value-at-Risk*, arXiv:2405.01718 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set InformationTheory
open scoped ENNReal NNReal BoundedContinuousFunction BigOperators Topology

namespace ProbabilityTheory

/-! ### Finite PMF measure helpers -/

private lemma pmf_toMeasure_ac_of_zero {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hqp : ∀ ω, p ω = 0 → q ω = 0) : hq.toPMF.toMeasure ≪ hp.toPMF.toMeasure := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [PMF.toMeasure_apply_fintype] at hs ⊢
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  by_cases hω : ω ∈ s
  · have hle_sum : hp.toPMF ω ≤ ∑ ω' : Ω, s.indicator hp.toPMF ω' := by
      simpa [hω] using Finset.single_le_sum (f := fun ω' : Ω ↦ s.indicator hp.toPMF ω')
        (fun _ _ ↦ bot_le) (Finset.mem_univ ω)
    have hP0 : hp.toPMF ω = 0 := le_antisymm (hle_sum.trans_eq hs) bot_le
    have hp0 : p ω = 0 := by
      have h1 : (hp.toPMF ω).toReal = 0 := by simp [hP0]
      rwa [hp.toReal_toPMF_apply] at h1
    simp [hω, hqp ω hp0]
  · simp [hω]

private lemma integral_pmf_toMeasure_mul {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {q : Ω → ℝ} (hq : IsProbDist q) (Z : Ω → ℝ) :
    ∫ ω, Z ω ∂hq.toPMF.toMeasure = ∑ ω, q ω * Z ω := by
  let _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    rw [MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
      hq.toReal_toPMF_apply, smul_eq_mul]

private lemma isProbDist_of_measure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] :
    IsProbDist (fun ω ↦ (Q {ω}).toReal) :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, by
    rw [← ENNReal.toReal_sum (fun ω _ ↦ measure_ne_top Q {ω}), sum_measure_singleton,
      Finset.coe_univ, measure_univ, ENNReal.toReal_one]⟩

private lemma measure_eq_pmf_toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] :
    (isProbDist_of_measure Q).toPMF.toMeasure = Q :=
  Measure.ext_of_singleton fun ω ↦ by
    rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
      (isProbDist_of_measure Q).toPMF_apply, ENNReal.ofReal_toReal (measure_ne_top Q {ω})]

private lemma rnDeriv_toReal_eq_div {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {ω : Ω} (hp_pos : 0 < p ω) :
    (hq.toPMF.toMeasure.rnDeriv hp.toPMF.toMeasure ω).toReal = q ω / p ω := by
  have hPne : hp.toPMF.toMeasure {ω} ≠ 0 := by
    rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω), hp.toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [Measure.rnDeriv_eq_measure_singleton_div hPne (measure_ne_top _ _), ENNReal.toReal_div,
    PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
    PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
    hq.toReal_toPMF_apply, hp.toReal_toPMF_apply]

private lemma bdd_fintype {Ω : Type*} [Finite Ω] [Nonempty Ω] (Z : Ω → ℝ) :
    ∃ M, ∀ ω, |Z ω| ≤ M := by
  let _ := Fintype.ofFinite Ω
  exact ⟨Finset.univ.sup' Finset.univ_nonempty (fun ω ↦ |Z ω|),
    fun ω ↦ Finset.le_sup' (fun ω' ↦ |Z ω'|) (Finset.mem_univ ω)⟩

private lemma image_fin_eq_image_measure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (S_fin : Set (Ω → ℝ)) (S_meas : Set (Measure Ω))
    (h1 : ∀ q ∈ S_fin, ∃ hq : IsProbDist q, hq.toPMF.toMeasure ∈ S_meas)
    (h2 : ∀ Q ∈ S_meas, ∃ q ∈ S_fin, ∃ hq : IsProbDist q, hq.toPMF.toMeasure = Q)
    (F_fin : (Ω → ℝ) → ℝ) (F_meas : Measure Ω → ℝ)
    (hF : ∀ (q : Ω → ℝ) (hq : IsProbDist q), F_fin q = F_meas hq.toPMF.toMeasure) :
    F_fin '' S_fin = F_meas '' S_meas := by
  ext y; simp only [Set.mem_image]
  exact ⟨by rintro ⟨q, hq_mem, rfl⟩; obtain ⟨hq, hQ⟩ := h1 q hq_mem; exact ⟨_, hQ, (hF q hq).symm⟩,
    by rintro ⟨Q, hQ, rfl⟩; obtain ⟨q, hq_mem, hq, rfl⟩ := h2 Q hQ; exact ⟨q, hq_mem, hF q hq⟩⟩

/-! ### Radon–Nikodym ambiguity budgets and CVaR dual representation -/

section RnRiskBudgetAndCVaRDuality

/-- Radon–Nikodym density ambiguity budget `rnRiskBudget P K`: probability measures `Q ≪ P`
with `P`-almost everywhere Radon–Nikodym derivative `(Q.rnDeriv P ω).toReal ≤ K`. -/
def rnRiskBudget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (K : ℝ) : Set (Measure Ω) :=
  {Q : Measure Ω | IsProbabilityMeasure Q ∧ Q ≪ P ∧ ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal ≤ K}

/-- Unfolding formula for `ProbabilityTheory.rnRiskBudget`. -/
lemma rnRiskBudget_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (K : ℝ) :
    rnRiskBudget P K =
      {Q : Measure Ω | IsProbabilityMeasure Q ∧ Q ≪ P ∧ ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal ≤ K} := rfl

/-- Membership characterization for `ProbabilityTheory.rnRiskBudget`. -/
@[simp, grind =] lemma mem_rnRiskBudget_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℝ} {Q : Measure Ω} : Q ∈ rnRiskBudget P K ↔
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal ≤ K := Iff.rfl

/-- Every probability measure `P` belongs to `rnRiskBudget P K` whenever `1 ≤ K`. -/
lemma self_mem_rnRiskBudget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K : ℝ} (hK : 1 ≤ K) : P ∈ rnRiskBudget P K :=
  ⟨inferInstance, Measure.AbsolutelyContinuous.rfl, P.rnDeriv_self.mono fun _ hω ↦ by simp [hω, hK]⟩

/-- Monotonicity of `ProbabilityTheory.rnRiskBudget` in `K`. -/
lemma rnRiskBudget_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K₁ K₂ : ℝ}
    (hK : K₁ ≤ K₂) : rnRiskBudget P K₁ ⊆ rnRiskBudget P K₂ :=
  fun _ ⟨hprob, hac, hae⟩ ↦ ⟨hprob, hac, hae.mono fun _ h ↦ h.trans hK⟩

/-- At `K = 1`, `rnRiskBudget P 1` collapses to `{P}` for any probability measure `P`. -/
lemma rnRiskBudget_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : rnRiskBudget P 1 = {P} := by
  ext Q
  refine ⟨fun ⟨_, hQP, hle⟩ ↦ ?_, fun h ↦ by rw [h]; exact self_mem_rnRiskBudget P le_rfl⟩
  have hint : Integrable (fun ω ↦ (Q.rnDeriv P ω).toReal) P := Measure.integrable_toReal_rnDeriv
  have hsum : ∫ ω, (Q.rnDeriv P ω).toReal ∂P = 1 := by
    simpa using integral_toReal_rnDeriv_mul (μ := Q) (ν := P) (f := fun _ ↦ (1 : ℝ)) hQP
  have hdiff_zero : ∫ ω, (1 - (Q.rnDeriv P ω).toReal) ∂P = 0 := by
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, smul_eq_mul,
      mul_one, hsum, sub_self]
  have hae_one : ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal = 1 :=
    ((integral_eq_zero_iff_of_nonneg_ae (hle.mono fun _ h ↦ sub_nonneg.mpr h)
      ((integrable_const 1).sub hint)).mp hdiff_zero).mono fun ω hω ↦
        by linarith [show 1 - (Q.rnDeriv P ω).toReal = 0 from hω]
  refine (Measure.rnDeriv_eq_one_iff_eq hQP).mp ?_
  filter_upwards [hae_one, Q.rnDeriv_lt_top P] with ω h1 htop
  change Q.rnDeriv P ω = (1 : ℝ≥0∞)
  rw [← ENNReal.ofReal_toReal htop.ne, h1, ENNReal.ofReal_one]

/-- Finite-state Radon–Nikodym ambiguity set `finRnAmbiguitySet p K`. -/
def finRnAmbiguitySet {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (K : ℝ) : Set (Ω → ℝ) :=
  {q : Ω → ℝ | IsProbDist q ∧ ∀ ω, q ω ≤ K * p ω}

/-- Unfolding formula for `ProbabilityTheory.finRnAmbiguitySet`. -/
lemma finRnAmbiguitySet_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (K : ℝ) :
    finRnAmbiguitySet p K = {q : Ω → ℝ | IsProbDist q ∧ ∀ ω, q ω ≤ K * p ω} := rfl

/-- Membership characterization for `ProbabilityTheory.finRnAmbiguitySet`. -/
@[simp, grind =] lemma mem_finRnAmbiguitySet_iff {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {K : ℝ}
    {q : Ω → ℝ} : q ∈ finRnAmbiguitySet p K ↔ IsProbDist q ∧ ∀ ω, q ω ≤ K * p ω := Iff.rfl

/-- Every probability distribution `p` belongs to `finRnAmbiguitySet p K` whenever `1 ≤ K`. -/
lemma self_mem_finRnAmbiguitySet {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {K : ℝ} (hK : 1 ≤ K) : p ∈ finRnAmbiguitySet p K :=
  ⟨hp, fun ω ↦ le_mul_of_one_le_left (hp.nonneg ω) hK⟩

/-- Monotonicity of `ProbabilityTheory.finRnAmbiguitySet` in `K`. -/
lemma finRnAmbiguitySet_mono {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) : finRnAmbiguitySet p K₁ ⊆ finRnAmbiguitySet p K₂ :=
  fun _ ⟨hq, hle⟩ ↦ ⟨hq, fun ω ↦ (hle ω).trans (mul_le_mul_of_nonneg_right hK (hp.nonneg ω))⟩

/-- `finRnAmbiguitySet p K` is convex in `Ω → ℝ`. -/
theorem convex_finRnAmbiguitySet {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (K : ℝ) :
    Convex ℝ (finRnAmbiguitySet p K) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨⟨fun ω ↦ add_nonneg (mul_nonneg ha (hq₁.1.nonneg ω)) (mul_nonneg hb (hq₂.1.nonneg ω)),
      ?_⟩, fun ω ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq₁.1.sum_eq_one, hq₂.1.sum_eq_one, mul_one]; exact hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * q₁ ω + b * q₂ ω ≤ a * (K * p ω) + b * (K * p ω) :=
          add_le_add (mul_le_mul_of_nonneg_left (hq₁.2 ω) ha)
            (mul_le_mul_of_nonneg_left (hq₂.2 ω) hb)
      _ = K * p ω := by rw [← add_mul, hab, one_mul]

/-- At `K = 1`, `finRnAmbiguitySet p 1` collapses to `{p}` for any probability distribution `p`. -/
lemma finRnAmbiguitySet_one {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p) :
    finRnAmbiguitySet p 1 = {p} := by
  ext q
  refine ⟨fun ⟨hq, hle⟩ ↦ ?_, fun h ↦ by rw [h]; exact ⟨hp, fun ω ↦ by rw [one_mul]⟩⟩
  ext ω
  have hle' : ∀ ω', q ω' ≤ p ω' := fun ω' ↦ by simpa using hle ω'
  have hsum : ∑ ω' : Ω, (p ω' - q ω') = 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ ↦ sub_nonneg.mpr (hle' ω'))).mp hsum
    ω (Finset.mem_univ ω)
  linarith

private lemma integrable_max_sub_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M)
    (v : ℝ) : Integrable (fun ω ↦ max (Z ω - v) 0) P := by
  by_cases hne : Nonempty Ω
  · obtain ⟨ω₀⟩ := hne; rcases hZ_bdd with ⟨M, hZM⟩
    refine .of_bound (by fun_prop) (M + |v|) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self (Z ω), hZM ω, neg_le_abs v])
      (add_nonneg ((abs_nonneg _).trans (hZM ω₀)) (abs_nonneg v))
  · rw [not_nonempty_iff] at hne; exact Integrable.of_finite

private lemma rvExpectedShortfall_eq_vaR_add_excess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable Z P) :
    rvExpectedShortfall P (1 - α) Z = valueAtRisk (P.map Z) (1 - α) +
      α⁻¹ * ∫ ω, max (Z ω - valueAtRisk (P.map Z) (1 - α)) 0 ∂P := by
  have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  let _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  have hru := rockafellarUryasevObj_valueAtRisk
    ((integrable_map_measure aestronglyMeasurable_id hZ_meas.aemeasurable).mpr hZ_int) hβ
  rw [rockafellarUryasevObj_apply, integral_map hZ_meas.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), ← rvExpectedShortfall_apply,
    show (1 - (1 - α))⁻¹ = α⁻¹ by ring_nf] at hru
  exact hru.symm

private lemma integral_rnRiskBudget_le {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M)
    (hQ : Q ∈ rnRiskBudget P α⁻¹) : ∫ ω, Z ω ∂Q ≤ rvExpectedShortfall P (1 - α) Z := by
  obtain ⟨_, hQP, hrn⟩ := hQ; set v : ℝ := valueAtRisk (P.map Z) (1 - α)
  have hZ_intP := (integrable_exp_mul_of_measurable_of_bdd P 1 hZ_meas hZ_bdd).1
  have hrn_int : Integrable (fun ω ↦ (Q.rnDeriv P ω).toReal) P :=
    Measure.integrable_toReal_rnDeriv
  have hrnZ_int : Integrable (fun ω ↦ (Q.rnDeriv P ω).toReal * Z ω) P :=
    (integrable_toReal_rnDeriv_mul_iff hQP).2
      (integrable_exp_mul_of_measurable_of_bdd Q 1 hZ_meas hZ_bdd).1
  have hmax_int := integrable_max_sub_const P hZ_meas hZ_bdd v
  have hrn_sum : ∫ ω, (Q.rnDeriv P ω).toReal ∂P = 1 := by
    simpa using integral_toReal_rnDeriv_mul (μ := Q) (ν := P) (f := fun _ ↦ (1 : ℝ)) hQP
  have hpt : ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal * Z ω ≤
      (Q.rnDeriv P ω).toReal * v + α⁻¹ * max (Z ω - v) 0 := by
    filter_upwards [hrn] with ω hω
    rcases le_or_gt (Z ω) v with hZv | hZv
    · have h1 := mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := Q.rnDeriv P ω))
        (sub_nonpos.mpr hZv)
      have h2 := mul_nonneg (inv_nonneg.mpr hα.1.le) (le_max_right (Z ω - v) 0)
      linarith
    · have h1 := mul_le_mul_of_nonneg_right hω (sub_pos.mpr hZv).le
      rw [max_eq_left (sub_pos.mpr hZv).le]; linarith
  have hadd :
      ∫ ω, ((Q.rnDeriv P ω).toReal * v + α⁻¹ * max (Z ω - v) 0) ∂P =
        (∫ ω, (Q.rnDeriv P ω).toReal ∂P) * v + α⁻¹ * ∫ ω, max (Z ω - v) 0 ∂P := by
    rw [integral_add (hrn_int.mul_const v) (hmax_int.const_mul α⁻¹), integral_mul_const,
      integral_const_mul]
  have hint_le := (integral_mono_ae hrnZ_int ((hrn_int.mul_const v).add (hmax_int.const_mul α⁻¹))
    hpt).trans_eq hadd
  rw [integral_toReal_rnDeriv_mul hQP, hrn_sum, one_mul] at hint_le
  linarith [rvExpectedShortfall_eq_vaR_add_excess P hα hZ_meas hZ_intP]

private lemma rnRiskBudget_withDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω)
    {K : ℝ} (hg_le : ∀ ω, g ω ≤ K) (hg_int : Integrable g P) (hg_sum : ∫ ω, g ω ∂P = 1) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (g ω)) ∈ rnRiskBudget P K :=
  ⟨⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn), hg_sum,
      ENNReal.ofReal_one]⟩,
    withDensity_absolutelyContinuous P _,
    (Measure.rnDeriv_withDensity P hg_meas.ennreal_ofReal).mono fun ω hω ↦ by
      rw [hω, ENNReal.toReal_ofReal (hg_nn ω)]; exact hg_le ω⟩

private lemma exists_rnRiskBudget_eq_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    ∃ Q ∈ rnRiskBudget P α⁻¹, ∫ ω, Z ω ∂Q = rvExpectedShortfall P (1 - α) Z := by
  have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  let _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  set v : ℝ := valueAtRisk (P.map Z) (1 - α)
  have hv : v = (P.map Z).quantile (1 - α) := valueAtRisk_apply (P.map Z) (1 - α)
  set A : Set Ω := {ω | Z ω < v}; set B : Set Ω := {ω | Z ω = v}; set C : Set Ω := {ω | v < Z ω}
  have hB_meas : MeasurableSet B := hZ_meas (measurableSet_singleton v)
  have hC_meas : MeasurableSet C := hZ_meas measurableSet_Ioi
  have hAB_eq : A ∪ B = {ω | Z ω ≤ v} := by ext ω; simp [A, B, le_iff_lt_or_eq]
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.ne h2
  have hpA_le : P.real A ≤ 1 - α := by
    rw [measureReal_def, show A = Z ⁻¹' Set.Iio v from rfl,
      ← Measure.map_apply_of_aemeasurable hZ_meas.aemeasurable measurableSet_Iio, hv]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iio_subset_Iio
      (Measure.quantile_le_upperQuantile (P.map Z) hβ.1 hβ.2)))).trans
      (Measure.measureReal_Iio_upperQuantile_le (P.map Z) hβ.1)
  have hpAB_ge : 1 - α ≤ P.real A + P.real B := by
    rw [← measureReal_union hAB_disj hB_meas, measureReal_def,
      show A ∪ B = Z ⁻¹' Set.Iic v by rw [hAB_eq]; rfl,
      ← Measure.map_apply_of_aemeasurable hZ_meas.aemeasurable measurableSet_Iic,
      ← measureReal_def, ← cdf_eq_real, hv]
    exact Measure.le_cdf_quantile (P.map Z) hβ.2
  have hpABC_sum : P.real A + P.real B + P.real C = 1 := by
    have hABC_eq : (A ∪ B) ∪ C = Set.univ := by
      ext ω; simp only [A, B, C, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases lt_trichotomy (Z ω) v with h | h | h <;> simp [h]
    have hABC_disj : Disjoint (A ∪ B) C := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [hAB_eq] at h1; change Z _ ≤ v at h1; change v < Z _ at h2; exact not_lt_of_ge h1 h2
    rw [← measureReal_union hAB_disj hB_meas, ← measureReal_union hABC_disj hC_meas,
      hABC_eq, probReal_univ]
  set θ : ℝ := if P.real B = 0 then 0 else (α - P.real C) / P.real B
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]; split_ifs <;> [exact le_rfl; exact div_nonneg (by linarith) measureReal_nonneg]
  have hθ_le : θ ≤ 1 := by
    dsimp only [θ]; split_ifs with hBz
    · exact zero_le_one
    · rw [div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hBz))]; linarith
  have hθ_sum : θ * P.real B + P.real C = α := by
    dsimp only [θ]; split_ifs with hBz <;> [linarith; (rw [div_mul_cancel₀ _ hBz]; ring)]
  set g : Ω → ℝ := fun ω ↦ if Z ω < v then 0 else if Z ω = v then α⁻¹ * θ else α⁻¹
  have hg_meas : Measurable g := Measurable.ite (hZ_meas measurableSet_Iio) measurable_const
    (Measurable.ite hB_meas measurable_const measurable_const)
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ by
    dsimp only [g]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr hα.1.le) hθ_nn
    · exact inv_nonneg.mpr hα.1.le
  have hg_le : ∀ ω, g ω ≤ α⁻¹ := fun ω ↦ by
    dsimp only [g]; split_ifs
    · exact inv_nonneg.mpr hα.1.le
    · exact mul_le_of_le_one_right (inv_nonneg.mpr hα.1.le) hθ_le
    · exact le_rfl
  have hg_ind : g = B.indicator (fun _ ↦ α⁻¹ * θ) + C.indicator (fun _ ↦ α⁻¹) := by
    ext ω; simp only [g, Pi.add_apply, Set.indicator_apply]
    rcases lt_trichotomy (Z ω) v with h1 | h2 | h3
    · simp [h1, show ω ∉ B from h1.ne, show ω ∉ C from h1.asymm]
    · simp [h2, show ω ∈ B from h2, show ω ∉ C from fun h ↦ h.ne' h2]
    · simp [h3.not_gt, h3.ne', show ω ∉ B from h3.ne', show ω ∈ C from h3]
  have hg_int : Integrable g P := .of_bound hg_meas.aestronglyMeasurable α⁻¹
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn ω)]; exact hg_le ω)
  have hg_sum : ∫ ω, g ω ∂P = 1 := by
    have hadd_ind : ∫ ω, (B.indicator (fun _ ↦ α⁻¹ * θ) ω + C.indicator (fun _ ↦ α⁻¹) ω) ∂P =
        P.real B * (α⁻¹ * θ) + P.real C * α⁻¹ := by
      rw [integral_add ((integrable_const (α⁻¹ * θ)).indicator hB_meas)
        ((integrable_const α⁻¹).indicator hC_meas), integral_indicator_const _ hB_meas,
        integral_indicator_const _ hC_meas, smul_eq_mul, smul_eq_mul]
    rw [hg_ind]
    change ∫ ω, (B.indicator (fun _ ↦ α⁻¹ * θ) ω + C.indicator (fun _ ↦ α⁻¹) ω) ∂P = 1
    rw [hadd_ind, show P.real B * (α⁻¹ * θ) + P.real C * α⁻¹ =
      α⁻¹ * (θ * P.real B + P.real C) by ring, hθ_sum, inv_mul_cancel₀ hα.1.ne']
  set Q : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))
  have hQ_mem := rnRiskBudget_withDensity P hg_meas hg_nn hg_le hg_int hg_sum
  refine ⟨Q, hQ_mem, ?_⟩; rcases hZ_bdd with ⟨M, hZM⟩
  have hpt_eq : ∀ ω, g ω * Z ω = g ω * v + α⁻¹ * max (Z ω - v) 0 := fun ω ↦ by
    dsimp only [g]; rcases lt_trichotomy (Z ω) v with h1 | h2 | h3
    · simp [h1, max_eq_right (sub_nonpos.mpr h1.le)]
    · simp [h2]
    · simp only [h3.not_gt, ite_false, h3.ne', max_eq_left (sub_nonneg.mpr h3.le)]; ring
  have hQ_eq_gZ : ∫ ω, Z ω ∂Q = ∫ ω, g ω * Z ω ∂P := by
    rw [← integral_toReal_rnDeriv_mul hQ_mem.2.1]
    exact integral_congr_ae ((Measure.rnDeriv_withDensity P hg_meas.ennreal_ofReal).mono
      fun ω hω ↦ by dsimp only; rw [hω, ENNReal.toReal_ofReal (hg_nn ω)])
  have hadd : ∫ ω, (g ω * v + α⁻¹ * max (Z ω - v) 0) ∂P =
      (∫ ω, g ω ∂P) * v + α⁻¹ * ∫ ω, max (Z ω - v) 0 ∂P := by
    rw [integral_add (hg_int.mul_const v)
      ((integrable_max_sub_const P hZ_meas ⟨M, hZM⟩ v).const_mul α⁻¹),
      integral_mul_const, integral_const_mul]
  rw [hQ_eq_gZ, integral_congr_ae (ae_of_all _ hpt_eq), hadd, hg_sum, one_mul]
  exact (rvExpectedShortfall_eq_vaR_add_excess P hα hZ_meas
    (integrable_exp_mul_of_measurable_of_bdd P 1 hZ_meas ⟨M, hZM⟩).1).symm

/-- **Radon–Nikodym dual representation of Expected Shortfall (`IsGreatest` form)**. -/
theorem isGreatest_integral_rnRiskBudget {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    IsGreatest ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' rnRiskBudget P α⁻¹)
      (rvExpectedShortfall P (1 - α) Z) :=
  ⟨by obtain ⟨Q, hQ, hval⟩ := exists_rnRiskBudget_eq_rvExpectedShortfall (P := P) hα hZ_meas hZ_bdd
      exact ⟨Q, hQ, hval⟩,
    by rintro _ ⟨Q, hQ, rfl⟩; exact integral_rnRiskBudget_le hα hZ_meas hZ_bdd hQ⟩

/-- **Radon–Nikodym dual representation of Expected Shortfall (`sSup` form)**. -/
theorem rvExpectedShortfall_eq_sSup_rnRiskBudget {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    rvExpectedShortfall P (1 - α) Z =
      sSup ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' rnRiskBudget P α⁻¹) :=
  (isGreatest_integral_rnRiskBudget hα hZ_meas hZ_bdd).csSup_eq.symm

/-- Endpoint case `α = 1` of the Radon–Nikodym dual representation. -/
theorem integral_eq_sSup_rnRiskBudget_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) :
    ∫ ω, Z ω ∂P = sSup ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' rnRiskBudget P 1) := by
  rw [rnRiskBudget_one, Set.image_singleton, csSup_singleton]

private lemma mem_rnRiskBudget_toPMF_toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (K : ℝ) (hle : ∀ ω, q ω ≤ K * p ω) :
    hq.toPMF.toMeasure ∈ rnRiskBudget hp.toPMF.toMeasure K := by
  classical
  set P := hp.toPMF.toMeasure; set Q := hq.toPMF.toMeasure
  refine ⟨PMF.toMeasure.isProbabilityMeasure hq.toPMF, pmf_toMeasure_ac_of_zero hp hq fun ω hp0 ↦
    le_antisymm ((hle ω).trans_eq (by rw [hp0, mul_zero])) (hq.nonneg ω), ?_⟩
  rw [ae_iff, PMF.toMeasure_apply_fintype]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  rw [Set.indicator_apply]; split_ifs with hmem
  · simp only [Set.mem_ofPred_eq, not_le] at hmem
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      exact absurd (by rw [rnDeriv_toReal_eq_div hp hq hp_pos, div_le_iff₀ hp_pos]; exact hle ω)
        hmem.not_ge
  · rfl

private lemma exists_finRnAmbiguitySet_of_mem_rnRiskBudget {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {K : ℝ} {Q : Measure Ω} (hQ : Q ∈ rnRiskBudget hp.toPMF.toMeasure K) :
    ∃ q ∈ finRnAmbiguitySet p K, ∃ hq : IsProbDist q, hq.toPMF.toMeasure = Q := by
  classical
  obtain ⟨hQ_prob, hQP, hrn⟩ := hQ; set P := hp.toPMF.toMeasure
  let q : Ω → ℝ := fun ω ↦ (Q {ω}).toReal
  have hq : IsProbDist q := isProbDist_of_measure Q
  have hmeasure_eq : hq.toPMF.toMeasure = Q := measure_eq_pmf_toMeasure Q
  refine ⟨q, ⟨hq, fun ω ↦ ?_⟩, hq, hmeasure_eq⟩
  by_cases hp0 : p ω = 0
  · have hP0 : P {ω} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω)]; simp [hp0]
    simp [q, hQP hP0, hp0]
  · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
    have hPne : P {ω} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω), hp.toPMF_apply]
      exact (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hrn_ω : (Q.rnDeriv P ω).toReal ≤ K := by
      by_contra! hgt
      exact hPne (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr
        (by simpa using hgt))).trans_eq (ae_iff.mp hrn)) bot_le)
    have hrn_eq : (Q.rnDeriv P ω).toReal = q ω / p ω := by
      simpa [hmeasure_eq] using rnDeriv_toReal_eq_div hp hq hp_pos
    rwa [hrn_eq, div_le_iff₀ hp_pos] at hrn_ω

/-- **Radon–Nikodym dual representation of discrete CVaR (`IsGreatest` form)**. -/
theorem isGreatest_sum_mul_finRnAmbiguitySet {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    IsGreatest ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finRnAmbiguitySet p α⁻¹)
      (finCVaR p (1 - α) Z) := by
  let mΩ : MeasurableSpace Ω := ⊤; have hmsc : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  let _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  have himg := image_fin_eq_image_measure (finRnAmbiguitySet p α⁻¹)
    (rnRiskBudget hp.toPMF.toMeasure α⁻¹)
    (fun q ⟨hq, hle⟩ ↦ ⟨hq, mem_rnRiskBudget_toPMF_toMeasure hp hq α⁻¹ hle⟩)
    (fun Q hQ ↦ exists_finRnAmbiguitySet_of_mem_rnRiskBudget hp hQ)
    (fun q ↦ ∑ ω, q ω * Z ω) (fun Q ↦ ∫ ω, Z ω ∂Q)
    (fun q hq ↦ (integral_pmf_toMeasure_mul hq Z).symm)
  rw [himg, finCVaR_eq_rvExpectedShortfall hp hβ Z]
  exact isGreatest_integral_rnRiskBudget hα (measurable_of_finite Z) (bdd_fintype Z)

/-- **Radon–Nikodym dual representation of discrete CVaR (`sSup` form)**. -/
theorem finCVaR_eq_sSup_finRnAmbiguitySet {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    finCVaR p (1 - α) Z =
      sSup ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finRnAmbiguitySet p α⁻¹) :=
  (isGreatest_sum_mul_finRnAmbiguitySet hp hα Z).csSup_eq.symm

/-- Endpoint case `α = 1` of the finite Radon–Nikodym dual representation. -/
theorem sum_mul_eq_sSup_finRnAmbiguitySet_one {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) (Z : Ω → ℝ) :
    ∑ ω, p ω * Z ω = sSup ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finRnAmbiguitySet p 1) := by
  rw [finRnAmbiguitySet_one hp, Set.image_singleton, csSup_singleton]

end RnRiskBudgetAndCVaRDuality

/-! ### Single-stage robust CVaR equivalence under Radon–Nikodym ambiguity -/

section RobustCVaREquivalence

private lemma rnRiskBudget_comp_le {Ω : Type*} [MeasurableSpace Ω] {P Ptilde Q : Measure Ω}
    [IsProbabilityMeasure P] {K α : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hPt : Ptilde ∈ rnRiskBudget P K) (hQ : Q ∈ rnRiskBudget Ptilde α⁻¹) :
    Q ∈ rnRiskBudget P (α / K)⁻¹ := by
  obtain ⟨hPt_prob, hPtP, hrn_Pt⟩ := hPt; obtain ⟨hQ_prob, hQPt, hrn_Q⟩ := hQ
  refine ⟨hQ_prob, hQPt.trans hPtP, ?_⟩
  have hPt_eq : Ptilde = P.withDensity (Ptilde.rnDeriv P) :=
    (Measure.withDensity_rnDeriv_eq Ptilde P hPtP).symm
  have hrn_Q_aeP : ∀ᵐ ω ∂P, Ptilde.rnDeriv P ω ≠ 0 → (Q.rnDeriv Ptilde ω).toReal ≤ α⁻¹ :=
    (ae_withDensity_iff (Measure.measurable_rnDeriv Ptilde P)).mp (hPt_eq ▸ hrn_Q)
  filter_upwards [hrn_Pt, hrn_Q_aeP, (Measure.rnDeriv_mul_rnDeriv hQPt).symm]
    with ω hω_Pt hω_Q hω_mul
  rw [show (α / K)⁻¹ = α⁻¹ * K by rw [inv_div, div_eq_mul_inv, mul_comm], hω_mul, Pi.mul_apply,
    ENNReal.toReal_mul]
  by_cases hPt0 : Ptilde.rnDeriv P ω = 0
  · simp [hPt0, mul_nonneg (inv_nonneg.mpr hα) hK]
  · exact mul_le_mul (hω_Q hPt0) hω_Pt ENNReal.toReal_nonneg (inv_nonneg.mpr hα)

private lemma exists_rnRiskBudget_factor_of_mem {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] {K α : ℝ} (hK : 1 ≤ K)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hQ : Q ∈ rnRiskBudget P (α / K)⁻¹) :
    ∃ Ptilde ∈ rnRiskBudget P K, Q ∈ rnRiskBudget Ptilde α⁻¹ := by
  obtain ⟨hQ_prob, hQP, hrn⟩ := hQ
  have hinv_eq : (α / K)⁻¹ = K * α⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have h1α : 1 ≤ α⁻¹ := one_le_inv₀ hα.1 |>.mpr hα.2.le
  have hαinv_nn : 0 ≤ α⁻¹ := inv_nonneg.mpr hα.1.le
  have hK_nn : 0 ≤ K := zero_le_one.trans hK
  set f : Ω → ℝ := fun ω ↦ min (Q.rnDeriv P ω).toReal (K * α⁻¹)
  have hf_meas : Measurable f :=
    (Measure.measurable_rnDeriv Q P).ennreal_toReal.min measurable_const
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ le_min ENNReal.toReal_nonneg (mul_nonneg hK_nn hαinv_nn)
  have hf_le : ∀ ω, f ω ≤ K * α⁻¹ := fun ω ↦ min_le_right _ _
  have hQ_eq : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (f ω)) :=
    (Measure.withDensity_rnDeriv_eq Q P hQP).symm.trans (withDensity_congr_ae
      (by filter_upwards [hrn, Q.rnDeriv_lt_top P] with ω hω htop
          rw [hinv_eq] at hω; simp [f, min_eq_left hω, ENNReal.ofReal_toReal htop.ne]))
  have hf_int : Integrable f P := .of_bound hf_meas.aestronglyMeasurable (K * α⁻¹)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ω)]; exact hf_le ω)
  have hf_sum : ∫ ω, f ω ∂P = 1 := by
    have h1 := integral_toReal_rnDeriv_mul (μ := Q) (ν := P) (f := fun _ ↦ (1 : ℝ)) hQP
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h1
    rw [← h1]
    exact integral_congr_ae (hrn.mono fun ω hω ↦ by rw [hinv_eq] at hω; exact min_eq_left hω)
  set u : Ω → ℝ := fun ω ↦ min (f ω) K
  have hu_meas : Measurable u := hf_meas.min measurable_const
  have hu_nn : ∀ ω, 0 ≤ u ω := fun ω ↦ le_min (hf_nn ω) hK_nn
  have hu_leK : ∀ ω, u ω ≤ K := fun ω ↦ min_le_right _ _
  have hu_int : Integrable u P := .of_bound hu_meas.aestronglyMeasurable K
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn ω)]; exact hu_leK ω)
  set I : ℝ := ∫ ω, u ω ∂P
  have hI_le : I ≤ 1 := hf_sum ▸ integral_mono hu_int hf_int fun ω ↦ min_le_left _ _
  rcases hI_le.eq_or_lt with hI_eq | hI_lt
  · have hdiff_sum : ∫ ω, (f ω - u ω) ∂P = 0 := by
      rw [integral_sub hf_int hu_int, hf_sum]; dsimp only [I] at hI_eq; rw [hI_eq, sub_self]
    have hae_fu : f =ᵐ[P] u :=
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ sub_nonneg.mpr (min_le_left _ _))
        (hf_int.sub hu_int)).mp hdiff_sum).mono fun ω hω ↦ by linarith [show f ω - u ω = 0 from hω]
    refine ⟨Q, ⟨hQ_prob, hQP, ?_⟩, hQ_prob, Measure.AbsolutelyContinuous.rfl,
      Q.rnDeriv_self.mono fun _ hω ↦ by simp [hω, h1α]⟩
    filter_upwards [hrn, hae_fu] with ω hω hfu
    rw [hinv_eq] at hω; rw [← min_eq_left hω]; change f ω ≤ K; rw [hfu]; exact hu_leK ω
  · have hKI_pos : 0 < K - I := by linarith
    set c : ℝ := (1 - I) / (K - I)
    have hc_nn : 0 ≤ c := div_nonneg (sub_pos.mpr hI_lt).le hKI_pos.le
    have hc_le : c ≤ 1 := (div_le_one hKI_pos).mpr (by linarith)
    set g : Ω → ℝ := fun ω ↦ (1 - c) * u ω + c * K
    have hg_meas : Measurable g := (hu_meas.const_mul (1 - c)).add measurable_const
    have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦
      add_nonneg (mul_nonneg (sub_nonneg.mpr hc_le) (hu_nn ω)) (mul_nonneg hc_nn hK_nn)
    have hg_leK : ∀ ω, g ω ≤ K := fun ω ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hu_leK ω) (sub_nonneg.mpr hc_le); linarith
    have hg_int : Integrable g P := (hu_int.const_mul (1 - c)).add (integrable_const (c * K))
    have hg_sum : ∫ ω, g ω ∂P = 1 := by
      have hadd : ∫ ω, ((1 - c) * u ω + c * K) ∂P = (1 - c) * I + c * K := by
        rw [integral_add (hu_int.const_mul (1 - c)) (integrable_const (c * K)), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hmul : c * (K - I) = 1 - I := div_mul_cancel₀ (1 - I) hKI_pos.ne'
      change ∫ ω, ((1 - c) * u ω + c * K) ∂P = 1; linarith
    set Ptilde : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))
    have hPt_mem := rnRiskBudget_withDensity P hg_meas hg_nn hg_leK hg_int hg_sum
    have hfg_pt : ∀ ω, f ω ≤ α⁻¹ * g ω := fun ω ↦ by
      rcases le_or_gt (f ω) K with hfK | hfK
      · have h1 : c * f ω ≤ c * K := mul_le_mul_of_nonneg_left hfK hc_nn
        have hg_ge : f ω ≤ g ω := by dsimp only [g, u]; rw [min_eq_left hfK]; linarith
        exact hg_ge.trans (le_mul_of_one_le_left (hg_nn ω) h1α)
      · have hg_eq : g ω = K := by dsimp only [g, u]; rw [min_eq_right hfK.le]; ring
        rw [hg_eq, mul_comm]; exact hf_le ω
    let c₀ : ℝ≥0 := ⟨α⁻¹, hαinv_nn⟩
    have hc₀_eq : (c₀ : ℝ≥0∞) = ENNReal.ofReal α⁻¹ := (ENNReal.ofReal_eq_coe_nnreal hαinv_nn).symm
    have hQ_le_smul : Q ≤ (c₀ : ℝ≥0∞) • Ptilde := fun s ↦ by
      rw [hQ_eq, smul_apply, smul_eq_mul, withDensity_apply' _ s, withDensity_apply' _ s,
        ← lintegral_const_mul _ hg_meas.ennreal_ofReal]
      refine setLIntegral_mono_ae (hg_meas.ennreal_ofReal.const_mul (c₀ : ℝ≥0∞)).aemeasurable
        (ae_of_all _ fun ω _ ↦ ?_)
      rw [hc₀_eq, ← ENNReal.ofReal_mul hαinv_nn]; exact ENNReal.ofReal_le_ofReal (hfg_pt ω)
    have : IsProbabilityMeasure Ptilde := hPt_mem.1
    exact ⟨Ptilde, hPt_mem, ⟨hQ_prob, Measure.absolutelyContinuous_of_le_smul hQ_le_smul,
      (ae_le_of_forall_setLIntegral_le_of_sigmaFinite (g := fun _ ↦ c₀)
        (Q.measurable_rnDeriv Ptilde) fun s _ _ ↦ (Measure.setLIntegral_rnDeriv_le s).trans
          ((hQ_le_smul s).trans_eq (by simp [smul_apply]))).mono
        fun ω hω ↦ (ENNReal.toReal_mono ENNReal.coe_ne_top hω).trans_eq rfl⟩⟩

/-- **Single-stage robust Expected Shortfall equivalence (`IsGreatest` form)**. -/
theorem isGreatest_rnRiskBudget_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K α : ℝ} (hK : 1 ≤ K)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    IsGreatest
      ((fun Ptilde : Measure Ω ↦ rvExpectedShortfall Ptilde (1 - α) Z) '' rnRiskBudget P K)
      (rvExpectedShortfall P (1 - α / K) Z) := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hαK : α / K ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hα.1 hK_pos, (div_lt_one hK_pos).mpr (hα.2.trans_le hK)⟩
  have h1α : 1 ≤ α⁻¹ := one_le_inv₀ hα.1 |>.mpr hα.2.le
  have hub : ∀ Ptilde ∈ rnRiskBudget P K,
      rvExpectedShortfall Ptilde (1 - α) Z ≤ rvExpectedShortfall P (1 - α / K) Z := by
    intro Ptilde hPt; have : IsProbabilityMeasure Ptilde := hPt.1
    rw [rvExpectedShortfall_eq_sSup_rnRiskBudget hα hZ_meas hZ_bdd]
    refine csSup_le ⟨∫ ω, Z ω ∂Ptilde, ⟨Ptilde, self_mem_rnRiskBudget Ptilde h1α, rfl⟩⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_rnRiskBudget_le hαK hZ_meas hZ_bdd
      (rnRiskBudget_comp_le hK_pos.le hα.1.le hPt hQ)
  refine ⟨?_, by rintro _ ⟨Ptilde, hPt, rfl⟩; exact hub Ptilde hPt⟩
  obtain ⟨Q, hQ, hval⟩ := exists_rnRiskBudget_eq_rvExpectedShortfall (P := P) hαK hZ_meas hZ_bdd
  obtain ⟨Ptilde, hPt, hQPt⟩ := exists_rnRiskBudget_factor_of_mem hK hα hQ
  have : IsProbabilityMeasure Ptilde := hPt.1
  exact ⟨Ptilde, hPt, le_antisymm (hub Ptilde hPt)
    (hval ▸ integral_rnRiskBudget_le hα hZ_meas hZ_bdd hQPt)⟩

/-- **Single-stage robust Expected Shortfall equivalence (`sSup` form)**. -/
theorem sSup_rnRiskBudget_rvExpectedShortfall_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K α : ℝ} (hK : 1 ≤ K)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    sSup ((fun Ptilde : Measure Ω ↦ rvExpectedShortfall Ptilde (1 - α) Z) '' rnRiskBudget P K) =
      rvExpectedShortfall P (1 - α / K) Z :=
  (isGreatest_rnRiskBudget_rvExpectedShortfall hK hα hZ_meas hZ_bdd).csSup_eq

/-- **Single-stage robust discrete CVaR equivalence (`IsGreatest` form)**. -/
theorem isGreatest_finRnAmbiguitySet_finCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {K α : ℝ} (hK : 1 ≤ K) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Z : Ω → ℝ) :
    IsGreatest ((fun ptilde : Ω → ℝ ↦ finCVaR ptilde (1 - α) Z) '' finRnAmbiguitySet p K)
      (finCVaR p (1 - α / K) Z) := by
  let mΩ : MeasurableSpace Ω := ⊤; have hmsc : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hαK : α / K ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hα.1 hK_pos, (div_lt_one hK_pos).mpr (hα.2.trans_le hK)⟩
  have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hβK : 1 - α / K ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hαK.2, sub_lt_self 1 hαK.1⟩
  let _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  have himg := image_fin_eq_image_measure (finRnAmbiguitySet p K)
    (rnRiskBudget hp.toPMF.toMeasure K)
    (fun q ⟨hq, hle⟩ ↦ ⟨hq, mem_rnRiskBudget_toPMF_toMeasure hp hq K hle⟩)
    (fun Q hQ ↦ exists_finRnAmbiguitySet_of_mem_rnRiskBudget hp hQ)
    (fun pt ↦ finCVaR pt (1 - α) Z) (fun Ptilde ↦ rvExpectedShortfall Ptilde (1 - α) Z)
    (fun pt hpt ↦ finCVaR_eq_rvExpectedShortfall hpt hβ Z)
  rw [himg, finCVaR_eq_rvExpectedShortfall hp hβK Z]
  exact isGreatest_rnRiskBudget_rvExpectedShortfall hK hα (measurable_of_finite Z) (bdd_fintype Z)

/-- **Single-stage robust discrete CVaR equivalence (`sSup` form)**. -/
theorem sSup_finRnAmbiguitySet_finCVaR_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {K α : ℝ} (hK : 1 ≤ K) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Z : Ω → ℝ) :
    sSup ((fun ptilde : Ω → ℝ ↦ finCVaR ptilde (1 - α) Z) '' finRnAmbiguitySet p K) =
      finCVaR p (1 - α / K) Z :=
  (isGreatest_finRnAmbiguitySet_finCVaR hp hK hα Z).csSup_eq

end RobustCVaREquivalence

/-! ### Entropic Value-at-Risk, KL Donsker–Varadhan duality, and coherence -/

section EntropicValueAtRisk

/-- Kullback–Leibler divergence risk budget `klRiskBudget P r`. -/
def klRiskBudget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ) : Set (Measure Ω) :=
  {Q : Measure Ω | IsProbabilityMeasure Q ∧ klDiv Q P ≤ ENNReal.ofReal r}

/-- Unfolding formula for `ProbabilityTheory.klRiskBudget`. -/
lemma klRiskBudget_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ) :
    klRiskBudget P r =
      {Q : Measure Ω | IsProbabilityMeasure Q ∧ klDiv Q P ≤ ENNReal.ofReal r} := rfl

/-- Membership characterization for `ProbabilityTheory.klRiskBudget`. -/
@[simp, grind =] lemma mem_klRiskBudget_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ} {Q : Measure Ω} :
    Q ∈ klRiskBudget P r ↔ IsProbabilityMeasure Q ∧ klDiv Q P ≤ ENNReal.ofReal r := Iff.rfl

/-- Every probability measure `P` belongs to `klRiskBudget P r` whenever `0 ≤ r`. -/
lemma self_mem_klRiskBudget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r : ℝ} (hr : 0 ≤ r) : P ∈ klRiskBudget P r :=
  ⟨inferInstance, (klDiv_self P).trans_le (ENNReal.ofReal_le_ofReal hr |>.trans' (by simp))⟩

/-- Monotonicity of `ProbabilityTheory.klRiskBudget` in `r`. -/
lemma klRiskBudget_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : klRiskBudget P r₁ ⊆ klRiskBudget P r₂ :=
  fun _ ⟨hprob, hkl⟩ ↦ ⟨hprob, hkl.trans (ENNReal.ofReal_le_ofReal hr)⟩

/-- At `r = 0`, `klRiskBudget P 0` collapses to `{P}` for any probability measure `P`. -/
lemma klRiskBudget_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : klRiskBudget P 0 = {P} := by
  ext Q
  simp only [mem_klRiskBudget_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, hkl⟩ ↦ klDiv_eq_zero_iff.mp hkl, fun h ↦ by rw [h]; exact ⟨inferInstance, by simp⟩⟩

/-- Finite-state Kullback–Leibler divergence `finKlDiv q p`. -/
noncomputable def finKlDiv {Ω : Type*} [Fintype Ω] (q p : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, if q ω = 0 then 0 else q ω * Real.log (q ω / p ω)

/-- Unfolding formula for `ProbabilityTheory.finKlDiv`. -/
lemma finKlDiv_def {Ω : Type*} [Fintype Ω] (q p : Ω → ℝ) :
    finKlDiv q p = ∑ ω : Ω, if q ω = 0 then 0 else q ω * Real.log (q ω / p ω) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.finKlDiv`. -/
@[simp, grind =] lemma finKlDiv_apply {Ω : Type*} [Fintype Ω] (q p : Ω → ℝ) :
    finKlDiv q p = ∑ ω : Ω, if q ω = 0 then 0 else q ω * Real.log (q ω / p ω) := rfl

/-- Self-divergence `finKlDiv p p` vanishes identically. -/
lemma finKlDiv_self {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : finKlDiv p p = 0 := by
  rw [finKlDiv_apply]; refine Finset.sum_eq_zero fun ω _ ↦ ?_; split_ifs with hp0 <;> simp [hp0]

/-- Nonnegativity of `ProbabilityTheory.finKlDiv` for probability distributions with `q ≪ p`. -/
lemma finKlDiv_nonneg {Ω : Type*} [Fintype Ω] {q p : Ω → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) (hqp : ∀ ω, p ω = 0 → q ω = 0) : 0 ≤ finKlDiv q p := by
  have hsum : (0 : ℝ) = ∑ ω : Ω, (q ω - p ω) := by
    rw [Finset.sum_sub_distrib, hq.sum_eq_one, hp.sum_eq_one, sub_self]
  rw [hsum, finKlDiv_apply]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs with hq0
  · linarith [hp.nonneg ω]
  · have hq_pos : 0 < q ω := lt_of_le_of_ne (hq.nonneg ω) (Ne.symm hq0)
    have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm (fun h ↦ hq0 (hqp ω h)))
    have hlog := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos hq_pos hp_pos)) hq_pos.le
    rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ hq_pos.ne'] at hlog

/-- Finite-state Kullback–Leibler ambiguity set `finKlAmbiguitySet p r`. -/
def finKlAmbiguitySet {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (r : ℝ) : Set (Ω → ℝ) :=
  {q : Ω → ℝ | IsProbDist q ∧ (∀ ω, p ω = 0 → q ω = 0) ∧ finKlDiv q p ≤ r}

/-- Unfolding formula for `ProbabilityTheory.finKlAmbiguitySet`. -/
lemma finKlAmbiguitySet_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (r : ℝ) :
    finKlAmbiguitySet p r =
      {q : Ω → ℝ | IsProbDist q ∧ (∀ ω, p ω = 0 → q ω = 0) ∧ finKlDiv q p ≤ r} := rfl

/-- Membership characterization for `ProbabilityTheory.finKlAmbiguitySet`. -/
@[simp, grind =] lemma mem_finKlAmbiguitySet_iff {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {r : ℝ}
    {q : Ω → ℝ} : q ∈ finKlAmbiguitySet p r ↔
      IsProbDist q ∧ (∀ ω, p ω = 0 → q ω = 0) ∧ finKlDiv q p ≤ r := Iff.rfl

/-- Every probability distribution `p` belongs to `finKlAmbiguitySet p r` whenever `0 ≤ r`. -/
lemma self_mem_finKlAmbiguitySet {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {r : ℝ} (hr : 0 ≤ r) : p ∈ finKlAmbiguitySet p r :=
  ⟨hp, fun _ h ↦ h, (finKlDiv_self p).trans_le hr⟩

/-- Monotonicity of `ProbabilityTheory.finKlAmbiguitySet` in `r`. -/
lemma finKlAmbiguitySet_mono {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : finKlAmbiguitySet p r₁ ⊆ finKlAmbiguitySet p r₂ :=
  fun _ ⟨hq, hqp, hkl⟩ ↦ ⟨hq, hqp, hkl.trans hr⟩

/-- **Entropic Value-at-Risk** (`EVaR`) at confidence level `α`. -/
noncomputable def entropicValueAtRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (Z : Ω → ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦ entropicRisk P t Z - t⁻¹ * Real.log α) '' Set.Ioi 0)

/-- Unfolding formula for `ProbabilityTheory.entropicValueAtRisk`. -/
lemma entropicValueAtRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (Z : Ω → ℝ) : entropicValueAtRisk P α Z =
      sInf ((fun t : ℝ ↦ entropicRisk P t Z - t⁻¹ * Real.log α) '' Set.Ioi 0) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.entropicValueAtRisk`. -/
@[simp, grind =] lemma entropicValueAtRisk_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (Z : Ω → ℝ) : entropicValueAtRisk P α Z =
      sInf ((fun t : ℝ ↦ entropicRisk P t Z - t⁻¹ * Real.log α) '' Set.Ioi 0) := rfl

/-- **Finite-state Entropic Value-at-Risk** (`finEVaR`) at confidence level `α`. -/
noncomputable def finEVaR {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ) (Z : Ω → ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦
    t⁻¹ * Real.log (∑ ω : Ω, p ω * Real.exp (t * Z ω)) - t⁻¹ * Real.log α) '' Set.Ioi 0)

/-- Unfolding formula for `ProbabilityTheory.finEVaR`. -/
lemma finEVaR_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ) (Z : Ω → ℝ) :
    finEVaR p α Z = sInf ((fun t : ℝ ↦
      t⁻¹ * Real.log (∑ ω : Ω, p ω * Real.exp (t * Z ω)) - t⁻¹ * Real.log α) '' Set.Ioi 0) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.finEVaR`. -/
@[simp, grind =] lemma finEVaR_apply {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ) (Z : Ω → ℝ) :
    finEVaR p α Z = sInf ((fun t : ℝ ↦
      t⁻¹ * Real.log (∑ ω : Ω, p ω * Real.exp (t * Z ω)) - t⁻¹ * Real.log α) '' Set.Ioi 0) := rfl

/-- Bridge identifying `ProbabilityTheory.finEVaR` with `ProbabilityTheory.entropicValueAtRisk`. -/
theorem finEVaR_eq_entropicValueAtRisk {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p : Ω → ℝ} (hp : IsProbDist p) (α : ℝ) (Z : Ω → ℝ) :
    finEVaR p α Z = entropicValueAtRisk hp.toPMF.toMeasure α Z := by
  rw [finEVaR_apply, entropicValueAtRisk_apply]
  congr 1; ext y; simp only [Set.mem_image, entropicRisk_apply]
  congr! 3 with t _; rw [integral_pmf_toMeasure_mul hp (fun ω ↦ Real.exp (t * Z ω))]

private lemma exp_le_one_add_sq_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 1 - u ≤ (Real.exp u)⁻¹ := by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-u)]
  have h3 : Real.exp u ≤ (1 - u)⁻¹ := by rw [← inv_inv (Real.exp u)]; exact inv_anti₀ h1 h2
  exact h3.trans (by rw [inv_eq_one_div, div_le_iff₀ h1]; nlinarith [sq_nonneg u])

/-- At confidence level `α = 1`, `entropicValueAtRisk P 1 Z` reduces to `∫ ω, Z ω ∂P`. -/
theorem entropicValueAtRisk_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) : entropicValueAtRisk P 1 Z = ∫ ω, Z ω ∂P := by
  rw [entropicValueAtRisk_apply, Real.log_one]; simp only [mul_zero, sub_zero]
  set S : Set ℝ := (fun t : ℝ ↦ entropicRisk P t Z) '' Set.Ioi 0
  have hne : S.Nonempty := ⟨entropicRisk P 1 Z, 1, zero_lt_one, rfl⟩
  have hlb : ∀ y ∈ S, ∫ ω, Z ω ∂P ≤ y := by
    rintro _ ⟨t, ht, rfl⟩; exact integral_le_entropicRisk ht hZ_meas hZ_bdd
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf hne hlb)
  obtain ⟨M, hZM⟩ := hZ_bdd; set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hZM' : ∀ ω, |Z ω| ≤ M' := fun ω ↦ (hZM ω).trans (le_max_left M 0)
  have hZ_int := (integrable_exp_mul_of_measurable_of_bdd P 1 hZ_meas ⟨M, hZM⟩).1
  set t : ℝ := min (1 / (2 * (M' + 1))) (ε / (2 * (M' ^ 2 + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_half : t * M' ≤ 1 / 2 := by
    calc t * M' ≤ (1 / (2 * (M' + 1))) * M' := mul_le_mul_of_nonneg_right (min_le_left _ _) hM'_nn
      _ ≤ (1 / (2 * (M' + 1))) * (M' + 1) := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  have ht_eps : 2 * M' ^ 2 * t ≤ ε := by
    calc 2 * M' ^ 2 * t ≤ 2 * (M' ^ 2 + 1) * (ε / (2 * (M' ^ 2 + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hexp_int := (integrable_exp_mul_of_measurable_of_bdd P t hZ_meas ⟨M, hZM⟩).2
  have hpt : ∀ ω, Real.exp (t * Z ω) ≤ 1 + t * Z ω + 2 * M' ^ 2 * t ^ 2 := fun ω ↦ by
    have hle : t * Z ω ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left ((le_abs_self (Z ω)).trans (hZM' ω)) ht_pos.le).trans ht_half
    have hsq_abs : |Z ω| ^ 2 ≤ M' ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hZM' ω) 2
    rw [sq_abs] at hsq_abs
    have hsq : (t * Z ω) ^ 2 ≤ M' ^ 2 * t ^ 2 := by
      calc (t * Z ω) ^ 2 = Z ω ^ 2 * t ^ 2 := by ring
        _ ≤ M' ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hsq_abs (sq_nonneg t)
    linarith [exp_le_one_add_sq_of_le_half hle]
  have hquad_int : ∫ ω, (1 + t * Z ω + 2 * M' ^ 2 * t ^ 2) ∂P =
      1 + t * (∫ ω, Z ω ∂P) + 2 * M' ^ 2 * t ^ 2 := by
    rw [integral_add (f := fun ω ↦ 1 + t * Z ω) (g := fun _ ↦ 2 * M' ^ 2 * t ^ 2)
      ((integrable_const (1 : ℝ)).add (hZ_int.const_mul t)) (integrable_const _),
      integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ t * Z ω)
      (integrable_const (1 : ℝ)) (hZ_int.const_mul t), integral_const, integral_const,
      probReal_univ, smul_eq_mul, one_mul, smul_eq_mul, one_mul, integral_const_mul]
  have hint_le : ∫ ω, Real.exp (t * Z ω) ∂P ≤ 1 + t * (∫ ω, Z ω ∂P) + 2 * M' ^ 2 * t ^ 2 :=
    (integral_mono hexp_int (((integrable_const 1).add (hZ_int.const_mul t)).add
      (integrable_const _)) hpt).trans_eq hquad_int
  have hlog_le := (Real.log_le_sub_one_of_pos (integral_exp_pos hexp_int)).trans
    (by linarith : ∫ ω, Real.exp (t * Z ω) ∂P - 1 ≤ t * (∫ ω, Z ω ∂P) + 2 * M' ^ 2 * t ^ 2)
  have hent_le : entropicRisk P t Z ≤ (∫ ω, Z ω ∂P) + ε := by
    rw [entropicRisk_apply]
    have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr ht_pos.le)
    rw [show t⁻¹ * (t * (∫ ω, Z ω ∂P) + 2 * M' ^ 2 * t ^ 2) =
      (∫ ω, Z ω ∂P) + 2 * M' ^ 2 * t by field_simp [ht_pos.ne']] at hmul
    linarith
  exact (csInf_le ⟨∫ ω, Z ω ∂P, hlb⟩ ⟨t, ht_pos, rfl⟩).trans hent_le

private lemma continuous_integral_exp_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} (hZ_meas : Measurable Z) (hW_meas : Measurable W)
    {M : ℝ} (hZM : ∀ ω, |Z ω| ≤ M) (hWM : ∀ ω, |W ω| ≤ M) :
    Continuous (fun t : ℝ ↦ ∫ ω, Real.exp (t * Z ω) * W ω ∂P) := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine tendsto_integral_filter_of_norm_le_const (F := fun t ω ↦ Real.exp (t * Z ω) * W ω)
    (f := fun ω ↦ Real.exp (t₀ * Z ω) * W ω)
    (Eventually.of_forall fun t ↦ ((hZ_meas.const_mul t).exp.mul hW_meas).aestronglyMeasurable)
    ⟨Real.exp ((|t₀| + 1) * M) * M, Filter.eventually_of_mem
      (Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)) fun t ht ↦
      ae_of_all _ fun ω ↦ ?_⟩
    (ae_of_all _ fun ω ↦
      ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul continuous_const).tendsto
        t₀)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have habs_t : |t| ≤ |t₀| + 1 := abs_le.mpr ⟨by linarith [neg_le_abs t₀, ht.1],
    by linarith [le_abs_self t₀, ht.2]⟩
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul t (Z ω)).trans_le
    (mul_le_mul habs_t (hZM ω) (abs_nonneg _) (by positivity))))) (hWM ω) (abs_nonneg _)
    (Real.exp_pos _).le

private lemma continuous_klDiv_tilted_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    Continuous (fun t : ℝ ↦ (klDiv (P.tilted (fun ω ↦ t * Z ω)) P).toReal) := by
  obtain ⟨M, hZM⟩ := hZ_bdd; set M' : ℝ := max (max M 0) 1
  have hZM' : ∀ ω, |Z ω| ≤ M' := fun ω ↦ (hZM ω).trans ((le_max_left M 0).trans (le_max_left _ 1))
  have h1M' : ∀ _ : Ω, |(1 : ℝ)| ≤ M' := fun _ ↦ by
    rw [abs_one]; exact le_max_right (max M 0) 1
  set φ₁ : ℝ → ℝ := fun t ↦ ∫ ω, Real.exp (t * Z ω) ∂P
  set φ₂ : ℝ → ℝ := fun t ↦ ∫ ω, Real.exp (t * Z ω) * Z ω ∂P
  have hφ₁_pos : ∀ t : ℝ, 0 < φ₁ t := fun t ↦
    integral_exp_pos (integrable_exp_mul_of_measurable_of_bdd P t hZ_meas ⟨M, hZM⟩).2
  have hφ₁_cont : Continuous φ₁ := by
    simpa [φ₁] using continuous_integral_exp_mul P hZ_meas measurable_const hZM' h1M'
  have hφ₂_cont : Continuous φ₂ := continuous_integral_exp_mul P hZ_meas hZ_meas hZM' hZM'
  have hformula : (fun t : ℝ ↦ (klDiv (P.tilted (fun ω ↦ t * Z ω)) P).toReal) =
      fun t : ℝ ↦ t * (φ₂ t / φ₁ t) - Real.log (φ₁ t) := by
    ext t; have hfP := (integrable_exp_mul_of_measurable_of_bdd P t hZ_meas ⟨M, hZM⟩).2
    have hprob_t : IsProbabilityMeasure (P.tilted (fun ω ↦ t * Z ω)) :=
      isProbabilityMeasure_tilted hfP
    have h_ac : P.tilted (fun ω ↦ t * Z ω) ≪ P := tilted_absolutelyContinuous P _
    have h_llr : llr (P.tilted (fun ω ↦ t * Z ω)) P =ᵐ[P.tilted (fun ω ↦ t * Z ω)]
        fun ω ↦ t * Z ω - Real.log (φ₁ t) := by
      filter_upwards [h_ac.ae_le (llr_tilted_left Measure.AbsolutelyContinuous.rfl hfP
        (hZ_meas.const_mul t).aemeasurable), h_ac.ae_le (llr_self P)] with ω h1 h2
      rw [h1, h2, Pi.zero_apply, add_zero]
    have hZ_tilt :=
      (integrable_exp_mul_of_measurable_of_bdd (P.tilted (fun ω ↦ t * Z ω)) 1 hZ_meas ⟨M, hZM⟩).1
    have huniv : (P.tilted (fun ω ↦ t * Z ω)) Set.univ = 1 := measure_univ
    have hPuniv : P Set.univ = 1 := measure_univ
    rw [toReal_klDiv_of_measure_eq h_ac (huniv.trans hPuniv.symm), integral_congr_ae h_llr,
      integral_sub (hZ_tilt.const_mul t) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_tilted (fun ω ↦ t * Z ω) Z]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, div_eq_mul_inv]
    rw [integral_mul_const]
  rw [hformula]
  exact (continuous_id.mul (hφ₂_cont.div hφ₁_cont fun t ↦ (hφ₁_pos t).ne')).sub
    (hφ₁_cont.log fun t ↦ (hφ₁_pos t).ne')

/-- **Ahmadi–Javid / Donsker–Varadhan dual representation of EVaR**. -/
theorem entropicValueAtRisk_eq_sSup_klRiskBudget {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    entropicValueAtRisk P α Z =
      sSup ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' klRiskBudget P (-Real.log α)) := by
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · rw [Real.log_one, neg_zero, klRiskBudget_zero, Set.image_singleton, csSup_singleton]
    exact entropicValueAtRisk_one P hZ_meas hZ_bdd
  have hr_pos : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα.1 hα_lt)
  set r : ℝ := -Real.log α
  set S : Set ℝ := (fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' klRiskBudget P r
  set T : Set ℝ := (fun t : ℝ ↦ entropicRisk P t Z - t⁻¹ * Real.log α) '' Set.Ioi 0
  have hS_ne : S.Nonempty := ⟨∫ ω, Z ω ∂P, ⟨P, self_mem_klRiskBudget P hr_pos.le, rfl⟩⟩
  have hT_ne : T.Nonempty := ⟨entropicRisk P 1 Z - 1⁻¹ * Real.log α, ⟨1, zero_lt_one, rfl⟩⟩
  have hweak : ∀ y ∈ S, ∀ z ∈ T, y ≤ z := by
    rintro _ ⟨Q, ⟨_, hkl⟩, rfl⟩ _ ⟨t, ht, rfl⟩
    have hdv := entropicRisk_duality_le (P := P) (Q := Q) ht hZ_meas hZ_bdd
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl)
    have hinv_le := mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal hr_pos.le hkl) (inv_nonneg.mpr ht.le)
    have hr_eq : t⁻¹ * r = -(t⁻¹ * Real.log α) := by simp [r]
    linarith
  have hS_bdd : BddAbove S :=
    ⟨entropicRisk P 1 Z - 1⁻¹ * Real.log α, fun y hy ↦ hweak y hy _ ⟨1, zero_lt_one, rfl⟩⟩
  have hT_bdd : BddBelow T :=
    ⟨∫ ω, Z ω ∂P, fun z hz ↦ hweak _ ⟨P, self_mem_klRiskBudget P hr_pos.le, rfl⟩ z hz⟩
  refine le_antisymm ?_ (csSup_le hS_ne fun y hy ↦ le_csInf hT_ne fun z hz ↦ hweak y hy z hz)
  set g : ℝ → ℝ := fun t ↦ (klDiv (P.tilted (fun ω ↦ t * Z ω)) P).toReal
  have hg_cont : Continuous g := continuous_klDiv_tilted_mul P hZ_meas hZ_bdd
  have hg0 : g 0 = 0 := by simp [g]
  by_cases hex : ∃ t ∈ Set.Ici (0 : ℝ), g t = r
  · obtain ⟨t, ht0, hgt⟩ := hex
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (fun h ↦ hr_pos.ne' (hgt ▸ h ▸ hg0))
    set Q : Measure Ω := P.tilted (fun ω ↦ t * Z ω)
    have hQ_mem : Q ∈ klRiskBudget P r :=
      ⟨isProbabilityMeasure_tilted_mul (P := P) t hZ_meas hZ_bdd,
        by rw [← ENNReal.ofReal_toReal (klDiv_tilted_mul_ne_top (P := P) t hZ_meas hZ_bdd)]
           exact ENNReal.ofReal_le_ofReal hgt.le⟩
    have hduality := entropicRisk_duality_tilted_eq (P := P) ht_pos hZ_meas hZ_bdd
    have hr_eq : t⁻¹ * r = -(t⁻¹ * Real.log α) := by simp [r]
    have heq : entropicRisk P t Z - t⁻¹ * Real.log α = ∫ ω, Z ω ∂Q := by
      change (∫ ω, Z ω ∂Q) - t⁻¹ * g t = entropicRisk P t Z at hduality
      rw [hgt] at hduality; linarith
    exact ((csInf_le hT_bdd ⟨t, ht_pos, rfl⟩).trans_eq heq).trans
      (le_csSup hS_bdd ⟨Q, hQ_mem, rfl⟩)
  · have hlt_all : ∀ t ≥ (0 : ℝ), g t < r := fun t ht ↦ by
      by_contra! hle
      obtain ⟨t', ht', hgt'⟩ := intermediate_value_Icc ht hg_cont.continuousOn
        ⟨hg0.le.trans hr_pos.le, hle⟩
      exact hex ⟨t', ht'.1, hgt'⟩
    have hseq : ∀ n : ℕ, sInf T ≤ sSup S + (1 / ((n : ℝ) + 1)) * r := fun n ↦ by
      set t : ℝ := (n : ℝ) + 1; have ht_pos : 0 < t := by positivity
      set Q : Measure Ω := P.tilted (fun ω ↦ t * Z ω)
      have hQ_mem : Q ∈ klRiskBudget P r :=
        ⟨isProbabilityMeasure_tilted_mul (P := P) t hZ_meas hZ_bdd,
          by rw [← ENNReal.ofReal_toReal (klDiv_tilted_mul_ne_top (P := P) t hZ_meas hZ_bdd)]
             exact ENNReal.ofReal_le_ofReal (hlt_all t ht_pos.le).le⟩
      have hduality := entropicRisk_duality_tilted_eq (P := P) ht_pos hZ_meas hZ_bdd
      change (∫ ω, Z ω ∂Q) - t⁻¹ * g t = entropicRisk P t Z at hduality
      have hgap_le : t⁻¹ * (r - g t) ≤ t⁻¹ * r := mul_le_mul_of_nonneg_left
        (sub_le_self r (ENNReal.toReal_nonneg (a := klDiv Q P))) (inv_nonneg.mpr ht_pos.le)
      have hr_eq : t⁻¹ * r = -(t⁻¹ * Real.log α) := by simp [r]
      have hQ_le : ∫ ω, Z ω ∂Q ≤ sSup S := le_csSup hS_bdd ⟨Q, hQ_mem, rfl⟩
      exact (csInf_le hT_bdd ⟨t, ht_pos, rfl⟩).trans (by rw [one_div]; linarith)
    have htend : Tendsto (fun n : ℕ ↦ sSup S + (1 / ((n : ℝ) + 1)) * r) atTop (𝓝 (sSup S)) := by
      convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.mul_const r).const_add (sSup S)
        using 1; simp
    change sInf T ≤ sSup S
    exact ge_of_tendsto' htend hseq

private lemma klDiv_pmf_toMeasure_eq {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hqp : ∀ ω, p ω = 0 → q ω = 0) :
    klDiv hq.toPMF.toMeasure hp.toPMF.toMeasure = ENNReal.ofReal (finKlDiv q p) := by
  classical
  set P := hp.toPMF.toMeasure; set Q := hq.toPMF.toMeasure
  let _ : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  let _ : IsProbabilityMeasure Q := PMF.toMeasure.isProbabilityMeasure hq.toPMF
  rw [klDiv_of_ac_of_integrable (pmf_toMeasure_ac_of_zero hp hq hqp) Integrable.of_finite,
    integral_fintype Integrable.of_finite, probReal_univ, probReal_univ, add_sub_cancel_right,
    finKlDiv_apply]
  congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [show Q.real {ω} = q ω by
    rw [MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω), hq.toReal_toPMF_apply],
    smul_eq_mul]
  split_ifs with hq0
  · simp [hq0]
  · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm (fun h ↦ hq0 (hqp ω h)))
    rw [llr, rnDeriv_toReal_eq_div hp hq hp_pos]

private lemma exists_finKlAmbiguitySet_of_mem_klRiskBudget {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {r : ℝ} (hr : 0 ≤ r) {Q : Measure Ω} (hQ : Q ∈ klRiskBudget hp.toPMF.toMeasure r) :
    ∃ q ∈ finKlAmbiguitySet p r, ∃ hq : IsProbDist q, hq.toPMF.toMeasure = Q := by
  classical
  obtain ⟨hQ_prob, hkl⟩ := hQ; set P := hp.toPMF.toMeasure
  obtain ⟨hQP, _⟩ := klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl)
  let q : Ω → ℝ := fun ω ↦ (Q {ω}).toReal
  have hq : IsProbDist q := isProbDist_of_measure Q
  have hqp : ∀ ω, p ω = 0 → q ω = 0 := fun ω hp0 ↦ by
    simp [q, hQP (by rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω)]
                     simp [hp0])]
  have hmeasure_eq : hq.toPMF.toMeasure = Q := measure_eq_pmf_toMeasure Q
  have hkl_eq : klDiv Q P = ENNReal.ofReal (finKlDiv q p) :=
    hmeasure_eq ▸ klDiv_pmf_toMeasure_eq hp hq hqp
  rw [hkl_eq] at hkl
  exact ⟨q, ⟨hq, hqp, (ENNReal.ofReal_le_ofReal_iff hr).mp hkl⟩, hq, hmeasure_eq⟩

/-- **Ahmadi–Javid / Donsker–Varadhan dual representation of finite EVaR**. -/
theorem finEVaR_eq_sSup_finKlAmbiguitySet {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) :
    finEVaR p α Z =
      sSup ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finKlAmbiguitySet p (-Real.log α)) := by
  let mΩ : MeasurableSpace Ω := ⊤; have hmsc : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have hr : 0 ≤ -Real.log α := neg_nonneg.mpr (Real.log_nonpos hα.1.le hα.2)
  let _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  have himg := image_fin_eq_image_measure (finKlAmbiguitySet p (-Real.log α))
    (klRiskBudget hp.toPMF.toMeasure (-Real.log α))
    (fun q ⟨hq, hqp, hkl⟩ ↦ ⟨hq, ⟨PMF.toMeasure.isProbabilityMeasure hq.toPMF,
      (klDiv_pmf_toMeasure_eq hp hq hqp).trans_le (ENNReal.ofReal_le_ofReal hkl)⟩⟩)
    (fun Q hQ ↦ exists_finKlAmbiguitySet_of_mem_klRiskBudget hp hr hQ)
    (fun q ↦ ∑ ω, q ω * Z ω) (fun Q ↦ ∫ ω, Z ω ∂Q)
    (fun q hq ↦ (integral_pmf_toMeasure_mul hq Z).symm)
  rw [finEVaR_eq_entropicValueAtRisk hp α Z, himg]
  exact entropicValueAtRisk_eq_sSup_klRiskBudget hα (measurable_of_finite Z) (bdd_fintype Z)

private lemma klRiskBudget_image_nonempty_bddAbove {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r : ℝ} (hr : 0 ≤ r) {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' klRiskBudget P r).Nonempty ∧
      BddAbove ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' klRiskBudget P r) :=
  ⟨⟨∫ ω, Z ω ∂P, ⟨P, self_mem_klRiskBudget P hr, rfl⟩⟩,
    let ⟨M, hZM⟩ := hZ_bdd
    ⟨M, by rintro _ ⟨Q, ⟨hQ_prob, _⟩, rfl⟩; exact (integral_mono
      (integrable_exp_mul_of_measurable_of_bdd Q 1 hZ_meas ⟨M, hZM⟩).1 (integrable_const M)
      fun ω ↦ (le_abs_self (Z ω)).trans (hZM ω)).trans_eq (by simp)⟩⟩

private lemma integral_le_entropicValueAtRisk {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M)
    (hQ : Q ∈ klRiskBudget P (-Real.log α)) : ∫ ω, Z ω ∂Q ≤ entropicValueAtRisk P α Z := by
  rw [entropicValueAtRisk_eq_sSup_klRiskBudget hα hZ_meas hZ_bdd]
  exact le_csSup (klRiskBudget_image_nonempty_bddAbove P
    (neg_nonneg.mpr (Real.log_nonpos hα.1.le hα.2)) hZ_meas hZ_bdd).2 ⟨Q, hQ, rfl⟩

private lemma entropicValueAtRisk_le_of_forall_klRiskBudget {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) {b : ℝ}
    (hb : ∀ Q ∈ klRiskBudget P (-Real.log α), ∫ ω, Z ω ∂Q ≤ b) :
    entropicValueAtRisk P α Z ≤ b := by
  rw [entropicValueAtRisk_eq_sSup_klRiskBudget hα hZ_meas hZ_bdd]
  exact csSup_le (klRiskBudget_image_nonempty_bddAbove P
    (neg_nonneg.mpr (Real.log_nonpos hα.1.le hα.2)) hZ_meas hZ_bdd).1
    (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ)

/-- **Monotonicity of Entropic Value-at-Risk** on bounded measurable losses for `α ∈ (0, 1]`. -/
theorem entropicValueAtRisk_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {X Y : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M)
    (hY_meas : Measurable Y) (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M) (hXY : X ≤ Y) :
    entropicValueAtRisk P α X ≤ entropicValueAtRisk P α Y :=
  entropicValueAtRisk_le_of_forall_klRiskBudget hα hX_meas hX_bdd fun Q hQ ↦
    let _ := hQ.1
    (integral_mono (integrable_exp_mul_of_measurable_of_bdd Q 1 hX_meas hX_bdd).1
      (integrable_exp_mul_of_measurable_of_bdd Q 1 hY_meas hY_bdd).1 hXY).trans
      (integral_le_entropicValueAtRisk hα hY_meas hY_bdd hQ)

/-- **Cash-translation equivariance of Entropic Value-at-Risk** for `α ∈ (0, 1]`. -/
theorem entropicValueAtRisk_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) (c : ℝ) :
    entropicValueAtRisk P α (fun ω ↦ X ω + c) = entropicValueAtRisk P α X + c := by
  rcases hX_bdd with ⟨M, hXM⟩
  have hXc_meas : Measurable (fun ω ↦ X ω + c) := hX_meas.add measurable_const
  have hXc_bdd : ∃ M', ∀ ω, |X ω + c| ≤ M' :=
    ⟨M + |c|, fun ω ↦ by linarith [abs_add_le (X ω) c, hXM ω]⟩
  have hshift : ∀ Q : Measure Ω, IsProbabilityMeasure Q →
      ∫ ω, (X ω + c) ∂Q = (∫ ω, X ω ∂Q) + c := fun Q _ ↦ by
    simpa [Pi.add_apply] using integral_add
      (integrable_exp_mul_of_measurable_of_bdd Q 1 hX_meas ⟨M, hXM⟩).1 (integrable_const c)
  refine le_antisymm
    (entropicValueAtRisk_le_of_forall_klRiskBudget hα hXc_meas hXc_bdd fun Q hQ ↦ by
      rw [hshift Q hQ.1]; linarith [integral_le_entropicValueAtRisk hα hX_meas ⟨M, hXM⟩ hQ])
    (by have h2 : entropicValueAtRisk P α X ≤ entropicValueAtRisk P α (fun ω ↦ X ω + c) - c :=
          entropicValueAtRisk_le_of_forall_klRiskBudget hα hX_meas ⟨M, hXM⟩ fun Q hQ ↦ by
            rw [le_sub_iff_add_le, ← hshift Q hQ.1]
            exact integral_le_entropicValueAtRisk hα hXc_meas hXc_bdd hQ
        linarith)

/-- **Positive homogeneity of Entropic Value-at-Risk** for `0 ≤ c` and `α ∈ (0, 1]`. -/
theorem entropicValueAtRisk_const_smul_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    entropicValueAtRisk P α (c • X) = c * entropicValueAtRisk P α X := by
  have hr : 0 ≤ -Real.log α := neg_nonneg.mpr (Real.log_nonpos hα.1.le hα.2)
  rcases hX_bdd with ⟨M, hXM⟩
  have hcX_meas : Measurable (c • X) := hX_meas.const_smul c
  have hcX_bdd : ∃ M', ∀ ω, |(c • X) ω| ≤ M' := ⟨c * M, fun ω ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hXM ω) hc⟩
  rcases hc.eq_or_lt with rfl | hc_pos
  · have h0 : (0 : ℝ) • X = fun _ ↦ 0 := by ext ω; simp
    have hge0 : 0 ≤ entropicValueAtRisk P α (fun _ : Ω ↦ (0 : ℝ)) := by
      have h1 := integral_le_entropicValueAtRisk hα measurable_const
        (⟨0, fun _ ↦ by simp⟩ : ∃ M' : ℝ, ∀ _ω : Ω, |(0 : ℝ)| ≤ M')
        (self_mem_klRiskBudget P hr)
      simpa using h1
    rw [h0, zero_mul]
    exact le_antisymm (entropicValueAtRisk_le_of_forall_klRiskBudget hα measurable_const
      ⟨0, fun _ ↦ by simp⟩ fun Q _ ↦ by simp) hge0
  · have hsmul : ∀ Q : Measure Ω, ∫ ω, (c • X) ω ∂Q = c * ∫ ω, X ω ∂Q := fun Q ↦ by
      simp [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    have h2 : entropicValueAtRisk P α X ≤ entropicValueAtRisk P α (c • X) / c :=
      entropicValueAtRisk_le_of_forall_klRiskBudget hα hX_meas ⟨M, hXM⟩ fun Q hQ ↦ by
        have h1 := integral_le_entropicValueAtRisk hα hcX_meas hcX_bdd hQ
        rw [le_div_iff₀' hc_pos, ← hsmul Q]; exact h1
    exact le_antisymm
      (entropicValueAtRisk_le_of_forall_klRiskBudget hα hcX_meas hcX_bdd fun Q hQ ↦ by
        rw [hsmul Q]
        exact mul_le_mul_of_nonneg_left (integral_le_entropicValueAtRisk hα hX_meas ⟨M, hXM⟩ hQ)
          hc_pos.le)
      ((le_div_iff₀' hc_pos).mp h2)

/-- **Subadditivity of Entropic Value-at-Risk** on bounded measurable losses for `α ∈ (0, 1]`. -/
theorem entropicValueAtRisk_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {X Y : Ω → ℝ}
    (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M)
    (hY_meas : Measurable Y) (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M) :
    entropicValueAtRisk P α (X + Y) ≤ entropicValueAtRisk P α X + entropicValueAtRisk P α Y := by
  rcases hX_bdd with ⟨MX, hXM⟩; rcases hY_bdd with ⟨MY, hYM⟩
  refine entropicValueAtRisk_le_of_forall_klRiskBudget hα (hX_meas.add hY_meas)
    ⟨MX + MY, fun ω ↦ (abs_add_le (X ω) (Y ω)).trans (add_le_add (hXM ω) (hYM ω))⟩ fun Q hQ ↦ ?_
  let _ := hQ.1
  rw [show ∫ ω, (X + Y) ω ∂Q = (∫ ω, X ω ∂Q) + ∫ ω, Y ω ∂Q from
    integral_add (integrable_exp_mul_of_measurable_of_bdd Q 1 hX_meas ⟨MX, hXM⟩).1
      (integrable_exp_mul_of_measurable_of_bdd Q 1 hY_meas ⟨MY, hYM⟩).1]
  exact add_le_add (integral_le_entropicValueAtRisk hα hX_meas ⟨MX, hXM⟩ hQ)
    (integral_le_entropicValueAtRisk hα hY_meas ⟨MY, hYM⟩ hQ)

/-- **Entropic Value-at-Risk on bounded continuous functions** (`Ω →ᵇ ℝ`). -/
noncomputable def bcfEntropicValueAtRisk {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (f : Ω →ᵇ ℝ) : ℝ := entropicValueAtRisk P α f

/-- Unfolding formula for `ProbabilityTheory.bcfEntropicValueAtRisk`. -/
lemma bcfEntropicValueAtRisk_def {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) :
    bcfEntropicValueAtRisk P α = fun f : Ω →ᵇ ℝ ↦ entropicValueAtRisk P α f := rfl

/-- Pointwise evaluation of `ProbabilityTheory.bcfEntropicValueAtRisk`. -/
@[simp, grind =] lemma bcfEntropicValueAtRisk_apply {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) (f : Ω →ᵇ ℝ) :
    bcfEntropicValueAtRisk P α f = entropicValueAtRisk P α f := rfl

/-- **`bcfEntropicValueAtRisk P α` (`α ∈ (0, 1]`) is a coherent risk measure** on `Ω →ᵇ ℝ`. -/
theorem isCoherentRiskMeasure_bcfEntropicValueAtRisk {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsCoherentRiskMeasure (BoundedContinuousFunction.const Ω (1 : ℝ))
      (bcfEntropicValueAtRisk P α) := by
  have hbdd : ∀ f : Ω →ᵇ ℝ, ∃ M, ∀ ω, |f ω| ≤ M := fun f ↦
    ⟨‖f‖, fun ω ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ω⟩
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ entropicValueAtRisk_mono hα f.continuous.measurable (hbdd f)
      g.continuous.measurable (hbdd g) hfg, fun f c ↦ ?_⟩,
    fun c hc f ↦ entropicValueAtRisk_const_smul_of_nonneg hα f.continuous.measurable (hbdd f) hc,
    fun f g ↦ entropicValueAtRisk_add_le hα f.continuous.measurable (hbdd f)
      g.continuous.measurable (hbdd g)⟩
  rw [bcfEntropicValueAtRisk_apply, bcfEntropicValueAtRisk_apply,
    show (⇑(f + c • BoundedContinuousFunction.const Ω (1 : ℝ))) = fun ω ↦ f ω + c by ext ω; simp]
  exact entropicValueAtRisk_add_const hα f.continuous.measurable (hbdd f) c

/-- `α ↦ entropicValueAtRisk P α Z` is antitone on `Set.Ioc (0 : ℝ) 1`. -/
theorem antitoneOn_entropicValueAtRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    AntitoneOn (fun α ↦ entropicValueAtRisk P α Z) (Set.Ioc (0 : ℝ) 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  exact entropicValueAtRisk_le_of_forall_klRiskBudget hα₂ hZ_meas hZ_bdd fun Q hQ ↦
    integral_le_entropicValueAtRisk hα₁ hZ_meas hZ_bdd
      (klRiskBudget_mono P (neg_le_neg (Real.log_le_log hα₁.1 hle)) hQ)

/-- Any probability measure in `rnRiskBudget P α⁻¹` lies in `klRiskBudget P (-Real.log α)`. -/
lemma rnRiskBudget_subset_klRiskBudget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} :
    rnRiskBudget P α⁻¹ ⊆ klRiskBudget P (-Real.log α) := by
  rintro Q ⟨hQ_prob, hQP, hrn⟩; refine ⟨hQ_prob, ?_⟩
  have hrn_int : Integrable (fun ω ↦ (Q.rnDeriv P ω).toReal) P :=
    Measure.integrable_toReal_rnDeriv
  have hrn_sum : ∫ ω, (Q.rnDeriv P ω).toReal ∂P = 1 := by
    simpa using integral_toReal_rnDeriv_mul (μ := Q) (ν := P) (f := fun _ ↦ (1 : ℝ)) hQP
  have hbound_int : Integrable
      (fun ω ↦ (Q.rnDeriv P ω).toReal * (-Real.log α) + 1 - (Q.rnDeriv P ω).toReal) P :=
    ((hrn_int.mul_const (-Real.log α)).add (integrable_const 1)).sub hrn_int
  have hpt : ∀ᵐ ω ∂P, klFun (Q.rnDeriv P ω).toReal ≤
      (Q.rnDeriv P ω).toReal * (-Real.log α) + 1 - (Q.rnDeriv P ω).toReal := by
    filter_upwards [hrn] with ω hω
    rw [klFun_apply]
    rcases ENNReal.toReal_nonneg.eq_or_lt with hu0 | hu_pos
    · rw [← hu0]; simp
    · have hlog : Real.log (Q.rnDeriv P ω).toReal ≤ -Real.log α := by
        rw [← Real.log_inv]; exact Real.log_le_log hu_pos hω
      linarith [mul_le_mul_of_nonneg_left hlog hu_pos.le]
  have hklFun_int : Integrable (fun ω ↦ klFun (Q.rnDeriv P ω).toReal) P :=
    Integrable.mono' hbound_int
      (continuous_klFun.measurable.comp
        (Q.measurable_rnDeriv P).ennreal_toReal).aestronglyMeasurable
      (hpt.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]; exact hω)
  have hint_eq : ∫ ω, ((Q.rnDeriv P ω).toReal * (-Real.log α) + 1 - (Q.rnDeriv P ω).toReal) ∂P =
      -Real.log α := by
    have h1 :
        ∫ ω, ((Q.rnDeriv P ω).toReal * (-Real.log α) + 1 - (Q.rnDeriv P ω).toReal) ∂P =
          (∫ ω, ((Q.rnDeriv P ω).toReal * (-Real.log α) + 1) ∂P) -
            ∫ ω, (Q.rnDeriv P ω).toReal ∂P :=
      integral_sub ((hrn_int.mul_const (-Real.log α)).add (integrable_const (1 : ℝ))) hrn_int
    have h2 :
        ∫ ω, ((Q.rnDeriv P ω).toReal * (-Real.log α) + 1) ∂P =
          (∫ ω, (Q.rnDeriv P ω).toReal * (-Real.log α) ∂P) + ∫ ω, (1 : ℝ) ∂P :=
      integral_add (hrn_int.mul_const (-Real.log α)) (integrable_const (1 : ℝ))
    rw [h1, h2, integral_mul_const, integral_const, probReal_univ, smul_eq_mul, one_mul, hrn_sum]
    ring
  rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hQP, (integrable_klFun_rnDeriv_iff hQP).mp hklFun_int⟩]
  exact ENNReal.ofReal_le_ofReal ((integral_mono_ae hklFun_int hbound_int hpt).trans_eq hint_eq)

/-- **Expected Shortfall is bounded above by Entropic Value-at-Risk** (`CVaR ≤ EVaR`). -/
theorem rvExpectedShortfall_le_entropicValueAtRisk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    rvExpectedShortfall P (1 - α) Z ≤ entropicValueAtRisk P α Z := by
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · rw [sub_self, entropicValueAtRisk_one P hZ_meas hZ_bdd, rvExpectedShortfall_apply,
      expectedShortfall_zero]
    exact (integral_map hZ_meas.aemeasurable aestronglyMeasurable_id).le
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hα_lt⟩
  have hr : 0 ≤ -Real.log α := neg_nonneg.mpr (Real.log_nonpos hα.1.le hα.2)
  rw [rvExpectedShortfall_eq_sSup_rnRiskBudget hα_Ioo hZ_meas hZ_bdd,
    entropicValueAtRisk_eq_sSup_klRiskBudget hα hZ_meas hZ_bdd]
  obtain ⟨_, hkl_bdd⟩ := klRiskBudget_image_nonempty_bddAbove P hr hZ_meas hZ_bdd
  have hrn_ne :
      ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' rnRiskBudget P α⁻¹).Nonempty :=
    ⟨∫ ω, Z ω ∂P, ⟨P, self_mem_rnRiskBudget P (one_le_inv₀ hα.1 |>.mpr hα.2), rfl⟩⟩
  exact csSup_le_csSup hkl_bdd hrn_ne (Set.image_mono (rnRiskBudget_subset_klRiskBudget P))

end EntropicValueAtRisk

/-! ### KL-chain inequality under bounded Radon–Nikodym derivative and `Fin 2` witnesses -/

section KlChainAndWitnesses

private lemma neg_mul_log_le_exp_neg_one {u : ℝ} (hu : 0 ≤ u) :
    -u * Real.log u ≤ Real.exp (-1) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [(Real.exp_pos _).le]
  · have h := Real.self_sub_one_le_mul_log (mul_pos hu_pos (Real.exp_pos 1)).le
    rw [Real.log_mul hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    have h2 := mul_le_mul_of_nonneg_right (by linarith : -1 ≤ u * Real.log u * Real.exp 1)
      (Real.exp_pos (-1)).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2; linarith

private lemma neg_sum_log_lt_le_exp_neg_one {Ω : Type*} [Fintype Ω]
    {ptilde p : Ω → ℝ} (hp : IsProbDist p)
    (S : Finset Ω) (hS : ∀ ω ∈ S, 0 < ptilde ω ∧ ptilde ω < p ω) :
    -∑ ω ∈ S, ptilde ω * Real.log (ptilde ω / p ω) ≤ Real.exp (-1) := by
  by_cases hSne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne; simp [hSne, (Real.exp_pos _).le]
  set U : ℝ := ∑ ω ∈ S, ptilde ω; set V : ℝ := ∑ ω ∈ S, p ω
  have hU_pos : 0 < U := Finset.sum_pos (fun ω hω ↦ (hS ω hω).1) hSne
  have hV_pos : 0 < V := Finset.sum_pos (fun ω hω ↦ (hS ω hω).1.trans (hS ω hω).2) hSne
  have hV_le : V ≤ 1 := hp.sum_eq_one ▸ Finset.sum_le_univ_sum_of_nonneg fun ω ↦ hp.nonneg ω
  have hpt_gibbs : ∀ ω ∈ S, ptilde ω - p ω * (U / V) ≤
      ptilde ω * Real.log (ptilde ω / p ω) - ptilde ω * Real.log (U / V) := fun ω hω ↦ by
    obtain ⟨hpt_ω, hlt_ω⟩ := hS ω hω; have hp_ω : 0 < p ω := hpt_ω.trans hlt_ω
    have hlog := Real.one_sub_inv_le_log_of_pos
      (div_pos (div_pos hpt_ω hp_ω) (div_pos hU_pos hV_pos))
    rw [Real.log_div (div_pos hpt_ω hp_ω).ne' (div_pos hU_pos hV_pos).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpt_ω.le
    rw [show ptilde ω * (1 - ((ptilde ω / p ω) / (U / V))⁻¹) = ptilde ω - p ω * (U / V) by
      field_simp [hpt_ω.ne', hp_ω.ne', hU_pos.ne', hV_pos.ne'], mul_sub] at hmul
    exact hmul
  have hsum_gibbs : U * Real.log (U / V) ≤ ∑ ω ∈ S, ptilde ω * Real.log (ptilde ω / p ω) := by
    have hsum := Finset.sum_le_sum hpt_gibbs
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    have hUV : U - V * (U / V) = 0 := by rw [mul_div_cancel₀ _ hV_pos.ne', sub_self]
    change U - V * (U / V) ≤ (∑ ω ∈ S, ptilde ω * Real.log (ptilde ω / p ω)) - U * Real.log (U / V)
      at hsum
    linarith
  have hlog_ge : Real.log U ≤ Real.log (U / V) := by
    rw [Real.log_div hU_pos.ne' hV_pos.ne']; linarith [Real.log_nonpos hV_pos.le hV_le]
  exact (neg_le_neg ((mul_le_mul_of_nonneg_left hlog_ge hU_pos.le).trans hsum_gibbs)).trans
    (by simpa [neg_mul] using neg_mul_log_le_exp_neg_one hU_pos.le)

/-- **KL-chain inequality under bounded Radon–Nikodym derivative**. -/
theorem finKlDiv_le_of_rn_le {Ω : Type*} [Fintype Ω] {q ptilde p : Ω → ℝ}
    (hq : IsProbDist q) (hpt : IsProbDist ptilde) (hp : IsProbDist p)
    (hqpt : ∀ ω, ptilde ω = 0 → q ω = 0) (hptp : ∀ ω, p ω = 0 → ptilde ω = 0)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hrn : ∀ ω, q ω ≤ α⁻¹ * ptilde ω) :
    finKlDiv q p ≤ -Real.log α + α⁻¹ * (finKlDiv ptilde p + Real.exp (-1)) := by
  classical
  have hαinv_nn : 0 ≤ α⁻¹ := inv_nonneg.mpr hα.1.le
  let S : Finset Ω := Finset.univ.filter (fun ω ↦ 0 < ptilde ω ∧ ptilde ω < p ω)
  have hsplit_q : finKlDiv q p =
      (∑ ω : Ω, if q ω = 0 then 0 else q ω * Real.log (q ω / ptilde ω)) +
        (∑ ω : Ω, if q ω = 0 then 0 else q ω * Real.log (ptilde ω / p ω)) := by
    rw [finKlDiv_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_; split_ifs with hq0
    · simp
    · have hp0 : p ω ≠ 0 := fun h ↦ hq0 (hqpt ω (hptp ω h))
      have hpt0 : ptilde ω ≠ 0 := fun h ↦ hq0 (hqpt ω h)
      rw [show q ω / p ω = (q ω / ptilde ω) * (ptilde ω / p ω) by field_simp [hpt0, hp0],
        Real.log_mul (div_ne_zero hq0 hpt0) (div_ne_zero hpt0 hp0), mul_add]
  have hfirst_le : (∑ ω : Ω, if q ω = 0 then 0 else q ω * Real.log (q ω / ptilde ω)) ≤
      -Real.log α := by
    rw [show -Real.log α = ∑ ω : Ω, q ω * (-Real.log α) by
      rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]]
    refine Finset.sum_le_sum fun ω _ ↦ ?_; split_ifs with hq0
    · simp [hq0]
    · have hq_pos : 0 < q ω := lt_of_le_of_ne (hq.nonneg ω) (Ne.symm hq0)
      have hpt_pos : 0 < ptilde ω :=
        lt_of_le_of_ne (hpt.nonneg ω) (Ne.symm (fun h ↦ hq0 (hqpt ω h)))
      have hlog : Real.log (q ω / ptilde ω) ≤ -Real.log α := by
        rw [← Real.log_inv]
        exact Real.log_le_log (div_pos hq_pos hpt_pos) ((div_le_iff₀ hpt_pos).mpr (hrn ω))
      exact mul_le_mul_of_nonneg_left hlog hq_pos.le
  have hsecond_le : (∑ ω : Ω, if q ω = 0 then 0 else q ω * Real.log (ptilde ω / p ω)) ≤
      α⁻¹ * finKlDiv ptilde p + α⁻¹ * (-∑ ω ∈ S, ptilde ω * Real.log (ptilde ω / p ω)) := by
    have hpt_le : ∀ ω : Ω,
        (if q ω = 0 then 0 else q ω * Real.log (ptilde ω / p ω)) ≤
          α⁻¹ * (if ptilde ω = 0 then 0 else ptilde ω * Real.log (ptilde ω / p ω)) -
            if ω ∈ S then α⁻¹ * (ptilde ω * Real.log (ptilde ω / p ω)) else 0 := fun ω ↦ by
      by_cases hmem : ω ∈ S
      · obtain ⟨hpt_pos, hlt⟩ := (Finset.mem_filter.mp hmem).2
        have hp_pos : 0 < p ω := hpt_pos.trans hlt
        have hlog_neg := Real.log_neg (div_pos hpt_pos hp_pos) ((div_lt_one hp_pos).mpr hlt)
        simp only [hmem, ite_true, hpt_pos.ne', ite_false, sub_self]
        split_ifs <;> [exact le_rfl; exact mul_nonpos_of_nonneg_of_nonpos (hq.nonneg ω) hlog_neg.le]
      · simp only [hmem, ite_false, sub_zero]
        by_cases hpt0 : ptilde ω = 0
        · simp [hpt0, hqpt ω hpt0]
        · have hpt_pos : 0 < ptilde ω := lt_of_le_of_ne (hpt.nonneg ω) (Ne.symm hpt0)
          have hp_le : p ω ≤ ptilde ω := by
            by_contra! hlt; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hpt_pos, hlt⟩)
          have hp_pos : 0 < p ω :=
            lt_of_le_of_ne (hp.nonneg ω) (Ne.symm (fun h ↦ hpt0 (hptp ω h)))
          have hlog_nn := Real.log_nonneg ((one_le_div hp_pos).mpr hp_le)
          simp only [hpt0, ite_false]; split_ifs
          · exact mul_nonneg hαinv_nn (mul_nonneg hpt_pos.le hlog_nn)
          · have h1 := mul_le_mul_of_nonneg_right (hrn ω) hlog_nn; linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦ hpt_le ω
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← finKlDiv_apply] at hsum
    have hS_sum : (∑ ω : Ω, if ω ∈ S then α⁻¹ * (ptilde ω * Real.log (ptilde ω / p ω)) else 0) =
        α⁻¹ * ∑ ω ∈ S, ptilde ω * Real.log (ptilde ω / p ω) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    rw [hS_sum] at hsum; linarith
  have hthird_le := mul_le_mul_of_nonneg_left
    (neg_sum_log_lt_le_exp_neg_one hp S fun ω hω ↦ (Finset.mem_filter.mp hω).2) hαinv_nn
  linarith

private lemma isProbDist_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbDist (fun i : Fin 2 ↦ if i = 0 then a else b) :=
  ⟨fun i ↦ by fin_cases i <;> simp [ha, hb], by rw [Fin.sum_univ_two]; simpa using hab⟩

private lemma finKlDiv_fin2 {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    finKlDiv (fun i : Fin 2 ↦ if i = 0 then a else b) (fun i : Fin 2 ↦ if i = 0 then c else d) =
      a * Real.log (a / c) + b * Real.log (b / d) := by
  rw [finKlDiv_apply, Fin.sum_univ_two]; simp [ha, hb]

/-- Positive witness for `ProbabilityTheory.finRnAmbiguitySet` on `Fin 2`. -/
theorem exists_mem_finRnAmbiguitySet_fin2 :
    ∃ p q : Fin 2 → ℝ, IsProbDist p ∧ q ∈ finRnAmbiguitySet p 2 :=
  ⟨fun _ ↦ 1 / 2, fun i ↦ if i = 0 then 1 else 0, ⟨fun _ ↦ by norm_num, by simp⟩,
    isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num),
    fun i ↦ by fin_cases i <;> norm_num⟩

/-- Negative witness for `ProbabilityTheory.finRnAmbiguitySet` on `Fin 2`. -/
theorem exists_notMem_finRnAmbiguitySet_fin2 :
    ∃ p q : Fin 2 → ℝ, IsProbDist p ∧ IsProbDist q ∧ q ∉ finRnAmbiguitySet p (3 / 2) :=
  ⟨fun _ ↦ 1 / 2, fun i ↦ if i = 0 then 1 else 0, ⟨fun _ ↦ by norm_num, by simp⟩,
    isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num),
    fun ⟨_, hle⟩ ↦ by have h0 := hle 0; norm_num at h0⟩

/-- Positive witness for `ProbabilityTheory.finKlAmbiguitySet` on `Fin 2`. -/
theorem exists_mem_finKlAmbiguitySet_fin2 :
    ∃ p q : Fin 2 → ℝ, IsProbDist p ∧ q ∈ finKlAmbiguitySet p 1 := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2; let q : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨p, q, ⟨fun _ ↦ by norm_num, by simp [p]⟩,
    isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num),
    fun i h ↦ by norm_num [p] at h, ?_⟩
  rw [finKlDiv_apply, Fin.sum_univ_two]
  have h1 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  simp only [q, p, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, add_zero, h1]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Negative witness for `ProbabilityTheory.finKlAmbiguitySet` on `Fin 2`. -/
theorem exists_notMem_finKlAmbiguitySet_fin2 :
    ∃ p q : Fin 2 → ℝ, IsProbDist p ∧ IsProbDist q ∧ q ∉ finKlAmbiguitySet p (1 / 2) := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2; let q : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨p, q, ⟨fun _ ↦ by norm_num, by simp [p]⟩,
    isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num), fun ⟨_, _, hkl⟩ ↦ ?_⟩
  rw [finKlDiv_apply, Fin.sum_univ_two] at hkl
  have h1 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  simp only [q, p, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, add_zero, h1] at hkl
  linarith [Real.self_sub_one_lt_mul_log (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)]

/-- Strict separation `finCVaR p (1 - 3 / 4) Z = 2 / 3 < finEVaR p (3 / 4) Z` on `Fin 2`. -/
theorem finCVaR_lt_finEVaR_fin2 :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2; let Z : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
    finCVaR p (1 - 3 / 4) Z = 2 / 3 ∧ finCVaR p (1 - 3 / 4) Z < finEVaR p (3 / 4) Z := by
  intro p Z
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hvar : finVaR p (1 - 3 / 4) Z = 0 := by
    rw [finVaR_def, show {η : ℝ | 1 - 3 / 4 ≤ finCdf p Z η} = Set.Ici 0 by
      ext η; simp only [Set.mem_ofPred_eq, Set.mem_Ici, finCdf_apply, Fin.sum_univ_two, p, Z]
      by_cases h0 : 0 ≤ η <;> by_cases h1 : 1 ≤ η <;> simp [h0, h1] <;> linarith, csInf_Ici]
  have hcvar : finCVaR p (1 - 3 / 4) Z = 2 / 3 := by
    rw [finCVaR_of_mem_Ioo p ⟨by norm_num, by norm_num⟩ Z, hvar, Fin.sum_univ_two]
    simp only [p, Z, Fin.isValue, CharP.cast_eq_zero, sub_zero, max_self, mul_zero,
      Fin.val_one, Nat.cast_one, zero_add]; norm_num
  refine ⟨hcvar, ?_⟩
  rw [hcvar, finEVaR_eq_sSup_finKlAmbiguitySet hp ⟨by norm_num, by norm_num⟩ Z]
  let q : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 10 else 7 / 10
  have hq := isProbDist_fin2 (a := 3 / 10) (b := 7 / 10) (by norm_num) (by norm_num) (by norm_num)
  have hkl : finKlDiv q p ≤ -Real.log (3 / 4) := by
    have hp_eq : p = fun i : Fin 2 ↦ if i = 0 then 1 / 2 else 1 / 2 := by ext i; fin_cases i <;> rfl
    rw [hp_eq, finKlDiv_fin2 (by norm_num) (by norm_num)]; norm_num only
    have hlog_le := Real.log_le_log (by positivity : 0 < (3 / 5 : ℝ) ^ 3 * (7 / 5 : ℝ) ^ 7)
      (by norm_num : (3 / 5 : ℝ) ^ 3 * (7 / 5 : ℝ) ^ 7 ≤ (4 / 3 : ℝ) ^ 10)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog_le
    rw [← Real.log_inv, show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
    push_cast at hlog_le; linarith
  have hbdd : BddAbove
      ((fun r : Fin 2 → ℝ ↦ ∑ ω, r ω * Z ω) '' finKlAmbiguitySet p (-Real.log (3 / 4))) :=
    ⟨1, by rintro _ ⟨r, ⟨hr, _⟩, rfl⟩; dsimp only; rw [Fin.sum_univ_two]
           simpa [Z] using hr.le_one 1⟩
  have hsum_q : ∑ ω : Fin 2, q ω * Z ω = 7 / 10 := by rw [Fin.sum_univ_two]; simp [q, Z]
  exact (by linarith : (2 / 3 : ℝ) < ∑ ω : Fin 2, q ω * Z ω).trans_le
    (le_csSup hbdd ⟨q, ⟨hq, fun i h ↦ by norm_num [p] at h, hkl⟩, rfl⟩)

/-- Sharpness witness for `ProbabilityTheory.finKlDiv_le_of_rn_le` on `Fin 2`. -/
theorem exists_finKlDiv_gt_neg_log_add_inv_mul :
    ∃ (p ptilde q : Fin 2 → ℝ) (α : ℝ),
      IsProbDist p ∧ IsProbDist ptilde ∧ IsProbDist q ∧
      α ∈ Set.Ioc (0 : ℝ) 1 ∧ (∀ ω, q ω ≤ α⁻¹ * ptilde ω) ∧
      -Real.log α + α⁻¹ * finKlDiv ptilde p < finKlDiv q p := by
  let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 99 / 100 else 1 / 100
  let ptilde : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 / 5 else 1 / 5
  let q : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1; let α : ℝ := 1 / 5
  refine ⟨p, ptilde, q, α, isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num),
    isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num),
    isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num), ⟨by norm_num, by norm_num⟩,
    fun i ↦ by fin_cases i <;> norm_num [p, ptilde, q, α], ?_⟩
  have hkl_q : finKlDiv q p = Real.log 100 := by rw [finKlDiv_apply, Fin.sum_univ_two]; simp [q, p]
  have hkl_pt :
      finKlDiv ptilde p = (4 / 5 : ℝ) * Real.log (80 / 99) + (1 / 5 : ℝ) * Real.log 20 := by
    rw [finKlDiv_fin2 (by norm_num) (by norm_num)]; norm_num
  have h_lhs : -Real.log α + α⁻¹ * finKlDiv ptilde p =
      Real.log (5 * ((80 / 99 : ℝ) ^ 4 * 20)) := by
    rw [← Real.log_inv, show α⁻¹ = 5 by norm_num [α], hkl_pt,
      show (5 : ℝ) * ((4 / 5 : ℝ) * Real.log (80 / 99) + (1 / 5 : ℝ) * Real.log 20) =
        Real.log ((80 / 99 : ℝ) ^ 4 * 20) by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring,
      ← Real.log_mul (by positivity) (by positivity)]
  rw [hkl_q, h_lhs]; exact Real.log_lt_log (by positivity) (by norm_num)

end KlChainAndWitnesses
end ProbabilityTheory
