module

public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Probability.Decision.RiskMeasure

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral

/-!
# First-Order Stochastic Dominance, Mean-Variance Risk, and Disutility Risk Measures

This module extends `PaperLib.Probability.Decision.RiskMeasure` with:

1. **First-order stochastic dominance monotonicity** for Value-at-Risk and Expected Shortfall
   ($\mathrm{CVaR}$), bridging `ProbabilityTheory.IsStochasticallyDominated` to quantile
   inequalities, tail-probability inequalities, and almost-sure dominance.
2. **Conditional tail-expectation and endpoint-limit theorems** for Expected Shortfall
   ($\mathrm{CVaR}$): exact tail-average representation at atomless quantiles, $\alpha \to 0^+$
   convergence to the expectation, and $\alpha \to 1^-$ convergence to the essential supremum.
3. **Mean-variance risk functional** `ProbabilityTheory.meanVarianceRisk` and
   `ProbabilityTheory.rvMeanVarianceRisk`, establishing convexity for $\lambda \ge 0$,
   cash-translation equivariance, quadratic scaling, and sharp finite counterexamples showing
   failure of monotonicity and positive homogeneity for every $\lambda > 0$.
4. **Disutility (optimized certainty equivalent) risk functional**
   `ProbabilityTheory.disutilityObj`, `ProbabilityTheory.disutilityRisk`, and
   `ProbabilityTheory.rvDisutilityRisk`, establishing translation invariance, monotonicity under
   both almost-sure dominance and first-order stochastic dominance, convexity, conditional positive
   homogeneity, exact specialization to Expected Shortfall ($\mathrm{CVaR}$) and entropic risk, and
   sharp counterexamples to positive homogeneity for non-homogeneous disutilities.

## Main declarations

* `ProbabilityTheory.isStochasticallyDominated_iff_quantile_le`,
  `ProbabilityTheory.IsStochasticallyDominated.valueAtRisk_le`,
  `ProbabilityTheory.IsStochasticallyDominated.expectedShortfall_le`,
  `ProbabilityTheory.rvValueAtRisk_le_of_isStochasticallyDominated`,
  `ProbabilityTheory.rvExpectedShortfall_le_of_isStochasticallyDominated`: first-order stochastic
  dominance calculus for Value-at-Risk and Expected Shortfall.
* `ProbabilityTheory.expectedShortfall_eq_tail_integral`,
  `ProbabilityTheory.expectedShortfall_eq_cond_tail_integral`,
  `ProbabilityTheory.rvExpectedShortfall_eq_tail_integral`,
  `ProbabilityTheory.rvExpectedShortfall_eq_cond_tail_integral`,
  `ProbabilityTheory.tendsto_expectedShortfall_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_expectedShortfall_nhdsLT_one_of_ae_le_of_cdf_lt_one`: conditional tail
  expectation representation and endpoint limits of Expected Shortfall.
* `ProbabilityTheory.meanVarianceRisk`, `ProbabilityTheory.rvMeanVarianceRisk`,
  `ProbabilityTheory.rvMeanVarianceRisk_add_const`,
  `ProbabilityTheory.rvMeanVarianceRisk_const_smul`,
  `ProbabilityTheory.rvMeanVarianceRisk_convex_le`,
  `ProbabilityTheory.rvMeanVarianceRisk_not_monotone_fin2`,
  `ProbabilityTheory.rvMeanVarianceRisk_not_posHom_fin2`: mean-variance risk functional and its
  convexity, cash-translation equivariance, and counterexamples to monotonicity and homogeneity.
* `ProbabilityTheory.disutilityObj`, `ProbabilityTheory.disutilityRisk`,
  `ProbabilityTheory.rvDisutilityRisk`, `ProbabilityTheory.rvDisutilityRisk_add_const`,
  `ProbabilityTheory.rvDisutilityRisk_mono_ae`,
  `ProbabilityTheory.rvDisutilityRisk_le_of_isStochasticallyDominated`,
  `ProbabilityTheory.rvDisutilityRisk_convex_le`,
  `ProbabilityTheory.rvDisutilityRisk_const_mul_of_posHom`,
  `ProbabilityTheory.rvDisutilityRisk_cvarDisutility_eq_rvExpectedShortfall`,
  `ProbabilityTheory.rvDisutilityRisk_expSubId_eq_entropicRisk`,
  `ProbabilityTheory.rvDisutilityRisk_expSubId_not_posHom_fin2`: disutility risk measures,
  coherence/convexity properties, CVaR specialization, and non-homogeneity counterexamples.

## References

* Joshua L. Pulsipher, Benjamin R. Davidson, Victor M. Zavala, *New Measures for Shaping
  Trajectories in Dynamic Optimization*, arXiv:2110.07041 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### First-Order Stochastic Dominance Monotonicity and CVaR Limits -/

section StochasticDominanceRisk

/-- On `ℝ`, first-order stochastic dominance `IsStochasticallyDominated μ ν` is equivalent to
pointwise quantile dominance `μ.quantile u ≤ ν.quantile u` on `(0, 1)`. -/
theorem isStochasticallyDominated_iff_quantile_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsStochasticallyDominated μ ν ↔ ∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.quantile u ≤ ν.quantile u := by
  rw [isStochasticallyDominated_iff_cdf_le, Measure.cdf_le_iff_quantile_le]
  exact ⟨fun h u hu ↦ h u hu.1 hu.2, fun h u hu0 hu1 ↦ h u ⟨hu0, hu1⟩⟩

/-- Value-at-Risk is monotone with respect to first-order stochastic dominance at interior levels
`α ∈ Set.Ioo 0 1`. -/
theorem IsStochasticallyDominated.valueAtRisk_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : IsStochasticallyDominated μ ν) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    valueAtRisk μ α ≤ valueAtRisk ν α := by
  rw [valueAtRisk_apply, valueAtRisk_apply]
  exact (isStochasticallyDominated_iff_quantile_le μ ν).mp h α hα

/-- Expected Shortfall (`CVaR`) is monotone with respect to first-order stochastic dominance on
`Set.Ico 0 1` when both laws have finite first moment. -/
theorem IsStochasticallyDominated.expectedShortfall_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : IsStochasticallyDominated μ ν) (hμ : Integrable id μ) (hν : Integrable id ν)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    expectedShortfall μ α ≤ expectedShortfall ν α := by
  have hq : ∀ u ∈ Ioo α 1, μ.quantile u ≤ ν.quantile u := fun u hu ↦
    (isStochasticallyDominated_iff_quantile_le μ ν).mp h u ⟨hα.1.trans_lt hu.1, hu.2⟩
  have hμq : IntegrableOn μ.quantile (Ioo α 1) :=
    ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set (Ioo_subset_Ioo hα.1 le_rfl)
  have hνq : IntegrableOn ν.quantile (Ioo α 1) :=
    ((Measure.integrableOn_quantile_iff ν).mpr hν).mono_set (Ioo_subset_Ioo hα.1 le_rfl)
  rw [expectedShortfall_apply, expectedShortfall_apply]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hμq hνq measurableSet_Ioo hq) (inv_nonneg.mpr (sub_pos.mpr hα.2).le)

/-- First-order stochastic dominance of pushforward laws on a probability space is equivalent to
upper-tail probability dominance `P.real {ω | c < X ω} ≤ P.real {ω | c < Y ω}` for all `c : ℝ`. -/
theorem isStochasticallyDominated_map_iff_measureReal_Ioi_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    IsStochasticallyDominated (P.map X) (P.map Y) ↔
      ∀ c : ℝ, P.real {ω | c < X ω} ≤ P.real {ω | c < Y ω} := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  let _ : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  rw [isStochasticallyDominated_iff_Ioi_le]
  refine forall_congr' fun c ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable hY measurableSet_Ioi]
  have hpreX : X ⁻¹' Ioi c = {ω | c < X ω} := rfl
  have hpreY : Y ⁻¹' Ioi c = {ω | c < Y ω} := rfl
  rw [hpreX, hpreY, measureReal_def, measureReal_def,
    ENNReal.toReal_le_toReal (measure_ne_top P _) (measure_ne_top P _)]

/-- Almost-everywhere dominance `X ≤ᵐ[P] Y` implies first-order stochastic dominance of pushforward
laws. -/
theorem isStochasticallyDominated_map_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : X ≤ᵐ[P] Y) :
    IsStochasticallyDominated (P.map X) (P.map Y) := by
  rw [isStochasticallyDominated_map_iff_measureReal_Ioi_le P hX hY]
  intro c
  rw [measureReal_def, measureReal_def,
    ENNReal.toReal_le_toReal (measure_ne_top P _) (measure_ne_top P _)]
  exact measure_mono_ae (hXY.mono fun ω hω hc ↦ lt_of_lt_of_le hc hω)

/-- Random-variable Value-at-Risk is monotone under first-order stochastic dominance at levels
`α ∈ Set.Ioo 0 1`. -/
theorem rvValueAtRisk_le_of_isStochasticallyDominated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (h : IsStochasticallyDominated (P.map X) (P.map Y)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    rvValueAtRisk P α X ≤ rvValueAtRisk P α Y := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  let _ : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  rw [rvValueAtRisk_apply, rvValueAtRisk_apply]
  exact h.valueAtRisk_le hα

/-- Random-variable Expected Shortfall (`CVaR`) is monotone under first-order stochastic dominance
on `Set.Ico 0 1` for integrable random variables. -/
theorem rvExpectedShortfall_le_of_isStochasticallyDominated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P)
    (h : IsStochasticallyDominated (P.map X) (P.map Y)) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    rvExpectedShortfall P α X ≤ rvExpectedShortfall P α Y := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  rw [rvExpectedShortfall_apply, rvExpectedShortfall_apply]
  exact h.expectedShortfall_le
    ((integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX)
    ((integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY) hα

end StochasticDominanceRisk

section ExpectedShortfallTailAndLimits

private lemma Ioi_ae_eq_Ici_of_singleton {μ : Measure ℝ} {q : ℝ} (hq : μ {q} = 0) :
    (Ioi q : Set ℝ) =ᵐ[μ] Ici q := by
  change ∀ᵐ x ∂μ, x ∈ Ioi q ↔ x ∈ Ici q
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ (x ∈ Ioi q ↔ x ∈ Ici q)} ⊆ {q} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    rcases lt_trichotomy x q with hlt | heq | hgt
    · exact absurd ⟨fun h ↦ False.elim (hlt.not_gt h), fun h ↦ False.elim (hlt.not_ge h)⟩ hx
    · exact heq
    · exact absurd ⟨fun _ ↦ hgt.le, fun _ ↦ hgt⟩ hx
  exact measure_mono_null hsub hq

private lemma Iio_ae_eq_Iic_of_singleton {μ : Measure ℝ} {q : ℝ} (hq : μ {q} = 0) :
    (Iio q : Set ℝ) =ᵐ[μ] Iic q := by
  change ∀ᵐ x ∂μ, x ∈ Iio q ↔ x ∈ Iic q
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ (x ∈ Iio q ↔ x ∈ Iic q)} ⊆ {q} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    rcases lt_trichotomy x q with hlt | heq | hgt
    · exact absurd ⟨fun _ ↦ hlt.le, fun _ ↦ hlt⟩ hx
    · exact heq
    · exact absurd ⟨fun h ↦ False.elim (hgt.not_gt h), fun h ↦ False.elim (hgt.not_ge h)⟩ hx
  exact measure_mono_null hsub hq

private lemma measureReal_Ici_valueAtRisk_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hnoatom : μ {valueAtRisk μ α} = 0) :
    μ.real (Ici (valueAtRisk μ α)) = 1 - α := by
  have hnoatom' : μ {μ.quantile α} = 0 := by simpa only [valueAtRisk_apply] using hnoatom
  have hcdf_le : cdf μ (μ.quantile α) ≤ α := by
    rw [cdf_eq_real,
      ← measureReal_congr (Iio_ae_eq_Iic_of_singleton (q := μ.quantile α) hnoatom')]
    exact Measure.measureReal_Iio_quantile_le μ hα.1
  have hcdf_eq : cdf μ (μ.quantile α) = α := le_antisymm hcdf_le (Measure.le_cdf_quantile μ hα.2)
  rw [valueAtRisk_apply,
    ← measureReal_congr (Ioi_ae_eq_Ici_of_singleton (q := μ.quantile α) hnoatom'),
    Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_eq]

/-- **Conditional tail-expectation formula for Expected Shortfall**: when `μ` has finite first
moment and assigns zero mass to `{valueAtRisk μ α}`, `expectedShortfall μ α` equals
`(1 - α)⁻¹ * ∫ x in Ici (valueAtRisk μ α), x ∂μ`. -/
theorem expectedShortfall_eq_tail_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hnoatom : μ {valueAtRisk μ α} = 0) :
    expectedShortfall μ α = (1 - α)⁻¹ * ∫ x in Set.Ici (valueAtRisk μ α), x ∂μ := by
  set q := valueAtRisk μ α
  have hint : Integrable (fun x : ℝ ↦ max (x - q) 0) μ := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hμ q
  have hcompl : ∫ x in (Ici q)ᶜ, max (x - q) 0 ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [mem_compl_iff, mem_Ici, not_le] at hx
    exact max_eq_right (sub_nonpos.mpr hx.le)
  have hci : ∫ x in Ici q, max (x - q) 0 ∂μ = ∫ x in Ici q, (x - q) ∂μ :=
    setIntegral_congr_fun measurableSet_Ici fun x hx ↦ max_eq_left (sub_nonneg.mpr hx)
  have hid_on : IntegrableOn (fun x : ℝ ↦ x) (Ici q) μ := hμ.integrableOn
  have hsplit : ∫ x, max (x - q) 0 ∂μ = (∫ x in Ici q, x ∂μ) - q * (1 - α) := by
    rw [← integral_add_compl measurableSet_Ici hint, hcompl, add_zero, hci,
      integral_sub hid_on (integrableOn_const (by simp)), setIntegral_const,
      measureReal_Ici_valueAtRisk_eq hα hnoatom, smul_eq_mul, mul_comm q (1 - α)]
  rw [← rockafellarUryasevObj_valueAtRisk hμ hα, rockafellarUryasevObj_apply, hsplit]
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα.2).ne'
  field_simp [h1α]
  ring

/-- **Conditional expectation form of Expected Shortfall**: when `μ` has finite first moment and
assigns zero mass to `{valueAtRisk μ α}`, `expectedShortfall μ α` equals
`(μ.real (Ici (valueAtRisk μ α)))⁻¹ * ∫ x in Ici (valueAtRisk μ α), x ∂μ`. -/
theorem expectedShortfall_eq_cond_tail_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hnoatom : μ {valueAtRisk μ α} = 0) :
    expectedShortfall μ α =
      (μ.real (Set.Ici (valueAtRisk μ α)))⁻¹ * ∫ x in Set.Ici (valueAtRisk μ α), x ∂μ := by
  rw [expectedShortfall_eq_tail_integral hμ hα hnoatom, measureReal_Ici_valueAtRisk_eq hα hnoatom]

/-- **Tail-integral representation for random-variable Expected Shortfall** when `X` has no atom at
its `α`-quantile. -/
theorem rvExpectedShortfall_eq_tail_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hnoatom : P {ω | X ω = rvValueAtRisk P α X} = 0) :
    rvExpectedShortfall P α X =
      (1 - α)⁻¹ * ∫ ω in {ω | rvValueAtRisk P α X ≤ X ω}, X ω ∂P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hmap_id : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hq : rvValueAtRisk P α X = valueAtRisk (P.map X) α := rvValueAtRisk_apply P α X
  have hmap_sing : (P.map X) {valueAtRisk (P.map X) α} = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton _), ← hq]
    exact hnoatom
  have hset : ∫ x in Ici (valueAtRisk (P.map X) α), x ∂(P.map X) =
      ∫ ω in {ω | rvValueAtRisk P α X ≤ X ω}, X ω ∂P := by
    simpa [Set.preimage, mem_Ici, hq] using
      (setIntegral_map measurableSet_Ici aestronglyMeasurable_id hX.aemeasurable)
  rw [rvExpectedShortfall_apply, expectedShortfall_eq_tail_integral hmap_id hα hmap_sing, hset]

/-- **Conditional tail-expectation formula for random-variable Expected Shortfall** when `X` has
no atom at its `α`-quantile. -/
theorem rvExpectedShortfall_eq_cond_tail_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hnoatom : P {ω | X ω = rvValueAtRisk P α X} = 0) :
    rvExpectedShortfall P α X =
      (P.real {ω | rvValueAtRisk P α X ≤ X ω})⁻¹ *
        ∫ ω in {ω | rvValueAtRisk P α X ≤ X ω}, X ω ∂P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hq : rvValueAtRisk P α X = valueAtRisk (P.map X) α := rvValueAtRisk_apply P α X
  have hmap_sing : (P.map X) {valueAtRisk (P.map X) α} = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton _), ← hq]
    exact hnoatom
  have hreal : P.real {ω | rvValueAtRisk P α X ≤ X ω} = 1 - α := by
    simpa [measureReal_def, Set.preimage, mem_Ici, hq,
      Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici] using
      measureReal_Ici_valueAtRisk_eq hα hmap_sing
  rw [rvExpectedShortfall_eq_tail_integral hX hα hnoatom, hreal]

/-- **Lower-endpoint limit of Expected Shortfall**: as `α → 0⁺`, `expectedShortfall μ α` converges
to the expectation `∫ x, x ∂μ`. -/
theorem tendsto_expectedShortfall_nhdsGT_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Tendsto (expectedShortfall μ) (𝓝[>] 0) (𝓝 (∫ x, x ∂μ)) := by
  have hlim_int : Tendsto (fun α : ℝ ↦ ∫ u in Ioo α 1, μ.quantile u)
      (𝓝[>] 0) (𝓝 (∫ u in Ioo 0 1, μ.quantile u)) := by
    have hdom : Tendsto (fun α : ℝ ↦ ∫ u in Ioo 0 1, (Ioo α 1).indicator μ.quantile u)
        (𝓝[>] 0) (𝓝 (∫ u in Ioo 0 1, μ.quantile u)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (F := fun α u ↦ (Ioo α 1).indicator μ.quantile u) (bound := fun u ↦ ‖μ.quantile u‖)
        (Eventually.of_forall fun α ↦
          ((Measure.measurable_quantile μ).indicator measurableSet_Ioo).aestronglyMeasurable)
        (Eventually.of_forall fun α ↦ ae_of_all _ fun u ↦ norm_indicator_le_norm_self _ _)
        ((Measure.integrableOn_quantile_iff μ).mpr hμ).norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with α hα
      exact (indicator_of_mem (s := Ioo α 1) ⟨hα.2, hu.2⟩ _).symm
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo hα.1.le le_rfl)]
  have hlim_inv : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ (1 - α)⁻¹) 0 := by fun_prop (disch := norm_num)
    simpa only [ContinuousWithinAt, sub_zero, inv_one] using hcont.continuousWithinAt (s := Ioi 0)
  have hprod := hlim_inv.mul hlim_int
  rw [one_mul, Measure.setIntegral_quantile_eq_integral] at hprod
  exact hprod.congr fun α ↦ (expectedShortfall_apply μ α).symm

/-- **Upper-endpoint limit of Expected Shortfall**: if `x ≤ M` holds `μ`-almost everywhere and
`cdf μ x < 1` for every `x < M`, then `expectedShortfall μ α` converges to `M` as `α → 1⁻`. -/
theorem tendsto_expectedShortfall_nhdsLT_one_of_ae_le_of_cdf_lt_one
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) {M : ℝ}
    (hbound : ∀ᵐ x ∂μ, x ≤ M) (hlt : ∀ x < M, cdf μ x < 1) :
    Tendsto (expectedShortfall μ) (𝓝[<] 1) (𝓝 M) := by
  have hlim_q : Tendsto μ.quantile (𝓝[<] 1) (𝓝 M) :=
    EReal.tendsto_coe.mp (Measure.tendsto_quantile_nhdsLT_one_of_ae_le_of_cdf_lt_one μ hbound hlt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_q tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
    simpa only [valueAtRisk_apply] using valueAtRisk_le_expectedShortfall hμ hα
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    have hq_int : IntegrableOn μ.quantile (Ioo α 1) :=
      ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set (Ioo_subset_Ioo hα.1.le le_rfl)
    have hmono : ∫ u in Ioo α 1, μ.quantile u ≤ ∫ u in Ioo α 1, (M : ℝ) :=
      setIntegral_mono_on hq_int (integrableOn_const (by simp)) measurableSet_Ioo fun u hu ↦
        ordConnected_Iic.quantile_mem hbound (hα.1.trans hu.1) hu.2
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal h1α.le,
      smul_eq_mul] at hmono
    rw [expectedShortfall_apply]
    exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr h1α.le)).trans_eq
      (inv_mul_cancel_left₀ h1α.ne' M)

end ExpectedShortfallTailAndLimits

/-! ### Mean-Variance Risk Functional -/

section MeanVarianceRisk

/-- **Mean-variance risk functional** of a Borel measure `μ` on `ℝ` with tradeoff parameter
`lam : ℝ`: `∫ x, x ∂μ + lam * ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ`. -/
@[expose] noncomputable def meanVarianceRisk (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  (∫ x, x ∂μ) + lam * ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ

/-- Definitional equality for `ProbabilityTheory.meanVarianceRisk`. -/
lemma meanVarianceRisk_def (μ : Measure ℝ) (lam : ℝ) :
    meanVarianceRisk μ lam = (∫ x, x ∂μ) + lam * ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.meanVarianceRisk`. -/
lemma meanVarianceRisk_apply (μ : Measure ℝ) (lam : ℝ) :
    meanVarianceRisk μ lam = (∫ x, x ∂μ) + lam * ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ := rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Random-variable mean-variance risk functional** on `(Ω, P)` with tradeoff parameter
`lam : ℝ`. -/
@[expose] noncomputable def rvMeanVarianceRisk (P : Measure Ω) (lam : ℝ) (X : Ω → ℝ) : ℝ :=
  (∫ ω, X ω ∂P) + lam * ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P

/-- Definitional equality for `ProbabilityTheory.rvMeanVarianceRisk`. -/
lemma rvMeanVarianceRisk_def (P : Measure Ω) (lam : ℝ) :
    rvMeanVarianceRisk P lam =
      fun X ↦ (∫ ω, X ω ∂P) + lam * ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P := rfl

/-- Pointwise evaluation of `ProbabilityTheory.rvMeanVarianceRisk`. -/
lemma rvMeanVarianceRisk_apply (P : Measure Ω) (lam : ℝ) (X : Ω → ℝ) :
    rvMeanVarianceRisk P lam X = (∫ ω, X ω ∂P) + lam * ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P := rfl

/-- `rvMeanVarianceRisk` coincides with `meanVarianceRisk` of the pushforward law `P.map X` for
every almost-everywhere measurable real random variable `X`. -/
theorem rvMeanVarianceRisk_eq_meanVarianceRisk_map (P : Measure Ω) (lam : ℝ)
    {X : Ω → ℝ} (hX : AEMeasurable X P) :
    rvMeanVarianceRisk P lam X = meanVarianceRisk (P.map X) lam := by
  have hm : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hX aestronglyMeasurable_id
  have hv : ∫ x, (x - ∫ ω', X ω' ∂P) ^ 2 ∂(P.map X) =
      ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P :=
    integral_map hX (Continuous.aestronglyMeasurable (by fun_prop))
  rw [rvMeanVarianceRisk_apply, meanVarianceRisk_apply, hm, hv]

/-- `rvMeanVarianceRisk` is invariant under `P`-almost-everywhere equality. -/
theorem rvMeanVarianceRisk_congr_ae {P : Measure Ω} (lam : ℝ) {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    rvMeanVarianceRisk P lam X = rvMeanVarianceRisk P lam Y := by
  have hm : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P := integral_congr_ae hXY
  have hv : ∫ ω, (X ω - ∫ ω', Y ω' ∂P) ^ 2 ∂P = ∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ 2 ∂P :=
    integral_congr_ae (hXY.mono fun ω hω ↦ by dsimp only; rw [hω])
  rw [rvMeanVarianceRisk_apply, rvMeanVarianceRisk_apply, hm, hv]

/-- Mean-variance risk of the zero random variable vanishes. -/
theorem rvMeanVarianceRisk_zero (P : Measure Ω) (lam : ℝ) :
    rvMeanVarianceRisk P lam 0 = 0 := by
  simp [rvMeanVarianceRisk_apply]

/-- Mean-variance risk of a deterministic constant `c` on a probability space equals `c`. -/
theorem rvMeanVarianceRisk_const (P : Measure Ω) [IsProbabilityMeasure P]
    (lam c : ℝ) : rvMeanVarianceRisk P lam (fun _ ↦ c) = c := by
  simp [rvMeanVarianceRisk_apply]

/-- **Cash-translation equivariance of mean-variance risk** for integrable `X`. -/
theorem rvMeanVarianceRisk_add_const {P : Measure Ω} [IsProbabilityMeasure P] (lam : ℝ)
    {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    rvMeanVarianceRisk P lam (fun ω ↦ X ω + c) = rvMeanVarianceRisk P lam X + c := by
  have hm : ∫ ω, (X ω + c) ∂P = (∫ ω, X ω ∂P) + c := by
    rw [integral_add hX (integrable_const c), integral_const, probReal_univ, one_smul]
  have hv : ∫ ω, (X ω + c - ((∫ ω', X ω' ∂P) + c)) ^ 2 ∂P =
      ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    ring
  rw [rvMeanVarianceRisk_apply, rvMeanVarianceRisk_apply, hm, hv]
  ring

/-- **Quadratic scaling of mean-variance risk**: scaling `X` by `c` scales the mean linearly and
the variance quadratically. -/
theorem rvMeanVarianceRisk_const_smul (P : Measure Ω) (lam c : ℝ) (X : Ω → ℝ) :
    rvMeanVarianceRisk P lam (c • X) =
      c * (∫ ω, X ω ∂P) + lam * c ^ 2 * ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P := by
  have hm : ∫ ω, (c • X) ω ∂P = c * ∫ ω, X ω ∂P := by
    simpa only [Pi.smul_apply, smul_eq_mul] using integral_const_mul c X
  have hv : ∫ ω, ((c • X) ω - c * ∫ ω', X ω' ∂P) ^ 2 ∂P =
      c ^ 2 * ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P := by
    have hpt : (fun ω ↦ ((c • X) ω - c * ∫ ω', X ω' ∂P) ^ 2) =
        fun ω ↦ c ^ 2 * (X ω - ∫ ω', X ω' ∂P) ^ 2 := by
      ext ω
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hpt, integral_const_mul]
  rw [rvMeanVarianceRisk_apply, hm, hv]
  ring

/-- **Convexity of mean-variance risk** on `L²(P)` for every `lam ≥ 0`. -/
theorem rvMeanVarianceRisk_convex_le {P : Measure Ω} [IsFiniteMeasure P]
    {lam : ℝ} (hlam : 0 ≤ lam) {X Y : Ω → ℝ} (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rvMeanVarianceRisk P lam ((1 - t) • X + t • Y) ≤
      (1 - t) * rvMeanVarianceRisk P lam X + t * rvMeanVarianceRisk P lam Y := by
  have hX1 : Integrable X P := hX2.integrable one_le_two
  have hY1 : Integrable Y P := hY2.integrable one_le_two
  set mX := ∫ ω, X ω ∂P
  set mY := ∫ ω, Y ω ∂P
  set Z : Ω → ℝ := (1 - t) • X + t • Y
  have hmZ : ∫ ω, Z ω ∂P = (1 - t) * mX + t * mY := by
    have hadd : Z = fun ω ↦ (1 - t) * X ω + t * Y ω := rfl
    rw [hadd, integral_add (hX1.const_mul (1 - t)) (hY1.const_mul t),
      integral_const_mul, integral_const_mul]
  have hv_int : ∀ W : Ω → ℝ, MemLp W 2 P → Integrable (fun ω ↦ (W ω - ∫ ω', W ω' ∂P) ^ 2) P :=
    fun W hW ↦ (hW.sub (memLp_const _)).integrable_sq
  have hZ2 : MemLp Z 2 P := (hX2.const_smul (1 - t)).add (hY2.const_smul t)
  have hpt : ∀ ω, (Z ω - ((1 - t) * mX + t * mY)) ^ 2 ≤
      (1 - t) * (X ω - mX) ^ 2 + t * (Y ω - mY) ^ 2 := fun ω ↦ by
    have hlin : Z ω - ((1 - t) * mX + t * mY) = (1 - t) * (X ω - mX) + t * (Y ω - mY) := by
      simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1), sq_nonneg ((X ω - mX) - (Y ω - mY))]
  have hint : ∫ ω, (Z ω - ((1 - t) * mX + t * mY)) ^ 2 ∂P ≤
      (1 - t) * (∫ ω, (X ω - mX) ^ 2 ∂P) + t * (∫ ω, (Y ω - mY) ^ 2 ∂P) := by
    have h1 : Integrable (fun ω ↦ (Z ω - ((1 - t) * mX + t * mY)) ^ 2) P := by
      simpa only [hmZ] using hv_int Z hZ2
    have h2 : Integrable (fun ω ↦ (1 - t) * (X ω - mX) ^ 2 + t * (Y ω - mY) ^ 2) P :=
      ((hv_int X hX2).const_mul (1 - t)).add ((hv_int Y hY2).const_mul t)
    have h2eq : ∫ ω, ((1 - t) * (X ω - mX) ^ 2 + t * (Y ω - mY) ^ 2) ∂P =
        (1 - t) * (∫ ω, (X ω - mX) ^ 2 ∂P) + t * (∫ ω, (Y ω - mY) ^ 2 ∂P) := by
      rw [integral_add ((hv_int X hX2).const_mul (1 - t)) ((hv_int Y hY2).const_mul t),
        integral_const_mul, integral_const_mul]
    exact (integral_mono h1 h2 hpt).trans_eq h2eq
  rw [rvMeanVarianceRisk_apply, rvMeanVarianceRisk_apply, rvMeanVarianceRisk_apply, hmZ]
  nlinarith [hlam]

/-- **Failure of monotonicity for mean-variance risk** for every `lam > 0`: on `Fin 2` with
uniform probability measure, there exist `X ≤ Y` pointwise (hence also `Y` stochastically dominates
`X`) such that `rvMeanVarianceRisk P lam Y < rvMeanVarianceRisk P lam X`. -/
theorem rvMeanVarianceRisk_not_monotone_fin2 {lam : ℝ} (hlam : 0 < lam) :
    let P := uniformOn (Set.univ : Set (Fin 2))
    ∃ X Y : Fin 2 → ℝ, (∀ i, X i ≤ Y i) ∧
      rvMeanVarianceRisk P lam Y < rvMeanVarianceRisk P lam X := by
  intro P
  set M : ℝ := 4 / lam + 1
  have hM : 0 < M := by positivity
  refine ⟨fun i ↦ if i = 0 then 0 else M, fun _ ↦ M, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hM.le
    · exact le_rfl
  · have hmX : ∫ i, (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else M) i ∂P = M / 2 := by
      rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two]
      simp; ring
    have hvX : ∫ i, ((fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else M) i - M / 2) ^ 2 ∂P =
        M ^ 2 / 4 := by
      rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two]
      simp; ring
    have hX_val : rvMeanVarianceRisk P lam (fun i : Fin 2 ↦ if i = 0 then 0 else M) =
        M / 2 + lam * (M ^ 2 / 4) := by
      rw [rvMeanVarianceRisk_apply, hmX, hvX]
    have hY_val : rvMeanVarianceRisk P lam (fun _ : Fin 2 ↦ M) = M :=
      rvMeanVarianceRisk_const P lam M
    rw [hX_val, hY_val]
    have hlamM : 2 < lam * M := by
      have hne : lam ≠ 0 := hlam.ne'
      calc (2 : ℝ) < 4 + lam := by linarith
        _ = lam * (4 / lam + 1) := by field_simp [hne]
        _ = lam * M := rfl
    nlinarith [hM]

/-- **Failure of positive homogeneity for mean-variance risk** for every `lam > 0`. -/
theorem rvMeanVarianceRisk_not_posHom_fin2 {lam : ℝ} (hlam : 0 < lam) :
    let P := uniformOn (Set.univ : Set (Fin 2))
    let X : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    2 * rvMeanVarianceRisk P lam X < rvMeanVarianceRisk P lam ((2 : ℝ) • X) := by
  intro P X
  have hmX : ∫ i, X i ∂P = 1 / 2 := by
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two]
    simp [X]
  have hvX : ∫ i, (X i - 1 / 2) ^ 2 ∂P = 1 / 4 := by
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two]
    simp [X]; ring
  rw [rvMeanVarianceRisk_const_smul, rvMeanVarianceRisk_apply, hmX, hvX]
  linarith

end MeanVarianceRisk

/-! ### Disutility (Optimized Certainty Equivalent) Risk Measures -/

section DisutilityRisk

/-- Excess-disutility objective `η ↦ ∫ x, (x + g (x - η)) ∂μ` for a disutility function
`g : ℝ → ℝ`. -/
@[expose] noncomputable def disutilityObj (μ : Measure ℝ) (g : ℝ → ℝ) (η : ℝ) : ℝ :=
  ∫ x, (x + g (x - η)) ∂μ

/-- Definitional equality for `ProbabilityTheory.disutilityObj`. -/
lemma disutilityObj_def (μ : Measure ℝ) (g : ℝ → ℝ) :
    disutilityObj μ g = fun η ↦ ∫ x, (x + g (x - η)) ∂μ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.disutilityObj`. -/
lemma disutilityObj_apply (μ : Measure ℝ) (g : ℝ → ℝ) (η : ℝ) :
    disutilityObj μ g η = ∫ x, (x + g (x - η)) ∂μ := rfl

/-- **Disutility (optimized certainty equivalent) risk measure**
`sInf (Set.range (disutilityObj μ g))` for a Borel measure `μ` on `ℝ` and `g : ℝ → ℝ`. -/
@[expose] noncomputable def disutilityRisk (μ : Measure ℝ) (g : ℝ → ℝ) : ℝ :=
  sInf (Set.range (disutilityObj μ g))

/-- Definitional equality for `ProbabilityTheory.disutilityRisk`. -/
lemma disutilityRisk_def (μ : Measure ℝ) :
    disutilityRisk μ = fun g ↦ sInf (Set.range (disutilityObj μ g)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.disutilityRisk`. -/
lemma disutilityRisk_apply (μ : Measure ℝ) (g : ℝ → ℝ) :
    disutilityRisk μ g = sInf (Set.range (disutilityObj μ g)) := rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Random-variable disutility risk measure** on `(Ω, P)` with disutility `g : ℝ → ℝ`:
`sInf (Set.range fun η : ℝ ↦ ∫ ω, (X ω + g (X ω - η)) ∂P)`. -/
@[expose] noncomputable def rvDisutilityRisk (P : Measure Ω) (g : ℝ → ℝ) (X : Ω → ℝ) : ℝ :=
  sInf (Set.range fun η : ℝ ↦ ∫ ω, (X ω + g (X ω - η)) ∂P)

/-- Definitional equality for `ProbabilityTheory.rvDisutilityRisk`. -/
lemma rvDisutilityRisk_def (P : Measure Ω) (g : ℝ → ℝ) :
    rvDisutilityRisk P g =
      fun X ↦ sInf (Set.range fun η : ℝ ↦ ∫ ω, (X ω + g (X ω - η)) ∂P) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.rvDisutilityRisk`. -/
lemma rvDisutilityRisk_apply (P : Measure Ω) (g : ℝ → ℝ) (X : Ω → ℝ) :
    rvDisutilityRisk P g X = sInf (Set.range fun η : ℝ ↦ ∫ ω, (X ω + g (X ω - η)) ∂P) := rfl

/-- `rvDisutilityRisk P g X` equals `disutilityRisk (P.map X) g` whenever `X` is `P`-a.e.
measurable and `g` is measurable. -/
theorem rvDisutilityRisk_eq_disutilityRisk_map (P : Measure Ω) {g : ℝ → ℝ} (hg : Measurable g)
    {X : Ω → ℝ} (hX : AEMeasurable X P) :
    rvDisutilityRisk P g X = disutilityRisk (P.map X) g := by
  rw [rvDisutilityRisk_apply, disutilityRisk_apply]
  congr 1
  ext y
  refine exists_congr fun η ↦ ?_
  rw [disutilityObj_apply]
  have hm : ∫ x, (x + g (x - η)) ∂(P.map X) = ∫ ω, (X ω + g (X ω - η)) ∂P :=
    integral_map hX
      (measurable_id.add (hg.comp (measurable_id.sub_const η))).aestronglyMeasurable
  rw [hm]

/-- `rvDisutilityRisk` is invariant under `P`-almost-everywhere equality. -/
theorem rvDisutilityRisk_congr_ae {P : Measure Ω} (g : ℝ → ℝ) {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    rvDisutilityRisk P g X = rvDisutilityRisk P g Y := by
  rw [rvDisutilityRisk_apply, rvDisutilityRisk_apply]
  congr 1
  ext y
  refine exists_congr fun η ↦ ?_
  have hint : ∫ ω, (X ω + g (X ω - η)) ∂P = ∫ ω, (Y ω + g (Y ω - η)) ∂P :=
    integral_congr_ae (hXY.mono fun ω hω ↦ by dsimp only; rw [hω])
  dsimp only
  rw [hint]

/-- Any continuous function `g : ℝ → ℝ` composed with `ω ↦ X ω - η` is integrable on a finite
measure space whenever `X` is measurable and bounded. -/
theorem integrable_comp_sub_of_continuous_of_bdd {P : Measure Ω} [IsFiniteMeasure P]
    {g : ℝ → ℝ} (hg : Continuous g) {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) (η : ℝ) :
    Integrable (fun ω ↦ g (X ω - η)) P := by
  rcases hX_bdd with ⟨M, hXM⟩
  have hcomp : IsCompact (Icc (-M - η) (M - η)) := isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.bddAbove_image hg.abs.continuousOn
  refine .of_bound (hg.measurable.comp (hX_meas.sub_const η)).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ ?_)
  have hmem : X ω - η ∈ Icc (-M - η) (M - η) := by
    have habs := abs_le.mp (hXM ω)
    exact ⟨by linarith, by linarith⟩
  simpa only [Real.norm_eq_abs] using hC (mem_image_of_mem (fun x ↦ |g x|) hmem)

/-- Boundedness below of the excess-disutility objective range when `g` is bounded below. -/
theorem bddBelow_range_rvDisutilityRisk {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_bdd : BddBelow (Set.range g)) {X : Ω → ℝ} (hX : Integrable X P)
    (hgX : ∀ η, Integrable (fun ω ↦ g (X ω - η)) P) :
    BddBelow (Set.range fun η : ℝ ↦ ∫ ω, (X ω + g (X ω - η)) ∂P) := by
  obtain ⟨c₀, hc₀⟩ := hg_bdd
  refine ⟨(∫ ω, X ω ∂P) + c₀, ?_⟩
  rintro _ ⟨η, rfl⟩
  have hle : ∫ ω, (X ω + c₀) ∂P ≤ ∫ ω, (X ω + g (X ω - η)) ∂P :=
    integral_mono (hX.add (integrable_const c₀)) (hX.add (hgX η)) fun ω ↦
      add_le_add_right (hc₀ ⟨X ω - η, rfl⟩) (X ω)
  rwa [integral_add hX (integrable_const c₀), integral_const, probReal_univ, one_smul] at hle

/-- Pointwise upper bound `rvDisutilityRisk P g X ≤ ∫ ω, (X ω + g (X ω - η)) ∂P` for any `η : ℝ`. -/
theorem rvDisutilityRisk_le {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_bdd : BddBelow (Set.range g)) {X : Ω → ℝ} (hX : Integrable X P)
    (hgX : ∀ η, Integrable (fun ω ↦ g (X ω - η)) P) (η : ℝ) :
    rvDisutilityRisk P g X ≤ ∫ ω, (X ω + g (X ω - η)) ∂P :=
  csInf_le (bddBelow_range_rvDisutilityRisk hg_bdd hX hgX) ⟨η, rfl⟩

/-- Lower bound criterion for `rvDisutilityRisk P g X`. -/
theorem le_rvDisutilityRisk {P : Measure Ω} {g : ℝ → ℝ} {X : Ω → ℝ} {a : ℝ}
    (ha : ∀ η : ℝ, a ≤ ∫ ω, (X ω + g (X ω - η)) ∂P) :
    a ≤ rvDisutilityRisk P g X := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨η, rfl⟩
  exact ha η

private lemma rvDisutilityRisk_add_const_le {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_bdd : BddBelow (Set.range g)) {X : Ω → ℝ} (hX : Integrable X P)
    (hgX : ∀ η, Integrable (fun ω ↦ g (X ω - η)) P) (a : ℝ) :
    rvDisutilityRisk P g X + a ≤ rvDisutilityRisk P g (fun ω ↦ X ω + a) := by
  refine le_rvDisutilityRisk fun η ↦ ?_
  have hsub : (fun ω ↦ (X ω + a) + g ((X ω + a) - η)) =
      fun ω ↦ a + (X ω + g (X ω - (η - a))) := by
    ext ω
    rw [show (X ω + a) - η = X ω - (η - a) by ring]
    ring
  have hint : Integrable (fun ω ↦ X ω + g (X ω - (η - a))) P := hX.add (hgX (η - a))
  rw [hsub, integral_add (integrable_const a) hint, integral_const, probReal_univ, one_smul]
  linarith [rvDisutilityRisk_le hg_bdd hX hgX (η - a)]

/-- **Translation invariance of disutility risk** for bounded-below disutilities `g`. -/
theorem rvDisutilityRisk_add_const {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_bdd : BddBelow (Set.range g)) {X : Ω → ℝ} (hX : Integrable X P)
    (hgX : ∀ η, Integrable (fun ω ↦ g (X ω - η)) P) (a : ℝ) :
    rvDisutilityRisk P g (fun ω ↦ X ω + a) = rvDisutilityRisk P g X + a := by
  have hXa : Integrable (fun ω ↦ X ω + a) P := hX.add (integrable_const a)
  have hgXa : ∀ η, Integrable (fun ω ↦ g ((X ω + a) - η)) P := fun η ↦ by
    have hpt : (fun ω ↦ g ((X ω + a) - η)) = fun ω ↦ g (X ω - (η - a)) := by
      ext ω; rw [show (X ω + a) - η = X ω - (η - a) by ring]
    rw [hpt]
    exact hgX (η - a)
  refine le_antisymm ?_ (rvDisutilityRisk_add_const_le hg_bdd hX hgX a)
  have hrev := rvDisutilityRisk_add_const_le hg_bdd hXa hgXa (-a)
  have hback : (fun ω ↦ (X ω + a) + (-a)) = X := by ext ω; ring
  rw [hback] at hrev
  linarith

/-- **Almost-everywhere monotonicity of disutility risk** whenever `z ↦ z + g z` is nondecreasing
and `g` is bounded below. -/
theorem rvDisutilityRisk_mono_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_bdd : BddBelow (Set.range g)) (hg_mono : Monotone fun z ↦ z + g z)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hgX : ∀ η, Integrable (fun ω ↦ g (X ω - η)) P)
    (hgY : ∀ η, Integrable (fun ω ↦ g (Y ω - η)) P)
    (hXY : X ≤ᵐ[P] Y) :
    rvDisutilityRisk P g X ≤ rvDisutilityRisk P g Y := by
  refine le_rvDisutilityRisk fun η ↦ ?_
  have hint : ∫ ω, (X ω + g (X ω - η)) ∂P ≤ ∫ ω, (Y ω + g (Y ω - η)) ∂P := by
    refine integral_mono_ae (hX.add (hgX η)) (hY.add (hgY η)) ?_
    filter_upwards [hXY] with ω hω
    have hmon := hg_mono (sub_le_sub_right hω η)
    dsimp only at hmon
    linarith
  exact (rvDisutilityRisk_le hg_bdd hX hgX η).trans hint

/-- **First-order stochastic dominance monotonicity of disutility risk** whenever `z ↦ z + g z` is
nondecreasing and `g` is bounded below. -/
theorem rvDisutilityRisk_le_of_isStochasticallyDominated {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_bdd : BddBelow (Set.range g)) (hg_mono : Monotone fun z ↦ z + g z)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hgX : ∀ η, Integrable (fun ω ↦ g (X ω - η)) P)
    (hgY : ∀ η, Integrable (fun ω ↦ g (Y ω - η)) P)
    (hdom : IsStochasticallyDominated (P.map X) (P.map Y)) :
    rvDisutilityRisk P g X ≤ rvDisutilityRisk P g Y := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  refine le_rvDisutilityRisk fun η ↦ ?_
  set ψ : ℝ → ℝ := fun x ↦ x + g (x - η)
  have hψ_mono : Monotone ψ := fun x y hxy ↦ by
    have hmon := hg_mono (sub_le_sub_right hxy η)
    dsimp only [ψ] at hmon ⊢
    linarith
  have hψ_meas : Measurable ψ := hψ_mono.measurable
  have hψX : Integrable ψ (P.map X) :=
    (integrable_map_measure hψ_meas.aestronglyMeasurable hX.aemeasurable).mpr (hX.add (hgX η))
  have hψY : Integrable ψ (P.map Y) :=
    (integrable_map_measure hψ_meas.aestronglyMeasurable hY.aemeasurable).mpr (hY.add (hgY η))
  have hint : ∫ x, ψ x ∂(P.map X) ≤ ∫ y, ψ y ∂(P.map Y) :=
    hdom.integral_le_of_monotone hψ_mono hψ_meas hψX hψY
  rw [integral_map hX.aemeasurable hψ_meas.aestronglyMeasurable,
    integral_map hY.aemeasurable hψ_meas.aestronglyMeasurable] at hint
  exact (rvDisutilityRisk_le hg_bdd hX hgX η).trans hint

/-- **Convexity of disutility risk** for convex, bounded-below disutilities `g : ℝ → ℝ`. -/
theorem rvDisutilityRisk_convex_le {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_bdd : BddBelow (Set.range g)) (hg_conv : ConvexOn ℝ Set.univ g)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hgX : ∀ η, Integrable (fun ω ↦ g (X ω - η)) P)
    (hgY : ∀ η, Integrable (fun ω ↦ g (Y ω - η)) P)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    rvDisutilityRisk P g ((1 - β) • X + β • Y) ≤
      (1 - β) * rvDisutilityRisk P g X + β * rvDisutilityRisk P g Y := by
  rcases hβ0.eq_or_lt with rfl | hβ0_pos
  · simp
  rcases hβ1.eq_or_lt with rfl | hβ1_lt
  · simp
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1_lt
  obtain ⟨c₀, hc₀⟩ := hg_bdd
  have hg_cont : Continuous g :=
    continuousOn_univ.mp (hg_conv.continuousOn isOpen_univ)
  set Z : Ω → ℝ := (1 - β) • X + β • Y
  have hZ : Integrable Z P := (hX.smul (1 - β)).add (hY.smul β)
  have hgZ : ∀ η, Integrable (fun ω ↦ g (Z ω - η)) P := fun η ↦ by
    refine integrable_of_le_of_le
      (hg_cont.measurable.comp_aemeasurable (hZ.aemeasurable.sub_const η)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hc₀ ⟨Z ω - η, rfl⟩)
      (ae_of_all _ fun ω ↦ ?_)
      (integrable_const c₀) (((hgX η).const_mul (1 - β)).add ((hgY η).const_mul β))
    have hpt : Z ω - η = (1 - β) * (X ω - η) + β * (Y ω - η) := by
      simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hconv := hg_conv.2 (mem_univ (X ω - η)) (mem_univ (Y ω - η))
      h1β_pos.le hβ0_pos.le (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← hpt] at hconv
    exact hconv
  have hpair : ∀ η₁ η₂ : ℝ, rvDisutilityRisk P g Z ≤
      (1 - β) * (∫ ω, (X ω + g (X ω - η₁)) ∂P) + β * (∫ ω, (Y ω + g (Y ω - η₂)) ∂P) := by
    intro η₁ η₂
    set η := (1 - β) * η₁ + β * η₂
    have hpt : ∀ ω, Z ω + g (Z ω - η) ≤
        (1 - β) * (X ω + g (X ω - η₁)) + β * (Y ω + g (Y ω - η₂)) := fun ω ↦ by
      have hsub : Z ω - η = (1 - β) * (X ω - η₁) + β * (Y ω - η₂) := by
        simp only [Z, η, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hconv := hg_conv.2 (mem_univ (X ω - η₁)) (mem_univ (Y ω - η₂))
        h1β_pos.le hβ0_pos.le (by ring)
      simp only [smul_eq_mul] at hconv
      rw [← hsub] at hconv
      have hZω : Z ω = (1 - β) * X ω + β * Y ω := by
        simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hint : ∫ ω, (Z ω + g (Z ω - η)) ∂P ≤
        (1 - β) * (∫ ω, (X ω + g (X ω - η₁)) ∂P) + β * (∫ ω, (Y ω + g (Y ω - η₂)) ∂P) := by
      have h1 := hZ.add (hgZ η)
      have h2 : Integrable (fun ω ↦ (1 - β) * (X ω + g (X ω - η₁)) +
          β * (Y ω + g (Y ω - η₂))) P :=
        ((hX.add (hgX η₁)).const_mul (1 - β)).add ((hY.add (hgY η₂)).const_mul β)
      have h2eq := (integral_add ((hX.add (hgX η₁)).const_mul (1 - β))
        ((hY.add (hgY η₂)).const_mul β)).trans (by
          rw [integral_const_mul, integral_const_mul])
      exact (integral_mono h1 h2 hpt).trans_eq h2eq
    exact (rvDisutilityRisk_le ⟨c₀, hc₀⟩ hZ hgZ η).trans hint
  have hstep1 : ∀ η₂ : ℝ, rvDisutilityRisk P g Z ≤
      (1 - β) * rvDisutilityRisk P g X + β * (∫ ω, (Y ω + g (Y ω - η₂)) ∂P) := by
    intro η₂
    have hle : (rvDisutilityRisk P g Z - β * (∫ ω, (Y ω + g (Y ω - η₂)) ∂P)) / (1 - β) ≤
        rvDisutilityRisk P g X := by
      refine le_rvDisutilityRisk fun η₁ ↦ ?_
      rw [div_le_iff₀ h1β_pos]
      linarith [hpair η₁ η₂]
    rw [div_le_iff₀ h1β_pos] at hle
    linarith
  have hstep2 : (rvDisutilityRisk P g Z - (1 - β) * rvDisutilityRisk P g X) / β ≤
      rvDisutilityRisk P g Y := by
    refine le_rvDisutilityRisk fun η₂ ↦ ?_
    rw [div_le_iff₀ hβ0_pos]
    linarith [hstep1 η₂]
  rw [div_le_iff₀ hβ0_pos] at hstep2
  linarith

private lemma rvDisutilityRisk_const_mul_le {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_bdd : BddBelow (Set.range g))
    (hpos : ∀ τ > 0, ∀ z, g (τ * z) = τ * g z)
    {X : Ω → ℝ} (hX : Integrable X P) (hgX : ∀ η, Integrable (fun ω ↦ g (X ω - η)) P)
    {τ : ℝ} (hτ : 0 < τ) :
    τ * rvDisutilityRisk P g X ≤ rvDisutilityRisk P g (fun ω ↦ τ * X ω) := by
  refine le_rvDisutilityRisk fun η ↦ ?_
  have hpt : (fun ω ↦ τ * X ω + g (τ * X ω - η)) =
      fun ω ↦ τ * (X ω + g (X ω - τ⁻¹ * η)) := by
    ext ω
    have hsub : τ * X ω - η = τ * (X ω - τ⁻¹ * η) := by field_simp [hτ.ne']
    rw [hsub, hpos τ hτ]
    ring
  rw [hpt, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (rvDisutilityRisk_le hg_bdd hX hgX (τ⁻¹ * η)) hτ.le

/-- **Positive homogeneity of disutility risk** when `g` is positively homogeneous on `(0, ∞)`. -/
theorem rvDisutilityRisk_const_mul_of_posHom {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_bdd : BddBelow (Set.range g))
    (hpos : ∀ τ > 0, ∀ z, g (τ * z) = τ * g z)
    {X : Ω → ℝ} (hX : Integrable X P) (hgX : ∀ η, Integrable (fun ω ↦ g (X ω - η)) P)
    {τ : ℝ} (hτ : 0 < τ) :
    rvDisutilityRisk P g (fun ω ↦ τ * X ω) = τ * rvDisutilityRisk P g X := by
  have hτX : Integrable (fun ω ↦ τ * X ω) P := hX.const_mul τ
  have hgτX : ∀ η, Integrable (fun ω ↦ g (τ * X ω - η)) P := fun η ↦ by
    have hpt : (fun ω ↦ g (τ * X ω - η)) = fun ω ↦ τ * g (X ω - τ⁻¹ * η) := by
      ext ω
      have hsub : τ * X ω - η = τ * (X ω - τ⁻¹ * η) := by field_simp [hτ.ne']
      rw [hsub, hpos τ hτ]
    rw [hpt]
    exact (hgX (τ⁻¹ * η)).const_mul τ
  refine le_antisymm ?_ (rvDisutilityRisk_const_mul_le hg_bdd hpos hX hgX hτ)
  have hrev := rvDisutilityRisk_const_mul_le hg_bdd hpos hτX hgτX (inv_pos.mpr hτ)
  have hback : (fun ω ↦ τ⁻¹ * (τ * X ω)) = X := by
    ext ω; exact inv_mul_cancel_left₀ hτ.ne' _
  rw [hback] at hrev
  exact ((inv_mul_le_iff₀' hτ).mp hrev).trans_eq (mul_comm _ τ)

/-- **CVaR specialization of disutility risk**: for `α ∈ Set.Ioo 0 1` and
`g x = (1 - α)⁻¹ * max 0 x - x`, `g` is convex, nonnegative, satisfies `x ↦ x + g x` monotone, is
positively homogeneous, and `rvDisutilityRisk P g X = rvExpectedShortfall P α X`. -/
theorem rvDisutilityRisk_cvarDisutility_eq_rvExpectedShortfall
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {X : Ω → ℝ} (hX : Integrable X P) :
    rvDisutilityRisk P (fun x : ℝ ↦ (1 - α)⁻¹ * max 0 x - x) X =
      rvExpectedShortfall P α X := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hmap_id : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hobj : ∀ η : ℝ, (∫ ω, (X ω + ((1 - α)⁻¹ * max 0 (X ω - η) - (X ω - η))) ∂P) =
      rockafellarUryasevObj (P.map X) α η := by
    intro η
    have hpt : (fun ω ↦ X ω + ((1 - α)⁻¹ * max 0 (X ω - η) - (X ω - η))) =
        fun ω ↦ η + (1 - α)⁻¹ * max (X ω - η) 0 := by
      ext ω; rw [max_comm 0 (X ω - η)]; ring
    have hint : Integrable (fun ω ↦ max (X ω - η) 0) P := by
      have hcall : Integrable (fun y : ℝ ↦ max (y - η) 0) (P.map X) := by
        simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hmap_id η
      exact (integrable_map_measure
        (Continuous.aestronglyMeasurable (by fun_prop)) hX.aemeasurable).mp hcall
    rw [hpt, integral_add (integrable_const η) (hint.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, rockafellarUryasevObj_apply,
      integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [rvDisutilityRisk_apply, rvExpectedShortfall_apply]
  have hrange : (Set.range fun η : ℝ ↦
      ∫ ω, (X ω + ((1 - α)⁻¹ * max 0 (X ω - η) - (X ω - η))) ∂P) =
      Set.range (rockafellarUryasevObj (P.map X) α) := by
    ext y
    refine exists_congr fun η ↦ ?_
    dsimp only
    rw [hobj η]
  rw [hrange]
  exact (isLeast_range_rockafellarUryasevObj hmap_id hα).csInf_eq

/-- **Entropic risk specialization of disutility risk**: for the normalized exponential
disutility `g x = Real.exp x - 1 - x`, `rvDisutilityRisk P g X = entropicRisk P 1 X` for bounded
measurable `X`. -/
theorem rvDisutilityRisk_expSubId_eq_entropicRisk
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) :
    rvDisutilityRisk P (fun x : ℝ ↦ Real.exp x - 1 - x) X = entropicRisk P 1 X := by
  have hexp : Integrable (fun ω ↦ Real.exp (1 * X ω)) P :=
    (integrable_exp_mul_of_measurable_of_bdd P 1 hX_meas hX_bdd).2
  have hexp' : Integrable (fun ω ↦ Real.exp (X ω)) P := by simpa only [one_mul] using hexp
  have hpos : 0 < ∫ ω, Real.exp (X ω) ∂P := integral_exp_pos hexp'
  have hobj : ∀ η : ℝ, (∫ ω, (X ω + (Real.exp (X ω - η) - 1 - (X ω - η))) ∂P) =
      η + Real.exp (-η) * (∫ ω, Real.exp (X ω) ∂P) - 1 := by
    intro η
    have hpt : (fun ω ↦ X ω + (Real.exp (X ω - η) - 1 - (X ω - η))) =
        fun ω ↦ (η - 1) + Real.exp (-η) * Real.exp (X ω) := by
      ext ω
      rw [show X ω - η = -η + X ω by ring, Real.exp_add]
      ring
    rw [hpt, integral_add (integrable_const _) (hexp'.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
    ring
  rw [rvDisutilityRisk_apply, entropicRisk_apply, inv_one, one_mul]
  simp only [one_mul, hobj]
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
  · refine csInf_le ⟨Real.log (∫ ω, Real.exp (X ω) ∂P), ?_⟩ ?_
    · rintro _ ⟨η, rfl⟩
      have hineq := Real.add_one_le_exp (Real.log (∫ ω, Real.exp (X ω) ∂P) - η)
      rw [Real.exp_sub, Real.exp_log hpos, div_eq_mul_inv, ← Real.exp_neg,
        mul_comm _ (Real.exp (-η))] at hineq
      linarith
    · refine ⟨Real.log (∫ ω, Real.exp (X ω) ∂P), ?_⟩
      dsimp only
      rw [Real.exp_neg, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']
      ring
  · rintro _ ⟨η, rfl⟩
    have hineq := Real.add_one_le_exp (Real.log (∫ ω, Real.exp (X ω) ∂P) - η)
    rw [Real.exp_sub, Real.exp_log hpos, div_eq_mul_inv, ← Real.exp_neg,
      mul_comm _ (Real.exp (-η))] at hineq
    linarith

/-- For the unnormalized exponential disutility `g x = Real.exp x - 1`, `rvDisutilityRisk P g X`
equals `(∫ ω, X ω ∂P) - 1` for bounded measurable `X`. -/
theorem rvDisutilityRisk_expSub_eq_integral_sub_one
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) :
    rvDisutilityRisk P (fun x : ℝ ↦ Real.exp x - 1) X = (∫ ω, X ω ∂P) - 1 := by
  obtain ⟨hX, hexp⟩ := integrable_exp_mul_of_measurable_of_bdd P 1 hX_meas hX_bdd
  have hexp' : Integrable (fun ω ↦ Real.exp (X ω)) P := by simpa only [one_mul] using hexp
  have hpos : 0 < ∫ ω, Real.exp (X ω) ∂P := integral_exp_pos hexp'
  have hobj : ∀ η : ℝ, (∫ ω, (X ω + (Real.exp (X ω - η) - 1)) ∂P) =
      (∫ ω, X ω ∂P) - 1 + Real.exp (-η) * (∫ ω, Real.exp (X ω) ∂P) := by
    intro η
    have hpt : (fun ω ↦ X ω + (Real.exp (X ω - η) - 1)) =
        fun ω ↦ (X ω - 1) + Real.exp (-η) * Real.exp (X ω) := by
      ext ω
      rw [show X ω - η = -η + X ω by ring, Real.exp_add]
      ring
    have hint2 : ∫ ω, ((X ω - 1) + Real.exp (-η) * Real.exp (X ω)) ∂P =
        (∫ ω, X ω ∂P) - 1 + Real.exp (-η) * (∫ ω, Real.exp (X ω) ∂P) := by
      have ha := integral_add (f := fun ω ↦ X ω - 1)
        (g := fun ω ↦ Real.exp (-η) * Real.exp (X ω))
        (hX.sub (integrable_const 1)) (hexp'.const_mul _)
      have hs := integral_sub (f := X) (g := fun _ ↦ (1 : ℝ)) hX (integrable_const 1)
      simp only [integral_const, probReal_univ, one_smul, integral_const_mul] at ha hs
      linarith
    exact (congrArg (fun f ↦ ∫ ω, f ω ∂P) hpt).trans hint2
  rw [rvDisutilityRisk_apply]
  simp only [hobj]
  have hbdd : BddBelow
      (Set.range fun η : ℝ ↦ (∫ ω, X ω ∂P) - 1 + Real.exp (-η) * ∫ ω, Real.exp (X ω) ∂P) := by
    refine ⟨(∫ ω, X ω ∂P) - 1, ?_⟩
    rintro _ ⟨η', rfl⟩
    have : 0 < Real.exp (-η') * ∫ ω, Real.exp (X ω) ∂P := mul_pos (Real.exp_pos _) hpos
    linarith
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set η := -Real.log (ε / (∫ ω, Real.exp (X ω) ∂P))
    have hle : (∫ ω, X ω ∂P) - 1 + Real.exp (-η) * (∫ ω, Real.exp (X ω) ∂P) ≤
        (∫ ω, X ω ∂P) - 1 + ε := by
      have harg : 0 < ε / (∫ ω, Real.exp (X ω) ∂P) := div_pos hε hpos
      rw [show -η = Real.log (ε / (∫ ω, Real.exp (X ω) ∂P)) by ring, Real.exp_log harg,
        div_mul_cancel₀ _ hpos.ne']
    exact (csInf_le hbdd ⟨η, rfl⟩).trans hle
  · rintro _ ⟨η, rfl⟩
    have : 0 < Real.exp (-η) * ∫ ω, Real.exp (X ω) ∂P := mul_pos (Real.exp_pos _) hpos
    linarith

/-- **Failure of positive homogeneity for normalized exponential disutility** on `Fin 2`. -/
theorem rvDisutilityRisk_expSubId_not_posHom_fin2 :
    let P := uniformOn (Set.univ : Set (Fin 2))
    let g : ℝ → ℝ := fun x ↦ Real.exp x - 1 - x
    let X : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
    2 * rvDisutilityRisk P g X < rvDisutilityRisk P g ((2 : ℝ) • X) := by
  intro P g X
  have hX_meas : Measurable X := Measurable.of_discrete
  have hX_bdd : ∃ M, ∀ i : Fin 2, |X i| ≤ M := ⟨1, fun i ↦ by fin_cases i <;> norm_num [X]⟩
  have h2X_meas : Measurable ((2 : ℝ) • X) := Measurable.of_discrete
  have h2X_bdd : ∃ M, ∀ i : Fin 2, |((2 : ℝ) • X) i| ≤ M :=
    ⟨2, fun i ↦ by fin_cases i <;> norm_num [X]⟩
  rw [rvDisutilityRisk_expSubId_eq_entropicRisk hX_meas hX_bdd,
    rvDisutilityRisk_expSubId_eq_entropicRisk h2X_meas h2X_bdd]
  exact two_mul_entropicRisk_lt_entropicRisk_two_smul

/-- **Failure of positive homogeneity for unnormalized exponential disutility** on `Fin 2`. -/
theorem rvDisutilityRisk_expSub_not_posHom_fin2 :
    let P := uniformOn (Set.univ : Set (Fin 2))
    let g : ℝ → ℝ := fun x ↦ Real.exp x - 1
    rvDisutilityRisk P g ((2 : ℝ) • (0 : Fin 2 → ℝ)) ≠ 2 * rvDisutilityRisk P g 0 := by
  intro P g
  have h0_meas : Measurable (0 : Fin 2 → ℝ) := measurable_const
  have h0_bdd : ∃ M, ∀ i : Fin 2, |(0 : Fin 2 → ℝ) i| ≤ M := ⟨0, fun _ ↦ by simp⟩
  have h2_meas : Measurable ((2 : ℝ) • (0 : Fin 2 → ℝ)) := Measurable.of_discrete
  have h2_bdd : ∃ M, ∀ i : Fin 2, |((2 : ℝ) • (0 : Fin 2 → ℝ)) i| ≤ M := ⟨0, fun _ ↦ by simp⟩
  rw [rvDisutilityRisk_expSub_eq_integral_sub_one h2_meas h2_bdd,
    rvDisutilityRisk_expSub_eq_integral_sub_one h0_meas h0_bdd]
  simp only [smul_zero]
  norm_num

end DisutilityRisk

end ProbabilityTheory
