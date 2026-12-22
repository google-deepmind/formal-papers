module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Potential Outcomes, Confounding Bias, and Propensity Score Sufficiency

This module develops the Neyman--Rubin potential-outcomes framework for binary treatments on
arbitrary measurable spaces with Banach-space-valued and real-valued potential outcomes:
consistency (`realizedOutcome`), individual/marginal/conditional causal effects, Rubin--Heckman
selection-bias and heterogeneity decompositions, randomized identification (`IndepFun`),
propensity scores (`propensityScore`), balancing sub-$\sigma$-algebras (`IsBalancingSigma`),
conditional unconfoundedness (`IsUnconfounded`), Rosenbaum--Rubin balancing `iff` and propensity
sufficiency, conditional regression factorizations, Horvitz--Thompson IPW identification under
strict overlap, and `[Nontrivial]` separation witnesses.

## Main declarations

- `ProbabilityTheory.realizedOutcome`, `ProbabilityTheory.individualEffect`,
  `ProbabilityTheory.avgTreatmentEffect`, `ProbabilityTheory.condAvgTreatmentEffect`.
- `ProbabilityTheory.propensityScore`, `ProbabilityTheory.IsBalancingSigma`,
  `ProbabilityTheory.IsUnconfounded`, `ProbabilityTheory.horvitzThompsonContrast`.
- `ProbabilityTheory.isBalancingSigma_iff_propensityScore_ae_eq`,
  `ProbabilityTheory.IsUnconfounded.of_isBalancingSigma`,
  `ProbabilityTheory.IsUnconfounded.comap_propensityScore`.
- `ProbabilityTheory.condExp_horvitzThompsonContrast_ae_eq`,
  `ProbabilityTheory.integral_horvitzThompsonContrast`.

## References

* Niloofar Moosavi, Jenny Häggström, Xavier de Luna, *The costs and benefits of uniformly valid
  causal inference with high-dimensional nuisance parameters*, arXiv:2105.02071 (2021) (source
  licensed under CC BY 4.0).
-/

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

@[expose] public section

section PotentialOutcomeDefs

variable {Ω α G E : Type*}

/-- The realized outcome $Y^{\mathrm{obs}}(\omega) := Y_{A(\omega)}(\omega)$ under consistency. -/
def realizedOutcome (A : Ω → Bool) (Y : Bool → Ω → α) (ω : Ω) : α := Y (A ω) ω

/-- Definitional equality for `ProbabilityTheory.realizedOutcome`. -/
theorem realizedOutcome_def (A : Ω → Bool) (Y : Bool → Ω → α) :
    realizedOutcome A Y = fun ω ↦ Y (A ω) ω := rfl

/-- Pointwise evaluation of `realizedOutcome`. -/
@[simp, grind =] theorem realizedOutcome_apply (A : Ω → Bool) (Y : Bool → Ω → α) (ω : Ω) :
    realizedOutcome A Y ω = Y (A ω) ω := rfl

/-- On an active-treatment unit (`A ω = true`), `realizedOutcome` evaluates to `Y true ω`. -/
theorem realizedOutcome_of_eq_true {A : Ω → Bool} (Y : Bool → Ω → α) {ω : Ω} (h : A ω = true) :
    realizedOutcome A Y ω = Y true ω := by rw [realizedOutcome_apply, h]

/-- On a control unit (`A ω = false`), `realizedOutcome` evaluates to `Y false ω`. -/
theorem realizedOutcome_of_eq_false {A : Ω → Bool} (Y : Bool → Ω → α) {ω : Ω} (h : A ω = false) :
    realizedOutcome A Y ω = Y false ω := by rw [realizedOutcome_apply, h]

/-- `realizedOutcome A Y` agrees with `Y true` on `{ω | A ω = true}`. -/
theorem eqOn_realizedOutcome_true (A : Ω → Bool) (Y : Bool → Ω → α) :
    Set.EqOn (realizedOutcome A Y) (Y true) {ω | A ω = true} :=
  fun _ hω ↦ realizedOutcome_of_eq_true Y hω

/-- `realizedOutcome A Y` agrees with `Y false` on `{ω | A ω = false}`. -/
theorem eqOn_realizedOutcome_false (A : Ω → Bool) (Y : Bool → Ω → α) :
    Set.EqOn (realizedOutcome A Y) (Y false) {ω | A ω = false} :=
  fun _ hω ↦ realizedOutcome_of_eq_false Y hω

/-- The individual causal effect $\Delta_Y(\omega) := Y_1(\omega) - Y_0(\omega)$. -/
def individualEffect [Sub G] (Y : Bool → Ω → G) (ω : Ω) : G := Y true ω - Y false ω

/-- Definitional equality for `ProbabilityTheory.individualEffect`. -/
theorem individualEffect_def [Sub G] (Y : Bool → Ω → G) :
    individualEffect Y = fun ω ↦ Y true ω - Y false ω := rfl

/-- Pointwise evaluation of `individualEffect`. -/
@[simp, grind =] theorem individualEffect_apply [Sub G] (Y : Bool → Ω → G) (ω : Ω) :
    individualEffect Y ω = Y true ω - Y false ω := rfl

/-- The average treatment effect $\tau_{\mathrm{ATE}}(Y; \mu) := \int (Y_1 - Y_0)\,d\mu$. -/
noncomputable def avgTreatmentEffect [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Bool → Ω → E) (μ : Measure Ω) : E := ∫ ω, (Y true ω - Y false ω) ∂μ

/-- Definitional equality for `ProbabilityTheory.avgTreatmentEffect`. -/
theorem avgTreatmentEffect_def [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Bool → Ω → E) (μ : Measure Ω) :
    avgTreatmentEffect Y μ = ∫ ω, (Y true ω - Y false ω) ∂μ := rfl

/-- Conditional average treatment effect $\mathbb{E}_\mu[Y_1 - Y_0 \mid m]$. -/
noncomputable def condAvgTreatmentEffect [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Bool → Ω → E) (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω) : Ω → E :=
  μ[fun ω ↦ Y true ω - Y false ω | m]

/-- Definitional equality for `ProbabilityTheory.condAvgTreatmentEffect`. -/
theorem condAvgTreatmentEffect_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Bool → Ω → E) (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω) :
    condAvgTreatmentEffect Y m μ = μ[fun ω ↦ Y true ω - Y false ω | m] := rfl

end PotentialOutcomeDefs

section SwitchingIdentities

/-- Two-indicator switching decomposition of `realizedOutcome`. -/
theorem realizedOutcome_eq_indicator_smul_add {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Ω → Bool) (Y : Bool → Ω → E) (ω : Ω) : realizedOutcome A Y ω =
      ({ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω) • Y true ω +
        ({ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω) • Y false ω := by
  cases h : A ω <;> simp [h]

/-- Baseline-plus-gain switching decomposition of `realizedOutcome`. -/
theorem realizedOutcome_eq_add_indicator_smul_sub {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Ω → Bool) (Y : Bool → Ω → E) (ω : Ω) : realizedOutcome A Y ω = Y false ω +
      ({ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω) • (Y true ω - Y false ω) := by
  cases h : A ω <;> simp [h]

/-- Real-valued two-indicator switching decomposition of `realizedOutcome`. -/
theorem realizedOutcome_eq_indicator_mul_add {Ω : Type*} (A : Ω → Bool) (Y : Bool → Ω → ℝ) (ω : Ω) :
    realizedOutcome A Y ω = {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω * Y true ω +
      {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω * Y false ω := by
  simpa only [smul_eq_mul] using realizedOutcome_eq_indicator_smul_add A Y ω

/-- Real-valued baseline-plus-gain switching decomposition of `realizedOutcome`. -/
theorem realizedOutcome_eq_add_indicator_mul_sub {Ω : Type*} (A : Ω → Bool) (Y : Bool → Ω → ℝ)
    (ω : Ω) : realizedOutcome A Y ω = Y false ω +
      {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω * (Y true ω - Y false ω) := by
  simpa only [smul_eq_mul] using realizedOutcome_eq_add_indicator_smul_sub A Y ω

/-- Measurability of `realizedOutcome A Y` from measurability of `A`, `Y false`, and `Y true`. -/
theorem _root_.Measurable.realizedOutcome {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {A : Ω → Bool} {Y : Bool → Ω → α} (hA : Measurable A) (hY₀ : Measurable (Y false))
    (hY₁ : Measurable (Y true)) : Measurable (ProbabilityTheory.realizedOutcome A Y) := by
  have hite : ProbabilityTheory.realizedOutcome A Y =
      fun ω ↦ if A ω = true then Y true ω else Y false ω := by ext ω; cases h : A ω <;> simp [h]
  rw [hite]; exact Measurable.ite (hA (measurableSet_singleton true)) hY₁ hY₀

/-- Bochner integrability of `realizedOutcome A Y` from measurable `A` and integrable arms. -/
theorem _root_.MeasureTheory.Integrable.realizedOutcome {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {A : Ω → Bool} {Y : Bool → Ω → E}
    (hA : Measurable A) (hY₀ : Integrable (Y false) μ) (hY₁ : Integrable (Y true) μ) :
    Integrable (ProbabilityTheory.realizedOutcome A Y) μ := by
  have hsum : ProbabilityTheory.realizedOutcome A Y =
      {ω | A ω = true}.indicator (Y true) + {ω | A ω = false}.indicator (Y false) := by
    ext ω; cases h : A ω <;> simp [h]
  rw [hsum]
  exact (hY₁.indicator (hA (measurableSet_singleton true))).add
    (hY₀.indicator (hA (measurableSet_singleton false)))

/-- If `{ω | A ω = true}` has measure zero, `realizedOutcome A Y` equals `Y false` a.e. -/
theorem realizedOutcome_ae_eq_false_of_measure_true_eq_zero {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Ω → Bool} (Y : Bool → Ω → α) (h₁ : μ {ω | A ω = true} = 0) :
    realizedOutcome A Y =ᵐ[μ] Y false := by
  filter_upwards [compl_mem_ae_iff.mpr h₁] with ω hω
  exact realizedOutcome_of_eq_false Y (by cases h : A ω <;> simp_all)

/-- If `{ω | A ω = false}` has measure zero, `realizedOutcome A Y` equals `Y true` a.e. -/
theorem realizedOutcome_ae_eq_true_of_measure_false_eq_zero {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Ω → Bool} (Y : Bool → Ω → α) (h₀ : μ {ω | A ω = false} = 0) :
    realizedOutcome A Y =ᵐ[μ] Y true := by
  filter_upwards [compl_mem_ae_iff.mpr h₀] with ω hω
  exact realizedOutcome_of_eq_true Y (by cases h : A ω <;> simp_all)

/-- Linearity of `avgTreatmentEffect` for Bochner-integrable potential outcomes. -/
theorem avgTreatmentEffect_eq_sub {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {Y : Bool → Ω → E}
    (hY₀ : Integrable (Y false) μ) (hY₁ : Integrable (Y true) μ) :
    avgTreatmentEffect Y μ = (∫ ω, Y true ω ∂μ) - ∫ ω, Y false ω ∂μ :=
  integral_sub hY₁ hY₀

/-- Under a constant causal effect $Y_1 - Y_0 = \tau$ a.e. on a probability space, ATE is $\tau$. -/
theorem avgTreatmentEffect_of_sub_eq_const {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Bool → Ω → E} {τ : E}
    (hτ : ∀ᵐ ω ∂μ, Y true ω - Y false ω = τ) : avgTreatmentEffect Y μ = τ := by
  rw [avgTreatmentEffect_def, integral_congr_ae hτ, integral_const, probReal_univ, one_smul]

/-- Law of total expectation: integrating `condAvgTreatmentEffect` recovers `avgTreatmentEffect`. -/
theorem integral_condAvgTreatmentEffect {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) (Y : Bool → Ω → E) :
    ∫ ω, condAvgTreatmentEffect Y m μ ω ∂μ = avgTreatmentEffect Y μ :=
  integral_condExp hm

/-- Linearity of `condAvgTreatmentEffect` for Bochner-integrable potential outcomes. -/
theorem condAvgTreatmentEffect_ae_eq_sub {Ω E : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {Y : Bool → Ω → E} (hY₀ : Integrable (Y false) μ)
    (hY₁ : Integrable (Y true) μ) :
    condAvgTreatmentEffect Y m μ =ᵐ[μ] μ[Y true | m] - μ[Y false | m] := condExp_sub hY₁ hY₀ m

end SwitchingIdentities

section SelectionBias

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω}

/-- On `{ω | A ω = true}`, the set average of `realizedOutcome A Y` equals that of `Y true`. -/
theorem setAverage_realizedOutcome_true {A : Ω → Bool} (hA : Measurable A) (Y : Bool → Ω → E) :
    ⨍ ω in {ω | A ω = true}, realizedOutcome A Y ω ∂μ = ⨍ ω in {ω | A ω = true}, Y true ω ∂μ :=
  setAverage_congr_fun (hA (measurableSet_singleton true)) <|
    Eventually.of_forall fun _ hω ↦ realizedOutcome_of_eq_true Y hω

/-- On `{ω | A ω = false}`, the set average of `realizedOutcome A Y` equals that of `Y false`. -/
theorem setAverage_realizedOutcome_false {A : Ω → Bool} (hA : Measurable A) (Y : Bool → Ω → E) :
    ⨍ ω in {ω | A ω = false}, realizedOutcome A Y ω ∂μ = ⨍ ω in {ω | A ω = false}, Y false ω ∂μ :=
  setAverage_congr_fun (hA (measurableSet_singleton false)) <|
    Eventually.of_forall fun _ hω ↦ realizedOutcome_of_eq_false Y hω

/-- **Rubin--Heckman selection-bias decomposition (ATT form).** -/
theorem setAverage_realizedOutcome_sub_eq_att_add_bias {A : Ω → Bool} {Y : Bool → Ω → E}
    (hA : Measurable A) (hY₀ : Integrable (Y false) μ) (hY₁ : Integrable (Y true) μ) :
    (⨍ ω in {ω | A ω = true}, realizedOutcome A Y ω ∂μ) -
        (⨍ ω in {ω | A ω = false}, realizedOutcome A Y ω ∂μ) =
      (⨍ ω in {ω | A ω = true}, individualEffect Y ω ∂μ) +
        ((⨍ ω in {ω | A ω = true}, Y false ω ∂μ) - (⨍ ω in {ω | A ω = false}, Y false ω ∂μ)) := by
  rw [setAverage_realizedOutcome_true hA, setAverage_realizedOutcome_false hA,
    individualEffect_def, setAverage_fun_sub hY₁.integrableOn hY₀.integrableOn]; abel

/-- Prevalence-weighted convex combination of ATT and ATU equal to `avgTreatmentEffect Y μ`. -/
theorem avgTreatmentEffect_eq_prevalence_smul_att_add_atu [IsProbabilityMeasure μ]
    {A : Ω → Bool} {Y : Bool → Ω → E} (hA : Measurable A) (hY₀ : Integrable (Y false) μ)
    (hY₁ : Integrable (Y true) μ) :
    avgTreatmentEffect Y μ =
      μ.real {ω | A ω = true} • (⨍ ω in {ω | A ω = true}, individualEffect Y ω ∂μ) +
        (1 - μ.real {ω | A ω = true}) • (⨍ ω in {ω | A ω = false}, individualEffect Y ω ∂μ) := by
  have hs₁ : MeasurableSet {ω | A ω = true} := hA (measurableSet_singleton true)
  have hcompl : {ω | A ω = true}ᶜ = {ω | A ω = false} := by ext ω; cases h : A ω <;> simp [h]
  have hprob : 1 - μ.real {ω | A ω = true} = μ.real {ω | A ω = false} := by
    have hadd := measureReal_union (μ := μ) disjoint_compl_right hs₁.compl
    rw [Set.union_compl_self, probReal_univ, hcompl] at hadd; linarith
  have hΔ : Integrable (individualEffect Y) μ := hY₁.sub hY₀
  rw [hprob, measure_smul_setAverage _ (measure_ne_top μ _),
    measure_smul_setAverage _ (measure_ne_top μ _), ← hcompl,
    integral_add_compl hs₁ hΔ, avgTreatmentEffect_def, individualEffect_def]

/-- **Three-term selection-bias and treatment-effect-heterogeneity decomposition.** -/
theorem setAverage_realizedOutcome_sub_eq_ate_add_bias_add_het [IsProbabilityMeasure μ]
    {A : Ω → Bool} {Y : Bool → Ω → E} (hA : Measurable A) (hY₀ : Integrable (Y false) μ)
    (hY₁ : Integrable (Y true) μ) :
    (⨍ ω in {ω | A ω = true}, realizedOutcome A Y ω ∂μ) -
        (⨍ ω in {ω | A ω = false}, realizedOutcome A Y ω ∂μ) =
      avgTreatmentEffect Y μ +
        ((⨍ ω in {ω | A ω = true}, Y false ω ∂μ) - (⨍ ω in {ω | A ω = false}, Y false ω ∂μ)) +
        (1 - μ.real {ω | A ω = true}) •
          ((⨍ ω in {ω | A ω = true}, individualEffect Y ω ∂μ) -
            (⨍ ω in {ω | A ω = false}, individualEffect Y ω ∂μ)) := by
  rw [setAverage_realizedOutcome_sub_eq_att_add_bias hA hY₀ hY₁,
    avgTreatmentEffect_eq_prevalence_smul_att_add_atu hA hY₀ hY₁]
  set att := ⨍ ω in {ω | A ω = true}, individualEffect Y ω ∂μ
  set atu := ⨍ ω in {ω | A ω = false}, individualEffect Y ω ∂μ
  set p := μ.real {ω | A ω = true}
  have hp : p • att + (1 - p) • atu + (1 - p) • (att - atu) = att := by
    rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
  nth_rw 1 [← hp]; abel

private theorem setAverage_arm_eq_integral_of_indepFun [MeasurableSpace E] [BorelSpace E]
    [IsFiniteMeasure μ] {A : Ω → Bool} {U : Ω → E} (b : Bool) (hA : Measurable A)
    (hb : μ {ω | A ω = b} ≠ 0) (hU : Integrable U μ) (hind : IndepFun A U μ) :
    ⨍ ω in {ω | A ω = b}, U ω ∂μ = ∫ ω, U ω ∂μ := by
  have hS : MeasurableSet[MeasurableSpace.comap A inferInstance] {ω | A ω = b} :=
    ⟨{b}, measurableSet_singleton b, rfl⟩
  have hreal : μ.real {ω | A ω = b} ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos hb (measure_ne_top μ _)).ne'
  rw [setAverage_eq]
  have h := Indep.setIntegral_eq_smul (f := id) hA.comap_le hind hU.aemeasurable hS
    hU.aestronglyMeasurable.aestronglyMeasurable_id_map
  dsimp only [id_eq] at h; rw [h, inv_smul_smul₀ hreal]

/-- Under independence of `A` and `Y true`, the treated-arm average equals `∫ Y true ∂μ`. -/
theorem setAverage_true_eq_integral_of_indepFun [MeasurableSpace E] [BorelSpace E]
    [IsFiniteMeasure μ] {A : Ω → Bool} {Y : Bool → Ω → E} (hA : Measurable A)
    (h₁ : μ {ω | A ω = true} ≠ 0) (hY₁ : Integrable (Y true) μ) (hind₁ : IndepFun A (Y true) μ) :
    ⨍ ω in {ω | A ω = true}, Y true ω ∂μ = ∫ ω, Y true ω ∂μ :=
  setAverage_arm_eq_integral_of_indepFun true hA h₁ hY₁ hind₁

/-- Under independence of `A` and `Y false`, the control-arm average equals `∫ Y false ∂μ`. -/
theorem setAverage_false_eq_integral_of_indepFun [MeasurableSpace E] [BorelSpace E]
    [IsFiniteMeasure μ] {A : Ω → Bool} {Y : Bool → Ω → E} (hA : Measurable A)
    (h₀ : μ {ω | A ω = false} ≠ 0) (hY₀ : Integrable (Y false) μ) (hind₀ : IndepFun A (Y false) μ) :
    ⨍ ω in {ω | A ω = false}, Y false ω ∂μ = ∫ ω, Y false ω ∂μ :=
  setAverage_arm_eq_integral_of_indepFun false hA h₀ hY₀ hind₀

/-- Under independence of `A` and `Y false` with nonzero-measure arms, baseline bias vanishes. -/
theorem selectionBias_eq_zero_of_indepFun [MeasurableSpace E] [BorelSpace E]
    [IsFiniteMeasure μ] {A : Ω → Bool} {Y : Bool → Ω → E} (hA : Measurable A)
    (h₁ : μ {ω | A ω = true} ≠ 0) (h₀ : μ {ω | A ω = false} ≠ 0)
    (hY₀ : Integrable (Y false) μ) (hind₀ : IndepFun A (Y false) μ) :
    (⨍ ω in {ω | A ω = true}, Y false ω ∂μ) - (⨍ ω in {ω | A ω = false}, Y false ω ∂μ) = 0 := by
  rw [setAverage_arm_eq_integral_of_indepFun true hA h₁ hY₀ hind₀,
    setAverage_arm_eq_integral_of_indepFun false hA h₀ hY₀ hind₀, sub_self]

/-- **Unconfounded randomized identification.** When `A` is independent of `Y false` and `Y true`
and both arms have nonzero measure, the observed arm contrast equals `avgTreatmentEffect Y μ`. -/
theorem setAverage_realizedOutcome_sub_eq_ate_of_indepFun [MeasurableSpace E] [BorelSpace E]
    [IsFiniteMeasure μ] {A : Ω → Bool} {Y : Bool → Ω → E} (hA : Measurable A)
    (h₁ : μ {ω | A ω = true} ≠ 0) (h₀ : μ {ω | A ω = false} ≠ 0)
    (hY₀ : Integrable (Y false) μ) (hY₁ : Integrable (Y true) μ)
    (hind₀ : IndepFun A (Y false) μ) (hind₁ : IndepFun A (Y true) μ) :
    (⨍ ω in {ω | A ω = true}, realizedOutcome A Y ω ∂μ) -
        (⨍ ω in {ω | A ω = false}, realizedOutcome A Y ω ∂μ) = avgTreatmentEffect Y μ := by
  rw [setAverage_realizedOutcome_true hA, setAverage_realizedOutcome_false hA,
    setAverage_true_eq_integral_of_indepFun hA h₁ hY₁ hind₁,
    setAverage_false_eq_integral_of_indepFun hA h₀ hY₀ hind₀, avgTreatmentEffect_eq_sub hY₀ hY₁]

/-- Joint independence of `A` from `(Y false, Y true)` identifies `avgTreatmentEffect Y μ`. -/
theorem setAverage_realizedOutcome_sub_eq_ate_of_indepFun_pair [MeasurableSpace E] [BorelSpace E]
    [IsFiniteMeasure μ] {A : Ω → Bool} {Y : Bool → Ω → E} (hA : Measurable A)
    (h₁ : μ {ω | A ω = true} ≠ 0) (h₀ : μ {ω | A ω = false} ≠ 0)
    (hY₀ : Integrable (Y false) μ) (hY₁ : Integrable (Y true) μ)
    (hind : IndepFun A (fun ω ↦ (Y false ω, Y true ω)) μ) :
    (⨍ ω in {ω | A ω = true}, realizedOutcome A Y ω ∂μ) -
        (⨍ ω in {ω | A ω = false}, realizedOutcome A Y ω ∂μ) = avgTreatmentEffect Y μ :=
  setAverage_realizedOutcome_sub_eq_ate_of_indepFun hA h₁ h₀ hY₀ hY₁
    (hind.comp measurable_id measurable_fst) (hind.comp measurable_id measurable_snd)

end SelectionBias

section RosenbaumRubin

/-- The propensity score $e_\mu(A \mid m) := \mathbb{E}_\mu[\mathbf{1}_{\{A = 1\}} \mid m]$. -/
noncomputable def propensityScore {Ω : Type*} (A : Ω → Bool) (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) : Ω → ℝ :=
  μ[{ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) | m]

/-- Definitional equality for `ProbabilityTheory.propensityScore`. -/
theorem propensityScore_def {Ω : Type*} (A : Ω → Bool) (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) :
    propensityScore A m μ = μ[{ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) | m] := rfl

/-- `propensityScore A m μ` is strongly measurable with respect to `m`. -/
theorem stronglyMeasurable_propensityScore {Ω : Type*} (A : Ω → Bool) (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) : StronglyMeasurable[m] (propensityScore A m μ) :=
  stronglyMeasurable_condExp

/-- `propensityScore A m μ` is `m`-measurable. -/
theorem measurable_propensityScore {Ω : Type*} (A : Ω → Bool) (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) : Measurable[m] (propensityScore A m μ) :=
  (stronglyMeasurable_propensityScore A m μ).measurable

/-- `mH` balances `mG` across `A` under `μ` via conditional independence given `mH`. -/
def IsBalancingSigma {Ω : Type*} (A : Ω → Bool) (mH mG : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hmH : mH ≤ mΩ) (μ : Measure Ω)
    [IsFiniteMeasure μ] : Prop :=
  CondIndep mH (MeasurableSpace.comap A inferInstance) mG hmH μ

/-- Definitional equality for `ProbabilityTheory.IsBalancingSigma`. -/
theorem isBalancingSigma_def {Ω : Type*} (A : Ω → Bool) (mH mG : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hmH : mH ≤ mΩ) (μ : Measure Ω)
    [IsFiniteMeasure μ] : IsBalancingSigma A mH mG hmH μ =
      CondIndep mH (MeasurableSpace.comap A inferInstance) mG hmH μ := rfl

/-- Characterization of `IsBalancingSigma` via `CondIndep`. -/
@[simp, grind =] theorem isBalancingSigma_iff {Ω : Type*} {A : Ω → Bool}
    {mH mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {hmH : mH ≤ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] :
    IsBalancingSigma A mH mG hmH μ ↔
      CondIndep mH (MeasurableSpace.comap A inferInstance) mG hmH μ := Iff.rfl

/-- `A` is conditionally unconfounded with `(Y₀, Y₁)` given `mG` under `μ`. -/
def IsUnconfounded {Ω β₀ β₁ : Type*} [MeasurableSpace β₀] [MeasurableSpace β₁]
    (A : Ω → Bool) (Y₀ : Ω → β₀) (Y₁ : Ω → β₁) (mG : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hmG : mG ≤ mΩ) (μ : Measure Ω)
    [IsFiniteMeasure μ] : Prop :=
  CondIndep mG (MeasurableSpace.comap A inferInstance)
    (MeasurableSpace.comap (fun ω ↦ (Y₀ ω, Y₁ ω)) inferInstance) hmG μ

/-- Definitional equality for `ProbabilityTheory.IsUnconfounded`. -/
theorem isUnconfounded_def {Ω β₀ β₁ : Type*} [MeasurableSpace β₀] [MeasurableSpace β₁]
    (A : Ω → Bool) (Y₀ : Ω → β₀) (Y₁ : Ω → β₁) (mG : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hmG : mG ≤ mΩ) (μ : Measure Ω)
    [IsFiniteMeasure μ] : IsUnconfounded A Y₀ Y₁ mG hmG μ =
      CondIndep mG (MeasurableSpace.comap A inferInstance)
        (MeasurableSpace.comap (fun ω ↦ (Y₀ ω, Y₁ ω)) inferInstance) hmG μ := rfl

/-- Characterization of `IsUnconfounded` via `CondIndep`. -/
@[simp, grind =] theorem isUnconfounded_iff {Ω β₀ β₁ : Type*} [MeasurableSpace β₀]
    [MeasurableSpace β₁]
    {A : Ω → Bool} {Y₀ : Ω → β₀} {Y₁ : Ω → β₁} {mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {hmG : mG ≤ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] :
    IsUnconfounded A Y₀ Y₁ mG hmG μ ↔
      CondIndep mG (MeasurableSpace.comap A inferInstance)
        (MeasurableSpace.comap (fun ω ↦ (Y₀ ω, Y₁ ω)) inferInstance) hmG μ := Iff.rfl

/-- Almost everywhere nonnegativity $0 \le e_\mu(A \mid m)$ of `propensityScore`. -/
theorem propensityScore_ae_nonneg {Ω : Type*} (A : Ω → Bool) (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) : (0 : Ω → ℝ) ≤ᵐ[μ] propensityScore A m μ :=
  condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

/-- Almost everywhere upper bound $e_\mu(A \mid m) \le 1$ of `propensityScore`. -/
theorem propensityScore_ae_le_one {Ω : Type*} (A : Ω → Bool) (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) : propensityScore A m μ ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
  refine condExp_le_nonneg_const zero_le_one (Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : A ω = true <;> simp [hω]

/-- Complement formula $\mathbb{E}_\mu[\mathbf{1}_{\{A = 0\}} \mid m] = 1 - e_\mu(A \mid m)$ a.e. -/
theorem condExp_indicator_false_ae_eq_one_sub_propensityScore {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Bool}
    (hm : m ≤ mΩ) (hA : Measurable A) :
    μ[{ω | A ω = false}.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
      fun ω ↦ 1 - propensityScore A m μ ω := by
  have hsum : {ω | A ω = false}.indicator (fun _ ↦ (1 : ℝ)) =
      (fun _ ↦ (1 : ℝ)) - {ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; cases h : A ω <;> simp [h]
  have hint : Integrable ({ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator (hA (measurableSet_singleton true))
  rw [hsum, propensityScore_def]
  refine (condExp_sub (integrable_const 1) hint m).trans ?_
  rw [condExp_const hm (1 : ℝ)]; exact EventuallyEq.rfl

private theorem measurableSet_comap_bool {Ω : Type*} (A : Ω → Bool) {s : Set Ω}
    (hs : MeasurableSet[MeasurableSpace.comap A inferInstance] s) :
    s = ∅ ∨ s = Set.univ ∨ s = {ω | A ω = true} ∨ s = {ω | A ω = false} := by
  rcases hs with ⟨t, _, rfl⟩
  by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
  · right; left; ext ω; cases h : A ω <;> simp only [Set.mem_preimage, Set.mem_univ, h, ht, hf]
  · right; right; left; ext ω; cases h : A ω <;>
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, h, ht, hf, Bool.false_eq_true]
  · right; right; right; ext ω; cases h : A ω <;>
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, h, ht, hf, Bool.true_eq_false]
  · left; ext ω; cases h : A ω <;>
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, h, ht, hf]

private theorem condIndep_comap_bool_iff_propensityScore {Ω : Type*}
    {mC mM mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → Bool} (hA : Measurable A) (hmC : mC ≤ mΩ) (hmM : mM ≤ mΩ) :
    CondIndep mC (MeasurableSpace.comap A inferInstance) mM hmC μ ↔
      propensityScore A (mM ⊔ mC) μ =ᵐ[μ] propensityScore A mC μ := by
  rw [propensityScore_def, propensityScore_def]
  refine ⟨fun hCI ↦ TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hmM hmC hA.comap_le hCI.symm ⟨{true}, measurableSet_singleton true, rfl⟩, fun hEq ↦ ?_⟩
  refine CondIndep.symm (TauCeti.Probability.condIndep_of_indicator_condExp_eq
    hmM hmC hA.comap_le fun s hs ↦ ?_)
  rcases measurableSet_comap_bool A hs with rfl | rfl | rfl | rfl
  · simp
  · have hu₁ : μ[Set.univ.indicator (fun _ ↦ (1 : ℝ)) | mM ⊔ mC] = fun _ ↦ (1 : ℝ) := by
      simpa using condExp_const (sup_le hmM hmC) (1 : ℝ)
    have hu₂ : μ[Set.univ.indicator (fun _ ↦ (1 : ℝ)) | mC] = fun _ ↦ (1 : ℝ) := by
      simpa using condExp_const hmC (1 : ℝ)
    rw [hu₁, hu₂]
  · exact hEq
  · refine (condExp_indicator_false_ae_eq_one_sub_propensityScore (sup_le hmM hmC) hA).trans ?_
    refine EventuallyEq.trans ?_
      (condExp_indicator_false_ae_eq_one_sub_propensityScore hmC hA).symm
    rw [propensityScore_def, propensityScore_def]
    exact EventuallyEq.sub EventuallyEq.rfl hEq

/-- **Rosenbaum--Rubin balancing characterization.** For `mH ≤ mG ≤ mΩ`, `mH` balances `mG` across
`A` iff `propensityScore A mG μ =ᵐ[μ] propensityScore A mH μ`. -/
theorem isBalancingSigma_iff_propensityScore_ae_eq {Ω : Type*} {mH mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Bool}
    (hmHG : mH ≤ mG) (hmG : mG ≤ mΩ) (hA : Measurable A) :
    IsBalancingSigma A mH mG (hmHG.trans hmG) μ ↔
      propensityScore A mG μ =ᵐ[μ] propensityScore A mH μ := by
  rw [isBalancingSigma_iff, condIndep_comap_bool_iff_propensityScore hA (hmHG.trans hmG) hmG,
    sup_eq_left.mpr hmHG]

/-- Every `mH` with $\sigma(e_\mu(A \mid m_G)) \le m_H \le m_G$ balances `mG` across `A`. -/
theorem isBalancingSigma_of_comap_propensityScore_le {Ω : Type*} {mH mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Bool}
    (hcomap : MeasurableSpace.comap (propensityScore A mG μ) inferInstance ≤ mH)
    (hmHG : mH ≤ mG) (hmG : mG ≤ mΩ) (hA : Measurable A) :
    IsBalancingSigma A mH mG (hmHG.trans hmG) μ := by
  rw [isBalancingSigma_iff_propensityScore_ae_eq hmHG hmG hA]
  have he_sm : StronglyMeasurable[mH] (propensityScore A mG μ) :=
    (Measurable.of_comap_le hcomap).stronglyMeasurable
  have hfixed : μ[propensityScore A mG μ | mH] = propensityScore A mG μ :=
    condExp_of_stronglyMeasurable (hmHG.trans hmG) he_sm integrable_condExp
  exact (EventuallyEq.of_eq hfixed.symm).trans (condExp_condExp_of_le hmHG hmG)

/-- **Rosenbaum--Rubin propensity score balancing.** $\sigma(e_\mu(A \mid m_G))$ balances `mG`. -/
theorem isBalancingSigma_comap_propensityScore {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Bool} (hmG : mG ≤ mΩ)
    (hA : Measurable A) :
    IsBalancingSigma A (MeasurableSpace.comap (propensityScore A mG μ) inferInstance) mG
      ((measurable_propensityScore A mG μ).comap_le.trans hmG) μ :=
  isBalancingSigma_of_comap_propensityScore_le le_rfl (measurable_propensityScore A mG μ).comap_le
    hmG hA

/-- **Rosenbaum--Rubin reduction:** any balancing `mH ≤ mG` preserves `IsUnconfounded`. -/
theorem IsUnconfounded.of_isBalancingSigma {Ω β₀ β₁ : Type*} {mH mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace β₀] [MeasurableSpace β₁] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Ω → Bool} {Y₀ : Ω → β₀} {Y₁ : Ω → β₁}
    (hmHG : mH ≤ mG) (hmG : mG ≤ mΩ) (hUnc : IsUnconfounded A Y₀ Y₁ mG hmG μ)
    (hBal : IsBalancingSigma A mH mG (hmHG.trans hmG) μ)
    (hA : Measurable A) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁) :
    IsUnconfounded A Y₀ Y₁ mH (hmHG.trans hmG) μ := by
  let mY := MeasurableSpace.comap (fun ω ↦ (Y₀ ω, Y₁ ω)) inferInstance
  have hmY : mY ≤ mΩ := (hY₀.prodMk hY₁).comap_le
  rw [isUnconfounded_iff, condIndep_comap_bool_iff_propensityScore hA (hmHG.trans hmG) hmY]
  exact TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_le
    le_sup_right (sup_le_sup_left hmHG mY) (sup_le hmY hmG)
    (((condIndep_comap_bool_iff_propensityScore hA hmG hmY).mp hUnc).trans
      ((isBalancingSigma_iff_propensityScore_ae_eq hmHG hmG hA).mp hBal))

/-- Conditional unconfoundedness given `mG` descends to every `mH` with
$\sigma(e_\mu(A \mid m_G)) \le m_H \le m_G$. -/
theorem IsUnconfounded.of_comap_propensityScore_le {Ω β₀ β₁ : Type*} {mH mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace β₀] [MeasurableSpace β₁] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Ω → Bool} {Y₀ : Ω → β₀} {Y₁ : Ω → β₁}
    (hcomap : MeasurableSpace.comap (propensityScore A mG μ) inferInstance ≤ mH) (hmHG : mH ≤ mG)
    (hmG : mG ≤ mΩ) (hUnc : IsUnconfounded A Y₀ Y₁ mG hmG μ) (hA : Measurable A)
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁) : IsUnconfounded A Y₀ Y₁ mH (hmHG.trans hmG) μ :=
  hUnc.of_isBalancingSigma hmHG hmG
    (isBalancingSigma_of_comap_propensityScore_le hcomap hmHG hmG hA) hA hY₀ hY₁

/-- **Rosenbaum--Rubin sufficiency** of $\sigma(e_\mu(A \mid m_G))$ for `IsUnconfounded`. -/
theorem IsUnconfounded.comap_propensityScore {Ω β₀ β₁ : Type*} {mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace β₀] [MeasurableSpace β₁] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Ω → Bool} {Y₀ : Ω → β₀} {Y₁ : Ω → β₁} (hmG : mG ≤ mΩ)
    (hUnc : IsUnconfounded A Y₀ Y₁ mG hmG μ) (hA : Measurable A) (hY₀ : Measurable Y₀)
    (hY₁ : Measurable Y₁) :
    IsUnconfounded A Y₀ Y₁ (MeasurableSpace.comap (propensityScore A mG μ) inferInstance)
      ((measurable_propensityScore A mG μ).comap_le.trans hmG) μ :=
  hUnc.of_comap_propensityScore_le le_rfl (measurable_propensityScore A mG μ).comap_le hmG hA hY₀
    hY₁

end RosenbaumRubin

section RegressionAndIPW

/-- Horvitz--Thompson inverse-propensity weighted contrast. -/
noncomputable def horvitzThompsonContrast {Ω : Type*} (A : Ω → Bool) (Yobs e : Ω → ℝ) (ω : Ω) : ℝ :=
  {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω * Yobs ω / e ω -
    {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω * Yobs ω / (1 - e ω)

/-- Definitional equality for `ProbabilityTheory.horvitzThompsonContrast`. -/
theorem horvitzThompsonContrast_def {Ω : Type*} (A : Ω → Bool) (Yobs e : Ω → ℝ) :
    horvitzThompsonContrast A Yobs e = fun ω ↦
      {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω * Yobs ω / e ω -
      {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω * Yobs ω / (1 - e ω) := rfl

/-- Pointwise evaluation of `horvitzThompsonContrast`. -/
@[simp, grind =] theorem horvitzThompsonContrast_apply {Ω : Type*} (A : Ω → Bool)
    (Yobs e : Ω → ℝ) (ω : Ω) :
    horvitzThompsonContrast A Yobs e ω =
      {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω * Yobs ω / e ω -
        {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω * Yobs ω / (1 - e ω) := rfl

private theorem condExp_indicator_arm_mul_potential_ae_eq {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hmG : mG ≤ mΩ)
    {A : Ω → Bool} {Y : Bool → Ω → ℝ} (b : Bool) (hA : Measurable A)
    (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hYb_int : Integrable (Y b) μ) (hUnc : IsUnconfounded A (Y false) (Y true) mG hmG μ) :
    μ[fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome A Y ω | mG] =ᵐ[μ]
      fun ω ↦ μ[{ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) | mG] ω * μ[Y b | mG] ω := by
  let mY := MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance
  have hmY : mY ≤ mΩ := (hY₀_meas.prodMk hY₁_meas).comap_le
  let indb : Ω → ℝ := {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))
  have hindb_int : Integrable indb μ :=
    (integrable_const 1).indicator (hA (measurableSet_singleton b))
  have hindb_bd : ∀ᵐ ω ∂μ, ‖indb ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hprod_eq : (fun ω ↦ indb ω * realizedOutcome A Y ω) = indb * Y b := by
    ext ω; simp only [Pi.mul_apply, indb]; by_cases h : A ω = b <;> simp [h]
  have hprod_int := hYb_int.bdd_mul hindb_int.aestronglyMeasurable hindb_bd
  have hYb_mY : Measurable[mY] (Y b) := by
    cases b
    · exact measurable_fst.comp (comap_measurable (fun ω ↦ (Y false ω, Y true ω)))
    · exact measurable_snd.comp (comap_measurable (fun ω ↦ (Y false ω, Y true ω)))
  have hYb_sm : StronglyMeasurable[mY ⊔ mG] (Y b) :=
    (hYb_mY.mono (le_sup_left : mY ≤ mY ⊔ mG) le_rfl).stronglyMeasurable
  have hproj := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmY hmG hA.comap_le
    (isUnconfounded_iff.mp hUnc).symm ⟨{b}, measurableSet_singleton b, rfl⟩
  have hmid := (condExp_mul_of_stronglyMeasurable_right hYb_sm hprod_int hindb_int).trans
    (EventuallyEq.mul hproj EventuallyEq.rfl)
  have heYb_int := hYb_int.bdd_mul (stronglyMeasurable_condExp.mono hmG).aestronglyMeasurable
    (ae_bdd_norm_condExp_of_ae_bdd_norm (m := mG) hindb_bd)
  rw [hprod_eq]
  exact (condExp_condExp_of_le le_sup_right (sup_le hmY hmG)).symm.trans
    ((condExp_congr_ae hmid).trans
      (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp heYb_int hYb_int))

/-- **Conditional regression factorization (active treatment arm).** -/
theorem condExp_indicator_true_mul_realizedOutcome_ae_eq {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hmG : mG ≤ mΩ)
    {A : Ω → Bool} {Y : Bool → Ω → ℝ} (hA : Measurable A) (hY₀_meas : Measurable (Y false))
    (hY₁_meas : Measurable (Y true)) (hY₁_int : Integrable (Y true) μ)
    (hUnc : IsUnconfounded A (Y false) (Y true) mG hmG μ) :
    μ[fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome A Y ω | mG] =ᵐ[μ]
      fun ω ↦ propensityScore A mG μ ω * μ[Y true | mG] ω :=
  condExp_indicator_arm_mul_potential_ae_eq hmG true hA hY₀_meas hY₁_meas hY₁_int hUnc

/-- **Conditional regression factorization (control arm).** -/
theorem condExp_indicator_false_mul_realizedOutcome_ae_eq {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hmG : mG ≤ mΩ)
    {A : Ω → Bool} {Y : Bool → Ω → ℝ} (hA : Measurable A) (hY₀_meas : Measurable (Y false))
    (hY₁_meas : Measurable (Y true)) (hY₀_int : Integrable (Y false) μ)
    (hUnc : IsUnconfounded A (Y false) (Y true) mG hmG μ) :
    μ[fun ω ↦ {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω *
        realizedOutcome A Y ω | mG] =ᵐ[μ]
      fun ω ↦ (1 - propensityScore A mG μ ω) * μ[Y false | mG] ω :=
  (condExp_indicator_arm_mul_potential_ae_eq hmG false hA hY₀_meas hY₁_meas hY₀_int hUnc).trans <|
    EventuallyEq.mul (condExp_indicator_false_ae_eq_one_sub_propensityScore hmG hA)
      EventuallyEq.rfl

private theorem stronglyMeasurable_inv_real {Ω : Type*} {m : MeasurableSpace Ω} {w : Ω → ℝ}
    (hw : StronglyMeasurable[m] w) : StronglyMeasurable[m] w⁻¹ :=
  (measurable_inv.comp hw.measurable).stronglyMeasurable

private theorem integrable_ipw_term {Ω : Type*} {mG mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hmG : mG ≤ mΩ) {A : Ω → Bool} {Yobs w : Ω → ℝ} {δ : ℝ} (b : Bool) (hA : Measurable A)
    (hYobs : Integrable Yobs μ) (hw_sm : StronglyMeasurable[mG] w) (hδ_pos : 0 < δ)
    (hw_lb : ∀ᵐ ω ∂μ, δ ≤ w ω) :
    Integrable (fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω * Yobs ω / w ω) μ := by
  have hind_meas : Measurable ({ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (hA (measurableSet_singleton b))
  have hrew : (fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω * Yobs ω / w ω) =
      fun ω ↦ ((w ω)⁻¹ * {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω) * Yobs ω := by
    ext ω; ring
  rw [hrew]
  refine hYobs.bdd_mul (c := δ⁻¹)
    (((stronglyMeasurable_inv_real hw_sm).mono hmG).aestronglyMeasurable.mul
      hind_meas.aestronglyMeasurable) ?_
  filter_upwards [hw_lb] with ω hω
  have hw_inv : ‖(w ω)⁻¹‖ ≤ δ⁻¹ := by
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos (hδ_pos.trans_le hω)]; exact inv_anti₀ hδ_pos hω
  have hind_le : ‖{ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 := by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  simpa only [norm_mul, mul_one] using
    mul_le_mul hw_inv hind_le (norm_nonneg _) (inv_nonneg.mpr hδ_pos.le)

/-- Under strict overlap $\delta \le e_\mu(A \mid m_G) \le 1 - \delta$ ($\delta > 0$),
`horvitzThompsonContrast` is Bochner integrable whenever $Y_0, Y_1 \in L^1(\mu)$. -/
theorem integrable_horvitzThompsonContrast {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hmG : mG ≤ mΩ) {A : Ω → Bool} {Y : Bool → Ω → ℝ} {δ : ℝ}
    (hA : Measurable A) (hY₀_int : Integrable (Y false) μ) (hY₁_int : Integrable (Y true) μ)
    (hδ_pos : 0 < δ)
    (hoverlap : ∀ᵐ ω ∂μ, δ ≤ propensityScore A mG μ ω ∧ propensityScore A mG μ ω ≤ 1 - δ) :
    Integrable (horvitzThompsonContrast A (realizedOutcome A Y) (propensityScore A mG μ)) μ := by
  have hYobs : Integrable (realizedOutcome A Y) μ := hY₀_int.realizedOutcome hA hY₁_int
  exact (integrable_ipw_term hmG true hA hYobs (stronglyMeasurable_propensityScore A mG μ)
      hδ_pos (hoverlap.mono fun _ h ↦ h.1)).sub
    (integrable_ipw_term hmG false hA hYobs
      (stronglyMeasurable_const.sub (stronglyMeasurable_propensityScore A mG μ)) hδ_pos
      (hoverlap.mono fun _ h ↦ by linarith [h.2]))

private theorem condExp_ipw_arm_ae_eq {Ω : Type*} {mG mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hmG : mG ≤ mΩ) {A : Ω → Bool} {Y : Bool → Ω → ℝ} {w : Ω → ℝ} {δ : ℝ} (b : Bool)
    (hA : Measurable A) (hY₀_int : Integrable (Y false) μ) (hY₁_int : Integrable (Y true) μ)
    (hw_sm : StronglyMeasurable[mG] w) (hδ_pos : 0 < δ) (hw_lb : ∀ᵐ ω ∂μ, δ ≤ w ω)
    (hfact : μ[fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω *
      realizedOutcome A Y ω | mG] =ᵐ[μ] fun ω ↦ w ω * μ[Y b | mG] ω) :
    μ[fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω *
      realizedOutcome A Y ω / w ω | mG] =ᵐ[μ] μ[Y b | mG] := by
  have hYobs : Integrable (realizedOutcome A Y) μ := hY₀_int.realizedOutcome hA hY₁_int
  let num : Ω → ℝ := fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome A Y ω
  have hnum_int : Integrable num μ := hYobs.bdd_mul (c := 1)
    ((measurable_const.indicator (hA (measurableSet_singleton b))).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
  have hrew : (fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω *
      realizedOutcome A Y ω / w ω) = w⁻¹ * num := by
    ext ω; simp only [Pi.mul_apply, Pi.inv_apply, num]; ring
  have hquot_int : Integrable (w⁻¹ * num) μ := by
    rw [← hrew]; exact integrable_ipw_term hmG b hA hYobs hw_sm hδ_pos hw_lb
  rw [hrew]
  refine (condExp_mul_of_stronglyMeasurable_left
    (stronglyMeasurable_inv_real hw_sm) hquot_int hnum_int).trans ?_
  filter_upwards [hfact, hw_lb] with ω hω_fact hω_lb
  change (w ω)⁻¹ * μ[num | mG] ω = μ[Y b | mG] ω
  rw [hω_fact, inv_mul_cancel_left₀ (hδ_pos.trans_le hω_lb).ne']

/-- **Horvitz--Thompson conditional identification** of CATE under strict overlap. -/
theorem condExp_horvitzThompsonContrast_ae_eq {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hmG : mG ≤ mΩ)
    {A : Ω → Bool} {Y : Bool → Ω → ℝ} {δ : ℝ} (hA : Measurable A)
    (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) μ) (hY₁_int : Integrable (Y true) μ)
    (hUnc : IsUnconfounded A (Y false) (Y true) mG hmG μ) (hδ_pos : 0 < δ)
    (hoverlap : ∀ᵐ ω ∂μ, δ ≤ propensityScore A mG μ ω ∧ propensityScore A mG μ ω ≤ 1 - δ) :
    μ[horvitzThompsonContrast A (realizedOutcome A Y) (propensityScore A mG μ) | mG] =ᵐ[μ]
      condAvgTreatmentEffect Y mG μ := by
  have hYobs : Integrable (realizedOutcome A Y) μ := hY₀_int.realizedOutcome hA hY₁_int
  have he_sm : StronglyMeasurable[mG] (propensityScore A mG μ) :=
    stronglyMeasurable_propensityScore A mG μ
  have h1e_sm : StronglyMeasurable[mG] (fun ω ↦ 1 - propensityScore A mG μ ω) :=
    stronglyMeasurable_const.sub he_sm
  have h₁ : ∀ᵐ ω ∂μ, δ ≤ propensityScore A mG μ ω := hoverlap.mono fun _ h ↦ h.1
  have h₀ : ∀ᵐ ω ∂μ, δ ≤ 1 - propensityScore A mG μ ω := hoverlap.mono fun _ h ↦ by linarith [h.2]
  have ht₁_int := integrable_ipw_term hmG true hA hYobs he_sm hδ_pos h₁
  have ht₀_int := integrable_ipw_term hmG false hA hYobs h1e_sm hδ_pos h₀
  have hc₁ := condExp_ipw_arm_ae_eq hmG true hA hY₀_int hY₁_int he_sm hδ_pos h₁
    (condExp_indicator_true_mul_realizedOutcome_ae_eq hmG hA hY₀_meas hY₁_meas hY₁_int hUnc)
  have hc₀ := condExp_ipw_arm_ae_eq hmG false hA hY₀_int hY₁_int h1e_sm hδ_pos h₀
    (condExp_indicator_false_mul_realizedOutcome_ae_eq hmG hA hY₀_meas hY₁_meas hY₀_int hUnc)
  rw [horvitzThompsonContrast_def]
  exact (condExp_sub ht₁_int ht₀_int mG).trans
    ((EventuallyEq.sub hc₁ hc₀).trans (condAvgTreatmentEffect_ae_eq_sub mG hY₀_int hY₁_int).symm)

/-- **Horvitz--Thompson marginal identification** of `avgTreatmentEffect` under strict overlap. -/
theorem integral_horvitzThompsonContrast {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hmG : mG ≤ mΩ)
    {A : Ω → Bool} {Y : Bool → Ω → ℝ} {δ : ℝ} (hA : Measurable A)
    (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) μ) (hY₁_int : Integrable (Y true) μ)
    (hUnc : IsUnconfounded A (Y false) (Y true) mG hmG μ) (hδ_pos : 0 < δ)
    (hoverlap : ∀ᵐ ω ∂μ, δ ≤ propensityScore A mG μ ω ∧ propensityScore A mG μ ω ≤ 1 - δ) :
    ∫ ω, horvitzThompsonContrast A (realizedOutcome A Y) (propensityScore A mG μ) ω ∂μ =
      avgTreatmentEffect Y μ := by
  rw [← integral_condExp hmG, integral_congr_ae (condExp_horvitzThompsonContrast_ae_eq hmG hA
    hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc hδ_pos hoverlap), integral_condAvgTreatmentEffect hmG]

private theorem integral_indicator_arm_div_weight {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mΩ) {A : Ω → Bool} {w : Ω → ℝ} {δ : ℝ}
    (b : Bool) (hA : Measurable A) (hw_sm : StronglyMeasurable[mG] w) (hδ_pos : 0 < δ)
    (hw_lb : ∀ᵐ ω ∂μ, δ ≤ w ω)
    (hw_eq : μ[{ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) | mG] =ᵐ[μ] w) :
    ∫ ω, {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω / w ω ∂μ = 1 := by
  let indb : Ω → ℝ := {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))
  have hindb_int : Integrable indb μ :=
    (integrable_const 1).indicator (hA (measurableSet_singleton b))
  have hrew : (fun ω ↦ indb ω / w ω) = w⁻¹ * indb := by
    ext ω; simp only [Pi.mul_apply, Pi.inv_apply, div_eq_inv_mul]
  have hquot_int : Integrable (w⁻¹ * indb) μ := by
    convert integrable_ipw_term hmG b hA (integrable_const 1) hw_sm hδ_pos hw_lb using 1
    ext ω; simp only [Pi.mul_apply, Pi.inv_apply]; ring
  have hcond : μ[w⁻¹ * indb | mG] =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    refine (condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_inv_real hw_sm) hquot_int hindb_int).trans ?_
    filter_upwards [hw_eq, hw_lb] with ω hω_eq hω_lb
    change (w ω)⁻¹ * μ[indb | mG] ω = 1
    rw [hω_eq, inv_mul_cancel₀ (hδ_pos.trans_le hω_lb).ne']
  change ∫ ω, indb ω / w ω ∂μ = 1
  rw [hrew, ← integral_condExp hmG, integral_congr_ae hcond, integral_const, probReal_univ,
    smul_eq_mul, mul_one]

/-- On a probability space under $\delta \le e_\mu(A \mid m_G)$ ($\delta > 0$),
$\int \mathbf{1}_{\{A=1\}} / e\,d\mu = 1$. -/
theorem integral_indicator_true_div_propensityScore {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mΩ) {A : Ω → Bool} {δ : ℝ}
    (hA : Measurable A) (hδ_pos : 0 < δ)
    (hoverlap : ∀ᵐ ω ∂μ, δ ≤ propensityScore A mG μ ω) :
    ∫ ω, {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω / propensityScore A mG μ ω ∂μ = 1 :=
  integral_indicator_arm_div_weight hmG true hA (stronglyMeasurable_propensityScore A mG μ)
    hδ_pos hoverlap EventuallyEq.rfl

/-- On a probability space under $e_\mu(A \mid m_G) \le 1 - \delta$ ($\delta > 0$),
$\int \mathbf{1}_{\{A=0\}} / (1 - e)\,d\mu = 1$. -/
theorem integral_indicator_false_div_one_sub_propensityScore {Ω : Type*} {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mΩ) {A : Ω → Bool} {δ : ℝ}
    (hA : Measurable A) (hδ_pos : 0 < δ) (hoverlap : ∀ᵐ ω ∂μ, propensityScore A mG μ ω ≤ 1 - δ) :
    ∫ ω, {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω /
      (1 - propensityScore A mG μ ω) ∂μ = 1 :=
  integral_indicator_arm_div_weight hmG false hA
    (stronglyMeasurable_const.sub (stronglyMeasurable_propensityScore A mG μ)) hδ_pos
    (hoverlap.mono fun _ h ↦ by linarith)
    (condExp_indicator_false_ae_eq_one_sub_propensityScore hmG hA)

end RegressionAndIPW

section Witnesses

private noncomputable def unifBoolProd : Measure (Bool × Bool) := (4 : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsProbabilityMeasureUnifBoolProd : IsProbabilityMeasure unifBoolProd := by
  constructor
  have huniv : (Set.univ : Set (Bool × Bool)).encard = 4 := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool]; rfl
  rw [unifBoolProd, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem unifBoolProd_singleton (p : Bool × Bool) : unifBoolProd {p} = (4 : ℝ≥0∞)⁻¹ := by
  rw [unifBoolProd, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

private theorem integral_unifBoolProd (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂unifBoolProd =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  rw [integral_fintype (f := f) Integrable.of_finite, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, measureReal_def, unifBoolProd_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]; ring

private theorem ae_eq_unifBoolProd_iff {α : Type*} {f g : Bool × Bool → α} :
    f =ᵐ[unifBoolProd] g ↔ ∀ p, f p = g p := by
  refine ⟨fun h p ↦ by_contra fun hp ↦ ?_, Eventually.of_forall⟩
  have h0 := measure_mono_null (fun q hq ↦ Set.mem_singleton_iff.mp hq ▸ hp) h
  rw [unifBoolProd_singleton] at h0; norm_num at h0

private theorem unifBoolProd_real_fst_arm (b : Bool) :
    unifBoolProd.real {p : Bool × Bool | p.1 = b} = 1 / 2 := by
  have hm : MeasurableSet {p : Bool × Bool | p.1 = b} := measurable_fst (measurableSet_singleton b)
  rw [← integral_indicator_one hm, integral_unifBoolProd]
  cases b <;> simp only [Set.indicator_apply, Set.mem_ofPred_eq, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte] <;> norm_num

private theorem unifBoolProd_fst_arm_ne_zero (b : Bool) :
    unifBoolProd {p : Bool × Bool | p.1 = b} ≠ 0 := fun h0 ↦ by
  have hreal : unifBoolProd.real {p | p.1 = b} = 0 := by simp [measureReal_def, h0]
  rw [unifBoolProd_real_fst_arm b] at hreal; norm_num at hreal

/-- **Positive non-vacuity witness for `IsUnconfounded`** on `Bool × Bool`. -/
theorem exists_isUnconfounded_nontrivial :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (A : Ω → Bool) (Y : Bool → Ω → ℝ),
      Measurable A ∧ Measurable (Y false) ∧ Measurable (Y true) ∧
      μ {ω | A ω = true} ≠ 0 ∧ μ {ω | A ω = false} ≠ 0 ∧
      IsUnconfounded A (Y false) (Y true) ⊥ bot_le μ ∧ avgTreatmentEffect Y μ = 1 := by
  let Y : Bool → Bool × Bool → ℝ := fun b p ↦ (if p.2 then 1 else 0) + (if b then 1 else 0)
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, unifBoolProd, inferInstance,
    Prod.fst, Y, measurable_fst, Measurable.of_discrete, Measurable.of_discrete,
    unifBoolProd_fst_arm_ne_zero true, unifBoolProd_fst_arm_ne_zero false, ?_, ?_⟩
  · let g : Bool × Bool → ℝ × ℝ := fun p ↦ (Y false p, Y true p)
    have hfactor : g = (fun b : Bool ↦ (Y false (false, b), Y true (false, b))) ∘ Prod.snd := by
      ext ⟨_, b⟩ <;> simp [g, Y]
    have hcomap_le : MeasurableSpace.comap g inferInstance ≤
        MeasurableSpace.comap (Prod.snd : Bool × Bool → Bool) inferInstance := by
      rw [hfactor, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
    have hCI_snd : CondIndep (⊥ : MeasurableSpace (Bool × Bool))
        (MeasurableSpace.comap Prod.fst inferInstance)
        (MeasurableSpace.comap (Prod.snd : Bool × Bool → Bool) inferInstance)
        bot_le unifBoolProd := by
      rw [condIndep_comap_bool_iff_propensityScore measurable_fst bot_le
        (measurable_snd : Measurable (Prod.snd : Bool × Bool → Bool)).comap_le,
        sup_bot_eq, propensityScore_def, propensityScore_def, condExp_bot]
      refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
        (measurable_snd : Measurable (Prod.snd : Bool × Bool → Bool))
        Integrable.of_finite Integrable.of_finite
        stronglyMeasurable_const.aestronglyMeasurable fun b ↦ ?_).symm
      have hmb := (measurable_snd : Measurable (Prod.snd : Bool × Bool → Bool))
        (measurableSet_singleton b)
      rw [← integral_indicator hmb, ← integral_indicator hmb, integral_unifBoolProd,
        integral_unifBoolProd, integral_unifBoolProd]
      cases b <;> simp only [Set.indicator_apply, Set.mem_ofPred_eq, Bool.false_eq_true,
        ↓reduceIte] <;> norm_num
    exact isUnconfounded_iff.mpr (condIndep_of_condIndep_of_le_right hCI_snd hcomap_le)
  · rw [avgTreatmentEffect_def, integral_unifBoolProd]
    simp only [Y, ↓reduceIte, Bool.false_eq_true]; norm_num

/-- **Negative confounding witness** separating naive arm contrast from `avgTreatmentEffect`. -/
theorem exists_not_isUnconfounded_and_setAverage_sub_ne_ate :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (A : Ω → Bool) (Y : Bool → Ω → ℝ),
      Measurable A ∧ Measurable (Y false) ∧ Measurable (Y true) ∧
      μ {ω | A ω = true} ≠ 0 ∧ μ {ω | A ω = false} ≠ 0 ∧
      ¬ IsUnconfounded A (Y false) (Y true) ⊥ bot_le μ ∧
      (⨍ ω in {ω | A ω = true}, realizedOutcome A Y ω ∂μ) -
        (⨍ ω in {ω | A ω = false}, realizedOutcome A Y ω ∂μ) ≠ avgTreatmentEffect Y μ := by
  let Y : Bool → Bool × Bool → ℝ := fun _ p ↦ if p.1 then 1 else 0
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, unifBoolProd, inferInstance,
    Prod.fst, Y, measurable_fst, Measurable.of_discrete, Measurable.of_discrete,
    unifBoolProd_fst_arm_ne_zero true, unifBoolProd_fst_arm_ne_zero false, ?_, ?_⟩
  · intro hUnc
    have hYm : Measurable fun p : Bool × Bool ↦ (Y false p, Y true p) := Measurable.of_discrete
    have h := (condIndep_iff _ _ _ bot_le measurable_fst.comap_le hYm.comap_le _).mp
      (isUnconfounded_iff.mp hUnc) {p | p.1 = true} {p | (Y false p, Y true p) = (1, 1)}
      ⟨{true}, measurableSet_singleton _, rfl⟩ ⟨{(1, 1)}, measurableSet_singleton _, rfl⟩
    rw [condExp_bot, condExp_bot, condExp_bot, ae_eq_unifBoolProd_iff] at h
    have hval := h (true, true)
    simp only [Y, Pi.mul_apply, integral_unifBoolProd, Set.indicator_apply, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Prod.mk.injEq, and_self, Bool.false_eq_true, ↓reduceIte] at hval
    norm_num at hval
  · have hav (b : Bool) :
        ⨍ p in {p : Bool × Bool | p.1 = b}, realizedOutcome Prod.fst Y p ∂unifBoolProd =
          if b then 1 else 0 := by
      have hm : MeasurableSet {p : Bool × Bool | p.1 = b} :=
        measurable_fst (measurableSet_singleton b)
      rw [setAverage_eq, unifBoolProd_real_fst_arm b, ← integral_indicator hm,
        integral_unifBoolProd]
      cases b <;> simp only [Y, realizedOutcome_apply, Set.indicator_apply, Set.mem_ofPred_eq,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, smul_eq_mul] <;> norm_num
    have hate : avgTreatmentEffect Y unifBoolProd = 0 := by
      rw [avgTreatmentEffect_def, integral_unifBoolProd]; simp only [Y, sub_self]; norm_num
    rw [hav true, hav false, hate]; norm_num

/-- **Positive non-vacuity witness for `IsBalancingSigma`.** -/
theorem exists_isBalancingSigma_nontrivial :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (A : Ω → Bool) (mH : MeasurableSpace Ω)
      (hmH : mH ≤ mΩ), @Measurable Ω Bool mΩ inferInstance A ∧ IsBalancingSigma A mH mΩ hmH μ :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, unifBoolProd, inferInstance, Prod.fst,
    MeasurableSpace.comap (propensityScore Prod.fst inferInstance unifBoolProd) inferInstance,
    (measurable_propensityScore Prod.fst inferInstance unifBoolProd).comap_le, measurable_fst,
    isBalancingSigma_comap_propensityScore le_rfl measurable_fst⟩

/-- **Negative non-vacuity witness for `IsBalancingSigma`.** -/
theorem exists_not_isBalancingSigma_nontrivial :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (A : Ω → Bool),
      Measurable A ∧ ¬ IsBalancingSigma A ⊥ mΩ bot_le μ := by
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, unifBoolProd, inferInstance,
    Prod.fst, measurable_fst, fun hBal ↦ ?_⟩
  have h := (condIndep_iff _ _ _ bot_le measurable_fst.comap_le le_rfl _).mp
    (isBalancingSigma_iff.mp hBal) {p | p.1 = true} {p | p.1 = true}
    ⟨{true}, measurableSet_singleton _, rfl⟩ (measurable_fst (measurableSet_singleton _))
  rw [condExp_bot, condExp_bot, ae_eq_unifBoolProd_iff] at h
  have hval := h (true, true)
  simp only [Pi.mul_apply, integral_unifBoolProd, Set.indicator_apply, Set.mem_inter_iff,
    Set.mem_ofPred_eq, and_self, Bool.false_eq_true, ↓reduceIte] at hval
  norm_num at hval

end Witnesses

end

end ProbabilityTheory
