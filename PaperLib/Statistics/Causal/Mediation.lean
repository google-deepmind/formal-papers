module

public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Counterfactual Causal Mediation Analysis, Sequential Ignorability, and Structural Decomposition

Counterfactual causal mediation analysis on measurable spaces and real Banach spaces:

1. **Counterfactual mediation functionals**: `naturalDirectEffect`, `avgNaturalDirectEffect`,
   `naturalIndirectEffect`, `avgNaturalIndirectEffect`, `totalMediationEffect`,
   `avgTotalMediationEffect`, and bridges to `individualEffect`, `avgTreatmentEffect`, and
   `realizedOutcome`.
2. **Nonparametric decomposition and interaction symmetry**: exact additive decompositions
   `totalMediationEffect_eq_add`, `totalMediationEffect_eq_add_symm`,
   `avgTotalMediationEffect_eq_add`, `avgTotalMediationEffect_eq_add_symm`, expected-contrast
   symmetry across arms, and `HasNoMediatorInteraction` invariance theorems.
3. **Sequential ignorability and nonparametric identification**: `IsSequentialIgnorable`,
   design-satisfaction theorems (`isSequentialIgnorable_of_deterministic_assignment`,
   `isSequentialIgnorable_of_baseline_mediator`, `isSequentialIgnorable_of_indep_noise`,
   `isSequentialIgnorable_of_indepFun`), outcome--mediator independence
   (`IsSequentialIgnorable.indepFun_outcome_mediator`), and Pearl's mediation formulas
   (`IsSequentialIgnorable.avgNaturalDirectEffect_eq_obs_sum`,
   `IsSequentialIgnorable.avgNaturalIndirectEffect_eq_obs_sum`).
4. **Linear structural causal mediation**: `linearSem_naturalDirectEffect`,
   `linearSem_naturalIndirectEffect`, `linearSem_avgNaturalDirectEffect`,
   `linearSem_avgNaturalIndirectEffect`, `linearSem_avgTotalMediationEffect`,
   `linearSem_integral_nested`, `linearSem_avgNaturalIndirectEffect_of_armNoise`, and
   `linearSem_avgTotalMediationEffect_of_armNoise`.
5. **Nontrivial separation witnesses**: `exists_nonzero_mediation_effects`,
   `exists_masked_totalMediationEffect_zero`, `exists_mediatorInteraction_asymmetry`,
   `exists_isSequentialIgnorable_nontrivial`, and
   `exists_not_isSequentialIgnorable_of_randomized_treatment`.

## References

* Cyrille Yetuyetu Kesiku, Begonya Garcia-Zapirain, *How Quantum Circuits Actually Learn: A
  Causal Identification of Genuine Quantum Contributions*, arXiv:2603.16321 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Potential-Outcomes Mediation Functionals -/

section MediationFunctionals

variable {Ω ℳ G E : Type*}

/-- Unit-level natural direct effect
$Y(1, M_{t_0}(\omega), \omega) - Y(0, M_{t_0}(\omega), \omega)$. -/
def naturalDirectEffect [Sub G] (Y : Bool → ℳ → Ω → G) (M : Bool → Ω → ℳ)
    (t₀ : Bool) (ω : Ω) : G :=
  Y true (M t₀ ω) ω - Y false (M t₀ ω) ω

/-- Definitional equality for `ProbabilityTheory.naturalDirectEffect`. -/
theorem naturalDirectEffect_def [Sub G] (Y : Bool → ℳ → Ω → G) (M : Bool → Ω → ℳ)
    (t₀ : Bool) :
    naturalDirectEffect Y M t₀ = fun ω ↦ Y true (M t₀ ω) ω - Y false (M t₀ ω) ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.naturalDirectEffect`. -/
@[simp, grind =] theorem naturalDirectEffect_apply [Sub G] (Y : Bool → ℳ → Ω → G)
    (M : Bool → Ω → ℳ) (t₀ : Bool) (ω : Ω) :
    naturalDirectEffect Y M t₀ ω = Y true (M t₀ ω) ω - Y false (M t₀ ω) ω := rfl

/-- `naturalDirectEffect` equals `individualEffect` of the $M_{t_0}$-frozen outcome schedule. -/
theorem naturalDirectEffect_eq_individualEffect [Sub G] (Y : Bool → ℳ → Ω → G)
    (M : Bool → Ω → ℳ) (t₀ : Bool) (ω : Ω) :
    naturalDirectEffect Y M t₀ ω = individualEffect (fun t ω' ↦ Y t (M t₀ ω') ω') ω := rfl

/-- Average natural direct effect $\int_\Omega \mathrm{NDE}_{t_0}(\omega)\,d\mu(\omega)$. -/
noncomputable def avgNaturalDirectEffect [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Y : Bool → ℳ → Ω → E) (M : Bool → Ω → ℳ) (t₀ : Bool)
    (μ : Measure Ω) : E :=
  ∫ ω, naturalDirectEffect Y M t₀ ω ∂μ

/-- Definitional equality for `ProbabilityTheory.avgNaturalDirectEffect`. -/
theorem avgNaturalDirectEffect_def [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Y : Bool → ℳ → Ω → E) (M : Bool → Ω → ℳ) (t₀ : Bool)
    (μ : Measure Ω) :
    avgNaturalDirectEffect Y M t₀ μ = ∫ ω, naturalDirectEffect Y M t₀ ω ∂μ := rfl

/-- Linearity of `avgNaturalDirectEffect` for Bochner-integrable counterfactual arms. -/
theorem avgNaturalDirectEffect_eq_sub [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ} {t₀ : Bool}
    (h₀ : Integrable (fun ω ↦ Y false (M t₀ ω) ω) μ)
    (h₁ : Integrable (fun ω ↦ Y true (M t₀ ω) ω) μ) :
    avgNaturalDirectEffect Y M t₀ μ =
      (∫ ω, Y true (M t₀ ω) ω ∂μ) - ∫ ω, Y false (M t₀ ω) ω ∂μ :=
  integral_sub h₁ h₀

/-- Unit-level natural indirect effect $Y(t_1, M_1(\omega), \omega) - Y(t_1, M_0(\omega), \omega)$.
-/
def naturalIndirectEffect [Sub G] (Y : Bool → ℳ → Ω → G) (M : Bool → Ω → ℳ)
    (t₁ : Bool) (ω : Ω) : G :=
  Y t₁ (M true ω) ω - Y t₁ (M false ω) ω

/-- Definitional equality for `ProbabilityTheory.naturalIndirectEffect`. -/
theorem naturalIndirectEffect_def [Sub G] (Y : Bool → ℳ → Ω → G) (M : Bool → Ω → ℳ)
    (t₁ : Bool) :
    naturalIndirectEffect Y M t₁ = fun ω ↦ Y t₁ (M true ω) ω - Y t₁ (M false ω) ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.naturalIndirectEffect`. -/
@[simp, grind =] theorem naturalIndirectEffect_apply [Sub G] (Y : Bool → ℳ → Ω → G)
    (M : Bool → Ω → ℳ) (t₁ : Bool) (ω : Ω) :
    naturalIndirectEffect Y M t₁ ω = Y t₁ (M true ω) ω - Y t₁ (M false ω) ω := rfl

/-- Average natural indirect effect $\int_\Omega \mathrm{NIE}_{t_1}(\omega)\,d\mu(\omega)$. -/
noncomputable def avgNaturalIndirectEffect [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Y : Bool → ℳ → Ω → E) (M : Bool → Ω → ℳ) (t₁ : Bool)
    (μ : Measure Ω) : E :=
  ∫ ω, naturalIndirectEffect Y M t₁ ω ∂μ

/-- Definitional equality for `ProbabilityTheory.avgNaturalIndirectEffect`. -/
theorem avgNaturalIndirectEffect_def [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Y : Bool → ℳ → Ω → E) (M : Bool → Ω → ℳ) (t₁ : Bool)
    (μ : Measure Ω) :
    avgNaturalIndirectEffect Y M t₁ μ = ∫ ω, naturalIndirectEffect Y M t₁ ω ∂μ := rfl

/-- Linearity of `avgNaturalIndirectEffect` for Bochner-integrable counterfactual arms. -/
theorem avgNaturalIndirectEffect_eq_sub [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ} {t₁ : Bool}
    (h₀ : Integrable (fun ω ↦ Y t₁ (M false ω) ω) μ)
    (h₁ : Integrable (fun ω ↦ Y t₁ (M true ω) ω) μ) :
    avgNaturalIndirectEffect Y M t₁ μ =
      (∫ ω, Y t₁ (M true ω) ω ∂μ) - ∫ ω, Y t₁ (M false ω) ω ∂μ :=
  integral_sub h₁ h₀

/-- Unit-level total mediation effect $Y(1, M_1(\omega), \omega) - Y(0, M_0(\omega), \omega)$. -/
def totalMediationEffect [Sub G] (Y : Bool → ℳ → Ω → G) (M : Bool → Ω → ℳ)
    (ω : Ω) : G :=
  Y true (M true ω) ω - Y false (M false ω) ω

/-- Definitional equality for `ProbabilityTheory.totalMediationEffect`. -/
theorem totalMediationEffect_def [Sub G] (Y : Bool → ℳ → Ω → G) (M : Bool → Ω → ℳ) :
    totalMediationEffect Y M = fun ω ↦ Y true (M true ω) ω - Y false (M false ω) ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.totalMediationEffect`. -/
@[simp, grind =] theorem totalMediationEffect_apply [Sub G] (Y : Bool → ℳ → Ω → G)
    (M : Bool → Ω → ℳ) (ω : Ω) :
    totalMediationEffect Y M ω = Y true (M true ω) ω - Y false (M false ω) ω := rfl

/-- Pointwise bridge identifying `totalMediationEffect Y M` with `individualEffect` of the
composed potential outcome `fun t ω ↦ Y t (M t ω) ω`. -/
theorem totalMediationEffect_eq_individualEffect [Sub G] (Y : Bool → ℳ → Ω → G)
    (M : Bool → Ω → ℳ) (ω : Ω) :
    totalMediationEffect Y M ω = individualEffect (fun t ω' ↦ Y t (M t ω') ω') ω := rfl

/-- Functional bridge identifying `totalMediationEffect Y M` with `individualEffect` of the
composed potential outcome `fun t ω ↦ Y t (M t ω) ω`. -/
theorem totalMediationEffect_eq_individualEffect_fun [Sub G] (Y : Bool → ℳ → Ω → G)
    (M : Bool → Ω → ℳ) :
    totalMediationEffect Y M = individualEffect (fun t ω ↦ Y t (M t ω) ω) := rfl

/-- Average total mediation effect
$\int_\Omega \bigl(Y(1, M_1(\omega), \omega) - Y(0, M_0(\omega), \omega)\bigr)\,d\mu(\omega)$. -/
noncomputable def avgTotalMediationEffect [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Y : Bool → ℳ → Ω → E) (M : Bool → Ω → ℳ) (μ : Measure Ω) : E :=
  ∫ ω, totalMediationEffect Y M ω ∂μ

/-- Definitional equality for `ProbabilityTheory.avgTotalMediationEffect`. -/
theorem avgTotalMediationEffect_def [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Y : Bool → ℳ → Ω → E) (M : Bool → Ω → ℳ) (μ : Measure Ω) :
    avgTotalMediationEffect Y M μ = ∫ ω, totalMediationEffect Y M ω ∂μ := rfl

/-- Bridge identifying `avgTotalMediationEffect Y M μ` with `avgTreatmentEffect` of the
composed potential outcome `fun t ω ↦ Y t (M t ω) ω`. -/
theorem avgTotalMediationEffect_eq_avgTreatmentEffect [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Bool → ℳ → Ω → E)
    (M : Bool → Ω → ℳ) (μ : Measure Ω) :
    avgTotalMediationEffect Y M μ = avgTreatmentEffect (fun t ω ↦ Y t (M t ω) ω) μ := rfl

/-- Linearity of `avgTotalMediationEffect` for Bochner-integrable composed potential outcomes. -/
theorem avgTotalMediationEffect_eq_sub [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ}
    (h₀ : Integrable (fun ω ↦ Y false (M false ω) ω) μ)
    (h₁ : Integrable (fun ω ↦ Y true (M true ω) ω) μ) :
    avgTotalMediationEffect Y M μ =
      (∫ ω, Y true (M true ω) ω ∂μ) - ∫ ω, Y false (M false ω) ω ∂μ :=
  integral_sub h₁ h₀

/-- Consistency bridge for the realized composed outcome
$Y(T(\omega), M^{\mathrm{obs}}(\omega), \omega)$. -/
theorem realizedOutcome_mediation_eq (T : Ω → Bool) (M : Bool → Ω → ℳ)
    (Y : Bool → ℳ → Ω → G) (ω : Ω) :
    realizedOutcome T (fun t ω' ↦ Y t (M t ω') ω') ω =
      Y (T ω) (realizedOutcome T M ω) ω := rfl

end MediationFunctionals

/-! ### 2. Nonparametric Counterfactual Effect Decomposition and Interaction Symmetry -/

section NonparametricDecomposition

variable {Ω ℳ G E : Type*}

/-- **Nonparametric counterfactual mediation decomposition (pure NDE + total NIE):**
$Y(1, M_1(\omega), \omega) - Y(0, M_0(\omega), \omega) =
\mathrm{NDE}_0(\omega) + \mathrm{NIE}_1(\omega)$. -/
theorem totalMediationEffect_eq_add [AddCommGroup G] (Y : Bool → ℳ → Ω → G)
    (M : Bool → Ω → ℳ) (ω : Ω) :
    totalMediationEffect Y M ω =
      naturalDirectEffect Y M false ω + naturalIndirectEffect Y M true ω := by
  simp only [totalMediationEffect_apply, naturalDirectEffect_apply, naturalIndirectEffect_apply]
  abel

/-- **Symmetric nonparametric counterfactual mediation decomposition (total NDE + pure NIE):**
$Y(1, M_1(\omega), \omega) - Y(0, M_0(\omega), \omega) =
\mathrm{NDE}_1(\omega) + \mathrm{NIE}_0(\omega)$. -/
theorem totalMediationEffect_eq_add_symm [AddCommGroup G] (Y : Bool → ℳ → Ω → G)
    (M : Bool → Ω → ℳ) (ω : Ω) :
    totalMediationEffect Y M ω =
      naturalDirectEffect Y M true ω + naturalIndirectEffect Y M false ω := by
  simp only [totalMediationEffect_apply, naturalDirectEffect_apply, naturalIndirectEffect_apply]
  abel

/-- **Population counterfactual mediation decomposition (pure NDE + total NIE).** -/
theorem avgTotalMediationEffect_eq_add [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ}
    (hNDE : Integrable (naturalDirectEffect Y M false) μ)
    (hNIE : Integrable (naturalIndirectEffect Y M true) μ) :
    avgTotalMediationEffect Y M μ =
      avgNaturalDirectEffect Y M false μ + avgNaturalIndirectEffect Y M true μ := by
  rw [avgTotalMediationEffect_def, avgNaturalDirectEffect_def, avgNaturalIndirectEffect_def]
  simp_rw [totalMediationEffect_eq_add]
  exact integral_add hNDE hNIE

/-- **Symmetric population counterfactual mediation decomposition (total NDE + pure NIE).** -/
theorem avgTotalMediationEffect_eq_add_symm [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ}
    (hNDE : Integrable (naturalDirectEffect Y M true) μ)
    (hNIE : Integrable (naturalIndirectEffect Y M false) μ) :
    avgTotalMediationEffect Y M μ =
      avgNaturalDirectEffect Y M true μ + avgNaturalIndirectEffect Y M false μ := by
  rw [avgTotalMediationEffect_def, avgNaturalDirectEffect_def, avgNaturalIndirectEffect_def]
  simp_rw [totalMediationEffect_eq_add_symm]
  exact integral_add hNDE hNIE

/-- Population mediation decomposition from integrability of $Y(1, M_1)$, $Y(1, M_0)$, $Y(0, M_0)$.
-/
theorem avgTotalMediationEffect_eq_add_of_integrable [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ}
    (h₁₁ : Integrable (fun ω ↦ Y true (M true ω) ω) μ)
    (h₁₀ : Integrable (fun ω ↦ Y true (M false ω) ω) μ)
    (h₀₀ : Integrable (fun ω ↦ Y false (M false ω) ω) μ) :
    avgTotalMediationEffect Y M μ =
      avgNaturalDirectEffect Y M false μ + avgNaturalIndirectEffect Y M true μ :=
  avgTotalMediationEffect_eq_add (h₁₀.sub h₀₀) (h₁₁.sub h₁₀)

/-- Symmetric population mediation decomposition from integrability of $Y(1, M_1)$, $Y(0, M_1)$,
$Y(0, M_0)$. -/
theorem avgTotalMediationEffect_eq_add_symm_of_integrable [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ}
    (h₁₁ : Integrable (fun ω ↦ Y true (M true ω) ω) μ)
    (h₀₁ : Integrable (fun ω ↦ Y false (M true ω) ω) μ)
    (h₀₀ : Integrable (fun ω ↦ Y false (M false ω) ω) μ) :
    avgTotalMediationEffect Y M μ =
      avgNaturalDirectEffect Y M true μ + avgNaturalIndirectEffect Y M false μ :=
  avgTotalMediationEffect_eq_add_symm (h₁₁.sub h₀₁) (h₀₁.sub h₀₀)

/-- Equality of expected natural indirect effects across arms implies equality of expected natural
direct effects across baseline mediator arms. -/
theorem avgNaturalDirectEffect_true_eq_false_of_indirect [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ}
    (hNDE₀ : Integrable (naturalDirectEffect Y M false) μ)
    (hNIE₁ : Integrable (naturalIndirectEffect Y M true) μ)
    (hNDE₁ : Integrable (naturalDirectEffect Y M true) μ)
    (hNIE₀ : Integrable (naturalIndirectEffect Y M false) μ)
    (hEq : avgNaturalIndirectEffect Y M true μ = avgNaturalIndirectEffect Y M false μ) :
    avgNaturalDirectEffect Y M true μ = avgNaturalDirectEffect Y M false μ := by
  have h1 := avgTotalMediationEffect_eq_add hNDE₀ hNIE₁
  have h2 := avgTotalMediationEffect_eq_add_symm hNDE₁ hNIE₀
  rw [hEq] at h1
  exact add_right_cancel (h2.symm.trans h1)

/-- Equality of expected natural direct effects across arms implies equality of expected natural
indirect effects across treatment arms. -/
theorem avgNaturalIndirectEffect_true_eq_false_of_direct [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ}
    (hNDE₀ : Integrable (naturalDirectEffect Y M false) μ)
    (hNIE₁ : Integrable (naturalIndirectEffect Y M true) μ)
    (hNDE₁ : Integrable (naturalDirectEffect Y M true) μ)
    (hNIE₀ : Integrable (naturalIndirectEffect Y M false) μ)
    (hEq : avgNaturalDirectEffect Y M true μ = avgNaturalDirectEffect Y M false μ) :
    avgNaturalIndirectEffect Y M true μ = avgNaturalIndirectEffect Y M false μ := by
  have h1 := avgTotalMediationEffect_eq_add hNDE₀ hNIE₁
  have h2 := avgTotalMediationEffect_eq_add_symm hNDE₁ hNIE₀
  rw [hEq] at h2
  exact add_left_cancel (h1.symm.trans h2)

/-- Equivalence between expected direct-effect symmetry and expected indirect-effect symmetry. -/
theorem avgNaturalDirectEffect_true_eq_false_iff [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ}
    (hNDE₀ : Integrable (naturalDirectEffect Y M false) μ)
    (hNIE₁ : Integrable (naturalIndirectEffect Y M true) μ)
    (hNDE₁ : Integrable (naturalDirectEffect Y M true) μ)
    (hNIE₀ : Integrable (naturalIndirectEffect Y M false) μ) :
    avgNaturalDirectEffect Y M true μ = avgNaturalDirectEffect Y M false μ ↔
      avgNaturalIndirectEffect Y M true μ = avgNaturalIndirectEffect Y M false μ :=
  ⟨avgNaturalIndirectEffect_true_eq_false_of_direct hNDE₀ hNIE₁ hNDE₁ hNIE₀,
    avgNaturalDirectEffect_true_eq_false_of_indirect hNDE₀ hNIE₁ hNDE₁ hNIE₀⟩

/-- Absence of treatment--mediator interaction in expectation with linear mediator response `L`:
$\int_\Omega (Y(t, m, \omega) - Y(t, m', \omega))\,d\mu(\omega) = L(m - m')$ for all `t, m, m'`.
-/
def HasNoMediatorInteraction [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup ℳ] [Module ℝ ℳ] (Y : Bool → ℳ → Ω → E) (L : ℳ →ₗ[ℝ] E)
    (μ : Measure Ω) : Prop :=
  ∀ t : Bool, ∀ m m' : ℳ, (∫ ω, (Y t m ω - Y t m' ω) ∂μ) = L (m - m')

/-- Definitional equality for `ProbabilityTheory.HasNoMediatorInteraction`. -/
theorem hasNoMediatorInteraction_def [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommGroup ℳ] [Module ℝ ℳ] (Y : Bool → ℳ → Ω → E)
    (L : ℳ →ₗ[ℝ] E) (μ : Measure Ω) :
    HasNoMediatorInteraction Y L μ =
      ∀ t : Bool, ∀ m m' : ℳ, (∫ ω, (Y t m ω - Y t m' ω) ∂μ) = L (m - m') := rfl

/-- Characterization of `ProbabilityTheory.HasNoMediatorInteraction`. -/
@[simp, grind =] theorem hasNoMediatorInteraction_iff [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup ℳ] [Module ℝ ℳ]
    {Y : Bool → ℳ → Ω → E} {L : ℳ →ₗ[ℝ] E} {μ : Measure Ω} :
    HasNoMediatorInteraction Y L μ ↔
      ∀ t : Bool, ∀ m m' : ℳ, (∫ ω, (Y t m ω - Y t m' ω) ∂μ) = L (m - m') := Iff.rfl

/-- Pointwise absence of treatment--mediator interaction implies `HasNoMediatorInteraction`. -/
theorem hasNoMediatorInteraction_of_pointwise [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [AddCommGroup ℳ] [Module ℝ ℳ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Bool → ℳ → Ω → E} {L : ℳ →ₗ[ℝ] E}
    (hpt : ∀ t : Bool, ∀ m m' : ℳ, ∀ ω : Ω, Y t m ω - Y t m' ω = L (m - m')) :
    HasNoMediatorInteraction Y L μ := by
  intro t m m'
  simp_rw [hpt t m m']
  rw [integral_const, probReal_univ, one_smul]

/-- Under pointwise absence of treatment--mediator interaction, pure and total natural indirect
effects coincide in expectation. -/
theorem avgNaturalIndirectEffect_true_eq_false_of_pointwise [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup ℳ] [Module ℝ ℳ]
    {μ : Measure Ω} {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ} {L : ℳ →ₗ[ℝ] E}
    (hpt : ∀ t : Bool, ∀ m m' : ℳ, ∀ ω : Ω, Y t m ω - Y t m' ω = L (m - m')) :
    avgNaturalIndirectEffect Y M true μ = avgNaturalIndirectEffect Y M false μ := by
  rw [avgNaturalIndirectEffect_def, avgNaturalIndirectEffect_def]
  congr 1
  ext ω
  simp only [naturalIndirectEffect_apply, hpt true, hpt false]

/-- Under pointwise absence of treatment--mediator interaction and integrability, pure and total
natural direct effects coincide in expectation. -/
theorem avgNaturalDirectEffect_true_eq_false_of_pointwise [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup ℳ] [Module ℝ ℳ]
    {μ : Measure Ω} {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ} {L : ℳ →ₗ[ℝ] E}
    (hpt : ∀ t : Bool, ∀ m m' : ℳ, ∀ ω : Ω, Y t m ω - Y t m' ω = L (m - m'))
    (hNDE₀ : Integrable (naturalDirectEffect Y M false) μ)
    (hNIE₁ : Integrable (naturalIndirectEffect Y M true) μ)
    (hNDE₁ : Integrable (naturalDirectEffect Y M true) μ)
    (hNIE₀ : Integrable (naturalIndirectEffect Y M false) μ) :
    avgNaturalDirectEffect Y M true μ = avgNaturalDirectEffect Y M false μ :=
  avgNaturalDirectEffect_true_eq_false_of_indirect hNDE₀ hNIE₁ hNDE₁ hNIE₀
    (avgNaturalIndirectEffect_true_eq_false_of_pointwise hpt)

/-- Under `HasNoMediatorInteraction Y L μ`, when potential outcomes factor through a measurable
random element `Θ` independent of `(M false, M true)` on a probability space,
`avgNaturalIndirectEffect Y M true μ = avgNaturalIndirectEffect Y M false μ`. -/
theorem HasNoMediatorInteraction.avgNaturalIndirectEffect_eq {Ω ℳ E 𝒵 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ℳ] [MeasurableSpace 𝒵]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup ℳ] [Module ℝ ℳ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ} {L : ℳ →ₗ[ℝ] E}
    (hNoInt : HasNoMediatorInteraction Y L μ) {Θ : Ω → 𝒵} (hΘ : Measurable Θ)
    (hM₀ : Measurable (M false)) (hM₁ : Measurable (M true))
    {f : Bool → ℳ → 𝒵 → E} (hf : ∀ t m ω, Y t m ω = f t m (Θ ω))
    (hint : ∀ t : Bool, Integrable (fun p : 𝒵 × (ℳ × ℳ) ↦ f t p.2.2 p.1 - f t p.2.1 p.1)
      ((μ.map Θ).prod (μ.map (fun ω ↦ (M false ω, M true ω)))))
    (hInd : IndepFun Θ (fun ω ↦ (M false ω, M true ω)) μ) :
    avgNaturalIndirectEffect Y M true μ = avgNaturalIndirectEffect Y M false μ := by
  let Mpair : Ω → ℳ × ℳ := fun ω ↦ (M false ω, M true ω)
  have hMp : Measurable Mpair := hM₀.prodMk hM₁
  have hmap : μ.map (fun ω ↦ (Θ ω, Mpair ω)) = (μ.map Θ).prod (μ.map Mpair) :=
    hInd.map_prod_eq_prod_map_map hΘ.aemeasurable hMp.aemeasurable
  have harm (t₁ : Bool) : avgNaturalIndirectEffect Y M t₁ μ =
      ∫ p : ℳ × ℳ, L (p.2 - p.1) ∂(μ.map Mpair) := by
    let g : 𝒵 × (ℳ × ℳ) → E := fun p ↦ f t₁ p.2.2 p.1 - f t₁ p.2.1 p.1
    have hcomp : ∀ ω, naturalIndirectEffect Y M t₁ ω = g (Θ ω, Mpair ω) := fun ω ↦ by
      simp only [naturalIndirectEffect_apply, hf, g, Mpair]
    have hg_int : Integrable g (μ.map (fun ω ↦ (Θ ω, Mpair ω))) := by
      rw [hmap]; exact hint t₁
    rw [avgNaturalIndirectEffect_def]
    simp_rw [hcomp]
    rw [← integral_map (hΘ.prodMk hMp).aemeasurable hg_int.aestronglyMeasurable, hmap,
      integral_prod_symm g (hint t₁)]
    refine integral_congr_ae ?_
    filter_upwards [(hint t₁).prod_left_ae] with p hp
    rw [integral_map hΘ.aemeasurable hp.aestronglyMeasurable]
    simp_rw [← hf]
    exact hNoInt t₁ p.2 p.1
  rw [harm true, harm false]

/-- Under `HasNoMediatorInteraction Y L μ`, independence of `Θ` from `(M false, M true)`, and
integrability of the four mediation contrasts, `avgNaturalDirectEffect Y M true μ` equals
`avgNaturalDirectEffect Y M false μ`. -/
theorem HasNoMediatorInteraction.avgNaturalDirectEffect_eq {Ω ℳ E 𝒵 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ℳ] [MeasurableSpace 𝒵]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup ℳ] [Module ℝ ℳ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ} {L : ℳ →ₗ[ℝ] E}
    (hNoInt : HasNoMediatorInteraction Y L μ) {Θ : Ω → 𝒵} (hΘ : Measurable Θ)
    (hM₀ : Measurable (M false)) (hM₁ : Measurable (M true))
    {f : Bool → ℳ → 𝒵 → E} (hf : ∀ t m ω, Y t m ω = f t m (Θ ω))
    (hint : ∀ t : Bool, Integrable (fun p : 𝒵 × (ℳ × ℳ) ↦ f t p.2.2 p.1 - f t p.2.1 p.1)
      ((μ.map Θ).prod (μ.map (fun ω ↦ (M false ω, M true ω)))))
    (hInd : IndepFun Θ (fun ω ↦ (M false ω, M true ω)) μ)
    (hNDE₀ : Integrable (naturalDirectEffect Y M false) μ)
    (hNIE₁ : Integrable (naturalIndirectEffect Y M true) μ)
    (hNDE₁ : Integrable (naturalDirectEffect Y M true) μ)
    (hNIE₀ : Integrable (naturalIndirectEffect Y M false) μ) :
    avgNaturalDirectEffect Y M true μ = avgNaturalDirectEffect Y M false μ :=
  avgNaturalDirectEffect_true_eq_false_of_indirect hNDE₀ hNIE₁ hNDE₁ hNIE₀
    (hNoInt.avgNaturalIndirectEffect_eq hΘ hM₀ hM₁ hf hint hInd)

end NonparametricDecomposition

/-! ### 3. Sequential Ignorability and Nonparametric Mediation Identification -/

section SequentialIgnorability

/-- **Sequential ignorability (Imai--Keele--Yamamoto 2010):**
(1) `T` is independent of `(Y t' m, M t)` for all `t, t' : Bool` and `m : ℳ`; and
(2) conditional on `T`, `Y t' m` and `M t` are conditionally independent for all `t, t', m`. -/
def IsSequentialIgnorable {Ω ℳ E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace ℳ] [MeasurableSpace E] (T : Ω → Bool) (M : Bool → Ω → ℳ)
    (Y : Bool → ℳ → Ω → E) (hT : Measurable T) (μ : Measure Ω) [IsFiniteMeasure μ] : Prop :=
  (∀ t t' : Bool, ∀ m : ℳ, IndepFun T (fun ω ↦ (Y t' m ω, M t ω)) μ) ∧
    (∀ t t' : Bool, ∀ m : ℳ,
      CondIndepFun (MeasurableSpace.comap T inferInstance) hT.comap_le
        (fun ω ↦ Y t' m ω) (M t) μ)

/-- Definitional equality for `ProbabilityTheory.IsSequentialIgnorable`. -/
theorem isSequentialIgnorable_def {Ω ℳ E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace ℳ] [MeasurableSpace E] (T : Ω → Bool) (M : Bool → Ω → ℳ)
    (Y : Bool → ℳ → Ω → E) (hT : Measurable T) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsSequentialIgnorable T M Y hT μ =
      ((∀ t t' : Bool, ∀ m : ℳ, IndepFun T (fun ω ↦ (Y t' m ω, M t ω)) μ) ∧
        (∀ t t' : Bool, ∀ m : ℳ,
          CondIndepFun (MeasurableSpace.comap T inferInstance) hT.comap_le
            (fun ω ↦ Y t' m ω) (M t) μ)) := rfl

/-- Characterization of `ProbabilityTheory.IsSequentialIgnorable`. -/
@[simp, grind =] theorem isSequentialIgnorable_iff {Ω ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace ℳ] [MeasurableSpace E] {T : Ω → Bool}
    {M : Bool → Ω → ℳ} {Y : Bool → ℳ → Ω → E} {hT : Measurable T} {μ : Measure Ω}
    [IsFiniteMeasure μ] :
    IsSequentialIgnorable T M Y hT μ ↔
      (∀ t t' : Bool, ∀ m : ℳ, IndepFun T (fun ω ↦ (Y t' m ω, M t ω)) μ) ∧
        (∀ t t' : Bool, ∀ m : ℳ,
          CondIndepFun (MeasurableSpace.comap T inferInstance) hT.comap_le
            (fun ω ↦ Y t' m ω) (M t) μ) := Iff.rfl

/-- First sequential ignorability projection: joint independence of `T` from `(Y t' m, M t)`. -/
theorem IsSequentialIgnorable.indepFun {Ω ℳ E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace ℳ] [MeasurableSpace E] {T : Ω → Bool} {M : Bool → Ω → ℳ}
    {Y : Bool → ℳ → Ω → E} {hT : Measurable T} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hSI : IsSequentialIgnorable T M Y hT μ) (t t' : Bool) (m : ℳ) :
    IndepFun T (fun ω ↦ (Y t' m ω, M t ω)) μ :=
  hSI.1 t t' m

/-- Second sequential ignorability projection: conditional independence of `Y t' m` and `M t`
given `T`. -/
theorem IsSequentialIgnorable.condIndepFun {Ω ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace ℳ] [MeasurableSpace E] {T : Ω → Bool}
    {M : Bool → Ω → ℳ} {Y : Bool → ℳ → Ω → E} {hT : Measurable T} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hSI : IsSequentialIgnorable T M Y hT μ) (t t' : Bool) (m : ℳ) :
    CondIndepFun (MeasurableSpace.comap T inferInstance) hT.comap_le
      (fun ω ↦ Y t' m ω) (M t) μ :=
  hSI.2 t t' m

/-- Under `IsSequentialIgnorable`, `T` is marginally independent of `Y t' m`. -/
theorem IsSequentialIgnorable.indepFun_outcome {Ω ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace ℳ] [MeasurableSpace E] {T : Ω → Bool}
    {M : Bool → Ω → ℳ} {Y : Bool → ℳ → Ω → E} {hT : Measurable T} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hSI : IsSequentialIgnorable T M Y hT μ) (t' : Bool) (m : ℳ) :
    IndepFun T (fun ω ↦ Y t' m ω) μ :=
  (hSI.1 true t' m).comp measurable_id measurable_fst

/-- Under `IsSequentialIgnorable`, `T` is marginally independent of `M t`. -/
theorem IsSequentialIgnorable.indepFun_mediator {Ω ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace ℳ] [MeasurableSpace E] {T : Ω → Bool}
    {M : Bool → Ω → ℳ} {Y : Bool → ℳ → Ω → E} {hT : Measurable T} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hSI : IsSequentialIgnorable T M Y hT μ) (t : Bool)
    [Nonempty ℳ] :
    IndepFun T (M t) μ :=
  (hSI.1 t true (Classical.arbitrary ℳ)).comp measurable_id measurable_snd

private theorem indep_of_indepFun {Ω α β : Type*} {mΩ : MeasurableSpace Ω}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {μ : Measure Ω}
    {f : Ω → α} {g : Ω → β} (hfg : IndepFun f g μ) :
    Indep (mα.comap f) (mβ.comap g) μ := by
  rw [IndepFun_iff] at hfg
  exact (Indep_iff (mα.comap f) (mβ.comap g) μ).mpr hfg

private theorem condExp_indicator_eq_const_of_indepFun {Ω α β : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → α} {U : Ω → β} (hT : Measurable T) (hU : Measurable U) (hTU : IndepFun T U μ)
    {s : Set β} (hs : MeasurableSet s) :
    μ[(U ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T inferInstance] =ᵐ[μ]
      fun _ ↦ μ.real (U ⁻¹' s) := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap U inferInstance]
      ((U ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator ⟨s, hs, rfl⟩
  have hce := condExp_indep_eq hU.comap_le hT.comap_le hsm (indep_of_indepFun hTU).symm
  rw [integral_indicator_const (s := U ⁻¹' s) (1 : ℝ) (hU hs), smul_eq_mul, mul_one] at hce
  exact hce

private theorem measure_univ_eq_zero_or_one_of_indepFun {Ω α β : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → α} {g : Ω → β} (hfg : IndepFun f g μ) :
    μ Set.univ = 0 ∨ μ Set.univ = 1 := by
  by_cases h0 : μ Set.univ = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have hmul := hfg.measure_inter_preimage_eq_mul Set.univ Set.univ
      MeasurableSet.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Set.inter_self] at hmul
    exact (ENNReal.mul_eq_left h0 (measure_ne_top μ Set.univ)).mp hmul.symm

private theorem condIndepFun_of_indepFun_pair_of_indepFun {Ω α β γ : Type*}
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → α} {f : Ω → β}
    {g : Ω → γ} (hT : Measurable T) (hf : Measurable f) (hg : Measurable g)
    (hTfg : IndepFun T (fun ω ↦ (f ω, g ω)) μ) (hfg : IndepFun f g μ) :
    CondIndepFun (MeasurableSpace.comap T inferInstance) hT.comap_le f g μ := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hf hg]
  intro s t hs ht
  have hTf : IndepFun T f μ := hTfg.comp measurable_id measurable_fst
  have hTg : IndepFun T g μ := hTfg.comp measurable_id measurable_snd
  have h1 := condExp_indicator_eq_const_of_indepFun hT hf hTf hs
  have h2 := condExp_indicator_eq_const_of_indepFun hT hg hTg ht
  have h12 := condExp_indicator_eq_const_of_indepFun hT (hf.prodMk hg) hTfg (hs.prod ht)
  have hinter : (fun ω ↦ (f ω, g ω)) ⁻¹' (s ×ˢ t) = f ⁻¹' s ∩ g ⁻¹' t := rfl
  have hmeas : μ.real (f ⁻¹' s ∩ g ⁻¹' t) = μ.real (f ⁻¹' s) * μ.real (g ⁻¹' t) := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      hfg.measure_inter_preimage_eq_mul s t hs ht, ENNReal.toReal_mul]
  rw [hinter] at h12
  filter_upwards [h1, h2, h12] with ω hω₁ hω₂ hω₁₂
  rw [hω₁₂, hω₁, hω₂, hmeas]

/-- Under `IsSequentialIgnorable`, the pair `(T, M t)` is independent of `Y t' m`. -/
theorem IsSequentialIgnorable.indepFun_pair_treatment_mediator_outcome {Ω ℳ E : Type*}
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] [MeasurableSpace ℳ] [MeasurableSpace E]
    {T : Ω → Bool} {M : Bool → Ω → ℳ} {Y : Bool → ℳ → Ω → E} {hT : Measurable T}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hSI : IsSequentialIgnorable T M Y hT μ)
    (t t' : Bool) (m : ℳ) (hY : Measurable (Y t' m)) (hM : Measurable (M t)) :
    IndepFun (fun ω ↦ (T ω, M t ω)) (fun ω ↦ Y t' m ω) μ := by
  have hcomap : MeasurableSpace.comap (fun ω ↦ (T ω, M t ω)) inferInstance =
      MeasurableSpace.comap T inferInstance ⊔ MeasurableSpace.comap (M t) inferInstance :=
    MeasurableSpace.comap_prodMk T (M t)
  rw [IndepFun_iff, hcomap]
  have hmTM : MeasurableSpace.comap T inferInstance ⊔ MeasurableSpace.comap (M t) inferInstance ≤
      mΩ := sup_le hT.comap_le hM.comap_le
  rintro S U hS ⟨B, hB, rfl⟩
  rcases measure_univ_eq_zero_or_one_of_indepFun (hSI.1 t t' m) with h0 | _
  · have hSU0 : μ (S ∩ (fun ω ↦ Y t' m ω) ⁻¹' B) = 0 :=
      le_antisymm (h0 ▸ measure_mono (Set.subset_univ _)) bot_le
    have hS0 : μ S = 0 := le_antisymm (h0 ▸ measure_mono (Set.subset_univ _)) bot_le
    rw [hSU0, hS0, zero_mul]
  · have hproj := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hM.comap_le hT.comap_le hY.comap_le (hSI.2 t t' m).symm ⟨B, hB, rfl⟩
    have hconst := condExp_indicator_eq_const_of_indepFun hT hY
      (hSI.indepFun_outcome t' m) hB
    have hsup : MeasurableSpace.comap (M t) inferInstance ⊔ MeasurableSpace.comap T inferInstance =
        MeasurableSpace.comap T inferInstance ⊔ MeasurableSpace.comap (M t) inferInstance :=
      sup_comm _ _
    have hce_const : μ[((fun ω ↦ Y t' m ω) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap T inferInstance ⊔ MeasurableSpace.comap (M t) inferInstance] =ᵐ[μ]
        fun _ ↦ μ.real ((fun ω ↦ Y t' m ω) ⁻¹' B) := by
      rw [← hsup]; exact hproj.trans hconst
    have hint_ind : Integrable (((fun ω ↦ Y t' m ω) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const 1).indicator (hY hB)
    have hset : ∫ ω in S, ((fun ω ↦ Y t' m ω) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
        μ.real S * μ.real ((fun ω ↦ Y t' m ω) ⁻¹' B) := by
      rw [← setIntegral_condExp hmTM hint_ind hS,
        setIntegral_congr_ae (hmTM _ hS) (hce_const.mono fun ω hω _ ↦ hω),
        setIntegral_const, smul_eq_mul]
    rw [← integral_indicator (hmTM _ hS), Set.indicator_indicator,
      integral_indicator_const (s := S ∩ (fun ω ↦ Y t' m ω) ⁻¹' B) (1 : ℝ)
        ((hmTM _ hS).inter (hY hB)), smul_eq_mul, mul_one] at hset
    rw [← ofReal_measureReal (s := S ∩ (fun ω ↦ Y t' m ω) ⁻¹' B), hset,
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]

/-- Under `IsSequentialIgnorable`, `Y t' m` and `M t` are marginally independent. -/
theorem IsSequentialIgnorable.indepFun_outcome_mediator {Ω ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace ℳ] [MeasurableSpace E] {T : Ω → Bool}
    {M : Bool → Ω → ℳ} {Y : Bool → ℳ → Ω → E} {hT : Measurable T} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hSI : IsSequentialIgnorable T M Y hT μ) (t t' : Bool) (m : ℳ)
    (hY : Measurable (Y t' m)) (hM : Measurable (M t)) :
    IndepFun (fun ω ↦ Y t' m ω) (M t) μ :=
  (hSI.indepFun_pair_treatment_mediator_outcome t t' m hY hM).symm.comp
    measurable_id measurable_snd

/-- **Design-satisfaction theorem (general marginal independence):**
if `T ⊥ (Y t' m, M t)` and `Y t' m ⊥ M t` for all `t, t', m`, then `IsSequentialIgnorable` holds.
-/
theorem isSequentialIgnorable_of_indepFun {Ω ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace ℳ] [MeasurableSpace E] {T : Ω → Bool}
    {M : Bool → Ω → ℳ} {Y : Bool → ℳ → Ω → E} (hT : Measurable T)
    (hM : ∀ t, Measurable (M t)) (hY : ∀ t' m, Measurable (Y t' m)) {μ : Measure Ω}
    [IsFiniteMeasure μ]
    (hIndT : ∀ t t' : Bool, ∀ m : ℳ, IndepFun T (fun ω ↦ (Y t' m ω, M t ω)) μ)
    (hIndYM : ∀ t t' : Bool, ∀ m : ℳ, IndepFun (fun ω ↦ Y t' m ω) (M t) μ) :
    IsSequentialIgnorable T M Y hT μ :=
  ⟨hIndT, fun t t' m ↦ condIndepFun_of_indepFun_pair_of_indepFun hT (hY t' m) (hM t)
    (hIndT t t' m) (hIndYM t t' m)⟩

/-- **Design-satisfaction theorem (deterministic mediator assignment):**
when `T ⊥ Y t' m` and potential mediators `M t ω = m₀ t` are deterministic functions of `t`,
`IsSequentialIgnorable` holds without extra measurability hypotheses on `Y`. -/
theorem isSequentialIgnorable_of_deterministic_assignment {Ω ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace ℳ] [MeasurableSpace E] {T : Ω → Bool}
    (hT : Measurable T) (m₀ : Bool → ℳ) (Y : Bool → ℳ → Ω → E) {μ : Measure Ω}
    [IsFiniteMeasure μ]
    (hIndT : ∀ t' : Bool, ∀ m : ℳ, IndepFun T (fun ω ↦ Y t' m ω) μ) :
    IsSequentialIgnorable T (fun t _ ↦ m₀ t) Y hT μ := by
  refine ⟨fun t t' m ↦ ?_, fun t t' m ↦ condIndepFun_const_right (fun ω ↦ Y t' m ω) (m₀ t)⟩
  exact (hIndT t' m).comp measurable_id (measurable_id.prodMk measurable_const)

/-- **Design-satisfaction theorem (mediators deterministic in baseline input `X` given `T`):**
when `M t ω = g t (X ω)` for measurable `g t`, `T ⊥ (Y t' m, X)`, and `Y t' m ⊥ X | T`,
`IsSequentialIgnorable` holds. -/
theorem isSequentialIgnorable_of_baseline_mediator {Ω 𝒳 ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace ℳ] [MeasurableSpace E]
    {T : Ω → Bool} (hT : Measurable T) {X : Ω → 𝒳} {g : Bool → 𝒳 → ℳ}
    (hg : ∀ t, Measurable (g t)) {Y : Bool → ℳ → Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hIndT : ∀ t' : Bool, ∀ m : ℳ, IndepFun T (fun ω ↦ (Y t' m ω, X ω)) μ)
    (hCond : ∀ t' : Bool, ∀ m : ℳ,
      CondIndepFun (MeasurableSpace.comap T inferInstance) hT.comap_le
        (fun ω ↦ Y t' m ω) X μ) :
    IsSequentialIgnorable T (fun t ω ↦ g t (X ω)) Y hT μ := by
  refine ⟨fun t t' m ↦ ?_, fun t t' m ↦ ?_⟩
  · exact (hIndT t' m).comp measurable_id (measurable_fst.prodMk ((hg t).comp measurable_snd))
  · exact (hCond t' m).comp measurable_id (hg t)

/-- **Design-satisfaction theorem (mediators deterministic in independent baseline input `X`):**
when `M t ω = g t (X ω)` with `T ⊥ (Y t' m, X)` and `Y t' m ⊥ X`, `IsSequentialIgnorable` holds.
-/
theorem isSequentialIgnorable_of_indep_baseline_mediator {Ω 𝒳 ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace ℳ] [MeasurableSpace E]
    {T : Ω → Bool} (hT : Measurable T) {X : Ω → 𝒳} (hX : Measurable X) {g : Bool → 𝒳 → ℳ}
    (hg : ∀ t, Measurable (g t)) {Y : Bool → ℳ → Ω → E} (hY : ∀ t' m, Measurable (Y t' m))
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hIndT : ∀ t' : Bool, ∀ m : ℳ, IndepFun T (fun ω ↦ (Y t' m ω, X ω)) μ)
    (hIndYX : ∀ t' : Bool, ∀ m : ℳ, IndepFun (fun ω ↦ Y t' m ω) X μ) :
    IsSequentialIgnorable T (fun t ω ↦ g t (X ω)) Y hT μ :=
  isSequentialIgnorable_of_baseline_mediator hT hg hIndT fun t' m ↦
    condIndepFun_of_indepFun_pair_of_indepFun hT (hY t' m) hX (hIndT t' m) (hIndYX t' m)

/-- **Design-satisfaction theorem (conditionally independent structural disturbances):**
when `M t ω = fM t (εM t ω)` and `Y t' m ω = fY t' m (εY t' ω)` with `T ⊥ (εY t', εM t)` and
`εY t' ⊥ εM t | T`, `IsSequentialIgnorable` holds. -/
theorem isSequentialIgnorable_of_condIndep_noise {Ω 𝒰 𝒱 ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱] [MeasurableSpace ℳ]
    [MeasurableSpace E] {T : Ω → Bool} (hT : Measurable T) {εM : Bool → Ω → 𝒰}
    {εY : Bool → Ω → 𝒱} {fM : Bool → 𝒰 → ℳ} {fY : Bool → ℳ → 𝒱 → E}
    (hfM : ∀ t, Measurable (fM t)) (hfY : ∀ t' m, Measurable (fY t' m))
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hIndT : ∀ t t' : Bool, IndepFun T (fun ω ↦ (εY t' ω, εM t ω)) μ)
    (hCond : ∀ t t' : Bool,
      CondIndepFun (MeasurableSpace.comap T inferInstance) hT.comap_le (εY t') (εM t) μ) :
    IsSequentialIgnorable T (fun t ω ↦ fM t (εM t ω)) (fun t' m ω ↦ fY t' m (εY t' ω)) hT μ :=
  ⟨fun t t' m ↦ (hIndT t t').comp measurable_id
      (((hfY t' m).comp measurable_fst).prodMk ((hfM t).comp measurable_snd)),
    fun t t' m ↦ (hCond t t').comp (hfY t' m) (hfM t)⟩

/-- **Design-satisfaction theorem (independent structural disturbances):**
when `M t ω = fM t (εM t ω)` and `Y t' m ω = fY t' m (εY t' ω)` with `T ⊥ (εY t', εM t)` and
`εY t' ⊥ εM t`, `IsSequentialIgnorable` holds. -/
theorem isSequentialIgnorable_of_indep_noise {Ω 𝒰 𝒱 ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱] [MeasurableSpace ℳ]
    [MeasurableSpace E] {T : Ω → Bool} (hT : Measurable T) {εM : Bool → Ω → 𝒰}
    {εY : Bool → Ω → 𝒱} (hεM : ∀ t, Measurable (εM t)) (hεY : ∀ t', Measurable (εY t'))
    {fM : Bool → 𝒰 → ℳ} {fY : Bool → ℳ → 𝒱 → E}
    (hfM : ∀ t, Measurable (fM t)) (hfY : ∀ t' m, Measurable (fY t' m))
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hIndT : ∀ t t' : Bool, IndepFun T (fun ω ↦ (εY t' ω, εM t ω)) μ)
    (hIndNoise : ∀ t t' : Bool, IndepFun (εY t') (εM t) μ) :
    IsSequentialIgnorable T (fun t ω ↦ fM t (εM t ω)) (fun t' m ω ↦ fY t' m (εY t' ω)) hT μ :=
  isSequentialIgnorable_of_condIndep_noise hT hfM hfY hIndT fun t t' ↦
    condIndepFun_of_indepFun_pair_of_indepFun hT (hεY t') (hεM t) (hIndT t t') (hIndNoise t t')

private theorem nested_eq_finsetSum_indicator {Ω ℳ E : Type*} [Fintype ℳ] [AddCommMonoid E]
    (Y : Bool → ℳ → Ω → E) (M : Bool → Ω → ℳ) (t₀ t₁ : Bool) :
    (fun ω ↦ Y t₁ (M t₀ ω) ω) =
      fun ω ↦ ∑ m : ℳ, (M t₀ ⁻¹' {m}).indicator (fun ω' ↦ Y t₁ m ω') ω := by
  ext ω
  refine Eq.trans ?_ (Finset.sum_eq_single_of_mem (M t₀ ω) (Finset.mem_univ _)
    (f := fun m ↦ (M t₀ ⁻¹' {m}).indicator (fun ω' ↦ Y t₁ m ω') ω) fun b _ hb ↦ ?_).symm
  · exact (Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton (M t₀ ω)))
      (fun ω' ↦ Y t₁ (M t₀ ω) ω')).symm
  · exact Set.indicator_of_notMem (fun (h : ω ∈ M t₀ ⁻¹' {b}) ↦ hb h.symm) _

private theorem integrable_nested_of_finite {Ω ℳ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ℳ] [Finite ℳ] [MeasurableSingletonClass ℳ] [NormedAddCommGroup E]
    {μ : Measure Ω} {Y : Bool → ℳ → Ω → E} {M : Bool → Ω → ℳ}
    (hM : ∀ t, Measurable (M t)) (hY_int : ∀ t' m, Integrable (Y t' m) μ) (t₀ t₁ : Bool) :
    Integrable (fun ω ↦ Y t₁ (M t₀ ω) ω) μ := by
  classical
  cases nonempty_fintype ℳ
  rw [nested_eq_finsetSum_indicator]
  exact integrable_finsetSum Finset.univ fun m _ ↦
    (hY_int t₁ m).indicator ((hM t₀) (measurableSet_singleton m))

/-- **Pearl's mediation expectation formula for nested counterfactuals** on a finite mediator
space `ℳ`. -/
theorem IsSequentialIgnorable.integral_nested_eq_sum {Ω ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace ℳ] [Fintype ℳ] [MeasurableSingletonClass ℳ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Ω → Bool} {M : Bool → Ω → ℳ} {Y : Bool → ℳ → Ω → E} {hT : Measurable T}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hSI : IsSequentialIgnorable T M Y hT μ)
    (hM : ∀ t, Measurable (M t)) (hY : ∀ t' m, Measurable (Y t' m))
    (hY_int : ∀ t' m, Integrable (Y t' m) μ) (t₀ t₁ : Bool) :
    ∫ ω, Y t₁ (M t₀ ω) ω ∂μ =
      ∑ m : ℳ, μ.real {ω | M t₀ ω = m} • ∫ ω, Y t₁ m ω ∂μ := by
  have hint : ∀ m ∈ (Finset.univ : Finset ℳ),
      Integrable ((M t₀ ⁻¹' {m}).indicator (fun ω ↦ Y t₁ m ω)) μ :=
    fun m _ ↦ (hY_int t₁ m).indicator ((hM t₀) (measurableSet_singleton m))
  rw [nested_eq_finsetSum_indicator, integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_indicator ((hM t₀) (measurableSet_singleton m))]
  have hS : MeasurableSet[MeasurableSpace.comap (M t₀) inferInstance] (M t₀ ⁻¹' {m}) :=
    ⟨{m}, measurableSet_singleton m, rfl⟩
  have hind := (hSI.indepFun_outcome_mediator t₀ t₁ m (hY t₁ m) (hM t₀)).symm
  exact Indep.setIntegral_eq_smul (f := id) (hM t₀).comap_le (indep_of_indepFun hind)
    (hY_int t₁ m).aemeasurable hS (hY_int t₁ m).aestronglyMeasurable.aestronglyMeasurable_id_map

/-- **Nonparametric mediation formula for `avgNaturalDirectEffect`.** -/
theorem IsSequentialIgnorable.avgNaturalDirectEffect_eq_sum {Ω ℳ E : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace ℳ] [Fintype ℳ] [MeasurableSingletonClass ℳ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Ω → Bool} {M : Bool → Ω → ℳ} {Y : Bool → ℳ → Ω → E} {hT : Measurable T}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hSI : IsSequentialIgnorable T M Y hT μ)
    (hM : ∀ t, Measurable (M t)) (hY : ∀ t' m, Measurable (Y t' m))
    (hY_int : ∀ t' m, Integrable (Y t' m) μ) (t₀ : Bool) :
    avgNaturalDirectEffect Y M t₀ μ =
      ∑ m : ℳ, μ.real {ω | M t₀ ω = m} •
        ((∫ ω, Y true m ω ∂μ) - ∫ ω, Y false m ω ∂μ) := by
  have h₀ := integrable_nested_of_finite hM hY_int t₀ false
  have h₁ := integrable_nested_of_finite hM hY_int t₀ true
  rw [avgNaturalDirectEffect_eq_sub h₀ h₁, hSI.integral_nested_eq_sum hM hY hY_int t₀ true,
    hSI.integral_nested_eq_sum hM hY hY_int t₀ false, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ (smul_sub _ _ _).symm

/-- **Nonparametric mediation formula for `avgNaturalIndirectEffect`.** -/
theorem IsSequentialIgnorable.avgNaturalIndirectEffect_eq_sum {Ω ℳ E : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace ℳ] [Fintype ℳ]
    [MeasurableSingletonClass ℳ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {T : Ω → Bool} {M : Bool → Ω → ℳ}
    {Y : Bool → ℳ → Ω → E} {hT : Measurable T} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hSI : IsSequentialIgnorable T M Y hT μ) (hM : ∀ t, Measurable (M t))
    (hY : ∀ t' m, Measurable (Y t' m)) (hY_int : ∀ t' m, Integrable (Y t' m) μ) (t₁ : Bool) :
    avgNaturalIndirectEffect Y M t₁ μ =
      ∑ m : ℳ, (μ.real {ω | M true ω = m} - μ.real {ω | M false ω = m}) •
        ∫ ω, Y t₁ m ω ∂μ := by
  have h₀ := integrable_nested_of_finite hM hY_int false t₁
  have h₁ := integrable_nested_of_finite hM hY_int true t₁
  rw [avgNaturalIndirectEffect_eq_sub h₀ h₁, hSI.integral_nested_eq_sum hM hY hY_int true t₁,
    hSI.integral_nested_eq_sum hM hY hY_int false t₁, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ (sub_smul _ _ _).symm

/-- **Observable mediator distribution identification under `IsSequentialIgnorable`.** -/
theorem IsSequentialIgnorable.setAverage_indicator_realizedMediator_eq {Ω ℳ E : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ]
    [MeasurableSpace E] {T : Ω → Bool} {M : Bool → Ω → ℳ} {Y : Bool → ℳ → Ω → E}
    {hT : Measurable T} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hSI : IsSequentialIgnorable T M Y hT μ) (hM : ∀ t, Measurable (M t))
    [Nonempty ℳ] (t₀ : Bool) (ht₀ : μ {ω | T ω = t₀} ≠ 0) (m : ℳ) :
    ⨍ ω in {ω | T ω = t₀},
      {ω' | realizedOutcome T M ω' = m}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
      μ.real {ω | M t₀ ω = m} := by
  have hcongr : Set.EqOn
      (fun ω ↦ {ω' | realizedOutcome T M ω' = m}.indicator (fun _ ↦ (1 : ℝ)) ω)
      (fun ω ↦ {ω' | M t₀ ω' = m}.indicator (fun _ ↦ (1 : ℝ)) ω) {ω | T ω = t₀} := by
    intro ω hω
    dsimp only
    simp only [Set.mem_ofPred_eq] at hω
    by_cases hm : M t₀ ω = m
    · have hm' : ω ∈ {ω' | realizedOutcome T M ω' = m} := by
        simpa [realizedOutcome_apply, hω] using hm
      rw [Set.indicator_of_mem hm', Set.indicator_of_mem (hm : ω ∈ {ω' | M t₀ ω' = m})]
    · have hm' : ω ∉ {ω' | realizedOutcome T M ω' = m} := by
        simpa [realizedOutcome_apply, hω] using hm
      rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem (hm : ω ∉ {ω' | M t₀ ω' = m})]
  have havg :
      ⨍ ω in {ω | T ω = t₀},
        {ω' | realizedOutcome T M ω' = m}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
      ⨍ ω in {ω | T ω = t₀},
        {ω' | M t₀ ω' = m}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
    setAverage_congr_fun (hT (measurableSet_singleton t₀)) (Eventually.of_forall hcongr)
  rw [havg]
  have hind_m : IndepFun T (M t₀) μ := hSI.indepFun_mediator t₀
  have hS : MeasurableSet[MeasurableSpace.comap T inferInstance] {ω | T ω = t₀} :=
    ⟨{t₀}, measurableSet_singleton t₀, rfl⟩
  have hind_ind : IndepFun T ({ω' | M t₀ ω' = m}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    hind_m.comp measurable_id (measurable_const.indicator (measurableSet_singleton m))
  have hint : Integrable ({ω' | M t₀ ω' = m}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator ((hM t₀) (measurableSet_singleton m))
  have hreal : μ.real {ω | T ω = t₀} ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos ht₀ (measure_ne_top μ _)).ne'
  rw [setAverage_eq]
  have h := Indep.setIntegral_eq_smul (f := id) hT.comap_le (indep_of_indepFun hind_ind)
    hint.aemeasurable hS hint.aestronglyMeasurable.aestronglyMeasurable_id_map
  dsimp only [id_eq] at h
  rw [h, inv_smul_smul₀ hreal,
    integral_indicator_const (s := {ω' | M t₀ ω' = m}) (1 : ℝ)
      ((hM t₀) (measurableSet_singleton m)), smul_eq_mul, mul_one]

/-- **Observable conditional outcome identification under `IsSequentialIgnorable`.** -/
theorem IsSequentialIgnorable.setAverage_realizedOutcome_inter_eq {Ω ℳ E : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Ω → Bool} {M : Bool → Ω → ℳ} {Y : Bool → ℳ → Ω → E} {hT : Measurable T}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hSI : IsSequentialIgnorable T M Y hT μ)
    (hM : ∀ t, Measurable (M t)) (hY : ∀ t' m, Measurable (Y t' m))
    (hY_int : ∀ t' m, Integrable (Y t' m) μ) (t₁ : Bool) (m : ℳ)
    (htm : μ {ω | T ω = t₁ ∧ realizedOutcome T M ω = m} ≠ 0) :
    ⨍ ω in {ω | T ω = t₁ ∧ realizedOutcome T M ω = m},
      realizedOutcome T (fun t ω' ↦ Y t (M t ω') ω') ω ∂μ =
      ∫ ω, Y t₁ m ω ∂μ := by
  have hset : {ω | T ω = t₁ ∧ realizedOutcome T M ω = m} = {ω | T ω = t₁ ∧ M t₁ ω = m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, realizedOutcome_apply]
    exact ⟨fun ⟨ht, hm⟩ ↦ ⟨ht, ht ▸ hm⟩, fun ⟨ht, hm⟩ ↦ ⟨ht, ht ▸ hm⟩⟩
  rw [hset] at htm ⊢
  have hm_eq : MeasurableSet {ω | T ω = t₁ ∧ M t₁ ω = m} :=
    (hT (measurableSet_singleton t₁)).inter ((hM t₁) (measurableSet_singleton m))
  have hcongr : Set.EqOn (realizedOutcome T (fun t ω' ↦ Y t (M t ω') ω')) (Y t₁ m)
      {ω | T ω = t₁ ∧ M t₁ ω = m} := by
    intro ω ⟨ht, hm⟩
    simp only [realizedOutcome_apply, ht, hm]
  have havg :
      ⨍ ω in {ω | T ω = t₁ ∧ M t₁ ω = m},
        realizedOutcome T (fun t ω' ↦ Y t (M t ω') ω') ω ∂μ =
      ⨍ ω in {ω | T ω = t₁ ∧ M t₁ ω = m}, Y t₁ m ω ∂μ :=
    setAverage_congr_fun hm_eq (Eventually.of_forall hcongr)
  rw [havg]
  have hind := hSI.indepFun_pair_treatment_mediator_outcome t₁ t₁ m (hY t₁ m) (hM t₁)
  have hS : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (T ω, M t₁ ω)) inferInstance]
      {ω | T ω = t₁ ∧ M t₁ ω = m} :=
    ⟨{(t₁, m)}, measurableSet_singleton (t₁, m), by ext ω; simp⟩
  have hreal : μ.real {ω | T ω = t₁ ∧ M t₁ ω = m} ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos htm (measure_ne_top μ _)).ne'
  rw [setAverage_eq]
  have h := Indep.setIntegral_eq_smul (f := id) (hT.prodMk (hM t₁)).comap_le
    (indep_of_indepFun hind) (hY_int t₁ m).aemeasurable hS
    (hY_int t₁ m).aestronglyMeasurable.aestronglyMeasurable_id_map
  dsimp only [id_eq] at h
  rw [h, inv_smul_smul₀ hreal]

/-- **Pearl's nonparametric identification formula for `avgNaturalDirectEffect`.** -/
theorem IsSequentialIgnorable.avgNaturalDirectEffect_eq_obs_sum {Ω ℳ E : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace ℳ] [Fintype ℳ]
    [MeasurableSingletonClass ℳ] [Nonempty ℳ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {T : Ω → Bool} {M : Bool → Ω → ℳ}
    {Y : Bool → ℳ → Ω → E} {hT : Measurable T} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hSI : IsSequentialIgnorable T M Y hT μ) (hM : ∀ t, Measurable (M t))
    (hY : ∀ t' m, Measurable (Y t' m)) (hY_int : ∀ t' m, Integrable (Y t' m) μ) (t₀ : Bool)
    (ht₀ : μ {ω | T ω = t₀} ≠ 0)
    (hpos : ∀ t₁ : Bool, ∀ m : ℳ, μ {ω | T ω = t₁ ∧ realizedOutcome T M ω = m} ≠ 0) :
    avgNaturalDirectEffect Y M t₀ μ =
      ∑ m : ℳ,
        (⨍ ω in {ω | T ω = t₀},
          {ω' | realizedOutcome T M ω' = m}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) •
        ((⨍ ω in {ω | T ω = true ∧ realizedOutcome T M ω = m},
            realizedOutcome T (fun t ω' ↦ Y t (M t ω') ω') ω ∂μ) -
          (⨍ ω in {ω | T ω = false ∧ realizedOutcome T M ω = m},
            realizedOutcome T (fun t ω' ↦ Y t (M t ω') ω') ω ∂μ)) := by
  rw [hSI.avgNaturalDirectEffect_eq_sum hM hY hY_int t₀]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hSI.setAverage_indicator_realizedMediator_eq hM t₀ ht₀ m,
    hSI.setAverage_realizedOutcome_inter_eq hM hY hY_int true m (hpos true m),
    hSI.setAverage_realizedOutcome_inter_eq hM hY hY_int false m (hpos false m)]

/-- **Pearl's nonparametric identification formula for `avgNaturalIndirectEffect`.** -/
theorem IsSequentialIgnorable.avgNaturalIndirectEffect_eq_obs_sum {Ω ℳ E : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace ℳ] [Fintype ℳ]
    [MeasurableSingletonClass ℳ] [Nonempty ℳ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {T : Ω → Bool} {M : Bool → Ω → ℳ}
    {Y : Bool → ℳ → Ω → E} {hT : Measurable T} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hSI : IsSequentialIgnorable T M Y hT μ) (hM : ∀ t, Measurable (M t))
    (hY : ∀ t' m, Measurable (Y t' m)) (hY_int : ∀ t' m, Integrable (Y t' m) μ) (t₁ : Bool)
    (ht_true : μ {ω | T ω = true} ≠ 0) (ht_false : μ {ω | T ω = false} ≠ 0)
    (hpos : ∀ m : ℳ, μ {ω | T ω = t₁ ∧ realizedOutcome T M ω = m} ≠ 0) :
    avgNaturalIndirectEffect Y M t₁ μ =
      ∑ m : ℳ,
        ((⨍ ω in {ω | T ω = true},
            {ω' | realizedOutcome T M ω' = m}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) -
          (⨍ ω in {ω | T ω = false},
            {ω' | realizedOutcome T M ω' = m}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ)) •
        (⨍ ω in {ω | T ω = t₁ ∧ realizedOutcome T M ω = m},
          realizedOutcome T (fun t ω' ↦ Y t (M t ω') ω') ω ∂μ) := by
  rw [hSI.avgNaturalIndirectEffect_eq_sum hM hY hY_int t₁]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hSI.setAverage_indicator_realizedMediator_eq hM true ht_true m,
    hSI.setAverage_indicator_realizedMediator_eq hM false ht_false m,
    hSI.setAverage_realizedOutcome_inter_eq hM hY hY_int t₁ m (hpos m)]

end SequentialIgnorability

/-! ### 4. Linear Structural Causal Mediation Decomposition -/

section LinearStructuralMediation

/-- **Linear SEM unit-level natural direct effect:** $\mathrm{NDE}_{t_0}(\omega) = \tau$. -/
theorem linearSem_naturalDirectEffect {Ω V E : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid V] [Module ℝ V] {Y : Bool → V → Ω → E} {M : Bool → Ω → V}
    {τ₀ τ : E} {β : V →ₗ[ℝ] E} {εY : Ω → E}
    (hY : ∀ t m ω, Y t m ω = τ₀ + (if t then τ else 0) + β m + εY ω)
    (t₀ : Bool) (ω : Ω) :
    naturalDirectEffect Y M t₀ ω = τ := by
  simp only [naturalDirectEffect_apply, hY, ↓reduceIte, Bool.false_eq_true]
  abel

/-- **Linear SEM unit-level natural indirect effect:** $\mathrm{NIE}_{t_1}(\omega) = \beta(\alpha)$.
-/
theorem linearSem_naturalIndirectEffect {Ω V E : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid V] [Module ℝ V] {Y : Bool → V → Ω → E} {M : Bool → Ω → V}
    {τ₀ τ : E} {β : V →ₗ[ℝ] E} {εY : Ω → E} {α₀ α : V} {εM : Ω → V}
    (hY : ∀ t m ω, Y t m ω = τ₀ + (if t then τ else 0) + β m + εY ω)
    (hM : ∀ t ω, M t ω = α₀ + (if t then α else 0) + εM ω)
    (t₁ : Bool) (ω : Ω) :
    naturalIndirectEffect Y M t₁ ω = β α := by
  simp only [naturalIndirectEffect_apply, hY, hM, ↓reduceIte, Bool.false_eq_true, map_add,
    map_zero]
  abel

/-- **Linear SEM unit-level total mediation effect** equals $\tau + \beta(\alpha)$. -/
theorem linearSem_totalMediationEffect {Ω V E : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid V] [Module ℝ V] {Y : Bool → V → Ω → E} {M : Bool → Ω → V}
    {τ₀ τ : E} {β : V →ₗ[ℝ] E} {εY : Ω → E} {α₀ α : V} {εM : Ω → V}
    (hY : ∀ t m ω, Y t m ω = τ₀ + (if t then τ else 0) + β m + εY ω)
    (hM : ∀ t ω, M t ω = α₀ + (if t then α else 0) + εM ω)
    (ω : Ω) :
    totalMediationEffect Y M ω = τ + β α := by
  rw [totalMediationEffect_eq_add, linearSem_naturalDirectEffect hY false ω,
    linearSem_naturalIndirectEffect hY hM true ω]

/-- **Linear SEM population natural direct effect** on a probability space equals $\tau$. -/
theorem linearSem_avgNaturalDirectEffect {Ω V E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [AddCommMonoid V] [Module ℝ V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Bool → V → Ω → E} {M : Bool → Ω → V}
    {τ₀ τ : E} {β : V →ₗ[ℝ] E} {εY : Ω → E}
    (hY : ∀ t m ω, Y t m ω = τ₀ + (if t then τ else 0) + β m + εY ω) (t₀ : Bool) :
    avgNaturalDirectEffect Y M t₀ μ = τ := by
  rw [avgNaturalDirectEffect_def]
  simp_rw [linearSem_naturalDirectEffect hY t₀]
  rw [integral_const, probReal_univ, one_smul]

/-- **Linear SEM population natural indirect effect** on a probability space equals
$\beta(\alpha)$. -/
theorem linearSem_avgNaturalIndirectEffect {Ω V E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [AddCommMonoid V] [Module ℝ V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Bool → V → Ω → E} {M : Bool → Ω → V}
    {τ₀ τ : E} {β : V →ₗ[ℝ] E} {εY : Ω → E} {α₀ α : V} {εM : Ω → V}
    (hY : ∀ t m ω, Y t m ω = τ₀ + (if t then τ else 0) + β m + εY ω)
    (hM : ∀ t ω, M t ω = α₀ + (if t then α else 0) + εM ω) (t₁ : Bool) :
    avgNaturalIndirectEffect Y M t₁ μ = β α := by
  rw [avgNaturalIndirectEffect_def]
  simp_rw [linearSem_naturalIndirectEffect hY hM t₁]
  rw [integral_const, probReal_univ, one_smul]

/-- **Linear SEM population total mediation effect** on a probability space equals
$\tau + \beta(\alpha)$. -/
theorem linearSem_avgTotalMediationEffect {Ω V E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [AddCommMonoid V] [Module ℝ V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Bool → V → Ω → E} {M : Bool → Ω → V}
    {τ₀ τ : E} {β : V →ₗ[ℝ] E} {εY : Ω → E} {α₀ α : V} {εM : Ω → V}
    (hY : ∀ t m ω, Y t m ω = τ₀ + (if t then τ else 0) + β m + εY ω)
    (hM : ∀ t ω, M t ω = α₀ + (if t then α else 0) + εM ω) :
    avgTotalMediationEffect Y M μ = τ + β α := by
  rw [avgTotalMediationEffect_def]
  simp_rw [linearSem_totalMediationEffect hY hM]
  rw [integral_const, probReal_univ, one_smul]

/-- **Linear SEM expected nested counterfactual** under mean-zero integrable disturbances
$\int \varepsilon_Y\,d\mu = 0$ and $\int \varepsilon_M\,d\mu = 0$. -/
theorem linearSem_integral_nested {Ω V E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Bool → V → Ω → E} {M : Bool → Ω → V}
    {τ₀ τ : E} {β : V →L[ℝ] E} {εY : Ω → E} {α₀ α : V} {εM : Ω → V}
    (hY : ∀ t m ω, Y t m ω = τ₀ + (if t then τ else 0) + β m + εY ω)
    (hM : ∀ t ω, M t ω = α₀ + (if t then α else 0) + εM ω)
    (hεY_int : Integrable εY μ) (hεM_int : Integrable εM μ)
    (hεY_mean : ∫ ω, εY ω ∂μ = 0) (hεM_mean : ∫ ω, εM ω ∂μ = 0) (t s : Bool) :
    ∫ ω, Y t (M s ω) ω ∂μ =
      τ₀ + (if t then τ else 0) + β α₀ + (if s then β α else 0) := by
  let c : E := τ₀ + (if t then τ else 0) + β α₀ + (if s then β α else 0)
  have hrew : (fun ω ↦ Y t (M s ω) ω) = fun ω ↦ c + (β (εM ω) + εY ω) := by
    ext ω
    simp only [hY, hM, map_add, c]
    cases t <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, map_zero] <;> abel
  have hβM : Integrable (fun ω ↦ β (εM ω)) μ := β.integrable_comp hεM_int
  have hsum : Integrable (fun ω ↦ β (εM ω) + εY ω) μ := hβM.add hεY_int
  rw [hrew, integral_add (integrable_const c) hsum, integral_add hβM hεY_int,
    β.integral_comp_comm hεM_int, hεM_mean, map_zero, hεY_mean, add_zero, add_zero,
    integral_const, probReal_univ, one_smul]

/-- **General random-mediator linear SEM natural direct effect** when outcome disturbances
`εY : Bool → Ω → E` vary across arms with $\int \varepsilon_Y(t)\,d\mu = 0$. -/
theorem linearSem_avgNaturalDirectEffect_of_armNoise {Ω V E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [AddCommMonoid V] [Module ℝ V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Bool → V → Ω → E} {M : Bool → Ω → V} {τ₀ τ : E} {β : V →ₗ[ℝ] E}
    {εY : Bool → Ω → E}
    (hY : ∀ t m ω, Y t m ω = τ₀ + (if t then τ else 0) + β m + εY t ω)
    (hεY_int : ∀ t, Integrable (εY t) μ) (hεY_mean : ∀ t, ∫ ω, εY t ω ∂μ = 0)
    (t₀ : Bool) :
    avgNaturalDirectEffect Y M t₀ μ = τ := by
  have hrew : naturalDirectEffect Y M t₀ = fun ω ↦ τ + (εY true ω - εY false ω) := by
    ext ω
    simp only [naturalDirectEffect_apply, hY, ↓reduceIte, Bool.false_eq_true]
    abel
  have hdiff : Integrable (fun ω ↦ εY true ω - εY false ω) μ :=
    (hεY_int true).sub (hεY_int false)
  rw [avgNaturalDirectEffect_def, hrew, integral_add (integrable_const τ) hdiff,
    integral_sub (hεY_int true) (hεY_int false), hεY_mean true, hεY_mean false, sub_self,
    add_zero, integral_const, probReal_univ, one_smul]

/-- **General random-mediator linear SEM natural indirect effect** when mediator disturbances
`εM : Bool → Ω → V` differ across arms with $\int \varepsilon_M(t)\,d\mu = 0$. -/
theorem linearSem_avgNaturalIndirectEffect_of_armNoise {Ω V E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Bool → V → Ω → E} {M : Bool → Ω → V}
    {τ₀ τ : E} {β : V →L[ℝ] E} {εY : Ω → E} {α₀ α : V} {εM : Bool → Ω → V}
    (hY : ∀ t m ω, Y t m ω = τ₀ + (if t then τ else 0) + β m + εY ω)
    (hM : ∀ t ω, M t ω = α₀ + (if t then α else 0) + εM t ω)
    (hεM_int : ∀ t, Integrable (εM t) μ) (hεM_mean : ∀ t, ∫ ω, εM t ω ∂μ = 0)
    (t₁ : Bool) :
    avgNaturalIndirectEffect Y M t₁ μ = β α := by
  have hrew : naturalIndirectEffect Y M t₁ =
      fun ω ↦ β α + (β (εM true ω) - β (εM false ω)) := by
    ext ω
    simp only [naturalIndirectEffect_apply, hY, hM, ↓reduceIte, Bool.false_eq_true, map_add,
      map_zero]
    abel
  have hβ₁ : Integrable (fun ω ↦ β (εM true ω)) μ := β.integrable_comp (hεM_int true)
  have hβ₀ : Integrable (fun ω ↦ β (εM false ω)) μ := β.integrable_comp (hεM_int false)
  have hdiff : Integrable (fun ω ↦ β (εM true ω) - β (εM false ω)) μ := hβ₁.sub hβ₀
  rw [avgNaturalIndirectEffect_def, hrew, integral_add (integrable_const (β α)) hdiff,
    integral_sub hβ₁ hβ₀, β.integral_comp_comm (hεM_int true),
    β.integral_comp_comm (hεM_int false), hεM_mean true, hεM_mean false, map_zero, sub_self,
    add_zero, integral_const, probReal_univ, one_smul]

/-- **General random-mediator linear SEM total mediation effect** when both mediator and outcome
disturbances vary across arms with $\int \varepsilon_M(t)\,d\mu = 0$ and
$\int \varepsilon_Y(t)\,d\mu = 0$. -/
theorem linearSem_avgTotalMediationEffect_of_armNoise {Ω V E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Bool → V → Ω → E} {M : Bool → Ω → V}
    {τ₀ τ : E} {β : V →L[ℝ] E} {εY : Bool → Ω → E} {α₀ α : V} {εM : Bool → Ω → V}
    (hY : ∀ t m ω, Y t m ω = τ₀ + (if t then τ else 0) + β m + εY t ω)
    (hM : ∀ t ω, M t ω = α₀ + (if t then α else 0) + εM t ω)
    (hεY_int : ∀ t, Integrable (εY t) μ) (hεY_mean : ∀ t, ∫ ω, εY t ω ∂μ = 0)
    (hεM_int : ∀ t, Integrable (εM t) μ) (hεM_mean : ∀ t, ∫ ω, εM t ω ∂μ = 0) :
    avgTotalMediationEffect Y M μ = τ + β α := by
  have hrew : totalMediationEffect Y M =
      fun ω ↦ (τ + β α) + ((εY true ω - εY false ω) + (β (εM true ω) - β (εM false ω))) := by
    ext ω
    simp only [totalMediationEffect_apply, hY, hM, ↓reduceIte, Bool.false_eq_true, map_add,
      map_zero]
    abel
  have hY_diff : Integrable (fun ω ↦ εY true ω - εY false ω) μ :=
    (hεY_int true).sub (hεY_int false)
  have hβ₁ : Integrable (fun ω ↦ β (εM true ω)) μ := β.integrable_comp (hεM_int true)
  have hβ₀ : Integrable (fun ω ↦ β (εM false ω)) μ := β.integrable_comp (hεM_int false)
  have hβ_diff : Integrable (fun ω ↦ β (εM true ω) - β (εM false ω)) μ := hβ₁.sub hβ₀
  have hsum : Integrable
      (fun ω ↦ (εY true ω - εY false ω) + (β (εM true ω) - β (εM false ω))) μ :=
    hY_diff.add hβ_diff
  rw [avgTotalMediationEffect_def, hrew, integral_add (integrable_const (τ + β α)) hsum,
    integral_add hY_diff hβ_diff, integral_sub (hεY_int true) (hεY_int false),
    integral_sub hβ₁ hβ₀, hεY_mean true, hεY_mean false, sub_self,
    β.integral_comp_comm (hεM_int true), β.integral_comp_comm (hεM_int false),
    hεM_mean true, hεM_mean false, map_zero, sub_self, add_zero, add_zero,
    integral_const, probReal_univ, one_smul]

end LinearStructuralMediation

/-! ### 5. Nontrivial Separation Witnesses -/

section MediationWitnesses

private noncomputable def unifBool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsProbabilityMeasureUnifBool : IsProbabilityMeasure unifBool := by
  constructor
  have huniv : (Set.univ : Set Bool).encard = 2 := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]; rfl
  rw [unifBool, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem unifBool_singleton (b : Bool) : unifBool {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [unifBool, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

private theorem integral_unifBool (f : Bool → ℝ) :
    ∫ b, f b ∂unifBool = (f false + f true) / 2 := by
  rw [integral_fintype (f := f) Integrable.of_finite, Fintype.sum_bool]
  simp only [measureReal_def, unifBool_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]
  ring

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
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private theorem unifBoolProd_real_eq (A : Set (Bool × Bool)) :
    unifBoolProd.real A =
      (A.indicator (fun _ ↦ (1 : ℝ)) (false, false) +
        A.indicator (fun _ ↦ (1 : ℝ)) (false, true) +
        A.indicator (fun _ ↦ (1 : ℝ)) (true, false) +
        A.indicator (fun _ ↦ (1 : ℝ)) (true, true)) / 4 := by
  have h := integral_indicator_const (μ := unifBoolProd) (s := A) (1 : ℝ)
    (MeasurableSet.of_discrete (s := A))
  rw [integral_unifBoolProd, smul_eq_mul, mul_one] at h
  exact h.symm

private theorem ae_eq_unifBoolProd_iff {α : Type*} {f g : Bool × Bool → α} :
    f =ᵐ[unifBoolProd] g ↔ ∀ p, f p = g p := by
  refine ⟨fun h p ↦ by_contra fun hp ↦ ?_, Eventually.of_forall⟩
  have h0 := measure_mono_null (fun q hq ↦ Set.mem_singleton_iff.mp hq ▸ hp) h
  rw [unifBoolProd_singleton] at h0; norm_num at h0

private theorem indepFun_fst_snd_unifBoolProd :
    IndepFun (Prod.fst : Bool × Bool → Bool) Prod.snd unifBoolProd := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have hreal : unifBoolProd.real (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t) =
      unifBoolProd.real (Prod.fst ⁻¹' s) * unifBoolProd.real (Prod.snd ⁻¹' t) := by
    rw [unifBoolProd_real_eq, unifBoolProd_real_eq, unifBoolProd_real_eq]
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage]
    by_cases hsf : false ∈ s <;> by_cases hst : true ∈ s <;>
      by_cases htf : false ∈ t <;> by_cases htt : true ∈ t <;>
      simp [hsf, hst, htf, htt] <;> norm_num
  rw [← ofReal_measureReal (s := Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t), hreal,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]

/-- **Positive mediation witness:** random potential mediators and outcomes on `Bool × Bool` with
nonzero `avgNaturalDirectEffect` (`2`), nonzero `avgNaturalIndirectEffect` (`3`), and nonzero
`avgTotalMediationEffect` (`5`). -/
theorem exists_nonzero_mediation_effects :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (M : Bool → Ω → ℝ) (Y : Bool → ℝ → Ω → ℝ),
      (∀ t₀, avgNaturalDirectEffect Y M t₀ μ = 2) ∧
      (∀ t₁, avgNaturalIndirectEffect Y M t₁ μ = 3) ∧
      avgTotalMediationEffect Y M μ = 5 ∧
      avgTotalMediationEffect Y M μ =
        avgNaturalDirectEffect Y M false μ + avgNaturalIndirectEffect Y M true μ := by
  let M : Bool → Bool × Bool → ℝ :=
    fun t p ↦ (if t then (3 : ℝ) else 0) + (if p.2 then 1 else -1)
  let Y : Bool → ℝ → Bool × Bool → ℝ :=
    fun t m p ↦ (if t then (2 : ℝ) else 0) + m + (if p.1 then 2 else -2)
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, unifBoolProd, inferInstance,
    M, Y, ?_, ?_, ?_, ?_⟩
  · intro t₀
    exact linearSem_avgNaturalDirectEffect (μ := unifBoolProd) (Y := Y) (M := M) (τ₀ := 0)
      (τ := 2) (β := LinearMap.id) (εY := fun p : Bool × Bool ↦ if p.1 then (2 : ℝ) else -2)
      (fun t m p ↦ by simp [Y]) t₀
  · intro t₁
    exact linearSem_avgNaturalIndirectEffect (μ := unifBoolProd) (Y := Y) (M := M) (τ₀ := 0)
      (τ := 2) (β := LinearMap.id) (εY := fun p : Bool × Bool ↦ if p.1 then (2 : ℝ) else -2)
      (α₀ := 0) (α := 3) (εM := fun p : Bool × Bool ↦ if p.2 then (1 : ℝ) else -1)
      (fun t m p ↦ by simp [Y]) (fun t p ↦ by simp [M]) t₁
  · have htot := linearSem_avgTotalMediationEffect (μ := unifBoolProd) (Y := Y) (M := M)
      (τ₀ := 0) (τ := 2) (β := LinearMap.id)
      (εY := fun p : Bool × Bool ↦ if p.1 then (2 : ℝ) else -2) (α₀ := 0) (α := 3)
      (εM := fun p : Bool × Bool ↦ if p.2 then (1 : ℝ) else -1)
      (fun t m p ↦ by simp [Y]) (fun t p ↦ by simp [M])
    rw [htot]
    simp only [LinearMap.id_coe, id_eq]
    norm_num
  · exact avgTotalMediationEffect_eq_add Integrable.of_finite Integrable.of_finite

/-- **Masked / compensatory mediation witness (zero total effect despite nonzero pathways):**
direct effect $\tau = 2$ and indirect effect $\beta \alpha = -2$ cancel to
`avgTotalMediationEffect Y M μ = 0`. -/
theorem exists_masked_totalMediationEffect_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (M : Bool → Ω → ℝ) (Y : Bool → ℝ → Ω → ℝ),
      (∀ t₀, avgNaturalDirectEffect Y M t₀ μ = 2 ∧ avgNaturalDirectEffect Y M t₀ μ ≠ 0) ∧
      (∀ t₁, avgNaturalIndirectEffect Y M t₁ μ = -2 ∧ avgNaturalIndirectEffect Y M t₁ μ ≠ 0) ∧
      avgTotalMediationEffect Y M μ = 0 := by
  let M : Bool → Bool × Bool → ℝ :=
    fun t p ↦ (if t then (2 : ℝ) else 0) + (if p.2 then 1 else -1)
  let Y : Bool → ℝ → Bool × Bool → ℝ :=
    fun t m p ↦ (if t then (2 : ℝ) else 0) + (-m) + (if p.1 then 2 else -2)
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, unifBoolProd, inferInstance,
    M, Y, ?_, ?_, ?_⟩
  · intro t₀
    have hnde : avgNaturalDirectEffect Y M t₀ unifBoolProd = 2 :=
      linearSem_avgNaturalDirectEffect (μ := unifBoolProd) (Y := Y) (M := M) (τ₀ := 0)
        (τ := 2) (β := -LinearMap.id) (εY := fun p : Bool × Bool ↦ if p.1 then (2 : ℝ) else -2)
        (fun t m p ↦ by simp [Y]) t₀
    exact ⟨hnde, by rw [hnde]; norm_num⟩
  · intro t₁
    have hnie : avgNaturalIndirectEffect Y M t₁ unifBoolProd = -2 :=
      linearSem_avgNaturalIndirectEffect (μ := unifBoolProd) (Y := Y) (M := M) (τ₀ := 0)
        (τ := 2) (β := -LinearMap.id) (εY := fun p : Bool × Bool ↦ if p.1 then (2 : ℝ) else -2)
        (α₀ := 0) (α := 2) (εM := fun p : Bool × Bool ↦ if p.2 then (1 : ℝ) else -1)
        (fun t m p ↦ by simp [Y]) (fun t p ↦ by simp [M]) t₁
    exact ⟨hnie, by rw [hnie]; norm_num⟩
  · have htot : avgTotalMediationEffect Y M unifBoolProd = 2 + (-2 : ℝ) :=
      linearSem_avgTotalMediationEffect (μ := unifBoolProd) (Y := Y) (M := M) (τ₀ := 0)
        (τ := 2) (β := -LinearMap.id) (εY := fun p : Bool × Bool ↦ if p.1 then (2 : ℝ) else -2)
        (α₀ := 0) (α := 2) (εM := fun p : Bool × Bool ↦ if p.2 then (1 : ℝ) else -1)
        (fun t m p ↦ by simp [Y]) (fun t p ↦ by simp [M])
    rw [htot]; norm_num

/-- **Mediator--treatment interaction asymmetry witness:** multiplicative interaction
$Y(t, m, \omega) = \mathbf{1}_{\{t = 1\}} m + \varepsilon_Y(\omega)$ violates
`HasNoMediatorInteraction` and separates `true` vs `false` baselines (`0 ≠ 1`). -/
theorem exists_mediatorInteraction_asymmetry :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (M : Bool → Ω → ℝ) (Y : Bool → ℝ → Ω → ℝ),
      avgNaturalDirectEffect Y M false μ ≠ avgNaturalDirectEffect Y M true μ ∧
      avgNaturalIndirectEffect Y M false μ ≠ avgNaturalIndirectEffect Y M true μ ∧
      ¬ ∃ L : ℝ →ₗ[ℝ] ℝ, HasNoMediatorInteraction Y L μ := by
  let M : Bool → Bool → ℝ := fun t _ ↦ if t then 1 else 0
  let Y : Bool → ℝ → Bool → ℝ := fun t m b ↦ (if t then m else 0) + (if b then 1 else -1)
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, unifBool, inferInstance, M, Y,
    ?_, ?_, ?_⟩
  · have h0 : avgNaturalDirectEffect Y M false unifBool = 0 := by
      rw [avgNaturalDirectEffect_def, integral_unifBool]; simp [Y, M]
    have h1 : avgNaturalDirectEffect Y M true unifBool = 1 := by
      rw [avgNaturalDirectEffect_def, integral_unifBool]; simp [Y, M]
    rw [h0, h1]; norm_num
  · have h0 : avgNaturalIndirectEffect Y M false unifBool = 0 := by
      rw [avgNaturalIndirectEffect_def, integral_unifBool]; simp [Y]
    have h1 : avgNaturalIndirectEffect Y M true unifBool = 1 := by
      rw [avgNaturalIndirectEffect_def, integral_unifBool]; simp [Y, M]
    rw [h0, h1]; norm_num
  · rintro ⟨L, hL⟩
    have hf := hL false 1 0
    have ht := hL true 1 0
    simp only [Y, ↓reduceIte, Bool.false_eq_true, sub_zero, sub_self, integral_zero] at hf
    simp only [Y, ↓reduceIte, sub_zero, add_sub_add_right_eq_sub, integral_const, probReal_univ,
      smul_eq_mul, mul_one] at ht
    have h01 : (0 : ℝ) = 1 := hf.trans ht.symm
    norm_num at h01

/-- **Positive sequential ignorability witness:** randomized treatment `T = Prod.fst` with
independent mediator disturbance `Prod.snd` satisfies `IsSequentialIgnorable` with nonzero
direct (`2`) and indirect (`1`) effects. -/
theorem exists_isSequentialIgnorable_nontrivial :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (T : Ω → Bool) (hT : Measurable T)
      (M : Bool → Ω → ℝ) (Y : Bool → ℝ → Ω → ℝ),
      IsSequentialIgnorable T M Y hT μ ∧
      (∀ t₀, avgNaturalDirectEffect Y M t₀ μ = 2) ∧
      (∀ t₁, avgNaturalIndirectEffect Y M t₁ μ = 1) := by
  let T : Bool × Bool → Bool := Prod.fst
  let εM : Bool → Bool × Bool → ℝ := fun _ p ↦ if p.2 then 1 else 0
  let εY : Bool → Bool × Bool → ℝ := fun _ _ ↦ 0
  let fM : Bool → ℝ → ℝ := fun t u ↦ (if t then 1 else 0) + u
  let fY : Bool → ℝ → ℝ → ℝ := fun t m v ↦ (if t then 2 else 0) + m + v
  let M : Bool → Bool × Bool → ℝ := fun t p ↦ fM t (εM t p)
  let Y : Bool → ℝ → Bool × Bool → ℝ := fun t m p ↦ fY t m (εY t p)
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, unifBoolProd, inferInstance,
    T, measurable_fst, M, Y, ?_, ?_, ?_⟩
  · refine isSequentialIgnorable_of_indep_noise measurable_fst
      (fun _ ↦ Measurable.of_discrete) (fun _ ↦ measurable_const)
      (fun _ ↦ measurable_const.add measurable_id)
      (fun _ _ ↦ measurable_const.add measurable_id)
      (fun _ _ ↦ ?_) (fun _ _ ↦ indepFun_const_left 0 _)
    let g : Bool → ℝ × ℝ := fun b ↦ (0, if b then 1 else 0)
    exact indepFun_fst_snd_unifBoolProd.comp measurable_id (Measurable.of_discrete (f := g))
  · intro t₀
    exact linearSem_avgNaturalDirectEffect (μ := unifBoolProd) (Y := Y) (M := M) (τ₀ := 0)
      (τ := 2) (β := LinearMap.id) (εY := fun _ ↦ 0) (fun t m p ↦ by simp [Y, fY, εY]) t₀
  · intro t₁
    exact linearSem_avgNaturalIndirectEffect (μ := unifBoolProd) (Y := Y) (M := M) (τ₀ := 0)
      (τ := 2) (β := LinearMap.id) (εY := fun _ ↦ 0) (α₀ := 0) (α := 1)
      (εM := fun p : Bool × Bool ↦ if p.2 then 1 else 0)
      (fun t m p ↦ by simp [Y, fY, εY]) (fun t p ↦ by simp [M, fM, εM]) t₁

/-- **Confounded mediator--outcome witness:** even when treatment `T = Prod.fst` is completely
randomized (satisfying condition (1) of `IsSequentialIgnorable`), an unmeasured common cause
`Prod.snd` of `M` and `Y` violates conditional independence given `T`, so
`IsSequentialIgnorable` fails. -/
theorem exists_not_isSequentialIgnorable_of_randomized_treatment :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (T : Ω → Bool) (hT : Measurable T)
      (M : Bool → Ω → ℝ) (Y : Bool → ℝ → Ω → ℝ),
      (∀ t t' : Bool, ∀ m : ℝ, IndepFun T (fun ω ↦ (Y t' m ω, M t ω)) μ) ∧
      ¬ IsSequentialIgnorable T M Y hT μ := by
  classical
  let T : Bool × Bool → Bool := Prod.fst
  let M : Bool → Bool × Bool → ℝ := fun _ p ↦ if p.2 then 1 else 0
  let Y : Bool → ℝ → Bool × Bool → ℝ := fun _ m p ↦ m + (if p.2 then 1 else 0)
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, unifBoolProd, inferInstance,
    T, measurable_fst, M, Y, ?_, ?_⟩
  · intro t t' m
    have hcomp : (fun p : Bool × Bool ↦ (Y t' m p, M t p)) =
        (fun b : Bool ↦ (m + (if b then 1 else 0), if b then 1 else 0)) ∘ Prod.snd := rfl
    rw [hcomp]
    exact indepFun_fst_snd_unifBoolProd.comp measurable_id Measurable.of_discrete
  · intro hSI
    have hci := (condIndepFun_iff_condExp_inter_preimage_eq_mul
      (Measurable.of_discrete : Measurable fun p ↦ Y false 0 p)
      (Measurable.of_discrete : Measurable fun p ↦ M false p)).mp
      (hSI.condIndepFun false false 0) {1} {1} (measurableSet_singleton 1)
      (measurableSet_singleton 1)
    have hindY : IndepFun T (fun p ↦ Y false 0 p) unifBoolProd :=
      hSI.indepFun_outcome false 0
    have hindM : IndepFun T (M false) unifBoolProd :=
      hSI.indepFun_mediator false
    have hindYM : IndepFun T (fun p ↦ (Y false 0 p, M false p)) unifBoolProd :=
      hSI.indepFun false false 0
    have h1 := condExp_indicator_eq_const_of_indepFun measurable_fst
      Measurable.of_discrete hindY (measurableSet_singleton (1 : ℝ))
    have h2 := condExp_indicator_eq_const_of_indepFun measurable_fst
      Measurable.of_discrete hindM (measurableSet_singleton (1 : ℝ))
    have h12 := condExp_indicator_eq_const_of_indepFun measurable_fst
      Measurable.of_discrete hindYM ((measurableSet_singleton (1 : ℝ)).prod
      (measurableSet_singleton (1 : ℝ)))
    have hinter : (fun p ↦ (Y false 0 p, M false p)) ⁻¹'
        ({(1 : ℝ)} ×ˢ {(1 : ℝ)}) =
        (fun p ↦ Y false 0 p) ⁻¹' {1} ∩ M false ⁻¹' {1} := rfl
    rw [hinter] at h12
    have hae : (fun _ : Bool × Bool ↦
        unifBoolProd.real ((fun p ↦ Y false 0 p) ⁻¹' {1} ∩ M false ⁻¹' {1})) =ᵐ[unifBoolProd]
        fun _ ↦ unifBoolProd.real ((fun p ↦ Y false 0 p) ⁻¹' {1}) *
          unifBoolProd.real (M false ⁻¹' {1}) := by
      filter_upwards [hci, h1, h2, h12] with p hp h1p h2p h12p
      rw [← h12p, hp, h1p, h2p]
    have hval := (ae_eq_unifBoolProd_iff.mp hae) (true, true)
    rw [unifBoolProd_real_eq, unifBoolProd_real_eq, unifBoolProd_real_eq] at hval
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Y, M] at hval
    norm_num at hval

end MediationWitnesses

end ProbabilityTheory
