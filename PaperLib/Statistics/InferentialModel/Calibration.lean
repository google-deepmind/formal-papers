module

public import PaperLib.Statistics.InferentialModel.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Frequentist Calibration, Topological Validity, and Post-Selection Coverage

This module develops the frequentist validity and coverage theory of Inferential Models (IMs) on
top of `PaperLib.Statistics.InferentialModel.Basic`:

1. **Frequentist calibration, singleton plausibility regions, and confidence regions**:
   `ProbabilityTheory.IsCalibratedIM` formalizes Martin and Liu's validity criterion
   $(P_X(\theta))^{\mathrm{r}}(\{x \mid 1 - \alpha \le \mathrm{bel}_x(A; \mathcal{S})\}) \le \alpha$
   for all assertions $A$, levels $\alpha \in (0, 1)$, and false parameters $\theta \notin A$,
   paired with the singleton plausibility region `ProbabilityTheory.plausibilityRegion` and general
   $(1 - \alpha)$-confidence regions `ProbabilityTheory.IsConfidenceRegion`.
2. **Dimension-free sublevel validity and second-countable closed-support validity**:
   unconditional auxiliary-space and pushforward-sample validity of `ProbabilityTheory.sublevelPRS`
   for any measurable real score $h$ without topological assumptions on the auxiliary space, and
   general Lindelöf closed-intersection validity for arbitrary admissible predictive random sets
   with closed focal elements on second-countable auxiliary spaces.
3. **Plausibility calibration, confidence-region duality, and simultaneous post-selection
   coverage**: dual plausibility tail bounds on true assertions, $(1 - \alpha)$-coverage of the
   singleton plausibility region, and valid finite-sample coverage under arbitrary data-dependent
   model selection and parameter projection without multiplicity adjustment.

## Main declarations

- `ProbabilityTheory.IsCalibratedIM`, `ProbabilityTheory.isCalibratedIM_iff`: frequentist
  calibration of an Inferential Model with respect to a parametric sampling family.
- `ProbabilityTheory.plausibilityRegion`, `ProbabilityTheory.plausibilityRegion_anti`: singleton
  plausibility region $\Pi_x(\alpha)$ and its antitonicity in $\alpha$.
- `ProbabilityTheory.IsConfidenceRegion`, `ProbabilityTheory.exists_isConfidenceRegion`,
  `ProbabilityTheory.exists_not_isConfidenceRegion`: $(1 - \alpha)$-confidence regions and
  nontrivial witnesses on `Fin 2`.
- `ProbabilityTheory.measureReal_aux_belief_sublevelPRS_ge_le`,
  `ProbabilityTheory.measureReal_belief_sublevelPRS_ge_le`,
  `ProbabilityTheory.isCalibratedIM_sublevelPRS`: unconditional frequentist validity of canonical
  sublevel predictive random sets.
- `ProbabilityTheory.measureReal_aux_belief_ge_le_of_isClosed`,
  `ProbabilityTheory.measureReal_belief_ge_le_of_isClosed`,
  `ProbabilityTheory.isCalibratedIM_of_isClosed`: Lindelöf validity of admissible predictive random
  sets with closed focal elements on second-countable auxiliary spaces.
- `ProbabilityTheory.exists_isCalibratedIM`, `ProbabilityTheory.exists_not_isCalibratedIM`:
  nontrivial positive and negative calibration witnesses on `Fin 2`.
- `ProbabilityTheory.IsCalibratedIM.measureReal_plausibility_le`,
  `ProbabilityTheory.IsCalibratedIM.measureReal_mem_plausibilityRegion_ge`,
  `ProbabilityTheory.IsCalibratedIM.isConfidenceRegion_plausibilityRegion`,
  `ProbabilityTheory.mem_plausibilityRegion_subset_proj_image`,
  `ProbabilityTheory.IsCalibratedIM.measureReal_proj_mem_image_plausibilityRegion_ge`: dual
  plausibility calibration, confidence-region duality, and simultaneous post-selection projection
  coverage.

## Source correspondence

- — `ProbabilityTheory.IsCalibratedIM`,
  `ProbabilityTheory.isCalibratedIM_iff`, `ProbabilityTheory.plausibilityRegion`,
  `ProbabilityTheory.mem_plausibilityRegion_iff`, `ProbabilityTheory.plausibilityRegion_anti`,
  `ProbabilityTheory.IsConfidenceRegion`, `ProbabilityTheory.isConfidenceRegion_iff`,
  `ProbabilityTheory.exists_isConfidenceRegion`, `ProbabilityTheory.exists_not_isConfidenceRegion`
- —
  `ProbabilityTheory.measureReal_aux_belief_sublevelPRS_ge_le`,
  `ProbabilityTheory.measureReal_belief_sublevelPRS_ge_le`,
  `ProbabilityTheory.isCalibratedIM_sublevelPRS`,
  `ProbabilityTheory.measureReal_aux_belief_ge_le_of_isClosed`,
  `ProbabilityTheory.measureReal_belief_ge_le_of_isClosed`,
  `ProbabilityTheory.isCalibratedIM_of_isClosed`,
  `ProbabilityTheory.exists_isCalibratedIM`, `ProbabilityTheory.exists_not_isCalibratedIM`
- —
  `ProbabilityTheory.IsCalibratedIM.measureReal_plausibility_le`,
  `ProbabilityTheory.IsCalibratedIM.measureReal_mem_plausibilityRegion_ge`,
  `ProbabilityTheory.IsCalibratedIM.isConfidenceRegion_plausibilityRegion`,
  `ProbabilityTheory.mem_plausibilityRegion_subset_proj_image`,
  `ProbabilityTheory.IsCalibratedIM.measureReal_proj_mem_image_plausibilityRegion_ge`

## References

* Anthony C. Davison, Nancy Reid, *The Tangent Exponential Model*, arXiv:2106.10496 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

section CalibrationAndPostSelectionCoverage

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- An Inferential Model $(P_\Omega, \Theta, \mathcal{S})$ is frequentist-calibrated (valid in the
sense of Martin and Liu) with respect to a parametric family of sampling measures
$(P_X(\theta))_{\theta \in \mathrm{Param}}$ if for every assertion $A \subseteq \mathrm{Param}$,
every significance level $\alpha \in (0, 1)$, and every false parameter value $\theta \notin A$,
the sampling probability that the belief in $A$ is at least $1 - \alpha$ does not exceed
$\alpha$. -/
class IsCalibratedIM {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param)
    (S : PredictiveRandomSet Ω Aux) : Prop where
  /-- False-assertion belief tail probability bound at every significance level
  $\alpha \in (0, 1)$ and false parameter $\theta \notin A$. -/
  measureReal_belief_ge_le :
    ∀ (A : Set Param), ∀ α ∈ Ioo (0 : ℝ) 1, ∀ θ ∉ A,
      (P_X θ).real {x : Sample | 1 - α ≤ belief P_Ω Θ S A x} ≤ α

/-- Characterization of `ProbabilityTheory.IsCalibratedIM` by its false-assertion belief tail
probability bound. -/
@[simp, grind =] lemma isCalibratedIM_iff {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Sample] {P_X : Param → Measure Sample} {P_Ω : Measure Ω}
    {Θ : Sample → Aux → Set Param} {S : PredictiveRandomSet Ω Aux} :
    IsCalibratedIM P_X P_Ω Θ S ↔
      ∀ (A : Set Param), ∀ α ∈ Ioo (0 : ℝ) 1, ∀ θ ∉ A,
        (P_X θ).real {x : Sample | 1 - α ≤ belief P_Ω Θ S A x} ≤ α :=
  ⟨fun h ↦ h.measureReal_belief_ge_le, fun h ↦ ⟨h⟩⟩

/-- The level-$\alpha$ singleton plausibility region
$\Pi_x(\alpha) = \{\theta \in \mathrm{Param} \mid \alpha < \mathrm{pl}_x(\{\theta\}; \mathcal{S})\}$
at threshold $\alpha \in \mathbb{R}$ and observation $x \in \mathrm{Sample}$. -/
def plausibilityRegion {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) (α : ℝ) (x : Sample) :
    Set Param :=
  {θ : Param | α < plausibility P_Ω Θ S {θ} x}

/-- Definitional unfolding of `ProbabilityTheory.plausibilityRegion`. -/
lemma plausibilityRegion_def {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) (α : ℝ) (x : Sample) :
    plausibilityRegion P_Ω Θ S α x = {θ : Param | α < plausibility P_Ω Θ S {θ} x} := rfl

/-- Membership characterization for `ProbabilityTheory.plausibilityRegion`. -/
@[simp, grind =] lemma mem_plausibilityRegion_iff {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    {P_Ω : Measure Ω} {Θ : Sample → Aux → Set Param} {S : PredictiveRandomSet Ω Aux}
    {α : ℝ} {x : Sample} {θ : Param} :
    θ ∈ plausibilityRegion P_Ω Θ S α x ↔ α < plausibility P_Ω Θ S {θ} x := Iff.rfl

/-- Antitonicity of the singleton plausibility region $\Pi_x(\alpha)$ with respect to the threshold
$\alpha$. -/
lemma plausibilityRegion_anti {Ω Sample Param Aux : Type*} [MeasurableSpace Ω] (P_Ω : Measure Ω)
    (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (x : Sample) :
    plausibilityRegion P_Ω Θ S α₂ x ⊆ plausibilityRegion P_Ω Θ S α₁ x :=
  fun _ hθ ↦ lt_of_le_of_lt hα (mem_plausibilityRegion_iff.mp hθ)

/-- For any threshold $\alpha \ge 1$, the singleton plausibility region $\Pi_x(\alpha)$ is
empty. -/
lemma plausibilityRegion_eq_empty_of_one_le {Ω Sample Param Aux : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param) (S : PredictiveRandomSet Ω Aux) {α : ℝ}
    (hα : 1 ≤ α) (x : Sample) :
    plausibilityRegion P_Ω Θ S α x = ∅ :=
  eq_empty_of_forall_notMem fun θ hθ ↦
    not_lt_of_ge ((plausibility_le_one P_Ω Θ S {θ} x).trans hα) (mem_plausibilityRegion_iff.mp hθ)

/-- A data-dependent parameter subset $C : \mathrm{Sample} \to \mathcal{P}(\mathrm{Param})$ is a
$(1 - \alpha)$-confidence region on $\Theta_0 \subseteq \mathrm{Param}$ under a family of sampling
measures $(P_X(\theta))_{\theta \in \mathrm{Param}}$ if $C(x) \subseteq \Theta_0$ for all $x$ and
$1 - \alpha \le (P_X(\theta))^{\mathrm{r}}(\{x \mid \theta \in C(x)\})$ for every
$\theta \in \Theta_0$. -/
def IsConfidenceRegion {Sample Param : Type*} [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (Θ₀ : Set Param) (C : Sample → Set Param) (α : ℝ) : Prop :=
  (∀ x, C x ⊆ Θ₀) ∧ ∀ θ ∈ Θ₀, 1 - α ≤ (P_X θ).real {x : Sample | θ ∈ C x}

/-- Definitional unfolding of `ProbabilityTheory.IsConfidenceRegion`. -/
lemma isConfidenceRegion_def {Sample Param : Type*} [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (Θ₀ : Set Param) (C : Sample → Set Param) (α : ℝ) :
    IsConfidenceRegion P_X Θ₀ C α =
      ((∀ x, C x ⊆ Θ₀) ∧ ∀ θ ∈ Θ₀, 1 - α ≤ (P_X θ).real {x : Sample | θ ∈ C x}) := rfl

/-- Characterization of `ProbabilityTheory.IsConfidenceRegion` by target-set containment and
uniform coverage probability. -/
@[simp, grind =] lemma isConfidenceRegion_iff {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ₀ : Set Param} {C : Sample → Set Param} {α : ℝ} :
    IsConfidenceRegion P_X Θ₀ C α ↔
      (∀ x, C x ⊆ Θ₀) ∧ ∀ θ ∈ Θ₀, 1 - α ≤ (P_X θ).real {x : Sample | θ ∈ C x} := Iff.rfl

/-- Every realization `C x` of a confidence region on `Θ₀` is contained in `Θ₀`. -/
lemma IsConfidenceRegion.subset {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ₀ : Set Param} {C : Sample → Set Param} {α : ℝ}
    (h : IsConfidenceRegion P_X Θ₀ C α) (x : Sample) : C x ⊆ Θ₀ := h.1 x

/-- A $(1 - \alpha)$-confidence region on `Θ₀` covers every parameter $\theta \in \Theta_0$ with
sampling probability at least $1 - \alpha$. -/
lemma IsConfidenceRegion.measureReal_mem_ge {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ₀ : Set Param} {C : Sample → Set Param} {α : ℝ}
    (h : IsConfidenceRegion P_X Θ₀ C α) {θ : Param} (hθ : θ ∈ Θ₀) :
    1 - α ≤ (P_X θ).real {x : Sample | θ ∈ C x} := h.2 θ hθ

/-- Monotonicity of `IsConfidenceRegion` with respect to the nominal error level $\alpha$. -/
lemma IsConfidenceRegion.mono_level {Sample Param : Type*} [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ₀ : Set Param} {C : Sample → Set Param} {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) (h : IsConfidenceRegion P_X Θ₀ C α₁) :
    IsConfidenceRegion P_X Θ₀ C α₂ :=
  ⟨h.subset, fun _ hθ ↦ (sub_le_sub_left hα 1).trans (h.measureReal_mem_ge hθ)⟩

/-- There exist probability sampling measures on `Fin 2`, a confidence region map on `Fin 2`, and
$\alpha \in (0, 1)$ forming a $(1 - \alpha)$-confidence region on `univ`. -/
theorem exists_isConfidenceRegion :
    ∃ (P_X : Fin 2 → Measure (Fin 2)) (C : Fin 2 → Set (Fin 2)) (α : ℝ),
      (∀ θ, IsProbabilityMeasure (P_X θ)) ∧ α ∈ Ioo (0 : ℝ) 1 ∧
        IsConfidenceRegion P_X univ C α := by
  refine ⟨fun θ ↦ Measure.dirac θ, fun x ↦ {x}, 1 / 2, fun _ ↦ inferInstance,
    ⟨by norm_num, by norm_num⟩, isConfidenceRegion_iff.mpr ⟨fun _ ↦ subset_univ _, fun θ _ ↦ ?_⟩⟩
  have hset : {x : Fin 2 | θ ∈ ({x} : Set (Fin 2))} = {θ} := by ext x; simp [eq_comm]
  rw [hset]
  simp only [measureReal_def, Measure.dirac_apply' _ .of_discrete,
    indicator_of_mem (mem_singleton θ), Pi.one_apply, ENNReal.toReal_one]
  norm_num

/-- There exist probability sampling measures on `Fin 2`, a nonempty-valued set map on `Fin 2`, and
$\alpha \in (0, 1)$ for which $(1 - \alpha)$-confidence coverage on `univ` fails. -/
theorem exists_not_isConfidenceRegion :
    ∃ (P_X : Fin 2 → Measure (Fin 2)) (C : Fin 2 → Set (Fin 2)) (α : ℝ),
      (∀ θ, IsProbabilityMeasure (P_X θ)) ∧ α ∈ Ioo (0 : ℝ) 1 ∧
        ¬ IsConfidenceRegion P_X univ C α := by
  refine ⟨fun θ ↦ Measure.dirac θ, fun x ↦ {x + 1}, 1 / 2, fun _ ↦ inferInstance,
    ⟨by norm_num, by norm_num⟩, fun h ↦ ?_⟩
  have hge := h.measureReal_mem_ge (mem_univ (0 : Fin 2))
  have hset : {x : Fin 2 | (0 : Fin 2) ∈ ({x + 1} : Set (Fin 2))} = {1} := by
    ext x; fin_cases x <;> decide
  rw [hset] at hge
  simp only [measureReal_def, Measure.dirac_apply' _ .of_discrete,
    indicator_of_notMem (show (0 : Fin 2) ∉ ({1} : Set (Fin 2)) by decide),
    ENNReal.toReal_zero] at hge
  norm_num at hge

private lemma tendsto_measureReal_iInter_atTop {Aux : Type*} [MeasurableSpace Aux]
    (P_U : Measure Aux) [IsFiniteMeasure P_U] {s : ℕ → Set Aux}
    (hm : ∀ n, NullMeasurableSet (s n) P_U) (hs : Antitone s) :
    Tendsto (fun n ↦ P_U.real (s n)) atTop (𝓝 (P_U.real (⋂ n, s n))) := by
  simp only [measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top P_U _)).comp
    (tendsto_measure_iInter_atTop hm hs ⟨0, measure_ne_top P_U _⟩)

/-- **Sublevel IM Validity Lemma (Auxiliary Space Form)**: for any measurable function
$h : \mathrm{Aux} \to \mathbb{R}$, probability measure $P_U$, association
$a : \mathrm{Param} \to \mathrm{Aux} \to \mathrm{Sample}$, and focal map $\Theta$ satisfying
$\theta \in \Theta_{a(\theta, u)}(u)$ for all $\theta, u$, if $\theta \notin A$ and
$\alpha \in (0, 1)$, then
$P_U^{\mathrm{r}}(\{u \mid 1 - \alpha \le \mathrm{bel}_{a(\theta, u)}(A; \mathcal{S}_h)\})
\le \alpha$ without any topological hypotheses on $\mathrm{Aux}$ or measurability hypotheses on
$a$. -/
theorem measureReal_aux_belief_sublevelPRS_ge_le {Sample Param Aux : Type*}
    [MeasurableSpace Aux] (P_U : Measure Aux) [IsProbabilityMeasure P_U]
    (a : Param → Aux → Sample) (Θ : Sample → Aux → Set Param)
    (haΘ : ∀ θ u, θ ∈ Θ (a θ u) u) {h : Aux → ℝ} (hh : Measurable h)
    (A : Set Param) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {θ : Param} (hθ : θ ∉ A) :
    P_U.real {u : Aux | 1 - α ≤ belief P_U Θ (sublevelPRS h) A (a θ u)} ≤ α := by
  have hadm := isAdmissiblePRS_sublevelPRS P_U hh
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 2) ((1 - α) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith [hα.2])
  have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hthr_pos : 0 < 1 - α - δ := by
    have hle : δ ≤ (1 - α) / 2 := min_le_right _ _
    linarith [hα.2]
  have hthr_lt_one : 1 - α - δ < 1 := by linarith [hα.1, hδ_pos]
  let R : Set ℝ := {r : ℝ | 1 - α - δ < P_U.real (sublevelSet h r)}
  have hR_ne : R.Nonempty := by
    have hmono : Monotone (fun n : ℕ ↦ sublevelSet h (n : ℝ)) :=
      fun _ _ hmn ↦ sublevelSet_mono h (by exact_mod_cast hmn)
    have hunion : (⋃ n : ℕ, sublevelSet h (n : ℝ)) = univ :=
      eq_univ_of_forall fun u ↦ mem_iUnion.mpr ⟨⌈h u⌉₊, mem_sublevelSet_iff.mpr (Nat.le_ceil (h u))⟩
    have hlim : Tendsto (fun n : ℕ ↦ P_U.real (sublevelSet h (n : ℝ))) atTop (𝓝 1) := by
      have h1_eq : (1 : ℝ) = P_U.real (⋃ n : ℕ, sublevelSet h (n : ℝ)) := by rw [hunion]; simp
      rw [h1_eq]
      simp only [measureReal_def]
      exact (ENNReal.tendsto_toReal (measure_ne_top P_U _)).comp
        (tendsto_measure_iUnion_atTop hmono)
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_nhds hthr_lt_one)).exists
    exact ⟨(n : ℝ), hn⟩
  have hR_bdd : BddBelow R := by
    have hanti : Antitone (fun n : ℕ ↦ sublevelSet h (-(n : ℝ))) :=
      fun _ _ hmn ↦ sublevelSet_mono h (neg_le_neg (by exact_mod_cast hmn))
    have hinter : (⋂ n : ℕ, sublevelSet h (-(n : ℝ))) = ∅ :=
      eq_empty_of_forall_notMem fun u hu ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt (-h u)
        linarith [mem_sublevelSet_iff.mp (mem_iInter.mp hu n)]
    have hlim : Tendsto (fun n : ℕ ↦ P_U.real (sublevelSet h (-(n : ℝ)))) atTop (𝓝 0) := by
      have h0_eq : (0 : ℝ) = P_U.real (⋂ n : ℕ, sublevelSet h (-(n : ℝ))) := by rw [hinter]; simp
      rw [h0_eq]
      exact tendsto_measureReal_iInter_atTop P_U
        (fun n ↦ (measurableSet_sublevelSet hh (-(n : ℝ))).nullMeasurableSet) hanti
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds hthr_pos)).exists
    refine ⟨-(n : ℝ), fun r hr ↦ le_of_not_gt fun hrn ↦ ?_⟩
    exact not_lt_of_ge (measureReal_mono (sublevelSet_mono h hrn.le)) (lt_trans hn hr)
  let r₀ : ℝ := sInf R
  have hr₀_prob : 1 - α - δ ≤ P_U.real (sublevelSet h r₀) := by
    have hanti : Antitone (fun n : ℕ ↦ sublevelSet h (r₀ + 1 / ((n : ℝ) + 1))) :=
      fun _ _ hmn ↦ sublevelSet_mono h
        (add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) r₀)
    have hinter : (⋂ n : ℕ, sublevelSet h (r₀ + 1 / ((n : ℝ) + 1))) = sublevelSet h r₀ := by
      ext u; simp only [mem_iInter, mem_sublevelSet_iff]
      refine ⟨fun hu ↦ le_of_forall_pos_lt_add fun η hη ↦ ?_,
        fun hu _ ↦ hu.trans (le_add_of_nonneg_right (by positivity))⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
      have hlt : 1 / ((n : ℝ) + 1) < η :=
        (one_div_lt (by positivity) hη).mpr (hn.trans (lt_add_one (n : ℝ)))
      linarith [hu n]
    have hlim : Tendsto (fun n : ℕ ↦ P_U.real (sublevelSet h (r₀ + 1 / ((n : ℝ) + 1))))
        atTop (𝓝 (P_U.real (sublevelSet h r₀))) := by
      rw [← hinter]
      exact tendsto_measureReal_iInter_atTop P_U
        (fun n ↦ (measurableSet_sublevelSet hh (r₀ + 1 / ((n : ℝ) + 1))).nullMeasurableSet) hanti
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r, hrR, hrr₀⟩ := (csInf_lt_iff hR_bdd hR_ne).mp (lt_add_of_pos_right r₀ hpos_n)
    exact hrR.le.trans (measureReal_mono (sublevelSet_mono h hrr₀.le))
  have hsub_compl :
      {u : Aux | 1 - α ≤ belief P_U Θ (sublevelPRS h) A (a θ u)} ⊆ (sublevelSet h r₀)ᶜ := by
    intro u hu
    have hlt_bel : 1 - α - δ < belief P_U Θ (sublevelPRS h) A (a θ u) := by
      linarith [mem_ofPred_eq.mp hu]
    rw [hadm.belief_eq_sSup] at hlt_bel
    obtain ⟨_, ⟨F, ⟨hF_supp, hFA⟩, rfl⟩, hF_gt⟩ :=
      (lt_csSup_iff (bddAbove_measureReal_image_subset P_U _ _) (hadm.nonempty_image_subset _)).mp
        hlt_bel
    have hu_not_A : u ∉ aEvent Θ A (a θ u) := fun huA ↦ hθ (mem_aEvent_iff.mp huA (haΘ θ u))
    rw [sublevelPRS_support] at hF_supp
    rcases mem_sublevelSupport_iff.mp hF_supp with rfl | rfl | ⟨r, rfl⟩
    · simp only [measureReal_empty] at hF_gt; linarith
    · exact False.elim (hu_not_A (hFA (mem_univ u)))
    · have hr₀_le_r : r₀ ≤ r := csInf_le hR_bdd hF_gt
      have hr_lt_hu : r < h u := lt_of_not_ge fun hur ↦ hu_not_A (hFA (mem_sublevelSet_iff.mpr hur))
      exact fun hur₀ ↦
        not_lt_of_ge (mem_sublevelSet_iff.mp hur₀) (lt_of_le_of_lt hr₀_le_r hr_lt_hu)
  have hprob_compl : P_U.real ((sublevelSet h r₀)ᶜ) ≤ α + δ := by
    rw [probReal_compl_eq_one_sub (measurableSet_sublevelSet hh r₀)]; linarith
  exact lt_of_le_of_lt ((measureReal_mono hsub_compl).trans hprob_compl) (by linarith)

/-- **Sublevel IM Validity Theorem**: under $P_X(\theta) = P_U \circ a_\theta^{-1}$ with
$\theta \in \Theta_{a(\theta, u)}(u)$, $P_U$-almost everywhere measurable $a_\theta$, and
measurable belief superlevel sets, the belief rejection probability under `sublevelPRS h` at any
false parameter $\theta \notin A$ is at most $\alpha$. -/
theorem measureReal_belief_sublevelPRS_ge_le {Sample Param Aux : Type*}
    [MeasurableSpace Sample] [MeasurableSpace Aux] (P_U : Measure Aux) [IsProbabilityMeasure P_U]
    (a : Param → Aux → Sample) (Θ : Sample → Aux → Set Param)
    (haΘ : ∀ θ u, θ ∈ Θ (a θ u) u) {h : Aux → ℝ} (hh : Measurable h)
    {A : Set Param} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {θ : Param} (hθ : θ ∉ A)
    (ha_meas : AEMeasurable (a θ) P_U)
    (hm_bel : MeasurableSet {x : Sample | 1 - α ≤ belief P_U Θ (sublevelPRS h) A x}) :
    (P_U.map (a θ)).real {x : Sample | 1 - α ≤ belief P_U Θ (sublevelPRS h) A x} ≤ α := by
  rw [measureReal_def, Measure.map_apply_of_aemeasurable ha_meas hm_bel, ← measureReal_def]
  exact measureReal_aux_belief_sublevelPRS_ge_le P_U a Θ haΘ hh A hα hθ

/-- Bundled `IsCalibratedIM` form for `sublevelPRS h` when the association maps are almost
everywhere measurable and the belief superlevel sets are measurable. -/
theorem isCalibratedIM_sublevelPRS {Sample Param Aux : Type*}
    [MeasurableSpace Sample] [MeasurableSpace Aux] (P_U : Measure Aux) [IsProbabilityMeasure P_U]
    (a : Param → Aux → Sample) (Θ : Sample → Aux → Set Param)
    (haΘ : ∀ θ u, θ ∈ Θ (a θ u) u) (ha_meas : ∀ θ, AEMeasurable (a θ) P_U)
    {h : Aux → ℝ} (hh : Measurable h)
    (hm_bel : ∀ (A : Set Param), ∀ α ∈ Ioo (0 : ℝ) 1,
      MeasurableSet {x : Sample | 1 - α ≤ belief P_U Θ (sublevelPRS h) A x}) :
    IsCalibratedIM (fun θ ↦ P_U.map (a θ)) P_U Θ (sublevelPRS h) :=
  ⟨fun A α hα θ hθ ↦
    measureReal_belief_sublevelPRS_ge_le P_U a Θ haΘ hh hα hθ (ha_meas θ) (hm_bel A α hα)⟩

/-- **General Topological IM Validity Lemma (Auxiliary Space Form)**: on any second-countable
topological auxiliary space $\mathrm{Aux}$ whose $\sigma$-algebra contains all open sets, if
$\mathcal{S}$ is an admissible predictive random set with closed focal elements in $\mathbb{S}$,
then for every association $a$ and focal map $\Theta$ with $\theta \in \Theta_{a(\theta, u)}(u)$,
every $\theta \notin A$, and every $\alpha \in (0, 1)$,
$P_U^{\mathrm{r}}(\{u \mid 1 - \alpha \le \mathrm{bel}_{a(\theta, u)}(A; \mathcal{S})\})
\le \alpha$. -/
theorem measureReal_aux_belief_ge_le_of_isClosed {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Aux] [SecondCountableTopology Aux]
    [MeasurableSpace Aux] [OpensMeasurableSpace Aux]
    {P_Ω : Measure Ω} {P_U : Measure Aux} [IsProbabilityMeasure P_U]
    {S : PredictiveRandomSet Ω Aux} (hS : IsAdmissiblePRS P_Ω P_U S)
    (hclosed : ∀ F ∈ S.support, IsClosed F)
    (a : Param → Aux → Sample) (Θ : Sample → Aux → Set Param) (haΘ : ∀ θ u, θ ∈ Θ (a θ u) u)
    (A : Set Param) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {θ : Param} (hθ : θ ∉ A) :
    P_U.real {u : Aux | 1 - α ≤ belief P_Ω Θ S A (a θ u)} ≤ α := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 2) ((1 - α) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith [hα.2])
  have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let ℱ : Set (Set Aux) := {F : Set Aux | F ∈ S.support ∧ 1 - α - δ < P_U.real F}
  have hℱ_ne : ℱ.Nonempty := by
    refine ⟨univ, hS.univ_mem_support, ?_⟩
    have hlt1 : 1 - α - δ < 1 := by linarith [hα.1, hδ_pos]
    simpa using hlt1
  have : Nonempty ℱ := hℱ_ne.to_subtype
  obtain ⟨k, hk⟩ := eq_closed_inter_nat (fun F : ℱ ↦ (F : Set Aux)) (fun F ↦ hclosed F F.property.1)
  let G : ℕ → Set Aux := fun N ↦ ⋂ m ≤ N, (k m : Set Aux)
  have hG_mem_ℱ : ∀ N : ℕ, G N ∈ ℱ := fun N ↦ by
    induction N with
    | zero =>
      have hG0 : G 0 = (k 0 : Set Aux) := by ext u; simp [G]
      rw [hG0]; exact (k 0).property
    | succ N ih =>
      have hGN : G (N + 1) = G N ∩ (k (N + 1) : Set Aux) := by
        ext u; simp only [G, mem_iInter, mem_inter_iff, Nat.le_succ_iff]
        exact ⟨fun h ↦ ⟨fun m hm ↦ h m (Or.inl hm), h (N + 1) (Or.inr rfl)⟩,
          fun ⟨h1, h2⟩ m hm ↦ hm.elim (h1 m) (fun heq ↦ heq ▸ h2)⟩
      rcases hS.isNestedFamily_support (G N) ih.1 (k (N + 1)) (k (N + 1)).property.1 with h1 | h2
      · rw [hGN, inter_eq_left.mpr h1]; exact ih
      · rw [hGN, inter_eq_right.mpr h2]; exact (k (N + 1)).property
  have hG_anti : Antitone G :=
    fun _ _ hmn _ hu ↦ mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp hu i (hi.trans hmn)
  let C₀ : Set Aux := ⋂ F : ℱ, (F : Set Aux)
  have hG_inter : (⋂ N : ℕ, G N) = C₀ := by
    change (⋂ N : ℕ, G N) = ⋂ i : ℱ, (i : Set Aux)
    rw [← hk]; ext u; simp only [G, mem_iInter]
    exact ⟨fun h n ↦ h n n le_rfl, fun h _ m _ ↦ h m⟩
  have hC₀_prob : 1 - α - δ ≤ P_U.real C₀ := by
    have hlim : Tendsto (fun N : ℕ ↦ P_U.real (G N)) atTop (𝓝 (P_U.real C₀)) := by
      rw [← hG_inter]
      exact tendsto_measureReal_iInter_atTop P_U
        (fun N ↦ (hS.measurableSet_of_mem_support (hG_mem_ℱ N).1).nullMeasurableSet) hG_anti
    exact ge_of_tendsto hlim (Eventually.of_forall fun N ↦ (hG_mem_ℱ N).2.le)
  have hsub_compl : {u : Aux | 1 - α ≤ belief P_Ω Θ S A (a θ u)} ⊆ C₀ᶜ := fun u hu huC₀ ↦ by
    have hlt_bel : 1 - α - δ < belief P_Ω Θ S A (a θ u) := by linarith [mem_ofPred_eq.mp hu]
    rw [hS.belief_eq_sSup] at hlt_bel
    obtain ⟨_, ⟨F, ⟨hF_supp, hFA⟩, rfl⟩, hF_gt⟩ :=
      (lt_csSup_iff (bddAbove_measureReal_image_subset P_U _ _) (hS.nonempty_image_subset _)).mp
        hlt_bel
    exact hθ (mem_aEvent_iff.mp (hFA (mem_iInter.mp huC₀ ⟨F, hF_supp, hF_gt⟩)) (haΘ θ u))
  have hprob_compl : P_U.real C₀ᶜ ≤ α + δ := by
    rw [probReal_compl_eq_one_sub (isClosed_iInter fun F : ℱ ↦
      hclosed F F.property.1).measurableSet]
    linarith
  exact lt_of_le_of_lt ((measureReal_mono hsub_compl).trans hprob_compl) (by linarith)

/-- **General Topological IM Validity Theorem**: on a second-countable topological auxiliary space
$\mathrm{Aux}$ whose $\sigma$-algebra contains all open sets, if $\mathcal{S}$ is an admissible
predictive random set with closed focal elements in $\mathbb{S}$, then under
$P_X(\theta) = P_U \circ a_\theta^{-1}$ with $\theta \in \Theta_{a(\theta, u)}(u)$, $P_U$-almost
everywhere measurable $a_\theta$, and measurable belief superlevel sets, the rejection probability
at any false parameter $\theta \notin A$ is at most $\alpha$. -/
theorem measureReal_belief_ge_le_of_isClosed {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample]
    [TopologicalSpace Aux] [SecondCountableTopology Aux]
    [MeasurableSpace Aux] [OpensMeasurableSpace Aux]
    {P_Ω : Measure Ω} {P_U : Measure Aux} [IsProbabilityMeasure P_U]
    {S : PredictiveRandomSet Ω Aux} (hS : IsAdmissiblePRS P_Ω P_U S)
    (hclosed : ∀ F ∈ S.support, IsClosed F)
    (a : Param → Aux → Sample) (Θ : Sample → Aux → Set Param) (haΘ : ∀ θ u, θ ∈ Θ (a θ u) u)
    {A : Set Param} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {θ : Param} (hθ : θ ∉ A)
    (ha_meas : AEMeasurable (a θ) P_U)
    (hm_bel : MeasurableSet {x : Sample | 1 - α ≤ belief P_Ω Θ S A x}) :
    (P_U.map (a θ)).real {x : Sample | 1 - α ≤ belief P_Ω Θ S A x} ≤ α := by
  rw [measureReal_def, Measure.map_apply_of_aemeasurable ha_meas hm_bel, ← measureReal_def]
  exact measureReal_aux_belief_ge_le_of_isClosed hS hclosed a Θ haΘ A hα hθ

/-- Bundled `IsCalibratedIM` form on second-countable auxiliary spaces for admissible predictive
random sets with closed focal elements when the association maps are almost everywhere measurable
and the belief superlevel sets are measurable. -/
theorem isCalibratedIM_of_isClosed {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample]
    [TopologicalSpace Aux] [SecondCountableTopology Aux]
    [MeasurableSpace Aux] [OpensMeasurableSpace Aux]
    {P_Ω : Measure Ω} (P_U : Measure Aux) [IsProbabilityMeasure P_U]
    {S : PredictiveRandomSet Ω Aux} (hS : IsAdmissiblePRS P_Ω P_U S)
    (hclosed : ∀ F ∈ S.support, IsClosed F)
    (a : Param → Aux → Sample) (Θ : Sample → Aux → Set Param)
    (haΘ : ∀ θ u, θ ∈ Θ (a θ u) u) (ha_meas : ∀ θ, AEMeasurable (a θ) P_U)
    (hm_bel : ∀ (A : Set Param), ∀ α ∈ Ioo (0 : ℝ) 1,
      MeasurableSet {x : Sample | 1 - α ≤ belief P_Ω Θ S A x}) :
    IsCalibratedIM (fun θ ↦ P_U.map (a θ)) P_Ω Θ S :=
  ⟨fun A α hα θ hθ ↦
    measureReal_belief_ge_le_of_isClosed hS hclosed a Θ haΘ hα hθ (ha_meas θ) (hm_bel A α hα)⟩

/-- There exist probability sampling and auxiliary measures, a focal map, and an admissible
sublevel predictive random set on `Fin 2` forming a frequentist-calibrated Inferential Model. -/
theorem exists_isCalibratedIM :
    ∃ (P_X : Fin 2 → Measure (Fin 2)) (P_Ω : Measure (Fin 2))
      (Θ : Fin 2 → Fin 2 → Set (Fin 2)) (S : PredictiveRandomSet (Fin 2) (Fin 2)),
      (∀ θ, IsProbabilityMeasure (P_X θ)) ∧ IsProbabilityMeasure P_Ω ∧
        IsCalibratedIM P_X P_Ω Θ S := by
  let P_U : Measure (Fin 2) := Measure.dirac 0
  let a : Fin 2 → Fin 2 → Fin 2 := fun θ u ↦ θ + u
  have ha_meas : ∀ θ, Measurable (a θ) := fun _ ↦ .of_discrete
  refine ⟨fun θ ↦ P_U.map (a θ), P_U, pivotalFocalSet (fun x u ↦ x - u),
    sublevelPRS (fun u : Fin 2 ↦ (u.val : ℝ)),
    fun θ ↦ (Measure.isProbabilityMeasure_map_iff (ha_meas θ).aemeasurable).mpr inferInstance,
    inferInstance, isCalibratedIM_sublevelPRS P_U a (pivotalFocalSet (fun x u ↦ x - u))
      (fun θ u ↦ by simp [a]) (fun θ ↦ (ha_meas θ).aemeasurable) .of_discrete
      fun _ _ _ ↦ .of_discrete⟩

/-- There exist probability sampling and auxiliary measures, a focal map, and a predictive random
set on `Fin 2` for which Inferential Model calibration fails. -/
theorem exists_not_isCalibratedIM :
    ∃ (P_X : Fin 2 → Measure (Fin 2)) (P_Ω : Measure (Fin 2))
      (Θ : Fin 2 → Fin 2 → Set (Fin 2)) (S : PredictiveRandomSet (Fin 2) (Fin 2)),
      (∀ θ, IsProbabilityMeasure (P_X θ)) ∧ IsProbabilityMeasure P_Ω ∧
        ¬ IsCalibratedIM P_X P_Ω Θ S := by
  refine ⟨fun θ ↦ Measure.dirac θ, Measure.dirac 0, fun _ _ ↦ ∅, ⟨fun _ ↦ ∅, {∅, univ}⟩,
    fun _ ↦ inferInstance, inferInstance, fun h ↦ ?_⟩
  have hle := h.measureReal_belief_ge_le {1} (1 / 2) ⟨by norm_num, by norm_num⟩ 0 (by simp)
  have hbel1 : ∀ x : Fin 2, belief (Measure.dirac (0 : Fin 2))
      (fun (_ : Fin 2) (_ : Fin 2) ↦ (∅ : Set (Fin 2))) ⟨fun _ ↦ ∅, {∅, univ}⟩ {1} x = 1 :=
    fun _ ↦ by simp [belief_apply, aEvent_def]
  simp only [hbel1] at hle
  have hset : {x : Fin 2 | (1 : ℝ) - 1 / 2 ≤ 1} = univ :=
    eq_univ_of_forall fun _ ↦ by norm_num
  rw [hset] at hle
  norm_num at hle

/-- **Dual Plausibility Calibration**: if an Inferential Model is frequentist-calibrated
(`[IsCalibratedIM P_X P_Ω Θ S]`), then for every assertion $A$, every $\alpha \in (0, 1)$, and
every true parameter value $\theta \in A$, the sampling probability that
$\mathrm{pl}_X(A; \mathcal{S}) \le \alpha$ does not exceed $\alpha$. -/
theorem IsCalibratedIM.measureReal_plausibility_le {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param)
    (S : PredictiveRandomSet Ω Aux) [IsCalibratedIM P_X P_Ω Θ S]
    (A : Set Param) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {θ : Param} (hθ : θ ∈ A) :
    (P_X θ).real {x : Sample | plausibility P_Ω Θ S A x ≤ α} ≤ α := by
  have heq : {x : Sample | plausibility P_Ω Θ S A x ≤ α} =
      {x : Sample | 1 - α ≤ belief P_Ω Θ S Aᶜ x} := by
    ext x; simp only [mem_ofPred_eq, plausibility_def]; constructor <;> intro h <;> linarith
  rw [heq]
  exact IsCalibratedIM.measureReal_belief_ge_le (P_X := P_X) Aᶜ α hα θ (not_not_intro hθ)

/-- **Frequentist Coverage of the Plausibility Region**: for any calibrated Inferential Model,
$\alpha \in (0, 1)$, and parameter $\theta$ under a probability sampling measure $P_X(\theta)$,
if the coverage event $\{x \mid \theta \in \Pi_x(\alpha)\}$ is measurable, its sampling probability
is at least $1 - \alpha$. -/
theorem IsCalibratedIM.measureReal_mem_plausibilityRegion_ge {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param)
    (S : PredictiveRandomSet Ω Aux) [IsCalibratedIM P_X P_Ω Θ S]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (θ : Param) [IsProbabilityMeasure (P_X θ)]
    (hm : MeasurableSet {x : Sample | θ ∈ plausibilityRegion P_Ω Θ S α x}) :
    1 - α ≤ (P_X θ).real {x : Sample | θ ∈ plausibilityRegion P_Ω Θ S α x} := by
  have hcompl : {x : Sample | plausibility P_Ω Θ S {θ} x ≤ α} =
      {x : Sample | θ ∈ plausibilityRegion P_Ω Θ S α x}ᶜ := by
    ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_plausibilityRegion_iff, not_lt]
  have hle := IsCalibratedIM.measureReal_plausibility_le P_X P_Ω Θ S {θ} hα (mem_singleton θ)
  rw [hcompl, probReal_compl_eq_one_sub hm] at hle
  linarith

/-- **Confidence-Region Duality**: when every sampling measure $P_X(\theta)$ is a probability
measure and the coverage events $\{x \mid \theta \in \Pi_x(\alpha)\}$ are measurable, the singleton
plausibility region $x \mapsto \Pi_x(\alpha)$ of a calibrated Inferential Model is a
$(1 - \alpha)$-confidence region on `univ`. -/
theorem IsCalibratedIM.isConfidenceRegion_plausibilityRegion {Ω Sample Param Aux : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {P_Ω : Measure Ω} {Θ : Sample → Aux → Set Param}
    {S : PredictiveRandomSet Ω Aux} [IsCalibratedIM P_X P_Ω Θ S]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hP : ∀ θ, IsProbabilityMeasure (P_X θ))
    (hm : ∀ θ, MeasurableSet {x : Sample | θ ∈ plausibilityRegion P_Ω Θ S α x}) :
    IsConfidenceRegion P_X univ (fun x ↦ plausibilityRegion P_Ω Θ S α x) α := by
  rw [isConfidenceRegion_iff]
  refine ⟨fun _ ↦ subset_univ _, fun θ _ ↦ ?_⟩
  have := hP θ
  exact IsCalibratedIM.measureReal_mem_plausibilityRegion_ge P_X P_Ω Θ S hα θ (hm θ)

/-- **Simultaneous Post-Selection Projection Inclusion**: for any indexed family of parameter
projections $\mathrm{proj}_i : \mathrm{Param} \to \Psi_i$ and any (arbitrarily data-dependent)
model selector $\mathrm{sel} : \mathrm{Sample} \to \iota$, every sample $x$ satisfying
$\theta \in \Pi_x(\alpha)$ also satisfies
$\mathrm{proj}_{\mathrm{sel}(x)}(\theta) \in \mathrm{proj}_{\mathrm{sel}(x)}(\Pi_x(\alpha))$. -/
theorem mem_plausibilityRegion_subset_proj_image {Ω Sample Param Aux ι : Type*}
    [MeasurableSpace Ω] (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param)
    (S : PredictiveRandomSet Ω Aux) (α : ℝ) {Ψ : ι → Type*}
    (proj : ∀ i : ι, Param → Ψ i) (sel : Sample → ι) (θ : Param) :
    {x : Sample | θ ∈ plausibilityRegion P_Ω Θ S α x} ⊆
      {x : Sample | proj (sel x) θ ∈ proj (sel x) '' plausibilityRegion P_Ω Θ S α x} :=
  fun x hx ↦ mem_image_of_mem (proj (sel x)) hx

/-- **Post-Selection Projection Coverage Theorem**: for any calibrated Inferential Model, any
indexed family of target parameter projections $\mathrm{proj}_i : \mathrm{Param} \to \Psi_i$, and
any (arbitrarily data-dependent) model selector $\mathrm{sel} : \mathrm{Sample} \to \iota$, the
projected plausibility region $\mathrm{proj}_{\mathrm{sel}(X)}(\Pi_X(\alpha))$ covers
$\mathrm{proj}_{\mathrm{sel}(X)}(\theta)$ with sampling probability at least $1 - \alpha$. -/
theorem IsCalibratedIM.measureReal_proj_mem_image_plausibilityRegion_ge
    {Ω Sample Param Aux ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (P_Ω : Measure Ω) (Θ : Sample → Aux → Set Param)
    (S : PredictiveRandomSet Ω Aux) [IsCalibratedIM P_X P_Ω Θ S]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {Ψ : ι → Type*}
    (proj : ∀ i : ι, Param → Ψ i) (sel : Sample → ι) (θ : Param)
    [IsProbabilityMeasure (P_X θ)]
    (hm : MeasurableSet {x : Sample | θ ∈ plausibilityRegion P_Ω Θ S α x}) :
    1 - α ≤ (P_X θ).real
      {x : Sample | proj (sel x) θ ∈ proj (sel x) '' plausibilityRegion P_Ω Θ S α x} :=
  (IsCalibratedIM.measureReal_mem_plausibilityRegion_ge P_X P_Ω Θ S hα θ hm).trans
    (measureReal_mono (mem_plausibilityRegion_subset_proj_image P_Ω Θ S α proj sel θ))

end CalibrationAndPostSelectionCoverage

end ProbabilityTheory
