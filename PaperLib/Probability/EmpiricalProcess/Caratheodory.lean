module

public import PaperLib.Probability.EmpiricalProcess.Bracketing

import Mathlib.Analysis.Real.Cardinality

/-!
# Carathéodory Parametric Families and the Wald–Jennrich Uniform Strong Law

Reusable parametric empirical-process infrastructure extending
`PaperLib.Probability.EmpiricalProcess.Bracketing` beyond Lipschitz-in-parameter classes to
general Carathéodory integrands over compact pseudometric parameter sets (Wald 1949; Le Cam 1953;
Jennrich 1969, Theorem 2; van der Vaart 1998, Example 19.8; Shapiro–Dentcheva–Ruszczyński,
Theorem 7.48):

1. **Carathéodory Parametric Family Interface and Local Ball Oscillation Envelopes**:
   `ProbabilityTheory.IsCaratheodoryFamilyOn` (`P`-a.e. measurability in the sample variable and
   continuity on `U` in the parameter variable), closure properties, dominated integral continuity
   `ProbabilityTheory.IsCaratheodoryFamilyOn.continuousOn_integral`, and local open-ball infimum
   and supremum envelopes `ProbabilityTheory.caratheodoryInfBracket` and
   `ProbabilityTheory.caratheodorySupBracket`.
2. **Countable-Dense Measurability, Integrability, and Shrinking-Ball Vanishing**:
   separability reduction of `caratheodoryInfBracket` and `caratheodorySupBracket` over open metric
   balls on compact (or separable) subsets `U` to countable dense subsets, yielding
   `ProbabilityTheory.measurable_caratheodoryInfBracket`,
   `ProbabilityTheory.measurable_caratheodorySupBracket`,
   `ProbabilityTheory.aemeasurable_caratheodoryInfBracket`,
   `ProbabilityTheory.aemeasurable_caratheodorySupBracket`,
   `ProbabilityTheory.integrable_caratheodoryInfBracket`,
   `ProbabilityTheory.integrable_caratheodorySupBracket`, and dominated shrinking-ball $L^1(P)$
   oscillation vanishing
   `ProbabilityTheory.tendsto_integral_caratheodorySupBracket_sub_infBracket_zero`.
3. **Compact Carathéodory Bracketing, Glivenko–Cantelli, and Uniform Strong Law**:
   finite $L^1(P)$ bracketing numbers and measurable-endpoint bracketing covers on compact `U`
   (`ProbabilityTheory.bracketingNumber_image_lt_top_of_continuousOn_isCompact`,
   `ProbabilityTheory.exists_measurable_isBracketingCover_image_of_continuousOn_isCompact`),
   pairwise-independent and canonical product-space Glivenko–Cantelli theorems
   (`ProbabilityTheory.isGlivenkoCantelliAlong_image_of_continuousOn_isCompact`,
   `ProbabilityTheory.isGlivenkoCantelli_image_of_continuousOn_isCompact`), and the Wald–Jennrich
   almost-sure uniform strong law (`TendstoUniformlyOn` on `U`) for both `(n + 1)`-point `Fin`
   prefix averages and `N`-point `Finset.range` sample averages
   (`ProbabilityTheory.ae_tendstoUniformlyOn_fin_avg_of_continuousOn_isCompact`,
   `ProbabilityTheory.ae_tendstoUniformlyOn_range_avg_of_continuousOn_isCompact`).
4. **`[Nontrivial]` Separation and Continuity-Sharpness Witnesses**:
   an active non-Lipschitz $1/2$-Hölder Carathéodory family on `[0, 1]` satisfying finite
   $L^1(P)$ bracketing and Glivenko–Cantelli convergence while refuting any Lipschitz-in-parameter
   domination (`ProbabilityTheory.exists_nontrivial_nonLipschitz_caratheodory_glivenkoCantelli`),
   an explicit negative witness for `IsCaratheodoryFamilyOn`
   (`ProbabilityTheory.not_isCaratheodoryFamilyOn_singleton_indicator`), and a uniformly bounded
   measurable family indexed by compact `[0, 1]` that drops parameter continuity and fails both
   finite $L^1(P)$ bracketing and Glivenko–Cantelli under every atomless real probability law
   (`ProbabilityTheory.exists_discontinuous_isCompact_not_isGlivenkoCantelli`).

## Main declarations

- `ProbabilityTheory.IsCaratheodoryFamilyOn`,
  `ProbabilityTheory.IsCaratheodoryFamilyOn.continuousOn_integral`.
- `ProbabilityTheory.caratheodoryInfBracket`, `ProbabilityTheory.caratheodorySupBracket`.
- `ProbabilityTheory.measurable_caratheodoryInfBracket`,
  `ProbabilityTheory.measurable_caratheodorySupBracket`,
  `ProbabilityTheory.aemeasurable_caratheodoryInfBracket`,
  `ProbabilityTheory.aemeasurable_caratheodorySupBracket`,
  `ProbabilityTheory.integrable_caratheodoryInfBracket`,
  `ProbabilityTheory.integrable_caratheodorySupBracket`,
  `ProbabilityTheory.tendsto_integral_caratheodorySupBracket_sub_infBracket_zero`.
- `ProbabilityTheory.bracketingNumber_image_lt_top_of_continuousOn_isCompact`,
  `ProbabilityTheory.exists_measurable_isBracketingCover_image_of_continuousOn_isCompact`.
- `ProbabilityTheory.isGlivenkoCantelliAlong_image_of_continuousOn_isCompact`,
  `ProbabilityTheory.isGlivenkoCantelli_image_of_continuousOn_isCompact`,
  `ProbabilityTheory.ae_tendstoUniformlyOn_fin_avg_of_continuousOn_isCompact`,
  `ProbabilityTheory.ae_tendstoUniformlyOn_range_avg_of_continuousOn_isCompact`.
- `ProbabilityTheory.exists_nontrivial_nonLipschitz_caratheodory_glivenkoCantelli`,
  `ProbabilityTheory.not_isCaratheodoryFamilyOn_singleton_indicator`,
  `ProbabilityTheory.exists_discontinuous_isCompact_not_isGlivenkoCantelli`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Carathéodory Parametric Family Interface -/

section CaratheodoryFamily

variable {Θ α : Type*} [TopologicalSpace Θ] [MeasurableSpace α]

/-- A parametric family `F : Θ → α → ℝ` is a Carathéodory family on `U : Set Θ` with respect to a
measure `P : Measure α` if `a ↦ F u a` is `P`-almost everywhere measurable for every `u ∈ U` and
`u ↦ F u a` is continuous on `U` for every `a : α`. -/
def IsCaratheodoryFamilyOn (P : Measure α) (U : Set Θ) (F : Θ → α → ℝ) : Prop :=
  (∀ u ∈ U, AEMeasurable (F u) P) ∧ ∀ a, ContinuousOn (fun u ↦ F u a) U

/-- Definitional expansion of `IsCaratheodoryFamilyOn`. -/
lemma isCaratheodoryFamilyOn_def (P : Measure α) (U : Set Θ) (F : Θ → α → ℝ) :
    IsCaratheodoryFamilyOn P U F =
      ((∀ u ∈ U, AEMeasurable (F u) P) ∧ ∀ a, ContinuousOn (fun u ↦ F u a) U) := rfl

@[simp, grind =]
theorem isCaratheodoryFamilyOn_iff {P : Measure α} {U : Set Θ} {F : Θ → α → ℝ} :
    IsCaratheodoryFamilyOn P U F ↔
      (∀ u ∈ U, AEMeasurable (F u) P) ∧ ∀ a, ContinuousOn (fun u ↦ F u a) U := Iff.rfl

/-- Sample `P`-almost-everywhere measurability at a parameter `u ∈ U`. -/
theorem IsCaratheodoryFamilyOn.aemeasurable {P : Measure α} {U : Set Θ} {F : Θ → α → ℝ}
    (h : IsCaratheodoryFamilyOn P U F) {u : Θ} (hu : u ∈ U) : AEMeasurable (F u) P :=
  h.1 u hu

/-- Parameter continuity on `U` at a fixed sample point `a : α`. -/
theorem IsCaratheodoryFamilyOn.continuousOn {P : Measure α} {U : Set Θ} {F : Θ → α → ℝ}
    (h : IsCaratheodoryFamilyOn P U F) (a : α) : ContinuousOn (fun u ↦ F u a) U :=
  h.2 a

/-- Every parametric family is vacuously Carathéodory on the empty parameter set `∅`. -/
theorem isCaratheodoryFamilyOn_empty (P : Measure α) (F : Θ → α → ℝ) :
    IsCaratheodoryFamilyOn P ∅ F := by
  simp

/-- Restriction of a Carathéodory family on `U` to a subset `V ⊆ U`. -/
theorem IsCaratheodoryFamilyOn.mono {P : Measure α} {U V : Set Θ} {F : Θ → α → ℝ}
    (h : IsCaratheodoryFamilyOn P U F) (hVU : V ⊆ U) : IsCaratheodoryFamilyOn P V F :=
  ⟨fun _ hu ↦ h.aemeasurable (hVU hu), fun a ↦ (h.continuousOn a).mono hVU⟩

/-- Any parameter-independent `P`-almost-everywhere measurable function forms a Carathéodory
family on `U`. -/
theorem isCaratheodoryFamilyOn_const_param {P : Measure α} (U : Set Θ) {f : α → ℝ}
    (hf : AEMeasurable f P) : IsCaratheodoryFamilyOn P U (fun _ a ↦ f a) :=
  ⟨fun _ _ ↦ hf, fun _ ↦ continuousOn_const⟩

/-- Pointwise sum of two Carathéodory families on `U`. -/
theorem IsCaratheodoryFamilyOn.add {P : Measure α} {U : Set Θ} {F G : Θ → α → ℝ}
    (hF : IsCaratheodoryFamilyOn P U F) (hG : IsCaratheodoryFamilyOn P U G) :
    IsCaratheodoryFamilyOn P U (fun u a ↦ F u a + G u a) :=
  ⟨fun _ hu ↦ (hF.aemeasurable hu).add (hG.aemeasurable hu),
    fun a ↦ (hF.continuousOn a).add (hG.continuousOn a)⟩

/-- Pointwise negation of a Carathéodory family on `U`. -/
theorem IsCaratheodoryFamilyOn.neg {P : Measure α} {U : Set Θ} {F : Θ → α → ℝ}
    (hF : IsCaratheodoryFamilyOn P U F) : IsCaratheodoryFamilyOn P U (fun u a ↦ -F u a) :=
  ⟨fun _ hu ↦ (hF.aemeasurable hu).neg, fun a ↦ (hF.continuousOn a).neg⟩

/-- Pointwise difference of two Carathéodory families on `U`. -/
theorem IsCaratheodoryFamilyOn.sub {P : Measure α} {U : Set Θ} {F G : Θ → α → ℝ}
    (hF : IsCaratheodoryFamilyOn P U F) (hG : IsCaratheodoryFamilyOn P U G) :
    IsCaratheodoryFamilyOn P U (fun u a ↦ F u a - G u a) :=
  ⟨fun _ hu ↦ (hF.aemeasurable hu).sub (hG.aemeasurable hu),
    fun a ↦ (hF.continuousOn a).sub (hG.continuousOn a)⟩

/-- Scalar multiple of a Carathéodory family on `U`. -/
theorem IsCaratheodoryFamilyOn.const_mul {P : Measure α} {U : Set Θ} {F : Θ → α → ℝ}
    (hF : IsCaratheodoryFamilyOn P U F) (c : ℝ) :
    IsCaratheodoryFamilyOn P U (fun u a ↦ c * F u a) :=
  ⟨fun _ hu ↦ (hF.aemeasurable hu).const_mul c,
    fun a ↦ continuousOn_const.mul (hF.continuousOn a)⟩

/-- Pointwise product of two Carathéodory families on `U`. -/
theorem IsCaratheodoryFamilyOn.mul {P : Measure α} {U : Set Θ} {F G : Θ → α → ℝ}
    (hF : IsCaratheodoryFamilyOn P U F) (hG : IsCaratheodoryFamilyOn P U G) :
    IsCaratheodoryFamilyOn P U (fun u a ↦ F u a * G u a) :=
  ⟨fun _ hu ↦ (hF.aemeasurable hu).mul (hG.aemeasurable hu),
    fun a ↦ (hF.continuousOn a).mul (hG.continuousOn a)⟩

/-- Pointwise absolute value of a Carathéodory family on `U`. -/
theorem IsCaratheodoryFamilyOn.abs {P : Measure α} {U : Set Θ} {F : Θ → α → ℝ}
    (hF : IsCaratheodoryFamilyOn P U F) : IsCaratheodoryFamilyOn P U (fun u a ↦ |F u a|) :=
  ⟨fun _ hu ↦ continuous_abs.measurable.comp_aemeasurable (hF.aemeasurable hu),
    fun a ↦ (hF.continuousOn a).abs⟩

/-- Every member `F u` (`u ∈ U`) of a Carathéodory family dominated `P`-almost everywhere by an
integrable envelope `g` is `P`-integrable. -/
theorem IsCaratheodoryFamilyOn.integrable {P : Measure α} {U : Set Θ} {F : Θ → α → ℝ} {g : α → ℝ}
    (hF : IsCaratheodoryFamilyOn P U F) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ᵐ a ∂P, |F u a| ≤ g a) {u : Θ} (hu : u ∈ U) :
    Integrable (F u) P :=
  hg.mono' (hF.aemeasurable hu).aestronglyMeasurable <| by
    filter_upwards [hdom u hu] with a ha
    rwa [Real.norm_eq_abs]

/-- On a first-countable parameter space `Θ`, under an integrable `P`-almost-everywhere dominating
envelope `g`, the population expectation `u ↦ ∫ a, F u a ∂P` of a Carathéodory family on `U` is
continuous on `U`. -/
theorem IsCaratheodoryFamilyOn.continuousOn_integral [FirstCountableTopology Θ] {P : Measure α}
    {U : Set Θ} {F : Θ → α → ℝ} {g : α → ℝ} (hF : IsCaratheodoryFamilyOn P U F)
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ᵐ a ∂P, |F u a| ≤ g a) :
    ContinuousOn (fun u ↦ ∫ a, F u a ∂P) U :=
  MeasureTheory.continuousOn_of_dominated
    (fun _ hu ↦ (hF.aemeasurable hu).aestronglyMeasurable)
    (fun u hu ↦ by filter_upwards [hdom u hu] with a ha; rwa [Real.norm_eq_abs])
    hg (Eventually.of_forall hF.continuousOn)

end CaratheodoryFamily

/-! ### 2. Local Ball Oscillation Envelopes, Measurability, and Shrinking-Ball Vanishing -/

section LocalBallEnvelopes

variable {Θ α : Type*} [PseudoMetricSpace Θ]

/-- Local open-ball lower oscillation envelope
$\underline{F}_{U, u_0, r}(a) := \inf \{F(u, a) : u \in U \cap B(u_0, r)\}$ of a parametric family
`F : Θ → α → ℝ` on `U ∩ Metric.ball u₀ r`. -/
def caratheodoryInfBracket (U : Set Θ) (F : Θ → α → ℝ) (u₀ : Θ) (r : ℝ) (a : α) : ℝ :=
  sInf ((fun u ↦ F u a) '' (U ∩ Metric.ball u₀ r))

/-- Local open-ball upper oscillation envelope
$\overline{F}_{U, u_0, r}(a) := \sup \{F(u, a) : u \in U \cap B(u_0, r)\}$ of a parametric family
`F : Θ → α → ℝ` on `U ∩ Metric.ball u₀ r`. -/
def caratheodorySupBracket (U : Set Θ) (F : Θ → α → ℝ) (u₀ : Θ) (r : ℝ) (a : α) : ℝ :=
  sSup ((fun u ↦ F u a) '' (U ∩ Metric.ball u₀ r))

/-- Definitional expansion of `caratheodoryInfBracket`. -/
lemma caratheodoryInfBracket_def (U : Set Θ) (F : Θ → α → ℝ) (u₀ : Θ) (r : ℝ) (a : α) :
    caratheodoryInfBracket U F u₀ r a = sInf ((fun u ↦ F u a) '' (U ∩ Metric.ball u₀ r)) := rfl

/-- Definitional expansion of `caratheodorySupBracket`. -/
lemma caratheodorySupBracket_def (U : Set Θ) (F : Θ → α → ℝ) (u₀ : Θ) (r : ℝ) (a : α) :
    caratheodorySupBracket U F u₀ r a = sSup ((fun u ↦ F u a) '' (U ∩ Metric.ball u₀ r)) := rfl

/-- Indexed-infimum representation of `caratheodoryInfBracket` over the subtype
`↥(U ∩ Metric.ball u₀ r)`. -/
theorem caratheodoryInfBracket_eq_ciInf (U : Set Θ) (F : Θ → α → ℝ) (u₀ : Θ) (r : ℝ) (a : α) :
    caratheodoryInfBracket U F u₀ r a = ⨅ u : ↥(U ∩ Metric.ball u₀ r), F u.val a :=
  sInf_image'

/-- Indexed-supremum representation of `caratheodorySupBracket` over the subtype
`↥(U ∩ Metric.ball u₀ r)`. -/
theorem caratheodorySupBracket_eq_ciSup (U : Set Θ) (F : Θ → α → ℝ) (u₀ : Θ) (r : ℝ) (a : α) :
    caratheodorySupBracket U F u₀ r a = ⨆ u : ↥(U ∩ Metric.ball u₀ r), F u.val a :=
  sSup_image'

@[simp, grind =]
theorem caratheodoryInfBracket_empty (F : Θ → α → ℝ) (u₀ : Θ) (r : ℝ) (a : α) :
    caratheodoryInfBracket ∅ F u₀ r a = 0 := by
  simp [caratheodoryInfBracket_def]

@[simp, grind =]
theorem caratheodorySupBracket_empty (F : Θ → α → ℝ) (u₀ : Θ) (r : ℝ) (a : α) :
    caratheodorySupBracket ∅ F u₀ r a = 0 := by
  simp [caratheodorySupBracket_def]

@[simp]
theorem caratheodoryInfBracket_of_nonpos (U : Set Θ) (F : Θ → α → ℝ) (u₀ : Θ) {r : ℝ}
    (hr : r ≤ 0) (a : α) : caratheodoryInfBracket U F u₀ r a = 0 := by
  simp [caratheodoryInfBracket_def, Metric.ball_eq_empty.mpr hr]

@[simp]
theorem caratheodorySupBracket_of_nonpos (U : Set Θ) (F : Θ → α → ℝ) (u₀ : Θ) {r : ℝ}
    (hr : r ≤ 0) (a : α) : caratheodorySupBracket U F u₀ r a = 0 := by
  simp [caratheodorySupBracket_def, Metric.ball_eq_empty.mpr hr]

private lemma bddBelow_image_inter_ball_of_abs_le {U : Set Θ} {F : Θ → α → ℝ} {c : ℝ} {a : α}
    (hdom : ∀ u ∈ U, |F u a| ≤ c) (u₀ : Θ) (r : ℝ) :
    BddBelow ((fun u ↦ F u a) '' (U ∩ Metric.ball u₀ r)) :=
  ⟨-c, forall_mem_image.mpr fun u hu ↦ (neg_le_of_abs_le (hdom u hu.1))⟩

private lemma bddAbove_image_inter_ball_of_abs_le {U : Set Θ} {F : Θ → α → ℝ} {c : ℝ} {a : α}
    (hdom : ∀ u ∈ U, |F u a| ≤ c) (u₀ : Θ) (r : ℝ) :
    BddAbove ((fun u ↦ F u a) '' (U ∩ Metric.ball u₀ r)) :=
  ⟨c, forall_mem_image.mpr fun u hu ↦ (le_of_abs_le (hdom u hu.1))⟩

/-- Pointwise lower-bracket inequality `caratheodoryInfBracket U F u₀ r a ≤ F u a` for every
`u ∈ U ∩ Metric.ball u₀ r` under boundedness on `U`. -/
theorem caratheodoryInfBracket_le_of_mem {U : Set Θ} {F : Θ → α → ℝ} {c : ℝ} {u₀ u : Θ} {r : ℝ}
    {a : α} (hdom : ∀ v ∈ U, |F v a| ≤ c) (hu : u ∈ U ∩ Metric.ball u₀ r) :
    caratheodoryInfBracket U F u₀ r a ≤ F u a :=
  csInf_le (bddBelow_image_inter_ball_of_abs_le hdom u₀ r) (mem_image_of_mem _ hu)

/-- Pointwise upper-bracket inequality `F u a ≤ caratheodorySupBracket U F u₀ r a` for every
`u ∈ U ∩ Metric.ball u₀ r` under boundedness on `U`. -/
theorem le_caratheodorySupBracket_of_mem {U : Set Θ} {F : Θ → α → ℝ} {c : ℝ} {u₀ u : Θ} {r : ℝ}
    {a : α} (hdom : ∀ v ∈ U, |F v a| ≤ c) (hu : u ∈ U ∩ Metric.ball u₀ r) :
    F u a ≤ caratheodorySupBracket U F u₀ r a :=
  le_csSup (bddAbove_image_inter_ball_of_abs_le hdom u₀ r) (mem_image_of_mem _ hu)

/-- Under a pointwise envelope `∀ u ∈ U, ∀ a, |F u a| ≤ g a`, every `F u` with
`u ∈ U ∩ Metric.ball u₀ r` lies in `functionBracket (caratheodoryInfBracket U F u₀ r)
(caratheodorySupBracket U F u₀ r)`. -/
theorem mem_functionBracket_caratheodoryBracket {U : Set Θ} {F : Θ → α → ℝ} {g : α → ℝ}
    {u₀ u : Θ} {r : ℝ} (hdom : ∀ v ∈ U, ∀ a, |F v a| ≤ g a) (hu : u ∈ U ∩ Metric.ball u₀ r) :
    F u ∈ functionBracket (caratheodoryInfBracket U F u₀ r) (caratheodorySupBracket U F u₀ r) :=
  mem_functionBracket_iff.mpr fun a ↦
    ⟨caratheodoryInfBracket_le_of_mem (fun v hv ↦ hdom v hv a) hu,
      le_caratheodorySupBracket_of_mem (fun v hv ↦ hdom v hv a) hu⟩

/-- Pointwise ordering `caratheodoryInfBracket U F u₀ r a ≤ caratheodorySupBracket U F u₀ r a`
under boundedness on `U` (valid for all `u₀ : Θ` and `r : ℝ`, including empty intersections). -/
theorem caratheodoryInfBracket_le_caratheodorySupBracket {U : Set Θ} {F : Θ → α → ℝ} {c : ℝ}
    {a : α} (hdom : ∀ u ∈ U, |F u a| ≤ c) (u₀ : Θ) (r : ℝ) :
    caratheodoryInfBracket U F u₀ r a ≤ caratheodorySupBracket U F u₀ r a := by
  rcases (U ∩ Metric.ball u₀ r).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
  · simp [caratheodoryInfBracket_def, caratheodorySupBracket_def, hemp]
  · exact (caratheodoryInfBracket_le_of_mem hdom hu).trans
      (le_caratheodorySupBracket_of_mem hdom hu)

/-- Envelope bound `|caratheodoryInfBracket U F u₀ r a| ≤ c` whenever `u₀ ∈ U`, `0 < r`, and
`∀ u ∈ U, |F u a| ≤ c`. -/
theorem abs_caratheodoryInfBracket_le {U : Set Θ} {F : Θ → α → ℝ} {c : ℝ} {u₀ : Θ} {r : ℝ} {a : α}
    (hu₀ : u₀ ∈ U) (hr : 0 < r) (hdom : ∀ u ∈ U, |F u a| ≤ c) :
    |caratheodoryInfBracket U F u₀ r a| ≤ c := by
  have hmem : u₀ ∈ U ∩ Metric.ball u₀ r := ⟨hu₀, Metric.mem_ball_self hr⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_csInf ⟨F u₀ a, mem_image_of_mem _ hmem⟩ <|
      forall_mem_image.mpr fun u hu ↦ neg_le_of_abs_le (hdom u hu.1)
  · exact (caratheodoryInfBracket_le_of_mem hdom hmem).trans (le_of_abs_le (hdom u₀ hu₀))

/-- Envelope bound `|caratheodorySupBracket U F u₀ r a| ≤ c` whenever `u₀ ∈ U`, `0 < r`, and
`∀ u ∈ U, |F u a| ≤ c`. -/
theorem abs_caratheodorySupBracket_le {U : Set Θ} {F : Θ → α → ℝ} {c : ℝ} {u₀ : Θ} {r : ℝ} {a : α}
    (hu₀ : u₀ ∈ U) (hr : 0 < r) (hdom : ∀ u ∈ U, |F u a| ≤ c) :
    |caratheodorySupBracket U F u₀ r a| ≤ c := by
  have hmem : u₀ ∈ U ∩ Metric.ball u₀ r := ⟨hu₀, Metric.mem_ball_self hr⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact (neg_le_of_abs_le (hdom u₀ hu₀)).trans (le_caratheodorySupBracket_of_mem hdom hmem)
  · exact csSup_le ⟨F u₀ a, mem_image_of_mem _ hmem⟩ <|
      forall_mem_image.mpr fun u hu ↦ le_of_abs_le (hdom u hu.1)

/-- Antitonicity of `caratheodoryInfBracket` in the ball radius for `0 < r₁ ≤ r₂` at `u₀ ∈ U`. -/
theorem caratheodoryInfBracket_anti_radius {U : Set Θ} {F : Θ → α → ℝ} {c : ℝ} {u₀ : Θ}
    {r₁ r₂ : ℝ} {a : α} (hu₀ : u₀ ∈ U) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hdom : ∀ u ∈ U, |F u a| ≤ c) :
    caratheodoryInfBracket U F u₀ r₂ a ≤ caratheodoryInfBracket U F u₀ r₁ a :=
  csInf_le_csInf (bddBelow_image_inter_ball_of_abs_le hdom u₀ r₂)
    ⟨F u₀ a, mem_image_of_mem _ ⟨hu₀, Metric.mem_ball_self hr₁⟩⟩
    (image_mono (inter_subset_inter_right U (Metric.ball_subset_ball hr)))

/-- Monotonicity of `caratheodorySupBracket` in the ball radius for `0 < r₁ ≤ r₂` at `u₀ ∈ U`. -/
theorem caratheodorySupBracket_mono_radius {U : Set Θ} {F : Θ → α → ℝ} {c : ℝ} {u₀ : Θ}
    {r₁ r₂ : ℝ} {a : α} (hu₀ : u₀ ∈ U) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hdom : ∀ u ∈ U, |F u a| ≤ c) :
    caratheodorySupBracket U F u₀ r₁ a ≤ caratheodorySupBracket U F u₀ r₂ a :=
  csSup_le_csSup (bddAbove_image_inter_ball_of_abs_le hdom u₀ r₂)
    ⟨F u₀ a, mem_image_of_mem _ ⟨hu₀, Metric.mem_ball_self hr₁⟩⟩
    (image_mono (inter_subset_inter_right U (Metric.ball_subset_ball hr)))

/-- On a separable parameter set `U`, `U ∩ Metric.ball u₀ r` admits a countable subset `D` on
which every parameter-continuous observable `F · a` achieves the exact same `sInf` and `sSup` as
on the full uncountable intersection `U ∩ Metric.ball u₀ r`. -/
private lemma exists_countable_subset_caratheodoryBracket_eq {U : Set Θ}
    (hsep : TopologicalSpace.IsSeparable U) (F : Θ → α → ℝ)
    (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U) (u₀ : Θ) (r : ℝ) :
    ∃ D : Set Θ, D.Countable ∧ D ⊆ U ∩ Metric.ball u₀ r ∧
      (∀ a, caratheodoryInfBracket U F u₀ r a = sInf ((fun u ↦ F u a) '' D)) ∧
      (∀ a, caratheodorySupBracket U F u₀ r a = sSup ((fun u ↦ F u a) '' D)) := by
  have hsep_sub : TopologicalSpace.SeparableSpace ↥U := hsep.separableSpace
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense ↥U
  let V : Set ↥U := Subtype.val ⁻¹' Metric.ball u₀ r
  have hVo : IsOpen V := Metric.isOpen_ball.preimage continuous_subtypeVal
  have hV_sub_cl : V ⊆ closure (V ∩ D₀) := by
    simpa [hD₀_dense.closure_eq] using hVo.inter_closure (t := D₀)
  let D : Set Θ := Subtype.val '' (V ∩ D₀)
  have hD_count : D.Countable := (hD₀_count.mono inter_subset_right).image Subtype.val
  have hD_sub : D ⊆ U ∩ Metric.ball u₀ r := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.property, hx.1⟩
  have hV_im : Subtype.val '' V = U ∩ Metric.ball u₀ r := by
    ext u
    simp [V, and_comm]
  refine ⟨D, hD_count, hD_sub, fun a ↦ ?_, fun a ↦ ?_⟩
  · let φ : ↥U → ℝ := U.domRestrict (fun u ↦ F u a)
    have hφ_cont : Continuous φ := continuousOn_iff_continuous_domRestrict.mp (hcont a)
    have himV : (fun u ↦ F u a) '' (U ∩ Metric.ball u₀ r) = φ '' V := by
      rw [← hV_im, image_image]; rfl
    have himD : (fun u ↦ F u a) '' D = φ '' (V ∩ D₀) := by
      dsimp [D]; rw [image_image]; rfl
    rw [caratheodoryInfBracket_def, himV, himD]
    rcases V.eq_empty_or_nonempty with hVemp | hVne
    · simp [hVemp]
    · have hVD_ne : (V ∩ D₀).Nonempty := closure_nonempty_iff.mp (hVne.mono hV_sub_cl)
      by_cases hbdd : BddBelow (φ '' (V ∩ D₀))
      · let m : ℝ := sInf (φ '' (V ∩ D₀))
        have hsub_cl : closure (V ∩ D₀) ⊆ φ ⁻¹' Ici m :=
          closure_minimal
            (fun y hy ↦ csInf_le hbdd (mem_image_of_mem φ hy))
            (isClosed_Ici.preimage hφ_cont)
        have hle_V : ∀ x ∈ V, m ≤ φ x := fun x hx ↦ hsub_cl (hV_sub_cl hx)
        have hbddV : BddBelow (φ '' V) := ⟨m, forall_mem_image.mpr hle_V⟩
        exact le_antisymm
          (csInf_le_csInf hbddV (hVD_ne.image φ) (image_mono inter_subset_left))
          (le_csInf (hVne.image φ) (forall_mem_image.mpr hle_V))
      · have hnbddV : ¬ BddBelow (φ '' V) :=
          fun h ↦ hbdd (h.mono (image_mono inter_subset_left))
        rw [csInf_of_not_bddBelow hnbddV, csInf_of_not_bddBelow hbdd]
  · let φ : ↥U → ℝ := U.domRestrict (fun u ↦ F u a)
    have hφ_cont : Continuous φ := continuousOn_iff_continuous_domRestrict.mp (hcont a)
    have himV : (fun u ↦ F u a) '' (U ∩ Metric.ball u₀ r) = φ '' V := by
      rw [← hV_im, image_image]; rfl
    have himD : (fun u ↦ F u a) '' D = φ '' (V ∩ D₀) := by
      dsimp [D]; rw [image_image]; rfl
    rw [caratheodorySupBracket_def, himV, himD]
    rcases V.eq_empty_or_nonempty with hVemp | hVne
    · simp [hVemp]
    · have hVD_ne : (V ∩ D₀).Nonempty := closure_nonempty_iff.mp (hVne.mono hV_sub_cl)
      by_cases hbdd : BddAbove (φ '' (V ∩ D₀))
      · let M : ℝ := sSup (φ '' (V ∩ D₀))
        have hsub_cl : closure (V ∩ D₀) ⊆ φ ⁻¹' Iic M :=
          closure_minimal
            (fun y hy ↦ le_csSup hbdd (mem_image_of_mem φ hy))
            (isClosed_Iic.preimage hφ_cont)
        have hle_V : ∀ x ∈ V, φ x ≤ M := fun x hx ↦ hsub_cl (hV_sub_cl hx)
        have hbddV : BddAbove (φ '' V) := ⟨M, forall_mem_image.mpr hle_V⟩
        exact le_antisymm
          (csSup_le (hVne.image φ) (forall_mem_image.mpr hle_V))
          (csSup_le_csSup hbddV (hVD_ne.image φ) (image_mono inter_subset_left))
      · have hnbddV : ¬ BddAbove (φ '' V) :=
          fun h ↦ hbdd (h.mono (image_mono inter_subset_left))
        rw [csSup_of_not_bddAbove hnbddV, csSup_of_not_bddAbove hbdd]

/-- Pointwise shrinking-ball oscillation vanishing: at every `u₀ ∈ U` and `a : α` where
`u ↦ F u a` is continuous on `U`, the local oscillation gap over `U ∩ Metric.ball u₀ (k + 1)⁻¹`
converges to `0` as `k → ∞`. -/
theorem tendsto_caratheodorySupBracket_sub_infBracket_zero {U : Set Θ} {F : Θ → α → ℝ} {u₀ : Θ}
    (hu₀ : u₀ ∈ U) {a : α} (hcont : ContinuousOn (fun u ↦ F u a) U) :
    Tendsto (fun k : ℕ ↦
        caratheodorySupBracket U F u₀ ((k : ℝ) + 1)⁻¹ a -
          caratheodoryInfBracket U F u₀ ((k : ℝ) + 1)⁻¹ a)
      atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun η hη ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont u₀ hu₀) 1 zero_lt_one
    obtain ⟨K, hK⟩ := exists_nat_gt δ⁻¹
    filter_upwards [eventually_ge_atTop K] with k hk
    have hr_pos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hr_lt : ((k : ℝ) + 1)⁻¹ < δ :=
      (inv_lt_comm₀ hδ_pos (by positivity)).mp (hK.trans (by exact_mod_cast Nat.lt_succ_of_le hk))
    have hmem : u₀ ∈ U ∩ Metric.ball u₀ ((k : ℝ) + 1)⁻¹ := ⟨hu₀, Metric.mem_ball_self hr_pos⟩
    have hbdd_lo : BddBelow ((fun u ↦ F u a) '' (U ∩ Metric.ball u₀ ((k : ℝ) + 1)⁻¹)) :=
      ⟨F u₀ a - 1, forall_mem_image.mpr fun u hu ↦ by
        have hlt := hδ hu.1 (hu.2.trans hr_lt)
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).1]⟩
    have hbdd_hi : BddAbove ((fun u ↦ F u a) '' (U ∩ Metric.ball u₀ ((k : ℝ) + 1)⁻¹)) :=
      ⟨F u₀ a + 1, forall_mem_image.mpr fun u hu ↦ by
        have hlt := hδ hu.1 (hu.2.trans hr_lt)
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).2]⟩
    have hle : caratheodoryInfBracket U F u₀ ((k : ℝ) + 1)⁻¹ a ≤
        caratheodorySupBracket U F u₀ ((k : ℝ) + 1)⁻¹ a :=
      (csInf_le hbdd_lo (mem_image_of_mem _ hmem)).trans
        (le_csSup hbdd_hi (mem_image_of_mem _ hmem))
    linarith
  · obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont u₀ hu₀) (η / 3) (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_gt δ⁻¹
    filter_upwards [eventually_ge_atTop K] with k hk
    have hr_pos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hr_lt : ((k : ℝ) + 1)⁻¹ < δ :=
      (inv_lt_comm₀ hδ_pos (by positivity)).mp (hK.trans (by exact_mod_cast Nat.lt_succ_of_le hk))
    have hne : ((fun u ↦ F u a) '' (U ∩ Metric.ball u₀ ((k : ℝ) + 1)⁻¹)).Nonempty :=
      ⟨F u₀ a, mem_image_of_mem _ ⟨hu₀, Metric.mem_ball_self hr_pos⟩⟩
    have hsup_le : caratheodorySupBracket U F u₀ ((k : ℝ) + 1)⁻¹ a ≤ F u₀ a + η / 3 :=
      csSup_le hne <| forall_mem_image.mpr fun u hu ↦ by
        have hlt := hδ hu.1 (hu.2.trans hr_lt)
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).2]
    have hinf_ge : F u₀ a - η / 3 ≤ caratheodoryInfBracket U F u₀ ((k : ℝ) + 1)⁻¹ a :=
      le_csInf hne <| forall_mem_image.mpr fun u hu ↦ by
        have hlt := hδ hu.1 (hu.2.trans hr_lt)
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).1]
    linarith

section Measurability

variable [MeasurableSpace α]

/-- On a compact pseudometric parameter set `U`, `caratheodoryInfBracket U F u₀ r` is Borel
measurable whenever each `F u` (`u ∈ U`) is measurable and `u ↦ F u a` is continuous on `U` for
every `a : α`. -/
theorem measurable_caratheodoryInfBracket {U : Set Θ} (hU : IsCompact U) {F : Θ → α → ℝ}
    (hmeas : ∀ u ∈ U, Measurable (F u)) (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U)
    (u₀ : Θ) (r : ℝ) :
    Measurable (caratheodoryInfBracket U F u₀ r) := by
  obtain ⟨D, hD_count, hD_sub, hinf, _⟩ :=
    exists_countable_subset_caratheodoryBracket_eq hU.totallyBounded.isSeparable F hcont u₀ r
  have heq : caratheodoryInfBracket U F u₀ r = fun a ↦ sInf ((fun u ↦ F u a) '' D) :=
    funext hinf
  rw [heq]
  exact Measurable.sInf hD_count fun u hu ↦ hmeas u (hD_sub hu).1

/-- On a compact pseudometric parameter set `U`, `caratheodorySupBracket U F u₀ r` is Borel
measurable whenever each `F u` (`u ∈ U`) is measurable and `u ↦ F u a` is continuous on `U` for
every `a : α`. -/
theorem measurable_caratheodorySupBracket {U : Set Θ} (hU : IsCompact U) {F : Θ → α → ℝ}
    (hmeas : ∀ u ∈ U, Measurable (F u)) (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U)
    (u₀ : Θ) (r : ℝ) :
    Measurable (caratheodorySupBracket U F u₀ r) := by
  obtain ⟨D, hD_count, hD_sub, _, hsup⟩ :=
    exists_countable_subset_caratheodoryBracket_eq hU.totallyBounded.isSeparable F hcont u₀ r
  have heq : caratheodorySupBracket U F u₀ r = fun a ↦ sSup ((fun u ↦ F u a) '' D) :=
    funext hsup
  rw [heq]
  exact Measurable.sSup hD_count fun u hu ↦ hmeas u (hD_sub hu).1

/-- On a compact pseudometric parameter set `U`, `caratheodoryInfBracket U F u₀ r` is
`P`-almost-everywhere measurable whenever each `F u` (`u ∈ U`) is `P`-almost-everywhere measurable
and `u ↦ F u a` is continuous on `U` for every `a : α`. -/
theorem aemeasurable_caratheodoryInfBracket {P : Measure α} {U : Set Θ} (hU : IsCompact U)
    {F : Θ → α → ℝ} (hmeas : ∀ u ∈ U, AEMeasurable (F u) P)
    (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U) (u₀ : Θ) (r : ℝ) :
    AEMeasurable (caratheodoryInfBracket U F u₀ r) P := by
  obtain ⟨D, hD_count, hD_sub, hinf, _⟩ :=
    exists_countable_subset_caratheodoryBracket_eq hU.totallyBounded.isSeparable F hcont u₀ r
  have : Countable ↥D := hD_count.to_subtype
  have heq : caratheodoryInfBracket U F u₀ r = fun a ↦ ⨅ d : ↥D, F d.val a := by
    ext a
    rw [hinf a, sInf_image']
  rw [heq]
  exact AEMeasurable.iInf fun d : ↥D ↦ hmeas d.val (hD_sub d.property).1

/-- On a compact pseudometric parameter set `U`, `caratheodorySupBracket U F u₀ r` is
`P`-almost-everywhere measurable whenever each `F u` (`u ∈ U`) is `P`-almost-everywhere measurable
and `u ↦ F u a` is continuous on `U` for every `a : α`. -/
theorem aemeasurable_caratheodorySupBracket {P : Measure α} {U : Set Θ} (hU : IsCompact U)
    {F : Θ → α → ℝ} (hmeas : ∀ u ∈ U, AEMeasurable (F u) P)
    (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U) (u₀ : Θ) (r : ℝ) :
    AEMeasurable (caratheodorySupBracket U F u₀ r) P := by
  obtain ⟨D, hD_count, hD_sub, _, hsup⟩ :=
    exists_countable_subset_caratheodoryBracket_eq hU.totallyBounded.isSeparable F hcont u₀ r
  have : Countable ↥D := hD_count.to_subtype
  have heq : caratheodorySupBracket U F u₀ r = fun a ↦ ⨆ d : ↥D, F d.val a := by
    ext a
    rw [hsup a, sSup_image']
  rw [heq]
  exact AEMeasurable.iSup fun d : ↥D ↦ hmeas d.val (hD_sub d.property).1

/-- Integrability of `caratheodoryInfBracket U F u₀ r` on compact `U` at `u₀ ∈ U` and `0 < r` under
an integrable dominating envelope `∀ u ∈ U, ∀ a, |F u a| ≤ g a`. -/
theorem integrable_caratheodoryInfBracket {P : Measure α} {U : Set Θ} (hU : IsCompact U)
    {F : Θ → α → ℝ} {g : α → ℝ} (hmeas : ∀ u ∈ U, AEMeasurable (F u) P)
    (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) {u₀ : Θ} (hu₀ : u₀ ∈ U) {r : ℝ} (hr : 0 < r) :
    Integrable (caratheodoryInfBracket U F u₀ r) P :=
  hg.mono' (aemeasurable_caratheodoryInfBracket hU hmeas hcont u₀ r).aestronglyMeasurable <|
    Eventually.of_forall fun a ↦ by
      rw [Real.norm_eq_abs]
      exact abs_caratheodoryInfBracket_le hu₀ hr (fun u hu ↦ hdom u hu a)

/-- Integrability of `caratheodorySupBracket U F u₀ r` on compact `U` at `u₀ ∈ U` and `0 < r` under
an integrable dominating envelope `∀ u ∈ U, ∀ a, |F u a| ≤ g a`. -/
theorem integrable_caratheodorySupBracket {P : Measure α} {U : Set Θ} (hU : IsCompact U)
    {F : Θ → α → ℝ} {g : α → ℝ} (hmeas : ∀ u ∈ U, AEMeasurable (F u) P)
    (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) {u₀ : Θ} (hu₀ : u₀ ∈ U) {r : ℝ} (hr : 0 < r) :
    Integrable (caratheodorySupBracket U F u₀ r) P :=
  hg.mono' (aemeasurable_caratheodorySupBracket hU hmeas hcont u₀ r).aestronglyMeasurable <|
    Eventually.of_forall fun a ↦ by
      rw [Real.norm_eq_abs]
      exact abs_caratheodorySupBracket_le hu₀ hr (fun u hu ↦ hdom u hu a)

/-- Dominated shrinking-ball $L^1(P)$ oscillation vanishing: on a compact pseudometric parameter
set `U`, for every center `u₀ ∈ U`, the expected oscillation width
`∫ a, (caratheodorySupBracket U F u₀ (k + 1)⁻¹ a - caratheodoryInfBracket U F u₀ (k + 1)⁻¹ a) ∂P`
converges to `0` as `k → ∞`. -/
theorem tendsto_integral_caratheodorySupBracket_sub_infBracket_zero {P : Measure α} {U : Set Θ}
    (hU : IsCompact U) {F : Θ → α → ℝ} {g : α → ℝ} (hmeas : ∀ u ∈ U, AEMeasurable (F u) P)
    (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) {u₀ : Θ} (hu₀ : u₀ ∈ U) :
    Tendsto (fun k : ℕ ↦ ∫ a,
        (caratheodorySupBracket U F u₀ ((k : ℝ) + 1)⁻¹ a -
          caratheodoryInfBracket U F u₀ ((k : ℝ) + 1)⁻¹ a) ∂P)
      atTop (𝓝 0) := by
  have hzero : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂P := by simp
  rw [hzero]
  refine tendsto_integral_of_dominated_convergence (fun a ↦ 2 * g a)
    (fun k ↦ ((aemeasurable_caratheodorySupBracket hU hmeas hcont u₀ _).sub
      (aemeasurable_caratheodoryInfBracket hU hmeas hcont u₀ _)).aestronglyMeasurable)
    (hg.const_mul 2)
    (fun k ↦ Eventually.of_forall fun a ↦ ?_)
    (Eventually.of_forall fun a ↦
      tendsto_caratheodorySupBracket_sub_infBracket_zero hu₀ (hcont a))
  have hr_pos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
  have hsup := abs_caratheodorySupBracket_le hu₀ hr_pos (fun u hu ↦ hdom u hu a)
  have hinf := abs_caratheodoryInfBracket_le hu₀ hr_pos (fun u hu ↦ hdom u hu a)
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by linarith)

end Measurability

/-! ### 3. Compact Carathéodory Bracketing, Glivenko–Cantelli, and Uniform Strong Law -/

section CompactBracketingAndUniformSLLN

variable [MeasurableSpace α]

/-- Internal compact subcover construction producing a finite family of center-radius pairs in `U`
whose local Carathéodory ball brackets form a finite $L^1(P)$ `ε`-bracketing cover of `F '' U`. -/
private lemma exists_caratheodoryBracket_subcover_of_continuousOn_isCompact {P : Measure α}
    {U : Set Θ} (hU : IsCompact U) {F : Θ → α → ℝ} {g : α → ℝ}
    (hmeas : ∀ u ∈ U, AEMeasurable (F u) P) (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U)
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Finset Θ) (rad : Θ → ℝ),
      (∀ u₀ ∈ t, u₀ ∈ U ∧ 0 < rad u₀ ∧
        IsL1Bracket P ε (caratheodoryInfBracket U F u₀ (rad u₀))
          (caratheodorySupBracket U F u₀ (rad u₀))) ∧
      U ⊆ ⋃ u₀ ∈ t, Metric.ball u₀ (rad u₀) := by
  classical
  have hex_k : ∀ u₀ ∈ U, ∃ k : ℕ, ∫ a,
      (caratheodorySupBracket U F u₀ ((k : ℝ) + 1)⁻¹ a -
        caratheodoryInfBracket U F u₀ ((k : ℝ) + 1)⁻¹ a) ∂P < ε := fun u₀ hu₀ ↦
    ((tendsto_order.mp
      (tendsto_integral_caratheodorySupBracket_sub_infBracket_zero hU hmeas hcont hg hdom hu₀)).2
      ε hε).exists
  let rad : Θ → ℝ := fun u₀ ↦
    if hu₀ : u₀ ∈ U then (((Classical.choose (hex_k u₀ hu₀) : ℕ) : ℝ) + 1)⁻¹ else 1
  have hrad_pos : ∀ u₀ ∈ U, 0 < rad u₀ := fun u₀ hu₀ ↦ by
    simp only [rad, hu₀, ↓reduceDIte]
    positivity
  have hrad_br : ∀ u₀ ∈ U, IsL1Bracket P ε
      (caratheodoryInfBracket U F u₀ (rad u₀))
      (caratheodorySupBracket U F u₀ (rad u₀)) := fun u₀ hu₀ ↦ by
    have hr : 0 < rad u₀ := hrad_pos u₀ hu₀
    refine isL1Bracket_iff.mpr
      ⟨integrable_caratheodoryInfBracket hU hmeas hcont hg hdom hu₀ hr,
       integrable_caratheodorySupBracket hU hmeas hcont hg hdom hu₀ hr,
       fun a ↦ caratheodoryInfBracket_le_caratheodorySupBracket (fun u hu ↦ hdom u hu a) u₀ _,
       ?_⟩
    simp only [rad, hu₀, ↓reduceDIte]
    exact (Classical.choose_spec (hex_k u₀ hu₀)).le
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hU.elim_finite_subcover_image
    (fun u₀ _ ↦ Metric.isOpen_ball (x := u₀) (ε := rad u₀))
    (fun u₀ hu₀ ↦ mem_biUnion hu₀ (Metric.mem_ball_self (hrad_pos u₀ hu₀)))
  refine ⟨ht_fin.toFinset, rad, fun u₀ hu₀t ↦ ?_, ?_⟩
  · have hu₀U : u₀ ∈ U := ht_sub (ht_fin.mem_toFinset.mp hu₀t)
    exact ⟨hu₀U, hrad_pos u₀ hu₀U, hrad_br u₀ hu₀U⟩
  · simpa only [Set.Finite.mem_toFinset] using ht_cov

/-- Over a compact pseudometric parameter set `U` with Borel measurable `F u` (`u ∈ U`),
parameter-continuous `u ↦ F u a`, and an integrable dominating envelope `g`, `F '' U` admits a
finite $L^1(P)$ `ε`-bracketing cover with Borel measurable bracket endpoints for every `ε > 0`. -/
theorem exists_measurable_isBracketingCover_image_of_continuousOn_isCompact {P : Measure α}
    {U : Set Θ} (hU : IsCompact U) {F : Θ → α → ℝ} {g : α → ℝ}
    (hmeas : ∀ u ∈ U, Measurable (F u)) (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U)
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, IsBracketingCover P ε (F '' U) B ∧ ∀ p ∈ B, Measurable p.1 ∧ Measurable p.2 := by
  classical
  obtain ⟨t, rad, ht_br, ht_cov⟩ :=
    exists_caratheodoryBracket_subcover_of_continuousOn_isCompact hU
      (fun u hu ↦ (hmeas u hu).aemeasurable) hcont hg hdom hε
  let B : Finset ((α → ℝ) × (α → ℝ)) := t.image fun u₀ ↦
    (caratheodoryInfBracket U F u₀ (rad u₀), caratheodorySupBracket U F u₀ (rad u₀))
  refine ⟨B, isBracketingCover_iff.mpr ⟨fun p hp ↦ ?_, ?_⟩, fun p hp ↦ ?_⟩
  · obtain ⟨u₀, hu₀t, rfl⟩ := Finset.mem_image.mp hp
    exact (ht_br u₀ hu₀t).2.2
  · rintro _ ⟨u, huU, rfl⟩
    obtain ⟨u₀, hu₀t, hu_ball⟩ := mem_iUnion₂.mp (ht_cov huU)
    exact ⟨(caratheodoryInfBracket U F u₀ (rad u₀), caratheodorySupBracket U F u₀ (rad u₀)),
      Finset.mem_image_of_mem _ hu₀t,
      mem_functionBracket_caratheodoryBracket hdom ⟨huU, hu_ball⟩⟩
  · obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨measurable_caratheodoryInfBracket hU hmeas hcont u₀ (rad u₀),
      measurable_caratheodorySupBracket hU hmeas hcont u₀ (rad u₀)⟩

/-- **Compact Carathéodory Bracketing Theorem**: if `U` is compact in a pseudometric space `Θ`,
every `F u` (`u ∈ U`) is `P`-almost-everywhere measurable, `u ↦ F u a` is continuous on `U` for all
`a : α`, and `|F u a| ≤ g a` for some `g ∈ L^1(P)`, then `bracketingNumber P ε (F '' U) < ⊤` for
every `ε > 0`. -/
theorem bracketingNumber_image_lt_top_of_continuousOn_isCompact {P : Measure α} {U : Set Θ}
    (hU : IsCompact U) {F : Θ → α → ℝ} {g : α → ℝ} (hmeas : ∀ u ∈ U, AEMeasurable (F u) P)
    (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber P ε (F '' U) < ⊤ := by
  classical
  obtain ⟨t, rad, ht_br, ht_cov⟩ :=
    exists_caratheodoryBracket_subcover_of_continuousOn_isCompact hU hmeas hcont hg hdom hε
  let B : Finset ((α → ℝ) × (α → ℝ)) := t.image fun u₀ ↦
    (caratheodoryInfBracket U F u₀ (rad u₀), caratheodorySupBracket U F u₀ (rad u₀))
  refine bracketingNumber_lt_top_iff.mpr ⟨B, isBracketingCover_iff.mpr ⟨fun p hp ↦ ?_, ?_⟩⟩
  · obtain ⟨u₀, hu₀t, rfl⟩ := Finset.mem_image.mp hp
    exact (ht_br u₀ hu₀t).2.2
  · rintro _ ⟨u, huU, rfl⟩
    obtain ⟨u₀, hu₀t, hu_ball⟩ := mem_iUnion₂.mp (ht_cov huU)
    exact ⟨(caratheodoryInfBracket U F u₀ (rad u₀), caratheodorySupBracket U F u₀ (rad u₀)),
      Finset.mem_image_of_mem _ hu₀t,
      mem_functionBracket_caratheodoryBracket hdom ⟨huU, hu_ball⟩⟩

/-- `IsCaratheodoryFamilyOn` form of `bracketingNumber_image_lt_top_of_continuousOn_isCompact`. -/
theorem IsCaratheodoryFamilyOn.bracketingNumber_image_lt_top_of_isCompact {P : Measure α}
    {U : Set Θ} {F : Θ → α → ℝ} (hF : IsCaratheodoryFamilyOn P U F) (hU : IsCompact U)
    {g : α → ℝ} (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber P ε (F '' U) < ⊤ :=
  bracketingNumber_image_lt_top_of_continuousOn_isCompact hU (fun _ hu ↦ hF.aemeasurable hu)
    hF.continuousOn hg hdom hε

/-- **Carathéodory Glivenko–Cantelli Theorem** along pairwise independent sequences with common
pushforward law `P`: if `U` is compact in a pseudometric space `Θ`, `F` is `P`-a.e. measurable in
`a` and continuous on `U` in `u`, and `|F u a| ≤ g a` for an integrable envelope `g`, then `F '' U`
is Glivenko–Cantelli along `(X_n)`. -/
theorem isGlivenkoCantelliAlong_image_of_continuousOn_isCompact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure α} {U : Set Θ} (hU : IsCompact U) {F : Θ → α → ℝ} {g : α → ℝ}
    (hmeas : ∀ u ∈ U, AEMeasurable (F u) P) (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U)
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable (X n)) (hmap : ∀ n, μ.map (X n) = P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    IsGlivenkoCantelliAlong P (F '' U) μ X :=
  isGlivenkoCantelliAlong_of_bracketingNumber_lt_top
    (by rintro _ ⟨u, hu, rfl⟩; exact hmeas u hu)
    (fun _ hε ↦ bracketingNumber_image_lt_top_of_continuousOn_isCompact hU hmeas hcont hg hdom hε)
    hX hmap hindep

/-- Product-space **Carathéodory Glivenko–Cantelli Theorem** on `(α^ℕ, P^⊗ℕ)`. -/
theorem isGlivenkoCantelli_image_of_continuousOn_isCompact (P : Measure α) [IsProbabilityMeasure P]
    {U : Set Θ} (hU : IsCompact U) {F : Θ → α → ℝ} {g : α → ℝ}
    (hmeas : ∀ u ∈ U, AEMeasurable (F u) P) (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U)
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) :
    IsGlivenkoCantelli P (F '' U) :=
  isGlivenkoCantelli_of_bracketingNumber_lt_top P
    (by rintro _ ⟨u, hu, rfl⟩; exact hmeas u hu)
    (fun _ hε ↦ bracketingNumber_image_lt_top_of_continuousOn_isCompact hU hmeas hcont hg hdom hε)

/-- `IsCaratheodoryFamilyOn` form of `isGlivenkoCantelli_image_of_continuousOn_isCompact`. -/
theorem IsCaratheodoryFamilyOn.isGlivenkoCantelli_image_of_isCompact {P : Measure α}
    [IsProbabilityMeasure P] {U : Set Θ} {F : Θ → α → ℝ} (hF : IsCaratheodoryFamilyOn P U F)
    (hU : IsCompact U) {g : α → ℝ} (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) :
    IsGlivenkoCantelli P (F '' U) :=
  isGlivenkoCantelli_image_of_continuousOn_isCompact P hU (fun _ hu ↦ hF.aemeasurable hu)
    hF.continuousOn hg hdom

/-- **Wald–Jennrich Uniform Strong Law of Large Numbers** (`Fin (n + 1)` prefix form; Wald,
Le Cam, Jennrich, and Shapiro–Dentcheva–Ruszczyński): along any pairwise independent sequence
`(X_n)` of measurable maps with common law `P`, the sample averages
`u ↦ (n + 1)⁻¹ * ∑ i : Fin (n + 1), F u (X i ω)` converge uniformly on compact `U` to
`u ↦ ∫ a, F u a ∂P` for `μ`-almost every `ω`. -/
theorem ae_tendstoUniformlyOn_fin_avg_of_continuousOn_isCompact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure α} {U : Set Θ} (hU : IsCompact U) {F : Θ → α → ℝ} {g : α → ℝ}
    (hmeas : ∀ u ∈ U, AEMeasurable (F u) P) (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U)
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable (X n)) (hmap : ∀ n, μ.map (X n) = P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (n : ℕ) (u : Θ) ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), F u (X i ω))
      (fun u ↦ ∫ a, F u a ∂P) atTop U := by
  have hgc := isGlivenkoCantelliAlong_image_of_continuousOn_isCompact hU hmeas hcont hg hdom
    hX hmap hindep
  obtain ⟨B₁, hB₁⟩ := bracketingNumber_lt_top_iff.mp
    (bracketingNumber_image_lt_top_of_continuousOn_isCompact hU hmeas hcont hg hdom zero_lt_one)
  have hℱ_meas : ∀ f ∈ F '' U, AEMeasurable f P := by
    rintro _ ⟨u, hu, rfl⟩
    exact hmeas u hu
  filter_upwards [isGlivenkoCantelliAlong_iff.mp hgc] with ω hω
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp hω).2 ε hε] with n hn u hu
  have hbdd := bddAbove_empiricalSupDiscrepancy_of_isBracketingCover hB₁ hℱ_meas
    (fun k : Fin (n + 1) ↦ X k ω)
  have hle := abs_sub_le_empiricalSupDiscrepancy hbdd ⟨u, hu, rfl⟩
  have hemp : empiricalExpectation (fun k : Fin (n + 1) ↦ X k ω) (F u) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), F u (X i ω) := by
    rw [empiricalExpectation_def, Fintype.card_fin]
  rw [dist_comm, Real.dist_eq, ← hemp]
  exact hle.trans_lt hn

/-- **Wald–Jennrich Uniform Strong Law of Large Numbers** (`Finset.range N` sample-average form):
along any pairwise independent sequence `(X_n)` of measurable maps with common law `P`, the
`N`-point sample averages `u ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F u (X i ω)` converge uniformly on
compact `U` to `u ↦ ∫ a, F u a ∂P` as `N → ∞` for `μ`-almost every `ω`. -/
theorem ae_tendstoUniformlyOn_range_avg_of_continuousOn_isCompact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure α} {U : Set Θ} (hU : IsCompact U) {F : Θ → α → ℝ} {g : α → ℝ}
    (hmeas : ∀ u ∈ U, AEMeasurable (F u) P) (hcont : ∀ a, ContinuousOn (fun u ↦ F u a) U)
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable (X n)) (hmap : ∀ n, μ.map (X n) = P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) (u : Θ) ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F u (X i ω))
      (fun u ↦ ∫ a, F u a ∂P) atTop U := by
  filter_upwards [ae_tendstoUniformlyOn_fin_avg_of_continuousOn_isCompact hU hmeas hcont hg hdom
    hX hmap hindep] with ω hω
  rw [Metric.tendstoUniformlyOn_iff] at hω ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hω ε hε)
  refine eventually_atTop.mpr ⟨N₀ + 1, fun N hN u hu ↦ ?_⟩
  have hpred : N₀ ≤ N - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N₀) hN)
  have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by omega))
  have hstep := hN₀ (N - 1) hpred u hu
  rwa [Fin.sum_univ_eq_sum_range (fun i ↦ F u (X i ω)), hsucc] at hstep

/-- `IsCaratheodoryFamilyOn` form of `ae_tendstoUniformlyOn_range_avg_of_continuousOn_isCompact`. -/
theorem IsCaratheodoryFamilyOn.ae_tendstoUniformlyOn_range_avg_of_isCompact {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure α} {U : Set Θ} {F : Θ → α → ℝ}
    (hF : IsCaratheodoryFamilyOn P U F) (hU : IsCompact U) {g : α → ℝ} (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ a, |F u a| ≤ g a) {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ n, Measurable (X n)) (hmap : ∀ n, μ.map (X n) = P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) (u : Θ) ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F u (X i ω))
      (fun u ↦ ∫ a, F u a ∂P) atTop U :=
  ae_tendstoUniformlyOn_range_avg_of_continuousOn_isCompact hU (fun _ hu ↦ hF.aemeasurable hu)
    hF.continuousOn hg hdom hX hmap hindep

end CompactBracketingAndUniformSLLN

end LocalBallEnvelopes

/-! ### 4. `[Nontrivial]` Separation and Continuity-Sharpness Witnesses -/

section Witnesses

/-- Active `[Nontrivial]` separation witness on `(ℝ, volume.restrict (Set.Icc 0 1))`: the
$1/2$-Hölder parametric family `F u a = √u * max 0 (min 1 a)` on the compact interval
`U = Set.Icc 0 1` satisfies `IsCaratheodoryFamilyOn`, finite $L^1(P)$ bracketing numbers at every
positive scale, and `IsGlivenkoCantelli`, yet fails `LipschitzOnWith K` (and even any finite
envelope Lipschitz bound `|F u a - F v a| ≤ G a * dist u v`) because of the infinite right-hand
slope of `√u` at `u = 0`. -/
theorem exists_nontrivial_nonLipschitz_caratheodory_glivenkoCantelli :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let U : Set ℝ := Set.Icc (0 : ℝ) 1
    Nontrivial ℝ ∧ IsProbabilityMeasure P ∧ NullSingletonClass P ∧
      ∃ F : ℝ → ℝ → ℝ,
        (F '' U).Nontrivial ∧
        IsCaratheodoryFamilyOn P U F ∧
        (∀ u ∈ U, ∀ a, |F u a| ≤ 1) ∧
        (¬ ∃ K : ℝ≥0, ∀ a, LipschitzOnWith K (fun u ↦ F u a) U) ∧
        (¬ ∃ G : ℝ → ℝ, ∀ u ∈ U, ∀ v ∈ U, ∀ a, |F u a - F v a| ≤ G a * dist u v) ∧
        (∀ ε > 0, bracketingNumber P ε (F '' U) < ⊤) ∧
        IsGlivenkoCantelli P (F '' U) := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let U : Set ℝ := Set.Icc (0 : ℝ) 1
  have hP : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hP_atom : NullSingletonClass P := inferInstance
  let clamp : ℝ → ℝ := fun a ↦ max 0 (min 1 a)
  have hclamp_meas : Measurable clamp := measurable_const.max (measurable_const.min measurable_id)
  have hclamp_nonneg : ∀ a, 0 ≤ clamp a := fun _ ↦ le_max_left 0 _
  have hclamp_le : ∀ a, clamp a ≤ 1 := fun a ↦ max_le zero_le_one (min_le_left 1 a)
  let F : ℝ → ℝ → ℝ := fun u a ↦ Real.sqrt u * clamp a
  have hF_car : IsCaratheodoryFamilyOn P U F :=
    ⟨fun u _ ↦ (measurable_const.mul hclamp_meas).aemeasurable,
      fun _ ↦ (Real.continuous_sqrt.mul continuous_const).continuousOn⟩
  have hF_dom : ∀ u ∈ U, ∀ a, |F u a| ≤ 1 := fun u hu a ↦ by
    have h0 : 0 ≤ F u a := mul_nonneg (Real.sqrt_nonneg u) (hclamp_nonneg a)
    have h1 : F u a ≤ 1 := by
      have hsq : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr hu.2
      nlinarith [hclamp_nonneg a, hclamp_le a, Real.sqrt_nonneg u]
    exact (abs_of_nonneg h0).trans_le h1
  have hF_nt : (F '' U).Nontrivial :=
    ⟨F 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, F 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, fun h ↦ by
      have h1 := congrFun h 1
      norm_num [F, clamp] at h1⟩
  have hnot_env_lip : ¬ ∃ G : ℝ → ℝ, ∀ u ∈ U, ∀ v ∈ U, ∀ a, |F u a - F v a| ≤ G a * dist u v := by
    rintro ⟨G, hG⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (G 1))
    have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hm_gt1 : (1 : ℝ) < (n : ℝ) + 1 :=
      (le_max_left 1 (G 1)).trans_lt (hn.trans (by linarith))
    have hm_gtG : G 1 < (n : ℝ) + 1 :=
      (le_max_right 1 (G 1)).trans_lt (hn.trans (by linarith))
    let u : ℝ := (((n : ℝ) + 1) ^ 2)⁻¹
    have huU : u ∈ U := ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith)⟩
    have hvU : (0 : ℝ) ∈ U := ⟨le_rfl, zero_le_one⟩
    have hstep := hG u huU 0 hvU 1
    have hclamp1 : clamp 1 = 1 := by simp [clamp]
    have hsqrt_u : Real.sqrt u = ((n : ℝ) + 1)⁻¹ := by
      dsimp [u]
      rw [Real.sqrt_inv, Real.sqrt_sq hm_pos.le]
    have hdist_u : dist u 0 = (((n : ℝ) + 1) ^ 2)⁻¹ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    rw [show F u 1 = Real.sqrt u * clamp 1 from rfl,
        show F 0 1 = Real.sqrt 0 * clamp 1 from rfl,
        hclamp1, mul_one, Real.sqrt_zero, mul_one, sub_zero, hsqrt_u, hdist_u,
        abs_of_pos (by positivity)] at hstep
    have hmul := mul_le_mul_of_nonneg_right hstep (sq_nonneg ((n : ℝ) + 1))
    have hleft : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := by
      field_simp [hm_pos.ne']
    have hright : G 1 * (((n : ℝ) + 1) ^ 2)⁻¹ * ((n : ℝ) + 1) ^ 2 = G 1 := by
      field_simp [hm_pos.ne']
    linarith
  have hnot_lip : ¬ ∃ K : ℝ≥0, ∀ a, LipschitzOnWith K (fun u ↦ F u a) U := by
    rintro ⟨K, hK⟩
    refine hnot_env_lip ⟨fun _ ↦ (K : ℝ), fun u hu v hv a ↦ ?_⟩
    simpa [Real.dist_eq] using (hK a).dist_le_mul u hu v hv
  have hbr : ∀ ε > 0, bracketingNumber P ε (F '' U) < ⊤ := fun _ hε ↦
    hF_car.bracketingNumber_image_lt_top_of_isCompact isCompact_Icc (integrable_const (1 : ℝ))
      hF_dom hε
  have hgc : IsGlivenkoCantelli P (F '' U) :=
    hF_car.isGlivenkoCantelli_image_of_isCompact isCompact_Icc (integrable_const (1 : ℝ)) hF_dom
  exact ⟨inferInstance, hP, hP_atom, F, hF_nt, hF_car, hF_dom, hnot_lip, hnot_env_lip, hbr, hgc⟩

/-- Explicit negative witness for `IsCaratheodoryFamilyOn`: the singleton indicator family
`u ↦ Set.indicator {u} 1` on `Set.Icc (0 : ℝ) 1` consists of `[0, 1]`-valued Borel measurable
functions yet fails parameter continuity at `0 ∈ Set.Icc (0 : ℝ) 1` for every measure `P`. -/
theorem not_isCaratheodoryFamilyOn_singleton_indicator (P : Measure ℝ) :
    ¬ IsCaratheodoryFamilyOn P (Set.Icc (0 : ℝ) 1)
        (fun u a ↦ ({u} : Set ℝ).indicator (1 : ℝ → ℝ) a) := by
  intro hcar
  have hcont := (hcar.continuousOn 0) 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt δ⁻¹
  let u : ℝ := min 1 (((n : ℝ) + 1)⁻¹)
  have hu_pos : 0 < u := lt_min zero_lt_one (by positivity)
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu_pos.le, min_le_left 1 _⟩
  have hu_lt_δ : dist u 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
    exact (min_le_right 1 _).trans_lt <|
      (inv_lt_comm₀ hδ_pos (by positivity)).mp (hn.trans (by linarith))
  have hlt := hδ hu_mem hu_lt_δ
  have hne : (0 : ℝ) ≠ u := hu_pos.ne
  simp [Real.dist_eq, hne] at hlt
  linarith

/-- Sharpness of parameter continuity (`ContinuousOn`) on compact parameter spaces: for every
atomless Borel probability measure `P` on `ℝ`, there exists a family `F : ℝ → ℝ → ℝ` on the compact
interval `U = Set.Icc (0 : ℝ) 1` such that every `F u` (`u ∈ U`) is Borel measurable with
`|F u a| ≤ 1` (`1 ∈ L^1(P)`), yet `F` fails `IsCaratheodoryFamilyOn P U F`,
`bracketingNumber P ε (F '' U) = ⊤` for all `ε < 1`, and `¬ IsGlivenkoCantelli P (F '' U)`. -/
theorem exists_discontinuous_isCompact_not_isGlivenkoCantelli (P : Measure ℝ)
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    let U : Set ℝ := Set.Icc (0 : ℝ) 1
    IsCompact U ∧ Integrable (fun _ : ℝ ↦ (1 : ℝ)) P ∧
      ∃ F : ℝ → ℝ → ℝ,
        (F '' U).Nontrivial ∧
        (∀ u ∈ U, Measurable (F u)) ∧
        (∀ u ∈ U, ∀ a, |F u a| ≤ 1) ∧
        ¬ IsCaratheodoryFamilyOn P U F ∧
        (∀ ε < 1, bracketingNumber P ε (F '' U) = ⊤) ∧
        ¬ IsGlivenkoCantelli P (F '' U) := by
  classical
  let U : Set ℝ := Set.Icc (0 : ℝ) 1
  have hcard : Cardinal.mk ↥U = Cardinal.mk (Finset ℝ) := by
    rw [Cardinal.mk_Icc_real zero_lt_one, Cardinal.mk_finset_of_infinite ℝ, Cardinal.mk_real]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let F : ℝ → ℝ → ℝ := fun u a ↦
    if hu : u ∈ U then ((e ⟨u, hu⟩ : Set ℝ).indicator (1 : ℝ → ℝ)) a else 0
  have hF_eq : ∀ u (hu : u ∈ U), F u = (e ⟨u, hu⟩ : Set ℝ).indicator (1 : ℝ → ℝ) := fun u hu ↦ by
    ext a
    simp [F, hu]
  have hF_im : F '' U = finiteIndicatorClass ℝ := by
    ext f
    simp only [mem_image, mem_finiteIndicatorClass_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e ⟨u, hu⟩, hF_eq u hu⟩
    · rintro ⟨S, rfl⟩
      refine ⟨(e.symm S).val, (e.symm S).property, ?_⟩
      rw [hF_eq (e.symm S).val (e.symm S).property]
      simp
  have hF_meas : ∀ u ∈ U, Measurable (F u) := fun u hu ↦ by
    rw [hF_eq u hu]
    exact measurable_one.indicator (e ⟨u, hu⟩).measurableSet
  have hF_dom : ∀ u ∈ U, ∀ a, |F u a| ≤ 1 := fun u hu a ↦ by
    rw [hF_eq u hu]
    by_cases ha : a ∈ e ⟨u, hu⟩ <;> simp [ha]
  have hF_nt : (F '' U).Nontrivial := by
    rw [hF_im]
    exact ⟨((∅ : Finset ℝ) : Set ℝ).indicator 1, indicator_mem_finiteIndicatorClass ∅,
      (({(0 : ℝ)} : Finset ℝ) : Set ℝ).indicator 1, indicator_mem_finiteIndicatorClass {0},
      fun h ↦ by have h0 := congrFun h 0; norm_num at h0⟩
  have hnot_gc : ¬ IsGlivenkoCantelli P (F '' U) := by
    rw [hF_im]
    exact not_isGlivenkoCantelli_finiteIndicatorClass P
  have hbr_top : ∀ ε < 1, bracketingNumber P ε (F '' U) = ⊤ := fun ε hε ↦ by
    rw [hF_im]
    exact bracketingNumber_finiteIndicatorClass_eq_top P hε
  have hnot_car : ¬ IsCaratheodoryFamilyOn P U F := fun hcar ↦
    hnot_gc (hcar.isGlivenkoCantelli_image_of_isCompact isCompact_Icc (integrable_const 1) hF_dom)
  exact ⟨isCompact_Icc, integrable_const 1, F, hF_nt, hF_meas, hF_dom, hnot_car, hbr_top, hnot_gc⟩

end Witnesses

end ProbabilityTheory
