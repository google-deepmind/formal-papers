module

public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.Probability.ConditionalProbability

/-!
# Probabilities of Causation, Partial Identification Bounds, and Stratified Tightening

This module formalizes Pearl's counterfactual Probabilities of Causation for binary treatments and
binary outcomes on arbitrary probability spaces (`Ω : Type*`):

- `ProbabilityTheory.probNecessitySufficiency` ($\mathrm{PNS} := P(Z_1 = 1, Z_0 = 0)$),
  `ProbabilityTheory.probNecessity` ($\mathrm{PN} := P(Z_0 = 0 \mid X = 1, Z = 1)$), and
  `ProbabilityTheory.probSufficiency` ($\mathrm{PS} := P(Z_1 = 1 \mid X = 0, Z = 0)$).
- **Pearl's identification under exogeneity and monotonicity** (`probNecessity_eq_div_of_indepFun`,
  `probSufficiency_eq_div_of_indepFun`, `probNecessitySufficiency_eq_of_monotone`): quotient
  formulas relating $\mathrm{PN}, \mathrm{PS}, \mathrm{PNS}$ under counterfactual exogeneity, and
  point identification under monotonicity $Z_0 \le Z_1$ a.e.
- **Fréchet–Hoeffding and Tian–Pearl bounds** (`probNecessitySufficiency_nonneg`,
  `sub_le_probNecessitySufficiency`, `probNecessitySufficiency_le_true`,
  `probNecessitySufficiency_le_false`, `tianPearl_bounds_of_indepFun`): universal counterfactual
  envelope and observational Tian–Pearl bounds $\max(0, p_{11} - p_{10}) \le \mathrm{PNS} \le
  \min(p_{11}, p_{00})$ under treatment exogeneity.
- **Dawid–Musio–Murtas stratified bounds** (`dawidLowerBound`, `dawidUpperDefect`,
  `dawid_bounds_of_condExog`, `dawid_bounds_of_exog`, `tianPearl_le_dawidLowerBound`,
  `dawidUpper_le_tianPearl`, `exists_dawid_strictly_tighter_tianPearl`): stratified lower and
  upper bounds given an auxiliary covariate/treatment $Y$, containment inside the Tian–Pearl
  interval, and an explicit non-degenerate witness showing strict tightening.

## Main declarations

- `ProbabilityTheory.probNecessitySufficiency`, `ProbabilityTheory.probNecessity`,
  `ProbabilityTheory.probSufficiency`
- `ProbabilityTheory.probNecessity_eq_div_of_indepFun`,
  `ProbabilityTheory.probSufficiency_eq_div_of_indepFun`,
  `ProbabilityTheory.probNecessitySufficiency_eq_of_monotone`
- `ProbabilityTheory.tianPearl_bounds_of_indepFun`
- `ProbabilityTheory.dawidLowerBound`, `ProbabilityTheory.dawidUpperDefect`,
  `ProbabilityTheory.dawid_bounds_of_condExog`, `ProbabilityTheory.dawid_bounds_of_exog`
- `ProbabilityTheory.tianPearl_le_dawidLowerBound`, `ProbabilityTheory.dawidUpper_le_tianPearl`,
  `ProbabilityTheory.exists_dawid_strictly_tighter_tianPearl`

## Implementation notes

Declarations live in `namespace ProbabilityTheory` to remain consistent with
`PaperLib.Statistics.Causal.PotentialOutcome` and Mathlib's conditional probability API.

## References

* Numair Sani, Atalanti A. Mastakouri, *Tightening Bounds on Probabilities of Causation By
  Merging Datasets*, arXiv:2310.08406 (2023) (source licensed under CC BY 4.0).
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

public section

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Probability of Necessity and Sufficiency $\mathrm{PNS} := P(Z_1 = 1, Z_0 = 0)$. -/
@[expose] noncomputable def probNecessitySufficiency (P : Measure Ω) (Z : Bool → Ω → Bool) : ℝ :=
  P.real {ω | Z true ω = true ∧ Z false ω = false}

/-- Definitional unfolding of `ProbabilityTheory.probNecessitySufficiency`. -/
theorem probNecessitySufficiency_def (P : Measure Ω) (Z : Bool → Ω → Bool) :
    probNecessitySufficiency P Z = P.real {ω | Z true ω = true ∧ Z false ω = false} := rfl

/-- Under the zero measure, `probNecessitySufficiency` vanishes. -/
@[simp] theorem probNecessitySufficiency_zero (Z : Bool → Ω → Bool) :
    probNecessitySufficiency (0 : Measure Ω) Z = 0 := by
  rw [probNecessitySufficiency_def, measureReal_zero_apply]

/-- A treatment-invariant counterfactual response $Z_1 = Z_0$ has zero $\mathrm{PNS}$. -/
@[simp] theorem probNecessitySufficiency_const (P : Measure Ω) (f : Ω → Bool) :
    probNecessitySufficiency P (fun _ ↦ f) = 0 := by
  have heq : {ω : Ω | f ω = true ∧ f ω = false} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro h
    simp [h]
  rw [probNecessitySufficiency_def, heq, measureReal_empty]

/-- The Probability of Necessity $\mathrm{PN} := P(Z_0 = 0 \mid X = 1, Z = 1)$ expressed via
`realizedOutcome`. -/
@[expose] noncomputable def probNecessity (P : Measure Ω) (X : Ω → Bool)
    (Z : Bool → Ω → Bool) : ℝ :=
  (P[|{ω | X ω = true ∧ realizedOutcome X Z ω = true}]).real {ω | Z false ω = false}

/-- Definitional unfolding of `ProbabilityTheory.probNecessity`. -/
theorem probNecessity_def (P : Measure Ω) (X : Ω → Bool) (Z : Bool → Ω → Bool) :
    probNecessity P X Z =
      (P[|{ω | X ω = true ∧ realizedOutcome X Z ω = true}]).real {ω | Z false ω = false} :=
  rfl

/-- The Probability of Sufficiency $\mathrm{PS} := P(Z_1 = 1 \mid X = 0, Z = 0)$ expressed via
`realizedOutcome`. -/
@[expose] noncomputable def probSufficiency (P : Measure Ω) (X : Ω → Bool)
    (Z : Bool → Ω → Bool) : ℝ :=
  (P[|{ω | X ω = false ∧ realizedOutcome X Z ω = false}]).real {ω | Z true ω = true}

/-- Definitional unfolding of `ProbabilityTheory.probSufficiency`. -/
theorem probSufficiency_def (P : Measure Ω) (X : Ω → Bool) (Z : Bool → Ω → Bool) :
    probSufficiency P X Z =
      (P[|{ω | X ω = false ∧ realizedOutcome X Z ω = false}]).real {ω | Z true ω = true} :=
  rfl

end Definitions

section Identification

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma cond_real_apply_eq_div {s t : Set Ω} (hs : MeasurableSet s) :
    (P[|s]).real t = P.real (s ∩ t) / P.real s := by
  rw [Measure.real, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

private lemma measureReal_inter_eq_mul_of_indepFun
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : Ω → α} {g : Ω → β} (hind : IndepFun f g P)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.real (f ⁻¹' s ∩ g ⁻¹' t) = P.real (f ⁻¹' s) * P.real (g ⁻¹' t) := by
  rw [Measure.real, hind.measure_inter_preimage_eq_mul s t hs ht, ENNReal.toReal_mul]
  rfl

private lemma cond_real_realized_eq_of_indepFun [IsProbabilityMeasure P]
    {X : Ω → Bool} {Z : Bool → Ω → Bool} (b₁ b₂ : Bool)
    (hX : Measurable X) (hb₁ : P {ω | X ω = b₁} ≠ 0) (hind : IndepFun X (Z b₁) P) :
    (P[|{ω | X ω = b₁}]).real {ω | realizedOutcome X Z ω = b₂} = P.real {ω | Z b₁ ω = b₂} := by
  have hsX : MeasurableSet {ω | X ω = b₁} := hX (measurableSet_singleton b₁)
  have hinter : {ω | X ω = b₁} ∩ {ω | realizedOutcome X Z ω = b₂} =
      X ⁻¹' {b₁} ∩ Z b₁ ⁻¹' {b₂} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
      realizedOutcome_apply, and_congr_right_iff]
    intro hx
    rw [hx]
  rw [cond_real_apply_eq_div hsX, hinter]
  have hmul := measureReal_inter_eq_mul_of_indepFun hind (measurableSet_singleton b₁)
    (measurableSet_singleton b₂)
  have hXr : P.real {ω | X ω = b₁} ≠ 0 := (measureReal_ne_zero_iff).mpr hb₁
  have hpreX : X ⁻¹' {b₁} = {ω | X ω = b₁} := rfl
  have hpreZ : Z b₁ ⁻¹' {b₂} = {ω | Z b₁ ω = b₂} := rfl
  rw [hmul, hpreX, hpreZ, mul_div_cancel_left₀ _ hXr]

/-- **Pearl's identification of `probNecessity` under counterfactual exogeneity**: when `X` is
jointly independent of `(Z false, Z true)` and the treated-positive event has positive measure,
$\mathrm{PN} = \mathrm{PNS} / P(Z = 1 \mid X = 1)$. -/
theorem probNecessity_eq_div_of_indepFun [IsProbabilityMeasure P]
    {X : Ω → Bool} {Z : Bool → Ω → Bool}
    (hX : Measurable X) (hZ₀ : Measurable (Z false)) (hZ₁ : Measurable (Z true))
    (hind : IndepFun X (fun ω ↦ (Z false ω, Z true ω)) P)
    (hpos : P {ω | X ω = true ∧ realizedOutcome X Z ω = true} ≠ 0) :
    probNecessity P X Z = probNecessitySufficiency P Z /
      (P[|{ω | X ω = true}]).real {ω | realizedOutcome X Z ω = true} := by
  have hXpos : P {ω | X ω = true} ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono fun _ h ↦ h.1))
  have hind₁ : IndepFun X (Z true) P := hind.comp measurable_id measurable_snd
  have hsXZ : MeasurableSet {ω | X ω = true ∧ realizedOutcome X Z ω = true} :=
    (hX (measurableSet_singleton true)).inter
      ((Measurable.realizedOutcome hX hZ₀ hZ₁) (measurableSet_singleton true))
  have hinter₁ : {ω | X ω = true ∧ realizedOutcome X Z ω = true} ∩ {ω | Z false ω = false} =
      X ⁻¹' {true} ∩ (fun ω ↦ (Z false ω, Z true ω)) ⁻¹' {(false, true)} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Prod.mk.injEq,
      realizedOutcome_apply]
    constructor
    · rintro ⟨⟨hx, hz⟩, hf⟩
      rw [hx] at hz
      exact ⟨hx, hf, hz⟩
    · rintro ⟨hx, hf, ht⟩
      refine ⟨⟨hx, ?_⟩, hf⟩
      rw [hx]
      exact ht
  have hnum : P.real ({ω | X ω = true ∧ realizedOutcome X Z ω = true} ∩ {ω | Z false ω = false}) =
      P.real {ω | X ω = true} * probNecessitySufficiency P Z := by
    rw [hinter₁, measureReal_inter_eq_mul_of_indepFun hind (measurableSet_singleton true)
      (measurableSet_singleton (false, true))]
    congr 1
    rw [probNecessitySufficiency_def]
    congr 1
    ext ω
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_ofPred_eq]
    tauto
  have hden : P.real {ω | X ω = true ∧ realizedOutcome X Z ω = true} =
      P.real {ω | X ω = true} * P.real {ω | Z true ω = true} := by
    have heq : {ω | X ω = true ∧ realizedOutcome X Z ω = true} =
        X ⁻¹' {true} ∩ Z true ⁻¹' {true} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff,
        realizedOutcome_apply, and_congr_right_iff]
      intro hx
      rw [hx]
    rw [heq, measureReal_inter_eq_mul_of_indepFun hind₁ (measurableSet_singleton true)
      (measurableSet_singleton true)]
    rfl
  rw [probNecessity_def, cond_real_apply_eq_div hsXZ, hnum, hden,
    cond_real_realized_eq_of_indepFun true true hX hXpos hind₁]
  have hXr : P.real {ω | X ω = true} ≠ 0 := (measureReal_ne_zero_iff).mpr hXpos
  rw [mul_div_mul_left _ _ hXr]

/-- **Pearl's identification of `probSufficiency` under counterfactual exogeneity**: when `X` is
jointly independent of `(Z false, Z true)` and the untreated-negative event has positive measure,
$\mathrm{PS} = \mathrm{PNS} / P(Z = 0 \mid X = 0)$. -/
theorem probSufficiency_eq_div_of_indepFun [IsProbabilityMeasure P]
    {X : Ω → Bool} {Z : Bool → Ω → Bool}
    (hX : Measurable X) (hZ₀ : Measurable (Z false)) (hZ₁ : Measurable (Z true))
    (hind : IndepFun X (fun ω ↦ (Z false ω, Z true ω)) P)
    (hpos : P {ω | X ω = false ∧ realizedOutcome X Z ω = false} ≠ 0) :
    probSufficiency P X Z = probNecessitySufficiency P Z /
      (P[|{ω | X ω = false}]).real {ω | realizedOutcome X Z ω = false} := by
  have hXpos : P {ω | X ω = false} ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono fun _ h ↦ h.1))
  have hind₀ : IndepFun X (Z false) P := hind.comp measurable_id measurable_fst
  have hsXZ : MeasurableSet {ω | X ω = false ∧ realizedOutcome X Z ω = false} :=
    (hX (measurableSet_singleton false)).inter
      ((Measurable.realizedOutcome hX hZ₀ hZ₁) (measurableSet_singleton false))
  have hinter₁ : {ω | X ω = false ∧ realizedOutcome X Z ω = false} ∩ {ω | Z true ω = true} =
      X ⁻¹' {false} ∩ (fun ω ↦ (Z false ω, Z true ω)) ⁻¹' {(false, true)} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Prod.mk.injEq,
      realizedOutcome_apply]
    constructor
    · rintro ⟨⟨hx, hz⟩, ht⟩
      rw [hx] at hz
      exact ⟨hx, hz, ht⟩
    · rintro ⟨hx, hf, ht⟩
      refine ⟨⟨hx, ?_⟩, ht⟩
      rw [hx]
      exact hf
  have hnum : P.real ({ω | X ω = false ∧ realizedOutcome X Z ω = false} ∩ {ω | Z true ω = true}) =
      P.real {ω | X ω = false} * probNecessitySufficiency P Z := by
    rw [hinter₁, measureReal_inter_eq_mul_of_indepFun hind (measurableSet_singleton false)
      (measurableSet_singleton (false, true))]
    congr 1
    rw [probNecessitySufficiency_def]
    congr 1
    ext ω
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_ofPred_eq]
    tauto
  have hden : P.real {ω | X ω = false ∧ realizedOutcome X Z ω = false} =
      P.real {ω | X ω = false} * P.real {ω | Z false ω = false} := by
    have heq : {ω | X ω = false ∧ realizedOutcome X Z ω = false} =
        X ⁻¹' {false} ∩ Z false ⁻¹' {false} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff,
        realizedOutcome_apply, and_congr_right_iff]
      intro hx
      rw [hx]
    rw [heq, measureReal_inter_eq_mul_of_indepFun hind₀ (measurableSet_singleton false)
      (measurableSet_singleton false)]
    rfl
  rw [probSufficiency_def, cond_real_apply_eq_div hsXZ, hnum, hden,
    cond_real_realized_eq_of_indepFun false false hX hXpos hind₀]
  have hXr : P.real {ω | X ω = false} ≠ 0 := (measureReal_ne_zero_iff).mpr hXpos
  rw [mul_div_mul_left _ _ hXr]

/-- Under exogeneity and a.e. monotonicity ($Z_0 = 1 \implies Z_1 = 1$), $\mathrm{PNS}$ is point
identified as $P(Z = 1 \mid X = 1) - P(Z = 1 \mid X = 0)$. -/
theorem probNecessitySufficiency_eq_of_monotone [IsProbabilityMeasure P]
    {X : Ω → Bool} {Z : Bool → Ω → Bool}
    (hX : Measurable X) (hZ₀ : Measurable (Z false)) (hZ₁ : Measurable (Z true))
    (hpos₀ : P {ω | X ω = false} ≠ 0) (hpos₁ : P {ω | X ω = true} ≠ 0)
    (hind₀ : IndepFun X (Z false) P) (hind₁ : IndepFun X (Z true) P)
    (hmono : ∀ᵐ ω ∂P, Z false ω = true → Z true ω = true) :
    probNecessitySufficiency P Z =
      (P[|{ω | X ω = true}]).real {ω | realizedOutcome X Z ω = true} -
        (P[|{ω | X ω = false}]).real {ω | realizedOutcome X Z ω = true} := by
  have hs₀ : MeasurableSet {ω | Z false ω = true} := hZ₀ (measurableSet_singleton true)
  have hs₁ : MeasurableSet {ω | Z true ω = true} := hZ₁ (measurableSet_singleton true)
  have hae : ({ω | Z false ω = true} \ {ω | Z true ω = true} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
    filter_upwards [hmono] with ω hω
    simp only [mem_sdiff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun ⟨h₀, h₁⟩ ↦ h₁ (hω h₀)
  have hnull : P.real ({ω | Z false ω = true} \ {ω | Z true ω = true}) = 0 := by
    rw [measureReal_congr hae, measureReal_empty]
  have hsplit₁ := measureReal_inter_add_sdiff (μ := P) (s := {ω | Z true ω = true}) hs₀
  have hsplit₀ := measureReal_inter_add_sdiff (μ := P) (s := {ω | Z false ω = true}) hs₁
  rw [hnull, add_zero] at hsplit₀
  have hinter_comm : {ω | Z false ω = true} ∩ {ω | Z true ω = true} =
      {ω | Z true ω = true} ∩ {ω | Z false ω = true} := Set.inter_comm _ _
  have hdiff_eq : {ω | Z true ω = true} \ {ω | Z false ω = true} =
      {ω | Z true ω = true ∧ Z false ω = false} := by
    ext ω
    simp only [mem_sdiff, mem_ofPred_eq, Bool.not_eq_true]
  rw [cond_real_realized_eq_of_indepFun true true hX hpos₁ hind₁,
    cond_real_realized_eq_of_indepFun false true hX hpos₀ hind₀,
    probNecessitySufficiency_def, ← hdiff_eq, ← hsplit₁, ← hsplit₀, hinter_comm]
  ring

end Identification

section FrechetAndTianPearl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- $\mathrm{PNS} \ge 0$. -/
theorem probNecessitySufficiency_nonneg (P : Measure Ω) (Z : Bool → Ω → Bool) :
    0 ≤ probNecessitySufficiency P Z :=
  measureReal_nonneg

/-- Counterfactual Fréchet–Hoeffding lower bound $P(Z_1 = 1) - P(Z_0 = 1) \le \mathrm{PNS}$. -/
theorem sub_le_probNecessitySufficiency [IsFiniteMeasure P] {Z : Bool → Ω → Bool}
    (hZ₀ : Measurable (Z false)) :
    P.real {ω | Z true ω = true} - P.real {ω | Z false ω = true} ≤
      probNecessitySufficiency P Z := by
  have hs₀ : MeasurableSet {ω | Z false ω = true} := hZ₀ (measurableSet_singleton true)
  have hsplit := measureReal_inter_add_sdiff (μ := P) (s := {ω | Z true ω = true}) hs₀
  have hle : P.real ({ω | Z true ω = true} ∩ {ω | Z false ω = true}) ≤
      P.real {ω | Z false ω = true} :=
    measureReal_mono Set.inter_subset_right
  have hdiff : {ω | Z true ω = true} \ {ω | Z false ω = true} =
      {ω | Z true ω = true ∧ Z false ω = false} := by
    ext ω
    simp only [mem_sdiff, mem_ofPred_eq, Bool.not_eq_true]
  rw [probNecessitySufficiency_def, ← hdiff]
  linarith

/-- Counterfactual upper bound $\mathrm{PNS} \le P(Z_1 = 1)$. -/
theorem probNecessitySufficiency_le_true [IsFiniteMeasure P] (Z : Bool → Ω → Bool) :
    probNecessitySufficiency P Z ≤ P.real {ω | Z true ω = true} :=
  measureReal_mono fun _ h ↦ h.1

/-- Counterfactual upper bound $\mathrm{PNS} \le P(Z_0 = 0)$. -/
theorem probNecessitySufficiency_le_false [IsFiniteMeasure P] (Z : Bool → Ω → Bool) :
    probNecessitySufficiency P Z ≤ P.real {ω | Z false ω = false} :=
  measureReal_mono fun _ h ↦ h.2

/-- **Tian–Pearl (2000) bounds on $\mathrm{PNS}$** under treatment exogeneity:
$\max(0, p_{11} - p_{10}) \le \mathrm{PNS} \le \min(p_{11}, p_{00})$. -/
theorem tianPearl_bounds_of_indepFun [IsProbabilityMeasure P]
    {X : Ω → Bool} {Z : Bool → Ω → Bool}
    (hX : Measurable X) (hZ₀ : Measurable (Z false))
    (hpos₀ : P {ω | X ω = false} ≠ 0) (hpos₁ : P {ω | X ω = true} ≠ 0)
    (hind₀ : IndepFun X (Z false) P) (hind₁ : IndepFun X (Z true) P) :
    max 0 ((P[|{ω | X ω = true}]).real {ω | realizedOutcome X Z ω = true} -
        (P[|{ω | X ω = false}]).real {ω | realizedOutcome X Z ω = true}) ≤
      probNecessitySufficiency P Z ∧
    probNecessitySufficiency P Z ≤
      min ((P[|{ω | X ω = true}]).real {ω | realizedOutcome X Z ω = true})
        ((P[|{ω | X ω = false}]).real {ω | realizedOutcome X Z ω = false}) := by
  have hp₁₁ := cond_real_realized_eq_of_indepFun true true hX hpos₁ hind₁
  have hp₁₀ := cond_real_realized_eq_of_indepFun false true hX hpos₀ hind₀
  have hp₀₀ := cond_real_realized_eq_of_indepFun false false hX hpos₀ hind₀
  rw [hp₁₁, hp₁₀, hp₀₀]
  exact ⟨max_le (probNecessitySufficiency_nonneg P Z) (sub_le_probNecessitySufficiency hZ₀),
    le_min (probNecessitySufficiency_le_true Z) (probNecessitySufficiency_le_false Z)⟩

end FrechetAndTianPearl

section DawidBounds

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Dawid–Musio–Murtas stratified lower bound
$\Delta := \sum_y P(Y = y) \max(0, P(Z = 1 \mid X = 1, Y = y) - P(Z = 1 \mid X = 0, Y = y))$. -/
@[expose] noncomputable def dawidLowerBound [Fintype ι] (P : Measure Ω) (X Zobs : Ω → Bool)
    (Y : Ω → ι) : ℝ :=
  ∑ y : ι, P.real {ω | Y ω = y} *
    max 0 ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | Zobs ω = true} -
      (P[|{ω | X ω = false ∧ Y ω = y}]).real {ω | Zobs ω = true})

/-- Definitional unfolding of `ProbabilityTheory.dawidLowerBound`. -/
theorem dawidLowerBound_def [Fintype ι] (P : Measure Ω) (X Zobs : Ω → Bool) (Y : Ω → ι) :
    dawidLowerBound P X Zobs Y = ∑ y : ι, P.real {ω | Y ω = y} *
      max 0 ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | Zobs ω = true} -
        (P[|{ω | X ω = false ∧ Y ω = y}]).real {ω | Zobs ω = true}) := rfl

/-- Under the zero measure, `dawidLowerBound` vanishes. -/
@[simp] theorem dawidLowerBound_zero [Fintype ι] (X Zobs : Ω → Bool) (Y : Ω → ι) :
    dawidLowerBound (0 : Measure Ω) X Zobs Y = 0 := by
  simp [dawidLowerBound_def]

/-- Over an empty covariate type, `dawidLowerBound` vanishes. -/
@[simp] theorem dawidLowerBound_empty [Fintype ι] [IsEmpty ι] (P : Measure Ω)
    (X Zobs : Ω → Bool) (Y : Ω → ι) :
    dawidLowerBound P X Zobs Y = 0 := by
  simp [dawidLowerBound_def]

/-- Dawid–Musio–Murtas stratified upper-bound defect
$\Gamma := \sum_y P(Y = y) \max(0, P(Z = 1 \mid X = 1, Y = y) - P(Z = 0 \mid X = 0, Y = y))$. -/
@[expose] noncomputable def dawidUpperDefect [Fintype ι] (P : Measure Ω) (X Zobs : Ω → Bool)
    (Y : Ω → ι) : ℝ :=
  ∑ y : ι, P.real {ω | Y ω = y} *
    max 0 ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | Zobs ω = true} -
      (P[|{ω | X ω = false ∧ Y ω = y}]).real {ω | Zobs ω = false})

/-- Definitional unfolding of `ProbabilityTheory.dawidUpperDefect`. -/
theorem dawidUpperDefect_def [Fintype ι] (P : Measure Ω) (X Zobs : Ω → Bool) (Y : Ω → ι) :
    dawidUpperDefect P X Zobs Y = ∑ y : ι, P.real {ω | Y ω = y} *
      max 0 ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | Zobs ω = true} -
        (P[|{ω | X ω = false ∧ Y ω = y}]).real {ω | Zobs ω = false}) := rfl

/-- Under the zero measure, `dawidUpperDefect` vanishes. -/
@[simp] theorem dawidUpperDefect_zero [Fintype ι] (X Zobs : Ω → Bool) (Y : Ω → ι) :
    dawidUpperDefect (0 : Measure Ω) X Zobs Y = 0 := by
  simp [dawidUpperDefect_def]

/-- Over an empty covariate type, `dawidUpperDefect` vanishes. -/
@[simp] theorem dawidUpperDefect_empty [Fintype ι] [IsEmpty ι] (P : Measure Ω)
    (X Zobs : Ω → Bool) (Y : Ω → ι) :
    dawidUpperDefect P X Zobs Y = 0 := by
  simp [dawidUpperDefect_def]

private lemma cond_fiber_cond_eq [IsFiniteMeasure P] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (X : Ω → Bool) (Y : Ω → ι) (hX : Measurable X)
    (hY : Measurable Y) (b : Bool) (y : ι) :
    (P[|{ω | Y ω = y}])[|{ω | X ω = b}] = P[|{ω | X ω = b ∧ Y ω = y}] := by
  have hYs : MeasurableSet {ω | Y ω = y} := hY (measurableSet_singleton y)
  have hXs : MeasurableSet {ω | X ω = b} := hX (measurableSet_singleton b)
  rw [cond_cond_eq_cond_inter hYs hXs]
  congr 1
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq, and_comm]

private lemma measure_inter_preimage_finset [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (Y : Ω → ι) (hY : Measurable Y) (s : Set Ω) (S : Finset ι) :
    P (s ∩ Y ⁻¹' (S : Set ι)) = ∑ y ∈ S, P (s ∩ {ω | Y ω = y}) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert y S hy ih =>
    have hYs : MeasurableSet {ω | Y ω = y} := hY (measurableSet_singleton y)
    have hsplit := measure_inter_add_sdiff (μ := P) (s ∩ Y ⁻¹' (insert y (S : Set ι))) hYs
    have hinter : (s ∩ Y ⁻¹' (insert y (S : Set ι))) ∩ {ω | Y ω = y} = s ∩ {ω | Y ω = y} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_insert_iff, mem_ofPred_eq]
      tauto
    have hdiff : (s ∩ Y ⁻¹' (insert y (S : Set ι))) \ {ω | Y ω = y} = s ∩ Y ⁻¹' (S : Set ι) := by
      ext ω
      simp only [mem_sdiff, mem_inter_iff, mem_preimage, mem_insert_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hs, hyS⟩, hne⟩
        rcases hyS with rfl | hmem
        · exact (hne rfl).elim
        · exact ⟨hs, hmem⟩
      · rintro ⟨hs, hmem⟩
        refine ⟨⟨hs, Or.inr hmem⟩, ?_⟩
        intro heq
        rw [heq] at hmem
        exact hy hmem
    rw [hinter, hdiff] at hsplit
    rw [Finset.coe_insert, ← hsplit, ih, Finset.sum_insert hy]

private lemma measureReal_eq_sum_fiber [IsFiniteMeasure P] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (Y : Ω → ι) (hY : Measurable Y) (s : Set Ω) :
    P.real s = ∑ y : ι, P.real {ω | Y ω = y} * (P[|{ω | Y ω = y}]).real s := by
  have hsum : P s = ∑ y : ι, P (s ∩ {ω | Y ω = y}) := by
    have huniv : s ∩ Y ⁻¹' ((Finset.univ : Finset ι) : Set ι) = s := by
      ext ω; simp
    conv_lhs => rw [← huniv]
    exact measure_inter_preimage_finset (P := P) Y hY s Finset.univ
  have hreal : P.real s = ∑ y : ι, P.real (s ∩ {ω | Y ω = y}) := by
    rw [Measure.real, hsum, ENNReal.toReal_sum (fun y _ ↦ measure_ne_top P _)]
    rfl
  rw [hreal]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hYs : MeasurableSet {ω | Y ω = y} := hY (measurableSet_singleton y)
  rw [cond_real_apply_eq_div hYs]
  by_cases hy : P {ω | Y ω = y} = 0
  · have hyr : P.real {ω | Y ω = y} = 0 := (measureReal_eq_zero_iff).mpr hy
    have hsyr : P.real (s ∩ {ω | Y ω = y}) = 0 :=
      (measureReal_eq_zero_iff).mpr (measure_mono_null Set.inter_subset_right hy)
    rw [hyr, zero_mul, hsyr]
  · have hyr : P.real {ω | Y ω = y} ≠ 0 := (measureReal_ne_zero_iff).mpr hy
    rw [Set.inter_comm {ω | Y ω = y} s, mul_div_cancel₀ _ hyr]

/-- **Dawid–Musio–Murtas (2017) stratified bounds under conditional exogeneity**: if `X` is
conditionally independent of `Z false` and `Z true` given each positive-probability stratum
`Y = y` and all `(X = b, Y = y)` cells on positive strata have nonzero probability, then
$\Delta \le \mathrm{PNS} \le \sum_y P(Y = y) P(Z = 1 \mid X = 1, Y = y) - \Gamma$. -/
theorem dawid_bounds_of_condExog [IsProbabilityMeasure P] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : Ω → Bool} {Z : Bool → Ω → Bool} {Y : Ω → ι}
    (hX : Measurable X) (hZ₀ : Measurable (Z false))
    (hY : Measurable Y)
    (hpos : ∀ b y, P {ω | Y ω = y} ≠ 0 → P {ω | X ω = b ∧ Y ω = y} ≠ 0)
    (hind₀ : ∀ y, P {ω | Y ω = y} ≠ 0 → IndepFun X (Z false) (P[|{ω | Y ω = y}]))
    (hind₁ : ∀ y, P {ω | Y ω = y} ≠ 0 → IndepFun X (Z true) (P[|{ω | Y ω = y}])) :
    dawidLowerBound P X (realizedOutcome X Z) Y ≤ probNecessitySufficiency P Z ∧
      probNecessitySufficiency P Z ≤
        (∑ y : ι, P.real {ω | Y ω = y} *
          (P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | realizedOutcome X Z ω = true}) -
          dawidUpperDefect P X (realizedOutcome X Z) Y := by
  have hsum : probNecessitySufficiency P Z =
      ∑ y : ι, P.real {ω | Y ω = y} *
        probNecessitySufficiency (P[|{ω | Y ω = y}]) Z := by
    rw [probNecessitySufficiency_def]
    exact measureReal_eq_sum_fiber Y hY _
  have hstrata : ∀ y ∈ Finset.univ,
      P.real {ω | Y ω = y} * max 0 ((P[|{ω | X ω = true ∧ Y ω = y}]).real
          {ω | realizedOutcome X Z ω = true} -
        (P[|{ω | X ω = false ∧ Y ω = y}]).real {ω | realizedOutcome X Z ω = true}) ≤
        P.real {ω | Y ω = y} * probNecessitySufficiency (P[|{ω | Y ω = y}]) Z ∧
      P.real {ω | Y ω = y} * probNecessitySufficiency (P[|{ω | Y ω = y}]) Z ≤
        P.real {ω | Y ω = y} * ((P[|{ω | X ω = true ∧ Y ω = y}]).real
            {ω | realizedOutcome X Z ω = true} -
          max 0 ((P[|{ω | X ω = true ∧ Y ω = y}]).real
              {ω | realizedOutcome X Z ω = true} -
            (P[|{ω | X ω = false ∧ Y ω = y}]).real
              {ω | realizedOutcome X Z ω = false})) := by
    intro y _
    by_cases hy : P {ω | Y ω = y} = 0
    · have hyr : P.real {ω | Y ω = y} = 0 := (measureReal_eq_zero_iff).mpr hy
      simp [hyr]
    · have : IsProbabilityMeasure (P[|{ω | Y ω = y}]) := cond_isProbabilityMeasure hy
      have hYs : MeasurableSet {ω | Y ω = y} := hY (measurableSet_singleton y)
      have hpos' (b : Bool) : (P[|{ω | Y ω = y}]) {ω | X ω = b} ≠ 0 := by
        rw [cond_apply hYs, mul_ne_zero_iff]
        refine ⟨ENNReal.inv_ne_zero.mpr (measure_ne_top P _), ?_⟩
        have heq : {ω | Y ω = y} ∩ {ω | X ω = b} = {ω | X ω = b ∧ Y ω = y} := by
          ext ω; simp [and_comm]
        rw [heq]
        exact hpos b y hy
      have htp := tianPearl_bounds_of_indepFun hX hZ₀ (hpos' false) (hpos' true)
        (hind₀ y hy) (hind₁ y hy)
      rw [cond_fiber_cond_eq X Y hX hY true y, cond_fiber_cond_eq X Y hX hY false y] at htp
      have hmin_eq : min ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | realizedOutcome X Z ω = true})
          ((P[|{ω | X ω = false ∧ Y ω = y}]).real {ω | realizedOutcome X Z ω = false}) =
          (P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | realizedOutcome X Z ω = true} -
            max 0 ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | realizedOutcome X Z ω = true} -
              (P[|{ω | X ω = false ∧ Y ω = y}]).real
                {ω | realizedOutcome X Z ω = false}) := by
        rw [min_def, max_def]
        split_ifs <;> linarith
      rw [hmin_eq] at htp
      exact ⟨mul_le_mul_of_nonneg_left htp.1 measureReal_nonneg,
        mul_le_mul_of_nonneg_left htp.2 measureReal_nonneg⟩
  rw [dawidLowerBound_def, dawidUpperDefect_def, hsum]
  constructor
  · exact Finset.sum_le_sum fun y hy ↦ (hstrata y hy).1
  · have hsum_sub :
        (∑ y : ι, P.real {ω | Y ω = y} *
          ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | realizedOutcome X Z ω = true} -
            max 0 ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | realizedOutcome X Z ω = true} -
              (P[|{ω | X ω = false ∧ Y ω = y}]).real
                {ω | realizedOutcome X Z ω = false}))) =
        (∑ y : ι, P.real {ω | Y ω = y} *
          (P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | realizedOutcome X Z ω = true}) -
          ∑ y : ι, P.real {ω | Y ω = y} *
            max 0 ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | realizedOutcome X Z ω = true} -
              (P[|{ω | X ω = false ∧ Y ω = y}]).real
                {ω | realizedOutcome X Z ω = false}) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← hsum_sub]
    exact Finset.sum_le_sum fun y hy ↦ (hstrata y hy).2

private lemma indepFun_cond_of_indepFun_prod [IsProbabilityMeasure P] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : Ω → Bool} {Y : Ω → ι} {W : Ω → Bool}
    (hY : Measurable Y)
    (hind : IndepFun X (fun ω ↦ (Y ω, W ω)) P) (y : ι) (hy : P {ω | Y ω = y} ≠ 0) :
    IndepFun X W (P[|{ω | Y ω = y}]) := by
  have hindXY : IndepFun X Y P := hind.comp measurable_id measurable_fst
  have hy_meas : MeasurableSet {ω | Y ω = y} := hY (measurableSet_singleton y)
  have : IsProbabilityMeasure (P[|{ω | Y ω = y}]) := cond_isProbabilityMeasure hy
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hLHS : (P[|{ω | Y ω = y}]) (X ⁻¹' s ∩ W ⁻¹' t) =
      (P {ω | Y ω = y})⁻¹ * (P (X ⁻¹' s) * P ({ω | Y ω = y} ∩ W ⁻¹' t)) := by
    rw [cond_apply hy_meas]
    have heq : {ω | Y ω = y} ∩ (X ⁻¹' s ∩ W ⁻¹' t) =
        X ⁻¹' s ∩ (fun ω ↦ (Y ω, W ω)) ⁻¹' ({y} ×ˢ t) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff]
      tauto
    have heq₂ : {ω | Y ω = y} ∩ W ⁻¹' t = (fun ω ↦ (Y ω, W ω)) ⁻¹' ({y} ×ˢ t) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff]
    rw [heq,
      hind.measure_inter_preimage_eq_mul s ({y} ×ˢ t) hs ((measurableSet_singleton y).prod ht),
      heq₂]
  have hXeq : (P[|{ω | Y ω = y}]) (X ⁻¹' s) = P (X ⁻¹' s) := by
    rw [cond_apply hy_meas, Set.inter_comm]
    have hmul : P (X ⁻¹' s ∩ Y ⁻¹' {y}) = P (X ⁻¹' s) * P (Y ⁻¹' {y}) :=
      hindXY.measure_inter_preimage_eq_mul s {y} hs (measurableSet_singleton y)
    have hYpre : Y ⁻¹' {y} = {ω | Y ω = y} := rfl
    rw [hYpre] at hmul
    rw [hmul, mul_comm (P (X ⁻¹' s)), ← mul_assoc, ENNReal.inv_mul_cancel hy (measure_ne_top P _),
      one_mul]
  rw [hLHS, hXeq, cond_apply hy_meas, mul_left_comm]

private lemma cond_fiber_real_eq_of_indepFun [IsProbabilityMeasure P] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : Ω → Bool} {Zobs : Ω → Bool} {Y : Ω → ι}
    (hX : Measurable X) (hY : Measurable Y)
    (b₁ b₂ : Bool) (hb₁ : P {ω | X ω = b₁} ≠ 0) (hindXY : IndepFun X Y P) :
    ∑ y : ι, P.real {ω | Y ω = y} *
        (P[|{ω | X ω = b₁ ∧ Y ω = y}]).real {ω | Zobs ω = b₂} =
      (P[|{ω | X ω = b₁}]).real {ω | Zobs ω = b₂} := by
  have : IsProbabilityMeasure (P[|{ω | X ω = b₁}]) := cond_isProbabilityMeasure hb₁
  rw [measureReal_eq_sum_fiber (P := P[|{ω | X ω = b₁}]) Y hY {ω | Zobs ω = b₂}]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hYcond : (P[|{ω | X ω = b₁}]).real {ω | Y ω = y} = P.real {ω | Y ω = y} := by
    have hXs : MeasurableSet {ω | X ω = b₁} := hX (measurableSet_singleton b₁)
    rw [cond_real_apply_eq_div hXs]
    have hmul := measureReal_inter_eq_mul_of_indepFun hindXY (measurableSet_singleton b₁)
      (measurableSet_singleton y)
    have hxpre : X ⁻¹' {b₁} = {ω | X ω = b₁} := rfl
    have hypre : Y ⁻¹' {y} = {ω | Y ω = y} := rfl
    rw [hxpre, hypre] at hmul
    rw [hmul, mul_div_cancel_left₀ _ ((measureReal_ne_zero_iff).mpr hb₁)]
  have hcc : (P[|{ω | X ω = b₁}])[|{ω | Y ω = y}] = P[|{ω | X ω = b₁ ∧ Y ω = y}] :=
    cond_cond_eq_cond_inter (hX (measurableSet_singleton b₁)) (hY (measurableSet_singleton y)) P
  rw [hYcond, hcc]

private lemma pos_inter_of_indepFun [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : Ω → Bool} {Y : Ω → ι}
    (hpos : ∀ b, P {ω | X ω = b} ≠ 0) (hind : IndepFun X Y P)
    (b : Bool) (y : ι) (hy : P {ω | Y ω = y} ≠ 0) : P {ω | X ω = b ∧ Y ω = y} ≠ 0 := by
  have heq : {ω | X ω = b ∧ Y ω = y} = X ⁻¹' {b} ∩ Y ⁻¹' {y} := rfl
  rw [heq, hind.measure_inter_preimage_eq_mul {b} {y} (measurableSet_singleton b)
    (measurableSet_singleton y)]
  exact mul_ne_zero (hpos b) hy

/-- **Dawid–Musio–Murtas (2017) stratified bounds under joint exogeneity** ($X \perp (Y, Z_b)$):
$\Delta \le \mathrm{PNS} \le P(Z = 1 \mid X = 1) - \Gamma$. -/
theorem dawid_bounds_of_exog [IsProbabilityMeasure P] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : Ω → Bool} {Z : Bool → Ω → Bool} {Y : Ω → ι}
    (hX : Measurable X) (hZ₀ : Measurable (Z false))
    (hY : Measurable Y) (hpos₀ : P {ω | X ω = false} ≠ 0) (hpos₁ : P {ω | X ω = true} ≠ 0)
    (hind₀ : IndepFun X (fun ω ↦ (Y ω, Z false ω)) P)
    (hind₁ : IndepFun X (fun ω ↦ (Y ω, Z true ω)) P) :
    dawidLowerBound P X (realizedOutcome X Z) Y ≤ probNecessitySufficiency P Z ∧
      probNecessitySufficiency P Z ≤
        (P[|{ω | X ω = true}]).real {ω | realizedOutcome X Z ω = true} -
          dawidUpperDefect P X (realizedOutcome X Z) Y := by
  have hindXY : IndepFun X Y P := hind₀.comp measurable_id measurable_fst
  have hpos_all : ∀ b, P {ω | X ω = b} ≠ 0 := fun b ↦ by cases b <;> assumption
  have hcb := dawid_bounds_of_condExog hX hZ₀ hY
    (pos_inter_of_indepFun hpos_all hindXY)
    (fun y hy ↦ indepFun_cond_of_indepFun_prod hY hind₀ y hy)
    (fun y hy ↦ indepFun_cond_of_indepFun_prod hY hind₁ y hy)
  have hsum := cond_fiber_real_eq_of_indepFun (Zobs := realizedOutcome X Z)
    hX hY true true hpos₁ hindXY
  rw [hsum] at hcb
  exact hcb

/-- **Containment (lower bound)**: under $X \perp Y$, the Dawid–Musio–Murtas lower bound is at
least the Tian–Pearl lower bound $\max(0, p_{11} - p_{10}) \le \Delta$. -/
theorem tianPearl_le_dawidLowerBound [IsProbabilityMeasure P] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : Ω → Bool} {Zobs : Ω → Bool} {Y : Ω → ι}
    (hX : Measurable X) (hY : Measurable Y)
    (hpos₀ : P {ω | X ω = false} ≠ 0) (hpos₁ : P {ω | X ω = true} ≠ 0)
    (hindXY : IndepFun X Y P) :
    max 0 ((P[|{ω | X ω = true}]).real {ω | Zobs ω = true} -
        (P[|{ω | X ω = false}]).real {ω | Zobs ω = true}) ≤
      dawidLowerBound P X Zobs Y := by
  rw [dawidLowerBound_def]
  refine max_le (Finset.sum_nonneg fun y _ ↦
      mul_nonneg measureReal_nonneg (le_max_left _ _)) ?_
  have h1 := cond_fiber_real_eq_of_indepFun (Zobs := Zobs) hX hY true true hpos₁ hindXY
  have h0 := cond_fiber_real_eq_of_indepFun (Zobs := Zobs) hX hY false true hpos₀ hindXY
  rw [← h1, ← h0, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) measureReal_nonneg

/-- **Containment (upper bound)**: under $X \perp Y$, the Dawid–Musio–Murtas upper bound is at
most the Tian–Pearl upper bound $p_{11} - \Gamma \le \min(p_{11}, p_{00})$. -/
theorem dawidUpper_le_tianPearl [IsProbabilityMeasure P] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : Ω → Bool} {Zobs : Ω → Bool} {Y : Ω → ι}
    (hX : Measurable X) (hY : Measurable Y)
    (hpos₀ : P {ω | X ω = false} ≠ 0) (hpos₁ : P {ω | X ω = true} ≠ 0)
    (hindXY : IndepFun X Y P) :
    (P[|{ω | X ω = true}]).real {ω | Zobs ω = true} - dawidUpperDefect P X Zobs Y ≤
      min ((P[|{ω | X ω = true}]).real {ω | Zobs ω = true})
        ((P[|{ω | X ω = false}]).real {ω | Zobs ω = false}) := by
  rw [dawidUpperDefect_def]
  have hΓ_nonneg : 0 ≤ ∑ y : ι, P.real {ω | Y ω = y} *
      max 0 ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | Zobs ω = true} -
        (P[|{ω | X ω = false ∧ Y ω = y}]).real {ω | Zobs ω = false}) :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg measureReal_nonneg (le_max_left _ _)
  refine le_min (sub_le_self _ hΓ_nonneg) ?_
  have h1 := cond_fiber_real_eq_of_indepFun (Zobs := Zobs) hX hY true true hpos₁ hindXY
  have h0 := cond_fiber_real_eq_of_indepFun (Zobs := Zobs) hX hY false false hpos₀ hindXY
  have hdiff : (P[|{ω | X ω = true}]).real {ω | Zobs ω = true} -
      (P[|{ω | X ω = false}]).real {ω | Zobs ω = false} =
      ∑ y : ι, P.real {ω | Y ω = y} *
        ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | Zobs ω = true} -
          (P[|{ω | X ω = false ∧ Y ω = y}]).real {ω | Zobs ω = false}) := by
    rw [← h1, ← h0, ← Finset.sum_sub_distrib]
    simp_rw [mul_sub]
  have hle : ∑ y : ι, P.real {ω | Y ω = y} *
      ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | Zobs ω = true} -
        (P[|{ω | X ω = false ∧ Y ω = y}]).real {ω | Zobs ω = false}) ≤
      ∑ y : ι, P.real {ω | Y ω = y} *
        max 0 ((P[|{ω | X ω = true ∧ Y ω = y}]).real {ω | Zobs ω = true} -
          (P[|{ω | X ω = false ∧ Y ω = y}]).real {ω | Zobs ω = false}) :=
    Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) measureReal_nonneg
  linarith

private noncomputable def dawidWitnessMeasure : Measure (Bool × Bool) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

private lemma dawidWitness_isProb : IsProbabilityMeasure dawidWitnessMeasure := by
  constructor
  rw [dawidWitnessMeasure, smul_apply, Measure.count_univ]
  have hcard : ENat.card (Bool × Bool) = 4 := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool]; rfl
  rw [hcard, ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma dawidWitnessMeasure_singleton (p : Bool × Bool) :
    dawidWitnessMeasure {p} = (4 : ℝ≥0∞)⁻¹ := by
  rw [dawidWitnessMeasure, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

private lemma dawidWitnessMeasure_real_singleton (p : Bool × Bool) :
    dawidWitnessMeasure.real {p} = 1 / 4 := by
  rw [Measure.real, dawidWitnessMeasure_singleton, ENNReal.toReal_inv]
  norm_num

private lemma dawidWitnessMeasure_prod (A B : Set Bool) :
    dawidWitnessMeasure (A ×ˢ B) = (4 : ℝ≥0∞)⁻¹ * (A.encard.toENNReal * B.encard.toENNReal) := by
  rw [dawidWitnessMeasure, smul_apply,
    Measure.count_apply (Set.to_countable (A ×ˢ B)).measurableSet,
    Set.encard_prod, ENat.toENNReal_mul, smul_eq_mul]

private lemma dawidWitness_real_fst (b : Bool) :
    dawidWitnessMeasure.real {p : Bool × Bool | p.1 = b} = 1 / 2 := by
  have : IsProbabilityMeasure dawidWitnessMeasure := dawidWitness_isProb
  have heq : {p : Bool × Bool | p.1 = b} = {(b, false)} ∪ {(b, true)} := by
    ext ⟨a, c⟩
    cases c <;> simp [eq_comm]
  rw [heq, measureReal_union (by simp) (measurableSet_singleton _),
    dawidWitnessMeasure_real_singleton, dawidWitnessMeasure_real_singleton]
  norm_num

private lemma dawidWitness_real_snd (y : Bool) :
    dawidWitnessMeasure.real {p : Bool × Bool | p.2 = y} = 1 / 2 := by
  have : IsProbabilityMeasure dawidWitnessMeasure := dawidWitness_isProb
  have heq : {p : Bool × Bool | p.2 = y} = {(false, y)} ∪ {(true, y)} := by
    ext ⟨a, c⟩
    cases a <;> simp [eq_comm]
  rw [heq, measureReal_union (by simp) (measurableSet_singleton _),
    dawidWitnessMeasure_real_singleton, dawidWitnessMeasure_real_singleton]
  norm_num

/-- **Non-degenerate witness of strict Dawid tightening**: on `Bool × Bool` with uniform product
distribution, `X = fst`, `Y = snd`, $Z_0 = Y$, and $Z_1 = \neg Y$, exogeneity holds, Tian–Pearl
bounds give $[0, 1/2]$, whereas Dawid's stratified bounds shrink to $[1/2, 1/2] = \{\mathrm{PNS}\}$.
-/
theorem exists_dawid_strictly_tighter_tianPearl :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Bool) (Z : Bool → Ω → Bool) (Y : Ω → Bool),
      Measurable X ∧ Measurable (Z false) ∧ Measurable (Z true) ∧ Measurable Y ∧
      P {ω | X ω = false} ≠ 0 ∧ P {ω | X ω = true} ≠ 0 ∧
      IndepFun X (fun ω ↦ (Y ω, Z false ω)) P ∧ IndepFun X (fun ω ↦ (Y ω, Z true ω)) P ∧
      max 0 ((P[|{ω | X ω = true}]).real {ω | realizedOutcome X Z ω = true} -
        (P[|{ω | X ω = false}]).real {ω | realizedOutcome X Z ω = true}) <
        dawidLowerBound P X (realizedOutcome X Z) Y ∧
      dawidLowerBound P X (realizedOutcome X Z) Y = probNecessitySufficiency P Z ∧
      probNecessitySufficiency P Z =
        (P[|{ω | X ω = true}]).real {ω | realizedOutcome X Z ω = true} -
          dawidUpperDefect P X (realizedOutcome X Z) Y := by
  have : IsProbabilityMeasure dawidWitnessMeasure := dawidWitness_isProb
  let X : Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool → Bool := Prod.snd
  let Z : Bool → Bool × Bool → Bool := fun b p ↦ if b then !p.2 else p.2
  let Zobs : Bool × Bool → Bool := realizedOutcome X Z
  have hXpos (b : Bool) : dawidWitnessMeasure {p | X p = b} ≠ 0 := by
    rw [← measureReal_ne_zero_iff (h := measure_ne_top _ _)]
    change dawidWitnessMeasure.real {p : Bool × Bool | p.1 = b} ≠ 0
    rw [dawidWitness_real_fst]
    norm_num
  have hind₀ : IndepFun X (fun p ↦ (Y p, Z false p)) dawidWitnessMeasure := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    let t' : Set Bool := {b : Bool | (b, b) ∈ t}
    have heqS : X ⁻¹' s = s ×ˢ Set.univ := by ext ⟨a, b⟩; simp [X]
    have heqT : (fun p ↦ (Y p, Z false p)) ⁻¹' t = Set.univ ×ˢ t' := by
      ext ⟨a, b⟩; simp [Y, Z, t']
    have heqI : X ⁻¹' s ∩ (fun p ↦ (Y p, Z false p)) ⁻¹' t = s ×ˢ t' := by
      rw [heqS, heqT]; ext ⟨a, b⟩; simp
    have hcardU : (Set.univ : Set Bool).encard.toENNReal = 2 := by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]; rfl
    rw [heqI, heqS, heqT, dawidWitnessMeasure_prod, dawidWitnessMeasure_prod,
      dawidWitnessMeasure_prod, hcardU]
    have hcancel : (4 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ * (2 * 2) = (4 : ℝ≥0∞)⁻¹ := by
      have h4 : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
      rw [h4, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    calc (4 : ℝ≥0∞)⁻¹ * (s.encard.toENNReal * t'.encard.toENNReal)
        = ((4 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ * (2 * 2)) *
            (s.encard.toENNReal * t'.encard.toENNReal) := by rw [hcancel]
      _ = (4 : ℝ≥0∞)⁻¹ * (s.encard.toENNReal * 2) *
            ((4 : ℝ≥0∞)⁻¹ * (2 * t'.encard.toENNReal)) := by ring
  have hind₁ : IndepFun X (fun p ↦ (Y p, Z true p)) dawidWitnessMeasure := by
    have hcomp : (fun p ↦ (Y p, Z true p)) =
        (fun yb : Bool × Bool ↦ (yb.1, !yb.2)) ∘ (fun p ↦ (Y p, Z false p)) := by
      ext p <;> simp [Z]
    rw [hcomp]
    exact hind₀.comp measurable_id Measurable.of_discrete
  have hpns : probNecessitySufficiency dawidWitnessMeasure Z = 1 / 2 := by
    have heq : {p : Bool × Bool | Z true p = true ∧ Z false p = false} = {p | p.2 = false} := by
      ext ⟨a, b⟩; cases b <;> simp [Z]
    rw [probNecessitySufficiency_def, heq, dawidWitness_real_snd false]
  have hp₁₁ : (dawidWitnessMeasure[|{p | X p = true}]).real {p | Zobs p = true} = 1 / 2 := by
    rw [cond_real_apply_eq_div (Set.to_countable {p : Bool × Bool | X p = true}).measurableSet]
    change dawidWitnessMeasure.real ({p : Bool × Bool | p.1 = true} ∩ {p | Zobs p = true}) /
      dawidWitnessMeasure.real {p : Bool × Bool | p.1 = true} = 1 / 2
    have hinter : {p : Bool × Bool | p.1 = true} ∩ {p | Zobs p = true} = {(true, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [X, Z, Zobs, realizedOutcome_apply]
    rw [hinter, dawidWitnessMeasure_real_singleton, dawidWitness_real_fst true]
    norm_num
  have hp₁₀ : (dawidWitnessMeasure[|{p | X p = false}]).real {p | Zobs p = true} = 1 / 2 := by
    rw [cond_real_apply_eq_div (Set.to_countable {p : Bool × Bool | X p = false}).measurableSet]
    change dawidWitnessMeasure.real ({p : Bool × Bool | p.1 = false} ∩ {p | Zobs p = true}) /
      dawidWitnessMeasure.real {p : Bool × Bool | p.1 = false} = 1 / 2
    have hinter : {p : Bool × Bool | p.1 = false} ∩ {p | Zobs p = true} = {(false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [X, Z, Zobs, realizedOutcome_apply]
    rw [hinter, dawidWitnessMeasure_real_singleton, dawidWitness_real_fst false]
    norm_num
  have hcell (x y z : Bool) :
      (dawidWitnessMeasure[|{p | X p = x ∧ Y p = y}]).real {p | Zobs p = z} =
        if (if x then !y else y) = z then 1 else 0 := by
    have hxy : {p : Bool × Bool | X p = x ∧ Y p = y} = {(x, y)} := by
      ext ⟨a, b⟩; simp [X, Y, Prod.ext_iff]
    rw [cond_real_apply_eq_div
      (Set.to_countable {p : Bool × Bool | X p = x ∧ Y p = y}).measurableSet, hxy]
    by_cases hz : (if x then !y else y) = z
    · have hinter : {(x, y)} ∩ {p : Bool × Bool | Zobs p = z} = {(x, y)} := by
        ext ⟨a, b⟩
        simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, Prod.ext_iff]
        constructor
        · exact fun h ↦ h.1
        · rintro ⟨rfl, rfl⟩
          refine ⟨⟨rfl, rfl⟩, ?_⟩
          simpa [Zobs, X, Z, realizedOutcome_apply] using hz
      rw [hinter, ite_eq_left_iff.mpr (fun h ↦ (h hz).elim), div_self]
      rw [dawidWitnessMeasure_real_singleton]
      norm_num
    · have hinter : {(x, y)} ∩ {p : Bool × Bool | Zobs p = z} = ∅ := by
        ext ⟨a, b⟩
        simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, Prod.ext_iff,
          mem_empty_iff_false, iff_false, not_and]
        rintro ⟨rfl, rfl⟩
        simpa [Zobs, X, Z, realizedOutcome_apply] using hz
      rw [hinter, ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), measureReal_empty, zero_div]
  have hΔ : dawidLowerBound dawidWitnessMeasure X Zobs Y = 1 / 2 := by
    rw [dawidLowerBound_def, Fintype.sum_bool, dawidWitness_real_snd true,
      dawidWitness_real_snd false]
    rw [hcell true true true, hcell false true true, hcell true false true,
      hcell false false true]
    norm_num
  have hΓ : dawidUpperDefect dawidWitnessMeasure X Zobs Y = 0 := by
    rw [dawidUpperDefect_def, Fintype.sum_bool, dawidWitness_real_snd true,
      dawidWitness_real_snd false]
    rw [hcell true true true, hcell false true false, hcell true false true,
      hcell false false false]
    norm_num
  refine ⟨Bool × Bool, inferInstance, dawidWitnessMeasure, inferInstance, X, Z, Y,
    measurable_fst, Measurable.of_discrete, Measurable.of_discrete, measurable_snd,
    hXpos false, hXpos true, hind₀, hind₁, ?_, ?_, ?_⟩
  · rw [hp₁₁, hp₁₀, hΔ]; norm_num
  · rw [hΔ, hpns]
  · rw [hpns, hp₁₁, hΓ]; norm_num

end DawidBounds

end

end ProbabilityTheory
