module

public import PaperLib.Statistics.MultipleTesting.EValue
public import PaperLib.Statistics.MultipleTesting.StepUp

import PaperLib.Statistics.MultipleTesting.BenjaminiHochberg
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Bonferroni Procedure, Family-Wise Error Rate Control, and Step-Up Domination

Reusable multiple-testing theory for the single-step Bonferroni procedure, family-wise error rate
(`Statistics.fwer`) Boole union-bound control, deterministic and probabilistic power domination of
Bonferroni by the Benjamini--Hochberg linear step-up procedure, asymptotic full-discovery
consistency of both procedures, and concrete `[Nontrivial]` separation witnesses on `Fin 2`.

1. **Bonferroni critical threshold and rejection set**: `Statistics.bonferroniThreshold` and
   `Statistics.bonferroniRejectionSet`, their `[0, 1]` bounds, identification with the first
   Benjamini--Hochberg critical value `bhThreshold ι α 1`, monotonicity in the target level,
   antitone dependence in `p`-values, and measurability.
2. **Family-wise error rate (`FWER`) and Bonferroni control**: characterization
   `Statistics.fwer_eq_measureReal_exists_trueNulls` and Boole's union-bound control
   `Statistics.fwer_bonferroniRejectionSet_le` (`FWER ≤ α`, holding even when `#ι = 0`).
3. **Power domination by Benjamini--Hochberg and asymptotic full-discovery consistency**:
   pointwise inclusion `bonferroniRejectionSet α p ⊆ bhRejectionSet α p` for `0 ≤ α`, comparisons
   for `trueDiscoveries`, `falseNonDiscoveries`, `fnp`, `fnr`, `fwer`, and simultaneous subset
   discovery probabilities, Boole's upper bound on missed-target probability, explicit lower
   bounds `1 - ∑ i ∈ T, μ.real {x | bonferroniThreshold ι α < P i x}` for full recovery of `T`,
   and convergence to `1` along `Filter.atTop` for indexed sequences of probability models.
4. **Non-vacuity and strict separation witnesses on `Fin 2`**: deterministic strict inclusion
   `bonferroniRejectionSet (1 / 2) p = ∅ ⊂ Finset.univ = bhRejectionSet (1 / 2) p` for
   `p = ![3 / 10, 4 / 10]`, and probabilistic FWER separation witnesses under product uniform
   measures.

## Main declarations

- `Statistics.bonferroniThreshold`, `Statistics.bonferroniThreshold_eq_bhThreshold_one`,
  `Statistics.bonferroniThreshold_le_bhThreshold`.
- `Statistics.bonferroniRejectionSet`, `Statistics.mem_bonferroniRejectionSet_iff`,
  `Statistics.bonferroniRejectionSet_mono_level`,
  `Statistics.bonferroniRejectionSet_anti_pvalues`,
  `Statistics.measurable_bonferroniRejectionSet`.
- `Statistics.fwer_eq_measureReal_exists_trueNulls`,
  `Statistics.fwer_bonferroniRejectionSet_le_card_div`,
  `Statistics.fwer_bonferroniRejectionSet_le`.
- `Statistics.bonferroniRejectionSet_subset_bhRejectionSet`,
  `Statistics.trueDiscoveries_bonferroni_le_bh`,
  `Statistics.falseNonDiscoveries_bh_le_bonferroni`,
  `Statistics.prob_subset_bonferroniRejectionSet_le_bh`,
  `Statistics.prob_exists_notMem_bonferroniRejectionSet_le_sum`,
  `Statistics.prob_subset_bonferroniRejectionSet_ge_one_sub_sum`,
  `Statistics.prob_subset_bhRejectionSet_ge_one_sub_sum`,
  `Statistics.tendsto_prob_subset_bonferroniRejectionSet_one`,
  `Statistics.tendsto_prob_subset_bhRejectionSet_one`,
  `Statistics.tendsto_prob_subset_bonferroniRejectionSet_one_const`,
  `Statistics.tendsto_prob_subset_bhRejectionSet_one_const`.
- `Statistics.bonferroniWitness_strict_subset`,
  `Statistics.exists_fwer_bonferroni_le_and_lt_bh`.

## References

* G. Marrelec, A. Giron, *Inferring the finest pattern of mutual independence from data*,
  arXiv:2306.12984 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set PaperLib.Statistics
open scoped Finset Topology

namespace Statistics

/-! ### Bonferroni threshold and single-step rejection set -/

section BonferroniProcedure

variable {ι : Type*}

/-- The single-step Bonferroni critical threshold `α / #ι` at target level `α` on a finite
hypothesis index type `ι`. -/
noncomputable def bonferroniThreshold (ι : Type*) [Fintype ι] (α : ℝ) : ℝ :=
  α / (Fintype.card ι : ℝ)

/-- Definitional equality for `bonferroniThreshold`. -/
theorem bonferroniThreshold_def (ι : Type*) [Fintype ι] (α : ℝ) :
    bonferroniThreshold ι α = α / (Fintype.card ι : ℝ) := by rfl

/-- For nonnegative level `α`, the Bonferroni threshold `α / #ι` is nonnegative. -/
theorem bonferroniThreshold_nonneg (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ bonferroniThreshold ι α := by
  rw [bonferroniThreshold_def]
  positivity

/-- For `α ≤ 1`, the Bonferroni threshold `α / #ι` is at most `1` (including when `#ι = 0`, where
`α / 0 = 0 ≤ 1`). -/
theorem bonferroniThreshold_le_one (ι : Type*) [Fintype ι] {α : ℝ} (hα : α ≤ 1) :
    bonferroniThreshold ι α ≤ 1 := by
  rw [bonferroniThreshold_def]
  by_cases h0 : Fintype.card ι = 0
  · simp [h0]
  · have hpos : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_one (by positivity)]
    exact hα.trans hpos

/-- The Bonferroni threshold is monotone in the target level `α`. -/
theorem bonferroniThreshold_mono (ι : Type*) [Fintype ι] {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    bonferroniThreshold ι α₁ ≤ bonferroniThreshold ι α₂ :=
  div_le_div_of_nonneg_right hα (Nat.cast_nonneg _)

/-- The Bonferroni threshold coincides with the initial Benjamini--Hochberg critical value
`bhThreshold ι α 1`. -/
theorem bonferroniThreshold_eq_bhThreshold_one (ι : Type*) [Fintype ι] (α : ℝ) :
    bonferroniThreshold ι α = bhThreshold ι α 1 := by
  rw [bonferroniThreshold_def, bhThreshold_def, Nat.cast_one, mul_one]

/-- For `1 ≤ k` and `0 ≤ α`, the Bonferroni threshold `α / #ι` is bounded above by the `k`-th
Benjamini--Hochberg critical threshold `α * k / #ι`. -/
theorem bonferroniThreshold_le_bhThreshold (ι : Type*) [Fintype ι] {α : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hα : 0 ≤ α) :
    bonferroniThreshold ι α ≤ bhThreshold ι α k := by
  rw [bonferroniThreshold_eq_bhThreshold_one]
  exact monotone_bhThreshold ι hα hk

/-- The single-step Bonferroni rejection set `{i : ι | p i ≤ α / #ι}` for `p`-values `p : ι → ℝ`
at target level `α`. -/
noncomputable def bonferroniRejectionSet [Fintype ι] (α : ℝ) (p : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ p i ≤ bonferroniThreshold ι α) (Classical.decPred _) Finset.univ

/-- Definitional equality for `bonferroniRejectionSet`. -/
theorem bonferroniRejectionSet_def [Fintype ι] (α : ℝ) (p : ι → ℝ) :
    bonferroniRejectionSet α p =
      @Finset.filter ι (fun i ↦ p i ≤ bonferroniThreshold ι α) (Classical.decPred _)
        Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_bonferroniRejectionSet_iff [Fintype ι] (α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ bonferroniRejectionSet α p ↔ p i ≤ bonferroniThreshold ι α := by
  simp [bonferroniRejectionSet_def]

/-- The Bonferroni rejection set is monotone in the target level `α`. -/
theorem bonferroniRejectionSet_mono_level [Fintype ι] {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (p : ι → ℝ) :
    bonferroniRejectionSet α₁ p ⊆ bonferroniRejectionSet α₂ p := by
  intro i hi
  rw [mem_bonferroniRejectionSet_iff] at hi ⊢
  exact hi.trans (bonferroniThreshold_mono ι hα)

/-- The Bonferroni rejection set is antitone in the `p`-value vector. -/
theorem bonferroniRejectionSet_anti_pvalues [Fintype ι] (α : ℝ) {p q : ι → ℝ}
    (hpq : ∀ i, p i ≤ q i) :
    bonferroniRejectionSet α q ⊆ bonferroniRejectionSet α p := by
  intro i hi
  rw [mem_bonferroniRejectionSet_iff] at hi ⊢
  exact (hpq i).trans hi

/-- The Bonferroni rejection set is measurable whenever each coordinate `p`-value is
measurable. -/
theorem measurable_bonferroniRejectionSet {𝒳 : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (α : ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ bonferroniRejectionSet α (fun i ↦ P i x) := by
  rw [measurable_finset_iff]
  intro i
  refine measurableSet_setOfPred.mp ?_
  have h_eq : {x | i ∈ bonferroniRejectionSet α (fun j ↦ P j x)} =
      {x | P i x ≤ bonferroniThreshold ι α} := by
    ext x
    simp
  rw [h_eq]
  exact measurableSet_le (hP i) measurable_const

end BonferroniProcedure

/-! ### Family-wise error rate (`FWER`) and Bonferroni control -/

section FamilyWiseErrorRate

variable {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]

/-- The family-wise error rate equals the real measure of the event that at least one true null
hypothesis belongs to `Shat x`. -/
theorem fwer_eq_measureReal_exists_trueNulls (H : ι → Set (Measure 𝒳))
    (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    fwer H μ Shat = μ.real {x | ∃ i ∈ trueNulls H μ, i ∈ Shat x} := by
  classical
  rw [fwer_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Finset.Nonempty, Finset.mem_inter]
  exact ⟨fun ⟨i, hiS, hi0⟩ ↦ ⟨i, hi0, hiS⟩, fun ⟨i, hi0, hiS⟩ ↦ ⟨i, hiS, hi0⟩⟩

/-- Sharp Bonferroni family-wise error rate bound: under a finite measure `μ`, when every true
null `p`-value satisfies `μ.real {x | P i x ≤ α / #ι} ≤ α / #ι`, the Bonferroni rejection rule
satisfies `fwer ≤ #(trueNulls H μ) * (α / #ι)`. -/
theorem fwer_bonferroniRejectionSet_le_card_div (H : ι → Set (Measure 𝒳))
    (μ : Measure 𝒳) [IsFiniteMeasure μ] {α : ℝ} (P : ι → 𝒳 → ℝ)
    (hP_null : ∀ i ∈ trueNulls H μ,
      μ.real {x | P i x ≤ bonferroniThreshold ι α} ≤ bonferroniThreshold ι α) :
    fwer H μ (fun x ↦ bonferroniRejectionSet α (fun i ↦ P i x)) ≤
      (#(trueNulls H μ) : ℝ) * bonferroniThreshold ι α := by
  rw [fwer_eq_measureReal_exists_trueNulls]
  have hunion :
      {x | ∃ i ∈ trueNulls H μ, i ∈ bonferroniRejectionSet α (fun j ↦ P j x)} =
        ⋃ i ∈ trueNulls H μ, {x | P i x ≤ bonferroniThreshold ι α} := by
    ext x
    simp
  rw [hunion]
  have h_enn :
      μ (⋃ i ∈ trueNulls H μ, {x | P i x ≤ bonferroniThreshold ι α}) ≤
        ∑ i ∈ trueNulls H μ, μ {x | P i x ≤ bonferroniThreshold ι α} :=
    measure_biUnion_finset_le (trueNulls H μ) _
  have h_real :
      μ.real (⋃ i ∈ trueNulls H μ, {x | P i x ≤ bonferroniThreshold ι α}) ≤
        ∑ i ∈ trueNulls H μ, μ.real {x | P i x ≤ bonferroniThreshold ι α} := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _) h_enn).trans_eq ?_
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
    rfl
  calc
    μ.real (⋃ i ∈ trueNulls H μ, {x | P i x ≤ bonferroniThreshold ι α})
      ≤ ∑ i ∈ trueNulls H μ, μ.real {x | P i x ≤ bonferroniThreshold ι α} := h_real
    _ ≤ ∑ _i ∈ trueNulls H μ, bonferroniThreshold ι α :=
        Finset.sum_le_sum fun i hi ↦ hP_null i hi
    _ = (#(trueNulls H μ) : ℝ) * bonferroniThreshold ι α := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Bonferroni FWER control**: for any finite measure `μ`, target level `0 ≤ α`, and family of
null hypotheses `H` whose true null `p`-values satisfy the marginal super-uniformity condition at
`bonferroniThreshold ι α`, the Bonferroni rejection rule controls `fwer` at level `α` (including
when `Fintype.card ι = 0`). -/
theorem fwer_bonferroniRejectionSet_le (H : ι → Set (Measure 𝒳))
    (μ : Measure 𝒳) [IsFiniteMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ}
    (hP_null : ∀ i ∈ trueNulls H μ,
      μ.real {x | P i x ≤ bonferroniThreshold ι α} ≤ bonferroniThreshold ι α) :
    fwer H μ (fun x ↦ bonferroniRejectionSet α (fun i ↦ P i x)) ≤ α := by
  refine (fwer_bonferroniRejectionSet_le_card_div H μ P hP_null).trans ?_
  rw [bonferroniThreshold_def]
  by_cases h0 : Fintype.card ι = 0
  · simp [h0, hα]
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hle : (#(trueNulls H μ) : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Finset.card_le_univ (trueNulls H μ)
    calc
      (#(trueNulls H μ) : ℝ) * (α / (Fintype.card ι : ℝ))
        = α * ((#(trueNulls H μ) : ℝ) / (Fintype.card ι : ℝ)) := by ring
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr hle) hα
      _ = α := mul_one α

end FamilyWiseErrorRate

/-! ### Power domination of Bonferroni by Benjamini--Hochberg and asymptotic consistency -/

section PowerDomination

variable {ι : Type*}

/-- **Pointwise step-up domination over Bonferroni**: for any nonnegative level `α`, every
hypothesis rejected by the Bonferroni procedure is also rejected by the Benjamini--Hochberg
step-up procedure. -/
theorem bonferroniRejectionSet_subset_bhRejectionSet [Fintype ι] {α : ℝ} (hα : 0 ≤ α)
    (p : ι → ℝ) :
    bonferroniRejectionSet α p ⊆ bhRejectionSet α p := by
  intro i hi
  rw [mem_bonferroniRejectionSet_iff] at hi
  have h1le_card : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard1 : 1 ≤ #(Finset.univ.filter fun j ↦ p j ≤ bhThreshold ι α 1) := by
    refine Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    rwa [← bonferroniThreshold_eq_bhThreshold_one]
  have hk_ge : 1 ≤ bhCount α p := by
    rw [bhCount_def]
    exact le_stepUpCount_of_le_card_filter (bhThreshold ι α) p le_rfl h1le_card hcard1
  rw [bhRejectionSet_def, mem_stepUpSet_iff, ← bhCount_def]
  exact ⟨lt_of_lt_of_le Nat.zero_lt_one hk_ge,
    hi.trans (bonferroniThreshold_le_bhThreshold ι hk_ge hα)⟩

section DiscoveryComparisons

variable {𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]

/-- Benjamini--Hochberg makes at least as many true discoveries as Bonferroni at every nonnegative
level `α`. -/
theorem trueDiscoveries_bonferroni_le_bh (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    trueDiscoveries H μ (bonferroniRejectionSet α p) ≤
      trueDiscoveries H μ (bhRejectionSet α p) :=
  trueDiscoveries_mono H μ (bonferroniRejectionSet_subset_bhRejectionSet hα p)

/-- Benjamini--Hochberg incurs at most as many false non-discoveries (missed alternatives) as
Bonferroni at every nonnegative level `α`. -/
theorem falseNonDiscoveries_bh_le_bonferroni (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    falseNonDiscoveries H μ (bhRejectionSet α p) ≤
      falseNonDiscoveries H μ (bonferroniRejectionSet α p) :=
  falseNonDiscoveries_anti H μ (bonferroniRejectionSet_subset_bhRejectionSet hα p)

/-- Benjamini--Hochberg has pointwise smaller or equal false non-discovery proportion (`FNP`) than
Bonferroni at every nonnegative level `α`. -/
theorem fnp_bh_le_bonferroni (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    fnp H μ (bhRejectionSet α p) ≤ fnp H μ (bonferroniRejectionSet α p) :=
  fnp_anti H μ (bonferroniRejectionSet_subset_bhRejectionSet hα p)

/-- Under a finite measure and measurable `p`-values, Benjamini--Hochberg has smaller or equal
false negative rate (`FNR`) than Bonferroni for `0 ≤ α`. -/
theorem fnr_bh_le_bonferroni (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsFiniteMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    fnr H μ (fun x ↦ bhRejectionSet α (fun i ↦ P i x)) ≤
      fnr H μ (fun x ↦ bonferroniRejectionSet α (fun i ↦ P i x)) := by
  rw [fnr_def, fnr_def]
  exact integral_mono (integrable_fnp_comp H μ (measurable_bhRejectionSet α hP))
    (integrable_fnp_comp H μ (measurable_bonferroniRejectionSet α hP))
    fun x ↦ fnp_bh_le_bonferroni H μ hα (fun i ↦ P i x)

omit [DecidableEq ι] in
/-- Under a finite measure, the family-wise error rate of Bonferroni is at most that of
Benjamini--Hochberg for `0 ≤ α`. -/
theorem fwer_bonferroni_le_bh (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsFiniteMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) (P : ι → 𝒳 → ℝ) :
    fwer H μ (fun x ↦ bonferroniRejectionSet α (fun i ↦ P i x)) ≤
      fwer H μ (fun x ↦ bhRejectionSet α (fun i ↦ P i x)) :=
  fwer_mono H μ fun x ↦ bonferroniRejectionSet_subset_bhRejectionSet hα (fun i ↦ P i x)

end DiscoveryComparisons

section SubsetRecoveryAndConsistency

variable [Fintype ι]

private theorem tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Under any finite measure `μ` and nonnegative level `α`, the probability that Bonferroni
simultaneously rejects a target subset `T` is bounded above by the probability that
Benjamini--Hochberg simultaneously rejects `T`. -/
theorem prob_subset_bonferroniRejectionSet_le_bh {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    (P : ι → 𝒳 → ℝ) (T : Finset ι) :
    μ.real {x | T ⊆ bonferroniRejectionSet α (fun i ↦ P i x)} ≤
      μ.real {x | T ⊆ bhRejectionSet α (fun i ↦ P i x)} :=
  measureReal_mono fun x hx ↦ hx.trans (bonferroniRejectionSet_subset_bhRejectionSet hα _)

/-- Boole's union bound on the probability that Bonferroni misses at least one hypothesis in `T`:
under a finite measure `μ`,
`μ.real {x | ∃ i ∈ T, i ∉ bonferroniRejectionSet α (P · x)} ≤ ∑ i ∈ T, μ.real {P i > α / #ι}`. -/
theorem prob_exists_notMem_bonferroniRejectionSet_le_sum {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] (α : ℝ) (P : ι → 𝒳 → ℝ) (T : Finset ι) :
    μ.real {x | ∃ i ∈ T, i ∉ bonferroniRejectionSet α (fun j ↦ P j x)} ≤
      ∑ i ∈ T, μ.real {x | bonferroniThreshold ι α < P i x} := by
  have hunion :
      {x | ∃ i ∈ T, i ∉ bonferroniRejectionSet α (fun j ↦ P j x)} =
        ⋃ i ∈ T, {x | bonferroniThreshold ι α < P i x} := by
    ext x
    simp [not_le]
  rw [hunion, measureReal_def]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
    (measure_biUnion_finset_le T _)).trans_eq ?_
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  rfl

/-- Under a probability measure `μ`, the probability that Bonferroni simultaneously rejects every
hypothesis in `T` is at least `1 - ∑ i ∈ T, μ.real {x | bonferroniThreshold ι α < P i x}`. -/
theorem prob_subset_bonferroniRejectionSet_ge_one_sub_sum {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (α : ℝ)
    (P : ι → 𝒳 → ℝ) (T : Finset ι) :
    1 - ∑ i ∈ T, μ.real {x | bonferroniThreshold ι α < P i x} ≤
      μ.real {x | T ⊆ bonferroniRejectionSet α (fun i ↦ P i x)} := by
  let A : Set 𝒳 := {x | T ⊆ bonferroniRejectionSet α (fun i ↦ P i x)}
  let B : Set 𝒳 := {x | ∃ i ∈ T, i ∉ bonferroniRejectionSet α (fun i ↦ P i x)}
  have huniv : A ∪ B = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_ofPred_eq]
    by_cases hx : T ⊆ bonferroniRejectionSet α (fun i ↦ P i x)
    · exact Or.inl hx
    · rw [Finset.not_subset] at hx
      exact Or.inr hx
  have h1 : (1 : ℝ) ≤ μ.real A + μ.real B := by
    calc
      (1 : ℝ) = μ.real (Set.univ : Set 𝒳) := by simp
      _ = μ.real (A ∪ B) := by rw [huniv]
      _ ≤ μ.real A + μ.real B := measureReal_union_le A B
  have hB : μ.real B ≤ ∑ i ∈ T, μ.real {x | bonferroniThreshold ι α < P i x} :=
    prob_exists_notMem_bonferroniRejectionSet_le_sum α P T
  change 1 - ∑ i ∈ T, μ.real {x | bonferroniThreshold ι α < P i x} ≤ μ.real A
  linarith

/-- Under a probability measure `μ` and nonnegative level `α`, the probability that
Benjamini--Hochberg simultaneously rejects every hypothesis in `T` is at least
`1 - ∑ i ∈ T, μ.real {x | bonferroniThreshold ι α < P i x}`. -/
theorem prob_subset_bhRejectionSet_ge_one_sub_sum {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    (P : ι → 𝒳 → ℝ) (T : Finset ι) :
    1 - ∑ i ∈ T, μ.real {x | bonferroniThreshold ι α < P i x} ≤
      μ.real {x | T ⊆ bhRejectionSet α (fun i ↦ P i x)} :=
  (prob_subset_bonferroniRejectionSet_ge_one_sub_sum α P T).trans
    (prob_subset_bonferroniRejectionSet_le_bh hα P T)

/-- **Asymptotic full-discovery consistency for Bonferroni**: for an indexed sequence of
probability spaces `(𝒳 k, μ k)` and `p`-value families `P k : ι → 𝒳 k → ℝ`, if for every `i ∈ T`
the tail probability `(μ k).real {x | bonferroniThreshold ι α < P k i x}` tends to `0` along
`atTop`, then `(μ k).real {x | T ⊆ bonferroniRejectionSet α (P k · x)}` tends to `1`. -/
theorem tendsto_prob_subset_bonferroniRejectionSet_one
    {𝒳 : ℕ → Type*} [∀ k, MeasurableSpace (𝒳 k)]
    {μ : ∀ k, Measure (𝒳 k)} [∀ k, IsProbabilityMeasure (μ k)]
    (P : ∀ k, ι → 𝒳 k → ℝ) (T : Finset ι) (α : ℝ)
    (htail : ∀ i ∈ T,
      Tendsto (fun k ↦ (μ k).real {x | bonferroniThreshold ι α < P k i x}) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (μ k).real {x | T ⊆ bonferroniRejectionSet α (fun i ↦ P k i x)})
      atTop (𝓝 1) := by
  have hsum : Tendsto (fun k ↦ ∑ i ∈ T, (μ k).real {x | bonferroniThreshold ι α < P k i x})
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero T htail
  have hlow : Tendsto (fun k ↦ 1 - ∑ i ∈ T, (μ k).real {x | bonferroniThreshold ι α < P k i x})
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun k ↦ prob_subset_bonferroniRejectionSet_ge_one_sub_sum α (P k) T)
    (fun k ↦ (measureReal_mono (Set.subset_univ _)).trans_eq (by simp))

/-- **Asymptotic full-discovery consistency for Benjamini--Hochberg**: under the same
coordinatewise Bonferroni-threshold consistency assumption on `T` for `0 ≤ α`, the probability
`(μ k).real {x | T ⊆ bhRejectionSet α (P k · x)}` tends to `1` along `atTop`. -/
theorem tendsto_prob_subset_bhRejectionSet_one
    {𝒳 : ℕ → Type*} [∀ k, MeasurableSpace (𝒳 k)]
    {μ : ∀ k, Measure (𝒳 k)} [∀ k, IsProbabilityMeasure (μ k)]
    (P : ∀ k, ι → 𝒳 k → ℝ) (T : Finset ι) {α : ℝ} (hα : 0 ≤ α)
    (htail : ∀ i ∈ T,
      Tendsto (fun k ↦ (μ k).real {x | bonferroniThreshold ι α < P k i x}) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (μ k).real {x | T ⊆ bhRejectionSet α (fun i ↦ P k i x)})
      atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_prob_subset_bonferroniRejectionSet_one P T α htail) tendsto_const_nhds
    (fun k ↦ prob_subset_bonferroniRejectionSet_le_bh hα (P k) T)
    (fun k ↦ (measureReal_mono (Set.subset_univ _)).trans_eq (by simp))

/-- Same-space specialization of `tendsto_prob_subset_bonferroniRejectionSet_one` on a fixed
measurable space `𝒳` equipped with a sequence of probability measures `μ : ℕ → Measure 𝒳`. -/
theorem tendsto_prob_subset_bonferroniRejectionSet_one_const
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : ℕ → Measure 𝒳} [∀ k, IsProbabilityMeasure (μ k)]
    (P : ℕ → ι → 𝒳 → ℝ) (T : Finset ι) (α : ℝ)
    (htail : ∀ i ∈ T,
      Tendsto (fun k ↦ (μ k).real {x | bonferroniThreshold ι α < P k i x}) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (μ k).real {x | T ⊆ bonferroniRejectionSet α (fun i ↦ P k i x)})
      atTop (𝓝 1) :=
  tendsto_prob_subset_bonferroniRejectionSet_one (𝒳 := fun _ ↦ 𝒳) P T α htail

/-- Same-space specialization of `tendsto_prob_subset_bhRejectionSet_one` on a fixed measurable
space `𝒳` equipped with a sequence of probability measures `μ : ℕ → Measure 𝒳`. -/
theorem tendsto_prob_subset_bhRejectionSet_one_const
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : ℕ → Measure 𝒳} [∀ k, IsProbabilityMeasure (μ k)]
    (P : ℕ → ι → 𝒳 → ℝ) (T : Finset ι) {α : ℝ} (hα : 0 ≤ α)
    (htail : ∀ i ∈ T,
      Tendsto (fun k ↦ (μ k).real {x | bonferroniThreshold ι α < P k i x}) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (μ k).real {x | T ⊆ bhRejectionSet α (fun i ↦ P k i x)})
      atTop (𝓝 1) :=
  tendsto_prob_subset_bhRejectionSet_one (𝒳 := fun _ ↦ 𝒳) P T hα htail

end SubsetRecoveryAndConsistency

end PowerDomination

/-! ### Concrete `[Nontrivial]` non-vacuity and strict separation witnesses on `Fin 2` -/

section Witnesses

/-- Deterministic strict power separation on `Fin 2`: at target level `α = 1 / 2` with `p`-values
`p = ![3 / 10, 4 / 10]`, Bonferroni rejects `∅` (since both `p`-values exceed `1 / 4`), whereas
Benjamini--Hochberg rejects `Finset.univ` (since both `p`-values are at most `1 / 2`). -/
theorem bonferroniWitness_strict_subset :
    let p : Fin 2 → ℝ := ![3 / 10, 4 / 10]
    Nontrivial (Fin 2) ∧
      bonferroniRejectionSet (1 / 2) p = ∅ ∧
      bhRejectionSet (1 / 2) p = Finset.univ ∧
      bonferroniRejectionSet (1 / 2) p ⊂ bhRejectionSet (1 / 2) p := by
  intro p
  have hbonf_thr : bonferroniThreshold (Fin 2) (1 / 2) = 1 / 4 := by
    rw [bonferroniThreshold_def]; norm_num
  have hbh_thr2 : bhThreshold (Fin 2) (1 / 2) 2 = 1 / 2 := by
    rw [bhThreshold_def]; norm_num
  have hbonf : bonferroniRejectionSet (1 / 2) p = ∅ := by
    ext i
    simp only [mem_bonferroniRejectionSet_iff, hbonf_thr, Finset.notMem_empty, iff_false]
    fin_cases i <;> simp [p] <;> norm_num
  have hcount : bhCount (1 / 2) p = 2 := by
    apply le_antisymm
    · rw [bhCount_def]
      simpa using stepUpCount_le_card (bhThreshold (Fin 2) (1 / 2)) p
    · rw [bhCount_def]
      refine le_stepUpCount_of_le_card_filter (bhThreshold (Fin 2) (1 / 2)) p
        (by omega) (by simp) ?_
      have huniv : (Finset.univ.filter fun i : Fin 2 ↦
          p i ≤ bhThreshold (Fin 2) (1 / 2) 2) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hbh_thr2]
        fin_cases i <;> simp [p] <;> norm_num
      rw [huniv]
      simp
  have hbh : bhRejectionSet (1 / 2) p = Finset.univ := by
    ext i
    simp only [bhRejectionSet_def, mem_stepUpSet_iff, ← bhCount_def, hcount, hbh_thr2,
      Finset.mem_univ, iff_true]
    refine ⟨by omega, ?_⟩
    fin_cases i <;> simp [p] <;> norm_num
  have hssub : bonferroniRejectionSet (1 / 2) p ⊂ bhRejectionSet (1 / 2) p := by
    rw [hbonf, hbh]
    exact Finset.empty_ssubset.mpr Finset.univ_nonempty
  exact ⟨inferInstance, hbonf, hbh, hssub⟩

/-- Concrete `[Nontrivial]` probabilistic witness on `Fin 2` (constructed from
`bhUniformWitnessMeasure` at level `α = 1 / 2` with one true null hypothesis and one false null
hypothesis): all hypotheses of `fwer_bonferroniRejectionSet_le` hold with
`(trueNulls H μ).Nonempty`, Bonferroni achieves `fwer = 1 / 4 ≤ α`, and Benjamini--Hochberg has
strictly larger family-wise error rate `fwer ≥ 3 / 8 > 1 / 4 > 0`. -/
theorem exists_fwer_bonferroni_le_and_lt_bh :
    ∃ (μ : Measure (Fin 2 → ℝ)) (H : Fin 2 → Set (Measure (Fin 2 → ℝ)))
      (P : Fin 2 → (Fin 2 → ℝ) → ℝ),
      Nontrivial (Fin 2) ∧
      IsProbabilityMeasure μ ∧
      (trueNulls H μ).Nonempty ∧
      (∀ i, Measurable (P i)) ∧
      (∀ i ∈ trueNulls H μ,
        μ.real {x | P i x ≤ bonferroniThreshold (Fin 2) (1 / 2)} ≤
          bonferroniThreshold (Fin 2) (1 / 2)) ∧
      fwer H μ (fun x ↦ bonferroniRejectionSet (1 / 2 : ℝ) (fun i ↦ P i x)) = (1 / 4 : ℝ) ∧
      fwer H μ (fun x ↦ bonferroniRejectionSet (1 / 2 : ℝ) (fun i ↦ P i x)) ≤ (1 / 2 : ℝ) ∧
      (3 / 8 : ℝ) ≤ fwer H μ (fun x ↦ bhRejectionSet (1 / 2 : ℝ) (fun i ↦ P i x)) ∧
      fwer H μ (fun x ↦ bonferroniRejectionSet (1 / 2 : ℝ) (fun i ↦ P i x)) <
        fwer H μ (fun x ↦ bhRejectionSet (1 / 2 : ℝ) (fun i ↦ P i x)) := by
  let μ : Measure (Fin 2 → ℝ) := bhUniformWitnessMeasure
  let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun i ↦ if i = 0 then {μ} else ∅
  let P : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
  have hmeas : ∀ i, Measurable (P i) := fun i ↦ measurable_pi_apply i
  have hnull : trueNulls H μ = ({0} : Finset (Fin 2)) := by
    ext i; fin_cases i <;> simp [H]
  have hne : (trueNulls H μ).Nonempty := by
    rw [hnull]; exact Finset.singleton_nonempty 0
  have hbonf_thr : bonferroniThreshold (Fin 2) (1 / 2 : ℝ) = (1 / 4 : ℝ) := by
    rw [bonferroniThreshold_def]; norm_num
  have hbh_thr2 : bhThreshold (Fin 2) (1 / 2 : ℝ) 2 = (1 / 2 : ℝ) := by
    rw [bhThreshold_def]; norm_num
  have hthr_mem : bonferroniThreshold (Fin 2) (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨bonferroniThreshold_nonneg (Fin 2) (by norm_num),
      bonferroniThreshold_le_one (Fin 2) (by norm_num)⟩
  have hP_null : ∀ i ∈ trueNulls H μ,
      μ.real {x | P i x ≤ bonferroniThreshold (Fin 2) (1 / 2 : ℝ)} ≤
        bonferroniThreshold (Fin 2) (1 / 2 : ℝ) := fun i _ ↦
    (bhUniformWitness_marginal i hthr_mem).le
  have hfwer_le :
      fwer H μ (fun x ↦ bonferroniRejectionSet (1 / 2 : ℝ) (fun i ↦ P i x)) ≤ (1 / 2 : ℝ) :=
    fwer_bonferroniRejectionSet_le H μ (by norm_num) hP_null
  have hfwer_bonf :
      fwer H μ (fun x ↦ bonferroniRejectionSet (1 / 2 : ℝ) (fun i ↦ P i x)) = (1 / 4 : ℝ) := by
    rw [fwer_eq_measureReal_exists_trueNulls, hnull]
    have hset : {x : Fin 2 → ℝ | ∃ i ∈ ({0} : Finset (Fin 2)),
        i ∈ bonferroniRejectionSet (1 / 2 : ℝ) (fun j ↦ P j x)} =
        {x : Fin 2 → ℝ | x 0 ≤ (1 / 4 : ℝ)} := by
      ext x
      simp only [Finset.mem_singleton, exists_eq_left, mem_bonferroniRejectionSet_iff,
        Set.mem_ofPred_eq, P, hbonf_thr]
    rw [hset]
    exact bhUniformWitness_marginal 0 ⟨by norm_num, by norm_num⟩
  let R₁ : Set (Fin 2 → ℝ) := Set.univ.pi fun i ↦
    if i = 0 then Set.Iic (1 / 4 : ℝ) else Set.univ
  let R₂ : Set (Fin 2 → ℝ) := Set.univ.pi fun i ↦
    if i = 0 then Set.Ioc (1 / 4 : ℝ) (1 / 2 : ℝ) else Set.Iic (1 / 2 : ℝ)
  have hR₂_meas : MeasurableSet R₂ := MeasurableSet.univ_pi fun i ↦ by
    fin_cases i <;> simp [measurableSet_Ioc, measurableSet_Iic]
  have hdisj : Disjoint R₁ R₂ := by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have h1 : x 0 ≤ (1 / 4 : ℝ) := by simpa [R₁] using hx₁ 0 (Set.mem_univ 0)
    have h2 : (1 / 4 : ℝ) < x 0 := ((by simpa [R₂] using hx₂ 0 (Set.mem_univ 0)) :
      x 0 ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2 : ℝ)).1
    linarith
  have hsub_bh : R₁ ∪ R₂ ⊆
      {x : Fin 2 → ℝ | ∃ i ∈ ({0} : Finset (Fin 2)),
        i ∈ bhRejectionSet (1 / 2 : ℝ) (fun j ↦ P j x)} := by
    intro x hx
    simp only [Finset.mem_singleton, exists_eq_left, Set.mem_ofPred_eq]
    rcases hx with hx₁ | hx₂
    · have hx0 : P 0 x ≤ bonferroniThreshold (Fin 2) (1 / 2 : ℝ) := by
        rw [hbonf_thr]
        simpa [R₁, P] using hx₁ 0 (Set.mem_univ 0)
      exact bonferroniRejectionSet_subset_bhRejectionSet (by norm_num) (fun j ↦ P j x)
        ((mem_bonferroniRejectionSet_iff (1 / 2 : ℝ) _ 0).mpr hx0)
    · have hx0 : x 0 ≤ (1 / 2 : ℝ) := ((by simpa [R₂] using hx₂ 0 (Set.mem_univ 0)) :
        x 0 ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2 : ℝ)).2
      have hx1 : x 1 ≤ (1 / 2 : ℝ) := by simpa [R₂] using hx₂ 1 (Set.mem_univ 1)
      have hge2 : 2 ≤ bhCount (1 / 2 : ℝ) (fun j ↦ P j x) := by
        rw [bhCount_def]
        refine le_stepUpCount_of_le_card_filter (bhThreshold (Fin 2) (1 / 2 : ℝ))
          (fun j ↦ P j x) (by omega) (by simp) ?_
        have huniv : (Finset.univ.filter fun j : Fin 2 ↦
            P j x ≤ bhThreshold (Fin 2) (1 / 2 : ℝ) 2) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hbh_thr2, P]
          fin_cases j <;> assumption
        rw [huniv]
        simp
      have hle2 : bhCount (1 / 2 : ℝ) (fun j ↦ P j x) ≤ 2 := by
        rw [bhCount_def]
        simpa using stepUpCount_le_card (bhThreshold (Fin 2) (1 / 2 : ℝ)) (fun j ↦ P j x)
      have hcnt : bhCount (1 / 2 : ℝ) (fun j ↦ P j x) = 2 := le_antisymm hle2 hge2
      rw [bhRejectionSet_def, mem_stepUpSet_iff, ← bhCount_def, hcnt, hbh_thr2]
      exact ⟨by omega, hx0⟩
  have hμR₁ : μ.real R₁ = (1 / 4 : ℝ) := by
    have hpre : R₁ = {x : Fin 2 → ℝ | x 0 ≤ (1 / 4 : ℝ)} := by
      ext x
      simp only [R₁, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ by simpa using hx 0,
        fun hx j ↦ by fin_cases j <;> [exact hx; trivial]⟩
    rw [hpre]
    exact bhUniformWitness_marginal 0 ⟨by norm_num, by norm_num⟩
  have hμR₂ : μ.real R₂ = (1 / 8 : ℝ) := by
    change bhUniformWitnessMeasure.real R₂ = (1 / 8 : ℝ)
    rw [bhUniformWitnessMeasure_def, Measure.real, Measure.pi_pi]
    have hprod : (∏ i : Fin 2, uniformUnitIntervalMeasure
        (if i = 0 then Set.Ioc (1 / 4 : ℝ) (1 / 2 : ℝ) else Set.Iic (1 / 2 : ℝ))) =
        uniformUnitIntervalMeasure (Set.Ioc (1 / 4 : ℝ) (1 / 2 : ℝ)) *
          uniformUnitIntervalMeasure (Set.Iic (1 / 2 : ℝ)) := by
      simp [Fin.prod_univ_two]
    change (∏ i : Fin 2, uniformUnitIntervalMeasure
        (if i = 0 then Set.Ioc (1 / 4 : ℝ) (1 / 2 : ℝ) else Set.Iic (1 / 2 : ℝ))).toReal =
      (1 / 8 : ℝ)
    rw [hprod, ENNReal.toReal_mul]
    have hIoc : uniformUnitIntervalMeasure.real (Set.Ioc (1 / 4 : ℝ) (1 / 2 : ℝ)) = 1 / 4 := by
      have hsdiff : Set.Ioc (1 / 4 : ℝ) (1 / 2 : ℝ) =
          Set.Iic (1 / 2 : ℝ) \ Set.Iic (1 / 4 : ℝ) := by
        ext t; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic]
        exact ⟨fun h ↦ ⟨h.2, by linarith⟩, fun h ↦ ⟨by linarith, h.1⟩⟩
      rw [hsdiff, measureReal_sdiff (Set.Iic_subset_Iic.mpr (by norm_num)) measurableSet_Iic,
        uniformUnitIntervalMeasure_real_Iic ⟨by norm_num, by norm_num⟩,
        uniformUnitIntervalMeasure_real_Iic ⟨by norm_num, by norm_num⟩]
      norm_num
    have hIic : uniformUnitIntervalMeasure.real (Set.Iic (1 / 2 : ℝ)) = 1 / 2 :=
      uniformUnitIntervalMeasure_real_Iic ⟨by norm_num, by norm_num⟩
    change uniformUnitIntervalMeasure.real (Set.Ioc (1 / 4 : ℝ) (1 / 2 : ℝ)) *
        uniformUnitIntervalMeasure.real (Set.Iic (1 / 2 : ℝ)) = 1 / 8
    rw [hIoc, hIic]
    norm_num
  have hfwer_bh_ge :
      (3 / 8 : ℝ) ≤ fwer H μ (fun x ↦ bhRejectionSet (1 / 2 : ℝ) (fun i ↦ P i x)) := by
    rw [fwer_eq_measureReal_exists_trueNulls, hnull]
    calc
      (3 / 8 : ℝ) = μ.real R₁ + μ.real R₂ := by rw [hμR₁, hμR₂]; norm_num
      _ = μ.real (R₁ ∪ R₂) := (measureReal_union hdisj hR₂_meas).symm
      _ ≤ μ.real {x : Fin 2 → ℝ | ∃ i ∈ ({0} : Finset (Fin 2)),
            i ∈ bhRejectionSet (1 / 2 : ℝ) (fun j ↦ P j x)} :=
        measureReal_mono hsub_bh
  exact ⟨μ, H, P, inferInstance, inferInstance, hne, hmeas, hP_null, hfwer_bonf, hfwer_le,
    hfwer_bh_ge, by linarith⟩

end Witnesses

end Statistics
