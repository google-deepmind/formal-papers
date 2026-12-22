module

public import PaperLib.Statistics.MultipleTesting.ReferenceFamily

/-!
# Error Proportions, Linear Step-Up Procedures, and Benjamini--Hochberg Rejection Sets

Reusable Layer 3 multiple testing theory for expectation-based error metrics (`fdp`, `fnp`, `fdr`,
`fnr`, `combinedTestingRisk`), general linear step-up rejection procedures (`stepUpCount`,
`stepUpSet`, `stepUpLeaveOneOutCount`), and the Benjamini--Hochberg step-up specialization
(`bhThreshold`, `bhCount`, `bhRejectionSet`):

1. **False discovery and false negative error rates**: `Statistics.falseNonDiscoveries`,
   `Statistics.fdp`, `Statistics.fnp`, `Statistics.fdr`, `Statistics.fnr`, and
   `Statistics.combinedTestingRisk` with `[0, 1]` / `[0, 2]` bounds and measurability/integrability
   lemmas.
2. **Linear step-up procedures and leave-one-out equivalence**: self-consistency
   `Statistics.card_stepUpSet`, monotonicity in thresholds and antitone dependence in `p`-values,
   measurability, and the leave-one-out characterizations `Statistics.mem_stepUpSet_and_card_eq_iff`
   and `Statistics.mem_stepUpSet_iff_le_stepUpLeaveOneOutCount`.
3. **Benjamini--Hochberg critical thresholds and rejection sets**: `Statistics.bhThreshold`,
   `Statistics.bhCount`, `Statistics.bhRejectionSet`, cardinality self-consistency, monotonicity in
   level, antitone dependence in `p`-values, and measurability.
4. **Non-vacuity witness**: an explicit `[Nontrivial]` two-hypothesis witness on `Fin 2`
   (`Statistics.stepUpWitness_bhRejectionSet`) exhibiting both rejected and unrejected hypotheses.

## Main declarations

- `Statistics.falseNonDiscoveries`, `Statistics.fdp`, `Statistics.fnp`, `Statistics.fdr`,
  `Statistics.fnr`, `Statistics.combinedTestingRisk`.
- `Statistics.stepUpCount`, `Statistics.stepUpSet`, `Statistics.stepUpLeaveOneOutCount`,
  `Statistics.card_stepUpSet`, `Statistics.mem_stepUpSet_and_card_eq_iff`,
  `Statistics.mem_stepUpSet_iff_le_stepUpLeaveOneOutCount`.
- `Statistics.bhThreshold`, `Statistics.bhCount`, `Statistics.bhRejectionSet`,
  `Statistics.card_bhRejectionSet`.
- `Statistics.stepUpWitness_bhRejectionSet`.

## References

* Angshuman Roy, Anil K. Ghosh, Alok Goswami, C. A. Murthy, *Some New Copula Based
  Distribution-free Tests of Independence among Several Random Variables*, arXiv:1903.08987
  (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PaperLib.Statistics
open scoped Finset

namespace Statistics

/-! ### Error proportions and rates: FDP, FNP, FDR, FNR, and combined risk -/

section ErrorRates

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]

/-- The number of false non-discoveries (missed true alternatives) for selection `S`:
`#(falseNulls H μ \ S)`. -/
noncomputable def falseNonDiscoveries (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    (S : Finset ι) : ℕ :=
  #(falseNulls H μ \ S)

/-- Definitional equality for `falseNonDiscoveries`. -/
theorem falseNonDiscoveries_def (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) :
    falseNonDiscoveries H μ S = #(falseNulls H μ \ S) := rfl

@[simp]
theorem falseNonDiscoveries_empty (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) :
    falseNonDiscoveries H μ ∅ = #(falseNulls H μ) := by simp [falseNonDiscoveries_def]

@[simp]
theorem falseNonDiscoveries_univ (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) :
    falseNonDiscoveries H μ Finset.univ = 0 := by simp [falseNonDiscoveries_def]

/-- The number of false non-discoveries is bounded above by the number of false null hypotheses. -/
theorem falseNonDiscoveries_le_card (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) :
    falseNonDiscoveries H μ S ≤ #(falseNulls H μ) := Finset.card_le_card Finset.sdiff_subset

/-- False non-discoveries and true discoveries partition the set of false null hypotheses. -/
theorem falseNonDiscoveries_add_trueDiscoveries (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    (S : Finset ι) :
    falseNonDiscoveries H μ S + trueDiscoveries H μ S = #(falseNulls H μ) := by
  rw [falseNonDiscoveries_def, trueDiscoveries_def, Finset.inter_comm]
  exact Finset.card_sdiff_add_card_inter (falseNulls H μ) S

/-- False non-discoveries are antitone in the rejection set. -/
theorem falseNonDiscoveries_anti (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    {S T : Finset ι} (hST : S ⊆ T) :
    falseNonDiscoveries H μ T ≤ falseNonDiscoveries H μ S :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hST)

/-- The false discovery proportion (`FDP`) of a rejection set `S` under null family `H` and
measure `μ`: `#(S ∩ trueNulls H μ) / max #S 1`. -/
noncomputable def fdp (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) : ℝ :=
  (falseDiscoveries H μ S : ℝ) / max (#S : ℝ) 1

/-- Definitional equality for `fdp`. -/
theorem fdp_def (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) :
    fdp H μ S = (falseDiscoveries H μ S : ℝ) / max (#S : ℝ) 1 := rfl

@[simp]
theorem fdp_empty (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) : fdp H μ ∅ = 0 := by simp [fdp_def]

/-- The false discovery proportion is nonnegative. -/
theorem fdp_nonneg (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) : 0 ≤ fdp H μ S := by
  rw [fdp_def]; positivity

/-- The false discovery proportion is bounded above by `1`. -/
theorem fdp_le_one (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) : fdp H μ S ≤ 1 := by
  rw [fdp_def]; refine div_le_one_of_le₀ ?_ (by positivity)
  exact (Nat.cast_le.mpr (falseDiscoveries_le_card H μ S)).trans (le_max_left _ _)

/-- On a nonempty rejection set `S`, the false discovery proportion equals
`falseDiscoveries H μ S / #S`. -/
theorem fdp_eq_div_card (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) {S : Finset ι}
    (hS : S.Nonempty) : fdp H μ S = (falseDiscoveries H μ S : ℝ) / (#S : ℝ) := by
  rw [fdp_def, max_eq_left]; exact_mod_cast Finset.Nonempty.card_pos hS

/-- The false non-discovery proportion (`FNP`) of a rejection set `S` under null family `H` and
measure `μ`: `#(falseNulls H μ \ S) / max #(falseNulls H μ) 1`. -/
noncomputable def fnp (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) : ℝ :=
  (falseNonDiscoveries H μ S : ℝ) / max (#(falseNulls H μ) : ℝ) 1

/-- Definitional equality for `fnp`. -/
theorem fnp_def (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) :
    fnp H μ S = (falseNonDiscoveries H μ S : ℝ) / max (#(falseNulls H μ) : ℝ) 1 := rfl

@[simp]
theorem fnp_univ (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) :
    fnp H μ Finset.univ = 0 := by simp [fnp_def]

/-- The false non-discovery proportion is nonnegative. -/
theorem fnp_nonneg (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) : 0 ≤ fnp H μ S := by
  rw [fnp_def]; positivity

/-- The false non-discovery proportion is bounded above by `1`. -/
theorem fnp_le_one (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) : fnp H μ S ≤ 1 := by
  rw [fnp_def]; refine div_le_one_of_le₀ ?_ (by positivity)
  exact (Nat.cast_le.mpr (falseNonDiscoveries_le_card H μ S)).trans (le_max_left _ _)

/-- The false non-discovery proportion is antitone in the rejection set. -/
theorem fnp_anti (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) {S T : Finset ι} (hST : S ⊆ T) :
    fnp H μ T ≤ fnp H μ S := by
  rw [fnp_def, fnp_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (falseNonDiscoveries_anti H μ hST))
    (by positivity)

/-- The false discovery rate (`FDR`) of a rejection rule `Shat : 𝒳 → Finset ι` under `μ`. -/
noncomputable def fdr (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) : ℝ :=
  ∫ x, fdp H μ (Shat x) ∂μ

/-- Definitional equality for `fdr`. -/
theorem fdr_def (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    fdr H μ Shat = ∫ x, fdp H μ (Shat x) ∂μ := rfl

/-- The false negative rate (`FNR`) of a rejection rule `Shat : 𝒳 → Finset ι` under `μ`. -/
noncomputable def fnr (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) : ℝ :=
  ∫ x, fnp H μ (Shat x) ∂μ

/-- Definitional equality for `fnr`. -/
theorem fnr_def (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    fnr H μ Shat = ∫ x, fnp H μ (Shat x) ∂μ := rfl

/-- The combined multiple-testing risk `FDR + FNR` of a rejection rule `Shat : 𝒳 → Finset ι`. -/
noncomputable def combinedTestingRisk (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    (Shat : 𝒳 → Finset ι) : ℝ :=
  fdr H μ Shat + fnr H μ Shat

/-- Definitional equality for `combinedTestingRisk`. -/
theorem combinedTestingRisk_def (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    (Shat : 𝒳 → Finset ι) :
    combinedTestingRisk H μ Shat = fdr H μ Shat + fnr H μ Shat := rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_of_finset_domain {β : Type*} [Finite ι] [MeasurableSpace β]
    (f : Finset ι → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- Composition of `fdp` with a measurable rejection rule is measurable. -/
theorem measurable_fdp_comp (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    {Shat : 𝒳 → Finset ι} (hS : Measurable Shat) : Measurable fun x ↦ fdp H μ (Shat x) :=
  (measurable_of_finset_domain (fdp H μ)).comp hS

/-- Composition of `fnp` with a measurable rejection rule is measurable. -/
theorem measurable_fnp_comp (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    {Shat : 𝒳 → Finset ι} (hS : Measurable Shat) : Measurable fun x ↦ fnp H μ (Shat x) :=
  (measurable_of_finset_domain (fnp H μ)).comp hS

/-- Composition of `fdp` with a measurable rejection rule is integrable under a finite measure. -/
theorem integrable_fdp_comp (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsFiniteMeasure μ]
    {Shat : 𝒳 → Finset ι} (hS : Measurable Shat) : Integrable (fun x ↦ fdp H μ (Shat x)) μ :=
  Integrable.of_bound (measurable_fdp_comp H μ hS).aestronglyMeasurable 1 (ae_of_all μ fun x ↦ by
    rw [Real.norm_of_nonneg (fdp_nonneg H μ (Shat x))]; exact fdp_le_one H μ (Shat x))

/-- Composition of `fnp` with a measurable rejection rule is integrable under a finite measure. -/
theorem integrable_fnp_comp (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsFiniteMeasure μ]
    {Shat : 𝒳 → Finset ι} (hS : Measurable Shat) : Integrable (fun x ↦ fnp H μ (Shat x)) μ :=
  Integrable.of_bound (measurable_fnp_comp H μ hS).aestronglyMeasurable 1 (ae_of_all μ fun x ↦ by
    rw [Real.norm_of_nonneg (fnp_nonneg H μ (Shat x))]; exact fnp_le_one H μ (Shat x))

/-- The false discovery rate is nonnegative. -/
theorem fdr_nonneg (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    0 ≤ fdr H μ Shat := integral_nonneg fun x ↦ fdp_nonneg H μ (Shat x)

/-- The false negative rate is nonnegative. -/
theorem fnr_nonneg (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    0 ≤ fnr H μ Shat := integral_nonneg fun x ↦ fnp_nonneg H μ (Shat x)

/-- Under a probability measure, the false discovery rate is bounded above by `1`. -/
theorem fdr_le_one (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (Shat : 𝒳 → Finset ι) : fdr H μ Shat ≤ 1 := by
  rw [fdr_def]
  by_cases hInt : Integrable (fun x ↦ fdp H μ (Shat x)) μ
  · exact (integral_mono hInt (integrable_const 1) fun x ↦ fdp_le_one H μ (Shat x)).trans_eq
      (by simp)
  · rw [integral_undef hInt]; norm_num

/-- Under a probability measure, the false negative rate is bounded above by `1`. -/
theorem fnr_le_one (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (Shat : 𝒳 → Finset ι) : fnr H μ Shat ≤ 1 := by
  rw [fnr_def]
  by_cases hInt : Integrable (fun x ↦ fnp H μ (Shat x)) μ
  · exact (integral_mono hInt (integrable_const 1) fun x ↦ fnp_le_one H μ (Shat x)).trans_eq
      (by simp)
  · rw [integral_undef hInt]; norm_num

/-- The combined multiple-testing risk `FDR + FNR` is nonnegative. -/
theorem combinedTestingRisk_nonneg (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    (Shat : 𝒳 → Finset ι) : 0 ≤ combinedTestingRisk H μ Shat :=
  add_nonneg (fdr_nonneg H μ Shat) (fnr_nonneg H μ Shat)

/-- Under a probability measure, the combined multiple-testing risk is bounded above by `2`. -/
theorem combinedTestingRisk_le_two (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (Shat : 𝒳 → Finset ι) :
    combinedTestingRisk H μ Shat ≤ 2 := by
  rw [combinedTestingRisk_def]; linarith [fdr_le_one H μ Shat, fnr_le_one H μ Shat]

end ErrorRates

/-! ### Linear step-up and Benjamini--Hochberg rejection procedures -/

section StepUp

variable {ι : Type*}

private theorem measurable_finset_sup_nat {𝒳 κ : Type*} [MeasurableSpace 𝒳]
    (s : Finset κ) (f : κ → 𝒳 → ℕ) (hf : ∀ k ∈ s, Measurable (f k)) :
    Measurable fun x ↦ s.sup (f · x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | insert a s _ ih =>
    have h_eq : (fun x ↦ (insert a s).sup (f · x)) =
        fun x ↦ if f a x ≤ s.sup (f · x) then s.sup (f · x) else f a x := by
      ext x; rw [Finset.sup_insert]; change max (f a x) (s.sup (f · x)) = _; split_ifs <;> omega
    rw [h_eq]
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    exact Measurable.ite (measurableSet_le ha hs) hs ha

/-- The linear step-up rejection count for `p`-values `p : ι → ℝ` and critical thresholds
`τ : ℕ → ℝ`: the largest `k ∈ {1, ..., #ι}` with `#{i | p i ≤ τ k} ≥ k`, or `0` if none exists. -/
noncomputable def stepUpCount [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) : ℕ := by
  classical
  exact (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
    if k ≤ #(Finset.univ.filter fun i ↦ p i ≤ τ k) then k else 0

/-- Definitional equality for `stepUpCount`. -/
theorem stepUpCount_def [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpCount τ p = (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
      if k ≤ @Finset.card ι (@Finset.filter ι (fun i ↦ p i ≤ τ k)
        (Classical.decPred _) Finset.univ) then k else 0 := by
  classical
  unfold stepUpCount
  refine Finset.sup_congr rfl fun k _ ↦ ?_
  congr! 1

/-- The linear step-up rejection count is bounded above by the number of hypotheses `#ι`. -/
theorem stepUpCount_le_card [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpCount τ p ≤ Fintype.card ι := by
  classical
  unfold stepUpCount
  refine Finset.sup_le fun k hk ↦ ?_
  split_ifs
  · exact (Finset.mem_Icc.mp hk).2
  · exact Nat.zero_le _

/-- Any `k ∈ {1, ..., #ι}` with at least `k` `p`-values at or below `τ k` is a lower bound on
`stepUpCount τ p`. -/
theorem le_stepUpCount_of_le_card_filter [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι)
    (hcard : k ≤ #(Finset.univ.filter fun i ↦ p i ≤ τ k)) :
    k ≤ stepUpCount τ p := by
  classical
  unfold stepUpCount
  have hle := Finset.le_sup (f := fun m ↦ if m ≤ #(Finset.univ.filter fun i ↦ p i ≤ τ m)
    then m else 0) (Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩)
  split_ifs at hle
  exact hle

/-- When `stepUpCount τ p` is positive, at least `stepUpCount τ p` hypotheses have `p`-value at or
below `τ (stepUpCount τ p)`. -/
theorem stepUpCount_le_card_filter_of_pos [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ)
    (hpos : 0 < stepUpCount τ p) :
    stepUpCount τ p ≤ #(Finset.univ.filter fun i ↦ p i ≤ τ (stepUpCount τ p)) := by
  classical
  have hne : (Finset.Icc 1 (Fintype.card ι)).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h0 : stepUpCount τ p = 0 := by unfold stepUpCount; rw [hem, Finset.sup_empty]; rfl
    omega
  unfold stepUpCount at hpos ⊢
  obtain ⟨k, _, hkeq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 (Fintype.card ι)) hne
    fun m ↦ if m ≤ #(Finset.univ.filter fun i ↦ p i ≤ τ m) then m else 0
  change _ = _ at hkeq
  split_ifs at hkeq with hcond
  · rw [hkeq]; convert hcond
  · omega

/-- The linear step-up rejection set for `p`-values `p : ι → ℝ` and thresholds `τ : ℕ → ℝ`:
empty when `stepUpCount τ p = 0`, and `{i | p i ≤ τ (stepUpCount τ p)}` otherwise. -/
noncomputable def stepUpSet [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) : Finset ι := by
  classical
  exact if stepUpCount τ p = 0 then ∅
    else Finset.univ.filter fun i ↦ p i ≤ τ (stepUpCount τ p)

/-- Definitional equality for `stepUpSet`. -/
theorem stepUpSet_def [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpSet τ p =
      if stepUpCount τ p = 0 then ∅
      else @Finset.filter ι (fun i ↦ p i ≤ τ (stepUpCount τ p))
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_stepUpSet_iff [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ stepUpSet τ p ↔ 0 < stepUpCount τ p ∧ p i ≤ τ (stepUpCount τ p) := by
  classical
  rw [stepUpSet_def]
  by_cases h0 : stepUpCount τ p = 0 <;> simp [h0, Nat.pos_iff_ne_zero]

/-- The linear step-up rejection set is empty if and only if its rejection count is `0`. -/
theorem stepUpSet_eq_empty_iff [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpSet τ p = ∅ ↔ stepUpCount τ p = 0 := by
  classical
  constructor
  · intro h
    by_contra h0
    have hpos : 0 < stepUpCount τ p := Nat.pos_of_ne_zero h0
    have hle := stepUpCount_le_card_filter_of_pos τ p hpos
    have hset : (Finset.univ.filter fun i ↦ p i ≤ τ (stepUpCount τ p)) = ∅ := by
      rw [stepUpSet_def] at h; simp only [h0, ↓reduceIte] at h; convert h
    simp [hset] at hle; omega
  · intro h0; rw [stepUpSet_def]; simp [h0]

/-- Self-consistency of the linear step-up procedure: whenever `τ` is nondecreasing on
`{1, ..., #ι}`, the cardinality of `stepUpSet τ p` equals `stepUpCount τ p`. -/
theorem card_stepUpSet [Fintype ι] {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι))) (p : ι → ℝ) :
    #(stepUpSet τ p) = stepUpCount τ p := by
  classical
  by_cases h0 : stepUpCount τ p = 0
  · simp [stepUpSet_def, h0]
  · have hpos : 0 < stepUpCount τ p := Nat.pos_of_ne_zero h0
    have hle : stepUpCount τ p ≤ #(stepUpSet τ p) := by
      have hle' := stepUpCount_le_card_filter_of_pos τ p hpos
      rw [stepUpSet_def]; simp only [h0, ↓reduceIte]; convert hle'
    refine le_antisymm ?_ hle
    by_contra hgt
    have hlt : stepUpCount τ p < #(stepUpSet τ p) := Nat.lt_of_not_ge hgt
    set m := #(stepUpSet τ p)
    have hm_le : m ≤ Fintype.card ι := Finset.card_le_univ _
    have hτ_le : τ (stepUpCount τ p) ≤ τ m :=
      hτ ⟨hpos, stepUpCount_le_card τ p⟩ ⟨by omega, hm_le⟩ hlt.le
    have hsub : stepUpSet τ p ⊆ Finset.univ.filter fun i ↦ p i ≤ τ m := by
      intro i hi; rw [mem_stepUpSet_iff] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2.trans hτ_le⟩
    have hm_le_k := le_stepUpCount_of_le_card_filter τ p (by omega) hm_le (Finset.card_le_card hsub)
    omega

/-- The linear step-up rejection count is monotone in the threshold sequence on `{1, ..., #ι}`. -/
theorem stepUpCount_mono_threshold [Fintype ι] {τ₁ τ₂ : ℕ → ℝ}
    (hτ : ∀ k ∈ Finset.Icc 1 (Fintype.card ι), τ₁ k ≤ τ₂ k) (p : ι → ℝ) :
    stepUpCount τ₁ p ≤ stepUpCount τ₂ p := by
  classical
  by_cases h0 : stepUpCount τ₁ p = 0
  · simp [h0]
  · have hpos : 0 < stepUpCount τ₁ p := Nat.pos_of_ne_zero h0
    have hk_le : stepUpCount τ₁ p ≤ Fintype.card ι := stepUpCount_le_card τ₁ p
    refine le_stepUpCount_of_le_card_filter τ₂ p hpos hk_le ?_
    refine (stepUpCount_le_card_filter_of_pos τ₁ p hpos).trans (Finset.card_le_card fun i hi ↦ ?_)
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans (hτ _ (Finset.mem_Icc.mpr ⟨hpos, hk_le⟩))⟩

/-- The linear step-up rejection set is monotone in the threshold sequence when the upper
threshold sequence is nondecreasing on `{1, ..., #ι}`. -/
theorem stepUpSet_mono_threshold [Fintype ι] {τ₁ τ₂ : ℕ → ℝ}
    (hτ₂ : MonotoneOn τ₂ (Set.Icc 1 (Fintype.card ι)))
    (hτ : ∀ k ∈ Finset.Icc 1 (Fintype.card ι), τ₁ k ≤ τ₂ k) (p : ι → ℝ) :
    stepUpSet τ₁ p ⊆ stepUpSet τ₂ p := by
  intro i hi
  rw [mem_stepUpSet_iff] at hi ⊢
  have hk_le : stepUpCount τ₁ p ≤ stepUpCount τ₂ p := stepUpCount_mono_threshold hτ p
  have hpos₂ : 0 < stepUpCount τ₂ p := lt_of_lt_of_le hi.1 hk_le
  have hk₁_mem : stepUpCount τ₁ p ∈ Set.Icc 1 (Fintype.card ι) :=
    ⟨hi.1, stepUpCount_le_card τ₁ p⟩
  exact ⟨hpos₂, hi.2.trans ((hτ _ (Finset.mem_Icc.mpr hk₁_mem)).trans
    (hτ₂ hk₁_mem ⟨hpos₂, stepUpCount_le_card τ₂ p⟩ hk_le))⟩

/-- The linear step-up rejection count is antitone in the `p`-value vector. -/
theorem stepUpCount_anti_pvalues [Fintype ι] (τ : ℕ → ℝ) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) :
    stepUpCount τ q ≤ stepUpCount τ p := by
  classical
  by_cases h0 : stepUpCount τ q = 0
  · simp [h0]
  · have hpos : 0 < stepUpCount τ q := Nat.pos_of_ne_zero h0
    refine le_stepUpCount_of_le_card_filter τ p hpos (stepUpCount_le_card τ q) ?_
    refine (stepUpCount_le_card_filter_of_pos τ q hpos).trans (Finset.card_le_card fun i hi ↦ ?_)
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, (hpq i).trans hi.2⟩

/-- The linear step-up rejection set is antitone in the `p`-value vector for nondecreasing
thresholds on `{1, ..., #ι}`. -/
theorem stepUpSet_anti_pvalues [Fintype ι] {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι))) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) :
    stepUpSet τ q ⊆ stepUpSet τ p := by
  intro i hi
  rw [mem_stepUpSet_iff] at hi ⊢
  have hk_le : stepUpCount τ q ≤ stepUpCount τ p := stepUpCount_anti_pvalues τ hpq
  have hpos_p : 0 < stepUpCount τ p := lt_of_lt_of_le hi.1 hk_le
  exact ⟨hpos_p, ((hpq i).trans hi.2).trans
    (hτ ⟨hi.1, stepUpCount_le_card τ q⟩ ⟨hpos_p, stepUpCount_le_card τ p⟩ hk_le)⟩

/-- The linear step-up rejection count is measurable whenever each coordinate `p`-value is
measurable. -/
theorem measurable_stepUpCount {𝒳 : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (τ : ℕ → ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ stepUpCount τ (fun i ↦ P i x) := by
  classical
  have h_eq : (fun x ↦ stepUpCount τ (fun i ↦ P i x)) =
      fun x ↦ (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
        if k ≤ ∑ i : ι, (if P i x ≤ τ k then (1 : ℕ) else 0) then k else 0 := by
    ext x; unfold stepUpCount
    refine Finset.sup_congr rfl fun k _ ↦ ?_
    have hcard : #(Finset.univ.filter fun i : ι ↦ P i x ≤ τ k) =
        ∑ i : ι, if P i x ≤ τ k then (1 : ℕ) else 0 := by rw [Finset.card_filter]
    simp only [hcard]
  rw [h_eq]
  refine measurable_finset_sup_nat _ _ fun k _ ↦ ?_
  have hsum : Measurable fun x ↦ ∑ i : ι, if P i x ≤ τ k then (1 : ℕ) else 0 :=
    Finset.measurable_fun_sum _ fun i _ ↦
      Measurable.ite (measurableSet_le (hP i) measurable_const) measurable_const measurable_const
  exact Measurable.ite (measurableSet_le measurable_const hsum) measurable_const measurable_const

/-- The linear step-up rejection set is measurable whenever each coordinate `p`-value is
measurable. -/
theorem measurable_stepUpSet {𝒳 : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (τ : ℕ → ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ stepUpSet τ (fun i ↦ P i x) := by
  rw [measurable_finset_iff]
  intro i
  refine measurableSet_setOfPred.mp ?_
  have h_eq : {x | i ∈ stepUpSet τ (fun j ↦ P j x)} =
      ⋃ k ∈ Finset.Icc 1 (Fintype.card ι),
        ({x | stepUpCount τ (fun j ↦ P j x) = k} ∩ {x | P i x ≤ τ k}) := by
    ext x
    simp only [mem_stepUpSet_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Finset.mem_Icc]
    exact ⟨fun ⟨hpos, hle⟩ ↦ ⟨stepUpCount τ (fun j ↦ P j x),
      ⟨hpos, stepUpCount_le_card τ _⟩, rfl, hle⟩,
      fun ⟨_, hk, hkeq, hle⟩ ↦ ⟨hkeq ▸ hk.1, hkeq ▸ hle⟩⟩
  rw [h_eq]
  exact Finset.measurableSet_biUnion _ fun k _ ↦
    (measurableSet_eq_fun (measurable_stepUpCount τ hP) measurable_const).inter
      (measurableSet_le (hP i) measurable_const)

/-- The leave-one-out step-up index `k^{(-i)}(τ, p)` at coordinate `i : ι`: the largest
`k ∈ {1, ..., #ι}` satisfying `1 + #{j ≠ i | p j ≤ τ k} ≥ k`. -/
noncomputable def stepUpLeaveOneOutCount [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (p : ι → ℝ) (i : ι) : ℕ := by
  classical
  exact (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
    if k ≤ 1 + #((Finset.univ.erase i).filter fun j ↦ p j ≤ τ k) then k else 0

/-- Definitional equality for `stepUpLeaveOneOutCount`. -/
theorem stepUpLeaveOneOutCount_def [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (p : ι → ℝ) (i : ι) :
    stepUpLeaveOneOutCount τ p i = (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
      if k ≤ 1 + #(@Finset.filter ι (fun j ↦ p j ≤ τ k)
        (Classical.decPred _) (Finset.univ.erase i)) then k else 0 := by
  classical
  unfold stepUpLeaveOneOutCount
  refine Finset.sup_congr rfl fun k _ ↦ ?_
  congr! 1

/-- The leave-one-out step-up index is bounded above by `#ι`. -/
theorem stepUpLeaveOneOutCount_le_card [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (p : ι → ℝ) (i : ι) :
    stepUpLeaveOneOutCount τ p i ≤ Fintype.card ι := by
  classical
  unfold stepUpLeaveOneOutCount
  refine Finset.sup_le fun k hk ↦ ?_
  split_ifs
  · exact (Finset.mem_Icc.mp hk).2
  · exact Nat.zero_le _

/-- Any `k ∈ {1, ..., #ι}` with `k ≤ 1 + #{j ≠ i | p j ≤ τ k}` is a lower bound on
`stepUpLeaveOneOutCount τ p i`. -/
theorem le_stepUpLeaveOneOutCount_of_le [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (p : ι → ℝ) (i : ι) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι)
    (hcard : k ≤ 1 + #((Finset.univ.erase i).filter fun j ↦ p j ≤ τ k)) :
    k ≤ stepUpLeaveOneOutCount τ p i := by
  classical
  unfold stepUpLeaveOneOutCount
  have hle := Finset.le_sup (f := fun m ↦
    if m ≤ 1 + #((Finset.univ.erase i).filter fun j ↦ p j ≤ τ m) then m else 0)
    (Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩)
  split_ifs at hle
  exact hle

/-- The leave-one-out step-up index at any coordinate `i : ι` is at least `1`. -/
theorem one_le_stepUpLeaveOneOutCount [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (p : ι → ℝ) (i : ι) :
    1 ≤ stepUpLeaveOneOutCount τ p i :=
  le_stepUpLeaveOneOutCount_of_le τ p i le_rfl (Fintype.card_pos_iff.mpr ⟨i⟩) (by omega)

/-- The leave-one-out step-up index `k` satisfies `k ≤ 1 + #{j ≠ i | p j ≤ τ k}`. -/
theorem stepUpLeaveOneOutCount_le_one_add_card_filter [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (p : ι → ℝ) (i : ι) :
    stepUpLeaveOneOutCount τ p i ≤
      1 + #((Finset.univ.erase i).filter fun j ↦ p j ≤ τ (stepUpLeaveOneOutCount τ p i)) := by
  classical
  have hne : (Finset.Icc 1 (Fintype.card ι)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos_iff.mpr ⟨i⟩⟩⟩
  have hpos : 0 < stepUpLeaveOneOutCount τ p i := one_le_stepUpLeaveOneOutCount τ p i
  unfold stepUpLeaveOneOutCount at hpos ⊢
  obtain ⟨k, _, hkeq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 (Fintype.card ι)) hne
    fun m ↦ if m ≤ 1 + #((Finset.univ.erase i).filter fun j ↦ p j ≤ τ m) then m else 0
  change _ = _ at hkeq
  split_ifs at hkeq with hcond
  · rw [hkeq]; convert hcond
  · omega

/-- The leave-one-out step-up index at coordinate `i` depends only on the remaining coordinates
`j ≠ i`. -/
theorem stepUpLeaveOneOutCount_congr [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) {p q : ι → ℝ} {i : ι} (hpq : ∀ j ≠ i, p j = q j) :
    stepUpLeaveOneOutCount τ p i = stepUpLeaveOneOutCount τ q i := by
  classical
  unfold stepUpLeaveOneOutCount
  refine Finset.sup_congr rfl fun k _ ↦ ?_
  have hfilt : (Finset.univ.erase i).filter (fun j ↦ p j ≤ τ k) =
      (Finset.univ.erase i).filter (fun j ↦ q j ≤ τ k) :=
    Finset.filter_congr fun j hj ↦ by rw [hpq j (Finset.mem_erase.mp hj).1]
  simp only [hfilt]

/-- Exact leave-one-out characterization of the event `i ∈ stepUpSet τ p ∧ #(stepUpSet τ p) = k`
for `1 ≤ k ≤ #ι` and nondecreasing thresholds `τ`. -/
theorem mem_stepUpSet_and_card_eq_iff [Fintype ι] [DecidableEq ι] {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι))) (p : ι → ℝ) {i : ι}
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι) :
    (i ∈ stepUpSet τ p ∧ #(stepUpSet τ p) = k) ↔
      (p i ≤ τ k ∧ stepUpLeaveOneOutCount τ p i = k) := by
  classical
  have hN_eq (m : ℕ) (hm : p i ≤ τ m) :
      #(Finset.univ.filter fun j ↦ p j ≤ τ m) =
        1 + #((Finset.univ.erase i).filter fun j ↦ p j ≤ τ m) := by
    have hsplit : Finset.univ.filter (fun j ↦ p j ≤ τ m) =
        insert i ((Finset.univ.erase i).filter fun j ↦ p j ≤ τ m) := by
      ext j; by_cases hji : j = i <;> simp [hji, hm]
    rw [hsplit, Finset.card_insert_of_notMem (by simp), add_comm]
  have hN_le (m : ℕ) :
      #(Finset.univ.filter fun j ↦ p j ≤ τ m) ≤
        1 + #((Finset.univ.erase i).filter fun j ↦ p j ≤ τ m) := by
    have hsub : Finset.univ.filter (fun j ↦ p j ≤ τ m) ⊆
        insert i ((Finset.univ.erase i).filter fun j ↦ p j ≤ τ m) := by
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, (Finset.mem_filter.mp hj).2]
    exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans_eq (add_comm _ 1)
  constructor
  · rintro ⟨hi, hcard⟩
    rw [card_stepUpSet hτ] at hcard
    rw [mem_stepUpSet_iff, hcard] at hi
    refine ⟨hi.2, le_antisymm ?_ ?_⟩
    · by_contra hgt
      have hlt : k < stepUpLeaveOneOutCount τ p i := Nat.lt_of_not_ge hgt
      set k' := stepUpLeaveOneOutCount τ p i
      have hk'_le : k' ≤ Fintype.card ι := stepUpLeaveOneOutCount_le_card τ p i
      have hpi_k' : p i ≤ τ k' := hi.2.trans (hτ ⟨hk₁, hk₂⟩ ⟨hk₁.trans hlt.le, hk'_le⟩ hlt.le)
      have hk'_le_su : k' ≤ stepUpCount τ p :=
        le_stepUpCount_of_le_card_filter τ p (hk₁.trans hlt.le) hk'_le
          ((hN_eq k' hpi_k').symm ▸ stepUpLeaveOneOutCount_le_one_add_card_filter τ p i)
      omega
    · refine le_stepUpLeaveOneOutCount_of_le τ p i hk₁ hk₂ ?_
      rw [← hN_eq k hi.2, ← hcard]
      exact stepUpCount_le_card_filter_of_pos τ p (hcard ▸ hk₁)
  · rintro ⟨hpi, hk_eq⟩
    have hsu_ge : k ≤ stepUpCount τ p := le_stepUpCount_of_le_card_filter τ p hk₁ hk₂
      (by rw [hN_eq k hpi, ← hk_eq]; exact stepUpLeaveOneOutCount_le_one_add_card_filter τ p i)
    have hsu_le : stepUpCount τ p ≤ k := by
      rw [← hk_eq]
      exact le_stepUpLeaveOneOutCount_of_le τ p i (hk₁.trans hsu_ge) (stepUpCount_le_card τ p)
        ((stepUpCount_le_card_filter_of_pos τ p (hk₁.trans hsu_ge)).trans (hN_le _))
    have hsu_eq : stepUpCount τ p = k := le_antisymm hsu_le hsu_ge
    exact ⟨(mem_stepUpSet_iff τ p i).mpr ⟨hsu_eq ▸ hk₁, hsu_eq ▸ hpi⟩,
      (card_stepUpSet hτ p).trans hsu_eq⟩

/-- Leave-one-out membership equivalence for linear step-up procedures:
`i ∈ stepUpSet τ p ↔ p i ≤ τ (stepUpLeaveOneOutCount τ p i)`. -/
theorem mem_stepUpSet_iff_le_stepUpLeaveOneOutCount [Fintype ι] [DecidableEq ι] {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι))) (p : ι → ℝ) (i : ι) :
    i ∈ stepUpSet τ p ↔ p i ≤ τ (stepUpLeaveOneOutCount τ p i) := by
  constructor
  · intro hi
    have hk₁ : 1 ≤ #(stepUpSet τ p) := Finset.card_pos.mpr ⟨i, hi⟩
    have h := (mem_stepUpSet_and_card_eq_iff hτ p hk₁ (Finset.card_le_univ _)).mp ⟨hi, rfl⟩
    exact h.2 ▸ h.1
  · intro hpi
    exact ((mem_stepUpSet_and_card_eq_iff hτ p (one_le_stepUpLeaveOneOutCount τ p i)
      (stepUpLeaveOneOutCount_le_card τ p i)).mpr ⟨hpi, rfl⟩).1

private noncomputable def leaveOneOutFun [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (i : ι) (q : {j : ι // j ≠ i} → ℝ) : ℕ := by
  classical
  exact (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
    if k ≤ 1 + ∑ j : {j : ι // j ≠ i}, (if q j ≤ τ k then (1 : ℕ) else 0) then k else 0

private theorem stepUpLeaveOneOutCount_eq_leaveOneOutFun [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (p : ι → ℝ) (i : ι) :
    stepUpLeaveOneOutCount τ p i = leaveOneOutFun τ i (fun j ↦ p j.val) := by
  classical
  unfold stepUpLeaveOneOutCount leaveOneOutFun
  refine Finset.sup_congr rfl fun k _ ↦ ?_
  have hcard : #((Finset.univ.erase i).filter fun j ↦ p j ≤ τ k) =
      ∑ j : {j : ι // j ≠ i}, (if p j.val ≤ τ k then (1 : ℕ) else 0) := by
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j hj ↦ ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ
          _⟩,
        (Finset.mem_filter.mp hj).2⟩, rfl⟩)
  simp only [hcard]

private theorem measurable_leaveOneOutFun [Fintype ι] [DecidableEq ι] (τ : ℕ → ℝ) (i : ι) :
    Measurable (leaveOneOutFun τ i) := by
  unfold leaveOneOutFun
  refine measurable_finset_sup_nat _ _ fun k _ ↦ ?_
  have hsum : Measurable fun q : {j : ι // j ≠ i} → ℝ ↦
      ∑ j : {j : ι // j ≠ i}, (if q j ≤ τ k then (1 : ℕ) else 0) :=
    Finset.measurable_fun_sum _ fun j _ ↦
      Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
        measurable_const measurable_const
  exact Measurable.ite (measurableSet_le measurable_const (measurable_const.add hsum))
    measurable_const measurable_const

/-- The leave-one-out step-up index at coordinate `i` is measurable whenever each coordinate
`p`-value is measurable. -/
theorem measurable_stepUpLeaveOneOutCount {𝒳 : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [DecidableEq ι] (τ : ℕ → ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i))
    (i : ι) :
    Measurable fun x ↦ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i := by
  have h_eq : (fun x ↦ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i) =
      leaveOneOutFun τ i ∘ (fun x (j : {j : ι // j ≠ i}) ↦ P j.val x) :=
    funext fun x ↦ stepUpLeaveOneOutCount_eq_leaveOneOutFun τ (fun j ↦ P j x) i
  rw [h_eq]
  exact (measurable_leaveOneOutFun τ i).comp (Measurable.of_eval fun j ↦ hP j.val)

/-- The Benjamini--Hochberg critical threshold `α * k / #ι`. -/
noncomputable def bhThreshold (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) : ℝ :=
  α * (k : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional equality for `bhThreshold`. -/
theorem bhThreshold_def (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) :
    bhThreshold ι α k = α * (k : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- For nonnegative level `α`, the Benjamini--Hochberg threshold sequence `k ↦ α * k / #ι` is
monotone. -/
theorem monotone_bhThreshold (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 ≤ α) :
    Monotone (bhThreshold ι α) := fun _ _ hab ↦
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) hα)
    (Nat.cast_nonneg _)

/-- For nonnegative level `α`, every Benjamini--Hochberg threshold is nonnegative. -/
theorem bhThreshold_nonneg (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    0 ≤ bhThreshold ι α k := by rw [bhThreshold_def]; positivity

/-- For `α ≤ 1` and `k ≤ #ι`, the Benjamini--Hochberg threshold `α * k / #ι` is at most `1`. -/
theorem bhThreshold_le_one (ι : Type*) [Fintype ι] {α : ℝ} (hα₁ : α ≤ 1)
    {k : ℕ} (hk : k ≤ Fintype.card ι) : bhThreshold ι α k ≤ 1 := by
  rw [bhThreshold_def]
  by_cases h0 : Fintype.card ι = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact (mul_le_mul_of_nonneg_right hα₁ (Nat.cast_nonneg k)).trans
      (by simpa using (Nat.cast_le (α := ℝ)).mpr hk)

/-- The Benjamini--Hochberg rejection count `stepUpCount (bhThreshold ι α) p`. -/
noncomputable def bhCount [Fintype ι] (α : ℝ) (p : ι → ℝ) : ℕ :=
  stepUpCount (bhThreshold ι α) p

/-- Definitional equality for `bhCount`. -/
theorem bhCount_def [Fintype ι] (α : ℝ) (p : ι → ℝ) :
    bhCount α p = stepUpCount (bhThreshold ι α) p := rfl

/-- The Benjamini--Hochberg rejection set `stepUpSet (bhThreshold ι α) p`. -/
noncomputable def bhRejectionSet [Fintype ι] (α : ℝ) (p : ι → ℝ) : Finset ι :=
  stepUpSet (bhThreshold ι α) p

/-- Definitional equality for `bhRejectionSet`. -/
theorem bhRejectionSet_def [Fintype ι] (α : ℝ) (p : ι → ℝ) :
    bhRejectionSet α p = stepUpSet (bhThreshold ι α) p := rfl

/-- For nonnegative level `α`, the cardinality of `bhRejectionSet α p` equals `bhCount α p`. -/
theorem card_bhRejectionSet [Fintype ι] {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    #(bhRejectionSet α p) = bhCount α p :=
  card_stepUpSet ((monotone_bhThreshold ι hα).monotoneOn _) p

/-- The Benjamini--Hochberg rejection count is monotone in the target level `α`. -/
theorem bhCount_mono_level [Fintype ι] {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (p : ι → ℝ) :
    bhCount α₁ p ≤ bhCount α₂ p :=
  stepUpCount_mono_threshold (fun k _ ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg k))
      (Nat.cast_nonneg _)) p

/-- The Benjamini--Hochberg rejection set is monotone in the target level when the upper level
`α₂` is nonnegative. -/
theorem bhRejectionSet_mono_level [Fintype ι] {α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂) (hα : α₁ ≤ α₂)
    (p : ι → ℝ) :
    bhRejectionSet α₁ p ⊆ bhRejectionSet α₂ p :=
  stepUpSet_mono_threshold ((monotone_bhThreshold ι hα₂).monotoneOn _) (fun k _ ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg k))
      (Nat.cast_nonneg _)) p

/-- The Benjamini--Hochberg rejection count is antitone in the `p`-value vector. -/
theorem bhCount_anti_pvalues [Fintype ι] (α : ℝ) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) :
    bhCount α q ≤ bhCount α p :=
  stepUpCount_anti_pvalues (bhThreshold ι α) hpq

/-- For nonnegative level `α`, the Benjamini--Hochberg rejection set is antitone in the `p`-value
vector. -/
theorem bhRejectionSet_anti_pvalues [Fintype ι] {α : ℝ} (hα : 0 ≤ α) {p q : ι → ℝ}
    (hpq : ∀ i, p i ≤ q i) :
    bhRejectionSet α q ⊆ bhRejectionSet α p :=
  stepUpSet_anti_pvalues ((monotone_bhThreshold ι hα).monotoneOn _) hpq

/-- The Benjamini--Hochberg rejection count is measurable whenever each coordinate `p`-value is
measurable. -/
theorem measurable_bhCount {𝒳 : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (α : ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ bhCount α (fun i ↦ P i x) :=
  measurable_stepUpCount (bhThreshold ι α) hP

/-- The Benjamini--Hochberg rejection set is measurable whenever each coordinate `p`-value is
measurable. -/
theorem measurable_bhRejectionSet {𝒳 : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (α : ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ bhRejectionSet α (fun i ↦ P i x) :=
  measurable_stepUpSet (bhThreshold ι α) hP

end StepUp

/-! ### Concrete `[Nontrivial]` non-vacuity witness -/

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness for linear step-up and Benjamini--Hochberg
rejection on `Fin 2`: at level `α = 1 / 2` with `p 0 = 1 / 5` and `p 1 = 3 / 5`, the procedure
rejects strictly `{0}` with count `1` (exhibiting both a rejected and an unrejected hypothesis). -/
theorem stepUpWitness_bhRejectionSet :
    let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 5 else 3 / 5
    Nontrivial (Fin 2) ∧ bhCount (1 / 2) p = 1 ∧ bhRejectionSet (1 / 2) p = {0} := by
  classical
  intro p
  have hτ1 : bhThreshold (Fin 2) (1 / 2) 1 = 1 / 4 := by
    rw [bhThreshold_def]; norm_num
  have hτ2 : bhThreshold (Fin 2) (1 / 2) 2 = 1 / 2 := by
    rw [bhThreshold_def]; norm_num
  have hge : 1 ≤ bhCount (1 / 2) p := by
    rw [bhCount_def]
    refine le_stepUpCount_of_le_card_filter _ _ le_rfl (by simp) ?_
    have hmem : (0 : Fin 2) ∈ Finset.univ.filter fun i ↦ p i ≤ bhThreshold (Fin 2) (1 / 2) 1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hτ1, p, ↓reduceIte]
      norm_num
    exact Finset.one_le_card.mpr ⟨0, hmem⟩
  have hle : bhCount (1 / 2) p ≤ 1 := by
    by_contra hgt
    have hcard_le : bhCount (1 / 2) p ≤ 2 := by
      rw [bhCount_def]
      simpa using stepUpCount_le_card (bhThreshold (Fin 2) (1 / 2)) p
    have heq2 : bhCount (1 / 2) p = 2 := by omega
    have hfilt := stepUpCount_le_card_filter_of_pos (bhThreshold (Fin 2) (1 / 2)) p
      (by rw [← bhCount_def, heq2]; omega)
    rw [← bhCount_def, heq2, hτ2] at hfilt
    have hsub : (Finset.univ.filter fun i : Fin 2 ↦ p i ≤ 1 / 2) ⊆ {0} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, p] at hi
      by_cases hi0 : i = 0
      · exact Finset.mem_singleton.mpr hi0
      · simp only [hi0, ↓reduceIte] at hi; linarith
    have hle1 : #(Finset.univ.filter fun i : Fin 2 ↦ p i ≤ 1 / 2) ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
    omega
  have hcount : bhCount (1 / 2) p = 1 := le_antisymm hle hge
  have hset : bhRejectionSet (1 / 2) p = {0} := by
    ext i
    simp only [bhRejectionSet_def, mem_stepUpSet_iff, ← bhCount_def, hcount, hτ1,
      Finset.mem_singleton, p]
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte, iff_true]; norm_num
    · simp only [hi0, ↓reduceIte, iff_false]; push Not; intro _; norm_num
  exact ⟨inferInstance, hcount, hset⟩

end Witness

end Statistics
