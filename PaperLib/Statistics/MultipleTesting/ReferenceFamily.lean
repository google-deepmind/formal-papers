module

public import Mathlib.Probability.HasLaw
public import TauCeti.Data.Finset.Laminar

import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases

/-!
# Simultaneous False-Discovery Envelopes, Reference Families, and Forest Duality

Foundational API for simultaneous false-discovery confidence envelopes, joint error rate (`JER`)
reference families, the optimal admissible-null bound `jerBound` of Blanchard--Neuvial--Roquain
(2020), the dynamic-programming partition bound `dbnrBound` of Durand--Blanchard--Neuvial--Roquain
(2020), the simplified `dbnrBound` minimization formula, `JER`-based confidence envelope validity,
forest/laminar duality (`jerBound = dbnrBound` for laminar reference families), complete forest
partitions, and concrete `[Nontrivial]` separating witnesses on `Fin 2` and `Fin 4`. All results
are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Statistics.trueNulls`, `PaperLib.Statistics.falseNulls`,
  `PaperLib.Statistics.falseDiscoveries`, `PaperLib.Statistics.trueDiscoveries`: true/false null
  hypothesis sets and discovery counts.
- `PaperLib.Statistics.IsConfidenceEnvelope`, `PaperLib.Statistics.IsTrueDiscoveryLowerBound`,
  `PaperLib.Statistics.IsSimultaneousConfidenceBound`, `PaperLib.Statistics.IsCardBounded`,
  `PaperLib.Statistics.isConfidenceEnvelope_iff_isTrueDiscoveryLowerBound`: simultaneous
  false-discovery confidence envelopes, true-discovery lower bounds, cardinality-bounded envelopes,
  pushforward law transport, cardinality capping, and true-discovery duality.
- `PaperLib.Statistics.admissibleNulls`, `PaperLib.Statistics.jerBound`,
  `PaperLib.Statistics.mem_admissibleNulls_iff_forall_card_inter_le_jerBound`: admissible null
  configurations and the optimal `JER` interpolation envelope.
- `PaperLib.Statistics.dbnrBound`, `PaperLib.Statistics.dbnrBound_eq_inf'_sum_add_card_sdiff`,
  `PaperLib.Statistics.exists_strict_excess_eq_dbnrBound`: the `DBNR` interpolation envelope and
  its simplified minimization formula.
- `PaperLib.Statistics.jerBound_le_dbnrBound`, `PaperLib.Statistics.jointErrorRate`,
  `PaperLib.Statistics.HasControlledJER`, `PaperLib.Statistics.measurable_jerBound`,
  `PaperLib.Statistics.measurable_dbnrBound`,
  `PaperLib.Statistics.HasControlledJER.isConfidenceEnvelope_jerBound`,
  `PaperLib.Statistics.HasControlledJER.isConfidenceEnvelope_dbnrBound`,
  `PaperLib.Statistics.HasControlledJER.isConfidenceEnvelope_jerBound_of_measurable`,
  `PaperLib.Statistics.HasControlledJER.isConfidenceEnvelope_dbnrBound_of_measurable`: `JER ≤ DBNR`
  comparison, measurability, and `JER` control implies validity of both envelopes.
- `PaperLib.Statistics.IsForestStructured`,
  `PaperLib.Statistics.isForestStructured_iff_nestedOrDisjoint`,
  `PaperLib.Statistics.jerBound_eq_dbnrBound_of_isForestStructured`,
  `PaperLib.Statistics.IsCompleteForest`,
  `PaperLib.Statistics.IsCompleteForest.exists_partition_refining`: laminar forest characterization,
  exact `jerBound = dbnrBound` equality under forest structure, and complete forest partition
  refinement.

## References

- G. Blanchard, P. Neuvial, and E. Roquain, "Post hoc confidence bounds on false positives using
  reference families", *The Annals of Statistics* 48 (2020), DOI: 10.1214/19-aos1847.
- G. Durand, G. Blanchard, P. Neuvial, and E. Roquain, "Post hoc false positive control for
  structured hypotheses", *Scandinavian Journal of Statistics* 47 (2020), DOI: 10.1111/sjos.12453.
* Romain Périer, Gilles Blanchard, Guillermo Durand, *On strongly coherent confidence envelopes
  for the false discoveries*, arXiv:2610.22601 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace PaperLib.Statistics

/-! ### Multiple testing statistical setting and confidence envelopes -/

section StatisticalModel

variable {ι 𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The finite set of true null hypotheses at measure `μ` for an `ι`-indexed family of null
hypotheses `H`. -/
noncomputable def trueNulls [Fintype ι] (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ μ ∈ H i

/-- Definitional equality for `trueNulls`. -/
theorem trueNulls_def [Fintype ι] (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) :
    trueNulls H μ = @Finset.filter ι (fun i ↦ μ ∈ H i) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_trueNulls_iff [Fintype ι] (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (i : ι) :
    i ∈ trueNulls H μ ↔ μ ∈ H i := by
  classical
  simp [trueNulls_def]

/-- The finite set of false null hypotheses (true alternatives) at measure `μ` for an `ι`-indexed
family of null hypotheses `H`. -/
noncomputable def falseNulls [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) : Finset ι :=
  (trueNulls H μ)ᶜ

/-- Definitional equality for `falseNulls`. -/
theorem falseNulls_def [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) :
    falseNulls H μ = (trueNulls H μ)ᶜ := by
  rfl

@[simp, grind =]
theorem mem_falseNulls_iff [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (i : ι) :
    i ∈ falseNulls H μ ↔ μ ∉ H i := by
  simp [falseNulls_def]

theorem disjoint_trueNulls_falseNulls [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) :
    Disjoint (trueNulls H μ) (falseNulls H μ) := by
  rw [falseNulls_def]
  exact disjoint_compl_right

theorem trueNulls_union_falseNulls [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) :
    trueNulls H μ ∪ falseNulls H μ = Finset.univ := by
  rw [falseNulls_def]
  exact Finset.union_compl (trueNulls H μ)

/-- The number of false discoveries (true null hypotheses) contained in a selection `S`. -/
noncomputable def falseDiscoveries [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) : ℕ :=
  #(S ∩ trueNulls H μ)

/-- Definitional equality for `falseDiscoveries`. -/
theorem falseDiscoveries_def [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) :
    falseDiscoveries H μ S = #(S ∩ trueNulls H μ) := by
  rfl

/-- The number of true discoveries (false null hypotheses) contained in a selection `S`. -/
noncomputable def trueDiscoveries [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) : ℕ :=
  #(S ∩ falseNulls H μ)

/-- Definitional equality for `trueDiscoveries`. -/
theorem trueDiscoveries_def [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) :
    trueDiscoveries H μ S = #(S ∩ falseNulls H μ) := by
  rfl

@[simp]
theorem falseDiscoveries_empty [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) :
    falseDiscoveries H μ ∅ = 0 := by
  simp [falseDiscoveries_def]

@[simp]
theorem trueDiscoveries_empty [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) :
    trueDiscoveries H μ ∅ = 0 := by
  simp [trueDiscoveries_def]

theorem falseDiscoveries_le_card [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) :
    falseDiscoveries H μ S ≤ #S :=
  Finset.card_le_card Finset.inter_subset_left

theorem trueDiscoveries_le_card [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) :
    trueDiscoveries H μ S ≤ #S :=
  Finset.card_le_card Finset.inter_subset_left

theorem falseDiscoveries_add_trueDiscoveries [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) :
    falseDiscoveries H μ S + trueDiscoveries H μ S = #S := by
  rw [falseDiscoveries_def, trueDiscoveries_def, ← Finset.card_union_of_disjoint]
  · rw [← Finset.inter_union_distrib_left, trueNulls_union_falseNulls, Finset.inter_univ]
  · exact (disjoint_trueNulls_falseNulls H μ).mono Finset.inter_subset_right
      Finset.inter_subset_right

theorem falseDiscoveries_mono [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) {S T : Finset ι} (hST : S ⊆ T) :
    falseDiscoveries H μ S ≤ falseDiscoveries H μ T :=
  Finset.card_le_card (Finset.inter_subset_inter_right hST)

theorem trueDiscoveries_mono [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) {S T : Finset ι} (hST : S ⊆ T) :
    trueDiscoveries H μ S ≤ trueDiscoveries H μ T :=
  Finset.card_le_card (Finset.inter_subset_inter_right hST)

/-- A deterministic envelope `V : Finset ι → ℕ` is cardinality-bounded when `V S ≤ #S` for every
selection `S`. -/
@[expose]
def IsCardBounded (V : Finset ι → ℕ) : Prop :=
  ∀ S : Finset ι, V S ≤ #S

/-- Definitional equality for `IsCardBounded`. -/
theorem isCardBounded_def (V : Finset ι → ℕ) :
    IsCardBounded V = ∀ S : Finset ι, V S ≤ #S :=
  rfl

theorem isCardBounded_iff (V : Finset ι → ℕ) :
    IsCardBounded V ↔ ∀ S : Finset ι, V S ≤ #S :=
  Iff.rfl

theorem apply_empty_of_isCardBounded {V : Finset ι → ℕ} (hV : IsCardBounded V) :
    V ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using hV ∅)

theorem isCardBounded_min_card (V : Finset ι → ℕ) :
    IsCardBounded (fun S ↦ min (V S) #S) :=
  fun _ ↦ min_le_right _ _

theorem isCardBounded_card_sub (d : Finset ι → ℕ) :
    IsCardBounded (fun S ↦ #S - d S) :=
  fun _ ↦ Nat.sub_le _ _

section ConfidenceEnvelope

variable [Fintype ι] [DecidableEq ι]

/-- An envelope `Vhat : 𝒳 → Finset ι → ℕ` is a simultaneous false-discovery confidence envelope
at level `α` over the statistical family `ℱ` when for every `μ ∈ ℱ`, the event that
`falseDiscoveries H μ S ≤ Vhat x S` holds uniformly over all selections `S` is measurable and has
`μ`-probability at least `1 - α`. -/
@[expose]
def IsConfidenceEnvelope (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) (α : ℝ)
    (Vhat : 𝒳 → Finset ι → ℕ) : Prop :=
  ∀ μ ∈ ℱ,
    MeasurableSet {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S} ∧
    1 - α ≤ μ.real {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S}

/-- Definitional equality for `IsConfidenceEnvelope`. -/
theorem isConfidenceEnvelope_def (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) (α : ℝ)
    (Vhat : 𝒳 → Finset ι → ℕ) :
    IsConfidenceEnvelope H ℱ α Vhat =
      ∀ μ ∈ ℱ,
        MeasurableSet {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S} ∧
        1 - α ≤ μ.real {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S} :=
  rfl

theorem isConfidenceEnvelope_iff (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) (α : ℝ)
    (Vhat : 𝒳 → Finset ι → ℕ) :
    IsConfidenceEnvelope H ℱ α Vhat ↔
      ∀ μ ∈ ℱ,
        MeasurableSet {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S} ∧
        1 - α ≤ μ.real {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S} :=
  Iff.rfl

/-- A map `dhat : 𝒳 → Finset ι → ℕ` is a simultaneous true-discovery lower bound at level `α`
over the statistical family `ℱ` when for every `μ ∈ ℱ`, the event that
`dhat x S ≤ trueDiscoveries H μ S` holds uniformly over all selections `S` is measurable and has
`μ`-probability at least `1 - α`. -/
@[expose]
def IsTrueDiscoveryLowerBound (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) (α : ℝ)
    (dhat : 𝒳 → Finset ι → ℕ) : Prop :=
  ∀ μ ∈ ℱ,
    MeasurableSet {x | ∀ S : Finset ι, dhat x S ≤ trueDiscoveries H μ S} ∧
    1 - α ≤ μ.real {x | ∀ S : Finset ι, dhat x S ≤ trueDiscoveries H μ S}

/-- Definitional equality for `IsTrueDiscoveryLowerBound`. -/
theorem isTrueDiscoveryLowerBound_def (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) (α : ℝ)
    (dhat : 𝒳 → Finset ι → ℕ) :
    IsTrueDiscoveryLowerBound H ℱ α dhat =
      ∀ μ ∈ ℱ,
        MeasurableSet {x | ∀ S : Finset ι, dhat x S ≤ trueDiscoveries H μ S} ∧
        1 - α ≤ μ.real {x | ∀ S : Finset ι, dhat x S ≤ trueDiscoveries H μ S} :=
  rfl

theorem isTrueDiscoveryLowerBound_iff (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) (α : ℝ)
    (dhat : 𝒳 → Finset ι → ℕ) :
    IsTrueDiscoveryLowerBound H ℱ α dhat ↔
      ∀ μ ∈ ℱ,
        MeasurableSet {x | ∀ S : Finset ι, dhat x S ≤ trueDiscoveries H μ S} ∧
        1 - α ≤ μ.real {x | ∀ S : Finset ι, dhat x S ≤ trueDiscoveries H μ S} :=
  Iff.rfl

/-- An `α`-indexed family `Vhat : 𝒳 → ℝ → Finset ι → ℕ` is a simultaneous confidence bound over
`ℱ` when `Vhat · α` is a confidence envelope at level `α` for every `α ∈ (0, 1)`. -/
@[expose]
def IsSimultaneousConfidenceBound (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳))
    (Vhat : 𝒳 → ℝ → Finset ι → ℕ) : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, IsConfidenceEnvelope H ℱ α (fun x ↦ Vhat x α)

/-- Definitional equality for `IsSimultaneousConfidenceBound`. -/
theorem isSimultaneousConfidenceBound_def (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳))
    (Vhat : 𝒳 → ℝ → Finset ι → ℕ) :
    IsSimultaneousConfidenceBound H ℱ Vhat =
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, IsConfidenceEnvelope H ℱ α (fun x ↦ Vhat x α) :=
  rfl

theorem isSimultaneousConfidenceBound_iff (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳))
    (Vhat : 𝒳 → ℝ → Finset ι → ℕ) :
    IsSimultaneousConfidenceBound H ℱ Vhat ↔
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, IsConfidenceEnvelope H ℱ α (fun x ↦ Vhat x α) :=
  Iff.rfl

/-- If `Vhat · S` is measurable for every selection `S`, then the simultaneous false-discovery
coverage event `{x | ∀ S, falseDiscoveries H μ S ≤ Vhat x S}` is measurable. -/
theorem measurableSet_forall_falseDiscoveries_le (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    {Vhat : 𝒳 → Finset ι → ℕ} (hV : ∀ S : Finset ι, Measurable fun x ↦ Vhat x S) :
    MeasurableSet {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S} := by
  have hset :
      {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S} =
        ⋂ S : Finset ι, {x | falseDiscoveries H μ S ≤ Vhat x S} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset]
  exact MeasurableSet.iInter fun S ↦ measurableSet_le measurable_const (hV S)

/-- Pointwise dominance preserves simultaneous confidence envelope validity when the measures in
`ℱ` are finite and the enlarged coverage events remain measurable. -/
theorem IsConfidenceEnvelope.mono {H : ι → Set (Measure 𝒳)} {ℱ : Set (Measure 𝒳)} {α : ℝ}
    {Vhat₁ Vhat₂ : 𝒳 → Finset ι → ℕ}
    (hV₁ : IsConfidenceEnvelope H ℱ α Vhat₁) (hfin : ∀ μ ∈ ℱ, IsFiniteMeasure μ)
    (hle : ∀ x S, Vhat₁ x S ≤ Vhat₂ x S)
    (hm₂ : ∀ μ ∈ ℱ, MeasurableSet {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat₂ x S}) :
    IsConfidenceEnvelope H ℱ α Vhat₂ := by
  intro μ hμ
  have : IsFiniteMeasure μ := hfin μ hμ
  refine ⟨hm₂ μ hμ, (hV₁ μ hμ).2.trans (measureReal_mono ?_)⟩
  intro x hx S
  exact (hx S).trans (hle x S)

/-- Transport of a simultaneous confidence envelope from a statistical model `(ℱ, 𝒳)` to any
random variable `X : Ω → 𝒳` having law `μ ∈ ℱ` under `P`. -/
theorem IsConfidenceEnvelope.prob_ge_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {H : ι → Set (Measure 𝒳)} {ℱ : Set (Measure 𝒳)} {α : ℝ}
    {Vhat : 𝒳 → Finset ι → ℕ} (hV : IsConfidenceEnvelope H ℱ α Vhat)
    {μ : Measure 𝒳} (hμ : μ ∈ ℱ) {P : Measure Ω} {X : Ω → 𝒳} (hX : HasLaw X μ P) :
    1 - α ≤ P.real {ω | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat (X ω) S} := by
  rw [hX.measureReal_eq (hV μ hμ).1]
  exact (hV μ hμ).2

/-- Capping any confidence envelope by selection cardinality `#S` yields a cardinality-bounded
confidence envelope. -/
theorem IsConfidenceEnvelope.min_card {H : ι → Set (Measure 𝒳)} {ℱ : Set (Measure 𝒳)} {α : ℝ}
    {Vhat : 𝒳 → Finset ι → ℕ} (hV : IsConfidenceEnvelope H ℱ α Vhat) :
    IsConfidenceEnvelope H ℱ α (fun x S ↦ min (Vhat x S) #S) := by
  intro μ hμ
  have heq :
      {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ min (Vhat x S) #S} =
        {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun S ↦ ⟨fun h ↦ h.trans (min_le_left _ _), fun h ↦ ?_⟩
    exact le_min h (falseDiscoveries_le_card H μ S)
  rw [heq]
  exact hV μ hμ

/-- Duality equivalence between a cardinality-bounded simultaneous upper confidence envelope on
false discoveries and a simultaneous lower confidence bound on true discoveries. -/
theorem isConfidenceEnvelope_iff_isTrueDiscoveryLowerBound {H : ι → Set (Measure 𝒳)}
    {ℱ : Set (Measure 𝒳)} {α : ℝ} {Vhat dhat : 𝒳 → Finset ι → ℕ}
    (hd_le : ∀ x S, dhat x S ≤ #S) (hdu : ∀ x S, Vhat x S = #S - dhat x S) :
    IsConfidenceEnvelope H ℱ α Vhat ↔ IsTrueDiscoveryLowerBound H ℱ α dhat := by
  have heq : ∀ μ : Measure 𝒳,
      {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S} =
        {x | ∀ S : Finset ι, dhat x S ≤ trueDiscoveries H μ S} := by
    intro μ
    ext x
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun S ↦ ?_
    have hsum := falseDiscoveries_add_trueDiscoveries H μ S
    have hdx := hd_le x S
    have hvx := hdu x S
    constructor <;> intro <;> omega
  refine ⟨fun hV μ hμ ↦ ?_, fun hd μ hμ ↦ ?_⟩
  · simpa only [heq μ] using hV μ hμ
  · simpa only [← heq μ] using hd μ hμ

/-- Conversion of a cardinality-bounded simultaneous lower confidence bound `dhat` on true
discoveries into a cardinality-bounded simultaneous upper confidence bound `#S - dhat x S` on false
discoveries. -/
theorem IsConfidenceEnvelope.of_trueDiscoveries {H : ι → Set (Measure 𝒳)} {ℱ : Set (Measure 𝒳)}
    {α : ℝ} {dhat : 𝒳 → Finset ι → ℕ}
    (hle : ∀ x S, dhat x S ≤ #S) (hd : IsTrueDiscoveryLowerBound H ℱ α dhat) :
    IsConfidenceEnvelope H ℱ α (fun x S ↦ #S - dhat x S) :=
  (isConfidenceEnvelope_iff_isTrueDiscoveryLowerBound hle (fun _ _ ↦ rfl)).mpr hd

/-- Conversion of a cardinality-bounded simultaneous upper confidence envelope `Vhat` on false
discoveries into a simultaneous lower confidence bound `#S - Vhat x S` on true discoveries. -/
theorem IsTrueDiscoveryLowerBound.of_confidenceEnvelope {H : ι → Set (Measure 𝒳)}
    {ℱ : Set (Measure 𝒳)} {α : ℝ} {Vhat : 𝒳 → Finset ι → ℕ}
    (hle : ∀ x S, Vhat x S ≤ #S) (hV : IsConfidenceEnvelope H ℱ α Vhat) :
    IsTrueDiscoveryLowerBound H ℱ α (fun x S ↦ #S - Vhat x S) :=
  (isConfidenceEnvelope_iff_isTrueDiscoveryLowerBound (fun _ _ ↦ Nat.sub_le _ _)
    (fun x S ↦ (Nat.sub_sub_self (hle x S)).symm)).mp hV

end ConfidenceEnvelope

end StatisticalModel

/-! ### Reference families, admissible null configurations, `jerBound`, and `dbnrBound` -/

section ReferenceFamily

variable {ι κ : Type*}

/-- The finite collection of null configurations `A : Finset ι` compatible with the reference
family `(R, ζ)`, i.e. satisfying `#(A ∩ R k) ≤ ζ k` for every `k : κ`. -/
def admissibleNulls [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) : Finset (Finset ι) :=
  Finset.univ.filter fun A : Finset ι ↦ ∀ k : κ, #(A ∩ R k) ≤ ζ k

/-- Definitional equality for `admissibleNulls`. -/
theorem admissibleNulls_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) :
    admissibleNulls R ζ = Finset.univ.filter fun A : Finset ι ↦ ∀ k : κ, #(A ∩ R k) ≤ ζ k := by
  rfl

theorem mem_admissibleNulls_iff [Fintype ι] [DecidableEq ι] [Fintype κ]
    {R : κ → Finset ι} {ζ : κ → ℕ} {A : Finset ι} :
    A ∈ admissibleNulls R ζ ↔ ∀ k : κ, #(A ∩ R k) ≤ ζ k := by
  simp [admissibleNulls_def]

theorem empty_mem_admissibleNulls [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) :
    ∅ ∈ admissibleNulls R ζ := by
  rw [mem_admissibleNulls_iff]
  simp

theorem admissibleNulls_nonempty [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) :
    (admissibleNulls R ζ).Nonempty :=
  ⟨∅, empty_mem_admissibleNulls R ζ⟩

theorem mem_admissibleNulls_of_subset [Fintype ι] [DecidableEq ι] [Fintype κ]
    {R : κ → Finset ι} {ζ : κ → ℕ} {A B : Finset ι}
    (hBA : B ⊆ A) (hA : A ∈ admissibleNulls R ζ) : B ∈ admissibleNulls R ζ := by
  rw [mem_admissibleNulls_iff] at hA ⊢
  intro k
  exact (Finset.card_le_card (Finset.inter_subset_inter_right hBA)).trans (hA k)

/-- The optimal `JER` interpolation envelope associated with a reference family `(R, ζ)`:
`jerBound R ζ S = max_{A ∈ admissibleNulls R ζ} #(S ∩ A)`. -/
def jerBound [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) : ℕ :=
  (admissibleNulls R ζ).sup fun A ↦ #(S ∩ A)

/-- Definitional equality for `jerBound`. -/
theorem jerBound_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) :
    jerBound R ζ S = (admissibleNulls R ζ).sup fun A ↦ #(S ∩ A) := by
  rfl

theorem card_inter_le_jerBound [Fintype ι] [DecidableEq ι] [Fintype κ]
    {R : κ → Finset ι} {ζ : κ → ℕ} {A : Finset ι}
    (hA : A ∈ admissibleNulls R ζ) (S : Finset ι) :
    #(S ∩ A) ≤ jerBound R ζ S :=
  Finset.le_sup (f := fun B ↦ #(S ∩ B)) hA

theorem jerBound_le_iff [Fintype ι] [DecidableEq ι] [Fintype κ]
    {R : κ → Finset ι} {ζ : κ → ℕ} {S : Finset ι} {n : ℕ} :
    jerBound R ζ S ≤ n ↔ ∀ A ∈ admissibleNulls R ζ, #(S ∩ A) ≤ n :=
  Finset.sup_le_iff

theorem exists_mem_admissibleNulls_card_inter_eq_jerBound [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) :
    ∃ A ∈ admissibleNulls R ζ, #(S ∩ A) = jerBound R ζ S := by
  obtain ⟨A, hA, hEq⟩ := Finset.exists_mem_eq_sup (admissibleNulls R ζ)
    (admissibleNulls_nonempty R ζ) (fun A ↦ #(S ∩ A))
  exact ⟨A, hA, hEq.symm⟩

@[simp]
theorem jerBound_empty [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) : jerBound R ζ ∅ = 0 := by
  simp [jerBound_def]

theorem jerBound_le_card [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) :
    jerBound R ζ S ≤ #S :=
  jerBound_le_iff.mpr fun _ _ ↦ Finset.card_le_card Finset.inter_subset_left

theorem isCardBounded_jerBound [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) :
    IsCardBounded (jerBound R ζ) :=
  jerBound_le_card R ζ

theorem jerBound_mono [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) {S T : Finset ι} (hST : S ⊆ T) :
    jerBound R ζ S ≤ jerBound R ζ T :=
  jerBound_le_iff.mpr fun _ hA ↦
    (Finset.card_le_card (Finset.inter_subset_inter_right hST)).trans (card_inter_le_jerBound hA T)

theorem jerBound_union_le [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S₁ S₂ : Finset ι) :
    jerBound R ζ (S₁ ∪ S₂) ≤ jerBound R ζ S₁ + jerBound R ζ S₂ := by
  rw [jerBound_le_iff]
  intro A hA
  calc
    #((S₁ ∪ S₂) ∩ A) = #(S₁ ∩ A ∪ S₂ ∩ A) := by rw [Finset.union_inter_distrib_right]
    _ ≤ #(S₁ ∩ A) + #(S₂ ∩ A) := Finset.card_union_le _ _
    _ ≤ jerBound R ζ S₁ + jerBound R ζ S₂ :=
      Nat.add_le_add (card_inter_le_jerBound hA S₁) (card_inter_le_jerBound hA S₂)

theorem jerBound_apply_ref_le [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (k : κ) :
    jerBound R ζ (R k) ≤ ζ k := by
  rw [jerBound_le_iff]
  intro A hA
  rw [Finset.inter_comm]
  exact (mem_admissibleNulls_iff.mp hA) k

/-- Blanchard--Neuvial--Roquain (2020) characterization of admissible null configurations: a set
`A` is admissible for `(R, ζ)` if and only if `#(S ∩ A) ≤ jerBound R ζ S` for every selection
`S`. -/
theorem mem_admissibleNulls_iff_forall_card_inter_le_jerBound [Fintype ι] [DecidableEq ι]
    [Fintype κ] {R : κ → Finset ι} {ζ : κ → ℕ} {A : Finset ι} :
    A ∈ admissibleNulls R ζ ↔ ∀ S : Finset ι, #(S ∩ A) ≤ jerBound R ζ S := by
  refine ⟨fun hA S ↦ card_inter_le_jerBound hA S, fun hS ↦ ?_⟩
  rw [mem_admissibleNulls_iff]
  intro k
  rw [Finset.inter_comm]
  exact (hS (R k)).trans (jerBound_apply_ref_le R ζ k)

/-- The `DBNR` interpolation envelope associated with a reference family `(R, ζ)`:
`dbnrBound R ζ S = min_{Q ⊆ κ} (∑ k ∈ Q, min (ζ k) #(S ∩ R k) + #(S \ ⋃ k ∈ Q, R k))`. -/
def dbnrBound [DecidableEq ι] [Fintype κ] (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun Q : Finset κ ↦
    (∑ k ∈ Q, min (ζ k) #(S ∩ R k)) + #(S \ Q.biUnion R)

/-- Definitional equality for `dbnrBound`. -/
theorem dbnrBound_def [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) :
    dbnrBound R ζ S =
      Finset.univ.inf' Finset.univ_nonempty fun Q : Finset κ ↦
        (∑ k ∈ Q, min (ζ k) #(S ∩ R k)) + #(S \ Q.biUnion R) := by
  rfl

theorem dbnrBound_le_of_finset [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) (Q : Finset κ) :
    dbnrBound R ζ S ≤ (∑ k ∈ Q, min (ζ k) #(S ∩ R k)) + #(S \ Q.biUnion R) :=
  Finset.inf'_le (f := fun P : Finset κ ↦
    (∑ k ∈ P, min (ζ k) #(S ∩ R k)) + #(S \ P.biUnion R)) (Finset.mem_univ Q)

theorem exists_finset_eq_dbnrBound [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) :
    ∃ Q : Finset κ, (∑ k ∈ Q, min (ζ k) #(S ∩ R k)) + #(S \ Q.biUnion R) = dbnrBound R ζ S := by
  obtain ⟨Q, _, hEq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun Q : Finset κ ↦ (∑ k ∈ Q, min (ζ k) #(S ∩ R k)) + #(S \ Q.biUnion R))
  exact ⟨Q, hEq.symm⟩

@[simp]
theorem dbnrBound_empty [DecidableEq ι] [Fintype κ] (R : κ → Finset ι) (ζ : κ → ℕ) :
    dbnrBound R ζ ∅ = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have h0 := dbnrBound_le_of_finset R ζ ∅ ∅
  simpa using h0

theorem dbnrBound_le_card [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) :
    dbnrBound R ζ S ≤ #S := by
  simpa using dbnrBound_le_of_finset R ζ S ∅

theorem isCardBounded_dbnrBound [DecidableEq ι] [Fintype κ] (R : κ → Finset ι) (ζ : κ → ℕ) :
    IsCardBounded (dbnrBound R ζ) :=
  dbnrBound_le_card R ζ

theorem dbnrBound_apply_ref_le [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (k : κ) :
    dbnrBound R ζ (R k) ≤ ζ k := by
  have hle := dbnrBound_le_of_finset R ζ (R k) {k}
  have hbi : ({k} : Finset κ).biUnion R = R k := by ext i; simp
  rw [Finset.sum_singleton, Finset.inter_self, hbi, Finset.sdiff_self, Finset.card_empty,
    add_zero] at hle
  exact hle.trans (min_le_left _ _)

/-- Helper: removing an index `ℓ ∈ Q` with `#(S ∩ R ℓ) ≤ ζ ℓ` cannot increase the `DBNR` objective
function. -/
private theorem dbnr_objective_erase_le [DecidableEq ι] [DecidableEq κ]
    {R : κ → Finset ι} {ζ : κ → ℕ} {S : Finset ι}
    {Q : Finset κ} {ℓ : κ} (hℓ : ℓ ∈ Q) (hle : #(S ∩ R ℓ) ≤ ζ ℓ) :
    (∑ k ∈ Q.erase ℓ, min (ζ k) #(S ∩ R k)) + #(S \ (Q.erase ℓ).biUnion R) ≤
      (∑ k ∈ Q, min (ζ k) #(S ∩ R k)) + #(S \ Q.biUnion R) := by
  have hsum :
      ∑ k ∈ Q, min (ζ k) #(S ∩ R k) =
        min (ζ ℓ) #(S ∩ R ℓ) + ∑ k ∈ Q.erase ℓ, min (ζ k) #(S ∩ R k) := by
    rw [← Finset.add_sum_erase Q (fun k ↦ min (ζ k) #(S ∩ R k)) hℓ]
  have hmin : min (ζ ℓ) #(S ∩ R ℓ) = #(S ∩ R ℓ) := min_eq_right hle
  have hcov : S \ (Q.erase ℓ).biUnion R ⊆ (S \ Q.biUnion R) ∪ (S ∩ R ℓ) := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at hi
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter]
    by_cases hiR : i ∈ R ℓ
    · exact Or.inr ⟨hi.1, hiR⟩
    · refine Or.inl ⟨hi.1, ?_⟩
      rintro ⟨k, hkQ, hik⟩
      exact hi.2 ⟨k, Finset.mem_erase.mpr ⟨fun hk_eq ↦ hiR (hk_eq ▸ hik), hkQ⟩, hik⟩
  have hcard : #(S \ (Q.erase ℓ).biUnion R) ≤ #(S \ Q.biUnion R) + #(S ∩ R ℓ) :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  omega

/-- The minimum in `dbnrBound` is attained on an index subset `Q` every member of which has
strict excess `ζ k < #(S ∩ R k)`. -/
theorem exists_strict_excess_eq_dbnrBound [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) :
    ∃ Q : Finset κ,
      (∀ k ∈ Q, ζ k < #(S ∩ R k)) ∧
      (∑ k ∈ Q, ζ k) + #(S \ Q.biUnion R) = dbnrBound R ζ S := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := exists_finset_eq_dbnrBound R ζ S
  suffices h : ∀ n : ℕ, ∀ Q : Finset κ, #Q = n →
      (∑ k ∈ Q, min (ζ k) #(S ∩ R k)) + #(S \ Q.biUnion R) = dbnrBound R ζ S →
      ∃ Q' : Finset κ,
        (∀ k ∈ Q', ζ k < #(S ∩ R k)) ∧
        (∑ k ∈ Q', ζ k) + #(S \ Q'.biUnion R) = dbnrBound R ζ S from
    h #Q₀ Q₀ rfl hQ₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hcard hEq
    by_cases hstrict : ∀ k ∈ Q, ζ k < #(S ∩ R k)
    · refine ⟨Q, hstrict, ?_⟩
      have hsum : ∑ k ∈ Q, min (ζ k) #(S ∩ R k) = ∑ k ∈ Q, ζ k :=
        Finset.sum_congr rfl fun k hk ↦ min_eq_left (hstrict k hk).le
      rwa [hsum] at hEq
    · push Not at hstrict
      obtain ⟨ℓ, hℓ, hle⟩ := hstrict
      have herase_le := dbnr_objective_erase_le hℓ hle
      have hge : dbnrBound R ζ S ≤
          (∑ k ∈ Q.erase ℓ, min (ζ k) #(S ∩ R k)) + #(S \ (Q.erase ℓ).biUnion R) :=
        dbnrBound_le_of_finset R ζ S (Q.erase ℓ)
      have herase_eq :
          (∑ k ∈ Q.erase ℓ, min (ζ k) #(S ∩ R k)) + #(S \ (Q.erase ℓ).biUnion R) =
            dbnrBound R ζ S :=
        le_antisymm (herase_le.trans hEq.le) hge
      have hlt : #(Q.erase ℓ) < n := hcard ▸ Finset.card_erase_lt_of_mem hℓ
      exact ih #(Q.erase ℓ) hlt (Q.erase ℓ) rfl herase_eq

/-- Simplified formula for `dbnrBound`: the `min (ζ k) #(S ∩ R k)` inside the sum can be replaced
by `ζ k`. -/
theorem dbnrBound_eq_inf'_sum_add_card_sdiff [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) :
    dbnrBound R ζ S =
      Finset.univ.inf' Finset.univ_nonempty fun Q : Finset κ ↦
        (∑ k ∈ Q, ζ k) + #(S \ Q.biUnion R) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro Q _
    refine (dbnrBound_le_of_finset R ζ S Q).trans ?_
    exact Nat.add_le_add_right
      (Finset.sum_le_sum fun k _ ↦ min_le_left _ _) _
  · obtain ⟨Q, _, hEq⟩ := exists_strict_excess_eq_dbnrBound R ζ S
    rw [← hEq]
    exact Finset.inf'_le (f := fun P : Finset κ ↦ (∑ k ∈ P, ζ k) + #(S \ P.biUnion R))
      (Finset.mem_univ Q)

theorem dbnrBound_le_sum_add_card_sdiff [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) (Q : Finset κ) :
    dbnrBound R ζ S ≤ (∑ k ∈ Q, ζ k) + #(S \ Q.biUnion R) := by
  rw [dbnrBound_eq_inf'_sum_add_card_sdiff]
  exact Finset.inf'_le (f := fun P : Finset κ ↦ (∑ k ∈ P, ζ k) + #(S \ P.biUnion R))
    (Finset.mem_univ Q)

theorem dbnrBound_mono [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) {S T : Finset ι} (hST : S ⊆ T) :
    dbnrBound R ζ S ≤ dbnrBound R ζ T := by
  rw [dbnrBound_eq_inf'_sum_add_card_sdiff R ζ T, Finset.le_inf'_iff]
  intro Q _
  refine (dbnrBound_le_sum_add_card_sdiff R ζ S Q).trans ?_
  exact Nat.add_le_add_left (Finset.card_le_card (Finset.sdiff_subset_sdiff hST Subset.rfl)) _

theorem dbnrBound_union_le [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S₁ S₂ : Finset ι) :
    dbnrBound R ζ (S₁ ∪ S₂) ≤ dbnrBound R ζ S₁ + dbnrBound R ζ S₂ := by
  classical
  obtain ⟨Q₁, _, hQ₁⟩ := exists_strict_excess_eq_dbnrBound R ζ S₁
  obtain ⟨Q₂, _, hQ₂⟩ := exists_strict_excess_eq_dbnrBound R ζ S₂
  rw [← hQ₁, ← hQ₂]
  have hle := dbnrBound_le_sum_add_card_sdiff R ζ (S₁ ∪ S₂) (Q₁ ∪ Q₂)
  refine hle.trans ?_
  have hdisj : Disjoint Q₁ (Q₂ \ Q₁) := disjoint_sdiff_self_right
  have hsum : ∑ k ∈ Q₁ ∪ Q₂, ζ k ≤ ∑ k ∈ Q₁, ζ k + ∑ k ∈ Q₂, ζ k := by
    calc
      ∑ k ∈ Q₁ ∪ Q₂, ζ k = ∑ k ∈ Q₁ ∪ (Q₂ \ Q₁), ζ k := by rw [Finset.union_sdiff_self_eq_union]
      _ = ∑ k ∈ Q₁, ζ k + ∑ k ∈ Q₂ \ Q₁, ζ k := Finset.sum_union hdisj
      _ ≤ ∑ k ∈ Q₁, ζ k + ∑ k ∈ Q₂, ζ k :=
        Nat.add_le_add_left (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _
  have hcard : #((S₁ ∪ S₂) \ (Q₁ ∪ Q₂).biUnion R) ≤
      #(S₁ \ Q₁.biUnion R) + #(S₂ \ Q₂.biUnion R) := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion] at hi
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    rcases hi.1 with hi1 | hi2
    · exact Or.inl ⟨hi1, fun hbi ↦ hi.2 <| by
        obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hbi
        exact ⟨k, Finset.mem_union_left Q₂ hk, hik⟩⟩
    · exact Or.inr ⟨hi2, fun hbi ↦ hi.2 <| by
        obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hbi
        exact ⟨k, Finset.mem_union_right Q₁ hk, hik⟩⟩
  omega

end ReferenceFamily

/-! ### Comparison `jerBound ≤ dbnrBound` and JER-controlled envelope validity -/

section JerVsDbnr

variable {ι κ 𝒳 : Type*}

/-- For every reference family `(R, ζ)` and every selection `S`, `jerBound R ζ S ≤ dbnrBound R ζ S`.
-/
theorem jerBound_le_dbnrBound [Fintype ι] [DecidableEq ι] [Fintype κ]
    (R : κ → Finset ι) (ζ : κ → ℕ) (S : Finset ι) :
    jerBound R ζ S ≤ dbnrBound R ζ S := by
  rw [dbnrBound_eq_inf'_sum_add_card_sdiff, Finset.le_inf'_iff]
  intro Q _
  rw [jerBound_le_iff]
  intro A hA
  rw [mem_admissibleNulls_iff] at hA
  have hsub : S ∩ A ⊆ (Q.biUnion fun k ↦ A ∩ R k) ∪ (S \ Q.biUnion R) := by
    intro i hi
    rw [Finset.mem_inter] at hi
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_biUnion]
    by_cases hbi : ∃ k ∈ Q, i ∈ R k
    · obtain ⟨k, hk, hik⟩ := hbi
      exact Or.inl ⟨k, hk, Finset.mem_inter.mpr ⟨hi.2, hik⟩⟩
    · exact Or.inr ⟨hi.1, hbi⟩
  calc
    #(S ∩ A) ≤ #((Q.biUnion fun k ↦ A ∩ R k) ∪ (S \ Q.biUnion R)) := Finset.card_le_card hsub
    _ ≤ #(Q.biUnion fun k ↦ A ∩ R k) + #(S \ Q.biUnion R) := Finset.card_union_le _ _
    _ ≤ (∑ k ∈ Q, #(A ∩ R k)) + #(S \ Q.biUnion R) :=
      Nat.add_le_add_right Finset.card_biUnion_le _
    _ ≤ (∑ k ∈ Q, ζ k) + #(S \ Q.biUnion R) :=
      Nat.add_le_add_right (Finset.sum_le_sum fun k _ ↦ hA k) _

section JERValidity

variable [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]

/-- The Joint Error Rate (`JER`) of a data-dependent reference family `(R, ζ)` over a statistical
family `ℱ` is `sup_{μ ∈ ℱ} μ.real {x | ∃ k, ζ x k < falseDiscoveries H μ (R x k)}`. -/
noncomputable def jointErrorRate (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳))
    (R : 𝒳 → κ → Finset ι) (ζ : 𝒳 → κ → ℕ) : ℝ :=
  sSup ((fun μ ↦ μ.real {x | ∃ k : κ, ζ x k < falseDiscoveries H μ (R x k)}) '' ℱ)

/-- Definitional equality for `jointErrorRate`. -/
theorem jointErrorRate_def (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳))
    (R : 𝒳 → κ → Finset ι) (ζ : 𝒳 → κ → ℕ) :
    jointErrorRate H ℱ R ζ =
      sSup ((fun μ ↦ μ.real {x | ∃ k : κ, ζ x k < falseDiscoveries H μ (R x k)}) '' ℱ) := by
  rfl

/-- A data-dependent reference family `(R, ζ)` has Joint Error Rate (`JER`) controlled at level
`α` over `ℱ` when `μ.real {x | ∃ k, ζ x k < falseDiscoveries H μ (R x k)} ≤ α` for all `μ ∈ ℱ`.
-/
@[expose]
def HasControlledJER (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) (α : ℝ)
    (R : 𝒳 → κ → Finset ι) (ζ : 𝒳 → κ → ℕ) : Prop :=
  ∀ μ ∈ ℱ, μ.real {x | ∃ k : κ, ζ x k < falseDiscoveries H μ (R x k)} ≤ α

/-- Definitional equality for `HasControlledJER`. -/
theorem hasControlledJER_def (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) (α : ℝ)
    (R : 𝒳 → κ → Finset ι) (ζ : 𝒳 → κ → ℕ) :
    HasControlledJER H ℱ α R ζ =
      ∀ μ ∈ ℱ, μ.real {x | ∃ k : κ, ζ x k < falseDiscoveries H μ (R x k)} ≤ α :=
  rfl

theorem hasControlledJER_iff (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) (α : ℝ)
    (R : 𝒳 → κ → Finset ι) (ζ : 𝒳 → κ → ℕ) :
    HasControlledJER H ℱ α R ζ ↔
      ∀ μ ∈ ℱ, μ.real {x | ∃ k : κ, ζ x k < falseDiscoveries H μ (R x k)} ≤ α :=
  Iff.rfl

theorem jointErrorRate_le_iff_hasControlledJER {H : ι → Set (Measure 𝒳)}
    {ℱ : Set (Measure 𝒳)} (hℱ : ℱ.Nonempty) (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    {α : ℝ} {R : 𝒳 → κ → Finset ι} {ζ : 𝒳 → κ → ℕ} :
    jointErrorRate H ℱ R ζ ≤ α ↔ HasControlledJER H ℱ α R ζ := by
  have hbdd :
      BddAbove ((fun μ ↦ μ.real {x | ∃ k : κ, ζ x k < falseDiscoveries H μ (R x k)}) '' ℱ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hprob μ hμ
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  rw [jointErrorRate_def, csSup_le_iff hbdd (hℱ.image _), hasControlledJER_iff]
  simp

/-- Helper: finite `Finset.sup` of measurable `ℕ`-valued functions is measurable. -/
private theorem measurable_finset_sup {α : Type*} (s : Finset α)
    (f : α → 𝒳 → ℕ) (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable fun x ↦ s.sup fun a ↦ f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    have hsup : (fun x ↦ (insert a s).sup fun b ↦ f b x) =
        fun x ↦ max (f a x) (s.sup fun b ↦ f b x) := by ext x; exact Finset.sup_insert
    rw [hsup]
    exact (hf a (Finset.mem_insert_self a s)).max (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Helper: nonempty `Finset.inf'` of measurable `ℕ`-valued functions is measurable. -/
private theorem measurable_finset_inf' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → 𝒳 → ℕ) (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable fun x ↦ s.inf' hs fun a ↦ f a x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hsing : (fun x ↦ ({a} : Finset α).inf' (Finset.singleton_nonempty a) fun b ↦ f b x) =
        f a := by ext x; exact Finset.inf'_singleton (f := fun b ↦ f b x)
    rw [hsing]
    exact hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcons : (fun x ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) fun b ↦ f b x) =
        fun x ↦ min (f a x) (s.inf' hs fun b ↦ f b x) := by
      ext x; exact Finset.inf'_cons (f := fun b ↦ f b x) hs
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a s)).min (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- For a fixed selection `S`, `x ↦ jerBound (R x) (ζ x) S` is measurable whenever every region
`x ↦ R x k` and threshold `x ↦ ζ x k` is measurable. -/
theorem measurable_jerBound [Fintype κ]
    {R : 𝒳 → κ → Finset ι} {ζ : 𝒳 → κ → ℕ}
    (hR : ∀ k : κ, Measurable fun x ↦ R x k) (hζ : ∀ k : κ, Measurable fun x ↦ ζ x k)
    (S : Finset ι) :
    Measurable fun x ↦ jerBound (R x) (ζ x) S := by
  classical
  have hmem : ∀ i k, MeasurableSet {x | i ∈ R x k} := fun i k ↦
    measurableSet_setOfPred.mpr (measurable_finset_iff.mp (hR k) i)
  have hinter : ∀ (A : Finset ι) (k : κ), Measurable fun x ↦ #(A ∩ R x k) := fun A k ↦ by
    have heq : (fun x ↦ #(A ∩ R x k)) = fun x ↦ ∑ i ∈ A, if i ∈ R x k then 1 else 0 := by
      ext x; rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    rw [heq]
    exact Finset.measurable_sum A fun i _ ↦
      Measurable.ite (hmem i k) measurable_const measurable_const
  have hadm : ∀ A : Finset ι, MeasurableSet {x | A ∈ admissibleNulls (R x) (ζ x)} := fun A ↦ by
    have hset : {x | A ∈ admissibleNulls (R x) (ζ x)} = ⋂ k : κ, {x | #(A ∩ R x k) ≤ ζ x k} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_admissibleNulls_iff]
    rw [hset]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le (hinter A k) (hζ k)
  have hsup_eq : (fun x ↦ jerBound (R x) (ζ x) S) =
      fun x ↦ (Finset.univ : Finset (Finset ι)).sup
        fun A ↦ if A ∈ admissibleNulls (R x) (ζ x) then #(S ∩ A) else 0 := by
    ext x; rw [jerBound_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun A hA ↦ ?_
      have hle := Finset.le_sup (f := fun B ↦ if B ∈ admissibleNulls (R x) (ζ x) then #(S ∩ B)
        else 0) (Finset.mem_univ A)
      simpa only [hA, ↓reduceIte] using hle
    · refine Finset.sup_le fun A _ ↦ ?_
      split_ifs with hA
      · exact Finset.le_sup (f := fun B ↦ #(S ∩ B)) hA
      · exact Nat.zero_le _
  rw [hsup_eq]
  exact measurable_finset_sup Finset.univ _ fun A _ ↦
    Measurable.ite (hadm A) measurable_const measurable_const

omit [Fintype ι] in
/-- For a fixed selection `S`, `x ↦ dbnrBound (R x) (ζ x) S` is measurable whenever every region
`x ↦ R x k` and threshold `x ↦ ζ x k` is measurable. -/
theorem measurable_dbnrBound [Fintype κ]
    {R : 𝒳 → κ → Finset ι} {ζ : 𝒳 → κ → ℕ}
    (hR : ∀ k : κ, Measurable fun x ↦ R x k) (hζ : ∀ k : κ, Measurable fun x ↦ ζ x k)
    (S : Finset ι) :
    Measurable fun x ↦ dbnrBound (R x) (ζ x) S := by
  classical
  have hmem : ∀ i k, MeasurableSet {x | i ∈ R x k} := fun i k ↦
    measurableSet_setOfPred.mpr (measurable_finset_iff.mp (hR k) i)
  have hinter : ∀ k : κ, Measurable fun x ↦ #(S ∩ R x k) := fun k ↦ by
    have heq : (fun x ↦ #(S ∩ R x k)) = fun x ↦ ∑ i ∈ S, if i ∈ R x k then 1 else 0 := by
      ext x; rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    rw [heq]
    exact Finset.measurable_sum S fun i _ ↦
      Measurable.ite (hmem i k) measurable_const measurable_const
  have hQ : ∀ Q : Finset κ, Measurable fun x ↦
      (∑ k ∈ Q, min (ζ x k) #(S ∩ R x k)) + #(S \ Q.biUnion (R x)) := fun Q ↦ by
    refine Measurable.add (Finset.measurable_sum Q fun k _ ↦ (hζ k).min (hinter k)) ?_
    have hsdiff : (fun x ↦ #(S \ Q.biUnion (R x))) =
        fun x ↦ ∑ i ∈ S, if ∀ k ∈ Q, i ∉ R x k then 1 else 0 := by
      ext x
      rw [show S \ Q.biUnion (R x) = S.filter (fun i ↦ ∀ k ∈ Q, i ∉ R x k) from by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, not_exists,
          not_and], Finset.card_filter]
    rw [hsdiff]
    refine Finset.measurable_sum S fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
    have hset : {x | ∀ k ∈ Q, i ∉ R x k} = ⋂ k ∈ Q, {x | i ∈ R x k}ᶜ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    rw [hset]
    exact MeasurableSet.biInter Q.countable_toSet fun k _ ↦ (hmem i k).compl
  exact measurable_finset_inf' Finset.univ Finset.univ_nonempty _ fun Q _ ↦ hQ Q

/-- Helper: on any outcome `x` outside the JER excess event, `falseDiscoveries H μ S ≤ V x S`
whenever `jerBound (R x) (ζ x) S ≤ V x S` for all `S`. -/
private theorem hasControlledJER_prob_ge_of_jerBound_le [Fintype κ]
    {H : ι → Set (Measure 𝒳)} {ℱ : Set (Measure 𝒳)} {α : ℝ}
    {R : 𝒳 → κ → Finset ι} {ζ : 𝒳 → κ → ℕ}
    (hjer : HasControlledJER H ℱ α R ζ) (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    {Vhat : 𝒳 → Finset ι → ℕ} (hle : ∀ x S, jerBound (R x) (ζ x) S ≤ Vhat x S)
    {μ : Measure 𝒳} (hμ : μ ∈ ℱ) :
    1 - α ≤ μ.real {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S} := by
  have : IsProbabilityMeasure μ := hprob μ hμ
  let F : Set 𝒳 := {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S}
  let E : Set 𝒳 := {x | ∃ k : κ, ζ x k < falseDiscoveries H μ (R x k)}
  have hcompl : Fᶜ ⊆ E := by
    intro x hx
    rw [Set.mem_compl_iff] at hx
    change ¬ ∀ S : Finset ι, falseDiscoveries H μ S ≤ Vhat x S at hx
    by_contra hnotE
    apply hx
    have hadm : trueNulls H μ ∈ admissibleNulls (R x) (ζ x) := by
      rw [mem_admissibleNulls_iff]
      intro k
      by_contra hlt
      apply hnotE
      refine ⟨k, ?_⟩
      rw [falseDiscoveries_def, Finset.inter_comm]
      exact Nat.lt_of_not_ge hlt
    intro S
    rw [falseDiscoveries_def]
    exact (card_inter_le_jerBound hadm S).trans (hle x S)
  have hunion : F ∪ E = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hx : x ∈ F
    · exact Or.inl hx
    · exact Or.inr (hcompl hx)
  have h1 : (1 : ℝ) ≤ μ.real F + μ.real E := by
    calc
      (1 : ℝ) = μ.real Set.univ := by simp
      _ = μ.real (F ∪ E) := by rw [hunion]
      _ ≤ μ.real F + μ.real E := measureReal_union_le F E
  have hE : μ.real E ≤ α := hjer μ hμ
  change 1 - α ≤ μ.real F
  linarith

/-- If `(R, ζ)` has Joint Error Rate controlled at level `α` over a family of probability measures
`ℱ` and the `jerBound` coverage events are measurable, then `fun x ↦ jerBound (R x) (ζ x)` is a
simultaneous confidence envelope at level `α`. -/
theorem HasControlledJER.isConfidenceEnvelope_jerBound [Fintype κ]
    {H : ι → Set (Measure 𝒳)} {ℱ : Set (Measure 𝒳)} {α : ℝ}
    {R : 𝒳 → κ → Finset ι} {ζ : 𝒳 → κ → ℕ}
    (hjer : HasControlledJER H ℱ α R ζ) (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    (hm : ∀ μ ∈ ℱ,
      MeasurableSet {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ jerBound (R x) (ζ x) S}) :
    IsConfidenceEnvelope H ℱ α (fun x ↦ jerBound (R x) (ζ x)) := fun μ hμ ↦
  ⟨hm μ hμ, hasControlledJER_prob_ge_of_jerBound_le hjer hprob (fun _ _ ↦ le_rfl) hμ⟩

/-- If `(R, ζ)` has Joint Error Rate controlled at level `α` over a family of probability measures
`ℱ` and each coordinate `R · k` and `ζ · k` is measurable, then `fun x ↦ jerBound (R x) (ζ x)` is
a simultaneous confidence envelope at level `α`. -/
theorem HasControlledJER.isConfidenceEnvelope_jerBound_of_measurable [Fintype κ]
    {H : ι → Set (Measure 𝒳)} {ℱ : Set (Measure 𝒳)} {α : ℝ}
    {R : 𝒳 → κ → Finset ι} {ζ : 𝒳 → κ → ℕ}
    (hjer : HasControlledJER H ℱ α R ζ) (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    (hR_meas : ∀ k : κ, Measurable fun x ↦ R x k)
    (hζ_meas : ∀ k : κ, Measurable fun x ↦ ζ x k) :
    IsConfidenceEnvelope H ℱ α (fun x ↦ jerBound (R x) (ζ x)) :=
  hjer.isConfidenceEnvelope_jerBound hprob fun μ _ ↦
    measurableSet_forall_falseDiscoveries_le H μ fun S ↦
      measurable_jerBound hR_meas hζ_meas S

/-- If `(R, ζ)` has Joint Error Rate controlled at level `α` over a family of probability measures
`ℱ` and the `dbnrBound` coverage events are measurable, then `fun x ↦ dbnrBound (R x) (ζ x)` is a
simultaneous confidence envelope at level `α`. -/
theorem HasControlledJER.isConfidenceEnvelope_dbnrBound [Fintype κ]
    {H : ι → Set (Measure 𝒳)} {ℱ : Set (Measure 𝒳)} {α : ℝ}
    {R : 𝒳 → κ → Finset ι} {ζ : 𝒳 → κ → ℕ}
    (hjer : HasControlledJER H ℱ α R ζ) (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    (hm : ∀ μ ∈ ℱ,
      MeasurableSet {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ dbnrBound (R x) (ζ x) S}) :
    IsConfidenceEnvelope H ℱ α (fun x ↦ dbnrBound (R x) (ζ x)) := fun μ hμ ↦
  ⟨hm μ hμ,
    hasControlledJER_prob_ge_of_jerBound_le hjer hprob
      (fun x S ↦ jerBound_le_dbnrBound (R x) (ζ x) S) hμ⟩

/-- If `(R, ζ)` has Joint Error Rate controlled at level `α` over a family of probability measures
`ℱ` and each coordinate `R · k` and `ζ · k` is measurable, then `fun x ↦ dbnrBound (R x) (ζ x)`
is a simultaneous confidence envelope at level `α`. -/
theorem HasControlledJER.isConfidenceEnvelope_dbnrBound_of_measurable [Fintype κ]
    {H : ι → Set (Measure 𝒳)} {ℱ : Set (Measure 𝒳)} {α : ℝ}
    {R : 𝒳 → κ → Finset ι} {ζ : 𝒳 → κ → ℕ}
    (hjer : HasControlledJER H ℱ α R ζ) (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    (hR_meas : ∀ k : κ, Measurable fun x ↦ R x k)
    (hζ_meas : ∀ k : κ, Measurable fun x ↦ ζ x k) :
    IsConfidenceEnvelope H ℱ α (fun x ↦ dbnrBound (R x) (ζ x)) :=
  hjer.isConfidenceEnvelope_dbnrBound hprob fun μ _ ↦
    measurableSet_forall_falseDiscoveries_le H μ fun S ↦
      measurable_dbnrBound hR_meas hζ_meas S

end JERValidity

end JerVsDbnr

/-! ### Forest / laminar structure and exact equality `jerBound = dbnrBound` -/

section ForestDuality

variable {ι κ : Type*}

/-- A reference family `R : κ → Finset ι` has a forest (laminar) structure when any two regions
either are disjoint or one is contained in the other: `R k ∩ R k' ∈ {∅, R k, R k'}`. -/
def IsForestStructured [DecidableEq ι] (R : κ → Finset ι) : Prop :=
  ∀ k k' : κ, R k ∩ R k' = ∅ ∨ R k ∩ R k' = R k ∨ R k ∩ R k' = R k'

/-- Definitional equality for `IsForestStructured`. -/
theorem isForestStructured_def [DecidableEq ι] (R : κ → Finset ι) :
    IsForestStructured R =
      ∀ k k' : κ, R k ∩ R k' = ∅ ∨ R k ∩ R k' = R k ∨ R k ∩ R k' = R k' := by
  rfl

/-- Forest structure is equivalent to pairwise laminarity (`TauCeti.NestedOrDisjoint`) of the
reference regions. -/
theorem isForestStructured_iff_nestedOrDisjoint [DecidableEq ι] (R : κ → Finset ι) :
    IsForestStructured R ↔ ∀ k k' : κ, TauCeti.NestedOrDisjoint (R k) (R k') := by
  refine forall₂_congr fun k k' ↦ ?_
  rw [TauCeti.nestedOrDisjoint_def, Finset.disjoint_iff_inter_eq_empty,
    Finset.inter_eq_left, Finset.inter_eq_right]
  tauto

/-- Inductive forest-duality construction on a finite index subset `K : Finset κ` whose indexed
regions are pairwise `NestedOrDisjoint`. Constructs an admissible null set `A ⊆ S` (for `K`)
and a sub-collection `Q ⊆ K` realizing `#A = ∑ k ∈ Q, ζ k + #(S \ Q.biUnion R)`. -/
private theorem exists_forest_certificate_aux [DecidableEq ι]
    {R : κ → Finset ι} (hR : ∀ k k' : κ, TauCeti.NestedOrDisjoint (R k) (R k'))
    (ζ : κ → ℕ) :
    ∀ n : ℕ, ∀ K : Finset κ, #K = n → ∀ S : Finset ι,
      ∃ A ⊆ S, ∃ Q ⊆ K,
        (∀ k ∈ K, #(A ∩ R k) ≤ ζ k) ∧
        #A = (∑ k ∈ Q, ζ k) + #(S \ Q.biUnion R) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hK S
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · refine ⟨S, Subset.rfl, ∅, Subset.rfl, ?_, by simp⟩
      intro k hk
      simp at hk
    · obtain ⟨k₀, hk₀K, hk₀max⟩ := Finset.exists_max_image K (fun k ↦ #(R k)) hKne
      by_cases hR₀ : R k₀ = ∅
      · refine ⟨S, Subset.rfl, ∅, Finset.empty_subset K, ?_, by simp⟩
        intro k hkK
        have hcard0 : #(R k) = 0 := Nat.eq_zero_of_le_zero ((hk₀max k hkK).trans (by simp [hR₀]))
        have hRk0 : R k = ∅ := Finset.card_eq_zero.mp hcard0
        simp [hRk0]
      · let K_sub := K.filter fun k ↦ R k ⊆ R k₀
        by_cases hsub_eq : K_sub = K
        · let K_strict := K.filter fun k ↦ R k ⊂ R k₀
          have hk₀_not_strict : k₀ ∉ K_strict := by simp [K_strict]
          have hstrict_lt : #K_strict < n := by
            rw [← hK]
            exact Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq ↦
                hk₀_not_strict (hEq ▸ hk₀K)⟩)
          obtain ⟨A', hA'sub, Q', hQ'sub, hA'adm, hA'eq⟩ :=
            ih #K_strict hstrict_lt K_strict rfl (S ∩ R k₀)
          let K_top := K.filter fun k ↦ R k = R k₀
          have hk₀_top : k₀ ∈ K_top := Finset.mem_filter.mpr ⟨hk₀K, rfl⟩
          obtain ⟨k_min, hk_min_top, hk_min_le⟩ :=
            Finset.exists_min_image K_top ζ ⟨k₀, hk₀_top⟩
          have hk_min_mem : k_min ∈ K := (Finset.mem_filter.mp hk_min_top).1
          have hk_min_eq : R k_min = R k₀ := (Finset.mem_filter.mp hk_min_top).2
          by_cases hle_top : #A' ≤ ζ k_min
          · refine ⟨A' ∪ (S \ R k₀), Finset.union_subset
              (hA'sub.trans Finset.inter_subset_left) Finset.sdiff_subset,
              Q', hQ'sub.trans (Finset.filter_subset _ _), ?_, ?_⟩
            · intro k hkK
              have hk_sub : R k ⊆ R k₀ := by
                have hk_in : k ∈ K_sub := hsub_eq ▸ hkK
                exact (Finset.mem_filter.mp hk_in).2
              have hdisj_sdiff : Disjoint (S \ R k₀) (R k) :=
                Finset.disjoint_left.mpr fun i hi hiRk ↦ (Finset.mem_sdiff.mp hi).2 (hk_sub hiRk)
              have hinter_eq : (A' ∪ (S \ R k₀)) ∩ R k = A' ∩ R k := by
                rw [Finset.union_inter_distrib_right,
                  Finset.disjoint_iff_inter_eq_empty.mp hdisj_sdiff, Finset.union_empty]
              rw [hinter_eq]
              rcases eq_or_ssubset_of_subset hk_sub with hEq | hssub
              · have hk_top : k ∈ K_top := Finset.mem_filter.mpr ⟨hkK, hEq⟩
                have hA'Rk : A' ∩ R k = A' := by
                  rw [hEq, Finset.inter_eq_left.mpr (hA'sub.trans Finset.inter_subset_right)]
                rw [hA'Rk]
                exact hle_top.trans (hk_min_le k hk_top)
              · exact hA'adm k (Finset.mem_filter.mpr ⟨hkK, hssub⟩)
            · have hdisj_A'_sdiff : Disjoint A' (S \ R k₀) :=
                Finset.disjoint_left.mpr fun i hiA hiS ↦
                  (Finset.mem_sdiff.mp hiS).2 (Finset.mem_inter.mp (hA'sub hiA)).2
              have hsdiff_eq : (S \ Q'.biUnion R) =
                  ((S ∩ R k₀) \ Q'.biUnion R) ∪ (S \ R k₀) := by
                ext i
                simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
                  Finset.mem_biUnion]
                constructor
                · rintro ⟨hiS, hnot⟩
                  by_cases hiR₀ : i ∈ R k₀
                  · exact Or.inl ⟨⟨hiS, hiR₀⟩, hnot⟩
                  · exact Or.inr ⟨hiS, hiR₀⟩
                · rintro (⟨⟨hiS, _⟩, hnot⟩ | ⟨hiS, hiR₀⟩)
                  · exact ⟨hiS, hnot⟩
                  · refine ⟨hiS, ?_⟩
                    rintro ⟨k, hkQ', hik⟩
                    have hk_strict := (Finset.mem_filter.mp (hQ'sub hkQ')).2
                    exact hiR₀ (hk_strict.1 hik)
              have hdisj_rem : Disjoint ((S ∩ R k₀) \ Q'.biUnion R) (S \ R k₀) :=
                Finset.disjoint_left.mpr fun i hi1 hi2 ↦
                  (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi1).1).2
              rw [Finset.card_union_of_disjoint hdisj_A'_sdiff, hA'eq, hsdiff_eq,
                Finset.card_union_of_disjoint hdisj_rem]
              omega
          · push Not at hle_top
            obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hle_top.le
            refine ⟨B ∪ (S \ R k₀), Finset.union_subset
              ((hBsub.trans hA'sub).trans Finset.inter_subset_left) Finset.sdiff_subset,
              {k_min}, Finset.singleton_subset_iff.mpr hk_min_mem, ?_, ?_⟩
            · intro k hkK
              have hk_sub : R k ⊆ R k₀ := by
                have hk_in : k ∈ K_sub := hsub_eq ▸ hkK
                exact (Finset.mem_filter.mp hk_in).2
              have hdisj_sdiff : Disjoint (S \ R k₀) (R k) :=
                Finset.disjoint_left.mpr fun i hi hiRk ↦ (Finset.mem_sdiff.mp hi).2 (hk_sub hiRk)
              have hinter_eq : (B ∪ (S \ R k₀)) ∩ R k = B ∩ R k := by
                rw [Finset.union_inter_distrib_right,
                  Finset.disjoint_iff_inter_eq_empty.mp hdisj_sdiff, Finset.union_empty]
              rw [hinter_eq]
              rcases eq_or_ssubset_of_subset hk_sub with hEq | hssub
              · have hk_top : k ∈ K_top := Finset.mem_filter.mpr ⟨hkK, hEq⟩
                have hBRk : B ∩ R k = B := by
                  rw [hEq]
                  exact Finset.inter_eq_left.mpr
                    ((hBsub.trans hA'sub).trans Finset.inter_subset_right)
                rw [hBRk, hBcard]
                exact hk_min_le k hk_top
              · exact (Finset.card_le_card (Finset.inter_subset_inter_right hBsub)).trans
                  (hA'adm k (Finset.mem_filter.mpr ⟨hkK, hssub⟩))
            · have hdisj_B_sdiff : Disjoint B (S \ R k₀) :=
                Finset.disjoint_left.mpr fun i hiB hiS ↦
                  (Finset.mem_sdiff.mp hiS).2 (Finset.mem_inter.mp (hA'sub (hBsub hiB))).2
              have hbi_single : ({k_min} : Finset κ).biUnion R = R k_min := by ext i; simp
              rw [Finset.card_union_of_disjoint hdisj_B_sdiff, hBcard, Finset.sum_singleton,
                hbi_single, hk_min_eq]
        · let K_disj := K \ K_sub
          have hK_sub_lt : #K_sub < n := by
            rw [← hK]
            exact Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hsub_eq⟩)
          have hK_disj_lt : #K_disj < n := by
            rw [← hK]
            have hk₀_sub : k₀ ∈ K_sub := Finset.mem_filter.mpr ⟨hk₀K, Subset.rfl⟩
            exact Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq ↦ by
                have hk₀_disj : k₀ ∈ K_disj := hEq ▸ hk₀K
                exact (Finset.mem_sdiff.mp hk₀_disj).2 hk₀_sub⟩)
          obtain ⟨A₁, hA₁sub, Q₁, hQ₁sub, hA₁adm, hA₁eq⟩ :=
            ih #K_sub hK_sub_lt K_sub rfl (S ∩ R k₀)
          obtain ⟨A₂, hA₂sub, Q₂, hQ₂sub, hA₂adm, hA₂eq⟩ :=
            ih #K_disj hK_disj_lt K_disj rfl (S \ R k₀)
          have hdisj_K : ∀ k ∈ K_disj, Disjoint (R k) (R k₀) := by
            intro k hk
            rw [Finset.mem_sdiff] at hk
            have hnot_sub : ¬ R k ⊆ R k₀ := fun hsub ↦ hk.2 (Finset.mem_filter.mpr ⟨hk.1, hsub⟩)
            have hnest_k := (TauCeti.nestedOrDisjoint_def).mp (hR k k₀)
            rcases hnest_k with hsub | hsup | hdisj
            · exact absurd hsub hnot_sub
            · have hEq : R k₀ = R k := Finset.eq_of_subset_of_card_le hsup (hk₀max k hk.1)
              exact absurd hEq.symm.subset hnot_sub
            · exact hdisj
          have hdisj_A₁₂ : Disjoint A₁ A₂ :=
            Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
              (Finset.mem_sdiff.mp (hA₂sub hi₂)).2 (Finset.mem_inter.mp (hA₁sub hi₁)).2
          have hdisj_Q₁₂ : Disjoint Q₁ Q₂ :=
            (disjoint_sdiff_self_right (x := K_sub) (y := K)).mono hQ₁sub hQ₂sub
          refine ⟨A₁ ∪ A₂, Finset.union_subset
            (hA₁sub.trans Finset.inter_subset_left) (hA₂sub.trans Finset.sdiff_subset),
            Q₁ ∪ Q₂, Finset.union_subset (hQ₁sub.trans (Finset.filter_subset _ _))
              (hQ₂sub.trans Finset.sdiff_subset), ?_, ?_⟩
          · intro k hkK
            by_cases hk_sub : k ∈ K_sub
            · have hRk_sub : R k ⊆ R k₀ := (Finset.mem_filter.mp hk_sub).2
              have hdisj_A₂_Rk : Disjoint A₂ (R k) :=
                Finset.disjoint_left.mpr fun i hi₂ hiRk ↦
                  (Finset.mem_sdiff.mp (hA₂sub hi₂)).2 (hRk_sub hiRk)
              rw [Finset.union_inter_distrib_right,
                Finset.disjoint_iff_inter_eq_empty.mp hdisj_A₂_Rk, Finset.union_empty]
              exact hA₁adm k hk_sub
            · have hk_disj : k ∈ K_disj := Finset.mem_sdiff.mpr ⟨hkK, hk_sub⟩
              have hdisj_A₁_Rk : Disjoint A₁ (R k) :=
                Finset.disjoint_left.mpr fun i hi₁ hiRk ↦
                  Finset.disjoint_left.mp (hdisj_K k hk_disj) hiRk
                    (Finset.mem_inter.mp (hA₁sub hi₁)).2
              rw [Finset.union_inter_distrib_right,
                Finset.disjoint_iff_inter_eq_empty.mp hdisj_A₁_Rk, Finset.empty_union]
              exact hA₂adm k hk_disj
          · have hsdiff_split :
                S \ (Q₁ ∪ Q₂).biUnion R =
                  ((S ∩ R k₀) \ Q₁.biUnion R) ∪ ((S \ R k₀) \ Q₂.biUnion R) := by
              ext i
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion]
              constructor
              · rintro ⟨hiS, hnot⟩
                by_cases hiR₀ : i ∈ R k₀
                · exact Or.inl ⟨⟨hiS, hiR₀⟩, fun ⟨k, hk, hik⟩ ↦
                    hnot ⟨k, Or.inl hk, hik⟩⟩
                · exact Or.inr ⟨⟨hiS, hiR₀⟩, fun ⟨k, hk, hik⟩ ↦
                    hnot ⟨k, Or.inr hk, hik⟩⟩
              · rintro (⟨⟨hiS, hiR₀⟩, hnot⟩ | ⟨⟨hiS, hiR₀⟩, hnot⟩)
                · refine ⟨hiS, ?_⟩
                  rintro ⟨k, hk₁ | hk₂, hik⟩
                  · exact hnot ⟨k, hk₁, hik⟩
                  · exact Finset.disjoint_left.mp (hdisj_K k (hQ₂sub hk₂)) hik hiR₀
                · refine ⟨hiS, ?_⟩
                  rintro ⟨k, hk₁ | hk₂, hik⟩
                  · exact hiR₀ ((Finset.mem_filter.mp (hQ₁sub hk₁)).2 hik)
                  · exact hnot ⟨k, hk₂, hik⟩
            have hdisj_rem :
                Disjoint ((S ∩ R k₀) \ Q₁.biUnion R) ((S \ R k₀) \ Q₂.biUnion R) :=
              Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
                (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi₂).1).2
                  (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi₁).1).2
            rw [Finset.card_union_of_disjoint hdisj_A₁₂, hA₁eq, hA₂eq,
              Finset.sum_union hdisj_Q₁₂, hsdiff_split, Finset.card_union_of_disjoint hdisj_rem]
            omega

/-- Durand--Blanchard--Neuvial--Roquain (2020) Theorem 1: if the reference family `R` has a
forest (laminar) structure, then `jerBound R ζ S = dbnrBound R ζ S` for every selection `S`. -/
theorem jerBound_eq_dbnrBound_of_isForestStructured [Fintype ι] [DecidableEq ι] [Fintype κ]
    {R : κ → Finset ι} (hR : IsForestStructured R) (ζ : κ → ℕ) (S : Finset ι) :
    jerBound R ζ S = dbnrBound R ζ S := by
  classical
  refine le_antisymm (jerBound_le_dbnrBound R ζ S) ?_
  have hnest := (isForestStructured_iff_nestedOrDisjoint R).mp hR
  obtain ⟨A, hAsub, Q, _, hAadm, hAeq⟩ :=
    exists_forest_certificate_aux hnest ζ (Fintype.card κ) Finset.univ rfl S
  have hA_mem : A ∈ admissibleNulls R ζ :=
    mem_admissibleNulls_iff.mpr fun k ↦ hAadm k (Finset.mem_univ k)
  calc
    dbnrBound R ζ S ≤ (∑ k ∈ Q, ζ k) + #(S \ Q.biUnion R) :=
      dbnrBound_le_sum_add_card_sdiff R ζ S Q
    _ = #A := hAeq.symm
    _ = #(S ∩ A) := by rw [Finset.inter_eq_right.mpr hAsub]
    _ ≤ jerBound R ζ S := card_inter_le_jerBound hA_mem S

/-- A reference family `R : κ → Finset ι` has a complete forest structure when it is forest-
structured, its regions cover `Finset.univ`, and every region having proper subregions is
partitioned by a sub-collection of its proper subregions. -/
def IsCompleteForest [Fintype ι] [DecidableEq ι] [Fintype κ] (R : κ → Finset ι) : Prop :=
  IsForestStructured R ∧
  Finset.univ.biUnion R = Finset.univ ∧
  ∀ k : κ, (Finset.univ.filter fun l ↦ R l ⊂ R k).Nonempty →
    ∃ P ⊆ Finset.univ.filter (fun l ↦ R l ⊂ R k),
      (P : Set κ).PairwiseDisjoint R ∧ P.biUnion R = R k

/-- Definitional equality for `IsCompleteForest`. -/
theorem isCompleteForest_def [Fintype ι] [DecidableEq ι] [Fintype κ] (R : κ → Finset ι) :
    IsCompleteForest R =
      (IsForestStructured R ∧
        Finset.univ.biUnion R = Finset.univ ∧
        ∀ k : κ, (Finset.univ.filter fun l ↦ R l ⊂ R k).Nonempty →
          ∃ P ⊆ Finset.univ.filter (fun l ↦ R l ⊂ R k),
            (P : Set κ).PairwiseDisjoint R ∧ P.biUnion R = R k) := by
  rfl

/-- Every pairwise-disjoint collection `Q` of regions from a complete forest `R` extends to a
pairwise-disjoint partition `P ⊇ Q` of `Finset.univ`. -/
theorem IsCompleteForest.exists_partition_refining [Fintype ι] [DecidableEq ι] [Fintype κ]
    {R : κ → Finset ι} (hR : IsCompleteForest R)
    {Q : Finset κ} (hQ : (Q : Set κ).PairwiseDisjoint R) :
    ∃ P : Finset κ, Q ⊆ P ∧ (P : Set κ).PairwiseDisjoint R ∧ P.biUnion R = Finset.univ := by
  classical
  have hnest : ∀ k k' : κ, TauCeti.NestedOrDisjoint (R k) (R k') :=
    (isForestStructured_iff_nestedOrDisjoint R).mp hR.1
  have hcov : Finset.univ.biUnion R = Finset.univ := hR.2.1
  suffices h : ∀ n : ℕ, ∀ P : Finset κ, #(Finset.univ \ P.biUnion R) = n →
      (P : Set κ).PairwiseDisjoint R →
      ∃ P' : Finset κ, P ⊆ P' ∧ (P' : Set κ).PairwiseDisjoint R ∧ P'.biUnion R = Finset.univ from
    h #(Finset.univ \ Q.biUnion R) Q rfl hQ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hn hP
    rcases (Finset.univ \ P.biUnion R).eq_empty_or_nonempty with hemp | hne
    · refine ⟨P, Subset.rfl, hP, ?_⟩
      rw [Finset.sdiff_eq_empty_iff_subset] at hemp
      exact Finset.Subset.antisymm (Finset.subset_univ _) hemp
    · obtain ⟨i, hi⟩ := hne
      rw [Finset.mem_sdiff] at hi
      have hi_not_bi : ¬ ∃ p ∈ P, i ∈ R p := fun hmem ↦ hi.2 (Finset.mem_biUnion.mpr hmem)
      have hi_cov : i ∈ Finset.univ.biUnion R := hcov ▸ Finset.mem_univ i
      obtain ⟨k₀, -, hik₀⟩ := Finset.mem_biUnion.mp hi_cov
      let B_i := Finset.univ.filter fun k : κ ↦ i ∈ R k
      have hB_i_ne : B_i.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik₀⟩⟩
      obtain ⟨k_min, hk_minB, hk_min_card⟩ :=
        Finset.exists_min_image B_i (fun k ↦ #(R k)) hB_i_ne
      have hik_min : i ∈ R k_min := (Finset.mem_filter.mp hk_minB).2
      have hdisj_kmin : Disjoint (R k_min) (P.biUnion R) := by
        rw [Finset.disjoint_left]
        intro a ha haP
        obtain ⟨p, hpP, hap⟩ := Finset.mem_biUnion.mp haP
        have hnest_kp := (TauCeti.nestedOrDisjoint_def).mp (hnest k_min p)
        rcases hnest_kp with hsub | hsup | hdisj
        · exact hi_not_bi ⟨p, hpP, hsub hik_min⟩
        · have hssub : R p ⊂ R k_min :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsup, fun hEq ↦ hi_not_bi ⟨p, hpP, hEq ▸ hik_min⟩⟩
          obtain ⟨C_p, hC_p_sub, _, hC_p_cov⟩ :=
            hR.2.2 k_min ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hssub⟩⟩
          have hi_in_Cp : i ∈ C_p.biUnion R := hC_p_cov ▸ hik_min
          obtain ⟨l, hlC, hil⟩ := Finset.mem_biUnion.mp hi_in_Cp
          have hl_ssub : R l ⊂ R k_min := (Finset.mem_filter.mp (hC_p_sub hlC)).2
          have hl_mem : l ∈ B_i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil⟩
          have hcard_le := hk_min_card l hl_mem
          have hcard_lt : #(R l) < #(R k_min) := Finset.card_lt_card hl_ssub
          omega
        · exact Finset.disjoint_left.mp hdisj ha hap
      let C := Finset.univ.filter fun k : κ ↦ i ∈ R k ∧ Disjoint (R k) (P.biUnion R)
      have hC_ne : C.Nonempty :=
        ⟨k_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik_min, hdisj_kmin⟩⟩
      obtain ⟨k_max, hk_maxC, _⟩ := Finset.exists_max_image C (fun k ↦ #(R k)) hC_ne
      have hk_max_prop := (Finset.mem_filter.mp hk_maxC).2
      have hP_ins_disj : ((insert k_max P : Finset κ) : Set κ).PairwiseDisjoint R := by
        rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hP, fun p hp _ ↦ ?_⟩
        exact Finset.disjoint_left.mpr fun a ha haRp ↦
          Finset.disjoint_left.mp hk_max_prop.2 ha (Finset.mem_biUnion.mpr ⟨p, hp, haRp⟩)
      have hrem_lt : #(Finset.univ \ (insert k_max P).biUnion R) < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq ↦ ?_⟩)
        · exact Finset.sdiff_subset_sdiff Subset.rfl
            (Finset.biUnion_subset_biUnion_of_subset_left R (Finset.subset_insert k_max P))
        · have hi_in : i ∈ Finset.univ \ (insert k_max P).biUnion R :=
            hEq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi.2⟩
          exact (Finset.mem_sdiff.mp hi_in).2
            (Finset.mem_biUnion.mpr ⟨k_max, Finset.mem_insert_self _ _, hk_max_prop.1⟩)
      obtain ⟨P', hP'sub, hP'disj, hP'cov⟩ :=
        ih #(Finset.univ \ (insert k_max P).biUnion R) hrem_lt (insert k_max P) rfl hP_ins_disj
      exact ⟨P', (Finset.subset_insert k_max P).trans hP'sub, hP'disj, hP'cov⟩

end ForestDuality

/-! ### Non-vacuity and separating witnesses on `Fin 4` -/

section Witnesses

/-- Forest-structured reference family on `Fin 4` with two disjoint pairs `{0, 1}` and `{2, 3}`
plus the root `{0, 1, 2, 3}`. -/
def forestWitnessRegions : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => Finset.univ

theorem isForestStructured_forestWitnessRegions :
    IsForestStructured forestWitnessRegions := by
  intro k k'
  fin_cases k <;> fin_cases k' <;> decide

theorem isCompleteForest_forestWitnessRegions :
    IsCompleteForest forestWitnessRegions := by
  refine ⟨isForestStructured_forestWitnessRegions, by decide, ?_⟩
  intro k hk
  fin_cases k
  · exfalso
    obtain ⟨l, hl⟩ := hk
    rw [Finset.mem_filter] at hl
    have hl2 := hl.2
    fin_cases l <;> revert hl2 <;> decide
  · exfalso
    obtain ⟨l, hl⟩ := hk
    rw [Finset.mem_filter] at hl
    have hl2 := hl.2
    fin_cases l <;> revert hl2 <;> decide
  · refine ⟨{0, 1}, ?_, ?_, by decide⟩
    · intro l hl
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> decide
    · intro l₁ hl₁ l₂ hl₂ hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hl₁ hl₂
      rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl
      · exact absurd rfl hne
      · exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by fin_cases i <;> revert hi₁ hi₂ <;> decide
      · exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by fin_cases i <;> revert hi₁ hi₂ <;> decide
      · exact absurd rfl hne

theorem jerBound_eq_dbnrBound_forestWitnessRegions (ζ : Fin 3 → ℕ) (S : Finset (Fin 4)) :
    jerBound forestWitnessRegions ζ S = dbnrBound forestWitnessRegions ζ S :=
  jerBound_eq_dbnrBound_of_isForestStructured isForestStructured_forestWitnessRegions ζ S

/-- Non-forest three-region reference family on `Fin 4` (`{0, 1, 3}`, `{1, 2, 3}`, `{0, 2, 3}`),
which separates `jerBound` from `dbnrBound` when `ζ = fun _ ↦ 1`. -/
def nonForestWitnessRegions : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1, 3}
  | 1 => {1, 2, 3}
  | 2 => {0, 2, 3}

theorem not_isForestStructured_nonForestWitnessRegions :
    ¬ IsForestStructured nonForestWitnessRegions := by
  intro h
  have h01 := h 0 1
  revert h01
  decide

theorem jerBound_nonForestWitnessRegions_univ :
    jerBound nonForestWitnessRegions (fun _ ↦ 1) Finset.univ = 1 := by
  apply le_antisymm
  · rw [jerBound_le_iff]
    intro A hA
    rw [mem_admissibleNulls_iff] at hA
    have h0 := hA 0
    have h1 := hA 1
    have h2 := hA 2
    by_contra hgt
    have hgt' : 1 < #(Finset.univ ∩ A) := Nat.lt_of_not_ge hgt
    rw [Finset.univ_inter] at hgt'
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hgt'
    have hB0 : #(B ∩ nonForestWitnessRegions 0) ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_inter_right hBsub)).trans h0
    have hB1 : #(B ∩ nonForestWitnessRegions 1) ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_inter_right hBsub)).trans h1
    have hB2 : #(B ∩ nonForestWitnessRegions 2) ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_inter_right hBsub)).trans h2
    have hall : ∀ C : Finset (Fin 4),
        #C = 2 →
        #(C ∩ nonForestWitnessRegions 0) ≤ 1 →
        #(C ∩ nonForestWitnessRegions 1) ≤ 1 →
        #(C ∩ nonForestWitnessRegions 2) ≤ 1 → False := by
      decide
    exact hall B hBcard hB0 hB1 hB2
  · have hA : ({0} : Finset (Fin 4)) ∈ admissibleNulls nonForestWitnessRegions (fun _ ↦ 1) := by
      rw [mem_admissibleNulls_iff]
      intro k
      fin_cases k <;> decide
    simpa using card_inter_le_jerBound hA Finset.univ

theorem dbnrBound_nonForestWitnessRegions_univ :
    dbnrBound nonForestWitnessRegions (fun _ ↦ 1) Finset.univ = 2 := by
  apply le_antisymm
  · have h0 := dbnrBound_le_sum_add_card_sdiff nonForestWitnessRegions (fun _ ↦ 1)
      Finset.univ {0}
    have hcard :
        1 + #(Finset.univ \ ({0} : Finset (Fin 3)).biUnion nonForestWitnessRegions) = 2 := by
      decide
    simpa [Finset.sum_singleton] using h0.trans_eq hcard
  · rw [dbnrBound_eq_inf'_sum_add_card_sdiff, Finset.le_inf'_iff]
    intro Q _
    revert Q
    decide

theorem jerBound_lt_dbnrBound_nonForestWitnessRegions :
    jerBound nonForestWitnessRegions (fun _ ↦ 1) Finset.univ <
      dbnrBound nonForestWitnessRegions (fun _ ↦ 1) Finset.univ := by
  rw [jerBound_nonForestWitnessRegions_univ, dbnrBound_nonForestWitnessRegions_univ]
  decide

/-- Non-vacuity witness on `Fin 2` with `Measure.dirac`: a data-dependent reference family has
`HasControlledJER` and yields measurable `IsConfidenceEnvelope` instances for `jerBound` and
`dbnrBound`. -/
example :
    let μ₀ : Measure (Fin 2) := Measure.dirac 0
    let H : Fin 2 → Set (Measure (Fin 2)) := ![{μ₀}, ∅]
    let R : Fin 2 → Fin 1 → Finset (Fin 2) := fun _ _ ↦ Finset.univ
    let ζ : Fin 2 → Fin 1 → ℕ := fun _ _ ↦ 1
    HasControlledJER H {μ₀} (0 : ℝ) R ζ ∧
      IsConfidenceEnvelope H {μ₀} (0 : ℝ) (fun x ↦ jerBound (R x) (ζ x)) ∧
      IsConfidenceEnvelope H {μ₀} (0 : ℝ) (fun x ↦ dbnrBound (R x) (ζ x)) := by
  intro μ₀ H R ζ
  have hprob : ∀ μ ∈ ({μ₀} : Set (Measure (Fin 2))), IsProbabilityMeasure μ := by
    intro μ hμ
    rw [Set.mem_singleton_iff] at hμ
    rw [hμ]
    infer_instance
  have hjer : HasControlledJER H {μ₀} (0 : ℝ) R ζ := by
    intro μ hμ
    rw [Set.mem_singleton_iff] at hμ
    subst hμ
    have hcard : falseDiscoveries H μ₀ Finset.univ ≤ 1 := by
      have hsub : trueNulls H μ₀ ⊆ ({0} : Finset (Fin 2)) := by
        intro i hi
        rw [mem_trueNulls_iff] at hi
        fin_cases i
        · simp
        · simp [H] at hi
      rw [falseDiscoveries_def, Finset.univ_inter]
      exact (Finset.card_le_card hsub).trans (by decide)
    have hemp : {x : Fin 2 | ∃ k : Fin 1, ζ x k < falseDiscoveries H μ₀ (R x k)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro _
      exact hcard
    rw [hemp, measureReal_empty]
  have hR_meas : ∀ k : Fin 1, Measurable fun x : Fin 2 ↦ R x k := fun _ ↦ measurable_const
  have hζ_meas : ∀ k : Fin 1, Measurable fun x : Fin 2 ↦ ζ x k := fun _ ↦ measurable_const
  exact ⟨hjer,
    hjer.isConfidenceEnvelope_jerBound_of_measurable hprob hR_meas hζ_meas,
    hjer.isConfidenceEnvelope_dbnrBound_of_measurable hprob hR_meas hζ_meas⟩

end Witnesses

end PaperLib.Statistics
