module

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Order.Minimal

import Mathlib.Order.Zorn
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Maximal Mutually Singular Families and the `ℓ¹`-Direct-Sum Decomposition of Signed Measures

Develops maximal mutually singular families of probability measures on an arbitrary measurable space
`(α, Σ)`, proves Zorn's-lemma extension of mutually singular families, lifts the canonical Lebesgue
embedding `L¹(ν) → SignedMeasure α` to a linear isometry into the total-variation Banach lattice
`MeasureTheory.RadonSignedMeasure α` with finite-sum norm additivity on singular families, and
establishes the isometric Banach-space decomposition
`lp (fun i ↦ Lp ℝ 1 (μ i : Measure α)) 1 ≃ₗᵢ[ℝ] RadonSignedMeasure α`
for every maximal mutually singular indexed family `μ : ι → ProbabilityMeasure α`, together with its
compact-metric `StrongDual ℝ C(K, ℝ)` representation via `MeasureTheory.signedRieszMarkovEquiv` and
concrete finite versus uncountable benchmark witnesses on `Bool` and `unitInterval`.

## Main declarations

- **Mutually singular probability families and Zorn extension**:
  `MeasureTheory.ProbabilityMeasure.not_mutuallySingular_self`,
  `MeasureTheory.diracProba_mutuallySingular_iff`,
  `MeasureTheory.IsMutuallySingularProbFamily`,
  `MeasureTheory.IsMaximalMutuallySingularProbFamily`,
  `MeasureTheory.maximal_isMutuallySingularProbFamily_iff`,
  `MeasureTheory.IsMutuallySingularIndexed`,
  `MeasureTheory.IsMaximalMutuallySingularIndexed`,
  `MeasureTheory.exists_maximal_mutuallySingularProbFamily_subset`,
  `MeasureTheory.exists_isMaximalMutuallySingularProbFamily_superset`,
  `MeasureTheory.exists_isMaximalMutuallySingularProbFamily`.
- **Canonical `L¹(ν)` isometric embedding and finite-sum norm additivity**:
  `MeasureTheory.RadonSignedMeasure.evalCLM`,
  `MeasureTheory.RadonSignedMeasure.iotaLp`,
  `MeasureTheory.RadonSignedMeasure.integral_posPart_sub_negPart_iotaLp`,
  `MeasureTheory.RadonSignedMeasure.toContinuousMapDual_iotaLp`,
  `MeasureTheory.signedRieszMarkovEquiv_symm_iotaLp`,
  `MeasureTheory.measureIotaLp_mutuallySingular_of_mutuallySingular`,
  `MeasureTheory.RadonSignedMeasure.norm_sum_iotaLp_of_pairwise`,
  `MeasureTheory.RadonSignedMeasure.norm_sum_iotaLp`.
- **Isometric `ℓ¹`-direct-sum decomposition of `RadonSignedMeasure α` and `C(K, ℝ)*`**:
  `MeasureTheory.radonL1DirectSumIota`,
  `MeasureTheory.radonL1DirectSumPi`,
  `MeasureTheory.radonL1DirectSumEquiv`,
  `MeasureTheory.hasSum_radonL1DirectSumEquiv`,
  `MeasureTheory.radonL1DirectSumEquiv_apply`,
  `MeasureTheory.radonL1DirectSumEquiv_single`,
  `MeasureTheory.radonL1DirectSumEquiv_symm_apply`,
  `MeasureTheory.radonL1DirectSumSetEquiv`,
  `MeasureTheory.signedRieszMarkovEquiv_symm_radonL1DirectSumEquiv_apply`,
  `MeasureTheory.continuousMapDualL1DirectSumEquiv`.
- **Finite and uncountable sharpness witnesses**:
  `MeasureTheory.isMaximalMutuallySingularIndexed_diracProba_bool`,
  `MeasureTheory.isMaximalMutuallySingularProbFamily_pair_bool`,
  `MeasureTheory.not_isMaximalMutuallySingularProbFamily_of_countable`,
  `MeasureTheory.mutuallySingular_volume_diracProba_unitInterval`,
  `MeasureTheory.not_isMaximalMutuallySingularProbFamily_of_countable_unitInterval`,
  `MeasureTheory.not_isMaximalMutuallySingularProbFamily_singleton_volume_unitInterval`.

## References

* Seungcheol Shin, Myungjoo Kang, *Decomposition of one-layer neural networks via the infinite
  sum of reproducing kernel Banach spaces*, arXiv:2409.18132 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

namespace MeasureTheory

/-! ### 1. Mutually singular probability families and Zorn extension -/

section SingularFamilies

variable {α : Type*} [MeasurableSpace α]

/-- No probability measure is mutually singular with respect to itself. -/
theorem ProbabilityMeasure.not_mutuallySingular_self (ν : ProbabilityMeasure α) :
    ¬ ((ν : Measure α) ⟂ₘ (ν : Measure α)) := by
  rw [Measure.MutuallySingular.self_iff]
  intro h0
  have huniv : (ν : Measure α) Set.univ = 0 := by simp [h0]
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

/-- On a measurable space with measurable singletons, the Dirac probability measure at `x` is
mutually singular with `ν` if and only if `ν` assigns measure `0` to `{x}`. -/
@[simp]
theorem diracProba_mutuallySingular_iff [MeasurableSingletonClass α] (x : α)
    (ν : ProbabilityMeasure α) :
    (diracProba x : Measure α) ⟂ₘ (ν : Measure α) ↔ (ν : Measure α) {x} = 0 := by
  refine ⟨fun ⟨S, hS, hdirac, hν⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · have hxS : x ∉ S := fun hx ↦ by
      have h1 : (diracProba x : Measure α) S = 1 := diracProba_toMeasure_apply_of_mem hx
      exact one_ne_zero (h1.symm.trans hdirac)
    exact measure_mono_null (singleton_subset_iff.mpr hxS) hν
  · refine ⟨{x}ᶜ, (measurableSet_singleton x).compl, ?_, by simpa using h0⟩
    rw [diracProba_toMeasure_apply]
    simp

/-- Symmetric form of `diracProba_mutuallySingular_iff`. -/
@[simp]
theorem mutuallySingular_diracProba_iff [MeasurableSingletonClass α] (ν : ProbabilityMeasure α)
    (x : α) :
    (ν : Measure α) ⟂ₘ (diracProba x : Measure α) ↔ (ν : Measure α) {x} = 0 := by
  rw [Measure.MutuallySingular.comm, diracProba_mutuallySingular_iff]

/-- A set `F` of probability measures on `α` is a mutually singular family if distinct elements of
`F` are mutually singular as measures. -/
def IsMutuallySingularProbFamily (F : Set (ProbabilityMeasure α)) : Prop :=
  F.Pairwise fun μ ν ↦ (μ : Measure α) ⟂ₘ (ν : Measure α)

theorem isMutuallySingularProbFamily_def (F : Set (ProbabilityMeasure α)) :
    IsMutuallySingularProbFamily F =
      F.Pairwise fun μ ν ↦ (μ : Measure α) ⟂ₘ (ν : Measure α) := by
  rfl

@[simp, grind =]
theorem isMutuallySingularProbFamily_iff {F : Set (ProbabilityMeasure α)} :
    IsMutuallySingularProbFamily F ↔
      ∀ ⦃μ⦄, μ ∈ F → ∀ ⦃ν⦄, ν ∈ F → μ ≠ ν → (μ : Measure α) ⟂ₘ (ν : Measure α) := by
  rw [isMutuallySingularProbFamily_def]; rfl

/-- The empty set is a mutually singular probability family. -/
theorem isMutuallySingularProbFamily_empty :
    IsMutuallySingularProbFamily (∅ : Set (ProbabilityMeasure α)) :=
  Set.pairwise_empty _

/-- Every singleton set is a mutually singular probability family. -/
theorem isMutuallySingularProbFamily_singleton (μ : ProbabilityMeasure α) :
    IsMutuallySingularProbFamily ({μ} : Set (ProbabilityMeasure α)) :=
  Set.pairwise_singleton _ _

theorem IsMutuallySingularProbFamily.mono {F₁ F₂ : Set (ProbabilityMeasure α)}
    (h : IsMutuallySingularProbFamily F₂) (hsub : F₁ ⊆ F₂) :
    IsMutuallySingularProbFamily F₁ := by
  rw [isMutuallySingularProbFamily_def] at h ⊢
  exact h.mono hsub

theorem isMutuallySingularProbFamily_insert_iff {ν : ProbabilityMeasure α}
    {F : Set (ProbabilityMeasure α)} :
    IsMutuallySingularProbFamily (insert ν F) ↔
      IsMutuallySingularProbFamily F ∧
        ∀ μ ∈ F, ν ≠ μ → (μ : Measure α) ⟂ₘ (ν : Measure α) := by
  rw [isMutuallySingularProbFamily_def, isMutuallySingularProbFamily_def, Set.pairwise_insert]
  exact ⟨fun ⟨hF, h⟩ ↦ ⟨hF, fun μ hμ hne ↦ (h μ hμ hne).2⟩,
    fun ⟨hF, h⟩ ↦ ⟨hF, fun μ hμ hne ↦ ⟨(h μ hμ hne).symm, h μ hμ hne⟩⟩⟩

/-- Any probability measure mutually singular with every member of `F` lies outside `F`. -/
theorem notMem_of_forall_mutuallySingular {F : Set (ProbabilityMeasure α)}
    {ν : ProbabilityMeasure α} (h : ∀ μ ∈ F, (μ : Measure α) ⟂ₘ (ν : Measure α)) : ν ∉ F :=
  fun hν ↦ ν.not_mutuallySingular_self (h ν hν)

/-- Adjoining a probability measure mutually singular with every member of `F` preserves mutual
singularity. -/
theorem IsMutuallySingularProbFamily.insert_of_forall_mutuallySingular
    {F : Set (ProbabilityMeasure α)} (hF : IsMutuallySingularProbFamily F)
    {ν : ProbabilityMeasure α} (hν : ∀ μ ∈ F, (μ : Measure α) ⟂ₘ (ν : Measure α)) :
    IsMutuallySingularProbFamily (insert ν F) :=
  isMutuallySingularProbFamily_insert_iff.mpr ⟨hF, fun μ hμ _ ↦ hν μ hμ⟩

/-- A set `F` of probability measures on `α` is a maximal mutually singular family if `F` is
pairwise mutually singular and no probability measure on `α` is mutually singular with every member
of `F`. -/
def IsMaximalMutuallySingularProbFamily (F : Set (ProbabilityMeasure α)) : Prop :=
  IsMutuallySingularProbFamily F ∧
    ∀ ν : ProbabilityMeasure α, ¬ ∀ μ ∈ F, (μ : Measure α) ⟂ₘ (ν : Measure α)

theorem isMaximalMutuallySingularProbFamily_def (F : Set (ProbabilityMeasure α)) :
    IsMaximalMutuallySingularProbFamily F =
      (IsMutuallySingularProbFamily F ∧
        ∀ ν : ProbabilityMeasure α, ¬ ∀ μ ∈ F, (μ : Measure α) ⟂ₘ (ν : Measure α)) := by
  rfl

@[simp, grind =]
theorem isMaximalMutuallySingularProbFamily_iff {F : Set (ProbabilityMeasure α)} :
    IsMaximalMutuallySingularProbFamily F ↔
      IsMutuallySingularProbFamily F ∧
        ∀ ν : ProbabilityMeasure α, ¬ ∀ μ ∈ F, (μ : Measure α) ⟂ₘ (ν : Measure α) := by
  rw [isMaximalMutuallySingularProbFamily_def]

theorem IsMaximalMutuallySingularProbFamily.isMutuallySingularProbFamily
    {F : Set (ProbabilityMeasure α)} (hF : IsMaximalMutuallySingularProbFamily F) :
    IsMutuallySingularProbFamily F :=
  (isMaximalMutuallySingularProbFamily_iff.mp hF).1

theorem IsMaximalMutuallySingularProbFamily.not_forall_mutuallySingular
    {F : Set (ProbabilityMeasure α)} (hF : IsMaximalMutuallySingularProbFamily F)
    (ν : ProbabilityMeasure α) :
    ¬ ∀ μ ∈ F, (μ : Measure α) ⟂ₘ (ν : Measure α) :=
  (isMaximalMutuallySingularProbFamily_iff.mp hF).2 ν

theorem IsMaximalMutuallySingularProbFamily.exists_not_mutuallySingular
    {F : Set (ProbabilityMeasure α)} (hF : IsMaximalMutuallySingularProbFamily F)
    (ν : ProbabilityMeasure α) :
    ∃ μ ∈ F, ¬ ((μ : Measure α) ⟂ₘ (ν : Measure α)) := by
  have h := hF.not_forall_mutuallySingular ν
  push Not at h
  exact h

/-- Order-theoretic characterization: `F` is inclusion-maximal among mutually singular sets of
probability measures if and only if `IsMaximalMutuallySingularProbFamily F`. -/
@[simp]
theorem maximal_isMutuallySingularProbFamily_iff {F : Set (ProbabilityMeasure α)} :
    Maximal IsMutuallySingularProbFamily F ↔ IsMaximalMutuallySingularProbFamily F := by
  rw [Set.maximal_iff_forall_insert (fun _ _ ht hst ↦ ht.mono hst),
    isMaximalMutuallySingularProbFamily_def]
  refine and_congr_right fun hF ↦ ⟨fun hmax ν hall ↦ ?_, fun hmax ν hνF hins ↦ ?_⟩
  · exact hmax ν (notMem_of_forall_mutuallySingular hall)
      (hF.insert_of_forall_mutuallySingular hall)
  · have hall : ∀ μ ∈ F, (μ : Measure α) ⟂ₘ (ν : Measure α) := fun μ hμ ↦
      (isMutuallySingularProbFamily_insert_iff.mp hins).2 μ hμ fun h ↦ hνF (h ▸ hμ)
    exact hmax ν hall

/-- An indexed family `μ : ι → ProbabilityMeasure α` is mutually singular if `μ i` and `μ j` are
mutually singular for all `i ≠ j`. -/
def IsMutuallySingularIndexed {ι : Type*} (μ : ι → ProbabilityMeasure α) : Prop :=
  Pairwise fun i j ↦ (μ i : Measure α) ⟂ₘ (μ j : Measure α)

theorem isMutuallySingularIndexed_def {ι : Type*} (μ : ι → ProbabilityMeasure α) :
    IsMutuallySingularIndexed μ =
      Pairwise fun i j ↦ (μ i : Measure α) ⟂ₘ (μ j : Measure α) := by
  rfl

@[simp, grind =]
theorem isMutuallySingularIndexed_iff {ι : Type*} {μ : ι → ProbabilityMeasure α} :
    IsMutuallySingularIndexed μ ↔
      ∀ ⦃i j : ι⦄, i ≠ j → (μ i : Measure α) ⟂ₘ (μ j : Measure α) := by
  rw [isMutuallySingularIndexed_def]; rfl

/-- Every indexed mutually singular family of probability measures is injective. -/
theorem IsMutuallySingularIndexed.injective {ι : Type*} {μ : ι → ProbabilityMeasure α}
    (hμ : IsMutuallySingularIndexed μ) : Function.Injective μ := by
  intro i j hij
  by_contra hne
  have hsing : (μ i : Measure α) ⟂ₘ (μ j : Measure α) := isMutuallySingularIndexed_iff.mp hμ hne
  rw [hij] at hsing
  exact (μ j).not_mutuallySingular_self hsing

/-- An indexed family of probability measures is mutually singular if and only if it is injective
and its range is a mutually singular set of probability measures. -/
theorem isMutuallySingularIndexed_iff_injective_and_range {ι : Type*}
    {μ : ι → ProbabilityMeasure α} :
    IsMutuallySingularIndexed μ ↔
      Function.Injective μ ∧ IsMutuallySingularProbFamily (Set.range μ) := by
  refine ⟨fun h ↦ ⟨h.injective, ?_⟩, fun ⟨hinj, hrange⟩ ↦ ?_⟩
  · rw [isMutuallySingularProbFamily_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact isMutuallySingularIndexed_iff.mp h fun hij ↦ hne (congrArg μ hij)
  · rw [isMutuallySingularIndexed_iff]
    intro i j hne
    exact isMutuallySingularProbFamily_iff.mp hrange ⟨i, rfl⟩ ⟨j, rfl⟩ fun h ↦ hne (hinj h)

/-- A set `F` of probability measures is mutually singular if and only if `Subtype.val` on `F` is
an indexed mutually singular family. -/
theorem isMutuallySingularIndexed_subtypeVal_iff {F : Set (ProbabilityMeasure α)} :
    IsMutuallySingularIndexed (Subtype.val : F → ProbabilityMeasure α) ↔
      IsMutuallySingularProbFamily F := by
  rw [isMutuallySingularIndexed_iff_injective_and_range, Subtype.range_coe_subtype,
    Set.ofPred_mem_eq]
  exact and_iff_right Subtype.val_injective

/-- An indexed family `μ : ι → ProbabilityMeasure α` is maximal mutually singular if it is pairwise
mutually singular and no probability measure on `α` is mutually singular with all `μ i`. -/
def IsMaximalMutuallySingularIndexed {ι : Type*} (μ : ι → ProbabilityMeasure α) : Prop :=
  IsMutuallySingularIndexed μ ∧
    ∀ ν : ProbabilityMeasure α, ¬ ∀ i : ι, (μ i : Measure α) ⟂ₘ (ν : Measure α)

theorem isMaximalMutuallySingularIndexed_def {ι : Type*} (μ : ι → ProbabilityMeasure α) :
    IsMaximalMutuallySingularIndexed μ =
      (IsMutuallySingularIndexed μ ∧
        ∀ ν : ProbabilityMeasure α, ¬ ∀ i : ι, (μ i : Measure α) ⟂ₘ (ν : Measure α)) := by
  rfl

@[simp, grind =]
theorem isMaximalMutuallySingularIndexed_iff {ι : Type*} {μ : ι → ProbabilityMeasure α} :
    IsMaximalMutuallySingularIndexed μ ↔
      IsMutuallySingularIndexed μ ∧
        ∀ ν : ProbabilityMeasure α, ¬ ∀ i : ι, (μ i : Measure α) ⟂ₘ (ν : Measure α) := by
  rw [isMaximalMutuallySingularIndexed_def]

theorem IsMaximalMutuallySingularIndexed.isMutuallySingularIndexed {ι : Type*}
    {μ : ι → ProbabilityMeasure α} (hμ : IsMaximalMutuallySingularIndexed μ) :
    IsMutuallySingularIndexed μ :=
  (isMaximalMutuallySingularIndexed_iff.mp hμ).1

theorem IsMaximalMutuallySingularIndexed.injective {ι : Type*}
    {μ : ι → ProbabilityMeasure α} (hμ : IsMaximalMutuallySingularIndexed μ) :
    Function.Injective μ :=
  hμ.isMutuallySingularIndexed.injective

theorem IsMaximalMutuallySingularIndexed.not_forall_mutuallySingular {ι : Type*}
    {μ : ι → ProbabilityMeasure α} (hμ : IsMaximalMutuallySingularIndexed μ)
    (ν : ProbabilityMeasure α) :
    ¬ ∀ i : ι, (μ i : Measure α) ⟂ₘ (ν : Measure α) :=
  (isMaximalMutuallySingularIndexed_iff.mp hμ).2 ν

theorem IsMaximalMutuallySingularIndexed.exists_not_mutuallySingular {ι : Type*}
    {μ : ι → ProbabilityMeasure α} (hμ : IsMaximalMutuallySingularIndexed μ)
    (ν : ProbabilityMeasure α) :
    ∃ i : ι, ¬ ((μ i : Measure α) ⟂ₘ (ν : Measure α)) := by
  have h := hμ.not_forall_mutuallySingular ν
  push Not at h
  exact h

/-- Equivalence between indexed and set-based maximal mutually singular families: `μ` is maximal
mutually singular if and only if `μ` is injective and `Set.range μ` is maximal mutually singular. -/
theorem isMaximalMutuallySingularIndexed_iff_injective_and_range {ι : Type*}
    {μ : ι → ProbabilityMeasure α} :
    IsMaximalMutuallySingularIndexed μ ↔
      Function.Injective μ ∧ IsMaximalMutuallySingularProbFamily (Set.range μ) := by
  rw [isMaximalMutuallySingularIndexed_def, isMutuallySingularIndexed_iff_injective_and_range,
    isMaximalMutuallySingularProbFamily_def, and_assoc]
  refine and_congr_right' <| and_congr_right' <| forall_congr' fun ν ↦ not_congr ?_
  exact ⟨by rintro h _ ⟨i, rfl⟩; exact h i, fun h i ↦ h (μ i) ⟨i, rfl⟩⟩

/-- A set `F` of probability measures is maximal mutually singular if and only if `Subtype.val` on
`F` is an indexed maximal mutually singular family. -/
theorem isMaximalMutuallySingularIndexed_subtypeVal_iff {F : Set (ProbabilityMeasure α)} :
    IsMaximalMutuallySingularIndexed (Subtype.val : F → ProbabilityMeasure α) ↔
      IsMaximalMutuallySingularProbFamily F := by
  rw [isMaximalMutuallySingularIndexed_iff_injective_and_range, Subtype.range_coe_subtype,
    Set.ofPred_mem_eq]
  exact and_iff_right Subtype.val_injective

/-- **Relative Zorn extension for mutually singular probability families**: every mutually singular
family `F₀ ⊆ S` extends to a family `F ⊆ S` that is inclusion-maximal among mutually singular
subsets of `S`. -/
theorem exists_maximal_mutuallySingularProbFamily_subset {S F₀ : Set (ProbabilityMeasure α)}
    (hF₀S : F₀ ⊆ S) (hF₀ : IsMutuallySingularProbFamily F₀) :
    ∃ F, F₀ ⊆ F ∧ Maximal (fun A ↦ A ⊆ S ∧ IsMutuallySingularProbFamily A) F := by
  refine zorn_subset_nonempty {A | A ⊆ S ∧ IsMutuallySingularProbFamily A} ?_ F₀ ⟨hF₀S, hF₀⟩
  intro c hcS hc _
  refine ⟨⋃₀ c, ⟨sUnion_subset fun A hA ↦ (hcS hA).1, ?_⟩, fun _ ↦ subset_sUnion_of_mem⟩
  rw [isMutuallySingularProbFamily_iff]
  rintro μ ⟨A₁, hA₁c, hμ₁⟩ ν ⟨A₂, hA₂c, hν₂⟩ hne
  rcases hc.total hA₁c hA₂c with hsub | hsub
  · exact isMutuallySingularProbFamily_iff.mp (hcS hA₂c).2 (hsub hμ₁) hν₂ hne
  · exact isMutuallySingularProbFamily_iff.mp (hcS hA₁c).2 hμ₁ (hsub hν₂) hne

/-- **Global Zorn extension for mutually singular probability families**: every mutually singular
family `F₀ : Set (ProbabilityMeasure α)` is contained in a maximal mutually singular family. -/
theorem exists_isMaximalMutuallySingularProbFamily_superset {F₀ : Set (ProbabilityMeasure α)}
    (hF₀ : IsMutuallySingularProbFamily F₀) :
    ∃ F : Set (ProbabilityMeasure α), F₀ ⊆ F ∧ IsMaximalMutuallySingularProbFamily F := by
  obtain ⟨F, hF₀F, hmax⟩ := exists_maximal_mutuallySingularProbFamily_subset (subset_univ F₀) hF₀
  have hmax' : Maximal IsMutuallySingularProbFamily F :=
    ⟨hmax.1.2, fun A hA hFA ↦ hmax.2 ⟨subset_univ A, hA⟩ hFA⟩
  exact ⟨F, hF₀F, maximal_isMutuallySingularProbFamily_iff.mp hmax'⟩

variable (α) in
/-- Every measurable space `α` admits a maximal mutually singular family of probability measures. -/
theorem exists_isMaximalMutuallySingularProbFamily :
    ∃ F : Set (ProbabilityMeasure α), IsMaximalMutuallySingularProbFamily F := by
  obtain ⟨F, -, hF⟩ :=
    exists_isMaximalMutuallySingularProbFamily_superset
      (isMutuallySingularProbFamily_empty (α := α))
  exact ⟨F, hF⟩

/-- Every indexed mutually singular family `μ₀ : ι → ProbabilityMeasure α` extends to a maximal
mutually singular set of probability measures containing `Set.range μ₀`. -/
theorem IsMutuallySingularIndexed.exists_isMaximalMutuallySingularProbFamily_range_subset
    {ι : Type*} {μ₀ : ι → ProbabilityMeasure α} (hμ₀ : IsMutuallySingularIndexed μ₀) :
    ∃ F : Set (ProbabilityMeasure α),
      Set.range μ₀ ⊆ F ∧ IsMaximalMutuallySingularProbFamily F :=
  exists_isMaximalMutuallySingularProbFamily_superset
    (isMutuallySingularIndexed_iff_injective_and_range.mp hμ₀).2

/-- On a nonempty measurable space, every maximal mutually singular family of probability measures
is nonempty. -/
theorem IsMaximalMutuallySingularProbFamily.nonempty [Nonempty α]
    {F : Set (ProbabilityMeasure α)} (hF : IsMaximalMutuallySingularProbFamily F) :
    F.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  exact hF.not_forall_mutuallySingular (diracProba (Classical.arbitrary α)) fun _ hμ ↦ hμ.elim

/-- On an empty measurable space, the empty family of probability measures is maximal mutually
singular. -/
theorem isMaximalMutuallySingularProbFamily_empty_of_isEmpty [IsEmpty α] :
    IsMaximalMutuallySingularProbFamily (∅ : Set (ProbabilityMeasure α)) :=
  isMaximalMutuallySingularProbFamily_iff.mpr
    ⟨isMutuallySingularProbFamily_empty, fun ν _ ↦ isEmpty_iff.mp ‹IsEmpty α› ν.nonempty.some⟩

/-- On an empty measurable space, the only maximal mutually singular family of probability measures
is `∅`. -/
theorem IsMaximalMutuallySingularProbFamily.eq_empty_of_isEmpty [IsEmpty α]
    {F : Set (ProbabilityMeasure α)} (_ : IsMaximalMutuallySingularProbFamily F) :
    F = ∅ :=
  Set.eq_empty_of_forall_notMem fun ν _ ↦ isEmpty_iff.mp ‹IsEmpty α› ν.nonempty.some

end SingularFamilies

/-! ### 2. Canonical `L¹(ν)` isometric embedding and finite-sum norm additivity -/

section IotaLp

variable {α : Type*} [MeasurableSpace α]

/-- Setwise evaluation `μ ↦ μ B` as a continuous linear functional of norm `≤ 1` on
`RadonSignedMeasure α`. -/
def RadonSignedMeasure.evalCLM (B : Set α) : StrongDual ℝ (RadonSignedMeasure α) :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦ μ B
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun μ ↦ by
      change ‖μ B‖ ≤ 1 * ‖μ‖
      rw [Real.norm_eq_abs, one_mul]
      exact μ.abs_apply_le_norm B

theorem RadonSignedMeasure.evalCLM_def (B : Set α) :
    RadonSignedMeasure.evalCLM B =
      LinearMap.mkContinuous
        { toFun := fun μ ↦ μ B, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1
        (fun μ ↦ by
          change ‖μ B‖ ≤ 1 * ‖μ‖
          rw [Real.norm_eq_abs, one_mul]; exact μ.abs_apply_le_norm B) := by
  rfl

@[simp, grind =]
theorem RadonSignedMeasure.evalCLM_apply (B : Set α) (μ : RadonSignedMeasure α) :
    RadonSignedMeasure.evalCLM B μ = μ B := by
  rfl

/-- Canonical linear isometric embedding `L¹(ν) →ₗᵢ[ℝ] RadonSignedMeasure α` sending `f` to the
signed measure `B ↦ ∫ x in B, f x ∂ν`. -/
def RadonSignedMeasure.iotaLp (ν : Measure α) : Lp ℝ 1 ν →ₗᵢ[ℝ] RadonSignedMeasure α where
  toLinearMap := RadonSignedMeasure.toSignedMeasureEquiv.symm.toLinearMap.comp (measureIotaLp ν)
  norm_map' f := by
    change ‖RadonSignedMeasure.ofSignedMeasure (measureIotaLp ν f)‖ = ‖f‖
    rw [RadonSignedMeasure.norm_ofSignedMeasure, radonNorm_measureIotaLp]

theorem RadonSignedMeasure.iotaLp_def (ν : Measure α) (f : Lp ℝ 1 ν) :
    RadonSignedMeasure.iotaLp ν f = RadonSignedMeasure.ofSignedMeasure (measureIotaLp ν f) := by
  rfl

@[simp, grind =]
theorem RadonSignedMeasure.toSignedMeasure_iotaLp (ν : Measure α) (f : Lp ℝ 1 ν) :
    (RadonSignedMeasure.iotaLp ν f).toSignedMeasure = measureIotaLp ν f := by
  rw [iotaLp_def, toSignedMeasure_ofSignedMeasure]

@[simp]
theorem RadonSignedMeasure.iotaLp_apply {ν : Measure α} (f : Lp ℝ 1 ν) {B : Set α}
    (hB : MeasurableSet B) :
    RadonSignedMeasure.iotaLp ν f B = ∫ x in B, f x ∂ν := by
  rw [← coe_toSignedMeasure, toSignedMeasure_iotaLp, measureIotaLp_apply,
    measureIota_apply (L1.integrable_coeFn f) hB]

/-- Total variation of `measureIota ν f` is absolutely continuous with respect to `ν`. -/
theorem totalVariation_measureIota_absolutelyContinuous (ν : Measure α) (f : α → ℝ) :
    (measureIota ν f).totalVariation ≪ ν := by
  rw [SignedMeasure.totalVariation_eq_variation, measureIota_def]
  exact Measure.variation_withDensityᵥ_absolutelyContinuous ν f

/-- Total variation of `RadonSignedMeasure.iotaLp ν f` is absolutely continuous with respect to
`ν`. -/
theorem RadonSignedMeasure.totalVariation_iotaLp_absolutelyContinuous (ν : Measure α)
    (f : Lp ℝ 1 ν) :
    (RadonSignedMeasure.iotaLp ν f).toSignedMeasure.totalVariation ≪ ν := by
  rw [toSignedMeasure_iotaLp, measureIotaLp_apply]
  exact totalVariation_measureIota_absolutelyContinuous ν f

/-- Integrating a `ν`-essentially bounded, `ν`-a.e. strongly measurable function `g` against the
Jordan parts of `RadonSignedMeasure.iotaLp ν f` recovers `∫ x, g x * f x ∂ν`. -/
theorem RadonSignedMeasure.integral_posPart_sub_negPart_iotaLp {ν : Measure α} (f : Lp ℝ 1 ν)
    {g : α → ℝ} (hg_meas : AEStronglyMeasurable g ν) {C : ℝ} (hg_bdd : ∀ᵐ x ∂ν, ‖g x‖ ≤ C) :
    ∫ x, g x ∂(RadonSignedMeasure.iotaLp ν f).toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, g x ∂(RadonSignedMeasure.iotaLp ν f).toSignedMeasure.toJordanDecomposition.negPart =
      ∫ x, g x * f x ∂ν := by
  have hint : (ν.withDensityᵥ (f : α → ℝ)).Integrable g :=
    VectorMeasure.integrable_withDensityᵥ_of_bound hg_meas C hg_bdd
  rw [toSignedMeasure_iotaLp, measureIotaLp_apply, measureIota_def,
    ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hint,
    VectorMeasure.integral_mul_withDensityᵥ (L1.integrable_coeFn f)]

/-- Convenience specialization of `integral_posPart_sub_negPart_iotaLp` for globally bounded
measurable functions `g : α → ℝ`. -/
theorem RadonSignedMeasure.integral_posPart_sub_negPart_iotaLp_of_measurable {ν : Measure α}
    (f : Lp ℝ 1 ν) {g : α → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, g x ∂(RadonSignedMeasure.iotaLp ν f).toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, g x ∂(RadonSignedMeasure.iotaLp ν f).toSignedMeasure.toJordanDecomposition.negPart =
      ∫ x, g x * f x ∂ν :=
  integral_posPart_sub_negPart_iotaLp f hg_meas.aestronglyMeasurable (.of_forall hg_bdd)

/-- Pairing `measureIotaLp ν f` with `g ∈ C₀(α, ℝ)` evaluates to `∫ x, g x * f x ∂ν`. -/
theorem toC0DualCLM_measureIotaLp [TopologicalSpace α] [OpensMeasurableSpace α]
    (ν : Measure α) (f : Lp ℝ 1 ν) (g : C₀(α, ℝ)) :
    (measureIotaLp ν f).toC0DualCLM g = ∫ x, g x * f x ∂ν := by
  rw [SignedMeasure.toC0DualCLM_apply, ← RadonSignedMeasure.toSignedMeasure_iotaLp]
  exact RadonSignedMeasure.integral_posPart_sub_negPart_iotaLp f
    (map_continuous g).aestronglyMeasurable
    (.of_forall fun x ↦ by simpa using g.toBCF.norm_coe_le_norm x)

/-- Pairing `RadonSignedMeasure.iotaLp ν f` with `g ∈ C(K, ℝ)` on a compact metric space `K`
evaluates to `∫ x, g x * f x ∂ν`. -/
@[simp]
theorem RadonSignedMeasure.toContinuousMapDual_iotaLp
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) (f : Lp ℝ 1 ν) (g : C(K, ℝ)) :
    (RadonSignedMeasure.iotaLp ν f).toContinuousMapDual g = ∫ x, g x * f x ∂ν := by
  rw [RadonSignedMeasure.toContinuousMapDual_apply]
  exact RadonSignedMeasure.integral_posPart_sub_negPart_iotaLp f
    g.continuous.aestronglyMeasurable (.of_forall (ContinuousMap.norm_coe_le_norm g))

/-- Under `signedRieszMarkovEquiv.symm`, `RadonSignedMeasure.iotaLp ν f` acts on `g ∈ C(K, ℝ)` as
`∫ x, g x * f x ∂ν`. -/
@[simp]
theorem signedRieszMarkovEquiv_symm_iotaLp
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) (f : Lp ℝ 1 ν) (g : C(K, ℝ)) :
    signedRieszMarkovEquiv.symm (RadonSignedMeasure.iotaLp ν f) g = ∫ x, g x * f x ∂ν := by
  rw [signedRieszMarkovEquiv_symm_apply, RadonSignedMeasure.toContinuousMapDual_iotaLp]

/-- Mutually singular reference measures induce mutually singular signed density measures. -/
theorem measureIota_mutuallySingular_of_mutuallySingular {ν₁ ν₂ : Measure α} (h : ν₁ ⟂ₘ ν₂)
    (f₁ f₂ : α → ℝ) :
    measureIota ν₁ f₁ ⟂ᵥ measureIota ν₂ f₂ := by
  rw [SignedMeasure.mutuallySingular_iff]
  exact h.mono_ac (totalVariation_measureIota_absolutelyContinuous ν₁ f₁)
    (totalVariation_measureIota_absolutelyContinuous ν₂ f₂)

/-- `L¹` specialization of `measureIota_mutuallySingular_of_mutuallySingular`. -/
theorem measureIotaLp_mutuallySingular_of_mutuallySingular {ν₁ ν₂ : Measure α} (h : ν₁ ⟂ₘ ν₂)
    (f₁ : Lp ℝ 1 ν₁) (f₂ : Lp ℝ 1 ν₂) :
    measureIotaLp ν₁ f₁ ⟂ᵥ measureIotaLp ν₂ f₂ :=
  measureIota_mutuallySingular_of_mutuallySingular h f₁ f₂

private theorem finset_sum_mutuallySingular_left {ι M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] [T2Space M]
    (s : Finset ι) (u : ι → SignedMeasure α) {σ : VectorMeasure α M}
    (h : ∀ i ∈ s, u i ⟂ᵥ σ) :
    (∑ i ∈ s, u i) ⟂ᵥ σ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact VectorMeasure.MutuallySingular.zero_left
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt]
    exact (h j (Finset.mem_insert_self j t)).add_left
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite-sum total-variation norm additivity for `RadonSignedMeasure.iotaLp` over any `Finset`
on which the reference measures are pairwise mutually singular. -/
theorem RadonSignedMeasure.norm_sum_iotaLp_of_pairwise {ι : Type*} (ν : ι → Measure α)
    (s : Finset ι) (hs : (s : Set ι).Pairwise fun i j ↦ ν i ⟂ₘ ν j)
    (f : ∀ i, Lp ℝ 1 (ν i)) :
    ‖∑ i ∈ s, RadonSignedMeasure.iotaLp (ν i) (f i)‖ = ∑ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    have ht : (t : Set ι).Pairwise fun i k ↦ ν i ⟂ₘ ν k :=
      hs.mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    have hms : measureIotaLp (ν j) (f j) ⟂ᵥ ∑ i ∈ t, measureIotaLp (ν i) (f i) := by
      refine (finset_sum_mutuallySingular_left t (fun i ↦ measureIotaLp (ν i) (f i)) ?_).symm
      intro i hi
      have hij : i ≠ j := fun heq ↦ hjt (heq ▸ hi)
      exact measureIotaLp_mutuallySingular_of_mutuallySingular
        (hs (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self j t) hij) (f i) (f j)
    have htoSigned : (∑ i ∈ t, RadonSignedMeasure.iotaLp (ν i) (f i)).toSignedMeasure =
        ∑ i ∈ t, measureIotaLp (ν i) (f i) := by
      have hmap := map_sum (RadonSignedMeasure.toSignedMeasureEquiv (α := α))
        (fun i ↦ RadonSignedMeasure.iotaLp (ν i) (f i)) t
      rw [RadonSignedMeasure.toSignedMeasureEquiv_apply] at hmap
      rw [hmap]
      exact Finset.sum_congr rfl fun i _ ↦ RadonSignedMeasure.toSignedMeasure_iotaLp (ν i) (f i)
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt, ← ih ht, norm_def, norm_def,
      toSignedMeasure_add, toSignedMeasure_iotaLp, htoSigned,
      SignedMeasure.radonNorm_add_of_mutuallySingular hms, radonNorm_measureIotaLp]

/-- Finite-sum total-variation norm additivity for `RadonSignedMeasure.iotaLp` over any pairwise
mutually singular indexed family of measures. -/
theorem RadonSignedMeasure.norm_sum_iotaLp {ι : Type*} (ν : ι → Measure α)
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) (s : Finset ι) (f : ∀ i, Lp ℝ 1 (ν i)) :
    ‖∑ i ∈ s, RadonSignedMeasure.iotaLp (ν i) (f i)‖ = ∑ i ∈ s, ‖f i‖ :=
  norm_sum_iotaLp_of_pairwise ν s (hν.set_pairwise _) f

/-- Composing `measureIotaLp ν` with `measurePiLp ν` recovers the `ν`-absolutely continuous part
`s.acPart ν`. -/
theorem measureIotaLp_measurePiLp (ν : Measure α) [SigmaFinite ν] (s : SignedMeasure α) :
    measureIotaLp ν (measurePiLp ν s) = s.acPart ν := by
  rw [measureIotaLp_apply, SignedMeasure.acPart_def, measureIota_def, measureIota_def]
  exact WithDensityᵥEq.congr_ae (Integrable.coeFn_toL1 (s.integrable_measurePiFn ν))

/-- If `ν₁ ⟂ₘ ν₂`, projecting `measureIotaLp ν₁ f` onto `L¹(ν₂)` gives `0`. -/
theorem measurePiLp_measureIotaLp_eq_zero_of_mutuallySingular {ν₁ ν₂ : Measure α}
    [SigmaFinite ν₂] (h : ν₁ ⟂ₘ ν₂) (f : Lp ℝ 1 ν₁) :
    measurePiLp ν₂ (measureIotaLp ν₁ f) = 0 := by
  have hms : measureIotaLp ν₁ f ⟂ᵥ ν₂.toENNRealVectorMeasure := by
    rw [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    exact h.mono_ac (totalVariation_measureIota_absolutelyContinuous ν₁ f) .rfl
  have hae := SignedMeasure.measurePiFn_add_singular_ae_eq 0 ν₂ hms
  rw [zero_add] at hae
  have hae0 : (measureIotaLp ν₁ f).measurePiFn ν₂ =ᵐ[ν₂] 0 :=
    hae.trans <| (SignedMeasure.eq_rnDeriv 0 0 (integrable_zero _ _ ν₂)
      VectorMeasure.MutuallySingular.zero_left (by simp)).symm
  refine Lp.ext ?_
  exact (Integrable.coeFn_toL1 ((measureIotaLp ν₁ f).integrable_measurePiFn ν₂)).trans
    (hae0.trans (Lp.coeFn_zero ℝ 1 ν₂).symm)

end IotaLp

/-! ### 3. Isometric `ℓ¹`-direct-sum decomposition of `RadonSignedMeasure α` -/

section DirectSum

variable {α : Type*} [MeasurableSpace α]

/-- If a signed measure `s` vanishes on every measurable subset of a measurable set `E`, then its
total variation vanishes on `E`. -/
private theorem totalVariation_eq_zero_of_forall_subset_eq_zero {s : SignedMeasure α}
    {E : Set α} (hE : MeasurableSet E) (h0 : ∀ A, MeasurableSet A → A ⊆ E → s A = 0) :
    s.totalVariation E = 0 := by
  obtain ⟨H, hH, hHpos, hHneg⟩ := s.toJordanDecomposition.mutuallySingular
  have hE1 : s.toJordanDecomposition.posPart (E ∩ H) = 0 :=
    measure_mono_null inter_subset_right hHpos
  have hE2 : s.toJordanDecomposition.negPart (E ∩ Hᶜ) = 0 :=
    measure_mono_null inter_subset_right hHneg
  have hsplit : E = (E ∩ Hᶜ) ∪ (E ∩ H) := (inter_union_compl E H).symm.trans (union_comm _ _)
  have hdisj : Disjoint (E ∩ Hᶜ) (E ∩ H) :=
    disjoint_compl_left.mono inter_subset_right inter_subset_right
  have hpos0 : s.toJordanDecomposition.posPart (E ∩ Hᶜ) = 0 := by
    have hs1 := h0 (E ∩ Hᶜ) (hE.inter hH.compl) inter_subset_left
    rw [s.apply_eq_posPart_real_sub_negPart_real (hE.inter hH.compl),
      measureReal_def (μ := s.toJordanDecomposition.negPart), hE2, ENNReal.toReal_zero,
      sub_zero, measureReal_eq_zero_iff (measure_ne_top _ _)] at hs1
    exact hs1
  have hneg0 : s.toJordanDecomposition.negPart (E ∩ H) = 0 := by
    have hs2 := h0 (E ∩ H) (hE.inter hH) inter_subset_left
    rw [s.apply_eq_posPart_real_sub_negPart_real (hE.inter hH),
      measureReal_def (μ := s.toJordanDecomposition.posPart), hE1, ENNReal.toReal_zero,
      zero_sub, neg_eq_zero, measureReal_eq_zero_iff (measure_ne_top _ _)] at hs2
    exact hs2
  have hp : s.toJordanDecomposition.posPart E = 0 := by
    conv_lhs => rw [hsplit]
    rw [measure_union hdisj (hE.inter hH), hpos0, hE1, add_zero]
  have hn : s.toJordanDecomposition.negPart E = 0 := by
    conv_lhs => rw [hsplit]
    rw [measure_union hdisj (hE.inter hH), hE2, hneg0, add_zero]
  rw [SignedMeasure.totalVariation, add_apply, hp, hn, add_zero]

/-- An absolutely summable series in `RadonSignedMeasure α` whose terms all have `ν`-singular
total variation sums to a signed measure whose total variation is `ν`-singular. -/
private theorem hasSum_totalVariation_mutuallySingular {ι : Type*} {u : ι → RadonSignedMeasure α}
    {S : RadonSignedMeasure α} {ν : Measure α} (hu_sum : HasSum u S)
    (hu_norm : Summable fun i ↦ ‖u i‖)
    (hu_sing : ∀ i, (u i).toSignedMeasure.totalVariation ⟂ₘ ν) :
    S.toSignedMeasure.totalVariation ⟂ₘ ν := by
  let J : Set ι := Function.support fun i ↦ ‖u i‖
  have hJc : J.Countable := hu_norm.countable_support
  have : Countable J := hJc.to_subtype
  have hsum_ms : Measure.sum (fun x : J ↦ (u x.val).toSignedMeasure.totalVariation) ⟂ₘ ν :=
    Measure.MutuallySingular.sum_left.mpr fun x ↦ hu_sing x.val
  refine ⟨hsum_ms.nullSet, hsum_ms.measurableSet_nullSet, ?_, hsum_ms.measure_compl_nullSet⟩
  refine totalVariation_eq_zero_of_forall_subset_eq_zero hsum_ms.measurableSet_nullSet
    fun A hA hAE ↦ ?_
  have hA_sum : HasSum (fun i ↦ u i A) (S A) :=
    hu_sum.map (RadonSignedMeasure.evalCLM A) (RadonSignedMeasure.evalCLM A).continuous
  have hA_zero : ∀ i, u i A = 0 := fun i ↦ by
    by_cases hi : ‖u i‖ = 0
    · rw [norm_eq_zero.mp hi, RadonSignedMeasure.zero_apply]
    · have hmem : i ∈ J := hi
      have htv0 : (u i).toSignedMeasure.totalVariation A = 0 :=
        nonpos_iff_eq_zero.mp <|
          ((measure_mono hAE).trans (Measure.le_sum
            (fun x : J ↦ (u x.val).toSignedMeasure.totalVariation) ⟨i, hmem⟩ _)).trans
            hsum_ms.measure_nullSet.le
      have hle := (u i).toSignedMeasure.norm_le_totalVariation A
      rw [measureReal_def, htv0, ENNReal.toReal_zero] at hle
      exact norm_le_zero_iff.mp hle
  simpa [hA_zero] using hA_sum.tsum_eq.symm

/-- Embedding `lp (fun i ↦ Lp ℝ 1 (ν i)) 1` into `ℓ¹(ι, RadonSignedMeasure α)` coordinatewise via
`RadonSignedMeasure.iotaLp`. -/
private def toEllOneRadonLinear {ι : Type*} (ν : ι → Measure α) :
    lp (fun i ↦ Lp ℝ 1 (ν i)) 1 →ₗ[ℝ] ℓ¹(ι, RadonSignedMeasure α) where
  toFun f :=
    ⟨fun i ↦ RadonSignedMeasure.iotaLp (ν i) (f i),
      (lp.memℓp f).mono' fun _ ↦ (LinearIsometry.norm_map _ _).le⟩
  map_add' f₁ f₂ := lp.ext (funext fun i ↦ map_add (RadonSignedMeasure.iotaLp (ν i)) (f₁ i) (f₂ i))
  map_smul' c f := lp.ext (funext fun i ↦ map_smul (RadonSignedMeasure.iotaLp (ν i)) c (f i))

private theorem hasSum_iotaLp_of_mem_lp {ι : Type*} (ν : ι → Measure α)
    (f : lp (fun i ↦ Lp ℝ 1 (ν i)) 1) :
    HasSum (fun i ↦ RadonSignedMeasure.iotaLp (ν i) (f i))
      (lp.tsumCLM (𝕜 := ℝ) (α := ι) (E := RadonSignedMeasure α) (toEllOneRadonLinear ν f)) := by
  have hmem : Memℓp (fun i ↦ RadonSignedMeasure.iotaLp (ν i) (f i)) 1 :=
    lp.memℓp (toEllOneRadonLinear ν f)
  exact hmem.summable_of_one.hasSum

/-- **Canonical `ℓ¹`-direct-sum linear isometry**: for any pairwise mutually singular family of
measures `ν : ι → Measure α`, summing `RadonSignedMeasure.iotaLp (ν i)` unconditionally embeds
`lp (fun i ↦ Lp ℝ 1 (ν i)) 1` linearly and isometrically into `RadonSignedMeasure α`. -/
def radonL1DirectSumIota {ι : Type*} (ν : ι → Measure α)
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) :
    lp (fun i ↦ Lp ℝ 1 (ν i)) 1 →ₗᵢ[ℝ] RadonSignedMeasure α where
  toLinearMap :=
    (lp.tsumCLM (𝕜 := ℝ) (α := ι) (E := RadonSignedMeasure α)).toLinearMap.comp
      (toEllOneRadonLinear ν)
  norm_map' f := by
    have hsum := hasSum_iotaLp_of_mem_lp ν f
    have hnorm_tendsto :
        Tendsto (fun s : Finset ι ↦ ‖∑ i ∈ s, RadonSignedMeasure.iotaLp (ν i) (f i)‖)
          atTop
          (𝓝 ‖lp.tsumCLM (𝕜 := ℝ) (α := ι) (E := RadonSignedMeasure α)
            (toEllOneRadonLinear ν f)‖) :=
      (continuous_norm.tendsto _).comp hsum
    simp_rw [RadonSignedMeasure.norm_sum_iotaLp ν hν] at hnorm_tendsto
    have hf_norm : HasSum (fun i ↦ ‖f i‖) ‖f‖ := by
      simpa using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) f
    exact tendsto_nhds_unique hnorm_tendsto hf_norm

/-- Unconditional norm convergence of the coordinate series to `radonL1DirectSumIota ν hν f`. -/
theorem hasSum_radonL1DirectSumIota {ι : Type*} (ν : ι → Measure α)
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) (f : lp (fun i ↦ Lp ℝ 1 (ν i)) 1) :
    HasSum (fun i ↦ RadonSignedMeasure.iotaLp (ν i) (f i)) (radonL1DirectSumIota ν hν f) :=
  hasSum_iotaLp_of_mem_lp ν f

theorem radonL1DirectSumIota_def {ι : Type*} (ν : ι → Measure α)
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) (f : lp (fun i ↦ Lp ℝ 1 (ν i)) 1) :
    radonL1DirectSumIota ν hν f = ∑' i, RadonSignedMeasure.iotaLp (ν i) (f i) :=
  (hasSum_radonL1DirectSumIota ν hν f).tsum_eq.symm

theorem radonL1DirectSumIota_eq_tsum {ι : Type*} (ν : ι → Measure α)
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) (f : lp (fun i ↦ Lp ℝ 1 (ν i)) 1) :
    radonL1DirectSumIota ν hν f = ∑' i, RadonSignedMeasure.iotaLp (ν i) (f i) :=
  radonL1DirectSumIota_def ν hν f

/-- Setwise `HasSum` evaluation of `radonL1DirectSumIota ν hν f` on any measurable set `B`. -/
theorem hasSum_radonL1DirectSumIota_apply {ι : Type*} (ν : ι → Measure α)
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) (f : lp (fun i ↦ Lp ℝ 1 (ν i)) 1)
    {B : Set α} (hB : MeasurableSet B) :
    HasSum (fun i ↦ ∫ x in B, f i x ∂ν i) (radonL1DirectSumIota ν hν f B) := by
  have h := (hasSum_radonL1DirectSumIota ν hν f).map
    (RadonSignedMeasure.evalCLM B) (RadonSignedMeasure.evalCLM B).continuous
  simpa [Function.comp_def, RadonSignedMeasure.iotaLp_apply _ hB] using h

/-- Setwise evaluation formula for `radonL1DirectSumIota ν hν f`. -/
theorem radonL1DirectSumIota_apply {ι : Type*} (ν : ι → Measure α)
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) (f : lp (fun i ↦ Lp ℝ 1 (ν i)) 1)
    {B : Set α} (hB : MeasurableSet B) :
    radonL1DirectSumIota ν hν f B = ∑' i, ∫ x in B, f i x ∂ν i :=
  (hasSum_radonL1DirectSumIota_apply ν hν f hB).tsum_eq.symm

@[simp]
theorem radonL1DirectSumIota_single {ι : Type*} [DecidableEq ι] (ν : ι → Measure α)
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) (i : ι) (h : Lp ℝ 1 (ν i)) :
    radonL1DirectSumIota ν hν (lp.single 1 i h) = RadonSignedMeasure.iotaLp (ν i) h := by
  rw [radonL1DirectSumIota_eq_tsum, tsum_eq_single i]
  · simp
  · intro j hji
    rw [lp.single_apply, Pi.single_eq_of_ne hji, map_zero]

/-- Removing the `j`-th summand from `radonL1DirectSumIota ν hν f` leaves a signed measure whose
total variation is mutually singular with `ν j`. -/
private theorem sub_iotaLp_totalVariation_mutuallySingular {ι : Type*} (ν : ι → Measure α)
    (hν : Pairwise fun i k ↦ ν i ⟂ₘ ν k) (f : lp (fun i ↦ Lp ℝ 1 (ν i)) 1) (j : ι) :
    (radonL1DirectSumIota ν hν f -
        RadonSignedMeasure.iotaLp (ν j) (f j)).toSignedMeasure.totalVariation ⟂ₘ ν j := by
  classical
  let w : ι → RadonSignedMeasure α := fun i ↦
    if i = j then 0 else RadonSignedMeasure.iotaLp (ν i) (f i)
  have hsplit : (fun i ↦ RadonSignedMeasure.iotaLp (ν i) (f i)) =
      Pi.single j (RadonSignedMeasure.iotaLp (ν j) (f j)) + w := by
    ext i
    by_cases hij : i = j
    · subst hij; simp [w]
    · simp [w, hij]
  have hw_sum : HasSum w (radonL1DirectSumIota ν hν f - RadonSignedMeasure.iotaLp (ν j) (f j)) := by
    have h1 := hasSum_radonL1DirectSumIota ν hν f
    rw [hsplit] at h1
    simpa [sub_eq_add_neg, add_comm] using
      h1.sub (hasSum_pi_single j (RadonSignedMeasure.iotaLp (ν j) (f j)))
  have hf_sum : Summable fun i ↦ ‖f i‖ := by
    simpa using (lp.memℓp f).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
  have hw_norm : Summable fun i ↦ ‖w i‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ by
        dsimp [w]
        split_ifs
        · simp
        · exact (LinearIsometry.norm_map _ _).le)
      hf_sum
  refine hasSum_totalVariation_mutuallySingular hw_sum hw_norm fun i ↦ ?_
  dsimp [w]
  split_ifs with hij
  · simp [SignedMeasure.totalVariation_zero]
  · exact (hν hij).mono_ac
      (RadonSignedMeasure.totalVariation_iotaLp_absolutelyContinuous (ν i) (f i)) .rfl

/-- Finite-set remainder identity: for any pairwise mutually singular family of `σ`-finite measures
`ν : ι → Measure α`, subtracting `∑ i ∈ F, measureIotaLp (ν i) (measurePiLp (ν i) s)` from `s`
leaves a remainder mutually singular with `ν j` (`j ∈ F`) and splits `s.radonNorm` additively. -/
theorem sum_norm_measurePiLp_add_radonNorm_sub {ι : Type*} (ν : ι → Measure α)
    [∀ i, SigmaFinite (ν i)] (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j)
    (s : SignedMeasure α) (F : Finset ι) :
    (∑ i ∈ F, ‖measurePiLp (ν i) s‖) +
        (s - ∑ i ∈ F, measureIotaLp (ν i) (measurePiLp (ν i) s)).radonNorm =
      s.radonNorm := by
  classical
  set a : SignedMeasure α := ∑ i ∈ F, measureIotaLp (ν i) (measurePiLp (ν i) s)
  set r : SignedMeasure α := s - a
  have hr_sing : ∀ j ∈ F, r.totalVariation ⟂ₘ ν j := by
    intro j hj
    have ha_split : a = measureIotaLp (ν j) (measurePiLp (ν j) s) +
        ∑ i ∈ F.erase j, measureIotaLp (ν i) (measurePiLp (ν i) s) :=
      (Finset.add_sum_erase F (fun i ↦ measureIotaLp (ν i) (measurePiLp (ν i) s)) hj).symm
    have hr_eq : r = s.singularPart (ν j) -
        ∑ i ∈ F.erase j, measureIotaLp (ν i) (measurePiLp (ν i) s) := by
      have hs_decomp := (s.acPart_add_singularPart (ν j)).symm
      calc r = s - a := rfl
        _ = (s.acPart (ν j) + s.singularPart (ν j)) -
              (s.acPart (ν j) + ∑ i ∈ F.erase j, measureIotaLp (ν i) (measurePiLp (ν i) s)) := by
            rw [← hs_decomp, ha_split, measureIotaLp_measurePiLp]
        _ = s.singularPart (ν j) -
              ∑ i ∈ F.erase j, measureIotaLp (ν i) (measurePiLp (ν i) s) := by abel
    have h1 : s.singularPart (ν j) ⟂ᵥ (ν j).toENNRealVectorMeasure :=
      s.mutuallySingular_singularPart (ν j)
    have h2 : (-∑ i ∈ F.erase j, measureIotaLp (ν i) (measurePiLp (ν i) s)) ⟂ᵥ
        (ν j).toENNRealVectorMeasure := by
      rw [← Finset.sum_neg_distrib]
      refine finset_sum_mutuallySingular_left (F.erase j)
        (fun i ↦ -measureIotaLp (ν i) (measurePiLp (ν i) s)) fun i hi ↦ ?_
      rw [← map_neg (measureIotaLp (ν i)), SignedMeasure.mutuallySingular_ennreal_iff,
        VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
      exact (hν (Finset.ne_of_mem_erase hi)).mono_ac
        (totalVariation_measureIota_absolutelyContinuous (ν i) _) .rfl
    have hms : r ⟂ᵥ (ν j).toENNRealVectorMeasure := by
      rw [hr_eq, sub_eq_add_neg]; exact h1.add_left h2
    rwa [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hms
  have har_ms : a ⟂ᵥ r := by
    refine finset_sum_mutuallySingular_left F _ fun i hi ↦ ?_
    rw [SignedMeasure.mutuallySingular_iff]
    exact (hr_sing i hi).symm.mono_ac
      (totalVariation_measureIota_absolutelyContinuous (ν i) _) .rfl
  have ha_norm : a.radonNorm = ∑ i ∈ F, ‖measurePiLp (ν i) s‖ := by
    have hto : (∑ i ∈ F, RadonSignedMeasure.iotaLp (ν i) (measurePiLp (ν i) s)).toSignedMeasure =
        a := by
      have hmap := map_sum (RadonSignedMeasure.toSignedMeasureEquiv (α := α))
        (fun i ↦ RadonSignedMeasure.iotaLp (ν i) (measurePiLp (ν i) s)) F
      rw [RadonSignedMeasure.toSignedMeasureEquiv_apply] at hmap
      rw [hmap]
      exact Finset.sum_congr rfl fun i _ ↦ RadonSignedMeasure.toSignedMeasure_iotaLp (ν i) _
    rw [← hto, ← RadonSignedMeasure.norm_def, RadonSignedMeasure.norm_sum_iotaLp ν hν]
  have hadd : a + r = s := add_sub_cancel a s
  rw [← ha_norm, ← SignedMeasure.radonNorm_add_of_mutuallySingular har_ms, hadd]

/-- Bessel-type `ℓ¹` upper bound: for any pairwise mutually singular family of `σ`-finite measures,
every finite partial sum of `‖measurePiLp (ν i) s‖` is bounded by `s.radonNorm`. -/
theorem sum_norm_measurePiLp_le_radonNorm {ι : Type*} (ν : ι → Measure α)
    [∀ i, SigmaFinite (ν i)] (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j)
    (s : SignedMeasure α) (F : Finset ι) :
    ∑ i ∈ F, ‖measurePiLp (ν i) s‖ ≤ s.radonNorm := by
  rw [← sum_norm_measurePiLp_add_radonNorm_sub ν hν s F]
  exact le_add_of_nonneg_right (SignedMeasure.radonNorm_nonneg _)

/-- Canonical contractive linear projection `RadonSignedMeasure α →ₗ[ℝ] lp (fun i ↦ Lp ℝ 1 (ν i)) 1`
sending `σ` to `(measurePiLp (ν i) σ.toSignedMeasure)_{i : ι}` for any pairwise mutually singular
family of `σ`-finite measures. -/
def radonL1DirectSumPi {ι : Type*} (ν : ι → Measure α) [∀ i, SigmaFinite (ν i)]
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) :
    RadonSignedMeasure α →ₗ[ℝ] lp (fun i ↦ Lp ℝ 1 (ν i)) 1 where
  toFun σ :=
    ⟨fun i ↦ measurePiLp (ν i) σ.toSignedMeasure,
      memℓp_gen' (C := ‖σ‖) fun F ↦ by
        rw [RadonSignedMeasure.norm_def]
        simpa using sum_norm_measurePiLp_le_radonNorm ν hν σ.toSignedMeasure F⟩
  map_add' σ₁ σ₂ := lp.ext (funext fun i ↦
    map_add (measurePiLp (ν i)) σ₁.toSignedMeasure σ₂.toSignedMeasure)
  map_smul' c σ := lp.ext (funext fun i ↦
    map_smul (measurePiLp (ν i)) c σ.toSignedMeasure)

theorem radonL1DirectSumPi_def {ι : Type*} (ν : ι → Measure α) [∀ i, SigmaFinite (ν i)]
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) (σ : RadonSignedMeasure α) (i : ι) :
    radonL1DirectSumPi ν hν σ i = measurePiLp (ν i) σ.toSignedMeasure := by
  rfl

@[simp, grind =]
theorem radonL1DirectSumPi_apply {ι : Type*} (ν : ι → Measure α) [∀ i, SigmaFinite (ν i)]
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) (σ : RadonSignedMeasure α) (i : ι) :
    radonL1DirectSumPi ν hν σ i = measurePiLp (ν i) σ.toSignedMeasure := by
  rfl

/-- `radonL1DirectSumPi` has operator norm at most `1`: `‖radonL1DirectSumPi ν hν σ‖ ≤ ‖σ‖`. -/
theorem norm_radonL1DirectSumPi_le {ι : Type*} (ν : ι → Measure α) [∀ i, SigmaFinite (ν i)]
    (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j) (σ : RadonSignedMeasure α) :
    ‖radonL1DirectSumPi ν hν σ‖ ≤ ‖σ‖ := by
  refine lp.norm_le_of_forall_sum_le (by simp : 0 < (1 : ℝ≥0∞).toReal) (norm_nonneg σ) fun F ↦ ?_
  rw [RadonSignedMeasure.norm_def]
  simpa using sum_norm_measurePiLp_le_radonNorm ν hν σ.toSignedMeasure F

/-- Left-inverse identity: `radonL1DirectSumPi` is a left inverse to `radonL1DirectSumIota` for
every pairwise mutually singular family of `σ`-finite measures. -/
@[simp]
theorem radonL1DirectSumPi_radonL1DirectSumIota {ι : Type*} (ν : ι → Measure α)
    [∀ i, SigmaFinite (ν i)] (hν : Pairwise fun i j ↦ ν i ⟂ₘ ν j)
    (f : lp (fun i ↦ Lp ℝ 1 (ν i)) 1) :
    radonL1DirectSumPi ν hν (radonL1DirectSumIota ν hν f) = f := by
  refine lp.ext (funext fun j ↦ ?_)
  rw [radonL1DirectSumPi_apply]
  set S := radonL1DirectSumIota ν hν f
  set R := S - RadonSignedMeasure.iotaLp (ν j) (f j)
  have hR_ms : R.toSignedMeasure ⟂ᵥ (ν j).toENNRealVectorMeasure := by
    rw [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    exact sub_iotaLp_totalVariation_mutuallySingular ν hν f j
  have hS_eq : S.toSignedMeasure = measureIotaLp (ν j) (f j) + R.toSignedMeasure := by
    change S.toSignedMeasure =
      (RadonSignedMeasure.iotaLp (ν j) (f j) + R).toSignedMeasure
    rw [add_sub_cancel]
  have hae := SignedMeasure.measurePiFn_add_singular_ae_eq (measureIotaLp (ν j) (f j)) (ν j) hR_ms
  rw [← hS_eq] at hae
  refine Lp.ext ?_
  exact (Integrable.coeFn_toL1 (S.toSignedMeasure.integrable_measurePiFn (ν j))).trans <|
    hae.trans (SignedMeasure.measurePiFn_measureIota_ae_eq (L1.integrable_coeFn (f j)))

private theorem totalVariation_sub_le (a b : SignedMeasure α) :
    (a - b).totalVariation ≤ a.totalVariation + b.totalVariation := by
  simpa only [SignedMeasure.totalVariation_eq_variation] using VectorMeasure.variation_sub_le

/-- Right-inverse identity when `μ` is a maximal mutually singular indexed family of probability
measures: every `σ : RadonSignedMeasure α` is reconstructed from its Radon–Nikodym components
`(measurePiLp (μ i) σ.toSignedMeasure)_{i : ι}`. -/
theorem radonL1DirectSumIota_radonL1DirectSumPi {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ) (σ : RadonSignedMeasure α) :
    radonL1DirectSumIota (fun i ↦ (μ i : Measure α))
      (isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed)
      (radonL1DirectSumPi (fun i ↦ (μ i : Measure α))
        (isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed) σ) = σ := by
  have hν : Pairwise fun i j ↦ (μ i : Measure α) ⟂ₘ (μ j : Measure α) :=
    isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed
  let f := radonL1DirectSumPi (fun i ↦ (μ i : Measure α)) hν σ
  let S := radonL1DirectSumIota (fun i ↦ (μ i : Measure α)) hν f
  let τ : RadonSignedMeasure α := σ - S
  suffices hτ : τ = 0 by exact (sub_eq_zero.mp hτ).symm
  have hτ_sing : ∀ j : ι, τ.toSignedMeasure.totalVariation ⟂ₘ (μ j : Measure α) := by
    intro j
    let u_j := RadonSignedMeasure.iotaLp (μ j : Measure α) (f j)
    have h1_eq : (σ - u_j).toSignedMeasure = σ.toSignedMeasure.singularPart (μ j : Measure α) := by
      calc (σ - u_j).toSignedMeasure
          = σ.toSignedMeasure - σ.toSignedMeasure.acPart (μ j : Measure α) := by
              rw [RadonSignedMeasure.toSignedMeasure_sub,
                RadonSignedMeasure.toSignedMeasure_iotaLp,
                radonL1DirectSumPi_apply, measureIotaLp_measurePiLp]
        _ = (σ.toSignedMeasure.acPart (μ j : Measure α) +
              σ.toSignedMeasure.singularPart (μ j : Measure α)) -
              σ.toSignedMeasure.acPart (μ j : Measure α) := by
              conv_lhs =>
                enter [1]
                rw [← σ.toSignedMeasure.acPart_add_singularPart (μ j : Measure α)]
        _ = σ.toSignedMeasure.singularPart (μ j : Measure α) := add_sub_cancel_left _ _
    have h1_ms : (σ - u_j).toSignedMeasure.totalVariation ⟂ₘ (μ j : Measure α) := by
      have hs := σ.toSignedMeasure.mutuallySingular_singularPart (μ j : Measure α)
      rwa [SignedMeasure.mutuallySingular_ennreal_iff,
        VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure, ← h1_eq] at hs
    have h2_ms : (S - u_j).toSignedMeasure.totalVariation ⟂ₘ (μ j : Measure α) :=
      sub_iotaLp_totalVariation_mutuallySingular (fun i ↦ (μ i : Measure α)) hν f j
    have hτ_eq : τ.toSignedMeasure = (σ - u_j).toSignedMeasure - (S - u_j).toSignedMeasure :=
      congrArg RadonSignedMeasure.toSignedMeasure (sub_sub_sub_cancel_right σ S u_j).symm
    have hle : τ.toSignedMeasure.totalVariation ≤
        (σ - u_j).toSignedMeasure.totalVariation + (S - u_j).toSignedMeasure.totalVariation := by
      rw [hτ_eq]; exact totalVariation_sub_le _ _
    exact (h1_ms.add_left h2_ms).mono hle le_rfl
  by_contra hτ_ne
  let ρ : Measure α := τ.toSignedMeasure.totalVariation
  have hρ_ne : ρ Set.univ ≠ 0 := by
    intro h0
    apply hτ_ne
    rw [← norm_eq_zero, RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def,
      measureReal_def, h0, ENNReal.toReal_zero]
  have hρ_top : ρ Set.univ ≠ ⊤ := measure_ne_top ρ Set.univ
  let ν₀ : ProbabilityMeasure α :=
    ⟨(ρ Set.univ)⁻¹ • ρ, ⟨by
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hρ_ne hρ_top]⟩⟩
  exact hμ.not_forall_mutuallySingular ν₀ fun j ↦
    ((hτ_sing j).smul (ρ Set.univ)⁻¹).symm

/-- Surjectivity of `radonL1DirectSumIota` when indexed by a maximal mutually singular family of
probability measures. -/
theorem radonL1DirectSumIota_surjective {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ) :
    Function.Surjective
      (radonL1DirectSumIota (fun i ↦ (μ i : Measure α))
        (isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed)) :=
  fun σ ↦ ⟨radonL1DirectSumPi _ _ σ, radonL1DirectSumIota_radonL1DirectSumPi μ hμ σ⟩

/-- **Vast `ℓ¹`-Direct-Sum Decomposition of Finite Signed Measures**: for any measurable space `α`
and any maximal mutually singular indexed family `μ : ι → ProbabilityMeasure α`, the Banach space
`RadonSignedMeasure α` is linearly isometric to the `ℓ¹`-direct sum
`lp (fun i ↦ Lp ℝ 1 (μ i : Measure α)) 1` (Dales, Dashiell, Lau, and Strauss, *Banach Spaces of
Continuous Functions as Dual Spaces*; Albiac and Kalton, *Topics in Banach Space Theory*). -/
noncomputable def radonL1DirectSumEquiv {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ) :
    lp (fun i ↦ Lp ℝ 1 (μ i : Measure α)) 1 ≃ₗᵢ[ℝ] RadonSignedMeasure α :=
  LinearIsometryEquiv.ofSurjective
    (radonL1DirectSumIota (fun i ↦ (μ i : Measure α))
      (isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed))
    (radonL1DirectSumIota_surjective μ hμ)

theorem radonL1DirectSumEquiv_def {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ) :
    radonL1DirectSumEquiv μ hμ =
      LinearIsometryEquiv.ofSurjective
        (radonL1DirectSumIota (fun i ↦ (μ i : Measure α))
          (isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed))
        (radonL1DirectSumIota_surjective μ hμ) := by
  rfl

@[simp]
theorem radonL1DirectSumEquiv_toLinearIsometry {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ) :
    (radonL1DirectSumEquiv μ hμ).toLinearIsometry =
      radonL1DirectSumIota (fun i ↦ (μ i : Measure α))
        (isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed) := by
  rfl

/-- Unconditional norm convergence of `i ↦ RadonSignedMeasure.iotaLp (μ i) (f i)` to
`radonL1DirectSumEquiv μ hμ f` in `RadonSignedMeasure α`. -/
theorem hasSum_radonL1DirectSumEquiv {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure α)) 1) :
    HasSum (fun i ↦ RadonSignedMeasure.iotaLp (μ i : Measure α) (f i))
      (radonL1DirectSumEquiv μ hμ f) :=
  hasSum_radonL1DirectSumIota (fun i ↦ (μ i : Measure α))
    (isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed) f

theorem radonL1DirectSumEquiv_eq_tsum {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure α)) 1) :
    radonL1DirectSumEquiv μ hμ f =
      ∑' i, RadonSignedMeasure.iotaLp (μ i : Measure α) (f i) :=
  (hasSum_radonL1DirectSumEquiv μ hμ f).tsum_eq.symm

/-- Setwise `HasSum` evaluation of `radonL1DirectSumEquiv μ hμ f` on any measurable set `B`. -/
theorem hasSum_radonL1DirectSumEquiv_apply {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure α)) 1) {B : Set α} (hB : MeasurableSet B) :
    HasSum (fun i ↦ ∫ x in B, f i x ∂(μ i : Measure α))
      (radonL1DirectSumEquiv μ hμ f B) :=
  hasSum_radonL1DirectSumIota_apply (fun i ↦ (μ i : Measure α))
    (isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed) f hB

/-- Setwise evaluation formula for `radonL1DirectSumEquiv μ hμ f` on any measurable set `B`. -/
theorem radonL1DirectSumEquiv_apply {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure α)) 1) {B : Set α} (hB : MeasurableSet B) :
    radonL1DirectSumEquiv μ hμ f B = ∑' i, ∫ x in B, f i x ∂(μ i : Measure α) :=
  (hasSum_radonL1DirectSumEquiv_apply μ hμ f hB).tsum_eq.symm

@[simp]
theorem radonL1DirectSumEquiv_single {ι : Type*} [DecidableEq ι] (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ) (i : ι) (h : Lp ℝ 1 (μ i : Measure α)) :
    radonL1DirectSumEquiv μ hμ (lp.single 1 i h) =
      RadonSignedMeasure.iotaLp (μ i : Measure α) h :=
  radonL1DirectSumIota_single (fun i ↦ (μ i : Measure α))
    (isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed) i h

/-- The inverse of `radonL1DirectSumEquiv μ hμ` evaluates at coordinate `i` as the Radon–Nikodym
projection `measurePiLp (μ i : Measure α) σ.toSignedMeasure`. -/
@[simp, grind =]
theorem radonL1DirectSumEquiv_symm_apply {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ) (σ : RadonSignedMeasure α) (i : ι) :
    (radonL1DirectSumEquiv μ hμ).symm σ i =
      measurePiLp (μ i : Measure α) σ.toSignedMeasure := by
  have heq : (radonL1DirectSumEquiv μ hμ).symm σ =
      radonL1DirectSumPi (fun j ↦ (μ j : Measure α))
        (isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed) σ := by
    apply (radonL1DirectSumEquiv μ hμ).injective
    rw [(radonL1DirectSumEquiv μ hμ).apply_symm_apply]
    exact (radonL1DirectSumIota_radonL1DirectSumPi μ hμ σ).symm
  exact (congrArg (fun g : lp (fun j ↦ Lp ℝ 1 (μ j : Measure α)) 1 ↦ g i) heq).trans
    (radonL1DirectSumPi_apply _ _ σ i)

/-- Evaluating `(radonL1DirectSumEquiv μ hμ).symm` on `RadonSignedMeasure.iotaLp (μ i) h` at `i`
recovers `h`. -/
theorem radonL1DirectSumEquiv_symm_iotaLp_same {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ) (i : ι) (h : Lp ℝ 1 (μ i : Measure α)) :
    (radonL1DirectSumEquiv μ hμ).symm (RadonSignedMeasure.iotaLp (μ i : Measure α) h) i = h := by
  rw [radonL1DirectSumEquiv_symm_apply, RadonSignedMeasure.toSignedMeasure_iotaLp,
    measurePiLp_measureIotaLp]

theorem radonL1DirectSumEquiv_symm_iotaLp_of_ne {ι : Type*} (μ : ι → ProbabilityMeasure α)
    (hμ : IsMaximalMutuallySingularIndexed μ) {i j : ι} (hij : i ≠ j)
    (h : Lp ℝ 1 (μ i : Measure α)) :
    (radonL1DirectSumEquiv μ hμ).symm (RadonSignedMeasure.iotaLp (μ i : Measure α) h) j = 0 := by
  rw [radonL1DirectSumEquiv_symm_apply, RadonSignedMeasure.toSignedMeasure_iotaLp]
  exact measurePiLp_measureIotaLp_eq_zero_of_mutuallySingular
    (isMutuallySingularIndexed_iff.mp hμ.isMutuallySingularIndexed hij) h

/-- Set-indexed specialization of `radonL1DirectSumEquiv` for any maximal mutually singular set
`F : Set (ProbabilityMeasure α)`. -/
noncomputable def radonL1DirectSumSetEquiv (F : Set (ProbabilityMeasure α))
    (hF : IsMaximalMutuallySingularProbFamily F) :
    lp (fun μ : F ↦ Lp ℝ 1 (μ.val : Measure α)) 1 ≃ₗᵢ[ℝ] RadonSignedMeasure α :=
  radonL1DirectSumEquiv (Subtype.val : F → ProbabilityMeasure α)
    (isMaximalMutuallySingularIndexed_subtypeVal_iff.mpr hF)

theorem radonL1DirectSumSetEquiv_def (F : Set (ProbabilityMeasure α))
    (hF : IsMaximalMutuallySingularProbFamily F) :
    radonL1DirectSumSetEquiv F hF =
      radonL1DirectSumEquiv (Subtype.val : F → ProbabilityMeasure α)
        (isMaximalMutuallySingularIndexed_subtypeVal_iff.mpr hF) := by
  rfl

variable (α) in
/-- Unconditional existence of an `ℓ¹`-direct-sum `L¹` isometric decomposition of
`RadonSignedMeasure α` on every measurable space `α` via Zorn's lemma. -/
theorem exists_radonL1DirectSumSetEquiv :
    ∃ (F : Set (ProbabilityMeasure α)) (_ : IsMaximalMutuallySingularProbFamily F),
      Nonempty (lp (fun μ : F ↦ Lp ℝ 1 (μ.val : Measure α)) 1 ≃ₗᵢ[ℝ] RadonSignedMeasure α) := by
  obtain ⟨F, hF⟩ := exists_isMaximalMutuallySingularProbFamily α
  exact ⟨F, hF, ⟨radonL1DirectSumSetEquiv F hF⟩⟩

end DirectSum

/-! ### 4. Compact metric space `C(K, ℝ)*` representation via `signedRieszMarkovEquiv` -/

section CompactDualDirectSum

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Under `signedRieszMarkovEquiv.symm`, the pairing of `radonL1DirectSumEquiv μ hμ f` with
`g ∈ C(K, ℝ)` is the unconditional sum of `∫ w, g w * f i w ∂(μ i : Measure K)`. -/
theorem hasSum_signedRieszMarkovEquiv_symm_radonL1DirectSumEquiv {ι : Type*}
    (μ : ι → ProbabilityMeasure K) (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure K)) 1) (g : C(K, ℝ)) :
    HasSum (fun i ↦ ∫ w, g w * f i w ∂(μ i : Measure K))
      (signedRieszMarkovEquiv.symm (radonL1DirectSumEquiv μ hμ f) g) := by
  let L : RadonSignedMeasure K →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ g).comp
      (signedRieszMarkovEquiv (K := K)).symm.toLinearIsometry.toContinuousLinearMap
  have h := (hasSum_radonL1DirectSumEquiv μ hμ f).map L L.continuous
  simpa [Function.comp_def, L, signedRieszMarkovEquiv_symm_iotaLp] using h

/-- Continuous-function integral formula for `radonL1DirectSumEquiv` via
`signedRieszMarkovEquiv.symm`. -/
theorem signedRieszMarkovEquiv_symm_radonL1DirectSumEquiv_apply {ι : Type*}
    (μ : ι → ProbabilityMeasure K) (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure K)) 1) (g : C(K, ℝ)) :
    signedRieszMarkovEquiv.symm (radonL1DirectSumEquiv μ hμ f) g =
      ∑' i, ∫ w, g w * f i w ∂(μ i : Measure K) :=
  (hasSum_signedRieszMarkovEquiv_symm_radonL1DirectSumEquiv μ hμ f g).tsum_eq.symm

/-- **Vast `ℓ¹`-Direct-Sum Representation of `C(K, ℝ)*`**: on any compact metric space `K`,
composing `radonL1DirectSumEquiv μ hμ` with `signedRieszMarkovEquiv.symm` identifies the strong
dual `StrongDual ℝ C(K, ℝ)` linearly and isometrically with `lp (fun i ↦ Lp ℝ 1 (μ i)) 1`. -/
noncomputable def continuousMapDualL1DirectSumEquiv {ι : Type*}
    (μ : ι → ProbabilityMeasure K) (hμ : IsMaximalMutuallySingularIndexed μ) :
    lp (fun i ↦ Lp ℝ 1 (μ i : Measure K)) 1 ≃ₗᵢ[ℝ] StrongDual ℝ C(K, ℝ) :=
  (radonL1DirectSumEquiv μ hμ).trans (signedRieszMarkovEquiv (K := K)).symm

theorem continuousMapDualL1DirectSumEquiv_def {ι : Type*}
    (μ : ι → ProbabilityMeasure K) (hμ : IsMaximalMutuallySingularIndexed μ) :
    continuousMapDualL1DirectSumEquiv μ hμ =
      (radonL1DirectSumEquiv μ hμ).trans (signedRieszMarkovEquiv (K := K)).symm := by
  rfl

theorem hasSum_continuousMapDualL1DirectSumEquiv_apply {ι : Type*}
    (μ : ι → ProbabilityMeasure K) (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure K)) 1) (g : C(K, ℝ)) :
    HasSum (fun i ↦ ∫ w, g w * f i w ∂(μ i : Measure K))
      (continuousMapDualL1DirectSumEquiv μ hμ f g) :=
  hasSum_signedRieszMarkovEquiv_symm_radonL1DirectSumEquiv μ hμ f g

theorem continuousMapDualL1DirectSumEquiv_apply {ι : Type*}
    (μ : ι → ProbabilityMeasure K) (hμ : IsMaximalMutuallySingularIndexed μ)
    (f : lp (fun i ↦ Lp ℝ 1 (μ i : Measure K)) 1) (g : C(K, ℝ)) :
    continuousMapDualL1DirectSumEquiv μ hμ f g =
      ∑' i, ∫ w, g w * f i w ∂(μ i : Measure K) :=
  signedRieszMarkovEquiv_symm_radonL1DirectSumEquiv_apply μ hμ f g

@[simp]
theorem continuousMapDualL1DirectSumEquiv_single {ι : Type*} [DecidableEq ι]
    (μ : ι → ProbabilityMeasure K) (hμ : IsMaximalMutuallySingularIndexed μ)
    (i : ι) (h : Lp ℝ 1 (μ i : Measure K)) (g : C(K, ℝ)) :
    continuousMapDualL1DirectSumEquiv μ hμ (lp.single 1 i h) g =
      ∫ w, g w * h w ∂(μ i : Measure K) := by
  rw [continuousMapDualL1DirectSumEquiv_def, LinearIsometryEquiv.trans_apply,
    radonL1DirectSumEquiv_single, signedRieszMarkovEquiv_symm_iotaLp]

@[simp, grind =]
theorem continuousMapDualL1DirectSumEquiv_symm_apply {ι : Type*}
    (μ : ι → ProbabilityMeasure K) (hμ : IsMaximalMutuallySingularIndexed μ)
    (φ : StrongDual ℝ C(K, ℝ)) (i : ι) :
    (continuousMapDualL1DirectSumEquiv μ hμ).symm φ i =
      measurePiLp (μ i : Measure K) (signedRieszMarkovEquiv φ).toSignedMeasure := by
  change (radonL1DirectSumEquiv μ hμ).symm (signedRieszMarkovEquiv φ) i = _
  exact radonL1DirectSumEquiv_symm_apply μ hμ (signedRieszMarkovEquiv φ) i

variable (K) in
/-- Unconditional existence of an `ℓ¹`-direct-sum `L¹` isometric representation of
`StrongDual ℝ C(K, ℝ)` on every compact metric space `K`. -/
theorem exists_continuousMapDualL1DirectSumSetEquiv :
    ∃ (F : Set (ProbabilityMeasure K)) (_ : IsMaximalMutuallySingularProbFamily F),
      Nonempty (lp (fun μ : F ↦ Lp ℝ 1 (μ.val : Measure K)) 1 ≃ₗᵢ[ℝ] StrongDual ℝ C(K, ℝ)) := by
  obtain ⟨F, hF⟩ := exists_isMaximalMutuallySingularProbFamily K
  exact ⟨F, hF, ⟨continuousMapDualL1DirectSumEquiv (Subtype.val : F → ProbabilityMeasure K)
    (isMaximalMutuallySingularIndexed_subtypeVal_iff.mpr hF)⟩⟩

end CompactDualDirectSum

/-! ### 5. Concrete finite and uncountable benchmark witnesses -/

section Witnesses

/-- Finite positive witness: on the two-point measurable space `Bool`, the indexed family
`diracProba : Bool → ProbabilityMeasure Bool` is maximal mutually singular. -/
theorem isMaximalMutuallySingularIndexed_diracProba_bool :
    IsMaximalMutuallySingularIndexed (diracProba : Bool → ProbabilityMeasure Bool) := by
  rw [isMaximalMutuallySingularIndexed_iff]
  refine ⟨isMutuallySingularIndexed_iff.mpr fun b₁ b₂ hb ↦ ?_, fun ν hall ↦ ?_⟩
  · rw [diracProba_mutuallySingular_iff, diracProba_toMeasure_apply]
    simp [hb.symm]
  · have hfalse : (ν : Measure Bool) {false} = 0 :=
      (diracProba_mutuallySingular_iff false ν).mp (hall false)
    have htrue : (ν : Measure Bool) {true} = 0 :=
      (diracProba_mutuallySingular_iff true ν).mp (hall true)
    have huniv : (ν : Measure Bool) Set.univ = 0 := by
      have heq : (Set.univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
      rw [heq]
      exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by simp [hfalse, htrue]))
    rw [measure_univ] at huniv
    exact one_ne_zero huniv

/-- Set-based finite positive witness on `Bool`: `{diracProba false, diracProba true}` is a
maximal mutually singular family of probability measures. -/
theorem isMaximalMutuallySingularProbFamily_pair_bool :
    IsMaximalMutuallySingularProbFamily
      ({diracProba false, diracProba true} : Set (ProbabilityMeasure Bool)) := by
  have hrange : Set.range (diracProba : Bool → ProbabilityMeasure Bool) =
      {diracProba false, diracProba true} := by
    ext μ; simp
  rw [← hrange]
  exact (isMaximalMutuallySingularIndexed_iff_injective_and_range.mp
    isMaximalMutuallySingularIndexed_diracProba_bool).2

/-- **Uncountable vastness theorem**: on any uncountable measurable space `α` with measurable
singletons, no countable family `F : Set (ProbabilityMeasure α)` is maximal mutually singular
(because the union of atoms across `F` is countable, leaving a point `x` whose Dirac mass is
mutually singular with every member of `F`). -/
theorem not_isMaximalMutuallySingularProbFamily_of_countable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (huniv : ¬ (Set.univ : Set α).Countable)
    {F : Set (ProbabilityMeasure α)} (hFc : F.Countable) :
    ¬ IsMaximalMutuallySingularProbFamily F := by
  intro hmax
  let A : Set α := ⋃ μ ∈ F, Measure.positiveSingletons (μ : Measure α)
  have hAc : A.Countable := hFc.biUnion fun μ _ ↦ Measure.countable_positiveSingletons _
  have hne : A ≠ Set.univ := fun heq ↦ huniv (heq ▸ hAc)
  obtain ⟨x, hxA⟩ := Set.nonempty_compl.mpr hne
  refine hmax.not_forall_mutuallySingular (diracProba x) fun μ hμ ↦ ?_
  rw [mutuallySingular_diracProba_iff]
  by_contra hx0
  exact hxA (Set.mem_biUnion hμ ((Measure.mem_positiveSingletons_iff _ _).mpr hx0))

/-- Indexed form of `not_isMaximalMutuallySingularProbFamily_of_countable`: on an uncountable
measurable space with measurable singletons, no family indexed by a countable type is maximal
mutually singular. -/
theorem not_isMaximalMutuallySingularIndexed_of_countable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (huniv : ¬ (Set.univ : Set α).Countable)
    {ι : Type*} [Countable ι] (μ : ι → ProbabilityMeasure α) :
    ¬ IsMaximalMutuallySingularIndexed μ := fun hmax ↦
  not_isMaximalMutuallySingularProbFamily_of_countable huniv (Set.countable_range μ)
    (isMaximalMutuallySingularIndexed_iff_injective_and_range.mp hmax).2

/-- Concrete mutual singularity on `[0, 1]`: normalized Lebesgue measure on `unitInterval` and
`diracProba x` are mutually singular for every `x : unitInterval`. -/
theorem mutuallySingular_volume_diracProba_unitInterval (x : unitInterval) :
    ((volume : Measure unitInterval).toProbabilityMeasure : Measure unitInterval) ⟂ₘ
      (diracProba x : Measure unitInterval) := by
  rw [mutuallySingular_diracProba_iff, Measure.coe_toProbabilityMeasure]
  exact measure_singleton x

/-- Measure-theoretic uncountability of `unitInterval`: `(Set.univ : Set unitInterval)` is not
countable because `volume` is atomless and has total mass `1`. -/
theorem not_countable_univ_unitInterval : ¬ (Set.univ : Set unitInterval).Countable := by
  intro hc
  have h0 : (volume : Measure unitInterval) Set.univ = 0 := hc.measure_zero _
  rw [measure_univ] at h0
  exact one_ne_zero h0

/-- On `unitInterval`, no countable set of Borel probability measures is maximal mutually
singular. -/
theorem not_isMaximalMutuallySingularProbFamily_of_countable_unitInterval
    {F : Set (ProbabilityMeasure unitInterval)} (hFc : F.Countable) :
    ¬ IsMaximalMutuallySingularProbFamily F :=
  not_isMaximalMutuallySingularProbFamily_of_countable not_countable_univ_unitInterval hFc

/-- On `unitInterval`, no singleton `{μ}` is a maximal mutually singular family of probability
measures. -/
theorem not_isMaximalMutuallySingularProbFamily_singleton_unitInterval
    (μ : ProbabilityMeasure unitInterval) :
    ¬ IsMaximalMutuallySingularProbFamily ({μ} : Set (ProbabilityMeasure unitInterval)) :=
  not_isMaximalMutuallySingularProbFamily_of_countable_unitInterval (Set.countable_singleton μ)

/-- Explicit sharpness witness on `[0, 1]`: `{volume}` is a mutually singular probability family on
`unitInterval` that is not maximal, since `volume` and `diracProba 0` are mutually singular. -/
theorem not_isMaximalMutuallySingularProbFamily_singleton_volume_unitInterval :
    IsMutuallySingularProbFamily
        ({(volume : Measure unitInterval).toProbabilityMeasure} :
          Set (ProbabilityMeasure unitInterval)) ∧
      (((volume : Measure unitInterval).toProbabilityMeasure : Measure unitInterval) ⟂ₘ
        (diracProba (0 : unitInterval) : Measure unitInterval)) ∧
      ¬ IsMaximalMutuallySingularProbFamily
        ({(volume : Measure unitInterval).toProbabilityMeasure} :
          Set (ProbabilityMeasure unitInterval)) :=
  ⟨isMutuallySingularProbFamily_singleton _,
    mutuallySingular_volume_diracProba_unitInterval 0,
    not_isMaximalMutuallySingularProbFamily_singleton_unitInterval _⟩

end Witnesses

end MeasureTheory
