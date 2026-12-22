module

public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Probability.MonteCarlo.SampleAverage

import Mathlib.Tactic.Positivity

/-!
# Scenario-Grouping Decomposition, Coarsening Monotonicity, and Block Partitions

Reusable optimization infrastructure over `ℝ` for Scenario-Grouping Based Decomposition (SGBD) of
finite-scenario two-stage stochastic programs:

1. **Finite scenario partitions and refinement (`Optimization.IsScenarioPartition`,
   `Optimization.RefinesPartition`)**: nonempty pairwise-disjoint covering families, unique group
   membership, index-set nonemptiness and cardinality bounds, disjoint-union sum decompositions,
   canonical endpoints (`Optimization.singletonPartition`, `Optimization.trivialPartition`),
   refinement preorder (`RefinesPartition.refl`, `RefinesPartition.trans`), and the unique fiber
   surjection (`Optimization.IsScenarioPartition.exists_fiber_map`,
   `Optimization.IsScenarioPartition.refinementMap`) with fiber sum identities.
2. **Group subproblems, SGBD bounds, and coarsening monotonicity (`Optimization.groupWeight`,
   `Optimization.groupRecourseObjective`, `Optimization.groupSubproblemVal`,
   `Optimization.partitionLowerBound`, `Optimization.sgbdUpperBound`)**: universal product
   identity `P_g * R_g(x) = ∑ ω ∈ G_g, w ω * q ω x` for nonnegative weights, bridge from uniform
   weights to `ProbabilityTheory.saaSubsampleExpectation`, lower-boundedness, the SGBD sandwich
   `waitAndSeeVal ≤ partitionLowerBound ≤ recourseOptVal ≤ sgbdUpperBound`, endpoint exactness,
   coarsening monotonicity `partitionLowerBound_mono_refinement`, zero-gap exactness certificates,
   and first-stage cost corollaries.
3. **Incremental centroids and consecutive block partitions (`Optimization.incrementalCentroid`,
   `Optimization.blockCount`, `Optimization.consecBlock`)**: online centroid recurrence bridged to
   `TauCeti.finiteMean_snoc`, ceiling identity `blockCount_eq_natCeil`, block cardinalities and
   last-block divisibility, nested block counts `blockCount_blockCount`, and coarsening refinement.
4. **Strict separation witness (`Optimization.exists_sgbd_strict_coarsening_witness`)**: explicit
   four-scenario uniform-weight witness separating `waitAndSeeVal = 1 / 2 < partitionLowerBound
   fine = 1 < recourseOptVal = 3 / 2 = sgbdUpperBound`, with an alternative partition at `3 / 2`.

## Main declarations

- **Partitions & refinement**: `IsScenarioPartition`, `isScenarioPartition_def`,
  `isScenarioPartition_iff`, `IsScenarioPartition.nonempty_group`, `IsScenarioPartition.disjoint`,
  `IsScenarioPartition.exists_mem`, `IsScenarioPartition.existsUnique_mem`,
  `IsScenarioPartition.nonempty_index`, `IsScenarioPartition.disjiUnion_eq_univ`,
  `IsScenarioPartition.biUnion_eq_univ`, `IsScenarioPartition.sum_eq_sum`,
  `IsScenarioPartition.sum_card_eq`, `IsScenarioPartition.card_le`,
  `IsScenarioPartition.comp_equiv`, `singletonPartition`, `singletonPartition_def`,
  `singletonPartition_apply`, `isScenarioPartition_singletonPartition`, `trivialPartition`,
  `trivialPartition_def`, `trivialPartition_apply`, `isScenarioPartition_trivialPartition`,
  `RefinesPartition`, `refinesPartition_def`, `refinesPartition_iff`, `RefinesPartition.refl`,
  `RefinesPartition.trans`, `refinesPartition_singletonPartition`,
  `refinesPartition_trivialPartition`, `IsScenarioPartition.exists_fiber_map`,
  `IsScenarioPartition.refinementMap`, `IsScenarioPartition.refinementMap_spec`,
  `IsScenarioPartition.refinementMap_eq`, `IsScenarioPartition.fiber_disjiUnion_eq`,
  `IsScenarioPartition.fiber_biUnion_eq`, `IsScenarioPartition.sum_fiber_eq`.
- **SGBD bounds & monotonicity**: `groupWeight`, `groupWeight_def`, `groupWeight_apply`,
  `groupWeight_nonneg`, `groupWeight_empty`, `groupWeight_singleton`, `sum_groupWeight_eq_one`,
  `IsScenarioPartition.groupWeight_eq_sum_fiber`, `groupRecourseObjective`,
  `groupRecourseObjective_def`, `groupRecourseObjective_apply`,
  `groupWeight_mul_groupRecourseObjective`,
  `groupRecourseObjective_uniformWeights_eq_saaSubsampleExpectation`,
  `sum_groupWeight_mul_groupRecourseObjective`,
  `IsScenarioPartition.groupWeight_mul_groupRecourseObjective_eq_sum_fiber`,
  `bddBelow_groupRecourseObjective`, `groupSubproblemVal`, `groupSubproblemVal_def`,
  `groupSubproblemVal_apply`, `groupSubproblemVal_le`, `le_groupSubproblemVal`,
  `groupSubproblemVal_eq_of_isMinOn`, `partitionLowerBound`, `partitionLowerBound_def`,
  `partitionLowerBound_apply`, `waitAndSeeVal_le_partitionLowerBound`,
  `partitionLowerBound_le_recourseOptVal`,
  `partitionLowerBound_trivialPartition_eq_recourseOptVal`,
  `partitionLowerBound_singletonPartition_eq_waitAndSeeVal`,
  `partitionLowerBound_mono_refinement`, `sgbdUpperBound`, `sgbdUpperBound_def`,
  `sgbdUpperBound_apply`, `sgbdUpperBound_le`, `sgbdUpperBound_eq_inf'`,
  `exists_sgbdUpperBound_eq`, `recourseOptVal_le_sgbdUpperBound`, `sgbd_sandwich`,
  `sgbdUpperBound_eq_recourseOptVal_of_isMinOn`, `sgbd_exact_of_eq`,
  `partitionLowerBound_withCost_le_sInf_twoStageObjective`,
  `sInf_twoStageObjective_le_sgbdUpperBound_withCost`, `sgbd_withCost_sandwich`.
- **Centroids & consecutive blocks**: `incrementalCentroid`, `incrementalCentroid_def`,
  `incrementalCentroid_apply`, `incrementalCentroid_zero`, `incrementalCentroid_eq_add_smul_sub`,
  `incrementalCentroid_eq_finiteMean_snoc`, `incrementalCentroid_rec_eq_finiteMean`, `blockCount`,
  `blockCount_def`, `blockCount_apply`, `blockCount_zero_left`, `blockCount_zero_right`,
  `blockCount_pos`, `blockCount_eq_natCeil`, `blockCount_blockCount`, `consecBlock`,
  `consecBlock_def`, `mem_consecBlock_iff`, `isScenarioPartition_consecBlock`,
  `card_consecBlock_eq`, `card_consecBlock_le`, `card_consecBlock_eq_of_lt`,
  `card_consecBlock_last`, `card_consecBlock_last_eq_iff_dvd`, `refinesPartition_consecBlock_mul`.
- **Witness**: `exists_sgbd_strict_coarsening_witness`.

## References

* Serhat Gul, *Scheduling chemotherapy appointments under uncertainty by considering different
  nursing care delivery schemes*, arXiv:2211.10258 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

open PaperLib.Optimization (sInf_eq_value_of_isMinOn)

/-! ### 1. Finite scenario partitions and refinement -/

section ScenarioPartitions

section PartitionBasics

variable {Ω Γ Γ' : Type*}

/-- Predicate asserting that `G : Γ → Finset Ω` partitions `Ω` into nonempty, pairwise disjoint
finite scenario groups covering `Ω`. -/
def IsScenarioPartition (G : Γ → Finset Ω) : Prop :=
  (∀ g : Γ, (G g).Nonempty) ∧
    Pairwise (fun g₁ g₂ ↦ Disjoint (G g₁) (G g₂)) ∧
    ∀ ω : Ω, ∃ g : Γ, ω ∈ G g

lemma isScenarioPartition_def (G : Γ → Finset Ω) :
    IsScenarioPartition G = ((∀ g : Γ, (G g).Nonempty) ∧
      Pairwise (fun g₁ g₂ ↦ Disjoint (G g₁) (G g₂)) ∧ ∀ ω : Ω, ∃ g : Γ, ω ∈ G g) := rfl

@[simp, grind =] lemma isScenarioPartition_iff {G : Γ → Finset Ω} :
    IsScenarioPartition G ↔ (∀ g : Γ, (G g).Nonempty) ∧
      Pairwise (fun g₁ g₂ ↦ Disjoint (G g₁) (G g₂)) ∧ ∀ ω : Ω, ∃ g : Γ, ω ∈ G g := Iff.rfl

/-- Every group in a scenario partition is nonempty. -/
theorem IsScenarioPartition.nonempty_group {G : Γ → Finset Ω}
    (hG : IsScenarioPartition G) (g : Γ) : (G g).Nonempty := hG.1 g

/-- Distinct indices in a scenario partition map to disjoint scenario groups. -/
theorem IsScenarioPartition.disjoint {G : Γ → Finset Ω}
    (hG : IsScenarioPartition G) {g₁ g₂ : Γ} (hNe : g₁ ≠ g₂) : Disjoint (G g₁) (G g₂) := hG.2.1 hNe

/-- Every scenario `ω : Ω` belongs to at least one group of the partition. -/
theorem IsScenarioPartition.exists_mem {G : Γ → Finset Ω}
    (hG : IsScenarioPartition G) (ω : Ω) : ∃ g : Γ, ω ∈ G g := hG.2.2 ω

/-- Every scenario `ω : Ω` belongs to a unique group of the partition. -/
theorem IsScenarioPartition.existsUnique_mem {G : Γ → Finset Ω}
    (hG : IsScenarioPartition G) (ω : Ω) : ∃! g : Γ, ω ∈ G g := by
  obtain ⟨g, hg⟩ := hG.exists_mem ω
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  by_contra hNe; exact Finset.disjoint_left.mp (hG.disjoint hNe) hg' hg

/-- Any scenario partition of a nonempty scenario space has a nonempty index type. -/
theorem IsScenarioPartition.nonempty_index [Nonempty Ω] {G : Γ → Finset Ω}
    (hG : IsScenarioPartition G) : Nonempty Γ :=
  let ⟨ω⟩ := ‹Nonempty Ω›; ⟨(hG.exists_mem ω).choose⟩

/-- Reindexing a scenario partition by an equivalence `e : Γ' ≃ Γ` yields a scenario partition. -/
theorem IsScenarioPartition.comp_equiv {G : Γ → Finset Ω} (hG : IsScenarioPartition G)
    (e : Γ' ≃ Γ) : IsScenarioPartition (G ∘ e) :=
  ⟨fun g ↦ hG.nonempty_group (e g), fun _ _ hNe ↦ hG.disjoint (fun h ↦ hNe (e.injective h)),
    fun ω ↦ let ⟨g, hg⟩ := hG.exists_mem ω; ⟨e.symm g, by simpa using hg⟩⟩

/-- The disjoint union of all groups in a scenario partition equals `Finset.univ`. -/
theorem IsScenarioPartition.disjiUnion_eq_univ [Fintype Ω] [Fintype Γ] {G : Γ → Finset Ω}
    (hG : IsScenarioPartition G) :
    Finset.univ.disjiUnion G (fun _ _ _ _ h ↦ hG.disjoint h) = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun ω ↦
    let ⟨g, hg⟩ := hG.exists_mem ω; Finset.mem_disjiUnion.mpr ⟨g, Finset.mem_univ g, hg⟩

/-- The union of all groups in a scenario partition equals `Finset.univ`. -/
theorem IsScenarioPartition.biUnion_eq_univ [Fintype Ω] [Fintype Γ] [DecidableEq Ω]
    {G : Γ → Finset Ω} (hG : IsScenarioPartition G) : Finset.univ.biUnion G = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun ω ↦
    let ⟨g, hg⟩ := hG.exists_mem ω; Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, hg⟩

/-- Summing `f : Ω → M` over each group and then over `Γ` equals the total sum over `Ω`. -/
theorem IsScenarioPartition.sum_eq_sum [Fintype Ω] [Fintype Γ] {M : Type*} [AddCommMonoid M]
    {G : Γ → Finset Ω} (hG : IsScenarioPartition G) (f : Ω → M) :
    ∑ g : Γ, ∑ ω ∈ G g, f ω = ∑ ω : Ω, f ω := by
  have hDisj : (↑(Finset.univ : Finset Γ) : Set Γ).PairwiseDisjoint G :=
    fun _ _ _ _ h ↦ hG.disjoint h
  rw [← Finset.sum_disjiUnion Finset.univ G hDisj, hG.disjiUnion_eq_univ]

/-- The cardinalities of all groups in a scenario partition sum to `Fintype.card Ω`. -/
theorem IsScenarioPartition.sum_card_eq [Fintype Ω] [Fintype Γ] {G : Γ → Finset Ω}
    (hG : IsScenarioPartition G) : ∑ g : Γ, (G g).card = Fintype.card Ω := by
  simpa using hG.sum_eq_sum (fun _ ↦ (1 : ℕ))

/-- The number of groups in a scenario partition is at most `Fintype.card Ω`. -/
theorem IsScenarioPartition.card_le [Fintype Ω] [Fintype Γ] {G : Γ → Finset Ω}
    (hG : IsScenarioPartition G) : Fintype.card Γ ≤ Fintype.card Ω := by
  calc Fintype.card Γ = ∑ _g : Γ, 1 := by simp
    _ ≤ ∑ g : Γ, (G g).card := Finset.sum_le_sum fun g _ ↦ (hG.nonempty_group g).card_pos
    _ = Fintype.card Ω := hG.sum_card_eq

end PartitionBasics

section CanonicalPartitions

/-- The finest (singleton) scenario partition `ω ↦ {ω}` on `Ω`. -/
def singletonPartition (Ω : Type*) : Ω → Finset Ω := fun ω ↦ {ω}

lemma singletonPartition_def (Ω : Type*) : singletonPartition Ω = fun ω ↦ {ω} := rfl

@[simp, grind =] lemma singletonPartition_apply (Ω : Type*) (ω : Ω) :
    singletonPartition Ω ω = {ω} := rfl

/-- The singleton family `singletonPartition Ω` is a scenario partition of `Ω`. -/
theorem isScenarioPartition_singletonPartition (Ω : Type*) :
    IsScenarioPartition (singletonPartition Ω) :=
  ⟨fun ω ↦ Finset.singleton_nonempty ω, fun _ _ hNe ↦ by simp [singletonPartition_apply, hNe],
    fun ω ↦ ⟨ω, by simp [singletonPartition_apply]⟩⟩

/-- The coarsest (trivial single-group) scenario partition `Fin 1 → Finset Ω`. -/
def trivialPartition (Ω : Type*) [Fintype Ω] : Fin 1 → Finset Ω := fun _ ↦ Finset.univ

lemma trivialPartition_def (Ω : Type*) [Fintype Ω] :
    trivialPartition Ω = fun _ ↦ Finset.univ := rfl

@[simp, grind =] lemma trivialPartition_apply (Ω : Type*) [Fintype Ω] (g : Fin 1) :
    trivialPartition Ω g = Finset.univ := rfl

/-- On any nonempty finite scenario space `Ω`, `trivialPartition Ω` is a scenario partition. -/
theorem isScenarioPartition_trivialPartition (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    IsScenarioPartition (trivialPartition Ω) :=
  ⟨fun _ ↦ Finset.univ_nonempty, fun g₁ g₂ hNe ↦ absurd (Subsingleton.elim g₁ g₂) hNe,
    fun ω ↦ ⟨0, Finset.mem_univ ω⟩⟩

end CanonicalPartitions

section RefinementAndFibers

variable {Ω Γ₁ Γ₂ Γ₃ : Type*}

/-- Refinement preorder on scenario partitions: `G₁` refines `G₂` if every group `G₁ g₁` is
contained in some group `G₂ g₂`. -/
def RefinesPartition (G₁ : Γ₁ → Finset Ω) (G₂ : Γ₂ → Finset Ω) : Prop :=
  ∀ g₁ : Γ₁, ∃ g₂ : Γ₂, G₁ g₁ ⊆ G₂ g₂

lemma refinesPartition_def (G₁ : Γ₁ → Finset Ω) (G₂ : Γ₂ → Finset Ω) :
    RefinesPartition G₁ G₂ = (∀ g₁ : Γ₁, ∃ g₂ : Γ₂, G₁ g₁ ⊆ G₂ g₂) := rfl

@[simp, grind =] lemma refinesPartition_iff {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω} :
    RefinesPartition G₁ G₂ ↔ ∀ g₁ : Γ₁, ∃ g₂ : Γ₂, G₁ g₁ ⊆ G₂ g₂ := Iff.rfl

/-- Partition refinement is reflexive. -/
theorem RefinesPartition.refl (G : Γ₁ → Finset Ω) : RefinesPartition G G :=
  fun g ↦ ⟨g, Finset.Subset.rfl⟩

/-- Partition refinement is transitive. -/
theorem RefinesPartition.trans {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω} {G₃ : Γ₃ → Finset Ω}
    (h₁₂ : RefinesPartition G₁ G₂) (h₂₃ : RefinesPartition G₂ G₃) : RefinesPartition G₁ G₃ :=
  fun g₁ ↦ let ⟨g₂, h₁₂'⟩ := h₁₂ g₁; let ⟨g₃, h₂₃'⟩ := h₂₃ g₂; ⟨g₃, h₁₂'.trans h₂₃'⟩

/-- `singletonPartition Ω` refines every scenario partition `G` of `Ω`. -/
theorem refinesPartition_singletonPartition {G : Γ₁ → Finset Ω} (hG : IsScenarioPartition G) :
    RefinesPartition (singletonPartition Ω) G := fun ω ↦
  let ⟨g, hg⟩ := hG.exists_mem ω; ⟨g, by simpa [singletonPartition_apply] using hg⟩

/-- Every scenario family `G` on a finite space `Ω` refines `trivialPartition Ω`. -/
theorem refinesPartition_trivialPartition [Fintype Ω] (G : Γ₁ → Finset Ω) :
    RefinesPartition G (trivialPartition Ω) := fun _ ↦ ⟨0, Finset.subset_univ _⟩

private lemma surjective_of_partition_subset {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω}
    (hG₁ : IsScenarioPartition G₁) (hG₂ : IsScenarioPartition G₂)
    {σ : Γ₁ → Γ₂} (hSub : ∀ g₁ : Γ₁, G₁ g₁ ⊆ G₂ (σ g₁)) : Function.Surjective σ := by
  intro g₂
  obtain ⟨ω, hω₂⟩ := hG₂.nonempty_group g₂
  obtain ⟨g₁, hω₁⟩ := hG₁.exists_mem ω
  refine ⟨g₁, ?_⟩
  by_contra hNe; exact Finset.disjoint_left.mp (hG₂.disjoint hNe) (hSub g₁ hω₁) hω₂

/-- If `G₁` refines `G₂`, there is a unique surjection `σ : Γ₁ → Γ₂` with `G₁ g₁ ⊆ G₂ (σ g₁)`. -/
theorem IsScenarioPartition.exists_fiber_map {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω}
    (hG₁ : IsScenarioPartition G₁) (hG₂ : IsScenarioPartition G₂)
    (hRef : RefinesPartition G₁ G₂) :
    ∃! σ : Γ₁ → Γ₂, Function.Surjective σ ∧ ∀ g₁ : Γ₁, G₁ g₁ ⊆ G₂ (σ g₁) := by
  choose σ hSub using hRef
  refine ⟨σ, ⟨surjective_of_partition_subset hG₁ hG₂ hSub, hSub⟩, fun τ hτ ↦ ?_⟩
  ext g₁
  obtain ⟨ω, hω⟩ := hG₁.nonempty_group g₁
  by_contra hNe; exact Finset.disjoint_left.mp (hG₂.disjoint hNe) (hτ.2 g₁ hω) (hSub g₁ hω)

/-- Canonical unique surjection `Γ₁ → Γ₂` associated with a refinement `G₁ ⪯ G₂`. -/
noncomputable def IsScenarioPartition.refinementMap {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω}
    (hG₁ : IsScenarioPartition G₁) (hG₂ : IsScenarioPartition G₂)
    (hRef : RefinesPartition G₁ G₂) : Γ₁ → Γ₂ :=
  Classical.choose (hG₁.exists_fiber_map hG₂ hRef).exists

/-- Specification of `IsScenarioPartition.refinementMap`. -/
theorem IsScenarioPartition.refinementMap_spec {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω}
    (hG₁ : IsScenarioPartition G₁) (hG₂ : IsScenarioPartition G₂)
    (hRef : RefinesPartition G₁ G₂) :
    Function.Surjective (hG₁.refinementMap hG₂ hRef) ∧
      ∀ g₁ : Γ₁, G₁ g₁ ⊆ G₂ (hG₁.refinementMap hG₂ hRef g₁) :=
  Classical.choose_spec (hG₁.exists_fiber_map hG₂ hRef).exists

/-- Uniqueness characterization of `IsScenarioPartition.refinementMap`. -/
theorem IsScenarioPartition.refinementMap_eq {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω}
    (hG₁ : IsScenarioPartition G₁) (hG₂ : IsScenarioPartition G₂)
    (hRef : RefinesPartition G₁ G₂) {τ : Γ₁ → Γ₂} (hSub : ∀ g₁ : Γ₁, G₁ g₁ ⊆ G₂ (τ g₁)) :
    τ = hG₁.refinementMap hG₂ hRef :=
  (hG₁.exists_fiber_map hG₂ hRef).unique ⟨surjective_of_partition_subset hG₁ hG₂ hSub, hSub⟩
    (hG₁.refinementMap_spec hG₂ hRef)

/-- Each coarse group `G₂ g₂` is the disjoint union of the fine groups in `σ⁻¹({g₂})`. -/
theorem IsScenarioPartition.fiber_disjiUnion_eq [Fintype Γ₁] [DecidableEq Γ₂]
    {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω}
    (hG₁ : IsScenarioPartition G₁) (hG₂ : IsScenarioPartition G₂)
    {σ : Γ₁ → Γ₂} (hSub : ∀ g₁ : Γ₁, G₁ g₁ ⊆ G₂ (σ g₁)) (g₂ : Γ₂) :
    (Finset.univ.filter (fun g₁ ↦ σ g₁ = g₂)).disjiUnion G₁
        (fun _ _ _ _ h ↦ hG₁.disjoint h) = G₂ g₂ := by
  ext ω; constructor
  · intro h; rcases Finset.mem_disjiUnion.mp h with ⟨g₁, hg₁, hω⟩
    rw [Finset.mem_filter] at hg₁; exact hg₁.2 ▸ hSub g₁ hω
  · intro hω₂; obtain ⟨g₁, hω₁⟩ := hG₁.exists_mem ω
    refine Finset.mem_disjiUnion.mpr ⟨g₁, Finset.mem_filter.mpr ⟨Finset.mem_univ g₁, ?_⟩, hω₁⟩
    by_contra hNe; exact Finset.disjoint_left.mp (hG₂.disjoint hNe) (hSub g₁ hω₁) hω₂

/-- Each coarse group `G₂ g₂` equals the union of the fine groups in `σ⁻¹({g₂})`. -/
theorem IsScenarioPartition.fiber_biUnion_eq [Fintype Γ₁] [DecidableEq Γ₂] [DecidableEq Ω]
    {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω}
    (hG₁ : IsScenarioPartition G₁) (hG₂ : IsScenarioPartition G₂)
    {σ : Γ₁ → Γ₂} (hSub : ∀ g₁ : Γ₁, G₁ g₁ ⊆ G₂ (σ g₁)) (g₂ : Γ₂) :
    (Finset.univ.filter (fun g₁ ↦ σ g₁ = g₂)).biUnion G₁ = G₂ g₂ := by
  have hDisj : (↑(Finset.univ.filter (fun g₁ ↦ σ g₁ = g₂)) : Set Γ₁).PairwiseDisjoint G₁ :=
    fun _ _ _ _ h ↦ hG₁.disjoint h
  rw [← Finset.disjiUnion_eq_biUnion _ G₁ hDisj]
  exact hG₁.fiber_disjiUnion_eq hG₂ hSub g₂

/-- Fiber sum decomposition of `f : Ω → M` across `σ⁻¹({g₂})`. -/
theorem IsScenarioPartition.sum_fiber_eq [Fintype Γ₁] [DecidableEq Γ₂]
    {M : Type*} [AddCommMonoid M] {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω}
    (hG₁ : IsScenarioPartition G₁) (hG₂ : IsScenarioPartition G₂)
    {σ : Γ₁ → Γ₂} (hSub : ∀ g₁ : Γ₁, G₁ g₁ ⊆ G₂ (σ g₁)) (g₂ : Γ₂) (f : Ω → M) :
    ∑ g₁ ∈ Finset.univ.filter (fun g₁ ↦ σ g₁ = g₂), ∑ ω ∈ G₁ g₁, f ω = ∑ ω ∈ G₂ g₂, f ω := by
  have hDisj : (↑(Finset.univ.filter (fun g₁ ↦ σ g₁ = g₂)) : Set Γ₁).PairwiseDisjoint G₁ :=
    fun _ _ _ _ h ↦ hG₁.disjoint h
  rw [← Finset.sum_disjiUnion _ G₁ hDisj, hG₁.fiber_disjiUnion_eq hG₂ hSub g₂]

end RefinementAndFibers

end ScenarioPartitions

/-! ### 2. Group subproblems, SGBD lower/upper bounds, and coarsening monotonicity -/

section GroupSubproblemsAndBounds

section GroupWeightsAndObjectives

variable {Ω X Γ Γ₁ Γ₂ : Type*}

/-- Total probability weight `∑ ω ∈ G, w ω` of a scenario group `G : Finset Ω`. -/
def groupWeight (w : Ω → ℝ) (G : Finset Ω) : ℝ := ∑ ω ∈ G, w ω

lemma groupWeight_def (w : Ω → ℝ) (G : Finset Ω) : groupWeight w G = ∑ ω ∈ G, w ω := rfl

@[simp, grind =] lemma groupWeight_apply (w : Ω → ℝ) (G : Finset Ω) :
    groupWeight w G = ∑ ω ∈ G, w ω := rfl

/-- Nonnegativity of `groupWeight w G` when scenario weights are nonnegative on `G`. -/
theorem groupWeight_nonneg {w : Ω → ℝ} {G : Finset Ω} (hw : ∀ ω ∈ G, 0 ≤ w ω) :
    0 ≤ groupWeight w G := Finset.sum_nonneg hw

/-- The weight of the empty scenario group is `0`. -/
@[grind =] theorem groupWeight_empty (w : Ω → ℝ) : groupWeight w ∅ = 0 := by
  simp [groupWeight_apply]

/-- The weight of a singleton scenario group `{ω}` equals `w ω`. -/
@[grind =] theorem groupWeight_singleton (w : Ω → ℝ) (ω : Ω) : groupWeight w {ω} = w ω := by
  simp [groupWeight_apply]

/-- Under probability weights `IsProbWeights w`, group weights of a partition sum to `1`. -/
theorem sum_groupWeight_eq_one [Fintype Ω] [Fintype Γ] {w : Ω → ℝ} {G : Γ → Finset Ω}
    (hw : IsProbWeights w) (hG : IsScenarioPartition G) : ∑ g : Γ, groupWeight w (G g) = 1 := by
  simp only [groupWeight_apply]; rw [hG.sum_eq_sum w, hw.sum_eq_one]

/-- Fiber decomposition of coarse group weights under a refinement `G₁ ⪯ G₂`. -/
theorem IsScenarioPartition.groupWeight_eq_sum_fiber [Fintype Γ₁] [DecidableEq Γ₂]
    {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω}
    (hG₁ : IsScenarioPartition G₁) (hG₂ : IsScenarioPartition G₂)
    {σ : Γ₁ → Γ₂} (hSub : ∀ g₁ : Γ₁, G₁ g₁ ⊆ G₂ (σ g₁)) (w : Ω → ℝ) (g₂ : Γ₂) :
    groupWeight w (G₂ g₂) =
      ∑ g₁ ∈ Finset.univ.filter (fun g₁ ↦ σ g₁ = g₂), groupWeight w (G₁ g₁) := by
  simp only [groupWeight_apply]; exact (hG₁.sum_fiber_eq hG₂ hSub g₂ w).symm

/-- Conditional group recourse objective `(groupWeight w G)⁻¹ * ∑ ω ∈ G, w ω * q ω x`. -/
noncomputable def groupRecourseObjective (w : Ω → ℝ) (q : Ω → X → ℝ) (G : Finset Ω)
    (x : X) : ℝ := (groupWeight w G)⁻¹ * ∑ ω ∈ G, w ω * q ω x

lemma groupRecourseObjective_def (w : Ω → ℝ) (q : Ω → X → ℝ) (G : Finset Ω) (x : X) :
    groupRecourseObjective w q G x = (groupWeight w G)⁻¹ * ∑ ω ∈ G, w ω * q ω x := rfl

@[simp, grind =] lemma groupRecourseObjective_apply (w : Ω → ℝ) (q : Ω → X → ℝ) (G : Finset Ω)
    (x : X) : groupRecourseObjective w q G x = (groupWeight w G)⁻¹ * ∑ ω ∈ G, w ω * q ω x := rfl

/-- Universal group-weight product identity: for `∀ ω, 0 ≤ w ω`,
`groupWeight w G * groupRecourseObjective w q G x = ∑ ω ∈ G, w ω * q ω x`. -/
theorem groupWeight_mul_groupRecourseObjective {w : Ω → ℝ} {q : Ω → X → ℝ}
    {G : Finset Ω} (hw : ∀ ω : Ω, 0 ≤ w ω) (x : X) :
    groupWeight w G * groupRecourseObjective w q G x = ∑ ω ∈ G, w ω * q ω x := by
  rw [groupRecourseObjective_apply]
  rcases eq_or_ne (groupWeight w G) 0 with h0 | hNe
  · have hAll : ∀ ω ∈ G, w ω = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ ↦ hw ω)).mp h0
    rw [h0, zero_mul, Finset.sum_eq_zero fun ω hω ↦ by simp [hAll ω hω]]
  · rw [← mul_assoc, mul_inv_cancel₀ hNe, one_mul]

private lemma groupRecourseObjective_singleton_of_ne_zero {w : Ω → ℝ} {q : Ω → X → ℝ}
    {ω : Ω} (hw : w ω ≠ 0) (x : X) : groupRecourseObjective w q {ω} x = q ω x := by
  rw [groupRecourseObjective_apply, groupWeight_singleton, Finset.sum_singleton, ← mul_assoc,
    inv_mul_cancel₀ hw, one_mul]

/-- Under uniform weights on `Ω`, `groupRecourseObjective` coincides with
`ProbabilityTheory.saaSubsampleExpectation G (fun ω ↦ q ω x)`. -/
theorem groupRecourseObjective_uniformWeights_eq_saaSubsampleExpectation [Fintype Ω]
    (q : Ω → X → ℝ) (G : Finset Ω) (x : X) :
    groupRecourseObjective (uniformWeights Ω) q G x =
      ProbabilityTheory.saaSubsampleExpectation G (fun ω ↦ q ω x) := by
  rw [groupRecourseObjective_apply, groupWeight_apply,
    ProbabilityTheory.saaSubsampleExpectation_apply]
  rcases isEmpty_or_nonempty Ω with hEmpty | _
  · simp [Finset.eq_empty_of_forall_notMem fun ω _ ↦ IsEmpty.false ω]
  · rcases G.eq_empty_or_nonempty with rfl | hGNe
    · simp
    · have hN : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hCard : (G.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hGNe.card_ne_zero
      have hW : ∑ _ω ∈ G, uniformWeights Ω _ω = (G.card : ℝ) * (Fintype.card Ω : ℝ)⁻¹ := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hNum : ∑ ω ∈ G, uniformWeights Ω ω * q ω x =
          (Fintype.card Ω : ℝ)⁻¹ * ∑ ω ∈ G, q ω x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by rw [uniformWeights_apply]
      rw [hW, hNum]; field_simp [hN, hCard]

/-- Summing `groupWeight w (G g) * groupRecourseObjective w q (G g) x` over a scenario partition
recovers `recourseObjective w q x`. -/
theorem sum_groupWeight_mul_groupRecourseObjective [Fintype Ω] [Fintype Γ]
    {w : Ω → ℝ} {q : Ω → X → ℝ} {G : Γ → Finset Ω}
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hG : IsScenarioPartition G) (x : X) :
    ∑ g : Γ, groupWeight w (G g) * groupRecourseObjective w q (G g) x =
      recourseObjective w q x := by
  have hCongr : ∑ g : Γ, groupWeight w (G g) * groupRecourseObjective w q (G g) x =
      ∑ g : Γ, ∑ ω ∈ G g, w ω * q ω x :=
    Finset.sum_congr rfl fun g _ ↦ groupWeight_mul_groupRecourseObjective hw x
  rw [hCongr, hG.sum_eq_sum (fun ω ↦ w ω * q ω x), recourseObjective_apply]

/-- Fiber decomposition of conditional group objectives under a refinement `G₁ ⪯ G₂`. -/
theorem IsScenarioPartition.groupWeight_mul_groupRecourseObjective_eq_sum_fiber
    [Fintype Γ₁] [DecidableEq Γ₂] {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω}
    (hG₁ : IsScenarioPartition G₁) (hG₂ : IsScenarioPartition G₂)
    {σ : Γ₁ → Γ₂} (hSub : ∀ g₁ : Γ₁, G₁ g₁ ⊆ G₂ (σ g₁))
    {w : Ω → ℝ} (hw : ∀ ω : Ω, 0 ≤ w ω) (q : Ω → X → ℝ) (g₂ : Γ₂) (x : X) :
    groupWeight w (G₂ g₂) * groupRecourseObjective w q (G₂ g₂) x =
      ∑ g₁ ∈ Finset.univ.filter (fun g₁ ↦ σ g₁ = g₂),
        groupWeight w (G₁ g₁) * groupRecourseObjective w q (G₁ g₁) x := by
  rw [groupWeight_mul_groupRecourseObjective hw x]
  have hCongr : ∑ g₁ ∈ Finset.univ.filter (fun g₁ ↦ σ g₁ = g₂),
        groupWeight w (G₁ g₁) * groupRecourseObjective w q (G₁ g₁) x =
      ∑ g₁ ∈ Finset.univ.filter (fun g₁ ↦ σ g₁ = g₂), ∑ ω ∈ G₁ g₁, w ω * q ω x :=
    Finset.sum_congr rfl fun g₁ _ ↦ groupWeight_mul_groupRecourseObjective hw x
  rw [hCongr, hG₁.sum_fiber_eq hG₂ hSub g₂ (fun ω ↦ w ω * q ω x)]

/-- If scenario weights are nonnegative and each `q ω '' S` is bounded below, then
`groupRecourseObjective w q G '' S` is bounded below. -/
theorem bddBelow_groupRecourseObjective {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ}
    (G : Finset Ω) (hw : ∀ ω : Ω, 0 ≤ w ω) (hBdd : ∀ ω : Ω, BddBelow (q ω '' S)) :
    BddBelow (groupRecourseObjective w q G '' S) := by
  classical
  let m : Ω → ℝ := fun ω ↦ Classical.choose (hBdd ω)
  have hm : ∀ ω : Ω, ∀ y ∈ q ω '' S, m ω ≤ y := fun ω ↦ Classical.choose_spec (hBdd ω)
  refine ⟨(groupWeight w G)⁻¹ * ∑ ω ∈ G, w ω * m ω, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [groupRecourseObjective_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (groupWeight_nonneg fun ω _ ↦ hw ω))
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hm ω _ ⟨x, hx, rfl⟩) (hw ω)

end GroupWeightsAndObjectives

section GroupSubproblemsAndLowerBound

variable {Ω X Γ Γ₁ Γ₂ : Type*}

/-- Optimal value of the conditional subproblem on scenario group `G : Finset Ω`. -/
noncomputable def groupSubproblemVal (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ)
    (G : Finset Ω) : ℝ := sInf (groupRecourseObjective w q G '' S)

lemma groupSubproblemVal_def (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ) (G : Finset Ω) :
    groupSubproblemVal S w q G = sInf (groupRecourseObjective w q G '' S) := rfl

@[simp, grind =] lemma groupSubproblemVal_apply (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ)
    (G : Finset Ω) : groupSubproblemVal S w q G = sInf (groupRecourseObjective w q G '' S) := rfl

/-- Any feasible `x ∈ S` upper-bounds `groupSubproblemVal S w q G` when bounded below. -/
theorem groupSubproblemVal_le {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {G : Finset Ω} {x : X}
    (hBdd : BddBelow (groupRecourseObjective w q G '' S)) (hx : x ∈ S) :
    groupSubproblemVal S w q G ≤ groupRecourseObjective w q G x := csInf_le hBdd ⟨x, hx, rfl⟩

/-- Any uniform lower bound `m` on `groupRecourseObjective w q G` over nonempty `S` bounds
`groupSubproblemVal S w q G` below. -/
theorem le_groupSubproblemVal {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {G : Finset Ω} {m : ℝ}
    (hNe : S.Nonempty) (hLe : ∀ x ∈ S, m ≤ groupRecourseObjective w q G x) :
    m ≤ groupSubproblemVal S w q G :=
  le_csInf (hNe.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hLe x hx)

/-- If `x ∈ S` minimizes `groupRecourseObjective w q G` on `S`, then `groupSubproblemVal S w q G`
equals `groupRecourseObjective w q G x`. -/
theorem groupSubproblemVal_eq_of_isMinOn {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {G : Finset Ω}
    {x : X} (hMin : IsMinOn (groupRecourseObjective w q G) S x) (hx : x ∈ S) :
    groupSubproblemVal S w q G = groupRecourseObjective w q G x := sInf_eq_value_of_isMinOn hMin hx

/-- Scenario-grouping decomposition lower bound associated with partition `G : Γ → Finset Ω`. -/
noncomputable def partitionLowerBound [Fintype Γ] (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ)
    (G : Γ → Finset Ω) : ℝ := ∑ g : Γ, groupWeight w (G g) * groupSubproblemVal S w q (G g)

lemma partitionLowerBound_def [Fintype Γ] (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ)
    (G : Γ → Finset Ω) :
    partitionLowerBound S w q G =
      ∑ g : Γ, groupWeight w (G g) * groupSubproblemVal S w q (G g) := rfl

@[simp, grind =] lemma partitionLowerBound_apply [Fintype Γ] (S : Set X) (w : Ω → ℝ)
    (q : Ω → X → ℝ) (G : Γ → Finset Ω) :
    partitionLowerBound S w q G =
      ∑ g : Γ, groupWeight w (G g) * groupSubproblemVal S w q (G g) := rfl

private lemma sum_waitAndSee_group_le {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ}
    (G : Finset Ω) (hNe : S.Nonempty) (hw : ∀ ω : Ω, 0 ≤ w ω)
    (hBdd : ∀ ω : Ω, BddBelow (q ω '' S)) :
    ∑ ω ∈ G, w ω * sInf (q ω '' S) ≤ groupWeight w G * groupSubproblemVal S w q G := by
  rcases eq_or_ne (groupWeight w G) 0 with h0 | hPosNe
  · have hAll : ∀ ω ∈ G, w ω = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ ↦ hw ω)).mp h0
    rw [h0, zero_mul, Finset.sum_eq_zero fun ω hω ↦ by simp [hAll ω hω]]
  · have hWNonneg : 0 ≤ groupWeight w G := groupWeight_nonneg fun ω _ ↦ hw ω
    have hSub : (groupWeight w G)⁻¹ * ∑ ω ∈ G, w ω * sInf (q ω '' S) ≤
        groupSubproblemVal S w q G := by
      refine le_groupSubproblemVal hNe fun x hx ↦ ?_
      rw [groupRecourseObjective_apply]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (csInf_le (hBdd ω) ⟨x, hx, rfl⟩) (hw ω))
        (inv_nonneg.mpr hWNonneg)
    calc ∑ ω ∈ G, w ω * sInf (q ω '' S)
        = groupWeight w G * ((groupWeight w G)⁻¹ * ∑ ω ∈ G, w ω * sInf (q ω '' S)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hPosNe, one_mul]
      _ ≤ groupWeight w G * groupSubproblemVal S w q G := mul_le_mul_of_nonneg_left hSub hWNonneg

/-- Wait-and-See lower bound: `waitAndSeeVal S w q ≤ partitionLowerBound S w q G`. -/
theorem waitAndSeeVal_le_partitionLowerBound [Fintype Ω] [Fintype Γ]
    {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {G : Γ → Finset Ω}
    (hNe : S.Nonempty) (hw : ∀ ω : Ω, 0 ≤ w ω)
    (hBdd : ∀ ω : Ω, BddBelow (q ω '' S)) (hG : IsScenarioPartition G) :
    waitAndSeeVal S w q ≤ partitionLowerBound S w q G := by
  rw [waitAndSeeVal_apply, ← hG.sum_eq_sum (fun ω ↦ w ω * sInf (q ω '' S)),
    partitionLowerBound_apply]
  exact Finset.sum_le_sum fun g _ ↦ sum_waitAndSee_group_le (G g) hNe hw hBdd

/-- Every partition lower bound underestimates `recourseOptVal S w q`. -/
theorem partitionLowerBound_le_recourseOptVal [Fintype Ω] [Fintype Γ]
    {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {G : Γ → Finset Ω}
    (hNe : S.Nonempty) (hw : ∀ ω : Ω, 0 ≤ w ω)
    (hBdd : ∀ ω : Ω, BddBelow (q ω '' S)) (hG : IsScenarioPartition G) :
    partitionLowerBound S w q G ≤ recourseOptVal S w q := by
  refine le_recourseOptVal hNe fun x hx ↦ ?_
  rw [partitionLowerBound_apply, ← sum_groupWeight_mul_groupRecourseObjective hw hG x]
  exact Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left
    (groupSubproblemVal_le (bddBelow_groupRecourseObjective (G g) hw hBdd) hx)
    (groupWeight_nonneg fun ω _ ↦ hw ω)

/-- On `trivialPartition Ω`, `partitionLowerBound` coincides with `recourseOptVal`. -/
theorem partitionLowerBound_trivialPartition_eq_recourseOptVal [Fintype Ω]
    {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} (hw : IsProbWeights w) :
    partitionLowerBound S w q (trivialPartition Ω) = recourseOptVal S w q := by
  have hW : groupWeight w Finset.univ = 1 := by rw [groupWeight_apply, hw.sum_eq_one]
  have hObj : groupRecourseObjective w q Finset.univ = recourseObjective w q := by
    ext x; rw [groupRecourseObjective_apply, recourseObjective_apply, hW, inv_one, one_mul]
  rw [partitionLowerBound_apply, Fin.sum_univ_one]
  simp only [trivialPartition_apply, hW, one_mul, groupSubproblemVal_apply, recourseOptVal_apply,
    hObj]

/-- On `singletonPartition Ω`, `partitionLowerBound` coincides with `waitAndSeeVal`. -/
theorem partitionLowerBound_singletonPartition_eq_waitAndSeeVal [Fintype Ω]
    (S : Set X) (w : Ω → ℝ) (q : Ω → X → ℝ) :
    partitionLowerBound S w q (singletonPartition Ω) = waitAndSeeVal S w q := by
  rw [partitionLowerBound_apply, waitAndSeeVal_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [singletonPartition_apply, groupWeight_singleton]
  rcases eq_or_ne (w ω) 0 with h0 | hNe
  · simp [h0]
  · have hObj : groupRecourseObjective w q {ω} = q ω :=
      funext fun x ↦ groupRecourseObjective_singleton_of_ne_zero hNe x
    rw [groupSubproblemVal_apply, hObj]

/-- **Coarsening monotonicity**: if scenario partition `G₁` refines `G₂`, then
`partitionLowerBound S w q G₁ ≤ partitionLowerBound S w q G₂`. -/
theorem partitionLowerBound_mono_refinement [Fintype Γ₁] [Fintype Γ₂]
    {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {G₁ : Γ₁ → Finset Ω} {G₂ : Γ₂ → Finset Ω}
    (hNe : S.Nonempty) (hw : ∀ ω : Ω, 0 ≤ w ω) (hBdd : ∀ ω : Ω, BddBelow (q ω '' S))
    (hG₁ : IsScenarioPartition G₁) (hG₂ : IsScenarioPartition G₂)
    (hRef : RefinesPartition G₁ G₂) :
    partitionLowerBound S w q G₁ ≤ partitionLowerBound S w q G₂ := by
  classical
  let σ : Γ₁ → Γ₂ := hG₁.refinementMap hG₂ hRef
  have hSub : ∀ g₁ : Γ₁, G₁ g₁ ⊆ G₂ (σ g₁) := (hG₁.refinementMap_spec hG₂ hRef).2
  rw [partitionLowerBound_apply, partitionLowerBound_apply,
    ← Finset.sum_fiberwise (Finset.univ : Finset Γ₁) σ
      (fun g₁ ↦ groupWeight w (G₁ g₁) * groupSubproblemVal S w q (G₁ g₁))]
  refine Finset.sum_le_sum fun g₂ _ ↦ ?_
  let fib := Finset.univ.filter (fun g₁ ↦ σ g₁ = g₂)
  rcases eq_or_ne (groupWeight w (G₂ g₂)) 0 with h0 | hPosNe
  · have hFiberW : ∑ g₁ ∈ fib, groupWeight w (G₁ g₁) = 0 := by
      rw [← hG₁.groupWeight_eq_sum_fiber hG₂ hSub w g₂, h0]
    have hEach0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun g₁ _ ↦ groupWeight_nonneg fun ω _ ↦ hw ω)).mp hFiberW
    rw [h0, zero_mul, Finset.sum_eq_zero fun g₁ hg₁ ↦ by rw [hEach0 g₁ hg₁, zero_mul]]
  · have hWNonneg : 0 ≤ groupWeight w (G₂ g₂) := groupWeight_nonneg fun ω _ ↦ hw ω
    have hFiberBound :
        (groupWeight w (G₂ g₂))⁻¹ *
            ∑ g₁ ∈ fib, groupWeight w (G₁ g₁) * groupSubproblemVal S w q (G₁ g₁) ≤
          groupSubproblemVal S w q (G₂ g₂) := by
      refine le_groupSubproblemVal hNe fun x hx ↦ ?_
      have hTerm : ∑ g₁ ∈ fib, groupWeight w (G₁ g₁) * groupSubproblemVal S w q (G₁ g₁) ≤
          groupWeight w (G₂ g₂) * groupRecourseObjective w q (G₂ g₂) x := by
        rw [hG₁.groupWeight_mul_groupRecourseObjective_eq_sum_fiber hG₂ hSub hw q g₂ x]
        exact Finset.sum_le_sum fun g₁ _ ↦ mul_le_mul_of_nonneg_left
          (groupSubproblemVal_le (bddBelow_groupRecourseObjective (G₁ g₁) hw hBdd) hx)
          (groupWeight_nonneg fun ω _ ↦ hw ω)
      calc (groupWeight w (G₂ g₂))⁻¹ *
              ∑ g₁ ∈ fib, groupWeight w (G₁ g₁) * groupSubproblemVal S w q (G₁ g₁)
          ≤ (groupWeight w (G₂ g₂))⁻¹ *
              (groupWeight w (G₂ g₂) * groupRecourseObjective w q (G₂ g₂) x) :=
            mul_le_mul_of_nonneg_left hTerm (inv_nonneg.mpr hWNonneg)
        _ = groupRecourseObjective w q (G₂ g₂) x := by
            rw [← mul_assoc, inv_mul_cancel₀ hPosNe, one_mul]
    calc ∑ g₁ ∈ fib, groupWeight w (G₁ g₁) * groupSubproblemVal S w q (G₁ g₁)
        = groupWeight w (G₂ g₂) * ((groupWeight w (G₂ g₂))⁻¹ *
            ∑ g₁ ∈ fib, groupWeight w (G₁ g₁) * groupSubproblemVal S w q (G₁ g₁)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hPosNe, one_mul]
      _ ≤ groupWeight w (G₂ g₂) * groupSubproblemVal S w q (G₂ g₂) :=
          mul_le_mul_of_nonneg_left hFiberBound hWNonneg

end GroupSubproblemsAndLowerBound

section UpperBoundAndSandwich

variable {Ω X Γ : Type*}

/-- Master-evaluation upper bound `sInf (Set.range (fun g ↦ recourseObjective w q (x g)))`. -/
noncomputable def sgbdUpperBound [Fintype Ω] (w : Ω → ℝ) (q : Ω → X → ℝ) (x : Γ → X) : ℝ :=
  sInf (Set.range (fun g : Γ ↦ recourseObjective w q (x g)))

lemma sgbdUpperBound_def [Fintype Ω] (w : Ω → ℝ) (q : Ω → X → ℝ) (x : Γ → X) :
    sgbdUpperBound w q x = sInf (Set.range (fun g : Γ ↦ recourseObjective w q (x g))) := rfl

@[simp, grind =] lemma sgbdUpperBound_apply [Fintype Ω] (w : Ω → ℝ) (q : Ω → X → ℝ)
    (x : Γ → X) :
    sgbdUpperBound w q x = sInf (Set.range (fun g : Γ ↦ recourseObjective w q (x g))) := rfl

/-- Over finite `Γ`, `sgbdUpperBound w q x ≤ recourseObjective w q (x g)` for every `g : Γ`. -/
theorem sgbdUpperBound_le [Fintype Ω] [Finite Γ] (w : Ω → ℝ) (q : Ω → X → ℝ) (x : Γ → X)
    (g : Γ) : sgbdUpperBound w q x ≤ recourseObjective w q (x g) :=
  csInf_le (Set.finite_range _).bddBelow ⟨g, rfl⟩

/-- On nonempty finite `Γ`, `sgbdUpperBound` coincides with `Finset.univ.inf'`. -/
theorem sgbdUpperBound_eq_inf' [Fintype Ω] [Fintype Γ] [Nonempty Γ] (w : Ω → ℝ) (q : Ω → X → ℝ)
    (x : Γ → X) :
    sgbdUpperBound w q x =
      Finset.univ.inf' Finset.univ_nonempty (fun g ↦ recourseObjective w q (x g)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨g, _, hg⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun g ↦ recourseObjective w q (x g))
    exact hg ▸ sgbdUpperBound_le w q x g
  · rw [sgbdUpperBound_apply]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    exact Finset.inf'_le (fun g' ↦ recourseObjective w q (x g')) (Finset.mem_univ g)

/-- On nonempty finite `Γ`, `sgbdUpperBound w q x` is attained by some candidate `x g`. -/
theorem exists_sgbdUpperBound_eq [Fintype Ω] [Finite Γ] [Nonempty Γ] (w : Ω → ℝ) (q : Ω → X → ℝ)
    (x : Γ → X) : ∃ g : Γ, sgbdUpperBound w q x = recourseObjective w q (x g) := by
  let _ := Fintype.ofFinite Γ
  obtain ⟨g, _, hg⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun g ↦ recourseObjective w q (x g))
  exact ⟨g, (sgbdUpperBound_eq_inf' w q x).trans hg⟩

/-- Any nonempty family of feasible group candidates upper-bounds `recourseOptVal S w q`. -/
theorem recourseOptVal_le_sgbdUpperBound [Fintype Ω] [Nonempty Γ]
    {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {x : Γ → X}
    (hx : ∀ g : Γ, x g ∈ S) (hBdd : BddBelow (recourseObjective w q '' S)) :
    recourseOptVal S w q ≤ sgbdUpperBound w q x := by
  rw [sgbdUpperBound_apply]
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨g, rfl⟩; exact recourseOptVal_le hBdd (hx g))

/-- **SGBD sandwich theorem**: for any scenario partition `G` and feasible candidates `x`,
`waitAndSeeVal S w q ≤ partitionLowerBound S w q G ≤ recourseOptVal S w q ≤ sgbdUpperBound w q x`.
-/
theorem sgbd_sandwich [Fintype Ω] [Fintype Γ]
    {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {G : Γ → Finset Ω} {x : Γ → X}
    (hNe : S.Nonempty) (hw : ∀ ω : Ω, 0 ≤ w ω) (hBdd : ∀ ω : Ω, BddBelow (q ω '' S))
    (hG : IsScenarioPartition G) (hx : ∀ g : Γ, x g ∈ S) :
    waitAndSeeVal S w q ≤ partitionLowerBound S w q G ∧
      partitionLowerBound S w q G ≤ recourseOptVal S w q ∧
      recourseOptVal S w q ≤ sgbdUpperBound w q x := by
  refine ⟨waitAndSeeVal_le_partitionLowerBound hNe hw hBdd hG,
    partitionLowerBound_le_recourseOptVal hNe hw hBdd hG, ?_⟩
  rcases isEmpty_or_nonempty Ω with hEmptyΩ | _
  · have hObj0 : ∀ y : X, recourseObjective w q y = 0 := fun y ↦ by
      rw [recourseObjective_apply, Finset.univ_eq_empty_iff.mpr hEmptyΩ, Finset.sum_empty]
    obtain ⟨y₀, hy₀⟩ := hNe
    have hRP0 : recourseOptVal S w q = 0 := (recourseOptVal_eq_of_isMinOn
      (isMinOn_iff.mpr fun y _ ↦ by rw [hObj0 y, hObj0 y₀]) hy₀).trans (hObj0 y₀)
    rcases isEmpty_or_nonempty Γ with _ | ⟨⟨g₀⟩⟩
    · rw [hRP0, sgbdUpperBound_apply, Set.range_eq_empty, Real.sInf_empty]
    · exact IsEmpty.elim hEmptyΩ (hG.nonempty_group g₀).choose
  · have hNeΓ : Nonempty Γ := hG.nonempty_index
    exact recourseOptVal_le_sgbdUpperBound hx (bddBelow_recourseObjective hw hBdd)

/-- If some candidate `x g₀` globally minimizes `recourseObjective w q` on `S`, then
`sgbdUpperBound w q x = recourseOptVal S w q`. -/
theorem sgbdUpperBound_eq_recourseOptVal_of_isMinOn [Fintype Ω]
    {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {x : Γ → X} {g₀ : Γ}
    (hx : ∀ g : Γ, x g ∈ S) (hMin : IsMinOn (recourseObjective w q) S (x g₀)) :
    sgbdUpperBound w q x = recourseOptVal S w q := by
  have hNeΓ : Nonempty Γ := ⟨g₀⟩
  have hBdd : BddBelow (recourseObjective w q '' S) :=
    ⟨recourseObjective w q (x g₀), by rintro _ ⟨y, hy, rfl⟩; exact hMin hy⟩
  have hRangeBdd : BddBelow (Set.range (fun g : Γ ↦ recourseObjective w q (x g))) :=
    ⟨recourseObjective w q (x g₀), by rintro _ ⟨g, rfl⟩; exact hMin (hx g)⟩
  rw [sgbdUpperBound_apply]
  exact le_antisymm
    ((csInf_le hRangeBdd ⟨g₀, rfl⟩).trans (recourseOptVal_eq_of_isMinOn hMin (hx g₀)).symm.le)
    (by rw [← sgbdUpperBound_apply]; exact recourseOptVal_le_sgbdUpperBound hx hBdd)

/-- **Zero-gap SGBD exactness**: if `sgbdUpperBound w q x = partitionLowerBound S w q G`, then both
equal `recourseOptVal S w q` and every attaining candidate minimizes `recourseObjective w q` on
`S`. -/
theorem sgbd_exact_of_eq [Fintype Ω] [Fintype Γ]
    {S : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ} {G : Γ → Finset Ω} {x : Γ → X}
    (hNe : S.Nonempty) (hw : ∀ ω : Ω, 0 ≤ w ω) (hBdd : ∀ ω : Ω, BddBelow (q ω '' S))
    (hG : IsScenarioPartition G) (hx : ∀ g : Γ, x g ∈ S)
    (hEq : sgbdUpperBound w q x = partitionLowerBound S w q G) :
    partitionLowerBound S w q G = recourseOptVal S w q ∧
      recourseOptVal S w q = sgbdUpperBound w q x ∧
      ∀ gStar : Γ, recourseObjective w q (x gStar) = sgbdUpperBound w q x →
        IsMinOn (recourseObjective w q) S (x gStar) := by
  have hSand := sgbd_sandwich hNe hw hBdd hG hx
  refine ⟨by linarith, by linarith, fun gStar hgStar ↦ isMinOn_iff.mpr fun y hy ↦ ?_⟩
  have hRPle := recourseOptVal_le (bddBelow_recourseObjective hw hBdd) hy; linarith

end UpperBoundAndSandwich

section WithFirstStageCost

variable {Ω X Γ : Type*}

private theorem image_twoStageObjective_eq_recourseObjective [Fintype Ω]
    (S : Set X) (c : X → ℝ) {w : Ω → ℝ} (hw : IsProbWeights w) (q : Ω → X → ℝ) :
    twoStageObjective c w q '' S = recourseObjective w (fun ω x ↦ c x + q ω x) '' S := by
  ext y; simp only [Set.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ (twoStageObjective_eq_recourseObjective c hw q x).symm⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ twoStageObjective_eq_recourseObjective c hw q x⟩⟩

/-- Under `IsProbWeights w`, the cost-inclusive partition lower bound underestimates
`sInf (twoStageObjective c w q '' S)`. -/
theorem partitionLowerBound_withCost_le_sInf_twoStageObjective [Fintype Ω] [Fintype Γ]
    {S : Set X} {c : X → ℝ} {w : Ω → ℝ} {q : Ω → X → ℝ} {G : Γ → Finset Ω}
    (hNe : S.Nonempty) (hw : IsProbWeights w)
    (hBdd : ∀ ω : Ω, BddBelow ((fun x ↦ c x + q ω x) '' S)) (hG : IsScenarioPartition G) :
    partitionLowerBound S w (fun ω x ↦ c x + q ω x) G ≤ sInf (twoStageObjective c w q '' S) := by
  rw [image_twoStageObjective_eq_recourseObjective S c hw q]
  exact partitionLowerBound_le_recourseOptVal hNe hw.nonneg hBdd hG

/-- Under `IsProbWeights w` and nonempty `Γ`, any feasible candidate family upper-bounds
`sInf (twoStageObjective c w q '' S)`. -/
theorem sInf_twoStageObjective_le_sgbdUpperBound_withCost [Fintype Ω] [Nonempty Γ]
    {S : Set X} {c : X → ℝ} {w : Ω → ℝ} {q : Ω → X → ℝ} {x : Γ → X}
    (hw : IsProbWeights w) (hBdd : BddBelow (twoStageObjective c w q '' S))
    (hx : ∀ g : Γ, x g ∈ S) :
    sInf (twoStageObjective c w q '' S) ≤ sgbdUpperBound w (fun ω y ↦ c y + q ω y) x := by
  rw [image_twoStageObjective_eq_recourseObjective S c hw q] at hBdd ⊢
  exact recourseOptVal_le_sgbdUpperBound hx hBdd

/-- Cost-inclusive SGBD sandwich theorem under probability weights `IsProbWeights w`. -/
theorem sgbd_withCost_sandwich [Fintype Ω] [Fintype Γ]
    {S : Set X} {c : X → ℝ} {w : Ω → ℝ} {q : Ω → X → ℝ} {G : Γ → Finset Ω} {x : Γ → X}
    (hNe : S.Nonempty) (hw : IsProbWeights w)
    (hBdd : ∀ ω : Ω, BddBelow ((fun y ↦ c y + q ω y) '' S))
    (hG : IsScenarioPartition G) (hx : ∀ g : Γ, x g ∈ S) :
    waitAndSeeWithCostVal S c w q ≤ partitionLowerBound S w (fun ω y ↦ c y + q ω y) G ∧
      partitionLowerBound S w (fun ω y ↦ c y + q ω y) G ≤ sInf (twoStageObjective c w q '' S) ∧
      sInf (twoStageObjective c w q '' S) ≤ sgbdUpperBound w (fun ω y ↦ c y + q ω y) x := by
  rw [image_twoStageObjective_eq_recourseObjective S c hw q]
  exact sgbd_sandwich hNe hw.nonneg hBdd hG hx

end WithFirstStageCost

end GroupSubproblemsAndBounds

/-! ### 3. Incremental centroid updates and consecutive block partitions -/

section IncrementalCentroidAndBlocks

section IncrementalCentroid

/-- Incremental centroid update rule `((z : ℝ) + 1)⁻¹ • ((z : ℝ) • r + t)`. -/
noncomputable def incrementalCentroid {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (z : ℕ) (r t : E) : E := ((z : ℝ) + 1)⁻¹ • ((z : ℝ) • r + t)

lemma incrementalCentroid_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (z : ℕ) (r t : E) : incrementalCentroid z r t = ((z : ℝ) + 1)⁻¹ • ((z : ℝ) • r + t) := rfl

@[simp, grind =] lemma incrementalCentroid_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (z : ℕ) (r t : E) : incrementalCentroid z r t = ((z : ℝ) + 1)⁻¹ • ((z : ℝ) • r + t) := rfl

/-- At `z = 0`, `incrementalCentroid 0 r t = t`. -/
@[grind =] theorem incrementalCentroid_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (r t : E) : incrementalCentroid 0 r t = t := by simp [incrementalCentroid_apply]

/-- Difference form `incrementalCentroid z r t = r + ((z : ℝ) + 1)⁻¹ • (t - r)`. -/
theorem incrementalCentroid_eq_add_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : ℕ) (r t : E) : incrementalCentroid z r t = r + ((z : ℝ) + 1)⁻¹ • (t - r) := by
  have hNe : (z : ℝ) + 1 ≠ 0 := by positivity
  rw [incrementalCentroid_apply]
  match_scalars
  · field_simp [hNe]; ring
  · field_simp [hNe]

/-- Exact equivalence between `incrementalCentroid` and `TauCeti.finiteMean` after `Fin.snoc`,
proved from `TauCeti.finiteMean_snoc`. -/
theorem incrementalCentroid_eq_finiteMean_snoc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (z : Fin n → E) (t : E) :
    incrementalCentroid n (TauCeti.finiteMean ℝ z) t = TauCeti.finiteMean ℝ (Fin.snoc z t) := by
  rw [incrementalCentroid_eq_add_smul_sub, TauCeti.finiteMean_snoc]

/-- Iterative centroid recursion starting from `0` computes `TauCeti.finiteMean` on prefixes. -/
theorem incrementalCentroid_rec_eq_finiteMean {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → E) (n : ℕ) :
    Nat.rec (0 : E) (fun k r ↦ incrementalCentroid k r (t k)) n =
      TauCeti.finiteMean ℝ (fun i : Fin n ↦ t i.val) := by
  induction n with
  | zero =>
    change (0 : E) = TauCeti.finiteMean ℝ (fun i : Fin 0 ↦ t i.val)
    rw [TauCeti.finiteMean_of_isEmpty]
  | succ k ih =>
    change incrementalCentroid k
        (Nat.rec (0 : E) (fun j r ↦ incrementalCentroid j r (t j)) k) (t k) =
      TauCeti.finiteMean ℝ (fun i : Fin (k + 1) ↦ t i.val)
    have hSnoc : Fin.snoc (fun i : Fin k ↦ t i.val) (t k) = fun i : Fin (k + 1) ↦ t i.val := by
      ext i; induction i using Fin.lastCases <;> simp
    rw [ih, incrementalCentroid_eq_finiteMean_snoc, hSnoc]

end IncrementalCentroid

section ConsecutiveBlocks

/-- Ceiling integer-division block count `(m + α - 1) / α` for consecutive blocks of size `≤ α`. -/
def blockCount (m α : ℕ) : ℕ := (m + α - 1) / α

lemma blockCount_def (m α : ℕ) : blockCount m α = (m + α - 1) / α := rfl

@[simp, grind =] lemma blockCount_apply (m α : ℕ) : blockCount m α = (m + α - 1) / α := rfl

/-- Zero items produce `0` blocks. -/
@[grind =] theorem blockCount_zero_left (α : ℕ) : blockCount 0 α = 0 := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp [blockCount_apply]
  · rw [blockCount_apply, zero_add]; exact Nat.div_eq_of_lt (by omega)

/-- Block size `0` produces `0` blocks by truncated natural division. -/
@[grind =] theorem blockCount_zero_right (m : ℕ) : blockCount m 0 = 0 := by simp [blockCount_apply]

private lemma blockCount_eq_succ_div {m α : ℕ} (hm : 0 < m) (hα : 0 < α) :
    blockCount m α = (m - 1) / α + 1 := by
  rw [blockCount_apply, show m + α - 1 = (m - 1) + α by omega, Nat.add_div_right _ hα]

/-- When `0 < m` and `0 < α`, `0 < blockCount m α`. -/
theorem blockCount_pos {m α : ℕ} (hm : 0 < m) (hα : 0 < α) : 0 < blockCount m α := by
  rw [blockCount_eq_succ_div hm hα]; exact Nat.succ_pos _

/-- Identification of `blockCount m α` with `Nat.ceil ((m : ℝ) / (α : ℝ))`. -/
theorem blockCount_eq_natCeil (m α : ℕ) : blockCount m α = ⌈(m : ℝ) / (α : ℝ)⌉₊ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [blockCount_zero_left]; simp
  · rcases Nat.eq_zero_or_pos α with rfl | hα
    · rw [blockCount_zero_right]; simp
    · rw [blockCount_eq_succ_div hm hα]
      have hαPos : (0 : ℝ) < α := Nat.cast_pos.mpr hα
      refine le_antisymm ?_ ?_
      · rw [Nat.succ_le_iff, Nat.lt_ceil, lt_div_iff₀ hαPos]
        have hLe : ((m - 1) / α) * α ≤ m - 1 := Nat.div_mul_le_self (m - 1) α
        exact_mod_cast (by omega : ((m - 1) / α) * α < m)
      · rw [Nat.ceil_le, div_le_iff₀ hαPos]
        have hMod := Nat.div_add_mod (m - 1) α
        have hModLt := Nat.mod_lt (m - 1) hα
        have hLt : m - 1 < ((m - 1) / α + 1) * α := by nlinarith
        exact_mod_cast (by omega : m ≤ ((m - 1) / α + 1) * α)

/-- Nested integer-division block-count identity:
`blockCount (blockCount m α) β = blockCount m (α * β)`. -/
theorem blockCount_blockCount (m α β : ℕ) :
    blockCount (blockCount m α) β = blockCount m (α * β) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [blockCount_zero_left, blockCount_zero_left, blockCount_zero_left]
  · rcases Nat.eq_zero_or_pos α with rfl | hα
    · rw [blockCount_zero_right, zero_mul, blockCount_zero_left, blockCount_zero_right]
    · rcases Nat.eq_zero_or_pos β with rfl | hβ
      · rw [blockCount_zero_right, mul_zero, blockCount_zero_right]
      · rw [blockCount_eq_succ_div (blockCount_pos hm hα) hβ, blockCount_eq_succ_div hm hα,
          blockCount_eq_succ_div hm (Nat.mul_pos hα hβ), Nat.add_sub_cancel,
          Nat.div_div_eq_div_mul]

/-- The `g`-th consecutive block `{i : Fin m | i.val / α = g.val}` of size at most `α`. -/
def consecBlock (m α : ℕ) (g : Fin (blockCount m α)) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m ↦ i.val / α = g.val)

lemma consecBlock_def (m α : ℕ) (g : Fin (blockCount m α)) :
    consecBlock m α g = Finset.univ.filter (fun i : Fin m ↦ i.val / α = g.val) := rfl

@[simp, grind =] lemma mem_consecBlock_iff {m α : ℕ} {g : Fin (blockCount m α)} {i : Fin m} :
    i ∈ consecBlock m α g ↔ i.val / α = g.val := by simp [consecBlock_def]

private lemma consecBlock_bounds {m α : ℕ} (g : Fin (blockCount m α)) :
    0 < m ∧ 0 < α ∧ g.val * α < m := by
  have hg : g.val < blockCount m α := g.isLt
  have hα : 0 < α := by
    by_contra h0; have hg0 : g.val < blockCount m 0 := (show α = 0 by omega) ▸ hg
    rw [blockCount_zero_right] at hg0; omega
  have hm : 0 < m := by
    by_contra h0; have hg0 : g.val < blockCount 0 α := (show m = 0 by omega) ▸ hg
    rw [blockCount_zero_left] at hg0; omega
  have hg' : g.val < (m - 1) / α + 1 := blockCount_eq_succ_div hm hα ▸ hg
  have hMul : g.val * α ≤ ((m - 1) / α) * α := Nat.mul_le_mul_right α (by omega)
  have hDiv : ((m - 1) / α) * α ≤ m - 1 := Nat.div_mul_le_self (m - 1) α
  exact ⟨hm, hα, by omega⟩

/-- For any `m : ℕ` and positive `α > 0`, `consecBlock m α` is a scenario partition of `Fin m`. -/
theorem isScenarioPartition_consecBlock (m : ℕ) {α : ℕ} (hα : 0 < α) :
    IsScenarioPartition (consecBlock m α) := by
  refine ⟨fun g ↦ ?_, fun g₁ g₂ hNe ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨_, _, hlt⟩ := consecBlock_bounds g
    exact ⟨⟨g.val * α, hlt⟩, mem_consecBlock_iff.mpr (Nat.mul_div_left g.val hα)⟩
  · dsimp only; rw [Finset.disjoint_left]
    intro i hi₁ hi₂; rw [mem_consecBlock_iff] at hi₁ hi₂; exact hNe (Fin.ext (hi₁.symm.trans hi₂))
  · have hDivLt : i.val / α < blockCount m α := by
      rw [blockCount_eq_succ_div (Fin.pos i) hα]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i.val ≤ m - 1))
    exact ⟨⟨i.val / α, hDivLt⟩, mem_consecBlock_iff.mpr rfl⟩

/-- Exact cardinality formula `(consecBlock m α g).card = min α (m - g.val * α)`. -/
theorem card_consecBlock_eq (m α : ℕ) (g : Fin (blockCount m α)) :
    (consecBlock m α g).card = min α (m - g.val * α) := by
  obtain ⟨_, hα, hlt⟩ := consecBlock_bounds g
  let b : ℕ := min α (m - g.val * α)
  let f : Fin b → Fin m := fun j ↦ ⟨g.val * α + j.val, by have hj := j.isLt; omega⟩
  have hfInj : Function.Injective f := fun _ _ hEq ↦
    Fin.ext (by have := congrArg Fin.val hEq; dsimp [f] at this; omega)
  have hImg : Finset.univ.image f = consecBlock m α g := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_consecBlock_iff]
    constructor
    · rintro ⟨j, rfl⟩
      have hj : j.val < α := lt_of_lt_of_le j.isLt (min_le_left _ _)
      dsimp [f]; rw [add_comm, Nat.add_mul_div_right _ _ hα, Nat.div_eq_of_lt hj, zero_add]
    · intro hi
      have hDivAdd : g.val * α + i.val % α = i.val := by
        calc g.val * α + i.val % α = α * (i.val / α) + i.val % α := by rw [hi, Nat.mul_comm]
          _ = i.val := Nat.div_add_mod i.val α
      exact ⟨⟨i.val % α, lt_min_iff.mpr ⟨Nat.mod_lt i.val hα, by omega⟩⟩, Fin.ext hDivAdd⟩
  rw [← hImg, Finset.card_image_of_injective _ hfInj, Finset.card_fin]

/-- Every consecutive block has cardinality at most `α`. -/
theorem card_consecBlock_le (m α : ℕ) (g : Fin (blockCount m α)) :
    (consecBlock m α g).card ≤ α := (card_consecBlock_eq m α g).symm ▸ min_le_left _ _

/-- Every non-terminal consecutive block (`g.val + 1 < blockCount m α`) has exact size `α`. -/
theorem card_consecBlock_eq_of_lt {m α : ℕ} {g : Fin (blockCount m α)}
    (hg : g.val + 1 < blockCount m α) : (consecBlock m α g).card = α := by
  obtain ⟨hm, hα, _⟩ := consecBlock_bounds g
  have hg' : g.val + 1 < (m - 1) / α + 1 := blockCount_eq_succ_div hm hα ▸ hg
  have hLe : (g.val + 1) * α ≤ ((m - 1) / α) * α := Nat.mul_le_mul_right α (by omega)
  have hDiv : ((m - 1) / α) * α ≤ m - 1 := Nat.div_mul_le_self (m - 1) α
  have hExp : (g.val + 1) * α = g.val * α + α := Nat.succ_mul g.val α
  rw [card_consecBlock_eq, min_eq_left (by omega)]

/-- The final consecutive block `⟨blockCount m α - 1, _⟩` has cardinality
`m - (blockCount m α - 1) * α`. -/
theorem card_consecBlock_last {m α : ℕ} (hm : 0 < m) (hα : 0 < α) :
    (consecBlock m α ⟨blockCount m α - 1, Nat.sub_lt (blockCount_pos hm hα) Nat.one_pos⟩).card =
      m - (blockCount m α - 1) * α := by
  have hMod := Nat.div_add_mod (m - 1) α; have hModLt := Nat.mod_lt (m - 1) hα
  have hMul : (blockCount m α - 1) * α = α * ((m - 1) / α) := by
    rw [blockCount_eq_succ_div hm hα, Nat.add_sub_cancel, Nat.mul_comm]
  exact (card_consecBlock_eq m α _).trans (min_eq_right (by rw [hMul]; omega))

/-- The final consecutive block has full size `α` if and only if `α ∣ m`. -/
theorem card_consecBlock_last_eq_iff_dvd {m α : ℕ} (hm : 0 < m) (hα : 0 < α) :
    (consecBlock m α ⟨blockCount m α - 1, Nat.sub_lt (blockCount_pos hm hα) Nat.one_pos⟩).card =
        α ↔ α ∣ m := by
  rw [card_consecBlock_last hm hα, blockCount_eq_succ_div hm hα, Nat.add_sub_cancel]
  have hDiv : ((m - 1) / α) * α ≤ m - 1 := Nat.div_mul_le_self (m - 1) α
  constructor
  · intro hEq; refine ⟨(m - 1) / α + 1, ?_⟩; rw [Nat.mul_comm α, Nat.add_mul, one_mul]; omega
  · rintro ⟨k, hk⟩
    have hkPos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
    have hMulK : α * k = α * (k - 1) + α := by
      calc α * k = α * (k - 1 + 1) := by rw [Nat.sub_add_cancel hkPos]
        _ = α * (k - 1) + α := Nat.mul_add_one α (k - 1)
    have hDivEq : (m - 1) / α = k - 1 := by
      rw [show m - 1 = (α - 1) + (k - 1) * α by rw [Nat.mul_comm]; omega,
        Nat.add_mul_div_right _ _ hα, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hDivEq, show (k - 1) * α = α * (k - 1) from Nat.mul_comm _ _]; omega

/-- Grouping consecutive `α`-blocks further by `β > 0` yields `consecBlock m (α * β)` refined by
`consecBlock m α`. -/
theorem refinesPartition_consecBlock_mul (m α : ℕ) {β : ℕ} (hβ : 0 < β) :
    RefinesPartition (consecBlock m α) (consecBlock m (α * β)) := by
  intro g₁
  obtain ⟨hm, hα, _⟩ := consecBlock_bounds g₁
  have hDivLt : g₁.val / β < blockCount m (α * β) := by
    rw [← blockCount_blockCount, blockCount_eq_succ_div (blockCount_pos hm hα) hβ]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : g₁.val ≤ blockCount m α - 1))
  refine ⟨⟨g₁.val / β, hDivLt⟩, fun i hi ↦ ?_⟩
  rw [mem_consecBlock_iff] at hi ⊢; rw [← Nat.div_div_eq_div_mul, hi]

end ConsecutiveBlocks

end IncrementalCentroidAndBlocks

/-! ### 4. Four-scenario witness of strict coarsening improvement -/

section Witnesses

private lemma sInf_Icc01_of_affine_nonneg {f : ℝ → ℝ} (a b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ x, f x = a + b * x) : sInf (f '' Set.Icc (0 : ℝ) 1) = a := by
  have hMin : IsMinOn f (Set.Icc (0 : ℝ) 1) 0 :=
    isMinOn_iff.mpr fun x hx ↦ by rw [hf, hf]; nlinarith [hx.1, hb]
  exact (sInf_eq_value_of_isMinOn hMin ⟨le_refl 0, by norm_num⟩).trans (by rw [hf]; norm_num)

private lemma sInf_Icc01_of_affine_nonpos {f : ℝ → ℝ} (a b : ℝ) (hb : b ≤ 0)
    (hf : ∀ x, f x = a + b * x) : sInf (f '' Set.Icc (0 : ℝ) 1) = a + b := by
  have hMin : IsMinOn f (Set.Icc (0 : ℝ) 1) 1 :=
    isMinOn_iff.mpr fun x hx ↦ by rw [hf, hf]; nlinarith [hx.2, hb]
  exact (sInf_eq_value_of_isMinOn hMin ⟨by norm_num, le_refl 1⟩).trans (by rw [hf]; norm_num)

private lemma groupWeight_unif4_pair {G : Finset (Fin 4)} {a b : Fin 4} (hab : a ≠ b)
    (hG : G = {a, b}) : groupWeight (uniformWeights (Fin 4)) G = 1 / 2 := by
  rw [hG, groupWeight_apply, Finset.sum_pair hab]; norm_num [uniformWeights_apply]

private lemma groupObj_unif4_pair {Q : Fin 4 → ℝ → ℝ} {G : Finset (Fin 4)} {a b : Fin 4}
    (hab : a ≠ b) (hG : G = {a, b}) (x : ℝ) :
    groupRecourseObjective (uniformWeights (Fin 4)) Q G x = (Q a x + Q b x) / 2 := by
  rw [groupRecourseObjective_apply, groupWeight_unif4_pair hab hG, hG, Finset.sum_pair hab]
  norm_num [uniformWeights_apply]; ring

/-- Concrete four-scenario uniform-weight witness on `S = Set.Icc (0 : ℝ) 1` demonstrating strict
separation along the SGBD coarsening chain
`waitAndSeeVal = 1 / 2 < partitionLowerBound fine = 1 < recourseOptVal = 3 / 2 = sgbdUpperBound`,
together with an alternative two-group pairing `alt` achieving `partitionLowerBound alt = 3 / 2`.
-/
theorem exists_sgbd_strict_coarsening_witness :
    let S : Set ℝ := Set.Icc (0 : ℝ) 1
    let w : Fin 4 → ℝ := uniformWeights (Fin 4)
    let Q : Fin 4 → ℝ → ℝ := fun ω x ↦
      if ω = 0 then 4 * x else if ω = 1 then 2 - 2 * x
      else if ω = 2 then 4 - 4 * x else 4 - 2 * x
    let fine : Fin 2 → Finset (Fin 4) := consecBlock 4 2 ∘ finCongr (by decide : 2 = blockCount 4 2)
    let alt : Fin 2 → Finset (Fin 4) := fun g ↦ if g = 0 then {0, 2} else {1, 3}
    let cand : Fin 2 → ℝ := fun g ↦ if g = 0 then 0 else 1
    IsProbWeights w ∧ IsScenarioPartition fine ∧ IsScenarioPartition alt ∧
      (∀ g : Fin 2, cand g ∈ S) ∧ waitAndSeeVal S w Q = 1 / 2 ∧
      partitionLowerBound S w Q fine = 1 ∧ recourseOptVal S w Q = 3 / 2 ∧
      sgbdUpperBound w Q cand = 3 / 2 ∧ partitionLowerBound S w Q alt = 3 / 2 ∧
      waitAndSeeVal S w Q < partitionLowerBound S w Q fine ∧
      partitionLowerBound S w Q fine < recourseOptVal S w Q := by
  intro S w Q fine alt cand
  have hw : IsProbWeights w := isProbWeights_uniformWeights (Fin 4)
  have hFine : IsScenarioPartition fine :=
    (isScenarioPartition_consecBlock 4 (by norm_num)).comp_equiv (finCongr (by decide))
  have hAlt : IsScenarioPartition alt := by
    refine ⟨fun g ↦ ?_, fun g₁ g₂ hNe ↦ ?_, fun ω ↦ ?_⟩
    · fin_cases g <;> simp [alt]
    · fin_cases g₁ <;> fin_cases g₂ <;> simp [alt] at hNe ⊢
    · fin_cases ω <;> [exact ⟨0, by simp [alt]⟩; exact ⟨1, by simp [alt]⟩;
        exact ⟨0, by simp [alt]⟩; exact ⟨1, by simp [alt]⟩]
  have hCand : ∀ g : Fin 2, cand g ∈ S := fun g ↦ by fin_cases g <;> simp [cand, S]
  have hQ0 : ∀ x, Q 0 x = 0 + 4 * x := fun _ ↦ by simp [Q]
  have hQ1 : ∀ x, Q 1 x = 2 + (-2) * x := fun _ ↦ by simp [Q]; ring
  have hQ2 : ∀ x, Q 2 x = 4 + (-4) * x := fun _ ↦ by simp [Q]; ring
  have hQ3 : ∀ x, Q 3 x = 4 + (-2) * x := fun _ ↦ by simp [Q]; ring
  have hWS : waitAndSeeVal S w Q = 1 / 2 := by
    rw [waitAndSeeVal_apply, Fin.sum_univ_four,
      sInf_Icc01_of_affine_nonneg 0 4 (by norm_num) hQ0,
      sInf_Icc01_of_affine_nonpos 2 (-2) (by norm_num) hQ1,
      sInf_Icc01_of_affine_nonpos 4 (-4) (by norm_num) hQ2,
      sInf_Icc01_of_affine_nonpos 4 (-2) (by norm_num) hQ3]
    norm_num [w, uniformWeights_apply]
  have hFine0 : fine 0 = {0, 1} := by decide
  have hFine1 : fine 1 = {2, 3} := by decide
  have hR_fine0 : ∀ x, groupRecourseObjective w Q (fine 0) x = 1 + 1 * x := fun x ↦ by
    rw [groupObj_unif4_pair (by decide) hFine0, hQ0, hQ1]; ring
  have hR_fine1 : ∀ x, groupRecourseObjective w Q (fine 1) x = 4 + (-3) * x := fun x ↦ by
    rw [groupObj_unif4_pair (by decide) hFine1, hQ2, hQ3]; ring
  have hLB_fine : partitionLowerBound S w Q fine = 1 := by
    rw [partitionLowerBound_apply, Fin.sum_univ_two, groupWeight_unif4_pair (by decide) hFine0,
      groupWeight_unif4_pair (by decide) hFine1, groupSubproblemVal_apply,
      groupSubproblemVal_apply, sInf_Icc01_of_affine_nonneg 1 1 (by norm_num) hR_fine0,
      sInf_Icc01_of_affine_nonpos 4 (-3) (by norm_num) hR_fine1]
    norm_num
  have hR_full : ∀ x, recourseObjective w Q x = 5 / 2 - x := fun x ↦ by
    rw [recourseObjective_apply, Fin.sum_univ_four, hQ0, hQ1, hQ2, hQ3]
    norm_num [w, uniformWeights_apply]; ring
  have hMinRP : IsMinOn (recourseObjective w Q) S 1 :=
    isMinOn_iff.mpr fun x hx ↦ by rw [hR_full, hR_full]; linarith [hx.2]
  have hRP : recourseOptVal S w Q = 3 / 2 :=
    (recourseOptVal_eq_of_isMinOn hMinRP ⟨by norm_num, le_refl 1⟩).trans (by rw [hR_full]; norm_num)
  have hUB : sgbdUpperBound w Q cand = 3 / 2 := by
    have hCandMin : IsMinOn (recourseObjective w Q) S (cand 1) := by simpa [cand] using hMinRP
    rw [sgbdUpperBound_eq_recourseOptVal_of_isMinOn hCand hCandMin, hRP]
  have hAlt0 : alt 0 = {0, 2} := by simp [alt]
  have hAlt1 : alt 1 = {1, 3} := by simp [alt]
  have hR_alt0 : ∀ x, groupRecourseObjective w Q (alt 0) x = 2 + 0 * x := fun x ↦ by
    rw [groupObj_unif4_pair (by decide) hAlt0, hQ0, hQ2]; ring
  have hR_alt1 : ∀ x, groupRecourseObjective w Q (alt 1) x = 3 + (-2) * x := fun x ↦ by
    rw [groupObj_unif4_pair (by decide) hAlt1, hQ1, hQ3]; ring
  have hLB_alt : partitionLowerBound S w Q alt = 3 / 2 := by
    rw [partitionLowerBound_apply, Fin.sum_univ_two, groupWeight_unif4_pair (by decide) hAlt0,
      groupWeight_unif4_pair (by decide) hAlt1, groupSubproblemVal_apply, groupSubproblemVal_apply,
      sInf_Icc01_of_affine_nonneg 2 0 le_rfl hR_alt0,
      sInf_Icc01_of_affine_nonpos 3 (-2) (by norm_num) hR_alt1]
    norm_num
  exact ⟨hw, hFine, hAlt, hCand, hWS, hLB_fine, hRP, hUB, hLB_alt, by linarith, by linarith⟩

end Witnesses

end Optimization
