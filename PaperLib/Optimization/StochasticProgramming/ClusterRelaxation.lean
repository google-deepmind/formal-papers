module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.StochasticProgramming.ScenarioGrouping

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scenario-Cluster Decomposition, Conditional Scenario Weights, and Two-Stage Bounds

Domain-agnostic optimization infrastructure for scenario-cluster decomposition of two-stage
stochastic programs over `ℝ`, built on `Optimization.IsProbWeights`
(`PaperLib.Optimization.StochasticProgramming.Basic`), `Optimization.IsScenarioPartition`,
`Optimization.groupWeight`, `Optimization.blockCount`, and `Optimization.consecBlock`
(`PaperLib.Optimization.StochasticProgramming.ScenarioGrouping`):

1. **Cluster disjoint covers and two-step clustering**: `IsScenarioDisjointCover` (allowing empty
   clusters, with bridges from `Optimization.IsScenarioPartition`), canonical fiber covers
   (`fiberClusters`), disjoint-cover bridges for `Optimization.singletonPartition` and
   `Optimization.trivialPartition` (`isScenarioDisjointCover_singletonPartition`,
   `isScenarioDisjointCover_trivialPartition`), refinement compatibility (`IsScenarioRefinement`,
   `isScenarioRefinement_singletonPartition`), bounded-cardinality block chunking via
   `Optimization.consecBlock`, and two-step invariant-plus-bounded-cardinality clustering.
2. **Cluster and conditional scenario weights**: `clusterWeight` (`clusterWeight_eq_groupWeight`)
   and `condScenarioWeight`, simplex conservation (`isProbWeights_clusterWeight`), strict positivity
   on positive-weight nonempty clusters, and the unconditional two-level expectation tower identity
   under nonnegative weights.
3. **Scenario-cluster nonanticipativity relaxation lower bounds**: global two-stage objective and
   feasibility (`twoStageRecourseObj`, `TwoStageFeasible`, `twoStageFeasibleSet`), cluster
   subproblem objective and feasibility (`clusterObj`, `ClusterFeasible`, `clusterFeasibleSet`),
   pointwise and infimal cluster lower bounds, subset-restricted nonnegative first-stage cost
   domination, partition-refinement monotonicity, Wait-and-See singleton refinement dominance, and
   best-of-two lower-bound gap tightening.
4. **Fixed-first-stage scenario separability and optimality gap**: scenario-by-scenario decoupling
   of second-stage recourse for fixed first-stage decisions, exact infimal recourse decomposition,
   feasible upper bounding, support-pruned first-stage cost equality, and $\varepsilon$-optimality
   certification bridged to `Optimization.relativeOptimalityGap`.
5. **Non-vacuity and sharpness witnesses**: positive/negative disjoint-cover and probability-weight
   witnesses, a two-scenario (`Bool`) binary witness with Wait-and-See bound `0 < 1 / 2` global
   optimum, and a two-scenario, two-item (`Fin 2`) negative-omitted-cost counterexample
   (`activeSet c = {c}`, `cost i θ = -θ i`) where `-1 = clusterLB > -2 = optVal`.

## Main declarations

- **Disjoint covers & clustering**: `IsScenarioDisjointCover`,
  `IsScenarioPartition.isScenarioDisjointCover`, `fiberClusters`,
  `isScenarioDisjointCover_singletonPartition`, `isScenarioDisjointCover_trivialPartition`,
  `IsScenarioRefinement`, `isScenarioRefinement_singletonPartition`,
  `exists_bounded_card_chunk_partition`, `exists_twoStep_bounded_scenario_partition`.
- **Cluster & conditional weights**: `clusterWeight`, `clusterWeight_eq_groupWeight`,
  `condScenarioWeight`, `sum_clusterWeight_eq_one`, `isProbWeights_clusterWeight`,
  `sum_condScenarioWeight_eq_one`, `clusterWeight_mul_condScenarioWeight`,
  `sum_clusterWeight_mul_condScenarioWeight`.
- **Two-stage & cluster lower bounds**: `twoStageRecourseObj`, `TwoStageFeasible`,
  `twoStageFeasibleSet`, `ClusterFeasible`, `clusterFeasibleSet`, `clusterObj`,
  `scenarioCluster_weighted_lb_le_twoStageRecourseObj`,
  `scenarioCluster_sInf_lb_le_twoStageRecourse_sInf`, `sum_clusterWeight_mul_subsum_le`,
  `scenarioCluster_sInf_lb_le_twoStageRecourse_sInf_of_subsetCost`,
  `scenarioCluster_sInf_refinement_le`, `waitAndSee_sInf_le_scenarioCluster_sInf`,
  `bestOfTwo_lowerBound_le_twoStageRecourse_sInf`, `relativeOptimalityGap_bestOfTwo_le`.
- **Fixed-first-stage separability & gap**:
  `isMinOn_twoStageRecourseObj_fixed_of_forall_isMinOn`,
  `twoStageRecourseObj_fixed_lb_of_forall_lb`, `twoStageRecourse_sInf_fixed_eq`,
  `twoStageRecourse_sInf_le_of_feasible`, `twoStageRecourseObj_eq_of_sum_subset`,
  `relativeOptimalityGap_twoStage_le`, `eps_optimal_twoStage_of_cluster_lb`.
- **Witnesses**: `exists_nontrivial_isProbWeights_and_disjointCover`,
  `exists_binary_twoStage_waitAndSee_strict_gap`,
  `exists_negative_inactive_cost_clusterLB_gt_optVal`.

## References

* Laureano F. Escudero, M. Araceli Garín, Aitziber Unzueta, *A methodology for the cross-dock
  door platforms design under uncertainty*, arXiv:2403.03686 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Optimization

open PaperLib.Optimization (weightedRecourse weightedRecourse_apply
  eps_optimal_of_relativeOptimalityGap_le)

/-! ### 1. Scenario probability weights and cluster disjoint covers -/

section ScenarioWeightsAndPartitions

section ScenarioDisjointCoverDef
variable {Ω C : Type*}

/-- Disjoint cover of `Ω` into pairwise-disjoint finite clusters `clusters : C → Finset Ω`
covering every scenario `ω : Ω` (allowing empty clusters). -/
def IsScenarioDisjointCover (clusters : C → Finset Ω) : Prop :=
  Pairwise (fun c₁ c₂ ↦ Disjoint (clusters c₁) (clusters c₂)) ∧ ∀ ω : Ω, ∃ c : C, ω ∈ clusters c

lemma isScenarioDisjointCover_def (clusters : C → Finset Ω) :
    IsScenarioDisjointCover clusters =
      (Pairwise (fun c₁ c₂ ↦ Disjoint (clusters c₁) (clusters c₂)) ∧
        ∀ ω : Ω, ∃ c : C, ω ∈ clusters c) := rfl

@[simp, grind =] lemma isScenarioDisjointCover_iff {clusters : C → Finset Ω} :
    IsScenarioDisjointCover clusters ↔
      Pairwise (fun c₁ c₂ ↦ Disjoint (clusters c₁) (clusters c₂)) ∧
        ∀ ω : Ω, ∃ c : C, ω ∈ clusters c := Iff.rfl

/-- Any nonempty-group scenario partition `IsScenarioPartition` is in particular a scenario
disjoint cover `IsScenarioDisjointCover`. -/
theorem IsScenarioPartition.isScenarioDisjointCover {clusters : C → Finset Ω}
    (hPart : IsScenarioPartition clusters) : IsScenarioDisjointCover clusters :=
  ⟨hPart.2.1, hPart.2.2⟩

/-- A scenario disjoint cover whose clusters are all nonempty is an `IsScenarioPartition`. -/
theorem isScenarioDisjointCover_iff_isScenarioPartition {clusters : C → Finset Ω}
    (hNe : ∀ c : C, (clusters c).Nonempty) :
    IsScenarioDisjointCover clusters ↔ IsScenarioPartition clusters :=
  ⟨fun h ↦ ⟨hNe, h.1, h.2⟩, fun h ↦ h.isScenarioDisjointCover⟩

/-- Distinct clusters of a scenario disjoint cover are disjoint. -/
theorem IsScenarioDisjointCover.disjoint {clusters : C → Finset Ω}
    (hPart : IsScenarioDisjointCover clusters) {c₁ c₂ : C} (hne : c₁ ≠ c₂) :
    Disjoint (clusters c₁) (clusters c₂) :=
  hPart.1 hne

/-- Every scenario belongs to at least one cluster of a scenario disjoint cover. -/
theorem IsScenarioDisjointCover.exists_mem {clusters : C → Finset Ω}
    (hPart : IsScenarioDisjointCover clusters) (ω : Ω) : ∃ c : C, ω ∈ clusters c :=
  hPart.2 ω

/-- Two clusters containing the same scenario in a scenario disjoint cover must coincide. -/
theorem IsScenarioDisjointCover.eq_of_mem {clusters : C → Finset Ω}
    (hPart : IsScenarioDisjointCover clusters) {c₁ c₂ : C} {ω : Ω}
    (h₁ : ω ∈ clusters c₁) (h₂ : ω ∈ clusters c₂) : c₁ = c₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hPart.disjoint hne) h₁ h₂

/-- Every scenario belongs to a unique cluster of a scenario disjoint cover. -/
theorem IsScenarioDisjointCover.existsUnique_mem {clusters : C → Finset Ω}
    (hPart : IsScenarioDisjointCover clusters) (ω : Ω) : ∃! c : C, ω ∈ clusters c := by
  rcases hPart.exists_mem ω with ⟨c, hc⟩
  exact ⟨c, hc, fun c' hc' ↦ hPart.eq_of_mem hc' hc⟩

/-- The disjoint union of all clusters in a finite scenario disjoint cover recovers `Finset.univ`.
-/
theorem IsScenarioDisjointCover.biUnion_univ_eq_univ [Fintype Ω] [Fintype C] [DecidableEq Ω]
    {clusters : C → Finset Ω} (hPart : IsScenarioDisjointCover clusters) :
    Finset.univ.biUnion clusters = Finset.univ := by
  ext ω
  simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true] using hPart.exists_mem ω

/-- Summing a function over each cluster and then over all clusters recovers the global sum over
`Ω`. -/
theorem IsScenarioDisjointCover.sum_clusters_eq_sum_univ [Fintype Ω] [Fintype C]
    {M : Type*} [AddCommMonoid M] {clusters : C → Finset Ω}
    (hPart : IsScenarioDisjointCover clusters) (g : Ω → M) :
    ∑ c : C, ∑ ω ∈ clusters c, g ω = ∑ ω : Ω, g ω := by
  classical
  rw [← Finset.sum_biUnion (fun c₁ _ c₂ _ hne ↦ hPart.disjoint hne),
    hPart.biUnion_univ_eq_univ]

/-- The cardinalities of all clusters in a finite scenario disjoint cover sum to `Fintype.card Ω`.
-/
theorem IsScenarioDisjointCover.sum_card_clusters_eq_card [Fintype Ω] [Fintype C]
    {clusters : C → Finset Ω} (hPart : IsScenarioDisjointCover clusters) :
    ∑ c : C, (clusters c).card = Fintype.card Ω := by
  simp only [Finset.card_eq_sum_ones]
  rw [hPart.sum_clusters_eq_sum_univ, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

end ScenarioDisjointCoverDef

section CanonicalPartitions

/-- Fiber cluster `{ω : Ω | π ω = c}` induced by a cluster-assignment map `π : Ω → C`, using
classical decidability so no `[DecidableEq C]` instance is required. -/
noncomputable def fiberClusters {Ω C : Type*} [Fintype Ω] (π : Ω → C) (c : C) : Finset Ω :=
  @Finset.filter Ω (fun ω ↦ π ω = c) (Classical.decPred _) Finset.univ

lemma fiberClusters_def {Ω C : Type*} [Fintype Ω] (π : Ω → C) (c : C) :
    fiberClusters π c =
      @Finset.filter Ω (fun ω ↦ π ω = c) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_fiberClusters_iff {Ω C : Type*} [Fintype Ω] (π : Ω → C) (c : C)
    (ω : Ω) : ω ∈ fiberClusters π c ↔ π ω = c := by
  simp [fiberClusters_def]

/-- The fibers of any map `π : Ω → C` form a valid scenario disjoint cover of `Ω`. -/
theorem isScenarioDisjointCover_fiberClusters {Ω C : Type*} [Fintype Ω] (π : Ω → C) :
    IsScenarioDisjointCover (fiberClusters π) := by
  refine ⟨fun c₁ c₂ hne ↦ Finset.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_, fun ω ↦ ⟨π ω, ?_⟩⟩
  · exact hne (((mem_fiberClusters_iff π c₁ ω).mp h₁).symm.trans
      ((mem_fiberClusters_iff π c₂ ω).mp h₂))
  · exact (mem_fiberClusters_iff π (π ω) ω).mpr rfl

/-- Singleton scenario partition `Optimization.singletonPartition Ω` induces a scenario disjoint
cover of any scenario space `Ω`. -/
theorem isScenarioDisjointCover_singletonPartition (Ω : Type*) :
    IsScenarioDisjointCover (singletonPartition Ω) :=
  (isScenarioPartition_singletonPartition Ω).isScenarioDisjointCover

/-- Trivial single-cluster scenario partition `Optimization.trivialPartition Ω` (`Fin 1 → Finset Ω`)
induces a scenario disjoint cover of any finite scenario space `Ω` (including empty `Ω`). -/
theorem isScenarioDisjointCover_trivialPartition (Ω : Type*) [Fintype Ω] :
    IsScenarioDisjointCover (trivialPartition Ω) :=
  ⟨fun g₁ g₂ hne ↦ (hne (Subsingleton.elim g₁ g₂)).elim, fun ω ↦ ⟨0, Finset.mem_univ ω⟩⟩

end CanonicalPartitions

section ScenarioRefinement
variable {Ω C₁ C₂ : Type*}

/-- Refinement predicate between two scenario disjoint covers `clusters₁ : C₁ → Finset Ω` and
`clusters₂ : C₂ → Finset Ω` via a cluster mapping `refMap : C₁ → C₂`: every fine cluster
`clusters₁ c₁` is contained in `clusters₂ (refMap c₁)`. -/
def IsScenarioRefinement (clusters₁ : C₁ → Finset Ω) (clusters₂ : C₂ → Finset Ω)
    (refMap : C₁ → C₂) : Prop :=
  ∀ c₁ : C₁, clusters₁ c₁ ⊆ clusters₂ (refMap c₁)

lemma isScenarioRefinement_def (clusters₁ : C₁ → Finset Ω) (clusters₂ : C₂ → Finset Ω)
    (refMap : C₁ → C₂) :
    IsScenarioRefinement clusters₁ clusters₂ refMap =
      (∀ c₁ : C₁, clusters₁ c₁ ⊆ clusters₂ (refMap c₁)) := rfl

@[simp, grind =] lemma isScenarioRefinement_iff {clusters₁ : C₁ → Finset Ω}
    {clusters₂ : C₂ → Finset Ω} {refMap : C₁ → C₂} :
    IsScenarioRefinement clusters₁ clusters₂ refMap ↔
      ∀ c₁ : C₁, clusters₁ c₁ ⊆ clusters₂ (refMap c₁) := Iff.rfl

/-- Under a scenario refinement `refMap : C₁ → C₂`, summing over the fine clusters mapped to `c₂`
reconstructs the sum over the coarse cluster `clusters₂ c₂`. -/
theorem IsScenarioRefinement.sum_fiberClusters_clusters [Fintype C₁]
    {M : Type*} [AddCommMonoid M]
    {clusters₁ : C₁ → Finset Ω} {clusters₂ : C₂ → Finset Ω} {refMap : C₁ → C₂}
    (hPart₁ : IsScenarioDisjointCover clusters₁) (hPart₂ : IsScenarioDisjointCover clusters₂)
    (hRef : IsScenarioRefinement clusters₁ clusters₂ refMap)
    (c₂ : C₂) (g : Ω → M) :
    ∑ c₁ ∈ fiberClusters refMap c₂, ∑ ω ∈ clusters₁ c₁, g ω = ∑ ω ∈ clusters₂ c₂, g ω := by
  classical
  have hBi : (fiberClusters refMap c₂).biUnion clusters₁ = clusters₂ c₂ := by
    ext ω
    simp only [Finset.mem_biUnion, mem_fiberClusters_iff]
    constructor
    · rintro ⟨c₁, hEq, hω⟩
      exact hEq ▸ hRef c₁ hω
    · intro hω
      obtain ⟨c₁, hc₁⟩ := hPart₁.exists_mem ω
      exact ⟨c₁, hPart₂.eq_of_mem (hRef c₁ hc₁) hω, hc₁⟩
  rw [← hBi, Finset.sum_biUnion fun c₁ _ c₁' _ hne ↦ hPart₁.disjoint hne]

/-- Singleton partition `singletonPartition Ω` refines any family `clusters : C₂ → Finset Ω`
whenever `clusterOf ω` selects a cluster containing `ω` for every `ω : Ω`. -/
theorem isScenarioRefinement_singletonPartition {clusters : C₂ → Finset Ω} {clusterOf : Ω → C₂}
    (hMem : ∀ ω : Ω, ω ∈ clusters (clusterOf ω)) :
    IsScenarioRefinement (singletonPartition Ω) clusters clusterOf := by
  rw [isScenarioRefinement_iff]
  exact fun ω ↦ Finset.singleton_subset_iff.mpr (hMem ω)

end ScenarioRefinement

section BoundedCardinalityClustering

/-- Bounded-cardinality block chunking of an arbitrary finite set `S : Finset Ω`: for any chunk
capacity `κ ≥ 1`, `S` admits a pairwise-disjoint covering by `m` nonempty blocks of cardinality
at most `κ`, such that all blocks before the last have exact cardinality `κ` and the last block has
cardinality strictly less than `κ` if and only if `¬ κ ∣ S.card`. -/
theorem exists_bounded_card_chunk_partition {Ω : Type*} (S : Finset Ω) {κ : ℕ} (hκ : 1 ≤ κ) :
    ∃ (m : ℕ) (blocks : Fin m → Finset Ω),
      Pairwise (fun i j ↦ Disjoint (blocks i) (blocks j)) ∧
      (∀ i : Fin m, (blocks i).Nonempty ∧ (blocks i).card ≤ κ) ∧
      (∀ ω : Ω, ω ∈ S ↔ ∃ i : Fin m, ω ∈ blocks i) ∧
      (∀ i : Fin m, i.val + 1 < m → (blocks i).card = κ) ∧
      (∀ hm : 0 < m,
        (blocks ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).card < κ ↔ ¬ κ ∣ S.card) := by
  classical
  let e : {ω // ω ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let m : ℕ := blockCount S.card κ
  let toΩ : Fin S.card ↪ Ω :=
    ⟨fun k ↦ (e.symm k).val, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
  let blocks : Fin m → Finset Ω := fun i ↦ (consecBlock S.card κ i).map toΩ
  have hPart := isScenarioPartition_consecBlock S.card hκ
  refine ⟨m, blocks, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨k₂, hk₂, hEq⟩ := Finset.mem_map.mp h₂
    exact Finset.disjoint_left.mp (hPart.disjoint hij) hk₁ (toΩ.injective hEq ▸ hk₂)
  · intro i
    obtain ⟨k, hk⟩ := hPart.nonempty_group i
    exact ⟨⟨toΩ k, Finset.mem_map_of_mem _ hk⟩,
      (Finset.card_map _).trans_le (card_consecBlock_le S.card κ i)⟩
  · intro ω
    constructor
    · intro hω
      obtain ⟨i, hi⟩ := hPart.exists_mem (e ⟨ω, hω⟩)
      refine ⟨i, Finset.mem_map.mpr ⟨e ⟨ω, hω⟩, hi, ?_⟩⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨ω, hω⟩)
    · rintro ⟨i, hi⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
      exact (e.symm k).property
  · intro i hi
    exact (Finset.card_map _).trans (card_consecBlock_eq_of_lt hi)
  · intro hm
    have hS : 0 < S.card := by
      by_contra h0
      have hC0 : S.card = 0 := Nat.eq_zero_of_not_pos h0
      have hm0 : m = 0 := by dsimp only [m]; rw [hC0, blockCount_zero_left κ]
      omega
    have hSub : Nat.sub_lt (blockCount_pos hS hκ) Nat.one_pos = Nat.sub_lt hm Nat.one_pos := rfl
    have hLe : (blocks ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).card ≤ κ :=
      (Finset.card_map _).trans_le (card_consecBlock_le S.card κ _)
    have hIffDvd : (blocks ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).card = κ ↔ κ ∣ S.card := by
      rw [Finset.card_map]
      exact card_consecBlock_last_eq_iff_dvd hS hκ
    rw [lt_iff_le_and_ne, and_iff_right hLe, ne_eq, hIffDvd]

/-- Two-step bounded-cardinality scenario clustering: given a scenario invariant `inv : Ω → α`
and chunk capacity `κ ≥ 1`, every finite scenario space `Ω` admits a finite disjoint cover into
nonempty clusters of size at most `κ` on each of which `inv` is constant. -/
theorem exists_twoStep_bounded_scenario_partition {Ω α : Type*} [Finite Ω] (inv : Ω → α)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    ∃ (m : ℕ) (clusters : Fin m → Finset Ω),
      IsScenarioDisjointCover clusters ∧
      (∀ c : Fin m, (clusters c).Nonempty ∧ (clusters c).card ≤ κ) ∧
      (∀ c : Fin m, ∀ ω₁ ∈ clusters c, ∀ ω₂ ∈ clusters c, inv ω₁ = inv ω₂) := by
  let _ := Fintype.ofFinite Ω
  classical
  let invSet : Finset α := Finset.univ.image inv
  have hChunk : ∀ a : invSet, ∃ (k : ℕ) (blk : Fin k → Finset Ω),
      Pairwise (fun i j ↦ Disjoint (blk i) (blk j)) ∧
      (∀ i : Fin k, (blk i).Nonempty ∧ (blk i).card ≤ κ) ∧
      (∀ ω : Ω, ω ∈ fiberClusters inv a.val ↔ ∃ i : Fin k, ω ∈ blk i) := by
    intro a
    obtain ⟨k, blk, hd, hne, hcov, _, _⟩ :=
      exists_bounded_card_chunk_partition (fiberClusters inv a.val) hκ
    exact ⟨k, blk, hd, hne, hcov⟩
  let kOf : invSet → ℕ := fun a ↦ (hChunk a).choose
  let blkOf : ∀ a : invSet, Fin (kOf a) → Finset Ω := fun a ↦ (hChunk a).choose_spec.choose
  have hBlkSpec : ∀ a : invSet,
      Pairwise (fun i j ↦ Disjoint (blkOf a i) (blkOf a j)) ∧
      (∀ i : Fin (kOf a), (blkOf a i).Nonempty ∧ (blkOf a i).card ≤ κ) ∧
      (∀ ω : Ω, ω ∈ fiberClusters inv a.val ↔ ∃ i : Fin (kOf a), ω ∈ blkOf a i) :=
    fun a ↦ (hChunk a).choose_spec.choose_spec
  let idxType := Σ a : invSet, Fin (kOf a)
  let m : ℕ := Fintype.card idxType
  let e : idxType ≃ Fin m := Fintype.equivFin idxType
  let clusters : Fin m → Finset Ω := fun c ↦ blkOf (e.symm c).1 (e.symm c).2
  have hMemFiber : ∀ (a : invSet) (i : Fin (kOf a)) (ω : Ω),
      ω ∈ blkOf a i → inv ω = a.val :=
    fun a i ω hω ↦ (mem_fiberClusters_iff inv a.val ω).mp (((hBlkSpec a).2.2 ω).mpr ⟨i, hω⟩)
  refine ⟨m, clusters, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro c₁ c₂ hne
    rcases hp₁ : e.symm c₁ with ⟨a₁, i₁⟩
    rcases hp₂ : e.symm c₂ with ⟨a₂, i₂⟩
    dsimp only [clusters]
    rw [hp₁, hp₂]
    by_cases ha : a₁ = a₂
    · subst ha
      have hi : i₁ ≠ i₂ := fun heq ↦ by subst heq; exact hne (e.symm.injective (hp₁.trans hp₂.symm))
      exact (hBlkSpec a₁).1 hi
    · exact Finset.disjoint_left.mpr fun ω hω₁ hω₂ ↦
        ha (Subtype.ext ((hMemFiber a₁ i₁ ω hω₁).symm.trans (hMemFiber a₂ i₂ ω hω₂)))
  · intro ω
    let a : invSet := ⟨inv ω, Finset.mem_image_of_mem inv (Finset.mem_univ ω)⟩
    obtain ⟨i, hi⟩ := ((hBlkSpec a).2.2 ω).mp ((mem_fiberClusters_iff inv (inv ω) ω).mpr rfl)
    refine ⟨e ⟨a, i⟩, ?_⟩
    dsimp only [clusters]
    rw [Equiv.symm_apply_apply]
    exact hi
  · exact fun c ↦ (hBlkSpec (e.symm c).1).2.1 (e.symm c).2
  · intro c ω₁ hω₁ ω₂ hω₂
    exact (hMemFiber _ _ ω₁ hω₁).trans (hMemFiber _ _ ω₂ hω₂).symm

end BoundedCardinalityClustering

end ScenarioWeightsAndPartitions

/-! ### 2. Cluster weights and conditional scenario weights -/

section ClusterAndConditionalWeights
variable {Ω C : Type*}

/-- Total probability weight `∑ ω ∈ clusters c, w ω` assigned to scenario cluster `c`. -/
def clusterWeight (w : Ω → ℝ) (clusters : C → Finset Ω) (c : C) : ℝ :=
  ∑ ω ∈ clusters c, w ω

lemma clusterWeight_def (w : Ω → ℝ) (clusters : C → Finset Ω) (c : C) :
    clusterWeight w clusters c = ∑ ω ∈ clusters c, w ω := rfl

@[simp, grind =] lemma clusterWeight_apply (w : Ω → ℝ) (clusters : C → Finset Ω) (c : C) :
    clusterWeight w clusters c = ∑ ω ∈ clusters c, w ω := rfl

/-- `clusterWeight` coincides with `Optimization.groupWeight` on `clusters c`. -/
theorem clusterWeight_eq_groupWeight (w : Ω → ℝ) (clusters : C → Finset Ω) (c : C) :
    clusterWeight w clusters c = groupWeight w (clusters c) := rfl

/-- Nonnegative scenario weights produce nonnegative cluster weights. -/
theorem clusterWeight_nonneg {w : Ω → ℝ} {clusters : C → Finset Ω} (c : C)
    (hw : ∀ ω ∈ clusters c, 0 ≤ w ω) :
    0 ≤ clusterWeight w clusters c :=
  Finset.sum_nonneg hw

/-- Under a scenario disjoint cover, the cluster weights sum to the total scenario weight. -/
theorem sum_clusterWeight_eq_sum [Fintype Ω] [Fintype C] (w : Ω → ℝ)
    {clusters : C → Finset Ω} (hPart : IsScenarioDisjointCover clusters) :
    ∑ c : C, clusterWeight w clusters c = ∑ ω : Ω, w ω := by
  simpa only [clusterWeight_apply] using hPart.sum_clusters_eq_sum_univ w

/-- Under `IsProbWeights w` and `IsScenarioDisjointCover clusters`, cluster weights sum to `1`. -/
theorem sum_clusterWeight_eq_one [Fintype Ω] [Fintype C] {w : Ω → ℝ}
    {clusters : C → Finset Ω} (hw : IsProbWeights w) (hPart : IsScenarioDisjointCover clusters) :
    ∑ c : C, clusterWeight w clusters c = 1 := by
  rw [sum_clusterWeight_eq_sum w hPart, hw.sum_eq_one]

/-- Induced cluster weights `c ↦ clusterWeight w clusters c` form valid `IsProbWeights` on `C`. -/
theorem isProbWeights_clusterWeight [Fintype Ω] [Fintype C] {w : Ω → ℝ}
    {clusters : C → Finset Ω} (hw : IsProbWeights w) (hPart : IsScenarioDisjointCover clusters) :
    IsProbWeights (clusterWeight w clusters) :=
  ⟨fun c ↦ clusterWeight_nonneg c fun ω _ ↦ hw.nonneg ω, sum_clusterWeight_eq_one hw hPart⟩

/-- Any nonempty cluster whose scenario weights are strictly positive has strictly positive cluster
weight. -/
theorem clusterWeight_pos_of_pos {w : Ω → ℝ} {clusters : C → Finset Ω} {c : C}
    (hne : (clusters c).Nonempty) (hw : ∀ ω ∈ clusters c, 0 < w ω) :
    0 < clusterWeight w clusters c :=
  Finset.sum_pos hw hne

/-- Any member scenario weight is bounded above by its cluster weight under nonnegativity. -/
theorem le_clusterWeight_of_mem {w : Ω → ℝ} {clusters : C → Finset Ω} {c : C}
    (hw : ∀ ω ∈ clusters c, 0 ≤ w ω) {ω : Ω} (hω : ω ∈ clusters c) :
    w ω ≤ clusterWeight w clusters c :=
  Finset.single_le_sum hw hω

/-- Under a partition refinement `refMap : C₁ → C₂`, the weights of fine clusters mapped to `c₂`
sum to the coarse cluster weight `clusterWeight w clusters₂ c₂`. -/
theorem sum_fiberClusters_clusterWeight {C₁ C₂ : Type*} [Fintype C₁] (w : Ω → ℝ)
    {clusters₁ : C₁ → Finset Ω} {clusters₂ : C₂ → Finset Ω} {refMap : C₁ → C₂}
    (hPart₁ : IsScenarioDisjointCover clusters₁) (hPart₂ : IsScenarioDisjointCover clusters₂)
    (hRef : IsScenarioRefinement clusters₁ clusters₂ refMap) (c₂ : C₂) :
    ∑ c₁ ∈ fiberClusters refMap c₂, clusterWeight w clusters₁ c₁ =
      clusterWeight w clusters₂ c₂ := by
  simpa only [clusterWeight_apply] using hRef.sum_fiberClusters_clusters hPart₁ hPart₂ c₂ w

/-- Conditional intra-cluster scenario weight `w ω / clusterWeight w clusters c`. -/
noncomputable def condScenarioWeight (w : Ω → ℝ) (clusters : C → Finset Ω) (c : C)
    (ω : Ω) : ℝ :=
  w ω / clusterWeight w clusters c

lemma condScenarioWeight_def (w : Ω → ℝ) (clusters : C → Finset Ω) (c : C) (ω : Ω) :
    condScenarioWeight w clusters c ω = w ω / clusterWeight w clusters c := rfl

@[simp, grind =] lemma condScenarioWeight_apply (w : Ω → ℝ) (clusters : C → Finset Ω) (c : C)
    (ω : Ω) :
    condScenarioWeight w clusters c ω = w ω / clusterWeight w clusters c := rfl

/-- Conditional scenario weights are nonnegative whenever scenario weights are nonnegative. -/
theorem condScenarioWeight_nonneg {w : Ω → ℝ} {clusters : C → Finset Ω} {c : C}
    (hwCluster : ∀ ω' ∈ clusters c, 0 ≤ w ω') {ω : Ω} (hw : 0 ≤ w ω) :
    0 ≤ condScenarioWeight w clusters c ω :=
  div_nonneg hw (clusterWeight_nonneg c hwCluster)

/-- Conditional scenario weights over a positive-weight cluster sum to `1`. -/
theorem sum_condScenarioWeight_eq_one {w : Ω → ℝ} {clusters : C → Finset Ω} {c : C}
    (hc : 0 < clusterWeight w clusters c) :
    ∑ ω ∈ clusters c, condScenarioWeight w clusters c ω = 1 := by
  simp_rw [condScenarioWeight_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← clusterWeight_apply, mul_inv_cancel₀ hc.ne']

/-- Conditional scenario weights inside a cluster are at most `1` under nonnegativity. -/
theorem condScenarioWeight_le_one {w : Ω → ℝ} {clusters : C → Finset Ω} {c : C}
    (hw : ∀ ω' ∈ clusters c, 0 ≤ w ω') {ω : Ω} (hω : ω ∈ clusters c) :
    condScenarioWeight w clusters c ω ≤ 1 := by
  rw [condScenarioWeight_apply]
  rcases eq_or_lt_of_le (clusterWeight_nonneg c hw) with h0 | hPos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hPos).mpr (le_clusterWeight_of_mem hw hω)

/-- Unconditional probability factorization `clusterWeight * condScenarioWeight = w` on every
cluster member under nonnegative weights (even when `clusterWeight = 0`). -/
theorem clusterWeight_mul_condScenarioWeight {w : Ω → ℝ} {clusters : C → Finset Ω} {c : C}
    (hw : ∀ ω' ∈ clusters c, 0 ≤ w ω') {ω : Ω} (hω : ω ∈ clusters c) :
    clusterWeight w clusters c * condScenarioWeight w clusters c ω = w ω := by
  rw [condScenarioWeight_apply]
  rcases eq_or_lt_of_le (clusterWeight_nonneg c hw) with h0 | hPos
  · have hw0 : w ω = 0 :=
      le_antisymm ((le_clusterWeight_of_mem hw hω).trans h0.symm.le) (hw ω hω)
    rw [← h0, hw0]; ring
  · exact mul_div_cancel₀ (w ω) hPos.ne'

/-- Cluster-level expectation recovery for any scenario functional `g : Ω → ℝ`. -/
theorem clusterWeight_mul_sum_condScenarioWeight {w : Ω → ℝ} {clusters : C → Finset Ω} {c : C}
    (hw : ∀ ω ∈ clusters c, 0 ≤ w ω) (g : Ω → ℝ) :
    clusterWeight w clusters c * (∑ ω ∈ clusters c, condScenarioWeight w clusters c ω * g ω) =
      ∑ ω ∈ clusters c, w ω * g ω := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω hω ↦ by
    rw [← mul_assoc, clusterWeight_mul_condScenarioWeight hw hω]

/-- Two-level expectation tower identity across a scenario disjoint cover under nonnegative
weights. -/
theorem sum_clusterWeight_mul_condScenarioWeight [Fintype Ω] [Fintype C]
    {w : Ω → ℝ} {clusters : C → Finset Ω}
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hPart : IsScenarioDisjointCover clusters) (g : Ω → ℝ) :
    ∑ c : C, clusterWeight w clusters c *
        (∑ ω ∈ clusters c, condScenarioWeight w clusters c ω * g ω) =
      ∑ ω : Ω, w ω * g ω := by
  have hEach : ∀ c : C,
      clusterWeight w clusters c * (∑ ω ∈ clusters c, condScenarioWeight w clusters c ω * g ω) =
        ∑ ω ∈ clusters c, w ω * g ω :=
    fun c ↦ clusterWeight_mul_sum_condScenarioWeight (fun ω _ ↦ hw ω) g
  simp_rw [hEach]
  exact hPart.sum_clusters_eq_sum_univ (fun ω ↦ w ω * g ω)

end ClusterAndConditionalWeights

/-! ### 3. Scenario-cluster nonanticipativity relaxation lower bounds -/

section ScenarioClusterLowerBound

section ObjectivesAndFeasibility
variable {Ω C Θ Θc : Type*} {Ξ : Ω → Type*}

/-- Global two-stage stochastic objective `f₁ θ + ∑ ω, w ω * f₂ ω (ξ ω)`. -/
def twoStageRecourseObj [Fintype Ω] (f₁ : Θ → ℝ) (w : Ω → ℝ) (f₂ : ∀ ω : Ω, Ξ ω → ℝ)
    (θ : Θ) (ξ : ∀ ω : Ω, Ξ ω) : ℝ :=
  f₁ θ + ∑ ω : Ω, w ω * f₂ ω (ξ ω)

lemma twoStageRecourseObj_def [Fintype Ω] (f₁ : Θ → ℝ) (w : Ω → ℝ) (f₂ : ∀ ω : Ω, Ξ ω → ℝ)
    (θ : Θ) (ξ : ∀ ω : Ω, Ξ ω) :
    twoStageRecourseObj f₁ w f₂ θ ξ = f₁ θ + ∑ ω : Ω, w ω * f₂ ω (ξ ω) := rfl

@[simp, grind =] lemma twoStageRecourseObj_apply [Fintype Ω] (f₁ : Θ → ℝ) (w : Ω → ℝ)
    (f₂ : ∀ ω : Ω, Ξ ω → ℝ) (θ : Θ) (ξ : ∀ ω : Ω, Ξ ω) :
    twoStageRecourseObj f₁ w f₂ θ ξ = f₁ θ + ∑ ω : Ω, w ω * f₂ ω (ξ ω) := rfl

/-- Bridge connecting `twoStageRecourseObj` on constant recourse decisions `fun _ ↦ y` to
`PaperLib.Optimization.weightedRecourse` from `PaperLib.Optimization.Benders.Basic`. -/
theorem twoStageRecourseObj_eq_add_weightedRecourse [Fintype Ω] {Y : Type*}
    (f₁ : Θ → ℝ) (w : Ω → ℝ) (q : Ω → Y → ℝ) (θ : Θ) (y : Y) :
    twoStageRecourseObj f₁ w (fun ω y' ↦ q ω y') θ (fun _ ↦ y) =
      f₁ θ + weightedRecourse w q y := by
  rw [twoStageRecourseObj_apply, weightedRecourse_apply]

/-- Global two-stage feasibility of `(θ, ξ)`: first-stage feasibility `θ ∈ F₁` and scenario-wise
second-stage feasibility `Feas₂ ω θ (ξ ω)` for all `ω : Ω`. -/
def TwoStageFeasible (F₁ : Set Θ) (Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop)
    (θ : Θ) (ξ : ∀ ω : Ω, Ξ ω) : Prop :=
  θ ∈ F₁ ∧ ∀ ω : Ω, Feas₂ ω θ (ξ ω)

lemma twoStageFeasible_def (F₁ : Set Θ) (Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop)
    (θ : Θ) (ξ : ∀ ω : Ω, Ξ ω) :
    TwoStageFeasible F₁ Feas₂ θ ξ = (θ ∈ F₁ ∧ ∀ ω : Ω, Feas₂ ω θ (ξ ω)) := rfl

@[simp, grind =] lemma twoStageFeasible_iff {F₁ : Set Θ} {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop}
    {θ : Θ} {ξ : ∀ ω : Ω, Ξ ω} :
    TwoStageFeasible F₁ Feas₂ θ ξ ↔ θ ∈ F₁ ∧ ∀ ω : Ω, Feas₂ ω θ (ξ ω) := Iff.rfl

/-- Feasible set `{p | TwoStageFeasible F₁ Feas₂ p.1 p.2}` of the global two-stage problem. -/
def twoStageFeasibleSet (F₁ : Set Θ) (Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop) :
    Set (Θ × (∀ ω : Ω, Ξ ω)) :=
  {p | TwoStageFeasible F₁ Feas₂ p.1 p.2}

lemma twoStageFeasibleSet_def (F₁ : Set Θ) (Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop) :
    twoStageFeasibleSet F₁ Feas₂ = {p | TwoStageFeasible F₁ Feas₂ p.1 p.2} := rfl

@[simp, grind =] lemma mem_twoStageFeasibleSet_iff {F₁ : Set Θ}
    {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop} {p : Θ × (∀ ω : Ω, Ξ ω)} :
    p ∈ twoStageFeasibleSet F₁ Feas₂ ↔ TwoStageFeasible F₁ Feas₂ p.1 p.2 := Iff.rfl

/-- Cluster subproblem feasibility over scenario subset `S : Finset Ω`. -/
def ClusterFeasible (S : Finset Ω) (F₁c : Set Θc) (Feas₂c : ∀ ω : Ω, Θc → Ξ ω → Prop)
    (θc : Θc) (ξ : ∀ ω : Ω, Ξ ω) : Prop :=
  θc ∈ F₁c ∧ ∀ ω ∈ S, Feas₂c ω θc (ξ ω)

lemma clusterFeasible_def (S : Finset Ω) (F₁c : Set Θc) (Feas₂c : ∀ ω : Ω, Θc → Ξ ω → Prop)
    (θc : Θc) (ξ : ∀ ω : Ω, Ξ ω) :
    ClusterFeasible S F₁c Feas₂c θc ξ = (θc ∈ F₁c ∧ ∀ ω ∈ S, Feas₂c ω θc (ξ ω)) := rfl

@[simp, grind =] lemma clusterFeasible_iff {S : Finset Ω} {F₁c : Set Θc}
    {Feas₂c : ∀ ω : Ω, Θc → Ξ ω → Prop} {θc : Θc} {ξ : ∀ ω : Ω, Ξ ω} :
    ClusterFeasible S F₁c Feas₂c θc ξ ↔ θc ∈ F₁c ∧ ∀ ω ∈ S, Feas₂c ω θc (ξ ω) := Iff.rfl

/-- Feasible set `{p | ClusterFeasible S F₁c Feas₂c p.1 p.2}` of a cluster subproblem. -/
def clusterFeasibleSet (S : Finset Ω) (F₁c : Set Θc) (Feas₂c : ∀ ω : Ω, Θc → Ξ ω → Prop) :
    Set (Θc × (∀ ω : Ω, Ξ ω)) :=
  {p | ClusterFeasible S F₁c Feas₂c p.1 p.2}

lemma clusterFeasibleSet_def (S : Finset Ω) (F₁c : Set Θc)
    (Feas₂c : ∀ ω : Ω, Θc → Ξ ω → Prop) :
    clusterFeasibleSet S F₁c Feas₂c = {p | ClusterFeasible S F₁c Feas₂c p.1 p.2} := rfl

@[simp, grind =] lemma mem_clusterFeasibleSet_iff {S : Finset Ω} {F₁c : Set Θc}
    {Feas₂c : ∀ ω : Ω, Θc → Ξ ω → Prop} {p : Θc × (∀ ω : Ω, Ξ ω)} :
    p ∈ clusterFeasibleSet S F₁c Feas₂c ↔ ClusterFeasible S F₁c Feas₂c p.1 p.2 := Iff.rfl

/-- Scenario-cluster subproblem objective using conditional intra-cluster weights
`condScenarioWeight w clusters c ω`. -/
noncomputable def clusterObj (w : Ω → ℝ) (clusters : C → Finset Ω) (c : C)
    (f₁c : Θc → ℝ) (f₂ : ∀ ω : Ω, Ξ ω → ℝ) (θc : Θc) (ξ : ∀ ω : Ω, Ξ ω) : ℝ :=
  f₁c θc + ∑ ω ∈ clusters c, condScenarioWeight w clusters c ω * f₂ ω (ξ ω)

lemma clusterObj_def (w : Ω → ℝ) (clusters : C → Finset Ω) (c : C)
    (f₁c : Θc → ℝ) (f₂ : ∀ ω : Ω, Ξ ω → ℝ) (θc : Θc) (ξ : ∀ ω : Ω, Ξ ω) :
    clusterObj w clusters c f₁c f₂ θc ξ =
      f₁c θc + ∑ ω ∈ clusters c, condScenarioWeight w clusters c ω * f₂ ω (ξ ω) := rfl

@[simp, grind =] lemma clusterObj_apply (w : Ω → ℝ) (clusters : C → Finset Ω) (c : C)
    (f₁c : Θc → ℝ) (f₂ : ∀ ω : Ω, Ξ ω → ℝ) (θc : Θc) (ξ : ∀ ω : Ω, Ξ ω) :
    clusterObj w clusters c f₁c f₂ θc ξ =
      f₁c θc + ∑ ω ∈ clusters c, condScenarioWeight w clusters c ω * f₂ ω (ξ ω) := rfl

end ObjectivesAndFeasibility

section ClusterLowerBoundTheorems
variable {Ω C Θ : Type*} {Ξ : Ω → Type*} {Θc : C → Type*}

/-- Pointwise Scenario-Cluster Lower Bound: if cluster lower bounds `lb c` underestimate
`clusterObj` on each cluster feasible set, projections `proj c` map global feasibility into
cluster feasibility, and weighted cluster first-stage costs underestimate `f₁`, then
`∑ c, clusterWeight w clusters c * lb c ≤ twoStageRecourseObj f₁ w f₂ θ ξ` for every globally
feasible `(θ, ξ)`. -/
theorem scenarioCluster_weighted_lb_le_twoStageRecourseObj [Fintype Ω] [Fintype C]
    {w : Ω → ℝ} {clusters : C → Finset Ω}
    {F₁ : Set Θ} {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop}
    {f₁ : Θ → ℝ} {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {F₁c : ∀ c : C, Set (Θc c)} {Feas₂c : ∀ c : C, ∀ ω : Ω, Θc c → Ξ ω → Prop}
    {f₁c : ∀ c : C, Θc c → ℝ} (proj : ∀ c : C, Θ → Θc c) (lb : C → ℝ)
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hPart : IsScenarioDisjointCover clusters)
    (hProj₁ : ∀ c : C, ∀ θ ∈ F₁, proj c θ ∈ F₁c c)
    (hProj₂ : ∀ c : C, ∀ θ ∈ F₁, ∀ ω ∈ clusters c, ∀ y : Ξ ω,
      Feas₂ ω θ y → Feas₂c c ω (proj c θ) y)
    (hCost : ∀ θ ∈ F₁, ∑ c : C, clusterWeight w clusters c * f₁c c (proj c θ) ≤ f₁ θ)
    (hLb : ∀ c : C, ∀ θc : Θc c, ∀ ξ : ∀ ω : Ω, Ξ ω,
      ClusterFeasible (clusters c) (F₁c c) (Feas₂c c) θc ξ →
        lb c ≤ clusterObj w clusters c (f₁c c) f₂ θc ξ)
    {θ : Θ} {ξ : ∀ ω : Ω, Ξ ω} (hFeas : TwoStageFeasible F₁ Feas₂ θ ξ) :
    ∑ c : C, clusterWeight w clusters c * lb c ≤ twoStageRecourseObj f₁ w f₂ θ ξ := by
  have hClusterFeas : ∀ c : C,
      ClusterFeasible (clusters c) (F₁c c) (Feas₂c c) (proj c θ) ξ :=
    fun c ↦ ⟨hProj₁ c θ hFeas.1, fun ω hω ↦ hProj₂ c θ hFeas.1 ω hω (ξ ω) (hFeas.2 ω)⟩
  have hTerm : ∀ c : C,
      clusterWeight w clusters c * lb c ≤
        clusterWeight w clusters c * clusterObj w clusters c (f₁c c) f₂ (proj c θ) ξ :=
    fun c ↦ mul_le_mul_of_nonneg_left (hLb c (proj c θ) ξ (hClusterFeas c))
      (clusterWeight_nonneg c fun ω _ ↦ hw ω)
  calc
    ∑ c : C, clusterWeight w clusters c * lb c
        ≤ ∑ c : C, clusterWeight w clusters c *
            clusterObj w clusters c (f₁c c) f₂ (proj c θ) ξ := Finset.sum_le_sum fun c _ ↦ hTerm c
    _ = (∑ c : C, clusterWeight w clusters c * f₁c c (proj c θ)) +
          ∑ c : C, clusterWeight w clusters c *
            (∑ ω ∈ clusters c, condScenarioWeight w clusters c ω * f₂ ω (ξ ω)) := by
          simp only [clusterObj_apply, mul_add, Finset.sum_add_distrib]
    _ = (∑ c : C, clusterWeight w clusters c * f₁c c (proj c θ)) +
          ∑ ω : Ω, w ω * f₂ ω (ξ ω) := by
          rw [sum_clusterWeight_mul_condScenarioWeight hw hPart (fun ω ↦ f₂ ω (ξ ω))]
    _ ≤ f₁ θ + ∑ ω : Ω, w ω * f₂ ω (ξ ω) := add_le_add (hCost θ hFeas.1) le_rfl
    _ = twoStageRecourseObj f₁ w f₂ θ ξ := (twoStageRecourseObj_apply f₁ w f₂ θ ξ).symm

/-- Boundedness below of the global two-stage feasible objective set follows whenever each cluster
subproblem objective set is bounded below. -/
theorem twoStageRecourseObj_bddBelow_of_cluster_bddBelow [Fintype Ω] [Fintype C]
    {w : Ω → ℝ} {clusters : C → Finset Ω}
    {F₁ : Set Θ} {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop}
    {f₁ : Θ → ℝ} {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {F₁c : ∀ c : C, Set (Θc c)} {Feas₂c : ∀ c : C, ∀ ω : Ω, Θc c → Ξ ω → Prop}
    {f₁c : ∀ c : C, Θc c → ℝ} (proj : ∀ c : C, Θ → Θc c)
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hPart : IsScenarioDisjointCover clusters)
    (hProj₁ : ∀ c : C, ∀ θ ∈ F₁, proj c θ ∈ F₁c c)
    (hProj₂ : ∀ c : C, ∀ θ ∈ F₁, ∀ ω ∈ clusters c, ∀ y : Ξ ω,
      Feas₂ ω θ y → Feas₂c c ω (proj c θ) y)
    (hCost : ∀ θ ∈ F₁, ∑ c : C, clusterWeight w clusters c * f₁c c (proj c θ) ≤ f₁ θ)
    (hBdd : ∀ c : C, BddBelow
      ((fun p : Θc c × (∀ ω : Ω, Ξ ω) ↦ clusterObj w clusters c (f₁c c) f₂ p.1 p.2) ''
        clusterFeasibleSet (clusters c) (F₁c c) (Feas₂c c))) :
    BddBelow
      ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦ twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
        twoStageFeasibleSet F₁ Feas₂) := by
  let lb : C → ℝ := fun c ↦
    sInf ((fun p : Θc c × (∀ ω : Ω, Ξ ω) ↦ clusterObj w clusters c (f₁c c) f₂ p.1 p.2) ''
      clusterFeasibleSet (clusters c) (F₁c c) (Feas₂c c))
  refine ⟨∑ c : C, clusterWeight w clusters c * lb c, ?_⟩
  rintro _ ⟨⟨θ, ξ⟩, hFeas, rfl⟩
  exact scenarioCluster_weighted_lb_le_twoStageRecourseObj proj lb hw hPart hProj₁ hProj₂ hCost
    (fun c θc ξc hfc ↦ csInf_le (hBdd c) ⟨(θc, ξc), hfc, rfl⟩)
    ((mem_twoStageFeasibleSet_iff).mp hFeas)

/-- Infimal Scenario-Cluster Lower Bound: the cluster-weighted sum of optimal cluster values
underestimates the global two-stage optimal infimal value. -/
theorem scenarioCluster_sInf_lb_le_twoStageRecourse_sInf [Fintype Ω] [Fintype C]
    {w : Ω → ℝ} {clusters : C → Finset Ω}
    {F₁ : Set Θ} {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop}
    {f₁ : Θ → ℝ} {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {F₁c : ∀ c : C, Set (Θc c)} {Feas₂c : ∀ c : C, ∀ ω : Ω, Θc c → Ξ ω → Prop}
    {f₁c : ∀ c : C, Θc c → ℝ} (proj : ∀ c : C, Θ → Θc c)
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hPart : IsScenarioDisjointCover clusters)
    (hNe : (twoStageFeasibleSet F₁ Feas₂).Nonempty)
    (hProj₁ : ∀ c : C, ∀ θ ∈ F₁, proj c θ ∈ F₁c c)
    (hProj₂ : ∀ c : C, ∀ θ ∈ F₁, ∀ ω ∈ clusters c, ∀ y : Ξ ω,
      Feas₂ ω θ y → Feas₂c c ω (proj c θ) y)
    (hCost : ∀ θ ∈ F₁, ∑ c : C, clusterWeight w clusters c * f₁c c (proj c θ) ≤ f₁ θ)
    (hBdd : ∀ c : C, BddBelow
      ((fun p : Θc c × (∀ ω : Ω, Ξ ω) ↦ clusterObj w clusters c (f₁c c) f₂ p.1 p.2) ''
        clusterFeasibleSet (clusters c) (F₁c c) (Feas₂c c))) :
    ∑ c : C, clusterWeight w clusters c *
        sInf ((fun p : Θc c × (∀ ω : Ω, Ξ ω) ↦ clusterObj w clusters c (f₁c c) f₂ p.1 p.2) ''
          clusterFeasibleSet (clusters c) (F₁c c) (Feas₂c c)) ≤
      sInf ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦ twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
        twoStageFeasibleSet F₁ Feas₂) := by
  let lb : C → ℝ := fun c ↦
    sInf ((fun p : Θc c × (∀ ω : Ω, Ξ ω) ↦ clusterObj w clusters c (f₁c c) f₂ p.1 p.2) ''
      clusterFeasibleSet (clusters c) (F₁c c) (Feas₂c c))
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨⟨θ, ξ⟩, hFeas, rfl⟩
  exact scenarioCluster_weighted_lb_le_twoStageRecourseObj proj lb hw hPart hProj₁ hProj₂ hCost
    (fun c θc ξc hfc ↦ csInf_le (hBdd c) ⟨(θc, ξc), hfc, rfl⟩)
    ((mem_twoStageFeasibleSet_iff).mp hFeas)

/-- Subset-restricted nonnegative cost domination: for nonnegative additive costs `cost : I → ℝ`,
valid probability weights `w`, a scenario disjoint cover `clusters`, and any cluster-active index
sets `activeSet : C → Finset I`, the cluster-weighted active cost never exceeds the full cost
`∑ i : I, cost i`. -/
theorem sum_clusterWeight_mul_subsum_le [Fintype Ω] [Fintype C] {I : Type*} [Fintype I]
    {w : Ω → ℝ} {clusters : C → Finset Ω} (activeSet : C → Finset I) (cost : I → ℝ)
    (hw : IsProbWeights w) (hPart : IsScenarioDisjointCover clusters)
    (hNonneg : ∀ i : I, 0 ≤ cost i) :
    ∑ c : C, clusterWeight w clusters c * (∑ i ∈ activeSet c, cost i) ≤ ∑ i : I, cost i := by
  classical
  have hSwap :
      ∑ c : C, clusterWeight w clusters c * (∑ i ∈ activeSet c, cost i) =
        ∑ i : I, (∑ c ∈ Finset.univ.filter (fun c : C ↦ i ∈ activeSet c),
          clusterWeight w clusters c) * cost i := by
    simp_rw [Finset.mul_sum]
    calc
      ∑ c : C, ∑ i ∈ activeSet c, clusterWeight w clusters c * cost i
          = ∑ c : C, ∑ i : I,
              (if i ∈ activeSet c then clusterWeight w clusters c * cost i else 0) :=
            Finset.sum_congr rfl fun c _ ↦ by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i : I, ∑ c : C,
            (if i ∈ activeSet c then clusterWeight w clusters c * cost i else 0) :=
            Finset.sum_comm
      _ = ∑ i : I, (∑ c ∈ Finset.univ.filter (fun c : C ↦ i ∈ activeSet c),
            clusterWeight w clusters c) * cost i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_filter]
  rw [hSwap]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hWLe :
      ∑ c ∈ Finset.univ.filter (fun c : C ↦ i ∈ activeSet c), clusterWeight w clusters c ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun c ↦
      clusterWeight_nonneg c fun ω _ ↦ hw.nonneg ω).trans_eq (sum_clusterWeight_eq_one hw hPart)
  calc
    (∑ c ∈ Finset.univ.filter (fun c : C ↦ i ∈ activeSet c),
        clusterWeight w clusters c) * cost i
        ≤ 1 * cost i := mul_le_mul_of_nonneg_right hWLe (hNonneg i)
    _ = cost i := one_mul _

/-- Infimal Scenario-Cluster Lower Bound under subset-restricted nonnegative first-stage costs:
when `f₁ θ = ∑ i : I, cost i θ` with `0 ≤ cost i θ` on `F₁` and each cluster retains only the
active subset `activeSet c` (`f₁c c (proj c θ) = ∑ i ∈ activeSet c, cost i θ`), the cluster
weighted infimal bound underestimates the global two-stage optimal value. -/
theorem scenarioCluster_sInf_lb_le_twoStageRecourse_sInf_of_subsetCost
    [Fintype Ω] [Fintype C] {I : Type*} [Fintype I]
    {w : Ω → ℝ} {clusters : C → Finset Ω}
    {F₁ : Set Θ} {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop}
    {f₁ : Θ → ℝ} {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {F₁c : ∀ c : C, Set (Θc c)} {Feas₂c : ∀ c : C, ∀ ω : Ω, Θc c → Ξ ω → Prop}
    {f₁c : ∀ c : C, Θc c → ℝ} (proj : ∀ c : C, Θ → Θc c)
    (activeSet : C → Finset I) (cost : I → Θ → ℝ)
    (hw : IsProbWeights w) (hPart : IsScenarioDisjointCover clusters)
    (hNe : (twoStageFeasibleSet F₁ Feas₂).Nonempty)
    (hProj₁ : ∀ c : C, ∀ θ ∈ F₁, proj c θ ∈ F₁c c)
    (hProj₂ : ∀ c : C, ∀ θ ∈ F₁, ∀ ω ∈ clusters c, ∀ y : Ξ ω,
      Feas₂ ω θ y → Feas₂c c ω (proj c θ) y)
    (hF₁ : ∀ θ ∈ F₁, f₁ θ = ∑ i : I, cost i θ)
    (hF₁c : ∀ c : C, ∀ θ ∈ F₁, f₁c c (proj c θ) = ∑ i ∈ activeSet c, cost i θ)
    (hCostNonneg : ∀ θ ∈ F₁, ∀ i : I, 0 ≤ cost i θ)
    (hBdd : ∀ c : C, BddBelow
      ((fun p : Θc c × (∀ ω : Ω, Ξ ω) ↦ clusterObj w clusters c (f₁c c) f₂ p.1 p.2) ''
        clusterFeasibleSet (clusters c) (F₁c c) (Feas₂c c))) :
    ∑ c : C, clusterWeight w clusters c *
        sInf ((fun p : Θc c × (∀ ω : Ω, Ξ ω) ↦ clusterObj w clusters c (f₁c c) f₂ p.1 p.2) ''
          clusterFeasibleSet (clusters c) (F₁c c) (Feas₂c c)) ≤
      sInf ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦ twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
        twoStageFeasibleSet F₁ Feas₂) := by
  refine scenarioCluster_sInf_lb_le_twoStageRecourse_sInf proj hw.nonneg hPart hNe hProj₁ hProj₂
    ?_ hBdd
  intro θ hθ
  rw [hF₁ θ hθ]
  calc
    ∑ c : C, clusterWeight w clusters c * f₁c c (proj c θ)
        = ∑ c : C, clusterWeight w clusters c * (∑ i ∈ activeSet c, cost i θ) :=
          Finset.sum_congr rfl fun c _ ↦ by rw [hF₁c c θ hθ]
    _ ≤ ∑ i : I, cost i θ :=
          sum_clusterWeight_mul_subsum_le activeSet (fun i ↦ cost i θ) hw hPart (hCostNonneg θ hθ)

/-- Subset-restricted nonnegative cost domination across one coarse cluster under refinement
`refMap : C₁ → C₂` with `activeSet₁ c₁ ⊆ activeSet₂ (refMap c₁)`. -/
theorem sum_clusterWeight_mul_subsum_refinement_le {C₁ C₂ I : Type*} [Fintype C₁]
    {w : Ω → ℝ} {clusters₁ : C₁ → Finset Ω} {clusters₂ : C₂ → Finset Ω} {refMap : C₁ → C₂}
    (activeSet₁ : C₁ → Finset I) (activeSet₂ : C₂ → Finset I) (cost : I → ℝ)
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hPart₁ : IsScenarioDisjointCover clusters₁)
    (hPart₂ : IsScenarioDisjointCover clusters₂)
    (hRef : IsScenarioRefinement clusters₁ clusters₂ refMap)
    (hActive : ∀ c₁ : C₁, activeSet₁ c₁ ⊆ activeSet₂ (refMap c₁))
    (hNonneg : ∀ i : I, 0 ≤ cost i) (c₂ : C₂) :
    ∑ c₁ ∈ fiberClusters refMap c₂,
        clusterWeight w clusters₁ c₁ * (∑ i ∈ activeSet₁ c₁, cost i) ≤
      clusterWeight w clusters₂ c₂ * (∑ i ∈ activeSet₂ c₂, cost i) := by
  calc
    ∑ c₁ ∈ fiberClusters refMap c₂,
        clusterWeight w clusters₁ c₁ * (∑ i ∈ activeSet₁ c₁, cost i)
        ≤ ∑ c₁ ∈ fiberClusters refMap c₂,
            clusterWeight w clusters₁ c₁ * (∑ i ∈ activeSet₂ c₂, cost i) := by
          refine Finset.sum_le_sum fun c₁ hc₁ ↦ mul_le_mul_of_nonneg_left ?_
            (clusterWeight_nonneg c₁ fun ω _ ↦ hw ω)
          have hEq : refMap c₁ = c₂ := (mem_fiberClusters_iff refMap c₂ c₁).mp hc₁
          exact Finset.sum_le_sum_of_subset_of_nonneg (hEq ▸ hActive c₁) fun i _ _ ↦ hNonneg i
    _ = (∑ c₁ ∈ fiberClusters refMap c₂, clusterWeight w clusters₁ c₁) *
          (∑ i ∈ activeSet₂ c₂, cost i) := (Finset.sum_mul _ _ _).symm
    _ = clusterWeight w clusters₂ c₂ * (∑ i ∈ activeSet₂ c₂, cost i) := by
          rw [sum_fiberClusters_clusterWeight w hPart₁ hPart₂ hRef c₂]

/-- Partition Refinement Monotonicity: if fine cover `clusters₁ : C₁ → Finset Ω` refines coarse
cover `clusters₂ : C₂ → Finset Ω` via `refMap : C₁ → C₂` with compatible transition projections
`transProj : C₁ → Θc₂ → Θc₁` and sub-additive cluster first-stage costs, then the coarse cluster
infimal bound dominates the fine cluster infimal bound. -/
theorem scenarioCluster_sInf_refinement_le {C₁ C₂ Θc₁ Θc₂ : Type*} [Fintype C₁] [Fintype C₂]
    {w : Ω → ℝ} {clusters₁ : C₁ → Finset Ω} {clusters₂ : C₂ → Finset Ω} {refMap : C₁ → C₂}
    {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {F₁c₁ : C₁ → Set Θc₁} {Feas₂c₁ : C₁ → ∀ ω : Ω, Θc₁ → Ξ ω → Prop}
    {f₁c₁ : C₁ → Θc₁ → ℝ}
    {F₁c₂ : C₂ → Set Θc₂} {Feas₂c₂ : C₂ → ∀ ω : Ω, Θc₂ → Ξ ω → Prop}
    {f₁c₂ : C₂ → Θc₂ → ℝ}
    (transProj : C₁ → Θc₂ → Θc₁)
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hPart₁ : IsScenarioDisjointCover clusters₁)
    (hPart₂ : IsScenarioDisjointCover clusters₂)
    (hRef : IsScenarioRefinement clusters₁ clusters₂ refMap)
    (hNe₂ : ∀ c₂ : C₂, 0 < clusterWeight w clusters₂ c₂ →
      (clusterFeasibleSet (clusters₂ c₂) (F₁c₂ c₂) (Feas₂c₂ c₂)).Nonempty)
    (hProj₁ : ∀ c₁ : C₁, ∀ θ₂ ∈ F₁c₂ (refMap c₁), transProj c₁ θ₂ ∈ F₁c₁ c₁)
    (hProj₂ : ∀ c₁ : C₁, ∀ θ₂ ∈ F₁c₂ (refMap c₁), ∀ ω ∈ clusters₁ c₁, ∀ y : Ξ ω,
      Feas₂c₂ (refMap c₁) ω θ₂ y → Feas₂c₁ c₁ ω (transProj c₁ θ₂) y)
    (hCost : ∀ c₂ : C₂, ∀ θ₂ ∈ F₁c₂ c₂,
      ∑ c₁ ∈ fiberClusters refMap c₂,
        clusterWeight w clusters₁ c₁ * f₁c₁ c₁ (transProj c₁ θ₂) ≤
        clusterWeight w clusters₂ c₂ * f₁c₂ c₂ θ₂)
    (hBdd₁ : ∀ c₁ : C₁, BddBelow
      ((fun p : Θc₁ × (∀ ω : Ω, Ξ ω) ↦ clusterObj w clusters₁ c₁ (f₁c₁ c₁) f₂ p.1 p.2) ''
        clusterFeasibleSet (clusters₁ c₁) (F₁c₁ c₁) (Feas₂c₁ c₁))) :
    ∑ c₁ : C₁, clusterWeight w clusters₁ c₁ *
        sInf ((fun p : Θc₁ × (∀ ω : Ω, Ξ ω) ↦
          clusterObj w clusters₁ c₁ (f₁c₁ c₁) f₂ p.1 p.2) ''
          clusterFeasibleSet (clusters₁ c₁) (F₁c₁ c₁) (Feas₂c₁ c₁)) ≤
      ∑ c₂ : C₂, clusterWeight w clusters₂ c₂ *
        sInf ((fun p : Θc₂ × (∀ ω : Ω, Ξ ω) ↦
          clusterObj w clusters₂ c₂ (f₁c₂ c₂) f₂ p.1 p.2) ''
          clusterFeasibleSet (clusters₂ c₂) (F₁c₂ c₂) (Feas₂c₂ c₂)) := by
  let lb₁ : C₁ → ℝ := fun c₁ ↦
    sInf ((fun p : Θc₁ × (∀ ω : Ω, Ξ ω) ↦
      clusterObj w clusters₁ c₁ (f₁c₁ c₁) f₂ p.1 p.2) ''
      clusterFeasibleSet (clusters₁ c₁) (F₁c₁ c₁) (Feas₂c₁ c₁))
  let lb₂ : C₂ → ℝ := fun c₂ ↦
    sInf ((fun p : Θc₂ × (∀ ω : Ω, Ξ ω) ↦
      clusterObj w clusters₂ c₂ (f₁c₂ c₂) f₂ p.1 p.2) ''
      clusterFeasibleSet (clusters₂ c₂) (F₁c₂ c₂) (Feas₂c₂ c₂))
  rw [((isScenarioDisjointCover_fiberClusters refMap).sum_clusters_eq_sum_univ
    (fun c₁ ↦ clusterWeight w clusters₁ c₁ * lb₁ c₁)).symm]
  refine Finset.sum_le_sum fun c₂ _ ↦ ?_
  rcases eq_or_lt_of_le (clusterWeight_nonneg c₂ fun ω _ ↦ hw ω) with hw₂Zero | hw₂Pos
  · have hSumZero : ∑ c₁ ∈ fiberClusters refMap c₂, clusterWeight w clusters₁ c₁ = 0 := by
      rw [sum_fiberClusters_clusterWeight w hPart₁ hPart₂ hRef c₂, ← hw₂Zero]
    have hEachZero : ∀ c₁ ∈ fiberClusters refMap c₂, clusterWeight w clusters₁ c₁ = 0 := by
      intro c₁ hc₁
      exact le_antisymm
        ((Finset.single_le_sum (fun c₁' _ ↦ clusterWeight_nonneg c₁' fun ω _ ↦ hw ω) hc₁).trans
          hSumZero.le)
        (clusterWeight_nonneg c₁ fun ω _ ↦ hw ω)
    rw [Finset.sum_eq_zero fun c₁ hc₁ ↦ by rw [hEachZero c₁ hc₁, zero_mul], ← hw₂Zero, zero_mul]
  · rw [mul_comm (clusterWeight w clusters₂ c₂)]
    refine (div_le_iff₀ hw₂Pos).mp (le_csInf ((hNe₂ c₂ hw₂Pos).image _) ?_)
    rintro _ ⟨⟨θ₂, ξ⟩, hFeas₂, rfl⟩
    rw [div_le_iff₀ hw₂Pos, mul_comm]
    have hFeas₂' : ClusterFeasible (clusters₂ c₂) (F₁c₂ c₂) (Feas₂c₂ c₂) θ₂ ξ :=
      (mem_clusterFeasibleSet_iff).mp hFeas₂
    have hFineTerm : ∀ c₁ ∈ fiberClusters refMap c₂,
        clusterWeight w clusters₁ c₁ * lb₁ c₁ ≤
          clusterWeight w clusters₁ c₁ *
            clusterObj w clusters₁ c₁ (f₁c₁ c₁) f₂ (transProj c₁ θ₂) ξ := by
      intro c₁ hc₁
      have hEq : refMap c₁ = c₂ := (mem_fiberClusters_iff refMap c₂ c₁).mp hc₁
      have hFeas₁ :
          ClusterFeasible (clusters₁ c₁) (F₁c₁ c₁) (Feas₂c₁ c₁) (transProj c₁ θ₂) ξ := by
        refine ⟨hProj₁ c₁ θ₂ (hEq ▸ hFeas₂'.1), fun ω hω ↦ ?_⟩
        exact hProj₂ c₁ θ₂ (hEq ▸ hFeas₂'.1) ω hω (ξ ω)
          (hEq ▸ hFeas₂'.2 ω (hEq ▸ hRef c₁ hω))
      exact mul_le_mul_of_nonneg_left
        (csInf_le (hBdd₁ c₁) ⟨(transProj c₁ θ₂, ξ), hFeas₁, rfl⟩)
        (clusterWeight_nonneg c₁ fun ω _ ↦ hw ω)
    have hRecSum :
        ∑ c₁ ∈ fiberClusters refMap c₂,
            clusterWeight w clusters₁ c₁ *
              (∑ ω ∈ clusters₁ c₁, condScenarioWeight w clusters₁ c₁ ω * f₂ ω (ξ ω)) =
          ∑ ω ∈ clusters₂ c₂, w ω * f₂ ω (ξ ω) := by
      calc
        ∑ c₁ ∈ fiberClusters refMap c₂,
            clusterWeight w clusters₁ c₁ *
              (∑ ω ∈ clusters₁ c₁, condScenarioWeight w clusters₁ c₁ ω * f₂ ω (ξ ω))
            = ∑ c₁ ∈ fiberClusters refMap c₂, ∑ ω ∈ clusters₁ c₁, w ω * f₂ ω (ξ ω) :=
              Finset.sum_congr rfl fun c₁ _ ↦
                clusterWeight_mul_sum_condScenarioWeight (fun ω _ ↦ hw ω) (fun ω ↦ f₂ ω (ξ ω))
        _ = ∑ ω ∈ clusters₂ c₂, w ω * f₂ ω (ξ ω) :=
              hRef.sum_fiberClusters_clusters hPart₁ hPart₂ c₂ (fun ω ↦ w ω * f₂ ω (ξ ω))
    calc
      ∑ c₁ ∈ fiberClusters refMap c₂, clusterWeight w clusters₁ c₁ * lb₁ c₁
          ≤ ∑ c₁ ∈ fiberClusters refMap c₂,
              clusterWeight w clusters₁ c₁ *
                clusterObj w clusters₁ c₁ (f₁c₁ c₁) f₂ (transProj c₁ θ₂) ξ :=
            Finset.sum_le_sum hFineTerm
      _ = (∑ c₁ ∈ fiberClusters refMap c₂,
              clusterWeight w clusters₁ c₁ * f₁c₁ c₁ (transProj c₁ θ₂)) +
            ∑ c₁ ∈ fiberClusters refMap c₂,
              clusterWeight w clusters₁ c₁ *
                (∑ ω ∈ clusters₁ c₁, condScenarioWeight w clusters₁ c₁ ω * f₂ ω (ξ ω)) := by
            simp only [clusterObj_apply, mul_add, Finset.sum_add_distrib]
      _ = (∑ c₁ ∈ fiberClusters refMap c₂,
              clusterWeight w clusters₁ c₁ * f₁c₁ c₁ (transProj c₁ θ₂)) +
            ∑ ω ∈ clusters₂ c₂, w ω * f₂ ω (ξ ω) := by rw [hRecSum]
      _ ≤ clusterWeight w clusters₂ c₂ * f₁c₂ c₂ θ₂ +
            ∑ ω ∈ clusters₂ c₂, w ω * f₂ ω (ξ ω) :=
            add_le_add (hCost c₂ θ₂ hFeas₂'.1) le_rfl
      _ = clusterWeight w clusters₂ c₂ *
            clusterObj w clusters₂ c₂ (f₁c₂ c₂) f₂ θ₂ ξ := by
            rw [← clusterWeight_mul_sum_condScenarioWeight (fun ω _ ↦ hw ω)
              (fun ω ↦ f₂ ω (ξ ω)), clusterObj_apply, mul_add]

/-- Wait-and-See Singleton Refinement Lower Bound: the singleton-partition
(`Optimization.singletonPartition Ω`) Wait-and-See lower bound is dominated by the scenario-cluster
lower bound over any disjoint cover `clusters : C → Finset Ω` (`refMap := clusterOf`). -/
theorem waitAndSee_sInf_le_scenarioCluster_sInf {Θs Θc : Type*} [Fintype Ω] [Fintype C]
    {w : Ω → ℝ} {clusters : C → Finset Ω} {clusterOf : Ω → C}
    {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {F₁s : Ω → Set Θs} {Feas₂s : Ω → ∀ ω : Ω, Θs → Ξ ω → Prop} {f₁s : Ω → Θs → ℝ}
    {F₁c : C → Set Θc} {Feas₂c : C → ∀ ω : Ω, Θc → Ξ ω → Prop} {f₁c : C → Θc → ℝ}
    (transProj : Ω → Θc → Θs)
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hPart : IsScenarioDisjointCover clusters)
    (hMem : ∀ ω : Ω, ω ∈ clusters (clusterOf ω))
    (hNe : ∀ c : C, 0 < clusterWeight w clusters c →
      (clusterFeasibleSet (clusters c) (F₁c c) (Feas₂c c)).Nonempty)
    (hProj₁ : ∀ ω : Ω, ∀ θc ∈ F₁c (clusterOf ω), transProj ω θc ∈ F₁s ω)
    (hProj₂ : ∀ ω : Ω, ∀ θc ∈ F₁c (clusterOf ω), ∀ y : Ξ ω,
      Feas₂c (clusterOf ω) ω θc y → Feas₂s ω ω (transProj ω θc) y)
    (hCost : ∀ c : C, ∀ θc ∈ F₁c c,
      ∑ ω ∈ fiberClusters clusterOf c,
        clusterWeight w (singletonPartition Ω) ω * f₁s ω (transProj ω θc) ≤
        clusterWeight w clusters c * f₁c c θc)
    (hBdd : ∀ ω : Ω, BddBelow
      ((fun p : Θs × (∀ ω' : Ω, Ξ ω') ↦
          clusterObj w (singletonPartition Ω) ω (f₁s ω) f₂ p.1 p.2) ''
        clusterFeasibleSet (singletonPartition Ω ω) (F₁s ω) (Feas₂s ω))) :
    ∑ ω : Ω, clusterWeight w (singletonPartition Ω) ω *
        sInf ((fun p : Θs × (∀ ω' : Ω, Ξ ω') ↦
          clusterObj w (singletonPartition Ω) ω (f₁s ω) f₂ p.1 p.2) ''
          clusterFeasibleSet (singletonPartition Ω ω) (F₁s ω) (Feas₂s ω)) ≤
      ∑ c : C, clusterWeight w clusters c *
        sInf ((fun p : Θc × (∀ ω' : Ω, Ξ ω') ↦
          clusterObj w clusters c (f₁c c) f₂ p.1 p.2) ''
          clusterFeasibleSet (clusters c) (F₁c c) (Feas₂c c)) :=
  scenarioCluster_sInf_refinement_le transProj hw (isScenarioDisjointCover_singletonPartition Ω)
    hPart (isScenarioRefinement_singletonPartition hMem) hNe hProj₁
    (fun ω θc hθ ω' hω' y hy ↦ by
      rw [singletonPartition_apply] at hω'
      cases Finset.mem_singleton.mp hω'
      exact hProj₂ ω θc hθ y hy)
    hCost hBdd

/-- Best-of-two lower bound: the maximum of any two valid lower bounds on the global two-stage
infimal value remains a valid lower bound. -/
theorem bestOfTwo_lowerBound_le_twoStageRecourse_sInf [Fintype Ω]
    {F₁ : Set Θ} {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop}
    {f₁ : Θ → ℝ} {w : Ω → ℝ} {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {lb₁ lb₂ : ℝ}
    (h₁ : lb₁ ≤ sInf ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦
        twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
      twoStageFeasibleSet F₁ Feas₂))
    (h₂ : lb₂ ≤ sInf ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦
        twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
      twoStageFeasibleSet F₁ Feas₂)) :
    max lb₁ lb₂ ≤ sInf ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦
        twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
      twoStageFeasibleSet F₁ Feas₂) :=
  max_le h₁ h₂

/-- Best-of-two gap tightening: when `0 < ub`, taking `max lb₁ lb₂` tightens
`Optimization.relativeOptimalityGap` against both individual lower bounds. -/
theorem relativeOptimalityGap_bestOfTwo_le {ub lb₁ lb₂ : ℝ} (hub : 0 < ub) :
    relativeOptimalityGap ub (max lb₁ lb₂) ≤
      min (relativeOptimalityGap ub lb₁) (relativeOptimalityGap ub lb₂) := by
  refine le_min ?_ ?_
  · simp only [relativeOptimalityGap_apply]
    exact div_le_div_of_nonneg_right (by linarith [le_max_left lb₁ lb₂]) hub.le
  · simp only [relativeOptimalityGap_apply]
    exact div_le_div_of_nonneg_right (by linarith [le_max_right lb₁ lb₂]) hub.le

end ClusterLowerBoundTheorems

end ScenarioClusterLowerBound

/-! ### 4. Fixed-first-stage scenario separability and optimality gap -/

section FixedFirstStageRecourse
variable {Ω Θ : Type*} {Ξ : Ω → Type*}

/-- Scenario separability of fixed-first-stage recourse minimization: if for each scenario `ω` the
recourse decision `ξStar ω` minimizes `f₂ ω` over `{y | Feas₂ ω θ y}`, and all weights are
nonnegative, then `ξStar` minimizes `ξ ↦ twoStageRecourseObj f₁ w f₂ θ ξ` over the joint recourse
set `{ξ | ∀ ω, Feas₂ ω θ (ξ ω)}`. -/
theorem isMinOn_twoStageRecourseObj_fixed_of_forall_isMinOn [Fintype Ω]
    {f₁ : Θ → ℝ} {w : Ω → ℝ} {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop} {θ : Θ} {ξStar : ∀ ω : Ω, Ξ ω}
    (hw : ∀ ω : Ω, 0 ≤ w ω)
    (hMin : ∀ ω : Ω, IsMinOn (f₂ ω) {y : Ξ ω | Feas₂ ω θ y} (ξStar ω)) :
    IsMinOn (fun ξ : ∀ ω : Ω, Ξ ω ↦ twoStageRecourseObj f₁ w f₂ θ ξ)
      {ξ : ∀ ω : Ω, Ξ ω | ∀ ω : Ω, Feas₂ ω θ (ξ ω)} ξStar := by
  intro ξ hξ
  simp only [twoStageRecourseObj_apply]
  exact add_le_add (le_refl _) (Finset.sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_left ((isMinOn_iff.mp (hMin ω)) (ξ ω) (hξ ω)) (hw ω))

/-- Pointwise fixed-first-stage lower bound from scenario-level lower bounds `z₂ ω`. -/
theorem twoStageRecourseObj_fixed_lb_of_forall_lb [Fintype Ω]
    {f₁ : Θ → ℝ} {w : Ω → ℝ} {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop} {θ : Θ} (z₂ : Ω → ℝ)
    (hw : ∀ ω : Ω, 0 ≤ w ω)
    (hz₂ : ∀ ω : Ω, ∀ y : Ξ ω, Feas₂ ω θ y → z₂ ω ≤ f₂ ω y)
    {ξ : ∀ ω : Ω, Ξ ω} (hξ : ∀ ω : Ω, Feas₂ ω θ (ξ ω)) :
    f₁ θ + ∑ ω : Ω, w ω * z₂ ω ≤ twoStageRecourseObj f₁ w f₂ θ ξ := by
  simp only [twoStageRecourseObj_apply]
  exact add_le_add (le_refl _)
    (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hz₂ ω (ξ ω) (hξ ω)) (hw ω))

/-- Exact infimal decomposition for fixed first-stage decision `θ`: under nonnegative weights and
nonempty, bounded-below scenario recourse sets, the infimal two-stage objective with fixed `θ`
equals `f₁ θ + ∑ ω, w ω * sInf (f₂ ω '' {y | Feas₂ ω θ y})`. -/
theorem twoStageRecourse_sInf_fixed_eq [Fintype Ω]
    {f₁ : Θ → ℝ} {w : Ω → ℝ} {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop} {θ : Θ}
    (hw : ∀ ω : Ω, 0 ≤ w ω)
    (hNe : ∀ ω : Ω, {y : Ξ ω | Feas₂ ω θ y}.Nonempty)
    (hBdd : ∀ ω : Ω, BddBelow (f₂ ω '' {y : Ξ ω | Feas₂ ω θ y})) :
    sInf ((fun ξ : ∀ ω : Ω, Ξ ω ↦ twoStageRecourseObj f₁ w f₂ θ ξ) ''
        {ξ : ∀ ω : Ω, Ξ ω | ∀ ω : Ω, Feas₂ ω θ (ξ ω)}) =
      f₁ θ + ∑ ω : Ω, w ω * sInf (f₂ ω '' {y : Ξ ω | Feas₂ ω θ y}) := by
  have hNeProd : {ξ : ∀ ω : Ω, Ξ ω | ∀ ω : Ω, Feas₂ ω θ (ξ ω)}.Nonempty :=
    ⟨fun ω ↦ (hNe ω).some, fun ω ↦ (hNe ω).some_mem⟩
  refine le_antisymm ?_ ?_
  · rcases isEmpty_or_nonempty Ω with hEmpty | hNonempty
    · let _ : IsEmpty Ω := hEmpty
      have hBddProd : BddBelow
          ((fun ξ : ∀ ω : Ω, Ξ ω ↦ twoStageRecourseObj f₁ w f₂ θ ξ) ''
            {ξ : ∀ ω : Ω, Ξ ω | ∀ ω : Ω, Feas₂ ω θ (ξ ω)}) :=
        ⟨f₁ θ, by rintro _ ⟨ξ, _, rfl⟩; simp [twoStageRecourseObj_apply]⟩
      have hLe := csInf_le hBddProd ⟨hNeProd.some, hNeProd.some_mem, rfl⟩
      simp [twoStageRecourseObj_apply]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hCardPos : (0 : ℝ) < (Fintype.card Ω : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hPick : ∀ ω : Ω, ∃ y : Ξ ω, Feas₂ ω θ y ∧
          f₂ ω y < sInf (f₂ ω '' {y' : Ξ ω | Feas₂ ω θ y'}) +
            ε / ((Fintype.card Ω : ℝ) * (w ω + 1)) := by
        intro ω
        have hDenPos : 0 < (Fintype.card Ω : ℝ) * (w ω + 1) := by positivity [hw ω]
        obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
          exists_lt_of_csInf_lt ((hNe ω).image _) (lt_add_of_pos_right _ (div_pos hε hDenPos))
        exact ⟨y, hy, hlt⟩
      let ξ : ∀ ω : Ω, Ξ ω := fun ω ↦ (hPick ω).choose
      have hBddProd : BddBelow
          ((fun ξ' : ∀ ω : Ω, Ξ ω ↦ twoStageRecourseObj f₁ w f₂ θ ξ') ''
            {ξ' : ∀ ω : Ω, Ξ ω | ∀ ω : Ω, Feas₂ ω θ (ξ' ω)}) := by
        refine ⟨f₁ θ + ∑ ω : Ω, w ω * sInf (f₂ ω '' {y : Ξ ω | Feas₂ ω θ y}), ?_⟩
        rintro _ ⟨ξ', hξ', rfl⟩
        exact twoStageRecourseObj_fixed_lb_of_forall_lb
          (fun ω ↦ sInf (f₂ ω '' {y : Ξ ω | Feas₂ ω θ y})) hw
          (fun ω y hy ↦ csInf_le (hBdd ω) ⟨y, hy, rfl⟩) hξ'
      have hInfLe :
          sInf ((fun ξ' : ∀ ω : Ω, Ξ ω ↦ twoStageRecourseObj f₁ w f₂ θ ξ') ''
              {ξ' : ∀ ω : Ω, Ξ ω | ∀ ω : Ω, Feas₂ ω θ (ξ' ω)}) ≤
            twoStageRecourseObj f₁ w f₂ θ ξ :=
        csInf_le hBddProd ⟨ξ, fun ω ↦ (hPick ω).choose_spec.1, rfl⟩
      have hTerm : ∀ ω : Ω,
          w ω * f₂ ω (ξ ω) ≤
            w ω * sInf (f₂ ω '' {y : Ξ ω | Feas₂ ω θ y}) + ε / (Fintype.card Ω : ℝ) := by
        intro ω
        have hW1 : 0 < w ω + 1 := by linarith [hw ω]
        have hMul := mul_le_mul_of_nonneg_left (hPick ω).choose_spec.2.le (hw ω)
        have hDiv : w ω * (ε / ((Fintype.card Ω : ℝ) * (w ω + 1))) ≤
            ε / (Fintype.card Ω : ℝ) := by
          have hLe1 : w ω / (w ω + 1) ≤ 1 := (div_le_one hW1).mpr (by linarith)
          have hEq : w ω * (ε / ((Fintype.card Ω : ℝ) * (w ω + 1))) =
              (w ω / (w ω + 1)) * (ε / (Fintype.card Ω : ℝ)) := by
            field_simp [hW1.ne', hCardPos.ne']
          rw [hEq]
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hLe1 (div_nonneg hε.le hCardPos.le)
        linarith [mul_add (w ω) (sInf (f₂ ω '' {y : Ξ ω | Feas₂ ω θ y}))
          (ε / ((Fintype.card Ω : ℝ) * (w ω + 1)))]
      have hSumLt :
          ∑ ω : Ω, w ω * f₂ ω (ξ ω) ≤
            (∑ ω : Ω, w ω * sInf (f₂ ω '' {y : Ξ ω | Feas₂ ω θ y})) + ε := by
        calc
          ∑ ω : Ω, w ω * f₂ ω (ξ ω)
              ≤ ∑ ω : Ω, (w ω * sInf (f₂ ω '' {y : Ξ ω | Feas₂ ω θ y}) +
                  ε / (Fintype.card Ω : ℝ)) := Finset.sum_le_sum fun ω _ ↦ hTerm ω
          _ = (∑ ω : Ω, w ω * sInf (f₂ ω '' {y : Ξ ω | Feas₂ ω θ y})) + ε := by
                rw [Finset.sum_add_distrib]
                simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hCardPos.ne']
      rw [twoStageRecourseObj_apply] at hInfLe
      linarith
  · refine le_csInf (hNeProd.image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact twoStageRecourseObj_fixed_lb_of_forall_lb
      (fun ω ↦ sInf (f₂ ω '' {y : Ξ ω | Feas₂ ω θ y})) hw
      (fun ω y hy ↦ csInf_le (hBdd ω) ⟨y, hy, rfl⟩) hξ

/-- Upper bound on the global two-stage optimal value from any globally feasible `(θ, ξ)`. -/
theorem twoStageRecourse_sInf_le_of_feasible [Fintype Ω]
    {F₁ : Set Θ} {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop}
    {f₁ : Θ → ℝ} {w : Ω → ℝ} {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    (hBdd : BddBelow
      ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦ twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
        twoStageFeasibleSet F₁ Feas₂))
    {θ : Θ} {ξ : ∀ ω : Ω, Ξ ω} (hFeas : TwoStageFeasible F₁ Feas₂ θ ξ) :
    sInf ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦ twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
        twoStageFeasibleSet F₁ Feas₂) ≤
      twoStageRecourseObj f₁ w f₂ θ ξ :=
  csInf_le hBdd ⟨(θ, ξ), (mem_twoStageFeasibleSet_iff).mpr hFeas, rfl⟩

/-- Support-pruned two-stage objective identity: when `f₁ θ = ∑ i : I, cost i θ` and
`cost i θ = 0` for all `i ∉ Ihat`, summing first-stage costs over `Ihat` equals
`twoStageRecourseObj f₁ w f₂ θ ξ`. -/
theorem twoStageRecourseObj_eq_of_sum_subset {I : Type*} [Fintype I] [Fintype Ω]
    {cost : I → Θ → ℝ} {Ihat : Finset I} {w : Ω → ℝ} {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {θ : Θ} {ξ : ∀ ω : Ω, Ξ ω} (hZero : ∀ i : I, i ∉ Ihat → cost i θ = 0) :
    twoStageRecourseObj (fun θ' ↦ ∑ i : I, cost i θ') w f₂ θ ξ =
      (∑ i ∈ Ihat, cost i θ) + ∑ ω : Ω, w ω * f₂ ω (ξ ω) := by
  rw [twoStageRecourseObj_apply,
    ← Finset.sum_subset (Finset.subset_univ Ihat) fun i _ hi ↦ hZero i hi]

/-- Relative optimality gap certification: whenever `lb ≤ optVal` and `0 < ub`, the true
relative gap against `optVal` is bounded above by `relativeOptimalityGap ub lb`. -/
theorem relativeOptimalityGap_twoStage_le {ub optVal lb : ℝ}
    (hub : 0 < ub) (hLb : lb ≤ optVal) :
    relativeOptimalityGap ub optVal ≤ relativeOptimalityGap ub lb := by
  simp only [relativeOptimalityGap_apply]
  exact div_le_div_of_nonneg_right (by linarith) hub.le

/-- End-to-end $\varepsilon$-optimality certificate for a feasible two-stage candidate `(θ, ξ)`
against a valid lower bound `lb`, bridging directly to
`PaperLib.Optimization.eps_optimal_of_relativeOptimalityGap_le`. -/
theorem eps_optimal_twoStage_of_cluster_lb [Fintype Ω]
    {F₁ : Set Θ} {Feas₂ : ∀ ω : Ω, Θ → Ξ ω → Prop}
    {f₁ : Θ → ℝ} {w : Ω → ℝ} {f₂ : ∀ ω : Ω, Ξ ω → ℝ}
    {θ : Θ} {ξ : ∀ ω : Ω, Ξ ω} {lb ε : ℝ}
    (hBdd : BddBelow
      ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦ twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
        twoStageFeasibleSet F₁ Feas₂))
    (hFeas : TwoStageFeasible F₁ Feas₂ θ ξ)
    (hPos : 0 < twoStageRecourseObj f₁ w f₂ θ ξ)
    (hLb : lb ≤ sInf ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦
        twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
      twoStageFeasibleSet F₁ Feas₂))
    (hGap : relativeOptimalityGap (twoStageRecourseObj f₁ w f₂ θ ξ) lb ≤ ε) :
    (1 - ε) * twoStageRecourseObj f₁ w f₂ θ ξ ≤
        sInf ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦ twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
          twoStageFeasibleSet F₁ Feas₂) ∧
      twoStageRecourseObj f₁ w f₂ θ ξ -
        sInf ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦ twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
          twoStageFeasibleSet F₁ Feas₂) ≤ ε * twoStageRecourseObj f₁ w f₂ θ ξ ∧
      0 ≤ twoStageRecourseObj f₁ w f₂ θ ξ -
        sInf ((fun p : Θ × (∀ ω : Ω, Ξ ω) ↦ twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
          twoStageFeasibleSet F₁ Feas₂) :=
  eps_optimal_of_relativeOptimalityGap_le hPos hLb
    (twoStageRecourse_sInf_le_of_feasible hBdd hFeas) hGap

end FixedFirstStageRecourse

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsProbWeights` and `IsScenarioDisjointCover` on
`Bool`. -/
theorem exists_nontrivial_isProbWeights_and_disjointCover :
    (∃ w : Bool → ℝ, IsProbWeights w ∧ w false ≠ w true) ∧
    (∃ w : Bool → ℝ, ¬ IsProbWeights w) ∧
    (∃ clusters : Bool → Finset Bool, IsScenarioDisjointCover clusters) ∧
    (∃ clusters : Bool → Finset Bool, ¬ IsScenarioDisjointCover clusters) := by
  refine ⟨⟨fun b ↦ if b then 1 / 4 else 3 / 4, ?_, by norm_num⟩,
    ⟨fun _ ↦ 1, fun h ↦ by have hs := h.sum_eq_one; simp at hs⟩,
    ⟨singletonPartition Bool, isScenarioDisjointCover_singletonPartition Bool⟩,
    ⟨fun _ ↦ {false}, fun h ↦ ?_⟩⟩
  · refine ⟨fun b ↦ by cases b <;> norm_num, ?_⟩
    simp only [Fintype.sum_bool]
    norm_num
  · obtain ⟨c, hc⟩ := h.exists_mem true
    simp at hc

/-- Strict nonanticipativity gap witness on `Bool` (`Ω = Bool`, uniform weights `1 / 2`):
for `θ ∈ {0, 1}`, `ξ ω ∈ {0, 1}` constrained by `θ ≤ ξ false` and `1 - θ ≤ ξ true` with recourse
cost `f₂ ω y = y` and zero first-stage cost, the singleton-cluster (Wait-and-See) relaxation
achieves `0`, whereas the nonanticipative two-stage optimal value is `1 / 2`. -/
theorem exists_binary_twoStage_waitAndSee_strict_gap :
    let w : Bool → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let F₁ : Set ℝ := {θ : ℝ | IsBinary θ}
    let Feas₂ : Bool → ℝ → ℝ → Prop := fun b θ y ↦
      IsBinary y ∧ (if b then 1 - θ ≤ y else θ ≤ y)
    let f₁ : ℝ → ℝ := fun _ ↦ 0
    let f₂ : Bool → ℝ → ℝ := fun _ y ↦ y
    let wsLB : ℝ := ∑ c : Bool, clusterWeight w (singletonPartition Bool) c *
      sInf ((fun p : ℝ × (∀ _ : Bool, ℝ) ↦
          clusterObj w (singletonPartition Bool) c f₁ f₂ p.1 p.2) ''
        clusterFeasibleSet (singletonPartition Bool c) F₁ Feas₂)
    let optVal : ℝ := sInf ((fun p : ℝ × (∀ _ : Bool, ℝ) ↦
        twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
      twoStageFeasibleSet F₁ Feas₂)
    IsProbWeights w ∧ wsLB = 0 ∧ optVal = 1 / 2 ∧ wsLB < optVal := by
  intro w F₁ Feas₂ f₁ f₂ wsLB optVal
  have hw : IsProbWeights w := by
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp only [w, Fintype.sum_bool]; norm_num
  have hCondSelf : ∀ c : Bool, condScenarioWeight w (singletonPartition Bool) c c = 1 := by
    intro c
    simp only [condScenarioWeight_apply, clusterWeight_apply, singletonPartition_apply,
      Finset.sum_singleton, w]
    norm_num
  have hClusterLB : ∀ c : Bool,
      sInf ((fun p : ℝ × (∀ _ : Bool, ℝ) ↦
          clusterObj w (singletonPartition Bool) c f₁ f₂ p.1 p.2) ''
        clusterFeasibleSet (singletonPartition Bool c) F₁ Feas₂) = 0 := by
    intro c
    have hNonneg : ∀ z ∈ (fun p : ℝ × (∀ _ : Bool, ℝ) ↦
        clusterObj w (singletonPartition Bool) c f₁ f₂ p.1 p.2) ''
        clusterFeasibleSet (singletonPartition Bool c) F₁ Feas₂, (0 : ℝ) ≤ z := by
      rintro _ ⟨⟨θ, ξ⟩, hFeas, rfl⟩
      have hF : ClusterFeasible (singletonPartition Bool c) F₁ Feas₂ θ ξ :=
        (mem_clusterFeasibleSet_iff).mp hFeas
      have hy : IsBinary (ξ c) := (hF.2 c (by simp [singletonPartition_apply])).1
      simp only [clusterObj_apply, singletonPartition_apply, Finset.sum_singleton,
        hCondSelf c, one_mul, zero_add, f₁, f₂]
      exact hy.nonneg
    let θ₀ : ℝ := if c then 1 else 0
    have hMem0 : (0 : ℝ) ∈ (fun p : ℝ × (∀ _ : Bool, ℝ) ↦
        clusterObj w (singletonPartition Bool) c f₁ f₂ p.1 p.2) ''
        clusterFeasibleSet (singletonPartition Bool c) F₁ Feas₂ := by
      refine ⟨(θ₀, fun _ ↦ 0), (mem_clusterFeasibleSet_iff).mpr ⟨?_, ?_⟩, ?_⟩
      · cases c <;> simp [F₁, θ₀]
      · intro ω hω
        rw [singletonPartition_apply] at hω
        obtain rfl : ω = c := Finset.mem_singleton.mp hω
        cases ω <;> simp [Feas₂, θ₀]
      · simp [clusterObj_apply, singletonPartition_apply, f₁, f₂]
    exact le_antisymm (csInf_le ⟨0, hNonneg⟩ hMem0) (le_csInf ⟨0, hMem0⟩ hNonneg)
  have hWsLB : wsLB = 0 := by
    dsimp only [wsLB]
    simp_rw [hClusterLB]
    simp
  have hOptGe : ∀ z ∈ (fun p : ℝ × (∀ _ : Bool, ℝ) ↦
      twoStageRecourseObj f₁ w f₂ p.1 p.2) '' twoStageFeasibleSet F₁ Feas₂, (1 / 2 : ℝ) ≤ z := by
    rintro _ ⟨⟨θ, ξ⟩, hFeas, rfl⟩
    have hF : TwoStageFeasible F₁ Feas₂ θ ξ := (mem_twoStageFeasibleSet_iff).mp hFeas
    have hFalse := hF.2 false
    have hTrue := hF.2 true
    simp only [Feas₂, Bool.false_eq_true, ↓reduceIte] at hFalse
    simp only [Feas₂, ↓reduceIte] at hTrue
    simp only [twoStageRecourseObj_apply, f₁, f₂, zero_add, Fintype.sum_bool, w]
    rcases (isBinary_iff θ).mp hF.1 with rfl | rfl
    · have h1 : (1 : ℝ) ≤ ξ true := by linarith [hTrue.2]
      have h0 : 0 ≤ ξ false := hFalse.1.nonneg
      linarith
    · have h1 : (1 : ℝ) ≤ ξ false := by linarith [hFalse.2]
      have h0 : 0 ≤ ξ true := hTrue.1.nonneg
      linarith
  have hMemHalf : (1 / 2 : ℝ) ∈ (fun p : ℝ × (∀ _ : Bool, ℝ) ↦
      twoStageRecourseObj f₁ w f₂ p.1 p.2) '' twoStageFeasibleSet F₁ Feas₂ := by
    refine ⟨(0, fun b ↦ if b then 1 else 0), (mem_twoStageFeasibleSet_iff).mpr ⟨?_, ?_⟩, ?_⟩
    · exact isBinary_zero
    · intro b; cases b <;> simp [Feas₂]
    · simp [twoStageRecourseObj_apply, f₁, f₂, w]
  have hOpt : optVal = 1 / 2 :=
    le_antisymm (csInf_le ⟨1 / 2, hOptGe⟩ hMemHalf) (le_csInf ⟨1 / 2, hMemHalf⟩ hOptGe)
  refine ⟨hw, hWsLB, hOpt, ?_⟩
  linarith

/-- Sharpness witness for subset-restricted first-stage cost domination on two scenarios and two
items (`Fin 2`): with uniform weights `1 / 2`, singleton clusters, `F₁ = {fun _ ↦ 1}`,
`activeSet c = {c}` (a nonempty proper subset of `Finset.univ`), and `cost i θ = -θ i`, each
cluster subproblem omits the negative inactive term `-1`, yielding `-1 = clusterLB > -2 = optVal`.
-/
theorem exists_negative_inactive_cost_clusterLB_gt_optVal :
    let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let F₁ : Set (Fin 2 → ℝ) := {fun _ ↦ 1}
    let activeSet : Fin 2 → Finset (Fin 2) := fun c ↦ {c}
    let cost : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i θ ↦ -θ i
    let f₁ : (Fin 2 → ℝ) → ℝ := fun θ ↦ ∑ i : Fin 2, cost i θ
    let f₁c : Fin 2 → (Fin 2 → ℝ) → ℝ := fun c θ ↦ ∑ i ∈ activeSet c, cost i θ
    let f₂ : Fin 2 → ℝ → ℝ := fun _ y ↦ y
    let Feas₂ : Fin 2 → (Fin 2 → ℝ) → ℝ → Prop := fun _ _ y ↦ y = 0
    let clusterLB : ℝ := ∑ c : Fin 2, clusterWeight w (singletonPartition (Fin 2)) c *
      sInf ((fun p : (Fin 2 → ℝ) × (∀ _ : Fin 2, ℝ) ↦
          clusterObj w (singletonPartition (Fin 2)) c (f₁c c) f₂ p.1 p.2) ''
        clusterFeasibleSet (singletonPartition (Fin 2) c) F₁ Feas₂)
    let optVal : ℝ := sInf ((fun p : (Fin 2 → ℝ) × (∀ _ : Fin 2, ℝ) ↦
        twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
      twoStageFeasibleSet F₁ Feas₂)
    IsProbWeights w ∧
      (∀ c : Fin 2, (activeSet c).Nonempty ∧ activeSet c ⊂ Finset.univ ∧
        cost (1 - c) (fun _ ↦ 1) < 0) ∧
      clusterLB = -1 ∧ optVal = -2 ∧ optVal < clusterLB := by
  intro w F₁ activeSet cost f₁ f₁c f₂ Feas₂ clusterLB optVal
  have hw : IsProbWeights w := ⟨fun _ ↦ by norm_num, by simp [w]⟩
  have hEach : ∀ c : Fin 2,
      sInf ((fun p : (Fin 2 → ℝ) × (∀ _ : Fin 2, ℝ) ↦
          clusterObj w (singletonPartition (Fin 2)) c (f₁c c) f₂ p.1 p.2) ''
        clusterFeasibleSet (singletonPartition (Fin 2) c) F₁ Feas₂) = -1 := by
    intro c
    have hSet : ((fun p : (Fin 2 → ℝ) × (∀ _ : Fin 2, ℝ) ↦
        clusterObj w (singletonPartition (Fin 2)) c (f₁c c) f₂ p.1 p.2) ''
        clusterFeasibleSet (singletonPartition (Fin 2) c) F₁ Feas₂) = {-1} := by
      ext z
      constructor
      · rintro ⟨⟨θ, ξ⟩, hFeas, rfl⟩
        rcases mem_clusterFeasibleSet_iff.mp hFeas with ⟨rfl, hξ⟩
        have hξc : ξ c = 0 := hξ c (by simp [singletonPartition_apply])
        simp [clusterObj_apply, singletonPartition_apply, f₁c, activeSet, cost, f₂, hξc]
      · rintro rfl
        exact ⟨(fun _ ↦ 1, fun _ ↦ 0),
          (mem_clusterFeasibleSet_iff).mpr ⟨rfl, fun _ _ ↦ rfl⟩,
          by simp [clusterObj_apply, singletonPartition_apply, f₁c, activeSet, cost, f₂]⟩
    rw [hSet, csInf_singleton]
  have hLB : clusterLB = -1 := by
    dsimp only [clusterLB]
    simp_rw [hEach, clusterWeight_apply, singletonPartition_apply, Finset.sum_singleton]
    simp [w]
  have hOpt : optVal = -2 := by
    dsimp only [optVal]
    have hSet : ((fun p : (Fin 2 → ℝ) × (∀ _ : Fin 2, ℝ) ↦
        twoStageRecourseObj f₁ w f₂ p.1 p.2) ''
        twoStageFeasibleSet F₁ Feas₂) = {-2} := by
      ext z
      constructor
      · rintro ⟨⟨θ, ξ⟩, hFeas, rfl⟩
        rcases mem_twoStageFeasibleSet_iff.mp hFeas with ⟨rfl, hξ⟩
        have hξ0 : ξ 0 = 0 := hξ 0
        have hξ1 : ξ 1 = 0 := hξ 1
        simp only [twoStageRecourseObj_apply, f₁, cost, f₂, Fin.sum_univ_two, hξ0, hξ1,
          mul_zero, add_zero]
        norm_num
      · rintro rfl
        refine ⟨(fun _ ↦ 1, fun _ ↦ 0),
          (mem_twoStageFeasibleSet_iff).mpr ⟨rfl, fun _ ↦ rfl⟩, ?_⟩
        simp only [twoStageRecourseObj_apply, f₁, cost, f₂, Fin.sum_univ_two, mul_zero, add_zero]
        norm_num
    rw [hSet, csInf_singleton]
  refine ⟨hw, fun c ↦ ⟨Finset.singleton_nonempty c, ?_, by norm_num [cost]⟩,
    hLB, hOpt, by linarith⟩
  fin_cases c <;> decide

end Witnesses

end Optimization
