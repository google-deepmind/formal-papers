module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Order.Partition.Coarsening
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Scenario-Partitioned Chance-Constrained Programming

Finite-support weighted joint chance constraints (JCCs) and their scenario-partitioned lower-bound
relaxations and upper-bound restrictions over `Finpartition (Finset.univ : Finset S)`:

1. **Subset feasible regions and scenario/part classification**:
   `ChanceConstrained.partFeasibleSet`, `ChanceConstrained.feasibleScenarios`,
   `ChanceConstrained.infeasibleScenarios`, `ChanceConstrained.feasibleParts`, and
   `ChanceConstrained.infeasibleParts`.
2. **Subset weights**: `ChanceConstrained.partMinWeight` and `ChanceConstrained.partSumWeight`.
3. **Weighted JCC and partitioned approximations**: `ChanceConstrained.IsWeightedJCCFeasible`,
   `ChanceConstrained.IsLowerPartitionFeasible`, and `ChanceConstrained.IsUpperPartitionFeasible`,
   with violated-mass and `Optimization.IsBinary` characterizations.
4. **Extended-real optimal values in `WithTop ℝ`**: `ChanceConstrained.weightedJCCVal`,
   `ChanceConstrained.lowerPartitionVal`, `ChanceConstrained.upperPartitionVal`, and
   `ChanceConstrained.subsetMinCost` (taking value `⊤` when infeasible).
5. **Relaxation, restriction, refinement, coarsening, and `⊥` exactness**: lower-bound relaxation
   and upper-bound restriction hierarchies, refinement/coarsening and `Finpartition.mergeParts`
   monotonicity, and exactness on the discrete singleton partition `⊥`.
6. **Equiprobable cardinality characterization**: `ChanceConstrained.uniformScenarioWeight` and
   floor-cardinality reformulations of JCC and lower-partition feasibility.
7. **Weighted quantile lower bound**: `ChanceConstrained.exists_le_mem_of_isWeightedJCCFeasible`,
   `ChanceConstrained.subsetMinCost_quantile_le_weightedJCCVal`, and
   `ChanceConstrained.le_weightedJCCVal_of_quantile_bound`
   (with concrete `Fin 3` witnesses and sharpness counterexamples in
   `PaperLib.Optimization.ChanceConstrained.PartitionWitnesses`).

## Main declarations

- `ChanceConstrained.partFeasibleSet`, `ChanceConstrained.feasibleScenarios`,
  `ChanceConstrained.infeasibleScenarios`, `ChanceConstrained.feasibleParts`,
  `ChanceConstrained.infeasibleParts`, `ChanceConstrained.card_feasibleParts_le_of_le`,
  `ChanceConstrained.card_feasibleParts_bot`, `ChanceConstrained.card_infeasibleParts_bot`.
- `ChanceConstrained.partMinWeight`, `ChanceConstrained.partSumWeight`,
  `ChanceConstrained.partMinWeight_eq_inf'_subparts`, `ChanceConstrained.sum_partSumWeight_parts`,
  `ChanceConstrained.sum_partMinWeight_parts_le`.
- `ChanceConstrained.IsWeightedJCCFeasible`, `ChanceConstrained.IsLowerPartitionFeasible`,
  `ChanceConstrained.IsUpperPartitionFeasible`,
  `ChanceConstrained.isWeightedJCCFeasible_iff_exists_binary`,
  `ChanceConstrained.isLowerPartitionFeasible_iff_exists_binary`,
  `ChanceConstrained.isUpperPartitionFeasible_iff_exists_binary`.
- `ChanceConstrained.weightedJCCVal`, `ChanceConstrained.lowerPartitionVal`,
  `ChanceConstrained.upperPartitionVal`, `ChanceConstrained.subsetMinCost`,
  `ChanceConstrained.le_lowerPartitionVal_iff`, `ChanceConstrained.subsetMinCost_mono_of_subset`.
- `ChanceConstrained.isLowerPartitionFeasible_of_isWeightedJCCFeasible`,
  `ChanceConstrained.lowerPartitionVal_le_weightedJCCVal`,
  `ChanceConstrained.isLowerPartitionFeasible_of_le`, `ChanceConstrained.lowerPartitionVal_anti`,
  `ChanceConstrained.isWeightedJCCFeasible_of_isUpperPartitionFeasible`,
  `ChanceConstrained.weightedJCCVal_le_upperPartitionVal`,
  `ChanceConstrained.isUpperPartitionFeasible_of_le`, `ChanceConstrained.upperPartitionVal_mono`,
  `ChanceConstrained.lowerPartitionVal_bot`, `ChanceConstrained.upperPartitionVal_bot`.
- `ChanceConstrained.uniformScenarioWeight`, `ChanceConstrained.isWeightedJCCFeasible_uniform_iff`,
  `ChanceConstrained.isLowerPartitionFeasible_uniform_iff`,
  `ChanceConstrained.isLowerPartitionFeasible_uniform_iff_card_feasibleParts`,
  `ChanceConstrained.isLowerPartitionFeasible_uniform_of_card_parts_le`.
- `ChanceConstrained.exists_le_mem_of_isWeightedJCCFeasible`,
  `ChanceConstrained.subsetMinCost_quantile_le_weightedJCCVal`,
  `ChanceConstrained.le_weightedJCCVal_of_quantile_bound`.

## References

* Marius Roland, Alexandre Forel, Thibaut Vidal, *Adaptive Partitioning for Chance-Constrained
  Problems with Finite Support*, arXiv:2312.13180 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace ChanceConstrained

/-! ### 1. Subset feasible regions and scenario/part classification -/

section SubsetFeasible

variable {S X : Type*}

/-- The joint feasible region of a scenario subset `B : Finset S`, defined as `⋂ s ∈ B, Xs s`. -/
def partFeasibleSet (Xs : S → Set X) (B : Finset S) : Set X :=
  ⋂ s ∈ B, Xs s

theorem partFeasibleSet_def (Xs : S → Set X) (B : Finset S) :
    partFeasibleSet Xs B = ⋂ s ∈ B, Xs s := rfl

@[simp, grind =]
theorem mem_partFeasibleSet_iff {Xs : S → Set X} {B : Finset S} {x : X} :
    x ∈ partFeasibleSet Xs B ↔ ∀ s ∈ B, x ∈ Xs s := by
  simp [partFeasibleSet]

@[simp]
theorem partFeasibleSet_empty (Xs : S → Set X) :
    partFeasibleSet Xs (∅ : Finset S) = Set.univ := by
  ext x; simp

@[simp]
theorem partFeasibleSet_singleton (Xs : S → Set X) (s : S) :
    partFeasibleSet Xs {s} = Xs s := by
  ext x; simp

@[simp]
theorem partFeasibleSet_union [DecidableEq S] (Xs : S → Set X) (B₁ B₂ : Finset S) :
    partFeasibleSet Xs (B₁ ∪ B₂) = partFeasibleSet Xs B₁ ∩ partFeasibleSet Xs B₂ := by
  ext x; simp [or_imp, forall_and]

/-- Enlarging a scenario subset shrinks its joint feasible region. -/
theorem partFeasibleSet_anti {Xs : S → Set X} {B₁ B₂ : Finset S} (hsub : B₁ ⊆ B₂) :
    partFeasibleSet Xs B₂ ⊆ partFeasibleSet Xs B₁ := fun _ hx ↦
  mem_partFeasibleSet_iff.mpr fun s hs ↦ mem_partFeasibleSet_iff.mp hx s (hsub hs)

/-- Under refinement `R ≤ P`, `x` satisfies `B ∈ P.parts` iff `x` satisfies every `C ∈ R.parts`
with `C ⊆ B`. -/
theorem mem_partFeasibleSet_iff_forall_subparts [DecidableEq S] {A : Finset S}
    {Xs : S → Set X} {P R : Finpartition A} (hRP : R ≤ P) {B : Finset S} (hB : B ∈ P.parts)
    {x : X} :
    x ∈ partFeasibleSet Xs B ↔ ∀ C ∈ R.parts, C ⊆ B → x ∈ partFeasibleSet Xs C := by
  refine ⟨fun hx C _ hCB ↦ partFeasibleSet_anti hCB hx, fun h ↦ mem_partFeasibleSet_iff.mpr ?_⟩
  intro s hs
  rw [← Finpartition.biUnion_filter_subset_eq_of_le hRP hB, Finset.mem_biUnion] at hs
  obtain ⟨C, hCf, hsC⟩ := hs
  obtain ⟨hCR, hCB⟩ := Finset.mem_filter.mp hCf
  exact mem_partFeasibleSet_iff.mp (h C hCR hCB) s hsC

end SubsetFeasible

section ScenarioClassification

variable {S X : Type*} [Fintype S]

/-- The finset of scenarios `s : S` satisfied by `x : X` (`x ∈ Xs s`). -/
noncomputable def feasibleScenarios (Xs : S → Set X) (x : X) : Finset S := by
  classical exact Finset.univ.filter fun s ↦ x ∈ Xs s

theorem feasibleScenarios_def (Xs : S → Set X) (x : X) :
    feasibleScenarios Xs x = (by classical exact Finset.univ.filter fun s ↦ x ∈ Xs s) := rfl

@[simp, grind =]
theorem mem_feasibleScenarios_iff {Xs : S → Set X} {x : X} {s : S} :
    s ∈ feasibleScenarios Xs x ↔ x ∈ Xs s := by
  classical simp [feasibleScenarios]

/-- The finset of scenarios `s : S` violated by `x : X` (`x ∉ Xs s`). -/
noncomputable def infeasibleScenarios (Xs : S → Set X) (x : X) : Finset S := by
  classical exact Finset.univ.filter fun s ↦ x ∉ Xs s

theorem infeasibleScenarios_def (Xs : S → Set X) (x : X) :
    infeasibleScenarios Xs x = (by classical exact Finset.univ.filter fun s ↦ x ∉ Xs s) := rfl

@[simp, grind =]
theorem mem_infeasibleScenarios_iff {Xs : S → Set X} {x : X} {s : S} :
    s ∈ infeasibleScenarios Xs x ↔ x ∉ Xs s := by
  classical simp [infeasibleScenarios]

/-- `feasibleScenarios Xs x` and `infeasibleScenarios Xs x` are disjoint. -/
theorem disjoint_feasibleScenarios_infeasibleScenarios (Xs : S → Set X) (x : X) :
    Disjoint (feasibleScenarios Xs x) (infeasibleScenarios Xs x) :=
  Finset.disjoint_left.mpr fun _ hs₁ hs₂ ↦
    (mem_infeasibleScenarios_iff.mp hs₂) (mem_feasibleScenarios_iff.mp hs₁)

/-- `feasibleScenarios Xs x` and `infeasibleScenarios Xs x` cover `Finset.univ`. -/
theorem feasibleScenarios_union_infeasibleScenarios [DecidableEq S] (Xs : S → Set X) (x : X) :
    feasibleScenarios Xs x ∪ infeasibleScenarios Xs x = Finset.univ := by
  ext s; simp [em]

/-- The counts of satisfied and violated scenarios sum to `Fintype.card S`. -/
theorem card_feasibleScenarios_add_card_infeasibleScenarios (Xs : S → Set X) (x : X) :
    #(feasibleScenarios Xs x) + #(infeasibleScenarios Xs x) = Fintype.card S := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_feasibleScenarios_infeasibleScenarios Xs x),
    feasibleScenarios_union_infeasibleScenarios, Finset.card_univ]

/-- Additive decomposition of `∑ s, p s` into satisfied and violated scenario weights. -/
theorem sum_feasibleScenarios_add_sum_infeasibleScenarios (Xs : S → Set X) (p : S → ℝ) (x : X) :
    ∑ s ∈ feasibleScenarios Xs x, p s + ∑ s ∈ infeasibleScenarios Xs x, p s = ∑ s, p s := by
  classical
  rw [← Finset.sum_union (disjoint_feasibleScenarios_infeasibleScenarios Xs x),
    feasibleScenarios_union_infeasibleScenarios]

end ScenarioClassification

section PartClassification

variable {S X : Type*} [DecidableEq S]

/-- The finset of blocks `B ∈ P.parts` jointly satisfied by `x` (`x ∈ partFeasibleSet Xs B`). -/
noncomputable def feasibleParts {A : Finset S} (Xs : S → Set X) (P : Finpartition A) (x : X) :
    Finset (Finset S) := by
  classical exact P.parts.filter fun B ↦ x ∈ partFeasibleSet Xs B

theorem feasibleParts_def {A : Finset S} (Xs : S → Set X) (P : Finpartition A) (x : X) :
    feasibleParts Xs P x =
      (by classical exact P.parts.filter fun B ↦ x ∈ partFeasibleSet Xs B) := rfl

@[simp, grind =]
theorem mem_feasibleParts_iff {A : Finset S} {Xs : S → Set X} {P : Finpartition A} {x : X}
    {B : Finset S} :
    B ∈ feasibleParts Xs P x ↔ B ∈ P.parts ∧ x ∈ partFeasibleSet Xs B := by
  classical simp [feasibleParts]

/-- The finset of blocks `B ∈ P.parts` violated by `x` (`x ∉ partFeasibleSet Xs B`). -/
noncomputable def infeasibleParts {A : Finset S} (Xs : S → Set X) (P : Finpartition A) (x : X) :
    Finset (Finset S) := by
  classical exact P.parts.filter fun B ↦ x ∉ partFeasibleSet Xs B

theorem infeasibleParts_def {A : Finset S} (Xs : S → Set X) (P : Finpartition A) (x : X) :
    infeasibleParts Xs P x =
      (by classical exact P.parts.filter fun B ↦ x ∉ partFeasibleSet Xs B) := rfl

@[simp, grind =]
theorem mem_infeasibleParts_iff {A : Finset S} {Xs : S → Set X} {P : Finpartition A} {x : X}
    {B : Finset S} :
    B ∈ infeasibleParts Xs P x ↔ B ∈ P.parts ∧ x ∉ partFeasibleSet Xs B := by
  classical simp [infeasibleParts]

/-- `feasibleParts Xs P x` and `infeasibleParts Xs P x` are disjoint. -/
theorem disjoint_feasibleParts_infeasibleParts {A : Finset S} (Xs : S → Set X)
    (P : Finpartition A) (x : X) :
    Disjoint (feasibleParts Xs P x) (infeasibleParts Xs P x) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_infeasibleParts_iff.mp h₂).2 (mem_feasibleParts_iff.mp h₁).2

/-- `feasibleParts Xs P x` and `infeasibleParts Xs P x` partition `P.parts`. -/
theorem feasibleParts_union_infeasibleParts {A : Finset S} (Xs : S → Set X) (P : Finpartition A)
    (x : X) :
    feasibleParts Xs P x ∪ infeasibleParts Xs P x = P.parts := by
  ext B
  by_cases hx : x ∈ partFeasibleSet Xs B <;>
    simp [mem_feasibleParts_iff, mem_infeasibleParts_iff, hx]

/-- The counts of satisfied and violated blocks sum to `#P.parts`. -/
theorem card_feasibleParts_add_card_infeasibleParts {A : Finset S} (Xs : S → Set X)
    (P : Finpartition A) (x : X) :
    #(feasibleParts Xs P x) + #(infeasibleParts Xs P x) = #P.parts := by
  rw [← Finset.card_union_of_disjoint (disjoint_feasibleParts_infeasibleParts Xs P x),
    feasibleParts_union_infeasibleParts]

/-- Additive decomposition of a block sum `∑ B ∈ P.parts, w B` into satisfied and violated
blocks. -/
theorem sum_feasibleParts_add_sum_infeasibleParts {A : Finset S} (Xs : S → Set X)
    (P : Finpartition A) (w : Finset S → ℝ) (x : X) :
    ∑ B ∈ feasibleParts Xs P x, w B + ∑ B ∈ infeasibleParts Xs P x, w B = ∑ B ∈ P.parts, w B := by
  rw [← Finset.sum_union (disjoint_feasibleParts_infeasibleParts Xs P x),
    feasibleParts_union_infeasibleParts]

/-- Refining a partition (`R ≤ P`) never decreases the number of satisfied blocks. -/
theorem card_feasibleParts_le_of_le {A : Finset S} {Xs : S → Set X} {P R : Finpartition A}
    (hRP : R ≤ P) (x : X) :
    #(feasibleParts Xs P x) ≤ #(feasibleParts Xs R x) := by
  have hex : ∀ B, B ∈ feasibleParts Xs P x → ∃ C ∈ feasibleParts Xs R x, C ⊆ B := by
    intro B hBf
    obtain ⟨hBP, hxB⟩ := mem_feasibleParts_iff.mp hBf
    obtain ⟨s, hsB⟩ := Finset.ne_empty_iff_nonempty.mp (P.ne_bot hBP)
    obtain ⟨C, hCR, hsC⟩ := R.exists_mem (P.le hBP hsB)
    obtain ⟨B', hB'P, hCB'⟩ := hRP hCR
    obtain rfl := P.eq_of_mem_parts hB'P hBP (hCB' hsC) hsB
    exact ⟨C, mem_feasibleParts_iff.mpr ⟨hCR, partFeasibleSet_anti hCB' hxB⟩, hCB'⟩
  classical
  let g : Finset S → Finset S :=
    fun B ↦ if hB : B ∈ feasibleParts Xs P x then (hex B hB).choose else ∅
  refine Finset.card_le_card_of_injOn g (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_)
  · have hb : B ∈ feasibleParts Xs P x := hB
    simp only [g, hb, ↓reduceDIte]
    exact (hex B hb).choose_spec.1
  · have hb₁ : B₁ ∈ feasibleParts Xs P x := hB₁
    have hb₂ : B₂ ∈ feasibleParts Xs P x := hB₂
    simp only [g, hb₁, hb₂, ↓reduceDIte] at heq
    have hC₁ := (hex B₁ hb₁).choose_spec
    have hC₂ := (hex B₂ hb₂).choose_spec
    obtain ⟨s, hs⟩ := Finset.ne_empty_iff_nonempty.mp (R.ne_bot (mem_feasibleParts_iff.mp hC₁.1).1)
    exact P.eq_of_mem_parts (mem_feasibleParts_iff.mp hb₁).1 (mem_feasibleParts_iff.mp hb₂).1
      (hC₁.2 hs) (hC₂.2 (heq ▸ hs))

/-- Under `⊥`, the satisfied blocks are the singletons of satisfied scenarios. -/
theorem image_singleton_feasibleScenarios [Fintype S] (Xs : S → Set X) (x : X) :
    (feasibleScenarios Xs x).image (fun s ↦ ({s} : Finset S)) =
      feasibleParts Xs (⊥ : Finpartition (Finset.univ : Finset S)) x := by
  ext B
  rw [Finset.mem_image, mem_feasibleParts_iff, Finpartition.mem_bot_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, Finset.mem_univ s, rfl⟩, by simpa using mem_feasibleScenarios_iff.mp hs⟩
  · rintro ⟨⟨s, -, rfl⟩, hxB⟩
    exact ⟨s, mem_feasibleScenarios_iff.mpr (by simpa using hxB), rfl⟩

/-- Under `⊥`, the violated blocks are the singletons of violated scenarios. -/
theorem image_singleton_infeasibleScenarios [Fintype S] (Xs : S → Set X) (x : X) :
    (infeasibleScenarios Xs x).image (fun s ↦ ({s} : Finset S)) =
      infeasibleParts Xs (⊥ : Finpartition (Finset.univ : Finset S)) x := by
  ext B
  rw [Finset.mem_image, mem_infeasibleParts_iff, Finpartition.mem_bot_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, Finset.mem_univ s, rfl⟩, by simpa using mem_infeasibleScenarios_iff.mp hs⟩
  · rintro ⟨⟨s, -, rfl⟩, hxB⟩
    exact ⟨s, mem_infeasibleScenarios_iff.mpr (by simpa using hxB), rfl⟩

/-- On `⊥`, the count of satisfied blocks equals the count of satisfied scenarios. -/
theorem card_feasibleParts_bot [Fintype S] (Xs : S → Set X) (x : X) :
    #(feasibleParts Xs (⊥ : Finpartition (Finset.univ : Finset S)) x) =
      #(feasibleScenarios Xs x) := by
  rw [← image_singleton_feasibleScenarios,
    Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_injective h]

/-- On `⊥`, the count of violated blocks equals the count of violated scenarios. -/
theorem card_infeasibleParts_bot [Fintype S] (Xs : S → Set X) (x : X) :
    #(infeasibleParts Xs (⊥ : Finpartition (Finset.univ : Finset S)) x) =
      #(infeasibleScenarios Xs x) := by
  rw [← image_singleton_infeasibleScenarios,
    Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_injective h]

end PartClassification

/-! ### 2. Subset weights (`partMinWeight`, `partSumWeight`) -/

section SubsetWeights

variable {S : Type*}

/-- Minimum scenario weight over `B : Finset S`, defaulting to `0` when `B = ∅`. -/
noncomputable def partMinWeight (p : S → ℝ) (B : Finset S) : ℝ :=
  if hB : B.Nonempty then B.inf' hB p else 0

theorem partMinWeight_def (p : S → ℝ) (B : Finset S) :
    partMinWeight p B = if hB : B.Nonempty then B.inf' hB p else 0 := rfl

theorem partMinWeight_of_nonempty {p : S → ℝ} {B : Finset S} (hB : B.Nonempty) :
    partMinWeight p B = B.inf' hB p :=
  dite_eq_left hB

@[simp]
theorem partMinWeight_empty (p : S → ℝ) : partMinWeight p (∅ : Finset S) = 0 :=
  dite_eq_right Finset.not_nonempty_empty

@[simp]
theorem partMinWeight_singleton (p : S → ℝ) (s : S) : partMinWeight p {s} = p s := by
  rw [partMinWeight_of_nonempty (Finset.singleton_nonempty s), Finset.inf'_singleton]

/-- `partMinWeight p B` bounds `p s` from below for every `s ∈ B`. -/
theorem partMinWeight_le_of_mem {p : S → ℝ} {B : Finset S} {s : S} (hs : s ∈ B) :
    partMinWeight p B ≤ p s := by
  rw [partMinWeight_of_nonempty ⟨s, hs⟩]
  exact Finset.inf'_le p hs

/-- On nonempty `B`, `c ≤ partMinWeight p B` iff `c ≤ p s` for all `s ∈ B`. -/
theorem le_partMinWeight_iff {p : S → ℝ} {B : Finset S} (hB : B.Nonempty) {c : ℝ} :
    c ≤ partMinWeight p B ↔ ∀ s ∈ B, c ≤ p s := by
  rw [partMinWeight_of_nonempty hB, Finset.le_inf'_iff]

/-- If `p` is nonnegative on `B`, then `0 ≤ partMinWeight p B`. -/
theorem partMinWeight_nonneg {p : S → ℝ} {B : Finset S} (hp : ∀ s ∈ B, 0 ≤ p s) :
    0 ≤ partMinWeight p B := by
  by_cases hB : B.Nonempty
  · exact (le_partMinWeight_iff hB).mpr hp
  · simp [partMinWeight_def, hB]

/-- Enlarging a nonempty subset `B₁ ⊆ B₂` decreases or preserves `partMinWeight`. -/
theorem partMinWeight_mono_of_subset {p : S → ℝ} {B₁ B₂ : Finset S} (hB₁ : B₁.Nonempty)
    (hsub : B₁ ⊆ B₂) :
    partMinWeight p B₂ ≤ partMinWeight p B₁ :=
  (le_partMinWeight_iff hB₁).mpr fun _ hs ↦ partMinWeight_le_of_mem (hsub hs)

/-- `#B • partMinWeight p B ≤ ∑ s ∈ B, p s`. -/
theorem card_nsmul_partMinWeight_le_sum (p : S → ℝ) (B : Finset S) :
    #B • partMinWeight p B ≤ ∑ s ∈ B, p s := by
  calc #B • partMinWeight p B = ∑ _s ∈ B, partMinWeight p B := (Finset.sum_const _).symm
    _ ≤ ∑ s ∈ B, p s := Finset.sum_le_sum fun _ hs ↦ partMinWeight_le_of_mem hs

/-- If `R ≤ P` and `B ∈ P.parts`, at least one block `C ∈ R.parts` satisfies `C ⊆ B`. -/
theorem subparts_nonempty_of_le [DecidableEq S] {A : Finset S} {P R : Finpartition A}
    (hRP : R ≤ P) {B : Finset S} (hB : B ∈ P.parts) :
    (R.parts.filter (· ⊆ B)).Nonempty := by
  obtain ⟨s, hsB⟩ := Finset.ne_empty_iff_nonempty.mp (P.ne_bot hB)
  rw [← Finpartition.biUnion_filter_subset_eq_of_le hRP hB, Finset.mem_biUnion] at hsB
  obtain ⟨C, hCf, -⟩ := hsB
  exact ⟨C, hCf⟩

/-- Under refinement `R ≤ P`, `partMinWeight p B` equals the minimum of `partMinWeight p C` over
subblocks `C ∈ R.parts` with `C ⊆ B`. -/
theorem partMinWeight_eq_inf'_subparts [DecidableEq S] {A : Finset S} {P R : Finpartition A}
    (hRP : R ≤ P) {B : Finset S} (hB : B ∈ P.parts) (p : S → ℝ) :
    partMinWeight p B =
      (R.parts.filter (· ⊆ B)).inf' (subparts_nonempty_of_le hRP hB) (partMinWeight p) := by
  refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun C hCf ↦ ?_) ?_
  · obtain ⟨hCR, hCB⟩ := Finset.mem_filter.mp hCf
    exact partMinWeight_mono_of_subset (Finset.ne_empty_iff_nonempty.mp (R.ne_bot hCR)) hCB
  · refine (le_partMinWeight_iff (Finset.ne_empty_iff_nonempty.mp (P.ne_bot hB))).mpr
      fun s hsB ↦ ?_
    rw [← Finpartition.biUnion_filter_subset_eq_of_le hRP hB, Finset.mem_biUnion] at hsB
    obtain ⟨C, hCf, hsC⟩ := hsB
    exact (Finset.inf'_le (partMinWeight p) hCf).trans (partMinWeight_le_of_mem hsC)

/-- Total scenario weight `∑ s ∈ B, p s` of a subset `B : Finset S`. -/
def partSumWeight (p : S → ℝ) (B : Finset S) : ℝ :=
  ∑ s ∈ B, p s

theorem partSumWeight_def (p : S → ℝ) (B : Finset S) :
    partSumWeight p B = ∑ s ∈ B, p s := rfl

@[simp, grind =]
theorem partSumWeight_apply (p : S → ℝ) (B : Finset S) :
    partSumWeight p B = ∑ s ∈ B, p s := rfl

theorem partSumWeight_empty (p : S → ℝ) : partSumWeight p (∅ : Finset S) = 0 := by simp

theorem partSumWeight_singleton (p : S → ℝ) (s : S) : partSumWeight p {s} = p s := by simp

/-- If `p` is nonnegative on `B`, then `0 ≤ partSumWeight p B`. -/
theorem partSumWeight_nonneg {p : S → ℝ} {B : Finset S} (hp : ∀ s ∈ B, 0 ≤ p s) :
    0 ≤ partSumWeight p B :=
  Finset.sum_nonneg hp

/-- Summing `partSumWeight p B` over all blocks of `P` recovers `∑ s, p s`. -/
theorem sum_partSumWeight_parts [Fintype S] [DecidableEq S]
    (P : Finpartition (Finset.univ : Finset S)) (p : S → ℝ) :
    ∑ B ∈ P.parts, partSumWeight p B = ∑ s, p s := by
  simp only [partSumWeight_apply]
  have hcov : P.parts.biUnion id = Finset.univ := by
    simpa only [Finset.sup_eq_biUnion] using P.sup_parts
  change ∑ B ∈ P.parts, ∑ s ∈ id B, p s = ∑ s ∈ Finset.univ, p s
  rw [← Finset.sum_biUnion P.supIndep.pairwiseDisjoint, hcov]

/-- For nonnegative weights on `B`, `partMinWeight p B ≤ partSumWeight p B`. -/
theorem partMinWeight_le_partSumWeight {p : S → ℝ} {B : Finset S} (hp : ∀ s ∈ B, 0 ≤ p s) :
    partMinWeight p B ≤ partSumWeight p B := by
  by_cases hB : B.Nonempty
  · obtain ⟨s, hs⟩ := hB
    exact (partMinWeight_le_of_mem hs).trans (Finset.single_le_sum hp hs)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, partMinWeight_empty, partSumWeight_empty]

/-- For `p ≥ 0`, `∑ B ∈ P.parts, partMinWeight p B ≤ ∑ s, p s`. -/
theorem sum_partMinWeight_parts_le [Fintype S] [DecidableEq S]
    (P : Finpartition (Finset.univ : Finset S)) {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) :
    ∑ B ∈ P.parts, partMinWeight p B ≤ ∑ s, p s :=
  (Finset.sum_le_sum fun _ _ ↦ partMinWeight_le_partSumWeight fun s _ ↦ hp s).trans_eq
    (sum_partSumWeight_parts P p)

end SubsetWeights

/-! ### 3. Weighted JCC and scenario-partitioned feasibility predicates -/

section FeasibilityPredicates

variable {S X : Type*} [Fintype S]

/-- Finite-support weighted JCC feasibility: `x ∈ Xset` and total satisfied scenario weight
is at least `1 - τ`. -/
def IsWeightedJCCFeasible (Xset : Set X) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ) (x : X) : Prop :=
  x ∈ Xset ∧ 1 - τ ≤ ∑ s ∈ feasibleScenarios Xs x, p s

theorem isWeightedJCCFeasible_def (Xset : Set X) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ) (x : X) :
    IsWeightedJCCFeasible Xset Xs p τ x ↔
      x ∈ Xset ∧ 1 - τ ≤ ∑ s ∈ feasibleScenarios Xs x, p s := Iff.rfl

@[simp, grind =]
theorem isWeightedJCCFeasible_iff {Xset : Set X} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ} {x : X} :
    IsWeightedJCCFeasible Xset Xs p τ x ↔
      x ∈ Xset ∧ 1 - τ ≤ ∑ s ∈ feasibleScenarios Xs x, p s := Iff.rfl

/-- When `∑ s, p s = 1`, `IsWeightedJCCFeasible` is equivalent to bounding violated mass by `τ`. -/
theorem isWeightedJCCFeasible_iff_sum_infeasibleScenarios_le {Xset : Set X} {Xs : S → Set X}
    {p : S → ℝ} (hsum : ∑ s, p s = 1) {τ : ℝ} {x : X} :
    IsWeightedJCCFeasible Xset Xs p τ x ↔
      x ∈ Xset ∧ ∑ s ∈ infeasibleScenarios Xs x, p s ≤ τ := by
  have hsplit := sum_feasibleScenarios_add_sum_infeasibleScenarios Xs p x
  rw [hsum] at hsplit
  rw [isWeightedJCCFeasible_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact binary-indicator characterization of `IsWeightedJCCFeasible`. -/
theorem isWeightedJCCFeasible_iff_exists_binary {Xset : Set X} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {x : X} :
    IsWeightedJCCFeasible Xset Xs p τ x ↔
      x ∈ Xset ∧ ∃ z : S → ℝ, (∀ s, Optimization.IsBinary (z s)) ∧
        (∀ s, z s = 1 ↔ x ∈ Xs s) ∧ 1 - τ ≤ ∑ s, p s * z s := by
  classical
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, ?_⟩
  · refine ⟨fun s ↦ if x ∈ Xs s then 1 else 0, fun s ↦ Optimization.isBinary_ite _,
      fun s ↦ by dsimp; split_ifs with hxs <;> simp [hxs], ?_⟩
    have heq : (∑ s, p s * if x ∈ Xs s then (1 : ℝ) else 0) =
        ∑ s ∈ feasibleScenarios Xs x, p s := by
      simp [feasibleScenarios_def, mul_ite, Finset.sum_filter]
    rwa [heq]
  · rintro ⟨z, hz_bin, hz_iff, hsum⟩
    have heq : ∑ s, p s * z s = ∑ s ∈ feasibleScenarios Xs x, p s := by
      have hfilt : feasibleScenarios Xs x = Finset.univ.filter (fun s ↦ x ∈ Xs s) := by
        ext s; simp
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hxs : x ∈ Xs s
      · simp [hxs, (hz_iff s).mpr hxs]
      · have hz0 : z s = 0 := (hz_bin s).eq_zero_of_ne_one fun h1 ↦ hxs ((hz_iff s).mp h1)
        simp [hxs, hz0]
    rwa [← heq]

/-- Relaxed binary-indicator characterization of `IsWeightedJCCFeasible` for `p ≥ 0`. -/
theorem isWeightedJCCFeasible_iff_exists_binary_relaxed {Xset : Set X} {Xs : S → Set X}
    {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {τ : ℝ} {x : X} :
    IsWeightedJCCFeasible Xset Xs p τ x ↔
      x ∈ Xset ∧ ∃ z : S → ℝ, (∀ s, Optimization.IsBinary (z s)) ∧
        (∀ s, z s = 1 → x ∈ Xs s) ∧ 1 - τ ≤ ∑ s, p s * z s := by
  refine ⟨fun h ↦ ?_, fun ⟨hxX, z, hz_bin, hz_imp, hsum⟩ ↦ ⟨hxX, ?_⟩⟩
  · obtain ⟨hxX, z, hz_bin, hz_iff, hsum⟩ := isWeightedJCCFeasible_iff_exists_binary.mp h
    exact ⟨hxX, z, hz_bin, fun s h1 ↦ (hz_iff s).mp h1, hsum⟩
  · classical
    refine hsum.trans ?_
    have hfilt : feasibleScenarios Xs x = Finset.univ.filter (fun s ↦ x ∈ Xs s) := by
      ext s; simp
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rcases hz_bin s with hz0 | hz1
    · rw [hz0, mul_zero]
      split_ifs <;> [exact hp s; exact le_rfl]
    · rw [hz1, mul_one, ite_eq_left (hz_imp s hz1)]

section PartitionPredicates

variable [DecidableEq S]

/-- Lower-bound scenario-partitioned feasibility on `P : Finpartition (Finset.univ : Finset S)`. -/
def IsLowerPartitionFeasible (Xset : Set X) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) : Prop :=
  x ∈ Xset ∧
    ∑ B ∈ P.parts, partMinWeight p B - τ ≤ ∑ B ∈ feasibleParts Xs P x, partMinWeight p B

theorem isLowerPartitionFeasible_def (Xset : Set X) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) :
    IsLowerPartitionFeasible Xset Xs p τ P x ↔
      x ∈ Xset ∧
        ∑ B ∈ P.parts, partMinWeight p B - τ ≤
          ∑ B ∈ feasibleParts Xs P x, partMinWeight p B := Iff.rfl

@[simp, grind =]
theorem isLowerPartitionFeasible_iff {Xset : Set X} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsLowerPartitionFeasible Xset Xs p τ P x ↔
      x ∈ Xset ∧
        ∑ B ∈ P.parts, partMinWeight p B - τ ≤
          ∑ B ∈ feasibleParts Xs P x, partMinWeight p B := Iff.rfl

/-- Reformulation of `IsLowerPartitionFeasible` via violated blocks `infeasibleParts Xs P x`. -/
theorem isLowerPartitionFeasible_iff_sum_infeasibleParts_le {Xset : Set X} {Xs : S → Set X}
    {p : S → ℝ} {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsLowerPartitionFeasible Xset Xs p τ P x ↔
      x ∈ Xset ∧ ∑ B ∈ infeasibleParts Xs P x, partMinWeight p B ≤ τ := by
  have hsplit := sum_feasibleParts_add_sum_infeasibleParts Xs P (partMinWeight p) x
  rw [isLowerPartitionFeasible_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma sum_parts_mul_eq_sum_feasibleParts (Xs : S → Set X)
    (P : Finpartition (Finset.univ : Finset S)) (w : Finset S → ℝ) (x : X) {y : Finset S → ℝ}
    (hy_bin : ∀ B ∈ P.parts, Optimization.IsBinary (y B))
    (hy_iff : ∀ B ∈ P.parts, y B = 1 ↔ x ∈ partFeasibleSet Xs B) :
    ∑ B ∈ P.parts, w B * y B = ∑ B ∈ feasibleParts Xs P x, w B := by
  classical
  have hfilt : feasibleParts Xs P x = P.parts.filter (fun B ↦ x ∈ partFeasibleSet Xs B) := by
    ext B; simp
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  by_cases hxB : x ∈ partFeasibleSet Xs B
  · simp [hxB, (hy_iff B hB).mpr hxB]
  · have hy0 : y B = 0 := (hy_bin B hB).eq_zero_of_ne_one fun h1 ↦ hxB ((hy_iff B hB).mp h1)
    simp [hxB, hy0]

private lemma sum_parts_mul_le_sum_feasibleParts (Xs : S → Set X)
    (P : Finpartition (Finset.univ : Finset S)) {w : Finset S → ℝ}
    (hw : ∀ B ∈ P.parts, 0 ≤ w B) (x : X) {y : Finset S → ℝ}
    (hy_bin : ∀ B ∈ P.parts, Optimization.IsBinary (y B))
    (hy_imp : ∀ B ∈ P.parts, y B = 1 → x ∈ partFeasibleSet Xs B) :
    ∑ B ∈ P.parts, w B * y B ≤ ∑ B ∈ feasibleParts Xs P x, w B := by
  classical
  have hfilt : feasibleParts Xs P x = P.parts.filter (fun B ↦ x ∈ partFeasibleSet Xs B) := by
    ext B; simp
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_le_sum fun B hB ↦ ?_
  rcases hy_bin B hB with hy0 | hy1
  · rw [hy0, mul_zero]
    split_ifs <;> [exact hw B hB; exact le_rfl]
  · rw [hy1, mul_one, ite_eq_left (hy_imp B hB hy1)]

/-- Exact binary-indicator characterization of `IsLowerPartitionFeasible`. -/
theorem isLowerPartitionFeasible_iff_exists_binary {Xset : Set X} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsLowerPartitionFeasible Xset Xs p τ P x ↔
      x ∈ Xset ∧ ∃ y : Finset S → ℝ, (∀ B ∈ P.parts, Optimization.IsBinary (y B)) ∧
        (∀ B ∈ P.parts, y B = 1 ↔ x ∈ partFeasibleSet Xs B) ∧
        ∑ B ∈ P.parts, partMinWeight p B - τ ≤ ∑ B ∈ P.parts, partMinWeight p B * y B := by
  classical
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨y, hy_bin, hy_iff, hsum⟩ ↦ ?_⟩
  · let y : Finset S → ℝ := fun B ↦ if x ∈ partFeasibleSet Xs B then 1 else 0
    have hy_bin : ∀ B ∈ P.parts, Optimization.IsBinary (y B) :=
      fun _ _ ↦ Optimization.isBinary_ite _
    have hy_iff : ∀ B ∈ P.parts, y B = 1 ↔ x ∈ partFeasibleSet Xs B := fun B _ ↦ by
      dsimp [y]; split_ifs with hxB <;> simp [hxB]
    refine ⟨y, hy_bin, hy_iff, ?_⟩
    rwa [sum_parts_mul_eq_sum_feasibleParts Xs P (partMinWeight p) x hy_bin hy_iff]
  · rwa [← sum_parts_mul_eq_sum_feasibleParts Xs P (partMinWeight p) x hy_bin hy_iff]

/-- Relaxed binary-indicator characterization of `IsLowerPartitionFeasible` for `p ≥ 0`. -/
theorem isLowerPartitionFeasible_iff_exists_binary_relaxed {Xset : Set X} {Xs : S → Set X}
    {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsLowerPartitionFeasible Xset Xs p τ P x ↔
      x ∈ Xset ∧ ∃ y : Finset S → ℝ, (∀ B ∈ P.parts, Optimization.IsBinary (y B)) ∧
        (∀ B ∈ P.parts, y B = 1 → x ∈ partFeasibleSet Xs B) ∧
        ∑ B ∈ P.parts, partMinWeight p B - τ ≤ ∑ B ∈ P.parts, partMinWeight p B * y B := by
  refine ⟨fun h ↦ ?_, fun ⟨hxX, y, hy_bin, hy_imp, hsum⟩ ↦ ⟨hxX, ?_⟩⟩
  · obtain ⟨hxX, y, hy_bin, hy_iff, hsum⟩ := isLowerPartitionFeasible_iff_exists_binary.mp h
    exact ⟨hxX, y, hy_bin, fun B hB h1 ↦ (hy_iff B hB).mp h1, hsum⟩
  · exact hsum.trans (sum_parts_mul_le_sum_feasibleParts Xs P
      (fun B _ ↦ partMinWeight_nonneg fun s _ ↦ hp s) x hy_bin hy_imp)

/-- Upper-bound scenario-partitioned feasibility on `P : Finpartition (Finset.univ : Finset S)`. -/
def IsUpperPartitionFeasible (Xset : Set X) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) : Prop :=
  x ∈ Xset ∧ 1 - τ ≤ ∑ B ∈ feasibleParts Xs P x, partSumWeight p B

theorem isUpperPartitionFeasible_def (Xset : Set X) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) :
    IsUpperPartitionFeasible Xset Xs p τ P x ↔
      x ∈ Xset ∧ 1 - τ ≤ ∑ B ∈ feasibleParts Xs P x, partSumWeight p B := Iff.rfl

@[simp, grind =]
theorem isUpperPartitionFeasible_iff {Xset : Set X} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsUpperPartitionFeasible Xset Xs p τ P x ↔
      x ∈ Xset ∧ 1 - τ ≤ ∑ B ∈ feasibleParts Xs P x, partSumWeight p B := Iff.rfl

/-- When `∑ s, p s = 1`, `IsUpperPartitionFeasible` bounds violated block weight by `τ`. -/
theorem isUpperPartitionFeasible_iff_sum_infeasibleParts_le {Xset : Set X} {Xs : S → Set X}
    {p : S → ℝ} (hsum : ∑ s, p s = 1) {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)}
    {x : X} :
    IsUpperPartitionFeasible Xset Xs p τ P x ↔
      x ∈ Xset ∧ ∑ B ∈ infeasibleParts Xs P x, partSumWeight p B ≤ τ := by
  have hsplit := sum_feasibleParts_add_sum_infeasibleParts Xs P (partSumWeight p) x
  rw [sum_partSumWeight_parts P p, hsum] at hsplit
  rw [isUpperPartitionFeasible_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact binary-indicator characterization of `IsUpperPartitionFeasible`. -/
theorem isUpperPartitionFeasible_iff_exists_binary {Xset : Set X} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsUpperPartitionFeasible Xset Xs p τ P x ↔
      x ∈ Xset ∧ ∃ y : Finset S → ℝ, (∀ B ∈ P.parts, Optimization.IsBinary (y B)) ∧
        (∀ B ∈ P.parts, y B = 1 ↔ x ∈ partFeasibleSet Xs B) ∧
        1 - τ ≤ ∑ B ∈ P.parts, partSumWeight p B * y B := by
  classical
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨y, hy_bin, hy_iff, hsum⟩ ↦ ?_⟩
  · let y : Finset S → ℝ := fun B ↦ if x ∈ partFeasibleSet Xs B then 1 else 0
    have hy_bin : ∀ B ∈ P.parts, Optimization.IsBinary (y B) :=
      fun _ _ ↦ Optimization.isBinary_ite _
    have hy_iff : ∀ B ∈ P.parts, y B = 1 ↔ x ∈ partFeasibleSet Xs B := fun B _ ↦ by
      dsimp [y]; split_ifs with hxB <;> simp [hxB]
    refine ⟨y, hy_bin, hy_iff, ?_⟩
    rwa [sum_parts_mul_eq_sum_feasibleParts Xs P (partSumWeight p) x hy_bin hy_iff]
  · rwa [← sum_parts_mul_eq_sum_feasibleParts Xs P (partSumWeight p) x hy_bin hy_iff]

/-- Relaxed binary-indicator characterization of `IsUpperPartitionFeasible` for `p ≥ 0`. -/
theorem isUpperPartitionFeasible_iff_exists_binary_relaxed {Xset : Set X} {Xs : S → Set X}
    {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsUpperPartitionFeasible Xset Xs p τ P x ↔
      x ∈ Xset ∧ ∃ y : Finset S → ℝ, (∀ B ∈ P.parts, Optimization.IsBinary (y B)) ∧
        (∀ B ∈ P.parts, y B = 1 → x ∈ partFeasibleSet Xs B) ∧
        1 - τ ≤ ∑ B ∈ P.parts, partSumWeight p B * y B := by
  refine ⟨fun h ↦ ?_, fun ⟨hxX, y, hy_bin, hy_imp, hsum⟩ ↦ ⟨hxX, ?_⟩⟩
  · obtain ⟨hxX, y, hy_bin, hy_iff, hsum⟩ := isUpperPartitionFeasible_iff_exists_binary.mp h
    exact ⟨hxX, y, hy_bin, fun B hB h1 ↦ (hy_iff B hB).mp h1, hsum⟩
  · exact hsum.trans (sum_parts_mul_le_sum_feasibleParts Xs P
      (fun B _ ↦ partSumWeight_nonneg fun s _ ↦ hp s) x hy_bin hy_imp)

end PartitionPredicates

end FeasibilityPredicates

/-! ### 4. Extended-real optimal values in `WithTop ℝ` and subset minimum cost -/

section OptimalValues

variable {S X : Type*}

private lemma bddBelow_coe_image_of_bddBelow {T : Set X} {f : X → ℝ} (hbdd : BddBelow (f '' T)) :
    BddBelow ((fun x ↦ (f x : WithTop ℝ)) '' T) := by
  obtain ⟨c, hc⟩ := hbdd
  refine ⟨(c : WithTop ℝ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact WithTop.coe_le_coe.mpr (hc ⟨x, hx, rfl⟩)

private lemma sInf_coe_image_le_of_mem {T : Set X} {f : X → ℝ} (hbdd : BddBelow (f '' T)) {x : X}
    (hx : x ∈ T) :
    sInf ((fun y ↦ (f y : WithTop ℝ)) '' T) ≤ (f x : WithTop ℝ) :=
  (WithTop.isGLB_sInf' (bddBelow_coe_image_of_bddBelow hbdd)).1 ⟨x, hx, rfl⟩

private lemma le_sInf_coe_image {T : Set X} {f : X → ℝ} {v : WithTop ℝ}
    (h : ∀ x ∈ T, v ≤ (f x : WithTop ℝ)) :
    v ≤ sInf ((fun x ↦ (f x : WithTop ℝ)) '' T) := by
  cases v with
  | top =>
    have hempty : ((fun x ↦ (f x : WithTop ℝ)) '' T) = ∅ := by
      ext y
      simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, -⟩
      exact WithTop.coe_ne_top (WithTop.top_le_iff.mp (h x hx))
    rw [hempty, WithTop.sInf_empty]
  | coe c =>
    have hlow : (c : WithTop ℝ) ∈ lowerBounds ((fun x ↦ (f x : WithTop ℝ)) '' T) := by
      rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    exact (WithTop.isGLB_sInf' ⟨(c : WithTop ℝ), hlow⟩).2 hlow

private lemma le_sInf_coe_image_iff {T : Set X} {f : X → ℝ} (hbdd : BddBelow (f '' T))
    {v : WithTop ℝ} :
    v ≤ sInf ((fun x ↦ (f x : WithTop ℝ)) '' T) ↔ ∀ x ∈ T, v ≤ (f x : WithTop ℝ) :=
  ⟨fun hv _ hy ↦ hv.trans (sInf_coe_image_le_of_mem hbdd hy), le_sInf_coe_image⟩

private lemma sInf_coe_image_eq_coe_of_isMin {T : Set X} {f : X → ℝ} {x : X} (hx : x ∈ T)
    (hmin : ∀ y ∈ T, f x ≤ f y) :
    sInf ((fun y ↦ (f y : WithTop ℝ)) '' T) = (f x : WithTop ℝ) := by
  have hbdd : BddBelow (f '' T) := by
    refine ⟨f x, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmin y hy
  exact le_antisymm (sInf_coe_image_le_of_mem hbdd hx)
    (le_sInf_coe_image fun y hy ↦ WithTop.coe_le_coe.mpr (hmin y hy))

private lemma sInf_coe_image_anti {T₁ T₂ : Set X} {f : X → ℝ} (hsub : T₂ ⊆ T₁)
    (hbdd : BddBelow (f '' T₁)) :
    sInf ((fun x ↦ (f x : WithTop ℝ)) '' T₁) ≤ sInf ((fun x ↦ (f x : WithTop ℝ)) '' T₂) :=
  le_sInf_coe_image fun _ hx ↦ sInf_coe_image_le_of_mem hbdd (hsub hx)

/-- Minimum objective value of `f` over `Xset ∩ partFeasibleSet Xs B` in `WithTop ℝ`. -/
noncomputable def subsetMinCost (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (B : Finset S) :
    WithTop ℝ :=
  sInf ((fun x ↦ (f x : WithTop ℝ)) '' (Xset ∩ partFeasibleSet Xs B))

theorem subsetMinCost_def (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (B : Finset S) :
    subsetMinCost Xset f Xs B =
      sInf ((fun x ↦ (f x : WithTop ℝ)) '' (Xset ∩ partFeasibleSet Xs B)) := rfl

/-- Any `x ∈ Xset ∩ partFeasibleSet Xs B` bounds `subsetMinCost` from above under `BddBelow`. -/
theorem subsetMinCost_le_of_mem {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {B : Finset S}
    (hbdd : BddBelow (f '' (Xset ∩ partFeasibleSet Xs B))) {x : X} (hxX : x ∈ Xset)
    (hxB : x ∈ partFeasibleSet Xs B) :
    subsetMinCost Xset f Xs B ≤ (f x : WithTop ℝ) :=
  sInf_coe_image_le_of_mem hbdd ⟨hxX, hxB⟩

/-- Greatest-lower-bound introduction rule for `subsetMinCost`. -/
theorem le_subsetMinCost {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {B : Finset S}
    {v : WithTop ℝ} (h : ∀ x ∈ Xset, x ∈ partFeasibleSet Xs B → v ≤ (f x : WithTop ℝ)) :
    v ≤ subsetMinCost Xset f Xs B :=
  le_sInf_coe_image (T := Xset ∩ partFeasibleSet Xs B) fun x hx ↦ h x hx.1 hx.2

/-- Characterization of lower bounds on `subsetMinCost` under `BddBelow`. -/
theorem le_subsetMinCost_iff {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {B : Finset S}
    (hbdd : BddBelow (f '' (Xset ∩ partFeasibleSet Xs B))) {v : WithTop ℝ} :
    v ≤ subsetMinCost Xset f Xs B ↔
      ∀ x ∈ Xset, x ∈ partFeasibleSet Xs B → v ≤ (f x : WithTop ℝ) := by
  rw [subsetMinCost_def, le_sInf_coe_image_iff hbdd]
  exact ⟨fun h x hxX hxB ↦ h x ⟨hxX, hxB⟩, fun h x hx ↦ h x hx.1 hx.2⟩

/-- Attained-minimizer evaluation of `subsetMinCost`. -/
theorem subsetMinCost_eq_coe_of_isMin {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {B : Finset S}
    {x : X} (hxX : x ∈ Xset) (hxB : x ∈ partFeasibleSet Xs B)
    (hmin : ∀ y ∈ Xset, y ∈ partFeasibleSet Xs B → f x ≤ f y) :
    subsetMinCost Xset f Xs B = (f x : WithTop ℝ) :=
  sInf_coe_image_eq_coe_of_isMin (T := Xset ∩ partFeasibleSet Xs B) ⟨hxX, hxB⟩
    fun y hy ↦ hmin y hy.1 hy.2

/-- Enlarging `B₁ ⊆ B₂` increases `subsetMinCost` under boundedness below on `B₁`. -/
theorem subsetMinCost_mono_of_subset {Xset : Set X} {f : X → ℝ} {Xs : S → Set X}
    {B₁ B₂ : Finset S} (hsub : B₁ ⊆ B₂)
    (hbdd : BddBelow (f '' (Xset ∩ partFeasibleSet Xs B₁))) :
    subsetMinCost Xset f Xs B₁ ≤ subsetMinCost Xset f Xs B₂ :=
  sInf_coe_image_anti (Set.inter_subset_inter_right Xset (partFeasibleSet_anti hsub)) hbdd

section FintypeOptimalValues

variable [Fintype S]

/-- Infimal optimal value of the finite-support weighted JCC problem in `WithTop ℝ`. -/
noncomputable def weightedJCCVal (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ)
    (τ : ℝ) : WithTop ℝ :=
  sInf ((fun x ↦ (f x : WithTop ℝ)) '' {x | IsWeightedJCCFeasible Xset Xs p τ x})

theorem weightedJCCVal_def (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ) :
    weightedJCCVal Xset f Xs p τ =
      sInf ((fun x ↦ (f x : WithTop ℝ)) '' {x | IsWeightedJCCFeasible Xset Xs p τ x}) := rfl

/-- Every JCC-feasible decision bounds `weightedJCCVal` from above under `BddBelow`. -/
theorem weightedJCCVal_le_of_feasible {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} (hbdd : BddBelow (f '' {x | IsWeightedJCCFeasible Xset Xs p τ x})) {x : X}
    (hx : IsWeightedJCCFeasible Xset Xs p τ x) :
    weightedJCCVal Xset f Xs p τ ≤ (f x : WithTop ℝ) :=
  sInf_coe_image_le_of_mem hbdd hx

/-- Unconditional greatest-lower-bound introduction rule for `weightedJCCVal`. -/
theorem le_weightedJCCVal {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {v : WithTop ℝ} (h : ∀ x, IsWeightedJCCFeasible Xset Xs p τ x → v ≤ (f x : WithTop ℝ)) :
    v ≤ weightedJCCVal Xset f Xs p τ :=
  le_sInf_coe_image (T := {x | IsWeightedJCCFeasible Xset Xs p τ x}) h

/-- Characterization of lower bounds on `weightedJCCVal` under `BddBelow`. -/
theorem le_weightedJCCVal_iff {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    (hbdd : BddBelow (f '' {x | IsWeightedJCCFeasible Xset Xs p τ x})) {v : WithTop ℝ} :
    v ≤ weightedJCCVal Xset f Xs p τ ↔
      ∀ x, IsWeightedJCCFeasible Xset Xs p τ x → v ≤ (f x : WithTop ℝ) :=
  le_sInf_coe_image_iff hbdd

/-- Attained-minimizer evaluation of `weightedJCCVal`. -/
theorem weightedJCCVal_eq_coe_of_isMin {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {x : X} (hx : IsWeightedJCCFeasible Xset Xs p τ x)
    (hmin : ∀ y, IsWeightedJCCFeasible Xset Xs p τ y → f x ≤ f y) :
    weightedJCCVal Xset f Xs p τ = (f x : WithTop ℝ) :=
  sInf_coe_image_eq_coe_of_isMin (T := {y | IsWeightedJCCFeasible Xset Xs p τ y}) hx hmin

section PartitionOptimalValues

variable [DecidableEq S]

/-- Infimal optimal value of the lower-bound scenario-partitioned problem in `WithTop ℝ`. -/
noncomputable def lowerPartitionVal (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ)
    (τ : ℝ) (P : Finpartition (Finset.univ : Finset S)) : WithTop ℝ :=
  sInf ((fun x ↦ (f x : WithTop ℝ)) '' {x | IsLowerPartitionFeasible Xset Xs p τ P x})

theorem lowerPartitionVal_def (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) :
    lowerPartitionVal Xset f Xs p τ P =
      sInf ((fun x ↦ (f x : WithTop ℝ)) '' {x | IsLowerPartitionFeasible Xset Xs p τ P x}) := rfl

/-- Every lower-partition feasible decision bounds `lowerPartitionVal` from above under
`BddBelow`. -/
theorem lowerPartitionVal_le_of_feasible {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)}
    (hbdd : BddBelow (f '' {x | IsLowerPartitionFeasible Xset Xs p τ P x})) {x : X}
    (hx : IsLowerPartitionFeasible Xset Xs p τ P x) :
    lowerPartitionVal Xset f Xs p τ P ≤ (f x : WithTop ℝ) :=
  sInf_coe_image_le_of_mem hbdd hx

/-- Unconditional greatest-lower-bound introduction rule for `lowerPartitionVal`. -/
theorem le_lowerPartitionVal {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P : Finpartition (Finset.univ : Finset S)} {v : WithTop ℝ}
    (h : ∀ x, IsLowerPartitionFeasible Xset Xs p τ P x → v ≤ (f x : WithTop ℝ)) :
    v ≤ lowerPartitionVal Xset f Xs p τ P :=
  le_sInf_coe_image (T := {x | IsLowerPartitionFeasible Xset Xs p τ P x}) h

/-- Characterization of lower bounds on `lowerPartitionVal` under `BddBelow`. -/
theorem le_lowerPartitionVal_iff {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P : Finpartition (Finset.univ : Finset S)}
    (hbdd : BddBelow (f '' {x | IsLowerPartitionFeasible Xset Xs p τ P x})) {v : WithTop ℝ} :
    v ≤ lowerPartitionVal Xset f Xs p τ P ↔
      ∀ x, IsLowerPartitionFeasible Xset Xs p τ P x → v ≤ (f x : WithTop ℝ) :=
  le_sInf_coe_image_iff hbdd

/-- Attained-minimizer evaluation of `lowerPartitionVal`. -/
theorem lowerPartitionVal_eq_coe_of_isMin {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)} {x : X}
    (hx : IsLowerPartitionFeasible Xset Xs p τ P x)
    (hmin : ∀ y, IsLowerPartitionFeasible Xset Xs p τ P y → f x ≤ f y) :
    lowerPartitionVal Xset f Xs p τ P = (f x : WithTop ℝ) :=
  sInf_coe_image_eq_coe_of_isMin (T := {y | IsLowerPartitionFeasible Xset Xs p τ P y}) hx hmin

/-- Infimal optimal value of the upper-bound scenario-partitioned problem in `WithTop ℝ`. -/
noncomputable def upperPartitionVal (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ)
    (τ : ℝ) (P : Finpartition (Finset.univ : Finset S)) : WithTop ℝ :=
  sInf ((fun x ↦ (f x : WithTop ℝ)) '' {x | IsUpperPartitionFeasible Xset Xs p τ P x})

theorem upperPartitionVal_def (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) :
    upperPartitionVal Xset f Xs p τ P =
      sInf ((fun x ↦ (f x : WithTop ℝ)) '' {x | IsUpperPartitionFeasible Xset Xs p τ P x}) := rfl

/-- Every upper-partition feasible decision bounds `upperPartitionVal` from above under
`BddBelow`. -/
theorem upperPartitionVal_le_of_feasible {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)}
    (hbdd : BddBelow (f '' {x | IsUpperPartitionFeasible Xset Xs p τ P x})) {x : X}
    (hx : IsUpperPartitionFeasible Xset Xs p τ P x) :
    upperPartitionVal Xset f Xs p τ P ≤ (f x : WithTop ℝ) :=
  sInf_coe_image_le_of_mem hbdd hx

/-- Unconditional greatest-lower-bound introduction rule for `upperPartitionVal`. -/
theorem le_upperPartitionVal {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P : Finpartition (Finset.univ : Finset S)} {v : WithTop ℝ}
    (h : ∀ x, IsUpperPartitionFeasible Xset Xs p τ P x → v ≤ (f x : WithTop ℝ)) :
    v ≤ upperPartitionVal Xset f Xs p τ P :=
  le_sInf_coe_image (T := {x | IsUpperPartitionFeasible Xset Xs p τ P x}) h

/-- Characterization of lower bounds on `upperPartitionVal` under `BddBelow`. -/
theorem le_upperPartitionVal_iff {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P : Finpartition (Finset.univ : Finset S)}
    (hbdd : BddBelow (f '' {x | IsUpperPartitionFeasible Xset Xs p τ P x})) {v : WithTop ℝ} :
    v ≤ upperPartitionVal Xset f Xs p τ P ↔
      ∀ x, IsUpperPartitionFeasible Xset Xs p τ P x → v ≤ (f x : WithTop ℝ) :=
  le_sInf_coe_image_iff hbdd

/-- Attained-minimizer evaluation of `upperPartitionVal`. -/
theorem upperPartitionVal_eq_coe_of_isMin {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)} {x : X}
    (hx : IsUpperPartitionFeasible Xset Xs p τ P x)
    (hmin : ∀ y, IsUpperPartitionFeasible Xset Xs p τ P y → f x ≤ f y) :
    upperPartitionVal Xset f Xs p τ P = (f x : WithTop ℝ) :=
  sInf_coe_image_eq_coe_of_isMin (T := {y | IsUpperPartitionFeasible Xset Xs p τ P y}) hx hmin

end PartitionOptimalValues

end FintypeOptimalValues

/-! ### 5. Relaxation, restriction, refinement, coarsening, and `⊥` exactness -/

section RefinementSums

variable [DecidableEq S]

/-- Refining a partition (`R ≤ P`) increases or preserves the sum of `partMinWeight p` over
violated blocks when `p ≥ 0`. -/
theorem sum_infeasibleParts_partMinWeight_mono {A : Finset S} (Xs : S → Set X)
    {P R : Finpartition A} (hRP : R ≤ P) {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (x : X) :
    ∑ B ∈ infeasibleParts Xs P x, partMinWeight p B ≤
      ∑ C ∈ infeasibleParts Xs R x, partMinWeight p C := by
  have hstep : ∀ B ∈ infeasibleParts Xs P x,
      partMinWeight p B ≤ ∑ C ∈ (infeasibleParts Xs R x).filter (· ⊆ B), partMinWeight p C := by
    intro B hBf
    obtain ⟨hBP, hxnot⟩ := mem_infeasibleParts_iff.mp hBf
    rw [mem_partFeasibleSet_iff_forall_subparts hRP hBP] at hxnot
    push Not at hxnot
    obtain ⟨C, hCR, hCB, hxC⟩ := hxnot
    have hC_mem : C ∈ (infeasibleParts Xs R x).filter (· ⊆ B) :=
      Finset.mem_filter.mpr ⟨mem_infeasibleParts_iff.mpr ⟨hCR, hxC⟩, hCB⟩
    exact (partMinWeight_mono_of_subset (Finset.ne_empty_iff_nonempty.mp (R.ne_bot hCR)) hCB).trans
      (Finset.single_le_sum (f := partMinWeight p)
        (fun _ _ ↦ partMinWeight_nonneg fun s _ ↦ hp s) hC_mem)
  have hdisj : (infeasibleParts Xs P x : Set (Finset S)).PairwiseDisjoint
      (fun B ↦ (infeasibleParts Xs R x).filter (· ⊆ B)) := by
    intro B₁ hB₁ B₂ hB₂ hne
    refine Finset.disjoint_left.mpr fun C hC₁ hC₂ ↦ ?_
    obtain ⟨hCf, hCB₁⟩ := Finset.mem_filter.mp hC₁
    obtain ⟨-, hCB₂⟩ := Finset.mem_filter.mp hC₂
    obtain ⟨s, hsC⟩ := Finset.ne_empty_iff_nonempty.mp
      (R.ne_bot (mem_infeasibleParts_iff.mp hCf).1)
    exact hne (P.eq_of_mem_parts (mem_infeasibleParts_iff.mp hB₁).1
      (mem_infeasibleParts_iff.mp hB₂).1 (hCB₁ hsC) (hCB₂ hsC))
  calc ∑ B ∈ infeasibleParts Xs P x, partMinWeight p B
      ≤ ∑ B ∈ infeasibleParts Xs P x,
          ∑ C ∈ (infeasibleParts Xs R x).filter (· ⊆ B), partMinWeight p C :=
        Finset.sum_le_sum hstep
    _ = ∑ C ∈ (infeasibleParts Xs P x).biUnion
          (fun B ↦ (infeasibleParts Xs R x).filter (· ⊆ B)), partMinWeight p C :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ C ∈ infeasibleParts Xs R x, partMinWeight p C :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
          (fun _ _ _ ↦ partMinWeight_nonneg fun s _ ↦ hp s)

/-- Refining `P` to `R ≤ P` increases or preserves the total weight of satisfied blocks when
`p ≥ 0`. -/
theorem sum_feasibleParts_partSumWeight_anti {A : Finset S} (Xs : S → Set X)
    {P R : Finpartition A} (hRP : R ≤ P) {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (x : X) :
    ∑ B ∈ feasibleParts Xs P x, partSumWeight p B ≤
      ∑ C ∈ feasibleParts Xs R x, partSumWeight p C := by
  have hstep : ∀ B ∈ feasibleParts Xs P x,
      partSumWeight p B = ∑ C ∈ R.parts.filter (· ⊆ B), partSumWeight p C := by
    intro B hBf
    have hBP : B ∈ P.parts := (mem_feasibleParts_iff.mp hBf).1
    simp only [partSumWeight_apply]
    have hdisj : (R.parts.filter (· ⊆ B) : Set (Finset S)).PairwiseDisjoint id :=
      R.supIndep.pairwiseDisjoint.subset (Finset.filter_subset _ _)
    change ∑ s ∈ B, p s = ∑ C ∈ R.parts.filter (· ⊆ B), ∑ s ∈ id C, p s
    rw [← Finset.sum_biUnion hdisj, Finpartition.biUnion_filter_subset_eq_of_le hRP hBP]
  have hdisj : (feasibleParts Xs P x : Set (Finset S)).PairwiseDisjoint
      (fun B ↦ R.parts.filter (· ⊆ B)) := by
    intro B₁ hB₁ B₂ hB₂ hne
    refine Finset.disjoint_left.mpr fun C hC₁ hC₂ ↦ ?_
    obtain ⟨hCR, hCB₁⟩ := Finset.mem_filter.mp hC₁
    obtain ⟨-, hCB₂⟩ := Finset.mem_filter.mp hC₂
    obtain ⟨s, hsC⟩ := Finset.ne_empty_iff_nonempty.mp (R.ne_bot hCR)
    exact hne (P.eq_of_mem_parts (mem_feasibleParts_iff.mp hB₁).1
      (mem_feasibleParts_iff.mp hB₂).1 (hCB₁ hsC) (hCB₂ hsC))
  calc ∑ B ∈ feasibleParts Xs P x, partSumWeight p B
      = ∑ B ∈ feasibleParts Xs P x, ∑ C ∈ R.parts.filter (· ⊆ B), partSumWeight p C :=
        Finset.sum_congr rfl hstep
    _ = ∑ C ∈ (feasibleParts Xs P x).biUnion (fun B ↦ R.parts.filter (· ⊆ B)), partSumWeight p C :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ C ∈ feasibleParts Xs R x, partSumWeight p C := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun _ _ _ ↦ partSumWeight_nonneg fun s _ ↦ hp s)
        refine Finset.biUnion_subset.mpr fun B hBf C hCf ↦ ?_
        obtain ⟨hCR, hCB⟩ := Finset.mem_filter.mp hCf
        exact mem_feasibleParts_iff.mpr
          ⟨hCR, partFeasibleSet_anti hCB (mem_feasibleParts_iff.mp hBf).2⟩

end RefinementSums

section Hierarchy

variable [Fintype S] [DecidableEq S]

/-- For `p ≥ 0`, the sum of `partMinWeight p` over violated blocks never exceeds the violated
scenario weight. -/
theorem sum_infeasibleParts_partMinWeight_le_sum_infeasibleScenarios (Xs : S → Set X)
    (P : Finpartition (Finset.univ : Finset S)) {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (x : X) :
    ∑ B ∈ infeasibleParts Xs P x, partMinWeight p B ≤ ∑ s ∈ infeasibleScenarios Xs x, p s := by
  have hstep : ∀ B ∈ infeasibleParts Xs P x,
      partMinWeight p B ≤ ∑ s ∈ B ∩ infeasibleScenarios Xs x, p s := by
    intro B hBf
    obtain ⟨_, hxnot⟩ := mem_infeasibleParts_iff.mp hBf
    rw [mem_partFeasibleSet_iff] at hxnot
    push Not at hxnot
    obtain ⟨s, hsB, hxs⟩ := hxnot
    have hs_inter : s ∈ B ∩ infeasibleScenarios Xs x :=
      Finset.mem_inter.mpr ⟨hsB, mem_infeasibleScenarios_iff.mpr hxs⟩
    exact (partMinWeight_le_of_mem hsB).trans (Finset.single_le_sum (fun t _ ↦ hp t) hs_inter)
  have hdisj : (infeasibleParts Xs P x : Set (Finset S)).PairwiseDisjoint
      (fun B ↦ B ∩ infeasibleScenarios Xs x) := by
    intro B₁ hB₁ B₂ hB₂ hne
    exact (P.disjoint (mem_infeasibleParts_iff.mp hB₁).1
      (mem_infeasibleParts_iff.mp hB₂).1 hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  calc ∑ B ∈ infeasibleParts Xs P x, partMinWeight p B
      ≤ ∑ B ∈ infeasibleParts Xs P x, ∑ s ∈ B ∩ infeasibleScenarios Xs x, p s :=
        Finset.sum_le_sum hstep
    _ = ∑ s ∈ (infeasibleParts Xs P x).biUnion (fun B ↦ B ∩ infeasibleScenarios Xs x), p s :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ s ∈ infeasibleScenarios Xs x, p s :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
          (fun s _ _ ↦ hp s)

/-- **Lower-bound partition relaxation**: for `p ≥ 0` summing to `1`, every JCC-feasible decision
is lower-partition feasible on any `P`. -/
theorem isLowerPartitionFeasible_of_isWeightedJCCFeasible {Xset : Set X} {Xs : S → Set X}
    {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {τ : ℝ}
    (P : Finpartition (Finset.univ : Finset S)) {x : X}
    (hx : IsWeightedJCCFeasible Xset Xs p τ x) :
    IsLowerPartitionFeasible Xset Xs p τ P x := by
  obtain ⟨hxX, hinf⟩ := (isWeightedJCCFeasible_iff_sum_infeasibleScenarios_le hsum).mp hx
  exact isLowerPartitionFeasible_iff_sum_infeasibleParts_le.mpr
    ⟨hxX, (sum_infeasibleParts_partMinWeight_le_sum_infeasibleScenarios Xs P hp x).trans hinf⟩

/-- **Lower-bound optimal-value relaxation**: `lowerPartitionVal ≤ weightedJCCVal`. -/
theorem lowerPartitionVal_le_weightedJCCVal {Xset : Set X} {f : X → ℝ} {Xs : S → Set X}
    {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {τ : ℝ}
    (P : Finpartition (Finset.univ : Finset S))
    (hbdd : BddBelow (f '' {x | IsLowerPartitionFeasible Xset Xs p τ P x})) :
    lowerPartitionVal Xset f Xs p τ P ≤ weightedJCCVal Xset f Xs p τ :=
  sInf_coe_image_anti (T₁ := {x | IsLowerPartitionFeasible Xset Xs p τ P x})
    (T₂ := {x | IsWeightedJCCFeasible Xset Xs p τ x})
    (fun _ hx ↦ isLowerPartitionFeasible_of_isWeightedJCCFeasible hp hsum P hx) hbdd

/-- **Refinement tightening of lower-partition feasibility**: if `R ≤ P` and `p ≥ 0`, feasibility
on `R` implies feasibility on `P`. -/
theorem isLowerPartitionFeasible_of_le {Xset : Set X} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P R : Finpartition (Finset.univ : Finset S)} (hRP : R ≤ P) (hp : ∀ s, 0 ≤ p s) {x : X}
    (hx : IsLowerPartitionFeasible Xset Xs p τ R x) :
    IsLowerPartitionFeasible Xset Xs p τ P x := by
  obtain ⟨hxX, hinf⟩ := isLowerPartitionFeasible_iff_sum_infeasibleParts_le.mp hx
  exact isLowerPartitionFeasible_iff_sum_infeasibleParts_le.mpr
    ⟨hxX, (sum_infeasibleParts_partMinWeight_mono Xs hRP hp x).trans hinf⟩

/-- **Refinement monotonicity of `lowerPartitionVal`**: `R ≤ P` implies
`lowerPartitionVal P ≤ lowerPartitionVal R`. -/
theorem lowerPartitionVal_anti {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P R : Finpartition (Finset.univ : Finset S)} (hRP : R ≤ P) (hp : ∀ s, 0 ≤ p s)
    (hbdd : BddBelow (f '' {x | IsLowerPartitionFeasible Xset Xs p τ P x})) :
    lowerPartitionVal Xset f Xs p τ P ≤ lowerPartitionVal Xset f Xs p τ R :=
  sInf_coe_image_anti (T₁ := {x | IsLowerPartitionFeasible Xset Xs p τ P x})
    (T₂ := {x | IsLowerPartitionFeasible Xset Xs p τ R x})
    (fun _ hx ↦ isLowerPartitionFeasible_of_le hRP hp hx) hbdd

/-- Merging two blocks `I, J ∈ P.parts` preserves `IsLowerPartitionFeasible` when `p ≥ 0`. -/
theorem isLowerPartitionFeasible_mergeParts {Xset : Set X} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P : Finpartition (Finset.univ : Finset S)} {I J : Finset S} (hI : I ∈ P.parts)
    (hJ : J ∈ P.parts) (hp : ∀ s, 0 ≤ p s) {x : X}
    (hx : IsLowerPartitionFeasible Xset Xs p τ P x) :
    IsLowerPartitionFeasible Xset Xs p τ (P.mergeParts hI hJ) x :=
  isLowerPartitionFeasible_of_le (P.le_mergeParts hI hJ) hp hx

/-- Merging two blocks `I, J ∈ P.parts` decreases or preserves `lowerPartitionVal` when `p ≥ 0`. -/
theorem lowerPartitionVal_mergeParts_le {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)} {I J : Finset S} (hI : I ∈ P.parts)
    (hJ : J ∈ P.parts) (hp : ∀ s, 0 ≤ p s)
    (hbdd : BddBelow (f '' {x | IsLowerPartitionFeasible Xset Xs p τ (P.mergeParts hI hJ) x})) :
    lowerPartitionVal Xset f Xs p τ (P.mergeParts hI hJ) ≤ lowerPartitionVal Xset f Xs p τ P :=
  lowerPartitionVal_anti (P.le_mergeParts hI hJ) hp hbdd

/-- For `p ≥ 0`, the total weight of satisfied blocks never exceeds the weight of satisfied
scenarios. -/
theorem sum_feasibleParts_partSumWeight_le_sum_feasibleScenarios (Xs : S → Set X)
    (P : Finpartition (Finset.univ : Finset S)) {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (x : X) :
    ∑ B ∈ feasibleParts Xs P x, partSumWeight p B ≤ ∑ s ∈ feasibleScenarios Xs x, p s := by
  simp only [partSumWeight_apply]
  have hdisj : (feasibleParts Xs P x : Set (Finset S)).PairwiseDisjoint id :=
    P.supIndep.pairwiseDisjoint.subset fun _ hB ↦ (mem_feasibleParts_iff.mp hB).1
  have hbi : ∑ B ∈ feasibleParts Xs P x, ∑ s ∈ B, p s =
      ∑ s ∈ (feasibleParts Xs P x).biUnion id, p s :=
    (Finset.sum_biUnion hdisj).symm
  rw [hbi]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ ↦ hp s)
  refine Finset.biUnion_subset.mpr fun B hBf s hsB ↦ ?_
  exact mem_feasibleScenarios_iff.mpr (mem_partFeasibleSet_iff.mp
    (mem_feasibleParts_iff.mp hBf).2 s hsB)

/-- **Upper-bound partition restriction**: for `p ≥ 0`, every upper-partition feasible decision on
`P` is JCC-feasible. -/
theorem isWeightedJCCFeasible_of_isUpperPartitionFeasible {Xset : Set X} {Xs : S → Set X}
    {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)} {x : X}
    (hx : IsUpperPartitionFeasible Xset Xs p τ P x) :
    IsWeightedJCCFeasible Xset Xs p τ x :=
  ⟨hx.1, hx.2.trans (sum_feasibleParts_partSumWeight_le_sum_feasibleScenarios Xs P hp x)⟩

/-- **Upper-bound optimal-value restriction**: `weightedJCCVal ≤ upperPartitionVal`. -/
theorem weightedJCCVal_le_upperPartitionVal {Xset : Set X} {f : X → ℝ} {Xs : S → Set X}
    {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {τ : ℝ} (P : Finpartition (Finset.univ : Finset S))
    (hbdd : BddBelow (f '' {x | IsWeightedJCCFeasible Xset Xs p τ x})) :
    weightedJCCVal Xset f Xs p τ ≤ upperPartitionVal Xset f Xs p τ P :=
  sInf_coe_image_anti (T₁ := {x | IsWeightedJCCFeasible Xset Xs p τ x})
    (T₂ := {x | IsUpperPartitionFeasible Xset Xs p τ P x})
    (fun _ hx ↦ isWeightedJCCFeasible_of_isUpperPartitionFeasible hp hx) hbdd

/-- **Refinement relaxation of upper-partition feasibility**: if `R ≤ P` and `p ≥ 0`, feasibility
on `P` implies feasibility on `R`. -/
theorem isUpperPartitionFeasible_of_le {Xset : Set X} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P R : Finpartition (Finset.univ : Finset S)} (hRP : R ≤ P) (hp : ∀ s, 0 ≤ p s) {x : X}
    (hx : IsUpperPartitionFeasible Xset Xs p τ P x) :
    IsUpperPartitionFeasible Xset Xs p τ R x :=
  ⟨hx.1, hx.2.trans (sum_feasibleParts_partSumWeight_anti Xs hRP hp x)⟩

/-- **Refinement monotonicity of `upperPartitionVal`**: `R ≤ P` implies
`upperPartitionVal R ≤ upperPartitionVal P`. -/
theorem upperPartitionVal_mono {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P R : Finpartition (Finset.univ : Finset S)} (hRP : R ≤ P) (hp : ∀ s, 0 ≤ p s)
    (hbdd : BddBelow (f '' {x | IsUpperPartitionFeasible Xset Xs p τ R x})) :
    upperPartitionVal Xset f Xs p τ R ≤ upperPartitionVal Xset f Xs p τ P :=
  sInf_coe_image_anti (T₁ := {x | IsUpperPartitionFeasible Xset Xs p τ R x})
    (T₂ := {x | IsUpperPartitionFeasible Xset Xs p τ P x})
    (fun _ hx ↦ isUpperPartitionFeasible_of_le hRP hp hx) hbdd

/-- Upper-partition feasibility on `P.mergeParts hI hJ` implies upper-partition feasibility on `P`
when `p ≥ 0`. -/
theorem isUpperPartitionFeasible_of_mergeParts {Xset : Set X} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)} {I J : Finset S} (hI : I ∈ P.parts)
    (hJ : J ∈ P.parts) (hp : ∀ s, 0 ≤ p s) {x : X}
    (hx : IsUpperPartitionFeasible Xset Xs p τ (P.mergeParts hI hJ) x) :
    IsUpperPartitionFeasible Xset Xs p τ P x :=
  isUpperPartitionFeasible_of_le (P.le_mergeParts hI hJ) hp hx

/-- Merging two blocks `I, J ∈ P.parts` increases or preserves `upperPartitionVal` when `p ≥ 0`. -/
theorem le_upperPartitionVal_mergeParts {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)} {I J : Finset S} (hI : I ∈ P.parts)
    (hJ : J ∈ P.parts) (hp : ∀ s, 0 ≤ p s)
    (hbdd : BddBelow (f '' {x | IsUpperPartitionFeasible Xset Xs p τ P x})) :
    upperPartitionVal Xset f Xs p τ P ≤ upperPartitionVal Xset f Xs p τ (P.mergeParts hI hJ) :=
  upperPartitionVal_mono (P.le_mergeParts hI hJ) hp hbdd

/-- On `⊥`, the sum of `partMinWeight p` over violated blocks equals violated scenario weight. -/
theorem sum_infeasibleParts_bot_partMinWeight (Xs : S → Set X) (p : S → ℝ) (x : X) :
    ∑ B ∈ infeasibleParts Xs (⊥ : Finpartition (Finset.univ : Finset S)) x, partMinWeight p B =
      ∑ s ∈ infeasibleScenarios Xs x, p s := by
  rw [← image_singleton_infeasibleScenarios,
    Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
  simp

/-- On `⊥`, the sum of `partSumWeight p` over satisfied blocks equals satisfied scenario weight. -/
theorem sum_feasibleParts_bot_partSumWeight (Xs : S → Set X) (p : S → ℝ) (x : X) :
    ∑ B ∈ feasibleParts Xs (⊥ : Finpartition (Finset.univ : Finset S)) x, partSumWeight p B =
      ∑ s ∈ feasibleScenarios Xs x, p s := by
  rw [← image_singleton_feasibleScenarios,
    Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
  simp

/-- **Singleton exactness (lower bound)**: when `∑ s, p s = 1`, lower-partition feasibility on `⊥`
coincides with `IsWeightedJCCFeasible`. -/
theorem isLowerPartitionFeasible_bot_iff {Xset : Set X} {Xs : S → Set X} {p : S → ℝ}
    (hsum : ∑ s, p s = 1) {τ : ℝ} {x : X} :
    IsLowerPartitionFeasible Xset Xs p τ ⊥ x ↔ IsWeightedJCCFeasible Xset Xs p τ x := by
  rw [isLowerPartitionFeasible_iff_sum_infeasibleParts_le, sum_infeasibleParts_bot_partMinWeight,
    isWeightedJCCFeasible_iff_sum_infeasibleScenarios_le hsum]

/-- **Singleton exactness (upper bound)**: upper-partition feasibility on `⊥` coincides
unconditionally with `IsWeightedJCCFeasible`. -/
theorem isUpperPartitionFeasible_bot_iff {Xset : Set X} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {x : X} :
    IsUpperPartitionFeasible Xset Xs p τ ⊥ x ↔ IsWeightedJCCFeasible Xset Xs p τ x := by
  rw [isUpperPartitionFeasible_iff, sum_feasibleParts_bot_partSumWeight, isWeightedJCCFeasible_iff]

/-- On `⊥`, `lowerPartitionVal` equals `weightedJCCVal` whenever `∑ s, p s = 1`. -/
theorem lowerPartitionVal_bot (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) {p : S → ℝ}
    (hsum : ∑ s, p s = 1) (τ : ℝ) :
    lowerPartitionVal Xset f Xs p τ ⊥ = weightedJCCVal Xset f Xs p τ := by
  have heq : {x | IsLowerPartitionFeasible Xset Xs p τ ⊥ x} =
      {x | IsWeightedJCCFeasible Xset Xs p τ x} :=
    Set.ext fun _ ↦ isLowerPartitionFeasible_bot_iff hsum
  rw [lowerPartitionVal_def, weightedJCCVal_def, heq]

/-- On `⊥`, `upperPartitionVal` equals `weightedJCCVal`. -/
theorem upperPartitionVal_bot (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ) :
    upperPartitionVal Xset f Xs p τ ⊥ = weightedJCCVal Xset f Xs p τ := by
  have heq : {x | IsUpperPartitionFeasible Xset Xs p τ ⊥ x} =
      {x | IsWeightedJCCFeasible Xset Xs p τ x} :=
    Set.ext fun _ ↦ isUpperPartitionFeasible_bot_iff
  rw [upperPartitionVal_def, weightedJCCVal_def, heq]

end Hierarchy

end OptimalValues

/-! ### 6. Equiprobable cardinality characterization -/

section UniformWeights

/-- Equiprobable scenario weight `(Fintype.card S : ℝ)⁻¹` on a finite scenario type `S`. -/
noncomputable def uniformScenarioWeight (S : Type*) [Fintype S] : S → ℝ :=
  fun _ ↦ (Fintype.card S : ℝ)⁻¹

theorem uniformScenarioWeight_def (S : Type*) [Fintype S] :
    uniformScenarioWeight S = fun _ ↦ (Fintype.card S : ℝ)⁻¹ := rfl

variable {S X : Type*} [Fintype S]

@[simp, grind =]
theorem uniformScenarioWeight_apply (s : S) :
    uniformScenarioWeight S s = (Fintype.card S : ℝ)⁻¹ := rfl

/-- Equiprobable scenario weights are nonnegative. -/
theorem uniformScenarioWeight_nonneg (s : S) : 0 ≤ uniformScenarioWeight S s :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

/-- On a nonempty finite scenario space `S`, `uniformScenarioWeight S` sums to `1`. -/
theorem sum_uniformScenarioWeight [Nonempty S] : ∑ s : S, uniformScenarioWeight S s = 1 := by
  simp

/-- On any nonempty subset `B`, `partMinWeight (uniformScenarioWeight S) B = (Fintype.card S)⁻¹`. -/
theorem partMinWeight_uniformScenarioWeight {B : Finset S} (hB : B.Nonempty) :
    partMinWeight (uniformScenarioWeight S) B = (Fintype.card S : ℝ)⁻¹ := by
  obtain ⟨s₀, hs₀⟩ := hB
  refine le_antisymm ?_ ((le_partMinWeight_iff ⟨s₀, hs₀⟩).mpr fun _ _ ↦ le_rfl)
  exact partMinWeight_le_of_mem hs₀

private lemma mul_inv_card_le_iff_le_floor [Nonempty S] {k : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    (k : ℝ) * (Fintype.card S : ℝ)⁻¹ ≤ τ ↔ k ≤ ⌊τ * Fintype.card S⌋₊ := by
  have hN : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  rw [← div_eq_mul_inv, div_le_iff₀ hN, Nat.le_floor_iff (mul_nonneg hτ hN.le)]

/-- Under equiprobable weights on nonempty `S` and `0 ≤ τ`, JCC feasibility is equivalent to
`x ∈ Xset ∧ #(infeasibleScenarios Xs x) ≤ ⌊τ * Fintype.card S⌋₊`. -/
theorem isWeightedJCCFeasible_uniform_iff [Nonempty S] {Xset : Set X} {Xs : S → Set X} {τ : ℝ}
    (hτ : 0 ≤ τ) {x : X} :
    IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x ↔
      x ∈ Xset ∧ #(infeasibleScenarios Xs x) ≤ ⌊τ * Fintype.card S⌋₊ := by
  rw [isWeightedJCCFeasible_iff_sum_infeasibleScenarios_le sum_uniformScenarioWeight]
  simp only [uniformScenarioWeight_apply, Finset.sum_const, nsmul_eq_mul,
    mul_inv_card_le_iff_le_floor hτ]

section UniformPartition

variable [DecidableEq S] [Nonempty S]

/-- Under equiprobable weights on nonempty `S` and `0 ≤ τ`, lower-partition feasibility is
equivalent to `x ∈ Xset ∧ #(infeasibleParts Xs P x) ≤ ⌊τ * Fintype.card S⌋₊`. -/
theorem isLowerPartitionFeasible_uniform_iff {Xset : Set X} {Xs : S → Set X} {τ : ℝ} (hτ : 0 ≤ τ)
    {P : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x ↔
      x ∈ Xset ∧ #(infeasibleParts Xs P x) ≤ ⌊τ * Fintype.card S⌋₊ := by
  rw [isLowerPartitionFeasible_iff_sum_infeasibleParts_le]
  have hsum : ∑ B ∈ infeasibleParts Xs P x, partMinWeight (uniformScenarioWeight S) B =
      (#(infeasibleParts Xs P x) : ℝ) * (Fintype.card S : ℝ)⁻¹ := by
    have hcongr : ∀ B ∈ infeasibleParts Xs P x,
        partMinWeight (uniformScenarioWeight S) B = (Fintype.card S : ℝ)⁻¹ := fun B hBf ↦
      partMinWeight_uniformScenarioWeight
        (Finset.ne_empty_iff_nonempty.mp (P.ne_bot (mem_infeasibleParts_iff.mp hBf).1))
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_inv_card_le_iff_le_floor hτ]

/-- Integer feasible-part count characterization of `IsLowerPartitionFeasible` under equiprobable
weights and `0 ≤ τ`: `(#P.parts : ℤ) - ⌊τ * Fintype.card S⌋ ≤ #(feasibleParts Xs P x)`. -/
theorem isLowerPartitionFeasible_uniform_iff_card_feasibleParts {Xset : Set X} {Xs : S → Set X}
    {τ : ℝ} (hτ : 0 ≤ τ) {P : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x ↔
      x ∈ Xset ∧ (#P.parts : ℤ) - ⌊τ * Fintype.card S⌋ ≤ (#(feasibleParts Xs P x) : ℤ) := by
  rw [isLowerPartitionFeasible_uniform_iff hτ]
  have hcard := card_feasibleParts_add_card_infeasibleParts Xs P x
  have hfl : (⌊τ * Fintype.card S⌋₊ : ℤ) = ⌊τ * Fintype.card S⌋ :=
    Int.natCast_floor_eq_floor (mul_nonneg hτ (Nat.cast_nonneg _))
  exact and_congr_right fun _ ↦ by omega

/-- Natural-number feasible-part count characterization of `IsLowerPartitionFeasible` under
equiprobable weights and `0 ≤ τ`: `#P.parts - ⌊τ * Fintype.card S⌋₊ ≤ #(feasibleParts Xs P x)`. -/
theorem isLowerPartitionFeasible_uniform_iff_sub_le_card_feasibleParts {Xset : Set X}
    {Xs : S → Set X} {τ : ℝ} (hτ : 0 ≤ τ) {P : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x ↔
      x ∈ Xset ∧ #P.parts - ⌊τ * Fintype.card S⌋₊ ≤ #(feasibleParts Xs P x) := by
  rw [isLowerPartitionFeasible_uniform_iff hτ]
  have hcard := card_feasibleParts_add_card_infeasibleParts Xs P x
  exact and_congr_right fun _ ↦ by omega

/-- When `#P.parts ≤ ⌊τ * Fintype.card S⌋₊` and `0 ≤ τ`, every `x ∈ Xset` is lower-partition
feasible under equiprobable weights. -/
theorem isLowerPartitionFeasible_uniform_of_card_parts_le {Xset : Set X} {Xs : S → Set X}
    {τ : ℝ} (hτ : 0 ≤ τ) {P : Finpartition (Finset.univ : Finset S)}
    (hcard : #P.parts ≤ ⌊τ * Fintype.card S⌋₊) {x : X} (hx : x ∈ Xset) :
    IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x := by
  rw [isLowerPartitionFeasible_uniform_iff hτ]
  have htot := card_feasibleParts_add_card_infeasibleParts Xs P x
  exact ⟨hx, by omega⟩

end UniformPartition

end UniformWeights

/-! ### 7. Weighted quantile lower bound -/

section QuantileLowerBound

variable {S X ι : Type*} [Fintype S] [Fintype ι] [LinearOrder ι]

/-- **Weighted quantile pigeonhole principle**: if `p ≥ 0`, `∑ s, p s = 1`, and cumulative weight
up to `q : ι` along `φ : ι ≃ S` strictly exceeds `τ`, then every JCC-feasible decision `x`
satisfies `x ∈ Xs (φ i)` for some `i ≤ q`. -/
theorem exists_le_mem_of_isWeightedJCCFeasible {Xset : Set X} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} (φ : ι ≃ S) (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {q : ι}
    (hq : τ < ∑ i ∈ Finset.univ.filter (· ≤ q), p (φ i)) {x : X}
    (hx : IsWeightedJCCFeasible Xset Xs p τ x) :
    ∃ i ≤ q, x ∈ Xs (φ i) := by
  by_contra hnot
  push Not at hnot
  have hsub : (Finset.univ.filter (· ≤ q)).map φ.toEmbedding ⊆ infeasibleScenarios Xs x := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hs
    exact mem_infeasibleScenarios_iff.mpr (hnot i (Finset.mem_filter.mp hi).2)
  have hmap : ∑ s ∈ (Finset.univ.filter (· ≤ q)).map φ.toEmbedding, p s =
      ∑ i ∈ Finset.univ.filter (· ≤ q), p (φ i) := Finset.sum_map _ φ.toEmbedding p
  have hle₁ : ∑ i ∈ Finset.univ.filter (· ≤ q), p (φ i) ≤ ∑ s ∈ infeasibleScenarios Xs x, p s := by
    rw [← hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ hp s
  have hle₂ : ∑ s ∈ infeasibleScenarios Xs x, p s ≤ τ :=
    ((isWeightedJCCFeasible_iff_sum_infeasibleScenarios_le hsum).mp hx).2
  linarith

/-- **Quantile lower bound via `subsetMinCost`**: if `subsetMinCost Xset f Xs {φ i}` is antitone in
`i` and bounded below for `i ≤ q`, and `∑_{i ≤ q} p (φ i) > τ`, then
`subsetMinCost Xset f Xs {φ q} ≤ weightedJCCVal Xset f Xs p τ`. -/
theorem subsetMinCost_quantile_le_weightedJCCVal {Xset : Set X} {f : X → ℝ} {Xs : S → Set X}
    {p : S → ℝ} {τ : ℝ} (φ : ι ≃ S) (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {q : ι}
    (hq : τ < ∑ i ∈ Finset.univ.filter (· ≤ q), p (φ i))
    (hmono : ∀ i j, i ≤ j → subsetMinCost Xset f Xs {φ j} ≤ subsetMinCost Xset f Xs {φ i})
    (hbdd : ∀ i ≤ q, BddBelow (f '' (Xset ∩ partFeasibleSet Xs {φ i}))) :
    subsetMinCost Xset f Xs {φ q} ≤ weightedJCCVal Xset f Xs p τ := by
  refine le_weightedJCCVal fun x hx ↦ ?_
  obtain ⟨i, hiq, hxi⟩ := exists_le_mem_of_isWeightedJCCFeasible φ hp hsum hq hx
  exact (hmono i q hiq).trans (subsetMinCost_le_of_mem (hbdd i hiq) hx.1 (by simpa using hxi))

/-- **Real-valued quantile lower bound**: if `c (φ i)` is antitone in `i`, bounds `f x` below on
`Xset ∩ Xs (φ i)`, and `∑_{i ≤ q} p (φ i) > τ`, then `(c (φ q) : WithTop ℝ) ≤ weightedJCCVal`. -/
theorem le_weightedJCCVal_of_quantile_bound {Xset : Set X} {f : X → ℝ} {Xs : S → Set X}
    {p : S → ℝ} {τ : ℝ} {c : S → ℝ} (φ : ι ≃ S) (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) {q : ι}
    (hq : τ < ∑ i ∈ Finset.univ.filter (· ≤ q), p (φ i))
    (hc_bound : ∀ s x, x ∈ Xset → x ∈ Xs s → c s ≤ f x)
    (hc_anti : ∀ i j, i ≤ j → c (φ j) ≤ c (φ i)) :
    (c (φ q) : WithTop ℝ) ≤ weightedJCCVal Xset f Xs p τ := by
  refine le_weightedJCCVal fun x hx ↦ ?_
  obtain ⟨i, hiq, hxi⟩ := exists_le_mem_of_isWeightedJCCFeasible φ hp hsum hq hx
  exact WithTop.coe_le_coe.mpr ((hc_anti i q hiq).trans (hc_bound (φ i) x hx.1 hxi))

end QuantileLowerBound

end ChanceConstrained
