module

public import PaperLib.Optimization.SubmodularityRatio.Greedy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Weak Submodularity and Partition-Matroid Greedy Approximation

Foundational theory of additively weakly submodular set functions `f : Finset E → ℝ`, their
cardinality-bounded and set-difference weak-submodularity constants, and approximation guarantees
for partition-matroid and cardinality-constrained greedy maximization:

1. **Additive weak submodularity and weak-submodularity constants**: `IsMonotoneSetFn`,
   `IsAdditiveWeakSubmodular`, `IsBoundedWeakSubmodular`, `boundedWeakSubmodularityConst`,
   `weakSubmodularityConst`, and `sdiffWeakSubmodularityConst`, together with budget monotonicity
   and comparison inequalities.
2. **Telescoping and partition-matroid / cardinality greedy engines**:
   `sub_le_sum_marginalReturn_add_card_mul`, `feasiblePartitionPool`,
   `IsPartitionGreedyTrajectory`, `canonicalPartitionGreedyStep`, `canonicalPartitionGreedySeq`,
   `greedy_partitionMatroid_approx_sdiff`, `greedy_partitionMatroid_approx`,
   `greedy_partitionMatroid_approx_of_superadditive`,
   `canonicalPartitionGreedySeq_approx_of_superadditive`,
   `greedy_cardinality_approx_of_step_dom`, and `greedy_cardinality_approx_of_superadditive`.
3. **Separation witness**: `exists_nontrivial_additiveWeakSubmodular_not_isSubmodular` exhibiting a
   monotone set function on `Fin 2` with `f ∅ = 0` and weak-submodularity constant `2` that is not
   submodular.

## Main declarations

* `IsMonotoneSetFn`, `IsAdditiveWeakSubmodular`, `IsBoundedWeakSubmodular`,
  `boundedWeakSubmodularityConst`, `weakSubmodularityConst`, `sdiffWeakSubmodularityConst`.
* `sub_le_sum_marginalReturn_add_card_mul`, `feasiblePartitionPool`,
  `IsPartitionGreedyTrajectory`, `canonicalPartitionGreedyStep`, `canonicalPartitionGreedySeq`,
  `exists_isPartitionGreedyTrajectory_canonical`.
* `greedy_partitionMatroid_approx_sdiff`, `greedy_partitionMatroid_approx`,
  `greedy_partitionMatroid_approx_of_superadditive`,
  `canonicalPartitionGreedySeq_approx_of_superadditive`,
  `greedy_cardinality_approx_of_step_dom`, `greedy_cardinality_approx_of_superadditive`.
* `exists_nontrivial_additiveWeakSubmodular_not_isSubmodular`.

## References

* Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram, *A Unified Framework for Joint Sensor
  Placement and Scheduling for Intrusion Detection*, arXiv:2606.19695 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Additive weak submodularity and weak-submodularity constants -/

section WeakSubmodularityDefs

/-- Monotonicity predicate for a real-valued set function `f : Finset E → ℝ`. -/
@[expose] def IsMonotoneSetFn {E : Type*} (f : Finset E → ℝ) : Prop :=
  ∀ ⦃S T : Finset E⦄, S ⊆ T → f S ≤ f T

/-- `IsMonotoneSetFn f` is equivalent to `Monotone f`. -/
theorem isMonotoneSetFn_iff_monotone {E : Type*} (f : Finset E → ℝ) :
    IsMonotoneSetFn f ↔ Monotone f :=
  Iff.rfl

/-- Global additive `ε`-weak submodularity: for every `S ⊆ T` and `i ∉ T`, the marginal gain
increase satisfies `marginalReturn f i T - marginalReturn f i S ≤ ε`. -/
@[expose] def IsAdditiveWeakSubmodular {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (ε : ℝ) : Prop :=
  ∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃i : E⦄, i ∉ T →
    marginalReturn f i T - marginalReturn f i S ≤ ε

/-- Definitional formula for `IsAdditiveWeakSubmodular`. -/
theorem isAdditiveWeakSubmodular_def {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (ε : ℝ) :
    IsAdditiveWeakSubmodular f ε =
      (∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃i : E⦄, i ∉ T →
        marginalReturn f i T - marginalReturn f i S ≤ ε) :=
  rfl

/-- Cardinality-bounded additive `ε`-weak submodularity on triples `(S, T, i)` with `S ⊆ T`,
`T.card ≤ B`, and `i ∉ T`. -/
@[expose] def IsBoundedWeakSubmodular {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (B : ℕ) (ε : ℝ) : Prop :=
  ∀ ⦃S T : Finset E⦄, S ⊆ T → T.card ≤ B → ∀ ⦃i : E⦄, i ∉ T →
    marginalReturn f i T - marginalReturn f i S ≤ ε

/-- Definitional formula for `IsBoundedWeakSubmodular`. -/
theorem isBoundedWeakSubmodular_def {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (B : ℕ) (ε : ℝ) :
    IsBoundedWeakSubmodular f B ε =
      (∀ ⦃S T : Finset E⦄, S ⊆ T → T.card ≤ B → ∀ ⦃i : E⦄, i ∉ T →
        marginalReturn f i T - marginalReturn f i S ≤ ε) :=
  rfl

/-- Finite index set of triples `(S, T, i)` with `S ⊆ T`, `T.card ≤ B`, and `i ∉ T`. -/
@[expose] def boundedWeakSubmodularTriples (E : Type*) [Fintype E] [DecidableEq E] (B : ℕ) :
    Finset (Finset E × Finset E × E) :=
  {p ∈ (Finset.univ : Finset (Finset E × Finset E × E)) |
    p.1 ⊆ p.2.1 ∧ p.2.1.card ≤ B ∧ p.2.2 ∉ p.2.1}

@[simp, grind =]
theorem mem_boundedWeakSubmodularTriples_iff {E : Type*} [Fintype E] [DecidableEq E] {B : ℕ}
    {p : Finset E × Finset E × E} :
    p ∈ boundedWeakSubmodularTriples E B ↔
      p.1 ⊆ p.2.1 ∧ p.2.1.card ≤ B ∧ p.2.2 ∉ p.2.1 := by
  simp [boundedWeakSubmodularTriples]

/-- Cardinality-`B` additive weak-submodularity constant `ε_{f, B}` of `f : Finset E → ℝ`,
defaulting to `0` when the ground set is empty. -/
@[expose] noncomputable def boundedWeakSubmodularityConst {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (B : ℕ) : ℝ :=
  if h : (boundedWeakSubmodularTriples E B).Nonempty then
    (boundedWeakSubmodularTriples E B).sup' h
      (fun p ↦ marginalReturn f p.2.2 p.2.1 - marginalReturn f p.2.2 p.1)
  else
    0

/-- Global additive weak-submodularity constant `ε_f = boundedWeakSubmodularityConst f |E|`. -/
@[expose] noncomputable def weakSubmodularityConst {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) : ℝ :=
  boundedWeakSubmodularityConst f (Fintype.card E)

/-- Every valid triple `(S, T, i)` with `S ⊆ T`, `T.card ≤ B`, and `i ∉ T` has marginal gain
difference bounded by `boundedWeakSubmodularityConst f B`. -/
theorem marginalReturn_sub_le_boundedWeakSubmodularityConst
    {E : Type*} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) {B : ℕ}
    {S T : Finset E} (hST : S ⊆ T) (hTB : T.card ≤ B) {i : E} (hi : i ∉ T) :
    marginalReturn f i T - marginalReturn f i S ≤ boundedWeakSubmodularityConst f B := by
  have hmem : (S, T, i) ∈ boundedWeakSubmodularTriples E B :=
    mem_boundedWeakSubmodularTriples_iff.mpr ⟨hST, hTB, hi⟩
  have hne : (boundedWeakSubmodularTriples E B).Nonempty := ⟨(S, T, i), hmem⟩
  simp only [boundedWeakSubmodularityConst, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Finset E × Finset E × E ↦
    marginalReturn f p.2.2 p.2.1 - marginalReturn f p.2.2 p.1) hmem

/-- On a nonempty finite ground set `E`, `boundedWeakSubmodularityConst f B` is nonnegative. -/
theorem boundedWeakSubmodularityConst_nonneg
    {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] (f : Finset E → ℝ) (B : ℕ) :
    0 ≤ boundedWeakSubmodularityConst f B := by
  obtain ⟨e⟩ := ‹Nonempty E›
  have h := marginalReturn_sub_le_boundedWeakSubmodularityConst f
    (Finset.Subset.refl ∅) (Nat.zero_le B) (Finset.notMem_empty e)
  simpa using h

/-- Any `c ≥ 0` bounding `marginalReturn f i T - marginalReturn f i S` for all `S ⊆ T` with
`T.card ≤ B` and `i ∉ T` bounds `boundedWeakSubmodularityConst f B`. -/
theorem boundedWeakSubmodularityConst_le {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (B : ℕ) {c : ℝ} (hc0 : 0 ≤ c)
    (h : IsBoundedWeakSubmodular f B c) :
    boundedWeakSubmodularityConst f B ≤ c := by
  by_cases hne : (boundedWeakSubmodularTriples E B).Nonempty
  · simp only [boundedWeakSubmodularityConst, hne, ↓reduceDIte, Finset.sup'_le_iff]
    intro p hp
    rcases mem_boundedWeakSubmodularTriples_iff.mp hp with ⟨hST, hTB, hi⟩
    exact h hST hTB hi
  · simp [boundedWeakSubmodularityConst, hne, hc0]

/-- `boundedWeakSubmodularityConst f B` is monotone in the budget parameter `B`. -/
theorem boundedWeakSubmodularityConst_mono_budget {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    boundedWeakSubmodularityConst f B₁ ≤ boundedWeakSubmodularityConst f B₂ := by
  by_cases hE : Nonempty E
  · refine boundedWeakSubmodularityConst_le f B₁
      (@boundedWeakSubmodularityConst_nonneg _ _ _ hE f B₂) ?_
    intro S T hST hTB₁ i hi
    exact marginalReturn_sub_le_boundedWeakSubmodularityConst f hST (hTB₁.trans hB) hi
  · have hempty₁ : ¬ (boundedWeakSubmodularTriples E B₁).Nonempty := by
      rintro ⟨⟨_, _, e⟩, _⟩
      exact hE ⟨e⟩
    have hempty₂ : ¬ (boundedWeakSubmodularTriples E B₂).Nonempty := by
      rintro ⟨⟨_, _, e⟩, _⟩
      exact hE ⟨e⟩
    simp [boundedWeakSubmodularityConst, hempty₁, hempty₂]

/-- Finite index set of triples `(S, T, i)` with `S ⊆ T`, `(T \ S).card ≤ B`, and `i ∉ T`. -/
@[expose] def sdiffWeakSubmodularTriples (E : Type*) [Fintype E] [DecidableEq E] (B : ℕ) :
    Finset (Finset E × Finset E × E) :=
  {p ∈ (Finset.univ : Finset (Finset E × Finset E × E)) |
    p.1 ⊆ p.2.1 ∧ (p.2.1 \ p.1).card ≤ B ∧ p.2.2 ∉ p.2.1}

@[simp, grind =]
theorem mem_sdiffWeakSubmodularTriples_iff {E : Type*} [Fintype E] [DecidableEq E] {B : ℕ}
    {p : Finset E × Finset E × E} :
    p ∈ sdiffWeakSubmodularTriples E B ↔
      p.1 ⊆ p.2.1 ∧ (p.2.1 \ p.1).card ≤ B ∧ p.2.2 ∉ p.2.1 := by
  simp [sdiffWeakSubmodularTriples]

/-- Set-difference cardinality-`B` additive weak-submodularity constant `ε^Δ_{f, B}`, defaulting
to `0` when the ground set is empty. -/
@[expose] noncomputable def sdiffWeakSubmodularityConst {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (B : ℕ) : ℝ :=
  if h : (sdiffWeakSubmodularTriples E B).Nonempty then
    (sdiffWeakSubmodularTriples E B).sup' h
      (fun p ↦ marginalReturn f p.2.2 p.2.1 - marginalReturn f p.2.2 p.1)
  else
    0

/-- Every valid triple `(S, T, i)` with `S ⊆ T`, `(T \ S).card ≤ B`, and `i ∉ T` has marginal
gain difference bounded by `sdiffWeakSubmodularityConst f B`. -/
theorem marginalReturn_sub_le_sdiffWeakSubmodularityConst
    {E : Type*} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) {B : ℕ}
    {S T : Finset E} (hST : S ⊆ T) (hcard : (T \ S).card ≤ B) {i : E} (hi : i ∉ T) :
    marginalReturn f i T - marginalReturn f i S ≤ sdiffWeakSubmodularityConst f B := by
  have hmem : (S, T, i) ∈ sdiffWeakSubmodularTriples E B :=
    mem_sdiffWeakSubmodularTriples_iff.mpr ⟨hST, hcard, hi⟩
  have hne : (sdiffWeakSubmodularTriples E B).Nonempty := ⟨(S, T, i), hmem⟩
  simp only [sdiffWeakSubmodularityConst, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Finset E × Finset E × E ↦
    marginalReturn f p.2.2 p.2.1 - marginalReturn f p.2.2 p.1) hmem

/-- `sdiffWeakSubmodularityConst f B` is nonnegative on any finite ground set `E`. -/
theorem sdiffWeakSubmodularityConst_nonneg
    {E : Type*} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) (B : ℕ) :
    0 ≤ sdiffWeakSubmodularityConst f B := by
  by_cases hE : Nonempty E
  · obtain ⟨e⟩ := hE
    have h := marginalReturn_sub_le_sdiffWeakSubmodularityConst f (B := B)
      (Finset.Subset.refl ∅) (by simp) (Finset.notMem_empty e)
    simpa using h
  · have hempty : ¬ (sdiffWeakSubmodularTriples E B).Nonempty := by
      rintro ⟨⟨_, _, e⟩, _⟩
      exact hE ⟨e⟩
    simp [sdiffWeakSubmodularityConst, hempty]

/-- Any `c ≥ 0` bounding `marginalReturn f i T - marginalReturn f i S` for all `S ⊆ T` with
`(T \ S).card ≤ B` and `i ∉ T` bounds `sdiffWeakSubmodularityConst f B`. -/
theorem sdiffWeakSubmodularityConst_le {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (B : ℕ) {c : ℝ} (hc0 : 0 ≤ c)
    (h : ∀ ⦃S T : Finset E⦄, S ⊆ T → (T \ S).card ≤ B → ∀ ⦃i : E⦄, i ∉ T →
      marginalReturn f i T - marginalReturn f i S ≤ c) :
    sdiffWeakSubmodularityConst f B ≤ c := by
  by_cases hne : (sdiffWeakSubmodularTriples E B).Nonempty
  · simp only [sdiffWeakSubmodularityConst, hne, ↓reduceDIte, Finset.sup'_le_iff]
    intro p hp
    rcases mem_sdiffWeakSubmodularTriples_iff.mp hp with ⟨hST, hcard, hi⟩
    exact h hST hcard hi
  · simp [sdiffWeakSubmodularityConst, hne, hc0]

/-- `boundedWeakSubmodularityConst f B ≤ sdiffWeakSubmodularityConst f B` since `T.card ≤ B`
implies `(T \ S).card ≤ B`. -/
theorem boundedWeakSubmodularityConst_le_sdiffWeakSubmodularityConst
    {E : Type*} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) (B : ℕ) :
    boundedWeakSubmodularityConst f B ≤ sdiffWeakSubmodularityConst f B := by
  refine boundedWeakSubmodularityConst_le f B (sdiffWeakSubmodularityConst_nonneg f B) ?_
  intro S T hST hTB i hi
  exact marginalReturn_sub_le_sdiffWeakSubmodularityConst f hST
    ((Finset.card_le_card Finset.sdiff_subset).trans hTB) hi

end WeakSubmodularityDefs

/-! ### Telescoping and partition-matroid / cardinality greedy engines -/

section PartitionGreedyEngine

/-- Weak-submodular set-union telescoping bound: if `f` is monotone and
`marginalReturn f u T - marginalReturn f u (S_step u) ≤ ε` (with `0 ≤ ε`) for every `u ∈ A` and
every intermediate set `T₀ ⊆ T ⊆ T₀ ∪ A` with `u ∉ T`, then
`f (T₀ ∪ A) - f T₀ ≤ (∑ u ∈ A, marginalReturn f u (S_step u)) + A.card * ε`. -/
theorem sub_le_sum_marginalReturn_add_card_mul {Q : Type*} [DecidableEq Q]
    {f : Finset Q → ℝ} (hf : Monotone f) {ε : ℝ} (hε : 0 ≤ ε)
    (T₀ A : Finset Q) (S_step : Q → Finset Q)
    (hweak : ∀ u ∈ A, ∀ T : Finset Q, T₀ ⊆ T → T ⊆ T₀ ∪ A → u ∉ T →
      marginalReturn f u T - marginalReturn f u (S_step u) ≤ ε) :
    f (T₀ ∪ A) - f T₀ ≤
      (∑ u ∈ A, marginalReturn f u (S_step u)) + (A.card : ℝ) * ε := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert u A hu ih =>
    have hweak_A : ∀ a ∈ A, ∀ T : Finset Q, T₀ ⊆ T → T ⊆ T₀ ∪ A → a ∉ T →
        marginalReturn f a T - marginalReturn f a (S_step a) ≤ ε := by
      intro a ha T hT₀ hTA haT
      refine hweak a (Finset.mem_insert_of_mem ha) T hT₀ (hTA.trans ?_) haT
      exact Finset.union_subset_union Finset.Subset.rfl (Finset.subset_insert u A)
    have hih := ih hweak_A
    have hu_gain : f (T₀ ∪ insert u A) - f (T₀ ∪ A) ≤ marginalReturn f u (S_step u) + ε := by
      rw [Finset.union_insert, ← marginalReturn_def]
      by_cases hu_mem : u ∈ T₀ ∪ A
      · rw [marginalReturn_of_mem f hu_mem]
        exact add_nonneg (hf.marginalReturn_nonneg u (S_step u)) hε
      · have h1 := hweak u (Finset.mem_insert_self u A) (T₀ ∪ A)
          Finset.subset_union_left
          (Finset.union_subset_union Finset.Subset.rfl (Finset.subset_insert u A))
          hu_mem
        linarith
    rw [Finset.sum_insert hu, Finset.card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one]
    linarith

/-- Feasible partition-matroid candidate pool at state `S`: elements `q ∈ Finset.univ \ S` whose
insertion into `S` preserves injectivity of `blockId`. -/
@[expose] noncomputable def feasiblePartitionPool {Q V : Type*} [Fintype Q] [DecidableEq Q]
    (blockId : Q → V) (S : Finset Q) : Finset Q :=
  @Finset.filter Q (fun q ↦ Set.InjOn blockId ((insert q S : Finset Q) : Set Q))
    (Classical.decPred _) ((Finset.univ : Finset Q) \ S)

@[simp, grind =]
theorem mem_feasiblePartitionPool_iff {Q V : Type*} [Fintype Q] [DecidableEq Q]
    {blockId : Q → V} {S : Finset Q} {q : Q} :
    q ∈ feasiblePartitionPool blockId S ↔
      q ∉ S ∧ Set.InjOn blockId ((insert q S : Finset Q) : Set Q) := by
  simp [feasiblePartitionPool]

/-- When `blockId` is injective on `S`, `q ∈ feasiblePartitionPool blockId S` holds if and only if
`q ∉ S` and no element `p ∈ S` shares `blockId p = blockId q`. -/
theorem mem_feasiblePartitionPool_iff_forall_ne {Q V : Type*} [Fintype Q] [DecidableEq Q]
    {blockId : Q → V} {S : Finset Q} (hS : Set.InjOn blockId (S : Set Q))
    {q : Q} :
    q ∈ feasiblePartitionPool blockId S ↔ q ∉ S ∧ ∀ p ∈ S, blockId p ≠ blockId q := by
  rw [mem_feasiblePartitionPool_iff]
  refine and_congr_right fun hq ↦ ?_
  rw [Finset.coe_insert, Set.injOn_insert hq]
  refine ⟨fun h p hp hid ↦ h.2 ⟨p, hp, hid⟩, fun h ↦ ⟨hS, ?_⟩⟩
  rintro ⟨p, hp, hid⟩
  exact h p hp hid

/-- When `blockId` is globally injective, `feasiblePartitionPool blockId S` equals
`Finset.univ \ S`. -/
theorem feasiblePartitionPool_eq_univ_sdiff_of_injective {Q V : Type*} [Fintype Q] [DecidableEq Q]
    {blockId : Q → V} (hinj : Function.Injective blockId) (S : Finset Q) :
    feasiblePartitionPool blockId S = (Finset.univ : Finset Q) \ S := by
  ext q
  simp only [mem_feasiblePartitionPool_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
    and_iff_left_iff_imp]
  intro _
  exact hinj.injOn

/-- Relational specification of a `B`-step partition-matroid greedy trajectory `(S_seq, s_seq)`
for set function `f` and block assignment `blockId`. -/
@[expose] def IsPartitionGreedyTrajectory {Q V : Type*} [Fintype Q] [DecidableEq Q]
    (f : Finset Q → ℝ) (blockId : Q → V) (B : ℕ)
    (S_seq : ℕ → Finset Q) (s_seq : ℕ → Q) : Prop :=
  S_seq 0 = ∅ ∧
    ∀ r < B,
      s_seq r ∈ feasiblePartitionPool blockId (S_seq r) ∧
        S_seq (r + 1) = insert (s_seq r) (S_seq r) ∧
        ∀ q ∈ feasiblePartitionPool blockId (S_seq r),
          marginalReturn f q (S_seq r) ≤ marginalReturn f (s_seq r) (S_seq r)

/-- Along any `IsPartitionGreedyTrajectory`, each prefix `S_seq r` (`r ≤ B`) is `blockId`-injective
and has cardinality `r`. -/
theorem IsPartitionGreedyTrajectory.injOn_and_card {Q V : Type*} [Fintype Q] [DecidableEq Q]
    {f : Finset Q → ℝ} {blockId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsPartitionGreedyTrajectory f blockId B S_seq s_seq) {r : ℕ} (hr : r ≤ B) :
    Set.InjOn blockId (S_seq r : Set Q) ∧ (S_seq r).card = r := by
  induction r with
  | zero =>
    rw [h.1]
    simp
  | succ m ih =>
    have hm : m < B := Nat.lt_of_succ_le hr
    rcases ih (Nat.le_of_lt hm) with ⟨_, hcard⟩
    rcases h.2 m hm with ⟨hmem, hsucc, _⟩
    rcases mem_feasiblePartitionPool_iff.mp hmem with ⟨hnotMem, hinj_ins⟩
    rw [hsucc]
    exact ⟨hinj_ins, by rw [Finset.card_insert_of_notMem hnotMem, hcard]⟩

/-- Monotonicity of `S_seq` along a `B`-step partition greedy trajectory: `S_seq r₁ ⊆ S_seq r₂`
for `r₁ ≤ r₂ ≤ B`. -/
theorem IsPartitionGreedyTrajectory.subset_of_le {Q V : Type*} [Fintype Q] [DecidableEq Q]
    {f : Finset Q → ℝ} {blockId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsPartitionGreedyTrajectory f blockId B S_seq s_seq) {r₁ r₂ : ℕ}
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ B) :
    S_seq r₁ ⊆ S_seq r₂ := by
  induction r₂ with
  | zero =>
    have hr₁ : r₁ = 0 := Nat.eq_zero_of_le_zero hr₁₂
    subst hr₁
    exact Finset.Subset.rfl
  | succ m ih =>
    rcases Nat.of_le_succ hr₁₂ with hle | rfl
    · have hm : m < B := Nat.lt_of_succ_le hr₂
      refine (ih hle (Nat.le_of_lt hm)).trans ?_
      rw [(h.2 m hm).2.1]
      exact Finset.subset_insert _ _
    · exact Finset.Subset.rfl

/-- For every `r < B`, the greedy step element `s_seq r` satisfies `s_seq r ∈ S_seq B` and
`s_seq r ∉ S_seq r`. -/
theorem IsPartitionGreedyTrajectory.s_seq_mem_and_notMem {Q V : Type*} [Fintype Q]
    [DecidableEq Q] {f : Finset Q → ℝ} {blockId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsPartitionGreedyTrajectory f blockId B S_seq s_seq) {r : ℕ} (hr : r < B) :
    s_seq r ∈ S_seq B ∧ s_seq r ∉ S_seq r := by
  rcases h.2 r hr with ⟨hmem, hsucc, _⟩
  have hnotMem : s_seq r ∉ S_seq r := (mem_feasiblePartitionPool_iff.mp hmem).1
  have hmem_succ : s_seq r ∈ S_seq (r + 1) := by
    rw [hsucc]
    exact Finset.mem_insert_self _ _
  exact ⟨h.subset_of_le hr le_rfl hmem_succ, hnotMem⟩

/-- Every element `x ∈ S_seq m` (`m ≤ B`) equals `s_seq r` for some `r < m`. -/
theorem IsPartitionGreedyTrajectory.exists_lt_eq_s_seq {Q V : Type*} [Fintype Q]
    [DecidableEq Q] {f : Finset Q → ℝ} {blockId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsPartitionGreedyTrajectory f blockId B S_seq s_seq) {m : ℕ} (hm : m ≤ B)
    {x : Q} (hx : x ∈ S_seq m) :
    ∃ r < m, x = s_seq r := by
  induction m with
  | zero =>
    rw [h.1] at hx
    exact False.elim (Finset.notMem_empty x hx)
  | succ k ih =>
    have hk : k < B := Nat.lt_of_succ_le hm
    rw [(h.2 k hk).2.1] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx_prev
    · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · obtain ⟨r, hrk, rfl⟩ := ih (Nat.le_of_lt hk) hx_prev
      exact ⟨r, Nat.lt_succ_of_lt hrk, rfl⟩

/-- Distinct greedy iterations `r₁, r₂ < B` select elements with distinct block identifiers. -/
theorem IsPartitionGreedyTrajectory.injOn_comp_s_seq {Q V : Type*} [Fintype Q]
    [DecidableEq Q] {f : Finset Q → ℝ} {blockId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsPartitionGreedyTrajectory f blockId B S_seq s_seq) :
    Set.InjOn (blockId ∘ s_seq) (Finset.range B : Set ℕ) := by
  intro r₁ hr₁ r₂ hr₂ hid
  have hr₁B : r₁ < B := Finset.mem_range.mp hr₁
  have hr₂B : r₂ < B := Finset.mem_range.mp hr₂
  have hSB : Set.InjOn blockId (S_seq B : Set Q) := (h.injOn_and_card le_rfl).1
  have hs_eq : s_seq r₁ = s_seq r₂ :=
    hSB (h.s_seq_mem_and_notMem hr₁B).1 (h.s_seq_mem_and_notMem hr₂B).1 hid
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hmem : s_seq r₁ ∈ S_seq r₂ := by
      have h1 : s_seq r₁ ∈ S_seq (r₁ + 1) := by
        rw [(h.2 r₁ hr₁B).2.1]
        exact Finset.mem_insert_self _ _
      exact h.subset_of_le hlt (Nat.le_of_lt hr₂B) h1
    rw [hs_eq] at hmem
    exact False.elim ((h.s_seq_mem_and_notMem hr₂B).2 hmem)
  · rfl
  · have hmem : s_seq r₂ ∈ S_seq r₁ := by
      have h1 : s_seq r₂ ∈ S_seq (r₂ + 1) := by
        rw [(h.2 r₂ hr₂B).2.1]
        exact Finset.mem_insert_self _ _
      exact h.subset_of_le hgt (Nat.le_of_lt hr₁B) h1
    rw [← hs_eq] at hmem
    exact False.elim ((h.s_seq_mem_and_notMem hr₁B).2 hmem)

/-- Telescoping sum of step marginal gains along `IsPartitionGreedyTrajectory`:
`∑ r ∈ Finset.range m, marginalReturn f (s_seq r) (S_seq r) = f (S_seq m) - f ∅` for `m ≤ B`. -/
theorem IsPartitionGreedyTrajectory.sum_marginalReturn_eq {Q V : Type*} [Fintype Q]
    [DecidableEq Q] {f : Finset Q → ℝ} {blockId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (h : IsPartitionGreedyTrajectory f blockId B S_seq s_seq) {m : ℕ} (hm : m ≤ B) :
    ∑ r ∈ Finset.range m, marginalReturn f (s_seq r) (S_seq r) = f (S_seq m) - f ∅ := by
  induction m with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, h.1, sub_self]
  | succ r ih =>
    have hr : r < B := Nat.lt_of_succ_le hm
    rw [Finset.sum_range_succ, ih (Nat.le_of_lt hr), (h.2 r hr).2.1, marginalReturn_def]
    ring

/-- Canonical one-step partition-matroid greedy operator maximizing `marginalReturn f` over
`feasiblePartitionPool blockId S`. -/
@[expose] noncomputable def canonicalPartitionGreedyStep {Q V : Type*} [Fintype Q]
    [DecidableEq Q] (f : Finset Q → ℝ) (blockId : Q → V) (S : Finset Q) :
    Finset Q :=
  greedyPoolStep (marginalReturn f) (feasiblePartitionPool blockId S) S

/-- Canonical iterated partition-matroid greedy sequence starting from `∅`. -/
@[expose] noncomputable def canonicalPartitionGreedySeq {Q V : Type*} [Fintype Q]
    [DecidableEq Q] (f : Finset Q → ℝ) (blockId : Q → V) : ℕ → Finset Q
  | 0 => ∅
  | t + 1 => canonicalPartitionGreedyStep f blockId (canonicalPartitionGreedySeq f blockId t)

private lemma canonicalPartitionGreedySeq_mono {Q V : Type*} [Fintype Q]
    [DecidableEq Q] (f : Finset Q → ℝ) (blockId : Q → V) :
    Monotone (canonicalPartitionGreedySeq f blockId) :=
  monotone_nat_of_le_succ fun t ↦
    subset_greedyPoolStep (marginalReturn f)
      (feasiblePartitionPool blockId (canonicalPartitionGreedySeq f blockId t))
      (canonicalPartitionGreedySeq f blockId t)

/-- Whenever `B ≤ ((Finset.univ : Finset Q).image blockId).card` and `[Nonempty Q]`,
`canonicalPartitionGreedySeq f blockId` is realized by a valid `B`-step
`IsPartitionGreedyTrajectory`. -/
theorem exists_isPartitionGreedyTrajectory_canonical {Q V : Type*} [Fintype Q]
    [DecidableEq Q] [DecidableEq V] [Nonempty Q]
    (f : Finset Q → ℝ) (blockId : Q → V) {B : ℕ}
    (hB : B ≤ ((Finset.univ : Finset Q).image blockId).card) :
    ∃ s_seq : ℕ → Q,
      IsPartitionGreedyTrajectory f blockId B (canonicalPartitionGreedySeq f blockId) s_seq := by
  let S_seq := canonicalPartitionGreedySeq f blockId
  have hpool_of_card : ∀ S : Finset Q, Set.InjOn blockId (S : Set Q) → S.card < B →
      (feasiblePartitionPool blockId S).Nonempty := by
    intro S hinj hcard
    have hlt : (S.image blockId).card < ((Finset.univ : Finset Q).image blockId).card := by
      calc
        (S.image blockId).card ≤ S.card := Finset.card_image_le
        _ < B := hcard
        _ ≤ ((Finset.univ : Finset Q).image blockId).card := hB
    obtain ⟨v, hv_univ, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv_univ
    refine ⟨q, (mem_feasiblePartitionPool_iff_forall_ne hinj).mpr ⟨?_, ?_⟩⟩
    · intro hqS
      exact hv_not (Finset.mem_image_of_mem blockId hqS)
    · intro p hp hid
      exact hv_not (hid ▸ Finset.mem_image_of_mem blockId hp)
  have hstep : ∀ r ≤ B, Set.InjOn blockId (S_seq r : Set Q) ∧ (S_seq r).card = r := by
    intro r hr
    induction r with
    | zero => simp [S_seq, canonicalPartitionGreedySeq]
    | succ m ih =>
      have hm : m < B := Nat.lt_of_succ_le hr
      rcases ih (Nat.le_of_lt hm) with ⟨hinj, hcard⟩
      have hpool_ne := hpool_of_card (S_seq m) hinj (by rw [hcard]; exact hm)
      obtain ⟨sStar, hmem, heq, _⟩ :=
        exists_mem_greedyPoolStep (score := marginalReturn f) (S := S_seq m) hpool_ne
      rcases mem_feasiblePartitionPool_iff.mp hmem with ⟨hnotMem, hinj_ins⟩
      change Set.InjOn blockId
        (greedyPoolStep (marginalReturn f) (feasiblePartitionPool blockId (S_seq m))
          (S_seq m) : Set Q) ∧
        (greedyPoolStep (marginalReturn f) (feasiblePartitionPool blockId (S_seq m))
          (S_seq m)).card = m + 1
      rw [heq]
      exact ⟨hinj_ins, by rw [Finset.card_insert_of_notMem hnotMem, hcard]⟩
  have hpool : ∀ r < B, (feasiblePartitionPool blockId (S_seq r)).Nonempty := fun r hr ↦
    let ⟨hinj, hcard⟩ := hstep r (Nat.le_of_lt hr)
    hpool_of_card (S_seq r) hinj (by rw [hcard]; exact hr)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  let s_seq : ℕ → Q := fun r ↦
    if hr : r < B then
      Classical.choose (exists_mem_greedyPoolStep
        (score := marginalReturn f) (S := S_seq r) (hpool r hr))
    else
      q₀
  refine ⟨s_seq, rfl, fun r hr ↦ ?_⟩
  have hspec := Classical.choose_spec
    (exists_mem_greedyPoolStep (score := marginalReturn f) (S := S_seq r) (hpool r hr))
  have hs_eq : s_seq r = Classical.choose
      (exists_mem_greedyPoolStep (score := marginalReturn f) (S := S_seq r) (hpool r hr)) := by
    simp [s_seq, hr]
  rw [hs_eq]
  exact ⟨hspec.1, hspec.2.1, hspec.2.2⟩

private lemma exists_conflictAvoiding_step_inj {Q V : Type*}
    (blockId : Q → V) (s_seq : ℕ → Q) (A : Finset Q) (R : Finset ℕ)
    (hA : Set.InjOn blockId (A : Set Q))
    (hR : Set.InjOn (blockId ∘ s_seq) (R : Set ℕ))
    (hcard : A.card ≤ R.card) :
    ∃ π : Q → ℕ,
      (∀ u ∈ A, π u ∈ R) ∧
        Set.InjOn π (A : Set Q) ∧
        (∀ u ∈ A, ∀ r ∈ R, blockId (s_seq r) = blockId u → π u = r) := by
  classical
  induction A using Finset.induction_on generalizing R with
  | empty => refine ⟨fun _ ↦ 0, by simp, by simp, by simp⟩
  | @insert u A hu ih =>
    have hA_inj : Set.InjOn blockId (A : Set Q) := hA.mono (Finset.subset_insert u A)
    have hcard_u : A.card + 1 ≤ R.card := by
      rwa [Finset.card_insert_of_notMem hu] at hcard
    have hex_r₀ : ∃ r₀ ∈ R,
        (∀ r ∈ R, blockId (s_seq r) = blockId u → r = r₀) ∧
          (∀ a ∈ A, blockId (s_seq r₀) ≠ blockId a) := by
      by_cases hhit : ∃ r₀ ∈ R, blockId (s_seq r₀) = blockId u
      · obtain ⟨r₀, hr₀R, hid₀⟩ := hhit
        refine ⟨r₀, hr₀R, fun r hr hid ↦ hR hr hr₀R (hid.trans hid₀.symm), fun a ha hid ↦ ?_⟩
        have heq : a = u :=
          hA (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self u A)
            (hid.symm.trans hid₀)
        exact hu (heq ▸ ha)
      · push Not at hhit
        have hlt : (A.image blockId).card < (R.image (blockId ∘ s_seq)).card := by
          calc
            (A.image blockId).card ≤ A.card := Finset.card_image_le
            _ < A.card + 1 := Nat.lt_succ_self A.card
            _ ≤ R.card := hcard_u
            _ = (R.image (blockId ∘ s_seq)).card := (Finset.card_image_of_injOn hR).symm
        obtain ⟨s, hsR, hsA⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨r₀, hr₀R, rfl⟩ := Finset.mem_image.mp hsR
        refine ⟨r₀, hr₀R, fun r hr hid ↦ False.elim (hhit r hr hid), fun a ha hid ↦ ?_⟩
        have hmem : (blockId ∘ s_seq) r₀ ∈ A.image blockId := by
          simpa [Function.comp_apply, hid] using Finset.mem_image_of_mem blockId ha
        exact hsA hmem
    obtain ⟨r₀, hr₀R, hr₀_u, hr₀_A⟩ := hex_r₀
    have hR'_inj : Set.InjOn (blockId ∘ s_seq) ((R.erase r₀) : Set ℕ) :=
      hR.mono (Finset.erase_subset r₀ R)
    have hcard' : A.card ≤ (R.erase r₀).card := by
      rw [Finset.card_erase_of_mem hr₀R]
      omega
    obtain ⟨π₀, hπ₀_mem, hπ₀_inj, hπ₀_hit⟩ := ih (R.erase r₀) hA_inj hR'_inj hcard'
    let π : Q → ℕ := fun x ↦ if x = u then r₀ else π₀ x
    refine ⟨π, ?_, ?_, ?_⟩
    · intro x hx
      dsimp [π]
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · simp [hr₀R]
      · have hx_ne : x ≠ u := fun h ↦ hu (h ▸ hxA)
        simp only [hx_ne, ↓reduceIte]
        exact Finset.mem_of_mem_erase (hπ₀_mem x hxA)
    · intro x hx y hy hxy
      dsimp [π] at hxy
      rcases Finset.mem_insert.mp hx with hxu | hxA <;>
        rcases Finset.mem_insert.mp hy with hyu | hyA
      · exact hxu.trans hyu.symm
      · have hy_ne : y ≠ u := fun h ↦ hu (h ▸ hyA)
        simp only [hxu, hy_ne, ↓reduceIte] at hxy
        exact False.elim ((Finset.ne_of_mem_erase (hπ₀_mem y hyA)) hxy.symm)
      · have hx_ne : x ≠ u := fun h ↦ hu (h ▸ hxA)
        simp only [hx_ne, hyu, ↓reduceIte] at hxy
        exact False.elim ((Finset.ne_of_mem_erase (hπ₀_mem x hxA)) hxy)
      · have hx_ne : x ≠ u := fun h ↦ hu (h ▸ hxA)
        have hy_ne : y ≠ u := fun h ↦ hu (h ▸ hyA)
        simp only [hx_ne, hy_ne, ↓reduceIte] at hxy
        exact hπ₀_inj hxA hyA hxy
    · intro x hx r hr hid
      dsimp [π]
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · simp [(hr₀_u r hr hid).symm]
      · have hx_ne : x ≠ u := fun h ↦ hu (h ▸ hxA)
        simp only [hx_ne, ↓reduceIte]
        have hr_ne : r ≠ r₀ := fun h ↦ hr₀_A x hxA (h ▸ hid)
        exact hπ₀_hit x hxA r (Finset.mem_erase.mpr ⟨hr_ne, hr⟩) hid

private lemma step_bound_of_conflictAvoiding {Q V : Type*} [Fintype Q] [DecidableEq Q]
    {f : Finset Q → ℝ} (hf : Monotone f) {blockId : Q → V} {B : ℕ}
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsPartitionGreedyTrajectory f blockId B S_seq s_seq)
    {S_opt : Finset Q} {π : Q → ℕ}
    (hπ_mem : ∀ u ∈ S_opt, π u ∈ Finset.range B)
    (hπ_hit : ∀ u ∈ S_opt, ∀ r ∈ Finset.range B, blockId (s_seq r) = blockId u → π u = r) :
    ∀ u ∈ S_opt, marginalReturn f u (S_seq (π u)) ≤
      marginalReturn f (s_seq (π u)) (S_seq (π u)) := by
  intro u hu
  have hπB : π u < B := Finset.mem_range.mp (hπ_mem u hu)
  by_cases hu_mem : u ∈ S_seq (π u)
  · rw [marginalReturn_of_mem f hu_mem]
    exact hf.marginalReturn_nonneg _ _
  · have hinj_π : Set.InjOn blockId (S_seq (π u) : Set Q) :=
      (hgreedy.injOn_and_card (Nat.le_of_lt hπB)).1
    have hcand : u ∈ feasiblePartitionPool blockId (S_seq (π u)) := by
      rw [mem_feasiblePartitionPool_iff_forall_ne hinj_π]
      refine ⟨hu_mem, fun q hq hid ↦ ?_⟩
      obtain ⟨r, hr_lt, rfl⟩ := hgreedy.exists_lt_eq_s_seq (Nat.le_of_lt hπB) hq
      have hπ_eq : π u = r :=
        hπ_hit u hu r (Finset.mem_range.mpr (hr_lt.trans hπB)) hid
      omega
    exact (hgreedy.2 (π u) hπB).2.2 u hcand

/-- **Partition-matroid `1/2`-approximation under set-difference weak submodularity**:
for any monotone set function `f` with `f ∅ = 0`, budget `B ≥ 1`, `B`-step partition greedy
trajectory `(S_seq, s_seq)`, `blockId`-injective subset `S_opt` with `S_opt.card ≤ B`, and
`ε ≥ 0` bounding `marginalReturn f u T - marginalReturn f u S ≤ ε` whenever `S ⊆ T`,
`(T \ S).card ≤ B`, and `u ∉ T`,
`f (S_seq B) ≥ (1 / 2) * (f S_opt - (B - 1) * ε)`. -/
theorem greedy_partitionMatroid_approx_sdiff {Q V : Type*} [Fintype Q] [DecidableEq Q]
    {f : Finset Q → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    {blockId : Q → V} {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsPartitionGreedyTrajectory f blockId B S_seq s_seq)
    {S_opt : Finset Q} (hopt_inj : Set.InjOn blockId (S_opt : Set Q))
    (hopt_card : S_opt.card ≤ B)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hweak : ∀ ⦃S T : Finset Q⦄, S ⊆ T → (T \ S).card ≤ B → ∀ ⦃u : Q⦄, u ∉ T →
      marginalReturn f u T - marginalReturn f u S ≤ ε) :
    (1 / 2 : ℝ) * (f S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤ f (S_seq B) := by
  have hcard_opt : S_opt.card ≤ (Finset.range B).card := by simpa using hopt_card
  obtain ⟨π, hπ_mem, hπ_inj, hπ_hit⟩ :=
    exists_conflictAvoiding_step_inj blockId s_seq S_opt (Finset.range B)
      hopt_inj hgreedy.injOn_comp_s_seq hcard_opt
  have hstep_bound := step_bound_of_conflictAvoiding hf hgreedy hπ_mem hπ_hit
  let U_last : Finset Q := {u ∈ S_opt | π u = B - 1}
  let A_step : ℕ → Finset Q := fun k ↦ {u ∈ S_opt | π u < k}
  have hsplit : S_opt = U_last ∪ A_step (B - 1) := by
    ext u
    simp only [U_last, A_step, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hu ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hπB : π u < B := Finset.mem_range.mp (hπ_mem u hu)
    rcases (by omega : π u = B - 1 ∨ π u < B - 1) with h1 | h2
    · exact Or.inl ⟨hu, h1⟩
    · exact Or.inr ⟨hu, h2⟩
  have hdisj_UA : Disjoint U_last (A_step (B - 1)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 := (Finset.mem_filter.mp hu1).2
    have h2 := (Finset.mem_filter.mp hu2).2
    omega
  let T₀ : Finset Q := S_seq (B - 1) ∪ U_last
  have hT₀_gain : f T₀ - f (S_seq (B - 1)) ≤
      ∑ u ∈ U_last, marginalReturn f (s_seq (π u)) (S_seq (π u)) := by
    have hU_card : U_last.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
      rcases Finset.mem_filter.mp hu₁ with ⟨hu₁S, hπ₁⟩
      rcases Finset.mem_filter.mp hu₂ with ⟨hu₂S, hπ₂⟩
      exact hπ_inj hu₁S hu₂S (hπ₁.trans hπ₂.symm)
    by_cases hU_empty : U_last = ∅
    · simp [T₀, hU_empty]
    · obtain ⟨u₀, hu₀⟩ := Finset.ne_empty_iff_nonempty.mp hU_empty
      have hU_eq : U_last = {u₀} := by
        ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ (Finset.mem_singleton.mp hx) ▸ hu₀⟩
        exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hU_card x hx u₀ hu₀)
      rcases Finset.mem_filter.mp hu₀ with ⟨hu₀S, hπ₀⟩
      have hT₀_eq : T₀ = insert u₀ (S_seq (B - 1)) := by simp [T₀, hU_eq]
      rw [hT₀_eq, hU_eq, Finset.sum_singleton, ← marginalReturn_def, ← hπ₀]
      exact hstep_bound u₀ hu₀S
  have hA_gain : ∀ k ≤ B - 1,
      f (T₀ ∪ A_step k) - f T₀ ≤
        (∑ u ∈ A_step k, marginalReturn f (s_seq (π u)) (S_seq (π u))) + (k : ℝ) * ε := by
    intro k hk
    induction k with
    | zero =>
      have hA0 : A_step 0 = ∅ := by
        ext u
        simp [A_step]
      simp [hA0]
    | succ m ih =>
      have hm : m < B - 1 := Nat.lt_of_succ_le hk
      have hih := ih (Nat.le_of_lt hm)
      let D : Finset Q := {u ∈ S_opt | π u = m}
      have hA_succ : A_step (m + 1) = A_step m ∪ D := by
        ext u
        simp only [A_step, D, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun ⟨hu, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases (by omega : π u < m ∨ π u = m) with h1 | h2
          · exact Or.inl ⟨hu, h1⟩
          · exact Or.inr ⟨hu, h2⟩
        · rcases h with ⟨hu, h1⟩ | ⟨hu, h2⟩
          · exact ⟨hu, by omega⟩
          · exact ⟨hu, by omega⟩
      have hdisj_AD : Disjoint (A_step m) D := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h1 := (Finset.mem_filter.mp hu1).2
        have h2 := (Finset.mem_filter.mp hu2).2
        omega
      have hD_card : D.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
        rcases Finset.mem_filter.mp hu₁ with ⟨hu₁S, hπ₁⟩
        rcases Finset.mem_filter.mp hu₂ with ⟨hu₂S, hπ₂⟩
        exact hπ_inj hu₁S hu₂S (hπ₁.trans hπ₂.symm)
      by_cases hD_empty : D = ∅
      · rw [hA_succ, hD_empty, Finset.union_empty, Nat.cast_add, Nat.cast_one]
        linarith
      · obtain ⟨u_m, hu_m⟩ := Finset.ne_empty_iff_nonempty.mp hD_empty
        have hD_eq : D = {u_m} := by
          ext x
          refine ⟨fun hx ↦ ?_, fun hx ↦ (Finset.mem_singleton.mp hx) ▸ hu_m⟩
          exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hD_card x hx u_m hu_m)
        rcases Finset.mem_filter.mp hu_m with ⟨hu_mS, hπ_m⟩
        have hT_succ : T₀ ∪ A_step (m + 1) = insert u_m (T₀ ∪ A_step m) := by
          rw [hA_succ, hD_eq, ← Finset.union_assoc, Finset.union_singleton]
        have hSm_sub : S_seq m ⊆ T₀ ∪ A_step m := by
          refine (hgreedy.subset_of_le (Nat.le_of_lt hm) (Nat.sub_le B 1)).trans ?_
          exact Finset.subset_union_left.trans Finset.subset_union_left
        have hsdiff_card : ((T₀ ∪ A_step m) \ S_seq m).card ≤ B := by
          have hsub_sdiff : (T₀ ∪ A_step m) \ S_seq m ⊆
              (S_seq (B - 1) \ S_seq m) ∪ (U_last ∪ A_step m) := by
            intro q hq
            rcases Finset.mem_sdiff.mp hq with ⟨hq_in, hq_not⟩
            rcases Finset.mem_union.mp hq_in with hqT₀ | hqA
            · rcases Finset.mem_union.mp hqT₀ with hqSB | hqU
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqSB, hq_not⟩)
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ hqU)
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ hqA)
          have hcard1 : (S_seq (B - 1) \ S_seq m).card = (B - 1) - m := by
            rw [Finset.card_sdiff_of_subset
              (hgreedy.subset_of_le (Nat.le_of_lt hm) (Nat.sub_le B 1)),
              (hgreedy.injOn_and_card (Nat.sub_le B 1)).2,
              (hgreedy.injOn_and_card (Nat.le_of_lt (hm.trans_le (Nat.sub_le B 1)))).2]
          have hcard2 : (U_last ∪ A_step m).card ≤ m + 1 := by
            have hsub_img : (U_last ∪ A_step m).image π ⊆ insert (B - 1) (Finset.range m) := by
              intro r hr
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
              rcases Finset.mem_union.mp hx with hxU | hxA
              · rw [(Finset.mem_filter.mp hxU).2]
                exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_range.mpr (Finset.mem_filter.mp hxA).2)
            have hinj_UA : Set.InjOn π ((U_last ∪ A_step m : Finset Q) : Set Q) := by
              refine hπ_inj.mono fun x hx ↦ ?_
              rcases Finset.mem_union.mp hx with hxU | hxA
              · exact (Finset.mem_filter.mp hxU).1
              · exact (Finset.mem_filter.mp hxA).1
            rw [← Finset.card_image_of_injOn hinj_UA]
            exact (Finset.card_le_card hsub_img).trans
              ((Finset.card_insert_le _ _).trans (by simp))
          calc
            ((T₀ ∪ A_step m) \ S_seq m).card
                ≤ ((S_seq (B - 1) \ S_seq m) ∪ (U_last ∪ A_step m)).card :=
                  Finset.card_le_card hsub_sdiff
            _ ≤ (S_seq (B - 1) \ S_seq m).card + (U_last ∪ A_step m).card :=
                  Finset.card_union_le _ _
            _ ≤ ((B - 1) - m) + (m + 1) := Nat.add_le_add hcard1.le hcard2
            _ = B := by omega
        have hum_gain : f (T₀ ∪ A_step (m + 1)) - f (T₀ ∪ A_step m) ≤
            marginalReturn f (s_seq (π u_m)) (S_seq (π u_m)) + ε := by
          rw [hT_succ, ← marginalReturn_def]
          by_cases hum_mem : u_m ∈ T₀ ∪ A_step m
          · rw [marginalReturn_of_mem f hum_mem]
            exact add_nonneg (hf.marginalReturn_nonneg _ _) hε0
          · have h1 := hweak hSm_sub hsdiff_card hum_mem
            have h2 := hstep_bound u_m hu_mS
            rw [hπ_m] at h2 ⊢
            linarith
        have hsum_step :
            ∑ u ∈ A_step (m + 1), marginalReturn f (s_seq (π u)) (S_seq (π u)) =
              (∑ u ∈ A_step m, marginalReturn f (s_seq (π u)) (S_seq (π u))) +
                marginalReturn f (s_seq (π u_m)) (S_seq (π u_m)) := by
          rw [hA_succ, Finset.sum_union hdisj_AD, hD_eq, Finset.sum_singleton]
        rw [hsum_step, Nat.cast_add, Nat.cast_one]
        linarith [hih, hum_gain]
  have hA_B1 := hA_gain (B - 1) le_rfl
  have hsum_U_A :
      (∑ u ∈ U_last, marginalReturn f (s_seq (π u)) (S_seq (π u))) +
        (∑ u ∈ A_step (B - 1), marginalReturn f (s_seq (π u)) (S_seq (π u))) ≤
          f (S_seq B) := by
    rw [← Finset.sum_union hdisj_UA, ← hsplit,
      ← Finset.sum_image (f := fun r ↦ marginalReturn f (s_seq r) (S_seq r)) hπ_inj]
    have hsub_range : S_opt.image π ⊆ Finset.range B := by
      intro r hr
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
      exact hπ_mem u hu
    calc
      ∑ r ∈ S_opt.image π, marginalReturn f (s_seq r) (S_seq r)
          ≤ ∑ r ∈ Finset.range B, marginalReturn f (s_seq r) (S_seq r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_range
              (fun r _ _ ↦ hf.marginalReturn_nonneg _ _)
      _ = f (S_seq B) := by
            rw [hgreedy.sum_marginalReturn_eq le_rfl, hf0, sub_zero]
  have hSopt_le : f S_opt ≤ f (T₀ ∪ A_step (B - 1)) := by
    refine hf ?_
    rw [hsplit]
    exact Finset.union_subset_union Finset.subset_union_right Finset.Subset.rfl
  have hSB1_le : f (S_seq (B - 1)) ≤ f (S_seq B) :=
    hf (hgreedy.subset_of_le (Nat.sub_le B 1) le_rfl)
  linarith

/-- Partition-matroid `1/2`-approximation under global `IsAdditiveWeakSubmodular f ε`. -/
theorem greedy_partitionMatroid_approx {Q V : Type*} [Fintype Q] [DecidableEq Q]
    {f : Finset Q → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    {blockId : Q → V} {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsPartitionGreedyTrajectory f blockId B S_seq s_seq)
    {S_opt : Finset Q} (hopt_inj : Set.InjOn blockId (S_opt : Set Q))
    (hopt_card : S_opt.card ≤ B)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hweak : IsAdditiveWeakSubmodular f ε) :
    (1 / 2 : ℝ) * (f S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤ f (S_seq B) :=
  greedy_partitionMatroid_approx_sdiff hf hf0 hB hgreedy hopt_inj hopt_card hε0
    (fun _ _ hST _ _ huT ↦ hweak hST huT)

private lemma sum_singleton_le_of_superadditive {Q : Type*} [DecidableEq Q]
    {f : Finset Q → ℝ} (hf0 : f ∅ = 0)
    (hsuper : ∀ ⦃A B : Finset Q⦄, Disjoint A B → f A + f B ≤ f (A ∪ B)) (S : Finset Q) :
    ∑ u ∈ S, f {u} ≤ f S := by
  induction S using Finset.induction_on with
  | empty => simp [hf0]
  | @insert u S hu ih =>
    rw [Finset.sum_insert hu, ← Finset.singleton_union]
    have hdisj : Disjoint ({u} : Finset Q) S := Finset.disjoint_singleton_left.mpr hu
    linarith [hsuper hdisj]

private lemma superadditive_le_sum_singleton_add_const {Q : Type*} [Fintype Q] [DecidableEq Q]
    {f : Finset Q → ℝ} (hf0 : f ∅ = 0) {B : ℕ} (hB : 1 ≤ B)
    {S_opt : Finset Q} (hopt_card : S_opt.card ≤ B) :
    f S_opt ≤ (∑ u ∈ S_opt, f {u}) +
      ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B - 1) := by
  by_cases hopt_ne : S_opt.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hopt_ne
    have hNonempty : Nonempty Q := ⟨u₀⟩
    let ε := boundedWeakSubmodularityConst f (B - 1)
    have hε0 : 0 ≤ ε := boundedWeakSubmodularityConst_nonneg f (B - 1)
    let k := S_opt.card
    have hk_pos : 0 < k := Finset.Nonempty.card_pos ⟨u₀, hu₀⟩
    let e : Fin k ≃ S_opt := S_opt.equivFin.symm
    let σ : Fin k → Q := fun r ↦ (e r).val
    have himg_univ : Finset.univ.image σ = S_opt := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, σ]
      refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ (e r).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, ?_⟩⟩
      simp
    have htele : ∑ r : Fin k, marginalReturn f (σ r) ((Finset.Iio r).image σ) = f S_opt := by
      rw [sum_marginalReturn f σ, himg_univ, hf0, sub_zero]
    have hsum_single : ∑ r : Fin k, f {σ r} = ∑ u ∈ S_opt, f {u} := by
      rw [← himg_univ, Finset.sum_image]
      intro r₁ _ r₂ _ h12
      exact e.injective (Subtype.ext h12)
    have hterm : ∀ r : Fin k,
        marginalReturn f (σ r) ((Finset.Iio r).image σ) ≤
          f {σ r} + (if r.val = 0 then (0 : ℝ) else ε) := by
      intro r
      by_cases hr0 : r.val = 0
      · have hIio : Finset.Iio r = ∅ := by
          ext j
          simp only [Finset.mem_Iio, Fin.lt_def, Finset.notMem_empty, iff_false, not_lt]
          omega
        simp [hr0, hIio, marginalReturn_empty, hf0]
      · simp only [hr0, ↓reduceIte]
        let Pr := (Finset.Iio r).image σ
        have hPr_card : Pr.card ≤ B - 1 := by
          have h1 : Pr.card ≤ (Finset.Iio r).card := Finset.card_image_le
          have h2 : (Finset.Iio r).card = r.val := Fin.card_Iio r
          have h3 : r.val < k := r.isLt
          omega
        have hnotMem : σ r ∉ Pr := by
          intro hmem
          obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hmem
          have hje : j = r := e.injective (Subtype.ext hj_eq)
          rw [hje] at hj
          exact lt_irrefl r (Finset.mem_Iio.mp hj)
        have hdiff := marginalReturn_sub_le_boundedWeakSubmodularityConst f
          (Finset.empty_subset Pr) hPr_card hnotMem
        rw [marginalReturn_empty, hf0, sub_zero] at hdiff
        linarith
    have herr_sum : (∑ r : Fin k, if r.val = 0 then (0 : ℝ) else ε) ≤
        ((B - 1 : ℕ) : ℝ) * ε := by
      let r₀ : Fin k := ⟨0, hk_pos⟩
      have hsplit_r₀ := Finset.add_sum_erase Finset.univ
        (fun r : Fin k ↦ if r.val = 0 then (0 : ℝ) else ε) (Finset.mem_univ r₀)
      have hr₀_val : (if r₀.val = 0 then (0 : ℝ) else ε) = 0 := by simp [r₀]
      have herase_val :
          ∑ r ∈ Finset.univ.erase r₀, (if r.val = 0 then (0 : ℝ) else ε) =
            ((k - 1 : ℕ) : ℝ) * ε := by
        have hcongr : ∑ r ∈ Finset.univ.erase r₀, (if r.val = 0 then (0 : ℝ) else ε) =
            ∑ _r ∈ Finset.univ.erase r₀, ε := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
          have hv : r.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [hv]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right hopt_card 1
      have hmul_le : ((k - 1 : ℕ) : ℝ) * ε ≤ ((B - 1 : ℕ) : ℝ) * ε :=
        mul_le_mul_of_nonneg_right hk1_le hε0
      linarith
    calc
      f S_opt = ∑ r : Fin k, marginalReturn f (σ r) ((Finset.Iio r).image σ) := htele.symm
      _ ≤ ∑ r : Fin k, (f {σ r} + (if r.val = 0 then (0 : ℝ) else ε)) :=
            Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (∑ r : Fin k, f {σ r}) + ∑ r : Fin k, (if r.val = 0 then (0 : ℝ) else ε) :=
            Finset.sum_add_distrib
      _ ≤ (∑ u ∈ S_opt, f {u}) + ((B - 1 : ℕ) : ℝ) * ε := by
            rw [hsum_single]
            linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hopt_ne
    subst hopt_ne
    by_cases hE : Nonempty Q
    · have hε0 := @boundedWeakSubmodularityConst_nonneg _ _ _ hE f (B - 1)
      have hmul : 0 ≤ ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B - 1) :=
        mul_nonneg (Nat.cast_nonneg _) hε0
      simp [hf0, hmul]
    · have hempty : ¬ (boundedWeakSubmodularTriples Q (B - 1)).Nonempty := by
        rintro ⟨⟨_, _, e⟩, _⟩
        exact hE ⟨e⟩
      simp [hf0, boundedWeakSubmodularityConst, hempty]

/-- **Partition-matroid `1/2`-approximation for monotone superadditive functions**:
for `f` monotone with `f ∅ = 0` and `f A + f B ≤ f (A ∪ B)` on disjoint sets, `B ≥ 1`, any
`B`-step partition greedy trajectory `(S_seq, s_seq)`, and any `blockId`-injective `S_opt` with
`S_opt.card ≤ B`, `f (S_seq B)` achieves the `1/2`-approximation guarantee with both
`boundedWeakSubmodularityConst f (B - 1)` and `boundedWeakSubmodularityConst f B`. -/
theorem greedy_partitionMatroid_approx_of_superadditive {Q V : Type*} [Fintype Q] [DecidableEq Q]
    {f : Finset Q → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    (hsuper : ∀ ⦃A B : Finset Q⦄, Disjoint A B → f A + f B ≤ f (A ∪ B))
    {blockId : Q → V} {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsPartitionGreedyTrajectory f blockId B S_seq s_seq)
    {S_opt : Finset Q} (hopt_inj : Set.InjOn blockId (S_opt : Set Q))
    (hopt_card : S_opt.card ≤ B) :
    (1 / 2 : ℝ) * (f S_opt - ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B - 1)) ≤
        f (S_seq B) ∧
      (1 / 2 : ℝ) * (f S_opt - ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f B) ≤
        f (S_seq B) := by
  have hcard_opt : S_opt.card ≤ (Finset.range B).card := by simpa using hopt_card
  obtain ⟨π, hπ_mem, hπ_inj, hπ_hit⟩ :=
    exists_conflictAvoiding_step_inj blockId s_seq S_opt (Finset.range B)
      hopt_inj hgreedy.injOn_comp_s_seq hcard_opt
  have hstep_bound := step_bound_of_conflictAvoiding hf hgreedy hπ_mem hπ_hit
  have hsingle_le : ∀ u ∈ S_opt,
      f {u} ≤ marginalReturn f (s_seq (π u)) (S_seq (π u)) := by
    intro u hu
    have hπB : π u < B := Finset.mem_range.mp (hπ_mem u hu)
    have hu_notMem : u ∉ S_seq (π u) := by
      intro hu_mem
      obtain ⟨r, hr_lt, rfl⟩ := hgreedy.exists_lt_eq_s_seq (Nat.le_of_lt hπB) hu_mem
      have hπ_eq : π (s_seq r) = r :=
        hπ_hit (s_seq r) hu r (Finset.mem_range.mpr (hr_lt.trans hπB)) rfl
      omega
    have hdisj : Disjoint ({u} : Finset Q) (S_seq (π u)) :=
      Finset.disjoint_singleton_left.mpr hu_notMem
    have hsup := hsuper hdisj
    rw [Finset.singleton_union] at hsup
    have hmarg : f {u} ≤ marginalReturn f u (S_seq (π u)) := by
      rw [marginalReturn_def]
      linarith
    exact hmarg.trans (hstep_bound u hu)
  have hsum_opt : ∑ u ∈ S_opt, f {u} ≤ f (S_seq B) := by
    calc
      ∑ u ∈ S_opt, f {u}
          ≤ ∑ u ∈ S_opt, marginalReturn f (s_seq (π u)) (S_seq (π u)) :=
            Finset.sum_le_sum hsingle_le
      _ = ∑ r ∈ S_opt.image π, marginalReturn f (s_seq r) (S_seq r) :=
            (Finset.sum_image (f := fun r ↦ marginalReturn f (s_seq r) (S_seq r)) hπ_inj).symm
      _ ≤ ∑ r ∈ Finset.range B, marginalReturn f (s_seq r) (S_seq r) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_)
              (fun r _ _ ↦ hf.marginalReturn_nonneg _ _)
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
            exact hπ_mem u hu
      _ = f (S_seq B) := by
            rw [hgreedy.sum_marginalReturn_eq le_rfl, hf0, sub_zero]
  have htele := superadditive_le_sum_singleton_add_const hf0 hB hopt_card
  have hSB_nonneg : 0 ≤ f (S_seq B) := hf0 ▸ hf (Finset.empty_subset _)
  have hbnd1 :
      (1 / 2 : ℝ) * (f S_opt - ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B - 1)) ≤
        f (S_seq B) := by
    linarith
  refine ⟨hbnd1, ?_⟩
  have hmono_c := boundedWeakSubmodularityConst_mono_budget f (Nat.sub_le B 1)
  have hB1_nonneg : (0 : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul : ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B - 1) ≤
      ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f B :=
    mul_le_mul_of_nonneg_left hmono_c hB1_nonneg
  linarith

/-- **Unconditional partition-matroid `1/2`-approximation for `canonicalPartitionGreedySeq`**:
holds for any finite `Q` (even if `Q` is empty or `B > (Finset.univ.image blockId).card`), any
`1 ≤ B`, and any `blockId`-injective `S_opt` with `S_opt.card ≤ B`. -/
theorem canonicalPartitionGreedySeq_approx_of_superadditive {Q V : Type*} [Fintype Q]
    [DecidableEq Q] {f : Finset Q → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    (hsuper : ∀ ⦃A B : Finset Q⦄, Disjoint A B → f A + f B ≤ f (A ∪ B))
    (blockId : Q → V) {B : ℕ} (hB : 1 ≤ B)
    {S_opt : Finset Q} (hopt_inj : Set.InjOn blockId (S_opt : Set Q))
    (hopt_card : S_opt.card ≤ B) :
    (1 / 2 : ℝ) * (f S_opt - ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B - 1)) ≤
        f (canonicalPartitionGreedySeq f blockId B) ∧
      (1 / 2 : ℝ) * (f S_opt - ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f B) ≤
        f (canonicalPartitionGreedySeq f blockId B) := by
  classical
  by_cases hopt_ne : S_opt.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hopt_ne
    have hNonempty : Nonempty Q := ⟨u₀⟩
    let M := ((Finset.univ : Finset Q).image blockId).card
    have hopt_le_M : S_opt.card ≤ M := by
      rw [← Finset.card_image_of_injOn hopt_inj]
      exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
    have hM_pos : 1 ≤ M := Nat.lt_of_lt_of_le (Finset.Nonempty.card_pos ⟨u₀, hu₀⟩) hopt_le_M
    let B' := min B M
    have hB' : 1 ≤ B' := le_min hB hM_pos
    have hB'_le_B : B' ≤ B := Nat.min_le_left B M
    have hB'_le_M : B' ≤ M := Nat.min_le_right B M
    have hopt_le_B' : S_opt.card ≤ B' := le_min hopt_card hopt_le_M
    obtain ⟨s_seq, hgreedy⟩ := exists_isPartitionGreedyTrajectory_canonical f blockId hB'_le_M
    have hbnd' := (greedy_partitionMatroid_approx_of_superadditive hf hf0 hsuper hB' hgreedy
      hopt_inj hopt_le_B').1
    have hseq_le : f (canonicalPartitionGreedySeq f blockId B') ≤
        f (canonicalPartitionGreedySeq f blockId B) :=
      hf (canonicalPartitionGreedySeq_mono f blockId hB'_le_B)
    have hc_nonneg : 0 ≤ boundedWeakSubmodularityConst f (B' - 1) :=
      boundedWeakSubmodularityConst_nonneg f (B' - 1)
    have hc_mono1 : boundedWeakSubmodularityConst f (B' - 1) ≤
        boundedWeakSubmodularityConst f (B - 1) :=
      boundedWeakSubmodularityConst_mono_budget f (Nat.sub_le_sub_right hB'_le_B 1)
    have hc_mono2 : boundedWeakSubmodularityConst f (B - 1) ≤
        boundedWeakSubmodularityConst f B :=
      boundedWeakSubmodularityConst_mono_budget f (Nat.sub_le B 1)
    have hB1_le : ((B' - 1 : ℕ) : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hB'_le_B 1
    have hmul1 : ((B' - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B' - 1) ≤
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B - 1) :=
      mul_le_mul hB1_le hc_mono1 hc_nonneg (Nat.cast_nonneg _)
    have hmul2 : ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B - 1) ≤
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f B :=
      mul_le_mul_of_nonneg_left hc_mono2 (Nat.cast_nonneg _)
    exact ⟨by linarith, by linarith⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hopt_ne
    subst hopt_ne
    have hSB_nonneg : 0 ≤ f (canonicalPartitionGreedySeq f blockId B) :=
      hf0 ▸ hf (Finset.empty_subset _)
    by_cases hE : Nonempty Q
    · have h1 : 0 ≤ ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B - 1) :=
        mul_nonneg (Nat.cast_nonneg _) (@boundedWeakSubmodularityConst_nonneg _ _ _ hE f (B - 1))
      have h2 : 0 ≤ ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f B :=
        mul_nonneg (Nat.cast_nonneg _) (@boundedWeakSubmodularityConst_nonneg _ _ _ hE f B)
      rw [hf0]
      exact ⟨by linarith, by linarith⟩
    · have hempty1 : ¬ (boundedWeakSubmodularTriples Q (B - 1)).Nonempty := by
        rintro ⟨⟨_, _, e⟩, _⟩
        exact hE ⟨e⟩
      have hempty2 : ¬ (boundedWeakSubmodularTriples Q B).Nonempty := by
        rintro ⟨⟨_, _, e⟩, _⟩
        exact hE ⟨e⟩
      simp [hf0, boundedWeakSubmodularityConst, hempty1, hempty2, hSB_nonneg]

/-- **Cardinality-constrained `(1 - 1/e)` greedy bound under step domination and
set-difference weak submodularity**: when every `u ∈ S_opt \ S_seq t` (`t < B`) is available to
the greedy step (`marginalReturn f u (S_seq t) ≤ marginalReturn f (s_seq t) (S_seq t)`),
`f (S_seq B)` satisfies both `(1 - (1 - 1 / B)^B)` and `(1 - 1 / Real.exp 1)` bounds with
`(B - 1) * ε`. -/
theorem greedy_cardinality_approx_of_step_dom {Q V : Type*}
    [Fintype Q] [DecidableEq Q]
    {f : Finset Q → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    {blockId : Q → V} {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsPartitionGreedyTrajectory f blockId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : S_opt.card ≤ B)
    (hstep_dom : ∀ t < B, ∀ u ∈ S_opt \ S_seq t,
      marginalReturn f u (S_seq t) ≤ marginalReturn f (s_seq t) (S_seq t))
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hweak : ∀ ⦃S T : Finset Q⦄, S ⊆ T → (T \ S).card ≤ B - 1 → ∀ ⦃u : Q⦄, u ∉ T →
      marginalReturn f u T - marginalReturn f u S ≤ ε) :
    (1 - (1 - 1 / (B : ℝ)) ^ B) * (f S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤ f (S_seq B) ∧
      (1 - 1 / Real.exp 1) * (f S_opt - ((B - 1 : ℕ) : ℝ) * ε) ≤ f (S_seq B) := by
  let P : ℝ := f S_opt - ((B - 1 : ℕ) : ℝ) * ε
  let g : ℕ → ℝ := fun r ↦ marginalReturn f (s_seq r) (S_seq r)
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hstep : ∀ t < B, (1 : ℝ) / (B : ℝ) * (P - ∑ r ∈ Finset.range t, g r) ≤ g t := by
    intro t ht
    have hsum_t : ∑ r ∈ Finset.range t, g r = f (S_seq t) := by
      rw [hgreedy.sum_marginalReturn_eq (Nat.le_of_lt ht), hf0, sub_zero]
    rw [hsum_t, div_mul_eq_mul_div, one_mul, div_le_iff₀ hB_pos]
    by_cases hdiff_empty : S_opt \ S_seq t = ∅
    · have hsub : S_opt ⊆ S_seq t := Finset.sdiff_eq_empty_iff_subset.mp hdiff_empty
      have hle : f S_opt ≤ f (S_seq t) := hf hsub
      have hg_nonneg : 0 ≤ g t * (B : ℝ) :=
        mul_nonneg (hf.marginalReturn_nonneg _ _) hB_pos.le
      have hε_nonneg : 0 ≤ ((B - 1 : ℕ) : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε0
      dsimp [P]
      linarith
    · obtain ⟨u₀, hu₀⟩ := Finset.ne_empty_iff_nonempty.mp hdiff_empty
      rcases Finset.mem_sdiff.mp hu₀ with ⟨hu₀_opt, _⟩
      let T₀ : Finset Q := insert u₀ (S_seq t)
      let A : Finset Q := (S_opt \ S_seq t).erase u₀
      have hA_card : A.card ≤ B - 1 := by
        have h1 : A.card + 1 = (S_opt \ S_seq t).card := Finset.card_erase_add_one hu₀
        have h2 : (S_opt \ S_seq t).card ≤ B :=
          (Finset.card_le_card Finset.sdiff_subset).trans hopt
        omega
      have hT₀_gain : f T₀ - f (S_seq t) = marginalReturn f u₀ (S_seq t) := rfl
      have hA_gain : f (T₀ ∪ A) - f T₀ ≤
          (∑ u ∈ A, marginalReturn f u (S_seq t)) + ((B - 1 : ℕ) : ℝ) * ε := by
        have h1 := sub_le_sum_marginalReturn_add_card_mul hf hε0 T₀ A (fun _ ↦ S_seq t)
          (fun u huA T hT₀_sub hTA huT ↦ by
            have hSt_sub : S_seq t ⊆ T :=
              (Finset.subset_insert u₀ (S_seq t)).trans hT₀_sub
            have hsdiff_sub : T \ S_seq t ⊆ S_opt.erase u := by
              intro q hq
              rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqSt⟩
              have hq_ne : q ≠ u := fun h ↦ huT (h ▸ hqT)
              refine Finset.mem_erase.mpr ⟨hq_ne, ?_⟩
              rcases Finset.mem_union.mp (hTA hqT) with hqT₀ | hqA
              · rcases Finset.mem_insert.mp hqT₀ with rfl | hqSt'
                · exact hu₀_opt
                · exact False.elim (hqSt hqSt')
              · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hqA)).1
            have hcard_sdiff : (T \ S_seq t).card ≤ B - 1 := by
              have hu_opt : u ∈ S_opt :=
                (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase huA)).1
              have h2 : (S_opt.erase u).card ≤ B - 1 := by
                rw [Finset.card_erase_of_mem hu_opt]
                omega
              exact (Finset.card_le_card hsdiff_sub).trans h2
            exact hweak hSt_sub hcard_sdiff huT)
        have hcard_le : (A.card : ℝ) * ε ≤ ((B - 1 : ℕ) : ℝ) * ε :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hA_card) hε0
        linarith
      have hunion_eq : T₀ ∪ A = S_seq t ∪ S_opt := by
        ext q
        simp only [T₀, A, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff]
        constructor
        · rintro ((rfl | hqSt) | ⟨_, hqOpt, _⟩)
          · exact Or.inr hu₀_opt
          · exact Or.inl hqSt
          · exact Or.inr hqOpt
        · rintro (hqSt | hqOpt)
          · exact Or.inl (Or.inr hqSt)
          · by_cases hqSt : q ∈ S_seq t
            · exact Or.inl (Or.inr hqSt)
            · by_cases hqu₀ : q = u₀
              · exact Or.inl (Or.inl hqu₀)
              · exact Or.inr ⟨hqu₀, hqOpt, hqSt⟩
      have hsum_diff : marginalReturn f u₀ (S_seq t) + ∑ u ∈ A, marginalReturn f u (S_seq t) =
          ∑ u ∈ S_opt \ S_seq t, marginalReturn f u (S_seq t) :=
        Finset.add_sum_erase (S_opt \ S_seq t) (fun u ↦ marginalReturn f u (S_seq t)) hu₀
      have hsum_le_B : ∑ u ∈ S_opt \ S_seq t, marginalReturn f u (S_seq t) ≤ g t * (B : ℝ) := by
        calc
          ∑ u ∈ S_opt \ S_seq t, marginalReturn f u (S_seq t)
              ≤ ∑ _u ∈ S_opt \ S_seq t, g t :=
                Finset.sum_le_sum fun u hu ↦ hstep_dom t ht u hu
          _ = ((S_opt \ S_seq t).card : ℝ) * g t := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (B : ℝ) * g t := by
                have hcard_le : (S_opt \ S_seq t).card ≤ B :=
                  (Finset.card_le_card Finset.sdiff_subset).trans hopt
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
                  (hf.marginalReturn_nonneg _ _)
          _ = g t * (B : ℝ) := mul_comm _ _
      have hSopt_le : f S_opt ≤ f (T₀ ∪ A) := by
        rw [hunion_eq]
        exact hf Finset.subset_union_right
      dsimp [P]
      linarith
  have hdef := greedy_defect_le_pow hB (by exact_mod_cast hB : (1 : ℝ) ≤ B) hstep B le_rfl
  have hsum_B : ∑ r ∈ Finset.range B, g r = f (S_seq B) := by
    rw [hgreedy.sum_marginalReturn_eq le_rfl, hf0, sub_zero]
  rw [hsum_B] at hdef
  have hpoly : (1 - (1 - 1 / (B : ℝ)) ^ B) * P ≤ f (S_seq B) := by linarith
  refine ⟨hpoly, ?_⟩
  have hexp_eq : 1 - 1 / Real.exp 1 = 1 - Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
  rw [hexp_eq]
  by_cases hP0 : 0 ≤ P
  · have hexp : (1 - (1 : ℝ) / B) ^ B ≤ Real.exp (-1) :=
      Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hB)
    have hmul : (1 - Real.exp (-1)) * P ≤ (1 - (1 - 1 / (B : ℝ)) ^ B) * P :=
      mul_le_mul_of_nonneg_right (by linarith) hP0
    exact hmul.trans hpoly
  · push Not at hP0
    have h1 : 0 ≤ 1 - Real.exp (-1) := by
      have h2 : Real.exp (-1 : ℝ) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
      rw [Real.exp_zero] at h2
      linarith
    have hneg : (1 - Real.exp (-1)) * P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 hP0.le
    have hSB_nonneg : 0 ≤ f (S_seq B) := by
      rw [← hf0]
      exact hf (Finset.empty_subset _)
    exact hneg.trans hSB_nonneg

/-- **Cardinality-constrained `(1 - 1/e)` greedy bound for monotone superadditive functions**:
under step domination on `S_opt \ S_seq t`, `f (S_seq B)` achieves both `(1 - (1 - 1 / B)^B)`
and `(1 - 1 / Real.exp 1)` bounds directly with `boundedWeakSubmodularityConst f (B - 1)` and
`boundedWeakSubmodularityConst f B`. -/
theorem greedy_cardinality_approx_of_superadditive {Q V : Type*}
    [Fintype Q] [DecidableEq Q]
    {f : Finset Q → ℝ} (hf : Monotone f) (hf0 : f ∅ = 0)
    (hsuper : ∀ ⦃A B : Finset Q⦄, Disjoint A B → f A + f B ≤ f (A ∪ B))
    {blockId : Q → V} {B : ℕ} (hB : 1 ≤ B)
    {S_seq : ℕ → Finset Q} {s_seq : ℕ → Q}
    (hgreedy : IsPartitionGreedyTrajectory f blockId B S_seq s_seq)
    {S_opt : Finset Q} (hopt : S_opt.card ≤ B)
    (hstep_dom : ∀ t < B, ∀ u ∈ S_opt \ S_seq t,
      marginalReturn f u (S_seq t) ≤ marginalReturn f (s_seq t) (S_seq t)) :
    ((1 - (1 - 1 / (B : ℝ)) ^ B) *
        (f S_opt - ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B - 1)) ≤
        f (S_seq B) ∧
      (1 - 1 / Real.exp 1) *
        (f S_opt - ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f (B - 1)) ≤
        f (S_seq B)) ∧
    ((1 - (1 - 1 / (B : ℝ)) ^ B) *
        (f S_opt - ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f B) ≤
        f (S_seq B) ∧
      (1 - 1 / Real.exp 1) *
        (f S_opt - ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f B) ≤
        f (S_seq B)) := by
  let ε₁ := boundedWeakSubmodularityConst f (B - 1)
  let P₁ : ℝ := f S_opt - ((B - 1 : ℕ) : ℝ) * ε₁
  let g : ℕ → ℝ := fun r ↦ marginalReturn f (s_seq r) (S_seq r)
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hstep : ∀ t < B, (1 : ℝ) / (B : ℝ) * (P₁ - ∑ r ∈ Finset.range t, g r) ≤ g t := by
    intro t ht
    have hsum_t : ∑ r ∈ Finset.range t, g r = f (S_seq t) := by
      rw [hgreedy.sum_marginalReturn_eq (Nat.le_of_lt ht), hf0, sub_zero]
    rw [hsum_t, div_mul_eq_mul_div, one_mul, div_le_iff₀ hB_pos]
    have htele := superadditive_le_sum_singleton_add_const hf0 hB hopt
    have hsplit_sum : ∑ u ∈ S_opt, f {u} =
        (∑ u ∈ S_opt ∩ S_seq t, f {u}) + ∑ u ∈ S_opt \ S_seq t, f {u} := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S_opt) (s₂ := S_seq t)),
        Finset.sdiff_inter_self_left, add_comm]
    have hsum_inter : ∑ u ∈ S_opt ∩ S_seq t, f {u} ≤ f (S_seq t) :=
      (sum_singleton_le_of_superadditive hf0 hsuper (S_opt ∩ S_seq t)).trans
        (hf Finset.inter_subset_right)
    have hsum_diff : ∑ u ∈ S_opt \ S_seq t, f {u} ≤ g t * (B : ℝ) := by
      have hterm : ∀ u ∈ S_opt \ S_seq t, f {u} ≤ g t := by
        intro u hu
        have hu_notMem : u ∉ S_seq t := (Finset.mem_sdiff.mp hu).2
        have hdisj : Disjoint ({u} : Finset Q) (S_seq t) :=
          Finset.disjoint_singleton_left.mpr hu_notMem
        have hsup := hsuper hdisj
        rw [Finset.singleton_union] at hsup
        have hmarg : f {u} ≤ marginalReturn f u (S_seq t) := by
          rw [marginalReturn_def]
          linarith
        exact hmarg.trans (hstep_dom t ht u hu)
      calc
        ∑ u ∈ S_opt \ S_seq t, f {u}
            ≤ ∑ _u ∈ S_opt \ S_seq t, g t := Finset.sum_le_sum hterm
        _ = ((S_opt \ S_seq t).card : ℝ) * g t := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B : ℝ) * g t := by
              have hcard_le : (S_opt \ S_seq t).card ≤ B :=
                (Finset.card_le_card Finset.sdiff_subset).trans hopt
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
                (hf.marginalReturn_nonneg _ _)
        _ = g t * (B : ℝ) := mul_comm _ _
    dsimp [P₁, ε₁]
    linarith
  have hdef := greedy_defect_le_pow hB (by exact_mod_cast hB : (1 : ℝ) ≤ B) hstep B le_rfl
  have hsum_B : ∑ r ∈ Finset.range B, g r = f (S_seq B) := by
    rw [hgreedy.sum_marginalReturn_eq le_rfl, hf0, sub_zero]
  rw [hsum_B] at hdef
  have hpoly₁ : (1 - (1 - 1 / (B : ℝ)) ^ B) * P₁ ≤ f (S_seq B) := by linarith
  have hexp_eq : 1 - 1 / Real.exp 1 = 1 - Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
  have hSB_nonneg : 0 ≤ f (S_seq B) := hf0 ▸ hf (Finset.empty_subset _)
  have h1_sub_pow_nonneg : 0 ≤ 1 - (1 - 1 / (B : ℝ)) ^ B := by
    have hbase0 : 0 ≤ 1 - 1 / (B : ℝ) := by
      rw [sub_nonneg, div_le_one hB_pos]
      exact_mod_cast hB
    have hbase1 : 1 - 1 / (B : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (B : ℝ) := by positivity
      linarith
    have hpow1 : (1 - 1 / (B : ℝ)) ^ B ≤ 1 := pow_le_one₀ hbase0 hbase1
    linarith
  have h1_sub_exp_nonneg : 0 ≤ 1 - 1 / Real.exp 1 := by
    rw [hexp_eq]
    have h2 : Real.exp (-1 : ℝ) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
    rw [Real.exp_zero] at h2
    linarith
  have hexp₁ : (1 - 1 / Real.exp 1) * P₁ ≤ f (S_seq B) := by
    rw [hexp_eq]
    by_cases hP0 : 0 ≤ P₁
    · have hexp : (1 - (1 : ℝ) / B) ^ B ≤ Real.exp (-1) :=
        Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hB)
      have hmul : (1 - Real.exp (-1)) * P₁ ≤ (1 - (1 - 1 / (B : ℝ)) ^ B) * P₁ :=
        mul_le_mul_of_nonneg_right (by linarith) hP0
      exact hmul.trans hpoly₁
    · push Not at hP0
      have hneg : (1 - Real.exp (-1)) * P₁ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by rwa [← hexp_eq]) hP0.le
      exact hneg.trans hSB_nonneg
  let P₂ : ℝ := f S_opt - ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f B
  have hP₂_le_P₁ : P₂ ≤ P₁ := by
    have hmono_c := boundedWeakSubmodularityConst_mono_budget f (Nat.sub_le B 1)
    have hmul : ((B - 1 : ℕ) : ℝ) * ε₁ ≤
        ((B - 1 : ℕ) : ℝ) * boundedWeakSubmodularityConst f B :=
      mul_le_mul_of_nonneg_left hmono_c (Nat.cast_nonneg _)
    dsimp [P₂, P₁]
    linarith
  have hpoly₂ : (1 - (1 - 1 / (B : ℝ)) ^ B) * P₂ ≤ f (S_seq B) :=
    (mul_le_mul_of_nonneg_left hP₂_le_P₁ h1_sub_pow_nonneg).trans hpoly₁
  have hexp₂ : (1 - 1 / Real.exp 1) * P₂ ≤ f (S_seq B) :=
    (mul_le_mul_of_nonneg_left hP₂_le_P₁ h1_sub_exp_nonneg).trans hexp₁
  exact ⟨⟨hpoly₁, hexp₁⟩, ⟨hpoly₂, hexp₂⟩⟩

end PartitionGreedyEngine

/-! ### Non-degenerate separation witness -/

section Witness

/-- Separation witness: on `E = Fin 2`, the quadratic cardinality function `S ↦ |S|^2` is
monotone, vanishes at `∅`, satisfies `IsAdditiveWeakSubmodular f 2` with
`boundedWeakSubmodularityConst f 1 = 2` and `weakSubmodularityConst f =
  2`, and is not submodular. -/
theorem exists_nontrivial_additiveWeakSubmodular_not_isSubmodular :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nontrivial E)
      (f : Finset E → ℝ),
      Monotone f ∧ f ∅ = 0 ∧ IsAdditiveWeakSubmodular f 2 ∧
        boundedWeakSubmodularityConst f 1 = 2 ∧ weakSubmodularityConst f = 2 ∧
        ¬ TauCeti.IsSubmodular f := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ) ^ 2
  have hf_mono : Monotone f := fun S _ hST ↦
    pow_le_pow_left₀ (Nat.cast_nonneg S.card) (Nat.cast_le.mpr (Finset.card_le_card hST)) 2
  have hf0 : f ∅ = 0 := by simp [f]
  have hf_weak : IsAdditiveWeakSubmodular f 2 := by
    intro S T hST i hiT
    have hiS : i ∉ S := fun hiS ↦ hiT (hST hiS)
    have hT_le : T.card ≤ 1 := by
      have hsub : insert i T ⊆ (Finset.univ : Finset (Fin 2)) := Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hiT, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hS_le : S.card ≤ T.card := Finset.card_le_card hST
    have hT_cast : (T.card : ℝ) ≤ 1 := by exact_mod_cast hT_le
    have hS_nonneg : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    simp only [f, marginalReturn_def, Finset.card_insert_of_notMem hiT,
      Finset.card_insert_of_notMem hiS, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hbnd1 : boundedWeakSubmodularityConst f 1 = 2 := by
    refine le_antisymm
      (boundedWeakSubmodularityConst_le f 1 (by norm_num) fun S T hST _ i hi ↦ hf_weak hST hi) ?_
    have hlow := marginalReturn_sub_le_boundedWeakSubmodularityConst f (B := 1)
      (S := (∅ : Finset (Fin 2))) (T := ({0} : Finset (Fin 2))) (i := (1 : Fin 2))
      (Finset.empty_subset _) (by simp) (by decide)
    have hval : marginalReturn f (1 : Fin 2) {0} - marginalReturn f (1 : Fin 2) ∅ = 2 := by
      have h01 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by decide
      simp only [f, marginalReturn_def, h01, Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton, Finset.card_insert_of_notMem (Finset.notMem_empty _),
        Finset.card_empty]
      norm_num
    linarith
  have hweak_all : weakSubmodularityConst f = 2 := by
    rw [weakSubmodularityConst, Fintype.card_fin]
    refine le_antisymm
      (boundedWeakSubmodularityConst_le f 2 (by norm_num) fun S T hST _ i hi ↦ hf_weak hST hi) ?_
    have hlow := marginalReturn_sub_le_boundedWeakSubmodularityConst f (B := 2)
      (S := (∅ : Finset (Fin 2))) (T := ({0} : Finset (Fin 2))) (i := (1 : Fin 2))
      (Finset.empty_subset _) (by simp) (by decide)
    have hval : marginalReturn f (1 : Fin 2) {0} - marginalReturn f (1 : Fin 2) ∅ = 2 := by
      have h01 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by decide
      simp only [f, marginalReturn_def, h01, Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton, Finset.card_insert_of_notMem (Finset.notMem_empty _),
        Finset.card_empty]
      norm_num
    linarith
  have hnot_submod : ¬ TauCeti.IsSubmodular f := by
    intro hsub
    have h01 := hsub.apply ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    have hunion : ({0} : Finset (Fin 2)) ∪ {1} = Finset.univ := by decide
    have hinter : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide
    simp only [f, hunion, hinter, Finset.card_univ, Fintype.card_fin, Finset.card_empty,
      Finset.card_singleton] at h01
    norm_num at h01
  exact ⟨Fin 2, inferInstance, inferInstance, inferInstance, f,
    hf_mono, hf0, hf_weak, hbnd1, hweak_all, hnot_submod⟩

end Witness

end Optimization
