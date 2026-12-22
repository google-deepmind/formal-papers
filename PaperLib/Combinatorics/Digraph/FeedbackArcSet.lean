module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity

/-!
# Feedback Arc Sets, Linear-Ordering Arc Partitions, and Harary's Ordering Theorem

This module develops the foundational theory of forward and backward arc sets relative to vertex
orderings, feedback arc sets, the feedback arc number, the maximum forward-arc count, and Harary's
vertex-ordering characterization on directed graphs (`Digraph V`, permitting self-loops unless
excluded explicitly):

1. **Forward and backward arc sets and counts** (`Digraph.forwardArcSet`, `Digraph.backwardArcSet`,
   `Digraph.forwardArcCount`, `Digraph.backwardArcCount`):
   given a vertex map `σ: V → α` into an ordered codomain `[LT α]`, the sets and `Set.ncard`
   cardinalities of arcs `(u, v)` satisfying `σ u < σ v` and `σ v < σ u`, with finite
   `Finset.filter` expressions, `⊥`/converse/loopless-truncation laws, and equivariance under
   `Digraph.mapEquiv` (including `@[simp]` specializations to permutations `π: Equiv.Perm V`).
2. **Disjointness and loopless arc-partition identities**:
   disjointness `Digraph.forwardArcSet_disjoint_backwardArcSet` for any `[Preorder α]`, exact
   partition of `D.loopless.arcSet` (`Digraph.forwardArcSet_union_backwardArcSet_eq_loopless`) and
   `D.arcSet` (`Digraph.IsLoopless.forwardArcSet_union_backwardArcSet`) for injective `σ` into a
   `[LinearOrder α]`, and the finite count identity
   `Digraph.IsLoopless.forwardArcCount_add_backwardArcCount_eq_arcCount`.
3. **Feedback arc sets** (`Digraph.IsFeedbackArcSet`):
   arc subsets `E ⊆ D.arcSet` whose deletion `D \ ofArcSet E` is acyclic, with characterization
   `Digraph.isFeedbackArcSet_iff`, boundary laws (`Digraph.isFeedbackArcSet_arcSet`,
   `Digraph.isFeedbackArcSet_empty_iff`, `Digraph.isFeedbackArcSet_reverse_iff`), and the
   fundamental theorem `Digraph.IsLoopless.isFeedbackArcSet_backwardArcSet` that backward arcs of
   any injective linear-order embedding of a loopless digraph form a feedback arc set.
4. **Feedback arc number, maximum forward-arc count, and Harary's ordering theorem**
   (`Digraph.feedbackArcNumber`, `Digraph.maxForwardArcCount`):
   attainment (`Digraph.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber`,
   `Digraph.exists_equiv_fin_forwardArcCount_eq_maxForwardArcCount`), acyclicity characterization
   (`Digraph.feedbackArcNumber_eq_zero_iff`), monotonicity, converse and isomorphism invariance, and
   Harary's theorem on finite loopless digraphs:
   `Digraph.IsLoopless.exists_equiv_fin_backwardArcCount_eq_feedbackArcNumber`,
   `Digraph.IsLoopless.feedbackArcNumber_eq_sInf_backwardArcCount`,
   `Digraph.IsLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount`, and simultaneous
   permutation attainment `Digraph.IsLoopless.exists_perm_forwardArcCount_and_backwardArcCount`.
5. **Non-vacuity and sharpness witnesses on `Fin 3` and `Fin 1`**:
   exact evaluation showing the directed 3-cycle `0 → 1 → 2 → 0` has `feedbackArcNumber = 1` and
   `maxForwardArcCount = 2`, the directed 2-arc path `0 → 1 → 2` has `feedbackArcNumber = 0` and
   `maxForwardArcCount = 2`, and `(⊤: Digraph (Fin 1))` demonstrates that `D.IsLoopless` cannot
   be omitted from Harary's ordering theorem.

### Boundary regimes
All set-level forward/backward definitions, `Digraph.IsFeedbackArcSet`, and
`Digraph.IsLoopless.isFeedbackArcSet_backwardArcSet` hold on arbitrary (possibly empty or infinite)
vertex types `V: Type*`. On empty vertex types (`IsEmpty V`), `Fintype.card V = 0`, `D = ⊥`, and
`D.feedbackArcNumber = D.maxForwardArcCount = D.arcCount = 0`. On digraphs with self-loops, every
feedback arc set must contain all self-loops `(v, v)`, whereas `D.backwardArcSet σ` never contains
self-loops; hence `D.IsLoopless` is sharp in Harary's theorem (witnessed on `⊤: Digraph (Fin 1)`
where `feedbackArcNumber = 1` while `backwardArcCount σ = 0` for every bijection).

## Main declarations

- `Digraph.forwardArcSet`, `Digraph.backwardArcSet`, `Digraph.forwardArcCount`,
  `Digraph.backwardArcCount`, `Digraph.forwardArcCount_eq_card_filter`,
  `Digraph.backwardArcCount_eq_card_filter`, `Digraph.forwardArcCount_mapEquiv`,
  `Digraph.backwardArcCount_mapEquiv`, `Digraph.forwardArcCount_mapEquiv_id`,
  `Digraph.backwardArcCount_mapEquiv_id`
- `Digraph.forwardArcSet_disjoint_backwardArcSet`,
  `Digraph.forwardArcSet_union_backwardArcSet_eq_loopless`,
  `Digraph.IsLoopless.forwardArcCount_add_backwardArcCount_eq_arcCount`
- `Digraph.IsFeedbackArcSet`, `Digraph.isFeedbackArcSet_iff`, `Digraph.isFeedbackArcSet_arcSet`,
  `Digraph.isFeedbackArcSet_empty_iff`, `Digraph.IsLoopless.isFeedbackArcSet_backwardArcSet`
- `Digraph.feedbackArcNumber`, `Digraph.maxForwardArcCount`,
  `Digraph.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber`,
  `Digraph.feedbackArcNumber_le_of_isFeedbackArcSet`, `Digraph.feedbackArcNumber_eq_zero_iff`,
  `Digraph.feedbackArcNumber_bot`, `Digraph.feedbackArcNumber_mono`,
  `Digraph.Iso.feedbackArcNumber_eq`, `Digraph.feedbackArcNumber_mapEquiv`
- `Digraph.IsLoopless.feedbackArcNumber_le_backwardArcCount`,
  `Digraph.IsLoopless.feedbackArcNumber_le_backwardArcCount_of_injective`,
  `Digraph.IsLoopless.exists_equiv_fin_backwardArcCount_eq_feedbackArcNumber`,
  `Digraph.IsLoopless.feedbackArcNumber_eq_sInf_backwardArcCount`,
  `Digraph.IsLoopless.exists_perm_backwardArcCount_eq_feedbackArcNumber`,
  `Digraph.forwardArcCount_le_maxForwardArcCount`,
  `Digraph.exists_equiv_fin_forwardArcCount_eq_maxForwardArcCount`,
  `Digraph.maxForwardArcCount_mapEquiv`, `Digraph.Iso.maxForwardArcCount_eq`,
  `Digraph.IsLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount`,
  `Digraph.IsLoopless.forwardArcCount_eq_maxForwardArcCount_of_backwardArcCount_eq`,
  `Digraph.IsLoopless.exists_perm_forwardArcCount_and_backwardArcCount`
- `Digraph.feedbackArcNumber_cycle_fin_three`, `Digraph.maxForwardArcCount_cycle_fin_three`,
  `Digraph.feedbackArcNumber_path_fin_three`, `Digraph.maxForwardArcCount_path_fin_three`,
  `Digraph.exists_fin_three_feedback_arc_witnesses`

## References

* Harvey Diamond, Mark Kon, Louise Raphael, *Asymptotics of the Minimal Feedback Arc Set in
  Erd\H{o}s-R\'{e}nyi Graphs*, arXiv:2401.04187 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Forward and Backward Arc Sets and Counts -/

section ForwardBackwardArcs
variable {V : Type*}

/-- The set of forward arcs of `D` relative to a vertex map `σ : V → α` into an ordered type,
consisting of arcs `(u, v)` with `σ u < σ v`. -/
def forwardArcSet (D : Digraph V) {α : Type*} [LT α] (σ : V → α) : Set (V × V) :=
  {p | D.Adj p.1 p.2 ∧ σ p.1 < σ p.2}

/-- Definitional unfolding of `Digraph.forwardArcSet`. -/
lemma forwardArcSet_def (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.forwardArcSet σ = {p | D.Adj p.1 p.2 ∧ σ p.1 < σ p.2} := rfl

/-- Membership characterization for `Digraph.forwardArcSet`. -/
@[simp, grind =] theorem mem_forwardArcSet_iff {D : Digraph V} {α : Type*} [LT α] {σ : V → α}
    {p : V × V} : p ∈ D.forwardArcSet σ ↔ D.Adj p.1 p.2 ∧ σ p.1 < σ p.2 := .rfl

/-- The set of backward arcs of `D` relative to a vertex map `σ : V → α` into an ordered type,
consisting of arcs `(u, v)` with `σ v < σ u`. -/
def backwardArcSet (D : Digraph V) {α : Type*} [LT α] (σ : V → α) : Set (V × V) :=
  {p | D.Adj p.1 p.2 ∧ σ p.2 < σ p.1}

/-- Definitional unfolding of `Digraph.backwardArcSet`. -/
lemma backwardArcSet_def (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.backwardArcSet σ = {p | D.Adj p.1 p.2 ∧ σ p.2 < σ p.1} := rfl

/-- Membership characterization for `Digraph.backwardArcSet`. -/
@[simp, grind =] theorem mem_backwardArcSet_iff {D : Digraph V} {α : Type*} [LT α] {σ : V → α}
    {p : V × V} : p ∈ D.backwardArcSet σ ↔ D.Adj p.1 p.2 ∧ σ p.2 < σ p.1 := .rfl

/-- Every forward arc belongs to `D.arcSet`. -/
theorem forwardArcSet_subset_arcSet (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.forwardArcSet σ ⊆ D.arcSet := fun _ hp ↦ hp.1

/-- Every backward arc belongs to `D.arcSet`. -/
theorem backwardArcSet_subset_arcSet (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.backwardArcSet σ ⊆ D.arcSet := fun _ hp ↦ hp.1

/-- The empty digraph `⊥` has no forward arcs under any map `σ`. -/
@[simp] theorem forwardArcSet_bot {α : Type*} [LT α] (σ : V → α) :
    (⊥ : Digraph V).forwardArcSet σ = ∅ := by
  ext; simp

/-- The empty digraph `⊥` has no backward arcs under any map `σ`. -/
@[simp] theorem backwardArcSet_bot {α : Type*} [LT α] (σ : V → α) :
    (⊥ : Digraph V).backwardArcSet σ = ∅ := by
  ext; simp

/-- `Digraph.forwardArcSet` is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem forwardArcSet_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) {α : Type*} [LT α]
    (σ : V → α) : D₁.forwardArcSet σ ⊆ D₂.forwardArcSet σ :=
  fun _ hp ↦ ⟨h hp.1, hp.2⟩

/-- `Digraph.backwardArcSet` is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem backwardArcSet_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) {α : Type*} [LT α]
    (σ : V → α) : D₁.backwardArcSet σ ⊆ D₂.backwardArcSet σ :=
  fun _ hp ↦ ⟨h hp.1, hp.2⟩

/-- Reversing all arcs swaps forward and backward arc sets via coordinate swap. -/
theorem forwardArcSet_reverse (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.reverse.forwardArcSet σ = Prod.swap ⁻¹' D.backwardArcSet σ := rfl

/-- Reversing all arcs swaps backward and forward arc sets via coordinate swap. -/
theorem backwardArcSet_reverse (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.reverse.backwardArcSet σ = Prod.swap ⁻¹' D.forwardArcSet σ := rfl

/-- Deleting self-loops leaves `D.forwardArcSet σ` unchanged when `α` is a preorder. -/
@[simp] theorem forwardArcSet_loopless (D : Digraph V) {α : Type*} [Preorder α] (σ : V → α) :
    D.loopless.forwardArcSet σ = D.forwardArcSet σ := by
  ext ⟨u, v⟩
  simp only [mem_forwardArcSet_iff, loopless_adj, ne_eq]
  exact ⟨fun ⟨⟨huv, _⟩, hlt⟩ ↦ ⟨huv, hlt⟩,
    fun ⟨huv, hlt⟩ ↦ ⟨⟨huv, fun heq ↦ lt_irrefl (σ u) (heq ▸ hlt)⟩, hlt⟩⟩

/-- Deleting self-loops leaves `D.backwardArcSet σ` unchanged when `α` is a preorder. -/
@[simp] theorem backwardArcSet_loopless (D : Digraph V) {α : Type*} [Preorder α] (σ : V → α) :
    D.loopless.backwardArcSet σ = D.backwardArcSet σ := by
  ext ⟨u, v⟩
  simp only [mem_backwardArcSet_iff, loopless_adj, ne_eq]
  exact ⟨fun ⟨⟨huv, _⟩, hlt⟩ ↦ ⟨huv, hlt⟩,
    fun ⟨huv, hlt⟩ ↦ ⟨⟨huv, fun heq ↦ lt_irrefl (σ u) (heq ▸ hlt)⟩, hlt⟩⟩

/-- Transporting `D` along a vertex bijection `e : V ≃ W` identifies forward arcs of
`D.mapEquiv e` under `σ` with the image of `D.forwardArcSet (σ ∘ e)` under `Prod.map e e`. -/
theorem forwardArcSet_mapEquiv {W : Type*} (D : Digraph V) (e : V ≃ W) {α : Type*} [LT α]
    (σ : W → α) : (D.mapEquiv e).forwardArcSet σ = Prod.map e e '' D.forwardArcSet (σ ∘ e) := by
  ext ⟨x, y⟩
  simp only [mem_forwardArcSet_iff, mapEquiv_adj, Set.mem_image, Prod.exists, Prod.map_apply,
    Prod.mk.injEq, comp_apply]
  constructor
  · intro ⟨hadj, hlt⟩
    exact ⟨e.symm x, e.symm y, ⟨hadj, by simpa using hlt⟩, e.apply_symm_apply x,
      e.apply_symm_apply y⟩
  · rintro ⟨u, v, ⟨hadj, hlt⟩, rfl, rfl⟩
    simpa using ⟨hadj, hlt⟩

/-- Transporting `D` along a vertex bijection `e : V ≃ W` identifies backward arcs of
`D.mapEquiv e` under `σ` with the image of `D.backwardArcSet (σ ∘ e)` under `Prod.map e e`. -/
theorem backwardArcSet_mapEquiv {W : Type*} (D : Digraph V) (e : V ≃ W) {α : Type*} [LT α]
    (σ : W → α) :
    (D.mapEquiv e).backwardArcSet σ = Prod.map e e '' D.backwardArcSet (σ ∘ e) := by
  ext ⟨x, y⟩
  simp only [mem_backwardArcSet_iff, mapEquiv_adj, Set.mem_image, Prod.exists, Prod.map_apply,
    Prod.mk.injEq, comp_apply]
  constructor
  · intro ⟨hadj, hlt⟩
    exact ⟨e.symm x, e.symm y, ⟨hadj, by simpa using hlt⟩, e.apply_symm_apply x,
      e.apply_symm_apply y⟩
  · rintro ⟨u, v, ⟨hadj, hlt⟩, rfl, rfl⟩
    simpa using ⟨hadj, hlt⟩

/-- Reversing the codomain order `Fin n` via `Fin.rev` turns backward arcs into forward arcs. -/
theorem forwardArcSet_comp_finRev {n : ℕ} (D : Digraph V) (σ : V → Fin n) :
    D.forwardArcSet (Fin.rev ∘ σ) = D.backwardArcSet σ := by
  ext ⟨u, v⟩
  simp only [mem_forwardArcSet_iff, comp_apply, Fin.rev_lt_rev, mem_backwardArcSet_iff]

/-- Reversing the codomain order `Fin n` via `Fin.rev` turns forward arcs into backward arcs. -/
theorem backwardArcSet_comp_finRev {n : ℕ} (D : Digraph V) (σ : V → Fin n) :
    D.backwardArcSet (Fin.rev ∘ σ) = D.forwardArcSet σ := by
  ext ⟨u, v⟩
  simp only [mem_backwardArcSet_iff, comp_apply, Fin.rev_lt_rev, mem_forwardArcSet_iff]

/-- The number of forward arcs of `D` relative to a vertex map `σ : V → α` (with `0` when
`D.forwardArcSet σ` is infinite). -/
noncomputable def forwardArcCount (D : Digraph V) {α : Type*} [LT α] (σ : V → α) : ℕ :=
  (D.forwardArcSet σ).ncard

/-- Definitional unfolding of `Digraph.forwardArcCount`. -/
lemma forwardArcCount_def (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.forwardArcCount σ = (D.forwardArcSet σ).ncard := rfl

/-- The number of backward arcs of `D` relative to a vertex map `σ : V → α` (with `0` when
`D.backwardArcSet σ` is infinite). -/
noncomputable def backwardArcCount (D : Digraph V) {α : Type*} [LT α] (σ : V → α) : ℕ :=
  (D.backwardArcSet σ).ncard

/-- Definitional unfolding of `Digraph.backwardArcCount`. -/
lemma backwardArcCount_def (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.backwardArcCount σ = (D.backwardArcSet σ).ncard := rfl

/-- On a finite vertex type with decidable adjacency and decidable `<` on `α`,
`D.forwardArcCount σ` equals the cardinality of the filtered product finset. -/
theorem forwardArcCount_eq_card_filter [Fintype V] (D : Digraph V) {α : Type*} [LT α]
    [DecidableRel D.Adj] [DecidableLT α] (σ : V → α) :
    D.forwardArcCount σ = #{p : V × V | D.Adj p.1 p.2 ∧ σ p.1 < σ p.2} := by
  rw [forwardArcCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

/-- On a finite vertex type with decidable adjacency and decidable `<` on `α`,
`D.backwardArcCount σ` equals the cardinality of the filtered product finset. -/
theorem backwardArcCount_eq_card_filter [Fintype V] (D : Digraph V) {α : Type*} [LT α]
    [DecidableRel D.Adj] [DecidableLT α] (σ : V → α) :
    D.backwardArcCount σ = #{p : V × V | D.Adj p.1 p.2 ∧ σ p.2 < σ p.1} := by
  rw [backwardArcCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

/-- The empty digraph `⊥` has `0` forward arcs under any map `σ`. -/
@[simp] theorem forwardArcCount_bot {α : Type*} [LT α] (σ : V → α) :
    (⊥ : Digraph V).forwardArcCount σ = 0 := by
  simp [forwardArcCount_def]

/-- The empty digraph `⊥` has `0` backward arcs under any map `σ`. -/
@[simp] theorem backwardArcCount_bot {α : Type*} [LT α] (σ : V → α) :
    (⊥ : Digraph V).backwardArcCount σ = 0 := by
  simp [backwardArcCount_def]

/-- Reversing all arcs exchanges forward and backward arc counts. -/
@[simp] theorem forwardArcCount_reverse (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.reverse.forwardArcCount σ = D.backwardArcCount σ := by
  rw [forwardArcCount_def, backwardArcCount_def, forwardArcSet_reverse,
    ← Set.ncard_image_of_injective _ Prod.swap_injective,
    Set.image_preimage_eq_iff.mpr (by simp [Prod.swap_surjective.range_eq])]

/-- Reversing all arcs exchanges backward and forward arc counts. -/
@[simp] theorem backwardArcCount_reverse (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.reverse.backwardArcCount σ = D.forwardArcCount σ := by
  rw [forwardArcCount_def, backwardArcCount_def, backwardArcSet_reverse,
    ← Set.ncard_image_of_injective _ Prod.swap_injective,
    Set.image_preimage_eq_iff.mpr (by simp [Prod.swap_surjective.range_eq])]

/-- Forward arc count is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem forwardArcCount_mono [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂)
    {α : Type*} [LT α] (σ : V → α) : D₁.forwardArcCount σ ≤ D₂.forwardArcCount σ := by
  rw [forwardArcCount_def, forwardArcCount_def]
  exact Set.ncard_le_ncard (forwardArcSet_mono h σ) (Set.toFinite _)

/-- Backward arc count is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem backwardArcCount_mono [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂)
    {α : Type*} [LT α] (σ : V → α) : D₁.backwardArcCount σ ≤ D₂.backwardArcCount σ := by
  rw [backwardArcCount_def, backwardArcCount_def]
  exact Set.ncard_le_ncard (backwardArcSet_mono h σ) (Set.toFinite _)

/-- Forward arc count never exceeds total arc count on a finite vertex type. -/
theorem forwardArcCount_le_arcCount [Fintype V] (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.forwardArcCount σ ≤ D.arcCount := by
  rw [forwardArcCount_def, arcCount_def]
  exact Set.ncard_le_ncard (D.forwardArcSet_subset_arcSet σ) (Set.toFinite _)

/-- Backward arc count never exceeds total arc count on a finite vertex type. -/
theorem backwardArcCount_le_arcCount [Fintype V] (D : Digraph V) {α : Type*} [LT α] (σ : V → α) :
    D.backwardArcCount σ ≤ D.arcCount := by
  rw [backwardArcCount_def, arcCount_def]
  exact Set.ncard_le_ncard (D.backwardArcSet_subset_arcSet σ) (Set.toFinite _)

/-- Deleting self-loops leaves `D.forwardArcCount σ` unchanged when `α` is a preorder. -/
@[simp] theorem forwardArcCount_loopless (D : Digraph V) {α : Type*} [Preorder α] (σ : V → α) :
    D.loopless.forwardArcCount σ = D.forwardArcCount σ := by
  rw [forwardArcCount_def, forwardArcCount_def, forwardArcSet_loopless]

/-- Deleting self-loops leaves `D.backwardArcCount σ` unchanged when `α` is a preorder. -/
@[simp] theorem backwardArcCount_loopless (D : Digraph V) {α : Type*} [Preorder α] (σ : V → α) :
    D.loopless.backwardArcCount σ = D.backwardArcCount σ := by
  rw [backwardArcCount_def, backwardArcCount_def, backwardArcSet_loopless]

/-- Transporting `D` along a vertex bijection `e : V ≃ W` shifts forward arc counts by
precomposing `σ` with `e`. -/
theorem forwardArcCount_mapEquiv {W : Type*} (D : Digraph V) (e : V ≃ W) {α : Type*} [LT α]
    (σ : W → α) : (D.mapEquiv e).forwardArcCount σ = D.forwardArcCount (σ ∘ e) := by
  rw [forwardArcCount_def, forwardArcCount_def, forwardArcSet_mapEquiv]
  exact Set.ncard_image_of_injective _ (e.injective.prodMap e.injective)

/-- Transporting `D` along a vertex bijection `e : V ≃ W` shifts backward arc counts by
precomposing `σ` with `e`. -/
theorem backwardArcCount_mapEquiv {W : Type*} (D : Digraph V) (e : V ≃ W) {α : Type*} [LT α]
    (σ : W → α) : (D.mapEquiv e).backwardArcCount σ = D.backwardArcCount (σ ∘ e) := by
  rw [backwardArcCount_def, backwardArcCount_def, backwardArcSet_mapEquiv]
  exact Set.ncard_image_of_injective _ (e.injective.prodMap e.injective)

/-- Relabeling vertices by a permutation `π` turns the forward arc count relative to `id` into
`D.forwardArcCount π`. -/
@[simp] theorem forwardArcCount_mapEquiv_id [LT V] (D : Digraph V) (π : Equiv.Perm V) :
    (D.mapEquiv π).forwardArcCount id = D.forwardArcCount π :=
  D.forwardArcCount_mapEquiv π id

/-- Relabeling vertices by a permutation `π` turns the backward arc count relative to `id` into
`D.backwardArcCount π`. -/
@[simp] theorem backwardArcCount_mapEquiv_id [LT V] (D : Digraph V) (π : Equiv.Perm V) :
    (D.mapEquiv π).backwardArcCount id = D.backwardArcCount π :=
  D.backwardArcCount_mapEquiv π id

/-- Reversing the codomain order `Fin n` via `Fin.rev` exchanges `forwardArcCount` and
`backwardArcCount`. -/
theorem forwardArcCount_comp_finRev {n : ℕ} (D : Digraph V) (σ : V → Fin n) :
    D.forwardArcCount (Fin.rev ∘ σ) = D.backwardArcCount σ := by
  rw [forwardArcCount_def, backwardArcCount_def, forwardArcSet_comp_finRev]

/-- Reversing the codomain order `Fin n` via `Fin.rev` exchanges `backwardArcCount` and
`forwardArcCount`. -/
theorem backwardArcCount_comp_finRev {n : ℕ} (D : Digraph V) (σ : V → Fin n) :
    D.backwardArcCount (Fin.rev ∘ σ) = D.forwardArcCount σ := by
  rw [backwardArcCount_def, forwardArcCount_def, backwardArcSet_comp_finRev]

end ForwardBackwardArcs

/-! ### Section 2: Disjointness and Arc-Partition Identities -/

section Partition
variable {V : Type*}

/-- Forward and backward arc sets of `D` relative to any map into a preorder are disjoint. -/
theorem forwardArcSet_disjoint_backwardArcSet (D : Digraph V) {α : Type*} [Preorder α]
    (σ : V → α) : Disjoint (D.forwardArcSet σ) (D.backwardArcSet σ) :=
  Set.disjoint_left.mpr fun _ hfwd hbwd ↦ lt_asymm hfwd.2 hbwd.2

/-- For any injective map `σ : V → α` into a linear order, the forward and backward arc sets
partition the loopless arc set `D.loopless.arcSet`. -/
theorem forwardArcSet_union_backwardArcSet_eq_loopless (D : Digraph V) {α : Type*} [LinearOrder α]
    {σ : V → α} (hσ : Function.Injective σ) :
    D.forwardArcSet σ ∪ D.backwardArcSet σ = D.loopless.arcSet := by
  ext ⟨u, v⟩
  simp only [Set.mem_union, mem_forwardArcSet_iff, mem_backwardArcSet_iff, mem_arcSet_iff,
    loopless_adj, ne_eq]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, fun heq ↦ lt_irrefl (σ u) (heq ▸ h1.2)⟩)
    (fun h2 ↦ ⟨h2.1, fun heq ↦ lt_irrefl (σ u) (heq ▸ h2.2)⟩), ?_⟩
  rintro ⟨huv, hne⟩
  rcases lt_or_gt_of_ne (hσ.ne hne) with hlt | hgt
  exacts [.inl ⟨huv, hlt⟩, .inr ⟨huv, hgt⟩]

/-- In a loopless digraph `D`, forward and backward arc sets of any injective map `σ : V → α` into
a linear order partition `D.arcSet`. -/
theorem IsLoopless.forwardArcSet_union_backwardArcSet {D : Digraph V} (hD : D.IsLoopless)
    {α : Type*} [LinearOrder α] {σ : V → α} (hσ : Function.Injective σ) :
    D.forwardArcSet σ ∪ D.backwardArcSet σ = D.arcSet := by
  rw [forwardArcSet_union_backwardArcSet_eq_loopless D hσ, isLoopless_iff_loopless_eq.mp hD]

/-- On a finite vertex type, forward plus backward arc counts of any injective map into a linear
order equal the loopless arc count `D.loopless.arcCount`. -/
theorem forwardArcCount_add_backwardArcCount_eq_loopless [Fintype V] (D : Digraph V)
    {α : Type*} [LinearOrder α] {σ : V → α} (hσ : Function.Injective σ) :
    D.forwardArcCount σ + D.backwardArcCount σ = D.loopless.arcCount := by
  rw [forwardArcCount_def, backwardArcCount_def,
    ← Set.ncard_union_eq (D.forwardArcSet_disjoint_backwardArcSet σ)
      (Set.toFinite _) (Set.toFinite _),
    forwardArcSet_union_backwardArcSet_eq_loopless D hσ, arcCount_def]

/-- On a finite loopless digraph, forward plus backward arc counts of any injective map into a
linear order equal the total arc count `D.arcCount`. -/
theorem IsLoopless.forwardArcCount_add_backwardArcCount_eq_arcCount [Fintype V]
    {D : Digraph V} (hD : D.IsLoopless) {α : Type*} [LinearOrder α] {σ : V → α}
    (hσ : Function.Injective σ) :
    D.forwardArcCount σ + D.backwardArcCount σ = D.arcCount := by
  rw [forwardArcCount_add_backwardArcCount_eq_loopless D hσ, isLoopless_iff_loopless_eq.mp hD]

end Partition

/-! ### Section 3: Feedback Arc Sets -/

section FeedbackArcSet
variable {V : Type*}

/-- An arc subset `E ⊆ D.arcSet` is a *feedback arc set* of `D` if deleting `E` leaves an acyclic
spanning subdigraph `D \ ofArcSet E`. -/
def IsFeedbackArcSet (D : Digraph V) (E : Set (V × V)) : Prop :=
  E ⊆ D.arcSet ∧ (D \ ofArcSet E).IsAcyclic

/-- Definitional unfolding of `Digraph.IsFeedbackArcSet`. -/
lemma isFeedbackArcSet_def (D : Digraph V) (E : Set (V × V)) :
    D.IsFeedbackArcSet E = (E ⊆ D.arcSet ∧ (D \ ofArcSet E).IsAcyclic) := rfl

/-- Characterization of `Digraph.IsFeedbackArcSet`. -/
@[simp, grind =] theorem isFeedbackArcSet_iff {D : Digraph V} {E : Set (V × V)} :
    D.IsFeedbackArcSet E ↔ E ⊆ D.arcSet ∧ (D \ ofArcSet E).IsAcyclic := .rfl

/-- Every feedback arc set of `D` is contained in `D.arcSet`. -/
theorem IsFeedbackArcSet.subset_arcSet {D : Digraph V} {E : Set (V × V)}
    (hE : D.IsFeedbackArcSet E) : E ⊆ D.arcSet := hE.1

/-- Deleting a feedback arc set `E` from `D` produces an acyclic digraph. -/
theorem IsFeedbackArcSet.isAcyclic_sdiff {D : Digraph V} {E : Set (V × V)}
    (hE : D.IsFeedbackArcSet E) : (D \ ofArcSet E).IsAcyclic := hE.2

/-- The full arc set `D.arcSet` is always a feedback arc set of `D`. -/
theorem isFeedbackArcSet_arcSet (D : Digraph V) : D.IsFeedbackArcSet D.arcSet := by
  simp

/-- The empty set `∅` is a feedback arc set of `D` if and only if `D` is acyclic. -/
theorem isFeedbackArcSet_empty_iff {D : Digraph V} : D.IsFeedbackArcSet ∅ ↔ D.IsAcyclic := by
  simp

/-- Reversing all arcs preserves and reflects feedback arc sets via coordinate swap. -/
theorem isFeedbackArcSet_reverse_iff {D : Digraph V} {E : Set (V × V)} :
    D.reverse.IsFeedbackArcSet (Prod.swap ⁻¹' E) ↔ D.IsFeedbackArcSet E := by
  have hrev : D.reverse \ ofArcSet (Prod.swap ⁻¹' E) = (D \ ofArcSet E).reverse := by
    ext u v
    simp [Set.mem_preimage]
  have hsub : Prod.swap ⁻¹' E ⊆ D.reverse.arcSet ↔ E ⊆ D.arcSet := by
    rw [arcSet_reverse]
    exact ⟨fun h ⟨u, v⟩ huv ↦ h (show (v, u) ∈ Prod.swap ⁻¹' E from huv), fun h p hp ↦ h hp⟩
  rw [isFeedbackArcSet_iff, isFeedbackArcSet_iff, hrev, isAcyclic_reverse_iff, hsub]

/-- In any loopless digraph `D` (on an arbitrary, possibly infinite vertex type), the backward arc
set `D.backwardArcSet σ` of any injective map `σ : V → α` into a linear order is a feedback arc
set of `D`. -/
theorem IsLoopless.isFeedbackArcSet_backwardArcSet {D : Digraph V} (hD : D.IsLoopless)
    {α : Type*} [LinearOrder α] {σ : V → α} (hσ : Function.Injective σ) :
    D.IsFeedbackArcSet (D.backwardArcSet σ) := by
  refine ⟨D.backwardArcSet_subset_arcSet σ, ?_⟩
  have hstep : ∀ {u v : V}, (D \ ofArcSet (D.backwardArcSet σ)).Adj u v → σ u < σ v := by
    intro u v huv
    simp only [sdiff_adj, ofArcSet_adj, mem_backwardArcSet_iff, not_and] at huv
    have hle : σ u ≤ σ v := not_lt.mp (huv.2 huv.1)
    exact lt_of_le_of_ne hle (hσ.ne (hD.ne_of_adj huv.1))
  have htrans : ∀ {u v : V},
      TransGen (D \ ofArcSet (D.backwardArcSet σ)).Adj u v → σ u < σ v := by
    intro u v huv
    induction huv with
    | single hadj => exact hstep hadj
    | tail _ hadj ih => exact ih.trans (hstep hadj)
  exact fun v hv ↦ lt_irrefl (σ v) (htrans hv)

end FeedbackArcSet

/-! ### Section 4: Feedback Arc Number and Maximum Forward-Arc Count -/

section ExtremalInvariants
variable {V : Type*}

/-- Every injective map `σ : V → α` from a finite type into a linear order realizes the same
strict-order comparisons as a bijection `τ : V ≃ Fin (Fintype.card V)`. -/
private lemma exists_equiv_fin_lt_iff_of_injective [Fintype V] {α : Type*} [LinearOrder α]
    {σ : V → α} (hσ : Function.Injective σ) :
    ∃ τ : V ≃ Fin (Fintype.card V), ∀ u v : V, τ u < τ v ↔ σ u < σ v := by
  let l : LinearOrder V := @LinearOrder.lift' V α _ σ hσ
  let e := (@Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl).symm
  refine ⟨e.toEquiv, fun u v ↦ ?_⟩
  exact @OrderIso.lt_iff_lt V (Fin (Fintype.card V)) l.toPreorder _ e u v

/-- The feedback arc number of a digraph `D`: the minimum cardinality of a finite feedback arc
set of `D` (returning `0` if no finite feedback arc set exists). -/
noncomputable def feedbackArcNumber (D : Digraph V) : ℕ :=
  sInf {n : ℕ | ∃ E : Set (V × V), E.Finite ∧ D.IsFeedbackArcSet E ∧ E.ncard = n}

/-- Definitional unfolding of `Digraph.feedbackArcNumber`. -/
lemma feedbackArcNumber_def (D : Digraph V) :
    D.feedbackArcNumber =
      sInf {n : ℕ | ∃ E : Set (V × V), E.Finite ∧ D.IsFeedbackArcSet E ∧ E.ncard = n} :=
  rfl

/-- The maximum forward-arc count of a finite digraph `D` over all vertex orderings
`σ : V ≃ Fin (Fintype.card V)`. -/
noncomputable def maxForwardArcCount [Fintype V] (D : Digraph V) : ℕ :=
  sSup {n : ℕ | ∃ σ : V ≃ Fin (Fintype.card V), D.forwardArcCount σ = n}

/-- Definitional unfolding of `Digraph.maxForwardArcCount`. -/
lemma maxForwardArcCount_def [Fintype V] (D : Digraph V) :
    D.maxForwardArcCount =
      sSup {n : ℕ | ∃ σ : V ≃ Fin (Fintype.card V), D.forwardArcCount σ = n} := rfl

/-- Every finite digraph `D` possesses a feedback arc set whose cardinality attains
`D.feedbackArcNumber`. -/
theorem exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber [Finite V] (D : Digraph V) :
    ∃ E : Set (V × V), D.IsFeedbackArcSet E ∧ E.ncard = D.feedbackArcNumber := by
  have hne : {n : ℕ | ∃ E : Set (V × V), E.Finite ∧ D.IsFeedbackArcSet E ∧ E.ncard = n}.Nonempty :=
    ⟨D.arcSet.ncard, D.arcSet, Set.toFinite _, D.isFeedbackArcSet_arcSet, rfl⟩
  obtain ⟨E, -, hE, hcard⟩ := Nat.sInf_mem hne
  exact ⟨E, hE, hcard⟩

/-- Any feedback arc set of `D` on a finite vertex type has cardinality at least
`D.feedbackArcNumber`. -/
theorem feedbackArcNumber_le_of_isFeedbackArcSet [Finite V] {D : Digraph V} {E : Set (V × V)}
    (hE : D.IsFeedbackArcSet E) : D.feedbackArcNumber ≤ E.ncard :=
  Nat.sInf_le ⟨E, Set.toFinite _, hE, rfl⟩

/-- The feedback arc number of `D` never exceeds `D.arcCount`. -/
theorem feedbackArcNumber_le_arcCount [Fintype V] (D : Digraph V) :
    D.feedbackArcNumber ≤ D.arcCount := by
  rw [arcCount_def]
  exact feedbackArcNumber_le_of_isFeedbackArcSet D.isFeedbackArcSet_arcSet

/-- A finite digraph has feedback arc number `0` if and only if it is acyclic. -/
theorem feedbackArcNumber_eq_zero_iff [Finite V] {D : Digraph V} :
    D.feedbackArcNumber = 0 ↔ D.IsAcyclic := by
  constructor
  · intro hzero
    obtain ⟨E, hE, hcard⟩ := D.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber
    rw [hzero, Set.ncard_eq_zero (Set.toFinite E)] at hcard
    rw [hcard] at hE
    exact isFeedbackArcSet_empty_iff.mp hE
  · intro hacyc
    rw [feedbackArcNumber_def]
    exact Nat.eq_zero_of_le_zero <|
      Nat.sInf_le (m := 0) ⟨∅, Set.finite_empty, isFeedbackArcSet_empty_iff.mpr hacyc,
        Set.ncard_empty _⟩

/-- The empty digraph `⊥` has feedback arc number `0`. -/
@[simp] theorem feedbackArcNumber_bot : (⊥ : Digraph V).feedbackArcNumber = 0 := by
  rw [feedbackArcNumber_def]
  exact Nat.eq_zero_of_le_zero <|
    Nat.sInf_le (m := 0) ⟨∅, Set.finite_empty, isFeedbackArcSet_empty_iff.mpr isAcyclic_bot,
      Set.ncard_empty _⟩

/-- Feedback arc number is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem feedbackArcNumber_mono [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.feedbackArcNumber ≤ D₂.feedbackArcNumber := by
  obtain ⟨E₂, hE₂, hcard⟩ := D₂.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber
  have hE₁ : D₁.IsFeedbackArcSet (E₂ ∩ D₁.arcSet) := by
    refine ⟨Set.inter_subset_right, ?_⟩
    have hle : D₁ \ ofArcSet (E₂ ∩ D₁.arcSet) ≤ D₂ \ ofArcSet E₂ := by
      intro u v huv
      simp only [sdiff_adj, ofArcSet_adj, Set.mem_inter_iff, mem_arcSet_iff, not_and] at huv ⊢
      exact ⟨h huv.1, fun hmem ↦ huv.2 hmem huv.1⟩
    exact hE₂.isAcyclic_sdiff.anti hle
  calc
    D₁.feedbackArcNumber ≤ (E₂ ∩ D₁.arcSet).ncard :=
      feedbackArcNumber_le_of_isFeedbackArcSet hE₁
    _ ≤ E₂.ncard := Set.ncard_inter_le_ncard_left E₂ D₁.arcSet (Set.toFinite _)
    _ = D₂.feedbackArcNumber := hcard

/-- Reversing all arcs preserves the feedback arc number. -/
@[simp] theorem feedbackArcNumber_reverse [Finite V] (D : Digraph V) :
    D.reverse.feedbackArcNumber = D.feedbackArcNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨E, hE, hcard⟩ := D.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber
    have hrev : D.reverse.IsFeedbackArcSet (Prod.swap ⁻¹' E) :=
      isFeedbackArcSet_reverse_iff.mpr hE
    calc
      D.reverse.feedbackArcNumber ≤ (Prod.swap ⁻¹' E).ncard :=
        feedbackArcNumber_le_of_isFeedbackArcSet hrev
      _ = E.ncard := by
        rw [← Set.ncard_image_of_injective _ Prod.swap_injective,
          Set.image_preimage_eq_iff.mpr (by simp [Prod.swap_surjective.range_eq])]
      _ = D.feedbackArcNumber := hcard
  · obtain ⟨E, hE, hcard⟩ := D.reverse.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber
    have hfwd : D.IsFeedbackArcSet (Prod.swap ⁻¹' E) := by
      rw [← reverse_reverse D]
      exact isFeedbackArcSet_reverse_iff.mpr hE
    calc
      D.feedbackArcNumber ≤ (Prod.swap ⁻¹' E).ncard :=
        feedbackArcNumber_le_of_isFeedbackArcSet hfwd
      _ = E.ncard := by
        rw [← Set.ncard_image_of_injective _ Prod.swap_injective,
          Set.image_preimage_eq_iff.mpr (by simp [Prod.swap_surjective.range_eq])]
      _ = D.reverse.feedbackArcNumber := hcard

private lemma feedbackArcNumber_le_of_iso {A B : Type*} [Finite A] [Finite B]
    {G : Digraph A} {H : Digraph B} (ψ : G.Iso H) :
    H.feedbackArcNumber ≤ G.feedbackArcNumber := by
  obtain ⟨F, hF, hcard⟩ := G.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber
  let F' : Set (B × B) := Prod.map ψ ψ '' F
  have hsub : F' ⊆ H.arcSet := by
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    exact ψ.map_rel_iff.mpr (hF.subset_arcSet huv)
  have hiso : (G \ ofArcSet F).Iso (H \ ofArcSet F') :=
    { toEquiv := ψ.toEquiv
      map_rel_iff' := by
        intro u v
        have hinj : Function.Injective (Prod.map ψ ψ) := ψ.injective.prodMap ψ.injective
        change (H \ ofArcSet F').Adj (ψ u) (ψ v) ↔ (G \ ofArcSet F).Adj u v
        simp only [sdiff_adj, ofArcSet_adj, F']
        rw [← Prod.map_apply, hinj.mem_set_image, ψ.map_rel_iff] }
  have hF' : H.IsFeedbackArcSet F' := ⟨hsub, hiso.isAcyclic_iff.mp hF.isAcyclic_sdiff⟩
  calc
    H.feedbackArcNumber ≤ F'.ncard := feedbackArcNumber_le_of_isFeedbackArcSet hF'
    _ = F.ncard := Set.ncard_image_of_injective F (ψ.injective.prodMap ψ.injective)
    _ = G.feedbackArcNumber := hcard

/-- Digraph isomorphisms preserve the feedback arc number. -/
theorem Iso.feedbackArcNumber_eq {W : Type*} [Finite V] [Finite W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) : E.feedbackArcNumber = D.feedbackArcNumber :=
  le_antisymm (feedbackArcNumber_le_of_iso φ) (feedbackArcNumber_le_of_iso φ.symm)

/-- Transporting a finite digraph along a vertex bijection preserves `feedbackArcNumber`. -/
@[simp] theorem feedbackArcNumber_mapEquiv {W : Type*} [Finite V] [Finite W] (D : Digraph V)
    (e : V ≃ W) : (D.mapEquiv e).feedbackArcNumber = D.feedbackArcNumber :=
  (D.isoMapEquiv e).feedbackArcNumber_eq

private lemma bddAbove_forwardArcCount [Fintype V] (D : Digraph V) :
    BddAbove {n : ℕ | ∃ σ : V ≃ Fin (Fintype.card V), D.forwardArcCount σ = n} :=
  ⟨D.arcCount, by rintro n ⟨σ, rfl⟩; exact D.forwardArcCount_le_arcCount σ⟩

/-- Every bijection `σ : V ≃ Fin (Fintype.card V)` has forward arc count at most
`D.maxForwardArcCount`. -/
theorem forwardArcCount_le_maxForwardArcCount [Fintype V] (D : Digraph V)
    (σ : V ≃ Fin (Fintype.card V)) : D.forwardArcCount σ ≤ D.maxForwardArcCount :=
  le_csSup (bddAbove_forwardArcCount D) ⟨σ, rfl⟩

/-- Every injective map `σ : V → α` from a finite vertex type into a linear order has forward arc
count at most `D.maxForwardArcCount`. -/
theorem forwardArcCount_le_maxForwardArcCount_of_injective [Fintype V] (D : Digraph V)
    {α : Type*} [LinearOrder α] {σ : V → α} (hσ : Function.Injective σ) :
    D.forwardArcCount σ ≤ D.maxForwardArcCount := by
  obtain ⟨τ, hτ⟩ := exists_equiv_fin_lt_iff_of_injective hσ
  have hset : D.forwardArcSet σ = D.forwardArcSet τ := by
    ext ⟨u, v⟩
    simp [hτ]
  rw [forwardArcCount_def, hset, ← forwardArcCount_def]
  exact D.forwardArcCount_le_maxForwardArcCount τ

/-- Every finite digraph `D` admits a bijection `σ : V ≃ Fin (Fintype.card V)` attaining
`D.maxForwardArcCount`. -/
theorem exists_equiv_fin_forwardArcCount_eq_maxForwardArcCount [Fintype V] (D : Digraph V) :
    ∃ σ : V ≃ Fin (Fintype.card V), D.forwardArcCount σ = D.maxForwardArcCount := by
  have hne : {n : ℕ | ∃ σ : V ≃ Fin (Fintype.card V), D.forwardArcCount σ = n}.Nonempty :=
    ⟨D.forwardArcCount (Fintype.equivFin V), Fintype.equivFin V, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_forwardArcCount D)

/-- The maximum forward-arc count of `D` never exceeds `D.arcCount`. -/
theorem maxForwardArcCount_le_arcCount [Fintype V] (D : Digraph V) :
    D.maxForwardArcCount ≤ D.arcCount := by
  obtain ⟨σ, hσ⟩ := D.exists_equiv_fin_forwardArcCount_eq_maxForwardArcCount
  exact hσ ▸ D.forwardArcCount_le_arcCount σ

/-- The empty digraph `⊥` has maximum forward-arc count `0`. -/
@[simp] theorem maxForwardArcCount_bot [Fintype V] : (⊥ : Digraph V).maxForwardArcCount = 0 := by
  obtain ⟨σ, hσ⟩ := (⊥ : Digraph V).exists_equiv_fin_forwardArcCount_eq_maxForwardArcCount
  simpa using hσ.symm

/-- Maximum forward-arc count is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem maxForwardArcCount_mono [Fintype V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.maxForwardArcCount ≤ D₂.maxForwardArcCount := by
  obtain ⟨σ, hσ⟩ := D₁.exists_equiv_fin_forwardArcCount_eq_maxForwardArcCount
  exact hσ ▸ (forwardArcCount_mono h σ).trans (D₂.forwardArcCount_le_maxForwardArcCount σ)

/-- Reversing all arcs preserves the maximum forward-arc count. -/
@[simp] theorem maxForwardArcCount_reverse [Fintype V] (D : Digraph V) :
    D.reverse.maxForwardArcCount = D.maxForwardArcCount := by
  have hle : ∀ G : Digraph V, G.reverse.maxForwardArcCount ≤ G.maxForwardArcCount := by
    intro G
    obtain ⟨σ, hσ⟩ := G.reverse.exists_equiv_fin_forwardArcCount_eq_maxForwardArcCount
    rw [← hσ, forwardArcCount_reverse, ← forwardArcCount_comp_finRev]
    exact G.forwardArcCount_le_maxForwardArcCount_of_injective
      (Fin.rev_injective.comp σ.injective)
  exact le_antisymm (hle D) (by simpa using hle D.reverse)

/-- Deleting self-loops leaves `D.maxForwardArcCount` unchanged. -/
@[simp] theorem maxForwardArcCount_loopless [Fintype V] (D : Digraph V) :
    D.loopless.maxForwardArcCount = D.maxForwardArcCount := by
  simp only [maxForwardArcCount_def, forwardArcCount_loopless]

private lemma maxForwardArcCount_mapEquiv_le {A B : Type*} [Fintype A] [Fintype B]
    (G : Digraph A) (f : A ≃ B) : (G.mapEquiv f).maxForwardArcCount ≤ G.maxForwardArcCount := by
  obtain ⟨σ, hσ⟩ := (G.mapEquiv f).exists_equiv_fin_forwardArcCount_eq_maxForwardArcCount
  rw [← hσ, forwardArcCount_mapEquiv]
  exact G.forwardArcCount_le_maxForwardArcCount_of_injective (σ.injective.comp f.injective)

/-- Transporting a finite digraph along a vertex bijection preserves `maxForwardArcCount`. -/
@[simp] theorem maxForwardArcCount_mapEquiv {W : Type*} [Fintype V] [Fintype W] (D : Digraph V)
    (e : V ≃ W) : (D.mapEquiv e).maxForwardArcCount = D.maxForwardArcCount := by
  refine le_antisymm (maxForwardArcCount_mapEquiv_le D e) ?_
  have hback : (D.mapEquiv e).mapEquiv e.symm = D := by
    rw [← mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_refl]
  conv_lhs => rw [← hback]
  exact maxForwardArcCount_mapEquiv_le (D.mapEquiv e) e.symm

/-- Digraph isomorphisms preserve the maximum forward-arc count. -/
theorem Iso.maxForwardArcCount_eq {W : Type*} [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) : E.maxForwardArcCount = D.maxForwardArcCount := by
  have hmap : D.mapEquiv φ.toEquiv = E := by
    ext x y
    simp only [mapEquiv_adj]
    exact φ.symm.map_rel_iff
  rw [← hmap, maxForwardArcCount_mapEquiv]

end ExtremalInvariants

/-! ### Section 5: Harary's Ordering Theorem -/

section HararyOrderingTheorem
variable {V : Type*}

/-- **Harary's ordering lower bound (injective linear-order form)**: in any finite loopless digraph
`D`, every injective map `σ : V → α` into a linear order produces at least `D.feedbackArcNumber`
backward arcs. -/
theorem IsLoopless.feedbackArcNumber_le_backwardArcCount_of_injective [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {α : Type*} [LinearOrder α] {σ : V → α} (hσ : Function.Injective σ) :
    D.feedbackArcNumber ≤ D.backwardArcCount σ :=
  feedbackArcNumber_le_of_isFeedbackArcSet (hD.isFeedbackArcSet_backwardArcSet hσ)

/-- **Harary's ordering lower bound**: in any finite loopless digraph `D`, every bijection
`σ : V ≃ Fin (Fintype.card V)` has at least `D.feedbackArcNumber` backward arcs. -/
theorem IsLoopless.feedbackArcNumber_le_backwardArcCount [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (σ : V ≃ Fin (Fintype.card V)) :
    D.feedbackArcNumber ≤ D.backwardArcCount σ :=
  hD.feedbackArcNumber_le_backwardArcCount_of_injective σ.injective

/-- **Harary's ordering attainment theorem**: every finite loopless digraph `D` admits a vertex
ordering `σ : V ≃ Fin (Fintype.card V)` whose backward arc count equals `D.feedbackArcNumber`. -/
theorem IsLoopless.exists_equiv_fin_backwardArcCount_eq_feedbackArcNumber [Fintype V]
    {D : Digraph V} (hD : D.IsLoopless) :
    ∃ σ : V ≃ Fin (Fintype.card V), D.backwardArcCount σ = D.feedbackArcNumber := by
  obtain ⟨E, hE, hcard⟩ := D.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hE.isAcyclic_sdiff
  have hsub : D.backwardArcSet σ ⊆ E := by
    rintro ⟨u, v⟩ ⟨huv, hlt⟩
    by_contra hnot
    have hadj : (D \ ofArcSet E).Adj u v := ⟨huv, hnot⟩
    exact lt_asymm hlt (hσ hadj)
  have hle : D.backwardArcCount σ ≤ D.feedbackArcNumber := by
    rw [← hcard, backwardArcCount_def]
    exact Set.ncard_le_ncard hsub (Set.toFinite E)
  exact ⟨σ, le_antisymm hle (hD.feedbackArcNumber_le_backwardArcCount σ)⟩

/-- **Harary's ordering infimum characterization**: on any finite loopless digraph `D`,
`D.feedbackArcNumber` equals the minimum backward arc count over all bijections
`σ : V ≃ Fin (Fintype.card V)`. -/
theorem IsLoopless.feedbackArcNumber_eq_sInf_backwardArcCount [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) :
    D.feedbackArcNumber =
      sInf {n : ℕ | ∃ σ : V ≃ Fin (Fintype.card V), D.backwardArcCount σ = n} := by
  obtain ⟨σ, hσ⟩ := hD.exists_equiv_fin_backwardArcCount_eq_feedbackArcNumber
  refine le_antisymm ?_ (Nat.sInf_le ⟨σ, hσ⟩)
  exact le_csInf ⟨D.feedbackArcNumber, σ, hσ⟩ fun n ⟨τ, hτ⟩ ↦
    hτ ▸ hD.feedbackArcNumber_le_backwardArcCount τ

/-- **Harary's ordering attainment (permutation form on `Fin n`)**: every loopless digraph on
`Fin n` admits a permutation `π : Equiv.Perm (Fin n)` with
`D.backwardArcCount π = D.feedbackArcNumber`. -/
theorem IsLoopless.exists_perm_backwardArcCount_eq_feedbackArcNumber {n : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsLoopless) :
    ∃ π : Equiv.Perm (Fin n), D.backwardArcCount π = D.feedbackArcNumber := by
  obtain ⟨σ, hσ⟩ := hD.exists_equiv_fin_backwardArcCount_eq_feedbackArcNumber
  let π : Equiv.Perm (Fin n) := σ.trans (finCongr (Fintype.card_fin n))
  have hset : D.backwardArcSet π = D.backwardArcSet σ := by
    ext ⟨u, v⟩
    simp only [mem_backwardArcSet_iff, π, Equiv.trans_apply, Fin.lt_def, finCongr_apply_coe]
  refine ⟨π, ?_⟩
  rw [backwardArcCount_def, hset, ← backwardArcCount_def, hσ]

/-- **Duality between maximum acyclic subdigraph and minimum feedback arc set**: in any finite
loopless digraph `D`, `D.maxForwardArcCount + D.feedbackArcNumber = D.arcCount`. -/
theorem IsLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount [Fintype V]
    {D : Digraph V} (hD : D.IsLoopless) :
    D.maxForwardArcCount + D.feedbackArcNumber = D.arcCount := by
  obtain ⟨σ₁, hσ₁⟩ := D.exists_equiv_fin_forwardArcCount_eq_maxForwardArcCount
  obtain ⟨σ₂, hσ₂⟩ := hD.exists_equiv_fin_backwardArcCount_eq_feedbackArcNumber
  have hsum₁ := hD.forwardArcCount_add_backwardArcCount_eq_arcCount σ₁.injective
  have hsum₂ := hD.forwardArcCount_add_backwardArcCount_eq_arcCount σ₂.injective
  have hback₁ := hD.feedbackArcNumber_le_backwardArcCount σ₁
  have hfwd₂ := D.forwardArcCount_le_maxForwardArcCount σ₂
  omega

/-- Any injective ordering achieving the minimum backward arc count on a finite loopless digraph
simultaneously achieves the maximum forward arc count. -/
theorem IsLoopless.forwardArcCount_eq_maxForwardArcCount_of_backwardArcCount_eq [Fintype V]
    {D : Digraph V} (hD : D.IsLoopless) {α : Type*} [LinearOrder α] {σ : V → α}
    (hσ : Function.Injective σ) (hback : D.backwardArcCount σ = D.feedbackArcNumber) :
    D.forwardArcCount σ = D.maxForwardArcCount := by
  have hsum := hD.forwardArcCount_add_backwardArcCount_eq_arcCount hσ
  have hmax := hD.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount
  omega

/-- Any injective ordering achieving the maximum forward arc count on a finite loopless digraph
simultaneously achieves the minimum backward arc count. -/
theorem IsLoopless.backwardArcCount_eq_feedbackArcNumber_of_forwardArcCount_eq [Fintype V]
    {D : Digraph V} (hD : D.IsLoopless) {α : Type*} [LinearOrder α] {σ : V → α}
    (hσ : Function.Injective σ) (hfwd : D.forwardArcCount σ = D.maxForwardArcCount) :
    D.backwardArcCount σ = D.feedbackArcNumber := by
  have hsum := hD.forwardArcCount_add_backwardArcCount_eq_arcCount hσ
  have hmax := hD.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount
  omega

/-- **Simultaneous extremal permutation on `Fin n`**: every loopless digraph on `Fin n` admits a
permutation `π : Equiv.Perm (Fin n)` simultaneously achieving `D.maxForwardArcCount` and
`D.feedbackArcNumber`. -/
theorem IsLoopless.exists_perm_forwardArcCount_and_backwardArcCount {n : ℕ}
    {D : Digraph (Fin n)} (hD : D.IsLoopless) :
    ∃ π : Equiv.Perm (Fin n),
      D.forwardArcCount π = D.maxForwardArcCount ∧ D.backwardArcCount π = D.feedbackArcNumber := by
  obtain ⟨π, hπ⟩ := hD.exists_perm_backwardArcCount_eq_feedbackArcNumber
  exact ⟨π, hD.forwardArcCount_eq_maxForwardArcCount_of_backwardArcCount_eq π.injective hπ, hπ⟩

end HararyOrderingTheorem

/-! ### Section 6: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isLoopless_cycle_fin_three :
    (ofArcSet ({(0, 1), (1, 2), (2, 0)} : Set (Fin 3 × Fin 3))).IsLoopless := by
  intro v hv
  fin_cases v <;> simp at hv

private lemma arcCount_cycle_fin_three :
    (ofArcSet ({(0, 1), (1, 2), (2, 0)} : Set (Fin 3 × Fin 3))).arcCount = 3 := by
  rw [arcCount_def, arcSet_ofArcSet,
    Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

private lemma isAcyclic_path_fin_three :
    (ofArcSet ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3))).IsAcyclic := by
  refine isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp at huv ⊢

private lemma arcCount_path_fin_three :
    (ofArcSet ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3))).arcCount = 2 := by
  rw [arcCount_def, arcSet_ofArcSet,
    Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

/-- Non-vacuity witness on `Fin 3`: the directed 3-cycle `0 → 1 → 2 → 0` has feedback arc number
`1`. -/
theorem feedbackArcNumber_cycle_fin_three :
    (ofArcSet ({(0, 1), (1, 2), (2, 0)} : Set (Fin 3 × Fin 3))).feedbackArcNumber = 1 := by
  let C : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 2), (2, 0)}
  have hnot : ¬ C.IsAcyclic := by
    intro hacyc
    have h01 : C.Adj 0 1 := by simp [C]
    have h12 : C.Adj 1 2 := by simp [C]
    have h20 : C.Adj 2 0 := by simp [C]
    exact hacyc 0 (((TransGen.single h01).tail h12).tail h20)
  have hpos : 1 ≤ C.feedbackArcNumber :=
    Nat.pos_of_ne_zero (fun hzero ↦ hnot (feedbackArcNumber_eq_zero_iff.mp hzero))
  have hbackSet : C.backwardArcSet (id : Fin 3 → Fin 3) = {(2, 0)} := by
    ext ⟨u, v⟩
    simp only [mem_backwardArcSet_iff, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      id_eq, C]
    fin_cases u <;> fin_cases v <;> decide
  have hle : C.feedbackArcNumber ≤ 1 := by
    have hle' := isLoopless_cycle_fin_three.feedbackArcNumber_le_backwardArcCount_of_injective
      Function.injective_id
    rwa [backwardArcCount_def, hbackSet, Set.ncard_singleton] at hle'
  exact Nat.le_antisymm hle hpos

/-- Non-vacuity witness on `Fin 3`: the directed 3-cycle `0 → 1 → 2 → 0` has maximum forward-arc
count `2`. -/
theorem maxForwardArcCount_cycle_fin_three :
    (ofArcSet ({(0, 1), (1, 2), (2, 0)} : Set (Fin 3 × Fin 3))).maxForwardArcCount = 2 := by
  have hsum := isLoopless_cycle_fin_three.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount
  rw [feedbackArcNumber_cycle_fin_three, arcCount_cycle_fin_three] at hsum
  omega

/-- Non-vacuity witness on `Fin 3`: the directed 2-arc path `0 → 1 → 2` has feedback arc number
`0`. -/
theorem feedbackArcNumber_path_fin_three :
    (ofArcSet ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3))).feedbackArcNumber = 0 :=
  feedbackArcNumber_eq_zero_iff.mpr isAcyclic_path_fin_three

/-- Non-vacuity witness on `Fin 3`: the directed 2-arc path `0 → 1 → 2` has maximum forward-arc
count `2`. -/
theorem maxForwardArcCount_path_fin_three :
    (ofArcSet ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3))).maxForwardArcCount = 2 := by
  have hsum :=
    isAcyclic_path_fin_three.isLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount
  rw [feedbackArcNumber_path_fin_three, arcCount_path_fin_three] at hsum
  omega

/-- Combined non-vacuity witness on `Fin 3` exhibiting both a cyclic loopless digraph
(`0 → 1 → 2 → 0`, with `feedbackArcNumber = 1`, `maxForwardArcCount = 2`) and an acyclic digraph
(`0 → 1 → 2`, with `feedbackArcNumber = 0`, `maxForwardArcCount = 2`). -/
theorem exists_fin_three_feedback_arc_witnesses :
    (∃ C : Digraph (Fin 3), C.IsLoopless ∧ ¬ C.IsAcyclic ∧
      C.feedbackArcNumber = 1 ∧ C.maxForwardArcCount = 2) ∧
    (∃ P : Digraph (Fin 3), P.IsAcyclic ∧
      P.feedbackArcNumber = 0 ∧ P.maxForwardArcCount = 2) :=
  ⟨⟨ofArcSet {(0, 1), (1, 2), (2, 0)}, isLoopless_cycle_fin_three,
      fun h ↦ by have := feedbackArcNumber_eq_zero_iff.mpr h
                 rw [feedbackArcNumber_cycle_fin_three] at this; omega,
      feedbackArcNumber_cycle_fin_three, maxForwardArcCount_cycle_fin_three⟩,
    ⟨ofArcSet {(0, 1), (1, 2)}, isAcyclic_path_fin_three,
      feedbackArcNumber_path_fin_three, maxForwardArcCount_path_fin_three⟩⟩

/-- Sharpness witness for `IsLoopless` in Harary's ordering theorem: on `Fin 1`, the looped
complete digraph `⊤` has `feedbackArcNumber = 1`, while every bijection `σ` has
`backwardArcCount σ = 0`. -/
theorem feedbackArcNumber_top_fin_one_witness :
    ¬ (⊤ : Digraph (Fin 1)).IsLoopless ∧
      (⊤ : Digraph (Fin 1)).feedbackArcNumber = 1 ∧
      ∀ σ : Fin 1 ≃ Fin (Fintype.card (Fin 1)), (⊤ : Digraph (Fin 1)).backwardArcCount σ = 0 := by
  refine ⟨fun h ↦ h 0 trivial, ?_, fun σ ↦ ?_⟩
  · have hnot : ¬ (⊤ : Digraph (Fin 1)).IsAcyclic := fun h ↦ h 0 (.single trivial)
    have hpos : 1 ≤ (⊤ : Digraph (Fin 1)).feedbackArcNumber :=
      Nat.pos_of_ne_zero (fun hzero ↦ hnot (feedbackArcNumber_eq_zero_iff.mp hzero))
    have hle : (⊤ : Digraph (Fin 1)).feedbackArcNumber ≤ 1 := by
      have hle' := (⊤ : Digraph (Fin 1)).feedbackArcNumber_le_arcCount
      simp only [arcCount_top, Fintype.card_fin, mul_one] at hle'
      exact hle'
    omega
  · have hemp : (⊤ : Digraph (Fin 1)).backwardArcSet σ = ∅ := by
      ext ⟨u, v⟩
      fin_cases u
      fin_cases v
      simp
    rw [backwardArcCount_def, hemp, Set.ncard_empty]

end Witnesses

end Digraph
