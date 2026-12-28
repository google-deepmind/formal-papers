/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# $k$-Independent Sets, the $k$-Independence Number, and Deletion Minimax

Reusable graph-theoretic foundations for $k$-independent vertex sets, the $k$-independence
number $\alpha_k(G)$, and the complementary deletion-degree minimax identity on canonical Mathlib
`SimpleGraph` carriers (arbitrary or finite), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `SimpleGraph.IsKIndepSet`: $k$-independent vertex subsets (`G.neighborSet v ∩ S` is finite of
  cardinality at most `k` for every `v ∈ S`).
- `SimpleGraph.IsNKIndepSet`: `n`-element finite `k`-independent sets in `G`.
- `SimpleGraph.kIndepNum`: the natural-valued supremum of cardinalities of finite
  `k`-independent sets in `G`, equal to $\alpha_k(G)$ on finite graphs and returning `0`
  when the attainable cardinalities are unbounded.

## Main results

- **Basic API and characterizations of `SimpleGraph.IsKIndepSet`**:
  `SimpleGraph.isKIndepSet_def`, `SimpleGraph.isKIndepSet_iff`,
  `SimpleGraph.isKIndepSet_empty`, `SimpleGraph.isKIndepSet_singleton`,
  `SimpleGraph.isKIndepSet_bot`, `SimpleGraph.IsKIndepSet.finite_neighborSet_inter`,
  `SimpleGraph.IsKIndepSet.ncard_neighborSet_inter_le`, `SimpleGraph.IsKIndepSet.anti`,
  `SimpleGraph.IsKIndepSet.mono_k`, `SimpleGraph.IsKIndepSet.of_le`,
  `SimpleGraph.isKIndepSet_zero_iff_isIndepSet`, `SimpleGraph.Iso.isKIndepSet_image_iff`,
  `SimpleGraph.isKIndepSet_coe_iff_degree_induce_le`,
  `SimpleGraph.isKIndepSet_coe_iff_maxDegree_induce_le`,
  `SimpleGraph.isKIndepSet_finset_iff_degree_induce_le`,
  `SimpleGraph.isKIndepSet_finset_iff_maxDegree_induce_le`,
  `SimpleGraph.isKIndepSet_iff_induce_compl`, `SimpleGraph.isKIndepSet_insert_isIsolated`,
  `SimpleGraph.isKIndepSet_sum_iff`.
- **`n`-element `k`-independent sets and $\alpha_k(G)$**:
  `SimpleGraph.isNKIndepSet_iff`, `SimpleGraph.isNKIndepSet_zero_iff_isNIndepSet`,
  `SimpleGraph.isNKIndepSet_empty`, `SimpleGraph.isNKIndepSet_singleton`,
  `SimpleGraph.IsNKIndepSet.mono_k`, `SimpleGraph.IsNKIndepSet.of_le`,
  `SimpleGraph.kIndepNum_def`, `SimpleGraph.kIndepNum_zero_eq_indepNum`,
  `SimpleGraph.IsKIndepSet.card_le_kIndepNum`, `SimpleGraph.exists_isNKIndepSet_kIndepNum`,
  `SimpleGraph.kIndepNum_le_natCard`, `SimpleGraph.kIndepNum_le_card`,
  `SimpleGraph.kIndepNum_of_isEmpty`, `SimpleGraph.kIndepNum_mono`, `SimpleGraph.kIndepNum_anti`,
  `SimpleGraph.Iso.kIndepNum_eq`, `SimpleGraph.kIndepNum_eq_card_of_maxDegree_le`,
  `SimpleGraph.kIndepNum_bot`, `SimpleGraph.kIndepNum_top`, `SimpleGraph.kIndepNum_sum`,
  `SimpleGraph.kIndepNum_eq_kIndepNum_induce_not_isIsolated_add`.
- **Deletion minimax bridge**:
  `SimpleGraph.exists_min_max_maxDegree_induce_compl`, `SimpleGraph.exists_min_max_kIndepNum`,
  `SimpleGraph.min_max_maxDegree_induce_compl_eq_kIndepNum`.
- **Small-graph evaluations**:
  `SimpleGraph.isKIndepSet_top_fin_three_witness`, `SimpleGraph.kIndepNum_top_fin_three_witness`,
  `SimpleGraph.isKIndepSet_pathGraph_three_witness`,
  `SimpleGraph.kIndepNum_pathGraph_three_witness`, `SimpleGraph.min_max_top_fin_three`,
  `SimpleGraph.min_max_pathGraph_three`.

## References

- A. Brandstädt, *Partitions of graphs into one or two independent sets and cliques*, Discrete
  Mathematics **152** (1996), 47–54, `doi:10.1016/0012-365x(94)00296-u`.
- A. Hajnal, *A Theorem on $k$-Saturated Graphs*, Canadian Journal of Mathematics **17** (1965),
  720–724, `doi:10.4153/cjm-1965-072-1`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007,
  `doi:10.1007/978-1-84628-970-5`.
- R. Diestel, *Graph Theory*, Springer, 2017, `doi:10.1007/978-3-662-53622-3`.
* Csilla Bujtás, Pakanun Dokyeesun, Sandi Klavžar, *Thresholds for the monochromatic clique
  transversal game*, Expositiones Mathematicae **41** (2023), no. 1, 202–219,
  doi:10.1016/j.exmath.2022.11.001, Section 1.1 and Theorem 2.1 (Claim 3); arXiv:2207.03203
  (2022) (source licensed under CC BY 4.0).

The works of Brandstädt on partitions and Hajnal on saturation are background references;
the definitions and the deletion-degree minimax identity are as in Bujtás, Dokyeesun and Klavžar.

## Tags

simple graph, k-independent set, k-independence number, bounded-degree deletion, minimax
-/

public section

namespace SimpleGraph

/-! ### 1. $k$-Independent Sets -/

section KIndepSet

variable {V W : Type*}

/-- A set of vertices `S` in `G` is **`k`-independent** if every vertex `v ∈ S` has finitely many
neighbors in `S`, and at most `k` of them. -/
@[expose]
def IsKIndepSet (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ v ∈ S, (G.neighborSet v ∩ S).Finite ∧ (G.neighborSet v ∩ S).ncard ≤ k

/-- Definitional unfolding of `SimpleGraph.IsKIndepSet`. -/
lemma isKIndepSet_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsKIndepSet k S =
      ∀ v ∈ S, (G.neighborSet v ∩ S).Finite ∧ (G.neighborSet v ∩ S).ncard ≤ k := rfl

/-- Characterization of `SimpleGraph.IsKIndepSet`. -/
@[grind =]
lemma isKIndepSet_iff (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsKIndepSet k S ↔
      ∀ v ∈ S, (G.neighborSet v ∩ S).Finite ∧ (G.neighborSet v ∩ S).ncard ≤ k := Iff.rfl

/-- The empty vertex set is `k`-independent in every graph. -/
@[simp]
lemma isKIndepSet_empty (G : SimpleGraph V) (k : ℕ) : G.IsKIndepSet k ∅ :=
  fun _ hv ↦ False.elim hv

/-- Every singleton vertex set is `k`-independent. -/
@[simp]
lemma isKIndepSet_singleton (G : SimpleGraph V) (k : ℕ) (v : V) : G.IsKIndepSet k {v} := by
  intro u hu
  rw [Set.mem_singleton_iff] at hu
  subst hu
  have hinter : G.neighborSet u ∩ {u} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hadj, hwu⟩ ↦ G.ne_of_adj hadj hwu.symm
  rw [hinter]
  exact ⟨Set.finite_empty, by simp⟩

/-- Every vertex subset is `k`-independent in the edgeless graph `⊥`. -/
@[simp]
lemma isKIndepSet_bot (k : ℕ) (S : Set V) : (⊥ : SimpleGraph V).IsKIndepSet k S := by
  intro v _
  rw [neighborSet_bot, Set.empty_inter]
  exact ⟨Set.finite_empty, by simp⟩

/-- Every vertex in a `k`-independent set `S` has finite `S`-neighborhood. -/
lemma IsKIndepSet.finite_neighborSet_inter {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : G.IsKIndepSet k S) {v : V} (hv : v ∈ S) : (G.neighborSet v ∩ S).Finite :=
  (hS v hv).1

/-- Every vertex in a `k`-independent set `S` has at most `k` neighbors in `S`. -/
lemma IsKIndepSet.ncard_neighborSet_inter_le {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : G.IsKIndepSet k S) {v : V} (hv : v ∈ S) : (G.neighborSet v ∩ S).ncard ≤ k :=
  (hS v hv).2

/-- Hereditary property: subsets of `k`-independent sets are `k`-independent. -/
lemma IsKIndepSet.anti {G : SimpleGraph V} {k : ℕ} {S T : Set V}
    (hT : G.IsKIndepSet k T) (hST : S ⊆ T) : G.IsKIndepSet k S := fun v hv ↦ by
  have hsub : G.neighborSet v ∩ S ⊆ G.neighborSet v ∩ T := Set.inter_subset_inter_right _ hST
  have hfin := hT.finite_neighborSet_inter (hST hv)
  exact ⟨hfin.subset hsub,
    (Set.ncard_le_ncard hsub hfin).trans (hT.ncard_neighborSet_inter_le (hST hv))⟩

/-- Monotonicity of `k`-independence in `k`. -/
lemma IsKIndepSet.mono_k {G : SimpleGraph V} {k₁ k₂ : ℕ} {S : Set V}
    (hS : G.IsKIndepSet k₁ S) (hk : k₁ ≤ k₂) : G.IsKIndepSet k₂ S :=
  fun _ hv ↦ ⟨hS.finite_neighborSet_inter hv, (hS.ncard_neighborSet_inter_le hv).trans hk⟩

/-- Antitonicity of `k`-independence under spanning subgraph inclusion `G ≤ H`. -/
lemma IsKIndepSet.of_le {G H : SimpleGraph V} {k : ℕ} {S : Set V}
    (hH : H.IsKIndepSet k S) (hGH : G ≤ H) : G.IsKIndepSet k S := fun v hv ↦ by
  have hsub : G.neighborSet v ∩ S ⊆ H.neighborSet v ∩ S :=
    Set.inter_subset_inter_left _ (neighborSet_mono hGH v)
  have hfin := hH.finite_neighborSet_inter hv
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hH.ncard_neighborSet_inter_le hv)⟩

/-- `0`-independent sets in `G` are precisely ordinary independent sets, without any finiteness
assumption on the vertex type. -/
theorem isKIndepSet_zero_iff_isIndepSet (G : SimpleGraph V) (S : Set V) :
    G.IsKIndepSet 0 S ↔ G.IsIndepSet S := by
  refine ⟨fun h u hu v hv _ hadj ↦ ?_, fun h v hv ↦ ?_⟩
  · have h0 : G.neighborSet u ∩ S = ∅ :=
      (Set.ncard_eq_zero (h.finite_neighborSet_inter hu)).mp
        (Nat.le_zero.mp (h.ncard_neighborSet_inter_le hu))
    exact (h0 ▸ ⟨hadj, hv⟩ : v ∈ (∅ : Set V))
  · have h0 : G.neighborSet v ∩ S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hadj, hw⟩ ↦
      h hv hw hadj.ne hadj
    rw [h0]
    exact ⟨Set.finite_empty, by simp⟩

private lemma Iso.image_neighborSet_inter_kIndep {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (S : Set V) : e '' (G.neighborSet v ∩ S) = H.neighborSet (e v) ∩ e '' S :=
  Set.ext fun _ ↦ ⟨fun ⟨u, ⟨hadj, hu⟩, hw⟩ ↦ hw ▸ ⟨e.map_adj_iff.mpr hadj, u, hu, rfl⟩,
    fun ⟨hadj, u, hu, hw⟩ ↦ ⟨u, ⟨e.map_adj_iff.mp (hw ▸ hadj), hu⟩, hw⟩⟩

/-- Graph isomorphisms preserve and reflect `k`-independent sets under direct image. -/
lemma Iso.isKIndepSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} {S : Set V} : H.IsKIndepSet k (e '' S) ↔ G.IsKIndepSet k S := by
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hmem := h (e v) ⟨v, hv, rfl⟩
    rw [← e.image_neighborSet_inter_kIndep v S, Set.finite_image_iff e.injective.injOn,
      Set.ncard_image_of_injective _ e.injective] at hmem
    exact hmem
  · obtain ⟨v, hv, rfl⟩ := hw
    rw [← e.image_neighborSet_inter_kIndep v S, Set.finite_image_iff e.injective.injOn,
      Set.ncard_image_of_injective _ e.injective]
    exact h v hv

private lemma image_neighborSet_induce (G : SimpleGraph V) (S : Set V) (v : S) :
    Subtype.val '' (G.induce S).neighborSet v = G.neighborSet v.val ∩ S := by
  ext w
  simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, exists_and_right,
    exists_eq_right, exists_prop, Set.mem_inter_iff]
  exact and_comm

/-- For a finite subset `S`, `S` is `k`-independent iff every vertex of `G.induce S` has degree at
most `k`. -/
theorem isKIndepSet_coe_iff_degree_induce_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {S : Set V} [Fintype S] :
    G.IsKIndepSet k S ↔ ∀ v : S, (G.induce S).degree v ≤ k := by
  have hdeg : ∀ v : S,
      (G.neighborSet v.val ∩ S).Finite ∧ (G.neighborSet v.val ∩ S).ncard = (G.induce S).degree v :=
    fun v ↦ by
      have hfin : ((G.induce S).neighborSet v).Finite := Set.toFinite _
      rw [← image_neighborSet_induce G S v]
      exact ⟨hfin.image Subtype.val, by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, ncard_neighborSet]⟩
  refine ⟨fun h v ↦ ?_, fun h v hv ↦ ?_⟩
  · exact (hdeg v).2 ▸ h.ncard_neighborSet_inter_le v.property
  · exact ⟨(hdeg ⟨v, hv⟩).1, (hdeg ⟨v, hv⟩).2.symm ▸ h ⟨v, hv⟩⟩

/-- For a finite subset `S`, `S` is `k`-independent iff `G.induce S` has maximum degree at most
`k`. -/
theorem isKIndepSet_coe_iff_maxDegree_induce_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {S : Set V} [Fintype S] :
    G.IsKIndepSet k S ↔ (G.induce S).maxDegree ≤ k := by
  rw [G.isKIndepSet_coe_iff_degree_induce_le]
  exact ⟨fun h ↦ (G.induce S).maxDegree_le_of_forall_degree_le k h,
    fun h v ↦ ((G.induce S).degree_le_maxDegree v).trans h⟩

/-- Finset degree characterization of `k`-independence. -/
theorem isKIndepSet_finset_iff_degree_induce_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {S : Finset V} :
    G.IsKIndepSet k (S : Set V) ↔ ∀ v : S, (G.induce (S : Set V)).degree v ≤ k :=
  (G.isKIndepSet_coe_iff_degree_induce_le (S := (S : Set V))).trans
    ⟨fun h v ↦ h ⟨v.val, v.property⟩, fun h v ↦ h ⟨v.val, v.property⟩⟩

/-- Finset maximum-degree characterization of `k`-independence. -/
theorem isKIndepSet_finset_iff_maxDegree_induce_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {S : Finset V} :
    G.IsKIndepSet k (S : Set V) ↔ (G.induce (S : Set V)).maxDegree ≤ k :=
  G.isKIndepSet_coe_iff_maxDegree_induce_le

/-- For a finite graph `G` and deletion set `X : Finset V`, the remaining vertices `Xᶜ` form a
`k`-independent set iff `G.induce (Xᶜ)` has maximum degree at most `k`. -/
theorem isKIndepSet_iff_induce_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {X : Finset V} :
    G.IsKIndepSet k ((Xᶜ : Finset V) : Set V) ↔
      (G.induce ((Xᶜ : Finset V) : Set V)).maxDegree ≤ k :=
  G.isKIndepSet_finset_iff_maxDegree_induce_le

/-- Inserting an isolated vertex preserves and reflects `k`-independence. -/
theorem isKIndepSet_insert_isIsolated {G : SimpleGraph V} {k : ℕ} {u : V} {S : Set V}
    (hu : G.IsIsolated u) : G.IsKIndepSet k (insert u S) ↔ G.IsKIndepSet k S := by
  refine ⟨fun h ↦ h.anti (Set.subset_insert u S), fun h v hv ↦ ?_⟩
  have hinter : ∀ w : V, G.neighborSet w ∩ insert u S = G.neighborSet w ∩ S := fun w ↦
    Set.ext fun x ↦ ⟨fun ⟨hwx, hx⟩ ↦ ⟨hwx, hx.elim (fun hxu ↦ False.elim (hu w (hxu ▸ hwx.symm)))
      id⟩, fun ⟨hwx, hx⟩ ↦ ⟨hwx, Or.inr hx⟩⟩
  rcases hv with rfl | hvS
  · have h0 : G.neighborSet v ∩ insert v S = ∅ :=
      by rw [hinter, hu.neighborSet_eq_empty, Set.empty_inter]
    rw [h0]
    exact ⟨Set.finite_empty, by simp⟩
  · rw [hinter]
    exact h v hvS

/-- A vertex set in a disjoint sum `G ⊕g H` is `k`-independent iff its left and right preimages
are `k`-independent in `G` and `H` respectively. -/
theorem isKIndepSet_sum_iff {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {S : Set (V ⊕ W)} :
    (G ⊕g H).IsKIndepSet k S ↔
      G.IsKIndepSet k (Sum.inl ⁻¹' S) ∧ H.IsKIndepSet k (Sum.inr ⁻¹' S) := by
  have hinterL : ∀ v : V,
      (G ⊕g H).neighborSet (.inl v) ∩ S = Sum.inl '' (G.neighborSet v ∩ Sum.inl ⁻¹' S) :=
    fun v ↦ by
      rw [neighborSet_sum_inl]
      ext (x | y) <;> simp
  have hinterR : ∀ w : W,
      (G ⊕g H).neighborSet (.inr w) ∩ S = Sum.inr '' (H.neighborSet w ∩ Sum.inr ⁻¹' S) :=
    fun w ↦ by
      rw [neighborSet_sum_inr]
      ext (x | y) <;> simp
  refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩, fun ⟨hG, hH⟩ x hx ↦ ?_⟩
  · have h1 := h (.inl v) hv
    rw [hinterL, Set.finite_image_iff Sum.inl_injective.injOn,
      Set.ncard_image_of_injective _ Sum.inl_injective] at h1
    exact h1
  · have h2 := h (.inr w) hw
    rw [hinterR, Set.finite_image_iff Sum.inr_injective.injOn,
      Set.ncard_image_of_injective _ Sum.inr_injective] at h2
    exact h2
  · cases x with
    | inl v =>
      rw [hinterL, Set.finite_image_iff Sum.inl_injective.injOn,
        Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hG v hx
    | inr w =>
      rw [hinterR, Set.finite_image_iff Sum.inr_injective.injOn,
        Set.ncard_image_of_injective _ Sum.inr_injective]
      exact hH w hx

end KIndepSet

/-! ### 2. $n$-Element $k$-Independent Sets and $k$-Independence Number -/

section KIndepNum

variable {V W : Type*}

/-- An `n`-element `k`-independent set in `G` is a finset of `n` vertices that is `k`-independent in
`G`. -/
@[mk_iff]
structure IsNKIndepSet (G : SimpleGraph V) (k n : ℕ) (s : Finset V) : Prop where
  /-- The underlying vertex finset is `k`-independent in `G`. -/
  isKIndepSet : G.IsKIndepSet k (s : Set V)
  /-- The vertex finset has cardinality `n`. -/
  card_eq : s.card = n

/-- `0`-independence of an `n`-element finset coincides with `SimpleGraph.IsNIndepSet`. -/
lemma isNKIndepSet_zero_iff_isNIndepSet (G : SimpleGraph V) {n : ℕ} {s : Finset V} :
    G.IsNKIndepSet 0 n s ↔ G.IsNIndepSet n s := by
  rw [isNKIndepSet_iff, isNIndepSet_iff, G.isKIndepSet_zero_iff_isIndepSet]

/-- The empty finset is an `n`-element `k`-independent set if and only if `n = 0`. -/
@[simp]
lemma isNKIndepSet_empty (G : SimpleGraph V) {k n : ℕ} : G.IsNKIndepSet k n ∅ ↔ n = 0 := by
  simp [isNKIndepSet_iff, eq_comm]

/-- A singleton finset is an `n`-element `k`-independent set if and only if `n = 1`. -/
@[simp]
lemma isNKIndepSet_singleton (G : SimpleGraph V) {k n : ℕ} (v : V) :
    G.IsNKIndepSet k n {v} ↔ n = 1 := by
  simp [isNKIndepSet_iff, eq_comm]

/-- Monotonicity of `SimpleGraph.IsNKIndepSet` in `k`. -/
lemma IsNKIndepSet.mono_k {G : SimpleGraph V} {k₁ k₂ n : ℕ} {s : Finset V}
    (h : G.IsNKIndepSet k₁ n s) (hk : k₁ ≤ k₂) : G.IsNKIndepSet k₂ n s :=
  ⟨h.isKIndepSet.mono_k hk, h.card_eq⟩

/-- Antitonicity of `SimpleGraph.IsNKIndepSet` under spanning subgraph inclusion `G ≤ H`. -/
lemma IsNKIndepSet.of_le {G H : SimpleGraph V} {k n : ℕ} {s : Finset V}
    (h : H.IsNKIndepSet k n s) (hGH : G ≤ H) : G.IsNKIndepSet k n s :=
  ⟨h.isKIndepSet.of_le hGH, h.card_eq⟩

/-- The natural-valued **$k$-independence number** of a graph `G`, equal to the maximum
cardinality $\alpha_k(G)$ of a `k`-independent set on finite graphs. In general the supremum
is taken in `ℕ` over the cardinalities of finite `k`-independent sets; when they are unbounded
it returns `0` by the natural-number supremum convention. For example, the edgeless graph
on `ℕ` has arbitrarily large finite `k`-independent sets but `kIndepNum` is `0`. -/
@[expose]
noncomputable def kIndepNum (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {n | ∃ s : Finset V, G.IsNKIndepSet k n s}

/-- Definitional unfolding of `SimpleGraph.kIndepNum`. -/
lemma kIndepNum_def (G : SimpleGraph V) (k : ℕ) :
    G.kIndepNum k = sSup {n | ∃ s : Finset V, G.IsNKIndepSet k n s} := rfl

/-- The `0`-independence number coincides with the ordinary independence number `G.indepNum`. -/
theorem kIndepNum_zero_eq_indepNum (G : SimpleGraph V) : G.kIndepNum 0 = G.indepNum := by
  simp only [kIndepNum_def, indepNum, isNKIndepSet_zero_iff_isNIndepSet]

private lemma finite_kIndepNum_bddAbove [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {n | ∃ s : Finset V, G.IsNKIndepSet k n s} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, fun _ ⟨s, h⟩ ↦ h.card_eq ▸ s.card_le_univ⟩

/-- In a finite graph, every `k`-independent finset has cardinality at most `G.kIndepNum k`. -/
theorem IsKIndepSet.card_le_kIndepNum [Finite V] {G : SimpleGraph V} {k : ℕ} {s : Finset V}
    (hs : G.IsKIndepSet k (s : Set V)) : s.card ≤ G.kIndepNum k :=
  le_csSup (G.finite_kIndepNum_bddAbove k) ⟨s, hs, rfl⟩

/-- Every graph admits a finset witnessing the natural-valued `G.kIndepNum k`.
When the attainable cardinalities are bounded this is a maximum-cardinality witness;
in the unbounded case the witness is the empty finset, not a maximum `k`-independent set. -/
theorem exists_isNKIndepSet_kIndepNum (G : SimpleGraph V) (k : ℕ) :
    ∃ s : Finset V, G.IsNKIndepSet k (G.kIndepNum k) s := by
  by_cases h : BddAbove {n | ∃ s : Finset V, G.IsNKIndepSet k n s}
  · exact Nat.sSup_mem (s := {n | ∃ s : Finset V, G.IsNKIndepSet k n s})
      ⟨0, ∅, (G.isNKIndepSet_empty).mpr rfl⟩ h
  · rw [kIndepNum_def, Nat.sSup_of_not_bddAbove h]
    exact ⟨∅, by simp⟩

/-- The `k`-independence number of a finite graph is at most `Nat.card V`. -/
theorem kIndepNum_le_natCard [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.kIndepNum k ≤ Nat.card V := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  exact csSup_le' fun _ ⟨s, h⟩ ↦ h.card_eq ▸ s.card_le_univ

/-- The `k`-independence number of a finite graph is at most `Fintype.card V`. -/
theorem kIndepNum_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kIndepNum k ≤ Fintype.card V :=
  Nat.card_eq_fintype_card (α := V) ▸ G.kIndepNum_le_natCard k

/-- An empty vertex type has `k`-independence number `0`. -/
@[simp]
theorem kIndepNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) : G.kIndepNum k = 0 :=
  Nat.le_zero.mp <| csSup_le' fun _ ⟨s, h⟩ ↦ by simp [s.eq_empty_of_isEmpty, ← h.card_eq]

/-- Monotonicity of `G.kIndepNum k` in `k` for finite graphs. -/
theorem kIndepNum_mono [Finite V] (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.kIndepNum k₁ ≤ G.kIndepNum k₂ := by
  obtain ⟨s, hs⟩ := G.exists_isNKIndepSet_kIndepNum k₁
  exact hs.card_eq ▸ (hs.isKIndepSet.mono_k hk).card_le_kIndepNum

/-- Antitonicity of `G.kIndepNum k` in `G` for finite graphs. -/
theorem kIndepNum_anti [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H) (k : ℕ) :
    H.kIndepNum k ≤ G.kIndepNum k := by
  obtain ⟨s, hs⟩ := H.exists_isNKIndepSet_kIndepNum k
  exact hs.card_eq ▸ (hs.isKIndepSet.of_le hGH).card_le_kIndepNum

/-- Graph isomorphisms preserve the `k`-independence number. -/
theorem Iso.kIndepNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.kIndepNum k = H.kIndepNum k := by
  rw [kIndepNum_def, kIndepNum_def]
  congr 1
  ext n
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨s.map e.toEquiv.toEmbedding, ?_, by rw [Finset.card_map, hs.card_eq]⟩,
    fun ⟨t, ht⟩ ↦ ⟨t.map e.symm.toEquiv.toEmbedding, ?_, by rw [Finset.card_map, ht.card_eq]⟩⟩
  · rw [Finset.coe_map]
    exact e.isKIndepSet_image_iff.mpr hs.isKIndepSet
  · rw [Finset.coe_map]
    exact e.symm.isKIndepSet_image_iff.mpr ht.isKIndepSet

/-- If `G.maxDegree ≤ k`, then all of `V` is `k`-independent and
`G.kIndepNum k = Fintype.card V`. -/
theorem kIndepNum_eq_card_of_maxDegree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (h : G.maxDegree ≤ k) : G.kIndepNum k = Fintype.card V := by
  refine le_antisymm (G.kIndepNum_le_card k) ?_
  have huniv : G.IsKIndepSet k ((Finset.univ : Finset V) : Set V) := fun v _ ↦ by
    refine ⟨Set.toFinite _, ?_⟩
    rw [Finset.coe_univ, Set.inter_univ, ncard_neighborSet]
    exact (G.degree_le_maxDegree v).trans h
  simpa using huniv.card_le_kIndepNum

/-- The `k`-independence number of the edgeless graph `⊥` is `Fintype.card V`. -/
@[simp]
theorem kIndepNum_bot [Fintype V] (k : ℕ) : (⊥ : SimpleGraph V).kIndepNum k = Fintype.card V :=
  kIndepNum_eq_card_of_maxDegree_le (by simp)

/-- In the complete graph on a finite vertex set `V`, `k`-independent sets are precisely vertex
subsets of cardinality at most `k + 1`, so
`(⊤ : SimpleGraph V).kIndepNum k = min (Nat.card V) (k + 1)`. -/
theorem kIndepNum_top [Finite V] (k : ℕ) :
    (⊤ : SimpleGraph V).kIndepNum k = min (Nat.card V) (k + 1) := by
  classical
  cases nonempty_fintype V
  -- Step 1: Characterize `k`-independent finsets in `⊤` by `s.card ≤ k + 1`.
  have hiff : ∀ s : Finset V, (⊤ : SimpleGraph V).IsKIndepSet k (s : Set V) ↔ s.card ≤ k + 1 := by
    intro s
    have hinter : ∀ v ∈ s, ((⊤ : SimpleGraph V).neighborSet v ∩ (s : Set V)) =
        ((s.erase v : Finset V) : Set V) := fun v _ ↦ by
      ext w
      simp [eq_comm, and_comm]
    refine ⟨fun hs ↦ ?_, fun hcard v hv ↦ ?_⟩
    · rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp
      · have hle := hs.ncard_neighborSet_inter_le hv
        rw [hinter v hv, Set.ncard_coe_finset, Finset.card_erase_of_mem hv] at hle
        omega
    · rw [hinter v hv, Set.ncard_coe_finset, Finset.card_erase_of_mem hv]
      exact ⟨Set.toFinite _, by omega⟩
  -- Step 2: Establish both inequalities against `min (Fintype.card V) (k + 1)`.
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (⊤ : SimpleGraph V).exists_isNKIndepSet_kIndepNum k
    rw [← hs.card_eq]
    exact le_min s.card_le_univ ((hiff s).mp hs.isKIndepSet)
  · obtain ⟨s, -, hs_card⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset V)) (by simp : min (Fintype.card V) (k + 1) ≤ Finset.univ.card)
    rw [← hs_card]
    exact ((hiff s).mpr (hs_card ▸ min_le_right _ _)).card_le_kIndepNum

/-- Additivity of the `k`-independence number under disjoint union of finite graphs. -/
theorem kIndepNum_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    (G ⊕g H).kIndepNum k = G.kIndepNum k + H.kIndepNum k := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype W
  refine le_antisymm ?_ ?_
  · -- Step 1: Split an extremal `k`-independent finset `u` across `V` and `W`.
    obtain ⟨u, hu⟩ := (G ⊕g H).exists_isNKIndepSet_kIndepNum k
    let s : Finset V := u.preimage Sum.inl Sum.inl_injective.injOn
    let t : Finset W := u.preimage Sum.inr Sum.inr_injective.injOn
    have hu_disj : s.disjSum t = u := by ext (x | y) <;> simp [s, t]
    have hsplit := isKIndepSet_sum_iff.mp hu.isKIndepSet
    have hs_coe : (s : Set V) = Sum.inl ⁻¹' (u : Set (V ⊕ W)) := Finset.coe_preimage _ _
    have ht_coe : (t : Set W) = Sum.inr ⁻¹' (u : Set (V ⊕ W)) := Finset.coe_preimage _ _
    have hs : G.IsKIndepSet k (s : Set V) := hs_coe ▸ hsplit.1
    have ht : H.IsKIndepSet k (t : Set W) := ht_coe ▸ hsplit.2
    calc (G ⊕g H).kIndepNum k = u.card := hu.card_eq.symm
      _ = s.card + t.card := by rw [← hu_disj, Finset.card_disjSum]
      _ ≤ G.kIndepNum k + H.kIndepNum k := add_le_add hs.card_le_kIndepNum ht.card_le_kIndepNum
  · -- Step 2: Combine extremal `k`-independent finsets via `Finset.disjSum`.
    obtain ⟨s, hs⟩ := G.exists_isNKIndepSet_kIndepNum k
    obtain ⟨t, ht⟩ := H.exists_isNKIndepSet_kIndepNum k
    have hst : (G ⊕g H).IsKIndepSet k ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isKIndepSet_sum_iff]
      have hL : Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) := by
        ext v; simp
      have hR : Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) := by
        ext w; simp
      rw [hL, hR]
      exact ⟨hs.isKIndepSet, ht.isKIndepSet⟩
    simpa [hs.card_eq, ht.card_eq] using hst.card_le_kIndepNum

private noncomputable def isoInduceNotIsIsolatedSumBot (G : SimpleGraph V) :
    G ≃g G.induce {v : V | ¬ G.IsIsolated v} ⊕g (⊥ : SimpleGraph {v : V // G.IsIsolated v}) := by
  classical
  refine
    { toEquiv :=
        { toFun := fun v ↦ if hv : G.IsIsolated v then .inr ⟨v, hv⟩ else .inl ⟨v, hv⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun v ↦ by by_cases hv : G.IsIsolated v <;> simp [hv]
          right_inv := by
            rintro (⟨v, hv⟩ | ⟨v, hv⟩)
            · have hnot : ¬ G.IsIsolated v := hv
              simp [hnot]
            · simp [hv] }
      map_rel_iff' := fun {x y} ↦ ?_ }
  dsimp only [Equiv.coe_fn_mk]
  by_cases hx : G.IsIsolated x <;> by_cases hy : G.IsIsolated y
  · simp only [hx, hy, ↓reduceDIte, sum_adj_inr, bot_adj, false_iff]
    exact fun h ↦ hx y h
  · simp only [hx, hy, ↓reduceDIte, sum_adj]
    exact ⟨False.elim, fun h ↦ hx y h⟩
  · simp only [hx, hy, ↓reduceDIte, sum_adj]
    exact ⟨False.elim, fun h ↦ hy x h.symm⟩
  · simp only [hx, hy, ↓reduceDIte, sum_adj_inl, induce_adj]

/-- Isolated vertices contribute additively to `G.kIndepNum k` for every `k`. -/
theorem kIndepNum_eq_kIndepNum_induce_not_isIsolated_add [Fintype V] (G : SimpleGraph V)
    [DecidablePred G.IsIsolated] (k : ℕ) :
    G.kIndepNum k =
      (G.induce {v : V | ¬ G.IsIsolated v}).kIndepNum k +
        (Finset.univ.filter G.IsIsolated).card := by
  rw [← Fintype.card_subtype]
  classical
  rw [G.isoInduceNotIsIsolatedSumBot.kIndepNum_eq k, kIndepNum_sum, kIndepNum_bot]

end KIndepNum

/-! ### 3. Minimax Deletion / $k$-Independence Bridge -/

section MinimaxBridge

variable {V : Type*}

/-- The deletion-degree minimax set is nonempty and attains its infimum for every finite graph. -/
theorem exists_min_max_maxDegree_induce_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    {m : ℕ | ∃ X : Finset V,
        m = max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card}.Nonempty ∧
      ∃ X : Finset V,
        max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card =
          sInf {m : ℕ | ∃ X : Finset V,
            m = max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card} := by
  have hne : {m : ℕ | ∃ X : Finset V,
      m = max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card}.Nonempty :=
    ⟨_, ∅, rfl⟩
  obtain ⟨X, hX⟩ := Nat.sInf_mem hne
  exact ⟨hne, X, hX.symm⟩

/-- The $k$-independence minimax set is nonempty and attains its infimum for every finite graph. -/
theorem exists_min_max_kIndepNum (G : SimpleGraph V) [Fintype V] :
    {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card V - G.kIndepNum k)}.Nonempty ∧
      ∃ k : ℕ, max k (Fintype.card V - G.kIndepNum k) =
        sInf {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card V - G.kIndepNum k)} := by
  have hne : {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card V - G.kIndepNum k)}.Nonempty :=
    ⟨_, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.sInf_mem hne
  exact ⟨hne, k, hk.symm⟩

/-- **Deletion / $k$-independence minimax identity.** For every finite simple graph `G`,
$$\min_{X \subseteq V} \max\{\Delta(G[X^c]), |X|\} =
  \min_{k \in \mathbb{N}} \max\{k, |V| - \alpha_k(G)\}.$$
This is Claim 3 in the proof of Theorem 2.1 of Bujtás, Dokyeesun and Klavžar (2023),
not the clique-transversal game threshold characterization (which has additional hypotheses). -/
theorem min_max_maxDegree_induce_compl_eq_kIndepNum [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sInf {m : ℕ | ∃ X : Finset V,
        m = max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card} =
      sInf {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card V - G.kIndepNum k)} := by
  -- Step 1: Choose optimal witnesses `X'` and `k'` attaining the two infima.
  obtain ⟨-, X', hX'⟩ := G.exists_min_max_maxDegree_induce_compl
  obtain ⟨-, k', hk'⟩ := G.exists_min_max_kIndepNum
  refine le_antisymm ?_ ?_
  · -- Step 2: Take an extremal `k'`-independent finset `Y` and delete `Yᶜ`.
    obtain ⟨Y, hY⟩ := G.exists_isNKIndepSet_kIndepNum k'
    have hdeg : (G.induce (((Yᶜ : Finset V)ᶜ : Finset V) : Set V)).maxDegree ≤ k' := by
      rw [compl_compl]
      exact (G.isKIndepSet_finset_iff_maxDegree_induce_le).mp hY.isKIndepSet
    have hcard : Yᶜ.card = Fintype.card V - G.kIndepNum k' := by
      rw [Finset.card_compl, hY.card_eq]
    have hle : sInf {m : ℕ | ∃ X : Finset V,
        m = max ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree) X.card} ≤
        max ((G.induce (((Yᶜ : Finset V)ᶜ : Finset V) : Set V)).maxDegree) Yᶜ.card :=
      Nat.sInf_le ⟨Yᶜ, rfl⟩
    exact hle.trans (hk' ▸ hcard ▸ max_le_max hdeg le_rfl)
  · -- Step 3: Take `k₀ = Δ(G[X'ᶜ])` so `X'ᶜ` is `k₀`-independent of size `|V| - |X'|`.
    let k₀ : ℕ := (G.induce ((X'ᶜ : Finset V) : Set V)).maxDegree
    have hk₀_indep : G.IsKIndepSet k₀ ((X'ᶜ : Finset V) : Set V) :=
      G.isKIndepSet_iff_induce_compl.mpr le_rfl
    have hXc_le : Fintype.card V - X'.card ≤ G.kIndepNum k₀ := by
      simpa only [Finset.card_compl] using hk₀_indep.card_le_kIndepNum
    have hsub_le : Fintype.card V - G.kIndepNum k₀ ≤ X'.card := by
      have hX_le : X'.card ≤ Fintype.card V := X'.card_le_univ
      omega
    have hle : sInf {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card V - G.kIndepNum k)} ≤
        max k₀ (Fintype.card V - G.kIndepNum k₀) :=
      Nat.sInf_le ⟨k₀, rfl⟩
    exact hle.trans (hX' ▸ max_le_max le_rfl hsub_le)

end MinimaxBridge

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

private lemma isKIndepSet_pathThree_pair :
    (pathGraph 3).IsKIndepSet 0 ({0, 2} : Set (Fin 3)) := by
  rw [isKIndepSet_zero_iff_isIndepSet]
  intro u hu v hv _ hadj
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp [pathGraph_adj] at hadj

private lemma not_isKIndepSet_pathThree_univ_one :
    ¬ (pathGraph 3).IsKIndepSet 1 (Set.univ : Set (Fin 3)) := by
  intro h
  have h1 := h.ncard_neighborSet_inter_le (v := (1 : Fin 3)) (Set.mem_univ 1)
  have heq : (pathGraph 3).neighborSet 1 ∩ Set.univ = ({0, 2} : Set (Fin 3)) := by
    ext u; fin_cases u <;> simp [pathGraph_adj]
  rw [heq, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)] at h1
  omega

/-- In `⊤ : SimpleGraph (Fin 3)`, `{0, 1}` is `1`-independent yet not `0`-independent. -/
theorem isKIndepSet_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).IsKIndepSet 1 ({0, 1} : Set (Fin 3)) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsKIndepSet 0 ({0, 1} : Set (Fin 3)) := by
  refine ⟨?_, ?_⟩
  · have hcoe : ({0, 1} : Set (Fin 3)) = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by simp
    rw [hcoe, (⊤ : SimpleGraph (Fin 3)).isKIndepSet_finset_iff_degree_induce_le]
    intro v
    fin_cases v <;> decide
  · rw [isKIndepSet_zero_iff_isIndepSet]
    intro hind
    exact hind (Set.mem_insert 0 _) (Set.mem_insert_of_mem 0 rfl) (by decide) (by decide)

/-- Exact `k`-independence numbers on `K_3` (`⊤ : SimpleGraph (Fin 3)`): `1, 2, 3` for
`k = 0, 1, 2`. -/
theorem kIndepNum_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).kIndepNum 0 = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).kIndepNum 1 = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).kIndepNum 2 = 3 := by
  simp [kIndepNum_top]

/-- In `pathGraph 3`, `{0, 2}` is `0`-independent, while `Set.univ` is `2`-independent yet not
`1`-independent. -/
theorem isKIndepSet_pathGraph_three_witness :
    (pathGraph 3).IsKIndepSet 0 ({0, 2} : Set (Fin 3)) ∧
      ¬ (pathGraph 3).IsKIndepSet 1 (Set.univ : Set (Fin 3)) ∧
      (pathGraph 3).IsKIndepSet 2 (Set.univ : Set (Fin 3)) := by
  refine ⟨isKIndepSet_pathThree_pair, not_isKIndepSet_pathThree_univ_one, ?_⟩
  have huniv : (Set.univ : Set (Fin 3)) = ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by simp
  rw [huniv, (pathGraph 3).isKIndepSet_finset_iff_degree_induce_le]
  intro v
  fin_cases v <;> decide

/-- Exact `k`-independence numbers on `P_3` (`pathGraph 3`): `2, 2, 3` for `k = 0, 1, 2`. -/
theorem kIndepNum_pathGraph_three_witness :
    (pathGraph 3).kIndepNum 0 = 2 ∧
      (pathGraph 3).kIndepNum 1 = 2 ∧
      (pathGraph 3).kIndepNum 2 = 3 := by
  -- Step 1: Bound `α₁(P₃) ≤ 2` by ruling out `Finset.univ`, and `α₀(P₃) ≥ 2` via `{0, 2}`.
  have hk2_le : (pathGraph 3).kIndepNum 1 ≤ 2 := by
    obtain ⟨s, hs⟩ := (pathGraph 3).exists_isNKIndepSet_kIndepNum 1
    by_contra hlt
    push Not at hlt
    have hcard3 : s.card = 3 := le_antisymm s.card_le_univ (by have := hs.card_eq; omega)
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard3)
    have hbad := hs.isKIndepSet
    rw [huniv, Finset.coe_univ] at hbad
    exact not_isKIndepSet_pathThree_univ_one hbad
  have hk0_ge : 2 ≤ (pathGraph 3).kIndepNum 0 := by
    have hset : (pathGraph 3).IsKIndepSet 0 (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
      simpa using isKIndepSet_pathThree_pair
    simpa using hset.card_le_kIndepNum
  -- Step 2: Deduce `α₀(P₃) = α₁(P₃) = 2` by monotonicity, and `α₂(P₃) = 3` from `Δ(P₃) ≤ 2`.
  have hk0_le : (pathGraph 3).kIndepNum 0 ≤ 2 :=
    ((pathGraph 3).kIndepNum_mono (Nat.zero_le 1)).trans hk2_le
  have hk1_ge : 2 ≤ (pathGraph 3).kIndepNum 1 :=
    hk0_ge.trans ((pathGraph 3).kIndepNum_mono (Nat.zero_le 1))
  have hk2_eq : (pathGraph 3).kIndepNum 2 = 3 := by
    have hmax : (pathGraph 3).maxDegree ≤ 2 :=
      (pathGraph 3).maxDegree_le_of_forall_degree_le 2 fun v ↦ by fin_cases v <;> decide
    simpa using kIndepNum_eq_card_of_maxDegree_le hmax
  exact ⟨le_antisymm hk0_le hk0_ge, le_antisymm hk2_le hk1_ge, hk2_eq⟩

private lemma min_max_kIndepNum_eq_one_of_values {G : SimpleGraph (Fin 3)}
    (h0 : G.kIndepNum 0 ≤ 2) (h1 : G.kIndepNum 1 = 2) :
    sInf {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card (Fin 3) - G.kIndepNum k)} = 1 := by
  refine le_antisymm ?_ ?_
  · have hle : sInf {m : ℕ | ∃ k : ℕ, m = max k (Fintype.card (Fin 3) - G.kIndepNum k)} ≤
        max 1 (Fintype.card (Fin 3) - G.kIndepNum 1) :=
      Nat.sInf_le ⟨1, rfl⟩
    simpa [h1] using hle
  · refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro m ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Fintype.card_fin]
      omega
    · exact hk.trans_le (le_max_left _ _)

/-- Minimax deletion/k-independence witness on `K_3` (`⊤ : SimpleGraph (Fin 3)`): both sides
equal `1`. -/
theorem min_max_top_fin_three :
    sInf {m : ℕ | ∃ X : Finset (Fin 3),
        m = max (((⊤ : SimpleGraph (Fin 3)).induce ((Xᶜ : Finset (Fin 3)) : Set (Fin 3))).maxDegree)
          X.card} = 1 ∧
      sInf {m : ℕ | ∃ k : ℕ,
        m = max k (Fintype.card (Fin 3) - (⊤ : SimpleGraph (Fin 3)).kIndepNum k)} = 1 := by
  have hk : sInf {m : ℕ | ∃ k : ℕ,
      m = max k (Fintype.card (Fin 3) - (⊤ : SimpleGraph (Fin 3)).kIndepNum k)} = 1 :=
    min_max_kIndepNum_eq_one_of_values
      (le_of_eq kIndepNum_top_fin_three_witness.1 |>.trans (by decide))
      kIndepNum_top_fin_three_witness.2.1
  exact ⟨(min_max_maxDegree_induce_compl_eq_kIndepNum (⊤ : SimpleGraph (Fin 3))).trans hk, hk⟩

/-- Minimax deletion/k-independence witness on `P_3` (`pathGraph 3`): both sides equal `1`. -/
theorem min_max_pathGraph_three :
    sInf {m : ℕ | ∃ X : Finset (Fin 3),
        m = max (((pathGraph 3).induce ((Xᶜ : Finset (Fin 3)) : Set (Fin 3))).maxDegree)
          X.card} = 1 ∧
      sInf {m : ℕ | ∃ k : ℕ,
        m = max k (Fintype.card (Fin 3) - (pathGraph 3).kIndepNum k)} = 1 := by
  have hk : sInf {m : ℕ | ∃ k : ℕ,
      m = max k (Fintype.card (Fin 3) - (pathGraph 3).kIndepNum k)} = 1 :=
    min_max_kIndepNum_eq_one_of_values
      (le_of_eq kIndepNum_pathGraph_three_witness.1)
      kIndepNum_pathGraph_three_witness.2.1
  exact ⟨(min_max_maxDegree_induce_compl_eq_kIndepNum (pathGraph 3)).trans hk, hk⟩

end Witnesses

end SimpleGraph
