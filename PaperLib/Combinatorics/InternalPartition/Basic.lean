module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Density

import Mathlib.Algebra.BigOperators.Fin

/-!
# Cohesive Sets, Internal Partitions, Minimum Bisections, and DeVos's Problem

This module develops the foundational theory of cohesive vertex sets, internal (friendly)
partitions, minimum bisections, tight degeneracy edge bounds, and DeVos's open problem on
internal partitions of regular graphs on arbitrary simple graphs (`SimpleGraph V`).

## Main declarations

- `SimpleGraph.IsCohesive`, `SimpleGraph.isCohesive_iff_card_neighborFinset_inter`,
  `SimpleGraph.isCohesive_iff_induce_minDegree`, `SimpleGraph.IsCohesive.card_ge`,
  `SimpleGraph.Iso.isCohesive_iff`, `SimpleGraph.isSubgraphDegenerate_iff_not_exists_isCohesive`
- `SimpleGraph.IsDegeneracyOrdering.card_edgeFinset_add_choose_le`,
  `SimpleGraph.IsDegenerate.card_edgeFinset_add_choose_le`,
  `SimpleGraph.IsSubgraphDegenerate.card_edgeFinset_add_choose_le`
- `SimpleGraph.IsInternalPartition`, `SimpleGraph.HasInternalPartition`,
  `SimpleGraph.isInternalPartition_iff_card_neighborFinset_inter`,
  `SimpleGraph.Iso.isInternalPartition_iff`, `SimpleGraph.Iso.hasInternalPartition_iff`,
  `SimpleGraph.IsRegularOfDegree.isInternalPartition_iff_isCohesive`
- `SimpleGraph.exists_isInternalPartition_of_disjoint_isCohesive`,
  `SimpleGraph.hasInternalPartition_of_disjoint_isCohesive`
- `SimpleGraph.IsBisection`, `SimpleGraph.isBisection_iff_abs_sub_le_one`,
  `SimpleGraph.exists_isBisection`, `SimpleGraph.IsMinBisection`,
  `SimpleGraph.exists_isMinBisection`, `SimpleGraph.Iso.isMinBisection_iff`
- `SimpleGraph.DeVosInternalPartitionAt`, `SimpleGraph.DeVosInternalPartitionProblem`,
  `SimpleGraph.deVosInternalPartitionAt_iff_fintype`
- `SimpleGraph.isCohesive_three_completeGraph_fin_four`,
  `SimpleGraph.not_hasInternalPartition_completeGraph_fin_four`,
  `SimpleGraph.hasInternalPartition_cycleGraph_four`,
  `SimpleGraph.not_exists_isCohesive_two_pathGraph_four`,
  `SimpleGraph.isMinBisection_cycleGraph_four`,
  `SimpleGraph.not_isMinBisection_cycleGraph_four`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### Cohesive Sets -/

section Cohesive

variable {V W : Type*}

private lemma ncard_neighborSet_inter_eq_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (S : Finset V) :
    (G.neighborSet v ∩ (S : Set V)).ncard = #(G.neighborFinset v ∩ S) := by
  rw [← Set.ncard_coe_finset, Finset.coe_inter, coe_neighborFinset]

private lemma ncard_neighborSet_inter_eq_induce_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : (S : Set V)) :
    (G.neighborSet v.val ∩ (S : Set V)).ncard = (G.induce (S : Set V)).degree v := by
  rw [← ncard_neighborSet]
  have himg : Subtype.val '' (G.induce (S : Set V)).neighborSet v =
      G.neighborSet v.val ∩ (S : Set V) := by
    ext w
    exact ⟨fun ⟨⟨_, hw⟩, hadj, rfl⟩ ↦ ⟨hadj, hw⟩, fun ⟨hadj, hw⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma ncard_neighborSet_inter_map {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (S : Finset V) :
    (H.neighborSet (e v) ∩ (S.map e.toEquiv.toEmbedding : Set W)).ncard =
      (G.neighborSet v ∩ (S : Set V)).ncard := by
  have himg : e '' (G.neighborSet v ∩ (S : Set V)) =
      H.neighborSet (e v) ∩ (S.map e.toEquiv.toEmbedding : Set W) := by
    ext w
    constructor
    · rintro ⟨u, ⟨hadj, hu⟩, rfl⟩
      exact ⟨e.map_adj_iff.mpr hadj, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u, hu, rfl⟩)⟩
    · rintro ⟨hadj, hw⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
      exact ⟨u, ⟨e.map_adj_iff.mp hadj, hu⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- A finite subset `S` of vertices of `G` is *`k`-cohesive* if `S` is nonempty and every vertex
`v ∈ S` has at least `k` neighbors inside `S`. -/
def IsCohesive (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ v ∈ S, k ≤ (G.neighborSet v ∩ (S : Set V)).ncard

/-- Definitional expansion of `SimpleGraph.IsCohesive`. -/
theorem isCohesive_def (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    G.IsCohesive k S = (S.Nonempty ∧ ∀ v ∈ S, k ≤ (G.neighborSet v ∩ (S : Set V)).ncard) := rfl

/-- Logical characterization of `SimpleGraph.IsCohesive`. -/
@[simp, grind =]
theorem isCohesive_iff {G : SimpleGraph V} {k : ℕ} {S : Finset V} :
    G.IsCohesive k S ↔ S.Nonempty ∧ ∀ v ∈ S, k ≤ (G.neighborSet v ∩ (S : Set V)).ncard :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsCohesive` using `Finset` cardinalities of intersections with
`SimpleGraph.neighborFinset`. -/
theorem isCohesive_iff_card_neighborFinset_inter [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {S : Finset V} :
    G.IsCohesive k S ↔ S.Nonempty ∧ ∀ v ∈ S, k ≤ #(G.neighborFinset v ∩ S) := by
  simp only [isCohesive_iff, ncard_neighborSet_inter_eq_card]

/-- Characterization of `SimpleGraph.IsCohesive` via the minimum degree of the induced subgraph
`G.induce (S : Set V)`. -/
theorem isCohesive_iff_induce_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {S : Finset V} :
    G.IsCohesive k S ↔ S.Nonempty ∧ k ≤ (G.induce (S : Set V)).minDegree := by
  rw [isCohesive_iff]
  refine and_congr_right fun hS ↦ ?_
  have : Nonempty (S : Set V) := hS.coe_sort
  constructor
  · intro hdeg
    obtain ⟨v, hv⟩ := (G.induce (S : Set V)).exists_minimal_degree_vertex
    rw [hv, ← ncard_neighborSet_inter_eq_induce_degree G S v]
    exact hdeg v.val v.property
  · intro hmin v hv
    rw [ncard_neighborSet_inter_eq_induce_degree G S ⟨v, hv⟩]
    exact hmin.trans ((G.induce (S : Set V)).minDegree_le_degree ⟨v, hv⟩)

/-- Every `k`-cohesive set is nonempty. -/
theorem IsCohesive.nonempty {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (h : G.IsCohesive k S) : S.Nonempty :=
  h.1

/-- Cohesiveness is antitone in the minimum-degree threshold `k`. -/
theorem IsCohesive.mono {G : SimpleGraph V} {k k' : ℕ} {S : Finset V}
    (h : G.IsCohesive k S) (hle : k' ≤ k) : G.IsCohesive k' S :=
  ⟨h.1, fun v hv ↦ hle.trans (h.2 v hv)⟩

/-- Cohesiveness is monotone under passing to a supergraph on the same vertex type. -/
theorem IsCohesive.mono_graph {G H : SimpleGraph V} {k : ℕ} {S : Finset V}
    (h : G.IsCohesive k S) (hGH : G ≤ H) : H.IsCohesive k S := by
  refine ⟨h.1, fun v hv ↦ (h.2 v hv).trans ?_⟩
  exact Set.ncard_le_ncard (fun w ⟨hadj, hw⟩ ↦ ⟨hGH hadj, hw⟩)
    (S.finite_toSet.subset Set.inter_subset_right)

/-- Every `k`-cohesive set has cardinality at least `k + 1`. -/
theorem IsCohesive.card_ge {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (h : G.IsCohesive k S) : k + 1 ≤ #S := by
  obtain ⟨v, hv⟩ := h.1
  have hfin : (G.neighborSet v ∩ (S : Set V)).Finite :=
    S.finite_toSet.subset Set.inter_subset_right
  have hv_notMem : v ∉ G.neighborSet v ∩ (S : Set V) :=
    fun hmem ↦ G.loopless.irrefl v hmem.1
  have hsub : insert v (G.neighborSet v ∩ (S : Set V)) ⊆ (S : Set V) := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    · exact hv
    · exact hw'.2
  calc k + 1
      ≤ (G.neighborSet v ∩ (S : Set V)).ncard + 1 := Nat.add_le_add_right (h.2 v hv) 1
    _ = (insert v (G.neighborSet v ∩ (S : Set V))).ncard :=
        (Set.ncard_insert_of_notMem hv_notMem hfin).symm
    _ ≤ (S : Set V).ncard := Set.ncard_le_ncard hsub S.finite_toSet
    _ = #S := Set.ncard_coe_finset S

/-- Graph isomorphisms preserve `SimpleGraph.IsCohesive`. -/
theorem Iso.isCohesive_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} {S : Finset V} :
    H.IsCohesive k (S.map e.toEquiv.toEmbedding) ↔ G.IsCohesive k S := by
  simp only [SimpleGraph.isCohesive_iff, Finset.map_nonempty]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h v hv
    have := h (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
    rwa [ncard_neighborSet_inter_map e v S] at this
  · intro h w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    rw [ncard_neighborSet_inter_map e v S]
    exact h v hv

/-- A graph `G` is `d`-subgraph-degenerate if and only if it contains no `(d + 1)`-cohesive
vertex set. -/
theorem isSubgraphDegenerate_iff_not_exists_isCohesive {G : SimpleGraph V} {d : ℕ} :
    G.IsSubgraphDegenerate d ↔ ¬ ∃ S : Finset V, G.IsCohesive (d + 1) S := by
  rw [isSubgraphDegenerate_iff]
  have hset : ∀ (v : V) (S : Set V), {w ∈ S | G.Adj v w} = G.neighborSet v ∩ S := fun v S ↦ by
    ext w; exact and_comm
  simp only [isCohesive_iff, not_exists, not_and, not_forall, not_le, Nat.lt_succ_iff]
  constructor
  · intro h S hS
    obtain ⟨v, hv, hdeg⟩ := h (S : Set V) S.finite_toSet hS
    rw [hset v (S : Set V)] at hdeg
    exact ⟨v, hv, hdeg⟩
  · intro h S hSfin hSne
    classical
    obtain ⟨v, hv, hdeg⟩ := h hSfin.toFinset (by simpa using hSne)
    refine ⟨v, hSfin.mem_toFinset.mp hv, ?_⟩
    rw [hset v S]
    simpa using hdeg

end Cohesive

/-! ### Tight Degeneracy Edge Bound -/

section DegeneracyEdgeBound

variable {V : Type*}

private lemma sum_range_id_eq_choose_two (d : ℕ) :
    ∑ k ∈ Finset.range d, k = d.choose 2 := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_add_choose_two_succ (d : ℕ) :
    d.choose 2 + (d + 1).choose 2 = d * d := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ m 1, Nat.choose_succ_succ (m + 1) 1,
      Nat.choose_one_right, Nat.choose_one_right]
    calc m + m.choose 2 + (m + 1 + (m + 1).choose 2)
        = (m.choose 2 + (m + 1).choose 2) + (2 * m + 1) := by ring
      _ = m * m + (2 * m + 1) := by rw [ih]
      _ = (m + 1) * (m + 1) := by ring

private lemma sum_range_min_add_choose {d n : ℕ} (hd : d ≤ n) :
    (∑ k ∈ Finset.range n, min k d) + (d + 1).choose 2 = d * n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction m with
  | zero =>
    rw [Nat.add_zero]
    have hfirst : ∑ k ∈ Finset.range d, min k d = d.choose 2 := by
      rw [← sum_range_id_eq_choose_two d]
      exact Finset.sum_congr rfl fun k hk ↦ min_eq_left (Nat.le_of_lt (Finset.mem_range.mp hk))
    rw [hfirst, choose_two_add_choose_two_succ]
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, min_eq_right (Nat.le_add_right d m)]
    calc (∑ k ∈ Finset.range (d + m), min k d) + d + (d + 1).choose 2
        = ((∑ k ∈ Finset.range (d + m), min k d) + (d + 1).choose 2) + d := by ring
      _ = d * (d + m) + d := by rw [ih]
      _ = d * (d + m + 1) := by ring

/-- Tight edge bound from a `d`-degeneracy ordering on a graph with at least `d` vertices:
`#G.edgeFinset + (d + 1).choose 2 ≤ d * Fintype.card V`. -/
theorem IsDegeneracyOrdering.card_edgeFinset_add_choose_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d n : ℕ} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d ord) (hd : d ≤ Fintype.card V) :
    #G.edgeFinset + (d + 1).choose 2 ≤ d * Fintype.card V := by
  classical
  have hcard : n = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr ord
  rw [G.card_edgeFinset_eq_sum_card_earlierNeighborFinset ord]
  have hord := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp h
  have hsum : ∑ i : Fin n, #(G.earlierNeighborFinset ord i) ≤ ∑ k ∈ Finset.range n, min k d := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ min k d) n]
    exact Finset.sum_le_sum fun i _ ↦ le_min (G.card_earlierNeighborFinset_le ord i) (hord i)
  have hdn : d ≤ n := hcard.symm ▸ hd
  calc (∑ i : Fin n, #(G.earlierNeighborFinset ord i)) + (d + 1).choose 2
      ≤ (∑ k ∈ Finset.range n, min k d) + (d + 1).choose 2 := Nat.add_le_add_right hsum _
    _ = d * n := sum_range_min_add_choose hdn
    _ = d * Fintype.card V := by rw [hcard]

/-- Tight edge bound for a `d`-degenerate graph with at least `d` vertices:
`#G.edgeFinset + (d + 1).choose 2 ≤ d * Fintype.card V`. -/
theorem IsDegenerate.card_edgeFinset_add_choose_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (h : G.IsDegenerate d) (hd : d ≤ Fintype.card V) :
    #G.edgeFinset + (d + 1).choose 2 ≤ d * Fintype.card V :=
  let ⟨_, hord⟩ := h; hord.card_edgeFinset_add_choose_le hd

/-- Tight edge bound for a `d`-subgraph-degenerate finite graph with at least `d` vertices:
`#G.edgeFinset + (d + 1).choose 2 ≤ d * Fintype.card V`. -/
theorem IsSubgraphDegenerate.card_edgeFinset_add_choose_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (h : G.IsSubgraphDegenerate d) (hd : d ≤ Fintype.card V) :
    #G.edgeFinset + (d + 1).choose 2 ≤ d * Fintype.card V :=
  h.isDegenerate.card_edgeFinset_add_choose_le hd

end DegeneracyEdgeBound

/-! ### Internal Partitions and the Extension Lemma -/

section InternalPartition

variable {V W : Type*}

private lemma card_neighborFinset_inter_add_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B) (hcov : ∀ v : V, v ∈ A ∨ v ∈ B) (v : V) :
    #(G.neighborFinset v ∩ A) + #(G.neighborFinset v ∩ B) = G.degree v := by
  have hd : Disjoint (G.neighborFinset v ∩ A) (G.neighborFinset v ∩ B) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left]
  have hunion : A ∪ B = Finset.univ := by ext w; simpa using hcov w
  rw [hunion, Finset.inter_univ, card_neighborFinset_eq_degree]

/-- A pair `(A, B)` of finite vertex sets is an *internal partition* (or *friendly partition*) of
`G` if `A` and `B` are nonempty, disjoint, cover `V`, and every vertex has at least as many
neighbors in its own part as in the opposite part. -/
def IsInternalPartition (G : SimpleGraph V) (A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
    (∀ v ∈ A, (G.neighborSet v ∩ (B : Set V)).ncard ≤ (G.neighborSet v ∩ (A : Set V)).ncard) ∧
    (∀ v ∈ B, (G.neighborSet v ∩ (A : Set V)).ncard ≤ (G.neighborSet v ∩ (B : Set V)).ncard)

/-- Definitional expansion of `SimpleGraph.IsInternalPartition`. -/
theorem isInternalPartition_def (G : SimpleGraph V) (A B : Finset V) :
    G.IsInternalPartition A B =
      (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
        (∀ v ∈ A,
          (G.neighborSet v ∩ (B : Set V)).ncard ≤ (G.neighborSet v ∩ (A : Set V)).ncard) ∧
        (∀ v ∈ B,
          (G.neighborSet v ∩ (A : Set V)).ncard ≤ (G.neighborSet v ∩ (B : Set V)).ncard)) := rfl

/-- Logical characterization of `SimpleGraph.IsInternalPartition`. -/
@[simp, grind =]
theorem isInternalPartition_iff {G : SimpleGraph V} {A B : Finset V} :
    G.IsInternalPartition A B ↔
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
        (∀ v ∈ A,
          (G.neighborSet v ∩ (B : Set V)).ncard ≤ (G.neighborSet v ∩ (A : Set V)).ncard) ∧
        (∀ v ∈ B,
          (G.neighborSet v ∩ (A : Set V)).ncard ≤ (G.neighborSet v ∩ (B : Set V)).ncard) :=
  Iff.rfl

/-- Swapping the two parts of an internal partition yields an internal partition. -/
theorem IsInternalPartition.symm {G : SimpleGraph V} {A B : Finset V}
    (h : G.IsInternalPartition A B) : G.IsInternalPartition B A :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun v ↦ (h.2.2.2.1 v).symm, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- Characterization of `SimpleGraph.IsInternalPartition` via `Finset` cardinalities of
intersections with `SimpleGraph.neighborFinset`. -/
theorem isInternalPartition_iff_card_neighborFinset_inter [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} :
    G.IsInternalPartition A B ↔
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
        (∀ v ∈ A, #(G.neighborFinset v ∩ B) ≤ #(G.neighborFinset v ∩ A)) ∧
        (∀ v ∈ B, #(G.neighborFinset v ∩ A) ≤ #(G.neighborFinset v ∩ B)) := by
  simp only [isInternalPartition_iff, ncard_neighborSet_inter_eq_card]

private lemma forall_mem_map_or_iff (e : V ≃ W) (A B : Finset V) :
    (∀ w : W, w ∈ A.map e.toEmbedding ∨ w ∈ B.map e.toEmbedding) ↔
      (∀ v : V, v ∈ A ∨ v ∈ B) := by
  constructor
  · intro h v
    rcases h (e v) with hA | hB
    · obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hA
      exact Or.inl (e.injective heq ▸ hu)
    · obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hB
      exact Or.inr (e.injective heq ▸ hu)
  · intro h w
    rcases h (e.symm w) with hA | hB
    · exact Or.inl (Finset.mem_map.mpr ⟨e.symm w, hA, e.apply_symm_apply w⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨e.symm w, hB, e.apply_symm_apply w⟩)

/-- Graph isomorphisms preserve `SimpleGraph.IsInternalPartition`. -/
theorem Iso.isInternalPartition_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {A B : Finset V} :
    H.IsInternalPartition (A.map e.toEquiv.toEmbedding) (B.map e.toEquiv.toEmbedding) ↔
      G.IsInternalPartition A B := by
  simp only [SimpleGraph.isInternalPartition_iff, Finset.map_nonempty, Finset.disjoint_map]
  have hA : (∀ w ∈ A.map e.toEquiv.toEmbedding,
        (H.neighborSet w ∩ (B.map e.toEquiv.toEmbedding : Set W)).ncard ≤
          (H.neighborSet w ∩ (A.map e.toEquiv.toEmbedding : Set W)).ncard) ↔
      (∀ v ∈ A, (G.neighborSet v ∩ (B : Set V)).ncard ≤
        (G.neighborSet v ∩ (A : Set V)).ncard) := by
    constructor
    · intro h v hv
      have := h (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
      rwa [ncard_neighborSet_inter_map e v B, ncard_neighborSet_inter_map e v A] at this
    · intro h w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      rw [ncard_neighborSet_inter_map e v B, ncard_neighborSet_inter_map e v A]
      exact h v hv
  have hB : (∀ w ∈ B.map e.toEquiv.toEmbedding,
        (H.neighborSet w ∩ (A.map e.toEquiv.toEmbedding : Set W)).ncard ≤
          (H.neighborSet w ∩ (B.map e.toEquiv.toEmbedding : Set W)).ncard) ↔
      (∀ v ∈ B, (G.neighborSet v ∩ (A : Set V)).ncard ≤
        (G.neighborSet v ∩ (B : Set V)).ncard) := by
    constructor
    · intro h v hv
      have := h (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
      rwa [ncard_neighborSet_inter_map e v A, ncard_neighborSet_inter_map e v B] at this
    · intro h w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      rw [ncard_neighborSet_inter_map e v A, ncard_neighborSet_inter_map e v B]
      exact h v hv
  rw [forall_mem_map_or_iff e.toEquiv A B, hA, hB]

/-- A simple graph `G` *has an internal partition* if there exist finite vertex sets `A, B`
forming an internal partition of `G`. -/
def HasInternalPartition (G : SimpleGraph V) : Prop :=
  ∃ A B : Finset V, G.IsInternalPartition A B

/-- Definitional expansion of `SimpleGraph.HasInternalPartition`. -/
theorem hasInternalPartition_def (G : SimpleGraph V) :
    G.HasInternalPartition = ∃ A B : Finset V, G.IsInternalPartition A B := rfl

/-- Logical characterization of `SimpleGraph.HasInternalPartition`. -/
@[simp, grind =]
theorem hasInternalPartition_iff {G : SimpleGraph V} :
    G.HasInternalPartition ↔ ∃ A B : Finset V, G.IsInternalPartition A B :=
  Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.HasInternalPartition`. -/
theorem Iso.hasInternalPartition_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasInternalPartition ↔ H.HasInternalPartition := by
  constructor
  · rintro ⟨A, B, hAB⟩
    exact ⟨A.map e.toEquiv.toEmbedding, B.map e.toEquiv.toEmbedding,
      e.isInternalPartition_iff.mpr hAB⟩
  · rintro ⟨A, B, hAB⟩
    exact ⟨A.map e.symm.toEquiv.toEmbedding, B.map e.symm.toEquiv.toEmbedding,
      e.symm.isInternalPartition_iff.mpr hAB⟩

/-- For an `r`-regular finite graph `G`, `(A, B)` is an internal partition if and only if `A` and
`B` are disjoint, cover `V`, and are both `((r + 1) / 2)`-cohesive. -/
theorem IsRegularOfDegree.isInternalPartition_iff_isCohesive [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) {A B : Finset V} :
    G.IsInternalPartition A B ↔
      Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧
        G.IsCohesive ((r + 1) / 2) A ∧ G.IsCohesive ((r + 1) / 2) B := by
  classical
  rw [isInternalPartition_iff_card_neighborFinset_inter,
    isCohesive_iff_card_neighborFinset_inter, isCohesive_iff_card_neighborFinset_inter]
  constructor
  · rintro ⟨hAne, hBne, hdisj, hcov, hA, hB⟩
    refine ⟨hdisj, hcov, ⟨hAne, fun v hv ↦ ?_⟩, ⟨hBne, fun v hv ↦ ?_⟩⟩
    · have hsum := card_neighborFinset_inter_add_inter G hdisj hcov v
      have hdeg := hreg v
      have hle := hA v hv
      omega
    · have hsum := card_neighborFinset_inter_add_inter G hdisj hcov v
      have hdeg := hreg v
      have hle := hB v hv
      omega
  · rintro ⟨hdisj, hcov, ⟨hAne, hA⟩, ⟨hBne, hB⟩⟩
    refine ⟨hAne, hBne, hdisj, hcov, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · have hsum := card_neighborFinset_inter_add_inter G hdisj hcov v
      have hdeg := hreg v
      have hge := hA v hv
      omega
    · have hsum := card_neighborFinset_inter_add_inter G hdisj hcov v
      have hdeg := hreg v
      have hge := hB v hv
      omega

/-- Extension lemma for regular graphs: if an `r`-regular finite graph `G` contains two disjoint
`((r + 1) / 2)`-cohesive sets `U` and `W`, then they extend to an internal partition `(A, B)` of
`G` with `U ⊆ A` and `W ⊆ B`. -/
theorem exists_isInternalPartition_of_disjoint_isCohesive [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) {U W : Finset V}
    (hUW : Disjoint U W) (hU : G.IsCohesive ((r + 1) / 2) U)
    (hW : G.IsCohesive ((r + 1) / 2) W) :
    ∃ A B : Finset V, G.IsInternalPartition A B ∧ U ⊆ A ∧ W ⊆ B := by
  classical
  let k : ℕ := (r + 1) / 2
  let ℱ : Finset (Finset V) :=
    Finset.univ.filter fun A ↦ U ⊆ A ∧ Disjoint A W ∧ G.IsCohesive k A
  have hU_mem : U ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ U, Finset.Subset.rfl, hUW, hU⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image ℱ Finset.card ⟨U, hU_mem⟩
  obtain ⟨hUA, hAW, hA_coh⟩ := (Finset.mem_filter.mp hA_mem).2
  let B : Finset V := Finset.univ \ A
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_cov : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by
    by_cases hv : v ∈ A
    · exact Or.inl hv
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  have hWB : W ⊆ B := fun w hw ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, Finset.disjoint_right.mp hAW hw⟩
  have hB_coh : G.IsCohesive k B := by
    rw [isCohesive_iff_card_neighborFinset_inter]
    refine ⟨hW.nonempty.mono hWB, fun v hvB ↦ ?_⟩
    by_cases hvW : v ∈ W
    · have hW_deg := (isCohesive_iff_card_neighborFinset_inter.mp hW).2 v hvW
      exact hW_deg.trans (Finset.card_le_card (Finset.inter_subset_inter_left hWB))
    · by_contra hlt
      push Not at hlt
      have hsum := card_neighborFinset_inter_add_inter G hAB_disj hAB_cov v
      have hdeg := hreg v
      have hvA_deg : k ≤ #(G.neighborFinset v ∩ A) := by omega
      have hv_notA : v ∉ A := (Finset.mem_sdiff.mp hvB).2
      let A' : Finset V := insert v A
      have hA_sub_A' : A ⊆ A' := Finset.subset_insert v A
      have hA'_coh : G.IsCohesive k A' := by
        rw [isCohesive_iff_card_neighborFinset_inter]
        refine ⟨Finset.insert_nonempty v A, fun u hu ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huA
        · exact hvA_deg.trans (Finset.card_le_card (Finset.inter_subset_inter_left hA_sub_A'))
        · have hu_deg := (isCohesive_iff_card_neighborFinset_inter.mp hA_coh).2 u huA
          exact hu_deg.trans (Finset.card_le_card (Finset.inter_subset_inter_left hA_sub_A'))
      have hA'_disj : Disjoint A' W := Finset.disjoint_insert_left.mpr ⟨hvW, hAW⟩
      have hA'_mem : A' ∈ ℱ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ A', hUA.trans hA_sub_A', hA'_disj, hA'_coh⟩
      have hle : #A' ≤ #A := hA_max A' hA'_mem
      have hcard : #A' = #A + 1 := Finset.card_insert_of_notMem hv_notA
      omega
  exact ⟨A, B, hreg.isInternalPartition_iff_isCohesive.mpr ⟨hAB_disj, hAB_cov, hA_coh, hB_coh⟩,
    hUA, hWB⟩

/-- Any `r`-regular finite graph containing two disjoint `((r + 1) / 2)`-cohesive vertex sets has
an internal partition. -/
theorem hasInternalPartition_of_disjoint_isCohesive [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) {U W : Finset V}
    (hUW : Disjoint U W) (hU : G.IsCohesive ((r + 1) / 2) U)
    (hW : G.IsCohesive ((r + 1) / 2) W) :
    G.HasInternalPartition :=
  let ⟨A, B, hAB, _, _⟩ := exists_isInternalPartition_of_disjoint_isCohesive hreg hUW hU hW
  ⟨A, B, hAB⟩

end InternalPartition

/-! ### Bisections and Minimum Bisections -/

section Bisection

variable {V W : Type*}

/-- A pair `(A, B)` of finite vertex sets is a *bisection* of `V` if `A` and `B` are disjoint,
cover `V`, and satisfy `|#A - #B| ≤ 1`. -/
def IsBisection (A B : Finset V) : Prop :=
  Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧ #A ≤ #B + 1 ∧ #B ≤ #A + 1

/-- Definitional expansion of `SimpleGraph.IsBisection`. -/
theorem isBisection_def (A B : Finset V) :
    IsBisection A B =
      (Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧ #A ≤ #B + 1 ∧ #B ≤ #A + 1) := rfl

/-- Logical characterization of `SimpleGraph.IsBisection`. -/
@[simp, grind =]
theorem isBisection_iff {A B : Finset V} :
    IsBisection A B ↔
      Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧ #A ≤ #B + 1 ∧ #B ≤ #A + 1 :=
  Iff.rfl

/-- Swapping the two parts of a bisection yields a bisection. -/
theorem IsBisection.symm {A B : Finset V} (h : IsBisection A B) : IsBisection B A :=
  ⟨h.1.symm, fun v ↦ (h.2.1 v).symm, h.2.2.2, h.2.2.1⟩

/-- Characterization of `SimpleGraph.IsBisection` using integer absolute difference
`|(#A : ℤ) - #B| ≤ 1`. -/
theorem isBisection_iff_abs_sub_le_one {A B : Finset V} :
    IsBisection A B ↔ Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧ |(#A : ℤ) - #B| ≤ 1 := by
  simp only [isBisection_iff, abs_le]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  omega

/-- The union of the two parts of a bisection is `Finset.univ`. -/
theorem IsBisection.union_eq_univ [Fintype V] [DecidableEq V] {A B : Finset V}
    (h : IsBisection A B) : A ∪ B = Finset.univ := by
  ext v; simpa using h.2.1 v

/-- The cardinalities of the two parts of a bisection sum to `Fintype.card V`. -/
theorem IsBisection.card_add_card [Fintype V] {A B : Finset V} (h : IsBisection A B) :
    #A + #B = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint h.1, h.union_eq_univ, Finset.card_univ]

/-- Every finite vertex type admits a bisection. -/
theorem exists_isBisection [Finite V] : ∃ A B : Finset V, IsBisection A B := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hle : Fintype.card V / 2 ≤ #(Finset.univ : Finset V) := by
    rw [Finset.card_univ]; exact Nat.div_le_self _ 2
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq hle
  let B : Finset V := Finset.univ \ A
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_cov : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by
    by_cases hv : v ∈ A
    · exact Or.inl hv
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  have hsum : #A + #B = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hAB_disj]
    have hunion : A ∪ B = Finset.univ := by ext v; simpa using hAB_cov v
    rw [hunion, Finset.card_univ]
  exact ⟨A, B, hAB_disj, hAB_cov, by omega, by omega⟩

private lemma isBisection_map_iff (e : V ≃ W) {A B : Finset V} :
    IsBisection (A.map e.toEmbedding) (B.map e.toEmbedding) ↔ IsBisection A B := by
  simp only [isBisection_iff, Finset.disjoint_map, Finset.card_map, forall_mem_map_or_iff e A B]

private lemma card_interedges_map {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (A B : Finset V) :
    #(H.interedges (A.map e.toEquiv.toEmbedding) (B.map e.toEquiv.toEmbedding)) =
      #(G.interedges A B) := by
  symm
  refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp
    rw [mem_interedges_iff] at hp ⊢
    exact ⟨Finset.mem_map.mpr ⟨p.1, hp.1, rfl⟩, Finset.mem_map.mpr ⟨p.2, hp.2.1, rfl⟩,
      e.map_adj_iff.mpr hp.2.2⟩
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (e.injective (Prod.mk.inj heq).1) (e.injective (Prod.mk.inj heq).2)
  · intro q hq
    rw [mem_interedges_iff] at hq
    obtain ⟨u, hu, hu_eq⟩ := Finset.mem_map.mp hq.1
    obtain ⟨v, hv, hv_eq⟩ := Finset.mem_map.mp hq.2.1
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at hu_eq hv_eq
    have hadj : G.Adj u v := e.map_adj_iff.mp (by rw [hu_eq, hv_eq]; exact hq.2.2)
    exact ⟨(u, v), (G.mk_mem_interedges_iff).mpr ⟨hu, hv, hadj⟩, Prod.ext hu_eq hv_eq⟩

/-- A bisection `(A, B)` of `G` is a *minimum bisection* if `#(G.interedges A B)` is minimum among
all bisections `(A', B')` of `V`. -/
def IsMinBisection (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop :=
  IsBisection A B ∧ ∀ A' B' : Finset V, IsBisection A' B' →
    #(G.interedges A B) ≤ #(G.interedges A' B')

/-- Definitional expansion of `SimpleGraph.IsMinBisection`. -/
theorem isMinBisection_def (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    G.IsMinBisection A B =
      (IsBisection A B ∧ ∀ A' B' : Finset V, IsBisection A' B' →
        #(G.interedges A B) ≤ #(G.interedges A' B')) := rfl

/-- Logical characterization of `SimpleGraph.IsMinBisection`. -/
@[simp, grind =]
theorem isMinBisection_iff {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} :
    G.IsMinBisection A B ↔
      IsBisection A B ∧ ∀ A' B' : Finset V, IsBisection A' B' →
        #(G.interedges A B) ≤ #(G.interedges A' B') :=
  Iff.rfl

/-- Every minimum bisection is a bisection. -/
theorem IsMinBisection.isBisection {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (h : G.IsMinBisection A B) : IsBisection A B :=
  h.1

/-- Swapping the two parts of a minimum bisection yields a minimum bisection. -/
theorem IsMinBisection.symm {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (h : G.IsMinBisection A B) : G.IsMinBisection B A := by
  have : Std.Symm G.Adj := G.symm
  refine ⟨h.1.symm, fun A' B' h' ↦ ?_⟩
  have hcomm : #(G.interedges B A) = #(G.interedges A B) := Rel.card_interedges_comm B A
  rw [hcomm]
  exact h.2 A' B' h'

/-- Every finite simple graph admits a minimum bisection. -/
theorem exists_isMinBisection [Finite V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A B : Finset V, G.IsMinBisection A B := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let ℱ : Finset (Finset V × Finset V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ IsBisection p.1 p.2
  obtain ⟨A₀, B₀, h₀⟩ := exists_isBisection (V := V)
  have hℱ_ne : ℱ.Nonempty :=
    ⟨(A₀, B₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨⟨A, B⟩, hAB_mem, hAB_min⟩ :=
    Finset.exists_min_image ℱ (fun p ↦ #(G.interedges p.1 p.2)) hℱ_ne
  refine ⟨A, B, (Finset.mem_filter.mp hAB_mem).2, fun A' B' h' ↦ ?_⟩
  exact hAB_min (A', B') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)

/-- Graph isomorphisms preserve `SimpleGraph.IsMinBisection`. -/
theorem Iso.isMinBisection_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {A B : Finset V} :
    H.IsMinBisection (A.map e.toEquiv.toEmbedding) (B.map e.toEquiv.toEmbedding) ↔
      G.IsMinBisection A B := by
  simp only [SimpleGraph.isMinBisection_iff, isBisection_map_iff e.toEquiv,
    card_interedges_map e A B]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h A' B' h'
    have hle := h (A'.map e.toEquiv.toEmbedding) (B'.map e.toEquiv.toEmbedding)
      ((isBisection_map_iff e.toEquiv).mpr h')
    rwa [card_interedges_map e A' B'] at hle
  · intro h A' B' h'
    have hle := h (A'.map e.symm.toEquiv.toEmbedding) (B'.map e.symm.toEquiv.toEmbedding)
      ((isBisection_map_iff e.symm.toEquiv).mpr h')
    rwa [card_interedges_map e.symm A' B'] at hle

end Bisection

/-! ### DeVos's Open Problem -/

section DeVosProblem

/-- DeVos's finite-exception statement at a fixed regularity `r`: there exists `N : ℕ` such that
every `r`-regular graph on `Fin n` with `N ≤ n` admits an internal partition. -/
def DeVosInternalPartitionAt (r : ℕ) : Prop :=
  ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree r → G.HasInternalPartition

/-- Definitional expansion of `SimpleGraph.DeVosInternalPartitionAt`. -/
theorem deVosInternalPartitionAt_def (r : ℕ) :
    DeVosInternalPartitionAt r =
      ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsRegularOfDegree r → G.HasInternalPartition := rfl

/-- DeVos's open problem: for every positive integer `r`, all sufficiently large `r`-regular finite
graphs admit an internal partition. -/
def DeVosInternalPartitionProblem : Prop :=
  ∀ r : ℕ, 0 < r → DeVosInternalPartitionAt r

/-- Definitional expansion of `SimpleGraph.DeVosInternalPartitionProblem`. -/
theorem deVosInternalPartitionProblem_def :
    DeVosInternalPartitionProblem = ∀ r : ℕ, 0 < r → DeVosInternalPartitionAt r := rfl

/-- Universe-polymorphic equivalence between `SimpleGraph.DeVosInternalPartitionAt` formulated on
`Fin n` and formulated over arbitrary finite vertex types `V : Type u`. -/
theorem deVosInternalPartitionAt_iff_fintype.{u} {r : ℕ} :
    DeVosInternalPartitionAt r ↔
      ∃ N : ℕ, ∀ (V : Type u) [Fintype V], N ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
          G.IsRegularOfDegree r → G.HasInternalPartition := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun V _ hcard G _ hreg ↦ ?_⟩
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let instDec : DecidableRel (G.comap e).Adj :=
      fun i j ↦ inferInstanceAs (Decidable (G.Adj (e i) (e j)))
    let iso : G.comap e ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hreg' : (G.comap e).IsRegularOfDegree r := fun i ↦ by
      rw [← iso.degree_eq i]
      exact hreg (iso i)
    exact iso.hasInternalPartition_iff.mp (@hN (Fintype.card V) hcard (G.comap e) instDec hreg')
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn G _ hreg ↦ ?_⟩
    let instDec : DecidableRel (G.comap (ULift.down : ULift.{u} (Fin n) → Fin n)).Adj :=
      fun i j ↦ inferInstanceAs (Decidable (G.Adj i.down j.down))
    let iso : G.comap (ULift.down : ULift.{u} (Fin n) → Fin n) ≃g G :=
      { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
    have hreg' : (G.comap (ULift.down : ULift.{u} (Fin n) → Fin n)).IsRegularOfDegree r :=
      fun i ↦ by
        rw [← iso.degree_eq i]
        exact hreg (iso i)
    have hcard : N ≤ Fintype.card (ULift.{u} (Fin n)) := by
      simpa [Fintype.card_ulift, Fintype.card_fin] using hn
    exact iso.hasInternalPartition_iff.mp
      (@hN (ULift.{u} (Fin n)) inferInstance hcard _ instDec hreg')

end DeVosProblem

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive cohesiveness witness: in the complete graph `K_4`, `Finset.univ` is `3`-cohesive. -/
theorem isCohesive_three_completeGraph_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsCohesive 3 Finset.univ := by
  rw [isCohesive_iff_card_neighborFinset_inter]
  decide

/-- Negative internal-partition witness: the complete graph `K_4` admits no internal partition. -/
theorem not_hasInternalPartition_completeGraph_fin_four :
    ¬ (⊤ : SimpleGraph (Fin 4)).HasInternalPartition := by
  rintro ⟨A, B, hAB⟩
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    fin_cases v <;> decide
  obtain ⟨hdisj, _, hA, hB⟩ := hreg.isInternalPartition_iff_isCohesive.mp hAB
  have hA3 : 3 ≤ #A := hA.card_ge
  have hB3 : 3 ≤ #B := hB.card_ge
  have hle : #A + #B ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ (A ∪ B)).trans (by simp)
  omega

/-- Positive internal-partition witness: the `4`-cycle `C_4` admits the internal partition
`({0, 1}, {2, 3})`. -/
theorem hasInternalPartition_cycleGraph_four :
    (cycleGraph 4).HasInternalPartition := by
  refine ⟨{0, 1}, {2, 3}, ?_⟩
  rw [isInternalPartition_iff_card_neighborFinset_inter]
  decide

/-- Negative cohesiveness witness: the `4`-vertex path graph `P_4` contains no `2`-cohesive
vertex set. -/
theorem not_exists_isCohesive_two_pathGraph_four :
    ¬ ∃ S : Finset (Fin 4), (pathGraph 4).IsCohesive 2 S :=
  isSubgraphDegenerate_iff_not_exists_isCohesive.mp (isAcyclic_pathGraph 4).isSubgraphDegenerate_one

/-- Positive minimum-bisection witness: `({0, 1}, {2, 3})` is a minimum bisection of `C_4`
(achieving cut size `2`). -/
theorem isMinBisection_cycleGraph_four :
    (cycleGraph 4).IsMinBisection {0, 1} {2, 3} := by
  rw [isMinBisection_iff]
  refine ⟨by rw [isBisection_iff]; decide, fun A' B' h' ↦ ?_⟩
  have hsum : #A' + #B' = 4 := by simpa using h'.card_add_card
  have hA' : #A' = 2 := by
    obtain ⟨_, _, h1, h2⟩ := isBisection_iff.mp h'
    omega
  have hB' : B' = Finset.univ \ A' := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hv hvA
      exact Finset.disjoint_left.mp h'.1 hvA hv
    · intro hvA
      exact (h'.2.1 v).resolve_left hvA
  subst hB'
  have hcut : #((cycleGraph 4).interedges {0, 1} {2, 3}) = 2 := by decide
  rw [hcut]
  have hmin : ∀ S : Finset (Fin 4), #S = 2 →
      2 ≤ #((cycleGraph 4).interedges S (Finset.univ \ S)) := by decide
  exact hmin A' hA'

/-- Negative minimum-bisection witness: `({0, 2}, {1, 3})` is not a minimum bisection of `C_4`
(its cut size is `4 > 2`). -/
theorem not_isMinBisection_cycleGraph_four :
    ¬ (cycleGraph 4).IsMinBisection {0, 2} {1, 3} := by
  intro h
  have hle := h.2 {0, 1} {2, 3} isMinBisection_cycleGraph_four.isBisection
  have h1 : #((cycleGraph 4).interedges {0, 2} {1, 3}) = 4 := by decide
  have h2 : #((cycleGraph 4).interedges {0, 1} {2, 3}) = 2 := by decide
  omega

end Witnesses

end SimpleGraph
