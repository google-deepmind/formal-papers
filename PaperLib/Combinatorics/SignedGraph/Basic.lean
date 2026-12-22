/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.Cactus
public import Mathlib.Order.Partition.Basic

/-!
# Signed Multigraphs, Davis's Clustering Theorem, and the Inclusterability Index

This module develops the theory of signed multigraphs `SignedGraph α β` on Mathlib's `Graph α β`,
equipped with edge signs `Graph.Sign` (`.pos` or `.neg`), vertex partitions `Partition V(Sg.graph)`,
Davis's clustering theorem, and quantitative correlation-clustering invariants.

## Main declarations

* **Edge signs and signed multigraphs**:
  `Graph.Sign`, `Graph.Sign.pos_ne_neg`, `Graph.Sign.neg_ne_pos`, `Graph.Sign.eq_pos_iff_ne_neg`,
  `Graph.Sign.eq_neg_iff_ne_pos`, `SignedGraph`, `SignedGraph.posEdgeSet`,
  `SignedGraph.negEdgeSet`, `SignedGraph.posGraph`, `SignedGraph.deleteEdges`, and their
  `@[simp]`/`_def` APIs.
* **All-positive and weakly negative circles**:
  `SignedGraph.IsAllPosCircle`, `SignedGraph.isAllPosCircle_iff_posGraph_isCircle`,
  `SignedGraph.IsWeaklyNegCircle`, `SignedGraph.isWeaklyNegCircle_iff_ncard`,
  `SignedGraph.isWeaklyNegCircle_deleteEdges_iff`,
  `SignedGraph.isWeaklyNegCircle_iff_exists_posGraph_isPath`.
* **Partitions, clusterability, and Davis's clustering theorem**:
  `SignedGraph.Disagrees`, `SignedGraph.disagrees_of_isLink`, `SignedGraph.disagreeSet`,
  `SignedGraph.IsClustering`, `SignedGraph.IsClusterable`, `SignedGraph.posComponentPartition`,
  `SignedGraph.posComponentPartition_rel_iff`, `SignedGraph.posComponentPartition_disagreeSet_eq`,
  `SignedGraph.IsWeaklyNegCircle.exists_mem_disagreeSet`, `SignedGraph.davis_isClusterable_iff`,
  `SignedGraph.isClusterable_iff_isClustering_posComponentPartition`,
  `SignedGraph.isClusterable_deleteEdges_iff`,
  `SignedGraph.exists_partition_disagreeSet_subset_of_forall_not_disjoint`.
* **Inclusterability index, packing number, and sandwich inequality**:
  `SignedGraph.inclusterabilityIndex`, `SignedGraph.weaklyNegPackingNum`,
  `SignedGraph.weaklyNegCircleCount`, `SignedGraph.finite_weaklyNegCircleSet`,
  `SignedGraph.bddAbove_weaklyNegPackingNum`,
  `SignedGraph.inclusterabilityIndex_le_ncard_disagreeSet`,
  `SignedGraph.exists_optimal_clustering`, `SignedGraph.card_le_weaklyNegPackingNum`,
  `SignedGraph.exists_maximal_weaklyNegPacking`,
  `SignedGraph.weaklyNegPackingNum_le_inclusterabilityIndex`,
  `SignedGraph.inclusterabilityIndex_le_weaklyNegCircleCount`,
  `SignedGraph.weaklyNegPackingNum_le_weaklyNegCircleCount`,
  `SignedGraph.isClusterable_iff_inclusterabilityIndex_eq_zero`,
  `SignedGraph.isClusterable_iff_weaklyNegCircleCount_eq_zero`,
  `SignedGraph.isClusterable_iff_weaklyNegPackingNum_eq_zero`,
  `SignedGraph.inclusterabilityIndex_le_ncard_negEdgeSet`,
  `SignedGraph.inclusterabilityIndex_le_ncard_posEdgeSet`,
  `SignedGraph.inclusterabilityIndex_le_ncard_of_isClusterable_deleteEdges`.
* **Concrete witnesses**:
  `SignedGraph.balancedTriangle`, `SignedGraph.isClusterable_balancedTriangle`,
  `SignedGraph.balancedTriangle_invariants`, `SignedGraph.weaklyNegTriangle`,
  `SignedGraph.not_isClusterable_weaklyNegTriangle`, `SignedGraph.weaklyNegTriangle_invariants`.

## References

* Michael G. Gottstein, Leila Parsaei-Majd, Thomas Zaslavsky, *Weakly Negative Circles Versus
  Best Clustering in Signed Graphs*, arXiv:2405.03114 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Graph

universe u v

namespace Graph

/-- Edge sign in a signed multigraph: positive (`.pos`) or negative (`.neg`). -/
inductive Sign : Type
  | pos
  | neg
  deriving DecidableEq, Inhabited

namespace Sign

/-- `Graph.Sign` is finite, consisting of `.pos` and `.neg`. -/
instance instFintype : Fintype Sign where
  elems := {.pos, .neg}
  complete s := by cases s <;> simp

/-- `.pos` is distinct from `.neg`. -/
@[simp]
theorem pos_ne_neg : Sign.pos ≠ Sign.neg := fun h ↦ by cases h

/-- `.neg` is distinct from `.pos`. -/
@[simp]
theorem neg_ne_pos : Sign.neg ≠ Sign.pos := fun h ↦ by cases h

/-- A sign equals `.pos` if and only if it is not `.neg`. -/
theorem eq_pos_iff_ne_neg {s : Sign} : s = .pos ↔ s ≠ .neg := by
  cases s <;> simp

/-- A sign equals `.neg` if and only if it is not `.pos`. -/
theorem eq_neg_iff_ne_pos {s : Sign} : s = .neg ↔ s ≠ .pos := by
  cases s <;> simp

end Sign

end Graph

/-- A signed multigraph consisting of an underlying multigraph `graph : Graph α β` and an
edge-sign assignment `sign : β → Graph.Sign`. -/
@[ext]
structure SignedGraph (α : Type u) (β : Type v) where
  /-- The underlying undirected multigraph. -/
  graph : Graph α β
  /-- The sign assigned to each edge label. -/
  sign : β → Graph.Sign

namespace SignedGraph

/-! ### Positive and Negative Edge Sets, Positive Subgraph, and Edge Deletion -/

section Basics

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β} {F : Set β} {e : β} {x y : α}

/-- The set of positive actual edges of `Sg`. -/
def posEdgeSet (Sg : SignedGraph α β) : Set β := {e ∈ E(Sg.graph) | Sg.sign e = .pos}

/-- Definitional unfolding of `SignedGraph.posEdgeSet`. -/
theorem posEdgeSet_def (Sg : SignedGraph α β) :
    Sg.posEdgeSet = {e ∈ E(Sg.graph) | Sg.sign e = .pos} := rfl

/-- Membership characterization for `SignedGraph.posEdgeSet`. -/
@[simp]
theorem mem_posEdgeSet_iff : e ∈ Sg.posEdgeSet ↔ e ∈ E(Sg.graph) ∧ Sg.sign e = .pos := Iff.rfl

/-- Every positive edge is an actual edge of `Sg.graph`. -/
theorem posEdgeSet_subset_edgeSet (Sg : SignedGraph α β) : Sg.posEdgeSet ⊆ E(Sg.graph) :=
  fun _ he ↦ he.1

/-- The set of negative actual edges of `Sg`. -/
def negEdgeSet (Sg : SignedGraph α β) : Set β := {e ∈ E(Sg.graph) | Sg.sign e = .neg}

/-- Definitional unfolding of `SignedGraph.negEdgeSet`. -/
theorem negEdgeSet_def (Sg : SignedGraph α β) :
    Sg.negEdgeSet = {e ∈ E(Sg.graph) | Sg.sign e = .neg} := rfl

/-- Membership characterization for `SignedGraph.negEdgeSet`. -/
@[simp]
theorem mem_negEdgeSet_iff : e ∈ Sg.negEdgeSet ↔ e ∈ E(Sg.graph) ∧ Sg.sign e = .neg := Iff.rfl

/-- Every negative edge is an actual edge of `Sg.graph`. -/
theorem negEdgeSet_subset_edgeSet (Sg : SignedGraph α β) : Sg.negEdgeSet ⊆ E(Sg.graph) :=
  fun _ he ↦ he.1

/-- The positive spanning subgraph of `Sg`, obtained by restricting to positively signed edges. -/
def posGraph (Sg : SignedGraph α β) : Graph α β := Sg.graph.restrict {e | Sg.sign e = .pos}

/-- Definitional unfolding of `SignedGraph.posGraph`. -/
theorem posGraph_def (Sg : SignedGraph α β) :
    Sg.posGraph = Sg.graph.restrict {e | Sg.sign e = .pos} := rfl

/-- The vertex set of `Sg.posGraph` equals `V(Sg.graph)`. -/
@[simp]
theorem vertexSet_posGraph (Sg : SignedGraph α β) : V(Sg.posGraph) = V(Sg.graph) := rfl

/-- The edge set of `Sg.posGraph` equals `Sg.posEdgeSet`. -/
@[simp]
theorem edgeSet_posGraph (Sg : SignedGraph α β) : E(Sg.posGraph) = Sg.posEdgeSet := rfl

/-- Link characterization of `Sg.posGraph`. -/
@[simp]
theorem posGraph_isLink (Sg : SignedGraph α β) (e : β) (x y : α) :
    Sg.posGraph.IsLink e x y ↔ Sg.sign e = .pos ∧ Sg.graph.IsLink e x y := by
  simp [posGraph]

/-- `Sg.posGraph` is a subgraph of `Sg.graph`. -/
theorem posGraph_le (Sg : SignedGraph α β) : Sg.posGraph ≤ Sg.graph := Graph.restrict_le

/-- The positive and negative edge sets of `Sg` are disjoint. -/
theorem posEdgeSet_disjoint_negEdgeSet (Sg : SignedGraph α β) :
    Disjoint Sg.posEdgeSet Sg.negEdgeSet :=
  disjoint_left.mpr fun _ hpos hneg ↦ Graph.Sign.pos_ne_neg (hpos.2.symm.trans hneg.2)

/-- The positive and negative edge sets of `Sg` partition `E(Sg.graph)`. -/
@[simp]
theorem posEdgeSet_union_negEdgeSet (Sg : SignedGraph α β) :
    Sg.posEdgeSet ∪ Sg.negEdgeSet = E(Sg.graph) := by
  ext e
  simp only [mem_union, mem_posEdgeSet_iff, mem_negEdgeSet_iff]
  refine ⟨fun h ↦ h.elim (fun hp ↦ hp.1) (fun hn ↦ hn.1), fun he ↦ ?_⟩
  cases hs : Sg.sign e <;> simp [he]

/-- If `Sg.graph` is loopless, then `Sg.posGraph` is loopless. -/
theorem posGraph_loopless [Sg.graph.Loopless] : Sg.posGraph.Loopless :=
  ‹Sg.graph.Loopless›.anti Sg.posGraph_le

/-- Deleting a set of edges `F` from `Sg` deletes `F` from the underlying multigraph and retains
the edge-sign function. -/
def deleteEdges (Sg : SignedGraph α β) (F : Set β) : SignedGraph α β :=
  ⟨Sg.graph.deleteEdges F, Sg.sign⟩

/-- Definitional unfolding of `SignedGraph.deleteEdges`. -/
theorem deleteEdges_def (Sg : SignedGraph α β) (F : Set β) :
    Sg.deleteEdges F = ⟨Sg.graph.deleteEdges F, Sg.sign⟩ := rfl

/-- The underlying graph of `Sg.deleteEdges F` is `Sg.graph.deleteEdges F`. -/
@[simp]
theorem graph_deleteEdges (Sg : SignedGraph α β) (F : Set β) :
    (Sg.deleteEdges F).graph = Sg.graph.deleteEdges F := rfl

/-- Edge signs are unchanged under `SignedGraph.deleteEdges`. -/
@[simp]
theorem sign_deleteEdges (Sg : SignedGraph α β) (F : Set β) :
    (Sg.deleteEdges F).sign = Sg.sign := rfl

/-- Deleting edges commutes with taking the positive subgraph. -/
@[simp]
theorem posGraph_deleteEdges (Sg : SignedGraph α β) (F : Set β) :
    (Sg.deleteEdges F).posGraph = Sg.posGraph.deleteEdges F :=
  Graph.ext rfl fun e x y ↦ by simp only [posGraph_isLink, graph_deleteEdges,
    Graph.deleteEdges_isLink]; tauto

/-- Deleting edges preserves `posEdgeSet` up to set difference. -/
@[simp]
theorem posEdgeSet_deleteEdges (Sg : SignedGraph α β) (F : Set β) :
    (Sg.deleteEdges F).posEdgeSet = Sg.posEdgeSet \ F := by
  ext e; simp [and_comm, and_assoc]

/-- Deleting edges preserves `negEdgeSet` up to set difference. -/
@[simp]
theorem negEdgeSet_deleteEdges (Sg : SignedGraph α β) (F : Set β) :
    (Sg.deleteEdges F).negEdgeSet = Sg.negEdgeSet \ F := by
  ext e; simp [and_comm, and_assoc]

/-- Deleting edges from a loopless signed multigraph yields a loopless signed multigraph. -/
theorem deleteEdges_loopless [Sg.graph.Loopless] (F : Set β) :
    (Sg.deleteEdges F).graph.Loopless :=
  ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le

end Basics

/-! ### All-Positive and Weakly Negative Circles -/

section SignedCircles

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β} {C F : Set β}

/-- A circle `C` of `Sg.graph` is all-positive if every edge in `C` has sign `.pos`. -/
def IsAllPosCircle (Sg : SignedGraph α β) (C : Set β) : Prop :=
  Sg.graph.IsCircle C ∧ ∀ e ∈ C, Sg.sign e = .pos

/-- Definitional unfolding of `SignedGraph.IsAllPosCircle`. -/
theorem isAllPosCircle_def (Sg : SignedGraph α β) (C : Set β) :
    Sg.IsAllPosCircle C ↔ Sg.graph.IsCircle C ∧ ∀ e ∈ C, Sg.sign e = .pos := Iff.rfl

/-- `C` is an all-positive circle of `Sg` iff `C` is a circle of `Sg.posGraph`. -/
theorem isAllPosCircle_iff_posGraph_isCircle : Sg.IsAllPosCircle C ↔ Sg.posGraph.IsCircle C := by
  refine ⟨fun ⟨hC, hpos⟩ ↦ ?_, fun hC ↦ ⟨hC.mono Sg.posGraph_le, fun e he ↦ ?_⟩⟩
  · exact hC.of_subset_edgeSet Sg.posGraph_le fun e he ↦ ⟨hC.subset_edgeSet he, hpos e he⟩
  · exact (Sg.mem_posEdgeSet_iff.mp (Sg.edgeSet_posGraph ▸ hC.subset_edgeSet he)).2

/-- A circle `C` of `Sg.graph` is weakly negative if it contains a unique negative edge. -/
def IsWeaklyNegCircle (Sg : SignedGraph α β) (C : Set β) : Prop :=
  Sg.graph.IsCircle C ∧ ∃! e, e ∈ C ∧ Sg.sign e = .neg

/-- Definitional unfolding of `SignedGraph.IsWeaklyNegCircle`. -/
theorem isWeaklyNegCircle_def (Sg : SignedGraph α β) (C : Set β) :
    Sg.IsWeaklyNegCircle C ↔ Sg.graph.IsCircle C ∧ ∃! e, e ∈ C ∧ Sg.sign e = .neg := Iff.rfl

/-- A circle `C` is weakly negative if and only if `C ∩ Sg.negEdgeSet` has cardinality `1`. -/
theorem isWeaklyNegCircle_iff_ncard :
    Sg.IsWeaklyNegCircle C ↔ Sg.graph.IsCircle C ∧ (C ∩ Sg.negEdgeSet).ncard = 1 := by
  rw [isWeaklyNegCircle_def, and_congr_right_iff]
  intro hC
  have hsub : C ⊆ E(Sg.graph) := hC.subset_edgeSet
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨e, ⟨heC, heneg⟩, huniq⟩
    refine ⟨e, Set.ext fun f ↦ ?_⟩
    simp only [mem_inter_iff, mem_negEdgeSet_iff, mem_singleton_iff]
    exact ⟨fun ⟨hfC, _, hfneg⟩ ↦ huniq f ⟨hfC, hfneg⟩, fun hfe ↦ hfe ▸ ⟨heC, hsub heC, heneg⟩⟩
  · rintro ⟨e, heq⟩
    have hemem : e ∈ C ∩ Sg.negEdgeSet := heq ▸ mem_singleton e
    refine ⟨e, ⟨hemem.1, hemem.2.2⟩, fun f ⟨hfC, hfneg⟩ ↦ ?_⟩
    have hfmem : f ∈ C ∩ Sg.negEdgeSet := ⟨hfC, hsub hfC, hfneg⟩
    rwa [heq, mem_singleton_iff] at hfmem

/-- Every weakly negative circle is contained in `E(Sg.graph)`. -/
theorem IsWeaklyNegCircle.subset_edgeSet (hC : Sg.IsWeaklyNegCircle C) : C ⊆ E(Sg.graph) :=
  hC.1.subset_edgeSet

/-- A weakly negative circle is never all-positive. -/
theorem IsWeaklyNegCircle.not_isAllPosCircle (hC : Sg.IsWeaklyNegCircle C) :
    ¬ Sg.IsAllPosCircle C := by
  rintro ⟨_, hpos⟩
  obtain ⟨e, ⟨heC, heneg⟩, -⟩ := hC.2
  exact Graph.Sign.pos_ne_neg ((hpos e heC).symm.trans heneg)

/-- A set `C` is a weakly negative circle of `Sg.deleteEdges F` if and only if `C` is a weakly
negative circle of `Sg` disjoint from `F`. -/
theorem isWeaklyNegCircle_deleteEdges_iff :
    (Sg.deleteEdges F).IsWeaklyNegCircle C ↔ Sg.IsWeaklyNegCircle C ∧ Disjoint C F := by
  rw [isWeaklyNegCircle_def, isWeaklyNegCircle_def, graph_deleteEdges, sign_deleteEdges]
  constructor
  · rintro ⟨hC, huniq⟩
    have hdisj : Disjoint C F := disjoint_left.mpr fun e heC heF ↦
      ((Graph.edgeSet_deleteEdges Sg.graph F ▸ hC.subset_edgeSet) heC).2 heF
    exact ⟨⟨hC.mono Graph.deleteEdges_le, huniq⟩, hdisj⟩
  · rintro ⟨⟨hC, huniq⟩, hdisj⟩
    have hsub : C ⊆ E(Sg.graph.deleteEdges F) := by
      rw [Graph.edgeSet_deleteEdges]
      exact fun e heC ↦ ⟨hC.subset_edgeSet heC, disjoint_left.mp hdisj heC⟩
    exact ⟨hC.of_subset_edgeSet Graph.deleteEdges_le hsub, huniq⟩

/-- A set `C` is a weakly negative circle of `Sg` if and only if `C = insert e {f | f ∈ p.edges}`
for some negative edge `e ∈ Sg.negEdgeSet` linking endpoints `u, v` and a path
`p : Sg.posGraph.Walk u v`. -/
theorem isWeaklyNegCircle_iff_exists_posGraph_isPath :
    Sg.IsWeaklyNegCircle C ↔
      ∃ e ∈ Sg.negEdgeSet, ∃ u v, Sg.graph.IsLink e u v ∧
        ∃ p : Sg.posGraph.Walk u v, p.IsPath ∧ C = insert e {f | f ∈ p.edges} := by
  constructor
  · rintro ⟨hC, e, ⟨heC, heneg⟩, huniq⟩
    have henegSet : e ∈ Sg.negEdgeSet := ⟨hC.subset_edgeSet heC, heneg⟩
    obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet henegSet.1
    obtain ⟨q, hq, -, hqedges, -⟩ := hC.exists_isPath_split_of_mem heC huv
    have hqpos : ∀ f, f ∈ q.edges → f ∈ E(Sg.posGraph) := fun f hf ↦ by
      have hf' : f ∈ C \ {e} := (Set.ext_iff.mp hqedges f).mp hf
      have hf_ne_neg : Sg.sign f ≠ .neg := fun hfn ↦ hf'.2 (huniq f ⟨hf'.1, hfn⟩)
      exact Sg.mem_posEdgeSet_iff.mpr
        ⟨hC.subset_edgeSet hf'.1, Graph.Sign.eq_pos_iff_ne_neg.mpr hf_ne_neg⟩
    let p : Sg.posGraph.Walk u v := q.transfer Sg.posGraph_le hqpos
    have hp : p.IsPath := (Graph.Walk.isPath_transfer Sg.posGraph_le q hqpos).mpr hq
    refine ⟨e, henegSet, u, v, huv, p, hp, ?_⟩
    have hpe : {f | f ∈ p.edges} = C \ {e} := by simpa [p] using hqedges
    rw [hpe, Set.insert_sdiff_singleton, insert_eq_of_mem heC]
  · rintro ⟨e, heneg, u, v, huv, p, hp, rfl⟩
    let pG : Sg.graph.Walk u v := p.mapLe Sg.posGraph_le
    have hpG : pG.IsPath := hp.mapLe Sg.posGraph_le
    have he_not_p : e ∉ pG.edges := fun hm ↦ by
      have hm' : e ∈ p.edges := by simpa [pG] using hm
      have hepos : e ∈ Sg.posEdgeSet := Sg.edgeSet_posGraph ▸ p.edges_subset_edgeSet hm'
      exact disjoint_left.mp Sg.posEdgeSet_disjoint_negEdgeSet hepos heneg
    let c : Sg.graph.Walk u u := Graph.Walk.cons e huv pG.reverse
    have hc : c.IsCycle := (Graph.Walk.cons_isCycle_iff e huv pG.reverse).mpr
      ⟨(Graph.Walk.isPath_reverse pG).mpr hpG, by simpa [Graph.Walk.edges_reverse] using he_not_p⟩
    have hcedges : {f | f ∈ c.edges} = insert e {f | f ∈ p.edges} := by
      ext f
      simp [c, pG, Graph.Walk.edges_reverse]
    refine ⟨Graph.isCircle_iff_exists_isCycle.mpr ⟨u, huv.left_mem, c, hc, hcedges⟩,
      e, ⟨mem_insert e _, heneg.2⟩, fun f ⟨hf, hfneg⟩ ↦ ?_⟩
    rcases hf with rfl | hfp
    · rfl
    · have hfpos : f ∈ Sg.posEdgeSet := Sg.edgeSet_posGraph ▸ p.edges_subset_edgeSet hfp
      exact (Graph.Sign.pos_ne_neg (hfpos.2.symm.trans hfneg)).elim

end SignedCircles

/-! ### Partitions, Disagreements, Clusterings, and Davis's Clustering Theorem -/

section Clustering

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β} {C F S : Set β} {e : β} {x y : α}

/-- An edge `e ∈ E(Sg.graph)` disagrees with a vertex partition `P` of `V(Sg.graph)` if either it
is positive with endpoints not related by `P.Rel`, or negative with endpoints related by `P.Rel`. -/
def Disagrees (Sg : SignedGraph α β) (P : Partition V(Sg.graph)) (e : β) : Prop :=
  e ∈ E(Sg.graph) ∧ ∃ x y, Sg.graph.IsLink e x y ∧ (Sg.sign e = .pos ↔ ¬ P.Rel x y)

/-- Definitional unfolding of `SignedGraph.Disagrees`. -/
theorem disagrees_def (Sg : SignedGraph α β) (P : Partition V(Sg.graph)) (e : β) :
    Sg.Disagrees P e ↔
      e ∈ E(Sg.graph) ∧ ∃ x y, Sg.graph.IsLink e x y ∧ (Sg.sign e = .pos ↔ ¬ P.Rel x y) :=
  Iff.rfl

/-- For an edge `e` linking `x` and `y` in `Sg.graph`, `e` disagrees with `P` if and only if
`Sg.sign e = .pos ↔ ¬ P.Rel x y`. -/
theorem disagrees_of_isLink {P : Partition V(Sg.graph)} (hxy : Sg.graph.IsLink e x y) :
    Sg.Disagrees P e ↔ (Sg.sign e = .pos ↔ ¬ P.Rel x y) := by
  refine ⟨fun ⟨_, x', y', hx'y', hdis⟩ ↦ ?_, fun h ↦ ⟨hxy.edge_mem, x, y, hxy, h⟩⟩
  rcases hxy.eq_and_eq_or_eq_and_eq hx'y' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hdis
  · exact hdis.trans (not_congr P.rel_comm)

/-- The set of edges of `Sg.graph` that disagree with a vertex partition `P`. -/
def disagreeSet (Sg : SignedGraph α β) (P : Partition V(Sg.graph)) : Set β :=
  {e | Sg.Disagrees P e}

/-- Membership characterization for `SignedGraph.disagreeSet`. -/
@[simp]
theorem mem_disagreeSet_iff {P : Partition V(Sg.graph)} :
    e ∈ Sg.disagreeSet P ↔ Sg.Disagrees P e := Iff.rfl

/-- Every edge in `Sg.disagreeSet P` belongs to `E(Sg.graph)`. -/
theorem disagreeSet_subset_edgeSet (Sg : SignedGraph α β) (P : Partition V(Sg.graph)) :
    Sg.disagreeSet P ⊆ E(Sg.graph) :=
  fun _ he ↦ he.1

/-- When `E(Sg.graph)` is finite, `Sg.disagreeSet P` is finite for every partition `P`. -/
theorem finite_disagreeSet [Finite E(Sg.graph)] (P : Partition V(Sg.graph)) :
    (Sg.disagreeSet P).Finite :=
  (Set.toFinite E(Sg.graph)).subset (Sg.disagreeSet_subset_edgeSet P)

/-- A vertex partition `P` is a clustering of `Sg` if it has no disagreeing edges. -/
def IsClustering (Sg : SignedGraph α β) (P : Partition V(Sg.graph)) : Prop :=
  Sg.disagreeSet P = ∅

/-- Definitional unfolding of `SignedGraph.IsClustering`. -/
theorem isClustering_def (Sg : SignedGraph α β) (P : Partition V(Sg.graph)) :
    Sg.IsClustering P ↔ Sg.disagreeSet P = ∅ := Iff.rfl

/-- A partition `P` is a clustering if and only if no edge disagrees with `P`. -/
theorem isClustering_iff_forall_not_disagrees (Sg : SignedGraph α β) (P : Partition V(Sg.graph)) :
    Sg.IsClustering P ↔ ∀ e, ¬ Sg.Disagrees P e :=
  Set.eq_empty_iff_forall_notMem

/-- A partition `P` is a clustering if and only if every link in `Sg.graph` is positive exactly
when its endpoints lie in the same part of `P`. -/
theorem isClustering_iff_forall_isLink {P : Partition V(Sg.graph)} :
    Sg.IsClustering P ↔ ∀ ⦃e x y⦄, Sg.graph.IsLink e x y → (Sg.sign e = .pos ↔ P.Rel x y) := by
  rw [isClustering_iff_forall_not_disagrees]
  refine ⟨fun h e x y hxy ↦ ?_, fun h e ⟨_, x, y, hxy, hdis⟩ ↦ ?_⟩
  · have hnd : ¬ Sg.Disagrees P e := h e
    rw [Sg.disagrees_of_isLink hxy] at hnd
    tauto
  · have heq := h hxy
    rw [heq] at hdis
    tauto

/-- A signed multigraph `Sg` is clusterable if it admits a clustering. -/
def IsClusterable (Sg : SignedGraph α β) : Prop :=
  ∃ P : Partition V(Sg.graph), Sg.IsClustering P

/-- Definitional unfolding of `SignedGraph.IsClusterable`. -/
theorem isClusterable_def (Sg : SignedGraph α β) :
    Sg.IsClusterable ↔ ∃ P : Partition V(Sg.graph), Sg.IsClustering P := Iff.rfl

/-- The partition of `V(Sg.graph)` into the vertex sets of the connected components of
`Sg.posGraph`. -/
def posComponentPartition (Sg : SignedGraph α β) : Partition V(Sg.graph) where
  parts := Set.range fun Ψ : Sg.posGraph.ConnectedComponent ↦ V(Ψ.val)
  sSupIndep' := PairwiseDisjoint.sSupIndep <| by
    rintro _ ⟨Ψ₁, rfl⟩ _ ⟨Ψ₂, rfl⟩ hne
    exact disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne (congrArg (fun Ψ : Sg.posGraph.ConnectedComponent ↦ V(Ψ.val))
        (Graph.ConnectedComponent.eq_of_mem_of_mem hz₁ hz₂))
  bot_notMem' := by
    rintro ⟨Ψ, hΨ⟩
    obtain ⟨z, hz⟩ := Ψ.property.nonempty
    change V(Ψ.val) = ∅ at hΨ
    rw [hΨ] at hz
    exact hz
  sSup_eq' := by
    rw [sSup_eq_sUnion, sUnion_range]
    ext z
    simp only [mem_iUnion]
    exact ⟨fun ⟨Ψ, hz⟩ ↦ Sg.posGraph_le.vertexSet_mono (Ψ.property.le.vertexSet_mono hz),
      fun hz ↦ ⟨Sg.posGraph.connectedComponentOf z hz,
        Graph.mem_vertexSet_connectedComponentOf_self (G := Sg.posGraph) hz⟩⟩

/-- Two vertices are related in `Sg.posComponentPartition` if and only if they are reachable in
`Sg.posGraph`. -/
@[simp]
theorem posComponentPartition_rel_iff {x y : α} :
    Sg.posComponentPartition.Rel x y ↔ Sg.posGraph.Reachable x y := by
  constructor
  · rintro ⟨t, ⟨Ψ, rfl⟩, hx, hy⟩
    exact (Ψ.property.connected.reachable hx hy).mono Ψ.property.le
  · intro hxy
    refine ⟨V((Sg.posGraph.connectedComponentOf x hxy.left_mem).val),
      ⟨Sg.posGraph.connectedComponentOf x hxy.left_mem, rfl⟩,
      Graph.mem_vertexSet_connectedComponentOf_self hxy.left_mem, ?_⟩
    exact (Graph.mem_vertexSet_connectedComponentOf_iff hxy.left_mem).mpr hxy

/-- The edges disagreeing with `Sg.posComponentPartition` are precisely the negative edges whose
endpoints lie in the same connected component of `Sg.posGraph`. -/
theorem posComponentPartition_disagreeSet_eq (Sg : SignedGraph α β) :
    Sg.disagreeSet Sg.posComponentPartition =
      {e ∈ Sg.negEdgeSet | ∃ x y, Sg.graph.IsLink e x y ∧ Sg.posGraph.Reachable x y} := by
  ext e
  simp only [mem_disagreeSet_iff, disagrees_def, posComponentPartition_rel_iff, mem_ofPred_eq,
    mem_negEdgeSet_iff]
  constructor
  · rintro ⟨heE, x, y, hxy, hdis⟩
    cases hs : Sg.sign e
    · have hreach : Sg.posGraph.Reachable x y :=
        Graph.IsLink.reachable ((Sg.posGraph_isLink e x y).mpr ⟨hs, hxy⟩)
      exact absurd (hdis.mp hs) (not_not.mpr hreach)
    · exact ⟨⟨heE, rfl⟩, x, y, hxy, by simpa [hs] using hdis⟩
  · rintro ⟨⟨heE, heneg⟩, x, y, hxy, hreach⟩
    exact ⟨heE, x, y, hxy, by simp [heneg, hreach]⟩

private theorem partition_rel_of_walk_not_disagrees {P : Partition V(Sg.graph)} {u v : α}
    (p : Sg.graph.Walk u v) (hu : u ∈ V(Sg.graph))
    (hp : ∀ f ∈ p.edges, Sg.sign f = .pos ∧ f ∉ Sg.disagreeSet P) : P.Rel u v := by
  induction p with
  | nil => exact Partition.rel_rfl_iff.mpr hu
  | @cons a b c f hab p' ih =>
    have hf := hp f (by simp)
    have hrel_ab : P.Rel a b := by
      by_contra hnot
      exact hf.2 ((Sg.disagrees_of_isLink hab).mpr (by simp [hf.1, hnot]))
    exact hrel_ab.trans (ih hab.right_mem fun g hg ↦ hp g (by simp [hg]))

/-- Every weakly negative circle meets the disagreeing edge set of every vertex partition. -/
theorem IsWeaklyNegCircle.exists_mem_disagreeSet (hC : Sg.IsWeaklyNegCircle C)
    (P : Partition V(Sg.graph)) : (C ∩ Sg.disagreeSet P).Nonempty := by
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hdisj
  obtain ⟨e, ⟨heC, heneg⟩, huniq⟩ := hC.2
  obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet (hC.subset_edgeSet heC)
  obtain ⟨p, -, -, hpedges, -⟩ := hC.1.exists_isPath_split_of_mem heC huv
  have hp_pos : ∀ f ∈ p.edges, Sg.sign f = .pos ∧ f ∉ Sg.disagreeSet P := by
    intro f hf
    have hfC : f ∈ C \ {e} := (Set.ext_iff.mp hpedges f).mp hf
    have hfpos : Sg.sign f = .pos :=
      Graph.Sign.eq_pos_iff_ne_neg.mpr fun hfneg ↦ hfC.2 (huniq f ⟨hfC.1, hfneg⟩)
    exact ⟨hfpos, fun hfP ↦ hdisj f ⟨hfC.1, hfP⟩⟩
  have hrel : P.Rel u v := partition_rel_of_walk_not_disagrees p huv.left_mem hp_pos
  have heP : e ∈ Sg.disagreeSet P :=
    (Sg.disagrees_of_isLink huv).mpr (by simp [heneg, hrel])
  exact hdisj e ⟨heC, heP⟩

/-- **Davis's clustering theorem**: a signed multigraph is clusterable if and only if it contains no
weakly negative circle. -/
theorem davis_isClusterable_iff (Sg : SignedGraph α β) :
    Sg.IsClusterable ↔ ∀ C, ¬ Sg.IsWeaklyNegCircle C := by
  refine ⟨fun ⟨P, hP⟩ C hC ↦ ?_, fun hno ↦ ⟨Sg.posComponentPartition, ?_⟩⟩
  · obtain ⟨e, -, heP⟩ := hC.exists_mem_disagreeSet P
    rw [(Sg.isClustering_def P).mp hP] at heP
    exact notMem_empty e heP
  · rw [isClustering_def, posComponentPartition_disagreeSet_eq, eq_empty_iff_forall_notMem]
    rintro e ⟨heneg, x, y, hxy, hreach⟩
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    exact hno (insert e {f | f ∈ p.edges})
      (isWeaklyNegCircle_iff_exists_posGraph_isPath.mpr ⟨e, heneg, x, y, hxy, p, hp, rfl⟩)

/-- A signed multigraph is clusterable if and only if its positive-component partition is a
clustering. -/
theorem isClusterable_iff_isClustering_posComponentPartition (Sg : SignedGraph α β) :
    Sg.IsClusterable ↔ Sg.IsClustering Sg.posComponentPartition := by
  refine ⟨fun hcl ↦ ?_, fun hP ↦ ⟨Sg.posComponentPartition, hP⟩⟩
  have hno := (Sg.davis_isClusterable_iff).mp hcl
  rw [isClustering_def, posComponentPartition_disagreeSet_eq, eq_empty_iff_forall_notMem]
  rintro e ⟨heneg, x, y, hxy, hreach⟩
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  exact hno (insert e {f | f ∈ p.edges})
    (isWeaklyNegCircle_iff_exists_posGraph_isPath.mpr ⟨e, heneg, x, y, hxy, p, hp, rfl⟩)

/-- Deleting an edge set `F` yields a clusterable signed multigraph if and only if `F` meets every
weakly negative circle of `Sg`. -/
theorem isClusterable_deleteEdges_iff (Sg : SignedGraph α β) (F : Set β) :
    (Sg.deleteEdges F).IsClusterable ↔ ∀ C, Sg.IsWeaklyNegCircle C → (C ∩ F).Nonempty := by
  rw [davis_isClusterable_iff]
  simp only [isWeaklyNegCircle_deleteEdges_iff, not_and, not_disjoint_iff_nonempty_inter]

private theorem partition_copy_rel_iff {u v : Set α} (P : Partition u) (h : u = v) (x y : α) :
    (P.copy h).Rel x y ↔ P.Rel x y :=
  exists_congr fun _ ↦ and_congr_left fun _ ↦ Partition.mem_copy_iff h

/-- **Hitting-set clustering lemma**: if an edge set `S` meets every weakly negative circle of `Sg`,
then there is a vertex partition `P` of `V(Sg.graph)` whose disagreeing edges all lie in `S`. -/
theorem exists_partition_disagreeSet_subset_of_forall_not_disjoint
    (hhit : ∀ C, Sg.IsWeaklyNegCircle C → (C ∩ S).Nonempty) :
    ∃ P : Partition V(Sg.graph), Sg.disagreeSet P ⊆ S := by
  obtain ⟨P₀, hP₀⟩ := (Sg.isClusterable_deleteEdges_iff S).mpr hhit
  let P : Partition V(Sg.graph) := P₀.copy (Graph.vertexSet_deleteEdges Sg.graph S)
  refine ⟨P, fun e heP ↦ ?_⟩
  by_contra heS
  obtain ⟨-, x, y, hxy, hdis⟩ := heP
  have hrel : P.Rel x y ↔ P₀.Rel x y :=
    partition_copy_rel_iff P₀ (Graph.vertexSet_deleteEdges Sg.graph S) x y
  have hxy_del : (Sg.deleteEdges S).graph.IsLink e x y := by
    rw [graph_deleteEdges, Graph.deleteEdges_isLink]
    exact ⟨hxy, heS⟩
  have he_del : e ∈ (Sg.deleteEdges S).disagreeSet P₀ :=
    (disagrees_of_isLink hxy_del).mpr (by simpa [sign_deleteEdges, hrel] using hdis)
  rw [((Sg.deleteEdges S).isClustering_def P₀).mp hP₀] at he_del
  exact notMem_empty e he_del

end Clustering

/-! ### Inclusterability Index, Packing Number, Circle Count, and Sandwich Bounds -/

section Invariants

variable {α : Type u} {β : Type v} {Sg : SignedGraph α β}

/-- The inclusterability index `Q(Sg)` of a signed multigraph: the minimum number of disagreeing
edges over all vertex partitions of `V(Sg.graph)`. -/
noncomputable def inclusterabilityIndex (Sg : SignedGraph α β) : ℕ :=
  sInf {(Sg.disagreeSet P).ncard | P : Partition V(Sg.graph)}

/-- Definitional unfolding of `SignedGraph.inclusterabilityIndex`. -/
theorem inclusterabilityIndex_def (Sg : SignedGraph α β) :
    Sg.inclusterabilityIndex = sInf {(Sg.disagreeSet P).ncard | P : Partition V(Sg.graph)} := rfl

/-- The weakly negative circle packing number `w(Sg)`: the maximum cardinality of a pairwise
edge-disjoint finite family of weakly negative circles of `Sg`. -/
noncomputable def weaklyNegPackingNum (Sg : SignedGraph α β) : ℕ :=
  sSup {n : ℕ | ∃ F : Finset (Set β),
    (∀ C ∈ F, Sg.IsWeaklyNegCircle C) ∧ (F : Set (Set β)).PairwiseDisjoint id ∧ F.card = n}

/-- Definitional unfolding of `SignedGraph.weaklyNegPackingNum`. -/
theorem weaklyNegPackingNum_def (Sg : SignedGraph α β) :
    Sg.weaklyNegPackingNum = sSup {n : ℕ | ∃ F : Finset (Set β),
      (∀ C ∈ F, Sg.IsWeaklyNegCircle C) ∧ (F : Set (Set β)).PairwiseDisjoint id ∧ F.card = n} :=
  rfl

/-- The weakly negative circle count `t(Sg)`: the cardinality of the set of all weakly negative
circles of `Sg`. -/
noncomputable def weaklyNegCircleCount (Sg : SignedGraph α β) : ℕ :=
  {C : Set β | Sg.IsWeaklyNegCircle C}.ncard

/-- Definitional unfolding of `SignedGraph.weaklyNegCircleCount`. -/
theorem weaklyNegCircleCount_def (Sg : SignedGraph α β) :
    Sg.weaklyNegCircleCount = {C : Set β | Sg.IsWeaklyNegCircle C}.ncard := rfl

/-- When `E(Sg.graph)` is finite, the set of weakly negative circles of `Sg` is finite. -/
theorem finite_weaklyNegCircleSet [Finite E(Sg.graph)] :
    {C : Set β | Sg.IsWeaklyNegCircle C}.Finite :=
  (Set.toFinite E(Sg.graph)).powerset.subset fun _ hC ↦ hC.subset_edgeSet

/-- When `E(Sg.graph)` is finite, the set of weakly negative circle packing sizes is bounded
above. -/
theorem bddAbove_weaklyNegPackingNum [Finite E(Sg.graph)] :
    BddAbove {n : ℕ | ∃ F : Finset (Set β),
      (∀ C ∈ F, Sg.IsWeaklyNegCircle C) ∧ (F : Set (Set β)).PairwiseDisjoint id ∧ F.card = n} := by
  refine ⟨Sg.weaklyNegCircleCount, ?_⟩
  rintro n ⟨F, hF, -, rfl⟩
  rw [← Set.ncard_coe_finset F, weaklyNegCircleCount_def]
  exact Set.ncard_le_ncard (fun C hCF ↦ hF C hCF) Sg.finite_weaklyNegCircleSet

/-- For every vertex partition `P`, `Sg.inclusterabilityIndex ≤ (Sg.disagreeSet P).ncard`. -/
theorem inclusterabilityIndex_le_ncard_disagreeSet (Sg : SignedGraph α β)
    (P : Partition V(Sg.graph)) :
    Sg.inclusterabilityIndex ≤ (Sg.disagreeSet P).ncard :=
  Nat.sInf_le ⟨P, rfl⟩

/-- The inclusterability index is attained by some optimal vertex partition of `V(Sg.graph)`. -/
theorem exists_optimal_clustering (Sg : SignedGraph α β) :
    ∃ P : Partition V(Sg.graph), (Sg.disagreeSet P).ncard = Sg.inclusterabilityIndex := by
  have hne : {(Sg.disagreeSet P).ncard | P : Partition V(Sg.graph)}.Nonempty :=
    ⟨(Sg.disagreeSet ⊤).ncard, ⊤, rfl⟩
  exact Nat.sInf_mem hne

/-- Every pairwise edge-disjoint finite family of weakly negative circles has cardinality at most
`Sg.weaklyNegPackingNum`. -/
theorem card_le_weaklyNegPackingNum [Finite E(Sg.graph)] {F : Finset (Set β)}
    (hF : ∀ C ∈ F, Sg.IsWeaklyNegCircle C) (hdisj : (F : Set (Set β)).PairwiseDisjoint id) :
    F.card ≤ Sg.weaklyNegPackingNum :=
  le_csSup Sg.bddAbove_weaklyNegPackingNum ⟨F, hF, hdisj, rfl⟩

/-- When `E(Sg.graph)` is finite, there exists a pairwise edge-disjoint family of weakly negative
circles attaining `Sg.weaklyNegPackingNum`. -/
theorem exists_maximal_weaklyNegPacking [Finite E(Sg.graph)] :
    ∃ F : Finset (Set β),
      (∀ C ∈ F, Sg.IsWeaklyNegCircle C) ∧ (F : Set (Set β)).PairwiseDisjoint id ∧
        F.card = Sg.weaklyNegPackingNum := by
  have hne : {n : ℕ | ∃ F : Finset (Set β),
      (∀ C ∈ F, Sg.IsWeaklyNegCircle C) ∧ (F : Set (Set β)).PairwiseDisjoint id ∧
        F.card = n}.Nonempty := ⟨0, ∅, by simp, by simp, rfl⟩
  exact Nat.sSup_mem hne Sg.bddAbove_weaklyNegPackingNum

/-- **Lower bound (`w ≤ Q`)**: when `E(Sg.graph)` is finite, the weakly negative circle packing
number is at most the inclusterability index. -/
theorem weaklyNegPackingNum_le_inclusterabilityIndex [Finite E(Sg.graph)] :
    Sg.weaklyNegPackingNum ≤ Sg.inclusterabilityIndex := by
  classical
  obtain ⟨F, hF, hdisj, hcard⟩ := Sg.exists_maximal_weaklyNegPacking
  obtain ⟨P, hP⟩ := Sg.exists_optimal_clustering
  have hpick : ∀ C : F, ∃ e, e ∈ C.val ∩ Sg.disagreeSet P :=
    fun C ↦ (hF C.val C.property).exists_mem_disagreeSet P
  let f : F → Sg.disagreeSet P := fun C ↦ ⟨(hpick C).choose, (hpick C).choose_spec.2⟩
  have hinj : Function.Injective f := by
    intro C₁ C₂ hfeq
    have he₁ : (hpick C₁).choose ∈ C₁.val := (hpick C₁).choose_spec.1
    have he₂ : (hpick C₂).choose ∈ C₂.val := (hpick C₂).choose_spec.1
    have hval : (hpick C₁).choose = (hpick C₂).choose := congrArg Subtype.val hfeq
    by_contra hne
    have hne' : C₁.val ≠ C₂.val := fun h ↦ hne (Subtype.ext h)
    exact disjoint_left.mp (hdisj C₁.property C₂.property hne') he₁ (hval ▸ he₂)
  have _ : Finite (Sg.disagreeSet P) := (Sg.finite_disagreeSet P).to_subtype
  have hle : Nat.card F ≤ Nat.card (Sg.disagreeSet P) := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq, hcard, hP] at hle
  exact hle

/-- **Upper bound (`Q ≤ t`)**: when `E(Sg.graph)` is finite, the inclusterability index is at most
the weakly negative circle count. -/
theorem inclusterabilityIndex_le_weaklyNegCircleCount [Finite E(Sg.graph)] :
    Sg.inclusterabilityIndex ≤ Sg.weaklyNegCircleCount := by
  classical
  let W : Set (Set β) := {C : Set β | Sg.IsWeaklyNegCircle C}
  have hWfin : W.Finite := Sg.finite_weaklyNegCircleSet
  let negEdge : W → β := fun C ↦ C.property.2.choose
  have hneg_mem : ∀ C : W, negEdge C ∈ C.val := fun C ↦ C.property.2.choose_spec.1.1
  let S : Set β := Set.range negEdge
  have hhit : ∀ C, Sg.IsWeaklyNegCircle C → (C ∩ S).Nonempty := fun C hC ↦
    ⟨negEdge ⟨C, hC⟩, hneg_mem ⟨C, hC⟩, ⟨⟨C, hC⟩, rfl⟩⟩
  obtain ⟨P, hP⟩ := Sg.exists_partition_disagreeSet_subset_of_forall_not_disjoint hhit
  have _ : Finite W := hWfin.to_subtype
  have hSfin : S.Finite := Set.finite_range negEdge
  calc
    Sg.inclusterabilityIndex ≤ (Sg.disagreeSet P).ncard :=
      Sg.inclusterabilityIndex_le_ncard_disagreeSet P
    _ ≤ S.ncard := Set.ncard_le_ncard hP hSfin
    _ ≤ W.ncard := by
      rw [show S = negEdge '' Set.univ by simp [S], ← Nat.card_coe_set_eq]
      exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans (by simp [Nat.card_coe_set_eq])
    _ = Sg.weaklyNegCircleCount := rfl

/-- **Packing--count bound (`w ≤ t`)**: when `E(Sg.graph)` is finite, the weakly negative circle
packing number is at most the weakly negative circle count. -/
theorem weaklyNegPackingNum_le_weaklyNegCircleCount [Finite E(Sg.graph)] :
    Sg.weaklyNegPackingNum ≤ Sg.weaklyNegCircleCount :=
  Sg.weaklyNegPackingNum_le_inclusterabilityIndex.trans
    Sg.inclusterabilityIndex_le_weaklyNegCircleCount

/-- When `E(Sg.graph)` is finite, `Sg` is clusterable if and only if
`Sg.inclusterabilityIndex = 0`. -/
theorem isClusterable_iff_inclusterabilityIndex_eq_zero [Finite E(Sg.graph)] :
    Sg.IsClusterable ↔ Sg.inclusterabilityIndex = 0 := by
  constructor
  · rintro ⟨P, hP⟩
    have hle := Sg.inclusterabilityIndex_le_ncard_disagreeSet P
    rw [(Sg.isClustering_def P).mp hP, Set.ncard_empty] at hle
    exact Nat.eq_zero_of_le_zero hle
  · intro hz
    obtain ⟨P, hP⟩ := Sg.exists_optimal_clustering
    have hcard : (Sg.disagreeSet P).ncard = 0 := hP.trans hz
    exact ⟨P, (Set.ncard_eq_zero (Sg.finite_disagreeSet P)).mp hcard⟩

/-- When `E(Sg.graph)` is finite, `Sg` is clusterable if and only if
`Sg.weaklyNegCircleCount = 0`. -/
theorem isClusterable_iff_weaklyNegCircleCount_eq_zero [Finite E(Sg.graph)] :
    Sg.IsClusterable ↔ Sg.weaklyNegCircleCount = 0 := by
  rw [davis_isClusterable_iff, weaklyNegCircleCount_def,
    Set.ncard_eq_zero Sg.finite_weaklyNegCircleSet, Set.eq_empty_iff_forall_notMem]
  rfl

/-- When `E(Sg.graph)` is finite, `Sg` is clusterable if and only if
`Sg.weaklyNegPackingNum = 0`. -/
theorem isClusterable_iff_weaklyNegPackingNum_eq_zero [Finite E(Sg.graph)] :
    Sg.IsClusterable ↔ Sg.weaklyNegPackingNum = 0 := by
  constructor
  · intro hcl
    have hQ := Sg.isClusterable_iff_inclusterabilityIndex_eq_zero.mp hcl
    have hw := Sg.weaklyNegPackingNum_le_inclusterabilityIndex
    omega
  · intro hw
    rw [davis_isClusterable_iff]
    intro C hC
    have h1 : ({C} : Finset (Set β)).card ≤ Sg.weaklyNegPackingNum :=
      Sg.card_le_weaklyNegPackingNum (by simpa) (by simp)
    rw [hw, Finset.card_singleton] at h1
    omega

/-- Placing all vertices in a single cluster shows
`Sg.inclusterabilityIndex ≤ Sg.negEdgeSet.ncard`. -/
theorem inclusterabilityIndex_le_ncard_negEdgeSet :
    Sg.inclusterabilityIndex ≤ Sg.negEdgeSet.ncard := by
  have hrel : ∀ {x y : α}, x ∈ V(Sg.graph) → y ∈ V(Sg.graph) →
      (⊤ : Partition V(Sg.graph)).Rel x y := fun {x y} hx hy ↦
    ⟨V(Sg.graph), (Partition.mem_top_iff).mpr ⟨rfl, Set.ne_empty_iff_nonempty.mpr ⟨x, hx⟩⟩, hx, hy⟩
  have hdis : Sg.disagreeSet (⊤ : Partition V(Sg.graph)) = Sg.negEdgeSet := by
    ext e
    simp only [mem_disagreeSet_iff, disagrees_def, mem_negEdgeSet_iff]
    constructor
    · rintro ⟨heE, x, y, hxy, hdis⟩
      exact ⟨heE, Graph.Sign.eq_neg_iff_ne_pos.mpr fun hp ↦
        hdis.mp hp (hrel hxy.left_mem hxy.right_mem)⟩
    · rintro ⟨heE, heneg⟩
      obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet heE
      exact ⟨heE, x, y, hxy, by simp [heneg, hrel hxy.left_mem hxy.right_mem]⟩
  exact hdis ▸ Sg.inclusterabilityIndex_le_ncard_disagreeSet ⊤

/-- When `Sg.graph` is loopless, placing each vertex in its own singleton cluster shows
`Sg.inclusterabilityIndex ≤ Sg.posEdgeSet.ncard`. -/
theorem inclusterabilityIndex_le_ncard_posEdgeSet [Sg.graph.Loopless] :
    Sg.inclusterabilityIndex ≤ Sg.posEdgeSet.ncard := by
  let P : Partition V(Sg.graph) := {
    parts := singleton '' V(Sg.graph)
    sSupIndep' := PairwiseDisjoint.sSupIndep <| by
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
      exact disjoint_singleton.mpr fun hxy ↦ hne (congrArg singleton hxy)
    bot_notMem' := by rintro ⟨x, -, hx⟩; exact (singleton_nonempty x).ne_empty hx
    sSup_eq' := by rw [sSup_eq_sUnion, sUnion_image]; ext x; simp }
  have hrel : ∀ x y, P.Rel x y ↔ x ∈ V(Sg.graph) ∧ x = y := fun x y ↦ by
    simp only [Partition.Rel, P]
    refine ⟨?_, fun ⟨hx, hxy⟩ ↦ ⟨{x}, ⟨x, hx, rfl⟩, rfl, hxy.symm⟩⟩
    rintro ⟨t, ⟨z, hz, rfl⟩, hxz, hyz⟩
    exact ⟨hxz ▸ hz, hxz.trans hyz.symm⟩
  have hdis : Sg.disagreeSet P = Sg.posEdgeSet := by
    ext e
    simp only [mem_disagreeSet_iff, disagrees_def, mem_posEdgeSet_iff, hrel]
    refine ⟨fun ⟨heE, x, y, hxy, hdis⟩ ↦ ⟨heE, hdis.mpr fun ⟨_, heq⟩ ↦ hxy.ne heq⟩,
      fun ⟨heE, hepos⟩ ↦ ?_⟩
    obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet heE
    exact ⟨heE, x, y, hxy, by simp [hepos, hxy.ne]⟩
  exact hdis ▸ Sg.inclusterabilityIndex_le_ncard_disagreeSet P

/-- If deleting a finite edge set `F` makes `Sg` clusterable, then `Sg.inclusterabilityIndex ≤
F.ncard`. -/
theorem inclusterabilityIndex_le_ncard_of_isClusterable_deleteEdges {F : Set β} (hFfin : F.Finite)
    (hcl : (Sg.deleteEdges F).IsClusterable) :
    Sg.inclusterabilityIndex ≤ F.ncard := by
  obtain ⟨P, hP⟩ := Sg.exists_partition_disagreeSet_subset_of_forall_not_disjoint
    ((Sg.isClusterable_deleteEdges_iff F).mp hcl)
  exact (Sg.inclusterabilityIndex_le_ncard_disagreeSet P).trans (Set.ncard_le_ncard hP hFfin)

end Invariants

/-! ### Concrete Signed-Graph Witnesses on the Triangle `K₃` -/

section ConcreteWitnesses

private def k3Graph : Graph (Fin 3) (Sym2 (Fin 3)) :=
  Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))

private theorem k3Graph_loopless : k3Graph.Loopless := ⟨fun e x hx ↦ by
  rw [← Graph.isLink_self_iff] at hx
  simp only [k3Graph, Graph.ofSimpleGraph_isLink] at hx
  exact (by simpa [hx.1] using hx.2 : x ≠ x) rfl⟩

private theorem mem_edgeSet_k3Graph_iff (e : Sym2 (Fin 3)) :
    e ∈ E(k3Graph) ↔ e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(0, 2) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [k3Graph, Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet,
      SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
    fin_cases a <;> fin_cases b <;> decide

private theorem isCircle_k3Graph_edgeSet : k3Graph.IsCircle E(k3Graph) := by
  have h01 : k3Graph.IsLink s(0, 1) 0 1 := by simp [k3Graph, Graph.ofSimpleGraph_isLink]
  have h12 : k3Graph.IsLink s(1, 2) 1 2 := by simp [k3Graph, Graph.ofSimpleGraph_isLink]
  have h20 : k3Graph.IsLink s(0, 2) 2 0 := by simp [k3Graph, Graph.ofSimpleGraph_isLink]
  let c : k3Graph.Walk 0 0 := Graph.Walk.cons s(0, 1) h01 (Graph.Walk.cons s(1, 2) h12 h20.toWalk)
  have hc : c.IsCycle := by
    rw [Graph.Walk.cons_isCycle_iff, Graph.Walk.isPath_cons]
    exact ⟨⟨h20.isPath_toWalk_iff.mpr (by decide), by simp⟩, by simp⟩
  have hcedges : {e | e ∈ c.edges} = E(k3Graph) := by
    ext e; simp [c, mem_edgeSet_k3Graph_iff]
  exact Graph.isCircle_iff_exists_isCycle.mpr ⟨0, by simp [k3Graph], c, hc, hcedges⟩

private theorem isCircle_k3Graph_iff (C : Set (Sym2 (Fin 3))) :
    k3Graph.IsCircle C ↔ C = E(k3Graph) := by
  refine ⟨fun hC ↦ ?_, fun hC ↦ hC ▸ isCircle_k3Graph_edgeSet⟩
  obtain ⟨u, -, c, hc, rfl⟩ := Graph.isCircle_iff_exists_isCycle.mp hC
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ v _ e₁ h₁ p =>
    obtain ⟨-, he₁p⟩ := (Graph.Walk.cons_isCycle_iff e₁ h₁ p).mp hc
    have hlen : 3 ≤ (Graph.Walk.cons e₁ h₁ p).length := by
      cases p with
      | nil => exact (k3Graph_loopless.not_isLoopAt e₁ u h₁).elim
      | @cons _ w _ e₂ h₂ q =>
        cases q with
        | nil =>
          have hlink1 : e₁ = s(u, v) := (by simpa [k3Graph, Graph.ofSimpleGraph_isLink] using h₁ :
            e₁ = s(u, v) ∧ _).1
          have hlink2 : e₂ = s(v, u) := (by simpa [k3Graph, Graph.ofSimpleGraph_isLink] using h₂ :
            e₂ = s(v, u) ∧ _).1
          exact (he₁p (by simp [hlink1.trans (Sym2.eq_swap.trans hlink2.symm)])).elim
        | cons _ _ _ => simp [Graph.Walk.length_cons]
    have hsub : {f | f ∈ (Graph.Walk.cons e₁ h₁ p).edges} ⊆ E(k3Graph) :=
      fun _ hf ↦ (Graph.Walk.cons e₁ h₁ p).edges_subset_edgeSet hf
    have hcard_c : {f | f ∈ (Graph.Walk.cons e₁ h₁ p).edges}.ncard =
        (Graph.Walk.cons e₁ h₁ p).length := by
      have hnodup : (Graph.Walk.cons e₁ h₁ p).edges.Nodup :=
        (Graph.Walk.isTrail_def _).mp hc.isTrail
      rw [show {f | f ∈ (Graph.Walk.cons e₁ h₁ p).edges} =
        ((Graph.Walk.cons e₁ h₁ p).edges.toFinset : Set (Sym2 (Fin 3))) by ext; simp]
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, Graph.Walk.length_edges]
    have hcard_E : E(k3Graph).ncard = 3 := by
      rw [show E(k3Graph) = {s(0, 1), s(1, 2), s(0, 2)} by ext e; simp [mem_edgeSet_k3Graph_iff]]
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
        Set.ncard_singleton]
    exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite E(k3Graph))

/-- A balanced signed triangle on `Fin 3` with one positive edge `s(0, 2)` and two negative edges
`s(0, 1)` and `s(1, 2)`. -/
def balancedTriangle : SignedGraph (Fin 3) (Sym2 (Fin 3)) where
  graph := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))
  sign e := if e = s(0, 2) then .pos else .neg

/-- `SignedGraph.balancedTriangle` is clusterable. -/
theorem isClusterable_balancedTriangle : balancedTriangle.IsClusterable := by
  rw [davis_isClusterable_iff]
  rintro C ⟨hC, e, -, huniq⟩
  have hCE : C = E(k3Graph) := (isCircle_k3Graph_iff C).mp hC
  have hs01 : s((0 : Fin 3), 1) ∈ C ∧ balancedTriangle.sign s(0, 1) = .neg := by
    rw [hCE, mem_edgeSet_k3Graph_iff]; exact ⟨Or.inl rfl, by simp [balancedTriangle]⟩
  have hs12 : s((1 : Fin 3), 2) ∈ C ∧ balancedTriangle.sign s(1, 2) = .neg := by
    rw [hCE, mem_edgeSet_k3Graph_iff]; exact ⟨Or.inr (Or.inl rfl), by simp [balancedTriangle]⟩
  exact (by decide : (s((0 : Fin 3), 1) : Sym2 (Fin 3)) ≠ s(1, 2))
    ((huniq s(0, 1) hs01).trans (huniq s(1, 2) hs12).symm)

/-- On `SignedGraph.balancedTriangle`, `w = 0`, `Q = 0`, and `t = 0`. -/
theorem balancedTriangle_invariants :
    balancedTriangle.weaklyNegPackingNum = 0 ∧
      balancedTriangle.inclusterabilityIndex = 0 ∧
      balancedTriangle.weaklyNegCircleCount = 0 :=
  ⟨balancedTriangle.isClusterable_iff_weaklyNegPackingNum_eq_zero.mp isClusterable_balancedTriangle,
    balancedTriangle.isClusterable_iff_inclusterabilityIndex_eq_zero.mp
      isClusterable_balancedTriangle,
    balancedTriangle.isClusterable_iff_weaklyNegCircleCount_eq_zero.mp
      isClusterable_balancedTriangle⟩

/-- A frustrated (weakly negative) signed triangle on `Fin 3` with two positive edges
`s(0, 1)`, `s(1, 2)` and one negative edge `s(0, 2)`. -/
def weaklyNegTriangle : SignedGraph (Fin 3) (Sym2 (Fin 3)) where
  graph := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))
  sign e := if e = s(0, 2) then .neg else .pos

private theorem isWeaklyNegCircle_weaklyNegTriangle_iff (C : Set (Sym2 (Fin 3))) :
    weaklyNegTriangle.IsWeaklyNegCircle C ↔ C = E(k3Graph) := by
  change (k3Graph.IsCircle C ∧ ∃! e, e ∈ C ∧ weaklyNegTriangle.sign e = .neg) ↔ C = E(k3Graph)
  rw [isCircle_k3Graph_iff]
  refine ⟨fun h ↦ h.1, fun hCE ↦ ⟨hCE, s(0, 2), ?_, ?_⟩⟩
  · dsimp only
    rw [hCE, mem_edgeSet_k3Graph_iff]
    exact ⟨Or.inr (Or.inr rfl), by simp [weaklyNegTriangle]⟩
  · rintro f ⟨-, hfneg⟩
    dsimp only [weaklyNegTriangle] at hfneg
    split_ifs at hfneg with hfe
    exact hfe

/-- `SignedGraph.weaklyNegTriangle` is not clusterable. -/
theorem not_isClusterable_weaklyNegTriangle : ¬ weaklyNegTriangle.IsClusterable := by
  rw [davis_isClusterable_iff]
  push Not
  exact ⟨E(k3Graph), (isWeaklyNegCircle_weaklyNegTriangle_iff E(k3Graph)).mpr rfl⟩

/-- On `SignedGraph.weaklyNegTriangle`, the packing number, inclusterability index, and weakly
negative circle count all equal `1`. -/
theorem weaklyNegTriangle_invariants :
    weaklyNegTriangle.weaklyNegPackingNum = 1 ∧
      weaklyNegTriangle.inclusterabilityIndex = 1 ∧
      weaklyNegTriangle.weaklyNegCircleCount = 1 := by
  have ht : weaklyNegTriangle.weaklyNegCircleCount = 1 := by
    rw [weaklyNegCircleCount_def]
    have hset : {C | weaklyNegTriangle.IsWeaklyNegCircle C} = {E(k3Graph)} := by
      ext C; exact isWeaklyNegCircle_weaklyNegTriangle_iff C
    rw [hset, Set.ncard_singleton]
  have hw_ge : 1 ≤ weaklyNegTriangle.weaklyNegPackingNum := by
    have hC : weaklyNegTriangle.IsWeaklyNegCircle E(k3Graph) :=
      (isWeaklyNegCircle_weaklyNegTriangle_iff E(k3Graph)).mpr rfl
    simpa using weaklyNegTriangle.card_le_weaklyNegPackingNum (F := {E(k3Graph)})
      (by simpa) (by simp)
  have hwQ : weaklyNegTriangle.weaklyNegPackingNum ≤ weaklyNegTriangle.inclusterabilityIndex :=
    weaklyNegTriangle.weaklyNegPackingNum_le_inclusterabilityIndex
  have hQt : weaklyNegTriangle.inclusterabilityIndex ≤ weaklyNegTriangle.weaklyNegCircleCount :=
    weaklyNegTriangle.inclusterabilityIndex_le_weaklyNegCircleCount
  omega

end ConcreteWitnesses

end SignedGraph
