/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.BoundedDepthTreewidth
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.Partitions

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Pre-Tree Decompositions and Exactness

This module develops rooted pre-tree decompositions, exact edges, pre-tree width and depth, and
their structural properties on exact paths and subtrees following Adler and Fluck (2024),
formalized over universe-polymorphic carrier types under standard Lean axioms:

1. **Connected bag fibers**: `SimpleGraph.PlacementCopRobber.connected_induce_bagFiber` lifts
   connectivity of a vertex subset $U \subseteq V(G)$ in a tree decomposition to the induced
   subtree of bags meeting $U$.
2. **Non-root leaves and node cone partitions**: `SimpleGraph.PlacementCopRobber.IsNonRootLeaf`,
   `SimpleGraph.PlacementCopRobber.IsNodeConePartition`,
   `SimpleGraph.PlacementCopRobber.nodePartBoundary`, and
   `SimpleGraph.PlacementCopRobber.nodeEdgePartition` model the outgoing edge-cone partitions at
   each node of a rooted tree and connect them to `SetPartition` and `partWidth`.
3. **Pre-tree decompositions, exactness, width, and depth**:
   `SimpleGraph.PlacementCopRobber.IsPreTreeDecomp`, `SimpleGraph.PlacementCopRobber.IsExactEdge`,
   `SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp`,
   `SimpleGraph.PlacementCopRobber.HasPreTdWidthLe`, `SimpleGraph.PlacementCopRobber.preTdWidth`,
   `SimpleGraph.PlacementCopRobber.preTdNodeDepth`, `SimpleGraph.PlacementCopRobber.preTdDepth`,
   and `SimpleGraph.PlacementCopRobber.HasPreTdDepthLe`.
4. **Exact paths, exact subtrees, and boundary connectivity**: cone antitonicity along exact
   paths, disjoint leaf-cone partitions on child-complete exact rooted subtrees, boundary
   connectivity, and the telescoping root-to-node depth identity on exact subtrees.

## Main declarations

* Connected bag fibers: `SimpleGraph.PlacementCopRobber.connected_induce_bagFiber`.
* Non-root leaves and rooted-tree neighborhoods:
  `SimpleGraph.PlacementCopRobber.IsNonRootLeaf`,
  `SimpleGraph.PlacementCopRobber.isNonRootLeaf_def`,
  `SimpleGraph.PlacementCopRobber.isNonRootLeaf_iff`,
  `SimpleGraph.PlacementCopRobber.not_isNonRootLeaf_root`,
  `SimpleGraph.PlacementCopRobber.IsNonRootLeaf.not_isChild`,
  `SimpleGraph.PlacementCopRobber.isNonRootLeaf_iff_forall_not_isChild`,
  `SimpleGraph.PlacementCopRobber.neighborSet_root_eq_children`,
  `SimpleGraph.PlacementCopRobber.neighborSet_eq_insert_treeParent`,
  `SimpleGraph.PlacementCopRobber.treeParent_notMem_children`,
  `SimpleGraph.PlacementCopRobber.IsNonRootLeaf.neighborSet_eq_singleton`.
* Node cone partitions and boundaries:
  `SimpleGraph.PlacementCopRobber.IsNodeConePartition`,
  `SimpleGraph.PlacementCopRobber.isNodeConePartition_def`,
  `SimpleGraph.PlacementCopRobber.isNodeConePartition_of_isNonRootLeaf`,
  `SimpleGraph.PlacementCopRobber.isNodeConePartition_of_not_isNonRootLeaf`,
  `SimpleGraph.PlacementCopRobber.IsNodeConePartition.cone_subset_edgeSet`,
  `SimpleGraph.PlacementCopRobber.IsNodeConePartition.pairwiseDisjoint`,
  `SimpleGraph.PlacementCopRobber.IsNodeConePartition.disjoint_of_adj_ne`,
  `SimpleGraph.PlacementCopRobber.IsNodeConePartition.biUnion_eq_of_not_isNonRootLeaf`,
  `SimpleGraph.PlacementCopRobber.nodePartBoundary`,
  `SimpleGraph.PlacementCopRobber.nodePartBoundary_def`,
  `SimpleGraph.PlacementCopRobber.nodePartBoundary_eq_biUnion`,
  `SimpleGraph.PlacementCopRobber.mem_nodePartBoundary_iff`,
  `SimpleGraph.PlacementCopRobber.nodePartBoundary_of_isNonRootLeaf`,
  `SimpleGraph.PlacementCopRobber.edgeBoundary_subset_nodePartBoundary`,
  `SimpleGraph.PlacementCopRobber.nodeEdgePartition`,
  `SimpleGraph.PlacementCopRobber.nodeEdgePartitionIdx`,
  `SimpleGraph.PlacementCopRobber.nodeEdgePartition_parts_idx`,
  `SimpleGraph.PlacementCopRobber.nodeEdgePartitionIdx_ne_of_ne`,
  `SimpleGraph.PlacementCopRobber.partBoundary_nodeEdgePartition`,
  `SimpleGraph.PlacementCopRobber.partWidth_nodeEdgePartition`,
  `SimpleGraph.PlacementCopRobber.partBoundary_extend_nodeEdgePartition`,
  `SimpleGraph.PlacementCopRobber.partWidth_extend_nodeEdgePartition`.
* Pre-tree decompositions, exactness, width, and depth:
  `SimpleGraph.PlacementCopRobber.IsPreTreeDecomp`,
  `SimpleGraph.PlacementCopRobber.IsPreTreeDecomp.nodePartBoundary_root_eq_empty`,
  `SimpleGraph.PlacementCopRobber.IsPreTreeDecomp.cone_subset_edgeSet`,
  `SimpleGraph.PlacementCopRobber.IsExactEdge`,
  `SimpleGraph.PlacementCopRobber.isExactEdge_def`,
  `SimpleGraph.PlacementCopRobber.isExactEdge_iff`,
  `SimpleGraph.PlacementCopRobber.IsExactEdge.symm`,
  `SimpleGraph.PlacementCopRobber.IsPreTreeDecomp.cone_eq_sdiff_of_isExactEdge`,
  `SimpleGraph.PlacementCopRobber.IsPreTreeDecomp.edgeBoundary_eq_of_isExactEdge`,
  `SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp`,
  `SimpleGraph.PlacementCopRobber.isExactPreTreeDecomp_def`,
  `SimpleGraph.PlacementCopRobber.isExactPreTreeDecomp_iff`,
  `SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp.isPreTreeDecomp`,
  `SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp.isExactEdge`,
  `SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp.bag_eq_nodePartBoundary`,
  `SimpleGraph.PlacementCopRobber.HasPreTdWidthLe`,
  `SimpleGraph.PlacementCopRobber.hasPreTdWidthLe_def`,
  `SimpleGraph.PlacementCopRobber.hasPreTdWidthLe_iff`,
  `SimpleGraph.PlacementCopRobber.preTdMaxBagSize`,
  `SimpleGraph.PlacementCopRobber.preTdMaxBagSize_def`,
  `SimpleGraph.PlacementCopRobber.preTdMaxBagSize_le_iff`,
  `SimpleGraph.PlacementCopRobber.preTdWidth`,
  `SimpleGraph.PlacementCopRobber.preTdWidth_def`,
  `SimpleGraph.PlacementCopRobber.preTdWidth_le_sub_one_iff_hasPreTdWidthLe`,
  `SimpleGraph.PlacementCopRobber.preTdNodeDepth`,
  `SimpleGraph.PlacementCopRobber.preTdNodeDepth_eq_sum`,
  `SimpleGraph.PlacementCopRobber.preTdNodeDepth_root`,
  `SimpleGraph.PlacementCopRobber.preTdNodeDepth_of_ne_root`,
  `SimpleGraph.PlacementCopRobber.preTdNodeDepth_of_isChild`,
  `SimpleGraph.PlacementCopRobber.preTdDepth`,
  `SimpleGraph.PlacementCopRobber.preTdDepth_def`,
  `SimpleGraph.PlacementCopRobber.HasPreTdDepthLe`,
  `SimpleGraph.PlacementCopRobber.hasPreTdDepthLe_def`,
  `SimpleGraph.PlacementCopRobber.hasPreTdDepthLe_iff`,
  `SimpleGraph.PlacementCopRobber.preTdDepth_le_iff`.
* Exact paths, exact subtrees, and boundary connectivity:
  `SimpleGraph.PlacementCopRobber.cone_subset_of_adj_ne_of_isExactEdge`,
  `SimpleGraph.PlacementCopRobber.exact_path_cones_antitone`,
  `SimpleGraph.PlacementCopRobber.cone_penultimate_subset_cone_snd_of_isPath`,
  `SimpleGraph.PlacementCopRobber.cone_adj_subset_cone_snd_of_isPath`,
  `SimpleGraph.PlacementCopRobber.subtreeLeaves`,
  `SimpleGraph.PlacementCopRobber.subtreeLeaves_def`,
  `SimpleGraph.PlacementCopRobber.mem_subtreeLeaves_iff`,
  `SimpleGraph.PlacementCopRobber.subtreeLeaves_univ`,
  `SimpleGraph.PlacementCopRobber.exact_subtree_leaf_cones_partition`,
  `SimpleGraph.PlacementCopRobber.exact_leaf_cones_partition`,
  `SimpleGraph.PlacementCopRobber.preconnected_induce_nodePartBoundary_of_exact_subtree`,
  `SimpleGraph.PlacementCopRobber.sum_nodePartBoundary_sdiff_eq_ncard_iUnion`,
  `SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp.preTdNodeDepth_eq_ncard_iUnion`.
-/

public section

namespace SimpleGraph.PlacementCopRobber

open Set SimpleGraph
open scoped Graph Sym2

/-! ### Connected subtrees of tree decompositions -/

/-- For a connected subset $U \subseteq V(G)$ and a tree decomposition $(T, X)$ of $G$, the
induced subgraph $T[\{t \mid U \cap X(t) \ne \emptyset\}]$ is connected. -/
theorem connected_induce_bagFiber {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {U : Set V} (hTD : G.IsTreeDecomposition T X)
    (hU : (G.induce U).Connected) : (T.induce {t : I | (U ∩ X t).Nonempty}).Connected := by
  have heq : {t : I | (U ∩ X t).Nonempty} = bagFiber X U := by
    ext t; simp [mem_bagFiber_iff, Set.inter_comm]
  rw [heq]; exact hTD.connected_bagFiber hU

/-! ### Non-root leaves and node cone partitions -/

/-- A vertex $t$ of a rooted tree $(T, r)$ is a non-root leaf if $t \ne r$ and it has no
children. -/
def IsNonRootLeaf {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r t : I) : Prop :=
  t ≠ r ∧ hT.children r t = ∅

/-- Unapplied definitional equality for `IsNonRootLeaf`. -/
theorem isNonRootLeaf_def {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r t : I) :
    IsNonRootLeaf hT r t = (t ≠ r ∧ hT.children r t = ∅) := by rfl

/-- Characterization of `IsNonRootLeaf`. -/
@[simp, grind =]
theorem isNonRootLeaf_iff {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r t : I} :
    IsNonRootLeaf hT r t ↔ t ≠ r ∧ hT.children r t = ∅ := by rfl

/-- The root $r$ is never a non-root leaf. -/
theorem not_isNonRootLeaf_root {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) :
    ¬ IsNonRootLeaf hT r r := fun h ↦ h.1 rfl

/-- A non-root leaf has no children in the rooted tree $(T, r)$. -/
theorem IsNonRootLeaf.not_isChild {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r t c : I}
    (h : IsNonRootLeaf hT r t) : ¬ hT.IsChild r t c := by
  rw [← hT.mem_children_iff, h.2]; exact notMem_empty c

/-- Characterization of `IsNonRootLeaf` in terms of `IsChild`. -/
theorem isNonRootLeaf_iff_forall_not_isChild {I : Type*} {T : SimpleGraph I} {hT : T.IsTree}
    {r t : I} : IsNonRootLeaf hT r t ↔ t ≠ r ∧ ∀ c : I, ¬ hT.IsChild r t c := by
  simp [isNonRootLeaf_iff, Set.eq_empty_iff_forall_notMem, hT.mem_children_iff]

/-- At the root $r$, `T.neighborSet r = hT.children r r`. -/
theorem neighborSet_root_eq_children {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) :
    T.neighborSet r = hT.children r r := by
  ext u; rw [mem_neighborSet, hT.adj_iff_isChild_or_isChild (o := r), hT.mem_children_iff]
  exact ⟨fun h ↦ h.elim id fun hc ↦ (hc.ne_root rfl).elim, Or.inl⟩

/-- For $t \ne r$, `T.neighborSet t = insert (hT.treeParent r t) (hT.children r t)`. -/
theorem neighborSet_eq_insert_treeParent {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {r t : I} (ht : t ≠ r) :
    T.neighborSet t = insert (hT.treeParent r t) (hT.children r t) := by
  ext u
  rw [mem_neighborSet, hT.adj_iff_isChild_or_isChild (o := r), mem_insert_iff,
    hT.mem_children_iff]
  exact ⟨fun h ↦ h.elim Or.inr fun hp ↦ Or.inl (hT.isAncestor_treeParent_of_isChild hp).symm,
    fun h ↦ h.elim (fun heq ↦ Or.inr (heq ▸ hT.isChild_treeParent ht)) Or.inl⟩

/-- The parent of $t \ne r$ is never a child of $t$. -/
theorem treeParent_notMem_children {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) {r t : I}
    (ht : t ≠ r) : hT.treeParent r t ∉ hT.children r t := by
  rw [hT.mem_children_iff]; intro hc
  have h1 := (hT.isChild_treeParent ht).vertexLength_eq; have h2 := hc.vertexLength_eq; omega

/-- The neighbor set of a non-root leaf $\ell$ is $\{p_\ell\}$. -/
theorem IsNonRootLeaf.neighborSet_eq_singleton {I : Type*} {T : SimpleGraph I} {hT : T.IsTree}
    {r ℓ : I} (hℓ : IsNonRootLeaf hT r ℓ) : T.neighborSet ℓ = {hT.treeParent r ℓ} := by
  rw [neighborSet_eq_insert_treeParent hT hℓ.1, hℓ.2, insert_empty_eq]

/-- Node-level cone partition condition at $t \in V(T)$: at a non-root leaf the parent cone is
contained in $E(H)$, and at any other node the outgoing cones over `T.neighborSet t` partition
$E(H)$. -/
def IsNodeConePartition {V β I : Type*} (H : Graph V β) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set β) (t : I) : Prop :=
  (IsNonRootLeaf hT r t → γ t (hT.treeParent r t) ⊆ E(H)) ∧
    (¬ IsNonRootLeaf hT r t →
      (∀ u ∈ T.neighborSet t, γ t u ⊆ E(H)) ∧
        (T.neighborSet t).PairwiseDisjoint (γ t) ∧
        (⋃ u ∈ T.neighborSet t, γ t u) = E(H))

/-- Unapplied definitional equality for `IsNodeConePartition`. -/
theorem isNodeConePartition_def {V β I : Type*} (H : Graph V β) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I) :
    IsNodeConePartition H hT r γ t =
      ((IsNonRootLeaf hT r t → γ t (hT.treeParent r t) ⊆ E(H)) ∧
        (¬ IsNonRootLeaf hT r t →
          (∀ u ∈ T.neighborSet t, γ t u ⊆ E(H)) ∧
            (T.neighborSet t).PairwiseDisjoint (γ t) ∧
            (⋃ u ∈ T.neighborSet t, γ t u) = E(H))) := by rfl

/-- Characterization of `IsNodeConePartition` at a non-root leaf. -/
@[grind =]
theorem isNodeConePartition_of_isNonRootLeaf {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I} (ht : IsNonRootLeaf hT r t) :
    IsNodeConePartition H hT r γ t ↔ γ t (hT.treeParent r t) ⊆ E(H) :=
  ⟨fun h ↦ h.1 ht, fun h ↦ ⟨fun _ ↦ h, fun hn ↦ (hn ht).elim⟩⟩

/-- Characterization of `IsNodeConePartition` at a node that is not a non-root leaf. -/
@[grind =]
theorem isNodeConePartition_of_not_isNonRootLeaf {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I}
    (ht : ¬ IsNonRootLeaf hT r t) :
    IsNodeConePartition H hT r γ t ↔
      (∀ u ∈ T.neighborSet t, γ t u ⊆ E(H)) ∧
        (T.neighborSet t).PairwiseDisjoint (γ t) ∧
        (⋃ u ∈ T.neighborSet t, γ t u) = E(H) :=
  ⟨fun h ↦ h.2 ht, fun h ↦ ⟨fun hl ↦ (ht hl).elim, fun _ ↦ h⟩⟩

/-- Under `IsNodeConePartition`, every outgoing cone $\gamma(t, u)$ lies in $E(H)$. -/
theorem IsNodeConePartition.cone_subset_edgeSet {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t u : I}
    (hp : IsNodeConePartition H hT r γ t) (hadj : T.Adj t u) : γ t u ⊆ E(H) := by
  classical
  by_cases hleaf : IsNonRootLeaf hT r t
  · have hu : u ∈ T.neighborSet t := hadj
    rw [hleaf.neighborSet_eq_singleton, mem_singleton_iff] at hu
    exact hu ▸ hp.1 hleaf
  · exact (hp.2 hleaf).1 u hadj

/-- Under `IsNodeConePartition`, outgoing cones over `T.neighborSet t` are pairwise disjoint. -/
theorem IsNodeConePartition.pairwiseDisjoint {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I}
    (hp : IsNodeConePartition H hT r γ t) : (T.neighborSet t).PairwiseDisjoint (γ t) := by
  classical
  by_cases hleaf : IsNonRootLeaf hT r t
  · rw [hleaf.neighborSet_eq_singleton]; exact pairwiseDisjoint_singleton _ _
  · exact (hp.2 hleaf).2.1

/-- Under `IsNodeConePartition`, outgoing cones to distinct neighbors of $t$ are disjoint. -/
theorem IsNodeConePartition.disjoint_of_adj_ne {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t u v : I}
    (hp : IsNodeConePartition H hT r γ t) (hu : T.Adj t u) (hv : T.Adj t v) (hne : u ≠ v) :
    Disjoint (γ t u) (γ t v) := hp.pairwiseDisjoint hu hv hne

/-- At a node that is not a non-root leaf, the outgoing cones cover $E(H)$. -/
theorem IsNodeConePartition.biUnion_eq_of_not_isNonRootLeaf {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I}
    (hp : IsNodeConePartition H hT r γ t) (ht : ¬ IsNonRootLeaf hT r t) :
    (⋃ u ∈ T.neighborSet t, γ t u) = E(H) := (hp.2 ht).2.2

/-- The vertex boundary $\delta(\pi_t)$ of the node partition $\pi_t$ at $t \in V(T)$. -/
def nodePartBoundary {V β I : Type*} (H : Graph V β) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set β) (t : I) : Set V :=
  {v : V | (IsNonRootLeaf hT r t ∧ v ∈ edgeBoundary H (γ t (hT.treeParent r t))) ∨
    (¬ IsNonRootLeaf hT r t ∧ ∃ u ∈ T.neighborSet t, v ∈ edgeBoundary H (γ t u))}

/-- Unapplied definitional equality for `nodePartBoundary`. -/
theorem nodePartBoundary_def {V β I : Type*} (H : Graph V β) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (γ : I → I → Set β) (t : I) :
    nodePartBoundary H hT r γ t =
      {v : V | (IsNonRootLeaf hT r t ∧ v ∈ edgeBoundary H (γ t (hT.treeParent r t))) ∨
        (¬ IsNonRootLeaf hT r t ∧ ∃ u ∈ T.neighborSet t, v ∈ edgeBoundary H (γ t u))} := by rfl

/-- At every node $t$, `nodePartBoundary H hT r γ t = ⋃ u ∈ T.neighborSet t, δ_H(γ t u)`. -/
theorem nodePartBoundary_eq_biUnion {V β I : Type*} (H : Graph V β) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I) :
    nodePartBoundary H hT r γ t = ⋃ u ∈ T.neighborSet t, edgeBoundary H (γ t u) := by
  classical
  ext v
  by_cases hleaf : IsNonRootLeaf hT r t
  · rw [nodePartBoundary_def, hleaf.neighborSet_eq_singleton, biUnion_singleton]
    exact ⟨fun h ↦ h.elim And.right fun hn ↦ (hn.1 hleaf).elim, fun hv ↦ Or.inl ⟨hleaf, hv⟩⟩
  · rw [nodePartBoundary_def]; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨fun h ↦ h.elim (fun hl ↦ (hleaf hl.1).elim) And.right, fun hv ↦ Or.inr ⟨hleaf, hv⟩⟩

/-- Membership characterization for `nodePartBoundary`. -/
@[simp, grind =]
theorem mem_nodePartBoundary_iff {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I} {v : V} :
    v ∈ nodePartBoundary H hT r γ t ↔ ∃ u, T.Adj t u ∧ v ∈ edgeBoundary H (γ t u) := by
  rw [nodePartBoundary_eq_biUnion]; simp [mem_neighborSet]

/-- At a non-root leaf, `nodePartBoundary` reduces to the edge boundary of its parent cone. -/
@[grind =]
theorem nodePartBoundary_of_isNonRootLeaf {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I} (ht : IsNonRootLeaf hT r t) :
    nodePartBoundary H hT r γ t = edgeBoundary H (γ t (hT.treeParent r t)) := by
  rw [nodePartBoundary_eq_biUnion, ht.neighborSet_eq_singleton, biUnion_singleton]

/-- Every neighbor cone boundary at $t$ is contained in `nodePartBoundary H hT r γ t`. -/
theorem edgeBoundary_subset_nodePartBoundary {V β I : Type*} (H : Graph V β) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (γ : I → I → Set β) {t u : I} (hadj : T.Adj t u) :
    edgeBoundary H (γ t u) ⊆ nodePartBoundary H hT r γ t :=
  fun _ hv ↦ mem_nodePartBoundary_iff.mpr ⟨u, hadj, hv⟩

private theorem nodeEdgePartition_pairwise {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I} (hp : IsNodeConePartition H hT r γ t) :
    Pairwise fun a b : T.neighborSet t ↦ Disjoint (γ t a.val) (γ t b.val) :=
  fun a b hab ↦ hp.pairwiseDisjoint a.property b.property (Subtype.coe_ne_coe.mpr hab)

private theorem nodeEdgePartition_iUnion {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {γ : I → I → Set β} {t : I} (hp : IsNodeConePartition H hT r γ t)
    (hleaf : ¬ IsNonRootLeaf hT r t) : (⋃ w : T.neighborSet t, γ t w.val) = E(H) := by
  rw [← hp.biUnion_eq_of_not_isNonRootLeaf hleaf]; ext e; simp

/-- Concrete `SetPartition E(H)` witness $\pi_t$ at node $t$ on a finite tree. -/
noncomputable def nodeEdgePartition {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) : SetPartition E(H) := by
  classical
  exact if hleaf : IsNonRootLeaf hT r t then
    SetPartition.twoParts E(H) (γ t (hT.treeParent r t))
      ((isNodeConePartition_of_isNonRootLeaf hleaf).mp hp)
  else
    let _ : Fintype (T.neighborSet t) := Fintype.ofFinite _
    SetPartition.ofFintype (fun u : T.neighborSet t ↦ γ t u.val)
      (nodeEdgePartition_pairwise hp) (nodeEdgePartition_iUnion hp hleaf)

/-- Index in `nodeEdgePartition` corresponding to a neighbor $u$ of $t$. -/
noncomputable def nodeEdgePartitionIdx {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) {u : I} (hadj : T.Adj t u) :
    Fin (nodeEdgePartition H hT r γ t hp).size := by
  classical
  exact if hleaf : IsNonRootLeaf hT r t then
    Fin.cast (by unfold nodeEdgePartition; rw [dite_eq_left hleaf]) (0 : Fin _)
  else
    let _ : Fintype (T.neighborSet t) := Fintype.ofFinite _
    Fin.cast (by unfold nodeEdgePartition; rw [dite_eq_right hleaf])
      (SetPartition.ofFintypeEquiv (fun w : T.neighborSet t ↦ γ t w.val)
        (nodeEdgePartition_pairwise hp) (nodeEdgePartition_iUnion hp hleaf) ⟨u, hadj⟩)

private theorem nodeEdgePartition_eq_twoParts {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) (hleaf : IsNonRootLeaf hT r t) :
    nodeEdgePartition H hT r γ t hp =
      SetPartition.twoParts E(H) (γ t (hT.treeParent r t))
        ((isNodeConePartition_of_isNonRootLeaf hleaf).mp hp) := by
  unfold nodeEdgePartition; exact dite_eq_left hleaf

private theorem cast_parts_eq {α : Type*} {A : Set α} {P Q : SetPartition A} (h : P = Q)
    (i : Fin Q.size) : P.parts (Fin.cast (congrArg SetPartition.size h.symm) i) = Q.parts i := by
  subst h; rfl

/-- Evaluating `nodeEdgePartition` at `nodeEdgePartitionIdx` recovers the cone $\gamma(t, u)$. -/
@[simp, grind =]
theorem nodeEdgePartition_parts_idx {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) {u : I} (hadj : T.Adj t u) :
    (nodeEdgePartition H hT r γ t hp).parts
        (nodeEdgePartitionIdx H hT r γ t hp hadj) = γ t u := by
  classical
  by_cases hleaf : IsNonRootLeaf hT r t
  · have hu : u = hT.treeParent r t := by
      have hm : u ∈ T.neighborSet t := hadj
      rwa [hleaf.neighborSet_eq_singleton, mem_singleton_iff] at hm
    subst hu
    have hEq := nodeEdgePartition_eq_twoParts H hT r γ t hp hleaf
    unfold nodeEdgePartitionIdx; rw [dite_eq_left hleaf]
    exact (cast_parts_eq hEq 0).trans (SetPartition.twoParts_parts_zero _ _ _)
  · let _ : Fintype (T.neighborSet t) := Fintype.ofFinite _
    have hEq : nodeEdgePartition H hT r γ t hp = SetPartition.ofFintype
        (fun w : T.neighborSet t ↦ γ t w.val) (nodeEdgePartition_pairwise hp)
        (nodeEdgePartition_iUnion hp hleaf) := by
      unfold nodeEdgePartition; exact dite_eq_right hleaf
    unfold nodeEdgePartitionIdx; rw [dite_eq_right hleaf]
    exact (cast_parts_eq hEq _).trans
      (SetPartition.ofFintype_parts_equiv (fun w : T.neighborSet t ↦ γ t w.val)
        (nodeEdgePartition_pairwise hp) (nodeEdgePartition_iUnion hp hleaf) ⟨u, hadj⟩)

/-- Distinct neighbors $u \ne w$ of $t$ receive distinct indices in `nodeEdgePartition`. -/
theorem nodeEdgePartitionIdx_ne_of_ne {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) {u w : I} (hadj_u : T.Adj t u) (hadj_w : T.Adj t w)
    (hne : u ≠ w) :
    nodeEdgePartitionIdx H hT r γ t hp hadj_u ≠ nodeEdgePartitionIdx H hT r γ t hp hadj_w := by
  classical
  by_cases hleaf : IsNonRootLeaf hT r t
  · have hm1 : u ∈ T.neighborSet t := hadj_u
    have hm2 : w ∈ T.neighborSet t := hadj_w
    rw [hleaf.neighborSet_eq_singleton, mem_singleton_iff] at hm1 hm2
    exact (hne (hm1.trans hm2.symm)).elim
  · let _ : Fintype (T.neighborSet t) := Fintype.ofFinite _
    let f : T.neighborSet t → Set β := fun z ↦ γ t z.val
    have hdisj := nodeEdgePartition_pairwise hp
    have hunion := nodeEdgePartition_iUnion hp hleaf
    have hP : nodeEdgePartition H hT r γ t hp = SetPartition.ofFintype f hdisj hunion := by
      unfold nodeEdgePartition; exact dite_eq_right hleaf
    have hidx : ∀ {z : I} (hz : T.Adj t z),
        Fin.cast (congrArg SetPartition.size hP) (nodeEdgePartitionIdx H hT r γ t hp hz) =
          SetPartition.ofFintypeEquiv f hdisj hunion ⟨z, hz⟩ := by
      intro z hz; unfold nodeEdgePartitionIdx; rw [dite_eq_right hleaf]; rfl
    intro heq
    have hc := congrArg (Fin.cast (congrArg SetPartition.size hP)) heq
    rw [hidx hadj_u, hidx hadj_w] at hc
    exact hne (Subtype.mk.inj ((SetPartition.ofFintypeEquiv f hdisj hunion).injective hc))

/-- The partition boundary of `nodeEdgePartition` coincides with `nodePartBoundary`. -/
@[simp, grind =]
theorem partBoundary_nodeEdgePartition {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) :
    partBoundary H (nodeEdgePartition H hT r γ t hp) = nodePartBoundary H hT r γ t := by
  classical
  by_cases hleaf : IsNonRootLeaf hT r t
  · rw [nodeEdgePartition_eq_twoParts H hT r γ t hp hleaf, partBoundary_twoParts,
      nodePartBoundary_of_isNonRootLeaf hleaf]
  · let _ : Fintype (T.neighborSet t) := Fintype.ofFinite _
    have hEq : nodeEdgePartition H hT r γ t hp = SetPartition.ofFintype
        (fun w : T.neighborSet t ↦ γ t w.val) (nodeEdgePartition_pairwise hp)
        (nodeEdgePartition_iUnion hp hleaf) := by
      unfold nodeEdgePartition; exact dite_eq_right hleaf
    rw [hEq, partBoundary_ofFintype, nodePartBoundary_eq_biUnion]; ext v; simp

/-- The partition width of `nodeEdgePartition` equals `(nodePartBoundary H hT r γ t).ncard`. -/
@[grind =]
theorem partWidth_nodeEdgePartition {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) (γ : I → I → Set β) (t : I)
    (hp : IsNodeConePartition H hT r γ t) :
    partWidth H (nodeEdgePartition H hT r γ t hp) = (nodePartBoundary H hT r γ t).ncard := by
  rw [partWidth_apply, partBoundary_nodeEdgePartition]

/-- Extending `nodeEdgePartition` at neighbor $u$ by $F$ gives `nodePartBoundary H hT r γ' t`. -/
theorem partBoundary_extend_nodeEdgePartition {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) {γ γ' : I → I → Set β} {t u : I}
    (hp : IsNodeConePartition H hT r γ t) (hadj : T.Adj t u) (F : Set β)
    (hu : γ' t u = (γ t u ∪ F) ∩ E(H))
    (hne : ∀ w, T.Adj t w → w ≠ u → γ' t w = γ t w \ F) :
    partBoundary H
        ((nodeEdgePartition H hT r γ t hp).extend
          (nodeEdgePartitionIdx H hT r γ t hp hadj) F) =
      nodePartBoundary H hT r γ' t := by
  classical
  by_cases hleaf : IsNonRootLeaf hT r t
  · have hu_eq : u = hT.treeParent r t := by
      have hm : u ∈ T.neighborSet t := hadj
      rwa [hleaf.neighborSet_eq_singleton, mem_singleton_iff] at hm
    subst hu_eq
    have hsize : ((nodeEdgePartition H hT r γ t hp).extend
        (nodeEdgePartitionIdx H hT r γ t hp hadj) F).size = 2 := by
      rw [SetPartition.extend_size, nodeEdgePartition_eq_twoParts H hT r γ t hp hleaf,
        SetPartition.twoParts_size]
    rw [partBoundary_eq_edgeBoundary_of_size_eq_two H _ hsize
        (nodeEdgePartitionIdx H hT r γ t hp hadj),
      SetPartition.extend_parts_self, nodeEdgePartition_parts_idx, ← hu,
      nodePartBoundary_of_isNonRootLeaf hleaf]
  · let _ : Fintype (T.neighborSet t) := Fintype.ofFinite _
    let f : T.neighborSet t → Set β := fun w ↦ γ t w.val
    have hdisj := nodeEdgePartition_pairwise hp
    have hunion := nodeEdgePartition_iUnion hp hleaf
    have hP : nodeEdgePartition H hT r γ t hp = SetPartition.ofFintype f hdisj hunion := by
      unfold nodeEdgePartition; exact dite_eq_right hleaf
    have hidx : ∀ {w : I} (hw : T.Adj t w),
        Fin.cast (congrArg SetPartition.size hP) (nodeEdgePartitionIdx H hT r γ t hp hw) =
          SetPartition.ofFintypeEquiv f hdisj hunion ⟨w, hw⟩ := by
      intro w hw; unfold nodeEdgePartitionIdx; rw [dite_eq_right hleaf]; rfl
    have hstep : ∀ w (hw : T.Adj t w),
        ((nodeEdgePartition H hT r γ t hp).extend
          (nodeEdgePartitionIdx H hT r γ t hp hadj) F).parts
          (nodeEdgePartitionIdx H hT r γ t hp hw) = γ' t w := by
      intro w hw
      by_cases hwu : w = u
      · subst hwu; rw [SetPartition.extend_parts_self, nodeEdgePartition_parts_idx, hu]
      · have hne_idx : nodeEdgePartitionIdx H hT r γ t hp hw ≠
            nodeEdgePartitionIdx H hT r γ t hp hadj := by
          intro heq
          have hc := congrArg (Fin.cast (congrArg SetPartition.size hP)) heq
          rw [hidx hw, hidx hadj] at hc
          exact hwu (Subtype.mk.inj ((SetPartition.ofFintypeEquiv f hdisj hunion).injective hc))
        rw [SetPartition.extend_parts_ne _ _ _ _ hne_idx,
          nodeEdgePartition_parts_idx, hne w hw hwu]
    rw [partBoundary_def, nodePartBoundary_eq_biUnion]
    ext v; simp only [mem_iUnion, mem_neighborSet]
    refine ⟨fun ⟨i, hv⟩ ↦ ?_, fun ⟨w, hw, hv⟩ ↦
      ⟨nodeEdgePartitionIdx H hT r γ t hp hw, by rwa [hstep w hw]⟩⟩
    let w : T.neighborSet t := (SetPartition.ofFintypeEquiv f hdisj hunion).symm
      (Fin.cast (congrArg SetPartition.size hP) i)
    have hi : nodeEdgePartitionIdx H hT r γ t hp w.property = i := by
      apply Fin.cast_injective (congrArg SetPartition.size hP)
      rw [hidx w.property]; exact (SetPartition.ofFintypeEquiv f hdisj hunion).apply_symm_apply _
    exact ⟨w.val, w.property, by rwa [← hi, hstep w.val w.property] at hv⟩

/-- Extending `nodeEdgePartition` at neighbor $u$ by $F$ gives partition width equal to
`(nodePartBoundary H hT r γ' t).ncard`. -/
theorem partWidth_extend_nodeEdgePartition {V β I : Type*} [Finite I] (H : Graph V β)
    {T : SimpleGraph I} (hT : T.IsTree) (r : I) {γ γ' : I → I → Set β} {t u : I}
    (hp : IsNodeConePartition H hT r γ t) (hadj : T.Adj t u) (F : Set β)
    (hu : γ' t u = (γ t u ∪ F) ∩ E(H))
    (hne : ∀ w, T.Adj t w → w ≠ u → γ' t w = γ t w \ F) :
    partWidth H
        ((nodeEdgePartition H hT r γ t hp).extend
          (nodeEdgePartitionIdx H hT r γ t hp hadj) F) =
      (nodePartBoundary H hT r γ' t).ncard := by
  rw [partWidth_apply, partBoundary_extend_nodeEdgePartition H hT r hp hadj F hu hne]

/-! ### Pre-tree decompositions, exactness, width, and depth -/

/-- A rooted pre-tree decomposition $(T, r, \beta, \gamma)$ of $H$ satisfying `(PT1)`–`(PT4)`. -/
structure IsPreTreeDecomp {V β I : Type*} (H : Graph V β) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (β_bag : I → Set V) (γ : I → I → Set β) : Prop where
  /-- `(PT1)` Root bag is empty. -/
  bag_root : β_bag r = ∅
  /-- `(PT1)` Every connected component $C$ of $H$ appears as $\gamma(r, c) = E(C)$ at some child
  $c$ of $r$. -/
  root_comp : ∀ C : H.ConnectedComponent, ∃ c : I, hT.IsChild r r c ∧ γ r c = E(C.val)
  /-- `(PT2)` For every non-root leaf $\ell$ with parent $p$, $|\gamma(p, \ell)| \le 1$. -/
  leaf_cone_le_one : ∀ ℓ : I, IsNonRootLeaf hT r ℓ →
    (γ (hT.treeParent r ℓ) ℓ).ncard ≤ 1 ∧ (γ (hT.treeParent r ℓ) ℓ).Finite
  /-- `(PT3)` At every node $t$, $\pi_t$ is a partition of $E(H)$. -/
  node_partition : ∀ t : I, IsNodeConePartition H hT r γ t
  /-- `(PT3)` At every node $t$, $\delta(\pi_t) \subseteq \beta(t)$. -/
  boundary_subset : ∀ t : I, nodePartBoundary H hT r γ t ⊆ β_bag t
  /-- `(PT4)` Opposite cones on every tree edge are disjoint. -/
  edge_disjoint : ∀ s t : I, T.Adj s t → Disjoint (γ s t) (γ t s)

/-- In a pre-tree decomposition, the root node boundary is empty. -/
theorem IsPreTreeDecomp.nodePartBoundary_root_eq_empty {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) : nodePartBoundary H hT r γ r = ∅ :=
  Set.eq_empty_of_subset (hP.boundary_subset r) hP.bag_root

/-- In a pre-tree decomposition, every edge cone $\gamma(s, t)$ lies in $E(H)$. -/
theorem IsPreTreeDecomp.cone_subset_edgeSet {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {s t : I} (hadj : T.Adj s t) : γ s t ⊆ E(H) :=
  (hP.node_partition s).cone_subset_edgeSet hadj

/-- An edge $st \in E(T)$ is *exact* if $\gamma(s, t) \cup \gamma(t, s) = E(H)$. -/
def IsExactEdge {V β I : Type*} (H : Graph V β) (γ : I → I → Set β) (s t : I) : Prop :=
  γ s t ∪ γ t s = E(H)

/-- Unapplied definitional equality for `IsExactEdge`. -/
theorem isExactEdge_def {V β I : Type*} (H : Graph V β) (γ : I → I → Set β) (s t : I) :
    IsExactEdge H γ s t = (γ s t ∪ γ t s = E(H)) := by rfl

/-- Characterization of `IsExactEdge`. -/
@[simp, grind =]
theorem isExactEdge_iff {V β I : Type*} {H : Graph V β} {γ : I → I → Set β} {s t : I} :
    IsExactEdge H γ s t ↔ γ s t ∪ γ t s = E(H) := by rfl

/-- Exactness of an edge is symmetric in its endpoints. -/
theorem IsExactEdge.symm {V β I : Type*} {H : Graph V β} {γ : I → I → Set β} {s t : I}
    (h : IsExactEdge H γ s t) : IsExactEdge H γ t s := by
  rw [isExactEdge_iff, union_comm]; exact isExactEdge_iff.mp h

/-- Along an exact edge $st$, the reverse cone $\gamma(t, s)$ is the complement
$E(H) \setminus \gamma(s, t)$. -/
theorem IsPreTreeDecomp.cone_eq_sdiff_of_isExactEdge {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {s t : I} (hadj : T.Adj s t)
    (hex : IsExactEdge H γ s t) : γ t s = E(H) \ γ s t := by
  have hdisj := hP.edge_disjoint s t hadj
  ext e; rw [mem_sdiff, ← isExactEdge_iff.mp hex, mem_union]
  exact ⟨fun hts ↦ ⟨Or.inr hts, Set.disjoint_right.mp hdisj hts⟩,
    fun ⟨hu, hns⟩ ↦ hu.resolve_left hns⟩

/-- Opposite cones on an exact edge have equal edge boundaries. -/
theorem IsPreTreeDecomp.edgeBoundary_eq_of_isExactEdge {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {s t : I} (hadj : T.Adj s t)
    (hex : IsExactEdge H γ s t) : edgeBoundary H (γ s t) = edgeBoundary H (γ t s) := by
  rw [hP.cone_eq_sdiff_of_isExactEdge hadj hex, edgeBoundary_sdiff_self]

/-- A pre-tree decomposition is *exact* if every edge is exact and $\beta(t) = \delta(\pi_t)$
for all $t$. -/
def IsExactPreTreeDecomp {V β I : Type*} (H : Graph V β) {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (β_bag : I → Set V) (γ : I → I → Set β) : Prop :=
  IsPreTreeDecomp H hT r β_bag γ ∧
    (∀ s t : I, T.Adj s t → IsExactEdge H γ s t) ∧
    (∀ t : I, β_bag t = nodePartBoundary H hT r γ t)

/-- Unapplied definitional equality for `IsExactPreTreeDecomp`. -/
theorem isExactPreTreeDecomp_def {V β I : Type*} (H : Graph V β) {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (β_bag : I → Set V) (γ : I → I → Set β) :
    IsExactPreTreeDecomp H hT r β_bag γ =
      (IsPreTreeDecomp H hT r β_bag γ ∧
        (∀ s t : I, T.Adj s t → IsExactEdge H γ s t) ∧
        (∀ t : I, β_bag t = nodePartBoundary H hT r γ t)) := by rfl

/-- Characterization of `IsExactPreTreeDecomp`. -/
@[simp, grind =]
theorem isExactPreTreeDecomp_iff {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β} :
    IsExactPreTreeDecomp H hT r β_bag γ ↔
      IsPreTreeDecomp H hT r β_bag γ ∧
        (∀ s t : I, T.Adj s t → IsExactEdge H γ s t) ∧
        (∀ t : I, β_bag t = nodePartBoundary H hT r γ t) := by rfl

/-- Every exact pre-tree decomposition is a pre-tree decomposition. -/
theorem IsExactPreTreeDecomp.isPreTreeDecomp {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (h : IsExactPreTreeDecomp H hT r β_bag γ) : IsPreTreeDecomp H hT r β_bag γ := h.1

/-- Every tree edge in an exact pre-tree decomposition is exact. -/
theorem IsExactPreTreeDecomp.isExactEdge {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (h : IsExactPreTreeDecomp H hT r β_bag γ) {s t : I} (hadj : T.Adj s t) :
    IsExactEdge H γ s t := h.2.1 s t hadj

/-- Every bag in an exact pre-tree decomposition equals the node partition boundary. -/
theorem IsExactPreTreeDecomp.bag_eq_nodePartBoundary {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (h : IsExactPreTreeDecomp H hT r β_bag γ) (t : I) :
    β_bag t = nodePartBoundary H hT r γ t := h.2.2 t

/-- Bag-size bound $\max_t |\beta(t)| \le k$ (width $\le k - 1$). -/
def HasPreTdWidthLe {I V : Type*} (β_bag : I → Set V) (k : ℕ) : Prop :=
  ∀ t : I, (β_bag t).Finite ∧ (β_bag t).ncard ≤ k

/-- Unapplied definitional equality for `HasPreTdWidthLe`. -/
theorem hasPreTdWidthLe_def {I V : Type*} (β_bag : I → Set V) (k : ℕ) :
    HasPreTdWidthLe β_bag k = (∀ t : I, (β_bag t).Finite ∧ (β_bag t).ncard ≤ k) := by rfl

/-- Characterization of `HasPreTdWidthLe`. -/
@[simp, grind =]
theorem hasPreTdWidthLe_iff {I V : Type*} {β_bag : I → Set V} {k : ℕ} :
    HasPreTdWidthLe β_bag k ↔ ∀ t : I, (β_bag t).Finite ∧ (β_bag t).ncard ≤ k := by rfl

/-- Maximum bag size $\max_{t \in V(T)} |\beta(t)|$. -/
noncomputable def preTdMaxBagSize {I V : Type*} (β_bag : I → Set V) : ℕ :=
  ⨆ t : I, (β_bag t).ncard

/-- Unapplied definitional equality for `preTdMaxBagSize`. -/
theorem preTdMaxBagSize_def {I V : Type*} (β_bag : I → Set V) :
    preTdMaxBagSize β_bag = ⨆ t : I, (β_bag t).ncard := by rfl

/-- On a finite tree index type, `preTdMaxBagSize β_bag ≤ k` iff every bag has cardinality at
most $k$. -/
@[simp, grind =]
theorem preTdMaxBagSize_le_iff {I V : Type*} [Finite I] {β_bag : I → Set V} {k : ℕ} :
    preTdMaxBagSize β_bag ≤ k ↔ ∀ t : I, (β_bag t).ncard ≤ k :=
  ciSup_le_iff' (Set.toFinite _).bddAbove

/-- Width $\mathrm{wd}(T, r, \beta, \gamma) = \max_{t \in V(T)} |\beta(t)| - 1$. -/
noncomputable def preTdWidth {I V : Type*} (β_bag : I → Set V) : ℕ :=
  preTdMaxBagSize β_bag - 1

/-- Unapplied definitional equality for `preTdWidth`. -/
theorem preTdWidth_def {I V : Type*} (β_bag : I → Set V) :
    preTdWidth β_bag = preTdMaxBagSize β_bag - 1 := by rfl

/-- On a finite vertex type and for $k \ge 1$, `preTdWidth β_bag ≤ k - 1` is equivalent to
`HasPreTdWidthLe β_bag k`. -/
theorem preTdWidth_le_sub_one_iff_hasPreTdWidthLe {I V : Type*} [Finite I] [Finite V]
    {β_bag : I → Set V} {k : ℕ} (hk : 1 ≤ k) :
    preTdWidth β_bag ≤ k - 1 ↔ HasPreTdWidthLe β_bag k := by
  rw [preTdWidth_def, Nat.sub_le_iff_le_add, Nat.sub_add_cancel hk, preTdMaxBagSize_le_iff,
    hasPreTdWidthLe_iff]
  exact ⟨fun h t ↦ ⟨Set.toFinite _, h t⟩, fun h t ↦ (h t).2⟩

/-- Cumulative root-to-node bag-increment sum
$\sum_{s \in P_t \setminus \{r\}} |\beta(s) \setminus \beta(p_s)|$. -/
noncomputable def preTdNodeDepth {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) (t : I) : ℕ := by
  classical
  exact ∑ s ∈ (hT.ancestorFinset r t).erase r, (β_bag s \ β_bag (hT.treeParent r s)).ncard

/-- Explicit `Finset.sum` formula for `preTdNodeDepth` under an arbitrary `[DecidableEq I]`. -/
theorem preTdNodeDepth_eq_sum {I V : Type*} [DecidableEq I] {T : SimpleGraph I} (hT : T.IsTree)
    (r : I) (β_bag : I → Set V) (t : I) :
    preTdNodeDepth hT r β_bag t =
      ∑ s ∈ (hT.ancestorFinset r t).erase r, (β_bag s \ β_bag (hT.treeParent r s)).ncard := by
  unfold preTdNodeDepth
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s; simp [IsTree.mem_ancestorFinset_iff]

/-- At the root $r$, `preTdNodeDepth` equals `0`. -/
@[simp, grind =]
theorem preTdNodeDepth_root {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) : preTdNodeDepth hT r β_bag r = 0 := by
  classical
  rw [preTdNodeDepth_eq_sum, hT.ancestorFinset_root, Finset.erase_singleton, Finset.sum_empty]

/-- Step relation for `preTdNodeDepth` from a non-root node $t$ to its parent. -/
theorem preTdNodeDepth_of_ne_root {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) {t : I} (ht : t ≠ r) :
    preTdNodeDepth hT r β_bag t =
      preTdNodeDepth hT r β_bag (hT.treeParent r t) +
        (β_bag t \ β_bag (hT.treeParent r t)).ncard := by
  classical
  rw [preTdNodeDepth_eq_sum, preTdNodeDepth_eq_sum]
  let p := hT.treeParent r t
  have hmem : (hT.ancestorFinset r t).erase r = insert t ((hT.ancestorFinset r p).erase r) := by
    ext s; simp only [Finset.mem_erase, IsTree.mem_ancestorFinset_iff, Finset.mem_insert]
    rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent ht]
    exact ⟨fun ⟨hsr, h⟩ ↦ h.elim Or.inl fun hsp ↦ Or.inr ⟨hsr, hsp⟩,
      fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ ht, Or.inl heq⟩) fun ⟨hsr, hsp⟩ ↦ ⟨hsr, Or.inr hsp⟩⟩
  have ht_notMem : t ∉ (hT.ancestorFinset r p).erase r := by
    simp only [Finset.mem_erase, IsTree.mem_ancestorFinset_iff, not_and]
    intro _ htp
    have h1 := hT.vertexLength_le_of_isAncestor htp
    have h2 : T.vertexLength r p + 1 = T.vertexLength r t := hT.vertexLength_treeParent_add_one ht
    omega
  rw [hmem, Finset.sum_insert ht_notMem, add_comm]

/-- Step relation for `preTdNodeDepth` from parent $p$ to child $c$. -/
theorem preTdNodeDepth_of_isChild {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) {p c : I} (hc : hT.IsChild r p c) :
    preTdNodeDepth hT r β_bag c = preTdNodeDepth hT r β_bag p + (β_bag c \ β_bag p).ncard := by
  rw [preTdNodeDepth_of_ne_root hT r β_bag hc.ne_root, hT.isAncestor_treeParent_of_isChild hc]

/-- Depth $\mathrm{dp}(T, r, \beta, \gamma) = \max_{t \in V(T)} \mathrm{preTdNodeDepth}(t)$. -/
noncomputable def preTdDepth {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) : ℕ :=
  ⨆ t : I, preTdNodeDepth hT r β_bag t

/-- Unapplied definitional equality for `preTdDepth`. -/
theorem preTdDepth_def {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) : preTdDepth hT r β_bag = ⨆ t : I, preTdNodeDepth hT r β_bag t := by rfl

/-- Depth bound predicate `∀ t, preTdNodeDepth hT r β_bag t ≤ q`. -/
def HasPreTdDepthLe {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) (q : ℕ) : Prop :=
  ∀ t : I, preTdNodeDepth hT r β_bag t ≤ q

/-- Unapplied definitional equality for `HasPreTdDepthLe`. -/
theorem hasPreTdDepthLe_def {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) (q : ℕ) :
    HasPreTdDepthLe hT r β_bag q = (∀ t : I, preTdNodeDepth hT r β_bag t ≤ q) := by rfl

/-- Characterization of `HasPreTdDepthLe`. -/
@[simp, grind =]
theorem hasPreTdDepthLe_iff {I V : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {β_bag : I → Set V} {q : ℕ} :
    HasPreTdDepthLe hT r β_bag q ↔ ∀ t : I, preTdNodeDepth hT r β_bag t ≤ q := by rfl

/-- On a finite tree index type, `preTdDepth hT r β_bag ≤ q` iff `HasPreTdDepthLe hT r β_bag q`. -/
@[simp, grind =]
theorem preTdDepth_le_iff {I V : Type*} [Finite I] {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {β_bag : I → Set V} {q : ℕ} :
    preTdDepth hT r β_bag ≤ q ↔ HasPreTdDepthLe hT r β_bag q :=
  ciSup_le_iff' (Set.toFinite _).bddAbove

/-! ### Exact paths, exact subtrees, and boundary connectivity -/

/-- Along two consecutive edges $s_1 s_2$ and $s_2 s_3$ with $s_1 \ne s_3$, if $s_1 s_2$ is exact
then $\gamma(s_2, s_3) \subseteq \gamma(s_1, s_2)$. -/
theorem cone_subset_of_adj_ne_of_isExactEdge {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {s₁ s₂ s₃ : I} (hadj₁ : T.Adj s₁ s₂)
    (hadj₂ : T.Adj s₂ s₃) (hne : s₁ ≠ s₃) (hex : IsExactEdge H γ s₁ s₂) :
    γ s₂ s₃ ⊆ γ s₁ s₂ := by
  have hdisj := (hP.node_partition s₂).disjoint_of_adj_ne hadj₂ hadj₁.symm hne.symm
  intro e he
  have heU : e ∈ γ s₁ s₂ ∪ γ s₂ s₁ := (isExactEdge_iff.mp hex) ▸ hP.cone_subset_edgeSet hadj₂ he
  exact heU.resolve_right (Set.disjoint_left.mp hdisj he)

private theorem getVert_ne_add_two_of_isPath {I : Type*} {T : SimpleGraph I} {u w : I}
    {p : T.Walk u w} (hp : p.IsPath) {j : ℕ} (hj : j + 1 < p.length) :
    p.getVert j ≠ p.getVert (j + 2) := by
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  rw [Walk.getVert_eq_support_getElem p (by omega), Walk.getVert_eq_support_getElem p (by omega)]
  intro heq
  have hidx : (⟨j, by omega⟩ : Fin p.support.length) = ⟨j + 2, by omega⟩ :=
    List.nodup_iff_injective_getElem.mp hp.support_nodup heq
  have hv : j = j + 2 := congrArg Fin.val hidx
  omega

private theorem mk_getVert_mem_edges {I : Type*} {T : SimpleGraph I} {u w : I}
    (p : T.Walk u w) {j : ℕ} (hj : j < p.length) :
    s(p.getVert j, p.getVert (j + 1)) ∈ p.edges := by
  induction p generalizing j with
  | nil => simp at hj
  | cons hadj q ih =>
    cases j with
    | zero => simp
    | succ k =>
      simp only [Walk.length_cons, Nat.add_lt_add_iff_right] at hj
      rw [Walk.getVert_cons_succ, Walk.getVert_cons_succ, Walk.edges_cons]
      exact List.mem_cons_of_mem _ (ih hj)

private theorem walk_length_pos_of_ne {I : Type*} {T : SimpleGraph I} {u w : I}
    (p : T.Walk u w) (hne : u ≠ w) : 0 < p.length := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp

/-- Along an exact path $p$, cones shrink monotonically along the direction of traversal. -/
theorem exact_path_cones_antitone {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {u w : I} {p : T.Walk u w} (hp : p.IsPath)
    (hex : ∀ ⦃x y : I⦄, s(x, y) ∈ p.edges → IsExactEdge H γ x y) {i j : ℕ} (hij : i ≤ j)
    (hj : j < p.length) :
    γ (p.getVert j) (p.getVert (j + 1)) ⊆ γ (p.getVert i) (p.getVert (i + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact Subset.rfl
  | succ d ih =>
    have hd : i + d < p.length := by omega
    refine (cone_subset_of_adj_ne_of_isExactEdge hP (p.adj_getVert_succ hd)
      (p.adj_getVert_succ hj) (getVert_ne_add_two_of_isPath hp hj)
      (hex (mk_getVert_mem_edges p hd))).trans (ih (Nat.le_add_right i d) hd)

/-- Along a nontrivial exact path $p : u \leadsto w$,
$\gamma(p.\mathrm{penultimate}, w) \subseteq \gamma(u, p.\mathrm{snd})$. -/
theorem cone_penultimate_subset_cone_snd_of_isPath {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {u w : I} {p : T.Walk u w} (hp : p.IsPath)
    (hne : u ≠ w) (hex : ∀ ⦃x y : I⦄, s(x, y) ∈ p.edges → IsExactEdge H γ x y) :
    γ p.penultimate w ⊆ γ u p.snd := by
  have hpos : 0 < p.length := walk_length_pos_of_ne p hne
  have h := exact_path_cones_antitone hP hp hex (Nat.zero_le (p.length - 1))
    (Nat.sub_lt hpos Nat.one_pos)
  simpa [Walk.penultimate, Walk.snd, Nat.sub_add_cancel hpos] using h

/-- Along a nontrivial exact path $p : u \leadsto w$, for any neighbor $z$ of $w$ other than
$p.\mathrm{penultimate}$, $\gamma(w, z) \subseteq \gamma(u, p.\mathrm{snd})$. -/
theorem cone_adj_subset_cone_snd_of_isPath {V β I : Type*} {H : Graph V β} {T : SimpleGraph I}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {u w z : I} {p : T.Walk u w} (hp : p.IsPath)
    (hne : u ≠ w) (hex : ∀ ⦃x y : I⦄, s(x, y) ∈ p.edges → IsExactEdge H γ x y)
    (hadj : T.Adj w z) (hz : z ≠ p.penultimate) :
    γ w z ⊆ γ u p.snd := by
  have hpos : 0 < p.length := walk_length_pos_of_ne p hne
  have hmem : s(p.penultimate, w) ∈ p.edges := by
    simpa [Walk.penultimate, Nat.sub_add_cancel hpos] using
      mk_getVert_mem_edges p (Nat.sub_lt hpos Nat.one_pos)
  exact (cone_subset_of_adj_ne_of_isExactEdge hP (p.adj_penultimate (Walk.not_nil_of_ne hne))
    hadj hz.symm (hex hmem)).trans (cone_penultimate_subset_cone_snd_of_isPath hP hp hne hex)

/-- Non-root leaves of a rooted subtree vertex set $S \subseteq V(T)$. -/
def subtreeLeaves {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) (S : Set I) : Set I :=
  {ℓ ∈ S | ℓ ≠ r ∧ ∀ c ∈ S, ¬ hT.IsChild r ℓ c}

/-- Unapplied definitional equality for `subtreeLeaves`. -/
theorem subtreeLeaves_def {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) (S : Set I) :
    subtreeLeaves hT r S = {ℓ ∈ S | ℓ ≠ r ∧ ∀ c ∈ S, ¬ hT.IsChild r ℓ c} := by rfl

/-- Membership characterization for `subtreeLeaves`. -/
@[simp, grind =]
theorem mem_subtreeLeaves_iff {I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {S : Set I} {ℓ : I} :
    ℓ ∈ subtreeLeaves hT r S ↔ ℓ ∈ S ∧ ℓ ≠ r ∧ ∀ c ∈ S, ¬ hT.IsChild r ℓ c := by rfl

/-- The non-root leaves of `Set.univ` coincide with `{ℓ | IsNonRootLeaf hT r ℓ}`. -/
@[simp, grind =]
theorem subtreeLeaves_univ {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) :
    subtreeLeaves hT r Set.univ = {ℓ : I | IsNonRootLeaf hT r ℓ} := by
  ext ℓ
  simp [-isNonRootLeaf_iff, isNonRootLeaf_iff_forall_not_isChild]

private theorem isAncestor_mem_of_parent_closed {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {r : I} {S : Set I} (hparent : ∀ ⦃t : I⦄, t ∈ S → t ≠ r → hT.treeParent r t ∈ S)
    {s t : I} (ht : t ∈ S) (hanc : hT.IsAncestor r s t) : s ∈ S := by
  suffices ∀ n : ℕ, ∀ x : I, T.vertexLength r x = n → x ∈ S → hT.IsAncestor r s x → s ∈ S from
    this (T.vertexLength r t) t rfl ht hanc
  intro n; induction n with
  | zero =>
    intro x hx hxS hsx; have hxr : x = r := hT.vertexLength_eq_zero_iff.mp hx
    subst hxr; rwa [hT.isAncestor_root_iff.mp hsx]
  | succ m ih =>
    intro x hx hxS hsx
    have hxr : x ≠ r := fun h ↦ by simp [h] at hx
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hsx with rfl | hsp
    · exact hxS
    · have hp_len : T.vertexLength r (hT.treeParent r x) = m := by
        have h := hT.vertexLength_treeParent_add_one hxr; omega
      exact ih (hT.treeParent r x) hp_len (hparent hxS hxr) hsp

private theorem subtree_sector_leaf_cones_eq {V β I : Type*} [Finite I] {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {S : Set I}
    (hparent : ∀ ⦃t : I⦄, t ∈ S → t ≠ r → hT.treeParent r t ∈ S)
    (hchild : ∀ ⦃t : I⦄, t ∈ S → (∃ c ∈ S, hT.IsChild r t c) → hT.children r t ⊆ S)
    (hex : ∀ ⦃u v : I⦄, u ∈ S → v ∈ S → T.Adj u v → IsExactEdge H γ u v) :
    ∀ t ∈ S, t ≠ r →
      ({ℓ ∈ subtreeLeaves hT r S | hT.IsAncestor r t ℓ}.PairwiseDisjoint
          fun ℓ ↦ γ (hT.treeParent r ℓ) ℓ) ∧
        (⋃ ℓ ∈ {ℓ ∈ subtreeLeaves hT r S | hT.IsAncestor r t ℓ},
          γ (hT.treeParent r ℓ) ℓ) = γ (hT.treeParent r t) t := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let M : ℕ := Finset.univ.sup (T.vertexLength r)
  suffices ∀ k : ℕ, ∀ t ∈ S, t ≠ r → M - T.vertexLength r t = k →
      ({ℓ ∈ subtreeLeaves hT r S | hT.IsAncestor r t ℓ}.PairwiseDisjoint
          fun ℓ ↦ γ (hT.treeParent r ℓ) ℓ) ∧
        (⋃ ℓ ∈ {ℓ ∈ subtreeLeaves hT r S | hT.IsAncestor r t ℓ},
          γ (hT.treeParent r ℓ) ℓ) = γ (hT.treeParent r t) t from
    fun t ht hne ↦ this (M - T.vertexLength r t) t ht hne rfl
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t htS htr hk
    by_cases hex_c : ∃ c ∈ S, hT.IsChild r t c
    · have hch_sub := hchild htS hex_c
      have ht_nleaf : ¬ IsNonRootLeaf hT r t := by
        rcases hex_c with ⟨c, _, htc⟩; exact fun h ↦ h.not_isChild htc
      have ht_not_subleaf : t ∉ subtreeLeaves hT r S := by
        rcases hex_c with ⟨c, hcS, htc⟩; exact fun h ↦ h.2.2 c hcS htc
      let p := hT.treeParent r t
      have hadj_pt : T.Adj p t := hT.adj_treeParent htr
      have hex_pt := hex (hparent htS htr) htS hadj_pt
      have hpart_t := hP.node_partition t
      have hnb_eq := neighborSet_eq_insert_treeParent hT htr
      have hcone_eq : γ p t = ⋃ c ∈ hT.children r t, γ t c := by
        have hunion := hpart_t.biUnion_eq_of_not_isNonRootLeaf ht_nleaf
        rw [hnb_eq, biUnion_insert] at hunion
        have hdisj_p : Disjoint (γ t p) (⋃ c ∈ hT.children r t, γ t c) := by
          rw [disjoint_iUnion₂_right]; intro c hc
          exact hpart_t.pairwiseDisjoint (by rw [hnb_eq]; exact mem_insert _ _)
            (by rw [hnb_eq]; exact mem_insert_of_mem _ hc)
            (fun heq ↦ treeParent_notMem_children hT htr (by rwa [← heq] at hc))
        have hsdiff1 : E(H) \ γ t p = γ p t := by
          rw [hP.cone_eq_sdiff_of_isExactEdge hadj_pt hex_pt, Set.sdiff_sdiff_right_self,
            inter_eq_right.mpr (hP.cone_subset_edgeSet hadj_pt)]
        rw [← hsdiff1, ← hunion]; ext e; simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨h, hnp⟩ ↦ h.resolve_left hnp,
          fun h ↦ ⟨Or.inr h, Set.disjoint_right.mp hdisj_p h⟩⟩
      have hc_ih : ∀ c ∈ hT.children r t,
          ({ℓ ∈ subtreeLeaves hT r S | hT.IsAncestor r c ℓ}.PairwiseDisjoint
              fun ℓ ↦ γ (hT.treeParent r ℓ) ℓ) ∧
            (⋃ ℓ ∈ {ℓ ∈ subtreeLeaves hT r S | hT.IsAncestor r c ℓ},
              γ (hT.treeParent r ℓ) ℓ) = γ t c := by
        intro c hc
        have htc := hT.mem_children_iff.mp hc
        have hc_le : T.vertexLength r c ≤ M := Finset.le_sup (Finset.mem_univ c)
        have hlen_c := htc.vertexLength_eq
        have hres := ih (M - T.vertexLength r c) (by omega) c (hch_sub hc) htc.ne_root rfl
        rwa [hT.isAncestor_treeParent_of_isChild htc] at hres
      have hL_decomp : {ℓ ∈ subtreeLeaves hT r S | hT.IsAncestor r t ℓ} =
          ⋃ c ∈ hT.children r t, {ℓ ∈ subtreeLeaves hT r S | hT.IsAncestor r c ℓ} := by
        ext ℓ; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
        refine ⟨fun ⟨hℓ, hanc⟩ ↦ ?_, fun ⟨c, hc, hℓ, hanc⟩ ↦
          ⟨hℓ, hT.isAncestor_trans (hT.mem_children_iff.mp hc).isAncestor hanc⟩⟩
        obtain ⟨c, ⟨htc, hℓc⟩, _⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
          ⟨hT.mem_sector_iff.mpr hanc, fun h ↦ ht_not_subleaf (h ▸ hℓ)⟩
        exact ⟨c, hT.mem_children_iff.mpr htc, hℓ, hT.mem_sector_iff.mp hℓc⟩
      refine ⟨?_, ?_⟩
      · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
        rw [hL_decomp, mem_iUnion₂] at hℓ₁ hℓ₂
        rcases hℓ₁ with ⟨c₁, hc₁, h₁⟩; rcases hℓ₂ with ⟨c₂, hc₂, h₂⟩
        by_cases hcc : c₁ = c₂
        · subst hcc; exact (hc_ih c₁ hc₁).1 h₁ h₂ hne
        · have hsub₁ : γ (hT.treeParent r ℓ₁) ℓ₁ ⊆ γ t c₁ := by
            rw [← (hc_ih c₁ hc₁).2]
            exact subset_biUnion_of_mem (u := fun ℓ ↦ γ (hT.treeParent r ℓ) ℓ) h₁
          have hsub₂ : γ (hT.treeParent r ℓ₂) ℓ₂ ⊆ γ t c₂ := by
            rw [← (hc_ih c₂ hc₂).2]
            exact subset_biUnion_of_mem (u := fun ℓ ↦ γ (hT.treeParent r ℓ) ℓ) h₂
          exact (hpart_t.disjoint_of_adj_ne (hT.mem_children_iff.mp hc₁).adj
            (hT.mem_children_iff.mp hc₂).adj hcc).mono hsub₁ hsub₂
      · rw [hL_decomp, hcone_eq]; ext e; simp only [mem_iUnion, exists_prop]
        constructor
        · rintro ⟨ℓ, ⟨c, hc, hℓc⟩, he⟩
          exact ⟨c, hc, (hc_ih c hc).2 ▸ mem_biUnion hℓc he⟩
        · rintro ⟨c, hc, he⟩
          rw [← (hc_ih c hc).2] at he
          rcases mem_iUnion₂.mp he with ⟨ℓ, hℓc, heℓ⟩
          exact ⟨ℓ, ⟨c, hc, hℓc⟩, heℓ⟩
    · push Not at hex_c
      have ht_subleaf : t ∈ subtreeLeaves hT r S := ⟨htS, htr, hex_c⟩
      have hsingle : {ℓ ∈ subtreeLeaves hT r S | hT.IsAncestor r t ℓ} = {t} := by
        ext ℓ; simp only [mem_ofPred_eq, mem_singleton_iff]
        refine ⟨fun ⟨hℓ, hanc⟩ ↦ ?_, fun h ↦ ⟨h ▸ ht_subleaf, h ▸ hT.isAncestor_refl r t⟩⟩
        by_contra hne
        obtain ⟨c, ⟨htc, hℓc⟩, _⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
          ⟨hT.mem_sector_iff.mpr hanc, hne⟩
        exact hex_c c (isAncestor_mem_of_parent_closed hT hparent hℓ.1 (hT.mem_sector_iff.mp hℓc))
          htc
      rw [hsingle, biUnion_singleton]; exact ⟨pairwiseDisjoint_singleton _ _, rfl⟩

/-- Leaf-cone partition on child-complete exact rooted subtrees. -/
theorem exact_subtree_leaf_cones_partition {V β I : Type*} [Finite I] {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {S : Set I} (hr : r ∈ S)
    (hparent : ∀ ⦃t : I⦄, t ∈ S → t ≠ r → hT.treeParent r t ∈ S)
    (hchild : ∀ ⦃t : I⦄, t ∈ S → (∃ c ∈ S, hT.IsChild r t c) → hT.children r t ⊆ S)
    (hroot : E(H) = ∅ ∨ ∃ c ∈ S, hT.IsChild r r c)
    (hex : ∀ ⦃u v : I⦄, u ∈ S → v ∈ S → T.Adj u v → IsExactEdge H γ u v) :
    (∀ ℓ ∈ subtreeLeaves hT r S, γ (hT.treeParent r ℓ) ℓ ⊆ E(H)) ∧
      ((subtreeLeaves hT r S).PairwiseDisjoint fun ℓ ↦ γ (hT.treeParent r ℓ) ℓ) ∧
      (⋃ ℓ ∈ subtreeLeaves hT r S, γ (hT.treeParent r ℓ) ℓ) = E(H) := by
  have hsub : ∀ ℓ ∈ subtreeLeaves hT r S, γ (hT.treeParent r ℓ) ℓ ⊆ E(H) :=
    fun ℓ hℓ ↦ hP.cone_subset_edgeSet (hT.adj_treeParent hℓ.2.1)
  refine ⟨hsub, ?_⟩
  rcases hroot with hempty | hex_r
  · refine ⟨fun ℓ₁ h₁ ℓ₂ _ _ ↦ ?_,
      (Set.eq_empty_of_subset (iUnion₂_subset hsub) hempty).trans hempty.symm⟩
    change Disjoint (γ (hT.treeParent r ℓ₁) ℓ₁) (γ (hT.treeParent r ℓ₂) ℓ₂)
    rw [Set.eq_empty_of_subset (hsub ℓ₁ h₁) hempty]; exact empty_disjoint _
  · have hch_r := hchild hr hex_r
    have hsec := subtree_sector_leaf_cones_eq hP hparent hchild hex
    have hpart_r := hP.node_partition r
    have hL_root : subtreeLeaves hT r S =
        ⋃ c ∈ hT.children r r, {ℓ ∈ subtreeLeaves hT r S | hT.IsAncestor r c ℓ} := by
      ext ℓ; simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      refine ⟨fun hℓ ↦ ?_, fun ⟨_, _, hℓ, _⟩ ↦ hℓ⟩
      obtain ⟨c, ⟨hrc, hℓc⟩, _⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
        ⟨hT.mem_sector_iff.mpr (hT.isAncestor_root r ℓ), hℓ.2.1⟩
      exact ⟨c, hT.mem_children_iff.mpr hrc, hℓ, hT.mem_sector_iff.mp hℓc⟩
    refine ⟨?_, ?_⟩
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
      rw [hL_root, mem_iUnion₂] at hℓ₁ hℓ₂
      rcases hℓ₁ with ⟨c₁, hc₁, h₁⟩; rcases hℓ₂ with ⟨c₂, hc₂, h₂⟩
      have hrc₁ := hT.mem_children_iff.mp hc₁; have hrc₂ := hT.mem_children_iff.mp hc₂
      have hi₁ := hsec c₁ (hch_r hc₁) hrc₁.ne_root
      have hi₂ := hsec c₂ (hch_r hc₂) hrc₂.ne_root
      rw [hT.isAncestor_treeParent_of_isChild hrc₁] at hi₁
      rw [hT.isAncestor_treeParent_of_isChild hrc₂] at hi₂
      by_cases hcc : c₁ = c₂
      · subst hcc; exact hi₁.1 h₁ h₂ hne
      · exact (hpart_r.disjoint_of_adj_ne hrc₁.adj hrc₂.adj hcc).mono
          (hi₁.2 ▸ subset_biUnion_of_mem (u := fun ℓ ↦ γ (hT.treeParent r ℓ) ℓ) h₁)
          (hi₂.2 ▸ subset_biUnion_of_mem (u := fun ℓ ↦ γ (hT.treeParent r ℓ) ℓ) h₂)
    · have hunion_r := hpart_r.biUnion_eq_of_not_isNonRootLeaf (not_isNonRootLeaf_root hT r)
      rw [neighborSet_root_eq_children hT r] at hunion_r
      rw [hL_root, ← hunion_r]; ext e; simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨ℓ, ⟨c, hc, hℓc⟩, he⟩
        have hrc := hT.mem_children_iff.mp hc
        have hi := (hsec c (hch_r hc) hrc.ne_root).2
        rw [hT.isAncestor_treeParent_of_isChild hrc] at hi
        exact ⟨c, hc, hi ▸ mem_biUnion hℓc he⟩
      · rintro ⟨c, hc, he⟩
        have hrc := hT.mem_children_iff.mp hc
        have hi := (hsec c (hch_r hc) hrc.ne_root).2
        rw [hT.isAncestor_treeParent_of_isChild hrc] at hi; rw [← hi] at he
        rcases mem_iUnion₂.mp he with ⟨ℓ, hℓc, heℓ⟩
        exact ⟨ℓ, ⟨c, hc, hℓc⟩, heℓ⟩

/-- Specialization of `exact_subtree_leaf_cones_partition` to $S = V(T)$. -/
theorem exact_leaf_cones_partition {V β I : Type*} [Finite I] {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hEx : IsExactPreTreeDecomp H hT r β_bag γ) :
    ({ℓ : I | IsNonRootLeaf hT r ℓ}.PairwiseDisjoint fun ℓ ↦ γ (hT.treeParent r ℓ) ℓ) ∧
      (⋃ ℓ ∈ {ℓ : I | IsNonRootLeaf hT r ℓ}, γ (hT.treeParent r ℓ) ℓ) = E(H) := by
  have hroot : E(H) = ∅ ∨ ∃ c ∈ (Set.univ : Set I), hT.IsChild r r c := by
    rcases Set.eq_empty_or_nonempty E(H) with h | ⟨e, he⟩
    · exact Or.inl h
    · obtain ⟨x, _, hlink⟩ := (H.edge_mem_iff_exists_isLink e).mp he
      obtain ⟨c, hrc, _⟩ := hEx.isPreTreeDecomp.root_comp
        (H.connectedComponentOf x (H.left_mem_of_isLink hlink))
      exact Or.inr ⟨c, trivial, hrc⟩
  have h := exact_subtree_leaf_cones_partition hEx.isPreTreeDecomp (S := Set.univ) trivial
    (fun _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) hroot
    (fun _ _ _ _ hadj ↦ hEx.isExactEdge hadj)
  rw [subtreeLeaves_univ] at h; exact h.2

/-! ### Boundary connectivity and telescoping depth -/

private theorem mem_uniquePath_of_downwardClosed {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {r : I} {S : Set I} (hdown : ∀ ⦃s t : I⦄, t ∈ S → hT.IsAncestor r s t → s ∈ S)
    {x y z : I} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ (hT.uniquePath x y).support) :
    z ∈ S := by
  classical
  let hwalk : T.Walk x y := (hT.uniquePath r x).reverse.append (hT.uniquePath r y)
  have hp_eq : hwalk.toPath.val = hT.uniquePath x y :=
      hT.uniquePath_eq_of_isPath hwalk.toPath.property
  have hw : z ∈ hwalk.support := Walk.support_toPath_subset_support hwalk (hp_eq ▸ hz)
  rw [Walk.support_append] at hw
  rcases List.mem_append.mp hw with hzx | hzy
  · rw [Walk.support_reverse, List.mem_reverse] at hzx
    exact hdown hx ((hT.isAncestor_def r z x).mpr hzx)
  · exact hdown hy ((hT.isAncestor_def r z y).mpr (List.mem_of_mem_tail hzy))

private theorem exists_inc_cone_snd_of_mem_nodePartBoundary {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {z x : I} (hne : z ≠ x)
    (hex : ∀ ⦃a b : I⦄, s(a, b) ∈ (hT.uniquePath z x).edges → IsExactEdge H γ a b)
    {v : V} (hv : v ∈ nodePartBoundary H hT r γ x) :
    ∃ e ∈ γ z (hT.uniquePath z x).snd, H.Inc e v := by
  let p := hT.uniquePath z x
  have hp : p.IsPath := hT.uniquePath_isPath z x
  have hpos : 0 < p.length := walk_length_pos_of_ne p hne
  obtain ⟨w, hadj_xw, hvw⟩ := mem_nodePartBoundary_iff.mp hv
  by_cases hwp : w = p.penultimate
  · subst hwp
    have hadj_px : T.Adj p.penultimate x := p.adj_penultimate (Walk.not_nil_of_ne hne)
    have hmem_e : s(p.penultimate, x) ∈ p.edges := by
      simpa [Walk.penultimate, Nat.sub_add_cancel hpos] using
        mk_getVert_mem_edges p (Nat.sub_lt hpos Nat.one_pos)
    rw [← hP.edgeBoundary_eq_of_isExactEdge hadj_px (hex hmem_e)] at hvw
    obtain ⟨e, he, _, _, hinc, _⟩ := mem_edgeBoundary_iff.mp hvw
    exact ⟨e, cone_penultimate_subset_cone_snd_of_isPath hP hp hne hex he, hinc⟩
  · obtain ⟨e, he, _, _, hinc, _⟩ := mem_edgeBoundary_iff.mp hvw
    exact ⟨e, cone_adj_subset_cone_snd_of_isPath hP hp hne hex hadj_xw hwp he, hinc⟩

/-- For any vertex $v \in V(H)$, the nodes in a downward-closed exact rooted subtree $S$ whose
partition boundary contains $v$ induce a preconnected subgraph of $T$. -/
theorem preconnected_induce_nodePartBoundary_of_exact_subtree {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {S : Set I}
    (hdown : ∀ ⦃s t : I⦄, t ∈ S → hT.IsAncestor r s t → s ∈ S)
    (hex : ∀ ⦃u v : I⦄, u ∈ S → v ∈ S → T.Adj u v → IsExactEdge H γ u v) (v : V) :
    (T.induce {t ∈ S | v ∈ nodePartBoundary H hT r γ t}).Preconnected := by
  rintro ⟨x, hxS, hvx⟩ ⟨y, hyS, hvy⟩
  have hsup_S : ∀ z ∈ (hT.uniquePath x y).support, z ∈ S :=
    fun z hz ↦ mem_uniquePath_of_downwardClosed hT hdown hxS hyS hz
  refine ⟨(hT.uniquePath x y).induce {t ∈ S | v ∈ nodePartBoundary H hT r γ t} fun z hz ↦ ?_⟩
  refine ⟨hsup_S z hz, ?_⟩
  by_cases hzx : z = x
  · exact hzx ▸ hvx
  by_cases hzy : z = y
  · exact hzy ▸ hvy
  have happ : (hT.uniquePath x z).append (hT.uniquePath z y) = hT.uniquePath x y :=
    hT.uniquePath_append_of_mem_support hz
  have hex_zx : ∀ ⦃a b : I⦄, s(a, b) ∈ (hT.uniquePath z x).edges → IsExactEdge H γ a b := by
    intro a b hab
    have hsub : (hT.uniquePath z x).support ⊆ (hT.uniquePath x y).support := by
      intro w hw
      rw [← hT.uniquePath_reverse x z, Walk.support_reverse, List.mem_reverse] at hw
      rw [← happ, Walk.support_append]; exact List.mem_append_left _ hw
    exact hex (hsup_S a (hsub (Walk.fst_mem_support_of_mem_edges _ hab)))
      (hsup_S b (hsub (Walk.snd_mem_support_of_mem_edges _ hab))) (Walk.adj_of_mem_edges _ hab)
  have hex_zy : ∀ ⦃a b : I⦄, s(a, b) ∈ (hT.uniquePath z y).edges → IsExactEdge H γ a b := by
    intro a b hab
    have hsub : (hT.uniquePath z y).support ⊆ (hT.uniquePath x y).support := by
      intro w hw
      rw [← happ, Walk.support_append_eq_support_dropLast_append]
      exact List.mem_append_right _ hw
    exact hex (hsup_S a (hsub (Walk.fst_mem_support_of_mem_edges _ hab)))
      (hsup_S b (hsub (Walk.snd_mem_support_of_mem_edges _ hab))) (Walk.adj_of_mem_edges _ hab)
  obtain ⟨e₁, he₁, hinc₁⟩ := exists_inc_cone_snd_of_mem_nodePartBoundary hP hzx hex_zx hvx
  obtain ⟨e₂, he₂, hinc₂⟩ := exists_inc_cone_snd_of_mem_nodePartBoundary hP hzy hex_zy hvy
  let u₁ := (hT.uniquePath z x).snd
  let u₂ := (hT.uniquePath z y).snd
  have hadj₁ : T.Adj z u₁ := (hT.uniquePath z x).adj_snd (Walk.not_nil_of_ne hzx)
  have hadj₂ : T.Adj z u₂ := (hT.uniquePath z y).adj_snd (Walk.not_nil_of_ne hzy)
  have hu₁₂ : u₁ ≠ u₂ := by
    intro heq
    have hnd : (hT.uniquePath x y).support.Nodup := (hT.uniquePath_isPath x y).support_nodup
    rw [← happ, Walk.support_append, List.nodup_append] at hnd
    have hm₁ : u₁ ∈ (hT.uniquePath x z).support := by
      have hm : u₁ ∈ (hT.uniquePath z x).support := by
        cases hzx_eq : hT.uniquePath z x with
        | nil => exact (hzx rfl).elim
        | cons _ q => simp [u₁, hzx_eq, Walk.snd]
      rwa [← hT.uniquePath_reverse x z, Walk.support_reverse, List.mem_reverse] at hm
    have hm₂ : u₂ ∈ (hT.uniquePath z y).support.tail := by
      cases hzy_eq : hT.uniquePath z y with
      | nil => exact (hzy rfl).elim
      | cons _ q => simp [u₂, hzy_eq, Walk.snd]
    exact hnd.2.2 u₁ hm₁ u₂ hm₂ heq
  have hdisj := (hP.node_partition z).disjoint_of_adj_ne hadj₁ hadj₂ hu₁₂
  exact mem_nodePartBoundary_iff.mpr
    ⟨u₁, hadj₁, mem_edgeBoundary_iff.mpr
      ⟨e₁, he₁, e₂, Set.disjoint_right.mp hdisj he₂, hinc₁, hinc₂⟩⟩

/-- Telescoping boundary-increment sum equals the cardinality of the root-to-$t$ boundary union
on downward-closed exact rooted subtrees. -/
theorem sum_nodePartBoundary_sdiff_eq_ncard_iUnion {V β I : Type*} [Finite V] [DecidableEq I]
    {H : Graph V β} {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set β} (hP : IsPreTreeDecomp H hT r β_bag γ) {S : Set I}
    (hdown : ∀ ⦃s t : I⦄, t ∈ S → hT.IsAncestor r s t → s ∈ S)
    (hex : ∀ ⦃u v : I⦄, u ∈ S → v ∈ S → T.Adj u v → IsExactEdge H γ u v) {t : I}
    (ht : t ∈ S) :
    (∑ s ∈ (hT.ancestorFinset r t).erase r,
        (nodePartBoundary H hT r γ s \
          nodePartBoundary H hT r γ (hT.treeParent r s)).ncard) =
      (⋃ s ∈ {s : I | hT.IsAncestor r s t}, nodePartBoundary H hT r γ s).ncard := by
  rw [← preTdNodeDepth_eq_sum hT r (nodePartBoundary H hT r γ) t]
  let B := nodePartBoundary H hT r γ
  suffices ∀ n : ℕ, ∀ x : I, T.vertexLength r x = n → x ∈ S →
      preTdNodeDepth hT r B x = (⋃ s ∈ {s : I | hT.IsAncestor r s x}, B s).ncard from
    this (T.vertexLength r t) t rfl ht
  intro n; induction n with
  | zero =>
    intro x hx _
    have hxr : x = r := hT.vertexLength_eq_zero_iff.mp hx
    subst hxr
    have heq : (⋃ s ∈ {s : I | hT.IsAncestor x s x}, B s) = ∅ := by
      ext v; simp [hT.isAncestor_root_iff, B, hP.nodePartBoundary_root_eq_empty]
    rw [preTdNodeDepth_root, heq, ncard_empty]
  | succ m ih =>
    intro x hx hxS
    have hxr : x ≠ r := fun h ↦ by simp [h] at hx
    let p := hT.treeParent r x
    have hp_anc : hT.IsAncestor r p x := hT.treeParent_isAncestor hxr
    have hpS : p ∈ S := hdown hxS hp_anc
    have hp_len : T.vertexLength r p = m := by
      have h : T.vertexLength r p + 1 = T.vertexLength r x :=
        hT.vertexLength_treeParent_add_one hxr
      omega
    rw [preTdNodeDepth_of_ne_root hT r B hxr, ih p hp_len hpS]
    let Up : Set V := ⋃ s ∈ {s : I | hT.IsAncestor r s p}, B s
    have hU_eq : (⋃ s ∈ {s : I | hT.IsAncestor r s x}, B s) = B x ∪ Up := by
      ext v; simp only [mem_iUnion, mem_ofPred_eq, mem_union, Up]
      constructor
      · rintro ⟨s, hsx, hvs⟩
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hsx with rfl | hsp
        · exact Or.inl hvs
        · exact Or.inr ⟨s, hsp, hvs⟩
      · rintro (hvx | ⟨s, hsp, hvs⟩)
        · exact ⟨x, hT.isAncestor_refl r x, hvx⟩
        · exact ⟨s, (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mpr (Or.inr hsp), hvs⟩
    have hsdiff_eq : B x \ B p = B x \ Up := by
      ext v; simp only [mem_sdiff]
      refine ⟨fun ⟨hvx, hvnp⟩ ↦ ⟨hvx, ?_⟩,
        fun ⟨hvx, hvnU⟩ ↦ ⟨hvx, fun hvp ↦ hvnU (mem_biUnion (hT.isAncestor_refl r p) hvp)⟩⟩
      intro hvU
      rcases mem_iUnion₂.mp hvU with ⟨s, hsp, hvs⟩
      apply hvnp
      have hconn := preconnected_induce_nodePartBoundary_of_exact_subtree hP hdown hex v
      obtain ⟨w⟩ := hconn ⟨s, hdown hpS hsp, hvs⟩ ⟨x, hxS, hvx⟩
      let wmap := w.map (Embedding.induce _).toHom
      have hwp_eq : wmap.toPath.val = hT.uniquePath s x :=
          hT.uniquePath_eq_of_isPath wmap.toPath.property
      have hp_mem : p ∈ (hT.uniquePath s x).support := by
        have happ1 := hT.uniquePath_append_of_mem_support ((hT.isAncestor_def r s p).mp hsp)
        have happ2 := hT.uniquePath_append_of_mem_support ((hT.isAncestor_def r p x).mp hp_anc)
        have happ3 : (hT.uniquePath r s).append
            ((hT.uniquePath s p).append (hT.uniquePath p x)) = hT.uniquePath r x := by
          rw [Walk.append_assoc, happ1, happ2]
        have hsp_path : ((hT.uniquePath s p).append (hT.uniquePath p x)).IsPath := by
          have hnd := (hT.uniquePath_isPath r x).support_nodup
          rw [← happ3, Walk.support_append_eq_support_dropLast_append, List.nodup_append] at hnd
          exact Walk.IsPath.mk' hnd.2.1
        rw [← hT.uniquePath_eq_of_isPath hsp_path, Walk.support_append]
        exact List.mem_append_left _ (Walk.end_mem_support _)
      have hp_w := Walk.support_toPath_subset_support wmap (hwp_eq ▸ hp_mem)
      rw [Walk.support_map, List.mem_map] at hp_w
      rcases hp_w with ⟨⟨z, _, hvz⟩, _, rfl⟩; exact hvz
    rw [hU_eq, hsdiff_eq, add_comm, ← ncard_union_eq disjoint_sdiff_self_left,
      Set.sdiff_union_self]

/-- In an exact pre-tree decomposition on `[Finite V]`, `preTdNodeDepth` equals the root-to-$t$
bag-union cardinality. -/
theorem IsExactPreTreeDecomp.preTdNodeDepth_eq_ncard_iUnion {V β I : Type*} [Finite V]
    {H : Graph V β} {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set β} (hEx : IsExactPreTreeDecomp H hT r β_bag γ) (t : I) :
    preTdNodeDepth hT r β_bag t =
      (⋃ s ∈ {s : I | hT.IsAncestor r s t}, β_bag s).ncard := by
  classical
  have hfun : β_bag = nodePartBoundary H hT r γ := funext hEx.bag_eq_nodePartBoundary
  rw [hfun, preTdNodeDepth_eq_sum]
  exact sum_nodePartBoundary_sdiff_eq_ncard_iUnion hEx.isPreTreeDecomp (S := Set.univ)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ hadj ↦ hEx.isExactEdge hadj) trivial

end SimpleGraph.PlacementCopRobber
