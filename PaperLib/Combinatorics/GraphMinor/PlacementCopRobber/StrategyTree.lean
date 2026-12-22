/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.PreTreeDecomp
public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.EdgeCopGame

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card

/-!
# Strategy Trees for Edge-Robber Placement Games

This module develops rooted strategy trees for the non-monotone edge-robber placement
cops-and-robber game $\mathrm{CR}^k_q(G^\circ)$ on the self-loop closure $G^\circ$ of a simple
graph $G$, following Adler and Fluck (2024), formalized over universe-polymorphic vertex types
under standard Lean axioms:

1. **Strategy tree definition and basic invariants**: `SimpleGraph.PlacementCopRobber.StrategyTree`
   augments a pre-tree decomposition of $G^\circ$ of bag size at most $k$ with cop-placement,
   branching, and placed-vertex metadata tracking at most $q$ placements along any root-to-node
   path, yielding root-edge exactness, pre-tree depth $\le q$, and singleton leaf-cone coverage
   of $E(G^\circ)$.
2. **Monotonicity and self-loop characterizations**:
   `SimpleGraph.PlacementCopRobber.StrategyTree.monotone_iff_exact` characterizes exact
   parent-child edges via edge-component containment,
   `SimpleGraph.PlacementCopRobber.StrategyTree.strict_subset_of_not_exact` locates strict
   cop removals at non-exact edges, and
   `SimpleGraph.PlacementCopRobber.StrategyTree.selfLoops_gamma` together with
   `SimpleGraph.PlacementCopRobber.StrategyTree.selfLoops_iff` relate self-loops in edge
   cones to branching cop placements.
3. **Strategy tree extraction**:
   `SimpleGraph.PlacementCopRobber.exists_strict_step_of_edgeCopWinFrom` and
   `SimpleGraph.PlacementCopRobber.StrategyTree.of_isEdgeCopWin` construct a finite strategy
   tree from any winning strategy in $\mathrm{CR}^k_q(G^\circ)$.

## Main declarations

* Strategy trees and invariants:
  `SimpleGraph.PlacementCopRobber.StrategyTree`,
  `SimpleGraph.PlacementCopRobber.StrategyTree.root_edges_exact`,
  `SimpleGraph.PlacementCopRobber.StrategyTree.branching_implies_place`,
  `SimpleGraph.PlacementCopRobber.StrategyTree.branching_count_le`,
  `SimpleGraph.PlacementCopRobber.StrategyTree.depth_le`,
  `SimpleGraph.PlacementCopRobber.StrategyTree.exists_leaf_cone_eq_singleton`.
* Monotonicity and self-loop characterizations:
  `SimpleGraph.PlacementCopRobber.StrategyTree.monotone_iff_exact`,
  `SimpleGraph.PlacementCopRobber.StrategyTree.strict_subset_of_not_exact`,
  `SimpleGraph.PlacementCopRobber.StrategyTree.selfLoops_gamma`,
  `SimpleGraph.PlacementCopRobber.StrategyTree.selfLoops_iff`.
* Extraction from winning strategies:
  `SimpleGraph.PlacementCopRobber.exists_strict_step_of_edgeCopWinFrom`,
  `SimpleGraph.PlacementCopRobber.StrategyTree.of_isEdgeCopWin`.
-/

public section

namespace SimpleGraph.PlacementCopRobber

open Set SimpleGraph
open scoped Graph Sym2

/-! ### 1. Strategy Trees and Basic Properties -/

/-- A strategy tree $(T, r, \beta, \gamma)$ for the edge-robber placement game on `loopClosure G`
with at most $k$ cops and placement budget $q$. -/
structure StrategyTree {V : Type*} (G : SimpleGraph V) (k q : ℕ) where
  /-- Node index type of the strategy tree. -/
  I : Type
  /-- Finiteness of the node index type. -/
  finiteI : Finite I
  /-- Underlying simple graph of the strategy tree. -/
  T : SimpleGraph I
  /-- Proof that `T` is a tree. -/
  hT : T.IsTree
  /-- Root node of the strategy tree. -/
  r : I
  /-- Cop bag at each node of the strategy tree. -/
  bag : I → Set V
  /-- Directed edge cones of `loopClosure G` along edges of `T`. -/
  γ : I → I → Set (Sym2 V)
  /-- Boolean indicator of cop-placement nodes. -/
  isPlace : I → Bool
  /-- Boolean indicator of branching cop-placement nodes (placements into the robber space). -/
  isBranching : I → Bool
  /-- Newly placed cop vertex at a placement node, or `none` at non-placement nodes. -/
  placedVertex : I → Option V
  /-- Underlying pre-tree decomposition of `loopClosure G`. -/
  preTD : IsPreTreeDecomp (loopClosure G) hT r bag γ
  /-- Uniform bag-size bound of at most `k` cops per node. -/
  width_le : HasPreTdWidthLe bag k
  /-- At most `q` placement nodes on any root-to-node path. -/
  place_count_le : ∀ t : I,
    ((@Finset.erase _ (Classical.decEq I)
      (@SimpleGraph.IsTree.ancestorFinset _ T hT (Classical.decEq I) r t) r).filter
      (fun s ↦ isPlace s = true)).card ≤ q
  /-- The root node is not a placement node. -/
  root_not_place : isPlace r = false
  /-- The bag of every non-root leaf is contained in its parent's bag. -/
  leaf_bag_subset_parent : ∀ ℓ : I, IsNonRootLeaf hT r ℓ → bag ℓ ⊆ bag (hT.treeParent r ℓ)
  /-- Every parent-to-leaf edge is exact. -/
  leaf_exact : ∀ ℓ : I, IsNonRootLeaf hT r ℓ → IsExactEdge (loopClosure G) γ (hT.treeParent r ℓ) ℓ
  /-- No non-root leaf is a placement node. -/
  leaf_not_place : ∀ ℓ : I, IsNonRootLeaf hT r ℓ → isPlace ℓ = false
  /-- Each non-root leaf receives a singleton edge cone captured by its parent bag. -/
  leaf_cone_captured : ∀ ℓ : I, IsNonRootLeaf hT r ℓ →
    ∃ e, γ (hT.treeParent r ℓ) ℓ = {e} ∧
      IsCapturedBy (loopClosure G) (bag (hT.treeParent r ℓ)) e
  /-- Every edge from a parent to a placement child is exact. -/
  place_exact : ∀ p c : I, hT.IsChild r p c → isPlace c = true → IsExactEdge (loopClosure G) γ p c
  /-- At a placement child, a fresh vertex `v ∉ bag p` is inserted into the bag. -/
  place_spec : ∀ p c : I, hT.IsChild r p c → isPlace c = true →
    ∃ v : V, placedVertex c = some v ∧ v ∉ bag p ∧ bag c = insert v (bag p)
  /-- At a non-placement child, the bag is a subset of its parent's bag. -/
  nonPlace_subset : ∀ p c : I, hT.IsChild r p c → isPlace c = false → bag c ⊆ bag p
  /-- At a non-placement internal child, the bag is a proper subset of its parent's bag. -/
  nonPlace_internal_ssubset : ∀ p c : I, hT.IsChild r p c → isPlace c = false →
    ¬ IsNonRootLeaf hT r c → bag c ⊂ bag p
  /-- A node is branching iff it places a vertex whose self-loop lies in its incoming cone. -/
  branching_iff : ∀ t : I, isBranching t = true ↔
    isPlace t = true ∧ ∃ p v, hT.IsChild r p t ∧ placedVertex t = some v ∧ s(v, v) ∈ γ p t
  /-- Every outgoing child cone of a non-leaf node is a single edge component relative to its
  bag. -/
  child_cone_is_component : ∀ s c : I, ¬ IsNonRootLeaf hT r s → hT.IsChild r s c →
    ∃ e ∈ γ s c, γ s c = edgeComponent (loopClosure G) (bag s) e
  /-- Outgoing child cones of an internal node equal the union of edge components of incoming
  edges relative to its bag. -/
  internal_children_union : ∀ p s : I, hT.IsChild r p s → ¬ IsNonRootLeaf hT r s →
    (⋃ c ∈ hT.children r s, γ s c) = ⋃ e ∈ γ p s, edgeComponent (loopClosure G) (bag s) e
  /-- Incoming edges at an internal node are not yet captured by the parent's bag. -/
  internal_incoming_uncaptured : ∀ p s : I, hT.IsChild r p s → ¬ IsNonRootLeaf hT r s →
    ∀ e ∈ γ p s, ¬ IsCapturedBy (loopClosure G) (bag p) e

namespace StrategyTree

/-- Every tree edge incident to the root of a strategy tree is exact. -/
theorem root_edges_exact {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) {c : S.I} (hc : S.hT.IsChild S.r S.r c) :
    IsExactEdge (loopClosure G) S.γ S.r c := by
  have hnc_leaf : ¬ IsNonRootLeaf S.hT S.r c := fun hleaf ↦ by
    obtain ⟨e, heq, hcap⟩ := S.leaf_cone_captured c hleaf
    rw [S.hT.isAncestor_treeParent_of_isChild hc, S.preTD.bag_root] at hcap
    have hsub := S.preTD.cone_subset_edgeSet hc.adj
    rw [← S.hT.isAncestor_treeParent_of_isChild hc, heq] at hsub
    obtain ⟨x, _, hl⟩ := (loopClosure G).exists_isLink_of_mem_edgeSet (hsub (mem_singleton e))
    exact isCapturedBy_iff.mp hcap x hl.inc_left
  cases hpl : S.isPlace c with
  | true => exact S.place_exact S.r c hc hpl
  | false =>
    have hss := S.nonPlace_internal_ssubset S.r c hc hpl hnc_leaf
    rw [S.preTD.bag_root] at hss; exact (hss.2 (empty_subset _)).elim

/-- Every branching node is a placement node. -/
theorem branching_implies_place {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) {t : S.I} (h : S.isBranching t = true) :
    S.isPlace t = true := ((S.branching_iff t).mp h).1

/-- On any root-to-node path, the number of branching nodes is at most `q`. -/
theorem branching_count_le {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (t : S.I) :
    ((@Finset.erase _ (Classical.decEq S.I)
      (@SimpleGraph.IsTree.ancestorFinset _ S.T S.hT (Classical.decEq S.I) S.r t) S.r).filter
      (fun s ↦ S.isBranching s = true)).card ≤ q := by
  refine le_trans (Finset.card_le_card fun s hs ↦ ?_) (S.place_count_le t)
  simp only [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, S.branching_implies_place hs.2⟩

/-- A strategy tree satisfies `HasPreTdDepthLe S.hT S.r S.bag q`. -/
theorem depth_le {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) : HasPreTdDepthLe S.hT S.r S.bag q := by
  classical
  rw [hasPreTdDepthLe_iff]; intro t
  let _ : DecidableEq S.I := Classical.decEq S.I
  rw [preTdNodeDepth_eq_sum]
  let A := (S.hT.ancestorFinset S.r t).erase S.r
  calc ∑ s ∈ A, (S.bag s \ S.bag (S.hT.treeParent S.r s)).ncard
      ≤ ∑ s ∈ A, (if S.isPlace s = true then 1 else 0) := Finset.sum_le_sum fun s hs ↦ by
        have hps := S.hT.isChild_treeParent (Finset.mem_erase.mp hs).1
        cases hp : S.isPlace s with
        | false =>
          rw [Set.sdiff_eq_empty.mpr (S.nonPlace_subset _ s hps hp), Set.ncard_empty]; simp
        | true =>
          obtain ⟨v, _, hv, hbag⟩ := S.place_spec _ s hps hp
          rw [hbag, Set.insert_sdiff_of_notMem _ hv, Set.sdiff_self, insert_empty_eq,
            Set.ncard_singleton]; simp
    _ = (A.filter (fun s ↦ S.isPlace s = true)).card := by rw [Finset.card_filter]
    _ ≤ q := S.place_count_le t

/-- Every edge $e \in E(G^\circ)$ appears as a singleton leaf cone $\gamma(p_\ell, \ell) = \{e\}$
for some non-root leaf $\ell$. -/
theorem exists_leaf_cone_eq_singleton {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) {e : Sym2 V} (he : e ∈ E(loopClosure G)) :
    ∃ ℓ : S.I, IsNonRootLeaf S.hT S.r ℓ ∧ S.γ (S.hT.treeParent S.r ℓ) ℓ = {e} := by
  classical
  let _ : Finite S.I := S.finiteI
  let A : Set S.I := { t : S.I | t = S.r ∨ (t ≠ S.r ∧ e ∈ S.γ (S.hT.treeParent S.r t) t) }
  obtain ⟨t, htA, htmax⟩ :=
    (Set.toFinite A).toFinset.exists_max_image (S.T.vertexLength S.r) ⟨S.r, by simp [A]⟩
  rw [Set.Finite.mem_toFinset] at htA
  have ht_leaf : IsNonRootLeaf S.hT S.r t := by
    by_contra hnl
    have step : ∀ {c : S.I}, S.hT.IsChild S.r t c → e ∈ S.γ t c → False := fun {c} htc hec ↦ by
      have hle := htmax c ((Set.Finite.mem_toFinset _).mpr
        (Or.inr ⟨htc.ne_root, by rwa [S.hT.isAncestor_treeParent_of_isChild htc]⟩))
      have hlen := htc.vertexLength_eq; omega
    rcases htA with rfl | ⟨htr, het⟩
    · have hunion := (S.preTD.node_partition S.r).biUnion_eq_of_not_isNonRootLeaf hnl
      rw [neighborSet_root_eq_children S.hT S.r] at hunion
      rcases mem_iUnion₂.mp (hunion ▸ he) with ⟨c, hc, hec⟩
      exact step (S.hT.mem_children_iff.mp hc) hec
    · have hunion := S.internal_children_union _ t (S.hT.isChild_treeParent htr) hnl
      have he_mem : e ∈ ⋃ c ∈ S.hT.children S.r t, S.γ t c := by
        rw [hunion]; exact mem_biUnion het (mem_edgeComponent_self he)
      rcases mem_iUnion₂.mp he_mem with ⟨c, hc, hec⟩
      exact step (S.hT.mem_children_iff.mp hc) hec
  refine ⟨t, ht_leaf, ?_⟩
  rcases htA with htr | ⟨_, het⟩
  · exact ((isNonRootLeaf_iff.mp ht_leaf).1 htr).elim
  · obtain ⟨e', heq, _⟩ := S.leaf_cone_captured t ht_leaf
    rw [heq, mem_singleton_iff] at het; subst het; exact heq

/-! ### 2. Monotonicity and Self-Loop Characterizations -/

private theorem walk_avoiding_edgeBoundary_same_mem {V β : Type*} {H : Graph V β} (A : Set β)
    {u v : V} (w : H.Walk u v) (hw : ∀ z ∈ w.support, z ∉ edgeBoundary H A)
    {e e' : β} (he : e ∈ A) (hu : H.Inc e u) (he' : e' ∉ A) (hv : H.Inc e' v) : False := by
  induction w generalizing e with
  | nil =>
    exact hw _ (Graph.Walk.start_mem_support _) (mem_edgeBoundary_iff.mpr ⟨e, he, e', he', hu, hv⟩)
  | @cons a _ _ f hab _ ih =>
    by_cases hf : f ∈ A
    · exact ih (fun z hz ↦ hw z (by rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz))
        hf hab.inc_right hv
    · exact hw a (Graph.Walk.start_mem_support _)
        (mem_edgeBoundary_iff.mpr ⟨e, he, f, hf, hu, hab.inc_left⟩)

/-- For a parent-child edge $(p, c)$, $(p, c)$ is exact if and only if every edge component
$\gamma^{\beta(c)}_e$ for $e \in \gamma(p, c)$ remains contained in $\gamma(p, c)$. -/
theorem monotone_iff_exact {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) {p c : S.I} (hpc : S.hT.IsChild S.r p c) :
    IsExactEdge (loopClosure G) S.γ p c ↔
      ∀ e ∈ S.γ p c, edgeComponent (loopClosure G) (S.bag c) e ⊆ S.γ p c := by
  constructor
  · intro hex e he e' he'
    have hbd : edgeBoundary (loopClosure G) (S.γ p c) ⊆ S.bag c := by
      rw [S.preTD.edgeBoundary_eq_of_isExactEdge hpc.adj hex]
      exact (edgeBoundary_subset_nodePartBoundary _ S.hT S.r S.γ hpc.adj.symm).trans
        (S.preTD.boundary_subset c)
    rcases mem_edgeComponent_iff_exists_walk.mp he' with
      ⟨_, rfl⟩ | ⟨u, v, hu, hv, _, _, w, hw⟩
    · exact he
    · by_contra he'n
      exact walk_avoiding_edgeBoundary_same_mem (S.γ p c) w (fun z hz hzb ↦ hw z hz (hbd hzb))
        he hu he'n hv
  · intro hsub
    by_cases hleaf : IsNonRootLeaf S.hT S.r c
    · have hex := S.leaf_exact c hleaf; rwa [S.hT.isAncestor_treeParent_of_isChild hpc] at hex
    · rw [isExactEdge_iff]
      refine Subset.antisymm (union_subset (S.preTD.cone_subset_edgeSet hpc.adj)
        (S.preTD.cone_subset_edgeSet hpc.adj.symm)) fun e₀ he₀ ↦ ?_
      have hunion := (S.preTD.node_partition c).biUnion_eq_of_not_isNonRootLeaf hleaf
      rw [neighborSet_eq_insert_treeParent S.hT hpc.ne_root,
        S.hT.isAncestor_treeParent_of_isChild hpc, biUnion_insert] at hunion
      rw [← hunion] at he₀
      rcases he₀ with hcp | he_ch
      · exact Or.inr hcp
      · rw [S.internal_children_union p c hpc hleaf] at he_ch
        rcases mem_iUnion₂.mp he_ch with ⟨e, he, he₀_comp⟩; exact Or.inl (hsub e he he₀_comp)

/-- If a parent-child edge $(p, c)$ is not exact, then $c$ is a non-placement internal node with
$\beta(c) \subsetneq \beta(p)$. -/
theorem strict_subset_of_not_exact {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) {p c : S.I} (hpc : S.hT.IsChild S.r p c)
    (hnex : ¬ IsExactEdge (loopClosure G) S.γ p c) :
    S.isPlace c = false ∧ ¬ IsNonRootLeaf S.hT S.r c ∧ S.bag c ⊂ S.bag p := by
  have hnp : S.isPlace c = false := by
    by_contra hpl; exact hnex (S.place_exact p c hpc (by cases h : S.isPlace c <;> simp_all))
  have hnl : ¬ IsNonRootLeaf S.hT S.r c := fun hleaf ↦ hnex <| by
    have hex := S.leaf_exact c hleaf; rwa [S.hT.isAncestor_treeParent_of_isChild hpc] at hex
  exact ⟨hnp, hnl, S.nonPlace_internal_ssubset p c hpc hnp hnl⟩

/-- At any non-leaf node $s$, for every $v \in \beta(s)$, either $s \ne r$ and
$s(v, v) \in \gamma(s, p_s)$, or $s$ has a child $c$ with $\gamma(s, c) = \{s(v, v)\}$. -/
theorem selfLoops_gamma {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) {s : S.I} (hnl : ¬ IsNonRootLeaf S.hT S.r s) {v : V}
    (hv : v ∈ S.bag s) :
    (s ≠ S.r ∧ s(v, v) ∈ S.γ s (S.hT.treeParent S.r s)) ∨
      ∃ c : S.I, S.hT.IsChild S.r s c ∧ S.γ s c = {s(v, v)} := by
  have hsr : s ≠ S.r := by rintro rfl; rw [S.preTD.bag_root] at hv; exact hv
  have hunion := (S.preTD.node_partition s).biUnion_eq_of_not_isNonRootLeaf hnl
  have hloop : s(v, v) ∈ E(loopClosure G) := by simp
  rw [← hunion, neighborSet_eq_insert_treeParent S.hT hsr, biUnion_insert] at hloop
  rcases hloop with hp | hc
  · exact Or.inl ⟨hsr, hp⟩
  · rcases mem_iUnion₂.mp hc with ⟨c, hch, hmem⟩
    have hsc := S.hT.mem_children_iff.mp hch
    obtain ⟨_, _, heq⟩ := S.child_cone_is_component s c hnl hsc; rw [heq] at hmem
    refine Or.inr ⟨c, hsc, ?_⟩
    rw [heq, ← edgeComponent_eq_of_mem hmem, edgeComponent_loopClosure_selfLoop_of_mem G hv]

/-- For any non-isolated vertex $v$ in $G$ and any node $s$, $s$ has a child $c$ with
$\gamma(s, c) = \{s(v, v)\}$ if and only if $s$ is a branching node with `placedVertex s = some v`.
-/
theorem selfLoops_iff {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) {v : V} (hadj : ∃ u : V, G.Adj v u) (s : S.I) :
    (∃ c : S.I, S.hT.IsChild S.r s c ∧ S.γ s c = {s(v, v)}) ↔
      S.isBranching s = true ∧ S.placedVertex s = some v := by
  constructor
  · rintro ⟨c, hsc, heq⟩
    have hs_nleaf : ¬ IsNonRootLeaf S.hT S.r s := fun hl ↦ hl.not_isChild hsc
    have hv_bag : v ∈ S.bag s := by
      by_contra hv_not; obtain ⟨u, huv⟩ := hadj
      obtain ⟨e, hec, hcomp⟩ := S.child_cone_is_component s c hs_nleaf hsc
      rw [heq, mem_singleton_iff] at hec; subst hec; rw [heq] at hcomp
      have hvu : s(v, u) ∈ edgeComponent (loopClosure G) (S.bag s) s(v, v) := by
        rw [mem_edgeComponent_loopClosure_selfLoop_iff hv_not]
        refine ⟨by simp [huv], v, ?_, hv_not, .nil, by simp [hv_not]⟩
        exact loopClosure_inc_iff.mpr ⟨Or.inr (G.mem_edgeSet.mpr huv), Sym2.mem_mk_left v u⟩
      rw [← hcomp, mem_singleton_iff] at hvu
      exact huv.ne (by simpa using congrArg Sym2.IsDiag hvu)
    have hsr : s ≠ S.r := by rintro rfl; rw [S.preTD.bag_root] at hv_bag; exact hv_bag
    let p := S.hT.treeParent S.r s; have hps := S.hT.isChild_treeParent hsr
    have h_svv_in : s(v, v) ∈ S.γ p s := by
      have hmem : s(v, v) ∈ ⋃ c' ∈ S.hT.children S.r s, S.γ s c' :=
        mem_biUnion (S.hT.mem_children_iff.mpr hsc) (by rw [heq]; rfl)
      rw [S.internal_children_union p s hps hs_nleaf] at hmem
      rcases mem_iUnion₂.mp hmem with ⟨e, he_in, h_svv_comp⟩
      have he_eq := edgeComponent_eq_of_mem h_svv_comp
      rw [edgeComponent_loopClosure_selfLoop_of_mem G hv_bag] at he_eq
      have he_mem := mem_edgeComponent_self (X := S.bag s)
        (S.preTD.cone_subset_edgeSet hps.adj he_in)
      rw [← he_eq, mem_singleton_iff] at he_mem; rwa [← he_mem]
    have hv_not_p : v ∉ S.bag p := by
      simpa [isCapturedBy_loopClosure_selfLoop_iff] using
        S.internal_incoming_uncaptured p s hps hs_nleaf s(v, v) h_svv_in
    have hpl : S.isPlace s = true := by
      by_contra hnp
      exact hv_not_p (S.nonPlace_subset p s hps (by cases h : S.isPlace s <;> simp_all) hv_bag)
    obtain ⟨w, hplaced, _, hbag⟩ := S.place_spec p s hps hpl
    obtain rfl : w = v := by
      rw [hbag, mem_insert_iff] at hv_bag; exact (hv_bag.resolve_right hv_not_p).symm
    exact ⟨(S.branching_iff s).mpr ⟨hpl, p, w, hps, hplaced, h_svv_in⟩, hplaced⟩
  · rintro ⟨hbr, hpl⟩
    obtain ⟨hplace, p, w, hps, hplaced, hmem⟩ := (S.branching_iff s).mp hbr
    obtain ⟨w', hplaced', _, hbag⟩ := S.place_spec p s hps hplace
    obtain rfl : w = v := Option.some.inj (hplaced.symm.trans hpl)
    obtain rfl : w' = w := Option.some.inj (hplaced'.symm.trans hpl)
    have hv_bag : w' ∈ S.bag s := by rw [hbag]; exact mem_insert _ _
    have hs_nleaf : ¬ IsNonRootLeaf S.hT S.r s := fun hl ↦ by
      have hfalse := S.leaf_not_place s hl; rw [hplace] at hfalse; cases hfalse
    have h_svv_mem : s(w', w') ∈ ⋃ c ∈ S.hT.children S.r s, S.γ s c := by
      rw [S.internal_children_union p s hps hs_nleaf]
      exact mem_biUnion hmem (mem_edgeComponent_self (by simp))
    rcases mem_iUnion₂.mp h_svv_mem with ⟨c, hc, h_svv_c⟩
    have hsc := S.hT.mem_children_iff.mp hc
    obtain ⟨_, _, heq⟩ := S.child_cone_is_component s c hs_nleaf hsc; rw [heq] at h_svv_c
    refine ⟨c, hsc, ?_⟩
    rw [heq, ← edgeComponent_eq_of_mem h_svv_c, edgeComponent_loopClosure_selfLoop_of_mem G hv_bag]

end StrategyTree

/-! ### 3. Strategy Tree Extraction from Edge-Cop Winning Strategies -/

/-- Strict-progress decomposition of a winning position `(X, e, rem)` in `loopClosure G` when `e`
is not yet captured by `X`: either a strict drop `X' ⊂ X` wins with the same budget, or a fresh
placement `v ∉ X` wins with strictly smaller budget `m` (`m + 1 ≤ rem`). -/
theorem exists_strict_step_of_edgeCopWinFrom {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {X : Set V} {e : Sym2 V} {rem : ℕ} (hwin : EdgeCopWinFrom (loopClosure G) k X e rem)
    (he : e ∈ E(loopClosure G)) (hnc : ¬ IsCapturedBy (loopClosure G) X e) :
    (∃ X' ⊂ X, X'.Finite ∧ X'.ncard ≤ k ∧
      ∀ e' ∈ edgeComponent (loopClosure G) X' e, ¬ IsCapturedBy (loopClosure G) X' e' →
        EdgeCopWinFrom (loopClosure G) k X' e' rem) ∨
    (∃ (m : ℕ) (v : V), m + 1 ≤ rem ∧ v ∉ X ∧ (insert v X).Finite ∧ (insert v X).ncard ≤ k ∧
      ∀ e' ∈ edgeComponent (loopClosure G) X e, ¬ IsCapturedBy (loopClosure G) (insert v X) e' →
        EdgeCopWinFrom (loopClosure G) k (insert v X) e' m) := by
  induction hwin with
  | @drop X X' e rem hsub hX' hwin' ih =>
    by_cases hssub : X' ⊂ X
    · exact Or.inl ⟨X', hssub, hX'.1, hX'.2, hwin'⟩
    · obtain rfl : X' = X := hsub.antisymm fun x hx ↦
        by_contra fun hnx ↦ hssub ⟨hsub, fun h ↦ hnx (h hx)⟩
      exact ih e (mem_edgeComponent_self he) hnc he hnc
  | @place X v e rem hfin hcard hwin' ih =>
    by_cases hv : v ∈ X
    · have hins : insert v X = X := insert_eq_of_mem hv
      have hnc' : ¬ IsCapturedBy (loopClosure G) (insert v X) e := by rwa [hins]
      rcases ih e (mem_edgeComponent_self he) hnc' he hnc' with
        ⟨X', hssub, hX'fin, hX'card, hw⟩ | ⟨m, v', hm, hv', hfin', hcard', hw⟩
      · rw [hins] at hssub
        exact Or.inl ⟨X', hssub, hX'fin, hX'card,
          fun e' he' hnc'' ↦ (hw e' he' hnc'').mono_rem (Nat.le_succ rem)⟩
      · rw [hins] at hv' hfin' hcard' hw; exact Or.inr ⟨m, v', by omega, hv', hfin', hcard', hw⟩
    · exact Or.inr ⟨rem, v, le_rfl, hv, hfin, hcard, hwin'⟩

private structure StratNode (V : Type*) where
  bag : Set V
  inCone : Set (Sym2 V)
  isPlace : Bool
  isBranching : Bool
  placed : Option V
  children : List (StratNode V)

private def StratStepSpec {V : Type*} (X_p : Set V) (rem : ℕ) (t : StratNode V) (rem_c : ℕ) :
    Prop :=
  (t.isPlace = false ∧ t.isBranching = false ∧ t.placed = none ∧
    t.bag ⊂ X_p ∧ rem_c = rem) ∨
  (∃ v : V, t.isPlace = true ∧ t.placed = some v ∧ v ∉ X_p ∧ t.bag = insert v X_p ∧
    (t.isBranching = true ↔ s(v, v) ∈ t.inCone) ∧ rem_c + 1 ≤ rem)

private inductive StratSubtreeSpec {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Set V → ℕ → StratNode V → Prop
  | leaf {X_p : Set V} {rem : ℕ} {t : StratNode V} {e : Sym2 V}
      (hfin : t.bag.Finite) (hcard : t.bag.ncard ≤ k)
      (hcomp : ∃ e₀ ∈ t.inCone, t.inCone = edgeComponent (loopClosure G) X_p e₀)
      (hch : t.children = []) (hnp : t.isPlace = false) (hnb : t.isBranching = false)
      (hpl : t.placed = none) (hsub : t.bag ⊆ X_p) (hcone : t.inCone = {e})
      (hcap : IsCapturedBy (loopClosure G) X_p e)
      (hbag : t.bag = {v : V | (loopClosure G).Inc e v}) :
      StratSubtreeSpec G k X_p rem t
  | internal {X_p : Set V} {rem rem_c : ℕ} {t : StratNode V}
      (hfin : t.bag.Finite) (hcard : t.bag.ncard ≤ k)
      (hcomp : ∃ e₀ ∈ t.inCone, t.inCone = edgeComponent (loopClosure G) X_p e₀)
      (hch_ne : t.children ≠ []) (huncap : ∀ e ∈ t.inCone, ¬ IsCapturedBy (loopClosure G) X_p e)
      (hnodup : (t.children.map StratNode.inCone).Nodup)
      (hunion : (⋃ ch ∈ t.children, ch.inCone) =
        ⋃ e ∈ t.inCone, edgeComponent (loopClosure G) t.bag e)
      (hch_comp : ∀ ch ∈ t.children,
        ∃ e ∈ ch.inCone, ch.inCone = edgeComponent (loopClosure G) t.bag e)
      (hstep : StratStepSpec X_p rem t rem_c)
      (hch_spec : ∀ ch ∈ t.children, StratSubtreeSpec G k t.bag rem_c ch) :
      StratSubtreeSpec G k X_p rem t

private structure StratLeafSpec {V : Type*} (G : SimpleGraph V) (X_p : Set V)
    (t : StratNode V) : Prop where
  np : t.isPlace = false
  nb : t.isBranching = false
  sub : t.bag ⊆ X_p
  coneE : t.inCone ⊆ E(loopClosure G)
  cone_cap : ∃ e, t.inCone = {e} ∧ IsCapturedBy (loopClosure G) X_p e ∧
    t.bag = {v : V | (loopClosure G).Inc e v}

private structure StratIntSpec {V : Type*} (G : SimpleGraph V) (X_p : Set V)
    (t : StratNode V) : Prop where
  coneE : t.inCone ⊆ E(loopClosure G)
  comp : ∃ e₀ ∈ t.inCone, t.inCone = edgeComponent (loopClosure G) X_p e₀
  uncap : ∀ e ∈ t.inCone, ¬ IsCapturedBy (loopClosure G) X_p e
  nodup : (t.children.map StratNode.inCone).Nodup
  union : (⋃ ch ∈ t.children, ch.inCone) =
    ⋃ e ∈ t.inCone, edgeComponent (loopClosure G) t.bag e
  ch_comp : ∀ ch ∈ t.children, ∃ e ∈ ch.inCone, ch.inCone = edgeComponent (loopClosure G) t.bag e
  step : (t.isPlace = false ∧ t.isBranching = false ∧ t.bag ⊂ X_p) ∨
    (∃ v : V, t.isPlace = true ∧ t.placed = some v ∧ v ∉ X_p ∧ t.bag = insert v X_p ∧
      (t.isBranching = true ↔ s(v, v) ∈ t.inCone))

private theorem StratSubtreeSpec.bag_fin_card {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {X_p : Set V} {rem : ℕ} {t : StratNode V} (h : StratSubtreeSpec G k X_p rem t) :
    t.bag.Finite ∧ t.bag.ncard ≤ k := by
  cases h with | leaf h1 h2 => exact ⟨h1, h2⟩ | internal h1 h2 => exact ⟨h1, h2⟩

private theorem StratSubtreeSpec.leaf_of_children_eq_nil {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {X_p : Set V} {rem : ℕ} {t : StratNode V} (h : StratSubtreeSpec G k X_p rem t)
    (hch : t.children = []) : StratLeafSpec G X_p t := by
  cases h with
  | leaf _ _ hcomp _ hnp hnb _ hsub hcone hcap hbag =>
    rcases hcomp with ⟨e₀, _, hc⟩
    exact ⟨hnp, hnb, hsub, hc ▸ edgeComponent_subset_edgeSet _ _ e₀, _, hcone, hcap, hbag⟩
  | internal _ _ _ hne => exact (hne hch).elim

private theorem StratSubtreeSpec.internal_of_children_ne_nil {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {X_p : Set V} {rem : ℕ} {t : StratNode V} (h : StratSubtreeSpec G k X_p rem t)
    (hch : t.children ≠ []) : StratIntSpec G X_p t := by
  cases h with
  | leaf _ _ _ hemp => exact (hch hemp).elim
  | internal _ _ hcomp _ huncap hnd hunion hch_comp hstep _ =>
    rcases hcomp with ⟨e₀, he₀, hc⟩
    refine ⟨hc ▸ edgeComponent_subset_edgeSet _ _ e₀, ⟨e₀, he₀, hc⟩, huncap, hnd, hunion,
      hch_comp, ?_⟩
    rcases hstep with ⟨hnp, hnb, _, hss, _⟩ | ⟨v, hpl, hplaced, hv, hbag, hbr, _⟩
    · exact Or.inl ⟨hnp, hnb, hss⟩
    · exact Or.inr ⟨v, hpl, hplaced, hv, hbag, hbr⟩

private theorem not_isCapturedBy_of_mem_edgeComponent {V β : Type*} {H : Graph V β} {X : Set V}
    {e₁ e₂ : β} (hnc : ¬ IsCapturedBy H X e₁) (he : e₂ ∈ edgeComponent H X e₁) :
    ¬ IsCapturedBy H X e₂ := fun hcap ↦ by
  have hsing := edgeComponent_eq_singleton_of_captured (edgeComponent_subset_edgeSet H X e₁ he)
    (isCapturedBy_iff.mp hcap)
  have he₁_mem : e₁ ∈ edgeComponent H X e₂ := by
    rw [edgeComponent_eq_of_mem he]
    exact mem_edgeComponent_self (mem_edgeSet_of_mem_edgeComponent he)
  rw [hsing, mem_singleton_iff] at he₁_mem; exact hnc (he₁_mem ▸ hcap)

private theorem simple_walk_to_loopClosure_reachable {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : (loopClosure G).Reachable u v := by
  induction p with
  | nil => exact Graph.Reachable.refl (by simp)
  | @cons _ _ _ hadj _ ih =>
    exact (Graph.IsLink.reachable (loopClosure_isLink_iff.mpr ⟨rfl, Or.inr hadj⟩)).trans ih

private theorem loopClosure_walk_to_simple_reachable {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : (loopClosure G).Walk u v) : G.Reachable u v := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons _ _ _ _ hlink _ ih =>
    exact (loopClosure_isLink_iff.mp hlink).2.elim (fun h ↦ h ▸ ih)
      fun h ↦ (Adj.reachable h).trans ih

private theorem edgeComponent_loopClosure_empty_eq_component {V : Type*} {G : SimpleGraph V}
    (C : (loopClosure G).ConnectedComponent) {v : V} (hv : v ∈ V(C.val)) :
    edgeComponent (loopClosure G) ∅ s(v, v) = E(C.val) := by
  ext e'; rw [mem_edgeComponent_loopClosure_selfLoop_iff (notMem_empty v)]; constructor
  · rintro ⟨_, r', hr'inc, _, q, _⟩
    exact C.property.isClosedSubgraph.closed hr'inc
      (C.property.isClosedSubgraph.mem_vertexSet_of_reachable hv
        (simple_walk_to_loopClosure_reachable q))
  · intro he'C
    obtain ⟨a, _, hal⟩ := C.val.exists_isLink_of_mem_edgeSet he'C
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp
      ((C.property.connected.reachable hv hal.left_mem).mono C.property.le)
    obtain ⟨q⟩ := loopClosure_walk_to_simple_reachable p
    exact ⟨C.property.le.edgeSet_mono he'C, a, (hal.mono C.property.le).inc_left,
      notMem_empty a, q, by simp⟩

private theorem edgeBoundary_biUnion_edgeComponent_subset {V β : Type*} {H : Graph V β}
    (X : Set V) (S : Set β) : edgeBoundary H (⋃ e ∈ S, edgeComponent H X e) ⊆ X := by
  intro v hv; rcases mem_edgeBoundary_iff.mp hv with ⟨e₁, he₁, e₂, he₂, hinc₁, hinc₂⟩
  by_contra hvX; rcases mem_iUnion₂.mp he₁ with ⟨e, heS, he₁_mem⟩
  apply he₂ (mem_biUnion heS ?_)
  rw [← edgeComponent_eq_of_mem he₁_mem, mem_edgeComponent_iff_exists_walk]
  exact Or.inr ⟨v, v, hinc₁, hinc₂, hvX, hvX, .nil, by simp [hvX]⟩

private noncomputable def conesFrom {V : Type*} [Finite V] (H : Graph V (Sym2 V))
    (X : Set V) (S : Set (Sym2 V)) : List (Set (Sym2 V)) := by
  classical exact ((Set.toFinite S).toFinset.image (edgeComponent H X)).toList

private theorem mem_conesFrom_iff {V : Type*} [Finite V] {H : Graph V (Sym2 V)}
    {X : Set V} {S : Set (Sym2 V)} {c : Set (Sym2 V)} :
    c ∈ conesFrom H X S ↔ ∃ e ∈ S, c = edgeComponent H X e := by
  classical
  simp only [conesFrom, Finset.mem_toList, Finset.mem_image, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩

private theorem edgeComponent_mem_conesFrom {V : Type*} [Finite V] (H : Graph V (Sym2 V))
    (X : Set V) {S : Set (Sym2 V)} {e : Sym2 V} (he : e ∈ S) :
    edgeComponent H X e ∈ conesFrom H X S := mem_conesFrom_iff.mpr ⟨e, he, rfl⟩

private theorem map_inCone_attach_map {V : Type*} (L : List (Set (Sym2 V)))
    (f : { c : Set (Sym2 V) // c ∈ L } → StratNode V) (hf : ∀ x, (f x).inCone = x.val) :
    (L.attach.map f).map StratNode.inCone = L :=
  List.ext_getElem (by simp) fun i _ hi₂ ↦ by simp [hf ⟨L[i], List.getElem_mem hi₂⟩]

private theorem children_biUnion_of_map_eq {V : Type*} [Finite V] (H : Graph V (Sym2 V))
    {X : Set V} {S : Set (Sym2 V)} {children : List (StratNode V)}
    (hmap : children.map StratNode.inCone = conesFrom H X S) :
    (⋃ ch ∈ children, ch.inCone) = ⋃ e ∈ S, edgeComponent H X e := by
  ext f; simp only [mem_iUnion, exists_prop]; constructor
  · rintro ⟨ch, hch, hf⟩
    obtain ⟨e, he, heq⟩ := mem_conesFrom_iff.mp (hmap ▸ List.mem_map_of_mem hch)
    exact ⟨e, he, heq ▸ hf⟩
  · rintro ⟨e, he, hf⟩
    have hc := edgeComponent_mem_conesFrom H X he; rw [← hmap, List.mem_map] at hc
    rcases hc with ⟨ch, hch, heq⟩; exact ⟨ch, hch, heq.symm ▸ hf⟩

private theorem children_comp_of_map_eq {V : Type*} [Finite V] {H : Graph V (Sym2 V)}
    {X : Set V} {S : Set (Sym2 V)} (hSE : S ⊆ E(H)) {children : List (StratNode V)}
    (hmap : children.map StratNode.inCone = conesFrom H X S) :
    ∀ ch ∈ children, ∃ e ∈ ch.inCone, ch.inCone = edgeComponent H X e := fun _ hch ↦ by
  obtain ⟨e, he, heq⟩ := mem_conesFrom_iff.mp (hmap ▸ List.mem_map_of_mem hch)
  exact ⟨e, heq ▸ mem_edgeComponent_self (hSE he), heq⟩

private structure BuildStep {V : Type*} (G : SimpleGraph V) (k rem : ℕ)
    (X_p : Set V) (cone : Set (Sym2 V)) where
  X' : Set V
  rem_c : ℕ
  isPl : Bool
  isBr : Bool
  pl : Option V
  fin : X'.Finite
  card : X'.ncard ≤ k
  dec : rem_c * (Nat.card V + 1) + X'.ncard < rem * (Nat.card V + 1) + X_p.ncard
  spec : StratStepSpec X_p rem ⟨X', cone, isPl, isBr, pl, []⟩ rem_c
  win : ∀ e ∈ cone, ∀ e₁ ∈ edgeComponent (loopClosure G) X' e,
    EdgeCopWinFrom (loopClosure G) k X' e₁ rem_c

private noncomputable def buildSubtree {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (rem : ℕ) → (X_p : Set V) → (cone : Set (Sym2 V)) →
      X_p.Finite → X_p.ncard ≤ k →
      (∃ e₀ ∈ cone, cone = edgeComponent (loopClosure G) X_p e₀) →
      (∀ e ∈ cone, EdgeCopWinFrom (loopClosure G) k X_p e rem) →
      { t : StratNode V // t.inCone = cone ∧ StratSubtreeSpec G k X_p rem t }
  | rem, X_p, cone, hX_fin, hX_card, hcomp, hwin => by
    classical
    let ⟨e₀, he₀, hcone_eq⟩ := Classical.indefiniteDescription _ hcomp
    have hconeE : cone ⊆ E(loopClosure G) :=
      hcone_eq ▸ edgeComponent_subset_edgeSet (loopClosure G) X_p e₀
    have he₀E : e₀ ∈ E(loopClosure G) := hconeE he₀
    by_cases hcap : IsCapturedBy (loopClosure G) X_p e₀
    · have hsing : cone = {e₀} :=
        hcone_eq.trans (edgeComponent_eq_singleton_of_captured he₀E (isCapturedBy_iff.mp hcap))
      let bag : Set V := {v : V | (loopClosure G).Inc e₀ v}
      have hbag_sub : bag ⊆ X_p := fun v hv ↦ isCapturedBy_iff.mp hcap v hv
      exact ⟨⟨bag, cone, false, false, none, []⟩, rfl,
        StratSubtreeSpec.leaf (hX_fin.subset hbag_sub)
          ((Set.ncard_le_ncard hbag_sub hX_fin).trans hX_card) ⟨e₀, he₀, hcone_eq⟩
          rfl rfl rfl rfl hbag_sub hsing hcap rfl⟩
    · have huncap_all : ∀ e ∈ cone, ¬ IsCapturedBy (loopClosure G) X_p e :=
        fun e he ↦ not_isCapturedBy_of_mem_edgeComponent hcap (hcone_eq ▸ he)
      have h_or := exists_strict_step_of_edgeCopWinFrom (hwin e₀ he₀) he₀E hcap
      let P_drop : Prop := ∃ X' ⊂ X_p, X'.Finite ∧ X'.ncard ≤ k ∧
        ∀ e' ∈ edgeComponent (loopClosure G) X' e₀, ¬ IsCapturedBy (loopClosure G) X' e' →
          EdgeCopWinFrom (loopClosure G) k X' e' rem
      let step : BuildStep G k rem X_p cone :=
        if hdrop : P_drop then
          let ⟨X', hX'ex⟩ := Classical.indefiniteDescription _ hdrop
          ⟨X', rem, false, false, none, hX'ex.2.1, hX'ex.2.2.1,
            Nat.add_lt_add_left (Set.ncard_lt_ncard hX'ex.1 hX_fin) _,
            Or.inl ⟨rfl, rfl, rfl, hX'ex.1, rfl⟩,
            fun e he e₁ he₁ ↦ by
              obtain ⟨hssub, _, _, hwin'⟩ := hX'ex
              have he₁_in : e₁ ∈ edgeComponent (loopClosure G) X' e₀ := by
                have := edgeComponent_mono_of_subset hssub.1 he₀E (hcone_eq ▸ he)
                rwa [← edgeComponent_eq_of_mem this]
              exact hwin' e₁ he₁_in (not_isCapturedBy_of_mem_edgeComponent
                (fun hc ↦ hcap (hc.mono hssub.1)) he₁_in)⟩
        else
          let ⟨m, hm_ex⟩ := Classical.indefiniteDescription _ (h_or.resolve_left hdrop)
          let ⟨v, hv_ex⟩ := Classical.indefiniteDescription _ hm_ex
          let X' := insert v X_p
          have hlt : m * (Nat.card V + 1) + X'.ncard < rem * (Nat.card V + 1) + X_p.ncard := by
            have hle : X'.ncard ≤ Nat.card V := by
              simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ X') Set.finite_univ
            have hmul := Nat.mul_le_mul_right (Nat.card V + 1) hv_ex.1
            rw [Nat.add_one_mul] at hmul; omega
          ⟨X', m, true, decide (s(v, v) ∈ cone), some v,
            hv_ex.2.2.1, hv_ex.2.2.2.1, hlt,
            Or.inr ⟨v, rfl, rfl, hv_ex.2.1, rfl, by simp [decide_eq_true_eq], hv_ex.1⟩,
            fun e he e₁ he₁ ↦ by
              obtain ⟨_, _, hfin', hcard', hwin'⟩ := hv_ex
              by_cases hcap₁ : IsCapturedBy (loopClosure G) X' e₁
              · exact EdgeCopWinFrom.of_captured m ⟨hfin', hcard'⟩ hcap₁
              · have he₁_in : e₁ ∈ edgeComponent (loopClosure G) X_p e₀ := by
                  have hsub := edgeComponent_mono_of_subset (subset_insert v X_p) (hconeE he) he₁
                  rwa [← edgeComponent_eq_of_mem (hcone_eq ▸ he)]
                exact hwin' e₁ he₁_in hcap₁⟩
      let childCones := conesFrom (loopClosure G) step.X' cone
      let mkChild (x : { c : Set (Sym2 V) // c ∈ childCones }) :
          { t : StratNode V // t.inCone = x.val ∧ StratSubtreeSpec G k step.X' step.rem_c t } :=
        let ⟨e, he_cone, hce⟩ := Classical.indefiniteDescription _ (mem_conesFrom_iff.mp x.property)
        buildSubtree G k step.rem_c step.X' x.val step.fin step.card
          ⟨e, hce ▸ mem_edgeComponent_self (hconeE he_cone), hce⟩
          fun e₁ he₁ ↦ step.win e he_cone e₁ (hce ▸ he₁)
      let children := childCones.attach.map (fun x ↦ (mkChild x).val)
      have hmap : children.map StratNode.inCone = childCones :=
        map_inCone_attach_map childCones (fun x ↦ (mkChild x).val) (fun x ↦ (mkChild x).property.1)
      exact ⟨⟨step.X', cone, step.isPl, step.isBr, step.pl, children⟩, rfl,
        StratSubtreeSpec.internal step.fin step.card ⟨e₀, he₀, hcone_eq⟩
          (fun hemp ↦ by
            dsimp only at hemp
            have hm : edgeComponent (loopClosure G) step.X' e₀ ∈ childCones :=
              edgeComponent_mem_conesFrom _ _ he₀
            rw [← hmap, hemp] at hm; simp at hm)
          huncap_all (hmap ▸ Finset.nodup_toList _) (children_biUnion_of_map_eq _ hmap)
          (children_comp_of_map_eq hconeE hmap) step.spec
          fun _ hch ↦ by rcases List.mem_map.mp hch with ⟨x, _, rfl⟩; exact (mkChild x).property.2⟩
termination_by rem X_p => rem * (Nat.card V + 1) + X_p.ncard
decreasing_by exact step.dec

private def lookupFwd? {V : Type*} : StratNode V → List ℕ → Option (StratNode V)
  | t, [] => some t | t, i :: rest => (t.children[i]?).bind fun ch ↦ lookupFwd? ch rest

private theorem lookupFwd?_append {V : Type*} (t : StratNode V) (a b : List ℕ) :
    lookupFwd? t (a ++ b) = (lookupFwd? t a).bind (fun u ↦ lookupFwd? u b) := by
  induction a generalizing t with
  | nil => rfl | cons i a ih =>
    simp only [List.cons_append, lookupFwd?]
    cases t.children[i]? with | none => rfl | some ch => exact ih ch

private theorem lookupFwd?_reverse_cons {V : Type*} (root : StratNode V) (i : ℕ) (p : List ℕ) :
    lookupFwd? root (i :: p).reverse =
      (lookupFwd? root p.reverse).bind (fun u ↦ u.children[i]?) := by
  rw [List.reverse_cons, lookupFwd?_append]
  cases lookupFwd? root p.reverse with
  | none => rfl | some u => simp only [Option.bind_some, lookupFwd?]; cases u.children[i]? <;> rfl

private theorem lookupFwd?_reverse_cons_isSome {V : Type*} {root : StratNode V} {i : ℕ}
    {p : List ℕ} (hl : (lookupFwd? root (i :: p).reverse).isSome = true) :
    (lookupFwd? root p.reverse).isSome = true := by
  rw [lookupFwd?_reverse_cons] at hl; cases h : lookupFwd? root p.reverse <;> simp_all

private theorem finite_lookupFwd_domain {V : Type*} (t : StratNode V) :
    { q : List ℕ | (lookupFwd? t q).isSome = true }.Finite := by
  have hsub : { q : List ℕ | (lookupFwd? t q).isSome = true } ⊆
      insert [] (⋃ i : Fin t.children.length,
        (fun r ↦ i.val :: r) '' { r : List ℕ | (lookupFwd? t.children[i.val] r).isSome =
            true }) := by
    intro q hq; cases q with | nil => exact mem_insert _ _ | cons i rest =>
      apply mem_insert_of_mem; simp only [mem_ofPred_eq, lookupFwd?] at hq
      cases hi : t.children[i]? with | none => simp [hi] at hq | some ch =>
        have hilt : i < t.children.length :=
          by_contra fun hge ↦ by rw [List.getElem?_eq_none (by omega)] at hi; cases hi
        obtain rfl : ch = t.children[i] := by
          rw [List.getElem?_eq_getElem hilt] at hi; exact (Option.some.inj hi).symm
        simp only [hi, Option.bind_some] at hq; exact mem_iUnion.mpr ⟨⟨i, hilt⟩, rest, hq, rfl⟩
  refine (Set.Finite.insert [] (Set.finite_iUnion fun (i : Fin t.children.length) ↦
    (finite_lookupFwd_domain t.children[i.val]).image _)).subset hsub
termination_by sizeOf t
decreasing_by
  have hsz := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  cases t; simp only [StratNode.mk.sizeOf_spec] at hsz ⊢; omega

private abbrev TreeAddr {V : Type*} (root : StratNode V) : Type :=
  { p : List ℕ // (lookupFwd? root p.reverse).isSome = true }

private theorem finite_treeAddr {V : Type*} (root : StratNode V) : Finite (TreeAddr root) := by
  have hEq : { p : List ℕ | (lookupFwd? root p.reverse).isSome = true } =
      List.reverse '' { q : List ℕ | (lookupFwd? root q).isSome = true } := by
    ext p; exact ⟨fun hp ↦ ⟨p.reverse, hp, List.reverse_reverse p⟩,
      fun ⟨q, hq, hqp⟩ ↦ hqp ▸ by simpa using hq⟩
  exact (by rw [hEq]; exact (finite_lookupFwd_domain root).image _ :
    { p : List ℕ | (lookupFwd? root p.reverse).isSome = true }.Finite).to_subtype

private abbrev rootAddr {V : Type*} (root : StratNode V) : TreeAddr root := ⟨[], rfl⟩

private def nodeOf {V : Type*} {root : StratNode V} (u : TreeAddr root) : StratNode V :=
  (lookupFwd? root u.val.reverse).get u.property

private def parentAddr {V : Type*} {root : StratNode V} (u : TreeAddr root) : TreeAddr root :=
  ⟨u.val.tail, match hu : u.val with
    | [] => rfl | _ :: _ => lookupFwd?_reverse_cons_isSome (hu ▸ u.property)⟩

private theorem parentAddr_length_lt {V : Type*} {root : StratNode V} {u : TreeAddr root}
    (hne : u ≠ rootAddr root) : (parentAddr u).val.length < u.val.length := by
  rcases u with ⟨_ | ⟨_, _⟩, _⟩; · exact (hne (Subtype.ext rfl)).elim
  · simp [parentAddr]

private theorem nodeOf_cons {V : Type*} {root : StratNode V} {i : ℕ} {p : List ℕ}
    (hl : (lookupFwd? root (i :: p).reverse).isSome = true) :
    ∃ hi : i < (nodeOf (⟨p, lookupFwd?_reverse_cons_isSome hl⟩ : TreeAddr root)).children.length,
      nodeOf (⟨i :: p, hl⟩ : TreeAddr root) =
        (nodeOf (⟨p, lookupFwd?_reverse_cons_isSome hl⟩ : TreeAddr root)).children[i] := by
  have hp := lookupFwd?_reverse_cons_isSome hl
  have hget : lookupFwd? root p.reverse = some (nodeOf (⟨p, hp⟩ : TreeAddr root)) :=
    (Option.some_get hp).symm
  have hbind := lookupFwd?_reverse_cons root i p; rw [hget, Option.bind_some] at hbind
  have hsome : ((nodeOf (⟨p, hp⟩ : TreeAddr root)).children[i]?).isSome = true := by
    rw [← hbind]; exact hl
  have hi : i < (nodeOf (⟨p, hp⟩ : TreeAddr root)).children.length :=
    by_contra fun hge ↦ by rw [List.getElem?_eq_none (by omega)] at hsome; cases hsome
  exact ⟨hi, Option.some.inj
    ((Option.some_get hl).trans (hbind.trans (List.getElem?_eq_getElem hi)))⟩

private def childAddr {V : Type*} {root : StratNode V} (p : TreeAddr root)
    (i : Fin (nodeOf p).children.length) : TreeAddr root :=
  ⟨i.val :: p.val, by
    have hp : lookupFwd? root p.val.reverse = some (nodeOf p) := (Option.some_get p.property).symm
    rw [lookupFwd?_reverse_cons, hp, Option.bind_some, List.getElem?_eq_getElem i.isLt]; rfl⟩

private theorem nodeOf_childAddr {V : Type*} {root : StratNode V} (p : TreeAddr root)
    (i : Fin (nodeOf p).children.length) :
    nodeOf (childAddr p i) = (nodeOf p).children[i.val] := (nodeOf_cons (childAddr p i).property).2

private def treeGraph {V : Type*} (root : StratNode V) : SimpleGraph (TreeAddr root) where
  Adj u v := (u ≠ rootAddr root ∧ parentAddr u = v) ∨ (v ≠ rootAddr root ∧ parentAddr v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hne, hp⟩ | ⟨hne, hp⟩ <;>
      have hlt := parentAddr_length_lt hne <;> rw [hp] at hlt <;> omega⟩

private theorem treeGraph_adj_parent {V : Type*} {root : StratNode V} {u : TreeAddr root}
    (hu : u ≠ rootAddr root) : (treeGraph root).Adj u (parentAddr u) := Or.inl ⟨hu, rfl⟩

private def toRootPath {V : Type*} (root : StratNode V) (u : TreeAddr root) :
    (treeGraph root).Walk u (rootAddr root) :=
  if hu : u = rootAddr root then .copy .nil hu.symm rfl
  else .cons (treeGraph_adj_parent hu) (toRootPath root (parentAddr u))
termination_by u.val.length
decreasing_by exact parentAddr_length_lt hu

private theorem toRootPath_length {V : Type*} (root : StratNode V) (u : TreeAddr root) :
    (toRootPath root u).length = u.val.length := by
  induction hn : u.val.length using Nat.strong_induction_on generalizing u with | ind n ih =>
  rw [toRootPath]; split_ifs with hu
  · subst hu; rw [← hn]; simp
  · rw [Walk.length_cons, ih _ (hn ▸ parentAddr_length_lt hu) _ rfl]
    rcases u with ⟨_ | ⟨_, _⟩, _⟩ <;> simp_all [parentAddr, rootAddr]

private theorem toRootPath_support_length_le {V : Type*} (root : StratNode V) (u : TreeAddr root) :
    ∀ w ∈ (toRootPath root u).support, w.val.length ≤ u.val.length := by
  induction hn : u.val.length using Nat.strong_induction_on generalizing u with | ind n ih =>
  intro w hw; rw [toRootPath] at hw; split_ifs at hw with hu
  · subst hu; simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hw
    subst hw; rw [← hn]
  · rw [Walk.support_cons, List.mem_cons] at hw; rcases hw with rfl | hw'
    · rw [← hn]
    · exact (ih _ (hn ▸ parentAddr_length_lt hu) _ rfl _ hw').trans
        (hn ▸ (parentAddr_length_lt hu).le)

private theorem toRootPath_isPath {V : Type*} (root : StratNode V) (u : TreeAddr root) :
    (toRootPath root u).IsPath := by
  induction hn : u.val.length using Nat.strong_induction_on generalizing u with | ind n ih =>
  rw [toRootPath]; split_ifs with hu
  · rw [Walk.isPath_def, Walk.support_copy]; exact List.nodup_singleton _
  · refine Walk.IsPath.cons (ih _ (hn ▸ parentAddr_length_lt hu) _ rfl) fun hmem ↦ ?_
    have hle := toRootPath_support_length_le root (parentAddr u) u hmem
    have hlt := parentAddr_length_lt hu; omega

private theorem isTree_treeGraph {V : Type*} (root : StratNode V) :
    (treeGraph root).IsTree := by
  classical
  have : Nonempty (TreeAddr root) := ⟨rootAddr root⟩
  refine ⟨⟨fun u v ↦ ⟨(toRootPath root u).append (toRootPath root v).reverse⟩⟩, fun {v} c hc ↦ ?_⟩
  obtain ⟨m, hm_mem, hm_max⟩ := c.support.toFinset.exists_max_image
    (fun u ↦ u.val.length) ⟨v, by simp⟩
  rw [List.mem_toFinset] at hm_mem
  let c' := c.rotate m hm_mem; have hc' : c'.IsCycle := hc.rotate hm_mem
  have hxm : c'.snd.val.length ≤ m.val.length := hm_max c'.snd (List.mem_toFinset.mpr
    ((Walk.mem_support_rotate_iff c m hm_mem).mp (c'.getVert_mem_support 1)))
  have hym : c'.penultimate.val.length ≤ m.val.length :=
      hm_max c'.penultimate (List.mem_toFinset.mpr
    ((Walk.mem_support_rotate_iff c m hm_mem).mp (c'.getVert_mem_support (c'.length - 1))))
  have hx_par : parentAddr m = c'.snd := (c'.adj_snd hc'.not_nil).elim
    (fun ⟨_, h⟩ ↦ h) fun ⟨hne, h⟩ ↦ by
      exfalso; have hlt := parentAddr_length_lt hne; rw [h] at hlt; omega
  have hy_par : parentAddr m = c'.penultimate := (c'.adj_penultimate hc'.not_nil).symm.elim
    (fun ⟨_, h⟩ ↦ h) fun ⟨hne, h⟩ ↦ by
      exfalso; have hlt := parentAddr_length_lt hne; rw [h] at hlt; omega
  exact hc'.snd_ne_penultimate (hx_par.symm.trans hy_par)

private theorem treeGraph_vertexLength {V : Type*} {root : StratNode V}
    {hT : (treeGraph root).IsTree} (u : TreeAddr root) :
    (treeGraph root).vertexLength (rootAddr root) u = u.val.length := by
  have heq := hT.uniquePath_eq_of_isPath (toRootPath_isPath root u).reverse
  rw [vertexLength_def, ← hT.uniquePath_length_eq_dist, ← heq, Walk.length_reverse,
    toRootPath_length]

private theorem treeGraph_isChild_iff {V : Type*} {root : StratNode V}
    {hT : (treeGraph root).IsTree} {p c : TreeAddr root} :
    hT.IsChild (rootAddr root) p c ↔ c ≠ rootAddr root ∧ parentAddr c = p := by
  rw [hT.isChild_iff_adj_and_dist_eq]
  change (treeGraph root).Adj p c ∧ (treeGraph root).vertexLength (rootAddr root) c =
    (treeGraph root).vertexLength (rootAddr root) p + 1 ↔ _
  rw [treeGraph_vertexLength (hT := hT), treeGraph_vertexLength (hT := hT)]; constructor
  · rintro ⟨hadj, hlen⟩; exact hadj.elim
      (fun ⟨hne, hp⟩ ↦ by exfalso; have hlt := parentAddr_length_lt hne; rw [hp] at hlt; omega)
      fun ⟨hne, hc⟩ ↦ ⟨hne, hc⟩
  · rintro ⟨hne, hc⟩; refine ⟨Or.inr ⟨hne, hc⟩, ?_⟩
    rcases c with ⟨_ | ⟨i, q⟩, hl⟩; · exact (hne (Subtype.ext rfl)).elim
    · have hpar : q = p.val := congrArg Subtype.val hc; simp [hpar]

private theorem treeGraph_parentAddr_of_isChild {V : Type*} {root : StratNode V}
    {hT : (treeGraph root).IsTree} {p c : TreeAddr root}
    (hpc : hT.IsChild (rootAddr root) p c) : parentAddr c = p := (treeGraph_isChild_iff.mp hpc).2

private theorem treeGraph_isChild_iff_cons {V : Type*} {root : StratNode V}
    {hT : (treeGraph root).IsTree} {p c : TreeAddr root} :
    hT.IsChild (rootAddr root) p c ↔ ∃ i : Fin (nodeOf p).children.length, c = childAddr p i := by
  rw [treeGraph_isChild_iff]; constructor
  · rintro ⟨hne, hpar⟩; rcases c with ⟨_ | ⟨i, q⟩, hl⟩; · exact (hne (Subtype.ext rfl)).elim
    · have hqp : q = p.val := congrArg Subtype.val hpar
      subst hqp; exact ⟨⟨i, (nodeOf_cons hl).1⟩, Subtype.ext rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨by simp [Subtype.ext_iff, childAddr, rootAddr], Subtype.ext rfl⟩

private theorem treeGraph_treeParent {V : Type*} {root : StratNode V}
    {hT : (treeGraph root).IsTree} (u : TreeAddr root) :
    hT.treeParent (rootAddr root) u = parentAddr u := by
  by_cases hu : u = rootAddr root
  · subst hu; simp [parentAddr, rootAddr]
  · exact (hT.treeParent_eq_iff hu).mpr (treeGraph_isChild_iff.mpr ⟨hu, rfl⟩)

private theorem treeGraph_isNonRootLeaf_iff {V : Type*} {root : StratNode V}
    {hT : (treeGraph root).IsTree} (u : TreeAddr root) :
    IsNonRootLeaf hT (rootAddr root) u ↔ u ≠ rootAddr root ∧ (nodeOf u).children = [] := by
  rw [isNonRootLeaf_iff_forall_not_isChild]; refine and_congr_right fun _ ↦ ?_
  simp only [treeGraph_isChild_iff_cons, not_exists]; constructor
  · intro h; cases hc : (nodeOf u).children with | nil => rfl | cons _ _ =>
      exact (h (childAddr u ⟨0, by rw [hc]; simp⟩) ⟨0, by rw [hc]; simp⟩ rfl).elim
  · intro hemp c i _; have hlen : 0 < (nodeOf u).children.length := Fin.pos i
    rw [hemp] at hlen; simp at hlen

private noncomputable def ancPlaceCount {V : Type*} (root : StratNode V)
    (hT : (treeGraph root).IsTree) (u : TreeAddr root) : ℕ :=
  ((@Finset.erase _ (Classical.decEq (TreeAddr root))
    (@SimpleGraph.IsTree.ancestorFinset _ (treeGraph root) hT
      (Classical.decEq (TreeAddr root)) (rootAddr root) u) (rootAddr root)).filter
    (fun s ↦ (nodeOf s).isPlace = true)).card

private theorem ancPlaceCount_root {V : Type*} (root : StratNode V)
    (hT : (treeGraph root).IsTree) : ancPlaceCount root hT (rootAddr root) = 0 := by
  classical simp [ancPlaceCount]

private theorem ancPlaceCount_step {V : Type*} (root : StratNode V)
    (hT : (treeGraph root).IsTree) {u : TreeAddr root} (hu : u ≠ rootAddr root) :
    ancPlaceCount root hT u =
      ancPlaceCount root hT (parentAddr u) + if (nodeOf u).isPlace = true then 1 else 0 := by
  classical
  let _ : DecidableEq (TreeAddr root) := Classical.decEq (TreeAddr root)
  have hanc : (hT.ancestorFinset (rootAddr root) u).erase (rootAddr root) =
      insert u ((hT.ancestorFinset (rootAddr root) (parentAddr u)).erase (rootAddr root)) := by
    ext s; simp only [Finset.mem_erase, IsTree.mem_ancestorFinset_iff, Finset.mem_insert]
    rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hu, treeGraph_treeParent]
    exact ⟨fun ⟨hsr, h⟩ ↦ h.elim Or.inl fun hp ↦ Or.inr ⟨hsr, hp⟩,
      fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hu, Or.inl heq⟩) fun ⟨hsr, hp⟩ ↦ ⟨hsr, Or.inr hp⟩⟩
  have hunot : u ∉ (hT.ancestorFinset (rootAddr root) (parentAddr u)).erase (rootAddr root) := by
    simp only [Finset.mem_erase, IsTree.mem_ancestorFinset_iff, not_and]
    intro _ hup; have hle := hT.vertexLength_le_of_isAncestor hup
    rw [treeGraph_vertexLength (hT := hT), treeGraph_vertexLength (hT := hT)] at hle
    have hlt := parentAddr_length_lt hu; omega
  change ((hT.ancestorFinset (rootAddr root) u).erase (rootAddr root) |>.filter
    (fun s ↦ (nodeOf s).isPlace = true)).card = _
  rw [hanc, Finset.filter_insert]; split_ifs with hp
  · exact Finset.card_insert_of_notMem (fun hm ↦ hunot (Finset.mem_filter.mp hm).1)
  · exact (Nat.add_zero _).symm

private theorem stratTree_anc_place_invariant {V : Type*} (G : SimpleGraph V) (k q : ℕ)
    (root : StratNode V) (hT : (treeGraph root).IsTree) (hroot_bag : root.bag = ∅)
    (hroot_ch : ∀ ch ∈ root.children, StratSubtreeSpec G k ∅ q ch) :
    ∀ u : TreeAddr root, u ≠ rootAddr root →
      ∃ rem_in : ℕ, StratSubtreeSpec G k (nodeOf (parentAddr u)).bag rem_in (nodeOf u) ∧
        ancPlaceCount root hT (parentAddr u) + rem_in ≤ q := by
  intro u; rcases u with ⟨l, hl⟩; induction l with
  | nil => intro h; exact (h rfl).elim
  | cons i p ih =>
    intro _; obtain ⟨hi, hnode⟩ := nodeOf_cons hl
    cases p with
    | nil =>
      refine ⟨q, ?_, by rw [show parentAddr (⟨[i], hl⟩ : TreeAddr root) = rootAddr root from rfl,
        ancPlaceCount_root]; simp⟩
      rw [show parentAddr (⟨[i], hl⟩ : TreeAddr root) = rootAddr root from rfl,
        show nodeOf (rootAddr root) = root from rfl, hroot_bag, hnode]
      exact hroot_ch _ (List.getElem_mem hi)
    | cons j q' =>
      let par : TreeAddr root := ⟨j :: q', lookupFwd?_reverse_cons_isSome hl⟩
      have hpar_ne : par ≠ rootAddr root := by simp [Subtype.ext_iff, par, rootAddr]
      obtain ⟨rem_p, hspec_p, hinv_p⟩ := ih (lookupFwd?_reverse_cons_isSome hl) hpar_ne
      change ancPlaceCount root hT (parentAddr par) + rem_p ≤ q at hinv_p
      have hne_nil : (nodeOf par).children ≠ [] :=
        List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
      cases hspec_p with
      | leaf _ _ _ hemp => exact (hne_nil hemp).elim
      | internal _ _ _ _ _ _ _ _ hstep hch_spec =>
        change ∃ rem_in : ℕ,
          StratSubtreeSpec G k (nodeOf par).bag rem_in (nodeOf ⟨i :: j :: q', hl⟩) ∧
          ancPlaceCount root hT par + rem_in ≤ q
        refine ⟨_, hnode ▸ hch_spec _ (List.getElem_mem hi), ?_⟩
        rw [ancPlaceCount_step root hT hpar_ne]; dsimp only [par] at hinv_p hstep ⊢
        rcases hstep with ⟨hnp, _, _, _, rfl⟩ | ⟨_, hpl, _, _, _, _, hrem⟩
        · rw [hnp]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact hinv_p
        · rw [hpl]; simp only [↓reduceIte]; omega

private theorem strategyTree_of_isEmpty {V : Type*} (G : SimpleGraph V) (k q : ℕ)
    (hempty : IsEmpty V) : Nonempty (StrategyTree G k q) := by
  have hE : E(loopClosure G) = ∅ := loopClosure_edgeSet_eq_empty_iff.mpr hempty
  have hTbot : (⊥ : SimpleGraph Unit).IsTree := by
    refine ⟨⟨fun a b ↦ by cases a; cases b; exact ⟨.nil⟩⟩, fun {v} c hc ↦ ?_⟩
    have hpos := hc.three_le_length
    cases c with | nil => simp at hpos | cons hadj _ => simp at hadj
  have h_abs : ∀ ℓ : Unit, ¬ IsNonRootLeaf hTbot () ℓ :=
    fun ℓ hℓ ↦ (isNonRootLeaf_iff.mp hℓ).1 (Subsingleton.elim ℓ ())
  have h_nc : ∀ a b : Unit, ¬ hTbot.IsChild () a b := fun a b h ↦ h.ne (Subsingleton.elim a b)
  exact ⟨{
    I := Unit, finiteI := inferInstance, T := ⊥, hT := hTbot, r := (),
    bag := fun _ ↦ ∅, γ := fun _ _ ↦ ∅, isPlace := fun _ ↦ false,
    isBranching := fun _ ↦ false, placedVertex := fun _ ↦ none
    preTD := {
      bag_root := rfl
      root_comp := fun C ↦ (hempty.false (Classical.choose C.property.nonempty)).elim
      leaf_cone_le_one := fun ℓ h ↦ (h_abs ℓ h).elim
      node_partition := fun t ↦ (isNodeConePartition_of_not_isNonRootLeaf (h_abs t)).mpr
        ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, by simp [hE]⟩
      boundary_subset := fun _ _ hv ↦ by simp [mem_nodePartBoundary_iff] at hv
      edge_disjoint := fun _ _ h ↦ by simp at h }
    width_le := hasPreTdWidthLe_iff.mpr fun _ ↦ ⟨finite_empty, by simp⟩
    place_count_le := fun _ ↦ by simp, root_not_place := rfl
    leaf_bag_subset_parent := fun ℓ h ↦ (h_abs ℓ h).elim
    leaf_exact := fun ℓ h ↦ (h_abs ℓ h).elim, leaf_not_place := fun ℓ h ↦ (h_abs ℓ h).elim
    leaf_cone_captured := fun ℓ h ↦ (h_abs ℓ h).elim, place_exact := fun a b h ↦ (h_nc a b h).elim
    place_spec := fun a b h ↦ (h_nc a b h).elim, nonPlace_subset := fun a b h ↦ (h_nc a b h).elim
    nonPlace_internal_ssubset := fun a b h ↦ (h_nc a b h).elim, branching_iff := fun _ ↦ by simp
    child_cone_is_component := fun a b _ h ↦ (h_nc a b h).elim
    internal_children_union := fun a b h ↦ (h_nc a b h).elim
    internal_incoming_uncaptured := fun a b h ↦ (h_nc a b h).elim }⟩

/-- Extraction of a strategy tree from a winning strategy in `IsEdgeCopWin (loopClosure G) k q`. -/
theorem StrategyTree.of_isEdgeCopWin {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (hwin : IsEdgeCopWin (loopClosure G) k q) : Nonempty (StrategyTree G k q) := by
  classical
  by_cases hempty : IsEmpty V
  · exact strategyTree_of_isEmpty G k q hempty
  · push Not at hempty
    let H := loopClosure G
    let rootCones := conesFrom H ∅ E(H)
    let mkRootChild (x : { c : Set (Sym2 V) // c ∈ rootCones }) :
        { t : StratNode V // t.inCone = x.val ∧ StratSubtreeSpec G k ∅ q t } :=
      let ⟨e₀, hce⟩ := Classical.indefiniteDescription _ (mem_conesFrom_iff.mp x.property)
      buildSubtree G k q ∅ x.val finite_empty (by simp)
        ⟨e₀, hce.2 ▸ mem_edgeComponent_self hce.1, hce.2⟩
        fun e₁ he₁ ↦ (isEdgeCopWin_iff.mp hwin) e₁
          ((edgeComponent_subset_edgeSet H ∅ e₀) (hce.2 ▸ he₁))
    let root : StratNode V :=
      ⟨∅, ∅, false, false, none, rootCones.attach.map (fun x ↦ (mkRootChild x).val)⟩
    have hroot_map : root.children.map StratNode.inCone = rootCones :=
      map_inCone_attach_map rootCones (fun x ↦ (mkRootChild x).val) (fun x ↦
          (mkRootChild x).property.1)
    have hroot_spec : ∀ ch ∈ root.children, StratSubtreeSpec G k ∅ q ch := fun _ hch ↦ by
      rcases List.mem_map.mp hch with ⟨x, _, rfl⟩; exact (mkRootChild x).property.2
    have hT : (treeGraph root).IsTree := isTree_treeGraph root
    let r := rootAddr root
    let γ : TreeAddr root → TreeAddr root → Set (Sym2 V) := fun u v ↦
      if hT.IsChild r u v then (nodeOf v).inCone
      else if u ≠ r ∧ parentAddr u = v then
        if (nodeOf u).children = [] then E(H) \ (nodeOf u).inCone
        else E(H) \ ⋃ ch ∈ (nodeOf u).children, ch.inCone
      else ∅
    have hγ_child : ∀ {p c : TreeAddr root}, hT.IsChild r p c → γ p c = (nodeOf c).inCone :=
      fun hpc ↦ by simp [γ, hpc]
    have hγ_par_nc : ∀ {u : TreeAddr root}, u ≠ r → ¬ hT.IsChild r u (parentAddr u) := by
      intro u hu hc; have hlt := parentAddr_length_lt hu; have hlen := hc.vertexLength_eq
      rw [treeGraph_vertexLength (hT := hT), treeGraph_vertexLength (hT := hT)] at hlen; omega
    have hγ_leaf : ∀ {u : TreeAddr root}, u ≠ r → (nodeOf u).children = [] →
        γ u (parentAddr u) = E(H) \ (nodeOf u).inCone :=
      fun hu hch ↦ by simp [γ, hγ_par_nc hu, hu, hch]
    have hγ_int : ∀ {u : TreeAddr root}, u ≠ r → (nodeOf u).children ≠ [] →
        γ u (parentAddr u) = E(H) \ ⋃ ch ∈ (nodeOf u).children, ch.inCone :=
      fun hu hch ↦ by simp [γ, hγ_par_nc hu, hu, hch]
    have hch_biUnion : ∀ u : TreeAddr root,
        (⋃ c ∈ hT.children r u, γ u c) = ⋃ ch ∈ (nodeOf u).children, ch.inCone := fun u ↦ by
      ext f; simp only [mem_iUnion, hT.mem_children_iff, exists_prop]; constructor
      · rintro ⟨c, hc, hf⟩; obtain ⟨i, rfl⟩ := treeGraph_isChild_iff_cons.mp hc
        rw [hγ_child (treeGraph_isChild_iff_cons.mpr ⟨i, rfl⟩), nodeOf_childAddr] at hf
        exact ⟨(nodeOf u).children[i.val], List.getElem_mem i.isLt, hf⟩
      · rintro ⟨ch, hch, hf⟩; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hch
        refine ⟨childAddr u ⟨i, hi⟩, treeGraph_isChild_iff_cons.mpr ⟨⟨i, hi⟩, rfl⟩, ?_⟩
        rwa [hγ_child (treeGraph_isChild_iff_cons.mpr ⟨⟨i, hi⟩, rfl⟩), nodeOf_childAddr]
    have hspec_all := stratTree_anc_place_invariant G k q root hT rfl hroot_spec
    have hleaf_ch : ∀ {ℓ : TreeAddr root}, IsNonRootLeaf hT r ℓ →
        hT.IsChild r (parentAddr ℓ) ℓ := fun hℓ ↦
      treeGraph_isChild_iff.mpr ⟨(treeGraph_isNonRootLeaf_iff _).mp hℓ |>.1, rfl⟩
    have hsp_leaf : ∀ {ℓ : TreeAddr root}, IsNonRootLeaf hT r ℓ →
        (nodeOf ℓ).children = [] ∧ StratLeafSpec G (nodeOf (parentAddr ℓ)).bag (nodeOf ℓ) :=
      fun {ℓ} hℓ ↦ by
        obtain ⟨hℓr, hch⟩ := (treeGraph_isNonRootLeaf_iff ℓ).mp hℓ
        obtain ⟨_, hsp, _⟩ := hspec_all ℓ hℓr
        exact ⟨hch, hsp.leaf_of_children_eq_nil hch⟩
    have hsp_int : ∀ {s : TreeAddr root}, s ≠ r → ¬ IsNonRootLeaf hT r s →
        (nodeOf s).children ≠ [] ∧ StratIntSpec G (nodeOf (parentAddr s)).bag (nodeOf s) :=
      fun {s} hsr hnl ↦ by
        have hch : (nodeOf s).children ≠ [] :=
          fun hc ↦ hnl ((treeGraph_isNonRootLeaf_iff s).mpr ⟨hsr, hc⟩)
        obtain ⟨_, hsp, _⟩ := hspec_all s hsr
        exact ⟨hch, hsp.internal_of_children_ne_nil hch⟩
    have hchild_comp : ∀ s c : TreeAddr root, ¬ IsNonRootLeaf hT r s → hT.IsChild r s c →
        ∃ e ∈ γ s c, γ s c = edgeComponent H (nodeOf s).bag e := fun s c _ hsc ↦ by
      rw [hγ_child hsc]; obtain ⟨i, rfl⟩ := treeGraph_isChild_iff_cons.mp hsc; rw [nodeOf_childAddr]
      by_cases hsr : s = r
      · subst hsr; exact children_comp_of_map_eq Subset.rfl hroot_map _ (List.getElem_mem i.isLt)
      · obtain ⟨_, hsp, _⟩ := hspec_all s hsr
        exact (hsp.internal_of_children_ne_nil
          (List.ne_nil_of_length_pos (Fin.pos i))).ch_comp _ (List.getElem_mem i.isLt)
    have hnodup_all : ∀ s : TreeAddr root, ((nodeOf s).children.map StratNode.inCone).Nodup := by
      intro s; by_cases hsr : s = r
      · subst hsr; rw [show nodeOf r = root from rfl, hroot_map]; exact Finset.nodup_toList _
      · obtain ⟨_, hsp, _⟩ := hspec_all s hsr; by_cases hch : (nodeOf s).children = []
        · rw [hch]; simp
        · exact (hsp.internal_of_children_ne_nil hch).nodup
    have hchildren_sub : ∀ s : TreeAddr root, (⋃ ch ∈ (nodeOf s).children, ch.inCone) ⊆ E(H) := by
      intro s; by_cases hsr : s = r
      · subst hsr; rw [show nodeOf r = root from rfl, children_biUnion_of_map_eq H hroot_map]
        exact iUnion₂_subset fun e _ ↦ edgeComponent_subset_edgeSet H ∅ e
      · by_cases hnl : IsNonRootLeaf hT r s
        · rw [(hsp_leaf hnl).1]; simp
        · rw [(hsp_int hsr hnl).2.union]
          exact iUnion₂_subset fun e _ ↦ edgeComponent_subset_edgeSet H _ e
    refine ⟨{
      I := TreeAddr root, finiteI := finite_treeAddr root, T := treeGraph root, hT := hT, r := r,
      bag := fun u ↦ (nodeOf u).bag, γ := γ, isPlace := fun u ↦ (nodeOf u).isPlace,
      isBranching := fun u ↦ (nodeOf u).isBranching, placedVertex := fun u ↦ (nodeOf u).placed
      preTD := {
        bag_root := rfl
        root_comp := fun C ↦ by
          obtain ⟨v, hv⟩ := C.property.nonempty
          have hmem : E(C.val) ∈ rootCones := by
            rw [← edgeComponent_loopClosure_empty_eq_component C hv]
            exact edgeComponent_mem_conesFrom H ∅ (by simp [H])
          rw [← hroot_map, List.mem_map] at hmem; rcases hmem with ⟨ch, hch, heq⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hch
          change i < (nodeOf r).children.length at hi
          refine ⟨childAddr r ⟨i, hi⟩, treeGraph_isChild_iff_cons.mpr ⟨⟨i, hi⟩, rfl⟩, ?_⟩
          rwa [hγ_child (treeGraph_isChild_iff_cons.mpr ⟨⟨i, hi⟩, rfl⟩), nodeOf_childAddr]
        leaf_cone_le_one := fun ℓ hℓ ↦ by
          obtain ⟨e, hcone, _⟩ := (hsp_leaf hℓ).2.cone_cap
          rw [treeGraph_treeParent, hγ_child (hleaf_ch hℓ), hcone]
          exact ⟨by simp, finite_singleton _⟩
        node_partition := fun t ↦ by
          by_cases hleaf : IsNonRootLeaf hT r t
          · rw [isNodeConePartition_of_isNonRootLeaf hleaf, treeGraph_treeParent]
            obtain ⟨htr, hch⟩ := (treeGraph_isNonRootLeaf_iff t).mp hleaf
            rw [hγ_leaf htr hch]; exact sdiff_subset
          · rw [isNodeConePartition_of_not_isNonRootLeaf hleaf]
            have hadj : ∀ u ∈ (treeGraph root).neighborSet t,
                hT.IsChild r t u ∨ (t ≠ r ∧ u = parentAddr t) := fun u hu ↦ by
              rw [mem_neighborSet, hT.adj_iff_isChild_or_isChild (o := r)] at hu
              exact hu.elim Or.inl fun hut ↦
                Or.inr ⟨hut.ne_root, (treeGraph_parentAddr_of_isChild hut).symm⟩
            have hne_nil : ∀ {htr : t ≠ r}, (nodeOf t).children ≠ [] :=
              fun {htr} hc ↦ hleaf ((treeGraph_isNonRootLeaf_iff t).mpr ⟨htr, hc⟩)
            refine ⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ hne ↦ ?_, ?_⟩
            · rcases hadj u hu with htu | ⟨htr, rfl⟩
              · obtain ⟨e, _, heq⟩ := hchild_comp t u hleaf htu
                rw [heq]; exact edgeComponent_subset_edgeSet _ _ _
              · rw [hγ_int htr (hne_nil (htr := htr))]; exact sdiff_subset
            · dsimp only [Function.onFun]
              have hdisj_cp : ∀ {u₁}, hT.IsChild r t u₁ → t ≠ r →
                  Disjoint (γ t u₁) (γ t (parentAddr t)) := fun htu₁ htr ↦ by
                rw [hγ_child htu₁, hγ_int htr (hne_nil (htr := htr))]
                obtain ⟨i₁, rfl⟩ := treeGraph_isChild_iff_cons.mp htu₁; rw [nodeOf_childAddr]
                exact disjoint_sdiff_self_right.mono_left fun e he ↦
                  mem_iUnion₂.mpr ⟨(nodeOf t).children[i₁.val], List.getElem_mem i₁.isLt, he⟩
              rcases hadj u₁ hu₁ with htu₁ | ⟨htr, rfl⟩ <;>
                rcases hadj u₂ hu₂ with htu₂ | ⟨htr', rfl⟩
              · obtain ⟨e₁, _, heq₁⟩ := hchild_comp t u₁ hleaf htu₁
                obtain ⟨e₂, _, heq₂⟩ := hchild_comp t u₂ hleaf htu₂
                rw [heq₁, heq₂]
                refine (disjoint_or_eq_edgeComponent H (nodeOf t).bag e₁ e₂).resolve_right ?_
                intro hsame; rw [← heq₁, ← heq₂, hγ_child htu₁, hγ_child htu₂] at hsame
                obtain ⟨i₁, rfl⟩ := treeGraph_isChild_iff_cons.mp htu₁
                obtain ⟨i₂, rfl⟩ := treeGraph_isChild_iff_cons.mp htu₂
                rw [nodeOf_childAddr, nodeOf_childAddr] at hsame
                have hij : (⟨i₁.val, by simp⟩ :
                    Fin ((nodeOf t).children.map StratNode.inCone).length) = ⟨i₂.val, by simp⟩ :=
                  List.nodup_iff_injective_getElem.mp (hnodup_all t) (by simpa using hsame)
                exact hne (congrArg (childAddr t) (Fin.ext (Fin.mk.inj hij)))
              · exact hdisj_cp htu₁ htr'
              · exact (hdisj_cp htu₂ htr).symm
              · exact (hne rfl).elim
            · by_cases htr : t = r
              · subst htr; rw [neighborSet_root_eq_children hT r, hch_biUnion,
                  show nodeOf r = root from rfl, children_biUnion_of_map_eq H hroot_map]
                exact Subset.antisymm (iUnion₂_subset fun e _ ↦ edgeComponent_subset_edgeSet _ _ _)
                  fun e he ↦ mem_biUnion he (mem_edgeComponent_self he)
              · rw [neighborSet_eq_insert_treeParent hT htr, treeGraph_treeParent, biUnion_insert,
                  hγ_int htr (hne_nil (htr := htr)), hch_biUnion, Set.sdiff_union_self,
                  union_eq_left.mpr (hchildren_sub t)]
        boundary_subset := fun t v hv ↦ by
          rcases mem_nodePartBoundary_iff.mp hv with ⟨u, hadj, hv⟩
          rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with htu | hut
          · obtain ⟨e, _, heq⟩ := hchild_comp t u (fun hl ↦ hl.not_isChild htu) htu
            rw [heq] at hv; exact edgeBoundary_edgeComponent_subset (nodeOf t).bag hv
          · obtain rfl : u = parentAddr t := (treeGraph_parentAddr_of_isChild hut).symm
            by_cases hleaf : IsNonRootLeaf hT r t
            · obtain ⟨hch, hl⟩ := hsp_leaf hleaf; obtain ⟨e, hcone, _, hbag⟩ := hl.cone_cap
              rw [hγ_leaf hut.ne_root hch, hcone, edgeBoundary_sdiff_self,
                mem_edgeBoundary_iff] at hv
              rcases hv with ⟨_, he₁, _, _, hinc₁, _⟩
              rw [mem_singleton_iff] at he₁; subst he₁; rw [hbag]; exact hinc₁
            · obtain ⟨hch, hs⟩ := hsp_int hut.ne_root hleaf
              rw [hγ_int hut.ne_root hch, edgeBoundary_sdiff_self, hs.union] at hv
              exact edgeBoundary_biUnion_edgeComponent_subset _ _ hv
        edge_disjoint := fun s t hadj ↦ by
          have hpar_disj : ∀ p c : TreeAddr root, hT.IsChild r p c → Disjoint (γ p c) (γ c p) := by
            intro p c hpc
            obtain rfl : p = parentAddr c := (treeGraph_parentAddr_of_isChild hpc).symm
            rw [hγ_child hpc]; by_cases hleaf : IsNonRootLeaf hT r c
            · rw [hγ_leaf hpc.ne_root (hsp_leaf hleaf).1]; exact disjoint_sdiff_self_right
            · obtain ⟨hch, hs⟩ := hsp_int hpc.ne_root hleaf
              rw [hγ_int hpc.ne_root hch, hs.union]
              exact disjoint_sdiff_self_right.mono_left fun e he ↦
                mem_biUnion he (mem_edgeComponent_self (hs.coneE he))
          rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hst | hts
          · exact hpar_disj s t hst
          · exact (hpar_disj t s hts).symm }
      width_le := hasPreTdWidthLe_iff.mpr fun t ↦ by
        by_cases htr : t = r
        · subst htr; change root.bag.Finite ∧ root.bag.ncard ≤ k; simp [root]
        · obtain ⟨_, hsp, _⟩ := hspec_all t htr; exact hsp.bag_fin_card
      place_count_le := fun t ↦ by
        by_cases htr : t = r
        · subst htr; change ancPlaceCount root hT (rootAddr root) ≤ q
          rw [ancPlaceCount_root]; exact Nat.zero_le q
        · obtain ⟨rem_in, hsp, hle⟩ := hspec_all t htr
          change ancPlaceCount root hT t ≤ q; rw [ancPlaceCount_step root hT htr]
          cases hsp with
          | leaf _ _ _ _ hnp => simp [hnp]; omega
          | internal _ _ _ _ _ _ _ _ hstep =>
            rcases hstep with ⟨hnp, _⟩ | ⟨_, hpl, _, _, _, _, hrem⟩
            · simp [hnp]; omega
            · simp [hpl]; omega
      root_not_place := rfl
      leaf_bag_subset_parent := fun ℓ hℓ ↦ by rw [treeGraph_treeParent]; exact (hsp_leaf hℓ).2.sub
      leaf_exact := fun ℓ hℓ ↦ by
        obtain ⟨hch, hl⟩ := hsp_leaf hℓ
        rw [treeGraph_treeParent, isExactEdge_iff, hγ_child (hleaf_ch hℓ),
          hγ_leaf (hleaf_ch hℓ).ne_root hch]
        exact Set.union_sdiff_cancel hl.coneE
      leaf_not_place := fun ℓ hℓ ↦ (hsp_leaf hℓ).2.np
      leaf_cone_captured := fun ℓ hℓ ↦ by
        obtain ⟨e, hcone, hcap, _⟩ := (hsp_leaf hℓ).2.cone_cap
        rw [treeGraph_treeParent, hγ_child (hleaf_ch hℓ)]; exact ⟨e, hcone, hcap⟩
      place_exact := fun p c hpc hpl ↦ by
        obtain rfl : p = parentAddr c := (treeGraph_parentAddr_of_isChild hpc).symm
        by_cases hleaf : IsNonRootLeaf hT r c
        · rw [(hsp_leaf hleaf).2.np] at hpl; cases hpl
        · obtain ⟨hch, hs⟩ := hsp_int hpc.ne_root hleaf; obtain ⟨e₀, _, hcomp⟩ := hs.comp
          rcases hs.step with ⟨hnp, _⟩ | ⟨v, _, _, _, hbag, _⟩
          · rw [hnp] at hpl; cases hpl
          · rw [isExactEdge_iff, hγ_child hpc, hγ_int hpc.ne_root hch, hs.union]
            refine Subset.antisymm (union_subset hs.coneE sdiff_subset) fun e he ↦ ?_
            by_cases hm : e ∈ ⋃ e' ∈ (nodeOf c).inCone, edgeComponent H (nodeOf c).bag e'
            · rcases mem_iUnion₂.mp hm with ⟨e', he', he_comp⟩
              have hsub := edgeComponent_mono_of_subset (hbag ▸ subset_insert v _)
                (hs.coneE he') he_comp
              have heq := edgeComponent_eq_of_mem (hcomp ▸ he')
              rw [heq, ← hcomp] at hsub; exact Or.inl hsub
            · exact Or.inr ⟨he, hm⟩
      place_spec := fun p c hpc hpl ↦ by
        obtain rfl : p = parentAddr c := (treeGraph_parentAddr_of_isChild hpc).symm
        by_cases hleaf : IsNonRootLeaf hT r c
        · rw [(hsp_leaf hleaf).2.np] at hpl; cases hpl
        · rcases (hsp_int hpc.ne_root hleaf).2.step with
            ⟨hnp, _⟩ | ⟨v, _, hplaced, hv_not, hbag, _⟩
          · rw [hnp] at hpl; cases hpl
          · exact ⟨v, hplaced, hv_not, hbag⟩
      nonPlace_subset := fun p c hpc hnp ↦ by
        obtain rfl : p = parentAddr c := (treeGraph_parentAddr_of_isChild hpc).symm
        by_cases hleaf : IsNonRootLeaf hT r c
        · exact (hsp_leaf hleaf).2.sub
        · rcases (hsp_int hpc.ne_root hleaf).2.step with ⟨_, _, hssub⟩ | ⟨_, hpl, _⟩
          · exact hssub.1
          · rw [hpl] at hnp; cases hnp
      nonPlace_internal_ssubset := fun p c hpc hnp hnl ↦ by
        obtain rfl : p = parentAddr c := (treeGraph_parentAddr_of_isChild hpc).symm
        rcases (hsp_int hpc.ne_root hnl).2.step with ⟨_, _, hssub⟩ | ⟨_, hpl, _⟩
        · exact hssub
        · rw [hpl] at hnp; cases hnp
      branching_iff := fun t ↦ by
        by_cases htr : t = r
        · subst htr; simp [show (nodeOf r).isPlace = false from rfl,
            show (nodeOf r).isBranching = false from rfl]
        · have hpt := hT.isChild_treeParent htr; rw [treeGraph_treeParent] at hpt
          by_cases hleaf : IsNonRootLeaf hT r t
          · have hl := (hsp_leaf hleaf).2; simp [hl.np, hl.nb]
          · rcases (hsp_int htr hleaf).2.step with ⟨hnp, hnb, _⟩ | ⟨v, hpl, hplaced, _, _, hbr⟩
            · simp [hnp, hnb]
            · rw [hbr, hpl]
              refine ⟨fun hmem ↦ ⟨rfl, parentAddr t, v, hpt, hplaced, by rwa [hγ_child hpt]⟩, ?_⟩
              rintro ⟨_, p, w, hpt', hplaced', hmem⟩
              obtain rfl : p = parentAddr t := hpt'.unique_parent hpt
              obtain rfl : w = v := Option.some.inj (hplaced'.symm.trans hplaced)
              rwa [hγ_child hpt] at hmem
      child_cone_is_component := hchild_comp
      internal_children_union := fun p s hps hnl ↦ by
        obtain rfl : p = parentAddr s := (treeGraph_parentAddr_of_isChild hps).symm
        rw [hch_biUnion s, hγ_child hps]; exact (hsp_int hps.ne_root hnl).2.union
      internal_incoming_uncaptured := fun p s hps hnl ↦ by
        obtain rfl : p = parentAddr s := (treeGraph_parentAddr_of_isChild hps).symm
        rw [hγ_child hps]; exact (hsp_int hps.ne_root hnl).2.uncap }⟩

end SimpleGraph.PlacementCopRobber
