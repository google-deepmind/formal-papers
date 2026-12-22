/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.PreTreeDecomp

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card

/-!
# Equivalence of Bounded-Depth Treewidth and Exact Pre-Tree Decompositions

This module proves the equivalence between $(k, q)$-bounded-depth tree decompositions of a finite
simple graph $G$ (`SimpleGraph.HasBoundedDepthTreewidth G k q`) and width-$\le k - 1$,
depth-$\le q$ exact pre-tree decompositions of its self-loop closure $G^\circ$ (`loopClosure G`) for
$k, q \ge 1$, following Adler and Fluck (2024), formalized over universe-polymorphic carrier types
under standard Lean axioms:

1. **Rooted-tree sector exit**:
   `SimpleGraph.PlacementCopRobber.treeParent_edge_mem_edges_of_mem_sector_notMem` and
   `SimpleGraph.PlacementCopRobber.treeParent_mem_support_of_mem_sector_notMem` show that any tree
   walk entering or leaving the sector of a non-root vertex $t_0$ traverses the parent edge
   $s(p_{t_0}, t_0)$ and visits both $t_0$ and its parent $p_{t_0}$.
2. **Exact pre-tree to bounded-depth tree decomposition**:
   `SimpleGraph.PlacementCopRobber.adjustedBags` replaces every non-root leaf bag $\beta(\ell)$
   whose incoming cone is a singleton self-loop $\{s(v, v)\}$ by $\{v\}$, ensuring vertex coverage
   for isolated vertices in $G$ while maintaining bag size $\le k$ (width $\le k - 1$) and
   root-to-node path union size $\le q$ via
   `SimpleGraph.PlacementCopRobber.isTreeDecompositionOfDepthLe_of_isExactPreTreeDecomp`.
3. **Tree-isomorphism transport and converse construction**:
   `SimpleGraph.PlacementCopRobber.IsPreTreeDecomp.comap_treeIso`,
   `SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp.comap_treeIso`,
   `SimpleGraph.PlacementCopRobber.HasPreTdWidthLe.comap`, and
   `SimpleGraph.PlacementCopRobber.HasPreTdDepthLe.comap_treeIso` transport pre-tree decompositions
   along tree isomorphisms, and
   `SimpleGraph.PlacementCopRobber.exists_isExactPreTreeDecomp_of_isTreeDecompositionOfDepthLe`
   constructs an exact pre-tree decomposition on `Fin n` from any $(k, q)$-bounded-depth tree
   decomposition, yielding
   `SimpleGraph.PlacementCopRobber.hasBoundedDepthTreewidth_iff_exists_isExactPreTreeDecomp`.

## Main declarations

* Sector-exit lemmas:
  `SimpleGraph.PlacementCopRobber.treeParent_edge_mem_edges_of_mem_sector_notMem`,
  `SimpleGraph.PlacementCopRobber.treeParent_mem_support_of_mem_sector_notMem`.
* Leaf-adjusted bags and forward direction:
  `SimpleGraph.PlacementCopRobber.adjustedBags`,
  `SimpleGraph.PlacementCopRobber.adjustedBags_def`,
  `SimpleGraph.PlacementCopRobber.mem_adjustedBags_iff`,
  `SimpleGraph.PlacementCopRobber.adjustedBags_eq_singleton`,
  `SimpleGraph.PlacementCopRobber.adjustedBags_eq_self`,
  `SimpleGraph.PlacementCopRobber.finite_of_isExactPreTreeDecomp`,
  `SimpleGraph.PlacementCopRobber.isTreeDecompositionOfDepthLe_of_isExactPreTreeDecomp`.
* Tree-isomorphism transport and backward equivalence:
  `SimpleGraph.PlacementCopRobber.IsPreTreeDecomp.comap_treeIso`,
  `SimpleGraph.PlacementCopRobber.IsExactPreTreeDecomp.comap_treeIso`,
  `SimpleGraph.PlacementCopRobber.HasPreTdWidthLe.comap`,
  `SimpleGraph.PlacementCopRobber.HasPreTdDepthLe.comap_treeIso`,
  `SimpleGraph.PlacementCopRobber.exists_isExactPreTreeDecomp_of_isTreeDecompositionOfDepthLe`,
  `SimpleGraph.PlacementCopRobber.hasBoundedDepthTreewidth_iff_exists_isExactPreTreeDecomp`.
-/

public section

namespace SimpleGraph.PlacementCopRobber

open Set SimpleGraph
open scoped Graph Sym2

/-! ### 0. Shared Sector-Exit Lemmas -/

/-- Any walk in a rooted tree `(T, r)` from a vertex in the sector of a non-root node `t₀` to a
vertex outside that sector traverses the parent edge `s(hT.treeParent r t₀, t₀)`. -/
theorem treeParent_edge_mem_edges_of_mem_sector_notMem {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {r t₀ : I} (ht₀ : t₀ ≠ r) {u v : I} (w : T.Walk u v)
    (hu : u ∈ hT.sector r t₀) (hv : v ∉ hT.sector r t₀) :
    s(hT.treeParent r t₀, t₀) ∈ w.edges := by
  induction w with
  | nil => exact (hv hu).elim
  | @cons a b _ hadj _ ih =>
    by_cases hb : b ∈ hT.sector r t₀
    · rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ (ih hb hv)
    · rw [Walk.edges_cons, List.mem_cons]; refine Or.inl ?_
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hab | hba
      · exact (hb (hT.isAncestor_trans hu hab.isAncestor)).elim
      · have hat : a = t₀ := by
          by_contra hne
          have har : a ≠ r := fun h ↦ ht₀ (hT.isAncestor_root_iff.mp (h ▸ hu))
          exact hb ((hT.isAncestor_treeParent_of_isChild hba).symm ▸
            ((hT.isAncestor_iff_eq_or_isAncestor_treeParent har).mp hu).resolve_left (Ne.symm hne))
        rw [hat] at hba; rw [hat, (hT.isAncestor_treeParent_of_isChild hba).symm, Sym2.eq_swap]

/-- Any walk in a rooted tree `(T, r)` from a vertex in the sector of a non-root node `t₀` to a
vertex outside that sector contains both `t₀` and `hT.treeParent r t₀` in its support. -/
theorem treeParent_mem_support_of_mem_sector_notMem {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {r t₀ : I} (ht₀ : t₀ ≠ r) {u v : I} (w : T.Walk u v)
    (hu : u ∈ hT.sector r t₀) (hv : v ∉ hT.sector r t₀) :
    t₀ ∈ w.support ∧ hT.treeParent r t₀ ∈ w.support :=
  let he := treeParent_edge_mem_edges_of_mem_sector_notMem hT ht₀ w hu hv
  ⟨Walk.snd_mem_support_of_mem_edges w he, Walk.fst_mem_support_of_mem_edges w he⟩

/-! ### 1. Exact Pre-Tree Decomposition to Bounded-Depth Tree Decomposition -/

/-- Leaf-adjusted bags for converting an exact pre-tree decomposition of `loopClosure G` into a
tree decomposition of `G`: replaces every non-root leaf bag whose incoming cone is a singleton
self-loop `{s(v, v)}` by `{v}`, and keeps all other bags unchanged. -/
def adjustedBags {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) (γ : I → I → Set (Sym2 V)) (t : I) : Set V :=
  {w : V | (IsNonRootLeaf hT r t ∧ γ (hT.treeParent r t) t = {s(w, w)}) ∨
    (¬ (IsNonRootLeaf hT r t ∧ ∃ v : V, γ (hT.treeParent r t) t = {s(v, v)}) ∧ w ∈ β_bag t)}

/-- Unapplied definitional equality for `adjustedBags`. -/
theorem adjustedBags_def {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) (γ : I → I → Set (Sym2 V)) (t : I) :
    adjustedBags hT r β_bag γ t =
      {w : V | (IsNonRootLeaf hT r t ∧ γ (hT.treeParent r t) t = {s(w, w)}) ∨
        (¬ (IsNonRootLeaf hT r t ∧ ∃ v : V, γ (hT.treeParent r t) t = {s(v, v)}) ∧
          w ∈ β_bag t)} := by rfl

/-- Membership characterization for `adjustedBags`. -/
@[simp, grind =]
theorem mem_adjustedBags_iff {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {β_bag : I → Set V} {γ : I → I → Set (Sym2 V)} {t : I} {w : V} :
    w ∈ adjustedBags hT r β_bag γ t ↔
      (IsNonRootLeaf hT r t ∧ γ (hT.treeParent r t) t = {s(w, w)}) ∨
        (¬ (IsNonRootLeaf hT r t ∧ ∃ v : V, γ (hT.treeParent r t) t = {s(v, v)}) ∧
          w ∈ β_bag t) := by rfl

private lemma eq_of_mk_self_eq {α : Type*} {a b : α} (h : s(a, a) = s(b, b)) : a = b := by
  simpa using (h ▸ Sym2.mem_mk_left a a : a ∈ s(b, b))

/-- At a non-root leaf whose parent cone is the singleton self-loop `{s(v, v)}`, `adjustedBags`
equals `{v}`. -/
theorem adjustedBags_eq_singleton {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {β_bag : I → Set V} {γ : I → I → Set (Sym2 V)} {t : I} {v : V}
    (hleaf : IsNonRootLeaf hT r t) (hγ : γ (hT.treeParent r t) t = {s(v, v)}) :
    adjustedBags hT r β_bag γ t = {v} := by
  ext w; rw [mem_adjustedBags_iff, mem_singleton_iff]
  refine ⟨?_, fun h ↦ Or.inl ⟨hleaf, h ▸ hγ⟩⟩
  rintro (⟨_, hw⟩ | ⟨hno, _⟩)
  · exact eq_of_mk_self_eq (mem_singleton_iff.mp (by rw [← hγ, hw]; exact mem_singleton _))
  · exact (hno ⟨hleaf, v, hγ⟩).elim

/-- Whenever `t` is not a non-root leaf with singleton self-loop parent cone, `adjustedBags`
agrees with `β_bag t`. -/
theorem adjustedBags_eq_self {V I : Type*} {T : SimpleGraph I} {hT : T.IsTree} {r : I}
    {β_bag : I → Set V} {γ : I → I → Set (Sym2 V)} {t : I}
    (hno : ¬ (IsNonRootLeaf hT r t ∧ ∃ v : V, γ (hT.treeParent r t) t = {s(v, v)})) :
    adjustedBags hT r β_bag γ t = β_bag t := by
  ext w; rw [mem_adjustedBags_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨hl, hw⟩ ↦ (hno ⟨hl, w, hw⟩).elim) And.right,
    fun hw ↦ Or.inr ⟨hno, hw⟩⟩

private theorem singleton_eq_of_mem_ncard_le_one {α : Type*} {S : Set α} {x : α}
    (hx : x ∈ S) (hfin : S.Finite) (hcard : S.ncard ≤ 1) : S = {x} := by
  ext y; refine ⟨fun hy ↦ mem_singleton_iff.mpr ?_, fun h ↦ h ▸ hx⟩; by_contra hne
  have hle := ncard_le_ncard (fun z (hz : z ∈ ({y, x} : Set α)) ↦ by
    rcases hz with rfl | rfl <;> assumption) hfin
  rw [ncard_pair hne] at hle; omega

private theorem exists_leaf_cone_eq_singleton {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set (Sym2 V)} (hEx : IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ)
    {e : Sym2 V} (he : e ∈ E(loopClosure G)) :
    ∃ ℓ : I, IsNonRootLeaf hT r ℓ ∧ γ (hT.treeParent r ℓ) ℓ = {e} := by
  obtain ⟨ℓ, hℓ, heℓ⟩ := mem_iUnion₂.mp ((exact_leaf_cones_partition hEx).2.symm ▸ he)
  obtain ⟨hcard, hfin⟩ := hEx.isPreTreeDecomp.leaf_cone_le_one ℓ hℓ
  exact ⟨ℓ, hℓ, singleton_eq_of_mem_ncard_le_one heℓ hfin hcard⟩

/-- An exact pre-tree decomposition of `loopClosure G` indexed by a finite tree forces `V` to be
finite. -/
theorem finite_of_isExactPreTreeDecomp {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set (Sym2 V)} (hEx : IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ) :
    Finite V := by
  classical
  have hleaf : ∀ v : V, ∃ ℓ : I, IsNonRootLeaf hT r ℓ ∧ γ (hT.treeParent r ℓ) ℓ = {s(v, v)} :=
    fun v ↦ exists_leaf_cone_eq_singleton hEx (by simp)
  refine Finite.of_injective (fun v ↦ Classical.choose (hleaf v)) fun v₁ v₂ hfv ↦ ?_
  dsimp only at hfv; have h1 := (Classical.choose_spec (hleaf v₁)).2
  rw [hfv, (Classical.choose_spec (hleaf v₂)).2] at h1
  exact (eq_of_mk_self_eq (mem_singleton_iff.mp (h1 ▸ mem_singleton s(v₂, v₂)))).symm

private theorem leaf_bag_eq_edgeBoundary_of_isExact {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set (Sym2 V)} (hEx : IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ)
    {ℓ : I} (hℓ : IsNonRootLeaf hT r ℓ) :
    β_bag ℓ = edgeBoundary (loopClosure G) (γ (hT.treeParent r ℓ) ℓ) := by
  rw [hEx.bag_eq_nodePartBoundary ℓ, nodePartBoundary_of_isNonRootLeaf hℓ]
  have hadj := (hT.adj_treeParent (isNonRootLeaf_iff.mp hℓ).1).symm
  exact hEx.isPreTreeDecomp.edgeBoundary_eq_of_isExactEdge hadj (hEx.isExactEdge hadj)

private theorem loopClosure_inc_eq_selfLoop_of_isolated {V : Type*} {G : SimpleGraph V} {v : V}
    (hiso : ∀ u : V, ¬ G.Adj v u) {e : Sym2 V} (hinc : (loopClosure G).Inc e v) :
    e = s(v, v) := by
  obtain ⟨hkind, hmem⟩ := loopClosure_inc_iff.mp hinc
  induction e using Sym2.ind with
  | _ a b =>
    rcases hkind with hdiag | hedge
    · rw [Sym2.mk_isDiag_iff] at hdiag; subst hdiag; rw [show v = a by simpa using hmem]
    · rcases Sym2.mem_iff.mp hmem with rfl | rfl
      exacts [(hiso b hedge).elim, (hiso a hedge.symm).elim]

private theorem edgeBoundary_subset_empty_of_isolated {V : Type*} {G : SimpleGraph V} {v : V}
    (hiso : ∀ u : V, ¬ G.Adj v u) (S : Set (Sym2 V)) (hS : S ⊆ {s(v, v)}) :
    edgeBoundary (loopClosure G) S = ∅ := by
  ext w; simp only [mem_edgeBoundary_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro e he e' he' hinc hinc'
  have he_eq : e = s(v, v) := mem_singleton_iff.mp (hS he); subst he_eq
  have hw : w = v := by simpa using (loopClosure_inc_iff.mp hinc).2
  subst hw; exact he' ((loopClosure_inc_eq_selfLoop_of_isolated hiso hinc').symm ▸ he)

private theorem notMem_bag_of_isolated {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set (Sym2 V)} (hEx : IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ)
    {v : V} (hiso : ∀ u : V, ¬ G.Adj v u) (t : I) : v ∉ β_bag t := by
  rw [hEx.bag_eq_nodePartBoundary t, mem_nodePartBoundary_iff]
  rintro ⟨_, _, hw⟩; rcases mem_edgeBoundary_iff.mp hw with ⟨_, he, _, he', hinc, hinc'⟩
  exact he' ((loopClosure_inc_eq_selfLoop_of_isolated hiso hinc').symm ▸
    (loopClosure_inc_eq_selfLoop_of_isolated hiso hinc) ▸ he)

private theorem loopClosure_walk_eq_of_isolated {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : (loopClosure G).Walk a b) (hiso : ∀ u : V, ¬ G.Adj a u) : b = a := by
  induction p with
  | nil => rfl
  | @cons _ y _ _ hxy q ih =>
    rcases (loopClosure_isLink_iff.mp hxy).2 with rfl | hadj
    exacts [ih hiso, (hiso y hadj).elim]

private theorem uniquePath_root_snd_of_isChild {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {r c t : I} (hc : hT.IsChild r r c) (ht : t ∈ hT.sector r c) :
    (hT.uniquePath r t).snd = c := by
  have hrc : hT.uniquePath r c = Walk.cons hc.adj .nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [hc.ne]))).symm
  rw [← hT.uniquePath_append_of_mem_support ht, hrc]; simp [Walk.snd]

private theorem uniquePath_penultimate_eq_treeParent {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {r t : I} (ht : t ≠ r) :
    (hT.uniquePath r t).penultimate = hT.treeParent r t := by
  have hc := hT.isChild_treeParent ht
  rw [hT.isAcyclic.path_concat (hT.uniquePath_isPath r (hT.treeParent r t))
    (hT.uniquePath_isPath r t) hc.adj hc.isAncestor, Walk.penultimate_concat]

private theorem isolated_vertex_leaf_ancestors_empty {V I : Type*}
    {G : SimpleGraph V} {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set (Sym2 V)} (hEx : IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ)
    {v : V} (hiso : ∀ u : V, ¬ G.Adj v u) {t : I} (ht_leaf : IsNonRootLeaf hT r t)
    (ht_γ : γ (hT.treeParent r t) t = {s(v, v)})
    {s : I} (hst : hT.IsAncestor r s t) (hsn : s ≠ t) : adjustedBags hT r β_bag γ s = ∅ := by
  have hs_nleaf : ¬ IsNonRootLeaf hT r s := fun hl ↦ by
    obtain ⟨c, ⟨hsc, _⟩, _⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
      ⟨hT.mem_sector_iff.mpr hst, hsn.symm⟩
    exact hl.not_isChild hsc
  rw [adjustedBags_eq_self (fun h ↦ hs_nleaf h.1)]
  by_cases hsr : s = r
  · subst hsr; exact hEx.isPreTreeDecomp.bag_root
  · let C := (loopClosure G).connectedComponentOf v (by simp)
    have hVC : V(C.val) = {v} := by
      ext w; refine ⟨fun hw ↦ ?_,
        fun h ↦ h ▸ Graph.mem_vertexSet_connectedComponentOf_self (by simp)⟩
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp
        ((Graph.mem_vertexSet_connectedComponentOf_iff (by simp)).mp hw)
      exact mem_singleton_iff.mpr (loopClosure_walk_eq_of_isolated p hiso)
    have hEC : E(C.val) = {s(v, v)} := by
      ext e; rw [C.val.edge_mem_iff_exists_isLink, mem_singleton_iff]
      refine ⟨fun ⟨a, b, hl⟩ ↦ ?_, fun h ↦ h ▸ ⟨v, v, C.property.isInducedSubgraph.isLink_of_mem_mem
        (by simp) (Graph.mem_vertexSet_connectedComponentOf_self (by simp))
        (Graph.mem_vertexSet_connectedComponentOf_self (by simp))⟩⟩
      have ha : a = v := mem_singleton_iff.mp (hVC ▸ hl.left_mem)
      have hb : b = v := mem_singleton_iff.mp (hVC ▸ hl.right_mem)
      subst ha hb; exact (loopClosure_isLink_iff.mp (hl.mono C.property.le)).1
    obtain ⟨c₀, hc₀, hγc₀⟩ := hEx.isPreTreeDecomp.root_comp C; rw [hEC] at hγc₀
    have ht_ne := (isNonRootLeaf_iff.mp ht_leaf).1
    obtain ⟨c₁, ⟨hc₁, htc₁⟩, _⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
      ⟨hT.mem_sector_iff.mpr (hT.isAncestor_root r t), ht_ne⟩
    have hsub_t : γ (hT.treeParent r t) t ⊆ γ r c₁ := by
      rw [← uniquePath_penultimate_eq_treeParent hT ht_ne,
        ← uniquePath_root_snd_of_isChild hT hc₁ htc₁]
      exact cone_penultimate_subset_cone_snd_of_isPath hEx.isPreTreeDecomp
        (hT.uniquePath_isPath r t) ht_ne.symm fun _ _ hab ↦
          hEx.isExactEdge (Walk.adj_of_mem_edges _ hab)
    have hc₁₀ : c₁ = c₀ := by
      by_contra hne; exact Set.disjoint_left.mp
        ((hEx.isPreTreeDecomp.node_partition r).disjoint_of_adj_ne hc₁.adj hc₀.adj hne)
        (hsub_t (ht_γ ▸ mem_singleton _)) (hγc₀ ▸ mem_singleton _)
    subst hc₁₀
    obtain ⟨c₂, ⟨hc₂, hsc₂⟩, _⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
      ⟨hT.mem_sector_iff.mpr (hT.isAncestor_root r s), hsr⟩
    have hc₂₁ : c₂ = c₁ := by
      by_contra hne; exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₂ hc₁ hne)
        (hT.isAncestor_trans hsc₂ hst) htc₁
    subst hc₂₁; rw [hEx.bag_eq_nodePartBoundary s]; ext w
    simp only [mem_nodePartBoundary_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro z hadj hw
    have hqsnd := uniquePath_root_snd_of_isChild hT hc₂ hsc₂
    have hex_q : ∀ ⦃a b : I⦄, s(a, b) ∈ (hT.uniquePath r s).edges →
        IsExactEdge (loopClosure G) γ a b :=
      fun _ _ hab ↦ hEx.isExactEdge (Walk.adj_of_mem_edges _ hab)
    have hEmpty : ∀ {Tset : Set (Sym2 V)}, Tset ⊆ γ r c₂ →
        w ∉ edgeBoundary (loopClosure G) Tset := fun hsub hmem ↦ by
      rw [hγc₀] at hsub
      rw [edgeBoundary_subset_empty_of_isolated hiso _ hsub] at hmem; exact hmem
    by_cases hzp : z = (hT.uniquePath r s).penultimate
    · subst hzp
      rw [hEx.isPreTreeDecomp.edgeBoundary_eq_of_isExactEdge hadj (hEx.isExactEdge hadj)] at hw
      exact hEmpty (hqsnd ▸ cone_penultimate_subset_cone_snd_of_isPath hEx.isPreTreeDecomp
        (hT.uniquePath_isPath r s) (Ne.symm hsr) hex_q) hw
    · exact hEmpty (hqsnd ▸ cone_adj_subset_cone_snd_of_isPath hEx.isPreTreeDecomp
        (hT.uniquePath_isPath r s) (Ne.symm hsr) hex_q hadj hzp) hw

/-- For `k, q ≥ 1`, every exact pre-tree decomposition of `loopClosure G` with bag sizes at most
`k` (width at most `k - 1`) and depth at most `q` induces a `(k, q)`-bounded-depth tree
decomposition of `G` via `adjustedBags`. -/
theorem isTreeDecompositionOfDepthLe_of_isExactPreTreeDecomp {V I : Type*} [Finite I]
    {G : SimpleGraph V} {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V}
    {γ : I → I → Set (Sym2 V)} {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hEx : IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ)
    (hw : HasPreTdWidthLe β_bag k) (hd : HasPreTdDepthLe hT r β_bag q) :
    G.IsTreeDecompositionOfDepthLe hT r (adjustedBags hT r β_bag γ) k q := by
  classical
  have : Finite V := finite_of_isExactPreTreeDecomp hEx
  refine isTreeDecompositionOfDepthLe_iff.mpr ⟨isTreeDecomposition_iff.mpr ⟨hT, ?_, ?_, ?_⟩, ?_, ?_⟩
  · ext v; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨ℓ, hℓ, hγℓ⟩ := exists_leaf_cone_eq_singleton hEx (e := s(v, v)) (by simp)
    exact ⟨ℓ, by rw [adjustedBags_eq_singleton hℓ hγℓ]; exact mem_singleton v⟩
  · intro u v hadj
    obtain ⟨ℓ, hℓ, hγℓ⟩ := exists_leaf_cone_eq_singleton hEx (e := s(u, v))
      (mem_edgeSet_loopClosure_iff.mpr (Or.inr (G.mem_edgeSet.mpr hadj)))
    have hno : ¬ (IsNonRootLeaf hT r ℓ ∧ ∃ w : V, γ (hT.treeParent r ℓ) ℓ = {s(w, w)}) := by
      rintro ⟨_, w, hw_eq⟩
      have heq := mem_singleton_iff.mp (hw_eq ▸ hγℓ ▸ mem_singleton s(u, v) : s(u, v) ∈ {s(w, w)})
      exact hadj.ne ((show u = w by simpa using (heq ▸ Sym2.mem_mk_left u v : u ∈ s(w, w))).trans
        (show v = w by simpa using (heq ▸ Sym2.mem_mk_right u v : v ∈ s(w, w))).symm)
    refine ⟨ℓ, ?_⟩
    rw [adjustedBags_eq_self hno, leaf_bag_eq_edgeBoundary_of_isExact hEx hℓ, hγℓ,
      edgeBoundary_loopClosure_singleton_nonloop hadj]
    exact ⟨mem_insert _ _, mem_insert_of_mem _ (mem_singleton _)⟩
  · intro v
    by_cases hadj : ∃ u : V, G.Adj v u
    · have hfib : {t : I | v ∈ adjustedBags hT r β_bag γ t} =
          {t ∈ Set.univ | v ∈ nodePartBoundary (loopClosure G) hT r γ t} := by
        ext t; simp only [mem_ofPred_eq, mem_univ, true_and]; rw [← hEx.bag_eq_nodePartBoundary t]
        by_cases hcond : IsNonRootLeaf hT r t ∧ ∃ w : V, γ (hT.treeParent r t) t = {s(w, w)}
        · obtain ⟨ht_leaf, w, ht_γ⟩ := hcond
          rw [adjustedBags_eq_singleton ht_leaf ht_γ,
            leaf_bag_eq_edgeBoundary_of_isExact hEx ht_leaf, ht_γ]
          by_cases hvw : v = w
          · subst hvw; rw [edgeBoundary_loopClosure_singleton_loop_of_exists_adj hadj]
          · simp only [mem_singleton_iff, hvw, false_iff]
            exact fun hv ↦ hvw (mem_singleton_iff.mp
              (edgeBoundary_loopClosure_singleton_loop_subset G w hv))
        · exact Iff.of_eq (congrArg (v ∈ ·) (adjustedBags_eq_self hcond))
      rw [hfib]; exact preconnected_induce_nodePartBoundary_of_exact_subtree hEx.isPreTreeDecomp
        (S := Set.univ) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ h ↦ hEx.isExactEdge h) v
    · push Not at hadj
      obtain ⟨ℓ₀, hℓ₀, hγℓ₀⟩ := exists_leaf_cone_eq_singleton hEx (e := s(v, v)) (by simp)
      have hfib : {t : I | v ∈ adjustedBags hT r β_bag γ t} = {ℓ₀} := by
        ext t; rw [mem_ofPred_eq, mem_singleton_iff]
        refine ⟨fun hvt ↦ ?_, fun ht ↦ ht ▸ by
          rw [adjustedBags_eq_singleton hℓ₀ hγℓ₀]; exact mem_singleton v⟩
        rcases (mem_adjustedBags_iff.mp hvt) with ⟨ht_leaf, ht_γ⟩ | ⟨_, hvt⟩
        · by_contra hne
          have hm₁ : s(v, v) ∈ γ (hT.treeParent r t) t := by rw [ht_γ]; exact mem_singleton _
          have hm₂ : s(v, v) ∈ γ (hT.treeParent r ℓ₀) ℓ₀ := by rw [hγℓ₀]; exact mem_singleton _
          exact Set.disjoint_left.mp ((exact_leaf_cones_partition hEx).1 ht_leaf hℓ₀ hne) hm₁ hm₂
        · exact (notMem_bag_of_isolated hEx hadj t hvt).elim
      rw [hfib]; exact Preconnected.of_subsingleton
  · intro t
    by_cases hcond : IsNonRootLeaf hT r t ∧ ∃ v : V, γ (hT.treeParent r t) t = {s(v, v)}
    · obtain ⟨ht_leaf, v, ht_γ⟩ := hcond
      rw [adjustedBags_eq_singleton ht_leaf ht_γ]; exact ⟨finite_singleton v, by simpa using hk⟩
    · rw [adjustedBags_eq_self hcond]; exact hasPreTdWidthLe_iff.mp hw t
  · intro t
    by_cases hcond : IsNonRootLeaf hT r t ∧
        ∃ v : V, γ (hT.treeParent r t) t = {s(v, v)} ∧ ∀ u : V, ¬ G.Adj v u
    · obtain ⟨ht_leaf, v, ht_γ, hiso⟩ := hcond
      have hU : (⋃ s ∈ {s : I | hT.IsAncestor r s t}, adjustedBags hT r β_bag γ s) = {v} := by
        ext w; simp only [mem_iUnion, mem_ofPred_eq, mem_singleton_iff]
        refine ⟨fun ⟨s, hst, hws⟩ ↦ ?_, fun h ↦ h ▸ ⟨t, hT.isAncestor_refl r t, by
          rw [adjustedBags_eq_singleton ht_leaf ht_γ]; exact mem_singleton v⟩⟩
        by_cases hst_eq : s = t
        · subst hst_eq; rwa [adjustedBags_eq_singleton ht_leaf ht_γ, mem_singleton_iff] at hws
        · rw [isolated_vertex_leaf_ancestors_empty hEx hiso ht_leaf ht_γ hst hst_eq] at hws
          exact hws.elim
      rw [hU, ncard_singleton]; exact hq
    · have hU : (⋃ s ∈ {s : I | hT.IsAncestor r s t}, adjustedBags hT r β_bag γ s) =
          ⋃ s ∈ {s : I | hT.IsAncestor r s t}, β_bag s := by
        refine Set.iUnion₂_congr fun s hst ↦ ?_
        by_cases hst_eq : s = t
        · subst hst_eq
          by_cases hcond' : IsNonRootLeaf hT r s ∧ ∃ v : V, γ (hT.treeParent r s) s = {s(v, v)}
          · obtain ⟨hs_leaf, v, hs_γ⟩ := hcond'
            have hadj : ∃ u : V, G.Adj v u := by
              by_contra hno; push Not at hno; exact hcond ⟨hs_leaf, v, hs_γ, hno⟩
            rw [adjustedBags_eq_singleton hs_leaf hs_γ,
              leaf_bag_eq_edgeBoundary_of_isExact hEx hs_leaf, hs_γ,
              edgeBoundary_loopClosure_singleton_loop_of_exists_adj hadj]
          · exact adjustedBags_eq_self hcond'
        · have hs_nleaf : ¬ IsNonRootLeaf hT r s := fun hl ↦ by
            obtain ⟨c, ⟨hsc, _⟩, _⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
              ⟨hT.mem_sector_iff.mpr hst, Ne.symm hst_eq⟩
            exact hl.not_isChild hsc
          exact adjustedBags_eq_self (fun h ↦ hs_nleaf h.1)
      rw [hU, ← hEx.preTdNodeDepth_eq_ncard_iUnion t]; exact hasPreTdDepthLe_iff.mp hd t

/-! ### 2. Transport Lemmas and Bounded-Depth Tree Decomposition to Exact Pre-Tree Decomposition -/

private lemma isAncestor_comap_treeIso {I J : Type*} {T : SimpleGraph I} {T' : SimpleGraph J}
    (hT : T.IsTree) (e : T' ≃g T) (r : I) (s' t' : J) :
    (e.isTree_iff.mpr hT).IsAncestor (e.symm r) s' t' ↔ hT.IsAncestor r (e s') (e t') := by
  let hT' := e.isTree_iff.mpr hT
  have hpath_eq : (((hT'.uniquePath (e.symm r) t').map (e : T' →g T)).copy
      (e.apply_symm_apply r) rfl) = hT.uniquePath r (e t') :=
    hT.uniquePath_eq_of_isPath ((Walk.isPath_copy _ _ _).mpr
      ((hT'.uniquePath_isPath (e.symm r) t').map (f := (e : T' →g T)) e.injective))
  rw [IsTree.isAncestor_def, IsTree.isAncestor_def, ← hpath_eq, Walk.support_copy,
    Walk.support_map, List.mem_map]
  exact ⟨fun hs ↦ ⟨s', hs, rfl⟩, fun ⟨_, hx, hxe⟩ ↦ e.injective hxe ▸ hx⟩

private lemma isChild_comap_treeIso {I J : Type*} {T : SimpleGraph I} {T' : SimpleGraph J}
    (hT : T.IsTree) (e : T' ≃g T) (r : I) (p' c' : J) :
    (e.isTree_iff.mpr hT).IsChild (e.symm r) p' c' ↔ hT.IsChild r (e p') (e c') := by
  rw [IsTree.isChild_def, IsTree.isChild_def, e.map_rel_iff, isAncestor_comap_treeIso]

private lemma treeParent_comap_treeIso {I J : Type*} {T : SimpleGraph I} {T' : SimpleGraph J}
    (hT : T.IsTree) (e : T' ≃g T) (t' : J) (r₀ : I) :
    e ((e.isTree_iff.mpr hT).treeParent (e.symm r₀) t') = hT.treeParent r₀ (e t') := by
  let hT' := e.isTree_iff.mpr hT
  by_cases ht' : t' = e.symm r₀
  · subst ht'; rw [hT'.treeParent_root, e.apply_symm_apply, hT.treeParent_root]
  · exact (hT.isAncestor_treeParent_of_isChild ((isChild_comap_treeIso hT e r₀ _ t').mp
      (hT'.isChild_treeParent ht'))).symm

private lemma isNonRootLeaf_comap_treeIso {I J : Type*} {T : SimpleGraph I} {T' : SimpleGraph J}
    (hT : T.IsTree) (e : T' ≃g T) (r : I) (t' : J) :
    IsNonRootLeaf (e.isTree_iff.mpr hT) (e.symm r) t' ↔ IsNonRootLeaf hT r (e t') := by
  rw [isNonRootLeaf_iff_forall_not_isChild, isNonRootLeaf_iff_forall_not_isChild]
  exact ⟨fun ⟨hne, hc⟩ ↦ ⟨fun h ↦ hne (e.eq_symm_apply.mpr h), fun c hc' ↦ hc (e.symm c)
      ((isChild_comap_treeIso hT e r t' (e.symm c)).mpr (by rwa [e.apply_symm_apply]))⟩,
    fun ⟨hne, hc⟩ ↦ ⟨fun h ↦ hne (by rw [h, e.apply_symm_apply]),
      fun c' hc' ↦ hc (e c') ((isChild_comap_treeIso hT e r t' c').mp hc')⟩⟩

private lemma nodePartBoundary_comap_treeIso {V β I J : Type*} {H : Graph V β}
    {T : SimpleGraph I} {T' : SimpleGraph J} (hT : T.IsTree) (e : T' ≃g T) (r : I)
    (γ : I → I → Set β) (t' : J) :
    nodePartBoundary H (e.isTree_iff.mpr hT) (e.symm r) (fun s₁ s₂ ↦ γ (e s₁) (e s₂)) t' =
      nodePartBoundary H hT r γ (e t') := by
  ext v; simp only [mem_nodePartBoundary_iff]
  exact ⟨fun ⟨u', hadj, hv⟩ ↦ ⟨e u', e.map_rel_iff.mpr hadj, hv⟩,
    fun ⟨u, hadj, hv⟩ ↦ ⟨e.symm u, e.map_rel_iff.mp (by rw [e.apply_symm_apply]; exact hadj),
      by rwa [e.apply_symm_apply]⟩⟩

/-- Transport `IsPreTreeDecomp` along a tree isomorphism `e : T' ≃g T`. -/
theorem IsPreTreeDecomp.comap_treeIso {V β I J : Type*} {H : Graph V β} {T : SimpleGraph I}
    {T' : SimpleGraph J} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) (e : T' ≃g T) :
    IsPreTreeDecomp H (e.isTree_iff.mpr hT) (e.symm r) (β_bag ∘ e)
      (fun s' t' ↦ γ (e s') (e t')) := by
  let hT' := e.isTree_iff.mpr hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change β_bag (e (e.symm r)) = ∅; rw [e.apply_symm_apply]; exact hP.bag_root
  · intro C; obtain ⟨c, hrc, hγ⟩ := hP.root_comp C
    refine ⟨e.symm c, (isChild_comap_treeIso hT e r (e.symm r) (e.symm c)).mpr ?_, ?_⟩ <;>
      simp only [e.apply_symm_apply] <;> assumption
  · intro ℓ' hℓ'; rw [treeParent_comap_treeIso hT e ℓ' r]
    exact hP.leaf_cone_le_one (e ℓ') ((isNonRootLeaf_comap_treeIso hT e r ℓ').mp hℓ')
  · intro t'
    by_cases hleaf' : IsNonRootLeaf hT' (e.symm r) t'
    · rw [isNodeConePartition_of_isNonRootLeaf hleaf', treeParent_comap_treeIso hT e t' r]
      exact (isNodeConePartition_of_isNonRootLeaf
        ((isNonRootLeaf_comap_treeIso hT e r t').mp hleaf')).mp (hP.node_partition (e t'))
    · have hleaf : ¬ IsNonRootLeaf hT r (e t') :=
        fun h ↦ hleaf' ((isNonRootLeaf_comap_treeIso hT e r t').mpr h)
      rw [isNodeConePartition_of_not_isNonRootLeaf hleaf']
      have hp := (isNodeConePartition_of_not_isNonRootLeaf hleaf).mp (hP.node_partition (e t'))
      refine ⟨fun u' hu' ↦ hp.1 (e u') (e.map_rel_iff.mpr hu'), fun u₁' hu₁' u₂' hu₂' hne ↦
        hp.2.1 (e.map_rel_iff.mpr hu₁') (e.map_rel_iff.mpr hu₂') (e.injective.ne hne), ?_⟩
      rw [← hp.2.2]; ext x; simp only [mem_iUnion, mem_neighborSet, exists_prop]
      exact ⟨fun ⟨u', hu', hx⟩ ↦ ⟨e u', e.map_rel_iff.mpr hu', hx⟩, fun ⟨u, hu, hx⟩ ↦
        ⟨e.symm u, e.map_rel_iff.mp (by rw [e.apply_symm_apply]; exact hu),
          by rwa [e.apply_symm_apply]⟩⟩
  · intro t'; rw [nodePartBoundary_comap_treeIso]; exact hP.boundary_subset (e t')
  · intro s' t' hadj; exact hP.edge_disjoint (e s') (e t') (e.map_rel_iff.mpr hadj)

/-- Transport `IsExactPreTreeDecomp` along a tree isomorphism `e : T' ≃g T`. -/
theorem IsExactPreTreeDecomp.comap_treeIso {V β I J : Type*} {H : Graph V β} {T : SimpleGraph I}
    {T' : SimpleGraph J} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hEx : IsExactPreTreeDecomp H hT r β_bag γ) (e : T' ≃g T) :
    IsExactPreTreeDecomp H (e.isTree_iff.mpr hT) (e.symm r) (β_bag ∘ e)
      (fun s' t' ↦ γ (e s') (e t')) := by
  rw [isExactPreTreeDecomp_iff]
  refine ⟨hEx.isPreTreeDecomp.comap_treeIso e, fun s' t' hadj ↦ ?_, fun t' ↦ ?_⟩
  · rw [isExactEdge_iff]; exact isExactEdge_iff.mp (hEx.isExactEdge (e.map_rel_iff.mpr hadj))
  · rw [nodePartBoundary_comap_treeIso]; exact hEx.bag_eq_nodePartBoundary (e t')

/-- Transport `HasPreTdWidthLe` along any reindexing map. -/
theorem HasPreTdWidthLe.comap {I J V : Type*} {β_bag : I → Set V} {k : ℕ}
    (hw : HasPreTdWidthLe β_bag k) (f : J → I) : HasPreTdWidthLe (β_bag ∘ f) k :=
  hasPreTdWidthLe_iff.mpr fun t' ↦ hasPreTdWidthLe_iff.mp hw (f t')

/-- Transport `HasPreTdDepthLe` along a tree isomorphism `e : T' ≃g T`. -/
theorem HasPreTdDepthLe.comap_treeIso {I J V : Type*} {T : SimpleGraph I} {T' : SimpleGraph J}
    {hT : T.IsTree} {r : I} {β_bag : I → Set V} {q : ℕ}
    (hd : HasPreTdDepthLe hT r β_bag q) (e : T' ≃g T) :
    HasPreTdDepthLe (e.isTree_iff.mpr hT) (e.symm r) (β_bag ∘ e) q := by
  classical
  let hT' := e.isTree_iff.mpr hT; rw [hasPreTdDepthLe_iff]; intro t'; rw [preTdNodeDepth_eq_sum]
  have hsum :
      (∑ s' ∈ (hT'.ancestorFinset (e.symm r) t').erase (e.symm r),
          ((β_bag ∘ e) s' \ (β_bag ∘ e) (hT'.treeParent (e.symm r) s')).ncard) =
        ∑ s ∈ (hT.ancestorFinset r (e t')).erase r,
          (β_bag s \ β_bag (hT.treeParent r s)).ncard := by
    refine Finset.sum_bij (fun s' _ ↦ e s') ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ ?_
    · intro s' hs'; simp only [Finset.mem_erase, IsTree.mem_ancestorFinset_iff] at hs' ⊢
      exact ⟨fun h ↦ hs'.1 (e.eq_symm_apply.mpr h),
        (isAncestor_comap_treeIso hT e r s' t').mp hs'.2⟩
    · intro s hs; simp only [Finset.mem_erase, IsTree.mem_ancestorFinset_iff] at hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      simp only [Finset.mem_erase, IsTree.mem_ancestorFinset_iff]
      exact ⟨fun h ↦ hs.1 (e.symm.injective h),
        (isAncestor_comap_treeIso hT e r (e.symm s) t').mpr
          (by rw [e.apply_symm_apply]; exact hs.2)⟩
    · intro s' _; simp only [Function.comp_apply, treeParent_comap_treeIso hT e s' r]
  rw [hsum, ← preTdNodeDepth_eq_sum]; exact hasPreTdDepthLe_iff.mp hd (e t')

private inductive PreTdNode {V I : Type*} (G : SimpleGraph V) (X : I → Set V) : Type _
  | root : PreTdNode G X
  | compNode (C : (loopClosure G).ConnectedComponent)
      (t : {t : I | (V(C.val) ∩ X t).Nonempty}) : PreTdNode G X
  | edgeLeaf (e : {e : Sym2 V // e ∈ E(loopClosure G)}) : PreTdNode G X

private noncomputable def preTdNodeToSum {V I : Type*} (G : SimpleGraph V) (X : I → Set V) :
    PreTdNode G X → Unit ⊕ (V × I) ⊕ Sym2 V
  | .root => .inl ()
  | .compNode C t => .inr (.inl (Classical.choose C.property.nonempty, t.val))
  | .edgeLeaf e => .inr (.inr e.val)

private instance instFinitePreTdNode {V I : Type*} [Finite V] [Finite I] (G : SimpleGraph V)
    (X : I → Set V) : Finite (PreTdNode G X) := by
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite I
  refine Finite.of_injective (preTdNodeToSum G X) ?_
  rintro (_ | ⟨C₁, t₁⟩ | e₁) (_ | ⟨C₂, t₂⟩ | e₂) h <;>
    simp only [preTdNodeToSum, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rfl
  · have hC : C₁ = C₂ := Graph.ConnectedComponent.eq_of_mem_of_mem
      (Classical.choose_spec C₁.property.nonempty)
      (h.1 ▸ Classical.choose_spec C₂.property.nonempty)
    subst hC; exact congrArg _ (Subtype.ext h.2)
  · exact congrArg _ (Subtype.ext h)

private theorem connected_induce_component_simple {V : Type*} {G : SimpleGraph V}
    (C : (loopClosure G).ConnectedComponent) : (G.induce V(C.val)).Connected := by
  obtain ⟨v₀, hv₀⟩ := C.property.nonempty
  refine (SimpleGraph.connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨v₀, hv₀⟩⟩⟩
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (C.property.connected.reachable hx hy)
  have hwalk : ∀ ⦃a b : V⦄ (q : C.val.Walk a b) (ha : a ∈ V(C.val)) (hb : b ∈ V(C.val)),
      (G.induce V(C.val)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q; induction q with
    | nil => intro _ _; exact .refl _
    | @cons x y _ _ hlink _ ih =>
      intro hx' hz'; have hy' : y ∈ V(C.val) := hlink.right_mem
      rcases (loopClosure_isLink_iff.mp (hlink.mono C.property.le)).2 with rfl | hadj
      exacts [ih hy' hz', (SimpleGraph.Adj.reachable
        (show (G.induce V(C.val)).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hadj)).trans (ih hy' hz')]
  exact hwalk p hx hy

private noncomputable def compRoot {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    (C : (loopClosure G).ConnectedComponent) : {t : I | (V(C.val) ∩ X t).Nonempty} := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let S : Finset I := Finset.univ.filter fun t ↦ (V(C.val) ∩ X t).Nonempty
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := C.property.nonempty; obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex v
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, v, hv, ht⟩⟩
  let hmin := S.exists_min_image (T.vertexLength r) hSne
  exact ⟨Classical.choose hmin, (Finset.mem_filter.mp (Classical.choose_spec hmin).1).2⟩

private theorem compRoot_min_vertexLength {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    (C : (loopClosure G).ConnectedComponent) {t : I} (ht : (V(C.val) ∩ X t).Nonempty) :
    T.vertexLength r (compRoot hTD r C).val ≤ T.vertexLength r t := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let S : Finset I := Finset.univ.filter fun s ↦ (V(C.val) ∩ X s).Nonempty
  exact (Classical.choose_spec (S.exists_min_image (T.vertexLength r)
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩)).2 t
    (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)

private theorem compRoot_isAncestor {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} (hT : T.IsTree) {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (r : I) (C : (loopClosure G).ConnectedComponent)
    (t : {t : I | (V(C.val) ∩ X t).Nonempty}) : hT.IsAncestor r (compRoot hTD r C).val t.val := by
  classical
  by_contra hnot
  have hrc_ne : (compRoot hTD r C).val ≠ r :=
    fun h ↦ hnot (by rw [h]; exact hT.isAncestor_root r t.val)
  obtain ⟨w⟩ := connected_induce_bagFiber hTD (connected_induce_component_simple C)
    (compRoot hTD r C) t
  let ι : T.induce {s : I | (V(C.val) ∩ X s).Nonempty} →g T :=
    { toFun := Subtype.val, map_rel' := fun h ↦ h }
  have hp_eq : (w.toPath.val.map ι) = hT.uniquePath (compRoot hTD r C).val t.val :=
    hT.uniquePath_eq_of_isPath (w.toPath.property.map Subtype.coe_injective)
  have hp_mem := (treeParent_mem_support_of_mem_sector_notMem hT hrc_ne
    (hT.uniquePath (compRoot hTD r C).val t.val) (hT.self_mem_sector r _) hnot).2
  rw [← hp_eq, Walk.support_map, List.mem_map] at hp_mem; obtain ⟨z, _, hz⟩ := hp_mem
  have hmem : (V(C.val) ∩ X (hT.treeParent r (compRoot hTD r C).val)).Nonempty :=
      (hz : z.val = _) ▸ z.property
  have hle := compRoot_min_vertexLength hTD r C hmem
  have hstep := hT.vertexLength_treeParent_add_one hrc_ne; omega

private noncomputable def edgeEnd {V : Type*} (G : SimpleGraph V)
    (e : {e : Sym2 V // e ∈ E(loopClosure G)}) : V :=
  Classical.choose ((loopClosure G).exists_isLink_of_mem_edgeSet e.property)

private theorem edgeEnd_exists_isLink {V : Type*} (G : SimpleGraph V)
    (e : {e : Sym2 V // e ∈ E(loopClosure G)}) :
    ∃ v : V, (loopClosure G).IsLink e.val (edgeEnd G e) v :=
  Classical.choose_spec ((loopClosure G).exists_isLink_of_mem_edgeSet e.property)

private theorem edgeEnd_inc {V : Type*} (G : SimpleGraph V)
    (e : {e : Sym2 V // e ∈ E(loopClosure G)}) : (loopClosure G).Inc e.val (edgeEnd G e) :=
  (edgeEnd_exists_isLink G e).choose_spec.inc_left

private noncomputable def edgeComp {V : Type*} (G : SimpleGraph V)
    (e : {e : Sym2 V // e ∈ E(loopClosure G)}) : (loopClosure G).ConnectedComponent :=
  (loopClosure G).connectedComponentOf (edgeEnd G e) (by simp)

private theorem edgeComp_eq_iff_mem_edgeSet {V : Type*} {G : SimpleGraph V}
    {e : {e : Sym2 V // e ∈ E(loopClosure G)}} {C : (loopClosure G).ConnectedComponent} :
    edgeComp G e = C ↔ e.val ∈ E(C.val) := by
  refine ⟨fun h ↦ h ▸ (edgeComp G e).property.isClosedSubgraph.closed (edgeEnd_inc G e)
    (Graph.mem_vertexSet_connectedComponentOf_self (by simp)), fun heC ↦ ?_⟩
  obtain ⟨_, _, hab⟩ := C.val.exists_isLink_of_mem_edgeSet heC
  have huC : edgeEnd G e ∈ V(C.val) := by
    rcases (edgeEnd_inc G e).eq_or_eq_of_isLink (hab.mono C.property.le) with rfl | rfl
    exacts [hab.left_mem, hab.right_mem]
  exact Graph.ConnectedComponent.eq_of_mem_of_mem
    (Graph.mem_vertexSet_connectedComponentOf_self (by simp)) huC

private theorem exists_bag_covering_loopClosure_edge {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (e : {e : Sym2 V // e ∈ E(loopClosure G)}) :
    ∃ t : I, ∀ w : V, (loopClosure G).Inc e.val w → w ∈ X t := by
  obtain ⟨_, huv⟩ := edgeEnd_exists_isLink G e
  rcases (loopClosure_isLink_iff.mp huv).2 with rfl | hadj
  · obtain ⟨t, hu⟩ := hTD.exists_mem_of_vertex (edgeEnd G e)
    exact ⟨t, fun w hw ↦ by rcases hw.eq_or_eq_of_isLink huv with rfl | rfl <;> exact hu⟩
  · obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj hadj
    exact ⟨t, fun w hw ↦ by rcases hw.eq_or_eq_of_isLink huv with rfl | rfl <;> assumption⟩

private noncomputable def edgeAttach {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (e : {e : Sym2 V // e ∈ E(loopClosure G)}) :
    {t : I | (V((edgeComp G e).val) ∩ X t).Nonempty} :=
  ⟨Classical.choose (exists_bag_covering_loopClosure_edge hTD e), edgeEnd G e,
    Graph.mem_vertexSet_connectedComponentOf_self (by simp),
    Classical.choose_spec (exists_bag_covering_loopClosure_edge hTD e) _ (edgeEnd_inc G e)⟩

private theorem mem_bag_edgeAttach_of_inc {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (e : {e : Sym2 V // e ∈ E(loopClosure G)}) {w : V} (hw : (loopClosure G).Inc e.val w) :
    w ∈ X (edgeAttach hTD e).val :=
  Classical.choose_spec (exists_bag_covering_loopClosure_edge hTD e) w hw

private def preTdAdj {V I : Type*} [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I) :
    PreTdNode G X → PreTdNode G X → Prop
  | .root, .compNode C t => t = compRoot hTD r C
  | .compNode C t, .root => t = compRoot hTD r C
  | .compNode C₁ t₁, .compNode C₂ t₂ => C₁ = C₂ ∧ T.Adj t₁.val t₂.val
  | .compNode C t, .edgeLeaf e => C = edgeComp G e ∧ t.val = (edgeAttach hTD e).val
  | .edgeLeaf e, .compNode C t => C = edgeComp G e ∧ t.val = (edgeAttach hTD e).val
  | _, _ => False

private noncomputable def preTdGraph {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I) :
    SimpleGraph (PreTdNode G X) where
  Adj := preTdAdj hTD r
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> simp only [preTdAdj] at h ⊢
    exacts [h, h, ⟨h.1.symm, h.2.symm⟩, h, h]⟩
  loopless := ⟨fun a h ↦ by cases a <;> simp only [preTdAdj] at h; exact T.loopless.irrefl _ h.2⟩

private lemma adj_root_compRoot {V I : Type*} [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    (C : (loopClosure G).ConnectedComponent) :
    (preTdGraph hTD r).Adj .root (.compNode C (compRoot hTD r C)) := rfl

private lemma adj_compNode_compNode {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    {C : (loopClosure G).ConnectedComponent} {t₁ t₂ : {t : I | (V(C.val) ∩ X t).Nonempty}}
    (hadj : T.Adj t₁.val t₂.val) : (preTdGraph hTD r).Adj (.compNode C t₁) (.compNode C t₂) :=
  ⟨rfl, hadj⟩

private lemma adj_compNode_edgeLeaf {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    (e : {e : Sym2 V // e ∈ E(loopClosure G)}) :
    (preTdGraph hTD r).Adj (.compNode (edgeComp G e) (edgeAttach hTD e)) (.edgeLeaf e) := ⟨rfl, rfl⟩

private def liftCompWalk {V I : Type*} [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    (C : (loopClosure G).ConnectedComponent) {u : I} :
    ∀ {v : I} (p : T.Walk u v) (hp : ∀ z ∈ p.support, z ∈ {t : I | (V(C.val) ∩ X t).Nonempty}),
    (preTdGraph hTD r).Walk (.compNode C ⟨u, hp u p.start_mem_support⟩)
      (.compNode C ⟨v, hp v p.end_mem_support⟩)
  | _, .nil, _ => .nil
  | _, .cons hadj q, hp =>
    .cons (adj_compNode_compNode hTD r hadj)
      (liftCompWalk hTD r C q fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

private lemma liftCompWalk_support_map {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    (C : (loopClosure G).ConnectedComponent) {u v : I} (p : T.Walk u v)
    (hp : ∀ z ∈ p.support, z ∈ {t : I | (V(C.val) ∩ X t).Nonempty}) :
    (liftCompWalk hTD r C p hp).support.map
        (fun | .compNode _ t => some t.val | _ => none) = p.support.map some := by
  induction p with
  | nil => simp [liftCompWalk]
  | cons _ _ ih =>
    simp only [liftCompWalk, Walk.support_cons, List.map_cons]; exact congrArg _ (ih _)

private lemma liftCompWalk_isPath {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    (C : (loopClosure G).ConnectedComponent) {u v : I} {p : T.Walk u v} (hp_path : p.IsPath)
    (hp : ∀ z ∈ p.support, z ∈ {t : I | (V(C.val) ∩ X t).Nonempty}) :
    (liftCompWalk hTD r C p hp).IsPath := by
  refine Walk.IsPath.mk' (List.Nodup.of_map (fun | .compNode _ t => some t.val | _ => none) ?_)
  rw [liftCompWalk_support_map]; exact hp_path.support_nodup.map (Option.some_injective I)

private lemma liftCompWalk_mem_support {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    (C : (loopClosure G).ConnectedComponent) {u v : I} (p : T.Walk u v)
    (hp : ∀ z ∈ p.support, z ∈ {t : I | (V(C.val) ∩ X t).Nonempty}) (x : PreTdNode G X) :
    x ∈ (liftCompWalk hTD r C p hp).support ↔ ∃ s, x = .compNode C s ∧ s.val ∈ p.support := by
  induction p with
  | nil =>
    simp only [liftCompWalk, Walk.support_nil, List.mem_singleton]
    exact ⟨fun hx ↦ ⟨_, hx, rfl⟩,
      fun ⟨_, hx, hs⟩ ↦ by subst hx; exact congrArg _ (Subtype.ext (by simpa using hs))⟩
  | cons _ _ ih =>
    simp only [liftCompWalk, Walk.support_cons, List.mem_cons]
    refine ⟨fun h ↦ h.elim (fun hx ↦ ⟨_, hx, Or.inl rfl⟩) (fun hx ↦ ?_), fun ⟨s, hx, hs⟩ ↦ ?_⟩
    · obtain ⟨s, hxs, hsq⟩ := (ih _).mp hx; exact ⟨s, hxs, Or.inr hsq⟩
    · subst hx; rcases hs with rfl | hsq
      · exact Or.inl (congrArg _ (Subtype.ext rfl))
      · exact Or.inr ((ih _).mpr ⟨s, rfl, hsq⟩)

private lemma comp_path_mem_fiber {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    (hT : T.IsTree) {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (C : (loopClosure G).ConnectedComponent) (t₁ t₂ : {t : I | (V(C.val) ∩ X t).Nonempty}) :
    ∀ z ∈ (hT.uniquePath t₁.val t₂.val).support, z ∈ {t : I | (V(C.val) ∩ X t).Nonempty} := by
  classical
  intro z hz
  obtain ⟨w⟩ := connected_induce_bagFiber hTD (connected_induce_component_simple C) t₁ t₂
  let ι : T.induce {t : I | (V(C.val) ∩ X t).Nonempty} →g T :=
    { toFun := Subtype.val, map_rel' := fun h ↦ h }
  have heq : w.toPath.val.map ι = hT.uniquePath t₁.val t₂.val :=
    hT.uniquePath_eq_of_isPath (w.toPath.property.map Subtype.coe_injective)
  rw [← heq, Walk.support_map, List.mem_map] at hz; obtain ⟨y, _, rfl⟩ := hz; exact y.property

private lemma walk_compNode_mem_support {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {hTD : G.IsTreeDecomposition T X} {r : I}
    {C : (loopClosure G).ConnectedComponent} {a u : PreTdNode G X}
    (w : (preTdGraph hTD r).Walk a u) (hC : ∃ t, a = .compNode C t)
    (hnoRoot : .root ∉ w.support) (hnoLeaf : ∀ e, .edgeLeaf e ∉ w.support) :
    ∀ z ∈ w.support, ∃ s, z = .compNode C s := by
  induction w with
  | nil =>
    rcases hC with ⟨t, rfl⟩; simp only [Walk.support_nil, List.mem_singleton]
    exact fun z h ↦ ⟨t, h⟩
  | @cons _ b _ hadj q ih =>
    rcases hC with ⟨t, rfl⟩
    have hnoRoot' : .root ∉ q.support := fun h ↦ hnoRoot (by simp [h])
    have hnoLeaf' : ∀ e, .edgeLeaf e ∉ q.support := fun e h ↦ hnoLeaf e (by simp [h])
    cases b with
    | root => exact (hnoRoot' q.start_mem_support).elim
    | edgeLeaf e => exact (hnoLeaf' e q.start_mem_support).elim
    | compNode C₂ t₂ =>
      have hCC : C = C₂ := hadj.1; subst hCC; intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun h ↦ ⟨t, h⟩) (ih ⟨t₂, rfl⟩ hnoRoot' hnoLeaf' z)

private lemma cycle_root_absurd {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {hTD : G.IsTreeDecomposition T X} {r : I}
    {a : PreTdNode G X} (cr : (preTdGraph hTD r).Walk a a) (ha : a = .root)
    (hc : cr.IsCycle) (hnoLeaf : ∀ e, .edgeLeaf e ∉ cr.support) : False := by
  classical
  have hadj_root : ∀ {x}, (preTdGraph hTD r).Adj .root x →
      ∃ C, x = .compNode C (compRoot hTD r C) := fun {x} hx ↦ by
    cases x with
    | root | edgeLeaf _ => exact False.elim hx
    | compNode C t => exact ⟨C, congrArg _ hx⟩
  cases cr with
  | nil => exact hc.ne_nil rfl
  | @cons _ b _ hadj₁ q =>
    subst ha; obtain ⟨C₁, hC₁⟩ := hadj_root hadj₁
    have hb_ne : b ≠ .root := by rw [hC₁]; simp
    cases hqr : q.reverse with
    | nil => cases q with | nil => exact hb_ne rfl | cons _ _ => simp at hqr
    | @cons _ d _ hadj₂ q' =>
      obtain ⟨C₂, hC₂⟩ := hadj_root hadj₂
      have hqr_nd : (PreTdNode.root :: q'.support).Nodup := by
        have h : q.reverse.support.Nodup := by
          rw [Walk.support_reverse, List.nodup_reverse]
          simpa [Walk.support_cons] using hc.support_nodup
        rwa [hqr, Walk.support_cons] at h
      have hq'_noRoot : .root ∉ q'.support := (List.nodup_cons.mp hqr_nd).1
      have hq'_nd : q'.support.Nodup := (List.nodup_cons.mp hqr_nd).2
      have hq'_noLeaf : ∀ e, .edgeLeaf e ∉ q'.support := fun e he ↦ by
        have he_qr : PreTdNode.edgeLeaf e ∈ q.reverse.support := by rw [hqr]; simp [he]
        rw [Walk.support_reverse, List.mem_reverse] at he_qr; exact hnoLeaf e (by simp [he_qr])
      obtain ⟨s, hs⟩ := walk_compNode_mem_support q' ⟨compRoot hTD r C₂, hC₂⟩ hq'_noRoot
        hq'_noLeaf b q'.end_mem_support
      have hCC : C₁ = C₂ := by rw [hC₁] at hs; injection hs
      have hdb : d = b := by rw [hC₁, hC₂, hCC]
      subst hdb
      have hq'nil : q' = .nil := by
        cases q' with
        | nil => rfl
        | cons _ q'' =>
          simp only [Walk.support_cons, List.nodup_cons] at hq'_nd
          exact (hq'_nd.1 q''.end_mem_support).elim
      subst hq'nil
      have hq_eq : q = .cons hadj₂.symm .nil := by
        have h := congrArg Walk.reverse hqr; simpa [Walk.reverse_reverse] using h
      subst hq_eq; exact hc.snd_ne_penultimate rfl

private theorem isTree_preTdGraph {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} (hT : T.IsTree) {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (r : I) : (preTdGraph hTD r).IsTree := by
  classical
  have to_root : ∀ u : PreTdNode G X, (preTdGraph hTD r).Reachable .root u
    | .root => .refl _
    | .compNode C t => (adj_root_compRoot hTD r C).reachable.trans
        ⟨liftCompWalk hTD r C (hT.uniquePath (compRoot hTD r C).val t.val)
          (comp_path_mem_fiber hT hTD C _ _)⟩
    | .edgeLeaf e => ((adj_root_compRoot hTD r (edgeComp G e)).reachable.trans
        ⟨liftCompWalk hTD r (edgeComp G e)
          (hT.uniquePath (compRoot hTD r (edgeComp G e)).val (edgeAttach hTD e).val)
          (comp_path_mem_fiber hT hTD (edgeComp G e) _ _)⟩).trans
        (adj_compNode_edgeLeaf hTD r e).reachable
  refine ⟨(SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ (to_root a).symm.trans (to_root b),
    ⟨.root⟩⟩, fun v c hc ↦ ?_⟩
  by_cases hleaf : ∃ e, PreTdNode.edgeLeaf e ∈ c.support
  · obtain ⟨e, he⟩ := hleaf
    have hc' := hc.rotate he; let cr := c.rotate (.edgeLeaf e) he
    have hcr_nn : ¬ cr.Nil := fun h ↦ hc'.ne_nil (Walk.eq_nil_iff_nil.mpr h)
    have hadj_eq : ∀ {y}, (preTdGraph hTD r).Adj (.edgeLeaf e) y →
        y = .compNode (edgeComp G e) (edgeAttach hTD e) := fun {y} hy ↦ by
      cases y with
      | root | edgeLeaf _ => exact False.elim hy
      | compNode C t => rcases hy with ⟨hC, ht⟩; subst hC; exact congrArg _ (Subtype.ext ht)
    exact hc'.snd_ne_penultimate ((hadj_eq (cr.adj_snd hcr_nn)).trans
      (hadj_eq (cr.adj_penultimate hcr_nn).symm).symm)
  · push Not at hleaf
    by_cases hroot : PreTdNode.root ∈ c.support
    · have hc' := hc.rotate hroot; let cr := c.rotate .root hroot
      have hcr_noLeaf : ∀ e, .edgeLeaf e ∉ cr.support := fun e he ↦ by
        cases hcr : cr with
        | nil => exact hc'.ne_nil hcr
        | cons _ q =>
          rw [hcr, Walk.support_cons, List.mem_cons] at he
          have hm : PreTdNode.edgeLeaf e ∈ cr.support.tail := by
            rw [hcr, Walk.support_cons, List.tail_cons]; exact he.resolve_left (by simp)
          exact hleaf e (List.tail_subset c.support ((c.support_rotate .root hroot).mem_iff.mp hm))
      exact cycle_root_absurd cr rfl hc' hcr_noLeaf
    · cases hv : v with
      | root => exact (hroot (hv ▸ c.start_mem_support)).elim
      | edgeLeaf e => exact (hleaf e (hv ▸ c.start_mem_support)).elim
      | compNode C t =>
        subst hv
        let S : Set (PreTdNode G X) := {z | ∃ s, z = .compNode C s}
        let c' := c.induce S (walk_compNode_mem_support c ⟨t, rfl⟩ hroot hleaf)
        have hc' : c'.IsCycle := by
          apply Walk.IsCycle.of_map (f := (Embedding.induce S).toHom)
          rw [Walk.map_induce]; exact hc
        let φ : (preTdGraph hTD r).induce S →g T :=
          { toFun := fun z ↦ match z.val with | .compNode _ s => s.val | _ => r
            map_rel' := fun {a b} hadj ↦ by
              rcases a with ⟨_, ⟨s₁, rfl⟩⟩; rcases b with ⟨_, ⟨s₂, rfl⟩⟩; exact hadj.2 }
        have hφ_inj : Function.Injective φ := fun a b heq ↦ by
          rcases a with ⟨_, ⟨s₁, rfl⟩⟩; rcases b with ⟨_, ⟨s₂, rfl⟩⟩
          exact Subtype.ext (congrArg (PreTdNode.compNode C) (Subtype.ext heq))
        exact hT.isAcyclic _ (hc'.map hφ_inj)

private lemma preTdGraph_uniquePath_compNode {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} (hT : T.IsTree) {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (r : I) (hT' : (preTdGraph hTD r).IsTree) (C : (loopClosure G).ConnectedComponent)
    (t : {t : I | (V(C.val) ∩ X t).Nonempty}) :
    hT'.uniquePath .root (.compNode C t) = .cons (adj_root_compRoot hTD r C)
      (liftCompWalk hTD r C (hT.uniquePath (compRoot hTD r C).val t.val)
        (comp_path_mem_fiber hT hTD C _ _)) := by
  have hpath := liftCompWalk_isPath hTD r C (hT.uniquePath_isPath (compRoot hTD r C).val t.val)
    (comp_path_mem_fiber hT hTD C _ _)
  refine (hT'.uniquePath_eq_of_isPath
    (Walk.IsPath.cons (h := adj_root_compRoot hTD r C) hpath ?_)).symm
  rw [liftCompWalk_mem_support]; rintro ⟨s, h, _⟩; cases h

private lemma preTdGraph_uniquePath_edgeLeaf {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} (hT : T.IsTree) {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (r : I) (hT' : (preTdGraph hTD r).IsTree) (e : {e : Sym2 V // e ∈ E(loopClosure G)}) :
    hT'.uniquePath .root (.edgeLeaf e) =
      (hT'.uniquePath .root (.compNode (edgeComp G e) (edgeAttach hTD e))).concat
        (adj_compNode_edgeLeaf hTD r e) := by
  have hp := hT'.uniquePath_isPath .root (.compNode (edgeComp G e) (edgeAttach hTD e))
  have hnot : .edgeLeaf e ∉
      (hT'.uniquePath .root (.compNode (edgeComp G e) (edgeAttach hTD e))).support := by
    rw [preTdGraph_uniquePath_compNode hT hTD r hT', Walk.support_cons, List.mem_cons]
    rintro (h | h); · cases h
    · rw [liftCompWalk_mem_support] at h; rcases h with ⟨s, hs, _⟩; cases hs
  refine (hT'.uniquePath_eq_of_isPath (Walk.IsPath.mk' ?_)).symm
  rw [Walk.support_concat, List.nodup_append]
  refine ⟨hp.support_nodup, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
  rw [List.mem_singleton.mp hb] at hab; subst hab; exact hnot ha

private lemma isNonRootLeaf_edgeLeaf {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} (hT : T.IsTree) {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (r : I) (hT' : (preTdGraph hTD r).IsTree) (e : {e : Sym2 V // e ∈ E(loopClosure G)}) :
    IsNonRootLeaf hT' .root (.edgeLeaf e) := by
  refine isNonRootLeaf_iff_forall_not_isChild.mpr ⟨by simp, fun c hc ↦ ?_⟩
  have hc_eq : c = .compNode (edgeComp G e) (edgeAttach hTD e) := by
    cases c with
    | root | edgeLeaf _ => exact False.elim hc.adj
    | compNode C t => rcases hc.adj with ⟨hC, ht⟩; subst hC; exact congrArg _ (Subtype.ext ht)
  have htreePar : hT'.treeParent .root (.edgeLeaf e) =
      .compNode (edgeComp G e) (edgeAttach hTD e) := by
    refine (hT'.treeParent_eq_iff (by simp)).mpr ⟨adj_compNode_edgeLeaf hTD r e, ?_⟩
    rw [IsTree.isAncestor_def, preTdGraph_uniquePath_edgeLeaf hT hTD r hT' e]
    simp [Walk.support_concat]
  have hm := hT'.mem_children_iff.mpr hc; rw [hc_eq, ← htreePar] at hm
  exact treeParent_notMem_children hT' (by simp : (PreTdNode.edgeLeaf e : PreTdNode G X) ≠ .root) hm

private lemma edgeLeaf_cones_singleton {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} (hT : T.IsTree) {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (r : I) (hT' : (preTdGraph hTD r).IsTree) (e₀ : {e : Sym2 V // e ∈ E(loopClosure G)}) :
    {e : Sym2 V | ∃ he : e ∈ E(loopClosure G),
      PreTdNode.edgeLeaf ⟨e, he⟩ ∈ hT'.sector .root (.edgeLeaf e₀)} = {e₀.val} := by
  have hleaf := isNonRootLeaf_edgeLeaf hT hTD r hT' e₀
  rw [hT'.sector_eq_insert_biUnion_children .root _, (isNonRootLeaf_iff.mp hleaf).2,
    biUnion_empty, insert_empty_eq]
  ext e; simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by cases h; rfl, fun h ↦ ⟨h ▸ e₀.property, by subst h; rfl⟩⟩

private noncomputable def preTdCones {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (r : I)
    (hT' : (preTdGraph hTD r).IsTree) (u v : PreTdNode G X) : Set (Sym2 V) :=
  let _ := Classical.propDecidable
  if hT'.IsChild .root u v then
    {e : Sym2 V | ∃ he : e ∈ E(loopClosure G), PreTdNode.edgeLeaf ⟨e, he⟩ ∈ hT'.sector .root v}
  else if hT'.IsChild .root v u then E(loopClosure G) \
    {e : Sym2 V | ∃ he : e ∈ E(loopClosure G), PreTdNode.edgeLeaf ⟨e, he⟩ ∈ hT'.sector .root u}
  else ∅

private lemma preTdCones_child {V I : Type*} [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {hTD : G.IsTreeDecomposition T X} {r : I} {hT' : (preTdGraph hTD r).IsTree}
    {u v : PreTdNode G X} (huv : hT'.IsChild .root u v) :
    preTdCones hTD r hT' u v = {e : Sym2 V | ∃ he : e ∈ E(loopClosure G),
      PreTdNode.edgeLeaf ⟨e, he⟩ ∈ hT'.sector .root v} := by
  classical
  dsimp only [preTdCones]; split_ifs; rfl

private lemma preTdCones_parent {V I : Type*} [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {hTD : G.IsTreeDecomposition T X} {r : I} {hT' : (preTdGraph hTD r).IsTree}
    {u v : PreTdNode G X} (hvu : hT'.IsChild .root v u) :
    preTdCones hTD r hT' u v = E(loopClosure G) \ {e : Sym2 V | ∃ he : e ∈ E(loopClosure G),
      PreTdNode.edgeLeaf ⟨e, he⟩ ∈ hT'.sector .root u} := by
  classical
  have hnot : ¬ hT'.IsChild .root u v := fun h ↦ by
    have h1 := hvu.vertexLength_eq; have h2 := h.vertexLength_eq; omega
  dsimp only [preTdCones]; split_ifs; rfl

private lemma preTdCones_root_comp {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} (hT : T.IsTree) {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (r : I) (hT' : (preTdGraph hTD r).IsTree) (C : (loopClosure G).ConnectedComponent) :
    hT'.IsChild .root .root (.compNode C (compRoot hTD r C)) ∧
      preTdCones hTD r hT' .root (.compNode C (compRoot hTD r C)) = E(C.val) := by
  have hrc : hT'.IsChild .root .root (.compNode C (compRoot hTD r C)) :=
    ⟨adj_root_compRoot hTD r C, hT'.isAncestor_root .root _⟩
  refine ⟨hrc, ?_⟩; rw [preTdCones_child hrc]; ext e
  simp only [mem_ofPred_eq, IsTree.mem_sector_iff, IsTree.isAncestor_def]
  refine ⟨fun ⟨he, hmem⟩ ↦ ?_, fun heC ↦ ?_⟩
  · rw [preTdGraph_uniquePath_edgeLeaf hT hTD r hT', Walk.support_concat, List.mem_append,
      List.mem_singleton, preTdGraph_uniquePath_compNode hT hTD r hT', Walk.support_cons,
      List.mem_cons] at hmem
    rcases hmem with (h | h) | h <;> try (cases h)
    rw [liftCompWalk_mem_support] at h; rcases h with ⟨s, hs, _⟩
    exact edgeComp_eq_iff_mem_edgeSet.mp (by injection hs : C = edgeComp G ⟨e, he⟩).symm
  · have hCe : edgeComp G ⟨e, C.property.le.edgeSet_mono heC⟩ = C :=
      edgeComp_eq_iff_mem_edgeSet.mpr heC
    refine ⟨C.property.le.edgeSet_mono heC, ?_⟩
    rw [preTdGraph_uniquePath_edgeLeaf hT hTD r hT', Walk.support_concat, List.mem_append,
      preTdGraph_uniquePath_compNode hT hTD r hT', Walk.support_cons, List.mem_cons]
    refine Or.inl (Or.inr ?_); rw [liftCompWalk_mem_support]
    exact ⟨compRoot hTD r (edgeComp G _), by rw [hCe], Walk.start_mem_support _⟩

private theorem isExactPreTreeDecomp_preTdGraph {V I : Type*} [Finite I]
    {G : SimpleGraph V} {T : SimpleGraph I} (hT : T.IsTree) {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) (r : I) :
    let hT' := isTree_preTdGraph hT hTD r
    let γ' := preTdCones hTD r hT'
    let β' := nodePartBoundary (loopClosure G) hT' .root γ'
    IsExactPreTreeDecomp (loopClosure G) hT' .root β' γ' := by
  intro hT' γ' β'
  have hroot_bd : β' .root = ∅ := by
    ext v; dsimp only [β', γ']
    simp only [mem_nodePartBoundary_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro c hadj hv
    obtain ⟨C, rfl⟩ : ∃ C, c = .compNode C (compRoot hTD r C) := by
      cases c with
      | root | edgeLeaf _ => exact False.elim hadj
      | compNode C t => exact ⟨C, congrArg _ hadj⟩
    rw [(preTdCones_root_comp hT hTD r hT' C).2, mem_edgeBoundary_iff] at hv
    rcases hv with ⟨e₁, he₁, _, he₂, hinc₁, hinc₂⟩
    obtain ⟨a, b, hab⟩ := C.val.exists_isLink_of_mem_edgeSet he₁
    have hvC : v ∈ V(C.val) := by
      rcases hinc₁.eq_or_eq_of_isLink (hab.mono C.property.le) with rfl | rfl
      exacts [hab.left_mem, hab.right_mem]
    exact he₂ (C.property.isClosedSubgraph.closed hinc₂ hvC)
  refine isExactPreTreeDecomp_iff.mpr
    ⟨⟨hroot_bd, ?_, ?_, ?_, fun _ ↦ Subset.rfl, ?_⟩, ?_, fun _ ↦ rfl⟩
  · intro C; obtain ⟨hrc, hγ⟩ := preTdCones_root_comp hT hTD r hT' C
    exact ⟨.compNode C (compRoot hTD r C), hrc, hγ⟩
  · intro ℓ hℓ; obtain ⟨hℓ_ne, hℓ_ch⟩ := isNonRootLeaf_iff.mp hℓ
    dsimp only [γ']; rw [preTdCones_child (hT'.isChild_treeParent hℓ_ne)]
    cases ℓ with
    | root => exact (hℓ_ne rfl).elim
    | compNode C t =>
      rw [hT'.sector_eq_insert_biUnion_children .root _, hℓ_ch, biUnion_empty, insert_empty_eq]
      have hemp : {e : Sym2 V | ∃ he, PreTdNode.edgeLeaf ⟨e, he⟩ ∈ ({PreTdNode.compNode C t} :
          Set (PreTdNode G X))} = ∅ := by ext; simp
      rw [hemp]; exact ⟨by simp, finite_empty⟩
    | edgeLeaf e₀ =>
      rw [edgeLeaf_cones_singleton hT hTD r hT' e₀]; exact ⟨by simp, finite_singleton _⟩
  · intro u; dsimp only [γ']
    by_cases hleaf : IsNonRootLeaf hT' .root u
    · rw [isNodeConePartition_of_isNonRootLeaf hleaf,
        preTdCones_parent (hT'.isChild_treeParent (isNonRootLeaf_iff.mp hleaf).1)]
      exact sdiff_subset
    · rw [isNodeConePartition_of_not_isNonRootLeaf hleaf]
      refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_, ?_⟩
      · rcases (hT'.adj_iff_isChild_or_isChild (o := .root)).mp hw with huw | hwu
        · rw [preTdCones_child huw]; rintro e ⟨he, _⟩; exact he
        · rw [preTdCones_parent hwu]; exact sdiff_subset
      · change Disjoint (preTdCones hTD r hT' u w₁) (preTdCones hTD r hT' u w₂)
        rcases (hT'.adj_iff_isChild_or_isChild (o := .root)).mp hw₁ with huw₁ | hwu₁ <;>
          rcases (hT'.adj_iff_isChild_or_isChild (o := .root)).mp hw₂ with huw₂ | hwu₂
        · rw [preTdCones_child huw₁, preTdCones_child huw₂, Set.disjoint_left]
          rintro e ⟨_, h1⟩ ⟨_, h2⟩
          exact Set.disjoint_left.mp (hT'.disjoint_sector_of_isChild_ne huw₁ huw₂ hne) h1 h2
        · rw [preTdCones_child huw₁, preTdCones_parent hwu₂, Set.disjoint_left]
          rintro e ⟨_, h1⟩ ⟨_, hnot⟩; exact hnot ⟨_, hT'.isAncestor_trans huw₁.isAncestor h1⟩
        · rw [preTdCones_parent hwu₁, preTdCones_child huw₂, Set.disjoint_left]
          rintro e ⟨_, hnot⟩ ⟨_, h2⟩; exact hnot ⟨_, hT'.isAncestor_trans huw₂.isAncestor h2⟩
        · exact (hne ((hT'.isAncestor_treeParent_of_isChild hwu₁).symm.trans
            (hT'.isAncestor_treeParent_of_isChild hwu₂))).elim
      · have hnotLeaf : ∀ e, u ≠ .edgeLeaf e := fun e h ↦
          hleaf (h ▸ isNonRootLeaf_edgeLeaf hT hTD r hT' e)
        have hch_union : (⋃ c ∈ hT'.children .root u, preTdCones hTD r hT' u c) =
            {e : Sym2 V | ∃ he : e ∈ E(loopClosure G),
              PreTdNode.edgeLeaf ⟨e, he⟩ ∈ hT'.sector .root u} := by
          ext e; simp only [mem_iUnion, IsTree.mem_children_iff, mem_ofPred_eq, exists_prop]
          refine ⟨fun ⟨c, huc, he⟩ ↦ ?_, fun ⟨heG, hsec⟩ ↦ ?_⟩
          · rw [preTdCones_child huc] at he; exact ⟨he.1, hT'.isAncestor_trans huc.isAncestor he.2⟩
          · obtain ⟨c, ⟨huc, hcs⟩, _⟩ := hT'.mem_sector_ne_iff_existsUnique_child.mp
              ⟨hsec, fun h ↦ hnotLeaf ⟨e, heG⟩ h.symm⟩
            exact ⟨c, huc, by rw [preTdCones_child huc]; exact ⟨heG, hcs⟩⟩
        by_cases hur : u = .root
        · subst hur; rw [neighborSet_root_eq_children hT' .root, hch_union]
          ext e; simp [IsTree.sector_root]
        · rw [neighborSet_eq_insert_treeParent hT' hur, biUnion_insert,
            preTdCones_parent (hT'.isChild_treeParent hur), hch_union]
          ext e; simp only [mem_union, mem_sdiff, mem_ofPred_eq]
          exact ⟨fun h ↦ h.elim And.left fun ⟨he, _⟩ ↦ he, fun he ↦ Classical.byCases
            (fun (h : ∃ he', PreTdNode.edgeLeaf ⟨e, he'⟩ ∈ hT'.sector .root u) ↦ Or.inr h)
            (fun h ↦ Or.inl ⟨he, h⟩)⟩
  · intro s t hadj; dsimp only [γ']
    rcases (hT'.adj_iff_isChild_or_isChild (o := .root)).mp hadj with hst | hts
    · rw [preTdCones_child hst, preTdCones_parent hst]; exact disjoint_sdiff_self_right
    · rw [preTdCones_parent hts, preTdCones_child hts]; exact disjoint_sdiff_self_left
  · intro s t hadj; rw [isExactEdge_iff]; dsimp only [γ']
    rcases (hT'.adj_iff_isChild_or_isChild (o := .root)).mp hadj with hst | hts
    · rw [preTdCones_child hst, preTdCones_parent hst]
      exact Set.union_sdiff_cancel (fun e h ↦ h.1)
    · rw [preTdCones_parent hts, preTdCones_child hts]
      exact Set.sdiff_union_of_subset (fun e h ↦ h.1)

private lemma bag_compNode_subset {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} (hT : T.IsTree) {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (r : I) (C : (loopClosure G).ConnectedComponent)
    (t : {t : I | (V(C.val) ∩ X t).Nonempty}) :
    nodePartBoundary (loopClosure G) (isTree_preTdGraph hT hTD r) .root
      (preTdCones hTD r (isTree_preTdGraph hT hTD r)) (.compNode C t) ⊆ X t.val := by
  classical
  let hT' := isTree_preTdGraph hT hTD r; intro v hv
  obtain ⟨w, hadj, hvw⟩ := mem_nodePartBoundary_iff.mp hv
  obtain ⟨e₁, he₁, e₂, he₂, hinc₁, hinc₂⟩ := mem_edgeBoundary_iff.mp hvw
  let f₁ : {e : Sym2 V // e ∈ E(loopClosure G)} := ⟨e₁, hinc₁.edge_mem⟩
  let f₂ : {e : Sym2 V // e ∈ E(loopClosure G)} := ⟨e₂, hinc₂.edge_mem⟩
  have hf_ne : f₁ ≠ f₂ := fun h ↦ by
    have heq : e₁ = e₂ := congrArg Subtype.val h; exact he₂ (heq ▸ he₁)
  have hcomp_eq : edgeComp G f₁ = edgeComp G f₂ := by
    let Cv := (loopClosure G).connectedComponentOf v (by simp)
    have hm₁ := Cv.property.isClosedSubgraph.closed hinc₁
      (Graph.mem_vertexSet_connectedComponentOf_self (by simp))
    have hm₂ := Cv.property.isClosedSubgraph.closed hinc₂
      (Graph.mem_vertexSet_connectedComponentOf_self (by simp))
    exact (edgeComp_eq_iff_mem_edgeSet.mpr hm₁).trans (edgeComp_eq_iff_mem_edgeSet.mpr hm₂).symm
  let C₀ := edgeComp G f₁; let a₁ := edgeAttach hTD f₁
  let a₂ : {s : I | (V(C₀.val) ∩ X s).Nonempty} :=
    ⟨(edgeAttach hTD f₂).val, by dsimp only [C₀]; rw [hcomp_eq]; exact (edgeAttach hTD f₂).property⟩
  let pC := liftCompWalk hTD r C₀ (hT.uniquePath a₁.val a₂.val)
      (comp_path_mem_fiber hT hTD C₀ a₁ a₂)
  let w_leaf : (preTdGraph hTD r).Walk (.edgeLeaf f₁) (.edgeLeaf f₂) :=
    .cons (adj_compNode_edgeLeaf hTD r f₁).symm
      (pC.concat (show (preTdGraph hTD r).Adj (.compNode C₀ a₂) (.edgeLeaf f₂) from
        ⟨hcomp_eq, rfl⟩))
  have hw_path : w_leaf.IsPath := by
    refine Walk.IsPath.mk' ?_; dsimp only [w_leaf]
    rw [Walk.support_cons, List.nodup_cons, Walk.support_concat, List.nodup_append,
      List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨?_, fun h ↦ hf_ne (PreTdNode.edgeLeaf.inj h)⟩,
      (liftCompWalk_isPath hTD r C₀ (hT.uniquePath_isPath _ _) _).support_nodup,
      List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
    · rw [liftCompWalk_mem_support]; rintro ⟨s, hs, _⟩; cases hs
    · rw [List.mem_singleton.mp hb] at hab; subst hab
      rw [liftCompWalk_mem_support] at ha; rcases ha with ⟨s, hs, _⟩; cases hs
  have hmem_leaf_path : PreTdNode.compNode C t ∈ w_leaf.support := by
    rw [hT'.uniquePath_eq_of_isPath hw_path]
    rcases (hT'.adj_iff_isChild_or_isChild (o := .root)).mp hadj with hcw | hwc
    · have hpar : hT'.treeParent .root w = .compNode C t :=
        hT'.isAncestor_treeParent_of_isChild hcw
      rw [preTdCones_child hcw] at he₁ he₂
      exact hpar ▸ (treeParent_mem_support_of_mem_sector_notMem hT' hcw.ne_root
        (hT'.uniquePath (.edgeLeaf f₁) (.edgeLeaf f₂)) he₁.2
        (fun h ↦ he₂ ⟨hinc₂.edge_mem, h⟩)).2
    · rw [preTdCones_parent hwc] at he₁ he₂
      have hw₁ : PreTdNode.edgeLeaf f₁ ∉ hT'.sector .root (.compNode C t) :=
        fun h ↦ he₁.2 ⟨hinc₁.edge_mem, h⟩
      have hw₂ : PreTdNode.edgeLeaf f₂ ∈ hT'.sector .root (.compNode C t) := by
        by_contra hnot; exact he₂ ⟨hinc₂.edge_mem, fun ⟨_, h⟩ ↦ hnot h⟩
      rw [← hT'.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]
      exact (treeParent_mem_support_of_mem_sector_notMem hT' hwc.ne_root
        (hT'.uniquePath (.edgeLeaf f₂) (.edgeLeaf f₁)) hw₂ hw₁).1
  dsimp only [w_leaf] at hmem_leaf_path
  rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
    List.mem_singleton, liftCompWalk_mem_support] at hmem_leaf_path
  rcases hmem_leaf_path with h | (⟨s, hs, hs_q⟩ | h) <;> try (cases h)
  have hts : t.val = s.val := congrArg (fun | PreTdNode.compNode _ x => x.val | _ => r) hs
  exact hts ▸ (hT.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber v))
    (mem_bag_edgeAttach_of_inc hTD f₁ hinc₁) (mem_bag_edgeAttach_of_inc hTD f₂ hinc₂)
    (hT.uniquePath_isPath a₁.val a₂.val) hs_q

private lemma bag_edgeLeaf_subset {V I : Type*} [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} (hT : T.IsTree) {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (r : I) (e : {e : Sym2 V // e ∈ E(loopClosure G)}) :
    nodePartBoundary (loopClosure G) (isTree_preTdGraph hT hTD r) .root
      (preTdCones hTD r (isTree_preTdGraph hT hTD r)) (.edgeLeaf e) ⊆
      X (edgeAttach hTD e).val := by
  let hT' := isTree_preTdGraph hT hTD r; intro v hv
  have hleaf := isNonRootLeaf_edgeLeaf hT hTD r hT' e
  rw [nodePartBoundary_of_isNonRootLeaf hleaf,
    preTdCones_parent (hT'.isChild_treeParent (isNonRootLeaf_iff.mp hleaf).1),
    edgeLeaf_cones_singleton hT hTD r hT' e, edgeBoundary_sdiff_self] at hv
  obtain ⟨_, rfl, _, _, hinc, _⟩ := mem_edgeBoundary_iff.mp hv
  exact mem_bag_edgeAttach_of_inc hTD e hinc

/-- Every `(k, q)`-bounded-depth tree decomposition of `G` yields an exact pre-tree decomposition
of `loopClosure G` on `Fin n` with bag sizes at most `k` (width at most `k - 1`) and depth at
most `q`. -/
theorem exists_isExactPreTreeDecomp_of_isTreeDecompositionOfDepthLe {V I : Type*} [Finite V]
    [Finite I] {G : SimpleGraph V} {T : SimpleGraph I} {hT : T.IsTree} {r : I} {X : I → Set V}
    {k q : ℕ} (hTD : G.IsTreeDecompositionOfDepthLe hT r X k q) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (hT' : T'.IsTree) (r' : Fin n)
      (β' : Fin n → Set V) (γ' : Fin n → Fin n → Set (Sym2 V)),
      IsExactPreTreeDecomp (loopClosure G) hT' r' β' γ' ∧
        HasPreTdWidthLe β' k ∧ HasPreTdDepthLe hT' r' β' q := by
  classical
  let hT' := isTree_preTdGraph hT hTD.isTreeDecomposition r
  let γ' := preTdCones hTD.isTreeDecomposition r hT'
  let β' := nodePartBoundary (loopClosure G) hT' .root γ'
  have hEx := isExactPreTreeDecomp_preTdGraph hT hTD.isTreeDecomposition r
  have hroot : β' .root = ∅ := hEx.isPreTreeDecomp.bag_root
  have hw : HasPreTdWidthLe β' k := hasPreTdWidthLe_iff.mpr fun u ↦ by
    cases u with
    | root => rw [hroot]; exact ⟨finite_empty, by simp⟩
    | compNode C t =>
      have hsub := bag_compNode_subset hT hTD.isTreeDecomposition r C t
      exact ⟨(hTD.finite_bag t.val).subset hsub,
        (ncard_le_ncard hsub (hTD.finite_bag t.val)).trans (hTD.ncard_bag_le t.val)⟩
    | edgeLeaf e =>
      have hsub := bag_edgeLeaf_subset hT hTD.isTreeDecomposition r e
      exact ⟨(hTD.finite_bag _).subset hsub,
        (ncard_le_ncard hsub (hTD.finite_bag _)).trans (hTD.ncard_bag_le _)⟩
  have hd : HasPreTdDepthLe hT' .root β' q := by
    rw [hasPreTdDepthLe_iff]; intro u; rw [hEx.preTdNodeDepth_eq_ncard_iUnion u]
    have hanc_sub : ∀ (C : (loopClosure G).ConnectedComponent)
        (t : {t : I | (V(C.val) ∩ X t).Nonempty}),
        (⋃ s' ∈ {s' | hT'.IsAncestor .root s' (.compNode C t)}, β' s') ⊆
          ⋃ s ∈ {s : I | hT.IsAncestor r s t.val}, X s := by
      intro C t; refine iUnion₂_subset fun s' hs' ↦ ?_
      rw [mem_ofPred_eq, IsTree.isAncestor_def,
        preTdGraph_uniquePath_compNode hT hTD.isTreeDecomposition r hT', Walk.support_cons,
        List.mem_cons] at hs'
      rcases hs' with rfl | hs'
      · rw [hroot]; exact empty_subset _
      · rw [liftCompWalk_mem_support] at hs'; rcases hs' with ⟨s, rfl, hs_mem⟩
        have hst : hT.IsAncestor r s.val t.val := by
          rw [IsTree.isAncestor_def, ← hT.uniquePath_append_of_mem_support
            (compRoot_isAncestor hT hTD.isTreeDecomposition r C t)]
          exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hs_mem)
        exact (bag_compNode_subset hT hTD.isTreeDecomposition r C s).trans
          (subset_biUnion_of_mem hst)
    cases u with
    | root =>
      have hU : (⋃ s' ∈ {s' | hT'.IsAncestor .root s' .root}, β' s') = ∅ := by
        ext v; simp only [mem_iUnion, mem_ofPred_eq, hT'.isAncestor_root_iff, exists_prop,
          exists_eq_left, hroot, mem_empty_iff_false]
      rw [hU, ncard_empty]; exact Nat.zero_le q
    | compNode C t =>
      exact (ncard_le_ncard (hanc_sub C t) (hTD.finite_pathUnion t.val)).trans
          (hTD.ncard_path_le t.val)
    | edgeLeaf e =>
      let t := edgeAttach hTD.isTreeDecomposition e
      have hsub : (⋃ s' ∈ {s' | hT'.IsAncestor .root s' (.edgeLeaf e)}, β' s') ⊆
          ⋃ s ∈ {s : I | hT.IsAncestor r s t.val}, X s := by
        refine iUnion₂_subset fun s' hs' ↦ ?_
        rw [mem_ofPred_eq, IsTree.isAncestor_def,
          preTdGraph_uniquePath_edgeLeaf hT hTD.isTreeDecomposition r hT' e,
          Walk.support_concat, List.mem_append, List.mem_singleton] at hs'
        rcases hs' with hs' | rfl
        · exact (subset_biUnion_of_mem hs').trans (hanc_sub (edgeComp G e) t)
        · exact (bag_edgeLeaf_subset hT hTD.isTreeDecomposition r e).trans
            (subset_biUnion_of_mem (hT.isAncestor_refl r t.val))
      exact (ncard_le_ncard hsub (hTD.finite_pathUnion t.val)).trans (hTD.ncard_path_le t.val)
  let _ : Fintype (PreTdNode G X) := Fintype.ofFinite _
  let e : Fin (Fintype.card (PreTdNode G X)) ≃ PreTdNode G X := (Fintype.equivFin _).symm
  let iso : (preTdGraph hTD.isTreeDecomposition r).comap e ≃g
      preTdGraph hTD.isTreeDecomposition r := { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact ⟨Fintype.card (PreTdNode G X), _, iso.isTree_iff.mpr hT', e.symm .root, β' ∘ e,
    fun s₁ s₂ ↦ γ' (e s₁) (e s₂), hEx.comap_treeIso iso, hw.comap e, hd.comap_treeIso iso⟩

/-- For `k, q ≥ 1` on finite simple graphs, `G.HasBoundedDepthTreewidth k q` holds if and only if
`loopClosure G` admits an exact pre-tree decomposition on `Fin n` with bag sizes at most `k`
(width at most `k - 1`) and depth at most `q`. -/
theorem hasBoundedDepthTreewidth_iff_exists_isExactPreTreeDecomp {V : Type*} [Finite V]
    {G : SimpleGraph V} {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    G.HasBoundedDepthTreewidth k q ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n)
        (β_bag : Fin n → Set V) (γ : Fin n → Fin n → Set (Sym2 V)),
        IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ ∧
          HasPreTdWidthLe β_bag k ∧ HasPreTdDepthLe hT r β_bag q :=
  ⟨fun h ↦ let ⟨_, _, _, _, _, hTD⟩ := hasBoundedDepthTreewidth_iff.mp h
      exists_isExactPreTreeDecomp_of_isTreeDecompositionOfDepthLe hTD,
   fun ⟨n, T, hT, r, β_bag, γ, hEx, hw, hd⟩ ↦ hasBoundedDepthTreewidth_iff.mpr
     ⟨n, T, hT, r, adjustedBags hT r β_bag γ,
       isTreeDecompositionOfDepthLe_of_isExactPreTreeDecomp hk hq hEx hw hd⟩⟩

end SimpleGraph.PlacementCopRobber
