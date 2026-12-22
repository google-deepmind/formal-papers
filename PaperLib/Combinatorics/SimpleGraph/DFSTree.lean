module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Depth-First Search Trees on Finite Simple Graphs

This module develops operational Depth-First Search (DFS) traces and DFS spanning trees on simple
graphs `G : SimpleGraph V`, building on `PaperLib.Combinatorics.SimpleGraph.RootedTree`:

1. **Operational DFS traces and DFS trees (`SimpleGraph.DFSTrace`, `SimpleGraph.IsDFSTreeAt`,
   `SimpleGraph.IsDFSTree`)**: inductive step-by-step stack-based Depth-First Search starting at a
   root `r` with `visited = {r}`, `stack = [r]`, and `edges = ⊥`, advancing by discovering an
   unvisited `G`-neighbor of the stack top (adding the tree edge and pushing the new vertex) or
   backtracking when all `G`-neighbors of the stack top are already visited. A subgraph `D` is a
   DFS tree of `G` rooted at `r` (`G.IsDFSTreeAt D r`) if `D ≤ G`, `D.IsTree`, and a complete
   `DFSTrace G r` reaches `(Set.univ, [], D)`. Basic API includes `IsDFSTreeAt.le`,
   `IsDFSTreeAt.isTree`, `IsDFSTree.le`, `IsDFSTree.isTree`, and isomorphism transport
   (`Iso.isDFSTreeAt_iff`, `Iso.isDFSTree_iff`).
2. **No-cross-edges characterization (`SimpleGraph.isDFSTreeAt_iff_no_cross_edges`)**: on any
   finite vertex type `V`, `G.IsDFSTreeAt D r` holds if and only if `D` is a spanning tree of `G`
   (`D.IsTree ∧ D ≤ G`) with no cross edges relative to `r`, i.e., every `G`-edge joins an
   ancestor and a descendant in `(D, r)`.
3. **Existence of DFS trees (`SimpleGraph.Connected.exists_isDFSTreeAt`,
   `SimpleGraph.Connected.exists_isDFSTree`)**: every connected finite simple graph admits a DFS
   spanning tree rooted at any chosen vertex `r`.
4. **Structural corollaries (`SimpleGraph.IsDFSTreeAt.not_adj_of_dist_eq`,
   `SimpleGraph.IsDFSTreeAt.dist_lt_of_adj_of_isAncestor`,
   `SimpleGraph.IsDFSTreeAt.dist_eq_sub_of_isAncestor`,
   `SimpleGraph.IsDFSTreeAt.induce`)**: vertices at equal depth in a DFS tree form an independent
   set in `G`; along a `G`-edge between an ancestor `u` and descendant `v`,
   `D.dist r u < D.dist r v` and `D.dist u v = D.dist r v - D.dist r u`; and restricting `G` and
   `D` to a connected `D`-subtree `S` rooted at a common `D`-ancestor `x ∈ S` yields a DFS tree
   `D.induce S` of `G.induce S` rooted at `⟨x, hx⟩`.
5. **Concrete positive and negative witnesses (`SimpleGraph.isDFSTreeAt_top_pathGraph_three`,
   `SimpleGraph.not_isDFSTreeAt_top_starGraph_three_zero`,
   `SimpleGraph.not_isDFSTree_top_starGraph_four`)**: `pathGraph 3` rooted at `0` is a DFS tree of
   the complete graph `⊤ : SimpleGraph (Fin 3)`; the star `starGraph 0` on `Fin 3` is not a DFS
   tree of `⊤` rooted at its center `0`; and the star `starGraph 0` on `Fin 4` is not a DFS tree
   of `⊤` at any root.

## Main declarations

- `SimpleGraph.DFSTrace`, `SimpleGraph.IsDFSTreeAt`, `SimpleGraph.IsDFSTree`
- `SimpleGraph.isDFSTreeAt_def`, `SimpleGraph.isDFSTree_def`,
  `SimpleGraph.IsDFSTreeAt.le`, `SimpleGraph.IsDFSTreeAt.isTree`,
  `SimpleGraph.IsDFSTreeAt.dfsTrace`, `SimpleGraph.IsDFSTreeAt.isDFSTree`,
  `SimpleGraph.IsDFSTree.le`, `SimpleGraph.IsDFSTree.isTree`,
  `SimpleGraph.isDFSTreeAt_subsingleton`, `SimpleGraph.isDFSTree_subsingleton`,
  `SimpleGraph.Iso.isDFSTreeAt_iff`, `SimpleGraph.Iso.isDFSTree_iff`
- `SimpleGraph.isDFSTreeAt_iff_no_cross_edges`
- `SimpleGraph.Connected.exists_isDFSTreeAt`, `SimpleGraph.Connected.exists_isDFSTree`
- `SimpleGraph.IsTree.isDFSTreeAt_self`, `SimpleGraph.IsTree.isDFSTree_self`,
  `SimpleGraph.IsDFSTreeAt.not_adj_of_dist_eq`,
  `SimpleGraph.IsDFSTreeAt.dist_lt_of_adj_of_isAncestor`,
  `SimpleGraph.IsDFSTreeAt.dist_eq_sub_of_isAncestor`,
  `SimpleGraph.IsDFSTreeAt.induce`
- `SimpleGraph.isDFSTreeAt_top_pathGraph_three`,
  `SimpleGraph.not_isDFSTreeAt_top_starGraph_three_zero`,
  `SimpleGraph.not_isDFSTree_top_starGraph_four`

## References

* Gregory Gutin, Anders Yeo, *Lower Bounds for Maximum Weighted Cut*, arXiv:2104.05536 (2021)
  (source licensed under CC BY 4.0).
-/

namespace SimpleGraph

/-! ### Operational DFS Traces and Basic API -/

section DFSDefs

variable {V W : Type*}

/-- Step-by-step stack-based Depth-First Search execution relation on a simple graph `G` starting
at root `r`. A state `(visited, stack, D)` consists of the set of discovered vertices `visited`,
the active recursion stack `stack` (with current vertex at its head), and the forest `D` of
discovered tree edges:
- `init`: starts at `({r}, [r], ⊥)`.
- `discover`: from `(visited, u :: rest, D)`, if `G.Adj u v` and `v ∉ visited`, inserts `v` into
  `visited`, pushes `v` onto the stack, and adds the tree edge `SimpleGraph.edge u v` to `D`.
- `backtrack`: from `(visited, u :: rest, D)`, if every `G`-neighbor of `u` is already in
  `visited`, pops `u` from the stack. -/
public inductive DFSTrace (G : SimpleGraph V) (r : V) : Set V → List V → SimpleGraph V → Prop
  | init : DFSTrace G r {r} [r] ⊥
  | discover {visited : Set V} {u : V} {rest : List V} {D : SimpleGraph V} {v : V} :
      DFSTrace G r visited (u :: rest) D →
      G.Adj u v →
      v ∉ visited →
      DFSTrace G r (insert v visited) (v :: u :: rest) (D ⊔ edge u v)
  | backtrack {visited : Set V} {u : V} {rest : List V} {D : SimpleGraph V} :
      DFSTrace G r visited (u :: rest) D →
      (∀ v : V, G.Adj u v → v ∈ visited) →
      DFSTrace G r visited rest D

/-- A simple graph `D` is a Depth-First Search (DFS) spanning tree of `G` rooted at `r` if `D` is
a spanning tree of `G` (`D ≤ G` and `D.IsTree`) produced by a complete `DFSTrace G r` that visits
every vertex and empties the DFS stack. -/
@[expose] public def IsDFSTreeAt (G D : SimpleGraph V) (r : V) : Prop :=
  D ≤ G ∧ D.IsTree ∧ DFSTrace G r Set.univ [] D

/-- A simple graph `D` is a Depth-First Search (DFS) spanning tree of `G` if it is a DFS tree of
`G` rooted at some vertex `r`. -/
@[expose] public def IsDFSTree (G D : SimpleGraph V) : Prop :=
  ∃ r : V, G.IsDFSTreeAt D r

public theorem isDFSTreeAt_def (G D : SimpleGraph V) (r : V) :
    G.IsDFSTreeAt D r ↔ D ≤ G ∧ D.IsTree ∧ DFSTrace G r Set.univ [] D := Iff.rfl

public theorem isDFSTree_def (G D : SimpleGraph V) :
    G.IsDFSTree D ↔ ∃ r : V, G.IsDFSTreeAt D r := Iff.rfl

/-- A DFS tree of `G` rooted at `r` is a spanning subgraph of `G`. -/
public theorem IsDFSTreeAt.le {G D : SimpleGraph V} {r : V} (h : G.IsDFSTreeAt D r) : D ≤ G := h.1

/-- A DFS tree of `G` rooted at `r` is a tree. -/
public theorem IsDFSTreeAt.isTree {G D : SimpleGraph V} {r : V} (h : G.IsDFSTreeAt D r) :
    D.IsTree :=
  h.2.1

/-- A DFS tree of `G` rooted at `r` is realized by a complete `DFSTrace`. -/
public theorem IsDFSTreeAt.dfsTrace {G D : SimpleGraph V} {r : V} (h : G.IsDFSTreeAt D r) :
    DFSTrace G r Set.univ [] D := h.2.2

/-- Any DFS tree of `G` is a spanning subgraph of `G`. -/
public theorem IsDFSTree.le {G D : SimpleGraph V} (h : G.IsDFSTree D) : D ≤ G :=
  let ⟨_, hr⟩ := h; hr.le

/-- Any DFS tree of `G` is a tree. -/
public theorem IsDFSTree.isTree {G D : SimpleGraph V} (h : G.IsDFSTree D) : D.IsTree :=
  let ⟨_, hr⟩ := h; hr.isTree

/-- Any DFS tree rooted at `r` is in particular a DFS tree. -/
public theorem IsDFSTreeAt.isDFSTree {G D : SimpleGraph V} {r : V} (h : G.IsDFSTreeAt D r) :
    G.IsDFSTree D := ⟨r, h⟩

@[simp]
public theorem isDFSTreeAt_subsingleton [Subsingleton V] (G D : SimpleGraph V) (r : V) :
    G.IsDFSTreeAt D r := by
  have _ : Nonempty V := ⟨r⟩
  have heq : ∀ H : SimpleGraph V, H = ⊥ := fun H ↦ by
    ext x y
    exact ⟨fun hadj ↦ False.elim (hadj.ne (Subsingleton.elim x y)), fun h ↦ False.elim h⟩
  rw [heq G, heq D]
  refine ⟨le_rfl, IsTree.of_subsingleton, ?_⟩
  have h1 : ({r} : Set V) = Set.univ := Set.eq_univ_of_forall fun v ↦ Subsingleton.elim v r
  rw [← h1]
  exact DFSTrace.backtrack DFSTrace.init fun _ h ↦ False.elim h

@[simp]
public theorem isDFSTree_subsingleton [Subsingleton V] [Nonempty V] (G D : SimpleGraph V) :
    G.IsDFSTree D :=
  let ⟨r⟩ := ‹Nonempty V›
  ⟨r, isDFSTreeAt_subsingleton G D r⟩

private lemma map_edge_eq {f : V ≃ W} (u v : V) :
    (edge u v).map f.toEmbedding = edge (f u) (f v) := by
  ext x y
  simp only [map_adj, edge_adj, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, b, ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩, rfl, rfl⟩
    · exact ⟨Or.inl ⟨rfl, rfl⟩, f.injective.ne hne⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, f.injective.ne hne⟩
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩
    · exact ⟨u, v, ⟨Or.inl ⟨rfl, rfl⟩, fun h ↦ hne (congrArg f h)⟩, rfl, rfl⟩
    · exact ⟨v, u, ⟨Or.inr ⟨rfl, rfl⟩, fun h ↦ hne (congrArg f h)⟩, rfl, rfl⟩

private lemma map_sup_eq {f : V ≃ W} (A B : SimpleGraph V) :
    (A ⊔ B).map f.toEmbedding = A.map f.toEmbedding ⊔ B.map f.toEmbedding := by
  ext x y
  simp only [map_adj, sup_adj, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, b, hab | hab, rfl, rfl⟩
    · exact Or.inl ⟨a, b, hab, rfl, rfl⟩
    · exact Or.inr ⟨a, b, hab, rfl, rfl⟩
  · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
    · exact ⟨a, b, Or.inl hab, rfl, rfl⟩
    · exact ⟨a, b, Or.inr hab, rfl, rfl⟩

private lemma map_bot_eq (f : V ≃ W) : (⊥ : SimpleGraph V).map f.toEmbedding = ⊥ := by
  ext x y
  simp only [map_adj, bot_adj, iff_false, not_exists]
  intro _ _ h
  exact h.1

private lemma DFSTrace.map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r : V} {visited : Set V} {stack : List V} {D : SimpleGraph V}
    (ht : DFSTrace G r visited stack D) :
    DFSTrace H (e r) (e '' visited) (stack.map e) (D.map e.toEquiv.toEmbedding) := by
  induction ht with
  | init =>
    have hbot : (⊥ : SimpleGraph V).map e.toEquiv.toEmbedding = ⊥ := map_bot_eq e.toEquiv
    rw [Set.image_singleton, List.map_singleton, hbot]
    exact DFSTrace.init
  | @discover visited u rest D v _ hadj hnv ih =>
    have h1 : e '' insert v visited = insert (e v) (e '' visited) := Set.image_insert_eq
    have h2 : (v :: u :: rest).map e = e v :: e u :: rest.map e := rfl
    have h3 : (D ⊔ edge u v).map e.toEquiv.toEmbedding =
        D.map e.toEquiv.toEmbedding ⊔ edge (e u) (e v) := by
      rw [map_sup_eq, map_edge_eq]; rfl
    rw [h1, h2, h3]
    refine DFSTrace.discover ih (e.map_adj_iff.mpr hadj) ?_
    rintro ⟨w, hw, heq⟩
    exact hnv (e.injective heq ▸ hw)
  | @backtrack visited u rest D _ hall ih =>
    refine DFSTrace.backtrack ih fun w hw ↦ ?_
    refine ⟨e.symm w, hall (e.symm w) ?_, e.apply_symm_apply w⟩
    simpa [e.apply_symm_apply] using e.map_adj_iff.mp (by simpa using hw)

private lemma IsDFSTreeAt.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {D : SimpleGraph V} {r : V} (h : G.IsDFSTreeAt D r) :
    H.IsDFSTreeAt (D.map e.toEquiv.toEmbedding) (e r) := by
  refine ⟨?_, (Iso.map e.toEquiv D).isTree_iff.mp h.isTree, ?_⟩
  · intro x y hxy
    rcases (map_adj e.toEquiv.toEmbedding D x y).mp hxy with ⟨a, b, hab, rfl, rfl⟩
    exact e.map_adj_iff.mpr (h.le hab)
  · simpa [Set.image_univ, Equiv.range_eq_univ] using h.dfsTrace.map e

/-- Transport of `IsDFSTreeAt` along a graph isomorphism `e : G ≃g H`: `D` is a DFS tree of `G`
rooted at `r` iff `D.map e.toEquiv.toEmbedding` is a DFS tree of `H` rooted at `e r`. -/
public theorem Iso.isDFSTreeAt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {D : SimpleGraph V} {r : V} :
    G.IsDFSTreeAt D r ↔ H.IsDFSTreeAt (D.map e.toEquiv.toEmbedding) (e r) := by
  constructor
  · exact fun h ↦ h.map_iso e
  · intro h
    have h' := h.map_iso e.symm
    have hD : (D.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = D := by
      ext x y
      simp only [map_adj, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, b, ⟨c, d, hcd, rfl, rfl⟩, rfl, rfl⟩
        simpa using hcd
      · intro hxy
        exact ⟨e x, e y, ⟨x, y, hxy, rfl, rfl⟩, e.symm_apply_apply x, e.symm_apply_apply y⟩
    simpa [hD] using h'

/-- Transport of `IsDFSTree` along a graph isomorphism `e : G ≃g H`. -/
public theorem Iso.isDFSTree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {D : SimpleGraph V} :
    G.IsDFSTree D ↔ H.IsDFSTree (D.map e.toEquiv.toEmbedding) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨e r, e.isDFSTreeAt_iff.mp hr⟩
  · rintro ⟨w, hw⟩
    exact ⟨e.symm w, e.isDFSTreeAt_iff.mpr (by simpa using hw)⟩

end DFSDefs

/-! ### Stack-Ancestor Invariant and No-Cross-Edges Characterization -/

section Characterization

variable {V : Type*}

private structure TraceInv (G : SimpleGraph V) (r : V)
    (visited : Set V) (stack : List V) (D : SimpleGraph V) : Prop where
  root_mem : r ∈ visited
  le_graph : D ≤ G
  acyclic : D.IsAcyclic
  reach_visited : ∀ u ∈ visited, D.Reachable r u
  edges_in_visited : ∀ u v, D.Adj u v → u ∈ visited ∧ v ∈ visited
  stack_sub : ∀ u ∈ stack, u ∈ visited
  stack_nodup : stack.Nodup
  stack_chain : stack.IsChain (fun x y ↦ D.Adj y x)
  stack_last : ∀ h : stack ≠ [], stack.getLast h = r
  popped_closed : ∀ u ∈ visited, u ∉ stack → ∀ v, G.Adj u v → v ∈ visited
  edge_anc : ∀ u v, G.Adj u v → u ∈ visited → v ∈ visited →
    (∃ p : D.Walk r u, p.IsPath ∧ v ∈ p.support) ∨
    (∃ p : D.Walk r v, p.IsPath ∧ u ∈ p.support)

private lemma walk_from_stack {D : SimpleGraph V} {r : V} :
    ∀ (x : V) (rest : List V),
      (x :: rest).IsChain (fun a b ↦ D.Adj b a) →
      (x :: rest).getLast (List.cons_ne_nil x rest) = r →
      (x :: rest).Nodup →
      ∃ p : D.Walk r x, p.IsPath ∧ p.support = (x :: rest).reverse
  | x, [], _, hlast, _ => by
    simp only [List.getLast_singleton] at hlast
    subst hlast
    exact ⟨.nil, Walk.IsPath.nil, rfl⟩
  | x, y :: rest, hchain, hlast, hnodup => by
    have hchain' : D.Adj y x ∧ (y :: rest).IsChain (fun a b ↦ D.Adj b a) := by
      simpa using hchain
    have hlast' : (y :: rest).getLast (List.cons_ne_nil y rest) = r := by
      simpa using hlast
    have hnodup' : (y :: rest).Nodup := (List.nodup_cons.mp hnodup).2
    have hx_not_mem : x ∉ y :: rest := (List.nodup_cons.mp hnodup).1
    obtain ⟨p, hp, hsupp⟩ := walk_from_stack y rest hchain'.2 hlast' hnodup'
    refine ⟨p.concat hchain'.1, ?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
      refine ⟨hp.support_nodup, List.nodup_singleton x, ?_⟩
      intro a ha b hb hax
      simp only [List.mem_singleton] at hb
      subst hb hax
      rw [hsupp, List.mem_reverse] at ha
      exact hx_not_mem ha
    · rw [Walk.support_concat, hsupp, List.reverse_cons (a := x)]

private lemma reachable_in_visited {D : SimpleGraph V} {visited : Set V}
    (hclosed : ∀ u v, D.Adj u v → u ∈ visited ∧ v ∈ visited)
    {a b : V} (ha : a ∈ visited) (hab : D.Reachable a b) : b ∈ visited := by
  obtain ⟨w⟩ := hab
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hclosed _ _ hadj).2

private lemma traceInv_of_dfsTrace {G : SimpleGraph V} {r : V}
    {visited : Set V} {stack : List V} {D : SimpleGraph V}
    (ht : DFSTrace G r visited stack D) :
    TraceInv G r visited stack D := by
  induction ht with
  | init =>
    refine ⟨Set.mem_singleton r, bot_le, isAcyclic_bot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; rw [Set.mem_singleton_iff.mp hu]
    · intro u v h; exact False.elim h
    · intro u hu; simpa using hu
    · exact List.nodup_singleton r
    · exact List.isChain_singleton r
    · intro _; simp
    · intro u hu hns; exact False.elim (hns (by simpa using hu))
    · intro u v hadj hu hv
      rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv] at hadj
      exact False.elim (G.loopless.irrefl r hadj)
  | @discover visited u rest D v _ hadj hnv ih =>
    have hu_vis : u ∈ visited := ih.stack_sub u (List.mem_cons_self ..)
    have hnot_reach : ¬D.Reachable u v :=
      fun hr ↦ hnv (reachable_in_visited ih.edges_in_visited hu_vis hr)
    have hle_sup : D ≤ D ⊔ edge u v := le_sup_left
    have hadj_sup : (D ⊔ edge u v).Adj u v :=
      Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hadj.ne⟩)
    have hedge_le : edge u v ≤ G := by
      intro a b hab
      rcases ((edge_adj (s := u) (t := v) a b).mp hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    refine ⟨Set.mem_insert_of_mem v ih.root_mem, sup_le ih.le_graph hedge_le, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isAcyclic_sup_fromEdgeSet_iff.mpr ⟨ih.acyclic, fun hr ↦ False.elim (hnot_reach hr)⟩
    · intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · exact (ih.reach_visited u hu_vis).mono hle_sup |>.trans (Adj.reachable hadj_sup)
      · exact (ih.reach_visited w hw').mono hle_sup
    · intro a b hab
      rcases hab with hab | hab
      · obtain ⟨ha, hb⟩ := ih.edges_in_visited a b hab
        exact ⟨Set.mem_insert_of_mem v ha, Set.mem_insert_of_mem v hb⟩
      · rcases ((edge_adj (s := u) (t := v) a b).mp hab).1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨ha ▸ Set.mem_insert_of_mem v hu_vis, hb ▸ Set.mem_insert v visited⟩
        · exact ⟨ha ▸ Set.mem_insert v visited, hb ▸ Set.mem_insert_of_mem v hu_vis⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact Set.mem_insert w visited
      · exact Set.mem_insert_of_mem v (ih.stack_sub w hw')
    · exact List.nodup_cons.mpr ⟨fun hv_mem ↦ hnv (ih.stack_sub v hv_mem), ih.stack_nodup⟩
    · rw [List.isChain_cons_cons]
      exact ⟨hadj_sup, ih.stack_chain.imp fun {a b} hab ↦ Or.inl hab⟩
    · intro _
      simpa using ih.stack_last (List.cons_ne_nil u rest)
    · intro w hw hns z hwz
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · exact False.elim (hns (List.mem_cons_self ..))
      · have hns' : w ∉ u :: rest := fun hm ↦ hns (List.mem_cons_of_mem v hm)
        exact Set.mem_insert_of_mem v (ih.popped_closed w hw' hns' z hwz)
    · intro a b hab ha hb
      have hmap_path : ∀ {x y : V} (p : D.Walk x y), p.IsPath →
          (p.map (Hom.ofLE hle_sup)).IsPath := fun p hp ↦ by
        rw [Walk.isPath_def, Walk.support_map]
        exact hp.support_nodup.map (fun _ _ h ↦ h)
      have hstack_path : ∃ p : (D ⊔ edge u v).Walk r v,
          p.IsPath ∧ p.support = (v :: u :: rest).reverse := by
        have hch : (v :: u :: rest).IsChain (fun x y ↦ (D ⊔ edge u v).Adj y x) := by
          rw [List.isChain_cons_cons]
          exact ⟨hadj_sup, ih.stack_chain.imp fun {x y} hxy ↦ Or.inl hxy⟩
        have hnd : (v :: u :: rest).Nodup :=
          List.nodup_cons.mpr ⟨fun hv_mem ↦ hnv (ih.stack_sub v hv_mem), ih.stack_nodup⟩
        have hlast : (v :: u :: rest).getLast (List.cons_ne_nil v (u :: rest)) = r := by
          simpa using ih.stack_last (List.cons_ne_nil u rest)
        exact walk_from_stack v (u :: rest) hch hlast hnd
      rcases Set.mem_insert_iff.mp ha with ha_eq | ha' <;>
        rcases Set.mem_insert_iff.mp hb with hb_eq | hb'
      · subst ha_eq hb_eq
        exact False.elim (hab.ne rfl)
      · subst ha_eq
        have hb_stack : b ∈ u :: rest := by
          by_contra hnb
          exact hnv (ih.popped_closed b hb' hnb a hab.symm)
        obtain ⟨p, hp, hsupp⟩ := hstack_path
        refine Or.inl ⟨p, hp, ?_⟩
        rw [hsupp, List.mem_reverse]
        exact List.mem_cons_of_mem a hb_stack
      · subst hb_eq
        have ha_stack : a ∈ u :: rest := by
          by_contra hna
          exact hnv (ih.popped_closed a ha' hna b hab)
        obtain ⟨p, hp, hsupp⟩ := hstack_path
        refine Or.inr ⟨p, hp, ?_⟩
        rw [hsupp, List.mem_reverse]
        exact List.mem_cons_of_mem b ha_stack
      · rcases ih.edge_anc a b hab ha' hb' with ⟨p, hp, hmem⟩ | ⟨p, hp, hmem⟩
        · refine Or.inl ⟨p.map (Hom.ofLE hle_sup), hmap_path p hp, ?_⟩
          rw [Walk.support_map]
          exact List.mem_map_of_mem hmem
        · refine Or.inr ⟨p.map (Hom.ofLE hle_sup), hmap_path p hp, ?_⟩
          rw [Walk.support_map]
          exact List.mem_map_of_mem hmem
  | @backtrack visited u rest D _ hall ih =>
    refine ⟨ih.root_mem, ih.le_graph, ih.acyclic, ih.reach_visited, ih.edges_in_visited,
      ?_, ?_, ?_, ?_, ?_, ih.edge_anc⟩
    · intro w hw; exact ih.stack_sub w (List.mem_cons_of_mem u hw)
    · exact (List.nodup_cons.mp ih.stack_nodup).2
    · exact ih.stack_chain.tail
    · intro hne
      have hlast := ih.stack_last (List.cons_ne_nil u rest)
      simpa [List.getLast_cons hne] using hlast
    · intro w hw hns z hwz
      by_cases hwu : w = u
      · subst hwu; exact hall z hwz
      · exact ih.popped_closed w hw (by simp [hwu, hns]) z hwz

private lemma sector_edges_cons_eq {D : SimpleGraph V} {r x c : V} {cs : List V}
    (hD : D.IsTree) (hc : hD.IsChild r x c) (E : SimpleGraph V) :
    (E ⊔ fromEdgeSet {e ∈ D.edgeSet | ∃ c' ∈ cs, e = s(x, c') ∨
        ∃ a b, e = s(a, b) ∧ hD.IsAncestor r c' a ∧ hD.IsAncestor r c' b} ⊔ edge x c) ⊔
      fromEdgeSet {e ∈ D.edgeSet | ∃ a b, e = s(a, b) ∧
        hD.IsAncestor r c a ∧ hD.IsAncestor r c b} =
    E ⊔ fromEdgeSet {e ∈ D.edgeSet | ∃ c' ∈ c :: cs, e = s(x, c') ∨
      ∃ a b, e = s(a, b) ∧ hD.IsAncestor r c' a ∧ hD.IsAncestor r c' b} := by
  ext a b
  simp only [sup_adj, fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet, edge_adj, List.mem_cons]
  constructor
  · rintro (((hE | ⟨⟨hadj, ⟨c', hc', hcase⟩⟩, hne⟩) | ⟨hxc, hne⟩) |
      ⟨⟨hadj, ⟨u, v, huv, hcu, hcv⟩⟩, hne⟩)
    · exact Or.inl hE
    · exact Or.inr ⟨⟨hadj, ⟨c', Or.inr hc', hcase⟩⟩, hne⟩
    · refine Or.inr ⟨⟨?_, ⟨c, Or.inl rfl, Or.inl ?_⟩⟩, hne⟩
      · rcases hxc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc.adj
        · exact hc.adj.symm
      · rcases hxc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    · exact Or.inr ⟨⟨hadj, ⟨c, Or.inl rfl, Or.inr ⟨u, v, huv, hcu, hcv⟩⟩⟩, hne⟩
  · rintro (hE | ⟨⟨hadj, ⟨c', rfl | hc', heq | ⟨u, v, huv, hcu, hcv⟩⟩⟩, hne⟩)
    · exact Or.inl (Or.inl (Or.inl hE))
    · exact Or.inl (Or.inr ⟨Sym2.eq_iff.mp heq, hne⟩)
    · exact Or.inr ⟨⟨hadj, ⟨u, v, huv, hcu, hcv⟩⟩, hne⟩
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hadj, ⟨c', hc', Or.inl heq⟩⟩, hne⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hadj, ⟨c', hc', Or.inr ⟨u, v, huv, hcu, hcv⟩⟩⟩, hne⟩))

private lemma sector_edges_all_children_eq {D : SimpleGraph V} {r x : V} {childList : List V}
    (hD : D.IsTree) (hchild_mem : ∀ c, c ∈ childList ↔ hD.IsChild r x c) (E : SimpleGraph V) :
    E ⊔ fromEdgeSet {e ∈ D.edgeSet | ∃ c ∈ childList, e = s(x, c) ∨
        ∃ a b, e = s(a, b) ∧ hD.IsAncestor r c a ∧ hD.IsAncestor r c b} =
    E ⊔ fromEdgeSet {e ∈ D.edgeSet | ∃ a b, e = s(a, b) ∧
      hD.IsAncestor r x a ∧ hD.IsAncestor r x b} := by
  ext a b
  simp only [sup_adj, fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet, hchild_mem]
  constructor
  · rintro (hE | ⟨⟨hadj, ⟨c, hxc, hcase⟩⟩, hne⟩)
    · exact Or.inl hE
    · rcases hcase with heq | ⟨u, v, huv, hcu, hcv⟩
      · exact Or.inr ⟨⟨hadj, ⟨x, c, heq, hD.isAncestor_refl r x, hxc.isAncestor⟩⟩, hne⟩
      · exact Or.inr ⟨⟨hadj, ⟨u, v, huv, hD.isAncestor_trans hxc.isAncestor hcu,
          hD.isAncestor_trans hxc.isAncestor hcv⟩⟩, hne⟩
  · rintro (hE | ⟨⟨hadj, ⟨u, v, huv, hxu, hxv⟩⟩, hne⟩)
    · exact Or.inl hE
    · refine Or.inr ⟨⟨hadj, ?_⟩, hne⟩
      have hadj_uv : D.Adj u v := by
        rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
      by_cases hux : u = x
      · subst hux
        rcases (hD.adj_iff_isChild_or_isChild (o := r)).mp hadj_uv with hch | hpar
        · exact ⟨v, hch, Or.inl huv⟩
        · exact False.elim (hpar.ne (hD.isAncestor_antisymm hpar.isAncestor hxv))
      · by_cases hvx : v = x
        · subst hvx
          rcases (hD.adj_iff_isChild_or_isChild (o := r)).mp hadj_uv with hch | hpar
          · exact False.elim (hch.ne (hD.isAncestor_antisymm hch.isAncestor hxu))
          · exact ⟨u, hpar, Or.inl (huv.trans Sym2.eq_swap)⟩
        · obtain ⟨cu, ⟨hxcu, hcuu⟩, -⟩ :=
            (hD.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := u)).mp ⟨hxu, hux⟩
          obtain ⟨cv, ⟨hxcv, hcvv⟩, -⟩ :=
            (hD.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := v)).mp ⟨hxv, hvx⟩
          have hce : cu = cv := by
            rcases (hD.adj_iff_isChild_or_isChild (o := r)).mp hadj_uv with hch | hpar
            · have hcu_v : v ∈ hD.sector r cu := hD.isAncestor_trans hcuu hch.isAncestor
              by_contra hne_c
              exact Set.disjoint_left.mp
                (hD.disjoint_sector_of_isChild_ne hxcu hxcv hne_c) hcu_v hcvv
            · have hcv_u : u ∈ hD.sector r cv := hD.isAncestor_trans hcvv hpar.isAncestor
              by_contra hne_c
              exact Set.disjoint_left.mp
                (hD.disjoint_sector_of_isChild_ne hxcu hxcv hne_c) hcuu hcv_u
          subst hce
          exact ⟨cu, hxcu, Or.inr ⟨u, v, huv, hcuu, hcvv⟩⟩

private lemma dfsTrace_subtree [Finite V] {G D : SimpleGraph V} {r : V} (hD : D.IsTree)
    (hDG : D ≤ G) (hnc : ∀ a b, G.Adj a b → hD.IsAncestor r a b ∨ hD.IsAncestor r b a) :
    ∀ (x : V) (visited : Set V) (rest : List V) (E : SimpleGraph V),
      DFSTrace G r visited (x :: rest) E →
      E ≤ D →
      (∀ w, hD.IsAncestor r x w → w ≠ x → w ∉ visited) →
      DFSTrace G r (visited ∪ hD.sector r x) rest
        (E ⊔ fromEdgeSet {e ∈ D.edgeSet | ∃ a b, e = s(a, b) ∧
          hD.IsAncestor r x a ∧ hD.IsAncestor r x b}) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  intro x
  have hmain : ∀ (n : ℕ) (x : V),
      (hD.sector r x).toFinset.card = n →
      ∀ (visited : Set V) (rest : List V) (E : SimpleGraph V),
        DFSTrace G r visited (x :: rest) E →
        E ≤ D →
        (∀ w, hD.IsAncestor r x w → w ≠ x → w ∉ visited) →
        DFSTrace G r (visited ∪ hD.sector r x) rest
          (E ⊔ fromEdgeSet {e ∈ D.edgeSet | ∃ a b, e = s(a, b) ∧
            hD.IsAncestor r x a ∧ hD.IsAncestor r x b}) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hcard visited rest E htr hED hdisj
      have hsub_fin : (hD.children r x).Finite := Set.toFinite _
      let childList : List V := hsub_fin.toFinset.toList
      have hchild_nodup : childList.Nodup := Finset.nodup_toList _
      have hchild_mem : ∀ c, c ∈ childList ↔ hD.IsChild r x c := fun c ↦ by
        simp [childList]
      have hfold : ∀ (L : List V),
          L.Nodup →
          (∀ c ∈ L, hD.IsChild r x c) →
          DFSTrace G r (visited ∪ ⋃ c ∈ L, hD.sector r c) (x :: rest)
            (E ⊔ fromEdgeSet {e ∈ D.edgeSet | ∃ c ∈ L,
              e = s(x, c) ∨ (∃ a b, e = s(a, b) ∧ hD.IsAncestor r c a ∧ hD.IsAncestor r c b)}) := by
        intro L
        induction L with
        | nil =>
          intro _ _
          have h1 : visited ∪ ⋃ c ∈ ([] : List V), hD.sector r c = visited := by simp
          have h2 : E ⊔ fromEdgeSet {e ∈ D.edgeSet | ∃ c ∈ ([] : List V),
              e = s(x, c) ∨ (∃ a b, e = s(a, b) ∧ hD.IsAncestor r c a ∧ hD.IsAncestor r c b)} =
              E := by
            simp [fromEdgeSet_empty]
          rw [h1, h2]
          exact htr
        | cons c cs ihL =>
          intro hnd hcs
          have hnd_cs : cs.Nodup := (List.nodup_cons.mp hnd).2
          have hc_not_cs : c ∉ cs := (List.nodup_cons.mp hnd).1
          have hc_child : hD.IsChild r x c := hcs c (List.mem_cons_self ..)
          have hcs_child : ∀ c' ∈ cs, hD.IsChild r x c' :=
            fun c' hc' ↦ hcs c' (List.mem_cons_of_mem c hc')
          have hprev := ihL hnd_cs hcs_child
          set Vprev := visited ∪ ⋃ c' ∈ cs, hD.sector r c'
          set Eprev := E ⊔ fromEdgeSet {e ∈ D.edgeSet | ∃ c' ∈ cs,
              e = s(x, c') ∨ (∃ a b, e = s(a, b) ∧ hD.IsAncestor r c' a ∧ hD.IsAncestor r c' b)}
          have hEprev_le : Eprev ≤ D := sup_le hED fun a b hab ↦ ((fromEdgeSet_adj ..).mp hab).1.1
          have hc_not_prev : c ∉ Vprev := by
            rintro (hc_vis | hc_u)
            · exact hdisj c hc_child.isAncestor hc_child.ne.symm hc_vis
            · simp only [Set.mem_iUnion] at hc_u
              rcases hc_u with ⟨c', hc'cs, hc_sec⟩
              have hne : c' ≠ c := fun h ↦ hc_not_cs (h ▸ hc'cs)
              have hdisj_sec := hD.disjoint_sector_of_isChild_ne (hcs_child c' hc'cs) hc_child hne
              exact Set.disjoint_left.mp hdisj_sec hc_sec (hD.self_mem_sector r c)
          have hdisc : DFSTrace G r (insert c Vprev) (c :: x :: rest) (Eprev ⊔ edge x c) :=
            DFSTrace.discover hprev (hDG hc_child.adj) hc_not_prev
          have hedge_le : edge x c ≤ D := by
            intro a b hab
            rcases ((edge_adj (s := x) (t := c) a b).mp hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hc_child.adj
            · exact hc_child.adj.symm
          have hcard_lt : (hD.sector r c).toFinset.card < n := by
            rw [← hcard]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro w hw
              rw [Set.mem_toFinset, IsTree.mem_sector_iff] at hw ⊢
              exact hD.isAncestor_trans hc_child.isAncestor hw
            · intro heq
              have hx_in : x ∈ (hD.sector r x).toFinset := by
                rw [Set.mem_toFinset]; exact hD.self_mem_sector r x
              rw [← heq, Set.mem_toFinset] at hx_in
              exact hD.notMem_sector_of_isChild hc_child hx_in
          have hdisj_c : ∀ w, hD.IsAncestor r c w → w ≠ c → w ∉ insert c Vprev := by
            intro w hcw hne hw
            rcases Set.mem_insert_iff.mp hw with rfl | (hw_vis | hw_u)
            · exact hne rfl
            · have hxw : hD.IsAncestor r x w := hD.isAncestor_trans hc_child.isAncestor hcw
              have hwx : w ≠ x := fun h ↦ hD.notMem_sector_of_isChild hc_child (h ▸ hcw)
              exact hdisj w hxw hwx hw_vis
            · simp only [Set.mem_iUnion] at hw_u
              rcases hw_u with ⟨c', hc'cs, hw_sec⟩
              have hcc' : c' ≠ c := fun h ↦ hc_not_cs (h ▸ hc'cs)
              have hdisj_sec := hD.disjoint_sector_of_isChild_ne (hcs_child c' hc'cs) hc_child hcc'
              exact Set.disjoint_left.mp hdisj_sec hw_sec hcw
          have hsub_tr := ih (hD.sector r c).toFinset.card hcard_lt c rfl
            (insert c Vprev) (x :: rest) (Eprev ⊔ edge x c) hdisc (sup_le hEprev_le hedge_le)
            hdisj_c
          have hVeq : insert c Vprev ∪ hD.sector r c =
              visited ∪ ⋃ c' ∈ c :: cs, hD.sector r c' := by
            ext w
            simp only [Vprev, Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion, List.mem_cons]
            constructor
            · rintro ((hw_eq | hw | ⟨c', hc', hw⟩) | hw)
              · exact Or.inr ⟨c, Or.inl rfl, hw_eq ▸ hD.self_mem_sector r c⟩
              · exact Or.inl hw
              · exact Or.inr ⟨c', Or.inr hc', hw⟩
              · exact Or.inr ⟨c, Or.inl rfl, hw⟩
            · rintro (hw | ⟨c', rfl | hc', hw⟩)
              · exact Or.inl (Or.inr (Or.inl hw))
              · exact Or.inr hw
              · exact Or.inl (Or.inr (Or.inr ⟨c', hc', hw⟩))
          rw [← hVeq, ← sector_edges_cons_eq hD hc_child E]
          exact hsub_tr
      have hall_ch := hfold childList hchild_nodup (fun c hc ↦ (hchild_mem c).mp hc)
      have hinv := traceInv_of_dfsTrace htr
      have hx_vis : x ∈ visited := hinv.stack_sub x (List.mem_cons_self ..)
      have hVfin : visited ∪ ⋃ c ∈ childList, hD.sector r c = visited ∪ hD.sector r x := by
        ext w
        simp only [Set.mem_union, Set.mem_iUnion, hchild_mem]
        constructor
        · rintro (hw | ⟨c, hxc, hwc⟩)
          · exact Or.inl hw
          · exact Or.inr (hD.isAncestor_trans hxc.isAncestor hwc)
        · rintro (hw | hxw)
          · exact Or.inl hw
          · by_cases hwx : w = x
            · subst hwx; exact Or.inl hx_vis
            · obtain ⟨c, ⟨hxc, hwc⟩, -⟩ :=
                (hD.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := w)).mp ⟨hxw, hwx⟩
              exact Or.inr ⟨c, hxc, hwc⟩
      rw [hVfin, sector_edges_all_children_eq hD hchild_mem E] at hall_ch
      refine DFSTrace.backtrack hall_ch fun y hxy ↦ ?_
      rcases hnc x y hxy with hxy_anc | hyx_anc
      · exact Or.inr hxy_anc
      · left
        obtain ⟨p, hp, hsupp⟩ := walk_from_stack x rest
          hinv.stack_chain (hinv.stack_last (List.cons_ne_nil x rest)) hinv.stack_nodup
        let pD : D.Walk r x := p.map (Hom.ofLE hED)
        have hpD : pD.IsPath := by
          rw [Walk.isPath_def, Walk.support_map]
          exact hp.support_nodup.map (fun _ _ h ↦ h)
        have hy_mem : y ∈ pD.support := by
          rw [hD.uniquePath_eq_of_isPath hpD]
          exact hyx_anc
        rw [Walk.support_map] at hy_mem
        rcases List.mem_map.mp hy_mem with ⟨z, hz, rfl⟩
        rw [hsupp, List.mem_reverse] at hz
        exact hinv.stack_sub z hz
  exact hmain (hD.sector r x).toFinset.card x rfl

/-- **No-cross-edges characterization of DFS trees**: on a finite vertex type `V`, a subgraph `D`
is a DFS spanning tree of `G` rooted at `r` if and only if `D` is a spanning tree of `G` such that
every edge of `G` joins an ancestor and a descendant in the rooted tree `(D, r)`. -/
public theorem isDFSTreeAt_iff_no_cross_edges [Finite V] {G D : SimpleGraph V} {r : V} :
    G.IsDFSTreeAt D r ↔
      ∃ hD : D.IsTree, D ≤ G ∧ ∀ u v, G.Adj u v → hD.IsAncestor r u v ∨ hD.IsAncestor r v u := by
  constructor
  · intro h
    refine ⟨h.isTree, h.le, fun u v huv ↦ ?_⟩
    have hinv := traceInv_of_dfsTrace h.dfsTrace
    rcases hinv.edge_anc u v huv (Set.mem_univ u) (Set.mem_univ v) with ⟨p, hp, hv⟩ | ⟨p, hp, hu⟩
    · right
      rw [IsTree.isAncestor_def, ← h.isTree.uniquePath_eq_of_isPath hp]
      exact hv
    · left
      rw [IsTree.isAncestor_def, ← h.isTree.uniquePath_eq_of_isPath hp]
      exact hu
  · rintro ⟨hD, hDG, hnc⟩
    refine ⟨hDG, hD, ?_⟩
    have htr := dfsTrace_subtree (G := G) (D := D) (r := r) hD hDG hnc r {r} [] ⊥
      DFSTrace.init bot_le (fun w _ hne hw ↦ hne (Set.mem_singleton_iff.mp hw))
    have hV : ({r} : Set V) ∪ hD.sector r r = Set.univ := by simp [IsTree.sector_root]
    have hE : (⊥ : SimpleGraph V) ⊔ fromEdgeSet {e ∈ D.edgeSet | ∃ a b, e = s(a, b) ∧
        hD.IsAncestor r r a ∧ hD.IsAncestor r r b} = D := by
      ext a b
      simp only [bot_sup_eq, fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet,
        IsTree.isAncestor_root, and_true]
      exact ⟨fun h ↦ h.1.1, fun hab ↦ ⟨⟨hab, ⟨a, b, rfl⟩⟩, hab.ne⟩⟩
    rwa [hV, hE] at htr

end Characterization

/-! ### Existence of DFS Trees on Finite Connected Graphs -/

section Existence

variable {V : Type*}

private lemma exists_dfsTrace_empty_stack [Finite V] (G : SimpleGraph V) (r : V) :
    ∀ (k : ℕ) (visited : Set V) (stack : List V) (D : SimpleGraph V),
      DFSTrace G r visited stack D →
      2 * (Set.univ \ visited).ncard + stack.length ≤ k →
      ∃ visited' D', DFSTrace G r visited' [] D' := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  intro k
  induction k with
  | zero =>
    intro visited stack D htr hle
    have hnil : stack = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨visited, D, htr⟩
  | succ k ih =>
    intro visited stack D htr hle
    cases stack with
    | nil => exact ⟨visited, D, htr⟩
    | cons u rest =>
      by_cases hex : ∃ v : V, G.Adj u v ∧ v ∉ visited
      · obtain ⟨v, huv, hnv⟩ := hex
        have htr' := DFSTrace.discover htr huv hnv
        have hcard_lt : (Set.univ \ insert v visited).ncard < (Set.univ \ visited).ncard := by
          refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩) (Set.toFinite _)
          · exact fun w hw ↦ ⟨hw.1, fun h ↦ hw.2 (Set.mem_insert_of_mem v h)⟩
          · intro heq
            have hv_in : v ∈ Set.univ \ visited := ⟨Set.mem_univ v, hnv⟩
            rw [← heq] at hv_in
            exact hv_in.2 (Set.mem_insert v visited)
        have hle' : 2 * (Set.univ \ insert v visited).ncard + (v :: u :: rest).length ≤ k := by
          simp only [List.length_cons] at hle ⊢
          omega
        exact ih (insert v visited) (v :: u :: rest) (D ⊔ edge u v) htr' hle'
      · push Not at hex
        have htr' := DFSTrace.backtrack htr hex
        have hle' : 2 * (Set.univ \ visited).ncard + rest.length ≤ k := by
          simp only [List.length_cons] at hle
          omega
        exact ih visited rest D htr' hle'

/-- Every connected finite simple graph admits a DFS spanning tree rooted at any chosen vertex
`r`. -/
public theorem Connected.exists_isDFSTreeAt [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (r : V) :
    ∃ D : SimpleGraph V, G.IsDFSTreeAt D r := by
  have _ : Nonempty V := ⟨r⟩
  obtain ⟨visited, D, htr⟩ := exists_dfsTrace_empty_stack G r
    (2 * (Set.univ \ ({r} : Set V)).ncard + 1) {r} [r] ⊥ DFSTrace.init (by simp)
  have hinv := traceInv_of_dfsTrace htr
  have hvis_univ : visited = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    obtain ⟨w⟩ := hG.preconnected r v
    have hstep : ∀ {a b : V} (p : G.Walk a b), a ∈ visited → b ∈ visited := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hinv.popped_closed _ ha (by simp) _ hadj)
    exact hstep w hinv.root_mem
  subst hvis_univ
  refine ⟨D, hinv.le_graph, ⟨⟨fun u v ↦ ?_⟩, hinv.acyclic⟩, htr⟩
  exact (hinv.reach_visited u (Set.mem_univ u)).symm.trans (hinv.reach_visited v (Set.mem_univ v))

/-- Every connected finite simple graph on a nonempty vertex type admits a DFS spanning tree. -/
public theorem Connected.exists_isDFSTree [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ D : SimpleGraph V, G.IsDFSTree D := by
  obtain ⟨r⟩ := ‹Nonempty V›
  obtain ⟨D, hD⟩ := hG.exists_isDFSTreeAt r
  exact ⟨D, r, hD⟩

end Existence

/-! ### Structural Corollaries -/

section StructuralCorollaries

variable {V : Type*}

/-- Every finite tree is a DFS tree of itself rooted at any vertex `r`. -/
theorem IsTree.isDFSTreeAt_self [Finite V] {D : SimpleGraph V} (hD : D.IsTree) (r : V) :
    D.IsDFSTreeAt D r := by
  rw [isDFSTreeAt_iff_no_cross_edges]
  refine ⟨hD, le_rfl, fun u v huv ↦ ?_⟩
  rcases (hD.adj_iff_isChild_or_isChild (o := r)).mp huv with h | h
  · exact Or.inl h.isAncestor
  · exact Or.inr h.isAncestor

/-- Every finite tree on a nonempty vertex type is a DFS tree of itself. -/
theorem IsTree.isDFSTree_self [Finite V] [Nonempty V] {D : SimpleGraph V} (hD : D.IsTree) :
    D.IsDFSTree D :=
  let ⟨r⟩ := ‹Nonempty V›
  ⟨r, hD.isDFSTreeAt_self r⟩

/-- Vertices at equal depth from the root `r` in a DFS spanning tree form an independent set in
`G`. -/
theorem IsDFSTreeAt.not_adj_of_dist_eq [Finite V] {G D : SimpleGraph V} {r : V}
    (h : G.IsDFSTreeAt D r) {u v : V} (hd : D.dist r u = D.dist r v) : ¬G.Adj u v := by
  intro huv
  obtain ⟨hD, -, hnc⟩ := isDFSTreeAt_iff_no_cross_edges.mp h
  rcases hnc u v huv with hanc | hanc
  · have hlt := hD.vertexLength_lt_of_isAncestor_ne hanc huv.ne
    rw [vertexLength_def, vertexLength_def] at hlt
    omega
  · have hlt := hD.vertexLength_lt_of_isAncestor_ne hanc huv.ne.symm
    rw [vertexLength_def, vertexLength_def] at hlt
    omega

/-- Along any `G`-edge joining an ancestor `u` to a descendant `v` in a DFS tree `(D, r)`, the
root distance strictly increases: `D.dist r u < D.dist r v`. -/
theorem IsDFSTreeAt.dist_lt_of_adj_of_isAncestor {G D : SimpleGraph V} {r : V}
    (h : G.IsDFSTreeAt D r) {u v : V} (huv : G.Adj u v)
    (hanc : h.isTree.IsAncestor r u v) : D.dist r u < D.dist r v := by
  have hlt := h.isTree.vertexLength_lt_of_isAncestor_ne hanc huv.ne
  rwa [vertexLength_def, vertexLength_def] at hlt

/-- Along any ancestor-descendant pair `(u, v)` in a DFS tree `(D, r)`, the tree distance equals
the depth difference `D.dist u v = D.dist r v - D.dist r u`. -/
theorem IsDFSTreeAt.dist_eq_sub_of_isAncestor {G D : SimpleGraph V} {r : V}
    (h : G.IsDFSTreeAt D r) {u v : V} (hanc : h.isTree.IsAncestor r u v) :
    D.dist u v = D.dist r v - D.dist r u := by
  have hadd := h.isTree.isAncestor_iff_dist_add_dist_eq.mp hanc
  omega

/-- Restriction of a DFS tree to a connected subtree rooted at a common `D`-ancestor: if `D` is a
DFS tree of `G` rooted at `r`, `S : Set V` contains `x` with `D.induce S` connected, and `x` is a
`D`-ancestor of every vertex of `S` from `r`, then `D.induce S` is a DFS tree of `G.induce S`
rooted at `⟨x, hx⟩`. -/
theorem IsDFSTreeAt.induce [Finite V] {G D : SimpleGraph V} {r : V}
    (h : G.IsDFSTreeAt D r) {S : Set V} {x : V} (hx : x ∈ S)
    (hconn : (D.induce S).Connected)
    (hanc : ∀ w ∈ S, h.isTree.IsAncestor r x w) :
    (G.induce S).IsDFSTreeAt (D.induce S) ⟨x, hx⟩ := by
  obtain ⟨hD, hDG, hnc⟩ := isDFSTreeAt_iff_no_cross_edges.mp h
  have hDS_tree : (D.induce S).IsTree :=
    ⟨hconn, hD.isAcyclic.comap (Embedding.induce S).toHom Subtype.val_injective⟩
  have hDS_le : D.induce S ≤ G.induce S := fun _ _ hab ↦ hDG hab
  let f : D.induce S →g D := ⟨Subtype.val, fun h ↦ h⟩
  have hpath_map : ∀ (a b : S), (hDS_tree.uniquePath a b).map f = hD.uniquePath a.val b.val := by
    intro a b
    refine hD.uniquePath_eq_of_isPath ?_
    rw [Walk.isPath_def, Walk.support_map]
    exact (hDS_tree.uniquePath_isPath a b).support_nodup.map Subtype.val_injective
  have hdist_eq : ∀ (a b : S), (D.induce S).dist a b = D.dist a.val b.val := by
    intro a b
    rw [← hDS_tree.uniquePath_length_eq_dist a b, ← hD.uniquePath_length_eq_dist a.val b.val,
      ← hpath_map a b, Walk.length_map]
  rw [isDFSTreeAt_iff_no_cross_edges]
  refine ⟨hDS_tree, hDS_le, fun u v huv ↦ ?_⟩
  have huvG : G.Adj u.val v.val := huv
  have hru := hD.isAncestor_iff_dist_add_dist_eq.mp (hanc u.val u.property)
  have hrv := hD.isAncestor_iff_dist_add_dist_eq.mp (hanc v.val v.property)
  rcases hnc u.val v.val huvG with huv_anc | hvu_anc
  · left
    rw [hDS_tree.isAncestor_iff_dist_add_dist_eq, hdist_eq, hdist_eq, hdist_eq]
    have hduv := hD.isAncestor_iff_dist_add_dist_eq.mp huv_anc
    change D.dist x u.val + D.dist u.val v.val = D.dist x v.val
    omega
  · right
    rw [hDS_tree.isAncestor_iff_dist_add_dist_eq, hdist_eq, hdist_eq, hdist_eq]
    have hdvu := hD.isAncestor_iff_dist_add_dist_eq.mp hvu_anc
    change D.dist x v.val + D.dist v.val u.val = D.dist x u.val
    omega

end StructuralCorollaries

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the 3-vertex path `pathGraph 3` rooted at `0` is a DFS spanning tree of the
complete graph `⊤ : SimpleGraph (Fin 3)`. -/
theorem isDFSTreeAt_top_pathGraph_three :
    (⊤ : SimpleGraph (Fin 3)).IsDFSTreeAt (pathGraph 3) 0 := by
  rw [isDFSTreeAt_iff_no_cross_edges]
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  refine ⟨hT, le_top, fun u v _ ↦ ?_⟩
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hp2 : hT.uniquePath 0 2 = Walk.cons h01 (Walk.cons h12 .nil) := by
    refine (hT.uniquePath_eq_of_isPath ?_).symm
    rw [Walk.isPath_def]
    simp
  have hanc01 : hT.IsAncestor 0 1 2 := by
    rw [IsTree.isAncestor_def, hp2]
    simp
  fin_cases u <;> fin_cases v
  · exact Or.inl (hT.isAncestor_refl 0 0)
  · exact Or.inl (hT.isAncestor_root 0 1)
  · exact Or.inl (hT.isAncestor_root 0 2)
  · exact Or.inr (hT.isAncestor_root 0 1)
  · exact Or.inl (hT.isAncestor_refl 0 1)
  · exact Or.inl hanc01
  · exact Or.inr (hT.isAncestor_root 0 2)
  · exact Or.inr hanc01
  · exact Or.inl (hT.isAncestor_refl 0 2)

/-- Negative witness: the star `starGraph (0 : Fin 3)` rooted at its center `0` is NOT a DFS tree
of the complete graph `⊤ : SimpleGraph (Fin 3)` (the edge `{1, 2}` is a cross edge between two
leaves at distance `1` from `0`). -/
theorem not_isDFSTreeAt_top_starGraph_three_zero :
    ¬(⊤ : SimpleGraph (Fin 3)).IsDFSTreeAt (starGraph (0 : Fin 3)) 0 := by
  intro h
  have hd1 : (starGraph (0 : Fin 3)).dist 0 1 = 1 :=
    dist_eq_one_iff_adj.mpr (starGraph_center_adj (by decide))
  have hd2 : (starGraph (0 : Fin 3)).dist 0 2 = 1 :=
    dist_eq_one_iff_adj.mpr (starGraph_center_adj (by decide))
  exact h.not_adj_of_dist_eq (hd1.trans hd2.symm) (by decide)

/-- Negative witness: the star `starGraph (0 : Fin 4)` is NOT a DFS tree of the complete graph
`⊤ : SimpleGraph (Fin 4)` at ANY root (every root leaves at least two leaves at equal distance from
the root, producing a cross edge in `⊤`). -/
theorem not_isDFSTree_top_starGraph_four :
    ¬(⊤ : SimpleGraph (Fin 4)).IsDFSTree (starGraph (0 : Fin 4)) := by
  rintro ⟨r, hr⟩
  have h1 : (starGraph (0 : Fin 4)).Adj 0 1 := starGraph_center_adj (by decide)
  have h2 : (starGraph (0 : Fin 4)).Adj 0 2 := starGraph_center_adj (by decide)
  have hdist2 : ∀ (a b : Fin 4), a ≠ 0 → b ≠ 0 → a ≠ b →
      (starGraph (0 : Fin 4)).dist a b = 2 := by
    intro a b ha hb hab
    have hadj_a : (starGraph (0 : Fin 4)).Adj a 0 := starGraph_center_adj' ha.symm
    have hadj_b : (starGraph (0 : Fin 4)).Adj 0 b := starGraph_center_adj hb.symm
    have hle : (starGraph (0 : Fin 4)).dist a b ≤ 2 :=
      dist_le (Walk.cons hadj_a (Walk.cons hadj_b .nil))
    have hne0 : (starGraph (0 : Fin 4)).dist a b ≠ 0 := fun h0 ↦
      hab ((isTree_starGraph (0 : Fin 4)).connected.dist_eq_zero_iff.mp h0)
    have hne1 : (starGraph (0 : Fin 4)).dist a b ≠ 1 := by
      intro h1'
      have hadj := dist_eq_one_iff_adj.mp h1'
      rw [starGraph_adj] at hadj
      rcases hadj.2 with rfl | rfl
      · exact ha rfl
      · exact hb rfl
    omega
  fin_cases r
  · exact hr.not_adj_of_dist_eq (u := 1) (v := 2)
      ((dist_eq_one_iff_adj.mpr h1).trans (dist_eq_one_iff_adj.mpr h2).symm) (by decide)
  · exact hr.not_adj_of_dist_eq (u := 2) (v := 3)
      ((hdist2 1 2 (by decide) (by decide) (by decide)).trans
        (hdist2 1 3 (by decide) (by decide) (by decide)).symm) (by decide)
  · exact hr.not_adj_of_dist_eq (u := 1) (v := 3)
      ((hdist2 2 1 (by decide) (by decide) (by decide)).trans
        (hdist2 2 3 (by decide) (by decide) (by decide)).symm) (by decide)
  · exact hr.not_adj_of_dist_eq (u := 1) (v := 2)
      ((hdist2 3 1 (by decide) (by decide) (by decide)).trans
        (hdist2 3 2 (by decide) (by decide) (by decide)).symm) (by decide)

end Witnesses

end SimpleGraph
