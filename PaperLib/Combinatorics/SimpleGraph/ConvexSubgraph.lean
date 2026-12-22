module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Geodesic Convexity Extensions for Subgraphs and Vertex Sets

This module extends the canonical geodesic-convexity predicates
`PaperLib.SimpleGraph.Subgraph.IsConvex` and `PaperLib.SimpleGraph.IsConvexSet` (from
`PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic`) on arbitrary simple graphs
`G : SimpleGraph V`:

1. **Geodesic-walk characterization and walk-shortening criteria**: equivalence of
   `PaperLib.SimpleGraph.Subgraph.IsConvex` with `Walk.IsGeodesic`
   (`Subgraph.isConvex_iff_isGeodesic`), equivalence between `IsConvexSet G S` and
   `Subgraph.IsConvex ((⊤ : G.Subgraph).induce S)` (`isConvexSet_iff_isConvex_induce_top`),
   vertex-support characterizations (`Subgraph.IsInduced.isConvex_iff_support`,
   `isConvexSet_iff_support`), and walk-shortening sufficient criteria
   (`Subgraph.IsInduced.isConvex_of_edist_lt`, `Subgraph.IsInduced.isConvex_of_lt_length`,
   `isConvexSet_of_edist_lt`, `isConvexSet_of_lt_length`).
2. **Preconnectivity transfer and metric-interval characterizations**: preconnectivity inheritance
   for geodesically convex subgraphs (`Subgraph.IsConvex.preconnected_coe_of_reachable`,
   `Preconnected.preconnected_coe_of_isConvex`, `Preconnected.preconnected_of_isConvex`,
   `Connected.connected_coe_of_isConvex`), and metric-interval characterizations
   (`Preconnected.isConvexSet_iff_dist_add_dist`, `Connected.isConvexSet_iff_dist_add_dist`,
   `Subgraph.isConvex_iff_isInduced_and_edist`, `Preconnected.isConvex_iff_isInduced_and_dist`,
   `Connected.isConvex_iff_isInduced_and_dist`).
3. **Complete-lattice closure, forests and trees, and subgraph isomorphism invariance**: closure of
   geodesically convex subgraphs and convex vertex sets under binary and arbitrary infima and
   intersections (`Subgraph.isConvex_bot`, `Subgraph.isConvex_top`,
   `Subgraph.isConvex_singletonSubgraph`, `Subgraph.isConvex_subgraphOfAdj`,
   `ConnectedComponent.isConvex_toSubgraph`, `Subgraph.IsConvex.inf`, `Subgraph.isConvex_sInf`,
   `Subgraph.isConvex_iInf`, `isConvexSet_connectedComponentSupp`, `isConvexSet_sInter`),
   equivalence between nonempty geodesically convex subgraphs of trees and subtrees
   (`IsAcyclic.isConvex_of_isSubtree`, `IsTree.isConvex_of_isSubtree`,
   `IsTree.isConvex_iff_isSubtree`), and subgraph isomorphism invariance
   (`Subgraph.IsConvex.map_iso`, `Iso.isConvex_map_iff`).
4. **Additional witnesses on `cycleGraph 4`**: convexity of `{0, 1}`, non-convexity of the
   induced $3$-vertex path on `{0, 1, 2}`, non-convexity of the antipodal pair `{0, 2}`, and
   non-inducedness/non-convexity under single-edge deletion.

## Main declarations

* `SimpleGraph.Subgraph.isConvex_iff_isGeodesic`,
  `SimpleGraph.isConvexSet_iff_isConvex_induce_top`,
  `SimpleGraph.Subgraph.IsInduced.isConvex_iff_support`,
  `SimpleGraph.isConvexSet_iff_support`,
  `SimpleGraph.Subgraph.IsInduced.isConvex_of_edist_lt`,
  `SimpleGraph.Subgraph.IsInduced.isConvex_of_lt_length`,
  `SimpleGraph.isConvexSet_of_edist_lt`,
  `SimpleGraph.isConvexSet_of_lt_length`.
* `SimpleGraph.Subgraph.IsConvex.preconnected_coe_of_reachable`,
  `SimpleGraph.Preconnected.preconnected_coe_of_isConvex`,
  `SimpleGraph.Preconnected.preconnected_of_isConvex`,
  `SimpleGraph.Connected.connected_coe_of_isConvex`,
  `SimpleGraph.Preconnected.isConvexSet_iff_dist_add_dist`,
  `SimpleGraph.Connected.isConvexSet_iff_dist_add_dist`,
  `SimpleGraph.Subgraph.isConvex_iff_isInduced_and_edist`,
  `SimpleGraph.Preconnected.isConvex_iff_isInduced_and_dist`,
  `SimpleGraph.Connected.isConvex_iff_isInduced_and_dist`.
* `SimpleGraph.Subgraph.isConvex_bot`, `SimpleGraph.Subgraph.isConvex_top`,
  `SimpleGraph.Subgraph.isConvex_singletonSubgraph`,
  `SimpleGraph.Subgraph.isConvex_subgraphOfAdj`,
  `SimpleGraph.ConnectedComponent.isConvex_toSubgraph`,
  `SimpleGraph.Subgraph.IsConvex.inf`, `SimpleGraph.Subgraph.isConvex_sInf`,
  `SimpleGraph.Subgraph.isConvex_iInf`, `SimpleGraph.isConvexSet_connectedComponentSupp`,
  `SimpleGraph.isConvexSet_sInter`, `SimpleGraph.IsAcyclic.isConvex_of_isSubtree`,
  `SimpleGraph.IsTree.isConvex_of_isSubtree`, `SimpleGraph.IsTree.isConvex_iff_isSubtree`,
  `SimpleGraph.Subgraph.IsConvex.map_iso`, `SimpleGraph.Iso.isConvex_map_iff`.
* `SimpleGraph.isConvexSet_cycleGraph_four_pair_adj`,
  `SimpleGraph.not_isConvex_induce_cycleGraph_four_triple`,
  `SimpleGraph.not_isConvexSet_cycleGraph_four_opposite`,
  `SimpleGraph.not_isConvex_induce_cycleGraph_four_opposite`,
  `SimpleGraph.not_isInduced_deleteEdges_cycleGraph_four_edge`,
  `SimpleGraph.not_isConvex_deleteEdges_cycleGraph_four_edge`.

## References

* Michael A. Henning, Sandi Klavžar, Ismael G. Yero, *Resolvability and convexity properties in
  the Sierpiński product of graphs*, arXiv:2309.15196 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Geodesic-Walk Characterization and Walk-Shortening Criteria -/

section ConvexDefsAndShortening

variable {V : Type*} {G : SimpleGraph V}

private theorem walk_isGeodesic_iff_edist {u v : V} (p : G.Walk u v) :
    p.IsGeodesic ↔ (p.length : ℕ∞) = G.edist u v := by
  rw [Walk.isGeodesic_iff, ← p.reachable.coe_dist_eq_edist, Nat.cast_inj]

private theorem walk_isGeodesic_map_iso {W : Type*} {G' : SimpleGraph W} {u v : V}
    {p : G.Walk u v} (hp : p.IsGeodesic) (e : G ≃g G') :
    (p.map e.toHom).IsGeodesic := by
  rw [Walk.isGeodesic_iff, Walk.length_map]
  exact hp.trans (e.dist_eq u v).symm

/-- Characterization of `PaperLib.SimpleGraph.Subgraph.IsConvex` in terms of `Walk.IsGeodesic`. -/
theorem Subgraph.isConvex_iff_isGeodesic {H : G.Subgraph} :
    Subgraph.IsConvex H ↔
      ∀ ⦃u v : V⦄, u ∈ H.verts → v ∈ H.verts →
        ∀ (p : G.Walk u v), p.IsGeodesic → p.toSubgraph ≤ H :=
  ⟨fun h _ _ hu hv p hp ↦ h hu hv p ((walk_isGeodesic_iff_edist p).mp hp),
   fun h _ _ hu hv p hp ↦ h hu hv p ((walk_isGeodesic_iff_edist p).mpr hp)⟩

/-- A vertex subset `S : Set V` is geodesically convex in `G` if and only if the induced subgraph
`(⊤ : G.Subgraph).induce S` is geodesically convex. -/
theorem isConvexSet_iff_isConvex_induce_top {S : Set V} :
    IsConvexSet G S ↔ Subgraph.IsConvex ((⊤ : G.Subgraph).induce S) := by
  have hInd : ((⊤ : G.Subgraph).induce S).IsInduced := fun _ hu _ hv hadj ↦ ⟨hu, hv, hadj⟩
  rw [PaperLib.SimpleGraph.Subgraph.isConvex_iff_isInduced_and_isConvexSet]
  exact ⟨fun hS ↦ ⟨hInd, hS⟩, fun ⟨_, hS⟩ ↦ hS⟩

/-- An induced subgraph `H : G.Subgraph` is geodesically convex if and only if the vertex support
of every geodesic walk between vertices of `H` lies inside `H.verts`. -/
theorem Subgraph.IsInduced.isConvex_iff_support {H : G.Subgraph} (hH : H.IsInduced) :
    Subgraph.IsConvex H ↔
      ∀ ⦃u v : V⦄, u ∈ H.verts → v ∈ H.verts →
        ∀ (p : G.Walk u v), p.IsGeodesic → ∀ w ∈ p.support, w ∈ H.verts := by
  rw [Subgraph.isConvex_iff_isGeodesic]
  refine ⟨fun hconv u v hu hv p hp w hw ↦ (hconv hu hv p hp).1 (p.mem_verts_toSubgraph.mpr hw),
    fun hsupp u v hu hv p hp ↦ ?_⟩
  calc p.toSubgraph
      ≤ (⊤ : G.Subgraph).induce {w | w ∈ p.support} := p.toSubgraph_le_induce_support
    _ ≤ (⊤ : G.Subgraph).induce H.verts :=
      _root_.SimpleGraph.Subgraph.induce_mono_right (hsupp hu hv p hp)
    _ = H := hH.induce_top_verts

/-- A vertex subset `S : Set V` is geodesically convex if and only if every geodesic walk in `G`
with endpoints in `S` has its entire vertex support contained in `S`. -/
theorem isConvexSet_iff_support {S : Set V} :
    IsConvexSet G S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S →
        ∀ (p : G.Walk u v), p.IsGeodesic → ∀ w ∈ p.support, w ∈ S := by
  have hInd : ((⊤ : G.Subgraph).induce S).IsInduced := fun _ hu _ hv hadj ↦ ⟨hu, hv, hadj⟩
  rw [isConvexSet_iff_isConvex_induce_top]
  exact hInd.isConvex_iff_support

/-- Walk-shortening sufficient criterion (extended-distance form): if `H` is induced and every walk
between vertices of `H` leaving `H.verts` has length strictly exceeding `G.edist u v`, then `H` is
geodesically convex. -/
theorem Subgraph.IsInduced.isConvex_of_edist_lt {H : G.Subgraph} (hH : H.IsInduced)
    (hshort : ∀ ⦃u v : V⦄, u ∈ H.verts → v ∈ H.verts → ∀ (p : G.Walk u v),
      (∃ w ∈ p.support, w ∉ H.verts) → G.edist u v < (p.length : ℕ∞)) :
    Subgraph.IsConvex H := by
  rw [hH.isConvex_iff_support]
  intro u v hu hv p hp w hw
  by_contra hwH
  have hlt : G.edist u v < (p.length : ℕ∞) := hshort hu hv p ⟨w, hw, hwH⟩
  rw [walk_isGeodesic_iff_edist] at hp
  exact lt_irrefl _ (hlt.trans_eq hp)

/-- Walk-shortening sufficient criterion: if `H` is induced and every walk between vertices of `H`
that visits a vertex outside `H.verts` can be replaced by a strictly shorter walk in `G` with the
same endpoints, then `H` is geodesically convex. -/
theorem Subgraph.IsInduced.isConvex_of_lt_length {H : G.Subgraph} (hH : H.IsInduced)
    (hshort : ∀ ⦃u v : V⦄, u ∈ H.verts → v ∈ H.verts → ∀ (p : G.Walk u v),
      (∃ w ∈ p.support, w ∉ H.verts) → ∃ q : G.Walk u v, q.length < p.length) :
    Subgraph.IsConvex H :=
  hH.isConvex_of_edist_lt fun _ _ hu hv p hex ↦
    let ⟨q, hq⟩ := hshort hu hv p hex
    (Walk.edist_le q).trans_lt (Nat.cast_lt.mpr hq)

/-- Walk-shortening sufficient criterion for vertex sets (extended-distance form): if every walk
between vertices of `S` leaving `S` has length strictly exceeding `G.edist u v`, then `S` is a
geodesically convex set. -/
theorem isConvexSet_of_edist_lt {S : Set V}
    (hshort : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ (p : G.Walk u v),
      (∃ w ∈ p.support, w ∉ S) → G.edist u v < (p.length : ℕ∞)) :
    IsConvexSet G S := by
  have hInd : ((⊤ : G.Subgraph).induce S).IsInduced := fun _ hu _ hv hadj ↦ ⟨hu, hv, hadj⟩
  exact isConvexSet_iff_isConvex_induce_top.mpr (hInd.isConvex_of_edist_lt hshort)

/-- Walk-shortening sufficient criterion for vertex sets: if every walk between vertices of `S`
visiting a vertex outside `S` admits a strictly shorter walk in `G` between the same endpoints,
then `S` is a geodesically convex set. -/
theorem isConvexSet_of_lt_length {S : Set V}
    (hshort : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ (p : G.Walk u v),
      (∃ w ∈ p.support, w ∉ S) → ∃ q : G.Walk u v, q.length < p.length) :
    IsConvexSet G S := by
  have hInd : ((⊤ : G.Subgraph).induce S).IsInduced := fun _ hu _ hv hadj ↦ ⟨hu, hv, hadj⟩
  exact isConvexSet_iff_isConvex_induce_top.mpr (hInd.isConvex_of_lt_length hshort)

end ConvexDefsAndShortening

/-! ### 2. Preconnectivity Transfer and Metric-Interval Characterizations -/

section ConnectivityAndIntervals

variable {V : Type*} {G : SimpleGraph V}

/-- If all pairs of vertices in `H.verts` are mutually reachable in `G` and `H` is geodesically
convex, then `H.coe` is preconnected. -/
theorem Subgraph.IsConvex.preconnected_coe_of_reachable {H : G.Subgraph}
    (hr : ∀ u ∈ H.verts, ∀ v ∈ H.verts, G.Reachable u v) (hH : Subgraph.IsConvex H) :
    H.coe.Preconnected := fun u v ↦ by
  rw [← edist_ne_top_iff_reachable, hH.edist_coe, edist_ne_top_iff_reachable]
  exact hr u.val u.property v.val v.property

/-- In a preconnected simple graph, the coerced graph `H.coe` of every geodesically convex subgraph
`H` is preconnected. -/
theorem Preconnected.preconnected_coe_of_isConvex (hG : G.Preconnected) {H : G.Subgraph}
    (hH : Subgraph.IsConvex H) : H.coe.Preconnected :=
  Subgraph.IsConvex.preconnected_coe_of_reachable (fun u _ v _ ↦ hG u v) hH

/-- In a preconnected simple graph, every geodesically convex subgraph is preconnected. -/
theorem Preconnected.preconnected_of_isConvex (hG : G.Preconnected) {H : G.Subgraph}
    (hH : Subgraph.IsConvex H) : H.Preconnected :=
  ⟨hG.preconnected_coe_of_isConvex hH⟩

/-- In a connected simple graph, the coerced graph `H.coe` of every nonempty geodesically convex
subgraph `H` is connected. -/
theorem Connected.connected_coe_of_isConvex (hG : G.Connected) {H : G.Subgraph}
    (hH : Subgraph.IsConvex H) (hne : H.verts.Nonempty) : H.coe.Connected :=
  let _ : Nonempty H.verts := hne.to_subtype
  ⟨hG.preconnected.preconnected_coe_of_isConvex hH⟩

/-- On a preconnected simple graph, a vertex subset `S ⊆ V` is geodesically convex if and only if
for all `u, v ∈ S` and `z : V`, `G.dist u z + G.dist z v = G.dist u v` implies `z ∈ S`. -/
theorem Preconnected.isConvexSet_iff_dist_add_dist (hG : G.Preconnected) {S : Set V} :
    IsConvexSet G S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S →
        ∀ ⦃z : V⦄, G.dist u z + G.dist z v = G.dist u v → z ∈ S := by
  rw [isConvexSet_iff_edist_add_edist]
  refine ⟨fun h u v hu hv z hsum ↦ h hu hv (hG u v) z ?_, fun h u v hu hv _ z hsum ↦ h hu hv ?_⟩
  · rw [← (hG u z).coe_dist_eq_edist, ← (hG z v).coe_dist_eq_edist,
      ← (hG u v).coe_dist_eq_edist, ← Nat.cast_add, hsum]
  · rw [← (hG u z).coe_dist_eq_edist, ← (hG z v).coe_dist_eq_edist,
      ← (hG u v).coe_dist_eq_edist, ← Nat.cast_add] at hsum
    exact Nat.cast_injective hsum

/-- On a connected simple graph, a vertex subset `S ⊆ V` is geodesically convex if and only if for
all `u, v ∈ S` and `z : V`, `G.dist u z + G.dist z v = G.dist u v` implies `z ∈ S`. -/
theorem Connected.isConvexSet_iff_dist_add_dist (hG : G.Connected) {S : Set V} :
    IsConvexSet G S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S →
        ∀ ⦃z : V⦄, G.dist u z + G.dist z v = G.dist u v → z ∈ S :=
  hG.preconnected.isConvexSet_iff_dist_add_dist

/-- Extended-distance metric-interval characterization of geodesically convex subgraphs: `H` is
convex if and only if `H` is induced and `H.verts` satisfies the reachable `edist`-interval
closure condition. -/
theorem Subgraph.isConvex_iff_isInduced_and_edist {H : G.Subgraph} :
    Subgraph.IsConvex H ↔
      H.IsInduced ∧
        ∀ ⦃u v : V⦄, u ∈ H.verts → v ∈ H.verts → G.Reachable u v →
          ∀ ⦃z : V⦄, G.edist u z + G.edist z v = G.edist u v → z ∈ H.verts := by
  rw [PaperLib.SimpleGraph.Subgraph.isConvex_iff_isInduced_and_isConvexSet,
    isConvexSet_iff_edist_add_edist]

/-- On a preconnected simple graph, `H : G.Subgraph` is geodesically convex if and only if `H` is
induced and `H.verts` is closed under `dist`-intervals. -/
theorem Preconnected.isConvex_iff_isInduced_and_dist (hG : G.Preconnected) {H : G.Subgraph} :
    Subgraph.IsConvex H ↔
      H.IsInduced ∧
        ∀ ⦃u v : V⦄, u ∈ H.verts → v ∈ H.verts →
          ∀ ⦃z : V⦄, G.dist u z + G.dist z v = G.dist u v → z ∈ H.verts := by
  rw [PaperLib.SimpleGraph.Subgraph.isConvex_iff_isInduced_and_isConvexSet,
    hG.isConvexSet_iff_dist_add_dist]

/-- On a connected simple graph, `H : G.Subgraph` is geodesically convex if and only if `H` is
induced and `H.verts` is closed under `dist`-intervals. -/
theorem Connected.isConvex_iff_isInduced_and_dist (hG : G.Connected) {H : G.Subgraph} :
    Subgraph.IsConvex H ↔
      H.IsInduced ∧
        ∀ ⦃u v : V⦄, u ∈ H.verts → v ∈ H.verts →
          ∀ ⦃z : V⦄, G.dist u z + G.dist z v = G.dist u v → z ∈ H.verts :=
  hG.preconnected.isConvex_iff_isInduced_and_dist

end ConnectivityAndIntervals

/-! ### 3. Closure Properties, Acyclic Graphs and Trees, and Subgraph Isomorphism Invariance -/

section ClosureTreesAndIso

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- The empty subgraph `⊥` is geodesically convex. -/
theorem Subgraph.isConvex_bot (G : SimpleGraph V) : Subgraph.IsConvex (⊥ : G.Subgraph) := by
  intro _ _ hu
  exact False.elim hu

/-- The full subgraph `⊤` is geodesically convex. -/
theorem Subgraph.isConvex_top (G : SimpleGraph V) : Subgraph.IsConvex (⊤ : G.Subgraph) :=
  fun _ _ _ _ _ _ ↦ le_top

/-- Every singleton subgraph `G.singletonSubgraph v` is geodesically convex. -/
theorem Subgraph.isConvex_singletonSubgraph (G : SimpleGraph V) (v : V) :
    Subgraph.IsConvex (G.singletonSubgraph v) := by
  rintro u w rfl rfl p hp
  rw [← walk_isGeodesic_iff_edist, Walk.isGeodesic_iff, dist_self] at hp
  cases p with
  | nil => exact le_rfl
  | cons _ _ => simp at hp

/-- Every single-edge subgraph `G.subgraphOfAdj h` is geodesically convex. -/
theorem Subgraph.isConvex_subgraphOfAdj {u v : V} (h : G.Adj u v) :
    Subgraph.IsConvex (G.subgraphOfAdj h) := by
  have hInd : (G.subgraphOfAdj h).IsInduced := by
    rw [subgraphOfAdj_eq_induce h]
    exact fun _ hu _ hv hadj ↦ ⟨hu, hv, hadj⟩
  rw [hInd.isConvex_iff_support]
  intro a b ha hb p hp w hw
  simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
  by_cases hab : a = b
  · subst hab
    rw [Walk.isGeodesic_iff, dist_self] at hp
    cases p with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact ha
    | cons _ _ => simp at hp
  · have hadj_ab : G.Adj a b := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact h
      · exact h.symm
      · exact False.elim (hab rfl)
    rw [Walk.isGeodesic_iff, dist_eq_one_iff_adj.mpr hadj_ab] at hp
    cases p with
    | nil => simp at hp
    | cons _ q =>
      cases q with
      | nil =>
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl
        · exact ha
        · exact hb
      | cons _ _ => simp at hp

/-- Every connected component subgraph `C.toSubgraph` is geodesically convex. -/
theorem ConnectedComponent.isConvex_toSubgraph (C : G.ConnectedComponent) :
    Subgraph.IsConvex C.toSubgraph := by
  have hInd : C.toSubgraph.IsInduced := fun _ hu _ hv hadj ↦ ⟨hu, hv, hadj⟩
  rw [hInd.isConvex_iff_support]
  intro u v hu _ p _ w hw
  simp only [_root_.SimpleGraph.Subgraph.induce_verts, ConnectedComponent.mem_supp_iff] at hu ⊢
  obtain ⟨k, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  exact (ConnectedComponent.sound (p.take k).reachable).symm.trans hu

/-- The binary infimum `H₁ ⊓ H₂` of two geodesically convex subgraphs is geodesically convex. -/
theorem Subgraph.IsConvex.inf {H₁ H₂ : G.Subgraph} (h₁ : Subgraph.IsConvex H₁)
    (h₂ : Subgraph.IsConvex H₂) : Subgraph.IsConvex (H₁ ⊓ H₂) :=
  fun _ _ hu hv p hp ↦ le_inf (h₁ hu.1 hv.1 p hp) (h₂ hu.2 hv.2 p hp)

/-- The infimum `sInf S` of any family of geodesically convex subgraphs is geodesically convex. -/
theorem Subgraph.isConvex_sInf {S : Set G.Subgraph} (hS : ∀ H ∈ S, Subgraph.IsConvex H) :
    Subgraph.IsConvex (sInf S) := fun _ _ hu hv p hp ↦
  le_sInf fun H hH ↦
    hS H hH (Set.mem_iInter₂.mp hu H hH) (Set.mem_iInter₂.mp hv H hH) p hp

/-- Any indexed infimum `⨅ i, H i` of geodesically convex subgraphs is geodesically convex. -/
theorem Subgraph.isConvex_iInf {ι : Sort*} {H : ι → G.Subgraph}
    (hH : ∀ i, Subgraph.IsConvex (H i)) : Subgraph.IsConvex (⨅ i, H i) := by
  refine Subgraph.isConvex_sInf ?_
  rintro _ ⟨i, rfl⟩
  exact hH i

/-- The vertex support `C.supp` of every connected component `C` is geodesically convex. -/
theorem isConvexSet_connectedComponentSupp (C : G.ConnectedComponent) :
    IsConvexSet G C.supp :=
  isConvexSet_iff_isConvex_induce_top.mpr C.isConvex_toSubgraph

/-- Arbitrary intersection `⋂₀ ℱ` of geodesically convex vertex sets is geodesically convex. -/
theorem isConvexSet_sInter {ℱ : Set (Set V)} (hℱ : ∀ S ∈ ℱ, IsConvexSet G S) :
    IsConvexSet G (⋂₀ ℱ) := by
  rw [isConvexSet_iff_support]
  intro u v hu hv p hp w hw
  exact Set.mem_sInter.mpr fun S hS ↦
    (isConvexSet_iff_support.mp (hℱ S hS)) (hu S hS) (hv S hS) p hp w hw

/-- In an acyclic graph (forest), every subtree is geodesically convex. -/
theorem IsAcyclic.isConvex_of_isSubtree (hG : G.IsAcyclic) {H : G.Subgraph} (hH : H.IsSubtree) :
    Subgraph.IsConvex H := by
  intro u v hu hv p hp
  have hp_geo : p.IsGeodesic := (walk_isGeodesic_iff_edist p).mpr hp
  let qH : H.coe.Walk ⟨u, hu⟩ ⟨v, hv⟩ := hH.isTree.uniquePath ⟨u, hu⟩ ⟨v, hv⟩
  have hq : (qH.map H.hom).IsPath :=
    (hH.isTree.uniquePath_isPath ⟨u, hu⟩ ⟨v, hv⟩).map H.hom_injective
  have hpq : p = qH.map H.hom :=
    Subtype.mk.inj ((hG.subsingleton_path u v).elim ⟨p, hp_geo.isPath⟩ ⟨qH.map H.hom, hq⟩)
  rw [hpq]
  change (qH.map H.hom).toSubgraph ≤ H
  rw [Walk.toSubgraph_map]
  exact _root_.SimpleGraph.Subgraph.coeSubgraph_le qH.toSubgraph

/-- In a tree, every subtree is geodesically convex. -/
theorem IsTree.isConvex_of_isSubtree (hG : G.IsTree) {H : G.Subgraph} (hH : H.IsSubtree) :
    Subgraph.IsConvex H :=
  hG.isAcyclic.isConvex_of_isSubtree hH

/-- In a tree `G`, a subgraph `H` with nonempty vertex set is geodesically convex if and only if
`H` is a subtree of `G`. -/
theorem IsTree.isConvex_iff_isSubtree (hG : G.IsTree) {H : G.Subgraph} (hne : H.verts.Nonempty) :
    Subgraph.IsConvex H ↔ H.IsSubtree := by
  refine ⟨fun hH ↦ ?_, hG.isConvex_of_isSubtree⟩
  rw [_root_.SimpleGraph.Subgraph.isSubtree_iff_connected_of_isAcyclic hG.isAcyclic]
  exact hH.connected hG.connected hne

/-- Graph isomorphisms push geodesically convex subgraphs forward to geodesically convex
subgraphs. -/
theorem Subgraph.IsConvex.map_iso {H : G.Subgraph} (hH : Subgraph.IsConvex H) (e : G ≃g G') :
    Subgraph.IsConvex (H.map e.toHom) := by
  rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ p' hp'
  have hp'_geo : p'.IsGeodesic := (walk_isGeodesic_iff_edist p').mpr hp'
  let p : G.Walk (e.symm (e u)) (e.symm (e v)) := p'.map e.symm.toHom
  have hu' : e.symm (e u) ∈ H.verts := by simpa using hu
  have hv' : e.symm (e v) ∈ H.verts := by simpa using hv
  have hle : p.toSubgraph ≤ H :=
    hH hu' hv' p ((walk_isGeodesic_iff_edist p).mp (walk_isGeodesic_map_iso hp'_geo e.symm))
  have hmap : (p.toSubgraph).map e.toHom ≤ H.map e.toHom :=
    _root_.SimpleGraph.Subgraph.map_mono hle
  have hcomp : e.toHom.comp e.symm.toHom = Hom.id := by
    ext x; exact e.apply_symm_apply x
  have hsub : (p.toSubgraph).map e.toHom = p'.toSubgraph := by
    rw [Walk.toSubgraph_map, ← _root_.SimpleGraph.Subgraph.map_comp, hcomp,
      _root_.SimpleGraph.Subgraph.map_id]
  rwa [hsub] at hmap

/-- Graph isomorphisms preserve and reflect geodesically convex subgraphs. -/
theorem Iso.isConvex_map_iff (e : G ≃g G') {H : G.Subgraph} :
    Subgraph.IsConvex (H.map e.toHom) ↔ Subgraph.IsConvex H := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subgraph.IsConvex.map_iso h e⟩
  have h' : Subgraph.IsConvex ((H.map e.toHom).map e.symm.toHom) :=
    Subgraph.IsConvex.map_iso h e.symm
  have hcomp : e.symm.toHom.comp e.toHom = Hom.id := by
    ext x; exact e.symm_apply_apply x
  rwa [← _root_.SimpleGraph.Subgraph.map_comp, hcomp, _root_.SimpleGraph.Subgraph.map_id] at h'

end ClosureTreesAndIso

/-! ### 4. Additional Positive and Negative Witnesses on `cycleGraph 4` -/

section CycleGraphFourWitnesses

private lemma edist_cycleGraph_four_zero_two : (cycleGraph 4).edist 0 2 = 2 := by
  rw [edist_eq_two_iff]
  refine ⟨by decide, by decide, ⟨1, ?_⟩⟩
  rw [mem_commonNeighbors]
  exact ⟨by decide, by decide⟩

/-- Positive `[Nontrivial]` witness: on `cycleGraph 4`, the adjacent vertex pair `{0, 1}` is a
geodesically convex vertex set. -/
theorem isConvexSet_cycleGraph_four_pair_adj :
    IsConvexSet (cycleGraph 4) ({0, 1} : Set (Fin 4)) :=
  isConvexSet_pair_of_adj (by decide)

/-- On `cycleGraph 4`, the induced $3$-vertex path subgraph on `{0, 1, 2}` is NOT geodesically
convex. -/
theorem not_isConvex_induce_cycleGraph_four_triple :
    ¬ Subgraph.IsConvex ((⊤ : (cycleGraph 4).Subgraph).induce ({0, 1, 2} : Set (Fin 4))) :=
  fun h ↦ not_isConvexSet_cycleGraph_four_zero_one_two (isConvexSet_iff_isConvex_induce_top.mpr h)

/-- Negative witness: on `cycleGraph 4`, the antipodal pair `{0, 2}` is NOT a geodesically convex
vertex set, witnessed by the geodesic `0 - 1 - 2` of length `2`. -/
theorem not_isConvexSet_cycleGraph_four_opposite :
    ¬ IsConvexSet (cycleGraph 4) ({0, 2} : Set (Fin 4)) := by
  rw [isConvexSet_iff_support]
  intro hconv
  let p : (cycleGraph 4).Walk 0 2 :=
    Walk.cons (v := 1) (by decide) (Walk.cons (by decide) Walk.nil)
  have hp : p.IsGeodesic := by
    have hdist : (cycleGraph 4).dist 0 2 = 2 := by
      exact_mod_cast p.reachable.coe_dist_eq_edist.trans edist_cycleGraph_four_zero_two
    rw [Walk.isGeodesic_iff, hdist]
    rfl
  have h1 : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) :=
    hconv (by simp) (by simp) p hp 1 (by simp [p])
  revert h1
  decide

/-- Negative witness: on `cycleGraph 4`, the subgraph induced by `{0, 2}` is NOT geodesically
convex. -/
theorem not_isConvex_induce_cycleGraph_four_opposite :
    ¬ Subgraph.IsConvex ((⊤ : (cycleGraph 4).Subgraph).induce ({0, 2} : Set (Fin 4))) :=
  fun h ↦ not_isConvexSet_cycleGraph_four_opposite (isConvexSet_iff_isConvex_induce_top.mpr h)

/-- Negative witness separating non-induced subgraphs from induced subgraphs on `cycleGraph 4`:
deleting the edge `s(0, 1)` from `⊤` yields a subgraph that is not induced. -/
theorem not_isInduced_deleteEdges_cycleGraph_four_edge :
    ¬ ((⊤ : (cycleGraph 4).Subgraph).deleteEdges {s((0 : Fin 4), 1)}).IsInduced := by
  intro hInd
  have hadj := hInd (Set.mem_univ (0 : Fin 4)) (Set.mem_univ (1 : Fin 4)) (by decide)
  simp at hadj

/-- Deleting the edge `s(0, 1)` from `cycleGraph 4` yields a subgraph that is not geodesically
convex. -/
theorem not_isConvex_deleteEdges_cycleGraph_four_edge :
    ¬ Subgraph.IsConvex ((⊤ : (cycleGraph 4).Subgraph).deleteEdges {s((0 : Fin 4), 1)}) :=
  fun hconv ↦ not_isInduced_deleteEdges_cycleGraph_four_edge hconv.isInduced

end CycleGraphFourWitnesses

end SimpleGraph
