/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Bipartite
public import PaperLib.Combinatorics.Graph.Degree
public import TauCeti.Combinatorics.Graph.Regular.Basic

/-!
# Multigraph Isomorphism Transport of Regularity and Spanning Subgraphs

This module develops multigraph-isomorphism invariance and spanning-subgraph transport along
`Φ : G.Iso G'` for arbitrary multigraphs `G : Graph α β` and `G' : Graph α' β'`. We prove that
multigraph isomorphisms preserve and reflect looplessness (`PaperLib.Graph.Iso.loopless_iff`),
`d`-regularity (`Graph.Iso.isRegularOfDegree_iff`), and vertex-set cardinality
(`PaperLib.Graph.Iso.ncard_vertexSet_eq`), re-exporting `Graph.instSimpleOfSimpleGraph` for
simple-graph embeddings. Given any graph `H`, we define the pushed-forward spanning subgraph
`PaperLib.Graph.Iso.mapSpanningSubgraph Φ H = G'.deleteEdges (E(G') \ Φ.mapEdgeSet E(H)) ≤s G'`,
construct the restricted multigraph isomorphism
`PaperLib.Graph.Iso.spanningSubgraphIso Φ hH : H.Iso (PaperLib.Graph.Iso.mapSpanningSubgraph Φ H)`
for every spanning subgraph `H ≤s G`, and deduce existential pullback of spanning subgraphs along
`Φ` (`PaperLib.Graph.Iso.exists_isSpanningSubgraph_iso`). Concrete non-vacuity witnesses on
`Fin 2` and `K_2^3` confirm both `Simple` separation and non-identity spanning-subgraph
pushforward.

## Main declarations

* `PaperLib.Graph.Iso.loopless_iff`, `Graph.Iso.isRegularOfDegree_iff`,
  `PaperLib.Graph.Iso.ncard_vertexSet_eq`: invariance of looplessness, `d`-regularity, and
  `V(G).ncard` across multigraph isomorphisms (together with `Graph.instSimpleOfSimpleGraph`
  re-exported from `PaperLib.Combinatorics.Graph.Bipartite`).
* `PaperLib.Graph.Iso.mapSpanningSubgraph`,
  `PaperLib.Graph.Iso.mapSpanningSubgraph_isSpanningSubgraph`,
  `PaperLib.Graph.Iso.vertexSet_mapSpanningSubgraph`,
  `PaperLib.Graph.Iso.edgeSet_mapSpanningSubgraph`, `PaperLib.Graph.Iso.mapSpanningSubgraph_isLink`:
  edge-set pushforward of spanning subgraphs along `Φ : G.Iso G'`.
* `PaperLib.Graph.Iso.spanningSubgraphIso`, `PaperLib.Graph.Iso.exists_isSpanningSubgraph_iso`:
  canonical isomorphism `H.Iso (PaperLib.Graph.Iso.mapSpanningSubgraph Φ H)` for `H ≤s G` and
  existential pullback of spanning subgraphs `H' ≤s G'` to `G`.
* `PaperLib.Graph.simple_ofSimpleGraph_and_not_simple_banana_fin_two_three`: concrete non-vacuity
  witness on `SimpleGraph (Fin 2)` and `K_2^3`.

## References

* Jie Ma, Shengjie Xie, *Finding irregular subgraphs via local adjustments*, arXiv:2406.05675
  (2024) (source licensed under CC0 1.0).
-/

public section

open Function Set
open scoped Graph Sym2

universe u v u' v'

namespace PaperLib.Graph
open _root_.Graph

section IsoTransport

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

namespace Iso
open _root_.Graph.Iso

private theorem loopless_imp {G : Graph α β} {G' : Graph α' β'} (Φ : G.Iso G')
    (hloop : G.Loopless) : G'.Loopless :=
  ⟨fun e' x' hx' ↦ hloop.not_isLoopAt _ _
    ((Φ.symm.map_isLoopAt_iff ⟨e', hx'.edge_mem⟩ ⟨x', hx'.vertex_mem⟩).mpr hx')⟩

/-- Multigraph isomorphisms preserve and reflect looplessness. -/
theorem loopless_iff {G : Graph α β} {G' : Graph α' β'} (Φ : G.Iso G') :
    G.Loopless ↔ G'.Loopless :=
  ⟨loopless_imp Φ, loopless_imp Φ.symm⟩

/-- Multigraph isomorphisms preserve the natural-number cardinality `V(G).ncard`. -/
theorem ncard_vertexSet_eq {G : Graph α β} {G' : Graph α' β'} (Φ : G.Iso G') :
    V(G).ncard = V(G').ncard :=
  congrArg ENat.toNat (Set.encard_congr Φ.vertexEquiv)

private theorem edgeSet_deleteEdges_sdiff {G' : Graph α' β'} {S : Set β'} (hS : S ⊆ E(G')) :
    E(G'.deleteEdges (E(G') \ S)) = S := by
  rw [edgeSet_deleteEdges, sdiff_sdiff_right_self, inf_eq_right.mpr hS]

private theorem deleteEdges_sdiff_isLink {G' : Graph α' β'} {S : Set β'} {e' : β'} {a b : α'} :
    (G'.deleteEdges (E(G') \ S)).IsLink e' a b ↔ G'.IsLink e' a b ∧ e' ∈ S := by
  rw [deleteEdges_isLink]
  exact ⟨fun ⟨hl, hn⟩ ↦ ⟨hl, by by_contra hns; exact hn ⟨hl.edge_mem, hns⟩⟩,
    fun ⟨hl, hs⟩ ↦ ⟨hl, fun ⟨_, hns⟩ ↦ hns hs⟩⟩

/-- Push forward a spanning subgraph `H` along a multigraph isomorphism `Φ : G.Iso G'` to the
spanning subgraph `G'.deleteEdges (E(G') \ Φ.mapEdgeSet E(H)) ≤s G'`. -/
def mapSpanningSubgraph {G : Graph α β} {G' : Graph α' β'} (Φ : G.Iso G')
    (H : Graph α β) : Graph α' β' :=
  G'.deleteEdges (E(G') \ Φ.mapEdgeSet E(H))

/-- Unfolding characterization of `PaperLib.Graph.Iso.mapSpanningSubgraph`. -/
theorem mapSpanningSubgraph_def {G : Graph α β} {G' : Graph α' β'} (Φ : G.Iso G')
    (H : Graph α β) :
    mapSpanningSubgraph Φ H = G'.deleteEdges (E(G') \ Φ.mapEdgeSet E(H)) := (rfl)

/-- `mapSpanningSubgraph Φ H` is a spanning subgraph of the codomain multigraph `G'`. -/
theorem mapSpanningSubgraph_isSpanningSubgraph {G : Graph α β} {G' : Graph α' β'}
    (Φ : G.Iso G') (H : Graph α β) : mapSpanningSubgraph Φ H ≤s G' :=
  G'.deleteEdges_isSpanningSubgraph _

/-- The vertex set of `mapSpanningSubgraph Φ H` equals `V(G')`. -/
@[simp, grind =] theorem vertexSet_mapSpanningSubgraph {G : Graph α β} {G' : Graph α' β'}
    (Φ : G.Iso G') (H : Graph α β) : V(mapSpanningSubgraph Φ H) = V(G') :=
  vertexSet_deleteEdges _ _

/-- The edge set of `mapSpanningSubgraph Φ H` equals `Φ.mapEdgeSet E(H)`. -/
@[simp, grind =] theorem edgeSet_mapSpanningSubgraph {G : Graph α β} {G' : Graph α' β'}
    (Φ : G.Iso G') (H : Graph α β) : E(mapSpanningSubgraph Φ H) = Φ.mapEdgeSet E(H) :=
  edgeSet_deleteEdges_sdiff (Φ.mapEdgeSet_subset_edgeSet E(H))

/-- Link characterization for `mapSpanningSubgraph Φ H`. -/
@[simp, grind =] theorem mapSpanningSubgraph_isLink {G : Graph α β} {G' : Graph α' β'}
    (Φ : G.Iso G') (H : Graph α β) {e' : β'} {x' y' : α'} :
    (mapSpanningSubgraph Φ H).IsLink e' x' y' ↔ G'.IsLink e' x' y' ∧ e' ∈ Φ.mapEdgeSet E(H) :=
  deleteEdges_sdiff_isLink

/-- Canonical multigraph isomorphism `H.Iso (mapSpanningSubgraph Φ H)` induced by restricting
`Φ : G.Iso G'` to any spanning subgraph `H ≤s G`. -/
noncomputable def spanningSubgraphIso {G H : Graph α β} {G' : Graph α' β'} (Φ : G.Iso G')
    (hH : H ≤s G) : H.Iso (mapSpanningSubgraph Φ H) where
  vertexEquiv :=
    (Equiv.subtypeEquivRight fun _ ↦ by rw [hH.vertexSet_eq]).trans
      (Φ.vertexEquiv.trans
        (Equiv.subtypeEquivRight fun _ ↦ by rw [vertexSet_mapSpanningSubgraph Φ H]))
  edgeEquiv :=
    { toFun := fun e ↦
        ⟨(Φ.edgeEquiv ⟨e.val, hH.le.edgeSet_mono e.property⟩).val, by
          rw [edgeSet_mapSpanningSubgraph]
          exact (Φ.mem_mapEdgeSet_iff E(H) (Φ.edgeEquiv ⟨e.val, hH.le.edgeSet_mono e.property⟩)).mpr
            (by simp)⟩
      invFun := fun e' ↦
        have heG' : e'.val ∈ E(G') := Φ.mapEdgeSet_subset_edgeSet E(H)
          (by rw [← edgeSet_mapSpanningSubgraph Φ H]; exact e'.property)
        ⟨(Φ.edgeEquiv.symm ⟨e'.val, heG'⟩).val,
          (Φ.mem_mapEdgeSet_iff E(H) ⟨e'.val, heG'⟩).mp
            (by rw [← edgeSet_mapSpanningSubgraph Φ H]; exact e'.property)⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  map_isLink_iff e x y := by
    change (mapSpanningSubgraph Φ H).IsLink
        (Φ.edgeEquiv ⟨e.val, hH.le.edgeSet_mono e.property⟩).val
        (Φ.vertexEquiv ⟨x.val, hH.le.vertexSet_mono x.property⟩).val
        (Φ.vertexEquiv ⟨y.val, hH.le.vertexSet_mono y.property⟩).val ↔ H.IsLink e.val x.val y.val
    rw [mapSpanningSubgraph_isLink]
    have hmem : (Φ.edgeEquiv ⟨e.val, hH.le.edgeSet_mono e.property⟩ : β') ∈ Φ.mapEdgeSet E(H) :=
      (Φ.mem_mapEdgeSet_iff E(H) (Φ.edgeEquiv ⟨e.val, hH.le.edgeSet_mono e.property⟩)).mpr (by simp)
    have hlinkG := Φ.map_isLink_iff ⟨e.val, hH.le.edgeSet_mono e.property⟩
      ⟨x.val, hH.le.vertexSet_mono x.property⟩ ⟨y.val, hH.le.vertexSet_mono y.property⟩
    exact ⟨fun ⟨hl', _⟩ ↦ (hH.le.isLink_iff e.property).mpr (hlinkG.mp hl'),
      fun hl ↦ ⟨hlinkG.mpr (hl.mono hH.le), hmem⟩⟩

/-- Underlying vertex evaluation of `spanningSubgraphIso Φ hH`. -/
@[simp, grind =]
theorem spanningSubgraphIso_vertexEquiv_apply {G H : Graph α β} {G' : Graph α' β'}
    (Φ : G.Iso G') (hH : H ≤s G) (x : V(H)) :
    ((spanningSubgraphIso Φ hH).vertexEquiv x : α') =
      Φ.vertexEquiv ⟨x.val, hH.le.vertexSet_mono x.property⟩ := (rfl)

/-- Underlying edge evaluation of `spanningSubgraphIso Φ hH`. -/
@[simp, grind =]
theorem spanningSubgraphIso_edgeEquiv_apply {G H : Graph α β} {G' : Graph α' β'}
    (Φ : G.Iso G') (hH : H ≤s G) (e : E(H)) :
    ((spanningSubgraphIso Φ hH).edgeEquiv e : β') =
      Φ.edgeEquiv ⟨e.val, hH.le.edgeSet_mono e.property⟩ := (rfl)

/-- Pulling back a spanning subgraph `H' ≤s G'` along `Φ : G.Iso G'` yields a spanning subgraph
`H ≤s G` isomorphic to `H'`. -/
theorem exists_isSpanningSubgraph_iso {G : Graph α β} {G' : Graph α' β'} (Φ : G.Iso G')
    {H' : Graph α' β'} (hH' : H' ≤s G') :
    ∃ H : Graph α β, H ≤s G ∧ Nonempty (H.Iso H') :=
  ⟨mapSpanningSubgraph Φ.symm H', mapSpanningSubgraph_isSpanningSubgraph Φ.symm H',
    ⟨(spanningSubgraphIso Φ.symm hH').symm⟩⟩

end Iso

end IsoTransport

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete `[Nontrivial]` separation witness for `Graph.Simple` on `Fin 2`: the multigraph
embedding `Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))` is simple, whereas the `3`-edge dipole
`Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))` has parallel edges and is not simple. -/
theorem simple_ofSimpleGraph_and_not_simple_banana_fin_two_three :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).Simple ∧
      ¬ (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).Simple := by
  refine ⟨inferInstance, fun hS ↦ ?_⟩
  have h0 : (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).IsLink 0 0 1 := by simp
  have h1 : (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).IsLink 1 0 1 := by simp
  exact absurd (hS.eq_of_isLink h0 h1) (by decide)

/- Concrete `[Nontrivial]` witness for `PaperLib.Graph.Iso.mapSpanningSubgraph` and
`PaperLib.Graph.Iso.spanningSubgraphIso` on `K_2^3 = Graph.banana (0 : Fin 2) 1 Set.univ`:
permuting parallel edges `(0 : Fin 3)` and `1` transports `H = K_2^3.deleteEdges {0} ≤s K_2^3`
to a distinct isomorphic spanning subgraph `mapSpanningSubgraph Φ H ≠ H`. -/
example :
    let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
    let H := G.deleteEdges {(0 : Fin 3)}
    ∃ Φ : G.Iso G, Iso.mapSpanningSubgraph Φ H ≤s G ∧ Iso.mapSpanningSubgraph Φ H ≠ H ∧
      Nonempty (H.Iso (Iso.mapSpanningSubgraph Φ H)) := by
  dsimp only
  let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
  let H := G.deleteEdges {(0 : Fin 3)}
  let Φ : G.Iso G :=
    { vertexEquiv := Equiv.refl V(G)
      edgeEquiv := Equiv.subtypeEquiv (Equiv.swap (0 : Fin 3) 1) fun _ ↦ by simp [G]
      map_isLink_iff := fun _ _ _ ↦ by simp [G] }
  refine ⟨Φ, Iso.mapSpanningSubgraph_isSpanningSubgraph Φ H, fun heq ↦ ?_,
    ⟨Iso.spanningSubgraphIso Φ (G.deleteEdges_isSpanningSubgraph {(0 : Fin 3)})⟩⟩
  have hmem0 : (0 : Fin 3) ∈ E(Iso.mapSpanningSubgraph Φ H) := by
    rw [Iso.edgeSet_mapSpanningSubgraph]
    refine (Φ.mem_mapEdgeSet_iff E(H) ⟨0, by simp [G]⟩).mpr ?_
    change Equiv.swap (0 : Fin 3) 1 0 ∈ E(H)
    simp [H, G]
  rw [heq] at hmem0
  exact (by simp [H] : (0 : Fin 3) ∉ E(H)) hmem0

end PaperLib.Graph
