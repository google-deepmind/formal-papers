module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Removable Trees in `k`-Vertex-Connected Graphs: Copy Edge Sets, Base Cases, and Sharpness

This module provides the edge-set API for simple-graph copies together with base-case and
sharpness results for connectivity-preserving tree removal, all proved unconditionally under
standard Lean axioms:

1. **Copy edge sets**:
   - `PaperLib.SimpleGraph.Copy.edgeSet`: the edge set `Sym2.map f '' H.edgeSet` in `G` of a copy
     `f: H.Copy G`.
   - Equivalence with `f.toSubgraph.edgeSet`, membership characterizations, containment in
     `G.edgeSet`, and cardinality preservation (`ncard` and `Finset.card`).
2. **Base cases and sharpness counterexamples**:
   - `PaperLib.SimpleGraph.exists_copy_isVertexConnected_deleteEdges_of_card_eq_one`: one-vertex
     graphs (`Fintype.card W = 1`) embed trivially with empty edge deletion, preserving
     `k`-vertex-connectivity.
   - `PaperLib.SimpleGraph.exists_copy_isVertexConnected_deleteEdges_top` and
     `PaperLib.SimpleGraph.isVertexConnected_deleteEdges_top_of_isTree`: for every finite tree `T`
     with `t` edges, deleting a copy of `T` from the complete graph on `k + t + 1` vertices
     (minimum degree `k + t`) preserves `k`-vertex-connectivity.
   - `PaperLib.SimpleGraph.exists_not_isVertexConnected_deleteEdges_star`: sharpness of the degree
     bound `k + t`, shown on the `k`-vertex-connected `(k + t - 1)`-regular complete graph on
     `k + t` vertices by deleting any copy of the star on `t + 1` vertices (`k ≥ 1`, `t ≥ 1`).
   - `PaperLib.SimpleGraph.exists_not_isVertexConnected_deleteEdges_disjoint_cliques`: sharpness of
     the `k`-vertex-connectivity hypothesis, shown on the disjoint union of two cliques of order
     `k + t + 1` (minimum degree `k + t`, disconnected for `k ≥ 1`).

## Main declarations

* `PaperLib.SimpleGraph.Copy.edgeSet`, `PaperLib.SimpleGraph.Copy.edgeSet_def`,
  `PaperLib.SimpleGraph.Copy.mem_edgeSet_iff`, `PaperLib.SimpleGraph.Copy.map_mem_edgeSet_iff`,
  `PaperLib.SimpleGraph.Copy.mk_mem_edgeSet_iff`, `PaperLib.SimpleGraph.Copy.toSubgraph_edgeSet`,
  `PaperLib.SimpleGraph.Copy.edgeSet_subset`, `PaperLib.SimpleGraph.Copy.ncard_edgeSet`,
  `PaperLib.SimpleGraph.Copy.coe_image_edgeFinset`,
  `PaperLib.SimpleGraph.Copy.card_image_edgeFinset`
* `PaperLib.SimpleGraph.exists_copy_isVertexConnected_deleteEdges_of_card_eq_one`,
  `PaperLib.SimpleGraph.exists_copy_isVertexConnected_deleteEdges_top`,
  `PaperLib.SimpleGraph.isVertexConnected_deleteEdges_top_of_isTree`,
  `PaperLib.SimpleGraph.exists_not_isVertexConnected_deleteEdges_star`,
  `PaperLib.SimpleGraph.exists_not_isVertexConnected_deleteEdges_disjoint_cliques`

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2008.
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017.
* W. T. Tutte, *Connectivity in Graphs*, University of Toronto Press, 1966.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset

/-! ### Edge sets of graph copies -/

section CopyEdgeSet

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The edge set in `G` of a copy `f : H.Copy G`, namely the image of `H.edgeSet` under
`Sym2.map f`. -/
@[expose]
def Copy.edgeSet (f : H.Copy G) : Set (Sym2 V) :=
  Sym2.map f '' H.edgeSet

/-- Definitional expansion of `PaperLib.SimpleGraph.Copy.edgeSet`. -/
theorem Copy.edgeSet_def (f : H.Copy G) : Copy.edgeSet f = Sym2.map f '' H.edgeSet :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.Copy.edgeSet`. -/
theorem Copy.mem_edgeSet_iff (f : H.Copy G) {e : Sym2 V} :
    e ∈ Copy.edgeSet f ↔ ∃ e' ∈ H.edgeSet, Sym2.map f e' = e :=
  Iff.rfl

/-- An image edge `Sym2.map f e` belongs to `Copy.edgeSet f` if and only if `e` is an edge of
`H`. -/
@[simp]
theorem Copy.map_mem_edgeSet_iff (f : H.Copy G) {e : Sym2 W} :
    Sym2.map f e ∈ Copy.edgeSet f ↔ e ∈ H.edgeSet :=
  (Sym2.map.injective f.injective).mem_set_image

/-- A pair `s(f x, f y)` belongs to `Copy.edgeSet f` if and only if `x` and `y` are adjacent in
`H`. -/
@[simp]
theorem Copy.mk_mem_edgeSet_iff (f : H.Copy G) {x y : W} :
    s(f x, f y) ∈ Copy.edgeSet f ↔ H.Adj x y := by
  simpa [Sym2.map_mk] using Copy.map_mem_edgeSet_iff f (e := s(x, y))

/-- The edge set of `f.toSubgraph` coincides with `Copy.edgeSet f` (and hence with
`Sym2.map f '' H.edgeSet`). -/
theorem Copy.toSubgraph_edgeSet (f : H.Copy G) : f.toSubgraph.edgeSet = Copy.edgeSet f := by
  simp [Copy.toSubgraph, Copy.edgeSet]

/-- Every edge of a copy `f : H.Copy G` is an edge of `G`. -/
theorem Copy.edgeSet_subset (f : H.Copy G) : Copy.edgeSet f ⊆ G.edgeSet :=
  f.toHom.image_edgeSet_subset

/-- A copy preserves the `Set.ncard` edge count. -/
theorem Copy.ncard_edgeSet (f : H.Copy G) : (Copy.edgeSet f).ncard = H.edgeSet.ncard :=
  Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)

/-- As a set, the image of `H.edgeFinset` under `Sym2.map f` equals `Copy.edgeSet f`. -/
theorem Copy.coe_image_edgeFinset [Fintype H.edgeSet] [DecidableEq V] (f : H.Copy G) :
    ((H.edgeFinset.image (Sym2.map f) : Finset (Sym2 V)) : Set (Sym2 V)) = Copy.edgeSet f := by
  simp [Copy.edgeSet]

/-- The image of `H.edgeFinset` under `Sym2.map f` has the same cardinality as `H.edgeFinset`. -/
theorem Copy.card_image_edgeFinset [Fintype H.edgeSet] [DecidableEq V] (f : H.Copy G) :
    #(H.edgeFinset.image (Sym2.map f)) = #H.edgeFinset :=
  Finset.card_image_of_injective _ (Sym2.map.injective f.injective)

end CopyEdgeSet

/-! ### Base cases and sharpness counterexamples (under standard Lean axioms) -/

section BaseAndSharpness

/-- One-vertex base case: any `k`-vertex-connected graph `G` admits a copy of any `1`-vertex graph
`T` whose edge deletion (empty) preserves `k`-vertex-connectivity. -/
theorem exists_copy_isVertexConnected_deleteEdges_of_card_eq_one
    {V W : Type*} [Fintype W] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) (T : SimpleGraph W) (hW : Fintype.card W = 1) :
    ∃ f : T.Copy G, (G.deleteEdges (Sym2.map f '' T.edgeSet)).IsVertexConnected k := by
  have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hW.le
  obtain ⟨v₀⟩ := hG.nonempty
  refine ⟨⟨⟨fun _ ↦ v₀, fun {x y} hadj ↦ absurd (Subsingleton.elim x y) hadj.ne⟩,
    Function.injective_of_subsingleton _⟩, ?_⟩
  have hTbot : T = ⊥ := Subsingleton.elim _ _
  simpa [hTbot] using hG

/-- Complete-graph base case: any graph `T` on at most `t + 1` vertices embeds into the complete
graph `⊤` on `Fin (k + t + 1)` so that deleting the copy's edges preserves
`k`-vertex-connectivity. -/
theorem exists_copy_isVertexConnected_deleteEdges_top {W : Type*} [Fintype W]
    (k t : ℕ) (T : SimpleGraph W) (hW : Fintype.card W ≤ t + 1) :
    ∃ f : T.Copy (⊤ : SimpleGraph (Fin (k + t + 1))),
      ((⊤ : SimpleGraph (Fin (k + t + 1))).deleteEdges
        (Sym2.map f '' T.edgeSet)).IsVertexConnected k := by
  let e : W ↪ Fin (k + t + 1) :=
    (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb (by omega))
  let f : T.Copy (⊤ : SimpleGraph (Fin (k + t + 1))) :=
    ⟨⟨e, fun {x y} hadj ↦ (top_adj _ _).2 (e.injective.ne hadj.ne)⟩, e.injective⟩
  refine ⟨f, isVertexConnected_iff.2 ⟨?_, fun s hs ↦ ?_⟩⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by omega : k + 1 ≤ k + t + 1)
  · classical
    -- There are `k` vertices in `Fin (k + t + 1)` outside the image of `f`, so at least one such
    -- vertex `z` survives the deletion of `s` (since `s.encard < k`) and stays adjacent to all
    -- other surviving vertices.
    let outside : Finset (Fin (k + t + 1)) :=
      Finset.univ.map ⟨fun i : Fin k ↦ ⟨t + 1 + i.val, by omega⟩,
        fun a b h ↦ Fin.ext (by simpa using Fin.ext_iff.1 h)⟩
    have hcard_out : outside.card = k := by simp [outside]
    have hnot : ∃ z ∈ outside, z ∉ s := by
      by_contra! hsub
      have hle : (outside : Set (Fin (k + t + 1))).encard ≤ s.encard :=
        Set.encard_le_encard hsub
      rw [Set.encard_coe_eq_coe_finsetCard, hcard_out] at hle
      exact (hle.trans_lt hs).false
    obtain ⟨z, hz_out, hz_s⟩ := hnot
    have hz_ge : t + 1 ≤ z.val := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hz_out
      exact Nat.le_add_right (t + 1) i.val
    have hz_not_mem_edge : ∀ e' ∈ Sym2.map f '' T.edgeSet, z ∉ e' := by
      rintro _ ⟨e', -, rfl⟩ hz_mem
      obtain ⟨w, -, hw⟩ := Sym2.mem_map.1 hz_mem
      have hlt : (f w).val < t + 1 := by
        simpa [f, e] using ((Fintype.equivFin W) w).isLt.trans_le hW
      rw [hw] at hlt
      omega
    intro x y
    have hadj_z : ∀ u : ↑(sᶜ : Set (Fin (k + t + 1))),
        (((⊤ : SimpleGraph (Fin (k + t + 1))).deleteEdges
          (Sym2.map f '' T.edgeSet)).induce sᶜ).Reachable u ⟨z, hz_s⟩ := by
      intro u
      obtain rfl | hne := eq_or_ne u.val z
      · exact .rfl
      · refine Adj.reachable ?_
        simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj, top_adj, ne_eq, hne,
          not_false_eq_true, true_and]
        exact fun hmem ↦ hz_not_mem_edge _ hmem (Sym2.mem_mk_right _ _)
    exact (hadj_z x).trans (hadj_z y).symm

/-- Complete-graph base case specialized to a finite tree `T`: deleting a copy of `T` from the
complete graph on `k + #T.edgeFinset + 1` vertices (which has minimum degree `k + #T.edgeFinset`)
preserves `k`-vertex-connectivity. -/
theorem isVertexConnected_deleteEdges_top_of_isTree {W : Type*} [Finite W]
    (k : ℕ) (T : SimpleGraph W) [Fintype T.edgeSet] (hT : T.IsTree) :
    ∃ f : T.Copy (⊤ : SimpleGraph (Fin (k + #T.edgeFinset + 1))),
      ((⊤ : SimpleGraph (Fin (k + #T.edgeFinset + 1))).deleteEdges
        (Sym2.map f '' T.edgeSet)).IsVertexConnected k :=
  have := Fintype.ofFinite W
  exists_copy_isVertexConnected_deleteEdges_top k #T.edgeFinset T hT.card_edgeFinset.symm.le

/-- **Degree sharpness counterexample**: for all `k ≥ 1` and `t ≥ 1`, the complete graph on
`k + t` vertices is `k`-vertex-connected and `(k + t - 1)`-regular, yet deleting the edges of any
copy of the `t`-edge star `K_{1,t}` drops the center's degree below `k` and destroys
`k`-vertex-connectivity. -/
theorem exists_not_isVertexConnected_deleteEdges_star {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ (G : SimpleGraph (Fin (k + t))) (T : SimpleGraph (Fin (t + 1))),
      G.IsVertexConnected k ∧
        (∀ [DecidableRel G.Adj] (v : Fin (k + t)), G.degree v = k + t - 1) ∧
        T.IsTree ∧ ∀ f : T.Copy G,
          ¬ (G.deleteEdges (Sym2.map f '' T.edgeSet)).IsVertexConnected k := by
  classical
  refine ⟨⊤, starGraph (0 : Fin (t + 1)), ?_,
    fun v ↦ by convert complete_graph_degree v; simp, isTree_starGraph 0, fun f hconn ↦ ?_⟩
  · rw [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by omega : k + 1 ≤ k + t)
  · -- Deleting all `t` star edges incident to `f 0` reduces its degree to at most
    -- `(k + t - 1) - t = k - 1`, contradicting `k`-vertex-connectivity.
    let H := (⊤ : SimpleGraph (Fin (k + t))).deleteEdges
      (Sym2.map f '' (starGraph (0 : Fin (t + 1))).edgeSet)
    let deletedNbrs : Finset (Fin (k + t)) := (Finset.univ.erase (0 : Fin (t + 1))).image f
    have hdisj : Disjoint (H.neighborFinset (f 0)) deletedNbrs := by
      rw [Finset.disjoint_left]
      intro w hw hwdel
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hwdel
      have hi0 : (0 : Fin (t + 1)) ≠ i := (Finset.mem_erase.1 hi).1.symm
      rw [mem_neighborFinset, deleteEdges_adj] at hw
      exact hw.2 ⟨s(0, i), (starGraph_adj_center_iff.2 hi0), by simp [Sym2.map_mk]⟩
    have hsub_compl : deletedNbrs ⊆ (Finset.univ : Finset (Fin (k + t))) \ {f 0} := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
        Finset.mem_singleton.not.2 ((show Function.Injective f from f.injective).ne
          (Finset.mem_erase.1 hi).1)⟩
    have hnbr_sub : H.neighborFinset (f 0) ⊆
        ((Finset.univ : Finset (Fin (k + t))) \ {f 0}) \ deletedNbrs :=
      Finset.subset_sdiff.2 ⟨fun w hw ↦ Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
        by simp [((mem_neighborFinset _ _ _).1 hw).ne']⟩, hdisj⟩
    have hcard_del : deletedNbrs.card = t := by
      dsimp [deletedNbrs]
      rw [Finset.card_image_of_injective _ (show Function.Injective f from f.injective),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    have hdeg_le : H.degree (f 0) ≤ k - 1 := by
      calc
        H.degree (f 0) = #(H.neighborFinset (f 0)) := rfl
        _ ≤ #(((Finset.univ : Finset (Fin (k + t))) \ {f 0}) \ deletedNbrs) :=
          Finset.card_le_card hnbr_sub
        _ = (k + t - 1) - t := by
          rw [Finset.card_sdiff_of_subset hsub_compl, Finset.card_sdiff_of_subset (by simp),
            Finset.card_univ, Finset.card_singleton, Fintype.card_fin, hcard_del]
        _ = k - 1 := by omega
    have : Nontrivial (Fin (k + t)) := Fin.nontrivial_iff_two_le.2 (by omega)
    have hle : (k : ℕ∞) ≤ H.degree (f 0) := hconn.isEdgeConnected.le_degree
    have hle_nat : k ≤ H.degree (f 0) := by exact_mod_cast hle
    omega

/-- **Connectivity sharpness counterexample**: for all `k ≥ 1` and `t : ℕ`, the disjoint union
of two cliques of order `k + t + 1` has every vertex of degree `k + t`, yet no tree removal can
yield a `k`-vertex-connected graph because the ambient graph is disconnected. -/
theorem exists_not_isVertexConnected_deleteEdges_disjoint_cliques
    {k t : ℕ} (hk : 1 ≤ k) :
    ∃ (G : SimpleGraph (Fin 2 × Fin (k + t + 1))) (T : SimpleGraph (Fin (t + 1))),
      (∀ [DecidableRel G.Adj] (v : Fin 2 × Fin (k + t + 1)), G.degree v = k + t) ∧ T.IsTree ∧
        ∀ f : T.Copy G,
          ¬ (G.deleteEdges (Sym2.map f '' T.edgeSet)).IsVertexConnected k := by
  classical
  let G : SimpleGraph (Fin 2 × Fin (k + t + 1)) :=
    { Adj := fun u v ↦ u.1 = v.1 ∧ u.2 ≠ v.2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  refine ⟨G, starGraph (0 : Fin (t + 1)), fun v ↦ ?_, isTree_starGraph 0, fun f hconn ↦ ?_⟩
  · have hnbr : G.neighborFinset v =
        (Finset.univ.erase v.2).map ⟨fun j ↦ (v.1, j), fun _ _ h ↦ by simpa using h⟩ := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
        and_true, G]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨w.2, h2.symm, Prod.ext h1 rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨rfl, hj.symm⟩
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ v.2), Finset.card_fin, Nat.add_sub_cancel]
  · have hconn' :
        (G.deleteEdges (Sym2.map f '' (starGraph (0 : Fin (t + 1))).edgeSet)).Connected :=
      hconn.connected (Nat.cast_ne_zero.2 (by omega))
    obtain ⟨p⟩ := hconn'.preconnected (0, 0) (1, 0)
    have hfst : ∀ {a b : Fin 2 × Fin (k + t + 1)}
        (q : (G.deleteEdges (Sym2.map f '' (starGraph (0 : Fin (t + 1))).edgeSet)).Walk a b),
        a.1 = b.1 := by
      intro a b q
      induction q with
      | nil => rfl
      | @cons u v w huv _ ih => exact ((deleteEdges_adj.1 huv).1.1).trans ih
    have h01 : (0 : Fin 2) = 1 := hfst p
    exact absurd h01 (by decide)

end BaseAndSharpness

end PaperLib.SimpleGraph
