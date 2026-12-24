/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic.TypeStar

/-!
# Appearances of a graph as a line graph

Let `J` be a graph. An appearance of `J` in `G` is a bipartite subdivision `H` of `J` together with
a set `K` of vertices of `G` such that the line graph of `H` is isomorphic to the subgraph of `G`
induced on `K`. The vertices of the line graph are the edges of `H`, so the isomorphism matches
edges of `H` with vertices of `K`. This file defines appearances and degenerate appearances,
`J`-enlargements, attachments, and the sets of edges of `H` that saturate the line graph or are
local. A vertex outside `K` is major if the edges of `H` that match its neighbours saturate the line
graph.

## Main definitions

* `IsAttachment`: a vertex of `K` with a neighbour in `F`
* `attachments`: the set of attachments of `F` in `K`
* `IsAppearance`: an appearance of `J` in `G`
* `Appears`: `J` has an appearance in `G`
* `DegenerateK4Appearance`: degenerate line graphs of subdivisions of `K₄`
* `DegenerateAppearance`: degenerate appearances
* `NondegenerateAppearance`: appearances that are not degenerate
* `IsJEnlargement`: 3-connected graphs with a proper subdivision of `J` inside
* `SaturatesLineGraph`: sets of edges that miss at most one edge at each branch-vertex
* `LocalForLineGraph`: sets of edges at one branch-vertex or on one branch
* `MajorForLineGraph`: major vertices for an appearance

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The vertex `v` is an attachment of `F` in `K`: it lies in `K` and has a neighbour in `F`. -/
@[expose] def IsAttachment {V : Type*} (G : SimpleGraph V) (F K : Set V) (v : V) : Prop :=
  v ∈ K ∧ ∃ f ∈ F, G.Adj v f

/-- The set of attachments of `F` in `K`: the vertices of `K` with a neighbour in `F`. -/
@[expose] def attachments {V : Type*} (G : SimpleGraph V) (F K : Set V) : Set V :=
  {v : V | IsAttachment G F K v}

/-- The pair `(H, K)` is an appearance of `J` in `G`: `H` is a bipartite subdivision of `J`, and the
line graph of `H` is isomorphic to the subgraph of `G` induced on `K`. -/
structure IsAppearance {V U W : Type*} (G : SimpleGraph V) (J : SimpleGraph U) (H : SimpleGraph W)
    (K : Set V) : Prop where
  /-- `H` is a bipartite subdivision of `J`. -/
  isBipartiteSubdivision : IsBipartiteSubdivision J H
  /-- The line graph of `H` is isomorphic to the subgraph of `G` induced on `K`. -/
  nonempty_iso : Nonempty (H.lineGraph ≃g G.induce K)

/-- The graph `J` appears in `G`: some bipartite subdivision of `J` on a finite vertex type gives an
appearance of `J` in `G`. -/
@[expose] def Appears {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V), IsAppearance G J H K

/-- For a bipartite subdivision `H` of `K₄`, the line graph of `H` is degenerate: some cycle of
length four in `H` contains every branch-vertex of `H`. -/
@[expose] def DegenerateK4Appearance {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ a b c d : W,
    [a, b, c, d].Nodup ∧
    H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a ∧
    branchVertices H ⊆ ({a, b, c, d} : Set W)

/-- The appearance given by `H` is degenerate. If `J` is isomorphic to `K₄`, this means that the
line graph of `H` is degenerate as for `K₄`. If `J` is not isomorphic to `K₄`, it means that `J` and
`H` are both isomorphic to `K₃,₃`. -/
@[expose] def DegenerateAppearance {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) : Prop :=
  (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ DegenerateK4Appearance H) ∨
  (¬ Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧
    Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
    Nonempty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)))

/-- The appearance given by `H` is not degenerate. -/
@[expose]
def NondegenerateAppearance {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) : Prop :=
  ¬ DegenerateAppearance J H

/-- The graph `J'` is a `J`-enlargement: `J'` is 3-connected, and some proper subgraph of `J'` is
isomorphic to a subdivision of `J`. -/
@[expose] def IsJEnlargement {U U' : Type*} (J : SimpleGraph U) (J' : SimpleGraph U') :
    Prop :=
  IsKConnected J' 3 ∧
    ∃ S : J'.Subgraph, S ≠ ⊤ ∧
      ∃ (n : ℕ) (D : SimpleGraph (Fin n)), IsSubdivision J D ∧ Nonempty (S.coe ≃g D)

/-- The set `X` of edges of `H` saturates the line graph of `H`: at every branch-vertex of `H`, at
most one incident edge lies outside `X`. -/
@[expose] def SaturatesLineGraph {W : Type*} (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  ∀ v ∈ branchVertices H, (H.incidenceSet v \ X).Subsingleton

/-- The set `X` of edges of `H` is local: it lies inside the set of edges at some branch-vertex, or
inside the edge set of some branch of `H`. -/
@[expose] def LocalForLineGraph {W : Type*} (H : SimpleGraph W) (X : Set (Sym2 W)) : Prop :=
  (∃ v ∈ branchVertices H, X ⊆ H.incidenceSet v) ∨
  (∃ q : List W, IsBranch H q ∧ X ⊆ trackEdges q)

/-- The vertex `v` is major for the appearance given by `φ`: it lies outside `K`, and the edges of
`H` that `φ` sends to neighbours of `v` saturate the line graph of `H`. -/
@[expose] def MajorForLineGraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (v : V) : Prop :=
  v ∉ K ∧
    SaturatesLineGraph H {e : Sym2 W | ∃ he : e ∈ H.edgeSet, G.Adj v (↑(φ ⟨e, he⟩) : V)}

/-- The union of the vertex sets of the chosen rungs `R u v`, over all edges `uv` of `J`. This is
the set on which a choice of rungs forms a line graph. -/
@[expose] def rungUnion {V : Type*} {U : Type*} (J : SimpleGraph U) (R : U → U → List V) : Set V :=
  ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}

/-- Every vertex of an appearance of `H` is the image of an edge of `H`. -/
theorem exists_edge {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {x : V} (hx : x ∈ K) :
    ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), x = (φ ⟨e, he⟩ : V) := by
  refine ⟨(φ.symm ⟨x, hx⟩).val, (φ.symm ⟨x, hx⟩).property, ?_⟩
  exact (congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)).symm

end PaperLib.PerfectGraph
