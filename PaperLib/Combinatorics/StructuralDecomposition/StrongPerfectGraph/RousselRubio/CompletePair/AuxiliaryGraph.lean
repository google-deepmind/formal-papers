/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AdjoinVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedMap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.RestrictTo
import Mathlib.Tactic.TypeStar

/-!
# The auxiliary graph for a complete pair

Let `X` and `Y` be anticonnected sets complete to each other, and let `P` be a path. To study `P`,
delete all vertices outside `V(P) ∪ X` and add one new vertex, which stands for `Y`. Its neighbours
are the vertices of `X` and one or both ends of `P`. This file defines the new graph and compares
its paths and its `X`-complete vertices with those of `G`.

## Main definitions

* `completePairRestrict`: the graph `G` with only the vertices of `V(P) ∪ X` kept
* `completePairAuxGraph`: the kept graph with the new vertex

## Main results

* `IsPathFrom.of_auxGraph`: paths that avoid the new vertex are paths of `G`
* `IsPathFrom.auxGraph_map`: `P` is a path of the new graph
* `vertexComplete_auxGraph_some_iff`, `vertexComplete_auxGraph_none`: the `X`-complete vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The graph `G` with only the vertices of `V(P) ∪ X` kept and all others isolated. -/
@[expose] def completePairRestrict (G : SimpleGraph V) (p : List V) (X : Set V) : SimpleGraph V :=
  (G.induce ({w | w ∈ p} ∪ X)).spanningCoe

/-- The graph `completePairRestrict G p X` with one new vertex, adjacent exactly to `S`. -/
@[expose] def completePairAuxGraph (G : SimpleGraph V) (p : List V) (X S : Set V) :
    SimpleGraph (Option V) :=
  (completePairRestrict G p X).attachCliqueGraph S

/-- Two old vertices are adjacent in the auxiliary graph if and only if they are adjacent in `G` and
both are kept. -/
theorem completePairAuxGraph_adj_some_some {G : SimpleGraph V} {p : List V} {X S : Set V}
    (a b : V) : (completePairAuxGraph G p X S).Adj (some a) (some b) ↔
      (G.Adj a b ∧ (a ∈ p ∨ a ∈ X) ∧ (b ∈ p ∨ b ∈ X)) :=
  spanningCoe_induce_adj

/-- The new vertex is adjacent to an old vertex if and only if that vertex lies in `S`. -/
theorem completePairAuxGraph_adj_none_some {G : SimpleGraph V} {p : List V} {X S : Set V} (a : V) :
    (completePairAuxGraph G p X S).Adj none (some a) ↔ a ∈ S := Iff.rfl

variable {G : SimpleGraph V} {p : List V} {X S : Set V}

/-- A path of the auxiliary graph that avoids the new vertex and has at least two vertices is a path
of `G`. -/
theorem IsPathFrom.of_auxGraph {q : List V} {u v : V}
    (hq : IsPathFrom (completePairAuxGraph G p X S) (q.map some) (some u) (some v))
    (hlen : 2 ≤ q.length) : IsPathFrom G q u v :=
  have hq' : IsPathFrom (completePairRestrict G p X) q u v :=
    (isPathFrom_map_some (completePairRestrict G p X) S q u v).mpr hq
  (isPathFrom_iff_of_subset (hq'.isPathList.mem_of_restrict hlen)).mp hq'

/-- The path `P` is also a path of the auxiliary graph. -/
theorem IsPathFrom.auxGraph_map {u v : V} (hp : IsPathFrom G p u v) :
    IsPathFrom (completePairAuxGraph G p X S) (p.map some) (some u) (some v) :=
  (isPathFrom_map_some (completePairRestrict G p X) S p u v).mp
    ((isPathFrom_iff_of_subset fun _ hz => Or.inl hz).mpr hp)

/-- A vertex of `P` is complete to `X` in the auxiliary graph exactly when it is complete to `X`
in `G`. -/
theorem vertexComplete_auxGraph_some_iff {w : V} (hw : w ∈ p) :
    VertexComplete (completePairAuxGraph G p X S) (some w) (some '' X) ↔ VertexComplete G w X :=
  Set.forall_mem_image.trans (forall₂_congr fun x hx =>
    (completePairAuxGraph_adj_some_some w x).trans
      ⟨fun h => h.1, fun h => ⟨h, Or.inl hw, Or.inr hx⟩⟩)

/-- If `X ⊆ S`, then the new vertex is complete to `X`. -/
theorem vertexComplete_auxGraph_none (hXS : X ⊆ S) :
    VertexComplete (completePairAuxGraph G p X S) none (some '' X) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (completePairAuxGraph_adj_none_some x).mpr (hXS hx)

/-- If `X` is anticonnected in `G`, then it is anticonnected in the auxiliary graph. -/
theorem AnticonnectedSet.auxGraph (hX : AnticonnectedSet G X) :
    AnticonnectedSet (completePairAuxGraph G p X S) (some '' X) :=
  (anticonnectedSet_map_iff (SimpleGraph.attachCliqueGraphSomeEmbedding _ S)).mpr
    ((anticonnectedSet_spanningCoe_induce fun _ hz => Or.inr hz).mpr hX)

end PaperLib.PerfectGraph
