/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedMap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedWalk
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# Extracting a path from a connected set

Paths are induced paths, while connectivity only gives a walk. A shortest walk between two vertices
of a connected set is an induced path. So a connected set contains a path between any two of its
vertices, and an anticonnected set contains an antipath. This file also shows that the vertices of a
path form a connected set.

## Main results

* `ReachableIn.exists_isPathFrom`, `ConnectedSet.exists_isPathFrom`: a path in a set that joins two
  vertices, or in a connected set
* `AnticonnectedSet.exists_isAntipathFrom`: an antipath in an anticonnected set
* `ConnectedSet.exists_path_interior_in_of_union`, `AnticonnectedSet.exists_antipath_interior_in`: a
  path and an antipath with interior in a given set
* `AnticonnectedSet.exists_antipath_from_mem`: an antipath from a member of an anticonnected set
* `IsPathList.connectedSet_setOf_mem`: the vertex set of a path is connected

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `u` and `v` reach each other inside `S`, then there is a path from `u` to `v` with all
vertices in `S`. -/
theorem ReachableIn.exists_isPathFrom {S : Set V} {u v : V} (h : ReachableIn G S u v) :
    ∃ p : List V, IsPathFrom G p u v ∧ ∀ z ∈ p, z ∈ S := by
  -- a shortest walk of `G.induce S` is an induced path
  obtain ⟨_, _, h⟩ := h
  obtain ⟨p, hp, -⟩ := h.exists_isInducedPath_length_eq_dist
  refine ⟨p.support.map Subtype.val, ?_, fun z hz => ?_⟩
  · exact (isPathFrom_map_iff (SimpleGraph.Embedding.induce S)).mpr
      (isPathFrom_iff_exists_isInducedPath.mpr ⟨p, hp, rfl⟩)
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hz
    exact a.property

/-- If `S` is connected and `u, v ∈ S`, then there is a path from `u` to `v` with all vertices in
`S`. -/
theorem ConnectedSet.exists_isPathFrom {S : Set V} (hS : ConnectedSet G S) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : ∃ p : List V, IsPathFrom G p u v ∧ ∀ z ∈ p, z ∈ S :=
  (hS.reachableIn subset_rfl hu hv).exists_isPathFrom

/-! ### Antipaths and paths with a given interior -/

/-- If `S` is anticonnected and `u, v ∈ S`, then there is an antipath from `u` to `v` with all
vertices in `S`. -/
theorem AnticonnectedSet.exists_isAntipathFrom {S : Set V} (hS : AnticonnectedSet G S) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) :
    ∃ p : List V, IsAntipathFrom G p u v ∧ ∀ z ∈ p, z ∈ S :=
  hS.exists_isPathFrom (G := Gᶜ) hu hv

/-- If `X ∪ {u} ∪ {v}` is connected, then there is a path from `u` to `v` with interior in `X`. -/
theorem ConnectedSet.exists_path_interior_in_of_union {G : SimpleGraph V} {X : Set V}
    {u v : V} (h : ConnectedSet G ((X ∪ {u}) ∪ {v})) :
    ∃ q : List V, IsPathFrom G q u v ∧ ∀ z ∈ interior q, z ∈ X := by
  obtain ⟨q, hq, hqmem⟩ := h.exists_isPathFrom (Or.inl (Or.inr rfl)) (Or.inr rfl)
  refine ⟨q, hq, fun z hz => ?_⟩
  obtain ⟨hzq, hzu, hzv⟩ := hq.mem_interior_iff.mp hz
  rcases hqmem z hzq with (h | h) | h
  · exact h
  · exact absurd h hzu
  · exact absurd h hzv

/-- If `X` is anticonnected and neither `u` nor `v` is `X`-complete, then there is an antipath from
`u` to `v` with interior in `X`. Here `u` and `v` may lie in `X`. -/
theorem AnticonnectedSet.exists_antipath_interior_in {X : Set V} (hX : AnticonnectedSet G X)
    {u v : V} (hu : ¬ VertexComplete G u X) (hv : ¬ VertexComplete G v X) :
    ∃ q : List V, IsAntipathFrom G q u v ∧ ∀ z ∈ interior q, z ∈ X :=
  ConnectedSet.exists_path_interior_in_of_union (G := Gᶜ)
    ((hX.union_singleton hu).union_singleton
      fun h => hv (h.mono Set.subset_union_left))

/-- Let `X` be anticonnected with `x ∈ X`, and let `v` be a vertex that is not `X`-complete. Then
there is an antipath from `x` to `v` with interior in `X \ {x}`. -/
theorem AnticonnectedSet.exists_antipath_from_mem {X : Set V} (hX : AnticonnectedSet G X) {x v : V}
    (hx : x ∈ X) (hv : ¬ VertexComplete G v X) :
    ∃ q : List V, IsAntipathFrom G q x v ∧ ∀ w ∈ interior q, w ∈ X \ {x} := by
  obtain ⟨q, hq, hqX⟩ := hX.exists_antipath_interior_in (fun hc => G.irrefl (hc x hx)) hv
  exact ⟨q, hq, fun w hw => ⟨hqX w hw, (hq.mem_interior_iff.mp hw).2.1⟩⟩

/-! ### The vertex set of a path is connected -/

/-- The vertex set of any list with adjacent consecutive entries is connected. -/
theorem connectedSet_setOf_mem_of_isChain {p : List V} (h : List.IsChain G.Adj p) :
    ConnectedSet G {z : V | z ∈ p} := by
  by_cases hp : p = []
  · subst hp
    exact fun a => absurd a.property List.not_mem_nil
  · have := (SimpleGraph.Walk.ofSupport p hp h).connected_induce_support.preconnected
    rwa [SimpleGraph.Walk.support_ofSupport] at this

/-- The vertex set of a path is connected. -/
theorem IsPathList.connectedSet_setOf_mem {p : List V} (h : IsPathList G p) :
    ConnectedSet G {z : V | z ∈ p} :=
  connectedSet_setOf_mem_of_isChain h.isChain

/-- A path without its first vertex is connected. -/
theorem IsPathFrom.connectedSet_sdiff_first {p : List V} {a b : V} (h : IsPathFrom G p a b) :
    ConnectedSet G ({z : V | z ∈ p} \ {a}) := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp h.head?_eq
  have hnt : a ∉ t := (List.nodup_cons.mp h.nodup).1
  convert connectedSet_setOf_mem_of_isChain h.isPathList.isChain.tail using 1
  ext w
  simp only [List.tail_cons, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    List.mem_cons]
  exact ⟨fun h => h.1.resolve_left h.2, fun hw => ⟨Or.inr hw, fun h => hnt (h ▸ hw)⟩⟩

/-- A path without its last vertex is connected. -/
theorem IsPathFrom.connectedSet_sdiff_last {p : List V} {a b : V} (h : IsPathFrom G p a b) :
    ConnectedSet G ({z : V | z ∈ p} \ {b}) := by
  simpa using h.reverse.connectedSet_sdiff_first

/-- The vertex set of an antipath is anticonnected. -/
theorem IsAntipathList.anticonnectedSet_setOf_mem {p : List V} (h : IsAntipathList G p) :
    AnticonnectedSet G {z : V | z ∈ p} :=
  h.connectedSet_setOf_mem (G := Gᶜ)

/-- The interior of a path is a connected set of vertices. -/
theorem IsPathList.connectedSet_interior {p : List V} (hp : IsPathList G p) :
    ConnectedSet G {x : V | x ∈ interior p} :=
  connectedSet_setOf_mem_of_isChain hp.isChain.tail.dropLast

end PaperLib.PerfectGraph
