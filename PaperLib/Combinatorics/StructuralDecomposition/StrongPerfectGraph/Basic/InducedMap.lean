/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import TauCeti.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.TypeStar

/-!
# Paths and holes along a graph embedding

Let `f : G' ↪g G` be a graph embedding, so `f` is injective and preserves and reflects adjacency.
This file shows that a list of vertices of `G'` is a path, a hole, or a path with given ends exactly
when its image under `f` is one in `G`, and that `f` keeps connected sets. The same holds in the
complements, because `f` is also an embedding of `G'ᶜ` into `Gᶜ`
(`SimpleGraph.Embedding.complEquiv`).

## Main results

* `isPathList_map_iff`, `isPathFrom_map_iff`, `isHoleList_map_iff`: paths and holes
* `connectedSet_map_iff`, `anticonnectedSet_map_iff`: connected and anticonnected sets
* `isPathList_congr`, `isHoleList_congr`, `connectedSet_congr`: paths, holes and connected sets
  depend only on the edges between their vertices
* `pathLength_map`: `List.map` keeps path lengths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W : Type*}

/-- Mapping a list does not change its path length. -/
@[simp]
theorem pathLength_map (f : V → W) (p : List V) : pathLength (p.map f) = pathLength p := by
  simp [pathLength]

variable {G : SimpleGraph V} {G' : SimpleGraph W} (f : G' ↪g G)

/-- The image of a list under a graph embedding is a path exactly when the list is a path. -/
theorem isPathList_map_iff {p : List W} : IsPathList G (p.map f) ↔ IsPathList G' p := by
  rw [isPathList_iff, isPathList_iff]
  refine and_congr (by simp) (and_congr (List.nodup_map_iff f.injective) ?_)
  simp only [List.length_map, List.getElem_map, f.map_adj_iff]

/-- The image of a list under a graph embedding is a hole exactly when the list is a hole. -/
theorem isHoleList_map_iff {c : List W} : IsHoleList G (c.map f) ↔ IsHoleList G' c := by
  rw [isHoleList_iff, isHoleList_iff]
  refine and_congr (by simp) (and_congr (List.nodup_map_iff f.injective) ?_)
  simp only [List.length_map, List.getElem_map, f.map_adj_iff]

/-- The image of a list under a graph embedding `f` is a path from `f u` to `f v` exactly when the
list is a path from `u` to `v`. -/
theorem isPathFrom_map_iff {p : List W} {u v : W} :
    IsPathFrom G (p.map f) (f u) (f v) ↔ IsPathFrom G' p u v := by
  simp [isPathFrom_iff, isPathList_map_iff f, f.injective.eq_iff]

/-! ### Connectedness -/

/-- The image of a set under a graph embedding is connected exactly when the set is connected. -/
theorem connectedSet_map_iff {Y : Set W} : ConnectedSet G (f '' Y) ↔ ConnectedSet G' Y :=
  (f.isoInduceImage Y).preconnected_iff.symm

/-- The image of a set under a graph embedding is anticonnected exactly when the set is
anticonnected. -/
theorem anticonnectedSet_map_iff {Y : Set W} :
    AnticonnectedSet G (f '' Y) ↔ AnticonnectedSet G' Y :=
  connectedSet_map_iff (SimpleGraph.Embedding.complEquiv f)

/-! ### Two graphs on the same vertices -/

/-- Whether a list is a path depends only on the edges between its entries. -/
theorem isPathList_congr {H : SimpleGraph V} {p : List V}
    (h : ∀ x ∈ p, ∀ y ∈ p, (G.Adj x y ↔ H.Adj x y)) : IsPathList G p ↔ IsPathList H p := by
  rw [isPathList_iff, isPathList_iff]
  exact and_congr_right' <| and_congr_right' <| forall₄_congr fun _ _ hi hj =>
    iff_congr (h _ (List.getElem_mem hi) _ (List.getElem_mem hj)) Iff.rfl

/-- Whether a list is a hole depends only on the edges between its entries. -/
theorem isHoleList_congr {H : SimpleGraph V} {c : List V}
    (h : ∀ x ∈ c, ∀ y ∈ c, (G.Adj x y ↔ H.Adj x y)) : IsHoleList G c ↔ IsHoleList H c := by
  rw [isHoleList_iff, isHoleList_iff]
  exact and_congr_right' <| and_congr_right' <| forall₄_congr fun _ _ hi hj =>
    iff_congr (h _ (List.getElem_mem hi) _ (List.getElem_mem hj)) Iff.rfl

/-- Whether a set is connected depends only on the edges between its vertices. -/
theorem connectedSet_congr {H : SimpleGraph V} {S : Set V}
    (h : ∀ x ∈ S, ∀ y ∈ S, (G.Adj x y ↔ H.Adj x y)) : ConnectedSet G S ↔ ConnectedSet H S := by
  have hEq : G.induce S = H.induce S := by
    ext a b
    exact h a a.property b b.property
  unfold ConnectedSet
  rw [hEq]

end PaperLib.PerfectGraph
