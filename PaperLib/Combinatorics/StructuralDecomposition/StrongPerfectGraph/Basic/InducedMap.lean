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
import Mathlib.Tactic.TypeStar

/-!
# Paths and holes along an induced injection

Let `f` be an injective map from the vertices of `G'` to those of `G` that preserves and reflects
adjacency. Then `G'` is a copy of the subgraph of `G` induced on the image of `f`. This file shows
that `f` sends paths, holes, and paths with given ends of `G'` exactly to those of `G` that lie in
its image. The same holds in the complements, since `f` also preserves and reflects adjacency there.
These facts are shared by the transport of wheels and prisms to induced subgraphs, by the graph
with one adjoined vertex, and by isomorphisms.

## Main results

* `compl_adj_iff_of_induced_injection`: `f` preserves and reflects adjacency in the complements
* `isPathList_map`, `isHoleList_map`, `isPathFrom_map`: paths, holes and paths with given ends
* `pathLength_map`, `holeLength_map`: `List.map` keeps path and hole lengths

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

/-- Mapping a list does not change its hole length. -/
@[simp]
theorem holeLength_map (f : V → W) (c : List V) : holeLength (c.map f) = holeLength c := by
  simp [holeLength]

section
variable {G : SimpleGraph V} {G' : SimpleGraph W} {f : W → V}
  (hf : Function.Injective f) (hadj : ∀ a b : W, G'.Adj a b ↔ G.Adj (f a) (f b))
include hf hadj

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. Then `f`
also preserves and reflects adjacency between the complements. -/
theorem compl_adj_iff_of_induced_injection (a b : W) : G'ᶜ.Adj a b ↔ Gᶜ.Adj (f a) (f b) := by
  simp only [SimpleGraph.compl_adj, ne_eq, hf.eq_iff, hadj]

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. A list is a
path in `G'` if and only if its image is a path in `G`. -/
theorem isPathList_map (p : List W) : IsPathList G' p ↔ IsPathList G (p.map f) := by
  constructor
  · rintro ⟨hne, hnd, hp⟩
    refine ⟨by simpa using hne, hnd.map hf, ?_⟩
    intro i j hi hj
    simp only [List.getElem_map]
    rw [← hadj]
    exact hp i j (by simpa using hi) (by simpa using hj)
  · rintro ⟨hne, hnd, hp⟩
    refine ⟨by simpa using hne, hnd.of_map, ?_⟩
    intro i j hi hj
    have hh := hp i j (by simpa using hi) (by simpa using hj)
    simp only [List.getElem_map] at hh
    rw [← hadj] at hh
    exact hh

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. A list is a
hole in `G'` if and only if its image is a hole in `G`. -/
theorem isHoleList_map (c : List W) : IsHoleList G' c ↔ IsHoleList G (c.map f) := by
  constructor
  · rintro ⟨h4, hnd, hc⟩
    refine ⟨by simpa using h4, hnd.map hf, ?_⟩
    intro i j hi hj
    simp only [List.getElem_map, List.length_map]
    rw [← hadj]
    exact hc i j (by simpa using hi) (by simpa using hj)
  · rintro ⟨h4, hnd, hc⟩
    refine ⟨by simpa using h4, hnd.of_map, ?_⟩
    intro i j hi hj
    have hh := hc i j (by simpa using hi) (by simpa using hj)
    simp only [List.getElem_map, List.length_map] at hh
    rw [← hadj] at hh
    exact hh

omit hadj in
/-- A list starts at `u` exactly when its image under the injective map `f` starts at `f u`. -/
private theorem head?_map_iff (p : List W) (u : W) :
    p.head? = some u ↔ (p.map f).head? = some (f u) := by
  rw [List.head?_map]
  rcases p with _ | ⟨a, t⟩
  · simp
  · simp only [List.head?_cons, Option.map_some, Option.some.injEq]
    exact ⟨fun h => by rw [h], fun h => hf h⟩

omit hadj in
/-- A list ends at `v` exactly when its image under the injective map `f` ends at `f v`. -/
private theorem getLast?_map_iff (p : List W) (v : W) :
    p.getLast? = some v ↔ (p.map f).getLast? = some (f v) := by
  rw [List.getLast?_map]
  rcases h : p.getLast? with _ | a
  · simp
  · simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun hh => by rw [hh], fun hh => hf hh⟩

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. A list is a
path from `u` to `v` in `G'` if and only if its image is a path from `f u` to `f v` in `G`. -/
theorem isPathFrom_map (p : List W) (u v : W) :
    IsPathFrom G' p u v ↔ IsPathFrom G (p.map f) (f u) (f v) :=
  and_congr (isPathList_map hf hadj p)
    (and_congr (head?_map_iff hf p u) (getLast?_map_iff hf p v))

end

end PaperLib.PerfectGraph
