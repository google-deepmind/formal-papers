/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowRemoved
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.TwoRoutesAroundWindow
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowDeletion
import Mathlib.Tactic.TypeStar

/-!
# Connectivity around a window

A window is a stretch of a branch between two positions. This file shows that the vertices off the
window stay connected after the window edges are deleted, and that the same holds after deleting the
ends of an edge at an end of the window. It also gives two tracks around the window through a common
neighbour of its ends. Only the structure of the subdivision is used, not any assumption on `X`.

## Main results

* `window_complement_connected`: the vertices off a window stay connected
* `window_complement_delete_incident_connected`: they stay connected after deleting the ends of an
  edge at the window
* `common_neighbor_routes`: two tracks around a window through a common neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- Let `C` be the stretch of a branch between positions `i < j`. In `H` with the edges of `C`
deleted, the vertices not on `C` form a connected set. -/
theorem window_complement_connected [Finite W] (H : SimpleGraph W)
    (hc3 : CyclicallyThreeConnected H)
    {B : List W} (hB : IsBranch H B) {i j : ℕ} (hij : i < j) (hj : j < B.length) :
    ConnectedSet (H.deleteEdges (trackEdges (trackSlice B i j)))
      (Outside (trackSlice B i j) \ {B[i], B[j]}) :=
  haveI := Fintype.ofFinite W
  open scoped Classical in
  complement_connected H hc3 hB hij hj

omit [DecidableEq W] [Fintype W] in
/-- Let `C` be the stretch of a branch between positions `i < j`, and let `uv` be an edge at an end
of `C` that is not an edge of `C`. In `H` with the edges of `C` deleted, the vertices outside the
interior of `C`, other than `u` and `v`, form a connected set. -/
theorem window_complement_delete_incident_connected [Finite W] (H : SimpleGraph W)
    (hc3 : CyclicallyThreeConnected H) {B : List W} (hB : IsBranch H B)
    {i j : ℕ} (hij : i < j) (hj : j < B.length) {u v : W}
    (hedge : s(u, v) ∈ incidentEdges H B[i] ∪ incidentEdges H B[j]) :
    ConnectedSet (H.deleteEdges (trackEdges (trackSlice B i j)))
      (Outside (trackSlice B i j) \ {u, v}) :=
  haveI := Fintype.ofFinite W
  open scoped Classical in
  complement_delete_incident_connected H hc3 hB hij hj hedge

omit [DecidableEq W] [Fintype W] in
/-- Let `C` be a stretch of a branch with at least two edges, and let `a` be a common neighbour of
its ends `c₁, c₂` joined to them by edges outside `C`. Then there are tracks `R` from `c₁` to `c₂`
avoiding `a` and `S` from `c₁` to `a` avoiding `c₂`, each with at least two edges. `R` meets `C`
only at `c₁` and `c₂`, `S` meets `C` only at `c₁`, and neither uses an edge of `C` or the edges
`c₁a` and `c₂a`. -/
theorem common_neighbor_routes [Finite W] (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H)
    {B : List W} (hB : IsBranch H B) {i j : ℕ} (hij : i < j) (hj : j < B.length)
    (hlen : 3 ≤ (trackSlice B i j).length) {a : W}
    (hadj₁ : H.Adj B[i] a) (hadj₂ : H.Adj B[j] a)
    (hout₁ : s(B[i], a) ∉ trackEdges (trackSlice B i j))
    (hout₂ : s(B[j], a) ∉ trackEdges (trackSlice B i j)) :
    ∃ R S : List W,
      IsTrackFrom H R B[i] B[j] ∧ IsTrackFrom H S B[i] a ∧
      3 ≤ R.length ∧ 3 ≤ S.length ∧ a ∉ R ∧ B[j] ∉ S ∧
      (∀ w ∈ R, w ∈ trackSlice B i j → w = B[i] ∨ w = B[j]) ∧
      (∀ w ∈ S, w ∈ trackSlice B i j → w = B[i]) ∧
      Disjoint (trackEdges R ∪ trackEdges S)
        (trackEdges (trackSlice B i j) ∪ {s(B[i], a), s(B[j], a)}) :=
  haveI := Fintype.ofFinite W
  open scoped Classical in
  common_neighbor_routes_core H hc3 hB hij hj hlen hadj₁ hadj₂ hout₁ hout₂

end PaperLib.PerfectGraph
