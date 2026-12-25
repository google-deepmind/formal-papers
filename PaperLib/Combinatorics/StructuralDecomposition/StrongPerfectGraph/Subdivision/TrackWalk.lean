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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Tracks and walks

A track is stored as the list of its vertices. Mathlib works with walks instead. This file shows
that the vertices of a path form a track, and that every track is the list of vertices of a path. So
the two ends of a track reach each other in every set that contains the track.

## Main results

* `isTrackFrom_support`: the vertices of a path form a track
* `IsTrackFrom.exists_isPath_support_eq`: every track comes from a path
* `IsTrackFrom.reachableIn`: the two ends of a track reach each other
* `IsTrackFrom.reachableIn_or_reachableIn`: after deleting one vertex of a track, every other vertex
  still reaches one of the ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {X : Set W} {a b : W}

/-- The vertices of a path from `a` to `b`, in order, form a track from `a` to `b`. -/
theorem isTrackFrom_support {p : H.Walk a b} (hp : p.IsPath) : IsTrackFrom H p.support a b := by
  refine ⟨⟨p.support_ne_nil, hp.support_nodup, ?_⟩, ?_, ?_⟩
  · intro i hi
    exact List.isChain_iff_getElem.mp p.isChain_adj_support i hi
  · rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
  · rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]

/-- Every track from `a` to `b` is the list of vertices of a path from `a` to `b`. -/
theorem IsTrackFrom.exists_isPath_support_eq {q : List W} (h : IsTrackFrom H q a b) :
    ∃ p : H.Walk a b, p.IsPath ∧ p.support = q := by
  obtain ⟨⟨hne, hnd, hadj⟩, hh, hl⟩ := h
  have hch : q.IsChain H.Adj := List.isChain_iff_getElem.mpr hadj
  obtain rfl : q.head hne = a := (List.head_eq_iff_head?_eq_some hne).mpr hh
  obtain rfl : q.getLast hne = b := (List.getLast_eq_iff_getLast?_eq_some hne).mpr hl
  refine ⟨SimpleGraph.Walk.ofSupport q hne hch, ?_, SimpleGraph.Walk.support_ofSupport hne hch⟩
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
  exact hnd

/-- The two ends of a track that lies in `X` reach each other inside `X`. -/
theorem IsTrackFrom.reachableIn {q : List W} (hq : IsTrackFrom H q a b) (hX : ∀ z ∈ q, z ∈ X) :
    ReachableIn H X a b :=
  (connectedSet_setOf_mem_of_isChain hq.isTrackList.isChain).reachableIn hX
    (List.mem_of_mem_head? hq.head?_eq) (List.mem_of_getLast? hq.getLast?_eq)

/-- Suppose at most one vertex of a track lies outside `X`. Then every vertex of the track that lies
in `X` reaches one of the two ends of the track inside `X`. -/
theorem IsTrackFrom.reachableIn_or_reachableIn {q : List W} {w : W} (hq : IsTrackFrom H q a b)
    (hX : {z | z ∈ q ∧ z ∉ X}.Subsingleton) (hwq : w ∈ q) (hwX : w ∈ X) :
    ReachableIn H X w a ∨ ReachableIn H X w b := by
  obtain ⟨A, R, hA, hR, hAR, -, -, hmem⟩ := hq.exists_split hwq
  by_cases h : ∀ z ∈ A, z ∈ X
  · exact Or.inl (hA.reachableIn h).symm
  · push Not at h
    obtain ⟨z, hz, hzX⟩ := h
    refine Or.inr (hR.reachableIn fun y hy => by_contra fun hyX => hyX ?_)
    obtain rfl : y = z := hX ⟨(hmem y).mpr (Or.inr hy), hyX⟩ ⟨(hmem z).mpr (Or.inl hz), hzX⟩
    exact hAR y hz hy ▸ hwX

end PaperLib.PerfectGraph
