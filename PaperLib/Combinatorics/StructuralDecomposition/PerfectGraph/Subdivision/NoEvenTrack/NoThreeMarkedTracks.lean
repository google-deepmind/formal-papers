/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.ThreeMarkedTracksProof
import Mathlib.Tactic.TypeStar

/-!
# No three tracks at a vertex with edges in `X`

This file shows that when there is no even track between edges of `X`, there are no three tracks
from a common end `b`, otherwise disjoint, each with an edge in `X`, such that at least two of their
edges at `b` are not in `X`. Two of the three tracks have lengths of the same parity, and their
union would give a forbidden even track.

## Main results

* `no_three_marked_tracks_at_vertex`: no three tracks at a vertex carry edges of `X` as forbidden

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- If there is no even track between edges of `X`, then there are no three tracks from a common end
`b`, pairwise meeting only at `b`, each with at least one edge and an edge in `X`, such that at
least two of the three edges at `b` are not in `X`. -/
theorem no_three_marked_tracks_at_vertex [Finite W] (H : SimpleGraph W) (X : Set (Sym2 W))
    (hnotrack : NoEvenTrackBetweenEdges H X) :
    ¬ ∃ (b a₁ a₂ a₃ : W) (P₁ P₂ P₃ : List W)
        (_h₁ : 2 ≤ P₁.length) (_h₂ : 2 ≤ P₂.length) (_h₃ : 2 ≤ P₃.length),
      IsTrackFrom H P₁ b a₁ ∧ IsTrackFrom H P₂ b a₂ ∧ IsTrackFrom H P₃ b a₃ ∧
      (∀ v : W, v ∈ P₁ → v ∈ P₂ → v = b) ∧
      (∀ v : W, v ∈ P₁ → v ∈ P₃ → v = b) ∧
      (∀ v : W, v ∈ P₂ → v ∈ P₃ → v = b) ∧
      (∃ e ∈ trackEdges P₁, e ∈ X) ∧
      (∃ e ∈ trackEdges P₂, e ∈ X) ∧
      (∃ e ∈ trackEdges P₃, e ∈ X) ∧
      ((s(P₁[0], P₁[1]) ∉ X ∧ s(P₂[0], P₂[1]) ∉ X) ∨
       (s(P₁[0], P₁[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X) ∨
       (s(P₂[0], P₂[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X)) := by
  classical
  have := Fintype.ofFinite W
  exact not_exists_three_marked_tracks H X hnotrack

end PaperLib.PerfectGraph
