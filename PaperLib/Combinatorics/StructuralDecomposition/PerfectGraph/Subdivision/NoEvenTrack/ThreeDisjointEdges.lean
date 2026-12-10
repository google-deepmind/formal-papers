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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.CleanConnectionColours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.NoThreeMarkedTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar

/-!
# No connected set meets three disjoint edges of `X`

This file shows that no set that is connected using only edges outside `X` meets three pairwise
disjoint edges of `X`. The proof studies an auxiliary graph on the six ends of the three edges,
whose edges are tracks inside the connected set.

## Main results

* `no_connected_set_meets_three_disjoint_edges`: no connected set avoiding `X` meets three disjoint
  edges of `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- Let `H` be bipartite and cyclically 3-connected, and suppose there is no even track between
edges of `X`. Then no set that is connected in `H` with the edges of `X` deleted meets each of three
pairwise disjoint edges of `X`. -/
theorem no_connected_set_meets_three_disjoint_edges [Finite W] (H : SimpleGraph W) (hbip :
    H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (X : Set (Sym2 W)) (hXE : X ⊆ H.edgeSet)
    (hnotrack : NoEvenTrackBetweenEdges H X) :
    ¬ ∃ (A : Set W) (x₁ x₂ x₃ : Sym2 W),
      ConnectedSet (H.deleteEdges X) A ∧
      x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧
      DisjointEdges x₁ x₂ ∧ DisjointEdges x₁ x₃ ∧ DisjointEdges x₂ x₃ ∧
      (∃ v ∈ A, v ∈ x₁) ∧ (∃ v ∈ A, v ∈ x₂) ∧ (∃ v ∈ A, v ∈ x₃) := by
  have := Fintype.ofFinite W
  classical
  rintro ⟨A, x₁, x₂, x₃, hconn, hx₁, hx₂, hx₃, hd₁₂, hd₁₃, hd₂₃,
    hm₁, hm₂, hm₃⟩
  obtain ⟨col⟩ :=
    exists_boolColoring_of_isBipartite
        hbip
  let x : Fin 3 → Sym2 W := ![x₁, x₂, x₃]
  have hxX : ∀ i, x i ∈ X := by
    intro i
    fin_cases i <;> simp only [x] <;> assumption
  have hsym : ∀ {e f : Sym2 W}, DisjointEdges e f → DisjointEdges f e := by
    intro e f h w hw
    exact h w ⟨hw.2, hw.1⟩
  have hdisj : ∀ i j, i ≠ j → DisjointEdges (x i) (x j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [x] at hij ⊢
    all_goals first | contradiction | assumption | (apply hsym; assumption)
  have hmeet : ∀ i, ∃ v ∈ A, v ∈ x i := by
    intro i
    fin_cases i <;> simp only [x] <;> assumption
  have hpair : ∀ i j, i ≠ j → ∀ u v P, u ∈ x i → v ∈ x j →
      EndpointCleanConnection
        H X (x i) (x j) u v P → col u ≠ col v := by
    intro i j hij u v P hu hv hP
    exact endpointCleanConnection_different_color
      H X hXE hnotrack col (hxX i) (hxX j) (hdisj i j hij) hu hv hP
  have hinternal : ∃ i, ∀ v ∈ x i, v ∈ A :=
    some_marked_edge_internal
      H X col x A hconn hmeet hpair
  exact false_of_three_disjoint_marked_edges
    H hc3 X col x A hconn hxX (fun i => hXE (hxX i)) hdisj hmeet hpair
      (no_three_marked_tracks_at_vertex H X hnotrack)

end PaperLib.PerfectGraph
