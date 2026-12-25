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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdgeAt
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.TypeStar

/-!
# A bipartite subdivision of `K₄` has at least eight edges

A track has as many edges as its length, and the six tracks of a bipartite subdivision of `K₄` have
total length at least eight. So a bipartite subdivision of `K₄` has at least eight edges.

## Main results

* `IsBipartiteSubdivision.eight_le_edgeSet_ncard`: a bipartite subdivision of `K₄` has at least
  eight edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A bipartite subdivision `H` of `K₄` has at least eight edges.

The parity of the length of each of the six tracks is given by the colours of its ends. So the three
tracks of each triangle of `K₄` have even total length, which is at least four. Each track lies in
two of the four triangles, so the total length of the six tracks is at least eight. Distinct tracks
have no common edge, so `H` has at least this many edges. -/
theorem IsBipartiteSubdivision.eight_le_edgeSet_ncard {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) H) : 8 ≤ H.edgeSet.ncard := by
  obtain ⟨⟨ι, T, hS⟩, hbip⟩ := hH
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
  let p : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  have hp : ∀ i, (⊤ : SimpleGraph (Fin 4)).Adj (p i).1 (p i).2 := by decide
  let E : Fin 6 → Set (Sym2 W) := fun i => trackEdges (T (p i).1 (p i).2)
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro e hi hj
    have hne : ∀ i j : Fin 6, i ≠ j → s((p i).1, (p i).2) ≠ s((p j).1, (p j).2) := by decide
    exact hne i j hij (hS.toSubdivWitness.trackEdges_disjoint _ _ _ _ (hp i) (hp j) e hi hj)
  have hcard : ∀ i, (E i).ncard = pathLength (T (p i).1 (p i).2) := fun i =>
    ncard_trackEdges _ (hS.track _ _ (hp i)).nodup
  have hsum : ∑ i, (E i).ncard ≤ H.edgeSet.ncard := by
    rw [← finsum_eq_sum_of_fintype, ← Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hdisj]
    exact Set.ncard_le_ncard (Set.iUnion_subset fun i =>
      (hS.track _ _ (hp i)).isTrackList.trackEdges_subset_edgeSet)
  have hpos := fun i => hS.len _ _ (hp i)
  have hpar := fun i => (hS.track _ _ (hp i)).even_pathLength_iff col
  rw [Fin.sum_univ_six] at hsum
  simp only [hcard] at hsum
  have h0 := And.intro (hpos 0) (hpar 0)
  have h1 := And.intro (hpos 1) (hpar 1)
  have h2 := And.intro (hpos 2) (hpar 2)
  have h3 := And.intro (hpos 3) (hpar 3)
  have h4 := And.intro (hpos 4) (hpar 4)
  have h5 := And.intro (hpos 5) (hpar 5)
  simp only [p, Nat.even_iff, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 hsum
  generalize col (ι 0) = c₀ at h0 h1 h2
  generalize col (ι 1) = c₁ at h0 h3 h4
  generalize col (ι 2) = c₂ at h1 h3 h5
  generalize col (ι 3) = c₃ at h2 h4 h5
  cases c₀ <;> cases c₁ <;> cases c₂ <;> cases c₃ <;>
    simp only [reduceCtorEq, iff_true, iff_false] at h0 h1 h2 h3 h4 h5 <;> omega

end PaperLib.PerfectGraph
