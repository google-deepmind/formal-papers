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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# Colours of the ends of two disjoint edges of `X`

Let `X` be a set of edges of a bipartite graph `H` such that no even track of length at least four
has its two end edges in `X` and no other edge in `X`. This file puts the hypothesis on `X` into the
form in which the proofs use it. Let `uu'` and `vv'` be disjoint edges of `X`. If `u` reaches `v` by
edges outside `X` without passing through `u'` or `v'`, then `u` and `v` have different colours.

## Main results

* `ReachableIn.deleteEdges`: reaching inside a set with no edge of `X`
* `NoEvenTrackBetweenEdges.color_ne`: the colours of `u` and `v` are different

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {X : Set (Sym2 W)}

/-- Of three colours, two are equal if there are only two colours. -/
theorem false_of_ne {a b c : Bool} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  revert a b c
  decide

/-- If no edge of `X` lies inside `S`, then vertices that reach each other inside `S` do so by edges
outside `X`. -/
theorem ReachableIn.deleteEdges {S : Set W} {a b : W} (h : ReachableIn H S a b)
    (hS : ∀ x ∈ S, ∀ y ∈ S, s(x, y) ∉ X) : ReachableIn (H.deleteEdges X) S a b :=
  h.map id (fun _ hz => hz) fun z hz w hw hzw =>
    .of_adj hz hw (SimpleGraph.deleteEdges_adj.mpr ⟨hzw, hS z hz w hw⟩)

/-- Suppose there is no even track between edges of `X`. Let `uu'` and `vv'` be disjoint edges of
`X`, and let `u` reach `v` by edges outside `X` inside a set that contains neither `u'` nor `v'`.
Then `u` and `v` have different colours. Otherwise a track from `u` to `v` in this set is even, and
with `u'u` in front and `vv'` behind it is an even track between edges of `X`. -/
theorem NoEvenTrackBetweenEdges.color_ne (hX : NoEvenTrackBetweenEdges H X) (hXE : X ⊆ H.edgeSet)
    (col : H.Coloring Bool) {S : Set W} {u u' v v' : W} (hu : s(u, u') ∈ X) (hv : s(v, v') ∈ X)
    (huv : u ≠ v) (huv' : u' ≠ v') (h : ReachableIn (H.deleteEdges X) S u v) (hu' : u' ∉ S)
    (hv' : v' ∉ S) : col u ≠ col v := by
  intro hcol
  obtain ⟨P, hP, hPS⟩ := h.exists_isTrackFrom
  have hPH : IsTrackFrom H P u v := hP.mono (H.deleteEdges_le _)
  have h2 : 2 ≤ P.length := hPH.two_le_length_iff.mpr huv
  obtain ⟨k, hk⟩ := (hPH.even_pathLength_iff col).mpr hcol
  rw [pathLength] at hk
  have hT := hPH.cons_concat (H.mem_edgeSet.mp (hXE hu)).symm (hXE hv)
    (fun h => hu' (hPS _ h)) (fun h => hv' (hPS _ h)) huv'
  have hfirst := firstTrackEdge_cons_concat (u := u') (v := v') hP.head?_eq
  have hlast := lastTrackEdge_cons_concat (u := u') (v := v') hP.getLast?_eq
  have hlen : pathLength (u' :: (P ++ [v'])) = P.length + 1 := by simp [pathLength]
  obtain ⟨e, he, heX, h0, h1⟩ := hX (u' :: (P ++ [v'])) (by simp) hT.isTrackList
    ⟨k + 1, by omega⟩ (by omega) (by rwa [hfirst, Sym2.eq_swap]) (hlast ▸ hv)
  rw [trackEdges_cons_concat hP.head?_eq hP.getLast?_eq] at he
  rcases he with rfl | rfl | he
  exacts [h0 hfirst.symm, h1 hlast.symm,
    ((H.edgeSet_deleteEdges X).le (hP.isTrackList.trackEdges_subset_edgeSet he)).2 heX]

end PaperLib.PerfectGraph
