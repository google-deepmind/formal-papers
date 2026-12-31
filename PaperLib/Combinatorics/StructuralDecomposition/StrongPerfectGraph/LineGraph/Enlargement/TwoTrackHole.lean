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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import Mathlib.Tactic.TypeStar

/-!
# Two tracks with common ends give a hole

The edges of a track become the vertices of a path in the line graph. So two tracks with the same
ends, disjoint edges and no other common vertices give a hole in the line graph. This file shows
that if this line graph appears in a Berge graph, the two track lengths have an even sum.

## Main results

* `even_pathLength_add_of_common_ends`: the lengths have an even sum

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge and `φ` an isomorphism from `L(H)` to an induced subgraph of `G`. Let `p` and
`q` be tracks of `H` from `a` to `b` with disjoint edges, meeting only at `a` and `b`, with total
length at least four. Then the sum of their lengths is even. -/
theorem even_pathLength_add_of_common_ends {V W : Type*} {G : SimpleGraph V} (hG : IsBerge G)
    {H : SimpleGraph W} {K : Set V} (φ : H.lineGraph ≃g G.induce K)
    {p q : List W} {a b : W} (hp : IsTrackFrom H p a b) (hq : IsTrackFrom H q a b)
    (hdisj : Disjoint (trackEdges p) (trackEdges q))
    (hmeet : ∀ z ∈ p, z ∈ q → z = a ∨ z = b)
    (hlen : 4 ≤ pathLength p + pathLength q) :
    Even (pathLength p + pathLength q) := by
  have hab : a ≠ b := fun h => by
    have := mt hp.one_le_pathLength_iff.mp (not_not.mpr h)
    have := mt hq.one_le_pathLength_iff.mp (not_not.mpr h)
    omega
  have hp2 := hp.two_le_length_iff.mpr hab
  have hq2 := hq.two_le_length_iff.mpr hab
  have hh := (trackRung_isPathFrom_ends φ hp hp2).isHoleList_append_reverse
    (trackRung_isPathFrom_ends φ hq hq2) (trackRung_disjoint φ _ _ hdisj)
    (adj_trackRung_iff hp hq hp2 hq2 hdisj hmeet) (by simpa only [trackRung_length] using hlen)
  simpa only [List.length_append, List.length_reverse, trackRung_length]
    using hG.even_of_isHoleList hh

end PaperLib.PerfectGraph
