/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import Mathlib.Tactic.TypeStar

/-!
# A hole has no odd number of complete edges

Let `Y` be an anticonnected set in a Berge graph and let `C` be a hole. An edge of `C` is
`Y`-complete if both its ends are complete to `Y`. This file shows that the number of `Y`-complete
edges of `C` cannot be odd and at least three. It follows from the result on complete edges of a
hole, since two complete vertices give at most one complete edge.

## Main results

* `exactly_one_yEdge_of_odd`: an odd number of complete edges is one
* `false_of_odd_three_le_yEdges_ncard`: no odd number, at least three, of complete edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge, `Y` anticonnected, and `C` a hole. If the number of
`Y`-complete edges of `C` is odd, then it is one, and `C` has exactly two `Y`-complete vertices,
which are adjacent. -/
theorem exactly_one_yEdge_of_odd [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {Y : Set V} (hY : AnticonnectedSet G Y) {C : List V} (hC : IsHoleList G C)
    (hodd : Odd (listCompleteEdges G Y C).ncard) :
    (listCompleteEdges G Y C).ncard = 1 ∧
      ∃ c d : V, {w : V | w ∈ C ∧ VertexComplete G w Y} = {c, d} ∧ c ≠ d ∧ G.Adj c d := by
  have h := ((completeEdge_parity G hBerge Y hY C).2 hC).resolve_left
    (Nat.not_even_iff_odd.mpr hodd)
  have ⟨c, d, hset, _⟩ := h
  have hle : (listCompleteEdges G Y C).ncard ≤ 1 := (Set.ncard_le_ncard
    (listCompleteEdges_subset_singleton fun _ hw hwY => hset.subset ⟨hw, hwY⟩)
    (Set.finite_singleton _)).trans_eq (Set.ncard_singleton s(c, d))
  have hpos := hodd.pos
  exact ⟨by omega, h⟩

/-- Let `G` be Berge, `Y` anticonnected, and `C` a hole. Then the number of
`Y`-complete edges of `C` is not an odd number at least three. -/
theorem false_of_odd_three_le_yEdges_ncard [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {Y : Set V} (hY : AnticonnectedSet G Y) {C : List V} (hC : IsHoleList G C)
    (hodd : Odd (listCompleteEdges G Y C).ncard) (h3 : 3 ≤ (listCompleteEdges G Y C).ncard) :
    False := by
  have h1 := (exactly_one_yEdge_of_odd hBerge hY hC hodd).1
  omega

end PaperLib.PerfectGraph
