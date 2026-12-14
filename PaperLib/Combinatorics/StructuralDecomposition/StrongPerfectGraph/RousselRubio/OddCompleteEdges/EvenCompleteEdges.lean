/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.BlockData
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.AdjacentCompletions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.ConsecutiveCompleteVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.FirstMissedVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.IntervalParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.RestrictedCompleteVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.TwoAntiholes
import Mathlib.Tactic.TypeStar

/-!
# Even counts between neighbours of `x₁`

For every interval of the path whose ends are adjacent to `x₁`, the number of `W`-complete edges in
it is even. It is enough to treat intervals with no internal neighbour of `x₁`, and those are
handled by the two antiholes.

## Main results

* `even_completeEdges_between_neighbours`: the count is even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- Let `G` be in `F₇`, and let `c` be an optimal counterexample to the odd edge count theorem, with
path `P = p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, for indices `a < d` such that `x₁`
sees `p[a]` and `p[d]`, the interval from `a` to `d` has an even number of `W`-complete edges. -/
theorem even_completeEdges_between_neighbours [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    (hopt : IsOptimalCounterexample c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁)) :
    ∀ a d (had : a < d) (hd : d < c.core.p.length),
      G.Adj s.x₁ (c.core.p[a]'(lt_trans had hd)) →
      G.Adj s.x₁ (c.core.p[d]'hd) →
      Even (listCompleteEdges G (FirstMissBlocks.missSet s) ((c.core.p.drop a).take (d - a +
          1))).ncard := by
  classical
  apply parity_of_intervals_without_internal_neighbor
    G (FirstMissBlocks.missSet s) c.core.p c.core.isPathFrom.isPathList s.x₁
  intro a d had hd hxa hxd hno
  by_contra hneven
  have ho := Nat.not_even_iff_odd.mp hneven
  obtain ⟨heven, i, hi, hai, hijd, hiW, hjW, hlocal⟩ :=
    two_consecutive_complete_vertices hG s hfirst a d had hd hxa hxd hno ho
  obtain ⟨h1, hp₂W, hbound⟩ := restricted_complete_vertices
    hG s hfirst a d had hd hxa hxd hno heven i hi hai hijd hiW hjW hlocal
  have ht0 := first_miss_index_eq_zero hG s hfirst
  obtain ⟨u, v, huP, hvP, hune, hvne, huv, huW, hvV⟩ :=
    adjacent_completions hG s hopt hfirst ht0 h1 hp₂W hbound
  exact adjacent_complete_contradiction hG s hfirst ht0 h1 hp₂W
    u v huP hvP hune hvne huv huW hvV

end PaperLib.PerfectGraph
