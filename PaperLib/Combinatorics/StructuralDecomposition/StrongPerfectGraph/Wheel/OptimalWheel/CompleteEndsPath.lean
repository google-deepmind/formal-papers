/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePairEvenPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import Mathlib.Tactic.TypeStar

/-!
# A path with complete ends in a graph without pseudowheels

Let `X` and `Y` be anticonnected sets that are complete to each other, and let `P` be a path whose
only `X`-complete vertices are its ends. Suppose the first vertex of `P` is `Y`-complete, but the
second one and the last one are not. If `G` has no pseudowheel, then the first vertex is the only
`Y`-complete vertex of `P`. This file shows that some vertex of `Y` then has no neighbour on `P`
except possibly the two ends.

## Main results

* `IsCompleteEndsPath.exists_not_adj_tail`: the vertex of `Y`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `G` be in `F₈`, and let `P` be a path from `p₁` to `pₙ` with `X`-complete ends for the sets
`X` and `Y`. Suppose `p₁` is `Y`-complete, and the second vertex and `pₙ` are not. Then some vertex
of `Y` has no neighbour on `P` other than `p₁` and `pₙ`. -/
theorem IsCompleteEndsPath.exists_not_adj_tail {V : Type*} [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {P : List V} {p₁ pₙ : V} (h : IsCompleteEndsPath G X Y P p₁ pₙ) (hG : InF8 G)
    (h1 : VertexComplete G p₁ Y)
    (h2 : ¬ VertexComplete G (P[1]'(by have := h.five_le_length; omega)) Y)
    (hn : ¬ VertexComplete G pₙ Y) : ∃ y ∈ Y, ∀ w ∈ P.tail, w ≠ pₙ → ¬ G.Adj y w := by
  have h5 := h.five_le_length
  rcases anticomplete_or_path_of_complete_pair hG.isBerge h.right_anticonnected
    h.left_anticonnected (fun _ hy _ hx => (h.isCompleteBetween hx hy).symm) h.isPathFrom
    (h.even_pathLength hG.toInF5) (by simp only [pathLength]; omega)
    (h.vertexComplete_right_iff (hG.not_isPseudowheel _ _ _ _ _) h1 h2 hn) h.vertexComplete_left_iff
    with ⟨y, hy, hno⟩ | ⟨y₁, -, y₂, hy₂, -, hL⟩
  · exact ⟨y, hy, fun w hw _ => hno w hw⟩
  · have hlast := (h.isPathFrom.tail (by omega)).getLast?_eq
    exact ⟨y₂, hy₂, fun w hw hne hadj => hne ((IsPathFrom.adj_last_iff_of_cons_concat
      ⟨hL, rfl, List.getLast?_concat (l := y₁ :: P.tail)⟩ hlast w hw).mp hadj)⟩

end PaperLib.PerfectGraph
