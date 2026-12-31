/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.AntipathLayout
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Optimal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Penultimate
import Mathlib.Tactic.TypeStar

/-!
# The first vertex of the antipath not adjacent to `p₁`

Let `X`, `Y`, `P` be an optimal counterexample to statement 17.5, with the antipath
`x₁-⋯-xₛ-y₁-⋯-yₜ`, and let `y` be the first vertex of the antipath not adjacent to `p₁`. This file
has the basic facts about the neighbours of `y` and of `x₁` on the path.

## Main results

* `OptimalEvenEdgePath.second_not_adj_missed`: the second vertex of the path is not adjacent to `y`
* `OptimalEvenEdgePath.exists_path_to_missed`: the path from `p₁` to the first neighbour of `y`,
  extended by `y`
* `OptimalEvenEdgePath.eq_zero_of_first_adj`: the only neighbour of `x₁` on the path that is
  complete to the vertices strictly between `x₁` and `y` is `p₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z : V} {X Y : Set V} {P : List V} {p₁ pₙ : V}
  {x₁ x₂ y : V} {l m r : List V}

namespace OptimalEvenEdgePath

omit [Finite V] in
/-- In an optimal counterexample, let `y` be the first vertex of the antipath not adjacent to `p₁`.
Then `p₁` is adjacent to every vertex of the antipath before `y`. -/
theorem first_vertexComplete_before (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) :
    VertexComplete G p₁ {v | v ∈ x₁ :: x₂ :: (l ++ m)} := fun v hv =>
  (L.mem_before_iff.mp hv).elim (h.vertexComplete_first v) (L.adj_of_mem v)

/-- In an optimal counterexample, let `y` be the first vertex of the antipath not adjacent to `p₁`.
Then the second vertex of the path is not adjacent to `y`, by statement 17.4 for the reversed
path. -/
theorem second_not_adj_missed (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) :
    ¬ G.Adj (P[1]'(by have := h.two_lt_length; omega)) y := by
  have h3 := h.two_lt_length
  have key := h.reverse.not_adj_penultimate h.inF7 (x := y)
    (A := {v | v ∈ x₁ :: (x₂ :: (l ++ m) ++ [y])} ∪ X)
    (L.isAntipathFrom.isPathFrom.isPathList.connectedSet_setOf_mem.union
      h.left_anticonnected (Or.inl ⟨x₁, List.mem_cons_self, L.first_mem⟩))
    Set.subset_union_right
    (Set.union_subset (fun v hv => ?_) Set.subset_union_right)
    (Or.inl L.isAntipathFrom.ends_mem.2) L.missed_mem L.not_adj fun v hv hpv => ?_
  · have he : P.reverse[P.reverse.length - 2]'(by rw [List.length_reverse]; omega) = P[1] := by
      rw [List.getElem_reverse]
      exact getElem_congr_idx (by rw [List.length_reverse]; omega)
    rwa [he] at key
  · rw [Set.union_comm]
    rw [Set.mem_ofPred_eq, ← List.cons_append] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact L.before_subset hv
    · exact Or.inr (List.mem_singleton.mp hv ▸ L.missed_mem)
  · rcases hv with hv | hv
    · rw [Set.mem_ofPred_eq, ← List.cons_append] at hv
      rcases List.mem_append.mp hv with hv | hv
      · exact (hpv (h.first_vertexComplete_before L v hv)).elim
      · exact List.mem_singleton.mp hv
    · exact (hpv (h.vertexComplete_first v hv)).elim

/-- In an optimal counterexample, let `y` be the first vertex of the antipath not adjacent to `p₁`,
and let `p_d` be the first neighbour of `y` on the path. Then `d ≥ 2`, with positions counted from
`0`, and `p₁-⋯-p_d-y` is a path. -/
theorem exists_path_to_missed (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) :
    ∃ d < P.length, 2 ≤ d ∧ IsPathFrom G (P.take (d + 1) ++ [y]) p₁ y := by
  obtain ⟨d, hdmin⟩ := exists_isLeast_positions
    ⟨pₙ, h.last_mem, (h.vertexComplete_last y L.missed_mem).symm⟩
  obtain ⟨hR, honly⟩ := h.isPathFrom.take_of_isLeast hdmin
  obtain ⟨hd, hyd⟩ := hdmin.1
  refine ⟨d, hd, ?_, hR.concat hyd
    (fun hy => h.notMem (List.mem_of_mem_take hy) (Or.inr L.missed_mem))
    fun v hv => mt (honly v hv).mp⟩
  have h0 : d ≠ 0 := by
    rintro rfl
    rw [h.isPathFrom.getElem_zero] at hyd
    exact L.not_adj hyd.symm
  have h1 : d ≠ 1 := by
    rintro rfl
    exact h.second_not_adj_missed L hyd.symm
  omega

/-- In an optimal counterexample, let `W` be the set of the vertices of the antipath strictly
between `x₁` and the first vertex `y` not adjacent to `p₁`. If a vertex of the path is `W`-complete
and adjacent to `x₁`, then it is `p₁`. -/
theorem eq_zero_of_first_adj (h : OptimalEvenEdgePath G z X Y P p₁ pₙ)
    (L : IsAntipathLayout G X Y p₁ x₁ x₂ y l m r) {k : ℕ} (hk : k < P.length)
    (hc : VertexComplete G P[k] {v | v ∈ x₂ :: (l ++ m)}) (hadj : G.Adj x₁ P[k]) : k = 0 :=
  (h.vertexComplete_left_getElem_iff hk).mp (L.vertexComplete_left hc hadj.symm)

end OptimalEvenEdgePath

end PaperLib.PerfectGraph
