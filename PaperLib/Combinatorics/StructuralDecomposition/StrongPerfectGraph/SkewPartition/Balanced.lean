/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import Mathlib.Tactic.TypeStar

/-!
# Building balanced pairs

A pair `(A, B)` is balanced if no odd path joins two nonadjacent vertices of `B` through `A`, and no
odd antipath joins two adjacent vertices of `A` through `B`. This file shows that balance can be
checked one piece at a time. If `S` and `T` are anticomplete, then a path with interior in `S ∪ T`
has its interior in `S` or in `T`, and two adjacent vertices of `S ∪ T` lie both in `S` or both in
`T`. So `(S ∪ T, B)` is balanced as soon as `(S, B)` and `(T, B)` are. Moreover, the `B`-complete
vertices of `A` can be ignored.

## Main results

* `balanced_union_left`: gluing two anticomplete sets on the left
* `balanced_union_right`: gluing two sets on the right that are complete to each other
* `IsBalanced.of_not_vertexComplete`: the `B`-complete vertices of `A` do not matter

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `S` and `T` are anticomplete and `(S, B)` and `(T, B)` are balanced, then so is
`(S ∪ T, B)`. -/
theorem balanced_union_left {S T B : Set V} (hST : G.IsAntiCompleteBetween S T)
    (hS : IsBalanced G S B) (hT : IsBalanced G T B) : IsBalanced G (S ∪ T) B := by
  refine ⟨fun u v p hu hv huv hp hint => ?_, fun u v q hu hv huv hq hint => ?_⟩
  · by_cases h : ∃ x ∈ interior p, x ∈ S
    · obtain ⟨x, hx, hxS⟩ := h
      exact hS.1 u v p hu hv huv hp fun y hy => connectedSet_subset_of_anticomplete hST
        hp.isPathList.connectedSet_interior hint hx hxS hy
    · push Not at h
      exact hT.1 u v p hu hv huv hp fun y hy => (hint y hy).resolve_left (h y hy)
  · rcases hu with hu | hu <;> rcases hv with hv | hv
    exacts [hS.2 u v q hu hv huv hq hint, (hST hu hv huv).elim, (hST hv hu huv.symm).elim,
      hT.2 u v q hu hv huv hq hint]

/-- If `S` and `T` are complete to each other and `(A, S)` and `(A, T)` are balanced, then so is
`(A, S ∪ T)`. -/
theorem balanced_union_right {A S T : Set V} (hST : G.IsCompleteBetween S T)
    (hS : IsBalanced G A S) (hT : IsBalanced G A T) : IsBalanced G A (S ∪ T) :=
  balanced_compl.mp (balanced_union_left (anticomplete_compl_of_complete hST)
    (balanced_compl.mpr hS) (balanced_compl.mpr hT))

/-- Let `A₀` be the set of vertices of `A` that are not `B`-complete. If `(A₀, B)` is balanced, then
so is `(A, B)`. A `B`-complete vertex inside a path between two vertices of `B` is adjacent to both
ends, so the path has length two. An end of an antipath with interior in `B` has a nonneighbour in
the interior, so it is not `B`-complete. -/
theorem IsBalanced.of_not_vertexComplete {A B : Set V}
    (h : IsBalanced G {x | x ∈ A ∧ ¬ VertexComplete G x B} B) : IsBalanced G A B := by
  refine ⟨fun u v p hu hv huv hp hint hodd => h.1 u v p hu hv huv hp
    (fun x hx => ⟨hint x hx, fun hxB => ?_⟩) hodd, fun u v q hu hv huv hq hint hodd => ?_⟩
  · refine hp.notMem_of_odd_of_complete_ends hodd (F := {x}) ?_ ?_ x (interior_subset hx) rfl
    · rintro _ rfl; exact (hxB u hu).symm
    · rintro _ rfl; exact (hxB v hv).symm
  · have h2 := hq.two_le_pathLength_of_odd_of_not_adj hodd fun h => h.2 huv
    have h3 : 3 ≤ q.length := by simp only [pathLength] at h2; omega
    obtain ⟨x, hx, hux⟩ := hq.exists_interior_adj_head h3
    obtain ⟨y, hy, hvy⟩ := hq.exists_interior_adj_last h3
    exact h.2 u v q ⟨hu, fun hc => hux.2 (hc x (hint x hx))⟩
      ⟨hv, fun hc => hvy.2 (hc y (hint y hy))⟩ huv hq hint hodd

end PaperLib.PerfectGraph
