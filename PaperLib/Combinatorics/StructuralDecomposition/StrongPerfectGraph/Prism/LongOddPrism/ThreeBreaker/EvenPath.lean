/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.BreakerContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts

/-!
# Even paths through the strip

The setting is that of `ThreeBreakerContext`. Any two nonadjacent vertices of `Y ∪ B` are joined by
an even path with interior in `A ∪ C`. If both see `b₀`, every such path closes with `b₀` to a hole.
If one of them misses `b₀`, then it lies in `Y`, and there is a path of length two through a vertex
of `A` or a path through a rung.

## Main results

* `ThreeBreakerContext.exists_even_path`: the even path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}

namespace ThreeBreakerContext

/-- A vertex of `Y` that misses `b₀` and some vertex of `B` is a left-star. -/
private theorem isLeftStar_of_not_adj (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    {s t : V} (hs : s ∈ breakerCompleteSet G A C B x) (ht : t ∈ B) (hsb : ¬ G.Adj s b₀)
    (hst : ¬ G.Adj s t) : IsLeftStar G A C B s := by
  by_cases hsa : s = a₀
  · exact hsa ▸ c.isBanister.isLeftStar
  have hsA : VertexComplete G s A := fun a ha => hs.2 a (Or.inl ha)
  refine (isLeftStar_or_major_of_vertexComplete c.toOneBreakerFree c.toMaximalStaircase
    (c.notMem_of_vertexComplete_left hsA hsa) hsA).resolve_right fun hmaj => ?_
  rcases hmaj.diagonal c.toTwoBreakerFree c.toStronglyMaximalStaircase with h | h
  · exact hsb (h.complete b₀ (Or.inr rfl))
  · exact hst (h.complete t (Or.inl ht))

/-- Two distinct nonadjacent vertices of `Y ∪ B`, the first of which misses `b₀`, are joined by an
even path with interior in `A ∪ C`. -/
private theorem exists_even_path_of_not_adj_b₀
    (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) {s t : V}
    (hs : s ∈ breakerCompleteSet G A C B x ∪ B) (ht : t ∈ breakerCompleteSet G A C B x ∪ B)
    (hst : ¬ G.Adj s t) (hne : s ≠ t) (hsb : ¬ G.Adj s b₀) :
    ∃ p : List V, IsPathFrom G p s t ∧ (∀ z ∈ interior p, z ∈ A ∪ C) ∧ Even (pathLength p) := by
  replace hs := hs.resolve_right fun h => hsb (c.isBanister.isRightStar.complete s h).symm
  rcases ht with ht | ht
  · obtain ⟨a, ha⟩ := c.stepConnected.left_nonempty
    have hP : IsPathList G [s, a, t] :=
      isPathList_of_two_edges hne (hs.2 a (Or.inl ha)) (ht.2 a (Or.inl ha)).symm hst
    exact ⟨[s, a, t], ⟨hP, rfl, rfl⟩, List.forall_mem_singleton.mpr (Or.inl ha),
      (by decide : Even 2)⟩
  · obtain ⟨a, R, b, hR, htR⟩ := c.stepConnected.exists_rung t (Or.inl (Or.inr ht))
    obtain rfl := hR.eq_right t htR ht
    have hP := (c.isLeftStar_of_not_adj hs ht hsb hst).isPathFrom_cons_rung hR
    refine ⟨s :: R, hP, fun z hz => ?_, ?_⟩
    · obtain ⟨hzR, hzs, hzt⟩ := hP.mem_interior_iff.mp hz
      exact hR.swap.mem_right_or_middle
        (List.mem_reverse.mpr ((List.mem_cons.mp hzR).resolve_left hzs)) hzt
    · rw [pathLength_cons, hR.isPathFrom.isPathList.length_eq_pathLength_add_one]
      exact ((odd_rungs_and_odd_banister G c.isBerge c.not_isEvenPrism A C B c.stepConnected
        a₀ b₀ R₀ c.isBanister).1 a R t hR).add_one

/-- Any two distinct nonadjacent vertices of `Y ∪ B` are joined by an even path with interior in
`A ∪ C`. -/
theorem exists_even_path (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) {u v : V}
    (hu : u ∈ breakerCompleteSet G A C B x ∪ B) (hv : v ∈ breakerCompleteSet G A C B x ∪ B)
    (huv : ¬ G.Adj u v) (hne : u ≠ v) :
    ∃ p : List V, IsPathFrom G p u v ∧ (∀ z ∈ interior p, z ∈ A ∪ C) ∧ Even (pathLength p) := by
  by_cases hub : G.Adj u b₀
  · by_cases hvb : G.Adj v b₀
    · obtain ⟨p, hp, hint⟩ := c.connectedSet_left_union_middle.exists_path_interior_in
        (c.exists_adj_left_or_middle hu) (c.exists_adj_left_or_middle hv)
      exact ⟨p, hp, hint, even_pathLength_of_common_neighbour c.isBerge hp huv hub.symm hvb.symm
        fun z hz => c.isBanister.isRightStar.anticomplete z (hint z hz)⟩
    · obtain ⟨p, hp, hint, heven⟩ :=
        c.exists_even_path_of_not_adj_b₀ hv hu (fun h => huv h.symm) hne.symm hvb
      exact ⟨p.reverse, hp.reverse, fun z hz => hint z (mem_interior_reverse.mp hz),
        by rwa [pathLength_reverse]⟩
  · exact c.exists_even_path_of_not_adj_b₀ hu hv huv hne hub

end ThreeBreakerContext

end PaperLib.PerfectGraph
