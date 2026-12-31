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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.RightSequence.FirstMiss
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.LeftStarBanister.MajorOrBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase

/-!
# The complement of one side is not connected

The setting is that of `ThreeBreakerContext`. This file shows that the complement of `X ∪ Y ∪ B` is
not connected, because no component of it contains both `b₀` and a vertex of `A ∪ C`. Otherwise some
connected set `F` outside the strip and outside `X ∪ Y ∪ B` contains `b₀` and has a neighbour in
`A ∪ C`. By statement 12.3 the set `F` contains a major vertex or a banister. In both cases there is
a longer right-sequence, or a left-star that sees a vertex of `B`.

## Main results

* `ThreeBreakerContext.not_connectedSet_compl`: the complement of `X ∪ Y ∪ B` is not connected

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ v : V} {R₀ x : List V}

namespace ThreeBreakerContext

/-- Every major vertex lies in `X ∪ Y ∪ B`. Suppose `v` does not. If `v` is complete to `B`, then
`x` followed by `v` is a longer right-sequence. If not, then `v` is left-diagonal. The terms of `x`
see `a₀`, so the trajectory of `v` shows that `v` is a left-star. But `v` has a neighbour in `B`. -/
private theorem mem_breakerSide_of_major [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    (hv : MajorForStaircase G A C B R₀ v) : v ∈ breakerSide G A C B x := by
  by_contra hvW
  have hvx : v ∉ x := fun h => hvW (Or.inl h)
  have hmiss := exists_not_adj_of_notMem_breakerSide hvW fun h => hv.notMem (Or.inr h)
  by_cases hvB : VertexComplete G v B
  · obtain ⟨a, ha, hva⟩ := hv.exists_adj_left
    exact c.not_isRightSequence_concat v
      (c.isRightSequence.concat hvx hvB hmiss fun h => absurd hva (h a ha))
  · have hvr : ¬ RightDiagonal G A C B a₀ R₀ v := fun h => hvB fun b hb => h.complete b (Or.inl hb)
    have hvl := (hv.diagonal c.toTwoBreakerFree
      c.toStronglyMaximalStaircase).resolve_right hvr
    obtain ⟨i, hi⟩ := exists_isBirth (hmiss fun a ha => hvl.complete a (Or.inl ha))
    obtain ⟨-, -, -, hstar, -⟩ := hvl.exists_isTrajectoryPath c.toTwoBreakerFree
      c.toStronglyMaximalStaircase c.isRightSequence hvr hvx hi
      fun y hy => c.adj_a₀ y (List.mem_of_mem_take hy)
    obtain ⟨b, hb, hvb⟩ := hv.exists_adj_right
    exact hstar.anticomplete b (Or.inl hb) hvb

/-- If the left end `s` of a banister lies outside `X ∪ Y ∪ B`, then the right end `r` is a term of
`x`. Otherwise `x` followed by `r` is a longer right-sequence. -/
private theorem mem_of_isBanister (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) {r s : V}
    {Q : List V} (h : IsBanister G A C B s Q r) (hs : s ∉ breakerSide G A C B x) : r ∈ x := by
  by_contra hr
  obtain ⟨a, ha⟩ := c.stepConnected.left_nonempty
  exact c.not_isRightSequence_concat r (c.isRightSequence.concat hr h.isRightStar.complete
    (fun hrA => absurd (hrA a ha) (h.isRightStar.anticomplete a (Or.inl ha))) fun _ =>
      ⟨s, Q, h, exists_not_adj_of_notMem_breakerSide hs h.isLeftStar.notMem h.isLeftStar.complete⟩)

/-- The complement of `X ∪ Y ∪ B` is not connected. Otherwise let `F` be the component of `b₀` in
the complement without `A ∪ C`. Some vertex of `A ∪ C` has a neighbour in `F`, so `F` contains a
major vertex or a banister. -/
theorem not_connectedSet_compl [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) :
    ¬ ConnectedSet G (breakerSide G A C B x)ᶜ := by
  intro hconn
  have hb₀ := c.b₀_notMem_breakerSide
  have hb₀S := c.isBanister.isRightStar.notMem
  obtain ⟨F, hF, hb₀F⟩ := exists_isComponent_mem G ((breakerSide G A C B x)ᶜ \ (A ∪ C))
    ⟨hb₀, fun h => hb₀S (h.imp_left Or.inl)⟩
  have hFS : F ⊆ (B ∪ A ∪ C)ᶜ := by
    rintro f hf ((h | h) | h)
    · exact (hF.subset hf).1 (Or.inr (Or.inr h))
    · exact (hF.subset hf).2 (Or.inl h)
    · exact (hF.subset hf).2 (Or.inr h)
  obtain ⟨a, ha⟩ := c.stepConnected.left_nonempty
  have haW := c.notMem_breakerSide a (Or.inl ha)
  obtain ⟨f, -, hf, z, hzW, hzF, hfz⟩ := (hconn.reachableIn subset_rfl hb₀
    haW).exists_adj_of_mem_of_notMem hb₀F fun h => (hF.subset h).2 (Or.inl ha)
  have hz : z ∈ A ∪ C := by_contra fun h => hzF (hF.mem_of_adj hf ⟨hzW, h⟩ hfz)
  rcases major_or_banister_of_leftStar c.toOneBreakerFree c.swap.toMaximalStaircase hFS
      hF.connectedSet ⟨b₀, hb₀F, c.swap.isBanister.isLeftStar⟩
      ⟨f, hf, z, hz, hfz⟩ with ⟨v, hv, hmaj⟩ | ⟨r, s, Q, hQ, hban⟩
  · exact (hF.subset hv).1 (c.mem_breakerSide_of_major (majorForStaircase_swap.mpr hmaj))
  · obtain ⟨hrQ, hsQ⟩ := hban.isPathFrom.ends_mem
    exact (hF.subset (hQ r hrQ)).1
      (Or.inl (c.mem_of_isBanister hban.swap (hF.subset (hQ s hsQ)).1))

end ThreeBreakerContext

end PaperLib.PerfectGraph
