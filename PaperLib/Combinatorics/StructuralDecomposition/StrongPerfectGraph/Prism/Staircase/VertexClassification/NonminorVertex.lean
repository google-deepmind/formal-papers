/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.LeftEndRightDiagonal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.LeftStarCriterion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OneBreakerFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts

/-!
# Vertices that are not minor for a staircase

Let `v` be a vertex outside a maximal staircase that is not minor. This file shows that `v` is a
star, diagonal or central.

Suppose first that `v` has a neighbour in the interior of the banister. If `v` is not a star, then
it is complete to `B` or adjacent to `b₀`, by statement 11.2, and it is complete to `A` or adjacent
to `a₀`. So the claim holds, except when `v` is adjacent to `a₀` and `b₀` and complete to neither
`A` nor `B`. In that case the interior of the banister and `{v}` form a 1-breaker.

Now suppose that `v` has no such neighbour. The banister is odd, so `v` is not adjacent to both `a₀`
and `b₀`. If `v` sees `a₀`, then it also sees `B ∪ C`, because it is not minor, and it is
right-diagonal. The other case is the same with the two sides exchanged.

## Main results

* `IsStaircase.not_minor_iff`: the neighbours of a vertex that is not minor
* `star_or_diagonal_or_central_of_not_minor`: such a vertex is a star, diagonal or central

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ v : V} {R₀ : List V}

/-- A vertex outside the staircase is not minor if and only if it has a neighbour in `A ∪ C` and a
neighbour on `R₀` other than `a₀`, or a neighbour in `B ∪ C` and a neighbour on `R₀` other than
`b₀`. -/
theorem IsStaircase.not_minor_iff (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hv : v ∉ staircaseVertices A C B R₀) : ¬ MinorForStaircase G A C B a₀ R₀ b₀ v ↔
      ((∃ u ∈ A ∪ C, G.Adj v u) ∧ ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj v r) ∨
        (∃ u ∈ B ∪ C, G.Adj v u) ∧ ∃ r ∈ R₀, r ≠ b₀ ∧ G.Adj v r := by
  rw [MinorForStaircase, and_iff_right hv, ← attachments_singleton, hK.not_localForStaircase_iff]
  simp [CrossesFrom]

/-- A vertex that is major for a staircase is not minor for it. -/
theorem IsStaircase.not_minor_of_major (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hv : MajorForStaircase G A C B R₀ v) : ¬ MinorForStaircase G A C B a₀ R₀ b₀ v := by
  obtain ⟨hv, ⟨x, hx, hvx⟩, ⟨y, hy, hvy⟩, z, hz, hvz⟩ := hv
  rw [hK.not_minor_iff hv]
  by_cases hza : z = a₀
  · exact Or.inr ⟨⟨y, Or.inl hy, hvy⟩, z, hz,
      fun h => hK.isBanister.ends_ne ⟨x, hx⟩ (hza.symm.trans h), hvz⟩
  · exact Or.inl ⟨⟨x, Or.inl hx, hvx⟩, z, hz, hza, hvz⟩

/-- A vertex outside a staircase that sees the strip and the interior of the banister is a star,
diagonal or central, if there is no 1-breaker. -/
private theorem star_or_diagonal_or_central_of_adj_interior (hG : OneBreakerFree G)
    (hK : IsStaircase G A C B a₀ R₀ b₀) (hv : v ∉ staircaseVertices A C B R₀)
    (hvS : ∃ x ∈ A ∪ B ∪ C, G.Adj v x) (hint : ∃ x ∈ interior R₀, G.Adj v x) :
    IsLeftStar G A C B v ∨ IsRightStar G A C B v ∨ LeftDiagonal G A C B R₀ b₀ v ∨
      RightDiagonal G A C B a₀ R₀ v ∨ CentralForStaircase G A C B a₀ R₀ b₀ v := by
  have hF := hK.isBanister.isStarLink hK.stepConnected hK.three_le_length
  have hF' := hF.swap
  obtain ⟨ha₀, hb₀⟩ := hK.isBanister.isPathFrom.ends_mem
  have hvR : v ∉ R₀ := fun h => hv (Or.inl h)
  have hvS' : v ∉ A ∪ B ∪ C := fun h => hv (Or.inr h)
  have hne : v ≠ a₀ ∧ v ≠ b₀ := ⟨fun h => hvR (h ▸ ha₀), fun h => hvR (h ▸ hb₀)⟩
  by_cases hl : IsLeftStar G A C B v
  · exact Or.inl hl
  by_cases hr : IsRightStar G A C B v
  · exact Or.inr (Or.inl hr)
  have hr' := mt isRightStar_swap.mpr hr
  have hB := hF.vertexComplete_right_of_not_isLeftStar hG.isBerge hG.not_appears hint
    hvS hl hne.2
  have hA : ¬ G.Adj v a₀ → VertexComplete G v A := hF'.vertexComplete_right_of_not_isLeftStar
    hG.isBerge hG.not_appears hint (Set.union_comm A B ▸ hvS) hr' hne.1
  refine Or.inr (Or.inr ?_)
  by_cases ha : G.Adj v a₀ <;> by_cases hb : G.Adj v b₀
  · -- If `v` is complete to neither `A` nor `B`, then there is a 1-breaker.
    by_cases hvA : VertexComplete G v A
    · exact Or.inl (hK.leftDiagonal hvA hb)
    by_cases hvB : VertexComplete G v B
    · exact Or.inr (Or.inl (hK.rightDiagonal hvB ha))
    have hK4' := noNondegenerateK4Appearance_of_not_appears hG.not_appears
    obtain ⟨b, hbB, hvb⟩ := hF.exists_adj_right_of_not_isLeftStar hG.isBerge hK4' hint hvS hl
    simp only [VertexComplete, not_forall] at hvA hvB
    obtain ⟨x, hx, hvx⟩ := hvA
    obtain ⟨y, hy, hvy⟩ := hvB
    exact absurd ⟨A, C, B, _, {v}, {
      stepConnected := hF.stepConnected
      link_notMem := hF.notMem
      link_connectedSet := hF.connectedSet
      link_anticomplete := hF.anticomplete
      exists_isRightStar := ⟨b₀, hF.isRightStar, hF.exists_adj_right⟩
      notMem := Set.forall_mem_singleton.mpr
        fun h => h.elim hvS' fun h => hvR (interior_subset h)
      anticonnectedSet := anticonnectedSet_singleton v
      exists_not_adj_left := ⟨x, hx, v, rfl, fun h => hvx h.symm⟩
      exists_not_adj_right := ⟨y, hy, v, rfl, fun h => hvy h.symm⟩
      exists_adj_link := Set.forall_mem_singleton.mpr hint
      exists_adj_strip := Set.forall_mem_singleton.mpr hvS
      exists_isLeftStar := ⟨a₀, hF.isLeftStar, hF.exists_adj_left,
        Set.forall_mem_singleton.mpr ha.symm⟩
      not_isLeftStar := Set.forall_mem_singleton.mpr hl }⟩ hG.not_isOneBreaker
  · exact Or.inr (Or.inl (hK.rightDiagonal (hB hb) ha))
  · exact Or.inl (hK.leftDiagonal (hA ha) hb)
  · exact Or.inr (Or.inr ⟨hv, fun x hx => hx.elim (hA ha x) (hB hb x), ha, hb⟩)

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. A vertex
outside a maximal staircase that is not minor is a star, diagonal or central. -/
theorem star_or_diagonal_or_central_of_not_minor (hG : OneBreakerFree G)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) (hv : v ∉ staircaseVertices A C B R₀)
    (hmin : ¬ MinorForStaircase G A C B a₀ R₀ b₀ v) :
    IsLeftStar G A C B v ∨ IsRightStar G A C B v ∨ LeftDiagonal G A C B R₀ b₀ v ∨
      RightDiagonal G A C B a₀ R₀ v ∨ CentralForStaircase G A C B a₀ R₀ b₀ v := by
  have hcross := (hK.not_minor_iff hv).mp hmin
  by_cases hint : ∃ x ∈ interior R₀, G.Adj v x
  · exact star_or_diagonal_or_central_of_adj_interior hG hK.toIsStaircase hv
      (hcross.elim (fun ⟨⟨u, hu, h⟩, _⟩ => ⟨u, hu.imp_left Or.inl, h⟩)
        fun ⟨⟨u, hu, h⟩, _⟩ => ⟨u, hu.imp_left Or.inr, h⟩) hint
  -- The banister is odd, so `v` sees at most one of its ends.
  have hR := hK.isBanister.isPathFrom
  have hab : G.Adj v a₀ → ¬ G.Adj v b₀ := fun ha hb =>
    hint (exists_adj_interior_of_odd_pathLength hG.isBerge hR
      (hR.not_adj_of_two_le_pathLength (le_trans (by decide) hK.three_le_length)) ha hb
        (odd_rungs_and_odd_banister G hG.isBerge hG.not_isEvenPrism A C B hK.stepConnected a₀ b₀ R₀
          hK.isBanister).2)
  push Not at hint
  have hends : ∀ r ∈ R₀, G.Adj v r → r = a₀ ∨ r = b₀ := fun r hr hvr =>
    (hR.eq_or_eq_or_mem_interior hr).imp_right fun h => h.resolve_right fun h => hint r h hvr
  refine Or.inr (Or.inr ?_)
  rcases hcross with ⟨hu, r, hr, hne, hvr⟩ | ⟨hu, r, hr, hne, hvr⟩
  · obtain rfl := (hends r hr hvr).resolve_left hne
    exact Or.inl (leftDiagonal_swap.mpr
      (rightDiagonal_of_adj_left_end_off_banister hG.toEvenPrismFree
      (maximalStaircase_swap.mp hK) (staircaseVertices_swap_ends A C B R₀ ▸ hv) hvr
      (fun h => hab h hvr) (fun x hx => hint x (mem_interior_reverse.mp hx)) hu))
  · obtain rfl := (hends r hr hvr).resolve_right hne
    exact Or.inr (Or.inl (rightDiagonal_of_adj_left_end_off_banister hG.toEvenPrismFree hK hv hvr
      (hab hvr) hint hu))

end PaperLib.PerfectGraph
