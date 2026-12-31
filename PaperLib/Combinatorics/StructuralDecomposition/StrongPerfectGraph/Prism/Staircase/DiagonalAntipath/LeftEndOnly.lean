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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.CompleteInteriorVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StarAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.AnticonnectedAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# Only the first antipath end sees its banister end

Let `q₁` see `a₀` and let `q_k` miss `b₀`. Some interior vertex `t` of the banister is complete to
the antipath, so the theorem on anticonnected sets attached to a step-connected strip makes `q₁` a
left-star. Suppose `q_k` is not a right-star. A parity argument shows that `q_k` is complete to `A`.
Then `b₀-q_k-⋯-q₁` is an antipath between two stars whose interior is complete to the strip, and `t`
is complete to all its vertices but `b₀`. This is impossible in a strongly maximal staircase.

## Main results

* `IsDiagonalAntipath.stars_of_adj_left_end`: the ends are stars

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

namespace IsDiagonalAntipath

variable {V : Type*} [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ q₁ qk : V}
  {R₀ q : List V}

/-- Let `q₁` be a left-star, let the antipath have even length, let `b₀` miss `q_k`, and let some
interior vertex of the banister be complete to the antipath. If `q_k` has a neighbour in `A`, then
it is complete to `A`. Otherwise some step has left ends `a₁` and `a₂` such that `q_k` sees `a₁` and
misses `a₂`. The rung at `a₁` gives an interior vertex `u` of the banister that misses only `q₁`.
Since `a₂` misses only `q_k` and is not adjacent to `u`, the antipath has odd length. -/
private theorem vertexComplete_last_left (hG : IsBerge G) (hK : IsStaircase G A C B a₀ R₀ b₀)
    (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) (hleft : IsLeftStar G A C B q₁)
    (heven : Even (pathLength q)) (hb₀ : ¬ G.Adj b₀ qk) {t : V} (ht : t ∈ interior R₀)
    (htq : VertexComplete G t {z | z ∈ q}) (hA : ∃ a ∈ A, G.Adj a qk) :
    ∀ a ∈ A, G.Adj a qk := by
  by_contra! hno
  have hS := hK.stepConnected
  have hban := hK.isBanister
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, ha₁, ha₂⟩ := hS.exists_step_left (p := (G.Adj · qk)) hA hno
  have ha₂A := hstep.rung₂.left_mem
  obtain ⟨u, hu, huq, huq₁⟩ := h.exists_interior_missing_first hG hban hleft
    heven hb₀ ht htq hstep.rung₁ ha₁
  exact Nat.not_even_iff_odd.mpr (h.odd_pathLength hG
    huq (h.complete_left (Or.inl ha₂A)) huq₁ ha₂
    (hban.interior_anticomplete hu (Or.inl (Or.inl ha₂A)))) heven

/-- Let `G` be Berge with no appearance of `K₄`, no even prism and no 1-breaker, and let `q₁-⋯-q_k`
be a diagonal antipath of a strongly maximal staircase. If `a₀` sees `q₁` and `b₀` misses `q_k`,
then `q₁` is a left-star and `q_k` is a right-star. -/
theorem stars_of_adj_left_end (hG : OneBreakerFree G)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) (ha₀ : G.Adj a₀ q₁) (hb₀ : ¬ G.Adj b₀ qk) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qk := by
  have hS := hK.stepConnected
  have hban := hK.isBanister
  have h3 := hK.three_le_length
  obtain ⟨heven, t, ht, htq⟩ := h.even_and_exists_complete_interior hG.isBerge hG.not_isEvenPrism
    hK.toIsStaircase ha₀ hb₀
  have hleft : IsLeftStar G A C B q₁ := by
    by_contra hnot
    obtain ⟨b, hb, hbq⟩ := h.exists_not_adj_first ha₀
    exact no_anticonnected_set_between_stars hG.toEvenPrismFree (hban.isStarLink hS h3)
      h.isAntipathFrom.isAntipathList.anticonnectedSet_setOf_mem
      (fun z hz hz' => h.notMem hz (Or.inr hz')) ⟨qk, h.last_mem, hb₀⟩
      ⟨b, hb, q₁, h.first_mem, hbq⟩ (h.vertexComplete_of_adj_first (Or.inr rfl) ha₀)
      (fun z hz => ⟨t, ht, (htq z hz).symm⟩) (fun z hz => h.exists_adj_strip hS hz)
      fun z hz hs => hnot (h.isLeftStar_first hS hz hs)
  refine ⟨hleft, by_contra fun hright => ?_⟩
  obtain ⟨a, ha, haq⟩ := ((isRightStar_or_major_of_vertexComplete hG
    hK.toMaximalStaircase h.last.1.notMem fun b hb =>
      h.last.1.complete b (Or.inl hb)).resolve_left hright).exists_adj_left
  have hkA := h.vertexComplete_last_left hG.isBerge hK.toIsStaircase hleft heven hb₀ ht htq
    ⟨a, ha, haq.symm⟩
  have hb₀q : b₀ ∉ q := fun hz => h.notMem hz (Or.inl hban.last_mem)
  have hT : IsAntipathFrom G (b₀ :: q.reverse) b₀ q₁ :=
    h.isAntipathFrom.reverse.cons (fun he => hb₀q (he ▸ h.last_mem))
      fun z hz => ⟨fun hn => by_contra fun hzk =>
        hn (h.complete_left (Or.inr rfl) z ⟨List.mem_reverse.mp hz, hzk⟩), fun he => he ▸ hb₀⟩
  have hq2 := h.isAntipathFrom.two_le_length_of_ends_ne h.ne
  refine (stronglyMaximalStaircase_swap.mp hK).not_complete_of_star_antipath hG.isBerge
    hG.not_isEvenPrism hban.swap (isLeftStar_swap.mp hleft) hT ?_ (fun z hz => ?_)
    (List.mem_reverse.mpr (interior_subset ht))
    (hban.isPathFrom.mem_interior_iff.mp ht).2.1
    fun z hz hzb => htq z (List.mem_reverse.mp ((List.mem_cons.mp hz).resolve_left hzb))
  · rwa [pathLength_cons, List.length_reverse]
  · obtain ⟨hz, hzb, hz₁⟩ := hT.mem_interior_iff.mp hz
    have hzq := List.mem_reverse.mp ((List.mem_cons.mp hz).resolve_left hzb)
    rintro x (hx | hx)
    · exact (h.rightDiagonal hzq hz₁).complete x (Or.inl hx)
    · by_cases hzk : z = qk
      · exact hzk ▸ (hkA x hx).symm
      · exact (h.leftDiagonal hzq hzk).complete x (Or.inl hx)

end IsDiagonalAntipath

end PaperLib.PerfectGraph
