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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CrossedPairExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# Neither end of a diagonal antipath sees its end of the banister

Let `q₁` miss `a₀` and let `q_k` miss `b₀`. Suppose `q_k` sees `a ∈ A`, and take `b ∈ B` not
adjacent to `a`. Then `a` and `b` are complete to the antipath. Since there is no 2-breaker, the
theorem of Roussel and Rubio gives two vertices of the antipath that form a leap for the path
`a-R₀-b`, and these are `q₁` and `q_k`. They enlarge the strip, against maximality. So `q_k` misses
`A`, and the theorem on vertices outside a staircase makes it a right-star.

## Main results

* `IsDiagonalAntipath.isRightStar_last_of_nonadj_ends`: `q_k` is a right-star

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.5)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

namespace IsDiagonalAntipath

variable {V : Type*} [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ q₁ qk : V}
  {R₀ q : List V}

/-- Let `G` be Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker, and
let `q₁-⋯-q_k` be a diagonal antipath of a strongly maximal staircase. If `a₀` misses `q₁` and `b₀`
misses `q_k`, then `q_k` has no neighbour in `A`. -/
private theorem not_adj_left_last (hG : TwoBreakerFree G)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) (ha₀ : ¬ G.Adj a₀ q₁) (hb₀ : ¬ G.Adj b₀ qk)
    {a : V} (ha : a ∈ A) : ¬ G.Adj a qk := by
  intro haq
  have hS := hK.stepConnected
  have hban := hK.isBanister
  have h3 := hK.three_le_length
  obtain ⟨ha₀R, hb₀R⟩ := hban.isPathFrom.ends_mem
  have hne : a₀ ≠ b₀ := hban.isPathFrom.ends_ne (by omega)
  have hb₀Q := h.complete_left (x := b₀) (Or.inr rfl)
  obtain ⟨b, hb, hab⟩ := hS.exists_not_adj_right ha
  have hane := hS.disjoint_left_right.ne_of_mem ha hb
  have haQ := h.vertexComplete_of_adj_last (Or.inl ha) haq
  -- The vertices `a₀` and `b₀` make the antipath odd. If `b` missed `q₁`, then `b₀, a, b` would
  -- make it even.
  have hbq : G.Adj b q₁ := by
    by_contra hbq
    exact Nat.not_even_iff_odd.mpr (h.odd_pathLength hG.isBerge
      (h.complete_right (Or.inr rfl)) hb₀Q ha₀ hb₀
      (hban.isPathFrom.not_adj_of_two_le_pathLength (by omega)))
      (h.even_pathLength hG.isBerge
        (h.complete_right (Or.inl hb)) hb₀Q hbq hb₀ (hban.isRightStar.complete b hb).symm haQ hab
        (fun h => hban.isRightStar.anticomplete a (Or.inl ha) h.symm))
  have hbQ := h.vertexComplete_of_adj_first (Or.inl hb) hbq
  have hanti : AnticonnectedSet G {z | z ∈ q} :=
    h.isAntipathFrom.isAntipathList.anticonnectedSet_setOf_mem
  have hnot : ∀ z ∈ R₀, ¬ VertexComplete G z {z | z ∈ q} := fun z hz hzQ => hG.not_isTwoBreaker
    ⟨A, C, B, a₀, R₀, b₀, _, hK, fun _ => h.notMem, hanti, ⟨a, ha, haQ⟩, ⟨b, hb, hbQ⟩,
      fun hc => ha₀ (hc q₁ h.first_mem), fun hc => hb₀ (hc qk h.last_mem), z, hz, hzQ⟩
  obtain ⟨x, hx, y, hy, hleap⟩ := exists_leap_of_long_odd_path hG.isBerge
    (hban.isPathFrom_cons_concat ha hb hab) (odd_pathLength_cons_append_singleton a b
      (odd_rungs_and_odd_banister G hG.isBerge hG.not_isEvenPrism A C B hS a₀ b₀ R₀ hban).2)
    (by rw [pathLength_cons_append_singleton_of_ne_nil a b hban.isPathFrom.ne_nil]; omega) hanti
    (by rwa [interior_cons_append_singleton]) haQ hbQ
  obtain ⟨hxR, hyR⟩ := hleap.adj_iff_of_cons_concat hban.isPathFrom
  -- The first vertex of the leap misses `b₀` and the second one misses `a₀`.
  obtain rfl : x = qk := by_contra fun hxk =>
    hne ((hxR b₀ hb₀R).mp ((h.leftDiagonal hx hxk).complete b₀ (Or.inr rfl))).symm
  obtain rfl : y = q₁ := by_contra fun hy₁ =>
    hne ((hyR a₀ ha₀R).mp ((h.rightDiagonal hy hy₁).complete a₀ (Or.inr rfl)))
  exact hK.false_of_crossed_pair hban h3 hleap.not_adj
    (fun b hb => h.last.1.complete b (Or.inl hb)) (fun a ha => h.first.1.complete a (Or.inl ha))
    ha hb haq.symm hbq.symm hab ⟨fun hz => h.last.1.notMem (Or.inl hz), hxR⟩
    ⟨fun hz => h.first.1.notMem (Or.inl hz), hyR⟩

/-- Let `G` be Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker, and
let `q₁-⋯-q_k` be a diagonal antipath of a strongly maximal staircase. If `a₀` misses `q₁` and `b₀`
misses `q_k`, then `q_k` is a right-star. -/
theorem isRightStar_last_of_nonadj_ends (hG : TwoBreakerFree G)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (h : IsDiagonalAntipath G A C B a₀ R₀ b₀ q q₁ qk) (ha₀ : ¬ G.Adj a₀ q₁) (hb₀ : ¬ G.Adj b₀ qk) :
    IsRightStar G A C B qk :=
  (isRightStar_or_major_of_vertexComplete hG.toOneBreakerFree hK.toMaximalStaircase
    h.last.1.notMem fun b hb => h.last.1.complete b (Or.inl hb)).resolve_right fun hmaj =>
    let ⟨_, ha, haq⟩ := hmaj.exists_adj_left
    h.not_adj_left_last hG hK ha₀ hb₀ ha haq.symm

end IsDiagonalAntipath

end PaperLib.PerfectGraph
