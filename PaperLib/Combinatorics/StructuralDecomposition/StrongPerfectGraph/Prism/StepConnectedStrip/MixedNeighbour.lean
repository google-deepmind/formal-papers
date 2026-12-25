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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StepAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StepTriangle
import Mathlib.Tactic.TypeStar

/-!
# No vertex sees one end of each kind

Take a banister `a₀-R₀-b₀` with interior in a connected set `F`, and a step. No vertex outside the
strip and `F`, with a neighbour in `F`, can see `a₀` and `b₁` while missing `b₀` and `b₂`. Such a
vertex would give an even prism or an appearance of `K₄`.

## Main results

* `false_of_mixed_step_neighbour`: no such vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be Berge with no appearance of `K₄` and no even prism. Let the set `F` link the
left-star `a₀` to the right-star `b₀`, let `a₀-R₀-b₀` be a banister with interior in `F`, and let
`a₁-R₁-b₁`, `a₂-R₂-b₂` be a step. Then no vertex `q` outside the strip and `F`, with a neighbour in
`F`, is adjacent to `a₀` and `b₁` and not adjacent to `b₀` and `b₂`. -/
theorem false_of_mixed_step_neighbour {G : SimpleGraph V} (hG : EvenPrismFree G) {A C B F : Set V}
    {a₀ b₀ : V} (hF : IsStarLink G A C B F a₀ b₀) {R₀ : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    (hR₀F : ∀ w ∈ interior R₀, w ∈ F) {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) {q : V} (hqS : q ∉ A ∪ B ∪ C) (hqF : q ∉ F)
    (hqFnbr : ∃ f ∈ F, G.Adj q f) (ha₀q : G.Adj a₀ q) (hb₁q : G.Adj b₁ q) (hb₀q : ¬ G.Adj b₀ q)
    (hb₂q : ¬ G.Adj b₂ q) :
    False := by
  have hb₁a₁ := (hstep.rung₁.ends_ne hban.disjoint).symm
  have hqb₀ : q ≠ b₀ := fun he =>
    hb₂q (he ▸ (hban.isRightStar.complete b₂ hstep.rung₂.right_mem).symm)
  have hqR₀ : q ∉ R₀ := fun hq => by
    rcases hban.isPathFrom.mem_ends_or_mem_of_interior_subset hR₀F hq with h | h | h
    exacts [ha₀q.ne' h, hqb₀ h, hqF h]
  have hn₂ := hstep.exists_adj_second_rung hG hban (fun hq => hq.elim hqR₀ hqS)
    ⟨a₀, hban.first_mem, hban.ends_ne ⟨a₁, hstep.rung₁.left_mem⟩,
      ha₀q.symm⟩
    ⟨b₁, hstep.rung₁.last_mem, hb₁a₁, hb₁q.symm⟩
  obtain ⟨P, hP, hPavoid, hPint⟩ := hF.exists_path_right hqS hqFnbr ha₀q.ne'
  rcases adj_two_right_ends_of_path hG.isBerge hstep hban.isRightStar hP hqb₀
    (fun x hx hxS => hPavoid x hx (Or.inl hxS)) hPint
    ⟨b₁, hstep.rung₁.last_mem, hb₁a₁, hb₁q.symm⟩ hn₂ with h | h | h
  · exact hb₀q h.1.symm
  · exact hb₀q h.1.symm
  · exact hb₂q h.2.symm

end PaperLib.PerfectGraph
