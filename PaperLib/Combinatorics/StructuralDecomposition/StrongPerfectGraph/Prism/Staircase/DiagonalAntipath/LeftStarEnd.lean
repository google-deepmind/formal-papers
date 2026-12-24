/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.AnticonnectedAttachments
import Mathlib.Tactic.TypeStar

/-!
# The first antipath end is a left star

When some interior vertex `t` of the banister is complete to the antipath, every antipath vertex has
a neighbour in the interior of the banister. The theorem on anticonnected sets attached to a
step-connected strip then says that the antipath contains a left star, and it must be `q₁`.

## Main results

* `isLeftStar_first_of_complete_interior`: `q₁` is a left star

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Suppose `G` is Berge with no appearance of `K₄` and no even prism. Let the
staircase be strongly maximal, and let `q₁-⋯-q_k` be an antipath whose interior vertices are
left-diagonal and right-diagonal, with `q₁` left-diagonal and not right-diagonal and `q_k`
right-diagonal and not left-diagonal. If `q₁` sees `a₀`, `q_k` misses `b₀`, and some interior vertex
`t` of the banister is complete to the antipath, then `q₁` is a left star. -/
theorem isLeftStar_first_of_complete_interior [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (q : List V) (q₁ qk : V) (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧
      ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧
      ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hqa₀ : G.Adj q₁ a₀) (hqkb₀ : ¬ G.Adj qk b₀)
    (t : V) (htint : t ∈ interior R₀)
    (htQ : VertexComplete G t {z : V | z ∈ q}) :
    IsLeftStar G A C B q₁ := by
  classical
  by_contra hnleft
  have hstair := hK.1.1
  have hS := hstair.stepConnected
  have hban := hstair.isBanister
  let F : Set V := {z : V | z ∈ interior R₀}
  let Q : Set V := {z : V | z ∈ q}
  obtain ⟨hFsub, hFconn, hFant, ⟨fL, hfLF, ha₀fL⟩, ⟨fR, hfRF, hb₀fR⟩⟩ :=
    banister_interior_data hban hstair.three_le_length
  have hQanti : AnticonnectedSet G Q := anticonnectedSet_setOf_mem_of_isAntipathList hq.isPathList
  have hQsub : Q ⊆ ((A ∪ B ∪ C) ∪ F)ᶜ := by
    intro z hz hmem
    have hzout := not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 hz
    rcases hmem with hzS | hzF
    · exact hzout (Or.inr hzS)
    · exact hzout (Or.inl (interior_subset hzF))
  have ha₀Q : VertexComplete G a₀ Q := by
    intro z hz
    by_cases hz₁ : z = q₁
    · exact hz₁ ▸ hqa₀.symm
    · exact ((rightDiagonal_of_mem_ne_first hq hqint hqk.1 hz hz₁).2 a₀ (Or.inr rfl)).symm
  have hBmiss : ∃ b ∈ B, ¬ G.Adj q₁ b := by
    by_contra hno
    push Not at hno
    exact hq₁.2 ⟨hq₁.1.1, fun x hx => hx.elim (hno x) (fun h => h ▸ hqa₀)⟩
  have hQstripNbr : ∀ z ∈ Q, ∃ w ∈ A ∪ B ∪ C, G.Adj z w := by
    intro z hz
    by_cases hz₁ : z = q₁
    · obtain ⟨a, haA⟩ := hS.nonempty.1
      exact ⟨a, Or.inl (Or.inl haA), hz₁ ▸ hq₁.1.2 a (Or.inl haA)⟩
    · obtain ⟨b, hbB⟩ := hS.nonempty.2
      exact ⟨b, Or.inl (Or.inr hbB),
        (rightDiagonal_of_mem_ne_first hq hqint hqk.1 hz hz₁).2 b (Or.inl hbB)⟩
  have hQnoLeft : ∀ z ∈ Q, ¬ IsLeftStar G A C B z := by
    intro z hz hstar
    by_cases hz₁ : z = q₁
    · exact hnleft (hz₁ ▸ hstar)
    · obtain ⟨b, hbB⟩ := hS.nonempty.2
      exact hstar.anticomplete b (Or.inl hbB)
        ((rightDiagonal_of_mem_ne_first hq hqint hqk.1 hz hz₁).2 b (Or.inl hbB))
  refine no_anticonnected_set_between_stars G hG hK4 hprism A C B hS F hFsub
    hFconn hFant ⟨Q, hQsub, hQanti, ?_, ?_, ?_, ?_, hQstripNbr, hQnoLeft⟩
  · exact ⟨b₀, hban.isRightStar, ⟨fR, hfRF, hb₀fR⟩,
      qk, List.mem_of_mem_getLast? hq.getLast?_eq, fun h => hqkb₀ h.symm⟩
  · obtain ⟨b, hbB, hqb⟩ := hBmiss
    exact ⟨b, hbB, q₁, List.mem_of_mem_head? hq.head?_eq, fun h => hqb h.symm⟩
  · exact ⟨a₀, hban.isLeftStar, ⟨fL, hfLF, ha₀fL⟩, ha₀Q⟩
  · exact fun z hz => ⟨t, htint, (htQ z hz).symm⟩

end PaperLib.PerfectGraph
