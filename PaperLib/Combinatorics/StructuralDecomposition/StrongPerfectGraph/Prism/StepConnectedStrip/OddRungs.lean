/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# Rungs and banisters are odd

In a Berge graph with no even prism, every rung of a step-connected strip has odd length, and so
does every banister. A rung and the banister close a hole, and two rungs of a step with the banister
form a prism.

## Main results

* `IsBanister.isHoleList_append_rung`: the hole made of a banister and a rung
* `odd_rungs_and_odd_banister`: rungs and banisters are odd

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 11.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}

/-- A banister `a₀-R₀-b₀` and a rung `a-R-b` read backwards close a hole. -/
theorem IsBanister.isHoleList_append_rung
    (hban : IsBanister G A C B a₀ R₀ b₀) {a b : V} {R : List V}
    (hr : IsRungOfStrip G A C B a R b) : IsHoleList G (R₀ ++ R.reverse) := by
  have hlen0 : 2 ≤ R₀.length := hban.isPathFrom.two_le_length_of_ends_ne
    (hban.ends_ne ⟨a, hr.left_mem⟩)
  have hlenR : 2 ≤ R.length :=
    hr.isPathFrom.two_le_length_of_ends_ne (hr.ends_ne hban.disjoint)
  exact hban.isPathFrom.isHoleList_append_reverse hr.isPathFrom
    (fun x hx hx' => hban.notMem x hx (hr.mem_strip x hx'))
    (hban.adj_rung_iff hr) (by omega)

/-- If a banister has odd length in a Berge graph, then every rung of the strip has odd length. -/
private theorem rung_odd_of_banister_odd (hBerge : IsBerge G)
    (hban : IsBanister G A C B a₀ R₀ b₀) {a b : V} {R : List V}
    (hr : IsRungOfStrip G A C B a R b) (hodd0 : Odd (pathLength R₀)) :
    Odd (pathLength R) := by
  have h₀ := List.length_pos_of_mem hban.first_mem
  have hR := List.length_pos_of_mem hr.first_mem
  have heven := hBerge.even_of_isHoleList (hban.isHoleList_append_rung hr)
  simp only [List.length_append, List.length_reverse, Nat.even_iff, Nat.odd_iff, pathLength]
    at heven hodd0 ⊢
  omega

/-- Let `G` be Berge with no even prism, let `(A, C, B)` be a step-connected strip, and let
`a₀-R₀-b₀` be a banister. Then every rung of the strip has odd length, and `R₀` has odd length. This
is statement 11.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem odd_rungs_and_odd_banister (G : SimpleGraph V) (hG : IsBerge G)
    (hprism : ¬ ∃ a b R, IsEvenPrism G a b R)
    (A C B : Set V) (hS : StepConnected G A C B)
    (a₀ b₀ : V) (R₀ : List V) (hban : IsBanister G A C B a₀ R₀ b₀) :
    (∀ (a : V) (p : List V) (b : V), IsRungOfStrip G A C B a p b → Odd (pathLength p)) ∧
      Odd (pathLength R₀) := by
  obtain ⟨x, hx⟩ := hS.left_nonempty
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hStep, -⟩ := hS.exists_step x (Or.inl (Or.inl hx))
  have hP := hban.isPrism hStep
  have hodd0 : Odd (pathLength R₀) := hP.odd_pathLength hG (fun heven =>
    hprism ⟨_, _, _, hP, heven⟩) 0
  exact ⟨fun a p b hr => rung_odd_of_banister_odd hG hban hr hodd0, hodd0⟩

end PaperLib.PerfectGraph
