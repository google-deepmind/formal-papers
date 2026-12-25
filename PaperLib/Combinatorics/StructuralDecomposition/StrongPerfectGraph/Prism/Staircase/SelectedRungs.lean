/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts

/-!
# Choosing a step for a vertex attached to the strip

Let `v` have a neighbour in `A ∪ C` but not be complete to `A`. This file finds a step
`a₁-R₁-b₁, a₂-R₂-b₂` such that `v` has a neighbour in `R₁ \ {b₁}` and is not adjacent to `a₂`. Take
a step whose first rung contains a neighbour of `v` in `A ∪ C`. If `v` sees `a₂`, then split `A`
into the neighbours and nonneighbours of `v`, and take a step between the two parts.

## Main results

* `StepConnected.exists_step_adj_left`: the step
* `StepConnected.exists_step_adj_right`: the version with `A` and `B` exchanged

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {v : V}

/-- Let the strip `(A, C, B)` be step-connected, and let `v` have a neighbour in `A ∪ C` without
being complete to `A`. Then there is a step `a₁-R₁-b₁, a₂-R₂-b₂` such that `v` has a neighbour in
`R₁ \ {b₁}` and is not adjacent to `a₂`. -/
theorem StepConnected.exists_step_adj_left (hS : StepConnected G A C B)
    (hadj : ∃ u ∈ A ∪ C, G.Adj v u) (hv : ¬ VertexComplete G v A) :
    ∃ (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ (∃ y ∈ R₁, y ≠ b₁ ∧ G.Adj v y) ∧ ¬ G.Adj v a₂ := by
  obtain ⟨y, hyAC, hvy⟩ := hadj
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hyR₁, hyb₁⟩ := hS.exists_step_ne_right hyAC
  by_cases hva₂ : G.Adj v a₂
  · obtain ⟨p₁, P₁, q₁, p₂, P₂, q₂, hs, hp₁, hp₂⟩ :=
      hS.exists_step_left ⟨a₂, hstep.rung₂.left_mem, hva₂⟩ (not_vertexComplete_iff.mp hv)
    exact ⟨p₁, q₁, p₂, q₂, P₁, P₂, hs,
      ⟨p₁, hs.rung₁.first_mem, hs.rung₁.ends_ne hS.disjoint_left_right, hp₁⟩, hp₂⟩
  · exact ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, ⟨y, hyR₁, hyb₁, hvy⟩, hva₂⟩

/-- Let the strip `(A, C, B)` be step-connected, and let `v` have a neighbour in `B ∪ C` without
being complete to `B`. Then there is a step `a₁-R₁-b₁, a₂-R₂-b₂` such that `v` has a neighbour in
`R₁ \ {a₁}` and is not adjacent to `b₂`. -/
theorem StepConnected.exists_step_adj_right (hS : StepConnected G A C B)
    (hadj : ∃ u ∈ B ∪ C, G.Adj v u) (hv : ¬ VertexComplete G v B) :
    ∃ (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ (∃ y ∈ R₁, y ≠ a₁ ∧ G.Adj v y) ∧ ¬ G.Adj v b₂ := by
  obtain ⟨b₁, a₁, b₂, a₂, R₁, R₂, hstep, ⟨y, hy, hya, hvy⟩, hb₂⟩ :=
    hS.swap.exists_step_adj_left hadj hv
  exact ⟨a₁, b₁, a₂, b₂, R₁.reverse, R₂.reverse, hstep.swap,
    ⟨y, List.mem_reverse.mpr hy, hya, hvy⟩, hb₂⟩

end PaperLib.PerfectGraph
