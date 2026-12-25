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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# The prism of a banister and a step

Let `a₀-R₀-b₀` be a banister for a strip `(A, C, B)` and let `a₁-R₁-b₁, a₂-R₂-b₂` be a step. This
file shows that `R₀, R₁, R₂` form a prism with triangles `{a₀, a₁, a₂}` and `{b₀, b₁, b₂}`. The
edges `a₁a₂` and `b₁b₂` come from the step, `a₀` is complete to `A` and `b₀` to `B`, and the
banister has no other edges to the strip.

## Main results

* `IsBanister.isPrism`: the prism
* `IsStep.notMem_prism`: a vertex outside the staircase is outside this prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}

/-- If `a₀-R₀-b₀` is a banister for the strip `(A, C, B)` and `a₁-R₁-b₁, a₂-R₂-b₂` is a step, then
`R₀, R₁, R₂` form a prism with triangles `{a₀, a₁, a₂}` and `{b₀, b₁, b₂}`. -/
theorem IsBanister.isPrism (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    IsPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] ![R₀, R₁, R₂] :=
  have hr₁ := hstep.rung₁
  have hr₂ := hstep.rung₂
  isPrism_of_paths (hban.ends_ne ⟨a₁, hr₁.left_mem⟩) (hr₁.ends_ne hban.disjoint)
    (hr₂.ends_ne hban.disjoint) hban.isPathFrom hr₁.isPathFrom hr₂.isPathFrom
    (hban.adj_rung_iff hr₁) (hban.adj_rung_iff hr₂) hstep.adj_iff

/-- A vertex outside a staircase lies outside the prism of the banister and a step. -/
theorem IsStep.notMem_prism (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) {x : V}
    (hx : x ∉ staircaseVertices A C B R₀) (l : Fin 3) : x ∉ ![R₀, R₁, R₂] l := by
  fin_cases l
  exacts [fun h₀ => hx (Or.inl h₀), fun h₁ => hx (Or.inr (h.rung₁.mem_strip x h₁)),
    fun h₂ => hx (Or.inr (h.rung₂.mem_strip x h₂))]

end PaperLib.PerfectGraph
