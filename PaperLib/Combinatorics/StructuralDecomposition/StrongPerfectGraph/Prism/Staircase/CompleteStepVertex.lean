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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.SetOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# A step with one complete end next to a banister

Let `a₀-R₀-b₀` be a banister and `a₁-R₁-b₁, a₂-R₂-b₂` a step of the same strip. Then `a₀, a₁, a₂` is
a triangle, and the paths `R₀` and `R₂` start in it. If the end `a₁` is complete to an anticonnected
set `X`, the linking lemma for triangles restricts the `X`-complete vertices.

## Main results

* `IsBanister.adj_or_adj_of_vertexComplete`: every `X`-complete vertex sees `a₀` or `a₂`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `a₀-R₀-b₀` be a banister and `a₁-R₁-b₁, a₂-R₂-b₂` a step in a Berge graph, and let `X` be
anticonnected. Suppose that `a₁` is `X`-complete and that `a₀` and `a₂` are not. If `R₀` has an
`X`-complete vertex other than `b₀` and `R₂` has an `X`-complete vertex, then every `X`-complete
vertex is adjacent to `a₀` or `a₂`. -/
theorem IsBanister.adj_or_adj_of_vertexComplete {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {A C B : Set V} {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) {X : Set V}
    (hX : AnticonnectedSet G X) (ha₀X : ¬ VertexComplete G a₀ X) (ha₁X : VertexComplete G a₁ X)
    (ha₂X : ¬ VertexComplete G a₂ X) (hR₀X : ∃ x ∈ R₀, x ≠ b₀ ∧ VertexComplete G x X)
    (hR₂X : ∃ y ∈ R₂, VertexComplete G y X) {v : V} (hv : VertexComplete G v X) :
    G.Adj v a₀ ∨ G.Adj v a₂ := by
  have ha₁A := hstep.rung₁.left_mem
  have ha₁R₁ := hstep.rung₁.first_mem
  exact adj_or_adj_of_vertexComplete_of_two_paths hG hX hban.isPathFrom hstep.rung₂.isPathFrom
    (fun x hx hx₂ => hban.notMem x hx (hstep.rung₂.mem_strip x hx₂))
    (fun h => hban.notMem a₁ h (Or.inl (Or.inl ha₁A)))
    (fun x hx _ => hban.adj_left_iff ha₁A hx)
    ⟨hstep.disjoint a₁ ha₁R₁,
      fun y hy => by simp [hstep.adj_iff a₁ ha₁R₁ y hy, hstep.rung₁.ends_ne hban.disjoint]⟩
    (fun x hx hxb y hy => (hban.adj_rung_iff hstep.rung₂ x hx y hy).trans
      (or_iff_left fun h => hxb h.1))
    ha₀X ha₁X ha₂X hR₀X hR₂X hv

end PaperLib.PerfectGraph
