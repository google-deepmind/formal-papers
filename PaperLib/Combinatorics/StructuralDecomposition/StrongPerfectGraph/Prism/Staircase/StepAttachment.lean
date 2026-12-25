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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.AvoidedPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism

/-!
# A vertex that sees two of the three paths of a banister and a step

A banister and the two rungs of a step form a prism. Statement 10.4 for a single vertex `v` says
that if `v` sees two paths of the prism, not only at one of the two triangles, then `v` sees the
third path as well.

## Main results

* `IsStep.exists_adj_banister`: a vertex that sees both rungs sees the banister
* `IsStep.exists_adj_second_rung`: a vertex that sees the banister and the first rung sees the
  second rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a₁ b₁ a₂ b₂ v : V}
  {R₀ R₁ R₂ : List V}

/-- In a Berge graph with no appearance of `K₄` and no even prism, let `a₀-R₀-b₀` be a banister of a
strip, and let `v` be a vertex outside both. If `v` has a neighbour on the first rung of a step
other than `a₁`, and a neighbour on the second rung other than `b₂`, then `v` has a neighbour on the
banister. -/
theorem IsStep.exists_adj_banister (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hG : EvenPrismFree G)
    (hban : IsBanister G A C B a₀ R₀ b₀) (hv : v ∉ staircaseVertices A C B R₀)
    (h₁ : ∃ y ∈ R₁, y ≠ a₁ ∧ G.Adj v y) (h₂ : ∃ y ∈ R₂, y ≠ b₂ ∧ G.Adj v y) :
    ∃ y ∈ R₀, G.Adj v y := by
  obtain ⟨_, rfl, h⟩ := ((hban.isPrism hstep).exists_adj_or_adj_ends (F := {v}) (m := 0) (i := 1)
    (j := 2) hG (fun _ hz => hz ▸ hstep.notMem_prism hv) (connectedSet_singleton G v)
    (by decide) ⟨v, rfl, h₁⟩ ⟨v, rfl, h₂⟩).resolve_right fun h => Set.not_nontrivial_singleton h.1
  exact h

/-- In a Berge graph with no appearance of `K₄` and no even prism, let `a₀-R₀-b₀` be a banister of a
strip, and let `v` be a vertex outside both. If `v` has a neighbour on the banister other than `b₀`,
and a neighbour on the first rung of a step other than `a₁`, then `v` has a neighbour on the second
rung. -/
theorem IsStep.exists_adj_second_rung (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hG : EvenPrismFree G) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hv : v ∉ staircaseVertices A C B R₀) (h₀ : ∃ y ∈ R₀, y ≠ b₀ ∧ G.Adj v y)
    (h₁ : ∃ y ∈ R₁, y ≠ a₁ ∧ G.Adj v y) :
    ∃ y ∈ R₂, G.Adj v y := by
  obtain ⟨_, rfl, h⟩ := ((hban.isPrism hstep).exists_adj_or_adj_ends (F := {v}) (m := 2) (i := 1)
    (j := 0) hG (fun _ hz => hz ▸ hstep.notMem_prism hv) (connectedSet_singleton G v)
    (by decide) ⟨v, rfl, h₁⟩ ⟨v, rfl, h₀⟩).resolve_right fun h => Set.not_nontrivial_singleton h.1
  exact h

end PaperLib.PerfectGraph
