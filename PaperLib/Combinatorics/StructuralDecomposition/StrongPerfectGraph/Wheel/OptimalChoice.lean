/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import Mathlib.Tactic.TypeStar

/-!
# Wheels with a maximal hub and few complete edges

Take a property of pairs `(C, Y)`, for example that `(C, Y)` is a wheel or that it is an odd wheel.
This file shows that if some pair has the property, then there is such a pair for which `Y` is
maximal and, subject to that, `C` has as few `Y`-complete edges as possible.

## Main results

* `exists_max_hub_min_completeEdges`: the choice

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If some pair `(C, Y)` has the property `W`, then there is a pair `(C, Y)` with the property `W`
such that `Y` is not strictly contained in `Y'` for any pair `(C', Y')` with the property `W`, and
`C'` has at least as many `Y`-complete edges as `C` for every pair `(C', Y)` with the property `W`.
-/
theorem exists_max_hub_min_completeEdges {V : Type*} [Finite V] (G : SimpleGraph V)
    {W : List V → Set V → Prop} (hex : ∃ C Y, W C Y) :
    ∃ C Y, W C Y ∧ (¬ ∃ C' Y', W C' Y' ∧ Y ⊂ Y') ∧
      ∀ C', W C' Y → (listCompleteEdges G Y C).ncard ≤ (listCompleteEdges G Y C').ncard := by
  obtain ⟨C₀, Y₀, h₀⟩ := hex
  obtain ⟨Y, ⟨C₁, h₁⟩, hmax⟩ := (Set.toFinite {Y | ∃ C, W C Y}).exists_maximal ⟨Y₀, C₀, h₀⟩
  obtain ⟨C, hC, hmin⟩ := exists_min_nat (fun C => W C Y)
    (fun C => (listCompleteEdges G Y C).ncard) ⟨C₁, h₁⟩
  exact ⟨C, Y, hC, fun ⟨C', Y', h', hlt⟩ => hlt.not_ge (hmax ⟨C', h'⟩ hlt.le), hmin⟩

end PaperLib.PerfectGraph
