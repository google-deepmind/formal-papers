/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# A minimum imperfect graph is not `ω`-colourable

A minimum imperfect graph is not perfect, but all its proper induced subgraphs are. So the failure
must happen at the whole graph: its chromatic number exceeds its clique number. This file proves
that it has no colouring with `ω(G)` colours, and more generally that no graph with these two
properties has one.

## Main results

* `not_colorable_cliqueNum_of_minimal`: a graph that is not perfect, while all its proper induced
  subgraphs are, has no colouring with `ω(G)` colours
* `not_colorable_cliqueNum`: the same for a minimum imperfect graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A graph that is not perfect, while all its proper induced subgraphs are perfect, has no proper
colouring with `ω(G)` colours. Such a colouring would give `χ(G) = ω(G)`, and together with the
proper induced subgraphs this would make `G` perfect. -/
theorem not_colorable_cliqueNum_of_minimal {V : Type*} [Finite V] (G : SimpleGraph V)
    (hGnonperfect : ¬ G.IsPerfect)
    (hGproper : ∀ X : Set V, X ≠ Set.univ → (G.induce X).IsPerfect) :
    ¬ G.Colorable G.cliqueNum := by
  intro hcol
  refine hGnonperfect fun X _ ↦ ?_
  rcases eq_or_ne X Set.univ with rfl | hX
  · -- the `ω`-colouring of `G` gives `χ(G) = ω(G)`
    rw [SimpleGraph.chromaticNumber_congr (SimpleGraph.induceUnivIso G),
      SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso G)]
    exact le_antisymm (SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol)
      SimpleGraph.cliqueNum_le_chromaticNumber
  · exact chromaticNumber_eq_cliqueNum_of_isPerfect (G.induce X) (hGproper X hX)

/-- A minimum imperfect graph has no proper colouring with `ω(G)` colours. -/
theorem not_colorable_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) : ¬ G.Colorable G.cliqueNum :=
  not_colorable_cliqueNum_of_minimal G (minimumImperfect_not_perfect hG)
    (fun _ hX ↦ isPerfect_induce_of_ne_univ hG hX)

end PaperLib.PerfectGraph
