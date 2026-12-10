/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

/-!
# A minimum imperfect graph is not `ω`-colourable

A minimum imperfect graph is not perfect, but all its proper induced subgraphs are. So the failure
must happen at the whole graph: its chromatic number exceeds its clique number. This file proves
that it has no colouring with `ω(G)` colours.

## Main results

* `not_colorable_cliqueNum`: no colouring with `ω(G)` colours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A minimum imperfect graph has no proper colouring with `ω(G)` colours. -/
theorem not_colorable_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) :
    ¬ G.Colorable G.cliqueNum := by
  have := Fintype.ofFinite V
  classical
  intro hcol
  -- `G` is not perfect
  refine minimumImperfect_not_perfect hG ?_
  -- but an `ω`-colouring of `G` would make it perfect
  have hchi : G.chromaticNumber = ((G.cliqueNum : ℕ) : ℕ∞) :=
    le_antisymm (SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol)
      SimpleGraph.cliqueNum_le_chromaticNumber
  intro X _
  rcases eq_or_ne X Set.univ with rfl | hX
  · rw [SimpleGraph.chromaticNumber_congr (SimpleGraph.induceUnivIso G),
      SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso G)]
    exact hchi
  · -- a proper induced subgraph is perfect by minimality
    exact chromaticNumber_eq_cliqueNum_of_isPerfect (G.induce X)
      (isPerfect_induce_of_ne_univ hG hX)

/-- Equivalently, `ω(G) < χ(G)` strictly. -/
private theorem cliqueNum_lt_chromaticNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) :
    ((G.cliqueNum : ℕ) : ℕ∞) < G.chromaticNumber := by
  refine not_le.mp ?_
  rw [SimpleGraph.chromaticNumber_le_iff_colorable]
  exact not_colorable_cliqueNum hG

end PaperLib.PerfectGraph
