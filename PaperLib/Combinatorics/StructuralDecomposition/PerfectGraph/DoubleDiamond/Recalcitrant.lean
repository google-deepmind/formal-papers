/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Recalcitrant
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.NoDoubleDiamond
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs lie in `F₆`

A recalcitrant graph lies in `F₅`. If it contained a double diamond, then by the result that graphs
with a double diamond decompose, it or its complement would have a proper 2-join, or it would have
a balanced skew partition. A recalcitrant graph has none of these. So every recalcitrant graph
lies in `F₆`.

## Main results

* `inF6_of_recalcitrant`: recalcitrant graphs lie in `F₆`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 14.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Every recalcitrant graph is in `F₆`. This is the last part of statement 14.3 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem inF6_of_recalcitrant [Finite V] (G : SimpleGraph V)
    (hG : Recalcitrant G) : InF6 G := by
  classical
  have := Fintype.ofFinite V
  have hF5 : InF5 G := recalcitrant_inF5 G hG
  obtain ⟨-, -, ⟨h2G, h2Gc⟩, -, hno⟩ := hG
  refine ⟨hF5, ?_⟩
  -- The remaining conjunct of `F₆`: `G` contains no double diamond.
  intro hdd
  rcases proper2Join_or_balancedSkewPartition_of_doubleDiamond G hF5 hdd with (h | h) | h
  · exact h2G h
  · exact h2Gc h
  · exact hno h

end PaperLib.PerfectGraph
