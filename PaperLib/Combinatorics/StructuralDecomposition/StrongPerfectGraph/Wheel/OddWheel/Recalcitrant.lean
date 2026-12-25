/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Recalcitrant
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.BalancedSkewPartition
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs have no odd wheel

A recalcitrant graph has no balanced skew partition, so the result on odd wheels shows that it has
no odd wheel. So every recalcitrant graph belongs to the class `F₇`.

## Main results

* `Recalcitrant.inF7`: every recalcitrant graph is in `F₇`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Every recalcitrant graph belongs to the class `F₇`. This is the last sentence of statement 16.3
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem Recalcitrant.inF7 [Finite V] {G : SimpleGraph V}
    (hG : Recalcitrant G) : InF7 G := by
  have hF6 := hG.inF6
  have hno := hG.not_admitsBalancedSkewPartition
  exact ⟨hF6, fun h => hno (balancedSkewPartition_of_oddWheel G hF6 h), fun h =>
    hno (admitsBalancedSkewPartition_compl.mp (balancedSkewPartition_of_oddWheel Gᶜ hF6.compl h))⟩

end PaperLib.PerfectGraph
