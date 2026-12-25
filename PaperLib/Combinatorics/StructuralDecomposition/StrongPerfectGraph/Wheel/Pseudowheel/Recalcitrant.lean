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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Recalcitrant
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.BalancedSkewPartition
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs have no pseudowheel

A recalcitrant graph and its complement have no balanced skew partition and belong to the class
`F₇`. So neither contains a pseudowheel, and every recalcitrant graph belongs to the class `F₈`.

## Main results

* `Recalcitrant.inF8`: every recalcitrant graph is in `F₈`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.7)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Every recalcitrant graph belongs to the class `F₈`. This is the last sentence of statement 18.7
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem Recalcitrant.inF8 [Finite V] {G : SimpleGraph V} (hG : Recalcitrant G) :
    InF8 G := by
  have hF7 : InF7 G := hG.inF7
  have hno := hG.not_admitsBalancedSkewPartition
  exact ⟨hF7, fun _ _ _ _ _ h => hno (balancedSkewPartition_of_pseudowheel hF7 h),
    fun _ _ _ _ _ h => hno (admitsBalancedSkewPartition_compl.mp
      (balancedSkewPartition_of_pseudowheel hF7.compl h))⟩

end PaperLib.PerfectGraph
