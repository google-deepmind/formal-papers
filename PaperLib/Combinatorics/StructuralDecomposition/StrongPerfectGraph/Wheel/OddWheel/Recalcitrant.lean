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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Recalcitrant
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.BalancedSkewPartition
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs have no odd wheel

A recalcitrant graph has no balanced skew partition, so the result on odd wheels shows that it has
no odd wheel. So every recalcitrant graph belongs to the class `F₇`.

## Main results

* `inF7_of_recalcitrant`: every recalcitrant graph is in `F₇`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Every recalcitrant graph belongs to the class `F₇`. This is the last sentence of statement 16.3
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem inF7_of_recalcitrant [Finite V] (G : SimpleGraph V)
    (hG : Recalcitrant G) : InF7 G := by
  classical
  have hF6 : InF6 G :=
    inF6_of_recalcitrant G hG
  have hF6c : InF6 Gᶜ :=
    inF6_compl.mpr hF6
  obtain ⟨-, -, -, -, hbsp⟩ := hG
  have hbspc : ¬ AdmitsBalancedSkewPartition Gᶜ := fun h =>
    hbsp (admitsBalancedSkewPartition_compl.mp h)
  exact ⟨hF6, fun h =>
      hbsp (balancedSkewPartition_of_oddWheel G hF6 h), fun h =>
          hbspc (balancedSkewPartition_of_oddWheel Gᶜ hF6c h)⟩

end PaperLib.PerfectGraph
