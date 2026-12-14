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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.NoBalancedSkewPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Recalcitrant
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs have no wheel

A recalcitrant graph has no balanced skew partition, so the result on wheels shows that it has no
wheel. So every recalcitrant graph belongs to the class `F₉`.

## Main results

* `inF9_of_recalcitrant`: every recalcitrant graph is in `F₉`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Every recalcitrant graph belongs to the class `F₉`. This is the last sentence of statement 23.2
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem inF9_of_recalcitrant [Finite V] (G : SimpleGraph V) (hG : Recalcitrant G) :
    InF9 G := by
  classical
  have hF8 : InF8 G :=
    inF8_of_recalcitrant G hG
  have hF8c : InF8 Gᶜ :=
    inF8_compl.mpr hF8
  obtain ⟨-, -, -, -, hbsp⟩ := hG
  have hbspc : ¬ AdmitsBalancedSkewPartition Gᶜ := fun h =>
    hbsp (admitsBalancedSkewPartition_compl.mp h)
  exact ⟨hF8, not_exists_wheel_of_no_balancedSkewPartition G hF8 hbsp,
      not_exists_wheel_of_no_balancedSkewPartition Gᶜ hF8c hbspc⟩

end PaperLib.PerfectGraph
