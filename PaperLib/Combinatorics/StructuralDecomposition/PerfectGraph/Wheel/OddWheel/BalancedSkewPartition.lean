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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Optimal.Rebuild
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Optimal.Reduction
import Mathlib.Tactic.TypeStar

/-!
# Odd wheels

A wheel `(C, Y)` is odd when some segment of its rim has odd length. This file proves that a graph
of the class `F₆` with an odd wheel admits a balanced skew partition. It is one of the main steps of
the proof of the strong perfect graph theorem. A separate file deduces that every recalcitrant graph
belongs to the class `F₇`.

## Main results

* `balancedSkewPartition_of_oddWheel`: an odd wheel gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₆`. If `G` has an odd wheel, then `G` admits a balanced skew partition. This is
statement 16.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_oddWheel [Finite V] (G : SimpleGraph V) (hG : InF6 G) :
    (∃ (C : List V) (Y : Set V), IsOddWheel G C Y) → AdmitsBalancedSkewPartition G := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  refine admitsBalancedSkewPartition_of_noRebuildConfig G hG ?_
  intro C Y hw hodd hmin F hFC hFY hFconn hFnc p₁ p₂ p₃ hblock hY1 hY2 hY3 P hP hPF hPno
  exact false_of_complete_triple_path
    hBerge hodd hmin F hFC hFY hFnc p₁ p₂ p₃ hblock hY1 hY2 hY3 P hP hPF hPno

end PaperLib.PerfectGraph
