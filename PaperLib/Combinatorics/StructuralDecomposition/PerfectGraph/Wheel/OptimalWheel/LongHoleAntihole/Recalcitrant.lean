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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.ConsecutiveNeighbours.Recalcitrant
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.LongHoleAntihole.NotBoth
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs and long antiholes

For every recalcitrant graph, the graph or its complement belongs to the class `F₁₁`.

## Main results

* `inF11_or_compl_of_recalcitrant`: the graph or its complement is in `F₁₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- For every recalcitrant graph `G`, one of `G` and its complement belongs to the class `F₁₁`. This
is the last sentence of statement 23.5 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem inF11_or_compl_of_recalcitrant [Finite V] (G : SimpleGraph V) (hG : Recalcitrant G) :
    InF11 G ∨ InF11 Gᶜ := by
  classical
  have := Fintype.ofFinite V
  have hF10 : InF10 G :=
    inF10_of_recalcitrant G hG
  have hB : IsBerge G := hG.1
  have hnotBoth := not_long_hole_and_long_antihole G hF10
  rw [not_and_or] at hnotBoth
  rcases hnotBoth with hP | hQ
  · refine Or.inr (inF11_compl_iff.mpr ⟨hF10, ?_⟩)
    intro c hc
    have h4 : 4 ≤ c.length := hole_length_ge_four hc
    have h6 : ¬ (6 ≤ c.length) := fun h => hP ⟨c, hc, h⟩
    have hev : c.length % 2 = 0 := Nat.even_iff.mp (hB.even_of_isHoleList hc)
    rw [holeLength]
    omega
  · refine Or.inl ⟨hF10, ?_⟩
    intro c hc
    have hc' : IsHoleList Gᶜ c := isAntiholeList_iff.mp hc
    have h4 : 4 ≤ c.length := hole_length_ge_four hc'
    have h6 : ¬ (6 ≤ c.length) := fun h => hQ ⟨c, hc, h⟩
    have hev : c.length % 2 = 0 := Nat.even_iff.mp (hB.even_of_isHoleList_compl hc')
    rw [holeLength]
    omega

end PaperLib.PerfectGraph
