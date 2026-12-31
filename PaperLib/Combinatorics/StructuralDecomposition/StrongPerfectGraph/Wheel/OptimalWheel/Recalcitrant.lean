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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.LongHoleAntihole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.NoBalancedSkewPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.ThreeConsecutiveNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Recalcitrant
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs and wheels

A recalcitrant graph has no balanced skew partition, and neither has its complement. So the results
on wheels in this folder apply to both graphs. They show that every recalcitrant graph belongs to
the classes `F₉` and `F₁₀`, and that the graph or its complement belongs to `F₁₁`.

## Main results

* `Recalcitrant.inF9`: every recalcitrant graph is in `F₉`
* `Recalcitrant.inF10`: every recalcitrant graph is in `F₁₀`
* `Recalcitrant.inF11_or_compl`: the graph or its complement is in `F₁₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statements 23.2, 23.4 and 23.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Every recalcitrant graph belongs to the class `F₉`. This is the last sentence of statement 23.2
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem Recalcitrant.inF9 (hG : Recalcitrant G) : InF9 G := by
  have hF8 := hG.inF8
  have hbsp := hG.not_admitsBalancedSkewPartition
  exact ⟨hF8, not_exists_wheel_of_no_balancedSkewPartition G hF8 hbsp,
    not_exists_wheel_of_no_balancedSkewPartition Gᶜ hF8.compl
      fun h => hbsp (admitsBalancedSkewPartition_compl.mp h)⟩

/-- Every recalcitrant graph belongs to the class `F₁₀`. This is the last sentence of statement 23.4
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem Recalcitrant.inF10 (hG : Recalcitrant G) : InF10 G := by
  have hF9 := hG.inF9
  have hbsp := hG.not_admitsBalancedSkewPartition
  exact ⟨hF9, not_exists_three_consecutive_neighbours hF9 hbsp,
    not_exists_three_consecutive_neighbours hF9.compl
      fun h => hbsp (admitsBalancedSkewPartition_compl.mp h)⟩

/-- For every recalcitrant graph `G`, one of `G` and its complement belongs to the class `F₁₁`. This
is the last sentence of statement 23.5 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem Recalcitrant.inF11_or_compl (hG : Recalcitrant G) : InF11 G ∨ InF11 Gᶜ := by
  have hF10 := hG.inF10
  -- A hole of a Berge graph with fewer than six vertices has four.
  have hfour : ∀ {H : SimpleGraph V}, InF10 H → (¬ ∃ C, IsHoleList H C ∧ 6 ≤ C.length) →
      ∀ C, IsHoleList H C → C.length = 4 := fun hH hno C hC => by
    have := hC.four_le_length
    have : ¬ 6 ≤ C.length := fun h => hno ⟨C, hC, h⟩
    obtain ⟨m, hm⟩ := hH.isBerge.even_of_isHoleList hC
    omega
  rcases not_and_or.mp (not_long_hole_and_long_antihole hF10) with h | h
  · refine Or.inr ⟨hF10.compl, fun {C} hC => hfour hF10 h C ?_⟩
    rwa [IsAntiholeList, compl_compl] at hC
  · exact Or.inl ⟨hF10, fun {C} hC => hfour hF10.compl h C hC⟩

end PaperLib.PerfectGraph
