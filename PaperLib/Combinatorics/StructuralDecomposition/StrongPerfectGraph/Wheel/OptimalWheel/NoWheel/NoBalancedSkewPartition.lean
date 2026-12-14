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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.CompleteTriples
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.NotBothNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.PathContradiction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.TailPath
import Mathlib.Tactic.TypeStar

/-!
# No wheels

This file proves that a graph of the class `F₈` with no balanced skew partition has no wheel. It is
one of the main steps of the proof of the strong perfect graph theorem. The proof takes an optimal
wheel with as few `Y`-complete rim edges as possible, finds two triples of complete rim vertices,
and builds an odd wheel from a path between them.

## Main results

* `not_exists_wheel_of_no_balancedSkewPartition`: there is no wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈` with no balanced skew partition. Then `G` has no wheel. This is statement
23.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem not_exists_wheel_of_no_balancedSkewPartition [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) :
    ¬ ∃ (C : List V) (Y : Set V), IsWheel G C Y := by
  classical
  intro hex
  obtain ⟨C, Y, hopt, hmin⟩ := exists_optimal_wheel G hex
  obtain ⟨x₀, z, x₁, c₁, c₂, c₃, k, d, hd2, hdn, hpre1, hpre2,
    ⟨hx₀C, hzC, hx₁C, hc₁C, hc₂C, hc₃C⟩,
    ⟨h0Y, hzY, h1Y, hc1Y, hc2Y, hc3Y⟩, hnb, hnbc, hxc, hcx, hdist, hedge, hexh⟩ :=
    exists_two_complete_triples G hG hbsp C Y hopt hmin
  obtain ⟨T, R, y, w, hTeq, hpath, hwC, hwz, hw0, hw1, havoid, hint⟩ :=
    exists_clean_path_to_rim_remainder G hG hbsp C Y hopt hmin
      z x₀ x₁ hzC hnb h0Y hzY h1Y
  have hyNotBoth : ¬ (G.Adj y x₀ ∧ G.Adj y x₁) :=
    not_adj_both_rim_neighbours G hG hbsp C Y hopt
      z x₀ x₁ y T R hzC hnb h0Y hzY h1Y hedge hTeq havoid ⟨w, hpath, hwC, hwz, hw0, hw1⟩ hint
  exact false_of_tail_path G hG hbsp C Y hopt x₀ z x₁ c₁ c₂ c₃ k d hd2 hdn hpre1 hpre2
    h0Y hzY h1Y hc1Y hc2Y hc3Y hnb hnbc hexh T R y w hTeq hpath hwC hwz hw0 hw1 havoid hint
    hyNotBoth

end PaperLib.PerfectGraph
