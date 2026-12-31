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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoCompleteVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# No vertex with three consecutive neighbours

Let `C` be a hole of length at least six in a graph of the class `F₉` with no balanced skew
partition. Then no vertex is adjacent to three consecutive vertices of `C`. It is one of the main
steps of the proof of the strong perfect graph theorem.

Let `x₀, z, x₁` be consecutive on `C`. The rest of `C` is a connected set `A₀`, and `x₀, x₁` is a
wheel system for the frame `(z, A₀)`. So no vertex is adjacent to all of `z, x₀, x₁`.

## Main results

* `not_exists_three_consecutive_neighbours`: no such vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 23.4)
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `G` be in `F₉` with no balanced skew partition, and let `C` be a hole of length at least
six. Then no vertex is adjacent to three consecutive vertices of `C`. This is statement 23.4 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem not_exists_three_consecutive_neighbours {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : InF9 G) (hbsp : ¬ AdmitsBalancedSkewPartition G) {C : List V} (hC : IsHoleList G C)
    (h6 : 6 ≤ C.length) :
    ¬ ∃ v x y z, IsRimNeighbours G C y x z ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj v z := by
  rintro ⟨v, x₀, z, x₁, hz, hvx₀, hvz, hvx₁⟩
  have hlen : 5 ≤ C.length := by omega
  obtain ⟨x, rfl, rfl, hws⟩ := hz.exists_isWheelSystem_rim hC hlen
  refine not_exists_adj_of_isWheelSystem hG hbsp (hz.isFrame_rim hC hlen) hws
    ⟨v, hvz, fun i hi => ?_⟩
  interval_cases i
  exacts [hvx₀, hvx₁]

end PaperLib.PerfectGraph
