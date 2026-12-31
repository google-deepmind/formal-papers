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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.AntipathOverConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.CommonNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.IntermediateSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.MiddleVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.Reindexing
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Descent for squares

This file shows that a `Y`-square of height `t ≥ 4` can be replaced by a diamond or square of height
`t − 1`, or by a polished diamond of height `t`. The new hub `Y'` either equals `Y` or is a set to
which `z` is not complete.

## Main results

* `exists_smaller_of_ySquare`: the smaller system

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 20.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_t` be a `Y`-square with `t ≥ 4`.
Then there is a set `Y'`, with `Y' = Y` or `z` not `Y'`-complete, such that there is a `Y'`-diamond
or `Y'`-square of height `t − 1` or a polished `Y'`-diamond of height `t`. The hub of such a system
is always nonempty and anticonnected and avoids `A₀ ∪ {z}`. This is statement 20.4 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem exists_smaller_of_ySquare [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀) (Y : Set V)
    (x : ℕ → V) (t : ℕ) (hsq : IsYSquare G z A₀ x t Y) (ht : 4 ≤ t) :
    ∃ Y' : Set V, (Y = Y' ∨ ¬ VertexComplete G z Y') ∧ HasSmallerSystem G z A₀ t Y' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  by_contra! hcon
  obtain ⟨hY, h43, h4A : ∀ a ∈ wheelSystemA G z A₀ x (n + 2), ¬ G.Adj (x (n + 4)) a, q, hq, hq4,
    hqA⟩ := hsq
  have hws := hY.isWheelSystem
  have hS := hframe.isIntermediateSet_upper x n
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hq
  obtain ⟨hqX, hq3⟩ := hws.vertexComplete_and_not_adj_of_notMem hframe (Nat.succ_pos (n + 1)) hq
    (fun h => h4A q h hq4.symm) hqA
  obtain ⟨h3A, h3X⟩ := exists_adj_and_not_vertexComplete hG.toInF5 hframe hws h43 h4A hq hq4 hqX
    hq3 hqA (hcon {q} (Or.inr fun h => hzq (h q rfl)))
  -- Add `q` to the end of an antipath from `x_{n+4}` to `x_{n+3}` with interior in `X_{n+2}`.
  obtain ⟨Q, hQ, hQX⟩ := AnticonnectedSet.exists_antipath_interior_in
    (hws.anticonnectedSet_wheelSystemX (n + 2) (by omega))
    (fun h => hws.not_vertexComplete (n + 4) (by omega) le_rfl
      (vertexComplete_wheelSystemX_of_adj le_rfl h h43))
    (hws.not_vertexComplete (n + 3) (by omega) (by omega))
  obtain ⟨hP, hPX, hlen⟩ := hQ.concat_of_vertexComplete hQX hq4 hqX
    (ne_of_mem_of_not_mem hq (hws.term_notMem_wheelSystemA (by omega))) hq3
  have h3 := hQ.three_le_length_of_adj h43
  have hQlen := hQ.isPathList.length_eq_pathLength_add_one
  have hqA' := exists_adj_wheelSystemA_of_antipath_to_last hG.toInF5 hframe hws hzq hq4
    hP.reverse (by rw [pathLength_reverse]; omega)
    (fun w hw => (wheelSystemX_succ x (n + 2)).superset (hPX w (mem_interior_reverse.mp hw))) hS hqA
    h4A h3A
  exact hcon Y (Or.inl rfl) (hY.hasSmallerSystem hframe h43 (fun a ha => h4A a (hS.lower_subset ha))
    hzq hq4 hqX hq3 hqA' h3A h3X)

end PaperLib.PerfectGraph
