/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.AntipathOverConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.IntermediateSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.LastTermToHub
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Antipaths from `x_{n+3}` to `A_{n+2}`

Let `x₀, …, x_{n+4}` be a `Y`-diamond such that `x_{n+3}` has no neighbour in `A_{n+1}`, and let
`w ∈ A_{n+2}` be adjacent to `x_{n+3}`. There is an antipath from `x_{n+3}` to `w` with interior in
`X_{n+2}`. If an odd one exists, then `w` has a neighbour in `A_{n+1}`. This file proves this, and
that an even one exists if there is no smaller diamond or square.

## Main results

* `exists_adj_wheelSystemA_of_odd_antipath`: a neighbour in `A_{n+1}` from an odd antipath
* `IsYDiamond.exists_even_antipath`: an even antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ}
  {Y : Set V}

/-- Let `(z, A₀)` be a frame in a Berge graph, and let `x₀, …, x_{n+4}` be a wheel system such that
`x_{n+3}` has no neighbour in `A_{n+1}`. If `w` is adjacent to `x_{n+3}` and some antipath from
`x_{n+3}` to `w` with interior in `X_{n+2}` is odd, then `w` has a neighbour in `A_{n+1}`. -/
theorem exists_adj_wheelSystemA_of_odd_antipath (hG : IsBerge G) (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x (n + 4))
    (h3A : ∀ a ∈ wheelSystemA G z A₀ x (n + 1), ¬ G.Adj (x (n + 3)) a) {w : V}
    (h3w : G.Adj (x (n + 3)) w) {Q : List V} (hQ : IsAntipathFrom G Q (x (n + 3)) w)
    (hodd : Odd (pathLength Q)) (hQX : ∀ y ∈ interior Q, y ∈ wheelSystemX x (n + 2)) :
    ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj w a :=
  have hS := hframe.isIntermediateSet_lower x n
  (exists_adj_end_of_odd_antipath hG hS.connectedSet (hS.center_notMem hws)
    (fun _ ha => hS.not_adj_center ha) hQ hodd h3w
    (fun y hy => hS.exists_adj hframe hws (hQX y hy))
    fun y hy => hws.vertexComplete_z_wheelSystemX (by omega) y (hQX y hy)).resolve_left
      fun ⟨a, ha, h⟩ => h3A a ha h

/-- Let `(z, A₀)` be a frame in a Berge graph, and let `x₀, …, x_{n+4}` be a `Y`-diamond. Suppose
`x_{n+3}` has no neighbour in `A_{n+1}`, and no `Y' ⊇ Y` has a diamond or square that is smaller
than one of height `n + 4`. If `w ∈ A_{n+2}` is adjacent to `x_{n+3}`, then some antipath from
`x_{n+3}` to `w` with interior in `X_{n+2}` is even. Take any such antipath. If it is odd, then `w`
has a neighbour in `A_{n+1}`, and so `w` is not adjacent to `x_{n+2}`. If `x_{n+3}` is adjacent to
`x_{n+2}`, then `x₀, …, x_{n+3}` is a `Y ∪ {x_{n+4}}`-square. Otherwise `x_{n+3}, x_{n+2}, w` is an
even antipath. -/
theorem IsYDiamond.exists_even_antipath (hG : IsBerge G) (hframe : IsFrame G z A₀)
    (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (h3A : ∀ a ∈ wheelSystemA G z A₀ x (n + 1), ¬ G.Adj (x (n + 3)) a) {w : V}
    (hw : w ∈ wheelSystemA G z A₀ x (n + 2)) (h3w : G.Adj (x (n + 3)) w)
    (hnone : ∀ Y' : Set V, Y ⊆ Y' → ¬ HasSmallerSystem G z A₀ (n + 4) Y') :
    ∃ Q : List V, IsAntipathFrom G Q (x (n + 3)) w ∧
      (∀ y ∈ interior Q, y ∈ wheelSystemX x (n + 2)) ∧ Even (pathLength Q) := by
  have hws := hd.isWheelSystem
  obtain ⟨Q, hQ, hQX⟩ := AnticonnectedSet.exists_antipath_interior_in
    (hws.anticonnectedSet_wheelSystemX (n + 2) (by omega))
    (hws.not_vertexComplete (n + 3) (by omega) (by omega)) (wheelSystemA_no_complete hw)
  rcases Nat.even_or_odd (pathLength Q) with heven | hodd
  · exact ⟨Q, hQ, hQX, heven⟩
  have hwA := exists_adj_wheelSystemA_of_odd_antipath hG hframe hws h3A h3w hQ hodd hQX
  have hw2 := (hws.vertexComplete_and_not_adj_of_notMem hframe (Nat.succ_pos n) hw
    (fun h => h3A w h h3w) hwA).2
  by_cases h32 : G.Adj (x (n + 3)) (x (n + 2))
  · exact (hnone _ Set.subset_union_left (Or.inr (Or.inl
      ⟨x, hd.isYWheelSystem_union, h32, h3A, w, hw, h3w.symm, hwA⟩))).elim
  · refine ⟨[x (n + 3), x (n + 2), w], ⟨isPathList_of_two_edges h3w.ne
      ⟨hws.term_ne (by omega) (by omega) (by omega), h32⟩
      ⟨(ne_of_mem_of_not_mem hw (hws.term_notMem_wheelSystemA (by omega))).symm, fun h => hw2
      h.symm⟩ fun h => h.2 h3w, rfl, rfl⟩, fun y hy => ?_, 1, rfl⟩
    exact List.mem_singleton.mp hy ▸ self_mem_wheelSystemX x le_rfl

end PaperLib.PerfectGraph
