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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.DisjointCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Holes and wheels through `z`

The vertex `z` is adjacent to all terms of a wheel system and to no vertex of a set `Aᵢ`. So a path
of length at least two between two terms with interior in `Aᵢ` closes with `z` to a hole. If the
path has length at least four and a `Y`-complete edge, and `z` and the two terms are `Y`-complete,
then this hole is the rim of a wheel with hub `Y`.

## Main results

* `IsWheelSystem.isHoleList_of_path`: the hole
* `IsYWheelSystem.isWheel_of_path`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t i j k : ℕ} {P : List V}

/-- Let `x₀, …, x_t` be a wheel system, and let `P` be a path of length at least two between two
terms with interior in `A_k` for some `k ≤ t`. Then `z-P` is a hole. -/
theorem IsWheelSystem.isHoleList_of_path (hws : IsWheelSystem G z A₀ x t) (hi : i ≤ t) (hj : j ≤ t)
    (hk : k ≤ t) (hP : IsPathFrom G P (x i) (x j)) (h2 : 2 ≤ pathLength P)
    (hPA : ∀ v ∈ interior P, v ∈ wheelSystemA G z A₀ x k) : IsHoleList G (z :: P) := by
  refine hP.isHoleList_cons h2 (hws.adj i hi) (hws.adj j hj) (fun h => ?_)
    fun v hv => wheelSystemA_no_nbr (hPA v hv)
  rcases hP.mem_ends_or_mem_of_interior_subset hPA h with h | h | h
  exacts [hws.ne_z i hi h.symm, hws.ne_z j hj h.symm, hws.z_notMem_wheelSystemA hk h]

/-- Let `x₀, …, x_t` and `Y` satisfy the conditions of `IsYWheelSystem`, and let `z` be
`Y`-complete. Let `P` be a path of length at least four between two terms other than `x_t`, with
interior in `A_k` for some `k < t`. If `P` has a `Y`-complete edge, then `z-P` is the rim of a wheel
with hub `Y`. -/
theorem IsYWheelSystem.isWheel_of_path {Y : Set V} (hY : IsYWheelSystem G z A₀ x t Y)
    (hz : VertexComplete G z Y) (hi : i < t) (hj : j < t) (hk : k < t)
    (hP : IsPathFrom G P (x i) (x j)) (h4 : 4 ≤ pathLength P)
    (hPA : ∀ v ∈ interior P, v ∈ wheelSystemA G z A₀ x k)
    (huv : ∃ u ∈ P, ∃ v ∈ P, EdgeComplete G Y u v) : IsWheel G (z :: P) Y := by
  have hws := hY.isWheelSystem
  refine IsHoleList.isWheel_cons
    (hws.isHoleList_of_path hi.le hj.le hk.le hP (le_trans (by decide) h4) hPA)
    (by rw [List.length_cons, hP.isPathList.length_eq_pathLength_add_one]; omega) hY.nonempty
    hY.anticonnected (fun w hw hwY => ?_) hP ⟨hws.adj i hi.le, hz, hY.vertexComplete_lt i hi⟩
    ⟨hws.adj j hj.le, hz, hY.vertexComplete_lt j hj⟩ huv
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hY.notMem.1 hwY
  rcases hP.mem_ends_or_mem_of_interior_subset hPA hw with rfl | rfl | hw
  exacts [hY.notMem.2 i hi.le hwY, hY.notMem.2 j hj.le hwY,
    hY.notMem_wheelSystemA hk hwY hw]

end PaperLib.PerfectGraph
