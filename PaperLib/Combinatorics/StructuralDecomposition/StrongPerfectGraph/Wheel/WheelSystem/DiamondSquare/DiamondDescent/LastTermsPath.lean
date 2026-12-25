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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.OddEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.HoleThroughCenter
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.LastTermToHub
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Paths between the last two terms

Let `x₀, …, x_{n+4}` be a `Y`-diamond, and let `P` be a path from `x_{n+4}` to `x_{n+3}` with
interior in `A_{n+2}`. If no internal vertex of `P` is adjacent to both ends, then `P` is even and
has length at least four. Such a path closes with `z` to a hole, and it has a `Y`-complete edge.

## Main definitions

* `IsLastTermsPath`: even paths of length at least four between the last two terms

## Main results

* `IsYDiamond.isLastTermsPath`: when a path is of this kind
* `IsLastTermsPath.vertexComplete_iff`: its only `X_{n+2}`-complete vertex is `x_{n+4}`
* `IsLastTermsPath.exists_completeEdge`: it has a `Y`-complete edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ} {Y : Set V}
  {P : List V}

/-- The path `P` joins the last two terms `x_{n+4}` and `x_{n+3}`. Its interior lies in `A_{n+2}`,
and it is even and has length at least four. -/
structure IsLastTermsPath (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (n : ℕ)
    (P : List V) : Prop where
  /-- The path runs from `x_{n+4}` to `x_{n+3}`. -/
  isPathFrom : IsPathFrom G P (x (n + 4)) (x (n + 3))
  /-- The interior of the path lies in `A_{n+2}`. -/
  interior_mem : ∀ v ∈ interior P, v ∈ wheelSystemA G z A₀ x (n + 2)
  /-- The path is even. -/
  even : Even (pathLength P)
  /-- The path has length at least four. -/
  four_le : 4 ≤ pathLength P

/-- Let `x₀, …, x_{n+4}` be a `Y`-diamond in a Berge graph, and let `P` be a path from `x_{n+4}` to
`x_{n+3}` with interior in `A_{n+2}`. If no internal vertex of `P` is adjacent to both ends, then
`P` is even and has length at least four. The path is even because `z` is adjacent to its two
nonadjacent ends and to no internal vertex. -/
theorem IsYDiamond.isLastTermsPath (hG : IsBerge G) (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (hP : IsPathFrom G P (x (n + 4)) (x (n + 3)))
    (hPA : ∀ v ∈ interior P, v ∈ wheelSystemA G z A₀ x (n + 2))
    (hno : ¬ ∃ v ∈ interior P, G.Adj (x (n + 4)) v ∧ G.Adj (x (n + 3)) v) :
    IsLastTermsPath G z A₀ x n P := by
  have hws := hd.isWheelSystem
  have heven := even_pathLength_of_common_neighbour hG hP hd.not_adj_last (hws.adj _ le_rfl)
    (hws.adj _ (Nat.le_succ _)) fun v hv => wheelSystemA_no_nbr (hPA v hv)
  have h3 := hP.three_le_length_of_not_adj (hws.term_ne le_rfl (Nat.le_succ _) (by omega))
    hd.not_adj_last
  have hlen := hP.isPathList.length_eq_pathLength_add_one
  have h2 : pathLength P ≠ 2 := fun h => by
    obtain ⟨c, rfl, h4c, hc3⟩ := hP.exists_eq_triple_of_length_two h
    exact hno ⟨c, by simp [interior], h4c, hc3.symm⟩
  obtain ⟨m, hm⟩ := id heven
  exact ⟨hP, hPA, heven, by omega⟩

namespace IsLastTermsPath

/-- For a wheel system, a path as in `IsLastTermsPath` closes with `z` to a hole. -/
theorem isHoleList (hP : IsLastTermsPath G z A₀ x n P) (hws : IsWheelSystem G z A₀ x (n + 4)) :
    IsHoleList G (z :: P) :=
  hws.isHoleList_of_path le_rfl (Nat.le_succ _) (by omega) hP.isPathFrom
    (le_trans (by decide) hP.four_le) hP.interior_mem

/-- The hole through `z` has length at least six. -/
theorem six_le_length (hP : IsLastTermsPath G z A₀ x n P) : 6 ≤ (z :: P).length := by
  rw [List.length_cons, hP.isPathFrom.isPathList.length_eq_pathLength_add_one]
  exact Nat.add_le_add_right hP.four_le 2

/-- In a `Y`-diamond, the only `X_{n+2}`-complete vertex of the path is `x_{n+4}`. -/
theorem vertexComplete_iff (hP : IsLastTermsPath G z A₀ x n P)
    (hd : IsYDiamond G z A₀ x (n + 4) Y) {v : V} (hv : v ∈ P) :
    VertexComplete G v (wheelSystemX x (n + 2)) ↔ v = x (n + 4) := by
  refine ⟨fun hX => ?_, fun h => h ▸ hd.vertexComplete_last⟩
  rcases hP.isPathFrom.mem_ends_or_mem_of_interior_subset hP.interior_mem hv with h | rfl | h
  exacts [h, (hd.isWheelSystem.not_vertexComplete (n + 3) (by omega) (by omega) hX).elim,
    (wheelSystemA_no_complete h hX).elim]

/-- In a `Y`-diamond in a graph in `F₅`, the path has a `Y`-complete edge. This applies the
statement on complete edges of an even path to the reverse of `P`. The set `X_{n+2}` is complete to
`Y`, and `x_{n+4}` is the only `X_{n+2}`-complete vertex of `P`. The vertex `z` is
`X_{n+2}`-complete and misses the interior of `P`. -/
theorem exists_completeEdge [Finite V] (hG : InF5 G) (hP : IsLastTermsPath G z A₀ x n P)
    (hd : IsYDiamond G z A₀ x (n + 4) Y) : ∃ u ∈ P, ∃ v ∈ P, EdgeComplete G Y u v := by
  have hws := hd.isWheelSystem
  have h4 := hP.four_le
  have hYX : G.IsCompleteBetween Y (wheelSystemX x (n + 2)) := by
    rintro y hy _ ⟨j, hj, rfl⟩
    exact (hd.vertexComplete_lt j (by omega) y hy).symm
  rw [← pathLength_reverse] at h4
  rcases odd_completeEdges_or_short_antipath hG hd.anticonnected
      (hws.anticonnectedSet_wheelSystemX (n + 2) (by omega)) hYX hP.isPathFrom.reverse
      (by rw [pathLength_reverse]; exact hP.even) (hd.vertexComplete_lt (n + 3) (by omega))
      hd.not_vertexComplete_last (fun v hv => hP.vertexComplete_iff hd (List.mem_reverse.mp hv))
      (hws.vertexComplete_z_wheelSystemX (by omega))
      (fun i hi h1 h2 => wheelSystemA_no_nbr (hP.interior_mem _ (mem_interior_reverse.mp
        (getElem_mem_interior (by rw [pathLength] at h4; omega) h2)))) with hodd | ⟨c, hc, -⟩
  · obtain ⟨_, u, hu, v, hv, -, huv⟩ := Set.nonempty_of_ncard_ne_zero hodd.pos.ne'
    exact ⟨u, List.mem_reverse.mp hu, v, List.mem_reverse.mp hv, huv⟩
  · simp [hc, pathLength] at h4

end IsLastTermsPath

end PaperLib.PerfectGraph
