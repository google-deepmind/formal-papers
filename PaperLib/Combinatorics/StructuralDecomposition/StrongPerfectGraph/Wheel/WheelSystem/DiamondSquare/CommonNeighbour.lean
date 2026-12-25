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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.IntermediateSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.AntipathOverConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.LastTermToHub
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Neighbours of the last term with a neighbour in `A_{n+1}`

Let `x₀, …, x_{n+4}` be a wheel system, and let `q` be a neighbour of `x_{n+4}`. In the descents we
need that `q` has a neighbour in `A_{n+1}`. This file proves it from a long antipath between `q` and
`x_{n+4}`. In a diamond, such an antipath exists if `q ∈ A_{n+2}` is also adjacent to `x_{n+3}`.

## Main results

* `exists_adj_wheelSystemA_of_antipath_to_last`: the argument for a long antipath
* `IsYDiamond.exists_adj_wheelSystemA_of_common_neighbour`: a common neighbour of `x_{n+3}` and
  `x_{n+4}`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ}
  {Y S : Set V} {q : V}

/-- Let `G` be in `F₅`, let `(z, A₀)` be a frame, and let `x₀, …, x_{n+4}` be a wheel system. Let
`q` be adjacent to `x_{n+4}` but not to `z`, and let `P` be an antipath from `q` to `x_{n+4}` of
length at least three with interior in `X_{n+3}`. Let `S` be a connected set with
`A_{n+1} ⊆ S ⊆ A_{n+2}` such that `q` has a neighbour in `S` and `x_{n+4}` has none. If `x_{n+3}`
has a neighbour in `A_{n+1}`, then so does `q`. Otherwise `P` is even, since its internal vertices
are adjacent to `z` and have neighbours in `A_{n+1}`. But then `P` has length two, since its
internal vertices have neighbours in `S`. -/
theorem exists_adj_wheelSystemA_of_antipath_to_last (hG : InF5 G) (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x (n + 4)) (hzq : ¬ G.Adj z q) (hq4 : G.Adj q (x (n + 4)))
    {P : List V} (hP : IsAntipathFrom G P q (x (n + 4))) (h3 : 3 ≤ pathLength P)
    (hPX : ∀ w ∈ interior P, w ∈ wheelSystemX x (n + 3)) (hS : IsIntermediateSet G z A₀ x n S)
    (hqS : ∃ s ∈ S, G.Adj q s) (h4S : ∀ s ∈ S, ¬ G.Adj (x (n + 4)) s)
    (h3A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a) :
    ∃ b ∈ wheelSystemA G z A₀ x (n + 1), G.Adj q b := by
  have hA := hframe.isIntermediateSet_lower x n
  have hzX := hws.vertexComplete_z_wheelSystemX (Nat.le_succ (n + 3))
  by_contra! hqA
  have heven : Even (pathLength P) := Nat.not_odd_iff_even.mp fun hodd =>
    (exists_adj_end_of_odd_antipath hG.isBerge hA.connectedSet (hA.center_notMem hws)
      (fun _ ha => hA.not_adj_center ha) hP hodd hq4
      (fun w hw => hA.exists_adj_of_mem_succ hframe hws h3A (hPX w hw))
      fun w hw => hzX w (hPX w hw)).elim
        (fun ⟨a, ha, h⟩ => hqA a ha h) fun ⟨a, ha, h⟩ => h4S a (hS.lower_subset ha) h
  obtain ⟨c, -, hc, -⟩ := exists_middle_vertex_of_even_antipath hG hS.connectedSet
    hP.reverse (fun w hw => hPX w (mem_interior_reverse.mp hw))
    (by rwa [pathLength_reverse]) (hws.adj _ le_rfl) hzX hzq h4S (fun _ hs => hS.not_adj_center hs)
    hqS fun w hw => hS.exists_adj_of_mem_succ hframe hws h3A hw
  have h2 : pathLength P.reverse = 2 := by rw [hc]; rfl
  rw [pathLength_reverse] at h2
  omega

/-- Let `G` be in `F₅`, let `(z, A₀)` be a frame, and let `x₀, …, x_{n+4}` be a `Y`-diamond. Let
`q ∈ A_{n+2}` be adjacent to `x_{n+4}` and `x_{n+3}`. Let `S` be a connected set with
`A_{n+1} ⊆ S ⊆ A_{n+2}` such that `q` has a neighbour in `S` and `x_{n+4}` has none. If `x_{n+3}`
has a neighbour in `A_{n+1}`, then so does `q`. To see this, take an antipath from `q` to `x_{n+3}`
with interior in `X_{n+2}` and add `x_{n+4}` to its end. -/
theorem IsYDiamond.exists_adj_wheelSystemA_of_common_neighbour (hG : InF5 G)
    (hframe : IsFrame G z A₀) (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (hq : q ∈ wheelSystemA G z A₀ x (n + 2)) (hq4 : G.Adj q (x (n + 4)))
    (hq3 : G.Adj q (x (n + 3))) (hS : IsIntermediateSet G z A₀ x n S) (hqS : ∃ s ∈ S, G.Adj q s)
    (h4S : ∀ s ∈ S, ¬ G.Adj (x (n + 4)) s)
    (h3A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a) :
    ∃ b ∈ wheelSystemA G z A₀ x (n + 1), G.Adj q b := by
  have hws := hd.isWheelSystem
  obtain ⟨Q, hQ, hQX⟩ := AnticonnectedSet.exists_antipath_interior_in
    (hws.anticonnectedSet_wheelSystemX (n + 2) (by omega)) (wheelSystemA_no_complete hq)
    (hws.not_vertexComplete (n + 3) (by omega) (by omega))
  obtain ⟨hP, hPX, hlen⟩ := hQ.concat_of_vertexComplete hQX hq4.symm
    hd.vertexComplete_last (hws.term_ne le_rfl (by omega) (by omega)) hd.not_adj_last
  have h3 := hQ.three_le_length_of_adj hq3
  have hQlen := hQ.isPathList.length_eq_pathLength_add_one
  exact exists_adj_wheelSystemA_of_antipath_to_last hG hframe hws (wheelSystemA_no_nbr hq) hq4 hP
    (by omega) (fun w hw => (wheelSystemX_succ x (n + 2)).superset (hPX w hw)) hS hqS h4S h3A

end PaperLib.PerfectGraph
