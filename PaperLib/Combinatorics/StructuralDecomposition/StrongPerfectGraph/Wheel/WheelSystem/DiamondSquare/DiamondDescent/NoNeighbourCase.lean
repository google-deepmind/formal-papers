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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.AntipathOverConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.EvenAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.HoleThroughCenter
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.LastTermToHub
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar

/-!
# When `x_{n+3}` has no neighbour in the set

In the descent for diamonds, let `q ∈ A_{n+2}` be adjacent to `x_{n+4}` and `x_{n+3}`, and let `S`
be a connected set between `A_{n+1}` and `A_{n+2}` with a neighbour of `q`. This file treats the
case where `x_{n+3}` has no neighbour in `S`. An even antipath from `x_{n+3}` to `q` then gives a
wheel with hub `Y`. The antipath has just one internal vertex `x_j`, and `x_j`, `x_{n+3}` and `q`
are on a hole through `z`. A long antihole cannot contain all three, and this shows that `q` and `z`
are `Y`-complete.

## Main results

* `IsYDiamond.exists_isWheel_of_no_adj_set`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ}
  {Y S : Set V} {q : V}

/-- Let `G` be in `F₅`, let `(z, A₀)` be a frame, and let `x₀, …, x_{n+4}` be a wheel system. Let
`q ∈ A_{n+2}` be adjacent to `x_{n+3}`, and let `S` be a connected set with
`A_{n+1} ⊆ S ⊆ A_{n+2}` that contains a neighbour of `q` and no neighbour of `x_{n+3}`. If there is
an even antipath from `x_{n+3}` to `q` with interior in `X_{n+2}`, then some `x_j` with `j ≤ n + 2`
is adjacent neither to `x_{n+3}` nor to `q`, and there is a path of length at least four from
`x_{n+3}` to `x_j` that starts with `x_{n+3}, q` and has its interior in `A_{n+2}`. -/
private theorem exists_path_to_middle_term (hG : InF5 G) (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x (n + 4)) (hq : q ∈ wheelSystemA G z A₀ x (n + 2))
    (hq3 : G.Adj q (x (n + 3))) (hS : IsIntermediateSet G z A₀ x n S) (hqS : ∃ s ∈ S, G.Adj q s)
    (h3S : ∀ s ∈ S, ¬ G.Adj (x (n + 3)) s) {Q : List V} (hQ : IsAntipathFrom G Q (x (n + 3)) q)
    (hQX : ∀ y ∈ interior Q, y ∈ wheelSystemX x (n + 2)) (heven : Even (pathLength Q)) :
    ∃ j ≤ n + 2, ¬ G.Adj (x j) (x (n + 3)) ∧ ¬ G.Adj (x j) q ∧ ∃ P : List V,
      IsPathFrom G (x (n + 3) :: P) (x (n + 3)) (x j) ∧ 4 ≤ pathLength (x (n + 3) :: P) ∧ q ∈ P ∧
        ∀ v ∈ interior (x (n + 3) :: P), v ∈ wheelSystemA G z A₀ x (n + 2) := by
  have hle := Nat.le_succ (n + 3)
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hq
  obtain ⟨_, ⟨j, hj, rfl⟩, -, h3j, hjq, P, hP, hodd, hPS⟩ :=
    exists_middle_vertex_of_even_antipath hG hS.connectedSet hQ hQX heven (hws.adj _ hle)
      (hws.vertexComplete_z_wheelSystemX (by omega)) hzq h3S (fun _ hs => hS.not_adj_center hs) hqS
      fun y hy => hS.exists_adj hframe hws hy
  have hPmem := fun w (hw : w ∈ P) => hP.mem_ends_or_mem_of_interior_subset hPS hw
  have hR : IsPathFrom G (x (n + 3) :: P) (x (n + 3)) (x j) := by
    refine hP.cons hq3.symm (fun h => ?_) fun w hw hwq => ?_
    · rcases hPmem _ h with h | h | h
      exacts [hq3.ne h.symm, h3j.1 h, hS.term_notMem hws hle h]
    · rcases hPmem w hw with h | h | h
      exacts [(hwq h).elim, h ▸ h3j.2, h3S w h]
  have h2 := hP.two_le_pathLength_of_odd_of_not_adj hodd fun h => hjq.2 h.symm
  refine ⟨j, hj, fun h => h3j.2 h.symm, hjq.2, P, hR, ?_, hP.ends_mem.1,
    fun w hw => ?_⟩
  · obtain ⟨k, hk⟩ := hodd
    rw [pathLength_cons, hP.isPathList.length_eq_pathLength_add_one]
    omega
  · obtain ⟨hw, hw3, hwj⟩ := hR.mem_interior_iff.mp hw
    rcases hPmem w ((List.mem_cons.mp hw).resolve_left hw3) with h | h | h
    exacts [h ▸ hq, (hwj h).elim, hS.subset_upper h]

/-- Let `G` be in `F₆`, and let `C` be a hole of length more than four that contains `a`, `b` and
`q`, where `a` is adjacent to neither `b` nor `q`, and `b` is adjacent to `q`. Let `p` be adjacent
to `a` and `q` but not to `b`. Let `W` be an anticonnected set such that `a` and `b` are
`W`-complete and `p` is not. Then `q` is `W`-complete. Otherwise an antipath from `q` to `p` with
interior in `W` closes with `a` and `b` to an antihole of length more than four. It shares three
vertices with `C`, which is impossible. -/
private theorem vertexComplete_of_mem_hole (hG : InF6 G) {C : List V} (hC : IsHoleList G C)
    (h4 : 4 < C.length) {a b p : V} (haC : a ∈ C) (hbC : b ∈ C) (hqC : q ∈ C) (hab : ¬ G.Adj a b)
    (haq : ¬ G.Adj a q) (hbq : G.Adj b q) (hpa : G.Adj p a) (hpq : G.Adj p q) (hpb : ¬ G.Adj p b)
    {W : Set V} (hW : AnticonnectedSet G W) (haW : VertexComplete G a W)
    (hbW : VertexComplete G b W) (hpW : ¬ VertexComplete G p W) : VertexComplete G q W := by
  by_contra hqW
  obtain ⟨D, hD, hDW⟩ := hW.exists_antipath_interior_in hqW hpW
  have hD3 := hD.three_le_length_of_adj hpq.symm
  have hne : a ≠ b := fun h => haq (h ▸ hbq)
  have haq' : a ≠ q := fun h => hab (h ▸ hbq.symm)
  have hA : IsAntiholeList G (b :: a :: D) := hD.isAntiholeList_of_two_witnesses
    hDW haW hbW hab haq hpa.symm (fun h => hpb h.symm) hbq
  have hle := length_antihole_le_four_of_three_shared hG hC h4 hA hne haq' hbq.ne
    ⟨haC, List.mem_cons_of_mem _ List.mem_cons_self⟩ ⟨hbC, List.mem_cons_self⟩
    ⟨hqC, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hD.ends_mem.1)⟩
  rw [List.length_cons, List.length_cons] at hle
  omega

/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_{n+4}` be a `Y`-diamond.
Suppose no `Y' ⊇ Y` has a diamond or square that is smaller than one of height `n + 4`. Let
`q ∈ A_{n+2}` be adjacent to `x_{n+4}` and `x_{n+3}`, and let `S` be a connected set with
`A_{n+1} ⊆ S ⊆ A_{n+2}` that contains a neighbour of `q` and no neighbour of `x_{n+3}`. Then `z` is
`Y`-complete and there is a wheel with hub `Y`. The rim consists of `z` and a path from `x_{n+3}`
through `q` to some `x_j`. The vertex `q` is `Y`-complete, since otherwise there would be a long
antihole through `q`, `x_j` and `x_{n+3}`. If `z` were not `Y`-complete, then `q` would also be
complete to `Y ∪ {z}`, but it is not adjacent to `z`. -/
theorem IsYDiamond.exists_isWheel_of_no_adj_set (hG : InF7 G) (hframe : IsFrame G z A₀)
    (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (hnone : ∀ Y' : Set V, Y ⊆ Y' → ¬ HasSmallerSystem G z A₀ (n + 4) Y')
    (hq : q ∈ wheelSystemA G z A₀ x (n + 2)) (hq4 : G.Adj q (x (n + 4)))
    (hq3 : G.Adj q (x (n + 3))) (hS : IsIntermediateSet G z A₀ x n S) (hqS : ∃ s ∈ S, G.Adj q s)
    (h3S : ∀ s ∈ S, ¬ G.Adj (x (n + 3)) s) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have hws := hd.isWheelSystem
  obtain ⟨Q, hQ, hQX, heven⟩ := hd.exists_even_antipath hG.isBerge hframe
    (fun a ha => h3S a (hS.lower_subset ha)) hq hq3.symm hnone
  obtain ⟨j, hj, hj3, hjq, P, hP, h4, hqP, hPA⟩ :=
    exists_path_to_middle_term hG.toInF5 hframe hws hq hq3 hS hqS h3S hQ hQX heven
  have hC := hws.isHoleList_of_path (Nat.le_succ _) (by omega) (k := n + 2) (by omega) hP
    (le_trans (by decide) h4) hPA
  rw [pathLength_cons] at h4
  have key := fun W => vertexComplete_of_mem_hole hG.toInF6 hC
    (by rw [List.length_cons, List.length_cons]; omega)
    (List.mem_cons_of_mem _ hP.ends_mem.2)
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hqP)) hj3 hjq hq3.symm
    (hd.vertexComplete_last _ (self_mem_wheelSystemX x hj)) hq4.symm hd.not_adj_last (W := W)
  have hjY := hd.vertexComplete_lt j (by omega)
  have h3Y := hd.vertexComplete_lt (n + 3) (by omega)
  have hqY := key Y hd.anticonnected hjY h3Y hd.not_vertexComplete_last
  have hz : VertexComplete G z Y := by
    by_contra hz
    exact wheelSystemA_no_nbr hq (key (Y ∪ {z}) (hd.anticonnected.union_singleton
      hz) (vertexComplete_union_singleton.mpr ⟨hjY, (hws.adj j (by omega)).symm⟩)
      (vertexComplete_union_singleton.mpr ⟨h3Y, (hws.adj _ (Nat.le_succ _)).symm⟩)
      (fun h => hd.not_vertexComplete_last (vertexComplete_union_singleton.mp h).1) z
      (Or.inr rfl)).symm
  exact ⟨hz, _, hd.isWheel_of_path hz (by omega) (by omega) (k := n + 2) (by omega) hP
    (by rwa [pathLength_cons]) hPA
    ⟨x (n + 3), List.mem_cons_self, q, List.mem_cons_of_mem _ hqP, hq3.symm, h3Y, hqY⟩⟩

end PaperLib.PerfectGraph
