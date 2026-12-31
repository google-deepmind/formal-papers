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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.AntipathOverConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.ChangeOfTerms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.IntermediateSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.LastTermToHub
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.MiddleVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.Reindexing
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Descent for polished diamonds

This file shows that a polished `Y`-diamond of height `t + 1 ≥ 5` can be replaced by a diamond or
square of height `t − 1`, or by a polished diamond of height `t`. The new hub `Y'` either contains
`Y` or is a set to which `z` is not complete.

## Main results

* `exists_smaller_of_polishedYDiamond`: the smaller system

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 20.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `x₀, …, x_{n+4}` be a wheel system, and let `p` be an `X_{n+3}`-complete vertex with no
neighbour in `A_{n+2}`. Let `q ∈ A_{n+3}` be adjacent to `p` and not to `x_{n+3}`, be
`X_{n+2}`-complete, and have a neighbour in `A_{n+2}`. If `x_{n+3}` has a neighbour in `A_{n+1}`,
then so does `q`. Otherwise let `c` be the second vertex of a path from `q` to `A_{n+1}`. There is
an odd antipath from `x_{n+3}` to `c`, and it becomes even by adding `q`. The connected set formed
by `A_{n+1}` and the later vertices of the path then shows that this even antipath has length two,
but it is longer. -/
private theorem exists_adj_wheelSystemA_of_common_neighbour [Finite V] {G : SimpleGraph V}
    (hG : InF5 G) {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {n : ℕ}
    (hws : IsWheelSystem G z A₀ x (n + 4)) {p q : V}
    (hpX : VertexComplete G p (wheelSystemX x (n + 3)))
    (hpA : ∀ a ∈ wheelSystemA G z A₀ x (n + 2), ¬ G.Adj p a)
    (hq : q ∈ wheelSystemA G z A₀ x (n + 3)) (hqp : G.Adj q p)
    (hqX : VertexComplete G q (wheelSystemX x (n + 2))) (hq3 : ¬ G.Adj q (x (n + 3)))
    (hqA : ∃ b ∈ wheelSystemA G z A₀ x (n + 2), G.Adj q b)
    (h3A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a) :
    ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj q a := by
  have hA := hframe.isIntermediateSet_lower x n
  have hqA' : q ∉ wheelSystemA G z A₀ x (n + 2) := fun h => hpA q h hqp.symm
  by_contra! hno
  obtain ⟨c, hc, hqc, S, hS, hA1S, hSsub, hqS, hqnoS, hcS⟩ :=
    ConnectedSet.exists_adj_and_superset_of_not_adj
      ((connectedSet_wheelSystemA hframe.nonempty).union_singleton hqA)
      (hA.subset_upper.trans Set.subset_union_left) hA.connectedSet
      (hframe.nonempty.mono (hws.subset_wheelSystemA_of_one_le hframe (Nat.succ_pos n)))
      (Or.inr rfl) (fun h => hqA' (hA.subset_upper h)) hno
  have hcA : c ∈ wheelSystemA G z A₀ x (n + 2) := hc.resolve_right hqc.ne'
  have hS' : IsIntermediateSet G z A₀ x n S := ⟨hS, hA1S, fun s hs =>
    (hSsub hs).resolve_right fun h => hqS (Set.mem_singleton_iff.mp h ▸ hs)⟩
  have hSc := hS'.union_singleton hcA hcS
  obtain ⟨r, hr, hqr, hr3, Q, hQ, hodd, hQX⟩ := exists_middle_vertex hG hws (by omega)
    (hpX _ (self_mem_wheelSystemX x le_rfl)) hpA (wheelSystemA_no_nbr hq) hqp hqX hq3
    hSc.connectedSet hSc.subset_upper ⟨c, Or.inr rfl, hqc⟩
    (h3A.imp fun a ha => ⟨hSc.lower_subset ha.1, ha.2⟩)
  obtain rfl : r = c := hr.resolve_left fun h => hqnoS r h hqr
  obtain ⟨hP, hPX, hlen⟩ := hQ.reverse.concat_of_vertexComplete
    (fun y hy => hQX y (mem_interior_reverse.mp hy)) hqc hqX
    (ne_of_mem_of_not_mem hq (hws.term_notMem_wheelSystemA (by omega))) hq3
  rw [pathLength_reverse] at hlen
  obtain ⟨c', -, hc', -⟩ := exists_middle_vertex_of_even_antipath hG hS
    hP.reverse (fun y hy =>
      (wheelSystemX_succ x (n + 2)).superset (hPX y (mem_interior_reverse.mp hy)))
    (by rw [pathLength_reverse, hlen]; exact hodd.add_one) hqp.symm hpX (hpA r hcA) hqnoS
    (fun a ha => hpA a (hS'.subset_upper ha)) hcS
    fun y hy => hS'.exists_adj_of_mem_succ hframe hws h3A hy
  have h2 : pathLength (Q.reverse ++ [q]).reverse = 2 := by rw [hc']; rfl
  rw [pathLength_reverse, hlen] at h2
  have hQ3 := hQ.three_le_length_of_adj hr3.symm
  have hQlen := hQ.isPathList.length_eq_pathLength_add_one
  omega

/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_{t+1}` be a polished `Y`-diamond
with `t + 1 ≥ 5`. Then there is a set `Y'`, with `Y ⊆ Y'` or `z` not `Y'`-complete, such that there
is a `Y'`-diamond or `Y'`-square of height `t − 1` or a polished `Y'`-diamond of height `t`. The hub
of such a system is always nonempty and anticonnected and avoids `A₀ ∪ {z}`. This is statement 20.5
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_smaller_of_polishedYDiamond [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀) (Y : Set V)
    (x : ℕ → V) (t : ℕ) (hpol : IsPolishedYDiamond G z A₀ x (t + 1) Y) (ht : 5 ≤ t + 1) :
    ∃ Y' : Set V, (Y ⊆ Y' ∨ ¬ VertexComplete G z Y') ∧ HasSmallerSystem G z A₀ t Y' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_succ_le_succ ht)
  by_contra! hcon
  have hd := hpol.isYDiamond
  have hws : IsWheelSystem G z A₀ x (n + 4) := hd.isWheelSystem.truncate (by omega) (Nat.le_succ _)
  have h5X : VertexComplete G (x (n + 5)) (wheelSystemX x (n + 3)) := hd.vertexComplete_last
  have h53 := h5X _ (self_mem_wheelSystemX x le_rfl)
  have h5A : ∀ a ∈ wheelSystemA G z A₀ x (n + 2), ¬ G.Adj (x (n + 5)) a := hpol.not_adj
  obtain ⟨q, hq : q ∈ wheelSystemA G z A₀ x (n + 3), hq5, hq4, hqA⟩ := hpol.exists_common_adj
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hq
  obtain ⟨hqX, hq3⟩ := hws.vertexComplete_and_not_adj_of_notMem hframe (Nat.succ_pos (n + 1)) hq
    (fun h => h5A q h hq5.symm) hqA
  obtain ⟨h3A, h3X⟩ := exists_adj_and_not_vertexComplete hG.toInF5 hframe hws h53 h5A hq hq5 hqX hq3
    hqA (hcon {q} (Or.inr fun h => hzq (h q rfl)))
  have hqA' := exists_adj_wheelSystemA_of_common_neighbour hG.toInF5 hframe hws
    h5X h5A hq hq5 hqX hq3 hqA h3A
  have hA := hframe.isIntermediateSet_lower x n
  obtain ⟨r, hr, hqr, hr3, -⟩ := exists_middle_vertex hG.toInF5 hws (by omega) h53 h5A hzq hq5 hqX
    hq3 hA.connectedSet hA.subset_upper hqA' h3A
  have hY : IsYWheelSystem G z A₀ x (n + 4) (Y ∪ {x (n + 5)}) := hd.isYWheelSystem_union
  have hno : ¬ HasSmallerSystem G z A₀ (n + 4) (Y ∪ {x (n + 5)}) :=
    hcon _ (Or.inl Set.subset_union_left)
  have h4A : ∀ a ∈ wheelSystemA G z A₀ x (n + 1), ¬ G.Adj (x (n + 4)) a := by
    intro a ha h
    by_cases h4X : VertexComplete G (x (n + 4)) (wheelSystemX x (n + 1))
    · exact hno (Or.inl (hY.exists_isYDiamond_skip hpol.not_vertexComplete h4X ⟨a, ha, h⟩))
    · exact hcon Y (Or.inl subset_rfl) (Or.inr (Or.inr (hd.exists_isPolishedYDiamond_skip hframe
        (fun b hb => h5A b (hA.subset_upper hb)) h3A h3X ⟨a, ha, h⟩ h4X hzq hq5 hq4 hq3 hqA')))
  have h43 : G.Adj (x (n + 4)) (x (n + 3)) := hws.adj_of_middle_edge hG.isBerge le_rfl (by omega)
    hzq (wheelSystemA_no_nbr hr) hqr hq4 hq3 hr3 fun h => h4A r hr h.symm
  exact hno (hY.hasSmallerSystem hframe h43 h4A hzq hq4 hqX hq3 hqA' h3A h3X)

end PaperLib.PerfectGraph
