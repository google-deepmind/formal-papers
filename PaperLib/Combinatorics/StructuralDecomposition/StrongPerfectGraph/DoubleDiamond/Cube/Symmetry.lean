/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Squares
import Mathlib.Tactic.TypeStar

/-!
# Symmetries of a cube

Let `(A, B, C, D)` be a cube in `G`. Then `(D, C, A, B)` is a cube in the complement `Gᶜ`. Doing
this twice shows that `(B, A, D, C)` is again a cube in `G`. The same holds for maximal cubes.
Passing to the complement exchanges the minor and the major vertices, so each statement on minor
vertices gives one on major vertices.

This file also gives short forms of the two kinds of vertices. In a cube `A` is anticomplete to `D`
and `B` is anticomplete to `C`. So a set `X` of vertices of the cube lies in one of `A ∪ B`, `C ∪
D`, `A ∪ C` and `B ∪ D` as soon as `X ∩ (A ∪ C)` is complete to `X ∩ (B ∪ D)`. A vertex `v` outside
the cube is therefore minor when its neighbours in `A ∪ C` are adjacent to its neighbours in `B ∪
D`. It is major when its nonneighbours in `A ∪ D` are nonadjacent to its nonneighbours in `B ∪ C`.

## Main results

* `IsCube.compl`, `IsCube.swap`, `MaximalCube.compl`, `MaximalCube.swap`: the symmetries
* `IsCube.minorForCube_iff`, `IsCube.majorForCube_iff`: the short forms
* `IsCube.minorForCube_swap_iff`, `IsCube.minorForCube_compl_iff`, `IsCube.majorForCube_compl_iff`:
  the symmetries for minor and major vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B C D : Set V} {v : V}

/-- If `(A, B, C, D)` is a cube in `G`, then `(D, C, A, B)` is a cube in the complement. -/
theorem IsCube.compl (h : IsCube G A B C D) : IsCube Gᶜ D C A B := by
  refine ⟨h.disjoint_C_D.symm, h.disjoint_A_D.symm, h.disjoint_B_D.symm, h.disjoint_A_C.symm,
    h.disjoint_B_C.symm, h.disjoint_A_B, h.nonempty_D, h.nonempty_C, h.nonempty_A, h.nonempty_B,
    SimpleGraph.isCompleteBetween_compl_iff.mpr ⟨h.disjoint_A_D.symm, h.anticomplete_A_D.symm⟩,
    SimpleGraph.isCompleteBetween_compl_iff.mpr ⟨h.disjoint_B_C.symm, h.anticomplete_B_C.symm⟩,
    anticomplete_compl_of_complete h.complete_B_D.symm,
    anticomplete_compl_of_complete h.complete_A_C.symm, h.antisquareConnected.symm, ?_⟩
  rw [AntisquareConnected, compl_compl]
  exact h.squareConnected

/-- If `(A, B, C, D)` is a cube, then so is `(B, A, D, C)`. -/
theorem IsCube.swap (h : IsCube G A B C D) : IsCube G B A D C := by
  simpa only [compl_compl] using h.compl.compl

/-- If `(A, B, C, D)` is a maximal cube in `G`, then `(D, C, A, B)` is a maximal cube in the
complement. -/
theorem MaximalCube.compl (h : MaximalCube G A B C D) : MaximalCube Gᶜ D C A B := by
  refine ⟨h.toIsCube.compl, fun {A' B' C' D'} h' hA hB hC hD => ?_⟩
  have h'' : IsCube G C' D' B' A' := by simpa only [compl_compl] using h'.compl.swap
  obtain ⟨hA, hB, hC, hD⟩ := h.eq_of_subset h'' hC hD hB hA
  exact ⟨hD, hC, hA, hB⟩

/-- If `(A, B, C, D)` is a maximal cube, then so is `(B, A, D, C)`. -/
theorem MaximalCube.swap (h : MaximalCube G A B C D) : MaximalCube G B A D C := by
  simpa only [compl_compl] using h.compl.compl

/-- Let `X` be a set of vertices of a cube. Then `X` lies in one of `A ∪ B`, `C ∪ D`, `A ∪ C` and
`B ∪ D` with `X ∩ (A ∪ C)` complete to `X ∩ (B ∪ D)` if and only if the vertices of `X` in `A ∪ C`
are adjacent to those in `B ∪ D`. The second condition gives the first because `A` is anticomplete
to `D` and `B` is anticomplete to `C`. -/
theorem IsCube.two_sides_and_complete_iff (h : IsCube G A B C D) {X : Set V}
    (hX : X ⊆ A ∪ B ∪ C ∪ D) :
    (X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D) ∧
        G.IsCompleteBetween (X ∩ (A ∪ C)) (X ∩ (B ∪ D)) ↔
      ∀ p ∈ A ∪ C, ∀ q ∈ B ∪ D, p ∈ X → q ∈ X → G.Adj p q := by
  refine ⟨fun ⟨_, hc⟩ p hp q hq hpX hqX => hc ⟨hpX, hp⟩ ⟨hqX, hq⟩, fun hadj =>
    ⟨?_, fun p hp q hq => hadj p hp.2 q hq.2 hp.1 hq.1⟩⟩
  have hAD := h.anticomplete_A_D
  have hBC := h.anticomplete_B_C.symm
  simp only [Set.subset_def, Set.mem_union, SimpleGraph.IsAntiCompleteBetween] at *
  grind

/-- A vertex outside a cube is minor if and only if its neighbours in `A ∪ C` are adjacent to its
neighbours in `B ∪ D`. -/
theorem IsCube.minorForCube_iff (h : IsCube G A B C D) : MinorForCube G A B C D v ↔
    v ∉ A ∪ B ∪ C ∪ D ∧ ∀ p ∈ A ∪ C, ∀ q ∈ B ∪ D, G.Adj v p → G.Adj v q → G.Adj p q := by
  rw [minorForCube_def, h.two_sides_and_complete_iff Set.inter_subset_right]
  refine and_congr_right fun _ => forall₂_congr fun p hp => forall₂_congr fun q hq => ?_
  have hpK : p ∈ A ∪ B ∪ C ∪ D := hp.elim (fun h => Or.inl (Or.inl (Or.inl h)))
    fun h => Or.inl (Or.inr h)
  have hqK : q ∈ A ∪ B ∪ C ∪ D := hq.elim (fun h => Or.inl (Or.inl (Or.inr h))) Or.inr
  simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hpK, hqK, and_true]

/-- A vertex outside a cube is major if and only if its nonneighbours in `A ∪ D` are nonadjacent to
its nonneighbours in `B ∪ C`. -/
theorem IsCube.majorForCube_iff (h : IsCube G A B C D) : MajorForCube G A B C D v ↔
    v ∉ A ∪ B ∪ C ∪ D ∧ ∀ p ∈ A ∪ D, ∀ q ∈ B ∪ C, ¬ G.Adj v p → ¬ G.Adj v q → ¬ G.Adj p q := by
  have hAC := h.complete_A_C
  have hBD := h.complete_B_D.symm
  rw [majorForCube_def]
  refine and_congr_right fun _ => ?_
  simp only [Set.subset_def, Set.mem_union, SimpleGraph.IsAntiCompleteBetween,
    SimpleGraph.IsCompleteBetween, Set.mem_inter_iff, Set.mem_sdiff,
    SimpleGraph.mem_neighborSet] at *
  grind

/-- The cubes `(A, B, C, D)` and `(B, A, D, C)` have the same minor vertices. -/
theorem IsCube.minorForCube_swap_iff (h : IsCube G A B C D) :
    MinorForCube G B A D C v ↔ MinorForCube G A B C D v := by
  rw [h.swap.minorForCube_iff, h.minorForCube_iff]
  simp only [Set.mem_union]
  grind [SimpleGraph.adj_comm]

/-- The major vertices of the complementary cube are the minor vertices of the cube. -/
theorem IsCube.majorForCube_compl_iff (h : IsCube G A B C D) :
    MajorForCube Gᶜ D C A B v ↔ MinorForCube G A B C D v := by
  rw [h.compl.majorForCube_iff, h.minorForCube_iff]
  have hAB := Set.disjoint_left.mp h.disjoint_A_B
  have hAD := Set.disjoint_left.mp h.disjoint_A_D
  have hBC := Set.disjoint_left.mp h.disjoint_B_C
  have hCD := Set.disjoint_left.mp h.disjoint_C_D
  simp only [Set.mem_union, SimpleGraph.compl_adj]
  grind [SimpleGraph.adj_comm]

/-- The minor vertices of the complementary cube are the major vertices of the cube. -/
theorem IsCube.minorForCube_compl_iff (h : IsCube G A B C D) :
    MinorForCube Gᶜ D C A B v ↔ MajorForCube G A B C D v := by
  have h' := (h.compl.majorForCube_compl_iff (v := v)).symm
  rw [compl_compl] at h'
  rw [h', h.majorForCube_iff, h.swap.majorForCube_iff]
  simp only [Set.mem_union]
  grind [SimpleGraph.adj_comm]

end PaperLib.PerfectGraph
