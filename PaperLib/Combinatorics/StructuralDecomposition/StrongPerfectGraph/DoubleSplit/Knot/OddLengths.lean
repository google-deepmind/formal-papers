/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# Knots in Berge graphs

This file shows that in a Berge graph the two paths and the two antipaths of a knot have odd length,
and that both paths or both antipaths have length one.

Each path of a knot closes to a hole through an end of `Q₁` and an end of `Q₂`. These two ends are
adjacent, and each of them sees exactly one end of the path. So the path has odd length. The
complement gives the same for the antipaths. Now suppose that some path `P` and some antipath `Q`
are both longer than one edge. The ends of all paths see the interior `Y` of `Q`. Since an end of
the other path has no neighbour on `P`, the theorem of Roussel and Rubio gives an internal vertex
`v` of `P` that sees all of `Y`. The ends `x` and `y` of `Q` do not see all of `Y`, and they are
adjacent. So an end `a` of `P`, then `x` and `y`, and then the other end `b` of `P` form a path of
length three between vertices that see `Y`. By the same theorem `v` sees `x` or `y`, but no internal
vertex of a path of a knot sees an end of an antipath.

## Main results

* `Knot.odd_and_short`: the lengths of the paths and antipaths of a knot

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

namespace Knot

variable {V : Type*} {G : SimpleGraph V} (k : Knot G)

/-- A path of a knot closes to a hole through an end of each antipath: take the end of `Q 0` that
sees the first end of the path, and the end of `Q 1` that sees the last end. -/
theorem isHoleList (i : Fin 2) :
    IsHoleList G (k.q 1 (k.sign i 1 + 1) :: k.q 0 (k.sign i 0) :: k.P i) := by
  have h₀ : ∀ a : Fin 2, a + a = 0 := by decide
  have h₁ : ∀ a : Fin 2, a + 1 + a = 1 := by decide
  refine (k.isPathFrom i).isHoleList_of_two_attachments (k.one_le_P i)
    (k.complete 0 _ (k.q_mem 0 _) _ (k.q_mem 1 _))
    ⟨fun h => k.disjoint i 0 _ h (k.q_mem 0 _), fun x hx => ?_⟩
    ⟨fun h => k.disjoint i 1 _ h (k.q_mem 1 _), fun x hx => ?_⟩
  · rw [G.adj_comm, k.adj_iff i 0 _ x hx, h₀]
  · rw [G.adj_comm, k.adj_iff i 1 _ x hx, h₁]

/-- In a Berge graph the paths of a knot have odd length. -/
theorem odd_pathLength_P (hG : IsBerge G) (i : Fin 2) : Odd (pathLength (k.P i)) :=
  odd_pathLength_of_isHoleList_cons_cons hG (k.isHoleList i)

/-- In a Berge graph the antipaths of a knot have odd length. -/
private theorem odd_pathLength_Q (hG : IsBerge G) (j : Fin 2) : Odd (pathLength (k.Q j)) :=
  k.compl.odd_pathLength_P hG.compl j

/-- In a Berge graph a path and an antipath of a knot are not both longer than one edge. -/
private theorem pathLength_eq_one_or [Finite V] (hG : IsBerge G) (i j : Fin 2) :
    pathLength (k.P i) = 1 ∨ pathLength (k.Q j) = 1 := by
  by_contra! h
  have hP : 2 ≤ pathLength (k.P i) := by have := k.one_le_P i; omega
  have hQ : 2 ≤ pathLength (k.Q j) := by have := k.one_le_Q j; omega
  have hY : AnticonnectedSet G {z | z ∈ interior (k.Q j)} :=
    (k.isAntipathFrom j).isPathList.connectedSet_interior
  have hcomplete : ∀ i s, VertexComplete G (k.p i s) {z | z ∈ interior (k.Q j)} :=
    fun i s w hw => k.adj_of_mem_interior hw i s
  -- an internal vertex of the path that sees the interior of the antipath
  obtain ⟨v, hv, hvY⟩ := exists_vertexComplete_interior_of_no_interior_adj hG (k.isPathFrom i)
    (k.odd_pathLength_P hG i) hP hY (hcomplete i 0) (hcomplete i 1) (hcomplete (i + 1) 0)
    fun w hw h => k.anticomplete i w (interior_subset hw) _ (k.p_mem _ _) h.symm
  -- the ends of the antipath miss a vertex of its interior, and they are adjacent
  have hq : ∀ t, ¬ VertexComplete G (k.q j t) {z | z ∈ interior (k.Q j)} := by
    obtain ⟨x, hx, hadj⟩ := (k.isAntipathFrom j).exists_interior_adj_head
      (by rw [pathLength] at hQ; omega)
    obtain ⟨y, hy, hadj'⟩ := (k.isAntipathFrom j).exists_interior_adj_last
      (by rw [pathLength] at hQ; omega)
    intro t
    fin_cases t
    exacts [fun h => hadj.2 (h x hx), fun h => hadj'.2 (h y hy)]
  have hqq : G.Adj (k.q j 0) (k.q j 1) := by
    by_contra h
    exact (k.isAntipathFrom j).not_adj_of_two_le_pathLength hQ
      ⟨(k.q_injective j).ne (by decide), h⟩
  have hqq' : ∀ t, G.Adj (k.q j t) (k.q j (t + 1)) := by
    intro t
    fin_cases t
    exacts [hqq, hqq.symm]
  have hpq : ∀ s t, k.p i s ≠ k.q j t := fun s t h =>
    k.disjoint i j _ (k.p_mem i s) (h ▸ k.q_mem j t)
  -- the path through both ends of the antipath
  have hpath : IsPathList G
      [k.p i 0, k.q j (k.sign i j), k.q j (k.sign i j + 1), k.p i 1] := by
    have hpp := (k.p_injective i).ne (by decide : (0 : Fin 2) ≠ 1)
    have hσ : ∀ a : Fin 2, a ≠ a + 1 ∧ 0 = a + a ∧ 1 = a + 1 + a ∧ 0 ≠ a + 1 + a ∧ 1 ≠ a + a := by
      decide
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hσ (k.sign i j)
    exact isPathList_four_iff.mpr ⟨k.adj_p_q_iff.mpr h₂, hqq' _, (k.adj_p_q_iff.mpr h₃).symm,
      fun h => h₄ (k.adj_p_q_iff.mp h), (k.isPathFrom i).not_adj_of_two_le_pathLength hP,
      fun h => h₅ (k.adj_p_q_iff.mp h.symm)⟩
  have hint : ∀ w ∈ interior [k.p i 0, k.q j (k.sign i j), k.q j (k.sign i j + 1), k.p i 1],
      ∃ t, w = k.q j t := fun w hw => by
    obtain h | h : w = _ ∨ w = _ := by simpa [interior] using hw
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨w, hw, hvw⟩ := exists_interior_adj_of_odd_path hG ⟨hpath, rfl, rfl⟩ ⟨1, rfl⟩
    (by simp [pathLength]) hY (fun w hw => let ⟨t, ht⟩ := hint w hw; ht ▸ hq t) (hcomplete i 0)
    (hcomplete i 1) hvY
  obtain ⟨t, rfl⟩ := hint w hw
  exact k.not_adj_of_mem_interior hv j t hvw

/-- In a Berge graph both paths and both antipaths of a knot have odd length, and either both paths
have length one or both antipaths have length one. This is statement 9.1 of Chudnovsky, Robertson,
Seymour and Thomas (2006). -/
theorem odd_and_short [Finite V] (hG : IsBerge G) :
    (∀ i, Odd (pathLength (k.P i))) ∧ (∀ j, Odd (pathLength (k.Q j))) ∧
      ((∀ i, pathLength (k.P i) = 1) ∨ ∀ j, pathLength (k.Q j) = 1) := by
  refine ⟨k.odd_pathLength_P hG, k.odd_pathLength_Q hG, ?_⟩
  by_contra! h
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h
  exact (k.pathLength_eq_one_or hG i j).elim hi hj

end Knot

end PaperLib.PerfectGraph
