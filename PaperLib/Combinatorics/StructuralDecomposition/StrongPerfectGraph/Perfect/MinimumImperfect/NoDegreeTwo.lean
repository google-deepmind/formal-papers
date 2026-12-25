/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.SimpleGraph.NordhausGaddum
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.OddClosedWalk
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NotColourable
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import Mathlib.Tactic.TypeStar

/-!
# No vertex of degree two

This file shows that a minimum imperfect graph `G` has no vertex with exactly two neighbours.
Deleting a vertex `v` leaves a graph with a colouring with `ω(G)` colours, and `G` has no such
colouring, so `v` has at least `ω(G)` neighbours. A Berge graph that is not bipartite has a
triangle, so `ω(G)` is at least three.

## Main results

* `MinimumImperfect.neighborSet_ncard_ne_two`: no vertex of degree two

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A minimum imperfect graph has no vertex with exactly two neighbours. -/
theorem MinimumImperfect.neighborSet_ncard_ne_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) :
    ∀ v : V, (G.neighborSet v).ncard ≠ 2 := by
  classical
  have := Fintype.ofFinite V
  intro v hv
  have hnot := hG.not_colorable_cliqueNum
  -- `G - v` has a colouring with `ω` colours and `G` has none, so `v` has at least `ω` neighbours
  have hdeg := SimpleGraph.le_degree_of_not_colorable_of_colorable_induce_compl_singleton hnot
    ((colorable_cliqueNum_of_isPerfect _
      (hG.isPerfect_induce_of_ne_univ (X := {v}ᶜ) (by simp))).mono (G.cliqueNum_induce_le _))
  rw [← G.ncard_neighborSet, hv] at hdeg
  obtain ⟨a, ha⟩ : (G.neighborSet v).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  -- on the other hand `G` is not bipartite, so it has a triangle
  obtain ⟨x, y, z, hxy, hyz, hzx⟩ := exists_triangle_of_not_isBipartite hG.isBerge fun h =>
    hnot (h.mono (SimpleGraph.Adj.two_le_cliqueNum ha))
  have htri := SimpleGraph.is3Clique_iff.mpr ⟨x, y, z, hxy, hzx.symm, hyz, rfl⟩
  have hle := htri.isClique.card_le_cliqueNum
  rw [htri.card_eq] at hle
  omega

end PaperLib.PerfectGraph
