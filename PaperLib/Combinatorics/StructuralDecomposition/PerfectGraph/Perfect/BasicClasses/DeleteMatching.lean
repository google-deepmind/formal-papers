/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.TypeStar

/-!
# Deleting a matching lowers the maximum degree

If a matching covers every vertex of maximum degree, deleting its edges lowers the maximum degree by
one. This file proves this. Together with the matching found from Hall's theorem, it gives König's
theorem on edge colourings of bipartite graphs by induction.

## Main results

* `maxDegree_deleteEdges_le_of_covering_matching`: the maximum degree drops

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*, Math. Ann.
  77 (1916) 453–465, doi:10.1007/BF01456961
-/

public section

namespace PaperLib.PerfectGraph

/-- Deleting the edges of a matching that covers every vertex of maximum degree gives a graph whose
maximum degree is at most the old maximum degree minus one. -/
theorem maxDegree_deleteEdges_le_of_covering_matching
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (M : G.Subgraph)
    (hM : M.IsMatching)
    (hcover : ∀ v : W, G.degree v = G.maxDegree → v ∈ M.verts) :
    letI : DecidablePred (· ∈ M.edgeSet) := Classical.decPred _
    (G.deleteEdges M.edgeSet).maxDegree ≤ G.maxDegree - 1 := by
  classical
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  have hsub : (G.deleteEdges M.edgeSet).neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hw ⊢
    exact hw.1
  have hle : (G.deleteEdges M.edgeSet).degree v ≤ G.degree v := Finset.card_le_card hsub
  have hmax : G.degree v ≤ G.maxDegree := SimpleGraph.degree_le_maxDegree G v
  by_cases hv : G.degree v = G.maxDegree
  · obtain ⟨w, hw, -⟩ := hM (hcover v hv)
    have hwmem : w ∈ G.neighborFinset v := by
      simp only [SimpleGraph.mem_neighborFinset]
      exact M.adj_sub hw
    have hwnot : w ∉ (G.deleteEdges M.edgeSet).neighborFinset v := by
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, not_and, not_not]
      intro _
      exact (SimpleGraph.Subgraph.mem_edgeSet).2 hw
    have hssub : (G.deleteEdges M.edgeSet).neighborFinset v ⊂ G.neighborFinset v :=
      ⟨hsub, fun h => hwnot (h hwmem)⟩
    have hlt : (G.deleteEdges M.edgeSet).degree v < G.degree v := Finset.card_lt_card hssub
    omega
  · omega

end PaperLib.PerfectGraph
