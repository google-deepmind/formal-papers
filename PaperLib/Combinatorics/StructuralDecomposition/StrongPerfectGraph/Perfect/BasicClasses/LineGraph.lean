/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RetainedEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import TauCeti.Combinatorics.Graph.Matching.EdgeColoring

/-!
# Line graphs of bipartite graphs are perfect

This file shows that the line graph of a finite bipartite graph is perfect. Every induced subgraph
is again the line graph of a bipartite graph. König's edge colouring theorem (König 1916) colours it
with as many colours as the maximum degree of that bipartite graph. We take this colouring from
TauCeti (`SimpleGraph.IsBipartite.edgeColorable_iff_maxDegree_le`). The edges at a vertex of maximum
degree form a clique of that size.

## Main results

* `isPerfect_lineGraph_of_isBipartite`: line graphs of bipartite graphs are perfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*, Math. Ann.
  77 (1916) 453–465, doi:10.1007/BF01456961
-/

public section

namespace PaperLib.PerfectGraph

/-- The line graph of every finite bipartite graph is perfect. -/
theorem isPerfect_lineGraph_of_isBipartite
    {W : Type*} [Finite W]
    (H : SimpleGraph W) (hH : H.IsBipartite) :
    (H.lineGraph).IsPerfect := by
  have := Fintype.ofFinite W
  classical
  intro X _
  obtain ⟨K, hK, ⟨φ⟩⟩ := exists_iso_lineGraph_of_embedding (SimpleGraph.Embedding.induce X)
  have hcolor : K.lineGraph.Colorable K.maxDegree :=
    (show K.IsBipartite from hH.mono_left hK).edgeColorable_iff_maxDegree_le.mpr le_rfl
  -- the edges at a vertex form a clique
  have hclique : K.maxDegree ≤ K.lineGraph.cliqueNum :=
      K.maxDegree_le_of_forall_degree_le _ fun v => by
    have hQ : K.lineGraph.IsClique (↑(SimpleGraph.starEdges K v).toFinset : Set K.edgeSet) := by
      simpa using SimpleGraph.isClique_starEdges K v
    rw [← K.ncard_neighborSet, ← SimpleGraph.ncard_starEdges, Set.ncard_eq_toFinset_card']
    exact hQ.card_le_cliqueNum
  rw [SimpleGraph.chromaticNumber_congr φ, SimpleGraph.cliqueNum_congr φ]
  exact chromaticNumber_eq_cliqueNum_of_colorable (hcolor.mono hclique)

end PaperLib.PerfectGraph
