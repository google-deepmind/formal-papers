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
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RetainedEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.ColouringCliqueBound
import TauCeti.Combinatorics.Graph.Matching.EdgeColoring

/-!
# Line graphs of bipartite graphs are perfect

This file shows that the line graph of a finite bipartite graph is perfect. Every induced subgraph
is again the line graph of a bipartite graph. König's edge colouring theorem (König 1916) colours
it with as many colours as its maximum degree; we take this colouring from TauCeti
(`SimpleGraph.IsBipartite.edgeColorable_iff_maxDegree_le`). The edges at a vertex of maximum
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
  obtain ⟨_hle, φ, _hφval, hφbip⟩ := exists_iso_induce_lineGraph_retainedEdgeGraph H X
  let K : SimpleGraph W := retainedEdgeGraph H X
  have hKbip : K.IsBipartite := hφbip hH
  let : DecidableRel K.Adj := Classical.decRel _
  have hcolor : K.lineGraph.Colorable K.maxDegree :=
    hKbip.edgeColorable_iff_maxDegree_le.mpr le_rfl
  have hclique : ∃ Q : Finset K.edgeSet,
      K.lineGraph.IsClique (↑Q : Set K.edgeSet) ∧ Q.card = K.maxDegree := by
    cases isEmpty_or_nonempty W with
    | inl hW =>
        let : IsEmpty W := hW
        refine ⟨∅, ?_, ?_⟩
        · simp
        · rw [Finset.card_empty, K.maxDegree_of_subsingleton]
    | inr hW =>
        let : Nonempty W := hW
        obtain ⟨v, hv⟩ := K.exists_maximal_degree_vertex
        have hmem : ∀ e : {e : Sym2 W // e ∈ K.incidenceFinset v},
            (e : Sym2 W) ∈ K.edgeSet ∧ v ∈ (e : Sym2 W) := by
          intro e
          have h2 := e.property
          rw [K.mem_incidenceFinset] at h2
          exact ⟨h2.1, h2.2⟩
        let inc : {e : Sym2 W // e ∈ K.incidenceFinset v} ↪ K.edgeSet :=
          ⟨fun e => ⟨(e : Sym2 W), (hmem e).1⟩, by
            intro e f hef
            exact Subtype.ext (congrArg (fun z : K.edgeSet => (z : Sym2 W)) hef)⟩
        refine ⟨(K.incidenceFinset v).attach.map inc, ?_, ?_⟩
        · intro e he f hf hef
          rw [SimpleGraph.lineGraph_adj_iff_exists]
          refine ⟨hef, v, ?_, ?_⟩
          · obtain ⟨e', -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
            exact (hmem e').2
          · obtain ⟨f', -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hf)
            exact (hmem f').2
        · rw [Finset.card_map, Finset.card_attach,
            K.card_incidenceFinset_eq_degree, hv]
  rw [SimpleGraph.chromaticNumber_congr φ, SimpleGraph.cliqueNum_congr φ]
  exact chromaticNumber_eq_cliqueNum_of_colorable_of_clique K.lineGraph K.maxDegree hcolor hclique

end PaperLib.PerfectGraph
