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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.WeakPerfect
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.DoubleSplit
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.LineGraph
import Mathlib.Tactic.TypeStar

/-!
# Basic graphs are perfect

A graph is basic if it or its complement is bipartite, or is the line graph of a bipartite graph, or
is a double split graph. This file shows that every basic graph is perfect. Bipartite graphs are
perfect, line graphs of bipartite graphs are perfect by König's edge colouring theorem, and double
split graphs are perfect by a direct argument. By Lovász's theorem the complement of a perfect graph
is perfect, so this also covers the graphs whose complement is in one of the three classes.

## Main results

* `IsBasic.isPerfect`: basic graphs are perfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*, Math. Ann.
  77 (1916) 453–465, doi:10.1007/BF01456961
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972) 253–267,
  doi:10.1016/0012-365X(72)90006-4
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Bipartite graphs, line graphs of bipartite graphs and double split graphs are perfect. -/
private theorem isPerfect_of_isBasicClass
    (h : G.IsBipartite ∨ IsLineGraphOfBipartite G ∨ IsDoubleSplitGraph G) : G.IsPerfect := by
  rcases h with h | ⟨n, H, hH, ⟨e⟩⟩ | h
  · exact PaperLib.SimpleGraph.Colorable.isPerfect_of_two h
  · exact (SimpleGraph.Iso.isPerfect_iff e).mpr (isPerfect_lineGraph_of_isBipartite H hH)
  · exact h.isPerfect

/-- Every basic graph on a finite vertex type is perfect. -/
theorem IsBasic.isPerfect (hG : IsBasic G) : G.IsPerfect :=
  hG.elim isPerfect_of_isBasicClass fun h =>
    SimpleGraph.isPerfect_compl_iff_of_weakPerfect.mp (isPerfect_of_isBasicClass h)

end PaperLib.PerfectGraph
