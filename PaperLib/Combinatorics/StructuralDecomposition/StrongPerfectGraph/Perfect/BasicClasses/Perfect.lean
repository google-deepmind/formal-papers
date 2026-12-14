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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.DoubleSplit.Perfect
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.LineGraph
import Mathlib.Tactic.TypeStar

/-!
# Basic graphs are perfect

A graph is basic if it or its complement is bipartite, or is the line graph of a bipartite graph, or
is a double split graph. This file shows that every basic graph is perfect. Bipartite graphs are
perfect, line graphs of bipartite graphs are perfect by König's edge colouring theorem, and double
split graphs are perfect by a direct argument. For the complements, Lovász's theorem says that the
complement of a perfect graph is perfect, and the complement of a double split graph is again a
double split graph.

## Main results

* `isPerfect_of_isBasic`: basic graphs are perfect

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

variable {V : Type*}
/-- Every basic graph on a finite vertex type is perfect. -/
theorem isPerfect_of_isBasic [Finite V] (G : SimpleGraph V) (hG : IsBasic G) :
    G.IsPerfect := by
  classical
  rcases hG with (hb | hl | hd) | (hb | hl | hd)
  -- `G` bipartite.
  · exact PaperLib.SimpleGraph.Colorable.isPerfect_of_two hb
  -- `G` the line graph of a bipartite graph.
  · obtain ⟨n, H, hHbip, ⟨e⟩⟩ := hl
    exact (SimpleGraph.Iso.isPerfect_iff e).mpr
      (isPerfect_lineGraph_of_isBipartite H hHbip)
  -- `G` a double split graph.
  · exact isPerfect_of_isDoubleSplitGraph G hd
  -- `Gᶜ` bipartite.
  · exact SimpleGraph.isPerfect_compl_iff_of_weakPerfect.mp
      (PaperLib.SimpleGraph.Colorable.isPerfect_of_two hb)
  -- `Gᶜ` the line graph of a bipartite graph.
  · obtain ⟨n, H, hHbip, ⟨e⟩⟩ := hl
    exact SimpleGraph.isPerfect_compl_iff_of_weakPerfect.mp ((SimpleGraph.Iso.isPerfect_iff e).mpr
      (isPerfect_lineGraph_of_isBipartite H hHbip))
  · have hGd : IsDoubleSplitGraph G := by
      have h := isDoubleSplitGraph_compl hd
      simpa using h
    exact isPerfect_of_isDoubleSplitGraph G hGd

end PaperLib.PerfectGraph
