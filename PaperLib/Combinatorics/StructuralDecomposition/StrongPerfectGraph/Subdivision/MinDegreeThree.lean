/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.GraphMinor.K4MinorFree
import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessSubgraph
import Mathlib.Tactic.TypeStar

/-!
# Minimum degree three gives a subdivision of `K₄`

Every finite nonempty simple graph in which every vertex has degree at least three contains a
subdivision of `K₄` as a subgraph. This is a theorem of Dirac (1952). PaperLib has Dirac's theorem
for `K₄` minors, and a graph with a `K₄` minor contains a subdivision of `K₄`, since `K₄` has
maximum degree three.

## Main results

* `exists_k4_subdivision_subgraph_of_min_degree_three`: Dirac's theorem

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952) 85–92, doi:10.1112/jlms/s1-27.1.85
-/

public section

namespace PaperLib.PerfectGraph

/-- Every finite nonempty graph of minimum degree at least three contains a subgraph that is a
subdivision of `K₄`. This is a theorem of Dirac (1952). The graph must be nonempty, since for the
empty graph the degree condition holds trivially. -/
theorem exists_k4_subdivision_subgraph_of_min_degree_three
    {U : Type*} [Finite U] [Nonempty U] (J : SimpleGraph U)
    (hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard) :
    ∃ S : J.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe := by
  classical
  have := Fintype.ofFinite U
  have hdeg' : ∀ u : U, 3 ≤ J.degree u := fun u => by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    exact hdeg u
  -- a vertex and its neighbours give at least four vertices
  obtain ⟨u⟩ := ‹Nonempty U›
  have hcard : 4 ≤ Fintype.card U := (hdeg' u).trans_lt (J.degree_lt_card_verts u)
  exact isTopologicalMinor_iff_exists_subgraph_isSubdivision.mp
    (SimpleGraph.isMinor_completeGraph_fin4_iff_isTopologicalMinor.mp
      (SimpleGraph.isMinor_completeGraph_fin4_of_four_le_card_of_three_le_degree hcard hdeg'))

end PaperLib.PerfectGraph
