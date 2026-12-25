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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.MinDegreeThree
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessSubgraph
import Mathlib.Tactic.TypeStar

/-!
# A `K₄` subdivision in a cyclically 3-connected graph

This file shows that every cyclically 3-connected graph has a subgraph that is a subdivision of
`K₄`. Dirac's theorem gives a subdivision of `K₄` in the 3-connected graph `J` that `H` subdivides.
So `K₄` is a topological minor of `J`, and `J` is a topological minor of `H`. This relation is
transitive, so `K₄` is a topological minor of `H`.

## Main results

* `CyclicallyThreeConnected.exists_k4_subdivision_subgraph`: a cyclically 3-connected graph has a
  `K₄` subdivision

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952) 85–92, doi:10.1112/jlms/s1-27.1.85
-/

public section

namespace PaperLib.PerfectGraph

/-- A cyclically 3-connected graph has a subgraph that is a subdivision of `K₄`.

This uses G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J.
London Math. Soc. 27 (1952) 85–92. -/
theorem CyclicallyThreeConnected.exists_k4_subdivision_subgraph {W : Type*} {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H) :
    ∃ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe := by
  obtain ⟨n, J, hJ, ι, T, hS⟩ := hc3
  -- `J` is 3-connected, so it has more than three vertices
  have := (Nat.card_pos_iff.mp ((Nat.succ_pos 3).trans_le hJ.add_one_le_natCard)).1
  have hK4 : (⊤ : SimpleGraph (Fin 4)).IsTopologicalMinor J :=
    isTopologicalMinor_iff_exists_subgraph_isSubdivision.mpr
      (exists_k4_subdivision_subgraph_of_min_degree_three J
        fun v => hJ.three_le_ncard_neighborSet v)
  exact isTopologicalMinor_iff_exists_subgraph_isSubdivision.mp
    (hK4.trans ⟨ι, hS.isTopologicalMinorModel⟩)

end PaperLib.PerfectGraph
