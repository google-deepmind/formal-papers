/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Realize
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Dirac.DegreeFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Dirac.Induction
import Mathlib.Tactic.TypeStar

/-!
# Minimum degree three gives a subdivision of `K₄`

Every finite nonempty simple graph in which every vertex has degree at least three contains a
subdivision of `K₄` as a subgraph. This is a theorem of Dirac (1952). It is used to find a
subdivision of `K₄` inside the root graph of a line graph.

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
  have := Fintype.ofFinite U
  classical
  let root : U := Classical.choice (inferInstance : Nonempty U)
  have hcard : 2 ≤ Nat.card U := by
    have hrootDegree := hdeg root
    have hlt :=
      ncard_neighborSet_lt_card J root
    omega
  have hcondition :
      DegreeCondition J root none :=
          by
    intro x _
    exact hdeg x
  exact
    exists_subgraph_isSubdivision_of_hasK4Datum
      (hasK4Datum_of_degreeCondition
        J root none hcard hcondition)

end PaperLib.PerfectGraph
