/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.CrossTrackK33
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.NoCrossTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33Subgraph.Outcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33Subgraph.OutsideComponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K4SubdivisionSubgraph
import Mathlib.Tactic.TypeStar

/-!
# Bipartite cyclically 3-connected graphs

A bipartite cyclically 3-connected graph is `K₃,₃`, or a subdivision of `K₄`, or it has a subgraph
that is a subdivision of `K₄` with a nondegenerate line graph.

## Main results

* `k33_or_k4Subdivision_or_nondegenerate_subgraph`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.3)
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952) 85–92, doi:10.1112/jlms/s1-27.1.85
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Let `H` be bipartite and cyclically 3-connected. Then `H` is isomorphic to `K₃,₃`, or `H` is a
subdivision of `K₄`, or `H` has a subgraph that is a subdivision of `K₄` whose line graph is
nondegenerate. This is statement 5.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem k33_or_k4Subdivision_or_nondegenerate_subgraph {W : Type*} [Finite W] (H : SimpleGraph W)
    (hbip : H.IsBipartite) (hc3 : CyclicallyThreeConnected H) :
    Nonempty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
    IsSubdivision (⊤ : SimpleGraph (Fin 4)) H ∨
    (∃ S : H.Subgraph,
      IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) S.coe) := by
  classical
  apply k33_or_k4Subdivision_of_steps H hbip hc3
  · exact hasK4SubdivisionSubgraph_of_cyclicallyThreeConnected
      H hc3
  · intro hbip' hc3' hdeg P Q hPlen hQlen hP hQ hdisj hPodd hQodd e11 e1n em1 emn
    by_cases hno : ∀ (R : List W) (a b : W), IsTrackFrom H R a b → a ∈ P → b ∈ Q →
        s(P[0], Q[0]) ∈ trackEdges R ∨
        s(P[0], Q[Q.length - 1]) ∈ trackEdges R ∨
        s(P[P.length - 1], Q[0]) ∈ trackEdges R ∨
        s(P[P.length - 1], Q[Q.length - 1]) ∈ trackEdges R
    · exact Or.inl
        (isSubdivision_k4_of_no_cross_track
          hbip' hc3' P Q hPlen hQlen hP hQ hdisj hPodd hQodd e11 e1n em1 emn hno)
    · right
      push Not at hno
      obtain ⟨R, a, b, hR, ha, hb, h11, h1n, hm1, hmn⟩ := hno
      exact exists_k33_subgraph_of_cross_track
        H hbip' P Q hPlen hQlen hP hQ hdisj e11 e1n em1 emn hdeg
        ⟨a, b, R, ha, hb, hR, h11, h1n, hm1, hmn⟩
  · apply k33SubgraphGivesOutcome_of_componentYieldsNondegenerate H
    intro _ hc3' J hJ houtside
    exact exists_nondegenerate_k4_of_k33_subgraph H hc3' J hJ houtside

end PaperLib.PerfectGraph
