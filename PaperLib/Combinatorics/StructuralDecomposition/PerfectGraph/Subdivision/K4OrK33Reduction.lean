/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import Mathlib.Tactic.TypeStar

/-!
# Three steps toward `K₄` and `K₃,₃` subdivisions

This file splits the theorem on bipartite cyclically 3-connected graphs into three steps and proves
the theorem from them. The steps are: there is a `K₄` subdivision, two disjoint odd tracks give a
`K₃,₃` subgraph, and a `K₃,₃` subgraph gives the result.

## Main definitions

* `HasK4SubdivisionSubgraph`: some subgraph is a subdivision of `K₄`
* `TwoTracksYieldK33`: two disjoint odd tracks give `K₄` or a `K₃,₃` subgraph
* `K33SubgraphGivesOutcome`: a `K₃,₃` subgraph gives the result

## Main results

* `k33_or_k4Subdivision_of_steps`: the result from the three steps

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952) 85–92, doi:10.1112/jlms/s1-27.1.85
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Some subgraph of `H` is a subdivision of `K₄`. -/
@[expose] def HasK4SubdivisionSubgraph (H : SimpleGraph W) : Prop :=
  ∃ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe

/-- From two disjoint odd tracks joined by four cross edges, either `H` is a subdivision of `K₄` or
`H` has a `K₃,₃` subgraph. -/
@[expose] def TwoTracksYieldK33 (H : SimpleGraph W) : Prop :=
  H.IsBipartite → CyclicallyThreeConnected H →
  (∀ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe →
    DegenerateK4Appearance S.coe) →
  ∀ (P Q : List W) (_hP : 3 ≤ P.length) (_hQ : 3 ≤ Q.length),
    IsTrackList H P → IsTrackList H Q → (∀ x ∈ P, x ∉ Q) →
    Odd P.length → Odd Q.length →
    H.Adj P[0] Q[0] → H.Adj P[0] Q[Q.length - 1] →
    H.Adj P[P.length - 1] Q[0] → H.Adj P[P.length - 1] Q[Q.length - 1] →
    IsSubdivision (⊤ : SimpleGraph (Fin 4)) H ∨
      ∃ J : H.Subgraph, Nonempty (J.coe ≃g completeBipartiteGraph (Fin 3) (Fin 3))

/-- If `H` is bipartite, cyclically 3-connected and has a `K₃,₃` subgraph, then `H` is `K₃,₃`, or a
subdivision of `K₄`, or has a subgraph that is a nondegenerate subdivision of `K₄`. -/
@[expose] def K33SubgraphGivesOutcome (H : SimpleGraph W) : Prop :=
  H.IsBipartite → CyclicallyThreeConnected H →
  ∀ J : H.Subgraph, Nonempty (J.coe ≃g completeBipartiteGraph (Fin 3) (Fin 3)) →
    Nonempty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
    ∃ S : H.Subgraph,
      IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) S.coe

/-- If `H` is bipartite and cyclically 3-connected and the three steps hold, then `H` is `K₃,₃`, or
`H` is a subdivision of `K₄`, or some subgraph of `H` is a subdivision of `K₄` with a nondegenerate
line graph. -/
theorem k33_or_k4Subdivision_of_steps [Finite W] (H : SimpleGraph W)
    (hbip : H.IsBipartite) (hc3 : CyclicallyThreeConnected H)
    (hstart : HasK4SubdivisionSubgraph H)
    (hstep2 : TwoTracksYieldK33 H)
    (hstep3 : K33SubgraphGivesOutcome H) :
    Nonempty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
    IsSubdivision (⊤ : SimpleGraph (Fin 4)) H ∨
    (∃ S : H.Subgraph,
      IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) S.coe) := by
  classical
  have := Fintype.ofFinite W
  by_contra hcon
  have hnoK33 : ¬ Nonempty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :=
    fun h => hcon (Or.inl h)
  have hnosub : ¬ IsSubdivision (⊤ : SimpleGraph (Fin 4)) H :=
    fun h => hcon (Or.inr (Or.inl h))
  have hnoC : ¬ ∃ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) S.coe :=
    fun h => hcon (Or.inr (Or.inr h))
  -- The failure of the third disjunct means every `K₄`-subdivision subgraph of `H` is degenerate.
  have hdegall : ∀ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe →
      DegenerateK4Appearance S.coe := by
    intro S hS
    by_contra hnd
    exact hnoC ⟨S, hS, nondegenerateAppearance_K4_iff.mpr hnd⟩
  -- Extract two disjoint odd tracks joined by four cross edges from the degenerate subdivision.
  obtain ⟨S, hS⟩ := hstart
  obtain ⟨P, Q, hP, hQ, htP, htQ, hdisj, hoP, hoQ, e1, e2, e3, e4⟩ :=
    exists_two_tracks_of_degenerate_subgraph hbip S hS (hdegall S hS)
  rcases hstep2 hbip hc3 hdegall P Q hP hQ htP htQ hdisj hoP hoQ e1 e2 e3 e4 with
    hsubd | ⟨J, hJ⟩
  · exact hnosub hsubd
  · rcases hstep3 hbip hc3 J hJ with h1 | h2
    · exact hnoK33 h1
    · exact hnoC h2

end PaperLib.PerfectGraph
