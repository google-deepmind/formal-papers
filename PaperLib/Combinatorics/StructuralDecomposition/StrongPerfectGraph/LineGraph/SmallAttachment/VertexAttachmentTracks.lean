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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# No even track between the neighbours of one vertex

Let `y` be a vertex of a Berge graph outside the appearance `L(H)`. This file shows that no even
track of `H` of length at least four has exactly its two end edges sent to neighbours of `y`. Such a
track would give an odd hole through `y`.

## Main results

* `noEvenTrackBetweenEdges_of_vertex`: there is no even track between the edges sent to neighbours
  of `y`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V W : Type*}

/-- Let `φ` be an isomorphism from `L(H)` to an induced subgraph of a Berge graph `G`, and let `y`
be a vertex of `G`. Then the edges of `H` that are sent to neighbours of `y` have no even track
between them, as in `NoEvenTrackBetweenEdges`. -/
theorem noEvenTrackBetweenEdges_of_vertex {G : SimpleGraph V} (hG : IsBerge G) {H : SimpleGraph W}
    {K : Set V} (φ : H.lineGraph ≃g G.induce K) {y : V} :
    NoEvenTrackBetweenEdges H (edgePreimage φ (G.neighborSet y)) := by
  rintro q hq2 hqt hqeven hq4 ⟨hf, hfirst⟩ ⟨hl, hlast⟩
  by_contra! hother
  have hlen := trackRung_pathLength φ q hqt
  have hpf := trackRung_isPathFrom_ends φ (hqt.isTrackFrom (by omega)) hq2
  have hint : ∀ z ∈ interior (trackRung φ q hqt), ¬ G.Adj y z := by
    intro z hz hadj
    obtain ⟨hzR, hzf, hzl⟩ := hpf.mem_interior_iff.mp hz
    obtain ⟨e, he, heq, rfl⟩ := (mem_trackRung_iff φ hqt).mp hzR
    exact hzl (apply_eq_of_edge_eq φ he _ (hother e heq ⟨he, hadj⟩
      fun h => hzf (apply_eq_of_edge_eq φ he _ h)))
  have hq : pathLength q = q.length - 1 := rfl
  obtain ⟨m, hm⟩ := hqeven
  obtain ⟨k, hk⟩ := even_pathLength_of_common_neighbour hG hpf
    (hpf.not_adj_of_two_le_pathLength (by omega)) hfirst hlast hint
  omega

end PaperLib.PerfectGraph
