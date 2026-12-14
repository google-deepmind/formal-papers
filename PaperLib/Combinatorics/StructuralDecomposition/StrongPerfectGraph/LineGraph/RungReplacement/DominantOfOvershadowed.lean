/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import Mathlib.Tactic.TypeStar

/-!
# The overshadowing vertex is dominant

This file moves the overshadowing condition from edges of `H` to vertices of `G`. A vertex that
misses at most one edge at `c` misses at most one vertex of the clique at `c`.

## Main results

* `nset_nonneighbours_subsingleton`: an overshadowing vertex misses at most one vertex of a clique

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `v` is nonadjacent to the images of at most one edge at `c`, then `v` is nonadjacent to at
most one vertex of the clique at `c`. -/
theorem nset_nonneighbours_subsingleton {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (K : Set V) (φ : H.lineGraph ≃g G.induce K) (c : W) (v : V)
    (h : (incidentEdges H c \
      {e : Sym2 W | ∃ he : e ∈ H.edgeSet, G.Adj v (↑(φ ⟨e, he⟩) : V)}).Subsingleton) :
    (vertexStar G H K φ c \ G.neighborSet v).Subsingleton := by
  rintro x ⟨⟨e, he, hec, rfl⟩, hxn⟩ y ⟨⟨f, hf, hfc, rfl⟩, hyn⟩
  have hekey : e ∈ incidentEdges H c \
      {e : Sym2 W | ∃ he : e ∈ H.edgeSet, G.Adj v (↑(φ ⟨e, he⟩) : V)} := by
    refine ⟨hec, ?_⟩
    rintro ⟨he', hadj⟩
    exact hxn hadj
  have hfkey : f ∈ incidentEdges H c \
      {e : Sym2 W | ∃ he : e ∈ H.edgeSet, G.Adj v (↑(φ ⟨e, he⟩) : V)} := by
    refine ⟨hfc, ?_⟩
    rintro ⟨hf', hadj⟩
    exact hyn hadj
  have : e = f := h hekey hfkey
  subst this
  rfl

end PaperLib.PerfectGraph
