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
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic.TypeStar

/-!
# Overshadowed appearances

An appearance of `J` in `G` is given by a bipartite subdivision `H` of `J` and an isomorphism `φ`
from the line graph of `H` onto an induced subgraph of `G`. It is overshadowed if some branch of `H`
has odd length at least three and some vertex of `G` is adjacent to the images under `φ` of all but
at most one edge at each end of the branch. This file defines overshadowed appearances.

## Main definitions

* `IsOvershadowedAppearance`: overshadowed appearances

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The appearance given by `φ` is overshadowed: some branch of `H` with ends `b₁, b₂` has odd
length at least three, and some vertex `v` of `G` is adjacent to the images under `φ` of all but at
most one edge of `H` at `b₁`, and of all but at most one edge at `b₂`. -/
@[expose]
def IsOvershadowedAppearance {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) : Prop :=
  ∃ (B : List W) (b₁ b₂ : W),
    IsBranch H B ∧ IsTrackFrom H B b₁ b₂ ∧
    Odd (trackLength B) ∧ 3 ≤ trackLength B ∧
    ∃ v : V,
      (incidentEdges H b₁ \
          {e : Sym2 W | ∃ he : e ∈ H.edgeSet, G.Adj v (↑(φ ⟨e, he⟩) : V)}).Subsingleton ∧
      (incidentEdges H b₂ \
          {e : Sym2 W | ∃ he : e ∈ H.edgeSet, G.Adj v (↑(φ ⟨e, he⟩) : V)}).Subsingleton

/-- Encoding.  The track `P` is given by the list of its vertices in order; "a vertex of `P`" is
`x ∈ P`; an end of `P` is its first or its last vertex; and "adjacent **in `P`**" means
adjacent in the track — that is, `x` and that end are consecutive on `P`, i.e. `xu` is an edge
of the track (`trackEdges`).  Adjacency in the host graph `H` is *not* what is meant: a
track is a subgraph and not an induced subgraph, so `H` may have further edges between vertices
of `P`. -/
private def IsPenultimate {W : Type*} (P : List W) (x : W) : Prop :=
  x ∈ P ∧ ∃ u : W, (P.head? = some u ∨ P.getLast? = some u) ∧ s(x, u) ∈ trackEdges P

end PaperLib.PerfectGraph

