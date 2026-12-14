/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.Conclusion
import Mathlib.Tactic.TypeStar

/-!
# A single vertex and an optimal pseudowheel

A pseudowheel is optimal when no pseudowheel has fewer `Y`-complete path vertices, and no
pseudowheel with the same `X` and `P` has a larger `Y`. This file proves that a vertex off an
optimal pseudowheel that is not `Y`-complete has a covering subpath: a subpath of `P` that contains
all neighbours of `v` in `P`, has no `Y`-complete internal vertex, and, if `v` is `X`-complete,
either consists of `p₁` alone or contains `pₙ`.

## Main results

* `exists_covering_subpath_of_vertex`: the covering subpath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `v` be a vertex outside `X ∪ Y` and `P` that is not `Y`-complete. Then `v` has a covering
subpath: a subpath of `P` that contains all neighbours of `v` in `P`, has no `Y`-complete internal
vertex, and, if `v` is `X`-complete, either consists of `p₁` alone or contains `pₙ`. This is
statement 18.5 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_covering_subpath_of_vertex [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set
    V) (P : List V)
    (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (v : V) (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y) :
    ∃ q : List V, IsPathList G q ∧ q <:+: P ∧
      (∀ w ∈ P, G.Adj v w → w ∈ q) ∧
      (∀ w ∈ interior q, ¬ VertexComplete G w Y) ∧
      (VertexComplete G v X → ({w : V | w ∈ q} = {p₁} ∨ pₙ ∈ q)) :=
  vertexHasCoveringSubpath_of_optimalPseudowheel G hG X Y P p₁ pₙ v hopt hhead hlast
    hvXY hvP hvY

end PaperLib.PerfectGraph
