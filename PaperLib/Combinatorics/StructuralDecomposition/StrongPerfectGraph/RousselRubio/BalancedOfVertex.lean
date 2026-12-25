/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import Mathlib.Tactic.TypeStar

/-!
# A vertex that makes a pair balanced

Let `A` and `B` be sets of vertices of a Berge graph. If some vertex is complete to `B` and
anticomplete to `A`, then `(A, B)` is balanced. An odd path that breaks the balance would close an
odd hole with this vertex, and an odd antipath would close an odd antihole.

## Main results

* `balanced_of_complete_anticomplete_vertex`: the pair is balanced

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge. If some vertex `v` is complete to `B` and anticomplete to `A`, then `(A, B)`
is balanced. This is statement 2.6 of Chudnovsky, Robertson, Seymour and Thomas (2006). There `A`
and `B` are disjoint and `v` lies outside both, but the proof does not need this. -/
theorem balanced_of_complete_anticomplete_vertex (G : SimpleGraph V) (hG : IsBerge G) (A B : Set V)
    (v : V)
    (hvB : VertexComplete G v B) (hvA : VertexAnticomplete G v A) :
    IsBalanced G A B := by
  constructor
  · -- no odd path between nonadjacent vertices of `B` with interior in `A`
    intro u v' p hu hv' hnadj hp hint hodd
    exact Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_common_neighbour hG hp hnadj
      (hvB u hu) (hvB v' hv') fun x hx => hvA x (hint x hx))
  · -- no odd antipath between adjacent vertices of `A` with interior in `B`
    intro u v' p hu hv' hadj hp hint hodd
    exact Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_witness hG hadj hvB (hvA u hu)
      (hvA v' hv') hp hint)

end PaperLib.PerfectGraph
