/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OneSidedStrip.ComponentSplit
import Mathlib.Tactic.TypeStar

/-!
# A connected set with one removable end

A version of the two-sided result that is less symmetric but more useful. If only `F \ {a}` is known
to be connected, then some vertex of `Y` has no neighbour in `F \ {a}`.

## Main results

* `exists_anticomplete_of_strip`: some vertex of `Y` misses `F \ {a}`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- Let `G` be in `F₇`. Let `F` and `Y` be disjoint, with `F` connected and `Y` anticonnected. Let
`a-a₀-b₀-b` be a path with `a, b ∈ F` and `a₀, b₀` outside `F ∪ Y`, such that `a₀, b₀` are
`Y`-complete, `a, b` are not, and the only neighbours of `a₀` and `b₀` in `F` are `a` and `b`. If `F
\ {a}` is connected, then some vertex of `Y` has no neighbour in `F \ {a}`. This is statement 17.3
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_anticomplete_of_strip [Finite V] (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y) (hF : ConnectedSet G F) (hY : AnticonnectedSet G Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (haY : ¬ VertexComplete G a Y) (hbY : ¬ VertexComplete G b Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a}) (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hFa : ConnectedSet G (F \ {a})) :
    ∃ y ∈ Y, VertexAnticomplete G y (F \ {a}) := by
  classical
  have := Fintype.ofFinite V
  exact exists_vertex_anticomplete_deleted G hG F Y hFY hF hY a₀ b₀ a b
    ha₀ hb₀ ha hb hpath ha₀Y hb₀Y haY hbY ha₀F hb₀F hFa

end PaperLib.PerfectGraph
