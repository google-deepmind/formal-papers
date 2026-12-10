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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.PenultimateVertex.AntipathNeighbour
import Mathlib.Tactic.TypeStar

/-!
# The vertex before the end of a path

Let `P` be a path, `X`, `Y` anticonnected with `X ∪ Y` anticonnected, `p₁` `X`-complete and `pₙ` the
only `Y`-complete vertex. Let `z` be complete to `X ∪ Y` with no neighbour on `P`. If `pₙ` is not
`X`-complete and `pₙ-x₁-⋯-x_k-y` is an antipath through `X` to `Y`, then `pₙ₋₁` is not adjacent to
`x₁`.

## Main results

* `not_adj_penultimate_of_antipath`: `pₙ₋₁` misses `x₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- Let `G` be in `F₇` and let `P` be a path of length more than one from `p₁` to `pₙ`, with `pₙ₋₁`
the vertex before `pₙ`. Let `X` and `Y` be sets off `P` with `Y` anticonnected, such that `p₁` is
`X`-complete and `pₙ` is the only `Y`-complete vertex of `P`. Let `z` be outside `X ∪ Y` and `P`,
complete to `X ∪ Y` and with no neighbour on `P`. If `pₙ-x₁-⋯-x_k-y` is an antipath with interior in
`X` and `y ∈ Y`, then `pₙ₋₁` is not adjacent to `x₁`. This is statement 17.4 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem not_adj_penultimate_of_antipath [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (p : List V) (p₁ pn1 pₙ : V) (hp : IsPathList G p) (hlen : 1 < pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hlast1 : p.dropLast.getLast? = some pn1)
    (X Y : Set V) (hXP : ∀ w ∈ p, w ∉ X) (hYP : ∀ w ∈ p, w ∉ Y)
    (hYa : AnticonnectedSet G Y)
    (hp₁X : VertexComplete G p₁ X)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    (z : V) (hz : z ∉ X ∪ Y) (hzP : z ∉ p)
    (hzXY : VertexComplete G z (X ∪ Y))
    (hznb : VertexAnticomplete G z {w : V | w ∈ p})
    (y x₁ : V) (hy : y ∈ Y) (q : List V) (hq : IsAntipathFrom G q pₙ y)
    (hqint : ∀ w ∈ interior q, w ∈ X)
    (hx₁ : (interior q).head? = some x₁) :
    ¬ G.Adj pn1 x₁ := by
  classical
  have := Fintype.ofFinite V
  exact not_adj_penultimate_first_interior G hG p p₁ pn1 pₙ hp hlen hhead hlast
    hlast1 X Y hXP hYP hYa hp₁X hYuniq z hz hzP hzXY hznb
    y x₁ hy q hq hqint hx₁

end PaperLib.PerfectGraph
