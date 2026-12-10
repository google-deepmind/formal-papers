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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.EdgeParity.Combined
import Mathlib.Tactic.TypeStar

/-!
# Parity of complete edges for two complete sets

This is an extension of the parity of complete edges. Let `P` be a path off `X ∪ Y` with at least
five vertices whose only `X`-complete vertices are its ends. Then `P` is even. Each maximal subpath
with no `Y`-complete internal vertex has the parity of its number of ends that are ends of `P` and
not `Y`-complete. The number of `Y`-complete edges has the parity of the number of `Y`-complete ends
of `P`.

## Main results

* `completeEdge_parity_of_only_ends_complete`: the three conclusions

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₇`, and let `X` and `Y` be disjoint anticonnected sets complete to each
other. Let `P = p₁-⋯-pₙ` be a path off `X ∪ Y` with `n ≥ 5` whose only `X`-complete vertices are
`p₁` and `pₙ`. Then `P` has even length. Suppose also that at least two vertices of `P` are
`Y`-complete. Then every maximal subpath of `P` of length at least two with no `Y`-complete internal
vertex has length of the same parity as the number of its ends that lie in `{p₁, pₙ}` and are not
`Y`-complete. Also the number of `Y`-complete edges of `P` has the same parity as the number of
`Y`-complete vertices in `{p₁, pₙ}`. This is statement 18.3 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem completeEdge_parity_of_only_ends_complete [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (X Y : Set V) (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hpXY : ∀ w ∈ p, w ∉ X ∪ Y) (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ))) :
    Even (pathLength p) ∧
    (2 ≤ {w : V | w ∈ p ∧ VertexComplete G w Y}.ncard →
      ((∀ (q : List V) (a b : V), q <:+: p → IsPathFrom G q a b →
          (∀ w ∈ interior q, ¬ VertexComplete G w Y) →
          (∀ r : List V, r <:+: p →
            (∀ w ∈ interior r, ¬ VertexComplete G w Y) → q <:+: r → r = q) →
          2 ≤ pathLength q →
          pathLength q % 2 =
            {w : V | (w = a ∨ w = b) ∧ (w = p₁ ∨ w = pₙ) ∧
              ¬ VertexComplete G w Y}.ncard % 2) ∧
        {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard % 2 =
          {w : V | (w = p₁ ∨ w = pₙ) ∧ VertexComplete G w Y}.ncard % 2)) := by
  classical
  have := Fintype.ofFinite V
  exact even_pathLength_and_completeEdge_parity G hG X Y hXY hXa hYa
    hcompl p p₁ pₙ hp hpXY hn hhead hlast hXuniq

end PaperLib.PerfectGraph
