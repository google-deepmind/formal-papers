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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.NoOptimalCounterexample
import Mathlib.Tactic.TypeStar

/-!
# An odd number of complete edges

This is another extension of the Roussel–Rubio lemma, for graphs in the class `F₇`. Let `P` be an
odd path, `X`, `Y` anticonnected with `X ∪ Y` anticonnected, `p₁` `X`-complete and `pₙ` the only
`Y`-complete vertex of `P`. If some `z` is complete to `X ∪ Y` and has no neighbour on `P`, then an
odd number of edges of `P` are `X`-complete.

## Main results

* `odd_card_completeEdges`: the number of complete edges is odd

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.5)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- Let `G` be in `F₇` and let `P` be a path of odd length more than one from `p₁` to `pₙ`. Let `X`
and `Y` be anticonnected sets off `P` with `X ∪ Y` anticonnected, such that `p₁` is `X`-complete and
`pₙ` is the only `Y`-complete vertex of `P`. Let `z` be outside `X ∪ Y` and `P`, complete to `X ∪ Y`
and with no neighbour on `P`. Then the number of `X`-complete edges of `P` is odd. This is statement
17.5 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem odd_card_completeEdges [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hodd : Odd (pathLength p)) (hlen : 1 < pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (X Y : Set V) (hXP : ∀ w ∈ p, w ∉ X) (hYP : ∀ w ∈ p, w ∉ Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hXYa : AnticonnectedSet G (X ∪ Y))
    (hp₁X : VertexComplete G p₁ X)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    (z : V) (hz : z ∉ X ∪ Y) (hzP : z ∉ p)
    (hzXY : VertexComplete G z (X ∪ Y))
    (hznb : VertexAnticomplete G z {w : V | w ∈ p}) :
    Odd {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G X u v}.ncard := by
  classical
  by_contra hnotOdd
  have heven : Even {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p,
      e = s(u, v) ∧ EdgeComplete G X u v}.ncard :=
    Nat.not_odd_iff_even.mp hnotOdd
  let c₀ : EvenEdgeCounterexample G z :=
    { X := X
      Y := Y
      core :=
        { p := p
          p₁ := p₁
          pₙ := pₙ
          isPathFrom := ⟨hp, hhead, hlast⟩
          odd_pathLength := hodd
          one_lt_pathLength := hlen
          notMem_X := hXP
          notMem_Y := hYP
          vertexComplete_p₁ := hp₁X
          vertexComplete_Y_iff := hYuniq
          z_notMem := hzP
          vertexAnticomplete_z := hznb
          even_ncard := heven }
      anticonnectedSet_X := hXa
      anticonnectedSet_Y := hYa
      anticonnectedSet_union := hXYa
      z_notMem_union := hz
      vertexComplete_z := hzXY }
  obtain ⟨c, hopt⟩ :=
    exists_isOptimalCounterexample c₀
  exact optimal_counterexample_absurd
    G hG z c hopt

end PaperLib.PerfectGraph
