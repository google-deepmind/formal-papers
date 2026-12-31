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
import Mathlib.Tactic.TypeStar

/-!
# Smaller Berge graphs are perfect

A minimum imperfect graph is a Berge graph that is not perfect, with as few vertices as possible.
This file unpacks the minimality in two forms. Every Berge graph on fewer vertices, on any finite
vertex type, is perfect. Every proper induced subgraph is perfect, since it is Berge and smaller.

## Main results

* `MinimumImperfect.isPerfect_of_berge_of_card_lt`: smaller Berge graphs
* `MinimumImperfect.isPerfect_induce_of_ne_univ`: proper induced subgraphs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If `G` is minimum imperfect, then every Berge graph on a finite vertex type with fewer vertices
than `G` is perfect. -/
theorem MinimumImperfect.isPerfect_of_berge_of_card_lt {V : Type*} {G : SimpleGraph V}
    (hG : MinimumImperfect G) {W : Type*} [Finite W] (K : SimpleGraph W)
    (hK : IsBerge K) (hcard : Nat.card W < Nat.card V) :
    K.IsPerfect := by
  by_contra hnp
  have := Fintype.ofFinite W
  have e := K.overFinIso Nat.card_eq_fintype_card.symm
  exact hcard.not_ge (hG.card_le (Nat.card W) _ ((PaperLib.SimpleGraph.Iso.isBerge_iff e).mp hK)
    fun h => hnp ((SimpleGraph.Iso.isPerfect_iff e).mpr h))

/-- If `G` is minimum imperfect, then every proper induced subgraph of `G` is perfect. -/
theorem MinimumImperfect.isPerfect_induce_of_ne_univ {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) {X : Set V} (hX : X ≠ Set.univ) :
    (G.induce X).IsPerfect :=
  hG.isPerfect_of_berge_of_card_lt _ (hG.isBerge.induce X)
    ((Nat.card_coe_set_eq X).trans_lt (Set.ncard_lt_card hX))

end PaperLib.PerfectGraph
