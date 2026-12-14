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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import Mathlib.Tactic.TypeStar

/-!
# Smaller Berge graphs are perfect

A minimum imperfect graph is a Berge graph that is not perfect, with as few vertices as possible.
This file unpacks the minimality in two forms. Every Berge graph on fewer vertices, on any finite
vertex type, is perfect. Every proper induced subgraph is perfect, since it is Berge and smaller.

## Main results

* `isPerfect_of_berge_of_card_lt`: smaller Berge graphs
* `isPerfect_induce_of_ne_univ`: proper induced subgraphs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If `G` is minimum imperfect, then every Berge graph on a finite vertex type with fewer vertices
than `G` is perfect. -/
theorem isPerfect_of_berge_of_card_lt {V : Type*} {G : SimpleGraph V}
    (hG : MinimumImperfect G) {W : Type*} [Finite W] (K : SimpleGraph W)
    (hK : IsBerge K) (hcard : Nat.card W < Nat.card V) :
    K.IsPerfect := by
  by_contra hnp
  obtain ⟨H, ⟨e⟩⟩ := exists_iso_fin K
  have hH := hG.2.2 (Nat.card W) H ((PaperLib.SimpleGraph.Iso.isBerge_iff e).mp hK)
    (fun h => hnp ((SimpleGraph.Iso.isPerfect_iff e).mpr h))
  omega

/-- If `G` is minimum imperfect, then every proper induced subgraph of `G` is perfect. -/
theorem isPerfect_induce_of_ne_univ {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) {X : Set V} (hX : X ≠ Set.univ) :
    (G.induce X).IsPerfect := by
  -- `G` is Berge, hence so is every induced subgraph
  have hBG : IsBerge G :=
    minimumImperfect_berge hG
  have hBX : IsBerge (G.induce X) := hBG.induce X
  -- `X` is a proper subset, so `|X| < |V|`
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ X := by
    by_contra h
    push Not at h
    exact hX (Set.eq_univ_of_forall h)
  have hcard : Nat.card ↥X < Nat.card V := Finite.card_subtype_lt (p := (· ∈ X)) hv
  exact isPerfect_of_berge_of_card_lt hG _ hBX hcard

end PaperLib.PerfectGraph
