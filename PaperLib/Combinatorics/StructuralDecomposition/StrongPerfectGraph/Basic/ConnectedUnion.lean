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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import Mathlib.Tactic.TypeStar

/-!
# Joining two connected sets

Two connected sets that meet, or have an edge between them, have a connected union. In particular, a
vertex with a neighbour in a connected set can be added to the set. The same holds for anticonnected
sets in the complement.

## Main results

* `ConnectedSet.union`: the union of linked connected sets is connected
* `ConnectedSet.union_singleton`, `AnticonnectedSet.union_singleton`: adding a vertex to a connected
  or anticonnected set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `P` and `Q` are connected and either meet or have an edge between them, then `P ∪ Q` is
connected. -/
theorem ConnectedSet.union {P Q : Set V} (hP : ConnectedSet G P) (hQ : ConnectedSet G Q)
    (hlink : (P ∩ Q).Nonempty ∨ ∃ p ∈ P, ∃ q ∈ Q, G.Adj p q) :
    ConnectedSet G (P ∪ Q) := by
  rcases hlink with h | ⟨p, hp, q, hq, hadj⟩
  · exact (SimpleGraph.induce_union_connected hP hQ h).preconnected
  · exact (SimpleGraph.connected_induce_union hP hQ hp hq hadj).preconnected

/-- The union of two connected sets is connected if the second set is empty or an edge joins the two
sets. -/
theorem ConnectedSet.union_of_adj {P Q : Set V} (hP : ConnectedSet G P) (hQ : ConnectedSet G Q)
    (hlink : Q.Nonempty → ∃ p ∈ P, ∃ q ∈ Q, G.Adj p q) : ConnectedSet G (P ∪ Q) := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simpa using hP
  · exact hP.union hQ (Or.inr (hlink hne))

/-- A connected set `P` together with one further vertex `v` that has a neighbour in `P` is
connected. -/
theorem ConnectedSet.union_singleton {P : Set V} {v : V}
    (hP : ConnectedSet G P) (hv : ∃ p ∈ P, G.Adj v p) :
    ConnectedSet G (P ∪ {v}) :=
  have ⟨p, hp, hadj⟩ := hv
  hP.union (connectedSet_singleton G v) (Or.inr ⟨p, hp, v, rfl, hadj.symm⟩)

/-- If `Y` is anticonnected and `y` is not `Y`-complete, then `Y ∪ {y}` is anticonnected. Here `y`
may lie in `Y`. -/
theorem AnticonnectedSet.union_singleton {Y : Set V} {y : V} (hY : AnticonnectedSet G Y)
    (hyc : ¬ VertexComplete G y Y) : AnticonnectedSet G (Y ∪ {y}) := by
  by_cases hyY : y ∈ Y
  · rwa [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hyY)]
  · obtain ⟨w, hwY, hnw⟩ := not_vertexComplete_iff.mp hyc
    exact ConnectedSet.union_singleton (G := Gᶜ) hY ⟨w, hwY, fun h => hyY (h ▸ hwY), hnw⟩

end PaperLib.PerfectGraph
