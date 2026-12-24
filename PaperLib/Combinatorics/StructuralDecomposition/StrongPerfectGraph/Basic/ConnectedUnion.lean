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

Two connected sets that meet, or have an edge between them, have a connected union. This file proves
this for any graph, so that the version for anticonnected sets is the same lemma in the complement.
It is used for components and anticomponents in the proof that a minimum imperfect graph has no
balanced skew partition.

## Main results

* `connectedSet_union`: the union of linked connected sets is connected
* `connectedSet_union_singleton`: adding a vertex with a neighbour in the set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `P` and `Q` are connected and either meet or have an edge between them, then `P ∪ Q` is
connected. -/
theorem connectedSet_union {P Q : Set V}
    (hP : ConnectedSet G P) (hQ : ConnectedSet G Q)
    (hlink : (P ∩ Q).Nonempty ∨ ∃ p ∈ P, ∃ q ∈ Q, G.Adj p q) :
    ConnectedSet G (P ∪ Q) := by
  -- Extract a bridge: `p ∈ P` and `q ∈ Q` that are already joined inside `P ∪ Q`.
  obtain ⟨p, hp, q, hq, hbridge⟩ :
      ∃ p, ∃ hp : p ∈ P, ∃ q, ∃ hq : q ∈ Q,
        (G.induce (P ∪ Q)).Reachable ⟨p, Or.inl hp⟩ ⟨q, Or.inr hq⟩ := by
    rcases hlink with ⟨w, hwP, hwQ⟩ | ⟨p, hp, q, hq, hadj⟩
    · exact ⟨w, hwP, w, hwQ, by
        have : (⟨w, Or.inl hwP⟩ : ↥(P ∪ Q)) = ⟨w, Or.inr hwQ⟩ := rfl
        rw [this]⟩
    · exact ⟨p, hp, q, hq, SimpleGraph.Adj.reachable hadj⟩
  -- Every vertex of `P ∪ Q` reaches the bridge endpoint `p`.
  have key : ∀ u : ↥(P ∪ Q), (G.induce (P ∪ Q)).Reachable u ⟨p, Or.inl hp⟩ := by
    rintro ⟨u, hu⟩
    rcases hu with huP | huQ
    · exact reachable_induce_mono Set.subset_union_left huP hp (hP ⟨u, huP⟩ ⟨p, hp⟩)
    · exact (reachable_induce_mono Set.subset_union_right huQ hq
        (hQ ⟨u, huQ⟩ ⟨q, hq⟩)).trans hbridge.symm
  intro u v
  exact (key u).trans (key v).symm

/-- The special case `Q = {v}` of `connectedSet_union`: a connected set `P`
together with one further vertex `v` having a neighbour in `P` is connected.  This
is the form most callers use. -/
theorem connectedSet_union_singleton {P : Set V} {v : V}
    (hP : ConnectedSet G P) (hv : ∃ p ∈ P, G.Adj v p) :
    ConnectedSet G (P ∪ {v}) := by
  obtain ⟨p, hp, hadj⟩ := hv
  refine connectedSet_union hP ?_ (Or.inr ⟨p, hp, v, rfl, hadj.symm⟩)
  -- a singleton is connected
  intro a b
  exact (Subtype.ext (a.property.trans b.property.symm) ▸ SimpleGraph.Reachable.refl a)

/-- If `Y` is anticonnected and `y` is not `Y`-complete, then `Y ∪ {y}` is anticonnected. Here `y`
may lie in `Y`. -/
theorem anticonnectedSet_union_singleton {Y : Set V} {y : V} (hY : AnticonnectedSet G Y)
    (hyc : ¬ VertexComplete G y Y) : AnticonnectedSet G (Y ∪ {y}) := by
  by_cases hyY : y ∈ Y
  · rwa [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hyY)]
  · obtain ⟨w, hwY, hnw⟩ : ∃ w ∈ Y, ¬ G.Adj y w := by
      by_contra! hcon
      exact hyc hcon
    exact connectedSet_union_singleton (G := Gᶜ) hY ⟨w, hwY, fun h => hyY (h ▸ hwY), hnw⟩

end PaperLib.PerfectGraph
