/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import Mathlib.Tactic.TypeStar

/-!
# A union of anticomplete sets is anticonnected

This file shows that the union of two nonempty sets with no edges between them is anticonnected. In
the complement the two sets are complete to each other, so any two vertices are joined by a path of
length at most two.

## Main results

* `anticonnectedSet_union_of_anticomplete`: a union of anticonnected sets joined by a nonedge is
  anticonnected

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The union of two nonempty anticomplete sets is anticonnected. -/
theorem anticonnectedSet_union_of_anticomplete {V : Type*} (G : SimpleGraph V) (P Q : Set V)
    (hPQ : G.IsAntiCompleteBetween P Q) (hPne : P.Nonempty) (hQne : Q.Nonempty) :
    AnticonnectedSet G (P ∪ Q) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hPne
  obtain ⟨q₀, hq₀⟩ := hQne
  have hq₀mem : q₀ ∈ P ∪ Q := Or.inr hq₀
  have hp₀mem : p₀ ∈ P ∪ Q := Or.inl hp₀
  -- an element of `P` is joined to `q₀` in `Ḡ|(P ∪ Q)`
  have hPreach : ∀ a : ↥(P ∪ Q), (a : V) ∈ P →
      (Gᶜ.induce (P ∪ Q)).Reachable a ⟨q₀, hq₀mem⟩ := by
    intro a ha
    by_cases hEq : (a : V) = q₀
    · exact (Subtype.ext hEq : a = ⟨q₀, hq₀mem⟩) ▸ SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable (by
        refine ⟨hEq, ?_⟩
        exact hPQ ha hq₀)
  -- an element of `Q` is joined to `p₀`, hence to `q₀`
  have hQreach : ∀ a : ↥(P ∪ Q), (a : V) ∈ Q →
      (Gᶜ.induce (P ∪ Q)).Reachable a ⟨q₀, hq₀mem⟩ := by
    intro a ha
    have h1 : (Gᶜ.induce (P ∪ Q)).Reachable a ⟨p₀, hp₀mem⟩ := by
      by_cases hEq : (a : V) = p₀
      · exact (Subtype.ext hEq : a = ⟨p₀, hp₀mem⟩) ▸ SimpleGraph.Reachable.refl a
      · exact SimpleGraph.Adj.reachable (by
          refine ⟨hEq, ?_⟩
          intro hadj
          exact hPQ hp₀ ha hadj.symm)
    exact h1.trans (hPreach ⟨p₀, hp₀mem⟩ hp₀)
  intro a b
  have ha := a.property
  have hb := b.property
  have hareach : (Gᶜ.induce (P ∪ Q)).Reachable a ⟨q₀, hq₀mem⟩ := by
    rcases ha with h | h
    · exact hPreach a h
    · exact hQreach a h
  have hbreach : (Gᶜ.induce (P ∪ Q)).Reachable b ⟨q₀, hq₀mem⟩ := by
    rcases hb with h | h
    · exact hPreach b h
    · exact hQreach b h
  exact hareach.trans hbreach.symm

end PaperLib.PerfectGraph
