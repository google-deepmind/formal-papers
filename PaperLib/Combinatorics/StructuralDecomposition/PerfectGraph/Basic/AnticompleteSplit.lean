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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Splitting a set that is not connected

A set of vertices that is not connected splits into two nonempty parts with no edges between them.
This file proves this from the facts about components.

## Main results

* `exists_anticomplete_split_of_not_connectedSet`: the split

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A finite set of vertices that is not connected is the union of two disjoint nonempty sets that
are anticomplete to each other. -/
theorem exists_anticomplete_split_of_not_connectedSet
    {V : Type*} [Finite V]
    (K : SimpleGraph V) (A : Set V)
    (hA : ¬ ConnectedSet K A) :
    ∃ X Y : Set V,
      X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ X ∪ Y = A ∧
        K.IsAntiCompleteBetween X Y := by
  have := Fintype.ofFinite V
  classical
  have hAne : A.Nonempty := by
    by_contra hAempty
    rw [Set.not_nonempty_iff_eq_empty] at hAempty
    subst A
    apply hA
    intro x y
    exact (Set.notMem_empty x.1 x.2).elim
  obtain ⟨P, Q, hP, hQ, hPQ⟩ :=
    exists_two_isComponent K hA
  have hPne : P.Nonempty :=
    nonempty_of_isComponent K hAne hP
  have hQne : Q.Nonempty :=
    nonempty_of_isComponent K hAne hQ
  have hPQdisj : Disjoint P Q :=
    disjoint_of_isComponent K hP hQ hPQ
  refine ⟨P, A \ P, hPne, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hqQ⟩ := hQne
    refine ⟨q, hQ.1 hqQ, ?_⟩
    intro hqP
    exact (Set.disjoint_left.mp hPQdisj hqP hqQ).elim
  · rw [Set.disjoint_left]
    intro z hzP hzY
    exact hzY.2 hzP
  · ext z
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (hzP | ⟨hzA, _⟩)
      · exact hP.1 hzP
      · exact hzA
    · intro hzA
      by_cases hzP : z ∈ P
      · exact Or.inl hzP
      · exact Or.inr ⟨hzA, hzP⟩
  · intro x hx y hy hxy
    obtain ⟨hyA, hyP⟩ := hy
    obtain ⟨C, hC, hyC⟩ :=
      exists_isComponent_mem K A hyA
    have hPC : P ≠ C := by
      intro hPC
      apply hyP
      rw [hPC]
      exact hyC
    exact anticomplete_of_isComponent K hP hC hPC hx hyC hxy

end PaperLib.PerfectGraph
