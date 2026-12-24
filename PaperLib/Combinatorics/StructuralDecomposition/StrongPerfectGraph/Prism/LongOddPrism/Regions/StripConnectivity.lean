/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Connectivity facts for strips

This file proves three routine facts used in the region analysis: `B ∪ C` is connected, every vertex
of `A` has a neighbour in `B ∪ C`, and no vertex outside a component has a neighbour in it.

## Main results

* `exists_far_neighbour_of_mem_left`: every vertex of `A` sees `B ∪ C`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- In a step-connected strip, every vertex of `A` has a neighbour in `B ∪ C`. The rung through it
reaches `B` with interior in `C`. -/
theorem exists_far_neighbour_of_mem_left {A C B : Set V} (h : StepConnected G A C B) :
    ∀ a ∈ A, ∃ x ∈ B ∪ C, G.Adj a x := by
  obtain ⟨⟨hAB, _, _⟩, -, hrung, -, -⟩ := h
  intro a ha
  obtain ⟨a', P, b', hr, hmem⟩ := hrung a (Or.inl (Or.inl ha))
  have haa : a = a' := hr.eq_left a hmem ha
  subst haa
  obtain ⟨hsub, -, hbtail, hsplit⟩ := rung_tail hAB hr
  have hP := hr.isPathFrom
  have hlen : 2 ≤ P.length := by
    have hpos : 0 < P.tail.length := List.length_pos_of_mem hbtail
    rw [List.length_tail] at hpos
    omega
  have hadj : G.Adj (P[0]'(by omega)) (P[1]'(by omega)) :=
    path_adj_succ hP.1 (i := 0) (by omega)
  have h0 : P[0]'(by omega) = a := getElem_zero_of_head? hP.2.1 (by omega)
  refine ⟨P[1]'(by omega), hsub _ ?_, by rw [← h0]; exact hadj⟩
  refine hsplit _ (List.getElem_mem (by omega)) ?_
  intro hcon
  have := path_ne_of_ne_index hP.1 (i := 1) (j := 0) (by omega) (by omega) (by omega)
  exact this (by rw [hcon, h0])

/-- No vertex of `S` outside a component `F` of `S` has a neighbour in `F`. -/
theorem component_no_outside_neighbour {S F : Set V}
    (hF : IsComponent G S F) {v : V} (hvS : v ∈ S) (hvF : v ∉ F) :
    ∀ f ∈ F, ¬ G.Adj v f := by
  intro f hf hadj
  have hconn : ConnectedSet G (F ∪ {v}) :=
    connectedSet_union_singleton hF.2.1 ⟨f, hf, hadj⟩
  have := hF.2.2 (F ∪ {v}) Set.subset_union_left
    (Set.union_subset hF.1 (Set.singleton_subset_iff.mpr hvS)) hconn
  exact hvF (this ▸ (Or.inr rfl : v ∈ F ∪ {v}))

end PaperLib.PerfectGraph
