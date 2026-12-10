/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.TypeStar

/-!
# Colouring with one more colour for a stable set

Let `S` be a stable set in the graph induced on `Y`, and suppose the rest of `Y` maps into a set `R`
preserving edges. Then a colouring of `R` with `m` colours gives a colouring of `Y` with `m + 1`
colours: `S` gets the new colour. This file proves this. It is used in the proof that a graph is
perfect when a stable set meets every maximum clique.

## Main results

* `colorable_add_one_of_indepSet`: the extended colouring

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `S` be a stable set of the graph induced on `Y`, and let `lift` send each vertex of `Y`
outside `S` to `R`, preserving edges. If the graph induced on `R` has a colouring with `m` colours,
then the graph induced on `Y` is `(m + 1)`-colourable. -/
theorem colorable_add_one_of_indepSet
    {W : Type*} (K : SimpleGraph W) (Y R : Set W) (S : Set Y) {m : Nat}
    (hS : (K.induce Y).IsIndepSet S) (cR : (K.induce R).Coloring (Fin m))
    (lift : ∀ y : Y, y ∉ S → R)
    (hliftAdj : ∀ {a b : Y} (ha : a ∉ S) (hb : b ∉ S),
      (K.induce Y).Adj a b → (K.induce R).Adj (lift a ha) (lift b hb)) :
    (K.induce Y).Colorable (m + 1) := by
  classical
  refine ⟨SimpleGraph.Coloring.mk
    (fun y : Y =>
      if hy : y ∈ S then Fin.last m
      else Fin.castSucc (cR (lift y hy))) ?_⟩
  intro a b hab
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · exact ((hS ha hb hab.ne) hab).elim
    · rw [dite_eq_left ha, dite_eq_right hb]
      exact (Fin.castSucc_ne_last _).symm
  · by_cases hb : b ∈ S
    · rw [dite_eq_right ha, dite_eq_left hb]
      exact Fin.castSucc_ne_last _
    · rw [dite_eq_right ha, dite_eq_right hb]
      intro heq
      apply cR.valid (hliftAdj ha hb hab)
      exact Fin.castSucc_injective _ heq

end PaperLib.PerfectGraph
