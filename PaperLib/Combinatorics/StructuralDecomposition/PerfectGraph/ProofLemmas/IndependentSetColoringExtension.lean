/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas

/-- Extends a coloring across an independent set by reserving one fresh color. -/
theorem IndependentSetColoringExtension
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

end PaperLib.PerfectGraph.ProofLemmas
