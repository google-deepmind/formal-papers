/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas

/-- A `k`-coloring together with a clique of cardinality `k` pins down the
chromatic and clique numbers of a finite simple graph. -/
theorem ColoringCliqueSandwich
    {W : Type*} [Finite W]
    (K : SimpleGraph W) (k : ℕ)
    (hcolor : K.Colorable k)
    (hclique : ∃ Q : Finset W,
      K.IsClique (↑Q : Set W) ∧ Q.card = k) :
    K.chromaticNumber = (K.cliqueNum : ℕ∞) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨Q, hQclique, hQcard⟩ := hclique
  apply le_antisymm
  · calc
      K.chromaticNumber ≤ (k : ℕ∞) :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcolor
      _ = (Q.card : ℕ∞) := by exact_mod_cast hQcard.symm
      _ ≤ (K.cliqueNum : ℕ∞) := by exact_mod_cast hQclique.card_le_cliqueNum
  · exact K.cliqueNum_le_chromaticNumber

end PaperLib.PerfectGraph.ProofLemmas
