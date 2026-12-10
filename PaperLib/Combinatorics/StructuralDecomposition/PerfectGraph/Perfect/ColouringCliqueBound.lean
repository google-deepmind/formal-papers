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
# A colouring and a clique of the same size

The chromatic number of a graph is at least its clique number. So a colouring with `k` colours
together with a clique of size `k` shows that both numbers equal `k`. This file proves this, which
is used to show that line graphs of bipartite graphs and double split graphs are perfect.

## Main results

* `chromaticNumber_eq_cliqueNum_of_colorable_of_clique`: the two numbers are equal

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If a finite graph is `k`-colourable and has a clique with `k` vertices, then its chromatic
number equals its clique number. -/
theorem chromaticNumber_eq_cliqueNum_of_colorable_of_clique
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

end PaperLib.PerfectGraph
