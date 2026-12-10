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
# A colour class meeting all maximum cliques

If a graph can be coloured with as many colours as the size of its largest clique, then every colour
class meets every maximum clique. This file proves that, for any given vertex, some independent set
through it meets every maximum clique. It is used for star cutsets.

## Main results

* `exists_indepSet_meets_maximum_cliques`: the independent set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If the chromatic number of a finite graph equals its clique number, then every vertex `x` lies
in an independent set that meets every maximum clique. The colour class of `x` in an optimal
colouring works. -/
theorem exists_indepSet_meets_maximum_cliques {W : Type*} [Finite W]
    (K : SimpleGraph W) (x : W)
    (hχ : K.chromaticNumber = (K.cliqueNum : ℕ∞)) :
    ∃ S : Set W, x ∈ S ∧ K.IsIndepSet S ∧
      ∀ Q : Finset W, K.IsClique (↑Q : Set W) → Q.card = K.cliqueNum →
        ∃ q : W, q ∈ Q ∧ q ∈ S := by
  have := Fintype.ofFinite W
  classical
  have hcolor : K.Colorable K.cliqueNum := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hχ]
  obtain ⟨C⟩ := hcolor
  refine ⟨C.colorClass (C x), ?_, C.isIndepSet_colorClass (C x), ?_⟩
  · simp [SimpleGraph.Coloring.colorClass]
  · intro Q hQ hcard
    have hsurj : Set.SurjOn (⇑C) (↑Q : Set W) Set.univ :=
      C.surjOn_of_card_le_isClique hQ (by
        simpa only [Fintype.card_fin] using Nat.le_of_eq hcard.symm)
    obtain ⟨q, hq, hqx⟩ := hsurj (Set.mem_univ (C x))
    exact ⟨q, hq, hqx⟩

end PaperLib.PerfectGraph
