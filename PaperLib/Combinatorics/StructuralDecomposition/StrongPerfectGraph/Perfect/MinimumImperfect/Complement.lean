/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import PaperLib.Combinatorics.ErdosHajnal.Basic
import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.WeakPerfect
import Mathlib.Tactic.TypeStar

/-!
# The complement of a minimally imperfect graph

A graph is minimally imperfect if it is not perfect while all its proper induced subgraphs are
perfect. By Lovász's theorem that the complement of a perfect graph is perfect, the complement of a
minimally imperfect graph is again minimally imperfect. This file records that consequence.

## Main results

* `not_isPerfect_compl_and_induce_isPerfect`: the complement is minimally imperfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972) 253–267,
  doi:10.1016/0012-365X(72)90006-4
-/

public section

namespace PaperLib.PerfectGraph

/-- If a finite graph `K` is not perfect while all its proper induced subgraphs are perfect, then
the same holds for `Kᶜ`. -/
theorem not_isPerfect_compl_and_induce_isPerfect
    {W : Type*}
    (K : SimpleGraph W)
    (hKnonperfect : ¬ K.IsPerfect)
    (hKproper : ∀ X : Set W, X ≠ Set.univ → (K.induce X).IsPerfect) :
    ¬ (Kᶜ).IsPerfect ∧
      ∀ X : Set W, X ≠ Set.univ → ((Kᶜ).induce X).IsPerfect := by
  constructor
  · intro hKcperfect
    exact hKnonperfect (SimpleGraph.isPerfect_compl_iff_of_weakPerfect.mp hKcperfect)
  · intro X hX
    rw [← SimpleGraph.compl_induce]
    exact (hKproper X hX).compl_of_weakPerfect

end PaperLib.PerfectGraph
