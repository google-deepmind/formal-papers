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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.AntitwinClique
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.AntitwinFiveHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.AntitwinStableSet
import Mathlib.Tactic.TypeStar

/-!
# No antitwins in a minimal imperfect graph

Two distinct vertices are antitwins if every other vertex is adjacent to exactly one of them. This
file shows that a graph that is not perfect, while all its proper induced subgraphs are perfect, has
no antitwins.

## Main results

* `not_exists_antitwins`: no antitwins

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `K` is not perfect but every proper induced subgraph of `K` is perfect, then there are no
distinct `u, v` such that every other vertex is adjacent to exactly one of them. -/
theorem not_exists_antitwins
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (hKnonperfect : ¬ K.IsPerfect)
    (hKproper : ∀ X : Set W, X ≠ Set.univ → (K.induce X).IsPerfect) :
    ¬ ∃ u v : W, u ≠ v ∧
      ∀ z : W, z ≠ u → z ≠ v → Xor (K.Adj z u) (K.Adj z v) := by
  classical
  have := Fintype.ofFinite W
  rintro ⟨u, v, huv, hanti⟩
  obtain ⟨D, hDsub, hDnonempty, hDclique, hDmax⟩ :=
    exists_maximal_clique_of_antitwins K hKnonperfect hKproper u v huv
  obtain ⟨R, hRsub, hRnonempty, hRstable, hRmax⟩ :=
    exists_dominating_stable_set_of_antitwins K hKnonperfect hKproper u v huv hanti
  obtain ⟨S, hSproper, hSnonperfect⟩ :=
    exists_imperfect_proper_subgraph_of_antitwins K u v huv hanti D R
      hDsub hDnonempty hDclique hDmax hRsub hRstable hRmax
  exact hSnonperfect (hKproper S hSproper)

end PaperLib.PerfectGraph
