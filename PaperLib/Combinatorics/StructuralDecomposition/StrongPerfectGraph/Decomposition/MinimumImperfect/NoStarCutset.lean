/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AnticompleteSplit
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NotColourable
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.StarSeparation
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.TransversalColouring
import Mathlib.Tactic.TypeStar

/-!
# Minimum imperfect graphs have no star cutset

Chvátal showed that a minimum imperfect graph admits no star cutset. Suppose `(A, B)` is a star
cutset with centre `v` in `B`. Split `A` into two nonempty parts `X` and `Y` with no edges between
them. The subgraphs induced on `X ∪ B` and on `Y ∪ B` are smaller Berge graphs, so they are perfect.
This gives a stable set through `v` that meets every maximum clique. Removing it leaves a smaller
perfect graph, so the whole graph can be coloured with as many colours as its clique number. A
minimum imperfect graph has no such colouring.

## Main results

* `not_admitsStarCutset_of_minimumImperfect`: no star cutset

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* V. Chvátal, *Star-cutsets and perfect graphs*, J. Combin. Theory Ser. B 39 (1985) 189–199,
  doi:10.1016/0095-8956(85)90049-8
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A minimum imperfect graph admits no star cutset. This is a result of Chvátal. The cutset may be
a single vertex, so in particular the graph has no cut vertex. -/
theorem not_admitsStarCutset_of_minimumImperfect [Finite V]
    (G : SimpleGraph V) (hG : MinimumImperfect G) :
    ¬ AdmitsStarCutset G := by
  classical
  rintro ⟨A, B, hAB, hABdisj, hAconn, v, hvB, hvcomplete⟩
  obtain ⟨X, Y, hXne, hYne, hXYdisj, hXYA, hXYanti⟩ :=
    exists_anticomplete_split_of_not_connectedSet G A hAconn
  have hXB : X ∪ B ≠ Set.univ := by
    obtain ⟨y, hyY⟩ := hYne
    have hyX : y ∉ X := fun h => Set.disjoint_left.mp hXYdisj h hyY
    have hyA : y ∈ A := by rw [← hXYA]; exact Or.inr hyY
    have hyB : y ∉ B := fun h => Set.disjoint_left.mp hABdisj hyA h
    intro hEq
    have hmem : y ∈ X ∪ B := by rw [hEq]; trivial
    rcases (Set.mem_union y X B).mp hmem with h | h
    · exact hyX h
    · exact hyB h
  have hYB : Y ∪ B ≠ Set.univ := by
    obtain ⟨x, hxX⟩ := hXne
    have hxY : x ∉ Y := fun h => Set.disjoint_left.mp hXYdisj hxX h
    have hxA : x ∈ A := by rw [← hXYA]; exact Or.inl hxX
    have hxB : x ∉ B := fun h => Set.disjoint_left.mp hABdisj hxA h
    intro hEq
    have hmem : x ∈ Y ∪ B := by rw [hEq]; trivial
    rcases (Set.mem_union x Y B).mp hmem with h | h
    · exact hxY h
    · exact hxB h
  have hperfX :=
    isPerfect_induce_of_ne_univ
        hG hXB
  have hperfY :=
    isPerfect_induce_of_ne_univ
        hG hYB
  have hcover : (X ∪ Y) ∪ B = Set.univ := by rw [hXYA]; exact hAB
  obtain ⟨S, hvS, hSind, hShit⟩ :=
    exists_indepSet_meets_maxCliques_of_star_separation
      G X Y B v hvB hcover hXYdisj hXYanti hvcomplete hperfX hperfY
  have hScompl : (Sᶜ : Set V) ≠ Set.univ := by
    intro hEq
    have hmem : v ∈ (Sᶜ : Set V) := by rw [hEq]; trivial
    exact hmem hvS
  have hperfR :=
    isPerfect_induce_of_ne_univ
        hG hScompl
  have hcolor : G.Colorable G.cliqueNum :=
    colorable_cliqueNum_of_transversal
      G S hSind hperfR hShit
  exact not_colorable_cliqueNum hG hcolor

end PaperLib.PerfectGraph
