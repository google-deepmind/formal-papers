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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.DoubleSplit.NoActivePair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.DoubleSplit.SafeActivePair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.DoubleSplit.UniversalVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.ColouringCliqueBound
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Double split graphs are perfect

This file shows that every finite double split graph is perfect. For each induced subgraph it finds
a colouring and a clique of the same size, in three cases according to the pairs `c j, d j` that
meet the subgraph. Double split graphs are one of the basic classes of the decomposition theorem.

## Main results

* `isPerfect_of_isDoubleSplitGraph`: double split graphs are perfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Every finite double split graph is perfect. -/
theorem isPerfect_of_isDoubleSplitGraph
    {W : Type*} [Finite W]
    (K : SimpleGraph W)
    (hK : IsDoubleSplitGraph K) :
    K.IsPerfect := by
  classical
  rcases hK with ⟨m, n, a, b, c, d, -, -, hbij, hab, hcd, hleft, hright, hcross⟩
  intro X _
  let : DecidablePred (fun j : Fin n => c j ∈ X ∨ d j ∈ X) := Classical.decPred _
  let J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => c j ∈ X ∨ d j ∈ X)
  have hmem_J : ∀ j : Fin n, j ∈ J ↔ c j ∈ X ∨ d j ∈ X := by
    intro j
    simp [J]
  by_cases hJ : J = ∅
  · obtain ⟨k, hcolor, hclique⟩ :=
      exists_coloring_and_clique_of_no_active_pair K m n a b c d hbij hab hleft X (by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨j, hj⟩
        have hjJ : j ∈ J := (hmem_J j).2 (by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj)
        rw [hJ] at hjJ
        simp at hjJ)
    exact chromaticNumber_eq_cliqueNum_of_colorable_of_clique (K.induce X) k hcolor hclique
  · have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
    by_cases hUniversal : ∃ z : W,
        z ∈ X ∧ (∃ i : Fin m, z = a i ∨ z = b i) ∧
          ∀ j : Fin n, j ∈ J →
            ∃ y : W, y ∈ X ∧ (y = c j ∨ y = d j) ∧ K.Adj z y
    · obtain ⟨hcolor, hclique⟩ :=
        coloring_and_clique_of_universal_vertex K m n a b c d hbij hcd hleft hright hcross X
          (by
            rcases hJne with ⟨j, hj⟩
            refine ⟨j, ?_⟩
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hmem_J j).1 hj)
          (by
            rcases hUniversal with ⟨z, hzX, hzleft, hzall⟩
            refine ⟨z, hzX, hzleft, ?_⟩
            intro j hj
            apply hzall j
            exact (hmem_J j).2 (by
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj))
      exact chromaticNumber_eq_cliqueNum_of_colorable_of_clique (K.induce X) _ hcolor hclique
    · obtain ⟨hcolor, hclique⟩ :=
        exists_coloring_and_clique_of_safe_pairs K m n a b c d hbij hcd hleft hright hcross X
          (by
            rcases hJne with ⟨j, hj⟩
            refine ⟨j, ?_⟩
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hmem_J j).1 hj)
          (by
            intro hsafe
            apply hUniversal
            rcases hsafe with ⟨z, hzX, hzleft, hzall⟩
            refine ⟨z, hzX, hzleft, ?_⟩
            intro j hj
            apply hzall j
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hmem_J j).1 hj)
      exact chromaticNumber_eq_cliqueNum_of_colorable_of_clique (K.induce X) _ hcolor hclique

end PaperLib.PerfectGraph
