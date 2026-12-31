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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Skew partitions and homogeneous pairs of the complement

The complement of a graph with a skew partition `(A, B)` has the skew partition `(B, A)`, and one is
balanced exactly when the other is. A proper homogeneous pair of a graph is also one of its
complement. So a graph admits a balanced skew partition or a proper homogeneous pair exactly when
its complement does.

## Main results

* `balanced_compl`: balanced pairs of the complement
* `isSkewPartition_compl`: skew partitions of the complement
* `admitsBalancedSkewPartition_compl`: balanced skew partitions pass to the complement
* `admitsProperHomogeneousPair_compl`: proper homogeneous pairs pass to the complement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

/-- The pair `(B, A)` is balanced in `Gᶜ` if and only if `(A, B)` is balanced in `G`, since the two
conditions in the definition swap. -/
theorem balanced_compl : IsBalanced Gᶜ B A ↔ IsBalanced G A B := by
  have key : ∀ {H : SimpleGraph V} {A B : Set V}, IsBalanced H A B → IsBalanced Hᶜ B A := by
    refine fun {H A B} h => ⟨fun u v q hu hv hadj hq hint => ?_, fun u v q hu hv hadj hq hint =>
      h.1 u v q hu hv hadj.2 (isAntipathFrom_compl.mp hq) hint⟩
    rcases eq_or_ne u v with rfl | hne
    · exact hq.not_odd_pathLength_of_ends_eq
    · exact h.2 u v q hu hv (adj_of_not_compl_adj hne hadj) hq hint
  exact ⟨fun h => by simpa only [compl_compl] using key h, key⟩

/-- A skew partition of `Gᶜ` is a skew partition of `G` with the two sides swapped. -/
theorem isSkewPartition_compl : IsSkewPartition Gᶜ B A ↔ IsSkewPartition G A B := by
  refine ⟨fun ⟨hBA, hB, hA⟩ => ⟨hBA.symm, ?_, hB⟩, fun ⟨hAB, hA, hB⟩ => ⟨hAB.symm, hB, ?_⟩⟩ <;>
  simpa only [AnticonnectedSet, compl_compl] using hA

private theorem isBalancedSkewPartition_compl :
    IsBalancedSkewPartition Gᶜ B A ↔ IsBalancedSkewPartition G A B :=
  ⟨fun ⟨h, hb⟩ => ⟨isSkewPartition_compl.mp h, balanced_compl.mp hb⟩,
    fun ⟨h, hb⟩ => ⟨isSkewPartition_compl.mpr h, balanced_compl.mpr hb⟩⟩

/-- `Gᶜ` admits a balanced skew partition if and only if `G` does. -/
theorem admitsBalancedSkewPartition_compl :
    AdmitsBalancedSkewPartition Gᶜ ↔ AdmitsBalancedSkewPartition G :=
  exists_comm.trans (exists₂_congr fun _ _ => isBalancedSkewPartition_compl)

/-- `Gᶜ` admits a proper homogeneous pair if and only if `G` does. -/
theorem admitsProperHomogeneousPair_compl :
    AdmitsProperHomogeneousPair Gᶜ ↔ AdmitsProperHomogeneousPair G :=
  ⟨fun ⟨A, B, h⟩ => ⟨A, B, compl_compl G ▸ h.compl⟩, fun ⟨A, B, h⟩ => ⟨A, B, h.compl⟩⟩

end PaperLib.PerfectGraph
