/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AnticompleteComponents
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.BalancedNoPairs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.PathPairs.ThreeOutcomes
import Mathlib.Tactic.TypeStar

/-!
# A partition into four sets

Let the vertices be split into nonempty sets `X, Y, L, R`, with no edges between `L` and `R` and `X`
complete to `Y`. If some vertex of `X ∪ Y` misses `L` or `R`, or some vertex of `L ∪ R` is complete
to `X` or `Y`, or `(L, Y)` is balanced, then the graph admits a balanced skew partition.

## Main results

* `balancedSkewPartition_of_four_sets`: a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `G` be Berge, and let `X, Y, L, R` be nonempty pairwise disjoint sets covering the vertices,
with no edges between `L` and `R` and with `X` complete to `Y`. Suppose some vertex of `X ∪ Y` is
anticomplete to `L` or to `R`, or some vertex of `L ∪ R` is complete to `X` or to `Y`, or `(L, Y)`
is balanced. Then `G` admits a balanced skew partition. This is statement 4.5 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_four_sets [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (X Y L R : Set V)
    (hcover : X ∪ Y ∪ L ∪ R = Set.univ)
    (hXY : Disjoint X Y) (hXL : Disjoint X L) (hXR : Disjoint X R)
    (hYL : Disjoint Y L) (hYR : Disjoint Y R) (hLR : Disjoint L R)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hLne : L.Nonempty) (hRne : R.Nonempty)
    (hnoedge : G.IsAntiCompleteBetween L R) (hcomplete : G.IsCompleteBetween X Y)
    (h : (∃ v ∈ X ∪ Y, VertexAnticomplete G v L ∨ VertexAnticomplete G v R) ∨
         (∃ v ∈ L ∪ R, VertexComplete G v X ∨ VertexComplete G v Y) ∨
         Balanced G L Y) :
    AdmitsBalancedSkewPartition G := by
  classical
  have hantiCompl : Gᶜ.IsAntiCompleteBetween X Y := by
    intro x hx y hy hxy
    exact hxy.2 (hcomplete hx hy)
  obtain ⟨hAnconn, A_L, A_R, hALcomp, hALsub, hARcomp, hARsub⟩ :=
    not_connectedSet_union_and_components_of_anticomplete
      G L R hLR hLne hRne hnoedge
  obtain ⟨hBnconn, B_X, B_Y, hBXcomp, hBXsub, hBYcomp, hBYsub⟩ :=
    not_connectedSet_union_and_components_of_anticomplete
      Gᶜ X Y hXY hXne hYne hantiCompl
  have hcoverAB : (L ∪ R) ∪ (X ∪ Y) = Set.univ := by
    simpa only [Set.union_assoc, Set.union_left_comm, Set.union_comm] using hcover
  have hdisjAB : Disjoint (L ∪ R) (X ∪ Y) := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    rcases hzA with hzL | hzR <;> rcases hzB with hzX | hzY
    · exact Set.disjoint_left.1 hXL hzX hzL
    · exact Set.disjoint_left.1 hYL hzY hzL
    · exact Set.disjoint_left.1 hXR hzX hzR
    · exact Set.disjoint_left.1 hYR hzY hzR
  have hAB : IsSkewPartition G (L ∪ R) (X ∪ Y) := by
    refine ⟨hcoverAB, hdisjAB, hAnconn, ?_⟩
    simpa only [AnticonnectedSet] using hBnconn
  by_cases hloose : IsLooseSkewPartition G (L ∪ R) (X ∪ Y)
  · exact balancedSkewPartition_of_loose G hG ⟨L ∪ R, X ∪ Y, hloose⟩
  · have hLY : Balanced G L Y := by
      rcases h with hfirst | hsecond | hbalanced
      · rcases hfirst with ⟨v, hvB, hvL | hvR⟩
        · exact (hloose ⟨hAB, Or.inl ⟨v, hvB, A_L, hALcomp,
            fun a ha => hvL a (hALsub ha)⟩⟩).elim
        · exact (hloose ⟨hAB, Or.inl ⟨v, hvB, A_R, hARcomp,
            fun a ha => hvR a (hARsub ha)⟩⟩).elim
      · rcases hsecond with ⟨v, hvA, hvX | hvY⟩
        · exact (hloose ⟨hAB, Or.inr ⟨v, hvA, B_X, hBXcomp,
            fun b hb => hvX b (hBXsub hb)⟩⟩).elim
        · exact (hloose ⟨hAB, Or.inr ⟨v, hvA, B_Y, hBYcomp,
            fun b hb => hvY b (hBYsub hb)⟩⟩).elim
      · exact hbalanced
    have hexclude :=
      not_isPathPair_and_not_isAntipathPair_of_balanced
        G (L ∪ R) (X ∪ Y) L Y A_L B_Y hLY hALsub hBYsub
    rcases loose_or_balanced_or_pairs G hG (L ∪ R) (X ∪ Y) hAB with
      (hloose' | hbalanced) | hallpath | hallantipath
    · exact (hloose hloose').elim
    · exact ⟨L ∪ R, X ∪ Y, hbalanced⟩
    · exact (hexclude.1 (hallpath A_L B_Y hALcomp hBYcomp)).elim
    · exact (hexclude.2 (hallantipath A_L B_Y hALcomp hBYcomp)).elim

end PaperLib.PerfectGraph
