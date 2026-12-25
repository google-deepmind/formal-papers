/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLooseOddPath
import Mathlib.Tactic.TypeStar

/-!
# Skew partitions can be made balanced

This file shows that a graph in `F₆` that admits a skew partition also admits a balanced skew
partition. If the graph has a loose skew partition, the result on loose skew partitions gives a
balanced one. Otherwise every skew partition `(A, B)` is itself balanced. No odd path with interior
in `A` joins two nonadjacent vertices of `B`, by the result on non-loose skew partitions. The same
result in the complement rules out odd antipaths with interior in `B` between adjacent vertices of
`A`.

## Main results

* `admitsBalancedSkewPartition_of_admitsSkewPartition`: a skew partition gives a balanced one

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- If a graph in `F₆` admits a skew partition, then it admits a balanced skew partition. This is
statement 15.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem admitsBalancedSkewPartition_of_admitsSkewPartition [Finite V] (G : SimpleGraph V)
    (hG : InF6 G) (hskew : AdmitsSkewPartition G) :
    AdmitsBalancedSkewPartition G := by
  obtain ⟨A, B, hAB⟩ := hskew
  by_cases hnl : IsLooseSkewPartition G A B
  · exact balancedSkewPartition_of_loose hG.isBerge hnl
  · refine ⟨A, B, hAB, fun u v p => no_odd_path_of_not_loose hG hAB hnl,
      fun u v q hu hv huv hq hint hodd => ?_⟩
    exact no_odd_path_of_not_loose hG.compl (isSkewPartition_compl.mpr hAB)
      (mt IsLooseSkewPartition.of_compl hnl) hu hv (fun h => h.2 huv) hq hint hodd

end PaperLib.PerfectGraph
