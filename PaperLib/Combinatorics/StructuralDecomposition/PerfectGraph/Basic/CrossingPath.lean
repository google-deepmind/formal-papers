/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# A path between two sets inside a connected set

Let `D` be connected and meet two disjoint sets `A` and `B`. This file finds an induced path inside
`D` from a vertex of `A` to a vertex of `B` whose interior misses both sets. It takes a path in `D`
from `A` to `B` and keeps a shortest piece whose ends still lie in the two sets.

## Main results

* `exists_clean_path`: the path between the two sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A connected set meeting two disjoint sets contains an induced crossing path whose interior
avoids both sets. -/
theorem exists_clean_path
    {V : Type*} [Finite V] {G : SimpleGraph V}
    {D A B : Set V} {u v : V}
    (hD : ConnectedSet G D) (huD : u ∈ D) (huA : u ∈ A)
    (hvD : v ∈ D) (hvB : v ∈ B) (hAB : Disjoint A B) :
    ∃ (p : List V) (a b : V),
      IsPathFrom G p a b ∧ a ∈ A ∧ b ∈ B ∧
      (∀ z ∈ p, z ∈ D) ∧
      ∀ z ∈ interior p, z ∉ A ∧ z ∉ B := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨q, hq, hqD⟩ :=
    exists_isPathFrom_of_connected hD huD
        hvD
  have huv : u ≠ v := by
    intro h
    subst h
    exact (Set.disjoint_left.mp hAB huA) hvB
  have hpos : 0 < q.length := path_length_pos hq.isPathList
  have hq0 : q[0]'hpos = u := getElem_zero_of_head? hq.head?_eq hpos
  have hqlast : q[q.length - 1]'(by omega) = v := getElem_last_of_getLast? hq.getLast?_eq hpos
  have hlen : 2 ≤ q.length := by
    by_contra h
    have hq1 : q.length = 1 := by omega
    apply huv
    rw [← hq0, ← hqlast]
    congr 1
    omega
  obtain ⟨i, j, hi0, hij, hjlast, hi, hj, hiA, hjB, hclean⟩ :=
    exists_clean_indices
      (R := q) (A := A) (B := B) (q.length - 1) 0 (q.length - 1)
      (by omega) (by omega) (by omega) (by simpa [hq0] using huA)
      (by simpa [hqlast] using hvB)
  refine ⟨(q.drop i).take (j - i + 1), q[i]'hi, q[j]'hj,
    isPathFrom_slice hq.isPathList hij hj, hiA, hjB, ?_, ?_⟩
  · intro z hz
    rw [mem_slice_iff q (le_of_lt hij) hj] at hz
    obtain ⟨k, hk, -, -, rfl⟩ := hz
    exact hqD _ (List.getElem_mem hk)
  · intro z hz
    rw [mem_interior_slice_iff hq.isPathList hij hj] at hz
    obtain ⟨k, hk, hik, hkj, rfl⟩ := hz
    exact hclean k hk hik hkj

end PaperLib.PerfectGraph
