/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import Mathlib.Tactic.TypeStar

/-!
# The rungs of a prism have the same parity

This file shows that the three paths of a prism in a Berge graph have the same parity. Two paths of
different parity would form an odd hole together with the triangle edges.

## Main results

* `IsPrism.even_length_iff`, `IsPrism.even_pathLength_iff`: two paths of a prism in a Berge graph
  have the same parity
* `IsPrism.odd_pathLength`: if one path has odd length, then all three do

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- In a Berge graph, the numbers of vertices of any two paths of a prism have the same parity. This
is statement 7.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem IsPrism.even_length_iff {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : IsPrism G a b R) (hG : IsBerge G) (i j : Fin 3) :
    Even (R i).length ↔ Even (R j).length := by
  by_cases hij : i = j
  · rw [hij]
  · have hi := h.two_le_length i
    have hj := h.two_le_length j
    exact Nat.even_add.mp (even_length_add_of_ends_joined hG (h.isPathFrom i) (h.isPathFrom j)
      (fun _ => h.disjoint hij) (fun _ hu _ => h.adj_iff hij hu) (by omega))

/-- In a Berge graph, the lengths of any two paths of a prism have the same parity. -/
theorem IsPrism.even_pathLength_iff {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : IsPrism G a b R) (hG : IsBerge G) (i j : Fin 3) :
    Even (pathLength (R i)) ↔ Even (pathLength (R j)) := by
  have hij := h.even_length_iff hG i j
  rwa [(h.isPathFrom i).isPathList.length_eq_pathLength_add_one,
    (h.isPathFrom j).isPathList.length_eq_pathLength_add_one, Nat.even_add_one, Nat.even_add_one,
    not_iff_not] at hij

/-- In a Berge graph, if some path of a prism has odd length, then all three have odd length. -/
theorem IsPrism.odd_pathLength {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : IsPrism G a b R) (hG : IsBerge G) (hodd : ¬ ∀ i, Even (pathLength (R i))) (i : Fin 3) :
    Odd (pathLength (R i)) :=
  Nat.not_even_iff_odd.mp fun hi => hodd fun j => (h.even_pathLength_iff hG i j).mp hi

end PaperLib.PerfectGraph
