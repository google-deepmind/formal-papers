/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Holes on four and five vertices

Some proofs find a cycle on five vertices and conclude that it is an odd hole. This file packages
that step: five distinct vertices with the five cycle edges and no other edges form a hole, which is
impossible in a Berge graph. It also gives the same construction for four vertices.

## Main results

* `isHoleList_four`: four vertices forming a hole
* `five_hole_absurd`: a Berge graph has no hole on five vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Five pairwise distinct vertices form a list with no repeated entries. -/
theorem nodup_five {x y z w t : V}
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : x ≠ t)
    (h5 : y ≠ z) (h6 : y ≠ w) (h7 : y ≠ t)
    (h8 : z ≠ w) (h9 : z ≠ t) (h10 : w ≠ t) :
    ([x, y, z, w, t] : List V).Nodup := by
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- Four pairwise distinct vertices form a list with no repeated entries. -/
theorem nodup_four {x y z w : V} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w)
    (h4 : y ≠ z) (h5 : y ≠ w) (h6 : z ≠ w) : ([x, y, z, w] : List V).Nodup := by
  simp [h1, h2, h3, h4, h5, h6]

/-- Four distinct vertices `x, y, z, w` with the edges `xy, yz, zw, wx` and the nonedges `xz, yw`
form a hole. -/
theorem isHoleList_four {G : SimpleGraph V} {x y z w : V}
    (hnd : ([x, y, z, w] : List V).Nodup)
    (e1 : G.Adj x y) (e2 : G.Adj y z) (e3 : G.Adj z w) (e4 : G.Adj w x)
    (n1 : ¬ G.Adj x z) (n2 : ¬ G.Adj y w) : IsHoleList G [x, y, z, w] := by
  have n1' : ¬ G.Adj z x := fun h => n1 h.symm
  have n2' : ¬ G.Adj w y := fun h => n2 h.symm
  refine ⟨by simp, hnd, ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [e1, e2, e3, e4, e1.symm, e2.symm, e3.symm, e4.symm, n1, n2, n1', n2']

/-- The five-vertex list `[x, y, z, w, t]` is a hole as soon as the five cyclically consecutive
pairs are edges and the five remaining pairs are non-edges. -/
private theorem isHoleList_five {G : SimpleGraph V} {x y z w t : V}
    (hnd : ([x, y, z, w, t] : List V).Nodup)
    (e1 : G.Adj x y) (e2 : G.Adj y z) (e3 : G.Adj z w) (e4 : G.Adj w t) (e5 : G.Adj t x)
    (n1 : ¬ G.Adj x z) (n2 : ¬ G.Adj x w) (n3 : ¬ G.Adj y w) (n4 : ¬ G.Adj y t)
    (n5 : ¬ G.Adj z t) :
    IsHoleList G [x, y, z, w, t] := by
  have n1' : ¬ G.Adj z x := fun h => n1 h.symm
  have n2' : ¬ G.Adj w x := fun h => n2 h.symm
  have n3' : ¬ G.Adj w y := fun h => n3 h.symm
  have n4' : ¬ G.Adj t y := fun h => n4 h.symm
  have n5' : ¬ G.Adj t z := fun h => n5 h.symm
  refine ⟨by simp, hnd, ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [e1, e2, e3, e4, e5, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm,
      n1, n2, n3, n4, n5, n1', n2', n3', n4', n5']

/-- Five distinct vertices with the five edges `xy, yz, zw, wt, tx` and no other edges would form an
odd hole, so they cannot exist in a Berge graph. -/
theorem five_hole_absurd {G : SimpleGraph V} (hB : IsBerge G) {x y z w t : V}
    (hnd : ([x, y, z, w, t] : List V).Nodup)
    (e1 : G.Adj x y) (e2 : G.Adj y z) (e3 : G.Adj z w) (e4 : G.Adj w t) (e5 : G.Adj t x)
    (n1 : ¬ G.Adj x z) (n2 : ¬ G.Adj x w) (n3 : ¬ G.Adj y w) (n4 : ¬ G.Adj y t)
    (n5 : ¬ G.Adj z t) : False := by
  have h := hB.even_of_isHoleList (isHoleList_five hnd e1 e2 e3 e4 e5 n1 n2 n3 n4 n5)
  have h5 : holeLength ([x, y, z, w, t] : List V) = 5 := by simp [holeLength]
  rw [h5] at h
  exact (by decide : ¬ Even 5) h

end PaperLib.PerfectGraph
