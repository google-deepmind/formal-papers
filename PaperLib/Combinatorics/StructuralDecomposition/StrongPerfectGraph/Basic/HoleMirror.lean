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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Reading a hole backwards

A hole can be listed starting anywhere and in either direction. This file reads a hole backwards
while keeping its first vertex in place, and shows that the result is again a hole.

## Main definitions

* `mirror`: a list read backwards with its first entry kept first

## Main results

* `isHoleList_mirror`: a hole read backwards is a hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The list `L` read backwards, but still starting at the first entry of `L`. -/
def mirror (L : List V) : List V := L.reverse.rotate (L.length - 1)

/-- Reading a list backwards keeps its length. -/
theorem mirror_length (L : List V) : (mirror L).length = L.length := by
  simp [mirror]

/-- Reading a list backwards keeps its entries. -/
theorem mem_mirror {L : List V} {x : V} : x ∈ mirror L ↔ x ∈ L := by
  simp [mirror, List.mem_rotate]

/-- The first entry of `mirror L` is the first entry of `L`. -/
theorem mirror_getElem_zero (L : List V) (h : 0 < (mirror L).length) (h' : 0 < L.length) :
    (mirror L)[0] = L[0]'h' := by
  simp only [mirror] at h ⊢
  rw [List.getElem_rotate, List.getElem_reverse]
  refine getElem_eq_of_index_eq L ?_ _ _
  rw [List.length_reverse, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- For `m ≥ 1`, the entry of `mirror L` at position `m` is the entry of `L` at position `L.length -
m`. -/
theorem mirror_getElem_pos (L : List V) (m : ℕ) (hm : 1 ≤ m) (h : m < (mirror L).length)
    (h' : L.length - m < L.length) :
    (mirror L)[m] = L[L.length - m]'h' := by
  have hlen : (mirror L).length = L.length := mirror_length L
  have hm2 : m < L.length := by omega
  simp only [mirror] at h ⊢
  rw [List.getElem_rotate, List.getElem_reverse]
  refine getElem_eq_of_index_eq L ?_ _ _
  rw [List.length_reverse]
  have he : m + (L.length - 1) = (m - 1) + 1 * L.length := by omega
  rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A hole read backwards from its first vertex is a hole. -/
theorem isHoleList_mirror {L : List V} (h : IsHoleList G L) : IsHoleList G (mirror L) :=
  isHoleList_rotate (isHoleList_reverse h) _

end PaperLib.PerfectGraph
