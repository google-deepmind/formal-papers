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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# The ends of an induced path are fixed by its vertex set

In an induced path, the ends are exactly the vertices with at most one neighbour on the path. So two
induced paths with the same vertex set have the same pair of ends. This file also shows that a
stretch of an induced path is an induced path, including a stretch with one vertex.

## Main results

* `end_mem_ends`: induced paths with the same vertex set have the same ends
* `isPathFrom_tail_of_two_le_length`: dropping the first vertex of an induced path leaves an induced
  path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {p : List V}

/-- A slice `p_i-⋯-p_j` of an induced path is a path also when `i = j`. -/
private theorem isPathList_slice' (h : IsPathList G p) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    IsPathList G ((p.drop i).take (j - i + 1)) :=
  isPathList_take (isPathList_drop h (by omega)) (by omega)

/-- The stretch of an induced path from position `i` to position `j ≥ i` is an induced path. -/
theorem isPathFrom_slice' (h : IsPathList G p) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    IsPathFrom G ((p.drop i).take (j - i + 1)) (p[i]'(by omega)) (p[j]'hj) :=
  ⟨isPathList_slice' h hij hj, head?_slice p hij hj,
    getLast?_slice p hij hj⟩

/-- An end of an induced path has at most one neighbour on the path. -/
private theorem eq_of_adj_end (hp : IsPathList G p) (hlen : 0 < p.length) {x y z : V}
    (hx : x = p[0]'hlen ∨ x = p[p.length - 1]'(by omega))
    (hy : y ∈ p) (hz : z ∈ p) (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  rcases hx with rfl | rfl
  · have h1 := (path_adj_iff hp hlen hi).mp hxy
    have h2 := (path_adj_iff hp hlen hj).mp hxz
    have : i = j := by omega
    subst this; rfl
  · have h1 := (path_adj_iff hp (by omega) hi).mp hxy
    have h2 := (path_adj_iff hp (by omega) hj).mp hxz
    have : i = j := by omega
    subst this; rfl

/-- A vertex of an induced path which is not an end has two distinct neighbours on it. -/
private theorem exists_two_adj (hp : IsPathList G p) (hlen : 0 < p.length) {x : V} (hx : x ∈ p)
    (h0 : x ≠ p[0]'hlen) (h1 : x ≠ p[p.length - 1]'(by omega)) :
    ∃ y ∈ p, ∃ z ∈ p, y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi0 : i ≠ 0 := by rintro rfl; exact h0 rfl
  have hil : i ≠ p.length - 1 := by rintro rfl; exact h1 rfl
  refine ⟨p[i - 1]'(by omega), List.getElem_mem _, p[i + 1]'(by omega),
    List.getElem_mem _, ?_, ?_, ?_⟩
  · intro hc
    have := hp.nodup.getElem_inj_iff.mp hc
    omega
  · exact (path_adj_iff hp hi (by omega)).mpr (by omega)
  · exact (path_adj_iff hp hi (by omega)).mpr (by omega)

/-- Two induced paths with the same vertex set have the same pair of ends. -/
theorem end_mem_ends {p p' : List V} (hp : IsPathList G p) (hp' : IsPathList G p')
    (hlen : 0 < p.length) (hlen' : 0 < p'.length) (hset : ∀ x : V, x ∈ p ↔ x ∈ p')
    {x : V} (hx : x = p[0]'hlen ∨ x = p[p.length - 1]'(by omega)) :
    x = p'[0]'hlen' ∨ x = p'[p'.length - 1]'(by omega) := by
  by_contra hcon
  push Not at hcon
  have hxp : x ∈ p := by
    rcases hx with rfl | rfl <;> exact List.getElem_mem _
  obtain ⟨y, hy, z, hz, hyz, hxy, hxz⟩ :=
    exists_two_adj hp' hlen' ((hset x).mp hxp) hcon.1 hcon.2
  exact hyz (eq_of_adj_end hp hlen hx ((hset y).mpr hy) ((hset z).mpr hz) hxy hxz)

/-- The tail of a list is the stretch from position `1` to the end. -/
private theorem tail_eq_slice (l : List V) :
    l.tail = (l.drop 1).take (l.length - 1 - 1 + 1) := by
  rw [List.drop_one, List.take_of_length_le]
  simp only [List.length_tail]
  omega

/-- Dropping the first vertex of an induced path with at least two vertices leaves an induced path
from its second vertex. -/
theorem isPathFrom_tail_of_two_le_length {l : List V} {u v : V} (hl : IsPathFrom G l u v) (h2 : 2 ≤
    l.length) :
    IsPathFrom G l.tail (l[1]'(by omega)) v := by
  have hs := isPathFrom_slice' hl.isPathList (show 1 ≤ l.length - 1 by omega)
    (show l.length - 1 < l.length by omega)
  rw [← tail_eq_slice l] at hs
  have hv : l[l.length - 1]'(by omega) = v :=
    getElem_last_of_getLast? hl.getLast?_eq (by omega)
  rwa [hv] at hs

end PaperLib.PerfectGraph
