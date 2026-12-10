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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# Two paths with the same ends form a hole

Let `P₁` and `P₂` be paths with the same two ends, each with at least three vertices, whose
interiors are disjoint and anticomplete. Then their union is a hole whose length is the sum of their
lengths. This is one of the most common ways to build holes. This file proves it, and the form used
in Berge graphs: if the two lengths have opposite parity, the interiors meet or are joined by an
edge.

## Main results

* `odd_hole_of_two_paths`: the hole
* `interiors_linked`: the form for Berge graphs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Two entries of a list at equal indices are equal. -/
private theorem getElem_eq_of_eq {l : List V} {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Let `p` and `p'` be paths from `u` to `v`, each with at least three vertices, with disjoint and
anticomplete interiors. Then `p` followed by the reversed interior of `p'` is a hole of length
`pathLength p + pathLength p'`. -/
theorem odd_hole_of_two_paths {G : SimpleGraph V} {p p' : List V} {u v : V}
    (hp : IsPathFrom G p u v) (hp' : IsPathFrom G p' u v)
    (h3 : 3 ≤ p.length) (h3' : 3 ≤ p'.length)
    (hdisj : ∀ x ∈ interior p, x ∉ interior p')
    (hanti : ∀ x ∈ interior p, ∀ y ∈ interior p', ¬ G.Adj x y) :
    IsHoleList G (p ++ (interior p').reverse) ∧
      holeLength (p ++ (interior p').reverse) = pathLength p + pathLength p' := by
  have hIlen : (interior p').length = p'.length - 2 := length_interior p'
  have hint' : IsPathFrom G (interior p')
      (p'[1]'(by omega)) (p'[p'.length - 2]'(by omega)) :=
    isPathFrom_interior hp'.isPathList h3'
  have hR : IsPathFrom G (interior p').reverse
      (p'[p'.length - 2]'(by omega)) (p'[1]'(by omega)) :=
    isPathFrom_reverse hint'
  have hu0 : p'[0]'(show 0 < p'.length by omega) = u :=
    getElem_zero_of_head? hp'.head?_eq (by omega)
  have hvn : p'[p'.length - 1]'(show p'.length - 1 < p'.length by omega) = v :=
    getElem_last_of_getLast? hp'.getLast?_eq (by omega)
  have hmemR : ∀ y : V, y ∈ (interior p').reverse ↔ y ∈ interior p' :=
    fun y => List.mem_reverse
  have hdisjP : ∀ x ∈ p, x ∉ (interior p').reverse := by
    intro x hx hxR
    rw [hmemR] at hxR
    have hx' := (mem_interior_iff_of_pathFrom hp').mp hxR
    by_cases hxi : x ∈ interior p
    · exact hdisj x hxi hxR
    · have hcases := (mem_interior_iff_of_pathFrom hp).not.mp hxi
      push Not at hcases
      rcases eq_or_ne x u with rfl | hxu
      · exact hx'.2.1 rfl
      · exact hx'.2.2 (hcases hx hxu)
  have hcross : ∀ x ∈ p, ∀ y ∈ (interior p').reverse,
      (G.Adj x y ↔ (x = v ∧ y = p'[p'.length - 2]'(by omega)) ∨
        (x = u ∧ y = p'[1]'(by omega))) := by
    intro x hx y hyR
    rw [hmemR] at hyR
    obtain ⟨k, hk, hk1, hk2, hky⟩ := exists_getElem_of_mem_interior hp'.isPathList hyR
    constructor
    · intro hadj
      by_cases hxi : x ∈ interior p
      · exact absurd hadj (hanti x hxi y hyR)
      · have hcases := (mem_interior_iff_of_pathFrom hp).not.mp hxi
        push Not at hcases
        rcases eq_or_ne x u with hxu | hxu
        · right
          refine ⟨hxu, ?_⟩
          have hadj0 : G.Adj (p'[0]'(show 0 < p'.length by omega)) (p'[k]'hk) := by
            rw [hu0, hky, ← hxu]; exact hadj
          have hkk := (path_adj_iff hp'.isPathList (show 0 < p'.length by omega) hk).mp hadj0
          have hk1' : k = 1 := by omega
          subst hk1'
          exact hky.symm
        · have hxv : x = v := hcases hx hxu
          left
          refine ⟨hxv, ?_⟩
          have hadjn : G.Adj (p'[p'.length - 1]'(show p'.length - 1 < p'.length by omega))
              (p'[k]'hk) := by
            rw [hvn, hky, ← hxv]; exact hadj
          have hkk := (path_adj_iff hp'.isPathList
            (show p'.length - 1 < p'.length by omega) hk).mp hadjn
          have hk2' : k = p'.length - 2 := by omega
          subst hk2'
          exact hky.symm
    · rintro (⟨hxv, hyw⟩ | ⟨hxu, hyw⟩)
      · rw [hxv, hyw, ← hvn]
        exact (path_adj_iff hp'.isPathList (by omega) (by omega)).mpr (Or.inr (by omega))
      · rw [hxu, hyw, ← hu0]
        exact (path_adj_iff hp'.isPathList (by omega) (by omega)).mpr (Or.inl (by omega))
  have hlen : 4 ≤ p.length + (interior p').reverse.length := by
    rw [List.length_reverse, hIlen]; omega
  refine ⟨glue_hole hp hR hdisjP hcross hlen, ?_⟩
  simp only [holeLength, List.length_append, List.length_reverse, hIlen, pathLength]
  omega

/-- In a Berge graph, if `p` and `p'` are paths from `u` to `v`, each with at least three vertices,
and their lengths have opposite parity, then their interiors share a vertex or are joined by an
edge. -/
theorem interiors_linked {G : SimpleGraph V} (hG : IsBerge G) {p p' : List V} {u v : V}
    (hp : IsPathFrom G p u v) (hp' : IsPathFrom G p' u v)
    (h3 : 3 ≤ p.length) (h3' : 3 ≤ p'.length)
    (hpar : ¬ Even (pathLength p + pathLength p')) :
    (∃ x, x ∈ interior p ∧ x ∈ interior p') ∨
      (∃ x ∈ interior p, ∃ y ∈ interior p', G.Adj x y) := by
  by_cases hd : ∃ x, x ∈ interior p ∧ x ∈ interior p'
  · exact Or.inl hd
  by_cases ha : ∃ x ∈ interior p, ∃ y ∈ interior p', G.Adj x y
  · exact Or.inr ha
  exfalso
  push Not at hd ha
  obtain ⟨hhole, hlen⟩ := odd_hole_of_two_paths hp hp' h3 h3' hd ha
  have heven := hG.even_of_isHoleList hhole
  rw [hlen] at heven
  exact hpar heven

end PaperLib.PerfectGraph
