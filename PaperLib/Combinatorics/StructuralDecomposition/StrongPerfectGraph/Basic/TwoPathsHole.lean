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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# Two paths that form a hole

Let `P₁` and `P₂` be paths with the same two ends, each with at least three vertices, whose
interiors are disjoint and anticomplete. Then their union is a hole whose length is the sum of their
lengths. So if the two lengths have different parity in a Berge graph, then the interiors meet or
are joined by an edge.

Two disjoint paths with at least four vertices together also form a hole when the only edges between
them join their first vertices and their last vertices. In a Berge graph the lengths of two such
paths have the same parity.

## Main results

* `IsPathFrom.isHoleList_append_interior_reverse`: the hole formed by two paths with the same ends
* `exists_mem_interior_or_adj_of_odd_add_pathLength`: the form for Berge graphs
* `IsPathFrom.isHoleList_append_reverse`: the hole formed by two disjoint paths whose ends are
  joined
* `even_length_add_of_ends_joined`, `even_pathLength_iff_of_ends_joined`: the parity of two such
  paths in a Berge graph
* `even_pathLength_iff_of_two_attachments`: the same parity, for a path whose two ends each have one
  neighbour on another path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- Let `p` and `p'` be paths from `u` to `v` with disjoint and anticomplete interiors, and let `p`
have at least three vertices. Then `u` and `v` are not adjacent, so `p'` has three vertices as well.
The path `p` followed by the reversed interior of `p'` is a hole of length
`pathLength p + pathLength p'`. -/
theorem IsPathFrom.isHoleList_append_interior_reverse {p p' : List V} {u v : V}
    (hp : IsPathFrom G p u v) (hp' : IsPathFrom G p' u v) (h3 : 3 ≤ p.length)
    (hdisj : ∀ x ∈ interior p, x ∉ interior p')
    (hanti : ∀ x ∈ interior p, ∀ y ∈ interior p', ¬ G.Adj x y) :
    IsHoleList G (p ++ (interior p').reverse) ∧
      (p ++ (interior p').reverse).length = pathLength p + pathLength p' := by
  have h2 : 2 ≤ pathLength p := Nat.le_sub_one_of_lt h3
  have huv : u ≠ v := hp.ends_ne (by omega)
  have h3' := hp'.three_le_length_of_not_adj huv (hp.not_adj_of_two_le_pathLength h2)
  refine ⟨hp.isHoleList_append (hp'.isPathList.isPathFrom_interior h3').reverse ?_ ?_ ?_, ?_⟩
  · intro x hx hxR
    have hxI := List.mem_reverse.mp hxR
    obtain ⟨-, hxu, hxv⟩ := hp'.mem_interior_iff.mp hxI
    rcases hp.eq_or_eq_or_mem_interior hx with h | h | h
    exacts [hxu h, hxv h, hdisj x h hxI]
  · intro x hx y hyR
    have hy := List.mem_reverse.mp hyR
    rcases hp.eq_or_eq_or_mem_interior hx with rfl | rfl | h
    · simp [hp'.adj_head_interior_iff h3' hy, huv]
    · simp [hp'.adj_last_interior_iff h3' hy, huv.symm]
    · obtain ⟨-, hxu, hxv⟩ := hp.mem_interior_iff.mp h
      simp [hanti x h y hy, hxu, hxv]
  · rw [List.length_reverse, length_interior]; omega
  · rw [List.length_append, List.length_reverse, length_interior, pathLength, pathLength]; omega

/-- If a path from `u` to `v` has at most one edge, then all paths from `u` to `v` have the same
length. -/
private theorem pathLength_eq_of_le_one {p p' : List V} {u v : V} (hp : IsPathFrom G p u v)
    (hp' : IsPathFrom G p' u v) (h : pathLength p ≤ 1) : pathLength p' = pathLength p := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · obtain rfl : u = v := by_contra fun hne => by
      have := hp.one_le_pathLength_of_ends_ne hne
      omega
    rw [hp.eq_singleton_of_self, hp'.eq_singleton_of_self]
  · rw [h, hp'.adj_ends_iff.mp (hp.adj_ends_iff.mpr h)]

/-- In a Berge graph, if `p` and `p'` are paths from `u` to `v` and their lengths have opposite
parity, then their interiors share a vertex or are joined by an edge. -/
theorem exists_mem_interior_or_adj_of_odd_add_pathLength (hG : IsBerge G) {p p' : List V} {u v : V}
    (hp : IsPathFrom G p u v) (hp' : IsPathFrom G p' u v)
    (hpar : ¬ Even (pathLength p + pathLength p')) : (∃ x, x ∈ interior p ∧ x ∈ interior p') ∨
      (∃ x ∈ interior p, ∃ y ∈ interior p', G.Adj x y) := by
  by_contra! h
  have h3 : 3 ≤ p.length := by
    by_contra h3
    rw [pathLength_eq_of_le_one hp hp' (by rw [pathLength]; omega)] at hpar
    exact hpar (Even.add_self _)
  obtain ⟨hhole, hlen⟩ := hp.isHoleList_append_interior_reverse hp' h3 h.1 h.2
  exact hpar (hlen ▸ hG.even_of_isHoleList hhole)

/-- Let `P` be a path from `u₀` to `u₁` and `Q` a disjoint path from `w₀` to `w₁`, with at least
four vertices together. If the only edges between them are `u₀w₀` and `u₁w₁`, then `P` followed by
the reverse of `Q` is a hole. -/
theorem IsPathFrom.isHoleList_append_reverse {P Q : List V} {u₀ u₁ w₀ w₁ : V}
    (hP : IsPathFrom G P u₀ u₁) (hQ : IsPathFrom G Q w₀ w₁) (hdisj : ∀ x ∈ P, x ∉ Q)
    (hcross : JoinedAtEnds G P u₀ u₁ Q w₀ w₁) (hlen : 4 ≤ P.length + Q.length) :
    IsHoleList G (P ++ Q.reverse) :=
  hP.isHoleList_append hQ.reverse (fun x hx hxQ => hdisj x hx (List.mem_reverse.mp hxQ))
    (fun x hx y hy => (hcross x hx y (List.mem_reverse.mp hy)).trans or_comm)
    (by rwa [List.length_reverse])

/-- In a Berge graph, let `P` be a path from `u₀` to `u₁` and `Q` a disjoint path from `w₀` to `w₁`,
with at least four vertices together. If the only edges between them are `u₀w₀` and `u₁w₁`, then the
two paths have an even number of vertices together. -/
theorem even_length_add_of_ends_joined (hG : IsBerge G) {P Q : List V} {u₀ u₁ w₀ w₁ : V}
    (hP : IsPathFrom G P u₀ u₁) (hQ : IsPathFrom G Q w₀ w₁) (hdisj : ∀ x ∈ P, x ∉ Q)
    (hcross : JoinedAtEnds G P u₀ u₁ Q w₀ w₁) (hlen : 4 ≤ P.length + Q.length) :
    Even (P.length + Q.length) := by
  have heven := hG.even_of_isHoleList (hP.isHoleList_append_reverse hQ hdisj hcross hlen)
  rwa [List.length_append, List.length_reverse] at heven

/-- In a Berge graph, let `P` be a path from `u₀` to `u₁` and `Q` a disjoint path from `w₀` to `w₁`,
with at least four vertices together. If the only edges between them are `u₀w₀` and `u₁w₁`, then the
lengths of the two paths have the same parity. -/
theorem even_pathLength_iff_of_ends_joined (hG : IsBerge G) {P Q : List V} {u₀ u₁ w₀ w₁ : V}
    (hP : IsPathFrom G P u₀ u₁) (hQ : IsPathFrom G Q w₀ w₁) (hdisj : ∀ x ∈ P, x ∉ Q)
    (hcross : JoinedAtEnds G P u₀ u₁ Q w₀ w₁) (hlen : 4 ≤ P.length + Q.length) :
    Even (pathLength P) ↔ Even (pathLength Q) := by
  have heven := even_length_add_of_ends_joined hG hP hQ hdisj hcross hlen
  rwa [hP.isPathList.length_eq_pathLength_add_one, hQ.isPathList.length_eq_pathLength_add_one,
    Nat.even_add, Nat.even_add_one, Nat.even_add_one, not_iff_not] at heven

/-- In a Berge graph, let `p` be a path from `u` to `v` with `u ≠ v`, and let `Q` be a path from `s`
to `t`. If the only neighbour of `s` on `p` is `u`, the only neighbour of `t`
on `p` is `v`, and no interior vertex of `Q` has a neighbour on `p`, then the lengths of the two
paths have the same parity. -/
theorem even_pathLength_iff_of_two_attachments (hG : IsBerge G) {p Q : List V} {u v s t : V}
    (hp : IsPathFrom G p u v) (huv : u ≠ v) (hQ : IsPathFrom G Q s t)
    (hsp : ∀ x ∈ p, (G.Adj s x ↔ x = u)) (htp : ∀ x ∈ p, (G.Adj t x ↔ x = v))
    (hQint : ∀ y ∈ interior Q, ∀ x ∈ p, ¬ G.Adj y x) :
    Even (pathLength p) ↔ Even (pathLength Q) := by
  have hst : s ≠ t := by
    rintro rfl
    have hu := hp.ends_mem.1
    exact huv ((htp u hu).mp ((hsp u hu).mpr rfl))
  by_cases hdisj : ∀ x ∈ p, x ∉ Q
  swap
  · -- if the paths meet, then they meet in an end of `Q`, and both have length one
    push Not at hdisj
    obtain ⟨x, hx, hxQ⟩ := hdisj
    have hst' : pathLength p = 1 ∧ G.Adj s t := by
      rcases hQ.eq_or_eq_or_mem_interior hxQ with rfl | rfl | h
      · have h1 := hp.pathLength_eq_one_of_adj_iff hx hsp
        rcases hp.eq_or_eq_of_pathLength_one h1 x hx with rfl | rfl
        exacts [(G.irrefl ((hsp x hx).mpr rfl)).elim, ⟨h1, ((htp x hx).mpr rfl).symm⟩]
      · have h1 := hp.reverse.pathLength_eq_one_of_adj_iff (List.mem_reverse.mpr hx)
          fun y hy => htp y (List.mem_reverse.mp hy)
        rw [pathLength_reverse] at h1
        rcases hp.eq_or_eq_of_pathLength_one h1 x hx with rfl | rfl
        exacts [⟨h1, (hsp x hx).mpr rfl⟩, (G.irrefl ((htp x hx).mpr rfl)).elim]
      · obtain ⟨y, hy, hxy⟩ :=
          hp.isPathList.exists_adj_mem (hp.two_le_length_of_ends_ne huv) hx
        exact (hQint x h y hy hxy).elim
    rw [hst'.1, hQ.adj_ends_iff.mp hst'.2]
  refine even_pathLength_iff_of_ends_joined hG hp hQ hdisj (fun x hx y hy => ?_) ?_
  · rcases hQ.eq_or_eq_or_mem_interior hy with rfl | rfl | h
    · simp [G.adj_comm x, hsp x hx, hst]
    · simp [G.adj_comm x, htp x hx, hst.symm]
    · obtain ⟨-, hs, ht⟩ := hQ.mem_interior_iff.mp h
      simp [G.adj_comm x, hQint y h x hx, hs, ht]
  · have := hp.two_le_length_of_ends_ne huv
    have := hQ.two_le_length_of_ends_ne hst
    omega

end PaperLib.PerfectGraph
