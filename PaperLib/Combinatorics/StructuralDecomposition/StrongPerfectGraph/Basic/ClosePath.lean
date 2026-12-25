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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# Closing a path into a hole

A path `P` from `u` to `v` of length at least two, together with a new vertex adjacent to `u` and
`v` and to nothing else of `P`, is a hole. The same holds with two adjacent new vertices, one at
each end. This file proves both facts and deduces the parity of `P` in Berge graphs.

## Main results

* `IsPathFrom.isHoleList_cons`: closing a path through one vertex
* `IsPathFrom.isHoleList_of_two_attachments`: closing a path through two vertices
* `IsPathList.exists_hole_through_gap`: a vertex closes a hole over a gap between its neighbours on
  a path
* `even_pathLength_of_common_neighbour`: a path between two nonadjacent neighbours of `w` with no
  other neighbour of `w` is even
* `exists_adj_interior_of_odd_pathLength`: a common neighbour of the two ends of an odd path sees
  the interior, if the ends are not adjacent
* `odd_pathLength_of_isHoleList_cons_cons`, `odd_pathLength_of_two_attachments`: a path closed by
  two vertices is odd
* `exists_adj_of_odd_pathLength_of_two_attachments`: a common neighbour of two nonadjacent vertices
  attached to the ends of an odd path sees the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- If `p` is a path from `u` to `v` of length at least two, and `w` is a vertex outside `p`
adjacent to `u` and `v` and to no interior vertex of `p`, then `w :: p` is a hole. -/
theorem IsPathFrom.isHoleList_cons {p : List V} {u v w : V} (hp : IsPathFrom G p u v)
    (hlen : 2 ≤ pathLength p) (hwu : G.Adj w u) (hwv : G.Adj w v) (hw : w ∉ p)
    (hwint : ∀ x ∈ interior p, ¬ G.Adj w x) : IsHoleList G (w :: p) := by
  refine (isPathFrom_singleton G w).isHoleList_append hp (fun _ hx => List.mem_singleton.mp hx ▸ hw)
    (fun x hx y hy => ?_) (by rw [List.length_singleton]; unfold pathLength at hlen; omega)
  obtain rfl := List.mem_singleton.mp hx
  rcases hp.eq_or_eq_or_mem_interior hy with rfl | rfl | h
  · simp [hwu]
  · simp [hwv]
  · obtain ⟨-, hu, hv⟩ := hp.mem_interior_iff.mp h
    simp [hwint y h, hu, hv]

/-- Let `L ++ N ++ M` be a path with `N` nonempty, and let `x` be a vertex off the path with
neighbours in `L` and in `M`, but none in `N`. Then `x` and some part `L' ++ N ++ M'` of the path
form a hole, where `L'` is a nonempty final part of `L` and `M'` is a nonempty initial part of `M`.
-/
theorem IsPathList.exists_hole_through_gap {L N M : List V} (hP : IsPathList G (L ++ N ++ M))
    {x : V} (hx : x ∉ L ++ N ++ M) (hN : N ≠ []) (hxN : ∀ v ∈ N, ¬ G.Adj x v)
    (hxL : ∃ v ∈ L, G.Adj x v) (hxM : ∃ v ∈ M, G.Adj x v) :
    ∃ L' M', L' ≠ [] ∧ L' <:+ L ∧ M' ≠ [] ∧ M' <+: M ∧ IsHoleList G (x :: (L' ++ N ++ M')) := by
  obtain ⟨L₁, a, L₂, rfl, hxa, hL₂⟩ := exists_split_last hxL
  obtain ⟨M₁, b, M₂, rfl, hxb, hM₁⟩ := exists_split_first hxM
  have heq : (a :: L₂) ++ N ++ (M₁ ++ [b]) = a :: ((L₂ ++ N ++ M₁) ++ [b]) := by simp
  refine ⟨a :: L₂, M₁ ++ [b], List.cons_ne_nil _ _, ⟨L₁, rfl⟩, by simp, ⟨M₂, by simp⟩, ?_⟩
  rw [heq]
  refine IsPathFrom.isHoleList_cons
    ⟨hP.of_infix ⟨L₁, M₂, by simp⟩ (List.cons_ne_nil _ _), rfl, List.getLast?_concat (l := a :: _)⟩
    ?_ hxa hxb (fun hm => hx ?_) ?_
  · have := List.length_pos_iff.mpr hN
    simp only [pathLength_cons_append_singleton, List.length_append]
    omega
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil] at hm ⊢
    tauto
  · rw [interior_cons_append_singleton]
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    exacts [(List.mem_append.mp hv).elim (hL₂ v) (hxN v), hM₁ v hv]

/-- In a Berge graph, let `w` be adjacent to two nonadjacent vertices `u` and `v`. If `w` has no
neighbour in the interior of a path `p` from `u` to `v`, then `p` has even length. -/
theorem even_pathLength_of_common_neighbour (hG : IsBerge G) {p : List V} {u v w : V}
    (hp : IsPathFrom G p u v) (hnadj : ¬ G.Adj u v) (hwu : G.Adj w u) (hwv : G.Adj w v)
    (hwint : ∀ x ∈ interior p, ¬ G.Adj w x) : Even (pathLength p) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hlen := hp.isPathList.length_eq_pathLength_add_one
  have hne1 : pathLength p ≠ 1 := fun h => hnadj (hp.adj_ends_iff.mpr h)
  have h3 : 3 ≤ pathLength p := by obtain ⟨k, hk⟩ := hodd; omega
  have hwp : w ∉ p := by
    intro hmem
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := mem_interior_iff_exists_getElem.mp
      (hp.mem_interior_iff.mpr ⟨hmem, hwu.ne, hwv.ne⟩)
    -- one of the two neighbours of `w` on `p` is again in the interior
    by_cases hk3 : k = 1
    · exact hwint _ (getElem_mem_interior (k := k + 1) (by omega) (by omega))
        (hp.isPathList.adj_succ (by omega))
    · exact hwint _ (getElem_mem_interior (k := k - 1) (by omega) (by omega))
        ((hp.adj_iff hk (by omega)).mpr (Or.inr (by omega)))
  have heven := hG.even_of_isHoleList
    (hp.isHoleList_cons (by omega) hwu hwv hwp hwint)
  rw [List.length_cons, hlen, Nat.add_assoc, Nat.even_add] at heven
  exact Nat.not_even_iff_odd.mpr hodd (heven.mpr even_two)

/-- In a Berge graph, let `p` be a path of odd length between nonadjacent vertices `u` and `v`. Then
every common neighbour of `u` and `v` has a neighbour in the interior of `p`. -/
theorem exists_adj_interior_of_odd_pathLength (hG : IsBerge G) {p : List V} {u v w : V}
    (hp : IsPathFrom G p u v) (hnadj : ¬ G.Adj u v) (hwu : G.Adj w u) (hwv : G.Adj w v)
    (hodd : Odd (pathLength p)) : ∃ x ∈ interior p, G.Adj w x := by
  by_contra h
  push Not at h
  exact Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_common_neighbour hG hp hnadj hwu hwv h)

/-- If `s` is adjacent to the first vertex `u` of a path `p`, but not to its last vertex and to no
interior vertex, then `u` is the only neighbour of `s` on `p`. -/
theorem IsPathFrom.adj_iff_eq_first {p : List V} {u v s : V} (hp : IsPathFrom G p u v)
    (hsu : G.Adj s u) (hsv : ¬ G.Adj s v) (hsint : ∀ x ∈ interior p, ¬ G.Adj s x) :
    ∀ x ∈ p, (G.Adj s x ↔ x = u) := by
  intro x hx
  rcases hp.eq_or_eq_or_mem_interior hx with rfl | rfl | h
  · exact iff_of_true hsu rfl
  · exact iff_of_false hsv fun h => hsv (h ▸ hsu)
  · exact iff_of_false (hsint x h) (hp.mem_interior_iff.mp h).2.1

/-- If `t` is adjacent to the last vertex `v` of a path `p`, but not to its first vertex and to no
interior vertex, then `v` is the only neighbour of `t` on `p`. -/
theorem IsPathFrom.adj_iff_eq_last {p : List V} {u v t : V} (hp : IsPathFrom G p u v)
    (htu : ¬ G.Adj t u) (htv : G.Adj t v) (htint : ∀ x ∈ interior p, ¬ G.Adj t x) :
    ∀ x ∈ p, (G.Adj t x ↔ x = v) :=
  fun x hx => hp.reverse.adj_iff_eq_first htv htu
    (fun y hy => htint y (mem_interior_reverse.mp hy)) x (List.mem_reverse.mpr hx)

/-- Let `p` be a path from `u` to `v` of length at least one, and let `s` and `t` be adjacent
vertices off `p`. If the only neighbour of `s` on `p` is `u` and the only neighbour of `t` on `p` is
`v`, then `t :: s :: p` is a hole. For `p = [u, v]` it is the four-vertex hole `t-s-u-v-t`. -/
theorem IsPathFrom.isHoleList_of_two_attachments {p : List V} {u v s t : V}
    (hp : IsPathFrom G p u v) (hlen : 1 ≤ pathLength p) (hst : G.Adj s t) (hs : SeesOnly G p u s)
    (ht : SeesOnly G p v t) : IsHoleList G (t :: s :: p) := by
  refine (isPathFrom_pair hst.symm).isHoleList_append hp ?_ (fun x hx y hy => ?_)
    (by simp only [List.length_cons, List.length_nil]; unfold pathLength at hlen; omega)
  · intro x hx
    rcases List.mem_pair.mp hx with rfl | rfl
    exacts [ht.notMem, hs.notMem]
  · rcases List.mem_pair.mp hx with rfl | rfl
    · simp [ht.adj_iff y hy, hst.ne']
    · simp [hs.adj_iff y hy, hst.ne]

/-- In a Berge graph, if two new vertices close a path into a hole, then the path has odd length. -/
theorem odd_pathLength_of_isHoleList_cons_cons (hG : IsBerge G) {p : List V} {s t : V}
    (h : IsHoleList G (t :: s :: p)) : Odd (pathLength p) := by
  have h4 := h.four_le_length
  obtain ⟨k, hk⟩ := hG.even_of_isHoleList h
  rw [List.length_cons, List.length_cons] at h4 hk
  exact ⟨k - 2, by rw [pathLength]; omega⟩

/-- In a Berge graph, let `p` be a path from `u` to `v` of length at least one, and let `s` and `t`
be adjacent. If the only neighbour of `s` on `p` is `u` and the only neighbour of `t` on `p` is `v`,
then `p` has odd length. If `s` or `t` lies on `p`, then `p` has length one. Otherwise
`t-s-u-p-v-t` is a hole. -/
theorem odd_pathLength_of_two_attachments (hG : IsBerge G) {p : List V} {u v s t : V}
    (hp : IsPathFrom G p u v) (hlen : 1 ≤ pathLength p) (hst : G.Adj s t)
    (hsp : ∀ x ∈ p, (G.Adj s x ↔ x = u)) (htp : ∀ x ∈ p, (G.Adj t x ↔ x = v)) :
    Odd (pathLength p) := by
  by_cases hs : s ∈ p
  · rw [hp.pathLength_eq_one_of_adj_iff hs hsp]
    exact odd_one
  by_cases ht : t ∈ p
  · rw [← pathLength_reverse, hp.reverse.pathLength_eq_one_of_adj_iff
      (List.mem_reverse.mpr ht) fun x hx => htp x (List.mem_reverse.mp hx)]
    exact odd_one
  exact odd_pathLength_of_isHoleList_cons_cons hG
    (hp.isHoleList_of_two_attachments hlen hst ⟨hs, hsp⟩ ⟨ht, htp⟩)

/-- In a Berge graph, let `p` be a path of odd length from `u` to `v`, and let `s` and `t` be
nonadjacent. Suppose that the only neighbour of `s` on `p` is `u` and the only neighbour of `t` on
`p` is `v`. Then every common neighbour `w` of `s` and `t` has a neighbour on `p`. Otherwise
`w-s-u-p-v-t-w` is an odd hole. -/
theorem exists_adj_of_odd_pathLength_of_two_attachments (hG : IsBerge G) {p : List V}
    {u v s t w : V} (hp : IsPathFrom G p u v) (hodd : Odd (pathLength p)) (hst : ¬ G.Adj s t)
    (hsp : ∀ x ∈ p, (G.Adj s x ↔ x = u)) (htp : ∀ x ∈ p, (G.Adj t x ↔ x = v)) (hws : G.Adj w s)
    (hwt : G.Adj w t) : ∃ x ∈ p, G.Adj w x := by
  obtain ⟨hu, hv⟩ := hp.ends_mem
  have hsu : G.Adj s u := (hsp u hu).mpr rfl
  have huv : u ≠ v := hp.ends_ne (by obtain ⟨k, hk⟩ := hodd; omega)
  have hne : s ≠ t := by
    rintro rfl
    exact huv ((htp u hu).mp hsu)
  have hq : IsPathFrom G (s :: (p ++ [t])) s t :=
    hp.cons_concat hsu ((htp v hv).mpr rfl) hst hne
      (fun x hx hxu h => hxu ((hsp x hx).mp h)) fun x hx hxv h => hxv ((htp x hx).mp h)
  obtain ⟨x, hx, hwx⟩ := exists_adj_interior_of_odd_pathLength hG hq hst hws hwt
    (odd_pathLength_cons_append_singleton s t hodd)
  rw [interior_cons_append_singleton] at hx
  exact ⟨x, hx, hwx⟩

end PaperLib.PerfectGraph
