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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Adjacent vertices on a path

Two vertices of a path are adjacent exactly when they are consecutive. This file draws the usual
conclusions from this. It describes the neighbours of the two ends, it relates the length of a path
to the adjacency of its ends, and it shows that a path has no triangle.

## Main results

* `IsPathFrom.adj_first_iff`, `IsPathFrom.adj_last_iff`: the neighbour of the first and of the last
  vertex on the path
* `IsPathFrom.adj_ends_iff`: the ends are adjacent exactly when the length is one
* `IsPathFrom.not_adj_both_ends`: no vertex sees both ends of a path with at least four vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {p : List V} {u v : V}

/-! ### The neighbours of the ends -/

/-- The first vertex of a path is adjacent to the vertex at position `t` exactly when `t = 1`. -/
theorem IsPathFrom.adj_first_iff (h : IsPathFrom G p u v) {t : ℕ} (ht : t < p.length) :
    G.Adj u p[t] ↔ t = 1 := by
  rw [← h.getElem_zero, h.adj_iff]
  omega

/-- The last vertex of a path is adjacent to the vertex at position `t` exactly when `t` is the last
position but one. -/
theorem IsPathFrom.adj_last_iff (h : IsPathFrom G p u v) {t : ℕ} (ht : t < p.length) :
    G.Adj v p[t] ↔ t + 2 = p.length := by
  rw [← h.getElem_last, h.adj_iff]
  omega

/-- The first vertex of a path with at least two vertices is adjacent to the second one. -/
theorem IsPathFrom.adj_second {P : List V} {a b : V} (hP : IsPathFrom G P a b) (h2 : 2 ≤ P.length) :
    G.Adj a (P[1]'(by omega)) := by
  exact (hP.adj_first_iff _).mpr rfl

/-- The last vertex of a path with at least two vertices is adjacent to the second-to-last one. -/
theorem IsPathFrom.adj_penultimate {P : List V} {a b : V} (hP : IsPathFrom G P a b)
    (h2 : 2 ≤ P.length) : G.Adj b (P[P.length - 2]'(by omega)) := by
  exact (hP.adj_last_iff _).mpr (by omega)

/-- The starting vertex of an induced path has at most one neighbour on the path. -/
theorem IsPathFrom.eq_of_adj_head {a b z z' : V} {R : List V} (hR : IsPathFrom G R a b) (hz : z ∈ R)
    (haz : G.Adj a z) (hz' : z' ∈ R) (haz' : G.Adj a z') : z = z' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz'
  rw [hR.adj_first_iff] at haz haz'
  exact getElem_congr_idx (by omega)

/-- No vertex of a path with at least four vertices is adjacent to both ends of the path. -/
theorem IsPathFrom.not_adj_both_ends {P : List V} {a b x : V} (hP : IsPathFrom G P a b)
    (h4 : 4 ≤ P.length) (hx : x ∈ P) : ¬ (G.Adj a x ∧ G.Adj b x) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rintro ⟨ha, hb⟩
  rw [hP.adj_first_iff] at ha
  rw [hP.adj_last_iff] at hb
  omega

/-- If both ends of a path of odd length are `F`-complete, then no vertex of the path is in `F`. A
vertex of the path in `F` is adjacent to both ends, so the path would have length two. -/
theorem IsPathFrom.notMem_of_odd_of_complete_ends {a b : V} {F : Set V} (hp : IsPathFrom G p a b)
    (hodd : Odd (pathLength p)) (ha : VertexComplete G a F) (hb : VertexComplete G b F) :
    ∀ w ∈ p, w ∉ F := by
  intro w hw hwF
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have hlen := hp.isPathList.length_eq_pathLength_add_one
  have h0 := (hp.adj_first_iff hk).mp (ha _ hwF)
  have h1 := (hp.adj_last_iff hk).mp (hb _ hwF)
  rw [Nat.odd_iff] at hodd
  omega

/-- On a path `a :: p`, the vertex `a` is adjacent to the first entry of `p` and to no other. -/
theorem IsPathList.adj_getElem_iff_of_cons {a : V} (h : IsPathList G (a :: p)) {j : ℕ}
    (hj : j < p.length) : G.Adj a p[j] ↔ j = 0 := by
  have hadj := h.adj_iff (i := 0) (j := j + 1) (by simp) (by simpa using hj)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hadj
  rw [hadj]
  omega

/-- On a path `s-p-t`, the only neighbour of `s` on `p` is the first vertex of `p`. -/
theorem IsPathFrom.adj_head_iff_of_cons_concat {s t u : V} (h : IsPathFrom G (s :: (p ++ [t])) s t)
    (hhead : p.head? = some u) : ∀ w ∈ p, G.Adj s w ↔ w = u := by
  obtain ⟨p', rfl⟩ := List.head?_eq_some_iff.mp hhead
  have hsu : G.Adj s u := h.isPathList.adj_succ (i := 0) (by simp)
  have hmem : ∀ w ∈ u :: p', w ∈ s :: (u :: p' ++ [t]) := fun w hw =>
    List.mem_cons_of_mem _ (List.mem_append_left _ hw)
  exact fun w hw => ⟨fun hadj => h.eq_of_adj_head (hmem w hw) hadj (hmem u List.mem_cons_self) hsu,
    fun he => he ▸ hsu⟩

/-- On a path `s-p-t`, the only neighbour of `t` on `p` is the last vertex of `p`. -/
theorem IsPathFrom.adj_last_iff_of_cons_concat {s t v : V} (h : IsPathFrom G (s :: (p ++ [t])) s t)
    (hlast : p.getLast? = some v) : ∀ w ∈ p, G.Adj t w ↔ w = v := by
  have hr := h.reverse
  rw [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons_append] at hr
  exact fun w hw => hr.adj_head_iff_of_cons_concat (by rwa [List.head?_reverse]) w
    (List.mem_reverse.mpr hw)

/-- The first vertex of an antipath is adjacent to every vertex after the second one. -/
theorem IsAntipathList.adj_of_cons_cons {a b v : V} {t : List V}
    (h : IsAntipathList G (a :: b :: t)) (hv : v ∈ t) : G.Adj a v := by
  obtain ⟨hne, hn⟩ := (isPathList_cons_cons_iff.mp h.isPathList).2.1 v hv
  exact by_contra fun hav => hn ⟨hne, hav⟩

/-! ### The length and the adjacency of the ends -/

/-- The ends of a path are adjacent exactly when the path has length one. -/
theorem IsPathFrom.adj_ends_iff {a b : V} (hp : IsPathFrom G p a b) :
    G.Adj a b ↔ pathLength p = 1 := by
  rw [← hp.getElem_last, hp.adj_first_iff, pathLength]

/-- The ends of a path of length at least two are not adjacent. -/
theorem IsPathFrom.not_adj_of_two_le_pathLength {a b : V} (hp : IsPathFrom G p a b)
    (hlen : 2 ≤ pathLength p) : ¬ G.Adj a b := fun hadj => by
  rw [hp.adj_ends_iff] at hadj
  omega

/-- An odd path with nonadjacent ends has length at least two. -/
theorem IsPathFrom.two_le_pathLength_of_odd_of_not_adj {a b : V} (hp : IsPathFrom G p a b)
    (hodd : Odd (pathLength p)) (hnadj : ¬ G.Adj a b) : 2 ≤ pathLength p := by
  rw [hp.adj_ends_iff] at hnadj
  obtain ⟨k, hk⟩ := hodd
  omega

/-- A path whose two ends are distinct and nonadjacent has at least three vertices. -/
theorem IsPathFrom.three_le_length_of_not_adj {u v : V} (hp : IsPathFrom G p u v) (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) : 3 ≤ p.length := by
  have h2 := hp.two_le_length_of_ends_ne huv
  rw [hp.adj_ends_iff, pathLength] at hnadj
  omega

/-! ### Adjacent vertices -/

/-- Every vertex of a path with at least two vertices has a neighbour on the path. -/
theorem IsPathList.exists_adj_mem (hp : IsPathList G p) (h2 : 2 ≤ p.length) {u : V}
    (hu : u ∈ p) : ∃ v ∈ p, G.Adj u v := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  rcases Nat.lt_or_ge (k + 1) p.length with h | h
  · exact ⟨_, List.getElem_mem _, hp.adj_succ h⟩
  · exact ⟨p[k - 1]'(by omega), List.getElem_mem _, (hp.adj_iff _ _).mpr (by omega)⟩

/-- Two adjacent vertices of an induced path occupy consecutive positions. -/
theorem IsPathList.exists_index_of_adj {Q : List V} {c d : V} (hQ : IsPathList G Q) (hc : c ∈ Q)
    (hd : d ∈ Q) (hcd : G.Adj c d) :
    ∃ (t : ℕ) (ht : t + 1 < Q.length), ((Q[t]'(by omega) = c ∧
      Q[t + 1]'ht = d) ∨ (Q[t]'(by omega) = d ∧ Q[t + 1]'ht = c)) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  rcases (hQ.adj_iff hi hj).mp hcd with rfl | rfl
  exacts [⟨i, hj, Or.inl ⟨rfl, rfl⟩⟩, ⟨j, hi, Or.inr ⟨rfl, rfl⟩⟩]

/-- An induced path contains no triangle. -/
theorem IsPathList.no_triangle {F : SimpleGraph V} (hp : IsPathList F p) {a b c : V} (ha : a ∈ p)
    (hb : b ∈ p) (hc : c ∈ p) (hab : F.Adj a b) (hbc : F.Adj b c) (hca : F.Adj c a) : False := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  have h1 := (hp.adj_iff hi hj).mp hab
  have h2 := (hp.adj_iff hj hk).mp hbc
  have h3 := (hp.adj_iff hk hi).mp hca
  omega

end PaperLib.PerfectGraph
