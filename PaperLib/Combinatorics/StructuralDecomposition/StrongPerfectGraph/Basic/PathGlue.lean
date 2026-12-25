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
import Mathlib.Tactic.TypeStar

/-!
# Gluing paths

Two disjoint paths whose only edge between them joins the end of the first to the start of the
second concatenate to a path. With a second edge joining the other two ends, they close into a hole.
Two paths that share one end, and have no edges between their other vertices, also join to a path.

## Main results

* `IsPathFrom.append`: joining two disjoint paths
* `IsPathFrom.append_tail`: joining two paths at a shared end
* `IsPathFrom.isHoleList_append`: closing two paths into a hole
* `IsPathList.adj_iff_of_append`, `IsHoleList.joinedAtEnds_of_append`: the edges between the two
  parts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `R` be a path from `u₀` to `u₁` and `S` a disjoint path from `w₀` to `w₁`. If the only edge
between them is `u₁w₀`, then `R ++ S` is a path from `u₀` to `w₁`. -/
theorem IsPathFrom.append {R S : List V} {u₀ u₁ w₀ w₁ : V} (hR : IsPathFrom G R u₀ u₁)
    (hS : IsPathFrom G S w₀ w₁) (hdisj : ∀ x ∈ R, x ∉ S)
    (hcross : ∀ x ∈ R, ∀ y ∈ S, (G.Adj x y ↔ (x = u₁ ∧ y = w₀))) : IsPathFrom G (R ++ S) u₀ w₁ := by
  have hm := hR.isPathList.length_pos
  have hn := hS.isPathList.length_pos
  refine ⟨isPathList_of_lt (by simp [hR.ne_nil]) (List.nodup_append.mpr ⟨hR.nodup, hS.nodup,
    fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩) fun i j hj hij => ?_,
    by rw [List.head?_append, hR.head?_eq]; rfl,
    by rw [List.getLast?_append_of_ne_nil _ hS.ne_nil]; exact hS.getLast?_eq⟩
  rw [List.length_append] at hj
  rcases lt_or_ge j R.length with hjR | hjR
  · rw [List.getElem_append_left (hij.trans hjR), List.getElem_append_left hjR, hR.adj_iff]
    omega
  rcases lt_or_ge i R.length with hiR | hiR
  · rw [List.getElem_append_left hiR, List.getElem_append_right hjR,
      hcross _ (List.getElem_mem _) _ (List.getElem_mem _), hR.getElem_eq_last_iff,
      hS.getElem_eq_first_iff]
    omega
  · rw [List.getElem_append_right hiR, List.getElem_append_right hjR, hS.adj_iff]
    omega

/-- Let `P` and `R` be disjoint paths with exactly two edges between them. If one joins the last
vertex of `P` to the first vertex of `R`, and the other joins the first vertex of `P` to the last
vertex of `R`, then `P ++ R` is a hole. -/
theorem IsPathFrom.isHoleList_append {P R : List V} {u₀ u₁ w₀ w₁ : V} (hP : IsPathFrom G P u₀ u₁)
    (hR : IsPathFrom G R w₀ w₁) (hdisj : ∀ x ∈ P, x ∉ R)
    (hcross : JoinedAtEnds G P u₁ u₀ R w₀ w₁) (hlen : 4 ≤ P.length + R.length) :
    IsHoleList G (P ++ R) := by
  have hm := hP.isPathList.length_pos
  have hn := hR.isPathList.length_pos
  refine isHoleList_of_lt (by simpa using hlen) (List.nodup_append.mpr ⟨hP.nodup, hR.nodup,
    fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩) fun i j hj hij => ?_
  simp only [List.length_append] at hj ⊢
  rcases lt_or_ge j P.length with hjP | hjP
  · rw [List.getElem_append_left (hij.trans hjP), List.getElem_append_left hjP, hP.adj_iff]
    omega
  rcases lt_or_ge i P.length with hiP | hiP
  · rw [List.getElem_append_left hiP, List.getElem_append_right hjP,
      hcross _ (List.getElem_mem _) _ (List.getElem_mem _), hP.getElem_eq_last_iff,
      hR.getElem_eq_first_iff, hP.getElem_eq_first_iff, hR.getElem_eq_last_iff]
    omega
  · rw [List.getElem_append_right hiP, List.getElem_append_right hjP, hR.adj_iff]
    omega

/-- The converse of `IsPathFrom.append`: if a path is the path `R`, which ends in `u₁`, followed by
the path `S`, which starts in `w₀`, then `u₁w₀` is the only edge between `R` and `S`. -/
theorem IsPathList.adj_iff_of_append {R S : List V} {u₀ u₁ w₀ w₁ x y : V}
    (h : IsPathList G (R ++ S)) (hR : IsPathFrom G R u₀ u₁) (hS : IsPathFrom G S w₀ w₁) (hx : x ∈ R)
    (hy : y ∈ S) : G.Adj x y ↔ x = u₁ ∧ y = w₀ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hadj := h.adj_iff (i := i) (j := R.length + j) (by simp only [List.length_append]; omega)
    (by simp only [List.length_append, add_lt_add_iff_left]; omega)
  rw [List.getElem_append_left hi, List.getElem_append_right (by omega)] at hadj
  simp only [Nat.add_sub_cancel_left] at hadj
  rw [hadj, hR.getElem_eq_last_iff, hS.getElem_eq_first_iff]
  omega

/-- The converse of `IsPathFrom.isHoleList_append`: if a hole is the path `P` from `u₀` to `u₁`
followed by the path `R` from `w₀` to `w₁`, then `u₁w₀` and `u₀w₁` are the only edges between `P`
and `R`. -/
theorem IsHoleList.joinedAtEnds_of_append {P R : List V} {u₀ u₁ w₀ w₁ : V}
    (h : IsHoleList G (P ++ R)) (hP : IsPathFrom G P u₀ u₁) (hR : IsPathFrom G R w₀ w₁) :
    JoinedAtEnds G P u₁ u₀ R w₀ w₁ := by
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hi' : i < (P ++ R).length := by simp only [List.length_append]; omega
  have hj' : P.length + j < (P ++ R).length := by
    simp only [List.length_append, add_lt_add_iff_left]
    omega
  have hadj := h.adj_getElem_iff hi' hj'
  rw [List.getElem_append_left hi, List.getElem_append_right (by omega)] at hadj
  simp only [Nat.add_sub_cancel_left, List.length_append] at hadj
  rw [hadj, hP.getElem_eq_last_iff, hR.getElem_eq_first_iff, hP.getElem_eq_first_iff,
    hR.getElem_eq_last_iff]
  omega

/-- Let `p` be a path from `a` to `c` and `q` a path from `c` to `b`, sharing only `c`. If no vertex
of `p` other than `c` is adjacent to a vertex of `q` other than `c`, then `p ++ q.tail` is a path
from `a` to `b`. -/
theorem IsPathFrom.append_tail {p q : List V} {a b c : V} (hp : IsPathFrom G p a c)
    (hq : IsPathFrom G q c b) (hmeet : ∀ x, x ∈ p → x ∈ q → x = c)
    (hanti : ∀ x ∈ p, x ≠ c → ∀ y ∈ q, y ≠ c → ¬ G.Adj x y) : IsPathFrom G (p ++ q.tail) a b := by
  by_cases hq2 : 2 ≤ q.length
  · have h0 : q[0]'(by omega) = c := hq.getElem_zero
    have h01 : G.Adj c (q[1]'(by omega)) := h0 ▸ hq.isPathList.adj_succ (i := 0) hq2
    refine hp.append (hq.tail hq2) (fun x hx hxt => ?_) fun x hx y hy => ?_
    · have ⟨hxq, hxc⟩ := hq.mem_tail_iff.mp hxt
      exact hxc (hmeet x hx hxq)
    · have ⟨hyq, hyc⟩ := hq.mem_tail_iff.mp hy
      constructor
      · intro hadj
        obtain rfl : x = c := by_contra fun hxc => hanti x hx hxc y hyq hyc hadj
        exact ⟨rfl, hq.eq_of_adj_head hyq hadj (List.getElem_mem _) h01⟩
      · rintro ⟨rfl, rfl⟩
        exact h01
  · obtain rfl : c = b := by_contra fun h => hq2 (hq.two_le_length_of_ends_ne h)
    rw [hq.eq_singleton_of_self]
    simpa using hp

end PaperLib.PerfectGraph
