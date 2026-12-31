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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import Mathlib.Tactic.TypeStar

/-!
# Deleting a vertex or an edge from a hole leaves a path

Let `c` be a hole. This file shows that deleting any vertex `z` leaves a path between the two
neighbours of `z`. If the list starts with `z`, this path is `c.tail`. Deleting the two ends of an
edge `ab` also leaves a path, from the other neighbour of `b` to the other neighbour of `a`.

## Main results

* `IsHoleList.isPathFrom_tail`: deleting the first vertex of the list
* `IsHoleList.exists_path_minus_vertex`: deleting any vertex
* `IsHoleList.exists_path_minus_vertex_to`, `IsHoleList.exists_path_minus_vertex_of_ne`: the same
  with one or both ends of the path named
* `IsHoleList.exists_path_minus_edge`: deleting the two ends of an edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {K : SimpleGraph W} {c : List W}

/-- A hole with its first vertex deleted is a path from the second vertex to the last vertex. -/
theorem IsHoleList.isPathFrom_tail (hc : IsHoleList K c) :
    IsPathFrom K c.tail (c[1]'(by have := hc.four_le_length; omega))
      (c[c.length - 1]'(by have := hc.four_le_length; omega)) := by
  have hlen := hc.four_le_length
  have hlt : c.tail.length + 1 = c.length := by rw [List.length_tail]; omega
  refine ⟨hc.isPathList_of_infix (List.tail_suffix c).isInfix
    (List.ne_nil_of_length_pos (by omega)) (by omega), ?_, ?_⟩
  · rw [List.head?_tail, List.getElem?_eq_getElem]
  · rw [List.getLast?_tail, ite_eq_right (by omega), List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem]

/-- Deleting a vertex `z` from a hole leaves a path. The only neighbours of `z` on this path are its
two ends. -/
theorem IsHoleList.exists_path_minus_vertex (hc : IsHoleList K c) {z : W} (hz : z ∈ c) :
    ∃ (q : List W) (a b : W), IsPathFrom K q a b ∧ q.length + 1 = c.length ∧
      (∀ w, w ∈ q ↔ w ∈ c ∧ w ≠ z) ∧ ∀ w ∈ q, K.Adj z w ↔ w = a ∨ w = b := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hz
  have hd := hc.rotate r
  have hlen := hd.four_le_length
  have hhead : (c.rotate r).head? = some c[r] := by
    rw [List.head?_rotate hr, List.getElem?_eq_getElem hr]
  have h0 := getElem_zero_of_head? hhead (by omega)
  refine ⟨_, _, _, hd.isPathFrom_tail, ?_, fun w => ?_, fun w hw => ?_⟩
  · rw [List.length_tail, ← List.length_rotate c r]
    omega
  · rw [mem_tail_iff_of_nodup hd.nodup hhead, List.mem_rotate]
  · obtain ⟨hw, hne⟩ := (mem_tail_iff_of_nodup hd.nodup hhead).mp hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hne h0
    rw [← h0, hd.adj_getElem_iff _ hi, hd.nodup.getElem_inj_iff, hd.nodup.getElem_inj_iff]
    omega

/-- Let `b` be a neighbour of a vertex `z` on a hole. Then deleting `z` leaves a path that ends at
`b`. The only neighbours of `z` on this path are its two ends. -/
theorem IsHoleList.exists_path_minus_vertex_to (hc : IsHoleList K c) {z b : W} (hz : z ∈ c)
    (hb : b ∈ c) (hzb : K.Adj z b) :
    ∃ (q : List W) (a : W), IsPathFrom K q a b ∧ q.length + 1 = c.length ∧
      (∀ w, w ∈ q ↔ w ∈ c ∧ w ≠ z) ∧ ∀ w ∈ q, K.Adj z w ↔ w = a ∨ w = b := by
  obtain ⟨q, a, b', hq, hqlen, hmem, hadj⟩ := hc.exists_path_minus_vertex hz
  rcases (hadj b ((hmem b).mpr ⟨hb, hzb.ne'⟩)).mp hzb with rfl | rfl
  · exact ⟨q.reverse, b', hq.reverse, by rw [List.length_reverse, hqlen],
      fun w => List.mem_reverse.trans (hmem w),
      fun w hw => (hadj w (List.mem_reverse.mp hw)).trans or_comm⟩
  · exact ⟨q, a, hq, hqlen, hmem, hadj⟩

/-- Let `a` and `b` be the two neighbours of a vertex `z` on a hole. Then deleting `z` leaves a path
from `a` to `b`, on which `z` has no other neighbours. -/
theorem IsHoleList.exists_path_minus_vertex_of_ne (hc : IsHoleList K c) {z a b : W} (hz : z ∈ c)
    (ha : a ∈ c) (hb : b ∈ c) (hab : a ≠ b) (hza : K.Adj z a) (hzb : K.Adj z b) :
    ∃ q : List W, IsPathFrom K q a b ∧ q.length + 1 = c.length ∧
      (∀ w, w ∈ q ↔ w ∈ c ∧ w ≠ z) ∧ ∀ w ∈ q, K.Adj z w ↔ w = a ∨ w = b := by
  obtain ⟨q, a', hq, hqlen, hmem, hadj⟩ := hc.exists_path_minus_vertex_to hz hb hzb
  obtain rfl := ((hadj a ((hmem a).mpr ⟨ha, hza.ne'⟩)).mp hza).resolve_right hab
  exact ⟨q, hq, hqlen, hmem, hadj⟩

/-- Let `ab` be an edge of a hole. Then deleting `a` and `b` leaves a path from a vertex `u` to a
vertex `v`. On this path `u` is the only neighbour of `a`, and `v` is the only neighbour of `b`. -/
theorem IsHoleList.exists_path_minus_edge (hc : IsHoleList K c) {a b : W} (ha : a ∈ c) (hb : b ∈ c)
    (hab : K.Adj a b) :
    ∃ (q : List W) (u v : W), IsPathFrom K q u v ∧ q.length + 2 = c.length ∧
      (∀ w, w ∈ q ↔ w ∈ c ∧ w ≠ a ∧ w ≠ b) ∧ (∀ w ∈ q, K.Adj a w ↔ w = u) ∧
        ∀ w ∈ q, K.Adj b w ↔ w = v := by
  obtain ⟨q, v, hq, hqlen, hmem, hadj⟩ := hc.exists_path_minus_vertex_to hb ha hab.symm
  have hlen := hc.four_le_length
  have hq2 : 2 ≤ q.reverse.length := by
    rw [List.length_reverse]
    omega
  have hq := hq.reverse
  have hmem' : ∀ w, w ∈ q.reverse.tail ↔ w ∈ q ∧ w ≠ a := fun w => by
    rw [hq.mem_tail_iff, List.mem_reverse]
  refine ⟨q.reverse.tail, _, v, hq.tail hq2, ?_, fun w => ?_, fun w hw => ?_,
    fun w hw => ?_⟩
  · rw [List.length_tail, List.length_reverse]
    omega
  · rw [hmem', hmem, and_right_comm, and_assoc]
  · exact ⟨fun h => hq.eq_of_adj_head (List.mem_of_mem_tail hw) h (List.getElem_mem _)
      (hq.adj_second hq2), fun h => h ▸ hq.adj_second hq2⟩
  · rw [hadj w ((hmem' w).mp hw).1, or_iff_left ((hmem' w).mp hw).2]

end PaperLib.PerfectGraph
