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
import Mathlib.Tactic.TypeStar

/-!
# Deleting one vertex from a hole leaves a path

Let `c` be a hole of length at least five, listed so that the deleted vertex `v` comes first. This
file shows that `c.tail` is a path between the two neighbours of `v`, which are distinct and
nonadjacent, and describes its vertices, length and interior. It is used in the proof that a minimum
imperfect graph has no balanced skew partition.

## Main results

* `isPathFrom_tail_of_isHoleList`: the rest of the hole is a path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {K : SimpleGraph W} {c : List W}

/-- The cyclic successor `(i + 1) % n` of an index `i < n`, with the `%` eliminated
so that `omega` can finish the index bookkeeping. -/
private theorem succ_mod {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
  by_cases h : i + 1 = n
  · simp [h]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

/-- Rewriting the index of a `getElem`. -/
private theorem getElem_congr_idx (l : List W) {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (h : a = b) : (l[a]'ha) = (l[b]'hb) := by
  subst h; rfl

/-- On a hole of length at least five, the two neighbours of the first vertex, namely the second
and the last vertex, are distinct. -/
theorem hole_getElem_one_ne_last (hc : IsHoleList K c) (hlen : 5 ≤ c.length) :
    ((c)[1]'(by omega)) ≠ ((c)[c.length - 1]'(by omega)) := by
  exact hole_ne_of_ne_index hc (by omega) (by omega) (by omega)

/-- On a hole of length at least five, the two neighbours of the first vertex, namely the second
and the last vertex, are not adjacent. For length four they would be adjacent. -/
theorem hole_not_adj_getElem_one_last (hc : IsHoleList K c) (hlen : 5 ≤ c.length) :
    ¬ K.Adj ((c)[1]'(by omega)) ((c)[c.length - 1]'(by omega)) := by
  refine hole_not_adj_of_gap hc (by omega) (by omega) ?_ ?_
  · rw [succ_mod (show (1 : ℕ) < c.length by omega)]
    split_ifs <;> omega
  · rw [succ_mod (show c.length - 1 < c.length by omega)]
    split_ifs <;> omega

/-- On a hole of length at least five, the neighbours of the first vertex on the hole are exactly
the second and the last vertex. -/
theorem hole_adj_head_iff (hc : IsHoleList K c) (hlen : 5 ≤ c.length)
    {i : ℕ} (hi : i < c.length) :
    K.Adj ((c)[0]'(by omega)) ((c)[i]'hi) ↔ (i = 1 ∨ i = c.length - 1) := by
  rw [hc.adj_iff (show 0 < c.length by omega) hi,
    succ_mod (show (0 : ℕ) < c.length by omega), succ_mod hi]
  split_ifs <;> simp_all <;> omega

/-- A hole of length at least five with its first vertex deleted is a path from the second vertex
to the last vertex. -/
theorem isPathFrom_tail_of_isHoleList (hc : IsHoleList K c) (hlen : 5 ≤ c.length) :
    IsPathFrom K c.tail ((c)[1]'(by omega)) ((c)[c.length - 1]'(by omega)) := by
  have htl : c.tail.length = c.length - 1 := by simp
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    have h0 : c.tail.length = 0 := by rw [h]; rfl
    omega
  · exact List.Nodup.sublist (List.tail_sublist c) hc.nodup
  · intro i j hi hj
    have hi' : i + 1 < c.length := by omega
    have hj' : j + 1 < c.length := by omega
    simp only [List.getElem_tail]
    rw [hc.adj_iff hi' hj', succ_mod hi', succ_mod hj']
    split_ifs <;> simp_all <;> omega
  · rw [← List.drop_one, List.head?_drop,
      List.getElem?_eq_getElem (show (1 : ℕ) < c.length by omega)]
  · rw [← List.drop_one, List.getLast?_drop, ite_eq_right (by omega),
      List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show c.length - 1 < c.length by omega)]

/-- Deleting the first vertex of a list of `k` vertices leaves a list of path length `k - 2`. -/
theorem pathLength_tail (c : List W) : pathLength c.tail = c.length - 2 := by
  simp only [pathLength, List.length_tail]
  omega

/-- The vertices of the hole with its first vertex deleted are the other vertices of the hole. -/
theorem hole_mem_tail_iff (hc : IsHoleList K c) (hlen : 5 ≤ c.length) (u : W) :
    u ∈ c.tail ↔ (u ∈ c ∧ u ≠ ((c)[0]'(by omega))) := by
  have htl : c.tail.length = c.length - 1 := by simp
  constructor
  · intro hu
    refine ⟨List.mem_of_mem_tail hu, ?_⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hu
    rw [← hget, List.getElem_tail]
    exact hole_ne_of_ne_index hc (by omega) (by omega) (by omega)
  · rintro ⟨hu, hne⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hu
    have hi0 : i ≠ 0 := by rintro rfl; exact hne hget.symm
    have hmem : (c.tail[i - 1]'(by omega)) = u :=
      (List.getElem_tail _).trans ((getElem_congr_idx c _ hi (by omega)).trans hget)
    exact hmem ▸ List.getElem_mem _

/-- The interior of the hole with its first vertex deleted consists of the vertices of the hole
other than the first vertex and its two neighbours, the second and the last vertex. -/
theorem hole_mem_interior_tail_iff (hc : IsHoleList K c) (hlen : 5 ≤ c.length) (u : W) :
    u ∈ interior c.tail ↔
      (u ∈ c ∧ u ≠ ((c)[0]'(by omega)) ∧ u ≠ ((c)[1]'(by omega)) ∧
        u ≠ ((c)[c.length - 1]'(by omega))) := by
  rw [mem_interior_iff_of_pathFrom (isPathFrom_tail_of_isHoleList hc hlen),
    hole_mem_tail_iff hc hlen u, and_assoc]

private theorem getElem_one_mem_interior_tail (hc : IsHoleList K c) (hlen : 5 ≤ c.length) :
    (c.tail[1]'(by simp only [List.length_tail]; omega)) ∈ interior c.tail := by
  have htl : c.tail.length = c.length - 1 := by simp
  exact getElem_mem_interior (isPathFrom_tail_of_isHoleList hc hlen).1 _ (by omega) (by omega)

/-- **(f), second half** The entry next to the second end of the deleted hole is an
interior vertex. -/
private theorem getElem_sub_two_mem_interior_tail (hc : IsHoleList K c) (hlen : 5 ≤ c.length) :
    (c.tail[c.tail.length - 2]'(by simp only [List.length_tail]; omega)) ∈
      interior c.tail := by
  have htl : c.tail.length = c.length - 1 := by simp
  exact getElem_mem_interior (isPathFrom_tail_of_isHoleList hc hlen).1 _ (by omega) (by omega)

end PaperLib.PerfectGraph
