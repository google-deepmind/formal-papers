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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# Parts of a path

A nonempty contiguous part of an induced path is an induced path. If a path is cut into three parts
and the middle part is not empty, then there are no edges between the first and the last part. A
path can also be cut at a vertex or at an edge into two paths.

## Main results

* `IsPathList.of_infix`: contiguous parts of a path are paths
* `IsPathList.not_adj_of_append`: no edges between parts that are not next to each other
* `IsPathList.exists_eq_concat_of_adj`, `IsPathList.exists_eq_cons_of_adj`: a neighbour of a vertex
  `x` is just before `x` or just after `x`
* `IsPathList.exists_append_of_not_adj`: cutting a path between two nonadjacent vertices
* `IsPathFrom.of_append_cons`, `IsPathFrom.exists_append_of_mem_interior`: cutting a path at a
  vertex
* `IsPathFrom.last_notMem`, `IsPathFrom.first_notMem`: the ends of a path are not in its proper
  parts
* `IsPathFrom.exists_append_of_adj`: cutting a path at an edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {p l L M N : List V} {u v x y : V}

/-- A nonempty contiguous part of an induced path is an induced path. -/
theorem IsPathList.of_infix (h : IsPathList G p) (hl : l <:+: p) (hne : l ≠ []) :
    IsPathList G l := by
  obtain ⟨s, t, rfl⟩ := hl
  have h' := h.take (k := (s ++ l).length) (by
    rw [List.length_append]; have := List.length_pos_iff.mpr hne; omega)
  rw [List.take_left'  rfl] at h'
  simpa using h'.drop (k := s.length) (by
    rw [List.length_append]; have := List.length_pos_iff.mpr hne; omega)

/-- If an induced path is cut into three parts and the middle part is not empty, then there are no
edges between the first part and the last part. -/
theorem IsPathList.not_adj_of_append (h : IsPathList G (L ++ N ++ M)) (hN : N ≠ []) (hx : x ∈ L)
    (hy : y ∈ M) : ¬ G.Adj x y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hN := List.length_pos_iff.mpr hN
  have hi' : (L ++ N ++ M)[i]'(by simp only [List.length_append]; omega) = L[i] := by
    simp [List.getElem_append_left hi]
  have hj' : (L ++ N ++ M)[(L ++ N).length + j]'(by simp only [List.length_append]; omega) =
      M[j] := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    exact getElem_congr_idx (Nat.add_sub_cancel_left _ _)
  rw [← hi', ← hj', h.adj_iff, List.length_append]
  omega

/-- Two consecutive vertices of a path are adjacent. -/
theorem IsPathList.adj_of_append (h : IsPathList G (L ++ x :: y :: M)) : G.Adj x y := by
  simpa using IsPathList.adj_succ (h.of_infix (l := [x, y]) ⟨L, M, by simp⟩ (by simp)) (i := 0)
    (by simp)

/-- On a path `L, x, M`, a vertex of `L` that is adjacent to `x` is the last vertex of `L`. -/
theorem IsPathList.exists_eq_concat_of_adj (h : IsPathList G (L ++ x :: M)) (hy : y ∈ L)
    (hyx : G.Adj y x) : ∃ L', L = L' ++ [y] := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hy
  rcases eq_or_ne L₂ [] with rfl | hL₂
  · exact ⟨L₁, rfl⟩
  · have h' : IsPathList G ((L₁ ++ [y]) ++ L₂ ++ x :: M) := by simpa using h
    exact absurd hyx (h'.not_adj_of_append hL₂ (by simp) (by simp))

/-- On a path `L, x, M`, a vertex of `M` that is adjacent to `x` is the first vertex of `M`. -/
theorem IsPathList.exists_eq_cons_of_adj (h : IsPathList G (L ++ x :: M)) (hy : y ∈ M)
    (hxy : G.Adj x y) : ∃ M', M = y :: M' := by
  have h' : IsPathList G (M.reverse ++ x :: L.reverse) := by simpa using h.reverse
  obtain ⟨M', hM'⟩ := h'.exists_eq_concat_of_adj (List.mem_reverse.mpr hy) hxy.symm
  exact ⟨M'.reverse, by rw [← List.reverse_reverse M, hM']; simp⟩

/-- In an induced path, the last vertex of a nonempty part is adjacent to the next vertex. -/
theorem IsPathList.exists_adj_of_append (h : IsPathList G (L ++ x :: M)) (hL : L ≠ []) :
    ∃ y ∈ L, G.Adj x y := by
  obtain ⟨L, y, rfl⟩ := (List.eq_nil_or_concat' L).resolve_left hL
  refine ⟨y, by simp, ?_⟩
  have hyx : IsPathList G [y, x] := h.of_infix ⟨L, M, by simp⟩ (by simp)
  exact (hyx.adj_succ (i := 0) (by simp)).symm

/-- An induced path can be cut into three nonempty parts such that two given nonadjacent vertices
lie in the first and in the last part. -/
theorem IsPathList.exists_append_of_not_adj (h : IsPathList G p) (hx : x ∈ p) (hy : y ∈ p)
    (hne : x ≠ y) (hadj : ¬ G.Adj x y) :
    ∃ L N M, p = L ++ N ++ M ∧ N ≠ [] ∧ ((x ∈ L ∧ y ∈ M) ∨ (y ∈ L ∧ x ∈ M)) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨C, D, rfl⟩ := List.append_of_mem hy
    refine ⟨C ++ [y], D, x :: B, by simp, ?_, Or.inr (by simp)⟩
    rintro rfl
    obtain ⟨z, hz, hxz⟩ := (h.of_infix (l := [y] ++ x :: B) ⟨C, [], by simp⟩
      (by simp)).exists_adj_of_append (by simp)
    exact hadj (List.mem_singleton.mp hz ▸ hxz)
  · obtain ⟨C, D, rfl⟩ := List.append_of_mem ((List.mem_cons.mp hy).resolve_left hne.symm)
    refine ⟨A ++ [x], C, y :: D, by simp, ?_, Or.inl (by simp)⟩
    rintro rfl
    obtain ⟨z, hz, hyz⟩ := (h.of_infix (l := [x] ++ y :: D) ⟨A, [], by simp⟩
      (by simp)).exists_adj_of_append (by simp)
    exact hadj (List.mem_singleton.mp hz ▸ hyz.symm)

/-- A vertex `x` cuts a path into a path up to `x` and a path from `x`. -/
theorem IsPathFrom.of_append_cons (h : IsPathFrom G (L ++ x :: M) u v) :
    IsPathFrom G (L ++ [x]) u x ∧ IsPathFrom G (x :: M) x v := by
  have hu := h.head?_eq
  have hv := h.getLast?_eq
  exact ⟨⟨h.isPathList.of_infix ⟨[], M, by simp⟩ (by simp), by cases L <;> simpa using hu, by simp⟩,
    h.isPathList.of_infix ⟨L, [], by simp⟩ (by simp), rfl, by simpa using hv⟩

/-- An internal vertex `x` of a path from `u` to `v` cuts it into a path from `u` to `x` and a path
from `x` to `v`, and both are shorter than the whole path. -/
theorem IsPathFrom.exists_append_of_mem_interior (h : IsPathFrom G p u v) (hx : x ∈ interior p) :
    ∃ L M, p = L ++ x :: M ∧ L ≠ [] ∧ M ≠ [] ∧ IsPathFrom G (L ++ [x]) u x ∧
      IsPathFrom G (x :: M) x v := by
  obtain ⟨hxp, hxu, hxv⟩ := h.mem_interior_iff.mp hx
  obtain ⟨L, M, rfl⟩ := List.append_of_mem hxp
  refine ⟨L, M, rfl, ?_, ?_, h.of_append_cons⟩
  · rintro rfl
    exact hxu (Option.some_injective _ h.head?_eq)
  · rintro rfl
    exact hxv (by simpa using h.getLast?_eq)

/-- If a path has an internal vertex that is not before its vertex `x`, then `x` is not the last
vertex. -/
theorem IsPathFrom.ne_nil_of_mem_interior (h : IsPathFrom G (L ++ x :: M) u v)
    (hy : y ∈ interior (L ++ x :: M)) (hyL : y ∉ L) : M ≠ [] := by
  rintro rfl
  obtain ⟨hy, -, hyv⟩ := h.mem_interior_iff.mp hy
  have hxv : x = v := by simpa using h.getLast?_eq
  simp [hyL, hxv, hyv] at hy

/-- The last vertex of a path is not in a proper initial part. -/
theorem IsPathFrom.last_notMem (h : IsPathFrom G (L ++ x :: M) u v) (hM : M ≠ []) :
    v ∉ L ++ [x] := fun hv => by
  rw [List.append_cons] at h
  have hvM := h.getLast?_eq
  rw [List.getLast?_append_of_ne_nil _ hM] at hvM
  exact List.disjoint_of_nodup_append h.nodup hv (List.mem_of_getLast? hvM)

/-- If a path has an internal vertex that is not after its vertex `x`, then the first vertex of the
path is before `x`. -/
theorem IsPathFrom.first_notMem (h : IsPathFrom G (L ++ x :: M) u v)
    (hy : y ∈ interior (L ++ x :: M)) (hyM : y ∉ M) : u ∉ x :: M := by
  obtain ⟨hy, hyu, -⟩ := h.mem_interior_iff.mp hy
  cases L with
  | nil =>
    obtain rfl : x = u := by simpa using h.head?_eq
    exact ((List.mem_cons.mp hy).elim hyu hyM).elim
  | cons w L =>
    obtain rfl : w = u := by simpa using h.head?_eq
    exact fun hu => (List.nodup_cons.mp h.nodup).1 (List.mem_append_right L hu)

/-- An edge `xy` cuts a path into two paths. One of them ends in `x` or `y`, and the other one
starts in the other end of the edge. -/
theorem IsPathFrom.exists_append_of_adj (h : IsPathFrom G p u v) (hx : x ∈ p) (hy : y ∈ p)
    (hxy : G.Adj x y) : ∃ L M, p = L ++ M ∧ ((IsPathFrom G L u x ∧ IsPathFrom G M y v) ∨
      (IsPathFrom G L u y ∧ IsPathFrom G M x v)) := by
  obtain ⟨t, ht, hxy⟩ := h.isPathList.exists_index_of_adj hx hy hxy
  have h1 := h.take_succ (Nat.lt_of_succ_lt ht)
  have h2 := h.drop ht
  refine ⟨p.take (t + 1), p.drop (t + 1), (List.take_append_drop _ _).symm, ?_⟩
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h2⟩]

end PaperLib.PerfectGraph
