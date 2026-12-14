/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import Mathlib.Tactic.TypeStar

/-!
# Small facts about tracks as lists

This file collects small facts about tracks stored as lists. It covers reading the first and last
vertices, tracks in `H` with some edges deleted, and appending one vertex to a list.

## Main results

* `edge_not_mem_of_delete`: no edge of a track of `H` minus `X` lies in `X`
* `first_edge_concat`: the first edge of a list with one vertex appended

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- If the head of `R` is `a`, then the first entry of `R` is `a`. -/
theorem getElem_zero_eq_of_head?_eq_some {R : List W} {a : W} (h : R.head? = some a)
    (hne : 0 < R.length) : R[0]'hne = a := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hne] at h
  exact Option.some_injective _ h

/-- If the last element of `R` is `b`, then the entry of `R` at position `R.length - 1` is `b`. -/
theorem getElem_length_sub_one_eq_of_getLast?_eq_some {R : List W} {b : W} (h : R.getLast? = some b)
    (hne : 0 < R.length) : R[R.length - 1]'(by omega) = b := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
  exact Option.some_injective _ h

/-- A track of `H \ X` is a track of `H`. -/
private theorem isTrackList_of_delete {H : SimpleGraph W} {X : Set (Sym2 W)} {R : List W}
    (h : IsTrackList (H.deleteEdges X) R) : IsTrackList H R :=
  ⟨h.1, h.2.1, fun i hi => (SimpleGraph.deleteEdges_adj.mp (h.2.2 i hi)).1⟩

/-- A track of `H` with the edges of `X` deleted is a track of `H`. -/
theorem isTrackFrom_of_delete {H : SimpleGraph W} {X : Set (Sym2 W)} {R : List W} {a b : W}
    (h : IsTrackFrom (H.deleteEdges X) R a b) : IsTrackFrom H R a b :=
  ⟨isTrackList_of_delete h.1, h.2.1, h.2.2⟩

/-- No edge of a track of `H \ X` is in `X`. -/
theorem edge_not_mem_of_delete {H : SimpleGraph W} {X : Set (Sym2 W)} {R : List W}
    (h : IsTrackList (H.deleteEdges X) R) {n : ℕ} (hn : n + 1 < R.length) :
    s(R[n], R[n + 1]) ∉ X :=
  (SimpleGraph.deleteEdges_adj.mp (h.2.2 n hn)).2

/-- Consecutive entries of a list form an edge in `trackEdges`. -/
private theorem mem_trackEdges_of_index {R : List W} {n : ℕ} (hn : n + 1 < R.length) :
    s(R[n], R[n + 1]) ∈ trackEdges R := ⟨n, hn, rfl⟩

/-- The last edge of `R ++ [y]`. -/
theorem last_edge_mem_concat {R : List W} (hne : 0 < R.length) (y : W) :
    s(R[R.length - 1]'(by omega), y) ∈ trackEdges (R ++ [y]) := by
  refine ⟨R.length - 1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      ?_⟩
  have h1 : (R ++ [y])[R.length -
      1]'(by simp only [List.length_append, List.length_cons, List.length_nil]; omega) =
      R[R.length - 1]'(by omega) :=
    List.getElem_append_left (by omega)
  have h2 : (R ++ [y])[R.length - 1 +
      1]'(by simp only [List.length_append, List.length_cons, List.length_nil]; omega) = y := by
    rw [List.getElem_append_right (by omega)]
    simp
  rw [h1, h2]

/-- The first edge of `R ++ [y]` when `R` has at least two vertices. -/
theorem first_edge_concat {R : List W} (hne : 2 ≤ R.length) (y : W) :
    s((R ++ [y])[0]'(by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
        (R ++ [y])[1]'(by simp only [List.length_append, List.length_cons, List.length_nil]; omega))
      = s(R[0]'(by omega), R[1]'(by omega)) := by
  rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]

/-- A vertex lies on `R ++ [y]` exactly when it lies on `R` or equals `y`. -/
theorem mem_concat_iff {R : List W} {y z : W} : z ∈ R ++ [y] ↔ z ∈ R ∨ z = y := by
  simp

end PaperLib.PerfectGraph
