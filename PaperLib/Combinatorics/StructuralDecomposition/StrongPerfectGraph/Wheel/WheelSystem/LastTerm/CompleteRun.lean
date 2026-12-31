/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import Mathlib.Tactic.TypeStar

/-!
# An odd number of complete edges

The last step of the last-term theorem counts `Y`-complete edges on a path whose ends are not
`Y`-complete. A maximal run of `n + 1` consecutive `Y`-complete vertices has `n` such edges. So if
the number of `Y`-complete edges is odd, then some maximal run has an even number of vertices. If it
has two vertices, then the vertices before and after them are not `Y`-complete. Otherwise the run
contains four consecutive `Y`-complete vertices.

## Main results

* `IsPathFrom.exists_infix_of_odd_ncard`: four consecutive vertices of one of these two kinds

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y : Set V}

/-- Let `P` be a path whose last vertex is not `Y`-complete. Either `P` has consecutive vertices
`a, b, c, d` such that `b` and `c` are `Y`-complete, and either both or none of `a` and `d` are, or
the number of `Y`-complete edges of `P` is odd exactly when the first two vertices of `P` are
`Y`-complete and the third one is not. The proof adds the vertices of `P` one by one from the end.
-/
private theorem exists_infix_or_odd_ncard_iff {P : List V} {u v : V} (hP : IsPathFrom G P u v)
    (hv : ¬ VertexComplete G v Y) :
    (∃ a b c d, [a, b, c, d] <:+: P ∧ VertexComplete G b Y ∧ VertexComplete G c Y ∧
      (VertexComplete G a Y ↔ VertexComplete G d Y)) ∨
    (Odd (listCompleteEdges G Y P).ncard ↔ ∃ a b c M, P = a :: b :: c :: M ∧
      VertexComplete G a Y ∧ VertexComplete G b Y ∧ ¬ VertexComplete G c Y) := by
  induction P generalizing u with
  | nil => exact (hP.isPathList.ne_nil rfl).elim
  | cons a P ih =>
    rcases P with _ | ⟨b, P⟩
    · exact Or.inr (by simp [listCompleteEdges_eq_empty_of_unique (l := [a]) (a := a) (by simp)])
    have hbP := (hP.of_append_cons (L := [a])).2
    rcases ih hbP with ⟨a', b', c', d', hinf, h⟩ | ih
    · exact Or.inl ⟨a', b', c', d', hinf.trans (List.suffix_cons a _).isInfix, h⟩
    have hab : EdgeComplete G Y a b ↔ VertexComplete G a Y ∧ VertexComplete G b Y :=
      and_iff_right (IsPathList.adj_of_append (L := []) hP.isPathList)
    have hodd := hP.isPathList.even_ncard_listCompleteEdges_cons_cons (X := Y)
    rw [← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, ih, hab] at hodd
    rcases P with _ | ⟨c, _ | ⟨d, P⟩⟩
    · obtain rfl : b = v := by simpa using hP.getLast?_eq
      grind
    · obtain rfl : c = v := by simpa using hP.getLast?_eq
      grind
    by_cases h : VertexComplete G b Y ∧ VertexComplete G c Y ∧
        (VertexComplete G a Y ↔ VertexComplete G d Y)
    · exact Or.inl ⟨a, b, c, d, ⟨[], P, rfl⟩, h⟩
    · exact Or.inr (by grind)

/-- Let `P` be a path whose first and last vertices are not `Y`-complete. If `P` has an odd number
of `Y`-complete edges, then it has consecutive vertices `a, b, c, d` such that `b` and `c` are
`Y`-complete, and either both or none of `a` and `d` are. -/
theorem IsPathFrom.exists_infix_of_odd_ncard {P : List V} {u v : V} (hP : IsPathFrom G P u v)
    (hu : ¬ VertexComplete G u Y) (hv : ¬ VertexComplete G v Y)
    (hodd : Odd (listCompleteEdges G Y P).ncard) :
    ∃ a b c d, [a, b, c, d] <:+: P ∧ VertexComplete G b Y ∧ VertexComplete G c Y ∧
      (VertexComplete G a Y ↔ VertexComplete G d Y) :=
  (exists_infix_or_odd_ncard_iff hP hv).resolve_right fun h => by
    obtain ⟨a, b, c, M, rfl, ha, -⟩ := h.mp hodd
    obtain rfl : a = u := by simpa using hP.head?_eq
    exact hu ha

end PaperLib.PerfectGraph
