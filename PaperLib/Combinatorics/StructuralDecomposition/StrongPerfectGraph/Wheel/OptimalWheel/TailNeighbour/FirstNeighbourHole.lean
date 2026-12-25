/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.TailSegment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.CompleteHoleEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.NextTerm
import Mathlib.Tactic.TypeStar

/-!
# The hole through the first neighbour of the next term

Let `z-y-u-w` be the first part of a tail, as in `IsTailSegment`, and let `q = x_{t+1}` be the next
term of the wheel system. Suppose `u` has an odd number of vertices, so `q` has a neighbour in `u`.
Then the part of `z-y-u` up to the first neighbour of `q` forms a hole with `q`. If no vertex of `u`
is `X`-complete, then `z` and `y` are the only `X`-complete vertices of this hole. So `X` contains a
hat or a leap for it, and both are impossible. Together with the previous files this shows that `w`
or `q` is adjacent to every `Y`-complete vertex of `A`.

## Main results

* `IsTailSegment.adj_last_or_adj_next`: one of `w` and `q` is adjacent to every `Y`-complete vertex
  of `A`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

namespace IsTailSegment

variable {V : Type*} [Finite V] {G : SimpleGraph V} {Y A X : Set V} {z y q w : V} {u : List V}

omit [Finite V] in
/-- Suppose `q` has a neighbour in `u`, but is not adjacent to the first vertex `u₁` of `u`. Let `l`
be the part of `u` up to the first neighbour of `q`. Then `q-z-y-l` is a hole of length at least
six. -/
private theorem exists_hole {u₁ : V} (h : IsTailSegment G Y A X z y q (u₁ :: u) w) (hG : IsBerge G)
    (hq : ∃ v ∈ u₁ :: u, G.Adj q v) (hqu₁ : ¬ G.Adj q u₁) :
    ∃ l ⊆ u₁ :: u, u₁ ∈ l ∧ IsHoleList G (q :: z :: y :: l) ∧ 6 ≤ (q :: z :: y :: l).length := by
  obtain ⟨l, v, r, hul, hqv, hl⟩ := exists_split_first hq
  obtain - | ⟨u₂, l⟩ := l
  · obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp hul
    exact (hqu₁ hqv).elim
  obtain ⟨rfl, rfl⟩ : u₁ = u₂ ∧ u = l ++ v :: r := List.cons_eq_cons.mp hul
  have hP : IsPathFrom G (z :: y :: u₁ :: l ++ [v]) z v :=
    (IsPathFrom.of_append_cons (M := r ++ [w]) (by simpa using h.isPathFrom)).1
  have hmem : ∀ x ∈ z :: y :: u₁ :: l ++ [v], x = z ∨ x = y ∨ x ∈ u₁ :: l ++ [v] := by simp
  have hsub : u₁ :: l ++ [v] ⊆ u₁ :: (l ++ v :: r) := by simp
  have hH : IsHoleList G (q :: (z :: y :: u₁ :: l ++ [v])) := by
    refine hP.isHoleList_cons (by simp [pathLength]) h.adj_start_next.symm hqv
      (fun hx => ?_) fun x hx hqx => ?_
    · rcases hmem q hx with hx | hx | hx
      exacts [h.adj_start_next.ne hx.symm, h.second_ne_next hx.symm, h.next_notMem (hsub hx)]
    · obtain ⟨hx, hxz, hxv⟩ := hP.mem_interior_iff.mp hx
      rcases (hmem x hx).resolve_left hxz with rfl | hx
      · exact h.not_adj_second q (Or.inr rfl) hqx.symm
      · exact hl x ((List.mem_append.mp hx).resolve_right fun hx => hxv (List.mem_singleton.mp hx))
          hqx
  refine ⟨u₁ :: l ++ [v], hsub, by simp, hH, ?_⟩
  obtain ⟨m, hm⟩ := hG.even_of_isHoleList hH
  simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at hm ⊢
  omega

/-- If `u` has an odd number of vertices, then some vertex of `u` is `X`-complete. Suppose not. Then
the first vertex of `u` is not adjacent to `q`, so there is a hole of length at least six through
`q`, `z`, `y` and the part of `u` up to the first neighbour of `q`. Its only `X`-complete vertices
are `z` and `y`, and no other vertex of the hole is `Y`-complete. In the connected set of `A`, `u`,
`w` and `q`, the vertex `z` is only adjacent to `q`, and `y` is only adjacent to the first vertex of
`u`. This contradicts `false_of_complete_hole_edge`. -/
private theorem exists_vertexComplete (h : IsTailSegment G Y A X z y q u w) (hG : InF8 G)
    (hu : Odd u.length) : ∃ v ∈ u, VertexComplete G v X := by
  by_contra! hX
  obtain ⟨u₁, u, rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hu.pos)
  have hqu₁ : ¬ G.Adj q u₁ := fun hq => hX u₁ (by simp) (h.vertexComplete_head hG hq)
  have hyq := h.not_adj_second q (Or.inr rfl)
  obtain ⟨l, hlu, hu₁l, hH, h6⟩ := h.exists_hole hG.isBerge (h.exists_adj_next hG hu) hqu₁
  have hzu : ∀ v ∈ u₁ :: u ++ [w], z ≠ v ∧ ¬ G.Adj z v := fun v hv => h.start_ne_and_not_adj hv
  have hHX : ∀ v ∈ q :: z :: y :: l, v ∉ X := fun v hv hvX => by
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hv
    · exact hyq (h.vertexComplete_second v hvX)
    · exact G.irrefl (h.vertexComplete_start_left v hvX)
    · exact G.irrefl (h.vertexComplete_second v hvX)
    · exact (hzu v (List.mem_append_left _ (hlu hv))).2 (h.vertexComplete_start_left v hvX)
  have hother : ∀ v ∈ q :: z :: y :: l, v ≠ z → v ≠ y →
      ¬ VertexComplete G v X ∧ ¬ VertexComplete G v Y := fun v hv hvz hvy => by
    obtain rfl | hv : v = q ∨ v ∈ l := by simpa [hvz, hvy] using hv
    · exact ⟨h.not_vertexComplete_next, h.not_vertexComplete_next_right hG hu⟩
    · exact ⟨hX v (hlu hv), h.not_vertexComplete_hub v
        (List.mem_cons_of_mem _ (List.mem_append_left _ (hlu hv)))⟩
  -- The set `B` of `A`, `u`, `w` and `q` is connected.
  obtain ⟨a, ha, hwa⟩ := h.exists_adj_last
  obtain ⟨a', ha', hqa'⟩ := h.exists_adj q (Or.inr rfl)
  have hB : ConnectedSet G (A ∪ {v | v ∈ u₁ :: u ++ [w]} ∪ {q}) :=
    ConnectedSet.union_singleton (h.connectedSet.union
      (IsPathList.connectedSet_setOf_mem
        (h.isPathFrom_second.isPathList.tail (by simp)))
      (Or.inr ⟨a, ha, w, by simp, hwa.symm⟩)) ⟨a', Or.inl ha', hqa'⟩
  refine false_of_complete_hole_edge hG.toInF7 hH h6 h.anticonnected_left h.anticonnected_right
    h.isCompleteBetween hHX (by simp) (by simp) h.adj_start_second h.vertexComplete_start_left
    h.vertexComplete_second hother hB
    (fun v hv => (h.exists_adj v (Or.inl hv)).imp fun _ hb => ⟨Or.inl (Or.inl hb.1), hb.2⟩)
    (u' := q) (v' := u₁) ?_ ?_ ⟨Or.inr rfl, by simp, h.second_ne_next.symm⟩
    ⟨Or.inl (Or.inr (by simp)), by simp [hu₁l], (hzu u₁ (by simp)).1.symm⟩
    (fun he => h.next_notMem (by simp [he])) hqu₁
  · refine fun v hv => ⟨fun hzv => ?_, fun hv => hv ▸ h.adj_start_next⟩
    rcases hv with (hv | hv) | hv
    exacts [(h.not_adj_start v hv hzv).elim, ((hzu v hv).2 hzv).elim, hv]
  · refine fun v hv => ⟨fun hyv => ?_, fun hv => (h.adj_second_iff (by simp [hv])).mpr hv⟩
    rcases hv with (hv | hv) | rfl
    exacts [(h.not_adj_second v (Or.inl hv) hyv).elim, (h.adj_second_iff hv).mp hyv, (hyq hyv).elim]

/-- In a graph of the class `F₈`, every `Y`-complete vertex of `A` is adjacent to `w`, or every such
vertex is adjacent to `q`. In the second case we may also suppose that `q` is not `Y`-complete. -/
theorem adj_last_or_adj_next (h : IsTailSegment G Y A X z y q u w) (hG : InF8 G) :
    (∀ a ∈ A, VertexComplete G a Y → G.Adj w a) ∨
      ¬ VertexComplete G q Y ∧ ∀ a ∈ A, VertexComplete G a Y → G.Adj q a :=
  (h.adj_last_or_odd_length hG).imp_right fun hu => ⟨h.not_vertexComplete_next_right hG hu,
    h.adj_next_of_vertexComplete hG hu (h.exists_vertexComplete hG hu)⟩

end IsTailSegment

end PaperLib.PerfectGraph
