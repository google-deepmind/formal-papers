/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.TwoTriples
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OnlyTwoComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity
import Mathlib.Tactic.TypeStar

/-!
# The two sides of the rim

Let `(C, Y)` be a wheel in a Berge graph whose `Y`-complete rim edges are the edges at the rim
vertices `z` and `c`, as in `IsTwoTriples`. The vertices `z` and `c` split the rim into two sides.
Let `x` be a rim neighbour of `z` that is not adjacent to `c`. The side of `x` gives a path from `x`
to `c`. The number of its vertices is even, because the path without `c` has `Y`-complete ends and
no `Y`-complete edge.

This file also shows that every rim vertex other than `z` and `c` has opposite wheel parity to `z`.

## Main results

* `IsTwoTriples.exists_adj_not_adj`: some rim neighbour of `z` is not adjacent to `c`
* `IsTwoTriples.exists_path`: the path from `x` to `c`
* `IsTwoTriples.oppositeWheelParity`: the parity of the vertices other than `z` and `c`
* `IsTwoTriples.eq_of_vertexComplete_of_hole`: a hole that contains the edge `zx`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {z c : V}

namespace IsTwoTriples

/-- The vertices `z` and `c` play the same role. -/
theorem symm (h : IsTwoTriples G C Y z c) : IsTwoTriples G C Y c z where
  left_mem := h.right_mem
  right_mem := h.left_mem
  ne := h.ne.symm
  not_adj := fun hcz => h.not_adj hcz.symm
  vertexComplete_left := h.vertexComplete_right
  vertexComplete_right := h.vertexComplete_left
  vertexComplete_of_adj v hv hadj := h.vertexComplete_of_adj v hv hadj.symm
  eq_of_edgeComplete a ha b hb hab := by have := h.eq_of_edgeComplete a ha b hb hab; tauto

/-- The vertices `z` and `c` have at most one common rim neighbour, since a hole of length at least
five has no cycle of length four. -/
theorem eq_of_adj (h : IsTwoTriples G C Y z c) (hw : IsWheel G C Y) {a b : V} (ha : a ∈ C)
    (hb : b ∈ C) (hza : G.Adj z a) (hca : G.Adj c a) (hzb : G.Adj z b) (hcb : G.Adj c b) :
    a = b := by
  by_contra hab
  exact hw.isHoleList.no_four_cycle (Nat.le_of_succ_le hw.six_le_length) h.left_mem ha
    h.right_mem hb h.ne hab hza hca.symm hcb hzb.symm

/-- No edge between rim vertices other than `z` and `c` is `Y`-complete. -/
theorem not_edgeComplete (h : IsTwoTriples G C Y z c) {a b : V} (ha : a ∈ C ∧ a ≠ z ∧ a ≠ c)
    (hb : b ∈ C ∧ b ≠ z ∧ b ≠ c) : ¬ EdgeComplete G Y a b := fun hab => by
  have := h.eq_of_edgeComplete a ha.1 b hb.1 hab
  tauto

/-- Some rim neighbour of `z` is not adjacent to `c`. -/
theorem exists_adj_not_adj (h : IsTwoTriples G C Y z c) (hw : IsWheel G C Y) :
    ∃ x ∈ C, G.Adj z x ∧ ¬ G.Adj c x := by
  obtain ⟨x₀, x₁, hz⟩ := hw.isHoleList.exists_isRimNeighbours h.left_mem
  by_contra! hall
  exact hz.ne (h.eq_of_adj hw hz.left_mem hz.right_mem hz.adj_left
    (hall _ hz.left_mem hz.adj_left) hz.adj_right (hall _ hz.right_mem hz.adj_right))

/-- Let `(C, Y)` be a wheel in a Berge graph. Let `x` be a rim neighbour of `z` that is not adjacent
to `c`. Then some path `D` on the rim runs from `x` to `c`. It avoids `z`, the vertex `x` is its
only neighbour of `z`, and it has an even number of vertices, at least four. -/
theorem exists_path [Finite V] (h : IsTwoTriples G C Y z c) (hw : IsWheel G C Y) (hG : IsBerge G)
    {x : V} (hx : x ∈ C) (hzx : G.Adj z x) (hcx : ¬ G.Adj c x) :
    ∃ D, IsPathFrom G D x c ∧ Even D.length ∧ 4 ≤ D.length ∧ (∀ v ∈ D, v ∈ C ∧ v ≠ z) ∧
      ∀ v ∈ D, G.Adj z v ↔ v = x := by
  obtain ⟨x', hz⟩ := hw.isHoleList.exists_isRimNeighbours_of_adj h.left_mem hx hzx
  obtain ⟨q, hq, -, hqmem, hqz⟩ := hz.exists_path_avoiding hw.isHoleList
  -- The vertex `c` cuts the path `q` around the rim from `x` to the other rim neighbour `x'`.
  have hcx' : c ≠ x' := fun he => h.not_adj (he ▸ hz.adj_right)
  obtain ⟨L, M, rfl, hL, -, hD, hM⟩ := hq.exists_append_of_mem_interior
    (hq.mem_interior_iff.mpr ⟨(hqmem c).mpr ⟨h.right_mem, h.ne.symm⟩,
      fun he => h.not_adj (he ▸ hzx), hcx'⟩)
  have hDq : ∀ v ∈ L ++ [c], v ∈ L ++ c :: M := fun v hv => by
    rw [List.append_cons]
    exact List.mem_append_left M hv
  have hx'D : x' ∉ L ++ [c] := fun hx' => List.disjoint_of_nodup_append
    (List.append_cons L c M ▸ hq.nodup) hx'
    ((List.mem_cons.mp hM.ends_mem.2).resolve_left hcx'.symm)
  have hDz : ∀ v ∈ L ++ [c], G.Adj z v ↔ v = x := fun v hv => (hqz v (hDq v hv)).trans
    (or_iff_left fun hvx => hx'D (hvx ▸ hv))
  have hDC : ∀ v ∈ L ++ [c], v ∈ C ∧ v ≠ z := fun v hv => (hqmem v).mp (hDq v hv)
  have h3 := hD.three_le_length_of_not_adj (fun hxc => h.not_adj (hxc ▸ hzx))
    fun hxc => hcx hxc.symm
  -- The path `L` from `x` to the vertex `e` before `c` has no `Y`-complete edge.
  obtain ⟨e, hE, hcL, hce⟩ := hD.exists_of_concat hL
  have hLC : ∀ v ∈ L, v ∈ C ∧ v ≠ z ∧ v ≠ c := fun v hv =>
    have ⟨hvC, hvz⟩ := hDC v (List.mem_append_left _ hv)
    ⟨hvC, hvz, ne_of_mem_of_not_mem hv hcL⟩
  have heL := hE.ends_mem.2
  have hodd : ¬ Odd (pathLength L) := fun hodd => by
    obtain ⟨v, hv, hzv⟩ := exists_interior_adj_of_vertexComplete hG hw.anticonnected hE hodd
      (h.vertexComplete_of_adj x hx (Or.inl hzx))
      (h.vertexComplete_of_adj e (hLC e heL).1 (Or.inr ((hce e heL).mpr rfl)))
      (fun ⟨u, hu, v, hv, huv⟩ => h.not_edgeComplete (hLC u hu) (hLC v hv) huv)
      h.vertexComplete_left
    obtain ⟨hv, hvx, -⟩ := hE.mem_interior_iff.mp hv
    exact hvx ((hDz v (List.mem_append_left _ hv)).mp hzv)
  rw [List.length_append, List.length_singleton] at h3
  refine ⟨L ++ [c], hD, ?_, ?_, hDC, hDz⟩ <;>
    rw [List.length_append, List.length_singleton] <;>
    simp only [pathLength, Nat.odd_iff, Nat.even_iff] at hodd ⊢ <;> omega

/-- Let `(C, Y)` be a wheel in a Berge graph. Then every rim vertex other than `z` and `c` has
opposite wheel parity to `z`. Some path on the rim joins it to `z` and avoids `c`, and the first
edge of this path is its only `Y`-complete edge. -/
theorem oppositeWheelParity [Finite V] (h : IsTwoTriples G C Y z c) (hw : IsWheel G C Y)
    (hG : IsBerge G) {a : V} (ha : a ∈ C) (haz : a ≠ z) (hac : a ≠ c) :
    OppositeWheelParity G C Y z a := by
  have hC := hw.isHoleList
  obtain ⟨P, hP, hPC, hcP⟩ : ∃ P, IsPathFrom G P z a ∧ (∀ v ∈ P, v ∈ C) ∧ c ∉ P := by
    obtain ⟨P, hP, hPC⟩ := hC.exists_path_of_mem h.left_mem ha
    by_cases hc : c ∈ P
    · obtain ⟨Q, hQ, hmem, hPQ, -⟩ := hC.exists_complementary_path hP hPC haz.symm fun hza =>
        (hP.eq_or_eq_of_pathLength_one (hP.adj_ends_iff.mp hza) c hc).elim h.ne.symm hac.symm
      exact ⟨Q, hQ, fun v hv => (hmem v).mpr (Or.inr hv), fun hcQ =>
        (hPQ c hc hcQ).elim h.ne.symm hac.symm⟩
    · exact ⟨P, hP, hPC, hc⟩
  -- On `P`, only the edge from `z` to the next vertex `w` is `Y`-complete.
  obtain ⟨P, rfl⟩ := List.head?_eq_some_iff.mp hP.head?_eq
  obtain ⟨w, hP', hzP, hzw⟩ := hP.exists_of_cons (by
    rintro rfl
    exact haz.symm (by simpa using hP.getLast?_eq))
  obtain ⟨P, rfl⟩ := List.head?_eq_some_iff.mp hP'.head?_eq
  have hP'C : ∀ v ∈ w :: P, v ∈ C ∧ v ≠ z ∧ v ≠ c := fun v hv => ⟨hPC v (List.mem_cons_of_mem z hv),
    ne_of_mem_of_not_mem hv hzP, ne_of_mem_of_not_mem (List.mem_cons_of_mem z hv) hcP⟩
  have hzw := (hzw w List.mem_cons_self).mpr rfl
  have hzwY : EdgeComplete G Y z w := ⟨hzw, h.vertexComplete_left,
    h.vertexComplete_of_adj w (hP'C w List.mem_cons_self).1 (Or.inl hzw)⟩
  rw [hC.oppositeWheelParity_iff_odd (hw.even_ncard_listCompleteEdges hG) hP hPC,
    ← Nat.not_even_iff_odd, hP.isPathList.even_ncard_listCompleteEdges_cons_cons,
    listCompleteEdges_eq_empty fun u hu v hv => h.not_edgeComplete (hP'C u hu) (hP'C v hv)]
  simp [hzwY]

/-- Let `(C, Y)` be a wheel in a Berge graph. Let `x` be a rim neighbour of `z` that is not adjacent
to `c`. Let `H` be a hole of length at least six that contains `z` and `x`, but no other rim
neighbour of `z`. Suppose no vertex of `H` off the rim is in `Y` or is `Y`-complete. If there is no
odd wheel, then `z` and `x` are the only `Y`-complete vertices of `H`. Indeed, no `Y`-complete edge
of `H` other than `zx` contains `z` or `x`. -/
theorem eq_of_vertexComplete_of_hole [Finite V] (h : IsTwoTriples G C Y z c) (hw : IsWheel G C Y)
    (hG : IsBerge G) (hodd : ¬ ∃ C' Y', IsOddWheel G C' Y') {x : V} (hx : x ∈ C)
    (hzx : G.Adj z x) (hcx : ¬ G.Adj c x) {H : List V} (hH : IsHoleList G H) (h6 : 6 ≤ H.length)
    (hzH : z ∈ H) (hxH : x ∈ H) (hzn : ∀ w ∈ H, w ∈ C → G.Adj z w → w = x)
    (hHY : ∀ w ∈ H, w ∉ C → w ∉ Y ∧ ¬ VertexComplete G w Y) :
    ∀ w ∈ H, VertexComplete G w Y → w = z ∨ w = x := by
  have hxY := h.vertexComplete_of_adj x hx (Or.inl hzx)
  have hHC : ∀ w ∈ H, VertexComplete G w Y → w ∈ C := fun w hw hwY =>
    by_contra fun hwC => (hHY w hw hwC).2 hwY
  refine only_two_complete hG hodd hH h6 hw.anticonnected (fun w hwH hwY => ?_) hzH hxH
    hzx h.vertexComplete_left hxY fun w hw hadj hwY => ?_
  · by_cases hwC : w ∈ C
    exacts [hw.notMem w hwC hwY, (hHY w hwH hwC).1 hwY]
  · have hwC := hHC w hw hwY
    rcases hadj with hadj | hadj
    · exact Or.inr (hzn w hw hwC hadj.symm)
    · rcases h.eq_of_edgeComplete w hwC x hx ⟨hadj, hwY, hxY⟩ with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, (hcx hadj).elim, (G.irrefl hzx).elim, (h.not_adj hzx).elim]

end IsTwoTriples

end PaperLib.PerfectGraph
