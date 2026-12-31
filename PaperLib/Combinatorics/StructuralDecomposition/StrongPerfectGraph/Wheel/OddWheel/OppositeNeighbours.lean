/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteTriple
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Spokes.ConsecutiveNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import Mathlib.Tactic.TypeStar

/-!
# Rim neighbours of opposite wheel parity

Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `v` be a vertex off `C` and `Y` that
is not `Y`-complete. Suppose that `v` has neighbours `a` and `b` on `C` of opposite wheel parity.
This file shows that every path of `C` between `a` and `b` has a `(Y ∪ {v})`-complete edge, and that
one of three outcomes holds. Either `v` has only two neighbours on `C`, and these are adjacent and
`Y`-complete. Or some three consecutive vertices of `C` are `(Y ∪ {v})`-complete, and all other
neighbours of `v` on `C` have the wheel parity of the first of them. Or `(C, Y ∪ {v})` is a wheel.

The first part follows by induction on the length of the path, since two consecutive neighbours of
`v` of opposite wheel parity are adjacent. For the second part, suppose that `(C, Y ∪ {v})` is not a
wheel. Then any two `(Y ∪ {v})`-complete edges of `C` have a common end. Let `xy` be such an edge,
and let `w` be a third neighbour of `v`. By symmetry `w` and `x` have opposite wheel parity. So the
path of `C` between them that avoids `y` has a `(Y ∪ {v})`-complete edge, and this edge contains
`x`. The same argument for any other neighbour of `v` gives the second outcome.

## Main results

* `IsWheel.exists_completeEdge_of_opposite`: every path between `a` and `b` has such an edge
* `rim_neighbours_of_opposite_parity`: this fact and the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {C P : List V} {Y : Set V}
  {a b v w x y z : V}

/-- Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `v` be a vertex off the wheel that
is not `Y`-complete. If `a` and `b` are neighbours of `v` on `C` of opposite wheel parity, then
every path of `C` between `a` and `b` has a `(Y ∪ {v})`-complete edge. -/
theorem IsWheel.exists_completeEdge_of_opposite (hw : IsWheel G C Y) (hG : InF6 G)
    (h : SeesOppositeParity G C Y v a b) (hP : IsPathFrom G P a b) (hPC : ∀ x ∈ P, x ∈ C) :
    ∃ x ∈ P, ∃ y ∈ P, EdgeComplete G (Y ∪ {v}) x y := by
  obtain ⟨π, hπ⟩ := hw.exists_parity_colouring hG.isBerge
  induction hn : P.length using Nat.strong_induction_on generalizing P a b with
  | _ n ih =>
    subst hn
    obtain ⟨haP, hbP⟩ := hP.ends_mem
    have hopp := (hπ.opposite_iff hw.isHoleList h.left_mem h.right_mem).mp h.toOppositeWheelParity
    by_cases hint : ∀ x ∈ interior P, ¬ G.Adj v x
    · have hadj := hw.adj_of_opposite_of_path hG h hP hPC hint
      have hY := (hπ.edge_iff a h.left_mem b h.right_mem hadj).mp hopp
      exact ⟨a, haP, b, hbP, hadj, vertexComplete_union_singleton.mpr ⟨hY.2.1, h.adj_left.symm⟩,
        vertexComplete_union_singleton.mpr ⟨hY.2.2, h.adj_right.symm⟩⟩
    · -- a neighbour `x` of `v` inside `P` has opposite parity to `a` or to `b`
      push Not at hint
      obtain ⟨x, hx, hvx⟩ := hint
      obtain ⟨L, M, rfl, hL0, hM0, hL, hM⟩ := hP.exists_append_of_mem_interior hx
      have hLsub : ∀ y ∈ L ++ [x], y ∈ L ++ x :: M := by simp; tauto
      have hMsub : ∀ y ∈ x :: M, y ∈ L ++ x :: M := fun y hy => List.mem_append_right L hy
      have hxC := hPC x (interior_subset hx)
      have hor : OppositeWheelParity G C Y a x ∨ OppositeWheelParity G C Y x b := by
        rw [hπ.opposite_iff hw.isHoleList h.left_mem hxC,
          hπ.opposite_iff hw.isHoleList hxC h.right_mem]
        omega
      rcases hor with hax | hxb
      · obtain ⟨y, hy, z, hz, hyz⟩ := ih _ (by simpa using List.length_pos_iff.mpr hM0)
          { h with toOppositeWheelParity := hax, adj_right := hvx } hL
          (fun y hy => hPC y (hLsub y hy)) rfl
        exact ⟨y, hLsub y hy, z, hLsub z hz, hyz⟩
      · obtain ⟨y, hy, z, hz, hyz⟩ := ih _ (by simpa using List.length_pos_iff.mpr hL0)
          { h with toOppositeWheelParity := hxb, adj_left := hvx } hM
          (fun y hy => hPC y (hMsub y hy)) rfl
        exact ⟨y, hMsub y hy, z, hMsub z hz, hyz⟩

/-- If `a` and `b` are neighbours of `v` of opposite wheel parity and `z` is another vertex of `C`,
then some `(Y ∪ {v})`-complete edge of `C` does not contain `z`. It lies on the path of `C` between
`a` and `b` that avoids `z`. -/
private theorem IsWheel.exists_completeEdge_avoiding (hw : IsWheel G C Y) (hG : InF6 G)
    (h : SeesOppositeParity G C Y v a b) (hz : z ∈ C) (haz : a ≠ z) (hbz : b ≠ z) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ z ∧ y ≠ z ∧ EdgeComplete G (Y ∪ {v}) x y := by
  obtain ⟨Q, _, _, hQ, -, hmem, -⟩ := hw.isHoleList.exists_path_minus_vertex hz
  obtain ⟨P, hP, hPQ, -⟩ := hQ.exists_subpath ((hmem a).mpr ⟨h.left_mem, haz⟩)
    ((hmem b).mpr ⟨h.right_mem, hbz⟩)
  have hPC := fun x hx => (hmem x).mp (hPQ x hx)
  obtain ⟨x, hx, y, hy, hxy⟩ := hw.exists_completeEdge_of_opposite hG h hP
    fun x hx => (hPC x hx).1
  exact ⟨x, (hPC x hx).1, y, (hPC y hy).1, (hPC x hx).2, (hPC y hy).2, hxy⟩

/-- Suppose that any two `(Y ∪ {v})`-complete edges of `C` have a common end. Let `xy` be such an
edge, and let `w` be a neighbour of `v` other than `y` of opposite wheel parity to `x`. Then `x` and
its two neighbours on `C` are `(Y ∪ {v})`-complete, and all other neighbours of `v` on `C` have the
wheel parity of `y`. -/
private theorem IsWheel.exists_isCompleteTriple_of_opposite (hw : IsWheel G C Y) (hG : InF6 G)
    (h : SeesOppositeParity G C Y v w x)
    (hmeet : ∀ x ∈ C, ∀ y ∈ C, ∀ x' ∈ C, ∀ y' ∈ C, EdgeComplete G (Y ∪ {v}) x y →
      EdgeComplete G (Y ∪ {v}) x' y' → x' = x ∨ x' = y ∨ y' = x ∨ y' = y)
    (hy : y ∈ C) (hxy : EdgeComplete G (Y ∪ {v}) x y) (hwy : w ≠ y) :
    ∃ x', IsCompleteTriple G C (Y ∪ {v}) y x x' ∧
      ∀ u ∈ C, G.Adj v u → u ≠ y → u ≠ x → SameWheelParity G C Y u y := by
  have hx := h.right_mem
  have hvy := (hxy.2.2 v (Or.inr rfl)).symm
  obtain ⟨x', hx', hx'y, hxx'⟩ : ∃ x' ∈ C, x' ≠ y ∧ EdgeComplete G (Y ∪ {v}) x x' := by
    obtain ⟨p, hp, q, hq, hpy, hqy, hpq⟩ := hw.exists_completeEdge_avoiding hG h hy hwy
      hxy.1.ne
    rcases hmeet x hx y hy p hp q hq hxy hpq with rfl | rfl | rfl | rfl
    exacts [⟨q, hq, hqy, hpq⟩, (hpy rfl).elim, ⟨p, hp, hpy, hpq.1.symm, hpq.2.2, hpq.2.1⟩,
      (hqy rfl).elim]
  have hrim := hw.isHoleList.isRimNeighbours_of_adj hx hy hx' hx'y.symm hxy.1 hxx'.1
  refine ⟨x', ⟨hrim, hxy.2.2, hxy.2.1, hxx'.2.2⟩, fun u hu hvu huy hux => by_contra fun hopp => ?_⟩
  -- a complete edge that avoids `x` meets both `xy` and `xx'`, so it is `yx'`
  obtain ⟨p, hp, q, hq, hpx, hqx, hpq⟩ := hw.exists_completeEdge_avoiding hG
    ⟨⟨huy, hu, hy, hopp⟩, h.notMem_rim, h.notMem_hub, h.not_vertexComplete, hvu, hvy⟩ hx hux
    hxy.1.ne.symm
  have h1 := hmeet x hx y hy p hp q hq hxy hpq
  have h2 := hmeet x hx x' hx' p hp q hq hxx' hpq
  simp only [hpx, hqx, false_or] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | rfl
  exacts [hx'y h2.symm, hrim.not_adj hw.isHoleList hpq.1,
    hrim.not_adj hw.isHoleList (h2 ▸ hpq.1.symm), hx'y rfl]

/-- Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `v` be a vertex off `C` and `Y`
that is not `Y`-complete. Let `a` and `b` be neighbours of `v` on `C` of opposite wheel parity. Then
every path of `C` between `a` and `b` has a `(Y ∪ {v})`-complete edge. Moreover, one of the
following holds.

* The vertex `v` has exactly two neighbours on `C`, they are adjacent, and both are `Y`-complete.
* There are consecutive vertices `p₁, p₂, p₃` of `C` that are all `(Y ∪ {v})`-complete, and every
  other neighbour of `v` on `C` has the same wheel parity as `p₁`.
* The pair `(C, Y ∪ {v})` is a wheel.

This is statement 16.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem rim_neighbours_of_opposite_parity (hG : InF6 G) (hw : IsWheel G C Y)
    (h : SeesOppositeParity G C Y v a b) :
    (∀ P, IsPathFrom G P a b → (∀ x ∈ P, x ∈ C) →
      ∃ x ∈ P, ∃ y ∈ P, EdgeComplete G (Y ∪ {v}) x y) ∧
    ((∃ a₁ a₂, {u | u ∈ C ∧ G.Adj v u} = {a₁, a₂} ∧ G.Adj a₁ a₂ ∧ VertexComplete G a₁ Y ∧
        VertexComplete G a₂ Y) ∨
      (∃ p₁ p₂ p₃, IsCompleteTriple G C (Y ∪ {v}) p₁ p₂ p₃ ∧
        ∀ u ∈ C, G.Adj v u → u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → SameWheelParity G C Y u p₁) ∨
      IsWheel G C (Y ∪ {v})) := by
  refine ⟨fun P hP hPC => hw.exists_completeEdge_of_opposite hG h hP hPC, ?_⟩
  by_cases hW : IsWheel G C (Y ∪ {v})
  · exact Or.inr (Or.inr hW)
  -- if `(C, Y ∪ {v})` is not a wheel, then any two complete edges of `C` for this set have a common
  -- end
  have hmeet : ∀ x ∈ C, ∀ y ∈ C, ∀ x' ∈ C, ∀ y' ∈ C, EdgeComplete G (Y ∪ {v}) x y →
      EdgeComplete G (Y ∪ {v}) x' y' → x' = x ∨ x' = y ∨ y' = x ∨ y' = y := by
    intro x hx y hy x' hx' y' hy' hxy hxy'
    by_contra! hne
    obtain ⟨hxx', hx'y, hy'x, hyy'⟩ := hne
    refine hW ⟨hw.isHoleList, hw.six_le_length, hw.nonempty.inl,
      hw.anticonnected.union_singleton h.not_vertexComplete, fun z hz => ?_,
      x, y, x', y', hx, hy, hx', hy', hxy, hxy', hxx'.symm, hy'x.symm, hx'y.symm,
      hyy'.symm⟩
    rintro (hzY | rfl)
    exacts [hw.notMem z hz hzY, h.notMem_rim hz]
  -- take such an edge `xy` on a path of `C` between `a` and `b`
  obtain ⟨P, hP, hPC⟩ := hw.isHoleList.exists_path_of_mem h.left_mem h.right_mem
  obtain ⟨x, hx, y, hy, hxy⟩ := hw.exists_completeEdge_of_opposite hG h hP hPC
  replace hx := hPC x hx
  replace hy := hPC y hy
  obtain ⟨hxY, hxv⟩ := vertexComplete_union_singleton.mp hxy.2.1
  obtain ⟨hyY, hyv⟩ := vertexComplete_union_singleton.mp hxy.2.2
  by_cases h3 : ∃ w ∈ C, G.Adj v w ∧ w ≠ x ∧ w ≠ y
  · -- a third neighbour `w` of `v` has opposite wheel parity to `x` or to `y`, which gives the
    -- three vertices
    obtain ⟨w, hwC, hvw, hwx, hwy⟩ := h3
    obtain ⟨π, hπ⟩ := hw.exists_parity_colouring hG.isBerge
    have hne := (hπ.edge_iff x hx y hy hxy.1).mpr ⟨hxy.1, hxY, hyY⟩
    right
    left
    rcases (show π w ≠ π x ∨ π w ≠ π y by omega) with hwx' | hwy'
    · obtain ⟨x', htriple, hsame⟩ := hw.exists_isCompleteTriple_of_opposite hG
        { h with
          toOppositeWheelParity := (hπ.opposite_iff hw.isHoleList hwC hx).mpr hwx'
          adj_left := hvw
          adj_right := hxv.symm } hmeet hy hxy hwy
      exact ⟨y, x, x', htriple, fun u hu hvu h1 h2 _ => hsame u hu hvu h1 h2⟩
    · obtain ⟨y', htriple, hsame⟩ := hw.exists_isCompleteTriple_of_opposite hG
        { h with
          toOppositeWheelParity := (hπ.opposite_iff hw.isHoleList hwC hy).mpr hwy'
          adj_left := hvw
          adj_right := hyv.symm } hmeet hx hxy.symm hwx
      exact ⟨x, y, y', htriple, fun u hu hvu h1 h2 _ => hsame u hu hvu h1 h2⟩
  · -- otherwise `x` and `y` are the only neighbours of `v` on `C`
    refine Or.inl ⟨x, y, Set.ext fun u => ⟨fun hu => ?_, ?_⟩, hxy.1, hxY, hyY⟩
    · by_contra hne
      exact h3 ⟨u, hu.1, hu.2, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
    · rintro (rfl | rfl)
      exacts [⟨hx, hxv.symm⟩, ⟨hy, hyv.symm⟩]

end PaperLib.PerfectGraph
