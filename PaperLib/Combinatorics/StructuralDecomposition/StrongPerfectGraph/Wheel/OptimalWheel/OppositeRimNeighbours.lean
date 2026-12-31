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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.OppositeNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours

/-!
# Rim neighbours of opposite wheel parity

Let `(C, Y)` be an optimal wheel with no kite, and let `v` be a vertex off the wheel that is not
`Y`-complete. Suppose `v` has two rim neighbours of opposite wheel parity. Then all rim neighbours
of `v` are `Y`-complete, and they are among three consecutive rim vertices. So these two rim
neighbours are adjacent.

## Main results

* `IsWheel.oppositeWheelParity_of_edgeComplete`: the ends of a `Y`-complete rim edge
* `exists_isRimNeighbours_of_opposite`: the rim neighbours are among three consecutive vertices
* `adj_of_opposite`: two rim neighbours of opposite wheel parity are adjacent
* `adj_or_adj_of_edgeComplete`: the rim neighbours of a vertex that is adjacent to both ends of a
  `Y`-complete rim edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V} {v a b : V}

/-- In a Berge graph, the two ends of a `Y`-complete rim edge have opposite wheel parity. -/
theorem IsWheel.oppositeWheelParity_of_edgeComplete (hw : IsWheel G C Y) (hG : IsBerge G)
    (ha : a ∈ C) (hb : b ∈ C) (hab : EdgeComplete G Y a b) : OppositeWheelParity G C Y a b := by
  obtain ⟨π, hπ⟩ := hw.exists_parity_colouring hG
  exact (hπ.opposite_iff hw.isHoleList ha hb).mpr ((hπ.edge_iff a ha b hb hab.1).mpr hab)

/-- Let `(C, Y)` be an optimal wheel with no kite in a graph of the class `F₆`. Let `v` be a vertex
off the wheel that is not `Y`-complete and has two rim neighbours of opposite wheel parity. Then
there are consecutive rim vertices `p, q, r` such that `v` is adjacent to `p` and `q`, every rim
neighbour of `v` is `p`, `q` or `r`, and all of them are `Y`-complete. -/
theorem exists_isRimNeighbours_of_opposite (hG : InF6 G) (hopt : OptimalWheel G C Y)
    (hnokite : ¬ ∃ q, IsKite G C Y q) (hv : SeesOppositeParity G C Y v a b) :
    ∃ p q r, IsRimNeighbours G C q p r ∧ (G.Adj v p ∧ VertexComplete G p Y) ∧
      (G.Adj v q ∧ VertexComplete G q Y) ∧
      ∀ u ∈ C, G.Adj v u → VertexComplete G u Y ∧ (u = p ∨ u = q ∨ u = r) := by
  have hw := hopt.toIsWheel
  have hC := hw.isHoleList
  have hlen : 5 ≤ C.length := Nat.le_of_succ_le hw.six_le_length
  rcases (rim_neighbours_of_opposite_parity hG hw hv).2 with
    ⟨p, q, hset, hpq, hp, hq⟩ | ⟨p, q, r, htriple, -⟩ | hw'
  · have hmem : ∀ u, u ∈ C ∧ G.Adj v u ↔ u = p ∨ u = q := fun u => by
      simpa using Set.ext_iff.mp hset u
    have hpC := (hmem p).mpr (Or.inl rfl)
    have hqC := (hmem q).mpr (Or.inr rfl)
    obtain ⟨r, hr⟩ := hC.exists_isRimNeighbours_of_adj hqC.1 hpC.1 hpq.symm
    refine ⟨p, q, r, hr, ⟨hpC.2, hp⟩, ⟨hqC.2, hq⟩, fun u hu hvu => ?_⟩
    rcases (hmem u).mp ⟨hu, hvu⟩ with rfl | rfl
    exacts [⟨hp, Or.inl rfl⟩, ⟨hq, Or.inr (Or.inl rfl)⟩]
  · obtain ⟨hvp, hvq, -⟩ := htriple.adj (v := v) (Or.inr rfl)
    have h := htriple.mono Set.subset_union_left
    refine ⟨p, q, r, h.toIsRimNeighbours, ⟨hvp, h.vertexComplete_left⟩,
      ⟨hvq, h.vertexComplete_middle⟩, fun u hu hvu => ?_⟩
    have hu' : u = p ∨ u = q ∨ u = r := by
      by_contra! hne
      exact hnokite ⟨v, htriple.isKite hw hv.notMem_rim hv.notMem_hub hv.not_vertexComplete
        (htriple.four_le_ncard (Or.inr rfl) hu hvu hne.1 hne.2.1 hne.2.2)⟩
    refine ⟨?_, hu'⟩
    rcases hu' with rfl | rfl | rfl
    exacts [h.vertexComplete_left, h.vertexComplete_middle, h.vertexComplete_right]
  · exact (hopt.not_isWheel_union_singleton hv.notMem_hub C hw').elim

/-- Let `(C, Y)` be an optimal wheel with no kite in a graph of the class `F₆`. Let `v` be a vertex
off the wheel that is not `Y`-complete and has two rim neighbours of opposite wheel parity. Then all
rim neighbours of `v` are `Y`-complete, and some `Y`-complete rim vertex `q` is equal or adjacent to
each of them. -/
private theorem exists_middle_of_opposite (hG : InF6 G) (hopt : OptimalWheel G C Y)
    (hnokite : ¬ ∃ q, IsKite G C Y q) (hv : SeesOppositeParity G C Y v a b) :
    ∃ q ∈ C, VertexComplete G q Y ∧
      ∀ u ∈ C, G.Adj v u → VertexComplete G u Y ∧ (u = q ∨ G.Adj q u) := by
  obtain ⟨p, q, r, hr, -, ⟨-, hq⟩, hmem⟩ :=
    exists_isRimNeighbours_of_opposite hG hopt hnokite hv
  refine ⟨q, hr.mem, hq, fun u hu hvu => (hmem u hu hvu).imp_right ?_⟩
  rintro (rfl | rfl | rfl)
  exacts [Or.inr hr.adj_left, Or.inl rfl, Or.inr hr.adj_right]

/-- Let `(C, Y)` be an optimal wheel with no kite in a graph of the class `F₆`. Let `v` be a vertex
off the wheel that is not `Y`-complete. Then two rim neighbours of `v` of opposite wheel parity are
adjacent. -/
theorem adj_of_opposite (hG : InF6 G) (hopt : OptimalWheel G C Y)
    (hnokite : ¬ ∃ q, IsKite G C Y q) (hv : SeesOppositeParity G C Y v a b) : G.Adj a b := by
  obtain ⟨q, hqC, hq, hmem⟩ := exists_middle_of_opposite hG hopt hnokite hv
  obtain ⟨haY, rfl | hqa⟩ := hmem a hv.left_mem hv.adj_left
  · exact (hmem b hv.right_mem hv.adj_right).2.resolve_left hv.ne.symm
  obtain ⟨hbY, rfl | hqb⟩ := hmem b hv.right_mem hv.adj_right
  · exact hqa.symm
  -- Otherwise `a` and `b` are the two neighbours of `q`, so they have the same parity.
  obtain ⟨π, hπ⟩ := hopt.exists_parity_colouring hG.isBerge
  have h1 := (hπ.edge_iff q hqC a hv.left_mem hqa).mpr ⟨hqa, hq, haY⟩
  have h2 := (hπ.edge_iff q hqC b hv.right_mem hqb).mpr ⟨hqb, hq, hbY⟩
  exact ((hπ.opposite_iff hopt.isHoleList hv.left_mem hv.right_mem).mp hv.toOppositeWheelParity
    (hπ.eq_of_ne h1.symm h2.symm)).elim

/-- Let `(C, Y)` be an optimal wheel with no kite in a graph of the class `F₆`. Let `v` be a vertex
off the wheel that is not `Y`-complete and is adjacent to both ends of a `Y`-complete rim edge `ab`.
Then every other rim neighbour of `v` is `Y`-complete and is adjacent to `a` or to `b`. -/
theorem adj_or_adj_of_edgeComplete (hG : InF6 G) (hopt : OptimalWheel G C Y)
    (hnokite : ¬ ∃ q, IsKite G C Y q) (hvC : v ∉ C) (hvY : v ∉ Y) (hv : ¬ VertexComplete G v Y)
    (ha : a ∈ C) (hb : b ∈ C) (hab : EdgeComplete G Y a b) (hva : G.Adj v a) (hvb : G.Adj v b)
    {u : V} (hu : u ∈ C) (hvu : G.Adj v u) (hua : u ≠ a) (hub : u ≠ b) :
    VertexComplete G u Y ∧ (G.Adj u a ∨ G.Adj u b) := by
  obtain ⟨q, hqC, -, hmem⟩ := exists_middle_of_opposite hG hopt hnokite
    ⟨hopt.oppositeWheelParity_of_edgeComplete hG.isBerge ha hb hab, hvC, hvY, hv, hva, hvb⟩
  refine (hmem u hu hvu).imp_right fun huq => ?_
  -- Since `C` has no triangle, `q` is one of `a` and `b`.
  rcases (hmem a ha hva).2 with rfl | hqa
  · exact Or.inl (huq.resolve_left hua).symm
  rcases (hmem b hb hvb).2 with rfl | hqb
  · exact Or.inr (huq.resolve_left hub).symm
  · exact (hopt.isHoleList.no_triangle hqC ha hb hqa hab.1 hqb).elim

end PaperLib.PerfectGraph
