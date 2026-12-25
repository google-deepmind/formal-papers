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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.OppositeAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.RimNeighbourParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheelParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OffRimPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity

/-!
# Odd wheels give balanced skew partitions

This file shows that a graph of the class `F₆` with an odd wheel has a balanced skew partition. Take
an odd wheel `(C, Y)` with `Y` maximal and then with as few `Y`-complete rim edges as possible, and
suppose there is no balanced skew partition. Then two rim neighbours of opposite wheel parity of a
vertex off the wheel that is not `Y`-complete are adjacent. The rim has two vertices of opposite
wheel parity that are not `Y`-complete. So there is a path off the wheel between two nonadjacent rim
vertices of opposite wheel parity. The theorem on attachments of opposite wheel parity now gives
three consecutive `Y`-complete rim vertices `p₁, p₂, p₃` and a path from `p₁` to `p₃` off the rim
with no edges to the rest of the rim. Replacing `p₂` by this path gives another odd wheel with hub
`Y` and fewer `Y`-complete rim edges, which is a contradiction.

## Main results

* `balancedSkewPartition_of_oddWheel`: a graph in `F₆` with an odd wheel admits a balanced skew
  partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Finite V] {G : SimpleGraph V} {C C' : List V} {Y : Set V} {z x₀ x₁ a b : V}

/-- Let `x₀` and `x₁` be the rim neighbours of `z` in a wheel `(C, Y)`, where `z`, `x₀` and `x₁` are
`Y`-complete. Let `C'` be a hole of length at least six that contains all vertices of `C` except `z`
and is disjoint from `Y`. If two rim vertices that are not `Y`-complete have opposite wheel parity
in `(C, Y)`, then `(C', Y)` is an odd wheel. -/
private theorem isOddWheel_of_hole_of_path (hBerge : IsBerge G) (hw : IsWheel G C Y)
    (h : IsCompleteTriple G C Y x₀ z x₁) (hC' : IsHoleList G C') (h6 : 6 ≤ C'.length)
    (hC'Y : ∀ v ∈ C', v ∉ Y) (hCC' : ∀ v ∈ C, v ≠ z → v ∈ C')
    (hab : OppositeWheelParity G C Y a b) (ha : ¬ VertexComplete G a Y)
    (hb : ¬ VertexComplete G b Y) : IsOddWheel G C' Y := by
  have hC := hw.isHoleList
  have heven' := even_completeEdges_of_not_adj hBerge hw.anticonnected hC'
    ⟨hCC' x₀ h.left_mem h.adj_left.ne', h.vertexComplete_left⟩
    ⟨hCC' x₁ h.right_mem h.adj_right.ne', h.vertexComplete_right⟩ h.ne (h.not_adj hC)
  -- the rim path from `a` to `b` that avoids `z` is also a path in `C'`
  obtain ⟨q, _, _, hq, -, hqC, -⟩ := hC.exists_path_minus_vertex h.mem
  obtain ⟨P, hP, hPq, -⟩ := hq.exists_subpath
    ((hqC a).mpr ⟨hab.left_mem, fun he => ha (he ▸ h.vertexComplete_middle)⟩)
    ((hqC b).mpr ⟨hab.right_mem, fun he => hb (he ▸ h.vertexComplete_middle)⟩)
  have hPC : ∀ v ∈ P, v ∈ C ∧ v ≠ z := fun v hv => (hqC v).mp (hPq v hv)
  refine hC'.isOddWheel_of_opposite h6 hw.anticonnected hC'Y heven' ?_ ha hb
  exact (hC'.oppositeWheelParity_iff_odd heven' hP fun v hv =>
    hCC' v (hPC v hv).1 (hPC v hv).2).mpr <| (hC.oppositeWheelParity_iff_odd
      (hw.even_ncard_listCompleteEdges hBerge) hP fun v hv => (hPC v hv).1).mp hab

/-- Let `G` be in `F₆`. If `G` has an odd wheel, then `G` admits a balanced skew partition. This is
statement 16.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_oddWheel (G : SimpleGraph V) (hG : InF6 G)
    (hex : ∃ (C : List V) (Y : Set V), IsOddWheel G C Y) : AdmitsBalancedSkewPartition G := by
  by_contra hbsp
  have hBerge := hG.isBerge
  obtain ⟨C, Y, hodd, hmax, hmin⟩ := exists_max_hub_min_completeEdges G hex
  have hw := hodd.toIsWheel
  have hC := hw.isHoleList
  obtain ⟨π, hπ⟩ := hw.exists_parity_colouring hBerge
  obtain ⟨a, b, hab, haY, hbY⟩ := hodd.exists_opposite hBerge
  obtain ⟨u, v, R, huv, hnuv, hR, hRint⟩ := hab.exists_path_off_rim hw hG hbsp fun h =>
    haY ((hπ.edge_iff a hab.left_mem b hab.right_mem h).mp
      ((hπ.opposite_iff hC hab.left_mem hab.right_mem).mp hab)).2.1
  -- two rim neighbours of opposite wheel parity of a vertex of this path are adjacent
  have hadj : ∀ {w p q}, w ∈ interior R → G.Adj w p → G.Adj w q → OppositeWheelParity G C Y p q →
      G.Adj p q := fun hw' hp hq hpq =>
    have ⟨h1, h2, h3⟩ := hRint _ hw'
    adj_of_opposite_of_isOddWheel hG hodd hmax hmin ⟨hpq, h1, h2, h3, hp, hq⟩
  have h3 := hR.three_le_length_of_not_adj huv.ne hnuv
  have hu : u ∈ attachments G {w | w ∈ interior R} {w | w ∈ C} :=
    ⟨huv.left_mem, hR.exists_interior_adj_head h3⟩
  have hv : v ∈ attachments G {w | w ∈ interior R} {w | w ∈ C} :=
    ⟨huv.right_mem, hR.exists_interior_adj_last h3⟩
  rcases wheel_or_triple_of_opposite_attachments hG hw hR.isPathList.connectedSet_interior hRint
    ⟨u, hu, v, hv, huv⟩ ⟨u, hu, v, hv, huv.ne, hnuv⟩ with
    ⟨w, hwR, hw'⟩ | ⟨w, hwR, h4, p₁, p₂, p₃, hr, hother⟩ | ⟨p₁, p₂, p₃, P, hr⟩
  · -- a vertex `w` with two disjoint `(Y ∪ {w})`-complete rim edges
    obtain ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, hpr, hps, hqr, hqs⟩ := hw'.exists_edges
    obtain ⟨x, hx, y, hy, hxy, hnxy⟩ := hw.exists_opposite_not_adj hBerge hp hq hr hs
      (hpq.mono Set.subset_union_left) (hrs.mono Set.subset_union_left) hpr hps hqr hqs
    have hwadj : ∀ {z}, VertexComplete G z (Y ∪ {w}) → G.Adj w z := fun h =>
      (vertexComplete_union_singleton.mp h).2.symm
    refine hnxy (hadj hwR ?_ ?_ hxy)
    · rcases hx with rfl | rfl
      exacts [hwadj hpq.2.1, hwadj hpq.2.2]
    · rcases hy with rfl | rfl
      exacts [hwadj hrs.2.1, hwadj hrs.2.2]
  · -- a vertex `w` with a fourth rim neighbour `x`: it has the parity of `p₁`, so it is not
    -- adjacent to `p₂` and has the opposite parity
    have hr' := hr.mono Set.subset_union_left
    obtain ⟨x, ⟨hxC, hwx⟩, h1, h2, h3⟩ := exists_mem_ne_triple h4 p₁ p₂ p₃
    have h12 := (hπ.edge_iff p₂ hr.mem p₁ hr.left_mem hr.adj_left).mpr
      ⟨hr.adj_left, hr'.vertexComplete_middle, hr'.vertexComplete_left⟩
    have hx1 : π x = π p₁ := by
      by_contra h
      exact ((hπ.opposite_iff hC hxC hr.left_mem).mpr h).not_same (hother x hxC hwx h1 h2 h3)
    have := hadj hwR (hr.adj (Or.inr rfl)).2.1 hwx
      ((hπ.opposite_iff hC hr.mem hxC).mpr (hx1 ▸ h12))
    exact (hr.eq_or_eq x hxC this).elim h1 h3
  · -- replace `p₂` by the path `P`
    obtain ⟨C', hC', h6, hmem, hlt⟩ := hr.exists_hole hC hw.six_le_length
      (fun w hw => (hRint w hw).1) fun w hw => (hRint w hw).2.2
    refine (hmin C' (isOddWheel_of_hole_of_path hBerge hw hr.toIsCompleteTriple hC' h6
      (fun w hw' => ?_) (fun w hw' hne => (hmem w).mpr (Or.inl ⟨hw', hne⟩)) hab haY hbY)).not_gt
      (Set.ncard_lt_ncard hlt finite_listCompleteEdges)
    exact ((hmem w).mp hw').elim (fun h => hw.notMem w h.1) fun h =>
      (hRint w (hr.interior_mem w h)).2.1

end PaperLib.PerfectGraph
