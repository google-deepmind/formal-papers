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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.CompletePairOutside
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import Mathlib.Tactic.TypeStar

/-!
# A path off the rim between vertices of opposite wheel parity

Let `(C, Y)` be a wheel in a graph of the class `F₆` with no balanced skew partition. Let `a` and
`b` be nonadjacent rim vertices of opposite wheel parity. This file finds two nonadjacent rim
vertices of opposite wheel parity and a path between them whose interior is off the wheel and has no
`Y`-complete vertex.

Since there is no skew partition, some path `P` joins `a` and `b` such that no internal vertex is in
`Y` or is `Y`-complete. Take the last rim vertex of `P` that has the parity of `a`, and the next rim
vertex of `P`. The part of `P` between them is the wanted path.

## Main results

* `IsWheel.exists_path_interior_notMem`: a path between two rim vertices with interior outside `Y`
  and without `Y`-complete vertices
* `OppositeWheelParity.exists_path_off_rim`: the path with interior off the wheel
* `IsWheel.exists_opposite_not_adj`: two disjoint complete rim edges have nonadjacent ends of
  opposite wheel parity

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}

/-- Let `pq` and `rs` be disjoint `Y`-complete rim edges of a wheel `(C, Y)` in a Berge graph. Then
some end of `pq` and some end of `rs` are nonadjacent and have opposite wheel parity. -/
theorem IsWheel.exists_opposite_not_adj (hw : IsWheel G C Y) (hG : IsBerge G) {p q r s : V}
    (hp : p ∈ C) (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C) (hpq : EdgeComplete G Y p q)
    (hrs : EdgeComplete G Y r s) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    ∃ a ∈ ({p, q} : Set V), ∃ b ∈ ({r, s} : Set V),
      OppositeWheelParity G C Y a b ∧ ¬ G.Adj a b := by
  have hC := hw.isHoleList
  have hlen : 5 ≤ C.length := Nat.le_of_succ_le hw.six_le_length
  obtain ⟨π, hπ⟩ := hw.exists_parity_colouring hG
  have h1 := (hπ.edge_iff p hp q hq hpq.1).mpr hpq
  have h2 := (hπ.edge_iff r hr s hs hrs.1).mpr hrs
  have := hπ.lt_two p; have := hπ.lt_two q; have := hπ.lt_two r; have := hπ.lt_two s
  by_cases hpr' : π p = π r
  · by_cases h3 : G.Adj p s
    · exact ⟨q, by simp, r, by simp, (hπ.opposite_iff hC hq hr).mpr (by omega), fun h4 =>
        hC.no_four_cycle hlen hp hq hr hs hpr hqs hpq.1 h4 hrs.1 h3.symm⟩
    · exact ⟨p, by simp, s, by simp, (hπ.opposite_iff hC hp hs).mpr (by omega), h3⟩
  · by_cases h3 : G.Adj p r
    · exact ⟨q, by simp, s, by simp, (hπ.opposite_iff hC hq hs).mpr (by omega), fun h4 =>
        hC.no_four_cycle hlen hp hq hs hr hps hqr hpq.1 h4 hrs.1.symm h3.symm⟩
    · exact ⟨p, by simp, r, by simp, (hπ.opposite_iff hC hp hr).mpr hpr', h3⟩

/-- Let `G` be in `F₆` with no balanced skew partition. Then any two rim vertices of a wheel
`(C, Y)` are joined by a path such that no internal vertex is in `Y` or is `Y`-complete. -/
theorem IsWheel.exists_path_interior_notMem (hw : IsWheel G C Y) (hG : InF6 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ P, IsPathFrom G P a b ∧ ∀ v ∈ interior P, v ∉ Y ∧ ¬ VertexComplete G v Y := by
  obtain ⟨p, q, r, s, -, -, -, -, hpq, hrs, hpr, -, -, -⟩ := hw.exists_edges
  obtain ⟨hall, hout⟩ := connectedSet_outside_complete_pair G hG hbsp {v | VertexComplete G v Y} Y
    ⟨p, hpq.2.1⟩ hw.nonempty fun _ hv _ hy => hv _ hy
  -- Some vertex is neither in `Y` nor `Y`-complete, since otherwise `G` has at most four vertices
  -- or is a complete graph.
  obtain ⟨hconn, hadj⟩ := hout fun huniv => by
    rcases hall huniv with rfl | ⟨⟨B₁, B₂, -, hB₁, hB₂, hall⟩, hcard⟩
    · obtain ⟨x₀, x₁, hz⟩ := hw.isHoleList.exists_isRimNeighbours ha
      exact hz.not_adj hw.isHoleList hz.ne
    · have hsub : {v | v ∈ C} ⊆ B₁ ∪ B₂ := fun v _ => by
        obtain ⟨B, hB, hvB⟩ := exists_isComponent_mem Gᶜ Set.univ (Set.mem_univ v)
        rcases hall B hB with rfl | rfl
        exacts [Or.inl hvB, Or.inr hvB]
      have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h2 := hcard B₁ hB₁
      have h3 := hcard B₂ hB₂
      have h4 : {v | v ∈ C}.ncard = C.length := ncard_setOf_mem hw.isHoleList.nodup
      have := hw.six_le_length
      omega
  have hattach : ∀ u ∈ C, u ∈ ({v | VertexComplete G v Y} ∪ Y)ᶜ ∨
      ∃ v ∈ ({v | VertexComplete G v Y} ∪ Y)ᶜ, G.Adj u v := fun u hu =>
    or_iff_not_imp_left.mpr fun h => hadj ⟨p, hpq.2.1, r, hrs.2.1, hpr⟩ u
      ((not_not.mp h).resolve_right (hw.notMem u hu))
  obtain ⟨P, hP, hPint⟩ :=
    hconn.exists_path_interior_in_of_mem_or_adj (hattach a ha) (hattach b hb)
  exact ⟨P, hP, fun v hv => ⟨fun h => hPint v hv (Or.inr h), fun h => hPint v hv (Or.inl h)⟩⟩

/-- Let `G` be in `F₆` with no balanced skew partition, and let `(C, Y)` be a wheel. Let `a` and `b`
be nonadjacent rim vertices of opposite wheel parity. Then there are nonadjacent rim vertices `u`
and `v` of opposite wheel parity and a path between them such that no internal vertex is in `C` or
`Y` or is `Y`-complete. -/
theorem OppositeWheelParity.exists_path_off_rim {a b : V} (hab : OppositeWheelParity G C Y a b)
    (hw : IsWheel G C Y) (hG : InF6 G) (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (hnadj : ¬ G.Adj a b) :
    ∃ u v R, OppositeWheelParity G C Y u v ∧ ¬ G.Adj u v ∧ IsPathFrom G R u v ∧
      ∀ w ∈ interior R, w ∉ C ∧ w ∉ Y ∧ ¬ VertexComplete G w Y := by
  obtain ⟨π, hπ⟩ := hw.exists_parity_colouring hG.isBerge
  obtain ⟨P, hP, hPint⟩ := hw.exists_path_interior_notMem hG hbsp hab.left_mem hab.right_mem
  -- Let `u` be the last rim vertex of `P` with the parity of `a`, and let `v` be the next rim
  -- vertex on `P`. The part of `P` between them has its interior off the rim.
  obtain ⟨S, u, hSP, hS, hSu⟩ := hP.exists_suffix_from_last (Q := fun v => v ∈ C ∧ π v = π a)
    ⟨a, hP.ends_mem.1, hab.left_mem, rfl⟩
  obtain ⟨huC, hua⟩ := (hSu u hS.ends_mem.1).mpr rfl
  have hba := (hπ.opposite_iff hw.isHoleList hab.left_mem hab.right_mem).mp hab
  obtain ⟨R, v, hRS, hR, hRv⟩ := hS.exists_prefix_to_first (Q := fun w => w ∈ C ∧ w ≠ u)
    ⟨b, hS.ends_mem.2, hab.right_mem, fun hbu => hba (hbu ▸ hua.symm)⟩
  obtain ⟨hvC, hvu⟩ := (hRv v hR.ends_mem.2).mpr rfl
  have huv : π u ≠ π v := fun he =>
    hvu ((hSu v (hRS.subset hR.ends_mem.2)).mp ⟨hvC, he ▸ hua⟩)
  -- The rim vertices of `P` other than `a` and `b` are not `Y`-complete, so `u` and `v` are not
  -- adjacent.
  have hPY : ∀ w ∈ P, VertexComplete G w Y → w = a ∨ w = b := fun w hw hwY => by
    by_contra! hne
    exact (hPint w (hP.mem_interior_iff.mpr ⟨hw, hne⟩)).2 hwY
  have hnuv : ¬ G.Adj u v := fun hadj => by
    obtain ⟨-, huY, hvY⟩ := (hπ.edge_iff u huC v hvC hadj).mp huv
    have hvP := hSP.subset (hRS.subset hR.ends_mem.2)
    rcases hPY u (hSP.subset hS.ends_mem.1) huY with rfl | rfl
    · rcases hPY v hvP hvY with rfl | rfl
      exacts [hvu rfl, hnadj hadj]
    · exact hba hua.symm
  have hRint : ∀ w ∈ interior R, w ∉ C ∧ w ∉ Y ∧ ¬ VertexComplete G w Y := fun w hw => by
    obtain ⟨hwR, hwu, hwv⟩ := hR.mem_interior_iff.mp hw
    have hwC : w ∉ C := fun hwC => hwv ((hRv w hwR).mp ⟨hwC, hwu⟩)
    exact ⟨hwC, hPint w (hP.mem_interior_iff.mpr ⟨hSP.subset (hRS.subset hwR),
      fun he => hwC (he ▸ hab.left_mem), fun he => hwC (he ▸ hab.right_mem)⟩)⟩
  exact ⟨u, v, R, (hπ.opposite_iff hw.isHoleList huC hvC).mpr huv, hnuv, hR, hRint⟩

end PaperLib.PerfectGraph
