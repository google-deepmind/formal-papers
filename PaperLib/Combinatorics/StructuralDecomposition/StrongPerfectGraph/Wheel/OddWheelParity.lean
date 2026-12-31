/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity
import Mathlib.Tactic.TypeStar

/-!
# Odd wheels in terms of wheel parity

A wheel `(C, Y)` is odd if some `Y`-segment of the rim has odd length. In a Berge graph, the rim
vertices just before and just after such a segment are not `Y`-complete, and they have opposite
wheel parity. This file proves this and a converse. Let `C` be a hole of length at least six with an
even number of `Y`-complete edges, where `Y` is nonempty, anticonnected and disjoint from `C`. If
two vertices of `C` that are not `Y`-complete have opposite wheel parity, then `(C, Y)` is an odd
wheel. For this, take a shortest path of `C` between two such vertices. Then its interior is a
segment, and there is a further `Y`-complete edge outside it.

## Main results

* `IsHoleList.isOddWheel_of_opposite`: a criterion for odd wheels
* `IsOddWheel.exists_opposite`: two rim vertices of opposite wheel parity that are not complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {C P S : List V} {Y : Set V} {u v : V}

/-- A path whose vertices are all `Y`-complete has as many `Y`-complete edges as its length. -/
private theorem ncard_listCompleteEdges_of_forall (hS : IsPathList G S)
    (hSY : ∀ x ∈ S, VertexComplete G x Y) :
    (listCompleteEdges G Y S).ncard = pathLength S := by
  have : edgeCompleteIndices G Y S = Set.Iio (S.length - 1) := by
    ext i
    refine ⟨fun h => Nat.lt_sub_of_add_lt (edgeCompleteIndices_lt h), fun h => ?_⟩
    have hi : i + 1 < S.length := Nat.add_lt_of_lt_sub h
    exact (hS.mem_edgeCompleteIndices_iff hi).mpr
      ⟨hSY _ (List.getElem_mem _), hSY _ (List.getElem_mem _)⟩
  rw [← hS.ncard_edgeCompleteIndices, this, ← Finset.coe_range, Set.ncard_coe_finset,
    Finset.card_range, pathLength]

/-- Let `P` be a path on `C` whose ends are not `Y`-complete and have different colours. Then there
is such a path whose internal vertices are all `Y`-complete. A shortest one has this property. -/
private theorem exists_path_interior_complete {π : V → ℕ} (hP : IsPathFrom G P u v)
    (hPC : ∀ x ∈ P, x ∈ C) (hu : ¬ VertexComplete G u Y) (hv : ¬ VertexComplete G v Y)
    (huv : π u ≠ π v) :
    ∃ Q a b, IsPathFrom G Q a b ∧ (∀ x ∈ Q, x ∈ C) ∧ ¬ VertexComplete G a Y ∧
      ¬ VertexComplete G b Y ∧ π a ≠ π b ∧ ∀ x ∈ interior Q, VertexComplete G x Y := by
  -- take a shortest path between two such vertices
  obtain ⟨Q, ⟨a, b, hQ, hQC, ha, hb, hab⟩, hmin⟩ := exists_min_nat
    (fun Q : List V => ∃ a b, IsPathFrom G Q a b ∧ (∀ x ∈ Q, x ∈ C) ∧ ¬ VertexComplete G a Y ∧
      ¬ VertexComplete G b Y ∧ π a ≠ π b) List.length ⟨P, u, v, hP, hPC, hu, hv, huv⟩
  refine ⟨Q, a, b, hQ, hQC, ha, hb, hab, fun x hx => by_contra fun hxY => ?_⟩
  obtain ⟨L, M, rfl, hL, hM, hLx, hxM⟩ := hQ.exists_append_of_mem_interior hx
  by_cases h : π a = π x
  · have := hmin _ ⟨x, b, hxM, fun y hy => hQC y (List.mem_append_right L hy), hxY, hb, h ▸ hab⟩
    have := List.length_pos_iff.mpr hL
    simp only [List.length_append] at *
    omega
  · have := hmin _ ⟨a, x, hLx, fun y hy => hQC y (by grind), ha, hxY, h⟩
    have := List.length_pos_iff.mpr hM
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega

/-- Let `C` be a hole of length at least six with an even number of `Y`-complete edges, where `Y` is
anticonnected and disjoint from `C`. If two vertices of `C` that are not `Y`-complete have opposite
wheel parity, then `(C, Y)` is an odd wheel. -/
theorem IsHoleList.isOddWheel_of_opposite (hC : IsHoleList G C) (h6 : 6 ≤ C.length)
    (hYanti : AnticonnectedSet G Y) (hCY : ∀ x ∈ C, x ∉ Y)
    (heven : Even (listCompleteEdges G Y C).ncard) (h : OppositeWheelParity G C Y u v)
    (hu : ¬ VertexComplete G u Y) (hv : ¬ VertexComplete G v Y) : IsOddWheel G C Y := by
  have hY := nonempty_of_not_vertexComplete hu
  obtain ⟨π, hπ⟩ := hC.exists_parity_colouring heven
  obtain ⟨P, hP, hPC⟩ := hC.exists_path_of_mem h.left_mem h.right_mem
  obtain ⟨P, u, v, hP, hPC, hu, hv, huv, hPY⟩ := exists_path_interior_complete hP hPC hu hv
    ((hπ.opposite_iff hC h.left_mem h.right_mem).mp h)
  have hSC : ∀ x ∈ interior P, x ∈ C := fun x hx => hPC x (interior_subset hx)
  have hint : ∀ x ∈ P, VertexComplete G x Y → x ∈ interior P := fun x hx hxY =>
    hP.mem_interior_iff.mpr ⟨hx, fun h => hu (h ▸ hxY), fun h => hv (h ▸ hxY)⟩
  -- the interior of `P` is a path with an odd number of `Y`-complete edges
  have hodd : Odd (listCompleteEdges G Y (interior P)).ncard := by
    rw [← listCompleteEdges_congr fun x hxY => ⟨fun hx => hint x hx hxY, interior_subset⟩]
    exact (hπ.ne_iff_odd hP hPC).mp huv
  obtain ⟨_, a, ha, b, hb, -, hab⟩ := (Set.ncard_pos finite_listCompleteEdges).mp hodd.pos
  have hS : IsPathList G (interior P) := hP.isPathList.of_infix
    ((List.dropLast_prefix _).isInfix.trans (List.tail_suffix _).isInfix) (List.ne_nil_of_mem ha)
  -- the interior is closed under rim edges to `Y`-complete vertices
  have hclosed : ∀ x ∈ interior P, ∀ y ∈ C, G.Adj x y → VertexComplete G y Y → y ∈ interior P := by
    intro x hx y hy hxy hyY
    by_contra h
    exact not_adj_interior_of_mem (Or.inr hC) hP.isPathList hPC hy (fun hyP => h (hint y hyP hyY))
      hx hxy.symm
  -- there is a further `Y`-complete edge, disjoint from the interior
  obtain ⟨_, ⟨c, hc, d, hd, rfl, hcd⟩, hcdS⟩ : ∃ e ∈ listCompleteEdges G Y C,
      e ∉ listCompleteEdges G Y (interior P) := by
    by_contra! h
    have : listCompleteEdges G Y C = listCompleteEdges G Y (interior P) :=
      Set.Subset.antisymm h (listCompleteEdges_subset fun x hx _ _ _ => hSC x hx)
    exact Nat.not_even_iff_odd.mpr hodd (this ▸ heven)
  have hcS : c ∉ interior P := fun h =>
    hcdS ⟨c, h, d, hclosed c h d hd hcd.1 hcd.2.2, rfl, hcd⟩
  have hdS : d ∉ interior P := fun h =>
    hcdS ⟨c, hclosed d h c hc hcd.1.symm hcd.2.1, d, h, rfl, hcd⟩
  refine ⟨⟨hC, h6, hY, hYanti, hCY, a, b, c, d, hSC a ha, hSC b hb, hc, hd, hab, hcd,
    fun h => hcS (h ▸ ha), fun h => hdS (h ▸ ha), fun h => hcS (h ▸ hb), fun h => hdS (h ▸ hb)⟩,
    interior P, ⟨⟨hS, fun x hx => ⟨hSC x hx, hPY x hx⟩⟩, fun T hT hST y hy => ?_⟩, ?_⟩
  · exact (hT.1.connectedSet_setOf_mem.reachableIn subset_rfl (hST ha)
      hy).mem_of_closed (C := {x | x ∈ interior P})
      (fun x hx y hy hxy => hclosed x hx y (hT.2 y hy).1 hxy (hT.2 y hy).2) ha
  · rwa [← ncard_listCompleteEdges_of_forall hS hPY]

/-- In a Berge graph, some two rim vertices of an odd wheel `(C, Y)` that are not `Y`-complete have
opposite wheel parity. -/
theorem IsOddWheel.exists_opposite [Finite V] (h : IsOddWheel G C Y) (hG : IsBerge G) :
    ∃ u v, OppositeWheelParity G C Y u v ∧ ¬ VertexComplete G u Y ∧ ¬ VertexComplete G v Y := by
  obtain ⟨hw, S, ⟨⟨hS, hSC⟩, hmax⟩, hodd⟩ := h
  have hC := hw.isHoleList
  have hSC' : ∀ x ∈ S, x ∈ C := fun x hx => (hSC x hx).1
  -- the segment leaves out at least two rim vertices
  have hlen : S.length + 2 ≤ C.length := by
    have h1 := hG.even_of_isHoleList hC
    have h2 := hodd.pos
    have h3 : S.length < C.length := by
      obtain ⟨R, hR, hperm⟩ := hC.exists_append_perm hS hSC'
      rw [← hperm.length_eq, List.length_append, Nat.lt_add_right_iff_pos, List.length_pos_iff]
      rintro rfl
      rw [List.append_nil] at hR
      exact hR.false_of_subset_path hS fun _ h => h
    rw [pathLength] at hodd h2
    rw [Nat.odd_iff] at hodd
    rw [Nat.even_iff] at h1
    omega
  -- so it has a rim vertex before it and one after it, and they are not complete
  obtain ⟨u, hu, hSu⟩ := hC.exists_isPathList_cons hS hSC' hlen
  obtain ⟨v, hv, hSv⟩ := hC.exists_isPathList_concat hS hSC' hlen
  have huY : ¬ VertexComplete G u Y := fun h => (List.nodup_cons.mp hSu.nodup).1 <|
    hmax (j := u :: S) ⟨hSu, List.forall_mem_cons.mpr ⟨⟨hu, h⟩, hSC⟩⟩
      (fun x hx => List.mem_cons_of_mem _ hx) List.mem_cons_self
  have hvY : ¬ VertexComplete G v Y := fun h =>
    List.disjoint_of_nodup_append hSv.nodup (hmax (j := S ++ [v])
      ⟨hSv, List.forall_mem_append.mpr ⟨hSC, List.forall_mem_singleton.mpr ⟨hv, h⟩⟩⟩
      (fun x hx => List.mem_append_left _ hx) (List.mem_append_right S List.mem_cons_self))
      List.mem_cons_self
  obtain ⟨T, b, rfl⟩ := S.eq_nil_or_concat'.resolve_left hS.ne_nil
  have hbv : G.Adj b v := by
    simpa using hSv.adj_succ (i := T.length) (by simp)
  have hub : IsPathFrom G (u :: (T ++ [b])) u b := ⟨hSu, rfl, List.getLast?_concat (l := u :: T)⟩
  have hbC : b ∈ C := hSC' b (by simp)
  obtain ⟨π, hπ⟩ := hw.exists_parity_colouring hG
  have h1 : π b = π v := by_contra fun h => hvY ((hπ.edge_iff b hbC v hv hbv).mp h).2.2
  have h2 : π u ≠ π b := (hπ.ne_iff_odd hub (List.forall_mem_cons.mpr ⟨hu, hSC'⟩)).mpr <| by
    rwa [listCompleteEdges_cons huY,
      ncard_listCompleteEdges_of_forall hS fun x hx => (hSC x hx).2]
  exact ⟨u, v, (hπ.opposite_iff hC hu hv).mpr (h1 ▸ h2), huY, hvY⟩

end PaperLib.PerfectGraph
