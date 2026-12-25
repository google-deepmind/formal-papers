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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OffRimPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoKite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.SidePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.OppositeRimNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import Mathlib.Tactic.TypeStar

/-!
# A path from `z` to the far part of the rim

Let `(C, Y)` be an optimal wheel whose `Y`-complete rim edges are the edges at the rim vertices `z`
and `c`. The far part of the rim consists of the vertices that are different from `z` and not
adjacent to `z`. This file finds a path `F` off the wheel such that only its first vertex `y` is
adjacent to `z`, and only its last vertex `v` has neighbours in the far part of the rim. No vertex
of `F` is in `Y` or is `Y`-complete.

If `y` were adjacent to both rim neighbours of `z`, then `F` would give a tail for `z`. If `y = v`,
then `c` is the only neighbour of `y` in the far part of the rim, and `y` closes a side of the rim
to an odd hole or to the rim of an odd wheel. So both are impossible in an optimal wheel.

## Main definitions

* `farRim`: the far part of the rim
* `IsPathToRim`: the path `F`

## Main results

* `IsTwoTriples.exists_isPathToRim`: the path exists
* `IsPathToRim.not_adj_both`: `y` is not adjacent to both rim neighbours of `z`
* `IsPathToRim.first_ne_last`: the path has at least two vertices
* `IsPathToRim.not_adj_first`: `y` has no neighbour in the far part of the rim

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {z c y v : V} {F : List V}

/-- The rim vertices that are different from `z` and not adjacent to `z`. -/
@[expose] def farRim (G : SimpleGraph V) (C : List V) (z : V) : Set V :=
  {v | v ∈ C ∧ v ≠ z ∧ ¬ G.Adj z v}

/-- The far part of the rim is the rim without `z` and its two rim neighbours. -/
theorem IsRimNeighbours.sdiff_eq_farRim {x₀ x₁ : V} (h : IsRimNeighbours G C z x₀ x₁) :
    {v | v ∈ C} \ {z, x₀, x₁} = farRim G C z := by
  ext v
  refine and_congr_right fun hv => ?_
  have := h.eq_or_eq v hv
  constructor
  · intro hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact ⟨hne.1, fun hzv => (this hzv).elim hne.2.1 hne.2.2⟩
  · rintro ⟨hvz, hzv⟩ (rfl | rfl | rfl)
    exacts [hvz rfl, hzv h.adj_left, hzv h.adj_right]

/-- The far part of the rim is connected. -/
theorem IsRimNeighbours.connectedSet_farRim {x₀ x₁ : V} (h : IsRimNeighbours G C z x₀ x₁)
    (hC : IsHoleList G C) (hlen : 5 ≤ C.length) : ConnectedSet G (farRim G C z) :=
  h.sdiff_eq_farRim ▸ (h.isFrame_rim hC hlen).connectedSet

/-- The path `F` runs from `y` to `v`, no vertex of `F` is in `C` or `Y` or is `Y`-complete, only
`y` is adjacent to `z`, and only `v` has a neighbour in the far part of the rim. -/
structure IsPathToRim (G : SimpleGraph V) (C : List V) (Y : Set V) (z : V) (F : List V) (y v : V) :
    Prop where
  /-- The list `F` is a path from `y` to `v`. -/
  isPathFrom : IsPathFrom G F y v
  /-- No vertex of `F` is in `C` or `Y` or is `Y`-complete. -/
  notMem : ∀ u ∈ F, u ∉ C ∧ u ∉ Y ∧ ¬ VertexComplete G u Y
  /-- The only neighbour of `z` on `F` is `y`. -/
  adj_iff : ∀ u ∈ F, G.Adj z u ↔ u = y
  /-- Only `v` has a neighbour in the far part of the rim. -/
  exists_adj_iff : ∀ u ∈ F, (∃ a ∈ farRim G C z, G.Adj u a) ↔ u = v

/-- The vertex `c` is in the far part of the rim, and so is one of its neighbours. -/
theorem IsTwoTriples.exists_farRim (h : IsTwoTriples G C Y z c) (hw : IsWheel G C Y) :
    c ∈ farRim G C z ∧ ∃ e ∈ farRim G C z, EdgeComplete G Y c e := by
  obtain ⟨e, he, hce, hze⟩ := h.symm.exists_adj_not_adj hw
  exact ⟨⟨h.right_mem, h.ne.symm, h.not_adj⟩, e, ⟨he, fun hez => h.not_adj (hez ▸ hce).symm, hze⟩,
    hce, h.vertexComplete_right, h.vertexComplete_of_adj e he (Or.inr hce)⟩

/-- Let `G` be in `F₆` with no balanced skew partition. Then there is a path from a neighbour of `z`
to the far part of the rim. Since there is no skew partition, some path joins `z` to `c` such that
no internal vertex is in `Y` or is `Y`-complete. We take a shortest part of this path from a
neighbour of `z` to a vertex with a neighbour in the far part of the rim. -/
theorem IsTwoTriples.exists_isPathToRim [Finite V] (h : IsTwoTriples G C Y z c)
    (hw : IsWheel G C Y) (hG : InF6 G) (hbsp : ¬ AdmitsBalancedSkewPartition G) :
    ∃ F y v, IsPathToRim G C Y z F y v := by
  obtain ⟨hc, e, he, hce⟩ := h.exists_farRim hw
  obtain ⟨T, hT, hTint⟩ := hw.exists_path_interior_notMem hG hbsp h.left_mem h.right_mem
  have hT2 := hT.two_le_length_of_ends_ne h.ne
  obtain ⟨F, y, v, hF, hFT, hFz, hFv⟩ := (hT.tail hT2).exists_subpath_between
    (L := G.Adj z) (R := fun u => ∃ a ∈ farRim G C z, G.Adj u a) (hT.adj_second hT2)
    ⟨e, he, hce.1⟩
  obtain ⟨hyF, hvF⟩ := hF.ends_mem
  -- A vertex of `F` in the far part of the rim has a neighbour there, so it is `v`. The vertex
  -- before `v` on `F` then has a neighbour in the far part too.
  have hfar : ∀ u ∈ F, u ∉ farRim G C z := fun u hu huf => by
    obtain ⟨x₀, x₁, hz⟩ := hw.isHoleList.exists_isRimNeighbours h.left_mem
    have hconn := hz.connectedSet_farRim hw.isHoleList (Nat.le_of_succ_le hw.six_le_length)
    obtain ⟨w, hw, huw⟩ : ∃ w ∈ farRim G C z, G.Adj u w := by
      rcases eq_or_ne u c with rfl | huc
      exacts [⟨e, he, hce.1⟩, hconn.exists_adj huf hc huc]
    obtain rfl := (hFv u hu).mp ⟨w, hw, huw⟩
    have hadj := hF.adj_penultimate (hF.two_le_length_of_ends_ne fun hyu =>
      huf.2.2 ((hFz u hu).mpr hyu.symm))
    exact hadj.ne ((hFv _ (List.getElem_mem _)).mp ⟨u, huf, hadj.symm⟩).symm
  refine ⟨F, y, v, hF, fun u hu => ?_, hFz, hFv⟩
  obtain ⟨huT, huz⟩ := hT.mem_tail_iff.mp (hFT u hu)
  obtain ⟨huY, huc⟩ := hTint u (hT.mem_interior_iff.mpr ⟨huT, huz, fun he => hfar u hu (he ▸ hc)⟩)
  exact ⟨fun huC => hfar u hu ⟨huC, huz, fun hzu =>
    huc (h.vertexComplete_of_adj u huC (Or.inl hzu))⟩, huY, huc⟩

/-- Let `(C, Y)` be an optimal wheel in a graph of the class `F₈` with no balanced skew partition.
Then the vertex `y` is not adjacent to both rim neighbours of `z`, because `z` has no tail. -/
theorem IsPathToRim.not_adj_both [Finite V] (hF : IsPathToRim G C Y z F y v)
    (h : IsTwoTriples G C Y z c) (hG : InF8 G) (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (hopt : OptimalWheel G C Y) {x₀ x₁ : V} (hz : IsRimNeighbours G C z x₀ x₁) :
    ¬ (G.Adj y x₀ ∧ G.Adj y x₁) := by
  rintro ⟨hy₀, hy₁⟩
  obtain ⟨a, ha, hva⟩ := (hF.exists_adj_iff v hF.isPathFrom.ends_mem.2).mpr rfl
  obtain ⟨-, e, he, hce⟩ := h.exists_farRim hopt.toIsWheel
  have hc := (h.exists_farRim hopt.toIsWheel).1
  have hzy := (hF.adj_iff y hF.isPathFrom.ends_mem.1).mpr rfl
  have hT : IsPathFrom G (z :: (F ++ [a])) z a :=
    hF.isPathFrom.cons_concat hzy hva.symm ha.2.2 ha.2.1.symm
      (fun u hu huy hzu => huy ((hF.adj_iff u hu).mp hzu))
      fun u hu huv hau => huv ((hF.exists_adj_iff u hu).mp ⟨a, ha, hau.symm⟩)
  refine not_isTail_of_optimalWheel hG hbsp hopt z x₀ x₁ (z :: (F ++ [a]))
    ⟨hopt.toIsWheel, hz, fun u hu => ?_, ⟨a, hz.sdiff_eq_farRim ▸ ha, hT⟩, ?_,
      ⟨c, hz.sdiff_eq_farRim ▸ hc, e, hz.sdiff_eq_farRim ▸ he, hce⟩, ?_, fun u hu => ?_⟩
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨hz.adj_left.ne, hz.adj_right.ne⟩
    rcases List.mem_append.mp hu with hu | hu
    · exact ⟨fun he => (hF.notMem u hu).1 (he ▸ hz.left_mem),
        fun he => (hF.notMem u hu).1 (he ▸ hz.right_mem)⟩
    · obtain rfl := List.mem_singleton.mp hu
      exact ⟨fun he => ha.2.2 (he ▸ hz.adj_left), fun he => ha.2.2 (he ▸ hz.adj_right)⟩
  · rintro u (rfl | rfl | rfl)
    exacts [h.vertexComplete_left, h.vertexComplete_of_adj _ hz.left_mem (Or.inl hz.adj_left),
      h.vertexComplete_of_adj _ hz.right_mem (Or.inl hz.adj_right)]
  · obtain ⟨w, R, rfl⟩ := List.exists_cons_of_ne_nil hF.isPathFrom.ne_nil
    obtain rfl : w = y := by simpa using hF.isPathFrom.head?_eq
    exact ⟨w, R ++ [a], rfl, hy₀, hy₁⟩
  · obtain ⟨hu, huz, hua⟩ := hT.mem_interior_iff.mp hu
    have huF : u ∈ F := by simpa [huz, hua] using hu
    exact (hF.notMem u huF).2

/-- Let `(C, Y)` be an optimal wheel in a graph of the class `F₈` with no balanced skew partition.
Then the path `F` has at least two vertices. Suppose `y = v`. Every rim vertex other than `z` and
`c` has opposite wheel parity to `z`, so `c` is the only neighbour of `y` in the far part of the
rim. Let `D` be the side of the rim from a neighbour `x` of `z` to `c`. If `y` is adjacent to `x`,
then `y` and `D` form an odd hole. Otherwise `y`, `z` and `D` form a hole, and `zx` is a
`Y`-complete edge that meets no other `Y`-complete edge of this hole. This gives an odd wheel, since
`c` is also `Y`-complete. -/
theorem IsPathToRim.first_ne_last [Finite V] (hF : IsPathToRim G C Y z F y v)
    (h : IsTwoTriples G C Y z c) (hG : InF8 G) (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (hopt : OptimalWheel G C Y) : y ≠ v := by
  rintro rfl
  have hyF := hF.isPathFrom.ends_mem.1
  obtain ⟨hyC, hyY, hync⟩ := hF.notMem y hyF
  have hzy := (hF.adj_iff y hyF).mpr rfl
  have hw := hopt.toIsWheel
  have hyfar : ∀ a ∈ farRim G C z, G.Adj y a → a = c := fun a ha hya => by_contra fun hac =>
    ha.2.2 (adj_of_opposite hG.toInF6 hopt (not_exists_kite_of_optimalWheel G hG hbsp C Y hopt)
      ⟨h.oppositeWheelParity hw hG.isBerge ha.1 ha.2.1 hac, hyC, hyY, hync, hzy.symm, hya⟩)
  have hyc : G.Adj y c := by
    obtain ⟨a, ha, hya⟩ := (hF.exists_adj_iff y hyF).mpr rfl
    exact hyfar a ha hya ▸ hya
  obtain ⟨x, hx, hzx, hcx⟩ := h.exists_adj_not_adj hw
  obtain ⟨D, hD, heven, h4, hDC, hDz⟩ := h.exists_path hw hG.isBerge hx hzx hcx
  have hyD : ∀ u ∈ D, G.Adj y u → u = x ∨ u = c := fun u hu hyu =>
    or_iff_not_imp_left.mpr fun hux =>
      hyfar u ⟨(hDC u hu).1, (hDC u hu).2, fun hzu => hux ((hDz u hu).mp hzu)⟩ hyu
  have hyD' : y ∉ D := fun hy => hyC (hDC y hy).1
  by_cases hyx : G.Adj y x
  · have hH := hD.isHoleList_cons (by simp only [pathLength]; omega) hyx hyc hyD'
      fun u hu hyu => by
        obtain ⟨hu, hux, huc⟩ := hD.mem_interior_iff.mp hu
        exact (hyD u hu hyu).elim hux huc
    exact Nat.not_even_iff_odd.mpr heven.add_one (by simpa using hG.isBerge.even_of_isHoleList hH)
  · have hzD := hD.cons_of_seesOnly ⟨fun hz => (hDC z hz).2 rfl, hDz⟩
    have hH := hzD.isHoleList_cons (by simp only [pathLength_cons]; omega) hzy.symm
      hyc (by simp [hzy.ne', hyD']) fun u hu hyu => by
        obtain ⟨hu, huz, huc⟩ := hzD.mem_interior_iff.mp hu
        rcases hyD u ((List.mem_cons.mp hu).resolve_left huz) hyu with rfl | rfl
        exacts [hyx hyu, huc rfl]
    have hmem : ∀ u ∈ y :: z :: D, u = y ∨ u = z ∨ u ∈ D := by simp
    refine (h.eq_of_vertexComplete_of_hole hw hG.isBerge hG.not_isOddWheel hx hzx hcx hH
      (by simp only [List.length_cons]; omega) (by simp)
      (by simp [hD.ends_mem.1]) (fun u hu huC hzu => ?_) (fun u hu huC => ?_) c
      (by simp [hD.ends_mem.2]) h.vertexComplete_right).elim
      (fun hcz => h.ne hcz.symm) fun hcx' => h.not_adj (hcx' ▸ hzx)
    · rcases hmem u hu with rfl | rfl | hu
      exacts [(hyC huC).elim, (G.irrefl hzu).elim, (hDz u hu).mp hzu]
    · rcases hmem u hu with rfl | rfl | hu
      exacts [⟨hyY, hync⟩, (huC h.left_mem).elim, (huC (hDC u hu).1).elim]

/-- Let `(C, Y)` be an optimal wheel in a graph of the class `F₈` with no balanced skew partition.
Then the vertex `y` has no neighbour in the far part of the rim. -/
theorem IsPathToRim.not_adj_first [Finite V] (hF : IsPathToRim G C Y z F y v)
    (h : IsTwoTriples G C Y z c) (hG : InF8 G) (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (hopt : OptimalWheel G C Y) : ∀ a ∈ farRim G C z, ¬ G.Adj y a := fun a ha hya =>
  hF.first_ne_last h hG hbsp hopt
    ((hF.exists_adj_iff y hF.isPathFrom.ends_mem.1).mp ⟨a, ha, hya⟩)

/-- The graph used in the witness below: the hole `0, 1, …, 5`, the path `0, 7, 8, 3`, and the
isolated vertex `6`. -/
private def pathToRimWitnessGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun a b =>
    (a.val < 6 ∧ b.val < 6 ∧ b.val = (a.val + 1) % 6) ∨ (a = 0 ∧ b = 7) ∨ (a = 7 ∧ b = 8) ∨
      (a = 8 ∧ b = 3)

private instance : DecidableRel pathToRimWitnessGraph.Adj := fun a b => by
  unfold pathToRimWitnessGraph; infer_instance

/-- In the witness graph, the path `7, 8` runs from a neighbour of `0` to a neighbour of `3`, which
is in the far part of the rim. -/
example : IsPathToRim pathToRimWitnessGraph [0, 1, 2, 3, 4, 5] {6} 0 [7, 8] 7 8 where
  isPathFrom := isPathFrom_pair (by decide)
  notMem := by simp only [vertexComplete_singleton, Set.mem_singleton_iff]; decide
  adj_iff := by decide
  exists_adj_iff := by simp only [farRim, Set.mem_ofPred_eq]; decide

end PaperLib.PerfectGraph
