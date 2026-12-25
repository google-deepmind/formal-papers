/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.PathToRim
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.CompleteEndsPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.CompleteHoleEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoKite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.SidePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.OppositeRimNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import Mathlib.Tactic.TypeStar

/-!
# A rim neighbour of `z` that the path misses

Let `F` be the path from a neighbour `y` of `z` to the far part of the rim, as in `IsPathToRim`.
This file shows that some rim neighbour `x` of `z` has no neighbour on `F`, and that every such
vertex `x` is adjacent to `c`.

For the first part, extend `F` at one end by `z` and at the other end by a path through the far part
of the rim to the first `Y`-complete vertex. The ends of the new path are its only `Y`-complete
vertices. If the new path has at least five vertices, the theorem on paths with complete ends gives
`x`. Otherwise `F` has two vertices and is part of an odd hole.

For the second part, suppose `x` is not adjacent to `c`. Then a path from `y` to `x` through `F` and
the far part of the rim closes with `z` to a hole in which `zx` is the only `Y`-complete edge.

## Main results

* `IsPathToRim.exists_forall_not_adj`: some rim neighbour of `z` has no neighbour on `F`
* `IsPathToRim.adj_of_forall_not_adj`: such a rim neighbour is adjacent to `c`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V} {z c y v : V}
  {F : List V}

/-- If `F` has only the vertices `y` and `v`, then some `Y`-complete vertex is adjacent to neither
of them. Suppose not. Let `D` be the side of the rim from a neighbour `x` of `z` to `c`, and let `e`
be the neighbour of `c` on `D`. Then `v` is adjacent to `c` and `e`, so it has no other neighbour on
`D`. Hence `x` is adjacent to `y`, and `D` without `c` closes with `v` and `y` to an odd hole. -/
private theorem IsPathToRim.exists_vertexComplete_not_adj (hF : IsPathToRim G C Y z [y, v] y v)
    (h : IsTwoTriples G C Y z c) (hG : InF8 G) (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (hopt : OptimalWheel G C Y) : ∃ u, VertexComplete G u Y ∧ ¬ G.Adj u y ∧ ¬ G.Adj u v := by
  by_contra! hadj
  have hw := hopt.toIsWheel
  have hyfar := hF.not_adj_first h hG hbsp hopt
  obtain ⟨x, hx, hzx, hcx⟩ := h.exists_adj_not_adj hw
  obtain ⟨D, hD, heven, h4, hDC, hDz⟩ := h.exists_path hw hG.isBerge hx hzx hcx
  -- The path `L` is `D` without `c`.
  obtain ⟨L, rfl⟩ : ∃ L, D = L ++ [c] := List.getLast?_eq_some_iff.mp hD.getLast?_eq
  obtain ⟨e, hE, hcL, hce⟩ := hD.exists_of_concat (by rintro rfl; simp at h4)
  have hLC : ∀ u ∈ L, u ∈ C ∧ u ≠ z ∧ u ≠ c := fun u hu =>
    have ⟨huC, huz⟩ := hDC u (List.mem_append_left _ hu)
    ⟨huC, huz, ne_of_mem_of_not_mem hu hcL⟩
  have heL := hE.ends_mem.2
  have hce' := (hce e heL).mpr rfl
  have hfar : ∀ u ∈ L, u ≠ x → u ∈ farRim G C z := fun u hu hux =>
    ⟨(hLC u hu).1, (hLC u hu).2.1, fun hzu =>
      hux ((hDz u (List.mem_append_left _ hu)).mp hzu)⟩
  have hex : e ≠ x := fun hex => hcx (hex ▸ hce')
  have heY := h.vertexComplete_of_adj e (hLC e heL).1 (Or.inr hce')
  have hvc := (hadj c h.vertexComplete_right fun hcy =>
    hyfar c (h.exists_farRim hw).1 hcy.symm).symm
  have hve := (hadj e heY fun hey => hyfar e (hfar e heL hex) hey.symm).symm
  obtain ⟨hvC, hvY, hvn⟩ := hF.notMem v (by simp)
  have hvE : ∀ u ∈ L, G.Adj v u → u = e := fun u hu hvu => by
    by_contra hue
    obtain ⟨huY, huc' | hue'⟩ := adj_or_adj_of_edgeComplete hG.toInF6 hopt
      (not_exists_kite_of_optimalWheel G hG hbsp C Y hopt) hvC hvY hvn h.right_mem (hLC e heL).1
      ⟨hce', h.vertexComplete_right, heY⟩ hvc hve (hLC u hu).1 hvu (hLC u hu).2.2 hue
    · exact hue ((hce u hu).mp huc'.symm)
    · exact h.not_edgeComplete (hLC u hu) (hLC e heL) ⟨hue', huY, heY⟩
  have hxL := hE.ends_mem.1
  have hxy : G.Adj x y := by_contra fun hxy => hex (hvE x hxL
    (hadj x (h.vertexComplete_of_adj x hx (Or.inl hzx)) hxy).symm).symm
  have hEv := hE.concat hve (fun hv => hvC (hLC v hv).1)
    fun u hu hue hvu => hue (hvE u hu hvu)
  have hyv : G.Adj y v := by
    simpa using hF.isPathFrom.isPathList.adj_succ (i := 0) (by simp)
  rw [List.length_append, List.length_singleton] at heven h4
  have hH := hEv.isHoleList_cons (by grind [pathLength]) hxy.symm hyv
    (fun hy => (List.mem_append.mp hy).elim (fun hy => (hF.notMem y (by simp)).1 (hLC y hy).1)
      fun hy => hyv.ne (List.mem_singleton.mp hy))
    fun u hu hyu => by
      obtain ⟨hu, hux, huv⟩ := hEv.mem_interior_iff.mp hu
      exact hyfar u (hfar u (by simpa [huv] using hu) hux) hyu
  have hodd := hG.isBerge.even_of_isHoleList hH
  rw [List.length_cons, List.length_append, List.length_singleton] at hodd
  exact Nat.not_even_iff_odd.mpr heven.add_one hodd

omit [Finite V] in
/-- Extend `F` at `y` by `z`, and at `v` by a path `P` through the far part of the rim to its first
`Y`-complete vertex `p`. Then `z` and `p` are the only `Y`-complete vertices of the new path. -/
private theorem IsPathToRim.exists_extension (hF : IsPathToRim G C Y z F y v)
    (h : IsTwoTriples G C Y z c) (hw : IsWheel G C Y) :
    ∃ P, ∃ p ∈ P, (∀ u ∈ P, u ∈ farRim G C z) ∧ IsPathFrom G (z :: (F ++ P)) z p ∧
      ∀ u ∈ z :: (F ++ P), VertexComplete G u Y ↔ u = z ∨ u = p := by
  obtain ⟨hyF, hvF⟩ := hF.isPathFrom.ends_mem
  obtain ⟨x₀, x₁, hz⟩ := hw.isHoleList.exists_isRimNeighbours h.left_mem
  obtain ⟨p, ⟨hp, hpY⟩, P, hP, -, hPA, hPY⟩ := ConnectedSet.exists_path_to_first_target
    (B := {w | VertexComplete G w Y})
    (hz.connectedSet_farRim hw.isHoleList (Nat.le_of_succ_le hw.six_le_length))
    ((hF.exists_adj_iff v hvF).mpr rfl) ⟨c, (h.exists_farRim hw).1, h.vertexComplete_right⟩
    (hF.notMem v hvF).2.2
  have hPtail := fun u => hP.mem_tail_iff (x := u)
  have hfar : ∀ u ∈ P.tail, u ∈ farRim G C z := fun u hu =>
    hPA u ((hPtail u).mp hu).1 ((hPtail u).mp hu).2
  have hL := hF.isPathFrom.append_tail hP
    (fun u hu huP => by_contra fun huv => (hF.notMem u hu).1 (hPA u huP huv).1)
    fun u hu huv w hw hwv huw => huv ((hF.exists_adj_iff u hu).mp ⟨w, hPA w hw hwv, huw⟩)
  have hmem : ∀ u ∈ F ++ P.tail, u ∈ F ∨ u ∈ farRim G C z := fun u hu =>
    (List.mem_append.mp hu).imp_right (hfar u)
  refine ⟨P.tail, p, (hPtail p).mpr ⟨hP.ends_mem.2, fun hpv =>
    (hF.notMem v hvF).1 (hpv ▸ hp.1)⟩, hfar, hL.cons ((hF.adj_iff y hyF).mpr rfl)
    (fun hz => (hmem z hz).elim (fun hz => (hF.notMem z hz).1 h.left_mem) fun hz => hz.2.1 rfl)
    fun u hu huy hzu => (hmem u hu).elim (fun hu => huy ((hF.adj_iff u hu).mp hzu))
      fun hu => hu.2.2 hzu, fun u hu => ⟨fun huY => ?_, ?_⟩⟩
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact Or.inl rfl
    rcases List.mem_append.mp hu with hu | hu
    exacts [((hF.notMem u hu).2.2 huY).elim, Or.inr ((hPY u ((hPtail u).mp hu).1).mp huY)]
  · rintro (rfl | rfl)
    exacts [h.vertexComplete_left, hpY]

/-- Let `(C, Y)` be an optimal wheel in a graph of the class `F₈` with no balanced skew partition.
Then some rim neighbour of `z` has no neighbour on `F`. -/
theorem IsPathToRim.exists_forall_not_adj (hF : IsPathToRim G C Y z F y v)
    (h : IsTwoTriples G C Y z c) (hG : InF8 G) (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (hopt : OptimalWheel G C Y) : ∃ x ∈ C, G.Adj z x ∧ ∀ u ∈ F, ¬ G.Adj x u := by
  have hw := hopt.toIsWheel
  have hlen : 5 ≤ C.length := Nat.le_of_succ_le hw.six_le_length
  have hF2 := hF.isPathFrom.two_le_length_of_ends_ne (hF.first_ne_last h hG hbsp hopt)
  obtain ⟨P, p, hpP, hPfar, hL, hLY⟩ := hF.exists_extension h hw
  have hP1 := List.length_pos_of_mem hpP
  by_cases h5 : F.length + P.length < 4
  · -- The path has four vertices, so `F` has two vertices.
    obtain rfl := hF.isPathFrom.eq_pair_of_length_one (by simp only [pathLength]; omega)
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp (show P.length = 1 by omega)
    obtain rfl := List.mem_singleton.mp hpP
    obtain ⟨u, huY, huy, huv⟩ := hF.exists_vertexComplete_not_adj h hG hbsp hopt
    have hint : ∀ w ∈ interior (z :: ([y, v] ++ [p])), w = y ∨ w = v := by simp [interior]
    obtain ⟨w, hw, huw⟩ := exists_interior_adj_of_odd_path hG.isBerge hL
      ⟨1, rfl⟩ (by simp [pathLength]) hw.anticonnected
      (fun w hw => (hF.notMem w (by simpa using hint w hw)).2.2) h.vertexComplete_left
      ((hLY p (by simp)).mpr (Or.inr rfl)) huY
    rcases hint w hw with rfl | rfl
    exacts [(huy huw).elim, (huv huw).elim]
  obtain ⟨x₀, x₁, hz⟩ := hw.isHoleList.exists_isRimNeighbours h.left_mem
  have hX : ∀ x ∈ ({x₀, x₁} : Set V), x ∈ C ∧ G.Adj z x := by
    rintro x (rfl | rfl)
    exacts [⟨hz.left_mem, hz.adj_left⟩, ⟨hz.right_mem, hz.adj_right⟩]
  have hends : IsCompleteEndsPath G Y {x₀, x₁} (z :: (F ++ P)) z p := by
    refine ⟨Set.disjoint_right.mpr fun x hx => hw.notMem x (hX x hx).1, hw.nonempty,
      ⟨x₀, by simp⟩, hw.anticonnected, anticonnectedSet_pair (hz.not_adj hw.isHoleList),
      fun _ hy x hx => (h.vertexComplete_of_adj x (hX x hx).1 (Or.inl (hX x hx).2) _ hy).symm, hL,
      by simp only [List.length_cons, List.length_append]; omega, fun u hu => ?_, hLY⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨hw.notMem u h.left_mem, fun hu => G.irrefl (hX u hu).2⟩
    rcases List.mem_append.mp hu with hu | hu
    · exact ⟨(hF.notMem u hu).2.1, fun hux => (hF.notMem u hu).1 (hX u hux).1⟩
    · exact ⟨hw.notMem u (hPfar u hu).1, fun hux => (hPfar u hu).2.2 (hX u hux).2⟩
  have hpX : ¬ VertexComplete G p {x₀, x₁} := fun hpX =>
    have hp := hPfar p hpP
    hw.isHoleList.no_four_cycle hlen h.left_mem hz.left_mem hp.1 hz.right_mem
      hp.2.1.symm hz.ne hz.adj_left (hpX x₀ (by simp)).symm (hpX x₁ (by simp)) hz.adj_right.symm
  have hyX : ¬ VertexComplete G y {x₀, x₁} := fun hyX =>
    hF.not_adj_both h hG hbsp hopt hz ⟨hyX x₀ (by simp), hyX x₁ (by simp)⟩
  have hy : (z :: (F ++ P))[1]'(by have := hends.five_le_length; omega) = y := by
    obtain ⟨R, rfl⟩ := List.head?_eq_some_iff.mp hF.isPathFrom.head?_eq
    simp
  obtain ⟨x, hx, hno⟩ := hends.exists_not_adj_tail hG (fun x hx => (hX x hx).2) (by rwa [hy]) hpX
  exact ⟨x, (hX x hx).1, (hX x hx).2, fun u hu => hno u (by simp [hu])
    fun hup => (hF.notMem u hu).1 (hup ▸ (hPfar p hpP).1)⟩

omit [Finite V] in
/-- The vertices of `F` and the far part of the rim form a connected set. -/
private theorem IsPathToRim.connectedSet_union_farRim (hF : IsPathToRim G C Y z F y v)
    (hw : IsWheel G C Y) (hzC : z ∈ C) : ConnectedSet G ({u | u ∈ F} ∪ farRim G C z) := by
  have hvF := hF.isPathFrom.ends_mem.2
  obtain ⟨x₀, x₁, hz⟩ := hw.isHoleList.exists_isRimNeighbours hzC
  obtain ⟨a, ha, hva⟩ := (hF.exists_adj_iff v hvF).mpr rfl
  exact hF.isPathFrom.isPathList.connectedSet_setOf_mem.union
    (hz.connectedSet_farRim hw.isHoleList (Nat.le_of_succ_le hw.six_le_length))
    (Or.inr ⟨v, hvF, a, ha, hva⟩)

omit [Finite V] in
/-- The only neighbour of `z` on `F` and in the far part of the rim is `y`. -/
private theorem IsPathToRim.adj_iff_of_mem_union (hF : IsPathToRim G C Y z F y v) {b : V}
    (hb : b ∈ {u | u ∈ F} ∪ farRim G C z) : G.Adj z b ↔ b = y := by
  rcases hb with hb | hb
  · exact hF.adj_iff b hb
  · exact ⟨fun hzb => (hb.2.2 hzb).elim, fun hby =>
      hby ▸ (hF.adj_iff y hF.isPathFrom.ends_mem.1).mpr rfl⟩

omit [Finite V] in
/-- Let `x` be a rim neighbour of `z` that has no neighbour on `F`, and suppose `y` has no neighbour
in the far part of the rim. Then `z` and some path `S` from `y` to `x` form a hole of length at
least six, where the other vertices of `S` are on `F` or in the far part of the rim. -/
private theorem IsPathToRim.exists_hole (hF : IsPathToRim G C Y z F y v) (hw : IsWheel G C Y)
    (hG : IsBerge G) (hzC : z ∈ C) (hyfar : ∀ a ∈ farRim G C z, ¬ G.Adj y a) {x : V} (hx : x ∈ C)
    (hzx : G.Adj z x) (hxF : ∀ u ∈ F, ¬ G.Adj x u) :
    ∃ S, IsPathFrom G S y x ∧ (∀ u ∈ S, u ≠ x → u ∈ {u | u ∈ F} ∪ farRim G C z) ∧
      IsHoleList G (z :: S) ∧ 6 ≤ (z :: S).length := by
  have hyF := hF.isPathFrom.ends_mem.1
  obtain ⟨w, hxz⟩ := hw.isHoleList.exists_isRimNeighbours_of_adj hx hzC hzx.symm
  have hwfar : w ∈ farRim G C z := ⟨hxz.right_mem, hxz.ne.symm, hxz.not_adj hw.isHoleList⟩
  have hB := hF.connectedSet_union_farRim hw hzC
  obtain ⟨S, hS, hSB⟩ := hB.exists_path_interior_in
    (hB.exists_adj (Or.inl hyF) (Or.inr hwfar) fun he =>
      (hF.notMem y hyF).1 (he ▸ hwfar.1)) ⟨w, Or.inr hwfar, hxz.adj_right⟩
  have hS' : ∀ u ∈ S, u ≠ x → u ∈ {u | u ∈ F} ∪ farRim G C z := fun u hu hux => by
    rcases hS.mem_ends_or_mem_of_interior_subset hSB hu with rfl | rfl | hu
    exacts [Or.inl hyF, (hux rfl).elim, hu]
  -- The path `S` has at least four vertices, because `x` has no neighbour on `F` and `y` has none
  -- in the far part of the rim.
  have h3 := hS.three_le_length_of_not_adj (fun hyx => (hF.notMem y hyF).1 (hyx ▸ hx))
    fun hyx => hxF y hyF hyx.symm
  have h4 : S.length ≠ 3 := fun h3 => by
    obtain ⟨m, rfl, hym, hmx⟩ :=
      hS.exists_eq_triple_of_length_two (by simp only [pathLength]; omega)
    rcases hSB m (by simp [interior]) with hm | hm
    exacts [hxF m hm hmx.symm, hyfar m hm hym]
  have hH := hS.isHoleList_cons (by simp only [pathLength]; omega) ((hF.adj_iff y hyF).mpr rfl) hzx
    (fun hzS => (hS' z hzS hzx.ne).elim (fun hzF => (hF.notMem z hzF).1 hzC) fun hzA => hzA.2.1 rfl)
    fun u hu hzu => (hS.mem_interior_iff.mp hu).2.1 ((hF.adj_iff_of_mem_union (hSB u hu)).mp hzu)
  refine ⟨S, hS, hS', hH, ?_⟩
  obtain ⟨m, hm⟩ := hG.even_of_isHoleList hH
  simp only [List.length_cons] at hm ⊢
  omega

/-- Let `(C, Y)` be an optimal wheel in a graph of the class `F₈` with no balanced skew partition.
Let `x` be a rim neighbour of `z` that has no neighbour on `F`. Then `x` is adjacent to `c`. Suppose
not. By `IsPathToRim.exists_hole`, `z` and some path `S` from `y` to `x` through `F` and the far
part of the rim form a hole of length at least six. Its only `Y`-complete vertices are `z` and `x`.
This contradicts `false_of_complete_hole_edge`. -/
theorem IsPathToRim.adj_of_forall_not_adj (hF : IsPathToRim G C Y z F y v)
    (h : IsTwoTriples G C Y z c) (hG : InF8 G) (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (hopt : OptimalWheel G C Y) {x : V} (hx : x ∈ C) (hzx : G.Adj z x)
    (hxF : ∀ u ∈ F, ¬ G.Adj x u) : G.Adj c x := by
  by_contra hcx
  have hw := hopt.toIsWheel
  have hyfar := hF.not_adj_first h hG hbsp hopt
  have hyF := hF.isPathFrom.ends_mem.1
  have hyC := (hF.notMem y hyF).1
  have hyx : y ≠ x := fun he => hyC (he ▸ hx)
  obtain ⟨S, hS, hSB, hH, h6⟩ := hF.exists_hole hw hG.isBerge h.left_mem hyfar hx hzx hxF
  obtain ⟨hyS, hxS⟩ := hS.ends_mem
  obtain ⟨x', hz⟩ := hw.isHoleList.exists_isRimNeighbours_of_adj h.left_mem hx hzx
  obtain ⟨w, hxz⟩ := hw.isHoleList.exists_isRimNeighbours_of_adj hx h.left_mem hzx.symm
  have hwfar : w ∈ farRim G C z := ⟨hxz.right_mem, hxz.ne.symm, hxz.not_adj hw.isHoleList⟩
  have hxB : ∀ b ∈ {u | u ∈ F} ∪ farRim G C z, G.Adj x b ↔ b = w := by
    refine fun b hb => ⟨fun hxb => ?_, fun hbw => hbw ▸ hxz.adj_right⟩
    rcases hb with hb | hb
    exacts [(hxF b hb hxb).elim, (hxz.eq_or_eq b hb.1 hxb).resolve_left hb.2.1]
  have hoff : ∀ u ∈ z :: S, u ∉ C → u ∈ F := fun u hu huC =>
    (hSB u ((List.mem_cons.mp hu).resolve_left fun huz => huC (huz ▸ h.left_mem))
      fun hux => huC (hux ▸ hx)).resolve_right fun huA => huC huA.1
  have hxY := h.vertexComplete_of_adj x hx (Or.inl hzx)
  have hHY := h.eq_of_vertexComplete_of_hole hw hG.isBerge hG.not_isOddWheel hx hzx hcx hH h6
    (by simp) (by simp [hxS])
    (fun u hu huC hzu => by_contra fun hux => by
      have huS := (List.mem_cons.mp hu).resolve_left hzu.ne'
      exact hyC ((hF.adj_iff_of_mem_union (hSB u huS hux)).mp hzu ▸ huC))
    fun u hu huC => (hF.notMem u (hoff u hu huC)).2
  -- The neighbour of `x` on `S` is `w`.
  have hwS : w ∈ S := by
    obtain ⟨b, hb, hxb⟩ := hS.isPathList.connectedSet_setOf_mem.exists_adj hxS hyS hyx.symm
    exact (hxB b (hSB b hb hxb.ne')).mp hxb ▸ hb
  refine false_of_complete_hole_edge hG.toInF7 hH h6 hw.anticonnected
    (anticonnectedSet_pair (hz.not_adj hw.isHoleList)) ?_ (fun u hu => ?_) (by simp)
    (by simp [hxS]) hzx h.vertexComplete_left hxY (fun u hu huz hux => ?_)
    (hF.connectedSet_union_farRim hw h.left_mem) (fun b hb => ?_)
    (fun _ hb => hF.adj_iff_of_mem_union hb) hxB ⟨Or.inl hyF, by simp [hyS], hyx⟩
    ⟨Or.inr hwfar, by simp [hwS], hwfar.2.1⟩ (fun he => hyC (he ▸ hwfar.1)) (hyfar w hwfar)
  · rintro b hb _ (rfl | rfl)
    exacts [(hxY b hb).symm,
      (h.vertexComplete_of_adj _ hz.right_mem (Or.inl hz.adj_right) b hb).symm]
  · by_cases huC : u ∈ C
    exacts [hw.notMem u huC, (hF.notMem u (hoff u hu huC)).2.1]
  · refine ⟨fun huY => (hHY u hu huY).elim huz hux, fun huX => ?_⟩
    rcases hSB u ((List.mem_cons.mp hu).resolve_left huz) hux with huF | huA
    · exact hxF u huF (huX x (by simp)).symm
    · exact hw.isHoleList.no_four_cycle (Nat.le_of_succ_le hw.six_le_length) h.left_mem hx
        huA.1 hz.right_mem huA.2.1.symm hz.ne hzx (huX x (by simp)).symm (huX x' (by simp))
        hz.adj_right.symm
  · obtain ⟨a, ha, hba⟩ := hw.exists_adj_rim hb z x x'
    exact ⟨a, Or.inr (hz.sdiff_eq_farRim ▸ ha), hba⟩

end PaperLib.PerfectGraph
