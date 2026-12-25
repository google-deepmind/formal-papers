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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleCompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Spokes.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Spokes.Contradiction
import Mathlib.Tactic.TypeStar

/-!
# Consecutive neighbours of opposite wheel parity

Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `v` be a vertex off the wheel that is
not `Y`-complete. Let `P` be a path of the rim whose ends are neighbours of `v` of opposite wheel
parity, and suppose that `v` has no neighbour inside `P`. This file shows that the ends of `P` are
adjacent.

Otherwise `v` closes `P` to a hole with an odd number of `Y`-complete edges. So this hole has
exactly two `Y`-complete vertices, and they are adjacent. The edge between them cuts `P` into two
spokes. One of them has an odd number of vertices and the other one an even number. Two `Y`-complete
edges of the rim have no common end, so one of them lies on the rest of the rim. This is the
situation that `SpokeRim` describes, and it does not occur in `F₆`.

## Main results

* `IsWheel.adj_of_opposite_of_path`: the ends of `P` are adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (step (1) in the proof of 16.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {A B C P R : List V} {Y : Set V}
  {a b c d v : V}

/-- The rim of a wheel is not the hole formed by three paths `A`, `B` and `R`, where `A` and the
reverse of `B` are spokes for `v`, `A` has an odd number of vertices and `B` has an even number. -/
private theorem IsWheel.false_of_spokes (hw : IsWheel G C Y) (hG : InF6 G) (hvC : v ∉ C)
    (hv : ¬ VertexComplete G v Y) (hrim : IsHoleList G (A ++ B ++ R))
    (hmem : ∀ x, x ∈ A ++ B ++ R ↔ x ∈ C) (hP : IsPathFrom G (A ++ B) a b)
    (hA : IsSpoke G Y v A a c) (hB : IsSpoke G Y v B.reverse b d) (hAodd : Odd A.length)
    (hBeven : Even B.length) : False := by
  have hB' : IsPathFrom G B d b := by simpa using hB.isPathFrom.reverse
  have hdB := hB'.ends_mem.1
  have hdb : d ≠ b := by
    rintro rfl
    simp [hB'.eq_singleton_of_self] at hBeven
  have hda : d ≠ a := fun hda => List.disjoint_of_nodup_append hP.nodup
    hA.isPathFrom.ends_mem.1 (hda ▸ hdB)
  have hRodd : Odd R.length := by
    have := hG.isBerge.even_of_isHoleList hrim
    rw [List.length_append, List.length_append] at this
    grind
  have hRne : R ≠ [] := by
    rintro rfl
    simp at hRodd
  have hR := IsPathList.isPathFrom (hrim.append_comm.isPathList_of_append hRne hP.ne_nil)
  generalize R[0]'_ = r at hR
  generalize R[R.length - 1]'_ = s at hR
  -- a complete edge that avoids `c` lies on `R`
  have hedge : ∀ x ∈ C, ∀ y ∈ C, x ≠ c → y ≠ c → EdgeComplete G Y x y → x ∈ R := by
    intro x hx y hy hxc hyc hxy
    have key : ∀ z ∈ C, z ≠ c → VertexComplete G z Y → z = d ∨ z ∈ R := fun z hz hzc hzY => by
      rw [← hmem, List.mem_append, List.mem_append] at hz
      rcases hz with (hz | hz) | hz
      exacts [(hzc ((hA.vertexComplete_iff z hz).mp hzY)).elim,
        Or.inl ((hB.vertexComplete_iff z (List.mem_reverse.mpr hz)).mp hzY), Or.inr hz]
    refine (key x hx hxc hxy.2.1).resolve_left ?_
    rintro rfl
    rcases key y hy hyc hxy.2.2 with rfl | hyR
    · exact hxy.1.ne rfl
    · rcases (hrim.joinedAtEnds_of_append hP hR _ (List.mem_append_right A hdB) _
        hyR).mp hxy.1 with h | h
      exacts [hdb h.1, hda h.1]
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ R, ∃ y ∈ R, EdgeComplete G Y x y := by
    obtain ⟨x, hx, y, hy, hxc, hyc, hxy⟩ := hw.exists_edgeComplete_ne c
    exact ⟨x, hedge x hx y hy hxc hyc hxy, y, hedge y hy x hx hyc hxc hxy.symm, hxy⟩
  -- one of its ends is an internal vertex of `R`
  have hexists : ∃ w ∈ interior R, VertexComplete G w Y := by
    by_contra! hno
    have hends : ∀ z ∈ R, VertexComplete G z Y → z = r ∨ z = s := fun z hz hzY =>
      (hR.eq_or_eq_or_mem_interior hz).imp_right fun h => h.resolve_right fun hz => hno z hz hzY
    have hrs : ¬ G.Adj r s := fun hrs => by
      have := hR.adj_ends_iff.mp hrs
      rw [hR.isPathList.length_eq_pathLength_add_one, this] at hRodd
      exact absurd hRodd (by decide)
    exact no_completeEdge_of_not_adj hends hrs ⟨x, hx, y, hy, hxy⟩
  exact SpokeRim.false_of_inF6 ⟨hrim, fun hvR => hvC ((hmem v).mp hvR), hw.anticonnected, hv, hA,
    hB, hAodd, hBeven, hexists⟩ hG

/-- Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `v` be a vertex off the wheel that
is not `Y`-complete. Let `P` be a path of the rim whose ends `a` and `b` are neighbours of `v` of
opposite wheel parity. If `v` has no neighbour inside `P`, then `a` and `b` are adjacent. This is
step (1) in the proof of statement 16.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem IsWheel.adj_of_opposite_of_path (hw : IsWheel G C Y) (hG : InF6 G)
    (h : SeesOppositeParity G C Y v a b) (hP : IsPathFrom G P a b) (hPC : ∀ x ∈ P, x ∈ C)
    (hint : ∀ x ∈ interior P, ¬ G.Adj v x) : G.Adj a b := by
  by_contra hnadj
  have hBerge := hG.isBerge
  have hC := hw.isHoleList
  obtain ⟨R, hrim, hperm⟩ := hC.exists_append_perm hP.isPathList hPC
  have h3 := hP.three_le_length_of_not_adj h.ne hnadj
  have hH : IsHoleList G (v :: P) := hP.isHoleList_cons (by rw [pathLength]; omega)
    h.adj_left h.adj_right (fun hv => h.notMem_rim (hPC v hv)) hint
  have hodd := (hC.oppositeWheelParity_iff_odd (hw.even_ncard_listCompleteEdges hBerge) hP hPC).mp
    h.toOppositeWheelParity
  -- the hole through `v` and `P` has exactly two complete vertices `c` and `d`
  obtain ⟨-, c, d, hcd, -, hadj⟩ := exactly_one_yEdge_of_odd hBerge hw.anticonnected hH
    ((listCompleteEdges_cons h.not_vertexComplete).symm ▸ hodd)
  have hPY : {x | x ∈ P ∧ VertexComplete G x Y} = {c, d} := by
    rw [← hcd]
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_cons]
    exact ⟨fun hx => ⟨Or.inr hx.1, hx.2⟩, fun hx =>
      ⟨hx.1.resolve_left fun hxv => h.not_vertexComplete (hxv ▸ hx.2), hx.2⟩⟩
  have hvP : ∀ x ∈ P, G.Adj v x → x = a ∨ x = b := fun x hx hvx => by
    rcases hP.eq_or_eq_or_mem_interior hx with h | h | h
    exacts [Or.inl h, Or.inr h, (hint x h hvx).elim]
  have hlen := hBerge.even_of_isHoleList hH
  -- the edge `cd` cuts `P` into two spokes
  obtain ⟨A, B, c, d, rfl, hA, hB⟩ := hP.exists_isSpoke_append h.adj_left h.adj_right hvP hvP
    hPY hadj
  rw [List.length_cons, List.length_append] at hlen
  rcases Nat.even_or_odd A.length with hAlen | hAlen
  · refine hw.false_of_spokes (A := B.reverse) (B := A.reverse) (R := R.reverse) hG h.notMem_rim
      h.not_vertexComplete ?_ (fun x => ?_) (by simpa using hP.reverse) hB
      (by simpa using hA) ?_ ?_
    · simpa using IsHoleList.append_comm (l := R.reverse) (l' := (A ++ B).reverse)
        (by simpa using hrim.reverse)
    · rw [← hperm.mem_iff]
      simp only [List.mem_append, List.mem_reverse]
      tauto
    all_goals
      rw [List.length_reverse]
      grind
  · exact hw.false_of_spokes hG h.notMem_rim h.not_vertexComplete hrim
      (fun x => hperm.mem_iff) hP hA hB hAlen (by grind)

end PaperLib.PerfectGraph
