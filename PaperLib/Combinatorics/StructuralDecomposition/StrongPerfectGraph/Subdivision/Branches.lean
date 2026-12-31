/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Branches of a cyclically 3-connected graph

A cyclically 3-connected graph `H` is a subdivision of a 3-connected graph `J`, and its branches are
the tracks that subdivide the edges of `J`. This file collects what follows for the branches of `H`,
in terms that do not mention `J`. Every edge and every vertex lies on a branch, and the ends of a
branch are branch-vertices. Two branches with a common edge, with two common vertices, or with a
common vertex that is internal to one of them have the same edges. An edge of `H` between two
vertices of a branch is an edge of the branch.

## Main results

* `CyclicallyThreeConnected.exists_branch_of_incident_edge`: every edge at a branch-vertex lies on a
  branch from it
* `CyclicallyThreeConnected.exists_branch_of_mem_edgeSet`,
  `CyclicallyThreeConnected.exists_branch_of_vertex`: every edge and every vertex lies on a branch
* `CyclicallyThreeConnected.ne_and_not_adj_of_no_common_branch`: two vertices on no common branch
* `CyclicallyThreeConnected.branchEnds_mem_branchVertices`: the ends of a branch are branch-vertices
* `CyclicallyThreeConnected.edgesAtBranchVertex_or_edgesInBranch_of_subset_incidenceSet`: edges with
  a common end lie at a branch-vertex or in a branch
* `CyclicallyThreeConnected.trackEdges_eq_of_two_common`,
  `CyclicallyThreeConnected.trackEdges_eq_of_common_edge`,
  `CyclicallyThreeConnected.trackEdges_eq_of_mem_interior`: branches with the same edges
* `CyclicallyThreeConnected.trackEdges_disjoint_of_ne`: different branches have no common edge
* `CyclicallyThreeConnected.mem_trackEdges_of_adj`: an edge with both ends on a branch is an edge of
  the branch
* `CyclicallyThreeConnected.exists_adj_notMem_of_isBranch`: an end of a branch has two neighbours
  off the branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {q r : List W}

/-! ### Every edge and every vertex lies on a branch -/

/-- Every edge at a branch-vertex `b` of a cyclically 3-connected graph lies on a branch starting at
`b`. -/
theorem CyclicallyThreeConnected.exists_branch_of_incident_edge (hc3 : CyclicallyThreeConnected H)
    {b : W} (hb : b ∈ branchVertices H) {e : Sym2 W} (he : e ∈ H.incidenceSet b) :
    ∃ (B : List W) (b' : W), IsBranch H B ∧ e ∈ trackEdges B ∧ IsTrackFrom H B b b' := by
  obtain ⟨n, J, hJ, ι, T, hS⟩ := hc3
  obtain ⟨u, rfl⟩ := hS.branchVertices_subset_range hb
  obtain ⟨v, huv, heT⟩ := hS.edge_at_embedded_vertex he.1 he.2
  exact ⟨T u v, ι v, isBranch_of_isSubdivisionWith hJ.three_le_ncard_neighborSet hS huv, heT,
    hS.track u v huv⟩

/-- Every edge of a cyclically 3-connected graph lies on a branch. -/
theorem CyclicallyThreeConnected.exists_branch_of_mem_edgeSet (hc3 : CyclicallyThreeConnected H)
    {e : Sym2 W} (he : e ∈ H.edgeSet) : ∃ q : List W, IsBranch H q ∧ e ∈ trackEdges q := by
  obtain ⟨n, J, hJ, ι, T, hS⟩ := hc3
  obtain ⟨u, v, huv, heT⟩ := hS.mem_edgeSet_iff.mp he
  exact ⟨T u v, isBranch_of_isSubdivisionWith hJ.three_le_ncard_neighborSet hS huv, heT⟩

/-- Every vertex of a cyclically 3-connected graph lies on a branch, since it has a neighbour. -/
theorem CyclicallyThreeConnected.exists_branch_of_vertex (hc3 : CyclicallyThreeConnected H)
    (c : W) : ∃ q : List W, IsBranch H q ∧ c ∈ q := by
  obtain ⟨x, hx⟩ := hc3.exists_adj c
  obtain ⟨q, hq, he⟩ := hc3.exists_branch_of_mem_edgeSet (H.mem_edgeSet.mpr hx)
  exact ⟨q, hq, (mem_of_mem_trackEdges he).1⟩

/-- Two vertices of a cyclically 3-connected graph that lie on no common branch are distinct and
nonadjacent. -/
theorem CyclicallyThreeConnected.ne_and_not_adj_of_no_common_branch
    (hc3 : CyclicallyThreeConnected H) {c₁ c₂ : W}
    (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) : c₁ ≠ c₂ ∧ ¬ H.Adj c₁ c₂ := by
  refine ⟨?_, fun hadj => ?_⟩
  · rintro rfl
    obtain ⟨q, hq, hc⟩ := hc3.exists_branch_of_vertex c₁
    exact hnb ⟨q, hq, hc, hc⟩
  · obtain ⟨q, hq, he⟩ := hc3.exists_branch_of_mem_edgeSet (H.mem_edgeSet.mpr hadj)
    exact hnb ⟨q, hq, mem_of_mem_trackEdges he⟩

/-! ### The ends of a branch -/

/-- Every branch of a cyclically 3-connected graph has at least two vertices: a one-vertex track is
maximal only at an isolated vertex. -/
theorem CyclicallyThreeConnected.two_le_length_of_isBranch (hc3 : CyclicallyThreeConnected H)
    (hq : IsBranch H q) : 2 ≤ q.length := by
  by_contra! hlt
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp
    (Nat.le_antisymm (Nat.le_of_lt_succ hlt) (List.length_pos_of_ne_nil hq.isTrackList.ne_nil))
  obtain ⟨x, hx⟩ := hc3.exists_adj w
  have hE : trackEdges [w] = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, hi, _⟩ => by simp at hi
  have hmax := hq.maximal [w, x] (isTrackFrom_pair hx).isTrackList (by simp [interior])
    (hE ▸ Set.empty_subset _) (by simp)
  exact (hmax.trans hE).subset (show s(w, x) ∈ _ from ⟨0, by simp, rfl⟩)

/-- The two ends of a branch of a cyclically 3-connected graph are branch-vertices. -/
theorem CyclicallyThreeConnected.branchEnds_mem_branchVertices (hc3 : CyclicallyThreeConnected H)
    (hq : IsBranch H q) {a b : W} (hqe : IsTrackFrom H q a b) :
    a ∈ branchVertices H ∧ b ∈ branchVertices H := by
  have hq2 := hc3.two_le_length_of_isBranch hq
  obtain ⟨n, J, hJ, ι, T, hS⟩ := hc3
  have hdeg := hJ.three_le_ncard_neighborSet
  have hrange := hS.toSubdivWitness.range_subset_branchVertices hdeg
  obtain ⟨u, v, -, rfl, rfl, -⟩ := hS.exists_eq_track_of_isBranch hdeg hq hq2 hqe
  exact ⟨hrange ⟨u, rfl⟩, hrange ⟨v, rfl⟩⟩

/-- In a cyclically 3-connected graph, a set of edges with a common end `w` lies at a branch-vertex
or in a branch. If `w` is not a branch-vertex, then it is an internal vertex of a branch, and all
its edges lie on this branch. -/
theorem CyclicallyThreeConnected.edgesAtBranchVertex_or_edgesInBranch_of_subset_incidenceSet
    (hc3 : CyclicallyThreeConnected H) {X : Set (Sym2 W)} {w : W} (hX : X ⊆ H.incidenceSet w) :
    (∃ b ∈ branchVertices H, X ⊆ H.incidenceSet b) ∨ ∃ q, IsBranch H q ∧ X ⊆ trackEdges q := by
  by_cases hw : w ∈ branchVertices H
  · exact Or.inl ⟨w, hw, hX⟩
  obtain ⟨q, hq, hwq⟩ := hc3.exists_branch_of_vertex w
  refine Or.inr ⟨q, hq, hX.trans (hq.incidenceSet_subset_trackEdges ?_)⟩
  have hqe := hq.isTrackList.isTrackFrom (List.length_pos_of_mem hwq)
  obtain ⟨ha, hb⟩ := hc3.branchEnds_mem_branchVertices hq hqe
  rcases hqe.eq_or_eq_or_mem_interior hwq with h | h | h
  exacts [(hw (h ▸ ha)).elim, (hw (h ▸ hb)).elim, h]

/-! ### Two branches -/

/-- Two branches with two common vertices have the same edges. So there is only one branch through
two given vertices. -/
theorem CyclicallyThreeConnected.trackEdges_eq_of_two_common (hc3 : CyclicallyThreeConnected H)
    (hq : IsBranch H q) (hr : IsBranch H r) {x y : W} (hxy : x ≠ y) (hxq : x ∈ q) (hyq : y ∈ q)
    (hxr : x ∈ r) (hyr : y ∈ r) : trackEdges q = trackEdges r := by
  have hq2 := hc3.two_le_length_of_isBranch hq
  have hr2 := hc3.two_le_length_of_isBranch hr
  obtain ⟨n, J, hJ, ι, T, hS⟩ := hc3
  have hdeg := hJ.three_le_ncard_neighborSet
  obtain ⟨u, v, huv, hqT⟩ := hS.exists_trackEdges_eq_of_isBranch hdeg hq hq2
  obtain ⟨a, b, hab, hrT⟩ := hS.exists_trackEdges_eq_of_isBranch hdeg hr hr2
  rw [hqT, hrT, hS.toSubdivWitness.trackEdges_eq_of_sym2_eq huv
    (hS.toSubdivWitness.same_original_edge_of_two_common huv hab hxy
      (mem_of_trackEdges_subset hq2 hqT.le hxq) (mem_of_trackEdges_subset hq2 hqT.le hyq)
      (mem_of_trackEdges_subset hr2 hrT.le hxr) (mem_of_trackEdges_subset hr2 hrT.le hyr))]

/-- Two branches with a common edge have the same edges. -/
theorem CyclicallyThreeConnected.trackEdges_eq_of_common_edge (hc3 : CyclicallyThreeConnected H)
    (hq : IsBranch H q) (hr : IsBranch H r) {e : Sym2 W} (heq : e ∈ trackEdges q)
    (her : e ∈ trackEdges r) : trackEdges q = trackEdges r := by
  induction e with | _ x y =>
  obtain ⟨hxq, hyq⟩ := mem_of_mem_trackEdges heq
  obtain ⟨hxr, hyr⟩ := mem_of_mem_trackEdges her
  exact hc3.trackEdges_eq_of_two_common hq hr
    (H.mem_edgeSet.mp (hq.isTrackList.trackEdges_subset_edgeSet heq)).ne hxq hyq hxr hyr

/-- Two different branches have no common edge. -/
theorem CyclicallyThreeConnected.trackEdges_disjoint_of_ne (hc3 : CyclicallyThreeConnected H)
    (hq : IsBranch H q) (hr : IsBranch H r) (hne : trackEdges q ≠ trackEdges r) :
    Disjoint (trackEdges q) (trackEdges r) :=
  Set.disjoint_left.mpr fun _ heq her => hne (hc3.trackEdges_eq_of_common_edge hq hr heq her)

/-- Any branch through an interior vertex of another branch has the same edges. -/
theorem CyclicallyThreeConnected.trackEdges_eq_of_mem_interior (hc3 : CyclicallyThreeConnected H)
    (hq : IsBranch H q) (hr : IsBranch H r) {c : W} (hcq : c ∈ interior q) (hcr : c ∈ r) :
    trackEdges q = trackEdges r := by
  obtain ⟨e, he, hce⟩ := exists_mem_trackEdges_of_mem (hc3.two_le_length_of_isBranch hr) hcr
  exact hc3.trackEdges_eq_of_common_edge hq hr
    (hq.incidenceSet_subset_trackEdges hcq ⟨hr.isTrackList.trackEdges_subset_edgeSet he, hce⟩) he

/-- In a cyclically 3-connected graph, an edge with both ends on a branch is an edge of the branch.
-/
theorem CyclicallyThreeConnected.mem_trackEdges_of_adj (hc3 : CyclicallyThreeConnected H)
    (hq : IsBranch H q) {x y : W} (hx : x ∈ q) (hy : y ∈ q) (hxy : H.Adj x y) :
    s(x, y) ∈ trackEdges q := by
  obtain ⟨r, hr, he⟩ := hc3.exists_branch_of_mem_edgeSet (H.mem_edgeSet.mpr hxy)
  obtain ⟨hxr, hyr⟩ := mem_of_mem_trackEdges he
  rwa [hc3.trackEdges_eq_of_two_common hq hr hxy.ne hx hy hxr hyr]

/-- In a cyclically 3-connected graph, an edge that contains both ends of a branch is an edge of the
branch. -/
theorem IsBranch.mem_trackEdges_of_ends_mem (hq : IsBranch H q) (hc3 : CyclicallyThreeConnected H)
    {a b : W} (hqe : IsTrackFrom H q a b) {e : Sym2 W} (he : e ∈ H.edgeSet) (ha : a ∈ e)
    (hb : b ∈ e) : e ∈ trackEdges q := by
  obtain rfl := (Sym2.mem_and_mem_iff
    (hqe.two_le_length_iff.mp (hc3.two_le_length_of_isBranch hq))).mp ⟨ha, hb⟩
  exact hc3.mem_trackEdges_of_adj hq (List.mem_of_mem_head? hqe.head?_eq)
    (List.mem_of_mem_getLast? hqe.getLast?_eq) he

/-- Let `b` be an end of a branch of a cyclically 3-connected graph. For every vertex `a` there is a
neighbour of `b` off the branch and different from `a`, since `b` has at least three neighbours and
only one of them is on the branch. -/
theorem CyclicallyThreeConnected.exists_adj_notMem_of_isBranch (hc3 : CyclicallyThreeConnected H)
    (hq : IsBranch H q) {b b' : W} (hqe : IsTrackFrom H q b b') (a : W) :
    ∃ y ∉ q, y ≠ a ∧ H.Adj b y := by
  have hbq := List.mem_of_mem_head? hqe.head?_eq
  have hon : {v | H.Adj b v ∧ v ∈ q}.Subsingleton := fun x hx y hy =>
    Sym2.congr_right.mp (hqe.edge_eq_of_first_mem (hc3.mem_trackEdges_of_adj hq hbq hx.2 hx.1)
      (hc3.mem_trackEdges_of_adj hq hbq hy.2 hy.1) (by simp) (by simp))
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp fun hsub : H.neighborSet b ⊆ insert a _ => by
    have h := (hc3.branchEnds_mem_branchVertices hq hqe).1.out.trans (Set.encard_le_encard hsub)
    have h' := h.trans ((Set.encard_insert_le _ _).trans
      (add_le_add_left (Set.encard_le_one_iff_subsingleton.mpr hon) 1))
    exact absurd h' (by decide)
  exact ⟨y, fun h => hy' (Or.inr ⟨hy, h⟩), fun h => hy' (Or.inl h), hy⟩

end PaperLib.PerfectGraph
