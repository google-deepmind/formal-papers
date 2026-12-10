/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.CompleteEdgeExtraPair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.TrackRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Complete edges near a triad

At a triad the two non-complete edges are the only edges of `X₁` and `X₂` there. This file turns the
meeting property of the odd case into statements about one edge and one triad. It also gives facts
about branches at branch-vertices used in the odd case.

## Main results

* `complete_meets_noncomplete_at_triad`: a complete edge meets a noncomplete edge at a triad
* `long_branch_at_triad`: a branch whose first edge meets a noncomplete edge at a triad has length
  two
* `exists_branch_through_incident_edge`: an edge at a branch-vertex starts a branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- At a triad, every `Y`-complete edge meets one of the two non-complete edges at the triad, when
`Q` is odd. -/
theorem complete_meets_noncomplete_at_triad
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQodd : Odd (pathLength Q))
    (v : Fin n) (hv : Triad G H K φ Y v)
    (g : Sym2 (Fin n)) (hgX : g ∈ completeEdges G H K φ Y) :
    ∃ a : Sym2 (Fin n),
      a ∈ incidentEdges H v ∧ a ∉ completeEdges G H K φ Y ∧ MeetEdges g a := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, ⟨a₁, ha₁, -⟩, ⟨a₂, ha₂, -⟩⟩ :=
    triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy v hv
  obtain ⟨-, -, -, hXX₁, hXX₂, -, -, -⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have hmeet : MeetEdges a₁ a₂ := by
    intro hd
    exact hd v ⟨ha₁.1.2, ha₂.1.2⟩
  have hm := complete_edge_meets_extra_pair_of_odd_antipath
    G hG H K φ Y hYmajor y₁ y₂ Q hQ hQY hy hQodd
      a₁ a₂ g ha₁.2 ha₂.2 hmeet hgX
  rcases hm with hm | hm
  · exact ⟨a₁, ha₁.1, Set.disjoint_right.mp hXX₁ ha₁.2, hm⟩
  · exact ⟨a₂, ha₂.1, Set.disjoint_right.mp hXX₂ ha₂.2, hm⟩

/-- Two distinct non-complete edges at a branch-vertex lie one in `X₁` and one in `X₂`. So, when `Q`
is odd, every `Y`-complete edge meets one of them. -/
theorem complete_meets_one_of_two_noncomplete
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQodd : Odd (pathLength Q))
    (v : Fin n) (hv : v ∈ branchVertices H)
    (a₁ a₂ : Sym2 (Fin n)) (ha₁ : a₁ ∈ incidentEdges H v)
    (ha₂ : a₂ ∈ incidentEdges H v) (ha₁a₂ : a₁ ≠ a₂)
    (ha₁X : a₁ ∉ completeEdges G H K φ Y)
    (ha₂X : a₂ ∉ completeEdges G H K φ Y)
    (g : Sym2 (Fin n)) (hgX : g ∈ completeEdges G H K φ Y) :
    MeetEdges g a₁ ∨ MeetEdges g a₂ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, hXX₁, hXX₂, hX₁X₂, hsat₁, hsat₂⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have split (Xi : Set (Sym2 (Fin n)))
      (hsat : SaturatesLineGraph H (completeEdges G H K φ Y ∪ Xi)) :
      a₁ ∈ Xi ∨ a₂ ∈ Xi := by
    by_contra h
    simp only [not_or] at h
    have h₁ : a₁ ∉ completeEdges G H K φ Y ∪ Xi := by simp [ha₁X, h.1]
    have h₂ : a₂ ∉ completeEdges G H K φ Y ∪ Xi := by simp [ha₂X, h.2]
    exact ha₁a₂ (hsat v hv ⟨ha₁, h₁⟩ ⟨ha₂, h₂⟩)
  have hs₁ := split (extraEdges G H K φ Y y₁) hsat₁
  have hs₂ := split (extraEdges G H K φ Y y₂) hsat₂
  have hmeet : MeetEdges a₁ a₂ := by
    intro hd
    exact hd v ⟨ha₁.2, ha₂.2⟩
  rcases hs₁ with ha₁X₁ | ha₂X₁ <;> rcases hs₂ with ha₁X₂ | ha₂X₂
  · exact False.elim ((Set.disjoint_left.mp hX₁X₂ ha₁X₁) ha₁X₂)
  · exact complete_edge_meets_extra_pair_of_odd_antipath
      G hG H K φ Y hYmajor y₁ y₂ Q hQ hQY hy hQodd
        a₁ a₂ g ha₁X₁ ha₂X₂ hmeet hgX
  · have hm := complete_edge_meets_extra_pair_of_odd_antipath
      G hG H K φ Y hYmajor y₁ y₂ Q hQ hQY hy hQodd
        a₂ a₁ g ha₂X₁ ha₁X₂ (by
          intro hd
          apply hmeet
          intro w hw
          exact hd w ⟨hw.2, hw.1⟩) hgX
    exact hm.elim Or.inr Or.inl
  · exact False.elim ((Set.disjoint_left.mp hX₁X₂ ha₂X₁) ha₂X₂)

/-- Let a branch of length at least two end at a triad. If its first edge must meet a non-complete
edge at the triad, then the branch has length two and the complete edge chosen at the triad lies
outside the branch. -/
theorem long_branch_at_triad
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQodd : Odd (pathLength Q))
    (B : List (Fin n)) (b c : Fin n) (e f : Sym2 (Fin n))
    (hB : IsBranch H B) (hfrom : IsTrackFrom H B b c)
    (hlong : 1 < trackLength B)
    (heB : e ∈ trackEdges B) (heb : b ∈ e)
    (heX : e ∈ completeEdges G H K φ Y)
    (hfinc : f ∈ incidentEdges H c) (hfX : f ∈ completeEdges G H K φ Y)
    (hctriad : Triad G H K φ Y c) :
    trackLength B = 2 ∧ f ∉ trackEdges B := by
  have := Fintype.ofFinite V
  classical
  have hpos : 1 ≤ trackLength B := by omega
  have hbc : b ≠ c := track_ends_ne hfrom hpos
  obtain ⟨a, hainc, haX, hmea⟩ :=
    complete_meets_noncomplete_at_triad G hG H K φ Y hYmajor hmin
      y₁ y₂ Q hQ hQY hy hQodd c hctriad e heX
  have haB : a ∈ trackEdges B := by
    by_contra haout
    obtain ⟨w, hwe, hwa⟩ := exists_common_end hmea
    rcases external_edge_meets_branch_at_end
        hB hfrom heB hainc.1 haout hwa hwe with hwb | hwc
    · have haeq : a = s(b, c) := eq_sym2_of_mem_mem hbc (hwb ▸ hwa) hainc.2
      have hadj : H.Adj b c := by
        apply H.mem_edgeSet.mp
        rw [← haeq]
        exact hainc.1
      exact (branchEnds_ne_and_not_adj
        J hJ H hsub.1 B b c hB hfrom (by omega)).2.2.2 hadj
    · have heq : e = s(b, c) := eq_sym2_of_mem_mem hbc heb (hwc ▸ hwe)
      have hadj : H.Adj b c := by
        apply H.mem_edgeSet.mp
        rw [← heq]
        obtain ⟨i, hi, rfl⟩ := heB
        exact hfrom.adj i hi
      exact (branchEnds_ne_and_not_adj
        J hJ H hsub.1 B b c hB hfrom (by omega)).2.2.2 hadj
  have hle : trackLength B ≤ 2 :=
    trackLength_le_two_of_end_edges_meet hfrom hpos heB heb haB hainc.2 hmea
  have hlen : trackLength B = 2 := by omega
  refine ⟨hlen, ?_⟩
  intro hfB
  have hlist : 2 ≤ B.length := by simp only [trackLength] at hpos; omega
  have hfa := (trackEdge_at_last hfrom hlist hfB hfinc.2).trans
    (trackEdge_at_last hfrom hlist haB hainc.2).symm
  apply haX
  rwa [← hfa]

/-- If the complete edge at the far end of a long branch meets its first edge, it is the last
edge of that branch, and the branch has length two. -/
theorem same_branch_complete_shape
    {U W : Type*} [Finite U] [Finite W]
    (J : SimpleGraph U) (hJ : IsKConnected J 3) (H : SimpleGraph W)
    (hsub : IsSubdivision J H)
    (B : List W) (b c : W) (e f : Sym2 W)
    (hB : IsBranch H B) (hfrom : IsTrackFrom H B b c)
    (hlong : 1 < trackLength B)
    (heB : e ∈ trackEdges B) (heb : b ∈ e)
    (hfinc : f ∈ incidentEdges H c) (hef : e ≠ f) (hmeet : MeetEdges f e) :
    trackLength B = 2 ∧ f ∈ trackEdges B := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  have hpos : 1 ≤ trackLength B := by omega
  have hbc : b ≠ c := track_ends_ne hfrom hpos
  have hfB : f ∈ trackEdges B := by
    by_contra hfout
    obtain ⟨w, hwf, hwe⟩ := exists_common_end hmeet
    rcases external_edge_meets_branch_at_end
        hB hfrom heB hfinc.1 hfout hwf hwe with hwb | hwc
    · have hfeq : f = s(b, c) := eq_sym2_of_mem_mem hbc (hwb ▸ hwf) hfinc.2
      have hadj : H.Adj b c := by
        apply H.mem_edgeSet.mp
        rw [← hfeq]
        exact hfinc.1
      exact (branchEnds_ne_and_not_adj
        J hJ H hsub B b c hB hfrom (by omega)).2.2.2 hadj
    · have heq : e = s(b, c) := eq_sym2_of_mem_mem hbc heb (hwc ▸ hwe)
      have hadj : H.Adj b c := by
        apply H.mem_edgeSet.mp
        rw [← heq]
        obtain ⟨i, hi, rfl⟩ := heB
        exact hfrom.adj i hi
      exact (branchEnds_ne_and_not_adj
        J hJ H hsub B b c hB hfrom (by omega)).2.2.2 hadj
  have hmeet' : MeetEdges e f := by
    intro hd
    apply hmeet
    intro w hw
    exact hd w ⟨hw.2, hw.1⟩
  have hle := trackLength_le_two_of_end_edges_meet
    hfrom hpos heB heb hfB hfinc.2 hmeet'
  exact ⟨by omega, hfB⟩

/-- Every edge at a branch-vertex of a subdivision of a 3-connected graph lies on a branch that
starts at that vertex. -/
theorem exists_branch_through_incident_edge
    {U W : Type*} [Finite U] [Finite W]
    (J : SimpleGraph U) (hJ : IsKConnected J 3) (H : SimpleGraph W)
    (hsub : IsSubdivision J H) (b : W) (hb : b ∈ branchVertices H)
    (e : Sym2 W) (he : e ∈ incidentEdges H b) :
    ∃ (B : List W) (c : W), IsBranch H B ∧ e ∈ trackEdges B ∧ IsTrackFrom H B b c := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hJ
  have hrange : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices
      hι htrack hlen hdisj hnew hdeg
  have hbrange : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range
      htrack hrev hdisj hcover hedges
  have hinterior : ∀ u v : U, J.Adj u v → ∀ w ∈ trackInterior (T u v),
      w ∉ branchVertices H := by
    intro u v huv w hw hwbranch
    exact hnew u v huv w hw (hbrange hwbranch)
  have hTbranch : ∀ u v : U, J.Adj u v → IsBranch H (T u v) := by
    intro u v huv
    exact isBranch_of_ends_branch
      (htrack u v huv) (fun h => huv.ne (hι h)) (hinterior u v huv)
      (hrange ⟨u, rfl⟩) (hrange ⟨v, rfl⟩)
  have heE : e ∈ H.edgeSet := he.1
  rw [hedges] at heE
  simp only [Set.mem_iUnion] at heE
  obtain ⟨u, v, huv, heT⟩ := heE
  have hbT : b ∈ T u v :=
    endpoints_mem_of_mem_trackEdges
      heT he.2
  have hbnotint : b ∉ trackInterior (T u v) := fun hbint => hinterior u v huv b hbint hb
  rcases mem_ends_of_mem
      (htrack u v huv).2.1 (htrack u v huv).2.2 hbT hbnotint with hbU | hbV
  · refine ⟨T u v, ι v, hTbranch u v huv, heT, ?_⟩
    rw [hbU]
    exact htrack u v huv
  · refine ⟨T v u, ι u, hTbranch v u huv.symm, ?_, ?_⟩
    · rw [hrev u v huv, trackEdges_reverse]
      exact heT
    · rw [hbV]
      exact htrack v u huv.symm

end PaperLib.PerfectGraph
