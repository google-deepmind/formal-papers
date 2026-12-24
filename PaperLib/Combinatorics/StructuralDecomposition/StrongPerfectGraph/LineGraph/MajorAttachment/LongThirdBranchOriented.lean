/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchExternalEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K4AppearanceCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.BranchFourCycleLeaps
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteEdgeExtraPair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteEdgesAtTriad
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ShortDiagonalsSixVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ThirdBranchEndTriad
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# The long third branch case

This file treats the case of the odd antipath argument where `B₃` is long and `f₃` meets `e₁`. The
edge identifications give the four-cycle `b-b₁-b₃-b₂-b`, and the four-cycle case of the major
attachment theorem finishes the proof.

## Main results

* `majorAttachmentOutcome_of_long_third_branch_oriented`: the oriented form of the long third branch
  case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The branch `B₂` has exactly one edge. -/
private theorem pathLength_B₂_eq_one {V : Type*} {G : SimpleGraph V} (hG : IsBerge G)
    {m : ℕ} {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3) {n : ℕ} {H : SimpleGraph (Fin n)}
    {K : Set V} (hsub : IsBipartiteSubdivision J H) {φ : H.lineGraph ≃g SimpleGraph.induce K G}
    {Y : Set V} (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ ⊂ Y, AnticonnectedSet G Y₁ → SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ (v : V), v ∈ Q ↔ v ∈ Y)
    (hy : y₁ ≠ y₂) (hQodd : Odd (pathLength Q)) {b : Fin n} {e₁ e₂ : Sym2 (Fin n)}
    {B₁ B₂ B₃ : List (Fin n)} {b₁ b₂ b₃ : Fin n} {f₂ f₃ : Sym2 (Fin n)}
    (he₁inc : e₁ ∈ H.incidenceSet b) (he₁X₁ : e₁ ∈ extraEdges G H K φ Y y₁)
    (he₂inc : e₂ ∈ H.incidenceSet b) (he₂X₂ : e₂ ∈ extraEdges G H K φ Y y₂) (hB₁ : IsBranch H B₁)
    (he₁B₁ : e₁ ∈ trackEdges B₁) (hfrom₁ : IsTrackFrom H B₁ b b₁) (hB₂ : IsBranch H B₂)
    (he₂B₂ : e₂ ∈ trackEdges B₂) (hfrom₂ : IsTrackFrom H B₂ b b₂) (hfrom₃ : IsTrackFrom H B₃ b b₃)
    (hf₂X : f₂ ∈ completeEdges G H K φ Y) (hf₂inc : f₂ ∈ H.incidenceSet b₂)
    (hf₃X : f₃ ∈ completeEdges G H K φ Y) (hB₁pos : 1 ≤ pathLength B₁)
    (hB₂pos : 1 ≤ pathLength B₂) (hb₂V : b₂ ∈ branchVertices H) (hb₃V : b₃ ∈ branchVertices H)
    (hbb₁ : b ≠ b₁) (hbb₂ : b ≠ b₂) (hbb₃ : b ≠ b₃) (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃)
    (hb₂b₃ : b₂ ≠ b₃) (he₂X : e₂ ∉ completeEdges G H K φ Y) (he₁e₂meet : MeetEdges e₁ e₂)
    (hb₃tri : Triad G H K φ Y b₃) (hB₃two : pathLength B₃ = 2) (hf₃eq : f₃ = s(b₃, b₁))
    (hf₃adj : H.Adj b₁ b₃) :
    pathLength B₂ = 1 := by
  by_contra hne
  have hB₂long : 1 < pathLength B₂ := by omega
  have hm₂ := complete_edge_meets_extra_pair_of_odd_antipath
    G hG H K φ Y hYmajor y₁ y₂ Q hQ hQY hy hQodd
      e₁ e₂ f₂ he₁X₁ he₂X₂ he₁e₂meet hf₂X
  have hf₂e₂ : f₂ ≠ e₂ := fun h => he₂X (h ▸ hf₂X)
  rcases hm₂ with hf₂e₁ | hf₂e₂meet
  · obtain ⟨-, -, hf₂eq⟩ :=
      identify_cross_meeting J hJ H hsub.1 hB₁ hfrom₁ hB₂ hfrom₂
        hB₁pos hB₂pos hb₂V hbb₂.symm hb₁b₂.symm
        he₁B₁ he₁inc.2 he₂B₂ hf₂X.1 hf₂inc.2 hf₂e₂ hf₂e₁
    have hf₂adj : H.Adj b₁ b₂ := by
      apply H.mem_edgeSet.mp
      simpa [hf₂eq, Sym2.eq_swap] using hf₂X.1
    have hb₂b₃nadj : ¬ H.Adj b₂ b₃ := by
      intro hadj
      exact no_triangle_of_bipartite hsub.2 hf₂adj hadj hf₃adj
    obtain ⟨a, hainc, haX, hmeet⟩ :=
      complete_meets_noncomplete_at_triad G hG H K φ Y hYmajor hmin
        y₁ y₂ Q hQ hQY hy hQodd b₃ hb₃tri f₂ hf₂X
    obtain ⟨w, hwf, hwa⟩ := exists_common_end hmeet
    rcases Sym2.mem_iff.mp (hf₂eq ▸ hwf) with hwb₂ | hwb₁
    · have haeq : a = s(b₂, b₃) :=
        eq_sym2_of_mem_mem hb₂b₃ (hwb₂ ▸ hwa) hainc.2
      exact hb₂b₃nadj (H.mem_edgeSet.mp (haeq ▸ hainc.1))
    · have haeq : a = f₃ := by
        have haeq' : a = s(b₁, b₃) :=
          eq_sym2_of_mem_mem hb₁b₃ (hwb₁ ▸ hwa) hainc.2
        rw [haeq', hf₃eq, Sym2.eq_swap]
      exact haX (haeq ▸ hf₃X)
  · obtain ⟨hB₂two, hf₂B₂⟩ := same_branch_complete_shape
      J hJ H hsub.1 B₂ b b₂ e₂ f₂ hB₂ hfrom₂ hB₂long
        he₂B₂ he₂inc.2 hf₂inc hf₂e₂.symm hf₂e₂meet
    obtain ⟨col⟩ :=
      exists_boolColoring_of_isBipartite
          hsub.2
    have hcol₂ : col b = col b₂ :=
      (even_pathLength_iff
        (H := H) (q := B₂) (a := b) (b := b₂) col hfrom₂).mp
        (by rw [hB₂two]; simp)
    have hcol₃ : col b = col b₃ :=
      (even_pathLength_iff
        (H := H) (q := B₃) (a := b) (b := b₃) col hfrom₃).mp
        (by rw [hB₃two]; simp)
    have hb₂b₃nadj : ¬ H.Adj b₂ b₃ := by
      intro hadj
      exact col.valid hadj (hcol₂.symm.trans hcol₃)
    obtain ⟨a, hainc, haX, hmeet⟩ :=
      complete_meets_noncomplete_at_triad G hG H K φ Y hYmajor hmin
        y₁ y₂ Q hQ hQY hy hQodd b₃ hb₃tri f₂ hf₂X
    have haout : a ∉ trackEdges B₂ := by
      intro haB
      exact branch_edge_avoids_other_branchVertex hB₂ hfrom₂ haB hb₃V
        hbb₃.symm hb₂b₃.symm hainc.2
    obtain ⟨w, hwf, hwa⟩ := exists_common_end hmeet
    rcases external_edge_meets_branch_only_at_ends
        hB₂ hfrom₂ hf₂B₂ hainc.1 haout hwa hwf with hwb | hwb₂
    · have hlist₂ : 2 ≤ B₂.length := by
        simp only [pathLength] at hB₂pos
        omega
      have hfhead := trackEdge_at_head hfrom₂ hlist₂ hf₂B₂ (hwb ▸ hwf)
      have hehead := trackEdge_at_head hfrom₂ hlist₂ he₂B₂ he₂inc.2
      exact hf₂e₂ (hfhead.trans hehead.symm)
    · have haeq : a = s(b₂, b₃) :=
        eq_sym2_of_mem_mem hb₂b₃ (hwb₂ ▸ hwa) hainc.2
      exact hb₂b₃nadj (H.mem_edgeSet.mp (haeq ▸ hainc.1))

/-- The branch-vertex `b` has exactly three neighbours in `H`. -/
private theorem ncard_neighborSet_b_eq_three {V : Type*} {G : SimpleGraph V}
    (hG : IsBerge G) {m : ℕ} {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3) {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} (hsub : IsBipartiteSubdivision J H)
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ ⊂ Y, AnticonnectedSet G Y₁ → SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ (v : V), v ∈ Q ↔ v ∈ Y)
    (hy : y₁ ≠ y₂) (hQodd : Odd (pathLength Q)) {b : Fin n} {e₁ e₂ e₃ : Sym2 (Fin n)}
    {B₃ : List (Fin n)} {b₂ b₃ : Fin n} (hbV : b ∈ branchVertices H)
    (he₁inc : e₁ ∈ H.incidenceSet b) (he₁X₁ : e₁ ∈ extraEdges G H K φ Y y₁)
    (he₂inc : e₂ ∈ H.incidenceSet b) (he₂X₂ : e₂ ∈ extraEdges G H K φ Y y₂) (hB₃ : IsBranch H B₃)
    (hfrom₃ : IsTrackFrom H B₃ b b₃) (hb₃V : b₃ ∈ branchVertices H) (hbb₂ : b ≠ b₂) (hbb₃ : b ≠ b₃)
    (hXX₁ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₁))
    (hXX₂ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₂))
    (hX₁X₂ : Disjoint (extraEdges G H K φ Y y₁) (extraEdges G H K φ Y y₂))
    (hsat₁ : SaturatesLineGraph H (completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₁))
    (hsat₂ : SaturatesLineGraph H (completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₂))
    (hB₃two : pathLength B₃ = 2) (he₂eq : e₂ = s(b, b₂)) {a : Sym2 (Fin n)}
    (hainc : a ∈ H.incidenceSet b₃) (haX : a ∉ completeEdges G H K φ Y) (haeq : a = s(b₂, b₃))
    (hB₃len : B₃.length = 3) {d₃ : Sym2 (Fin n)} (hd₃B : d₃ ∈ trackEdges B₃)
    (hd₃inc : d₃ ∈ H.incidenceSet b₃) (he₃first : e₃ = s(B₃[0], B₃[1])) (hd₃ne₃ : d₃ ≠ e₃)
    (hd₃X : d₃ ∉ completeEdges G H K φ Y) (had₃ : a ≠ d₃) :
    (H.neighborSet b).ncard = 3 := by
  by_contra hne
  have hinc4 : 4 ≤ (H.incidenceSet b).ncard := by
    rw [incidenceSet_ncard]
    have hgt : 3 < (H.neighborSet b).ncard :=
      lt_of_le_of_ne (mem_branchVertices_iff.mp hbV) (Ne.symm hne)
    omega
  have hnsub : ¬ H.incidenceSet b ⊆ ({e₁, e₂, e₃} : Set (Sym2 (Fin n))) := by
    intro hs
    have hle := Set.ncard_le_ncard hs (Set.toFinite _)
    have hcard : ({e₁, e₂, e₃} : Set (Sym2 (Fin n))).ncard ≤ 3 := by
      calc
        _ ≤ ({e₂, e₃} : Set (Sym2 (Fin n))).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ ({e₃} : Set (Sym2 (Fin n))).ncard + 2 := by
          have := Set.ncard_insert_le e₂ ({e₃} : Set (Sym2 (Fin n)))
          omega
        _ = 3 := by simp
    omega
  obtain ⟨g, hginc, hgnot⟩ := Set.not_subset.mp hnsub
  have hgne₁ : g ≠ e₁ := fun h => hgnot (by simp [h])
  have hgne₂ : g ≠ e₂ := fun h => hgnot (by simp [h])
  have hgne₃ : g ≠ e₃ := fun h => hgnot (by simp [h])
  have hgX : g ∈ completeEdges G H K φ Y :=
    other_incident_is_complete φ Y y₁ y₂ hbV he₁inc he₁X₁ he₂inc he₂X₂
      hginc hgne₁ hgne₂ hXX₁ hXX₂ hX₁X₂ hsat₁ hsat₂
  have hgm := complete_meets_one_of_two_noncomplete
    G hG H K φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
      b₃ hb₃V a d₃ hainc hd₃inc had₃ haX hd₃X g hgX
  rcases hgm with hga | hgd
  · obtain ⟨w, hwg, hwa'⟩ := exists_common_end hga
    rw [haeq] at hwa'
    rcases Sym2.mem_iff.mp hwa' with hwb₂ | hwb₃'
    · have hgeq : g = e₂ := by
        rw [he₂eq]
        exact eq_sym2_of_mem_mem hbb₂ hginc.2 (hwb₂ ▸ hwg)
      exact hgne₂ hgeq
    · have hgeq : g = s(b, b₃) := eq_sym2_of_mem_mem hbb₃ hginc.2 (hwb₃' ▸ hwg)
      have hadj : H.Adj b b₃ := H.mem_edgeSet.mp (hgeq ▸ hginc.1)
      obtain ⟨-, -, -, hna⟩ := branchEnds_ne_and_not_adj J hJ H hsub.1 B₃ b b₃ hB₃ hfrom₃ (by omega)
      exact hna hadj
  · have hgout : g ∉ trackEdges B₃ := fun hgB =>
      hgne₃ ((trackEdge_at_head hfrom₃ (by omega) hgB hginc.2).trans he₃first.symm)
    obtain ⟨w, hwg, hwd⟩ := exists_common_end hgd
    rcases external_edge_meets_branch_only_at_ends
        hB₃ hfrom₃ hd₃B hginc.1 hgout hwg hwd with hwb | hwb₃'
    · exact hd₃ne₃ ((trackEdge_at_head hfrom₃ (by omega) hd₃B (hwb ▸ hwd)).trans he₃first.symm)
    · have hgeq : g = s(b, b₃) := eq_sym2_of_mem_mem hbb₃ hginc.2 (hwb₃' ▸ hwg)
      have hadj : H.Adj b b₃ := H.mem_edgeSet.mp (hgeq ▸ hginc.1)
      obtain ⟨-, -, -, hna⟩ := branchEnds_ne_and_not_adj J hJ H hsub.1 B₃ b b₃ hB₃ hfrom₃ (by omega)
      exact hna hadj

/-- A track between two of the four branch-vertices that avoids the other two is a branch. -/
private theorem isBranch_of_four_branchVertices_avoid {n : ℕ} {H : SimpleGraph (Fin n)}
    {u v x y : Fin n} {P : List (Fin n)}
    (hbveq : branchVertices H = ({u, v, x, y} : Set (Fin n)))
    (hPfrom : IsTrackFrom H P u v) (huv : u ≠ v)
    (huV : u ∈ branchVertices H) (hvV : v ∈ branchVertices H)
    (havoid : ∀ w ∈ P, w ≠ x ∧ w ≠ y) : IsBranch H P := by
  refine isBranch_of_ends_branch hPfrom huv (fun w hw hwbranch => ?_) huV hvV
  have hwu := ne_head_of_mem_interior hPfrom.nodup hPfrom.head?_eq hw
  have hwv := ne_getLast_of_mem_interior hPfrom.nodup hPfrom.getLast?_eq hw
  have hav := havoid w (interior_subset hw)
  rw [hbveq] at hwbranch
  rcases hwbranch with h | h | h | h
  · exact hwu h
  · exact hwv h
  · exact hav.1 h
  · exact hav.2 h

/-- The branch `D` from `b₂` through `f₂` ends at `b₁` and has length two. -/
private theorem exists_len_two_diagonal_branch {V : Type*} {G : SimpleGraph V}
    (hG : IsBerge G) {m : ℕ} {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3) {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} (hsub : IsBipartiteSubdivision J H)
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ ⊂ Y, AnticonnectedSet G Y₁ → SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y)
    (hy : y₁ ≠ y₂) (hQodd : Odd (pathLength Q)) {b b₁ b₂ b₃ : Fin n}
    {e₁ e₂ f₂ a d₃ : Sym2 (Fin n)} {B₃ : List (Fin n)}
    (hbV : b ∈ branchVertices H) (hb₁V : b₁ ∈ branchVertices H)
    (hb₂V : b₂ ∈ branchVertices H) (hb₃V : b₃ ∈ branchVertices H)
    (hbveq : branchVertices H = ({b, b₁, b₃, b₂} : Set (Fin n)))
    (hbb₁ : b ≠ b₁) (hbb₂ : b ≠ b₂)
    (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃) (hb₂b₃ : b₂ ≠ b₃)
    (he₁inc : e₁ ∈ H.incidenceSet b) (he₁X : e₁ ∉ completeEdges G H K φ Y)
    (he₁eq : e₁ = s(b, b₁)) (hB₁adj : H.Adj b b₁)
    (he₂X : e₂ ∉ completeEdges G H K φ Y) (he₂eq : e₂ = s(b, b₂)) (hB₂adj : H.Adj b b₂)
    (hB₃ : IsBranch H B₃) (hfrom₃ : IsTrackFrom H B₃ b b₃)
    (hf₂X : f₂ ∈ completeEdges G H K φ Y) (hf₂inc : f₂ ∈ H.incidenceSet b₂)
    (hainc : a ∈ H.incidenceSet b₃) (haX : a ∉ completeEdges G H K φ Y)
    (haeq : a = s(b₂, b₃)) (haadj : H.Adj b₂ b₃)
    (hd₃B : d₃ ∈ trackEdges B₃) (hb₃d₃ : b₃ ∈ d₃) (hd₃inc : d₃ ∈ H.incidenceSet b₃)
    (hd₃X : d₃ ∉ completeEdges G H K φ Y) (had₃ : a ≠ d₃) :
    ∃ D : List (Fin n), IsBranch H D ∧ IsTrackFrom H D b₂ b₁ ∧ pathLength D = 2 := by
  obtain ⟨D, c, hD, hf₂D, hDfrom⟩ :=
    exists_branch_through_incident_edge J hJ H hsub.1 b₂ hb₂V f₂ hf₂inc
  have hDpos : 1 ≤ pathLength D := one_le_pathLength_of_mem hf₂D
  have hcV := (branchEnds_mem_branchVertices J hJ H hsub.1 D b₂ c hD hDfrom hDpos).2
  have hb₂c : b₂ ≠ c := track_ends_ne hDfrom hDpos
  have hc : c = b₁ := by
    have hcset : c ∈ ({b, b₁, b₃, b₂} : Set (Fin n)) := hbveq ▸ hcV
    rcases hcset with hcb | hcb₁ | hcb₃ | hcb₂
    · have hDE := trackEdges_eq_singleton_of_length_one hDfrom
        (branch_length_one_of_adj J hJ H hsub.1 hD hDfrom hDpos (hcb ▸ hB₂adj.symm))
      rw [hDE] at hf₂D
      exact False.elim (he₂X
        (by rw [he₂eq, Sym2.eq_swap, ← hcb, ← Set.mem_singleton_iff.mp hf₂D]; exact hf₂X))
    · exact hcb₁
    · have hDE := trackEdges_eq_singleton_of_length_one hDfrom
        (branch_length_one_of_adj J hJ H hsub.1 hD hDfrom hDpos (hcb₃ ▸ haadj))
      rw [hDE] at hf₂D
      exact False.elim (haX (by rw [haeq, ← hcb₃, ← Set.mem_singleton_iff.mp hf₂D]; exact hf₂X))
    · exact False.elim (hb₂c (Set.mem_singleton_iff.mp hcb₂).symm)
  subst c
  have hDlist : 2 ≤ D.length := by simp only [pathLength] at hDpos; omega
  let d : Sym2 (Fin n) := s(D[D.length - 2]'(by omega), D[D.length - 1]'(by omega))
  have hdD : d ∈ trackEdges D := ⟨D.length - 2, by
      omega, by dsimp [d]; congr 1; apply getElem_eq_of_index_eq; omega⟩
  have hdE : d ∈ H.edgeSet := by obtain ⟨i, hi, heq⟩ := hdD; rw [heq]; exact hDfrom.adj i hi
  have hb₁d : b₁ ∈ d := by
    dsimp [d]; rw [← getElem_last_of_getLast? hDfrom.getLast?_eq (by omega)]; simp
  have hdinc : d ∈ H.incidenceSet b₁ := ⟨hdE, hb₁d⟩
  have haoutD : a ∉ trackEdges D := fun haD =>
    branch_edge_avoids_other_branchVertex hD hDfrom haD hb₃V hb₂b₃.symm hb₁b₃.symm
      (by rw [haeq]; simp)
  have hd₃outD : d₃ ∉ trackEdges D := fun hdD' =>
    branch_edge_avoids_other_branchVertex hD hDfrom hdD' hb₃V hb₂b₃.symm hb₁b₃.symm hb₃d₃
  have hdX : d ∉ completeEdges G H K φ Y := fun hdX' => by
    rcases complete_meets_one_of_two_noncomplete G hG H K φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
        b₃ hb₃V a d₃ hainc hd₃inc had₃ haX hd₃X d hdX' with hda | hdd₃
    · obtain ⟨w, hwd, hwa'⟩ := exists_common_end hda
      rcases external_edge_meets_branch_only_at_ends hD hDfrom hdD hainc.1 haoutD hwa' hwd
        with hwb₂ | hwb₁
      · exact no_triangle_of_bipartite hsub.2 hB₂adj.symm hB₁adj
          (H.mem_edgeSet.mp (eq_sym2_of_mem_mem hb₁b₂.symm (hwb₂ ▸ hwd) hb₁d ▸ hdE))
      · rw [haeq] at hwa'
        rcases Sym2.mem_iff.mp hwa' with h | h
        · exact hb₁b₂ (hwb₁.symm.trans h)
        · exact hb₁b₃ (hwb₁.symm.trans h)
    · obtain ⟨w, hwd, hwd₃⟩ := exists_common_end hdd₃
      rcases external_edge_meets_branch_only_at_ends hD hDfrom hdD hd₃inc.1 hd₃outD hwd₃ hwd
        with hwb₂ | hwb₁
      · exact branch_edge_avoids_other_branchVertex hB₃ hfrom₃ hd₃B hb₂V hbb₂.symm hb₂b₃
          (hwb₂ ▸ hwd₃)
      · exact branch_edge_avoids_other_branchVertex hB₃ hfrom₃ hd₃B hb₁V hbb₁.symm hb₁b₃
          (hwb₁ ▸ hwd₃)
  have he₁d : e₁ ≠ d := fun h =>
    branch_edge_avoids_other_branchVertex hD hDfrom hdD hbV hbb₂ hbb₁ (h ▸ he₁inc.2)
  have hf₂d : MeetEdges f₂ d := by
    rcases complete_meets_one_of_two_noncomplete G hG H K φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
        b₁ hb₁V e₁ d ⟨he₁inc.1, by rw [he₁eq]; simp⟩ hdinc he₁d he₁X hdX f₂ hf₂X with hf₂e₁ | h
    · obtain ⟨w, hwf, hwe⟩ := exists_common_end hf₂e₁
      rw [he₁eq] at hwe
      rcases Sym2.mem_iff.mp hwe with hwb | hwb₁
      · have hf₂eq : f₂ = e₂ := by
          rw [he₂eq]; exact eq_sym2_of_mem_mem hbb₂ (hwb ▸ hwf) hf₂inc.2
        exact False.elim (he₂X (hf₂eq ▸ hf₂X))
      · exact False.elim (no_triangle_of_bipartite hsub.2 hB₂adj.symm hB₁adj
          (H.mem_edgeSet.mp (eq_sym2_of_mem_mem hb₁b₂.symm hf₂inc.2 (hwb₁ ▸ hwf) ▸ hf₂X.1)))
    · exact h
  have hDle := pathLength_le_two_of_end_edges_meet hDfrom hDpos hf₂D hf₂inc.2 hdD hb₁d hf₂d
  have hDne : pathLength D ≠ 1 := fun hone => by
    rw [trackEdges_eq_singleton_of_length_one hDfrom hone] at hf₂D
    exact no_triangle_of_bipartite hsub.2 hB₂adj.symm hB₁adj
      (H.mem_edgeSet.mp (Set.mem_singleton_iff.mp hf₂D ▸ hf₂X.1))
  exact ⟨D, hD, hDfrom, by omega⟩

/-- The final step: the four branch-vertices `b, b₁, b₂, b₃` come from four vertices of `J`, so `J`
is `K₄`, and the remaining branches give `MajorAttachmentOutcome`. -/
private theorem outcome_of_four_branchVertices {V : Type*} {G : SimpleGraph V}
    (hG : IsBerge G) {m : ℕ} {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3) {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} (hsub : IsBipartiteSubdivision J H)
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ ⊂ Y, AnticonnectedSet G Y₁ → SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ (v : V), v ∈ Q ↔ v ∈ Y)
    (hy : y₁ ≠ y₂) (hQodd : Odd (pathLength Q)) {b : Fin n} {e₁ e₂ : Sym2 (Fin n)}
    {B₁ B₂ B₃ : List (Fin n)} {b₁ b₂ b₃ : Fin n} {f₂ : Sym2 (Fin n)} (hbV : b ∈ branchVertices H)
    (he₁inc : e₁ ∈ H.incidenceSet b) (hB₁ : IsBranch H B₁) (hfrom₁ : IsTrackFrom H B₁ b b₁)
    (hB₂ : IsBranch H B₂) (hfrom₂ : IsTrackFrom H B₂ b b₂) (hB₃ : IsBranch H B₃)
    (hfrom₃ : IsTrackFrom H B₃ b b₃) (hf₂X : f₂ ∈ completeEdges G H K φ Y)
    (hf₂inc : f₂ ∈ H.incidenceSet b₂) (hB₁pos : 1 ≤ pathLength B₁) (hB₂pos : 1 ≤ pathLength B₂)
    (hB₃pos : 1 ≤ pathLength B₃) (hb₁V : b₁ ∈ branchVertices H) (hb₂V : b₂ ∈ branchVertices H)
    (hb₃V : b₃ ∈ branchVertices H) (hbb₁ : b ≠ b₁) (hbb₂ : b ≠ b₂) (hbb₃ : b ≠ b₃) (hb₁b₂ : b₁ ≠ b₂)
    (hb₁b₃ : b₁ ≠ b₃) (hb₂b₃ : b₂ ≠ b₃) (he₁X : e₁ ∉ completeEdges G H K φ Y)
    (he₂X : e₂ ∉ completeEdges G H K φ Y) (hb₃tri : Triad G H K φ Y b₃)
    (hB₃two : pathLength B₃ = 2) (he₁eq : e₁ = s(b, b₁)) (hB₁adj : H.Adj b b₁)
    (hf₃adj : H.Adj b₁ b₃) (he₂eq : e₂ = s(b, b₂)) (hB₂adj : H.Adj b b₂) {a : Sym2 (Fin n)}
    (hainc : a ∈ H.incidenceSet b₃) (haX : a ∉ completeEdges G H K φ Y) (haeq : a = s(b₂, b₃))
    (haadj : H.Adj b₂ b₃) (hcycle : [b, b₁, b₃, b₂].Nodup)
    {d₃ : Sym2 (Fin n)} (hd₃B : d₃ ∈ trackEdges B₃) (hb₃d₃ : b₃ ∈ d₃)
    (hd₃inc : d₃ ∈ H.incidenceSet b₃) (hd₃X : d₃ ∉ completeEdges G H K φ Y) (had₃ : a ≠ d₃)
    (hbdeg : (H.neighborSet b).ncard = 3) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  obtain ⟨hb₃deg, -, -, -⟩ := triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₃ hb₃tri
  obtain ⟨hJiso, hbveq⟩ := k4_of_four_branchVertices hJ hsub.1 hbV hb₁V hb₃V hb₂V hbb₁ hbb₃
    hbb₂ hb₁b₃ hb₁b₂ hb₂b₃.symm hB₁ hfrom₁ hB₁pos hB₃ hfrom₃ hB₃pos hB₂ hfrom₂ hB₂pos hf₃adj
    haadj.symm hbdeg hb₃deg
  obtain ⟨-, hsub4⟩ := source_is_k4 m J hJ H hsub.1 b b₁ b₃ b₂ hcycle hbveq
  obtain ⟨Bp, Bq, hBpfrom, hBqfrom, hBppos, hBqpos, -, -, hPQdisj,
      hPavoid, hQavoid, hedgeDecomp⟩ :=
    k4_structure hsub4 hsub.2 b b₁ b₃ b₂ hcycle hbveq hB₁adj hf₃adj haadj.symm hB₂adj.symm
  have hbveqP : branchVertices H = ({b₁, b₂, b, b₃} : Set (Fin n)) := by
    rw [hbveq]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hbveqQ : branchVertices H = ({b₃, b, b₁, b₂} : Set (Fin n)) := by
    rw [hbveq]; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hBpbranch := isBranch_of_four_branchVertices_avoid hbveqP hBpfrom hb₁b₂ hb₁V hb₂V hPavoid
  have hBqbranch := isBranch_of_four_branchVertices_avoid hbveqQ hBqfrom hbb₃.symm hb₃V hbV hQavoid
  obtain ⟨ι₄, T₄, hι₄, htrack₄, hlen₄, hrev₄, hdisj₄, hnew₄, hcover₄, hedges₄⟩ := hsub4
  have hdeg₄ := three_le_degree_of_three_connected (⊤ : SimpleGraph (Fin 4)) k4_three_connected
  have hBqEdges := trackEdges_eq_of_same_ends hι₄ htrack₄ hlen₄ hrev₄ hdisj₄ hnew₄ hcover₄ hedges₄
    hdeg₄ hBqbranch (by simp only [pathLength] at hBqpos; omega) hBqfrom
    hB₃ (by simp only [pathLength] at hB₃pos; omega) hfrom₃ hb₃V hbV (Or.inr ⟨rfl, rfl⟩)
  have hBqtwo : pathLength Bq = 2 := by
    rw [← trackEdges_ncard Bq hBqfrom.nodup, hBqEdges, trackEdges_ncard B₃ hfrom₃.nodup, hB₃two]
  obtain ⟨D, hD, hDfrom, hDtwo⟩ := exists_len_two_diagonal_branch hG hJ hsub hYmajor hmin
    hQ hQY hy hQodd hbV hb₁V hb₂V hb₃V hbveq hbb₁ hbb₂ hb₁b₂ hb₁b₃ hb₂b₃
    he₁inc he₁X he₁eq hB₁adj he₂X he₂eq hB₂adj hB₃ hfrom₃ hf₂X hf₂inc
    hainc haX haeq haadj hd₃B hb₃d₃ hd₃inc hd₃X had₃
  have hBpEdges := trackEdges_eq_of_same_ends hι₄ htrack₄ hlen₄ hrev₄ hdisj₄ hnew₄ hcover₄ hedges₄
    hdeg₄ hBpbranch (by simp only [pathLength] at hBppos; omega) hBpfrom
    hD (by simp only [pathLength] at hDtwo; omega) hDfrom hb₁V hb₂V (Or.inr ⟨rfl, rfl⟩)
  have hBptwo : pathLength Bp = 2 := by
    rw [← trackEdges_ncard Bp hBpfrom.nodup, hBpEdges, trackEdges_ncard D hDfrom.nodup, hDtwo]
  have hcard := card_six_of_short_diagonals
    ⟨ι₄, T₄, hι₄, htrack₄, hlen₄, hrev₄, hdisj₄, hnew₄, hcover₄, hedges₄⟩
    b b₁ b₃ b₂ hcycle Bp Bq hBpfrom hBqfrom hBptwo hBqtwo hPQdisj hPavoid hQavoid hedgeDecomp
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hJiso, hcard⟩)))

/-- When `b₃` is a triad, `B₂ = s(b, b₂)` and `B₃` has length two, there is a non-complete edge
`a = s(b₂, b₃)` at `b₃`. -/
private theorem exists_noncomplete_edge_b₂_b₃ {V : Type*} {G : SimpleGraph V}
    (hG : IsBerge G) {n : ℕ} {H : SimpleGraph (Fin n)} (hbip : H.IsBipartite) {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ ⊂ Y, AnticonnectedSet G Y₁ → SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y)
    (hy : y₁ ≠ y₂) (hQodd : Odd (pathLength Q)) {b b₁ b₂ b₃ : Fin n} {B₃ : List (Fin n)}
    {f₂ f₃ : Sym2 (Fin n)} (hb₁b₂ : b₁ ≠ b₂) (hb₂b₃ : b₂ ≠ b₃)
    (hfrom₃ : IsTrackFrom H B₃ b b₃) (hB₃two : pathLength B₃ = 2) (hB₂adj : H.Adj b b₂)
    (hb₃tri : Triad G H K φ Y b₃) (hf₂X : f₂ ∈ completeEdges G H K φ Y)
    (hf₂inc : f₂ ∈ H.incidenceSet b₂) (hf₃X : f₃ ∈ completeEdges G H K φ Y)
    (hf₃inc : f₃ ∈ H.incidenceSet b₃) (hf₃eq : f₃ = s(b₃, b₁)) :
    ∃ a : Sym2 (Fin n), a ∈ H.incidenceSet b₃ ∧ a ∉ completeEdges G H K φ Y ∧
      a = s(b₂, b₃) ∧ H.Adj b₂ b₃ := by
  obtain ⟨a, hainc, haX, hmeet⟩ := complete_meets_noncomplete_at_triad G hG H K φ Y hYmajor hmin
    y₁ y₂ Q hQ hQY hy hQodd b₃ hb₃tri f₂ hf₂X
  obtain ⟨w, hwf, hwa⟩ := exists_common_end hmeet
  have hwb₃ : w ≠ b₃ := fun h => by
    have hf₂f₃ : f₂ = f₃ := hb₃tri.2 ⟨⟨hf₂X.1, h ▸ hwf⟩, hf₂X⟩ ⟨hf₃inc, hf₃X⟩
    have hb₂f₃ : b₂ ∈ f₃ := hf₂f₃ ▸ hf₂inc.2
    rw [hf₃eq] at hb₂f₃
    rcases Sym2.mem_iff.mp hb₂f₃ with h | h
    · exact hb₂b₃ h
    · exact hb₁b₂ h.symm
  have hwb₂ : w = b₂ := by
    by_contra hne
    have hb₂w : H.Adj b₂ w :=
      H.mem_edgeSet.mp (eq_sym2_of_mem_mem (Ne.symm hne) hf₂inc.2 hwf ▸ hf₂X.1)
    have hwb₃adj : H.Adj w b₃ := H.mem_edgeSet.mp (eq_sym2_of_mem_mem hwb₃ hwa hainc.2 ▸ hainc.1)
    obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
    have hcol₃ : col b = col b₃ :=
      (even_pathLength_iff (H := H) (q := B₃) (a := b) (b := b₃) col hfrom₃).mp
        (by rw [hB₃two]; simp)
    exact col.valid hB₂adj (hcol₃.trans (bool_eq_of_ne_ne (col w) (col b₂) (col b₃)
      (col.valid hb₂w.symm) (col.valid hwb₃adj)).symm)
  have haeq : a = s(b₂, b₃) := eq_sym2_of_mem_mem hb₂b₃ (hwb₂ ▸ hwa) hainc.2
  exact ⟨a, hainc, haX, haeq, H.mem_edgeSet.mp (haeq ▸ hainc.1)⟩

/-- On a two-edge branch `B₃` at a triad `b₃` whose complete edge `f₃` lies outside `B₃`, the
second edge `d₃` of `B₃` is a non-complete edge at `b₃` distinct from `e₃` and `a = s(b₂, b₃)`. -/
private theorem exists_second_edge_of_len_two_branch {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G}
    {Y : Set V} {b b₂ b₃ : Fin n} {B₃ : List (Fin n)} {e₃ f₃ a : Sym2 (Fin n)}
    (hB₃ : IsBranch H B₃) (hfrom₃ : IsTrackFrom H B₃ b b₃) (hB₃len : B₃.length = 3)
    (he₃B₃ : e₃ ∈ trackEdges B₃) (he₃b : b ∈ e₃)
    (hb₂V : b₂ ∈ branchVertices H) (hbb₂ : b ≠ b₂) (hb₂b₃ : b₂ ≠ b₃)
    (hb₃tri : Triad G H K φ Y b₃) (hf₃X : f₃ ∈ completeEdges G H K φ Y)
    (hf₃inc : f₃ ∈ H.incidenceSet b₃) (hf₃out : f₃ ∉ trackEdges B₃) (haeq : a = s(b₂, b₃)) :
    ∃ d₃ : Sym2 (Fin n), d₃ ∈ trackEdges B₃ ∧ b₃ ∈ d₃ ∧ d₃ ∈ H.incidenceSet b₃ ∧
      e₃ = s(B₃[0]'(by omega), B₃[1]'(by omega)) ∧ d₃ ≠ e₃ ∧
      d₃ ∉ completeEdges G H K φ Y ∧ a ≠ d₃ := by
  let d₃ : Sym2 (Fin n) := s(B₃[1]'(by omega), B₃[2]'(by omega))
  have hd₃B : d₃ ∈ trackEdges B₃ := ⟨1, by omega, rfl⟩
  have hlast₃ : B₃[2]'(by omega) = b₃ := by
    have h := getElem_last_of_getLast? hfrom₃.getLast?_eq (by omega)
    convert h using 1; apply getElem_eq_of_index_eq; omega
  have hb₃d₃ : b₃ ∈ d₃ := by dsimp [d₃]; rw [← hlast₃]; simp
  have hd₃inc : d₃ ∈ H.incidenceSet b₃ := ⟨hfrom₃.adj 1 (by omega), hb₃d₃⟩
  have he₃first := trackEdge_at_head hfrom₃ (by omega) he₃B₃ he₃b
  have hd₃ne₃ : d₃ ≠ e₃ := fun hde => by
    rw [he₃first] at hde
    rcases Sym2.eq_iff.mp hde with ⟨h10, -⟩ | ⟨-, h20⟩
    · have hi := hfrom₃.nodup.getElem_inj_iff.mp h10; omega
    · have hi := hfrom₃.nodup.getElem_inj_iff.mp h20; omega
  have hd₃X : d₃ ∉ completeEdges G H K φ Y := fun hdX =>
    hf₃out (hb₃tri.2 ⟨hd₃inc, hdX⟩ ⟨hf₃inc, hf₃X⟩ ▸ hd₃B)
  have had₃ : a ≠ d₃ := fun had =>
    branch_edge_avoids_other_branchVertex hB₃ hfrom₃ hd₃B hb₂V hbb₂.symm hb₂b₃
      (by rw [← had, haeq]; simp)
  exact ⟨d₃, hd₃B, hb₃d₃, hd₃inc, he₃first, hd₃ne₃, hd₃X, had₃⟩

/-- If `Q` is odd, `B₃` has length more than one, and `f₃` meets `e₁`, then `MajorAttachmentOutcome`
holds. -/
theorem majorAttachmentOutcome_of_long_third_branch_oriented
    {V : Type*} (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQodd : Odd (pathLength Q))
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (f₁ f₂ f₃ : Sym2 (Fin n))
    (hf : BranchEndEdgeChoice G H K φ Y B₁ B₂ B₃ b₁ b₂ b₃ f₁ f₂ f₃)
    (hB₃long : 1 < pathLength B₃) (hf₃e₁ : MeetEdges f₃ e₁) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  classical
  obtain ⟨hB₁pos, hB₂pos, hB₃pos, -, hb₁V, hb₂V, hb₃V, hbb₁, hbb₂, hbb₃,
    hb₁b₂, hb₁b₃, hb₂b₃⟩ :=
    branchChoice_basic G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
  obtain ⟨hbV, -, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc,
    he₃e₁, he₃e₂, hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩ := id hbc
  obtain ⟨-, ⟨hf₂X, hf₂inc, -⟩, ⟨hf₃X, hf₃inc, -⟩⟩ := id hf
  obtain ⟨-, -, -, hXX₁, hXX₂, hX₁X₂, hsat₁, hsat₂⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have he₁X : e₁ ∉ completeEdges G H K φ Y := Set.disjoint_right.mp hXX₁ he₁X₁
  have he₂X : e₂ ∉ completeEdges G H K φ Y := Set.disjoint_right.mp hXX₂ he₂X₂
  have he₁e₂meet : MeetEdges e₁ e₂ := fun hd => hd b ⟨he₁inc.2, he₂inc.2⟩
  have he₃X : e₃ ∈ completeEdges G H K φ Y :=
    other_incident_is_complete φ Y y₁ y₂ hbV he₁inc he₁X₁ he₂inc he₂X₂
      he₃inc he₃e₁ he₃e₂ hXX₁ hXX₂ hX₁X₂ hsat₁ hsat₂
  have hb₃tri := triad_third_branch_end_of_odd_antipath
    G hG m J hJ n H K hsub φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
    b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc f₁ f₂ f₃ hf
  obtain ⟨hB₃two, hf₃out⟩ := long_branch_at_triad
    G hG m J hJ n H K hsub φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
    B₃ b b₃ e₃ f₃ hB₃ hfrom₃ hB₃long he₃B₃ he₃inc.2 he₃X hf₃inc hf₃X hb₃tri
  have hf₃e₃ : f₃ ≠ e₃ := fun h => hf₃out (h ▸ he₃B₃)
  obtain ⟨-, he₁eq, hf₃eq⟩ := identify_cross_meeting J hJ H hsub.1 hB₁ hfrom₁ hB₃ hfrom₃
    hB₁pos hB₃pos hb₃V hbb₃.symm hb₁b₃.symm he₁B₁ he₁inc.2 he₃B₃ hf₃X.1 hf₃inc.2 hf₃e₃ hf₃e₁
  have hB₁adj : H.Adj b b₁ := H.mem_edgeSet.mp (he₁eq ▸ he₁inc.1)
  have hf₃adj : H.Adj b₁ b₃ := H.mem_edgeSet.mp (by simpa [hf₃eq, Sym2.eq_swap] using hf₃X.1)
  have hB₂one : pathLength B₂ = 1 :=
    pathLength_B₂_eq_one hG hJ hsub hYmajor hmin hQ hQY hy hQodd he₁inc he₁X₁ he₂inc he₂X₂ hB₁
      he₁B₁ hfrom₁ hB₂ he₂B₂ hfrom₂ hfrom₃ hf₂X hf₂inc hf₃X hB₁pos hB₂pos hb₂V hb₃V hbb₁ hbb₂ hbb₃
      hb₁b₂ hb₁b₃ hb₂b₃ he₂X he₁e₂meet hb₃tri hB₃two hf₃eq hf₃adj
  have he₂eq : e₂ = s(b, b₂) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₂ hB₂one] at he₂B₂
    exact Set.mem_singleton_iff.mp he₂B₂
  have hB₂adj : H.Adj b b₂ := H.mem_edgeSet.mp (he₂eq ▸ he₂inc.1)
  obtain ⟨a, hainc, haX, haeq, haadj⟩ := exists_noncomplete_edge_b₂_b₃ hG hsub.2 hYmajor hmin
    hQ hQY hy hQodd hb₁b₂ hb₂b₃ hfrom₃ hB₃two hB₂adj hb₃tri hf₂X hf₂inc hf₃X hf₃inc hf₃eq
  have hcycle : [b, b₁, b₃, b₂].Nodup := by simp [hbb₁, hbb₂, hbb₃, hb₁b₂, hb₁b₃, hb₂b₃.symm]
  have hB₃len : B₃.length = 3 := by simp only [pathLength] at hB₃two; omega
  obtain ⟨d₃, hd₃B, hb₃d₃, hd₃inc, he₃first, hd₃ne₃, hd₃X, had₃⟩ :=
    exists_second_edge_of_len_two_branch hB₃ hfrom₃ hB₃len he₃B₃ he₃inc.2 hb₂V hbb₂ hb₂b₃
      hb₃tri hf₃X hf₃inc hf₃out haeq
  have hbdeg : (H.neighborSet b).ncard = 3 :=
    ncard_neighborSet_b_eq_three hG hJ hsub hYmajor hmin hQ hQY hy hQodd hbV he₁inc he₁X₁ he₂inc
      he₂X₂ hB₃ hfrom₃ hb₃V hbb₂ hbb₃ hXX₁ hXX₂ hX₁X₂ hsat₁ hsat₂ hB₃two he₂eq hainc haX haeq hB₃len
      hd₃B hd₃inc he₃first hd₃ne₃ hd₃X had₃
  exact outcome_of_four_branchVertices hG hJ hsub hYmajor hmin hQ hQY hy hQodd hbV he₁inc hB₁ hfrom₁
    hB₂ hfrom₂ hB₃ hfrom₃ hf₂X hf₂inc hB₁pos hB₂pos hB₃pos hb₁V hb₂V hb₃V hbb₁ hbb₂ hbb₃ hb₁b₂ hb₁b₃
    hb₂b₃ he₁X he₂X hb₃tri hB₃two he₁eq hB₁adj hf₃adj he₂eq hB₂adj hainc haX haeq haadj hcycle
    hd₃B hb₃d₃ hd₃inc hd₃X had₃ hbdeg

end PaperLib.PerfectGraph
