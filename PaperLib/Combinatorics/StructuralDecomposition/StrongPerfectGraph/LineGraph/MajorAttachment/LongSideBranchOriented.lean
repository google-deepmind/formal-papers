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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.BranchFourCycle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.BranchFourCycleLeaps
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteEdgesAtTriad
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.NoMixedFourCycle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ThirdBranchEndTriad
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.TriadTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# One long side branch

This file treats the case of the odd antipath argument where `B₁` is a single edge and `B₂` is long.
The opposite case follows by reversing `Q` and exchanging the indices.

## Main results

* `majorAttachmentOutcome_of_long_second_branch`: the oriented form of the long side branch case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- When `b₁` has a `Y`-complete edge other than `f₂ = s(b₂, b₁)`, the last edge `e₂'` of `B₂`
must be `Y`-complete. -/
private theorem last_edge_complete_of_other_complete_at_b₁ {V : Type*}
    {G : SimpleGraph V} (hG : IsBerge G) {n : ℕ} {H : SimpleGraph (Fin n)} (hbip : H.IsBipartite)
    {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ ⊂ Y, AnticonnectedSet G Y₁ → SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y)
    (hy : y₁ ≠ y₂) (hQodd : Odd (pathLength Q)) {b b₁ b₂ b₃ : Fin n} {B₂ : List (Fin n)}
    (hB₂ : IsBranch H B₂) (hfrom₂ : IsTrackFrom H B₂ b b₂)
    (hb₁V : b₁ ∈ branchVertices H) (hb₂V : b₂ ∈ branchVertices H) (hb₃V : b₃ ∈ branchVertices H)
    (hbb₁ : b ≠ b₁) (hbb₃ : b ≠ b₃) (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃) (hb₂b₃ : b₂ ≠ b₃)
    (hbb₁adj : H.Adj b b₁) (hbb₃adj : H.Adj b b₃) {f₂ a e₂' x : Sym2 (Fin n)}
    (hf₂eq : f₂ = s(b₂, b₁)) (hf₂adj : H.Adj b₁ b₂)
    (haX : a ∉ completeEdges G H K φ Y) (haeq : a = s(b₂, b₃)) (hainc₂ : a ∈ H.incidenceSet b₂)
    (he₂'B : e₂' ∈ trackEdges B₂) (he₂'E : e₂' ∈ H.edgeSet)
    (hb₂e₂' : b₂ ∈ e₂') (he₂'inc : e₂' ∈ H.incidenceSet b₂)
    (hx : x ∈ H.incidenceSet b₁ ∩ completeEdges G H K φ Y) (hxf₂ : x ≠ f₂) :
    e₂' ∈ completeEdges G H K φ Y := by
  by_contra he₂'nX
  have hae₂' : a ≠ e₂' := fun h =>
    branch_edge_avoids_other_branchVertex hB₂ hfrom₂ he₂'B hb₃V
      hbb₃.symm hb₂b₃.symm (by rw [← h, haeq]; simp)
  have hm := complete_meets_one_of_two_noncomplete
    G hG H K φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
    b₂ hb₂V a e₂' hainc₂ he₂'inc hae₂' haX he₂'nX x hx.2
  rcases hm with hxa | hxe
  · obtain ⟨w, hwx, hwa'⟩ := exists_common_end hxa
    rw [haeq] at hwa'
    rcases Sym2.mem_iff.mp hwa' with hwb₂ | hwb₃
    · exact hxf₂ (by rw [hf₂eq]; exact eq_sym2_of_mem_mem hb₁b₂.symm (hwb₂ ▸ hwx) hx.1.2)
    · have hxeq : x = s(b₁, b₃) := eq_sym2_of_mem_mem hb₁b₃ hx.1.2 (hwb₃ ▸ hwx)
      exact no_triangle_of_bipartite hbip hbb₁adj (H.mem_edgeSet.mp (hxeq ▸ hx.1.1)) hbb₃adj
  · obtain ⟨w, hwx, hwe⟩ := exists_common_end hxe
    by_cases hwb₁ : w = b₁
    · exact branch_edge_avoids_other_branchVertex hB₂ hfrom₂ he₂'B hb₁V
        hbb₁.symm hb₁b₂ (hwb₁ ▸ hwe)
    by_cases hwb₂ : w = b₂
    · exact hxf₂ (by rw [hf₂eq]; exact eq_sym2_of_mem_mem hb₁b₂.symm (hwb₂ ▸ hwx) hx.1.2)
    have hxeq : x = s(b₁, w) := eq_sym2_of_mem_mem (fun h => hwb₁ h.symm) hx.1.2 hwx
    have heeq : e₂' = s(w, b₂) := eq_sym2_of_mem_mem hwb₂ hwe hb₂e₂'
    exact no_triangle_of_bipartite hbip (H.mem_edgeSet.mp (hxeq ▸ hx.1.1))
      (H.mem_edgeSet.mp (heeq ▸ he₂'E)) hf₂adj

/-- The far end `b₁` of the branch `B₁` is a triad. -/
private theorem triad_at_b₁ {V : Type*} {G : SimpleGraph V} (hG : IsBerge G) {m : ℕ}
    {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3) {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (hsub : IsBipartiteSubdivision J H) {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ ⊂ Y, AnticonnectedSet G Y₁ → SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ (v : V), v ∈ Q ↔ v ∈ Y)
    (hy : y₁ ≠ y₂) (hQodd : Odd (pathLength Q)) {b : Fin n} {e₁ e₂ : Sym2 (Fin n)}
    {B₁ B₂ : List (Fin n)} (hB₂len : 3 ≤ B₂.length) {b₁ b₂ b₃ : Fin n} {f₂ : Sym2 (Fin n)}
    (hB₂long : 1 < pathLength B₂) (hbV : b ∈ branchVertices H) (he₁inc : e₁ ∈ H.incidenceSet b)
    (he₁X₁ : e₁ ∈ extraEdges G H K φ Y y₁) (he₂inc : e₂ ∈ H.incidenceSet b)
    (he₂X₂ : e₂ ∈ extraEdges G H K φ Y y₂) (hB₁ : IsBranch H B₁) (he₁B₁ : e₁ ∈ trackEdges B₁)
    (hfrom₁ : IsTrackFrom H B₁ b b₁) (hB₂ : IsBranch H B₂) (he₂B₂ : e₂ ∈ trackEdges B₂)
    (hfrom₂ : IsTrackFrom H B₂ b b₂) (hf₂ : ChosenOutside G H K φ Y B₂ b₂ f₂)
    (hb₁V : b₁ ∈ branchVertices H) (hb₂V : b₂ ∈ branchVertices H) (hb₃V : b₃ ∈ branchVertices H)
    (hbb₁ : b ≠ b₁) (hbb₂ : b ≠ b₂) (hbb₃ : b ≠ b₃) (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃)
    (hb₂b₃ : b₂ ≠ b₃) (he₁X : e₁ ∉ completeEdges G H K φ Y) (he₂X : e₂ ∉ completeEdges G H K φ Y)
    (he₁e₂ : e₁ ≠ e₂) (he₁eq : e₁ = s(b, b₁)) (hbb₁adj : H.Adj b b₁) (hbb₃adj : H.Adj b b₃)
    (hf₂eq : f₂ = s(b₂, b₁)) (hf₂adj : H.Adj b₁ b₂) {a : Sym2 (Fin n)}
    (haX : a ∉ completeEdges G H K φ Y) (haeq : a = s(b₂, b₃)) (hainc₂ : a ∈ H.incidenceSet b₂)
    {e₂' : Sym2 (Fin n)} (he₂'B : e₂' ∈ trackEdges B₂) (he₂'E : e₂' ∈ H.edgeSet)
    (hlast₂ : B₂[B₂.length - 1] = b₂) (hb₂e₂' : b₂ ∈ e₂') (he₂'inc : e₂' ∈ H.incidenceSet b₂)
    (he₂'ne₂ : e₂' ≠ e₂) :
    Triad G H K φ Y b₁ := by
  refine ⟨hb₁V, ?_⟩
  by_contra hnontri
  obtain ⟨x, hx, z, hz, hxz⟩ := Set.not_subsingleton_iff.mp hnontri
  obtain ⟨x, hx, hxf₂⟩ : ∃ x,
      x ∈ H.incidenceSet b₁ ∩ completeEdges G H K φ Y ∧ x ≠ f₂ := by
    by_cases h : x = f₂
    · exact ⟨z, hz, fun hz2 => hxz (h.trans hz2.symm)⟩
    · exact ⟨x, hx, h⟩
  have he₂'X : e₂' ∈ completeEdges G H K φ Y :=
    last_edge_complete_of_other_complete_at_b₁ hG hsub.2 hYmajor hmin hQ hQY hy hQodd
      hB₂ hfrom₂ hb₁V hb₂V hb₃V hbb₁ hbb₃ hb₁b₂ hb₁b₃ hb₂b₃ hbb₁adj hbb₃adj
      hf₂eq hf₂adj haX haeq hainc₂ he₂'B he₂'E hb₂e₂' he₂'inc hx hxf₂
  have hm := complete_meets_one_of_two_noncomplete
    G hG H K φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
    b hbV e₁ e₂ he₁inc he₂inc he₁e₂ he₁X he₂X e₂' he₂'X
  have he₂'e₁ : MeetEdges e₂' e₁ → False := fun hm => by
    have he₂'out : e₂' ∉ trackEdges B₁ := fun he =>
      branch_edge_avoids_other_branchVertex hB₁ hfrom₁ he hb₂V hbb₂.symm hb₁b₂.symm hb₂e₂'
    obtain ⟨w, hwe, hwe₁⟩ := exists_common_end hm
    rcases external_edge_meets_branch_only_at_ends
        hB₁ hfrom₁ he₁B₁ he₂'E he₂'out hwe hwe₁ with hwb | hwb₁
    · exact he₂'ne₂ ((trackEdge_at_head hfrom₂ (by omega) he₂'B (hwb ▸ hwe)).trans
        (trackEdge_at_head hfrom₂ (by omega) he₂B₂ he₂inc.2).symm)
    · exact branch_edge_avoids_other_branchVertex hB₂ hfrom₂ he₂'B hb₁V
        hbb₁.symm hb₁b₂ (hwb₁ ▸ hwe)
  obtain ⟨hB₂two, -⟩ := same_branch_complete_shape
    J hJ H hsub.1 B₂ b b₂ e₂ e₂' hB₂ hfrom₂ hB₂long
    he₂B₂ he₂inc.2 he₂'inc he₂'ne₂.symm (hm.resolve_left he₂'e₁)
  have hlen₂ : B₂.length = 3 := by simp only [pathLength] at hB₂two; omega
  let w : Fin n := B₂[1]'(by omega)
  have he₂eq : e₂ = s(b, w) := by
    rw [trackEdge_at_head hfrom₂ (by omega) he₂B₂ he₂inc.2]
    dsimp [w]; congr 1; exact getElem_zero_of_head? hfrom₂.head?_eq (by omega)
  have he₂'eq : e₂' = s(w, b₂) := by
    rw [trackEdge_at_last hfrom₂ (by omega) he₂'B hb₂e₂']
    congr 1; dsimp [w]; apply getElem_eq_of_index_eq; omega
  have hnd : [b₁, b, w, b₂].Nodup := by
    have hwb : w ≠ b := fun h => by
      have hi := hfrom₂.nodup.getElem_inj_iff.mp
        (h.trans (getElem_zero_of_head? hfrom₂.head?_eq (by omega)).symm)
      omega
    have hwb₂ : w ≠ b₂ := fun h => by
      have hi := hfrom₂.nodup.getElem_inj_iff.mp
        (h.trans (getElem_last_of_getLast? hfrom₂.getLast?_eq (by omega)).symm)
      omega
    have hb₁w : b₁ ≠ w := fun h =>
      hB₂.2.1 w (getElem_succ_mem_interior B₂ 0 (by omega)) (h ▸ hb₁V)
    simp [hbb₁.symm, hb₁w, hb₁b₂, hwb.symm, hbb₂, hwb₂]
  exact no_mixed_four_cycle_of_odd_antipath
    G hG H hsub.2 K φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
    b₁ b w b₂ hnd hbb₁adj.symm (H.mem_edgeSet.mp (he₂eq ▸ he₂inc.1))
    (H.mem_edgeSet.mp (he₂'eq ▸ he₂'E)) hf₂adj.symm hbV
    (by simpa [he₁eq, Sym2.eq_swap] using he₁X₁) (by simpa [he₂eq] using he₂X₂)
    (by simpa [he₂'eq] using he₂'X) (by simpa [hf₂eq, Sym2.eq_swap] using hf₂.1)

/-- No edge of a diagonal branch avoiding the opposite pair of cycle vertices can be `Y`-complete
when the adjacent branch-vertex has two non-complete edges (one on the cycle and one on the other
diagonal). -/
private theorem no_complete_on_diagonal_branch {V : Type*} {G : SimpleGraph V}
    (hG : IsBerge G) {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ ⊂ Y, AnticonnectedSet G Y₁ → SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y)
    (hy : y₁ ≠ y₂) (hQodd : Odd (pathLength Q)) {u v t : Fin n}
    (huV : u ∈ branchVertices H) (hvtri : Triad G H K φ Y v)
    {c d e : Sym2 (Fin n)} (hcinc : c ∈ H.incidenceSet u) (hcX : c ∉ completeEdges G H K φ Y)
    (hceq : c = s(v, u)) (hdinc : d ∈ H.incidenceSet u) (hdX : d ∉ completeEdges G H K φ Y)
    (hcd : c ≠ d) (heinc : e ∈ H.incidenceSet v) (heX : e ∈ completeEdges G H K φ Y)
    (ht_e : t ∈ e) {B B' : List (Fin n)} (hdB' : d ∈ trackEdges B')
    (hdisj : ∀ w, w ∈ B' → w ∈ B → False) (havoid : ∀ w ∈ B, w ≠ u ∧ w ≠ t) :
    ∀ x ∈ trackEdges B, x ∉ completeEdges G H K φ Y := by
  intro x hxB hxX
  have hm := complete_meets_one_of_two_noncomplete
    G hG H K φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
    u huV c d hcinc hdinc hcd hcX hdX x hxX
  rcases hm with hxc | hxd
  · obtain ⟨w, hwx, hwc⟩ := exists_common_end hxc
    have hwB := ends_mem_of_mem_trackEdges hxB hwx
    rw [hceq] at hwc
    rcases Sym2.mem_iff.mp hwc with hwv | hwu
    · have hxeq := hvtri.2 ⟨⟨hxX.1, hwv ▸ hwx⟩, hxX⟩ ⟨heinc, heX⟩
      exact (havoid t (ends_mem_of_mem_trackEdges hxB (hxeq ▸ ht_e))).2 rfl
    · exact (havoid u (hwu ▸ hwB)).1 rfl
  · obtain ⟨w, hwx, hwd⟩ := exists_common_end hxd
    exact hdisj w (ends_mem_of_mem_trackEdges hdB' hwd)
      (ends_mem_of_mem_trackEdges hxB hwx)

/-- The last step when `f₂` meets `e₁`: the four branch-vertices `b, b₁, b₂, b₃` make the source
graph `K₄`, and the two diagonal branches give `MajorAttachmentOutcome`. -/
private theorem outcome_of_square_of_branchVertices {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {m : ℕ} {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3) {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} (hsub : IsBipartiteSubdivision J H)
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V} (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ ⊂ Y, AnticonnectedSet G Y₁ → SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ (v : V), v ∈ Q ↔ v ∈ Y)
    (hy : y₁ ≠ y₂) (hQodd : Odd (pathLength Q)) {b : Fin n} {e₁ e₃ : Sym2 (Fin n)}
    {B₁ B₂ B₃ : List (Fin n)} {b₁ b₂ b₃ : Fin n} {f₂ : Sym2 (Fin n)} (hbtri : Triad G H K φ Y b)
    (hbV : b ∈ branchVertices H) (he₁inc : e₁ ∈ H.incidenceSet b) (he₃inc : e₃ ∈ H.incidenceSet b)
    (hB₁ : IsBranch H B₁) (hfrom₁ : IsTrackFrom H B₁ b b₁) (hB₂ : IsBranch H B₂)
    (hfrom₂ : IsTrackFrom H B₂ b b₂) (hB₃ : IsBranch H B₃) (hfrom₃ : IsTrackFrom H B₃ b b₃)
    (hf₂ : ChosenOutside G H K φ Y B₂ b₂ f₂) (hB₁pos : 1 ≤ pathLength B₁)
    (hB₂pos : 1 ≤ pathLength B₂) (hB₃pos : 1 ≤ pathLength B₃) (hb₁V : b₁ ∈ branchVertices H)
    (hb₂V : b₂ ∈ branchVertices H) (hb₃V : b₃ ∈ branchVertices H) (hbb₁ : b ≠ b₁) (hbb₂ : b ≠ b₂)
    (hbb₃ : b ≠ b₃) (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃) (hb₂b₃ : b₂ ≠ b₃)
    (he₁X : e₁ ∉ completeEdges G H K φ Y) (he₃X : e₃ ∈ completeEdges G H K φ Y)
    (he₁eq : e₁ = s(b, b₁)) (he₃eq : e₃ = s(b, b₃)) (hbb₁adj : H.Adj b b₁) (hbb₃adj : H.Adj b b₃)
    (hb₃tri : Triad G H K φ Y b₃) (hf₂eq : f₂ = s(b₂, b₁)) (hf₂adj : H.Adj b₁ b₂) {a : Sym2 (Fin n)}
    (hainc : a ∈ H.incidenceSet b₃) (haX : a ∉ completeEdges G H K φ Y) (haeq : a = s(b₂, b₃))
    (haadj : H.Adj b₂ b₃) (hainc₂ : a ∈ H.incidenceSet b₂) (hb₁tri : Triad G H K φ Y b₁)
    (hb₂tri : Triad G H K φ Y b₂) (hbdeg : (H.neighborSet b).ncard = 3)
    (hb₂deg : (H.neighborSet b₂).ncard = 3) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  obtain ⟨-, hbveq⟩ := k4_of_four_branchVertices hJ hsub.1 hbV hb₁V hb₂V hb₃V hbb₁ hbb₂
    hbb₃ hb₁b₂ hb₁b₃ hb₂b₃ hB₁ hfrom₁ hB₁pos hB₂ hfrom₂ hB₂pos hB₃ hfrom₃ hB₃pos hf₂adj haadj
    hbdeg hb₂deg
  have hcycle : [b, b₁, b₂, b₃].Nodup := by simp [hbb₁, hbb₂, hbb₃, hb₁b₂, hb₁b₃, hb₂b₃]
  obtain ⟨-, hsub4⟩ := source_is_k4 m J hJ H hsub.1 b b₁ b₂ b₃ hcycle hbveq
  obtain ⟨Bp, Bq, hBpfrom, hBqfrom, hBppos, hBqpos, -, -, hPQdisj,
      hPavoid, hQavoid, hedgeDecomp⟩ :=
    k4_structure hsub4 hsub.2 b b₁ b₂ b₃ hcycle hbveq hbb₁adj hf₂adj haadj hbb₃adj.symm
  have hBplen : 2 ≤ Bp.length := by simp only [pathLength] at hBppos; omega
  have hBqlen : 2 ≤ Bq.length := by simp only [pathLength] at hBqpos; omega
  let r : Sym2 (Fin n) := s(Bp[0]'(by omega), Bp[1]'(by omega))
  let q : Sym2 (Fin n) := s(Bq[0]'(by omega), Bq[1]'(by omega))
  have hrB : r ∈ trackEdges Bp := ⟨0, by omega, rfl⟩
  have hqB : q ∈ trackEdges Bq := ⟨0, by omega, rfl⟩
  have hrinc : r ∈ H.incidenceSet b₁ :=
    ⟨hBpfrom.adj 0 (by omega), by
        dsimp [r]; rw [← getElem_zero_of_head? hBpfrom.head?_eq (by omega)]; simp⟩
  have hqinc : q ∈ H.incidenceSet b₂ :=
    ⟨hBqfrom.adj 0 (by omega), by
        dsimp [q]; rw [← getElem_zero_of_head? hBqfrom.head?_eq (by omega)]; simp⟩
  have hf₂inc₁ : f₂ ∈ H.incidenceSet b₁ := ⟨hf₂.1.1, by rw [hf₂eq]; simp⟩
  have hrne : r ≠ f₂ := fun h =>
    (hPavoid b₂ (ends_mem_of_mem_trackEdges hrB (by rw [h, hf₂eq]; simp))).2 rfl
  have hqne : q ≠ f₂ := fun h =>
    (hQavoid b₁ (ends_mem_of_mem_trackEdges hqB (by rw [h, hf₂eq]; simp))).1 rfl
  have hrX : r ∉ completeEdges G H K φ Y := fun h => hrne (hb₁tri.2 ⟨hrinc, h⟩ ⟨hf₂inc₁, hf₂.1⟩)
  have hqX : q ∉ completeEdges G H K φ Y := fun h => hqne (hb₂tri.2 ⟨hqinc, h⟩ ⟨hf₂.2.1, hf₂.1⟩)
  have he₁r : e₁ ≠ r := fun h =>
    (hPavoid b (ends_mem_of_mem_trackEdges hrB (h ▸ he₁inc.2))).1 rfl
  have haq : a ≠ q := fun h =>
    (hQavoid b₃ (ends_mem_of_mem_trackEdges hqB (h ▸ hainc.2))).2 rfl
  have noXq := no_complete_on_diagonal_branch hG hYmajor hmin hQ hQY hy hQodd hb₁V hbtri
    ⟨he₁inc.1, by rw [he₁eq]; simp⟩ he₁X he₁eq hrinc hrX he₁r he₃inc he₃X
    (by rw [he₃eq]; simp) hrB hPQdisj hQavoid
  have noXp := no_complete_on_diagonal_branch hG hYmajor hmin hQ hQY hy hQodd hb₂V hb₃tri
    hainc₂ haX (by rw [haeq, Sym2.eq_swap]) hqinc hqX haq ⟨he₃inc.1, by rw [he₃eq]; simp⟩ he₃X
    (by rw [he₃eq]; simp) hqB (fun w hwq hwp => hPQdisj w hwp hwq)
    (fun w hw => ⟨(hPavoid w hw).2, (hPavoid w hw).1⟩)
  have hXC : completeEdges G H K φ Y ⊆
      ({s(b, b₁), s(b₁, b₂), s(b₂, b₃), s(b₃, b)} : Set (Sym2 (Fin n))) := by
    intro x hx
    have hxE : x ∈ H.edgeSet := hx.1
    rw [hedgeDecomp] at hxE
    rcases hxE with (hxC | hxP) | hxQ
    · exact hxC
    · exact False.elim (noXp x hxP hx)
    · exact False.elim (noXq x hxQ hx)
  have hXtwo : completeEdges G H K φ Y ⊆ ({f₂, e₃} : Set (Sym2 (Fin n))) := by
    intro x hx
    rcases hXC hx with hx1 | hx2 | hx3 | hx4
    · exact False.elim (he₁X (by simpa [he₁eq, ← hx1] using hx))
    · exact Or.inl (by rw [hf₂eq, Sym2.eq_swap]; exact hx2)
    · exact False.elim (haX (by simpa [haeq, ← hx3] using hx))
    · exact Or.inr (by rw [he₃eq, Sym2.eq_swap]; exact hx4)
  have hXcard : (completeEdges G H K φ Y).ncard ≤ 3 := calc
    _ ≤ ({f₂, e₃} : Set (Sym2 (Fin n))).ncard := Set.ncard_le_ncard hXtwo (Set.toFinite _)
    _ ≤ 3 := by
      have := Set.ncard_insert_le f₂ ({e₃} : Set (Sym2 (Fin n)))
      simp only [Set.ncard_singleton, Nat.reduceAdd, ge_iff_le] at this ⊢
      omega
  exact majorAttachmentOutcome_of_branch_four_cycle
    G hG m J hJ n H K hsub φ Y hYanti hYmajor hmin
    y₁ y₂ Q hQ hQY hy b b₁ b₂ b₃ hcycle hbveq
    hbb₁adj hf₂adj haadj hbb₃adj.symm hXC hXcard

/-- The last edge of a branch of length at least two is an incident edge at its far end distinct
from its first edge. -/
private theorem exists_last_edge_of_long_branch {n : ℕ} {H : SimpleGraph (Fin n)}
    {b b₂ : Fin n} {B₂ : List (Fin n)} {e₂ : Sym2 (Fin n)}
    (hfrom₂ : IsTrackFrom H B₂ b b₂) (hB₂len : 3 ≤ B₂.length)
    (he₂B₂ : e₂ ∈ trackEdges B₂) (he₂b : b ∈ e₂) :
    ∃ e₂' : Sym2 (Fin n), e₂' ∈ trackEdges B₂ ∧ e₂' ∈ H.edgeSet ∧
      b₂ ∈ e₂' ∧ e₂' ∈ H.incidenceSet b₂ ∧ e₂' ≠ e₂ := by
  let e₂' : Sym2 (Fin n) := s(B₂[B₂.length - 2]'(by omega), B₂[B₂.length - 1]'(by omega))
  have he₂'B : e₂' ∈ trackEdges B₂ :=
    ⟨B₂.length - 2, by omega, by dsimp [e₂']; congr 1; apply getElem_eq_of_index_eq; omega⟩
  have he₂'E : e₂' ∈ H.edgeSet := by
    obtain ⟨i, hi, heq⟩ := he₂'B; rw [heq]; exact hfrom₂.adj i hi
  have hb₂e₂' : b₂ ∈ e₂' := by
    dsimp [e₂']; rw [← getElem_last_of_getLast? hfrom₂.getLast?_eq (by omega)]; simp
  have he₂'ne₂ : e₂' ≠ e₂ := fun h => by
    have heq := (trackEdge_at_last hfrom₂ (by omega) he₂'B hb₂e₂').symm.trans
      (h.trans (trackEdge_at_head hfrom₂ (by omega) he₂B₂ he₂b))
    rcases Sym2.eq_iff.mp heq with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · have hi := hfrom₂.nodup.getElem_inj_iff.mp h₁; omega
    · have hi := hfrom₂.nodup.getElem_inj_iff.mp h₂; omega
  exact ⟨e₂', he₂'B, he₂'E, hb₂e₂', ⟨he₂'E, hb₂e₂'⟩, he₂'ne₂⟩

/-- If `Q` is odd, `B₁` and `B₃` have length one, `B₂` is longer, and `b` is a triad, then
`MajorAttachmentOutcome` holds. -/
theorem majorAttachmentOutcome_of_long_second_branch
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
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
    (hB₁one : pathLength B₁ = 1) (hB₂long : 1 < pathLength B₂)
    (hB₃one : pathLength B₃ = 1) (hbtri : Triad G H K φ Y b) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  classical
  obtain ⟨hB₁pos, hB₂pos, hB₃pos, -, hb₁V, hb₂V, hb₃V, hbb₁, hbb₂, hbb₃,
    hb₁b₂, hb₁b₃, hb₂b₃⟩ :=
    branchChoice_basic G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
  obtain ⟨hbV, -, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc,
    he₃e₁, he₃e₂, hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩ := id hbc
  obtain ⟨-, hf₂, -⟩ := id hf
  obtain ⟨hf₂X, hf₂inc, -⟩ := id hf₂
  obtain ⟨-, -, -, hXX₁, hXX₂, hX₁X₂, hsat₁, hsat₂⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have he₁X : e₁ ∉ completeEdges G H K φ Y := Set.disjoint_right.mp hXX₁ he₁X₁
  have he₂X : e₂ ∉ completeEdges G H K φ Y := Set.disjoint_right.mp hXX₂ he₂X₂
  have he₁e₂ : e₁ ≠ e₂ := fun h => Set.disjoint_left.mp hX₁X₂ he₁X₁ (h ▸ he₂X₂)
  have he₃X : e₃ ∈ completeEdges G H K φ Y :=
    other_incident_is_complete φ Y y₁ y₂ hbV he₁inc he₁X₁ he₂inc he₂X₂
      he₃inc he₃e₁ he₃e₂ hXX₁ hXX₂ hX₁X₂ hsat₁ hsat₂
  have he₁eq : e₁ = s(b, b₁) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₁ hB₁one] at he₁B₁
    exact Set.mem_singleton_iff.mp he₁B₁
  have he₃eq : e₃ = s(b, b₃) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₃ hB₃one] at he₃B₃
    exact Set.mem_singleton_iff.mp he₃B₃
  have hbb₁adj : H.Adj b b₁ := H.mem_edgeSet.mp (he₁eq ▸ he₁inc.1)
  have hbb₃adj : H.Adj b b₃ := H.mem_edgeSet.mp (he₃eq ▸ he₃inc.1)
  have hb₃tri := triad_third_branch_end_of_odd_antipath
    G hG m J hJ n H K hsub φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
    b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc f₁ f₂ f₃ hf
  have hm₂ := complete_meets_one_of_two_noncomplete
    G hG H K φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
    b hbV e₁ e₂ he₁inc he₂inc he₁e₂ he₁X he₂X f₂ hf₂X
  rcases hm₂ with hf₂e₁ | hf₂e₂
  · have hf₂ne₂ : f₂ ≠ e₂ := fun h => he₂X (h ▸ hf₂X)
    obtain ⟨-, -, hf₂eq⟩ := identify_cross_meeting
      J hJ H hsub.1 hB₁ hfrom₁ hB₂ hfrom₂ hB₁pos hB₂pos
      hb₂V hbb₂.symm hb₁b₂.symm he₁B₁ he₁inc.2 he₂B₂ hf₂X.1 hf₂inc.2 hf₂ne₂ hf₂e₁
    have hf₂adj : H.Adj b₁ b₂ := H.mem_edgeSet.mp (by simpa [hf₂eq, Sym2.eq_swap] using hf₂X.1)
    obtain ⟨a, hainc, haX, hfa⟩ := complete_meets_noncomplete_at_triad G hG H K φ Y hYmajor hmin
      y₁ y₂ Q hQ hQY hy hQodd b₃ hb₃tri f₂ hf₂X
    obtain ⟨w, hwf, hwa⟩ := exists_common_end hfa
    rw [hf₂eq] at hwf
    have hw : w = b₂ := by
      rcases Sym2.mem_iff.mp hwf with hwb₂ | hwb₁
      · exact hwb₂
      · have haeq : a = s(b₁, b₃) := eq_sym2_of_mem_mem hb₁b₃ (hwb₁ ▸ hwa) hainc.2
        exact False.elim (no_triangle_of_bipartite hsub.2 hbb₁adj
          (H.mem_edgeSet.mp (haeq ▸ hainc.1)) hbb₃adj)
    have haeq : a = s(b₂, b₃) := eq_sym2_of_mem_mem hb₂b₃ (hw ▸ hwa) hainc.2
    have haadj : H.Adj b₂ b₃ := H.mem_edgeSet.mp (haeq ▸ hainc.1)
    have hainc₂ : a ∈ H.incidenceSet b₂ := ⟨hainc.1, by rw [haeq]; simp⟩
    have hB₂len : 3 ≤ B₂.length := by simp only [pathLength] at hB₂long; omega
    obtain ⟨e₂', he₂'B, he₂'E, hb₂e₂', he₂'inc, he₂'ne₂⟩ :=
      exists_last_edge_of_long_branch hfrom₂ hB₂len he₂B₂ he₂inc.2
    have hlast₂ : B₂[B₂.length - 1]'(by omega) = b₂ :=
        getElem_last_of_getLast? hfrom₂.getLast?_eq (by omega)
    have hb₁tri : Triad G H K φ Y b₁ :=
      triad_at_b₁ hG hJ hsub hYmajor hmin hQ hQY hy hQodd hB₂len hB₂long hbV he₁inc he₁X₁ he₂inc
        he₂X₂ hB₁ he₁B₁ hfrom₁ hB₂ he₂B₂ hfrom₂ hf₂ hb₁V hb₂V hb₃V hbb₁ hbb₂ hbb₃ hb₁b₂ hb₁b₃ hb₂b₃
        he₁X he₂X he₁e₂ he₁eq hbb₁adj hbb₃adj hf₂eq hf₂adj haX haeq hainc₂ he₂'B he₂'E hlast₂ hb₂e₂'
        he₂'inc he₂'ne₂
    have hb₂tri := triad_across_complete_edge G hG m J hJ n H K hsub φ Y hYmajor hmin
      y₁ y₂ Q hQ hQY hy hQodd b₁ b b₂ e₁ f₂ B₁.reverse hb₁tri hb₂V hb₁b₂
      ⟨he₁inc.1, by rw [he₁eq]; simp⟩ (by simpa [he₁eq] using he₁X₁)
      (IsBranch.reverse hB₁) (by simpa [trackEdges_reverse] using he₁B₁)
      (isTrackFrom_reverse hfrom₁)
      ⟨hf₂X.1, by rw [hf₂eq]; simp⟩ hf₂X (by rw [hf₂eq, Sym2.eq_swap])
    obtain ⟨hbdeg, -, -, -⟩ := triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b hbtri
    obtain ⟨hb₂deg, -, -, -⟩ := triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₂ hb₂tri
    exact outcome_of_square_of_branchVertices hG hJ hsub hYanti hYmajor hmin hQ hQY hy hQodd
      hbtri hbV he₁inc he₃inc hB₁ hfrom₁ hB₂ hfrom₂ hB₃ hfrom₃ hf₂ hB₁pos hB₂pos hB₃pos hb₁V hb₂V
      hb₃V hbb₁ hbb₂ hbb₃ hb₁b₂ hb₁b₃ hb₂b₃ he₁X he₃X he₁eq he₃eq hbb₁adj hbb₃adj hb₃tri hf₂eq
      hf₂adj hainc haX haeq haadj hainc₂ hb₁tri hb₂tri hbdeg hb₂deg
  · obtain ⟨-, hf₂B⟩ := same_branch_complete_shape
      J hJ H hsub.1 B₂ b b₂ e₂ f₂ hB₂ hfrom₂ hB₂long
      he₂B₂ he₂inc.2 hf₂inc (fun h => he₂X (h ▸ hf₂X)) hf₂e₂
    exact majorAttachmentOutcome_of_chosen_in_long_branch
      G hG m J hJ n H K hsub φ Y hYmajor hmin
      y₁ y₂ Q hQ hQY hy hQodd B₂ b b₂ f₂ hB₂ hfrom₂ hB₂long hb₂V hf₂ hf₂B

end PaperLib.PerfectGraph
