/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EvenCaseProperties
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# Complete edges and even tracks

This file applies `PenultimateIncidence` to even tracks with complete end edges. It is used in the
last configuration of the even antipath case to bound branch lengths and to find the fourth branch.

## Main results

* `complete_edge_hits_ends`: a complete edge on a track meets its ends
* `length_two_of_penultimateIncidence`: the penultimate incidence forces length two
* `fourth_branch_even`: the fourth branch is even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Add one `Y`-complete edge at each end of an even track with no complete edges. By
`PenultimateIncidence`, every complete edge meets one of the two ends of the original track. -/
theorem complete_edge_hits_ends
    {V : Type*} {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {Y : Set V} {y₁ y₂ : V}
    (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    {B : List (Fin n)} {a b u v : Fin n}
    (hB : IsTrackFrom H B a b) (hpos : 1 ≤ pathLength B)
    (heven : Even (pathLength B))
    (hua : H.Adj u a) (hbv : H.Adj b v)
    (huB : u ∉ B) (hvB : v ∉ B) (huv : u ≠ v)
    (hfirst : s(u, a) ∈ completeEdges G H K φ Y)
    (hlast : s(b, v) ∈ completeEdges G H K φ Y)
    (hno : Disjoint (trackEdges B) (completeEdges G H K φ Y)) :
    ∀ f ∈ completeEdges G H K φ Y, a ∈ f ∨ b ∈ f := by
  have hB2 : 2 ≤ B.length := by simp only [pathLength] at hpos; omega
  let P := u :: (B ++ [v])
  obtain ⟨hP, hlen, hget, -, -⟩ := hang_track hB hua hbv huB hvB huv
  have hP5 : 5 ≤ P.length := by
    obtain ⟨k, hk⟩ := heven
    simp only [pathLength] at hk hpos
    -- unfold the goal: the steps below need this form
    change 5 ≤ (u :: (B ++ [v])).length
    omega
  have hPeven : Even (pathLength P) := by
    obtain ⟨k, hk⟩ := heven
    refine ⟨k + 1, ?_⟩
    simp only [pathLength] at hk
    -- unfold the goal: the steps below need this form
    change (u :: (B ++ [v])).length - 1 = _
    omega
  have hedges := hang_edges hB hB2 (u := u) (v := v)
  have hint : ∀ i : ℕ, 1 ≤ i → ∀ hi : i + 2 < P.length,
      s(P[i]'(by omega), P[i + 1]'(by omega)) ∉ completeEdges G H K φ Y := by
    intro i hi hi' hc
    have hiB : i < B.length := by change i + 2 < (u :: (B ++ [v])).length at hi'; omega
    have heq := hedges.2.2 i hi hi'
    have hm : s(B[i - 1]'(by omega), B[i]'hiB) ∈ trackEdges B := by
      refine ⟨i - 1, by omega, ?_⟩
      congr 1
      exact getElem_eq_of_index_eq B (by omega) (by omega) (by omega)
    exact Set.disjoint_left.mp hno hm (heq ▸ hc)
  have hpa : P[1]'(by omega) = a := by
    exact (hget 0 (by omega) (by omega)).trans (getElem_zero_of_head? hB.head?_eq (by omega))
  have hpb : P[P.length - 2]'(by omega) = b := by
    have heq : P.length - 2 = (B.length - 1) + 1 := by
      -- unfold the goal: the steps below need this form
      change (u :: (B ++ [v])).length - 2 = _
      omega
    exact (getElem_eq_of_index_eq P heq (by omega) (by
      omega)).trans ((hget (B.length - 1) (by omega) (by omega)).trans
        (getElem_last_of_getLast? hB.getLast?_eq (by omega)))
  intro f hf
  have hc := h9 Y (Or.inl rfl) P hP.1 hP5 hPeven
    (hedges.1.symm ▸ hfirst) (hedges.2.1.symm ▸ hlast) hint f hf
  simpa only [hpa, hpb] using hc

/-- An even track whose end edges are complete and whose internal edges are not has length two, if
some complete edge misses all its internal vertices. -/
theorem length_two_of_penultimateIncidence
    {V : Type*} {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {Y : Set V} {y₁ y₂ : V}
    (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (Y' : Set V) (hY' : Y' = Y ∨ Y' = Y \ {y₁} ∨ Y' = Y \ {y₂})
    {B : List (Fin n)} (hB : IsTrackList H B) (hB2 : 2 ≤ B.length)
    (heven : Even (pathLength B))
    (hfirst : s(B[0]'(by omega), B[1]'(by omega)) ∈ completeEdges G H K φ Y')
    (hlast : s(B[B.length - 2]'(by omega), B[B.length - 1]'(by omega)) ∈
      completeEdges G H K φ Y')
    (hint : ∀ i : ℕ, 1 ≤ i → ∀ hi : i + 2 < B.length,
      s(B[i]'(by omega), B[i + 1]'(by omega)) ∉ completeEdges G H K φ Y')
    {e : Sym2 (Fin n)} (he : e ∈ completeEdges G H K φ Y')
    (hmiss : ∀ w ∈ interior B, w ∉ e) : pathLength B = 2 := by
  have hlt : B.length < 5 := by
    by_contra h
    have h5 : 5 ≤ B.length := by omega
    rcases h9 Y' hY' B hB h5 heven hfirst hlast hint e he with h | h
    · exact hmiss _ (getElem_succ_mem_interior B 0 (by omega)) h
    · have hi : B[B.length - 2]'(by omega) ∈ interior B := by
        have hm := getElem_succ_mem_interior B (B.length - 3) (by omega)
        rwa [getElem_eq_of_index_eq B (show B.length - 3 + 1 = B.length - 2 by omega)
          (by omega) (by omega)] at hm
      exact hmiss _ hi h
  obtain ⟨k, hk⟩ := heven
  simp only [pathLength] at hk ⊢
  omega

/-- If `B₁` is an even track from `b` to `b₁`, `b₁` is adjacent to `b₂` and `b` is adjacent to `b₃`,
then every track from `b₂` to `b₃` is even. The vertices `b₂` and `b₃` have the same colour. -/
theorem fourth_branch_even
    {W : Type*} {H : SimpleGraph W} (hbip : H.IsBipartite)
    {B₁ B₄ : List W} {b b₁ b₂ b₃ : W}
    (hfrom₁ : IsTrackFrom H B₁ b b₁) (heven : Even (pathLength B₁))
    (h12 : H.Adj b₁ b₂) (h03 : H.Adj b b₃)
    (hfrom₄ : IsTrackFrom H B₄ b₂ b₃) : Even (pathLength B₄) := by
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
  have h01 := (even_pathLength_iff col hfrom₁).mp heven
  apply (even_pathLength_iff col hfrom₄).mpr
  exact bool_eq_of_ne_ne (col b) (col b₂) (col b₃)
    (h01.symm ▸ col.valid h12) (col.valid h03)

/-- Every edge incident with a branch-vertex belongs to a branch oriented from that vertex.
This is the choice "Let `B₄` be the branch of `H` containing `e₄`." -/
theorem branch_from_incident
    {m n : ℕ} {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3)
    {H : SimpleGraph (Fin n)} (hsub : IsSubdivision J H)
    {b : Fin n} (hb : b ∈ branchVertices H)
    {e : Sym2 (Fin n)} (he : e ∈ H.incidenceSet b) :
    ∃ (B : List (Fin n)) (b' : Fin n),
      IsBranch H B ∧ e ∈ trackEdges B ∧ IsTrackFrom H B b b' := by
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hdegJ : ∀ u : Fin m, 3 ≤ (J.neighborSet u).ncard := fun u =>
    three_le_degree_of_three_connected J hJ u
  have hbv₁ : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices hι htrack hlen hdisj hnew hdegJ
  have hbv₂ : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range htrack hrev hdisj hcover hedges
  have hTint : ∀ u v : Fin m, J.Adj u v → ∀ w ∈ interior (T u v),
      w ∉ branchVertices H := fun u v huv w hw hbw => hnew u v huv w hw (hbv₂ hbw)
  have hTbranch : ∀ u v : Fin m, J.Adj u v → IsBranch H (T u v) := by
    intro u v huv
    exact isBranch_of_ends_branch (htrack u v huv)
      (fun huvEq => huv.ne (hι huvEq)) (hTint u v huv)
      (hbv₁ ⟨u, rfl⟩) (hbv₁ ⟨v, rfl⟩)
  have hbranchFor : ∀ e : Sym2 (Fin n), e ∈ H.incidenceSet b →
      ∃ (B : List (Fin n)) (b' : Fin n),
        IsBranch H B ∧ e ∈ trackEdges B ∧ IsTrackFrom H B b b' := by
    intro e he
    have heE : e ∈ H.edgeSet := he.1
    rw [hedges] at heE
    simp only [Set.mem_iUnion] at heE
    obtain ⟨u, v, huv, heT⟩ := heE
    have hbT : b ∈ T u v :=
      ends_mem_of_mem_trackEdges heT he.2
    have hbnotint : b ∉ interior (T u v) := fun hbint => hTint u v huv b hbint hb
    have hbends := mem_ends_of_mem
      (htrack u v huv).2.1 (htrack u v huv).2.2 hbT hbnotint
    rcases hbends with hbU | hbV
    · refine ⟨T u v, ι v, hTbranch u v huv, heT, ?_⟩
      rw [hbU]
      exact htrack u v huv
    · refine ⟨T v u, ι u, hTbranch v u huv.symm, ?_, ?_⟩
      · rw [hrev u v huv, trackEdges_reverse]
        exact heT
      · rw [hbV]
        exact htrack v u huv.symm
  exact hbranchFor e he

end PaperLib.PerfectGraph
