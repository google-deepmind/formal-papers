/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.MinimalWindow
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchExternalEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Edges of `X` around a window

This file proves facts about branches used on both sides of the parity split. If a window meets
every edge of `X`, then every edge of `X` outside the window is at one of its ends. Once all edges
at the window ends outside the window are in `X`, the position of the window inside its branch
decides which outcome holds.

## Main results

* `edges_outside_window_meet_an_end`: edges of `X` outside the window meet its ends
* `classify_after_exhaustion`: the position of the window decides the outcome

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- A subtrack uses only edges of the original track. -/
private theorem trackEdges_slice_subset (B : List W) {i j : ℕ} (hj : j < B.length) (hij : i ≤ j) :
    trackEdges (trackSlice B i j) ⊆ trackEdges B := by
  rintro e ⟨k, hk, rfl⟩
  have hlen := length_trackSlice B hj hij
  have hk' : k < (trackSlice B i j).length := by omega
  refine ⟨i + k, by omega, ?_⟩
  have hidx : i + (k + 1) = i + k + 1 := by omega
  rw [getElem_trackSlice B hk' (by omega), getElem_trackSlice B hk (by omega),
    getElem_eq_of_index_eq B hidx _ _]

omit [Fintype W] [DecidableEq W] in
/-- Reversing a branch gives a branch. -/
theorem isBranch_list_reverse {H : SimpleGraph W} {q : List W} (hq : IsBranch H q) :
    IsBranch H q.reverse := by
  refine ⟨isTrackList_reverse hq.1, ?_, ?_⟩
  · intro v hv
    exact hq.2.1 v (mem_trackInterior_reverse.mp hv)
  · intro q' hq' hq'int hsub hverts
    have hsub' : trackEdges q ⊆ trackEdges q' := by
      simpa [trackEdges_reverse] using hsub
    have hverts' : ∀ v ∈ q, v ∈ q' := by
      intro v hv
      exact hverts v (by simpa using hv)
    have heq := hq.2.2 q' hq' hq'int hsub' hverts'
    simpa [trackEdges_reverse] using heq

omit [Fintype W] [DecidableEq W] in
/-- A branch with at least one edge, named from its first to its last vertex. -/
theorem branch_from_ends {H : SimpleGraph W} {B : List W} (hB : IsBranch H B)
    (h2 : 2 ≤ B.length) :
    IsTrackFrom H B B[0] B[B.length - 1] := by
  refine ⟨hB.1, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]

omit [DecidableEq W] [Fintype W] in
/-- Every edge at a non-end vertex of a branch belongs to that branch. -/
theorem incidentEdges_internal_subset [Finite W] {H : SimpleGraph W} {B : List W}
    (hB : IsBranch H B) {k : ℕ} (hk₀ : 0 < k) (hkL : k + 1 < B.length) :
    incidentEdges H B[k] ⊆ trackEdges B := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨⟨_, hnd, hadjB⟩, _, _⟩ := id hB
  intro e he
  by_contra heB
  let d : Sym2 W := s(B[k - 1]'(by omega), B[k]'(by omega))
  have hk1 : k - 1 + 1 = k := by omega
  have hdB : d ∈ trackEdges B := by
    refine ⟨k - 1, by omega, ?_⟩
    dsimp [d]
    rw [getElem_eq_of_index_eq B hk1 _ _]
  have hdE : d ∈ H.edgeSet := by
    dsimp [d]
    have hadj := hadjB (k - 1) (by omega)
    rw [getElem_eq_of_index_eq B hk1 _ _] at hadj
    exact hadj
  have hkd : B[k]'(by omega) ∈ d := by
    dsimp [d]
    exact Sym2.mem_mk_right _ _
  have hends :=
    external_edge_meets_branch_only_at_ends
      hB (branch_from_ends hB (by omega)) hdB he.1 heB he.2 hkd
  rcases hends with h | h
  · have hi := hnd.getElem_inj_iff.mp h
    omega
  · have hi := hnd.getElem_inj_iff.mp h
    omega

omit [DecidableEq W] [Fintype W] in
/-- If every edge of `X` has an end on the stretch `C` of a branch, then every edge of `X` that is
not in `C` is at one of the two ends of `C`. An edge at an internal vertex of `C` is an edge of `C`.
-/
theorem edges_outside_window_meet_an_end [Finite W] (H : SimpleGraph W) (X : Set (Sym2 W))
    (hXE : X ⊆ H.edgeSet) {B : List W} (hB : IsBranch H B) {i j : ℕ}
    (hij : i < j) (hj : j < B.length) (hmeet : MeetsEveryEdge X (trackSlice B i j)) :
    X \ trackEdges (trackSlice B i j) ⊆
      incidentEdges H B[i] ∪ incidentEdges H B[j] := by
  classical
  have := Fintype.ofFinite W
  intro e he
  obtain ⟨w, hwC, hwe⟩ := hmeet e he.1
  by_cases hwi : w = B[i]'(by omega)
  · exact Or.inl ⟨hXE he.1, hwi ▸ hwe⟩
  by_cases hwj : w = B[j]'hj
  · exact Or.inr ⟨hXE he.1, hwj ▸ hwe⟩
  obtain ⟨k, hk, hik, hkj, hBkw⟩ := (mem_trackSlice_iff hj (by omega)).mp hwC
  have hik' : i < k := by
    by_contra h
    have hki : k = i := by omega
    apply hwi
    rw [← hBkw]
    exact getElem_eq_of_index_eq B hki _ _
  have hkj' : k < j := by
    by_contra h
    have hkjEq : k = j := by omega
    apply hwj
    rw [← hBkw]
    exact getElem_eq_of_index_eq B hkjEq _ _
  have hk₀ : 0 < k := lt_of_le_of_lt (Nat.zero_le i) hik'
  have hkL : k + 1 < B.length := lt_of_le_of_lt (Nat.succ_le_iff.mpr hkj') hj
  have heB : e ∈ trackEdges B := incidentEdges_internal_subset hB hk₀ hkL
    ⟨hXE he.1, by rw [hBkw]; exact hwe⟩
  obtain ⟨l, hl, hel⟩ := heB
  have hwedge : w ∈ s(B[l]'(by omega), B[l + 1]'hl) := hel ▸ hwe
  obtain ⟨⟨_, hnd, _⟩, _, _⟩ := id hB
  have hli : i ≤ l ∧ l < j := by
    rcases Sym2.mem_iff.mp hwedge with h | h
    · have := hnd.getElem_inj_iff.mp (hBkw.trans h); omega
    · have := hnd.getElem_inj_iff.mp (hBkw.trans h); omega
  exfalso
  apply he.2
  have hlen := length_trackSlice B hj (le_of_lt hij)
  have hidx1 : i + (l - i) = l := by omega
  have hidx2 : i + (l - i + 1) = l + 1 := by omega
  refine ⟨l - i, by omega, ?_⟩
  rw [getElem_trackSlice B (by omega) (by omega), getElem_trackSlice B (by omega) (by omega),
    getElem_eq_of_index_eq B hidx1 _ _, getElem_eq_of_index_eq B hidx2 _ _]
  exact hel

omit [DecidableEq W] [Fintype W] in
/-- Suppose the ends of the window `C` lie on different sides of the bipartition, every edge of `X`
outside `C` is at an end of `C`, and every edge at an end of `C` outside `C` is in `X`. Then
`EdgesInBranch`, `EdgesAtBranchEnd` or `EdgesAtOddBranchEnds` holds, depending on where `C` sits
inside its branch. -/
theorem classify_after_exhaustion [Finite W] (H : SimpleGraph W) (X : Set (Sym2 W))
    {B : List W} (hB : IsBranch H B) {i j : ℕ} (hij : i < j) (hj : j < B.length)
    (hdiff : DifferentBiparity H B[i] B[j])
    (houtside : X \ trackEdges (trackSlice B i j) ⊆
      incidentEdges H B[i] ∪ incidentEdges H B[j])
    (hempty : unmarkedEdgesOffTrack H X (trackSlice B i j) B[i] ∪
      unmarkedEdgesOffTrack H X (trackSlice B i j) B[j] = ∅) :
    EdgesInBranch H X ∨ EdgesAtBranchEnd H X ∨ EdgesAtOddBranchEnds H X := by
  have := Fintype.ofFinite W
  classical
  have hB₂ : 2 ≤ B.length := by omega
  have hBfrom : IsTrackFrom H B B[0] B[B.length - 1] := branch_from_ends hB hB₂
  have hCfrom : IsTrackFrom H (trackSlice B i j) B[i] B[j] :=
    isTrackFrom_trackSlice hB.1 hj (by omega)
  have hCsub : trackEdges (trackSlice B i j) ⊆ trackEdges B :=
    trackEdges_slice_subset B hj (by omega)
  have hfull₁ : incidentEdges H B[i] \ trackEdges (trackSlice B i j) ⊆ X := fun e he => by
    by_contra heX
    exact Set.eq_empty_iff_forall_notMem.mp hempty e (Or.inl ⟨⟨he.1, heX⟩, he.2⟩)
  have hfull₂ : incidentEdges H B[j] \ trackEdges (trackSlice B i j) ⊆ X := fun e he => by
    by_contra heX
    exact Set.eq_empty_iff_forall_notMem.mp hempty e (Or.inr ⟨⟨he.1, heX⟩, he.2⟩)
  have hEqC : X \ trackEdges (trackSlice B i j) =
      (incidentEdges H B[i] ∪ incidentEdges H B[j]) \ trackEdges (trackSlice B i j) := by
    refine Set.Subset.antisymm (fun e he => ⟨houtside he, he.2⟩) (fun e he => ?_)
    rcases he.1 with he₁ | he₂
    · exact ⟨hfull₁ ⟨he₁, he.2⟩, he.2⟩
    · exact ⟨hfull₂ ⟨he₂, he.2⟩, he.2⟩
  by_cases hi₀ : i = 0
  · by_cases hjL : j = B.length - 1
    · right; right
      have hCeq : trackSlice B i j = B := by
        subst i; rw [hjL]
        have hlen : B.length - 1 + 1 = B.length := by omega
        simp only [trackSlice, List.drop_zero, Nat.sub_zero, hlen, List.take_length]
      have hodd : Odd (trackLength B) := hCeq ▸ hdiff (trackSlice B i j) hCfrom
      refine ⟨B, B[0], B[B.length - 1], hB, hBfrom, hodd, ?_⟩
      rw [hCeq] at hEqC
      simpa only [hi₀, hjL] using hEqC
    · right; left
      have hjInt : j + 1 < B.length := by omega
      refine ⟨B, B[0], B[B.length - 1], hB, hBfrom, Set.Subset.antisymm ?_ ?_⟩
      · intro e he
        have heC : e ∉ trackEdges (trackSlice B i j) := fun hc ↦ he.2 (hCsub hc)
        rcases houtside ⟨he.1, heC⟩ with he₁ | he₂
        · rw [← getElem_eq_of_index_eq B hi₀ (by omega) (by omega)]
          exact ⟨he₁, he.2⟩
        · exact (he.2 (incidentEdges_internal_subset hB (by omega) hjInt he₂)).elim
      · intro e he
        have heC : e ∉ trackEdges (trackSlice B i j) := fun hc ↦ he.2 (hCsub hc)
        exact ⟨hfull₁ ⟨by simpa only [hi₀] using he.1, heC⟩, he.2⟩
  · by_cases hjL : j = B.length - 1
    · right; left
      refine ⟨B.reverse, B[B.length - 1], B[0], isBranch_list_reverse hB,
        isTrackFrom_reverse hBfrom, ?_⟩
      have hEq : X \ trackEdges B = incidentEdges H B[B.length - 1] \ trackEdges B := by
        refine Set.Subset.antisymm ?_ ?_
        · intro e he
          have heC : e ∉ trackEdges (trackSlice B i j) := fun hc ↦ he.2 (hCsub hc)
          rcases houtside ⟨he.1, heC⟩ with he₁ | he₂
          · exact (he.2 (incidentEdges_internal_subset hB (by omega) (by omega) he₁)).elim
          · rw [← getElem_eq_of_index_eq B hjL hj (by omega)]
            exact ⟨he₂, he.2⟩
        · intro e he
          have heC : e ∉ trackEdges (trackSlice B i j) := fun hc ↦ he.2 (hCsub hc)
          exact ⟨hfull₂ ⟨by simpa only [hjL] using he.1, heC⟩, he.2⟩
      simpa only [trackEdges_reverse] using hEq
    · left
      refine ⟨B, hB, fun e heX => ?_⟩
      by_cases heC : e ∈ trackEdges (trackSlice B i j)
      · exact hCsub heC
      · rcases houtside ⟨heX, heC⟩ with he₁ | he₂
        · exact incidentEdges_internal_subset hB (by omega) (by omega) he₁
        · exact incidentEdges_internal_subset hB (by omega) (by omega) he₂

end PaperLib.PerfectGraph
