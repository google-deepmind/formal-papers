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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.CleanTrackJoin
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackGlue
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A common neighbour of the window ends

When the two ends of the window lie on the same side of the bipartition, this file shows that each
end has exactly one edge of `X` outside the window, and that these two edges share their other end.

## Main results

* `common_outer_neighbor`: on the same side, the window ends have a common neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- A single edge, read as a track. -/
theorem pair_track {H : SimpleGraph W} {a b : W} (hab : H.Adj a b) :
    IsTrackFrom H [a, b] a b := by
  refine ⟨⟨by simp, by simp [hab.ne], ?_⟩, rfl, rfl⟩
  intro k hk
  have hk0 : k = 0 := by simpa using hk
  subst k
  exact hab

omit [DecidableEq W] [Fintype W] in
/-- Any two outer marked edges at the ends of a same-biparity window share their far end. -/
private theorem outer_neighbors_equal [Finite W] (H : SimpleGraph W)
    (hc3 : CyclicallyThreeConnected H)
    (X : Set (Sym2 W)) (hnotrack : NoEvenTrackBetweenEdges H X) {B : List W} (hB : IsBranch H B)
    {i j : ℕ} (hij : i < j) (hj : j < B.length)
    (houtside : X \ trackEdges (trackSlice B i j) ⊆ incidentEdges H B[i] ∪ incidentEdges H B[j])
    (hsame : SameBiparity H B[i] B[j]) {a₁ a₂ : W}
    (hA₁ : s(B[i], a₁) ∈ markedEdgesOffTrack H X (trackSlice B i j) B[i])
    (hA₂ : s(B[j], a₂) ∈ markedEdgesOffTrack H X (trackSlice B i j) B[j]) : a₁ = a₂ := by
  classical
  have := Fintype.ofFinite W
  by_contra hne
  let C := trackSlice B i j
  obtain ⟨⟨⟨hadj₁, -⟩, hA₁X⟩, hA₁not⟩ := hA₁
  obtain ⟨⟨⟨hadj₂, -⟩, hA₂X⟩, hA₂not⟩ := hA₂
  obtain ⟨⟨-, hBnd, -⟩, -, -⟩ := id hB
  have hcne : B[i]'(by omega) ≠ B[j]'hj := by
    intro h
    have := hBnd.getElem_inj_iff.mp h
    omega
  have ha₁j : a₁ ≠ B[j]'hj := by
    intro h
    exact hA₁not (by rw [h]; exact end_edge_in_window hc3 hB hij hj (h ▸ hadj₁))
  have ha₂i : a₂ ≠ B[i]'(by omega) := by
    intro h
    apply hA₂not
    rw [h, Sym2.eq_swap]
    exact end_edge_in_window hc3 hB hij hj (h ▸ hadj₂.symm)
  have ha₁ : a₁ ∈ Outside C \ {B[i], B[j]} :=
    ⟨outside_edge_ends hB hij hj hadj₁ hA₁not a₁ (by simp), by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hadj₁.ne.symm, ha₁j⟩⟩
  have ha₂ : a₂ ∈ Outside C \ {B[i], B[j]} :=
    ⟨outside_edge_ends hB hij hj hadj₂ hA₂not a₂ (by simp), by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ha₂i, hadj₂.ne.symm⟩⟩
  obtain ⟨R, ⟨⟨hRpne, hRpnd, hRpadj⟩, hRpends⟩, hRmem⟩ := exists_isPathFrom_of_connected
    (window_complement_connected H hc3 hB hij hj) ha₁ ha₂
  have hRdadj : ∀ k, (hk : k + 1 < R.length) → (H.deleteEdges (trackEdges C)).Adj R[k] R[k + 1] :=
    fun k hk => (hRpadj k (k + 1) (by omega) hk).2 (Or.inl rfl)
  have hR : IsTrackFrom H R a₁ a₂ :=
    ⟨⟨hRpne, hRpnd, fun k hk => (SimpleGraph.deleteEdges_adj.mp (hRdadj k hk)).1⟩, hRpends⟩
  have hRlen : 2 ≤ R.length := by
    have hpos := List.length_pos_of_ne_nil hRpne
    by_contra h
    have hlen1 : R.length = 1 := by omega
    have h1 := track_head hR hpos
    have h2 := last_vertex hR
    rw [getElem_eq_of_index_eq R (by omega : R.length - 1 = 0) (by omega) (by omega)] at h2
    exact hne (h1.symm.trans h2)
  have hiR : B[i]'(by omega) ∉ R := by
    intro h
    exact (hRmem _ h).2 (Or.inl rfl)
  have hjR : B[j]'hj ∉ R := by
    intro h
    exact (hRmem _ h).2 (Or.inr rfl)
  have hclean : ∀ e ∈ trackEdges R, e ∉ X := by
    rintro e ⟨k, hk, rfl⟩ heX
    have heC := (SimpleGraph.deleteEdges_adj.mp (hRdadj k hk)).2
    rcases houtside ⟨heX, heC⟩ with he | he
    · rcases Sym2.mem_iff.mp he.2 with h | h
      · exact hiR (h ▸ List.getElem_mem (by omega))
      · exact hiR (h ▸ List.getElem_mem hk)
    · rcases Sym2.mem_iff.mp he.2 with h | h
      · exact hjR (h ▸ List.getElem_mem (by omega))
      · exact hjR (h ▸ List.getElem_mem hk)
  have hP := pair_track hadj₁
  have hcommon : ∀ w ∈ [B[i]'(by omega), a₁], w ∈ R → w = a₁ := by
    intro w hw hwR
    rcases List.mem_cons.mp hw with h | h
    · exact (hiR (h ▸ hwR)).elim
    · exact List.mem_singleton.mp h
  have hjP : B[j]'hj ∉ [B[i]'(by omega), a₁] := by
    simp [hcne.symm, ha₁j.symm]
  have hodd := clean_join_odd hnotrack hP hR (by simp) hRlen hcommon hjP hjR
    hadj₂.symm hA₁X (by simpa only [Sym2.eq_swap] using hA₂X)
    (fun e he _ => head_edge_unique hP.1 (by simp) he (by
      obtain ⟨k, hk, rfl⟩ := he
      have hk0 : k = 0 := by simpa using hk
      subst k
      simp)) hclean
  obtain ⟨hglue, hmem⟩ := isTrackFrom_append_tail
    H [B[i]'(by omega), a₁] R B[i] a₁ a₂ hP hR hcommon
  have hjglue : B[j]'hj ∉ [B[i]'(by omega), a₁] ++ R.tail := by
    intro h
    rcases hmem _ h with h | h
    · exact hjP h
    · exact hjR h
  have heven := hsame _ (isTrackFrom_concat hglue hadj₂.symm hjglue)
  simp only [trackLength, List.length_append, List.length_cons, List.length_nil,
    List.length_tail, Nat.even_iff, Nat.odd_iff] at heven hodd
  omega

omit [DecidableEq W] [Fintype W] in
/-- Let `C` be a stretch of a branch such that every edge of `X` outside `C` is at an end of `C`,
and both ends `c₁, c₂` have an edge of `X` outside `C`. If there is no even track between edges of
`X` and `c₁, c₂` lie on the same side of the bipartition, then there is a vertex `a` such that `c₁a`
and `c₂a` are the only edges of `X` at `c₁` and `c₂` outside `C`. -/
theorem common_outer_neighbor [Finite W] (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H)
    (X : Set (Sym2 W)) (hnotrack : NoEvenTrackBetweenEdges H X) {B : List W} (hB : IsBranch H B)
    {i j : ℕ} (hij : i < j) (hj : j < B.length)
    (hA₁ : (markedEdgesOffTrack H X (trackSlice B i j) B[i]).Nonempty)
    (hA₂ : (markedEdgesOffTrack H X (trackSlice B i j) B[j]).Nonempty)
    (houtside : X \ trackEdges (trackSlice B i j) ⊆ incidentEdges H B[i] ∪ incidentEdges H B[j])
    (hsame : SameBiparity H B[i] B[j]) :
    ∃ a : W, markedEdgesOffTrack H X (trackSlice B i j) B[i] = {s(B[i], a)} ∧
      markedEdgesOffTrack H X (trackSlice B i j) B[j] = {s(B[j], a)} := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨e, he⟩ := hA₁
  obtain ⟨f, hf⟩ := hA₂
  obtain ⟨⟨⟨-, hea_mem⟩, -⟩, -⟩ := id he
  obtain ⟨⟨⟨-, hfb_mem⟩, -⟩, -⟩ := id hf
  obtain ⟨a, hea⟩ := Sym2.mem_iff_exists.mp hea_mem
  obtain ⟨b, hfb⟩ := Sym2.mem_iff_exists.mp hfb_mem
  subst e
  subst f
  have hab := outer_neighbors_equal H hc3 X hnotrack hB hij hj houtside hsame he hf
  subst b
  refine ⟨a, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · intro e he'
      obtain ⟨⟨⟨-, he'_mem⟩, -⟩, -⟩ := id he'
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp he'_mem
      have h := outer_neighbors_equal H hc3 X hnotrack hB hij hj houtside hsame he' hf
      simp [h]
    · exact Set.singleton_subset_iff.mpr he
  · apply Set.Subset.antisymm
    · intro e he'
      obtain ⟨⟨⟨-, he'_mem⟩, -⟩, -⟩ := id he'
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp he'_mem
      have h := outer_neighbors_equal H hc3 X hnotrack hB hij hj houtside hsame he he'
      simp [← h]
    · exact Set.singleton_subset_iff.mpr hf

end PaperLib.PerfectGraph
