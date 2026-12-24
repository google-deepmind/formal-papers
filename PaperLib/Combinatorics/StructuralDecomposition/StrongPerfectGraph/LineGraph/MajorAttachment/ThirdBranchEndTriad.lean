/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteEdgeExtraPair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.NoMixedFourCycle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import Mathlib.Tactic.TypeStar

/-!
# The far end of the third branch is a triad

When the antipath `Q` is odd, this file shows that the far end `b₃` of the third branch is a triad.
The proof uses the meeting property of complete edges and bipartiteness of `H`.

## Main results

* `triad_third_branch_end_of_odd_antipath`: the end of the third branch is a triad

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- An edge outside a track, incident with an internal vertex of the track, is a third
incident edge there; hence that vertex is a branch-vertex. -/
private theorem branch_of_external_edge_at_interior {W : Type*} [Finite W]
    {H : SimpleGraph W} {B : List W} {w : W} {f : Sym2 W}
    (hB : IsTrackList H B) (hw : w ∈ interior B)
    (hfE : f ∈ H.edgeSet) (hwf : w ∈ f) (hfout : f ∉ trackEdges B) :
    w ∈ branchVertices H := by
  classical
  obtain ⟨j, hj, hjw⟩ := (mem_interior_iff_exists_getElem_succ B w).mp hw
  let e₁ : Sym2 W := s(B[j]'(by omega), B[j + 1]'(by omega))
  let e₂ : Sym2 W := s(B[j + 1]'(by omega), B[j + 2]'(by omega))
  have he₁B : e₁ ∈ trackEdges B := ⟨j, by omega, rfl⟩
  have he₂B : e₂ ∈ trackEdges B := ⟨j + 1, by omega, rfl⟩
  have he₁E : e₁ ∈ H.edgeSet := hB.adj j (by omega)
  have he₂E : e₂ ∈ H.edgeSet := hB.adj (j + 1) (by omega)
  have hw₁ : w ∈ e₁ := by
    rw [← hjw]
    exact Sym2.mem_mk_right _ _
  have hw₂ : w ∈ e₂ := by
    rw [← hjw]
    exact Sym2.mem_mk_left _ _
  have he₁e₂ : e₁ ≠ e₂ := by
    intro h
    dsimp [e₁, e₂] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · have := hB.nodup.getElem_inj_iff.mp h1
      omega
    · have := hB.nodup.getElem_inj_iff.mp h1
      omega
  have he₁f : e₁ ≠ f := by
    intro h
    exact hfout (h ▸ he₁B)
  have he₂f : e₂ ≠ f := by
    intro h
    exact hfout (h ▸ he₂B)
  have hsub : ({e₁, e₂, f} : Set (Sym2 W)) ⊆ H.incidenceSet w := by
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨he₁E, hw₁⟩
    · exact ⟨he₂E, hw₂⟩
    · exact ⟨hfE, hwf⟩
  have hthree : ({e₁, e₂, f} : Set (Sym2 W)).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨e₁, e₂, f, he₁e₂, he₁f, he₂f, rfl⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hthree, incidenceSet_ncard] at hle
  exact mem_branchVertices_iff.mpr hle

/-- From a `BranchChoice`, the three branches have length at least two and their ends are
pairwise distinct branch-vertices. -/
private theorem branchChoice_far_ends_distinct
    {V : Type*} {G : SimpleGraph V}
    {m : ℕ} {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3)
    {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (hsub : IsBipartiteSubdivision J H) {φ : H.lineGraph ≃g G.induce K}
    {Y : Set V}
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    {b : Fin n} {e₁ e₂ e₃ : Sym2 (Fin n)} {B₁ B₂ B₃ : List (Fin n)} {b₁ b₂ b₃ : Fin n}
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃) :
    2 ≤ B₁.length ∧ 2 ≤ B₂.length ∧ 2 ≤ B₃.length ∧
      b₁ ∈ branchVertices H ∧ b₂ ∈ branchVertices H ∧ b₃ ∈ branchVertices H ∧
      b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃ ∧ b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ := by
  classical
  obtain ⟨hb, -, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc, he₃e₁, he₃e₂,
    hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩ := hbc
  have edge_len : ∀ {B : List (Fin n)} {e : Sym2 (Fin n)},
      e ∈ trackEdges B → 1 ≤ pathLength B := fun ⟨_, hi, _⟩ => by rw [pathLength]; omega
  have hlen₁ := edge_len he₁B₁
  have hlen₂ := edge_len he₂B₂
  have hlen₃ := edge_len he₃B₃
  have hlist₁ : 2 ≤ B₁.length := by rw [pathLength] at hlen₁; omega
  have hlist₂ : 2 ≤ B₂.length := by rw [pathLength] at hlen₂; omega
  have hlist₃ : 2 ≤ B₃.length := by rw [pathLength] at hlen₃; omega
  have hb₁v := (branchEnds_mem_branchVertices J hJ H hsub.1 B₁ b b₁ hB₁ hfrom₁ hlen₁).2
  have hb₂v := (branchEnds_mem_branchVertices J hJ H hsub.1 B₂ b b₂ hB₂ hfrom₂ hlen₂).2
  have hb₃v := (branchEnds_mem_branchVertices J hJ H hsub.1 B₃ b b₃ hB₃ hfrom₃ hlen₃).2
  have ends_ne : ∀ (B : List (Fin n)) (c : Fin n), IsTrackFrom H B b c →
      2 ≤ B.length → b ≠ c := fun B c hfrom hlen heq => by
    have h0 : B[0]'(by omega) = b := getElem_zero_of_head? hfrom.head?_eq (by omega)
    have hl : B[B.length - 1]'(by omega) = c :=
        getElem_last_of_getLast? hfrom.getLast?_eq (by omega)
    have hi : (0 : ℕ) = B.length - 1 := hfrom.nodup.getElem_inj_iff.mp (by rw [h0, hl, heq])
    omega
  obtain ⟨ι, T, hι, htrack, hTlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub.1
  have hdeg := three_le_degree_of_three_connected J hJ
  have far_ne : ∀ (B B' : List (Fin n)) (c c' : Fin n) (e e' : Sym2 (Fin n)),
      IsBranch H B → IsTrackFrom H B b c → 2 ≤ B.length → c ∈ branchVertices H →
      IsBranch H B' → IsTrackFrom H B' b c' → 2 ≤ B'.length →
      e ∈ trackEdges B → e ∈ H.incidenceSet b →
      e' ∈ trackEdges B' → e' ∈ H.incidenceSet b → e ≠ e' → c ≠ c' := by
    intro B B' c c' e e' hBr hFr hL hc hBr' hFr' hL' heB heI heB' heI' hee' hcc'
    have hEq := trackEdges_eq_of_same_ends hι htrack hTlen hrev hdisj hnew hcover hedges hdeg
      hBr hL hFr hBr' hL' hFr' hb hc (Or.inl ⟨rfl, hcc'.symm⟩)
    exact hee' ((trackEdge_at_head hFr' hL' (hEq ▸ heB) heI.2).trans
      (trackEdge_at_head hFr' hL' heB' heI'.2).symm)
  obtain ⟨-, -, -, -, -, hX₁X₂, -, -⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have he₁e₂ : e₁ ≠ e₂ := fun h => Set.disjoint_left.mp hX₁X₂ he₁X₁ (h ▸ he₂X₂)
  exact ⟨hlist₁, hlist₂, hlist₃, hb₁v, hb₂v, hb₃v,
    ends_ne B₁ b₁ hfrom₁ hlist₁, ends_ne B₂ b₂ hfrom₂ hlist₂, ends_ne B₃ b₃ hfrom₃ hlist₃,
    far_ne B₁ B₂ b₁ b₂ e₁ e₂ hB₁ hfrom₁ hlist₁ hb₁v hB₂ hfrom₂ hlist₂ he₁B₁ he₁inc he₂B₂ he₂inc
      he₁e₂,
    far_ne B₁ B₃ b₁ b₃ e₁ e₃ hB₁ hfrom₁ hlist₁ hb₁v hB₃ hfrom₃ hlist₃ he₁B₁ he₁inc he₃B₃ he₃inc
      he₃e₁.symm,
    far_ne B₂ B₃ b₂ b₃ e₂ e₃ hB₂ hfrom₂ hlist₂ hb₂v hB₃ hfrom₃ hlist₃ he₂B₂ he₂inc he₃B₃ he₃inc
      he₃e₂.symm⟩

/-- An edge at `b₃` not containing `b` that meets the first edge `e` of a branch `B` from `b` to
`c` must meet `e` at `c`, forcing `B` to be the single edge `s(b, c)` and `f = s(c, b₃)`. -/
private theorem branch_edge_and_far_edge_of_meet {n : ℕ} {H : SimpleGraph (Fin n)}
    {b b₃ c : Fin n} {B : List (Fin n)} {e f : Sym2 (Fin n)}
    (hb₃v : b₃ ∈ branchVertices H) (hbb₃ : b ≠ b₃) (hbc : b ≠ c) (hcb₃ : c ≠ b₃)
    (hBr : IsBranch H B) (hFr : IsTrackFrom H B b c) (hL : 2 ≤ B.length)
    (heB : e ∈ trackEdges B) (heI : e ∈ H.incidenceSet b)
    (hfE : f ∈ H.edgeSet) (hfI : f ∈ H.incidenceSet b₃) (hbnf : b ∉ f) (hmeet : MeetEdges f e) :
    pathLength B = 1 ∧ e = s(b, c) ∧ f = s(c, b₃) := by
  have hb₃notB : b₃ ∉ B := fun hb₃B => by
    have hb₃notint : b₃ ∉ interior B := fun hi => hBr.2.1 b₃ hi hb₃v
    rcases mem_ends_of_mem hFr.head?_eq hFr.getLast?_eq hb₃B hb₃notint with h | h
    · exact hbb₃ h.symm
    · exact hcb₃ h.symm
  have hfoutB : f ∉ trackEdges B := fun hfB => trackEdge_avoids hb₃notB hfB hfI.2
  have hm : ∃ w : Fin n, w ∈ f ∧ w ∈ e := by
    simpa only [MeetEdges, DisjointEdges, not_forall, not_not] using hmeet
  obtain ⟨w, hwf, hwe⟩ := hm
  have hwb : w ≠ b := fun h => hbnf (h ▸ hwf)
  have hwB : w ∈ B := by
    obtain ⟨i, hi, hie⟩ := heB
    rw [hie] at hwe
    rcases Sym2.mem_iff.mp hwe with h | h <;> rw [h] <;> exact List.getElem_mem _
  have hwc : w = c := by
    by_contra hwc
    have hwint : w ∈ interior B := by
      by_contra hwint
      rcases mem_ends_of_mem hFr.head?_eq hFr.getLast?_eq hwB hwint with h | h
      · exact hwb h
      · exact hwc h
    exact hBr.2.1 w hwint (branch_of_external_edge_at_interior hBr.1 hwint hfE hwf hfoutB)
  have heq : e = s(b, c) := eq_sym2_of_mem_mem hbc heI.2 (hwc ▸ hwe)
  have hfeq : f = s(c, b₃) := eq_sym2_of_mem_mem hcb₃ (hwc ▸ hwf) hfI.2
  have heFirst := trackEdge_at_head hFr hL heB heI.2
  have h0 : B[0]'(by omega) = b := getElem_zero_of_head? hFr.head?_eq (by omega)
  have hl : B[B.length - 1]'(by omega) = c := getElem_last_of_getLast? hFr.getLast?_eq (by omega)
  have hcFirst : c ∈ s(B[0]'(by omega), B[1]'(by omega)) := by
    rw [← heFirst, heq]; exact Sym2.mem_mk_right _ _
  have hc0 : c ≠ B[0]'(by omega) := by rw [h0]; exact hbc.symm
  have hc1 : c = B[1]'(by omega) := (Sym2.mem_iff.mp hcFirst).resolve_left hc0
  have hi : (1 : ℕ) = B.length - 1 := hFr.nodup.getElem_inj_iff.mp (hc1.symm.trans hl.symm)
  exact ⟨by rw [pathLength]; omega, heq, hfeq⟩

/-- In the odd antipath case, `e₁ = s(b, b₁)` and `e₂ = s(b, b₂)` cannot close a four-cycle with
two `Y`-complete edges `s(b₁, b₃)` and `s(b₂, b₃)`. -/
private theorem false_of_two_complete_edges_at_third_end
    {V : Type*} {G : SimpleGraph V} (hG : IsBerge G)
    {n : ℕ} {H : SimpleGraph (Fin n)} (hbip : H.IsBipartite) {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {Y : Set V}
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂) (hQodd : Odd (pathLength Q))
    {b b₁ b₂ b₃ : Fin n} (hb : b ∈ branchVertices H)
    (hbb₁ : b ≠ b₁) (hbb₂ : b ≠ b₂) (hbb₃ : b ≠ b₃)
    (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃) (hb₂b₃ : b₂ ≠ b₃)
    {e₁ e₂ g₁ g₂ : Sym2 (Fin n)}
    (he₁inc : e₁ ∈ H.incidenceSet b) (he₁X₁ : e₁ ∈ extraEdges G H K φ Y y₁)
    (he₂inc : e₂ ∈ H.incidenceSet b) (he₂X₂ : e₂ ∈ extraEdges G H K φ Y y₂)
    (he₁eq : e₁ = s(b, b₁)) (he₂eq : e₂ = s(b, b₂))
    (hg₁eq : g₁ = s(b₁, b₃)) (hg₂eq : g₂ = s(b₂, b₃))
    (hg₁X : g₁ ∈ completeEdges G H K φ Y) (hg₂X : g₂ ∈ completeEdges G H K φ Y) : False := by
  have hnd : [b₁, b, b₂, b₃].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hbb₁.symm, hb₁b₂, hb₁b₃⟩, ⟨hbb₂, hbb₃⟩, hb₂b₃⟩
  have he₁eq' : e₁ = s(b₁, b) := by rw [Sym2.eq_swap]; exact he₁eq
  have hg₁eq' : g₁ = s(b₃, b₁) := by rw [Sym2.eq_swap]; exact hg₁eq
  exact no_mixed_four_cycle_of_odd_antipath
    G hG H hbip K φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
    b₁ b b₂ b₃ hnd (H.mem_edgeSet.mp (he₁eq' ▸ he₁inc.1))
    (H.mem_edgeSet.mp (he₂eq ▸ he₂inc.1)) (H.mem_edgeSet.mp (hg₂eq ▸ hg₂X.1))
    (H.mem_edgeSet.mp (hg₁eq' ▸ hg₁X.1)) hb
    (he₁eq' ▸ he₁X₁) (he₂eq ▸ he₂X₂) (hg₂eq ▸ hg₂X) (hg₁eq' ▸ hg₁X)

/-- If `Q` is odd, then the far end `b₃` of the third branch `B₃` is a triad. -/
theorem triad_third_branch_end_of_odd_antipath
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
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (f₁ f₂ f₃ : Sym2 (Fin n))
    (hf : BranchEndEdgeChoice G H K φ Y B₁ B₂ B₃ b₁ b₂ b₃ f₁ f₂ f₃) :
    Triad G H K φ Y b₃ := by
  classical
  obtain ⟨hlist₁, hlist₂, hlist₃, -, -, hb₃v, hbb₁, hbb₂, hbb₃, hb₁b₂, hb₁b₃, hb₂b₃⟩ :=
    branchChoice_far_ends_distinct hJ hsub hmin hQ hQY hy hbc
  obtain ⟨hb, -, he₁inc, he₁X₁, he₂inc, he₂X₂, -, -, -,
    hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, -, hfrom₃⟩ := hbc
  obtain ⟨-, -, ⟨hf₃X, hf₃inc, hpref₃⟩⟩ := hf
  refine ⟨hb₃v, ?_⟩
  intro x hx y hyx
  by_contra hxy
  have hf₃out : f₃ ∉ trackEdges B₃ := hpref₃ <| by
    by_cases hxB : x ∈ trackEdges B₃
    · refine ⟨y, hyx.2, hyx.1, fun hyB => hxy ?_⟩
      exact (trackEdge_at_last hfrom₃ hlist₃ hxB hx.1.2).trans
        (trackEdge_at_last hfrom₃ hlist₃ hyB hyx.1.2).symm
    · exact ⟨x, hx.2, hx.1, hxB⟩
  obtain ⟨f₃', hf₃'X, hf₃'inc, hf₃'ne⟩ :
      ∃ f₃' : Sym2 (Fin n), f₃' ∈ completeEdges G H K φ Y ∧
        f₃' ∈ H.incidenceSet b₃ ∧ f₃' ≠ f₃ := by
    by_cases hxf₃ : x ≠ f₃
    · exact ⟨x, hx.2, hx.1, hxf₃⟩
    · have hxf₃' : x = f₃ := not_ne_iff.mp hxf₃
      exact ⟨y, hyx.2, hyx.1, fun hyf₃ => hxy (hxf₃'.trans hyf₃.symm)⟩
  have hbnf₃ : b ∉ f₃ := by
    intro hbf₃
    have hf₃eq : f₃ = s(b, b₃) := eq_sym2_of_mem_mem hbb₃ hbf₃ hf₃inc.2
    have hbb₃adj : H.Adj b b₃ := H.mem_edgeSet.mp (hf₃eq ▸ hf₃X.1)
    by_cases hshort : pathLength B₃ = 1
    · have hE := trackEdges_of_len_two hfrom₃ (by rw [pathLength] at hshort; omega)
      exact hf₃out (by rw [hE, hf₃eq]; exact Set.mem_singleton _)
    · obtain ⟨-, -, -, hnotadj⟩ := branchEnds_ne_and_not_adj J hJ H hsub.1 B₃ b b₃ hB₃ hfrom₃
        (by rw [pathLength] at hshort ⊢; omega)
      exact hnotadj hbb₃adj
  have he₁e₂meet : MeetEdges e₁ e₂ := fun hd => hd b ⟨he₁inc.2, he₂inc.2⟩
  have hm₃ := complete_edge_meets_extra_pair_of_odd_antipath
    G hG H K φ Y hYmajor y₁ y₂ Q hQ hQY hy hQodd e₁ e₂ f₃ he₁X₁ he₂X₂ he₁e₂meet hf₃X
  have hm₃' := complete_edge_meets_extra_pair_of_odd_antipath
    G hG H K φ Y hYmajor y₁ y₂ Q hQ hQY hy hQodd e₁ e₂ f₃' he₁X₁ he₂X₂ he₁e₂meet hf₃'X
  have no_other_at_b : ∀ (c : Fin n) (e f g : Sym2 (Fin n)),
      e ∈ H.edgeSet → f ∈ H.edgeSet → g ∈ H.incidenceSet b₃ →
      e = s(b, c) → f = s(c, b₃) → b ∈ g → False := fun c e f g heE hfE hgI heq hfeq hbg =>
    no_triangle_of_bipartite hsub.2 (H.mem_edgeSet.mp (heq ▸ heE))
      (H.mem_edgeSet.mp (hfeq ▸ hfE))
      (H.mem_edgeSet.mp (eq_sym2_of_mem_mem hbb₃ hbg hgI.2 ▸ hgI.1))
  rcases hm₃ with hm₃₁ | hm₃₂
  · obtain ⟨-, he₁eq, hf₃eq⟩ := branch_edge_and_far_edge_of_meet hb₃v hbb₃ hbb₁ hb₁b₃
      hB₁ hfrom₁ hlist₁ he₁B₁ he₁inc hf₃X.1 hf₃inc hbnf₃ hm₃₁
    have hbnf₃' : b ∉ f₃' := no_other_at_b b₁ e₁ f₃ f₃' he₁inc.1 hf₃X.1 hf₃'inc he₁eq hf₃eq
    rcases hm₃' with hm₃₁' | hm₃₂'
    · obtain ⟨-, -, hf₃'eq⟩ := branch_edge_and_far_edge_of_meet hb₃v hbb₃ hbb₁ hb₁b₃
        hB₁ hfrom₁ hlist₁ he₁B₁ he₁inc hf₃'X.1 hf₃'inc hbnf₃' hm₃₁'
      exact hf₃'ne (hf₃'eq.trans hf₃eq.symm)
    · obtain ⟨-, he₂eq, hf₃'eq⟩ := branch_edge_and_far_edge_of_meet hb₃v hbb₃ hbb₂ hb₂b₃
        hB₂ hfrom₂ hlist₂ he₂B₂ he₂inc hf₃'X.1 hf₃'inc hbnf₃' hm₃₂'
      exact false_of_two_complete_edges_at_third_end hG hsub.2 hYmajor hmin hQ hQY hy hQodd
        hb hbb₁ hbb₂ hbb₃ hb₁b₂ hb₁b₃ hb₂b₃ he₁inc he₁X₁ he₂inc he₂X₂
        he₁eq he₂eq hf₃eq hf₃'eq hf₃X hf₃'X
  · obtain ⟨-, he₂eq, hf₃eq⟩ := branch_edge_and_far_edge_of_meet hb₃v hbb₃ hbb₂ hb₂b₃
      hB₂ hfrom₂ hlist₂ he₂B₂ he₂inc hf₃X.1 hf₃inc hbnf₃ hm₃₂
    have hbnf₃' : b ∉ f₃' := no_other_at_b b₂ e₂ f₃ f₃' he₂inc.1 hf₃X.1 hf₃'inc he₂eq hf₃eq
    rcases hm₃' with hm₃₁' | hm₃₂'
    · obtain ⟨-, he₁eq, hf₃'eq⟩ := branch_edge_and_far_edge_of_meet hb₃v hbb₃ hbb₁ hb₁b₃
        hB₁ hfrom₁ hlist₁ he₁B₁ he₁inc hf₃'X.1 hf₃'inc hbnf₃' hm₃₁'
      exact false_of_two_complete_edges_at_third_end hG hsub.2 hYmajor hmin hQ hQY hy hQodd
        hb hbb₁ hbb₂ hbb₃ hb₁b₂ hb₁b₃ hb₂b₃ he₁inc he₁X₁ he₂inc he₂X₂
        he₁eq he₂eq hf₃'eq hf₃eq hf₃'X hf₃X
    · obtain ⟨-, -, hf₃'eq⟩ := branch_edge_and_far_edge_of_meet hb₃v hbb₃ hbb₂ hb₂b₃
        hB₂ hfrom₂ hlist₂ he₂B₂ he₂inc hf₃'X.1 hf₃'inc hbnf₃' hm₃₂'
      exact hf₃'ne (hf₃'eq.trans hf₃eq.symm)

end PaperLib.PerfectGraph
