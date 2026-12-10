/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.EvenCaseProperties
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.AdjacentFarEndsTriads
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.EvenTrackCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.FourthBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.K4BranchLinks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.TrackRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.SecondSubdivisionTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The fourth branch closes a `K₄`

In the last configuration of the even antipath case, this file shows that the branch `B₄` through
the remaining edge at `b₂` ends at `b₃`. It also shows that `B₃` is a single edge, `J` is `K₄`, and
`B₄` is even.

## Main results

* `fourth_branch_closes_k4`: a fourth branch closes the configuration into `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Each complete edge at the far end of `B₄` meets `b₁b₂` or `e₃`. This applies the result on
triple junctions to three tracks with common end `b₂`. The three arms are `B₄` extended through
the complete edge, the edge `b₂b₁`, and the two-edge track through `b` and `e₃`. -/
private theorem complete_at_fourth_meets
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (hadj : H.Adj b₁ b₂) (hXb : s(b₁, b₂) ∈ completeEdges G H K φ Y)
    (hshort : trackLength B₂ = 1)
    (e₄ : Sym2 (Fin n)) (B₄ : List (Fin n)) (b₄ : Fin n)
    (h4 : FourthBranch G H K φ Y y₁ b b₁ b₂ e₄ B₄ b₄)
    (g : Sym2 (Fin n)) (hg : g ∈ incidentEdges H b₄)
    (hgX : g ∈ completeEdges G H K φ Y) : MeetEdges g s(b₁, b₂) ∨ MeetEdges g e₃ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hB₁pos, hB₂pos, hB₃pos, hbV, hb₁V, hb₂V, hb₃V,
    hbb₁, hbb₂, hbb₃, hb₁b₂, hb₁b₃, hb₂b₃⟩ :=
    branchChoice_basic G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
  obtain ⟨-, -, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc,
    he₃e₁, he₃e₂, hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂,
    hB₃, he₃B₃, hfrom₃⟩ := hbc
  obtain ⟨-, -, -, hXX₁, hXX₂, hX₁X₂, hsat₁, hsat₂⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have he₃X := other_incident_is_complete φ Y y₁ y₂ hbV he₁inc he₁X₁ he₂inc he₂X₂
    he₃inc he₃e₁ he₃e₂ hXX₁ hXX₂ hX₁X₂ hsat₁ hsat₂
  have he₂eq : e₂ = s(b, b₂) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₂ hshort] at he₂B₂
    exact he₂B₂
  have h02 : H.Adj b b₂ := H.mem_edgeSet.mp (he₂eq ▸ he₂inc.1)
  obtain ⟨z, hP₃, he₃eq⟩ := edge_track_from_incident he₃inc
  have hb₁not : b₁ ∉ e₃ := branch_edge_avoids_other_branchVertex hB₃ hfrom₃ he₃B₃
    hb₁V hbb₁.symm hb₁b₃
  have hb₂not : b₂ ∉ e₃ := branch_edge_avoids_other_branchVertex hB₃ hfrom₃ he₃B₃
    hb₂V hbb₂.symm hb₂b₃
  by_contra hn
  have hgp : DisjointEdges g s(b₁, b₂) := Classical.byContradiction (fun h => hn (Or.inl h))
  have hge : DisjointEdges g e₃ := Classical.byContradiction (fun h => hn (Or.inr h))
  have hb₂g : b₂ ∉ g := fun h => hgp b₂ ⟨h, by simp⟩
  have hB₄pos := one_le_trackLength_of_mem h4.edge
  have hB₄2 : 2 ≤ B₄.length := by simp only [trackLength] at hB₄pos; omega
  have notMem_B₄ : ∀ w ∈ branchVertices H, w ≠ b₂ → w ≠ b₄ → w ∉ B₄ := fun w hw h2 h4w hm =>
    (mem_ends_of_mem h4.track.head?_eq h4.track.getLast?_eq hm
      (fun hi => h4.branch.2.1 w hi hw)).elim h2 h4w
  have hbB₄ : b ∉ B₄ := notMem_B₄ b hbV hbb₂ h4.ne_b.symm
  have hb₁B₄ : b₁ ∉ B₄ := notMem_B₄ b₁ hb₁V hb₁b₂ h4.ne_b1.symm
  have he₃out : e₃ ∉ trackEdges B₄ := fun he =>
    branch_edge_avoids_other_branchVertex h4.branch h4.track he hbV hbb₂ h4.ne_b.symm he₃inc.2
  have hzB₄ : z ∉ B₄ := fun hz => by
    have hze : z ∈ e₃ := by rw [he₃eq]; simp
    rcases external_edge_inter_branch_only_at_ends h4.branch h4.track hB₄pos
      he₃inc.1 he₃out hz hze with h | h
    · exact hb₂not (h ▸ hze)
    · exact hge b₄ ⟨hg.2, h ▸ hze⟩
  have hb₂z : b₂ ≠ z := fun h => hb₂not (by rw [he₃eq, h]; simp)
  have hb₁z : b₁ ≠ z := fun h => hb₁not (by rw [he₃eq, h]; simp)
  obtain ⟨P, v, hP, hP2, hgP, hPmem, hPfirst⟩ :=
    extend_branch_through_incident_edge h4.branch h4.track hB₄pos hg hb₂g
  have hpair : IsTrackFrom H [b₂, b₁] b₂ b₁ := isTrackFrom_pair hadj.symm
  have hlong : IsTrackFrom H [b₂, b, z] b₂ z := isTrackFrom_cons hP₃ h02.symm
    (by simp [hbb₂.symm, hb₂z])
  have h12 : ∀ w ∈ P, w ∈ [b₂, b₁] → w = b₂ := fun w hw hw' => by
    rcases hPmem w hw with hm | hm
    · rcases List.mem_cons.mp hw' with h | h
      · exact h
      · exact False.elim (hb₁B₄ (List.eq_of_mem_singleton h ▸ hm))
    · exact False.elim (hgp w ⟨hm, by simpa [Sym2.mem_iff, or_comm] using hw'⟩)
  have h13 : ∀ w ∈ P, w ∈ [b₂, b, z] → w = b₂ := fun w hw hw' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with h | h | h
    · exact h
    · exact (hPmem w hw).elim (fun hm => (hbB₄ (h ▸ hm)).elim)
        (fun hm => (hge b ⟨h ▸ hm, he₃inc.2⟩).elim)
    · exact (hPmem w hw).elim (fun hm => (hzB₄ (h ▸ hm)).elim)
        (fun hm => (hge z ⟨h ▸ hm, by rw [he₃eq]; simp⟩).elim)
  have h23 : ∀ w ∈ [b₂, b₁], w ∈ [b₂, b, z] → w = b₂ := fun w hw hw' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hw'
    rcases hw with rfl | rfl
    · rfl
    · rcases hw' with h | h | h
      · exact h
      · exact False.elim (hbb₁ h.symm)
      · exact False.elim (hb₁z h)
  have hpfirst : s(P[0]'(by omega), P[1]'(by omega)) ∉ completeEdges G H K φ Y := by
    have heP := trackEdge_at_head h4.track hB₄2 (hPfirst hP2)
      (by rw [head_getElem hP.head?_eq (by omega)]; simp)
    have he₄ := trackEdge_at_head h4.track hB₄2 h4.edge h4.incident.2
    exact fun hx => h4.extra.2 ((heP.trans he₄.symm) ▸ hx)
  have hlongfirst : s(([b₂, b, z] : List (Fin n))[0], [b₂, b, z][1]) ∉
      completeEdges G H K φ Y := by
    simpa only [List.getElem_cons_zero, List.getElem_cons_succ, Sym2.eq_swap, ← he₂eq] using he₂X₂.2
  have h := h10 b₂ v b₁ z P [b₂, b₁] [b₂, b, z] hP hpair hlong hP2 (by simp) (by simp)
    h12 h13 h23 ⟨g, hgP, hgX⟩ ⟨s(b₁, b₂), ⟨0, by simp, by simp [Sym2.eq_swap]⟩, hXb⟩
    ⟨e₃, ⟨1, by simp, he₃eq⟩, he₃X⟩
  rcases h with h | h | h
  · exact hpfirst h.1
  · exact hpfirst h.1
  · exact hlongfirst h.2

/-- A branch-vertex with at most two `Y`-complete edges and no incident `X₂`-edges has degree
three. -/
private theorem degree_three_of_complete_subset_pair {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
    {Y : Set V} {y₂ : V} {v : Fin n} {e₁ e₂ : Sym2 (Fin n)}
    (hv : v ∈ branchVertices H)
    (hsat₂ : SaturatesLineGraph H (completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₂))
    (hno₂ : ∀ d ∈ incidentEdges H v, d ∉ extraEdges G H K φ Y y₂)
    (hXsub : incidentEdges H v ∩ completeEdges G H K φ Y ⊆ {e₁, e₂}) :
    (H.neighborSet v).ncard = 3 := by
  have hnotXsub : (incidentEdges H v \ completeEdges G H K φ Y).Subsingleton := fun f hf g hg =>
    hsat₂ v hv ⟨hf.1, fun h => h.elim hf.2 (hno₂ f hf.1)⟩
      ⟨hg.1, fun h => h.elim hg.2 (hno₂ g hg.1)⟩
  have hn1 : (incidentEdges H v \ completeEdges G H K φ Y).ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr hnotXsub
  have hn2 : (incidentEdges H v ∩ completeEdges G H K φ Y).ncard ≤ 2 := by
    have h := Set.ncard_le_ncard hXsub (Set.toFinite _)
    have hp : ({e₁, e₂} : Set (Sym2 (Fin n))).ncard ≤ 2 := by
      simpa using Set.ncard_insert_le e₁ ({e₂} : Set (Sym2 (Fin n)))
    omega
  have hsplit : incidentEdges H v = (incidentEdges H v ∩ completeEdges G H K φ Y) ∪
      (incidentEdges H v \ completeEdges G H K φ Y) := by
    ext e; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hn := Set.ncard_union_le (incidentEdges H v ∩ completeEdges G H K φ Y)
    (incidentEdges H v \ completeEdges G H K φ Y)
  rw [← hsplit, incidentEdges_ncard] at hn
  have hdeg3 : 3 ≤ (H.neighborSet v).ncard := mem_branchVertices_iff.mp hv
  omega

/-- If `b₄ ∉ e₃` and `b₄` is adjacent to `b₁`, then every `Y`-complete edge at `b₄` is either
`s(b₄, b₁)` or `s(b₄, b)`. -/
private theorem complete_at_fourth_subset_pair {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {H : SimpleGraph (Fin n)} (hbip : H.IsBipartite) {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {Y : Set V} {b b₁ b₄ : Fin n}
    {B₁ : List (Fin n)} {e₃ : Sym2 (Fin n)}
    (hfrom₁ : IsTrackFrom H B₁ b b₁) (heven : Even (trackLength B₁))
    (he₃inc : e₃ ∈ incidentEdges H b) (h41 : H.Adj b₄ b₁)
    (hneb : b₄ ≠ b) (hneb₁ : b₄ ≠ b₁) (hmiss : b₄ ∉ e₃)
    (hmeet : ∀ g ∈ incidentEdges H b₄, g ∈ completeEdges G H K φ Y →
      b₁ ∈ g ∨ MeetEdges g e₃) :
    incidentEdges H b₄ ∩ completeEdges G H K φ Y ⊆ {s(b₄, b₁), s(b₄, b)} := by
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
  have hc40 : col b₄ ≠ col b := (even_trackLength_iff col hfrom₁).mp heven ▸ col.valid h41
  intro f hf
  rcases hmeet f hf.1 hf.2 with h1 | hm
  · exact Or.inl (eq_sym2_of_mem_mem hneb₁ hf.1.2 h1)
  · right
    obtain ⟨w, hwf, hwe⟩ := exists_common_end hm
    have hwb : w = b := by
      by_contra hw
      have hw4 : w ≠ b₄ := fun h => hmiss (h ▸ hwe)
      have hbw : H.Adj b w :=
        H.mem_edgeSet.mp (eq_sym2_of_mem_mem (Ne.symm hw) he₃inc.2 hwe ▸ he₃inc.1)
      have h4w : H.Adj b₄ w := H.mem_edgeSet.mp (eq_sym2_of_mem_mem hw4.symm hf.1.2 hwf ▸ hf.1.1)
      exact hc40 (bool_eq_of_ne_ne (col w) (col b₄) (col b)
        (col.valid h4w).symm (col.valid hbw).symm)
    exact eq_sym2_of_mem_mem hneb hf.1.2 (hwb ▸ hwf)

/-- The vertex `b₄` is an end of `e₃`, so `b₄ = b₃` and `B₃` has length one. If `b₄` misses `e₃`,
its complete edges force two adjacent degree-three vertices with the same remaining neighbors.
Cyclic 3-connectivity then excludes `b₃`. -/
private theorem fourth_end_incident
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂) (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (hadj : H.Adj b₁ b₂) (hXb : s(b₁, b₂) ∈ completeEdges G H K φ Y)
    (heven : Even (trackLength B₁)) (hshort : trackLength B₂ = 1)
    (e₄ : Sym2 (Fin n)) (B₄ : List (Fin n)) (b₄ : Fin n)
    (h4 : FourthBranch G H K φ Y y₁ b b₁ b₂ e₄ B₄ b₄) : b₄ ∈ e₃ := by
  have := Fintype.ofFinite V
  classical
  have htriad := second_far_end_triad G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy h10
    b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc h9 hadj hXb heven
  have hgMeet := complete_at_fourth_meets G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy h10
    b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc hadj hXb hshort e₄ B₄ b₄ h4
  obtain ⟨-, -, hB₃pos, hbV, hb₁V, hb₂V, hb₃V, hbb₁, hbb₂, hbb₃, hb₁b₂, hb₁b₃, hb₂b₃⟩ :=
    branchChoice_basic G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
  obtain ⟨-, -, -, -, he₂inc, -, he₃inc, -, -, -, -, hfrom₁, -, he₂B₂, hfrom₂,
    hB₃, he₃B₃, hfrom₃⟩ := id hbc
  have he₂eq : e₂ = s(b, b₂) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₂ hshort] at he₂B₂; exact he₂B₂
  have h02 : H.Adj b b₂ := H.mem_edgeSet.mp (he₂eq ▸ he₂inc.1)
  have hno₂ := no_second_extra_edge_away_from_centre G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY
    hy b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc h8 heven he₂eq b₄ h4.vertex h4.ne_b h4.ne_b1 h4.ne_b2
  have hB₄pos := one_le_trackLength_of_mem h4.edge
  have hb₂miss : ∀ g ∈ incidentEdges H b₄, g ∈ completeEdges G H K φ Y → b₂ ∉ g := by
    intro g hg hgX hm
    have hgeq := eq_sym2_of_mem_mem h4.ne_b2.symm hm hg.2
    have hshort₄ := branch_length_one_of_adj J hJ H hsub.1 h4.branch h4.track hB₄pos
      (H.mem_edgeSet.mp (hgeq ▸ hg.1))
    have he := h4.edge
    rw [trackEdges_eq_singleton_of_length_one h4.track hshort₄] at he
    exact h4.extra.2 ((hgeq.trans he.symm) ▸ hgX)
  have hmeet : ∀ g ∈ incidentEdges H b₄, g ∈ completeEdges G H K φ Y →
      b₁ ∈ g ∨ MeetEdges g e₃ := fun g hg hgX => by
    rcases hgMeet g hg hgX with hp | he
    · obtain ⟨w, hwg, hwp⟩ := exists_common_end hp
      rcases Sym2.mem_iff.mp hwp with h | h
      · exact Or.inl (h ▸ hwg)
      · exact False.elim (hb₂miss g hg hgX (h ▸ hwg))
    · exact Or.inr he
  obtain ⟨g₁, hg₁, g₂, hg₂, hgg⟩ :=
    Set.not_subsingleton_iff.mp (fun h => h4.nontriad ⟨h4.vertex, h⟩)
  by_contra hmiss
  obtain ⟨g, hg, -, hb₁g⟩ : ∃ g ∈ incidentEdges H b₄, g ∈ completeEdges G H K φ Y ∧ b₁ ∈ g := by
    rcases hmeet g₁ hg₁.1 hg₁.2 with h1 | h1
    · exact ⟨g₁, hg₁.1, hg₁.2, h1⟩
    rcases hmeet g₂ hg₂.1 hg₂.2 with h2 | h2
    · exact ⟨g₂, hg₂.1, hg₂.2, h2⟩
    exact False.elim (hgg (meeting_edges_at_vertex_subsingleton hsub.2 he₃inc.1 hmiss
      ⟨hg₁.1, h1⟩ ⟨hg₂.1, h2⟩))
  have h41 : H.Adj b₄ b₁ := H.mem_edgeSet.mp (eq_sym2_of_mem_mem h4.ne_b1 hg.2 hb₁g ▸ hg.1)
  have hXsub := complete_at_fourth_subset_pair hsub.2 hfrom₁ heven he₃inc h41
    h4.ne_b h4.ne_b1 hmiss hmeet
  obtain ⟨f, hf, hfeq⟩ : ∃ f ∈ incidentEdges H b₄, f = s(b₄, b) := by
    rcases hXsub hg₁ with h1 | h1
    · rcases hXsub hg₂ with h2 | h2
      · exact False.elim (hgg (h1.trans h2.symm))
      · exact ⟨g₂, hg₂.1, h2⟩
    · exact ⟨g₁, hg₁.1, h1⟩
  have h40 : H.Adj b₄ b := H.mem_edgeSet.mp (hfeq ▸ hf.1)
  obtain ⟨-, -, -, -, -, -, -, hsat₂⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have hdeg₄ := degree_three_of_complete_subset_pair h4.vertex hsat₂ hno₂ hXsub
  have hdeg₂ := (triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₂ htriad).1
  have hnd : [b₂, b₄, b, b₁].Nodup := by
    simp [h4.ne_b, h4.ne_b1, Ne.symm h4.ne_b2, hbb₂.symm, hb₁b₂.symm, hbb₁]
  obtain ⟨-, hbvs⟩ := k4_of_two_triads hJ hsub.1 hnd hb₂V h4.vertex hbV hb₁V hdeg₂ hdeg₄
    ⟨B₄, h4.branch, h4.track, hB₄pos⟩
    (linkedByBranch_of_adj hb₂V hbV h02.symm) (linkedByBranch_of_adj hb₂V hb₁V hadj.symm)
    (linkedByBranch_of_adj h4.vertex hbV h40) (linkedByBranch_of_adj h4.vertex hb₁V h41)
  have hb₃set : b₃ ∈ ({b₂, b₄, b, b₁} : Set (Fin n)) := hbvs ▸ hb₃V
  rcases hb₃set with h | h | h | h
  · exact hb₂b₃ h.symm
  · have hB₃one := branch_length_one_of_adj J hJ H hsub.1 hB₃ hfrom₃ hB₃pos (h.symm ▸ h40.symm)
    rw [trackEdges_eq_singleton_of_length_one hfrom₃ hB₃one] at he₃B₃
    exact hmiss (by rw [Set.mem_singleton_iff.mp he₃B₃, h]; simp)
  · exact hbb₃ h.symm
  · exact hb₁b₃ h.symm

/-- In the last configuration of the even case there is a branch `B₄` from `b₂` through an edge `e₄`
at `b₂` such that `B₄` ends at `b₃`, `B₃` has length one, `J` is `K₄`, and `B₄` is even. -/
theorem fourth_branch_closes_k4
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ x : V, x ∈ Q ↔ x ∈ Y) (hy : y₁ ≠ y₂)
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂) (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (hadj : H.Adj b₁ b₂) (hXb : s(b₁, b₂) ∈ completeEdges G H K φ Y)
    (hB₁even : Even (trackLength B₁)) :
    ∃ (e₄ : Sym2 (Fin n)) (B₄ : List (Fin n)) (b₄ : Fin n),
      e₄ ∈ incidentEdges H b₂ ∧ IsBranch H B₄ ∧ e₄ ∈ trackEdges B₄ ∧
      IsTrackFrom H B₄ b₂ b₄ ∧ b₄ = b₃ ∧ trackLength B₃ = 1 ∧
      Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ Even (trackLength B₄) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hshort, e₄, B₄, b₄, h4⟩ := exists_fourthBranch G m J hJ n H K hsub φ Y hmin
    y₁ y₂ Q hQ hQY hy h10 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc h8 h9 hadj hXb hB₁even
  have hb₄e₃ := fourth_end_incident G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy h10
    b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc h8 h9 hadj hXb hB₁even hshort e₄ B₄ b₄ h4
  obtain ⟨hB₁pos, hB₂pos, hB₃pos, hbV, hb₁V, hb₂V, hb₃V,
    hbb₁, hbb₂, hbb₃, hb₁b₂, hb₁b₃, hb₂b₃⟩ :=
    branchChoice_basic G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
  have hbcCopy := hbc
  obtain ⟨-, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc,
    he₃e₁, he₃e₂, hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂,
    hB₃, he₃B₃, hfrom₃⟩ := hbc
  have hb₄B₃ := endpoints_mem_of_mem_trackEdges he₃B₃ hb₄e₃
  have hb₄ : b₄ = b₃ := by
    rcases mem_ends_of_mem hfrom₃.head?_eq hfrom₃.getLast?_eq hb₄B₃
      (fun hi => hB₃.2.1 b₄ hi h4.vertex) with h | h
    · exact False.elim (h4.ne_b h)
    · exact h
  have he₃eq : e₃ = s(b, b₄) := eq_sym2_of_mem_mem h4.ne_b.symm he₃inc.2 hb₄e₃
  have h03 : H.Adj b b₃ := hb₄ ▸ H.mem_edgeSet.mp (he₃eq ▸ he₃inc.1)
  have hB₃one := branch_length_one_of_adj J hJ H hsub.1 hB₃ hfrom₃ hB₃pos h03
  have he₂eq : e₂ = s(b, b₂) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₂ hshort] at he₂B₂
    exact he₂B₂
  have h02 : H.Adj b b₂ := H.mem_edgeSet.mp (he₂eq ▸ he₂inc.1)
  obtain ⟨-, -, -, -, -, hd12, -, -⟩ := completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin
      y₁ y₂ Q hQ hQY hy
  have he₁e₂ : e₁ ≠ e₂ := fun h => Set.disjoint_left.mp hd12 (h ▸ he₁X₁) he₂X₂
  have hall : ∀ e ∈ incidentEdges H b, e = e₁ ∨ e = e₂ ∨ e = e₃ := by
    intro e he
    by_cases h1 : e = e₁
    · exact Or.inl h1
    by_cases h2 : e = e₂
    · exact Or.inr (Or.inl h2)
    obtain ⟨C, c, hC, heC, hCfrom⟩ := branch_from_incident hJ hsub.1 hbV he
    have he₂B₂again : e₂ ∈ trackEdges B₂ := by
      rw [trackEdges_eq_singleton_of_length_one hfrom₂ hshort, he₂eq]
      rfl
    have hc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e B₁ B₂ C b₁ b₂ c :=
      ⟨hbV, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he, h1, h2,
        hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂again, hfrom₂, hC, heC, hCfrom⟩
    have hb₄e := fourth_end_incident G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy h10
      b e₁ e₂ e B₁ B₂ C b₁ b₂ c hc h8 h9 hadj hXb hB₁even hshort e₄ B₄ b₄ h4
    exact Or.inr (Or.inr ((eq_sym2_of_mem_mem h4.ne_b.symm he.2 hb₄e).trans he₃eq.symm))
  have hinc : incidentEdges H b = {e₁, e₂, e₃} := by
    ext e
    constructor
    · exact hall e
    · rintro (rfl | rfl | rfl) <;> assumption
  have hbdeg : (H.neighborSet b).ncard = 3 := by
    rw [← incidentEdges_ncard]
    exact Set.ncard_eq_three.mpr ⟨e₁, e₂, e₃, he₁e₂, he₃e₁.symm, he₃e₂.symm, hinc⟩
  have htriad := second_far_end_triad G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy h10
    b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbcCopy h9 hadj hXb hB₁even
  have hb₂deg := (triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₂ htriad).1
  have hnd : [b, b₂, b₁, b₃].Nodup := by
    simp [hbb₁, hbb₂, hbb₃, hb₁b₂.symm, hb₁b₃, hb₂b₃]
  have hfrom₄ : IsTrackFrom H B₄ b₂ b₃ := hb₄ ▸ h4.track
  obtain ⟨hJiso, -⟩ := k4_of_two_triads hJ hsub.1 hnd hbV hb₂V hb₁V hb₃V hbdeg hb₂deg
    (linkedByBranch_of_adj hbV hb₂V h02) ⟨B₁, hB₁, hfrom₁, hB₁pos⟩
    (linkedByBranch_of_adj hbV hb₃V h03) (linkedByBranch_of_adj hb₂V hb₁V hadj.symm)
    ⟨B₄, h4.branch, hfrom₄, one_le_trackLength_of_mem h4.edge⟩
  have hB₄even := fourth_branch_even hsub.2 hfrom₁ hB₁even hadj h03 hfrom₄
  exact ⟨e₄, B₄, b₄, h4.incident, h4.branch, h4.edge, h4.track, hb₄, hB₃one, hJiso, hB₄even⟩

end PaperLib.PerfectGraph
