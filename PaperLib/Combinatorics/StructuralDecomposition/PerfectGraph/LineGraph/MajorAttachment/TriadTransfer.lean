/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.CompleteEdgesAtTriad
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.LongThirdBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.ThirdBranchEndTriad
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.SecondSubdivisionTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Moving triads along branches

This file gives repeated local steps for the case of a long first or second branch. It shows when a
chosen complete edge forces a triad, passes the triad property across a complete edge, and reduces
to the long third branch case by reversing a branch.

## Main results

* `chosen_in_branch_is_triad`: a chosen edge in its branch gives a triad
* `majorAttachmentOutcome_of_chosen_in_long_branch`: the outcome when a chosen edge lies in a long
  branch
* `triad_across_complete_edge`: the triad property moves across a complete edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If an edge chosen outside a branch when possible actually lies in the branch, it is the
only complete edge at that branch end.  Thus the end is a triad. -/
theorem chosen_in_branch_is_triad
    {V : Type*} {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {Y : Set V}
    {B : List (Fin n)} {b c : Fin n} {f : Sym2 (Fin n)}
    (hcV : c ∈ branchVertices H) (hfrom : IsTrackFrom H B b c)
    (hpos : 1 ≤ trackLength B)
    (hf : ChosenOutside G H K φ Y B c f) (hfB : f ∈ trackEdges B) :
    Triad G H K φ Y c := by
  refine ⟨hcV, ?_⟩
  intro g hg k hk
  have all_in : ∀ x : Sym2 (Fin n),
      x ∈ incidentEdges H c → x ∈ completeEdges G H K φ Y → x ∈ trackEdges B := by
    intro x hxinc hxX
    by_contra hxout
    exact hf.2.2 ⟨x, hxX, hxinc, hxout⟩ hfB
  have hgB := all_in g hg.1 hg.2
  have hkB := all_in k hk.1 hk.2
  have hlist : 2 ≤ B.length := by simp only [trackLength] at hpos; omega
  exact (trackEdge_at_last hfrom hlist hgB hg.1.2).trans
    (trackEdge_at_last hfrom hlist hkB hk.1.2).symm

/-- If the complete edge chosen at the end of a long branch lies inside that branch, then
`MajorAttachmentOutcome` holds. The proof reverses the branch at its triad end and applies the long
third branch case. -/
theorem majorAttachmentOutcome_of_chosen_in_long_branch
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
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
    (B : List (Fin n)) (b c : Fin n) (f : Sym2 (Fin n))
    (hB : IsBranch H B) (hfrom : IsTrackFrom H B b c)
    (hlong : 1 < trackLength B)
    (hcV : c ∈ branchVertices H)
    (hf : ChosenOutside G H K φ Y B c f) (hfB : f ∈ trackEdges B) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  have := Fintype.ofFinite V
  classical
  have hpos : 1 ≤ trackLength B := by omega
  have hctri := chosen_in_branch_is_triad hcV hfrom hpos hf hfB
  obtain ⟨-, ⟨x, hx, -⟩, ⟨a₁, ha₁, -⟩, ⟨a₂, ha₂, -⟩⟩ :=
    triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy c hctri
  obtain ⟨-, -, -, hXX₁, hXX₂, hX₁X₂, -, -⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have ha₁a₂ : a₁ ≠ a₂ := by
    intro h
    exact (Set.disjoint_left.mp hX₁X₂ ha₁.2) (h ▸ ha₂.2)
  have ha₁X : a₁ ∉ completeEdges G H K φ Y :=
    Set.disjoint_right.mp hXX₁ ha₁.2
  have ha₂X : a₂ ∉ completeEdges G H K φ Y :=
    Set.disjoint_right.mp hXX₂ ha₂.2
  obtain ⟨C₁, c₁, hC₁, ha₁C₁, hfromC₁⟩ :=
    exists_branch_through_incident_edge J hJ H hsub.1 c hcV a₁ ha₁.1
  obtain ⟨C₂, c₂, hC₂, ha₂C₂, hfromC₂⟩ :=
    exists_branch_through_incident_edge J hJ H hsub.1 c hcV a₂ ha₂.1
  have hfa₁ : f ≠ a₁ := by intro h; exact ha₁X (h ▸ hf.1)
  have hfa₂ : f ≠ a₂ := by intro h; exact ha₂X (h ▸ hf.1)
  have hfrev : f ∈ trackEdges B.reverse := by
    simpa [trackEdges_reverse] using hfB
  have hBrev : IsBranch H B.reverse := isBranch_reverse hB
  have hfromrev : IsTrackFrom H B.reverse c b :=
    isTrackFrom_reverse hfrom
  have hfinc : f ∈ incidentEdges H c := hf.2.1
  have hchoice : BranchChoice G H K φ Y y₁ y₂
      c a₁ a₂ f C₁ C₂ B.reverse c₁ c₂ b :=
    ⟨hcV, ⟨a₁, ha₁.1, a₂, ha₂.1, ha₁a₂, ha₁X, ha₂X⟩,
      ha₁.1, ha₁.2, ha₂.1, ha₂.2, hfinc, hfa₁, hfa₂,
      hC₁, ha₁C₁, hfromC₁, hC₂, ha₂C₂, hfromC₂,
      hBrev, hfrev, hfromrev⟩
  obtain ⟨g₁, g₂, g₃, hg⟩ := exists_branchEndEdgeChoice
    G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      c a₁ a₂ f C₁ C₂ B.reverse c₁ c₂ b hchoice
  apply majorAttachmentOutcome_of_long_third_branch
    G hG m J hJ n H K hsub φ Y hYmajor hmin
      y₁ y₂ Q hQ hQY hy hQodd c a₁ a₂ f C₁ C₂ B.reverse c₁ c₂ b
      hchoice g₁ g₂ g₃ hg
  left
  simpa [trackLength] using hlong

/-- If `v` is a triad and `vc` is a `Y`-complete edge, then `c` is also a triad. This applies the
triad property of the far end with `vc` as the third branch. -/
theorem triad_across_complete_edge
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ z : V, z ∈ Q ↔ z ∈ Y) (hy : y₁ ≠ y₂)
    (hQodd : Odd (pathLength Q))
    (v a c : Fin n) (e f : Sym2 (Fin n)) (A : List (Fin n))
    (hvtri : Triad G H K φ Y v)
    (hcV : c ∈ branchVertices H) (hvc : v ≠ c)
    (heinc : e ∈ incidentEdges H v) (heX₁ : e ∈ extraEdges G H K φ Y y₁)
    (hA : IsBranch H A) (heA : e ∈ trackEdges A) (hAfrom : IsTrackFrom H A v a)
    (hfinc : f ∈ incidentEdges H v) (hfX : f ∈ completeEdges G H K φ Y)
    (hfeq : f = s(v, c)) : Triad G H K φ Y c := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, ⟨a₂, ha₂, -⟩⟩ :=
    triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy v hvtri
  obtain ⟨-, -, -, hXX₁, hXX₂, hX₁X₂, -, -⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have hea₂ : e ≠ a₂ := by
    intro h
    exact (Set.disjoint_left.mp hX₁X₂ heX₁) (h ▸ ha₂.2)
  have heX : e ∉ completeEdges G H K φ Y := Set.disjoint_right.mp hXX₁ heX₁
  have ha₂X : a₂ ∉ completeEdges G H K φ Y := Set.disjoint_right.mp hXX₂ ha₂.2
  have hfa₂ : f ≠ a₂ := by intro h; exact ha₂X (h ▸ hfX)
  have hfe : f ≠ e := by intro h; exact heX (h ▸ hfX)
  obtain ⟨C₂, c₂, hC₂, ha₂C₂, hC₂from⟩ :=
    exists_branch_through_incident_edge J hJ H hsub.1 v hvtri.1 a₂ ha₂.1
  have hfadj : H.Adj v c := by
    apply H.mem_edgeSet.mp
    rw [← hfeq]
    exact hfinc.1
  have hpairfrom : IsTrackFrom H [v, c] v c :=
    isTrackFrom_pair hfadj
  have hpair : IsBranch H [v, c] := by
    apply isBranch_of_ends_branch
      hpairfrom hvc
    · intro w hw
      simp [trackInterior] at hw
    · exact hvtri.1
    · exact hcV
  have hfPair : f ∈ trackEdges [v, c] := by
    refine ⟨0, by simp, ?_⟩
    simpa using hfeq
  have hchoice : BranchChoice G H K φ Y y₁ y₂
      v e a₂ f A C₂ [v, c] a c₂ c :=
    ⟨hvtri.1, ⟨e, heinc, a₂, ha₂.1, hea₂, heX, ha₂X⟩,
      heinc, heX₁, ha₂.1, ha₂.2, hfinc, hfe, hfa₂,
      hA, heA, hAfrom, hC₂, ha₂C₂, hC₂from, hpair, hfPair, hpairfrom⟩
  obtain ⟨g₁, g₂, g₃, hg⟩ := exists_branchEndEdgeChoice
    G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      v e a₂ f A C₂ [v, c] a c₂ c hchoice
  exact triad_third_branch_end_of_odd_antipath
    G hG m J hJ n H K hsub φ Y hYmajor hmin
      y₁ y₂ Q hQ hQY hy hQodd v e a₂ f A C₂ [v, c] a c₂ c
      hchoice g₁ g₂ g₃ hg

end PaperLib.PerfectGraph
