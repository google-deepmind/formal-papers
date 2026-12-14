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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.FourEdgeTrackTriad
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.JunctionThirdEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.JunctionTriads
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.K33JunctionShape
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ShortBranchComplementAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.AnyVertexType
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# A junction of degree three

This file finishes one case of the even antipath argument. The edges `d₁` and `d₂` meet at a vertex
`v` of degree three other than `b₃`. Then `J` is `K₃,₃` and the major attachment theorem holds.

## Main results

* `majorAttachmentOutcome_of_degree_three_junction`: the outcome at a junction of degree three

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If the common end `v` of `d₁` and `d₂` is not `b₃` and has degree three, then
`MajorAttachmentOutcome` holds. In this case the third edge at `v` is `vb₃`, `b` is a triad, and `J`
is `K₃,₃`. -/
theorem majorAttachmentOutcome_of_degree_three_junction
    {V : Type*} (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ x : V, x ∈ Q ↔ x ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q))
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂) (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (f₁ f₂ d₁ d₂ : Sym2 (Fin n)) (u v : Fin n)
    (hf₁X : f₁ ∈ completeEdges G H K φ Y) (hf₁b : b₁ ∈ f₁)
    (hf₁e : ¬ MeetEdges f₁ e₃)
    (hf₂X : f₂ ∈ completeEdges G H K φ Y) (hf₂b : b₂ ∈ f₂)
    (hf₂e : ¬ MeetEdges f₂ e₃)
    (hf₁ne : f₁ ≠ s(b₁, b₂)) (hf₂ne : f₂ ≠ s(b₁, b₂))
    (hd₁ : d₁ ∈ incidentEdges H b₁) (hd₁X : d₁ ∈ extraEdges G H K φ Y y₂)
    (hd₂ : d₂ ∈ incidentEdges H b₂) (hd₂X : d₂ ∈ extraEdges G H K φ Y y₁)
    (hf₁eq : f₁ = s(b₁, u)) (hf₂eq : f₂ = s(b₂, u))
    (hd₁eq : d₁ = s(b₁, v)) (hd₂eq : d₂ = s(b₂, v))
    (hu₁ : u ≠ b₁) (hu₂ : u ≠ b₂) (hv₁ : v ≠ b₁) (hv₂ : v ≠ b₂)
    (huv : u ≠ v) (hvb₃ : v ≠ b₃) (hvdeg : (H.neighborSet v).ncard = 3) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  classical
  obtain ⟨hB₁pos, hB₂pos, hB₃pos, -, hb₁V, hb₂V, hb₃V, hbb₁, hbb₂, hbb₃,
      hb₁b₂, hb₁b₃, hb₂b₃⟩ :=
    branchChoice_basic G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
  obtain ⟨htri₁, htri₂, hB₁one, hB₂one⟩ :=
    triads_and_short_branches_of_junction G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc f₁ f₂
      hf₁X hf₁b hf₁e hf₂X hf₂b hf₂e hf₁ne hf₂ne
  obtain ⟨hbV, -, he₁, he₁X, he₂, he₂X, he₃, he₃ne₁, he₃ne₂,
    hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩ := hbc
  obtain ⟨hb₁deg, -, -, -⟩ := triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₁ htri₁
  obtain ⟨hb₂deg, -, -, -⟩ := triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₂ htri₂
  have he₁eq : e₁ = s(b, b₁) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₁ hB₁one] at he₁B₁
    exact Set.mem_singleton_iff.mp he₁B₁
  have he₂eq : e₂ = s(b, b₂) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₂ hB₂one] at he₂B₂
    exact Set.mem_singleton_iff.mp he₂B₂
  obtain ⟨hXE, -, -, hXX₁, hXX₂, hX₁X₂, hsat₁, hsat₂⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have he₃X : e₃ ∈ completeEdges G H K φ Y :=
    other_incident_is_complete φ Y y₁ y₂ hbV he₁ he₁X he₂ he₂X he₃
      he₃ne₁ he₃ne₂ hXX₁ hXX₂ hX₁X₂ hsat₁ hsat₂
  have hf₁dis : DisjointEdges f₁ e₃ := Classical.byContradiction (by simpa [MeetEdges] using hf₁e)
  have hub : u ≠ b := fun hub =>
    Set.disjoint_left.mp hXX₁ hf₁X (by rw [hf₁eq, hub, Sym2.eq_swap, ← he₁eq]; exact he₁X)
  have hvb : v ≠ b := fun hvb =>
    Set.disjoint_left.mp hX₁X₂ he₁X (by rw [he₁eq, ← hvb, Sym2.eq_swap, ← hd₁eq]; exact hd₁X)
  have hbb₁A : H.Adj b b₁ := H.mem_edgeSet.mp (he₁eq ▸ he₁.1)
  have hbb₂A : H.Adj b b₂ := H.mem_edgeSet.mp (he₂eq ▸ he₂.1)
  have hb₁uA : H.Adj b₁ u := H.mem_edgeSet.mp (hf₁eq ▸ hXE hf₁X)
  have hub₂A : H.Adj u b₂ := H.mem_edgeSet.mp (by rw [Sym2.eq_swap, ← hf₂eq]; exact hXE hf₂X)
  have hb₁vA : H.Adj b₁ v := H.mem_edgeSet.mp (hd₁eq ▸ hd₁.1)
  have hvb₂A : H.Adj v b₂ := H.mem_edgeSet.mp (by rw [Sym2.eq_swap, ← hd₂eq]; exact hd₂.1)
  have hbf₁ : b ∉ f₁ := fun hb => hf₁dis b ⟨hb, he₃.2⟩
  have hother := junction_other_edge_complete G n H K hsub.2 φ Y hmin y₁ y₂ Q hQ hQY hy h9
    he₁ he₁X he₂ he₂X he₃ he₃ne₁ he₃ne₂ hd₁ hd₁X hd₂ hd₂X hf₁X
    he₁eq he₂eq hd₁eq hd₂eq hf₁eq hbb₂ hv₁ hv₂ huv hbf₁
  have hd₁d₂ : d₁ ≠ d₂ := fun h => Set.disjoint_left.mp hX₁X₂ (h ▸ hd₂X) hd₁X
  obtain ⟨hg, hgd₁, hgd₂, hgX, he₃eq, hB₃one⟩ :=
    third_edge_at_degree_three_junction J hJ H hsub hB₃ hfrom₃ hB₃pos he₃B₃ he₃ hbb₃
      hbb₁A hb₁vA hvb hvb₃ hvdeg hd₁d₂ hother
  have htri := triad_of_four_edge_track G n H K hsub.2 φ Y hmin y₁ y₂ Q hQ hQY hy h9
    hbV he₁ he₁X he₂ he₂X hd₁ hd₁X hd₂ hd₂X hf₁X he₁eq he₂eq hd₁eq hd₂eq
    hf₁eq hbb₁ hbb₂ hv₁ hv₂ hub huv hg hgd₁ hgd₂
  have hbdeg := (triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b htri).1
  have hbb₃A : H.Adj b b₃ := H.mem_edgeSet.mp (he₃eq ▸ he₃.1)
  have hvb₃A : H.Adj v b₃ := H.mem_edgeSet.mp hg.1
  have hub₃ : u ≠ b₃ := fun h => hf₁dis u ⟨by simp [hf₁eq], by simp [he₃eq, h]⟩
  have hnd : [b, b₁, v, b₂, b₃, u].Nodup := by
    simp [hbb₁, hvb.symm, hbb₂, hbb₃, hub.symm, hv₁.symm, hb₁b₂, hb₁b₃,
      hu₁.symm, hv₂, hvb₃, huv.symm, hb₂b₃, hu₂.symm, hub₃.symm]
  obtain ⟨hJiso, huV, B, hB, hfrom, hodd, hdeg⟩ := k33_and_odd_branch_of_junction J hJ H hsub
    hnd hb₃V hbb₁A hbb₂A hbb₃A hb₁vA hvb₂A.symm hvb₃A.symm hb₁uA hub₂A.symm
    hbdeg hb₁deg hb₂deg hvdeg
  by_cases hone : trackLength B = 1
  · have hdegapp := hdeg hone
    have htwo : B.length = 2 := by simp only [trackLength] at hone; omega
    have h3u : H.Adj b₃ u := by
      have hh := hfrom.adj 0 (by omega)
      rw [track_head hfrom (by omega), track_last hfrom htwo] at hh
      exact hh
    obtain ⟨n', H', K', φ', happ, hover⟩ :=
      exists_overshadowed_k33_appearance_compl G H K Y φ Q y₁ y₂ hQ hQY hy hQeven
        (fun x hx => (hYmajor x hx).1) hnd
        (he₁eq ▸ he₁X) (he₂eq ▸ he₂X) (he₃eq ▸ he₃X)
        (by simpa only [hd₁eq, Sym2.eq_swap] using hd₁X)
        (by simpa only [hd₂eq, Sym2.eq_swap] using hd₂X) hgX
        (by simpa only [hf₁eq, Sym2.eq_swap] using hf₁X)
        (by simpa only [hf₂eq, Sym2.eq_swap] using hf₂X)
        (H.mem_edgeSet.mpr h3u.symm)
    obtain ⟨σ⟩ := hJiso
    have happJ : IsAppearance Gᶜ J H' K' :=
      ⟨⟨isSubdivision_of_iso_base σ.symm happ.isBipartiteSubdivision.1,
        happ.isBipartiteSubdivision.2⟩, happ.nonempty_iso⟩
    exact Or.inr (Or.inl ⟨Or.inl ⟨σ⟩, hdegapp, n', H', K', φ', happJ, hover⟩)
  · have hlong : 3 ≤ trackLength B := by obtain ⟨k, hk⟩ := hodd; omega
    have hy₁Y : y₁ ∈ Y := (hQY y₁).mp (List.mem_of_mem_head? hQ.head?_eq)
    have hover := overshadowed_of_major_branch φ hB hfrom hodd hlong hb₃V huV (hYmajor y₁ hy₁Y)
    exact Or.inl ⟨Or.inl hJiso, n, H, K, φ, ⟨hsub, ⟨φ⟩⟩, hover⟩

end PaperLib.PerfectGraph
