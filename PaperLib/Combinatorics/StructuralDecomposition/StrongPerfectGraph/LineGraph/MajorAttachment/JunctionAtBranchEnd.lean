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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.JunctionTriads
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SixVertexK4
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import Mathlib.Tactic.TypeStar

/-!
# The junction at the end of the third branch

This file treats the case of the even antipath argument where the edges `d₁` and `d₂` meet at `b₃`.
Then `B₃` has two `Y`-complete edges, `J` is `K₄`, and `H` has six vertices.

## Main results

* `majorAttachmentOutcome_of_junction_at_branch_end`: the outcome when the junction is a branch end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If the common end `v` of `d₁` and `d₂` is `b₃`, then `MajorAttachmentOutcome` holds. In this
case `B₃` has length two and `H` is a six-vertex subdivision of `K₄`. -/
theorem majorAttachmentOutcome_of_junction_at_branch_end
    {V : Type*} (G : SimpleGraph V)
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
    (huv : u ≠ v) (hvdeg : (H.neighborSet v).ncard = 2 ∨
      (H.neighborSet v).ncard = 3) (hvb₃ : v = b₃) :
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
  subst v
  obtain ⟨hB₃two, -, hb₃deg⟩ := third_branch_complete_of_junction_at_end H hsub.2
    hB₃ hfrom₃ hB₃pos hb₁V hb₂V hbb₁ hbb₂ hbb₃ hb₁b₃ hb₂b₃
    he₃B₃ he₃.2 he₃X hd₁ hd₁eq hd₂ hd₂eq hbb₂A hd₁d₂ hvdeg hother
  have hlen : B₃.length = 3 := by simp only [trackLength] at hB₃two; omega
  obtain ⟨a, z, c, hlist⟩ := List.length_eq_three.mp hlen
  have ha : a = b := by simpa [hlist] using hfrom₃.head?_eq
  have hc : c = b₃ := by simpa [hlist] using hfrom₃.getLast?_eq
  subst a c
  have hB : IsBranch H [b, z, b₃] := hlist ▸ hB₃
  have hbz : b ≠ z := (List.nodup_cons.mp hB.1.nodup).1 ∘ (fun h => by simp [h])
  have hzb₃ : z ≠ b₃ := by simpa using (List.nodup_cons.mp (List.nodup_cons.mp hB.1.nodup).2).1
  have hzV : z ∉ branchVertices H := hB.2.1 z (by simp [trackInterior])
  have hzb₁ : z ≠ b₁ := fun h => hzV (h ▸ hb₁V)
  have hzb₂ : z ≠ b₂ := fun h => hzV (h ▸ hb₂V)
  have he₃eq : e₃ = s(b, z) := by
    have hh := trackEdge_at_head hfrom₃ (by omega) he₃B₃ he₃.2
    simpa [hlist] using hh
  have huz : u ≠ z := fun h => hf₁dis u ⟨by simp [hf₁eq], by simp [he₃eq, h]⟩
  have hnd : [b, b₁, b₂, b₃, u, z].Nodup := by
    simp [hbb₁, hbb₂, hbb₃, hub.symm, hbz, hb₁b₂, hb₁b₃, hu₁.symm,
      hzb₁.symm, hb₂b₃, hu₂.symm, hzb₂.symm, huv.symm, hzb₃.symm, huz]
  have h0z : H.Adj b z := by simpa using hB.1.adj 0 (by simp)
  have h3z : H.Adj b₃ z := (by simpa using hB.1.adj 1 (by simp) : H.Adj z b₃).symm
  have hg : s(b₃, z) ∈ incidentEdges H b₃ := ⟨h3z, by simp⟩
  have hgd₁ : s(b₃, z) ≠ d₁ := by rw [hd₁eq]; simp [hb₁b₃.symm, hzb₁]
  have hgd₂ : s(b₃, z) ≠ d₂ := by rw [hd₂eq]; simp [hb₂b₃.symm, hzb₂]
  have htri := triad_of_four_edge_track G n H K hsub.2 φ Y hmin y₁ y₂ Q hQ hQY hy h9
    hbV he₁ he₁X he₂ he₂X hd₁ hd₁X hd₂ hd₂X hf₁X he₁eq he₂eq hd₁eq hd₂eq
    hf₁eq hbb₁ hbb₂ hv₁ hv₂ hub huv hg hgd₁ hgd₂
  have hbdeg := (triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b htri).1
  have hout := six_vertex_k4 J hJ H hsub.1 hnd hB
    hbb₁A hbb₂A hb₁vA hvb₂A.symm hb₁uA hub₂A.symm h0z h3z
    hbdeg hb₁deg hb₂deg hb₃deg
  exact Or.inr (Or.inr (Or.inr (Or.inl hout)))

end PaperLib.PerfectGraph
