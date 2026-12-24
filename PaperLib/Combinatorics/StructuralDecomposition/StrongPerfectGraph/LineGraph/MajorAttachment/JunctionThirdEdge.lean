/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchExternalEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds

/-!
# The third edge at a degree-three junction

This file shows that, at a junction `v` of degree three other than `b₃`, the third edge at `v` is
`vb₃`. Since this edge meets the first edge of `B₃`, the branch `B₃` is a single edge.

## Main results

* `third_edge_at_degree_three_junction`: the third edge at a junction of degree three

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `v` is not `b₃`, has degree three, and every edge at `v` other than `d₁, d₂` is in `X` and
meets `e₃`, then `vb₃` is that third edge. It lies in `X`, `e₃` is `bb₃`, and `B₃` has length one.
-/
theorem third_edge_at_degree_three_junction
    {m n : ℕ} (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (H : SimpleGraph (Fin n)) (hsub : IsBipartiteSubdivision J H)
    {X : Set (Sym2 (Fin n))} {b b₁ b₃ v : Fin n}
    {B₃ : List (Fin n)} {e₃ d₁ d₂ : Sym2 (Fin n)}
    (hB₃ : IsBranch H B₃) (hfrom₃ : IsTrackFrom H B₃ b b₃)
    (hB₃pos : 1 ≤ pathLength B₃) (he₃B₃ : e₃ ∈ trackEdges B₃)
    (he₃ : e₃ ∈ H.incidenceSet b) (hbb₃ : b ≠ b₃)
    (h01 : H.Adj b b₁) (h1v : H.Adj b₁ v)
    (hvb : v ≠ b) (hvb₃ : v ≠ b₃)
    (hvdeg : (H.neighborSet v).ncard = 3)
    (hd₁d₂ : d₁ ≠ d₂)
    (hother : ∀ g ∈ H.incidenceSet v, g ≠ d₁ → g ≠ d₂ → g ∈ X ∧ MeetEdges g e₃) :
    s(v, b₃) ∈ H.incidenceSet v ∧ s(v, b₃) ≠ d₁ ∧ s(v, b₃) ≠ d₂ ∧
      s(v, b₃) ∈ X ∧ e₃ = s(b, b₃) ∧ pathLength B₃ = 1 := by
  classical
  obtain ⟨g, hg, hg₁, hg₂⟩ : ∃ g ∈ H.incidenceSet v, g ≠ d₁ ∧ g ≠ d₂ := by
    by_contra hn
    have hs : H.incidenceSet v ⊆ ({d₁, d₂} : Set (Sym2 (Fin n))) := by
      intro e he
      by_cases h₁ : e = d₁
      · simp [h₁]
      by_cases h₂ : e = d₂
      · simp [h₂]
      exact False.elim (hn ⟨e, he, h₁, h₂⟩)
    have hle := Set.ncard_le_ncard hs (Set.toFinite _)
    rw [incidenceSet_ncard, hvdeg, Set.ncard_pair hd₁d₂] at hle
    omega
  obtain ⟨hgX, hmeet⟩ := hother g hg hg₁ hg₂
  have hvV : v ∈ branchVertices H := by rw [mem_branchVertices_iff]; omega
  have hgB : g ∉ trackEdges B₃ := fun h =>
    branch_edge_avoids_other_branchVertex hB₃ hfrom₃ h hvV hvb hvb₃ hg.2
  obtain ⟨w, hwg, hwe⟩ := exists_common_end hmeet
  have hwb₃ : w = b₃ := by
    rcases external_edge_meets_branch_only_at_ends hB₃ hfrom₃ he₃B₃ hg.1 hgB hwg hwe with hw | hw
    · have heq : g = s(b, v) := eq_sym2_of_mem_mem hvb.symm (hw ▸ hwg) hg.2
      exact False.elim (no_triangle_of_bipartite hsub.2 h01 h1v
        (H.mem_edgeSet.mp (heq ▸ hg.1)))
    · exact hw
  have hgeq : g = s(v, b₃) := eq_sym2_of_mem_mem hvb₃ hg.2 (hwb₃ ▸ hwg)
  have heq : e₃ = s(b, b₃) := eq_sym2_of_mem_mem hbb₃ he₃.2 (hwb₃ ▸ hwe)
  have hadj : H.Adj b b₃ := H.mem_edgeSet.mp (heq ▸ he₃.1)
  exact ⟨hgeq ▸ hg, hgeq ▸ hg₁, hgeq ▸ hg₂, hgeq ▸ hgX, heq,
    branch_length_one_of_adj J hJ H hsub.1 hB₃ hfrom₃ hB₃pos hadj⟩

end PaperLib.PerfectGraph
