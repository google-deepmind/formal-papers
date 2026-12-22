/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.AttachmentOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.LocalAttachmentCases
import Mathlib.Tactic.TypeStar

/-!
# The case analysis for a path with at least two vertices

This file covers the part of the small attachment theorem where `F` is the vertex set of an induced
path with at least two vertices, and the attachments of `F` minus either end are local. Each local
set lies at a branch-vertex or in a branch, and the four combinations are handled by the case
lemmas.

## Main results

* `pathAttachmentOutcome_of_local_ends`: the outcome for a path whose shortened sets are local

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge, let `F` be outside the appearance with attachments that are not local, and let
`F` be the vertex set of an induced path `P` from `p₁` to `p₂` with at least two vertices. If the
attachments of `F \ {p₂}` and of `F \ {p₁}` are local, then `PathAttachmentOutcome` holds for `P` or
for `P` reversed. -/
theorem pathAttachmentOutcome_of_local_ends
    (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (N : Fin n → Set V)
    (hN : ∀ c : Fin n, N c =
      {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ H.incidenceSet c ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (F : Set V) (hFK : F ⊆ Kᶜ)
    (hnotlocal : ¬ LocalForLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G F K})
    (P : List V) (p₁ p₂ : V)
    (hP : IsPathFrom G P p₁ p₂) (hPF : {x : V | x ∈ P} = F)
    (hlocal₁ : LocalForLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₂}) K})
    (hlocal₂ : LocalForLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G (F \ {p₁}) K})
    (hcard : 2 ≤ F.ncard) :
    PathAttachmentOutcome G n H K φ N P p₁ p₂ ∨
      PathAttachmentOutcome G n H K φ N P.reverse p₂ p₁ := by
  have hready : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂ :=
    ⟨hG, hJ, hsub, hN, hFK, hnotlocal, hP, hPF, hcard⟩
  rcases hlocal₁ with ⟨c₁, hc₁, hX₁⟩ | ⟨q₁, hq₁, hX₁⟩
  · rcases hlocal₂ with ⟨c₂, hc₂, hX₂⟩ | ⟨q₂, hq₂, hX₂⟩
    · exact pathAttachmentOutcome_or_reverse_of_branch_vertices hready hc₁ hc₂ hX₁ hX₂
    · exact Or.inl <| pathAttachmentOutcome_of_branch_vertex_branch_attachments
        hready hc₁ hq₂ hX₁ hX₂
  · rcases hlocal₂ with ⟨c₂, hc₂, hX₂⟩ | ⟨q₂, hq₂, hX₂⟩
    · exact pathAttachmentOutcome_of_branch_and_branch_vertex
        (G := G) (m := m) (J := J) (n := n) (H := H) (K := K) (φ := φ) (N := N) (F := F)
        (P := P) (p₁ := p₁) (p₂ := p₂) hready q₁ hq₁ c₂ hc₂ hX₁ hX₂
    · exact Or.inl <| pathAttachmentOutcome_of_both_in_branches
        (G := G) (m := m) (J := J) (n := n) (H := H) (K := K) (φ := φ) (N := N) (F := F)
        (P := P) (p₁ := p₁) (p₂ := p₂) hready q₁ q₂ hq₁ hq₂ hX₁ hX₂

end PaperLib.PerfectGraph
