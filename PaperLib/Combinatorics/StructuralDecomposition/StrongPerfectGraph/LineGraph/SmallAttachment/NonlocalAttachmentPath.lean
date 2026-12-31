/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.MinimalSetIsPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SingleVertexCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SplitAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoBranchesOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsOutcome
import Mathlib.Tactic.TypeStar

/-!
# Small attachments to a line graph

Let `L(H)` be an appearance of a 3-connected graph `J` in a Berge graph `G`, and let `F` be a
connected set outside it with nonlocal attachments and no major vertex. Then `F` contains an induced
path whose ends attach to the appearance in one of a few controlled ways.

A minimal connected subset of `F` with nonlocal attachments is a path. If it has two vertices or
more, then its attachments become local when one end is left out. Each of these two local sets lies
at a branch-vertex or in a branch, and the four combinations are the cases of the proof.

## Main results

* `exists_path_of_nonlocal_attachments`: a path in `F` with controlled attachments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.8)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}

/-- Let `P` be a path outside the appearance whose attachments are not local. If the attachments of
`P` without `p₂` and of `P` without `p₁` are local, then `PathAttachmentOutcome` holds for `P` or
for `P` reversed. Each of the two local sets lies at a branch-vertex or in a branch. -/
private theorem pathAttachmentOutcome_of_local_ends [Finite U] [Finite W]
    {φ : H.lineGraph ≃g G.induce K} {P : List V} {p₁ p₂ : V}
    (h : IsNonlocalAttachmentPath J φ P p₁ p₂)
    (hlocal₁ : LocalForLineGraph H (edgePreimage φ (attachments G ({x | x ∈ P} \ {p₂}) K)))
    (hlocal₂ : LocalForLineGraph H (edgePreimage φ (attachments G ({x | x ∈ P} \ {p₁}) K))) :
    PathAttachmentOutcome φ P p₁ p₂ ∨ PathAttachmentOutcome φ P.reverse p₂ p₁ := by
  rcases hlocal₁ with ⟨c₁, hc₁, hX₁⟩ | ⟨q₁, hq₁, hX₁⟩ <;>
    rcases hlocal₂ with ⟨c₂, hc₂, hX₂⟩ | ⟨q₂, hq₂, hX₂⟩ <;>
    have hs := SplitAttachmentPath.of_edges h hX₁ hX₂
  · exact StarStarContext.pathAttachmentOutcome_or_reverse ⟨hs, hc₁, hc₂⟩
  · exact Or.inl (StarBranchContext.pathAttachmentOutcome ⟨hs, hc₁, hq₂⟩)
  · exact Or.inr (StarBranchContext.pathAttachmentOutcome ⟨hs.reverse, hc₂, hq₁⟩)
  · exact hs.pathAttachmentOutcome_of_both_in_branches hq₁ hq₂

/-- Let `G` be Berge, let `J` be 3-connected, and let `L(H)` be an appearance of `J` in `G`. Let `F`
be a connected set outside the appearance whose attachments are not local and which has no major
vertex. Then `NonlocalPathOutcome` holds for `F`. This is statement 5.8 of Chudnovsky, Robertson,
Seymour and Thomas (2006). -/
theorem exists_path_of_nonlocal_attachments [Finite V] [Finite U] [Finite W] (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K) {F : Set V} (hFK : F ⊆ Kᶜ) (hF : ConnectedSet G F)
    (hnotlocal : ¬ LocalForLineGraph H (edgePreimage φ (attachments G F K)))
    (hnomajor : ∀ x ∈ F, ¬ MajorForLineGraph G H K φ x) : NonlocalPathOutcome φ F := by
  obtain ⟨P, p₁, p₂, hP, hPF, hPnotlocal, hlocal₁, hlocal₂⟩ :=
    exists_path_of_minimal_nonlocal hJ hsub φ hF hnotlocal
  have hp₁ := List.mem_of_mem_head? hP.head?_eq
  by_cases hne : p₁ = p₂
  · -- the path has one vertex, since its two ends agree
    subst hne
    obtain rfl := hP.eq_singleton_of_self
    refine ⟨[p₁], p₁, p₁, hP, hPF, pathAttachmentOutcome_singleton hG hJ hsub (hFK (hPF _ hp₁)) ?_
      (hnomajor p₁ (hPF _ hp₁))⟩
    simpa only [List.mem_singleton, Set.ofPred_eq_eq_singleton] using hPnotlocal
  · rcases pathAttachmentOutcome_of_local_ends
      ⟨hG, hJ, hsub, fun x hx => hFK (hPF x hx), hPnotlocal, hP, hne⟩ hlocal₁ hlocal₂ with h | h
    · exact ⟨P, p₁, p₂, hP, hPF, h⟩
    · exact ⟨P.reverse, p₂, p₁, hP.reverse, fun x hx => hPF x (List.mem_reverse.mp hx), h⟩

end PaperLib.PerfectGraph
