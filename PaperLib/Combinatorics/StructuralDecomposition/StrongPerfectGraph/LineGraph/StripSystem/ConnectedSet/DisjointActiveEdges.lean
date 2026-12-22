/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.NonlocalPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.AnyVertexType
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.CommonEnd.BranchCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.CommonEnd.LocalCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.NonlocalPairTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.RungChoices
import Mathlib.Tactic.TypeStar

/-!
# Two disjoint edges whose strips meet the attachments

This file proves the third fact in the proof of the attachment theorem for strip systems. Let `F` be
the minimal connected set outside the strip system with nonlocal attachments `X`. The file shows
that some two edges of `J` with no common end have strips meeting `X`. Suppose not. Choose rungs
that meet `X` on every edge whose strip meets `X`. By the result on paths with nonlocal attachments,
either the attachments in the line graph formed by these rungs are local, or the first subcase of
its branch outcome holds. In both cases some vertex `d` of `J` is an end of every edge whose strip
meets `X`, as shown in the files on a common end. Then `X` lies in the strips at `d`, which the
second fact excludes.

## Main results

* `exists_disjoint_edges_meeting_attachments`: two disjoint edges with strips meeting the
  attachments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `(S, N)` be a maximal `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and
suppose no `J`-enlargement has a nondegenerate appearance in `G`. Let `F` be a nonempty connected
set outside the system with no major vertex, whose attachments are not local, and suppose every
connected subset of `F` whose attachments are not local equals `F`. Suppose also that for every
choice of rungs forming a line graph `L(H)`, the neighbours of no vertex of `F` saturate `L(H)`, and
`L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Suppose the attachments of `F` do not lie in
the union of the strips at any one vertex of `J`. Then there are edges `uv` and `u'v'` of `J` with
four distinct ends whose strips both meet the attachments of `F`. -/
theorem exists_disjoint_edges_meeting_attachments {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (F : Set V) (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ)
    (hFconn : ConnectedSet G F)
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
        (φ : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v} →
        FormsLineGraph G J S N R H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (hnotAtVertex : ¬ ∃ v : U, attachments G F (stripSystemVertices J S) ⊆
        ⋃ (u : U) (_ : J.Adj u v), S u v) :
    ∃ u v u' v' : U, J.Adj u v ∧ J.Adj u' v' ∧ [u, v, u', v'].Nodup ∧
      (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty ∧
      (attachments G F (stripSystemVertices J S) ∩ S u' v').Nonempty := by
  classical
  by_contra hcon
  let X : Set V := attachments G F (stripSystemVertices J S)
  have hnodisjoint : ∀ a b c d : U, J.Adj a b → J.Adj c d → [a, b, c, d].Nodup →
      ¬ ((X ∩ S a b).Nonempty ∧ (X ∩ S c d).Nonempty) := by
    intro a b c d hab hcd hnd hboth
    exact hcon ⟨a, b, c, d, hab, hcd, hnd, hboth.1, hboth.2⟩
  obtain ⟨R, hR, hRsymm, hmeet⟩ :=
    exists_rung_family_meeting hSN X
  obtain ⟨n, H, hForms⟩ :=
    exists_formsLineGraph_of_rungs
      G hG J hJ S N hSN R hR hRsymm
  obtain ⟨phi⟩ := hForms.2.nonempty_iso
  let K : Set V := ⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b}
  have hFormsK : FormsLineGraph G J S N R H := hForms
  have hphiK : H.lineGraph ≃g G.induce K := phi
  have hKsub : K ⊆ stripSystemVertices J S :=
    rungUnion_subset_stripSystemVertices
      G J S N R hR
  have hFK : F ⊆ Kᶜ := fun z hzF hzK => (hFcompl hzF) (hKsub hzK)
  have hclaim := hallNotSat n H R K hphiK rfl hFormsK
  have hnomajor : ∀ y ∈ F, ¬ MajorForLineGraph G H K hphiK y := by
    intro y hy hmajor
    exact hclaim.1 y hy hmajor.2
  let Nc : Fin n → Set V := fun c =>
    {z : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ H.incidenceSet c ∧ z = (↑(hphiK ⟨e, he⟩) : V)}
  by_cases hlocal : LocalForLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(hphiK ⟨e, he⟩) : V) ∈ attachments G F K}
  · obtain ⟨d, hd⟩ :=
      common_end_of_local_choice
        G J hJ S N hSN F R (by simpa [X] using hmeet) H hFormsK hphiK hlocal
    apply hnotAtVertex
    refine ⟨d, subset_iUnion_of_common_end
      hSN X ?_ d ?_⟩
    · intro z hz
      exact hz.1
    · simpa [X] using hd
  · obtain ⟨P, p1, p2, hP, hPF, hout⟩ :=
      exists_path_of_nonlocal_attachments_of_fintype
        G hG J hJ n H K hFormsK.2.isBipartiteSubdivision hphiK Nc (fun _ => rfl) F hFK hFconn
            hlocal hnomajor
    rcases hout with hfirst | hbranch
    · obtain ⟨c1, c2, hnb, hc1, hc2, hattach⟩ := hfirst
      apply hnoenl
      exact exists_enlargement_of_nonlocal_attachment_path
        G hG J hJ n H K hFormsK.2 hphiK Nc (fun _ => rfl) P p1 p2 hP
          (fun z hzP => hFK (hPF z hzP)) c1 c2 hnb hc1 hc2 hattach hclaim.2
    · obtain ⟨b1, b2, q, Rline, r1, r2, hb1, hb2, hq, hqfrom, hRline, hRimage,
          hr1, hr2, hcases⟩ := hbranch
      obtain ⟨d, hd⟩ :=
        common_end_of_branch_outcome
          G J hJ S N hSN F hFmin (by simpa [X] using hnodisjoint) R
            (by simpa [X] using hmeet) H hFormsK hphiK Nc (fun _ => rfl) P p1 p2 hP hPF
            b1 b2 q Rline r1 r2 hb1 hb2 hq hqfrom hRimage hr1 hr2 hcases
      apply hnotAtVertex
      refine ⟨d, subset_iUnion_of_common_end
        hSN X ?_ d ?_⟩
      · intro z hz
        exact hz.1
      · simpa [X] using hd

end PaperLib.PerfectGraph
