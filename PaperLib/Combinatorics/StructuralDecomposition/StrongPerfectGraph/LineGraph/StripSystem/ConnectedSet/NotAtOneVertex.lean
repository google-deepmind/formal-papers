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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.NonlocalPairTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.OneVertexCase.AttachmentIdentity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.OneVertexCase.FirstSubcase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.PrescribedRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.SymmetricRungChoice
import Mathlib.Tactic.TypeStar

/-!
# The attachments are not all at one vertex of `J`

This file proves the second fact in the proof of the attachment theorem for strip systems. Let `(S,
N)` be a maximal `J`-strip system in a Berge graph, and let `F` be a connected set outside it with
no major vertex, whose set `X` of attachments is not local. Suppose `F` is minimal with this
property. The file shows that for no vertex `v` of `J` does `X` lie in the union of the strips at
`v`. Suppose it does. Since `X` is not local, it has a vertex `x` in some strip `S u v` but not in
`N v`, and a vertex `x'` in another strip `S u' v`, and `{x, x'}` is not local. Choose rungs through
`x` and `x'`. The result on paths with nonlocal attachments applies to the line graph they form. Its
first outcome would give a nondegenerate appearance of a `J`-enlargement, so it is excluded. In its
branch outcome only the first subcase can hold, with the branch of `uv` and its end at `v`. So on
each rung at `v` other than the one to `u`, the attachments are exactly the vertex in `N v`. Since
this holds for every choice of rungs, `X` minus `S u v` equals `N v` minus `S u v`. Then `F` could
be added to the strip `S u v`, against maximality.

## Main results

* `not_attachments_subset_strips_at_vertex`: the attachments are not all at one vertex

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
`L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Then for no vertex `v` of `J` do the
attachments of `F` lie in the union of the strips `S u v` at `v`. -/
theorem not_attachments_subset_strips_at_vertex {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (F : Set V) (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) (hFne : F.Nonempty)
    (hFconn : ConnectedSet G F)
    (hXnotlocal :
      ¬ LocalForStripSystem J S N (attachments G F (stripSystemVertices J S)))
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
        (φ : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v} →
        FormsLineGraph G J S N R H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H)) :
    ¬ ∃ v : U, attachments G F (stripSystemVertices J S) ⊆
        ⋃ (u : U) (_ : J.Adj u v), S u v := by
  classical
  rintro ⟨v, hXv⟩
  obtain ⟨u, u', x, x', huv, hu'v, huu', hxX, hxS, hxNv, hx'X, hx'S, hx'notS,
      hpair⟩ :=
    exists_nonlocal_pair_at_vertex hSN
      (attachments G F (stripSystemVertices J S)) hXnotlocal v hXv
  obtain ⟨Puv, hPuv, hxPuv⟩ := exists_uvRung_of_mem_strip hSN huv hxS
  obtain ⟨Pu'v, hPu'v, hx'Pu'v⟩ := exists_uvRung_of_mem_strip hSN hu'v hx'S
  have hPvu : IsUVRung G J S N v u Puv.reverse :=
    isUVRung_reverse hSN hPuv
  have hPvu' : IsUVRung G J S N v u' Pu'v.reverse :=
    isUVRung_reverse hSN hPu'v
  obtain ⟨R, hR, hRsymm, hRvu, hRvu'⟩ :=
    exists_symmetric_rungs_through_two G J S N hSN
      v u u' huv.symm hu'v.symm huu' Puv.reverse Pu'v.reverse hPvu hPvu'
  have hxR : x ∈ R v u := by
    rw [hRvu, List.mem_reverse]
    exact hxPuv
  have hx'R : x' ∈ R v u' := by
    rw [hRvu', List.mem_reverse]
    exact hx'Pu'v
  obtain ⟨n, H, hForms⟩ :=
    exists_formsLineGraph_of_rungs
      G hG J hJ S N hSN R hR hRsymm
  obtain ⟨phi⟩ := hForms.2.2
  let K : Set V := ⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b}
  have hxK : x ∈ K := by
    simp only [K, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨v, u, huv.symm, hxR⟩
  have hx'K : x' ∈ K := by
    simp only [K, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨v, u', hu'v.symm, hx'R⟩
  have hFormsK : FormsLineGraph G J S N R H := hForms
  have hphiK : H.lineGraph ≃g G.induce K := phi
  obtain ⟨e, e', he, he', hphie, hphie', hepair⟩ :=
    exists_nonlocal_preimage_pair
      G J hJ S N hSN H R hFormsK hphiK v u v u' huv.symm hu'v.symm x x' hxR hx'R hpair
  have heatt : (↑(hphiK ⟨e, he⟩) : V) ∈ attachments G F K := by
    rw [hphie]
    exact ⟨hxK, hxX.2⟩
  have he'att : (↑(hphiK ⟨e', he'⟩) : V) ∈ attachments G F K := by
    rw [hphie']
    exact ⟨hx'K, hx'X.2⟩
  have hnotlocal : ¬ LocalForLineGraph H
      {f : Sym2 (Fin n) | ∃ hf : f ∈ H.edgeSet,
        (↑(hphiK ⟨f, hf⟩) : V) ∈ attachments G F K} :=
    attachmentEdges_not_local_of_pair
      G H K F hphiK e e' he he' heatt he'att hepair
  have hKsub : K ⊆ stripSystemVertices J S :=
    rungUnion_subset_stripSystemVertices
      G J S N R hR
  have hFK : F ⊆ Kᶜ := fun z hzF hzK => (hFcompl hzF) (hKsub hzK)
  have hclaim := hallNotSat n H R K hphiK rfl hFormsK
  have hnomajor : ∀ y ∈ F, ¬ MajorForLineGraph G H K hphiK y := by
    intro y hy hmajor
    exact hclaim.1 y hy hmajor.2
  let Nc : Fin n → Set V := fun c =>
    {z : V | ∃ (f : Sym2 (Fin n)) (hf : f ∈ H.edgeSet),
      f ∈ incidentEdges H c ∧ z = (↑(hphiK ⟨f, hf⟩) : V)}
  obtain ⟨Q, p1, p2, hQ, hQF, hout⟩ :=
    exists_path_of_nonlocal_attachments_of_fintype
      G hG J hJ n H K hFormsK.2.1 hphiK Nc (fun _ => rfl) F hFK hFconn hnotlocal hnomajor
  rcases hout with hfirst | hbranch
  · obtain ⟨c1, c2, hnb, hc1, hc2, hattach⟩ := hfirst
    apply hnoenl
    exact exists_enlargement_of_nonlocal_attachment_path
      G hG J hJ n H K hFormsK.2 hphiK Nc
        (fun _ => rfl) Q p1 p2 hQ (fun z hzQ => hFK (hQF z hzQ)) c1 c2 hnb hc1 hc2
        hattach hclaim.2
  · obtain ⟨b1, b2, q, Rline, r1, r2, hb1, hb2, hq, hqfrom, hRline, hRimage,
        hr1, hr2, hcases⟩ := hbranch
    have hcaseA :=
      branch_outcome_forces_first_case
        G J hJ S N hSN H R hFormsK hphiK Nc (fun _ => rfl) F v hXv Q p1 p2 hQ hQF
        b1 b2 q Rline r1 r2 hb1 hb2 hq hqfrom hr1 hr2 hcases
    have hidentity :=
      attachments_diff_strip_eq_of_first_subcase
        G J hJ S N hSN F v u x huv hxX hxS hxNv
        hXv H R hFormsK hphiK hxR Nc (fun _ => rfl) Q p1 p2 hQ hQF b1 b2 q Rline
        r1 r2 hb1 hb2 hq hqfrom hRimage hr1 hr2 hcaseA
        hG hnoenl hFcompl hFconn hFmin hallNotSat
    exact attachment_identity_contradicts_maximality
      G J S N hSN hmax F hFcompl hFne hFconn hFmin u v huv x hxX hxS hxNv hidentity hJ

end PaperLib.PerfectGraph
