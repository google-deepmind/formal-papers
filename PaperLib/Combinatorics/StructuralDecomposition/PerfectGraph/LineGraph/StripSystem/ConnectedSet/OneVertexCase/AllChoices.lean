/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Enlargement.NonlocalPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.AnyVertexType
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.NonlocalPairTransfer
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.OneVertexCase.FirstSubcase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.OneVertexCase.OneChoice
import Mathlib.Tactic.TypeStar

/-!
# Attachments on the rungs at one vertex, for every choice

Suppose the attachments `X` of the minimal set `F` lie in the strips at one vertex `v` of `J`. Take
any symmetric choice of rungs, with attachments `c₁` and `c₂` on two rungs at `v` such that `{c₁,
c₂}` is not local. This file shows that there is a neighbour `u₀` of `v` such that, on every other
rung `R v w` at `v`, the attachments are exactly the vertices in `N v`. The choice of rungs forms a
line graph, the nonlocal pair makes the attachments in it nonlocal, and so the result on paths with
nonlocal attachments applies. Its first outcome would give a nondegenerate appearance of a
`J`-enlargement, which the hypothesis excludes. The file on the first subcase reduces its branch
outcome to the first subcase, and the file on one choice reads off the conclusion.

## Main results

* `exists_attachments_iff_mem_N_on_rungs`: the attachments on the rungs at `v`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and suppose
no `J`-enlargement has a nondegenerate appearance in `G`. Let `F` be a connected set outside the
system such that every connected subset of `F` whose attachments are not local equals `F`. Suppose
also that for every choice of rungs forming a line graph `L(H)`, the neighbours of no vertex of `F`
saturate `L(H)`, and `L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Suppose the attachments
of `F` lie in the union of the strips at `v`. Let `R` be a symmetric choice of rungs, and let `c1`
on `R v e1` and `c2` on `R v e2` be attachments of `F` such that `{c1, c2}` is not local. Then there
is a neighbour `u0` of `v` such that, for every other neighbour `w` of `v`, a vertex of `R v w` is
an attachment of `F` exactly when it lies in `N v`. -/
theorem exists_attachments_iff_mem_N_on_rungs [Finite U] [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (F : Set V) (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) (hFconn : ConnectedSet G F)
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
        (φ : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v} →
        FormsLineGraph G J S N R H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (v : U)
    (hXv : attachments G F (stripSystemVertices J S) ⊆
      ⋃ (a : U) (_ : J.Adj a v), S a v)
    (R : U → U → List V) (hR : ∀ a b : U, J.Adj a b → IsUVRung G J S N a b (R a b))
    (hRsymm : ∀ a b : U, J.Adj a b → R b a = (R a b).reverse)
    (c1 c2 : V) (e1 e2 : U) (he1 : J.Adj v e1) (he2 : J.Adj v e2)
    (hc1X : c1 ∈ attachments G F (stripSystemVertices J S))
    (hc2X : c2 ∈ attachments G F (stripSystemVertices J S))
    (hc1R : c1 ∈ R v e1) (hc2R : c2 ∈ R v e2)
    (hpair : ¬ LocalForStripSystem J S N ({c1, c2} : Set V)) :
    ∃ u0 : U, J.Adj v u0 ∧
      ∀ w : U, J.Adj v w → w ≠ u0 → ∀ z ∈ R v w,
        (z ∈ attachments G F (stripSystemVertices J S) ↔ z ∈ N v) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  obtain ⟨n, H, hForms⟩ :=
    exists_formsLineGraph_of_rungs
      G hG J hJ S N hSN R hR hRsymm
  obtain ⟨phi⟩ := hForms.2.2
  let K : Set V := ⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b}
  have hc1K : c1 ∈ K := by
    simp only [K, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨v, e1, he1, hc1R⟩
  have hc2K : c2 ∈ K := by
    simp only [K, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨v, e2, he2, hc2R⟩
  have hFormsK : FormsLineGraph G J S N R H := hForms
  have hphiK : H.lineGraph ≃g G.induce K := phi
  obtain ⟨e, e', he, he', hphie, hphie', hepair⟩ :=
    exists_nonlocal_preimage_pair
      G J hJ S N hSN H R hFormsK hphiK v e1 v e2 he1 he2 c1 c2 hc1R hc2R hpair
  have heatt : (↑(hphiK ⟨e, he⟩) : V) ∈ attachments G F K := by
    rw [hphie]; exact ⟨hc1K, hc1X.2⟩
  have he'att : (↑(hphiK ⟨e', he'⟩) : V) ∈ attachments G F K := by
    rw [hphie']; exact ⟨hc2K, hc2X.2⟩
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
  · obtain ⟨d1, d2, hnb, hd1, hd2, hattach⟩ := hfirst
    exact absurd
      (exists_enlargement_of_nonlocal_attachment_path
        G hG J hJ n H K hFormsK.2 hphiK Nc
          (fun _ => rfl) Q p1 p2 hQ (fun z hzQ => hFK (hQF z hzQ)) d1 d2 hnb hd1 hd2
          hattach hclaim.2) hnoenl
  · obtain ⟨b1, b2, q, Rline, r1, r2, hb1, hb2, hq, hqfrom, hRline, hRimage,
        hr1, hr2, hcases⟩ := hbranch
    have hcaseA :=
      branch_outcome_forces_first_case
        G J hJ S N hSN H R hFormsK hphiK Nc (fun _ => rfl) F v hXv Q p1 p2 hQ hQF
        b1 b2 q Rline r1 r2 hb1 hb2 hq hqfrom hr1 hr2 hcases
    exact exists_attachments_iff_mem_N_of_first_subcase
      G J hJ S N hSN F hFmin v hXv H R hFormsK hphiK Nc (fun _ => rfl) Q p1 p2 hQ hQF
      b1 b2 q Rline r1 r2 hb1 hb2 hq hqfrom hRimage hr1 hr2 hcaseA

end PaperLib.PerfectGraph
