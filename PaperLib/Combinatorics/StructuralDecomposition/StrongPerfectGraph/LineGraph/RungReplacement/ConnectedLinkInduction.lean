/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.AppearanceTransport
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.EndCliquesNearlyComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.LinkAttachmentsNotLocal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.LinkOutsideAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.LinkRungReplacement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.NondegenerateOfOddBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.SidesAnticomplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import Mathlib.Tactic.TypeStar

/-!
# The induction on the size of a link

This file states the link step of the overshadowed appearance theorem with a size bound and with the
appearance, branch and sets quantified inside. This is the form that allows induction on the size of
the link, even when the appearance changes.

## Main results

* `enlargement_or_balancedSkewPartition_of_link_size_le`: the link step for all links of bounded
  size

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- For every appearance with a distinguished odd branch, every maximal anticonnected set `Y` of
dominant vertices, and every link `F` with at most `n` vertices that avoids `X₀ ∪ X₁ ∪ Y` and has
neighbours in `S` and `T`, some `J`-enlargement has a nondegenerate appearance in `G` or `G` admits
a balanced skew partition. -/
theorem enlargement_or_balancedSkewPartition_of_link_size_le {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3) (n : ℕ) :
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (K : Set V) (φ : H.lineGraph ≃g G.induce K),
      IsAppearance G J H K →
    ∀ (B : List (Fin m)) (c₁ c₂ : Fin m), IsBranch H B → IsTrackFrom H B c₁ c₂ →
      Odd (trackLength B) → 3 ≤ trackLength B →
    ∀ (Y : Set V), Y.Nonempty → AnticonnectedSet G Y →
      (∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) →
      (∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
        (∀ y ∈ Y', IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) → Y' = Y) →
    ∀ (X X₀ X₁ Rset S T F : Set V),
      X = {x : V | VertexComplete G x Y} →
      Rset = {x : V | ∃ (e : Sym2 (Fin m)) (he : e ∈ H.edgeSet),
        e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)} →
      X₀ = X \ K →
      X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂) →
      S = Rset \ X₁ →
      T = (K \ Rset) \ X₁ →
      F.ncard ≤ n → ConnectedSet G F → (∀ x ∈ F, x ∉ X₀ ∪ X₁ ∪ Y) →
      (∃ s ∈ S, ∃ f ∈ F, G.Adj s f) → (∃ t ∈ T, ∃ f ∈ F, G.Adj t f) →
      ((∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
          ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
            IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H') ∨
        AdmitsBalancedSkewPartition G) := by
  classical
  induction n with
  | zero =>
      intro m H K φ happ B c₁ c₂ hbranch hfrom hodd hlen Y hYne hYanti hYdom hYmax
        X X₀ X₁ Rset S T F hX hRset hX₀ hX₁ hS hT hFcard hFconn hFdisj hSF hTF
      have hFzero : F.ncard = 0 := by omega
      have hFempty : F = ∅ := (Set.ncard_eq_zero).mp hFzero
      obtain ⟨s, hsS, f, hfF, hsf⟩ := hSF
      exact (show False by simp [hFempty] at hfF).elim
  | succ n ih =>
      intro m H K φ happ B c₁ c₂ hbranch hfrom hodd hlen Y hYne hYanti hYdom hYmax
        X X₀ X₁ Rset S T F hX hRset hX₀ hX₁ hS hT hFcard hFconn hFdisj hSF hTF
      by_cases hFsmall : F.ncard ≤ n
      · exact ih m H K φ happ B c₁ c₂ hbranch hfrom hodd hlen Y hYne hYanti hYdom
          hYmax X X₀ X₁ Rset S T F hX hRset hX₀ hX₁ hS hT hFsmall hFconn hFdisj hSF hTF
      by_cases hproper : ∃ F' : Set V,
          F' ⊆ F ∧ F' ≠ F ∧ ConnectedSet G F' ∧
          (∀ x ∈ F', x ∉ X₀ ∪ X₁ ∪ Y) ∧
          (∃ s ∈ S, ∃ f ∈ F', G.Adj s f) ∧
          (∃ t ∈ T, ∃ f ∈ F', G.Adj t f)
      · obtain ⟨F', hF'sub, hF'ne, hF'conn, hF'disj, hSF', hTF'⟩ := hproper
        have hlt : F'.ncard < F.ncard :=
          Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hF'sub, hF'ne⟩)
        have hF'card : F'.ncard ≤ n := by omega
        exact ih m H K φ happ B c₁ c₂ hbranch hfrom hodd hlen Y hYne hYanti hYdom
          hYmax X X₀ X₁ Rset S T F' hX hRset hX₀ hX₁ hS hT hF'card hF'conn
          hF'disj hSF' hTF'
      · have hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ConnectedSet G F' →
            (∀ x ∈ F', x ∉ X₀ ∪ X₁ ∪ Y) → (∃ s ∈ S, ∃ f ∈ F', G.Adj s f) →
            (∃ t ∈ T, ∃ f ∈ F', G.Adj t f) → False := by
          intro F' hsub hne hconn hdisj hSF' hTF'
          exact hproper ⟨F', hsub, hne, hconn, hdisj, hSF', hTF'⟩
        have hsmall₀ := endCliques_not_complete_subsingleton
          G hG J hJ H K φ happ B c₁ c₂ hbranch hfrom hodd hlen Y hYanti hYdom
        have hsmall : (vertexStar G H K φ c₁ \ X).Subsingleton ∧
            (vertexStar G H K φ c₂ \ X).Subsingleton := by
          simpa [hX] using hsmall₀
        have hSTanti : G.IsAntiCompleteBetween S T :=
          rung_side_anticomplete_other_side
            G H K φ B c₁ c₂ hbranch hfrom X X₁ Rset S T hRset hX₁ hS hT hsmall
        have hFK : ∀ x ∈ F, x ∉ K :=
          minimal_link_disjoint_lineGraph
            G K Y X₀ X₁ Rset S T
              hS hT F hFconn hFdisj hSF hTF hSTanti hmin
        have hnotlocal :=
          link_attachments_not_local
            G J hJ H K φ happ B c₁ c₂ hbranch hfrom hlen X X₁ Rset S T
              hRset hX₁ hS hT hsmall F hSF hTF
        have hends :=
            branchEnds_mem_branchVertices
          J hJ H happ.isBipartiteSubdivision.1 B c₁ c₂ hbranch hfrom (by omega)
        have hnomajor : ∀ x ∈ F, ¬ MajorForLineGraph G H K φ x :=
          not_major_of_maximal_dominant_anticonnected K φ hends.1 hends.2
            Y hYanti hYdom hYmax X X₀ X₁ hX hX₀ F hFdisj
        obtain ⟨P, p₁, p₂, hP, hPF, hcase⟩ :=
          exists_path_of_nonlocal_attachments_of_finite
            G hG J hJ H K happ.isBipartiteSubdivision φ (vertexStar G H K φ) (fun _ => rfl) F
              (fun x hx => hFK x hx) hFconn hnotlocal hnomajor
        rcases hcase with hcase₁ | hcase₂
        · obtain ⟨d₁, d₂, hnb, hd₁, hd₂, hno⟩ := hcase₁
          left
          exact exists_enlargement_of_nonlocal_attachment_path_of_finite
            G hG J hJ H K happ φ (vertexStar G H K φ) (fun _ => rfl) P p₁ p₂ hP
              (fun x hx => hFK x (hPF x hx)) d₁ d₂ hnb hd₁ hd₂ hno
              (nondegenerate_of_long_odd_branch
                G J hJ H K happ B c₁ c₂ hbranch hfrom hodd hlen)
        · obtain ⟨b₁, b₂, q, R, r₁, r₂, hb₁, hb₂, hq, hqf, hR, hRs, hr₁, hr₂,
              hcases⟩ := hcase₂
          exact enlargement_or_balancedSkewPartition_of_link_rung_replacement
            G hG J hJ n ih m H K φ happ B c₁ c₂ hbranch hfrom hodd hlen Y hYne hYanti
              hYdom hYmax X X₀ X₁ Rset S T hX hRset hX₀ hX₁ hS hT F hFcard hFconn
              hFdisj hFK hSF hTF hmin P p₁ p₂ hP hPF b₁ b₂ q R r₁ r₂ hb₁ hb₂ hq hqf
              hR hRs hr₁ hr₂ hcases

end PaperLib.PerfectGraph
