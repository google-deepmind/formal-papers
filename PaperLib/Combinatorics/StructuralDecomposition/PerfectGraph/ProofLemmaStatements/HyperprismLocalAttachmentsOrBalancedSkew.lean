/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Prisms
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HyperprismClaim2Setup
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HyperprismTwoAttachments
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HyperprismLocalMinimalBadPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HyperprismLocalEnlargementGaps

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmaStatements.HyperprismLocalAttachmentsOrBalancedSkew

open PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Prisms.SPGT
open PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.ProofLemmas.HyperprismBasics
open PaperLib.PerfectGraph.ProofLemmas.HyperprismClaim2Setup

theorem hyperprismLocalAttachmentsOrBalancedSkew
    {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (hG : Berge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (A B C : Fin 3 → Set V)
    (hH : IsHyperprism G A B C)
    (hmax : ∀ A' B' C' : Fin 3 → Set V, IsHyperprism G A' B' C' →
      ((A' 0 ∪ B' 0 ∪ C' 0) ∪ (A' 1 ∪ B' 1 ∪ C' 1) ∪
        (A' 2 ∪ B' 2 ∪ C' 2)).ncard ≤
      ((A 0 ∪ B 0 ∪ C 0) ∪ (A 1 ∪ B 1 ∪ C 1) ∪
        (A 2 ∪ B 2 ∪ C 2)).ncard) :
    AdmitsBalancedSkewPartition G ∨
      ∀ F : Set V, ConnectedSet G F →
        F ⊆ ((A 0 ∪ B 0 ∪ C 0) ∪ (A 1 ∪ B 1 ∪ C 1) ∪
          (A 2 ∪ B 2 ∪ C 2))ᶜ →
        LocalForHyperprism A B C
          (attachments G F
            ((A 0 ∪ B 0 ∪ C 0) ∪ (A 1 ∪ B 1 ∪ C 1) ∪
              (A 2 ∪ B 2 ∪ C 2))) := by
  classical
  have := Fintype.ofFinite V
  have hclaim : PaperLib.PerfectGraph.ProofLemmas.Thm106Assembly.Claim2 G :=
    claim2_of_bigger (G := G) (by
      intro A' B' C' hG' hK4' hNoBalanced hH' F hF
      by_cases hInterior : ∃ (i : Fin 3) (x : V),
          x ∈ attachments G F (hyperVerts A' B' C') ∧ x ∈ C' i
      · exact
          ProofLemmas.HyperprismLocalEnlargementGaps.interiorAttachmentYieldsBigger
            G A' B' C' F hG' hK4' hNoBalanced hH' hF hInterior
      have hNoC : ∀ (k : Fin 3) (x : V),
          x ∈ attachments G F (hyperVerts A' B' C') → x ∉ C' k := by
        intro k x hx hxC
        exact hInterior ⟨k, x, hx, hxC⟩
      have hAB : ∀ x ∈ attachments G F (hyperVerts A' B' C'),
          (∃ k : Fin 3, x ∈ A' k) ∨ (∃ k : Fin 3, x ∈ B' k) := by
        intro x hx
        obtain ⟨k, hk⟩ := mem_hyperVerts_iff.mp hx.1
        rcases hk with (hxA | hxB) | hxC
        · exact Or.inl ⟨k, hxA⟩
        · exact Or.inr ⟨k, hxB⟩
        · exact absurd hxC (hNoC k x hx)
      obtain ⟨i, j, xA, xB, hij, hxAatt, hxBatt, hxAA, hxBB⟩ :=
        PaperLib.PerfectGraph.ProofLemmas.HyperprismTwoAttachments.exists_nonlocal_pair hAB hF.1.2.2
      obtain ⟨f, hfne, hfF, hpath, hxAend, hxBend, hFf⟩ :=
        PaperLib.PerfectGraph.ProofLemmas.HyperprismLocalMinimalBadPath.minimalBadAttachmentPath
          G A' B' C' F hH' hF i j hij xA xB hxAatt hxAA hxBatt hxBB
      rcases Nat.even_or_odd f.length with heven | hodd
      · exact
          ProofLemmas.HyperprismLocalEnlargementGaps.evenAttachmentPathYieldsBigger
            G A' B' C' F hG' hH' hF (fun x hx k => hNoC k x hx) i j hij xA xB
              hxAatt hxAA hxBatt hxBB
              ⟨f, hfne, hfF, hpath, hxAend, hxBend, hFf, heven⟩
      · exact
          ProofLemmas.HyperprismLocalEnlargementGaps.oddAttachmentPathYieldsBigger
            G A' B' C' F hG' hK4' hNoBalanced hH' hF hNoC hij hxAatt hxAA hxBatt hxBB
              ⟨f, hfne, hfF, hpath, hxAend, hxBend, hFf, hodd⟩)
  apply hclaim hG hK4 A B C hH
  intro A' B' C' hH'
  exact hmax A' B' C' hH'

end PaperLib.PerfectGraph.ProofLemmaStatements.HyperprismLocalAttachmentsOrBalancedSkew
