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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.AttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.EvenPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.InteriorAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.OddPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Attachments to a maximal hyperprism

Let `G` be a Berge graph in which `K₄` has no nondegenerate appearance, and take a hyperprism in `G`
with as many vertices as possible. This file shows that either `G` admits a balanced skew partition,
or every connected set outside the hyperprism has local attachments to it. It combines the separate
hyperprism results into one statement.

## Main results

* `balancedSkewPartition_or_local_of_maximal_hyperprism`: a balanced skew partition, or all
  attachments are local

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no nondegenerate appearance of `K₄`, and let `(A, B, C)` be a hyperprism
of `G` with the largest number of vertices. Then `G` admits a balanced skew partition, or every
connected set disjoint from the hyperprism has local attachments to it. -/
theorem balancedSkewPartition_or_local_of_maximal_hyperprism
    {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (hG : IsBerge G)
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
  have hclaim : HyperprismLocalOrSkew G :=
    hyperprismLocalOrSkew_of_bigger (G := G) (by
      intro A' B' C' hG' hK4' hNoBalanced hH' F hF
      have ⟨⟨_, _, hFnl⟩, _⟩ := hF
      by_cases hInterior : ∃ (i : Fin 3) (x : V),
          x ∈ attachments G F (hyperVerts A' B' C') ∧ x ∈ C' i
      · exact
          biggerHyperprism_of_interior_attachment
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
        exists_nonlocal_pair_of_not_local hAB hFnl
      obtain ⟨f, hfne, hfF, hpath, hxAend, hxBend, hFf⟩ :=
        exists_attachment_path_of_minimal
          G A' B' C' F hH' hF i j hij xA xB hxAatt hxAA hxBatt hxBB
      rcases Nat.even_or_odd f.length with heven | hodd
      · exact
          biggerHyperprism_of_even_attachment_path
            G A' B' C' F hG' hH' hF (fun x hx k => hNoC k x hx) i j hij xA xB
              hxAA hxBB
              ⟨f, hfne, hfF, hpath, hxAend, hxBend, hFf, heven⟩
      · exact
          biggerHyperprism_of_odd_attachment_path
            G A' B' C' F hG' hK4' hNoBalanced hH' hF hNoC hij hxAA hxBB
              ⟨f, hfne, hfF, hpath, hxAend, hxBend, hFf, hodd⟩)
  apply hclaim hG hK4 A B C hH
  intro A' B' C' hH'
  exact hmax A' B' C' hH'

end PaperLib.PerfectGraph
