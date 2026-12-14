/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.InteriorExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.OneEndedExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# An attachment in the interior of a strip

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
This file treats a minimal connected set `F` with nonlocal attachments, one of which lies in some
`Cᵢ`. Choosing rungs through that attachment gives an even prism, and the result on attachments to
the interior of an even prism forces `F` to be a path that can be added to one strip. This gives a
bigger hyperprism.

## Main results

* `biggerHyperprism_of_interior_attachment`: the bigger hyperprism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no nondegenerate appearance of `K₄` and no balanced skew partition. If a
minimal connected set with nonlocal attachments has an attachment in some `Cᵢ`, then there is a
bigger hyperprism. -/
theorem biggerHyperprism_of_interior_attachment
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G)
    (hNoBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    (hInterior : ∃ (i : Fin 3) (x : V),
      x ∈ attachments G F (hyperVerts A B C) ∧ x ∈ C i) :
    BiggerHyperprism G A B C := by
  rcases exists_pathExtensionData_of_interior_attachment hG hK4 hNoBalanced hH hF hInterior with
    ⟨σ, p, u, hup, hnd, hout, hcomplete, hcross, hrung⟩ |
    ⟨σ, p, u, hup, hnd, hout, hcomplete, hcross, hrung⟩
  · have hH' := isHyperprism_perm hG hH σ
    have hbig := biggerHyperprism_of_path_extension
      G (fun k => A (σ k)) (fun k => B (σ k)) (fun k => C (σ k)) hH'
      p u hup hout hcomplete hcross hrung
    exact biggerHyperprism_perm hbig
  · have hH' := isHyperprism_perm hG (isHyperprism_swap hH) σ
    have hbig := biggerHyperprism_of_path_extension
      G (fun k => B (σ k)) (fun k => A (σ k)) (fun k => C (σ k)) hH'
      p u hup hout hcomplete hcross hrung
    exact biggerHyperprism_swap (biggerHyperprism_perm hbig)

end PaperLib.PerfectGraph
