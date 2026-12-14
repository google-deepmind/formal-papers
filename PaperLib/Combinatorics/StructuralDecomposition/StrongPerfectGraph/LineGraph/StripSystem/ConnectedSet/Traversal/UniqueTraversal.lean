/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.SingleVertex.TraversalExists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Uniqueness
import Mathlib.Tactic.TypeStar

/-!
# A broad choice has exactly one traversal

Let `F` be the minimal set in the proof of the attachment theorem for strip systems, and suppose it
is the vertex set of a path from `f₁` to `fn` with `f₁ ≠ fn`. This file shows that every broad
choice of rungs has exactly one traversal. Existence holds even when `f₁ = fn`, and is proved in the
file on traversals without distinct ends. Uniqueness, which needs `f₁ ≠ fn`, is proved in a separate
file.

## Main results

* `hasUniqueTraversal_of_broadChoice`: a broad choice has exactly one traversal

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*}

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and suppose
no `J`-enlargement has a nondegenerate appearance in `G`. Let `F` be a connected set outside the
system such that every connected subset of `F` whose attachments are not local equals `F`. Suppose
also that for every choice of rungs forming a line graph `L(H)`, the neighbours of no vertex of `F`
saturate `L(H)`, and `L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Suppose `F` is the vertex
set of a path from `f₁` to `fn`, where `f₁ ≠ fn`. Then every broad choice of rungs has exactly one
traversal. -/
theorem hasUniqueTraversal_of_broadChoice [Finite V] [Finite U]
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
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v} →
        FormsLineGraph G J S N R H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (P : List V) (f₁ fn : V) (hP : IsPathFrom G P f₁ fn) (hfne : f₁ ≠ fn)
    (hPF : F = {x : V | x ∈ P}) (R : U → U → List V)
    (hBroad : BroadChoice G J S N
      (attachments G F (stripSystemVertices J S)) R) :
    HasUniqueTraversal G J N F f₁ fn R := by
  obtain ⟨i, j, h⟩ := exists_traversal_of_broadChoice G hG J hJ S N hSN hnoenl F hFcompl hFconn
    hFmin hallNotSat P f₁ fn hP hPF R hBroad
  exact ⟨i, j, h, fun i' j' h' =>
    traversal_unique G hG J hJ S N hSN F f₁ fn hallNotSat hfne R hBroad.1 i j i' j' h h'⟩

end PaperLib.PerfectGraph
