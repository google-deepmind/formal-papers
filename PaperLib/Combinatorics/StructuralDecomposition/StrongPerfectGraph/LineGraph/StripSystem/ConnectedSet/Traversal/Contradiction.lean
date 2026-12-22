/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.SingleVertex.DistinctEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.DifferentTraversals
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.EveryChoiceBroad
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.OptimalChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.UniqueTraversal
import Mathlib.Tactic.TypeStar

/-!
# Traversals lead to a contradiction

This file completes the proof of the attachment theorem for strip systems. At this point `F` is
minimal with nonlocal attachments, the first three facts of the proof hold, and `F` is the vertex
set of a path from `f₁` to `fn`. The file shows that this situation is impossible. It first uses the
file on distinct ends to get `f₁ ≠ fn`, which the ordered form of a traversal needs. Then four steps
follow. Every broad choice of rungs has exactly one traversal. Every choice of rungs is broad. Two
choices of rungs have different traversals. Finally, two optimal choices with different traversals
force `J` to be `K₄` and give an odd hole.

## Main results

* `false_of_minimal_nonlocal_path`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `(S, N)` be a maximal `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and
suppose no `J`-enlargement has a nondegenerate appearance in `G`. If `J` is isomorphic to `K₄`,
suppose the system is nondegenerate and no appearance of `J` in `G` is overshadowed. Let `F` be a
nonempty connected set outside the system with no major vertex, whose attachments are not local, and
suppose every connected subset of `F` whose attachments are not local equals `F`. Suppose also that
for every choice of rungs forming a line graph `L(H)`, the neighbours of no vertex of `F` saturate
`L(H)`, and `L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Suppose the attachments of `F` do
not lie in the strips at one vertex of `J`. Suppose two edges of `J` with four distinct ends have
strips meeting the attachments of `F`. If `F` is the vertex set of a path from `f₁` to `fn`, then we
get a contradiction. -/
theorem false_of_minimal_nonlocal_path {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateStripSystem G J S N ∧
      ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V) (φ : H.lineGraph ≃g G.induce K'),
          IsAppearance G J H K' ∧ IsOvershadowedAppearance G H K' φ)
    (F : Set V) (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) (hFne : F.Nonempty)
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
    (hdisjActive : ∃ u v u' v' : U, J.Adj u v ∧ J.Adj u' v' ∧ [u, v, u', v'].Nodup ∧
      (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty ∧
      (attachments G F (stripSystemVertices J S) ∩ S u' v').Nonempty)
    (P : List V) (f₁ fn : V) (hP : IsPathFrom G P f₁ fn) (hPF : F = {x : V | x ∈ P}) :
    False := by
  classical
    have hBroadExists : ∃ R : U → U → List V,
        BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R :=
      exists_broad_choice hSN
        (attachments G F (stripSystemVertices J S)) hdisjActive
    have hfne : f₁ ≠ fn :=
      path_ends_distinct
        G hG J hJ S N hSN hmax hnoenl hK₄ F hFcompl hFne hFconn hFmin
        hallNotSat hdisjActive P f₁ fn hP hPF
    have hbroadUnique' : ∀ R : U → U → List V,
        BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R →
        HasUniqueTraversal G J N F f₁ fn R := by
      intro R hBroad
      exact hasUniqueTraversal_of_broadChoice
        G hG J hJ S N hSN hnoenl F hFcompl hFconn hFmin hallNotSat
          P f₁ fn hP hfne hPF R hBroad
    have hf₁F : f₁ ∈ F := by
      rw [hPF]
      exact List.mem_of_mem_head? hP.head?_eq
    have hfnF : fn ∈ F := by
      rw [hPF]
      exact List.mem_of_getLast? hP.getLast?_eq
    have hallBroad' : ∀ R : U → U → List V, RungChoice G J S N R →
        BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R :=
      broadChoice_of_rungChoice
        G J hJ S N F f₁ fn hf₁F hfnF hBroadExists hbroadUnique'
    have hdiffTrav' : HasDifferentTraversals G J S N F f₁ fn :=
      hasDifferentTraversals_of_maximal hJ hSN hmax hFcompl hFne hdisjActive P hP hPF hbroadUnique'
          hallBroad'
    exact false_of_hasDifferentTraversals
      G hG J hJ S N hSN hK₄ F hallNotSat
        P f₁ fn hP hPF hbroadUnique' hallBroad' hdiffTrav'

end PaperLib.PerfectGraph
