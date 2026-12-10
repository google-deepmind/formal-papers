/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.DifferentTraversals
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.EveryChoiceBroad
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.OptimalChoices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.UniqueTraversal
import Mathlib.Tactic.TypeStar

/-!
# The steps on traversals, restated for the minimal set

This file restates the four steps on traversals with the hypotheses of the main proof, so that the
file on the final contradiction can apply them directly. The steps say that every broad choice of
rungs has exactly one traversal, that every choice of rungs is broad, that two choices of rungs have
different traversals, and that two such choices lead to a contradiction. Each step is proved in its
own file.

## Main results

* `hasUniqueTraversal_of_broadChoice_of_minimal`: exactly one traversal
* `every_rungChoice_broad`: every choice is broad
* `hasDifferentTraversals_of_minimal`: two different traversals
* `closing_optimal_choices_give_odd_hole`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and suppose
no `J`-enlargement has a nondegenerate appearance in `G`. Let `F` be a nonempty connected set
outside the system such that every connected subset of `F` whose attachments are not local equals
`F`. Suppose also that for every choice of rungs forming a line graph `L(H)`, the neighbours of no
vertex of `F` saturate `L(H)`, and `L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Suppose `F`
is the vertex set of a path from `f₁` to `fn`, where `f₁ ≠ fn`. Then every broad choice of rungs has
exactly one traversal. This restates `hasUniqueTraversal_of_broadChoice`. -/
theorem hasUniqueTraversal_of_broadChoice_of_minimal {V U : Type*} [Finite V] [Finite U]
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
    HasUniqueTraversal G J N F f₁ fn R :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  hasUniqueTraversal_of_broadChoice G hG J hJ S N hSN hnoenl F hFcompl
      hFconn
    hFmin hallNotSat P f₁ fn hP hfne hPF R hBroad

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let `f₁` and `fn` lie in `F`.
Suppose some choice of rungs is broad for the attachments of `F`, and every broad choice has exactly
one traversal. Then every choice of rungs is broad. This restates `broadChoice_of_rungChoice`. -/
theorem every_rungChoice_broad {V U : Type*} [Finite U]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V)
    (F : Set V) (f₁ fn : V) (hf₁ : f₁ ∈ F) (hfn : fn ∈ F)
    (hBroadExists : ∃ R : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R)
    (hbroadUnique : ∀ R : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R →
      HasUniqueTraversal G J N F f₁ fn R) :
    ∀ R : U → U → List V, RungChoice G J S N R →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R := by
  have := Fintype.ofFinite U
  exact broadChoice_of_rungChoice
    G J hJ S N F f₁ fn hf₁ hfn hBroadExists hbroadUnique

/-- Let `(S, N)` be a maximal `J`-strip system, where `J` is 3-connected, and let `F` be a nonempty
set outside it. Suppose two edges of `J` with four distinct ends have strips meeting the attachments
of `F`. Let `F` be the vertex set of a path from `f₁` to `fn`. If every broad choice of rungs has
exactly one traversal and every choice of rungs is broad, then two choices of rungs have different
traversals. This restates `hasDifferentTraversals_of_maximal`. -/
theorem hasDifferentTraversals_of_minimal {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N)
    (F : Set V) (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) (hFne : F.Nonempty)
    (hdisjActive : ∃ u v u' v' : U, J.Adj u v ∧ J.Adj u' v' ∧ [u, v, u', v'].Nodup ∧
      (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty ∧
      (attachments G F (stripSystemVertices J S) ∩ S u' v').Nonempty)
    (P : List V) (f₁ fn : V) (hP : IsPathFrom G P f₁ fn) (hPF : F = {x : V | x ∈ P})
    (hbroadUnique : ∀ R : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R →
      HasUniqueTraversal G J N F f₁ fn R)
    (hallBroad : ∀ R : U → U → List V, RungChoice G J S N R →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R) :
    HasDifferentTraversals G J S N F f₁ fn :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  hasDifferentTraversals_of_maximal hJ hSN hmax hFcompl hFne hdisjActive
    P hP hPF hbroadUnique hallBroad

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. If `J` is
isomorphic to `K₄`, suppose the system is nondegenerate and no appearance of `J` in `G` is
overshadowed. Let `F` be a set outside the system such that every connected subset of `F` whose
attachments are not local equals `F`. Suppose also that for every choice of rungs forming a line
graph `L(H)`, the neighbours of no vertex of `F` saturate `L(H)`, and `L(H)` is nondegenerate if `J`
is isomorphic to `K₄`. Suppose `F` is the vertex set of a path from `f₁` to `fn`, every broad choice
of rungs has exactly one traversal, and every choice of rungs is broad. If two choices of rungs have
different traversals, then we get a contradiction. This restates `false_of_hasDifferentTraversals`.
-/
theorem closing_optimal_choices_give_odd_hole {V U : Type*}
    [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateStripSystem G J S N ∧
      ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
          (phi : H.lineGraph ≃g G.induce K'),
        IsAppearance G J H K' ∧ IsOvershadowedAppearance G H K' phi)
    (F : Set V)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v} →
        FormsLineGraph G J S N R H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (P : List V) (f₁ fn : V) (hP : IsPathFrom G P f₁ fn) (hPF : F = {x : V | x ∈ P})
    (hbroadUnique : ∀ R : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R →
      HasUniqueTraversal G J N F f₁ fn R)
    (hallBroad : ∀ R : U → U → List V, RungChoice G J S N R →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) R)
    (hdiffTrav : HasDifferentTraversals G J S N F f₁ fn) : False :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  false_of_hasDifferentTraversals G hG J hJ S N hSN hK₄ F
    hallNotSat P f₁ fn hP hPF hbroadUnique hallBroad hdiffTrav

end PaperLib.PerfectGraph
