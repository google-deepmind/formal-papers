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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.CrossRungs
import Mathlib.Tactic.TypeStar

/-!
# The attachment theorem for strip systems

Let `(S, N)` be a maximal `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Suppose
no `J`-enlargement has a nondegenerate appearance in `G`, and if `J` is `K₄`, suppose the system is
nondegenerate and no appearance of `J` is overshadowed. This file states that the attachments of a
connected set `F` outside the system with no major vertex are local. If they were not local, then a
smallest connected subset of `F` with nonlocal attachments would be a minimal nonlocal set, and such
a set does not exist.

## Main results

* `localForStripSystem_attachments_of_no_major`: the attachment theorem for strip systems

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `(S, N)` be a maximal `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and
suppose no `J`-enlargement has a nondegenerate appearance in `G`. If `J` is isomorphic to `K₄`,
suppose the system is nondegenerate and no appearance of `J` in `G` is overshadowed. Let `F` be a
connected set outside the system such that no vertex of `F` is major for the system. Then the
attachments of `F` in the system are local. This is statement 8.5 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem localForStripSystem_attachments_of_no_major [Finite V] {U : Type*} [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : J.IsVertexConnected 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N)
    (hnoenl : ¬ HasNondegenerateEnlargement G J)
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateStripSystem G J S N ∧
      ¬ HasOvershadowedAppearance G J)
    (F : Set V) (hF : F ⊆ (stripSystemVertices J S)ᶜ) (hFconn : ConnectedSet G F)
    (hFmajor : ∀ f ∈ F, ¬ MajorForStripSystem G J S N f) :
    LocalForStripSystem J S N (attachments G F (stripSystemVertices J S)) := by
  by_contra hlocal
  obtain ⟨F₀, h⟩ := exists_minimalNonlocalSet hG hJ hSN hmax hnoenl hK₄ hF hFconn hFmajor hlocal
  exact h.false

end PaperLib.PerfectGraph
