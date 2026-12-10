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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.DisjointActiveEdges
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.MinimalSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.MinimalSetIsPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.NoSaturatedChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.NotAtOneVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Contradiction
import Mathlib.Tactic.TypeStar

/-!
# The attachment theorem for strip systems

Let `(S, N)` be a maximal `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Suppose
no `J`-enlargement has a nondegenerate appearance in `G`, and if `J` is `K₄`, suppose the system is
nondegenerate and no appearance of `J` is overshadowed. This file states that the attachments of a
connected set `F` outside the system with no major vertex are local. Suppose not, and replace `F` by
a smallest connected subset whose attachments are not local. First, no vertex of `F` saturates a
choice of rungs. Second, the attachments do not all lie in the strips at one vertex of `J`. Third,
two edges of `J` with no common end have strips meeting the attachments, and then `F` is the vertex
set of a path. The steps on traversals then lead to a contradiction.

## Main results

* `localForStripSystem_attachments_of_no_major`: the attachment theorem for strip systems

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a maximal `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and
suppose no `J`-enlargement has a nondegenerate appearance in `G`. If `J` is isomorphic to `K₄`,
suppose the system is nondegenerate and no appearance of `J` in `G` is overshadowed. Let `F` be a
connected set outside the system such that no vertex of `F` is major for the system. Then the
attachments of `F` in the system are local. This is statement 8.5 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem localForStripSystem_attachments_of_no_major [Finite V] {U : Type*} [Finite U] (G :
    SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateStripSystem G J S N ∧
      ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V) (φ : H.lineGraph ≃g G.induce K'),
          IsAppearance G J H K' ∧ IsOvershadowedAppearance G H K' φ)
    (F : Set V) (hF : F ⊆ (stripSystemVertices J S)ᶜ) (hFconn : ConnectedSet G F)
    (hFmajor : ∀ f ∈ F, ¬ MajorForStripSystem G J S N f) :
    LocalForStripSystem J S N (attachments G F (stripSystemVertices J S)) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  by_contra hXnotlocal
  obtain ⟨F₀, hF₀sub, hF₀ne, hF₀conn, hF₀notlocal, hF₀min⟩ :=
    exists_minimal_subset_not_localForStripSystem G J hJ S N F hFconn
      hXnotlocal
  have hF₀compl : F₀ ⊆ (stripSystemVertices J S)ᶜ := hF₀sub.trans hF
  have hF₀major : ∀ f ∈ F₀, ¬ MajorForStripSystem G J S N f :=
    fun f hf => hFmajor f (hF₀sub hf)
  have hallNotSat := fun (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
      (φ : H.lineGraph ≃g G.induce K)
      (hK : K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v})
      (hforms : FormsLineGraph G J S N R H) =>
    no_saturated_choice_of_no_major G hG J hJ S N hSN hnoenl hK₄ F₀
        hF₀compl
      hF₀major n H R K φ hK hforms
  have hnotAtVertex :=
    not_attachments_subset_strips_at_vertex G hG J hJ S N hSN hmax hnoenl F₀
      hF₀compl hF₀ne hF₀conn hF₀notlocal hF₀min hallNotSat
  have hdisjActive :=
    exists_disjoint_edges_meeting_attachments G hG J hJ S N hSN hnoenl F₀
      hF₀compl hF₀conn hF₀min hallNotSat hnotAtVertex
  obtain ⟨P, f₁, fn, hP, hPF⟩ :=
    exists_path_eq_of_minimal_nonlocal G J S N hSN F₀
        hF₀compl
      hF₀conn hF₀min hdisjActive
  -- The steps on traversals give a contradiction.
  exact false_of_minimal_nonlocal_path G hG J hJ S N hSN hmax hnoenl
      hK₄ F₀
    hF₀compl hF₀ne hF₀conn hF₀min hallNotSat hdisjActive P f₁ fn
    hP hPF

end PaperLib.PerfectGraph
