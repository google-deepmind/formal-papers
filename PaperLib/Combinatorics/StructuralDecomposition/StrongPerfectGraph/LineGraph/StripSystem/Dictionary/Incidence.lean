/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungSymmetry
import Mathlib.Tactic.TypeStar

/-!
# Local, saturating and major sets read on the rungs

Let a choice of rungs `R` in a `J`-strip system `(S, N)` form `L(H)` through `φ`, where `J` is
3-connected, and let `K` be the set of vertices of the rungs. The definitions of local, saturating
and major sets for `L(H)` speak about the edges of `H` at a branch-vertex or on a branch. This file
translates them to `G`. Let `ι` be the map from the vertices of `J` onto the branch-vertices of
`H`. Then `φ` sends the edges at `ι u` exactly to the vertices of `N u ∩ K`. Together with the fact
that `φ` sends the edges of a branch onto the vertices of a rung, this gives three facts. A subset
of `K` is local for `L(H)` exactly when it is local for the strip system. A set `X` saturates `L(H)`
exactly when at most one vertex of each `N u ∩ K` lies outside `X`. And a vertex that is major for
the strip system is major for `L(H)`.

## Main results

* `vertexStar_eq_inter`: the images of the edges at a branch-vertex
* `localForLineGraph_iff_localForStripSystem`: local sets
* `saturatesLineGraph_iff_subsingleton`: saturating sets
* `majorForLineGraph_of_majorForStripSystem`: major vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {R : U → U → List V} {H : SimpleGraph W}

/-- Suppose that the vertex `w` of `H` lies on an edge exactly when `φ` sends the edge into `A`.
Then the edges at `w` are sent onto the vertices of `A` in the appearance. -/
theorem vertexStar_eq_inter {K A : Set V} {φ : H.lineGraph ≃g G.induce K} {w : W}
    (hw : ∀ e : H.edgeSet, w ∈ (e : Sym2 W) ↔ (φ e : V) ∈ A) :
    vertexStar φ w = A ∩ K := by
  ext x
  constructor
  · rintro ⟨e, he, hew, rfl⟩
    exact ⟨(hw ⟨e, he⟩).mp hew.2, (φ ⟨e, he⟩).property⟩
  · rintro ⟨hxA, hxK⟩
    obtain ⟨e, he, rfl⟩ := exists_edge φ hxK
    exact ⟨e, he, ⟨he, (hw ⟨e, he⟩).mpr hxA⟩, rfl⟩

/-- Suppose that the vertex `w` of `H` lies on an edge exactly when `φ` sends the edge into `A`.
Then at least two edges at `w` are sent into `X` exactly when at least two vertices of `A` in the
appearance lie in `X`. -/
theorem nontrivial_incidenceSet_iff {K A X : Set V} {φ : H.lineGraph ≃g G.induce K} {w : W}
    (hw : ∀ e : H.edgeSet, w ∈ (e : Sym2 W) ↔ (φ e : V) ∈ A) :
    (H.incidenceSet w ∩ edgePreimage φ X).Nontrivial ↔ (A ∩ K ∩ X).Nontrivial := by
  constructor
  · rintro ⟨e, ⟨hew, he, heX⟩, f, ⟨hfw, hf, hfX⟩, hne⟩
    exact ⟨_, ⟨⟨(hw ⟨e, he⟩).mp hew.2, (φ ⟨e, he⟩).property⟩, heX⟩,
      _, ⟨⟨(hw ⟨f, hf⟩).mp hfw.2, (φ ⟨f, hf⟩).property⟩, hfX⟩,
      fun h => hne (edge_eq_of_apply_eq φ he hf h)⟩
  · rintro ⟨x, ⟨⟨hxA, hxK⟩, hxX⟩, y, ⟨⟨hyA, hyK⟩, hyX⟩, hne⟩
    obtain ⟨e, he, rfl⟩ := exists_edge φ hxK
    obtain ⟨f, hf, rfl⟩ := exists_edge φ hyK
    refine ⟨e, ⟨⟨he, (hw ⟨e, he⟩).mpr hxA⟩, he, hxX⟩, f, ⟨⟨hf, (hw ⟨f, hf⟩).mpr hyA⟩, hf, hyX⟩, ?_⟩
    rintro rfl
    exact hne rfl

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)` through `φ`. A set of vertices of the rungs is local for `L(H)` exactly when it is local for
the strip system. -/
theorem localForLineGraph_iff_localForStripSystem [Finite U] [Finite W]
    (hJ : J.IsVertexConnected 3) (hSN : IsJStripSystem G J S N)
    (hForms : FormsLineGraph G J S N R H) (φ : H.lineGraph ≃g G.induce (rungUnion J R))
    {X : Set V} (hX : X ⊆ rungUnion J R) :
    LocalForLineGraph H (edgePreimage φ X) ↔ LocalForStripSystem J S N X := by
  obtain ⟨ι, B, hB⟩ := exists_branch_dictionary hJ hSN hForms φ
  constructor
  · rintro (⟨w, hw, hsub⟩ | ⟨q, hq, hsub⟩)
    · obtain ⟨u, rfl⟩ := hB.range_eq.superset hw
      exact Or.inl ⟨u, fun x hx => ((vertexStar_eq_inter (hB.mem_iff u)).subset
        (edgePreimage_subset_iff.mp hsub ⟨hx, hX hx⟩)).1⟩
    · obtain ⟨u, v, huv, hqB⟩ := hB.exists_trackEdges_eq q hq
      rw [edgePreimage_subset_iff, hqB, hB.edgeImage_eq huv] at hsub
      exact Or.inr ⟨u, v, huv, fun x hx =>
        (hForms.isUVRung u v huv).mem_strip x (hsub ⟨hx, hX hx⟩)⟩
  · rintro (⟨u, hu⟩ | ⟨u, v, huv, hS⟩)
    · exact Or.inl ⟨ι u, hB.mem_branchVertices u, edgePreimage_subset_iff.mpr fun x hx =>
        (vertexStar_eq_inter (hB.mem_iff u)).superset ⟨hu hx.1, hx.2⟩⟩
    · refine Or.inr ⟨B u v, hB.isBranch huv, edgePreimage_subset_iff.mpr ?_⟩
      rw [hB.edgeImage_eq huv]
      exact fun x hx => (rungChoice_of_formsLineGraph hJ hSN hForms).mem_of_mem_strip hSN hx.2 huv
        (hS hx.1)

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)` through `φ`. Then `X` saturates `L(H)` exactly when, for every vertex `u` of `J`, at most one
vertex of the rungs in `N u` lies outside `X`. -/
theorem saturatesLineGraph_iff_subsingleton [Finite U] [Finite W] (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (hForms : FormsLineGraph G J S N R H)
    (φ : H.lineGraph ≃g G.induce (rungUnion J R)) (X : Set V) :
    SaturatesLineGraph H (edgePreimage φ X) ↔
      ∀ u : U, ((N u ∩ rungUnion J R) \ X).Subsingleton := by
  obtain ⟨ι, hι⟩ := exists_incidence_dictionary hJ hSN hForms φ
  constructor
  · rintro hsat u x ⟨⟨hxN, hxK⟩, hxX⟩ y ⟨⟨hyN, hyK⟩, hyX⟩
    obtain ⟨e, he, rfl⟩ := exists_edge φ hxK
    obtain ⟨f, hf, rfl⟩ := exists_edge φ hyK
    obtain rfl : e = f := hsat (ι u) (hι.mem_branchVertices u)
      ⟨⟨he, (hι.mem_iff u ⟨e, he⟩).mpr hxN⟩, fun ⟨_, h⟩ => hxX h⟩
      ⟨⟨hf, (hι.mem_iff u ⟨f, hf⟩).mpr hyN⟩, fun ⟨_, h⟩ => hyX h⟩
    rfl
  · rintro hsub w hw e ⟨⟨he, hew⟩, heX⟩ f ⟨⟨hf, hfw⟩, hfX⟩
    obtain ⟨u, rfl⟩ := hι.range_eq.superset hw
    exact edge_eq_of_apply_eq φ he hf (hsub u
      ⟨⟨(hι.mem_iff u ⟨e, he⟩).mp hew, (φ ⟨e, he⟩).property⟩, fun h => heX ⟨he, h⟩⟩
      ⟨⟨(hι.mem_iff u ⟨f, hf⟩).mp hfw, (φ ⟨f, hf⟩).property⟩, fun h => hfX ⟨hf, h⟩⟩)

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)` through `φ`. Then every vertex that is major for the strip system is major for `L(H)`. -/
theorem majorForLineGraph_of_majorForStripSystem [Finite U] [Finite W]
    (hJ : J.IsVertexConnected 3) (hSN : IsJStripSystem G J S N)
    (hForms : FormsLineGraph G J S N R H) (φ : H.lineGraph ≃g G.induce (rungUnion J R)) {y : V}
    (hy : MajorForStripSystem G J S N y) : MajorForLineGraph G H (rungUnion J R) φ y :=
  ⟨fun h => hy.1 (rungUnion_subset_stripSystemVertices hForms.isUVRung h),
    (saturatesLineGraph_iff_subsingleton hJ hSN hForms φ _).mpr
      (hSN.saturatesStripSystem_iff_rungChoice.mp (hy.2.mono Set.inter_subset_left) R
        (rungChoice_of_formsLineGraph hJ hSN hForms))⟩

end PaperLib.PerfectGraph
