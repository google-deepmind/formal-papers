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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.DegenerateCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.EndSetChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.CrossAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33
import Mathlib.Tactic.TypeStar

/-!
# No major vertices for a strip system

Let `(S, N)` be a `J`-strip system in a Berge graph with no balanced skew partition, where `J` is
3-connected. Suppose that connected sets without major vertices outside the strip system have local
attachments, and that the vertices complete to an anticonnected set of major vertices saturate the
strip system. Suppose also that some choice of rungs forms a line graph `L(H₀)`, and that `J` is
`K₃,₃` if this appearance is degenerate. This file shows that there are no major vertices.

If there are any, let `Y'` be an anticomponent of the set of major vertices. The set `Y'` and some
vertices complete to `Y'` form a set whose removal does not disconnect the graph. Otherwise the
graph would have a balanced skew partition, or `J` would be `K₄` with a degenerate appearance. So
some path outside this set joins two strips, and its ends do not form a local pair. The interior of
the path has no major vertices, so its attachments are local, which is a contradiction.

## Main results

* `not_majorForStripSystem`: no major vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {b₁ b₂ e₁ e₂ : U}

/-- The vertices of `N b₁` outside the strip of `b₁e₁`, together with the vertices of `N b₂` outside
the strip of `b₂e₂`. -/
private def endPart (S : U → U → Set V) (N : U → Set V) (b₁ e₁ b₂ e₂ : U) : Set V :=
  (N b₁ \ S b₁ e₁) ∪ (N b₂ \ S b₂ e₂)

/-- Suppose `X` contains all strips as soon as it contains the strip of `b₁b₂`, and then `e₁ = b₂`
and `e₂ = b₁`. If the end part lies inside `X`, then the strip of `b₁b₂` has a vertex outside the
end part. -/
private theorem exists_mem_strip_notMem_endPart (hS : IsJStripSystem G J S N) {X : Set V}
    (hb : J.Adj b₁ b₂) (hselected : S b₁ b₂ ⊆ X → stripSystemVertices J S ⊆ X)
    (he₁ : (∀ w, J.Adj b₁ w → stripSystemNuv S N b₁ w ⊆ X) → e₁ = b₂)
    (he₂ : (∀ w, J.Adj b₂ w → stripSystemNuv S N b₂ w ⊆ X) → e₂ = b₁)
    (hE : endPart S N b₁ e₁ b₂ e₂ ⊆ X) :
    ∃ x ∈ S b₁ b₂, x ∉ endPart S N b₁ e₁ b₂ e₂ := by
  by_cases h : S b₁ b₂ ⊆ X
  · have hall : ∀ u w, J.Adj u w → stripSystemNuv S N u w ⊆ X := fun u w huw z hz =>
      hselected h (strip_subset_vertices huw hz.2)
    obtain ⟨z, hz⟩ := hS.strip_nonempty hb
    rw [he₁ (hall b₁), he₂ (hall b₂)]
    exact ⟨z, hz, fun h => h.elim (fun h => h.2 hz) fun h => h.2 (hS.symm _ _ hb ▸ hz)⟩
  · obtain ⟨z, hz, hzX⟩ := Set.not_subset.mp h
    exact ⟨z, hz, fun h => hzX (hE h)⟩

/-- Let `Y'` be an anticomponent of `B`, where `B` is not anticonnected, and suppose the vertices
complete to `Y'` saturate the strip system. If all vertices of the strip system in `B` lie in
`N b₁ ∪ N b₂`, then the vertices outside `B` form a connected set. Otherwise `(Bᶜ, B)` is a skew
partition. It is not loose, so `B` contains all vertices complete to `Y'`, and `J` would have both
four and six vertices. -/
private theorem connectedSet_compl_of_saturates [Finite V] [Finite U] (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hS : IsJStripSystem G J S N)
    (hnoSkew : ¬ AdmitsBalancedSkewPartition G) {W : Type*} [Finite W] {H₀ : SimpleGraph W}
    (hdeg : DegenerateAppearance J H₀ → Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)))
    {R : U → U → List V} (hR : FormsLineGraph G J S N R H₀) {B Y' : Set V}
    (hY' : IsAnticomponent G B Y') (hB : ¬ AnticonnectedSet G B) (hb : b₁ ≠ b₂)
    (hsat : SaturatesStripSystem J S N {x | VertexComplete G x Y'})
    (hBN : B ∩ stripSystemVertices J S ⊆ N b₁ ∪ N b₂) : ConnectedSet G Bᶜ := by
  by_contra hBc
  have hcover : ∀ z, VertexComplete G z Y' → z ∈ B := fun z hz => by_contra fun hzB =>
    hnoSkew (balancedSkewPartition_of_loose hG
      ⟨⟨isCompl_compl.symm, hBc, hB⟩, Or.inr ⟨z, hzB, Y', hY', hz⟩⟩)
  obtain ⟨hK₄, hdegH₀⟩ := degenerateAppearance_of_saturation_in_two_ends hJ hS hsat hb hR
    fun z hz => hBN ⟨hcover z hz.1, rungUnion_subset_stripSystemVertices hR.isUVRung hz.2⟩
  exact not_nonempty_iso_top_four_of_iso_k33 (hdeg hdegH₀) hK₄

/-- A vertex of the strip of `b₁b₂` and a vertex of another strip, both outside the end part, do not
form a local pair. -/
private theorem not_local_of_notMem_endPart (hS : IsJStripSystem G J S N) (hb : J.Adj b₁ b₂)
    (hb₁e₁ : J.Adj b₁ e₁) (hb₂e₂ : J.Adj b₂ e₂) {x y : V} (hxS : x ∈ S b₁ b₂) (hyS : y ∉ S b₁ b₂)
    (hx : x ∉ endPart S N b₁ e₁ b₂ e₂) (hy : y ∉ endPart S N b₁ e₁ b₂ e₂) :
    ¬ LocalForStripSystem J S N {x, y} := by
  -- if both lie in `N u`, then both lie in the strip of `ue`, and this is the strip of `uv`
  have key : ∀ {u v e : U}, J.Adj u v → J.Adj u e → x ∈ S u v → x ∉ N u \ S u e →
      y ∉ N u \ S u e → x ∈ N u → y ∈ N u → y ∈ S u v := by
    intro u v e huv hue hxS hx hy hxN hyN
    rw [hS.eq_of_mem_stripSystemNuv huv hue ⟨hxN, hxS⟩ ⟨hxN, not_not.mp fun h => hx ⟨hxN, h⟩⟩]
    exact not_not.mp fun h => hy ⟨hyN, h⟩
  rintro (⟨w, hw⟩ | ⟨c, d, hcd, hsub⟩)
  · have hxN : x ∈ N w := hw (Or.inl rfl)
    have hyN : y ∈ N w := hw (Or.inr rfl)
    rcases hS.eq_or_eq_of_mem_strip_of_mem_N hb hxS hxN with rfl | rfl
    · exact hyS (key hb hb₁e₁ hxS (fun h => hx (Or.inl h)) (fun h => hy (Or.inl h)) hxN hyN)
    · rw [hS.symm _ _ hb] at hxS hyS
      exact hyS (key hb.symm hb₂e₂ hxS (fun h => hx (Or.inr h)) (fun h => hy (Or.inr h)) hxN hyN)
  · exact hyS (hS.strip_eq_of_mem_strips hcd hb (hsub (Or.inl rfl)) hxS ▸ hsub (Or.inr rfl))

/-- Two adjacent vertices in the strips of different edges form a local pair. -/
private theorem local_of_adj (hS : IsJStripSystem G J S N) (hb : J.Adj b₁ b₂) {x y : V}
    (hxS : x ∈ S b₁ b₂) (hy : y ∈ stripSystemVertices J S \ S b₁ b₂) (hxy : G.Adj x y) :
    LocalForStripSystem J S N {x, y} := by
  obtain ⟨c, d, hcd, hycd⟩ := mem_stripSystemVertices_iff.mp hy.1
  obtain ⟨w, hxN, hyN⟩ := (hS.adj_iff_exists_mem_N_of_ne_edges hb hcd
    (fun h => hy.2 (hS.strip_congr hcd h.symm ▸ hycd)) hxS hycd).mp hxy
  exact Or.inl ⟨w, Set.pair_subset hxN hyN⟩

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G` with no balanced skew partition, where
`J` is 3-connected and some choice of rungs forms `L(H₀)`. Suppose every connected set without major
vertices outside the strip system has local attachments, and for every anticonnected set `Y'` of
major vertices, the vertices complete to `Y'` saturate the strip system. Suppose also that `J` is
`K₃,₃` if the appearance `L(H₀)` is degenerate. Then no vertex is major for the strip system. -/
theorem not_majorForStripSystem [Finite V] [Finite U] (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hS : IsJStripSystem G J S N)
    (hnoSkew : ¬ AdmitsBalancedSkewPartition G)
    (hlocal : ∀ F ⊆ (stripSystemVertices J S)ᶜ, ConnectedSet G F →
      (∀ f ∈ F, ¬ MajorForStripSystem G J S N f) →
        LocalForStripSystem J S N (attachments G F (stripSystemVertices J S)))
    (hsat : ∀ Y', AnticonnectedSet G Y' → (∀ y ∈ Y', MajorForStripSystem G J S N y) →
      SaturatesStripSystem J S N {x | VertexComplete G x Y'})
    {W : Type*} [Finite W] {H₀ : SimpleGraph W} {R : U → U → List V}
    (hR : FormsLineGraph G J S N R H₀)
    (hdeg : DegenerateAppearance J H₀ → Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)))
    (y₀ : V) : ¬ MajorForStripSystem G J S N y₀ := by
  intro hy₀
  -- take the component `Y'` of `y₀` in the complement graph on the major vertices
  obtain ⟨Y', hY', hy₀Y'⟩ := exists_isComponent_mem Gᶜ {y | MajorForStripSystem G J S N y} hy₀
  have hsat := hsat Y' hY'.connectedSet hY'.subset
  obtain ⟨b₁, b₂, hb, hselected⟩ := exists_selected_edge (S := S) hJ {x | VertexComplete G x Y'}
  obtain ⟨e₁, hb₁e₁, hgood₁, he₁⟩ := hS.exists_exceptional_end hsat hb
  obtain ⟨e₂, hb₂e₂, hgood₂, he₂⟩ := hS.exists_exceptional_end hsat hb.symm
  have hE : endPart S N b₁ e₁ b₂ e₂ ⊆ {x | VertexComplete G x Y'} := Set.union_subset hgood₁ hgood₂
  obtain ⟨u, huS, huE⟩ := exists_mem_strip_notMem_endPart hS hb hselected he₁ he₂ hE
  -- the cutset consists of `Y'`, the vertices complete to `Y'` off the strip system, and the end
  -- part
  have hcomplete : G.IsCompleteBetween Y' ({x | VertexComplete G x Y'} \ stripSystemVertices J S ∪
      endPart S N b₁ e₁ b₂ e₂) := fun y hy x hx => (hx.elim (·.1) (hE ·) y hy).symm
  set B : Set V := Y' ∪ ({x | VertexComplete G x Y'} \ stripSystemVertices J S ∪
    endPart S N b₁ e₁ b₂ e₂) with hBdef
  have hBE : ∀ x ∈ stripSystemVertices J S, x ∉ endPart S N b₁ e₁ b₂ e₂ → x ∈ Bᶜ := by
    rintro x hx hxE (h | h | h)
    exacts [(hY'.subset h).1 hx, h.2 hx, hxE h]
  have hconn : ConnectedSet G Bᶜ := by
    refine connectedSet_compl_of_saturates hG hJ hS hnoSkew hdeg hR
      (AnticonnectedSet.isAnticomponent_union hY'.connectedSet ⟨y₀, hy₀Y'⟩ hcomplete)
      (not_anticonnectedSet_union_of_complete hcomplete ⟨y₀, hy₀Y'⟩
        ((nonempty_N_diff_strip hJ hS hb₁e₁).mono fun x hx => Or.inr (Or.inl hx))) hb.ne hsat ?_
    rintro x ⟨hxB, hxV⟩
    exact (not_not.mp fun h => hBE x hxV h hxB).imp And.left And.left
  -- take a path outside the cutset from the strip of `b₁b₂` to another strip
  obtain ⟨c, d, v, hcd, hne, hv, hv₁, hv₂⟩ := exists_mem_strip_off_ends hJ hS b₁ b₂
  have hvV := strip_subset_vertices hcd hv
  obtain ⟨P, x, y, hP, hPB, hPx, hPy⟩ := hconn.exists_path_between (L := (· ∈ S b₁ b₂))
    (R := (· ∈ stripSystemVertices J S \ S b₁ b₂))
    ⟨u, hBE u (strip_subset_vertices hb huS) huE, huS⟩
    ⟨v, hBE v hvV fun h => h.elim (fun h => hv₁ h.1) fun h => hv₂ h.1, hvV,
      fun h => hne (hS.edge_eq_of_mem_strips hcd hb hv h)⟩
  have hxS : x ∈ S b₁ b₂ := (hPx x hP.ends_mem.1).mpr rfl
  have hyS : y ∈ stripSystemVertices J S \ S b₁ b₂ := (hPy y hP.ends_mem.2).mpr rfl
  have hnl : ¬ LocalForStripSystem J S N {x, y} :=
    not_local_of_notMem_endPart hS hb hb₁e₁ hb₂e₂ hxS hyS.2
      (fun h => hPB x hP.ends_mem.1 (Or.inr (Or.inr h)))
      fun h => hPB y hP.ends_mem.2 (Or.inr (Or.inr h))
  -- the interior of this path has no major vertices, so the ends of the path form a local pair
  have hP3 := hP.three_le_length_of_not_adj (fun h => hyS.2 (h ▸ hxS)) fun h =>
    hnl (local_of_adj hS hb hxS hyS h)
  obtain ⟨p, hp, hxp⟩ := hP.exists_interior_adj_head hP3
  obtain ⟨q, hq, hyq⟩ := hP.exists_interior_adj_last hP3
  have hintV : ∀ z ∈ interior P, z ∉ stripSystemVertices J S := fun z hz hzV => by
    obtain ⟨hzP, hzx, hzy⟩ := hP.mem_interior_iff.mp hz
    exact hzy ((hPy z hzP).mp ⟨hzV, fun h => hzx ((hPx z hzP).mp h)⟩)
  refine hnl ((hlocal {z | z ∈ interior P} hintV hP.isPathList.connectedSet_interior
    fun z hz hzY => hPB z (interior_subset hz) ?_).mono
      (Set.pair_subset ⟨strip_subset_vertices hb hxS, p, hp, hxp⟩ ⟨hyS.1, q, hq, hyq⟩))
  by_cases hzY' : z ∈ Y'
  · exact Or.inl hzY'
  · exact Or.inr (Or.inl ⟨IsAnticomponent.vertexComplete_of_notMem hY' hzY hzY', hintV z hz⟩)

end PaperLib.PerfectGraph
