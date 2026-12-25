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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.EndSetChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.CrossAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CyclicallyThreeConnected
import Mathlib.Tactic.TypeStar

/-!
# The side of a strip

Let `(S, N)` be a `J`-strip system in `G`, where `J` is 3-connected, and suppose that every
component outside the strip system attaches inside a single strip. For an edge `b₁b₂` of `J`, let
`A` be the strip `S b₁ b₂` together with the components that attach to it. The edges between `A` and
the rest of `G` are the edges between `N b₁ ∩ A` and `N b₁ \ A` and the edges between `N b₂ ∩ A` and
`N b₂ \ A`.

Suppose `A` is not the vertex set of a rung. If the sets `N b₁ ∩ A` and `N b₂ ∩ A` are disjoint,
then this file shows that `A` and its complement form a proper 2-join. If the two sets have a common
vertex and `G` is Berge, then this vertex and the vertices of `N b₁` and `N b₂` outside `A` are the
cutset of a balanced skew partition.

## Main definitions

* `stripSide`: the strip of an edge of `J` with the components that attach to it
* `AttachesToStrips`: every component outside the strip system attaches inside a single strip

## Main results

* `AttachesToStrips.exists_mem_stripSide`: every vertex is on the side of some edge
* `isProper2Join_stripSide`: the proper 2-join
* `balancedSkewPartition_of_not_disjoint_ends`: the balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {b₁ b₂ : U}

/-- The strip `S b₁ b₂` together with the components of the vertices outside the strip system that
have an attachment in it. -/
def stripSide (G : SimpleGraph V) (J : SimpleGraph U) (S : U → U → Set V) (b₁ b₂ : U) : Set V :=
  S b₁ b₂ ∪ ⋃ (F : Set V) (_ : IsComponent G (stripSystemVertices J S)ᶜ F ∧
    (attachments G F (stripSystemVertices J S) ∩ S b₁ b₂).Nonempty), F

/-- Every nonempty component outside the strip system attaches inside a single strip. -/
@[expose] def AttachesToStrips (G : SimpleGraph V) (J : SimpleGraph U) (S : U → U → Set V) : Prop :=
  ∀ F : Set V, IsComponent G (stripSystemVertices J S)ᶜ F → F.Nonempty →
    ∃ u v, J.Adj u v ∧ (attachments G F (stripSystemVertices J S)).Nonempty ∧
      attachments G F (stripSystemVertices J S) ⊆ S u v

/-- The side of `b₁b₂` does not depend on the order of `b₁` and `b₂`. -/
private theorem stripSide_symm (hS : IsJStripSystem G J S N) (hb : J.Adj b₁ b₂) :
    stripSide G J S b₂ b₁ = stripSide G J S b₁ b₂ := by
  rw [stripSide, stripSide, hS.symm b₁ b₂ hb]

/-- A vertex is in `stripSide` if it is in the strip or in a component that attaches to it. -/
private theorem mem_stripSide {x : V} : x ∈ stripSide G J S b₁ b₂ ↔ x ∈ S b₁ b₂ ∨ ∃ F : Set V,
    (IsComponent G (stripSystemVertices J S)ᶜ F ∧
      (attachments G F (stripSystemVertices J S) ∩ S b₁ b₂).Nonempty) ∧ x ∈ F := by
  simp only [stripSide, Set.mem_union, Set.mem_iUnion, exists_prop]

/-- The strip lies on its side. -/
private theorem strip_subset_stripSide : S b₁ b₂ ⊆ stripSide G J S b₁ b₂ := fun _ hx =>
  mem_stripSide.mpr (Or.inl hx)

/-- A vertex of a component outside the strip system is on the side of `b₁b₂` if this component
attaches to the strip `S b₁ b₂`. -/
private theorem mem_stripSide_iff_of_isComponent (hb : J.Adj b₁ b₂) {F : Set V} {x : V}
    (hF : IsComponent G (stripSystemVertices J S)ᶜ F) (hx : x ∈ F) :
    x ∈ stripSide G J S b₁ b₂ ↔ (attachments G F (stripSystemVertices J S) ∩ S b₁ b₂).Nonempty := by
  refine ⟨fun h => ?_, fun h => mem_stripSide.mpr (Or.inr ⟨F, ⟨hF, h⟩, hx⟩)⟩
  rcases mem_stripSide.mp h with hxS | ⟨F', ⟨hF', h'⟩, hxF'⟩
  · exact absurd (strip_subset_vertices hb hxS) (hF.subset hx)
  · by_cases he : F' = F
    · exact he ▸ h'
    · exact absurd hx (Set.disjoint_left.mp (hF'.disjoint hF he) hxF')

/-- A vertex of the strip system on the side of `b₁b₂` is in the strip `S b₁ b₂`. -/
private theorem mem_strip_of_mem_stripSide {x : V} (hx : x ∈ stripSide G J S b₁ b₂)
    (hxV : x ∈ stripSystemVertices J S) : x ∈ S b₁ b₂ :=
  (mem_stripSide.mp hx).resolve_right fun ⟨_, hF, hxF⟩ => hF.1.subset hxF hxV

/-- Every rung of `b₁b₂` lies on the side of `b₁b₂`. -/
theorem IsUVRung.subset_stripSide {R : List V} (hR : IsUVRung G J S N b₁ b₂ R) :
    {x | x ∈ R} ⊆ stripSide G J S b₁ b₂ := fun x hx =>
  strip_subset_stripSide (hR.mem_strip x hx)

/-- If every component outside the strip system attaches inside a single strip, then every vertex is
on the side of some edge of `J`. -/
theorem AttachesToStrips.exists_mem_stripSide (hlocal : AttachesToStrips G J S) (x : V) :
    ∃ b₁ b₂, J.Adj b₁ b₂ ∧ x ∈ stripSide G J S b₁ b₂ := by
  by_cases hxV : x ∈ stripSystemVertices J S
  · obtain ⟨u, v, huv, hxS⟩ := mem_stripSystemVertices_iff.mp hxV
    exact ⟨u, v, huv, strip_subset_stripSide hxS⟩
  · obtain ⟨F, hF, hxF⟩ := exists_isComponent_mem G (stripSystemVertices J S)ᶜ hxV
    obtain ⟨u, v, huv, ⟨z, hz⟩, hsub⟩ := hlocal F hF ⟨x, hxF⟩
    exact ⟨u, v, huv, mem_stripSide.mpr (Or.inr ⟨F, ⟨hF, z, hz, hsub hz⟩, hxF⟩)⟩

/-- The vertices of a rung form a connected set. -/
private theorem connectedSet_rung {u v : U} {R : List V} (hR : IsUVRung G J S N u v R) :
    ConnectedSet G {x | x ∈ R} := by
  obtain ⟨_, _, hp, -, -⟩ := hR.exists_isPathFrom
  exact hp.isPathList.connectedSet_setOf_mem

/-- The strips of all other edges of `J` do not meet the side of `b₁b₂`. -/
private theorem strip_subset_compl_stripSide (hS : IsJStripSystem G J S N) (hb : J.Adj b₁ b₂)
    {u v : U} (huv : J.Adj u v) (hne : s(u, v) ≠ s(b₁, b₂)) :
    S u v ⊆ (stripSide G J S b₁ b₂)ᶜ := fun _ hx h =>
  hne (hS.edge_eq_of_mem_strips huv hb hx
    (mem_strip_of_mem_stripSide h (strip_subset_vertices huv hx)))

/-! ### The other side is connected -/

/-- Let `B` contain the strips of all edges of `J` other than `b₁b₂`. Then each vertex `u` of `J`
has a vertex `g u` in `B` that is reached inside `B` from all these strips at `u`, and all vertices
`g u` reach each other inside `B`. -/
private theorem exists_anchors [Finite U] (hJ : J.IsVertexConnected 3)
    (hS : IsJStripSystem G J S N) {B : Set V}
    (hB : ∀ u v, J.Adj u v → s(u, v) ≠ s(b₁, b₂) → S u v ⊆ B) :
    ∃ g : U → V, (∀ u v, J.Adj u v → s(u, v) ≠ s(b₁, b₂) → ∀ x ∈ S u v, ReachableIn G B x (g u)) ∧
      ∀ u v, ReachableIn G B (g u) (g v) := by
  choose m hm _ hmne using fun u => exists_adj_avoiding hJ u u s(b₁, b₂)
  choose g hg using fun u => hS.stripSystemNuv_nonempty (hm u)
  have hgB : ∀ u, g u ∈ B := fun u => hB u (m u) (hm u) (hmne u) (hg u).2
  have hreach : ∀ u v, J.Adj u v → s(u, v) ≠ s(b₁, b₂) → ∀ x ∈ S u v,
      ReachableIn G B x (g u) := by
    intro u v huv hne x hx
    -- go along a rung to its end `s` in `N u`
    obtain ⟨R, hR, hxR⟩ := hS.exists_rung u v huv x hx
    obtain ⟨s, hsR, hsS, hsN, -⟩ := hR.exists_head
    refine ((connectedSet_rung hR).reachableIn
      (fun z hz => hB u v huv hne (hR.mem_strip z hz)) hxR hsR).trans ?_
    have hsB := hB u v huv hne hsS
    by_cases hv : v = m u
    · -- `s` and `g u` have a common neighbour in the strip of a third edge at `u`
      obtain ⟨w, huw, hwv, hwne⟩ := exists_adj_avoiding hJ u v s(b₁, b₂)
      obtain ⟨y, hy⟩ := hS.stripSystemNuv_nonempty huw
      have hyB := hB u w huw hwne hy.2
      exact (ReachableIn.of_adj hsB hyB
        (hS.stripSystemNuv_complete huv huw hwv.symm ⟨hsN, hsS⟩ hy)).trans
          (.of_adj hyB (hgB u) (hS.stripSystemNuv_complete huw (hm u) (hv ▸ hwv) hy (hg u)))
    · exact .of_adj hsB (hgB u) (hS.stripSystemNuv_complete huv (hm u) hv ⟨hsN, hsS⟩ (hg u))
  refine ⟨g, hreach, fun u v => ?_⟩
  -- `J` stays connected without the edge `b₁b₂`, and `g c` reaches `g d` for any other edge `cd`
  refine reachableIn_of_deleted hJ g (A := ∅) (E := {s(b₁, b₂)}) (by norm_num) (fun c _ => hgB c)
    (fun c _ d _ hcd hne => ?_) (Set.notMem_empty u) (Set.notMem_empty v)
  obtain ⟨x, hx⟩ := hS.strip_nonempty hcd
  exact (hreach c d hcd hne x hx).symm.trans
    (hreach d c hcd.symm (fun h => hne (Sym2.eq_swap.trans h)) x (hS.symm c d hcd ▸ hx))

/-- Suppose every component outside the strip system attaches inside a single strip. Then the
vertices that are not on the side of `b₁b₂` form a connected set. -/
private theorem connectedSet_compl_stripSide [Finite U] (hJ : J.IsVertexConnected 3)
    (hS : IsJStripSystem G J S N) (hb : J.Adj b₁ b₂) (hlocal : AttachesToStrips G J S) :
    ConnectedSet G (stripSide G J S b₁ b₂)ᶜ := by
  have hB : ∀ u v, J.Adj u v → s(u, v) ≠ s(b₁, b₂) → S u v ⊆ (stripSide G J S b₁ b₂)ᶜ :=
    fun u v huv hne => strip_subset_compl_stripSide hS hb huv hne
  obtain ⟨g, hg, hgg⟩ := exists_anchors hJ hS hB
  have hreach : ∀ x ∈ (stripSide G J S b₁ b₂)ᶜ, ∃ u,
      ReachableIn G (stripSide G J S b₁ b₂)ᶜ x (g u) := by
    intro x hx
    by_cases hxV : x ∈ stripSystemVertices J S
    · obtain ⟨u, v, huv, hxS⟩ := mem_stripSystemVertices_iff.mp hxV
      exact ⟨u, hg u v huv (fun h => hx (strip_subset_stripSide (hS.strip_congr huv h ▸ hxS)))
        x hxS⟩
    · -- a vertex outside the strip system reaches an attachment of its component
      obtain ⟨F, hF, hxF⟩ := exists_isComponent_mem G (stripSystemVertices J S)ᶜ hxV
      obtain ⟨u, v, huv, ⟨z, hz⟩, hsub⟩ := hlocal F hF ⟨x, hxF⟩
      rw [Set.mem_compl_iff, mem_stripSide_iff_of_isComponent hb hF hxF] at hx
      have hne : s(u, v) ≠ s(b₁, b₂) := fun h => hx ⟨z, hz, hS.strip_congr huv h ▸ hsub hz⟩
      have hFB : F ⊆ (stripSide G J S b₁ b₂)ᶜ := fun f hf =>
        mt (mem_stripSide_iff_of_isComponent hb hF hf).mp hx
      obtain ⟨-, f, hfF, hzf⟩ := id hz
      exact ⟨u, ((hF.connectedSet.reachableIn hFB hxF hfF).trans
        (.of_adj (hFB hfF) (hB u v huv hne (hsub hz)) hzf.symm)).trans
          (hg u v huv hne z (hsub hz))⟩
  refine connectedSet_of_forall_reachableIn fun x hx y hy => ?_
  obtain ⟨u, hu⟩ := hreach x hx
  obtain ⟨v, hv⟩ := hreach y hy
  exact hu.trans ((hgg u v).trans hv.symm)

/-! ### The edges between the two sides -/

/-- The edges between the two sides are the edges between two vertices of `N b₁` and the edges
between two vertices of `N b₂`. -/
private theorem adj_iff_of_mem_stripSide (hS : IsJStripSystem G J S N)
    (hb : J.Adj b₁ b₂) (hlocal : AttachesToStrips G J S) {x y : V}
    (hx : x ∈ stripSide G J S b₁ b₂) (hy : y ∉ stripSide G J S b₁ b₂) :
    G.Adj x y ↔ (x ∈ N b₁ ∧ y ∈ N b₁) ∨ (x ∈ N b₂ ∧ y ∈ N b₂) := by
  have key : x ∈ stripSystemVertices J S → y ∈ stripSystemVertices J S →
      (G.Adj x y ↔ (x ∈ N b₁ ∧ y ∈ N b₁) ∨ (x ∈ N b₂ ∧ y ∈ N b₂)) := by
    intro hxV hyV
    have hxS := mem_strip_of_mem_stripSide hx hxV
    obtain ⟨u, v, huv, hyS⟩ := mem_stripSystemVertices_iff.mp hyV
    rw [hS.adj_iff_exists_mem_N_of_ne_edges hb huv
      (fun h => hy (strip_subset_stripSide (hS.strip_congr huv h.symm ▸ hyS))) hxS hyS]
    refine ⟨fun ⟨w, hxw, hyw⟩ => ?_, fun h => h.elim (⟨b₁, ·⟩) (⟨b₂, ·⟩)⟩
    rcases hS.eq_or_eq_of_mem_strip_of_mem_N hb hxS hxw with rfl | rfl
    exacts [Or.inl ⟨hxw, hyw⟩, Or.inr ⟨hxw, hyw⟩]
  refine ⟨fun hadj => (key ?_ ?_).mp hadj, fun h => (key ?_ ?_).mpr h⟩
  · -- a vertex `x` outside the strip system has neighbours only in its component and in one strip
    by_contra hxV
    obtain ⟨F, hF, hxF⟩ := exists_isComponent_mem G (stripSystemVertices J S)ᶜ hxV
    rw [mem_stripSide_iff_of_isComponent hb hF hxF] at hx
    by_cases hyV : y ∈ stripSystemVertices J S
    · obtain ⟨u, v, huv, -, hsub⟩ := hlocal F hF ⟨x, hxF⟩
      obtain ⟨z, hz, hzS⟩ := hx
      exact hy (strip_subset_stripSide (hS.strip_eq_of_mem_strips huv hb (hsub hz) hzS ▸
        hsub ⟨hyV, x, hxF, hadj.symm⟩))
    · exact hy ((mem_stripSide_iff_of_isComponent hb hF (hF.mem_of_adj hxF hyV hadj)).mpr hx)
  · -- a neighbour `y` of `x` outside the strip system is on the same side
    by_contra hyV
    obtain ⟨F, hF, hyF⟩ := exists_isComponent_mem G (stripSystemVertices J S)ᶜ hyV
    by_cases hxV : x ∈ stripSystemVertices J S
    · exact hy ((mem_stripSide_iff_of_isComponent hb hF hyF).mpr
        ⟨x, ⟨hxV, y, hyF, hadj⟩, mem_strip_of_mem_stripSide hx hxV⟩)
    · have hxF := hF.mem_of_adj hyF hxV hadj.symm
      exact hy ((mem_stripSide_iff_of_isComponent hb hF hyF).mpr
        ((mem_stripSide_iff_of_isComponent hb hF hxF).mp hx))
  · exact h.elim (fun h => hS.N_subset_vertices b₁ h.1) fun h => hS.N_subset_vertices b₂ h.1
  · exact h.elim (fun h => hS.N_subset_vertices b₁ h.2) fun h => hS.N_subset_vertices b₂ h.2

/-- At least two vertices of `N b₁` are not on the side of `b₁b₂`. -/
private theorem nontrivial_inter_compl_stripSide [Finite U] (hJ : J.IsVertexConnected 3)
    (hS : IsJStripSystem G J S N) (hb : J.Adj b₁ b₂) :
    (N b₁ ∩ (stripSide G J S b₁ b₂)ᶜ).Nontrivial := by
  obtain ⟨v, hv, hvb, -⟩ := hJ.exists_adj_ne_ne b₁ b₂ b₂
  obtain ⟨w, hw, hwb, hwv⟩ := hJ.exists_adj_ne_ne b₁ b₂ v
  obtain ⟨x, hx⟩ := hS.stripSystemNuv_nonempty hv
  obtain ⟨y, hy⟩ := hS.stripSystemNuv_nonempty hw
  refine ⟨x, ⟨hx.1, strip_subset_compl_stripSide hS hb hv (mt Sym2.congr_right.mp hvb) hx.2⟩, y,
    ⟨hy.1, strip_subset_compl_stripSide hS hb hw (mt Sym2.congr_right.mp hwb) hy.2⟩, ?_⟩
  rintro rfl
  exact hwv (hS.eq_of_mem_stripSystemNuv hw hv hy hx)

/-! ### The side of the strip -/

/-- Every vertex on the side of `b₁b₂` reaches both `N b₁` and `N b₂` inside this side, since it
reaches a rung. -/
private theorem exists_reachableIn_ends (hS : IsJStripSystem G J S N) (hb : J.Adj b₁ b₂) {v : V}
    (hv : v ∈ stripSide G J S b₁ b₂) :
    (∃ x ∈ N b₁ ∩ stripSide G J S b₁ b₂, ReachableIn G (stripSide G J S b₁ b₂) v x) ∧
      ∃ x ∈ N b₂ ∩ stripSide G J S b₁ b₂, ReachableIn G (stripSide G J S b₁ b₂) v x := by
  obtain ⟨z, hzS, hvz⟩ : ∃ z ∈ S b₁ b₂, ReachableIn G (stripSide G J S b₁ b₂) v z := by
    rcases mem_stripSide.mp hv with hvS | ⟨F, ⟨hF, z, ⟨hzV, f, hfF, hzf⟩, hzS⟩, hvF⟩
    · exact ⟨v, hvS, .refl hv⟩
    · have hFX : F ⊆ stripSide G J S b₁ b₂ := fun y hy =>
        mem_stripSide.mpr (Or.inr ⟨F, ⟨hF, z, ⟨hzV, f, hfF, hzf⟩, hzS⟩, hy⟩)
      exact ⟨z, hzS, (hF.connectedSet.reachableIn hFX hvF hfF).trans
        (.of_adj (hFX hfF) (strip_subset_stripSide hzS) hzf.symm)⟩
  obtain ⟨R, hR, hzR⟩ := hS.exists_rung b₁ b₂ hb z hzS
  have hreach := fun {x} (hx : x ∈ R) =>
    hvz.trans ((connectedSet_rung hR).reachableIn hR.subset_stripSide hzR hx)
  obtain ⟨s, hsR, -, hsN, -⟩ := hR.exists_head
  obtain ⟨t, htR, -, htN, -⟩ := hR.exists_last
  exact ⟨⟨s, ⟨hsN, (hreach hsR).mem_right⟩, hreach hsR⟩,
    t, ⟨htN, (hreach htR).mem_right⟩, hreach htR⟩

/-- Let `(S, N)` be a `J`-strip system, where `J` is 3-connected and every component outside the
system attaches inside a single strip, as in `AttachesToStrips`. If the vertices on the side of
`b₁b₂` are not those of some rung of `b₁b₂`, and the vertices of `N b₁` and `N b₂` on this side are
disjoint sets, then this side and its complement form a proper 2-join. -/
theorem isProper2Join_stripSide [Finite U] (hJ : J.IsVertexConnected 3)
    (hS : IsJStripSystem G J S N) (hlocal : AttachesToStrips G J S)
    {R : List V} (hR : IsUVRung G J S N b₁ b₂ R) (hne : {x | x ∈ R} ≠ stripSide G J S b₁ b₂)
    (hdisj : Disjoint (N b₁ ∩ stripSide G J S b₁ b₂) (N b₂ ∩ stripSide G J S b₁ b₂)) :
    IsProper2Join G (stripSide G J S b₁ b₂) (N b₁ ∩ stripSide G J S b₁ b₂)
      (N b₂ ∩ stripSide G J S b₁ b₂) (stripSide G J S b₁ b₂)ᶜ (N b₁ ∩ (stripSide G J S b₁ b₂)ᶜ)
      (N b₂ ∩ (stripSide G J S b₁ b₂)ᶜ) := by
  have hb := hR.adj
  have hRA := hR.subset_stripSide
  obtain ⟨s, hsR, -, hsN, -⟩ := hR.exists_head
  obtain ⟨t, htR, -, htN, -⟩ := hR.exists_last
  have hB₁ := nontrivial_inter_compl_stripSide hJ hS hb
  have hB₂ : (N b₂ ∩ (stripSide G J S b₁ b₂)ᶜ).Nontrivial := by
    rw [← stripSide_symm hS hb]
    exact nontrivial_inter_compl_stripSide hJ hS hb.symm
  refine ⟨isCompl_compl, .of_reachableIn Set.inter_subset_right Set.inter_subset_right
      ⟨s, hsN, hRA hsR⟩ ⟨t, htN, hRA htR⟩ hdisj (fun v hv => exists_reachableIn_ends hS hb hv)
      fun a₁ a₂ h₁ h₂ p hp hpA => ?_,
    .of_connectedSet (connectedSet_compl_stripSide hJ hS hb hlocal) Set.inter_subset_right
      Set.inter_subset_right hB₁.nonempty hB₂.nonempty
      (Set.disjoint_left.mpr fun x hx hx' => hx.2 (strip_subset_stripSide
        (hS.N_inter_N_subset_strip hb ⟨hx.1, hx'.1⟩)))
      fun a₁ _ h₁ => absurd h₁ hB₁.ne_singleton, fun x hx y hy => ?_⟩
  · -- a path with these vertices has the ends of the rung, so all its vertices are on the rung
    obtain rfl : s = a₁ := h₁.subset ⟨hsN, hRA hsR⟩
    obtain rfl : t = a₂ := h₂.subset ⟨htN, hRA htR⟩
    exact absurd (hpA ▸ Set.Subset.antisymm (hpA ▸ hRA)
      (hp.subset_of_connectedSet (hpA ▸ hRA) (connectedSet_rung hR) hsR htR)) hne
  · rw [adj_iff_of_mem_stripSide hS hb hlocal hx hy]
    simp only [Set.mem_inter_iff, hx, show y ∈ (stripSide G J S b₁ b₂)ᶜ from hy, and_true]

/-- Let `(S, N)` be a `J`-strip system, where `J` is 3-connected and every component outside the
system attaches inside a single strip, as in `AttachesToStrips`. If the vertices on the side of
`b₁b₂` are not those of some rung of `b₁b₂`, and some vertex `a` on this side is in `N b₁` and in
`N b₂`, then a Berge graph `G` has a balanced skew partition. The cutset consists of `a` and the
vertices of `N b₁` and `N b₂` on the other side. -/
theorem balancedSkewPartition_of_not_disjoint_ends [Finite V] [Finite U] (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hS : IsJStripSystem G J S N)
    (hlocal : AttachesToStrips G J S) {R : List V} (hR : IsUVRung G J S N b₁ b₂ R)
    (hne : {x | x ∈ R} ≠ stripSide G J S b₁ b₂)
    (hdisj : ¬ Disjoint (N b₁ ∩ stripSide G J S b₁ b₂) (N b₂ ∩ stripSide G J S b₁ b₂)) :
    AdmitsBalancedSkewPartition G := by
  obtain ⟨a, ⟨ha₁, haA⟩, ha₂, -⟩ := Set.not_disjoint_iff.mp hdisj
  have hb := hR.adj
  have hRA := hR.subset_stripSide
  obtain ⟨y, hyA, hya⟩ : ∃ y ∈ stripSide G J S b₁ b₂, y ≠ a := by
    by_contra! h
    obtain ⟨s, hsR, -⟩ := hR.exists_head
    exact hne (hRA.antisymm fun x hx => (h x hx).trans (h s (hRA hsR)).symm ▸ hsR)
  obtain ⟨c, d, v, hcd, hcd', hv, hv₁, hv₂⟩ := exists_mem_strip_off_ends hJ hS b₁ b₂
  have hvA := strip_subset_compl_stripSide hS hb hcd hcd' hv
  refine balancedSkewPartition_of_cutset (X := (N b₁ ∪ N b₂) \ stripSide G J S b₁ b₂) (Y := {a})
    (F := stripSide G J S b₁ b₂ \ {a}) hG
    ((nontrivial_inter_compl_stripSide hJ hS hb).nonempty.mono
      (Set.inter_subset_inter_left _ Set.subset_union_left))
    (Set.singleton_nonempty a) ⟨y, hyA, hya⟩ (Set.disjoint_left.mpr fun x hx hx' => hx.2 hx'.1)
    Set.disjoint_sdiff_right ⟨v, ?_⟩ ?_ (fun f hf x hfx => ?_) ?_
  · rintro ((h | rfl) | h)
    exacts [h.1.elim hv₁ hv₂, hvA haA, hvA h.1]
  · rintro x ⟨hx, hxA⟩ _ rfl
    exact ((adj_iff_of_mem_stripSide hS hb hlocal haA hxA).mpr
      (hx.imp (fun h => ⟨ha₁, h⟩) fun h => ⟨ha₂, h⟩)).symm
  · by_cases hxA : x ∈ stripSide G J S b₁ b₂
    · by_cases hxa : x = a
      exacts [Or.inl (Or.inr hxa), Or.inr ⟨hxA, hxa⟩]
    · exact Or.inl (Or.inl ⟨((adj_iff_of_mem_stripSide hS hb hlocal hf.1 hxA).mp hfx).imp And.right
        And.right, hxA⟩)
  · by_cases h : VertexAnticomplete G a (stripSide G J S b₁ b₂ \ {a})
    · exact Or.inl ⟨a, Or.inr rfl, h⟩
    · obtain ⟨f, hf, haf⟩ : ∃ f ∈ stripSide G J S b₁ b₂ \ {a}, G.Adj a f := by
        by_contra! h'
        exact h h'
      refine Or.inr (Or.inl ⟨f, fun h => ?_, Or.inr fun _ h => h ▸ haf.symm⟩)
      exact h.elim (fun h => h.2 hf.1) hf.2

/-! ### Example -/

/-- In the path `0, 1, 2`, let the strip system consist of the strip `{0, 1}` for the only edge of
`K₂`. The vertex `2` is the only component outside, and it attaches to the vertex `1` of the strip.
-/
example : AttachesToStrips (SimpleGraph.pathGraph 3) (⊤ : SimpleGraph (Fin 2))
    (fun _ _ => {0, 1}) := by
  have hV : stripSystemVertices (⊤ : SimpleGraph (Fin 2)) (fun _ _ => ({0, 1} : Set (Fin 3))) =
      {0, 1} := by
    refine Set.Subset.antisymm (by simp [stripSystemVertices]) fun x hx => ?_
    simp only [stripSystemVertices, Set.mem_iUnion]
    exact ⟨0, 1, by simp, hx⟩
  intro F hF hne
  rw [hV] at hF ⊢
  have h2 : ∀ x ∈ F, x = 2 := fun x hx =>
    (by decide : ∀ x : Fin 3, x ∈ ({0, 1} : Set (Fin 3))ᶜ → x = 2) x (hF.subset hx)
  obtain ⟨x, hx⟩ := hne
  obtain rfl := h2 x hx
  exact ⟨0, 1, by simp, ⟨1, by simp, 2, hx, by simp [SimpleGraph.pathGraph_adj]⟩,
    fun _ h => h.1⟩

end PaperLib.PerfectGraph
