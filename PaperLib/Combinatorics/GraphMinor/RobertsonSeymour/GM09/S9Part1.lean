/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Crossing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.NestUncrossing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Restriction
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S11b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.S2Dual
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.S3Dual
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.InvarianceOfDomain
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SphereDisc
import Mathlib.Data.Set.Card

/-!
# Graph Minors IX, Section 9: Removing a Rural Neighborhood

This file formalizes Section 9 (pages 62–63) of N. Robertson and P. D. Seymour,
*Graph Minors. IX. Disjoint crossed paths*, J. Combin. Theory Ser. B **49** (1990) 40–77.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM09

open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06

universe u v w

variable {α : Type u} {β : Type v}

/-! ## Topological and Disc-Crossing Lemmas for Rural Presentations -/

theorem inter_subBd_subset_subBd {S : Type w} [TopologicalSpace S] {D Δ : Set S}
    (hDΔ : D ⊆ Δ) : D ∩ subBd Δ ⊆ subBd D :=
  fun _ ⟨hxD, _, hx_compl⟩ =>
    ⟨subset_closure hxD, closure_mono (sdiff_subset_sdiff_right hDΔ) hx_compl⟩

theorem subBd_eq_diff_interior_of_isClosed {S : Type w} [TopologicalSpace S] {D : Set S}
    (hD : IsClosed D) : subBd D = D \ interior D := by
  ext x
  simp only [subBd, mem_inter_iff, mem_sdiff, hD.closure_eq]
  rw [← compl_eq_univ_sdiff, closure_compl, mem_compl_iff]

/-- For any closed disc `Δ` in `EuclideanPlane`, its manifold boundary `discBd Δ` equals its
topological boundary `subBd Δ`. -/
theorem discBd_eq_subBd {Δ : Set EuclideanPlane} (hΔ : IsClosedDisc Δ) :
    discBd Δ = subBd Δ :=
  (subBd_eq_discBd_plane hΔ).symm

theorem inter_subBd_nonempty_of_isConnected {S : Type w} [TopologicalSpace S] {K D : Set S}
    (hK : IsConnected K) (hKD : (K ∩ D).Nonempty) (hKc : (K ∩ Dᶜ).Nonempty) :
    (K ∩ subBd D).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  have hK_sub : K ⊆ interior D ∪ (closure D)ᶜ := by
    intro x hxK
    by_cases hx_cl : x ∈ closure D
    · by_cases hx_int : x ∈ interior D
      · exact Or.inl hx_int
      · exfalso
        have hx_bd : x ∈ subBd D := by
          refine ⟨hx_cl, ?_⟩
          rw [← compl_eq_univ_sdiff, closure_compl]
          exact hx_int
        have : x ∈ K ∩ subBd D := ⟨hxK, hx_bd⟩
        rw [h_empty] at this
        exact this
    · exact Or.inr hx_cl
  have hKD_int : (K ∩ interior D).Nonempty := by
    obtain ⟨x, hxK, hxD⟩ := hKD
    rcases hK_sub hxK with hx_int | hx_ncl
    · exact ⟨x, hxK, hx_int⟩
    · exact (hx_ncl (subset_closure hxD)).elim
  have hKc_ext : (K ∩ (closure D)ᶜ).Nonempty := by
    obtain ⟨x, hxK, hxc⟩ := hKc
    rcases hK_sub hxK with hx_int | hx_ncl
    · exact (hxc (interior_subset hx_int)).elim
    · exact ⟨x, hxK, hx_ncl⟩
  obtain ⟨x, _, hx_int, hx_ncl⟩ :=
    hK.2 (interior D) (closure D)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      hK_sub hKD_int hKc_ext
  exact hx_ncl (subset_closure (interior_subset hx_int))

theorem closure_edge_diff_V_eq {S : Type w} [TopologicalSpace S]
    (G : Drawing S) {e : Set S} (he : e ∈ G.E) :
    closure e \ G.V = e := by
  rcases G.toGraph.exists_isLink_of_mem_edgeSet he with ⟨u, v, hlink⟩
  by_cases hne : u ≠ v
  · have hcl := closure_edge_eq_union_ends G hlink hne
    have hcap : closure e ∩ G.V = {u, v} := hlink.2.2.2
    ext x
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hx_cl, hx_nV⟩
      rw [hcl] at hx_cl
      rcases hx_cl with hxe | hxe_uv
      · exact hxe
      · exfalso
        have : x ∈ closure e ∩ G.V := by rw [hcap]; exact hxe_uv
        exact hx_nV this.2
    · intro hxe
      exact ⟨subset_closure hxe, fun hxV => (he.2.1 hxe).2 hxV⟩
  · push Not at hne
    subst hne
    rcases G.edge_cond e he with ⟨u', v', huv', hcap', _⟩ | ⟨u', hcap', ⟨f⟩⟩
    · exfalso
      have hpair : ({u', v'} : Set S) = {u, u} := hcap'.symm.trans hlink.2.2.2
      rw [pair_eq_singleton] at hpair
      have hu' : u' = u := by
        have : u' ∈ ({u', v'} : Set S) := mem_insert u' {v'}
        rwa [hpair, mem_singleton_iff] at this
      have hv' : v' = u := by
        have : v' ∈ ({u', v'} : Set S) := mem_insert_of_mem u' rfl
        rwa [hpair, mem_singleton_iff] at this
      exact huv' (hu'.trans hv'.symm)
    · have hu'_cl : u' ∈ closure e := by
        have : u' ∈ closure e ∩ G.V := by rw [hcap']; exact mem_singleton u'
        exact this.1
      let v₀ : Circle := f.symm ⟨u', hu'_cl⟩
      have hfv₀ : (f v₀).val = u' := congrArg Subtype.val (f.apply_symm_apply ⟨u', hu'_cl⟩)
      obtain ⟨g⟩ := nonempty_homeomorph_Ioo_nextSegment (finite_singleton v₀) (mem_singleton v₀)
      have hconv : Convex ℝ (Ioo (0 : ℝ) 1) := convex_Ioo 0 1
      have hpc_ioo : IsPathConnected (Ioo (0 : ℝ) 1) :=
        hconv.isPathConnected ⟨1 / 2, by constructor <;> linarith⟩
      let psi : Ioo (0 : ℝ) 1 → S := fun t => (f (g t).val).val
      have hpsi_cont : Continuous psi :=
        continuous_subtypeVal.comp (f.continuous.comp (continuous_subtypeVal.comp g.continuous))
      have himg_eq : range psi = closure e \ G.V := by
        ext z
        simp only [mem_range, mem_sdiff, psi]
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨(f (g t).val).property, fun hzV => ?_⟩
          have hz_in : (f (g t).val).val ∈ closure e ∩ G.V := ⟨(f (g t).val).property, hzV⟩
          rw [hcap', mem_singleton_iff] at hz_in
          have heq : (g t).val = v₀ :=
            f.injective (Subtype.ext (hz_in.trans hfv₀.symm))
          exact (g t).property.1 heq
        · rintro ⟨hz_cl, hz_nV⟩
          let w : Circle := f.symm ⟨z, hz_cl⟩
          have hfw : (f w).val = z := congrArg Subtype.val (f.apply_symm_apply ⟨z, hz_cl⟩)
          have hw_seg : w ∈ nextSegment {v₀} v₀ := by
            refine ⟨fun hwv₀ => ?_, fun y hy => by simp at hy⟩
            have hzu' : z = u' := by rw [← hfw, hwv₀, hfv₀]
            have hu'V : u' ∈ G.V := by
              have : u' ∈ closure e ∩ G.V := by rw [hcap']; exact mem_singleton u'
              exact this.2
            exact hz_nV (hzu' ▸ hu'V)
          refine ⟨g.symm ⟨w, hw_seg⟩, ?_⟩
          have hg : (g (g.symm ⟨w, hw_seg⟩)).val = w :=
            congrArg Subtype.val (g.apply_symm_apply ⟨w, hw_seg⟩)
          rw [hg, hfw]
      have hpc_diff : IsPathConnected (closure e \ G.V) := by
        have : PathConnectedSpace (Ioo (0 : ℝ) 1) :=
          isPathConnected_iff_pathConnectedSpace.mp hpc_ioo
        rw [← himg_eq, ← image_univ]
        exact isPathConnected_univ.image hpsi_cont
      have hsub_diff : closure e \ G.V ⊆ G.U \ G.V := by
        have hclU : closure e ⊆ G.U := G.isClosed_U.closure_subset_iff.mpr
            (he.2.1.trans sdiff_subset)
        exact sdiff_subset_sdiff_left hclU
      have he_sub_diff : e ⊆ closure e \ G.V :=
        subset_sdiff.mpr ⟨subset_closure, disjoint_left.mpr fun _ hxe hxV => (he.2.1 hxe).2 hxV⟩
      exact he.2.2.2 (closure e \ G.V) hsub_diff hpc_diff he_sub_diff

/-- If the closure of the drawing of an edge `e` with link `G.IsLink e u w` meets
`graphDrawingSubgraphU Γ H` (`H ≤ G`), then at least one endpoint `u` or `w` lies in `V(H)`. -/
theorem mem_vertexSet_or_of_closure_edge_inter_subgraphU_nonempty {S : Type w}
    [TopologicalSpace S] {G H : Graph α β} (Γ : GraphDrawing G S) (hHG : H ≤ G)
    {e : β} {u w : α} (hl : G.IsLink e u w)
    (hne : (closure (graphDrawingEdgeSet Γ e) ∩ graphDrawingSubgraphU Γ H).Nonempty) :
    u ∈ V(H) ∨ w ∈ V(H) := by
  obtain ⟨x, hx_cl, hx_H⟩ := hne
  have heG : e ∈ E(G) := hl.edge_mem
  have huG : u ∈ V(G) := hl.left_mem
  have hwG : w ∈ V(G) := hl.right_mem
  have hlink_to := (Γ.iso.isLink_iff ⟨e, heG⟩ ⟨u, huG⟩ ⟨w, hwG⟩).mp hl
  by_cases hxV : x ∈ Γ.drawing.V
  · have hx_inter : x ∈ closure (Γ.iso.edgeEquiv ⟨e, heG⟩).val ∩ Γ.drawing.V := by
      rw [← graphDrawingEdgeSet_eq Γ heG]
      exact ⟨hx_cl, hxV⟩
    rw [hlink_to.2.2.2] at hx_inter
    rcases hx_inter with hxu | hxw
    · left
      refine mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU Γ hHG huG ?_
      rw [graphDrawingVertexSet_eq_singleton Γ huG, ← hxu, singleton_subset_iff]
      exact hx_H
    · right
      rw [mem_singleton_iff] at hxw
      refine mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU Γ hHG hwG ?_
      rw [graphDrawingVertexSet_eq_singleton Γ hwG, ← hxw, singleton_subset_iff]
      exact hx_H
  · have hxe : x ∈ (Γ.iso.edgeEquiv ⟨e, heG⟩).val := by
      rw [graphDrawingEdgeSet_eq Γ heG] at hx_cl
      rw [← closure_edge_diff_V_eq Γ.drawing (Γ.iso.edgeEquiv ⟨e, heG⟩).property]
      exact ⟨hx_cl, hxV⟩
    rcases hx_H with hx_vert | hx_edge
    · obtain ⟨v, hvH, hxv⟩ := mem_iUnion₂.mp hx_vert
      have hvG : v ∈ V(G) := hHG.vertexSet_mono hvH
      rw [graphDrawingVertexSet_eq_singleton Γ hvG, mem_singleton_iff] at hxv
      exact (hxV (hxv ▸ (Γ.iso.vertexEquiv ⟨v, hvG⟩).property)).elim
    · obtain ⟨f, hfH, hxf⟩ := mem_iUnion₂.mp hx_edge
      have hfG : f ∈ E(G) := hHG.edgeSet_mono hfH
      have hxf' : x ∈ (Γ.iso.edgeEquiv ⟨f, hfG⟩).val := by
        rw [graphDrawingEdgeSet_eq Γ hfG] at hxf
        rw [← closure_edge_diff_V_eq Γ.drawing (Γ.iso.edgeEquiv ⟨f, hfG⟩).property]
        exact ⟨hxf, hxV⟩
      have heq_set : (Γ.iso.edgeEquiv ⟨e, heG⟩).val = (Γ.iso.edgeEquiv ⟨f, hfG⟩).val := by
        by_contra hne_set
        exact disjoint_left.mp
          (disjoint_edges_of_ne Γ.drawing (Γ.iso.edgeEquiv ⟨e, heG⟩).property
            (Γ.iso.edgeEquiv ⟨f, hfG⟩).property hne_set) hxe hxf'
      have hef : e = f :=
        congrArg Subtype.val (Γ.iso.edgeEquiv.injective (Subtype.ext heq_set))
      have heH : e ∈ E(H) := hef ▸ hfH
      obtain ⟨a, b, habH⟩ := H.exists_isLink_of_mem_edgeSet heH
      rcases hl.left_eq_or_eq (habH.mono hHG) with rfl | rfl
      · exact Or.inl habH.left_mem
      · exact Or.inl habH.right_mem

/-- Any walk `W : GraphWalk G x y` whose start vertex `x` is drawn outside `D` and whose end vertex
`y` is drawn inside `D` meets `V(C)` whenever `subBd D = graphDrawingSubgraphU Γ C` (`C ≤ G`). -/
theorem exists_mem_support_of_subBd_eq_subgraphU {S : Type w} [TopologicalSpace S]
    {G C : Graph α β} (Γ : GraphDrawing G S) (hCG : C ≤ G) {D : Set S}
    (hbd : subBd D = graphDrawingSubgraphU Γ C) {x y : α} (W : GraphWalk G x y)
    (hx : graphDrawingVertexSet Γ x ⊆ Dᶜ) (hy : graphDrawingVertexSet Γ y ⊆ D) :
    ∃ v ∈ W.support, v ∈ V(C) := by
  induction W with
  | @nil u hu =>
    obtain ⟨p, hp⟩ := graphDrawingVertexSet_nonempty Γ hu
    exact (hx hp (hy hp)).elim
  | @cons u z y e hl rest ih =>
    by_cases hz : graphDrawingVertexSet Γ z ⊆ D
    · have heG : e ∈ E(G) := hl.edge_mem
      have hK_conn : IsConnected (closure (graphDrawingEdgeSet Γ e)) := by
        rw [graphDrawingEdgeSet_eq Γ heG]
        exact isConnected_closure_edge Γ.drawing (Γ.iso.edgeEquiv ⟨e, heG⟩).property
      obtain ⟨pz, hpz⟩ := graphDrawingVertexSet_nonempty Γ hl.right_mem
      obtain ⟨pu, hpu⟩ := graphDrawingVertexSet_nonempty Γ hl.left_mem
      have hKD : (closure (graphDrawingEdgeSet Γ e) ∩ D).Nonempty :=
        ⟨pz, graphDrawingVertexSet_subset_closure_edge Γ hl.symm hpz, hz hpz⟩
      have hKc : (closure (graphDrawingEdgeSet Γ e) ∩ Dᶜ).Nonempty :=
        ⟨pu, graphDrawingVertexSet_subset_closure_edge Γ hl hpu, hx hpu⟩
      have hbd_ne := inter_subBd_nonempty_of_isConnected hK_conn hKD hKc
      rw [hbd] at hbd_ne
      rcases mem_vertexSet_or_of_closure_edge_inter_subgraphU_nonempty Γ hCG hl hbd_ne
          with huC | hzC
      · exact ⟨u, List.mem_cons_self, huC⟩
      · exact ⟨z, List.mem_cons_of_mem _ rest.start_mem_support, hzC⟩
    · have hzc : graphDrawingVertexSet Γ z ⊆ Dᶜ := by
        rw [graphDrawingVertexSet_eq_singleton Γ hl.right_mem, singleton_subset_iff] at hz ⊢
        exact hz
      obtain ⟨v, hv_rest, hvC⟩ := ih hzc hy
      exact ⟨v, List.mem_cons_of_mem _ hv_rest, hvC⟩

/-- If `t₁ < t₂ < t₁ + 2π`, the circular angle difference from `exp(t₁)` to `exp(t₂)` is `t₂ -
t₁`. -/
theorem angleDiff_exp_of_lt {t₁ t₂ : ℝ} (h12 : t₁ < t₂) (h2pi : t₂ < t₁ + 2 * Real.pi) :
    (Circle.exp t₁).angleDiff (Circle.exp t₂) = t₂ - t₁ := by
  have hmul : Circle.exp (t₂ - t₁) * Circle.exp t₁ = Circle.exp t₂ := by
    rw [← Circle.exp_add, sub_add_cancel]
  rw [← hmul]
  exact angleDiff_exp_mul (sub_pos.mpr h12) (sub_lt_iff_lt_add'.mpr h2pi)

/-- Clockwise agreement on an `O`-arc, for a map that sends each vertex to a set of points. -/
def SetAgreesWithOArcHomeo {S : Type w} [TopologicalSpace S] (ν : α → Set S) (Ω : CyclicPerm α)
    (C : Set S) (φ : Circle ≃ₜ C) : Prop :=
  (∀ v ∈ Ω.bar, ν v ⊆ C) ∧
    ∀ v₁ v₂ v₃ : α, Ω.IsClockwise3 v₁ v₂ v₃ →
      ∃ (t₁ t₂ t₃ : ℝ), t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 2 * Real.pi ∧
        (φ (Circle.exp t₁)).val ∈ ν v₁ ∧ (φ (Circle.exp t₂)).val ∈ ν v₂ ∧
            (φ (Circle.exp t₃)).val ∈ ν v₃

/-- Under `SetAgreesWithOArcHomeo`, clockwise order `Ω.IsClockwise3 v₁ v₂ v₃` yields
`z₁.angleDiff z₂ < z₁.angleDiff z₃` on `Circle`. -/
theorem angleDiff_lt_of_isClockwise3_set {S : Type w} [TopologicalSpace S]
    {ν : α → Set S} (hpt : ∀ {v p q}, p ∈ ν v → q ∈ ν v → p = q) {Ω : CyclicPerm α} {C : Set S}
    {φ : Circle ≃ₜ C} (hagree : SetAgreesWithOArcHomeo ν Ω C φ)
    {v₁ v₂ v₃ : α} (hclw : Ω.IsClockwise3 v₁ v₂ v₃)
    {z₁ z₂ z₃ : Circle}
    (hz₁ : (φ z₁).val ∈ ν v₁)
    (hz₂ : (φ z₂).val ∈ ν v₂)
    (hz₃ : (φ z₃).val ∈ ν v₃) :
    z₁.angleDiff z₂ < z₁.angleDiff z₃ := by
  obtain ⟨t₁, t₂, t₃, ht12, ht23, ht31, hφ₁, hφ₂, hφ₃⟩ := hagree.2 v₁ v₂ v₃ hclw
  have heq₁ : z₁ = Circle.exp t₁ :=
    φ.injective (Subtype.ext (hpt hz₁ hφ₁))
  have heq₂ : z₂ = Circle.exp t₂ :=
    φ.injective (Subtype.ext (hpt hz₂ hφ₂))
  have heq₃ : z₃ = Circle.exp t₃ :=
    φ.injective (Subtype.ext (hpt hz₃ hφ₃))
  subst heq₁ heq₂ heq₃
  rw [angleDiff_exp_of_lt ht12 (ht23.trans ht31),
      angleDiff_exp_of_lt (ht12.trans ht23) ht31]
  linarith

/-- Under `SetAgreesWithOArcHomeo`, `Ω.Crosses v₁ v₃ v₂ v₄` implies `PairsCrossOn C p₁ p₃ p₂ p₄`
for the corresponding points on the boundary curve `C`. -/
theorem pairsCrossOn_of_crosses_set {S : Type w} [TopologicalSpace S]
    {ν : α → Set S} (hpt : ∀ {v p q}, p ∈ ν v → q ∈ ν v → p = q)
    (hinj : ∀ {u w p}, p ∈ ν u → p ∈ ν w → u = w) {Ω : CyclicPerm α} {C : Set S}
    {φ : Circle ≃ₜ C} (hagree : SetAgreesWithOArcHomeo ν Ω C φ)
    {v₁ v₃ v₂ v₄ : α} (hcr : Ω.Crosses v₁ v₃ v₂ v₄)
    {p₁ p₃ p₂ p₄ : S}
    (hp₁ : p₁ ∈ ν v₁)
    (hp₃ : p₃ ∈ ν v₃)
    (hp₂ : p₂ ∈ ν v₂)
    (hp₄ : p₄ ∈ ν v₄) :
    PairsCrossOn C p₁ p₃ p₂ p₄ := by
  have hcr_int := Ω.crosses_iff_interval.mp hcr
  have hv₁ : v₁ ∈ Ω.bar := by
    rcases hcr_int with ⟨h123, _⟩ | ⟨h143, _⟩
    · exact (Ω.isClockwise3_iff.mp h123.2).2.2.2.1
    · exact (Ω.isClockwise3_iff.mp h143.2).2.2.2.1
  have hv₃ : v₃ ∈ Ω.bar := by
    rcases hcr_int with ⟨h123, _⟩ | ⟨h143, _⟩
    · exact (Ω.isClockwise3_iff.mp h123.2).2.2.2.2.2.1
    · exact (Ω.isClockwise3_iff.mp h143.2).2.2.2.2.2.1
  have hv₂ : v₂ ∈ Ω.bar := by
    rcases hcr_int with ⟨h123, _⟩ | ⟨_, h321⟩
    · exact h123.1.1
    · exact h321.1.1
  have hv₄ : v₄ ∈ Ω.bar := by
    rcases hcr_int with ⟨_, h341⟩ | ⟨h143, _⟩
    · exact h341.1.1
    · exact h143.1.1
  have hp₁C : p₁ ∈ C := hagree.1 v₁ hv₁ hp₁
  have hp₃C : p₃ ∈ C := hagree.1 v₃ hv₃ hp₃
  have hp₂C : p₂ ∈ C := hagree.1 v₂ hv₂ hp₂
  have hp₄C : p₄ ∈ C := hagree.1 v₄ hv₄ hp₄
  let z₁ : Circle := φ.symm ⟨p₁, hp₁C⟩
  let z₃ : Circle := φ.symm ⟨p₃, hp₃C⟩
  let z₂ : Circle := φ.symm ⟨p₂, hp₂C⟩
  let z₄ : Circle := φ.symm ⟨p₄, hp₄C⟩
  have hz₁_val : (φ z₁).val = p₁ := by simp [z₁]
  have hz₃_val : (φ z₃).val = p₃ := by simp [z₃]
  have hz₂_val : (φ z₂).val = p₂ := by simp [z₂]
  have hz₄_val : (φ z₄).val = p₄ := by simp [z₄]
  have hz₁ : (φ z₁).val ∈ ν v₁ := by rw [hz₁_val]; exact hp₁
  have hz₃ : (φ z₃).val ∈ ν v₃ := by rw [hz₃_val]; exact hp₃
  have hz₂ : (φ z₂).val ∈ ν v₂ := by rw [hz₂_val]; exact hp₂
  have hz₄ : (φ z₄).val ∈ ν v₄ := by rw [hz₄_val]; exact hp₄
  have hcr_circle : CrossesOn (Set.univ : Set Circle) z₁ z₃ z₂ z₄ := by
    rw [crossesOn_univ_iff_angleDiff]
    have hz_ne : ∀ {u w : α} {zu zw : Circle} {pu pw : S},
        u ≠ w → pu ∈ ν u → pw ∈ ν w →
        (φ zu).val = pu → (φ zw).val = pw → zu ≠ zw := by
      intro u w zu zw pu pw huw hpu hpw hzu hzw h
      have hp : pu = pw := hzu.symm.trans ((congrArg Subtype.val (congrArg φ h)).trans hzw)
      exact huw (hinj hpu (hp ▸ hpw))
    rcases hcr_int with h1234 | h1432
    · have h123 : Ω.IsClockwise3 v₁ v₂ v₃ := h1234.1.2
      have h341 : Ω.IsClockwise3 v₃ v₄ v₁ := h1234.2.2
      have h134 : Ω.IsClockwise3 v₁ v₃ v₄ := Ω.isClockwise3_rotate (Ω.isClockwise3_rotate h341)
      have h234 : Ω.IsClockwise3 v₂ v₃ v₄ :=
        (Ω.isClockwise4_iff_interval.mp (Ω.isClockwise4_rotate
          (Ω.isClockwise4_iff_interval.mpr h1234))).1.2
      have h123_def := Ω.isClockwise3_iff.mp h123
      have h341_def := Ω.isClockwise3_iff.mp h341
      have h234_def := Ω.isClockwise3_iff.mp h234
      refine ⟨hz_ne h123_def.2.1 hp₁ hp₃ hz₁_val hz₃_val,
              hz_ne h234_def.2.1 hp₂ hp₄ hz₂_val hz₄_val,
              hz_ne h123_def.1 hp₁ hp₂ hz₁_val hz₂_val,
              hz_ne h341_def.2.2.1.symm hp₁ hp₄ hz₁_val hz₄_val,
              hz_ne h123_def.2.2.1.symm hp₃ hp₂ hz₃_val hz₂_val,
              hz_ne h341_def.1 hp₃ hp₄ hz₃_val hz₄_val, ?_⟩
      have hlt₁ : z₁.angleDiff z₂ < z₁.angleDiff z₃ :=
        angleDiff_lt_of_isClockwise3_set hpt hagree h123 hz₁ hz₂ hz₃
      have hlt₂ : z₁.angleDiff z₃ < z₁.angleDiff z₄ :=
        angleDiff_lt_of_isClockwise3_set hpt hagree h134 hz₁ hz₃ hz₄
      exact ⟨fun _ => not_lt.mpr hlt₂.le, fun _ => hlt₁⟩
    · have h143 : Ω.IsClockwise3 v₁ v₄ v₃ := h1432.1.2
      have h321 : Ω.IsClockwise3 v₃ v₂ v₁ := h1432.2.2
      have h132 : Ω.IsClockwise3 v₁ v₃ v₂ := Ω.isClockwise3_rotate (Ω.isClockwise3_rotate h321)
      have h432 : Ω.IsClockwise3 v₄ v₃ v₂ :=
        (Ω.isClockwise4_iff_interval.mp (Ω.isClockwise4_rotate
          (Ω.isClockwise4_iff_interval.mpr h1432))).1.2
      have h143_def := Ω.isClockwise3_iff.mp h143
      have h321_def := Ω.isClockwise3_iff.mp h321
      have h432_def := Ω.isClockwise3_iff.mp h432
      refine ⟨hz_ne h143_def.2.1 hp₁ hp₃ hz₁_val hz₃_val,
              hz_ne h432_def.2.1.symm hp₂ hp₄ hz₂_val hz₄_val,
              hz_ne h321_def.2.2.1.symm hp₁ hp₂ hz₁_val hz₂_val,
              hz_ne h143_def.1 hp₁ hp₄ hz₁_val hz₄_val,
              hz_ne h321_def.1 hp₃ hp₂ hz₃_val hz₂_val,
              hz_ne h143_def.2.2.1.symm hp₃ hp₄ hz₃_val hz₄_val, ?_⟩
      have hlt₁ : z₁.angleDiff z₄ < z₁.angleDiff z₃ :=
        angleDiff_lt_of_isClockwise3_set hpt hagree h143 hz₁ hz₄ hz₃
      have hlt₂ : z₁.angleDiff z₃ < z₁.angleDiff z₂ :=
        angleDiff_lt_of_isClockwise3_set hpt hagree h132 hz₁ hz₃ hz₂
      exact ⟨fun h => (hlt₂.not_gt h).elim, fun h => (h hlt₁).elim⟩
  have hcr_C : CrossesOn C (oArcMap φ z₁) (oArcMap φ z₃)
      (oArcMap φ z₂) (oArcMap φ z₄) :=
    (crossesOn_oArcMap_iff φ).mpr hcr_circle
  have ho₁ : oArcMap φ z₁ = p₁ := by simp [oArcMap, z₁]
  have ho₃ : oArcMap φ z₃ = p₃ := by simp [oArcMap, z₃]
  have ho₂ : oArcMap φ z₂ = p₂ := by simp [oArcMap, z₂]
  have ho₄ : oArcMap φ z₄ = p₄ := by simp [oArcMap, z₄]
  rw [ho₁, ho₃, ho₂, ho₄] at hcr_C
  exact hcr_C

/-- Under `DrawingAgreesWithOArcHomeo`, clockwise order `Ω.IsClockwise3 v₁ v₂ v₃` yields
`z₁.angleDiff z₂ < z₁.angleDiff z₃` on `Circle`. -/
theorem angleDiff_lt_of_isClockwise3 {S : Type w} [TopologicalSpace S]
    {G : Graph α β} {Γ : GraphDrawing G S} {Ω : CyclicPerm α} {C : Set S}
    {φ : Circle ≃ₜ C} (hagree : DrawingAgreesWithOArcHomeo Γ Ω C φ)
    {v₁ v₂ v₃ : α} (hclw : Ω.IsClockwise3 v₁ v₂ v₃)
    {z₁ z₂ z₃ : Circle}
    (hz₁ : (φ z₁).val ∈ graphDrawingVertexSet Γ v₁)
    (hz₂ : (φ z₂).val ∈ graphDrawingVertexSet Γ v₂)
    (hz₃ : (φ z₃).val ∈ graphDrawingVertexSet Γ v₃) :
    z₁.angleDiff z₂ < z₁.angleDiff z₃ :=
  angleDiff_lt_of_isClockwise3_set (ν := graphDrawingVertexSet Γ)
    (fun h h' => h.2.symm.trans h'.2) hagree hclw hz₁ hz₂ hz₃

/-- Under `DrawingAgreesWithOArcHomeo`, `Ω.Crosses v₁ v₃ v₂ v₄` implies `PairsCrossOn C p₁ p₃ p₂ p₄`
for the corresponding vertex points on the boundary curve `C`. -/
theorem pairsCrossOn_of_crosses {S : Type w} [TopologicalSpace S]
    {G : Graph α β} {Γ : GraphDrawing G S} {Ω : CyclicPerm α} {C : Set S}
    {φ : Circle ≃ₜ C} (hagree : DrawingAgreesWithOArcHomeo Γ Ω C φ)
    {v₁ v₃ v₂ v₄ : α} (hcr : Ω.Crosses v₁ v₃ v₂ v₄)
    {p₁ p₃ p₂ p₄ : S}
    (hp₁ : p₁ ∈ graphDrawingVertexSet Γ v₁)
    (hp₃ : p₃ ∈ graphDrawingVertexSet Γ v₃)
    (hp₂ : p₂ ∈ graphDrawingVertexSet Γ v₂)
    (hp₄ : p₄ ∈ graphDrawingVertexSet Γ v₄) :
    PairsCrossOn C p₁ p₃ p₂ p₄ :=
  pairsCrossOn_of_crosses_set (ν := graphDrawingVertexSet Γ)
    (fun h h' => h.2.symm.trans h'.2) (fun h h' => graphDrawingVertexSet_inj Γ h h') hagree hcr
    hp₁ hp₃ hp₂ hp₄

/-- If two subgraphs `P₁, P₂ ≤ G` have intersecting drawing images in `Γ`, they share a vertex. -/
theorem nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' {S : Type w}
    [TopologicalSpace S] {G P₁ P₂ : Graph α β}
    (Γ : GraphDrawing G S) (hP₁ : P₁ ≤ G) (hP₂ : P₂ ≤ G)
    (hne : (graphDrawingSubgraphU Γ P₁ ∩ graphDrawingSubgraphU Γ P₂).Nonempty) :
    (V(P₁) ∩ V(P₂)).Nonempty := by
  obtain ⟨x, hx₁, hx₂⟩ := hne
  rcases hx₁ with hx_vert | hx_edge
  · obtain ⟨v, hv₁, hxv⟩ := mem_iUnion₂.mp hx_vert
    have hvG : v ∈ V(G) := hP₁.vertexSet_mono hv₁
    have hsub : graphDrawingVertexSet Γ v ⊆ graphDrawingSubgraphU Γ P₂ := by
      rw [graphDrawingVertexSet_eq_singleton Γ hvG, hxv.2, singleton_subset_iff]
      exact hx₂
    exact ⟨v, hv₁, mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU Γ hP₂ hvG hsub⟩
  · obtain ⟨e, he₁, hxe⟩ := mem_iUnion₂.mp hx_edge
    obtain ⟨u, w, hl₁⟩ := P₁.exists_isLink_of_mem_edgeSet he₁
    rcases mem_vertexSet_or_of_closure_edge_inter_subgraphU_nonempty Γ hP₂ (hl₁.mono hP₁)
        ⟨x, hxe, hx₂⟩ with hu₂ | hw₂
    · exact ⟨u, hl₁.left_mem, hu₂⟩
    · exact ⟨w, hl₁.right_mem, hw₂⟩

/-- For any walk `W : GraphWalk G u v`, the union of vertex points in `W.support` and closures of
edge drawings in `W.edges` is connected. -/
theorem isConnected_walkDrawingU {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) {u v : α} (W : GraphWalk G u v) :
    IsConnected ((⋃ w ∈ W.support, graphDrawingVertexSet Γ w) ∪
      (⋃ e ∈ W.edges, closure (graphDrawingEdgeSet Γ e))) := by
  induction W with
  | @nil x hx =>
    have heq : (⋃ w ∈ (GraphWalk.nil hx).support, graphDrawingVertexSet Γ w) ∪
        (⋃ e ∈ (GraphWalk.nil hx).edges, closure (graphDrawingEdgeSet Γ e)) =
        {(Γ.iso.vertexEquiv ⟨x, hx⟩).val} := by
      simp [GraphWalk.support, GraphWalk.edges, graphDrawingVertexSet_eq_singleton Γ hx]
    rw [heq]
    exact isConnected_singleton
  | @cons x z y e hl rest ih =>
    let E_cl := closure (graphDrawingEdgeSet Γ e)
    let R_U := (⋃ w ∈ rest.support, graphDrawingVertexSet Γ w) ∪
      (⋃ f ∈ rest.edges, closure (graphDrawingEdgeSet Γ f))
    have heq : (⋃ w ∈ (GraphWalk.cons hl rest).support, graphDrawingVertexSet Γ w) ∪
        (⋃ f ∈ (GraphWalk.cons hl rest).edges, closure (graphDrawingEdgeSet Γ f)) =
        E_cl ∪ R_U := by
      ext pt
      simp only [GraphWalk.support, GraphWalk.edges, List.mem_cons, mem_union, mem_iUnion,
        exists_prop, E_cl, R_U]
      constructor
      · rintro (⟨w, rfl | hw, hpt⟩ | ⟨f, rfl | hf, hpt⟩)
        · exact Or.inl (graphDrawingVertexSet_subset_closure_edge Γ hl hpt)
        · exact Or.inr (Or.inl ⟨w, hw, hpt⟩)
        · exact Or.inl hpt
        · exact Or.inr (Or.inr ⟨f, hf, hpt⟩)
      · rintro (hpt | ⟨w, hw, hpt⟩ | ⟨f, hf, hpt⟩)
        · exact Or.inr ⟨e, Or.inl rfl, hpt⟩
        · exact Or.inl ⟨w, Or.inr hw, hpt⟩
        · exact Or.inr ⟨f, Or.inr hf, hpt⟩
    rw [heq]
    have hE_conn : IsConnected E_cl := by
      dsimp [E_cl]
      rw [graphDrawingEdgeSet_eq Γ hl.edge_mem]
      exact isConnected_closure_edge Γ.drawing (Γ.iso.edgeEquiv ⟨e, hl.edge_mem⟩).property
    obtain ⟨pz, hpz⟩ := graphDrawingVertexSet_nonempty Γ hl.right_mem
    have hpz_E : pz ∈ E_cl := graphDrawingVertexSet_subset_closure_edge Γ hl.symm hpz
    have hpz_R : pz ∈ R_U :=
      Or.inl (mem_iUnion₂.mpr ⟨z, rest.start_mem_support, hpz⟩)
    exact ⟨⟨pz, Or.inl hpz_E⟩, hE_conn.isPreconnected.union pz hpz_E hpz_R ih.isPreconnected⟩

/-- If `P` is a path in `G` with ends `u` and `v` drawn inside a closed disc `D`, then
`graphDrawingSubgraphU Γ P` is compact and connected, and contains vertex points for `u` and `v`. -/
theorem isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {Γ : GraphDrawing G S} {P : Graph α β} {u v : α} {D : Set S}
    (hD : IsClosedDisc D) (hP : IsGraphPathWithEnds G P u v)
    (hU : graphDrawingSubgraphU Γ P ⊆ D) :
    IsCompact (graphDrawingSubgraphU Γ P) ∧ IsConnected (graphDrawingSubgraphU Γ P) ∧
    (∃ p_u ∈ graphDrawingVertexSet Γ u, p_u ∈ graphDrawingSubgraphU Γ P) ∧
    (∃ p_v ∈ graphDrawingVertexSet Γ v, p_v ∈ graphDrawingSubgraphU Γ P) := by
  have huG : u ∈ V(G) := hP.le.vertexSet_mono hP.left_mem
  have hvG : v ∈ V(G) := hP.le.vertexSet_mono hP.right_mem
  obtain ⟨p_u, hp_u⟩ := graphDrawingVertexSet_nonempty Γ huG
  obtain ⟨p_v, hp_v⟩ := graphDrawingVertexSet_nonempty Γ hvG
  have hp_uU : p_u ∈ graphDrawingSubgraphU Γ P :=
    graphDrawingVertexSet_subset_subgraphU_of_mem Γ hP.left_mem hp_u
  have hp_vU : p_v ∈ graphDrawingSubgraphU Γ P :=
    graphDrawingVertexSet_subset_subgraphU_of_mem Γ hP.right_mem hp_v
  obtain ⟨hP_le, W, hW_simple, hVP, hEP⟩ := hP
  obtain ⟨W_G, hs_G, he_G⟩ := exists_walk_up_of_le hP_le W
  have hU_eq : graphDrawingSubgraphU Γ P =
      (⋃ w ∈ W_G.support, graphDrawingVertexSet Γ w) ∪
      (⋃ e ∈ W_G.edges, closure (graphDrawingEdgeSet Γ e)) := by
    simp only [graphDrawingSubgraphU, hs_G, he_G, hVP, hEP, mem_ofPred_eq]
  have hconn : IsConnected (graphDrawingSubgraphU Γ P) := by
    rw [hU_eq]
    exact isConnected_walkDrawingU Γ W_G
  have hclosed : IsClosed (graphDrawingSubgraphU Γ P) := by
    rw [hU_eq]
    refine IsClosed.union ?_ ?_
    · refine W_G.support.finite_toSet.isClosed_biUnion fun w hw => ?_
      have hwG : w ∈ V(G) := W_G.mem_vertexSet_of_mem_support hw
      rw [graphDrawingVertexSet_eq_singleton Γ hwG]
      exact isClosed_singleton
    · exact W_G.edges.finite_toSet.isClosed_biUnion fun e _ => isClosed_closure
  have hcomp : IsCompact (graphDrawingSubgraphU Γ P) :=
    (isCompact_of_isClosedDisc hD).of_isClosed_subset hclosed hU
  exact ⟨hcomp, hconn, ⟨p_u, hp_u, hp_uU⟩, ⟨p_v, hp_v, hp_vU⟩⟩

/-- If `D ⊆ EuclideanPlane` is a closed disc whose boundary `subBd D` agrees with a cyclic order `Ω`
via `φ`, and `P₁, P₂` are paths in `G` with ends `(v₁, v₃)` and `(v₂, v₄)` drawn inside `D` such
that `Ω.Crosses v₁ v₃ v₂ v₄`, then `V(P₁) ∩ V(P₂)` is nonempty. -/
theorem nonempty_inter_of_crosses_in_disc
    {G : Graph α β} {Γ : GraphDrawing G EuclideanPlane} {Ω : CyclicPerm α}
    {D : Set EuclideanPlane} {φ : Circle ≃ₜ subBd D}
    (hD : IsClosedDisc D) (hagree : DrawingAgreesWithOArcHomeo Γ Ω (subBd D) φ)
    {P₁ P₂ : Graph α β} {v₁ v₃ v₂ v₄ : α}
    (hP₁ : IsGraphPathWithEnds G P₁ v₁ v₃) (hP₂ : IsGraphPathWithEnds G P₂ v₂ v₄)
    (hU₁ : graphDrawingSubgraphU Γ P₁ ⊆ D) (hU₂ : graphDrawingSubgraphU Γ P₂ ⊆ D)
    (hcr : Ω.Crosses v₁ v₃ v₂ v₄) :
    (V(P₁) ∩ V(P₂)).Nonempty := by
  obtain ⟨hcomp₁, hconn₁, ⟨p₁, hp₁, hp₁U⟩, ⟨p₃, hp₃, hp₃U⟩⟩ :=
    isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hD hP₁ hU₁
  obtain ⟨hcomp₂, hconn₂, ⟨p₂, hp₂, hp₂U⟩, ⟨p₄, hp₄, hp₄U⟩⟩ :=
    isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hD hP₂ hU₂
  have hcr_bd : PairsCrossOn (discBd D) p₁ p₃ p₂ p₄ := by
    rw [discBd_eq_subBd hD]
    exact pairsCrossOn_of_crosses hagree hcr hp₁ hp₃ hp₂ hp₄
  have hU_inter : (graphDrawingSubgraphU Γ P₁ ∩ graphDrawingSubgraphU Γ P₂).Nonempty :=
    disc_crossing D (graphDrawingSubgraphU Γ P₁) (graphDrawingSubgraphU Γ P₂)
      p₁ p₃ p₂ p₄ hD hU₁ hU₂ hcomp₁ hcomp₂ hconn₁ hconn₂ hp₁U hp₃U hp₂U hp₄U hcr_bd
  exact nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hP₁.le hP₂.le hU_inter

theorem graphDrawingSubgraphU_subset_U' {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ : GraphDrawing G S) (P : Graph α β) :
    graphDrawingSubgraphU Γ P ⊆ Γ.drawing.U := by
  refine union_subset (iUnion₂_subset fun v _ x hx => ?_) (iUnion₂_subset fun e _ => ?_)
  · rcases hx with ⟨hvG, rfl⟩
    exact Γ.drawing.V_subset_U (Γ.iso.vertexEquiv ⟨v, hvG⟩).property
  · by_cases heG : e ∈ E(G)
    · rw [graphDrawingEdgeSet_eq Γ heG]
      exact Γ.drawing.isClosed_U.closure_subset_iff.mpr
        (((Γ.iso.edgeEquiv ⟨e, heG⟩).property.2.1).trans sdiff_subset)
    · have hemp : graphDrawingEdgeSet Γ e = ∅ := by
        ext x; simp [graphDrawingEdgeSet, heG]
      rw [hemp, closure_empty]
      exact empty_subset _

/-- In a rural neighborhood `N`, no two disjoint `N.Ω`-paths in `N.G` can cross on `N.Ω`. -/
theorem not_omegaPathsCross_of_isRural {N : Neighborhood α β} (hrural : N.IsRural)
    {P₁ P₂ : Graph α β} :
    ¬ ({ G := N.G, Ω := N.Ω, finite_V := N.finite_V, finite_E := N.finite_E,
         bar_subset := N.bar_subset } : Society α β).OmegaPathsCross P₁ P₂ := by
  rintro ⟨hdisj, v₁, v₃, v₂, v₄, hP₁, hP₂, hcr⟩
  obtain ⟨Γ, Δ, Δ₀, hΔ, _, hU_sub, _, _, ⟨φ, _, hφ⟩, _⟩ := hrural
  have hU₁ : graphDrawingSubgraphU Γ P₁ ⊆ Δ :=
    (graphDrawingSubgraphU_subset_U' Γ P₁).trans (hU_sub.trans sdiff_subset)
  have hU₂ : graphDrawingSubgraphU Γ P₂ ⊆ Δ :=
    (graphDrawingSubgraphU_subset_U' Γ P₂).trans (hU_sub.trans sdiff_subset)
  obtain ⟨v, hv₁, hv₂⟩ :=
    nonempty_inter_of_crosses_in_disc hΔ hφ hP₁.1 hP₂.1 hU₁ hU₂ hcr
  exact disjoint_left.mp hdisj hv₁ hv₂

/-! ## Restriction of a cyclic permutation and fences -/

namespace CyclicPerm

variable (Ω : CyclicPerm α)

/-- The restriction `Ω | Y` of a cyclic permutation `Ω` to a subset `Y ⊆ Ω.bar`. -/
noncomputable def restrict (Y : Set α) (_hY : Y ⊆ Ω.bar) : CyclicPerm α :=
  (exists_isRestriction Ω Y).choose

theorem isRestriction_restrict {Y : Set α} (hY : Y ⊆ Ω.bar) :
    Ω.IsRestriction Y (Ω.restrict Y hY) := (exists_isRestriction Ω Y).choose_spec

@[simp]
theorem restrict_bar {Y : Set α} (hY : Y ⊆ Ω.bar) :
    (Ω.restrict Y hY).bar = Y := (Ω.isRestriction_restrict hY).1.trans (inter_eq_right.mpr hY)

theorem isClockwise3_restrict_iff {Y : Set α} (hY : Y ⊆ Ω.bar) {v₁ v₂ v₃ : α} :
    (Ω.restrict Y hY).IsClockwise3 v₁ v₂ v₃ ↔
      v₁ ∈ Y ∧ v₂ ∈ Y ∧ v₃ ∈ Y ∧ Ω.IsClockwise3 v₁ v₂ v₃ := by
  rw [(Ω.isRestriction_restrict hY).isClockwise3_iff, Ω.restrict_bar hY]

theorem crosses_restrict_iff {Y : Set α} (hY : Y ⊆ Ω.bar) {v₁ v₂ v₃ v₄ : α} :
    (Ω.restrict Y hY).Crosses v₁ v₂ v₃ v₄ ↔
      v₁ ∈ Y ∧ v₂ ∈ Y ∧ v₃ ∈ Y ∧ v₄ ∈ Y ∧ Ω.Crosses v₁ v₂ v₃ v₄ := by
  rw [(Ω.isRestriction_restrict hY).crosses_iff, Ω.restrict_bar hY]

theorem interval_restrict {Y : Set α} (hY : Y ⊆ Ω.bar) (v₁ v₂ : α) :
    v₁ ∈ Y → v₂ ∈ Y → (Ω.restrict Y hY).interval v₁ v₂ = Ω.interval v₁ v₂ ∩ Y := by
  intro hv₁ hv₂
  have h := (Ω.isRestriction_restrict hY).interval_eq (a := v₁) (b := v₂)
    (by rwa [Ω.restrict_bar hY]) (by rwa [Ω.restrict_bar hY])
  rwa [Ω.restrict_bar hY] at h

/-- For any distinct `u, v ∈ Ω.bar`, `{u} ∪ Ω(v, u)` and `{v} ∪ Ω(u, v)` form a fence of `Ω`. -/
theorem isFence_halfOpen_intervals {u v : α} (hu : u ∈ Ω.bar) (hv : v ∈ Ω.bar) (huv : u ≠ v) :
    Ω.IsFence ({u} ∪ Ω.interval v u) ({v} ∪ Ω.interval u v) := by
  have hA_sub : {u} ∪ Ω.interval v u ⊆ Ω.bar := by
    rintro z (rfl | hz); exacts [hu, Ω.interval_subset_bar v u hz]
  have hB_sub : {v} ∪ Ω.interval u v ⊆ Ω.bar := by
    rintro z (rfl | hz); exacts [hv, Ω.interval_subset_bar u v hz]
  have hdisj : Disjoint ({u} ∪ Ω.interval v u) ({v} ∪ Ω.interval u v) := by
    rw [disjoint_left]; intro z hz₁ hz₂
    rcases hz₁ with hzu | hz₁ <;> rcases hz₂ with hzv | hz₂
    · exact huv (hzu.symm.trans hzv)
    · rw [mem_singleton_iff] at hzu; subst hzu; exact Ω.not_mem_interval_left z v hz₂
    · rw [mem_singleton_iff] at hzv; subst hzv; exact Ω.not_mem_interval_left z u hz₁
    · exact disjoint_left.mp (Ω.disjoint_interval_swap v u) hz₁ hz₂
  have hunion : ({u} ∪ Ω.interval v u) ∪ ({v} ∪ Ω.interval u v) = Ω.bar := by
    ext z; simp only [mem_union, mem_singleton_iff]
    refine ⟨by rintro ((rfl | hz) | (rfl | hz)); exacts [hu, hz.1.1, hv, hz.1.1], fun hz => ?_⟩
    by_cases hzu : z = u
    · exact Or.inl (Or.inl hzu)
    · by_cases hzv : z = v
      · exact Or.inr (Or.inl hzv)
      · exact (Ω.mem_interval_or_interval_swap hv hu hz huv.symm hzv hzu).imp Or.inr Or.inr
  have hf₀ := Ω.isFence_interval_compl hv hu huv.symm
  have hf₁ := Ω.isFence_interval_compl hu hv huv
  refine ⟨hA_sub, hB_sub, hdisj, hunion, ?_⟩
  intro a₁ ha₁ a₂ ha₂ ha12 b₁ hb₁ b₂ hb₂ hb12 hcr
  have ha₁_0 : a₁ ∈ {v, u} ∪ Ω.interval v u := ha₁.elim (fun h => Or.inl (Or.inr h)) Or.inr
  have ha₂_0 : a₂ ∈ {v, u} ∪ Ω.interval v u := ha₂.elim (fun h => Or.inl (Or.inr h)) Or.inr
  have hb₁_1 : b₁ ∈ {u, v} ∪ Ω.interval u v := hb₁.elim (fun h => Or.inl (Or.inr h)) Or.inr
  have hb₂_1 : b₂ ∈ {u, v} ∪ Ω.interval u v := hb₂.elim (fun h => Or.inl (Or.inr h)) Or.inr
  have h_no_cross_uv : ∀ {x y : α}, x ∈ Ω.interval v u → y ∈ Ω.interval u v →
      ¬ Ω.Crosses u x v y := by
    intro x y hx hy hcr_xy
    have hv_ux : v ∈ Ω.interval u x := Ω.mem_interval_rotate_right hx
    have hy_ux : y ∈ Ω.interval u x := Ω.interval_subset_interval_left hv_ux hy
    have hdisj_ux := Ω.disjoint_interval_swap u x
    rcases Ω.crosses_iff_interval.mp hcr_xy with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact disjoint_left.mp hdisj_ux hy_ux h2
    · exact disjoint_left.mp hdisj_ux hv_ux h2
  rcases ha₁ with rfl | ha₁_in <;> rcases ha₂ with rfl | ha₂_in
  · exact ha12 rfl
  · rcases hb₁ with rfl | hb₁_in <;> rcases hb₂ with rfl | hb₂_in
    · exact hb12 rfl
    · exact h_no_cross_uv ha₂_in hb₂_in hcr
    · exact h_no_cross_uv ha₂_in hb₁_in hcr.swap_right
    · exact hf₀.2.2.2.2 a₁ ha₁_0 a₂ ha₂_0 ha12 b₁ hb₁_in b₂ hb₂_in hb12 hcr
  · rcases hb₁ with rfl | hb₁_in <;> rcases hb₂ with rfl | hb₂_in
    · exact hb12 rfl
    · exact h_no_cross_uv ha₁_in hb₂_in hcr.swap_left
    · exact h_no_cross_uv ha₁_in hb₁_in hcr.swap_left.swap_right
    · exact hf₀.2.2.2.2 a₁ ha₁_0 a₂ ha₂_0 ha12 b₁ hb₁_in b₂ hb₂_in hb12 hcr
  · exact hf₁.symm.2.2.2.2 a₁ ha₁_in a₂ ha₂_in ha12 b₁ hb₁_1 b₂ hb₂_1 hb12 hcr

/-- Any fence `(A', B')` of `Ω.restrict Y hY` extends to a fence `(A, B)` of `Ω` with
`A' ⊆ A` and `B' ⊆ B`. -/
theorem exists_isFence_of_restrict {Y : Set α} (hY : Y ⊆ Ω.bar) {A' B' : Set α}
    (hfence' : (Ω.restrict Y hY).IsFence A' B') :
    ∃ A B : Set α, Ω.IsFence A B ∧ A' ⊆ A ∧ B' ⊆ B := by
  let Ω' := Ω.restrict Y hY
  by_cases hA' : A'.Nonempty
  · by_cases hB' : B'.Nonempty
    · have hW' : Y ⊆ Ω'.bar := by rw [Ω.restrict_bar hY]
      have hW'_AB : Y ⊆ A' ∪ B' := by
        have h_eq := hfence'.2.2.2.1; rw [Ω.restrict_bar hY] at h_eq; exact h_eq.symm.subset
      have ha_ne : (A' ∩ Y).Nonempty := by
        have h1 := hfence'.1; rw [Ω.restrict_bar hY] at h1; rwa [inter_eq_left.mpr h1]
      have hb_ne : (B' ∩ Y).Nonempty := by
        have h2 := hfence'.2.1; rw [Ω.restrict_bar hY] at h2; rwa [inter_eq_left.mpr h2]
      obtain ⟨a'_0, ha'_0, b_0, hb_0, hd_ab⟩ :=
        Ω'.exists_empty_interval_AB_of_subset_union hW' hW'_AB ha_ne hb_ne
      obtain ⟨b'_0, hb'_0, a_0, ha_0, hd_ba⟩ :=
        Ω'.exists_empty_interval_AB_of_subset_union hW' (union_comm A' B' ▸ hW'_AB) hb_ne ha_ne
      obtain ⟨hA_sub, hB_sub, _, _, _, _⟩ :=
        Society.four_arc_partition hfence' hW' ha_0 ha'_0 hb_0 hb'_0 hd_ab hd_ba
      have ha'_ne_b' : a'_0 ≠ b'_0 :=
        fun h => disjoint_left.mp hfence'.2.2.1 ha'_0.1 (h ▸ hb'_0.1)
      refine ⟨{a'_0} ∪ Ω.interval b'_0 a'_0, {b'_0} ∪ Ω.interval a'_0 b'_0,
        Ω.isFence_halfOpen_intervals (hY ha'_0.2) (hY hb'_0.2) ha'_ne_b', ?_, ?_⟩
      · intro x hx
        have hxY : x ∈ Y := by have h1 := hfence'.1 hx; rwa [Ω.restrict_bar hY] at h1
        rcases (hA_sub ⟨hx, hxY⟩).1 with rfl | hx_int
        · exact Or.inl rfl
        · rw [Ω.interval_restrict hY b'_0 a'_0 hb'_0.2 ha'_0.2] at hx_int; exact Or.inr hx_int.1
      · intro y hy
        have hyY : y ∈ Y := by have h2 := hfence'.2.1 hy; rwa [Ω.restrict_bar hY] at h2
        rcases (hB_sub ⟨hy, hyY⟩).1 with rfl | hy_int
        · exact Or.inl rfl
        · rw [Ω.interval_restrict hY a'_0 b'_0 ha'_0.2 hb'_0.2] at hy_int; exact Or.inr hy_int.1
    · rw [not_nonempty_iff_eq_empty] at hB'
      have h1 := hfence'.1; rw [Ω.restrict_bar hY] at h1
      refine ⟨Ω.bar, ∅, ⟨Subset.rfl, empty_subset _, disjoint_empty _, union_empty _, ?_⟩,
        h1.trans hY, by rw [hB']⟩
      intro _ _ _ _ _ _ hb₁; exact (notMem_empty _ hb₁).elim
  · rw [not_nonempty_iff_eq_empty] at hA'
    have h2 := hfence'.2.1; rw [Ω.restrict_bar hY] at h2
    refine ⟨∅, Ω.bar, ⟨empty_subset _, Subset.rfl, empty_disjoint _, empty_union _, ?_⟩,
      by rw [hA'], h2.trans hY⟩
    intro _ ha₁; exact (notMem_empty _ ha₁).elim

theorem isFence_inter_restrict {Y : Set α} (hY : Y ⊆ Ω.bar) {A B : Set α}
    (hfence : Ω.IsFence A B) :
    (Ω.restrict Y hY).IsFence (A ∩ Y) (B ∩ Y) := by
  refine ⟨by rw [Ω.restrict_bar hY]; exact inter_subset_right,
    by rw [Ω.restrict_bar hY]; exact inter_subset_right,
    hfence.2.2.1.mono inter_subset_left inter_subset_left, ?_, ?_⟩
  · rw [← union_inter_distrib_right, hfence.2.2.2.1, Ω.restrict_bar hY, inter_eq_right.mpr hY]
  · intro a₁ ha₁ a₂ ha₂ ha12 b₁ hb₁ b₂ hb₂ hb12 hcr
    exact hfence.2.2.2.2 a₁ ha₁.1 a₂ ha₂.1 ha12 b₁ hb₁.1 b₂ hb₂.1 hb12
      ((Ω.crosses_restrict_iff hY).mp hcr).2.2.2.2

end CyclicPerm

namespace Society

variable (S : Society α β)

/-- The society `(S.G, S.Ω | Y)` obtained by restricting `S.Ω` to `Y ⊆ S.Ω.bar`. -/
noncomputable def restrictOmega (Y : Set α) (hY : Y ⊆ S.Ω.bar) : Society α β where
  G := S.G
  Ω := S.Ω.restrict Y hY
  finite_V := S.finite_V
  finite_E := S.finite_E
  bar_subset := by rw [S.Ω.restrict_bar hY]; exact hY.trans S.bar_subset

@[simp]
theorem restrictOmega_G (Y : Set α) (hY : Y ⊆ S.Ω.bar) :
    (S.restrictOmega Y hY).G = S.G := rfl

@[simp]
theorem restrictOmega_Ω (Y : Set α) (hY : Y ⊆ S.Ω.bar) :
    (S.restrictOmega Y hY).Ω = S.Ω.restrict Y hY := rfl

theorem isOmegaPathWithEnds_restrictOmega_iff {Y : Set α} (hY : Y ⊆ S.Ω.bar)
    {P : Graph α β} {a b : α} :
    (S.restrictOmega Y hY).IsOmegaPathWithEnds P a b ↔
      S.IsOmegaPathWithEnds P a b ∧ a ∈ Y ∧ b ∈ Y := by
  simp only [IsOmegaPathWithEnds, restrictOmega_G, restrictOmega_Ω, CyclicPerm.restrict_bar]
  exact ⟨fun ⟨h1, h2, ha, hb⟩ => ⟨⟨h1, h2, hY ha, hY hb⟩, ha, hb⟩,
    fun ⟨⟨h1, h2, _, _⟩, ha, hb⟩ => ⟨h1, h2, ha, hb⟩⟩

theorem transactionEnds_restrictOmega_eq {Y : Set α} (hY : Y ⊆ S.Ω.bar)
    {P_set : Set (Graph α β)} (hends : S.transactionEnds P_set ⊆ Y) :
    (S.restrictOmega Y hY).transactionEnds P_set = S.transactionEnds P_set := by
  ext v; simp only [transactionEnds, mem_ofPred_eq, isOmegaPathWithEnds_restrictOmega_iff]
  exact ⟨fun ⟨P, hP, b, hP_ends, _, _⟩ => ⟨P, hP, b, hP_ends⟩,
    fun ⟨P, hP, b, hP_ends⟩ => ⟨P, hP, b, hP_ends,
      hends (hP_ends.mem_transactionEnds_left S hP),
      hends (hP_ends.mem_transactionEnds_right S hP)⟩⟩

/-- `P_set` is a crooked transaction in `(S.G, S.Ω | Y)` if and only if `P_set` is a crooked
transaction in `(S.G, S.Ω)` and `V(P_set) ⊆ Y`. -/
theorem isCrookedTransaction_restrictOmega_iff {Y : Set α} (hY : Y ⊆ S.Ω.bar)
    {P_set : Set (Graph α β)} :
    (S.restrictOmega Y hY).IsCrookedTransaction P_set ↔
      S.IsCrookedTransaction P_set ∧ S.transactionEnds P_set ⊆ Y := by
  let S' := S.restrictOmega Y hY
  constructor
  · rintro ⟨⟨A', B', hfence'⟩, hnot_per'⟩
    obtain ⟨A, B, hfence, hA', hB'⟩ := S.Ω.exists_isFence_of_restrict hY hfence'.2.1
    have hends_Y : S.transactionEnds P_set ⊆ Y := by
      rintro v ⟨P, hP, b, hP_ends⟩
      obtain ⟨a₀, _, b₀, _, hP_ends'⟩ := hfence'.2.2 P hP
      rw [S.isOmegaPathWithEnds_restrictOmega_iff hY] at hP_ends'
      rcases hP_ends.ends_eq S hP_ends'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hP_ends'.2.1
      · exact hP_ends'.2.2
    have htr_S : S.IsFenceFor P_set A B := by
      refine ⟨⟨fun P hP => ?_, hfence'.1.2⟩, hfence, fun P hP => ?_⟩
      · obtain ⟨a, _, b, _, hP_e⟩ := hfence'.2.2 P hP
        exact ⟨a, b, ((S.isOmegaPathWithEnds_restrictOmega_iff hY).mp hP_e).1⟩
      · obtain ⟨a, ha, b, hb, hP_e⟩ := hfence'.2.2 P hP
        exact ⟨a, hA' ha, b, hB' hb, ((S.isOmegaPathWithEnds_restrictOmega_iff hY).mp hP_e).1⟩
    refine ⟨⟨⟨A, B, htr_S⟩, ?_⟩, hends_Y⟩
    intro P hP ⟨_, a, b, hP_ends, hdisj⟩
    have haY : a ∈ Y := hends_Y (hP_ends.mem_transactionEnds_left S hP)
    have hbY : b ∈ Y := hends_Y (hP_ends.mem_transactionEnds_right S hP)
    have hP_ends' : S'.IsOmegaPathWithEnds P a b :=
      (S.isOmegaPathWithEnds_restrictOmega_iff hY).mpr ⟨hP_ends, haY, hbY⟩
    have hW_eq : S'.transactionEnds P_set = S.transactionEnds P_set :=
      S.transactionEnds_restrictOmega_eq hY hends_Y
    apply hnot_per' P hP ⟨hP, a, b, hP_ends', ?_⟩
    change Disjoint ((S.Ω.restrict Y hY).interval a b) (S'.transactionEnds P_set) ∨
      Disjoint ((S.Ω.restrict Y hY).interval b a) (S'.transactionEnds P_set)
    rw [hW_eq, S.Ω.interval_restrict hY a b haY hbY, S.Ω.interval_restrict hY b a hbY haY]
    exact hdisj.imp (fun hd => hd.mono_left inter_subset_left)
      (fun hd => hd.mono_left inter_subset_left)
  · rintro ⟨⟨⟨A, B, hfence⟩, hnot_per⟩, hends_Y⟩
    have hW_eq : S'.transactionEnds P_set = S.transactionEnds P_set :=
      S.transactionEnds_restrictOmega_eq hY hends_Y
    refine ⟨⟨A ∩ Y, B ∩ Y, ⟨fun P hP => ?_, hfence.1.2⟩,
      S.Ω.isFence_inter_restrict hY hfence.2.1, fun P hP => ?_⟩, ?_⟩
    · obtain ⟨a, _, b, _, hP_e⟩ := hfence.2.2 P hP
      exact ⟨a, b, (S.isOmegaPathWithEnds_restrictOmega_iff hY).mpr
        ⟨hP_e, hends_Y (hP_e.mem_transactionEnds_left S hP),
          hends_Y (hP_e.mem_transactionEnds_right S hP)⟩⟩
    · obtain ⟨a, ha, b, hb, hP_e⟩ := hfence.2.2 P hP
      have haY : a ∈ Y := hends_Y (hP_e.mem_transactionEnds_left S hP)
      have hbY : b ∈ Y := hends_Y (hP_e.mem_transactionEnds_right S hP)
      exact ⟨a, ⟨ha, haY⟩, b, ⟨hb, hbY⟩,
        (S.isOmegaPathWithEnds_restrictOmega_iff hY).mpr ⟨hP_e, haY, hbY⟩⟩
    · intro P hP ⟨_, a, b, hP_ends', hdisj'⟩
      obtain ⟨hP_ends, haY, hbY⟩ := (S.isOmegaPathWithEnds_restrictOmega_iff hY).mp hP_ends'
      change Disjoint ((S.Ω.restrict Y hY).interval a b) (S'.transactionEnds P_set) ∨
        Disjoint ((S.Ω.restrict Y hY).interval b a) (S'.transactionEnds P_set) at hdisj'
      rw [hW_eq, S.Ω.interval_restrict hY a b haY hbY,
        S.Ω.interval_restrict hY b a hbY haY] at hdisj'
      apply hnot_per P hP ⟨hP, a, b, hP_ends, ?_⟩
      rcases hdisj' with hd | hd
      · exact Or.inl (disjoint_left.mpr fun z hz hzW => disjoint_left.mp hd ⟨hz, hends_Y hzW⟩ hzW)
      · exact Or.inr (disjoint_left.mpr fun z hz hzW => disjoint_left.mp hd ⟨hz, hends_Y hzW⟩ hzW)

/-- Transferring a crooked transaction between societies with the same cyclic permutation. -/
theorem isCrookedTransaction_of_omega_eq {S₁ S₂ : Society α β} {P_set : Set (Graph α β)}
    (hΩ : S₁.Ω = S₂.Ω) (hP₁ : ∀ P ∈ P_set, P ≤ S₁.G) (hP₂ : ∀ P ∈ P_set, P ≤ S₂.G)
    (hcr : S₁.IsCrookedTransaction P_set) : S₂.IsCrookedTransaction P_set := by
  obtain ⟨A, B, hfence⟩ := hcr.1
  have hends_iff : ∀ P ∈ P_set, ∀ a b : α,
      S₂.IsOmegaPathWithEnds P a b ↔ S₁.IsOmegaPathWithEnds P a b := fun P hP a b => by
    simp only [IsOmegaPathWithEnds, hΩ]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hP₁ P hP, h1.2⟩, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hP₂ P hP, h1.2⟩, h2⟩⟩
  have hW_eq : S₂.transactionEnds P_set = S₁.transactionEnds P_set := by
    ext z; simp only [transactionEnds, mem_ofPred_eq]
    exact ⟨fun ⟨P, hP, b, h⟩ => ⟨P, hP, b, (hends_iff P hP z b).mp h⟩,
      fun ⟨P, hP, b, h⟩ => ⟨P, hP, b, (hends_iff P hP z b).mpr h⟩⟩
  refine ⟨⟨A, B, ⟨fun P hP => ?_, hfence.1.2⟩, hΩ ▸ hfence.2.1, fun P hP => ?_⟩, ?_⟩
  · obtain ⟨a, _, b, _, h⟩ := hfence.2.2 P hP; exact ⟨a, b, (hends_iff P hP a b).mpr h⟩
  · obtain ⟨a, ha, b, hb, h⟩ := hfence.2.2 P hP; exact ⟨a, ha, b, hb, (hends_iff P hP a b).mpr h⟩
  · intro P hP ⟨_, a, b, hP_e, hdisj⟩
    rw [hW_eq, ← hΩ] at hdisj
    exact hcr.2 P hP ⟨hP, a, b, (hends_iff P hP a b).mp hP_e, hdisj⟩

end Society

/-! ## Subgraph helpers for rural neighborhoods -/

/-- Every vertex of a path `Q` with distinct ends `x ≠ y` is incident to some edge of `Q`. -/
theorem IsGraphPathWithEnds.exists_inc_of_mem_of_ne {G Q : Graph α β} {x y v : α}
    (hQ : IsGraphPathWithEnds G Q x y) (hxy : x ≠ y) (hv : v ∈ V(Q)) :
    ∃ e ∈ E(Q), Q.Inc e v := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hp₁, hp₂, _, _, _⟩ := hQ.exists_split_at hv
  by_cases hvx : v = x
  · subst hvx; obtain ⟨e, he₂, hinc₂⟩ := hp₂.exists_inc_left_of_ne hxy
    exact ⟨e, hQ₂.edgeSet_mono he₂, hinc₂.mono hQ₂⟩
  · obtain ⟨e, he₁, hinc₁⟩ := hp₁.symm.exists_inc_left_of_ne hvx
    exact ⟨e, hQ₁.edgeSet_mono he₁, hinc₁.mono hQ₁⟩

/-- The single-vertex edgeless subgraph of `G` on `{v}`. -/
def section9SingleVertex (G : Graph α β) (v : α) : Graph α β :=
  (G.induce {v}).restrict ∅

@[simp]
theorem vertexSet_section9SingleVertex (G : Graph α β) (v : α) :
    V(section9SingleVertex G v) = {v} := rfl

@[simp]
theorem edgeSet_section9SingleVertex (G : Graph α β) (v : α) :
    E(section9SingleVertex G v) = ∅ := by simp [section9SingleVertex]

theorem section9SingleVertex_le {G : Graph α β} {v : α} (hv : v ∈ V(G)) :
    section9SingleVertex G v ≤ G :=
  restrict_le.trans (G.induce_le (singleton_subset_iff.mpr hv))

theorem isGraphPathWithEnds_section9SingleVertex {G : Graph α β} {v : α} (hv : v ∈ V(G)) :
    IsGraphPathWithEnds G (section9SingleVertex G v) v v := by
  let Q := section9SingleVertex G v
  have hvQ : v ∈ V(Q) := by simp [Q]
  exact ⟨section9SingleVertex_le hv, GraphWalk.nil hvQ,
    by simp [GraphWalk.IsSimple, GraphWalk.support],
    by ext x; simp [GraphWalk.support], by ext e; simp [GraphWalk.edges]⟩

/-- Deleting a single edge `e` from `G` while keeping all vertices. -/
def section9DeleteEdge (G : Graph α β) (e : β) : Graph α β :=
  G.restrict (E(G) \ {e})

@[simp]
theorem vertexSet_section9DeleteEdge (G : Graph α β) (e : β) :
    V(section9DeleteEdge G e) = V(G) := rfl

@[simp]
theorem edgeSet_section9DeleteEdge (G : Graph α β) (e : β) :
    E(section9DeleteEdge G e) = E(G) \ {e} := by
  unfold section9DeleteEdge; rw [edgeSet_restrict, inter_eq_right]; exact sdiff_subset

theorem section9DeleteEdge_le (G : Graph α β) (e : β) :
    section9DeleteEdge G e ≤ G := restrict_le

/-- Deleting an edge from a rural neighborhood preserves `IsRural`
(Graph Minors IX, Section 9, Claim (3), page 62). -/
theorem rural_deleteEdge (N : Neighborhood α β) (hrural : N.IsRural) (e : β) :
    (Neighborhood.mk (section9DeleteEdge N.G e) N.Ω N.Ω₀
      N.finite_V (N.finite_E.subset (section9DeleteEdge_le N.G e).edgeSet_mono)
      N.bar_subset N.bar₀_subset).IsRural :=
  hrural.ofSubgraph (section9DeleteEdge_le N.G e)
    (by rw [vertexSet_section9DeleteEdge, inter_eq_left.mpr N.bar_subset])
    (fun _ _ _ h => h)
    (by rw [vertexSet_section9DeleteEdge, inter_eq_left.mpr N.bar₀_subset])
    (fun _ _ _ h => h)

/-- Deleting an isolated vertex `v ∉ N.Ω₀.bar` (while restricting `N.Ω` to `N.Ω.bar \ {v}`)
from a rural neighborhood preserves `IsRural`
(Graph Minors IX, Section 9, Claim (3), page 62). -/
theorem rural_deleteIsolatedVertex (N : Neighborhood α β) (hrural : N.IsRural) {v : α}
    (hv₀ : v ∉ N.Ω₀.bar) :
    (Neighborhood.mk (deleteVertices N.G {v})
      (N.Ω.restrict (N.Ω.bar \ {v}) sdiff_subset) N.Ω₀
      (N.finite_V.subset (deleteVertices_le N.G {v}).vertexSet_mono)
      (N.finite_E.subset (deleteVertices_le N.G {v}).edgeSet_mono)
      (by rw [N.Ω.restrict_bar sdiff_subset]; exact fun z hz => ⟨N.bar_subset hz.1, hz.2⟩)
      (fun z hz => ⟨N.bar₀_subset hz, fun hzv => hv₀ (hzv ▸ hz)⟩)).IsRural :=
  hrural.ofSubgraph (deleteVertices_le N.G {v})
    (by
      change (N.Ω.restrict (N.Ω.bar \ {v}) sdiff_subset).bar = N.Ω.bar ∩ V(deleteVertices N.G {v})
      rw [N.Ω.restrict_bar sdiff_subset, vertexSet_deleteVertices]
      ext z; exact ⟨fun ⟨hz, hzv⟩ => ⟨hz, N.bar_subset hz, hzv⟩, fun ⟨hz, _, hzv⟩ => ⟨hz, hzv⟩⟩)
    (fun v₁ v₂ v₃ h => ((N.Ω.isClockwise3_restrict_iff sdiff_subset).mp h).2.2.2)
    (by
      change N.Ω₀.bar = N.Ω₀.bar ∩ V(deleteVertices N.G {v})
      rw [vertexSet_deleteVertices]
      ext z; exact ⟨fun hz => ⟨hz, N.bar₀_subset hz, fun hzv => hv₀ (hzv ▸ hz)⟩, fun ⟨hz, _⟩ => hz⟩)
    (fun _ _ _ h => h)

/-! ## Section 9 configurations and minimum weight -/

/-- `(N, S_comp, P_set)` is a Section 9 configuration for `(S, p)` if `N` is a rural neighborhood,
`S_comp` is the composition of `S` with `N`, and `P_set` is a crooked transaction in `S_comp` of
cardinality `≥ p` (Graph Minors IX, Section 9, (1), page 62). -/
def IsSection9Config (S : Society α β) (p : ℕ)
    (N : Neighborhood α β) (S_comp : Society α β) (P_set : Set (Graph α β)) : Prop :=
  S_comp.IsComposition S N ∧ N.IsRural ∧ S_comp.IsCrookedTransaction P_set ∧ p ≤ P_set.ncard

/-- Twice the objective `|V(G₁)| + |E(G₁)| + |E(⋃ P_set)| - (1/2)|Ω̄₁|` from (2) on page 62. -/
noncomputable def section9Weight (N : Neighborhood α β) (S_comp : Society α β)
    (P_set : Set (Graph α β)) : ℕ :=
  2 * V(N.G).ncard - N.Ω.bar.ncard +
    2 * (E(N.G).ncard + E(S_comp.transactionUnion P_set).ncard)

/-- `(N, S_comp, P_set)` satisfies (1) and (2) of the proof of (9.1) (page 62): it is a Section 9
configuration minimizing `section9Weight`. -/
def IsMinSection9Config (S : Society α β) (p : ℕ)
    (N : Neighborhood α β) (S_comp : Society α β) (P_set : Set (Graph α β)) : Prop :=
  IsSection9Config S p N S_comp P_set ∧
    ∀ (N' : Neighborhood α β) (S_comp' : Society α β) (P_set' : Set (Graph α β)),
      IsSection9Config S p N' S_comp' P_set' →
      section9Weight N S_comp P_set ≤ section9Weight N' S_comp' P_set'

/-- If there is a Section 9 configuration for `(S, p)`, then there is one of minimum weight. -/
theorem exists_isMinSection9Config (S : Society α β) (p : ℕ)
    (hex : ∃ (N : Neighborhood α β) (S_comp : Society α β) (P_set : Set (Graph α β)),
      IsSection9Config S p N S_comp P_set) :
    ∃ (N : Neighborhood α β) (S_comp : Society α β) (P_set : Set (Graph α β)),
      IsMinSection9Config S p N S_comp P_set := by
  rcases hex with ⟨N₀, S₀, P₀, h₀⟩
  have hex_w : ∃ w : ℕ, ∃ (N : Neighborhood α β) (S_comp : Society α β) (P_set : Set (Graph α β)),
      IsSection9Config S p N S_comp P_set ∧ section9Weight N S_comp P_set = w :=
    ⟨section9Weight N₀ S₀ P₀, N₀, S₀, P₀, h₀, rfl⟩
  classical
  obtain ⟨N, S_comp, P_set, hcfg, hw⟩ := Nat.find_spec hex_w
  refine ⟨N, S_comp, P_set, hcfg, fun N' S_comp' P_set' hcfg' => ?_⟩
  rw [hw]; exact Nat.find_min' hex_w ⟨N', S_comp', P_set', hcfg', rfl⟩

/-! ## Proof of Claim (3) (page 62) -/

/-- **Graph Minors IX, (9.1), Claim (3)** (page 62):
"Every edge of $G_1$ is an edge of $\bigcup \mathscr{P}$, and every vertex of $G_1$ not in $V(G)$
is a vertex of $\bigcup \mathscr{P}$." -/
theorem lemma_9_1_claim_3
    {S : Society α β} {p : ℕ}
    {N : Neighborhood α β} {S_comp : Society α β} {P_set : Set (Graph α β)}
    (hmin : IsMinSection9Config S p N S_comp P_set) :
    E(N.G) ⊆ E(S_comp.transactionUnion P_set) ∧
      V(N.G) \ V(S.G) ⊆ V(S_comp.transactionUnion P_set) := by
  rcases hmin with ⟨⟨hcomp, hrural, hcrooked, hcard⟩, hle_weight⟩
  obtain ⟨A, B, hfence⟩ := hcrooked.1
  have hP_le : ∀ P ∈ P_set, P ≤ S_comp.G := fun P hP => by
    obtain ⟨_, _, h⟩ := hfence.1.1 P hP; exact h.1.le
  have hEN_sub : E(N.G) ⊆ E(S_comp.transactionUnion P_set) := by
    intro e heN; by_contra he_not_U
    have he_not_S : e ∉ E(S.G) := fun heS => disjoint_right.mp hcomp.1.1.2.2.2.2 heN heS
    let G₁' := section9DeleteEdge N.G e
    let G_comp' := section9DeleteEdge S_comp.G e
    let N' : Neighborhood α β :=
      ⟨G₁', N.Ω, N.Ω₀, N.finite_V,
        N.finite_E.subset (section9DeleteEdge_le N.G e).edgeSet_mono,
        N.bar_subset, N.bar₀_subset⟩
    let S_comp' : Society α β :=
      ⟨G_comp', S_comp.Ω, S_comp.finite_V,
        S_comp.finite_E.subset (section9DeleteEdge_le S_comp.G e).edgeSet_mono,
        S_comp.bar_subset⟩
    have hcomp' : S_comp'.IsComposition S N' := by
      refine ⟨⟨⟨?_, ?_, hcomp.1.1.2.2.1, ?_, ?_⟩, hcomp.1.2⟩, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2⟩
      · rw [(Compatible.of_le_le hcomp.1.1.1 (section9DeleteEdge_le S_comp.G e)).le_iff,
          edgeSet_section9DeleteEdge]
        exact ⟨hcomp.1.1.1.vertexSet_mono, fun f hf => ⟨hcomp.1.1.1.edgeSet_mono hf,
          fun hfe => he_not_S (hfe ▸ hf)⟩⟩
      · rw [(Compatible.of_le_le ((section9DeleteEdge_le N.G e).trans hcomp.1.1.2.1)
          (section9DeleteEdge_le S_comp.G e)).le_iff,
          edgeSet_section9DeleteEdge, edgeSet_section9DeleteEdge]
        exact ⟨hcomp.1.1.2.1.vertexSet_mono,
          fun f hf => ⟨hcomp.1.1.2.1.edgeSet_mono hf.1, hf.2⟩⟩
      · simp only [S_comp', N', G_comp', G₁', edgeSet_section9DeleteEdge]
        ext f; simp only [mem_union, mem_sdiff, mem_singleton_iff]
        refine ⟨?_, fun ⟨hf_comp, hfe⟩ => by
          rw [← hcomp.1.1.2.2.2.1] at hf_comp; exact hf_comp.imp id (fun hfN => ⟨hfN, hfe⟩)⟩
        rintro (hfS | ⟨hfN, hfe⟩)
        · exact ⟨hcomp.1.1.1.edgeSet_mono hfS, fun hfe => he_not_S (hfe ▸ hfS)⟩
        · exact ⟨hcomp.1.1.2.1.edgeSet_mono hfN, hfe⟩
      · exact hcomp.1.1.2.2.2.2.mono_right (section9DeleteEdge_le N.G e).edgeSet_mono
    have hP_le' : ∀ P ∈ P_set, P ≤ S_comp'.G := by
      intro P hP
      rw [(Compatible.of_le_le (hP_le P hP) (section9DeleteEdge_le S_comp.G e)).le_iff,
        edgeSet_section9DeleteEdge]
      refine ⟨(hP_le P hP).vertexSet_mono, fun f hf => ⟨(hP_le P hP).edgeSet_mono hf, ?_⟩⟩
      intro hfe; apply he_not_U
      rw [Society.transactionUnion, edgeSet_subgraphSUnion hP_le, mem_iUnion₂]
      exact ⟨P, hP, hfe ▸ hf⟩
    have hcrooked' : S_comp'.IsCrookedTransaction P_set :=
      S_comp.isCrookedTransaction_of_omega_eq rfl hP_le hP_le' hcrooked
    have hEU_eq : E(S_comp'.transactionUnion P_set) = E(S_comp.transactionUnion P_set) := by
      rw [Society.transactionUnion, Society.transactionUnion,
        edgeSet_subgraphSUnion hP_le', edgeSet_subgraphSUnion hP_le]
    have hEN_lt : E(N'.G).ncard < E(N.G).ncard := by
      change E(section9DeleteEdge N.G e).ncard < E(N.G).ncard
      rw [edgeSet_section9DeleteEdge, ncard_sdiff_singleton_of_mem heN]
      have : 0 < E(N.G).ncard := (ncard_pos N.finite_E).mpr ⟨e, heN⟩
      omega
    have hw_le := hle_weight N' S_comp' P_set ⟨hcomp', rural_deleteEdge N hrural e, hcrooked',
        hcard⟩
    unfold section9Weight at hw_le
    change 2 * V(N.G).ncard - N.Ω.bar.ncard +
      2 * (E(N.G).ncard + E(S_comp.transactionUnion P_set).ncard) ≤
      2 * V(N.G).ncard - N.Ω.bar.ncard +
      2 * (E(N'.G).ncard + E(S_comp'.transactionUnion P_set).ncard) at hw_le
    rw [hEU_eq] at hw_le; omega
  refine ⟨hEN_sub, fun v ⟨hvN, hv_not_S⟩ => ?_⟩
  by_contra hv_not_U
  have hiso_N : ∀ e : β, ¬ N.G.Inc e v := by
    intro e hinc
    have heU : e ∈ E(S_comp.transactionUnion P_set) := hEN_sub hinc.edge_mem
    have hinc_comp : S_comp.G.Inc e v := hinc.mono hcomp.1.1.2.1
    rw [Society.transactionUnion, edgeSet_subgraphSUnion hP_le, mem_iUnion₂] at heU
    rcases heU with ⟨P, hP, heP⟩
    obtain ⟨x, y, hxyP⟩ := P.exists_isLink_of_mem_edgeSet heP
    rcases hinc_comp with ⟨w, hvw_comp⟩
    rcases hvw_comp.left_eq_or_eq (hxyP.mono (hP_le P hP)) with rfl | rfl
    · exact hv_not_U (mem_iUnion₂.mpr ⟨P, hP, hxyP.left_mem⟩)
    · exact hv_not_U (mem_iUnion₂.mpr ⟨P, hP, hxyP.right_mem⟩)
  have hiso_comp : ∀ e : β, ¬ S_comp.G.Inc e v := by
    intro e ⟨w, hvw⟩
    have he_comp : e ∈ E(S_comp.G) := hvw.edge_mem
    rw [← hcomp.1.1.2.2.2.1] at he_comp
    rcases he_comp with heS | heN
    · obtain ⟨x, y, hxyS⟩ := S.G.exists_isLink_of_mem_edgeSet heS
      rcases hvw.left_eq_or_eq (hxyS.mono hcomp.1.1.1) with rfl | rfl
      · exact hv_not_S hxyS.left_mem
      · exact hv_not_S hxyS.right_mem
    · obtain ⟨x, y, hxyN⟩ := N.G.exists_isLink_of_mem_edgeSet heN
      rcases hvw.left_eq_or_eq (hxyN.mono hcomp.1.1.2.1) with rfl | rfl
      · exact hiso_N e hxyN.inc_left
      · exact hiso_N e hxyN.inc_right
  have hv_not_Ω₀ : v ∉ N.Ω₀.bar := by
    intro hv₀
    have hv_in : v ∈ V(S.G) ∩ V(N.G) := by rw [← hcomp.2.2.2, ← hcomp.2.2.1]; exact hv₀
    exact hv_not_S hv_in.1
  let Y := N.Ω.bar \ {v}
  have hY_bar : Y ⊆ N.Ω.bar := sdiff_subset
  have hY_comp : Y ⊆ S_comp.Ω.bar := hcomp.2.1 ▸ hY_bar
  let G₁' := deleteVertices N.G {v}
  let G_comp' := deleteVertices S_comp.G {v}
  have hY_VN' : (N.Ω.restrict Y hY_bar).bar ⊆ V(G₁') := by
    rw [N.Ω.restrict_bar hY_bar]; exact fun z hz => ⟨N.bar_subset hz.1, hz.2⟩
  have hΩ₀_VN' : N.Ω₀.bar ⊆ V(G₁') :=
    fun z hz => ⟨N.bar₀_subset hz, fun hzv => hv_not_Ω₀ (hzv ▸ hz)⟩
  let N' : Neighborhood α β :=
    ⟨G₁', N.Ω.restrict Y hY_bar, N.Ω₀,
      N.finite_V.subset (deleteVertices_le N.G {v}).vertexSet_mono,
      N.finite_E.subset (deleteVertices_le N.G {v}).edgeSet_mono,
      hY_VN', hΩ₀_VN'⟩
  have hΩ'_Vcomp' : (S_comp.Ω.restrict Y hY_comp).bar ⊆ V(G_comp') := by
    rw [S_comp.Ω.restrict_bar hY_comp]; exact fun z hz => ⟨S_comp.bar_subset (hY_comp hz), hz.2⟩
  let S_comp' : Society α β :=
    ⟨G_comp', S_comp.Ω.restrict Y hY_comp,
      S_comp.finite_V.subset (deleteVertices_le S_comp.G {v}).vertexSet_mono,
      S_comp.finite_E.subset (deleteVertices_le S_comp.G {v}).edgeSet_mono,
      hΩ'_Vcomp'⟩
  have hEN'_eq : E(G₁') = E(N.G) := by
    ext e; simp only [G₁', deleteVertices, edgeSet_induce, mem_ofPred_eq, mem_sdiff,
        mem_singleton_iff]
    refine ⟨fun ⟨x, y, hxy, _, _⟩ => hxy.edge_mem, fun he => ?_⟩
    obtain ⟨x, y, hxy⟩ := N.G.exists_isLink_of_mem_edgeSet he
    exact ⟨x, y, hxy, ⟨hxy.left_mem, fun hxv => hiso_N e (hxv ▸ hxy.inc_left)⟩,
      ⟨hxy.right_mem, fun hyv => hiso_N e (hyv ▸ hxy.inc_right)⟩⟩
  have hEcomp'_eq : E(G_comp') = E(S_comp.G) := by
    ext e; simp only [G_comp', deleteVertices, edgeSet_induce, mem_ofPred_eq, mem_sdiff,
        mem_singleton_iff]
    refine ⟨fun ⟨x, y, hxy, _, _⟩ => hxy.edge_mem, fun he => ?_⟩
    obtain ⟨x, y, hxy⟩ := S_comp.G.exists_isLink_of_mem_edgeSet he
    exact ⟨x, y, hxy, ⟨hxy.left_mem, fun hxv => hiso_comp e (hxv ▸ hxy.inc_left)⟩,
      ⟨hxy.right_mem, fun hyv => hiso_comp e (hyv ▸ hxy.inc_right)⟩⟩
  have hcomp' : S_comp'.IsComposition S N' := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, hcomp.2.2.1, ?_⟩
    · rw [(Compatible.of_le_le hcomp.1.1.1 (deleteVertices_le S_comp.G {v})).le_iff]
      exact ⟨fun z hz => ⟨hcomp.1.1.1.vertexSet_mono hz, fun hzv => hv_not_S (hzv ▸ hz)⟩,
        hEcomp'_eq.symm ▸ hcomp.1.1.1.edgeSet_mono⟩
    · rw [(Compatible.of_le_le ((deleteVertices_le N.G {v}).trans hcomp.1.1.2.1)
        (deleteVertices_le S_comp.G {v})).le_iff]
      exact ⟨fun z hz => ⟨hcomp.1.1.2.1.vertexSet_mono hz.1, hz.2⟩,
        hEcomp'_eq.symm ▸ hEN'_eq.symm ▸ hcomp.1.1.2.1.edgeSet_mono⟩
    · ext z; change z ∈ V(S.G) ∪ (V(N.G) \ {v}) ↔ z ∈ V(S_comp.G) \ {v}
      simp only [mem_union, mem_sdiff, mem_singleton_iff]
      refine ⟨?_, fun ⟨hz_comp, hzv⟩ => by
        rw [← hcomp.1.1.2.2.1] at hz_comp; exact hz_comp.imp id (fun hzN => ⟨hzN, hzv⟩)⟩
      rintro (hzS | ⟨hzN, hzv⟩)
      · exact ⟨hcomp.1.1.1.vertexSet_mono hzS, fun hzv => hv_not_S (hzv ▸ hzS)⟩
      · exact ⟨hcomp.1.1.2.1.vertexSet_mono hzN, hzv⟩
    · rw [hEN'_eq, hEcomp'_eq]; exact hcomp.1.1.2.2.2.1
    · rw [hEN'_eq]; exact hcomp.1.1.2.2.2.2
    · change (S_comp.Ω.restrict Y hY_comp).bar ⊆ V(G₁')
      rw [S_comp.Ω.restrict_bar hY_comp, ← N.Ω.restrict_bar hY_bar]; exact hY_VN'
    · change N.Ω.restrict Y hY_bar = S_comp.Ω.restrict Y hY_comp; simp_rw [← hcomp.2.1]
    · ext z; change z ∈ S.Ω.bar ↔ z ∈ V(S.G) ∧ (z ∈ V(N.G) ∧ z ≠ v)
      rw [hcomp.2.2.2, mem_inter_iff]
      exact ⟨fun ⟨hzS, hzN⟩ => ⟨hzS, hzN, fun hzv => hv_not_S (hzv ▸ hzS)⟩,
        fun ⟨hzS, hzN, _⟩ => ⟨hzS, hzN⟩⟩
  have hP_le' : ∀ P ∈ P_set, P ≤ S_comp'.G := by
    intro P hP
    rw [(Compatible.of_le_le (hP_le P hP) (deleteVertices_le S_comp.G {v})).le_iff]
    exact ⟨fun z hz => ⟨(hP_le P hP).vertexSet_mono hz,
      fun hzv => hv_not_U (mem_iUnion₂.mpr ⟨P, hP, hzv ▸ hz⟩)⟩,
      hEcomp'_eq.symm ▸ (hP_le P hP).edgeSet_mono⟩
  have hends_Y : S_comp.transactionEnds P_set ⊆ Y := by
    rintro z ⟨P, hP, b, hP_e⟩
    exact ⟨hcomp.2.1 ▸ hP_e.2.2.1,
      fun hzv => hv_not_U (mem_iUnion₂.mpr ⟨P, hP, hzv ▸ hP_e.1.left_mem⟩)⟩
  have hcrooked' : S_comp'.IsCrookedTransaction P_set :=
    (S_comp.restrictOmega Y hY_comp).isCrookedTransaction_of_omega_eq rfl hP_le hP_le'
      ((S_comp.isCrookedTransaction_restrictOmega_iff hY_comp).mpr ⟨hcrooked, hends_Y⟩)
  have hEU_eq : E(S_comp'.transactionUnion P_set) = E(S_comp.transactionUnion P_set) := by
    rw [Society.transactionUnion, Society.transactionUnion,
      edgeSet_subgraphSUnion hP_le', edgeSet_subgraphSUnion hP_le]
  have hVN'_eq : V(N'.G).ncard + 1 = V(N.G).ncard :=
    ncard_sdiff_singleton_add_one hvN N.finite_V
  have hbar'_le : N.Ω.bar.ncard ≤ N'.Ω.bar.ncard + 1 := by
    change N.Ω.bar.ncard ≤ (N.Ω.restrict Y hY_bar).bar.ncard + 1
    rw [N.Ω.restrict_bar hY_bar]
    change N.Ω.bar.ncard ≤ (N.Ω.bar \ {v}).ncard + 1
    by_cases hv_bar : v ∈ N.Ω.bar
    · rw [ncard_sdiff_singleton_add_one hv_bar N.Ω.finite_bar]
    · rw [sdiff_eq_left.mpr (disjoint_singleton_right.mpr hv_bar)]; omega
  have hVN'_ge_bar' : N'.Ω.bar.ncard ≤ V(N'.G).ncard := ncard_le_ncard N'.bar_subset N'.finite_V
  have hw_le := hle_weight N' S_comp' P_set
    ⟨hcomp', rural_deleteIsolatedVertex N hrural hv_not_Ω₀, hcrooked', hcard⟩
  unfold section9Weight at hw_le
  have hEN_ncard : E(N'.G).ncard = E(N.G).ncard := by
    change E(G₁').ncard = E(N.G).ncard; rw [hEN'_eq]
  rw [hEN_ncard, hEU_eq] at hw_le; omega

/-! ## Proof of Claim (4) (page 62) -/

/-- If `c ∈ pathInternalVerts S.G P ∩ S.Ω.bar` for some `P ∈ P_set` in a transaction `P_set`, then
`section9SingleVertex S.G c` is an attachment to `P_set` with foot `c` and leg `P`. -/
theorem isAttachmentWithEnds_section9SingleVertex (S : Society α β)
    {P_set : Set (Graph α β)} {P : Graph α β} {c : α}
    (hdisj : S.IsDisjointOmegaPathSet P_set) (hP_in : P ∈ P_set)
    (hc_int : c ∈ pathInternalVerts S.G P) (hc_bar : c ∈ S.Ω.bar) :
    S.IsAttachmentWithEnds P_set (section9SingleVertex S.G c) c c := by
  obtain ⟨a, b, hP_ends⟩ := hdisj.1 P hP_in
  have hcP : c ∈ V(P) := hc_int.1
  have hcG : c ∈ V(S.G) := hP_ends.1.le.vertexSet_mono hcP
  have hcU : c ∈ V(S.transactionUnion P_set) := mem_iUnion₂.mpr ⟨P, hP_in, hcP⟩
  have hc_not_ends : c ∉ S.transactionEnds P_set := by
    rintro ⟨R, hR_in, d, hR_ends⟩
    by_cases hRP : R = P
    · subst hRP; exact hc_int.2 ⟨d, hR_ends.1⟩
    · exact disjoint_left.mp (hdisj.2 hP_in hR_in (Ne.symm hRP)) hcP hR_ends.1.left_mem
  exact ⟨isGraphPathWithEnds_section9SingleVertex hcG, by ext z; simp [hcU],
    by ext z; simp [hc_bar, hc_not_ends]⟩

/-- If `section9SingleVertex S.G c` (`c ∈ pathInternalVerts S.G P ∩ S.Ω.bar`, `P ∈ P_set`) is an
exchangeable attachment to a crooked transaction `P_set`, then there is a crooked transaction
`P_set'` of the same cardinality with strictly fewer edges in `⋃ P_set'`. -/
theorem exists_lt_edges_of_isExchangeable_singleVertex (S : Society α β)
    {P_set : Set (Graph α β)} {P : Graph α β} {c : α}
    (hcrooked : S.IsCrookedTransaction P_set) (hP_in : P ∈ P_set)
    (hc_int : c ∈ pathInternalVerts S.G P) (hc_bar : c ∈ S.Ω.bar)
    (hexch : S.IsExchangeableAttachment P_set (section9SingleVertex S.G c)) :
    ∃ P_set' : Set (Graph α β), S.IsCrookedTransaction P_set' ∧
      P_set'.ncard = P_set.ncard ∧
      E(S.transactionUnion P_set').ncard < E(S.transactionUnion P_set).ncard := by
  obtain ⟨A, B, hfence⟩ := hcrooked.1
  let Q_c := section9SingleVertex S.G c
  have hatt_c : S.IsAttachmentWithEnds P_set Q_c c c :=
    isAttachmentWithEnds_section9SingleVertex S hfence.1 hP_in hc_int hc_bar
  rcases hexch with ⟨_, L, L', ⟨hL_in, b, u, a₁, b₁, hatt_bu, hbL, hL_ends, Q, hQ_or, rfl⟩, hcr'⟩
  have hbc : b = c := by
    have hbQ : b ∈ V(Q_c) := hatt_bu.1.left_mem
    rwa [vertexSet_section9SingleVertex, mem_singleton_iff] at hbQ
  have huc : u = c := by
    have huQ : u ∈ V(Q_c) := hatt_bu.1.right_mem
    rwa [vertexSet_section9SingleVertex, mem_singleton_iff] at huQ
  rcases hbc with rfl; rcases huc with rfl
  have hLP : L = P := by
    by_contra hne; exact disjoint_left.mp (hfence.1.2 hL_in hP_in hne) hbL hc_int.1
  subst hLP
  let P_set' := (P_set \ {L}) ∪ {subgraphUnion S.G Q_c Q}
  have hnot_diff : subgraphUnion S.G Q_c Q ∉ P_set \ {L} :=
    Society.IsAttachmentWithEnds.subgraphUnion_not_mem_sdiff S hfence.1 hatt_c hL_in hbL
  have hfin_P : P_set.Finite := hfence.1.finite S
  have hcard_eq : P_set'.ncard = P_set.ncard := by
    change ((P_set \ {L}) ∪ {subgraphUnion S.G Q_c Q}).ncard = P_set.ncard
    rw [union_comm, ← insert_eq, ncard_insert_of_notMem hnot_diff (hfin_P.subset sdiff_subset),
      ncard_sdiff_singleton_add_one hL_in hfin_P]
  have hR_le : ∀ R ∈ P_set, R ≤ S.G := fun R hR => by
    obtain ⟨_, _, h⟩ := hfence.1.1 R hR; exact h.1.le
  have hQc_le : Q_c ≤ S.G := hatt_c.1.le
  have hQ_L : Q ≤ L := by rcases hQ_or with h | h <;> exact h.le
  have hQ_le : Q ≤ S.G := hQ_L.trans (hR_le L hL_in)
  have hL'_le : subgraphUnion S.G Q_c Q ≤ S.G := subgraphUnion_le hQc_le hQ_le
  have hR'_le : ∀ R ∈ P_set', R ≤ S.G := by rintro R (hR | rfl); exacts [hR_le R hR.1, hL'_le]
  have hca₁ : u ≠ a₁ := fun h => hc_int.2 (h ▸ ⟨b₁, hL_ends.1⟩)
  have hcb₁ : u ≠ b₁ := fun h => hc_int.2 (h ▸ ⟨a₁, hL_ends.1.symm⟩)
  have hex_missing : ∃ e₀ ∈ E(L), e₀ ∉ E(Q) := by
    by_contra! hall
    have hEQ_eq : E(Q) = E(L) := Subset.antisymm hQ_L.edgeSet_mono hall
    have hVQ_eq : V(Q) = V(L) := by
      refine Subset.antisymm hQ_L.vertexSet_mono (fun v hvL => ?_)
      obtain ⟨e, heL, _, hlink⟩ := hL_ends.1.exists_inc_of_mem_of_ne hL_ends.2.1 hvL
      obtain ⟨x, y, hxyQ⟩ := Q.exists_isLink_of_mem_edgeSet (hEQ_eq ▸ heL)
      rcases hlink.left_eq_or_eq (hxyQ.mono hQ_L) with rfl | rfl
      · exact hxyQ.left_mem
      · exact hxyQ.right_mem
    have hQL_eq : Q = L := (Compatible.of_le_le hQ_L le_rfl).ext hVQ_eq hEQ_eq
    subst hQL_eq
    rcases hQ_or with hQ_ba₁ | hQ_bb₁
    · rcases (hQ_ba₁.mono hL_ends.1.le).ends_eq hL_ends.1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hca₁ h1.symm
      · exact hcb₁ h2.symm
    · rcases (hQ_bb₁.mono hL_ends.1.le).ends_eq hL_ends.1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hca₁ h1.symm
      · exact hcb₁ h2.symm
  obtain ⟨e₀, he₀_L, he₀_not_Q⟩ := hex_missing
  have hE_sub : E(S.transactionUnion P_set') ⊆ E(S.transactionUnion P_set) := by
    rw [Society.transactionUnion, Society.transactionUnion,
      edgeSet_subgraphSUnion hR'_le, edgeSet_subgraphSUnion hR_le]
    intro e he; rw [mem_iUnion₂] at he ⊢
    rcases he with ⟨R, hR | rfl, heR⟩
    · exact ⟨R, hR.1, heR⟩
    · rw [edgeSet_subgraphUnion hQc_le hQ_le, edgeSet_section9SingleVertex, empty_union] at heR
      exact ⟨L, hL_in, hQ_L.edgeSet_mono heR⟩
  have he₀_in_U : e₀ ∈ E(S.transactionUnion P_set) := by
    rw [Society.transactionUnion, edgeSet_subgraphSUnion hR_le, mem_iUnion₂]; exact
        ⟨L, hL_in, he₀_L⟩
  have he₀_not_U' : e₀ ∉ E(S.transactionUnion P_set') := by
    rw [Society.transactionUnion, edgeSet_subgraphSUnion hR'_le, mem_iUnion₂]
    rintro ⟨R, hR | rfl, he₀R⟩
    · obtain ⟨x, y, hxyL⟩ := L.exists_isLink_of_mem_edgeSet he₀_L
      obtain ⟨u_R, v_R, huvR⟩ := R.exists_isLink_of_mem_edgeSet he₀R
      have hne_LR : L ≠ R := fun h => hR.2 h.symm
      rcases (hxyL.mono (hR_le L hL_in)).left_eq_or_eq (huvR.mono (hR_le R hR.1)) with rfl | rfl
      · exact disjoint_left.mp (hfence.1.2 hL_in hR.1 hne_LR) hxyL.left_mem huvR.left_mem
      · exact disjoint_left.mp (hfence.1.2 hL_in hR.1 hne_LR) hxyL.left_mem huvR.right_mem
    · rw [edgeSet_subgraphUnion hQc_le hQ_le, edgeSet_section9SingleVertex, empty_union] at he₀R
      exact he₀_not_Q he₀R
  have hEU_fin : E(S.transactionUnion P_set).Finite :=
    S.finite_E.subset (subgraphSUnion_le hR_le).edgeSet_mono
  exact ⟨P_set', hcr', hcard_eq,
    ncard_lt_ncard ⟨hE_sub, fun h_all => he₀_not_U' (h_all he₀_in_U)⟩ hEU_fin⟩

end PaperLib.GraphMinor.GM09
end
