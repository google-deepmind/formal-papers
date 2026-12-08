/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S10Part2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S6
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S10Translation4
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.OArcCircuit
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S81
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S7b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S8Core
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CircleMove
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.EdgeLens
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Bridge
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S710

/-!
Part 3 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S10`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S10Part2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM14
open Set Topology Graph PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM06
    PaperLib.GraphMinor.GM09 PaperLib.GraphMinor.GM10
  PaperLib.GraphMinor.GM11 Hypergraph
universe u v w
variable {S : Type u} [TopologicalSpace S] [T2Space S]

/-- Local disc-replacement and arrangement-gluing step in Case 2 of the proof of Graph Minors XIV,
(10.1) (page 50), proved from `(8.1)` (`theorem_8_1_proof`) and `(6.5)` (`theorem_6_5_proof`). -/
private theorem disc_replacement_gluing_10_1 {α : Type v} {β : Type w}
    (G₀ G' J : Graph α β) (H : Drawing S) (η₀ : SpanEmbedding H G₀) (η' : SpanEmbedding H G')
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (θ beta : ℕ)
    (S_seg : Set (Society α β)) (α_disc : Society α β → Set S) (α_pt : α → S)
    (Δ : Set S) (soc_star : Society α β)
    (hS : IsClosedSurface S)
    (hMetric : HasTangleMetric H θ T d) (hθ : 16 * beta + 17 ≤ θ)
    (hJ : IsBridge G₀ η₀.imageGraph J)
    (hG'_le : G' ≤ G₀) (hG₀_eq : G₀ = subgraphUnion G₀ G' J)
    (hDisj_E : Disjoint E(G') E(J)) (hInter_V : V(G') ∩ V(J) ⊆ V(η₀.imageGraph))
    (hη'_v : ∀ v ∈ H.V, η'.vMap v = η₀.vMap v)
    (hη'_e : ∀ e ∈ H.E, η'.eMap e = η₀.eMap e)
    (hSeg : IsThreeSegregation G' S_seg)
    (hLoc : IsTangleLocal G' H η' T S_seg)
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    (hComp : IsCompatibleWith G' H η' S_seg α_disc α_pt)
    (hΔ : IsClosedDisc Δ)
    (hNorm : IsArrangementNormal S_seg α_disc α_pt (subBd Δ))
    (hRig_Δ : IsRigidIn (H.interSet Δ) Δ)
    (hVJ_Δ : ∀ v ∈ H.V, η₀.vMap v ∈ V(J) → v ∈ Δ \ subBd Δ)
    (hsoc_star_G : soc_star.G = subgraphUnion G₀ J (arrangementPullbackGraph G' S_seg α_disc α_pt
        Δ))
    (hsoc_star_Ω : IsPullbackPerm S_seg α_pt (subBd Δ) soc_star.Ω)
    (hno_crooked2 : ∀ P_set : Set (Graph α β), soc_star.IsCrookedTransaction P_set → P_set.ncard ≠
        2) :
    ∃ (S_seg_star : Set (Society α β))
      (α_disc_star : Society α β → Set S) (α_pt_star : α → S),
      (∀ S₀ ∈ S_seg_star, ∀ B : Graph α β,
        IsGraphSeparation G₀ S₀.G B → V(S₀.G) ∩ V(B) = S₀.Ω.bar →
        ∃ A_H B_H : Hypergraph S (Set S),
          H.toHypergraph.IsSeparation A_H B_H ∧
          A_H.vertexSet = {v ∈ H.V | η₀.vMap v ∈ V(S₀.G)} ∧
          B_H.vertexSet = {v ∈ H.V | η₀.vMap v ∈ V(B)} ∧
          A_H.edgeSet = {e ∈ H.E | η₀.eMap e ∈ E(S₀.G)} ∧
          B_H.edgeSet = {e ∈ H.E | η₀.eMap e ∈ E(B)} ∧
          ((A_H, B_H) ∈ T ∨ (B_H, A_H) ∈ T) ∧
          separationOrder B_H A_H ≤ 3 ∧
          (∀ e ∈ A_H.edgeSet, (e ∩ Δ).Nonempty)) ∧
      (IsTangleLocal G₀ H η₀ T S_seg_star →
        let S_seg₂ := {S₀ ∈ S_seg | ¬ (α_disc S₀ ⊆ Δ)}
        let S_seg' := S_seg₂ ∪ S_seg_star
        IsThreeSegregation G₀ S_seg' ∧
        IsTangleLocal G₀ H η₀ T S_seg' ∧
        IsSurfaceArrangement S_seg'
          (gluedArrangementDisc S_seg₂ α_disc α_disc_star)
          (gluedArrangementPt S_seg₂ α_pt α_pt_star) ∧
        IsCompatibleWith G₀ H η₀ S_seg'
          (gluedArrangementDisc S_seg₂ α_disc α_disc_star)
          (gluedArrangementPt S_seg₂ α_pt α_pt_star)) := by
  classical
  let P_Δ := arrangementPullbackGraph G' S_seg α_disc α_pt Δ
  have hP_le_G' : P_Δ ≤ G' := restrict_le.trans (G'.induce_le inter_subset_right)
  have hP_le_G₀ : P_Δ ≤ G₀ := hP_le_G'.trans hG'_le
  have hstar_le : soc_star.G ≤ G₀ := by
    rw [hsoc_star_G]
    exact subgraphUnion_le hJ.2.1 hP_le_G₀
  -- Step 1: Apply `(8.1)` (`exists_surface_arrangement_in_disc_of_8_1`) to `soc_star` in `Δ`.
  have hinj_bar : InjOn α_pt soc_star.Ω.bar :=
    hArr.injOn_pts.mono (fun v hv => (hsoc_star_Ω.1 ▸ hv).1)
  obtain ⟨S_seg_0, α_disc_0, α_pt_0, h3seg_0, hbar_0, harr_0,
      hdisc_0_sub, hpt_0_eq, hpt_0_mem, hpt_0_int, hdisc_0_inter_bd⟩ :=
    exists_surface_arrangement_in_disc_of_8_1 hS hΔ soc_star hno_crooked2
      α_pt hinj_bar hsoc_star_Ω.2
  have hseg_0_sub_V : segregationVertices S_seg_0 ⊆ V(soc_star.G) := by
    intro v hv
    rcases mem_iUnion₂.mp hv with ⟨B, hB, hvB⟩
    exact (h3seg_0.1.le B hB).vertexSet_mono (B.bar_subset hvB)
  -- Step 2: Establish properties of `H.interSet Δ` and construct `η_Δ : SpanEmbedding (H.interSet
  -- Δ) soc_star.G`.
  have hEdges_Δ : ∀ e ∈ H.E, (e ∩ Δ).Nonempty →
      ∃ A ∈ S_seg, α_disc A ⊆ Δ ∧ η'.eMap e ∈ E(A.G) ∧ e ⊆ Δ := by
    rintro e he ⟨x, hxe, hxΔ⟩
    have he_G' : η'.eMap e ∈ E(G') := η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo he)
    have he_u : η'.eMap e ∈ E(subgraphSUnion G' ((fun A : Society α β => A.G) '' S_seg)) := by
      rw [hSeg.1.union_eq]; exact he_G'
    rw [edgeSet_subgraphSUnion (by rintro _ ⟨A, hA, rfl⟩; exact hSeg.1.le A hA)] at he_u
    obtain ⟨_, ⟨A, hA, rfl⟩, heA⟩ := mem_iUnion₂.mp he_u
    have he_disc : e ⊆ α_disc A := (hComp.inter_E_iff A hA e he).mpr heA
    have hA_sub : α_disc A ⊆ Δ := by
      by_contra hnot
      obtain ⟨_, hbar⟩ := inter_disc_subset_subBd_of_not_subset hS hArr hΔ hNorm hA hnot
      obtain ⟨y, hy_bar, rfl⟩ := hbar ⟨he_disc hxe, hxΔ⟩
      have hx_bdA : α_pt y ∈ H.U ∩ subBd (α_disc A) :=
        ⟨(he.2.1 hxe).1, (hArr.isClosedDisc A hA).2 y hy_bar⟩
      rw [hComp.bd_inter_eq A hA] at hx_bdA
      exact (he.2.1 hxe).2 hx_bdA.1
    exact ⟨A, hA, hA_sub, heA, he_disc.trans hA_sub⟩
  obtain ⟨hV_HΔ, hU_HΔ⟩ :=
    interSet_V_and_U_of_edges hΔ.isClosed (fun e he hne => (hEdges_Δ e he hne).choose_spec.2.2.2)
  have hE_HΔ : (H.interSet Δ).E = {e ∈ H.E | e ⊆ Δ} := interSet_E H Δ
  have hHV_Δ_mem_P : ∀ v ∈ H.V, v ∈ Δ → η₀.vMap v ∈ V(P_Δ) := by
    intro v hvH hvΔ
    have hv_G' : η'.vMap v ∈ V(G') := η'.imageGraph_le.vertexSet_mono (η'.bijOn_v.mapsTo hvH)
    have hv_u : η'.vMap v ∈ V(subgraphSUnion G' ((fun A : Society α β => A.G) '' S_seg)) := by
      rw [hSeg.1.union_eq]; exact hv_G'
    rw [vertexSet_subgraphSUnion] at hv_u
    obtain ⟨_, ⟨A, hA, rfl⟩, hvA⟩ := mem_iUnion₂.mp hv_u
    have hv_disc : v ∈ α_disc A := (hComp.inter_V_iff A hA v hvH).mpr hvA
    rw [ ← hη'_v v hvH]
    change η'.vMap v ∈ V(arrangementPullbackGraph G' S_seg α_disc α_pt Δ)
    rw [arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce]
    by_cases hA_sub : α_disc A ⊆ Δ
    · exact ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA, hA_sub⟩, hvA⟩), hv_G'⟩
    · obtain ⟨_, hbar⟩ := inter_disc_subset_subBd_of_not_subset hS hArr hΔ hNorm hA hA_sub
      obtain ⟨y, hy_bar, rfl⟩ := hbar ⟨hv_disc, hvΔ⟩
      have hv_bdA : α_pt y ∈ H.U ∩ subBd (α_disc A) :=
        ⟨H.V_subset_U hvH, (hArr.isClosedDisc A hA).2 y hy_bar⟩
      rw [hComp.bd_inter_eq A hA] at hv_bdA
      have hv_seg : η'.vMap (α_pt y) ∈ segregationVertices S_seg := mem_biUnion hA hv_bdA.2
      have hpt_eq : α_pt (η'.vMap (α_pt y)) = α_pt y := hComp.pt_eq (α_pt y) hvH hv_seg
      exact ⟨Or.inr ⟨hv_seg, hpt_eq.symm ▸ hvΔ⟩, hv_G'⟩
  have hHV_bdΔ_mem_bar : ∀ v ∈ H.V, v ∈ subBd Δ →
      η₀.vMap v ∈ soc_star.Ω.bar ∧ α_pt (η₀.vMap v) = v := by
    intro v hvH hv_bd
    have hv_G' : η'.vMap v ∈ V(G') := η'.imageGraph_le.vertexSet_mono (η'.bijOn_v.mapsTo hvH)
    have hv_u : η'.vMap v ∈ V(subgraphSUnion G' ((fun A : Society α β => A.G) '' S_seg)) := by
      rw [hSeg.1.union_eq]; exact hv_G'
    rw [vertexSet_subgraphSUnion] at hv_u
    obtain ⟨_, ⟨A, hA, rfl⟩, hvA⟩ := mem_iUnion₂.mp hv_u
    have hv_disc : v ∈ α_disc A := (hComp.inter_V_iff A hA v hvH).mpr hvA
    obtain ⟨y, hy_bar, rfl⟩ := hNorm A hA ⟨hv_bd, hv_disc⟩
    have hv_bdA : α_pt y ∈ H.U ∩ subBd (α_disc A) :=
      ⟨H.V_subset_U hvH, (hArr.isClosedDisc A hA).2 y hy_bar⟩
    rw [hComp.bd_inter_eq A hA] at hv_bdA
    have hv_seg : η₀.vMap (α_pt y) ∈ segregationVertices S_seg :=
      hη'_v (α_pt y) hvH ▸ mem_biUnion hA hv_bdA.2
    have hpt_eq : α_pt (η₀.vMap (α_pt y)) = α_pt y := by
      rw [← hη'_v (α_pt y) hvH]
      exact hComp.pt_eq (α_pt y) hvH (hη'_v (α_pt y) hvH ▸ hv_seg)
    rw [hsoc_star_Ω.1]
    exact ⟨⟨hv_seg, hpt_eq.symm ▸ hv_bd⟩, hpt_eq⟩
  let η_Δ₀ : SpanEmbedding (H.interSet Δ) G₀ :=
    restrictSpan η₀ (H.V ∩ Δ) {e | e ∈ H.E ∧ e ⊆ Δ}
  have hle_star : η_Δ₀.imageGraph ≤ soc_star.G := by
    refine ⟨?_, fun b x y hlink => ?_⟩
    · rw [← η_Δ₀.bijOn_v.image_eq, hV_HΔ]
      rintro _ ⟨v, ⟨hvH, hvΔ⟩, rfl⟩
      rw [hsoc_star_G, vertexSet_subgraphUnion]
      exact Or.inr (hHV_Δ_mem_P v hvH hvΔ)
    · have hb_im : b ∈ E(η_Δ₀.imageGraph) := hlink.edge_mem
      rw [← η_Δ₀.bijOn_e.image_eq, hE_HΔ] at hb_im
      obtain ⟨e, ⟨heH, he_sub⟩, rfl⟩ := hb_im
      obtain ⟨p, hp⟩ := heH.1
      obtain ⟨A, hA, hA_sub, heA, _⟩ := hEdges_Δ e heH ⟨p, hp, he_sub hp⟩
      have hb_star : η₀.eMap e ∈ E(soc_star.G) := by
        rw [hsoc_star_G, edgeSet_subgraphUnion hJ.2.1 hP_le_G₀]
        refine Or.inr ?_
        rw [← hη'_e e heH]
        change η'.eMap e ∈ E(arrangementPullbackGraph G' S_seg α_disc α_pt Δ)
        rw [arrangementPullbackGraph, edgeSet_restrict]
        obtain ⟨u_e, v_e, huv_A⟩ := A.G.exists_isLink_of_mem_edgeSet heA
        have huv_G' : G'.IsLink (η'.eMap e) u_e v_e := huv_A.mono (hSeg.1.le A hA)
        exact ⟨⟨u_e, v_e, huv_G',
          ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA, hA_sub⟩, huv_A.left_mem⟩), huv_G'.left_mem⟩,
          ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA, hA_sub⟩, huv_A.right_mem⟩), huv_G'.right_mem⟩⟩,
          mem_iUnion₂.mpr ⟨A, ⟨hA, hA_sub⟩, heA⟩⟩
      exact (hstar_le.isLink_iff hb_star).mpr (hlink.mono η_Δ₀.imageGraph_le)
  let η_Δ : SpanEmbedding (H.interSet Δ) soc_star.G :=
    { η_Δ₀ with imageGraph_le := hle_star }
  -- Step 3: Apply `(6.5)` (`theorem_6_5_proof`) to obtain `(α_disc_star, α_pt_star)` compatible
  -- with `H.interSet Δ`.
  have hHΔ_U : (H.interSet Δ).U ⊆ Δ := hU_HΔ ▸ inter_subset_right
  have hbd_in_seg_0 : ∀ v ∈ (H.interSet Δ).V ∩ subBd Δ, η_Δ.vMap v ∈ segregationVertices S_seg_0 :=
      by
    rintro v ⟨hv_HΔ, hv_bd⟩
    rw [hV_HΔ] at hv_HΔ
    exact hbar_0 (hHV_bdΔ_mem_bar v hv_HΔ.1 hv_bd).1
  have hα_0_id : ∀ v ∈ (H.interSet Δ).V ∩ subBd Δ, α_pt_0 (η_Δ.vMap v) = v := by
    rintro v ⟨hv_HΔ, hv_bd⟩
    rw [hV_HΔ] at hv_HΔ
    obtain ⟨hv_bar, hpt_v⟩ := hHV_bdΔ_mem_bar v hv_HΔ.1 hv_bd
    exact (hpt_0_eq (η₀.vMap v) hv_bar).trans hpt_v
  have hbdΔ : subBd Δ = discBd Δ := by
    rw [← IsClosedDisc.frontier_eq_discBd hS hΔ, frontier_eq_closure_inter_closure, subBd,
      compl_eq_univ_sdiff]
  have hHΔ_bd : (H.interSet Δ).U ∩ subBd Δ ⊆ (H.interSet Δ).V := by
    rintro p ⟨hpU, hpbd⟩
    rw [hU_HΔ] at hpU
    rw [hV_HΔ]
    refine ⟨?_, hpU.2⟩
    by_contra hpV
    obtain ⟨e, he, hpe⟩ := H.exists_edge_of_mem hpU.1 hpV
    obtain ⟨A, hA, -, heA, -⟩ := hEdges_Δ e he ⟨p, hpe, hpU.2⟩
    obtain ⟨y, hy_bar, rfl⟩ := hNorm A hA ⟨hpbd, (hComp.inter_E_iff A hA e he).mpr heA hpe⟩
    have hx_bdA : α_pt y ∈ H.U ∩ subBd (α_disc A) :=
      ⟨hpU.1, (hArr.isClosedDisc A hA).2 y hy_bar⟩
    rw [hComp.bd_inter_eq A hA] at hx_bdA
    exact hpV hx_bdA.1
  have hα_0_bd : ∀ v ∈ (H.interSet Δ).V, η_Δ.vMap v ∈ segregationVertices S_seg_0 →
      α_pt_0 (η_Δ.vMap v) ∈ subBd Δ → v ∈ subBd Δ := by
    intro v hv hv_seg hv_bd
    rw [hV_HΔ] at hv
    have hbar : η_Δ.vMap v ∈ soc_star.Ω.bar := by
      by_contra hn
      exact (hpt_0_int _ hv_seg hn).2 hv_bd
    have hbar' := hbar
    rw [hsoc_star_Ω.1] at hbar'
    have hseg' : η'.vMap v ∈ segregationVertices S_seg := (hη'_v v hv.1).symm ▸ hbar'.1
    have hpt : α_pt (η'.vMap v) = v := hComp.pt_eq v hv.1 hseg'
    have hbd' : α_pt (η'.vMap v) ∈ subBd Δ := (hη'_v v hv.1).symm ▸ hbar'.2
    rwa [hpt] at hbd'
  obtain ⟨α_disc_star, α_pt_star, harr_star, hdisc_star_sub, hcomp_star,
      hpt_star_bd, hpt_star_int, hdisc_star_bd_eq⟩ :=
    theorem_6_5_proof hΔ hbdΔ hHΔ_U hHΔ_bd hRig_Δ η_Δ
      h3seg_0 hbd_in_seg_0 harr_0 hdisc_0_sub hα_0_id hα_0_bd
  have hpt_star_eq : ∀ v ∈ soc_star.Ω.bar, α_pt_star v = α_pt v := by
    intro v hv
    have hv_bd : α_pt_0 v ∈ subBd Δ := hpt_0_eq v hv ▸ (hsoc_star_Ω.1 ▸ hv).2
    exact (hpt_star_bd v hv_bd).trans (hpt_0_eq v hv)
  have hpt_star_mem : ∀ v ∈ segregationVertices S_seg_0, α_pt_star v ∈ Δ := by
    intro v hv
    by_cases hv_bar : v ∈ soc_star.Ω.bar
    · rw [hpt_star_eq v hv_bar]
      exact hΔ.isClosed.closure_subset_iff.mpr Subset.rfl ((hsoc_star_Ω.1 ▸ hv_bar).2.1)
    · exact (hpt_star_int v (hpt_0_int v hv hv_bar)).1
  have hdisc_star_inter_bd : ∀ B ∈ S_seg_0,
      α_disc_star B ∩ subBd Δ ⊆ α_pt_star '' (B.Ω.bar ∩ soc_star.Ω.bar) := by
    intro B hB x hx
    rw [hdisc_star_bd_eq B hB] at hx
    obtain ⟨v, ⟨hvB, hv_star⟩, rfl⟩ := hdisc_0_inter_bd B hB hx
    refine ⟨v, ⟨hvB, hv_star⟩, ?_⟩
    rw [hpt_star_eq v hv_star, hpt_0_eq v hv_star]
  -- Define `S_seg₂` and `S_seg_star = S_seg_0 \ S_seg₂`.
  let S_seg₂ : Set (Society α β) := {A ∈ S_seg | ¬ (α_disc A ⊆ Δ)}
  let S_seg_star : Set (Society α β) := S_seg_0 \ S_seg₂
  refine ⟨S_seg_star, α_disc_star, α_pt_star, ?_, ?_⟩
  -- Part 1: Separation induced on `H` for any `S₀ ∈ S_seg_star` and separation `(S₀.G, B)` of `G₀`.
  · intro S₀ hS₀ B hsepB hVB_eq
    have hS₀_0 : S₀ ∈ S_seg_0 := hS₀.1
    have hS₀_le_star : S₀.G ≤ soc_star.G := h3seg_0.1.le S₀ hS₀_0
    let mkSub (X : Graph α β) (hX : X ≤ G₀) : Hypergraph S (Set S) :=
      { vertexSet := {v ∈ H.V | η₀.vMap v ∈ V(X)}
        edgeSet := {e ∈ H.E | η₀.eMap e ∈ E(X)}
        incSet := Hypergraph.incOf fun e v => H.toHypergraph.Inc e v ∧ e ∈ H.E ∧ η₀.eMap e ∈ E(X)
        vertex_mem_of_inc := fun e v h => by
          refine ⟨h.1.2.1, ?_⟩
          obtain ⟨w, hlink_im⟩ := (η₀.inc_iff e h.2.1 v h.1.2.1).mpr h.1.2.2
          have hlink_G₀ : G₀.IsLink (η₀.eMap e) (η₀.vMap v) w :=
            (η₀.imageGraph_le.isLink_iff (η₀.bijOn_e.mapsTo h.2.1)).mp hlink_im
          exact ((hX.isLink_iff h.2.2).mpr hlink_G₀).left_mem
        edge_mem_of_inc := fun _ _ h => h.2
        vertexSet_finite := H.finite_V.subset fun _ h => h.1
        edgeSet_finite := H.finite_edges.subset fun _ h => h.1 }
    have hmk_le : ∀ (X : Graph α β) (hX : X ≤ G₀), mkSub X hX ≤ H.toHypergraph := by
      intro X hX
      refine ⟨fun _ h => h.1, fun _ h => h.1, fun e he => ?_⟩
      ext v
      change H.toHypergraph.Inc e v ↔ H.toHypergraph.Inc e v ∧ e ∈ H.E ∧ η₀.eMap e ∈ E(X)
      exact ⟨fun h => ⟨h, he.1, he.2⟩, fun h => h.1⟩
    let A_H := mkSub S₀.G hsepB.1
    let B_H := mkSub B hsepB.2.1
    have hAl : A_H ≤ H.toHypergraph := hmk_le S₀.G hsepB.1
    have hBl : B_H ≤ H.toHypergraph := hmk_le B hsepB.2.1
    have hsep_H : H.toHypergraph.IsSeparation A_H B_H := by
      refine (GM10.isSeparation_iff_of_le hAl hBl).mpr ⟨?_, ?_, ?_⟩
      · ext v
        change (v ∈ H.V ∧ η₀.vMap v ∈ V(S₀.G) ∨ v ∈ H.V ∧ η₀.vMap v ∈ V(B)) ↔ v ∈ H.V
        refine ⟨by rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv, fun hv => ?_⟩
        have hvG₀ : η₀.vMap v ∈ V(S₀.G) ∪ V(B) := by
          rw [hsepB.2.2.1]
          exact η₀.imageGraph_le.vertexSet_mono (η₀.bijOn_v.mapsTo hv)
        rcases hvG₀ with hvA | hvB
        · exact Or.inl ⟨hv, hvA⟩
        · exact Or.inr ⟨hv, hvB⟩
      · ext e
        change (e ∈ H.E ∧ η₀.eMap e ∈ E(S₀.G) ∨ e ∈ H.E ∧ η₀.eMap e ∈ E(B)) ↔ e ∈ H.E
        refine ⟨by rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he, fun he => ?_⟩
        have heG₀ : η₀.eMap e ∈ E(S₀.G) ∪ E(B) := by
          rw [hsepB.2.2.2.1]
          exact η₀.imageGraph_le.edgeSet_mono (η₀.bijOn_e.mapsTo he)
        rcases heG₀ with heA | heB
        · exact Or.inl ⟨he, heA⟩
        · exact Or.inr ⟨he, heB⟩
      · ext e
        change ((e ∈ H.E ∧ η₀.eMap e ∈ E(S₀.G)) ∧ (e ∈ H.E ∧ η₀.eMap e ∈ E(B))) ↔
          e ∈ (∅ : Set (Set S))
        simp only [mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, heA⟩, ⟨_, heB⟩⟩
        exact Set.disjoint_left.mp hsepB.2.2.2.2 heA heB
    have hord_BA : separationOrder B_H A_H ≤ 3 := by
      have hsub_img : η₀.vMap '' (B_H ∩ A_H).vertexSet ⊆ S₀.Ω.bar := by
        rintro x ⟨v, ⟨hvB, hvA⟩, rfl⟩
        rw [← hVB_eq]
        exact ⟨hvA.2, hvB.2⟩
      have hinj : InjOn η₀.vMap (B_H ∩ A_H).vertexSet :=
        η₀.bijOn_v.injOn.mono fun v ⟨hvB, _⟩ => hvB.1
      calc separationOrder B_H A_H
        _ = (η₀.vMap '' (B_H ∩ A_H).vertexSet).ncard := hinj.ncard_image.symm
        _ ≤ S₀.Ω.bar.ncard := Set.ncard_le_ncard hsub_img S₀.Ω.finite_bar
        _ ≤ 3 := h3seg_0.2 S₀ hS₀_0
    have hord_AB : separationOrder A_H B_H < θ := by
      have hcomm : (A_H ∩ B_H).vertexSet = (B_H ∩ A_H).vertexSet := Set.inter_comm _ _
      have hle3 : separationOrder A_H B_H ≤ 3 := by
        simpa [separationOrder, hcomm] using hord_BA
      omega
    have hor_T : (A_H, B_H) ∈ T ∨ (B_H, A_H) ∈ T :=
      hMetric.1.2.1.axiom1 hsep_H hord_AB
    refine ⟨A_H, B_H, hsep_H, rfl, rfl, rfl, rfl, hor_T, hord_BA, ?_⟩
    rintro e ⟨heH, heS₀⟩
    have he_star : η₀.eMap e ∈ E(soc_star.G) := hS₀_le_star.edgeSet_mono heS₀
    rw [hsoc_star_G, edgeSet_subgraphUnion hJ.2.1 hP_le_G₀] at he_star
    have he_G' : η₀.eMap e ∈ E(G') :=
      hη'_e e heH ▸ η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo heH)
    have he_P : η₀.eMap e ∈ E(P_Δ) :=
      he_star.resolve_left (fun heJ => Set.disjoint_left.mp hDisj_E he_G' heJ)
    rw [← hη'_e e heH] at he_P
    change η'.eMap e ∈ E(arrangementPullbackGraph G' S_seg α_disc α_pt Δ) at he_P
    rw [arrangementPullbackGraph, edgeSet_restrict] at he_P
    obtain ⟨A', ⟨hA'_S, hA'_sub⟩, heA'⟩ := mem_iUnion₂.mp he_P.2
    have he_sub_Δ : e ⊆ Δ := ((hComp.inter_E_iff A' hA'_S e heH).mpr heA').trans hA'_sub
    obtain ⟨p, hp⟩ := heH.1
    exact ⟨p, hp, he_sub_Δ hp⟩
  · -- Part 2: Gluing `S_seg₂` and `S_seg_star` once `IsTangleLocal G₀ H η₀ T S_seg_star` holds.
    intro hLoc_star
    let S_seg' : Set (Society α β) := S_seg₂ ∪ S_seg_star
    have hS_seg'_eq : S_seg' = S_seg₂ ∪ S_seg_0 := by
      ext B
      simp only [S_seg', S_seg_star, mem_union, mem_sdiff]
      tauto
    let α'_disc := gluedArrangementDisc S_seg₂ α_disc α_disc_star
    let α'_pt := gluedArrangementPt S_seg₂ α_pt α_pt_star
    have hα'_disc_S₂ : ∀ {B : Society α β}, B ∈ S_seg₂ → α'_disc B = α_disc B := by
      intro B hB
      simp [α'_disc, gluedArrangementDisc, hB]
    have hα'_disc_star : ∀ {B : Society α β}, B ∈ S_seg_star → α'_disc B = α_disc_star B := by
      intro B hB
      have hnot : B ∉ S_seg₂ := hB.2
      simp [α'_disc, gluedArrangementDisc, hnot]
    have hα'_pt_S₂ : ∀ {v : α}, v ∈ segregationVertices S_seg₂ → α'_pt v = α_pt v := by
      intro v hv
      simp [α'_pt, gluedArrangementPt, hv]
    have hα'_pt_0 : ∀ {v : α}, v ∈ segregationVertices S_seg_0 → α'_pt v = α_pt_star v := by
      intro v hv_0
      by_cases hv_S₂ : v ∈ segregationVertices S_seg₂
      · rw [hα'_pt_S₂ hv_S₂]
        obtain ⟨A, hA_S₂, hvA⟩ := mem_iUnion₂.mp hv_S₂
        have hv_bar_star : v ∈ soc_star.Ω.bar :=
          (claim_1_of_10_1 hS hJ hG'_le hDisj_E hInter_V hη'_v hSeg hArr hComp
            hΔ hNorm hVJ_Δ hsoc_star_G hsoc_star_Ω hA_S₂.1 hA_S₂.2).2
            ⟨hseg_0_sub_V hv_0, A.bar_subset hvA⟩
        exact (hpt_star_eq v hv_bar_star).symm
      · simp [α'_pt, gluedArrangementPt, hv_S₂]
    have hFin' : S_seg'.Finite :=
      (hSeg.1.finite.sep _).union (h3seg_0.1.finite.subset sdiff_subset)
    have hLe' : ∀ B ∈ S_seg', B.G ≤ G₀ := by
      rintro B (hB_S₂ | hB_star)
      · exact (hSeg.1.le B hB_S₂.1).trans hG'_le
      · exact (h3seg_0.1.le B hB_star.1).trans hstar_le
    -- `IsThreeSegregation G₀ S_seg'`
    have h3seg' : IsThreeSegregation G₀ S_seg' := by
      refine ⟨⟨hFin', hLe', ?_, ?_, ?_⟩, ?_⟩
      · have hU_le : subgraphSUnion G₀ ((fun B : Society α β => B.G) '' S_seg') ≤ G₀ :=
          subgraphSUnion_le (by rintro _ ⟨B, hB, rfl⟩; exact hLe' B hB)
        have hV_G₀ : V(G₀) = V(G') ∪ V(J) :=
          (congrArg Graph.vertexSet hG₀_eq).trans (vertexSet_subgraphUnion G₀ G' J)
        have hE_G₀ : E(G₀) = E(G') ∪ E(J) :=
          (congrArg Graph.edgeSet hG₀_eq).trans (edgeSet_subgraphUnion hG'_le hJ.2.1)
        have hCover_star_V : ∀ {v : α}, v ∈ V(soc_star.G) → ∃ B ∈ S_seg', v ∈ V(B.G) := by
          intro v hv
          have hv_u : v ∈ V(subgraphSUnion soc_star.G ((fun B : Society α β => B.G) '' S_seg_0)) :=
              by
            rw [h3seg_0.1.union_eq]; exact hv
          rw [vertexSet_subgraphSUnion] at hv_u
          obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := mem_iUnion₂.mp hv_u
          exact ⟨B, hS_seg'_eq.symm ▸ Or.inr hB, hvB⟩
        have hCover_star_E : ∀ {e : β}, e ∈ E(soc_star.G) → ∃ B ∈ S_seg', e ∈ E(B.G) := by
          intro e he
          have he_u : e ∈ E(subgraphSUnion soc_star.G ((fun B : Society α β => B.G) '' S_seg_0)) :=
              by
            rw [h3seg_0.1.union_eq]; exact he
          rw [edgeSet_subgraphSUnion (by rintro _ ⟨B, hB, rfl⟩; exact h3seg_0.1.le B hB)] at he_u
          obtain ⟨_, ⟨B, hB, rfl⟩, heB⟩ := mem_iUnion₂.mp he_u
          exact ⟨B, hS_seg'_eq.symm ▸ Or.inr hB, heB⟩
        refine (Compatible.of_le_le hU_le le_rfl).ext ?_ ?_
        · ext v
          rw [vertexSet_subgraphSUnion]
          refine ⟨fun h => hU_le.vertexSet_mono (vertexSet_subgraphSUnion _ _ ▸ h), fun hvG₀ => ?_⟩
          rcases hV_G₀ ▸ hvG₀ with hvG' | hvJ
          · have hv_u : v ∈ V(subgraphSUnion G' ((fun A : Society α β => A.G) '' S_seg)) := by
              rw [hSeg.1.union_eq]; exact hvG'
            rw [vertexSet_subgraphSUnion] at hv_u
            obtain ⟨_, ⟨A, hA, rfl⟩, hvA⟩ := mem_iUnion₂.mp hv_u
            by_cases hA_sub : α_disc A ⊆ Δ
            · have hv_star : v ∈ V(soc_star.G) := by
                rw [hsoc_star_G, vertexSet_subgraphUnion]
                refine Or.inr ?_
                rw [arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce]
                exact ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA, hA_sub⟩, hvA⟩), hvG'⟩
              obtain ⟨B, hB, hvB⟩ := hCover_star_V hv_star
              exact mem_iUnion₂.mpr ⟨B.G, ⟨B, hB, rfl⟩, hvB⟩
            · exact mem_iUnion₂.mpr ⟨A.G, ⟨A, Or.inl ⟨hA, hA_sub⟩, rfl⟩, hvA⟩
          · have hv_star : v ∈ V(soc_star.G) := by
              rw [hsoc_star_G, vertexSet_subgraphUnion]
              exact Or.inl hvJ
            obtain ⟨B, hB, hvB⟩ := hCover_star_V hv_star
            exact mem_iUnion₂.mpr ⟨B.G, ⟨B, hB, rfl⟩, hvB⟩
        · ext e
          rw [edgeSet_subgraphSUnion (by rintro _ ⟨B, hB, rfl⟩; exact hLe' B hB)]
          refine ⟨fun h => ?_, fun heG₀ => ?_⟩
          · obtain ⟨_, ⟨B, hB, rfl⟩, heB⟩ := mem_iUnion₂.mp h
            exact (hLe' B hB).edgeSet_mono heB
          · rcases hE_G₀ ▸ heG₀ with heG' | heJ
            · have he_u : e ∈ E(subgraphSUnion G' ((fun A : Society α β => A.G) '' S_seg)) := by
                rw [hSeg.1.union_eq]; exact heG'
              rw [edgeSet_subgraphSUnion (by rintro _ ⟨A, hA, rfl⟩; exact hSeg.1.le A hA)] at he_u
              obtain ⟨_, ⟨A, hA, rfl⟩, heA⟩ := mem_iUnion₂.mp he_u
              by_cases hA_sub : α_disc A ⊆ Δ
              · have he_star : e ∈ E(soc_star.G) := by
                  rw [hsoc_star_G, edgeSet_subgraphUnion hJ.2.1 hP_le_G₀]
                  refine Or.inr ?_
                  change e ∈ E(arrangementPullbackGraph G' S_seg α_disc α_pt Δ)
                  rw [arrangementPullbackGraph, edgeSet_restrict]
                  obtain ⟨x, y, hxy_A⟩ := A.G.exists_isLink_of_mem_edgeSet heA
                  have hxy_G' : G'.IsLink e x y := hxy_A.mono (hSeg.1.le A hA)
                  exact ⟨⟨x, y, hxy_G',
                    ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA, hA_sub⟩, hxy_A.left_mem⟩), hxy_G'.left_mem⟩,
                    ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA, hA_sub⟩, hxy_A.right_mem⟩),
                        hxy_G'.right_mem⟩⟩,
                    mem_iUnion₂.mpr ⟨A, ⟨hA, hA_sub⟩, heA⟩⟩
                obtain ⟨B, hB, heB⟩ := hCover_star_E he_star
                exact mem_iUnion₂.mpr ⟨B.G, ⟨B, hB, rfl⟩, heB⟩
              · exact mem_iUnion₂.mpr ⟨A.G, ⟨A, Or.inl ⟨hA, hA_sub⟩, rfl⟩, heA⟩
            · have he_star : e ∈ E(soc_star.G) := by
                rw [hsoc_star_G, edgeSet_subgraphUnion hJ.2.1 hP_le_G₀]
                exact Or.inl heJ
              obtain ⟨B, hB, heB⟩ := hCover_star_E he_star
              exact mem_iUnion₂.mpr ⟨B.G, ⟨B, hB, rfl⟩, heB⟩
      · have hV_inter_S₂_0 : ∀ {A B : Society α β},
            A ∈ S_seg₂ → B ∈ S_seg_0 → V(A.G) ∩ V(B.G) ⊆ A.Ω.bar ∩ B.Ω.bar := by
          intro A B hA_S₂ hB_0 v ⟨hvA, hvB⟩
          have hv_star : v ∈ V(soc_star.G) := (h3seg_0.1.le B hB_0).vertexSet_mono hvB
          have hv_bar_star : v ∈ soc_star.Ω.bar :=
            (claim_1_of_10_1 hS hJ hG'_le hDisj_E hInter_V hη'_v hSeg hArr hComp
              hΔ hNorm hVJ_Δ hsoc_star_G hsoc_star_Ω hA_S₂.1 hA_S₂.2).2
              ⟨hv_star, hvA⟩
          have hv_seg : v ∈ segregationVertices S_seg := (hsoc_star_Ω.1 ▸ hv_bar_star).1
          have hv_seg_0 : v ∈ segregationVertices S_seg_0 := hbar_0 hv_bar_star
          have hv_barA : v ∈ A.Ω.bar := by
            obtain ⟨A', hA', hvA'⟩ := mem_iUnion₂.mp hv_seg
            by_cases hAA' : A = A'
            · subst hAA'; exact hvA'
            · exact (hSeg.1.vertex_inter_subset A hA_S₂.1 A' hA' hAA' ⟨hvA, A'.bar_subset hvA'⟩).1
          have hv_barB : v ∈ B.Ω.bar := by
            obtain ⟨B', hB', hvB'⟩ := mem_iUnion₂.mp hv_seg_0
            by_cases hBB' : B = B'
            · subst hBB'; exact hvB'
            · exact (h3seg_0.1.vertex_inter_subset B hB_0 B' hB' hBB' ⟨hvB, B'.bar_subset hvB'⟩).1
          exact ⟨hv_barA, hv_barB⟩
        rintro B₁ (hB₁_S₂ | hB₁_star) B₂ (hB₂_S₂ | hB₂_star) hne
        · exact hSeg.1.vertex_inter_subset B₁ hB₁_S₂.1 B₂ hB₂_S₂.1 hne
        · exact hV_inter_S₂_0 hB₁_S₂ hB₂_star.1
        · intro v ⟨hv1, hv2⟩
          have h := hV_inter_S₂_0 hB₂_S₂ hB₁_star.1 ⟨hv2, hv1⟩
          exact ⟨h.2, h.1⟩
        · exact h3seg_0.1.vertex_inter_subset B₁ hB₁_star.1 B₂ hB₂_star.1 hne
      · rintro B₁ (hB₁_S₂ | hB₁_star) B₂ (hB₂_S₂ | hB₂_star) hne
        · exact hSeg.1.edge_disjoint B₁ hB₁_S₂.1 B₂ hB₂_S₂.1 hne
        · have hdisj :=
            (claim_1_of_10_1 hS hJ hG'_le hDisj_E hInter_V hη'_v hSeg hArr hComp
              hΔ hNorm hVJ_Δ hsoc_star_G hsoc_star_Ω hB₁_S₂.1 hB₁_S₂.2).1
          exact hdisj.symm.mono_right (h3seg_0.1.le B₂ hB₂_star.1).edgeSet_mono
        · have hdisj :=
            (claim_1_of_10_1 hS hJ hG'_le hDisj_E hInter_V hη'_v hSeg hArr hComp
              hΔ hNorm hVJ_Δ hsoc_star_G hsoc_star_Ω hB₂_S₂.1 hB₂_S₂.2).1
          exact hdisj.mono_left (h3seg_0.1.le B₁ hB₁_star.1).edgeSet_mono
        · exact h3seg_0.1.edge_disjoint B₁ hB₁_star.1 B₂ hB₂_star.1 hne
      · rintro B (hB_S₂ | hB_star)
        · exact hSeg.2 B hB_S₂.1
        · exact h3seg_0.2 B hB_star.1
    -- `IsTangleLocal G₀ H η₀ T S_seg'`
    have hLoc' : IsTangleLocal G₀ H η₀ T S_seg' := by
      rintro S₀ (hS₀_S₂ | hS₀_star) B hsepB hVB_eq
      · let B' : Graph α β := (G'.induce (V(B) ∩ V(G'))).restrict E(B)
        have hV_B' : V(B') = V(B) ∩ V(G') := by simp [B']
        have hE_B' : E(B') = E(B) ∩ E(G') := by
          ext e
          simp only [B', edgeSet_restrict, edgeSet_induce, mem_inter_iff]
          refine ⟨fun ⟨⟨u_e, v_e, hlink, _, _⟩, heB⟩ => ⟨heB, hlink.edge_mem⟩, fun ⟨heB, heG'⟩ =>
              ?_⟩
          obtain ⟨u_e, v_e, hlink⟩ := G'.exists_isLink_of_mem_edgeSet heG'
          have hlink_B : B.IsLink e u_e v_e :=
            (hsepB.2.1.isLink_iff heB).mpr (hlink.mono hG'_le)
          exact ⟨⟨u_e, v_e, hlink, ⟨hlink_B.left_mem, hlink.left_mem⟩,
            ⟨hlink_B.right_mem, hlink.right_mem⟩⟩, heB⟩
        have hB'_le : B' ≤ G' := restrict_le.trans (G'.induce_le inter_subset_right)
        have hS₀_le : S₀.G ≤ G' := hSeg.1.le S₀ hS₀_S₂.1
        have hsepB' : IsGraphSeparation G' S₀.G B' := by
          refine ⟨hS₀_le, hB'_le, ?_, ?_, ?_⟩
          · rw [← inter_eq_left.mpr hS₀_le.vertexSet_mono, hV_B', ← union_inter_distrib_right,
              hsepB.2.2.1]
            exact inter_eq_right.mpr hG'_le.vertexSet_mono
          · rw [← inter_eq_left.mpr hS₀_le.edgeSet_mono, hE_B', ← union_inter_distrib_right,
              hsepB.2.2.2.1]
            exact inter_eq_right.mpr hG'_le.edgeSet_mono
          · rw [hE_B']
            exact hsepB.2.2.2.2.mono_right inter_subset_left
        have hVB'_eq : V(S₀.G) ∩ V(B') = S₀.Ω.bar := by
          rw [hV_B', ← Set.inter_assoc, inter_eq_left.mpr
            (inter_subset_left.trans hS₀_le.vertexSet_mono)]
          exact hVB_eq
        obtain ⟨A_H, B_H, hsep_H, hAH_V, hBH_V, hAH_E, hBH_E, hT_mem⟩ :=
          hLoc S₀ hS₀_S₂.1 B' hsepB' hVB'_eq
        refine ⟨A_H, B_H, hsep_H, ?_, ?_, ?_, ?_, hT_mem⟩
        · rw [hAH_V]
          ext v
          simp only [mem_sep_iff]
          exact ⟨fun ⟨hv, hvS⟩ => ⟨hv, hη'_v v hv ▸ hvS⟩,
            fun ⟨hv, hvS⟩ => ⟨hv, (hη'_v v hv).symm ▸ hvS⟩⟩
        · rw [hBH_V, hV_B']
          ext v
          simp only [mem_sep_iff, mem_inter_iff]
          exact ⟨fun ⟨hv, hvB, _⟩ => ⟨hv, hη'_v v hv ▸ hvB⟩,
            fun ⟨hv, hvB⟩ => ⟨hv, (hη'_v v hv).symm ▸ hvB,
              η'.imageGraph_le.vertexSet_mono (η'.bijOn_v.mapsTo hv)⟩⟩
        · rw [hAH_E]
          ext e
          simp only [mem_sep_iff]
          exact ⟨fun ⟨he, heS⟩ => ⟨he, hη'_e e he ▸ heS⟩,
            fun ⟨he, heS⟩ => ⟨he, (hη'_e e he).symm ▸ heS⟩⟩
        · rw [hBH_E, hE_B']
          ext e
          simp only [mem_sep_iff, mem_inter_iff]
          exact ⟨fun ⟨he, heB, _⟩ => ⟨he, hη'_e e he ▸ heB⟩,
            fun ⟨he, heB⟩ => ⟨he, (hη'_e e he).symm ▸ heB,
              η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo he)⟩⟩
      · exact hLoc_star S₀ hS₀_star B hsepB hVB_eq
    -- `IsSurfaceArrangement S_seg' α'_disc α'_pt`
    have hArr' : IsSurfaceArrangement S_seg' α'_disc α'_pt := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro B (hB_S₂ | hB_star)
        · rw [hα'_disc_S₂ hB_S₂]
          refine ⟨(hArr.isClosedDisc B hB_S₂.1).1, fun x hx => ?_⟩
          rw [hα'_pt_S₂ (mem_biUnion hB_S₂ hx)]
          exact (hArr.isClosedDisc B hB_S₂.1).2 x hx
        · rw [hα'_disc_star hB_star]
          refine ⟨(harr_star.isClosedDisc B hB_star.1).1, fun x hx => ?_⟩
          rw [hα'_pt_0 (mem_biUnion hB_star.1 hx)]
          exact (harr_star.isClosedDisc B hB_star.1).2 x hx
      · have hinter_star_S₂ : ∀ {B A : Society α β},
            B ∈ S_seg_star → A ∈ S_seg₂ →
            α'_disc B ∩ α'_disc A ⊆ α'_pt '' (B.Ω.bar ∩ A.Ω.bar) := by
          intro B A hB_star hA_S₂ x ⟨hxB, hxA⟩
          rw [hα'_disc_star hB_star] at hxB
          rw [hα'_disc_S₂ hA_S₂] at hxA
          have hx_Δ : x ∈ Δ := hdisc_star_sub B hB_star.1 hxB
          have hx_bdΔ : x ∈ subBd Δ :=
            (inter_disc_subset_subBd_of_not_subset hS hArr hΔ hNorm hA_S₂.1 hA_S₂.2).1 ⟨hxA, hx_Δ⟩
          obtain ⟨v, hvA_bar, rfl⟩ := hNorm A hA_S₂.1 ⟨hx_bdΔ, hxA⟩
          obtain ⟨w, ⟨hwB_bar, hw_star_bar⟩, hw_eq⟩ := hdisc_star_inter_bd B hB_star.1 ⟨hxB, hx_bdΔ⟩
          have hw_eq_0 : α_pt w = α_pt v := by
            rw [← hpt_star_eq w hw_star_bar, hw_eq]
          have hv_seg : v ∈ segregationVertices S_seg := mem_biUnion hA_S₂.1 hvA_bar
          have hw_seg : w ∈ segregationVertices S_seg := (hsoc_star_Ω.1 ▸ hw_star_bar).1
          have hvw : w = v := hArr.injOn_pts hw_seg hv_seg hw_eq_0
          subst hvw
          exact ⟨w, ⟨hwB_bar, hvA_bar⟩, hα'_pt_S₂ (mem_biUnion hA_S₂ hvA_bar)⟩
        rintro B₁ (hB₁_S₂ | hB₁_star) B₂ (hB₂_S₂ | hB₂_star) hne
        · rw [hα'_disc_S₂ hB₁_S₂, hα'_disc_S₂ hB₂_S₂]
          intro x hx
          obtain ⟨v, hv, rfl⟩ := hArr.inter_discs B₁ hB₁_S₂.1 B₂ hB₂_S₂.1 hne hx
          exact ⟨v, hv, hα'_pt_S₂ (mem_biUnion hB₁_S₂ hv.1)⟩
        · rw [Set.inter_comm, Set.inter_comm B₁.Ω.bar]
          exact hinter_star_S₂ hB₂_star hB₁_S₂
        · exact hinter_star_S₂ hB₁_star hB₂_S₂
        · rw [hα'_disc_star hB₁_star, hα'_disc_star hB₂_star]
          intro x hx
          obtain ⟨v, hv, rfl⟩ := harr_star.inter_discs B₁ hB₁_star.1 B₂ hB₂_star.1 hne hx
          exact ⟨v, hv, hα'_pt_0 (mem_biUnion hB₁_star.1 hv.1)⟩
      · rintro B _ x ⟨_, hxbd⟩
        exact (hxbd (hS.2.2 x)).elim
      · have hseg'_cases : ∀ {v : α}, v ∈ segregationVertices S_seg' →
            v ∈ segregationVertices S_seg₂ ∨ v ∈ segregationVertices S_seg_0 := by
          intro v hv
          rcases mem_iUnion₂.mp hv with ⟨B, hB_S₂ | hB_star, hvB⟩
          · exact Or.inl (mem_biUnion hB_S₂ hvB)
          · exact Or.inr (mem_biUnion hB_star.1 hvB)
        have hinj_0_S₂ : ∀ {u v : α},
            u ∈ segregationVertices S_seg_0 → v ∈ segregationVertices S_seg₂ →
            α'_pt u = α'_pt v → u = v := by
          intro u v hu_0 hv_S₂ huv
          by_cases hv_0 : v ∈ segregationVertices S_seg_0
          · rw [hα'_pt_0 hu_0, hα'_pt_0 hv_0] at huv
            exact harr_star.injOn_pts hu_0 hv_0 huv
          · exfalso
            have hv_not_bar_star : v ∉ soc_star.Ω.bar := fun hbar => hv_0 (hbar_0 hbar)
            obtain ⟨A, hA_S₂, hvA_bar⟩ := mem_iUnion₂.mp hv_S₂
            have hv_seg : v ∈ segregationVertices S_seg := mem_biUnion hA_S₂.1 hvA_bar
            have hv_not_bdΔ : α_pt v ∉ subBd Δ := by
              intro hbd
              apply hv_not_bar_star
              rw [hsoc_star_Ω.1]
              exact ⟨hv_seg, hbd⟩
            have hv_bdA : α_pt v ∈ subBd (α_disc A) := (hArr.isClosedDisc A hA_S₂.1).2 v hvA_bar
            have hv_discA : α_pt v ∈ α_disc A :=
              (hArr.isClosedDisc A hA_S₂.1).1.isClosed.closure_subset_iff.mpr Subset.rfl hv_bdA.1
            have hv_not_Δ : α_pt v ∉ Δ := fun hxΔ =>
              hv_not_bdΔ ((inter_disc_subset_subBd_of_not_subset hS hArr hΔ hNorm hA_S₂.1 hA_S₂.2).1
                ⟨hv_discA, hxΔ⟩)
            rw [hα'_pt_0 hu_0, hα'_pt_S₂ hv_S₂] at huv
            exact hv_not_Δ (huv ▸ hpt_star_mem u hu_0)
        intro u hu v hv huv
        rcases hseg'_cases hu with hu_S₂ | hu_0 <;> rcases hseg'_cases hv with hv_S₂ | hv_0
        · rw [hα'_pt_S₂ hu_S₂, hα'_pt_S₂ hv_S₂] at huv
          have hsub : segregationVertices S_seg₂ ⊆ segregationVertices S_seg :=
            biUnion_mono (fun _ h => h.1) (fun _ _ => Subset.rfl)
          exact hArr.injOn_pts (hsub hu_S₂) (hsub hv_S₂) huv
        · exact (hinj_0_S₂ hv_0 hu_S₂ huv.symm).symm
        · exact hinj_0_S₂ hu_0 hv_S₂ huv
        · rw [hα'_pt_0 hu_0, hα'_pt_0 hv_0] at huv
          exact harr_star.injOn_pts hu_0 hv_0 huv
      · have hnat_congr : ∀ {ν₁ ν₂ : α → S} {Ω : CyclicPerm α} {F : Set S},
            (∀ v ∈ Ω.bar, ν₁ v = ν₂ v) → IsNaturalOrderFrom ν₁ Ω F → IsNaturalOrderFrom ν₂ Ω F := by
          intro ν₁ ν₂ Ω F heq ⟨hOArc, φ, hmem, hcw3⟩
          refine ⟨hOArc, φ, fun v hv => heq v hv ▸ hmem v hv, fun v₁ v₂ v₃ hcw => ?_⟩
          obtain ⟨t₁, t₂, t₃, h12, h23, h31, h1, h2, h3⟩ := hcw3 v₁ v₂ v₃ hcw
          have hv1 : v₁ ∈ Ω.bar := hcw.2.1 v₁ (by simp)
          have hv2 : v₂ ∈ Ω.bar := hcw.2.1 v₂ (by simp)
          have hv3 : v₃ ∈ Ω.bar := hcw.2.1 v₃ (by simp)
          exact ⟨t₁, t₂, t₃, h12, h23, h31, h1.trans (heq v₁ hv1),
            h2.trans (heq v₂ hv2), h3.trans (heq v₃ hv3)⟩
        rintro B (hB_S₂ | hB_star)
        · rw [hα'_disc_S₂ hB_S₂]
          exact hnat_congr (fun v hv => (hα'_pt_S₂ (mem_biUnion hB_S₂ hv)).symm)
            (hArr.natural_order B hB_S₂.1)
        · rw [hα'_disc_star hB_star]
          exact hnat_congr (fun v hv => (hα'_pt_0 (mem_biUnion hB_star.1 hv)).symm)
            (harr_star.natural_order B hB_star.1)
    -- `IsCompatibleWith G₀ H η₀ S_seg' α'_disc α'_pt`
    have hHV_mem_star_imp_Δ : ∀ v ∈ H.V, η₀.vMap v ∈ V(soc_star.G) → v ∈ Δ := by
      intro v hvH hv_star
      by_contra hv_not_Δ
      have hv_G' : η'.vMap v ∈ V(G') := η'.imageGraph_le.vertexSet_mono (η'.bijOn_v.mapsTo hvH)
      have hv_u : η'.vMap v ∈ V(subgraphSUnion G' ((fun A : Society α β => A.G) '' S_seg)) := by
        rw [hSeg.1.union_eq]; exact hv_G'
      rw [vertexSet_subgraphSUnion] at hv_u
      obtain ⟨_, ⟨A, hA, rfl⟩, hvA⟩ := mem_iUnion₂.mp hv_u
      have hv_disc : v ∈ α_disc A := (hComp.inter_V_iff A hA v hvH).mpr hvA
      have hA_not : ¬ (α_disc A ⊆ Δ) := fun hsub => hv_not_Δ (hsub hv_disc)
      rw [hη'_v v hvH] at hvA
      have hv_bar_star : η₀.vMap v ∈ soc_star.Ω.bar :=
        (claim_1_of_10_1 hS hJ hG'_le hDisj_E hInter_V hη'_v hSeg hArr hComp
          hΔ hNorm hVJ_Δ hsoc_star_G hsoc_star_Ω hA hA_not).2
          ⟨hv_star, hvA⟩
      have hv_seg : η₀.vMap v ∈ segregationVertices S_seg := (hsoc_star_Ω.1 ▸ hv_bar_star).1
      have hpt_v : α_pt (η₀.vMap v) = v := by
        rw [← hη'_v v hvH]
        exact hComp.pt_eq v hvH (hη'_v v hvH ▸ hv_seg)
      have hv_bdΔ : v ∈ subBd Δ := hpt_v ▸ (hsoc_star_Ω.1 ▸ hv_bar_star).2
      exact hv_not_Δ (hΔ.isClosed.closure_subset_iff.mpr Subset.rfl hv_bdΔ.1)
    have hComp' : IsCompatibleWith G₀ H η₀ S_seg' α'_disc α'_pt := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hvH hv_seg'
        rcases mem_iUnion₂.mp hv_seg' with ⟨B, hB_S₂ | hB_star, hvB⟩
        · rw [hα'_pt_S₂ (mem_biUnion hB_S₂ hvB), ← hη'_v v hvH]
          exact hComp.pt_eq v hvH (hη'_v v hvH ▸ mem_biUnion hB_S₂.1 hvB)
        · have hv_0 : η₀.vMap v ∈ segregationVertices S_seg_0 := mem_biUnion hB_star.1 hvB
          have hvΔ : v ∈ Δ := hHV_mem_star_imp_Δ v hvH (hseg_0_sub_V hv_0)
          rw [hα'_pt_0 hv_0]
          exact hcomp_star.pt_eq v (hV_HΔ.symm ▸ ⟨hvH, hvΔ⟩) hv_0
      · rintro B (hB_S₂ | hB_star)
        · rw [hα'_disc_S₂ hB_S₂, hComp.bd_inter_eq B hB_S₂.1]
          ext v
          simp only [mem_sep_iff]
          exact ⟨fun ⟨hv, hvB⟩ => ⟨hv, hη'_v v hv ▸ hvB⟩,
            fun ⟨hv, hvB⟩ => ⟨hv, (hη'_v v hv).symm ▸ hvB⟩⟩
        · rw [hα'_disc_star hB_star]
          have hsub_bd : subBd (α_disc_star B) ⊆ Δ := fun _ hx =>
            hΔ.isClosed.closure_subset_iff.mpr (hdisc_star_sub B hB_star.1) hx.1
          have hU_eq : H.U ∩ subBd (α_disc_star B) = (H.interSet Δ).U ∩ subBd (α_disc_star B) := by
            rw [hU_HΔ]
            ext x
            simp only [mem_inter_iff]
            exact ⟨fun ⟨hxU, hxbd⟩ => ⟨⟨hxU, hsub_bd hxbd⟩, hxbd⟩, fun ⟨⟨hxU, _⟩, hxbd⟩ =>
                ⟨hxU, hxbd⟩⟩
          rw [hU_eq, hcomp_star.bd_inter_eq B hB_star.1, hV_HΔ]
          ext v
          simp only [mem_sep_iff, mem_inter_iff]
          refine ⟨fun ⟨⟨hvH, _⟩, hvB⟩ => ⟨hvH, hvB⟩, fun ⟨hvH, hvB⟩ => ⟨⟨hvH, ?_⟩, hvB⟩⟩
          exact hHV_mem_star_imp_Δ v hvH ((h3seg_0.1.le B hB_star.1).vertexSet_mono
              (B.bar_subset hvB))
      · rintro B (hB_S₂ | hB_star) v hvH
        · rw [hα'_disc_S₂ hB_S₂, hComp.inter_V_iff B hB_S₂.1 v hvH, hη'_v v hvH]
        · rw [hα'_disc_star hB_star]
          by_cases hvΔ : v ∈ Δ
          · exact hcomp_star.inter_V_iff B hB_star.1 v (hV_HΔ.symm ▸ ⟨hvH, hvΔ⟩)
          · refine ⟨fun hv_disc => (hvΔ (hdisc_star_sub B hB_star.1 hv_disc)).elim,
              fun hvB => (hvΔ (hHV_mem_star_imp_Δ v hvH
                ((h3seg_0.1.le B hB_star.1).vertexSet_mono hvB))).elim⟩
      · rintro B (hB_S₂ | hB_star) e heH
        · rw [hα'_disc_S₂ hB_S₂, hComp.inter_E_iff B hB_S₂.1 e heH, hη'_e e heH]
        · rw [hα'_disc_star hB_star]
          by_cases heΔ : e ⊆ Δ
          · exact hcomp_star.inter_E_iff B hB_star.1 e (hE_HΔ.symm ▸ ⟨heH, heΔ⟩)
          · refine ⟨fun he_disc => (heΔ (he_disc.trans (hdisc_star_sub B hB_star.1))).elim,
              fun heB => ?_⟩
            have he_star : η₀.eMap e ∈ E(soc_star.G) := (h3seg_0.1.le B hB_star.1).edgeSet_mono heB
            rw [hsoc_star_G, edgeSet_subgraphUnion hJ.2.1 hP_le_G₀] at he_star
            have he_G' : η₀.eMap e ∈ E(G') :=
              hη'_e e heH ▸ η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo heH)
            have he_P : η₀.eMap e ∈ E(P_Δ) :=
              he_star.resolve_left (fun heJ => Set.disjoint_left.mp hDisj_E he_G' heJ)
            rw [← hη'_e e heH] at he_P
            change η'.eMap e ∈ E(arrangementPullbackGraph G' S_seg α_disc α_pt Δ) at he_P
            rw [arrangementPullbackGraph, edgeSet_restrict] at he_P
            obtain ⟨A', ⟨hA'_S, hA'_sub⟩, heA'⟩ := mem_iUnion₂.mp he_P.2
            exact (heΔ (((hComp.inter_E_iff A' hA'_S e heH).mpr heA').trans hA'_sub)).elim
    exact ⟨h3seg', hLoc', hArr', hComp'⟩

/-! ## Inductive Bridge Step for (10.1) (pages 49–50) -/

/-- **Inductive bridge step in the proof of (10.1)** (Graph Minors XIV, Section 10, pages 49–50):
given a bridge `J` of `H` in `G₀` with `u ∈ H.V` and `η₀(u) ∈ V(J)`, a `T`-local 3-segregation
`S_seg` of `G'` (the union of `H` and all other bridges), and an arrangement `α` compatible with
`H`, we apply `(9.6)` (`theorem_9_6_proof` with `π = 2`), rule out `(9.6)(iv)(a)` via hypothesis
`(ii)`,
and apply `(8.1)` (`Theorem81Statement`), `(6.1)` (`theorem_6_1_proof`), `(6.5)`
(`theorem_6_5_proof`), and
`(7.3)` (`theorem_7_3_proof`) to construct a `T`-local 3-segregation of `G₀` and an arrangement
compatible with `H`. -/
theorem bridge_step_10_1 {α : Type v} {β : Type w}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    (G₀ G' J : Graph α β) (B_rem : Set (Graph α β))
    (H : Drawing S) (η₀ : SpanEmbedding H G₀) (η' : SpanEmbedding H G')
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (θ beta : ℕ)
    (hV_fin : V(G₀).Finite) (hE_fin : E(G₀).Finite)
    (hRig : IsRigid H) (hMetric : HasTangleMetric H θ T d)
    (hbeta : 12 ≤ beta ∧ Even beta) (hθ : 16 * beta + 17 ≤ θ)
    (hJ : IsBridge G₀ η₀.imageGraph J)
    (hB_rem : ∀ B ∈ B_rem, IsBridge G₀ η₀.imageGraph B)
    (hJ_not_rem : J ∉ B_rem)
    (hJ_eq : J = subgraphSUnion G₀ {J})
    (hG'_eq : G' = subgraphSUnion G₀ {η₀.imageGraph, subgraphSUnion G₀ B_rem})
    (hG'_le : G' ≤ G₀)
    (hG₀_eq : G₀ = subgraphUnion G₀ G' J)
    (hDisj_E : Disjoint E(G') E(J))
    (hInter_V : V(G') ∩ V(J) ⊆ V(η₀.imageGraph))
    (hη'_v : ∀ v ∈ H.V, η'.vMap v = η₀.vMap v)
    (hη'_e : ∀ e ∈ H.E, η'.eMap e = η₀.eMap e)
    (u : S) (huV : u ∈ H.V)
    (hJ_dist : ∀ v ∈ H.V, η₀.vMap v ∈ V(J) → d {u} {v} < beta)
    (hii_no_eye : ∀ (Λ : Set S)
      (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (d' : Set S → Set S → ℕ)
      (η_cl : SpanEmbedding (clearedSubdrawing H Λ) G₀),
      IsLambdaZoneAround H d (3 * beta + 3) {u} Λ →
      IsClearedTangle H T d θ (3 * beta + 3) Λ T' d' →
      IsRigid (clearedSubdrawing H Λ) →
      (∀ v ∈ (clearedSubdrawing H Λ).V, η_cl.vMap v = η₀.vMap v) →
      (∀ e ∈ (clearedSubdrawing H Λ).E, η_cl.eMap e = η₀.eMap e) →
      ¬ IsDrawingEye G₀ (clearedSubdrawing H Λ) η_cl (θ - 4 * (3 * beta + 3) - 2) T' Λ)
    (S_seg : Set (Society α β)) (α_disc : Society α β → Set S) (α_pt : α → S)
    (hSeg : IsThreeSegregation G' S_seg)
    (hLoc : IsTangleLocal G' H η' T S_seg)
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    (hComp : IsCompatibleWith G' H η' S_seg α_disc α_pt) :
    ∃ (S_seg_G : Set (Society α β)) (α_disc_G : Society α β → Set S) (α_pt_G : α → S),
      IsThreeSegregation G₀ S_seg_G ∧ IsTangleLocal G₀ H η₀ T S_seg_G ∧
      IsSurfaceArrangement S_seg_G α_disc_G α_pt_G ∧
      IsCompatibleWith G₀ H η₀ S_seg_G α_disc_G α_pt_G := by
  have huA : ({u} : Set S) ∈ H.A := Or.inl (Or.inl ⟨u, huV, rfl⟩)
  have hB_J : ∀ B ∈ ({J} : Set (Graph α β)), IsBridge G₀ η₀.imageGraph B := by
    rintro B rfl; exact hJ
  have hDisj_B : Disjoint ({J} : Set (Graph α β)) B_rem :=
    Set.disjoint_singleton_left.mpr hJ_not_rem
  -- Step 1: Apply `(9.6)` (`theorem_9_6_proof`) with `π = 2` and `z = {u}`
  obtain ⟨Λ, Δ, T₁, d₁, η_Λ, soc_Λ, soc_star,
      hZone, hCleared, hΔ_disc, hNorm_Δ, hΛ_sub_Δ,
      h96_i, h96_ii, hCout, hRig_Λ,
      hη_Λ_v, hη_Λ_e, _, _, hNat_Λ,
      hsoc_star_G, hsoc_star_Ω, h96_iv⟩ :=
    theorem_9_6_proof G₀ G₀ G' J {J} B_rem H η₀ η' θ 2 beta T d {u}
      S_seg α_disc α_pt hS hConn hV_fin hE_fin hRig hMetric huA
      (by decide) (by decide) hbeta.1 hbeta.2 hθ
      hB_J hB_rem hDisj_B hJ_eq hG'_eq hG₀_eq hη'_v hη'_e hJ_dist
      hSeg hLoc hArr hComp
  -- Step 2: Rule out `(9.6)(iv)(a)` using `hii_no_eye` and `isDrawingEye_of_crookedTransaction`
  have hno_crooked2 : ∀ P_set : Set (Graph α β), soc_star.IsCrookedTransaction P_set →
      P_set.ncard ≠ 2 := by
    rcases h96_iv with ⟨P_set, X, hCrooked, hCard2, hPaths, hX_sub, hEnds, hFreeX⟩ | h_iv_b
    · exfalso
      have heye : IsDrawingEye G₀ (clearedSubdrawing H Λ) η_Λ (θ - 4 * (3 * beta + 3) - 2) T₁ Λ :=
        isDrawingEye_of_crookedTransaction hZone hNat_Λ hCrooked hCard2 hPaths hX_sub hEnds hFreeX
          hCleared.hasMetric.1.2.1
      exact hii_no_eye Λ T₁ d₁ η_Λ hZone hCleared hRig_Λ hη_Λ_v hη_Λ_e heye
    · intro P_set hCr hCardEq
      exact h_iv_b P_set hCr (by omega)
  -- Step 3: By `(6.1)` (`isRigidIn_of_normal_closedDisc`), `H ∩ Δ` is rigid in `Δ`
  have hRig_Δ : IsRigidIn (H.interSet Δ) Δ :=
    isRigidIn_of_normal_closedDisc hS hConn hRig hSeg hArr hComp hΔ_disc hNorm_Δ hCout
  have hVJ_Δ : ∀ v ∈ H.V, η₀.vMap v ∈ V(J) → v ∈ Δ \ subBd Δ := by
    intro v hvV hvJ
    exact h96_ii {v} (Or.inl (Or.inl ⟨v, hvV, rfl⟩)) (hJ_dist v hvV hvJ) (mem_singleton v)
  -- Step 4: Apply `disc_replacement_gluing_10_1` (`(8.1)` and `(6.5)`) to `soc_star` in `Δ`
  obtain ⟨S_seg_star, α_disc_star, α_pt_star, h73_sep, hglue⟩ :=
    disc_replacement_gluing_10_1
      G₀ G' J H η₀ η' T d θ beta S_seg α_disc α_pt Δ soc_star
      hS hMetric hθ hJ hG'_le hG₀_eq hDisj_E hInter_V
      hη'_v hη'_e hSeg hLoc hArr hComp hΔ_disc hNorm_Δ hRig_Δ hVJ_Δ
      hsoc_star_G hsoc_star_Ω hno_crooked2
  -- Step 5: Prove `IsTangleLocal G₀ H η₀ T S_seg_star` using `(7.3)` (`theorem_7_3_proof`) and
  -- `(9.6)(i)`
  have hE_ne : H.E.Nonempty := by
    obtain ⟨C_out, hCout_cir, hCout_sub⟩ := hCout
    obtain ⟨e₀, he₀⟩ := IsCircuit.E_nonempty hCout_cir
    exact ⟨e₀, (H.span_isSubdrawing _ _).2 (hCout_sub.2 he₀)⟩
  have hu_not_E : ({u} : Set S) ∉ H.E := fun huE =>
    (huE.2.1 (mem_singleton u)).2 huV
  have hlocal_star : IsTangleLocal G₀ H η₀ T S_seg_star := by
    intro S₀ hS₀ B hsepB hVB_eq
    rcases h73_sep S₀ hS₀ B hsepB hVB_eq with
      ⟨A_H, B_H, hsep_H, hAH_V, hBH_V, hAH_E, hBH_E, hor_T, _, hAH_Δ⟩
    refine ⟨A_H, B_H, hsep_H, hAH_V, hBH_V, hAH_E, hBH_E, ?_⟩
    rcases hor_T with hAB_in | hBA_in
    · exact hAB_in
    · exfalso
      have hAH_ne_u : A_H.edgeSet ≠ {{u}} := fun h_eq =>
        hu_not_E (hsep_H.left_le.edgeSet_subset (h_eq ▸ mem_singleton {u}))
      obtain ⟨e, he_in_A, hge⟩ :=
        theorem_7_3_proof H θ T d B_H A_H {u} hS hConn hE_ne hMetric huA hBA_in hAH_ne_u
      have heE : e ∈ H.E := hsep_H.left_le.edgeSet_subset he_in_A
      have heA : e ∈ H.A := Or.inl (Or.inr heE)
      have hle : d {u} e ≤ 3 * beta + 6 := h96_i e heA (hAH_Δ e he_in_A)
      omega
  -- Step 6: Glue `S_seg₂` and `S_seg_star` to obtain `S_seg'` and `(α'_disc, α'_pt)`
  rcases hglue hlocal_star with ⟨h3seg', hlocal', harr', hcompat'⟩
  exact ⟨{S₀ ∈ S_seg | ¬ (α_disc S₀ ⊆ Δ)} ∪ S_seg_star,
    gluedArrangementDisc {S₀ ∈ S_seg | ¬ (α_disc S₀ ⊆ Δ)} α_disc α_disc_star,
    gluedArrangementPt {S₀ ∈ S_seg | ¬ (α_disc S₀ ⊆ Δ)} α_pt α_pt_star,
    h3seg', hlocal', harr', hcompat'⟩

/-! ## Theorem (10.1) (pages 49–50) -/

/-- **Graph Minors XIV, (10.1)** (pages 49–50):
"Let $H$ be a 2-cell, rigid drawing in $\Sigma$, and let $\mathscr{T}$ be a respectful tangle
in $H$ of order $\theta$, with metric $d$. Let $H$ be a subgraph of $G$, let $\beta \ge 12$
be an even integer with $\theta \ge 16\beta + 17$, and suppose that* (i) $d(u, v) < \beta$
*for every $H$-path in $G$ with ends $u$, $v$ and* (ii) *if $\mathscr{T}'$ is the tangle of
order $\theta - 4(3\beta + 3) - 2$ obtained from $\mathscr{T}$ by clearing some $(3\beta +
3)$-zone $\Lambda$ such that $H \cap (\Sigma - \Lambda)$ is a rigid drawing in $\Sigma$,
then $\Lambda$ is not an eye of $H \cap (\Sigma - \Lambda)$ in $G$ with respect to
$\mathscr{T}'$.* *Then there is a $\mathscr{T}$-local 3-segregation of $G$ and an
arrangement of it in $\Sigma$ compatible with $H$." -/
theorem theorem_10_1_proof {α : Type v} {β : Type w}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (θ beta : ℕ)
    (hV_fin : V(G).Finite) (hE_fin : E(G).Finite)
    (_h2cell : H.IsTwoCell) (hrigid : IsRigid H)
    (_hT : IsRespectfulDrawingTangle H θ T) (hmetric : HasTangleMetric H θ T d)
    (hbeta : 12 ≤ beta ∧ Even beta) (hθ : 16 * beta + 17 ≤ θ)
    (hi_path : ∀ (P : Graph α β) (u v : S),
      u ∈ H.V → v ∈ H.V →
      IsHPathWithEnds G η.imageGraph P (η.vMap u) (η.vMap v) →
      d {u} {v} < beta)
    (hii_no_eye : ∀ (Λ : Set S)
      (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (d' : Set S → Set S → ℕ)
      (η_cl : SpanEmbedding (clearedSubdrawing H Λ) G),
      IsLambdaZone H d (3 * beta + 3) Λ →
      IsRigid (clearedSubdrawing H Λ) →
      IsClearedTangle H T d θ (3 * beta + 3) Λ T' d' →
      (∀ v ∈ (clearedSubdrawing H Λ).V, η_cl.vMap v = η.vMap v) →
      (∀ e ∈ (clearedSubdrawing H Λ).E, η_cl.eMap e = η.eMap e) →
      ¬ IsDrawingEye G (clearedSubdrawing H Λ) η_cl (θ - 4 * (3 * beta + 3) - 2) T' Λ) :
    ∃ (S_seg : Set (Society α β)) (α_disc : Society α β → Set S) (α_pt : α → S),
      IsThreeSegregation G S_seg ∧ IsTangleLocal G H η T S_seg ∧
      IsSurfaceArrangement S_seg α_disc α_pt ∧ IsCompatibleWith G H η S_seg α_disc α_pt := by
  have : ConnectedSpace S := hConn
  have hd_refl : ∀ x ∈ H.A, d x x = 0 := by
    obtain ⟨_, K, ins, _, _, hd_eq⟩ := hmetric
    intro x hx
    rw [hd_eq x hx x hx]
    simp [tangleMetric]
  -- Proceed by strong induction on `n = |V(G₀)| + |E(G₀)|` for `G₀ ≤ G` with `η₀(H) = η(H)`
  suffices hind : ∀ (n : ℕ) (G₀ : Graph α β) (η₀ : SpanEmbedding H G₀),
      V(G₀).ncard + E(G₀).ncard = n → G₀ ≤ G → η₀.imageGraph = η.imageGraph →
      (∀ v ∈ H.V, η₀.vMap v = η.vMap v) →
      (∀ e ∈ H.E, η₀.eMap e = η.eMap e) →
      ∃ (S_seg : Set (Society α β)) (α_disc : Society α β → Set S) (α_pt : α → S),
        IsThreeSegregation G₀ S_seg ∧ IsTangleLocal G₀ H η₀ T S_seg ∧
        IsSurfaceArrangement S_seg α_disc α_pt ∧ IsCompatibleWith G₀ H η₀ S_seg α_disc α_pt by
    exact hind (V(G).ncard + E(G).ncard) G η rfl (Preorder.le_refl G) rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G₀ η₀ hn hG₀_le hη₀_eq hη₀_v hη₀_e
    have hV₀_fin : V(G₀).Finite := hV_fin.subset hG₀_le.vertexSet_mono
    have hE₀_fin : E(G₀).Finite := hE_fin.subset hG₀_le.edgeSet_mono
    have h17_le_θ : 17 ≤ θ := by omega
    -- Base case: `G₀ = η₀(H)`
    by_cases hbase : G₀ = η₀.imageGraph
    · exact base_case_10_1 hS hConn hV₀_fin hE₀_fin hrigid hmetric h17_le_θ hbase
    · -- Inductive step: decompose `G₀` into a bridge `J` and the union `G'` of `H` and all other
      -- bridges of `H` in `G₀`
      obtain ⟨J, G', B_rem, η', hJ, hB_rem, hJ_not_rem, hJ_eq, hG'_eq, hG'_le, hG₀_eq,
          hDisj_E, hInter_V, hη'_eq, hη'_v, hη'_e, hcard_lt⟩ :=
        exists_bridge_decomposition_of_ne η₀ hV₀_fin hE₀_fin hbase
      rw [hn] at hcard_lt
      have hG'_le_G : G' ≤ G := hG'_le.trans hG₀_le
      have hη'_eq_G : η'.imageGraph = η.imageGraph := hη'_eq.trans hη₀_eq
      have hη'_v_G : ∀ v ∈ H.V, η'.vMap v = η.vMap v :=
        fun v hv => (hη'_v v hv).trans (hη₀_v v hv)
      have hη'_e_G : ∀ e ∈ H.E, η'.eMap e = η.eMap e :=
        fun e he => (hη'_e e he).trans (hη₀_e e he)
      -- Apply the induction hypothesis to `G'`
      obtain ⟨S_seg, α_disc, α_pt, h3seg, hlocal, harr, hcompat⟩ :=
        ih (V(G').ncard + E(G').ncard) hcard_lt G' η' rfl hG'_le_G hη'_eq_G hη'_v_G hη'_e_G
      -- Split on whether `V(H ∩ J)` is empty or contains some `u ∈ V(H)`
      by_cases hVJ : ∃ u ∈ H.V, η₀.vMap u ∈ V(J)
      · rcases hVJ with ⟨u, huV, huJ⟩
        have hJ_dist : ∀ v ∈ H.V, η₀.vMap v ∈ V(J) → d {u} {v} < beta := by
          intro v hvV hvJ
          by_cases huv : u = v
          · subst huv
            rw [hd_refl {u} (Or.inl (Or.inl ⟨u, huV, rfl⟩))]
            omega
          · have hvu_ne : η₀.vMap u ≠ η₀.vMap v :=
              fun hEq => huv (η₀.bijOn_v.injOn huV hvV hEq)
            obtain ⟨P, hP₀⟩ :=
              exists_isHPathWithEnds_of_isBridge hJ huJ hvJ
                (η₀.bijOn_v.mapsTo huV) (η₀.bijOn_v.mapsTo hvV) hvu_ne
            have hP_G : IsHPathWithEnds G η.imageGraph P (η.vMap u) (η.vMap v) := by
              rw [← hη₀_eq, ← hη₀_v u huV, ← hη₀_v v hvV]
              exact isHPathWithEnds_mono hG₀_le hP₀
            exact hi_path P u v huV hvV hP_G
        have hii_G₀ : ∀ (Λ : Set S)
            (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
            (d' : Set S → Set S → ℕ)
            (η_cl₀ : SpanEmbedding (clearedSubdrawing H Λ) G₀),
            IsLambdaZoneAround H d (3 * beta + 3) {u} Λ →
            IsClearedTangle H T d θ (3 * beta + 3) Λ T' d' →
            IsRigid (clearedSubdrawing H Λ) →
            (∀ v ∈ (clearedSubdrawing H Λ).V, η_cl₀.vMap v = η₀.vMap v) →
            (∀ e ∈ (clearedSubdrawing H Λ).E, η_cl₀.eMap e = η₀.eMap e) →
            ¬ IsDrawingEye G₀ (clearedSubdrawing H Λ) η_cl₀ (θ - 4 * (3 * beta + 3) - 2) T' Λ := by
          intro Λ T' d' η_cl₀ hzone hT' hrig hcl_v hcl_e heye₀
          have hSub_cl : (clearedSubdrawing H Λ).IsSubdrawing H :=
            clearedSubdrawing_isSubdrawing H Λ
          have hzone_lam : IsLambdaZone H d (3 * beta + 3) Λ :=
            ⟨{u}, Or.inl (Or.inl ⟨u, huV, rfl⟩), hzone⟩
          exact hii_no_eye Λ T' d' (spanEmbedding_mono hG₀_le η_cl₀) hzone_lam hrig hT'
            (fun v hv => (hcl_v v hv).trans (hη₀_v v (hSub_cl.1 hv)))
            (fun e he => (hcl_e e he).trans (hη₀_e e (hSub_cl.2 he)))
            (isDrawingEye_mono hG₀_le η_cl₀ heye₀)
        exact bridge_step_10_1
          hS hConn G₀ G' J B_rem H η₀ η' T d θ beta hV₀_fin hE₀_fin hrigid hmetric hbeta hθ
          hJ hB_rem hJ_not_rem hJ_eq hG'_eq hG'_le hG₀_eq hDisj_E hInter_V hη'_v hη'_e
          u huV hJ_dist hii_G₀ S_seg α_disc α_pt h3seg hlocal harr hcompat
      · have hVJ_empty : ∀ v ∈ H.V, η₀.vMap v ∉ V(J) := by
          intro v hv hvJ
          exact hVJ ⟨v, hv, hvJ⟩
        exact disjoint_bridge_step_10_1 hV₀_fin hE₀_fin hmetric h17_le_θ hJ hG'_le hG₀_eq
          hDisj_E hInter_V hVJ_empty hη'_v hη'_e h3seg hlocal harr hcompat

/-! ## Theorem (4.1) (page 30) -/

/-- **Graph Minors XIV, (4.1)** (page 30):
"Let $H$ be a 2-cell rigid drawing in a surface $\Sigma$, and let $\mathscr{T}$ be a
respectful tangle in $H$ of order $\theta \ge 209$ with metric $d$. Let $H$ be a subgraph of
$G$, and suppose that* (i) *$d(u, v) \le 3$ for every $H$-path in $G$ with ends $u, v$, and*
(ii) *if $\mathscr{T}'$ is the tangle of order $\theta - 158$ obtained by clearing some
39-zone $\Lambda$ such that $H \cap (\Sigma - \Lambda)$ is a rigid drawing in $\Sigma$, then
$\Lambda$ is not an eye of $H \cap (\Sigma - \Lambda)$ in $G$ with respect to
$\mathscr{T}'$.* *Then there is a $\mathscr{T}$-local 3-segregation of $G$ and an
arrangement of it in $\Sigma$ compatible with $H$."

Proved by setting `β = 12` in `(10.1)` (`theorem_10_1_proof`), since `16 * 12 + 17 = 209`,
`3 * 12 + 3 = 39`, `4 * 39 + 2 = 158`, and `3 < 12`. -/
theorem theorem_4_1_proof {α : Type v} {β : Type w}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (θ : ℕ)
    (hV_fin : V(G).Finite) (hE_fin : E(G).Finite)
    (h2cell : H.IsTwoCell) (hrigid : IsRigid H)
    (hT : IsRespectfulDrawingTangle H θ T) (hmetric : HasTangleMetric H θ T d)
    (hθ : 209 ≤ θ)
    (hi_path : ∀ (P : Graph α β) (u v : S),
      u ∈ H.V → v ∈ H.V →
      IsHPathWithEnds G η.imageGraph P (η.vMap u) (η.vMap v) →
      d {u} {v} ≤ 3)
    (hii_no_eye : ∀ (Λ : Set S)
      (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (d' : Set S → Set S → ℕ)
      (η_cl : SpanEmbedding (clearedSubdrawing H Λ) G),
      IsLambdaZone H d 39 Λ →
      IsRigid (clearedSubdrawing H Λ) →
      IsClearedTangle H T d θ 39 Λ T' d' →
      (∀ v ∈ (clearedSubdrawing H Λ).V, η_cl.vMap v = η.vMap v) →
      (∀ e ∈ (clearedSubdrawing H Λ).E, η_cl.eMap e = η.eMap e) →
      ¬ IsDrawingEye G (clearedSubdrawing H Λ) η_cl (θ - 158) T' Λ) :
    ∃ (S_seg : Set (Society α β)) (α_disc : Society α β → Set S) (α_pt : α → S),
      IsThreeSegregation G S_seg ∧ IsTangleLocal G H η T S_seg ∧
      IsSurfaceArrangement S_seg α_disc α_pt ∧ IsCompatibleWith G H η S_seg α_disc α_pt := by
  -- Set `beta = 12` in `theorem_10_1_proof`
  have hbeta12 : 12 ≤ 12 ∧ Even 12 := ⟨le_rfl, ⟨6, rfl⟩⟩
  have hθ12 : 16 * 12 + 17 ≤ θ := by omega
  have hi_12 : ∀ (P : Graph α β) (u v : S),
      u ∈ H.V → v ∈ H.V →
      IsHPathWithEnds G η.imageGraph P (η.vMap u) (η.vMap v) →
      d {u} {v} < 12 := by
    intro P u v hu hv hP
    have hle := hi_path P u v hu hv hP
    omega
  have hii_12 : ∀ (Λ : Set S)
      (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (d' : Set S → Set S → ℕ)
      (η_cl : SpanEmbedding (clearedSubdrawing H Λ) G),
      IsLambdaZone H d (3 * 12 + 3) Λ →
      IsRigid (clearedSubdrawing H Λ) →
      IsClearedTangle H T d θ (3 * 12 + 3) Λ T' d' →
      (∀ v ∈ (clearedSubdrawing H Λ).V, η_cl.vMap v = η.vMap v) →
      (∀ e ∈ (clearedSubdrawing H Λ).E, η_cl.eMap e = η.eMap e) →
      ¬ IsDrawingEye G (clearedSubdrawing H Λ) η_cl (θ - 4 * (3 * 12 + 3) - 2) T' Λ := by
    intro Λ T' d' η_cl hzone hrig hT' hcl_v hcl_e
    have h39 : 3 * 12 + 3 = 39 := rfl
    have h158 : θ - 4 * (3 * 12 + 3) - 2 = θ - 158 := by omega
    rw [h39] at hzone hT'
    rw [h158]
    exact hii_no_eye Λ T' d' η_cl hzone hrig hT' hcl_v hcl_e
  exact theorem_10_1_proof
    hS hConn G H η T d θ 12 hV_fin hE_fin h2cell hrigid hT hmetric hbeta12 hθ12 hi_12 hii_12

/-! ## Theorem (1.1) (pages 24–25) -/

/-- **Graph Minors XIV, (1.1)** (pages 24–25):
"Let $G$ be a 4-connected graph, and let $H$ be a subgraph of $G$ which is a subdivision of a
simple 3-connected graph. Let $\Sigma$ be a connected surface without boundary, not a
sphere, and let $H$ be drawn in $\Sigma$. Suppose that every closed curve in $\Sigma$ that
meets $H$ at most 208 times is null-homotopic. For such a curve $\phi$, let
$\operatorname{ins}(\phi)$ denote the union of the points of $\Sigma$ appearing in $\phi$
together with all discs in $\Sigma$ with boundary in this set. Then either* (i) *the drawing
of $H$ can be extended to one of $G$, or* (ii) *there is a path of $G$ with distinct ends
$u, v \in V(H)$ and with no other vertex or edge in $H$, such that there is no closed curve
$\phi$ meeting $H$ at most 3 times with $u, v \in \operatorname{ins}(\phi)$, or* (iii)
*there is a circuit $C$ of $H$ bounding an open disc $\Lambda \subseteq \Sigma$, and a point
$x$ of $\Lambda$, and four vertices $a, b, c, d$ of $C$ in order, such that* ... (i) *$H \cap
(\Sigma - \Lambda)$ is a subdivision of a simple 3-connected graph* (ii) *for every $y \in
\Lambda$ there is a closed curve $\phi$ meeting $H$ at most 39 times, with $\{x, y\}
\subseteq \operatorname{ins}(\phi)$* (iii) *$\operatorname{bd}(\Delta) - \Lambda$ meets $H$
at least 4 times, for every closed disc $\Delta \subseteq \Sigma$ with $a, b, c, d \in
\Delta$, and* (iv) *there are two disjoint paths of $G$ with ends $a, c$ and $b, d$ each
meeting $H$ only within $\Lambda \cup \{a, b, c, d\}$." -/
theorem theorem_1_1_proof {α : Type v} {β : Type w}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S) (hnot_sphere : ¬ IsSphere S)
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (hV_fin : V(G).Finite) (hE_fin : E(G).Finite)
    (hG_4conn : 5 ≤ V(G).ncard ∧
      ∀ G₁ G₂ : Graph α β, IsGraphSeparation G G₁ G₂ →
        (V(G₁) ∩ V(G₂)).ncard < 4 → V(G₁) = V(G) ∨ V(G₂) = V(G))
    (hH_subdiv : IsSubdivisionOfSimpleThreeConnected η.imageGraph)
    (hrep : H.IsRepresentative 209) :
    -- `(i)` The drawing of `H` can be extended to one of `G`, OR
    (∃ (Γ_G : GraphDrawing G S), H.IsSubdrawing Γ_G.drawing) ∨
    -- `(ii)` There is an `H`-path in `G` whose ends are not enclosed by any closed curve meeting
    -- `H` at most 3 times, OR
    (∃ (P_G : Graph α β) (u_H v_H : S),
      u_H ∈ H.V ∧ v_H ∈ H.V ∧
      IsHPathWithEnds G η.imageGraph P_G (η.vMap u_H) (η.vMap v_H) ∧
      ¬ ∃ φ : C(Circle, S),
        (range φ ∩ H.U).encard ≤ 3 ∧ u_H ∈ curveIns φ ∧ v_H ∈ curveIns φ) ∨
    -- `(iii)` There is an eye configuration `(C, Λ₀, x, a, b, c, d)` satisfying `(iii)(i)–(iv)`:
    (∃ (C : Drawing S) (Λ₀ : Set S) (x : S) (a b c d_v : S) (P₁ P₂ : Graph α β),
      C.IsCircuit ∧ C.IsSubdrawing H ∧ IsOpenDisc Λ₀ ∧ subBd Λ₀ = C.U ∧ x ∈ Λ₀ ∧
      a ∈ C.V ∧ b ∈ C.V ∧ c ∈ C.V ∧ d_v ∈ C.V ∧
      OccurInCircuitOrder C a b c d_v ∧
      IsSubdivisionOfSimpleThreeConnected (clearedSubdrawing H Λ₀).toGraph ∧
      (∀ y ∈ Λ₀, ∃ φ : C(Circle, S),
        (range φ ∩ H.U).encard ≤ 39 ∧ x ∈ curveIns φ ∧ y ∈ curveIns φ) ∧
      (∀ Δ : Set S, IsClosedDisc Δ → ({a, b, c, d_v} : Set S) ⊆ Δ →
        4 ≤ ((subBd Δ \ Λ₀) ∩ H.U).encard) ∧
      Disjoint V(P₁) V(P₂) ∧
      IsGraphPathWithEnds G P₁ (η.vMap a) (η.vMap c) ∧
      IsGraphPathWithEnds G P₂ (η.vMap b) (η.vMap d_v)) := by
  obtain ⟨T, d, h2cell, hrigid, hT, hmetric, h_ii_from_dist, h_iii_from_eye, h_i_from_3seg⟩ :=
    theorem11TranslationStatement_proved hS hConn hnot_sphere G H η hV_fin hE_fin hG_4conn hH_subdiv
        hrep
  -- Check whether `(10.1)(i)` with `β = 12` holds for all `H`-paths in `G`
  by_cases hi : ∀ (P : Graph α β) (u v : S),
      u ∈ H.V → v ∈ H.V →
      IsHPathWithEnds G η.imageGraph P (η.vMap u) (η.vMap v) →
      d {u} {v} < 12
  · -- Check whether `(10.1)(ii)` with `β = 12` holds for all 39-zones `Λ`
    by_cases hii : ∀ (Λ : Set S)
        (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
        (d' : Set S → Set S → ℕ)
        (η_cl : SpanEmbedding (clearedSubdrawing H Λ) G),
        IsLambdaZone H d 39 Λ →
        IsRigid (clearedSubdrawing H Λ) →
        IsClearedTangle H T d 209 39 Λ T' d' →
        (∀ v ∈ (clearedSubdrawing H Λ).V, η_cl.vMap v = η.vMap v) →
        (∀ e ∈ (clearedSubdrawing H Λ).E, η_cl.eMap e = η.eMap e) →
        ¬ IsDrawingEye G (clearedSubdrawing H Λ) η_cl (209 - 158) T' Λ
    -- Both `(10.1)(i)` and `(10.1)(ii)` hold (`β = 12`): apply `theorem_10_1_proof` to get
    -- `(1.1)(i)`
    · left
      have hbeta12 : 12 ≤ 12 ∧ Even 12 := ⟨le_rfl, ⟨6, rfl⟩⟩
      exact h_i_from_3seg (theorem_10_1_proof
        hS hConn G H η T d 209 12 hV_fin hE_fin h2cell hrigid hT hmetric hbeta12 le_rfl hi hii)
    · -- `(10.1)(ii)` fails: some 39-zone `Λ` is an eye, giving `(1.1)(iii)`
      right; right
      by_contra hnot_iii
      apply hii
      intro Λ T' d' η_cl hzone hrig hT' hv_cl _ heye
      exact hnot_iii (h_iii_from_eye Λ T' d' η_cl hzone hrig hT' hv_cl heye)
  · -- `(10.1)(i)` fails: some `H`-path has `¬ d({u}, {v}) < 12`, giving `(1.1)(ii)`
    right; left
    by_contra hnot_ii
    apply hi
    intro P u v hu hv hP
    by_contra hgt
    exact hnot_ii (h_ii_from_dist P u v hu hv hP hgt)

end PaperLib.GraphMinor.GM14
