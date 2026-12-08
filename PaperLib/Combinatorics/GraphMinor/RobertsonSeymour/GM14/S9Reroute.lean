/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9ReroutePart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9b
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.Form84
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S5
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S6b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S8
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialBasics

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9Reroute`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9ReroutePart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM14
open Set Function Topology Graph PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM06
    PaperLib.GraphMinor.GM09 PaperLib.GraphMinor.GM10
  PaperLib.GraphMinor.GM11 Hypergraph
universe u v w
variable {S : Type w} [TopologicalSpace S]

/-- Construction of the inner society `S₂`, the cylinder neighborhood `N`, the society composition
`soc_star.IsComposition S₂ N`, and the span embedding `η_1 : SpanEmbedding H' N.G` for Graph Minors
XIV, (9.6) (page 49). -/
private theorem cylinder_composition_9_6 [T2Space S] {α : Type u} {β : Type v}
    (hS : IsClosedSurface S)
    {G_amb G' J : Graph α β}
    {H : Drawing S} {η : SpanEmbedding H G_amb} {η' : SpanEmbedding H G'}
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    {Δ Δ₂ : Set S} {soc_star : Society α β}
    (hV_fin : V(G_amb).Finite) (hE_fin : E(G_amb).Finite)
    (hJ_le : J ≤ G_amb) (hG'_le : G' ≤ G_amb)
    (hDisj_E : Disjoint E(G') E(J)) (hInter_V : V(G') ∩ V(J) ⊆ V(η.imageGraph))
    (hη'_v : ∀ v ∈ H.V, η'.vMap v = η.vMap v)
    (hSeg : IsThreeSegregation G' S_seg)
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    (hComp : IsCompatibleWith G' H η' S_seg α_disc α_pt)
    (hΔ : IsClosedDisc Δ) (hΔ₂ : IsClosedDisc Δ₂)
    (hin : Δ₂ ⊆ Δ \ subBd Δ)
    (hNorm_Δ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ))
    (hNorm_Δ₂ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ₂))
    (hVJ_Δ₂ : ∀ v ∈ H.V, η.vMap v ∈ V(J) → v ∈ Δ₂ \ subBd Δ₂)
    (hsoc_star_G : soc_star.G = subgraphUnion G_amb J (arrangementPullbackGraph G' S_seg α_disc α_pt
        Δ))
    (hsoc_star_Ω : IsPullbackPerm S_seg α_pt (subBd Δ) soc_star.Ω) :
    ∃ (S₂ : Society α β) (N : Neighborhood α β)
      (η_1 : SpanEmbedding (H.interSet (Δ \ discInt Δ₂)) N.G),
      S₂.G = subgraphUnion G_amb J (arrangementPullbackGraph G' S_seg α_disc α_pt Δ₂) ∧
      IsPullbackPerm S_seg α_pt (subBd Δ₂) S₂.Ω ∧
      N.G = arrangementPullbackGraph G' S_seg α_disc α_pt (Δ \ discInt Δ₂) ∧
      N.Ω = soc_star.Ω ∧
      N.Ω₀ = S₂.Ω ∧
      soc_star.IsComposition S₂ N ∧
      (∀ v ∈ (H.interSet (Δ \ discInt Δ₂)).V, η_1.vMap v = η'.vMap v) ∧
      (∀ e ∈ (H.interSet (Δ \ discInt Δ₂)).E, η_1.eMap e = η'.eMap e) ∧
      (H.interSet (Δ \ discInt Δ₂)).V = H.V ∩ (Δ \ discInt Δ₂) ∧
      (H.interSet (Δ \ discInt Δ₂)).U = H.U ∩ (Δ \ discInt Δ₂) ∧
      (H.interSet (Δ \ discInt Δ₂)).E = {e ∈ H.E | e ⊆ Δ \ discInt Δ₂} := by
  classical
  let Cyl := Δ \ discInt Δ₂
  let P_Δ := arrangementPullbackGraph G' S_seg α_disc α_pt Δ
  let P_Δ₂ := arrangementPullbackGraph G' S_seg α_disc α_pt Δ₂
  let P_Cyl := arrangementPullbackGraph G' S_seg α_disc α_pt Cyl
  obtain ⟨hCyl_cl, hCyl_bd, _⟩ :=
    cylinder_closed_and_subBd hS hΔ hΔ₂ hin
  have hbd_sub_Cyl : subBd Δ ∪ subBd Δ₂ ⊆ Cyl := by
    rw [← hCyl_bd]
    exact fun x hx => hCyl_cl.closure_subset_iff.mpr Subset.rfl hx.1
  have hbdΔ_sub_Cyl : subBd Δ ⊆ Cyl := subset_union_left.trans hbd_sub_Cyl
  have hbdΔ₂_sub_Cyl : subBd Δ₂ ⊆ Cyl := subset_union_right.trans hbd_sub_Cyl
  have hP_le : ∀ X : Set S, arrangementPullbackGraph G' S_seg α_disc α_pt X ≤ G' :=
    fun X => Graph.restrict_le.trans (G'.induce_le inter_subset_right)
  have hP_Δ_le_amb : P_Δ ≤ G_amb := (hP_le Δ).trans hG'_le
  have hP_Δ₂_le_amb : P_Δ₂ ≤ G_amb := (hP_le Δ₂).trans hG'_le
  have hP_Cyl_le_amb : P_Cyl ≤ G_amb := (hP_le Cyl).trans hG'_le
  have hseg_sub_G' : segregationVertices S_seg ⊆ V(G') := by
    intro x hx
    obtain ⟨A, hA, hx_bar⟩ := mem_iUnion₂.mp hx
    exact (hSeg.1.le A hA).vertexSet_mono (A.bar_subset hx_bar)
  have hbar_sub_pull : ∀ {F X : Set S} {Ω : CyclicPerm α},
      IsPullbackPerm S_seg α_pt F Ω → F ⊆ X →
      Ω.bar ⊆ V(arrangementPullbackGraph G' S_seg α_disc α_pt X) := by
    intro F X Ω hPull hFX x hx
    rw [hPull.1] at hx
    simp only [arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce, mem_inter_iff,
      mem_union, mem_sep_iff]
    exact ⟨Or.inr ⟨hx.1, hFX hx.2⟩, hseg_sub_G' hx.1⟩
  have hF₂_OArc : IsOArc (subBd Δ₂) :=
    IsClosedDisc.subBd_eq_discBd hS hΔ₂ ▸ hΔ₂.isOArc_discBd
  obtain ⟨Ω₂, hPull₂⟩ := exists_pullbackPerm hSeg.1 hArr hF₂_OArc
  let G₂ := subgraphUnion G_amb J P_Δ₂
  have hG₂_le_amb : G₂ ≤ G_amb := subgraphUnion_le hJ_le hP_Δ₂_le_amb
  have hbdΔ₂_sub_Δ₂ : subBd Δ₂ ⊆ Δ₂ :=
    IsClosedDisc.subBd_eq_discBd hS hΔ₂ ▸ Surface.discBd_subset Δ₂
  have hΩ₂_sub_PΔ₂ : Ω₂.bar ⊆ V(P_Δ₂) := hbar_sub_pull hPull₂ hbdΔ₂_sub_Δ₂
  have hΩ₂_sub_G₂ : Ω₂.bar ⊆ V(G₂) :=
    hΩ₂_sub_PΔ₂.trans (le_subgraphUnion_right hJ_le hP_Δ₂_le_amb).vertexSet_mono
  have hΩ₂_sub_PCyl : Ω₂.bar ⊆ V(P_Cyl) :=
    hbar_sub_pull hPull₂ hbdΔ₂_sub_Cyl
  have hΩ_star_sub_PCyl : soc_star.Ω.bar ⊆ V(P_Cyl) :=
    hbar_sub_pull hsoc_star_Ω hbdΔ_sub_Cyl
  let S₂ : Society α β :=
    ⟨G₂, Ω₂, hV_fin.subset hG₂_le_amb.vertexSet_mono,
      hE_fin.subset hG₂_le_amb.edgeSet_mono, hΩ₂_sub_G₂⟩
  let N : Neighborhood α β :=
    ⟨P_Cyl, soc_star.Ω, Ω₂, hV_fin.subset hP_Cyl_le_amb.vertexSet_mono,
      hE_fin.subset hP_Cyl_le_amb.edgeSet_mono, hΩ_star_sub_PCyl, hΩ₂_sub_PCyl⟩
  -- Decomposition of `Δ` into `Δ₂` and `Cyl`
  have hΔ_union : Δ = Δ₂ ∪ Cyl := by
    ext p
    refine ⟨fun hp => ?_, fun h => h.elim (fun h₂ => (hin h₂).1) (fun hc => hc.1)⟩
    by_cases hp_int : p ∈ discInt Δ₂
    · exact Or.inl hp_int.1
    · exact Or.inr ⟨hp, hp_int⟩
  have hA_iff : ∀ {A : Society α β}, A ∈ S_seg →
      (α_disc A ⊆ Δ ↔ (α_disc A ⊆ Δ₂ ∨ α_disc A ⊆ Cyl)) ∧
      ¬ (α_disc A ⊆ Δ₂ ∧ α_disc A ⊆ Cyl) := by
    intro A hA
    obtain ⟨hcyl_iff, _⟩ := disc_subset_cyl_iff hS hArr hΔ hΔ₂ hNorm_Δ hNorm_Δ₂ hA
    refine ⟨⟨fun hsub_Δ => ?_, fun h => h.elim (fun h₂ => h₂.trans fun _ hx => (hin hx).1)
      (fun hc => (hcyl_iff.mp hc).1)⟩, fun ⟨h₂, hc⟩ => (hcyl_iff.mp hc).2 h₂⟩
    by_cases h₂ : α_disc A ⊆ Δ₂
    · exact Or.inl h₂
    · exact Or.inr (hcyl_iff.mpr ⟨hsub_Δ, h₂⟩)
  have hVP_union : V(P_Δ) = V(P_Δ₂) ∪ V(P_Cyl) := by
    ext x
    simp only [P_Δ, P_Δ₂, P_Cyl, arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce,
      mem_union, mem_inter_iff, mem_iUnion, mem_sep_iff]
    constructor
    · rintro ⟨(⟨A, ⟨hA, hA_Δ⟩, hxA⟩ | ⟨hx_seg, hx_Δ⟩), hxG'⟩
      · rcases (hA_iff hA).1.mp hA_Δ with hA_Δ₂ | hA_Cyl
        · exact Or.inl ⟨Or.inl ⟨A, ⟨hA, hA_Δ₂⟩, hxA⟩, hxG'⟩
        · exact Or.inr ⟨Or.inl ⟨A, ⟨hA, hA_Cyl⟩, hxA⟩, hxG'⟩
      · rw [hΔ_union] at hx_Δ
        rcases hx_Δ with hx_Δ₂ | hx_Cyl
        · exact Or.inl ⟨Or.inr ⟨hx_seg, hx_Δ₂⟩, hxG'⟩
        · exact Or.inr ⟨Or.inr ⟨hx_seg, hx_Cyl⟩, hxG'⟩
    · rintro (⟨(⟨A, ⟨hA, hA_Δ₂⟩, hxA⟩ | ⟨hx_seg, hx_Δ₂⟩), hxG'⟩ |
              ⟨(⟨A, ⟨hA, hA_Cyl⟩, hxA⟩ | ⟨hx_seg, hx_Cyl⟩), hxG'⟩)
      · exact ⟨Or.inl ⟨A, ⟨hA, (hA_iff hA).1.mpr (Or.inl hA_Δ₂)⟩, hxA⟩, hxG'⟩
      · exact ⟨Or.inr ⟨hx_seg, (hin hx_Δ₂).1⟩, hxG'⟩
      · exact ⟨Or.inl ⟨A, ⟨hA, (hA_iff hA).1.mpr (Or.inr hA_Cyl)⟩, hxA⟩, hxG'⟩
      · exact ⟨Or.inr ⟨hx_seg, hx_Cyl.1⟩, hxG'⟩
  have hEP_eq : ∀ X : Set S,
      E(arrangementPullbackGraph G' S_seg α_disc α_pt X) =
        ⋃ A ∈ {A ∈ S_seg | α_disc A ⊆ X}, E(A.G) := by
    intro X
    ext e
    simp only [arrangementPullbackGraph, edgeSet_restrict, mem_inter_iff, edgeSet_induce]
    refine ⟨fun h => h.2, fun he => ⟨?_, he⟩⟩
    obtain ⟨A, ⟨hA, hA_X⟩, heA⟩ := mem_iUnion₂.mp he
    obtain ⟨u, v, huv⟩ := A.G.exists_isLink_of_mem_edgeSet heA
    have huv_G' : G'.IsLink e u v := huv.mono (hSeg.1.le A hA)
    exact ⟨u, v, huv_G',
      ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA, hA_X⟩, huv.left_mem⟩), huv_G'.left_mem⟩,
      ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA, hA_X⟩, huv.right_mem⟩), huv_G'.right_mem⟩⟩
  have hEP_union : E(P_Δ) = E(P_Δ₂) ∪ E(P_Cyl) := by
    rw [hEP_eq Δ, hEP_eq Δ₂, hEP_eq Cyl]
    ext e
    simp only [mem_union, mem_iUnion, mem_sep_iff]
    constructor
    · rintro ⟨A, ⟨hA, hA_Δ⟩, heA⟩
      rcases (hA_iff hA).1.mp hA_Δ with hA_Δ₂ | hA_Cyl
      · exact Or.inl ⟨A, ⟨hA, hA_Δ₂⟩, heA⟩
      · exact Or.inr ⟨A, ⟨hA, hA_Cyl⟩, heA⟩
    · rintro (⟨A, ⟨hA, hA_Δ₂⟩, heA⟩ | ⟨A, ⟨hA, hA_Cyl⟩, heA⟩)
      · exact ⟨A, ⟨hA, (hA_iff hA).1.mpr (Or.inl hA_Δ₂)⟩, heA⟩
      · exact ⟨A, ⟨hA, (hA_iff hA).1.mpr (Or.inr hA_Cyl)⟩, heA⟩
  have hEP_disj : Disjoint E(P_Δ₂) E(P_Cyl) := by
    rw [hEP_eq Δ₂, hEP_eq Cyl]
    refine Set.disjoint_left.mpr fun e he₁ he₂ => ?_
    obtain ⟨A₁, ⟨hA₁, hA₁_Δ₂⟩, heA₁⟩ := mem_iUnion₂.mp he₁
    obtain ⟨A₂, ⟨hA₂, hA₂_Cyl⟩, heA₂⟩ := mem_iUnion₂.mp he₂
    have hne : A₁ ≠ A₂ := fun hEq => (hA_iff hA₁).2 ⟨hA₁_Δ₂, hEq ▸ hA₂_Cyl⟩
    exact Set.disjoint_left.mp (hSeg.1.edge_disjoint A₁ hA₁ A₂ hA₂ hne) heA₁ heA₂
  have hstar_le_amb : soc_star.G ≤ G_amb := by
    rw [hsoc_star_G]
    exact subgraphUnion_le hJ_le hP_Δ_le_amb
  have hV_sep_union : V(S₂.G) ∪ V(P_Cyl) = V(soc_star.G) := by
    change V(G₂) ∪ V(P_Cyl) = V(soc_star.G)
    rw [hsoc_star_G, vertexSet_subgraphUnion, vertexSet_subgraphUnion, hVP_union, Set.union_assoc]
  have hE_sep_union : E(S₂.G) ∪ E(P_Cyl) = E(soc_star.G) := by
    change E(G₂) ∪ E(P_Cyl) = E(soc_star.G)
    rw [hsoc_star_G, edgeSet_subgraphUnion hJ_le hP_Δ_le_amb,
      edgeSet_subgraphUnion hJ_le hP_Δ₂_le_amb, hEP_union, Set.union_assoc]
  have hE_sep_disj : Disjoint E(S₂.G) E(P_Cyl) := by
    change Disjoint E(G₂) E(P_Cyl)
    rw [edgeSet_subgraphUnion hJ_le hP_Δ₂_le_amb]
    refine Disjoint.union_left ?_ hEP_disj
    exact Disjoint.mono_right (hP_le Cyl).edgeSet_mono hDisj_E.symm
  have hS₂_le_star : S₂.G ≤ soc_star.G :=
    ⟨hV_sep_union ▸ subset_union_left, fun _ _ _ hlink =>
      (hstar_le_amb.isLink_iff (hE_sep_union ▸ Or.inl hlink.edge_mem)).mpr
        (hlink.mono hG₂_le_amb)⟩
  have hPCyl_le_star : P_Cyl ≤ soc_star.G :=
    ⟨hV_sep_union ▸ subset_union_right, fun _ _ _ hlink =>
      (hstar_le_amb.isLink_iff (hE_sep_union ▸ Or.inr hlink.edge_mem)).mpr
        (hlink.mono hP_Cyl_le_amb)⟩
  have hseg_in_bar : ∀ {A : Society α β}, A ∈ S_seg →
      ∀ {x : α}, x ∈ V(A.G) → x ∈ segregationVertices S_seg → x ∈ A.Ω.bar := by
    intro A hA x hxA hx_seg
    obtain ⟨A', hA', hx_bar'⟩ := mem_iUnion₂.mp hx_seg
    by_cases hEq : A = A'
    · subst hEq; exact hx_bar'
    · exact (hSeg.1.vertex_inter_subset A hA A' hA' hEq ⟨hxA, A'.bar_subset hx_bar'⟩).1
  have hbar_pt_in_disc : ∀ {A : Society α β}, A ∈ S_seg →
      ∀ {x : α}, x ∈ A.Ω.bar → α_pt x ∈ α_disc A := by
    intro A hA x hx_bar
    obtain ⟨hD, hD_bd⟩ := hArr.isClosedDisc A hA
    exact hD.isClosed.closure_subset_iff.mpr Subset.rfl (hD_bd x hx_bar).1
  have hV_inter_eq : S₂.Ω.bar = V(S₂.G) ∩ V(P_Cyl) := by
    refine Subset.antisymm (subset_inter hΩ₂_sub_G₂ hΩ₂_sub_PCyl) ?_
    rintro x ⟨hx_G₂, hx_Cyl⟩
    change x ∈ V(G₂) at hx_G₂
    rw [vertexSet_subgraphUnion] at hx_G₂
    have hx_PCyl' : (∃ A ∈ S_seg, α_disc A ⊆ Cyl ∧ x ∈ V(A.G)) ∨
        (x ∈ segregationVertices S_seg ∧ α_pt x ∈ Cyl) := by
      simp only [P_Cyl, arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce,
        mem_inter_iff, mem_union, mem_iUnion, mem_sep_iff] at hx_Cyl
      rcases hx_Cyl.1 with ⟨A, ⟨hA, hA_Cyl⟩, hxA⟩ | h2
      · exact Or.inl ⟨A, hA, hA_Cyl, hxA⟩
      · exact Or.inr h2
    rcases hx_G₂ with hx_J | hx_PΔ₂
    · exfalso
      have hx_G' : x ∈ V(G') := (hP_le Cyl).vertexSet_mono hx_Cyl
      obtain ⟨v, hvH, rfl⟩ := η.bijOn_v.surjOn (hInter_V ⟨hx_G', hx_J⟩)
      have hv_int₂ : v ∈ discInt Δ₂ := by
        rw [discInt, ← IsClosedDisc.subBd_eq_discBd hS hΔ₂]
        exact hVJ_Δ₂ v hvH hx_J
      have hv_Cyl : v ∈ Cyl := by
        rcases hx_PCyl' with ⟨A, hA, hA_Cyl, hvA⟩ | ⟨hv_seg, hv_pt_Cyl⟩
        · rw [← hη'_v v hvH, ← hComp.inter_V_iff A hA v hvH] at hvA
          exact hA_Cyl hvA
        · have hpt : α_pt (η'.vMap v) = v := hComp.pt_eq v hvH (hη'_v v hvH ▸ hv_seg)
          rwa [← hη'_v v hvH, hpt] at hv_pt_Cyl
      exact hv_Cyl.2 hv_int₂
    · have hx_PΔ₂' : (∃ A ∈ S_seg, α_disc A ⊆ Δ₂ ∧ x ∈ V(A.G)) ∨
          (x ∈ segregationVertices S_seg ∧ α_pt x ∈ Δ₂) := by
        simp only [P_Δ₂, arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce,
          mem_inter_iff, mem_union, mem_iUnion, mem_sep_iff] at hx_PΔ₂
        rcases hx_PΔ₂.1 with ⟨A, ⟨hA, hA_Δ₂⟩, hxA⟩ | h2
        · exact Or.inl ⟨A, hA, hA_Δ₂, hxA⟩
        · exact Or.inr h2
      have hx_seg_both : x ∈ segregationVertices S_seg ∧ α_pt x ∈ Δ₂ ∧ α_pt x ∈ Cyl := by
        rcases hx_PΔ₂' with ⟨A₁, hA₁, hA₁_Δ₂, hxA₁⟩ | ⟨hx_seg, hx_Δ₂⟩ <;>
          rcases hx_PCyl' with ⟨A₂, hA₂, hA₂_Cyl, hxA₂⟩ | ⟨hx_seg', hx_Cyl'⟩
        · have hne : A₁ ≠ A₂ := fun hEq => (hA_iff hA₁).2 ⟨hA₁_Δ₂, hEq ▸ hA₂_Cyl⟩
          have hbars := hSeg.1.vertex_inter_subset A₁ hA₁ A₂ hA₂ hne ⟨hxA₁, hxA₂⟩
          exact ⟨mem_biUnion hA₁ hbars.1,
            hA₁_Δ₂ (hbar_pt_in_disc hA₁ hbars.1),
            hA₂_Cyl (hbar_pt_in_disc hA₂ hbars.2)⟩
        · have hbar₁ := hseg_in_bar hA₁ hxA₁ hx_seg'
          exact ⟨hx_seg', hA₁_Δ₂ (hbar_pt_in_disc hA₁ hbar₁), hx_Cyl'⟩
        · have hbar₂ := hseg_in_bar hA₂ hxA₂ hx_seg
          exact ⟨hx_seg, hx_Δ₂, hA₂_Cyl (hbar_pt_in_disc hA₂ hbar₂)⟩
        · exact ⟨hx_seg, hx_Δ₂, hx_Cyl'⟩
      change x ∈ Ω₂.bar
      rw [hPull₂.1]
      refine ⟨hx_seg_both.1, ?_⟩
      rw [IsClosedDisc.subBd_eq_discBd hS hΔ₂]
      by_contra hx_not_bd₂
      exact hx_seg_both.2.2.2 ⟨hx_seg_both.2.1, hx_not_bd₂⟩
  have hComp_soc : soc_star.IsComposition S₂ N :=
    ⟨⟨⟨hS₂_le_star, hPCyl_le_star, hV_sep_union, hE_sep_union, hE_sep_disj⟩, hΩ_star_sub_PCyl⟩,
      rfl, rfl, hV_inter_eq⟩
  -- Construct `η_1 : SpanEmbedding (H.interSet Cyl) P_Cyl`
  have hEdges_Cyl : ∀ e ∈ H.E, (e ∩ Cyl).Nonempty →
      ∃ A ∈ S_seg, α_disc A ⊆ Cyl ∧ η'.eMap e ∈ E(A.G) ∧ e ⊆ Cyl := by
    rintro e he ⟨p, hpe, hpCyl⟩
    have he_G' : η'.eMap e ∈ E(G') := η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo he)
    have he_u : η'.eMap e ∈ E(subgraphSUnion G' ((fun A : Society α β => A.G) '' S_seg)) := by
      rw [hSeg.1.union_eq]; exact he_G'
    rw [edgeSet_subgraphSUnion (by rintro _ ⟨A, hA, rfl⟩; exact hSeg.1.le A hA)] at he_u
    obtain ⟨_, ⟨A, hA, rfl⟩, heA⟩ := mem_iUnion₂.mp he_u
    have he_disc : e ⊆ α_disc A := (hComp.inter_E_iff A hA e he).mpr heA
    have hA_sub : α_disc A ⊆ Cyl := by
      by_contra hnot
      obtain ⟨_, hbar⟩ :=
        disc_subset_cyl_iff hS hArr hΔ hΔ₂ hNorm_Δ hNorm_Δ₂ hA
      obtain ⟨y, hy_bar, rfl⟩ := (hbar hnot).2 ⟨he_disc hpe, hpCyl⟩
      have hx_bdA : α_pt y ∈ H.U ∩ subBd (α_disc A) :=
        ⟨(he.2.1 hpe).1, (hArr.isClosedDisc A hA).2 y hy_bar⟩
      rw [hComp.bd_inter_eq A hA] at hx_bdA
      exact (he.2.1 hpe).2 hx_bdA.1
    exact ⟨A, hA, hA_sub, heA, he_disc.trans hA_sub⟩
  obtain ⟨hV_HCyl, hU_HCyl⟩ :=
    interSet_V_and_U_of_edges hCyl_cl (fun e he hne => (hEdges_Cyl e he hne).choose_spec.2.2.2)
  have hE_HCyl : (H.interSet Cyl).E = {e ∈ H.E | e ⊆ Cyl} := by
    change (H.span _ _).E = _
    rw [H.span_E]
    ext e
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto
  have hHV_Cyl_mem_P : ∀ v ∈ H.V, v ∈ Cyl → η'.vMap v ∈ V(P_Cyl) := by
    intro v hvH hvCyl
    have hv_G' : η'.vMap v ∈ V(G') := η'.imageGraph_le.vertexSet_mono (η'.bijOn_v.mapsTo hvH)
    have hv_u : η'.vMap v ∈ V(subgraphSUnion G' ((fun A : Society α β => A.G) '' S_seg)) := by
      rw [hSeg.1.union_eq]; exact hv_G'
    rw [vertexSet_subgraphSUnion] at hv_u
    obtain ⟨_, ⟨A, hA, rfl⟩, hvA⟩ := mem_iUnion₂.mp hv_u
    have hv_disc : v ∈ α_disc A := (hComp.inter_V_iff A hA v hvH).mpr hvA
    change η'.vMap v ∈ V(arrangementPullbackGraph G' S_seg α_disc α_pt Cyl)
    rw [arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce]
    by_cases hA_sub : α_disc A ⊆ Cyl
    · exact ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA, hA_sub⟩, hvA⟩), hv_G'⟩
    · obtain ⟨_, hbar⟩ :=
        disc_subset_cyl_iff hS hArr hΔ hΔ₂ hNorm_Δ hNorm_Δ₂ hA
      obtain ⟨y, hy_bar, rfl⟩ := (hbar hA_sub).2 ⟨hv_disc, hvCyl⟩
      have hv_bdA : α_pt y ∈ H.U ∩ subBd (α_disc A) :=
        ⟨H.V_subset_U hvH, (hArr.isClosedDisc A hA).2 y hy_bar⟩
      rw [hComp.bd_inter_eq A hA] at hv_bdA
      have hv_seg : η'.vMap (α_pt y) ∈ segregationVertices S_seg := mem_biUnion hA hv_bdA.2
      have hpt_eq : α_pt (η'.vMap (α_pt y)) = α_pt y := hComp.pt_eq (α_pt y) hvH hv_seg
      exact ⟨Or.inr ⟨hv_seg, hpt_eq.symm ▸ hvCyl⟩, hv_G'⟩
  let η_1₀ : SpanEmbedding (H.interSet Cyl) G' :=
    restrictSpan η' (H.V ∩ Cyl) {e | e ∈ H.E ∧ e ⊆ Cyl}
  have hle_PCyl : η_1₀.imageGraph ≤ P_Cyl := by
    refine ⟨?_, fun b x y hlink => ?_⟩
    · rw [← η_1₀.bijOn_v.image_eq, hV_HCyl]
      rintro _ ⟨v, ⟨hvH, hvCyl⟩, rfl⟩
      exact hHV_Cyl_mem_P v hvH hvCyl
    · have hb_im : b ∈ E(η_1₀.imageGraph) := hlink.edge_mem
      rw [← η_1₀.bijOn_e.image_eq, hE_HCyl] at hb_im
      obtain ⟨e, ⟨heH, he_sub⟩, rfl⟩ := hb_im
      obtain ⟨p, hp⟩ := heH.1
      obtain ⟨A, hA, hA_sub, heA, _⟩ := hEdges_Cyl e heH ⟨p, hp, he_sub hp⟩
      have hb_PCyl : η'.eMap e ∈ E(P_Cyl) := by
        rw [hEP_eq Cyl]
        exact mem_iUnion₂.mpr ⟨A, ⟨hA, hA_sub⟩, heA⟩
      exact ((hP_le Cyl).isLink_iff hb_PCyl).mpr (hlink.mono η_1₀.imageGraph_le)
  let η_1 : SpanEmbedding (H.interSet Cyl) N.G :=
    { η_1₀ with imageGraph_le := hle_PCyl }
  exact ⟨S₂, N, η_1, rfl, hPull₂, rfl, rfl, rfl, hComp_soc,
    fun _ _ => rfl, fun _ _ => rfl, hV_HCyl, hU_HCyl, hE_HCyl⟩

/-- A graph with a single vertex `u` and no edges. -/
private abbrev oneVertexGraph {α : Type u} {β : Type v} (u : α) : Graph α β where
  vertexSet := {u}
  edgeSet := ∅
  IsLink _ _ _ := False
  isLink_symm _ _ := ⟨fun _ _ h => h.elim⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h := h.elim
  edge_mem_iff_exists_isLink _ := ⟨False.elim, fun ⟨_, _, h⟩ => h.elim⟩
  left_mem_of_isLink _ _ _ h := h.elim

/-- The cyclic permutation on a singleton `{u}`. -/
private abbrev singletonCyclicPerm {α : Type u} (u : α) : CyclicPerm α where
  bar := {u}
  toFun := id
  finite_bar := finite_singleton u
  bijOn := bijOn_id {u}
  single_orbit x hx y hy := by
    rw [mem_singleton_iff] at hx hy
    subst hx hy
    exact ⟨0, rfl⟩

/-- The trivial 1-vertex society `({u}, ∅)` with cyclic permutation `{u}`. -/
private abbrev oneVertexSociety {α : Type u} {β : Type v} (u : α) : Society α β where
  G := oneVertexGraph u
  Ω := singletonCyclicPerm u
  finite_V := finite_singleton u
  finite_E := finite_empty
  bar_subset := Subset.rfl

@[simp]
private theorem oneVertexSociety_V {α : Type u} {β : Type v} (u : α) :
    V((oneVertexSociety u : Society α β).G) = {u} := rfl

@[simp]
private theorem oneVertexSociety_E {α : Type u} {β : Type v} (u : α) :
    E((oneVertexSociety u : Society α β).G) = ∅ := rfl

@[simp]
private theorem oneVertexSociety_bar {α : Type u} {β : Type v} (u : α) :
    (oneVertexSociety u : Society α β).Ω.bar = {u} := rfl

private theorem oneVertexSociety_inj {α : Type u} {β : Type v} :
    Function.Injective (oneVertexSociety : α → Society α β) := by
  intro u v h
  have hV : V((oneVertexSociety u : Society α β).G) = V((oneVertexSociety v : Society α β).G) := by
    rw [h]
  rw [oneVertexSociety_V, oneVertexSociety_V] at hV
  exact Set.singleton_eq_singleton_iff.mp hV

/-- If `F` is a finite set and `g : γ → ℝ` is positive on `F`, there is `ε > 0` with `ε < g x` for
all `x ∈ F`. -/
private theorem exists_pos_lt_of_finite {γ : Type*} {F : Set γ} (hF : F.Finite)
    {g : γ → ℝ} (hg : ∀ x ∈ F, 0 < g x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ F, ε < g x := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h => h.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨ε, hε, hlt⟩ := ih (fun x hx => hg x (mem_insert_of_mem a hx))
    have hga : 0 < g a := hg a (mem_insert a s)
    refine ⟨min ε (g a / 2), lt_min hε (half_pos hga), ?_⟩
    rintro x (rfl | hxs)
    · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hga)
    · exact lt_of_le_of_lt (min_le_left _ _) (hlt x hxs)

/-- Construction of the 3-segregation `S_seg_1` of `N.G` and its compatible surface arrangement
`(α_disc_1, α_pt)` in the cylinder `Δ \ discInt Δ₂` for Graph Minors XIV, (9.6) (page 49). -/
private theorem cylinder_segregation_9_6 [T2Space S] {α : Type u} {β : Type v}
    (hS : IsClosedSurface S)
    {G' : Graph α β} {H : Drawing S} {η' : SpanEmbedding H G'}
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    {Δ Δ₂ : Set S} {N : Neighborhood α β}
    {η_1 : SpanEmbedding (H.interSet (Δ \ discInt Δ₂)) N.G}
    (hSeg : IsThreeSegregation G' S_seg)
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    (hComp : IsCompatibleWith G' H η' S_seg α_disc α_pt)
    (hΔ : IsClosedDisc Δ) (hΔ₂ : IsClosedDisc Δ₂)
    (hin : Δ₂ ⊆ Δ \ subBd Δ)
    (hNorm_Δ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ))
    (hNorm_Δ₂ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ₂))
    (hN_G : N.G = arrangementPullbackGraph G' S_seg α_disc α_pt (Δ \ discInt Δ₂))
    (hPull_Ω : IsPullbackPerm S_seg α_pt (subBd Δ) N.Ω)
    (hPull_Ω₀ : IsPullbackPerm S_seg α_pt (subBd Δ₂) N.Ω₀)
    (hη_1_v : ∀ v ∈ (H.interSet (Δ \ discInt Δ₂)).V, η_1.vMap v = η'.vMap v)
    (hη_1_e : ∀ e ∈ (H.interSet (Δ \ discInt Δ₂)).E, η_1.eMap e = η'.eMap e)
    (hV_H' : (H.interSet (Δ \ discInt Δ₂)).V = H.V ∩ (Δ \ discInt Δ₂))
    (hU_H' : (H.interSet (Δ \ discInt Δ₂)).U = H.U ∩ (Δ \ discInt Δ₂))
    (hE_H' : (H.interSet (Δ \ discInt Δ₂)).E = {e ∈ H.E | e ⊆ Δ \ discInt Δ₂}) :
    ∃ (S_seg_1 : Set (Society α β)) (α_disc_1 : Society α β → Set S),
      IsThreeSegregation N.G S_seg_1 ∧
      IsSurfaceArrangement S_seg_1 α_disc_1 α_pt ∧
      IsCompatibleWith N.G (H.interSet (Δ \ discInt Δ₂)) η_1 S_seg_1 α_disc_1 α_pt ∧
      (∀ S₀ ∈ S_seg_1, α_disc_1 S₀ ⊆ Δ \ discInt Δ₂) ∧
      IsPullbackPerm S_seg_1 α_pt (discBd Δ) N.Ω ∧
      IsPullbackPerm S_seg_1 α_pt (discBd Δ₂) N.Ω₀ := by
  classical
  let Cyl := Δ \ discInt Δ₂
  let H' := H.interSet Cyl
  let S_seg_cyl : Set (Society α β) := {A ∈ S_seg | α_disc A ⊆ Cyl}
  let Orphans : Set α :=
    {u ∈ segregationVertices S_seg | α_pt u ∈ Cyl} \ ⋃ A ∈ S_seg_cyl, V(A.G)
  let S_seg_orph : Set (Society α β) := (oneVertexSociety : α → Society α β) '' Orphans
  let S_seg_1 : Set (Society α β) := S_seg_cyl ∪ S_seg_orph
  have hseg_sub_G' : segregationVertices S_seg ⊆ V(G') := by
    intro x hx
    obtain ⟨A, hA, hx_bar⟩ := mem_iUnion₂.mp hx
    exact (hSeg.1.le A hA).vertexSet_mono (A.bar_subset hx_bar)
  have hbar_pt_in_disc : ∀ {A : Society α β}, A ∈ S_seg →
      ∀ {x : α}, x ∈ A.Ω.bar → α_pt x ∈ α_disc A := by
    intro A hA x hx_bar
    obtain ⟨hD, hD_bd⟩ := hArr.isClosedDisc A hA
    exact hD.isClosed.closure_subset_iff.mpr Subset.rfl (hD_bd x hx_bar).1
  have hOrphans_bd : ∀ u ∈ Orphans, α_pt u ∈ subBd Δ ∪ subBd Δ₂ := by
    rintro u ⟨⟨hu_seg, hu_Cyl⟩, hu_not_cyl⟩
    obtain ⟨A, hA, hu_bar⟩ := mem_iUnion₂.mp hu_seg
    have hA_not_cyl : ¬ (α_disc A ⊆ Cyl) := fun hsub =>
      hu_not_cyl (mem_iUnion₂.mpr ⟨A, ⟨hA, hsub⟩, A.bar_subset hu_bar⟩)
    obtain ⟨_, hbar⟩ := disc_subset_cyl_iff hS hArr hΔ hΔ₂ hNorm_Δ hNorm_Δ₂ hA
    exact (hbar hA_not_cyl).1 ⟨hbar_pt_in_disc hA hu_bar, hu_Cyl⟩
  have hOrphans_not_in_K : ∀ u ∈ Orphans, ∀ A ∈ S_seg_cyl, α_pt u ∉ α_disc A := by
    rintro u ⟨⟨hu_seg, _⟩, hu_not_cyl⟩ A ⟨hA, hA_Cyl⟩ hpt_in_A
    obtain ⟨B, hB, hu_barB⟩ := mem_iUnion₂.mp hu_seg
    have hAB_ne : B ≠ A := fun hEq =>
      hu_not_cyl (mem_iUnion₂.mpr ⟨A, ⟨hA, hA_Cyl⟩, hEq ▸ B.bar_subset hu_barB⟩)
    have hpt_inter : α_pt u ∈ α_disc B ∩ α_disc A := ⟨hbar_pt_in_disc hB hu_barB, hpt_in_A⟩
    obtain ⟨w, ⟨hwB, hwA⟩, hw_eq⟩ := hArr.inter_discs B hB A hA hAB_ne hpt_inter
    have hwu : w = u := hArr.injOn_pts (mem_biUnion hB hwB) hu_seg hw_eq
    exact hu_not_cyl (mem_iUnion₂.mpr ⟨A, ⟨hA, hA_Cyl⟩, hwu ▸ A.bar_subset hwA⟩)
  have hOrphans_fin : Orphans.Finite := by
    refine (N.Ω.finite_bar.union N.Ω₀.finite_bar).subset ?_
    intro u hu
    rcases hOrphans_bd u hu with hbd₁ | hbd₂
    · exact Or.inl (hPull_Ω.1.symm ▸ ⟨hu.1.1, hbd₁⟩)
    · exact Or.inr (hPull_Ω₀.1.symm ▸ ⟨hu.1.1, hbd₂⟩)
  have hDisj_cyl_orph : Disjoint S_seg_cyl S_seg_orph := by
    refine Set.disjoint_left.mpr ?_
    rintro A hA ⟨u, hu_orph, rfl⟩
    have hu_in_A : u ∈ V((oneVertexSociety u : Society α β).G) := mem_singleton u
    exact hu_orph.2 (mem_iUnion₂.mpr ⟨oneVertexSociety u, hA, hu_in_A⟩)
  -- Construct small discs `D_orph u` for `u ∈ Orphans`
  obtain ⟨c, c', hc, hc', hmc, hmc', hleft, hright, hΔ₂_eq, hbdΔ_eq, hbdΔ₂_eq⟩ :=
    exists_collar_coords hS hΔ hΔ₂ hin
  let Pairs : Set (α × α) := {p : α × α | p.1 ∈ Orphans ∧ p.2 ∈ Orphans ∧ p.1 ≠ p.2}
  have hPairs_fin : Pairs.Finite :=
    (hOrphans_fin.prod hOrphans_fin).subset fun _ hp => ⟨hp.1, hp.2.1⟩
  have hPairs_pos : ∀ p ∈ Pairs, 0 < dist (c' (α_pt p.1)) (c' (α_pt p.2)) / 2 := by
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    refine half_pos (dist_pos.mpr fun hEq => huv ?_)
    have hpt_eq : α_pt u = α_pt v := by
      have h1 := congrArg c hEq
      rwa [hright hu.1.2.1, hright hv.1.2.1] at h1
    exact hArr.injOn_pts hu.1.1 hv.1.1 hpt_eq
  obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_lt_of_finite hPairs_fin hPairs_pos
  let K_cyl : Set S := ⋃ A ∈ S_seg_cyl, α_disc A
  have hScyl_fin : S_seg_cyl.Finite := hSeg.1.finite.subset fun _ h => h.1
  have hK_cl : IsClosed K_cyl :=
    hScyl_fin.isClosed_biUnion fun A hA => (hArr.isClosedDisc A hA.1).1.isClosed
  have hH'V_fin : H'.V.Finite := H.finite_V.subset (hV_H' ▸ inter_subset_left)
  let U_open : α → Set S := fun u => (K_cyl ∪ (H'.V \ {α_pt u}))ᶜ
  have hU_open : ∀ u, IsOpen (U_open u) := fun u =>
    (hK_cl.union ((hH'V_fin.subset sdiff_subset).isClosed)).isOpen_compl
  have hu_in_U : ∀ u ∈ Orphans, α_pt u ∈ U_open u := by
    rintro u hu (hK | ⟨_, hne⟩)
    · obtain ⟨A, hA, huA⟩ := mem_iUnion₂.mp hK
      exact hOrphans_not_in_K u hu A hA huA
    · exact hne rfl
  have hex_D : ∀ u : α, ∃ D : Set S,
      u ∈ Orphans →
        IsClosedDisc D ∧ D ⊆ Cyl ∩ U_open u ∧ α_pt u ∈ subBd D ∧
        ∀ x ∈ D, dist (c' x) (c' (α_pt u)) < ε := by
    intro u
    by_cases hu : u ∈ Orphans
    · obtain ⟨D, hD⟩ := exists_small_collar_disc hS hΔ hΔ₂ hc hc' hmc hmc' hleft hright
        hΔ₂_eq hbdΔ_eq hbdΔ₂_eq (hOrphans_bd u hu) (hU_open u) (hu_in_U u hu) hε_pos
      exact ⟨D, fun _ => hD⟩
    · exact ⟨∅, fun h => (hu h).elim⟩
  choose D_orph hD_orph using hex_D
  let α_disc_1 : Society α β → Set S := fun S₀ =>
    if h : ∃ u ∈ Orphans, S₀ = oneVertexSociety u then D_orph h.choose else α_disc S₀
  have hα_disc_1_cyl : ∀ {A : Society α β}, A ∈ S_seg_cyl → α_disc_1 A = α_disc A := by
    intro A hA
    have hnot : ¬ ∃ u ∈ Orphans, A = oneVertexSociety u := by
      rintro ⟨u, hu, rfl⟩
      exact Set.disjoint_left.mp hDisj_cyl_orph hA ⟨u, hu, rfl⟩
    simp [α_disc_1, hnot]
  have hα_disc_1_orph : ∀ {u : α}, u ∈ Orphans → α_disc_1 (oneVertexSociety u) = D_orph u := by
    intro u hu
    have hex : ∃ v ∈ Orphans, (oneVertexSociety u : Society α β) = oneVertexSociety v :=
      ⟨u, hu, rfl⟩
    have hchoose : hex.choose = u := oneVertexSociety_inj hex.choose_spec.2.symm
    dsimp only [α_disc_1]
    rw [dite_eq_left_of_eq_true (eq_true hex), hchoose]
  have hD_orph_disj : ∀ {u₁ u₂ : α}, u₁ ∈ Orphans → u₂ ∈ Orphans → u₁ ≠ u₂ →
      Disjoint (D_orph u₁) (D_orph u₂) := by
    intro u₁ u₂ hu₁ hu₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have hd₁ : dist (c' x) (c' (α_pt u₁)) < ε := (hD_orph u₁ hu₁).2.2.2 x hx₁
    have hd₂ : dist (c' x) (c' (α_pt u₂)) < ε := (hD_orph u₂ hu₂).2.2.2 x hx₂
    have hpair : ε < dist (c' (α_pt u₁)) (c' (α_pt u₂)) / 2 :=
      hε_lt (u₁, u₂) ⟨hu₁, hu₂, hne⟩
    have htri : dist (c' (α_pt u₁)) (c' (α_pt u₂)) ≤
        dist (c' (α_pt u₁)) (c' x) + dist (c' x) (c' (α_pt u₂)) :=
      dist_triangle _ _ _
    rw [dist_comm (c' (α_pt u₁)) (c' x)] at htri
    linarith
  -- Helper facts about `N.G` and `segregationVertices S_seg_1`
  have hEP_Cyl : E(N.G) = ⋃ A ∈ S_seg_cyl, E(A.G) := by
    rw [hN_G]
    ext e
    simp only [arrangementPullbackGraph, edgeSet_restrict, mem_inter_iff, edgeSet_induce]
    refine ⟨fun h => h.2, fun he => ⟨?_, he⟩⟩
    obtain ⟨A, hA, heA⟩ := mem_iUnion₂.mp he
    obtain ⟨u, v, huv⟩ := A.G.exists_isLink_of_mem_edgeSet heA
    have huv_G' : G'.IsLink e u v := huv.mono (hSeg.1.le A hA.1)
    exact ⟨u, v, huv_G',
      ⟨Or.inl (mem_iUnion₂.mpr ⟨A, hA, huv.left_mem⟩), huv_G'.left_mem⟩,
      ⟨Or.inl (mem_iUnion₂.mpr ⟨A, hA, huv.right_mem⟩), huv_G'.right_mem⟩⟩
  have hNG_le_G' : N.G ≤ G' :=
    hN_G ▸ Graph.restrict_le.trans (G'.induce_le inter_subset_right)
  have hSeg1_le : ∀ S₀ ∈ S_seg_1, S₀.G ≤ N.G := by
    rintro S₀ (hA | ⟨u, hu, rfl⟩)
    · refine ⟨?_, fun e x y hlink => ?_⟩
      · intro v hv
        rw [hN_G, arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce]
        exact ⟨Or.inl (mem_iUnion₂.mpr ⟨S₀, hA, hv⟩), (hSeg.1.le S₀ hA.1).vertexSet_mono hv⟩
      · have he : e ∈ E(N.G) := hEP_Cyl ▸ mem_iUnion₂.mpr ⟨S₀, hA, hlink.edge_mem⟩
        exact (hNG_le_G'.isLink_iff he).mpr (hlink.mono (hSeg.1.le S₀ hA.1))
    · refine ⟨?_, fun _ _ _ h => h.elim⟩
      rintro x (rfl : x = u)
      rw [hN_G, arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce]
      exact ⟨Or.inr hu.1, hseg_sub_G' hu.1.1⟩
  have hseg_in_bar : ∀ {A : Society α β}, A ∈ S_seg →
      ∀ {x : α}, x ∈ V(A.G) → x ∈ segregationVertices S_seg → x ∈ A.Ω.bar := by
    intro A hA x hxA hx_seg
    obtain ⟨A', hA', hx_bar'⟩ := mem_iUnion₂.mp hx_seg
    by_cases hEq : A = A'
    · subst hEq; exact hx_bar'
    · exact (hSeg.1.vertex_inter_subset A hA A' hA' hEq ⟨hxA, A'.bar_subset hx_bar'⟩).1
  have hseg1_sub_seg : segregationVertices S_seg_1 ⊆ segregationVertices S_seg := by
    intro v hv
    obtain ⟨S₀, hS₀, hv_bar⟩ := mem_iUnion₂.mp hv
    rcases hS₀ with hA | ⟨u, hu, rfl⟩
    · exact mem_biUnion hA.1 hv_bar
    · change v ∈ ({u} : Set α) at hv_bar
      rw [mem_singleton_iff] at hv_bar
      exact hv_bar ▸ hu.1.1
  have hseg1_cyl_iff : ∀ {v : α}, α_pt v ∈ Cyl →
      (v ∈ segregationVertices S_seg_1 ↔ v ∈ segregationVertices S_seg) := by
    intro v hvCyl
    refine ⟨fun hv1 => hseg1_sub_seg hv1, fun hv_seg => ?_⟩
    by_cases hv_in : v ∈ ⋃ A ∈ S_seg_cyl, V(A.G)
    · obtain ⟨A, hA, hvA⟩ := mem_iUnion₂.mp hv_in
      exact mem_biUnion (Or.inl hA) (hseg_in_bar hA.1 hvA hv_seg)
    · have hv_orph : v ∈ Orphans := ⟨⟨hv_seg, hvCyl⟩, hv_in⟩
      exact mem_biUnion (Or.inr ⟨v, hv_orph, rfl⟩) (by simp)
  refine ⟨S_seg_1, α_disc_1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `IsThreeSegregation N.G S_seg_1`
    refine ⟨⟨hScyl_fin.union (hOrphans_fin.image _), hSeg1_le, ?_, ?_, ?_⟩, ?_⟩
    · have hFam_le : ∀ K ∈ (fun S₀ : Society α β => S₀.G) '' S_seg_1, K ≤ N.G := by
        rintro _ ⟨S₀, hS₀, rfl⟩
        exact hSeg1_le S₀ hS₀
      refine (Compatible.of_le_le (subgraphSUnion_le hFam_le) le_rfl).ext ?_ ?_
      · rw [vertexSet_subgraphSUnion]
        refine Subset.antisymm (iUnion₂_subset fun K hK => (hFam_le K hK).vertexSet_mono) ?_
        intro v hv
        rw [hN_G, arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce] at hv
        rcases hv.1 with hv_cyl | hv_seg_cyl
        · obtain ⟨A, hA, hvA⟩ := mem_iUnion₂.mp hv_cyl
          exact mem_iUnion₂.mpr ⟨A.G, ⟨A, Or.inl hA, rfl⟩, hvA⟩
        · by_cases hv_in : v ∈ ⋃ A ∈ S_seg_cyl, V(A.G)
          · obtain ⟨A, hA, hvA⟩ := mem_iUnion₂.mp hv_in
            exact mem_iUnion₂.mpr ⟨A.G, ⟨A, Or.inl hA, rfl⟩, hvA⟩
          · have hv_orph : v ∈ Orphans := ⟨hv_seg_cyl, hv_in⟩
            exact mem_iUnion₂.mpr ⟨(oneVertexSociety v).G,
              ⟨oneVertexSociety v, Or.inr ⟨v, hv_orph, rfl⟩, rfl⟩, by simp⟩
      · rw [edgeSet_subgraphSUnion hFam_le]
        refine Subset.antisymm (iUnion₂_subset fun K hK => (hFam_le K hK).edgeSet_mono) ?_
        intro e he
        rw [hEP_Cyl] at he
        obtain ⟨A, hA, heA⟩ := mem_iUnion₂.mp he
        exact mem_iUnion₂.mpr ⟨A.G, ⟨A, Or.inl hA, rfl⟩, heA⟩
    · rintro S₁ (hA₁ | ⟨u₁, hu₁, rfl⟩) S₂ (hA₂ | ⟨u₂, hu₂, rfl⟩) hne
      · exact hSeg.1.vertex_inter_subset S₁ hA₁.1 S₂ hA₂.1 hne
      · rintro x ⟨hx₁, hx₂⟩
        rw [oneVertexSociety_V, mem_singleton_iff] at hx₂
        subst hx₂
        exact (hu₂.2 (mem_iUnion₂.mpr ⟨S₁, hA₁, hx₁⟩)).elim
      · rintro x ⟨hx₁, hx₂⟩
        rw [oneVertexSociety_V, mem_singleton_iff] at hx₁
        subst hx₁
        exact (hu₁.2 (mem_iUnion₂.mpr ⟨S₂, hA₂, hx₂⟩)).elim
      · rintro x ⟨hx₁, hx₂⟩
        rw [oneVertexSociety_V, mem_singleton_iff] at hx₁ hx₂
        exact (hne (congrArg oneVertexSociety (hx₁.symm.trans hx₂))).elim
    · rintro S₁ (hA₁ | ⟨u₁, _, rfl⟩) S₂ (hA₂ | ⟨u₂, _, rfl⟩) hne
      · exact hSeg.1.edge_disjoint S₁ hA₁.1 S₂ hA₂.1 hne
      · rw [oneVertexSociety_E]; exact disjoint_bot_right
      · rw [oneVertexSociety_E]; exact disjoint_bot_left
      · rw [oneVertexSociety_E]; exact disjoint_bot_left
    · rintro S₀ (hA | ⟨u, _, rfl⟩)
      · exact hSeg.2 S₀ hA.1
      · rw [oneVertexSociety_bar, ncard_singleton]
        omega
  · -- 2. `IsSurfaceArrangement S_seg_1 α_disc_1 α_pt`
    refine ⟨?_, ?_, ?_, hArr.injOn_pts.mono hseg1_sub_seg, ?_⟩
    · rintro S₀ (hA | ⟨u, hu, rfl⟩)
      · rw [hα_disc_1_cyl hA]
        exact hArr.isClosedDisc S₀ hA.1
      · rw [hα_disc_1_orph hu]
        refine ⟨(hD_orph u hu).1, ?_⟩
        intro x hx
        simp only [mem_singleton_iff] at hx
        rw [hx]
        exact (hD_orph u hu).2.2.1
    · rintro S₁ (hA₁ | ⟨u₁, hu₁, rfl⟩) S₂ (hA₂ | ⟨u₂, hu₂, rfl⟩) hne
      · rw [hα_disc_1_cyl hA₁, hα_disc_1_cyl hA₂]
        exact hArr.inter_discs S₁ hA₁.1 S₂ hA₂.1 hne
      · rw [hα_disc_1_cyl hA₁, hα_disc_1_orph hu₂]
        rintro x ⟨hx₁, hx₂⟩
        have hx_U : x ∈ U_open u₂ := ((hD_orph u₂ hu₂).2.1 hx₂).2
        exact (hx_U (Or.inl (mem_iUnion₂.mpr ⟨S₁, hA₁, hx₁⟩))).elim
      · rw [hα_disc_1_orph hu₁, hα_disc_1_cyl hA₂]
        rintro x ⟨hx₁, hx₂⟩
        have hx_U : x ∈ U_open u₁ := ((hD_orph u₁ hu₁).2.1 hx₁).2
        exact (hx_U (Or.inl (mem_iUnion₂.mpr ⟨S₂, hA₂, hx₂⟩))).elim
      · rw [hα_disc_1_orph hu₁, hα_disc_1_orph hu₂]
        have hu_ne : u₁ ≠ u₂ := fun hEq => hne (congrArg oneVertexSociety hEq)
        rintro x ⟨hx₁, hx₂⟩
        exact (Set.disjoint_left.mp (hD_orph_disj hu₁ hu₂ hu_ne) hx₁ hx₂).elim
    · rintro S₀ _ x ⟨_, hx_bd⟩
      exact (hx_bd (hS.2.2 x)).elim
    · rintro S₀ (hA | ⟨u, hu, rfl⟩)
      · rw [hα_disc_1_cyl hA]
        exact hArr.natural_order S₀ hA.1
      · rw [hα_disc_1_orph hu]
        have hD_u : IsClosedDisc (D_orph u) := (hD_orph u hu).1
        have hF_OArc : IsOArc (subBd (D_orph u)) :=
          IsClosedDisc.subBd_eq_discBd hS hD_u ▸ hD_u.isOArc_discBd
        obtain ⟨φ⟩ := id hF_OArc
        refine ⟨hF_OArc, φ, ?_, ?_⟩
        · intro v hv
          simp only [mem_singleton_iff] at hv
          rw [hv]
          exact (hD_orph u hu).2.2.1
        · intro v₁ v₂ v₃ hcw
          have hv₁ : v₁ ∈ (oneVertexSociety u : Society α β).Ω.bar := hcw.2.1 v₁ (by simp)
          have hv₂ : v₂ ∈ (oneVertexSociety u : Society α β).Ω.bar := hcw.2.1 v₂ (by simp)
          simp only [mem_singleton_iff] at hv₁ hv₂
          exact False.elim ((List.nodup_cons.mp hcw.1).1 (by simp [hv₁, hv₂]))
  · -- 3. `IsCompatibleWith N.G H' η_1 S_seg_1 α_disc_1 α_pt`
    have hEdges_in_K : ∀ e ∈ H'.E, e ⊆ K_cyl := by
      intro e he
      rw [hE_H'] at he
      obtain ⟨p, hp⟩ := he.1.1
      have he_G' : η'.eMap e ∈ E(G') := η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo he.1)
      have he_u : η'.eMap e ∈ E(subgraphSUnion G' ((fun A : Society α β => A.G) '' S_seg)) := by
        rw [hSeg.1.union_eq]; exact he_G'
      rw [edgeSet_subgraphSUnion (by rintro _ ⟨A, hA, rfl⟩; exact hSeg.1.le A hA)] at he_u
      obtain ⟨_, ⟨A, hA, rfl⟩, heA⟩ := mem_iUnion₂.mp he_u
      have he_disc : e ⊆ α_disc A := (hComp.inter_E_iff A hA e he.1).mpr heA
      have hA_sub : α_disc A ⊆ Cyl := by
        by_contra hnot
        obtain ⟨_, hbar⟩ :=
          disc_subset_cyl_iff hS hArr hΔ hΔ₂ hNorm_Δ hNorm_Δ₂ hA
        obtain ⟨y, hy_bar, rfl⟩ := (hbar hnot).2 ⟨he_disc hp, he.2 hp⟩
        have hx_bdA : α_pt y ∈ H.U ∩ subBd (α_disc A) :=
          ⟨(he.1.2.1 hp).1, (hArr.isClosedDisc A hA).2 y hy_bar⟩
        rw [hComp.bd_inter_eq A hA] at hx_bdA
        exact (he.1.2.1 hp).2 hx_bdA.1
      exact he_disc.trans (subset_biUnion_of_mem ⟨hA, hA_sub⟩)
    have hOrph_pt_vMap : ∀ {u : α}, u ∈ Orphans → ∀ {v : S}, v ∈ H'.V →
        (v = α_pt u ↔ η_1.vMap v = u) := by
      intro u hu v hv
      rw [hη_1_v v hv]
      rw [hV_H'] at hv
      constructor
      · rintro rfl
        obtain ⟨B, hB, hu_barB⟩ := mem_iUnion₂.mp hu.1.1
        have hbdB : α_pt u ∈ H.U ∩ subBd (α_disc B) :=
          ⟨H.V_subset_U hv.1, (hArr.isClosedDisc B hB).2 u hu_barB⟩
        rw [hComp.bd_inter_eq B hB] at hbdB
        have hv_seg : η'.vMap (α_pt u) ∈ segregationVertices S_seg := mem_biUnion hB hbdB.2
        have hpt_eq : α_pt (η'.vMap (α_pt u)) = α_pt u := hComp.pt_eq (α_pt u) hv.1 hv_seg
        exact hArr.injOn_pts hv_seg hu.1.1 hpt_eq
      · rintro rfl
        exact (hComp.pt_eq v hv.1 hu.1.1).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv hv_seg1
      rw [hη_1_v v hv]
      rw [hV_H'] at hv
      exact hComp.pt_eq v hv.1 (hseg1_sub_seg (hη_1_v v (hV_H'.symm ▸ hv) ▸ hv_seg1))
    · rintro S₀ (hA | ⟨u, hu, rfl⟩)
      · rw [hα_disc_1_cyl hA]
        ext x
        simp only [mem_inter_iff, mem_sep_iff]
        constructor
        · rintro ⟨hxU', hx_bd⟩
          rw [hU_H'] at hxU'
          have hx_in : x ∈ H.U ∩ subBd (α_disc S₀) := ⟨hxU'.1, hx_bd⟩
          rw [hComp.bd_inter_eq S₀ hA.1] at hx_in
          have hxV' : x ∈ H'.V := hV_H'.symm ▸ ⟨hx_in.1, hxU'.2⟩
          exact ⟨hxV', (hη_1_v x hxV').symm ▸ hx_in.2⟩
        · rintro ⟨hxV', hx_bar⟩
          rw [hη_1_v x hxV'] at hx_bar
          rw [hV_H'] at hxV'
          have hx_in : x ∈ H.U ∩ subBd (α_disc S₀) := by
            rw [hComp.bd_inter_eq S₀ hA.1]
            exact ⟨hxV'.1, hx_bar⟩
          exact ⟨hU_H'.symm ▸ ⟨hx_in.1, hxV'.2⟩, hx_in.2⟩
      · rw [hα_disc_1_orph hu, oneVertexSociety_bar]
        have hD_u : IsClosedDisc (D_orph u) := (hD_orph u hu).1
        have hbd_sub_D : subBd (D_orph u) ⊆ D_orph u :=
          fun x hx => hD_u.isClosed.closure_subset_iff.mpr Subset.rfl hx.1
        ext x
        simp only [mem_inter_iff, mem_sep_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hxU', hx_bd⟩
          have hx_D : x ∈ D_orph u := hbd_sub_D hx_bd
          have hx_Uopen : x ∈ U_open u := ((hD_orph u hu).2.1 hx_D).2
          have hxV' : x ∈ H'.V := by
            by_contra hx_not_V'
            rw [hU_H'] at hxU'
            have hx_not_HV : x ∉ H.V := fun hxHV => hx_not_V' (hV_H'.symm ▸ ⟨hxHV, hxU'.2⟩)
            obtain ⟨e, heH, hxe⟩ := H.exists_edge_of_mem hxU'.1 hx_not_HV
            have heH' : e ∈ H'.E := by
              rw [hE_H']
              refine ⟨heH, ?_⟩
              have he_G' : η'.eMap e ∈ E(G') :=
                η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo heH)
              have he_u : η'.eMap e ∈
                  E(subgraphSUnion G' ((fun A : Society α β => A.G) '' S_seg)) := by
                rw [hSeg.1.union_eq]; exact he_G'
              rw [edgeSet_subgraphSUnion
                (by rintro _ ⟨A, hA, rfl⟩; exact hSeg.1.le A hA)] at he_u
              obtain ⟨_, ⟨A, hA, rfl⟩, heA⟩ := mem_iUnion₂.mp he_u
              have he_disc : e ⊆ α_disc A := (hComp.inter_E_iff A hA e heH).mpr heA
              have hA_sub : α_disc A ⊆ Cyl := by
                by_contra hnot
                obtain ⟨_, hbar⟩ :=
                  disc_subset_cyl_iff hS hArr hΔ hΔ₂ hNorm_Δ hNorm_Δ₂ hA
                obtain ⟨y, hy_bar, rfl⟩ := (hbar hnot).2 ⟨he_disc hxe, hxU'.2⟩
                have hx_bdA : α_pt y ∈ H.U ∩ subBd (α_disc A) :=
                  ⟨hxU'.1, (hArr.isClosedDisc A hA).2 y hy_bar⟩
                rw [hComp.bd_inter_eq A hA] at hx_bdA
                exact hx_not_HV hx_bdA.1
              exact he_disc.trans hA_sub
            exact hx_Uopen (Or.inl (hEdges_in_K e heH' hxe))
          have hx_eq : x = α_pt u := by
            by_contra hne
            exact hx_Uopen (Or.inr ⟨hxV', hne⟩)
          exact ⟨hxV', (hOrph_pt_vMap hu hxV').mp hx_eq⟩
        · rintro ⟨hxV', hx_bar⟩
          have hx_eq : x = α_pt u := (hOrph_pt_vMap hu hxV').mpr hx_bar
          exact ⟨H'.V_subset_U hxV', hx_eq ▸ (hD_orph u hu).2.2.1⟩
    · rintro S₀ (hA | ⟨u, hu, rfl⟩) v hv
      · rw [hα_disc_1_cyl hA, hη_1_v v hv]
        rw [hV_H'] at hv
        exact hComp.inter_V_iff S₀ hA.1 v hv.1
      · rw [hα_disc_1_orph hu, oneVertexSociety_V, mem_singleton_iff, ← hOrph_pt_vMap hu hv]
        constructor
        · intro hv_D
          have hv_U : v ∈ U_open u := ((hD_orph u hu).2.1 hv_D).2
          by_contra hne
          exact hv_U (Or.inr ⟨hv, hne⟩)
        · rintro rfl
          have hD_u : IsClosedDisc (D_orph u) := (hD_orph u hu).1
          exact hD_u.isClosed.closure_subset_iff.mpr Subset.rfl (hD_orph u hu).2.2.1.1
    · rintro S₀ (hA | ⟨u, hu, rfl⟩) e he
      · rw [hα_disc_1_cyl hA, hη_1_e e he]
        rw [hE_H'] at he
        exact hComp.inter_E_iff S₀ hA.1 e he.1
      · rw [hα_disc_1_orph hu, oneVertexSociety_E]
        simp only [mem_empty_iff_false, iff_false]
        intro hsub
        have he_H : e ∈ H.E := (hE_H' ▸ he).1
        obtain ⟨p, hp⟩ := he_H.1
        have hp_U : p ∈ U_open u := ((hD_orph u hu).2.1 (hsub hp)).2
        exact hp_U (Or.inl (hEdges_in_K e he hp))
  · -- 4. `∀ S₀ ∈ S_seg_1, α_disc_1 S₀ ⊆ Cyl`
    rintro S₀ (hA | ⟨u, hu, rfl⟩)
    · rw [hα_disc_1_cyl hA]
      exact hA.2
    · rw [hα_disc_1_orph hu]
      exact fun x hx => ((hD_orph u hu).2.1 hx).1
  · -- 5. `IsPullbackPerm S_seg_1 α_pt (discBd Δ) N.Ω`
    obtain ⟨hCyl_cl, hCyl_bd, _⟩ := cylinder_closed_and_subBd hS hΔ hΔ₂ hin
    have hbdΔ_sub_Cyl : subBd Δ ⊆ Cyl := by
      intro x hx
      have hx_bd : x ∈ subBd Cyl := hCyl_bd.symm ▸ Or.inl hx
      exact hCyl_cl.closure_subset_iff.mpr Subset.rfl hx_bd.1
    rw [← IsClosedDisc.subBd_eq_discBd hS hΔ]
    refine ⟨?_, hPull_Ω.2⟩
    rw [hPull_Ω.1]
    ext v
    simp only [mem_sep_iff]
    exact ⟨fun ⟨hv, hbd⟩ => ⟨(hseg1_cyl_iff (hbdΔ_sub_Cyl hbd)).mpr hv, hbd⟩,
      fun ⟨hv, hbd⟩ => ⟨(hseg1_cyl_iff (hbdΔ_sub_Cyl hbd)).mp hv, hbd⟩⟩
  · -- 6. `IsPullbackPerm S_seg_1 α_pt (discBd Δ₂) N.Ω₀`
    obtain ⟨hCyl_cl, hCyl_bd, _⟩ := cylinder_closed_and_subBd hS hΔ hΔ₂ hin
    have hbdΔ₂_sub_Cyl : subBd Δ₂ ⊆ Cyl := by
      intro x hx
      have hx_bd : x ∈ subBd Cyl := hCyl_bd.symm ▸ Or.inr hx
      exact hCyl_cl.closure_subset_iff.mpr Subset.rfl hx_bd.1
    rw [← IsClosedDisc.subBd_eq_discBd hS hΔ₂]
    refine ⟨?_, hPull_Ω₀.2⟩
    rw [hPull_Ω₀.1]
    ext v
    simp only [mem_sep_iff]
    exact ⟨fun ⟨hv, hbd⟩ => ⟨(hseg1_cyl_iff (hbdΔ₂_sub_Cyl hbd)).mpr hv, hbd⟩,
      fun ⟨hv, hbd⟩ => ⟨(hseg1_cyl_iff (hbdΔ₂_sub_Cyl hbd)).mp hv, hbd⟩⟩

/-! ## 6. Assembling the Cylinder Rerouting Step of (9.6) from (8.4) -/

/-- The cylinder rerouting step of Graph Minors XIV, (9.6) (pages 48–49), proved from (8.4)
(`Theorem84DiscStatement`). -/
theorem cylinder_reroute_9_6 [T2Space S] {α : Type u} {β : Type v}
    {G_amb G G' J : Graph α β} {B_J B_rem : Set (Graph α β)}
    {H : Drawing S} {η : SpanEmbedding H G_amb} {η' : SpanEmbedding H G'}
    {θ π beta : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    {z : Set S}
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    (hV_fin : V(G_amb).Finite) (hE_fin : E(G_amb).Finite)
    (hRig : IsRigid H)
    (hπ1 : π ≠ 1) (hπ3 : π ≠ 3) (hbeta : 2 * π + 8 ≤ beta)
    (hB_J : ∀ B ∈ B_J, IsBridge G_amb η.imageGraph B)
    (hB_rem : ∀ B ∈ B_rem, IsBridge G_amb η.imageGraph B)
    (hDisj_B : Disjoint B_J B_rem)
    (hJ_eq : J = subgraphSUnion G_amb B_J)
    (hG'_eq : G' = subgraphSUnion G_amb {η.imageGraph, subgraphSUnion G_amb B_rem})
    (hG_eq : G = subgraphUnion G_amb G' J)
    (hη'_v : ∀ v ∈ H.V, η'.vMap v = η.vMap v)
    (hη'_e : ∀ e ∈ H.E, η'.eMap e = η.eMap e)
    (hJ_dist : ∀ v ∈ H.V, η.vMap v ∈ V(J) → d z {v} < beta)
    (hSeg : IsThreeSegregation G' S_seg)
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    (hComp : IsCompatibleWith G' H η' S_seg α_disc α_pt)
    {Λ Δ : Set S} {C C_out : Drawing S} {X_bf : Set S}
    {η_Λ : SpanEmbedding (clearedSubdrawing H Λ) G_amb}
    {soc_Λ soc_star : Society α β} {inv_v : α → S}
    (hBf : IsBattlefield H T d θ beta z Λ C X_bf)
    (hΔ_disc : IsClosedDisc Δ)
    (hNorm_Δ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ))
    (hclΛ_sub_Δ : closure Λ ⊆ Δ)
    (hCout_cir : C_out.IsCircuit)
    (hCout_sub : C_out.IsSubdrawing (H.interSet (closure (univ \ Δ))))
    (hη_Λ_v : ∀ v ∈ (clearedSubdrawing H Λ).V, η_Λ.vMap v = η.vMap v)
    (hη_Λ_e : ∀ e ∈ (clearedSubdrawing H Λ).E, η_Λ.eMap e = η.eMap e)
    (hsoc_Λ_G : soc_Λ.G = G)
    (hsoc_Λ_bar : soc_Λ.Ω.bar = η_Λ.vMap '' ((clearedSubdrawing H Λ).V ∩ subBd Λ))
    (hinv_v_prop : ∀ x ∈ soc_Λ.Ω.bar,
      inv_v x ∈ (clearedSubdrawing H Λ).V ∩ subBd Λ ∧ η_Λ.vMap (inv_v x) = x)
    (hΩ_Λ_nat : IsNaturalOrderFrom inv_v soc_Λ.Ω (subBd Λ))
    (hsoc_star_G : soc_star.G = subgraphUnion G_amb J (arrangementPullbackGraph G' S_seg α_disc α_pt
        Δ))
    (hsoc_star_Ω : IsPullbackPerm S_seg α_pt (subBd Δ) soc_star.Ω)
    (hCr_star : ∃ P_set : Set (Graph α β), soc_star.IsCrookedTransaction P_set ∧ π ≤ P_set.ncard)
    {C₂ : Drawing S} {Λ_C₂ F₂ Δ₂ : Set S}
    (hC₂H : C₂.IsSubdrawing H) (hC₂ : C₂.IsCircuit)
    (hOpen_C₂ : IsOpenDisc Λ_C₂) (hcl_C₂_sub : closure Λ_C₂ ⊆ Λ)
    (hcl_C₂_disc : IsClosedDisc (closure Λ_C₂))
    (hbd_cl_C₂ : subBd (closure Λ_C₂) = C₂.U)
    (hdiff_C₂ : closure Λ_C₂ \ C₂.U = Λ_C₂)
    (hdist_C₂ : beta / 2 ≤ regionalDistance H (closure Λ_C₂) (subBd Λ))
    (hF₂_norm : IsArrangementNormal S_seg α_disc α_pt F₂)
    (hΔ₂_disc : IsClosedDisc Δ₂) (hbd_Δ₂ : subBd Δ₂ = F₂)
    (hΔ₂_sub_cl_C₂ : Δ₂ ⊆ closure Λ_C₂)
    (hD₀_sub_Δ₂ : discIns (closure Λ) C ⊆ Δ₂)
    (hΔ₂_atoms : ∀ x ∈ H.A, d z x < beta → x ⊆ Δ₂ \ subBd Δ₂) :
    ∃ P_set : Set (Graph α β),
      soc_Λ.IsCrookedTransaction P_set ∧
      π ≤ P_set.ncard ∧
      soc_Λ.transactionEnds P_set ⊆ η_Λ.vMap '' X_bf ∧
      ∀ P ∈ P_set, ∀ a b : α,
        soc_Λ.IsOmegaPathWithEnds P a b →
        IsHPathWithEnds G_amb η_Λ.imageGraph P a b := by
  have : ConnectedSpace S := hConn
  have hZone : IsLambdaZoneAround H d (3 * beta + 3) z Λ := hBf.isZone
  obtain ⟨hC_cir, hC_sub, hCU_sub_Λ, P_bf, hP_bf, hDisj_bf⟩ := hBf.circuit_and_paths
  obtain ⟨hX_bf_sub, _, _, _, _, _⟩ := hBf.isFree_X
  obtain ⟨Δ₀, _, hΔ₀_sub_Λ, _, hΔ₀_atoms⟩ := hBf.openDisc_includes
  have hNorm_Δ₂ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ₂) := hbd_Δ₂ ▸ hF₂_norm
  have hΔ₂_sub_diff : Δ₂ ⊆ Δ \ subBd Δ := by
    have hΛ_sub_int : Λ ⊆ Δ \ subBd Δ := by
      intro x hxΛ
      refine ⟨hclΛ_sub_Δ (subset_closure hxΛ), fun hx_bd => ?_⟩
      obtain ⟨y, hyΛ, hyn⟩ := mem_closure_iff.mp hx_bd.2 Λ hZone.isOpenDisc.1 hxΛ
      exact hyn.2 (hclΛ_sub_Δ (subset_closure hyΛ))
    exact hΔ₂_sub_cl_C₂.trans (hcl_C₂_sub.trans hΛ_sub_int)
  have hCU_sub_Δ₂ : C.U ⊆ Δ₂ := by
    obtain ⟨⟨_, _, hD₀_bd⟩, _⟩ :=
      discIns_spec hZone.isClosedDisc_closure hC_cir (hCU_sub_Λ.trans subset_closure)
    exact (hD₀_bd ▸ Surface.discBd_subset (discIns (closure Λ) C)).trans hD₀_sub_Δ₂
  -- Step 1: Rigidity of `H' = H.interSet (Δ \ discInt Δ₂)`
  have hRig_H' : IsRigidIn (H.interSet (Δ \ discInt Δ₂)) (Δ \ discInt Δ₂) :=
    isRigidIn_cylinder_9_6 hS hRig hSeg hArr hComp hΔ_disc hΔ₂_disc hΔ₂_sub_diff
      hNorm_Δ hNorm_Δ₂ hCout_cir hCout_sub hC_cir hC_sub hCU_sub_Δ₂
  -- Step 2: Circuits `C₁` and `C₂` of `H'`
  obtain ⟨hC₁_cir, hC₁_sub, hC₂_cir, hC₂_sub, hbd_E₁, hbd_E₂,
      hdiff_E₁, hE₂_sub_diff, hC₁_V_eq, hC₁_V_cleared⟩ :=
    circuits_cylinder_9_6 hS hZone hΔ_disc hΔ₂_disc hclΛ_sub_Δ
      hC₂H hC₂ hcl_C₂_sub hcl_C₂_disc hbd_cl_C₂ hΔ₂_sub_cl_C₂
  -- Step 3: Regional distance in `H'`
  have hC₁_U_eq : ((H.interSet (Δ \ discInt Δ₂)).interSet (subBd Λ)).U = subBd Λ := by
    rw [← hbd_E₁]
    exact discBd_closure_eq_subBd hS hZone.isOpenDisc hZone.isOArc_bd hZone.isClosedDisc_closure
  have hDist_H' : π + 4 ≤
      regionalDistance (H.interSet (Δ \ discInt Δ₂)) C₂.U
          ((H.interSet (Δ \ discInt Δ₂)).interSet (subBd Λ)).U :=
    regionalDistance_cylinder_9_6 hS hSeg hArr hComp hΔ_disc hΔ₂_disc hNorm_Δ hNorm_Δ₂
      hZone.isOpenDisc hclΛ_sub_Δ hcl_C₂_sub hcl_C₂_disc hbd_cl_C₂ hΔ₂_sub_cl_C₂
      hC₁_cir hC₁_sub hC₁_U_eq hC₂_cir hC₂_sub hbeta hdist_C₂
  -- Step 4: Paths `P` in `H'.toGraph` from `X_bf` to `C₂.V`
  obtain ⟨hX_bf_C₁, P, hP_paths, hP_disj⟩ :=
    exists_cylinder_paths_9_6 hS hZone.isOpenDisc hclΛ_sub_Δ hΔ_disc hΔ₂_disc
      hOpen_C₂ hcl_C₂_sub hbd_cl_C₂ hdiff_C₂ hΔ₂_sub_cl_C₂ hCU_sub_Δ₂
      hC₁_V_eq hC₂H hX_bf_sub hbeta P_bf hP_bf hDisj_bf
  -- Step 5: Society composition `soc_star.IsComposition S₂ N` and 3-segregation `S_seg_1`
  have hJ_le : J ≤ G_amb := hJ_eq ▸ subgraphSUnion_le fun B hB => (hB_J B hB).2.1
  have hBrem_le : subgraphSUnion G_amb B_rem ≤ G_amb :=
    subgraphSUnion_le fun B hB => (hB_rem B hB).2.1
  have hG'_le : G' ≤ G_amb := by
    rw [hG'_eq]
    refine subgraphSUnion_le ?_
    rintro K (rfl | rfl)
    · exact η.imageGraph_le
    · exact hBrem_le
  obtain ⟨hDisj_E, hInter_V⟩ :=
    bridge_sUnion_disjoint_and_inter η.imageGraph_le hB_J hB_rem hDisj_B hJ_eq hG'_eq
  have hVJ_Δ₂ : ∀ v ∈ H.V, η.vMap v ∈ V(J) → v ∈ Δ₂ \ subBd Δ₂ := by
    intro v hvH hvJ
    have hv_atom : ({v} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v, hvH, rfl⟩)
    exact hΔ₂_atoms {v} hv_atom (hJ_dist v hvH hvJ) (mem_singleton v)
  obtain ⟨S₂, N, η_1, _, hPull_S₂, hN_G, hN_Ω, hN_Ω₀, hComp_soc,
      hη_1_v, hη_1_e, hV_H', hU_H', hE_H'⟩ :=
    cylinder_composition_9_6 hS hV_fin hE_fin hJ_le hG'_le hDisj_E hInter_V hη'_v
      hSeg hArr hComp hΔ_disc hΔ₂_disc hΔ₂_sub_diff hNorm_Δ hNorm_Δ₂ hVJ_Δ₂
      hsoc_star_G hsoc_star_Ω
  obtain ⟨S_seg_1, α_disc_1, hSeg_1, hArr_1, hComp_1, hDisc_1_sub, hPull_1_Δ, hPull_1_Δ₂⟩ :=
    cylinder_segregation_9_6 hS hSeg hArr hComp hΔ_disc hΔ₂_disc hΔ₂_sub_diff
      hNorm_Δ hNorm_Δ₂ hN_G (hN_Ω ▸ hsoc_star_Ω) (hN_Ω₀ ▸ hPull_S₂)
      hη_1_v hη_1_e hV_H' hU_H' hE_H'
  -- Step 6: Construct `S_G0 = (soc_star.G, soc_Λ.Ω)` and apply
  -- `PaperLib.GraphMinor.GM14.theorem_8_4_proof.{u, v, w}`
  let H' := H.interSet (Δ \ discInt Δ₂)
  let C₁ := H'.interSet (subBd Λ)
  have hC₁_vMap_eq : ∀ v ∈ C₁.V, η_1.vMap v = η_Λ.vMap v := by
    intro v hv
    have hv_H' : v ∈ H'.V := hC₁_sub.1 hv
    have hv_cl : v ∈ (clearedSubdrawing H Λ).V := (hC₁_V_cleared ▸ hv).1
    rw [hη_1_v v hv_H', hη'_v v (hV_H' ▸ hv_H').1, ← hη_Λ_v v hv_cl]
  have hbar_G0_eq : soc_Λ.Ω.bar = η_1.vMap '' C₁.V := by
    rw [hsoc_Λ_bar, ← hC₁_V_cleared]
    exact image_congr fun v hv => (hC₁_vMap_eq v hv).symm
  have hPCyl_le_star : N.G ≤ soc_star.G := hComp_soc.1.1.2.1
  have hbar_sub_star : soc_Λ.Ω.bar ⊆ V(soc_star.G) := by
    rw [hbar_G0_eq]
    rintro _ ⟨v, hvC₁, rfl⟩
    exact hPCyl_le_star.vertexSet_mono
      (η_1.imageGraph_le.vertexSet_mono (η_1.bijOn_v.mapsTo (hC₁_sub.1 hvC₁)))
  let S_G0 : Society α β :=
    ⟨soc_star.G, soc_Λ.Ω, soc_star.finite_V, soc_star.finite_E, hbar_sub_star⟩
  have hinv_v_C₁ : ∀ v ∈ C₁.V, inv_v (η_1.vMap v) = v := by
    intro v hv
    rw [hC₁_vMap_eq v hv]
    have hv_cl : v ∈ (clearedSubdrawing H Λ).V ∩ subBd Λ := hC₁_V_cleared ▸ hv
    have hx_bar : η_Λ.vMap v ∈ soc_Λ.Ω.bar := hsoc_Λ_bar ▸ mem_image_of_mem η_Λ.vMap hv_cl
    obtain ⟨hinv_in, hinv_eq⟩ := hinv_v_prop (η_Λ.vMap v) hx_bar
    exact η_Λ.bijOn_v.injOn hinv_in.1 hv_cl.1 hinv_eq
  have hbd_E₁_eq_subBd : discBd (closure Λ) = subBd Λ :=
    discBd_closure_eq_subBd hS hZone.isOpenDisc hZone.isOArc_bd hZone.isClosedDisc_closure
  have hNat_E₁ : IsNaturalOrderFrom inv_v S_G0.Ω (discBd (closure Λ)) :=
    hbd_E₁_eq_subBd.symm ▸ hΩ_Λ_nat
  obtain ⟨P_set, hCr_G0, hCard_P, hEnds_G0, hPaths_G0⟩ :=
    PaperLib.GraphMinor.GM14.theorem_8_4_proof.{u, v, w} P η_1 hS hΔ_disc hΔ₂_disc
        hZone.isClosedDisc_closure hcl_C₂_disc
      hΔ₂_sub_cl_C₂ hE₂_sub_diff hclΛ_sub_Δ hRig_H'
      ⟨hC₁_cir, hC₁_sub⟩ ⟨hC₂_cir, hC₂_sub⟩ hbd_E₁ hbd_E₂
      hπ1 hπ3 hDist_H' hX_bf_C₁ hP_paths hP_disj
      hSeg_1 hArr_1 hComp_1 hDisc_1_sub hPull_1_Δ hPull_1_Δ₂
      hComp_soc (rfl : S_G0.G = soc_star.G) hbar_G0_eq hinv_v_C₁ hNat_E₁ hCr_star
  -- Step 7: Transfer `P_set` from `S_G0` to `soc_Λ` and verify `IsHPathWithEnds`
  have hP_Δ_le_G' : arrangementPullbackGraph G' S_seg α_disc α_pt Δ ≤ G' :=
    Graph.restrict_le.trans (G'.induce_le inter_subset_right)
  have hP_Δ_le_amb : arrangementPullbackGraph G' S_seg α_disc α_pt Δ ≤ G_amb :=
    hP_Δ_le_G'.trans hG'_le
  have hstar_le_amb : soc_star.G ≤ G_amb :=
    hsoc_star_G ▸ subgraphUnion_le hJ_le hP_Δ_le_amb
  have hG_le_amb : G ≤ G_amb := hG_eq ▸ subgraphUnion_le hG'_le hJ_le
  have hstar_le_G : soc_star.G ≤ G := by
    refine ⟨?_, fun e x y hlink => ?_⟩
    · intro x hx
      rw [hsoc_star_G, vertexSet_subgraphUnion] at hx
      rw [hG_eq, vertexSet_subgraphUnion]
      exact hx.elim Or.inr (fun hxP => Or.inl (hP_Δ_le_G'.vertexSet_mono hxP))
    · have he_G : e ∈ E(G) := by
        have he_star := hlink.edge_mem
        rw [hsoc_star_G, edgeSet_subgraphUnion hJ_le hP_Δ_le_amb] at he_star
        rw [hG_eq, edgeSet_subgraphUnion hG'_le hJ_le]
        exact he_star.elim Or.inr (fun heP => Or.inl (hP_Δ_le_G'.edgeSet_mono heP))
      exact (hG_le_amb.isLink_iff he_G).mpr (hlink.mono hstar_le_amb)
  have hG0_le_soc_Λ : S_G0.G ≤ soc_Λ.G := hsoc_Λ_G ▸ hstar_le_G
  have hOmegaPath_iff : ∀ p ∈ P_set, ∀ u v : α,
      soc_Λ.IsOmegaPathWithEnds p u v ↔ S_G0.IsOmegaPathWithEnds p u v := by
    intro p hp u v
    obtain ⟨a₀, b₀, hp₀, _, _⟩ := hPaths_G0 p hp
    have hp_le_G0 : p ≤ S_G0.G := hp₀.1.le
    exact ⟨fun ⟨hpath, hne, hu, hv⟩ => ⟨hpath.of_le hp_le_G0, hne, hu, hv⟩,
      fun ⟨hpath, hne, hu, hv⟩ => ⟨hpath.mono hG0_le_soc_Λ, hne, hu, hv⟩⟩
  have hEnds_eq_G0 : soc_Λ.transactionEnds P_set = S_G0.transactionEnds P_set := by
    ext v
    simp only [Society.transactionEnds, mem_ofPred_eq]
    exact ⟨fun ⟨p, hp, b, h⟩ => ⟨p, hp, b, (hOmegaPath_iff p hp v b).mp h⟩,
      fun ⟨p, hp, b, h⟩ => ⟨p, hp, b, (hOmegaPath_iff p hp v b).mpr h⟩⟩
  have hCr_Λ : soc_Λ.IsCrookedTransaction P_set := by
    obtain ⟨⟨A, B, ⟨hDisj_paths, hPairwise⟩, hFence, hAB⟩, hNoPeriph⟩ := hCr_G0
    refine ⟨⟨A, B, ⟨fun p hp => ?_, hPairwise⟩, hFence, fun p hp => ?_⟩, fun p hp hPer => ?_⟩
    · obtain ⟨u, v, huv⟩ := hDisj_paths p hp
      exact ⟨u, v, (hOmegaPath_iff p hp u v).mpr huv⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := hAB p hp
      exact ⟨u, hu, v, hv, (hOmegaPath_iff p hp u v).mpr huv⟩
    · obtain ⟨_, u, v, huv, hDisj_int⟩ := hPer
      exact hNoPeriph p hp ⟨hp, u, v, (hOmegaPath_iff p hp u v).mp huv, hEnds_eq_G0 ▸ hDisj_int⟩
  have hEnds_sub_Λ : soc_Λ.transactionEnds P_set ⊆ η_Λ.vMap '' X_bf := by
    rw [hEnds_eq_G0]
    refine hEnds_G0.trans ?_
    rintro _ ⟨v, hvX, rfl⟩
    exact ⟨v, hvX, (hC₁_vMap_eq v (hX_bf_C₁ hvX)).symm⟩
  -- Prove `IsHPathWithEnds G_amb η_Λ.imageGraph p a' b'` for every `p ∈ P_set`
  have hCleared_V_sub : (clearedSubdrawing H Λ).V ⊆ H.V ∩ (univ \ Λ) := by
    have hcl_compl : IsClosed (univ \ Λ) := isClosed_univ.sdiff hZone.isOpenDisc.1
    rintro x (⟨hx, _⟩ | hx)
    · exact hx
    · obtain ⟨e, he, hxe, hxV⟩ := mem_iUnion₂.mp hx
      exact ⟨hxV, hcl_compl.closure_subset_iff.mpr he.1.2 hxe⟩
  have hCleared_E_sub : (clearedSubdrawing H Λ).E ⊆ {e ∈ H.E | e ⊆ univ \ Λ} := by
    intro e he
    change e ∈ (H.span _ _).E at he
    rw [H.span_E] at he
    exact ⟨he.2, he.1.2⟩
  refine ⟨P_set, hCr_Λ, hCard_P, hEnds_sub_Λ, ?_⟩
  intro p hp a' b' hp_a'b'
  obtain ⟨a, b, hp_ab, hv_H', he_H'⟩ := hPaths_G0 p hp
  have hp_le_star : p ≤ soc_star.G := hp_ab.1.le
  -- Show `{a', b'} = {a, b}` using `a', b' ∈ soc_Λ.Ω.bar = η_1.vMap '' C₁.V`
  have hbar_in_ab : ∀ x ∈ soc_Λ.Ω.bar, x ∈ V(p) → x = a ∨ x = b := by
    intro x hx_bar hx_Vp
    rw [hbar_G0_eq] at hx_bar
    obtain ⟨v, hvC₁, rfl⟩ := hx_bar
    have hv_H'V : v ∈ H'.V := hC₁_sub.1 hvC₁
    have hv_not_diff : v ∉ closure Λ \ C₁.U := fun h => h.2 (C₁.V_subset_U hvC₁)
    rcases hv_H' v hv_H'V hx_Vp with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact (hv_not_diff h3).elim
  have ha'_ab : a' = a ∨ a' = b := hbar_in_ab a' hp_a'b'.2.2.1 hp_a'b'.1.left_mem
  have hb'_ab : b' = a ∨ b' = b := hbar_in_ab b' hp_a'b'.2.2.2 hp_a'b'.1.right_mem
  have hpair_eq : ({a', b'} : Set α) = {a, b} := by
    have hne' : a' ≠ b' := hp_a'b'.2.1
    rcases ha'_ab with rfl | rfl <;> rcases hb'_ab with rfl | rfl
    · exact (hne' rfl).elim
    · rfl
    · exact Set.pair_comm _ _
    · exact (hne' rfl).elim
  have hbar_sub_img : soc_Λ.Ω.bar ⊆ V(η_Λ.imageGraph) := by
    rw [hsoc_Λ_bar]
    rintro _ ⟨v, hv, rfl⟩
    exact η_Λ.bijOn_v.mapsTo hv.1
  refine ⟨η_Λ.imageGraph_le, hp_a'b'.1.mono (hsoc_Λ_G ▸ hG_le_amb), hp_a'b'.2.1,
    hbar_sub_img hp_a'b'.2.2.1, hbar_sub_img hp_a'b'.2.2.2, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro w ⟨hw_p, hw_img⟩
      obtain ⟨v, hv_cl, rfl⟩ := η_Λ.bijOn_v.surjOn hw_img
      obtain ⟨hvH, hv_not_Λ⟩ := hCleared_V_sub hv_cl
      have hw_star : η_Λ.vMap v ∈ V(soc_star.G) := hp_le_star.vertexSet_mono hw_p
      rw [hη_Λ_v v hv_cl, hsoc_star_G, vertexSet_subgraphUnion] at hw_star
      have hv_Δ : v ∈ Δ := by
        rcases hw_star with hw_J | hw_PΔ
        · exfalso
          have hv_atom : ({v} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v, hvH, rfl⟩)
          have hv_in_Λ : v ∈ Λ :=
            hΔ₀_sub_Λ (hΔ₀_atoms {v} hv_atom (hJ_dist v hvH hw_J) (mem_singleton v))
          exact hv_not_Λ.2 hv_in_Λ
        · rw [← hη'_v v hvH] at hw_PΔ
          simp only [arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce,
            mem_inter_iff, mem_union, mem_iUnion, mem_sep_iff] at hw_PΔ
          rcases hw_PΔ.1 with ⟨A, ⟨hA, hA_Δ⟩, hvA⟩ | ⟨hv_seg, hv_pt_Δ⟩
          · exact hA_Δ ((hComp.inter_V_iff A hA v hvH).mpr hvA)
          · rwa [hComp.pt_eq v hvH hv_seg] at hv_pt_Δ
      have hv_not_int₂ : v ∉ discInt Δ₂ :=
        fun hv_int₂ => hv_not_Λ.2 (hcl_C₂_sub (hΔ₂_sub_cl_C₂ hv_int₂.1))
      have hv_H'V : v ∈ H'.V := hV_H'.symm ▸ ⟨hvH, hv_Δ, hv_not_int₂⟩
      have hw_vMap1 : η_1.vMap v = η_Λ.vMap v := by
        rw [hη_1_v v hv_H'V, hη'_v v hvH, hη_Λ_v v hv_cl]
      have hv_res := hv_H' v hv_H'V (hw_vMap1.symm ▸ hw_p)
      rw [hw_vMap1, hdiff_E₁] at hv_res
      rw [hpair_eq]
      rcases hv_res with h1 | h2 | hv_Λ
      · exact Or.inl h1
      · exact Or.inr h2
      · exact (hv_not_Λ.2 hv_Λ).elim
    · rintro w (rfl | rfl)
      · exact ⟨hp_a'b'.1.left_mem, hbar_sub_img hp_a'b'.2.2.1⟩
      · exact ⟨hp_a'b'.1.right_mem, hbar_sub_img hp_a'b'.2.2.2⟩
  · refine Set.disjoint_left.mpr fun b_edge hb_p hb_img => ?_
    obtain ⟨e, he_cl, rfl⟩ := η_Λ.bijOn_e.surjOn hb_img
    obtain ⟨heH, he_not_Λ⟩ := hCleared_E_sub he_cl
    have hb_star : η_Λ.eMap e ∈ E(soc_star.G) := hp_le_star.edgeSet_mono hb_p
    rw [hη_Λ_e e he_cl, hsoc_star_G, edgeSet_subgraphUnion hJ_le hP_Δ_le_amb] at hb_star
    have he_Δ : e ⊆ Δ := by
      rcases hb_star with hb_J | hb_PΔ
      · exfalso
        have hη_le_G' : η.imageGraph ≤ G' := by
          rw [hG'_eq]
          refine le_subgraphSUnion ?_ (Or.inl rfl)
          rintro K (rfl | rfl)
          · exact η.imageGraph_le
          · exact hBrem_le
        exact Set.disjoint_left.mp hDisj_E
          (hη_le_G'.edgeSet_mono (η.bijOn_e.mapsTo heH)) hb_J
      · rw [← hη'_e e heH] at hb_PΔ
        simp only [arrangementPullbackGraph, edgeSet_restrict, mem_inter_iff,
          mem_iUnion, mem_sep_iff] at hb_PΔ
        obtain ⟨A, ⟨hA, hA_Δ⟩, heA⟩ := hb_PΔ.2
        exact ((hComp.inter_E_iff A hA e heH).mpr heA).trans hA_Δ
    have he_Cyl : e ⊆ Δ \ discInt Δ₂ := by
      intro x hxe
      refine ⟨he_Δ hxe, fun hx_int₂ => ?_⟩
      exact (he_not_Λ hxe).2 (hcl_C₂_sub (hΔ₂_sub_cl_C₂ hx_int₂.1))
    have he_H'E : e ∈ H'.E := hE_H'.symm ▸ ⟨heH, he_Cyl⟩
    have hb_eMap1 : η_1.eMap e = η_Λ.eMap e := by
      rw [hη_1_e e he_H'E, hη'_e e heH, hη_Λ_e e he_cl]
    have he_sub_Λ : e ⊆ Λ := hdiff_E₁ ▸ he_H' e he_H'E (hb_eMap1.symm ▸ hb_p)
    obtain ⟨x₀, hx₀⟩ := heH.1
    exact (he_not_Λ hx₀).2 (he_sub_Λ hx₀)

end PaperLib.GraphMinor.GM14
