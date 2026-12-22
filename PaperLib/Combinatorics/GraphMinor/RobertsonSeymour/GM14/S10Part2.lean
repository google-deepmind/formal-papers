/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S10Part1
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
Part 2 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S10`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S10Part1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM14
open Set Topology Graph PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM06
    PaperLib.GraphMinor.GM09 PaperLib.GraphMinor.GM10
  PaperLib.GraphMinor.GM11 Hypergraph
universe u v w
variable {S : Type u} [TopologicalSpace S] [T2Space S]

/-- Base case `G₀ = η₀.imageGraph` in the proof of (10.1) (page 49): placing a thin closed disc
around each edge of `H` via `exists_edge_lens` yields a `T`-local 3-segregation of `G₀` and an
arrangement in `S` compatible with `H`. -/
theorem base_case_10_1 {α : Type v} {β : Type w}
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    {G₀ : Graph α β} {H : Drawing S} {η₀ : SpanEmbedding H G₀}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {θ : ℕ}
    (hV_fin : V(G₀).Finite) (hE_fin : E(G₀).Finite)
    (hRig : IsRigid H) (hMetric : HasTangleMetric H θ T d) (hθ : 17 ≤ θ)
    (hbase : G₀ = η₀.imageGraph) :
    ∃ (S_seg : Set (Society α β)) (α_disc : Society α β → Set S) (α_pt : α → S),
      IsThreeSegregation G₀ S_seg ∧ IsTangleLocal G₀ H η₀ T S_seg ∧
      IsSurfaceArrangement S_seg α_disc α_pt ∧ IsCompatibleWith G₀ H η₀ S_seg α_disc α_pt := by
  classical
  have : ConnectedSpace S := hConn
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hHE_ne : H.E.Nonempty := edgeSet_nonempty_of_isTangle hMetric.1.2.1 (by omega)
  obtain ⟨K, ins, hK, _, _⟩ := hMetric.2
  have hrf := GM11.regionFacts_of_radial ⟨hK.1, hK.2.1⟩ hS hK.2.2 hHE_ne
  have hends : ∀ e ∈ H.E, ∃ u v : S, u ≠ v ∧ closure e ∩ H.V = {u, v} ∧
      IsLineWithEnds (closure e) u v :=
    fun e he => no_loop_of_rigid_tangle hS hConn hRig hMetric (by omega) he
  have hcl_inter : ∀ e ∈ H.E, ∀ f ∈ H.E, e ≠ f → closure e ∩ closure f ⊆ H.V := by
    rintro e he f hf hef y ⟨h₁, h₂⟩
    by_contra hy
    exact hef (H.edge_eq_of_mem he hf ((H.closure_diff_V he).subset ⟨h₁, hy⟩)
      ((H.closure_diff_V hf).subset ⟨h₂, hy⟩))
  -- Construct thin closed discs `D e` around each `e ∈ H.E` inductively over `Finset (Set S)`
  have hex_lenses : ∀ (E_sub : Finset (Set S)), (E_sub : Set (Set S)) ⊆ H.E →
      ∃ D : Set S → Set S,
        ∀ e ∈ E_sub,
          IsClosedDisc (D e) ∧
          closure e ⊆ D e ∧
          D e ∩ H.V = closure e ∩ H.V ∧
          H.U ∩ subBd (D e) = closure e ∩ H.V ∧
          (∀ g ∈ H.E, g ≠ e → D e ∩ closure g ⊆ (closure e ∩ H.V) ∩ (closure g ∩ H.V)) ∧
          (∀ f ∈ E_sub, f ≠ e → D e ∩ D f ⊆ (closure e ∩ H.V) ∩ (closure f ∩ H.V)) := by
    intro E_sub
    induction E_sub using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => ∅, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert e₀ E_sub he₀_not ih =>
      intro hsub
      have he₀H : e₀ ∈ H.E := hsub (Finset.mem_insert_self e₀ E_sub)
      have hsub' : (E_sub : Set (Set S)) ⊆ H.E :=
        (Finset.coe_subset.mpr (Finset.subset_insert e₀ E_sub)).trans hsub
      obtain ⟨D₀, hD₀⟩ := ih hsub'
      obtain ⟨u, v, huv, hcap, hL⟩ := hends e₀ he₀H
      let Z : Set S := H.V ∪ (⋃ g ∈ H.E \ {e₀}, closure g) ∪ (⋃ f ∈ E_sub, D₀ f)
      have hZ : IsClosed Z :=
        (H.finite_V.isClosed.union
          ((H.finite_edges.subset sdiff_subset).isClosed_biUnion fun _ _ => isClosed_closure)).union
          (E_sub.finite_toSet.isClosed_biUnion fun f hf => (hD₀ f hf).1.isClosed)
      have hLZ : closure e₀ ∩ Z ⊆ {u, v} := by
        rw [← hcap]
        rintro x ⟨hxe₀, (hxV | hxg) | hxf⟩
        · exact ⟨hxe₀, hxV⟩
        · simp only [mem_iUnion, exists_prop] at hxg
          obtain ⟨g, ⟨hgH, hge₀⟩, hxg⟩ := hxg
          exact ⟨hxe₀, hcl_inter e₀ he₀H g hgH (Ne.symm hge₀) ⟨hxe₀, hxg⟩⟩
        · simp only [mem_iUnion] at hxf
          obtain ⟨f, hf_in, hxf⟩ := hxf
          have hfe₀ : f ≠ e₀ := fun h => he₀_not (h ▸ hf_in)
          exact ((hD₀ f hf_in).2.2.2.2.1 e₀ he₀H hfe₀.symm ⟨hxf, hxe₀⟩).2
      obtain ⟨D_new, hD_disc, hL_sub, hDZ, hu_bd, hv_bd, hbd_L⟩ :=
        exists_edge_lens_univ hS hL huv hZ hLZ
      have hsubBd_eq : subBd D_new = discBd D_new := IsClosedDisc.subBd_eq_discBd hS hD_disc
      have hD_HV : D_new ∩ H.V = closure e₀ ∩ H.V := by
        apply subset_antisymm
        · rw [hcap]
          exact (inter_subset_inter_right D_new
            (subset_union_left.trans subset_union_left)).trans hDZ
        · exact inter_subset_inter_left H.V hL_sub
      have hD_clg : ∀ g ∈ H.E, g ≠ e₀ →
          D_new ∩ closure g ⊆ (closure e₀ ∩ H.V) ∩ (closure g ∩ H.V) := by
        intro g hg hge₀ x ⟨hxD, hxg⟩
        have hxZ : x ∈ Z := Or.inl (Or.inr (mem_biUnion ⟨hg, hge₀⟩ hxg))
        have hx_uv : x ∈ closure e₀ ∩ H.V := hcap ▸ hDZ ⟨hxD, hxZ⟩
        exact ⟨hx_uv, hxg, hx_uv.2⟩
      have hD_Df : ∀ f ∈ E_sub, f ≠ e₀ →
          D_new ∩ D₀ f ⊆ (closure e₀ ∩ H.V) ∩ (closure f ∩ H.V) := by
        intro f hf _ x ⟨hxD, hxDf⟩
        have hxZ : x ∈ Z := Or.inr (mem_biUnion hf hxDf)
        have hx_uv : x ∈ closure e₀ ∩ H.V := hcap ▸ hDZ ⟨hxD, hxZ⟩
        have hx_f : x ∈ closure f ∩ H.V := (hD₀ f hf).2.2.1 ▸ ⟨hxDf, hx_uv.2⟩
        exact ⟨hx_uv, hx_f⟩
      have hHU_bd : H.U ∩ subBd D_new = closure e₀ ∩ H.V := by
        apply subset_antisymm
        · rintro x ⟨hxU, hxbd⟩
          have hxD : x ∈ D_new := hD_disc.isClosed.closure_eq ▸ hxbd.1
          rw [H.U_eq] at hxU
          rcases hxU with hxV | hxe
          · exact hD_HV ▸ ⟨hxD, hxV⟩
          · simp only [mem_iUnion, exists_prop] at hxe
            obtain ⟨g, hgH, hxg⟩ := hxe
            by_cases hge₀ : g = e₀
            · subst hge₀
              rw [hsubBd_eq] at hxbd
              exact hcap ▸ hbd_L ⟨hxbd, hxg⟩
            · exact (hD_clg g hgH hge₀ ⟨hxD, hxg⟩).1
        · rw [hcap, hsubBd_eq]
          rintro x (rfl | rfl)
          · exact ⟨H.V_subset_U (hcap ▸ Or.inl rfl : x ∈ closure e₀ ∩ H.V).2, hu_bd⟩
          · exact ⟨H.V_subset_U (hcap ▸ Or.inr rfl : x ∈ closure e₀ ∩ H.V).2, hv_bd⟩
      let D : Set S → Set S := fun e => if e = e₀ then D_new else D₀ e
      refine ⟨D, fun e he => ?_⟩
      rcases Finset.mem_insert.mp he with rfl | he_in
      · simp only [D, ↓reduceIte]
        refine ⟨hD_disc, hL_sub, hD_HV, hHU_bd, hD_clg, fun f hf hfe => ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hf_in
        · exact (hfe rfl).elim
        · simp only [hfe, ↓reduceIte]
          exact hD_Df f hf_in hfe
      · have hee₀ : e ≠ e₀ := fun h => he₀_not (h ▸ he_in)
        simp only [D, hee₀, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD₀ e he_in
        refine ⟨h1, h2, h3, h4, h5, fun f hf hfe => ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hf_in
        · simp only [↓reduceIte]
          rw [Set.inter_comm (D₀ e) D_new, Set.inter_comm (closure e ∩ H.V)]
          exact hD_Df e he_in hee₀
        · have hfe₀ : f ≠ e₀ := fun h => he₀_not (h ▸ hf_in)
          simp only [hfe₀, ↓reduceIte]
          exact h6 f hf_in hfe
  obtain ⟨D_map, hD_map⟩ :=
    hex_lenses H.finite_edges.toFinset (fun e he => H.finite_edges.mem_toFinset.mp he)
  have hD : ∀ e ∈ H.E,
      IsClosedDisc (D_map e) ∧
      closure e ⊆ D_map e ∧
      D_map e ∩ H.V = closure e ∩ H.V ∧
      H.U ∩ subBd (D_map e) = closure e ∩ H.V ∧
      (∀ g ∈ H.E, g ≠ e → D_map e ∩ closure g ⊆ (closure e ∩ H.V) ∩ (closure g ∩ H.V)) ∧
      (∀ f ∈ H.E, f ≠ e → D_map e ∩ D_map f ⊆ (closure e ∩ H.V) ∩ (closure f ∩ H.V)) := by
    intro e he
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD_map e (H.finite_edges.mem_toFinset.mpr he)
    exact ⟨h1, h2, h3, h4, h5, fun f hf hfe => h6 f (H.finite_edges.mem_toFinset.mpr hf) hfe⟩
  -- Define `α_pt : α → S` as the inverse of `η₀.vMap` on `V(G₀)`
  obtain ⟨e_some, he_some⟩ := hHE_ne
  obtain ⟨p_some, _⟩ := he_some.1
  let α_pt : α → S := fun x =>
    if hx : ∃ v ∈ H.V, η₀.vMap v = x then Classical.choose hx else p_some
  have hα_pt_vMap : ∀ v ∈ H.V, α_pt (η₀.vMap v) = v := by
    intro v hv
    have hex : ∃ w ∈ H.V, η₀.vMap w = η₀.vMap v := ⟨v, hv, rfl⟩
    have hch := Classical.choose_spec hex
    simp only [α_pt, hex, ↓reduceDIte]
    exact η₀.bijOn_v.injOn hch.1 hv hch.2
  have hα_pt_inj : InjOn α_pt V(G₀) := by
    intro x hx y hy hxy
    obtain ⟨u, huV, rfl⟩ := η₀.bijOn_v.surjOn (hbase ▸ hx)
    obtain ⟨v, hvV, rfl⟩ := η₀.bijOn_v.surjOn (hbase ▸ hy)
    rw [hα_pt_vMap u huV, hα_pt_vMap v hvV] at hxy
    rw [hxy]
  -- For each `e ∈ H.E`, define the single-edge subgraph `G_e` and natural order `Ω_e`
  have hVG₀ : V(G₀) = V(η₀.imageGraph) := congrArg (fun K => V(K)) hbase
  have hEG₀ : E(G₀) = E(η₀.imageGraph) := congrArg (fun K => E(K)) hbase
  let V_e : Set S → Set α := fun e => η₀.vMap '' (closure e ∩ H.V)
  have hVe_sub : ∀ e : Set S, V_e e ⊆ V(G₀) := by
    rintro e _ ⟨v, ⟨_, hvV⟩, rfl⟩
    rw [hVG₀]
    exact η₀.bijOn_v.mapsTo hvV
  let G_e : Set S → Graph α β := fun e => (G₀.induce (V_e e)).restrict {η₀.eMap e}
  have hGe_le : ∀ e : Set S, G_e e ≤ G₀ := fun e => restrict_le.trans (G₀.induce_le (hVe_sub e))
  have hV_Ge : ∀ e : Set S, V(G_e e) = V_e e := fun e => by simp [G_e]
  have hE_Ge : ∀ e ∈ H.E, E(G_e e) = {η₀.eMap e} := by
    intro e he
    ext f_G
    simp only [G_e, edgeSet_restrict, edgeSet_induce, mem_inter_iff, mem_singleton_iff]
    refine ⟨fun h => h.2, ?_⟩
    rintro rfl
    have he_G₀ : η₀.eMap e ∈ E(G₀) := by
      rw [hEG₀]
      exact η₀.bijOn_e.mapsTo he
    obtain ⟨x, y, hlink⟩ := G₀.exists_isLink_of_mem_edgeSet he_G₀
    obtain ⟨u, huV, rfl⟩ := η₀.bijOn_v.surjOn (hbase ▸ hlink.left_mem)
    obtain ⟨v, hvV, rfl⟩ := η₀.bijOn_v.surjOn (hbase ▸ hlink.right_mem)
    have hlink_H : η₀.imageGraph.IsLink (η₀.eMap e) (η₀.vMap u) (η₀.vMap v) := hbase ▸ hlink
    have hu_cl : u ∈ closure e := (η₀.inc_iff e he u huV).mp hlink_H.inc_left
    have hv_cl : v ∈ closure e := (η₀.inc_iff e he v hvV).mp hlink_H.inc_right
    exact ⟨⟨η₀.vMap u, η₀.vMap v, hlink, ⟨u, ⟨hu_cl, huV⟩, rfl⟩, ⟨v, ⟨hv_cl, hvV⟩, rfl⟩⟩, rfl⟩
  let Ω_triv : CyclicPerm α :=
    { bar := ∅
      finite_bar := finite_empty
      toFun := id
      bijOn := bijOn_id ∅
      single_orbit := fun _ h => h.elim }
  have hΩ_ex : ∀ e : Set S,
      ∃ Ω : CyclicPerm α,
        e ∈ H.E → Ω.bar = V_e e ∧ IsNaturalOrderFrom α_pt Ω (subBd (D_map e)) := by
    intro e
    by_cases he : e ∈ H.E
    · have hF : IsOArc (subBd (D_map e)) :=
        IsClosedDisc.subBd_eq_discBd hS (hD e he).1 ▸ (hD e he).1.isOArc_discBd
      have hY_fin : (V_e e).Finite := (H.finite_V.subset inter_subset_right).image η₀.vMap
      have hinj : InjOn α_pt (V_e e) := hα_pt_inj.mono (hVe_sub e)
      have hYF : MapsTo α_pt (V_e e) (subBd (D_map e)) := by
        rintro _ ⟨v, hv_cl, rfl⟩
        rw [hα_pt_vMap v hv_cl.2]
        exact ((hD e he).2.2.2.1 ▸ hv_cl).2
      obtain ⟨Ω, hbar, hNat⟩ := exists_natural_order_injOn hF hY_fin hinj hYF
      exact ⟨Ω, fun _ => ⟨hbar, hNat⟩⟩
    · exact ⟨Ω_triv, fun h => (he h).elim⟩
  choose Ω_map hΩ_map using hΩ_ex
  let S_map : Set S → Society α β := fun e =>
    if he : e ∈ H.E then
      ⟨G_e e, Ω_map e, hV_fin.subset (hGe_le e).vertexSet_mono,
        hE_fin.subset (hGe_le e).edgeSet_mono, (hΩ_map e he).1 ▸ (hV_Ge e).symm.subset⟩
    else
      ⟨⊥, Ω_triv, finite_empty, finite_empty, empty_subset _⟩
  have hS_map_G : ∀ e ∈ H.E, (S_map e).G = G_e e := by
    intro e he
    simp [S_map, he]
  have hS_map_Ω : ∀ e ∈ H.E, (S_map e).Ω = Ω_map e := by
    intro e he
    simp [S_map, he]
  have hS_map_inj : InjOn S_map H.E := by
    intro e₁ he₁ e₂ he₂ hEq
    have hE_eq : E((S_map e₁).G) = E((S_map e₂).G) := by rw [hEq]
    rw [hS_map_G e₁ he₁, hS_map_G e₂ he₂, hE_Ge e₁ he₁, hE_Ge e₂ he₂,
      singleton_eq_singleton_iff] at hE_eq
    exact η₀.bijOn_e.injOn he₁ he₂ hE_eq
  let S_seg : Set (Society α β) := S_map '' H.E
  let α_disc : Society α β → Set S := fun S₀ =>
    if h : ∃ e ∈ H.E, S_map e = S₀ then D_map (Classical.choose h) else ∅
  have hα_disc_eq : ∀ e ∈ H.E, α_disc (S_map e) = D_map e := by
    intro e he
    have hex : ∃ f ∈ H.E, S_map f = S_map e := ⟨e, he, rfl⟩
    have hch := Classical.choose_spec hex
    simp only [α_disc, hex, ↓reduceDIte]
    rw [hS_map_inj hch.1 he hch.2]
  have hsegV_sub : segregationVertices S_seg ⊆ V(G₀) := by
    rintro x hx
    simp only [segregationVertices, mem_iUnion, exists_prop] at hx
    obtain ⟨_, ⟨e, he, rfl⟩, hx_bar⟩ := hx
    exact (hGe_le e).vertexSet_mono (hS_map_G e he ▸ (S_map e).bar_subset hx_bar)
  have hS_seg_le : ∀ S₀ ∈ S_seg, S₀.G ≤ G₀ := by
    rintro _ ⟨e, he, rfl⟩
    rw [hS_map_G e he]
    exact hGe_le e
  have hS_seg_le_img : ∀ Q ∈ (fun S₀ : Society α β => S₀.G) '' S_seg, Q ≤ G₀ := by
    rintro _ ⟨S₀, hS₀, rfl⟩
    exact hS_seg_le S₀ hS₀
  have h3seg : IsThreeSegregation G₀ S_seg := by
    refine ⟨⟨H.finite_edges.image S_map, hS_seg_le, ?_, ?_, ?_⟩, ?_⟩
    · refine (Compatible.of_le_le (subgraphSUnion_le hS_seg_le_img) le_rfl).ext ?_ ?_
      · rw [vertexSet_subgraphSUnion]
        ext x
        simp only [mem_iUnion, mem_image, exists_prop]
        refine ⟨fun ⟨_, ⟨S₀, hS₀, rfl⟩, hx⟩ => (hS_seg_le S₀ hS₀).vertexSet_mono hx,
          fun hxG₀ => ?_⟩
        obtain ⟨v, hvH, rfl⟩ := η₀.bijOn_v.surjOn (hbase ▸ hxG₀)
        obtain ⟨e, heH, hve⟩ := GM11.exists_edge_of_regionFacts hS hrf hvH
        refine ⟨G_e e, ⟨S_map e, ⟨e, heH, rfl⟩, hS_map_G e heH⟩, ?_⟩
        rw [hV_Ge e]
        exact ⟨v, ⟨hve, hvH⟩, rfl⟩
      · rw [edgeSet_subgraphSUnion hS_seg_le_img]
        ext e_G
        simp only [mem_iUnion, mem_image, exists_prop]
        refine ⟨fun ⟨_, ⟨S₀, hS₀, rfl⟩, he⟩ => (hS_seg_le S₀ hS₀).edgeSet_mono he,
          fun heG₀ => ?_⟩
        obtain ⟨e, heH, rfl⟩ := η₀.bijOn_e.surjOn (hbase ▸ heG₀)
        refine ⟨G_e e, ⟨S_map e, ⟨e, heH, rfl⟩, hS_map_G e heH⟩, ?_⟩
        rw [hE_Ge e heH]
        exact mem_singleton _
    · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ _
      rw [hS_map_G e₁ he₁, hS_map_G e₂ he₂, hV_Ge e₁, hV_Ge e₂,
        hS_map_Ω e₁ he₁, hS_map_Ω e₂ he₂, (hΩ_map e₁ he₁).1, (hΩ_map e₂ he₂).1]
    · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
      have he_ne : e₁ ≠ e₂ := fun h => hne (h ▸ rfl)
      rw [hS_map_G e₁ he₁, hS_map_G e₂ he₂, hE_Ge e₁ he₁, hE_Ge e₂ he₂,
        disjoint_singleton]
      exact fun h => he_ne (η₀.bijOn_e.injOn he₁ he₂ h)
    · rintro _ ⟨e, he, rfl⟩
      rw [hS_map_Ω e he, (hΩ_map e he).1]
      obtain ⟨u, v, _, hcap, _⟩ := hends e he
      have hcard : (V_e e).ncard ≤ 2 := by
        change (η₀.vMap '' (closure e ∩ H.V)).ncard ≤ 2
        rw [hcap]
        exact (ncard_image_le ((finite_singleton v).insert u)).trans
          ((ncard_insert_le u {v}).trans (by simp))
      omega
  have hArr : IsSurfaceArrangement S_seg α_disc α_pt := by
    refine ⟨?_, ?_, ?_, hα_pt_inj.mono hsegV_sub, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      rw [hα_disc_eq e he, hS_map_Ω e he, (hΩ_map e he).1]
      refine ⟨(hD e he).1, ?_⟩
      rintro _ ⟨v, hv_cl, rfl⟩
      rw [hα_pt_vMap v hv_cl.2]
      exact ((hD e he).2.2.2.1 ▸ hv_cl).2
    · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
      have he_ne : e₁ ≠ e₂ := fun h => hne (h ▸ rfl)
      rw [hα_disc_eq e₁ he₁, hα_disc_eq e₂ he₂,
        hS_map_Ω e₁ he₁, hS_map_Ω e₂ he₂, (hΩ_map e₁ he₁).1, (hΩ_map e₂ he₂).1]
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := (hD e₁ he₁).2.2.2.2.2 e₂ he₂ he_ne.symm hx
      exact ⟨η₀.vMap x, ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩, hα_pt_vMap x hx₁.2⟩
    · rintro _ ⟨e, he, rfl⟩ x ⟨_, hxbd⟩
      exact (hxbd (hS.2.2 x)).elim
    · rintro _ ⟨e, he, rfl⟩
      rw [hα_disc_eq e he, hS_map_Ω e he]
      exact (hΩ_map e he).2
  have hComp : IsCompatibleWith G₀ H η₀ S_seg α_disc α_pt := by
    refine ⟨fun v hv _ => hα_pt_vMap v hv, ?_, ?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      rw [hα_disc_eq e he, (hD e he).2.2.2.1, hS_map_Ω e he, (hΩ_map e he).1]
      ext v
      simp only [mem_inter_iff, mem_sep_iff, V_e, mem_image]
      refine ⟨fun ⟨hv_cl, hvH⟩ => ⟨hvH, v, ⟨hv_cl, hvH⟩, rfl⟩,
        fun ⟨hvH, w, ⟨hw_cl, hwH⟩, hEq⟩ => ?_⟩
      have hwv : w = v := η₀.bijOn_v.injOn hwH hvH hEq
      exact ⟨hwv ▸ hw_cl, hvH⟩
    · rintro _ ⟨e, he, rfl⟩ v hvH
      rw [hα_disc_eq e he, hS_map_G e he, hV_Ge e]
      simp only [V_e, mem_image]
      refine ⟨fun hvD => ⟨v, (hD e he).2.2.1 ▸ ⟨hvD, hvH⟩, rfl⟩,
        fun ⟨w, ⟨hw_cl, hwH⟩, hEq⟩ => ?_⟩
      have hwv : w = v := η₀.bijOn_v.injOn hwH hvH hEq
      exact (hD e he).2.1 (hwv ▸ hw_cl)
    · rintro _ ⟨e, he, rfl⟩ f hfH
      rw [hα_disc_eq e he, hS_map_G e he, hE_Ge e he, mem_singleton_iff]
      refine ⟨fun hfD => ?_, fun hEq => ?_⟩
      · by_contra hne
        have hf_ne_e : f ≠ e := fun h => hne (h ▸ rfl)
        obtain ⟨p, hp⟩ := hfH.1
        have hp_in : p ∈ D_map e ∩ closure f := ⟨hfD hp, subset_closure hp⟩
        have hp_V : p ∈ H.V := ((hD e he).2.2.2.2.1 f hfH hf_ne_e hp_in).1.2
        exact (hfH.2.1 hp).2 hp_V
      · have hfe : f = e := η₀.bijOn_e.injOn hfH he hEq
        subst hfe
        exact subset_closure.trans (hD f hfH).2.1
  have hLoc : IsTangleLocal G₀ H η₀ T S_seg := by
    rintro _ ⟨e, he, rfl⟩ B hsepB hVB_eq
    rw [hS_map_G e he] at hsepB hVB_eq
    rw [hS_map_Ω e he, (hΩ_map e he).1] at hVB_eq
    have hV_B_eq : V(B) = V(G₀) := by
      have hsub : V_e e ⊆ V(B) := by
        rw [← hVB_eq]
        exact inter_subset_right
      have hu : V(G_e e) ∪ V(B) = V(G₀) := hsepB.2.2.1
      rw [hV_Ge e] at hu
      exact (union_eq_right.mpr hsub).symm.trans hu
    have hE_B_eq : E(B) = E(G₀) \ {η₀.eMap e} := by
      have hu : E(G_e e) ∪ E(B) = E(G₀) := hsepB.2.2.2.1
      have hd : Disjoint E(G_e e) E(B) := hsepB.2.2.2.2
      rw [hE_Ge e he] at hu hd
      ext f_G
      simp only [mem_sdiff, mem_singleton_iff]
      refine ⟨fun hfB => ⟨hsepB.2.1.edgeSet_mono hfB,
        fun hEq => Set.disjoint_left.mp hd (hEq ▸ mem_singleton _) hfB⟩,
        fun ⟨hfG₀, hne⟩ => (hu.symm ▸ hfG₀).resolve_left hne⟩
    have he_hyp : e ∈ H.toHypergraph.edgeSet :=
      (PaintingOrDrawing.toHypergraph_edgeSet (Γ := PaintingOrDrawing.drawing H)).symm ▸ he
    let A_H : Hypergraph S (Set S) := GM10.edgeHypergraph H.toHypergraph e
    let B_H : Hypergraph S (Set S) := H.toHypergraph.deleteEdges {e}
    have hVA_H : A_H.vertexSet = closure e ∩ H.V := ends_toHypergraph_eq he
    have hEA_H : A_H.edgeSet = {e} := rfl
    have hsep_H : H.toHypergraph.IsSeparation A_H B_H :=
      GM10.isSeparation_edgeHypergraph_deleteEdges he_hyp
    have hord_H : separationOrder A_H B_H < θ := by
      obtain ⟨u, v, _, hcap, _⟩ := hends e he
      have hV_inter : (A_H ∩ B_H).vertexSet = {u, v} := by
        change A_H.vertexSet ∩ H.V = {u, v}
        rw [hVA_H, Set.inter_assoc, Set.inter_self, hcap]
      rw [separationOrder, hV_inter]
      have hle2 : ({u, v} : Set S).ncard ≤ 2 := (ncard_insert_le u {v}).trans (by simp)
      omega
    have hAB_T : (A_H, B_H) ∈ T :=
      (hMetric.1.2.1.axiom1 hsep_H hord_H).resolve_right
        (fun hBA => hMetric.1.2.1.axiom3 hBA rfl)
    refine ⟨A_H, B_H, hsep_H, ?_, ?_, ?_, ?_, hAB_T⟩
    · rw [hS_map_G e he, hV_Ge e, hVA_H]
      ext v
      simp only [mem_inter_iff, mem_sep_iff, V_e, mem_image]
      refine ⟨fun ⟨hve, hvH⟩ => ⟨hvH, v, ⟨hve, hvH⟩, rfl⟩,
        fun ⟨hvH, w, ⟨hwe, hwH⟩, hEq⟩ => ?_⟩
      have hwv : w = v := η₀.bijOn_v.injOn hwH hvH hEq
      exact ⟨hwv ▸ hwe, hvH⟩
    · rw [hV_B_eq]
      ext v
      change v ∈ H.V ↔ v ∈ H.V ∧ η₀.vMap v ∈ V(G₀)
      refine ⟨fun hvH => ⟨hvH, ?_⟩, fun h => h.1⟩
      rw [hVG₀]
      exact η₀.bijOn_v.mapsTo hvH
    · rw [hS_map_G e he, hE_Ge e he, hEA_H]
      ext f
      simp only [mem_singleton_iff, mem_sep_iff]
      exact ⟨fun hfe => ⟨hfe ▸ he, hfe ▸ rfl⟩, fun ⟨hfH, hEq⟩ => η₀.bijOn_e.injOn hfH he hEq⟩
    · rw [hE_B_eq]
      ext f
      change f ∈ H.E \ {e} ↔ f ∈ H.E ∧ η₀.eMap f ∈ E(G₀) \ {η₀.eMap e}
      simp only [mem_sdiff, mem_singleton_iff]
      refine ⟨fun ⟨hfH, hne⟩ => ⟨hfH, ⟨by rw [hEG₀]; exact η₀.bijOn_e.mapsTo hfH,
        fun hEq => hne (η₀.bijOn_e.injOn hfH he hEq)⟩⟩,
        fun ⟨hfH, _, hne⟩ => ⟨hfH, fun hfe => hne (hfe ▸ rfl)⟩⟩
  exact ⟨S_seg, α_disc, α_pt, h3seg, hLoc, hArr, hComp⟩

/-! ## Disc Replacement and Arrangement Gluing for (10.1) (pages 49–50) -/

omit [T2Space S] in
/-- Piecewise-linear strictly increasing interpolation between `a 0 < a 1 < ... < a (n + 1)` and
`b 0 < b 1 < ... < b (n + 1)`. -/
private theorem exists_strictMonoOn_interp (n : ℕ) (a b : ℕ → ℝ)
    (ha : StrictMono a) (hb : StrictMono b) :
    ∃ τ : ℝ → ℝ,
      ContinuousOn τ (Icc (a 0) (a (n + 1))) ∧
      StrictMonoOn τ (Icc (a 0) (a (n + 1))) ∧
      ∀ i ≤ n + 1, τ (a i) = b i := by
  induction n with
  | zero =>
    have ha01 : a 0 < a 1 := ha Nat.zero_lt_one
    have hb01 : b 0 < b 1 := hb Nat.zero_lt_one
    have hslope : 0 < (b 1 - b 0) / (a 1 - a 0) := div_pos (by linarith) (by linarith)
    let τ : ℝ → ℝ := fun x => b 0 + (b 1 - b 0) / (a 1 - a 0) * (x - a 0)
    refine ⟨τ, by fun_prop, ?_, ?_⟩
    · intro x _ y _ hxy
      dsimp only [τ]
      nlinarith
    · intro i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · simp [τ]
      · dsimp only [τ]
        have hne : a 1 - a 0 ≠ 0 := by linarith
        rw [div_mul_cancel₀ _ hne]
        ring
  | succ n ih =>
    obtain ⟨τ₀, hcont₀, hmono₀, hval₀⟩ := ih
    have ha_step : a (n + 1) < a (n + 2) := ha (Nat.lt_succ_self (n + 1))
    have hb_step : b (n + 1) < b (n + 2) := hb (Nat.lt_succ_self (n + 1))
    have ha0_le : a 0 ≤ a (n + 1) := ha.monotone (Nat.zero_le (n + 1))
    have hslope : 0 < (b (n + 2) - b (n + 1)) / (a (n + 2) - a (n + 1)) :=
      div_pos (by linarith) (by linarith)
    let τ₁ : ℝ → ℝ := fun x =>
      b (n + 1) + (b (n + 2) - b (n + 1)) / (a (n + 2) - a (n + 1)) * (x - a (n + 1))
    let τ : ℝ → ℝ := fun x => if x ≤ a (n + 1) then τ₀ x else τ₁ x
    have hτ_left : ∀ x ≤ a (n + 1), τ x = τ₀ x := fun x hx => by simp [τ, hx]
    have hτ_right : ∀ x, a (n + 1) ≤ x → τ x = τ₁ x := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp [τ, τ₁, hval₀ (n + 1) le_rfl]
      · have hnot : ¬ x ≤ a (n + 1) := not_le.mpr hlt
        simp [τ, hnot]
    have hcont₁ : ContinuousOn τ (Icc (a (n + 1)) (a (n + 2))) := by
      refine (by fun_prop : ContinuousOn τ₁ (Icc (a (n + 1)) (a (n + 2)))).congr ?_
      intro x hx
      exact hτ_right x hx.1
    have hcont₀' : ContinuousOn τ (Icc (a 0) (a (n + 1))) := by
      refine hcont₀.congr ?_
      intro x hx
      exact hτ_left x hx.2
    have hIcc_union : Icc (a 0) (a (n + 1)) ∪ Icc (a (n + 1)) (a (n + 2)) = Icc (a 0) (a (n + 2)) :=
      Icc_union_Icc_eq_Icc ha0_le ha_step.le
    refine ⟨τ, ?_, ?_, ?_⟩
    · rw [← hIcc_union]
      exact hcont₀'.union_of_isClosed hcont₁ isClosed_Icc isClosed_Icc
    · intro x hx y hy hxy
      by_cases hy_le : y ≤ a (n + 1)
      · have hx_le : x ≤ a (n + 1) := hxy.le.trans hy_le
        rw [hτ_left x hx_le, hτ_left y hy_le]
        exact hmono₀ ⟨hx.1, hx_le⟩ ⟨hy.1, hy_le⟩ hxy
      · have hy_gt : a (n + 1) < y := not_le.mp hy_le
        by_cases hx_le : x ≤ a (n + 1)
        · have h1 : τ x ≤ b (n + 1) := by
            rw [hτ_left x hx_le, ← hval₀ (n + 1) le_rfl]
            exact hmono₀.monotoneOn ⟨hx.1, hx_le⟩ ⟨ha0_le, le_rfl⟩ hx_le
          have h2 : b (n + 1) < τ y := by
            rw [hτ_right y hy_gt.le]
            dsimp only [τ₁]
            nlinarith
          exact h1.trans_lt h2
        · have hx_gt : a (n + 1) < x := not_le.mp hx_le
          rw [hτ_right x hx_gt.le, hτ_right y hy_gt.le]
          dsimp only [τ₁]
          nlinarith
    · intro i hi
      rcases Nat.of_le_succ hi with hi_le | rfl
      · rw [hτ_left (a i) (ha.monotone hi_le)]
        exact hval₀ i hi_le
      · rw [hτ_right (a (n + 2)) ha_step.le]
        dsimp only [τ₁]
        have hne : a (n + 2) - a (n + 1) ≠ 0 := by linarith
        rw [div_mul_cancel₀ _ hne]
        ring

omit [T2Space S] in
/-- Given `m ≥ 1` and strictly increasing sequences `t₁, t₂ : ℕ → ℝ` with
`t₁ i < t₁ 0 + 2π` and `t₂ i < t₂ 0 + 2π` for `i < m`, there is a homeomorphism
`h_circ : Circle ≃ₜ Circle` mapping `Circle.exp (t₁ i)` to `Circle.exp (t₂ i)` for all `i < m`. -/
private theorem exists_circle_homeo_matching_angles (m : ℕ) (hm : 1 ≤ m)
    (t₁ t₂ : ℕ → ℝ) (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (hbd₁ : ∀ i < m, t₁ i < t₁ 0 + 2 * Real.pi)
    (hbd₂ : ∀ i < m, t₂ i < t₂ 0 + 2 * Real.pi) :
    ∃ h_circ : Circle ≃ₜ Circle,
      ∀ i < m, h_circ (Circle.exp (t₁ i)) = Circle.exp (t₂ i) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let a : ℕ → ℝ := fun i =>
    if i < m then (t₁ i - t₁ 0) / (2 * Real.pi) else 1 + (i - m : ℕ)
  let b : ℕ → ℝ := fun i =>
    if i < m then (t₂ i - t₂ 0) / (2 * Real.pi) else 1 + (i - m : ℕ)
  have ha_mono : StrictMono a := by
    intro i j hij
    dsimp only [a]
    by_cases hj : j < m
    · have hi : i < m := hij.trans hj
      simp only [hi, hj, ↓reduceIte]
      exact div_lt_div_of_pos_right (by linarith [ht₁ hij]) hpi
    · by_cases hi : i < m
      · simp only [hi, hj, ↓reduceIte]
        have hlt : (t₁ i - t₁ 0) / (2 * Real.pi) < 1 := by
          rw [div_lt_one hpi]
          linarith [hbd₁ i hi]
        have hge : (0 : ℝ) ≤ (j - m : ℕ) := Nat.cast_nonneg _
        linarith
      · simp only [hi, hj, ↓reduceIte]
        have hsub : i - m < j - m := by omega
        have hcast : ((i - m : ℕ) : ℝ) < ((j - m : ℕ) : ℝ) := Nat.cast_lt.mpr hsub
        linarith
  have hb_mono : StrictMono b := by
    intro i j hij
    dsimp only [b]
    by_cases hj : j < m
    · have hi : i < m := hij.trans hj
      simp only [hi, hj, ↓reduceIte]
      exact div_lt_div_of_pos_right (by linarith [ht₂ hij]) hpi
    · by_cases hi : i < m
      · simp only [hi, hj, ↓reduceIte]
        have hlt : (t₂ i - t₂ 0) / (2 * Real.pi) < 1 := by
          rw [div_lt_one hpi]
          linarith [hbd₂ i hi]
        have hge : (0 : ℝ) ≤ (j - m : ℕ) := Nat.cast_nonneg _
        linarith
      · simp only [hi, hj, ↓reduceIte]
        have hsub : i - m < j - m := by omega
        have hcast : ((i - m : ℕ) : ℝ) < ((j - m : ℕ) : ℝ) := Nat.cast_lt.mpr hsub
        linarith
  have hm0 : 0 < m := hm
  have ha0 : a 0 = 0 := by simp [a, hm0]
  have hb0 : b 0 = 0 := by simp [b, hm0]
  have ham : a m = 1 := by simp [a]
  have hbm : b m = 1 := by simp [b]
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  obtain ⟨τ, hcont, hmono, hval⟩ := exists_strictMonoOn_interp (m - 1) a b ha_mono hb_mono
  rw [← hm_eq, ha0, ham] at hcont hmono
  rw [← hm_eq] at hval
  have hτ0 : τ 0 = 0 := by
    have h := hval 0 (Nat.zero_le m)
    rwa [ha0, hb0] at h
  have hτ1 : τ 1 = τ 0 + 1 := by
    have h := hval m le_rfl
    rw [ham, hbm] at h
    rw [hτ0, zero_add, h]
  obtain ⟨h₀, _, hh₀⟩ := exists_circle_homeo hcont hmono hτ1
  let rot₁ : Circle ≃ₜ Circle := Homeomorph.mulRight (Circle.exp (-t₁ 0))
  let rot₂ : Circle ≃ₜ Circle := Homeomorph.mulRight (Circle.exp (t₂ 0))
  refine ⟨(rot₁.trans h₀).trans rot₂, fun i hi => ?_⟩
  have hai_mem : a i ∈ Icc (0 : ℝ) 1 := by
    rw [← ha0, ← ham]
    exact ⟨ha_mono.monotone (Nat.zero_le i), ha_mono.monotone (le_of_lt hi)⟩
  have hai_ee : ee (a i) = rot₁ (Circle.exp (t₁ i)) := by
    change Circle.exp (2 * Real.pi * a i) = Circle.exp (t₁ i) * Circle.exp (-t₁ 0)
    dsimp only [a]
    simp only [hi, ↓reduceIte]
    rw [mul_div_cancel₀ _ (ne_of_gt hpi), ← Circle.exp_add, sub_eq_add_neg]
  have hbi_ee : ee (b i) = Circle.exp (t₂ i - t₂ 0) := by
    dsimp only [ee, b]
    simp only [hi, ↓reduceIte]
    rw [mul_div_cancel₀ _ (ne_of_gt hpi)]
  simp only [Homeomorph.trans_apply]
  rw [← hai_ee, hh₀ (a i) hai_mem, hval i (le_of_lt hi), hbi_ee]
  change Circle.exp (t₂ i - t₂ 0) * Circle.exp (t₂ 0) = Circle.exp (t₂ i)
  rw [← Circle.exp_add, sub_add_cancel]

omit [T2Space S] in
/-- Given two closed discs `D₁` and `D₂` and a homeomorphism `e_bd : discBd D₁ ≃ₜ discBd D₂`,
there exist mutually-inverse continuous maps `f : S₁ → S₂` and `f' : S₂ → S₁` between `D₁` and `D₂`
extending `e_bd`. -/
private theorem exists_disc_extension_of_bd_homeo
    {S₁ : Type*} {S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    {D₁ : Set S₁} {D₂ : Set S₂} (hD₁ : IsClosedDisc D₁) (hD₂ : IsClosedDisc D₂)
    (e_bd : discBd D₁ ≃ₜ discBd D₂) :
    ∃ (f : S₁ → S₂) (f' : S₂ → S₁),
      MapsTo f D₁ D₂ ∧ MapsTo f' D₂ D₁ ∧
      ContinuousOn f D₁ ∧ ContinuousOn f' D₂ ∧
      LeftInvOn f' f D₁ ∧ LeftInvOn f f' D₂ ∧
      ∀ x : discBd D₁, f x.val = (e_bd x).val := by
  obtain ⟨h₁, g₁, c₁⟩ := hD₁.exists_isChart
  obtain ⟨h₂, g₂, c₂⟩ := hD₂.exists_isChart
  have hsub₁ := Surface.discBd_subset D₁
  have hsub₂ := Surface.discBd_subset D₂
  have hs_sub : Metric.sphere (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 :=
      Metric.sphere_subset_closedBall
  obtain ⟨e₁', he₁'⟩ := exists_homeomorph_image (c₁.hc.mono hsub₁)
    (by rw [c₁.bd]; exact c₁.gc.mono hs_sub) (c₁.gh.mono hsub₁)
  let e₁ : discBd D₁ ≃ₜ Metric.sphere (0 : ℂ) 1 := e₁'.trans (Homeomorph.setCongr c₁.bd)
  have he₁ : ∀ x : discBd D₁, (e₁ x).val = h₁ x.val := fun x => he₁' x
  obtain ⟨e₂', he₂'⟩ := exists_homeomorph_image (c₂.hc.mono hsub₂)
    (by rw [c₂.bd]; exact c₂.gc.mono hs_sub) (c₂.gh.mono hsub₂)
  let e₂ : discBd D₂ ≃ₜ Metric.sphere (0 : ℂ) 1 := e₂'.trans (Homeomorph.setCongr c₂.bd)
  have he₂ : ∀ x : discBd D₂, (e₂ x).val = h₂ x.val := fun x => he₂' x
  let e_sph : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : ℂ) 1 := (e₁.symm.trans e_bd).trans e₂
  obtain ⟨h₀, k₀, m, hh₀⟩ := exists_bdMatch e_sph
  obtain ⟨ψ, χ, m', hψ⟩ := exists_bdMatch_closedInner oArc_sphere oArc_sphere m
  rw [closedInner_sphere] at m'
  obtain ⟨m_maps₁, m_maps₂, m_left, m_right, m_cont₁, m_cont₂⟩ := m'
  let f : S₁ → S₂ := g₂ ∘ ψ ∘ h₁
  let f' : S₂ → S₁ := g₁ ∘ χ ∘ h₂
  refine ⟨f, f', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact c₂.gm (m_maps₁ (c₁.hm hx))
  · intro y hy
    exact c₁.gm (m_maps₂ (c₂.hm hy))
  · exact c₂.gc.comp (m_cont₁.comp c₁.hc c₁.hm) (m_maps₁.comp c₁.hm)
  · exact c₁.gc.comp (m_cont₂.comp c₂.hc c₂.hm) (m_maps₂.comp c₂.hm)
  · intro x hx
    dsimp only [f, f', Function.comp_apply]
    rw [c₂.hg (m_maps₁ (c₁.hm hx)), m_left (c₁.hm hx), c₁.gh hx]
  · intro y hy
    dsimp only [f, f', Function.comp_apply]
    rw [c₁.hg (m_maps₂ (c₂.hm hy)), m_right (c₂.hm hy), c₂.gh hy]
  · intro x
    dsimp only [f, Function.comp_apply]
    have hx_sph : h₁ x.val ∈ Metric.sphere (0 : ℂ) 1 := c₁.bd ▸ mem_image_of_mem h₁ x.property
    have he₁_x : (⟨h₁ x.val, hx_sph⟩ : Metric.sphere (0 : ℂ) 1) = e₁ x := Subtype.ext (he₁ x).symm
    rw [hψ hx_sph, hh₀ ⟨h₁ x.val, hx_sph⟩, he₁_x]
    simp only [e_sph, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rw [he₂ (e_bd x), c₂.gh (hsub₂ (e_bd x).property)]

omit [T2Space S] in
/-- Given `AgreesWithOArcHomeo ν Ω C φ`, `InjOn ν Ω.bar`, and a nonempty `Ω`-clockwise list `L`,
there is a strictly increasing sequence `t : ℕ → ℝ` with `t i < t 0 + 2π` and
`(φ (Circle.exp (t i))).1 = ν (L[i])` for all `i < L.length`. -/
private theorem exists_angles_of_isClockwiseSeq
    {S₁ : Type*} [TopologicalSpace S₁] {α : Type*}
    {ν : α → S₁} {Ω : CyclicPerm α} {C : Set S₁} {φ : Circle ≃ₜ C} {L : List α}
    (hA : AgreesWithOArcHomeo ν Ω C φ) (hinj : InjOn ν Ω.bar)
    (hcw : Ω.IsClockwiseSeq L) (hlen : 1 ≤ L.length) :
    ∃ t : ℕ → ℝ,
      StrictMono t ∧
      (∀ i < L.length, t i < t 0 + 2 * Real.pi) ∧
      ∀ (i : ℕ) (hi : i < L.length), (φ (Circle.exp (t i))).val = ν (L[i]'hi) := by
  classical
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  let pt : ℝ → S₁ := fun t => (φ (Circle.exp t)).val
  have hpt_eq_iff : ∀ t₁ t₂ : ℝ, pt t₁ = pt t₂ ↔ ∃ m : ℤ, t₁ = t₂ + m * (2 * Real.pi) := by
    intro t₁ t₂
    constructor
    · intro h
      have h1 : φ (Circle.exp t₁) = φ (Circle.exp t₂) := Subtype.ext h
      exact Circle.exp_eq_exp.mp (φ.injective h1)
    · rintro ⟨m, rfl⟩
      have h2 : Circle.exp (t₂ + m * (2 * Real.pi)) = Circle.exp t₂ :=
        Circle.exp_eq_exp.mpr ⟨m, rfl⟩
      simp [pt, h2]
  have hpt_inj : ∀ t₀ : ℝ, InjOn pt (Ico t₀ (t₀ + 2 * Real.pi)) := by
    intro t₀ t₁ ht₁ t₂ ht₂ h
    obtain ⟨m, rfl⟩ := (hpt_eq_iff t₁ t₂).mp h
    have hm0 : m = 0 := by
      by_contra hm
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have : (m : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hm_le hpi.le
        linarith [ht₁.1, ht₂.2]
      · have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hgt
        have : 1 * (2 * Real.pi) ≤ (m : ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hm_ge hpi.le
        linarith [ht₁.2, ht₂.1]
    simp [hm0]
  by_cases hlen3 : 3 ≤ L.length
  · have h012 : Ω.IsClockwise3 (L[0]'(by omega)) (L[1]'(by omega)) (L[2]'(by omega)) :=
      (Ω.mem_interval_of_lt hcw (by omega) (by omega) hlen3).2
    obtain ⟨t₀, t₁, t₂, ht01, ht12, ht20, hpt0, hpt1, hpt2⟩ :=
      hA.2 (L[0]'(by omega)) (L[1]'(by omega)) (L[2]'(by omega)) h012
    have hshift3 : ∀ v₁ v₂ : α, Ω.IsClockwise3 (L[0]'(by omega)) v₁ v₂ →
        ∃ u₁ u₂ : ℝ, t₀ < u₁ ∧ u₁ < u₂ ∧ u₂ < t₀ + 2 * Real.pi ∧
          pt u₁ = ν v₁ ∧ pt u₂ = ν v₂ := by
      intro v₁ v₂ hcw3
      obtain ⟨s₀, s₁, s₂, hs01, hs12, hs20, hs₀, hs₁, hs₂⟩ := hA.2 (L[0]'(by omega)) v₁ v₂ hcw3
      obtain ⟨m, hm⟩ := (hpt_eq_iff t₀ s₀).mp (hpt0.trans hs₀.symm)
      refine ⟨s₁ + m * (2 * Real.pi), s₂ + m * (2 * Real.pi), by linarith, by linarith, by linarith,
        ?_, ?_⟩
      · exact ((hpt_eq_iff _ s₁).mpr ⟨m, rfl⟩).trans hs₁
      · exact ((hpt_eq_iff _ s₂).mpr ⟨m, rfl⟩).trans hs₂
    have hex : ∀ (i : ℕ) (hi : i < L.length),
        ∃ u ∈ Ico t₀ (t₀ + 2 * Real.pi), pt u = ν (L[i]'hi) ∧ (0 < i → t₀ < u) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · exact ⟨t₀, ⟨le_rfl, by linarith⟩, hpt0, fun h => (Nat.lt_irrefl 0 h).elim⟩
      · by_cases hi1 : i = 1
        · subst hi1
          exact ⟨t₁, ⟨le_of_lt ht01, by linarith⟩, hpt1, fun _ => ht01⟩
        · have hcw_i : Ω.IsClockwise3 (L[0]'(by omega)) (L[1]'(by omega)) (L[i]'hi) :=
            (Ω.mem_interval_of_lt hcw (by omega) (by omega) hi).2
          obtain ⟨u₁, u₂, hu01, hu12, hu20, _, hu₂⟩ := hshift3 (L[1]'(by omega)) (L[i]'hi) hcw_i
          exact ⟨u₂, ⟨le_of_lt (hu01.trans hu12), hu20⟩, hu₂, fun _ => hu01.trans hu12⟩
    let t : ℕ → ℝ := fun i =>
      if hi : i < L.length then Classical.choose (hex i hi) else t₀ + 2 * Real.pi + i
    have ht_spec : ∀ (i : ℕ) (hi : i < L.length),
        t i ∈ Ico t₀ (t₀ + 2 * Real.pi) ∧ pt (t i) = ν (L[i]'hi) ∧ (0 < i → t₀ < t i) := by
      intro i hi
      have h_eq : t i = Classical.choose (hex i hi) := by
        dsimp only [t]; split_ifs; rfl
      rw [h_eq]
      exact Classical.choose_spec (hex i hi)
    have ht0_eq : t 0 = t₀ := by
      obtain ⟨ht0_mem, ht0_pt, _⟩ := ht_spec 0 (by omega)
      exact hpt_inj t₀ ht0_mem ⟨le_rfl, by linarith⟩ (ht0_pt.trans hpt0.symm)
    refine ⟨t, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j < L.length
      · have hi : i < L.length := hij.trans hj
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · rw [ht0_eq]
          exact (ht_spec j hj).2.2 hij
        · have hcw_ij : Ω.IsClockwise3 (L[0]'(by omega)) (L[i]'hi) (L[j]'hj) :=
            (Ω.mem_interval_of_lt hcw hi_pos hij hj).2
          obtain ⟨u₁, u₂, hu01, hu12, hu20, hu₁, hu₂⟩ := hshift3 (L[i]'hi) (L[j]'hj) hcw_ij
          have hti : t i = u₁ :=
            hpt_inj t₀ (ht_spec i hi).1 ⟨le_of_lt hu01, hu12.trans hu20⟩
              ((ht_spec i hi).2.1.trans hu₁.symm)
          have htj : t j = u₂ :=
            hpt_inj t₀ (ht_spec j hj).1 ⟨le_of_lt (hu01.trans hu12), hu20⟩
              ((ht_spec j hj).2.1.trans hu₂.symm)
          linarith
      · by_cases hi : i < L.length
        · have hti := (ht_spec i hi).1.2
          have htj : t j = t₀ + 2 * Real.pi + j := by dsimp only [t]; split_ifs; rfl
          have hj_nonneg : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith
        · have hti : t i = t₀ + 2 * Real.pi + i := by dsimp only [t]; split_ifs; rfl
          have htj : t j = t₀ + 2 * Real.pi + j := by dsimp only [t]; split_ifs; rfl
          have hij_cast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
          linarith
    · intro i hi
      rw [ht0_eq]
      exact (ht_spec i hi).1.2
    · intro i hi
      simpa [pt] using (ht_spec i hi).2.1
  · have hmem0 : L[0]'hlen ∈ Ω.bar := hcw.2.1 _ (List.getElem_mem hlen)
    obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (φ.symm ⟨ν (L[0]'hlen), hA.1 _ hmem0⟩)
    have hpt0 : (φ (Circle.exp θ₀)).val = ν (L[0]'hlen) := by
      rw [hθ₀, φ.apply_symm_apply]
    rcases ( by omega : L.length = 1 ∨ L.length = 2 ) with hlen1 | hlen2
    · refine ⟨fun i => θ₀ + i, ?_, ?_, ?_⟩
      · intro i j hij
        have hij_cast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
        linarith
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp [hpi]
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using hpt0
    · have h1_lt : 1 < L.length := by omega
      have hmem1 : L[1]'h1_lt ∈ Ω.bar := hcw.2.1 _ (List.getElem_mem h1_lt)
      obtain ⟨θ₁', hθ₁'⟩ := Circle.exp_surjective (φ.symm ⟨ν (L[1]'h1_lt), hA.1 _ hmem1⟩)
      obtain ⟨θ₁, hθ₁_mem, hθ₁_exp⟩ := Circle.periodic_exp.exists_mem_Ico hpi θ₁' θ₀
      have hpt1 : (φ (Circle.exp θ₁)).val = ν (L[1]'h1_lt) := by
        rw [← hθ₁_exp, hθ₁', φ.apply_symm_apply]
      have hne01 : L[0]'hlen ≠ L[1]'h1_lt := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hcw.1).mp heq
        omega
      have hθ0_lt_θ1 : θ₀ < θ₁ := by
        rcases eq_or_lt_of_le hθ₁_mem.1 with rfl | hlt
        · exfalso
          exact hne01 (hinj hmem0 hmem1 (hpt0.symm.trans hpt1))
        · exact hlt
      let t : ℕ → ℝ := fun i =>
        if i = 0 then θ₀ else if i = 1 then θ₁ else θ₀ + 2 * Real.pi + i
      refine ⟨t, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only [t]
        by_cases hj : j < 2
        · have hi0 : i = 0 := by omega
          have hj1 : j = 1 := by omega
          subst hi0; subst hj1
          simpa using hθ0_lt_θ1
        · by_cases hi : i < 2
          · have hj_nonneg : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · simp only [↓reduceIte, show j ≠ 0 by omega, show j ≠ 1 by omega]
              linarith
            · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show j ≠ 0 by omega, show j ≠
                  1 by omega]
              linarith [hθ₁_mem.2]
          · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show j ≠ 0 by omega,
              show j ≠ 1 by omega, ↓reduceIte]
            have hij_cast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
            linarith
      · intro i hi
        dsimp only [t]
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp [hpi]
        · simpa using hθ₁_mem.2
      · intro i hi
        dsimp only [t]
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simpa using hpt0
        · simpa using hpt1

omit [T2Space S] in
/-- Given `AgreesWithOArcHomeo ν₁ Ω C₁ φ₁` and `AgreesWithOArcHomeo ν₂ Ω C₂ φ₂` with
`InjOn ν₁ Ω.bar` and `InjOn ν₂ Ω.bar`, there is a homeomorphism `e_bd : C₁ ≃ₜ C₂` mapping
`ν₁ v` to `ν₂ v` for every `v ∈ Ω.bar`. -/
private theorem exists_bd_homeo_of_agreesWithOArcHomeo
    {S₁ : Type*} {S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂] {α : Type*}
    {ν₁ : α → S₁} {ν₂ : α → S₂} {Ω : CyclicPerm α} {C₁ : Set S₁} {C₂ : Set S₂}
    {φ₁ : Circle ≃ₜ C₁} {φ₂ : Circle ≃ₜ C₂}
    (hA₁ : AgreesWithOArcHomeo ν₁ Ω C₁ φ₁) (hA₂ : AgreesWithOArcHomeo ν₂ Ω C₂ φ₂)
    (hinj₁ : InjOn ν₁ Ω.bar) (hinj₂ : InjOn ν₂ Ω.bar) :
    ∃ e_bd : C₁ ≃ₜ C₂, ∀ v (hv : v ∈ Ω.bar), (e_bd ⟨ν₁ v, hA₁.1 v hv⟩).val = ν₂ v := by
  rcases Ω.bar.eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
  · refine ⟨φ₁.symm.trans φ₂, fun v hv => ?_⟩
    rw [hemp] at hv
    exact hv.elim
  · obtain ⟨L, hL_len, hL_set, _, hcw⟩ := Ω.exists_isClockwiseSeq_of_subset_bar Subset.rfl hw₀
    have hlen_pos : 1 ≤ L.length := by
      have hw₀L : w₀ ∈ L := by
        have : w₀ ∈ {v | v ∈ L} := hL_set.symm ▸ hw₀
        exact this
      exact List.length_pos_of_mem hw₀L
    obtain ⟨t₁, ht₁_mono, ht₁_bd, ht₁_pt⟩ := exists_angles_of_isClockwiseSeq hA₁ hinj₁ hcw hlen_pos
    obtain ⟨t₂, ht₂_mono, ht₂_bd, ht₂_pt⟩ := exists_angles_of_isClockwiseSeq hA₂ hinj₂ hcw hlen_pos
    obtain ⟨h_circ, hh_circ⟩ :=
      exists_circle_homeo_matching_angles L.length hlen_pos t₁ t₂ ht₁_mono ht₂_mono ht₁_bd ht₂_bd
    refine ⟨φ₁.symm.trans (h_circ.trans φ₂), fun v hv => ?_⟩
    have hvL : v ∈ L := by
      have : v ∈ {x | x ∈ L} := hL_set.symm ▸ hv
      exact this
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvL
    have hφ₁_eq : (⟨ν₁ (L[i]'hi), hA₁.1 _ hv⟩ : C₁) = φ₁ (Circle.exp (t₁ i)) :=
      Subtype.ext (ht₁_pt i hi).symm
    simp only [Homeomorph.trans_apply]
    rw [hφ₁_eq, φ₁.symm_apply_apply, hh_circ i hi, ht₂_pt i hi]

omit [T2Space S] in
/-- Applying `(8.1)` (`theorem_8_1_proof`) on `↥Δ` and transporting the resulting arrangement into
`Δ ⊆ S` so that it matches `α_pt` on `soc_star.Ω.bar`. -/
theorem exists_surface_arrangement_in_disc_of_8_1 {α : Type v} {β : Type w}
    (hS : IsClosedSurface S)
    {Δ : Set S} (hΔ : IsClosedDisc Δ)
    (soc_star : Society α β)
    (hno_crooked2 : ∀ P_set : Set (Graph α β), soc_star.IsCrookedTransaction P_set → P_set.ncard ≠
        2)
    (α_pt : α → S) (hinj_bar : InjOn α_pt soc_star.Ω.bar)
    (hNat_bar : IsNaturalOrderFrom α_pt soc_star.Ω (subBd Δ)) :
    ∃ (S_seg_0 : Set (Society α β))
      (α_disc_0 : Society α β → Set S) (α_pt_0 : α → S),
      IsThreeSegregation soc_star.G S_seg_0 ∧
      soc_star.Ω.bar ⊆ segregationVertices S_seg_0 ∧
      IsSurfaceArrangement S_seg_0 α_disc_0 α_pt_0 ∧
      (∀ B ∈ S_seg_0, α_disc_0 B ⊆ Δ) ∧
      (∀ v ∈ soc_star.Ω.bar, α_pt_0 v = α_pt v) ∧
      (∀ v ∈ segregationVertices S_seg_0, α_pt_0 v ∈ Δ) ∧
      (∀ v ∈ segregationVertices S_seg_0, v ∉ soc_star.Ω.bar → α_pt_0 v ∈ Δ \ subBd Δ) ∧
      (∀ B ∈ S_seg_0, α_disc_0 B ∩ subBd Δ ⊆ α_pt_0 '' (B.Ω.bar ∩ soc_star.Ω.bar)) := by
  classical
  have : T2Space S := hS.2.1
  have ⟨φ_Δ⟩ := hΔ
  have : CompactSpace ↥Δ := isCompact_iff_compactSpace.mp hΔ.isCompact
  have hUniv_D : IsClosedDisc (univ : Set ↥Δ) :=
    ⟨φ_Δ.trans (Homeomorph.Set.univ ↥Δ).symm⟩
  have hSurf_D : IsSurface ↥Δ :=
    ⟨inferInstance, inferInstance, fun y => isManifoldPoint_of_disc hUniv_D Filter.univ_mem⟩
  obtain ⟨S_seg_0, α_disc_D, α_pt_D, h3seg_0, hbar_0, harr_D, hpull_D⟩ :=
    (theorem_8_1_proof.{v, w, u} soc_star hSurf_D ⟨φ_Δ.symm⟩).mp hno_crooked2
  let disc₁ : Society α β → Set S := fun B => Subtype.val '' (α_disc_D B)
  let pt₁ : α → S := fun v => (α_pt_D v).val
  have hinj_pt₁ : InjOn pt₁ (segregationVertices S_seg_0) :=
    Subtype.val_injective.comp_injOn harr_D.injOn_pts
  have hbd_S : subBd Δ = discBd Δ := IsClosedDisc.subBd_eq_discBd hS hΔ
  have hbd_Δ_eq : subBd Δ = Subtype.val '' (bd ↥Δ) := hbd_S
  -- Push `hpull_D.2 : IsNaturalOrderFrom α_pt_D soc_star.Ω (bd ↥Δ)` along `Subtype.val` to `subBd
  -- Δ`.
  obtain ⟨_, φ_D, hA_D⟩ := hpull_D.2
  let g_bd : Circle → subBd Δ := fun z =>
    ⟨(φ_D z).val.val, hbd_Δ_eq.symm ▸ mem_image_of_mem Subtype.val (φ_D z).property⟩
  have hg_bd_cont : Continuous g_bd := by fun_prop
  have hg_bd_bij : Function.Bijective g_bd := by
    refine ⟨fun z₁ z₂ h => ?_, fun y => ?_⟩
    · have h0 : (g_bd z₁).val = (g_bd z₂).val := congrArg Subtype.val h
      exact φ_D.injective (Subtype.ext (Subtype.ext h0))
    · have hy2 : y.val ∈ Subtype.val '' (bd ↥Δ) := hbd_Δ_eq ▸ y.property
      obtain ⟨x, hx, hxy⟩ := hy2
      refine ⟨φ_D.symm ⟨x, hx⟩, Subtype.ext ?_⟩
      change ((φ_D (φ_D.symm ⟨x, hx⟩)).val).val = y.val
      rw [φ_D.apply_symm_apply]
      exact hxy
  let φ₁ : Circle ≃ₜ subBd Δ :=
    hg_bd_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g_bd hg_bd_bij)
  have hA₁ : AgreesWithOArcHomeo pt₁ soc_star.Ω (subBd Δ) φ₁ := by
    refine ⟨fun v hv => hbd_Δ_eq.symm ▸ mem_image_of_mem Subtype.val (hA_D.1 v hv),
      fun v₁ v₂ v₃ hcw3 => ?_⟩
    obtain ⟨t₁, t₂, t₃, ht12, ht23, ht31, h1, h2, h3⟩ := hA_D.2 v₁ v₂ v₃ hcw3
    exact ⟨t₁, t₂, t₃, ht12, ht23, ht31,
      congrArg Subtype.val h1, congrArg Subtype.val h2, congrArg Subtype.val h3⟩
  obtain ⟨_, φ₂, hA₂⟩ := hNat_bar
  obtain ⟨e_subBd, he_subBd⟩ :=
    exists_bd_homeo_of_agreesWithOArcHomeo hA₁ hA₂ (hinj_pt₁.mono hbar_0) hinj_bar
  let e_bd : discBd Δ ≃ₜ discBd Δ :=
    (Homeomorph.setCongr hbd_S.symm).trans (e_subBd.trans (Homeomorph.setCongr hbd_S))
  obtain ⟨f, f', hf_maps, hf'_maps, hf_cont, hf'_cont, hf_left, _, hf_bd⟩ :=
    exists_disc_extension_of_bd_homeo hΔ hΔ e_bd
  have hf_subBd : ∀ x (hx : x ∈ subBd Δ), f x = (e_subBd ⟨x, hx⟩).val := by
    intro x hx
    have hx' : x ∈ discBd Δ := hbd_S ▸ hx
    exact hf_bd ⟨x, hx'⟩
  have hf_mem_subBd_iff : ∀ x ∈ Δ, f x ∈ subBd Δ ↔ x ∈ subBd Δ := by
    intro x hx
    constructor
    · intro hfx
      have hfx' : f x ∈ discBd Δ := hbd_S ▸ hfx
      let x₀ : discBd Δ := e_bd.symm ⟨f x, hfx'⟩
      have hx₀_eq : f x₀.val = f x := by
        rw [hf_bd x₀, e_bd.apply_symm_apply]
      have hx_eq : x₀.val = x := hf_left.injOn (Surface.discBd_subset Δ x₀.property) hx hx₀_eq
      rw [← hx_eq, hbd_S]
      exact x₀.property
    · intro hx_bd
      rw [hf_subBd x hx_bd]
      exact (e_subBd ⟨x, hx_bd⟩).property
  -- Establish closed-disc and boundary properties of `(disc₁, pt₁)` in `Δ ⊆ S`.
  have hdisc₁_closed : ∀ B ∈ S_seg_0, IsClosedDisc (disc₁ B) ∧ disc₁ B ⊆ Δ := by
    intro B hB
    obtain ⟨⟨φ_B⟩, _⟩ := harr_D.isClosedDisc B hB
    let g_B : ClosedUnitDisc → disc₁ B := fun z =>
      ⟨(φ_B z).val.val, mem_image_of_mem Subtype.val (φ_B z).property⟩
    have hg_B_cont : Continuous g_B := by fun_prop
    have hg_B_bij : Function.Bijective g_B := by
      refine ⟨fun z₁ z₂ h => ?_, fun y => ?_⟩
      · have h0 : (g_B z₁).val = (g_B z₂).val := congrArg Subtype.val h
        exact φ_B.injective (Subtype.ext (Subtype.ext h0))
      · obtain ⟨x, hx, hxy⟩ := y.property
        refine ⟨φ_B.symm ⟨x, hx⟩, Subtype.ext ?_⟩
        change ((φ_B (φ_B.symm ⟨x, hx⟩)).val).val = y.val
        rw [φ_B.apply_symm_apply]
        exact hxy
    exact ⟨⟨hg_B_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g_B hg_B_bij)⟩,
      by rintro _ ⟨x, _, rfl⟩; exact x.property⟩
  have hdisc₁_subBd_eq : ∀ B ∈ S_seg_0,
      subBd (disc₁ B) = Subtype.val '' subBd (α_disc_D B) := by
    intro B hB
    obtain ⟨⟨φ_bdB⟩, _⟩ := harr_D.natural_order B hB
    let F_B : Set S := Subtype.val '' subBd (α_disc_D B)
    let g_F : Circle → F_B := fun z =>
      ⟨(φ_bdB z).val.val, mem_image_of_mem Subtype.val (φ_bdB z).property⟩
    have hg_F_cont : Continuous g_F := by fun_prop
    have hg_F_bij : Function.Bijective g_F := by
      refine ⟨fun z₁ z₂ h => ?_, fun y => ?_⟩
      · have h0 : (g_F z₁).val = (g_F z₂).val := congrArg Subtype.val h
        exact φ_bdB.injective (Subtype.ext (Subtype.ext h0))
      · obtain ⟨x, hx, hxy⟩ := y.property
        refine ⟨φ_bdB.symm ⟨x, hx⟩, Subtype.ext ?_⟩
        change ((φ_bdB (φ_bdB.symm ⟨x, hx⟩)).val).val = y.val
        rw [φ_bdB.apply_symm_apply]
        exact hxy
    have hF_OArc : IsOArc F_B :=
      ⟨hg_F_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g_F hg_F_bij)⟩
    have hF_sub : F_B ⊆ subBd (disc₁ B) := by
      rintro _ ⟨x, hx_bd, rfl⟩
      rw [← subBd_eq_frontier'] at hx_bd
      rw [← subBd_eq_frontier']
      have hx_disc : x ∈ α_disc_D B :=
        (harr_D.isClosedDisc B hB).1.isCompact.isClosed.closure_eq ▸ hx_bd.1
      refine ⟨subset_closure (mem_image_of_mem Subtype.val hx_disc), fun hx_int => ?_⟩
      have hU_open : IsOpen ((Subtype.val : ↥Δ → S) ⁻¹' interior (disc₁ B)) :=
        isOpen_interior.preimage continuous_subtypeVal
      have hU_sub : (Subtype.val : ↥Δ → S) ⁻¹' interior (disc₁ B) ⊆ α_disc_D B := by
        intro y hy
        obtain ⟨z, hz, hzy⟩ := interior_subset hy
        exact Subtype.val_injective hzy ▸ hz
      exact hx_bd.2 (interior_maximal hU_sub hU_open hx_int)
    exact (eq_subBd_of_isOArc_subset hS (hdisc₁_closed B hB).1 hF_OArc hF_sub).symm
  have hdisc₁_bd : ∀ B ∈ S_seg_0, ∃ φ : Circle ≃ₜ subBd (disc₁ B),
      AgreesWithOArcHomeo pt₁ B.Ω (subBd (disc₁ B)) φ := by
    intro B hB
    obtain ⟨_, φ_bdB, hA_bdB⟩ := harr_D.natural_order B hB
    have hbd_eq := hdisc₁_subBd_eq B hB
    let g_F : Circle → subBd (disc₁ B) := fun z =>
      ⟨(φ_bdB z).val.val, hbd_eq.symm ▸ mem_image_of_mem Subtype.val (φ_bdB z).property⟩
    have hg_F_cont : Continuous g_F := by fun_prop
    have hg_F_bij : Function.Bijective g_F := by
      refine ⟨fun z₁ z₂ h => ?_, fun y => ?_⟩
      · have h0 : (g_F z₁).val = (g_F z₂).val := congrArg Subtype.val h
        exact φ_bdB.injective (Subtype.ext (Subtype.ext h0))
      · have hy2 : y.val ∈ Subtype.val '' subBd (α_disc_D B) := hbd_eq ▸ y.property
        obtain ⟨x, hx, hxy⟩ := hy2
        refine ⟨φ_bdB.symm ⟨x, hx⟩, Subtype.ext ?_⟩
        change ((φ_bdB (φ_bdB.symm ⟨x, hx⟩)).val).val = y.val
        rw [φ_bdB.apply_symm_apply]
        exact hxy
    let φ_B_1 : Circle ≃ₜ subBd (disc₁ B) :=
      hg_F_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g_F hg_F_bij)
    refine ⟨φ_B_1, fun v hv => hbd_eq.symm ▸ mem_image_of_mem Subtype.val (hA_bdB.1 v hv),
      fun v₁ v₂ v₃ hcw3 => ?_⟩
    obtain ⟨t₁, t₂, t₃, ht12, ht23, ht31, h1, h2, h3⟩ := hA_bdB.2 v₁ v₂ v₃ hcw3
    exact ⟨t₁, t₂, t₃, ht12, ht23, ht31,
      congrArg Subtype.val h1, congrArg Subtype.val h2, congrArg Subtype.val h3⟩
  have hdisc₁_inter_bd : ∀ B ∈ S_seg_0,
      disc₁ B ∩ subBd Δ ⊆ pt₁ '' (B.Ω.bar ∩ soc_star.Ω.bar) := by
    rintro B hB _ ⟨⟨x, hxB, rfl⟩, hx_bdΔ⟩
    have hx_bdD : x.val ∈ Subtype.val '' (bd ↥Δ) := hbd_Δ_eq ▸ hx_bdΔ
    obtain ⟨y, hy_bdD, hyx⟩ := hx_bdD
    have hy_eq : y = x := Subtype.val_injective hyx
    subst hy_eq
    obtain ⟨w, hwB, hwx⟩ := harr_D.inter_bd B hB ⟨hxB, hy_bdD⟩
    have hw_star : w ∈ soc_star.Ω.bar := by
      rw [hpull_D.1]
      exact ⟨mem_biUnion hB hwB, hwx ▸ hy_bdD⟩
    exact ⟨w, ⟨hwB, hw_star⟩, congrArg Subtype.val hwx⟩
  have hdisc₁_inter : ∀ B₁ ∈ S_seg_0, ∀ B₂ ∈ S_seg_0, B₁ ≠ B₂ →
      disc₁ B₁ ∩ disc₁ B₂ ⊆ pt₁ '' (B₁.Ω.bar ∩ B₂.Ω.bar) := by
    rintro B₁ hB₁ B₂ hB₂ hne _ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx_eq⟩⟩
    have hx12 : x₁ = x₂ := Subtype.val_injective hx_eq.symm
    subst hx12
    obtain ⟨v, hv, hxv⟩ := harr_D.inter_discs B₁ hB₁ B₂ hB₂ hne ⟨hx₁, hx₂⟩
    exact ⟨v, hv, congrArg Subtype.val hxv⟩
  have hpt₁_mem : ∀ v ∈ segregationVertices S_seg_0, pt₁ v ∈ Δ := fun v _ => (α_pt_D v).property
  -- Push `(disc₁, pt₁)` along `f : Δ → Δ`.
  let α_disc_0 : Society α β → Set S := fun B => f '' disc₁ B
  let α_pt_0 : α → S := fun v => f (pt₁ v)
  have hB_img : ∀ B ∈ S_seg_0,
      IsClosedDisc (α_disc_0 B) ∧ subBd (α_disc_0 B) = f '' subBd (disc₁ B) := by
    intro B hB
    obtain ⟨hB_disc, hB_sub⟩ := hdisc₁_closed B hB
    have hf'_B : ContinuousOn f' (f '' disc₁ B) :=
      hf'_cont.mono (image_subset_iff.mpr fun x hx => hf_maps (hB_sub hx))
    obtain ⟨himg_disc, himg_bd⟩ :=
      hB_disc.image (hf_cont.mono hB_sub) hf'_B (hf_left.mono hB_sub)
    refine ⟨himg_disc, ?_⟩
    rw [IsClosedDisc.subBd_eq_discBd hS himg_disc, himg_bd,
      IsClosedDisc.subBd_eq_discBd hS hB_disc]
  refine ⟨S_seg_0, α_disc_0, α_pt_0, h3seg_0, hbar_0, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- `isClosedDisc`
    intro B hB
    obtain ⟨hdisc_B, hbd_B⟩ := hB_img B hB
    refine ⟨hdisc_B, fun x hx => ?_⟩
    obtain ⟨φ_B, hA_B⟩ := hdisc₁_bd B hB
    rw [hbd_B]
    exact mem_image_of_mem f (hA_B.1 x hx)
  · -- `inter_discs`
    rintro B₁ hB₁ B₂ hB₂ hne _ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx_eq⟩⟩
    have hx12 : x₁ = x₂ :=
      hf_left.injOn ((hdisc₁_closed B₁ hB₁).2 hx₁) ((hdisc₁_closed B₂ hB₂).2 hx₂) hx_eq.symm
    subst hx12
    obtain ⟨v, hv, hxv⟩ := hdisc₁_inter B₁ hB₁ B₂ hB₂ hne ⟨hx₁, hx₂⟩
    exact ⟨v, hv, congrArg f hxv⟩
  · -- `inter_bd`
    rintro B _ x ⟨_, hxbd⟩
    exact (hxbd (hS.2.2 x)).elim
  · -- `injOn_pts`
    intro u hu v hv huv
    exact hinj_pt₁ hu hv (hf_left.injOn (hpt₁_mem u hu) (hpt₁_mem v hv) huv)
  · -- `natural_order`
    intro B hB
    obtain ⟨hdisc_B, hbd_B⟩ := hB_img B hB
    obtain ⟨φ_B, hA_B⟩ := hdisc₁_bd B hB
    have hsub_B : subBd (disc₁ B) ⊆ Δ := by
      rw [IsClosedDisc.subBd_eq_discBd hS (hdisc₁_closed B hB).1]
      exact (Surface.discBd_subset (disc₁ B)).trans (hdisc₁_closed B hB).2
    have hf'_bdB : ContinuousOn f' (f '' subBd (disc₁ B)) :=
      hf'_cont.mono (image_subset_iff.mpr fun x hx => hf_maps (hsub_B hx))
    obtain ⟨e_B, he_B⟩ := exists_homeomorph_image (hf_cont.mono hsub_B) hf'_bdB
        (hf_left.mono hsub_B)
    let φ_B_S : Circle ≃ₜ subBd (α_disc_0 B) :=
      φ_B.trans (e_B.trans (Homeomorph.setCongr hbd_B.symm))
    refine ⟨⟨φ_B_S⟩, φ_B_S, ?_, ?_⟩
    · intro v hv
      rw [hbd_B]
      exact mem_image_of_mem f (hA_B.1 v hv)
    · intro v₁ v₂ v₃ hcw3
      obtain ⟨t₁, t₂, t₃, ht12, ht23, ht31, h1, h2, h3⟩ := hA_B.2 v₁ v₂ v₃ hcw3
      refine ⟨t₁, t₂, t₃, ht12, ht23, ht31, ?_, ?_, ?_⟩
      · exact (he_B (φ_B (Circle.exp t₁))).trans (congrArg f h1)
      · exact (he_B (φ_B (Circle.exp t₂))).trans (congrArg f h2)
      · exact (he_B (φ_B (Circle.exp t₃))).trans (congrArg f h3)
  · -- `∀ B ∈ S_seg_0, α_disc_0 B ⊆ Δ`
    intro B hB
    exact image_subset_iff.mpr fun x hx => hf_maps ((hdisc₁_closed B hB).2 hx)
  · -- `∀ v ∈ soc_star.Ω.bar, α_pt_0 v = α_pt v`
    intro v hv
    dsimp only [α_pt_0]
    rw [hf_subBd (pt₁ v) (hA₁.1 v hv), he_subBd v hv]
  · -- `∀ v ∈ segregationVertices S_seg_0, α_pt_0 v ∈ Δ`
    intro v hv
    exact hf_maps (hpt₁_mem v hv)
  · -- `∀ v ∈ segregationVertices S_seg_0, v ∉ soc_star.Ω.bar → α_pt_0 v ∈ Δ \ subBd Δ`
    intro v hv hv_not
    refine ⟨hf_maps (hpt₁_mem v hv), fun hbd => ?_⟩
    have hx_bd : pt₁ v ∈ subBd Δ := (hf_mem_subBd_iff (pt₁ v) (hpt₁_mem v hv)).mp hbd
    rcases mem_iUnion₂.mp hv with ⟨B, hB, hvB⟩
    obtain ⟨φ_B, hA_B⟩ := hdisc₁_bd B hB
    have hsub : subBd (disc₁ B) ⊆ disc₁ B := by
      rw [IsClosedDisc.subBd_eq_discBd hS (hdisc₁_closed B hB).1]
      exact Surface.discBd_subset (disc₁ B)
    have hmem_inter : pt₁ v ∈ disc₁ B ∩ subBd Δ := ⟨hsub (hA_B.1 v hvB), hx_bd⟩
    obtain ⟨w, ⟨hwB, hwS⟩, hw_eq⟩ := hdisc₁_inter_bd B hB hmem_inter
    have hw_seg : w ∈ segregationVertices S_seg_0 := mem_biUnion hB hwB
    have hvw : w = v := hinj_pt₁ hw_seg hv hw_eq
    exact hv_not (hvw ▸ hwS)
  · -- `∀ B ∈ S_seg_0, α_disc_0 B ∩ subBd Δ ⊆ α_pt_0 '' (B.Ω.bar ∩ soc_star.Ω.bar)`
    rintro B hB _ ⟨⟨x, hxB, rfl⟩, hy_bd⟩
    have hx_Δ : x ∈ Δ := (hdisc₁_closed B hB).2 hxB
    have hx_bd : x ∈ subBd Δ := (hf_mem_subBd_iff x hx_Δ).mp hy_bd
    obtain ⟨v, hv, hxv⟩ := hdisc₁_inter_bd B hB ⟨hxB, hx_bd⟩
    exact ⟨v, hv, congrArg f hxv⟩

/-- The glued arrangement `(α'_disc, α'_pt)` on `S_seg' = S_seg₂ ∪ S_seg*` in the proof of
`(10.1)` (page 50):
"For $v \in V(\mathscr{S}')$, define $\alpha'(v) = \alpha(v)$ if $v \in V(\mathscr{S}_2)$,
and $\alpha'(v) = \alpha^*(v)$ otherwise. For $(A, \Omega) \in \mathscr{S}'$, define
$\alpha'(A, \Omega) = \alpha(A, \Omega)$ if $(A, \Omega) \in \mathscr{S}_2$, and $\alpha'(A,
\Omega) = \alpha^*(A, \Omega)$ otherwise." -/
noncomputable def gluedArrangementDisc {S : Type u} {α : Type v} {β : Type w}
    (S_seg₂ : Set (Society α β))
    (α_disc α_disc_star : Society α β → Set S) : Society α β → Set S :=
  open Classical in
  fun S₀ => if S₀ ∈ S_seg₂ then α_disc S₀ else α_disc_star S₀

/-- The glued point map `α'_pt` on `V(S_seg')` in the proof of `(10.1)` (page 50). -/
noncomputable def gluedArrangementPt {S : Type u} {α : Type v} {β : Type w}
    (S_seg₂ : Set (Society α β))
    (α_pt α_pt_star : α → S) : α → S :=
  open Classical in
  fun v => if v ∈ segregationVertices S_seg₂ then α_pt v else α_pt_star v

/-- If `subBd Δ` is `α`-normal for a surface arrangement `(S_seg, α_disc, α_pt)` on a closed
surface `S`, and `A ∈ S_seg` satisfies `¬ α_disc A ⊆ Δ`, then `α_disc A ∩ Δ ⊆ subBd Δ` and
`α_disc A ∩ Δ ⊆ α_pt '' A.Ω.bar`. -/
theorem inter_disc_subset_subBd_of_not_subset {α : Type v} {β : Type w}
    (hS : IsClosedSurface S)
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    {Δ : Set S} (hΔ : IsClosedDisc Δ)
    (hNorm : IsArrangementNormal S_seg α_disc α_pt (subBd Δ))
    {A : Society α β} (hA : A ∈ S_seg) (hnot_sub : ¬ α_disc A ⊆ Δ) :
    α_disc A ∩ Δ ⊆ subBd Δ ∧ α_disc A ∩ Δ ⊆ α_pt '' A.Ω.bar := by
  let D := α_disc A
  obtain ⟨hD, hD_bd⟩ := hArr.isClosedDisc A hA
  have hfr_D : frontier D = subBd D := (GM11.subBd_eq_frontier D).symm
  have hfr_Δ : frontier Δ = subBd Δ := (GM11.subBd_eq_frontier Δ).symm
  have hdis_fr : Disjoint (D \ frontier D) (frontier Δ) := by
    rw [hfr_D, hfr_Δ, Set.disjoint_left]
    rintro x ⟨hxD, hx_not_bd⟩ hx_bdΔ
    obtain ⟨v, hv, rfl⟩ := hNorm A hA ⟨hx_bdΔ, hxD⟩
    exact hx_not_bd (hD_bd v hv)
  have hdis_Δ : Disjoint (D \ frontier D) Δ := by
    refine (subset_or_disjoint_of_frontier hΔ.isClosed
      (IsClosedDisc.isPreconnected_diff_frontier hS hD) hdis_fr).resolve_left ?_
    intro hsub
    exact hnot_sub ((IsClosedDisc.subset_closure_diff_frontier hS hD).trans
      (hΔ.isClosed.closure_subset_iff.mpr hsub))
  have hD_compl : D ⊆ closure Δᶜ :=
    (IsClosedDisc.subset_closure_diff_frontier hS hD).trans
      (closure_mono (Set.disjoint_left.mp hdis_Δ))
  have hsub_bd : D ∩ Δ ⊆ subBd Δ := by
    rintro x ⟨hxD, hxΔ⟩
    rw [← hfr_Δ, frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hxΔ, hD_compl hxD⟩
  refine ⟨hsub_bd, fun x hx => hNorm A hA ⟨hsub_bd hx, hx.1⟩⟩

/-- If `(A, Ω) ∈ S_seg` and `¬ α_disc A ⊆ Δ`, then `E(soc_star.G ∩ A) = ∅` and
`V(soc_star.G ∩ A) ⊆ soc_star.Ω.bar` (Graph Minors XIV, Section 10, page 50). -/
theorem claim_1_of_10_1 {α : Type v} {β : Type w}
    (hS : IsClosedSurface S)
    {G₀ G' J : Graph α β} {H : Drawing S} {η₀ : SpanEmbedding H G₀} {η' : SpanEmbedding H G'}
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    {Δ : Set S} {soc_star : Society α β}
    (hJ : IsBridge G₀ η₀.imageGraph J)
    (hG'_le : G' ≤ G₀)
    (hDisj_E : Disjoint E(G') E(J))
    (hInter_V : V(G') ∩ V(J) ⊆ V(η₀.imageGraph))
    (hη'_v : ∀ v ∈ H.V, η'.vMap v = η₀.vMap v)
    (hSeg : IsThreeSegregation G' S_seg)
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    (hComp : IsCompatibleWith G' H η' S_seg α_disc α_pt)
    (hΔ : IsClosedDisc Δ)
    (hNorm : IsArrangementNormal S_seg α_disc α_pt (subBd Δ))
    (hVJ_Δ : ∀ v ∈ H.V, η₀.vMap v ∈ V(J) → v ∈ Δ \ subBd Δ)
    (hsoc_star_G : soc_star.G = subgraphUnion G₀ J (arrangementPullbackGraph G' S_seg α_disc α_pt
        Δ))
    (hsoc_star_Ω : IsPullbackPerm S_seg α_pt (subBd Δ) soc_star.Ω)
    {A : Society α β} (hA : A ∈ S_seg) (hA_not : ¬ α_disc A ⊆ Δ) :
    Disjoint E(soc_star.G) E(A.G) ∧
    V(soc_star.G) ∩ V(A.G) ⊆ soc_star.Ω.bar := by
  let P_Δ := arrangementPullbackGraph G' S_seg α_disc α_pt Δ
  have hA_le : A.G ≤ G' := hSeg.1.le A hA
  have hP_le : P_Δ ≤ G' := restrict_le.trans (G'.induce_le inter_subset_right)
  have hseg_in_bar : ∀ {v' : α}, v' ∈ V(A.G) → v' ∈ segregationVertices S_seg → v' ∈ A.Ω.bar := by
    intro v' hv'A hv'seg
    obtain ⟨A', hA', hv'A'_bar⟩ := mem_iUnion₂.mp hv'seg
    by_cases hAA' : A = A'
    · subst hAA'; exact hv'A'_bar
    · exact (hSeg.1.vertex_inter_subset A hA A' hA' hAA' ⟨hv'A, A'.bar_subset hv'A'_bar⟩).1
  obtain ⟨hinter_subBd, _⟩ :=
    inter_disc_subset_subBd_of_not_subset hS hArr hΔ hNorm hA hA_not
  refine ⟨?_, ?_⟩
  · rw [hsoc_star_G, edgeSet_subgraphUnion hJ.2.1 (hP_le.trans hG'_le)]
    refine Set.disjoint_left.mpr ?_
    rintro e (heJ | heP) heA
    · exact Set.disjoint_left.mp hDisj_E (hA_le.edgeSet_mono heA) heJ
    · change e ∈ E(arrangementPullbackGraph G' S_seg α_disc α_pt Δ) at heP
      rw [arrangementPullbackGraph, edgeSet_restrict] at heP
      obtain ⟨A', ⟨hA'_S, hA'_sub⟩, heA'⟩ := mem_iUnion₂.mp heP.2
      have hAA'_ne : A ≠ A' := fun hEq => hA_not (hEq ▸ hA'_sub)
      exact Set.disjoint_left.mp (hSeg.1.edge_disjoint A hA A' hA'_S hAA'_ne) heA heA'
  · rintro x ⟨hx_star, hxA⟩
    rw [hsoc_star_G, vertexSet_subgraphUnion] at hx_star
    rcases hx_star with hxJ | hxP
    · exfalso
      have hxG' : x ∈ V(G') := hA_le.vertexSet_mono hxA
      obtain ⟨u, huH, rfl⟩ := η₀.bijOn_v.surjOn (hInter_V ⟨hxG', hxJ⟩)
      have hu_int : u ∈ Δ \ subBd Δ := hVJ_Δ u huH hxJ
      have hu_A : u ∈ α_disc A := by
        rw [hComp.inter_V_iff A hA u huH, hη'_v u huH]
        exact hxA
      exact hu_int.2 (hinter_subBd ⟨hu_A, hu_int.1⟩)
    · change x ∈ V(arrangementPullbackGraph G' S_seg α_disc α_pt Δ) at hxP
      rw [arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce] at hxP
      have hx_seg_and_Δ : x ∈ segregationVertices S_seg ∧ α_pt x ∈ Δ := by
        rcases hxP.1 with hx_union | hx_seg_Δ
        · obtain ⟨A', ⟨hA'_S, hA'_sub⟩, hxA'⟩ := mem_iUnion₂.mp hx_union
          have hAA'_ne : A ≠ A' := fun hEq => hA_not (hEq ▸ hA'_sub)
          have hx_bars := hSeg.1.vertex_inter_subset A hA A' hA'_S hAA'_ne ⟨hxA, hxA'⟩
          have hx_bdA' : α_pt x ∈ subBd (α_disc A') := (hArr.isClosedDisc A' hA'_S).2 x hx_bars.2
          have hx_discA' : α_pt x ∈ α_disc A' :=
            (hArr.isClosedDisc A' hA'_S).1.isClosed.closure_subset_iff.mpr Subset.rfl hx_bdA'.1
          exact ⟨mem_biUnion hA hx_bars.1, hA'_sub hx_discA'⟩
        · exact hx_seg_Δ
      have hx_bar : x ∈ A.Ω.bar := hseg_in_bar hxA hx_seg_and_Δ.1
      have hx_bdA : α_pt x ∈ subBd (α_disc A) := (hArr.isClosedDisc A hA).2 x hx_bar
      have hx_discA : α_pt x ∈ α_disc A :=
        (hArr.isClosedDisc A hA).1.isClosed.closure_subset_iff.mpr Subset.rfl hx_bdA.1
      have hx_bdΔ : α_pt x ∈ subBd Δ := hinter_subBd ⟨hx_discA, hx_seg_and_Δ.2⟩
      rw [hsoc_star_Ω.1]
      exact ⟨hx_seg_and_Δ.1, hx_bdΔ⟩

end PaperLib.GraphMinor.GM14
end
