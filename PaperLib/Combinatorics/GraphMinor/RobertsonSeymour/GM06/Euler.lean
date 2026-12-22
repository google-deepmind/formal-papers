/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.EulerPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.EdgeChart
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.S3Main

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.Euler`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.EulerPart1`.
-/

public section
namespace PaperLib.GraphMinor.GM06
open Set Function Topology Metric unitInterval Complex PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM11
universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S]

/-- Upper bound on `Γ.V.ncard + Γ.R.ncard` when every vertex of `Γ` can reach `Γ.V ∩ bd S`. -/
theorem euler_upper_bound_of_reach_bd (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (hΓ : Γ.IsProper)
    (hreach : ∀ v ∈ Γ.V, ∃ b ∈ Γ.V ∩ bd S, Nonempty (GraphWalk Γ.toGraph v b)) :
    Γ.V.ncard + Γ.R.ncard ≤ Γ.E.ncard + (Γ.V ∩ bd S).ncard + 1 := by
  classical
  induction hn : Γ.E.ncard using Nat.strong_induction_on generalizing Γ with
  | _ n ih =>
    rcases Γ.E.eq_empty_or_nonempty with hE_emp | hE_ne
    · have hE0 : Γ.E.ncard = 0 := by rw [hE_emp, ncard_empty]
      have hR1 : Γ.R.ncard = 1 := R_ncard_eq_one_of_E_empty hS hΓ hE_emp
      have hV_sub : Γ.V ⊆ Γ.V ∩ bd S := by
        intro v hv
        obtain ⟨b, hb, ⟨W⟩⟩ := hreach v hv
        cases W with
        | nil _ => exact hb
        | cons hl _ =>
          have he : _ ∈ Γ.E := hl.1
          rw [hE_emp] at he
          exact he.elim
      have hV_le : Γ.V.ncard ≤ (Γ.V ∩ bd S).ncard :=
        ncard_le_ncard hV_sub (Γ.finite_V.subset inter_subset_left)
      omega
    · by_cases hred : ∃ e ∈ Γ.E, ∃ u v, Γ.toGraph.IsLink e u v ∧
        (Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v) ∨
         ((∃ b₁ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u b₁)) ∧
          (∃ b₂ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph v b₂))))
      · obtain ⟨e, he, u, v, hlink, hred_e⟩ := hred
        let Γ' := Γ.deleteEdge e
        have hsub : Γ'.IsSubdrawing Γ := deleteEdge_isSubdrawing Γ e
        have hΓ' : Γ'.IsProper := deleteEdge_isProper hΓ e
        have hV' : Γ'.V = Γ.V := deleteEdge_V Γ e
        have hE' : Γ'.E = Γ.E \ {e} := deleteEdge_E Γ e
        have hE_card : Γ'.E.ncard + 1 = Γ.E.ncard := by
          rw [hE']
          exact ncard_sdiff_singleton_add_one he Γ.finite_edges
        have hreach' : ∀ x ∈ Γ'.V, ∃ b ∈ Γ'.V ∩ bd S, Nonempty (GraphWalk Γ'.toGraph x b) := by
          rw [hV']
          rcases hred_e with huv | ⟨hu_bd, hv_bd⟩
          · intro x hx
            obtain ⟨b, hb, ⟨W⟩⟩ := hreach x hx
            exact ⟨b, hb, deleteEdge_walk_of_ends_reachable hlink huv W⟩
          · have hwalk_bd : ∀ {a c : S}, GraphWalk Γ.toGraph a c →
                (∃ b ∈ Γ.V ∩ bd S, Nonempty (GraphWalk Γ'.toGraph c b)) →
                ∃ b ∈ Γ.V ∩ bd S, Nonempty (GraphWalk Γ'.toGraph a b) := by
              intro a c W₀ hc
              induction W₀ with
              | nil _ => exact hc
              | @cons a z c f hl rest ih_w =>
                have hz := ih_w hc
                by_cases hfe : f = e
                · subst f
                  have hpair : ({a, z} : Set S) = {u, v} := hl.2.2.2.symm.trans hlink.2.2.2
                  have ha_uv : a = u ∨ a = v := by
                    have : a ∈ ({u, v} : Set S) := hpair ▸ mem_insert a {z}
                    simpa using this
                  rcases ha_uv with rfl | rfl
                  · exact hu_bd
                  · exact hv_bd
                · obtain ⟨b, hb, ⟨W_zb⟩⟩ := hz
                  have hf' : f ∈ Γ'.E := by rw [hE']; exact ⟨hl.1, hfe⟩
                  have hl' : Γ'.toGraph.IsLink f a z := (hsub.isLink_iff hf').mpr hl
                  exact ⟨b, hb, ⟨.cons hl' W_zb⟩⟩
            intro x hx
            obtain ⟨b, hb, ⟨W⟩⟩ := hreach x hx
            have hb_V' : b ∈ Γ'.toGraph.vertexSet := by change b ∈ Γ'.V; rw [hV']; exact hb.1
            exact hwalk_bd W ⟨b, hb, ⟨.nil hb_V'⟩⟩
        have hR_le : Γ.R.ncard ≤ Γ'.R.ncard + 1 := deleteEdge_R_ncard_le hS hΓ he
        have hlt : Γ'.E.ncard < n := by omega
        have ih' := ih Γ'.E.ncard hlt (Γ := Γ') hΓ' hreach' rfl
        rw [hV'] at ih'
        omega
      · have hno : ∀ e ∈ Γ.E, ∀ u v, Γ.toGraph.IsLink e u v →
            ¬ Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v) ∧
            ¬ ((∃ b₁ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u b₁)) ∧
               (∃ b₂ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph v b₂))) := by
          intro e he u v hl
          exact ⟨fun h1 => hred ⟨e, he, u, v, hl, Or.inl h1⟩,
            fun h2 => hred ⟨e, he, u, v, hl, Or.inr h2⟩⟩
        obtain ⟨e, he, w, u, hw_ne, ⟨hw_V, hw_bd⟩, hlink, hleaf⟩ :=
          exists_internal_leaf_of_no_redundant_edge hE_ne hno
        let Γ' := Γ.span (Γ.V \ {w}) (Γ.E \ {e})
        obtain ⟨hV', hE', _, hΓ', _, _, _, _⟩ :=
          deleteLeaf_props hΓ he hlink hw_ne hw_bd hleaf
        have hV_card : Γ'.V.ncard + 1 = Γ.V.ncard := by
          rw [hV']
          exact ncard_sdiff_singleton_add_one hw_V Γ.finite_V
        have hE_card : Γ'.E.ncard + 1 = Γ.E.ncard := by
          rw [hE']
          exact ncard_sdiff_singleton_add_one he Γ.finite_edges
        have hVbd_eq : Γ'.V ∩ bd S = Γ.V ∩ bd S := by
          rw [hV']
          ext x
          simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hxw => hw_bd (hxw ▸ h.2)⟩, h.2⟩⟩
        have hreach' : ∀ x ∈ Γ'.V, ∃ b ∈ Γ'.V ∩ bd S, Nonempty (GraphWalk Γ'.toGraph x b) := by
          intro x hx
          rw [hV'] at hx
          obtain ⟨b, hb, ⟨W⟩⟩ := hreach x hx.1
          have hb' : b ∈ Γ'.V ∩ bd S := by rwa [hVbd_eq]
          have hb_diff : b ∈ Γ.V \ {w} := by rw [← hV']; exact hb'.1
          exact ⟨b, hb', deleteLeaf_walk hΓ he hlink hw_ne hw_bd hleaf hx hb_diff W⟩
        have hR_eq : Γ.R.ncard = Γ'.R.ncard :=
          deleteLeaf_R_ncard_eq hS hΓ he hlink hw_ne hw_bd hleaf
        have hlt : Γ'.E.ncard < n := by omega
        have ih' := ih Γ'.E.ncard hlt (Γ := Γ') hΓ' hreach' rfl
        rw [hVbd_eq] at ih'
        omega

/-! ## 5. Dual Region Separation of Primal Vertices -/

omit [T2Space S] in
/-- On any `O`-arc `C`, if `U` is a dual point set for `(C, V)` with `V ⊆ C` finite, then
`U.ncard = V.ncard`. -/
theorem ncard_eq_of_isDualPointSet {C V U : Set S} (hC : IsOArc C) (hV_sub : V ⊆ C)
    (hV_fin : V.Finite) (hU : IsDualPointSet C V U) : U.ncard = V.ncard := by
  classical
  have hle_univ : ∀ {V₀ U₀ : Set Circle}, V₀.Finite →
      IsDualPointSet (univ : Set Circle) V₀ U₀ → V₀.ncard ≤ U₀.ncard := by
    intro V₀ U₀ hV₀ hU₀
    have hU₀_fin : U₀.Finite := finite_of_isDualPointSet_univ hV₀ hU₀
    rcases V₀.eq_empty_or_nonempty with rfl | hne
    · rw [ncard_empty]
      exact Nat.zero_le _
    · have hex : ∀ v : Circle, ∃ u : Circle, v ∈ V₀ → U₀ ∩ nextSegment V₀ v = {u} := by
        intro v
        by_cases hv : v ∈ V₀
        · obtain ⟨u, hu⟩ := exists_unique_mem_nextSegment_of_isDualPointSet hV₀ hU₀ hv
          exact ⟨u, fun _ => hu⟩
        · exact ⟨v, fun h => (hv h).elim⟩
      choose f hf using hex
      have hf_maps : MapsTo f V₀ U₀ := by
        intro v hv
        have : f v ∈ U₀ ∩ nextSegment V₀ v := by rw [hf v hv]; exact mem_singleton _
        exact this.1
      have hf_inj : InjOn f V₀ := by
        intro v₁ hv₁ v₂ hv₂ heq
        have h1 : f v₁ ∈ U₀ ∩ nextSegment V₀ v₁ := by rw [hf v₁ hv₁]; exact mem_singleton _
        have h2 : f v₁ ∈ U₀ ∩ nextSegment V₀ v₂ := by rw [heq, hf v₂ hv₂]; exact mem_singleton _
        have hu_compl : f v₁ ∈ V₀ᶜ := ((hU₀.2 hne).1 h1.1).2
        obtain ⟨v, _, huniq⟩ := exists_unique_nextSegment_of_mem_compl hV₀ hne hu_compl
        exact (huniq v₁ ⟨hv₁, h1.2⟩).trans (huniq v₂ ⟨hv₂, h2.2⟩).symm
      exact ncard_le_ncard_of_injOn f hf_maps hf_inj hU₀_fin
  have hU_sub : U ⊆ C := (isDualPointSet_subset_diff hU).trans sdiff_subset
  obtain ⟨φ⟩ := hC
  have hinj := injective_oArcMap φ
  let V₀ := oArcMap φ ⁻¹' V
  let U₀ := oArcMap φ ⁻¹' U
  have hV_eq : oArcMap φ '' V₀ = V :=
    image_preimage_eq_of_subset (hV_sub.trans (range_oArcMap φ).symm.subset)
  have hU_eq : oArcMap φ '' U₀ = U :=
    image_preimage_eq_of_subset (hU_sub.trans (range_oArcMap φ).symm.subset)
  have hV₀_fin : V₀.Finite := Finite.of_finite_image (by rwa [hV_eq]) hinj.injOn
  have hU₀ : IsDualPointSet (univ : Set Circle) V₀ U₀ := by
    rwa [← isDualPointSet_oArcMap_iff φ, hV_eq, hU_eq]
  have hU₀_fin : U₀.Finite := finite_of_isDualPointSet_univ hV₀_fin hU₀
  have hU₀_symm : IsDualPointSet (univ : Set Circle) U₀ V₀ :=
    isDualPointSet_univ_symm hV₀_fin hU₀
  have hcard_eq : U₀.ncard = V₀.ncard :=
    le_antisymm (hle_univ hU₀_fin hU₀_symm) (hle_univ hV₀_fin hU₀)
  rw [← hU_eq, ← hV_eq, hinj.injOn.ncard_image, hinj.injOn.ncard_image, hcard_eq]

/-- If `G` is a connected proper drawing on a closed disc space `S` and `G_dual` satisfies all
conditions of `IsDiscDualDrawing G G_dual` except possibly vertex-region injectivity on `G.V`, then
distinct vertices `v₁ ≠ v₂ ∈ G.V` lie in distinct regions of `G_dual`. -/
theorem dual_region_injective_on_V (hS : IsClosedDiscSpace S) {G G_dual : Drawing S}
    (hG : G.IsProper) (hConn : IsGraphConnected G.toGraph)
    (hDual_prop : G_dual.IsProper)
    (hDual_V_unique : ∀ r ∈ G.R, ∃! w, w ∈ r ∧ w ∈ G_dual.V)
    (hDual_V_in_R : ∀ w ∈ G_dual.V, ∃ r ∈ G.R, w ∈ r)
    (hDual_bd : IsDualPointSet (bd S) (G.V ∩ bd S) (G_dual.V ∩ bd S))
    (edgeEquiv : G.E ≃ G_dual.E)
    (hedge : ∀ e : G.E,
      ((edgeEquiv e).val ∩ G.U = (edgeEquiv e).val ∩ e.val) ∧
      (e.val ∩ G_dual.U = e.val ∩ (edgeEquiv e).val) ∧
      ((edgeEquiv e).val ∩ e.val).ncard = 1 ∧
      (∀ r' ∈ G_dual.R, G_dual.EdgeRegionIncident (edgeEquiv e).val r' → (r' ∩ e.val).Nonempty)) :
    ∀ v₁ ∈ G.V, ∀ v₂ ∈ G.V,
      connectedComponentIn (univ \ G_dual.U) v₁ = connectedComponentIn (univ \ G_dual.U) v₂ →
        v₁ = v₂ := by
  classical
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  obtain ⟨φ_disc⟩ := hS
  have : ConnectedSpace ClosedUnitDisc :=
    Subtype.connectedSpace ((convex_closedBall (0 : EuclideanPlane) 1).isConnected ⟨0, by simp⟩)
  have : PreconnectedSpace S := (φ_disc.surjective.connectedSpace
      φ_disc.continuous).toPreconnectedSpace
  have hS : IsClosedDiscSpace S := ⟨φ_disc⟩
  have hdisj_V_U : Disjoint G.V G_dual.U := by
    refine disjoint_left.mpr fun v hv hvU => ?_
    by_cases hvVd : v ∈ G_dual.V
    · obtain ⟨r, hr, hvr⟩ := hDual_V_in_R v hvVd
      exact region_subset hr hvr (G.V_subset_U hv)
    · obtain ⟨e', he', hve'⟩ := G_dual.exists_edge_of_mem hvU hvVd
      let e := edgeEquiv.symm ⟨e', he'⟩
      have he_eq : (edgeEquiv e).val = e' :=
        congrArg Subtype.val (edgeEquiv.apply_symm_apply ⟨e', he'⟩)
      have hmem : v ∈ (edgeEquiv e).val ∩ G.U := ⟨he_eq ▸ hve', G.V_subset_U hv⟩
      rw [(hedge e).1] at hmem
      exact (e.property.2.1 hmem.2).2 hv
  let compV : S → Set S := fun v => connectedComponentIn (univ \ G_dual.U) v
  have hcompV_mem : ∀ {v : S}, v ∈ G.V → compV v ∈ G_dual.R ∧ v ∈ compV v := by
    intro v hv
    have hv_compl : v ∈ univ \ G_dual.U := ⟨mem_univ v, disjoint_left.mp hdisj_V_U hv⟩
    exact ⟨⟨v, hv_compl, rfl⟩, mem_connectedComponentIn hv_compl⟩
  have hsurj_R : G_dual.R ⊆ compV '' G.V := by
    intro r_dual hr_dual
    by_cases hex : ∃ e' ∈ G_dual.E, G_dual.EdgeRegionIncident e' r_dual
    · obtain ⟨e', he', hinc⟩ := hex
      let e := edgeEquiv.symm ⟨e', he'⟩
      have he_eq : (edgeEquiv e).val = e' :=
        congrArg Subtype.val (edgeEquiv.apply_symm_apply ⟨e', he'⟩)
      obtain ⟨_, he2, he3, he4⟩ := hedge e
      rw [he_eq] at he2 he3 he4
      obtain ⟨γ, hγ, h0, h1, hinj, himg, _, _⟩ := exists_edge_param_isLink G e.property
      obtain ⟨p, hp_eq⟩ := ncard_eq_one.mp he3
      have hp_mem : p ∈ e' ∩ e.val := by rw [hp_eq]; exact mem_singleton p
      have hp_e' : p ∈ e' := hp_mem.1
      have hp_e : p ∈ e.val := hp_mem.2
      have he_GdU : e.val ∩ G_dual.U = {p} := by rw [he2, inter_comm, hp_eq]
      rw [← himg] at hp_e
      obtain ⟨t₀, ht₀, rfl⟩ := hp_e
      have hIco_sub : γ '' Ico 0 t₀ ⊆ univ \ G_dual.U := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨mem_univ _, fun htU => ?_⟩
        by_cases ht0 : t = 0
        · subst ht0; exact disjoint_left.mp hdisj_V_U h0 htU
        · have ht_Ioo : t ∈ Ioo (0 : unitInterval) 1 :=
            ⟨unitInterval.pos_iff_ne_zero.mpr ht0, ht.2.trans ht₀.2⟩
          have hmem : γ t ∈ e.val ∩ G_dual.U := ⟨himg ▸ mem_image_of_mem γ ht_Ioo, htU⟩
          rw [he_GdU, mem_singleton_iff] at hmem
          exact ht.2.ne (hinj ht_Ioo ht₀ hmem)
      have hIco_comp : γ '' Ico 0 t₀ ⊆ compV (γ 0) :=
        (isPreconnected_Ico.image γ hγ.continuousOn).subset_connectedComponentIn
          ⟨0, left_mem_Ico.mpr ht₀.1, rfl⟩ hIco_sub
      have hIoc_sub : γ '' Ioc t₀ 1 ⊆ univ \ G_dual.U := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨mem_univ _, fun htU => ?_⟩
        by_cases ht1 : t = 1
        · subst ht1; exact disjoint_left.mp hdisj_V_U h1 htU
        · have ht_Ioo : t ∈ Ioo (0 : unitInterval) 1 :=
            ⟨ht₀.1.trans ht.1, unitInterval.lt_one_iff_ne_one.mpr ht1⟩
          have hmem : γ t ∈ e.val ∩ G_dual.U := ⟨himg ▸ mem_image_of_mem γ ht_Ioo, htU⟩
          rw [he_GdU, mem_singleton_iff] at hmem
          exact ht.1.ne' (hinj ht_Ioo ht₀ hmem)
      have hIoc_comp : γ '' Ioc t₀ 1 ⊆ compV (γ 1) :=
        (isPreconnected_Ioc.image γ hγ.continuousOn).subset_connectedComponentIn
          ⟨1, right_mem_Ioc.mpr ht₀.2, rfl⟩ hIoc_sub
      obtain ⟨x, hx_r', hx_e⟩ := he4 r_dual hr_dual hinc
      have hxU : x ∉ G_dual.U := region_subset hr_dual hx_r'
      rw [← himg] at hx_e
      obtain ⟨t, ht, rfl⟩ := hx_e
      have hne : t ≠ t₀ := fun h => hxU (h ▸ (he'.2.1 hp_e').1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hxu := hIco_comp ⟨t, ⟨unitInterval.nonneg t, hlt⟩, rfl⟩
        exact ⟨γ 0, h0, (region_eq_of_mem hr_dual (hcompV_mem h0).1 hx_r' hxu).symm⟩
      · have hxv := hIoc_comp ⟨t, ⟨hgt, unitInterval.le_one t⟩, rfl⟩
        exact ⟨γ 1, h1, (region_eq_of_mem hr_dual (hcompV_mem h1).1 hx_r' hxv).symm⟩
    · have hfront : closure r_dual \ r_dual ⊆ G_dual.U := by
        rintro y ⟨hy_cl, hy_not_r⟩
        by_contra hyU
        obtain ⟨r', hr', hyr'⟩ := exists_region_of_notMem hyU
        obtain ⟨w, hwr', hwr⟩ := mem_closure_iff.mp hy_cl r' (region_isOpen hr') hyr'
        exact hy_not_r (region_eq_of_mem hr' hr_dual hwr' hwr ▸ hyr')
      have hAll_conn : IsPreconnected (univ \ G_dual.V) :=
        disc_isPreconnected_sdiff_finite hS isOpen_univ isPreconnected_univ G_dual.finite_V
      obtain ⟨x₀, hx₀⟩ := region_nonempty hr_dual
      have hx₀_in : x₀ ∈ (univ \ G_dual.V) ∩ r_dual :=
        ⟨⟨mem_univ x₀, fun hxV => region_subset hr_dual hx₀ (G_dual.V_subset_U hxV)⟩, hx₀⟩
      have hsub_all : univ \ G_dual.V ⊆ r_dual := by
        intro x hx
        by_contra hxr
        by_cases hxcl : x ∈ closure r_dual
        · have hxU : x ∈ G_dual.U := hfront ⟨hxcl, hxr⟩
          obtain ⟨e', he', hxe'⟩ := G_dual.exists_edge_of_mem hxU hx.2
          exact hex ⟨e', he', he', hr_dual, x, hxe', hxcl⟩
        · obtain ⟨w, -, hwr, hwcl⟩ :=
            hAll_conn r_dual (closure r_dual)ᶜ (region_isOpen hr_dual) isClosed_closure.isOpen_compl
              (fun y hy => by
                by_cases hyr : y ∈ r_dual
                · exact Or.inl hyr
                · exact Or.inr fun hycl => by
                    have hyU : y ∈ G_dual.U := hfront ⟨hycl, hyr⟩
                    obtain ⟨e', he', hye'⟩ := G_dual.exists_edge_of_mem hyU hy.2
                    exact hex ⟨e', he', he', hr_dual, y, hye', hycl⟩)
              ⟨x₀, hx₀_in⟩ ⟨x, hx, hxcl⟩
          exact hwcl (subset_closure hwr)
      obtain ⟨v₀, hv₀⟩ := hConn.1
      have hv₀_r : v₀ ∈ r_dual :=
        hsub_all ⟨mem_univ v₀, fun hvVd => disjoint_left.mp hdisj_V_U hv₀ (G_dual.V_subset_U hvVd)⟩
      exact ⟨v₀, hv₀,
        (region_eq_of_mem hr_dual (hcompV_mem hv₀).1 hv₀_r (hcompV_mem hv₀).2).symm⟩
  have himg_eq : compV '' G.V = G_dual.R := by
    refine Subset.antisymm ?_ hsurj_R
    rintro _ ⟨v, hv, rfl⟩
    exact (hcompV_mem hv).1
  let ρ : S → Set S := fun w => connectedComponentIn (univ \ G.U) w
  have hρ_inj : InjOn ρ G_dual.V := by
    intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨r₁, hr₁, hw₁r⟩ := hDual_V_in_R w₁ hw₁
    obtain ⟨r₂, hr₂, hw₂r⟩ := hDual_V_in_R w₂ hw₂
    have hρ1 : ρ w₁ = r₁ :=
      region_eq_of_mem ⟨w₁, ⟨mem_univ _, region_subset hr₁ hw₁r⟩, rfl⟩ hr₁
        (mem_connectedComponentIn ⟨mem_univ _, region_subset hr₁ hw₁r⟩) hw₁r
    have hρ2 : ρ w₂ = r₂ :=
      region_eq_of_mem ⟨w₂, ⟨mem_univ _, region_subset hr₂ hw₂r⟩, rfl⟩ hr₂
        (mem_connectedComponentIn ⟨mem_univ _, region_subset hr₂ hw₂r⟩) hw₂r
    have hr_eq : r₁ = r₂ := hρ1.symm.trans (heq.trans hρ2)
    subst hr_eq
    obtain ⟨w, _, hw_uniq⟩ := hDual_V_unique r₁ hr₁
    exact (hw_uniq w₁ ⟨hw₁r, hw₁⟩).trans (hw_uniq w₂ ⟨hw₂r, hw₂⟩).symm
  have hρ_img : ρ '' G_dual.V = G.R := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨r', hr', hwr'⟩ := hDual_V_in_R w hw
      have hρw : ρ w = r' :=
        region_eq_of_mem ⟨w, ⟨mem_univ _, region_subset hr' hwr'⟩, rfl⟩ hr'
          (mem_connectedComponentIn ⟨mem_univ _, region_subset hr' hwr'⟩) hwr'
      exact hρw ▸ hr'
    · intro hr
      obtain ⟨w, ⟨hwr, hwV⟩, _⟩ := hDual_V_unique r hr
      refine ⟨w, hwV, ?_⟩
      exact region_eq_of_mem ⟨w, ⟨mem_univ _, region_subset hr hwr⟩, rfl⟩ hr
        (mem_connectedComponentIn ⟨mem_univ _, region_subset hr hwr⟩) hwr
  have hV_dual_card : G_dual.V.ncard = G.R.ncard := by
    rw [← hρ_img, hρ_inj.ncard_image]
  have hE_dual_card : G_dual.E.ncard = G.E.ncard := by
    have henc : G.E.encard = G_dual.E.encard := encard_congr edgeEquiv
    exact (congrArg ENat.toNat henc).symm
  have hbd_card : (G_dual.V ∩ bd S).ncard = (G.V ∩ bd S).ncard :=
    ncard_eq_of_isDualPointSet hS.isOArc_bd inter_subset_right
      (G.finite_V.subset inter_subset_left) hDual_bd
  obtain ⟨p₀, -, hp₀⟩ :=
    disc_exists_notMem_U hS hG isOpen_univ ⟨φ_disc ⟨0, by simp [ClosedUnitDisc]⟩, mem_univ _⟩
  have hr₀ : connectedComponentIn (univ \ G.U) p₀ ∈ G.R := ⟨p₀, ⟨mem_univ p₀, hp₀⟩, rfl⟩
  obtain ⟨w₀, ⟨_, hw₀_V⟩, _⟩ := hDual_V_unique _ hr₀
  have hDual_V_ne : G_dual.V.Nonempty := ⟨w₀, hw₀_V⟩
  have hV_le_R : G.V.ncard ≤ G_dual.R.ncard := by
    rcases (G.V ∩ bd S).eq_empty_or_nonempty with hbd_emp | ⟨b₀, hb₀⟩
    · have hup := euler_upper_bound_of_bd_empty hS hG hConn hbd_emp
      have hlow := (euler_lower_bound hS hDual_prop).2 hDual_V_ne
      omega
    · have hreach : ∀ v ∈ G.V, ∃ b ∈ G.V ∩ bd S, Nonempty (GraphWalk G.toGraph v b) :=
        fun v hv => ⟨b₀, hb₀, hConn.2 v hv b₀ hb₀.1⟩
      have hup := euler_upper_bound_of_reach_bd hS hG hreach
      have hlow := (euler_lower_bound hS hDual_prop).1
      omega
  have hR_le_V : G_dual.R.ncard ≤ G.V.ncard := by
    rw [← himg_eq]
    exact ncard_image_le G.finite_V
  have hcard_eq : (compV '' G.V).ncard = G.V.ncard := by
    rw [himg_eq]
    omega
  have hinj : InjOn compV G.V := injOn_of_ncard_image_eq hcard_eq G.finite_V
  exact fun v₁ hv₁ v₂ hv₂ heq => hinj hv₁ hv₂ heq

end PaperLib.GraphMinor.GM06
