/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3CrosscapPart2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Handle
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S5Final

/-!
Part 3 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Crosscap`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3CrosscapPart2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology Metric
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM12 GM14
open scoped unitInterval
universe u v w

/-- **Graph Minors XV, (3.3)** (pages 120–121):
Adding a crosscap to a region `Λ` along `φ` disjoint `η(H)`-paths `P_i` with ends `a_i, b_i` in
circular order `a_1, ..., a_φ, b_1, ..., b_φ` on `subBd Λ` yields a `Σ'`-span `(H', η', T')` of
order `φ`. -/
theorem theorem_3_3_proof :
    GM15Theorem33Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ φ T_star T Λ P a b
    hSpan hΛ hOArc _hCirc hφ hφ_le hNodup_ab hOrder_ab hab_mem hP_paths hP_disj hFree_ab
  have hS : IsClosedSurface S :=
    ⟨hSpan.isSurface.1, hSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hSpan.isConnected
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have : CompactSpace S := hS.1
  have hRigid_H : IsRigid H := hSpan.isRigid
  have hResp_H : IsRespectfulDrawingTangle H θ T := hSpan.isRespectful
  have hT : IsTangle H.toHypergraph θ T := hResp_H.2.1
  have hθ : 3 ≤ θ := le_trans hφ hφ_le
  have hΛ_open : IsOpen Λ := GM11.region_isOpen hΛ
  have hΛ_disc : IsOpenDisc Λ := hResp_H.1.2 Λ hΛ
  obtain ⟨hout, hCD, hdiscBd, _, _⟩ :=
    isClosedDisc_closure_of_region_tangle hS hResp_H hθ hΛ hOArc
  obtain ⟨_, hSubBd_U, _⟩ := interSet_subBd_isCircuit_and_U_eq hS hΛ hOArc
  have hSubBd_sub_U : subBd Λ ⊆ H.U := by
    have hcl : IsClosed (subBd Λ) := isClosed_closure.inter isClosed_closure
    rw [← hSubBd_U, (H.interSet (subBd Λ)).U_eq,
      interSet_V_of_isClosed H hcl, interSet_E]
    exact union_subset (inter_subset_left.trans H.V_subset_U)
      (iUnion₂_subset fun e he => H.closure_subset_U he.1)
  let K : Set S := univ \ Λ
  have hK_cl : IsClosed K := isClosed_univ.sdiff hΛ_open
  have hK_comp : IsCompact K := hK_cl.isCompact
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨m_mob⟩ := nonempty_mob_homeo
  have hMob_surf : IsSurface MobiusBand := isSurface_of_homeo m_mob (isSurface_model 0 1 1).1
  have : CompactSpace MobiusBand := hMob_surf.1
  have hHU : H.U ⊆ K := fun y hy => ⟨mem_univ y, fun h => GM11.region_subset hΛ h hy⟩
  -- Align the circle parametrization of `subBd Λ` to `crosscapModelAngle φ`.
  obtain ⟨f₀, t₀, ht₀_mono, ht₀_bd, ht₀_val⟩ := hOrder_ab
  have hlen_ab : (List.ofFn a ++ List.ofFn b).length = 2 * φ := by simp [two_mul]
  have ht₀_bd' : ∀ k < 2 * φ, t₀ k < t₀ 0 + 2 * Real.pi :=
    fun k hk => ht₀_bd k (hlen_ab ▸ hk)
  let t_model := crosscapModelAngle φ
  have ht_model_mono := strictMono_crosscapModelAngle hφ
  have ht_model_bd := crosscapModelAngle_lt_add_two_pi hφ
  obtain ⟨h_circ, hh_circ⟩ :=
    exists_circle_homeo_matching_angles (2 * φ) (by omega) t₀ t_model
      ht₀_mono ht_model_mono ht₀_bd' ht_model_bd
  let g : Circle ≃ₜ ↥(subBd Λ) := h_circ.symm.trans f₀
  let w_a : Fin φ → Circle := fun i => Circle.exp (t_model i.val)
  let w_b : Fin φ → Circle := fun i => Circle.exp (t_model (φ + i.val))
  have hwb_eq_neg : ∀ i : Fin φ, w_b i = - w_a i := by
    intro i
    change Circle.exp (crosscapModelAngle φ (φ + i.val)) =
      - Circle.exp (crosscapModelAngle φ i.val)
    rw [crosscapModelAngle_add_phi i.isLt, circle_exp_add_pi]
  have hg_wa : ∀ i : Fin φ, (g (w_a i)).val = a i := by
    intro i
    have h1 : h_circ.symm (w_a i) = Circle.exp (t₀ i.val) :=
      h_circ.symm_apply_eq.mpr (hh_circ i.val (by omega)).symm
    change (f₀ (h_circ.symm (w_a i))).val = a i
    rw [h1, ht₀_val i.val (by simp; omega)]
    rw [List.getElem_append_left (by simp)]
    simp only [List.getElem_ofFn]
  have hg_wb : ∀ i : Fin φ, (g (w_b i)).val = b i := by
    intro i
    have h1 : h_circ.symm (w_b i) = Circle.exp (t₀ (φ + i.val)) :=
      h_circ.symm_apply_eq.mpr (hh_circ (φ + i.val) (by omega)).symm
    change (f₀ (h_circ.symm (w_b i))).val = b i
    rw [h1, ht₀_val (φ + i.val) (by simp)]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem_ofFn]
  have hNodup_ab_iff := List.nodup_append'.mp hNodup_ab
  have ha_inj : Function.Injective a := List.nodup_ofFn.mp hNodup_ab_iff.1
  have hb_inj_fn : Function.Injective b := List.nodup_ofFn.mp hNodup_ab_iff.2.1
  have hab_ne : ∀ i j : Fin φ, a i ≠ b j :=
    fun i j h =>
      hNodup_ab_iff.2.2 (List.mem_ofFn.mpr ⟨i, rfl⟩) (h ▸ List.mem_ofFn.mpr ⟨j, rfl⟩)
  let u_pt : Fin φ → unitInterval := fun i => mobBdTopU (w_a i)
  have hwa_im_pos : ∀ i : Fin φ, 0 < (w_a i : ℂ).im := fun i => by
    obtain ⟨h0, hpi⟩ := crosscapModelAngle_mem_Ioo_pi i.isLt
    exact circle_exp_im_pos_of_mem_Ioo h0 hpi
  have hwb_im_nonpos : ∀ i : Fin φ, (w_b i : ℂ).im ≤ 0 := fun i => by
    rw [hwb_eq_neg i]
    change - (w_a i : ℂ).im ≤ 0
    linarith [hwa_im_pos i]
  have hu_int : ∀ i : Fin φ, 0 < (u_pt i : ℝ) ∧ (u_pt i : ℝ) < 1 := by
    intro i
    obtain ⟨h0, hpi⟩ := crosscapModelAngle_mem_Ioo_pi i.isLt
    obtain ⟨hre1, hre2⟩ := circle_exp_re_mem_Ioo_of_mem_Ioo h0 hpi
    change 0 < (mobBdTopU (w_a i) : ℝ) ∧ (mobBdTopU (w_a i) : ℝ) < 1
    rw [mobBdTopU_coe]
    exact ⟨by linarith, by linarith⟩
  have htop_upt : ∀ i : Fin φ, circleTop (u_pt i) = w_a i :=
    fun i => circleTop_mobBdTopU (le_of_lt (hwa_im_pos i))
  have hbotU_wb : ∀ i : Fin φ, mobBdBotU (w_b i) = u_pt i := by
    intro i
    rw [hwb_eq_neg i, mobBdBotU_neg]
  have hbot_upt : ∀ i : Fin φ, circleBot (u_pt i) = w_b i := by
    intro i
    rw [← hbotU_wb i]
    exact circleBot_mobBdBotU (hwb_im_nonpos i)
  have hmobBd_wa : ∀ i : Fin φ,
      mobBd (w_a i) = Quotient.mk Surface.mobiusSetoid (u_pt i, 0) :=
    fun i => mobBd_of_im_nonneg (le_of_lt (hwa_im_pos i))
  have hmobBd_wb : ∀ i : Fin φ,
      mobBd (w_b i) = Quotient.mk Surface.mobiusSetoid (u_pt i, 1) := by
    intro i
    rw [mobBd_of_im_nonpos (hwb_im_nonpos i), hbotU_wb i]
  have hu_inj : Function.Injective u_pt := by
    intro i j hij
    have hwa : w_a i = w_a j := by rw [← htop_upt i, ← htop_upt j, hij]
    exact ha_inj (by rw [← hg_wa i, ← hg_wa j, hwa])
  -- Construct the glued surface `S'`.
  let b_glue := crosscapGlueMap hΛ_open g
  have hb_inj := injective_crosscapGlueMap hΛ_open g
  have hb_cont := continuous_crosscapGlueMap hΛ_open g
  have hb_range := range_crosscapGlueMap hS hΛ_open hOArc hout g
  let S' := GluedSpace hb_inj
  have : T2Space S' := GluedSpace.t2Space (isClosed_bd MobiusBand) hb_cont hb_inj
  obtain ⟨hS', hConn', hCrosscap, _, _, hU_S12_eq, _, _⟩ :=
    isClosedSurface_of_crosscap_glue hS hΛ_disc hOArc hout hb_cont hb_inj hb_range
  let S₁ : Set S' := range (GluedSpace.inl hb_inj)
  let S₂ : Set S' := range (GluedSpace.inr hb_inj)
  have hinl_emb : IsClosedEmbedding (GluedSpace.inl hb_inj) :=
    (GluedSpace.continuous_inl hb_inj).isClosedEmbedding (GluedSpace.inl_injective hb_inj)
  have hinr_emb : IsClosedEmbedding (GluedSpace.inr hb_inj) :=
    (GluedSpace.continuous_inr hb_inj).isClosedEmbedding (GluedSpace.inr_injective hb_inj)
  have hS₁_cl : IsClosed S₁ := hinl_emb.isClosed_range
  have hS₂_cl : IsClosed S₂ := hinr_emb.isClosed_range
  -- Unpinched split on `S'`.
  obtain ⟨C_unp, ι_unp, hSplit_unp, hC_unp_0, _, hι_unp_inl⟩ :=
    isCappedSplit_crosscap_unpinched hS hΛ_open hΛ_disc hOArc hout g hb_inj
  have hS12_inter : S₁ ∩ S₂ = C_unp 0 := by
    rw [hSplit_unp.inter]
    ext x
    simp
  have ha0_K : a ⟨0, by omega⟩ ∈ K := hHU (H.V_subset_U (hab_mem ⟨0, by omega⟩).1.1)
  let g_unp : S → S' := by
    classical
    exact fun y => if hy : y ∈ K then GluedSpace.inl hb_inj ⟨y, hy⟩ else
      GluedSpace.inl hb_inj ⟨a ⟨0, by omega⟩, ha0_K⟩
  let f_unp : S' → S := by
    classical
    exact fun x => if hx : x ∈ S₁ then ι_unp ⟨x, hx⟩ else a ⟨0, by omega⟩
  have hg_unp_mem : ∀ y (hy : y ∈ K), g_unp y = GluedSpace.inl hb_inj ⟨y, hy⟩ := by
    intro y hy
    simp only [g_unp, hy, ↓reduceDIte]
  have hf_unp_inl : ∀ y : ↥K, f_unp (GluedSpace.inl hb_inj y) = y.val := by
    intro y
    have hx : GluedSpace.inl hb_inj y ∈ S₁ := ⟨y, rfl⟩
    simp only [f_unp, hx, ↓reduceDIte]
    exact hι_unp_inl y
  have hg_unp_cont : ContinuousOn g_unp K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : K.domRestrict g_unp = GluedSpace.inl hb_inj := by
      ext ⟨y, hy⟩; exact hg_unp_mem y hy
    rw [hEq]
    exact GluedSpace.continuous_inl hb_inj
  have hf_unp_cont : ContinuousOn f_unp S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : S₁.domRestrict f_unp = ι_unp := by
      ext ⟨x, hx⟩
      change f_unp x = ι_unp ⟨x, hx⟩
      simp only [f_unp, hx, ↓reduceDIte]
    rw [hEq]
    exact hSplit_unp.isEmbedding.continuous
  have hfg_unp_inv : Set.LeftInvOn f_unp g_unp K := by
    intro y hy
    rw [hg_unp_mem y hy, hf_unp_inl ⟨y, hy⟩]
  have hg_unp_K : g_unp '' K = S₁ := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; rw [hg_unp_mem y hy]; exact ⟨⟨y, hy⟩, rfl⟩,
      by rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨y, hy, hg_unp_mem y hy⟩⟩
  have hf_unp_cont' : ContinuousOn f_unp (g_unp '' K) := hg_unp_K.symm ▸ hf_unp_cont
  let H₁ : Drawing S' := liftDrawingOn hK_comp hg_unp_cont hf_unp_cont' hfg_unp_inv H hHU
  let η₁ : SpanEmbedding H₁ G :=
    liftSpanEmbeddingOn hK_comp hg_unp_cont hf_unp_cont' hfg_unp_inv hHU η
  have hH₁_U : H₁.U = g_unp '' H.U :=
    liftDrawingOn_U hK_comp hg_unp_cont hf_unp_cont' hfg_unp_inv H hHU
  have hH₁_V : H₁.V = g_unp '' H.V :=
    liftDrawingOn_V hK_comp hg_unp_cont hf_unp_cont' hfg_unp_inv H hHU
  have hH₁_sub_S₁ : H₁.U ⊆ S₁ := by
    rw [hH₁_U, ← hg_unp_K]
    exact image_mono hHU
  -- Vertical lines `L i` and endpoints `a' i, b' i`.
  let a' : Fin φ → S' := fun i => g_unp (a i)
  let b' : Fin φ → S' := fun i => g_unp (b i)
  let L : Fin φ → Set S' :=
    fun i => GluedSpace.inr hb_inj '' (Quotient.mk Surface.mobiusSetoid '' ({u_pt i} ×ˢ univ))
  have ha_K : ∀ i, a i ∈ K := fun i => hHU (H.V_subset_U (hab_mem i).1.1)
  have hb_K : ∀ i, b i ∈ K := fun i => hHU (H.V_subset_U (hab_mem i).2.1)
  have ha'_V : ∀ i, a' i ∈ H₁.V := fun i => by rw [hH₁_V]; exact ⟨a i, (hab_mem i).1.1, rfl⟩
  have hb'_V : ∀ i, b' i ∈ H₁.V := fun i => by rw [hH₁_V]; exact ⟨b i, (hab_mem i).2.1, rfl⟩
  have hinr_mobBd : ∀ z : Circle,
      GluedSpace.inr hb_inj (mobBd z) = g_unp (g z).val := by
    intro z
    have hbd : mobBd z ∈ bd MobiusBand := by rw [bd_mobiusBand]; exact ⟨z, rfl⟩
    have hzK : (g z).val ∈ K := hHU (hSubBd_sub_U (g z).property)
    have hb_z : b_glue ⟨mobBd z, hbd⟩ = ⟨(g z).val, hzK⟩ :=
      Subtype.ext (crosscapGlueMap_mobBd hΛ_open g z)
    rw [hg_unp_mem (g z).val hzK, ← hb_z]
    exact ((GluedSpace.inl_eq_inr hb_inj).mpr ⟨hbd, rfl⟩).symm
  have ha'_mobBd : ∀ i, a' i = GluedSpace.inr hb_inj (mobBd (w_a i)) := by
    intro i
    dsimp [a']
    rw [← hg_wa i, hinr_mobBd]
  have hb'_mobBd : ∀ i, b' i = GluedSpace.inr hb_inj (mobBd (w_b i)) := by
    intro i
    dsimp [b']
    rw [← hg_wb i, hinr_mobBd]
  have ha'_inr : ∀ i,
      a' i = GluedSpace.inr hb_inj (Quotient.mk Surface.mobiusSetoid (u_pt i, 0)) := by
    intro i; rw [ha'_mobBd i, hmobBd_wa i]
  have hb'_inr : ∀ i,
      b' i = GluedSpace.inr hb_inj (Quotient.mk Surface.mobiusSetoid (u_pt i, 1)) := by
    intro i; rw [hb'_mobBd i, hmobBd_wb i]
  have hL_line : ∀ i, IsLineWithEnds (L i) (a' i) (b' i) := by
    intro i
    rw [ha'_inr i, hb'_inr i]
    obtain ⟨f, h0, h1⟩ := isLineWithEnds_mobVertical (u_pt i) (hu_int i).1 (hu_int i).2
    exact ⟨f.trans
      (hinr_emb.isEmbedding.homeomorphImage
        (Quotient.mk Surface.mobiusSetoid '' ({u_pt i} ×ˢ univ))),
      congrArg (GluedSpace.inr hb_inj) h0, congrArg (GluedSpace.inr hb_inj) h1⟩
  have hL_disj : Pairwise (fun i j => Disjoint (L i) (L j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    have hpq := GluedSpace.inr_injective hb_inj heq
    subst hpq
    exact Set.disjoint_left.mp
      (disjoint_mobVertical_of_ne (hu_int i).1 (hu_int i).2 (fun h => hij (hu_inj h)))
      hp hq
  have hL_S₁ : ∀ i, L i ∩ S₁ = {a' i, b' i} := by
    intro i
    ext x
    constructor
    · rintro ⟨⟨_, ⟨⟨u', v⟩, ⟨hu', _⟩, rfl⟩, rfl⟩, ⟨y, hy_eq⟩⟩
      have hu_eq : u_pt i = u' := hu'.symm
      subst hu_eq
      obtain ⟨hy_bd, _⟩ := (GluedSpace.inl_eq_inr hb_inj).mp hy_eq
      rcases eq_or_lt_of_le v.property.1 with hv0 | hv0
      · left
        have hv0' : v = 0 := Subtype.ext hv0.symm
        subst hv0'
        exact (ha'_inr i).symm
      · rcases eq_or_lt_of_le v.property.2 with hv1 | hv1
        · right
          have hv1' : v = 1 := Subtype.ext hv1
          subst hv1'
          exact (hb'_inr i).symm
        · exact (hy_bd (mobius_interior hv0 hv1)).elim
    · rintro (rfl | rfl)
      · exact ⟨by rw [ha'_inr i]; exact ⟨_, ⟨(u_pt i, 0), ⟨rfl, mem_univ _⟩, rfl⟩, rfl⟩,
          hH₁_sub_S₁ (H₁.V_subset_U (ha'_V i))⟩
      · exact ⟨by rw [hb'_inr i]; exact ⟨_, ⟨(u_pt i, 1), ⟨rfl, mem_univ _⟩, rfl⟩, rfl⟩,
          hH₁_sub_S₁ (H₁.V_subset_U (hb'_V i))⟩
  have hL_H₁U : ∀ i, L i ∩ H₁.U = {a' i, b' i} := by
    intro i
    refine Subset.antisymm ?_ ?_
    · exact (inter_subset_inter_right _ hH₁_sub_S₁).trans (hL_S₁ i).subset
    · rintro x (rfl | rfl)
      · have hmem : a' i ∈ L i ∩ S₁ := by rw [hL_S₁ i]; exact Or.inl rfl
        exact ⟨hmem.1, H₁.V_subset_U (ha'_V i)⟩
      · have hmem : b' i ∈ L i ∩ S₁ := by rw [hL_S₁ i]; exact Or.inr rfl
        exact ⟨hmem.1, H₁.V_subset_U (hb'_V i)⟩
  have hP_paths' : ∀ i : Fin φ,
      IsHPathWithEnds G η₁.imageGraph (P i) (η₁.vMap (a' i)) (η₁.vMap (b' i)) := by
    intro i
    change IsHPathWithEnds G η.imageGraph (P i) (η.vMap (f_unp (g_unp (a i))))
      (η.vMap (f_unp (g_unp (b i))))
    rw [hfg_unp_inv (ha_K i), hfg_unp_inv (hb_K i)]
    exact hP_paths i
  obtain ⟨H_path, H', η', hH'_U, hH'_V, hH'_E, hSub_H₁, hH_path, hH_path_disj,
    _, hvm_H₁, hem_H₁, _, _⟩ :=
    exists_glued_span_of_lines H₁ η₁ a' b' P L ha'_V hb'_V hP_paths' hP_disj
      hL_line hL_disj hL_H₁U
  obtain ⟨hU_S₁, hV_S₁, _⟩ :=
    glued_interSet_base_eq hS₁_cl ha'_V hb'_V hH₁_sub_S₁ hL_S₁ hH'_U hH'_V hH'_E hH_path
  have hι_unp_g : ∀ y ∈ K, ∀ hy : g_unp y ∈ S₁, ι_unp ⟨g_unp y, hy⟩ = y := by
    intro y hy hgy
    have hsub : (⟨g_unp y, hgy⟩ : ↥S₁) = ⟨GluedSpace.inl hb_inj ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩⟩ :=
      Subtype.ext (hg_unp_mem y hy)
    rw [hsub, hι_unp_inl ⟨y, hy⟩]
  have hCap_unp : GM12.IsCappedDrawing ι_unp H' H :=
    isCappedDrawing_of_glued hK_comp hg_unp_cont hf_unp_cont' hfg_unp_inv hHU hU_S₁ hV_S₁ hι_unp_g
  -- Verify `IsRigid H'` using `theorem_3_2_proof` on the unpinched split.
  have hC_unp_0_sub_H₁ : C_unp 0 ⊆ H₁.U := by
    rw [hC_unp_0]
    rintro _ ⟨y, hy_bd, rfl⟩
    rw [bd_mobiusBand] at hy_bd
    obtain ⟨z, rfl⟩ := hy_bd
    rw [hinr_mobBd z, hH₁_U]
    exact mem_image_of_mem g_unp (hSubBd_sub_U (g z).property)
  have hS12_sub_U : S₁ ∩ S₂ ⊆ H'.U := by
    rw [hS12_inter, hH'_U]
    exact hC_unp_0_sub_H₁.trans subset_union_left
  let X_unp : Set S' := range a' ∪ range b'
  have ha'_C0 : ∀ i, a' i ∈ C_unp 0 := by
    intro i
    rw [ha'_mobBd i, hC_unp_0]
    exact ⟨mobBd (w_a i), by rw [bd_mobiusBand]; exact ⟨w_a i, rfl⟩, rfl⟩
  have hb'_C0 : ∀ i, b' i ∈ C_unp 0 := by
    intro i
    rw [hb'_mobBd i, hC_unp_0]
    exact ⟨mobBd (w_b i), by rw [bd_mobiusBand]; exact ⟨w_b i, rfl⟩, rfl⟩
  have hX_unp_sub : X_unp ⊆ H'.V ∩ (S₁ ∩ S₂) := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨hSub_H₁.1 (ha'_V i), hS12_inter.symm ▸ ha'_C0 i⟩
    · exact ⟨hSub_H₁.1 (hb'_V i), hS12_inter.symm ▸ hb'_C0 i⟩
  have hι_unp_X : ι_unp '' ((↑) ⁻¹' X_unp) = range a ∪ range b := by
    ext y
    constructor
    · rintro ⟨⟨x, hxS₁⟩, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      · rw [hι_unp_g (a i) (ha_K i) hxS₁]; exact .inl ⟨i, rfl⟩
      · rw [hι_unp_g (b i) (hb_K i) hxS₁]; exact .inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · have hxS₁ : a' i ∈ S₁ := (hX_unp_sub (.inl ⟨i, rfl⟩)).2.1
        exact ⟨⟨a' i, hxS₁⟩, .inl ⟨i, rfl⟩, hι_unp_g (a i) (ha_K i) hxS₁⟩
      · have hxS₁ : b' i ∈ S₁ := (hX_unp_sub (.inr ⟨i, rfl⟩)).2.1
        exact ⟨⟨b' i, hxS₁⟩, .inr ⟨i, rfl⟩, hι_unp_g (b i) (hb_K i) hxS₁⟩
  have hS₂_U : S₂ ∩ H'.U ⊆ (S₁ ∩ S₂) ∪ ⋃ i : Fin φ, L i := by
    rintro x ⟨hx2, hxU⟩
    rw [hH'_U] at hxU
    rcases hxU with hx1 | hxL
    · exact .inl ⟨hH₁_sub_S₁ hx1, hx2⟩
    · exact .inr hxL
  have hRigid_H' : IsRigid H' := by
    refine theorem_3_2_proof C_unp S₁ S₂ ι_unp ![Λ] H' H X_unp
      hSplit_unp hCap_unp hS12_sub_U hX_unp_sub ?_ ?_ ?_ ?_
    · -- Condition (i): trivial since `i, j : Fin 1`.
      intro _ _ _ i j _ _
      exact Subsingleton.elim i j
    · -- Condition (ii): dials in `S` via `theorem_3_3_claim_3`.
      intro F hF hFU hFV
      rw [hι_unp_X]
      exact theorem_3_3_claim_3 hS hRigid_H hT hθ hFree_ab hF hFU hFV
    -- Condition (iii): dials in `S₂` via `exists_striped_disc_in_S₂_crosscap` and
    -- `dial_of_oArc_in_striped_disc`.
    · intro F hF_S₂ hF hFU hFV
      have hFU_eq : F ∩ H'.U = F ∩ H'.V :=
        Subset.antisymm (fun x hx => ⟨hx.1, hFU hx⟩) (inter_subset_inter_right _ H'.V_subset_U)
      have hF_fin : (F ∩ H'.U).Finite :=
        hFU_eq ▸ H'.finite_V.subset inter_subset_right
      have hF_card : (F ∩ H'.U).ncard ≤ 2 := hFU_eq ▸ hFV
      have hL_sub_U : ∀ i, L i ⊆ H'.U := fun i => by
        rw [hH'_U]; exact (subset_iUnion L i).trans subset_union_right
      obtain ⟨i₀, hF_disj_i₀⟩ :=
        exists_disjoint_of_three_le hφ hF_fin hF_card hL_disj
          (fun i => inter_subset_inter_right _ (hL_sub_U i))
      have hF_cl : IsClosed F := by
        obtain ⟨ψ⟩ := hF
        have hEq : F = range (fun z : Circle => (ψ z).val) := by
          ext x
          exact ⟨fun hx => ⟨ψ.symm ⟨x, hx⟩, by simp⟩, fun ⟨z, hz⟩ => hz ▸ (ψ z).property⟩
        rw [hEq]
        exact (isCompact_range (continuous_subtypeVal.comp ψ.continuous)).isClosed
      obtain ⟨D, hD_S₂, hD_disc, hF_D, hD_bd, hD_U, hD_paths⟩ :=
        exists_striped_disc_in_S₂_crosscap hS hΛ_open g hb_inj hu_inj hu_int
          ha'_inr hb'_inr (fun _ => rfl) (fun i => (hH_path i).1) hS₂_U hF_cl hF_S₂ i₀ hF_disj_i₀
      let e_sub := (Fintype.equivFin {i : Fin φ // i ≠ i₀}).symm
      have hD_U_fin : D ∩ H'.U ⊆ D ∩ (S₁ ∩ S₂) ∪ ⋃ k, (H_path (e_sub k).val).U := by
        refine hD_U.trans (union_subset_union_right _ ?_)
        intro x hx
        obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨e_sub.symm j, by simpa using hxj⟩
      obtain ⟨Δ, hΔ_D, hDial⟩ :=
        dial_of_oArc_in_striped_disc hS' hD_disc hD_bd hD_U_fin
          (fun k => (hD_paths (e_sub k)).1)
          (fun k => (hH_path (e_sub k).val).1 ▸ hL_line (e_sub k).val)
          (fun k => (hH_path (e_sub k).val).2.2.1)
          (fun k => (hD_paths (e_sub k)).2)
          (fun k₁ k₂ hk => by
            change Disjoint (H_path (e_sub k₁).val).U (H_path (e_sub k₂).val).U
            rw [(hH_path (e_sub k₁).val).1, (hH_path (e_sub k₂).val).1]
            exact hL_disj (fun h => hk (e_sub.injective (Subtype.ext h))))
          hF_D hF hFU hFV
      exact ⟨Δ, hΔ_D.trans hD_S₂, hDial⟩
    -- Condition (iv): open disc in `S₂` via `exists_striped_disc_in_S₂_crosscap` and
    -- `openDisc_of_chord_in_striped_disc`.
    · intro F u v P hF_S₂ hu hv hF_line hF_U hP_sub_inter hP_path hPX_card
      have hP_sub_H' : P.IsSubdrawing H' := by
        refine ⟨hP_sub_inter.1.trans ?_, hP_sub_inter.2.trans ?_⟩
        · rw [interSet_V_of_isClosed H' (hS₁_cl.inter hS₂_cl)]
          exact inter_subset_left
        · rw [interSet_E H' (S₁ ∩ S₂)]
          exact fun _ he => he.1
      have hPU_inter : P.U ⊆ S₁ ∩ S₂ := by
        refine (isSubdrawing_U_subset hP_sub_inter).trans ?_
        rw [(H'.interSet (S₁ ∩ S₂)).U_eq,
          interSet_V_of_isClosed H' (hS₁_cl.inter hS₂_cl), interSet_E]
        exact union_subset inter_subset_right
          (iUnion₂_subset fun e he => (hS₁_cl.inter hS₂_cl).closure_subset_iff.mpr he.2)
      have hPU_S₂ : P.U ⊆ S₂ := hPU_inter.trans inter_subset_right
      have hPX_fin : (P.V ∩ X_unp).Finite :=
        (P.finite_V).subset inter_subset_left
      have hpair_disj : Pairwise (fun i j => Disjoint ({a' i, b' i} : Set S') {a' j, b' j}) := by
        intro i j hij
        refine (hL_disj hij).mono ?_ ?_
        · rw [← hL_S₁ i]; exact inter_subset_left
        · rw [← hL_S₁ j]; exact inter_subset_left
      obtain ⟨i₀, hi₀_disj⟩ :=
        exists_disjoint_of_three_le hφ hPX_fin hPX_card hpair_disj
          (fun i => inter_subset_inter_right _ (by
            rintro _ (rfl | rfl)
            · exact .inl ⟨i, rfl⟩
            · exact .inr ⟨i, rfl⟩))
      have ha'i₀_not_PV : a' i₀ ∉ P.V := fun h =>
        Set.disjoint_left.mp hi₀_disj h (.inl rfl)
      have hb'i₀_not_PV : b' i₀ ∉ P.V := fun h =>
        Set.disjoint_left.mp hi₀_disj h (.inr rfl)
      have hPU_V : P.U ∩ H'.V = P.V := isSubdrawing_U_inter_V hP_sub_H'
      have hPU_disj_i₀ : Disjoint P.U (L i₀) := by
        refine Set.disjoint_left.mpr fun x hxP hxL => ?_
        have hx_pair : x ∈ ({a' i₀, b' i₀} : Set S') :=
          hL_S₁ i₀ ▸ ⟨hxL, (hPU_inter hxP).1⟩
        rcases hx_pair with rfl | rfl
        · exact ha'i₀_not_PV (hPU_V ▸ ⟨hxP, hSub_H₁.1 (ha'_V i₀)⟩)
        · exact hb'i₀_not_PV (hPU_V ▸ ⟨hxP, hSub_H₁.1 (hb'_V i₀)⟩)
      have ⟨ψ_F, hψ_F0, hψ_F1⟩ := hF_line
      have huv : u ≠ v := fun heq => zero_ne_one
        (ψ_F.injective (Subtype.ext (hψ_F0.trans (heq.trans hψ_F1.symm))))
      have hP_line : IsLineWithEnds P.U u v := GM14.isLine_of_isPathBetween hP_path huv
      have ⟨ψ_P, hψ_P0, hψ_P1⟩ := hP_line
      have huPU : u ∈ P.U := hψ_P0 ▸ (ψ_P 0).property
      have hvPU : v ∈ P.U := hψ_P1 ▸ (ψ_P 1).property
      have hF_disj_i₀ : Disjoint F (L i₀) := by
        refine Set.disjoint_left.mpr fun x hxF hxL => ?_
        have hxU : x ∈ H'.U := by
          rw [hH'_U]; exact .inr (mem_iUnion.mpr ⟨i₀, hxL⟩)
        rcases hF_U ⟨hxF, hxU⟩ with rfl | rfl
        · exact Set.disjoint_left.mp hPU_disj_i₀ huPU hxL
        · exact Set.disjoint_left.mp hPU_disj_i₀ hvPU hxL
      have hF_cl_line : IsClosed F := by
        have hEq : F = range (fun s : unitInterval => (ψ_F s).val) := by
          ext x
          exact ⟨fun hx => ⟨ψ_F.symm ⟨x, hx⟩, by simp⟩, fun ⟨s, hs⟩ => hs ▸ (ψ_F s).property⟩
        rw [hEq]
        exact (isCompact_range (continuous_subtypeVal.comp ψ_F.continuous)).isClosed
      have hK_sub_cl : IsClosed (P.U ∪ F) := P.isClosed_U.union hF_cl_line
      obtain ⟨D, hD_S₂, hD_disc, hPF_D, hD_bd, hD_U, hD_paths⟩ :=
        exists_striped_disc_in_S₂_crosscap hS hΛ_open g hb_inj hu_inj hu_int
          ha'_inr hb'_inr (fun _ => rfl) (fun i => (hH_path i).1) hS₂_U hK_sub_cl
          (union_subset hPU_S₂ hF_S₂) i₀ (hPU_disj_i₀.union_left hF_disj_i₀)
      have hPU_D : P.U ⊆ D := subset_union_left.trans hPF_D
      have hF_D : F ⊆ D := subset_union_right.trans hPF_D
      have hPU_bd : P.U ⊆ discBd D := (subset_inter hPU_D hPU_inter).trans hD_bd
      let e_sub := (Fintype.equivFin {i : Fin φ // i ≠ i₀}).symm
      have hD_U_fin : D ∩ H'.U ⊆ discBd D ∪ ⋃ k, (H_path (e_sub k).val).U := by
        refine hD_U.trans (union_subset (hD_bd.trans subset_union_left) ?_)
        intro x hx
        obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨e_sub.symm j, by simpa using hxj⟩)
      have hNo_both : ∀ k, ¬ (a' (e_sub k).val ∈ P.V ∧ b' (e_sub k).val ∈ P.V) := by
        rintro k ⟨ha_j, hb_j⟩
        let j := e_sub k
        let bd_emb : Circle → S' := fun z => GluedSpace.inr hb_inj (mobBd z)
        have hbd_emb : IsEmbedding bd_emb := hinr_emb.isEmbedding.comp isEmbedding_mobBd
        have hbd_range : range bd_emb = C_unp 0 := by
          rw [hC_unp_0]
          ext x
          constructor
          · rintro ⟨z, rfl⟩
            exact ⟨mobBd z, by rw [bd_mobiusBand]; exact ⟨z, rfl⟩, rfl⟩
          · rintro ⟨y, hy_bd, rfl⟩
            rw [bd_mobiusBand] at hy_bd
            obtain ⟨z, rfl⟩ := hy_bd
            exact ⟨z, rfl⟩
        let e_C0 : Circle ≃ₜ ↥(C_unp 0) :=
          hbd_emb.toHomeomorph.trans (Homeomorph.setCongr hbd_range)
        have he_C0_coe : ∀ z : Circle, (e_C0 z).val = GluedSpace.inr hb_inj (mobBd z) :=
          fun _ => rfl
        have hPU_C0 : P.U ⊆ C_unp 0 := hS12_inter ▸ hPU_inter
        let A_circ : Set Circle := bd_emb ⁻¹' P.U
        have hA_eq : A_circ = range (fun s : unitInterval =>
            e_C0.symm ⟨(ψ_P s).val, hPU_C0 (ψ_P s).property⟩) := by
          ext z
          constructor
          · intro hz
            have hz_PU : (e_C0 z).val ∈ P.U := hz
            refine ⟨ψ_P.symm ⟨(e_C0 z).val, hz_PU⟩, ?_⟩
            apply e_C0.injective
            rw [e_C0.apply_symm_apply]
            apply Subtype.ext
            change (ψ_P (ψ_P.symm ⟨(e_C0 z).val, hz_PU⟩)).val = (e_C0 z).val
            exact congrArg Subtype.val (ψ_P.apply_symm_apply ⟨(e_C0 z).val, hz_PU⟩)
          · rintro ⟨s, rfl⟩
            change (e_C0 (e_C0.symm ⟨(ψ_P s).val, hPU_C0 (ψ_P s).property⟩)).val ∈ P.U
            rw [e_C0.apply_symm_apply]
            exact (ψ_P s).property
        have hA_conn : IsPreconnected A_circ := by
          rw [hA_eq]
          refine isPreconnected_range (e_C0.symm.continuous.comp ?_)
          exact Continuous.subtype_mk (continuous_subtypeVal.comp ψ_P.continuous) _
        have hwa_i₀_not : w_a i₀ ∉ A_circ := by
          intro h
          have ha_PU : a' i₀ ∈ P.U := ha'_mobBd i₀ ▸ h
          exact ha'i₀_not_PV (hPU_V ▸ ⟨ha_PU, hSub_H₁.1 (ha'_V i₀)⟩)
        have hneg_wa_i₀_not : - w_a i₀ ∉ A_circ := by
          rw [← hwb_eq_neg i₀]
          intro h
          have hb_PU : b' i₀ ∈ P.U := hb'_mobBd i₀ ▸ h
          exact hb'i₀_not_PV (hPU_V ▸ ⟨hb_PU, hSub_H₁.1 (hb'_V i₀)⟩)
        have hwa_j_mem : w_a j.val ∈ A_circ := by
          change GluedSpace.inr hb_inj (mobBd (w_a j.val)) ∈ P.U
          rw [← ha'_mobBd j.val]
          exact P.V_subset_U ha_j
        have hneg_wa_j_mem : - w_a j.val ∈ A_circ := by
          rw [← hwb_eq_neg j.val]
          change GluedSpace.inr hb_inj (mobBd (w_b j.val)) ∈ P.U
          rw [← hb'_mobBd j.val]
          exact P.V_subset_U hb_j
        exact not_mem_and_neg_mem_of_isPreconnected_circle hA_conn hwa_i₀_not hneg_wa_i₀_not
          (w_a j.val) ⟨hwa_j_mem, hneg_wa_j_mem⟩
      obtain ⟨U₀, hU₀_open, hU₀_cl, hU₀_D, hU₀_bd, hU₀_disj⟩ :=
        openDisc_of_chord_in_striped_disc hS' hD_disc (Subset.refl _) hD_U_fin
          (fun k => (hH_path (e_sub k).val).1 ▸ hL_line (e_sub k).val)
          (fun k => (hH_path (e_sub k).val).2.2.1)
          (fun k => ⟨(hH_path (e_sub k).val).2.2.2.1, (hH_path (e_sub k).val).2.2.2.2⟩)
          (fun k => (hD_paths (e_sub k)).2)
          hPU_D hF_D hPU_bd hF_line hF_U hP_sub_H' hP_path hNo_both
      exact ⟨U₀, hU₀_open, hU₀_cl, hU₀_D.trans hD_S₂, hU₀_bd, hU₀_disj⟩
  have hH'_U_ne : H'.U.Nonempty := ⟨a' ⟨0, by omega⟩, H'.V_subset_U
      (hSub_H₁.1 (ha'_V ⟨0, by omega⟩))⟩
  have h2Cell_H' : (PaintingOrDrawing.drawing H').IsTwoCell :=
    isTwoCell_of_isRigid hS' hRigid_H' hH'_U_ne
  -- Pinched crosscap split and `GM12Theorem52Statement`.
  let W_pts : Set Circle := range w_a ∪ range w_b
  have hW_cl : IsClosed W_pts :=
    (Set.finite_range w_a).isClosed.union (Set.finite_range w_b).isClosed
  have hW_ne : W_pts.Nonempty := ⟨w_a ⟨0, by omega⟩, .inl ⟨⟨0, by omega⟩, rfl⟩⟩
  let CollarInt : Set S' :=
    GluedSpace.inr hb_inj ''
      {y : MobiusBand | y ∉ bd MobiusBand ∧ (collarCoords y).1 ≤ 1 / 4 ∧ (collarCoords y).2 ∉ W_pts}
  obtain ⟨C_XII, P₁_XII, P₂_XII, ι_XII, D_XII, f_XII, f_C0, hSplit_XII, hS₁_sub_P₁,
    hf_XII_inl, hι_XII_eq, _, _, _, hP₁_diff_S₁, hW_sub_C0, hC0_diff_W, hL_sub_P₂, hf_C0_W⟩ :=
    exists_pinched_crosscapSplit hS hΛ_open hΛ_disc hCD hdiscBd hOArc hout g hb_inj hW_cl hW_ne
  have hCollar_disj : Disjoint CollarInt H'.U := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y, ⟨hy_not_bd, hy_le, hyW⟩, rfl⟩ hxU
    rw [hH'_U] at hxU
    rcases hxU with hx1 | hxL
    · obtain ⟨w, hw_eq⟩ := hH₁_sub_S₁ hx1
      obtain ⟨hy_bd, _⟩ := (GluedSpace.inl_eq_inr hb_inj).mp hw_eq
      exact hy_not_bd hy_bd
    · obtain ⟨i, ⟨_, ⟨⟨u', v⟩, ⟨hu', _⟩, rfl⟩, heq⟩⟩ := mem_iUnion.mp hxL
      have hu_eq : u_pt i = u' := hu'.symm
      subst hu_eq
      have hy_eq := GluedSpace.inr_injective hb_inj heq
      subst hy_eq
      change (collarCoordsAux (u_pt i, v)).1 ≤ 1 / 4 at hy_le
      change (collarCoordsAux (u_pt i, v)).2 ∉ W_pts at hyW
      dsimp [collarCoordsAux] at hy_le hyW
      split_ifs at hy_le hyW with h1 h2
      · exact hyW (htop_upt i ▸ Or.inl ⟨i, rfl⟩)
      · exact hyW (hbot_upt i ▸ Or.inr ⟨i, rfl⟩)
      · linarith
  have hU_P₁_XII : H'.U ∩ P₁_XII = H₁.U := by
    refine Subset.antisymm ?_ (subset_inter (by rw [hH'_U]; exact subset_union_left)
      (hH₁_sub_S₁.trans hS₁_sub_P₁))
    intro x ⟨hxU, hxP₁⟩
    by_cases hxS₁ : x ∈ S₁
    · exact hU_S₁ ▸ ⟨hxU, hxS₁⟩
    · exact (Set.disjoint_left.mp hCollar_disj (hP₁_diff_S₁ ⟨hxP₁, hxS₁⟩) hxU).elim
  have hV_P₁_XII : H'.V ∩ P₁_XII = H₁.V := by
    refine Subset.antisymm ?_ (subset_inter hSub_H₁.1
      ((H₁.V_subset_U.trans hH₁_sub_S₁).trans hS₁_sub_P₁))
    intro x ⟨hxV, hxP₁⟩
    by_cases hxS₁ : x ∈ S₁
    · exact hV_S₁ ▸ ⟨hxV, hxS₁⟩
    · exact (Set.disjoint_left.mp hCollar_disj
        (hP₁_diff_S₁ ⟨hxP₁, hxS₁⟩) (H'.V_subset_U hxV)).elim
  have hι_XII_g : ∀ y ∈ K, ∀ hy : g_unp y ∈ P₁_XII, ι_XII ⟨g_unp y, hy⟩ = y := by
    intro y hy hgy
    rw [hι_XII_eq ⟨g_unp y, hgy⟩]
    change f_XII (g_unp y) = y
    rw [hg_unp_mem y hy, hf_XII_inl ⟨y, hy⟩]
  have hCap_XII : GM12.IsCappedDrawing ι_XII H' H :=
    isCappedDrawing_of_glued hK_comp hg_unp_cont hf_unp_cont' hfg_unp_inv hHU
      hU_P₁_XII hV_P₁_XII hι_XII_g
  have hW_eq_ab' : GluedSpace.inr hb_inj '' (mobBd '' W_pts) = range a' ∪ range b' := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩, rfl⟩
      · exact .inl ⟨i, ha'_mobBd i⟩
      · exact .inr ⟨i, hb'_mobBd i⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · rw [ha'_mobBd i]
        exact ⟨mobBd (w_a i), ⟨w_a i, .inl ⟨i, rfl⟩, rfl⟩, rfl⟩
      · rw [hb'_mobBd i]
        exact ⟨mobBd (w_b i), ⟨w_b i, .inr ⟨i, rfl⟩, rfl⟩, rfl⟩
  have hNorm_C0_and_V : H'.IsNormal (C_XII 0) ∧ H'.V ∩ C_XII 0 = range a' ∪ range b' := by
    refine glued_isNormal_and_V_inter ?_ ?_ ?_ hH'_U hH'_V
    · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ha'_V i
      · exact hb'_V i
    · refine Subset.antisymm ?_ ?_
      · intro x ⟨hx1, hxC0⟩
        by_contra hnot
        exact Set.disjoint_left.mp hCollar_disj
          (hC0_diff_W ⟨hxC0, hW_eq_ab'.symm ▸ hnot⟩) (by rw [hH'_U]; exact .inl hx1)
      · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨H₁.V_subset_U (ha'_V i), hW_sub_C0 (hW_eq_ab'.symm ▸ .inl ⟨i, rfl⟩)⟩
        · exact ⟨H₁.V_subset_U (hb'_V i), hW_sub_C0 (hW_eq_ab'.symm ▸ .inr ⟨i, rfl⟩)⟩
    · intro x ⟨hxL, hxC0⟩
      by_contra hnot
      exact Set.disjoint_left.mp hCollar_disj
        (hC0_diff_W ⟨hxC0, hW_eq_ab'.symm ▸ hnot⟩) (by rw [hH'_U]; exact .inr hxL)
  have ha'_inj : Function.Injective a' :=
    fun i j hij => ha_inj (by
      have h := congrArg f_unp hij
      rwa [hfg_unp_inv (ha_K i), hfg_unp_inv (ha_K j)] at h)
  have hb'_inj : Function.Injective b' :=
    fun i j hij => hb_inj_fn (by
      have h := congrArg f_unp hij
      rwa [hfg_unp_inv (hb_K i), hfg_unp_inv (hb_K j)] at h)
  have hab'_ne : ∀ i j : Fin φ, a' i ≠ b' j :=
    fun i j hij => hab_ne i j (by
      have h := congrArg f_unp hij
      rwa [hfg_unp_inv (ha_K i), hfg_unp_inv (hb_K j)] at h)
  have hab'_disj : Disjoint (range a') (range b') := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact hab'_ne i j hj.symm
  have hNodup_ab' : (List.ofFn a' ++ List.ofFn b').Nodup := by
    refine List.nodup_append'.mpr ⟨List.nodup_ofFn.mpr ha'_inj, List.nodup_ofFn.mpr hb'_inj, ?_⟩
    intro x hx₁ hx₂
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx₁
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hx₂
    exact hab'_ne i j hj.symm
  have hCard_C0 : (H'.V ∩ C_XII 0).ncard = 2 * φ := by
    rw [hNorm_C0_and_V.2,
      Set.ncard_union_eq hab'_disj (Set.finite_range a') (Set.finite_range b'),
      Set.ncard_range_of_injective ha'_inj, Set.ncard_range_of_injective hb'_inj,
      Nat.card_fin, two_mul]
  have hOrder_C0 : GM12.IsListedInOrderOn (C_XII 0) (List.ofFn a' ++ List.ofFn b') := by
    refine ⟨f_C0, t_model, ht_model_mono,
      fun k hk => ht_model_bd k (by simp at hk; omega), fun k hk => ?_⟩
    by_cases hkφ : k < φ
    · rw [List.getElem_append_left (by simp [hkφ])]
      simp only [List.getElem_ofFn]
      rw [ha'_mobBd ⟨k, hkφ⟩]
      exact hf_C0_W (w_a ⟨k, hkφ⟩) (.inl ⟨⟨k, hkφ⟩, rfl⟩)
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      let j : Fin φ := ⟨k - φ, by simp at hk; omega⟩
      have hk_eq : k = φ + j.val := by dsimp [j]; omega
      change (f_C0 (Circle.exp (t_model k))).val = b' j
      rw [hk_eq, hb'_mobBd j]
      exact hf_C0_W (w_b j) (.inr ⟨j, rfl⟩)
  have hP₂_XII_cl : IsClosed P₂_XII := by
    have : CompactSpace ↥P₂_XII := hSplit_XII.1.manifold₂.1
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  have hH₁_P₂_XII : H₁.U ∩ P₂_XII ⊆ ⋃ i : Fin φ, ({a' i, b' i} : Set S') := by
    intro x ⟨hx1, hx2⟩
    have hx_inter : x ∈ P₁_XII ∩ P₂_XII := ⟨hS₁_sub_P₁ (hH₁_sub_S₁ hx1), hx2⟩
    rw [hSplit_XII.1.inter] at hx_inter
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx_inter
    fin_cases j
    have hx_ab' : x ∈ range a' ∪ range b' := by
      have h : x ∈ H'.V ∩ C_XII 0 := ⟨hNorm_C0_and_V.1 ⟨hxj, by rw [hH'_U]; exact .inl hx1⟩, hxj⟩
      rwa [hNorm_C0_and_V.2] at h
    rcases hx_ab' with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact mem_iUnion.mpr ⟨i, .inl rfl⟩
    · exact mem_iUnion.mpr ⟨i, .inr rfl⟩
  obtain ⟨hH_path_sub_P₂, hInter_P₂_U⟩ :=
    glued_interSet_paths_eq hP₂_XII_cl
      (fun i => hL_sub_P₂ (u_pt i) (htop_upt i ▸ .inl ⟨i, rfl⟩) (hbot_upt i ▸ .inr ⟨i, rfl⟩))
      hH₁_P₂_XII hH'_V hH'_E hH_path
  -- Truncated tangle `T₁` and induced tangle `T'`.
  let T₁ := GM10.truncation T φ
  have hResp_T₁ : IsRespectfulDrawingTangle H φ T₁ :=
    isRespectfulDrawingTangle_truncation hResp_H (by omega) hφ_le
  have hCtrl_T₁ : IsControllingTangle G H η θ_star φ T_star T₁ :=
    isControllingTangle_truncation hSpan.isControlling (by omega) hφ_le
  have hι_XII_C0 : ι_XII '' ((↑) ⁻¹' (H'.V ∩ C_XII 0)) = range a ∪ range b := by
    rw [hNorm_C0_and_V.2]
    ext y
    constructor
    · rintro ⟨⟨x, hxP₁⟩, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      · rw [hι_XII_g (a i) (ha_K i) hxP₁]; exact .inl ⟨i, rfl⟩
      · rw [hι_XII_g (b i) (hb_K i) hxP₁]; exact .inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · have hxP₁ : a' i ∈ P₁_XII := hS₁_sub_P₁ (hH₁_sub_S₁ (H₁.V_subset_U (ha'_V i)))
        exact ⟨⟨a' i, hxP₁⟩, .inl ⟨i, rfl⟩, hι_XII_g (a i) (ha_K i) hxP₁⟩
      · have hxP₁ : b' i ∈ P₁_XII := hS₁_sub_P₁ (hH₁_sub_S₁ (H₁.V_subset_U (hb'_V i)))
        exact ⟨⟨b' i, hxP₁⟩, .inr ⟨i, rfl⟩, hι_XII_g (b i) (hb_K i) hxP₁⟩
  have hFree_T₁ : ∀ X ⊆ ι_XII '' ((↑) ⁻¹' (H'.V ∩ C_XII 0)),
      X.ncard ≤ φ → IsFreeSet H.toHypergraph T₁ φ X := by
    intro X hX_sub hX_card
    rw [hι_XII_C0] at hX_sub
    exact theorem_3_3_claim_2 hT hFree_ab hX_sub hX_card
  have hResp_T' : (PaintingOrDrawing.drawing H').IsRespectful φ
      (GM12.inducedAcross ι_XII H' H φ T₁) :=
    PaperLib.GraphMinor.GM12.theorem_5_2_proof.{w} C_XII P₁_XII P₂_XII ι_XII D_XII H' H φ T₁ H_path
        a' b'
      (le_trans (by norm_num) hφ) hS' hConn' hSplit_XII hCap_XII hNorm_C0_and_V.1 hCard_C0
          hNodup_ab' hOrder_C0
      hNorm_C0_and_V.2.symm
      (fun i => ⟨(hH_path i).2.1, hH_path_sub_P₂ i⟩)
      hH_path_disj hInter_P₂_U hResp_T₁.2.1 hResp_T₁.2.2 hFree_T₁
  have hη'_v : ∀ v ∈ H.V, η'.vMap (g_unp v) = η.vMap v := by
    intro v hv
    rw [hvm_H₁ (g_unp v) (by rw [hH₁_V]; exact ⟨v, hv, rfl⟩)]
    change η.vMap (f_unp (g_unp v)) = η.vMap v
    rw [hfg_unp_inv (hHU (H.V_subset_U hv))]
  have hη'_e : ∀ e ∈ H.E, η'.eMap (g_unp '' e) = η.eMap e := by
    intro e he
    have he₁ : g_unp '' e ∈ H₁.E := by
      rw [liftDrawingOn_E hK_comp hg_unp_cont hf_unp_cont' hfg_unp_inv H hHU]
      exact ⟨e, he, rfl⟩
    rw [hem_H₁ (g_unp '' e) he₁]
    change η.eMap (f_unp '' (g_unp '' e)) = η.eMap e
    have he_sub : e ⊆ K := fun x hx => hHU (he.2.1 hx).1
    rw [hfg_unp_inv.image_image' he_sub]
  obtain ⟨hT', hCtrl_T'⟩ :=
    isTangle_and_isControlling_inducedAcross hK_comp hg_unp_cont hf_unp_cont' hfg_unp_inv
      hHU η η' hSub_H₁ hU_P₁_XII hV_P₁_XII hι_XII_g hη'_v hη'_e hCtrl_T₁
  refine ⟨S', inferInstance, inferInstance, hCrosscap, H', η',
    GM12.inducedAcross ι_XII H' H φ T₁, ?_⟩
  exact
    { isSurface := IsClosedSurface.isSurface hS'
      isConnected := hConn'
      bd_empty := eq_empty_iff_forall_notMem.mpr fun x hx => hx (hS'.2.2 x)
      isRigid := hRigid_H'
      isRespectful := ⟨h2Cell_H', hT', hResp_T'⟩
      isControlling := hCtrl_T' }

end PaperLib.GraphMinor.GM15
