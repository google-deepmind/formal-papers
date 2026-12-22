/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3HandlePart2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Disc
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3SpanGlue
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Cap
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.EdgeLens
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ForestRegions
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S5Final

/-!
Part 3 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Handle`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3HandlePart2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14
universe u v w

/-- **Graph Minors XV, (3.5)** (pages 123–124):
Adding a handle between two distinct regions `Λ₁, Λ₂` along `φ` disjoint `η(H)`-paths `P_i` yields
a `Σ'`-span `(H', η', T')` of order `φ`. -/
theorem theorem_3_5_proof :
    GM15Theorem35Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ φ T_star T Λ₁ Λ₂ P a b
    hSpan hΛ₁ hΛ₂ hne hOArc₁ hOArc₂ hCirc₁ _hCirc₂ hNo_common_region h_lines
    hφ hφ_le hNodup_a hNodup_b hOrder_a hOrder_b hab_mem hP_paths hP_disj hFree_a hFree_b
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
  have hΛ₁_open : IsOpen Λ₁ := GM11.region_isOpen hΛ₁
  have hΛ₂_open : IsOpen Λ₂ := GM11.region_isOpen hΛ₂
  have hΛ₁_disc : IsOpenDisc Λ₁ := hResp_H.1.2 Λ₁ hΛ₁
  have hΛ₂_disc : IsOpenDisc Λ₂ := hResp_H.1.2 Λ₂ hΛ₂
  obtain ⟨hout₁, hCD₁, hdiscBd₁, _, _⟩ :=
    isClosedDisc_closure_of_region_tangle hS hResp_H hθ hΛ₁ hOArc₁
  obtain ⟨hout₂, hCD₂, hdiscBd₂, _, _⟩ :=
    isClosedDisc_closure_of_region_tangle hS hResp_H hθ hΛ₂ hOArc₂
  have hd : Disjoint (closure Λ₁) (closure Λ₂) :=
    disjoint_closure_of_no_common_region hS hΛ₁ hΛ₂ hne hOArc₁ hOArc₂
      ⟨a ⟨0, by omega⟩, (hab_mem ⟨0, by omega⟩).1⟩ hNo_common_region
  obtain ⟨_, hSubBd₁_U, _⟩ := interSet_subBd_isCircuit_and_U_eq hS hΛ₁ hOArc₁
  obtain ⟨_, hSubBd₂_U, _⟩ := interSet_subBd_isCircuit_and_U_eq hS hΛ₂ hOArc₂
  have hSubBd_sub_U : ∀ {Λ : Set S}, (H.interSet (subBd Λ)).U = subBd Λ → subBd Λ ⊆ H.U := by
    intro Λ hU_eq
    have hcl : IsClosed (subBd Λ) := isClosed_closure.inter isClosed_closure
    rw [← hU_eq, (H.interSet (subBd Λ)).U_eq,
      interSet_V_of_isClosed H hcl, interSet_E]
    exact union_subset (inter_subset_left.trans H.V_subset_U)
      (iUnion₂_subset fun e he => H.closure_subset_U he.1)
  have hSubBd₁_sub_U : subBd Λ₁ ⊆ H.U := hSubBd_sub_U hSubBd₁_U
  have hSubBd₂_sub_U : subBd Λ₂ ⊆ H.U := hSubBd_sub_U hSubBd₂_U
  let K : Set S := univ \ (Λ₁ ∪ Λ₂)
  have hK_cl : IsClosed K := isClosed_univ.sdiff (hΛ₁_open.union hΛ₂_open)
  have hK_comp : IsCompact K := hK_cl.isCompact
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  have : CompactSpace ClosedCylinder :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  have hHU : H.U ⊆ K := fun y hy =>
    ⟨mem_univ y, fun h => h.elim (fun h1 => GM11.region_subset hΛ₁ h1 hy)
      (fun h2 => GM11.region_subset hΛ₂ h2 hy)⟩
  -- Align the circle parametrizations of `subBd Λ₁` and `subBd Λ₂`.
  obtain ⟨f₁, t₁, ht₁_mono, ht₁_bd, ht₁_val⟩ := hOrder_a
  obtain ⟨f₂, t₂, ht₂_mono, ht₂_bd, ht₂_val⟩ := hOrder_b
  have ht₁_bd' : ∀ i < φ, t₁ i < t₁ 0 + 2 * Real.pi := fun i hi => ht₁_bd i (by simp [hi])
  have ht₂_bd' : ∀ i < φ, t₂ i < t₂ 0 + 2 * Real.pi := fun i hi => ht₂_bd i (by simp [hi])
  obtain ⟨h_circ, hh_circ⟩ :=
    exists_circle_homeo_matching_angles φ (by omega) t₂ t₁ ht₂_mono ht₁_mono ht₂_bd' ht₁_bd'
  let g₁ : Circle ≃ₜ ↥(subBd Λ₁) := f₁
  let g₂ : Circle ≃ₜ ↥(subBd Λ₂) := h_circ.symm.trans f₂
  let w : Fin φ → Circle := fun i => Circle.exp (t₁ i.val)
  have hg₁_w : ∀ i : Fin φ, (g₁ (w i)).val = a i :=
    fun i => by simpa using ht₁_val i.val (by simp)
  have hg₂_w : ∀ i : Fin φ, (g₂ (w i)).val = b i := by
    intro i
    have h1 : h_circ.symm (w i) = Circle.exp (t₂ i.val) :=
      h_circ.symm_apply_eq.mpr (hh_circ i.val i.isLt).symm
    change (f₂ (h_circ.symm (w i))).val = b i
    rw [h1]
    simpa using ht₂_val i.val (by simp)
  have ha_inj : Function.Injective a := List.nodup_ofFn.mp hNodup_a
  have hb_inj_fn : Function.Injective b := List.nodup_ofFn.mp hNodup_b
  have hw_inj : Function.Injective w :=
    fun i j hij => ha_inj (by rw [← hg₁_w i, ← hg₁_w j, hij])
  -- Construct the glued surface `S'`.
  let b_glue := handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂
  have hb_inj := injective_handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂
  have hb_cont := continuous_handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂
  have hb_range := range_handleGlueMap hS hΛ₁_open hΛ₂_open hOArc₁ hOArc₂ hout₁ hout₂ hd g₁ g₂
  let S' := GluedSpace hb_inj
  have : T2Space S' := GluedSpace.t2Space (isClosed_bd ↥ClosedCylinder) hb_cont hb_inj
  obtain ⟨hS', hConn', hHandle, _, _, hU_S12_eq, _, _⟩ :=
    isClosedSurface_of_handle_glue hS hΛ₁_disc hΛ₂_disc hd hOArc₁ hOArc₂ hout₁ hout₂
      hb_cont hb_inj hb_range
  let S₁ : Set S' := range (GluedSpace.inl hb_inj)
  let S₂ : Set S' := range (GluedSpace.inr hb_inj)
  have hinl_emb : IsClosedEmbedding (GluedSpace.inl hb_inj) :=
    (GluedSpace.continuous_inl hb_inj).isClosedEmbedding (GluedSpace.inl_injective hb_inj)
  have hinr_emb : IsClosedEmbedding (GluedSpace.inr hb_inj) :=
    (GluedSpace.continuous_inr hb_inj).isClosedEmbedding (GluedSpace.inr_injective hb_inj)
  have hS₁_cl : IsClosed S₁ := hinl_emb.isClosed_range
  have hS₂_cl : IsClosed S₂ := hinr_emb.isClosed_range
  -- Unpinched split on `S'`.
  obtain ⟨C_unp, ι_unp, _, _, _, hSplit_unp, hC_unp_0, hC_unp_1, _, hι_unp_inl⟩ :=
    isCappedSplit_handle_unpinched hS hΛ₁_open hΛ₂_open hΛ₁_disc hΛ₂_disc hd
      hOArc₁ hOArc₂ hout₁ hout₂ g₁ g₂ hb_inj
  have hS12_inter : S₁ ∩ S₂ = C_unp 0 ∪ C_unp 1 := by
    rw [hSplit_unp.inter]
    ext x
    simp [Fin.exists_fin_two]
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
      ext ⟨y, hy⟩
      exact hg_unp_mem y hy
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
  have hgf_unp_inv : Set.LeftInvOn g_unp f_unp S₁ := by
    rintro _ ⟨y, rfl⟩
    rw [hf_unp_inl y, hg_unp_mem y.val y.property]
  have hg_unp_K : g_unp '' K = S₁ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hg_unp_mem y hy]
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨y, hy, hg_unp_mem y hy⟩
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
  -- Radial lines `L i` and endpoints `a' i, b' i`.
  have m1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  have m2 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  let a' : Fin φ → S' := fun i => g_unp (a i)
  let b' : Fin φ → S' := fun i => g_unp (b i)
  let L : Fin φ → Set S' := fun i => GluedSpace.inr hb_inj '' {p : ClosedCylinder | p.val.2 = w i}
  have ha_K : ∀ i, a i ∈ K := fun i => hHU (H.V_subset_U (hab_mem i).1.1)
  have hb_K : ∀ i, b i ∈ K := fun i => hHU (H.V_subset_U (hab_mem i).2.1)
  have ha'_V : ∀ i, a' i ∈ H₁.V := fun i => by rw [hH₁_V]; exact ⟨a i, (hab_mem i).1.1, rfl⟩
  have hb'_V : ∀ i, b' i ∈ H₁.V := fun i => by rw [hH₁_V]; exact ⟨b i, (hab_mem i).2.1, rfl⟩
  have ha'_inr : ∀ i, a' i = GluedSpace.inr hb_inj (cylEnd 1 m1 (w i)) := by
    intro i
    have hbd1 : cylEnd 1 m1 (w i) ∈ bd ↥ClosedCylinder := by
      rw [bd_cylinder]; exact .inl ⟨w i, rfl⟩
    have hb1 : b_glue ⟨cylEnd 1 m1 (w i), hbd1⟩ = ⟨a i, ha_K i⟩ := by
      apply Subtype.ext
      change (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂ ⟨cylEnd 1 m1 (w i), hbd1⟩).val = a i
      rw [handleGlueMap_cylEnd_one]
      exact hg₁_w i
    dsimp [a']
    rw [hg_unp_mem (a i) (ha_K i), ← hb1]
    exact (GluedSpace.inl_eq_inr hb_inj).mpr ⟨hbd1, rfl⟩
  have hb'_inr : ∀ i, b' i = GluedSpace.inr hb_inj (cylEnd 2 m2 (w i)) := by
    intro i
    have hbd2 : cylEnd 2 m2 (w i) ∈ bd ↥ClosedCylinder := by
      rw [bd_cylinder]; exact .inr ⟨w i, rfl⟩
    have hb2 : b_glue ⟨cylEnd 2 m2 (w i), hbd2⟩ = ⟨b i, hb_K i⟩ := by
      apply Subtype.ext
      change (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂ ⟨cylEnd 2 m2 (w i), hbd2⟩).val = b i
      rw [handleGlueMap_cylEnd_two]
      exact hg₂_w i
    dsimp [b']
    rw [hg_unp_mem (b i) (hb_K i), ← hb2]
    exact (GluedSpace.inl_eq_inr hb_inj).mpr ⟨hbd2, rfl⟩
  have hL_line : ∀ i, IsLineWithEnds (L i) (a' i) (b' i) := by
    intro i
    rw [ha'_inr i, hb'_inr i]
    obtain ⟨f, h0, h1⟩ := isLineWithEnds_cylRadial (w i)
    exact ⟨f.trans (hinr_emb.isEmbedding.homeomorphImage {p : ClosedCylinder | p.val.2 = w i}),
      congrArg (GluedSpace.inr hb_inj) h0, congrArg (GluedSpace.inr hb_inj) h1⟩
  have hL_disj : Pairwise (fun i j => Disjoint (L i) (L j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    have hpq := GluedSpace.inr_injective hb_inj heq
    subst hpq
    exact hij (hw_inj (hp.symm.trans hq))
  have hL_S₁ : ∀ i, L i ∩ S₁ = {a' i, b' i} := by
    intro i
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, ⟨y, hy_eq⟩⟩
      obtain ⟨hp_bd, _⟩ := (GluedSpace.inl_eq_inr hb_inj).mp hy_eq
      rcases handleGlueMap_fst_eq_one_or_two ⟨p, hp_bd⟩ with hr1 | hr2
      · left
        rw [ha'_inr i]
        exact congrArg (GluedSpace.inr hb_inj) (Subtype.ext (Prod.ext hr1 hp))
      · right
        rw [hb'_inr i]
        exact congrArg (GluedSpace.inr hb_inj) (Subtype.ext (Prod.ext hr2 hp))
    · rintro (rfl | rfl)
      · exact ⟨by rw [ha'_inr i]; exact ⟨cylEnd 1 m1 (w i), rfl, rfl⟩,
          hH₁_sub_S₁ (H₁.V_subset_U (ha'_V i))⟩
      · exact ⟨by rw [hb'_inr i]; exact ⟨cylEnd 2 m2 (w i), rfl, rfl⟩,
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
  have hinr_cylEnd_one : ∀ z : Circle,
      GluedSpace.inr hb_inj (cylEnd 1 m1 z) = g_unp (g₁ z).val := by
    intro z
    have hbd1 : cylEnd 1 m1 z ∈ bd ↥ClosedCylinder := by
      rw [bd_cylinder]; exact .inl ⟨z, rfl⟩
    have hzK : (g₁ z).val ∈ K := hHU (hSubBd₁_sub_U (g₁ z).property)
    have hb1 : b_glue ⟨cylEnd 1 m1 z, hbd1⟩ = ⟨(g₁ z).val, hzK⟩ :=
      Subtype.ext (handleGlueMap_cylEnd_one hΛ₁_open hΛ₂_open hd g₁ g₂ z)
    rw [hg_unp_mem (g₁ z).val hzK, ← hb1]
    exact ((GluedSpace.inl_eq_inr hb_inj).mpr ⟨hbd1, rfl⟩).symm
  have hinr_cylEnd_two : ∀ z : Circle,
      GluedSpace.inr hb_inj (cylEnd 2 m2 z) = g_unp (g₂ z).val := by
    intro z
    have hbd2 : cylEnd 2 m2 z ∈ bd ↥ClosedCylinder := by
      rw [bd_cylinder]; exact .inr ⟨z, rfl⟩
    have hzK : (g₂ z).val ∈ K := hHU (hSubBd₂_sub_U (g₂ z).property)
    have hb2 : b_glue ⟨cylEnd 2 m2 z, hbd2⟩ = ⟨(g₂ z).val, hzK⟩ :=
      Subtype.ext (handleGlueMap_cylEnd_two hΛ₁_open hΛ₂_open hd g₁ g₂ z)
    rw [hg_unp_mem (g₂ z).val hzK, ← hb2]
    exact ((GluedSpace.inl_eq_inr hb_inj).mpr ⟨hbd2, rfl⟩).symm
  have hC_unp_0_sub_H₁ : C_unp 0 ⊆ H₁.U := by
    rw [hC_unp_0]
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [hinr_cylEnd_one z, hH₁_U]
    exact mem_image_of_mem g_unp (hSubBd₁_sub_U (g₁ z).property)
  have hC_unp_1_sub_H₁ : C_unp 1 ⊆ H₁.U := by
    rw [hC_unp_1]
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [hinr_cylEnd_two z, hH₁_U]
    exact mem_image_of_mem g_unp (hSubBd₂_sub_U (g₂ z).property)
  have hS12_sub_U : S₁ ∩ S₂ ⊆ H'.U := by
    rw [hS12_inter, hH'_U]
    exact (union_subset hC_unp_0_sub_H₁ hC_unp_1_sub_H₁).trans subset_union_left
  let X_unp : Set S' := range a' ∪ range b'
  have ha'_C0 : ∀ i, a' i ∈ C_unp 0 := by
    intro i
    rw [ha'_inr i, hC_unp_0]
    exact ⟨cylEnd 1 m1 (w i), ⟨w i, rfl⟩, rfl⟩
  have hb'_C1 : ∀ i, b' i ∈ C_unp 1 := by
    intro i
    rw [hb'_inr i, hC_unp_1]
    exact ⟨cylEnd 2 m2 (w i), ⟨w i, rfl⟩, rfl⟩
  have hX_unp_sub : X_unp ⊆ H'.V ∩ (S₁ ∩ S₂) := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨hSub_H₁.1 (ha'_V i), hS12_inter.symm ▸ Or.inl (ha'_C0 i)⟩
    · exact ⟨hSub_H₁.1 (hb'_V i), hS12_inter.symm ▸ Or.inr (hb'_C1 i)⟩
  have hι_unp_X : ι_unp '' ((↑) ⁻¹' X_unp) = range a ∪ range b := by
    ext y
    constructor
    · rintro ⟨⟨x, hxS₁⟩, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      · rw [hι_unp_g (a i) (ha_K i) hxS₁]
        exact .inl ⟨i, rfl⟩
      · rw [hι_unp_g (b i) (hb_K i) hxS₁]
        exact .inr ⟨i, rfl⟩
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
    refine theorem_3_2_proof C_unp S₁ S₂ ι_unp ![Λ₁, Λ₂] H' H X_unp
      hSplit_unp hCap_unp hS12_sub_U hX_unp_sub ?_ ?_ ?_ ?_
    · -- Condition (i): no region `r ⊆ S₁` of `H'` meets both `C_unp 0` and `C_unp 1`.
      intro r hr hr_S₁ i j hi hj
      by_contra hij
      have hne_r := GM11.region_nonempty hr
      obtain ⟨x₀, hx₀⟩ := hne_r
      have hfr_disj : Disjoint (f_unp '' r) H.U := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨x, hxr, rfl⟩ hyU
        have hx_S₁ : x ∈ S₁ := hr_S₁ hxr
        have hx_H₁U : x ∈ H₁.U := by
          rw [← hgf_unp_inv hx_S₁, hH₁_U]
          exact mem_image_of_mem g_unp hyU
        exact GM11.region_subset hr hxr (by rw [hH'_U]; exact .inl hx_H₁U)
      have hx₀_not_U : f_unp x₀ ∉ H.U :=
        Set.disjoint_left.mp hfr_disj (mem_image_of_mem f_unp hx₀)
      obtain ⟨r₀, hr₀, hx₀_r₀⟩ := GM11.exists_region_of_notMem hx₀_not_U
      have hfr_conn : IsPreconnected (f_unp '' r) :=
        (GM11.region_isPreconnected hr).image f_unp (hf_unp_cont.mono hr_S₁)
      have hfr_sub : f_unp '' r ⊆ r₀ :=
        GM11.subset_region hr₀ hfr_conn hfr_disj (mem_image_of_mem f_unp hx₀) hx₀_r₀
      have hcl_r_S₁ : closure r ⊆ S₁ := hS₁_cl.closure_subset_iff.mpr hr_S₁
      have hcl_sub : f_unp '' closure r ⊆ closure r₀ :=
        ((hf_unp_cont.mono hcl_r_S₁).image_closure).trans (closure_mono hfr_sub)
      have hC0_bd : ∀ w ∈ closure r ∩ C_unp 0, f_unp w ∈ closure r₀ ∩ subBd Λ₁ := by
        rintro w ⟨hw_cl, hw_C0⟩
        rw [hC_unp_0] at hw_C0
        obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hw_C0
        have hfg : f_unp (GluedSpace.inr hb_inj (cylEnd 1 m1 z)) = (g₁ z).val := by
          rw [hinr_cylEnd_one z, hfg_unp_inv (hHU (hSubBd₁_sub_U (g₁ z).property))]
        exact ⟨hcl_sub (mem_image_of_mem f_unp hw_cl), hfg ▸ (g₁ z).property⟩
      have hC1_bd : ∀ w ∈ closure r ∩ C_unp 1, f_unp w ∈ closure r₀ ∩ subBd Λ₂ := by
        rintro w ⟨hw_cl, hw_C1⟩
        rw [hC_unp_1] at hw_C1
        obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hw_C1
        have hfg : f_unp (GluedSpace.inr hb_inj (cylEnd 2 m2 z)) = (g₂ z).val := by
          rw [hinr_cylEnd_two z, hfg_unp_inv (hHU (hSubBd₂_sub_U (g₂ z).property))]
        exact ⟨hcl_sub (mem_image_of_mem f_unp hw_cl), hfg ▸ (g₂ z).property⟩
      have h01 : (closure r ∩ C_unp 0).Nonempty ∧ (closure r ∩ C_unp 1).Nonempty := by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact ⟨hi, hj⟩
        · exact ⟨hj, hi⟩
        · exact (hij rfl).elim
      obtain ⟨w₀, hw₀⟩ := h01.1
      obtain ⟨w₁, hw₁⟩ := h01.2
      have hne1 : (closure r₀ ∩ (H.V ∩ subBd Λ₁)).Nonempty :=
        closure_region_inter_V_subBd_nonempty_of_inter_subBd_nonempty hS hr₀ hΛ₁ hOArc₁
          ⟨f_unp w₀, hC0_bd w₀ hw₀⟩
      have hne2 : (closure r₀ ∩ (H.V ∩ subBd Λ₂)).Nonempty :=
        closure_region_inter_V_subBd_nonempty_of_inter_subBd_nonempty hS hr₀ hΛ₂ hOArc₂
          ⟨f_unp w₁, hC1_bd w₁ hw₁⟩
      obtain ⟨z₂, hz₂_cl, hz₂_V⟩ := hne2
      exact Set.disjoint_left.mp (hNo_common_region r₀ hr₀ hne1) hz₂_cl hz₂_V
    · -- Condition (ii): dials in `S` via `theorem_3_5_claim_1`.
      intro F hF hFU hFV
      rw [hι_unp_X]
      have ha_sub : range a ⊆ H.V ∩ subBd Λ₁ := by rintro _ ⟨i, rfl⟩; exact (hab_mem i).1
      have hb_sub : range b ⊆ H.V ∩ subBd Λ₂ := by rintro _ ⟨i, rfl⟩; exact (hab_mem i).2
      have ha_card : 2 < (range a).ncard := by
        rw [Set.ncard_range_of_injective ha_inj, Nat.card_fin]; omega
      have hb_card : 2 < (range b).ncard := by
        rw [Set.ncard_range_of_injective hb_inj_fn, Nat.card_fin]; omega
      exact theorem_3_5_claim_1 hS hRigid_H hT hθ hΛ₁ hΛ₂ hOArc₁ hOArc₂ hNo_common_region
        ha_sub hb_sub ha_card hb_card hFree_a hFree_b hF hFU hFV
    -- Condition (iii): dials in `S₂` via `exists_striped_disc_in_S₂` and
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
        exists_striped_disc_in_S₂ hS hΛ₁_open hΛ₂_open hd g₁ g₂ hb_inj hw_inj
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
    -- Condition (iv): open disc in `S₂` via `exists_striped_disc_in_S₂` and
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
        exists_striped_disc_in_S₂ hS hΛ₁_open hΛ₂_open hd g₁ g₂ hb_inj hw_inj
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
        have hC0_cl : IsClosed (C_unp 0) := by
          obtain ⟨γ⟩ := hSplit_unp.isOArc 0
          have hEq : C_unp 0 = range (fun z : Circle => (γ z).val) := by
            ext x
            exact ⟨fun hx => ⟨γ.symm ⟨x, hx⟩, by simp⟩, fun ⟨z, hz⟩ => hz ▸ (γ z).property⟩
          rw [hEq]
          exact (isCompact_range (continuous_subtypeVal.comp γ.continuous)).isClosed
        have hC1_cl : IsClosed (C_unp 1) := by
          obtain ⟨γ⟩ := hSplit_unp.isOArc 1
          have hEq : C_unp 1 = range (fun z : Circle => (γ z).val) := by
            ext x
            exact ⟨fun hx => ⟨γ.symm ⟨x, hx⟩, by simp⟩, fun ⟨z, hz⟩ => hz ▸ (γ z).property⟩
          rw [hEq]
          exact (isCompact_range (continuous_subtypeVal.comp γ.continuous)).isClosed
        have hC01_disj : Disjoint (C_unp 0) (C_unp 1) :=
          hSplit_unp.disjoint 0 1 (by decide)
        have hPU_conn : IsPreconnected P.U := by
          have hEq : P.U = range (fun s : unitInterval => (ψ_P s).val) := by
            ext x
            exact ⟨fun hx => ⟨ψ_P.symm ⟨x, hx⟩, by simp⟩, fun ⟨s, hs⟩ => hs ▸ (ψ_P s).property⟩
          rw [hEq]
          exact isPreconnected_range (continuous_subtypeVal.comp ψ_P.continuous)
        have hPU_sub_01 : P.U ⊆ C_unp 0 ∪ C_unp 1 := hS12_inter ▸ hPU_inter
        obtain ⟨z, hzPU, hz0, hz1⟩ :=
          hPU_conn (C_unp 0)ᶜ (C_unp 1)ᶜ hC0_cl.isOpen_compl hC1_cl.isOpen_compl
            (fun x hx => by
              rcases hPU_sub_01 hx with hx0 | hx1
              · exact .inr (Set.disjoint_left.mp hC01_disj hx0)
              · exact .inl (Set.disjoint_right.mp hC01_disj hx1))
            ⟨b' j.val, P.V_subset_U hb_j, Set.disjoint_right.mp hC01_disj (hb'_C1 j.val)⟩
            ⟨a' j.val, P.V_subset_U ha_j, Set.disjoint_left.mp hC01_disj (ha'_C0 j.val)⟩
        rcases hPU_sub_01 hzPU with hz_in0 | hz_in1
        · exact hz0 hz_in0
        · exact hz1 hz_in1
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
  -- Pinched handle split and `GM12Theorem51Statement`.
  let W_pts : Set Circle := range w
  have hW_cl : IsClosed W_pts := (Set.finite_range w).isClosed
  have hW_ne : W_pts.Nonempty := ⟨w ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  let CollarInt : Set S' :=
    GluedSpace.inr hb_inj '' {q : ClosedCylinder | 1 < q.val.1 ∧ q.val.1 < 2 ∧ q.val.2 ∉ W_pts}
  obtain ⟨C_XII, P₁_XII, P₂_XII, ι_XII, D_XII, f_XII, hSplit_XII, hS₁_sub_P₁,
    hf_XII_inl, hι_XII_eq, hι_XII_emb, hD0_sub, hD1_sub, hcl_D0_sub, hcl_D1_sub,
    hP₁_diff_S₁, hW1_sub_C0, hC0_diff_W1, hW2_sub_C1, hC1_diff_W2, hW_sub_P₂,
    hf_XII_C0, hf_XII_C1, hf_XII_P₁, hf_XII_mem_S₁⟩ :=
    exists_pinched_handleSplit hS hΛ₁_open hΛ₂_open hΛ₁_disc hΛ₂_disc hCD₁ hCD₂
      hdiscBd₁ hdiscBd₂ hd hOArc₁ hOArc₂ hout₁ hout₂ g₁ g₂ hb_inj hW_cl hW_ne
  have hCollar_disj : Disjoint CollarInt H'.U := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨q, ⟨hq1, hq2, hqW⟩, rfl⟩ hxU
    rw [hH'_U] at hxU
    rcases hxU with hx1 | hxL
    · obtain ⟨y, hy_eq⟩ := hH₁_sub_S₁ hx1
      obtain ⟨hq_bd, _⟩ := (GluedSpace.inl_eq_inr hb_inj).mp hy_eq
      rcases handleGlueMap_fst_eq_one_or_two ⟨q, hq_bd⟩ with hr1 | hr2 <;> linarith
    · obtain ⟨i, ⟨p, hp, heq⟩⟩ := mem_iUnion.mp hxL
      have hpq := GluedSpace.inr_injective hb_inj heq
      subst hpq
      exact hqW ⟨i, hp.symm⟩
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
  have hW1_eq_a' : GluedSpace.inr hb_inj '' (cylEnd 1 m1 '' W_pts) = range a' := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, ha'_inr i⟩
    · rintro ⟨i, rfl⟩
      rw [ha'_inr i]
      exact ⟨cylEnd 1 m1 (w i), ⟨w i, ⟨i, rfl⟩, rfl⟩, rfl⟩
  have hW2_eq_b' : GluedSpace.inr hb_inj '' (cylEnd 2 m2 '' W_pts) = range b' := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, hb'_inr i⟩
    · rintro ⟨i, rfl⟩
      rw [hb'_inr i]
      exact ⟨cylEnd 2 m2 (w i), ⟨w i, ⟨i, rfl⟩, rfl⟩, rfl⟩
  have hNorm_C0_and_V : H'.IsNormal (C_XII 0) ∧ H'.V ∩ C_XII 0 = range a' := by
    refine glued_isNormal_and_V_inter ?_ ?_ ?_ hH'_U hH'_V
    · rintro _ ⟨i, rfl⟩; exact ha'_V i
    · refine Subset.antisymm ?_ ?_
      · intro x ⟨hx1, hxC0⟩
        by_contra hnot
        exact Set.disjoint_left.mp hCollar_disj
          (hC0_diff_W1 ⟨hxC0, hW1_eq_a'.symm ▸ hnot⟩) (by rw [hH'_U]; exact .inl hx1)
      · rintro _ ⟨i, rfl⟩
        exact ⟨H₁.V_subset_U (ha'_V i), hW1_sub_C0 (hW1_eq_a'.symm ▸ ⟨i, rfl⟩)⟩
    · intro x ⟨hxL, hxC0⟩
      by_contra hnot
      exact Set.disjoint_left.mp hCollar_disj
        (hC0_diff_W1 ⟨hxC0, hW1_eq_a'.symm ▸ hnot⟩) (by rw [hH'_U]; exact .inr hxL)
  have hNorm_C1_and_V : H'.IsNormal (C_XII 1) ∧ H'.V ∩ C_XII 1 = range b' := by
    refine glued_isNormal_and_V_inter ?_ ?_ ?_ hH'_U hH'_V
    · rintro _ ⟨i, rfl⟩; exact hb'_V i
    · refine Subset.antisymm ?_ ?_
      · intro x ⟨hx1, hxC1⟩
        by_contra hnot
        exact Set.disjoint_left.mp hCollar_disj
          (hC1_diff_W2 ⟨hxC1, hW2_eq_b'.symm ▸ hnot⟩) (by rw [hH'_U]; exact .inl hx1)
      · rintro _ ⟨i, rfl⟩
        exact ⟨H₁.V_subset_U (hb'_V i), hW2_sub_C1 (hW2_eq_b'.symm ▸ ⟨i, rfl⟩)⟩
    · intro x ⟨hxL, hxC1⟩
      by_contra hnot
      exact Set.disjoint_left.mp hCollar_disj
        (hC1_diff_W2 ⟨hxC1, hW2_eq_b'.symm ▸ hnot⟩) (by rw [hH'_U]; exact .inr hxL)
  have ha'_inj : Function.Injective a' :=
    fun i j hij => ha_inj (by
      have h := congrArg f_unp hij
      rwa [hfg_unp_inv (ha_K i), hfg_unp_inv (ha_K j)] at h)
  have hb'_inj : Function.Injective b' :=
    fun i j hij => hb_inj_fn (by
      have h := congrArg f_unp hij
      rwa [hfg_unp_inv (hb_K i), hfg_unp_inv (hb_K j)] at h)
  have hCard_C0 : (H'.V ∩ C_XII 0).ncard = φ := by
    rw [hNorm_C0_and_V.2, Set.ncard_range_of_injective ha'_inj, Nat.card_fin]
  have hCard_C1 : (H'.V ∩ C_XII 1).ncard = φ := by
    rw [hNorm_C1_and_V.2, Set.ncard_range_of_injective hb'_inj, Nat.card_fin]
  have hP₂_XII_cl : IsClosed P₂_XII := by
    have : CompactSpace ↥P₂_XII := hSplit_XII.1.manifold₂.1
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  have hH₁_P₂_XII : H₁.U ∩ P₂_XII ⊆ ⋃ i : Fin φ, ({a' i, b' i} : Set S') := by
    intro x ⟨hx1, hx2⟩
    have hx_inter : x ∈ P₁_XII ∩ P₂_XII := ⟨hS₁_sub_P₁ (hH₁_sub_S₁ hx1), hx2⟩
    rw [hSplit_XII.1.inter] at hx_inter
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx_inter
    fin_cases j
    · have hx_a' : x ∈ range a' := by
        have h : x ∈ H'.V ∩ C_XII 0 := ⟨hNorm_C0_and_V.1 ⟨hxj, by rw [hH'_U]; exact .inl hx1⟩, hxj⟩
        rwa [hNorm_C0_and_V.2] at h
      obtain ⟨i, rfl⟩ := hx_a'
      exact mem_iUnion.mpr ⟨i, .inl rfl⟩
    · have hx_b' : x ∈ range b' := by
        have h : x ∈ H'.V ∩ C_XII 1 := ⟨hNorm_C1_and_V.1 ⟨hxj, by rw [hH'_U]; exact .inl hx1⟩, hxj⟩
        rwa [hNorm_C1_and_V.2] at h
      obtain ⟨i, rfl⟩ := hx_b'
      exact mem_iUnion.mpr ⟨i, .inr rfl⟩
  obtain ⟨hH_path_sub_P₂, hInter_P₂_U⟩ :=
    glued_interSet_paths_eq hP₂_XII_cl (fun i => hW_sub_P₂ (w i) ⟨i, rfl⟩)
      hH₁_P₂_XII hH'_V hH'_E hH_path
  -- Line condition for `GM12Theorem51Statement`.
  have hLines_XII : ∀ F : Set S', IsLine F → H'.IsNormal F → F ⊆ P₁_XII →
      (F ∩ C_XII 0).Nonempty → (F ∩ C_XII 1).Nonempty → φ ≤ (F ∩ H'.V).ncard := by
    intro F hF_line hF_norm hF_P₁ hF_C0 hF_C1
    have hf_injOn : InjOn f_XII P₁_XII := by
      intro x₁ hx₁ x₂ hx₂ h
      have hι : ι_XII ⟨x₁, hx₁⟩ = ι_XII ⟨x₂, hx₂⟩ := by
        rw [hι_XII_eq ⟨x₁, hx₁⟩, hι_XII_eq ⟨x₂, hx₂⟩]
        exact h
      exact congrArg Subtype.val (hι_XII_emb.injective hι)
    let F_S : Set S := f_XII '' F
    have hF_S_eq : F_S = ι_XII '' (Subtype.val ⁻¹' F) := by
      ext y
      exact ⟨by rintro ⟨x, hxF, rfl⟩; exact ⟨⟨x, hF_P₁ hxF⟩, hxF, hι_XII_eq ⟨x, hF_P₁ hxF⟩⟩,
        by rintro ⟨⟨x, hxP₁⟩, hxF, rfl⟩; exact ⟨x, hxF, (hι_XII_eq ⟨x, hxP₁⟩).symm⟩⟩
    have hF_S_line : IsLine F_S := by
      obtain ⟨ψ⟩ := hF_line
      let g_F : unitInterval → S := fun s => ι_XII ⟨(ψ s).val, hF_P₁ (ψ s).property⟩
      have hg_F_emb : IsEmbedding g_F :=
        hι_XII_emb.isEmbedding.comp
          ((IsEmbedding.subtypeVal.comp ψ.isEmbedding).codRestrict P₁_XII (fun s => hF_P₁
              (ψ s).property))
      have hg_F_range : range g_F = F_S := by
        rw [hF_S_eq]
        ext y
        constructor
        · rintro ⟨s, rfl⟩
          exact ⟨⟨(ψ s).val, hF_P₁ (ψ s).property⟩, (ψ s).property, rfl⟩
        · rintro ⟨⟨x, hxP₁⟩, hxF, rfl⟩
          exact ⟨ψ.symm ⟨x, hxF⟩, by dsimp [g_F]; rw [ψ.apply_symm_apply]⟩
      exact ⟨hg_F_emb.toHomeomorph.trans (Homeomorph.setCongr hg_F_range)⟩
    have hF_S_sub : F_S ⊆ (closure Λ₁ \ D_XII 0) ∪ K ∪ (closure Λ₂ \ D_XII 1) := by
      rw [← hf_XII_P₁]
      exact image_mono hF_P₁
    have hK₁_cl : IsClosed (closure Λ₁ \ D_XII 0) :=
      isClosed_closure.sdiff (hSplit_XII.1.isOpenDisc 0).1
    have hK₂_cl : IsClosed (closure Λ₂ \ D_XII 1) :=
      isClosed_closure.sdiff (hSplit_XII.1.isOpenDisc 1).1
    have hK₁₂_disj : Disjoint (closure Λ₁ \ D_XII 0) (closure Λ₂ \ D_XII 1) :=
      hd.mono sdiff_subset sdiff_subset
    have hF_S_K₁ : (F_S ∩ (closure Λ₁ \ D_XII 0)).Nonempty := by
      obtain ⟨x, hxF, hxC0⟩ := hF_C0
      refine ⟨f_XII x, mem_image_of_mem f_XII hxF, ?_⟩
      have hbd : f_XII x ∈ subBd (D_XII 0) := hf_XII_C0 ▸ mem_image_of_mem f_XII hxC0
      rw [subBd_eq_frontier, (hSplit_XII.1.isOpenDisc 0).1.frontier_eq] at hbd
      exact ⟨hcl_D0_sub hbd.1, hbd.2⟩
    have hF_S_K₂ : (F_S ∩ (closure Λ₂ \ D_XII 1)).Nonempty := by
      obtain ⟨x, hxF, hxC1⟩ := hF_C1
      refine ⟨f_XII x, mem_image_of_mem f_XII hxF, ?_⟩
      have hbd : f_XII x ∈ subBd (D_XII 1) := hf_XII_C1 ▸ mem_image_of_mem f_XII hxC1
      rw [subBd_eq_frontier, (hSplit_XII.1.isOpenDisc 1).1.frontier_eq] at hbd
      exact ⟨hcl_D1_sub hbd.1, hbd.2⟩
    obtain ⟨F₀, hF₀_sub_FS, hF₀_line, hF₀_K, hF₀_1, hF₀_2⟩ :=
      exists_subline_of_closed_cover hK₁_cl hK_cl hK₂_cl hK₁₂_disj hF_S_line
        hF_S_sub hF_S_K₁ hF_S_K₂
    have hK₁_inter : (closure Λ₁ \ D_XII 0) ∩ K ⊆ subBd Λ₁ := by
      rintro y ⟨⟨hy_cl, _⟩, _, hy_not⟩
      rw [subBd_eq_frontier, hΛ₁_open.frontier_eq]
      exact ⟨hy_cl, fun h => hy_not (.inl h)⟩
    have hK₂_inter : (closure Λ₂ \ D_XII 1) ∩ K ⊆ subBd Λ₂ := by
      rintro y ⟨⟨hy_cl, _⟩, _, hy_not⟩
      rw [subBd_eq_frontier, hΛ₂_open.frontier_eq]
      exact ⟨hy_cl, fun h => hy_not (.inr h)⟩
    have hF₀_bd₁ : (F₀ ∩ subBd Λ₁).Nonempty :=
      hF₀_1.mono (inter_subset_inter_right _ hK₁_inter)
    have hF₀_bd₂ : (F₀ ∩ subBd Λ₂).Nonempty :=
      hF₀_2.mono (inter_subset_inter_right _ hK₂_inter)
    have hF₀_norm : H.IsNormal F₀ := by
      intro y ⟨hyF₀, hyU⟩
      obtain ⟨x, hxF, rfl⟩ := hF₀_sub_FS hyF₀
      have hx_S₁ : x ∈ S₁ := hf_XII_mem_S₁ x (hF_P₁ hxF) (hF₀_K hyF₀)
      obtain ⟨⟨z, hzK⟩, rfl⟩ := hx_S₁
      rw [hf_XII_inl ⟨z, hzK⟩] at hyU ⊢
      have hg_z : g_unp z = GluedSpace.inl hb_inj ⟨z, hzK⟩ := hg_unp_mem z hzK
      have hx_H'U : GluedSpace.inl hb_inj ⟨z, hzK⟩ ∈ H'.U := by
        rw [hH'_U, hH₁_U, ← hg_z]
        exact .inl (mem_image_of_mem g_unp hyU)
      have hx_H'V : GluedSpace.inl hb_inj ⟨z, hzK⟩ ∈ H'.V := hF_norm ⟨hxF, hx_H'U⟩
      have hx_H₁V : GluedSpace.inl hb_inj ⟨z, hzK⟩ ∈ H₁.V :=
        hV_P₁_XII ▸ ⟨hx_H'V, hF_P₁ hxF⟩
      rw [hH₁_V] at hx_H₁V
      obtain ⟨w_v, hw_v, hw_eq⟩ := hx_H₁V
      have hzw : w_v = z := by
        have h := congrArg f_unp hw_eq
        rwa [hfg_unp_inv (hHU (H.V_subset_U hw_v)), hf_unp_inl ⟨z, hzK⟩] at h
      exact hzw ▸ hw_v
    have hφ_le_F₀ : φ ≤ (F₀ ∩ H.V).ncard :=
      h_lines F₀ hF₀_line hF₀_norm hF₀_K hF₀_bd₁ hF₀_bd₂
    have hF₀_sub_img : F₀ ∩ H.V ⊆ f_XII '' (F ∩ H'.V) := by
      intro y ⟨hyF₀, hyV⟩
      obtain ⟨x, hxF, rfl⟩ := hF₀_sub_FS hyF₀
      have hx_S₁ : x ∈ S₁ := hf_XII_mem_S₁ x (hF_P₁ hxF) (hF₀_K hyF₀)
      obtain ⟨⟨z, hzK⟩, rfl⟩ := hx_S₁
      rw [hf_XII_inl ⟨z, hzK⟩] at hyV ⊢
      have hg_z : g_unp z = GluedSpace.inl hb_inj ⟨z, hzK⟩ := hg_unp_mem z hzK
      have hx_H₁V : GluedSpace.inl hb_inj ⟨z, hzK⟩ ∈ H₁.V := by
        rw [hH₁_V, ← hg_z]
        exact mem_image_of_mem g_unp hyV
      exact ⟨GluedSpace.inl hb_inj ⟨z, hzK⟩, ⟨hxF, hSub_H₁.1 hx_H₁V⟩, hf_XII_inl ⟨z, hzK⟩⟩
    have h_img_card : (f_XII '' (F ∩ H'.V)).ncard = (F ∩ H'.V).ncard :=
      (hf_injOn.mono (inter_subset_left.trans hF_P₁)).ncard_image
    calc φ ≤ (F₀ ∩ H.V).ncard := hφ_le_F₀
      _ ≤ (f_XII '' (F ∩ H'.V)).ncard :=
        Set.ncard_le_ncard hF₀_sub_img ((H'.finite_V.subset inter_subset_right).image f_XII)
      _ = (F ∩ H'.V).ncard := h_img_card
  -- Truncated tangle `T₁` and induced tangle `T'`.
  let T₁ := GM10.truncation T φ
  have hResp_T₁ : IsRespectfulDrawingTangle H φ T₁ :=
    isRespectfulDrawingTangle_truncation hResp_H (by omega) hφ_le
  have hCtrl_T₁ : IsControllingTangle G H η θ_star φ T_star T₁ :=
    isControllingTangle_truncation hSpan.isControlling (by omega) hφ_le
  have hι_XII_C0 : ι_XII '' ((↑) ⁻¹' (H'.V ∩ C_XII 0)) = range a := by
    rw [hNorm_C0_and_V.2]
    ext y
    constructor
    · rintro ⟨⟨x, hxP₁⟩, ⟨i, rfl⟩, rfl⟩
      rw [hι_XII_g (a i) (ha_K i) hxP₁]
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      have hxP₁ : a' i ∈ P₁_XII := hS₁_sub_P₁ (hH₁_sub_S₁ (H₁.V_subset_U (ha'_V i)))
      exact ⟨⟨a' i, hxP₁⟩, ⟨i, rfl⟩, hι_XII_g (a i) (ha_K i) hxP₁⟩
  have hι_XII_C1 : ι_XII '' ((↑) ⁻¹' (H'.V ∩ C_XII 1)) = range b := by
    rw [hNorm_C1_and_V.2]
    ext y
    constructor
    · rintro ⟨⟨x, hxP₁⟩, ⟨i, rfl⟩, rfl⟩
      rw [hι_XII_g (b i) (hb_K i) hxP₁]
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      have hxP₁ : b' i ∈ P₁_XII := hS₁_sub_P₁ (hH₁_sub_S₁ (H₁.V_subset_U (hb'_V i)))
      exact ⟨⟨b' i, hxP₁⟩, ⟨i, rfl⟩, hι_XII_g (b i) (hb_K i) hxP₁⟩
  have hFree_T₁_a : IsFreeSet H.toHypergraph T₁ φ (ι_XII '' ((↑) ⁻¹' (H'.V ∩ C_XII 0))) := by
    rw [hι_XII_C0]
    refine theorem_3_3_claim_2 hT hFree_a (Subset.refl _) ?_
    rw [Set.ncard_range_of_injective ha_inj, Nat.card_fin]
  have hFree_T₁_b : IsFreeSet H.toHypergraph T₁ φ (ι_XII '' ((↑) ⁻¹' (H'.V ∩ C_XII 1))) := by
    rw [hι_XII_C1]
    refine theorem_3_3_claim_2 hT hFree_b (Subset.refl _) ?_
    rw [Set.ncard_range_of_injective hb_inj_fn, Nat.card_fin]
  have hResp_T' : (PaintingOrDrawing.drawing H').IsRespectful φ
      (GM12.inducedAcross ι_XII H' H φ T₁) :=
    PaperLib.GraphMinor.GM12.theorem_5_1_proof.{w} C_XII P₁_XII P₂_XII ι_XII D_XII H' H φ T₁ H_path
        a' b'
      hS' hConn' hSplit_XII hCap_XII hNorm_C0_and_V.1 hNorm_C1_and_V.1 hCard_C0 hCard_C1
      (fun i => ⟨hNorm_C0_and_V.2.symm ▸ ⟨i, rfl⟩, hNorm_C1_and_V.2.symm ▸ ⟨i, rfl⟩,
        (hH_path i).2.1, hH_path_sub_P₂ i⟩)
      hH_path_disj hInter_P₂_U hLines_XII hResp_T₁.2.1 hResp_T₁.2.2 hFree_T₁_a hFree_T₁_b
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
  refine ⟨S', inferInstance, inferInstance, hHandle, H', η',
    GM12.inducedAcross ι_XII H' H φ T₁, ?_⟩
  exact
    { isSurface := IsClosedSurface.isSurface hS'
      isConnected := hConn'
      bd_empty := eq_empty_iff_forall_notMem.mpr fun x hx => hx (hS'.2.2 x)
      isRigid := hRigid_H'
      isRespectful := ⟨h2Cell_H', hT', hResp_T'⟩
      isControlling := hCtrl_T' }

end PaperLib.GraphMinor.GM15
