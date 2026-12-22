/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3HandlePart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Disc
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3SpanGlue
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Cap
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.EdgeLens
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ForestRegions
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S5Final

/-!
Part 2 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Handle`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3HandlePart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14
universe u v w

/-- The pinched handle split on `GluedSpace hb_inj` touching `subBd Λ₁` and `subBd Λ₂` only at
`g₁ '' W_pts` and `g₂ '' W_pts`. -/
theorem exists_pinched_handleSplit {S : Type w} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hΛ₁ : IsOpenDisc Λ₁) (hΛ₂ : IsOpenDisc Λ₂)
    (hCD₁ : IsClosedDisc (closure Λ₁)) (hCD₂ : IsClosedDisc (closure Λ₂))
    (hdiscBd₁ : discBd (closure Λ₁) = subBd Λ₁)
    (hdiscBd₂ : discBd (closure Λ₂) = subBd Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (hOArc₁ : IsOArc (subBd Λ₁)) (hOArc₂ : IsOArc (subBd Λ₂))
    (hout₁ : ∀ x ∈ closure Λ₁ \ Λ₁, x ∈ closure (closure Λ₁)ᶜ)
    (hout₂ : ∀ x ∈ closure Λ₂ \ Λ₂, x ∈ closure (closure Λ₂)ᶜ)
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂))
    (hb_inj : Function.Injective (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂))
    {W_pts : Set Circle} (hW_cl : IsClosed W_pts) (hW_ne : W_pts.Nonempty) :
    let S' := GluedSpace hb_inj
    let S₁ : Set S' := range (GluedSpace.inl hb_inj)
    let CollarInt : Set S' :=
      GluedSpace.inr hb_inj '' {q : ClosedCylinder | 1 < q.val.1 ∧ q.val.1 < 2 ∧ q.val.2 ∉ W_pts}
    ∃ (C_XII : Fin 2 → Set S') (P₁_XII P₂_XII : Set S') (ι_XII : ↥P₁_XII → S)
      (D : Fin 2 → Set S) (f_XII : S' → S),
      GM12.IsHandleSplit C_XII P₁_XII P₂_XII ι_XII D ∧
      S₁ ⊆ P₁_XII ∧
      (∀ y : ↥(univ \ (Λ₁ ∪ Λ₂) : Set S), f_XII (GluedSpace.inl hb_inj y) = y.val) ∧
      (∀ x : ↥P₁_XII, ι_XII x = f_XII x.val) ∧
      IsClosedEmbedding ι_XII ∧
      D 0 ⊆ Λ₁ ∧ D 1 ⊆ Λ₂ ∧
      closure (D 0) ⊆ closure Λ₁ ∧ closure (D 1) ⊆ closure Λ₂ ∧
      P₁_XII \ S₁ ⊆ CollarInt ∧
      GluedSpace.inr hb_inj '' (cylEnd 1 (by norm_num) '' W_pts) ⊆ C_XII 0 ∧
      C_XII 0 \ (GluedSpace.inr hb_inj '' (cylEnd 1 (by norm_num) '' W_pts)) ⊆ CollarInt ∧
      GluedSpace.inr hb_inj '' (cylEnd 2 (by norm_num) '' W_pts) ⊆ C_XII 1 ∧
      C_XII 1 \ (GluedSpace.inr hb_inj '' (cylEnd 2 (by norm_num) '' W_pts)) ⊆ CollarInt ∧
      (∀ z ∈ W_pts, GluedSpace.inr hb_inj '' {p : ClosedCylinder | p.val.2 = z} ⊆ P₂_XII) ∧
      f_XII '' (C_XII 0) = subBd (D 0) ∧
      f_XII '' (C_XII 1) = subBd (D 1) ∧
      f_XII '' P₁_XII = (closure Λ₁ \ D 0) ∪ (univ \ (Λ₁ ∪ Λ₂)) ∪ (closure Λ₂ \ D 1) ∧
      (∀ x ∈ P₁_XII, f_XII x ∈ univ \ (Λ₁ ∪ Λ₂) → x ∈ S₁) := by
  have : CompactSpace S := hS.1
  have hX_closed : IsClosed (univ \ (Λ₁ ∪ Λ₂) : Set S) :=
    isClosed_univ.sdiff (hΛ₁_open.union hΛ₂_open)
  have : CompactSpace ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) :=
    isCompact_iff_compactSpace.mp hX_closed.isCompact
  have : CompactSpace ClosedCylinder :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  let b := handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂
  have hb_cont := continuous_handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂
  have hb_range := range_handleGlueMap hS hΛ₁_open hΛ₂_open hOArc₁ hOArc₂ hout₁ hout₂ hd g₁ g₂
  have : T2Space (GluedSpace hb_inj) :=
    GluedSpace.t2Space (isClosed_bd ↥ClosedCylinder) hb_cont hb_inj
  obtain ⟨hS', hConn', _, _, hS₂_surf, hU_eq, _, _⟩ :=
    isClosedSurface_of_handle_glue hS hΛ₁ hΛ₂ hd hOArc₁ hOArc₂ hout₁ hout₂ hb_cont hb_inj hb_range
  obtain ⟨δ₁, D₁, cMap₁, hδ₁_cont, hδ₁_bd, hδ₁_zero, hD₁_open, hD₁_sub, hCD_D₁, hsubBd_D₁_eq,
    hOArc_D₁, hout_D₁, _, _, _, hcMap₁_cont, hcMap₁_inj, hcMap₁_zero, hcMap₁_collar, hcMap₁_bd,
        _⟩ :=
    exists_pinched_subdisc_of_region hS hΛ₁_open hCD₁ hdiscBd₁ hout₁ g₁ hW_cl hW_ne
  obtain ⟨δ₂, D₂, cMap₂, hδ₂_cont, hδ₂_bd, hδ₂_zero, hD₂_open, hD₂_sub, hCD_D₂, hsubBd_D₂_eq,
    hOArc_D₂, hout_D₂, _, _, _, hcMap₂_cont, hcMap₂_inj, hcMap₂_zero, hcMap₂_collar, hcMap₂_bd,
        _⟩ :=
    exists_pinched_subdisc_of_region hS hΛ₂_open hCD₂ hdiscBd₂ hout₂ g₂ hW_cl hW_ne
  have hcl_D₁_sub : closure D₁ ⊆ closure Λ₁ := closure_mono hD₁_sub
  have hcl_D₂_sub : closure D₂ ⊆ closure Λ₂ := closure_mono hD₂_sub
  have hd_D : Disjoint (closure D₁) (closure D₂) := hd.mono hcl_D₁_sub hcl_D₂_sub
  have hD₁_disc : IsOpenDisc D₁ :=
    isOpenDisc_of_isClosedDisc_closure hS hD₁_open hCD_D₁ hout_D₁
  have hD₂_disc : IsOpenDisc D₂ :=
    isOpenDisc_of_isClosedDisc_closure hS hD₂_open hCD_D₂ hout_D₂
  let S' := GluedSpace hb_inj
  let S₁ : Set S' := range (GluedSpace.inl hb_inj)
  let S₂ : Set S' := range (GluedSpace.inr hb_inj)
  let CollarInt : Set S' :=
    GluedSpace.inr hb_inj '' {q : ClosedCylinder | 1 < q.val.1 ∧ q.val.1 < 2 ∧ q.val.2 ∉ W_pts}
  have hinl_emb : IsClosedEmbedding (GluedSpace.inl hb_inj) :=
    (GluedSpace.continuous_inl hb_inj).isClosedEmbedding (GluedSpace.inl_injective hb_inj)
  have hinr_emb : IsClosedEmbedding (GluedSpace.inr hb_inj) :=
    (GluedSpace.continuous_inr hb_inj).isClosedEmbedding (GluedSpace.inr_injective hb_inj)
  let e₁ : ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) ≃ₜ ↥S₁ := hinl_emb.isEmbedding.toHomeomorph
  let e₂ : ClosedCylinder ≃ₜ ↥S₂ := hinr_emb.isEmbedding.toHomeomorph
  have hCyl_surf : IsSurface ClosedCylinder := isSurface_of_homeo e₂.symm hS₂_surf
  let A_col₁ : Set ClosedCylinder := {q : ClosedCylinder | q.val.1 ≤ 1 + δ₁ q.val.2}
  let A_col₂ : Set ClosedCylinder := {q : ClosedCylinder | 2 - δ₂ q.val.2 ≤ q.val.1}
  let A_mid : Set ClosedCylinder :=
    {q : ClosedCylinder | 1 + δ₁ q.val.2 ≤ q.val.1 ∧ q.val.1 ≤ 2 - δ₂ q.val.2}
  let A_cuff₁ : Set ClosedCylinder := {q : ClosedCylinder | q.val.1 = 1 + δ₁ q.val.2}
  let A_cuff₂ : Set ClosedCylinder := {q : ClosedCylinder | q.val.1 = 2 - δ₂ q.val.2}
  have hA_col₁_cl : IsClosed A_col₁ := by
    refine isClosed_le (continuous_fst.comp continuous_subtypeVal) ?_
    fun_prop
  have hA_col₂_cl : IsClosed A_col₂ := by
    refine isClosed_le ?_ (continuous_fst.comp continuous_subtypeVal)
    fun_prop
  have hA_mid_cl : IsClosed A_mid := by
    rw [show A_mid = {q : ClosedCylinder | 1 + δ₁ q.val.2 ≤ q.val.1} ∩
      {q : ClosedCylinder | q.val.1 ≤ 2 - δ₂ q.val.2} from rfl]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_le ?_ (continuous_fst.comp continuous_subtypeVal)
      fun_prop
    · refine isClosed_le (continuous_fst.comp continuous_subtypeVal) ?_
      fun_prop
  let C_col₁ : Set S' := GluedSpace.inr hb_inj '' A_col₁
  let C_col₂ : Set S' := GluedSpace.inr hb_inj '' A_col₂
  let P₁_XII : Set S' := S₁ ∪ C_col₁ ∪ C_col₂
  let P₂_XII : Set S' := GluedSpace.inr hb_inj '' A_mid
  let C_XII : Fin 2 → Set S' :=
    ![GluedSpace.inr hb_inj '' A_cuff₁, GluedSpace.inr hb_inj '' A_cuff₂]
  let f_XII : S' → S :=
    handlePinchRetract hΛ₁_open hΛ₂_open hd g₁ g₂ hb_inj cMap₁ cMap₂ hcMap₁_zero hcMap₂_zero
  have hf_inl : ∀ y, f_XII (GluedSpace.inl hb_inj y) = y.val := fun _ => rfl
  have hf_inr_one : ∀ q : ClosedCylinder, q.val.1 ≤ 3 / 2 →
      f_XII (GluedSpace.inr hb_inj q) = cMap₁ (q.val.1 - 1, q.val.2) :=
    handlePinchRetract_inr_one hΛ₁_open hΛ₂_open hd g₁ g₂ hb_inj cMap₁ cMap₂ hcMap₁_zero hcMap₂_zero
  have hf_inr_two : ∀ q : ClosedCylinder, ¬ q.val.1 ≤ 3 / 2 →
      f_XII (GluedSpace.inr hb_inj q) = cMap₂ (2 - q.val.1, q.val.2) :=
    handlePinchRetract_inr_two hΛ₁_open hΛ₂_open hd g₁ g₂ hb_inj cMap₁ cMap₂ hcMap₁_zero hcMap₂_zero
  let ι_XII : ↥P₁_XII → S := fun x => f_XII x.val
  have hS₁_cl : IsClosed S₁ := hinl_emb.isClosed_range
  have hC_col₁_cl : IsClosed C_col₁ := hinr_emb.isClosedMap _ hA_col₁_cl
  have hC_col₂_cl : IsClosed C_col₂ := hinr_emb.isClosedMap _ hA_col₂_cl
  have hP₁_cl : IsClosed P₁_XII := (hS₁_cl.union hC_col₁_cl).union hC_col₂_cl
  have : CompactSpace ↥P₁_XII := isCompact_iff_compactSpace.mp hP₁_cl.isCompact
  have hf_S₁_cont : ContinuousOn f_XII S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcongr : S₁.domRestrict f_XII = fun x : ↥S₁ => (e₁.symm x).val := by
      ext x
      have hx : x.val = GluedSpace.inl hb_inj (e₁.symm x) := by
        change (x : S₁).val = (e₁ (e₁.symm x)).val
        rw [e₁.apply_symm_apply]
      change f_XII x.val = (e₁.symm x).val
      rw [hx, hf_inl]
    rw [hcongr]
    exact continuous_subtypeVal.comp e₁.symm.continuous
  have hf_col₁_cont : ContinuousOn f_XII C_col₁ := by
    have hsub : C_col₁ ⊆ S₂ := image_subset_range _ _
    rw [continuousOn_iff_continuous_domRestrict]
    have hcongr : C_col₁.domRestrict f_XII =
        fun x : ↥C_col₁ =>
          cMap₁ ((e₂.symm ⟨x.val, hsub x.property⟩).val.1 -
              1, (e₂.symm ⟨x.val, hsub x.property⟩).val.2) := by
      ext ⟨_, ⟨q, hq, rfl⟩⟩
      have hq_le : q.val.1 ≤ 3 / 2 := by
        linarith [(hδ₁_bd q.val.2).2, show q.val.1 ≤ 1 + δ₁ q.val.2 from hq]
      have hmem2 : GluedSpace.inr hb_inj q ∈ S₂ := ⟨q, rfl⟩
      have he₂_q : e₂.symm ⟨GluedSpace.inr hb_inj q, hmem2⟩ = q := e₂.symm_apply_apply q
      change f_XII (GluedSpace.inr hb_inj q) =
        cMap₁ ((e₂.symm ⟨GluedSpace.inr hb_inj q, hmem2⟩).val.1 - 1,
          (e₂.symm ⟨GluedSpace.inr hb_inj q, hmem2⟩).val.2)
      rw [he₂_q, hf_inr_one q hq_le]
    rw [hcongr]
    refine hcMap₁_cont.comp ?_
    fun_prop
  have hf_col₂_cont : ContinuousOn f_XII C_col₂ := by
    have hsub : C_col₂ ⊆ S₂ := image_subset_range _ _
    rw [continuousOn_iff_continuous_domRestrict]
    have hcongr : C_col₂.domRestrict f_XII =
        fun x : ↥C_col₂ =>
          cMap₂ (2 - (e₂.symm ⟨x.val, hsub x.property⟩).val.1,
              (e₂.symm ⟨x.val, hsub x.property⟩).val.2) := by
      ext ⟨_, ⟨q, hq, rfl⟩⟩
      have hq_not : ¬ q.val.1 ≤ 3 / 2 := by
        linarith [(hδ₂_bd q.val.2).2, show 2 - δ₂ q.val.2 ≤ q.val.1 from hq]
      have hmem2 : GluedSpace.inr hb_inj q ∈ S₂ := ⟨q, rfl⟩
      have he₂_q : e₂.symm ⟨GluedSpace.inr hb_inj q, hmem2⟩ = q := e₂.symm_apply_apply q
      change f_XII (GluedSpace.inr hb_inj q) =
        cMap₂ (2 - (e₂.symm ⟨GluedSpace.inr hb_inj q, hmem2⟩).val.1,
          (e₂.symm ⟨GluedSpace.inr hb_inj q, hmem2⟩).val.2)
      rw [he₂_q, hf_inr_two q hq_not]
    rw [hcongr]
    refine hcMap₂_cont.comp ?_
    fun_prop
  have hf_P₁_cont : ContinuousOn f_XII P₁_XII :=
    (hf_S₁_cont.union_of_isClosed hf_col₁_cont hS₁_cl hC_col₁_cl).union_of_isClosed
      hf_col₂_cont (hS₁_cl.union hC_col₁_cl) hC_col₂_cl
  have hι_XII_cont : Continuous ι_XII := continuousOn_iff_continuous_domRestrict.mp hf_P₁_cont
  have hf_img_S₁ : f_XII '' S₁ = univ \ (Λ₁ ∪ Λ₂) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact x.property
    · intro hy
      exact ⟨GluedSpace.inl hb_inj ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  have hf_img_col₁ : f_XII '' C_col₁ = closure Λ₁ \ D₁ := by
    rw [← hcMap₁_collar]
    ext y
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have hq_le : q.val.1 ≤ 3 / 2 := by
        linarith [(hδ₁_bd q.val.2).2, show q.val.1 ≤ 1 + δ₁ q.val.2 from hq]
      rw [hf_inr_one q hq_le]
      exact ⟨(q.val.1 - 1, q.val.2), ⟨by linarith [q.property.1.1],
          by linarith [show q.val.1 ≤ 1 + δ₁ q.val.2 from hq]⟩, rfl⟩
    · rintro ⟨p, ⟨hp0, hpδ⟩, rfl⟩
      have hr : 1 + p.1 ∈ Icc (1 : ℝ) 2 := ⟨by linarith, by linarith [(hδ₁_bd p.2).2]⟩
      let q : ClosedCylinder := ⟨(1 + p.1, p.2), hr, mem_univ _⟩
      have hq_col : q ∈ A_col₁ := by dsimp [A_col₁, q]; linarith
      have hq_le : q.val.1 ≤ 3 / 2 := by dsimp [q]; linarith [(hδ₁_bd p.2).2]
      refine ⟨GluedSpace.inr hb_inj q, ⟨q, hq_col, rfl⟩, ?_⟩
      rw [hf_inr_one q hq_le]
      dsimp [q]
      rw [add_sub_cancel_left]
  have hf_img_col₂ : f_XII '' C_col₂ = closure Λ₂ \ D₂ := by
    rw [← hcMap₂_collar]
    ext y
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have hq_not : ¬ q.val.1 ≤ 3 / 2 := by
        linarith [(hδ₂_bd q.val.2).2, show 2 - δ₂ q.val.2 ≤ q.val.1 from hq]
      rw [hf_inr_two q hq_not]
      exact ⟨(2 - q.val.1, q.val.2), ⟨by linarith [q.property.1.2],
          by linarith [show 2 - δ₂ q.val.2 ≤ q.val.1 from hq]⟩, rfl⟩
    · rintro ⟨p, ⟨hp0, hpδ⟩, rfl⟩
      have hr : 2 - p.1 ∈ Icc (1 : ℝ) 2 := ⟨by linarith [(hδ₂_bd p.2).2], by linarith⟩
      let q : ClosedCylinder := ⟨(2 - p.1, p.2), hr, mem_univ _⟩
      have hq_col : q ∈ A_col₂ := by dsimp [A_col₂, q]; linarith
      have hq_not : ¬ q.val.1 ≤ 3 / 2 := by dsimp [q]; linarith [(hδ₂_bd p.2).2]
      refine ⟨GluedSpace.inr hb_inj q, ⟨q, hq_col, rfl⟩, ?_⟩
      rw [hf_inr_two q hq_not]
      dsimp [q]
      rw [sub_sub_cancel]
  have hf_img_C0 : f_XII '' (C_XII 0) = subBd D₁ := by
    change f_XII '' (GluedSpace.inr hb_inj '' A_cuff₁) = subBd D₁
    rw [← hcMap₁_bd]
    ext y
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have hq_le : q.val.1 ≤ 3 / 2 := by
        linarith [(hδ₁_bd q.val.2).2, show q.val.1 = 1 + δ₁ q.val.2 from hq]
      rw [hf_inr_one q hq_le]
      refine ⟨(q.val.1 - 1, q.val.2), ?_, rfl⟩
      dsimp
      linarith [show q.val.1 = 1 + δ₁ q.val.2 from hq]
    · rintro ⟨p, hp_eq, rfl⟩
      have hp_eq' : p.1 = δ₁ p.2 := hp_eq
      have hr : 1 + p.1 ∈ Icc (1 : ℝ) 2 :=
        ⟨by linarith [hp_eq', (hδ₁_bd p.2).1], by linarith [hp_eq', (hδ₁_bd p.2).2]⟩
      let q : ClosedCylinder := ⟨(1 + p.1, p.2), hr, mem_univ _⟩
      have hq_cuff : q ∈ A_cuff₁ := by dsimp [A_cuff₁, q]; linarith
      have hq_le : q.val.1 ≤ 3 / 2 := by dsimp [q]; linarith [hp_eq', (hδ₁_bd p.2).2]
      refine ⟨GluedSpace.inr hb_inj q, ⟨q, hq_cuff, rfl⟩, ?_⟩
      rw [hf_inr_one q hq_le]
      dsimp [q]
      rw [add_sub_cancel_left]
  have hf_img_C1 : f_XII '' (C_XII 1) = subBd D₂ := by
    change f_XII '' (GluedSpace.inr hb_inj '' A_cuff₂) = subBd D₂
    rw [← hcMap₂_bd]
    ext y
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have hq_not : ¬ q.val.1 ≤ 3 / 2 := by
        linarith [(hδ₂_bd q.val.2).2, show q.val.1 = 2 - δ₂ q.val.2 from hq]
      rw [hf_inr_two q hq_not]
      refine ⟨(2 - q.val.1, q.val.2), ?_, rfl⟩
      dsimp
      linarith [show q.val.1 = 2 - δ₂ q.val.2 from hq]
    · rintro ⟨p, hp_eq, rfl⟩
      have hp_eq' : p.1 = δ₂ p.2 := hp_eq
      have hr : 2 - p.1 ∈ Icc (1 : ℝ) 2 :=
        ⟨by linarith [hp_eq', (hδ₂_bd p.2).2], by linarith [hp_eq', (hδ₂_bd p.2).1]⟩
      let q : ClosedCylinder := ⟨(2 - p.1, p.2), hr, mem_univ _⟩
      have hq_cuff : q ∈ A_cuff₂ := by dsimp [A_cuff₂, q]; linarith
      have hq_not : ¬ q.val.1 ≤ 3 / 2 := by dsimp [q]; linarith [hp_eq', (hδ₂_bd p.2).2]
      refine ⟨GluedSpace.inr hb_inj q, ⟨q, hq_cuff, rfl⟩, ?_⟩
      rw [hf_inr_two q hq_not]
      dsimp [q]
      rw [sub_sub_cancel]
  have hf_img_P₁ : f_XII '' P₁_XII = (closure Λ₁ \ D₁) ∪ (univ \ (Λ₁ ∪ Λ₂)) ∪ (closure Λ₂ \ D₂) :=
      by
    change f_XII '' (S₁ ∪ C_col₁ ∪ C_col₂) = _
    rw [image_union, image_union, hf_img_S₁, hf_img_col₁, hf_img_col₂,
        union_comm (univ \ (Λ₁ ∪ Λ₂))]
  have hf_img_P₁_compl : f_XII '' P₁_XII = univ \ (D₁ ∪ D₂) := by
    rw [hf_img_P₁]
    ext y
    constructor
    · rintro ((hy | hy) | hy)
      · exact ⟨mem_univ _, fun h => h.elim hy.2 fun h2 =>
          Set.disjoint_left.mp hd hy.1 (subset_closure (hD₂_sub h2))⟩
      · exact ⟨mem_univ _, fun h => hy.2 (h.imp (fun h1 => hD₁_sub h1) (fun h2 => hD₂_sub h2))⟩
      · exact ⟨mem_univ _, fun h => h.elim (fun h1 =>
          Set.disjoint_left.mp hd (subset_closure (hD₁_sub h1)) hy.1) hy.2⟩
    · rintro ⟨_, hy⟩
      by_cases hy1 : y ∈ Λ₁
      · exact .inl (.inl ⟨subset_closure hy1, fun h1 => hy (.inl h1)⟩)
      · by_cases hy2 : y ∈ Λ₂
        · exact .inr ⟨subset_closure hy2, fun h2 => hy (.inr h2)⟩
        · exact .inl (.inr ⟨mem_univ _, fun h => h.elim hy1 hy2⟩)
  have hcol₁_interior : ∀ q ∈ A_col₁, 1 < q.val.1 → f_XII (GluedSpace.inr hb_inj q) ∈ Λ₁ := by
    intro q hq hq1
    have hq_le : q.val.1 ≤ 3 / 2 := by
        linarith [(hδ₁_bd q.val.2).2, show q.val.1 ≤ 1 + δ₁ q.val.2 from hq]
    have hmem_col : f_XII (GluedSpace.inr hb_inj q) ∈ closure Λ₁ \ D₁ := by
      rw [← hf_img_col₁]
      exact ⟨GluedSpace.inr hb_inj q, ⟨q, hq, rfl⟩, rfl⟩
    by_contra hnot_Λ₁
    have hbd : f_XII (GluedSpace.inr hb_inj q) ∈ subBd Λ₁ := by
      rw [subBd_eq_frontier, hΛ₁_open.frontier_eq]
      exact ⟨hmem_col.1, hnot_Λ₁⟩
    let z := g₁.symm ⟨f_XII (GluedSpace.inr hb_inj q), hbd⟩
    have hcz : cMap₁ (0, z) = cMap₁ (q.val.1 - 1, q.val.2) := by
      rw [hcMap₁_zero z, ← hf_inr_one q hq_le]
      exact congrArg Subtype.val (g₁.apply_symm_apply ⟨f_XII (GluedSpace.inr hb_inj q), hbd⟩)
    have hinj := hcMap₁_inj ⟨le_rfl, (hδ₁_bd z).1⟩
      ⟨by linarith [q.property.1.1], by linarith [show q.val.1 ≤ 1 + δ₁ q.val.2 from hq]⟩ hcz
    have : (0 : ℝ) = q.val.1 - 1 := congrArg Prod.fst hinj
    linarith
  have hcol₂_interior : ∀ q ∈ A_col₂, q.val.1 < 2 → f_XII (GluedSpace.inr hb_inj q) ∈ Λ₂ := by
    intro q hq hq2
    have hq_not : ¬ q.val.1 ≤ 3 / 2 := by
      linarith [(hδ₂_bd q.val.2).2, show 2 - δ₂ q.val.2 ≤ q.val.1 from hq]
    have hmem_col : f_XII (GluedSpace.inr hb_inj q) ∈ closure Λ₂ \ D₂ := by
      rw [← hf_img_col₂]
      exact ⟨GluedSpace.inr hb_inj q, ⟨q, hq, rfl⟩, rfl⟩
    by_contra hnot_Λ₂
    have hbd : f_XII (GluedSpace.inr hb_inj q) ∈ subBd Λ₂ := by
      rw [subBd_eq_frontier, hΛ₂_open.frontier_eq]
      exact ⟨hmem_col.1, hnot_Λ₂⟩
    let z := g₂.symm ⟨f_XII (GluedSpace.inr hb_inj q), hbd⟩
    have hcz : cMap₂ (0, z) = cMap₂ (2 - q.val.1, q.val.2) := by
      rw [hcMap₂_zero z, ← hf_inr_two q hq_not]
      exact congrArg Subtype.val (g₂.apply_symm_apply ⟨f_XII (GluedSpace.inr hb_inj q), hbd⟩)
    have hinj := hcMap₂_inj ⟨le_rfl, (hδ₂_bd z).1⟩
      ⟨by linarith [q.property.1.2], by linarith [show 2 - δ₂ q.val.2 ≤ q.val.1 from hq]⟩ hcz
    have : (0 : ℝ) = 2 - q.val.1 := congrArg Prod.fst hinj
    linarith
  have hf_mem_S₁_of_compl : ∀ x ∈ P₁_XII, f_XII x ∈ univ \ (Λ₁ ∪ Λ₂) → x ∈ S₁ := by
    rintro x ((hx | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) hfx
    · exact hx
    · rcases eq_or_lt_of_le q.property.1.1 with hr1 | hr1
      · have hq_bd : q ∈ bd ↥ClosedCylinder := by
          rw [bd_cylinder]
          left
          refine ⟨q.val.2, ?_⟩
          ext
          · exact hr1
          · rfl
        exact ⟨b ⟨q, hq_bd⟩, (GluedSpace.inl_eq_inr hb_inj).mpr ⟨hq_bd, rfl⟩⟩
      · exact (hfx.2 (.inl (hcol₁_interior q hq hr1))).elim
    · rcases eq_or_lt_of_le q.property.1.2 with hr2 | hr2
      · have hq_bd : q ∈ bd ↥ClosedCylinder := by
          rw [bd_cylinder]
          right
          refine ⟨q.val.2, ?_⟩
          ext
          · exact hr2.symm
          · rfl
        exact ⟨b ⟨q, hq_bd⟩, (GluedSpace.inl_eq_inr hb_inj).mpr ⟨hq_bd, rfl⟩⟩
      · exact (hfx.2 (.inr (hcol₂_interior q hq hr2))).elim
  have hι_XII_inj : Function.Injective ι_XII := by
    intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfx
    apply Subtype.ext
    dsimp [ι_XII] at hfx
    have hcol₁_inj : Set.InjOn f_XII C_col₁ := by
      rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ heq
      have hq₁_le : q₁.val.1 ≤ 3 / 2 := by
        linarith [(hδ₁_bd q₁.val.2).2, show q₁.val.1 ≤ 1 + δ₁ q₁.val.2 from hq₁]
      have hq₂_le : q₂.val.1 ≤ 3 / 2 := by
        linarith [(hδ₁_bd q₂.val.2).2, show q₂.val.1 ≤ 1 + δ₁ q₂.val.2 from hq₂]
      rw [hf_inr_one q₁ hq₁_le, hf_inr_one q₂ hq₂_le] at heq
      have hp := hcMap₁_inj
        ⟨by linarith [q₁.property.1.1], by linarith [show q₁.val.1 ≤ 1 + δ₁ q₁.val.2 from hq₁]⟩
        ⟨by linarith [q₂.property.1.1], by linarith [show q₂.val.1 ≤ 1 + δ₁ q₂.val.2 from hq₂]⟩ heq
      have h1 := Prod.ext_iff.mp hp
      have hq_eq : q₁ = q₂ := Subtype.ext (Prod.ext (by dsimp at h1; linarith [h1.1]) h1.2)
      rw [hq_eq]
    have hcol₂_inj : Set.InjOn f_XII C_col₂ := by
      rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ heq
      have hq₁_not : ¬ q₁.val.1 ≤ 3 / 2 := by
        linarith [(hδ₂_bd q₁.val.2).2, show 2 - δ₂ q₁.val.2 ≤ q₁.val.1 from hq₁]
      have hq₂_not : ¬ q₂.val.1 ≤ 3 / 2 := by
        linarith [(hδ₂_bd q₂.val.2).2, show 2 - δ₂ q₂.val.2 ≤ q₂.val.1 from hq₂]
      rw [hf_inr_two q₁ hq₁_not, hf_inr_two q₂ hq₂_not] at heq
      have hp := hcMap₂_inj
        ⟨by linarith [q₁.property.1.2], by linarith [show 2 - δ₂ q₁.val.2 ≤ q₁.val.1 from hq₁]⟩
        ⟨by linarith [q₂.property.1.2], by linarith [show 2 - δ₂ q₂.val.2 ≤ q₂.val.1 from hq₂]⟩ heq
      have h1 := Prod.ext_iff.mp hp
      have hq_eq : q₁ = q₂ := Subtype.ext (Prod.ext (by dsimp at h1; linarith [h1.1]) h1.2)
      rw [hq_eq]
    by_cases hfx_compl : f_XII x₁ ∈ univ \ (Λ₁ ∪ Λ₂)
    · obtain ⟨y₁, rfl⟩ := hf_mem_S₁_of_compl x₁ hx₁ hfx_compl
      obtain ⟨y₂, rfl⟩ := hf_mem_S₁_of_compl x₂ hx₂ (hfx ▸ hfx_compl)
      exact congrArg (GluedSpace.inl hb_inj) (Subtype.ext hfx)
    · have h_in_12 : f_XII x₁ ∈ Λ₁ ∪ Λ₂ := by
        by_contra hnot
        exact hfx_compl ⟨mem_univ _, hnot⟩
      rcases h_in_12 with h_in_1 | h_in_2
      · have hx₁_col₁ : x₁ ∈ C_col₁ := by
          rcases hx₁ with (⟨y, rfl⟩ | hx₁_col₁) | hx₁_col₂
          · exact (y.property.2 (.inl h_in_1)).elim
          · exact hx₁_col₁
          · have h_cl2 : f_XII x₁ ∈ closure Λ₂ \ D₂ :=
              hf_img_col₂ ▸ mem_image_of_mem f_XII hx₁_col₂
            exact (Set.disjoint_left.mp hd (subset_closure h_in_1) h_cl2.1).elim
        have hx₂_col₁ : x₂ ∈ C_col₁ := by
          have h_in_1' : f_XII x₂ ∈ Λ₁ := hfx ▸ h_in_1
          rcases hx₂ with (⟨y, rfl⟩ | hx₂_col₁) | hx₂_col₂
          · exact (y.property.2 (.inl h_in_1')).elim
          · exact hx₂_col₁
          · have h_cl2 : f_XII x₂ ∈ closure Λ₂ \ D₂ :=
              hf_img_col₂ ▸ mem_image_of_mem f_XII hx₂_col₂
            exact (Set.disjoint_left.mp hd (subset_closure h_in_1') h_cl2.1).elim
        exact hcol₁_inj hx₁_col₁ hx₂_col₁ hfx
      · have hx₁_col₂ : x₁ ∈ C_col₂ := by
          rcases hx₁ with (⟨y, rfl⟩ | hx₁_col₁) | hx₁_col₂
          · exact (y.property.2 (.inr h_in_2)).elim
          · have h_cl1 : f_XII x₁ ∈ closure Λ₁ \ D₁ :=
              hf_img_col₁ ▸ mem_image_of_mem f_XII hx₁_col₁
            exact (Set.disjoint_left.mp hd h_cl1.1 (subset_closure h_in_2)).elim
          · exact hx₁_col₂
        have hx₂_col₂ : x₂ ∈ C_col₂ := by
          have h_in_2' : f_XII x₂ ∈ Λ₂ := hfx ▸ h_in_2
          rcases hx₂ with (⟨y, rfl⟩ | hx₂_col₁) | hx₂_col₂
          · exact (y.property.2 (.inr h_in_2')).elim
          · have h_cl1 : f_XII x₂ ∈ closure Λ₁ \ D₁ :=
              hf_img_col₁ ▸ mem_image_of_mem f_XII hx₂_col₁
            exact (Set.disjoint_left.mp hd h_cl1.1 (subset_closure h_in_2')).elim
          · exact hx₂_col₂
        exact hcol₂_inj hx₁_col₂ hx₂_col₂ hfx
  have hι_XII_emb : IsClosedEmbedding ι_XII := hι_XII_cont.isClosedEmbedding hι_XII_inj
  have hι_XII_range : range ι_XII = univ \ (D₁ ∪ D₂) := by
    rw [← hf_img_P₁_compl]
    ext y
    exact ⟨by rintro ⟨x, rfl⟩; exact ⟨x.val, x.property, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x,
        hx⟩, rfl⟩⟩
  let e_P₁ : ↥P₁_XII ≃ₜ ↥(univ \ (D₁ ∪ D₂) : Set S) :=
    hι_XII_emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι_XII_range)
  obtain ⟨hXD_surf, _, hXD_bd⟩ :=
    compl_two_open_isSurface hS hD₁_open hD₂_open hOArc_D₁ hOArc_D₂ hout_D₁ hout_D₂ hd_D
  have hP₁_surf : IsSurface ↥P₁_XII := isSurface_of_homeo e_P₁.symm hXD_surf
  let e_pinch := pinchCylHomeo hδ₁_cont hδ₂_cont hδ₁_bd hδ₂_bd
  let j_P₂ : ClosedCylinder → S' := fun p => GluedSpace.inr hb_inj (e_pinch p).val
  have hj_P₂_emb : IsClosedEmbedding j_P₂ :=
    hinr_emb.comp (hA_mid_cl.isClosedEmbedding_subtypeVal.comp e_pinch.isClosedEmbedding)
  have hj_P₂_range : range j_P₂ = P₂_XII := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(e_pinch p).val, (e_pinch p).property, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨e_pinch.symm ⟨q, hq⟩, by dsimp [j_P₂]; rw [e_pinch.apply_symm_apply]⟩
  let e_P₂ : ClosedCylinder ≃ₜ ↥P₂_XII :=
    hj_P₂_emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hj_P₂_range)
  have hP₂_surf : IsSurface ↥P₂_XII := isSurface_of_homeo e_P₂ hCyl_surf
  have m1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  have m2 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  have hj_P₂_cuff₁ : j_P₂ '' range (cylEnd 1 m1) = C_XII 0 := by
    change j_P₂ '' range (cylEnd 1 m1) = GluedSpace.inr hb_inj '' A_cuff₁
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨(e_pinch (cylEnd 1 m1 z)).val, ?_, rfl⟩
      change ((e_pinch (cylEnd 1 m1 z)).val : ClosedCylinder).val.1 =
        1 + δ₁ ((e_pinch (cylEnd 1 m1 z)).val : ClosedCylinder).val.2
      rw [pinchCylHomeo_cylEnd_one]
    · rintro ⟨q, hq, rfl⟩
      refine ⟨cylEnd 1 m1 q.val.2, ⟨q.val.2, rfl⟩, ?_⟩
      dsimp [j_P₂]
      congr 1
      apply Subtype.ext
      rw [pinchCylHomeo_cylEnd_one]
      exact Prod.ext (show 1 + δ₁ q.val.2 = q.val.1 from hq.symm) rfl
  have hj_P₂_cuff₂ : j_P₂ '' range (cylEnd 2 m2) = C_XII 1 := by
    change j_P₂ '' range (cylEnd 2 m2) = GluedSpace.inr hb_inj '' A_cuff₂
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨(e_pinch (cylEnd 2 m2 z)).val, ?_, rfl⟩
      change ((e_pinch (cylEnd 2 m2 z)).val : ClosedCylinder).val.1 =
        2 - δ₂ ((e_pinch (cylEnd 2 m2 z)).val : ClosedCylinder).val.2
      rw [pinchCylHomeo_cylEnd_two]
    · rintro ⟨q, hq, rfl⟩
      refine ⟨cylEnd 2 m2 q.val.2, ⟨q.val.2, rfl⟩, ?_⟩
      dsimp [j_P₂]
      congr 1
      apply Subtype.ext
      rw [pinchCylHomeo_cylEnd_two]
      exact Prod.ext (show 2 - δ₂ q.val.2 = q.val.1 from hq.symm) rfl
  have hiUnion2 : ∀ {α : Type w} (f : Fin 2 → Set α), (⋃ i : Fin 2, f i) = f 0 ∪ f 1 := by
    intro α f
    ext x
    simp [Fin.exists_fin_two]
  have hbd_P₂ : Subtype.val '' bd ↥P₂_XII = ⋃ i : Fin 2, C_XII i := by
    rw [hiUnion2 C_XII, ← hj_P₂_cuff₁, ← hj_P₂_cuff₂, ← image_union, ← bd_cylinder,
      ← image_bd_homeomorph e_P₂, image_image]
    rfl
  have hC0_sub_P₁ : C_XII 0 ⊆ P₁_XII := by
    rintro _ ⟨q, hq, rfl⟩
    exact .inl (.inr ⟨q, le_of_eq hq, rfl⟩)
  have hC1_sub_P₁ : C_XII 1 ⊆ P₁_XII := by
    rintro _ ⟨q, hq, rfl⟩
    exact .inr ⟨q, le_of_eq hq.symm, rfl⟩
  have hP12_union : P₁_XII ∪ P₂_XII = univ := by
    ext x
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    obtain hx1 | ⟨q, rfl⟩ : x ∈ S₁ ∪ S₂ := hU_eq.symm ▸ mem_univ x
    · exact .inl (.inl (.inl hx1))
    · by_cases h1 : q.val.1 ≤ 1 + δ₁ q.val.2
      · exact .inl (.inl (.inr ⟨q, h1, rfl⟩))
      · by_cases h2 : 2 - δ₂ q.val.2 ≤ q.val.1
        · exact .inl (.inr ⟨q, h2, rfl⟩)
        · exact .inr ⟨q, ⟨le_of_not_ge h1, le_of_not_ge h2⟩, rfl⟩
  have hP12_inter : P₁_XII ∩ P₂_XII = ⋃ i : Fin 2, C_XII i := by
    rw [hiUnion2 C_XII]
    ext x
    constructor
    · rintro ⟨hx1, ⟨q, hq_mid, rfl⟩⟩
      rcases hx1 with (⟨y, hy_eq⟩ | ⟨q₁, hq₁, he₁⟩) | ⟨q₂, hq₂, he₂⟩
      · obtain ⟨hq_bd, _⟩ := (GluedSpace.inl_eq_inr hb_inj).mp hy_eq
        rcases handleGlueMap_fst_eq_one_or_two ⟨q, hq_bd⟩ with hr1 | hr2
        · left
          refine ⟨q, ?_, rfl⟩
          change q.val.1 = 1 + δ₁ q.val.2
          linarith [hr1, hq_mid.1, (hδ₁_bd q.val.2).1]
        · right
          refine ⟨q, ?_, rfl⟩
          change q.val.1 = 2 - δ₂ q.val.2
          linarith [hr2, hq_mid.2, (hδ₂_bd q.val.2).1]
      · obtain rfl := GluedSpace.inr_injective hb_inj he₁
        left
        exact ⟨q₁, le_antisymm hq₁ hq_mid.1, rfl⟩
      · obtain rfl := GluedSpace.inr_injective hb_inj he₂
        right
        exact ⟨q₂, le_antisymm hq_mid.2 hq₂, rfl⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · refine ⟨hC0_sub_P₁ ⟨q, hq, rfl⟩, ⟨q, ⟨le_of_eq hq.symm, ?_⟩, rfl⟩⟩
        linarith [show q.val.1 = 1 + δ₁ q.val.2 from hq, (hδ₁_bd q.val.2).2, (hδ₂_bd q.val.2).2]
      · refine ⟨hC1_sub_P₁ ⟨q, hq, rfl⟩, ⟨q, ⟨?_, le_of_eq hq⟩, rfl⟩⟩
        linarith [show q.val.1 = 2 - δ₂ q.val.2 from hq, (hδ₁_bd q.val.2).2, (hδ₂_bd q.val.2).2]
  have hf_injOn_P₁ : Set.InjOn f_XII P₁_XII :=
    fun x₁ hx₁ x₂ hx₂ h => congrArg Subtype.val (@hι_XII_inj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h)
  have hbd_P₁ : Subtype.val '' bd ↥P₁_XII = ⋃ i : Fin 2, C_XII i := by
    rw [hiUnion2 C_XII]
    have hsub1 : Subtype.val '' bd ↥P₁_XII ⊆ P₁_XII := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hsub2 : C_XII 0 ∪ C_XII 1 ⊆ P₁_XII := union_subset hC0_sub_P₁ hC1_sub_P₁
    refine (hf_injOn_P₁.image_eq_image_iff hsub1 hsub2).mp ?_
    rw [image_union, hf_img_C0, hf_img_C1]
    have hbd_e : e_P₁ '' bd ↥P₁_XII = bd ↥(univ \ (D₁ ∪ D₂) : Set S) :=
      image_bd_homeomorph e_P₁
    calc f_XII '' (Subtype.val '' bd ↥P₁_XII)
      _ = Subtype.val '' (e_P₁ '' bd ↥P₁_XII) := by
        rw [← image_comp, ← image_comp]
        rfl
      _ = Subtype.val '' bd ↥(univ \ (D₁ ∪ D₂) : Set S) := by rw [hbd_e]
      _ = subBd D₁ ∪ subBd D₂ := by
        rw [hXD_bd, Subtype.image_preimage_coe]
        refine inter_eq_right.mpr (union_subset ?_ ?_)
        · rw [subBd_eq_frontier, hD₁_open.frontier_eq]
          exact fun x hx => ⟨mem_univ _, fun h => h.elim hx.2 fun h2 =>
            Set.disjoint_left.mp hd (hcl_D₁_sub hx.1) (subset_closure (hD₂_sub h2))⟩
        · rw [subBd_eq_frontier, hD₂_open.frontier_eq]
          exact fun x hx => ⟨mem_univ _, fun h => h.elim (fun h1 =>
            Set.disjoint_left.mp hd (subset_closure (hD₁_sub h1)) (hcl_D₂_sub hx.1)) hx.2⟩
  refine ⟨C_XII, P₁_XII, P₂_XII, ι_XII, ![D₁, D₂], f_XII,
    ⟨?_, inferInstance, ⟨e_P₂.symm.trans closedCylinderHomeoAnnulus⟩⟩,
    fun x hx => .inl (.inl hx),
    fun y => rfl, fun _ => rfl, hι_XII_emb, hD₁_sub, hD₂_sub, hcl_D₁_sub, hcl_D₂_sub,
    ?_, ?_, ?_, ?_, ?_, ?_, hf_img_C0, hf_img_C1, hf_img_P₁, hf_mem_S₁_of_compl⟩
  · refine
      { surface := ⟨hS', hConn'⟩
        isOArc := ?_
        disjoint := ?_
        manifold₁ := hP₁_surf
        manifold₂ := hP₂_surf
        union := hP12_union
        inter := hP12_inter
        bd₁ := hbd_P₁
        bd₂ := hbd_P₂
        surface_hat := hS
        isEmbedding := hι_XII_emb.isEmbedding
        isOpenDisc := fun i => by fin_cases i <;> [exact hD₁_disc; exact hD₂_disc]
        bounds := ?_
        disjoint_D := fun i j hij => by
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact hd_D.mono subset_closure subset_closure
          · exact hd_D.symm.mono subset_closure subset_closure
          · exact (hij rfl).elim
        compl := ?_ }
    · intro i
      fin_cases i
      · change IsOArc (C_XII 0)
        rw [← hj_P₂_cuff₁]
        exact isOArc_image hj_P₂_emb.isEmbedding ⟨(isEmbedding_cylEnd 1 m1).toHomeomorph⟩
      · change IsOArc (C_XII 1)
        rw [← hj_P₂_cuff₂]
        exact isOArc_image hj_P₂_emb.isEmbedding ⟨(isEmbedding_cylEnd 2 m2).toHomeomorph⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · rw [Set.disjoint_left]
        rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, he⟩
        have hq_eq : q₂ = q₁ := GluedSpace.inr_injective hb_inj he
        rw [hq_eq] at hq₂
        linarith [show q₁.val.1 = 1 + δ₁ q₁.val.2 from hq₁, show q₁.val.1 =
            2 - δ₂ q₁.val.2 from hq₂,
          (hδ₁_bd q₁.val.2).2, (hδ₂_bd q₁.val.2).2]
      · rw [Set.disjoint_left]
        rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, he⟩
        have hq_eq : q₂ = q₁ := GluedSpace.inr_injective hb_inj he
        rw [hq_eq] at hq₂
        linarith [show q₁.val.1 = 2 - δ₂ q₁.val.2 from hq₁, show q₁.val.1 =
            1 + δ₁ q₁.val.2 from hq₂,
          (hδ₁_bd q₁.val.2).2, (hδ₂_bd q₁.val.2).2]
      · exact (hij rfl).elim
    · intro i
      fin_cases i
      · change subBd D₁ = ι_XII '' (Subtype.val ⁻¹' (C_XII 0))
        rw [← hf_img_C0]
        ext y
        exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hC0_sub_P₁ hx⟩, hx, rfl⟩,
          by rintro ⟨⟨x, _⟩, hx, rfl⟩; exact ⟨x, hx, rfl⟩⟩
      · change subBd D₂ = ι_XII '' (Subtype.val ⁻¹' (C_XII 1))
        rw [← hf_img_C1]
        ext y
        exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hC1_sub_P₁ hx⟩, hx, rfl⟩,
          by rintro ⟨⟨x, _⟩, hx, rfl⟩; exact ⟨x, hx, rfl⟩⟩
    · rw [hiUnion2 ![D₁, D₂], hι_XII_range]
      ext x
      simp only [mem_compl_iff, mem_sdiff, mem_univ, mem_union, true_and, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      tauto
  · rintro x ⟨(hx1 | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩, hx_not_S₁⟩
    · exact (hx_not_S₁ hx1).elim
    · have hq_not_bd : q ∉ bd ↥ClosedCylinder := fun hbd =>
        hx_not_S₁ ⟨b ⟨q, hbd⟩, (GluedSpace.inl_eq_inr hb_inj).mpr ⟨hbd, rfl⟩⟩
      have hq1 : 1 < q.val.1 := lt_of_le_of_ne q.property.1.1 fun hr1 =>
        hq_not_bd (by rw [bd_cylinder]; exact .inl ⟨q.val.2, Subtype.ext (Prod.ext hr1 rfl)⟩)
      have hq2 : q.val.1 < 2 := by
          linarith [show q.val.1 ≤ 1 + δ₁ q.val.2 from hq, (hδ₁_bd q.val.2).2]
      have hqW : q.val.2 ∉ W_pts := fun hw => by
        have h0 := (hδ₁_zero q.val.2).mpr hw
        linarith [show q.val.1 ≤ 1 + δ₁ q.val.2 from hq]
      exact ⟨q, ⟨hq1, hq2, hqW⟩, rfl⟩
    · have hq_not_bd : q ∉ bd ↥ClosedCylinder := fun hbd =>
        hx_not_S₁ ⟨b ⟨q, hbd⟩, (GluedSpace.inl_eq_inr hb_inj).mpr ⟨hbd, rfl⟩⟩
      have hq1 : 1 < q.val.1 := by
          linarith [show 2 - δ₂ q.val.2 ≤ q.val.1 from hq, (hδ₂_bd q.val.2).2]
      have hq2 : q.val.1 < 2 := lt_of_le_of_ne q.property.1.2 fun hr2 =>
        hq_not_bd (by rw [bd_cylinder]; exact .inr ⟨q.val.2, Subtype.ext (Prod.ext hr2.symm rfl)⟩)
      have hqW : q.val.2 ∉ W_pts := fun hw => by
        have h0 := (hδ₂_zero q.val.2).mpr hw
        linarith [show 2 - δ₂ q.val.2 ≤ q.val.1 from hq]
      exact ⟨q, ⟨hq1, hq2, hqW⟩, rfl⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨cylEnd 1 m1 z, ?_, rfl⟩
    change (1 : ℝ) = 1 + δ₁ z
    linarith [(hδ₁_zero z).mpr hz]
  · rintro _ ⟨⟨q, hq, rfl⟩, hnot_W⟩
    have hqW : q.val.2 ∉ W_pts := fun hw => hnot_W ⟨cylEnd 1 m1 q.val.2, ⟨q.val.2, hw, rfl⟩, by
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · change (1 : ℝ) = q.val.1
        linarith [show q.val.1 = 1 + δ₁ q.val.2 from hq, (hδ₁_zero q.val.2).mpr hw]
      · rfl⟩
    have hpos : 0 < δ₁ q.val.2 := lt_of_le_of_ne (hδ₁_bd q.val.2).1 fun h0 =>
      hqW ((hδ₁_zero q.val.2).mp h0.symm)
    exact ⟨q, ⟨by linarith [show q.val.1 = 1 + δ₁ q.val.2 from hq],
      by linarith [show q.val.1 = 1 + δ₁ q.val.2 from hq, (hδ₁_bd q.val.2).2], hqW⟩, rfl⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨cylEnd 2 m2 z, ?_, rfl⟩
    change (2 : ℝ) = 2 - δ₂ z
    linarith [(hδ₂_zero z).mpr hz]
  · rintro _ ⟨⟨q, hq, rfl⟩, hnot_W⟩
    have hqW : q.val.2 ∉ W_pts := fun hw => hnot_W ⟨cylEnd 2 m2 q.val.2, ⟨q.val.2, hw, rfl⟩, by
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · change (2 : ℝ) = q.val.1
        linarith [show q.val.1 = 2 - δ₂ q.val.2 from hq, (hδ₂_zero q.val.2).mpr hw]
      · rfl⟩
    have hpos : 0 < δ₂ q.val.2 := lt_of_le_of_ne (hδ₂_bd q.val.2).1 fun h0 =>
      hqW ((hδ₂_zero q.val.2).mp h0.symm)
    exact ⟨q, ⟨by linarith [show q.val.1 = 2 - δ₂ q.val.2 from hq, (hδ₂_bd q.val.2).2],
      by linarith [show q.val.1 = 2 - δ₂ q.val.2 from hq], hqW⟩, rfl⟩
  · rintro z hz _ ⟨p, rfl, rfl⟩
    refine ⟨p, ⟨?_, ?_⟩, rfl⟩
    · linarith [p.property.1.1, (hδ₁_zero p.val.2).mpr hz]
    · linarith [p.property.1.2, (hδ₂_zero p.val.2).mpr hz]

/-! ## 3. Proof of Graph Minors XV, (3.5) -/

/-- Any rigid drawing `H'` with `H'.U.Nonempty` on a connected closed surface `S'` is 2-cell. -/
theorem isTwoCell_of_isRigid {S' : Type w} [TopologicalSpace S'] [T2Space S']
    (hS' : IsClosedSurface S') [hConn' : ConnectedSpace S']
    {H' : Drawing S'} (hRigid : IsRigid H') (hU_ne : H'.U.Nonempty) :
    (PaintingOrDrawing.drawing H').IsTwoCell := by
  have : LocallyConnectedSpace S' := IsClosedSurface.locallyConnectedSpace hS'
  refine ⟨hConn', fun r hr => ?_⟩
  have h_od := open_disc S' r hS' hConn'
    ⟨GM11.region_nonempty hr, GM11.region_isPreconnected hr⟩ (GM11.region_isOpen hr)
    (fun F hFr hF => by
      have hFU_emp : F ∩ H'.U = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x ⟨hxF, hxU⟩ => GM11.region_subset hr (hFr hxF) hxU
      have hFU : F ∩ H'.U ⊆ H'.V := by rw [hFU_emp]; exact empty_subset _
      have hFV_emp : F ∩ H'.V = ∅ :=
        eq_empty_of_subset (inter_subset_inter_right F H'.V_subset_U) hFU_emp
      have hFV_card : (F ∩ H'.V).ncard ≤ 2 := by rw [hFV_emp, Set.ncard_empty]; omega
      obtain ⟨Δ, hΔ, hbd_Δ, hDial_cases⟩ := hRigid F hF hFU hFV_card
      have hΔ_disj : Disjoint Δ H'.U := by
        rcases hDial_cases with h1 | ⟨u₁, u₂, hu12, hJV_eq, _⟩
        · exact disjoint_left.mpr fun x hxΔ hxU =>
            (eq_empty_iff_forall_notMem.mp hFU_emp x) ⟨h1 ⟨hxΔ, hxU⟩, hxU⟩
        · exfalso
          have h1 : (F ∩ H'.V).ncard = 0 := by rw [hFV_emp, Set.ncard_empty]
          have h2 : (F ∩ H'.V).ncard = 2 := by rw [hJV_eq, Set.ncard_pair hu12]
          omega
      obtain ⟨φ⟩ := hF
      have hpF : (φ 1).val ∈ F := (φ 1).property
      have hpΔ : (φ 1).val ∈ Δ := by
        have hp_bd : (φ 1).val ∈ subBd Δ := hbd_Δ ▸ hpF
        exact hΔ.isClosed.closure_subset hp_bd.1
      have hΔ_r : Δ ⊆ r :=
        GM11.subset_region hr hΔ.isPathConnected.isConnected.isPreconnected hΔ_disj hpΔ (hFr hpF)
      exact ⟨Δ, hΔ_r, hΔ, (GM14.IsClosedDisc.subBd_eq_discBd hS' hΔ).symm.trans hbd_Δ⟩)
  rcases h_od with ⟨_, hr_univ⟩ | hr_disc
  · exfalso
    obtain ⟨x, hx⟩ := hU_ne
    exact GM11.region_subset hr (hr_univ ▸ mem_univ x) hx
  · exact hr_disc

/-- Lifting `exists_striped_disc_in_closedCylinder` to `S₂ = range (GluedSpace.inr hb_inj)` when a
closed subset `K_sub ⊆ S₂` avoids at least one radial line `L i₀`. -/
theorem exists_striped_disc_in_S₂ {S : Type w} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) {Λ₁ Λ₂ : Set S}
    (hΛ₁_open : IsOpen Λ₁) (hΛ₂_open : IsOpen Λ₂)
    (hd : Disjoint (closure Λ₁) (closure Λ₂))
    (g₁ : Circle ≃ₜ ↥(subBd Λ₁)) (g₂ : Circle ≃ₜ ↥(subBd Λ₂))
    (hb_inj : Function.Injective (handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂))
    {φ : ℕ} {w : Fin φ → Circle} (hw_inj : Function.Injective w)
    {a' b' : Fin φ → GluedSpace hb_inj}
    (ha' : ∀ i, a' i = GluedSpace.inr hb_inj (cylEnd 1 (by norm_num) (w i)))
    (hb' : ∀ i, b' i = GluedSpace.inr hb_inj (cylEnd 2 (by norm_num) (w i)))
    {L : Fin φ → Set (GluedSpace hb_inj)}
    (hL : ∀ i, L i = GluedSpace.inr hb_inj '' {p : ClosedCylinder | p.val.2 = w i})
    {H_path : Fin φ → Drawing (GluedSpace hb_inj)}
    (hH_path_U : ∀ i, (H_path i).U = L i)
    {H' : Drawing (GluedSpace hb_inj)}
    (hS₂_U : range (GluedSpace.inr hb_inj) ∩ H'.U ⊆
      (range (GluedSpace.inl hb_inj) ∩ range (GluedSpace.inr hb_inj)) ∪ ⋃ i : Fin φ, L i)
    {K_sub : Set (GluedSpace hb_inj)} (hK_sub_cl : IsClosed K_sub)
    (hK_sub_S₂ : K_sub ⊆ range (GluedSpace.inr hb_inj))
    (i₀ : Fin φ) (hK_sub_disj : Disjoint K_sub (L i₀)) :
    let S₁ : Set (GluedSpace hb_inj) := range (GluedSpace.inl hb_inj)
    let S₂ : Set (GluedSpace hb_inj) := range (GluedSpace.inr hb_inj)
    ∃ D : Set (GluedSpace hb_inj),
      D ⊆ S₂ ∧
      IsClosedDisc D ∧
      K_sub ⊆ D ∧
      D ∩ (S₁ ∩ S₂) ⊆ discBd D ∧
      D ∩ H'.U ⊆ (D ∩ (S₁ ∩ S₂)) ∪ ⋃ j : {i : Fin φ // i ≠ i₀}, (H_path j.val).U ∧
      ∀ j : {i : Fin φ // i ≠ i₀},
        (H_path j.val).U ⊆ D ∧
        (H_path j.val).U ∩ discBd D = {a' j.val, b' j.val} := by
  have : CompactSpace S := hS.1
  have hX_closed : IsClosed (univ \ (Λ₁ ∪ Λ₂) : Set S) :=
    isClosed_univ.sdiff (hΛ₁_open.union hΛ₂_open)
  have : CompactSpace ↥(univ \ (Λ₁ ∪ Λ₂) : Set S) :=
    isCompact_iff_compactSpace.mp hX_closed.isCompact
  have : CompactSpace ClosedCylinder :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  have hb_cont := continuous_handleGlueMap hΛ₁_open hΛ₂_open hd g₁ g₂
  have : T2Space (GluedSpace hb_inj) :=
    GluedSpace.t2Space (isClosed_bd ↥ClosedCylinder) hb_cont hb_inj
  have hinr_emb : IsClosedEmbedding (GluedSpace.inr hb_inj) :=
    (GluedSpace.continuous_inr hb_inj).isClosedEmbedding (GluedSpace.inr_injective hb_inj)
  obtain ⟨θ₀, _, hθ₀⟩ : w i₀ ∈ Circle.exp '' Icc 0 (0 + 2 * Real.pi) :=
    circle_exp_surjOn_Icc 0 ▸ mem_univ (w i₀)
  let K_all : Set ClosedCylinder :=
    (GluedSpace.inr hb_inj ⁻¹' K_sub) ∪
      ⋃ j : {i : Fin φ // i ≠ i₀}, {p : ClosedCylinder | p.val.2 = w j.val}
  have hK_all_cl : IsClosed K_all := by
    refine (hK_sub_cl.preimage (GluedSpace.continuous_inr hb_inj)).union ?_
    exact isClosed_iUnion_of_finite fun j =>
      isClosed_eq (continuous_snd.comp continuous_subtypeVal) continuous_const
  have hK_all_disj : Disjoint K_all {p : ClosedCylinder | p.val.2 = Circle.exp θ₀} := by
    rw [hθ₀]
    refine Set.disjoint_left.mpr ?_
    rintro p (hp_sub | hp_rad) hp_i₀
    · have hp_L : GluedSpace.inr hb_inj p ∈ L i₀ := by
        rw [hL i₀]
        exact ⟨p, hp_i₀, rfl⟩
      exact Set.disjoint_left.mp hK_sub_disj hp_sub hp_L
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp_rad
      exact j.property (hw_inj (hj.symm.trans hp_i₀))
  obtain ⟨D_cyl, ⟨ψ_cyl⟩, hK_sub_D_cyl, hD_cyl_disj, hbd_sub_D_cyl, hrad_D_cyl⟩ :=
    exists_striped_disc_in_closedCylinder θ₀ hK_all_cl hK_all_disj
  let D : Set (GluedSpace hb_inj) := GluedSpace.inr hb_inj '' D_cyl
  have hD_S₂ : D ⊆ range (GluedSpace.inr hb_inj) := image_subset_range _ _
  let f_D : ↥D_cyl → GluedSpace hb_inj := fun p => GluedSpace.inr hb_inj p.val
  have hf_D_emb : IsEmbedding f_D := hinr_emb.isEmbedding.comp IsEmbedding.subtypeVal
  have hf_D_range : range f_D = D := by
    ext x
    exact ⟨by rintro ⟨p, rfl⟩; exact ⟨p.val, p.property, rfl⟩,
      by rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩⟩
  let e_D : ↥D_cyl ≃ₜ ↥D := hf_D_emb.toHomeomorph.trans (Homeomorph.setCongr hf_D_range)
  have hD_disc : IsClosedDisc D := ⟨ψ_cyl.trans e_D⟩
  have hdiscBd_D : discBd D = GluedSpace.inr hb_inj '' discBd D_cyl := by
    change Subtype.val '' bd ↥D = GluedSpace.inr hb_inj '' (Subtype.val '' bd ↥D_cyl)
    rw [← image_bd_homeomorph e_D, image_image, image_image]
    rfl
  refine ⟨D, hD_S₂, hD_disc, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, rfl⟩ := hK_sub_S₂ hx
    exact ⟨p, hK_sub_D_cyl (.inl hx), rfl⟩
  · rintro _ ⟨⟨p, hpD, rfl⟩, ⟨y, hy_eq⟩, _⟩
    obtain ⟨hp_bd, _⟩ := (GluedSpace.inl_eq_inr hb_inj).mp hy_eq
    rw [hdiscBd_D]
    exact ⟨p, hbd_sub_D_cyl ⟨hpD, hp_bd⟩, rfl⟩
  · rintro x ⟨hxD, hxU⟩
    rcases hS₂_U ⟨hD_S₂ hxD, hxU⟩ with hx12 | hxL
    · exact .inl ⟨hxD, hx12⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxL
      by_cases hi : i = i₀
      · subst hi
        obtain ⟨p, hpD, rfl⟩ := hxD
        rw [hL i] at hxi
        obtain ⟨q, hq_w, hq_eq⟩ := hxi
        have hpq := GluedSpace.inr_injective hb_inj hq_eq
        subst hpq
        exact (Set.disjoint_left.mp hD_cyl_disj hpD (hθ₀.symm ▸ hq_w)).elim
      · right
        refine mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
        rwa [hH_path_U i]
  · intro j
    have hsub_j : {p : ClosedCylinder | p.val.2 = w j.val} ⊆ K_all :=
      fun p hp => .inr (mem_iUnion.mpr ⟨j, hp⟩)
    obtain ⟨hj_sub, hj_bd⟩ := hrad_D_cyl (w j.val) hsub_j
    rw [hH_path_U j.val, hL j.val, hdiscBd_D, ha' j.val, hb' j.val]
    refine ⟨image_mono hj_sub, ?_⟩
    rw [← Set.image_inter (GluedSpace.inr_injective hb_inj), hj_bd, image_pair]

/-- Truncation of a respectful tangle in a drawing (Graph Minors XV, Section 3, page 120). -/
theorem isRespectfulDrawingTangle_truncation {S : Type w} [TopologicalSpace S]
    {H : Drawing S} {θ θ₁ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hResp : IsRespectfulDrawingTangle H θ T) (h1 : 1 ≤ θ₁) (hle : θ₁ ≤ θ) :
    IsRespectfulDrawingTangle H θ₁ (GM10.truncation T θ₁) := by
  rcases hResp with ⟨hTwoCell, hTangle, hConn, hOArc⟩
  refine ⟨hTwoCell, hTangle.truncation h1 hle, hConn, fun F hF_oarc hF_norm hF_card => ?_⟩
  obtain ⟨Δ, hΔ_disc, hΔ_bd, hΔ_mem⟩ :=
    hOArc F hF_oarc hF_norm (lt_of_lt_of_le hF_card hle)
  refine ⟨Δ, hΔ_disc, hΔ_bd, hΔ_mem, ?_⟩
  let Γ := PaintingOrDrawing.drawing H
  have hsub : ((Γ.inter Δ) ∩ (Γ.interOutside Δ)).vertexSet ⊆ F ∩ H.V := by
    rintro v ⟨⟨hvV, hvΔ⟩, ⟨_, hvOut⟩⟩
    have hv_bd : v ∈ subBd Δ := ⟨subset_closure hvΔ, hvOut⟩
    rw [hΔ_bd] at hv_bd
    exact ⟨hv_bd, hvV⟩
  have hfin : (F ∩ H.V).Finite := H.toHypergraph.vertexSet_finite.subset inter_subset_right
  exact (ncard_le_ncard hsub hfin).trans_lt hF_card

/-- Truncation of a controlling tangle (Graph Minors XV, Section 3, page 120). -/
theorem isControllingTangle_truncation {α : Type u} {β : Type v}
    {S : Type w} [TopologicalSpace S]
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ θ₁ : ℕ} {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (h : IsControllingTangle G H η θ_star θ T_star T) (h1 : 1 ≤ θ₁) (hle : θ₁ ≤ θ) :
    IsControllingTangle G H η θ_star θ₁ T_star (GM10.truncation T θ₁) where
  theta_le := hle.trans h.theta_le
  isTangle_star := h.isTangle_star
  isTangle_H := h.isTangle_H.truncation h1 hle
  controls A B hsep hlt A_H B_H hrest := by
    have hlt_θ : separationOrder A B < θ := lt_of_lt_of_le hlt hle
    have hiff := h.controls hsep hlt_θ hrest
    constructor
    · intro hAB
      have hAB_H : (A_H, B_H) ∈ T := hiff.mp hAB
      refine ⟨hAB_H, ?_⟩
      have hsub : A_H.vertexSet ∩ B_H.vertexSet ⊆ η.vMap ⁻¹' (A.vertexSet ∩ B.vertexSet) := by
        intro x ⟨hxA, hxB⟩
        have hxA' : η.vMap x ∈ A.vertexSet ∩ V(η.imageGraph) := by
          rw [← hrest.2.1]
          exact mem_image_of_mem _ hxA
        have hxB' : η.vMap x ∈ B.vertexSet ∩ V(η.imageGraph) := by
          rw [← hrest.2.2.2.1]
          exact mem_image_of_mem _ hxB
        exact ⟨hxA'.1, hxB'.1⟩
      have hcard_le : separationOrder A_H B_H ≤ separationOrder A B := by
        have hfin : (A.vertexSet ∩ B.vertexSet).Finite := (A ∩ B).vertexSet_finite
        have hinj : InjOn η.vMap (A_H.vertexSet ∩ B_H.vertexSet) :=
          η.bijOn_v.injOn.mono (inter_subset_left.trans hrest.1.left_le.vertexSet_subset)
        calc
          separationOrder A_H B_H = (A_H.vertexSet ∩ B_H.vertexSet).ncard := rfl
          _ = (η.vMap '' (A_H.vertexSet ∩ B_H.vertexSet)).ncard := (hinj.ncard_image).symm
          _ ≤ (A.vertexSet ∩ B.vertexSet).ncard :=
            ncard_le_ncard (image_subset_iff.mpr hsub) hfin
          _ = separationOrder A B := rfl
      exact lt_of_le_of_lt hcard_le hlt
    · intro hAB_H
      exact hiff.mpr hAB_H.1

end PaperLib.GraphMinor.GM15
end
