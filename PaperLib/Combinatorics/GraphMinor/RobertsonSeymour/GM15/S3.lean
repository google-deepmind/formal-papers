/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Cited
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S12
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.DrawingOps
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.OArcCircuit
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialAccess
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialChord
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S6c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ArcTools
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CutLift
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscUnion

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Part1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14
universe u v w

/-- **Graph Minors XV, (3.2)** (pages 119–120):
Gluing lemma for rigidity of a drawing `H` across a decomposition `Σ = Σ₁ ∪ Σ₂`. -/
theorem theorem_3_2_proof : GM15Theorem32Statement.{w} := by
  intro S _ _ S_hat _ _ t C P₁ P₂ ι D H H₁ X
    hSplit hCap hInterU hX hCond1 hCond2 hCond3 hCond4 F hF hFU hFV
  have hS : IsClosedSurface S := hSplit.surface.1
  have hS_hat : IsClosedSurface S_hat := hSplit.surface_hat
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have : LocallyConnectedSpace S_hat := IsClosedSurface.locallyConnectedSpace hS_hat
  have : CompactSpace P₁ := hSplit.manifold₁.1
  have : CompactSpace P₂ := hSplit.manifold₂.1
  have hP₁_comp : IsCompact P₁ := isCompact_iff_compactSpace.mpr inferInstance
  have hP₂_comp : IsCompact P₂ := isCompact_iff_compactSpace.mpr inferInstance
  have hP₁_cl : IsClosed P₁ := hP₁_comp.isClosed
  have hP₂_cl : IsClosed P₂ := hP₂_comp.isClosed
  have hRange_comp : IsCompact (range ι) := isCompact_range hSplit.isEmbedding.continuous
  have hRange_cl : IsClosed (range ι) := hRange_comp.isClosed
  by_cases hF₂ : F ⊆ P₂
  · obtain ⟨Δ, _, hDial⟩ := hCond3 F hF₂ hF hFU hFV
    exact ⟨Δ, hDial⟩
  obtain ⟨x₁, hx₁F, hx₁_not_P₂⟩ := not_subset.mp hF₂
  have hx₁P₁ : x₁ ∈ P₁ := (eq_univ_iff_forall.mp hSplit.union x₁).resolve_right hx₁_not_P₂
  let p₀ : P₁ := ⟨x₁, hx₁P₁⟩
  let f : S → S_hat := cappedFwd P₁ ι p₀
  let g : S_hat → S := cappedInv P₁ ι hSplit.isEmbedding p₀
  have hf_cont : ContinuousOn f P₁ := continuousOn_cappedFwd hSplit.isEmbedding p₀
  have hg_cont : ContinuousOn g (range ι) := continuousOn_cappedInv hSplit.isEmbedding p₀
  have hfg_inv : LeftInvOn g f P₁ := leftInvOn_cappedInv
  have hgf_inv : LeftInvOn f g (range ι) := leftInvOn_cappedFwd
  have hf_maps : MapsTo f P₁ (range ι) := mapsTo_cappedFwd
  have hg_maps : MapsTo g (range ι) P₁ := mapsTo_cappedInv
  have hf_inj : InjOn f P₁ := hfg_inv.injOn
  have hg_inj : InjOn g (range ι) := hgf_inv.injOn
  have hH₁_U : H₁.U = f '' (H.U ∩ P₁) :=
    hCap.1.trans (cappedFwd_image_inter_P₁ H.U).symm
  have hH₁_V : H₁.V = f '' (H.V ∩ P₁) :=
    hCap.2.trans (cappedFwd_image_inter_P₁ H.V).symm
  have hH₁_U_sub : H₁.U ⊆ range ι :=
    hH₁_U ▸ (hf_maps.mono inter_subset_right Subset.rfl).image_subset
  have hH₁_V_sub : H₁.V ⊆ range ι := H₁.V_subset_U.trans hH₁_U_sub
  have hCi_sub : ∀ i, C i ⊆ P₁ ∩ P₂ := fun i => hSplit.inter.symm ▸ subset_iUnion C i
  have hCi_P₁ : ∀ i, C i ⊆ P₁ := fun i => (hCi_sub i).trans inter_subset_left
  have hCi_U : ∀ i, C i ⊆ H.U := fun i => (hCi_sub i).trans hInterU
  have hDi_bd : ∀ i, subBd (D i) = f '' C i := fun i =>
    (hSplit.bounds i).trans (cappedFwd_image_eq_of_subset (hCi_P₁ i)).symm
  have hDi_bd_range : ∀ i, subBd (D i) ⊆ range ι := fun i =>
    hDi_bd i ▸ (hf_maps.mono (hCi_P₁ i) Subset.rfl).image_subset
  have hDi_bd_U : ∀ i, subBd (D i) ⊆ H₁.U := fun i => by
    rw [hDi_bd i, hH₁_U]
    exact image_mono (subset_inter (hCi_U i) (hCi_P₁ i))
  have hDi_bd_oArc : ∀ i, IsOArc (subBd (D i)) := fun i => by
    rw [hDi_bd i]
    exact (hSplit.isOArc i).image (hf_cont.mono (hCi_P₁ i))
      (hg_cont.mono (hDi_bd i ▸ hDi_bd_range i)) (hfg_inv.mono (hCi_P₁ i))
  have hDi_disj_range : ∀ i, Disjoint (D i) (range ι) := fun i =>
    disjoint_compl_left.mono_left (hSplit.compl ▸ subset_iUnion D i)
  have hDi_disj_U : ∀ i, Disjoint (D i) H₁.U := fun i =>
    (hDi_disj_range i).mono_right hH₁_U_sub
  have hDisc_sub_range : ∀ {Δ_hat : Set S_hat}, IsClosedDisc Δ_hat → subBd Δ_hat ⊆ range ι →
      (∀ i : Fin t, ¬ (subBd (D i) ⊆ Δ_hat ∩ H₁.U)) → Δ_hat ⊆ range ι := by
    intro Δ_hat hΔ_hat hbd_range hno y hy
    by_contra hy_not
    have hy_iUnion : y ∈ ⋃ i, D i := hSplit.compl ▸ hy_not
    obtain ⟨i, hyDi⟩ := mem_iUnion.mp hy_iUnion
    have hdis_fr : Disjoint (D i) (frontier Δ_hat) := by
      rw [← subBd_eq_frontier]
      exact (hDi_disj_range i).mono_right hbd_range
    have hDi_sub : D i ⊆ Δ_hat :=
      GM14.subset_of_disjoint_frontier
        (hSplit.isOpenDisc i).isPathConnected.isConnected.isPreconnected
        hΔ_hat.isClosed hdis_fr hyDi hy
    have hbdDi_sub : subBd (D i) ⊆ Δ_hat :=
      Subset.trans (fun _ hz => hz.1) (hΔ_hat.isClosed.closure_subset_iff.mpr hDi_sub)
    exact hno i (subset_inter hbdDi_sub (hDi_bd_U i))
  have hPullback_disc : ∀ {Δ_hat : Set S_hat}, IsClosedDisc Δ_hat → Δ_hat ⊆ range ι →
      IsClosedDisc (g '' Δ_hat) ∧ subBd (g '' Δ_hat) = g '' subBd Δ_hat ∧ g '' Δ_hat ⊆ P₁ := by
    intro Δ_hat hΔ_hat hΔ_range
    have hsub_P₁ : g '' Δ_hat ⊆ P₁ := (hg_maps.mono hΔ_range Subset.rfl).image_subset
    obtain ⟨hDisc, hdiscBd⟩ :=
      hΔ_hat.image (hg_cont.mono hΔ_range) (hf_cont.mono hsub_P₁) (hgf_inv.mono hΔ_range)
    refine ⟨hDisc, ?_, hsub_P₁⟩
    rw [IsClosedDisc.subBd_eq_discBd hS hDisc, hdiscBd,
      ← IsClosedDisc.subBd_eq_discBd hS_hat hΔ_hat]
  by_cases hF₁ : F ⊆ P₁
  · let F_hat : Set S_hat := f '' F
    have hF_hat_range : F_hat ⊆ range ι := (hf_maps.mono hF₁ Subset.rfl).image_subset
    have hF_hat_oArc : IsOArc F_hat :=
      hF.image (hf_cont.mono hF₁) (hg_cont.mono hF_hat_range) (hfg_inv.mono hF₁)
    have hF_hat_U : F_hat ∩ H₁.U = f '' (F ∩ H.U) := by
      rw [hH₁_U, ← hf_inj.image_inter hF₁ inter_subset_right]
      congr 1; ext x; exact ⟨fun ⟨hxF, hxU, _⟩ => ⟨hxF, hxU⟩, fun ⟨hxF, hxU⟩ => ⟨hxF, hxU, hF₁ hxF⟩⟩
    have hF_hat_V : F_hat ∩ H₁.V = f '' (F ∩ H.V) := by
      rw [hH₁_V, ← hf_inj.image_inter hF₁ inter_subset_right]
      congr 1; ext x; exact ⟨fun ⟨hxF, hxV, _⟩ => ⟨hxF, hxV⟩, fun ⟨hxF, hxV⟩ => ⟨hxF, hxV, hF₁ hxF⟩⟩
    have hF_hat_UV : F_hat ∩ H₁.U ⊆ H₁.V := by
      rw [hF_hat_U, hH₁_V]
      exact image_mono fun x hx => ⟨hFU hx, hF₁ hx.1⟩
    have hF_hat_card : (F_hat ∩ H₁.V).ncard ≤ 2 := by
      rw [hF_hat_V]
      exact (Set.ncard_image_le (H.finite_V.subset inter_subset_right)).trans hFV
    obtain ⟨Δ_hat, hDial_hat, _⟩ := hCond2 F_hat hF_hat_oArc hF_hat_UV hF_hat_card
    have hΔ_hat_inter_U : (H₁.interSet Δ_hat).U = H₁.U ∩ Δ_hat :=
      (GM14.interSet_V_and_U hDial_hat.1.isClosed (hDial_hat.2.1 ▸ hF_hat_UV)).2
    have hΔ_hat_range : Δ_hat ⊆ range ι := by
      refine hDisc_sub_range hDial_hat.1 (hDial_hat.2.1.symm ▸ hF_hat_range) fun i hsub => ?_
      rcases hDial_hat.2.2 with hsubF | ⟨u', v', hu'v', _, hPath⟩
      · have hfin : (subBd (D i)).Finite :=
          H₁.finite_V.subset (hsub.trans (fun z hz => hF_hat_UV ⟨hsubF hz, hz.2⟩))
        exact GM11.infinite_of_isOArc (hDi_bd_oArc i) hfin
      · have hLine : IsLineWithEnds (H₁.interSet Δ_hat).U u' v' :=
          GM14.isLine_of_isPathBetween hPath hu'v'
        have hsub' : subBd (D i) ⊆ (H₁.interSet Δ_hat).U := by
          rw [hΔ_hat_inter_U, Set.inter_comm]
          exact hsub
        exact not_isOArc_subset_isLineWithEnds (hDi_bd_oArc i) hLine hsub'
    obtain ⟨hΔ_disc, hΔ_bd, hΔ_P₁⟩ := hPullback_disc hDial_hat.1 hΔ_hat_range
    let Δ : Set S := g '' Δ_hat
    have hΔ_bd_eq : subBd Δ = F := by
      rw [hΔ_bd, hDial_hat.2.1]
      exact (hfg_inv.mono hF₁).image_image
    have hΔ_inter_U : (H.interSet Δ).U = H.U ∩ Δ :=
      (GM14.interSet_V_and_U hΔ_disc.isClosed (hΔ_bd_eq ▸ hFU)).2
    have hΔ_U : (H.interSet Δ).U = g '' (H₁.interSet Δ_hat).U := by
      rw [hΔ_inter_U, hΔ_hat_inter_U, hH₁_U]
      have h1 : f '' (H.U ∩ P₁) ∩ Δ_hat = f '' (H.U ∩ Δ) := by
        ext y
        constructor
        · rintro ⟨⟨x, ⟨hxU, hxP₁⟩, rfl⟩, hyΔ⟩
          exact ⟨x, ⟨hxU, f x, hyΔ, hfg_inv hxP₁⟩, rfl⟩
        · rintro ⟨_, ⟨hxU, z, hzΔ, rfl⟩, rfl⟩
          exact ⟨⟨g z, ⟨hxU, hΔ_P₁ (mem_image_of_mem g hzΔ)⟩, rfl⟩,
            (hgf_inv (hΔ_hat_range hzΔ)).symm ▸ hzΔ⟩
      rw [h1]
      exact (hfg_inv.mono (inter_subset_right.trans hΔ_P₁)).image_image.symm
    have hΔ_V : (H.interSet Δ).V = g '' (H₁.interSet Δ_hat).V := by
      rw [interSet_V_of_isClosed H hΔ_disc.isClosed,
        interSet_V_of_isClosed H₁ hDial_hat.1.isClosed, hH₁_V]
      have h1 : f '' (H.V ∩ P₁) ∩ Δ_hat = f '' (H.V ∩ Δ) := by
        ext y
        constructor
        · rintro ⟨⟨x, ⟨hxV, hxP₁⟩, rfl⟩, hyΔ⟩
          exact ⟨x, ⟨hxV, f x, hyΔ, hfg_inv hxP₁⟩, rfl⟩
        · rintro ⟨_, ⟨hxV, z, hzΔ, rfl⟩, rfl⟩
          exact ⟨⟨g z, ⟨hxV, hΔ_P₁ (mem_image_of_mem g hzΔ)⟩, rfl⟩,
            (hgf_inv (hΔ_hat_range hzΔ)).symm ▸ hzΔ⟩
      rw [h1]
      exact (hfg_inv.mono (inter_subset_right.trans hΔ_P₁)).image_image.symm
    refine ⟨Δ, hΔ_disc, hΔ_bd_eq, ?_⟩
    rcases hDial_hat.2.2 with hsubF | ⟨u', v', hu'v', hFV_hat, hPath⟩
    · left
      have h1 : (H.interSet Δ).U ⊆ g '' F_hat := by
        rw [hΔ_U, hΔ_hat_inter_U, Set.inter_comm]
        exact image_mono hsubF
      rw [hΔ_inter_U, Set.inter_comm, (hfg_inv.mono hF₁).image_image] at h1
      exact h1
    · right
      have hu'_range : u' ∈ range ι := by
        have hu'V : u' ∈ F_hat ∩ H₁.V := hFV_hat ▸ Or.inl rfl
        exact hH₁_V_sub hu'V.2
      have hv'_range : v' ∈ range ι := by
        have hv'V : v' ∈ F_hat ∩ H₁.V := hFV_hat ▸ Or.inr rfl
        exact hH₁_V_sub hv'V.2
      have hguv : g u' ≠ g v' := fun h => hu'v' (hg_inj hu'_range hv'_range h)
      have hFV_eq : F ∩ H.V = {g u', g v'} := by
        have h1 : g '' (F_hat ∩ H₁.V) = F ∩ H.V := by
          rw [hF_hat_V]
          exact (hfg_inv.mono (inter_subset_left.trans hF₁)).image_image
        rw [← h1, hFV_hat]
        simp [image_insert_eq]
      have hQ_sub : (H₁.interSet Δ_hat).U ⊆ range ι := by
        rw [hΔ_hat_inter_U]
        exact inter_subset_left.trans hH₁_U_sub
      have hPath_S : (H.interSet Δ).IsPathBetween (g u') (g v') :=
        isPathBetween_of_image hRange_comp hg_cont
          (hf_cont.mono (hg_maps.image_subset))
          hgf_inv hQ_sub hΔ_U hΔ_V hPath
      exact ⟨g u', g v', hguv, hFV_eq, hPath_S⟩
  -- Case 3: `F` meets both `P₁ \ P₂` and `P₂ \ P₁`.
  have hfrP₁ : frontier P₁ ⊆ P₁ ∩ P₂ := by
    rintro z ⟨hz₁, hz₂⟩
    refine ⟨hP₁_cl.closure_eq ▸ hz₁, by_contra fun hzP₂ => hz₂ ?_⟩
    exact interior_maximal (fun w hw => (eq_univ_iff_forall.mp hSplit.union w).resolve_right hw)
      hP₂_cl.isOpen_compl hzP₂
  have hfrP₂ : frontier P₂ ⊆ P₁ ∩ P₂ := by
    rintro z ⟨hz₁, hz₂⟩
    refine ⟨by_contra fun hzP₁ => hz₂ ?_, hP₂_cl.closure_eq ▸ hz₁⟩
    exact interior_maximal (fun w hw => (eq_univ_iff_forall.mp hSplit.union w).resolve_left hw)
      hP₁_cl.isOpen_compl hzP₁
  obtain ⟨x₂, hx₂F, hx₂_not_P₁⟩ := not_subset.mp hF₁
  have hx₂P₂ : x₂ ∈ P₂ := (eq_univ_iff_forall.mp hSplit.union x₂).resolve_left hx₂_not_P₁
  have hx₁₂ : x₁ ≠ x₂ := fun h => hx₂_not_P₁ (h ▸ hx₁P₁)
  obtain ⟨A₁, A₂, hA₁, hA₂, hA_union, hA_inter⟩ := hF.lines hx₁F hx₂F hx₁₂
  have hA_meets : ∀ {A : Set S}, IsLineWithEnds A x₁ x₂ →
      ∃ w ∈ A ∩ (P₁ ∩ P₂), w ∉ ({x₁, x₂} : Set S) := by
    intro A hA
    obtain ⟨hx₁A, hx₂A⟩ := ends_mem_of_isLineWithEnds hA
    have hne : (A ∩ frontier P₁).Nonempty := by
      by_contra h
      have hdis : Disjoint A (frontier P₁) := disjoint_iff_inter_eq_empty.mpr
          (not_nonempty_iff_eq_empty.mp h)
      exact hx₂_not_P₁ (GM14.subset_of_disjoint_frontier (isPreconnected_of_isLineWithEnds hA)
        hP₁_cl hdis hx₁A hx₁P₁ hx₂A)
    obtain ⟨w, hwA, hwfr⟩ := hne
    have hw12 : w ∈ P₁ ∩ P₂ := hfrP₁ hwfr
    refine ⟨w, ⟨hwA, hw12⟩, ?_⟩
    rintro (rfl | rfl)
    · exact hx₁_not_P₂ hw12.2
    · exact hx₂_not_P₁ hw12.1
  obtain ⟨u, ⟨huA₁, hu12⟩, hu_not_x⟩ := hA_meets hA₁
  obtain ⟨v, ⟨hvA₂, hv12⟩, hv_not_x⟩ := hA_meets hA₂
  have huv : u ≠ v := fun h => hu_not_x (hA_inter ▸ ⟨huA₁, h ▸ hvA₂⟩)
  have huF : u ∈ F := hA_union ▸ Or.inl huA₁
  have hvF : v ∈ F := hA_union ▸ Or.inr hvA₂
  have huV : u ∈ H.V := hFU ⟨huF, hInterU hu12⟩
  have hvV : v ∈ H.V := hFU ⟨hvF, hInterU hv12⟩
  have huv_sub_F12 : ({u, v} : Set S) ⊆ F ∩ (P₁ ∩ P₂) := by
    rintro z (rfl | rfl)
    · exact ⟨huF, hu12⟩
    · exact ⟨hvF, hv12⟩
  have hF12_sub_FV : F ∩ (P₁ ∩ P₂) ⊆ F ∩ H.V :=
    fun z hz => ⟨hz.1, hFU ⟨hz.1, hInterU hz.2⟩⟩
  have hFV_sub_FU : F ∩ H.V ⊆ F ∩ H.U :=
    inter_subset_inter_right _ H.V_subset_U
  have hFU_sub_FV : F ∩ H.U ⊆ F ∩ H.V :=
    fun z hz => ⟨hz.1, hFU hz⟩
  have hFV_eq : F ∩ H.V = {u, v} := by
    refine (Set.eq_of_subset_of_ncard_le (huv_sub_F12.trans hF12_sub_FV) ?_
      (H.finite_V.subset inter_subset_right)).symm
    rw [Set.ncard_pair huv]
    exact hFV
  have hFU_eq : F ∩ H.U = {u, v} :=
    Subset.antisymm (hFU_sub_FV.trans hFV_eq.subset) (hFV_eq ▸ hFV_sub_FU)
  have hF12_eq : F ∩ (P₁ ∩ P₂) = {u, v} :=
    Subset.antisymm (hF12_sub_FV.trans hFV_eq.subset) huv_sub_F12
  obtain ⟨F₁_0, F₂_0, hF₁_0, hF₂_0, hF_0_union, hF_0_inter⟩ := hF.lines huF hvF huv
  have hArc_side : ∀ {L : Set S}, IsLineWithEnds L u v → L ⊆ F → L ⊆ P₁ ∨ L ⊆ P₂ := by
    intro L hL hLF
    have hconn : IsPreconnected (L \ {u, v}) :=
      (GM11.isPathConnected_sdiff_pair hL).isConnected.isPreconnected
    obtain ⟨w, hw⟩ := (GM11.isPathConnected_sdiff_pair hL).nonempty
    have hdis₁ : Disjoint (L \ {u, v}) (frontier P₁) := by
      refine disjoint_left.mpr fun z hz hzfr => hz.2 ?_
      exact hF12_eq ▸ ⟨hLF hz.1, hfrP₁ hzfr⟩
    have hdis₂ : Disjoint (L \ {u, v}) (frontier P₂) := by
      refine disjoint_left.mpr fun z hz hzfr => hz.2 ?_
      exact hF12_eq ▸ ⟨hLF hz.1, hfrP₂ hzfr⟩
    have hsub_cl : L ⊆ closure (L \ {u, v}) :=
      (GM11.closure_sdiff_pair hL).symm.subset
    rcases eq_univ_iff_forall.mp hSplit.union w with hwP₁ | hwP₂
    · left
      have h1 : L \ {u, v} ⊆ P₁ :=
        GM14.subset_of_disjoint_frontier hconn hP₁_cl hdis₁ hw hwP₁
      exact hsub_cl.trans (hP₁_cl.closure_subset_iff.mpr h1)
    · right
      have h2 : L \ {u, v} ⊆ P₂ :=
        GM14.subset_of_disjoint_frontier hconn hP₂_cl hdis₂ hw hwP₂
      exact hsub_cl.trans (hP₂_cl.closure_subset_iff.mpr h2)
  have hSplit_F : ∃ F₁ F₂ : Set S,
      IsLineWithEnds F₁ u v ∧ IsLineWithEnds F₂ u v ∧
      F₁ ∪ F₂ = F ∧ F₁ ∩ F₂ = {u, v} ∧ F₁ ⊆ P₁ ∧ F₂ ⊆ P₂ := by
    have hsub₁ : F₁_0 ⊆ F := hF_0_union ▸ subset_union_left
    have hsub₂ : F₂_0 ⊆ F := hF_0_union ▸ subset_union_right
    rcases hArc_side hF₁_0 hsub₁ with h1P₁ | h1P₂ <;>
      rcases hArc_side hF₂_0 hsub₂ with h2P₁ | h2P₂
    · exact (hF₁ (hF_0_union ▸ union_subset h1P₁ h2P₁)).elim
    · exact ⟨F₁_0, F₂_0, hF₁_0, hF₂_0, hF_0_union, hF_0_inter, h1P₁, h2P₂⟩
    · exact ⟨F₂_0, F₁_0, hF₂_0, hF₁_0, Set.union_comm F₂_0 F₁_0 ▸ hF_0_union,
        Set.inter_comm F₂_0 F₁_0 ▸ hF_0_inter, h2P₁, h1P₂⟩
    · exact (hF₂ (hF_0_union ▸ union_subset h1P₂ h2P₂)).elim
  obtain ⟨F₁, F₂, hF₁_line, hF₂_line, hF_union, hF_inter, hF₁_P₁, hF₂_P₂⟩ := hSplit_F
  obtain ⟨huF₁, hvF₁⟩ := ends_mem_of_isLineWithEnds hF₁_line
  obtain ⟨huF₂, hvF₂⟩ := ends_mem_of_isLineWithEnds hF₂_line
  have hF₁_sub_F : F₁ ⊆ F := hF_union ▸ subset_union_left
  have hF₂_sub_F : F₂ ⊆ F := hF_union ▸ subset_union_right
  have hF₁_U : F₁ ∩ H.U = {u, v} := by
    refine Subset.antisymm ((inter_subset_inter_left _ hF₁_sub_F).trans hFU_eq.subset) ?_
    rintro z (rfl | rfl)
    · exact ⟨huF₁, H.V_subset_U huV⟩
    · exact ⟨hvF₁, H.V_subset_U hvV⟩
  have hF₂_U : F₂ ∩ H.U = {u, v} := by
    refine Subset.antisymm ((inter_subset_inter_left _ hF₂_sub_F).trans hFU_eq.subset) ?_
    rintro z (rfl | rfl)
    · exact ⟨huF₂, H.V_subset_U huV⟩
    · exact ⟨hvF₂, H.V_subset_U hvV⟩
  -- Find the region `r₁ ⊆ P₁` containing `F₁ \ {u, v}`, and deduce `u, v ∈ C i` for some `i`.
  obtain ⟨w₁, hw₁⟩ := (GM11.isPathConnected_sdiff_pair hF₁_line).nonempty
  have hw₁_not_U : w₁ ∉ H.U := fun h => hw₁.2 (hF₁_U ▸ ⟨hw₁.1, h⟩)
  obtain ⟨r₁, hr₁, hw₁_r₁⟩ := GM11.exists_region_of_notMem hw₁_not_U
  have hF₁_diff_U : Disjoint (F₁ \ {u, v}) H.U :=
    disjoint_left.mpr fun z hz hzU => hz.2 (hF₁_U ▸ ⟨hz.1, hzU⟩)
  have hF₁_diff_r₁ : F₁ \ {u, v} ⊆ r₁ :=
    GM11.subset_region hr₁ (GM11.isPathConnected_sdiff_pair hF₁_line).isConnected.isPreconnected
      hF₁_diff_U hw₁ hw₁_r₁
  have hF₁_cl_r₁ : F₁ ⊆ closure r₁ :=
    (GM11.closure_sdiff_pair hF₁_line).symm.subset.trans (closure_mono hF₁_diff_r₁)
  have hr₁_P₁ : r₁ ⊆ P₁ := by
    have hdis_r₁ : Disjoint r₁ (frontier P₁) :=
      disjoint_left.mpr fun z hzr₁ hzfr => GM11.region_subset hr₁ hzr₁ (hInterU (hfrP₁ hzfr))
    exact GM14.subset_of_disjoint_frontier (GM11.region_isPreconnected hr₁) hP₁_cl
      hdis_r₁ hw₁_r₁ (hF₁_P₁ hw₁.1)
  obtain ⟨i, hu_Ci⟩ := mem_iUnion.mp (hSplit.inter ▸ hu12)
  obtain ⟨j, hv_Cj⟩ := mem_iUnion.mp (hSplit.inter ▸ hv12)
  have hij : i = j :=
    hCond1 r₁ hr₁ hr₁_P₁ i j ⟨u, hF₁_cl_r₁ huF₁, hu_Ci⟩ ⟨v, hF₁_cl_r₁ hvF₁, hv_Cj⟩
  have hv_Ci : v ∈ C i := hij ▸ hv_Cj
  -- Map `F₁, u, v` to `S_hat` and add a chord `L_D` across `D i`.
  let u' : S_hat := f u
  let v' : S_hat := f v
  let F₁' : Set S_hat := f '' F₁
  have hu'_bd : u' ∈ subBd (D i) := hDi_bd i ▸ mem_image_of_mem f hu_Ci
  have hv'_bd : v' ∈ subBd (D i) := hDi_bd i ▸ mem_image_of_mem f hv_Ci
  have hu'_V : u' ∈ H₁.V := hH₁_V ▸ mem_image_of_mem f ⟨huV, hu12.1⟩
  have hv'_V : v' ∈ H₁.V := hH₁_V ▸ mem_image_of_mem f ⟨hvV, hv12.1⟩
  have hu'v' : u' ≠ v' := fun h => huv (hf_inj hu12.1 hv12.1 h)
  have hF₁'_range : F₁' ⊆ range ι := (hf_maps.mono hF₁_P₁ Subset.rfl).image_subset
  have hF₁'_line : IsLineWithEnds F₁' u' v' :=
    isLineWithEnds_image_of_leftInvOn hF₁_line (hf_cont.mono hF₁_P₁) (hg_cont.mono hF₁'_range)
      (hfg_inv.mono hF₁_P₁)
  have hF₁'_U : F₁' ∩ H₁.U = {u', v'} := by
    rw [hH₁_U, ← hf_inj.image_inter hF₁_P₁ inter_subset_right]
    have h1 : F₁ ∩ (H.U ∩ P₁) = {u, v} := by
      rw [← Set.inter_assoc, hF₁_U]
      exact inter_eq_left.mpr (by rintro z (rfl | rfl); exacts [hu12.1, hv12.1])
    rw [h1]
    simp [u', v', image_insert_eq]
  obtain ⟨L_D, hL_D_line, hL_D_sub⟩ :=
    exists_chord_in_cappingDisc hS_hat (hSplit.isOpenDisc i) (hDi_disj_U i)
      (hDi_bd_oArc i) (hDi_bd_U i) ⟨hu'_bd, hu'_V⟩ ⟨hv'_bd, hv'_V⟩ hu'v'
  obtain ⟨hu'F₁', hv'F₁'⟩ := ends_mem_of_isLineWithEnds hF₁'_line
  obtain ⟨hu'L_D, hv'L_D⟩ := ends_mem_of_isLineWithEnds hL_D_line
  have hF₁'_L_D_inter : F₁' ∩ L_D = {u', v'} := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hyF₁', hyL_D⟩
      by_contra hy_not
      exact disjoint_left.mp (hDi_disj_range i) (hL_D_sub ⟨hyL_D, hy_not⟩) (hF₁'_range hyF₁')
    · rintro y (rfl | rfl)
      · exact ⟨hu'F₁', hu'L_D⟩
      · exact ⟨hv'F₁', hv'L_D⟩
  let F_hat : Set S_hat := F₁' ∪ L_D
  have hF_hat_oArc : IsOArc F_hat := Surface.oArc_of_lines hF₁'_line hL_D_line hF₁'_L_D_inter
  have hL_D_U : L_D ∩ H₁.U = {u', v'} := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hyL_D, hyU⟩
      by_contra hy_not
      exact disjoint_left.mp (hDi_disj_U i) (hL_D_sub ⟨hyL_D, hy_not⟩) hyU
    · rintro y (rfl | rfl)
      · exact ⟨hu'L_D, H₁.V_subset_U hu'_V⟩
      · exact ⟨hv'L_D, H₁.V_subset_U hv'_V⟩
  have hF_hat_U : F_hat ∩ H₁.U = {u', v'} := by
    rw [union_inter_distrib_right, hF₁'_U, hL_D_U, Set.union_self]
  have hF_hat_V : F_hat ∩ H₁.V = {u', v'} := by
    refine Subset.antisymm ?_ ?_
    · exact (inter_subset_inter_right _ H₁.V_subset_U).trans hF_hat_U.subset
    · rintro y (rfl | rfl)
      · exact ⟨Or.inl hu'F₁', hu'_V⟩
      · exact ⟨Or.inl hv'F₁', hv'_V⟩
  have hF_hat_UV : F_hat ∩ H₁.U ⊆ H₁.V := by
    rw [hF_hat_U]
    rintro y (rfl | rfl) <;> assumption
  have hF_hat_card : (F_hat ∩ H₁.V).ncard ≤ 2 := by
    rw [hF_hat_V, Set.ncard_pair hu'v']
  obtain ⟨Δ_hat, hDial_hat, hX_hat⟩ := hCond2 F_hat hF_hat_oArc hF_hat_UV hF_hat_card
  have hΔ_hat_disc : IsClosedDisc Δ_hat := hDial_hat.1
  have hΔ_hat_bd : subBd Δ_hat = F_hat := hDial_hat.2.1
  have hΔ_hat_inter_U : (H₁.interSet Δ_hat).U = H₁.U ∩ Δ_hat :=
    (GM14.interSet_V_and_U hΔ_hat_disc.isClosed (hΔ_hat_bd ▸ hF_hat_UV)).2
  have hF_hat_sub_Δ : F_hat ⊆ Δ_hat := by
    intro y hy
    exact hΔ_hat_disc.isClosed.closure_eq ▸ (hΔ_hat_bd.symm ▸ hy).1
  -- Show that `Δ_hat \ F_hat` meets `subBd (D i)` at some point `z₀ ∉ F_hat`.
  let U_hat : Set S_hat := Δ_hat \ frontier Δ_hat
  have hU_hat_eq : U_hat = Δ_hat \ F_hat := by
    change Δ_hat \ frontier Δ_hat = Δ_hat \ F_hat
    rw [← subBd_eq_frontier, hΔ_hat_bd]
  have hU_hat_conn : IsPreconnected U_hat :=
    GM11.IsClosedDisc.isPreconnected_diff_frontier hS_hat hΔ_hat_disc
  have hΔ_hat_sub_cl : Δ_hat ⊆ closure U_hat :=
    GM11.IsClosedDisc.subset_closure_diff_frontier hS_hat hΔ_hat_disc
  obtain ⟨y₁, hy₁⟩ := (GM11.isPathConnected_sdiff_pair hL_D_line).nonempty
  have hy₁_Di : y₁ ∈ D i := hL_D_sub hy₁
  have hy₁_cl : y₁ ∈ closure U_hat :=
    hΔ_hat_sub_cl (hF_hat_sub_Δ (Or.inr hy₁.1))
  obtain ⟨z₁, hz₁_Di, hz₁_U⟩ := mem_closure_iff.mp hy₁_cl (D i) (hSplit.isOpenDisc i).1 hy₁_Di
  obtain ⟨y₂, hy₂⟩ := (GM11.isPathConnected_sdiff_pair hF₁'_line).nonempty
  obtain ⟨_, hcl_Di⟩ := isOpen_disjoint_subBd_and_closure_eq (hSplit.isOpenDisc i).1
  have hy₂_not_cl : y₂ ∈ (closure (D i))ᶜ := by
    rw [hcl_Di]
    rintro (hy₂_Di | hy₂_bd)
    · exact disjoint_left.mp (hDi_disj_range i) hy₂_Di (hF₁'_range hy₂.1)
    · exact hy₂.2 (hF₁'_U ▸ ⟨hy₂.1, hDi_bd_U i hy₂_bd⟩)
  have hy₂_cl : y₂ ∈ closure U_hat :=
    hΔ_hat_sub_cl (hF_hat_sub_Δ (Or.inl hy₂.1))
  obtain ⟨z₂, hz₂_not_cl, hz₂_U⟩ :=
    mem_closure_iff.mp hy₂_cl (closure (D i))ᶜ isClosed_closure.isOpen_compl hy₂_not_cl
  have hU_hat_meets_bd : (U_hat ∩ subBd (D i)).Nonempty := by
    by_contra h
    have hdis_bd : Disjoint U_hat (subBd (D i)) :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    have hdis_fr : Disjoint U_hat (frontier (closure (D i))) :=
      hdis_bd.mono_right (subBd_eq_frontier (D i) ▸ frontier_closure_subset)
    exact hz₂_not_cl (GM14.subset_of_disjoint_frontier hU_hat_conn isClosed_closure
      hdis_fr hz₁_U (subset_closure hz₁_Di) hz₂_U)
  obtain ⟨z₀, hz₀_U, hz₀_bd⟩ := hU_hat_meets_bd
  have hz₀_Δ : z₀ ∈ Δ_hat := (hU_hat_eq ▸ hz₀_U).1
  have hz₀_not_F : z₀ ∉ F_hat := (hU_hat_eq ▸ hz₀_U).2
  obtain ⟨B₁_0, B₂_0, hB₁_0, hB₂_0, hB_union, _⟩ :=
    (hDi_bd_oArc i).lines hu'_bd hv'_bd hu'v'
  have hB₁_exists : ∃ B₁ : Set S_hat,
      IsLineWithEnds B₁ u' v' ∧ B₁ ⊆ subBd (D i) ∧ z₀ ∈ B₁ := by
    rcases hB_union ▸ hz₀_bd with hz₀1 | hz₀2
    · exact ⟨B₁_0, hB₁_0, hB_union ▸ subset_union_left, hz₀1⟩
    · exact ⟨B₂_0, hB₂_0, hB_union ▸ subset_union_right, hz₀2⟩
  obtain ⟨B₁, hB₁_line, hB₁_bd, hz₀_B₁⟩ := hB₁_exists
  obtain ⟨hu'B₁, hv'B₁⟩ := ends_mem_of_isLineWithEnds hB₁_line
  have hz₀_not_uv : z₀ ∉ ({u', v'} : Set S_hat) := by
    rintro (rfl | rfl)
    · exact hz₀_not_F (Or.inl hu'F₁')
    · exact hz₀_not_F (Or.inl hv'F₁')
  have hB₁_U : B₁ ⊆ H₁.U := hB₁_bd.trans (hDi_bd_U i)
  have hB₁_range : B₁ ⊆ range ι := hB₁_bd.trans (hDi_bd_range i)
  have hB₁_sub_Δ : B₁ ⊆ Δ_hat := by
    have hdis_fr : Disjoint (B₁ \ {u', v'}) (frontier Δ_hat) := by
      rw [← subBd_eq_frontier, hΔ_hat_bd]
      refine disjoint_left.mpr fun z hz hzF => hz.2 ?_
      exact hF_hat_U ▸ ⟨hzF, hB₁_U hz.1⟩
    have hdiff_sub : B₁ \ {u', v'} ⊆ Δ_hat :=
      GM14.subset_of_disjoint_frontier
        (GM11.isPathConnected_sdiff_pair hB₁_line).isConnected.isPreconnected
        hΔ_hat_disc.isClosed hdis_fr ⟨hz₀_B₁, hz₀_not_uv⟩ hz₀_Δ
    intro z hz
    by_cases hzuv : z ∈ ({u', v'} : Set S_hat)
    · rcases hzuv with rfl | rfl
      · exact hF_hat_sub_Δ (Or.inl hu'F₁')
      · exact hF_hat_sub_Δ (Or.inl hv'F₁')
    · exact hdiff_sub ⟨hz, hzuv⟩
  have hPath_hat : (H₁.interSet Δ_hat).IsPathBetween u' v' := by
    rcases hDial_hat.2.2 with hsubF | ⟨u'', v'', _, hFV'', hPath''⟩
    · exact (hz₀_not_F (hsubF ⟨hz₀_Δ, hB₁_U hz₀_B₁⟩)).elim
    · have hpair : ({u', v'} : Set S_hat) = {u'', v''} := hF_hat_V.symm.trans hFV''
      have hu'_mem : u' ∈ ({u'', v''} : Set S_hat) := hpair ▸ Or.inl rfl
      have hv'_mem : v' ∈ ({u'', v''} : Set S_hat) := hpair ▸ Or.inr rfl
      rcases mem_insert_iff.mp hu'_mem with hu1 | hu2 <;>
        rcases mem_insert_iff.mp hv'_mem with hv1 | hv2
      · exact (hu'v' (hu1.trans hv1.symm)).elim
      · rw [hu1, mem_singleton_iff.mp hv2]
        exact hPath''
      · rw [mem_singleton_iff.mp hu2, hv1]
        exact isPathBetween_symm hPath''
      · exact (hu'v' ((mem_singleton_iff.mp hu2).trans (mem_singleton_iff.mp hv2).symm)).elim
  have hΔ_hat_U_eq : (H₁.interSet Δ_hat).U = B₁ := by
    have hLine : IsLineWithEnds (H₁.interSet Δ_hat).U u' v' :=
      GM14.isLine_of_isPathBetween hPath_hat hu'v'
    have hsub : B₁ ⊆ (H₁.interSet Δ_hat).U := by
      rw [hΔ_hat_inter_U]
      exact subset_inter hB₁_U hB₁_sub_Δ
    exact (eq_of_isLineWithEnds_subset hB₁_line hLine hsub).symm
  -- Cut out `Δ_hat₁ ⊆ Δ_hat` bounded by `F₁' ∪ B₁`.
  have hF₁'_B₁_inter : F₁' ∩ B₁ = {u', v'} := by
    refine Subset.antisymm ?_ ?_
    · intro z ⟨hzF₁', hzB₁⟩
      exact hF₁'_U ▸ ⟨hzF₁', hB₁_U hzB₁⟩
    · rintro z (rfl | rfl)
      · exact ⟨hu'F₁', hu'B₁⟩
      · exact ⟨hv'F₁', hv'B₁⟩
  have hF₁'_B₁_oArc : IsOArc (F₁' ∪ B₁) :=
    Surface.oArc_of_lines hF₁'_line hB₁_line hF₁'_B₁_inter
  have hF₁'_B₁_sub_Δ : F₁' ∪ B₁ ⊆ Δ_hat :=
    union_subset (fun _ hz => hF_hat_sub_Δ (Or.inl hz)) hB₁_sub_Δ
  obtain ⟨Δ_hat₁, ⟨hΔ_hat₁_sub, hΔ_hat₁_disc, hΔ_hat₁_discBd, -⟩, -⟩ :=
    disc_oArc Δ_hat (F₁' ∪ B₁) hΔ_hat_disc hF₁'_B₁_sub_Δ hF₁'_B₁_oArc
  have hΔ_hat₁_bd : subBd Δ_hat₁ = F₁' ∪ B₁ :=
    (IsClosedDisc.subBd_eq_discBd hS_hat hΔ_hat₁_disc).trans hΔ_hat₁_discBd
  have hΔ_hat₁_U : Δ_hat₁ ∩ H₁.U = B₁ := by
    refine Subset.antisymm ?_ ?_
    · calc Δ_hat₁ ∩ H₁.U ⊆ Δ_hat ∩ H₁.U := inter_subset_inter_left _ hΔ_hat₁_sub
        _ = (H₁.interSet Δ_hat).U := by rw [hΔ_hat_inter_U, Set.inter_comm]
        _ = B₁ := hΔ_hat_U_eq
    · refine subset_inter ?_ hB₁_U
      intro z hz
      have hbd_z : z ∈ subBd Δ_hat₁ := hΔ_hat₁_bd.symm ▸ Or.inr hz
      exact hΔ_hat₁_disc.isClosed.closure_eq ▸ hbd_z.1
  have hΔ_hat₁_range : Δ_hat₁ ⊆ range ι := by
    refine hDisc_sub_range hΔ_hat₁_disc (hΔ_hat₁_bd ▸ union_subset hF₁'_range hB₁_range)
      fun j hsub => ?_
    exact not_isOArc_subset_isLineWithEnds (hDi_bd_oArc j) hB₁_line (hΔ_hat₁_U ▸ hsub)
  -- Pull back `Δ₁ := g '' Δ_hat₁` and `P := H.interSet (g '' B₁)`.
  obtain ⟨hΔ₁_disc, hΔ₁_bd_img, hΔ₁_P₁⟩ := hPullback_disc hΔ_hat₁_disc hΔ_hat₁_range
  let Δ₁ : Set S := g '' Δ_hat₁
  let L : Set S := g '' B₁
  let P : Drawing S := H.interSet L
  have hL_Ci : L ⊆ C i := by
    have h1 : g '' subBd (D i) = C i := by
      rw [hDi_bd i]
      exact (hfg_inv.mono (hCi_P₁ i)).image_image
    rw [← h1]
    exact image_mono hB₁_bd
  have hL_12 : L ⊆ P₁ ∩ P₂ := hL_Ci.trans (hCi_sub i)
  have hL_P₁ : L ⊆ P₁ := hL_12.trans inter_subset_left
  have hL_U : L ⊆ H.U := hL_12.trans hInterU
  have hgu' : g u' = u := hfg_inv hu12.1
  have hgv' : g v' = v := hfg_inv hv12.1
  have hL_line : IsLineWithEnds L u v := by
    rw [← hgu', ← hgv']
    exact isLineWithEnds_image_of_leftInvOn hB₁_line (hg_cont.mono hB₁_range)
      (hf_cont.mono hL_P₁) (hgf_inv.mono hB₁_range)
  have hL_cl : IsClosed L := (isCompact_of_isLineWithEnds hL_line).isClosed
  have hB₁_cl : IsClosed B₁ := (isCompact_of_isLineWithEnds hB₁_line).isClosed
  have hP_V : P.V = H.V ∩ L := interSet_V_of_isClosed H hL_cl
  have hP_sub : P.IsSubdrawing (H.interSet (P₁ ∩ P₂)) :=
    interSet_isSubdrawing_of_isClosed H hL_cl (hP₁_cl.inter hP₂_cl) hL_12
  have hQ_hat_V : (H₁.interSet Δ_hat).V = H₁.V ∩ B₁ := by
    rw [interSet_V_of_isClosed H₁ hΔ_hat_disc.isClosed]
    have h1 : H₁.V ∩ Δ_hat = H₁.V ∩ (H₁.U ∩ Δ_hat) := by
      ext y
      exact ⟨fun ⟨hyV, hyΔ⟩ => ⟨hyV, H₁.V_subset_U hyV, hyΔ⟩, fun ⟨hyV, _, hyΔ⟩ => ⟨hyV, hyΔ⟩⟩
    rw [h1, ← hΔ_hat_inter_U, hΔ_hat_U_eq]
  have hP_V_img : P.V = g '' (H₁.interSet Δ_hat).V := by
    rw [hP_V, hQ_hat_V, hH₁_V]
    have h1 : f '' (H.V ∩ P₁) ∩ B₁ = f '' (H.V ∩ L) := by
      ext y
      constructor
      · rintro ⟨⟨x, ⟨hxV, hxP₁⟩, rfl⟩, hyB₁⟩
        exact ⟨x, ⟨hxV, f x, hyB₁, hfg_inv hxP₁⟩, rfl⟩
      · rintro ⟨_, ⟨hxV, z, hzB₁, rfl⟩, rfl⟩
        exact ⟨⟨g z, ⟨hxV, hL_P₁ (mem_image_of_mem g hzB₁)⟩, rfl⟩,
          (hgf_inv (hB₁_range hzB₁)).symm ▸ hzB₁⟩
    rw [h1]
    exact (hfg_inv.mono (inter_subset_right.trans hL_P₁)).image_image.symm
  have hP_U : P.U = L := by
    refine Subset.antisymm ?_ ?_
    · rw [P.U_eq, hP_V, interSet_E]
      refine union_subset inter_subset_right (iUnion₂_subset fun e he => ?_)
      exact hL_cl.closure_subset_iff.mpr he.2
    · have hB₁_decomp : B₁ = (H₁.interSet Δ_hat).V ∪
          ⋃ e_hat ∈ (H₁.interSet Δ_hat).E, closure e_hat :=
        hΔ_hat_U_eq.symm.trans (H₁.interSet Δ_hat).U_eq
      change g '' B₁ ⊆ P.U
      rw [hB₁_decomp, image_union, ← hP_V_img]
      refine union_subset P.V_subset_U ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨e_hat, he_hat, hy_cl⟩ := mem_iUnion₂.mp hy
      have he_hat' : e_hat ∈ H₁.E ∧ e_hat ⊆ Δ_hat := by rwa [interSet_E] at he_hat
      have he_hat_B₁ : e_hat ⊆ B₁ := by
        rw [← hΔ_hat_U_eq, hΔ_hat_inter_U]
        exact subset_inter (he_hat'.1.2.1.trans sdiff_subset) he_hat'.2
      have hcl_B₁ : closure e_hat ⊆ B₁ := hB₁_cl.closure_subset_iff.mpr he_hat_B₁
      have hge_UV : g '' e_hat ⊆ H.U \ H.V := by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨hL_U (mem_image_of_mem g (he_hat_B₁ hz)), fun hgzV => ?_⟩
        have hzV : z ∈ H₁.V := by
          rw [← hgf_inv (hB₁_range (he_hat_B₁ hz)), hH₁_V]
          exact mem_image_of_mem f ⟨hgzV, hL_P₁ (mem_image_of_mem g (he_hat_B₁ hz))⟩
        exact (he_hat'.1.2.1 hz).2 hzV
      obtain ⟨y₀, hy₀⟩ := he_hat'.1.1
      have hgy₀_UV : g y₀ ∈ H.U \ H.V := hge_UV (mem_image_of_mem g hy₀)
      obtain ⟨e, he, hgy₀_e⟩ := H.exists_edge_of_mem hgy₀_UV.1 hgy₀_UV.2
      have hge_pc : IsPathConnected (g '' e_hat) :=
        he_hat'.1.2.2.1.image' (hg_cont.mono (he_hat_B₁.trans hB₁_range))
      have hge_sub_e : g '' e_hat ⊆ e := by
        have hun : e ∪ g '' e_hat = e :=
          he.2.2.2 (e ∪ g '' e_hat) (union_subset he.2.1 hge_UV)
            (he.2.2.1.union hge_pc ⟨g y₀, hgy₀_e, mem_image_of_mem g hy₀⟩) subset_union_left
        exact subset_union_right.trans hun.subset
      have hcl_sub_e : g '' closure e_hat ⊆ closure e :=
        ((hg_cont.mono (hcl_B₁.trans hB₁_range)).image_closure).trans (closure_mono hge_sub_e)
      rcases H₁.edge_cond e_hat he_hat'.1 with
        ⟨a', b', ha'b', hcap_hat, hLine_hat⟩ | ⟨a', _, hOArc⟩
      · have ha' : a' ∈ closure e_hat ∩ H₁.V := hcap_hat ▸ Or.inl rfl
        have hb' : b' ∈ closure e_hat ∩ H₁.V := hcap_hat ▸ Or.inr rfl
        have ha'B₁ : a' ∈ B₁ := hcl_B₁ ha'.1
        have hb'B₁ : b' ∈ B₁ := hcl_B₁ hb'.1
        have ha'Q : a' ∈ (H₁.interSet Δ_hat).V := hQ_hat_V.symm ▸ ⟨ha'.2, ha'B₁⟩
        have hb'Q : b' ∈ (H₁.interSet Δ_hat).V := hQ_hat_V.symm ▸ ⟨hb'.2, hb'B₁⟩
        have hga'b' : g a' ≠ g b' :=
          fun h => ha'b' (hg_inj (hB₁_range ha'B₁) (hB₁_range hb'B₁) h)
        have hga'_eV : g a' ∈ closure e ∩ H.V :=
          ⟨hcl_sub_e (mem_image_of_mem g ha'.1), (hP_V ▸ hP_V_img ▸ mem_image_of_mem g ha'Q).1⟩
        have hgb'_eV : g b' ∈ closure e ∩ H.V :=
          ⟨hcl_sub_e (mem_image_of_mem g hb'.1), (hP_V ▸ hP_V_img ▸ mem_image_of_mem g hb'Q).1⟩
        have hLine_img : IsLineWithEnds (g '' closure e_hat) (g a') (g b') :=
          isLineWithEnds_image_of_leftInvOn hLine_hat (hg_cont.mono (hcl_B₁.trans hB₁_range))
            (hf_cont.mono ((image_mono hcl_B₁).trans hL_P₁))
            (hgf_inv.mono (hcl_B₁.trans hB₁_range))
        have hcl_eq : g '' closure e_hat = closure e := by
          rcases H.edge_cond e he with ⟨a, b, _, hcap, hLine⟩ | ⟨a, hcap, _⟩
          · have ha'ab : g a' ∈ ({a, b} : Set S) := hcap ▸ hga'_eV
            have hb'ab : g b' ∈ ({a, b} : Set S) := hcap ▸ hgb'_eV
            have hLine' : IsLineWithEnds (closure e) (g a') (g b') := by
              rcases mem_insert_iff.mp ha'ab with ha1 | ha2 <;>
                rcases mem_insert_iff.mp hb'ab with hb1 | hb2
              · exact (hga'b' (ha1.trans hb1.symm)).elim
              · rw [ha1, mem_singleton_iff.mp hb2]
                exact hLine
              · rw [mem_singleton_iff.mp ha2, hb1]
                exact hLine.symm
              · exact (hga'b' ((mem_singleton_iff.mp ha2).trans
                  (mem_singleton_iff.mp hb2).symm)).elim
            exact eq_of_isLineWithEnds_subset hLine_img hLine' hcl_sub_e
          · have ha1 : g a' = a := mem_singleton_iff.mp (hcap ▸ hga'_eV)
            have ha2 : g b' = a := mem_singleton_iff.mp (hcap ▸ hgb'_eV)
            exact (hga'b' (ha1.trans ha2.symm)).elim
        have he_P : e ∈ P.E := by
          rw [interSet_E]
          exact ⟨he, subset_closure.trans (hcl_eq.symm ▸ image_mono hcl_B₁)⟩
        exact P.closure_subset_U he_P (hcl_sub_e (mem_image_of_mem g hy_cl))
      · exact (not_isOArc_subset_isLineWithEnds hOArc hB₁_line hcl_B₁).elim
  have hP_path : P.IsPathBetween u v := by
    rw [← hgu', ← hgv']
    exact isPathBetween_of_image hRange_comp hg_cont
      (hf_cont.mono (hg_maps.image_subset))
      hgf_inv (hΔ_hat_U_eq ▸ hB₁_range)
      (hP_U.trans (congr_arg (image g) hΔ_hat_U_eq.symm)) hP_V_img hPath_hat
  have hPX_card : (P.V ∩ X).ncard ≤ 2 := by
    have hsub : f '' (P.V ∩ X) ⊆ (ι '' ((↑) ⁻¹' X)) ∩ Δ_hat := by
      rintro _ ⟨x, ⟨hxPV, hxX⟩, rfl⟩
      have hxP₁ : x ∈ P₁ := (hX hxX).2.1
      have hfx_X : f x ∈ ι '' ((↑) ⁻¹' X) := by
        rw [← cappedFwd_image_eq_of_subset (hX.trans (inter_subset_right.trans inter_subset_left))]
        exact mem_image_of_mem f hxX
      have hfx_Δ : f x ∈ Δ_hat := by
        have hxL : x ∈ L := (hP_V ▸ hxPV).2
        obtain ⟨y, hyB₁, rfl⟩ := hxL
        rw [hgf_inv (hB₁_range hyB₁)]
        exact hB₁_sub_Δ hyB₁
      exact ⟨hfx_X, hfx_Δ⟩
    have hfin_rhs : ((ι '' ((↑) ⁻¹' X)) ∩ Δ_hat).Finite := by
      refine (H₁.finite_V.subset ?_)
      rintro y ⟨hyX, _⟩
      rw [hCap.2]
      exact image_mono (preimage_mono (hX.trans inter_subset_left)) hyX
    have heq_card : (f '' (P.V ∩ X)).ncard = (P.V ∩ X).ncard :=
      (hf_inj.mono (inter_subset_right.trans
        (hX.trans (inter_subset_right.trans inter_subset_left)))).ncard_image
    calc (P.V ∩ X).ncard = (f '' (P.V ∩ X)).ncard := heq_card.symm
      _ ≤ ((ι '' ((↑) ⁻¹' X)) ∩ Δ_hat).ncard := Set.ncard_le_ncard hsub hfin_rhs
      _ ≤ (F_hat ∩ H₁.V).ncard := hX_hat
      _ ≤ 2 := hF_hat_card
  -- Apply Condition (iv) to `F₂, u, v, P`.
  obtain ⟨U₀, hU₀_open, hU₀_cl_disc, hU₀_P₂, hU₀_bd, hU₀_disj⟩ :=
    hCond4 F₂ u v P hF₂_P₂ ⟨hu12, huV⟩ ⟨hv12, hvV⟩ hF₂_line hF₂_U.subset hP_sub hP_path hPX_card
  let Δ₂ : Set S := closure U₀
  have hΔ₂_P₂ : Δ₂ ⊆ P₂ := hP₂_cl.closure_subset_iff.mpr hU₀_P₂
  have hP_F₂_inter : P.U ∩ F₂ = {u, v} := by
    rw [hP_U]
    refine Subset.antisymm ?_ ?_
    · intro z ⟨hzL, hzF₂⟩
      exact hF₂_U ▸ ⟨hzF₂, hL_U hzL⟩
    · rintro z (rfl | rfl)
      · exact ⟨hgu' ▸ mem_image_of_mem g hu'B₁, huF₂⟩
      · exact ⟨hgv' ▸ mem_image_of_mem g hv'B₁, hvF₂⟩
  have hP_F₂_oArc : IsOArc (P.U ∪ F₂) :=
    Surface.oArc_of_lines (hP_U ▸ hL_line) hF₂_line hP_F₂_inter
  have hΔ₂_bd : subBd Δ₂ = P.U ∪ F₂ := by
    rw [GM14.subBd_closure_eq_subBd_of_isOpenDisc hS hU₀_open (hU₀_bd ▸ hP_F₂_oArc) hU₀_cl_disc,
      hU₀_bd]
  obtain ⟨_, hcl_U₀⟩ := isOpen_disjoint_subBd_and_closure_eq hU₀_open.1
  have hΔ₂_eq : Δ₂ = U₀ ∪ (P.U ∪ F₂) := hcl_U₀.trans (by rw [hU₀_bd])
  have hΔ₁_bd : subBd Δ₁ = F₁ ∪ P.U := by
    rw [hΔ₁_bd_img, hΔ_hat₁_bd, image_union, (hfg_inv.mono hF₁_P₁).image_image, hP_U]
  have hΔ₁_U : Δ₁ ∩ H.U = P.U := by
    rw [hP_U]
    have h1 : Δ₁ ∩ H.U = g '' (Δ_hat₁ ∩ H₁.U) := by
      rw [hH₁_U]
      ext x
      constructor
      · rintro ⟨⟨y, hyΔ, rfl⟩, hxU⟩
        exact ⟨y, ⟨hyΔ, g y, ⟨hxU, hΔ₁_P₁ (mem_image_of_mem g hyΔ)⟩,
          hgf_inv (hΔ_hat₁_range hyΔ)⟩, rfl⟩
      · rintro ⟨y, ⟨hyΔ, x, ⟨hxU, hxP₁⟩, rfl⟩, rfl⟩
        rw [hfg_inv hxP₁]
        exact ⟨⟨f x, hyΔ, hfg_inv hxP₁⟩, hxU⟩
    rw [h1, hΔ_hat₁_U]
  have hΔ₂_U : Δ₂ ∩ H.U = P.U := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hxΔ₂, hxU⟩
      rw [hΔ₂_eq] at hxΔ₂
      rcases hxΔ₂ with hxU₀ | (hxPU | hxF₂)
      · exact (disjoint_left.mp hU₀_disj hxU₀ hxU).elim
      · exact hxPU
      · have hxuv : x ∈ ({u, v} : Set S) := hF₂_U ▸ ⟨hxF₂, hxU⟩
        rw [hP_U]
        rcases hxuv with rfl | rfl
        · exact hgu' ▸ mem_image_of_mem g hu'B₁
        · exact hgv' ▸ mem_image_of_mem g hv'B₁
    · rw [hP_U]
      refine subset_inter ?_ hL_U
      intro x hxL
      rw [hΔ₂_eq, hP_U]
      exact Or.inr (Or.inl hxL)
  have hΔ12_inter : Δ₁ ∩ Δ₂ = P.U := by
    refine Subset.antisymm ?_ ?_
    · intro x ⟨hxΔ₁, hxΔ₂⟩
      have hxU : x ∈ H.U := hInterU ⟨hΔ₁_P₁ hxΔ₁, hΔ₂_P₂ hxΔ₂⟩
      exact hΔ₁_U ▸ ⟨hxΔ₁, hxU⟩
    · intro x hxPU
      exact ⟨(hΔ₁_U ▸ hxPU).1, (hΔ₂_U ▸ hxPU).1⟩
  have hL_bd₁ : P.U ⊆ discBd Δ₁ := by
    rw [← IsClosedDisc.subBd_eq_discBd hS hΔ₁_disc, hΔ₁_bd]
    exact subset_union_right
  have hL_bd₂ : P.U ⊆ discBd Δ₂ := by
    rw [← IsClosedDisc.subBd_eq_discBd hS hU₀_cl_disc, hΔ₂_bd]
    exact subset_union_left
  obtain ⟨hΔ_disc, hΔ_discBd⟩ :=
    disc_union Δ₁ Δ₂ P.U u v hΔ₁_disc hU₀_cl_disc (hP_U ▸ hL_line) hΔ12_inter hL_bd₁ hL_bd₂
  have hF₁_P_inter : F₁ ∩ P.U = {u, v} := by
    rw [hP_U]
    refine Subset.antisymm ?_ ?_
    · intro z ⟨hzF₁, hzL⟩
      exact hF₁_U ▸ ⟨hzF₁, hL_U hzL⟩
    · rintro z (rfl | rfl)
      · exact ⟨huF₁, hgu' ▸ mem_image_of_mem g hu'B₁⟩
      · exact ⟨hvF₁, hgv' ▸ mem_image_of_mem g hv'B₁⟩
  have hΔ_bd : subBd (Δ₁ ∪ Δ₂) = F := by
    rw [IsClosedDisc.subBd_eq_discBd hS hΔ_disc, hΔ_discBd,
      ← IsClosedDisc.subBd_eq_discBd hS hΔ₁_disc,
      ← IsClosedDisc.subBd_eq_discBd hS hU₀_cl_disc,
      hΔ₁_bd, hΔ₂_bd, ← hF_union]
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨(hxF₁ | hxPU) | (hxPU | hxF₂), hx_not⟩
      · exact Or.inl hxF₁
      · by_cases hxuv : x ∈ ({u, v} : Set S)
        · rcases hxuv with rfl | rfl <;> exact Or.inl ‹_›
        · exact (hx_not ⟨hxPU, hxuv⟩).elim
      · by_cases hxuv : x ∈ ({u, v} : Set S)
        · rcases hxuv with rfl | rfl <;> exact Or.inl ‹_›
        · exact (hx_not ⟨hxPU, hxuv⟩).elim
      · exact Or.inr hxF₂
    · rintro x (hxF₁ | hxF₂)
      · exact ⟨Or.inl (Or.inl hxF₁), fun ⟨hxPU, hxuv⟩ => hxuv (hF₁_P_inter ▸ ⟨hxF₁, hxPU⟩)⟩
      · exact ⟨Or.inr (Or.inr hxF₂), fun ⟨hxPU, hxuv⟩ => hxuv (hP_F₂_inter ▸ ⟨hxPU, hxF₂⟩)⟩
  have hΔ_U : (Δ₁ ∪ Δ₂) ∩ H.U = P.U := by
    rw [union_inter_distrib_right, hΔ₁_U, hΔ₂_U, Set.union_self]
  have hΔ_interSet : H.interSet (Δ₁ ∪ Δ₂) = P := by
    apply GM14.Drawing.ext_UV
    · rw [(GM14.interSet_V_and_U hΔ_disc.isClosed (hΔ_bd ▸ hFU)).2, Set.inter_comm, hΔ_U]
    · rw [interSet_V_of_isClosed H hΔ_disc.isClosed, hP_V]
      ext x
      constructor
      · rintro ⟨hxV, hxΔ⟩
        exact ⟨hxV, hP_U ▸ hΔ_U ▸ ⟨hxΔ, H.V_subset_U hxV⟩⟩
      · rintro ⟨hxV, hxL⟩
        exact ⟨hxV, (hΔ_U ▸ hP_U.symm ▸ hxL).1⟩
  refine ⟨Δ₁ ∪ Δ₂, hΔ_disc, hΔ_bd, Or.inr ⟨u, v, huv, hFV_eq, ?_⟩⟩
  rwa [hΔ_interSet]

/-- Statement of Graph Minors XV, (3.3) (pages 120–121):
"Let $\Sigma$ be a surface and let $\phi \ge 3$ be an integer. Let $\mathscr{T}^*$ be a
tangle in a graph $G$, and let $H, \eta, \mathscr{T}$ be a $\Sigma$-span. Let $\Lambda
\subseteq \Sigma$ be a region of $H$ such that $H \cap bd(\Lambda)$ is a circuit, and let
$a_1, \dots, a_\phi, b_1, \dots, b_\phi$ be distinct vertices of this circuit, in order,
such that $\{a_1, \dots, a_\phi, b_1, \dots, b_\phi\}$ is free with respect to
$\mathscr{T}$. For $1 \le i \le \phi$ let $P_i$ be an $\eta(H)$-path with ends $\eta(a_i),
\eta(b_i)$, such that* ... *$P_1, \dots, P_\phi$ are mutually disjoint. Then there is a
$\Sigma'$-span of order $\phi$, where $\Sigma'$ is the surface obtained by adding a crosscap
to $\Sigma$." -/
def GM15Theorem33Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S]
    {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ φ : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (Λ : Set S) (P : Fin φ → Graph α β) (a b : Fin φ → S),
    IsSigmaSpan G H η θ_star θ T_star T →
    Λ ∈ H.R → IsOArc (subBd Λ) → (H.interSet (subBd Λ)).IsCircuit →
    3 ≤ φ → φ ≤ θ →
    ((List.ofFn a ++ List.ofFn b).Nodup) →
    GM12.IsListedInOrderOn (subBd Λ) (List.ofFn a ++ List.ofFn b) →
    (∀ i : Fin φ, a i ∈ H.V ∩ subBd Λ ∧ b i ∈ H.V ∩ subBd Λ) →
    (∀ i : Fin φ, IsHPathWithEnds G η.imageGraph (P i) (η.vMap (a i)) (η.vMap (b i))) →
    Pairwise (fun i j => Disjoint V(P i) V(P j)) →
    IsFreeSet H.toHypergraph T θ (range a ∪ range b) →
    ∃ (S' : Type w) (_ : TopologicalSpace S') (_ : T2Space S'),
      IsObtainedByAddingCrosscap S S' ∧
      ∃ (H' : Drawing S') (η' : SpanEmbedding H' G)
        (T' : Set (Hypergraph S' (Set S') × Hypergraph S' (Set S'))),
        IsSigmaSpan G H' η' θ_star φ T_star T'

/-- **Graph Minors XV, (3.3), Claim (2)** (page 121):
"Every $X \subseteq \{a_1, \dots, a_\phi, b_1, \dots, b_\phi\}$ with $|X| \le \phi$ is free
with respect to $\mathscr{T}_1$." -/
theorem theorem_3_3_claim_2 {S : Type w} [TopologicalSpace S]
    {H : Drawing S} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {θ φ : ℕ} {Y X : Set S}
    (hT : IsTangle H.toHypergraph θ T)
    (hFree : IsFreeSet H.toHypergraph T θ Y)
    (hXY : X ⊆ Y) (hX : X.ncard ≤ φ) :
    IsFreeSet H.toHypergraph (GM10.truncation T φ) φ X := by
  have hFreeX : IsFreeSet H.toHypergraph T θ X := hFree.subset hT hXY
  exact ⟨hFreeX.1, hX, fun _ _ hAB hXA => hFreeX.2.2 hAB.1 hXA⟩

/-- **Graph Minors XV, (3.3), Claim (3)** (page 121):
"For every $O$-arc $F \subseteq \Sigma$ with $F \cap U(H') \subseteq V(H')$ and $|F \cap
V(H')| \le 2$, there is a dial $\Delta \subseteq \Sigma$ for $F, H' \cap \Sigma_1$ with $|X
\cap \Delta| \le |F \cap V(H')|$." -/
theorem theorem_3_3_claim_3 {S : Type w} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) [ConnectedSpace S]
    {H : Drawing S} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {θ : ℕ} {X F : Set S}
    (hRigid : IsRigid H)
    (hT : IsTangle H.toHypergraph θ T)
    (hθ : 3 ≤ θ)
    (hFree : IsFreeSet H.toHypergraph T θ X)
    (hF : IsOArc F) (hFU : F ∩ H.U ⊆ H.V) (hFV : (F ∩ H.V).ncard ≤ 2) :
    ∃ Δ : Set S, IsDial H F Δ ∧ (X ∩ Δ).ncard ≤ (F ∩ H.V).ncard := by
  obtain ⟨Δ, hDial⟩ := hRigid F hF hFU hFV
  have hMemT :
      ((H.interSet Δ).toHypergraph, (H.interSet (closure (univ \ Δ))).toHypergraph) ∈ T :=
    (theorem_3_1_proof H θ T Δ hS inferInstance hRigid hT hθ hDial.1
      (hDial.2.1 ▸ hFU) (hDial.2.1 ▸ hFV)).mpr (hDial.2.1.symm ▸ hDial)
  obtain ⟨_, hOrd⟩ := isSeparation_interSet_of_isClosed H hDial.1.isClosed (hDial.2.1 ▸ hFU)
  have hFree_sub : IsFreeSet H.toHypergraph T θ (X ∩ Δ) :=
    hFree.subset hT inter_subset_left
  have hSubA : X ∩ Δ ⊆ (H.interSet Δ).toHypergraph.vertexSet := by
    change X ∩ Δ ⊆ (H.interSet Δ).V
    rw [interSet_V_of_isClosed H hDial.1.isClosed]
    exact inter_subset_inter_left Δ hFree.1
  have hLe : (X ∩ Δ).ncard ≤ separationOrder (H.interSet Δ).toHypergraph
      (H.interSet (closure (univ \ Δ))).toHypergraph :=
    hFree_sub.2.2 hMemT hSubA
  exact ⟨Δ, hDial, hDial.2.1 ▸ hOrd ▸ hLe⟩

/-- Statement of Graph Minors XV, (3.4) (page 122):
"Let $\Sigma$ be a surface and let $k \ge 3$ be an integer. Let $\mathscr{T}^*$ be a tangle
in a graph $G$, and let $H, \mathscr{T}$ be a $\Sigma$-span of order $\theta$. Let $\Lambda
\subseteq \Sigma$ be a region of $H$ such that $H \cap bd(\Lambda)$ is a circuit, and let
$v_1, \dots, v_{2k}$ be distinct vertices of this circuit, in order, such that $\{v_1,
\dots, v_{2k}\}$ is free with respect to $\mathscr{T}$. Let $H' \subseteq G$ be a drawing in
$\Sigma$ such that $H' \cap (\Sigma - \Lambda) = H$ and $H' = H \cup P_1 \cup \dots \cup
P_{k-1}$, where $P_i$ is a path with ends $v_i, v_{2k-i}$ for $1 \le i \le k - 1$. Let
$\mathscr{T}'$ be a tangle in $H'$ induced by $\mathscr{T}$; then $H', \mathscr{T}'$ is a
$\Sigma$-span of order $\theta$. Moreover, let $r_1, r_2 \subseteq \Lambda$ be the regions
of $H'$ incident with $v_k, v_{2k}$ respectively; then $d'(r_1, r_2) \ge 2k - 6$, and
$d'(v_k, v_{2k}) \ge 2k - 8$, where $d'$ is the metric of $\mathscr{T}'."

Here "$H' \subseteq G$" means that the span embedding `η'` of $H'$ agrees with `η` on $H$. The
printed statement is false unless each $P_i$ meets $H$ only in its ends and the paths are disjoint
(see the correction to (3.4) in `corrections/GM15.md`), so we add these two hypotheses. The proof
uses both ("the disjoint paths $P_1, \dots, P_{k-1}$"), and so do the uses in Section 7. -/
def GM15Theorem34Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ k : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ)
    (Λ : Set S) (v : Fin (2 * k) → S) (H' : Drawing S) (η' : SpanEmbedding H' G)
    (P : Fin (k - 1) → Drawing S) (i_k i_last : Fin (2 * k)),
    IsSigmaSpan G H η θ_star θ T_star T →
    HasTangleMetric H θ T d →
    Λ ∈ H.R → IsOArc (subBd Λ) → (H.interSet (subBd Λ)).IsCircuit →
    3 ≤ k →
    (List.ofFn v).Nodup →
    GM12.IsListedInOrderOn (subBd Λ) (List.ofFn v) →
    (∀ i : Fin (2 * k), v i ∈ H.V ∩ subBd Λ) →
    IsFreeSet H.toHypergraph T θ (range v) →
    (∀ x ∈ H.V, η'.vMap x = η.vMap x) → (∀ e ∈ H.E, η'.eMap e = η.eMap e) →
    H'.interSet (univ \ Λ) = H →
    H'.V = H.V ∪ ⋃ j : Fin (k - 1), (P j).V →
    H'.E = H.E ∪ ⋃ j : Fin (k - 1), (P j).E →
    (∀ j : Fin (k - 1),
      (P j).IsPathBetween (v ⟨j.val, by omega⟩) (v ⟨2 * k - 2 - j.val, by omega⟩)) →
    (∀ j : Fin (k - 1), (P j).U ∩ H.U = {v ⟨j.val, by omega⟩, v ⟨2 * k - 2 - j.val, by omega⟩}) →
    Pairwise (fun j₁ j₂ => Disjoint (P j₁).U (P j₂).U) →
    i_k.val = k - 1 → i_last.val = 2 * k - 1 →
    ∃ (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (d' : Set S → Set S → ℕ) (r₁ r₂ : Set S),
      IsSigmaSpan G H' η' θ_star θ T_star T' ∧
      HasTangleMetric H' θ T' d' ∧
      r₁ ∈ H'.R ∧ r₂ ∈ H'.R ∧ r₁ ⊆ Λ ∧ r₂ ⊆ Λ ∧
      H'.U \ Λ = H.U ∧
      T' = GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ ∧
      (∀ x ∈ H.A, ∀ y ∈ H.A, d x y ≤ d' x y) ∧
      IsOArc (subBd r₁) ∧ IsOArc (subBd r₂) ∧
      (H'.interSet (subBd r₁)).IsCircuit ∧ (H'.interSet (subBd r₂)).IsCircuit ∧
      v i_k ∈ subBd r₁ ∧ v i_last ∈ subBd r₂ ∧
      (∀ w₁ w₂ w₃ w₄ : S,
        w₁ ∈ H.V ∩ subBd Λ → w₂ ∈ H.V ∩ subBd Λ →
        w₃ ∈ H.V ∩ subBd Λ → w₄ ∈ H.V ∩ subBd Λ →
        (List.ofFn (fun j : Fin (k - 1) => v ⟨j.val, by omega⟩) ++ [w₁, w₂, w₃, w₄] ++
          List.ofFn (fun j : Fin k => v ⟨k + j.val, by omega⟩)).Nodup →
        GM12.IsListedInOrderOn (subBd Λ)
          (List.ofFn (fun j : Fin (k - 1) => v ⟨j.val, by omega⟩) ++ [w₁, w₂, w₃, w₄] ++
            List.ofFn (fun j : Fin k => v ⟨k + j.val, by omega⟩)) →
        w₁ ∈ (H'.interSet (subBd r₁)).V ∧ w₂ ∈ (H'.interSet (subBd r₁)).V ∧
        w₃ ∈ (H'.interSet (subBd r₁)).V ∧ w₄ ∈ (H'.interSet (subBd r₁)).V ∧
        OccurInCircuitOrder (H'.interSet (subBd r₁)) w₁ w₂ w₃ w₄) ∧
      (∀ u₁ u₂ u₃ u₄ : S,
        u₁ ∈ H.V ∩ subBd Λ → u₂ ∈ H.V ∩ subBd Λ →
        u₃ ∈ H.V ∩ subBd Λ → u₄ ∈ H.V ∩ subBd Λ →
        (List.ofFn (fun j : Fin (2 * k - 1) => v ⟨j.val, by omega⟩) ++ [u₁, u₂, u₃, u₄]).Nodup →
        GM12.IsListedInOrderOn (subBd Λ)
          (List.ofFn (fun j : Fin (2 * k - 1) => v ⟨j.val, by omega⟩) ++ [u₁, u₂, u₃, u₄]) →
        u₁ ∈ (H'.interSet (subBd r₂)).V ∧ u₂ ∈ (H'.interSet (subBd r₂)).V ∧
        u₃ ∈ (H'.interSet (subBd r₂)).V ∧ u₄ ∈ (H'.interSet (subBd r₂)).V ∧
        OccurInCircuitOrder (H'.interSet (subBd r₂)) u₁ u₂ u₃ u₄) ∧
      2 * k - 6 ≤ d' r₁ r₂ ∧ 2 * k - 8 ≤ d' {v i_k} {v i_last}

/-- Graph Minors XV, (3.4) (page 122), applied to a drawing $H'$ that is built: given paths
$P_1, \dots, P_{k-1}$ of $G$ that meet $\eta(H)$ only in their ends, there is a drawing
$H' = H \cup P_1 \cup \dots \cup P_{k-1}$ in $\Sigma$ with the paths drawn across $\Lambda$, and
(3.4) applies to it. This is the form used in Section 7; it is proved from
`GM15Theorem34Statement` in `GraphMinor/GM15/Section3Given.lean`. -/
def GM15Theorem34DrawnStatement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ k : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ)
    (Λ : Set S) (v : Fin (2 * k) → S) (P : Fin (k - 1) → Graph α β)
    (i_k i_last : Fin (2 * k)),
    IsSigmaSpan G H η θ_star θ T_star T →
    HasTangleMetric H θ T d →
    Λ ∈ H.R → IsOArc (subBd Λ) → (H.interSet (subBd Λ)).IsCircuit →
    3 ≤ k →
    (List.ofFn v).Nodup →
    GM12.IsListedInOrderOn (subBd Λ) (List.ofFn v) →
    (∀ i : Fin (2 * k), v i ∈ H.V ∩ subBd Λ) →
    IsFreeSet H.toHypergraph T θ (range v) →
    (∀ j : Fin (k - 1), ∃ i₁ i₂ : Fin (2 * k),
      i₁.val = j.val ∧ i₂.val = 2 * k - 2 - j.val ∧
      IsHPathWithEnds G η.imageGraph (P j) (η.vMap (v i₁)) (η.vMap (v i₂))) →
    Pairwise (fun j₁ j₂ => Disjoint V(P j₁) V(P j₂)) →
    i_k.val = k - 1 → i_last.val = 2 * k - 1 →
    ∃ (H' : Drawing S) (η' : SpanEmbedding H' G)
      (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (d' : Set S → Set S → ℕ) (r₁ r₂ : Set S),
      IsSigmaSpan G H' η' θ_star θ T_star T' ∧
      HasTangleMetric H' θ T' d' ∧
      r₁ ∈ H'.R ∧ r₂ ∈ H'.R ∧ r₁ ⊆ Λ ∧ r₂ ⊆ Λ ∧
      H'.interSet (univ \ Λ) = H ∧
      H'.U \ Λ = H.U ∧
      H.IsSubdrawing H' ∧
      (∀ x ∈ H.V, η'.vMap x = η.vMap x) ∧
      (∀ e ∈ H.E, η'.eMap e = η.eMap e) ∧
      η'.imageGraph = subgraphUnion G η.imageGraph (subgraphSUnion G (range P)) ∧
      T' = GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ ∧
      (∀ x ∈ H.A, ∀ y ∈ H.A, d x y ≤ d' x y) ∧
      IsOArc (subBd r₁) ∧ IsOArc (subBd r₂) ∧
      (H'.interSet (subBd r₁)).IsCircuit ∧ (H'.interSet (subBd r₂)).IsCircuit ∧
      v i_k ∈ subBd r₁ ∧ v i_last ∈ subBd r₂ ∧
      (∀ w₁ w₂ w₃ w₄ : S,
        w₁ ∈ H.V ∩ subBd Λ → w₂ ∈ H.V ∩ subBd Λ →
        w₃ ∈ H.V ∩ subBd Λ → w₄ ∈ H.V ∩ subBd Λ →
        (List.ofFn (fun j : Fin (k - 1) => v ⟨j.val, by omega⟩) ++ [w₁, w₂, w₃, w₄] ++
          List.ofFn (fun j : Fin k => v ⟨k + j.val, by omega⟩)).Nodup →
        GM12.IsListedInOrderOn (subBd Λ)
          (List.ofFn (fun j : Fin (k - 1) => v ⟨j.val, by omega⟩) ++ [w₁, w₂, w₃, w₄] ++
            List.ofFn (fun j : Fin k => v ⟨k + j.val, by omega⟩)) →
        w₁ ∈ (H'.interSet (subBd r₁)).V ∧ w₂ ∈ (H'.interSet (subBd r₁)).V ∧
        w₃ ∈ (H'.interSet (subBd r₁)).V ∧ w₄ ∈ (H'.interSet (subBd r₁)).V ∧
        OccurInCircuitOrder (H'.interSet (subBd r₁)) w₁ w₂ w₃ w₄) ∧
      (∀ u₁ u₂ u₃ u₄ : S,
        u₁ ∈ H.V ∩ subBd Λ → u₂ ∈ H.V ∩ subBd Λ →
        u₃ ∈ H.V ∩ subBd Λ → u₄ ∈ H.V ∩ subBd Λ →
        (List.ofFn (fun j : Fin (2 * k - 1) => v ⟨j.val, by omega⟩) ++ [u₁, u₂, u₃, u₄]).Nodup →
        GM12.IsListedInOrderOn (subBd Λ)
          (List.ofFn (fun j : Fin (2 * k - 1) => v ⟨j.val, by omega⟩) ++ [u₁, u₂, u₃, u₄]) →
        u₁ ∈ (H'.interSet (subBd r₂)).V ∧ u₂ ∈ (H'.interSet (subBd r₂)).V ∧
        u₃ ∈ (H'.interSet (subBd r₂)).V ∧ u₄ ∈ (H'.interSet (subBd r₂)).V ∧
        OccurInCircuitOrder (H'.interSet (subBd r₂)) u₁ u₂ u₃ u₄) ∧
      2 * k - 6 ≤ d' r₁ r₂ ∧ 2 * k - 8 ≤ d' {v i_k} {v i_last}

/-- Statement of Graph Minors XV, (3.5) (page 123):
"Let $\Sigma$ be a surface and let $\phi \ge 3$ be an integer. Let $\mathscr{T}^*$ be a
tangle in a graph $G$, and let $H, \eta, \mathscr{T}$ be a $\Sigma$-span. Let $\Lambda_1,
\Lambda_2 \subseteq \Sigma$ be distinct regions of $H$ so that $H \cap bd(\Lambda_i)$ is a
circuit $C_i$ ($i = 1, 2$), and no region of $H$ is incident with a vertex in $C_1$ and with
a vertex in $C_2$. Let $a_1, \dots, a_\phi$ be distinct vertices of $C_1$ in order, and let
$b_1, \dots, b_\phi$ be distinct vertices of $C_2$ in order (under some orientations of
$C_1$ and $C_2$), such that $\{a_1, \dots, a_\phi\}$ and $\{b_1, \dots, b_\phi\}$ are free
with respect to $\mathscr{T}$. For $1 \le i \le \phi$ let $P_i$ be an $\eta(H)$-path with
ends $\eta(a_i), \eta(b_i)$, such that $P_1, \dots, P_\phi$ are mutually disjoint. Then
there is a $\Sigma'$-span of order $\phi$, where $\Sigma'$ is the surface obtained by adding
a handle to $\Sigma$."

Here we depart from the paper by also assuming the line condition required by Graph Minors XII,
(5.1): every `H`-normal line `F ⊆ Σ - (Λ₁ ∪ Λ₂)` meeting both `bd(Λ₁)` and `bd(Λ₂)` satisfies
`ϕ ≤ |F ∩ V(H)|` (at `ϕ = 3` this follows from the hypothesis that no region meets both `C₁` and
`C₂`, as proved in `line_ncard_ge_three_of_no_common_region`). -/
def GM15Theorem35Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S]
    {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ φ : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (Λ₁ Λ₂ : Set S) (P : Fin φ → Graph α β) (a b : Fin φ → S),
    IsSigmaSpan G H η θ_star θ T_star T →
    Λ₁ ∈ H.R → Λ₂ ∈ H.R → Λ₁ ≠ Λ₂ →
    IsOArc (subBd Λ₁) → IsOArc (subBd Λ₂) →
    (H.interSet (subBd Λ₁)).IsCircuit → (H.interSet (subBd Λ₂)).IsCircuit →
    (∀ r ∈ H.R, (closure r ∩ (H.V ∩ subBd Λ₁)).Nonempty →
      Disjoint (closure r) (H.V ∩ subBd Λ₂)) →
    (∀ F : Set S, IsLine F → H.IsNormal F → F ⊆ univ \ (Λ₁ ∪ Λ₂) →
      (F ∩ subBd Λ₁).Nonempty → (F ∩ subBd Λ₂).Nonempty → φ ≤ (F ∩ H.V).ncard) →
    3 ≤ φ → φ ≤ θ →
    (List.ofFn a).Nodup → (List.ofFn b).Nodup →
    GM12.IsListedInOrderOn (subBd Λ₁) (List.ofFn a) →
    GM12.IsListedInOrderOn (subBd Λ₂) (List.ofFn b) →
    (∀ i : Fin φ, a i ∈ H.V ∩ subBd Λ₁ ∧ b i ∈ H.V ∩ subBd Λ₂) →
    (∀ i : Fin φ, IsHPathWithEnds G η.imageGraph (P i) (η.vMap (a i)) (η.vMap (b i))) →
    Pairwise (fun i j => Disjoint V(P i) V(P j)) →
    IsFreeSet H.toHypergraph T θ (range a) →
    IsFreeSet H.toHypergraph T θ (range b) →
    ∃ (S' : Type w) (_ : TopologicalSpace S') (_ : T2Space S'),
      IsObtainedByAddingHandle S S' ∧
      ∃ (H' : Drawing S') (η' : SpanEmbedding H' G)
        (T' : Set (Hypergraph S' (Set S') × Hypergraph S' (Set S'))),
        IsSigmaSpan G H' η' θ_star φ T_star T'

/-- At `φ = 3`, the line condition in `GM15Theorem35Statement` follows from the paper's hypothesis
that no region of `H` meets both `H.V ∩ subBd Λ₁` and `H.V ∩ subBd Λ₂`: if an `H`-normal line `F`
meeting both `subBd Λ₁` and `subBd Λ₂` had `|F ∩ H.V| < 3`, its subline between those two boundary
points would have interior disjoint from `H.U` and hence lie in a single region meeting both
circuits. -/
theorem line_ncard_ge_three_of_no_common_region {S : Type w} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S)
    {H : Drawing S} {Λ₁ Λ₂ F : Set S}
    (hΛ₁ : Λ₁ ∈ H.R) (hΛ₂ : Λ₂ ∈ H.R)
    (hNo_common_region : ∀ r ∈ H.R, (closure r ∩ (H.V ∩ subBd Λ₁)).Nonempty →
      Disjoint (closure r) (H.V ∩ subBd Λ₂))
    (hF : IsLine F) (hFN : H.IsNormal F)
    (hF₁ : (F ∩ subBd Λ₁).Nonempty) (hF₂ : (F ∩ subBd Λ₂).Nonempty) :
    3 ≤ (F ∩ H.V).ncard := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hSubBd_U : ∀ {Λ : Set S}, Λ ∈ H.R → subBd Λ ⊆ H.U := by
    intro Λ hΛ z hz
    by_contra hz_not_U
    obtain ⟨r, hr, hzr⟩ := GM11.exists_region_of_notMem hz_not_U
    obtain ⟨w, hwr, hwΛ⟩ := mem_closure_iff.mp hz.1 r (GM11.region_isOpen hr) hzr
    have hrΛ : r = Λ := GM11.region_eq_of_mem hr hΛ hwr hwΛ
    have hzΛ : z ∈ Λ := hrΛ ▸ hzr
    have hz_fr : z ∈ frontier Λ := subBd_eq_frontier Λ ▸ hz
    exact ((GM11.region_isOpen hΛ).interior_eq ▸ hz_fr.2) hzΛ
  obtain ⟨z₁, hz₁F, hz₁_bd⟩ := hF₁
  obtain ⟨z₂, hz₂F, hz₂_bd⟩ := hF₂
  have hz₁V : z₁ ∈ H.V := hFN ⟨hz₁F, hSubBd_U hΛ₁ hz₁_bd⟩
  have hz₂V : z₂ ∈ H.V := hFN ⟨hz₂F, hSubBd_U hΛ₂ hz₂_bd⟩
  have hz₁₂ : z₁ ≠ z₂ := by
    intro h
    subst h
    exact disjoint_left.mp
      (hNo_common_region Λ₁ hΛ₁ ⟨z₁, hz₁_bd.1, hz₁V, hz₁_bd⟩)
      hz₁_bd.1 ⟨hz₁V, hz₂_bd⟩
  by_contra hlt
  have hFV : (F ∩ H.V).ncard ≤ 2 := by omega
  have hpair_sub : ({z₁, z₂} : Set S) ⊆ F ∩ H.V := by
    rintro z (rfl | rfl)
    · exact ⟨hz₁F, hz₁V⟩
    · exact ⟨hz₂F, hz₂V⟩
  have hFV_eq : F ∩ H.V = {z₁, z₂} := by
    refine (Set.eq_of_subset_of_ncard_le hpair_sub ?_
      (H.finite_V.subset inter_subset_right)).symm
    rw [Set.ncard_pair hz₁₂]
    exact hFV
  have hFU_sub_FV : F ∩ H.U ⊆ F ∩ H.V := fun z hz => ⟨hz.1, hFN hz⟩
  have hFU_eq : F ∩ H.U = {z₁, z₂} :=
    Subset.antisymm (hFU_sub_FV.trans hFV_eq.subset)
      (hFV_eq ▸ inter_subset_inter_right _ H.V_subset_U)
  obtain ⟨f⟩ := hF
  have hLuv : IsLineWithEnds F (f 0).val (f 1).val := ⟨f, rfl, rfl⟩
  obtain ⟨a, ha, rfl, -, -⟩ := hLuv.exists_arc
  obtain ⟨t₁, rfl⟩ := hz₁F
  obtain ⟨t₂, rfl⟩ := hz₂F
  have ht₁₂ : (t₁ : ℝ) ≠ (t₂ : ℝ) := fun he => hz₁₂ (congrArg a (Subtype.ext he))
  have hex_sub : ∃ F₁ : Set S, F₁ ⊆ range a ∧
      (IsLineWithEnds F₁ (a t₁) (a t₂) ∨ IsLineWithEnds F₁ (a t₂) (a t₁)) := by
    rcases lt_or_gt_of_ne ht₁₂ with hlt_t | hgt_t
    · refine ⟨range (pieceA a t₁ t₂), ?_, Or.inl ?_⟩
      · rw [range_pieceA a t₁.property.1 hlt_t.le t₂.property.2]
        rintro x ⟨r, hr, rfl⟩
        exact ⟨⟨r, ⟨t₁.property.1.trans hr.1, hr.2.trans t₂.property.2⟩⟩, (extI_of_mem a _).symm⟩
      · have h := (isArcMap_pieceA ha t₁.property.1 hlt_t t₂.property.2).isLineWithEnds
        rwa [pieceA_zero, pieceA_one, extI_coe, extI_coe] at h
    · refine ⟨range (pieceA a t₂ t₁), ?_, Or.inr ?_⟩
      · rw [range_pieceA a t₂.property.1 hgt_t.le t₁.property.2]
        rintro x ⟨r, hr, rfl⟩
        exact ⟨⟨r, ⟨t₂.property.1.trans hr.1, hr.2.trans t₁.property.2⟩⟩, (extI_of_mem a _).symm⟩
      · have h := (isArcMap_pieceA ha t₂.property.1 hgt_t t₁.property.2).isLineWithEnds
        rwa [pieceA_zero, pieceA_one, extI_coe, extI_coe] at h
  obtain ⟨F₁, hF₁_sub, hF₁_ends⟩ := hex_sub
  have hF₁_line : IsLineWithEnds F₁ (a t₁) (a t₂) :=
    hF₁_ends.elim id Surface.IsLineWithEnds.symm
  obtain ⟨hz₁F₁, hz₂F₁⟩ := ends_mem_of_isLineWithEnds hF₁_line
  obtain ⟨w, hw⟩ := (GM11.isPathConnected_sdiff_pair hF₁_line).nonempty
  have hF₁_diff_U : Disjoint (F₁ \ {a t₁, a t₂}) H.U :=
    disjoint_left.mpr fun z hz hzU => hz.2 (hFU_eq ▸ ⟨hF₁_sub hz.1, hzU⟩)
  have hw_not_U : w ∉ H.U := disjoint_left.mp hF₁_diff_U hw
  obtain ⟨r, hr, hw_r⟩ := GM11.exists_region_of_notMem hw_not_U
  have hF₁_diff_r : F₁ \ {a t₁, a t₂} ⊆ r :=
    GM11.subset_region hr (GM11.isPathConnected_sdiff_pair hF₁_line).isConnected.isPreconnected
      hF₁_diff_U hw hw_r
  have hF₁_cl_r : F₁ ⊆ closure r :=
    (GM11.closure_sdiff_pair hF₁_line).symm.subset.trans (closure_mono hF₁_diff_r)
  exact disjoint_left.mp
    (hNo_common_region r hr ⟨a t₁, hF₁_cl_r hz₁F₁, hz₁V, hz₁_bd⟩)
    (hF₁_cl_r hz₂F₁) ⟨hz₂V, hz₂_bd⟩

/-- **Graph Minors XV, (3.5), Claim (1)** (page 124):
"For every $O$-arc $F \subseteq \Sigma$ with $F \cap U(H') \subseteq V(H')$ and $|F \cap
V(H')| \le 2$, there is a dial $\Delta \subseteq \Sigma$ for $F, H' \cap \Sigma_1$ with $|X
\cap \Delta| \le |F \cap V(H')|$." -/
theorem theorem_3_5_claim_1 {S : Type w} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) [ConnectedSpace S]
    {H : Drawing S} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {θ : ℕ} {Λ₁ Λ₂ X₁ X₂ F : Set S}
    (hRigid : IsRigid H)
    (hT : IsTangle H.toHypergraph θ T)
    (hθ : 3 ≤ θ)
    (hΛ₁ : Λ₁ ∈ H.R) (hΛ₂ : Λ₂ ∈ H.R)
    (hOArc₁ : IsOArc (subBd Λ₁)) (hOArc₂ : IsOArc (subBd Λ₂))
    (hNo_common_region : ∀ r ∈ H.R, (closure r ∩ (H.V ∩ subBd Λ₁)).Nonempty →
      Disjoint (closure r) (H.V ∩ subBd Λ₂))
    (hX₁_sub : X₁ ⊆ H.V ∩ subBd Λ₁) (hX₂_sub : X₂ ⊆ H.V ∩ subBd Λ₂)
    (hX₁_card : 2 < X₁.ncard) (hX₂_card : 2 < X₂.ncard)
    (hFree₁ : IsFreeSet H.toHypergraph T θ X₁)
    (hFree₂ : IsFreeSet H.toHypergraph T θ X₂)
    (hF : IsOArc F) (hFU : F ∩ H.U ⊆ H.V) (hFV : (F ∩ H.V).ncard ≤ 2) :
    ∃ Δ : Set S, IsDial H F Δ ∧ ((X₁ ∪ X₂) ∩ Δ).ncard ≤ (F ∩ H.V).ncard := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨Δ, hDial, hCard₁⟩ := theorem_3_3_claim_3 hS hRigid hT hθ hFree₁ hF hFU hFV
  have hMemT :
      ((H.interSet Δ).toHypergraph, (H.interSet (closure (univ \ Δ))).toHypergraph) ∈ T :=
    (theorem_3_1_proof H θ T Δ hS inferInstance hRigid hT hθ hDial.1
      (hDial.2.1 ▸ hFU) (hDial.2.1 ▸ hFV)).mpr (hDial.2.1.symm ▸ hDial)
  obtain ⟨_, hOrd⟩ := isSeparation_interSet_of_isClosed H hDial.1.isClosed (hDial.2.1 ▸ hFU)
  have hCard₂ : (X₂ ∩ Δ).ncard ≤ (F ∩ H.V).ncard := by
    have hFree_sub : IsFreeSet H.toHypergraph T θ (X₂ ∩ Δ) :=
      hFree₂.subset hT inter_subset_left
    have hSubA : X₂ ∩ Δ ⊆ (H.interSet Δ).toHypergraph.vertexSet := by
      change X₂ ∩ Δ ⊆ (H.interSet Δ).V
      rw [interSet_V_of_isClosed H hDial.1.isClosed]
      exact inter_subset_inter_left Δ hFree₂.1
    exact hDial.2.1 ▸ hOrd ▸ hFree_sub.2.2 hMemT hSubA
  refine ⟨Δ, hDial, ?_⟩
  by_cases hne₁ : (X₁ ∩ Δ).Nonempty
  · by_cases hne₂ : (X₂ ∩ Δ).Nonempty
    · exfalso
      have hSubBd_U : ∀ {Λ : Set S}, Λ ∈ H.R → subBd Λ ⊆ H.U := by
        intro Λ hΛ z hz
        by_contra hz_not_U
        obtain ⟨r, hr, hzr⟩ := GM11.exists_region_of_notMem hz_not_U
        obtain ⟨w, hwr, hwΛ⟩ := mem_closure_iff.mp hz.1 r (GM11.region_isOpen hr) hzr
        have hrΛ : r = Λ := GM11.region_eq_of_mem hr hΛ hwr hwΛ
        have hzΛ : z ∈ Λ := hrΛ ▸ hzr
        have hz_not_Λ : z ∉ Λ := by
          have hz_fr : z ∈ frontier Λ := subBd_eq_frontier Λ ▸ hz
          exact (GM11.region_isOpen hΛ).interior_eq ▸ hz_fr.2
        exact hz_not_Λ hzΛ
      have hMeets : ∀ {Λ Y : Set S}, Λ ∈ H.R → IsOArc (subBd Λ) → Y ⊆ H.V ∩ subBd Λ →
          2 < Y.ncard → (Y ∩ Δ).ncard ≤ (F ∩ H.V).ncard → (Y ∩ Δ).Nonempty →
          ∃ z, z ∈ F ∧ z ∈ H.V ∧ z ∈ subBd Λ := by
        intro Λ Y hΛ hOArc hY_sub hY_card hY_le ⟨y₀, hy₀Y, hy₀Δ⟩
        have hnot_sub : ¬ (subBd Λ ⊆ Δ) := by
          intro hsub
          have hYΔ : Y ∩ Δ = Y := inter_eq_left.mpr (hY_sub.trans (inter_subset_right.trans hsub))
          have hle2 : Y.ncard ≤ 2 := hYΔ ▸ hY_le.trans hFV
          omega
        obtain ⟨y₁, hy₁_bd, hy₁_not_Δ⟩ := not_subset.mp hnot_sub
        have hConn_bd : IsPreconnected (subBd Λ) := by
          obtain ⟨φ⟩ := hOArc
          have hEq : subBd Λ = range (fun z : Circle => (φ z).val) := by
            ext w
            exact ⟨fun hw => ⟨φ.symm ⟨w, hw⟩, by simp⟩, fun ⟨z, hz⟩ => hz ▸ (φ z).property⟩
          rw [hEq]
          exact isPreconnected_range (continuous_subtypeVal.comp φ.continuous)
        have hne_fr : (subBd Λ ∩ frontier Δ).Nonempty := by
          by_contra h
          have hdis : Disjoint (subBd Λ) (frontier Δ) :=
            disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
          exact hy₁_not_Δ (GM14.subset_of_disjoint_frontier hConn_bd hDial.1.isClosed
            hdis (hY_sub hy₀Y).2 hy₀Δ hy₁_bd)
        obtain ⟨z, hz_bd, hz_fr⟩ := hne_fr
        have hz_F : z ∈ F := hDial.2.1 ▸ (subBd_eq_frontier Δ).symm ▸ hz_fr
        have hz_U : z ∈ H.U := hSubBd_U hΛ hz_bd
        exact ⟨z, hz_F, hFU ⟨hz_F, hz_U⟩, hz_bd⟩
      obtain ⟨z₁, hz₁F, hz₁V, hz₁_bd⟩ := hMeets hΛ₁ hOArc₁ hX₁_sub hX₁_card hCard₁ hne₁
      obtain ⟨z₂, hz₂F, hz₂V, hz₂_bd⟩ := hMeets hΛ₂ hOArc₂ hX₂_sub hX₂_card hCard₂ hne₂
      have hz₁₂ : z₁ ≠ z₂ := by
        intro h
        subst h
        exact disjoint_left.mp
          (hNo_common_region Λ₁ hΛ₁ ⟨z₁, hz₁_bd.1, hz₁V, hz₁_bd⟩)
          hz₁_bd.1 ⟨hz₁V, hz₂_bd⟩
      have hpair_sub : ({z₁, z₂} : Set S) ⊆ F ∩ H.V := by
        rintro z (rfl | rfl)
        · exact ⟨hz₁F, hz₁V⟩
        · exact ⟨hz₂F, hz₂V⟩
      have hFV_eq : F ∩ H.V = {z₁, z₂} := by
        refine (Set.eq_of_subset_of_ncard_le hpair_sub ?_
          (H.finite_V.subset inter_subset_right)).symm
        rw [Set.ncard_pair hz₁₂]
        exact hFV
      have hFU_sub_FV : F ∩ H.U ⊆ F ∩ H.V := fun z hz => ⟨hz.1, hFU hz⟩
      have hFU_eq : F ∩ H.U = {z₁, z₂} :=
        Subset.antisymm (hFU_sub_FV.trans hFV_eq.subset)
          (hFV_eq ▸ inter_subset_inter_right _ H.V_subset_U)
      obtain ⟨F₁, _, hF₁_line, _, hF_union, _⟩ := hF.lines hz₁F hz₂F hz₁₂
      have hF₁_sub : F₁ ⊆ F := hF_union ▸ subset_union_left
      obtain ⟨hz₁F₁, hz₂F₁⟩ := ends_mem_of_isLineWithEnds hF₁_line
      obtain ⟨w, hw⟩ := (GM11.isPathConnected_sdiff_pair hF₁_line).nonempty
      have hF₁_diff_U : Disjoint (F₁ \ {z₁, z₂}) H.U :=
        disjoint_left.mpr fun z hz hzU => hz.2 (hFU_eq ▸ ⟨hF₁_sub hz.1, hzU⟩)
      have hw_not_U : w ∉ H.U := disjoint_left.mp hF₁_diff_U hw
      obtain ⟨r, hr, hw_r⟩ := GM11.exists_region_of_notMem hw_not_U
      have hF₁_diff_r : F₁ \ {z₁, z₂} ⊆ r :=
        GM11.subset_region hr (GM11.isPathConnected_sdiff_pair hF₁_line).isConnected.isPreconnected
          hF₁_diff_U hw hw_r
      have hF₁_cl_r : F₁ ⊆ closure r :=
        (GM11.closure_sdiff_pair hF₁_line).symm.subset.trans (closure_mono hF₁_diff_r)
      exact disjoint_left.mp
        (hNo_common_region r hr ⟨z₁, hF₁_cl_r hz₁F₁, hz₁V, hz₁_bd⟩)
        (hF₁_cl_r hz₂F₁) ⟨hz₂V, hz₂_bd⟩
    · rw [not_nonempty_iff_eq_empty] at hne₂
      rw [union_inter_distrib_right, hne₂, union_empty]
      exact hCard₁
  · rw [not_nonempty_iff_eq_empty] at hne₁
    rw [union_inter_distrib_right, hne₁, empty_union]
    exact hCard₂

end PaperLib.GraphMinor.GM15
