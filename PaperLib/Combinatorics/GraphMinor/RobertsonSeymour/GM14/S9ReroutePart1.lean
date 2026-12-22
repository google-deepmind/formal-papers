/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9b
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.Form84
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S5
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S6b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S8
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialBasics

/-!
# Graph Minors XIV, Section 9: Cylinder Rerouting Lemmas for (9.6)

This file proves the cylinder rerouting steps used in the proof of Graph Minors XIV, (9.6)
(pages 48–49) of N. Robertson and P. D. Seymour, *Graph Minors. XIV. Extending an embedding*,
J. Combin. Theory Ser. B **65** (1995) 23–50:

- `isRigidIn_cylinder_9_6`: by (6.1) (`theorem_6_1`), `H' = H.interSet (Δ \ discInt Δ₂)` is a
  rigid drawing in the closed cylinder `Δ \ discInt Δ₂`.
- `circuits_cylinder_9_6`: `C₁ = H'.interSet (subBd Λ)` and `C₂` are circuit subdrawings of `H'`
  bounding `E₁ = closure Λ` and `E₂ = closure Λ_C₂`.
- `regionalDistance_cylinder_9_6`: the regional distance `regionalDistance H' C₂.U C₁.U` in `H'`
  is at least `π + 4`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM14

open Set Function Topology Graph PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM06
    PaperLib.GraphMinor.GM09 PaperLib.GraphMinor.GM10
  PaperLib.GraphMinor.GM11 Hypergraph

universe u v w

variable {S : Type w} [TopologicalSpace S]

/-! ## 1. Boundary Normality and Rigidity of `H' = H.interSet (Δ \ discInt Δ₂)` -/

/-- If `subBd D` is `α`-normal for a 3-segregation `S_seg` of `G'` compatible with `H`, then
`subBd D ∩ H.U ⊆ H.V`. -/
@[nolint unusedArguments] theorem subBd_inter_U_subset_V_of_normal [T2Space S] {α : Type u}
    {β : Type v}
    {G' : Graph α β} {H : Drawing S} {η' : SpanEmbedding H G'}
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    {D : Set S}
    (hSeg : IsThreeSegregation G' S_seg)
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    (hComp : IsCompatibleWith G' H η' S_seg α_disc α_pt)
    (hNorm : IsArrangementNormal S_seg α_disc α_pt (subBd D)) :
    subBd D ∩ H.U ⊆ H.V := by
  rintro x ⟨hxbd, hxU⟩
  by_contra hxnotV
  obtain ⟨e, he, hxe⟩ := H.exists_edge_of_mem hxU hxnotV
  have he_G' : η'.eMap e ∈ E(G') := η'.imageGraph_le.edgeSet_mono (η'.bijOn_e.mapsTo he)
  have he_union : η'.eMap e ∈ E(subgraphSUnion G' ((fun S₁ : Society α β => S₁.G) '' S_seg)) :=
    hSeg.1.union_eq.symm ▸ he_G'
  simp only [subgraphSUnion, edgeSet_restrict, mem_inter_iff, mem_iUnion, mem_image,
    exists_prop] at he_union
  obtain ⟨_, ⟨S₀, hS₀, rfl⟩, he_S₀⟩ := he_union.2
  have he_disc : e ⊆ α_disc S₀ := (hComp.inter_E_iff S₀ hS₀ e he).mpr he_S₀
  obtain ⟨y, hy_bar, rfl⟩ := hNorm S₀ hS₀ ⟨hxbd, he_disc hxe⟩
  have hx_bd_S₀ : α_pt y ∈ H.U ∩ subBd (α_disc S₀) :=
    ⟨hxU, (hArr.isClosedDisc S₀ hS₀).2 y hy_bar⟩
  rw [hComp.bd_inter_eq S₀ hS₀] at hx_bd_S₀
  exact hxnotV hx_bd_S₀.1

private theorem frontier_sdiff_subset (A B : Set S) :
    frontier (A \ B) ⊆ frontier A ∪ frontier B := by
  have h1 : A \ B = A ∩ Bᶜ := rfl
  rw [h1]
  refine (frontier_inter_subset A Bᶜ).trans ?_
  rintro x (⟨hx1, _⟩ | ⟨_, hx2⟩)
  · exact Or.inl hx1
  · rw [frontier_compl] at hx2
    exact Or.inr hx2

/-- For closed discs `Δ₂ ⊆ Δ \ subBd Δ` on a closed surface `S`, the cylinder `Δ \ discInt Δ₂` is
closed, `subBd (Δ \ discInt Δ₂) = subBd Δ ∪ subBd Δ₂`, and `Disjoint (subBd Δ) (subBd Δ₂)`. -/
theorem cylinder_closed_and_subBd [T2Space S] (hS : IsClosedSurface S)
    {Δ Δ₂ : Set S} (hΔ : IsClosedDisc Δ) (hΔ₂ : IsClosedDisc Δ₂)
    (hΔ₂_sub : Δ₂ ⊆ Δ \ subBd Δ) :
    IsClosed (Δ \ discInt Δ₂) ∧
    subBd (Δ \ discInt Δ₂) = subBd Δ ∪ subBd Δ₂ ∧
    Disjoint (subBd Δ) (subBd Δ₂) := by
  have hman : ∀ x : S, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  have hcl_Cyl : IsClosed (Δ \ discInt Δ₂) :=
    hΔ.isClosed.sdiff (hΔ₂.isOpen_discInt hman)
  have hbd_Δ : subBd Δ = discBd Δ := IsClosedDisc.subBd_eq_discBd hS hΔ
  have hbd_Δ₂ : subBd Δ₂ = discBd Δ₂ := IsClosedDisc.subBd_eq_discBd hS hΔ₂
  have hbd₂_sub : subBd Δ₂ ⊆ Δ₂ := fun x hx => Surface.discBd_subset Δ₂ (hbd_Δ₂ ▸ hx)
  have hdisj_bd : Disjoint (subBd Δ) (subBd Δ₂) :=
    disjoint_left.mpr fun x hxΔ hxΔ₂ => (hΔ₂_sub (hbd₂_sub hxΔ₂)).2 hxΔ
  obtain ⟨hOD₂, hcl_int₂, hbd_int₂⟩ := IsClosedDisc.isOpenDisc_diff_subBd hS hΔ₂
  have hdiscInt_eq : discInt Δ₂ = Δ₂ \ subBd Δ₂ := by
    rw [discInt, hbd_Δ₂]
  have hfr_int₂ : frontier (discInt Δ₂) = subBd Δ₂ := by
    rw [hdiscInt_eq, ← subBd_eq_frontier, hbd_int₂]
  have hsubBd_eq : subBd (Δ \ discInt Δ₂) = subBd Δ ∪ subBd Δ₂ := by
    rw [subBd_eq_frontier, subBd_eq_frontier Δ]
    apply Subset.antisymm
    · intro x hx
      have hx_diff := frontier_sdiff_subset Δ (discInt Δ₂) hx
      rw [hfr_int₂] at hx_diff
      exact hx_diff
    · rintro x (hxΔ | hxΔ₂)
      · have hx_in_Δ : x ∈ Δ := hΔ.isClosed.closure_eq ▸ hxΔ.1
        have hx_not_Δ₂ : x ∉ Δ₂ := fun h => (hΔ₂_sub h).2 ((subBd_eq_frontier Δ).symm ▸ hxΔ)
        have hx_in_Cyl : x ∈ Δ \ discInt Δ₂ := ⟨hx_in_Δ, fun h => hx_not_Δ₂ h.1⟩
        refine ⟨subset_closure hx_in_Cyl, fun hx_int => ?_⟩
        exact hxΔ.2 (interior_mono sdiff_subset hx_int)
      · have hx_in_Δ₂ : x ∈ Δ₂ := hbd₂_sub hxΔ₂
        have hx_in_Cyl : x ∈ Δ \ discInt Δ₂ :=
          ⟨(hΔ₂_sub hx_in_Δ₂).1, fun h => h.2 (hbd_Δ₂ ▸ hxΔ₂)⟩
        refine ⟨subset_closure hx_in_Cyl, fun hx_int => ?_⟩
        have hx_cl_int₂ : x ∈ closure (discInt Δ₂) := by
          rw [hdiscInt_eq, hcl_int₂]
          exact hx_in_Δ₂
        obtain ⟨y, hy_int, hy_int₂⟩ :=
          mem_closure_iff.mp hx_cl_int₂ (interior (Δ \ discInt Δ₂)) isOpen_interior hx_int
        exact (interior_subset hy_int).2 hy_int₂
  exact ⟨hcl_Cyl, hsubBd_eq, hdisj_bd⟩

/-- By (6.1) (`theorem_6_1_proof`), `H' = H.interSet (Δ \ discInt Δ₂)` is a rigid drawing in the
closed
cylinder `Δ \ discInt Δ₂` when `H ∩ closure (univ \ Δ)` has a circuit `C_out` and `H` has a circuit
`C` with `C.U ⊆ Δ₂`. -/
theorem isRigidIn_cylinder_9_6 [T2Space S] [ConnectedSpace S] {α : Type u} {β : Type v}
    (hS : IsClosedSurface S)
    {G' : Graph α β} {H C C_out : Drawing S} {η' : SpanEmbedding H G'}
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    {Δ Δ₂ : Set S}
    (hRig : IsRigid H)
    (hSeg : IsThreeSegregation G' S_seg)
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    (hComp : IsCompatibleWith G' H η' S_seg α_disc α_pt)
    (hΔ : IsClosedDisc Δ) (hΔ₂ : IsClosedDisc Δ₂)
    (hΔ₂_sub : Δ₂ ⊆ Δ \ subBd Δ)
    (hNorm_Δ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ))
    (hNorm_Δ₂ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ₂))
    (hCout_cir : C_out.IsCircuit)
    (hCout_sub : C_out.IsSubdrawing (H.interSet (closure (univ \ Δ))))
    (hC_cir : C.IsCircuit) (hC_sub : C.IsSubdrawing H) (hCU_sub : C.U ⊆ Δ₂) :
    IsRigidIn (H.interSet (Δ \ discInt Δ₂)) (Δ \ discInt Δ₂) := by
  let Cyl := Δ \ discInt Δ₂
  obtain ⟨hcl_Cyl, hbd_Cyl, hdisj_bd⟩ := cylinder_closed_and_subBd hS hΔ hΔ₂ hΔ₂_sub
  have hbd_Δ_HV : subBd Δ ∩ H.U ⊆ H.V :=
    subBd_inter_U_subset_V_of_normal hSeg hArr hComp hNorm_Δ
  have hbd_Δ₂_HV : subBd Δ₂ ∩ H.U ⊆ H.V :=
    subBd_inter_U_subset_V_of_normal hSeg hArr hComp hNorm_Δ₂
  have hbd_Cyl_HV : subBd Cyl ∩ H.U ⊆ H.V := by
    rw [hbd_Cyl, union_inter_distrib_right]
    exact union_subset hbd_Δ_HV hbd_Δ₂_HV
  have hbd_Δ_eq : subBd Δ = discBd Δ := IsClosedDisc.subBd_eq_discBd hS hΔ
  have hbd_Δ₂_eq : subBd Δ₂ = discBd Δ₂ := IsClosedDisc.subBd_eq_discBd hS hΔ₂
  obtain ⟨hOD₂, hcl_int₂, hbd_int₂⟩ := IsClosedDisc.isOpenDisc_diff_subBd hS hΔ₂
  have hdiscInt_eq : discInt Δ₂ = Δ₂ \ subBd Δ₂ := by rw [discInt, hbd_Δ₂_eq]
  refine theorem_6_1_proof hRig hcl_Cyl hbd_Cyl_HV ?_ ?_
  · intro D hD hD_bd hD_not
    by_cases hD_sub_Δ : D ⊆ Δ
    · have hD_not_compl : ¬ (D ⊆ univ \ discInt Δ₂) := fun hsub =>
        hD_not (fun x hx => ⟨hD_sub_Δ hx, (hsub hx).2⟩)
      have hD_bd_compl : subBd D ⊆ univ \ discInt Δ₂ :=
        hD_bd.trans (fun x hx => ⟨mem_univ x, hx.2⟩)
      have hO_int₂ : IsOArc (subBd (discInt Δ₂)) := by
        rw [hdiscInt_eq, hbd_int₂, hbd_Δ₂_eq]
        exact hΔ₂.isOArc_discBd
      have hcl_int₂_disc : IsClosedDisc (closure (discInt Δ₂)) := by
        rw [hdiscInt_eq, hcl_int₂]
        exact hΔ₂
      obtain ⟨Δ', hΔ'_disc, hΔ'_sub_D, hΔ'_inter_compl, hΔ'_bd_compl⟩ :=
        subsurf_compl_openDisc hS (hdiscInt_eq ▸ hOD₂) hO_int₂ hcl_int₂_disc
          hD hD_bd_compl hD_not_compl
      have hΔ'_sub_Δ : Δ' ⊆ Δ := hΔ'_sub_D.trans hD_sub_Δ
      have hbd_compl_eq : subBd (univ \ discInt Δ₂) = subBd Δ₂ := by
        rw [subBd_eq_frontier, ← compl_eq_univ_sdiff, frontier_compl,
          hdiscInt_eq, ← subBd_eq_frontier, hbd_int₂]
      refine ⟨Δ', hΔ'_disc, hΔ'_sub_D, ?_, ?_⟩
      · rw [← hΔ'_inter_compl]
        ext x
        exact ⟨fun ⟨hxΔ', hxΔ, hxnot⟩ => ⟨hxΔ', mem_univ x, hxnot⟩,
          fun ⟨hxΔ', _, hxnot⟩ => ⟨hxΔ', hΔ'_sub_Δ hxΔ', hxnot⟩⟩
      · rw [hbd_Cyl]
        exact (hbd_compl_eq ▸ hΔ'_bd_compl).trans subset_union_right
    · obtain ⟨Δ', hΔ'_disc, hΔ'_sub_D, hΔ'_inter_Δ, hΔ'_bd_Δ⟩ :=
        subsurf_closedDisc hS hΔ hD (hD_bd.trans sdiff_subset) hD_sub_Δ
      refine ⟨Δ', hΔ'_disc, hΔ'_sub_D, ?_, ?_⟩
      · apply Subset.antisymm
        · intro x ⟨hxΔ', hxΔ, _⟩
          exact hΔ'_inter_Δ ▸ ⟨hxΔ', hxΔ⟩
        · intro x hx_bd'
          have hx_in : x ∈ Δ' ∩ Δ := hΔ'_inter_Δ.symm ▸ hx_bd'
          have hx_bdΔ : x ∈ subBd Δ := hΔ'_bd_Δ hx_bd'
          exact ⟨hx_in.1, hx_in.2, fun hx_int₂ => (hΔ₂_sub hx_int₂.1).2 hx_bdΔ⟩
      · rw [hbd_Cyl]
        exact hΔ'_bd_Δ.trans subset_union_left
  · intro Δ' hΔ' hΔ'_inter hΔ'_bd
    rw [hbd_Cyl] at hΔ'_bd
    have hO_Δ' : IsOArc (subBd Δ') :=
      IsClosedDisc.subBd_eq_discBd hS hΔ' ▸ hΔ'.isOArc_discBd
    have hconn_bd' : IsPreconnected (subBd Δ') := IsOArc.isPreconnected hO_Δ'
    have hcl_bdΔ : IsClosed (subBd Δ) := isClosed_closure.inter isClosed_closure
    have hcl_bdΔ₂ : IsClosed (subBd Δ₂) := isClosed_closure.inter isClosed_closure
    rcases subset_or_subset_of_closed hconn_bd' hcl_bdΔ hcl_bdΔ₂ hΔ'_bd
        (fun x _ hx1 hx2 => disjoint_left.mp hdisj_bd hx1 hx2) with hsub_Δ | hsub_Δ₂
    · have hbd_eq : subBd Δ' = subBd Δ :=
        eq_of_oArc_subset hO_Δ' (hbd_Δ_eq ▸ hΔ.isOArc_discBd) hsub_Δ
      have hdiscBd_eq : discBd Δ' = discBd Δ := by
        rw [← IsClosedDisc.subBd_eq_discBd hS hΔ', ← hbd_Δ_eq, hbd_eq]
      have hne_Δ' : Δ' ≠ Δ := by
        intro hEq
        subst hEq
        obtain ⟨p₀, hp₀⟩ := IsOArc.nonempty (hbd_Δ₂_eq ▸ hΔ₂.isOArc_discBd)
        have hp₀_Δ₂ : p₀ ∈ Δ₂ := Surface.discBd_subset Δ₂ (hbd_Δ₂_eq ▸ hp₀)
        have hp₀_Cyl : p₀ ∈ Cyl :=
          ⟨(hΔ₂_sub hp₀_Δ₂).1, fun h => h.2 (hbd_Δ₂_eq ▸ hp₀)⟩
        have hp₀_bdΔ : p₀ ∈ subBd Δ' := hΔ'_inter ▸ ⟨(hΔ₂_sub hp₀_Δ₂).1, hp₀_Cyl⟩
        exact disjoint_left.mp hdisj_bd (hbd_eq ▸ hp₀_bdΔ) hp₀
      have hcov : Δ' ∪ Δ = univ := cover_of_discBd_eq hS hΔ' hΔ hdiscBd_eq hne_Δ'
      have hcompl_sub : univ \ Δ ⊆ Δ' :=
        fun x ⟨hxU, hxnot⟩ => (hcov.symm ▸ hxU).resolve_right hxnot
      have hcl_sub : closure (univ \ Δ) ⊆ Δ' := hΔ'.isClosed.closure_subset_iff.mpr hcompl_sub
      refine ⟨C_out, hCout_cir, hCout_sub.trans (H.span_isSubdrawing _ _), ?_⟩
      intro x hx
      exact hcl_sub (interSet_U_subset isClosed_closure (hCout_sub.U_subset hx))
    · have hbd_eq : subBd Δ' = subBd Δ₂ :=
        eq_of_oArc_subset hO_Δ' (hbd_Δ₂_eq ▸ hΔ₂.isOArc_discBd) hsub_Δ₂
      have hdiscBd_eq : discBd Δ' = discBd Δ₂ := by
        rw [← IsClosedDisc.subBd_eq_discBd hS hΔ', ← hbd_Δ₂_eq, hbd_eq]
      by_cases hEq : Δ' = Δ₂
      · exact ⟨C, hC_cir, hC_sub, hEq ▸ hCU_sub⟩
      · exfalso
        have hcov : Δ' ∪ Δ₂ = univ := cover_of_discBd_eq hS hΔ' hΔ₂ hdiscBd_eq hEq
        obtain ⟨p₁, hp₁⟩ := IsOArc.nonempty (hbd_Δ_eq ▸ hΔ.isOArc_discBd)
        have hp₁_Δ : p₁ ∈ Δ := Surface.discBd_subset Δ (hbd_Δ_eq ▸ hp₁)
        have hp₁_not_Δ₂ : p₁ ∉ Δ₂ := fun h => (hΔ₂_sub h).2 hp₁
        have hp₁_Δ' : p₁ ∈ Δ' := (hcov.symm ▸ mem_univ p₁).resolve_right hp₁_not_Δ₂
        have hp₁_Cyl : p₁ ∈ Cyl := ⟨hp₁_Δ, fun h => hp₁_not_Δ₂ h.1⟩
        have hp₁_bdΔ₂ : p₁ ∈ subBd Δ₂ := hbd_eq ▸ hΔ'_inter ▸ ⟨hp₁_Δ', hp₁_Cyl⟩
        exact disjoint_left.mp hdisj_bd hp₁ hp₁_bdΔ₂

/-! ## 2. Circuits `C₁ = H'.interSet (subBd Λ)` and `C₂` of `H'` -/

/-- For a closed subset `K`, `(H.interSet K).V = H.V ∩ K` and `(H.interSet K).E = {e ∈ H.E | e ⊆
K}`. -/
theorem interSet_V_and_E_of_isClosed [T2Space S] (H : Drawing S) {K : Set S} (hK : IsClosed K) :
    (H.interSet K).V = H.V ∩ K ∧ (H.interSet K).E = {e ∈ H.E | e ⊆ K} := by
  refine ⟨?_, ?_⟩
  · apply Subset.antisymm
    · rintro x (⟨hx, _⟩ | hx)
      · exact hx
      · obtain ⟨e, he, hxe, hxV⟩ := mem_iUnion₂.mp hx
        exact ⟨hxV, hK.closure_subset_iff.mpr he.1.2 hxe⟩
    · exact fun x hx => Or.inl ⟨hx, hx.1⟩
  · change (H.span _ _).E = _
    rw [H.span_E]
    ext e
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩

/-- In the cylinder `Cyl = Δ \ discInt Δ₂`, `C₁ = H'.interSet (subBd Λ)` and `C₂` are circuit
subdrawings of `H' = H.interSet Cyl` with `discBd (closure Λ) = C₁.U`,
`discBd (closure Λ_C₂) = C₂.U`, and `C₁.V = (clearedSubdrawing H Λ).V ∩ subBd Λ`. -/
theorem circuits_cylinder_9_6 [T2Space S] [ConnectedSpace S] (hS : IsClosedSurface S)
    {H C₂ : Drawing S} {d : Set S → Set S → ℕ} {k : ℕ} {z Λ Λ_C₂ Δ Δ₂ : Set S}
    (hZone : IsLambdaZoneAround H d k z Λ)
    (hΔ : IsClosedDisc Δ) (hΔ₂ : IsClosedDisc Δ₂)
    (hclΛ_sub_Δ : closure Λ ⊆ Δ)
    (hC₂_sub : C₂.IsSubdrawing H) (hC₂_cir : C₂.IsCircuit)
    (hcl_C₂_sub : closure Λ_C₂ ⊆ Λ)
    (hcl_C₂_disc : IsClosedDisc (closure Λ_C₂))
    (hbd_cl_C₂ : subBd (closure Λ_C₂) = C₂.U)
    (hΔ₂_sub_cl_C₂ : Δ₂ ⊆ closure Λ_C₂) :
    let Cyl := Δ \ discInt Δ₂
    let H' := H.interSet Cyl
    let C₁ := H'.interSet (subBd Λ)
    C₁.IsCircuit ∧ C₁.IsSubdrawing H' ∧
    C₂.IsCircuit ∧ C₂.IsSubdrawing H' ∧
    discBd (closure Λ) = C₁.U ∧
    discBd (closure Λ_C₂) = C₂.U ∧
    closure Λ \ C₁.U = Λ ∧
    closure Λ_C₂ ⊆ closure Λ \ C₁.U ∧
    C₁.V = H.V ∩ subBd Λ ∧
    C₁.V = (clearedSubdrawing H Λ).V ∩ subBd Λ := by
  intro Cyl H' C₁
  have hman : ∀ x : S, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  have hcl_Cyl : IsClosed Cyl := hΔ.isClosed.sdiff (hΔ₂.isOpen_discInt hman)
  have hcl_bdΛ : IsClosed (subBd Λ) := isClosed_closure.inter isClosed_closure
  obtain ⟨hdisL, hclL⟩ := isOpen_disjoint_subBd_and_closure_eq hZone.isOpenDisc.1
  have hbdΛ_sub_Cyl : subBd Λ ⊆ Cyl := by
    intro x hx
    refine ⟨hclΛ_sub_Δ hx.1, fun hx_int₂ => ?_⟩
    have hx_Λ : x ∈ Λ := hcl_C₂_sub (hΔ₂_sub_cl_C₂ hx_int₂.1)
    exact disjoint_left.mp hdisL hx_Λ hx
  have hC₁_eq : C₁ = H.interSet (subBd Λ) :=
    interSet_interSet_of_subset H hbdΛ_sub_Cyl
  obtain ⟨C₀, hC₀_cir, hC₀_sub, hC₀_U⟩ :=
    exists_circuit_of_oArc hZone.isOArc_bd hZone.bd_subset_U
  obtain ⟨hV_Hbd, hE_Hbd⟩ := interSet_V_and_E_of_isClosed H hcl_bdΛ
  have hInter_eq_C₀ : H.interSet (subBd Λ) = C₀ := by
    refine Drawing.ext_VE ?_ ?_
    · rw [hV_Hbd]
      ext x
      simp only [mem_inter_iff]
      refine ⟨fun ⟨hxV, hxbd⟩ => ?_, fun hxC => ⟨hC₀_sub.1 hxC, hC₀_U ▸ C₀.V_subset_U hxC⟩⟩
      by_contra hxnot
      obtain ⟨e, heC, hxe⟩ := C₀.exists_edge_of_mem (hC₀_U.symm ▸ hxbd) hxnot
      exact ((hC₀_sub.2 heC).2.1 hxe).2 hxV
    · rw [hE_Hbd]
      ext e
      simp only [mem_ofPred_eq]
      refine ⟨fun ⟨heH, hebd⟩ => ?_,
        fun heC => ⟨hC₀_sub.2 heC, hC₀_U ▸ subset_closure.trans (C₀.closure_subset_U heC)⟩⟩
      obtain ⟨x, hxe⟩ := heH.1
      have hxnotV : x ∉ C₀.V := fun hxC => (heH.2.1 hxe).2 (hC₀_sub.1 hxC)
      obtain ⟨f, hfC, hxf⟩ := C₀.exists_edge_of_mem (hC₀_U.symm ▸ hebd hxe) hxnotV
      have hef : e = f := arcComponent_eq heH (hC₀_sub.2 hfC) hxe hxf
      exact hef ▸ hfC
  have hC₁_cir : C₁.IsCircuit := hC₁_eq ▸ hInter_eq_C₀ ▸ hC₀_cir
  have hC₁_sub : C₁.IsSubdrawing H' := H'.span_isSubdrawing _ _
  have hC₁_U : C₁.U = subBd Λ := by
    rw [hC₁_eq, hInter_eq_C₀, hC₀_U]
  have hdiscBd_clΛ : discBd (closure Λ) = C₁.U := by
    rw [← IsClosedDisc.subBd_eq_discBd hS hZone.isClosedDisc_closure,
      subBd_closure_eq_subBd_of_isOpenDisc hS hZone.isOpenDisc hZone.isOArc_bd
        hZone.isClosedDisc_closure, hC₁_U]
  have hdiscBd_clC₂ : discBd (closure Λ_C₂) = C₂.U := by
    rw [← IsClosedDisc.subBd_eq_discBd hS hcl_C₂_disc, hbd_cl_C₂]
  have hdiff_clΛ : closure Λ \ C₁.U = Λ := by
    rw [hC₁_U]
    ext y
    exact ⟨fun ⟨hycl, hynot⟩ => (hclL ▸ hycl).resolve_right hynot,
      fun hy => ⟨subset_closure hy, disjoint_left.mp hdisL hy⟩⟩
  -- Show `C₂.U ⊆ Cyl`, hence `C₂.IsSubdrawing H'`
  have hC₂U_sub_Cyl : C₂.U ⊆ Cyl := by
    intro x hx
    have hx_clC₂ : x ∈ closure Λ_C₂ := by
      rw [← hbd_cl_C₂] at hx
      simpa only [closure_closure] using hx.1
    refine ⟨hclΛ_sub_Δ (subset_closure (hcl_C₂_sub hx_clC₂)), fun hx_int₂ => ?_⟩
    have hx_in_int_clC₂ : x ∈ discInt (closure Λ_C₂) :=
      discInt_mono hman hΔ₂ hΔ₂_sub_cl_C₂ hx_int₂
    exact hx_in_int_clC₂.2 (hdiscBd_clC₂ ▸ hx)
  obtain ⟨hV_H', hE_H'⟩ := interSet_V_and_E_of_isClosed H hcl_Cyl
  have hC₂_sub_H' : C₂.IsSubdrawing H' := by
    refine ⟨fun v hv => ?_, fun e he => ?_⟩
    · rw [hV_H']
      exact ⟨hC₂_sub.1 hv, hC₂U_sub_Cyl (C₂.V_subset_U hv)⟩
    · rw [hE_H']
      exact ⟨hC₂_sub.2 he,
        subset_closure.trans ((C₂.closure_subset_U he).trans hC₂U_sub_Cyl)⟩
  have hC₁_V : C₁.V = H.V ∩ subBd Λ := by
    rw [hC₁_eq, hV_Hbd]
  obtain ⟨hV_cl, _⟩ := clearedSubdrawing_V_and_E hZone
  have hC₁_V_cl : C₁.V = (clearedSubdrawing H Λ).V ∩ subBd Λ := by
    rw [hC₁_V, hV_cl]
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨hxV, hxbd⟩ => ⟨⟨hxV, disjoint_left.mp hdisL.symm hxbd⟩, hxbd⟩,
      fun ⟨⟨hxV, _⟩, hxbd⟩ => ⟨hxV, hxbd⟩⟩
  exact ⟨hC₁_cir, hC₁_sub, hC₂_cir, hC₂_sub_H', hdiscBd_clΛ, hdiscBd_clC₂,
    hdiff_clΛ, hdiff_clΛ.symm ▸ hcl_C₂_sub, hC₁_V, hC₁_V_cl⟩

/-! ## 3. Regional Distance `π + 4 ≤ regionalDistance H' C₂.U C₁.U` -/

/-- Any region `r' ∈ H'.R` that meets `Λ` and is not contained in `E₂ = closure Λ_C₂` lies in
`Λ \ E₂` and belongs to `H.R`. -/
private theorem mem_R_and_subset_of_region_in_annulus [T2Space S]
    {H C₁ C₂ : Drawing S} {Cyl Λ E₂ r' : Set S}
    (hCyl_cl : IsClosed Cyl)
    (hEdges_Cyl : ∀ e ∈ H.E, (e ∩ Cyl).Nonempty → e ⊆ Cyl)
    (hΛ_open : IsOpenDisc Λ) (hE₂_disc : IsClosedDisc E₂)
    (hΛ_sub_Δ : Λ ⊆ Cyl ∪ E₂)
    (hC₁_sub : C₁.IsSubdrawing (H.interSet Cyl)) (hC₁_U : C₁.U = subBd Λ)
    (hC₂_sub : C₂.IsSubdrawing (H.interSet Cyl)) (hC₂_U : C₂.U = subBd E₂)
    (hr' : r' ∈ (H.interSet Cyl).R)
    (hmeet_Λ : (r' ∩ Λ).Nonempty)
    (hnot_E₂ : ¬ (r' ⊆ E₂)) :
    r' ⊆ Λ \ E₂ ∧ r' ∈ H.R := by
  let H' := H.interSet Cyl
  obtain ⟨_, hU_H'⟩ := interSet_V_and_U_of_edges hCyl_cl hEdges_Cyl
  have hr'_conn : IsPreconnected r' := region_isPreconnected hr'
  have hr'_disj_U' : Disjoint r' H'.U :=
    disjoint_left.mpr fun x hxr => region_subset hr' hxr
  have hfr_Λ : frontier Λ = C₁.U := by rw [← subBd_eq_frontier, hC₁_U]
  have hfr_E₂ : frontier E₂ = C₂.U := by rw [← subBd_eq_frontier, hC₂_U]
  have hr'_disj_frΛ : Disjoint r' (frontier Λ) := by
    rw [hfr_Λ]
    exact hr'_disj_U'.mono_right hC₁_sub.U_subset
  have hr'_disj_frE₂ : Disjoint r' (frontier E₂) := by
    rw [hfr_E₂]
    exact hr'_disj_U'.mono_right hC₂_sub.U_subset
  obtain ⟨x₀, hx₀r', hx₀Λ⟩ := hmeet_Λ
  have hr'_sub_clΛ : r' ⊆ closure Λ :=
    subset_of_disjoint_frontier hr'_conn isClosed_closure
      (hr'_disj_frΛ.mono_right frontier_closure_subset) hx₀r' (subset_closure hx₀Λ)
  obtain ⟨hdisL, hclL⟩ := isOpen_disjoint_subBd_and_closure_eq hΛ_open.1
  have hr'_sub_Λ : r' ⊆ Λ := by
    intro x hxr
    have hx_cl : x ∈ closure Λ := hr'_sub_clΛ hxr
    rw [hclL] at hx_cl
    exact hx_cl.resolve_right fun hx_bd =>
      disjoint_left.mp hr'_disj_frΛ hxr (hfr_Λ ▸ hC₁_U.symm ▸ hx_bd)
  have hr'_disj_E₂ : Disjoint r' E₂ :=
    (subset_or_disjoint_of_frontier hE₂_disc.isClosed hr'_conn hr'_disj_frE₂).resolve_left hnot_E₂
  have hr'_sub_ann : r' ⊆ Λ \ E₂ :=
    fun x hxr => ⟨hr'_sub_Λ hxr, disjoint_left.mp hr'_disj_E₂ hxr⟩
  -- Show `r' ∈ H.R` using the open set `O₁ = (Λ \ E₂) \ H.U`.
  let U_ann := Λ \ E₂
  have hU_ann_open : IsOpen U_ann := hΛ_open.1.sdiff hE₂_disc.isClosed
  have hU_ann_sub_Cyl : U_ann ⊆ Cyl := by
    intro x ⟨hxΛ, hxnotE₂⟩
    exact (hΛ_sub_Δ hxΛ).resolve_right hxnotE₂
  have hfr_ann_sub : frontier U_ann ⊆ C₁.U ∪ C₂.U := by
    intro x hx
    have hx_diff := frontier_sdiff_subset Λ E₂ hx
    rwa [hfr_Λ, hfr_E₂] at hx_diff
  have hfr_ann_H' : frontier U_ann ⊆ H'.U :=
    hfr_ann_sub.trans (union_subset hC₁_sub.U_subset hC₂_sub.U_subset)
  have hfr_ann_H : frontier U_ann ⊆ H.U :=
    hfr_ann_H'.trans (hU_H' ▸ inter_subset_left)
  obtain ⟨p, hp_not_U', rfl⟩ := (mem_R_iff H').mp hr'
  have hp_ann : p ∈ U_ann :=
    hr'_sub_ann (mem_connectedComponentIn ⟨mem_univ p, hp_not_U'⟩)
  have hp_not_U : p ∉ H.U := fun hpU =>
    hp_not_U' (hU_H'.symm ▸ ⟨hpU, hU_ann_sub_Cyl hp_ann⟩)
  refine ⟨hr'_sub_ann, (mem_R_iff H).mpr ⟨p, hp_not_U, ?_⟩⟩
  apply Subset.antisymm
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨mem_univ p, hp_not_U'⟩) ?_
    intro x hxr
    have hx_ann : x ∈ U_ann := hr'_sub_ann hxr
    have hx_not_U' : x ∉ H'.U := (connectedComponentIn_subset _ _ hxr).2
    exact ⟨mem_univ x, fun hxU => hx_not_U' (hU_H'.symm ▸ ⟨hxU, hU_ann_sub_Cyl hx_ann⟩)⟩
  · have hcompH_disj : Disjoint (connectedComponentIn (univ \ H.U) p) (frontier U_ann) :=
      disjoint_left.mpr fun x hx hfr =>
        (connectedComponentIn_subset _ _ hx).2 (hfr_ann_H hfr)
    have hcompH_sub_cl : connectedComponentIn (univ \ H.U) p ⊆ closure U_ann :=
      subset_of_disjoint_frontier isPreconnected_connectedComponentIn isClosed_closure
        (hcompH_disj.mono_right frontier_closure_subset)
        (mem_connectedComponentIn ⟨mem_univ p, hp_not_U⟩) (subset_closure hp_ann)
    have hcompH_sub_ann : connectedComponentIn (univ \ H.U) p ⊆ U_ann := by
      intro x hx
      have hx_cl : x ∈ closure U_ann := hcompH_sub_cl hx
      rw [closure_eq_interior_union_frontier, hU_ann_open.interior_eq] at hx_cl
      exact hx_cl.resolve_right (disjoint_left.mp hcompH_disj hx)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨mem_univ p, hp_not_U⟩) ?_
    intro x hx
    have hx_not_U : x ∉ H.U := (connectedComponentIn_subset _ _ hx).2
    exact ⟨mem_univ x, fun hxU' => hx_not_U (hU_H' ▸ hxU').1⟩

/-- Every region chain in `H' = H.interSet Cyl` from `E₂` to `univ \ Λ` has length at least
`regionalDistance H E₂ C₁.U`. -/
private theorem regionalDistance_le_of_chain_in_cylinder [T2Space S]
    {H C₁ C₂ : Drawing S} {Cyl Λ E₂ : Set S}
    (hCyl_cl : IsClosed Cyl)
    (hEdges_Cyl : ∀ e ∈ H.E, (e ∩ Cyl).Nonempty → e ⊆ Cyl)
    (hΛ_open : IsOpenDisc Λ) (hE₂_disc : IsClosedDisc E₂)
    (hE₂_sub_Λ : E₂ ⊆ Λ)
    (hΛ_sub_Cyl : Λ ⊆ Cyl ∪ E₂)
    (hC₁_sub : C₁.IsSubdrawing (H.interSet Cyl)) (hC₁_U : C₁.U = subBd Λ)
    (hC₂_sub : C₂.IsSubdrawing (H.interSet Cyl)) (hC₂_U : C₂.U = subBd E₂) :
    ∀ (k : ℕ) (v_seq : Fin (k + 1) → S) (r_seq : Fin k → Set S),
      IsRegionChain (H.interSet Cyl) E₂ (univ \ Λ) v_seq r_seq →
      regionalDistance H E₂ C₁.U ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v_seq r_seq ⟨hv0, hvlast, hsteps⟩
    rcases k with _ | m
    · exfalso
      have h0 : Fin.last 0 = (0 : Fin 1) := rfl
      rw [h0] at hvlast
      exact hvlast.2 (hE₂_sub_Λ hv0)
    · by_cases hv1 : v_seq 1 ∈ E₂
      · let v' : Fin (m + 1) → S := fun i => v_seq i.succ
        let r' : Fin m → Set S := fun i => r_seq i.succ
        have hc' : IsRegionChain (H.interSet Cyl) E₂ (univ \ Λ) v' r' :=
          ⟨hv1, hvlast, fun i => hsteps i.succ⟩
        exact (ih m (Nat.lt_succ_self m) v' r' hc').trans (Nat.le_succ m)
      · by_cases hvm : v_seq (Fin.castSucc (Fin.last m)) ∈ univ \ Λ
        · let v' : Fin (m + 1) → S := fun i => v_seq i.castSucc
          let r' : Fin m → Set S := fun i => r_seq i.castSucc
          have hc' : IsRegionChain (H.interSet Cyl) E₂ (univ \ Λ) v' r' :=
            ⟨hv0, hvm, fun i => hsteps i.castSucc⟩
          exact (ih m (Nat.lt_succ_self m) v' r' hc').trans (Nat.le_succ m)
        · by_cases hex_E₂ : ∃ i : Fin (m + 1), v_seq i.succ ∈ E₂
          · obtain ⟨i, hi_E₂⟩ := hex_E₂
            have hi_pos : 0 < i.val := by
              by_contra h0
              have hi0 : i.succ = 1 := Fin.ext (by simp [Nat.eq_zero_of_not_pos h0])
              exact hv1 (hi0 ▸ hi_E₂)
            let k' := m - i.val
            have hk'_lt : k' < m + 1 := by omega
            let v' : Fin (k' + 1) → S := fun j => v_seq ⟨i.val + 1 + j.val, by omega⟩
            let r' : Fin k' → Set S := fun j => r_seq ⟨i.val + 1 + j.val, by omega⟩
            have hc' : IsRegionChain (H.interSet Cyl) E₂ (univ \ Λ) v' r' := by
              refine ⟨?_, ?_, fun j => ?_⟩
              · change v_seq ⟨i.val + 1 + 0, _⟩ ∈ E₂
                have h_idx : (⟨i.val + 1 + 0, by omega⟩ : Fin (m + 2)) = i.succ :=
                  Fin.ext (by simp)
                rwa [h_idx]
              · change v_seq ⟨i.val + 1 + k', _⟩ ∈ univ \ Λ
                have h_idx : (⟨i.val + 1 + k', by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
                  Fin.ext (by simp [k']; omega)
                rwa [h_idx]
              · have h_step := hsteps ⟨i.val + 1 + j.val, by omega⟩
                exact h_step
            exact (ih k' hk'_lt v' r' hc').trans (by omega)
          · by_cases hex_out : ∃ i : Fin (m + 1), v_seq i.castSucc ∈ univ \ Λ
            · obtain ⟨i, hi_out⟩ := hex_out
              have hi_pos : 0 < i.val := by
                by_contra h0
                have hi0 : i.castSucc = 0 := Fin.ext (by simp [Nat.eq_zero_of_not_pos h0])
                exact (hi0 ▸ hi_out).2 (hE₂_sub_Λ hv0)
              have hi_lt : i.val < m + 1 := i.isLt
              let v' : Fin (i.val + 1) → S := fun j => v_seq ⟨j.val, by omega⟩
              let r' : Fin i.val → Set S := fun j => r_seq ⟨j.val, by omega⟩
              have hc' : IsRegionChain (H.interSet Cyl) E₂ (univ \ Λ) v' r' := by
                refine ⟨hv0, ?_, fun j => hsteps ⟨j.val, by omega⟩⟩
                change v_seq ⟨i.val, _⟩ ∈ univ \ Λ
                exact hi_out
              exact (ih i.val hi_lt v' r' hc').trans (by omega)
            · push Not at hex_E₂ hex_out
              have hr_in_H : ∀ i : Fin (m + 1), r_seq i ⊆ Λ \ E₂ ∧ r_seq i ∈ H.R := by
                intro i
                have hvi_Λ : v_seq i.castSucc ∈ Λ := by
                  by_contra hnot
                  exact hex_out i ⟨mem_univ _, hnot⟩
                have hvi_cl : v_seq i.castSucc ∈ closure (r_seq i) := (hsteps i).2.1
                have hmeet_Λ : (r_seq i ∩ Λ).Nonempty := by
                  obtain ⟨y, hyΛ, hyr⟩ :=
                    mem_closure_iff.mp hvi_cl Λ hΛ_open.1 hvi_Λ
                  exact ⟨y, hyr, hyΛ⟩
                have hnot_E₂ : ¬ (r_seq i ⊆ E₂) := fun hsub =>
                  hex_E₂ i (hE₂_disc.isClosed.closure_subset_iff.mpr hsub (hsteps i).2.2)
                exact mem_R_and_subset_of_region_in_annulus hCyl_cl hEdges_Cyl
                  hΛ_open hE₂_disc hΛ_sub_Cyl hC₁_sub hC₁_U hC₂_sub hC₂_U
                  (hsteps i).1 hmeet_Λ hnot_E₂
              have hvlast_C₁ : v_seq (Fin.last (m + 1)) ∈ C₁.U := by
                have hlast_cl : v_seq (Fin.last (m + 1)) ∈ closure (r_seq (Fin.last m)) :=
                  (hsteps (Fin.last m)).2.2
                have hr_sub_Λ : r_seq (Fin.last m) ⊆ Λ :=
                  (hr_in_H (Fin.last m)).1.trans sdiff_subset
                have hlast_clΛ : v_seq (Fin.last (m + 1)) ∈ closure Λ :=
                  closure_mono hr_sub_Λ hlast_cl
                obtain ⟨_, hclL⟩ := isOpen_disjoint_subBd_and_closure_eq hΛ_open.1
                rw [hclL] at hlast_clΛ
                rw [hC₁_U]
                exact hlast_clΛ.resolve_left hvlast.2
              have hc_H : IsRegionChain H E₂ C₁.U v_seq r_seq :=
                ⟨hv0, hvlast_C₁, fun i => ⟨(hr_in_H i).2, (hsteps i).2.1, (hsteps i).2.2⟩⟩
              exact regionalDistance_le hc_H

/-- In `H' = H.interSet (Δ \ discInt Δ₂)`, the regional distance `regionalDistance H' C₂.U C₁.U`
is at least `π + 4`. -/
theorem regionalDistance_cylinder_9_6 [T2Space S] [ConnectedSpace S] {α : Type u} {β : Type v}
    (hS : IsClosedSurface S)
    {G' : Graph α β} {H C₁ C₂ : Drawing S} {η' : SpanEmbedding H G'}
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    {Λ Λ_C₂ Δ Δ₂ : Set S} {π beta : ℕ}
    (hSeg : IsThreeSegregation G' S_seg)
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    (hComp : IsCompatibleWith G' H η' S_seg α_disc α_pt)
    (hΔ : IsClosedDisc Δ) (hΔ₂ : IsClosedDisc Δ₂)
    (hNorm_Δ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ))
    (hNorm_Δ₂ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ₂))
    (hΛ_open : IsOpenDisc Λ) (hclΛ_sub_Δ : closure Λ ⊆ Δ)
    (hcl_C₂_sub : closure Λ_C₂ ⊆ Λ) (hcl_C₂_disc : IsClosedDisc (closure Λ_C₂))
    (hbd_cl_C₂ : subBd (closure Λ_C₂) = C₂.U)
    (hΔ₂_sub_cl_C₂ : Δ₂ ⊆ closure Λ_C₂)
    (hC₁_cir : C₁.IsCircuit) (hC₁_sub : C₁.IsSubdrawing (H.interSet (Δ \ discInt Δ₂)))
    (hC₁_U : C₁.U = subBd Λ)
    (hC₂_cir : C₂.IsCircuit) (hC₂_sub : C₂.IsSubdrawing (H.interSet (Δ \ discInt Δ₂)))
    (hbeta : 2 * π + 8 ≤ beta)
    (hdist : beta / 2 ≤ regionalDistance H (closure Λ_C₂) (subBd Λ)) :
    π + 4 ≤ regionalDistance (H.interSet (Δ \ discInt Δ₂)) C₂.U C₁.U := by
  let Cyl := Δ \ discInt Δ₂
  let H' := H.interSet Cyl
  let E₂ := closure Λ_C₂
  have hΔ₂_sub : Δ₂ ⊆ Δ \ subBd Δ := by
    have hΛ_sub_int : Λ ⊆ Δ \ subBd Δ := by
      intro x hxΛ
      refine ⟨hclΛ_sub_Δ (subset_closure hxΛ), fun hx_bd => ?_⟩
      obtain ⟨y, hyΛ, hyn⟩ := mem_closure_iff.mp hx_bd.2 Λ hΛ_open.1 hxΛ
      exact hyn.2 (hclΛ_sub_Δ (subset_closure hyΛ))
    exact hΔ₂_sub_cl_C₂.trans (hcl_C₂_sub.trans hΛ_sub_int)
  obtain ⟨hcl_Cyl, hbd_Cyl, _⟩ := cylinder_closed_and_subBd hS hΔ hΔ₂ hΔ₂_sub
  have hbd_Cyl_HV : subBd Cyl ∩ H.U ⊆ H.V := by
    rw [hbd_Cyl, union_inter_distrib_right]
    exact union_subset
      (subBd_inter_U_subset_V_of_normal hSeg hArr hComp hNorm_Δ)
      (subBd_inter_U_subset_V_of_normal hSeg hArr hComp hNorm_Δ₂)
  have hEdges_Cyl : ∀ e ∈ H.E, (e ∩ Cyl).Nonempty → e ⊆ Cyl :=
    fun e he hne => edge_subset_of_inter_nonempty hcl_Cyl hbd_Cyl_HV he hne
  have hΛ_sub_Cyl : Λ ⊆ Cyl ∪ E₂ := by
    intro x hx
    by_cases hxE₂ : x ∈ E₂
    · exact Or.inr hxE₂
    · refine Or.inl ⟨hclΛ_sub_Δ (subset_closure hx), fun hx_int₂ => ?_⟩
      exact hxE₂ (hΔ₂_sub_cl_C₂ hx_int₂.1)
  have hC₂_ne : C₂.U.Nonempty := IsOArc.nonempty (isOArc_of_isCircuit hC₂_cir)
  have hC₁_ne : C₁.U.Nonempty := IsOArc.nonempty (isOArc_of_isCircuit hC₁_cir)
  obtain ⟨v_seq, r_seq, hc⟩ := regionalDistance_spec hS H' hC₂_ne hC₁_ne
  have hv0_E₂ : v_seq 0 ∈ E₂ := by
    have hv0_bd : v_seq 0 ∈ subBd E₂ := hbd_cl_C₂.symm ▸ hc.1
    simpa only [E₂, closure_closure] using hv0_bd.1
  obtain ⟨hdisL, _⟩ := isOpen_disjoint_subBd_and_closure_eq hΛ_open.1
  have hvlast_out : v_seq (Fin.last (regionalDistance H' C₂.U C₁.U)) ∈ univ \ Λ := by
    have hv_bd : v_seq (Fin.last _) ∈ subBd Λ := hC₁_U ▸ hc.2.1
    exact ⟨mem_univ _, disjoint_right.mp hdisL hv_bd⟩
  have hc' : IsRegionChain H' E₂ (univ \ Λ) v_seq r_seq := ⟨hv0_E₂, hvlast_out, hc.2.2⟩
  have hle := regionalDistance_le_of_chain_in_cylinder hcl_Cyl hEdges_Cyl hΛ_open hcl_C₂_disc
    hcl_C₂_sub hΛ_sub_Cyl hC₁_sub hC₁_U hC₂_sub hbd_cl_C₂.symm
    (regionalDistance H' C₂.U C₁.U) v_seq r_seq hc'
  rw [← hC₁_U] at hdist
  change π + 4 ≤ regionalDistance H' C₂.U C₁.U
  omega

/-! ## 4. Truncating the Battlefield Paths to Cylinder Paths from `X_bf` to `C₂.V` -/

/-- Along a simple walk `W` in `H.toGraph` starting at `a ∈ closure Λ` and ending at `v`, if no
vertex `x ≠ v` of `W` is in `subBd Λ` and every edge of `W` is disjoint from `subBd Λ`, then every
vertex of `W` lies in `closure Λ` and every edge of `W` lies in `Λ`. -/
@[nolint unusedArguments] private theorem walk_in_closure_and_edges_in_open [T2Space S]
    {H : Drawing S} {Λ : Set S}
    (hΛ_open : IsOpen Λ) {a v : S} (W : GraphWalk H.toGraph a v)
    (hW : W.IsSimple) (ha : a ∈ closure Λ)
    (hV_bd : ∀ x ∈ W.support, x ∈ subBd Λ → x = v)
    (hE_bd : ∀ e ∈ W.edges, Disjoint e (subBd Λ)) :
    (∀ x ∈ W.support, x ∈ closure Λ) ∧ (∀ e ∈ W.edges, e ⊆ Λ) := by
  obtain ⟨_, hclL⟩ := isOpen_disjoint_subBd_and_closure_eq hΛ_open
  induction W with
  | nil _ =>
    exact ⟨fun x hx => (List.mem_singleton.mp hx) ▸ ha, fun _ he =>
        False.elim (List.not_mem_nil he)⟩
  | @cons a c v e hl r ih =>
    have ha_not_r : a ∉ r.support := (List.nodup_cons.mp hW).1
    have ha_ne_v : a ≠ v := fun h => ha_not_r (h ▸ r.end_mem_support)
    have ha_not_bd : a ∉ subBd Λ := fun hbd => ha_ne_v (hV_bd a List.mem_cons_self hbd)
    have ha_Λ : a ∈ Λ := (hclL ▸ ha).resolve_right ha_not_bd
    have he_H : e ∈ H.E := hl.1
    have ha_cl_e : a ∈ closure e := by
      have : a ∈ closure e ∩ H.V := hl.2.2.2 ▸ Or.inl rfl
      exact this.1
    have hc_cl_e : c ∈ closure e := by
      have : c ∈ closure e ∩ H.V := hl.2.2.2 ▸ Or.inr rfl
      exact this.1
    obtain ⟨p, hpΛ, hpe⟩ := mem_closure_iff.mp ha_cl_e Λ hΛ_open ha_Λ
    have hdis_fr : Disjoint e (frontier Λ) := by
      rw [← subBd_eq_frontier]
      exact hE_bd e List.mem_cons_self
    have he_sub_cl : e ⊆ closure Λ :=
      subset_of_disjoint_frontier he_H.2.2.1.isConnected.isPreconnected isClosed_closure
        (hdis_fr.mono_right frontier_closure_subset) hpe (subset_closure hpΛ)
    have he_sub_Λ : e ⊆ Λ := fun y hye =>
      (hclL ▸ he_sub_cl hye).resolve_right
        (disjoint_left.mp (hE_bd e List.mem_cons_self) hye)
    have hc_cl_Λ : c ∈ closure Λ := closure_mono he_sub_Λ hc_cl_e
    obtain ⟨ihV, ihE⟩ := ih hW.of_cons hc_cl_Λ
      (fun x hx => hV_bd x (List.mem_cons_of_mem a hx))
      (fun f hf => hE_bd f (List.mem_cons_of_mem e hf))
    refine ⟨fun x hx => ?_, fun f hf => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxr
      · exact ha
      · exact ihV x hxr
    · rcases List.mem_cons.mp hf with rfl | hfr
      · exact he_sub_Λ
      · exact ihE f hfr

/-- Any simple walk `W` in `H.toGraph` from `a ∉ closure Λ_C₂` to `b ∈ closure Λ_C₂` has a simple
prefix `W'` from `a` to some `y ∈ C₂.V` such that no vertex of `W'` lies in `Λ_C₂` and every edge
of `W'` lies in `univ \ closure Λ_C₂`. -/
@[nolint unusedArguments] private theorem exists_prefix_to_C₂ [T2Space S] {H C₂ : Drawing S}
    {Λ_C₂ : Set S}
    (hC₂_sub : C₂.IsSubdrawing H) (hOpen_C₂ : IsOpen Λ_C₂)
    (hbd_cl_C₂ : subBd (closure Λ_C₂) = C₂.U) (hdiff_C₂ : closure Λ_C₂ \ C₂.U = Λ_C₂)
    {a b : S} (W : GraphWalk H.toGraph a b) (hW : W.IsSimple)
    (ha : a ∉ closure Λ_C₂) (hb : b ∈ closure Λ_C₂) :
    ∃ (y : S) (W' : GraphWalk H.toGraph a y),
      y ∈ C₂.V ∧ W'.IsSimple ∧
      (∀ x ∈ W'.support, x ∈ W.support ∧ x ∉ Λ_C₂) ∧
      (∀ e ∈ W'.edges, e ∈ W.edges ∧ e ⊆ univ \ closure Λ_C₂) := by
  induction W with
  | nil _ => exact absurd hb ha
  | @cons a c _ e hl r ih =>
    have he_H : e ∈ H.E := hl.1
    have hc_V : c ∈ H.V := hl.2.2.1
    have ha_cl_e : a ∈ closure e := by
      have : a ∈ closure e ∩ H.V := hl.2.2.2 ▸ Or.inl rfl
      exact this.1
    have hc_cl_e : c ∈ closure e := by
      have : c ∈ closure e ∩ H.V := hl.2.2.2 ▸ Or.inr rfl
      exact this.1
    have hdis_C₂ : Disjoint e C₂.U := by
      refine disjoint_left.mpr fun p hpe hpC₂ => ?_
      have hp_not_V : p ∉ C₂.V := fun hpV => (he_H.2.1 hpe).2 (hC₂_sub.1 hpV)
      obtain ⟨f, hfC₂, hpf⟩ := C₂.exists_edge_of_mem hpC₂ hp_not_V
      have hef : e = f := arcComponent_eq he_H (hC₂_sub.2 hfC₂) hpe hpf
      have ha_C₂ : a ∈ C₂.U := C₂.closure_subset_U (hef ▸ hfC₂) ha_cl_e
      have ha_cl : a ∈ closure Λ_C₂ := by
        rw [← hbd_cl_C₂] at ha_C₂
        simpa only [closure_closure] using ha_C₂.1
      exact ha ha_cl
    obtain ⟨z, hzc, hze⟩ :=
      mem_closure_iff.mp ha_cl_e (closure Λ_C₂)ᶜ isClosed_closure.isOpen_compl ha
    have he_cov : e ⊆ Λ_C₂ ∪ (closure Λ_C₂)ᶜ := by
      intro p hpe
      by_cases hp_cl : p ∈ closure Λ_C₂
      · exact Or.inl (hdiff_C₂ ▸ ⟨hp_cl, disjoint_left.mp hdis_C₂ hpe⟩)
      · exact Or.inr hp_cl
    have hdis_open : Disjoint Λ_C₂ (closure Λ_C₂)ᶜ :=
      disjoint_left.mpr fun p hpΛ hpc => hpc (subset_closure hpΛ)
    have he_sub_compl : e ⊆ (closure Λ_C₂)ᶜ :=
      he_H.2.2.1.isConnected.isPreconnected.subset_right_of_subset_union
        hOpen_C₂ isClosed_closure.isOpen_compl hdis_open he_cov ⟨z, hze, hzc⟩
    have he_sub_sdiff : e ⊆ univ \ closure Λ_C₂ := fun p hpe => ⟨mem_univ p, he_sub_compl hpe⟩
    have hc_not_Λ : c ∉ Λ_C₂ := fun hcΛ => by
      obtain ⟨w, hwΛ, hwe⟩ := mem_closure_iff.mp hc_cl_e Λ_C₂ hOpen_C₂ hcΛ
      exact he_sub_compl hwe (subset_closure hwΛ)
    by_cases hc : c ∈ closure Λ_C₂
    · have hc_C₂U : c ∈ C₂.U := by
        by_contra hnot
        exact hc_not_Λ (hdiff_C₂ ▸ ⟨hc, hnot⟩)
      have hc_C₂V : c ∈ C₂.V := by
        by_contra hnot
        obtain ⟨f, hfC₂, hcf⟩ := C₂.exists_edge_of_mem hc_C₂U hnot
        exact ((hC₂_sub.2 hfC₂).2.1 hcf).2 hc_V
      let W' : GraphWalk H.toGraph a c := GraphWalk.cons hl (GraphWalk.nil hc_V)
      have ha_ne_c : a ≠ c := fun hEq => ha (hEq ▸ hc)
      have hW'_simple : W'.IsSimple :=
        List.nodup_cons.mpr ⟨fun ha_in => ha_ne_c (List.mem_singleton.mp ha_in),
            List.nodup_singleton c⟩
      refine ⟨c, W', hc_C₂V, hW'_simple, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨List.mem_cons_self, fun haΛ => ha (subset_closure haΛ)⟩
        · rcases List.mem_singleton.mp hx' with rfl
          exact ⟨List.mem_cons_of_mem a r.start_mem_support, hc_not_Λ⟩
      · intro f hf
        rcases List.mem_singleton.mp hf with rfl
        exact ⟨List.mem_cons_self, he_sub_sdiff⟩
    · obtain ⟨y, W₀, hy, hW₀, hsupp₀, hedges₀⟩ := ih hW.of_cons hc hb
      let W' : GraphWalk H.toGraph a y := GraphWalk.cons hl W₀
      have ha_not_W₀ : a ∉ W₀.support :=
        fun ha₀ => (List.nodup_cons.mp hW).1 (hsupp₀ a ha₀).1
      have hW'_simple : W'.IsSimple := List.nodup_cons.mpr ⟨ha_not_W₀, hW₀⟩
      refine ⟨y, W', hy, hW'_simple, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx₀
        · exact ⟨List.mem_cons_self, fun haΛ => ha (subset_closure haΛ)⟩
        · exact ⟨List.mem_cons_of_mem a (hsupp₀ x hx₀).1, (hsupp₀ x hx₀).2⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf₀
        · exact ⟨List.mem_cons_self, he_sub_sdiff⟩
        · exact ⟨List.mem_cons_of_mem e (hedges₀ f hf₀).1, (hedges₀ f hf₀).2⟩

/-- From the `beta` disjoint battlefield paths `P_bf` in `H` between `C.V` and `X_bf`
(`2 * π + 8 ≤ beta`), construct `2 * π + 8` vertex-disjoint graph paths `P` in
`(H.interSet (Δ \ discInt Δ₂)).toGraph` from `X_bf` to `C₂.V` meeting `C₁.V` only at their start
vertices. -/
theorem exists_cylinder_paths_9_6 [T2Space S] (hS : IsClosedSurface S)
    {H C C₁ C₂ : Drawing S} {Λ Λ_C₂ Δ Δ₂ X_bf : Set S} {π beta : ℕ}
    (hΛ_open : IsOpenDisc Λ) (hclΛ_sub_Δ : closure Λ ⊆ Δ)
    (hΔ : IsClosedDisc Δ) (hΔ₂ : IsClosedDisc Δ₂)
    (hOpen_C₂ : IsOpenDisc Λ_C₂) (hcl_C₂_sub : closure Λ_C₂ ⊆ Λ)
    (hbd_cl_C₂ : subBd (closure Λ_C₂) = C₂.U)
    (hdiff_C₂ : closure Λ_C₂ \ C₂.U = Λ_C₂)
    (hΔ₂_sub_cl_C₂ : Δ₂ ⊆ closure Λ_C₂)
    (hC_sub_Δ₂ : C.U ⊆ Δ₂)
    (hC₁_V : C₁.V = H.V ∩ subBd Λ)
    (hC₂_sub : C₂.IsSubdrawing H)
    (hX_bf_sub : X_bf ⊆ H.V ∩ subBd Λ)
    (hbeta : 2 * π + 8 ≤ beta)
    (P_bf : Fin beta → Drawing S)
    (hP_bf : ∀ k, ∃ u ∈ C.V, ∃ v ∈ X_bf,
      (P_bf k).IsPathBetween u v ∧ (P_bf k).IsSubdrawing H ∧
      (P_bf k).U ∩ (H.U ∩ subBd Λ) = {v})
    (hDisj_bf : Pairwise (fun i j => Disjoint (P_bf i).V (P_bf j).V)) :
    let H' := H.interSet (Δ \ discInt Δ₂)
    X_bf ⊆ C₁.V ∧
    ∃ P : Fin (2 * π + 8) → Graph S (Set S),
      (∀ i, ∃ x ∈ X_bf, ∃ y ∈ C₂.V,
        IsGraphPathWithEnds H'.toGraph (P i) x y ∧ V(P i) ∩ C₁.V = {x}) ∧
      Pairwise (fun i j => Disjoint V(P i) V(P j)) := by
  intro H'
  have hman : ∀ x : S, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  have hcl_Cyl : IsClosed (Δ \ discInt Δ₂) := hΔ.isClosed.sdiff (hΔ₂.isOpen_discInt hman)
  obtain ⟨hV_H', hE_H'⟩ := interSet_V_and_E_of_isClosed H hcl_Cyl
  obtain ⟨hdisL, _⟩ := isOpen_disjoint_subBd_and_closure_eq hΛ_open.1
  have hdiscInt_sub_Λ_C₂ : discInt Δ₂ ⊆ Λ_C₂ := by
    intro x hx
    rw [← hdiff_C₂]
    refine ⟨hΔ₂_sub_cl_C₂ hx.1, fun hxC₂ => ?_⟩
    rw [← hbd_cl_C₂] at hxC₂
    obtain ⟨y, hyint, hynot⟩ :=
      mem_closure_iff.mp hxC₂.2 (discInt Δ₂) (hΔ₂.isOpen_discInt hman) hx
    exact hynot.2 (hΔ₂_sub_cl_C₂ hyint.1)
  have hstep : ∀ i : Fin (2 * π + 8),
      let k : Fin beta := ⟨i.val, by omega⟩
      ∃ x ∈ X_bf, ∃ y ∈ C₂.V, ∃ P_i : Graph S (Set S),
        IsGraphPathWithEnds H'.toGraph P_i x y ∧
        V(P_i) ∩ C₁.V = {x} ∧
        V(P_i) ⊆ (P_bf k).V := by
    intro i
    let k : Fin beta := ⟨i.val, by omega⟩
    obtain ⟨u, huC, v, hvX, ⟨W₀, hW₀_simple, hV_P, hE_P⟩, hP_sub, hP_bd⟩ := hP_bf k
    obtain ⟨W₁, hW₁_supp, hW₁_edges⟩ := hP_sub.exists_walk_up W₀
    have hW₁_simple : W₁.IsSimple := by
      unfold GraphWalk.IsSimple
      rw [hW₁_supp]
      exact hW₀_simple
    have hu_cl_Λ : u ∈ closure Λ :=
      subset_closure (hcl_C₂_sub (hΔ₂_sub_cl_C₂ (hC_sub_Δ₂ (C.V_subset_U huC))))
    have hV_bd : ∀ x ∈ W₁.support, x ∈ subBd Λ → x = v := by
      intro x hx hx_bd
      have hx_PV : x ∈ (P_bf k).V := by
        rw [hV_P, mem_ofPred_eq, ← hW₁_supp]
        exact hx
      have hx_inter : x ∈ (P_bf k).U ∩ (H.U ∩ subBd Λ) :=
        ⟨(P_bf k).V_subset_U hx_PV, H.V_subset_U (hP_sub.1 hx_PV), hx_bd⟩
      rw [hP_bd, mem_singleton_iff] at hx_inter
      exact hx_inter
    have hE_bd : ∀ e ∈ W₁.edges, Disjoint e (subBd Λ) := by
      intro e he
      have he_PE : e ∈ (P_bf k).E := by
        rw [hE_P, mem_ofPred_eq, ← hW₁_edges]
        exact he
      refine disjoint_left.mpr fun x hxe hx_bd => ?_
      have hx_inter : x ∈ (P_bf k).U ∩ (H.U ∩ subBd Λ) :=
        ⟨(P_bf k).closure_subset_U he_PE (subset_closure hxe),
          ((hP_sub.2 he_PE).2.1 hxe).1, hx_bd⟩
      rw [hP_bd, mem_singleton_iff] at hx_inter
      exact ((hP_sub.2 he_PE).2.1 hxe).2 (hx_inter ▸ (hX_bf_sub hvX).1)
    obtain ⟨hW₁_in_cl, hW₁_edges_Λ⟩ :=
      walk_in_closure_and_edges_in_open hΛ_open.1 W₁ hW₁_simple hu_cl_Λ hV_bd hE_bd
    let W₂ : GraphWalk H.toGraph v u := W₁.reverse
    have hW₂_simple : W₂.IsSimple := hW₁_simple.reverse
    have hv_not_clC₂ : v ∉ closure Λ_C₂ := fun hv_cl =>
      disjoint_left.mp hdisL (hcl_C₂_sub hv_cl) (hX_bf_sub hvX).2
    have hu_clC₂ : u ∈ closure Λ_C₂ := hΔ₂_sub_cl_C₂ (hC_sub_Δ₂ (C.V_subset_U huC))
    obtain ⟨y, W₃, hyC₂, hW₃_simple, hW₃_supp, hW₃_edges⟩ :=
      exists_prefix_to_C₂ hC₂_sub hOpen_C₂.1 hbd_cl_C₂ hdiff_C₂ W₂ hW₂_simple hv_not_clC₂ hu_clC₂
    have hW₃_V_H' : ∀ x ∈ W₃.support, x ∈ H'.V := by
      intro x hx
      obtain ⟨hx_W₂, hx_not_ΛC₂⟩ := hW₃_supp x hx
      have hx_W₁ : x ∈ W₁.support := by
        rw [GraphWalk.support_reverse, List.mem_reverse] at hx_W₂
        exact hx_W₂
      rw [hV_H']
      exact ⟨W₃.mem_vertexSet_of_mem_support hx,
        hclΛ_sub_Δ (hW₁_in_cl x hx_W₁), fun hx_int => hx_not_ΛC₂ (hdiscInt_sub_Λ_C₂ hx_int)⟩
    have hW₃_E_H' : ∀ e ∈ W₃.edges, e ∈ H'.E := by
      intro e he
      obtain ⟨he_W₂, he_not_clC₂⟩ := hW₃_edges e he
      have he_W₁ : e ∈ W₁.edges := by
        rw [GraphWalk.edges_reverse, List.mem_reverse] at he_W₂
        exact he_W₂
      rw [hE_H']
      refine ⟨walk_edges_subset_edgeSet W₃ e he, fun p hpe => ?_⟩
      exact ⟨hclΛ_sub_Δ (subset_closure (hW₁_edges_Λ e he_W₁ hpe)),
        fun hp_int => (he_not_clC₂ hpe).2 (hΔ₂_sub_cl_C₂ hp_int.1)⟩
    obtain ⟨W₄, hW₄_supp, _⟩ := (H.span_isSubdrawing _ _).exists_walk_down W₃ hW₃_V_H' hW₃_E_H'
    have hW₄_simple : W₄.IsSimple := by
      unfold GraphWalk.IsSimple
      rw [hW₄_supp]
      exact hW₃_simple
    let P_i : Graph S (Set S) := walkSubgraph W₄
    have hPath_i : IsGraphPathWithEnds H'.toGraph P_i v y :=
      isGraphPathWithEnds_walkSubgraph hW₄_simple
    have hVP_sub : V(P_i) ⊆ (P_bf k).V := by
      intro x hx
      rw [vertexSet_walkSubgraph, mem_ofPred_eq, hW₄_supp] at hx
      have hx_W₂ : x ∈ W₂.support := (hW₃_supp x hx).1
      rw [GraphWalk.support_reverse, List.mem_reverse, hW₁_supp] at hx_W₂
      rw [hV_P]
      exact hx_W₂
    have hVP_inter : V(P_i) ∩ C₁.V = {v} := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hxP, hxC₁⟩ => ?_, fun hEq => ?_⟩
      · have hx_W₃ : x ∈ W₃.support := by
          rw [vertexSet_walkSubgraph, mem_ofPred_eq, hW₄_supp] at hxP
          exact hxP
        have hx_W₁ : x ∈ W₁.support := by
          have hx_W₂ := (hW₃_supp x hx_W₃).1
          rwa [GraphWalk.support_reverse, List.mem_reverse] at hx_W₂
        exact hV_bd x hx_W₁ (hC₁_V ▸ hxC₁).2
      · subst hEq
        exact ⟨hPath_i.left_mem, hC₁_V.symm ▸ hX_bf_sub hvX⟩
    exact ⟨v, hvX, y, hyC₂, P_i, hPath_i, hVP_inter, hVP_sub⟩
  choose x hx y hy P hPath hInter hSub using hstep
  refine ⟨hC₁_V.symm ▸ hX_bf_sub, P, fun i => ⟨x i, hx i, y i, hy i, hPath i, hInter i⟩, ?_⟩
  intro i j hij
  have hk_ne : (⟨i.val, by omega⟩ : Fin beta) ≠ ⟨j.val, by omega⟩ :=
    fun h => hij (Fin.ext (Fin.mk.inj_iff.mp h))
  exact (hDisj_bf hk_ne).mono (hSub i) (hSub j)

/-! ## 5. Cylinder Society Composition and 3-Segregation for (9.6) -/

/-- Given nested closed discs `Δ₂ ⊆ Δ \ subBd Δ` on a closed surface `S`, there are inverse
continuous maps `c : ℂ → S` and `c' : S → ℂ` between `closedBall 0 2` and `Δ` such that
`c '' closedBall 0 1 = Δ₂`, `c '' sphere 0 2 = discBd Δ`, and `c '' sphere 0 1 = discBd Δ₂`. -/
theorem exists_collar_coords [T2Space S] (hS : IsClosedSurface S)
    {Δ Δ₂ : Set S} (hΔ : IsClosedDisc Δ) (hΔ₂ : IsClosedDisc Δ₂)
    (hin : Δ₂ ⊆ Δ \ subBd Δ) :
    ∃ (c : ℂ → S) (c' : S → ℂ),
      ContinuousOn c (Metric.closedBall 0 2) ∧ ContinuousOn c' Δ ∧
      MapsTo c (Metric.closedBall 0 2) Δ ∧ MapsTo c' Δ (Metric.closedBall 0 2) ∧
      LeftInvOn c' c (Metric.closedBall 0 2) ∧ RightInvOn c' c Δ ∧
      c '' Metric.closedBall 0 1 = Δ₂ ∧
      c '' Metric.sphere 0 2 = discBd Δ ∧
      c '' Metric.sphere 0 1 = discBd Δ₂ := by
  have hin' : Δ₂ ⊆ Δ \ discBd Δ := IsClosedDisc.subBd_eq_discBd hS hΔ ▸ hin
  obtain ⟨p⟩ := hΔ₂.isOArc_discBd
  obtain ⟨c, c', hc, hc', hmc, hmc', hleft, hright, hΔ₂_eq, hbdΔ_eq, hp_eq⟩ :=
    exists_disc_collar hΔ₂ hΔ hin' p
  refine ⟨c, c', hc, hc', hmc, hmc', hleft, hright, hΔ₂_eq, hbdΔ_eq, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    let w : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
    have hcw : c z = (p w).val := hp_eq w
    rw [hcw]
    exact (p w).property
  · intro hx
    let w : Circle := p.symm ⟨x, hx⟩
    refine ⟨w.val, mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w), ?_⟩
    rw [hp_eq w, Homeomorph.apply_symm_apply]

/-- Given collar coordinates `(c, c')` for `Δ₂ ⊆ Δ \ subBd Δ` on a closed surface `S`, a boundary
point `p ∈ subBd Δ ∪ subBd Δ₂`, an open neighborhood `U_open` of `p`, and `ε > 0`, there is a
closed disc `D ⊆ (Δ \ discInt Δ₂) ∩ U_open` such that `p ∈ subBd D` and
`∀ x ∈ D, dist (c' x) (c' p) < ε`. -/
@[nolint unusedArguments] theorem exists_small_collar_disc [T2Space S]
    (hS : IsClosedSurface S)
    {Δ Δ₂ U_open : Set S} {c : ℂ → S} {c' : S → ℂ} {p : S} {ε : ℝ}
    (hΔ : IsClosedDisc Δ) (hΔ₂ : IsClosedDisc Δ₂)
    (hc : ContinuousOn c (Metric.closedBall 0 2))
    (hc' : ContinuousOn c' Δ)
    (hmc : MapsTo c (Metric.closedBall 0 2) Δ)
    (hmc' : MapsTo c' Δ (Metric.closedBall 0 2))
    (hleft : LeftInvOn c' c (Metric.closedBall 0 2))
    (hright : RightInvOn c' c Δ)
    (hΔ₂_eq : c '' Metric.closedBall 0 1 = Δ₂)
    (hbdΔ_eq : c '' Metric.sphere 0 2 = discBd Δ)
    (hbdΔ₂_eq : c '' Metric.sphere 0 1 = discBd Δ₂)
    (hp : p ∈ subBd Δ ∪ subBd Δ₂)
    (hU_open : IsOpen U_open) (hp_U : p ∈ U_open) (hε : 0 < ε) :
    ∃ D : Set S, IsClosedDisc D ∧ D ⊆ (Δ \ discInt Δ₂) ∩ U_open ∧ p ∈ subBd D ∧
      ∀ x ∈ D, dist (c' x) (c' p) < ε := by
  classical
  have hp_Δ : p ∈ Δ := by
    rcases hp with hp1 | hp2
    · exact Surface.discBd_subset Δ (IsClosedDisc.subBd_eq_discBd hS hΔ ▸ hp1)
    · have hp_Δ₂ : p ∈ Δ₂ := Surface.discBd_subset Δ₂ (IsClosedDisc.subBd_eq_discBd hS hΔ₂ ▸ hp2)
      rw [← hΔ₂_eq] at hp_Δ₂
      obtain ⟨z, hz, rfl⟩ := hp_Δ₂
      exact hmc (Metric.closedBall_subset_closedBall (by norm_num) hz)
  have hz₀_ball : c' p ∈ Metric.closedBall (0 : ℂ) 2 := hmc' hp_Δ
  have hc_z₀ : c (c' p) = p := hright hp_Δ
  obtain ⟨V_open, hV_open, hp_V, hV_sub⟩ :=
    continuousOn_iff.mp hc (c' p) hz₀_ball U_open hU_open (hc_z₀.symm ▸ hp_U)
  obtain ⟨δ, hδ_pos, hδ_V⟩ := Metric.isOpen_iff.mp hV_open (c' p) hp_V
  have hδ_U : ∀ z ∈ Metric.closedBall (0 : ℂ) 2, dist z (c' p) < δ → c z ∈ U_open :=
    fun z hz hdist => hV_sub ⟨hδ_V hdist, hz⟩
  let r : ℝ := min (1 / 4) (min (δ / 4) (ε / 4))
  have hr_pos : 0 < r := by positivity
  have hr_le_quarter : r ≤ 1 / 4 := min_le_left _ _
  have hr_lt_δ : 2 * r < δ := by
    have : r ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr_lt_ε : 2 * r < ε := by
    have : r ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let w₀ : ℂ :=
    if p ∈ subBd Δ then ((1 - r / 2 : ℝ) : ℂ) * c' p else ((1 + r : ℝ) : ℂ) * c' p
  have hw₀_props : dist (c' p) w₀ = r ∧
      ∀ z ∈ Metric.closedBall w₀ r, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
    by_cases hp1 : p ∈ subBd Δ
    · have hp_bd : p ∈ discBd Δ := IsClosedDisc.subBd_eq_discBd hS hΔ ▸ hp1
      rw [← hbdΔ_eq] at hp_bd
      obtain ⟨u, hu_sph, hu_eq⟩ := hp_bd
      have hc'p_eq : c' p = u := by
        rw [← hu_eq]
        exact hleft (Metric.sphere_subset_closedBall hu_sph)
      have hz₀_norm : ‖c' p‖ = 2 := hc'p_eq ▸ mem_sphere_zero_iff_norm.mp hu_sph
      have hw₀_eq : w₀ = ((1 - r / 2 : ℝ) : ℂ) * c' p := by simp [w₀, hp1]
      have hw₀_dist : dist (c' p) w₀ = r := by
        have hdiff : c' p - w₀ = ((r / 2 : ℝ) : ℂ) * c' p := by
          rw [hw₀_eq]; push_cast; ring
        rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith), hz₀_norm]
        ring
      have hw₀_norm : ‖w₀‖ = 2 - r := by
        rw [hw₀_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith), hz₀_norm]
        ring
      refine ⟨hw₀_dist, fun z hz => ?_⟩
      have hz_w₀ : ‖z - w₀‖ ≤ r := dist_eq_norm z w₀ ▸ Metric.mem_closedBall.mp hz
      have h_upper : ‖z‖ ≤ 2 := by
        calc ‖z‖ = ‖(z - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖z - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ r + (2 - r) := by linarith
          _ = 2 := by ring
      have h_lower : 1 ≤ ‖z‖ := by
        have h1 : ‖w₀‖ ≤ ‖z‖ + ‖w₀ - z‖ := by
          calc ‖w₀‖ = ‖z + (w₀ - z)‖ := by ring_nf
            _ ≤ ‖z‖ + ‖w₀ - z‖ := norm_add_le _ _
        rw [norm_sub_rev] at h1
        linarith
      exact ⟨h_lower, h_upper⟩
    · have hp2 : p ∈ subBd Δ₂ := hp.resolve_left hp1
      have hp_bd : p ∈ discBd Δ₂ := IsClosedDisc.subBd_eq_discBd hS hΔ₂ ▸ hp2
      rw [← hbdΔ₂_eq] at hp_bd
      obtain ⟨u, hu_sph, hu_eq⟩ := hp_bd
      have hc'p_eq : c' p = u := by
        rw [← hu_eq]
        exact hleft (Metric.closedBall_subset_closedBall (by norm_num)
          (Metric.sphere_subset_closedBall hu_sph))
      have hz₀_norm : ‖c' p‖ = 1 := hc'p_eq ▸ mem_sphere_zero_iff_norm.mp hu_sph
      have hw₀_eq : w₀ = ((1 + r : ℝ) : ℂ) * c' p := by simp [w₀, hp1]
      have hw₀_dist : dist (c' p) w₀ = r := by
        have hdiff : w₀ - c' p = (r : ℂ) * c' p := by
          rw [hw₀_eq]; push_cast; ring
        rw [dist_comm, dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr_pos, hz₀_norm, mul_one]
      have hw₀_norm : ‖w₀‖ = 1 + r := by
        rw [hw₀_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith), hz₀_norm, mul_one]
      refine ⟨hw₀_dist, fun z hz => ?_⟩
      have hz_w₀ : ‖z - w₀‖ ≤ r := dist_eq_norm z w₀ ▸ Metric.mem_closedBall.mp hz
      have h_upper : ‖z‖ ≤ 2 := by
        calc ‖z‖ = ‖(z - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖z - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ r + (1 + r) := by linarith
          _ ≤ 2 := by linarith
      have h_lower : 1 ≤ ‖z‖ := by
        have h1 : ‖w₀‖ ≤ ‖z‖ + ‖w₀ - z‖ := by
          calc ‖w₀‖ = ‖z + (w₀ - z)‖ := by ring_nf
            _ ≤ ‖z‖ + ‖w₀ - z‖ := norm_add_le _ _
        rw [norm_sub_rev] at h1
        linarith
      exact ⟨h_lower, h_upper⟩
  obtain ⟨hw₀_dist, hB_ann⟩ := hw₀_props
  have hB_sub : Metric.closedBall w₀ r ⊆ Metric.closedBall (0 : ℂ) 2 :=
    fun z hz => mem_closedBall_zero_iff.mpr (hB_ann z hz).2
  have hB_dist : ∀ z ∈ Metric.closedBall w₀ r, dist z (c' p) < min δ ε := by
    intro z hz
    have hz_w₀ : dist z w₀ ≤ r := Metric.mem_closedBall.mp hz
    have htri : dist z (c' p) ≤ dist z w₀ + dist w₀ (c' p) := dist_triangle z w₀ (c' p)
    rw [dist_comm w₀ (c' p), hw₀_dist] at htri
    exact lt_min (by linarith) (by linarith)
  have hB_int_ne : (interior (Metric.closedBall w₀ r)).Nonempty := by
    rw [interior_closedBall w₀ hr_pos.ne']
    exact ⟨w₀, Metric.mem_ball_self hr_pos⟩
  obtain ⟨hB_disc, hB_bd⟩ :=
    isClosedDisc_of_convex (convex_closedBall w₀ r) hB_int_ne
      Metric.isBounded_closedBall Metric.isClosed_closedBall
  rw [frontier_closedBall w₀ hr_pos.ne'] at hB_bd
  obtain ⟨hD_disc, hD_bd⟩ :=
    hB_disc.image (hc.mono hB_sub) (hc'.mono (hmc.mono_left hB_sub).image_subset)
      (hleft.mono hB_sub)
  rw [hB_bd] at hD_bd
  refine ⟨c '' Metric.closedBall w₀ r, hD_disc, ?_, ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    refine ⟨⟨hmc (hB_sub hz), ?_⟩,
      hδ_U z (hB_sub hz) (lt_of_lt_of_le (hB_dist z hz) (min_le_left _ _))⟩
    rintro ⟨hcz_Δ₂, hcz_not_bd⟩
    rw [← hΔ₂_eq] at hcz_Δ₂
    obtain ⟨u, hu, hu_eq⟩ := hcz_Δ₂
    have hu_z : u = z := by
      have h1 := congrArg c' hu_eq
      rwa [hleft (Metric.closedBall_subset_closedBall (by norm_num) hu),
        hleft (hB_sub hz)] at h1
    subst hu_z
    have hz_norm1 : ‖u‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp hu) (hB_ann u hz).1
    apply hcz_not_bd
    rw [← hbdΔ₂_eq]
    exact ⟨u, mem_sphere_zero_iff_norm.mpr hz_norm1, rfl⟩
  · rw [IsClosedDisc.subBd_eq_discBd hS hD_disc, hD_bd]
    exact ⟨c' p, Metric.mem_sphere.mpr hw₀_dist, hc_z₀⟩
  · rintro x ⟨z, hz, rfl⟩
    rw [hleft (hB_sub hz)]
    exact lt_of_lt_of_le (hB_dist z hz) (min_le_right _ _)

/-- Every bridge `B` of `H_sub` in `G` is edge-disjoint from `H_sub`. -/
private theorem isBridge_disjoint_edgeSet {α : Type u} {β : Type v}
    {G H_sub B : Graph α β} (hB : IsBridge G H_sub B) :
    Disjoint E(B) E(H_sub) := by
  refine Set.disjoint_left.mpr fun e heB heH => ?_
  obtain ⟨x, y, hxy_H⟩ := H_sub.exists_isLink_of_mem_edgeSet heH
  have hxy_G : G.IsLink e x y := hxy_H.mono hB.1
  rcases hB.2.2 with ⟨e₀, he₀, u, _, v, _, _, _, hEB⟩ | ⟨C, hC, _, hEB⟩
  · rw [hEB, mem_singleton_iff] at heB
    subst heB
    exact he₀.2 heH
  · have hC_del : C ≤ deleteVertices G V(H_sub) := hC.1
    rw [hEB] at heB
    rcases heB with heC | ⟨_, u, huC, v, _, huv⟩
    · obtain ⟨u, v, huv_C⟩ := C.exists_isLink_of_mem_edgeSet heC
      have huv_G : G.IsLink e u v := huv_C.mono (hC_del.trans (deleteVertices_le G V(H_sub)))
      have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huv_C.left_mem).2
      rcases huv_G.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu_not_H hxy_H.left_mem
      · exact hu_not_H hxy_H.right_mem
    · have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huC).2
      rcases huv.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu_not_H hxy_H.left_mem
      · exact hu_not_H hxy_H.right_mem

/-- Two bridges `B₁, B₂` of `H_sub` in `G` that share a vertex outside `V(H_sub)` or share an edge
are equal (`B₁ = B₂`). -/
private theorem isBridge_eq_of_inter {α : Type u} {β : Type v}
    {G H_sub B₁ B₂ : Graph α β} (hB₁ : IsBridge G H_sub B₁) (hB₂ : IsBridge G H_sub B₂) :
    (∀ v ∈ V(B₁) ∩ V(B₂), v ∉ V(H_sub) → B₁ = B₂) ∧
    (∀ e ∈ E(B₁) ∩ E(B₂), B₁ = B₂) := by
  have hcomp_of_vertex : ∀ {B : Graph α β} {v : α},
      IsBridge G H_sub B → v ∈ V(B) → v ∉ V(H_sub) →
      ∃ C ∈ graphComponents (deleteVertices G V(H_sub)),
        v ∈ V(C) ∧
        V(B) = V(C) ∪ {w ∈ V(H_sub) | ∃ e ∈ E(G), ∃ x ∈ V(C), G.IsLink e x w} ∧
        E(B) = E(C) ∪ {e ∈ E(G) | ∃ x ∈ V(C), ∃ w ∈ V(H_sub), G.IsLink e x w} := by
    intro B v hB hvB hv_not_H
    rcases hB.2.2 with ⟨e, _, w₁, hw₁, w₂, hw₂, _, hVB, _⟩ | ⟨C, hC, hVB, hEB⟩
    · rw [hVB] at hvB
      rcases hvB with rfl | rfl
      · exact (hv_not_H hw₁).elim
      · exact (hv_not_H hw₂).elim
    · rw [hVB] at hvB
      rcases hvB with hvC | ⟨hvH, _⟩
      · exact ⟨C, hC, hvC, hVB, hEB⟩
      · exact (hv_not_H hvH).elim
  have h_eq_of_vertex : ∀ v ∈ V(B₁) ∩ V(B₂), v ∉ V(H_sub) → B₁ = B₂ := by
    rintro v ⟨hv₁, hv₂⟩ hv_not_H
    obtain ⟨C₁, hC₁, hvC₁, hVB₁, hEB₁⟩ := hcomp_of_vertex hB₁ hv₁ hv_not_H
    obtain ⟨C₂, hC₂, hvC₂, hVB₂, hEB₂⟩ := hcomp_of_vertex hB₂ hv₂ hv_not_H
    have hC_eq : C₁ = C₂ := isGraphComponent_eq_of_mem_inter hC₁ hC₂ ⟨v, hvC₁, hvC₂⟩
    refine (Compatible.of_le_le hB₁.2.1 hB₂.2.1).ext ?_ ?_
    · rw [hVB₁, hVB₂, hC_eq]
    · rw [hEB₁, hEB₂, hC_eq]
  refine ⟨h_eq_of_vertex, ?_⟩
  rintro e ⟨he₁, he₂⟩
  obtain ⟨x, y, hxy₁⟩ := B₁.exists_isLink_of_mem_edgeSet he₁
  have hxy_G : G.IsLink e x y := hxy₁.mono hB₁.2.1
  have hxy₂ : B₂.IsLink e x y := (hB₂.2.1.isLink_iff he₂).mpr hxy_G
  by_cases hxH : x ∈ V(H_sub)
  · by_cases hyH : y ∈ V(H_sub)
    · have h_ends : ∀ {B : Graph α β}, IsBridge G H_sub B → e ∈ E(B) →
          V(B) = {x, y} ∧ E(B) = {e} := by
        intro B hB heB
        rcases hB.2.2 with ⟨e₀, _, u, _, v, _, huv, hVB, hEB⟩ | ⟨C, hC, _, hEB⟩
        · rw [hEB, mem_singleton_iff] at heB
          subst heB
          refine ⟨?_, hEB⟩
          rw [hVB]
          rcases huv.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Set.pair_comm u v
        · have hC_del : C ≤ deleteVertices G V(H_sub) := hC.1
          rw [hEB] at heB
          rcases heB with heC | ⟨_, u, huC, v, _, huv⟩
          · obtain ⟨u, v, huv_C⟩ := C.exists_isLink_of_mem_edgeSet heC
            have huv_G : G.IsLink e u v := huv_C.mono (hC_del.trans (deleteVertices_le G V(H_sub)))
            have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huv_C.left_mem).2
            rcases huv_G.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hu_not_H hxH).elim
            · exact (hu_not_H hyH).elim
          · have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huC).2
            rcases huv.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hu_not_H hxH).elim
            · exact (hu_not_H hyH).elim
      obtain ⟨hVB₁, hEB₁⟩ := h_ends hB₁ he₁
      obtain ⟨hVB₂, hEB₂⟩ := h_ends hB₂ he₂
      exact (Compatible.of_le_le hB₁.2.1 hB₂.2.1).ext (hVB₁.trans hVB₂.symm) (hEB₁.trans hEB₂.symm)
    · exact h_eq_of_vertex y ⟨hxy₁.right_mem, hxy₂.right_mem⟩ hyH
  · exact h_eq_of_vertex x ⟨hxy₁.left_mem, hxy₂.left_mem⟩ hxH

/-- Disjointness of edges and vertex intersection for disjoint families of bridges `B_J` and
`B_rem`. -/
theorem bridge_sUnion_disjoint_and_inter {α : Type u} {β : Type v}
    {G_amb H_sub G' J : Graph α β} {B_J B_rem : Set (Graph α β)}
    (hH_le : H_sub ≤ G_amb)
    (hB_J : ∀ B ∈ B_J, IsBridge G_amb H_sub B)
    (hB_rem : ∀ B ∈ B_rem, IsBridge G_amb H_sub B)
    (hDisj_B : Disjoint B_J B_rem)
    (hJ_eq : J = subgraphSUnion G_amb B_J)
    (hG'_eq : G' = subgraphSUnion G_amb {H_sub, subgraphSUnion G_amb B_rem}) :
    Disjoint E(G') E(J) ∧ V(G') ∩ V(J) ⊆ V(H_sub) := by
  let U_rem := subgraphSUnion G_amb B_rem
  have hU_rem_le : U_rem ≤ G_amb := subgraphSUnion_le fun B hB => (hB_rem B hB).2.1
  have hPair_le : ∀ Q ∈ ({H_sub, U_rem} : Set (Graph α β)), Q ≤ G_amb := by
    rintro Q (rfl | rfl)
    · exact hH_le
    · exact hU_rem_le
  have hBJ_le : ∀ B ∈ B_J, B ≤ G_amb := fun B hB => (hB_J B hB).2.1
  have hBrem_le : ∀ B ∈ B_rem, B ≤ G_amb := fun B hB => (hB_rem B hB).2.1
  refine ⟨?_, ?_⟩
  · refine Set.disjoint_left.mpr fun e heG' heJ => ?_
    rw [hJ_eq, edgeSet_subgraphSUnion hBJ_le] at heJ
    obtain ⟨B₁, hB₁, heB₁⟩ := mem_iUnion₂.mp heJ
    rw [hG'_eq, edgeSet_subgraphSUnion hPair_le] at heG'
    obtain ⟨Q, rfl | rfl, heQ⟩ := mem_iUnion₂.mp heG'
    · exact Set.disjoint_left.mp (isBridge_disjoint_edgeSet (hB_J B₁ hB₁)) heB₁ heQ
    · rw [edgeSet_subgraphSUnion hBrem_le] at heQ
      obtain ⟨B₂, hB₂, heB₂⟩ := mem_iUnion₂.mp heQ
      have hEq : B₁ = B₂ := (isBridge_eq_of_inter (hB_J B₁ hB₁) (hB_rem B₂ hB₂)).2 e ⟨heB₁, heB₂⟩
      exact Set.disjoint_left.mp hDisj_B hB₁ (hEq ▸ hB₂)
  · rintro v ⟨hvG', hvJ⟩
    by_contra hv_not_H
    rw [hJ_eq, vertexSet_subgraphSUnion] at hvJ
    obtain ⟨B₁, hB₁, hvB₁⟩ := mem_iUnion₂.mp hvJ
    rw [hG'_eq, vertexSet_subgraphSUnion] at hvG'
    obtain ⟨Q, rfl | rfl, hvQ⟩ := mem_iUnion₂.mp hvG'
    · exact hv_not_H hvQ
    · rw [vertexSet_subgraphSUnion] at hvQ
      obtain ⟨B₂, hB₂, hvB₂⟩ := mem_iUnion₂.mp hvQ
      have hEq : B₁ = B₂ :=
        (isBridge_eq_of_inter (hB_J B₁ hB₁) (hB_rem B₂ hB₂)).1 v ⟨hvB₁, hvB₂⟩ hv_not_H
      exact Set.disjoint_left.mp hDisj_B hB₁ (hEq ▸ hB₂)

/-- If `subBd Δ` is `α`-normal for a surface arrangement `(S_seg, α_disc, α_pt)` on a closed
surface `S`, and `A ∈ S_seg` satisfies `¬ α_disc A ⊆ Δ`, then `α_disc A ∩ Δ ⊆ subBd Δ` and
`α_disc A ∩ Δ ⊆ α_pt '' A.Ω.bar`. -/
private theorem inter_disc_subset_subBd_of_not_subset [T2Space S] {α : Type u} {β : Type v}
    (hS : IsClosedSurface S)
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    {Δ : Set S} (hΔ : IsClosedDisc Δ)
    (hNorm : IsArrangementNormal S_seg α_disc α_pt (subBd Δ))
    {A : Society α β} (hA : A ∈ S_seg) (hnot_sub : ¬ α_disc A ⊆ Δ) :
    α_disc A ∩ Δ ⊆ subBd Δ ∧ α_disc A ∩ Δ ⊆ α_pt '' A.Ω.bar := by
  let D := α_disc A
  obtain ⟨hD, hD_bd⟩ := hArr.isClosedDisc A hA
  have hfr_D : frontier D = subBd D := (subBd_eq_frontier D).symm
  have hfr_Δ : frontier Δ = subBd Δ := (subBd_eq_frontier Δ).symm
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

/-- Dichotomy for discs of `S_seg` with respect to the cylinder `Δ \ discInt Δ₂` when both `subBd Δ`
and `subBd Δ₂` are `α`-normal. -/
theorem disc_subset_cyl_iff [T2Space S] {α : Type u} {β : Type v}
    (hS : IsClosedSurface S)
    {S_seg : Set (Society α β)} {α_disc : Society α β → Set S} {α_pt : α → S}
    (hArr : IsSurfaceArrangement S_seg α_disc α_pt)
    {Δ Δ₂ : Set S} (hΔ : IsClosedDisc Δ) (hΔ₂ : IsClosedDisc Δ₂)
    (hNorm_Δ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ))
    (hNorm_Δ₂ : IsArrangementNormal S_seg α_disc α_pt (subBd Δ₂))
    {A : Society α β} (hA : A ∈ S_seg) :
    (α_disc A ⊆ Δ \ discInt Δ₂ ↔ (α_disc A ⊆ Δ ∧ ¬ α_disc A ⊆ Δ₂)) ∧
    (¬ α_disc A ⊆ Δ \ discInt Δ₂ →
      α_disc A ∩ (Δ \ discInt Δ₂) ⊆ (subBd Δ ∪ subBd Δ₂) ∧
      α_disc A ∩ (Δ \ discInt Δ₂) ⊆ α_pt '' A.Ω.bar) := by
  obtain ⟨hD, hD_bd⟩ := hArr.isClosedDisc A hA
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hsub_cyl
    refine ⟨hsub_cyl.trans sdiff_subset, fun hsub_Δ₂ => ?_⟩
    obtain ⟨x, hx_int⟩ := hD.nonempty_discInt
    have hx_D : x ∈ α_disc A := hx_int.1
    have hx_not_bdD : x ∉ subBd (α_disc A) := by
      rw [IsClosedDisc.subBd_eq_discBd hS hD]
      exact hx_int.2
    have hx_bdΔ₂ : x ∈ subBd Δ₂ := by
      rw [IsClosedDisc.subBd_eq_discBd hS hΔ₂]
      by_contra hx_not_bd₂
      exact (hsub_cyl hx_D).2 ⟨hsub_Δ₂ hx_D, hx_not_bd₂⟩
    obtain ⟨v, hv, rfl⟩ := hNorm_Δ₂ A hA ⟨hx_bdΔ₂, hx_D⟩
    exact hx_not_bdD (hD_bd v hv)
  · rintro ⟨hsub_Δ, hnot_Δ₂⟩ x hxD
    obtain ⟨hinter_bd₂, _⟩ :=
      inter_disc_subset_subBd_of_not_subset hS hArr hΔ₂ hNorm_Δ₂ hA hnot_Δ₂
    refine ⟨hsub_Δ hxD, fun hx_int₂ => ?_⟩
    have hx_bd₂ : x ∈ discBd Δ₂ :=
      IsClosedDisc.subBd_eq_discBd hS hΔ₂ ▸ hinter_bd₂ ⟨hxD, hx_int₂.1⟩
    exact hx_int₂.2 hx_bd₂
  · intro hnot_cyl
    by_cases hsub_Δ : α_disc A ⊆ Δ
    · have hsub_Δ₂ : α_disc A ⊆ Δ₂ := by
        by_contra hnot_Δ₂
        apply hnot_cyl
        intro x hxD
        obtain ⟨hinter_bd₂, _⟩ :=
          inter_disc_subset_subBd_of_not_subset hS hArr hΔ₂ hNorm_Δ₂ hA hnot_Δ₂
        refine ⟨hsub_Δ hxD, fun hx_int₂ => ?_⟩
        have hx_bd₂ : x ∈ discBd Δ₂ :=
          IsClosedDisc.subBd_eq_discBd hS hΔ₂ ▸ hinter_bd₂ ⟨hxD, hx_int₂.1⟩
        exact hx_int₂.2 hx_bd₂
      have hinter_bd₂ : α_disc A ∩ (Δ \ discInt Δ₂) ⊆ subBd Δ₂ := by
        rintro x ⟨hxD, _, hx_not_int₂⟩
        rw [IsClosedDisc.subBd_eq_discBd hS hΔ₂]
        by_contra hx_not_bd₂
        exact hx_not_int₂ ⟨hsub_Δ₂ hxD, hx_not_bd₂⟩
      refine ⟨fun x hx => Or.inr (hinter_bd₂ hx), fun x hx => ?_⟩
      exact hNorm_Δ₂ A hA ⟨hinter_bd₂ hx, hx.1⟩
    · obtain ⟨hinter_bd, hinter_bar⟩ :=
        inter_disc_subset_subBd_of_not_subset hS hArr hΔ hNorm_Δ hA hsub_Δ
      refine ⟨fun x hx => Or.inl (hinter_bd ⟨hx.1, hx.2.1⟩),
        fun x hx => hinter_bar ⟨hx.1, hx.2.1⟩⟩

end PaperLib.GraphMinor.GM14
end
