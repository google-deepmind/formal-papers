module

public import PaperLib.Analysis.PlanarBiLipschitz.Basic

import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Complex.Conformal.Jordan.Unbounded
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Complex.PlaneSeparation.RiemannSphere
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.JordanCurve.OnePoint

/-!
# Planar Separation by Proper Injective and Bi-Lipschitz Curves

This module proves that any continuous, injective, proper curve `ξ : ℝ → EuclideanSpace ℝ (Fin 2)`
(and in particular any globally symmetrically `L`-bi-Lipschitz curve
`ξ : ℝ → EuclideanSpace ℝ (Fin 2)`) has closed unbounded range and separates
`EuclideanSpace ℝ (Fin 2) \ range ξ` into two disjoint nonempty open connected, path-connected,
unbounded components sharing `range ξ` as their common frontier.

## Main declarations

- `EuclideanSpace.exists_compl_components_of_isProperMap_injective`: planar separation by proper
  injective real curves.
- `EuclideanSpace.exists_compl_components_of_symmBiLipschitzWith`: planar separation by globally
  symmetrically `L`-bi-Lipschitz real curves.

## References

* Michael Dymond, Vojtěch Kaluža, *Planar bilipschitz extension from separated nets*,
  arXiv:2410.22294 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric Set TauCeti Topology
open scoped OnePoint

namespace EuclideanSpace

section PlanarSeparation

/-- **Planar separation by proper injective curves** (`thm:pbl-ls-proper-curve`):
if `ξ : ℝ → EuclideanSpace ℝ (Fin 2)` is continuous, injective, and proper (`IsProperMap ξ`),
then `range ξ` is closed and unbounded, and `EuclideanSpace ℝ (Fin 2) \ range ξ` splits into two
disjoint nonempty open connected, path-connected, unbounded sets `W1, W2` whose common frontier is
`range ξ`. -/
theorem exists_compl_components_of_isProperMap_injective
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ_prop : IsProperMap ξ)
    (hξ_inj : Function.Injective ξ) :
    IsClosed (range ξ) ∧ ¬ IsBounded (range ξ) ∧
      ∃ W1 W2 : Set (EuclideanSpace ℝ (Fin 2)),
        W1.Nonempty ∧ W2.Nonempty ∧
        IsOpen W1 ∧ IsOpen W2 ∧
        IsConnected W1 ∧ IsConnected W2 ∧
        IsPathConnected W1 ∧ IsPathConnected W2 ∧
        ¬ IsBounded W1 ∧ ¬ IsBounded W2 ∧
        Disjoint W1 W2 ∧ W1 ∪ W2 = (range ξ)ᶜ ∧
        frontier W1 = range ξ ∧ frontier W2 = range ξ := by
  let eℂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := eℂ.toHomeomorph
  let ξℂ : ℝ → ℂ := e ∘ ξ
  have hξℂ_prop : IsProperMap ξℂ := e.isProperMap.comp hξ_prop
  have hξℂ_inj : Function.Injective ξℂ := e.injective.comp hξ_inj
  let J : Set (OnePoint ℂ) := insert ∞ (((↑) : ℂ → OnePoint ℂ) '' range ξℂ)
  have hJ : IsJordanCurve J := TauCeti.isJordanCurve_insert_infty_range_of_isProperMap
    hξℂ_prop hξℂ_inj
  have hrange_closed : IsClosed (range ξ) := hξ_prop.isClosed_range
  have hrangeℂ_unbdd : ¬ IsBounded (range ξℂ) :=
    TauCeti.not_isBounded_of_isJordanCurve_insert_infty hJ
  have hrange_unbdd : ¬ IsBounded (range ξ) := by
    intro hb
    apply hrangeℂ_unbdd
    rw [isBounded_iff_forall_norm_le] at hb ⊢
    obtain ⟨M, hM⟩ := hb
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa [ξℂ, e, eℂ.norm_map] using hM (ξ t) (mem_range_self t)
  have hinf_mem : ∞ ∈ J := mem_insert _ _
  have hcard_J : Nat.card (ZerothHomotopy ↥Jᶜ) = 2 :=
    hJ.natCard_zerothHomotopy_compl_eq_two_onePoint
  have hclosed_ξℂ : IsClosed (range ξℂ) := by
    rw [show range ξℂ = e '' range ξ by simp [ξℂ, range_comp]]
    exact e.isClosed_image.mpr hrange_closed
  have hOpen_complℂ : IsOpen (range ξℂ)ᶜ := hclosed_ξℂ.isOpen_compl
  let φ : ↥(range ξℂ)ᶜ ≃ₜ ↥Jᶜ :=
    { toFun := fun w ↦ ⟨(w : ℂ), by
        have hw : (w : ℂ) ∉ range ξℂ := w.property
        simpa [J] using hw⟩
      invFun := fun z ↦ ⟨z.val.elim 0 id, by
        have hz : z.val ∈ Jᶜ := z.property
        cases hz1 : z.val with
        | infty => exact (hz (hz1 ▸ hinf_mem)).elim
        | coe w =>
            intro hw
            exact hz (hz1 ▸ mem_insert_of_mem _ (mem_image_of_mem _ hw))⟩
      left_inv := fun w ↦ by ext; rfl
      right_inv := fun z ↦ by
        ext
        cases hz1 : z.val with
        | infty => exact (z.property (hz1 ▸ hinf_mem)).elim
        | coe w => simp [hz1]
      continuous_toFun :=
        Continuous.subtype_mk (OnePoint.continuous_coe.comp continuous_subtypeVal)
          (fun x ↦ by
            intro hx
            rcases mem_insert_iff.mp hx with h | ⟨t, ht, hteq⟩
            · exact OnePoint.coe_ne_infty _ h
            · exact x.property (OnePoint.coe_eq_coe.mp hteq ▸ ht))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hcont : ContinuousOn (fun z : OnePoint ℂ ↦ z.elim 0 id)
            (range ((↑) : ℂ → OnePoint ℂ)) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have heq_f : (range ((↑) : ℂ → OnePoint ℂ)).domRestrict
              (fun z : OnePoint ℂ ↦ z.elim 0 id) =
              (OnePoint.isOpenEmbedding_coe.toHomeomorph).symm := by
            ext ⟨z, hz⟩
            obtain ⟨w, rfl⟩ := hz
            exact ((OnePoint.isOpenEmbedding_coe.toHomeomorph).symm_apply_apply w).symm
          rw [heq_f]
          exact (OnePoint.isOpenEmbedding_coe.toHomeomorph).symm.continuous
        have hsub : ∀ x : ↥Jᶜ, (x : OnePoint ℂ) ∈ range ((↑) : ℂ → OnePoint ℂ) := fun x ↦ by
          cases hx : (x : OnePoint ℂ) with
          | infty => exact (x.property (hx ▸ hinf_mem)).elim
          | coe w => exact mem_range_self w
        exact hcont.comp_continuous continuous_subtypeVal hsub }
  have hcard_zero : Nat.card (ZerothHomotopy ↥(range ξℂ)ᶜ) = 2 := by
    rw [← hcard_J]
    exact Nat.card_congr φ.zerothHomotopyCongr
  have hLpc : LocallyPathConnectedSpace ↥(range ξℂ)ᶜ := hOpen_complℂ.locallyPathConnectedSpace
  have hcard_conn : Nat.card (ConnectedComponents ↥(range ξℂ)ᶜ) = 2 := by
    rw [← hcard_zero]
    exact Nat.card_congr connectedComponentsEquivZerothHomotopy
  obtain ⟨c₁, c₂, hc_ne, hc_univ⟩ := Nat.card_eq_two_iff.mp hcard_conn
  obtain ⟨x₁, hx₁⟩ := ConnectedComponents.surjective_coe c₁
  obtain ⟨x₂, hx₂⟩ := ConnectedComponents.surjective_coe c₂
  let W₁ℂ : Set ℂ := connectedComponentIn (range ξℂ)ᶜ x₁.val
  let W₂ℂ : Set ℂ := connectedComponentIn (range ξℂ)ᶜ x₂.val
  have hW₁_ne : W₁ℂ.Nonempty := ⟨x₁.val, mem_connectedComponentIn x₁.property⟩
  have hW₂_ne : W₂ℂ.Nonempty := ⟨x₂.val, mem_connectedComponentIn x₂.property⟩
  have hW₁_open : IsOpen W₁ℂ := hOpen_complℂ.connectedComponentIn
  have hW₂_open : IsOpen W₂ℂ := hOpen_complℂ.connectedComponentIn
  have hW₁_conn : IsConnected W₁ℂ := isConnected_connectedComponentIn_iff.mpr x₁.property
  have hW₂_conn : IsConnected W₂ℂ := isConnected_connectedComponentIn_iff.mpr x₂.property
  have hW₁_pconn : IsPathConnected W₁ℂ :=
    (hW₁_open.isConnected_iff_isPathConnected).mp hW₁_conn
  have hW₂_pconn : IsPathConnected W₂ℂ :=
    (hW₂_open.isConnected_iff_isPathConnected).mp hW₂_conn
  have hW_disj : Disjoint W₁ℂ W₂ℂ := by
    rw [disjoint_left]
    intro z hz₁ hz₂
    have h1 : connectedComponentIn (range ξℂ)ᶜ x₁.val = connectedComponentIn (range ξℂ)ᶜ z :=
      connectedComponentIn_eq hz₁
    have h2 : connectedComponentIn (range ξℂ)ᶜ x₂.val = connectedComponentIn (range ξℂ)ᶜ z :=
      connectedComponentIn_eq hz₂
    have heq : connectedComponentIn (range ξℂ)ᶜ x₁.val = connectedComponentIn (range ξℂ)ᶜ x₂.val :=
      h1.trans h2.symm
    rw [(ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq x₁.property x₂.property).symm]
        at heq
    rw [hx₁, hx₂] at heq
    exact hc_ne heq
  have hW_union : W₁ℂ ∪ W₂ℂ = (range ξℂ)ᶜ := by
    refine Subset.antisymm (union_subset (connectedComponentIn_subset _ _)
      (connectedComponentIn_subset _ _)) fun z hz ↦ ?_
    have hmem : ConnectedComponents.mk ⟨z, hz⟩ ∈ ({c₁, c₂} : Set _) := hc_univ ▸ mem_univ _
    rcases mem_insert_iff.mp hmem with h1 | h2
    · rw [← hx₁, ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz x₁.property] at h1
      exact Or.inl (by
        change z ∈ connectedComponentIn (range ξℂ)ᶜ x₁.val
        rw [← h1]
        exact mem_connectedComponentIn hz)
    · rw [mem_singleton_iff, ← hx₂,
        ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz x₂.property] at h2
      exact Or.inr (by
        change z ∈ connectedComponentIn (range ξℂ)ᶜ x₂.val
        rw [← h2]
        exact mem_connectedComponentIn hz)
  have hinv_props : ∀ (A B : Set ℂ), IsOpen A → IsOpen B → IsConnected A → IsConnected B →
      Disjoint A B → A ∪ B = (range ξℂ)ᶜ → (∀ q ∈ A, frontier B = range ξℂ ∧ ¬ IsBounded B) := by
    intro A B hAo hBo hAc hBc hAB hAB_eq q hqA
    have hq_not_cl : q ∉ closure (range ξℂ) := by
      rw [hclosed_ξℂ.closure_eq]
      exact (hAB_eq ▸ Or.inl hqA : q ∈ (range ξℂ)ᶜ)
    have hq_not : q ∉ range ξℂ := fun h ↦ hq_not_cl (subset_closure h)
    let ι : ℂ → ℂ := fun z ↦ (z - q)⁻¹
    let Cq : Set ℂ := insert 0 (ι '' range ξℂ)
    have hCq_j : IsJordanCurve Cq :=
      TauCeti.isJordanCurve_insert_zero_image_inv_sub hq_not hJ
    have hB_inv_open : IsOpen (ι '' B) := TauCeti.isOpen_image_inv_sub hBo fun hqB ↦
      hAB.notMem_of_mem_left hqA hqB
    have hfr_sub_Cq : frontier (ι '' B) ⊆ Cq := by
      rintro w ⟨hw_cl, hw_not_int⟩
      by_cases hw0 : w = 0
      · exact hw0 ▸ mem_insert _ _
      · refine mem_insert_of_mem _ ?_
        have hcont_g : ContinuousAt (fun u : ℂ ↦ q + u⁻¹) w :=
          continuousAt_const.add (continuousAt_inv₀ hw0)
        have hz_cl : q + w⁻¹ ∈ closure B := by
          have := mem_closure_image hcont_g hw_cl
          have heq_img : (fun u : ℂ ↦ q + u⁻¹) '' (ι '' B) = B := by
            rw [image_image]
            ext y
            simp [ι]
          rwa [heq_img] at this
        have hz_not_B : q + w⁻¹ ∉ B := by
          intro hzB
          apply hw_not_int
          rw [hB_inv_open.interior_eq]
          refine ⟨q + w⁻¹, hzB, ?_⟩
          simp [ι]
        have hz_not_A : q + w⁻¹ ∉ A := fun hzA ↦ by
          obtain ⟨a, haA, haB⟩ := mem_closure_iff.mp hz_cl A hAo hzA
          exact hAB.notMem_of_mem_left haA haB
        have hz_mem_range : q + w⁻¹ ∈ range ξℂ := by
          by_contra hnot
          have hmem : q + w⁻¹ ∈ (range ξℂ)ᶜ := hnot
          rw [← hAB_eq] at hmem
          rcases hmem with hzA | hzB
          · exact hz_not_A hzA
          · exact hz_not_B hzB
        refine ⟨q + w⁻¹, hz_mem_range, ?_⟩
        simp [ι]
    have hB_inv_conn : IsConnected (ι '' B) := by
      refine hBc.image ι ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ ?_)
      have hzq : z - q = 0 := h0
      exact hAB.notMem_of_mem_left hqA ((sub_eq_zero.mp hzq) ▸ hz)
    have hB_inv_sub_compl : ι '' B ⊆ Cqᶜ := by
      rintro _ ⟨z, hzB, rfl⟩ hzCq
      rcases mem_insert_iff.mp hzCq with h0 | ⟨w, hw_rng, hw_eq⟩
      · rw [inv_eq_zero, sub_eq_zero] at h0
        exact hAB.notMem_of_mem_left hqA (h0 ▸ hzB)
      · have hzw : z = w := (inv_injective.comp (sub_left_injective (b := q))) hw_eq.symm
        have hz_not : z ∉ range ξℂ := (hAB_eq ▸ Or.inr hzB : z ∈ (range ξℂ)ᶜ)
        exact hz_not (hzw ▸ hw_rng)
    obtain ⟨y₀, hy₀B⟩ := hBc.nonempty
    have hy₀_mem : ι y₀ ∈ ι '' B := mem_image_of_mem ι hy₀B
    have hB_inv_eq_comp : ι '' B = connectedComponentIn Cqᶜ (ι y₀) := by
      have hsub : ι '' B ⊆ connectedComponentIn Cqᶜ (ι y₀) :=
        hB_inv_conn.isPreconnected.subset_connectedComponentIn hy₀_mem hB_inv_sub_compl
      refine hsub.antisymm ?_
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hB_inv_open
        ⟨ι y₀, mem_connectedComponentIn (hB_inv_sub_compl hy₀_mem), hy₀_mem⟩ ?_
      rintro w ⟨hw_cl, hw_comp⟩
      by_contra hw_not
      have hw_fr : w ∈ frontier (ι '' B) := ⟨hw_cl, by rwa [hB_inv_open.interior_eq]⟩
      exact connectedComponentIn_subset Cqᶜ (ι y₀) hw_comp (hfr_sub_Cq hw_fr)
    have hfr_eq_Cq : frontier (ι '' B) = Cq := by
      rw [hB_inv_eq_comp]
      exact hCq_j.frontier_connectedComponentIn (hB_inv_sub_compl hy₀_mem)
    have h0_fr : (0 : ℂ) ∈ frontier (ι '' B) := hfr_eq_Cq ▸ mem_insert _ _
    have hB_unbdd : ¬ IsBounded B := by
      intro hBb
      have hB_cl_not : q ∉ closure B := fun hqcl ↦ by
        obtain ⟨b, hbA, hbB⟩ := mem_closure_iff.mp hqcl A hAo hqA
        exact hAB.notMem_of_mem_left hbA hbB
      have hclB_cmp : IsCompact (closure B) := hBb.isCompact_closure
      have hcont_cl : ContinuousOn ι (closure B) :=
        (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ by
          have hzq : z - q = 0 := h0
          exact hB_cl_not ((sub_eq_zero.mp hzq) ▸ hz)
      have hcmp_img : IsCompact (ι '' closure B) := hclB_cmp.image_of_continuousOn hcont_cl
      have h0_mem : (0 : ℂ) ∈ ι '' closure B :=
        hcmp_img.isClosed.closure_eq ▸ (closure_mono (image_mono subset_closure) h0_fr.1)
      obtain ⟨z, hz, hz0⟩ := h0_mem
      rw [inv_eq_zero, sub_eq_zero] at hz0
      exact hB_cl_not (hz0 ▸ hz)
    have hfr_B : frontier B = range ξℂ := by
      refine Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
      · by_contra hz_not
        have hz_mem : z ∈ (range ξℂ)ᶜ := hz_not
        rw [← hAB_eq] at hz_mem
        rcases hz_mem with hzA | hzB
        · obtain ⟨b, hbA, hbB⟩ := mem_closure_iff.mp hz.1 A hAo hzA
          exact hAB.notMem_of_mem_left hbA hbB
        · exact hz.2 (by rw [hBo.interior_eq]; exact hzB)
      · have hzq : z ≠ q := fun h ↦ hq_not (h ▸ hz)
        have hiz_fr : ι z ∈ frontier (ι '' B) :=
          hfr_eq_Cq ▸ mem_insert_of_mem _ (mem_image_of_mem ι hz)
        have hcont_g : ContinuousAt (fun u : ℂ ↦ q + u⁻¹) (ι z) :=
          continuousAt_const.add (continuousAt_inv₀ (inv_ne_zero (sub_ne_zero.mpr hzq)))
        have hz_cl : z ∈ closure B := by
          have := mem_closure_image hcont_g hiz_fr.1
          have heq_img : (fun u : ℂ ↦ q + u⁻¹) '' (ι '' B) = B := by
            rw [image_image]
            ext y
            simp [ι]
          have hgz : q + (ι z)⁻¹ = z := by simp [ι]
          rwa [heq_img, hgz] at this
        refine ⟨hz_cl, ?_⟩
        rw [hBo.interior_eq]
        intro hzB
        have hz_not : z ∉ range ξℂ := (hAB_eq ▸ Or.inr hzB : z ∈ (range ξℂ)ᶜ)
        exact hz_not hz
    exact ⟨hfr_B, hB_unbdd⟩
  obtain ⟨q₁, hq₁⟩ := hW₁_ne
  obtain ⟨q₂, hq₂⟩ := hW₂_ne
  obtain ⟨hfr_W₂, hW₂_unbdd⟩ :=
    hinv_props W₁ℂ W₂ℂ hW₁_open hW₂_open hW₁_conn hW₂_conn hW_disj hW_union q₁ hq₁
  obtain ⟨hfr_W₁, hW₁_unbdd⟩ :=
    hinv_props W₂ℂ W₁ℂ hW₂_open hW₁_open hW₂_conn hW₁_conn hW_disj.symm
      (by rw [union_comm, hW_union]) q₂ hq₂
  let W1 : Set (EuclideanSpace ℝ (Fin 2)) := e.symm '' W₁ℂ
  let W2 : Set (EuclideanSpace ℝ (Fin 2)) := e.symm '' W₂ℂ
  have hrange_eq : range ξ = e.symm '' range ξℂ := by
    ext x
    simp [ξℂ, e]
  refine ⟨hrange_closed, hrange_unbdd, W1, W2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact ⟨e.symm q₁, mem_image_of_mem _ hq₁⟩
  · exact ⟨e.symm q₂, mem_image_of_mem _ hq₂⟩
  · exact e.symm.isOpen_image.mpr hW₁_open
  · exact e.symm.isOpen_image.mpr hW₂_open
  · exact hW₁_conn.image _ e.symm.continuous.continuousOn
  · exact hW₂_conn.image _ e.symm.continuous.continuousOn
  · exact hW₁_pconn.image e.symm.continuous
  · exact hW₂_pconn.image e.symm.continuous
  · intro hb
    apply hW₁_unbdd
    rw [isBounded_iff_forall_norm_le] at hb ⊢
    obtain ⟨M, hM⟩ := hb
    refine ⟨M, ?_⟩
    intro y hy
    simpa [e, eℂ.symm.norm_map] using hM (e.symm y) (mem_image_of_mem _ hy)
  · intro hb
    apply hW₂_unbdd
    rw [isBounded_iff_forall_norm_le] at hb ⊢
    obtain ⟨M, hM⟩ := hb
    refine ⟨M, ?_⟩
    intro y hy
    simpa [e, eℂ.symm.norm_map] using hM (e.symm y) (mem_image_of_mem _ hy)
  · exact hW_disj.image e.symm.injective.injOn (subset_univ _) (subset_univ _)
  · rw [← image_union, hW_union, hrange_eq, ← e.symm.image_compl]
  · rw [← e.symm.image_frontier, hfr_W₁, hrange_eq]
  · rw [← e.symm.image_frontier, hfr_W₂, hrange_eq]

/-- **Planar separation by symmetrically `L`-bi-Lipschitz real curves**
(`cor:pbl-ls-bilipschitz-curve`): any symmetrically `L`-bi-Lipschitz map
`ξ : ℝ → EuclideanSpace ℝ (Fin 2)` is continuous, injective, and proper, hence separates
`EuclideanSpace ℝ (Fin 2)` into two unbounded open path-connected components with common frontier
`range ξ`. -/
theorem exists_compl_components_of_symmBiLipschitzWith {L : ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : SymmBiLipschitzWith L ξ) :
    IsClosed (range ξ) ∧ ¬ IsBounded (range ξ) ∧
      ∃ W1 W2 : Set (EuclideanSpace ℝ (Fin 2)),
        W1.Nonempty ∧ W2.Nonempty ∧
        IsOpen W1 ∧ IsOpen W2 ∧
        IsConnected W1 ∧ IsConnected W2 ∧
        IsPathConnected W1 ∧ IsPathConnected W2 ∧
        ¬ IsBounded W1 ∧ ¬ IsBounded W2 ∧
        Disjoint W1 W2 ∧ W1 ∪ W2 = (range ξ)ᶜ ∧
        frontier W1 = range ξ ∧ frontier W2 = range ξ := by
  have hclosed_emb : IsClosedEmbedding ξ :=
    hξ.antilipschitzWith.isClosedEmbedding hξ.lipschitzWith.uniformContinuous
  exact exists_compl_components_of_isProperMap_injective hclosed_emb.isProperMap hξ.injective

end PlanarSeparation

end EuclideanSpace
