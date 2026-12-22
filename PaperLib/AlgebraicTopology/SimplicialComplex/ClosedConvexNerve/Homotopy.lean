/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ClosedConvexNerve.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Homotopy.Equiv

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.Order.Chain

/-!
# Homotopy Equivalence and Functoriality for Closed Convex Cover Nerves

Constructs the barycentric subdivision chain-splitting homotopy inverse
`closedConvexNerveHomotopyEquiv` for `AbstractSimplicialComplex.closedConvexNerveMap` on any finite
closed convex family in a real seminormed vector space (allowing empty and unbounded members), and
proves homotopy-level functoriality `closedConvexNerve_functorial` under index and cover inclusions.

## Main declarations

- `AbstractSimplicialComplex.closedConvexNerveHomotopyEquiv`,
  `AbstractSimplicialComplex.closedConvexNerveHomotopyEquiv_toFun`: explicit homotopy equivalence
  between `⋃ i ∈ I, U i` and `Realization (finsetNerveComplex I U)`.
- `AbstractSimplicialComplex.closedConvexNerve_functorial`: homotopy commutativity of the nerve
  map with inclusions `finsetNerveComplexInclusion` under `I ⊆ J` and `U i ⊆ W i`.

## References

* Nello Blaser, Morten Brun, Odin Hoff Gardaa, Lars M. Salbu, *Core Bifiltration*,
  arXiv:2405.01214 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousMap Set TauCeti TauCeti.SetLike
open scoped Topology

namespace AbstractSimplicialComplex

/-! ### 1. Barycentric Subdivision Midpoint-Split Weights -/

section Helpers

private lemma continuous_to_realization_of_finite_faces {P α : Type*} [TopologicalSpace P]
    {K : AbstractSimplicialComplex α} (hfin : K.faces.Finite) {g : P → Realization K}
    (hg : ∀ a : α, Continuous fun p ↦ (g p).val a) : Continuous g :=
  (K.isClosedEmbedding_realization_coe hfin).isEmbedding.continuous_iff.mpr (continuous_pi hg)

private lemma continuous_lineMap_realization {P α : Type*} [TopologicalSpace P]
    {K : AbstractSimplicialComplex α} (hfin : K.faces.Finite) (a b : P → Realization K)
    (ha : Continuous a) (hb : Continuous b) (hmem : ∀ p : unitInterval × P,
      (1 - (p.1 : ℝ)) • (a p.2).val +
          (p.1 : ℝ) • (b p.2).val ∈ (standardGeometricComplex K).space) :
    Continuous fun p : unitInterval × P ↦
      (⟨(1 - (p.1 : ℝ)) • (a p.2).val + (p.1 : ℝ) • (b p.2).val, hmem p⟩ : Realization K) := by
  refine continuous_to_realization_of_finite_faces hfin fun v ↦ ?_
  have ht : Continuous (fun p : unitInterval × P ↦ (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have ha' : Continuous fun p : unitInterval × P ↦ (a p.2).val v :=
    ((continuous_apply v).comp (continuous_realization_coe K)).comp (ha.comp continuous_snd)
  have hb' : Continuous fun p : unitInterval × P ↦ (b p.2).val v :=
    ((continuous_apply v).comp (continuous_realization_coe K)).comp (hb.comp continuous_snd)
  exact ((((continuous_const (y := (1 : ℝ))).sub ht).mul ha').add (ht.mul hb')).congr fun _ ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul]; rfl

section SubdivisionChainWeights

private lemma sum_chain_diff_eq {γ : Type*} [PartialOrder γ]
    [DecidableRel (α := γ) (· ≤ ·)] [DecidableRel (α := γ) (· < ·)]
    (S : Finset γ) (hS : S.Nonempty) (hchain : IsChain (· ≤ ·) (S : Set γ))
    (w : γ → ℝ) (f : ℝ → ℝ) :
    ∑ σ ∈ S, (f (∑ τ ∈ S, if τ ≤ σ then w τ else 0) - f (∑ τ ∈ S, if τ < σ then w τ else 0)) =
      f (∑ τ ∈ S, w τ) - f 0 := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    obtain ⟨M, hMS, hMmax⟩ := hchain.exists_isGreatest S.finite_toSet hS
    rw [← Finset.add_sum_erase S _ hMS]
    have hM_le : (∑ τ ∈ S, if τ ≤ M then w τ else 0) = ∑ τ ∈ S, w τ :=
      Finset.sum_congr rfl fun τ hτ ↦ by simp [hMmax hτ]
    have hM_lt : (∑ τ ∈ S, if τ < M then w τ else 0) = ∑ τ ∈ S.erase M, w τ := by
      rw [← Finset.sum_erase_add S _ hMS]
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun τ hτ ↦ by
        have hlt : τ < M := (hMmax (Finset.mem_erase.mp hτ).2).lt_of_ne (Finset.mem_erase.mp hτ).1
        simp only [hlt, ↓reduceIte]
    have hrest :
        ∑ σ ∈ S.erase M, (f (∑ τ ∈ S, if τ ≤ σ then w τ else 0) -
            f (∑ τ ∈ S, if τ < σ then w τ else 0)) =
          ∑ σ ∈ S.erase M, (f (∑ τ ∈ S.erase M, if τ ≤ σ then w τ else 0) -
            f (∑ τ ∈ S.erase M, if τ < σ then w τ else 0)) := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hσlt : σ < M := (hMmax (Finset.mem_erase.mp hσ).2).lt_of_ne (Finset.mem_erase.mp hσ).1
      have hle : ¬ M ≤ σ := not_le_of_gt hσlt
      have hlt : ¬ M < σ := not_lt_of_gt hσlt
      rw [← Finset.sum_erase_add S (fun τ ↦ if τ ≤ σ then w τ else 0) hMS,
        ← Finset.sum_erase_add S (fun τ ↦ if τ < σ then w τ else 0) hMS]
      simp only [hle, hlt, ↓reduceIte, add_zero]
    rw [hM_le, hM_lt, hrest]
    rcases (S.erase M).eq_empty_or_nonempty with hempty | hS'
    · simp [hempty]
    · rw [ih (S.erase M).card (hn ▸ Finset.card_erase_lt_of_mem hMS) (S.erase M) hS'
        (hchain.mono (Finset.erase_subset M S)) rfl]
      ring

section ChainWeights

private abbrev SdReal {α : Type*} (K : AbstractSimplicialComplex α) :=
  Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex)

variable {α : Type*} (K : AbstractSimplicialComplex α)

private def lowerMass (z' : SdReal K) (σ : Face K) : ℝ := by
  classical
  exact ∑ τ ∈ z'.val.support, if τ < σ then z'.val τ else 0

private def leMass (z' : SdReal K) (σ : Face K) : ℝ := by
  classical
  exact ∑ τ ∈ z'.val.support, if τ ≤ σ then z'.val τ else 0

private def dWeight (z' : SdReal K) (σ : Face K) : ℝ :=
  2 * (min (1 / 2 : ℝ) (leMass K z' σ) - min (1 / 2 : ℝ) (lowerMass K z' σ))

private def cWeight (z' : SdReal K) (σ : Face K) : ℝ :=
  2 * (max (1 / 2 : ℝ) (leMass K z' σ) - max (1 / 2 : ℝ) (lowerMass K z' σ))

private lemma continuous_mass_sum [Finite (Face K)] (r : Face K → Face K → Prop)
    [DecidableRel r] (σ : Face K) :
    Continuous fun z' : SdReal K ↦ ∑ τ ∈ z'.val.support, if r τ σ then z'.val τ else 0 := by
  let : Fintype (Face K) := Fintype.ofFinite _
  have heq : (fun z' : SdReal K ↦ ∑ τ ∈ z'.val.support, if r τ σ then z'.val τ else 0) =
      fun z' : SdReal K ↦ ∑ τ : Face K, if r τ σ then z'.val τ else 0 := by
    funext z'
    exact Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ by
      simp [Finsupp.notMem_support_iff.mp hτ]
  rw [heq]
  refine continuous_finsetSum _ fun τ _ ↦ ?_
  by_cases h : r τ σ
  · have hc : Continuous fun z' : SdReal K ↦ z'.val τ :=
      (continuous_apply τ).comp (continuous_realization_coe _)
    simpa only [h, ↓reduceIte] using hc
  · simp only [h, ↓reduceIte]
    exact continuous_const

private lemma continuous_cWeight [Finite (Face K)] (σ : Face K) :
    Continuous fun z' ↦ cWeight K z' σ := by
  classical
  unfold cWeight leMass lowerMass
  exact continuous_const.mul ((continuous_const.max (continuous_mass_sum K (· ≤ ·) σ)).sub
    (continuous_const.max (continuous_mass_sum K (· < ·) σ)))

private lemma continuous_dWeight [Finite (Face K)] (σ : Face K) :
    Continuous fun z' ↦ dWeight K z' σ := by
  classical
  unfold dWeight leMass lowerMass
  exact continuous_const.mul ((continuous_const.min (continuous_mass_sum K (· ≤ ·) σ)).sub
    (continuous_const.min (continuous_mass_sum K (· < ·) σ)))

private lemma lowerMass_le_leMass (z' : SdReal K) (σ : Face K) :
    lowerMass K z' σ ≤ leMass K z' σ := by
  classical
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 h1.le)
  · exact Realization.nonneg _ z' τ
  · exact le_rfl

private lemma dWeight_nonneg (z' : SdReal K) (σ : Face K) : 0 ≤ dWeight K z' σ := by
  have := min_le_min_left (1 / 2 : ℝ) (lowerMass_le_leMass K z' σ)
  unfold dWeight
  linarith

private lemma cWeight_nonneg (z' : SdReal K) (σ : Face K) : 0 ≤ cWeight K z' σ := by
  have := max_le_max_left (1 / 2 : ℝ) (lowerMass_le_leMass K z' σ)
  unfold cWeight
  linarith

private lemma dWeight_add_cWeight (z' : SdReal K) (σ : Face K) :
    dWeight K z' σ + cWeight K z' σ = 2 * z'.val σ := by
  classical
  have hdiff : leMass K z' σ - lowerMass K z' σ = z'.val σ := by
    rw [leMass, lowerMass, ← Finset.sum_sub_distrib]
    by_cases hσ : σ ∈ z'.val.support
    · refine (Finset.sum_eq_single σ (fun τ _ hτσ ↦ ?_) (fun h ↦ absurd hσ h)).trans
        (by simp only [le_refl, lt_irrefl, ↓reduceIte, sub_zero])
      by_cases hlt : τ < σ
      · simp [hlt, hlt.le]
      · have hle : ¬ τ ≤ σ := fun h ↦ hlt (h.lt_of_ne hτσ)
        simp [hlt, hle]
    · rw [Finsupp.notMem_support_iff.mp hσ]
      exact Finset.sum_eq_zero fun τ hτ ↦ by
        have hne : τ ≠ σ := fun h ↦ hσ (h ▸ hτ)
        by_cases hlt : τ < σ
        · simp [hlt, hlt.le]
        · have hle : ¬ τ ≤ σ := fun h ↦ hlt (h.lt_of_ne hne)
          simp [hlt, hle]
  have ha := min_add_max (1 / 2 : ℝ) (lowerMass K z' σ)
  have hb := min_add_max (1 / 2 : ℝ) (leMass K z' σ)
  unfold dWeight cWeight
  linarith

private lemma weights_eq_zero_of_notMem_support (z' : SdReal K) {σ : Face K}
    (hσ : σ ∉ z'.val.support) : dWeight K z' σ = 0 ∧ cWeight K z' σ = 0 := by
  have hle := dWeight_add_cWeight K z' σ
  rw [Finsupp.notMem_support_iff.mp hσ, mul_zero] at hle
  exact ⟨by linarith [dWeight_nonneg K z' σ, cWeight_nonneg K z' σ],
    by linarith [dWeight_nonneg K z' σ, cWeight_nonneg K z' σ]⟩

private lemma sum_dWeight_eq_one (z' : SdReal K) :
    ∑ σ ∈ z'.val.support, dWeight K z' σ = 1 := by
  classical
  obtain ⟨hne, hchain⟩ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')
  have hsum_one : ∑ τ ∈ z'.val.support, z'.val τ = 1 := by
    simpa [Finsupp.sum] using Realization.sum_eq_one _ z'
  calc ∑ σ ∈ z'.val.support, dWeight K z' σ
      = 2 * ∑ σ ∈ z'.val.support,
          (min (1 / 2 : ℝ) (∑ τ ∈ z'.val.support, if τ ≤ σ then z'.val τ else 0) -
            min (1 / 2 : ℝ) (∑ τ ∈ z'.val.support, if τ < σ then z'.val τ else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rfl
    _ = 2 * (min (1 / 2 : ℝ) (∑ τ ∈ z'.val.support, z'.val τ) - min (1 / 2 : ℝ) 0) := by
        rw [sum_chain_diff_eq z'.val.support hne hchain z'.val (min (1 / 2 : ℝ))]
    _ = 1 := by rw [hsum_one]; norm_num

private lemma sum_cWeight_eq_one (z' : SdReal K) :
    ∑ σ ∈ z'.val.support, cWeight K z' σ = 1 := by
  have htot : ∑ σ ∈ z'.val.support, (dWeight K z' σ + cWeight K z' σ) = 2 := by
    simp_rw [dWeight_add_cWeight, ← Finset.mul_sum]
    have h1 : ∑ σ ∈ z'.val.support, z'.val σ = 1 := by
      simpa [Finsupp.sum] using Realization.sum_eq_one _ z'
    rw [h1, mul_one]
  rw [Finset.sum_add_distrib, sum_dWeight_eq_one] at htot
  linarith

private lemma le_of_dWeight_pos_of_cWeight_pos (z' : SdReal K) {τ σ : Face K}
    (hτ : 0 < dWeight K z' τ) (hσ : 0 < cWeight K z' σ) : τ ≤ σ := by
  classical
  have hτ_supp : τ ∈ z'.val.support := by
    by_contra hnot
    exact hτ.ne' (weights_eq_zero_of_notMem_support K z' hnot).1
  have hσ_supp : σ ∈ z'.val.support := by
    by_contra hnot
    exact hσ.ne' (weights_eq_zero_of_notMem_support K z' hnot).2
  have ha : lowerMass K z' τ < 1 / 2 := by
    by_contra hge
    push Not at hge
    have h0 : dWeight K z' τ = 0 := by
      rw [dWeight, min_eq_left hge, min_eq_left (hge.trans (lowerMass_le_leMass K z' τ)),
        sub_self, mul_zero]
    linarith
  have hb : 1 / 2 < leMass K z' σ := by
    by_contra hle
    push Not at hle
    have h0 : cWeight K z' σ = 0 := by
      rw [cWeight, max_eq_left ((lowerMass_le_leMass K z' σ).trans hle), max_eq_left hle,
        sub_self, mul_zero]
    linarith
  have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')).2
  rcases hchain.total hτ_supp hσ_supp with h | h
  · exact h
  · rcases h.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hle_lower : leMass K z' σ ≤ lowerMass K z' τ := by
        rw [leMass, lowerMass]
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 (h1.trans_lt hlt))
        · exact Realization.nonneg _ z' ρ
        · exact le_rfl
      linarith

end ChainWeights

private lemma mem_of_maximizer_barycentricSubdivision {α : Type*} (K : AbstractSimplicialComplex α)
    (z' : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex))
    {v₀ : α} (hv₀ : ∀ w : α, (barycentricSubdivisionRealizationMap K z').val w ≤
      (barycentricSubdivisionRealizationMap K z').val v₀)
    {τ₀ : Face K} (hτ₀ : τ₀ ∈ z'.val.support) : v₀ ∈ τ₀.val := by
  classical
  by_contra hnot
  obtain ⟨w, hw⟩ := K.isRelLowerSet_faces.prop_of_mem τ₀.property
  have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')).2
  have hle : ∀ σ ∈ z'.val.support,
      z'.val σ * (if v₀ ∈ σ.val then (σ.val.card : ℝ)⁻¹ else 0) ≤
        z'.val σ * (if w ∈ σ.val then (σ.val.card : ℝ)⁻¹ else 0) := fun σ hσ ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (Realization.nonneg _ z' σ)
    by_cases hvσ : v₀ ∈ σ.val
    · have hwσ : w ∈ σ.val :=
        (hchain.total hσ hτ₀).elim (fun h ↦ absurd (h hvσ) hnot) (fun h ↦ h hw)
      simp [hvσ, hwσ]
    · simp only [hvσ, ↓reduceIte]
      split_ifs <;> positivity
  have hlt : z'.val τ₀ * (if v₀ ∈ τ₀.val then (τ₀.val.card : ℝ)⁻¹ else 0) <
      z'.val τ₀ * (if w ∈ τ₀.val then (τ₀.val.card : ℝ)⁻¹ else 0) := by
    simp only [hnot, ↓reduceIte, hw, mul_zero]
    have := Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem τ₀.property)
    exact mul_pos (Realization.pos_of_mem_support _ z' hτ₀) (by positivity)
  have hsum_lt : (barycentricSubdivisionRealizationMap K z').val v₀ <
      (barycentricSubdivisionRealizationMap K z').val w := by
    rw [barycentricSubdivisionRealizationMap_val, barycentricSubdivisionLinearMap_apply,
      barycentricSubdivisionLinearMap_apply]
    exact Finset.sum_lt_sum hle ⟨τ₀, hτ₀, hlt⟩
  exact (hv₀ w).not_gt hsum_lt

private lemma barycentricSubdivisionRealizationMap_comp_map {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Function.Injective f)
    (z' : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) :
    barycentricSubdivisionRealizationMap L
        ((TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
          f).realizationMap z') =
      f.realizationMap (barycentricSubdivisionRealizationMap K z') := by
  classical
  apply Subtype.ext
  rw [barycentricSubdivisionRealizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    barycentricSubdivisionRealizationMap_val,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap,
    barycentricSubdivisionLinearMap_eq_linearCombination,
    barycentricSubdivisionLinearMap_eq_linearCombination]
  change Finsupp.linearCombination ℝ (faceBarycenter L)
      (Finsupp.mapDomain
        (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f) z'.val) =
    (Finsupp.lmapDomain ℝ ℝ f) (Finsupp.linearCombination ℝ (faceBarycenter K) z'.val)
  rw [Finsupp.linearCombination_mapDomain, LinearMap.map_finsupp_linearCombination]
  congr 1
  ext τ w
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    Finsupp.linearCombination_single, one_smul, Finsupp.lmapDomain_apply, faceBarycenter_apply,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
  by_cases hw : w ∈ Set.range f
  · obtain ⟨u, rfl⟩ := hw
    rw [Finsupp.mapDomain_apply_of_injective hf, faceBarycenter_apply,
      Finset.card_image_of_injective _ hf]
    simp only [hf.mem_finset_image]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]
    simp only [ite_eq_right_iff, Finset.mem_image]
    rintro ⟨u, _, hu⟩
    exact absurd ⟨u, hu⟩ hw

private lemma dWeight_mapDomain_of_injective {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Function.Injective f)
    (z' : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) (τ : Face K) :
    dWeight L
        ((TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
          f).realizationMap z')
        (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f τ) =
      dWeight K z' τ := by
  classical
  let g := TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f
  let wL := (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
    f).realizationMap z'
  have hg_inj : Function.Injective g := fun σ₁ σ₂ h ↦ Subtype.ext (Finset.image_injective hf
    (by simpa [g, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] using
      congrArg Subtype.val h))
  have hg_le (σ₁ σ₂ : Face K) : g σ₁ ≤ g σ₂ ↔ σ₁ ≤ σ₂ := by
    change (g σ₁).val ⊆ (g σ₂).val ↔ σ₁.val ⊆ σ₂.val
    simp [g, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
      Finset.image_subset_image_iff hf]
  have hg_lt (σ₁ σ₂ : Face K) : g σ₁ < g σ₂ ↔ σ₁ < σ₂ := by simp only [lt_iff_le_not_ge, hg_le]
  have hval_img (σ : Face K) : wL.val (g σ) = z'.val σ := by
    dsimp only [wL]
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap]
    exact Finsupp.mapDomain_apply_of_injective hg_inj z'.val σ
  have hwL_supp : wL.val.support = z'.val.support.image g := by
    simp [wL, g, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap]
  have hlower : lowerMass L wL (g τ) = lowerMass K z' τ := by
    rw [lowerMass, lowerMass, hwL_supp, Finset.sum_image (fun a _ b _ h ↦ hg_inj h)]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [hg_lt σ τ, hval_img σ]
  have hle : leMass L wL (g τ) = leMass K z' τ := by
    rw [leMass, leMass, hwL_supp, Finset.sum_image (fun a _ b _ h ↦ hg_inj h)]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [hg_le σ τ, hval_img σ]
  dsimp only [wL, g] at hlower hle
  rw [dWeight, dWeight, hlower, hle]

end SubdivisionChainWeights

end Helpers

/-! ### 2. Homotopy Inverse, Homotopy Equivalence, and Functoriality -/

section MainTheorems

variable {ι V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

section InverseConstruction

private def nerveFaceWitness {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (σ : Face (finsetNerveComplex I U)) : V :=
  Classical.choose (mem_finsetNerveComplex_iff.mp σ.property).2

private lemma nerveFaceWitness_mem {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (σ : Face (finsetNerveComplex I U))
    {j : (PreAbstractSimplicialComplex.finsetNerve I U).vertices} (hj : j ∈ σ.val) :
    nerveFaceWitness I U σ ∈ U j.val :=
  Set.mem_iInter₂.mp (Classical.choose_spec (mem_finsetNerveComplex_iff.mp σ.property).2) j hj

private def barycentricHalfWeightFinsupp {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U)) :
    (PreAbstractSimplicialComplex.finsetNerve I U).vertices →₀ ℝ :=
  let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
  ∑ τ ∈ z'.val.support, dWeight _ z' τ • faceBarycenter (finsetNerveComplex I U) τ

private lemma barycentricHalfWeightFinsupp_apply {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U))
    (j : (PreAbstractSimplicialComplex.finsetNerve I U).vertices) :
    let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
    barycentricHalfWeightFinsupp I U y j =
      ∑ τ ∈ z'.val.support, dWeight _ z' τ * faceBarycenter (finsetNerveComplex I U) τ j := by
  simp only [barycentricHalfWeightFinsupp, sum_apply, smul_apply, smul_eq_mul]

variable (I : Finset ι) (U : ι → Set V)

private def inverseNerveAmbient (y : Realization (finsetNerveComplex I U)) : V :=
  let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
  ∑ σ ∈ z'.val.support, cWeight _ z' σ • nerveFaceWitness I U σ

private lemma continuous_inverseNerveAmbient
    [Finite (Face (finsetNerveComplex I U))] : Continuous (inverseNerveAmbient I U) := by
  let : Fintype (Face (finsetNerveComplex I U)) := Fintype.ofFinite _
  have heq : inverseNerveAmbient I U = fun y ↦ ∑ σ : Face (finsetNerveComplex I U),
      cWeight _ ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) σ •
        nerveFaceWitness I U σ := by
    funext y
    exact Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ by
      rw [(weights_eq_zero_of_notMem_support _ _ hσ).2, zero_smul]
  rw [heq]
  exact continuous_finsetSum _ fun σ _ ↦ ((continuous_cWeight (finsetNerveComplex I U) σ).comp
    (barycentricSubdivisionRealizationHomeomorph
      (finsetNerveComplex I U)).symm.continuous).smul continuous_const

private lemma inverseNerveAmbient_mem_iInter_of_dWeight_pos
    (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) (y : Realization (finsetNerveComplex I U))
    {τ : Face (finsetNerveComplex I U)} (hτ : 0 < dWeight _
      ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ)
    {j : (PreAbstractSimplicialComplex.finsetNerve I U).vertices} (hj : j ∈ τ.val) :
    inverseNerveAmbient I U y ∈ U j.val := by
  classical
  let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
  let S : Finset (Face (finsetNerveComplex I U)) := z'.val.support.filter fun σ ↦ 0 < cWeight _ z' σ
  have hzero_c {σ} (hσ : σ ∉ S) (hsupp : σ ∈ z'.val.support) : cWeight _ z' σ = 0 :=
    le_antisymm (not_lt.mp (fun hc ↦ hσ (Finset.mem_filter.mpr ⟨hsupp, hc⟩)))
      (cWeight_nonneg _ z' σ)
  have hrewrite : inverseNerveAmbient I U y = ∑ σ ∈ S, cWeight _ z' σ • nerveFaceWitness I U σ := by
    rw [inverseNerveAmbient]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun σ hsupp hσ ↦ by
      rw [hzero_c hσ hsupp, zero_smul]).symm
  have hsum : ∑ σ ∈ S, cWeight _ z' σ = 1 := by
    rw [← sum_cWeight_eq_one (finsetNerveComplex I U) z']
    exact Finset.sum_subset (Finset.filter_subset _ _) fun σ hsupp hσ ↦ hzero_c hσ hsupp
  rw [hrewrite]
  exact (hU_conv j.val (mem_vertices_finsetNerve_iff.mp j.property).1).sum_mem
    (fun σ _ ↦ cWeight_nonneg _ z' σ) hsum fun σ hσ ↦ nerveFaceWitness_mem I U σ
      (le_of_dWeight_pos_of_cWeight_pos _ z' hτ (Finset.mem_filter.mp hσ).2 hj)

private lemma exists_dWeight_pos {α : Type*} (K : AbstractSimplicialComplex α)
    (z' : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) : ∃ τ : Face K, 0 < dWeight K z' τ := by
  by_contra hnone
  push Not at hnone
  linarith [sum_dWeight_eq_one K z', Finset.sum_eq_zero (s := z'.val.support)
    (f := fun τ ↦ dWeight K z' τ) fun τ _ ↦ le_antisymm (hnone τ) (dWeight_nonneg K z' τ)]

private lemma inverseNerveAmbient_mem_biUnion (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (y : Realization (finsetNerveComplex I U)) : inverseNerveAmbient I U y ∈ ⋃ i ∈ I, U i := by
  obtain ⟨τ, hτ⟩ := exists_dWeight_pos (finsetNerveComplex I U)
    ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y)
  obtain ⟨j, hj⟩ := (mem_finsetNerveComplex_iff.mp τ.property).1
  exact Set.mem_biUnion (mem_vertices_finsetNerve_iff.mp j.property).1
    (inverseNerveAmbient_mem_iInter_of_dWeight_pos I U hU_conv y hτ hj)

private def inverseNerveMap [Finite (Face (finsetNerveComplex I U))]
    (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    C(Realization (finsetNerveComplex I U), ↥(⋃ i ∈ I, U i)) where
  toFun y := ⟨inverseNerveAmbient I U y, inverseNerveAmbient_mem_biUnion I U hU_conv y⟩
  continuous_toFun := (continuous_inverseNerveAmbient I U).subtype_mk _

omit [SeminormedAddCommGroup V] [NormedSpace ℝ V] in
private lemma barycentricHalfWeightFinsupp_mem_realization
    (y : Realization (finsetNerveComplex I U)) :
    barycentricHalfWeightFinsupp I U y ∈
      (standardGeometricComplex (finsetNerveComplex I U)).space := by
  classical
  have : Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    finite_finsetNerve_vertices I U
  let : Fintype (PreAbstractSimplicialComplex.finsetNerve I U).vertices := Fintype.ofFinite _
  let K := finsetNerveComplex I U
  let z' := (barycentricSubdivisionRealizationHomeomorph K).symm y
  let D : Finset (Face K) := z'.val.support.filter fun τ ↦ 0 < dWeight K z' τ
  obtain ⟨τ₀, hτ₀⟩ := exists_dWeight_pos K z'
  have hτ₀_supp : τ₀ ∈ z'.val.support := by
    by_contra hnot
    exact hτ₀.ne' (weights_eq_zero_of_notMem_support K z' hnot).1
  have hDne : D.Nonempty := ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀_supp, hτ₀⟩⟩
  have hDsub : D ⊆ z'.val.support := Finset.filter_subset _ _
  have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')).2.mono (Finset.coe_subset.mpr hDsub)
  obtain ⟨τ_max, _, hτ_max⟩ := hchain.exists_isGreatest D.finite_toSet hDne
  have hnonneg : ∀ j, 0 ≤ barycentricHalfWeightFinsupp I U y j := fun j ↦ by
    rw [barycentricHalfWeightFinsupp_apply]
    refine Finset.sum_nonneg fun τ _ ↦ mul_nonneg (dWeight_nonneg K z' τ) ?_
    rw [faceBarycenter_apply]
    split_ifs <;> positivity
  have hsum : (barycentricHalfWeightFinsupp I U y).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) (fun _ r ↦ r) (fun _ _ ↦ rfl)]
    simp_rw [barycentricHalfWeightFinsupp_apply]
    rw [Finset.sum_comm]
    have hface (τ : Face K) : ∑ j : (PreAbstractSimplicialComplex.finsetNerve I U).vertices,
        faceBarycenter K τ j = 1 := by
      simp_rw [faceBarycenter_apply]
      rw [@Finset.sum_ite_mem _ ℝ _ (Classical.decEq _) Finset.univ τ.val,
        @Finset.univ_inter _ _ (Classical.decEq _) _, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
        (Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem τ.property)).ne')
    calc ∑ τ ∈ z'.val.support, ∑ j, dWeight K z' τ * faceBarycenter K τ j
        = ∑ τ ∈ z'.val.support, dWeight K z' τ * ∑ j, faceBarycenter K τ j :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ τ ∈ z'.val.support, dWeight K z' τ := by simp_rw [hface, mul_one]
      _ = 1 := sum_dWeight_eq_one K z'
  have hsupp_sub : (barycentricHalfWeightFinsupp I U y).support ⊆ τ_max.val := fun j hj ↦ by
    rw [Finsupp.mem_support_iff, barycentricHalfWeightFinsupp_apply] at hj
    by_contra hjnot
    apply hj
    refine Finset.sum_eq_zero fun τ hτsupp ↦ ?_
    by_cases hτD : τ ∈ D
    · simp [faceBarycenter_apply, show j ∉ τ.val from fun hm ↦ hjnot ((hτ_max hτD) hm)]
    · rw [le_antisymm (not_lt.mp fun hc ↦ hτD (Finset.mem_filter.mpr ⟨hτsupp, hc⟩))
        (dWeight_nonneg K z' τ), zero_mul]
  refine mem_realization_iff.mpr ⟨τ_max.val, τ_max.property, ?_⟩
  have hsim := mem_standardSimplex_iff.mpr ⟨hnonneg, hsum, hsupp_sub⟩
  convert hsim using 2
  convert Finset.coe_image

private def barycentricHalfWeightMap [Finite (Face (finsetNerveComplex I U))] :
    C(Realization (finsetNerveComplex I U), Realization (finsetNerveComplex I U)) where
  toFun y :=
    ⟨barycentricHalfWeightFinsupp I U y, barycentricHalfWeightFinsupp_mem_realization I U y⟩
  continuous_toFun := by
    let : Fintype (Face (finsetNerveComplex I U)) := Fintype.ofFinite _
    refine continuous_to_realization_of_finite_faces (finite_faces_finsetNerveComplex I U)
      fun j ↦ ?_
    have heq : (fun y ↦ (barycentricHalfWeightFinsupp I U y) j) = fun y ↦
        ∑ τ : Face (finsetNerveComplex I U), dWeight _
          ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ *
            faceBarycenter (finsetNerveComplex I U) τ j := by
      funext y
      rw [barycentricHalfWeightFinsupp_apply]
      exact Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ by
        rw [(weights_eq_zero_of_notMem_support _ _ hτ).1, zero_mul]
    rw [heq]
    exact continuous_finsetSum _ fun τ _ ↦ ((continuous_dWeight (finsetNerveComplex I U) τ).comp
      (barycentricSubdivisionRealizationHomeomorph
        (finsetNerveComplex I U)).symm.continuous).mul continuous_const

private lemma support_barycentricHalfWeightMap_subset_closedConvexNerveMap
    [Finite (Face (finsetNerveComplex I U))]
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (y : Realization (finsetNerveComplex I U)) :
    (barycentricHalfWeightMap I U y).val.support ⊆
      (closedConvexNerveMap I U hU_closed (inverseNerveMap I U hU_conv y)).val.support := by
  intro j hj
  rw [Finsupp.mem_support_iff] at hj
  change barycentricHalfWeightFinsupp I U y j ≠ 0 at hj
  rw [barycentricHalfWeightFinsupp_apply] at hj
  have hex : ∃ τ : Face (finsetNerveComplex I U), 0 < dWeight _
      ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ ∧
        j ∈ τ.val := by
    by_contra hnone
    push Not at hnone
    apply hj
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases hτ : 0 < dWeight _
        ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ
    · simp [faceBarycenter_apply, hnone τ hτ]
    · rw [le_antisymm (not_lt.mp hτ) (dWeight_nonneg _ _ τ), zero_mul]
  obtain ⟨τ, hτ, hjτ⟩ := hex
  exact mem_support_closedConvexNerveMap_of_mem I U hU_closed (inverseNerveMap I U hU_conv y)
    (inverseNerveAmbient_mem_iInter_of_dWeight_pos I U hU_conv y hτ hjτ)

omit [SeminormedAddCommGroup V] [NormedSpace ℝ V] in
private lemma support_barycentricHalfWeightMap_subset_self
    [Finite (Face (finsetNerveComplex I U))] (y : Realization (finsetNerveComplex I U)) :
    (barycentricHalfWeightMap I U y).val.support ⊆ y.val.support := by
  classical
  let K := finsetNerveComplex I U
  let h := barycentricSubdivisionRealizationHomeomorph K
  let z' := h.symm y
  have hsupp := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')
  obtain ⟨σ_max, hσ_max_supp, hσ_max⟩ :=
    hsupp.2.exists_isGreatest z'.val.support.finite_toSet hsupp.1
  have hysupp : y.val.support = σ_max.val := by
    have heq : barycentricSubdivisionRealizationMap K z' = y := by
      rw [← barycentricSubdivisionRealizationHomeomorph_apply, h.apply_symm_apply y]
    rw [← heq, barycentricSubdivisionRealizationMap_val]
    exact support_barycentricSubdivisionLinearMap_eq_greatest K (Realization.nonneg _ z')
      hσ_max_supp hσ_max
  rw [hysupp]
  intro j hj
  rw [Finsupp.mem_support_iff] at hj
  change barycentricHalfWeightFinsupp I U y j ≠ 0 at hj
  rw [barycentricHalfWeightFinsupp_apply] at hj
  by_contra hjnot
  apply hj
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  simp [faceBarycenter_apply, show j ∉ τ.val from fun hm ↦ hjnot ((hσ_max hτ) hm)]

private lemma lineMap_realization_mem_of_subset {α : Type*} (K : AbstractSimplicialComplex α)
    {a b : Realization K} {σ : Finset α} (hσ : σ ∈ K)
    (ha : a.val.support ⊆ σ) (hb : b.val.support ⊆ σ) (t : unitInterval) :
    (1 - (t : ℝ)) • a.val + (t : ℝ) • b.val ∈ (standardGeometricComplex K).space := by
  classical
  have ha' : a.val ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (α →₀ ℝ)) := by
    simpa only [Finset.coe_image] using
      mem_standardSimplex_iff.mpr ⟨Realization.nonneg K a, Realization.sum_eq_one K a, ha⟩
  have hb' : b.val ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (α →₀ ℝ)) := by
    simpa only [Finset.coe_image] using
      mem_standardSimplex_iff.mpr ⟨Realization.nonneg K b, Realization.sum_eq_one K b, hb⟩
  exact mem_realization_iff.mpr ⟨σ, hσ,
    (convex_convexHull ℝ _) ha' hb' (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩

private lemma rawHomotopyInverseLeft [Finite (Face (finsetNerveComplex I U))]
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    ((inverseNerveMap I U hU_conv).comp (closedConvexNerveMap I U hU_closed)).Homotopic
      (ContinuousMap.id ↥(⋃ i ∈ I, U i)) := by
  refine ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (inverseNerveMap I U hU_conv
        (closedConvexNerveMap I U hU_closed p.2)).val + (p.1 : ℝ) • p.2.val, by
      have hx := p.2.property
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨i₀, hi₀I, hxi₀⟩ := hx
      let j₀ : (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
        ⟨i₀, mem_vertices_finsetNerve_iff.mpr ⟨hi₀I, ⟨p.2.val, hxi₀⟩⟩⟩
      let K := finsetNerveComplex I U
      let h := barycentricSubdivisionRealizationHomeomorph K
      let y := closedConvexNerveMap I U hU_closed p.2
      let z' := h.symm y
      have hmax : ∀ w, (barycentricSubdivisionRealizationMap K z').val w ≤
          (barycentricSubdivisionRealizationMap K z').val j₀ := by
        have heq : barycentricSubdivisionRealizationMap K z' = y := by
          rw [← barycentricSubdivisionRealizationHomeomorph_apply, h.apply_symm_apply y]
        rw [heq]
        exact fun w ↦ closedConvexNerveMap_apply_le_of_mem I U hU_closed p.2 hxi₀ w
      obtain ⟨τ, hτ⟩ := exists_dWeight_pos K z'
      have hτ_supp : τ ∈ z'.val.support := by
        by_contra hnot
        exact hτ.ne' (weights_eq_zero_of_notMem_support K z' hnot).1
      have hinv := inverseNerveAmbient_mem_iInter_of_dWeight_pos I U hU_conv y hτ
        (mem_of_maximizer_barycentricSubdivision K z' hmax hτ_supp)
      exact Set.mem_biUnion hi₀I
        (hU_conv i₀ hi₀I hinv hxi₀ (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring))⟩
    continuous_toFun := by
      have ht : Continuous (fun p : unitInterval × ↥(⋃ i ∈ I, U i) ↦ (p.1 : ℝ)) :=
        continuous_subtypeVal.comp continuous_fst
      have hf := (continuous_inverseNerveAmbient I U).comp
        ((closedConvexNerveMap I U hU_closed).continuous.comp
          (continuous_snd : Continuous fun p : unitInterval × ↥(⋃ i ∈ I, U i) ↦ p.2))
      have hx : Continuous (fun p : unitInterval × ↥(⋃ i ∈ I, U i) ↦ (p.2 : V)) :=
        continuous_subtypeVal.comp continuous_snd
      exact (((continuous_const.sub ht).smul hf).add (ht.smul hx)).subtype_mk _
    map_zero_left := fun _ ↦ Subtype.ext (by simp)
    map_one_left := fun _ ↦ Subtype.ext (by simp)
  }⟩

private lemma rawHomotopyInverseRight [Finite (Face (finsetNerveComplex I U))]
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    ((closedConvexNerveMap I U hU_closed).comp (inverseNerveMap I U hU_conv)).Homotopic
      (ContinuousMap.id (Realization (finsetNerveComplex I U))) := by
  let K := finsetNerveComplex I U
  let hfin := finite_faces_finsetNerveComplex I U
  let h1 : ((closedConvexNerveMap I U hU_closed).comp (inverseNerveMap I U hU_conv)).Homotopic
      (barycentricHalfWeightMap I U) := ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) •
        (closedConvexNerveMap I U hU_closed (inverseNerveMap I U hU_conv p.2)).val +
        (p.1 : ℝ) • (barycentricHalfWeightMap I U p.2).val,
      lineMap_realization_mem_of_subset K (support_mem K _) Subset.rfl
        (support_barycentricHalfWeightMap_subset_closedConvexNerveMap I U hU_closed hU_conv p.2)
        p.1⟩
    continuous_toFun := continuous_lineMap_realization hfin
      ((closedConvexNerveMap I U hU_closed).comp (inverseNerveMap I U hU_conv))
      (barycentricHalfWeightMap I U)
      ((closedConvexNerveMap I U hU_closed).continuous.comp
        (inverseNerveMap I U hU_conv).continuous)
      (barycentricHalfWeightMap I U).continuous _
    map_zero_left := fun _ ↦ Subtype.ext (by simp)
    map_one_left := fun _ ↦ Subtype.ext (by simp)
  }⟩
  let h2 : (barycentricHalfWeightMap I U).Homotopic (ContinuousMap.id (Realization K)) := ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (barycentricHalfWeightMap I U p.2).val +
        (p.1 : ℝ) • p.2.val,
      lineMap_realization_mem_of_subset K (support_mem K p.2)
        (support_barycentricHalfWeightMap_subset_self I U p.2) Subset.rfl p.1⟩
    continuous_toFun := continuous_lineMap_realization hfin
      (barycentricHalfWeightMap I U) (ContinuousMap.id (Realization K))
      (barycentricHalfWeightMap I U).continuous continuous_id _
    map_zero_left := fun _ ↦ Subtype.ext (by simp)
    map_one_left := fun _ ↦ Subtype.ext (by simp; rfl)
  }⟩
  exact h1.trans h2

end InverseConstruction

/-- **The Closed Convex Cover Nerve Theorem.** For any finite family `{U i}_{i ∈ I}` of closed
convex subsets of a real seminormed vector space `V` (allowing empty and unbounded members),
`closedConvexNerveMap I U hU_closed` is a homotopy equivalence between `⋃ i ∈ I, U i` and
`Realization (finsetNerveComplex I U)`. -/
def closedConvexNerveHomotopyEquiv (I : Finset ι) (U : ι → Set V)
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    ContinuousMap.HomotopyEquiv ↥(⋃ i ∈ I, U i) (Realization (finsetNerveComplex I U)) := by
  have : Finite (Face (finsetNerveComplex I U)) := (finite_faces_finsetNerveComplex I U).to_subtype
  exact
    { toFun := closedConvexNerveMap I U hU_closed
      invFun := inverseNerveMap I U hU_conv
      left_inv := rawHomotopyInverseLeft I U hU_closed hU_conv
      right_inv := rawHomotopyInverseRight I U hU_closed hU_conv }

/-- The forward map of `closedConvexNerveHomotopyEquiv` is `closedConvexNerveMap`. -/
@[simp]
theorem closedConvexNerveHomotopyEquiv_toFun (I : Finset ι) (U : ι → Set V)
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    (closedConvexNerveHomotopyEquiv I U hU_closed hU_conv).toFun =
      closedConvexNerveMap I U hU_closed :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- **Functoriality of the Closed Convex Cover Nerve Theorem.** Whenever `I ⊆ J` and `U i ⊆ W i`
for all `i ∈ I`, where `{U i}_{i ∈ I}` and `{W j}_{j ∈ J}` are finite closed convex families in
`V`, the diagram formed by `closedConvexNerveMap`, the subspace inclusion `⋃ i ∈ I, U i ↪
⋃ j ∈ J, W j`, and the realized nerve inclusion commutes up to homotopy. -/
theorem closedConvexNerve_functorial [DecidableEq ι] {I J : Finset ι} {U W : ι → Set V}
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (hW_closed : ∀ j ∈ J, IsClosed (W j)) (hW_conv : ∀ j ∈ J, Convex ℝ (W j))
    (hIJ : I ⊆ J) (hUW : ∀ i ∈ I, U i ⊆ W i) :
    ((finsetNerveComplexInclusion hIJ hUW).realizationMap.comp
        (closedConvexNerveMap I U hU_closed)).Homotopic
      ((closedConvexNerveMap J W hW_closed).comp (ContinuousMap.inclusion (Set.iUnion₂_subset
        fun i hi ↦ (hUW i hi).trans (Set.subset_biUnion_of_mem (hIJ hi))))) := by
  have : Finite (Face (finsetNerveComplex I U)) := (finite_faces_finsetNerveComplex I U).to_subtype
  have : Finite (Face (finsetNerveComplex J W)) := (finite_faces_finsetNerveComplex J W).to_subtype
  let ρU := closedConvexNerveMap I U hU_closed
  let ρW := closedConvexNerveMap J W hW_closed
  let φU := inverseNerveMap I U hU_conv
  let φW := inverseNerveMap J W hW_conv
  let inclXY := ContinuousMap.inclusion
    (Set.iUnion₂_subset fun i hi ↦ (hUW i hi).trans (Set.subset_biUnion_of_mem (hIJ hi)))
  let f := finsetNerveComplexInclusion hIJ hUW
  let inclNerve := f.realizationMap
  have hphi_comm : (inclXY.comp φU).Homotopic (φW.comp inclNerve) := by
    refine ⟨{
      toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (inclXY (φU p.2)).val +
          (p.1 : ℝ) • (φW (inclNerve p.2)).val, by
        let hU := barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)
        let hW := barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex J W)
        let z' := hU.symm p.2
        obtain ⟨τ₀, hτ₀⟩ := exists_dWeight_pos (finsetNerveComplex I U) z'
        obtain ⟨i₀, hi₀⟩ := (mem_finsetNerveComplex_iff.mp τ₀.property).1
        have hi₀I := (mem_vertices_finsetNerve_iff.mp i₀.property).1
        have hW_mem1 : (inclXY (φU p.2)).val ∈ W i₀.val := hUW i₀.val hi₀I
          (inverseNerveAmbient_mem_iInter_of_dWeight_pos I U hU_conv p.2 hτ₀ hi₀)
        have hzW : hW.symm (inclNerve p.2) =
            (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
              f).realizationMap z' := by
          apply hW.injective
          have h1 : hW (hW.symm (inclNerve p.2)) = inclNerve p.2 := hW.apply_symm_apply _
          have h2 : hU z' = p.2 := hU.apply_symm_apply _
          rw [h1, barycentricSubdivisionRealizationHomeomorph_apply,
            barycentricSubdivisionRealizationMap_comp_map f
              (finsetNerveComplexInclusion_injective hIJ hUW) z',
            ← barycentricSubdivisionRealizationHomeomorph_apply, h2]
        have hτ₀W : 0 < dWeight _ (hW.symm (inclNerve p.2))
            (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f τ₀) := by
          rw [hzW, dWeight_mapDomain_of_injective f (finsetNerveComplexInclusion_injective hIJ hUW)]
          exact hτ₀
        have hi₀W : f i₀ ∈
            (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f τ₀).val := by
          rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
          exact Finset.mem_image_of_mem f hi₀
        have hW_mem2 : (φW (inclNerve p.2)).val ∈ W i₀.val := by
          dsimp only [φW, f, inverseNerveMap]
          rw [← finsetNerveComplexInclusion_apply_val hIJ hUW i₀]
          exact inverseNerveAmbient_mem_iInter_of_dWeight_pos J W hW_conv (inclNerve p.2) hτ₀W hi₀W
        exact Set.mem_biUnion (hIJ hi₀I)
          (hW_conv i₀.val (hIJ hi₀I) hW_mem1 hW_mem2
              (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring))⟩
      continuous_toFun := by
        have ht : Continuous (fun p : unitInterval × Realization (finsetNerveComplex I U) ↦
            (p.1 : ℝ)) := continuous_subtypeVal.comp continuous_fst
        have ha : Continuous (fun p : unitInterval × Realization (finsetNerveComplex I U) ↦
            (inclXY (φU p.2) : V)) :=
          (continuous_subtypeVal.comp (inclXY.comp φU).continuous).comp continuous_snd
        have hb : Continuous (fun p : unitInterval × Realization (finsetNerveComplex I U) ↦
            (φW (inclNerve p.2) : V)) :=
          (continuous_subtypeVal.comp (φW.comp inclNerve).continuous).comp continuous_snd
        exact (((continuous_const.sub ht).smul ha).add (ht.smul hb)).subtype_mk _
      map_zero_left := fun _ ↦ Subtype.ext (by simp)
      map_one_left := fun _ ↦ Subtype.ext (by simp)
    }⟩
  have h1 : (inclNerve.comp ρU).Homotopic ((ρW.comp φW).comp (inclNerve.comp ρU)) := by
    simpa only [ContinuousMap.id_comp] using
      (rawHomotopyInverseRight J W hW_closed hW_conv).symm.comp
        (ContinuousMap.Homotopic.refl (inclNerve.comp ρU))
  have h2 : ((ρW.comp φW).comp (inclNerve.comp ρU)).Homotopic
      ((ρW.comp inclXY).comp (φU.comp ρU)) := by
    simpa only [ContinuousMap.comp_assoc] using (ContinuousMap.Homotopic.refl ρW).comp
      (hphi_comm.symm.comp (ContinuousMap.Homotopic.refl ρU))
  have h3 : ((ρW.comp inclXY).comp (φU.comp ρU)).Homotopic (ρW.comp inclXY) := by
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl (ρW.comp inclXY)).comp
      (rawHomotopyInverseLeft I U hU_closed hU_conv)
  exact (h1.trans h2).trans h3

end MainTheorems

end AbstractSimplicialComplex
