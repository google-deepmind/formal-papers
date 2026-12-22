/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.LameLocal

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.Topology.Sets.Opens

/-!
# Higher Elliptic Regularity on Flattened Model Domains for Sheared Navier--Lamé Systems

Proves the unified higher elliptic regularity theorem (`W^{1,2} → W^{m+2,2}`) for weak solutions
of the sheared Navier--Lamé system `IsModelLameWeakSol` on flattened model domains
`modelDomain d isHalf ⊓ W` (`ℝ^d` or `ℝ^d_+`, Dirichlet or Neumann boundary conditions):

1. **Base `H²` regularity on relatively compact subdomains** (`lame_model_h2_base`): shifts the
   origin to every point of `closure V ⊆ W`, invokes `local_h2_at_zero` on interior and boundary
   balls, pulls back along translations (`Wkp.compL`), and glues via `Wkp.exists_glue`.
2. **Higher `H^{m+2}` regularity by tangential-differentiation induction**
   (`lame_model_higher_regularity`): differentiates the PDE in every tangential direction, checks
   zero-trace preservation (`wkp_localize_zero_extend`, `w1p_tangential_deriv_mem_w1p0`) and
   tangential IBP (`modelDomain_tangential_ibp_local`), applies the induction hypothesis, and
   recovers the normal derivative via `normal_deriv_wkp`.

## Main declarations

* `TauCeti.PDE.lame_model_h2_base`
* `TauCeti.PDE.lame_model_higher_regularity`
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
open PaperLib.Analysis.PDE (lameShearCoeff lameShearCoeff_shift contDiff_lameShearCoeff)

namespace TauCeti.PDE

/-! ### Section 2: Translation Shift and Base `H²` Regularity on Compact Subdomains -/

section ModelH2Base

variable {d : ℕ}

private theorem model_weakSol_shift (hd : 0 < d) (isHalf isDir isHalf' isDir' : Bool)
    {μ lam r : ℝ} (z₀ : EuclideanSpace ℝ (Fin d))
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    (hballW : MapsTo (· + z₀) (ball (0 : EuclideanSpace ℝ (Fin d)) r)
      (W : Set (EuclideanSpace ℝ (Fin d))))
    (hmaps : MapsTo (· + z₀)
      ((modelDomain d isHalf' ⊓ ballOpens 0 r : Opens _) : Set (EuclideanSpace ℝ (Fin d)))
      ((modelDomain d isHalf ⊓ W : Opens _) : Set (EuclideanSpace ℝ (Fin d))))
    (hshift_cases :
      (isHalf' = false ∧ isDir' = true ∧
        MapsTo (· + z₀) (ball (0 : EuclideanSpace ℝ (Fin d)) r)
          (modelDomain d isHalf : Set (EuclideanSpace ℝ (Fin d)))) ∨
      (isHalf = true ∧ isHalf' = true ∧ isDir' = isDir ∧ verticalCoord z₀ = 0))
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 0)
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 1)
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ W))
    (hsol : IsModelLameWeakSol hd isHalf isDir μ lam ψ W f F u) :
    ∃ (f' : Fin d → Wkp volume (modelDomain d isHalf' ⊓ ballOpens 0 r) 2 0)
      (F' : Fin d → Fin d → Wkp volume (modelDomain d isHalf' ⊓ ballOpens 0 r) 2 1)
      (u' : SobolevH1Vec (modelDomain d isHalf' ⊓ ballOpens 0 r)),
      (∀ a, (W1p.value (u' a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict ((modelDomain d isHalf' ⊓ ballOpens 0 r : Opens _) : Set _)]
        fun y ↦ W1p.value (u a) (y + z₀)) ∧
      IsModelLameWeakSol hd isHalf' isDir' μ lam
        (fun y' ↦ ψ (y' + tangentialCoord z₀)) (ballOpens 0 r) f' F' u' := by
  let U' : Opens (EuclideanSpace ℝ (Fin d)) := modelDomain d isHalf' ⊓ ballOpens 0 r
  let H := modelDomain d isHalf
  let H' := modelDomain d isHalf'
  let U := H ⊓ W
  have hch_ex : ∃ (f' : Fin d → Wkp volume U' 2 0)
      (F' : Fin d → Fin d → Wkp volume U' 2 1)
      (u' : SobolevH1Vec U'),
      (∀ a, (Wkp.value 0 (f' a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U' : Set _)]
        fun y ↦ Wkp.value 0 (f a) (y + z₀)) ∧
      (∀ a α, (Wkp.value 1 (F' a α) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (U' : Set _)] fun y ↦ Wkp.value 1 (F a α) (y + z₀)) ∧
      (∀ b, (W1p.value (u' b) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (U' : Set _)] fun y ↦ W1p.value (u b) (y + z₀)) ∧
      (∀ b β, (w1pPartialDerivL β (u' b) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (U' : Set _)] fun y ↦ w1pPartialDerivL β (u b) (y + z₀)) := by
    let hch : Wkp.IsChangeOfVariables 1 U' U (· + z₀) 1 1 :=
      Wkp.IsChangeOfVariables.add_const z₀ hmaps
    let f' : Fin d → Wkp volume U' 2 0 :=
      fun a ↦ Wkp.compL (hch.mono (Nat.zero_le 1)) (f a)
    let F' : Fin d → Fin d → Wkp volume U' 2 1 :=
      fun a α ↦ Wkp.compL hch (F a α)
    let u' : SobolevH1Vec U' := WithLp.toLp 2 fun a ↦
      W1p.compL (· + z₀) ENNReal.ofNat_ne_top hch.differentiableOn hch.injOn hch.mapsTo
        hch.norm_fderiv_le hch.pos hch.le_abs_det (u a)
    refine ⟨f', F', u',
      fun a ↦ Wkp.value_compL_ae (hch.mono (Nat.zero_le 1)) (f a),
      fun a α ↦ Wkp.value_compL_ae hch (F a α),
      fun b ↦ W1p.value_compL_ae (· + z₀) ENNReal.ofNat_ne_top hch.differentiableOn hch.injOn
        hch.mapsTo hch.norm_fderiv_le hch.pos hch.le_abs_det (u b),
      fun b β ↦ ?_⟩
    have hgrad := W1p.gradient_compL_ae (· + z₀) ENNReal.ofNat_ne_top hch.differentiableOn
      hch.injOn hch.mapsTo hch.norm_fderiv_le hch.pos hch.le_abs_det (u b)
    have hfd_id : ∀ y : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (· + z₀) y = ContinuousLinearMap.id ℝ _ := fun y ↦ by
      simp [fderiv_add_const]
    filter_upwards [w1pPartialDerivL_apply_ae β (u' b), hgrad,
      hch.ae_comp (w1pPartialDerivL_apply_ae β (u b))] with y h1 h2 h3
    rw [h1]
    change ⟪W1p.gradient (W1p.compL (· + z₀) ENNReal.ofNat_ne_top hch.differentiableOn
      hch.injOn hch.mapsTo hch.norm_fderiv_le hch.pos hch.le_abs_det (u b)) y,
      EuclideanSpace.single β 1⟫_ℝ = _
    rw [h2, hfd_id y, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, h3]
  obtain ⟨f', F', u', hf'_val, hF'_val, hu'_val, hu'_deriv⟩ := hch_ex
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  refine ⟨f', F', u', hu'_val, (isModelLameWeakSol_iff ..).2 ⟨?_, ?_⟩⟩
  · intro hdir' χ hχ hχc hχB a
    rcases hshift_cases with ⟨hH'f, -, -⟩ | ⟨hHt, hH't, hDeq, hz0⟩
    · subst hH'f
      have hχs : (H' : Set _) ∩ tsupport χ ⊆ (U' : Set _) := fun x hx ↦ ⟨hx.1, hχB hx.2⟩
      obtain ⟨M, hM, hχM, hχgM⟩ := (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχc
      let w := W1p.localizeL (inf_le_left : U' ≤ H') χ hχ hM
        (fun _ _ ↦ hχM _) (fun _ _ ↦ hχgM _) hχs (u' a)
      refine ⟨w, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top w, ?_⟩
      filter_upwards [W1p.value_localizeL_ae (inf_le_left : U' ≤ H') hχ hM
        (fun _ _ ↦ hχM _) (fun _ _ ↦ hχgM _) hχs (u' a)] with x hx
      rw [hx]
      by_cases hxU : x ∈ (U' : Set _)
      · rw [indicator_of_mem hxU, indicator_of_mem hxU, smul_eq_mul]
      · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]
    · subst hHt; subst hH't
      have hdir : isDir = true := hDeq.symm.trans hdir'
      let χ' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ χ (x - z₀)
      have hχ' : ContDiff ℝ ∞ χ' := hχ.comp (contDiff_id.sub contDiff_const)
      have hχ'c : HasCompactSupport χ' := hχc.comp_homeomorph (Homeomorph.subRight z₀)
      have hχ'W : tsupport χ' ⊆ (W : Set _) := by
        change tsupport (χ ∘ Homeomorph.subRight z₀) ⊆ (W : Set _)
        rw [tsupport_comp_eq_preimage χ (Homeomorph.subRight z₀)]
        intro x hx
        simpa only [Homeomorph.subRight_apply, sub_add_cancel] using hballW (hχB hx)
      obtain ⟨w, hw0, hw_ae⟩ := ((isModelLameWeakSol_iff ..).1 hsol).1 hdir χ' hχ' hχ'c hχ'W a
      let tr : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
        AffineIsometryEquiv.constVAdd ℝ _ z₀
      have htr_apply : ∀ y, tr y = y + z₀ := fun y ↦ by
        simp [tr, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, add_comm]
      have hpreH : (H' : Set _) = tr ⁻¹' (H : Set _) := by
        ext y
        simp only [H', H, modelDomain_true, Set.mem_preimage,
          coe_euclideanUpperHalfSpaceOpens, mem_euclideanUpperHalfSpace, htr_apply,
          verticalCoord_add, hz0, add_zero]
      let w' := W1p.compAffineIsometryEquivL (p := 2) tr hpreH w
      refine ⟨w', W1p.compAffineIsometryEquivL_mem_w1p0Submodule tr hpreH hw0, ?_⟩
      have htr_eq : (tr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = (· + z₀) :=
        funext htr_apply
      have hmp : MeasurePreserving tr (volume.restrict (H' : Set _))
          (volume.restrict (H : Set _)) := by
        have h1 := (htr_eq ▸ measurePreserving_add_right volume z₀).restrict_preimage
          H.isOpen.measurableSet
        rwa [← hpreH] at h1
      have hu'_H : ∀ᵐ y ∂volume.restrict (H' : Set _),
          y ∈ (U' : Set _) → W1p.value (u' a) y = W1p.value (u a) (y + z₀) :=
        ae_restrict_of_ae ((ae_restrict_iff' U'.isOpen.measurableSet).1 (hu'_val a))
      filter_upwards [W1p.value_compAffineIsometryEquivL_ae tr hpreH w,
        hmp.quasiMeasurePreserving.ae hw_ae, hu'_H,
        ae_restrict_mem H'.isOpen.measurableSet] with y h1 h2 h3 hyH'
      rw [h1, h2, htr_apply]
      by_cases hyU' : y ∈ (U' : Set _)
      · rw [indicator_of_mem (hmaps hyU'), indicator_of_mem hyU', h3 hyU']
        simp only [χ', add_sub_cancel_right]
      · rw [indicator_of_notMem hyU']
        by_cases hyU : y + z₀ ∈ (U : Set _)
        · rw [indicator_of_mem hyU]
          have hyB : y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) r := fun hb ↦ hyU' ⟨hyH', hb⟩
          have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hyB (hχB h))
          simp [χ', hχ0]
        · rw [indicator_of_notMem hyU]
  · intro φ
    have hts_sub : ∀ a, tsupport (fun x ↦ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) (x - z₀)) ⊆
        (modelTestDomain d isHalf isDir W : Set _) := by
      intro a
      change tsupport ((φ a : EuclideanSpace ℝ (Fin d) → ℝ) ∘ Homeomorph.subRight z₀) ⊆ _
      rw [tsupport_comp_eq_preimage (φ a : _ → ℝ) (Homeomorph.subRight z₀)]
      intro x hx
      have hmem := (φ a).tsupport_subset hx
      rw [Homeomorph.subRight_apply] at hmem
      rcases hshift_cases with ⟨hH'f, hD't, hballH⟩ | ⟨hHt, hH't, hDeq, hz0⟩
      · subst hH'f; subst hD't
        simp only [modelTestDomain_true, modelDomain_false, top_inf_eq] at hmem
        have hW : x ∈ (W : Set _) := by simpa only [sub_add_cancel] using hballW hmem
        have hH : x ∈ (modelDomain d isHalf : Set _) := by
          simpa only [sub_add_cancel] using hballH hmem
        cases isDir with
        | true => exact ⟨hH, hW⟩
        | false => exact hW
      · subst hHt; subst hH't; subst hDeq
        cases isDir' with
        | false =>
          simpa only [modelTestDomain_false, sub_add_cancel] using hballW hmem
        | true =>
          simp only [modelTestDomain_true] at hmem ⊢
          refine ⟨?_, by simpa only [sub_add_cancel] using hballW hmem.2⟩
          have h1 : x - z₀ ∈ (modelDomain d true : Set _) := hmem.1
          simp only [modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
            mem_euclideanUpperHalfSpace] at h1 ⊢
          have hsub : verticalCoord x = verticalCoord (x - z₀) := by
            have := verticalCoord_add (x - z₀) z₀
            rw [sub_add_cancel, hz0, add_zero] at this
            exact this
          linarith
    let Φ : Fin d → 𝓓(modelTestDomain d isHalf isDir W, ℝ) := fun a ↦
      ⟨fun x ↦ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) (x - z₀),
        (φ a).contDiff.comp (contDiff_id.sub contDiff_const),
        (φ a).hasCompactSupport.comp_homeomorph (Homeomorph.subRight z₀),
        hts_sub a⟩
    have hΦ_fd : ∀ a x j, fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e j) =
        fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) (x - z₀) (e j) := fun a x j ↦ by
      change fderiv ℝ (fun y ↦ (φ a : _ → ℝ) (y + -z₀)) x (e j) = _
      rw [fderiv_comp_add_right (-z₀)]
      rfl
    have hpde := ((isModelLameWeakSol_iff ..).1 hsol).2 Φ
    have hmp_add : MeasurePreserving (· + z₀) volume volume := measurePreserving_add_right volume z₀
    have himg_sub : (· + z₀) '' (U' : Set _) ⊆ (U : Set _) := hmaps.image_subset
    have himg_meas : MeasurableSet ((· + z₀) '' (U' : Set _)) :=
      (measurableEmbedding_addRight z₀).measurableSet_image.2 U'.isOpen.measurableSet
    have hnot_img : ∀ x ∈ (U : Set _), x ∉ (· + z₀) '' (U' : Set _) →
        ∀ a, (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 ∧
          fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      intro x hxU hxnot a
      have hx_notU' : x - z₀ ∉ (U' : Set _) := fun h ↦ hxnot ⟨x - z₀, h, sub_add_cancel x z₀⟩
      have hx_notsupp : x - z₀ ∉ tsupport (φ a : EuclideanSpace ℝ (Fin d) → ℝ) := by
        intro hts
        have hmem := (φ a).tsupport_subset hts
        apply hx_notU'
        rcases hshift_cases with ⟨hH'f, hD't, -⟩ | ⟨hHt, hH't, hDeq, hz0⟩
        · subst hH'f; subst hD't
          simpa only [U', modelTestDomain_true, modelDomain_false, top_inf_eq] using hmem
        · subst hHt; subst hH't; subst hDeq
          have hxH : x ∈ (modelDomain d true : Set _) := hxU.1
          have hxH' : x - z₀ ∈ (modelDomain d true : Set _) := by
            simp only [modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
              mem_euclideanUpperHalfSpace] at hxH ⊢
            have := verticalCoord_add (x - z₀) z₀
            rw [sub_add_cancel, hz0, add_zero] at this
            linarith
          cases isDir' with
          | true => exact ⟨hxH', hmem.2⟩
          | false => exact ⟨hxH', hmem⟩
      refine ⟨by
        change (φ a : _ → ℝ) (x - z₀) = 0
        exact image_eq_zero_of_notMem_tsupport hx_notsupp, ?_⟩
      ext v
      change fderiv ℝ (fun y ↦ (φ a : _ → ℝ) (y + -z₀)) x v = 0
      rw [fderiv_comp_add_right (-z₀)]
      have h0 : fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) (x + -z₀) = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun h ↦ hx_notsupp (by simpa [sub_eq_add_neg] using tsupport_fderiv_subset ℝ h))
      simp [h0]
    have hL_eq : (∫ x in (U : Set _), ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd μ lam ψ x a α b β *
            fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
            w1pPartialDerivL β (u b) x) =
        ∫ y in (U' : Set _), ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd μ lam (fun y' ↦ ψ (y' + tangentialCoord z₀)) y a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) y (e α) *
            w1pPartialDerivL β (u' b) y := by
      have h1 : (∫ x in (U : Set _), ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            lameShearCoeff hd μ lam ψ x a α b β *
              fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
              w1pPartialDerivL β (u b) x) =
          ∫ x in (· + z₀) '' (U' : Set _), ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            lameShearCoeff hd μ lam ψ x a α b β *
              fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
              w1pPartialDerivL β (u b) x := by
        rw [← inter_eq_right.mpr himg_sub, ← setIntegral_indicator himg_meas]
        refine setIntegral_congr_fun U.isOpen.measurableSet fun x hxU ↦ ?_
        by_cases hxI : x ∈ (· + z₀) '' (U' : Set _)
        · rw [indicator_of_mem hxI]
        · rw [indicator_of_notMem hxI]
          exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun α _ ↦
            Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun β _ ↦ by
              rw [(hnot_img x hxU hxI a).2]; simp
      rw [h1, hmp_add.setIntegral_image_emb (measurableEmbedding_addRight z₀)]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun b ↦ ae_all_iff.2 fun β ↦ hu'_deriv b β] with y hdu
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      exact congrArg₂ (· * ·)
        (congrArg₂ (· * ·)
          (lameShearCoeff_shift hd μ lam ψ z₀ y a α b β).symm
          (by rw [hΦ_fd, add_sub_cancel_right]))
        (hdu b β).symm
    have hR_eq : (∫ x in (U : Set _),
          (∑ a : Fin d, Wkp.value 0 (f a) x * (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
            ∑ a : Fin d, ∑ α : Fin d, Wkp.value 1 (F a α) x *
              fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α))) =
        ∫ y in (U' : Set _),
          (∑ a : Fin d, Wkp.value 0 (f' a) y * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) y +
            ∑ a : Fin d, ∑ α : Fin d, Wkp.value 1 (F' a α) y *
              fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) y (e α)) := by
      have h1 : (∫ x in (U : Set _),
            (∑ a : Fin d, Wkp.value 0 (f a) x * (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
              ∑ a : Fin d, ∑ α : Fin d, Wkp.value 1 (F a α) x *
                fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α))) =
          ∫ x in (· + z₀) '' (U' : Set _),
            (∑ a : Fin d, Wkp.value 0 (f a) x * (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
              ∑ a : Fin d, ∑ α : Fin d, Wkp.value 1 (F a α) x *
                fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) := by
        rw [← inter_eq_right.mpr himg_sub, ← setIntegral_indicator himg_meas]
        refine setIntegral_congr_fun U.isOpen.measurableSet fun x hxU ↦ ?_
        by_cases hxI : x ∈ (· + z₀) '' (U' : Set _)
        · rw [indicator_of_mem hxI]
        · rw [indicator_of_notMem hxI]
          have hs1 : (∑ a : Fin d, Wkp.value 0 (f a) x *
              (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by rw [(hnot_img x hxU hxI a).1, mul_zero]
          have hs2 : (∑ a : Fin d, ∑ α : Fin d, Wkp.value 1 (F a α) x *
              fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun α _ ↦ by
              rw [(hnot_img x hxU hxI a).2]; simp
          rw [hs1, hs2, add_zero]
      rw [h1, hmp_add.setIntegral_image_emb (measurableEmbedding_addRight z₀)]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 hf'_val, ae_all_iff.2 fun a ↦ ae_all_iff.2 (hF'_val a)]
        with y hf' hF'
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact congrArg₂ (· * ·) (hf' a).symm (by
          change (φ a : EuclideanSpace ℝ (Fin d) → ℝ) (y + z₀ - z₀) = _
          rw [add_sub_cancel_right])
      · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
        exact congrArg₂ (· * ·) (hF' a α).symm (by rw [hΦ_fd, add_sub_cancel_right])
    exact hL_eq.symm.trans (hpde.trans hR_eq)

/-- **Base `H²` regularity on relatively compact subdomains** of `modelDomain d isHalf ⊓ W`:
shifts the origin to every point of `closure V ⊆ W`, applies `local_h2_at_zero`, pulls back via
`Wkp.compL`, and glues via `Wkp.exists_glue`. -/
theorem lame_model_h2_base (hd : 2 ≤ d) (isHalf isDir : Bool) {μ lam : ℝ}
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (2 : ℕ) ψ)
    {W V : Opens (EuclideanSpace ℝ (Fin d))}
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin d)))))
    (hVW : closure (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W : Set (EuclideanSpace ℝ (Fin d))))
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 0)
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 1)
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ W))
    (hsol : IsModelLameWeakSol (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) isHalf isDir μ lam ψ
      W f F u) :
    ∀ a : Fin d, ∃ Ua : Wkp volume (modelDomain d isHalf ⊓ V) 2 2,
      Wkp.value 2 Ua = W1p.value (W1p.restrictL
        (inf_le_inf_left _ (subset_closure.trans hVW)) (u a)) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  let H := modelDomain d isHalf
  let hleV : H ⊓ V ≤ H ⊓ W := inf_le_inf_left _ (subset_closure.trans hVW)
  have hpoint : ∀ z₀ ∈ closure (V : Set (EuclideanSpace ℝ (Fin d))),
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ a : Fin d, ∃ Ua : Wkp volume (H ⊓ V ⊓ ballOpens z₀ r₀) 2 2,
          (Wkp.value 2 Ua : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
            volume.restrict ((H ⊓ V ⊓ ballOpens z₀ r₀ : Opens _) : Set _)]
            W1p.value (W1p.restrictL hleV (u a)) := by
    intro z₀ hz₀
    have hz₀W : z₀ ∈ (W : Set (EuclideanSpace ℝ (Fin d))) := hVW hz₀
    obtain ⟨R₀, hR₀, hballR₀⟩ := Metric.isOpen_iff.1 W.isOpen z₀ hz₀W
    by_cases hH_in : z₀ ∈ (H : Set (EuclideanSpace ℝ (Fin d)))
    · obtain ⟨R₁, hR₁, hballR₁⟩ := Metric.isOpen_iff.1 H.isOpen z₀ hH_in
      let R := min R₀ R₁
      have hR : 0 < R := lt_min hR₀ hR₁
      have hR_le0 : R ≤ R₀ := min_le_left R₀ R₁
      have hR_le1 : R ≤ R₁ := min_le_right R₀ R₁
      have hballW : MapsTo (· + z₀) (ball 0 R) (W : Set _) := fun y hy ↦ by
        refine hballR₀ ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact (mem_ball_zero_iff.1 hy).trans_le hR_le0
      have hballH : MapsTo (· + z₀) (ball 0 R) (H : Set _) := fun y hy ↦ by
        refine hballR₁ ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact (mem_ball_zero_iff.1 hy).trans_le hR_le1
      have hmaps : MapsTo (· + z₀)
          ((modelDomain d false ⊓ ballOpens 0 R : Opens _) : Set (EuclideanSpace ℝ (Fin d)))
          ((H ⊓ W : Opens _) : Set (EuclideanSpace ℝ (Fin d))) :=
        fun y hy ↦ ⟨hballH hy.2, hballW hy.2⟩
      obtain ⟨f', F', u', hu'_val, hsol'⟩ := model_weakSol_shift hd0 isHalf isDir false true z₀
        hballW hmaps (Or.inl ⟨rfl, rfl, hballH⟩) f F u hsol
      have hψ' : ContDiff ℝ (2 : ℕ) (fun y' ↦ ψ (y' + tangentialCoord z₀)) :=
        hψ.comp (contDiff_id.add contDiff_const)
      obtain ⟨r₀, hr₀, hr₀R, hUa⟩ := local_h2_at_zero hd false true hμ hbulk hR hψ' f' F' u' hsol'
      refine ⟨r₀, hr₀, fun a ↦ ?_⟩
      obtain ⟨Ua, hUa_eq⟩ := hUa a
      let P : Opens (EuclideanSpace ℝ (Fin d)) := H ⊓ V ⊓ ballOpens z₀ r₀
      have hmaps_back : MapsTo (· + -z₀) (P : Set (EuclideanSpace ℝ (Fin d)))
          ((modelDomain d false ⊓ ballOpens 0 r₀ : Opens _) : Set (EuclideanSpace ℝ (Fin d))) := by
        intro x hx
        refine ⟨trivial, ?_⟩
        rw [coe_ballOpens, Metric.mem_ball, dist_zero_right]
        have hxB : dist x z₀ < r₀ := Metric.mem_ball.1 hx.2
        rwa [dist_eq_norm, sub_eq_add_neg] at hxB
      have hch_back : Wkp.IsChangeOfVariables 2 P (modelDomain d false ⊓ ballOpens 0 r₀)
          (· + -z₀) 1 1 := Wkp.IsChangeOfVariables.add_const (-z₀) hmaps_back
      refine ⟨Wkp.compL hch_back Ua, ?_⟩
      have hle_ball : modelDomain d false ⊓ ballOpens 0 r₀ ≤
          modelDomain d false ⊓ ballOpens 0 R :=
        inf_le_inf_left _ (Metric.ball_subset_ball hr₀R : ballOpens 0 r₀ ≤ ballOpens 0 R)
      have hres_ae := W1p.value_restrictL_ae hle_ball (u' a)
      have hres_u := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (inf_le_left : P ≤ H ⊓ V))
        (W1p.value_restrictL_ae hleV (u a))
      filter_upwards [Wkp.value_compL_ae hch_back Ua,
        hch_back.ae_comp (hUa_eq ▸ hres_ae),
        hch_back.ae_comp (ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr hle_ball) (hu'_val a)),
        hres_u] with x h1 h2 h3 h4
      rw [h1, h2, h3, neg_add_cancel_right, h4]
    · cases isHalf with
      | false => exact absurd trivial hH_in
      | true =>
        have hz₀_le : verticalCoord z₀ ≤ 0 := by
          simp only [H, modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
            mem_euclideanUpperHalfSpace, not_lt] at hH_in
          exact hH_in
        rcases lt_or_eq_of_le hz₀_le with hz₀_lt | hz₀_eq
        · let r₀ := -verticalCoord z₀ / 2
          have hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith
          refine ⟨r₀, hr₀, fun a ↦ ⟨0, ?_⟩⟩
          have hempty : ((H ⊓ V ⊓ ballOpens z₀ r₀ : Opens (EuclideanSpace ℝ (Fin d))) :
              Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
            ext x; simp only [mem_empty_iff_false, iff_false]
            intro hx
            have hxH : 0 < verticalCoord x := by
              simpa only [H, modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
                mem_euclideanUpperHalfSpace] using hx.1.1
            have hxB : ‖x - z₀‖ < r₀ := by
              have h := hx.2
              rw [coe_ballOpens, Metric.mem_ball, dist_eq_norm] at h
              exact h
            have hv : |verticalCoord x - verticalCoord z₀| ≤ ‖x - z₀‖ := by
              rw [verticalCoord_apply_of_pos hd0, verticalCoord_apply_of_pos hd0]
              simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
                PiLp.norm_apply_le (x - z₀) ⟨d - 1, Nat.sub_lt hd0 zero_lt_one⟩
            have h1 := (abs_lt.1 (hv.trans_lt hxB)).2
            dsimp only [r₀] at h1
            linarith
          exact (ae_restrict_mem (H ⊓ V ⊓ ballOpens z₀ r₀).isOpen.measurableSet).mono
            fun x hx ↦ (hempty.subset hx).elim
        · have hballW : MapsTo (· + z₀) (ball 0 R₀) (W : Set _) := fun y hy ↦ by
            refine hballR₀ ?_
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
            exact mem_ball_zero_iff.1 hy
          have hmaps : MapsTo (· + z₀)
              ((modelDomain d true ⊓ ballOpens 0 R₀ : Opens _) : Set (EuclideanSpace ℝ (Fin d)))
              ((H ⊓ W : Opens _) : Set (EuclideanSpace ℝ (Fin d))) := fun y hy ↦ by
            refine ⟨?_, hballW hy.2⟩
            have hyH : 0 < verticalCoord y := by
              simpa only [modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
                mem_euclideanUpperHalfSpace] using hy.1
            simp only [H, modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
              mem_euclideanUpperHalfSpace, verticalCoord_add, hz₀_eq, add_zero]
            exact hyH
          obtain ⟨f', F', u', hu'_val, hsol'⟩ := model_weakSol_shift hd0 true isDir true isDir z₀
            hballW hmaps (Or.inr ⟨rfl, rfl, rfl, hz₀_eq⟩) f F u hsol
          have hψ' : ContDiff ℝ (2 : ℕ) (fun y' ↦ ψ (y' + tangentialCoord z₀)) :=
            hψ.comp (contDiff_id.add contDiff_const)
          obtain ⟨r₀, hr₀, hr₀R, hUa⟩ :=
            local_h2_at_zero hd true isDir hμ hbulk hR₀ hψ' f' F' u' hsol'
          refine ⟨r₀, hr₀, fun a ↦ ?_⟩
          obtain ⟨Ua, hUa_eq⟩ := hUa a
          let P : Opens (EuclideanSpace ℝ (Fin d)) := H ⊓ V ⊓ ballOpens z₀ r₀
          have hmaps_back : MapsTo (· + -z₀) (P : Set (EuclideanSpace ℝ (Fin d)))
              ((modelDomain d true ⊓ ballOpens 0 r₀ : Opens _) : Set (EuclideanSpace ℝ (Fin d))) :=
            fun x hx ↦ by
            refine ⟨?_, ?_⟩
            · have hxH : 0 < verticalCoord x := by
                simpa only [H, modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
                  mem_euclideanUpperHalfSpace] using hx.1.1
              simp only [modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
                mem_euclideanUpperHalfSpace]
              have hsub : verticalCoord (x + -z₀) = verticalCoord x := by
                have := verticalCoord_add (x + -z₀) z₀
                rw [neg_add_cancel_right, hz₀_eq, add_zero] at this
                exact this.symm
              rw [hsub]; exact hxH
            · rw [coe_ballOpens, Metric.mem_ball, dist_zero_right]
              have hxB : dist x z₀ < r₀ := Metric.mem_ball.1 hx.2
              rwa [dist_eq_norm, sub_eq_add_neg] at hxB
          have hch_back : Wkp.IsChangeOfVariables 2 P (modelDomain d true ⊓ ballOpens 0 r₀)
              (· + -z₀) 1 1 := Wkp.IsChangeOfVariables.add_const (-z₀) hmaps_back
          refine ⟨Wkp.compL hch_back Ua, ?_⟩
          have hle_ball : modelDomain d true ⊓ ballOpens 0 r₀ ≤
              modelDomain d true ⊓ ballOpens 0 R₀ :=
            inf_le_inf_left _ (Metric.ball_subset_ball hr₀R : ballOpens 0 r₀ ≤ ballOpens 0 R₀)
          have hres_ae := W1p.value_restrictL_ae hle_ball (u' a)
          have hres_u := ae_restrict_of_ae_restrict_of_subset
            (SetLike.coe_subset_coe.mpr (inf_le_left : P ≤ H ⊓ V))
            (W1p.value_restrictL_ae hleV (u a))
          filter_upwards [Wkp.value_compL_ae hch_back Ua,
            hch_back.ae_comp (hUa_eq ▸ hres_ae),
            hch_back.ae_comp (ae_restrict_of_ae_restrict_of_subset
              (SetLike.coe_subset_coe.mpr hle_ball) (hu'_val a)),
            hres_u] with x h1 h2 h3 h4
          rw [h1, h2, h3, neg_add_cancel_right, h4]
  choose rad hrad_pos hrad_lift using hpoint
  have hcov_ball : closure (V : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ (z₀ : closure (V : Set (EuclideanSpace ℝ (Fin d)))), ball z₀.val (rad z₀.val z₀.property) :=
    fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hrad_pos z hz)⟩
  obtain ⟨s, hs⟩ := hV.elim_finite_subcover
    (fun z₀ : closure (V : Set (EuclideanSpace ℝ (Fin d))) ↦ ball z₀.val (rad z₀.val z₀.property))
    (fun _ ↦ isOpen_ball) hcov_ball
  intro a
  let P : s → Opens (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ H ⊓ V ⊓ ballOpens i.val.val (rad i.val.val i.val.property)
  have hleP : ∀ i : s, P i ≤ H ⊓ V := fun _ ↦ inf_le_left
  have hcovP : H ⊓ V ≤ ⨆ i : s, P i := by
    rw [Opens.le_iSup_iff_subset_iUnion]
    intro x hx
    have hxcl : x ∈ closure (V : Set _) := subset_closure hx.2
    obtain ⟨z₀, hz₀s, hxB⟩ := mem_iUnion₂.1 (hs hxcl)
    exact mem_iUnion.2 ⟨⟨z₀, hz₀s⟩, ⟨hx, hxB⟩⟩
  choose w hw using fun i : s ↦ hrad_lift i.val.val i.val.property a
  obtain ⟨U, hU_ae, -, -⟩ := Wkp.exists_glue hleP hcovP 2 w hw
  exact ⟨U, Lp.ext hU_ae⟩

end ModelH2Base

/-! ### Section 3: Tangential-Differentiation Induction (`H^{m+2}` Regularity) -/

section HigherRegularity

variable {d : ℕ}

private theorem model_weakSol_restrict {m : ℕ} (hd : 0 < d) (isHalf isDir : Bool) {μ lam : ℝ}
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {W W' : Opens (EuclideanSpace ℝ (Fin d))} (hW'W : W' ≤ W)
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 m)
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 (m + 1))
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ W))
    (hsol : IsModelLameWeakSol hd isHalf isDir μ lam ψ W f F u) :
    let hle : modelDomain d isHalf ⊓ W' ≤ modelDomain d isHalf ⊓ W := inf_le_inf_left _ hW'W
    IsModelLameWeakSol hd isHalf isDir μ lam ψ W'
      (fun a ↦ Wkp.restrictL hle m (f a))
      (fun a α ↦ Wkp.restrictL hle (m + 1) (F a α))
      (WithLp.toLp 2 fun a ↦ W1p.restrictL hle (u a)) := by
  intro hle
  let H := modelDomain d isHalf
  let U := H ⊓ W
  let U' := H ⊓ W'
  refine (isModelLameWeakSol_iff ..).2 ⟨?_, ?_⟩
  · intro hdir χ hχ hχc hχW' a
    obtain ⟨w, hw0, hw_ae⟩ := ((isModelLameWeakSol_iff ..).1 hsol).1 hdir χ hχ hχc
      (hχW'.trans hW'W) a
    refine ⟨w, hw0, ?_⟩
    have hu_res : ∀ᵐ x ∂volume.restrict (H : Set _),
        x ∈ (U' : Set _) → W1p.value (W1p.restrictL hle (u a)) x = W1p.value (u a) x :=
      ae_restrict_of_ae ((ae_restrict_iff' U'.isOpen.measurableSet).1
        (W1p.value_restrictL_ae hle (u a)))
    filter_upwards [hw_ae, hu_res, ae_restrict_mem H.isOpen.measurableSet] with x hx1 hx2 hxH
    rw [hx1]
    by_cases hxU' : x ∈ (U' : Set _)
    · rw [indicator_of_mem (hle hxU'), indicator_of_mem hxU', hx2 hxU']
    · rw [indicator_of_notMem hxU']
      by_cases hxU : x ∈ (U : Set _)
      · rw [indicator_of_mem hxU]
        have hxnotW' : x ∉ (W' : Set _) := fun hW' ↦ hxU' ⟨hxH, hW'⟩
        have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxnotW' (hχW' h))
        rw [hχ0, zero_mul]
      · rw [indicator_of_notMem hxU]
  · intro φ
    have htest_le : modelTestDomain d isHalf isDir W' ≤ modelTestDomain d isHalf isDir W := by
      cases isDir with
      | true => exact hle
      | false => exact hW'W
    let Φ : Fin d → 𝓓(modelTestDomain d isHalf isDir W, ℝ) :=
      fun a ↦ testFunctionMono htest_le (φ a)
    have hpde := ((isModelLameWeakSol_iff ..).1 hsol).2 Φ
    let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
    let u' : SobolevH1Vec U' := WithLp.toLp 2 fun a ↦ W1p.restrictL hle (u a)
    have hnot_supp : ∀ x ∈ (U : Set _), x ∉ (U' : Set _) → ∀ a,
        (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 ∧
        fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      intro x hxU hxnot a
      have hxnotW' : x ∉ (W' : Set _) := fun hW' ↦ hxnot ⟨hxU.1, hW'⟩
      have hxnotT : x ∉ tsupport (φ a : EuclideanSpace ℝ (Fin d) → ℝ) := fun h ↦ by
        have hm := (φ a).tsupport_subset h
        cases isDir with
        | true => exact hxnotW' hm.2
        | false => exact hxnotW' hm
      refine ⟨image_eq_zero_of_notMem_tsupport hxnotT,
        image_eq_zero_of_notMem_tsupport (fun h ↦ hxnotT (tsupport_fderiv_subset ℝ h))⟩
    have hUU' : (U : Set (EuclideanSpace ℝ (Fin d))) ∩ (U' : Set _) = (U' : Set _) :=
      inter_eq_right.mpr (SetLike.coe_subset_coe.mpr hle)
    have hL : (∫ x in (U : Set _), ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd μ lam ψ x a α b β *
            fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
            w1pPartialDerivL β (u b) x) =
        ∫ x in (U' : Set _), ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd μ lam ψ x a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
            w1pPartialDerivL β (u' b) x := by
      have hdu_res : ∀ b β, ∀ᵐ x ∂volume.restrict (U : Set _),
          x ∈ (U' : Set _) → w1pPartialDerivL β (u b) x = w1pPartialDerivL β (u' b) x := by
        intro b β
        refine ae_restrict_of_ae ((ae_restrict_iff' U'.isOpen.measurableSet).1 ?_)
        filter_upwards [w1pPartialDerivL_apply_ae β (u' b),
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle)
            (w1pPartialDerivL_apply_ae β (u b)),
          W1p.gradient_restrictL_ae hle (u b)] with x h1 h2 h3
        rw [h1, h2, h3]
      have hcongr : (fun x ↦ ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
            lameShearCoeff hd μ lam ψ x a α b β *
              fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
              w1pPartialDerivL β (u b) x) =ᵐ[volume.restrict (U : Set _)]
          (U' : Set (EuclideanSpace ℝ (Fin d))).indicator fun x ↦
            ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
              lameShearCoeff hd μ lam ψ x a α b β *
                fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
                w1pPartialDerivL β (u' b) x := by
        filter_upwards [ae_all_iff.2 fun b ↦ ae_all_iff.2 fun β ↦ hdu_res b β,
          ae_restrict_mem U.isOpen.measurableSet] with x hdu hxU
        by_cases hxU' : x ∈ (U' : Set _)
        · rw [indicator_of_mem hxU']
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦
            Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          rw [hdu b β hxU']; rfl
        · rw [indicator_of_notMem hxU']
          exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun α _ ↦
            Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun β _ ↦ by
              rw [(hnot_supp x hxU hxU' a).2]; simp
      rw [integral_congr_ae hcongr, setIntegral_indicator U'.isOpen.measurableSet, hUU']
    have hR : (∫ x in (U : Set _),
          (∑ a : Fin d, Wkp.value m (f a) x * (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
            ∑ a : Fin d, ∑ α : Fin d, Wkp.value (m + 1) (F a α) x *
              fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α))) =
        ∫ x in (U' : Set _),
          (∑ a : Fin d, Wkp.value m (Wkp.restrictL hle m (f a)) x *
              (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
            ∑ a : Fin d, ∑ α : Fin d,
              Wkp.value (m + 1) (Wkp.restrictL hle (m + 1) (F a α)) x *
                fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) := by
      have hf_res : ∀ a, ∀ᵐ x ∂volume.restrict (U : Set _),
          x ∈ (U' : Set _) → Wkp.value m (f a) x =
            Wkp.value m (Wkp.restrictL hle m (f a)) x := fun a ↦
        ae_restrict_of_ae ((ae_restrict_iff' U'.isOpen.measurableSet).1
          (Wkp.value_restrictL_ae hle m (f a)).symm)
      have hF_res : ∀ a α, ∀ᵐ x ∂volume.restrict (U : Set _),
          x ∈ (U' : Set _) → Wkp.value (m + 1) (F a α) x =
            Wkp.value (m + 1) (Wkp.restrictL hle (m + 1) (F a α)) x := fun a α ↦
        ae_restrict_of_ae ((ae_restrict_iff' U'.isOpen.measurableSet).1
          (Wkp.value_restrictL_ae hle (m + 1) (F a α)).symm)
      have hcongr : (fun x ↦
            ∑ a : Fin d, Wkp.value m (f a) x * (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
            ∑ a : Fin d, ∑ α : Fin d, Wkp.value (m + 1) (F a α) x *
              fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) =ᵐ[volume.restrict (U : Set _)]
          (U' : Set (EuclideanSpace ℝ (Fin d))).indicator fun x ↦
            ∑ a : Fin d, Wkp.value m (Wkp.restrictL hle m (f a)) x *
              (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
            ∑ a : Fin d, ∑ α : Fin d,
              Wkp.value (m + 1) (Wkp.restrictL hle (m + 1) (F a α)) x *
                fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) := by
        filter_upwards [ae_all_iff.2 hf_res,
          ae_all_iff.2 fun a ↦ ae_all_iff.2 fun α ↦ hF_res a α,
          ae_restrict_mem U.isOpen.measurableSet] with x hfr hFr hxU
        by_cases hxU' : x ∈ (U' : Set _)
        · rw [indicator_of_mem hxU']
          congr 1
          · refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hfr a hxU']; rfl
          · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
            rw [hFr a α hxU']; rfl
        · rw [indicator_of_notMem hxU']
          have h1 : (∑ a : Fin d, Wkp.value m (f a) x *
              (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by rw [(hnot_supp x hxU hxU' a).1, mul_zero]
          have h2 : (∑ a : Fin d, ∑ α : Fin d, Wkp.value (m + 1) (F a α) x *
              fderiv ℝ (Φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun α _ ↦ by
              rw [(hnot_supp x hxU hxU' a).2]; simp
          rw [h1, h2, add_zero]
      rw [integral_congr_ae hcongr, setIntegral_indicator U'.isOpen.measurableSet, hUU']
    rw [← hL, ← hR]; exact hpde

private theorem testFn_neg_lineDeriv_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) (v x : EuclideanSpace ℝ (Fin d)) :
    ((-(TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) x =
      -fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v := by
  change -((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) x = _
  rw [TestFunction.lineDerivCLM_apply_of_le le_top]
  rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]

private theorem testFn_neg_lineDeriv_fderiv {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) (v w x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ ((-(TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) :
        EuclideanSpace ℝ (Fin d) → ℝ) x w =
      -fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y w) x v := by
  have h1 : ((-(TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) :
        EuclideanSpace ℝ (Fin d) → ℝ) =
      fun y ↦ -fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y v :=
    funext (testFn_neg_lineDeriv_eq φ v)
  rw [h1, fderiv_fun_neg, neg_apply]
  congr 1
  have hcd : ContDiffAt ℝ 2 (φ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    (φ.contDiff.of_le (by simp)).contDiffAt
  have hd1 : DifferentiableAt ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x :=
    ((φ.contDiff.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp)) x
  have hcomp_v : fderiv ℝ (fun y ↦ fderiv ℝ (φ : _ → ℝ) y v) x w =
      fderiv ℝ (fderiv ℝ (φ : _ → ℝ)) x w v := by
    have h := (hd1.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv
    rw [h]; simp
  have hcomp_w : fderiv ℝ (fun y ↦ fderiv ℝ (φ : _ → ℝ) y w) x v =
      fderiv ℝ (fderiv ℝ (φ : _ → ℝ)) x v w := by
    have h := (hd1.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
    rw [h]; simp
  rw [hcomp_v, hcomp_w]
  exact hcd.isSymmSndFDerivAt (by simp) w v

private theorem model_tangential_ibp_coeff_w1p {m : ℕ} (isHalf : Bool)
    {W' : Opens (EuclideanSpace ℝ (Fin d))}
    (hW' : IsCompact (closure (W' : Set (EuclideanSpace ℝ (Fin d)))))
    {p β : Fin d} {A_c : EuclideanSpace ℝ (Fin d) → ℝ} (hA_c : ContDiff ℝ (m + 2 : ℕ) A_c)
    {u du : W1p volume (modelDomain d isHalf ⊓ W') 2}
    (hdu_eq : W1p.value du = w1pPartialDerivL p u)
    (du_wkp : Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 1))
    (hdu_val : Wkp.value (m + 1) du_wkp = w1pPartialDerivL β u)
    (dAu : Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 1))
    (hdAu : (Wkp.value (m + 1) dAu : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict ((modelDomain d isHalf ⊓ W' : Opens _) : Set _)]
      fun x ↦ fderiv ℝ A_c x (EuclideanSpace.single p 1) * Wkp.value (m + 1) du_wkp x) :
    ∃ wA1 : W1p volume (modelDomain d isHalf ⊓ W') 2,
      ((W1p.value wA1 : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((modelDomain d isHalf ⊓ W' : Opens _) : Set _)]
        fun x ↦ A_c x * w1pPartialDerivL β u x) ∧
      ((w1pPartialDerivL p wA1 : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((modelDomain d isHalf ⊓ W' : Opens _) : Set _)]
        fun x ↦ A_c x * w1pPartialDerivL β du x + Wkp.value (m + 1) dAu x) := by
  let U : Opens (EuclideanSpace ℝ (Fin d)) := modelDomain d isHalf ⊓ W'
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  have hU_comp : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    hW'.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
  obtain ⟨wA, hwA⟩ := exists_wkp_value_ae_eq_mul_of_contDiff_nat hU_comp 1
    (hA_c.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2)))
    (wkpCastLEL (show 1 ≤ m + 1 by omega) du_wkp)
  have hwA_val : (W1p.value (Wkp.firstOrder 0 wA) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (U : Set _)] fun x ↦ A_c x * w1pPartialDerivL β u x := by
    rw [Wkp.value_firstOrder]
    filter_upwards [hwA] with x hx
    rw [hx, value_wkpCastLEL, hdu_val]
  refine ⟨Wkp.firstOrder 0 wA, hwA_val, ?_⟩
  have hdu_comm : HasWeakLineDerivOn volume U (w1pPartialDerivL β u)
      (w1pPartialDerivL β du) (e p) := by
    have h1 := (W1p.hasWeakFDerivOn du).hasWeakLineDerivOn (e β)
    have h2 : (W1p.value du : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U : Set _)]
        fun x ↦ ⟪W1p.gradient u x, e p⟫_ℝ := by
      rw [hdu_eq]; exact w1pPartialDerivL_apply_ae p u
    have hcomm := W1p.hasWeakLineDerivOn_inner_gradient_comm (h1.congr_ae h2)
    refine (hcomm.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [w1pPartialDerivL_apply_ae β u] with x hx; exact hx.symm
    · filter_upwards [w1pPartialDerivL_apply_ae β du] with x hx
      rw [hx, innerSL_apply_apply]
  have hleib := hdu_comm.contDiffOn_smul_of_ne_zero
    (hA_c.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))).contDiffOn one_ne_zero
  have hbase :=
    ((W1p.hasWeakFDerivOn (Wkp.firstOrder 0 wA)).hasWeakLineDerivOn (e p)).congr_ae hwA_val
  filter_upwards [w1pPartialDerivL_apply_ae p (Wkp.firstOrder 0 wA), hbase.ae_eq hleib, hdAu]
    with x hp' heq hda
  rw [hp', ← innerSL_apply_apply, heq, hda, hdu_val, smul_eq_mul, smul_eq_mul]

private theorem model_tangential_ibp_coeff {m : ℕ} (hd : 0 < d) (isHalf : Bool)
    {W' : Opens (EuclideanSpace ℝ (Fin d))}
    (hW' : IsCompact (closure (W' : Set (EuclideanSpace ℝ (Fin d)))))
    {p β : Fin d} (hp : IsTangentialDir hd isHalf p)
    {A_c : EuclideanSpace ℝ (Fin d) → ℝ} (hA_c : ContDiff ℝ (m + 2 : ℕ) A_c)
    {u du : W1p volume (modelDomain d isHalf ⊓ W') 2}
    (hdu_eq : W1p.value du = w1pPartialDerivL p u)
    (du_wkp : Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 1))
    (hdu_val : Wkp.value (m + 1) du_wkp = w1pPartialDerivL β u)
    (dAu : Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 1))
    (hdAu : (Wkp.value (m + 1) dAu : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict ((modelDomain d isHalf ⊓ W' : Opens _) : Set _)]
      fun x ↦ fderiv ℝ A_c x (EuclideanSpace.single p 1) * Wkp.value (m + 1) du_wkp x)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχW' : tsupport χ ⊆ (W' : Set (EuclideanSpace ℝ (Fin d)))) :
    -(∫ x in ((modelDomain d isHalf ⊓ W' : Opens _) : Set _),
        A_c x * fderiv ℝ χ x (EuclideanSpace.single p 1) * w1pPartialDerivL β u x) =
      (∫ x in ((modelDomain d isHalf ⊓ W' : Opens _) : Set _),
        A_c x * χ x * w1pPartialDerivL β du x) +
      ∫ x in ((modelDomain d isHalf ⊓ W' : Opens _) : Set _),
        Wkp.value (m + 1) dAu x * χ x := by
  let U : Opens (EuclideanSpace ℝ (Fin d)) := modelDomain d isHalf ⊓ W'
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  obtain ⟨wA1, hwA_val, hwA_dp⟩ :=
    model_tangential_ibp_coeff_w1p isHalf hW' hA_c hdu_eq du_wkp hdu_val dAu hdAu
  have hibp := modelDomain_tangential_ibp_local hd isHalf W' hp χ hχ hχc hχW' wA1
  have h1 : Integrable (fun x ↦ fderiv ℝ χ x (e p) * W1p.value wA1 x)
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hc : Continuous (fun x ↦ fderiv ℝ χ x (e p)) :=
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport (p := 2) (μ := volume)
      (hχc.fderiv_apply (𝕜 := ℝ) (e p))).restrict (U : Set (EuclideanSpace ℝ (Fin d)))
      |>.integrable_mul (Lp.memLp (W1p.value wA1))
  have h2 : Integrable (fun x ↦ χ x * w1pPartialDerivL p wA1 x)
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hχ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hχc).restrict
      (U : Set (EuclideanSpace ℝ (Fin d))) |>.integrable_mul (Lp.memLp (w1pPartialDerivL p wA1))
  rw [integral_add h1 h2] at hibp
  have hL1 : (∫ x in (U : Set _), A_c x * fderiv ℝ χ x (e p) * w1pPartialDerivL β u x) =
      ∫ x in (U : Set _), fderiv ℝ χ x (e p) * W1p.value wA1 x := by
    refine integral_congr_ae ?_
    filter_upwards [hwA_val] with x hx
    rw [hx]; ring
  have hR1 : (∫ x in (U : Set _), χ x * w1pPartialDerivL p wA1 x) =
      (∫ x in (U : Set _), A_c x * χ x * w1pPartialDerivL β du x) +
      ∫ x in (U : Set _), Wkp.value (m + 1) dAu x * χ x := by
    have hi1 : Integrable (fun x ↦ A_c x * χ x * w1pPartialDerivL β du x)
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := by
      have hc : Continuous (fun x ↦ A_c x * χ x) := hA_c.continuous.mul hχ.continuous
      exact (hc.memLp_of_hasCompactSupport (p := 2) (μ := volume) hχc.mul_left).restrict
        (U : Set (EuclideanSpace ℝ (Fin d))) |>.integrable_mul (Lp.memLp (w1pPartialDerivL β du))
    have hi2 : Integrable (fun x ↦ Wkp.value (m + 1) dAu x * χ x)
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
      (Lp.memLp (Wkp.value (m + 1) dAu)).integrable_mul
        ((hχ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hχc).restrict
          (U : Set (EuclideanSpace ℝ (Fin d))))
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [hwA_dp] with x hx
    rw [hx]; ring
  linarith

private theorem model_tangential_ibp_wkp {n : ℕ} (hd : 0 < d) (isHalf : Bool)
    {W' : Opens (EuclideanSpace ℝ (Fin d))} {p : Fin d} (hp : IsTangentialDir hd isHalf p)
    (g : Wkp volume (modelDomain d isHalf ⊓ W') 2 (n + 1))
    (dg : Wkp volume (modelDomain d isHalf ⊓ W') 2 n)
    (hdg : HasWeakLineDerivOn volume (modelDomain d isHalf ⊓ W')
      (Wkp.value (n + 1) g) (Wkp.value n dg) (EuclideanSpace.single p 1))
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχW' : tsupport χ ⊆ (W' : Set (EuclideanSpace ℝ (Fin d)))) :
    -(∫ x in ((modelDomain d isHalf ⊓ W' : Opens _) : Set _),
        Wkp.value (n + 1) g x * fderiv ℝ χ x (EuclideanSpace.single p 1)) =
      ∫ x in ((modelDomain d isHalf ⊓ W' : Opens _) : Set _), Wkp.value n dg x * χ x := by
  let U : Opens (EuclideanSpace ℝ (Fin d)) := modelDomain d isHalf ⊓ W'
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  let g1 : W1p volume U 2 := Wkp.firstOrder n g
  have hibp := modelDomain_tangential_ibp_local hd isHalf W' hp χ hχ hχc hχW' g1
  have h1 : Integrable (fun x ↦ fderiv ℝ χ x (e p) * W1p.value g1 x)
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hc : Continuous (fun x ↦ fderiv ℝ χ x (e p)) :=
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport (p := 2) (μ := volume)
      (hχc.fderiv_apply (𝕜 := ℝ) (e p))).restrict (U : Set (EuclideanSpace ℝ (Fin d)))
      |>.integrable_mul (Lp.memLp (W1p.value g1))
  have h2 : Integrable (fun x ↦ χ x * w1pPartialDerivL p g1 x)
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hχ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hχc).restrict
      (U : Set (EuclideanSpace ℝ (Fin d))) |>.integrable_mul (Lp.memLp (w1pPartialDerivL p g1))
  rw [integral_add h1 h2] at hibp
  have hdp_g : (w1pPartialDerivL p g1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (U : Set _)] Wkp.value n dg := by
    have hbase := (W1p.hasWeakFDerivOn g1).hasWeakLineDerivOn (e p)
    change HasWeakLineDerivOn volume U (W1p.value (Wkp.firstOrder n g)) _ (e p) at hbase
    rw [Wkp.value_firstOrder] at hbase
    filter_upwards [w1pPartialDerivL_apply_ae p g1, hdg.ae_eq hbase] with x hp' heq
    rw [hp', ← innerSL_apply_apply, heq]
  have hL1 : (∫ x in (U : Set _), Wkp.value (n + 1) g x * fderiv ℝ χ x (e p)) =
      ∫ x in (U : Set _), fderiv ℝ χ x (e p) * W1p.value g1 x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change _ = fderiv ℝ χ x (e p) * W1p.value (Wkp.firstOrder n g) x
    rw [Wkp.value_firstOrder]; ring
  have hR1 : (∫ x in (U : Set _), χ x * w1pPartialDerivL p g1 x) =
      ∫ x in (U : Set _), Wkp.value n dg x * χ x := by
    refine integral_congr_ae ?_
    filter_upwards [hdp_g] with x hx; rw [hx, mul_comm]
  linarith

private theorem model_weakSol_tangential_pde {m : ℕ} (hd : 0 < d) (isHalf isDir : Bool)
    {μ lam : ℝ} {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (m + 3 : ℕ) ψ)
    {W' : Opens (EuclideanSpace ℝ (Fin d))}
    (hW' : IsCompact (closure (W' : Set (EuclideanSpace ℝ (Fin d)))))
    {p : Fin d} (hp : IsTangentialDir hd isHalf p)
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 1))
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 2))
    (u du : SobolevH1Vec (modelDomain d isHalf ⊓ W'))
    (hsol : IsModelLameWeakSol hd isHalf isDir μ lam ψ W' f F u)
    (hdu_eq : ∀ a : Fin d, W1p.value (du a) = w1pPartialDerivL p (u a))
    (df : Fin d → Wkp volume (modelDomain d isHalf ⊓ W') 2 m)
    (hdf : ∀ a : Fin d, HasWeakLineDerivOn volume (modelDomain d isHalf ⊓ W')
      (Wkp.value (m + 1) (f a)) (Wkp.value m (df a)) (EuclideanSpace.single p 1))
    (dF0 : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 1))
    (hdF0 : ∀ a α : Fin d, HasWeakLineDerivOn volume (modelDomain d isHalf ⊓ W')
      (Wkp.value (m + 2) (F a α)) (Wkp.value (m + 1) (dF0 a α)) (EuclideanSpace.single p 1))
    (du_wkp : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 1))
    (hdu_val : ∀ b β, Wkp.value (m + 1) (du_wkp b β) = w1pPartialDerivL β (u b))
    (dAu : Fin d → Fin d → Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 1))
    (hdAu : ∀ a α b β, (Wkp.value (m + 1) (dAu a α b β) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict ((modelDomain d isHalf ⊓ W' : Opens _) : Set _)]
      fun x ↦ fderiv ℝ (fun y ↦ lameShearCoeff hd μ lam ψ y a α b β) x (EuclideanSpace.single p 1) *
        Wkp.value (m + 1) (du_wkp b β) x)
    (φ : Fin d → 𝓓(modelTestDomain d isHalf isDir W', ℝ)) :
    (∫ x in ((modelDomain d isHalf ⊓ W' : Opens _) : Set _),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd μ lam ψ x a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (du b) x) =
      ∫ x in ((modelDomain d isHalf ⊓ W' : Opens _) : Set _),
        (∑ a : Fin d, Wkp.value m (df a) x * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
          ∑ a : Fin d, ∑ α : Fin d,
            Wkp.value (m + 1) (dF0 a α - ∑ b : Fin d, ∑ β : Fin d, dAu a α b β) x *
              fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single α 1)) := by
  let U : Opens (EuclideanSpace ℝ (Fin d)) := modelDomain d isHalf ⊓ W'
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  let A : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ :=
    lameShearCoeff hd μ lam ψ
  let dF : Fin d → Fin d → Wkp volume U 2 (m + 1) := fun a α ↦
    dF0 a α - ∑ b : Fin d, ∑ β : Fin d, dAu a α b β
  have hA_c : ∀ a α b β, ContDiff ℝ (m + 2 : ℕ) (fun x ↦ A x a α b β) := fun a α b β ↦
    contDiff_lameShearCoeff (n := m + 2) hd μ lam hψ a α b β
  let ψ_t : Fin d → 𝓓(modelTestDomain d isHalf isDir W', ℝ) :=
    fun a ↦ -(TestFunction.lineDerivCLM ℝ (e p) (φ a))
  have hφ_W' : ∀ a, tsupport (φ a : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ (W' : Set _) := fun a ↦ by
    have h := (φ a).tsupport_subset
    cases isDir with
    | true => exact h.trans inf_le_right
    | false => exact h
  have hχ_W' : ∀ a α,
      tsupport (fun y ↦ fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) y (e α)) ⊆ (W' : Set _) :=
    fun a α ↦ (tsupport_fderiv_apply_subset (𝕜 := ℝ) (e α)).trans (hφ_W' a)
  have hpde := ((isModelLameWeakSol_iff ..).1 hsol).2 ψ_t
  have hterm_ibp : ∀ a α b β,
      (∫ x in (U : Set _), A x a α b β *
          fderiv ℝ (ψ_t a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
          w1pPartialDerivL β (u b) x) =
      (∫ x in (U : Set _), A x a α b β *
          fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
          w1pPartialDerivL β (du b) x) +
      ∫ x in (U : Set _), Wkp.value (m + 1) (dAu a α b β) x *
          fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) := fun a α b β ↦ by
    have hcongr : (∫ x in (U : Set _), A x a α b β *
          fderiv ℝ (ψ_t a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
          w1pPartialDerivL β (u b) x) =
        -(∫ x in (U : Set _), A x a α b β *
          fderiv ℝ (fun y ↦ fderiv ℝ (φ a : _ → ℝ) y (e α)) x (e p) *
          w1pPartialDerivL β (u b) x) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [ψ_t]
      rw [testFn_neg_lineDeriv_fderiv (φ a) (e p) (e α) x]; ring
    rw [hcongr]
    exact model_tangential_ibp_coeff hd isHalf hW' hp (hA_c a α b β) (hdu_eq b)
      (du_wkp b β) (hdu_val b β) (dAu a α b β) (hdAu a α b β)
      (((φ a).contDiff.fderiv_right (by simp)).clm_apply contDiff_const)
      ((φ a).hasCompactSupport.fderiv_apply (𝕜 := ℝ) (e α)) (hχ_W' a α)
  have hf_ibp : ∀ a : Fin d,
      (∫ x in (U : Set _), Wkp.value (m + 1) (f a) x *
          (ψ_t a : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      ∫ x in (U : Set _), Wkp.value m (df a) x * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro a
    have hcongr : (∫ x in (U : Set _), Wkp.value (m + 1) (f a) x *
          (ψ_t a : EuclideanSpace ℝ (Fin d) → ℝ) x) =
        -(∫ x in (U : Set _), Wkp.value (m + 1) (f a) x *
          fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e p)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [ψ_t]
      rw [testFn_neg_lineDeriv_eq (φ a) (e p) x]; ring
    rw [hcongr]
    exact model_tangential_ibp_wkp hd isHalf hp (f a) (df a) (hdf a)
      (φ a).contDiff (φ a).hasCompactSupport (hφ_W' a)
  have hF_ibp : ∀ a α : Fin d,
      (∫ x in (U : Set _), Wkp.value (m + 2) (F a α) x *
          fderiv ℝ (ψ_t a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) =
      ∫ x in (U : Set _), Wkp.value (m + 1) (dF0 a α) x *
          fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) := fun a α ↦ by
    have hcongr : (∫ x in (U : Set _), Wkp.value (m + 2) (F a α) x *
          fderiv ℝ (ψ_t a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) =
        -(∫ x in (U : Set _), Wkp.value (m + 2) (F a α) x *
          fderiv ℝ (fun y ↦ fderiv ℝ (φ a : _ → ℝ) y (e α)) x (e p)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [ψ_t]
      rw [testFn_neg_lineDeriv_fderiv (φ a) (e p) (e α) x]; ring
    rw [hcongr]
    exact model_tangential_ibp_wkp hd isHalf hp (F a α) (dF0 a α) (hdF0 a α)
      (((φ a).contDiff.fderiv_right (by simp)).clm_apply contDiff_const)
      ((φ a).hasCompactSupport.fderiv_apply (𝕜 := ℝ) (e α)) (hχ_W' a α)
  have hint_A : ∀ (v_u : SobolevH1Vec U) (Φ_t : Fin d → 𝓓(modelTestDomain d isHalf isDir W', ℝ))
      a α b β, Integrable (fun x ↦ A x a α b β *
        fderiv ℝ (Φ_t a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α) *
        w1pPartialDerivL β (v_u b) x) (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro v_u Φ_t a α b β
    have hc : Continuous (fun x ↦ A x a α b β *
        fderiv ℝ (Φ_t a : EuclideanSpace ℝ (Fin d) → ℝ) x (e α)) :=
      (hA_c a α b β).continuous.mul
        (((Φ_t a).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact (hc.memLp_of_hasCompactSupport (p := 2) (μ := volume)
      ((Φ_t a).hasCompactSupport.fderiv_apply (𝕜 := ℝ) (e α)).mul_left).restrict
      (U : Set (EuclideanSpace ℝ (Fin d))) |>.integrable_mul (Lp.memLp (w1pPartialDerivL β (v_u b)))
  have hint_g : ∀ {n : ℕ} (g_w : Wkp volume U 2 n)
      (χ : EuclideanSpace ℝ (Fin d) → ℝ), Continuous χ → HasCompactSupport χ →
      Integrable (fun x ↦ Wkp.value n g_w x * χ x)
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun g_w χ hc hsupp ↦
      (Lp.memLp (Wkp.value _ g_w)).integrable_mul
        ((hc.memLp_of_hasCompactSupport (p := 2) (μ := volume) hsupp).restrict
          (U : Set (EuclideanSpace ℝ (Fin d))))
  have hL_split : (∫ x in (U : Set _), ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        A x a α b β * fderiv ℝ (ψ_t a : _ → ℝ) x (e α) * w1pPartialDerivL β (u b) x) =
      (∫ x in (U : Set _), ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        A x a α b β * fderiv ℝ (φ a : _ → ℝ) x (e α) * w1pPartialDerivL β (du b) x) +
      ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        ∫ x in (U : Set _), Wkp.value (m + 1) (dAu a α b β) x *
          fderiv ℝ (φ a : _ → ℝ) x (e α) := by
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun α _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦
          integrable_finsetSum Finset.univ fun β _ ↦ hint_A u ψ_t a α b β,
      integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun α _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦
            integrable_finsetSum Finset.univ fun β _ ↦ hint_A du φ a α b β,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun α _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum Finset.univ fun β _ ↦ hint_A u ψ_t a α b β,
      integral_finsetSum Finset.univ fun α _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦
          integrable_finsetSum Finset.univ fun β _ ↦ hint_A du φ a α b β,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun β _ ↦ hint_A u ψ_t a α b β,
      integral_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum Finset.univ fun β _ ↦ hint_A du φ a α b β,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun β _ ↦ hint_A u ψ_t a α b β,
      integral_finsetSum Finset.univ fun β _ ↦ hint_A du φ a α b β,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ hterm_ibp a α b β
  have hR_split : (∫ x in (U : Set _),
        (∑ a : Fin d, Wkp.value (m + 1) (f a) x * (ψ_t a : _ → ℝ) x +
          ∑ a : Fin d, ∑ α : Fin d, Wkp.value (m + 2) (F a α) x *
            fderiv ℝ (ψ_t a : _ → ℝ) x (e α))) =
      (∫ x in (U : Set _),
        (∑ a : Fin d, Wkp.value m (df a) x * (φ a : _ → ℝ) x +
          ∑ a : Fin d, ∑ α : Fin d, Wkp.value (m + 1) (dF a α) x *
            fderiv ℝ (φ a : _ → ℝ) x (e α))) +
      ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
        ∫ x in (U : Set _), Wkp.value (m + 1) (dAu a α b β) x *
          fderiv ℝ (φ a : _ → ℝ) x (e α) := by
    have hc_fd : ∀ (Φ_t : Fin d → 𝓓(modelTestDomain d isHalf isDir W', ℝ)) a α,
        Continuous (fun x ↦ fderiv ℝ (Φ_t a : _ → ℝ) x (e α)) := fun Φ_t a α ↦
      ((Φ_t a).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs_fd : ∀ (Φ_t : Fin d → 𝓓(modelTestDomain d isHalf isDir W', ℝ)) a α,
        HasCompactSupport (fun x ↦ fderiv ℝ (Φ_t a : _ → ℝ) x (e α)) := fun Φ_t a α ↦
      (Φ_t a).hasCompactSupport.fderiv_apply (𝕜 := ℝ) (e α)
    rw [integral_add
        (integrable_finsetSum Finset.univ fun a _ ↦
          hint_g (f a) _ (ψ_t a).continuous (ψ_t a).hasCompactSupport)
        (integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun α _ ↦
            hint_g (F a α) _ (hc_fd ψ_t a α) (hs_fd ψ_t a α)),
      integral_add
        (integrable_finsetSum Finset.univ fun a _ ↦
          hint_g (df a) _ (φ a).continuous (φ a).hasCompactSupport)
        (integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun α _ ↦
            hint_g (dF a α) _ (hc_fd φ a α) (hs_fd φ a α)),
      integral_finsetSum Finset.univ fun a _ ↦
        hint_g (f a) _ (ψ_t a).continuous (ψ_t a).hasCompactSupport,
      integral_finsetSum Finset.univ fun a _ ↦
        hint_g (df a) _ (φ a).continuous (φ a).hasCompactSupport,
      integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun α _ ↦
          hint_g (F a α) _ (hc_fd ψ_t a α) (hs_fd ψ_t a α),
      integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun α _ ↦
          hint_g (dF a α) _ (hc_fd φ a α) (hs_fd φ a α),
      add_assoc]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ hf_ibp a
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun α _ ↦
          hint_g (F a α) _ (hc_fd ψ_t a α) (hs_fd ψ_t a α),
        integral_finsetSum Finset.univ fun α _ ↦
          hint_g (dF a α) _ (hc_fd φ a α) (hs_fd φ a α),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hF_ibp a α]
      have hdF_int : (∫ x in (U : Set _), Wkp.value (m + 1) (dF a α) x *
            fderiv ℝ (φ a : _ → ℝ) x (e α)) =
          (∫ x in (U : Set _), Wkp.value (m + 1) (dF0 a α) x *
            fderiv ℝ (φ a : _ → ℝ) x (e α)) -
          ∑ b : Fin d, ∑ β : Fin d,
            ∫ x in (U : Set _), Wkp.value (m + 1) (dAu a α b β) x *
              fderiv ℝ (φ a : _ → ℝ) x (e α) := by
        have hcongr : (fun x ↦ Wkp.value (m + 1) (dF a α) x *
              fderiv ℝ (φ a : _ → ℝ) x (e α)) =ᵐ[volume.restrict (U : Set _)]
            fun x ↦ Wkp.value (m + 1) (dF0 a α) x * fderiv ℝ (φ a : _ → ℝ) x (e α) -
              ∑ b : Fin d, ∑ β : Fin d,
                Wkp.value (m + 1) (dAu a α b β) x * fderiv ℝ (φ a : _ → ℝ) x (e α) := by
          have hwkp_sub :
              (Wkp.value (m + 1) (dF0 a α - ∑ b : Fin d, ∑ β : Fin d, dAu a α b β) :
                EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U : Set _)]
              fun x ↦ Wkp.value (m + 1) (dF0 a α) x -
                Wkp.value (m + 1) (∑ b : Fin d, ∑ β : Fin d, dAu a α b β) x := by
            have hsub : Wkp.value (m + 1) (dF0 a α - ∑ b : Fin d, ∑ β : Fin d, dAu a α b β) =
                Wkp.value (m + 1) (dF0 a α) -
                  Wkp.value (m + 1) (∑ b : Fin d, ∑ β : Fin d, dAu a α b β) := by
              rw [← Wkp.valueL_apply, ← Wkp.valueL_apply, ← Wkp.valueL_apply, map_sub]
            rw [hsub]
            exact Lp.coeFn_sub _ _
          filter_upwards [hwkp_sub,
            wkp_value_sum_ae (fun b : Fin d ↦ ∑ β : Fin d, dAu a α b β),
            ae_all_iff.2 fun b ↦ wkp_value_sum_ae (fun β : Fin d ↦ dAu a α b β)]
            with x hsub hsum1 hsum2
          rw [hsub, sub_mul, hsum1, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hsum2 b, Finset.sum_mul]
        rw [integral_congr_ae hcongr,
          integral_sub (hint_g (dF0 a α) _ (hc_fd φ a α) (hs_fd φ a α))
            (integrable_finsetSum Finset.univ fun b _ ↦
              integrable_finsetSum Finset.univ fun β _ ↦
                hint_g (dAu a α b β) _ (hc_fd φ a α) (hs_fd φ a α)),
          integral_finsetSum Finset.univ fun b _ ↦
            integrable_finsetSum Finset.univ fun β _ ↦
              hint_g (dAu a α b β) _ (hc_fd φ a α) (hs_fd φ a α)]
        congr 1
        exact Finset.sum_congr rfl fun b _ ↦
          integral_finsetSum Finset.univ fun β _ ↦
            hint_g (dAu a α b β) _ (hc_fd φ a α) (hs_fd φ a α)
      linarith
  linarith

private theorem model_weakSol_tangential_deriv {m : ℕ} (hd : 0 < d) (isHalf isDir : Bool)
    {μ lam : ℝ} {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (m + 3 : ℕ) ψ)
    {W' : Opens (EuclideanSpace ℝ (Fin d))}
    (hW' : IsCompact (closure (W' : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 1))
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 2))
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ W'))
    (hsol : IsModelLameWeakSol hd isHalf isDir μ lam ψ W' f F u)
    (hu_prev : ∀ a : Fin d, ∃ Ua : Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 2),
      Wkp.value (m + 2) Ua = W1p.value (u a))
    {p : Fin d} (hp : IsTangentialDir hd isHalf p) :
    ∃ (df : Fin d → Wkp volume (modelDomain d isHalf ⊓ W') 2 m)
      (dF : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W') 2 (m + 1))
      (du : SobolevH1Vec (modelDomain d isHalf ⊓ W')),
      (∀ a : Fin d, W1p.value (du a) = w1pPartialDerivL p (u a)) ∧
      IsModelLameWeakSol hd isHalf isDir μ lam ψ W' df dF du := by
  let H := modelDomain d isHalf
  let U := H ⊓ W'
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j 1
  let A : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℝ :=
    lameShearCoeff hd μ lam ψ
  have hU_comp : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    hW'.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
  have hA_c : ∀ a α b β, ContDiff ℝ (m + 2 : ℕ) (fun x ↦ A x a α b β) := fun a α b β ↦
    contDiff_lameShearCoeff (n := m + 2) hd μ lam hψ a α b β
  have hdA_c : ∀ a α b β, ContDiff ℝ (m + 1 : ℕ)
      (fun x ↦ fderiv ℝ (fun y ↦ A y a α b β) x (e p)) := fun a α b β ↦
    ((hA_c a α b β).fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const
  choose Ua hUa using hu_prev
  choose df hdf using fun a : Fin d ↦ Wkp.exists_hasWeakLineDerivOn_value m (f a) (e p)
  choose dF0 hdF0 using fun a α : Fin d ↦
    Wkp.exists_hasWeakLineDerivOn_value (m + 1) (F a α) (e p)
  choose du_wkp hdu_wkp using fun (b β : Fin d) ↦
    Wkp.exists_hasWeakLineDerivOn_value (m + 1) (Ua b) (e β)
  have hdu_val : ∀ b β, Wkp.value (m + 1) (du_wkp b β) = w1pPartialDerivL β (u b) := fun b β ↦ by
    refine Lp.ext ?_
    have h1 := hdu_wkp b β
    rw [hUa b] at h1
    have h2 := (W1p.hasWeakFDerivOn (u b)).hasWeakLineDerivOn (e β)
    filter_upwards [h1.ae_eq h2, w1pPartialDerivL_apply_ae β (u b)] with x hx hp'
    rw [hx, innerSL_apply_apply, hp']
  choose dAu hdAu using fun (a α b β : Fin d) ↦
    exists_wkp_value_ae_eq_mul_of_contDiff_nat hU_comp (m + 1) (hdA_c a α b β) (du_wkp b β)
  let dF : Fin d → Fin d → Wkp volume U 2 (m + 1) := fun a α ↦
    dF0 a α - ∑ b : Fin d, ∑ β : Fin d, dAu a α b β
  let du : SobolevH1Vec U := WithLp.toLp 2 fun a ↦ Wkp.firstOrder m (du_wkp a p)
  have hdu_eq : ∀ a : Fin d, W1p.value (du a) = w1pPartialDerivL p (u a) := fun a ↦ by
    change W1p.value (Wkp.firstOrder m (du_wkp a p)) = w1pPartialDerivL p (u a)
    rw [Wkp.value_firstOrder, hdu_val a p]
  refine ⟨df, dF, du, hdu_eq, (isModelLameWeakSol_iff ..).2 ⟨?_, ?_⟩⟩
  · intro hdir χ hχ hχc hχW' a
    obtain ⟨V₀, hV₀_open, hχV₀, hV₀W', hV₀_comp⟩ :=
      exists_open_between_and_isCompact_closure hχc.isCompact W'.isOpen hχW'
    obtain ⟨θ, Mθ, hθ, -, hθ1, hθc, hθW', hMθ, hθM, hθgM⟩ :=
      hV₀_comp.exists_contDiff_cutoff_with_bounds W'.isOpen hV₀W'
    have hθs : (H : Set _) ∩ tsupport θ ⊆ (U : Set _) := fun x hx ↦ ⟨hx.1, hθW' hx.2⟩
    let Ua2 : Wkp volume U 2 2 := wkpCastLEL (show 2 ≤ m + 2 by omega) (Ua a)
    have hUa2_fo : Wkp.firstOrder 1 Ua2 = u a := by
      refine W1p.ext_value ?_
      rw [Wkp.value_firstOrder, value_wkpCastLEL, hUa a]
    obtain ⟨Wθ, hWθ_fo⟩ :=
      wkp_localize_zero_extend (inf_le_left : U ≤ H) θ hθ hθc hMθ
        (fun _ _ ↦ hθM _) (fun _ _ ↦ hθgM _) hθs Ua2
    have hWθ0 : Wkp.firstOrder 1 Wθ ∈ w1p0Submodule volume H 2 := by
      obtain ⟨w₀, hw₀, hw₀_ae⟩ := ((isModelLameWeakSol_iff ..).1 hsol).1 hdir θ hθ hθc hθW' a
      have heq : Wkp.firstOrder 1 Wθ = w₀ := by
        refine W1p.ext_value (Lp.ext ?_)
        rw [hWθ_fo, hUa2_fo]
        filter_upwards [W1p.value_localizeL_ae (inf_le_left : U ≤ H) hθ hMθ
          (fun _ _ ↦ hθM _) (fun _ _ ↦ hθgM _) hθs (u a), hw₀_ae] with x h1 h2
        rw [h1, h2]
        by_cases hxU : x ∈ (U : Set _)
        · rw [indicator_of_mem hxU, indicator_of_mem hxU, smul_eq_mul]
        · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]
      exact heq ▸ hw₀
    obtain ⟨dw, hdw⟩ := Wkp.exists_hasWeakLineDerivOn_value 1 Wθ (e p)
    let dw1 : W1p volume H 2 := Wkp.firstOrder 0 dw
    have hdw_line : HasWeakLineDerivOn volume H (Wkp.value 2 Wθ) (W1p.value dw1) (e p) := by
      change HasWeakLineDerivOn volume H _ (W1p.value (Wkp.firstOrder 0 dw)) _
      rwa [Wkp.value_firstOrder]
    have hdw0 : dw1 ∈ w1p0Submodule volume H 2 :=
      w1p_tangential_deriv_mem_w1p0 hd isHalf hp Wθ hWθ0 dw1 hdw_line
    obtain ⟨Mχ, hMχ, hχM, hχgM⟩ := (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχc
    let w := W1p.contDiffSMul χ hχ hMχ (fun _ _ ↦ hχM _) (fun _ _ ↦ hχgM _) dw1
    refine ⟨w, W1p.contDiffSMul_mem_w1p0Submodule hχ hMχ (fun _ _ ↦ hχM _) (fun _ _ ↦ hχgM _) hdw0,
      ?_⟩
    have hdw_ae : (W1p.value dw1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (H : Set _)]
        fun x ↦ ⟪W1p.gradient (Wkp.firstOrder 1 Wθ) x, e p⟫_ℝ := by
      have h1 := (W1p.hasWeakFDerivOn (Wkp.firstOrder 1 Wθ)).hasWeakLineDerivOn (e p)
      rw [Wkp.value_firstOrder] at h1
      filter_upwards [hdw_line.ae_eq h1] with x hx
      simpa only [innerSL_apply_apply] using hx
    have hθ_eq1 : ∀ x ∈ V₀, θ x = 1 ∧ ∇ θ x = 0 := fun x hx ↦ by
      have hev : θ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 (hθ1 (subset_closure hx))) fun _ hy ↦ hy
      refine ⟨hev.eq_of_nhds, ?_⟩
      rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    have hdu_H : ∀ᵐ x ∂volume.restrict (H : Set _),
        x ∈ (U : Set _) → W1p.value (du a) x = ⟪W1p.gradient (u a) x, e p⟫_ℝ := by
      refine ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 ?_)
      rw [hdu_eq a]
      exact w1pPartialDerivL_apply_ae p (u a)
    filter_upwards [W1p.value_contDiffSMul_ae hχ hMχ (fun _ _ ↦ hχM _) (fun _ _ ↦ hχgM _) dw1,
      hdw_ae, hWθ_fo ▸ hUa2_fo ▸ W1p.gradient_localizeL_ae (inf_le_left : U ≤ H) hθ hMθ
        (fun _ _ ↦ hθM _) (fun _ _ ↦ hθgM _) hθs (u a), hdu_H] with x h1 h2 h3 h4
    rw [h1, h2, h3, smul_eq_mul]
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, indicator_of_mem hxU]
      by_cases hxχ : x ∈ tsupport χ
      · have hxV₀ : x ∈ V₀ := hχV₀ hxχ
        rw [(hθ_eq1 x hxV₀).1, one_smul, (hθ_eq1 x hxV₀).2, smul_zero, add_zero, hUa2_fo,
          h4 hxU]
      · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxχ
        simp [hχ0]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, inner_zero_left, mul_zero]
  · intro φ
    exact model_weakSol_tangential_pde hd isHalf isDir hψ hW' hp f F u du hsol hdu_eq
      df hdf dF0 hdF0 du_wkp hdu_val dAu hdAu φ

/-- **Unified Higher Elliptic Regularity (`W^{1,2} → W^{m+2,2}`)** on flattened model domains
`modelDomain d isHalf ⊓ W` (`d ≥ 2`, interior / Dirichlet / Neumann): if `ψ ∈ C^{m+2}` and
`u ∈ H¹(H ⊓ W; ℝ^d)` satisfies `IsModelLameWeakSol` with `f ∈ (W^{m,2})^d` and
`F ∈ (W^{m+1,2})^{d×d}`, then on every relatively compact open `V` with `closure V ⊆ W`, the
restriction of `u` to `H ⊓ V` lifts to `SobolevHkVec (H ⊓ V) (m + 2)`. -/
theorem lame_model_higher_regularity (hd : 2 ≤ d) (m : ℕ) (isHalf isDir : Bool) {μ lam : ℝ}
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (m + 2 : ℕ) ψ)
    {W V : Opens (EuclideanSpace ℝ (Fin d))}
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin d)))))
    (hVW : closure (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W : Set (EuclideanSpace ℝ (Fin d))))
    (f : Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 m)
    (F : Fin d → Fin d → Wkp volume (modelDomain d isHalf ⊓ W) 2 (m + 1))
    (u : SobolevH1Vec (modelDomain d isHalf ⊓ W))
    (hsol : IsModelLameWeakSol (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) isHalf isDir μ lam ψ
      W f F u) :
    ∃ U : SobolevHkVec (modelDomain d isHalf ⊓ V) (m + 2),
      sobolevHkVecCastLEL (show 1 ≤ m + 2 by omega) U =
        WithLp.toLp 2 (fun a ↦ W1p.restrictL
          (inf_le_inf_left _ (subset_closure.trans hVW)) (u a)) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  induction m generalizing W V with
  | zero =>
    exact exists_sobolevHkVec_of_components
      (lame_model_h2_base hd isHalf isDir hμ hbulk hψ hV hVW f F u hsol)
  | succ m ih =>
    let H := modelDomain d isHalf
    obtain ⟨W's, hW'open, hVW', hW'W, hW'comp⟩ :=
      exists_open_between_and_isCompact_closure hV W.isOpen hVW
    let W' : Opens (EuclideanSpace ℝ (Fin d)) := ⟨W's, hW'open⟩
    have hle_W'W : H ⊓ W' ≤ H ⊓ W := inf_le_inf_left _ (subset_closure.trans hW'W)
    have hle_VW' : H ⊓ V ≤ H ⊓ W' := inf_le_inf_left _ (subset_closure.trans hVW')
    have hle_VW : H ⊓ V ≤ H ⊓ W := inf_le_inf_left _ (subset_closure.trans hVW)
    have hψ_prev : ContDiff ℝ (m + 2 : ℕ) ψ :=
      hψ.of_le (by exact_mod_cast (by omega : m + 2 ≤ m + 3))
    have hsol_lower : IsModelLameWeakSol hd0 isHalf isDir μ lam ψ W
        (fun a ↦ Wkp.lowerOrder m (f a))
        (fun a α ↦ Wkp.lowerOrder (m + 1) (F a α)) u := by
      refine (isModelLameWeakSol_iff ..).2 ⟨((isModelLameWeakSol_iff ..).1 hsol).1, fun φ ↦ ?_⟩
      simpa only [← Wkp.value_succ] using ((isModelLameWeakSol_iff ..).1 hsol).2 φ
    obtain ⟨U_prev, hU_prev⟩ := ih hψ_prev (V := W') hW'comp hW'W
      (fun a ↦ Wkp.lowerOrder m (f a)) (fun a α ↦ Wkp.lowerOrder (m + 1) (F a α)) u hsol_lower
    let f' : Fin d → Wkp volume (H ⊓ W') 2 (m + 1) :=
      fun a ↦ Wkp.restrictL hle_W'W (m + 1) (f a)
    let F' : Fin d → Fin d → Wkp volume (H ⊓ W') 2 (m + 2) :=
      fun a α ↦ Wkp.restrictL hle_W'W (m + 2) (F a α)
    let u' : SobolevH1Vec (H ⊓ W') := WithLp.toLp 2 fun a ↦ W1p.restrictL hle_W'W (u a)
    have hsol' : IsModelLameWeakSol hd0 isHalf isDir μ lam ψ W' f' F' u' :=
      model_weakSol_restrict hd0 isHalf isDir (subset_closure.trans hW'W) f F u hsol
    have hu'_prev : ∀ a : Fin d, ∃ Ua : Wkp volume (H ⊓ W') 2 (m + 2),
        Wkp.value (m + 2) Ua = W1p.value (u' a) := fun a ↦ by
      refine ⟨U_prev a, ?_⟩
      have h1 := congrArg (fun v ↦ W1p.value (v a)) hU_prev
      rw [sobolevHkVecCastLEL_apply] at h1
      have h2 := value_wkpCastLEL (Ω := H ⊓ W') (show 1 ≤ m + 2 by omega) (U_prev a)
      rw [Wkp.value_one] at h2
      exact h2.symm.trans h1
    let uV : SobolevH1Vec (H ⊓ V) := WithLp.toLp 2 fun a ↦ W1p.restrictL hle_VW (u a)
    have huV_eq : ∀ a : Fin d, uV a = W1p.restrictL hle_VW' (u' a) := fun a ↦ by
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards [W1p.value_restrictL_ae hle_VW (u a),
        W1p.value_restrictL_ae hle_VW' (u' a),
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle_VW')
          (W1p.value_restrictL_ae hle_W'W (u a))] with x h1 h2 h3
      rw [h1, h2, h3]
    have htan_V : ∀ (a p : Fin d), IsTangentialDir hd0 isHalf p →
        ∃ D : Wkp volume (H ⊓ V) 2 (m + 2),
          HasWeakLineDerivOn volume (H ⊓ V) (W1p.value (uV a)) (Wkp.value (m + 2) D)
            (EuclideanSpace.single p 1) := by
      intro a p hp
      obtain ⟨df, dF, du, hdu_eq, hsol_du⟩ :=
        model_weakSol_tangential_deriv hd0 isHalf isDir hψ hW'comp f' F' u' hsol' hu'_prev hp
      obtain ⟨Udu, hUdu⟩ := ih hψ_prev hV hVW' df dF du hsol_du
      refine ⟨Udu a, ?_⟩
      have hval : Wkp.value (m + 2) (Udu a) = w1pPartialDerivL p (uV a) := by
        have h1 := congrArg (fun v ↦ W1p.value (v a)) hUdu
        rw [sobolevHkVecCastLEL_apply] at h1
        have h2 := value_wkpCastLEL (Ω := H ⊓ V) (show 1 ≤ m + 2 by omega) (Udu a)
        rw [Wkp.value_one] at h2
        refine Lp.ext ?_
        rw [h2.symm.trans h1]
        filter_upwards [W1p.value_restrictL_ae hle_VW' (du a),
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle_VW')
            (hdu_eq a ▸ w1pPartialDerivL_apply_ae p (u' a)),
          w1pPartialDerivL_apply_ae p (uV a),
          huV_eq a ▸ W1p.gradient_restrictL_ae hle_VW' (u' a)] with x h1' h2' h3' h4'
        rw [h1', h2', h3', h4']
      rw [hval]
      have hbase := (W1p.hasWeakFDerivOn (uV a)).hasWeakLineDerivOn (EuclideanSpace.single p 1)
      refine hbase.congr_ae_deriv ?_
      filter_upwards [w1pPartialDerivL_apply_ae p (uV a)] with x hx
      rw [hx, innerSL_apply_apply]
    refine exists_sobolevHkVec_of_components ?_
    cases isHalf with
    | false =>
      intro c
      let b := EuclideanSpace.basisFun (Fin d) ℝ
      refine Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b (W1p.value (uV c)) (m + 2)
        fun j ↦ ?_
      rw [EuclideanSpace.basisFun_apply]
      exact htan_V c j ((isTangentialDir_false hd0 j).2 trivial)
    | true =>
      have hHV_comp : IsCompact (closure ((H ⊓ V : Opens _) : Set _)) :=
        hV.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
      have huV_prev : ∀ a : Fin d, ∃ Ua : Wkp volume (H ⊓ V) 2 (m + 2),
          Wkp.value (m + 2) Ua = W1p.value (uV a) := fun a ↦ by
        obtain ⟨Ua, hUa⟩ := hu'_prev a
        refine ⟨Wkp.restrictL hle_VW' (m + 2) Ua, Lp.ext ?_⟩
        filter_upwards [Wkp.value_restrictL_ae hle_VW' (m + 2) Ua,
          huV_eq a ▸ W1p.value_restrictL_ae hle_VW' (u' a)] with x h1 h2
        rw [h1, hUa, h2]
      exact normal_deriv_wkp hd (m + 1) hμ hbulk hHV_comp hψ
        (fun a ↦ Wkp.restrictL hle_VW (m + 1) (f a))
        (fun a α ↦ Wkp.restrictL hle_VW (m + 2) (F a α))
        uV huV_prev (fun a j hj ↦ htan_V a j ((isTangentialDir_true hd0 j).2 hj))
        (fun φ ↦ model_pde_restrict_interior hd0 true isDir hle_VW f F u hsol φ)

end HigherRegularity

end TauCeti.PDE
