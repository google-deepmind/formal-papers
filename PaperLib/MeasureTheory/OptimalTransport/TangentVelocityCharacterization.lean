/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.TangentVelocity

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

/-!
# Characterization and Uniqueness of Wasserstein Tangent Velocity Fields

This module extends `PaperLib.MeasureTheory.OptimalTransport.TangentVelocity` from
finite-action curves to general `AC¹` curves in `TauCeti.WassersteinSpace 2 E` over a
finite-dimensional real inner product space `E`, establishing full `AC¹` existence by arc-length
reparametrization, almost-everywhere uniqueness of minimal-norm velocity fields, the
Wasserstein tangent-space characterization, and open-interval extensions on nonempty open convex
sets `I : Set ℝ`.

## Main declarations

- `MeasureTheory.exists_tangentVelocity_of_absolutelyContinuousOnInterval`: full `AC¹` existence of
  a minimal-norm tangent velocity field without requiring finite quadratic action.
- `MeasureTheory.ae_eq_of_isContinuityEquation_of_eLpNorm_le_metricDerivative`: almost-everywhere
  uniqueness of minimal-norm continuity-equation velocities (AGS08, Theorem 8.3.1).
- `MeasureTheory.ae_eLpNorm_eq_metricDerivative_of_ae_memWassersteinTangentSpace` and
  `MeasureTheory.ae_eLpNorm_le_metricDerivative_iff_ae_memWassersteinTangentSpace`: tangent-space
  characterization of minimal-norm velocity fields (AGS08, Proposition 8.4.5).
- `MeasureTheory.exists_tangentVelocity_of_isOpen_convex`,
  `MeasureTheory.ae_eq_of_isContinuityEquation_of_eLpNorm_le_metricDerivative_of_isOpen_convex`,
  `MeasureTheory.ae_eLpNorm_eq_metricDerivative_of_ae_memWassersteinTangentSpace_of_isOpen_convex`,
  and
  `MeasureTheory.ae_eLpNorm_le_metricDerivative_iff_ae_memWassersteinTangentSpace_of_isOpen_convex`:
  open-interval versions on any nonempty open convex `I : Set ℝ`.

## References

* Nicholas Karris, Evangelos A. Nikitopoulos, Ioannis G. Kevrekidis, Seungjoon Lee, Alexander
  Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle
  Systems*, arXiv:2408.01857 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Interval Gradient RealInnerProductSpace

namespace MeasureTheory

private theorem measurable_toMeasure_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} :
    Measurable (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) ↔ Measurable μ := by
  refine ⟨fun h ↦ ?_, fun h ↦
    measurable_subtypeVal.comp (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp h)⟩
  have hmk : Measurable fun t ↦ TauCeti.WassersteinSpace.mk (p := 2) (μ t : ProbabilityMeasure E)
      (TauCeti.WassersteinSpace.hasFiniteMoment (μ t)) :=
    TauCeti.WassersteinSpace.measurable_mk h.subtype_mk fun t ↦
      TauCeti.WassersteinSpace.hasFiniteMoment (μ t)
  simpa only [TauCeti.WassersteinSpace.mk_coe] using hmk

section ArcLengthReparametrization

open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma map_withDensity_eq_restrict_Ioo_of_ge_one
    {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_ge : ∀ r, 1 ≤ w r) (hw_loc : LocallyIntegrable w volume) :
    let S : ℝ → ℝ := fun t ↦ ∫ r in a..t, w r
    ((volume.restrict (Ioo a b)).withDensity (fun r ↦ ENNReal.ofReal (w r))).map S =
      volume.restrict (Ioo 0 (S b)) := by
  intro S
  have hw_int (c d : ℝ) : IntervalIntegrable w volume c d :=
    intervalIntegrable_iff.2
      ((hw_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hS_ac : AbsolutelyContinuousOnInterval S a b :=
    (hw_int a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hS_mono : MonotoneOn S (Icc a b) := fun t₁ _ t₂ _ h ↦ by
    have hsub : S t₂ - S t₁ = ∫ r in t₁..t₂, w r :=
      intervalIntegral.integral_interval_sub_left (hw_int a t₂) (hw_int a t₁)
    have hnn : 0 ≤ ∫ r in t₁..t₂, w r :=
      intervalIntegral.integral_nonneg h fun r _ ↦ zero_le_one.trans (hw_ge r)
    linarith
  have hmap := hS_ac.map_withDensity_deriv_of_monotoneOn hab.le hS_mono
  have hae : deriv S =ᵐ[volume.restrict (Icc a b)] w :=
    (ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hw_loc)).mono fun _ ht ↦
      (ht a).deriv
  have hwd : (volume.restrict (Icc a b)).withDensity (fun t ↦ ENNReal.ofReal (deriv S t)) =
      (volume.restrict (Ioo a b)).withDensity (fun t ↦ ENNReal.ofReal (w t)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact withDensity_congr_ae <| Filter.Eventually.mono
      (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae) fun t ht ↦ by
        dsimp only; rw [ht]
  have hSa : S a = 0 := intervalIntegral.integral_same
  rwa [hwd, hSa, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] at hmap

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma ae_comp_of_map_withDensity_eq
    {a b L : ℝ} {S w : ℝ → ℝ} (hS_meas : Measurable S) (hw_ge : ∀ r, 1 ≤ w r)
    (hmap : ((volume.restrict (Ioo a b)).withDensity (fun r ↦ ENNReal.ofReal (w r))).map S =
      volume.restrict (Ioo 0 L))
    {P : ℝ → Prop} (hP : ∀ᵐ σ ∂volume.restrict (Ioo 0 L), P σ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), P (S t) := by
  obtain ⟨B₀, hBB₀, hB₀_meas, hB₀_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  let νS : Measure ℝ := (volume.restrict (Ioo a b)).withDensity (fun r ↦ ENNReal.ofReal (w r))
  have hνS_null : νS (S ⁻¹' B₀) = 0 := by rwa [← Measure.map_apply hS_meas hB₀_meas, hmap]
  have hvol_le : (volume.restrict (Ioo a b)) (S ⁻¹' B₀) ≤ 0 := calc
    (volume.restrict (Ioo a b)) (S ⁻¹' B₀)
        = ∫⁻ _ in S ⁻¹' B₀, (1 : ℝ≥0∞) ∂volume.restrict (Ioo a b) := (setLIntegral_one _).symm
    _ ≤ ∫⁻ t in S ⁻¹' B₀, ENNReal.ofReal (w t) ∂volume.restrict (Ioo a b) :=
        setLIntegral_mono' (hB₀_meas.preimage hS_meas) fun t _ ↦ ENNReal.one_le_ofReal.2 (hw_ge t)
    _ = νS (S ⁻¹' B₀) := (withDensity_apply _ (hB₀_meas.preimage hS_meas)).symm
    _ = 0 := hνS_null
  exact ae_iff.2 <| measure_mono_null (t := S ⁻¹' B₀)
    (fun _ ht ↦ hBB₀ ht) (le_antisymm hvol_le bot_le)

omit [FiniteDimensional ℝ E] in
private lemma integrable_fderiv_fst {φ : ℝ × E → ℝ} {Cφ : ℝ}
    (hDφ : Continuous (fderiv ℝ φ)) (hCφ : ∀ q, ‖fderiv ℝ φ q‖ ≤ Cφ)
    (ν : Measure E) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun x ↦ fderiv ℝ φ (t, x) (1, 0)) ν :=
  Integrable.of_bound ((hDφ.comp (Continuous.prodMk_right t)).clm_apply
    continuous_const).aestronglyMeasurable Cφ (ae_of_all _ fun x ↦ by
    simpa [Prod.norm_def] using (fderiv ℝ φ (t, x)).le_of_opNorm_le_of_le (hCφ _)
      (show ‖((1 : ℝ), (0 : E))‖ ≤ 1 by simp [Prod.norm_def]))

private lemma integrable_fderiv_snd {φ : ℝ × E → ℝ} {Cφ : ℝ}
    (hDφ : Continuous (fderiv ℝ φ)) (hCφ : ∀ q, ‖fderiv ℝ φ q‖ ≤ Cφ)
    {ν : Measure E} {u : E → E} (hum : Measurable u) (hui : Integrable u ν) (t : ℝ) :
    Integrable (fun x ↦ fderiv ℝ φ (t, x) (0, u x)) ν :=
  (hui.norm.const_mul Cφ).mono'
    (((continuous_fst.clm_apply continuous_snd).measurable.comp
      ((hDφ.comp (Continuous.prodMk_right t)).measurable.prodMk
        (measurable_const.prodMk hum))).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      simpa [Prod.norm_def] using (fderiv ℝ φ (t, x)).le_of_opNorm_le_of_le (hCφ _)
        (show ‖((0 : ℝ), u x)‖ ≤ ‖u x‖ by simp [Prod.norm_def]))

private lemma isContinuityEquation_of_reparam
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {a b L : ℝ}
    {w S τ : ℝ → ℝ} (hw_meas : Measurable w) (hw_ge : ∀ r, 1 ≤ w r)
    (hS_cont : Continuous S) (hS_deriv : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt S (w t) t)
    (hτS : ∀ t, τ (S t) = t) (hSτ : ∀ σ, S (τ σ) = σ)
    (hτ_mono : StrictMono τ) (hτ_lip : LipschitzWith 1 τ) (hτ_0 : τ 0 = a) (hτ_L : τ L = b)
    (hmapS : ((volume.restrict (Ioo a b)).withDensity (fun r ↦ ENNReal.ofReal (w r))).map S =
      volume.restrict (Ioo 0 L))
    (hμ_meas : Measurable (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)))
    {v' : ℝ → E → E}
    (hc' : TauCeti.IsContinuityEquation
      (fun σ ↦ ((μ (τ σ) : ProbabilityMeasure E) : Measure E)) v' 0 L) :
    TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E))
      (fun t x ↦ w t • v' (S t) x) a b := by
  let v : ℝ → E → E := fun t x ↦ w t • v' (S t) x
  let μ' : ℝ → TauCeti.WassersteinSpace 2 E := fun σ ↦ μ (τ σ)
  have hτ_cont : Continuous τ := hτ_lip.continuous
  have hv_meas : Measurable (uncurry v) :=
    (hw_meas.comp measurable_fst).smul
      (hc'.measurable_velocity.comp ((hS_cont.measurable.comp measurable_fst).prodMk
        measurable_snd))
  have hlint_cov {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ σ in Ioo 0 L, f σ = ∫⁻ t in Ioo a b, ENNReal.ofReal (w t) * f (S t) := by
    rw [← hmapS, lintegral_map hf hS_cont.measurable]
    change ∫⁻ t, (f ∘ S) t ∂(volume.restrict (Ioo a b)).withDensity (ENNReal.ofReal ∘ w) = _
    rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioo a b))
      (ENNReal.measurable_ofReal.comp hw_meas) (hf.comp hS_cont.measurable)]
    rfl
  have hint_cov {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 L))) :
      ∫ σ in Ioo 0 L, f σ = ∫ t in Ioo a b, w t * f (S t) := by
    rw [← hmapS] at hf ⊢
    rw [integral_map hS_cont.measurable.aemeasurable hf]
    have hnn : (fun r ↦ ENNReal.ofReal (w r)) =
        fun r ↦ ((Real.toNNReal (w r) : ℝ≥0) : ℝ≥0∞) := by ext r; simp [ENNReal.ofReal]
    change ∫ t, f (S t) ∂(volume.restrict (Ioo a b)).withDensity (fun r ↦ ENNReal.ofReal (w r)) = _
    rw [hnn, integral_withDensity_eq_integral_smul hw_meas.real_toNNReal]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      simp [NNReal.smul_def, Real.coe_toNNReal _ (zero_le_one.trans (hw_ge t))])
  refine ⟨hμ_meas, hv_meas, ?_, ?_, fun φ hφ hφc hφs ↦ ?_⟩
  · simp only [measure_univ, setLIntegral_one, measure_Ioo_lt_top]
  · have hmeas_inner : Measurable
        (fun σ ↦ ∫⁻ x, ‖v' σ x‖ₑ ∂((μ' σ : ProbabilityMeasure E) : Measure E)) := by
      let κ : ProbabilityTheory.Kernel ℝ E := ProbabilityTheory.Kernel.mk
        (fun σ ↦ ((μ' σ : ProbabilityMeasure E) : Measure E)) hc'.measurable
      have _ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun σ ↦ by
        change IsProbabilityMeasure ((μ' σ : ProbabilityMeasure E) : Measure E); infer_instance⟩
      have hm_enorm : Measurable (uncurry fun σ x ↦ ‖v' σ x‖ₑ) := hc'.measurable_velocity.eNorm
      simpa only [κ, ProbabilityTheory.Kernel.coe_mk] using
        hm_enorm.lintegral_kernel_prod_right (κ := κ)
    have hpush : ∫⁻ t in Ioo a b, ∫⁻ x, ‖v t x‖ₑ ∂((μ t : ProbabilityMeasure E) : Measure E) =
        ∫⁻ σ in Ioo 0 L, ∫⁻ x, ‖v' σ x‖ₑ ∂((μ' σ : ProbabilityMeasure E) : Measure E) := by
      rw [hlint_cov hmeas_inner]
      refine lintegral_congr fun t ↦ ?_
      have hv't : Measurable (v' (S t)) := hc'.measurable_velocity.comp measurable_prodMk_left
      have hμeq : ((μ' (S t) : ProbabilityMeasure E) : Measure E) =
          ((μ t : ProbabilityMeasure E) : Measure E) := by simp [μ', hτS]
      rw [← lintegral_const_mul _ hv't.eNorm, hμeq]
      exact lintegral_congr fun x ↦ by
        simp [v, eNorm_smul, Real.eNorm_eq_ofReal (zero_le_one.trans (hw_ge t))]
    rw [hpush]; exact hc'.lintegral_lintegral_enorm_lt_top
  · rcases (tsupport φ).eq_empty_or_nonempty with hφ0 | hφne
    · simp [tsupport_eq_empty_iff.1 hφ0]
    have hK1_cpt : IsCompact (Prod.fst '' tsupport φ) := hφc.image continuous_fst
    have hK2_cpt : IsCompact (Prod.snd '' tsupport φ) := hφc.image continuous_snd
    obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hK1_cpt.exists_isMinOn (hφne.image Prod.fst) continuousOn_id
    obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := hK1_cpt.exists_isMaxOn (hφne.image Prod.fst) continuousOn_id
    have hc₀a : a < c₀ := by rcases hc₀_mem with ⟨q, hq, rfl⟩; exact (hφs hq).1.1
    have hd₀b : d₀ < b := by rcases hd₀_mem with ⟨q, hq, rfl⟩; exact (hφs hq).1.2
    have hcd₀ : c₀ ≤ d₀ := by
      rcases hφne with ⟨q, hq⟩; exact (hc₀_min ⟨q, hq, rfl⟩).trans (hd₀_max ⟨q, hq, rfl⟩)
    have hS_strict : StrictMono S := fun t₁ t₂ h ↦ by
      by_contra hle; push Not at hle; linarith [hτ_mono.monotone hle, hτS t₁, hτS t₂]
    have hSa : S a = 0 := by rw [← hτ_0, hSτ]
    have hSb : S b = L := by rw [← hτ_L, hSτ]
    set σL : ℝ := S ((a + c₀) / 2)
    set σR : ℝ := S ((d₀ + b) / 2)
    have hσL_pos : 0 < σL := hSa ▸ hS_strict (by linarith)
    have hσR_lt : σR < L := hSb ▸ hS_strict (by linarith)
    have hσL_mem : σL ∈ Icc 0 L := ⟨hσL_pos.le, (hS_strict (by linarith)).le.trans_eq hSb⟩
    have hσR_mem : σR ∈ Icc 0 L := ⟨(hσL_pos.trans (hS_strict (by linarith))).le, hσR_lt.le⟩
    set η : ℝ := min ((c₀ - a) / 2) ((b - d₀) / 2)
    have hη : 0 < η := lt_min (by linarith) (by linarith)
    let gτ : ℝ → ℝ := deriv τ
    have hgτ_meas : Measurable gτ := measurable_deriv τ
    have hgτ_mem (u : ℝ) : gτ u ∈ Icc (0 : ℝ) 1 :=
      ⟨hτ_mono.monotone.deriv_nonneg,
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hτ_lip)⟩
    have hgτ_loc : LocallyIntegrable gτ volume := locallyIntegrable_iff.2 fun K hK ↦
      (integrableOn_const (C := (1 : ℝ)) (hs := hK.measure_lt_top.ne)).mono'
        hgτ_meas.aestronglyMeasurable.restrict (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgτ_mem u).1]; exact (hgτ_mem u).2)
    let β : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos
    let sm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    let gn : ℕ → ℝ → ℝ := fun n ↦ (β n).normed volume ⋆[sm, volume] gτ
    have hgn_cont (n : ℕ) : Continuous (gn n) :=
      (β n).hasCompactSupport_normed.continuous_convolution_left sm (β n).continuous_normed hgτ_loc
    have hgn_mem (n : ℕ) (u : ℝ) : gn n u ∈ Icc (0 : ℝ) 1 :=
      (β n).normed_convolution_mem_Icc hgτ_loc (ae_of_all _ hgτ_mem) u
    have hgn_enorm : Tendsto (fun n ↦ ∫⁻ u in Icc 0 L, ‖gn n u - gτ u‖ₑ) atTop (𝓝 0) :=
      TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub
        (ContDiffBump.tendsto_rOut_shrinking one_pos) hgτ_loc isCompact_Icc
    have hgn_diff_int (n : ℕ) : IntegrableOn (fun u ↦ gn n u - gτ u) (Icc 0 L) :=
      ((integrableOn_const (C := (2 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        ((hgn_cont n).aestronglyMeasurable.sub hgτ_meas.aestronglyMeasurable).restrict
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans ((add_le_add
            ((abs_of_nonneg (hgn_mem n u).1).le.trans (hgn_mem n u).2)
            ((abs_of_nonneg (hgτ_mem u).1).le.trans (hgτ_mem u).2)).trans_eq (by norm_num))))
    have hgn_L1 : Tendsto (fun n ↦ ∫ u in Icc 0 L, |gn n u - gτ u| ∂volume) atTop (𝓝 0) := by
      have h2 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hgn_enorm
      rw [ENNReal.toReal_zero] at h2
      exact h2.congr fun n ↦ by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using
          (integral_norm_eq_lintegral_eNorm (hgn_diff_int n).aestronglyMeasurable).symm
    have hgn_eLp : Tendsto
        (fun n ↦ eLpNorm (gn n - gτ) 1 (volume.restrict (Icc 0 L))) atTop (𝓝 0) :=
      hgn_enorm.congr fun n ↦
        (eLpNorm_one_eq_lintegral_eNorm (hgn_diff_int n).aestronglyMeasurable).symm
    obtain ⟨ns, hns, hgn_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hgn_eLp).exists_seq_tendsto_ae
    let τn : ℕ → ℝ → ℝ := fun n σ ↦ a + ∫ u in 0..σ, gn n u
    have hτn_deriv (n : ℕ) (σ : ℝ) : HasDerivAt (τn n) (gn n σ) σ :=
      (intervalIntegral.integral_hasDerivAt_right ((hgn_cont n).intervalIntegrable 0 σ)
        ((hgn_cont n).stronglyMeasurableAtFilter _ _) (hgn_cont n).continuousAt).const_add a
    have hτn_c1 (n : ℕ) : ContDiff ℝ 1 (τn n) :=
      contDiff_one_iff_deriv.2 ⟨fun σ ↦ (hτn_deriv n σ).differentiableAt, by
        have : deriv (τn n) = gn n := funext fun σ ↦ (hτn_deriv n σ).deriv
        rw [this]; exact hgn_cont n⟩
    have hτn_mono (n : ℕ) : Monotone (τn n) :=
      monotone_of_deriv_nonneg (fun σ ↦ (hτn_deriv n σ).differentiableAt) fun σ ↦ by
        rw [(hτn_deriv n σ).deriv]; exact (hgn_mem n σ).1
    have hτn_unif (n : ℕ) {σ : ℝ} (hσ : σ ∈ Icc 0 L) :
        |τn n σ - τ σ| ≤ ∫ u in Icc 0 L, |gn n u - gτ u| ∂volume := by
      have hτ_eq : τ σ = a + ∫ u in 0..σ, gτ u := by
        have h := hτ_lip.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub
          (a := 0) (b := σ)
        rw [hτ_0] at h; linarith
      have hgτ_int : IntervalIntegrable gτ volume 0 σ := intervalIntegrable_iff.2
        ((hgτ_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
      have hsub : τn n σ - τ σ = ∫ u in 0..σ, (gn n u - gτ u) := by
        rw [hτ_eq]; dsimp only [τn]
        rw [add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub ((hgn_cont n).intervalIntegrable 0 σ) hgτ_int]
      rw [hsub, ← Real.norm_eq_abs, intervalIntegral.norm_integral_eq_norm_integral_uIoc,
        uIoc_of_le hσ.1]
      exact (norm_integral_le_integral_norm _).trans <| by
        simpa only [Real.norm_eq_abs] using setIntegral_mono_set (hgn_diff_int n).norm
          (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hσ.2)).eventuallySubset
    let ψn : ℕ → ℝ × E → ℝ := fun n q ↦ φ (τn n q.1, q.2)
    have hψn_c1 (n : ℕ) : ContDiff ℝ 1 (ψn n) :=
      (hφ.of_le (by simp)).comp (((hτn_c1 n).comp contDiff_fst).prodMk contDiff_snd)
    have hDφ_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
    obtain ⟨Cφ, hCφ⟩ := hDφ_cont.bounded_above_of_compact_support (hφc.fderiv ℝ)
    have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
    have hψn_fderiv (n : ℕ) (σ : ℝ) (x : E) (s : ℝ) (w : E) :
        fderiv ℝ (ψn n) (σ, x) (s, w) =
          (gn n σ * s) * fderiv ℝ φ (τn n σ, x) (1, 0) + fderiv ℝ φ (τn n σ, x) (0, w) := by
      have h1 := ((hτn_deriv n σ).hasFDerivAt.comp (σ, x)
        (hasFDerivAt_fst (𝕜 := ℝ))).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
      have hcomp := ((hφ.differentiable (by simp)) (τn n σ, x)).hasFDerivAt.comp (σ, x) h1
      have hψn_eq : ψn n = φ ∘ fun q : ℝ × E ↦ ((τn n ∘ Prod.fst) q, Prod.snd q) := rfl
      have hvec : (s * gn n σ, w) = (gn n σ * s) • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w) := by
        ext <;> simp [mul_comm]
      rw [hψn_eq, hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [hvec, map_add, map_smul, smul_eq_mul]
    have hDψn_bnd (n : ℕ) (q : ℝ × E) : ‖fderiv ℝ (ψn n) q‖ ≤ Cφ := by
      refine ContinuousLinearMap.opNorm_le_bound _ hCφ0 fun p ↦ ?_
      rw [hψn_fderiv]
      have hvec : (gn n q.1 * p.1) • ((1 : ℝ), (0 : E)) + ((0 : ℝ), p.2) =
          (gn n q.1 * p.1, p.2) := by ext <;> simp
      rw [← smul_eq_mul, ← map_smul, ← map_add, hvec]
      refine (fderiv ℝ φ _).le_of_opNorm_le_of_le (hCφ _) ?_
      rw [Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgn_mem n q.1).1]
      exact max_le_max (mul_le_of_le_one_left (abs_nonneg _) (hgn_mem n q.1).2) le_rfl
    have hψn_zero : ∀ᶠ n in atTop,
        ∫ σ in Ioo 0 L, ∫ x, fderiv ℝ (ψn n) (σ, x) (1, v' σ x)
          ∂((μ' σ : ProbabilityMeasure E) : Measure E) = 0 := by
      filter_upwards [hgn_L1.eventually (gt_mem_nhds hη)] with n hn
      have htsupp : tsupport (ψn n) ⊆ Icc σL σR ×ˢ (Prod.snd '' tsupport φ) := by
        refine closure_minimal (fun q hq ↦ ?_) (isClosed_Icc.prod hK2_cpt.isClosed)
        have hmem : (τn n q.1, q.2) ∈ tsupport φ := subset_tsupport φ hq
        have hc₀_le : c₀ ≤ τn n q.1 := hc₀_min ⟨(τn n q.1, q.2), hmem, rfl⟩
        have hd₀_ge : τn n q.1 ≤ d₀ := hd₀_max ⟨(τn n q.1, q.2), hmem, rfl⟩
        have hτL_lt : τn n σL < c₀ := by
          linarith [(abs_lt.1 ((hτn_unif n hσL_mem).trans_lt hn)).2,
            (min_le_left ((c₀ - a) / 2) ((b - d₀) / 2) : η ≤ _), hτS ((a + c₀) / 2)]
        have hτR_gt : d₀ < τn n σR := by
          linarith [(abs_lt.1 ((hτn_unif n hσR_mem).trans_lt hn)).1,
            (min_le_right ((c₀ - a) / 2) ((b - d₀) / 2) : η ≤ _), hτS ((d₀ + b) / 2)]
        have hqL : σL ≤ q.1 := by by_contra hlt; push Not at hlt; linarith [(hτn_mono n) hlt.le]
        have hqR : q.1 ≤ σR := by by_contra hlt; push Not at hlt; linarith [(hτn_mono n) hlt.le]
        exact ⟨⟨hqL, hqR⟩, ⟨(τn n q.1, q.2), hmem, rfl⟩⟩
      exact hc'.integral_integral_fderiv_eq_zero_of_hasCompactSupport (hψn_c1 n)
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod hK2_cpt)
          ((subset_tsupport _).trans htsupp))
        (htsupp.trans (prod_mono (Icc_subset_Ioo hσL_pos hσR_lt) (subset_univ _)))
    let F : ℝ → ℝ := fun σ ↦
      gτ σ * ∫ x, fderiv ℝ φ (τ σ, x) (1, 0) ∂((μ' σ : ProbabilityMeasure E) : Measure E) +
        ∫ x, fderiv ℝ φ (τ σ, x) (0, v' σ x) ∂((μ' σ : ProbabilityMeasure E) : Measure E)
    have hlim_conv : Tendsto (fun k ↦ ∫ σ in Ioo 0 L,
        ∫ x, fderiv ℝ (ψn (ns k)) (σ, x) (1, v' σ x)
          ∂((μ' σ : ProbabilityMeasure E) : Measure E)) atTop (𝓝 (∫ σ in Ioo 0 L, F σ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun σ ↦ Cφ + Cφ * ∫ x, ‖v' σ x‖ ∂((μ' σ : ProbabilityMeasure E) : Measure E))
        (fun k ↦ (hc'.integrableOn_integral_fderiv_of_norm_fderiv_le
          (hDψn_bnd (ns k))).aestronglyMeasurable)
        ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
          (hc'.integrableOn_integral_norm.const_mul Cφ))
        (fun k ↦ ?_) ?_
      · filter_upwards [hc'.ae_isFiniteMeasure_and_integrable] with σ ⟨_, hvi⟩
        rw [Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le
          (f := fun x ↦ fderiv ℝ (ψn (ns k)) (σ, x) (1, v' σ x))
          ((integrable_const Cφ).add (hvi.norm.const_mul Cφ))
          (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
        · dsimp only [Pi.add_apply]
          simpa only [Real.norm_eq_abs, mul_add, mul_one] using
            (fderiv ℝ (ψn (ns k)) (σ, x)).le_of_opNorm_le_of_le (hDψn_bnd (ns k) _)
              (show ‖((1 : ℝ), v' σ x)‖ ≤ 1 + ‖v' σ x‖ by simp [Prod.norm_def])
        · dsimp only [Pi.add_apply]
          rw [integral_add (integrable_const _) (hvi.norm.const_mul Cφ), integral_const,
            integral_const_mul, probReal_univ, smul_eq_mul, one_mul]
      · filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hgn_ae,
          hc'.ae_isFiniteMeasure_and_integrable, ae_restrict_mem measurableSet_Ioo]
          with σ hgn_lim ⟨_, hvi⟩ hσ_mem
        have hτn_lim : Tendsto (fun k ↦ τn (ns k) σ) atTop (𝓝 (τ σ)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          simp_rw [Real.norm_eq_abs]
          exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun k ↦ hτn_unif (ns k) (Ioo_subset_Icc_self hσ_mem))
            (hgn_L1.comp hns.tendsto_atTop)
        have hF1_int := integrable_fderiv_fst hDφ_cont hCφ
          ((μ' σ : ProbabilityMeasure E) : Measure E) (τ σ)
        have hF2_int : Integrable (fun x ↦ fderiv ℝ φ (τ σ, x) (0, v' σ x))
            ((μ' σ : ProbabilityMeasure E) : Measure E) :=
          integrable_fderiv_snd hDφ_cont hCφ
            (hc'.measurable_velocity.comp measurable_prodMk_left) hvi (τ σ)
        dsimp only [F]
        rw [← integral_const_mul, ← integral_add (hF1_int.const_mul _) hF2_int]
        refine tendsto_integral_of_dominated_convergence (fun x ↦ Cφ + Cφ * ‖v' σ x‖)
          (fun k ↦ ((continuous_fst.clm_apply continuous_snd).measurable.comp
            (((measurable_fderiv ℝ (ψn (ns k))).comp measurable_prodMk_left).prodMk
              (measurable_const.prodMk
                (hc'.measurable_velocity.comp measurable_prodMk_left)))).aestronglyMeasurable)
          ((integrable_const _).add (hvi.norm.const_mul Cφ))
          (fun k ↦ ae_of_all _ fun x ↦ by
            simpa only [Real.norm_eq_abs, mul_add, mul_one] using
              (fderiv ℝ (ψn (ns k)) (σ, x)).le_of_opNorm_le_of_le (hDψn_bnd (ns k) _)
                (show ‖((1 : ℝ), v' σ x)‖ ≤ 1 + ‖v' σ x‖ by simp [Prod.norm_def]))
          (ae_of_all _ fun x ↦ ?_)
        simp_rw [hψn_fderiv _ σ x 1 (v' σ x), mul_one]
        have hD_lim₁ : Tendsto (fun k ↦ fderiv ℝ φ (τn (ns k) σ, x) (1, 0)) atTop
            (𝓝 (fderiv ℝ φ (τ σ, x) (1, 0))) :=
          ((hDφ_cont.clm_apply continuous_const).tendsto (τ σ, x)).comp
            (hτn_lim.prodMk_nhds tendsto_const_nhds)
        have hD_lim₂ : Tendsto (fun k ↦ fderiv ℝ φ (τn (ns k) σ, x) (0, v' σ x)) atTop
            (𝓝 (fderiv ℝ φ (τ σ, x) (0, v' σ x))) :=
          ((hDφ_cont.clm_apply continuous_const).tendsto (τ σ, x)).comp
            (hτn_lim.prodMk_nhds tendsto_const_nhds)
        exact (hgn_lim.mul hD_lim₁).add hD_lim₂
    have hlimit_eq_zero : ∫ σ in Ioo 0 L, F σ = 0 :=
      tendsto_nhds_unique hlim_conv (tendsto_const_nhds.congr'
        ((hns.tendsto_atTop.eventually hψn_zero).mono fun _ h ↦ h.symm))
    have hF_aesm : AEStronglyMeasurable F (volume.restrict (Ioo 0 L)) :=
      (hgτ_meas.aestronglyMeasurable.mul
        (((hDφ_cont.comp ((hτ_cont.comp continuous_fst).prodMk continuous_snd)).clm_apply
          continuous_const).stronglyMeasurable.aestronglyMeasurable_integral_measure
          hc'.measurable (ae_of_all _ fun _ ↦ measure_ne_top _ _))).add
        ((Measurable.stronglyMeasurable (show Measurable (uncurry fun σ x ↦
            fderiv ℝ φ (τ σ, x) (0, v' σ x)) from
          (continuous_fst.clm_apply continuous_snd).measurable.comp
            (((measurable_fderiv ℝ φ).comp
              ((hτ_cont.measurable.comp measurable_fst).prodMk measurable_snd)).prodMk
              (measurable_const.prodMk
                hc'.measurable_velocity)))).aestronglyMeasurable_integral_measure
          hc'.measurable (ae_of_all _ fun _ ↦ measure_ne_top _ _))
    rw [hint_cov hF_aesm] at hlimit_eq_zero
    rw [← hlimit_eq_zero]
    refine integral_congr_ae ?_
    filter_upwards [hS_deriv,
      ae_comp_of_map_withDensity_eq hS_cont.measurable hw_ge hmapS
        (ae_restrict_of_ae hτ_mono.monotone.ae_differentiableAt),
      ae_comp_of_map_withDensity_eq hS_cont.measurable hw_ge hmapS
        hc'.ae_isFiniteMeasure_and_integrable] with t hS_d hτ_diff ⟨_, hvi⟩
    have hchain : gτ (S t) * w t = 1 := by
      simpa [gτ, show τ ∘ S = id from funext hτS] using
        (hτ_diff.hasDerivAt.comp t hS_d).deriv.symm
    have h1 := integrable_fderiv_fst hDφ_cont hCφ ((μ t : ProbabilityMeasure E) : Measure E) t
    have hμeq : ((μ (τ (S t)) : ProbabilityMeasure E) : Measure E) =
        ((μ t : ProbabilityMeasure E) : Measure E) := by simp [hτS]
    have hvt_int : Integrable (v t) ((μ t : ProbabilityMeasure E) : Measure E) :=
      (hμeq ▸ hvi).smul (w t)
    have h2 : Integrable (fun x ↦ fderiv ℝ φ (t, x) (0, v t x))
        ((μ t : ProbabilityMeasure E) : Measure E) :=
      integrable_fderiv_snd hDφ_cont hCφ (hv_meas.comp measurable_prodMk_left) hvt_int t
    have hsp : w t * ∫ x, fderiv ℝ φ (t, x) (0, v' (S t) x)
          ∂((μ t : ProbabilityMeasure E) : Measure E) =
        ∫ x, fderiv ℝ φ (t, x) (0, v t x) ∂((μ t : ProbabilityMeasure E) : Measure E) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [← smul_eq_mul, ← map_smul]; simp [v])
    simp only [F, μ', hτS]
    rw [mul_add, ← mul_assoc, mul_comm (w t) (gτ (S t)), hchain, one_mul, hsp, ← integral_add h1 h2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      have hpair : ((1 : ℝ), v t x) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), v t x) := by ext <;> simp
      dsimp only; rw [hpair, map_add])

/-- **Full `AC¹` existence of a minimal-norm tangent velocity field (AGS08, Theorem 8.3.1).**
Let `μ : ℝ → TauCeti.WassersteinSpace 2 E` be a measurable curve that is absolutely continuous on
`[a, b]` (`a < b`), without requiring finite quadratic action `TauCeti.curveAction 2 μ a b ≠ ∞`.
Then there exists a velocity field `v : ℝ → E → E` solving the continuity equation on `(a, b)`
such that for almost every `t ∈ (a, b)`:
- `eLpNorm (v t) 2 (μ t) = TauCeti.metricDerivative μ t`, and
- `MemWassersteinTangentSpace (μ t) (v t)`. -/
theorem exists_tangentVelocity_of_absolutelyContinuousOnInterval
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {a b : ℝ} (hab : a < b)
    (hμ : AbsolutelyContinuousOnInterval μ a b) (hμm : Measurable μ) :
    ∃ v : ℝ → E → E,
      TauCeti.IsContinuityEquation
        (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) =
          TauCeti.metricDerivative μ t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        MemWassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) (v t)) := by
  have hμ_meas : Measurable (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) :=
    measurable_toMeasure_iff.2 hμm
  have hmd_aem : AEMeasurable (TauCeti.metricDerivative μ) (volume.restrict (Ioo a b)) := by
    have hm := hμ.aemeasurable_metricDerivative
    rwa [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hm
  let m₀ : ℝ → ℝ≥0∞ := hmd_aem.mk (TauCeti.metricDerivative μ)
  have hm₀_meas : Measurable m₀ := hmd_aem.measurable_mk
  have hm₀_ae : m₀ =ᵐ[volume.restrict (Ioo a b)] TauCeti.metricDerivative μ :=
    hmd_aem.ae_eq_mk.symm
  have hm₀_fin : ∫⁻ r in Ioo a b, m₀ r ≠ ∞ := by
    rw [lintegral_congr_ae hm₀_ae]
    simpa only [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] using
      hμ.lintegral_metricDerivative_lt_top.ne
  let g : ℝ → ℝ := (Ioo a b).indicator (fun r ↦ (m₀ r).toReal)
  have hg_int : Integrable g volume := IntegrableOn.integrable_indicator
    (integrable_toReal_of_lintegral_ne_top hm₀_meas.aemeasurable hm₀_fin) measurableSet_Ioo
  let w : ℝ → ℝ := fun r ↦ 1 + g r
  have hw_meas : Measurable w :=
    measurable_const.add (hm₀_meas.ennreal_toReal.indicator measurableSet_Ioo)
  have hw_ge (r : ℝ) : 1 ≤ w r :=
    le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) r)
  have hw_loc : LocallyIntegrable w volume :=
    (locallyIntegrable_const 1).add hg_int.locallyIntegrable
  let S : ℝ → ℝ := fun t ↦ ∫ r in a..t, w r
  have hw_int (c d : ℝ) : IntervalIntegrable w volume c d := intervalIntegrable_iff.2
    ((hw_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hS_sub (t₁ t₂ : ℝ) : S t₂ - S t₁ = ∫ r in t₁..t₂, w r :=
    intervalIntegral.integral_interval_sub_left (hw_int a t₂) (hw_int a t₁)
  have hS_ge (t₁ t₂ : ℝ) (h : t₁ ≤ t₂) : t₂ - t₁ ≤ S t₂ - S t₁ := by
    rw [hS_sub]
    calc t₂ - t₁ = ∫ _ in t₁..t₂, (1 : ℝ) := by simp
      _ ≤ ∫ r in t₁..t₂, w r :=
          intervalIntegral.integral_mono_on h intervalIntegrable_const (hw_int t₁ t₂)
            fun r _ ↦ hw_ge r
  have hS_strict : StrictMono S := fun t₁ t₂ h ↦ by linarith [hS_ge t₁ t₂ h.le]
  have hS_cont : Continuous S := intervalIntegral.continuous_primitive (fun c d ↦ hw_int c d) a
  have hSa : S a = 0 := intervalIntegral.integral_same
  set L : ℝ := S b
  have hL : 0 < L := hSa ▸ hS_strict hab
  have hS_surj : Function.Surjective S := hS_cont.surjective
    (Filter.tendsto_atTop.2 fun M ↦ (eventually_ge_atTop (max a (a + M))).mono fun t ht ↦ by
      linarith [hS_ge a t ((le_max_left _ _).trans ht), (le_max_right _ _).trans ht, hSa])
    (tendsto_atBot.2 fun M ↦ (eventually_le_atBot (min a (a + M))).mono fun t ht ↦ by
      linarith [hS_ge t a (ht.trans (min_le_left _ _)), ht.trans (min_le_right _ _), hSa])
  let eS : ℝ ≃ ℝ := Equiv.ofBijective S ⟨hS_strict.injective, hS_surj⟩
  let τ : ℝ → ℝ := eS.symm
  have hτS (t : ℝ) : τ (S t) = t := eS.symm_apply_apply t
  have hSτ (σ : ℝ) : S (τ σ) = σ := eS.apply_symm_apply σ
  have hτ_mono : StrictMono τ := fun σ₁ σ₂ h ↦ by
    by_contra hle; push Not at hle; linarith [hS_strict.monotone hle, hSτ σ₁, hSτ σ₂]
  have hτ_0 : τ 0 = a := by rw [← hSa, hτS]
  have hτ_L : τ L = b := hτS b
  have hτ_lip : LipschitzWith 1 τ := LipschitzWith.of_dist_le_mul fun σ₁ σ₂ ↦ by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    wlog hle : σ₁ ≤ σ₂ generalizing σ₁ σ₂
    · rw [abs_sub_comm (τ σ₁), abs_sub_comm σ₁]; exact this σ₂ σ₁ (le_of_not_ge hle)
    have hτle : τ σ₁ ≤ τ σ₂ := hτ_mono.monotone hle
    rw [abs_of_nonpos (sub_nonpos.2 hτle), abs_of_nonpos (sub_nonpos.2 hle), neg_sub, neg_sub]
    simpa only [hSτ] using hS_ge (τ σ₁) (τ σ₂) hτle
  let μ' : ℝ → TauCeti.WassersteinSpace 2 E := fun σ ↦ μ (τ σ)
  have hμ'_lip : LipschitzOnWith 1 μ' (Icc 0 L) := fun σ₁ hσ₁ σ₂ hσ₂ ↦ by
    wlog hle : σ₁ ≤ σ₂ generalizing σ₁ σ₂
    · rw [edist_comm (μ' σ₁), edist_comm σ₁]; exact this σ₂ hσ₂ σ₁ hσ₁ (le_of_not_ge hle)
    have ht₁₂ : τ σ₁ ≤ τ σ₂ := hτ_mono.monotone hle
    have hsub : Ioo (τ σ₁) (τ σ₂) ⊆ Ioo a b :=
      Ioo_subset_Ioo (hτ_0 ▸ hτ_mono.monotone hσ₁.1) (hτ_L ▸ hτ_mono.monotone hσ₂.2)
    calc edist (μ' σ₁) (μ' σ₂)
        ≤ ∫⁻ r in Ι (τ σ₁) (τ σ₂), TauCeti.metricDerivative μ r :=
          hμ.edist_le_lintegral_metricDerivative
            (uIcc_of_le hab.le ▸ ⟨hτ_0 ▸ hτ_mono.monotone hσ₁.1, hτ_L ▸ hτ_mono.monotone hσ₁.2⟩)
            (uIcc_of_le hab.le ▸ ⟨hτ_0 ▸ hτ_mono.monotone hσ₂.1, hτ_L ▸ hτ_mono.monotone hσ₂.2⟩)
      _ = ∫⁻ r in Ioo (τ σ₁) (τ σ₂), m₀ r := by
          rw [uIoc_of_le ht₁₂, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact (lintegral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hm₀_ae)).symm
      _ ≤ ∫⁻ r in Ioo (τ σ₁) (τ σ₂), ENNReal.ofReal (w r) := by
          refine lintegral_mono_ae ?_
          filter_upwards
            [ae_lt_top hm₀_meas (ne_top_of_le_ne_top hm₀_fin (lintegral_mono_set hsub)),
             ae_restrict_mem measurableSet_Ioo] with r hr_lt hr_mem
          rw [← ENNReal.ofReal_toReal hr_lt.ne]
          exact ENNReal.ofReal_le_ofReal (by simp [w, g, hsub hr_mem])
      _ = ENNReal.ofReal (∫ r in (τ σ₁)..(τ σ₂), w r) := by
          rw [intervalIntegral.integral_of_le ht₁₂, integral_Ioc_eq_integral_Ioo,
            ofReal_integral_eq_lintegral_ofReal
              ((hw_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self)
              (ae_of_all _ fun r ↦ zero_le_one.trans (hw_ge r))]
      _ = (1 : ℝ≥0) * edist σ₁ σ₂ := by
          rw [← hS_sub, hSτ, hSτ, edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hle),
            neg_sub, ENNReal.coe_one, one_mul]
  have hμ'_ac : AbsolutelyContinuousOnInterval μ' 0 L :=
    (uIcc_of_le hL.le ▸ hμ'_lip).absolutelyContinuousOnInterval
  have hμ'_act : TauCeti.curveAction 2 μ' 0 L ≠ ∞ := by
    rw [TauCeti.curveAction_def, uIoc_of_le hL.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := L)) ?_
    calc ∫⁻ σ in Ioo 0 L, TauCeti.metricDerivative μ' σ ^ (2 : ℝ)
        ≤ ∫⁻ _ in Ioo 0 L, (1 : ℝ≥0∞) := setLIntegral_mono' measurableSet_Ioo fun σ hσ ↦ by
          simpa using ENNReal.rpow_le_rpow
            (hμ'_lip.metricDerivative_le (Icc_mem_nhds hσ.1 hσ.2)) (by norm_num : (0 : ℝ) ≤ 2)
      _ = ENNReal.ofReal L := by simp [Real.volume_Ioo]
  obtain ⟨v', hc', hspeed', htan'⟩ := exists_tangentVelocity_of_curveAction_ne_top hL hμ'_ac
    (hμm.comp hτ_lip.continuous.measurable) hμ'_act
  let v : ℝ → E → E := fun t x ↦ w t • v' (S t) x
  have hmapS : ((volume.restrict (Ioo a b)).withDensity (fun r ↦ ENNReal.ofReal (w r))).map S =
      volume.restrict (Ioo 0 L) := map_withDensity_eq_restrict_Ioo_of_ge_one hab hw_ge hw_loc
  have hS_deriv : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt S (w t) t :=
    (ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hw_loc)).mono fun _ ht ↦ ht a
  have hc := isContinuityEquation_of_reparam hw_meas hw_ge hS_cont hS_deriv hτS hSτ
    hτ_mono hτ_lip hτ_0 hτ_L hmapS hμ_meas hc'
  have hspeed : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) =
        TauCeti.metricDerivative μ t := by
    have hS_tendsto : ∀ᵐ t ∂volume.restrict (Ioo a b),
        Tendsto (fun s ↦ edist (S s) (S t) / edist s t) (𝓝[≠] t) (𝓝 (ENNReal.ofReal (w t))) :=
      (ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hw_loc)).mono fun t ht ↦ by
        simpa only [Real.eNorm_eq_ofReal (zero_le_one.trans (hw_ge t))] using
          (ht a).tendsto_edist_div
    have hμ_tendsto : ∀ᵐ t ∂volume.restrict (Ioo a b),
        Tendsto (fun s ↦ edist (μ s) (μ t) / edist s t) (𝓝[≠] t)
          (𝓝 (TauCeti.metricDerivative μ t)) :=
      (ae_restrict_iff' measurableSet_Ioo).2 <| hμ.ae_tendsto_metricDerivative.mono fun _ ht hm ↦
        ht (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hm)
    have hμ'_tendsto : ∀ᵐ σ ∂volume.restrict (Ioo 0 L),
        Tendsto (fun s ↦ edist (μ' s) (μ' σ) / edist s σ) (𝓝[≠] σ)
          (𝓝 (TauCeti.metricDerivative μ' σ)) :=
      (ae_restrict_iff' measurableSet_Ioo).2 <| hμ'_ac.ae_tendsto_metricDerivative.mono fun _ h hm ↦
        h (uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hm)
    filter_upwards [hS_tendsto, hμ_tendsto,
      ae_comp_of_map_withDensity_eq hS_cont.measurable hw_ge hmapS hμ'_tendsto,
      ae_comp_of_map_withDensity_eq hS_cont.measurable hw_ge hmapS hspeed']
      with t hSt hμt hμ't hspt
    have hw_ne0 : ENNReal.ofReal (w t) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith [hw_ge t])).ne'
    have hw_netop : ENNReal.ofReal (w t) ≠ ∞ := ENNReal.ofReal_ne_top
    have hS_map : Tendsto S (𝓝[≠] t) (𝓝[≠] (S t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hS_cont.tendsto t).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hs ↦ hS_strict.injective.ne hs)
    have hquot_eq : (fun s ↦ edist (μ' (S s)) (μ' (S t)) / edist (S s) (S t)) =ᶠ[𝓝[≠] t]
        fun s ↦ (edist (μ s) (μ t) / edist s t) / (edist (S s) (S t) / edist s t) := by
      filter_upwards [self_mem_nhdsWithin] with s (hst : s ≠ t)
      have hd0 : edist s t ≠ 0 := (edist_pos.2 hst).ne'
      have hdtop : edist s t ≠ ∞ := edist_ne_top s t
      have hSd0 : edist (S s) (S t) ≠ 0 := (edist_pos.2 (hS_strict.injective.ne hst)).ne'
      simp only [μ', hτS, ENNReal.div_eq_inv_mul]
      rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.2 hdtop)) (Or.inr hSd0), inv_inv]
      calc (edist (S s) (S t))⁻¹ * edist (μ s) (μ t)
          = (edist (S s) (S t))⁻¹ * (edist s t * (edist s t)⁻¹ * edist (μ s) (μ t)) := by
              rw [ENNReal.mul_inv_cancel hd0 hdtop, one_mul]
        _ = (edist s t * (edist (S s) (S t))⁻¹) * ((edist s t)⁻¹ * edist (μ s) (μ t)) := by ring
    have hmd_eq : TauCeti.metricDerivative μ' (S t) =
        TauCeti.metricDerivative μ t / ENNReal.ofReal (w t) :=
      tendsto_nhds_unique (hμ't.comp hS_map)
        ((ENNReal.Tendsto.div hμt (Or.inr hw_ne0) hSt (Or.inl hw_netop)).congr' hquot_eq.symm)
    have hμeq : ((μ' (S t) : ProbabilityMeasure E) : Measure E) =
        ((μ t : ProbabilityMeasure E) : Measure E) := by simp [μ', hτS]
    rw [show v t = w t • v' (S t) from rfl, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal (zero_le_one.trans (hw_ge t)), ← hμeq, hspt, hmd_eq, mul_comm,
      ENNReal.div_mul_cancel hw_ne0 hw_netop]
  have htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      MemWassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) (v t) := by
    filter_upwards [ae_comp_of_map_withDensity_eq hS_cont.measurable hw_ge hmapS htan']
      with t ht
    have hμeq : ((μ' (S t) : ProbabilityMeasure E) : Measure E) =
        ((μ t : ProbabilityMeasure E) : Measure E) := by simp [μ', hτS]
    exact (hμeq ▸ ht).smul (w t)
  exact ⟨v, hc, hspeed, htan⟩

end ArcLengthReparametrization

section UniquenessAndCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Uniqueness of minimal-norm velocity fields (AGS08, Theorem 8.3.1).** Along an absolutely
continuous curve `μ` in `TauCeti.WassersteinSpace 2 E` on `[a, b]`, any two velocity fields `v₁`
and `v₂` solving the continuity equation on `(a, b)` whose `L²(μₜ)` norms are bounded above by the
metric derivative `|μ'|(t)` almost everywhere coincide `μₜ`-almost everywhere for almost every
`t ∈ (a, b)`. -/
theorem ae_eq_of_isContinuityEquation_of_eLpNorm_le_metricDerivative
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v₁ v₂ : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc₁ : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v₁ a b)
    (hc₂ : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v₂ a b)
    (hv₁ : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v₁ t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (hv₂ : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v₂ t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      v₁ t =ᵐ[((μ t : ProbabilityMeasure E) : Measure E)] v₂ t := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨v₀, hc₀, hspeed₀, htan₀⟩ := exists_tangentVelocity_of_absolutelyContinuousOnInterval
    hab hμ (measurable_toMeasure_iff.1 hc₁.measurable)
  have hdiv₁ := ae_integral_fderiv_eq_of_isContinuityEquation hc₁ hc₀
  have hdiv₂ := ae_integral_fderiv_eq_of_isContinuityEquation hc₂ hc₀
  have hmd_lt : ∀ᵐ t ∂volume.restrict (Ioo a b), TauCeti.metricDerivative μ t < ∞ := by
    have hm := hμ.aemeasurable_metricDerivative
    have hfin := hμ.lintegral_metricDerivative_lt_top.ne
    rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hm hfin
    exact ae_lt_top' hm hfin
  filter_upwards [hv₁, hv₂, hspeed₀, htan₀, hdiv₁, hdiv₂, hmd_lt]
    with t hle₁ hle₂ hsp₀ htn₀ hd₁ hd₂ hlt
  let μt : Measure E := ((μ t : ProbabilityMeasure E) : Measure E)
  have hw₀ : MemLp (v₀ t) 2 μt := htn₀.memLp
  have hw₁ : MemLp (v₁ t) 2 μt := (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hle₁.trans_lt hlt)
  have hw₂ : MemLp (v₂ t) 2 μt := (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hle₂.trans_lt hlt)
  have hproj : (TauCeti.wassersteinTangentSpace μt).starProjection (hw₀.toLp (v₀ t)) =
      hw₀.toLp (v₀ t) :=
    Submodule.starProjection_eq_self_iff.2 htn₀.toLp_mem
  have heq (u : ℝ → E → E) (hwu : MemLp (u t) 2 μt)
      (hleu : eLpNorm (u t) 2 μt ≤ TauCeti.metricDerivative μ t)
      (hdu : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∫ x, fderiv ℝ φ x (u t x) ∂μt = ∫ x, fderiv ℝ φ x (v₀ t x) ∂μt) :
      hwu.toLp (u t) = hw₀.toLp (v₀ t) := by
    have hdiv : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∫ x, fderiv ℝ φ x ((hwu.toLp (u t)) x) ∂μt =
          ∫ x, fderiv ℝ φ x ((hw₀.toLp (v₀ t)) x) ∂μt := fun φ hφ hφc ↦ by
      have hL : ∫ x, fderiv ℝ φ x ((hwu.toLp (u t)) x) ∂μt = ∫ x, fderiv ℝ φ x (u t x) ∂μt :=
        integral_congr_ae (hwu.coeFn_toLp.mono fun x hx ↦ congrArg (fderiv ℝ φ x) hx)
      have hR : ∫ x, fderiv ℝ φ x ((hw₀.toLp (v₀ t)) x) ∂μt = ∫ x, fderiv ℝ φ x (v₀ t x) ∂μt :=
        integral_congr_ae (hw₀.coeFn_toLp.mono fun x hx ↦ congrArg (fderiv ℝ φ x) hx)
      rw [hL, hR]
      exact hdu φ hφ hφc
    have hnorm : ‖hwu.toLp (u t)‖ ≤
        ‖(TauCeti.wassersteinTangentSpace μt).starProjection (hw₀.toLp (v₀ t))‖ := by
      rw [hproj, Lp.norm_toLp, Lp.norm_toLp]
      change (eLpNorm (u t) 2 μt).toReal ≤
        (eLpNorm (v₀ t) 2 ((μ t : ProbabilityMeasure E) : Measure E)).toReal
      rw [hsp₀]
      exact ENNReal.toReal_mono hlt.ne hleu
    exact (TauCeti.eq_starProjection_wassersteinTangentSpace_of_norm_le hdiv hnorm).trans hproj
  have hlp_eq : hw₁.toLp (v₁ t) = hw₂.toLp (v₂ t) :=
    (heq v₁ hw₁ hle₁ hd₁).trans (heq v₂ hw₂ hle₂ hd₂).symm
  exact (MemLp.toLp_eq_toLp_iff hw₁ hw₂).1 hlp_eq

/-- Along an absolutely continuous curve `μ` in `TauCeti.WassersteinSpace 2 E` solving the
continuity equation with velocity `v` on `(a, b)`, if `v t` belongs to the Wasserstein tangent
space at `μₜ` almost everywhere, then `‖v t‖_{L²(μₜ)} = |μ'|(t)` almost everywhere on
`(a, b)`. -/
theorem ae_eLpNorm_eq_metricDerivative_of_ae_memWassersteinTangentSpace
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      MemWassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) (v t)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) =
        TauCeti.metricDerivative μ t := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨v₀, hc₀, hspeed₀, htan₀⟩ := exists_tangentVelocity_of_absolutelyContinuousOnInterval
    hab hμ (measurable_toMeasure_iff.1 hc.measurable)
  have hdiv := ae_integral_fderiv_eq_of_isContinuityEquation hc hc₀
  filter_upwards [htan, hspeed₀, htan₀, hdiv] with t htn hsp₀ htn₀ hd
  let μt : Measure E := ((μ t : ProbabilityMeasure E) : Measure E)
  have hw : MemLp (v t) 2 μt := htn.memLp
  have hw₀ : MemLp (v₀ t) 2 μt := htn₀.memLp
  have horth : hw.toLp (v t) - hw₀.toLp (v₀ t) ∈ (TauCeti.wassersteinTangentSpace μt)ᗮ := by
    refine TauCeti.sub_mem_orthogonal_wassersteinTangentSpace_iff.2 fun φ hφ hφc ↦ ?_
    have hL : ∫ x, fderiv ℝ φ x ((hw.toLp (v t)) x) ∂μt = ∫ x, fderiv ℝ φ x (v t x) ∂μt :=
      integral_congr_ae (hw.coeFn_toLp.mono fun x hx ↦ congrArg (fderiv ℝ φ x) hx)
    have hR : ∫ x, fderiv ℝ φ x ((hw₀.toLp (v₀ t)) x) ∂μt = ∫ x, fderiv ℝ φ x (v₀ t x) ∂μt :=
      integral_congr_ae (hw₀.coeFn_toLp.mono fun x hx ↦ congrArg (fderiv ℝ φ x) hx)
    rw [hL, hR]
    exact hd φ hφ hφc
  have hmem : hw.toLp (v t) - hw₀.toLp (v₀ t) ∈ TauCeti.wassersteinTangentSpace μt :=
    Submodule.sub_mem _ htn.toLp_mem htn₀.toLp_mem
  have hdiff_zero : hw.toLp (v t) - hw₀.toLp (v₀ t) = 0 :=
    inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hmem horth)
  have hvae : v t =ᵐ[μt] v₀ t := (MemLp.toLp_eq_toLp_iff hw hw₀).1 (sub_eq_zero.1 hdiff_zero)
  rw [eLpNorm_congr_ae hvae, hsp₀]

/-- **Tangent-space characterization of minimal-norm velocity fields (AGS08, Proposition 8.4.5).**
Along an absolutely continuous curve `μ` in `TauCeti.WassersteinSpace 2 E` solving the continuity
equation with velocity `v` on `(a, b)`, `‖v t‖_{L²(μₜ)} ≤ |μ'|(t)` almost everywhere on `(a, b)`
if and only if `v t` belongs to the Wasserstein tangent space at `μₜ` almost everywhere on
`(a, b)`. -/
theorem ae_eLpNorm_le_metricDerivative_iff_ae_memWassersteinTangentSpace
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : AbsolutelyContinuousOnInterval μ a b)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b) :
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
        TauCeti.metricDerivative μ t) ↔
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      MemWassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) (v t)) := by
  refine ⟨fun hle ↦ ?_, fun htan ↦ ?_⟩
  · rcases le_or_gt b a with hba | hab
    · simp [Ioo_eq_empty_of_le hba]
    obtain ⟨v₀, hc₀, hspeed₀, htan₀⟩ := exists_tangentVelocity_of_absolutelyContinuousOnInterval
      hab hμ (measurable_toMeasure_iff.1 hc.measurable)
    have huniq := ae_eq_of_isContinuityEquation_of_eLpNorm_le_metricDerivative hμ hc hc₀ hle
      (hspeed₀.mono fun _ h ↦ h.le)
    filter_upwards [huniq, htan₀] with t htv htn₀
    exact htn₀.congr_ae htv.symm
  · filter_upwards [ae_eLpNorm_eq_metricDerivative_of_ae_memWassersteinTangentSpace hμ hc htan]
      with t ht
    exact ht.le

end UniquenessAndCharacterization

section OpenInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma exists_seq_upper_of_isOpen_convex {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∃ b : ℕ → ℝ, StrictMono b ∧ (∀ n, x₀ < b n) ∧ (∀ n, b n ∈ I) ∧
      (∀ x ∈ I, ∃ n, x < b n) := by
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.1 hI_open x₀ hx₀
  by_cases hup : BddAbove I
  · set β : ℝ := sSup I
    have hxr : x₀ + r / 2 ∈ I := hr (by
      simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_of_pos hr0] using
        half_lt_self hr0)
    have hβ_gt : x₀ < β := (lt_add_of_pos_right x₀ (half_pos hr0)).trans_le (le_csSup hup hxr)
    refine ⟨fun n ↦ β - (β - x₀) / (n + 2 : ℝ), ?_, ?_, ?_, ?_⟩
    · intro m n hmn
      have hdiv : (β - x₀) / (n + 2 : ℝ) < (β - x₀) / (m + 2 : ℝ) :=
        div_lt_div_of_pos_left (sub_pos.2 hβ_gt) (by positivity)
          (by exact_mod_cast Nat.add_lt_add_right hmn 2)
      linarith
    · intro n
      have hdiv : (β - x₀) / (n + 2 : ℝ) < β - x₀ :=
        div_lt_self (sub_pos.2 hβ_gt) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
      linarith
    · intro n
      have hlt : β - (β - x₀) / (n + 2 : ℝ) < β :=
        sub_lt_self β (div_pos (sub_pos.2 hβ_gt) (by positivity))
      obtain ⟨y, hyI, hy⟩ := (lt_csSup_iff hup ⟨x₀, hx₀⟩).1 hlt
      have hdiv : (β - x₀) / (n + 2 : ℝ) < β - x₀ :=
        div_lt_self (sub_pos.2 hβ_gt) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
      exact hI_conv.ordConnected.out hx₀ hyI ⟨by linarith, hy.le⟩
    · intro x hx
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.1 hI_open x hx
      have hxδ : x + δ / 2 ∈ I := hδ (by
        simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_of_pos hδ0] using
          half_lt_self hδ0)
      have hxβ : x < β := (lt_add_of_pos_right x (half_pos hδ0)).trans_le (le_csSup hup hxδ)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.2 hxβ) (sub_pos.2 hβ_gt))
      refine ⟨n, ?_⟩
      have h1 : (β - x₀) / (n + 2 : ℝ) ≤ (β - x₀) / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_left (sub_pos.2 hβ_gt).le (by positivity) (by linarith)
      have h2 : (β - x₀) / (n + 1 : ℝ) < β - x := by
        rw [div_lt_div_iff₀ (by positivity) (sub_pos.2 hβ_gt), one_mul] at hn
        rwa [div_lt_iff₀ (by positivity)]
      linarith
  · refine ⟨fun n ↦ x₀ + (n + 1 : ℝ), fun m n hmn ↦ by dsimp only; gcongr,
      fun n ↦ lt_add_of_pos_right x₀ (by positivity), fun n ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨y, hyI, hy⟩ := not_bddAbove_iff.1 hup (x₀ + (n + 1 : ℝ))
      exact hI_conv.ordConnected.out hx₀ hyI
        ⟨by linarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity], hy.le⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (x - x₀)
      exact ⟨n, by linarith⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma exists_exhaustion_Ioo_of_isOpen_convex {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) :
    ∃ a b : ℕ → ℝ, StrictAnti a ∧ StrictMono b ∧ (∀ n, a n < b n) ∧
      (∀ n, Icc (a n) (b n) ⊆ I) ∧ I = ⋃ n, Ioo (a n) (b n) := by
  obtain ⟨x₀, hx₀⟩ := hI_ne
  obtain ⟨b, hb_mono, hxb, hb_mem, hb_cov⟩ :=
    exists_seq_upper_of_isOpen_convex hI_open hI_conv hx₀
  have hI'_open : IsOpen (Neg.neg ⁻¹' I) := hI_open.preimage continuous_neg
  have hI'_conv : Convex ℝ (Neg.neg ⁻¹' I) := fun _ hx _ hy _ _ ha hb hab ↦ by
    simpa only [mem_preimage, smul_neg, neg_add_rev, add_comm] using hI_conv hx hy ha hb hab
  obtain ⟨b', hb'_mono, hxb', hb'_mem, hb'_cov⟩ :=
    exists_seq_upper_of_isOpen_convex hI'_open hI'_conv (x₀ := -x₀) (by simpa using hx₀)
  let a : ℕ → ℝ := fun n ↦ -b' n
  have ha_anti : StrictAnti a := fun m n hmn ↦ neg_lt_neg (hb'_mono hmn)
  have hax : ∀ n, a n < x₀ := fun n ↦ neg_lt.1 (hxb' n)
  have ha_mem : ∀ n, a n ∈ I := fun n ↦ by simpa [a] using hb'_mem n
  have hIcc : ∀ n, Icc (a n) (b n) ⊆ I :=
    fun n ↦ hI_conv.ordConnected.out (ha_mem n) (hb_mem n)
  refine ⟨a, b, ha_anti, hb_mono, fun n ↦ (hax n).trans (hxb n), hIcc, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨n₁, hn₁⟩ := hb'_cov (-x) (by simpa using hx)
    obtain ⟨n₂, hn₂⟩ := hb_cov x hx
    refine mem_iUnion.2 ⟨max n₁ n₂, ?_, ?_⟩
    · exact (ha_anti.antitone (le_max_left n₁ n₂)).trans_lt (neg_lt.1 hn₁)
    · exact hn₂.trans_le (hb_mono.monotone (le_max_right n₁ n₂))
  · exact iUnion_subset fun n ↦ Ioo_subset_Icc_self.trans (hIcc n)

/-- **Existence of a minimal-norm tangent velocity field on an open interval.** Let `I : Set ℝ`
be a nonempty open convex set, and let `μ : ℝ → TauCeti.WassersteinSpace 2 E` be a measurable
curve that is absolutely continuous on every compact subinterval `[a, b] ⊆ I` (`a < b`). Then
there exists a velocity field `v : ℝ → E → E` solving the continuity equation on every bounded open
subinterval `(a, b)` with `[a, b] ⊆ I`, satisfying `‖v t‖_{L²(μₜ)} = |μ'|(t)` almost everywhere
on `I`, and lying in `MemWassersteinTangentSpace (μₜ) (v t)` almost everywhere on `I`. -/
theorem exists_tangentVelocity_of_isOpen_convex
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} (hμm : Measurable μ)
    (hμ : ∀ a b, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b) :
    ∃ v : ℝ → E → E,
      (∀ a b, a < b → Icc a b ⊆ I →
        TauCeti.IsContinuityEquation
          (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b) ∧
      (∀ᵐ t ∂volume.restrict I,
        eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) =
          TauCeti.metricDerivative μ t) ∧
      (∀ᵐ t ∂volume.restrict I,
        MemWassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) (v t)) := by
  classical
  obtain ⟨a, b, ha_anti, hb_mono, hab, hIcc, hI_eq⟩ :=
    exists_exhaustion_Ioo_of_isOpen_convex hI_open hI_conv hI_ne
  let J : ℕ → Set ℝ := fun n ↦ Ioo (a n) (b n)
  have hJ_mono : Monotone J :=
    fun m n hmn ↦ Ioo_subset_Ioo (ha_anti.antitone hmn) (hb_mono.monotone hmn)
  have hex (n : ℕ) := exists_tangentVelocity_of_absolutelyContinuousOnInterval
    (hab n) (hμ _ _ (hab n) (hIcc n)) hμm
  choose vn hcn hspn htnn using hex
  let idx : ℝ → ℕ := fun t ↦ if h : ∃ n, t ∈ J n then Nat.find h else 0
  let v : ℝ → E → E := fun t x ↦ vn (idx t) t x
  have hidx_meas : Measurable idx := by
    refine measurable_to_countable' fun m ↦ ?_
    rcases m with _ | m
    · have h0 : idx ⁻¹' {0} = (⋃ n, J n)ᶜ ∪ J 0 := by
        ext t
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion, idx]
        split_ifs with h
        · constructor
          · intro hfind; right; exact hfind ▸ Nat.find_spec h
          · rintro (hnot | ht0)
            · exact absurd h hnot
            · exact Nat.eq_zero_of_le_zero (Nat.find_le ht0)
        · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ rfl⟩
      rw [h0]
      exact (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo).compl.union measurableSet_Ioo
    · have hm : idx ⁻¹' {m + 1} = J (m + 1) \ J m := by
        ext t
        simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, idx]
        split_ifs with h
        · constructor
          · intro hfind
            refine ⟨hfind ▸ Nat.find_spec h, fun htm ↦ ?_⟩
            have hle : Nat.find h ≤ m := Nat.find_le htm
            omega
          · rintro ⟨htm1, htm⟩
            have hmin : ∀ k < m + 1, t ∉ J k := fun k hk htk ↦
              htm (hJ_mono (Nat.le_of_lt_succ hk) htk)
            exact le_antisymm (Nat.find_le htm1) ((Nat.le_find_iff h (m + 1)).2 hmin)
        · exact ⟨fun h0 ↦ h0.elim, fun hmem ↦ absurd ⟨m + 1, hmem.1⟩ h⟩
      rw [hm]
      exact measurableSet_Ioo.diff measurableSet_Ioo
  have hv_meas : Measurable (uncurry v) := by
    intro s hs
    have hpre : uncurry v ⁻¹' s = ⋃ n, ((idx ∘ Prod.fst) ⁻¹' {n}) ∩ (uncurry (vn n) ⁻¹' s) := by
      ext ⟨t, x⟩
      simp only [mem_preimage, uncurry_apply_pair, mem_iUnion, mem_inter_iff, comp_apply,
        mem_singleton_iff, v]
      exact ⟨fun h ↦ ⟨idx t, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      ((hidx_meas.comp measurable_fst) (measurableSet_singleton n)).inter
        ((hcn n).measurable_velocity hs)
  have hagree (N : ℕ) : ∀ᵐ t ∂volume.restrict (J N),
      v t =ᵐ[((μ t : ProbabilityMeasure E) : Measure E)] vn N t := by
    have hpair (m : ℕ) : ∀ᵐ t ∂volume.restrict (J N),
        (m ≤ N ∧ t ∈ J m) → vn m t =ᵐ[((μ t : ProbabilityMeasure E) : Measure E)] vn N t := by
      by_cases hmn : m ≤ N
      · have huniq := ae_eq_of_isContinuityEquation_of_eLpNorm_le_metricDerivative
          (hμ _ _ (hab m) (hIcc m)) (hcn m)
          ((hcn N).mono (ha_anti.antitone hmn) (hb_mono.monotone hmn))
          (Filter.Eventually.mono (hspn m) fun _ h ↦ h.le)
          (Filter.Eventually.mono
            (ae_mono (Measure.restrict_mono (hJ_mono hmn) le_rfl) (hspn N)) fun _ h ↦ h.le)
        rw [ae_restrict_iff' measurableSet_Ioo] at huniq
        exact (ae_restrict_of_ae huniq).mono fun t ht ⟨_, htm⟩ ↦ ht htm
      · exact ae_of_all _ fun _ ⟨h, _⟩ ↦ absurd h hmn
    filter_upwards [ae_all_iff.2 hpair, ae_restrict_mem measurableSet_Ioo] with t ht htN
    have hex_t : ∃ n, t ∈ J n := ⟨N, htN⟩
    have hidx_eq : idx t = Nat.find hex_t := by simp only [idx]; split_ifs; rfl
    exact ht (idx t) ⟨hidx_eq ▸ Nat.find_le htN, hidx_eq ▸ Nat.find_spec hex_t⟩
  refine ⟨v, fun a₀ b₀ ha₀b₀ hsub ↦ ?_, ?_, ?_⟩
  · have ha₀ : a₀ ∈ I := hsub ⟨le_rfl, ha₀b₀.le⟩
    have hb₀ : b₀ ∈ I := hsub ⟨ha₀b₀.le, le_rfl⟩
    rw [hI_eq, mem_iUnion] at ha₀ hb₀
    obtain ⟨n₁, hn₁⟩ := ha₀
    obtain ⟨n₂, hn₂⟩ := hb₀
    set N : ℕ := max n₁ n₂
    have ha₀N : a₀ ∈ J N := hJ_mono (le_max_left n₁ n₂) hn₁
    have hb₀N : b₀ ∈ J N := hJ_mono (le_max_right n₁ n₂) hn₂
    have hcN := (hcn N).mono ha₀N.1.le hb₀N.2.le
    have hsubN : Ioo a₀ b₀ ⊆ J N := Ioo_subset_Ioo ha₀N.1.le hb₀N.2.le
    have hv_ae : ∀ᵐ t ∂volume.restrict (Ioo a₀ b₀),
        v t =ᵐ[((μ t : ProbabilityMeasure E) : Measure E)] vn N t :=
      ae_mono (Measure.restrict_mono hsubN le_rfl) (hagree N)
    refine ⟨measurable_toMeasure_iff.2 hμm, hv_meas, hcN.lintegral_measure_univ_lt_top, ?_,
      fun φ hφ hφc hφs ↦ ?_⟩
    · have heq : (∫⁻ t in Ioo a₀ b₀,
          ∫⁻ x, ‖v t x‖ₑ ∂((μ t : ProbabilityMeasure E) : Measure E)) =
          ∫⁻ t in Ioo a₀ b₀,
          ∫⁻ x, ‖vn N t x‖ₑ ∂((μ t : ProbabilityMeasure E) : Measure E) :=
        lintegral_congr_ae (Filter.Eventually.mono hv_ae fun t ht ↦
          lintegral_congr_ae (ht.fun_comp fun y ↦ ‖y‖ₑ))
      rw [heq]
      exact hcN.lintegral_lintegral_enorm_lt_top
    · have heq : (∫ t in Ioo a₀ b₀,
          ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂((μ t : ProbabilityMeasure E) : Measure E)) =
          ∫ t in Ioo a₀ b₀,
          ∫ x, fderiv ℝ φ (t, x) (1, vn N t x) ∂((μ t : ProbabilityMeasure E) : Measure E) :=
        integral_congr_ae (Filter.Eventually.mono hv_ae fun t ht ↦
          integral_congr_ae (Filter.Eventually.mono ht fun x hx ↦
            congrArg (fun y ↦ fderiv ℝ φ (t, x) (1, y)) hx))
      rw [heq]
      exact hcN.integral_integral_fderiv_eq_zero hφ hφc hφs
  · rw [hI_eq, ae_restrict_iUnion_iff]
    intro N
    filter_upwards [hagree N, hspn N] with t htv htsp
    rwa [eLpNorm_congr_ae htv]
  · rw [hI_eq, ae_restrict_iUnion_iff]
    intro N
    filter_upwards [hagree N, htnn N] with t htv httn
    exact httn.congr_ae htv.symm

/-- **Open-interval uniqueness of minimal-norm velocity fields (AGS08, Theorem 8.3.1).** Along a
curve `μ` on a nonempty open convex set `I ⊆ ℝ` that is locally absolutely continuous on `I`, any
two velocity fields solving the continuity equation on all `[a, b] ⊆ I` (`a < b`) with
`‖vᵢ t‖_{L²(μₜ)} ≤ |μ'|(t)` almost everywhere on `I` agree `μₜ`-a.e. for almost every `t ∈ I`. -/
theorem ae_eq_of_isContinuityEquation_of_eLpNorm_le_metricDerivative_of_isOpen_convex
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v₁ v₂ : ℝ → E → E}
    (hμ : ∀ a b, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc₁ : ∀ a b, a < b → Icc a b ⊆ I → TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v₁ a b)
    (hc₂ : ∀ a b, a < b → Icc a b ⊆ I → TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v₂ a b)
    (hv₁ : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v₁ t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (hv₂ : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v₂ t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t) :
    ∀ᵐ t ∂volume.restrict I,
      v₁ t =ᵐ[((μ t : ProbabilityMeasure E) : Measure E)] v₂ t := by
  obtain ⟨a, b, -, -, hab, hIcc, hI_eq⟩ :=
    exists_exhaustion_Ioo_of_isOpen_convex hI_open hI_conv hI_ne
  rw [hI_eq, ae_restrict_iUnion_iff]
  intro n
  exact ae_eq_of_isContinuityEquation_of_eLpNorm_le_metricDerivative
    (hμ _ _ (hab n) (hIcc n)) (hc₁ _ _ (hab n) (hIcc n)) (hc₂ _ _ (hab n) (hIcc n))
    (ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans (hIcc n)) le_rfl) hv₁)
    (ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans (hIcc n)) le_rfl) hv₂)

/-- **Open-interval metric speed of tangent velocity fields.** Along a locally absolutely
continuous curve `μ` on a nonempty open convex set `I ⊆ ℝ` solving the continuity equation on all
`[a, b] ⊆ I` (`a < b`) with velocity `v`, if `MemWassersteinTangentSpace (μₜ) (v t)` almost
everywhere on `I`, then `‖v t‖_{L²(μₜ)} = |μ'|(t)` almost everywhere on `I`. -/
theorem ae_eLpNorm_eq_metricDerivative_of_ae_memWassersteinTangentSpace_of_isOpen_convex
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b, a < b → Icc a b ⊆ I → TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (htan : ∀ᵐ t ∂volume.restrict I,
      MemWassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) (v t)) :
    ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) =
        TauCeti.metricDerivative μ t := by
  obtain ⟨a, b, -, -, hab, hIcc, hI_eq⟩ :=
    exists_exhaustion_Ioo_of_isOpen_convex hI_open hI_conv hI_ne
  rw [hI_eq, ae_restrict_iUnion_iff]
  intro n
  exact ae_eLpNorm_eq_metricDerivative_of_ae_memWassersteinTangentSpace
    (hμ _ _ (hab n) (hIcc n)) (hc _ _ (hab n) (hIcc n))
    (ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans (hIcc n)) le_rfl) htan)

/-- **Open-interval tangent-space characterization (AGS08, Proposition 8.4.5).** Along a locally
absolutely continuous curve `μ` on a nonempty open convex set `I ⊆ ℝ` solving the continuity
equation on all `[a, b] ⊆ I` (`a < b`) with velocity `v`, `‖v t‖_{L²(μₜ)} ≤ |μ'|(t)` almost
everywhere on `I` if and only if `MemWassersteinTangentSpace (μₜ) (v t)` almost everywhere on
`I`. -/
theorem ae_eLpNorm_le_metricDerivative_iff_ae_memWassersteinTangentSpace_of_isOpen_convex
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b, a < b → Icc a b ⊆ I → TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b) :
    (∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t) ↔
    (∀ᵐ t ∂volume.restrict I,
      MemWassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) (v t)) := by
  obtain ⟨a, b, -, -, hab, hIcc, hI_eq⟩ :=
    exists_exhaustion_Ioo_of_isOpen_convex hI_open hI_conv hI_ne
  rw [hI_eq, ae_restrict_iUnion_iff, ae_restrict_iUnion_iff]
  exact forall_congr' fun n ↦ ae_eLpNorm_le_metricDerivative_iff_ae_memWassersteinTangentSpace
    (hμ _ _ (hab n) (hIcc n)) (hc _ _ (hab n) (hIcc n))

end OpenInterval

end MeasureTheory
