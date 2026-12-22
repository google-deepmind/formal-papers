/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.CharacteristicFlow.LocalODE
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint

/-!
# Space-Time Mollification and Smooth-Flow Duhamel Estimate

This module provides the space-time mollification and smooth-flow Duhamel infrastructure used in
the characteristic-flow representation theorem for the continuity equation on finite-dimensional
real normed spaces:

1. **Local Carathéodory regularity and composition integrability**:
   `MeasureTheory.ae_continuous_of_isLocalCaratheodoryField` and
   `MeasureTheory.integrableOn_comp_of_isLocalCaratheodoryField`.
2. **Space-time mollification and compact-net $L^1$ approximation**: local integrability of the
   time-restricted field `(Icc a b).indicator v` (`MeasureTheory.locallyIntegrable_indicator_Icc`),
   the space-time mollifier `MeasureTheory.stMollify`, its smoothness
   (`MeasureTheory.contDiff_stMollify`), support bound
   (`MeasureTheory.stMollify_eq_zero_of_notMem`), $L^\infty$ and Lipschitz bounds
   (`MeasureTheory.norm_stMollify_le`, `MeasureTheory.norm_stMollify_sub_le`), indicator
   convolution mass identity (`MeasureTheory.integral_normed_convolution_indicator_eq`), and
   compact-net $L^1$ approximation (`MeasureTheory.exists_dom_stMollify_sub_lt`).
3. **Smooth-flow Duhamel estimate** (`MeasureTheory.smooth_flow_duhamel`): for a compactly
   supported-in-time $C^1$ vector field `w`, bounds the error between `∫ χ ψ dν_{t₁}` and
   the pullback along `ODE.nonautFlow w a b a · t₁` in terms of `‖v - w‖` weighted by `χ`.

## Main declarations

* `MeasureTheory.ae_continuous_of_isLocalCaratheodoryField`
* `MeasureTheory.integrableOn_comp_of_isLocalCaratheodoryField`
* `MeasureTheory.locallyIntegrable_indicator_Icc`
* `MeasureTheory.stMollify`, `MeasureTheory.stMollify_def`, `MeasureTheory.contDiff_stMollify`,
  `MeasureTheory.stMollify_eq_zero_of_notMem`, `MeasureTheory.norm_stMollify_le`,
  `MeasureTheory.norm_stMollify_sub_le`, `MeasureTheory.integral_normed_convolution_indicator_eq`,
  `MeasureTheory.exists_dom_stMollify_sub_lt`
* `MeasureTheory.smooth_flow_duhamel`

## References

* Nicholas Karris, Evangelos A. Nikitopoulos, Ioannis G. Kevrekidis, Seungjoon Lee, Alexander
  Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle
  Systems*, arXiv:2408.01857 (2025) (source licensed under CC BY 4.0).
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff Convolution ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Space-Time Mollification and Compact-Net $L^1$ Approximation -/

section CaratheodoryHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- A local Carathéodory vector field `v` on `[a, b]` is spatially continuous `v t : E → E` for
Lebesgue-almost every `t ∈ (a, b)`. -/
theorem ae_continuous_of_isLocalCaratheodoryField {v : ℝ → E → E} {a b : ℝ}
    (hv : ODE.IsLocalCaratheodoryField v a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), Continuous (v t) := by
  have hall : ∀ k : ℕ, ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ closedBall (0 : E) (k + 1),
        ∀ y ∈ closedBall (0 : E) (k + 1), ‖v t x - v t y‖ ≤ L * ‖x - y‖ := fun k ↦ by
    obtain ⟨L, _, hLip⟩ := hv.exists_ae_lipschitzOn (isCompact_closedBall (0 : E) (k + 1))
    filter_upwards [hLip] with t ht
    exact ⟨max (L t) 0, le_max_right _ _, fun x hx y hy ↦
      (ht x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with t ht
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  obtain ⟨L, hL0, hLip⟩ := ht k
  have hcontOn : ContinuousOn (v t) (closedBall (0 : E) (k + 1)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun y hy z hz ↦ ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0]
    exact hLip y hy z hz
  have hmem : closedBall (0 : E) (k + 1) ∈ 𝓝 x := by
    refine mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
    rw [mem_ball_zero_iff]
    linarith
  exact hcontOn.continuousAt hmem

/-- Composition of a local Carathéodory vector field `v` on `[a, b]` with a continuous curve `γ`
on a compact subinterval `[c, d] ⊆ [a, b]` is Bochner integrable on `[c, d]`. -/
theorem integrableOn_comp_of_isLocalCaratheodoryField [BorelSpace E] {v : ℝ → E → E}
    {a b c d : ℝ} (hv : ODE.IsLocalCaratheodoryField v a b) (hsub : Icc c d ⊆ Icc a b)
    {γ : ℝ → E} (hγ : ContinuousOn γ (Icc c d)) :
    IntegrableOn (fun s ↦ v s (γ s)) (Icc c d) := by
  rcases lt_or_ge d c with hdc | hcd
  · simp [IntegrableOn, Icc_eq_empty (not_le_of_gt hdc)]
  obtain ⟨R, hR_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  let R' := max R 0
  have hc : ODE.IsGlobalCaratheodoryField (fun t x ↦ v t (TauCeti.radialRetraction R' x)) c d :=
    (hv.isGlobalCaratheodoryField_clamp (le_max_right R 0)).mono hsub
  refine (hc.integrableOn_comp hcd hγ).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
  change v s (TauCeti.radialRetraction R' (γ s)) = v s (γ s)
  rw [TauCeti.radialRetraction_of_norm_le ((hR_bd s hs).trans (le_max_left _ _))]

end CaratheodoryHelpers

section Mollification

section KernelHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Product bump kernel `(s, y) ↦ η.normed volume s * ρ.normed m y` on `ℝ × E`. -/
private noncomputable def prodBumpKernel (m : Measure E) (η : ContDiffBump (0 : ℝ))
    (ρ : ContDiffBump (0 : E)) (p : ℝ × E) : ℝ :=
  η.normed volume p.1 * ρ.normed m p.2

private lemma contDiff_prodBumpKernel (m : Measure E)
    (η : ContDiffBump (0 : ℝ)) (ρ : ContDiffBump (0 : E)) :
    ContDiff ℝ ∞ (prodBumpKernel m η ρ) :=
  (η.contDiff_normed.comp contDiff_fst).mul (ρ.contDiff_normed.comp contDiff_snd)

private lemma hasCompactSupport_prodBumpKernel [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    (η : ContDiffBump (0 : ℝ)) (ρ : ContDiffBump (0 : E)) :
    HasCompactSupport (prodBumpKernel m η ρ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : ℝ) η.rOut).prod (isCompact_closedBall (0 : E) ρ.rOut))
    fun p hp ↦ ?_
  simp only [Function.mem_support, prodBumpKernel, mul_ne_zero_iff] at hp
  have h1 : p.1 ∈ ball (0 : ℝ) η.rOut := by
    rw [← η.support_normed_eq (μ := volume)]
    exact hp.1
  have h2 : p.2 ∈ ball (0 : E) ρ.rOut := by
    rw [← ρ.support_normed_eq (μ := m)]
    exact hp.2
  exact ⟨ball_subset_closedBall h1, ball_subset_closedBall h2⟩

end KernelHelpers

section MollifyDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma measurable_uncurry_indicator_Icc {v : ℝ → E → E} {a b : ℝ}
    (hvm : Measurable (uncurry v)) :
    Measurable (uncurry ((Icc a b).indicator v)) := by
  have heq : uncurry ((Icc a b).indicator v) =
      fun p : ℝ × E ↦ if p.1 ∈ Icc a b then v p.1 p.2 else 0 := by
    ext ⟨t, x⟩
    by_cases h : t ∈ Icc a b <;> simp [h]
  rw [heq]
  exact Measurable.ite (measurable_fst measurableSet_Icc) hvm measurable_const

/-- Local integrability of the zero-extended vector field `uncurry ((Icc a b).indicator v)` on
`ℝ × E` with respect to `volume.prod m` whenever `v` is dominated by an `L¹([a, b])` envelope
`M`. -/
theorem locallyIntegrable_indicator_Icc {v : ℝ → E → E} {M : ℝ → ℝ} {a b : ℝ}
    (m : Measure E) [m.IsAddHaarMeasure]
    (hvm : Measurable (uncurry v)) (hM : IntegrableOn M (Icc a b))
    (hM_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x : E, ‖v t x‖ ≤ M t) :
    LocallyIntegrable (uncurry ((Icc a b).indicator v)) (volume.prod m) := by
  have hv_meas : Measurable (uncurry ((Icc a b).indicator v)) :=
    measurable_uncurry_indicator_Icc hvm
  have hM_ind : Integrable ((Icc a b).indicator M) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hM
  have hM_ae : ∀ᵐ t ∂volume, ∀ x : E,
      ‖(Icc a b).indicator v t x‖ ≤ (Icc a b).indicator M t := by
    have hIcc : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x : E, ‖v t x‖ ≤ M t := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    rw [ae_restrict_iff' measurableSet_Icc] at hIcc
    filter_upwards [hIcc] with t ht x
    by_cases hmem : t ∈ Icc a b
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]; exact ht hmem x
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, Pi.zero_apply, norm_zero]
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  set K₂ : Set E := Prod.snd '' K
  have hK₂ : IsCompact K₂ := hK.image continuous_snd
  have hdom : IntegrableOn (fun p : ℝ × E ↦ (Icc a b).indicator M p.1 * (1 : ℝ)) (univ ×ˢ K₂)
      (volume.prod m) := by
    have h1 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) K₂ m := integrableOn_const hK₂.measure_lt_top.ne
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hM_ind.mul_prod h1
  refine (hdom.mono_set fun p hp ↦ ⟨mem_univ p.1, mem_image_of_mem Prod.snd hp⟩).mono'
    hv_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hM_ae)] with ⟨t, x⟩ hp
  simpa only [uncurry_apply_pair, mul_one] using hp x

/-- Space-time mollification of `(Icc a b).indicator v` against the product bump kernel
`(s, y) ↦ η.normed volume s * ρ.normed m y` on `ℝ × E`. -/
noncomputable def stMollify (m : Measure E) (η : ContDiffBump (0 : ℝ))
    (ρ : ContDiffBump (0 : E)) (a b : ℝ) (v : ℝ → E → E) (t : ℝ) (x : E) : E :=
  (prodBumpKernel m η ρ ⋆[lsmul ℝ ℝ, volume.prod m] uncurry ((Icc a b).indicator v)) (t, x)

omit [BorelSpace E] in
/-- Definitional unfolding of `MeasureTheory.stMollify`. -/
theorem stMollify_def (m : Measure E) (η : ContDiffBump (0 : ℝ))
    (ρ : ContDiffBump (0 : E)) (a b : ℝ) (v : ℝ → E → E) (t : ℝ) (x : E) :
    stMollify m η ρ a b v t x =
      ((fun p : ℝ × E ↦ η.normed volume p.1 * ρ.normed m p.2) ⋆[lsmul ℝ ℝ, volume.prod m]
        uncurry ((Icc a b).indicator v)) (t, x) := by
  unfold stMollify prodBumpKernel; rfl

private lemma stMollify_eq_iterated (m : Measure E) [m.IsAddHaarMeasure]
    (η : ContDiffBump (0 : ℝ)) (ρ : ContDiffBump (0 : E)) {a b : ℝ} {v : ℝ → E → E}
    (hloc : LocallyIntegrable (uncurry ((Icc a b).indicator v)) (volume.prod m)) (t : ℝ) (x : E) :
    stMollify m η ρ a b v t x =
      ∫ s : ℝ, η.normed volume s •
        (ρ.normed m ⋆[lsmul ℝ ℝ, m] (Icc a b).indicator v (t - s)) x := by
  have hconv := (hasCompactSupport_prodBumpKernel m η ρ).convolutionExists_left (lsmul ℝ ℝ)
    (contDiff_prodBumpKernel m η ρ).continuous hloc (t, x)
  rw [stMollify, convolution_def, MeasureTheory.integral_prod _ hconv.integrable]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [prodBumpKernel, lsmul_apply, convolution_def, Prod.mk_sub_mk,
    uncurry_apply_pair, mul_smul, integral_smul]

/-- Joint `C^∞` regularity of the space-time mollification `stMollify m η ρ a b v`. -/
theorem contDiff_stMollify (m : Measure E) [m.IsAddHaarMeasure]
    (η : ContDiffBump (0 : ℝ)) (ρ : ContDiffBump (0 : E)) {a b : ℝ} {v : ℝ → E → E}
    (hloc : LocallyIntegrable (uncurry ((Icc a b).indicator v)) (volume.prod m)) :
    ContDiff ℝ ∞ (uncurry (stMollify m η ρ a b v)) :=
  (hasCompactSupport_prodBumpKernel m η ρ).contDiff_convolution_left (lsmul ℝ ℝ)
    (contDiff_prodBumpKernel m η ρ) hloc

omit [BorelSpace E] in
/-- Vanishing of `stMollify m η ρ a b v` outside `[a - 1, b + 1]` when `η.rOut ≤ 1 / 2`. -/
theorem stMollify_eq_zero_of_notMem (m : Measure E)
    (η : ContDiffBump (0 : ℝ)) (ρ : ContDiffBump (0 : E)) {a b : ℝ} {v : ℝ → E → E}
    (hη : η.rOut ≤ 1 / 2) {t : ℝ} (ht : t ∉ Icc (a - 1) (b + 1)) (x : E) :
    stMollify m η ρ a b v t x = 0 := by
  rw [stMollify, convolution_def]
  refine integral_eq_zero_of_ae (.of_forall fun p ↦ ?_)
  by_cases hp : p.1 ∈ Function.support (η.normed volume)
  · rw [η.support_normed_eq (μ := volume), mem_ball_zero_iff, Real.norm_eq_abs] at hp
    have hnot : t - p.1 ∉ Icc a b := by
      intro hmem
      exact ht ⟨by linarith [hmem.1, (abs_lt.mp hp).1, hη],
        by linarith [hmem.2, (abs_lt.mp hp).2, hη]⟩
    change prodBumpKernel m η ρ p • (Icc a b).indicator v (t - p.1) (x - p.2) = 0
    rw [indicator_of_notMem hnot, Pi.zero_apply, smul_zero]
  · dsimp only [prodBumpKernel, lsmul_apply]
    rw [Function.notMem_support.mp hp, zero_mul, zero_smul]
    rfl

/-- Pointwise norm bound on `stMollify m η ρ a b v` in terms of the time mollification of the
bounding envelope `M`. -/
theorem norm_stMollify_le (m : Measure E) [m.IsAddHaarMeasure]
    (η : ContDiffBump (0 : ℝ)) (ρ : ContDiffBump (0 : E)) {a b : ℝ} {v : ℝ → E → E} {M : ℝ → ℝ}
    (hvm : Measurable (uncurry v)) (hM : IntegrableOn M (Icc a b))
    (hM_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x : E, ‖v t x‖ ≤ M t) (t : ℝ) (x : E) :
    ‖stMollify m η ρ a b v t x‖ ≤
      (η.normed volume ⋆[lsmul ℝ ℝ, volume] (Icc a b).indicator M) t := by
  have hloc := locallyIntegrable_indicator_Icc m hvm hM hM_bd
  rw [stMollify_eq_iterated m η ρ hloc, convolution_def]
  have hM_ind : Integrable ((Icc a b).indicator M) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hM
  have hM_conv := (η.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
    η.continuous_normed hM_ind.locallyIntegrable t
  have hM_ae : ∀ᵐ r ∂volume, ∀ y : E,
      ‖(Icc a b).indicator v r y‖ ≤ (Icc a b).indicator M r := by
    have hIcc : ∀ᵐ r ∂volume.restrict (Icc a b), ∀ y : E, ‖v r y‖ ≤ M r := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    rw [ae_restrict_iff' measurableSet_Icc] at hIcc
    filter_upwards [hIcc] with r hr y
    by_cases hmem : r ∈ Icc a b
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]; exact hr hmem y
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, Pi.zero_apply, norm_zero]
  have hsub_ae : ∀ᵐ s ∂volume, ∀ y : E,
      ‖(Icc a b).indicator v (t - s) y‖ ≤ (Icc a b).indicator M (t - s) :=
    (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hM_ae
  refine norm_integral_le_of_norm_le hM_conv.integrable ?_
  filter_upwards [hsub_ae] with s hs
  simp only [lsmul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg (η.nonneg_normed s)]
  exact mul_le_mul_of_nonneg_left (ρ.norm_normed_convolution_le (.of_forall hs) x)
    (η.nonneg_normed s)

/-- Spatial Lipschitz bound on `stMollify m η ρ a b v` in terms of the time mollification of
the Lipschitz modulus `L`. -/
theorem norm_stMollify_sub_le (m : Measure E) [m.IsAddHaarMeasure]
    (η : ContDiffBump (0 : ℝ)) (ρ : ContDiffBump (0 : E)) {a b : ℝ} {v : ℝ → E → E}
    {M L : ℝ → ℝ} (hvm : Measurable (uncurry v)) (hM : IntegrableOn M (Icc a b))
    (hM_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x : E, ‖v t x‖ ≤ M t)
    (hL : IntegrableOn L (Icc a b)) (hL0 : ∀ t, 0 ≤ L t)
    (hL_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x y : E, ‖v t x - v t y‖ ≤ L t * ‖x - y‖)
    (t : ℝ) (x y : E) :
    ‖stMollify m η ρ a b v t x - stMollify m η ρ a b v t y‖ ≤
      (η.normed volume ⋆[lsmul ℝ ℝ, volume] (Icc a b).indicator L) t * ‖x - y‖ := by
  have hloc := locallyIntegrable_indicator_Icc m hvm hM hM_bd
  have hconv (z : E) := (hasCompactSupport_prodBumpKernel m η ρ).convolutionExists_left
    (lsmul ℝ ℝ) (contDiff_prodBumpKernel m η ρ).continuous hloc (t, z)
  have hint (z : E) : Integrable (fun s : ℝ ↦ η.normed volume s •
      (ρ.normed m ⋆[lsmul ℝ ℝ, m] (Icc a b).indicator v (t - s)) z) volume := by
    refine (hconv z).integrable.integral_prod_left.congr (.of_forall fun s ↦ ?_)
    simp only [prodBumpKernel, lsmul_apply, convolution_def, Prod.mk_sub_mk,
      uncurry_apply_pair, mul_smul, integral_smul]
  rw [stMollify_eq_iterated m η ρ hloc t x, stMollify_eq_iterated m η ρ hloc t y,
    ← integral_sub (hint x) (hint y), convolution_def, ← integral_mul_const]
  simp_rw [lsmul_apply, smul_eq_mul]
  have hL_ind : Integrable ((Icc a b).indicator L) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hL
  have hL_conv := (η.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
    η.continuous_normed hL_ind.locallyIntegrable t
  have hL_ae : ∀ᵐ r ∂volume, ∀ z w : E,
      ‖(Icc a b).indicator v r z - (Icc a b).indicator v r w‖ ≤
        (Icc a b).indicator L r * ‖z - w‖ := by
    have hIcc : ∀ᵐ r ∂volume.restrict (Icc a b), ∀ z w : E, ‖v r z - v r w‖ ≤ L r * ‖z - w‖ := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    rw [ae_restrict_iff' measurableSet_Icc] at hIcc
    filter_upwards [hIcc] with r hr z w
    by_cases hmem : r ∈ Icc a b
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]; exact hr hmem z w
    · simp [indicator_of_notMem hmem]
  have hsub_ae := (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hL_ae
  refine norm_integral_le_of_norm_le ?_ ?_
  · simpa only [lsmul_apply, smul_eq_mul] using hL_conv.integrable.mul_const ‖x - y‖
  filter_upwards [hsub_ae] with s hs
  have hLnn : 0 ≤ (Icc a b).indicator L (t - s) := indicator_nonneg (fun r _ ↦ hL0 r) _
  have hLip :
      LipschitzWith ((Icc a b).indicator L (t - s)).toNNReal ((Icc a b).indicator v (t - s)) := by
    refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLnn]
    exact hs z w
  have hLip_c := hLip.normed_convolution (μ := m) ρ
  have hdist : ‖(ρ.normed m ⋆[lsmul ℝ ℝ, m] (Icc a b).indicator v (t - s)) x -
      (ρ.normed m ⋆[lsmul ℝ ℝ, m] (Icc a b).indicator v (t - s)) y‖ ≤
      (Icc a b).indicator L (t - s) * ‖x - y‖ := by
    simpa only [dist_eq_norm, Real.coe_toNNReal _ hLnn] using hLip_c.dist_le_mul x y
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (η.nonneg_normed s), mul_assoc]
  exact mul_le_mul_of_nonneg_left hdist (η.nonneg_normed s)

private lemma norm_stMollify_sub_timeMollify_le (m : Measure E) [m.IsAddHaarMeasure]
    (η : ContDiffBump (0 : ℝ)) (ρ : ContDiffBump (0 : E)) {a b : ℝ} {v : ℝ → E → E}
    {M L : ℝ → ℝ} (hvm : Measurable (uncurry v)) (hM : IntegrableOn M (Icc a b))
    (hM_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x : E, ‖v t x‖ ≤ M t)
    (hL : IntegrableOn L (Icc a b)) (hL0 : ∀ t, 0 ≤ L t)
    (hL_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x y : E, ‖v t x - v t y‖ ≤ L t * ‖x - y‖)
    (t : ℝ) (x : E) :
    ‖stMollify m η ρ a b v t x -
        (η.normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s x) t‖ ≤
      ρ.rOut * (η.normed volume ⋆[lsmul ℝ ℝ, volume] (Icc a b).indicator L) t := by
  have hloc := locallyIntegrable_indicator_Icc m hvm hM hM_bd
  have hconv := (hasCompactSupport_prodBumpKernel m η ρ).convolutionExists_left (lsmul ℝ ℝ)
    (contDiff_prodBumpKernel m η ρ).continuous hloc (t, x)
  have hint1 : Integrable (fun s : ℝ ↦ η.normed volume s •
      (ρ.normed m ⋆[lsmul ℝ ℝ, m] (Icc a b).indicator v (t - s)) x) volume := by
    refine hconv.integrable.integral_prod_left.congr (.of_forall fun s ↦ ?_)
    simp only [prodBumpKernel, lsmul_apply, convolution_def, Prod.mk_sub_mk,
      uncurry_apply_pair, mul_smul, integral_smul]
  have hvx_int : Integrable (fun s : ℝ ↦ (Icc a b).indicator v s x) volume := by
    have hM_ind : Integrable ((Icc a b).indicator M) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hM
    refine hM_ind.mono'
      ((measurable_uncurry_indicator_Icc hvm).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    have hIcc : ∀ᵐ r ∂volume.restrict (Icc a b), ∀ y : E, ‖v r y‖ ≤ M r := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    rw [ae_restrict_iff' measurableSet_Icc] at hIcc
    filter_upwards [hIcc] with r hr
    by_cases hmem : r ∈ Icc a b
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]; exact hr hmem x
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, Pi.zero_apply, norm_zero]
  have hint2 := ((η.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
    η.continuous_normed hvx_int.locallyIntegrable t).integrable
  rw [stMollify_eq_iterated m η ρ hloc t x, convolution_def, ← integral_sub hint1 hint2,
    convolution_def, ← integral_const_mul]
  simp_rw [lsmul_apply, smul_eq_mul]
  have hL_ind : Integrable ((Icc a b).indicator L) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hL
  have hL_conv := (η.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
    η.continuous_normed hL_ind.locallyIntegrable t
  have hL_ae : ∀ᵐ r ∂volume, ∀ z w : E,
      ‖(Icc a b).indicator v r z - (Icc a b).indicator v r w‖ ≤
        (Icc a b).indicator L r * ‖z - w‖ := by
    have hIcc : ∀ᵐ r ∂volume.restrict (Icc a b), ∀ z w : E, ‖v r z - v r w‖ ≤ L r * ‖z - w‖ := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    rw [ae_restrict_iff' measurableSet_Icc] at hIcc
    filter_upwards [hIcc] with r hr z w
    by_cases hmem : r ∈ Icc a b
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]; exact hr hmem z w
    · simp [indicator_of_notMem hmem]
  have hsub_ae := (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hL_ae
  refine norm_integral_le_of_norm_le ?_ ?_
  · simpa only [lsmul_apply, smul_eq_mul] using hL_conv.integrable.const_mul ρ.rOut
  filter_upwards [hsub_ae] with s hs
  have hLnn : 0 ≤ (Icc a b).indicator L (t - s) := indicator_nonneg (fun r _ ↦ hL0 r) _
  have hLip :
      LipschitzWith ((Icc a b).indicator L (t - s)).toNNReal ((Icc a b).indicator v (t - s)) := by
    refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLnn]
    exact hs z w
  have hdist : ‖(ρ.normed m ⋆[lsmul ℝ ℝ, m] (Icc a b).indicator v (t - s)) x -
      (Icc a b).indicator v (t - s) x‖ ≤ ρ.rOut * (Icc a b).indicator L (t - s) := by
    rw [← dist_eq_norm, mul_comm]
    refine ρ.dist_normed_convolution_le (μ := m) hLip.continuous.aestronglyMeasurable
      fun y hy ↦ ?_
    rw [mem_ball, dist_eq_norm] at hy
    rw [dist_eq_norm]
    exact (hs y x).trans (mul_le_mul_of_nonneg_left hy.le hLnn)
  simp only [← smul_sub, norm_smul, Real.norm_of_nonneg (η.nonneg_normed s)]
  calc η.normed volume s *
        ‖(ρ.normed m ⋆[lsmul ℝ ℝ, m] (Icc a b).indicator v (t - s)) x -
          (Icc a b).indicator v (t - s) x‖
    _ ≤ η.normed volume s * (ρ.rOut * (Icc a b).indicator L (t - s)) :=
        mul_le_mul_of_nonneg_left hdist (η.nonneg_normed s)
    _ = ρ.rOut * (η.normed volume s * (Icc a b).indicator L (t - s)) := by ring

/-- Integral identity for convolution of a normalized bump `η.normed volume` with the indicator
of an `L¹([a, b])` function `f`. -/
theorem integral_normed_convolution_indicator_eq {f : ℝ → ℝ} {a b : ℝ}
    (η : ContDiffBump (0 : ℝ)) (hf : IntegrableOn f (Icc a b)) :
    ∫ t, (η.normed volume ⋆[lsmul ℝ ℝ, volume] (Icc a b).indicator f) t =
      ∫ t in Icc a b, f t := by
  have hf_ind : Integrable ((Icc a b).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf
  rw [MeasureTheory.integral_convolution (lsmul ℝ ℝ) η.integrable_normed hf_ind, lsmul_apply,
    η.integral_normed, one_smul, integral_indicator measurableSet_Icc]

/-- Compact-net $L^1$ approximation for the space-time mollifications `stMollify`. -/
theorem exists_dom_stMollify_sub_lt (m : Measure E) [m.IsAddHaarMeasure]
    {a b : ℝ} {v : ℝ → E → E} {M L : ℝ → ℝ}
    (hvm : Measurable (uncurry v)) (hM : IntegrableOn M (Icc a b))
    (hM_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x : E, ‖v t x‖ ≤ M t)
    (hL : IntegrableOn L (Icc a b)) (hL0 : ∀ t, 0 ≤ L t)
    (hL_bd : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x y : E, ‖v t x - v t y‖ ≤ L t * ‖x - y‖)
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    let η (k : ℕ) : ContDiffBump (0 : ℝ) :=
      ContDiffBump.shrinking (by norm_num : (0 : ℝ) < 1 / 2) k
    let ρ (k : ℕ) : ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos k
    ∃ N : ℕ, ∀ k ≥ N, ∃ g : ℝ → ℝ, IntegrableOn g (Ioo a b) ∧ (∀ t, 0 ≤ g t) ∧
      (∫ t in Ioo a b, g t) < ε ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ x ∈ K,
        ‖stMollify m (η k) (ρ k) a b v t x - v t x‖ ≤ g t := by
  intro η ρ
  set IL : ℝ := ∫ t in Icc a b, L t
  have hIL_nn : 0 ≤ IL := setIntegral_nonneg measurableSet_Icc fun t _ ↦ hL0 t
  set r : ℝ := ε / (6 * (IL + 1))
  have hr_pos : 0 < r := by positivity
  have hr_bd : 2 * r * IL < ε / 3 := by
    have h1 : 0 < IL + 1 := by linarith
    have : 2 * r * IL = (ε / 3) * (IL / (IL + 1)) := by dsimp [r]; field_simp [h1.ne']; ring
    rw [this]
    have hlt : IL / (IL + 1) < 1 := (div_lt_one h1).mpr (by linarith)
    nlinarith
  obtain ⟨F, hF_sub⟩ := hK.elim_finite_subcover (fun x : E ↦ ball x r)
    (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self hr_pos⟩)
  have hv_int (i : E) : Integrable (fun s : ℝ ↦ (Icc a b).indicator v s i) volume := by
    have hM_ind : Integrable ((Icc a b).indicator M) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hM
    refine hM_ind.mono'
      ((measurable_uncurry_indicator_Icc hvm).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    have hIcc : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ y : E, ‖v s y‖ ≤ M s := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    rw [ae_restrict_iff' measurableSet_Icc] at hIcc
    filter_upwards [hIcc] with s hs
    by_cases hmem : s ∈ Icc a b
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]; exact hs hmem i
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, Pi.zero_apply, norm_zero]
  have htend_i (i : E) : Tendsto (fun k ↦ ∫ t : ℝ,
      ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
        (Icc a b).indicator v t i‖) atTop (𝓝 0) := by
    have h1 := TauCeti.tendsto_lintegral_enorm_normed_convolution_sub
      (ContDiffBump.tendsto_rOut_shrinking (by norm_num : (0 : ℝ) < 1 / 2)) (hv_int i)
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simp only [ENNReal.toReal_zero] at h2
    refine h2.congr fun k ↦ ?_
    have hi_k : Integrable (fun t : ℝ ↦
        ((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
        (Icc a b).indicator v t i) volume :=
      ((η k).integrable_normed.integrable_convolution (lsmul ℝ ℝ) (hv_int i)).sub (hv_int i)
    exact (integral_norm_eq_lintegral_eNorm hi_k.aestronglyMeasurable).symm
  have htend_sum : Tendsto (fun k ↦ ∑ i ∈ F, ∫ t : ℝ,
      ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
        (Icc a b).indicator v t i‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum F fun i _ ↦ htend_i i
  have htend_ρ : Tendsto (fun k ↦ (ρ k).rOut * IL) atTop (𝓝 0) := by
    simpa only [zero_mul] using (ContDiffBump.tendsto_rOut_shrinking one_pos).mul_const IL
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend_sum) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htend_ρ) (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  set Lk : ℝ → ℝ := (η k).normed volume ⋆[lsmul ℝ ℝ, volume] (Icc a b).indicator L
  have hLk_nn (t : ℝ) : 0 ≤ Lk t := by
    dsimp only [Lk]
    rw [convolution_def]
    exact integral_nonneg fun s ↦ by
      simp only [lsmul_apply, smul_eq_mul]
      exact mul_nonneg ((η k).nonneg_normed s) (indicator_nonneg (fun r _ ↦ hL0 r) _)
  have hLk_int : Integrable Lk volume :=
    (η k).integrable_normed.integrable_convolution (lsmul ℝ ℝ)
      ((integrable_indicator_iff measurableSet_Icc).mpr hL)
  have hdiff_int (i : E) : Integrable (fun t : ℝ ↦
      ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
        (Icc a b).indicator v t i‖) volume :=
    (((η k).integrable_normed.integrable_convolution (lsmul ℝ ℝ) (hv_int i)).sub (hv_int i)).norm
  let g (t : ℝ) : ℝ := (r + (ρ k).rOut) * Lk t + r * L t +
    ∑ i ∈ F, ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
      (Icc a b).indicator v t i‖
  have hg_int : IntegrableOn g (Ioo a b) :=
    ((hLk_int.integrableOn.const_mul _).add ((hL.mono_set Ioo_subset_Icc_self).const_mul _)).add
      (integrable_finsetSum F fun i _ ↦ (hdiff_int i).integrableOn)
  have hg_nn (t : ℝ) : 0 ≤ g t :=
    add_nonneg (add_nonneg (mul_nonneg (add_nonneg hr_pos.le (ρ k).rOut_pos.le) (hLk_nn t))
      (mul_nonneg hr_pos.le (hL0 t))) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hg_lt : ∫ t in Ioo a b, g t < ε := by
    have h1 : ∫ t in Ioo a b, Lk t ≤ IL := by
      calc ∫ t in Ioo a b, Lk t ≤ ∫ t, Lk t :=
            setIntegral_le_integral hLk_int (.of_forall hLk_nn)
        _ = IL := integral_normed_convolution_indicator_eq (η k) hL
    have h2 : ∫ t in Ioo a b, L t = IL := setIntegral_congr_set Ioo_ae_eq_Icc
    have h3 (i : E) : ∫ t in Ioo a b,
        ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
          (Icc a b).indicator v t i‖ ≤
        ∫ t, ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
          (Icc a b).indicator v t i‖ :=
      setIntegral_le_integral (hdiff_int i) (.of_forall fun _ ↦ norm_nonneg _)
    have hsum_lt : (∑ i ∈ F, ∫ t,
        ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
          (Icc a b).indicator v t i‖) < ε / 3 := by
      have h := hN₁ k ((le_max_left N₁ N₂).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ norm_nonneg _)] at h
      exact h
    have hρ_lt : (ρ k).rOut * IL < ε / 3 := by
      have h := hN₂ k ((le_max_right N₁ N₂).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (ρ k).rOut_pos.le hIL_nn)] at h
      exact h
    have hsplit : ∫ t in Ioo a b, g t =
        (r + (ρ k).rOut) * (∫ t in Ioo a b, Lk t) + r * (∫ t in Ioo a b, L t) +
          ∑ i ∈ F, ∫ t in Ioo a b,
            ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
              (Icc a b).indicator v t i‖ := by
      dsimp only [g]
      have hadd1 : IntegrableOn (fun t ↦ (r + (ρ k).rOut) * Lk t + r * L t) (Ioo a b) :=
        (hLk_int.integrableOn.const_mul _).add
          ((hL.mono_set Ioo_subset_Icc_self).const_mul _)
      rw [integral_add hadd1 (integrable_finsetSum F fun i _ ↦ (hdiff_int i).integrableOn),
          integral_add (hLk_int.integrableOn.const_mul _)
            ((hL.mono_set Ioo_subset_Icc_self).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_finsetSum F fun i _ ↦ (hdiff_int i).integrableOn]
    rw [hsplit, h2]
    have hA : (r + (ρ k).rOut) * (∫ t in Ioo a b, Lk t) ≤ (r + (ρ k).rOut) * IL :=
      mul_le_mul_of_nonneg_left h1 (add_nonneg hr_pos.le (ρ k).rOut_pos.le)
    have hB : (∑ i ∈ F, ∫ t in Ioo a b,
        ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
          (Icc a b).indicator v t i‖) ≤
        ∑ i ∈ F, ∫ t,
          ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
            (Icc a b).indicator v t i‖ :=
      Finset.sum_le_sum fun i _ ↦ h3 i
    linarith
  refine ⟨g, hg_int, hg_nn, hg_lt, ?_⟩
  filter_upwards [hL_bd, ae_restrict_mem measurableSet_Ioo] with t ht_lip ht_ioo x hx
  have hx_mem : x ∈ ⋃ i ∈ F, ball i r := hF_sub hx
  simp only [mem_iUnion, mem_ball, dist_eq_norm] at hx_mem
  obtain ⟨i, hiF, hxi⟩ := hx_mem
  have h1 := norm_stMollify_sub_le m (η k) (ρ k) hvm hM hM_bd hL hL0 hL_bd t x i
  have h2 := norm_stMollify_sub_timeMollify_le m (η k) (ρ k) hvm hM hM_bd hL hL0 hL_bd t i
  have h3 : ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t -
      (Icc a b).indicator v t i‖ ≤
      ∑ j ∈ F, ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s j) t -
        (Icc a b).indicator v t j‖ :=
    Finset.single_le_sum
      (f := fun j ↦
        ‖((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s j) t -
          (Icc a b).indicator v t j‖)
      (fun _ _ ↦ norm_nonneg _) hiF
  have h4 : ‖v t i - v t x‖ ≤ L t * r := by
    rw [norm_sub_rev]
    exact (ht_lip x i).trans (mul_le_mul_of_nonneg_left hxi.le (hL0 t))
  have hExt : (Icc a b).indicator v t i = v t i := by
    rw [indicator_of_mem (Ioo_subset_Icc_self ht_ioo)]
  have h1' :
      ‖stMollify m (η k) (ρ k) a b v t x - stMollify m (η k) (ρ k) a b v t i‖ ≤ Lk t * r :=
    h1.trans (mul_le_mul_of_nonneg_left hxi.le (hLk_nn t))
  set w := stMollify m (η k) (ρ k) a b v
  set u := ((η k).normed volume ⋆[lsmul ℝ ℝ, volume] fun s ↦ (Icc a b).indicator v s i) t
  have htri : ‖w t x - v t x‖ ≤
      ‖w t x - w t i‖ + ‖w t i - u‖ + ‖u - (Icc a b).indicator v t i‖ + ‖v t i - v t x‖ := by
    rw [hExt]
    calc ‖w t x - v t x‖
      _ = ‖(w t x - w t i) + ((w t i - u) + ((u - v t i) + (v t i - v t x)))‖ := by
          congr 1; abel
      _ ≤ ‖w t x - w t i‖ + ‖(w t i - u) + ((u - v t i) + (v t i - v t x))‖ := norm_add_le _ _
      _ ≤ ‖w t x - w t i‖ + (‖w t i - u‖ + ‖(u - v t i) + (v t i - v t x)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖w t x - w t i‖ + (‖w t i - u‖ + (‖u - v t i‖ + ‖v t i - v t x‖)) := by
          gcongr; exact norm_add_le _ _
      _ = _ := by ring
  dsimp only [g]
  linarith

end MollifyDefs

end Mollification

/-! ### 2. Smooth Compact-in-Time Flows and Transport Identity -/

section SmoothFlowTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma fderiv_slice_eq_comp_inr {w : ℝ → E → E} (hw : ContDiff ℝ 1 (uncurry w))
    (t : ℝ) (x : E) :
    fderiv ℝ (w t) x = (fderiv ℝ (uncurry w) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hd : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
    exact h.congr_fderiv (ContinuousLinearMap.ext fun y ↦ rfl)
  exact (((hw.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp x hd).fderiv

omit [FiniteDimensional ℝ E] in
private lemma continuous_fderiv_slice {w : ℝ → E → E} (hw : ContDiff ℝ 1 (uncurry w)) :
    Continuous fun q : ℝ × E ↦ fderiv ℝ (w q.1) q.2 := by
  have heq : (fun q : ℝ × E ↦ fderiv ℝ (w q.1) q.2) =
      fun q : ℝ × E ↦ (fderiv ℝ (uncurry w) q).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    funext fun q ↦ fderiv_slice_eq_comp_inr hw q.1 q.2
  rw [heq]
  exact (hw.continuous_fderiv one_ne_zero).clm_comp continuous_const

omit [FiniteDimensional ℝ E] in
private lemma norm_fderiv_slice_le {w : ℝ → E → E}
    {t L : ℝ} (hL0 : 0 ≤ L) (hLip : ∀ x y : E, ‖w t x - w t y‖ ≤ L * ‖x - y‖) (x : E) :
    ‖fderiv ℝ (w t) x‖ ≤ L := by
  have hLw : LipschitzWith L.toNNReal (w t) := LipschitzWith.of_dist_le_mul fun z y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0]; exact hLip z y
  have h1 := norm_fderiv_le_of_lipschitz ℝ hLw (x₀ := x)
  rwa [Real.coe_toNNReal _ hL0] at h1

private lemma hasFDerivAt_nonautFlow_smooth {w : ℝ → E → E} {L : ℝ → ℝ} {A B : ℝ}
    (hw_cd : ContDiff ℝ 1 (uncurry w)) (hw_glob : ODE.IsGlobalCaratheodoryField w A B)
    (hL : IntegrableOn L (Icc A B)) (hL0 : ∀ t, 0 ≤ L t)
    (hLip : ∀ t x y, ‖w t x - w t y‖ ≤ L t * ‖x - y‖)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc A B) (x₀ : E) :
    let F : ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) :=
      fun s J ↦ (fderiv ℝ (w s) (ODE.nonautFlow w A B t₀ x₀ s)).comp J
    let J := ODE.nonautFlow F A B t₀ (ContinuousLinearMap.id ℝ E)
    ContinuousOn J (Icc A B) ∧
      (∀ t ∈ Icc A B, J t = ContinuousLinearMap.id ℝ E + ∫ s in t₀..t, F s (J s)) ∧
      (∀ t ∈ Icc A B, HasFDerivAt (fun x ↦ ODE.nonautFlow w A B t₀ x t) (J t) x₀) ∧
      (∀ t ∈ Icc A B, ‖J t‖ ≤ Real.exp (∫ s in A..B, L s)) := by
  have hγ_cont := hw_glob.continuousOn_nonautFlow ht₀ x₀
  have hDf_cont : ContinuousOn (fun s ↦ fderiv ℝ (w s) (ODE.nonautFlow w A B t₀ x₀ s))
      (Icc A B) :=
    (continuous_fderiv_slice hw_cd).comp_continuousOn (continuousOn_id.prodMk hγ_cont)
  have hDf_meas : AEStronglyMeasurable
      (fun s ↦ fderiv ℝ (w s) (ODE.nonautFlow w A B t₀ x₀ s))
      (volume.restrict (Ioo A B)) :=
    (hDf_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hDf_le : ∀ s x, ‖fderiv ℝ (w s) x‖ ≤ L s := fun s x ↦
    norm_fderiv_slice_le (hL0 s) (hLip s) x
  have hDf_int : IntegrableOn
      (fun s ↦ ‖fderiv ℝ (w s) (ODE.nonautFlow w A B t₀ x₀ s)‖) (Ioo A B) := by
    refine (hL.mono_set Ioo_subset_Icc_self).mono' hDf_meas.norm (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hDf_le s _
  obtain ⟨hJ_cont, _, hJ_int⟩ := ODE.variational_nonautFlow_spec ht₀ x₀ hDf_meas hDf_int
  have hdiff : ∀ᵐ s ∂volume.restrict (Ioo A B), Differentiable ℝ (w s) :=
    .of_forall fun s x ↦ ((hw_cd.differentiable one_ne_zero) (s, x)).comp x
      ((differentiableAt_const s).prodMk differentiableAt_id)
  have hFD := hw_glob.hasFDerivAt_nonautFlow ht₀ x₀ hL (.of_forall hLip) hdiff
    (.of_forall hDf_le) hDf_meas hJ_cont hJ_int
  refine ⟨hJ_cont, hJ_int, hFD, fun t ht ↦ ?_⟩
  have hLip_flow : LipschitzWith (Real.exp (∫ s in A..B, L s)).toNNReal
      (fun x ↦ ODE.nonautFlow w A B t₀ x t) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _), mul_comm]
    refine (hw_glob.norm_nonautFlow_sub_le ht₀ ht hL (.of_forall hL0)
      (.of_forall hLip) x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (norm_nonneg _))
    have hLi := (intervalIntegrable_iff_integrableOn_Icc_of_le (ht₀.1.trans ht₀.2)).mpr hL
    rcases le_total t₀ t with hle | hle
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ hL0 _)]
      exact intervalIntegral.integral_mono_interval ht₀.1 hle ht.2 (.of_forall hL0) hLi
    · rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ hL0 _)]
      exact intervalIntegral.integral_mono_interval ht.1 hle ht₀.2 (.of_forall hL0) hLi
  rw [← (hFD t ht).fderiv]
  simpa only [Real.coe_toNNReal _ (Real.exp_nonneg _)] using
    norm_fderiv_le_of_lipschitz ℝ hLip_flow (x₀ := x₀)

private lemma hasFDerivAt_nonautFlow_back {w : ℝ → E → E} {A B M_w : ℝ}
    (hw_cont : Continuous (uncurry w)) (hw_glob : ODE.IsGlobalCaratheodoryField w A B)
    (hM0 : 0 ≤ M_w) (hw_M : ∀ t x, ‖w t x‖ ≤ M_w)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo A B) (x₀ : E) :
    HasFDerivAt (fun p : ℝ × E ↦ ODE.nonautFlow w A B (max A (min B p.1)) p.2 t₀)
      (ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight (w t₀ x₀))
      (t₀, x₀) := by
  have ht₀_Icc : t₀ ∈ Icc A B := Ioo_subset_Icc_self ht₀
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδ_w⟩ :=
    Metric.continuousAt_iff.mp (hw_cont.continuousAt (x := (t₀, x₀))) c hc
  set r : ℝ := min (min (t₀ - A) (B - t₀)) (δ / (M_w + 2))
  have hr_pos : 0 < r :=
    lt_min (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)) (div_pos hδ (by linarith))
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr_pos, fun ⟨t, x⟩ hdist ↦ ?_⟩
  have hdt : |t - t₀| < r := by
    simpa only [Prod.dist_eq, Real.dist_eq] using (le_max_left _ _).trans_lt hdist
  have hdx : ‖x - x₀‖ < r := by
    simpa only [Prod.dist_eq, dist_eq_norm] using (le_max_right _ _).trans_lt hdist
  have ht_Ioo : t ∈ Ioo A B := by
    have h1 : r ≤ t₀ - A := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : r ≤ B - t₀ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.mp hdt).1], by linarith [(abs_lt.mp hdt).2]⟩
  have hclamp : max A (min B t) = t := by
    rw [min_eq_right ht_Ioo.2.le, max_eq_right ht_Ioo.1.le]
  have hclamp0 : max A (min B t₀) = t₀ := by
    rw [min_eq_right ht₀.2.le, max_eq_right ht₀.1.le]
  have hflow_t :=
    hw_glob.nonautFlow_eq_integral (Ioo_subset_Icc_self ht_Ioo) x t₀ ht₀_Icc
  have hflow_0 : ODE.nonautFlow w A B t₀ x₀ t₀ = x₀ := ODE.nonautFlow_init w ht₀_Icc x₀
  have hsub_eq : ODE.nonautFlow w A B t x t₀ - x₀ -
      ((x - x₀) - (t - t₀) • w t₀ x₀) =
      -∫ s in t₀..t, (w s (ODE.nonautFlow w A B t x s) - w t₀ x₀) := by
    have h1 : (∫ s in t₀..t, w t₀ x₀) = (t - t₀) • w t₀ x₀ := by
      simp [intervalIntegral.integral_const]
    have hi : IntervalIntegrable (fun s ↦ w s (ODE.nonautFlow w A B t x s)) volume t₀ t := by
      rw [intervalIntegrable_iff]
      exact ((hw_glob.integrableOn_comp (ht₀.1.le.trans ht₀.2.le)
        (hw_glob.continuousOn_nonautFlow (Ioo_subset_Icc_self ht_Ioo) x)).mono_set
        (uIcc_subset_Icc ht₀_Icc (Ioo_subset_Icc_self ht_Ioo))).mono_set uIoc_subset_uIcc
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, h1,
      hflow_t, intervalIntegral.integral_symm t t₀]
    abel
  have hnorm_le :
      ‖∫ s in t₀..t, (w s (ODE.nonautFlow w A B t x s) - w t₀ x₀)‖ ≤ c * |t - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_uIcc : s ∈ uIcc t₀ t := uIoc_subset_uIcc hs
    have hs_Icc : s ∈ Icc A B := uIcc_subset_Icc ht₀_Icc (Ioo_subset_Icc_self ht_Ioo) hs_uIcc
    have hs_dt : |s - t₀| ≤ |t - t₀| := by
      rcases le_total t₀ t with hle | hle
      · rw [uIcc_of_le hle] at hs_uIcc
        rw [abs_of_nonneg (sub_nonneg.mpr hs_uIcc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hs_uIcc.2]
      · rw [uIcc_of_ge hle] at hs_uIcc
        rw [abs_of_nonpos (sub_nonpos.mpr hs_uIcc.2), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hs_uIcc.1]
    have hs_st : |s - t| ≤ |t - t₀| := by
      rcases le_total t₀ t with hle | hle
      · rw [uIcc_of_le hle] at hs_uIcc
        rw [abs_of_nonpos (sub_nonpos.mpr hs_uIcc.2), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hs_uIcc.1]
      · rw [uIcc_of_ge hle] at hs_uIcc
        rw [abs_of_nonneg (sub_nonneg.mpr hs_uIcc.1), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hs_uIcc.2]
    have hγ_s : ‖ODE.nonautFlow w A B t x s - x‖ ≤ M_w * |s - t| := by
      rw [hw_glob.nonautFlow_eq_integral (Ioo_subset_Icc_self ht_Ioo) x s hs_Icc,
        add_sub_cancel_left]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hw_M τ _
    have hγ_x₀ : ‖ODE.nonautFlow w A B t x s - x₀‖ < δ := by
      have hrδ : r ≤ δ / (M_w + 2) := min_le_right _ _
      have h1 : ‖ODE.nonautFlow w A B t x s - x₀‖ ≤
          ‖ODE.nonautFlow w A B t x s - x‖ + ‖x - x₀‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (ODE.nonautFlow w A B t x s - x) (x - x₀)
      have h2 : M_w * |s - t| + ‖x - x₀‖ < M_w * r + r := by
        have hm : M_w * |s - t| ≤ M_w * r := mul_le_mul_of_nonneg_left (hs_st.trans hdt.le) hM0
        linarith
      have h3 : (M_w + 1) * r < δ := by
        have hpos2 : 0 < M_w + 2 := by linarith
        have := mul_le_mul_of_nonneg_left hrδ (by linarith : 0 ≤ M_w + 1)
        have hlt : (M_w + 1) * (δ / (M_w + 2)) < δ := by
          rw [mul_div_assoc', div_lt_iff₀ hpos2]; nlinarith
        linarith
      linarith
    have hdist_p : dist (s, ODE.nonautFlow w A B t x s) (t₀, x₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
      have hdt_δ : |s - t₀| < δ := by
        have hrδ : r ≤ δ / (M_w + 2) := min_le_right _ _
        have : δ / (M_w + 2) < δ := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
        linarith
      exact ⟨hdt_δ, hγ_x₀⟩
    have hdw := hδ_w hdist_p
    rw [dist_eq_norm] at hdw
    exact hdw.le
  have hnorm_lhs : ‖ODE.nonautFlow w A B (max A (min B t)) x t₀ -
      ODE.nonautFlow w A B (max A (min B t₀)) x₀ t₀ -
      (ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight (w t₀ x₀))
        ((t, x) - (t₀, x₀))‖ ≤ c * ‖(t, x) - (t₀, x₀)‖ := by
    rw [hclamp, hclamp0, hflow_0]
    simp only [Prod.mk_sub_mk, sub_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst']
    rw [hsub_eq, norm_neg]
    refine hnorm_le.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact le_max_left _ _
  exact hnorm_lhs

private lemma continuousOn_variational_prod {w : ℝ → E → E} {L : ℝ → ℝ}
    {A B M_w K_L t₁ : ℝ} (hw_cd : ContDiff ℝ 1 (uncurry w))
    (hw_glob : ODE.IsGlobalCaratheodoryField w A B)
    (hM0 : 0 ≤ M_w) (hw_M : ∀ t x, ‖w t x‖ ≤ M_w)
    (hL : IntegrableOn L (Icc A B)) (hL0 : ∀ t, 0 ≤ L t) (hKL0 : 0 ≤ K_L)
    (hLK : ∀ t, L t ≤ K_L) (hLip : ∀ t x y, ‖w t x - w t y‖ ≤ L t * ‖x - y‖)
    (ht₁ : t₁ ∈ Icc A B) :
    ContinuousOn
      (fun q : ℝ × E ↦ ODE.nonautFlow
        (fun s J ↦ (fderiv ℝ (w s) (ODE.nonautFlow w A B q.1 q.2 s)).comp J)
        A B q.1 (ContinuousLinearMap.id ℝ E) t₁)
      (Icc A B ×ˢ univ) := by
  have hAB : A ≤ B := ht₁.1.trans ht₁.2
  set C_J : ℝ := Real.exp (∫ s in A..B, L s)
  have hCJ_pos : 0 < C_J := Real.exp_pos _
  set E_K : ℝ := Real.exp (K_L * (B - A))
  have hEK_pos : 0 < E_K := Real.exp_pos _
  rw [continuousOn_iff_continuous_domRestrict]
  refine Metric.continuous_iff.mpr fun ⟨⟨t₀, x₀⟩, ht₀, _⟩ ε hε ↦ ?_
  change t₀ ∈ Icc A B at ht₀
  set γ₀ := ODE.nonautFlow w A B t₀ x₀
  let F₀ : ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) :=
    fun s J ↦ (fderiv ℝ (w s) (γ₀ s)).comp J
  set J₀ := ODE.nonautFlow F₀ A B t₀ (ContinuousLinearMap.id ℝ E)
  obtain ⟨hJ₀_c, hJ₀_i, _, hJ₀_bd⟩ :=
    hasFDerivAt_nonautFlow_smooth hw_cd hw_glob hL hL0 hLip ht₀ x₀
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw_glob.continuousOn_nonautFlow ht₀ x₀)
  set K_box : Set (ℝ × E) := Icc A B ×ˢ closedBall (0 : E) (max R₀ 0 + 1)
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall _ _)
  have huc : UniformContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (w p.1) p.2) K_box :=
    hK_cpt.uniformContinuousOn_of_continuous (continuous_fderiv_slice hw_cd).continuousOn
  set η_tol : ℝ := ε / (2 * C_J * E_K * (B - A + 1))
  have hη_pos : 0 < η_tol := by positivity
  obtain ⟨δ_w, hδ_w_pos, hδ_w⟩ := Metric.uniformContinuousOn_iff.mp huc η_tol hη_pos
  set δ : ℝ :=
    min (min (min δ_w 1 / (C_J * (1 + M_w))) (ε / (2 * (K_L * C_J + 1) * E_K))) 1
  have hδ_pos : 0 < δ := by
    have h1 : 0 < min δ_w 1 := lt_min hδ_w_pos one_pos
    have h2 : 0 < C_J * (1 + M_w) := by positivity
    have h3 : 0 < 2 * (K_L * C_J + 1) * E_K := by positivity
    exact lt_min (lt_min (div_pos h1 h2) (div_pos hε h3)) one_pos
  refine ⟨δ, hδ_pos, fun ⟨⟨t, x⟩, ht, _⟩ hdist ↦ ?_⟩
  change t ∈ Icc A B at ht
  have hdt : |t - t₀| < δ := by
    simpa only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq] using (le_max_left _ _).trans_lt hdist
  have hdx : ‖x - x₀‖ < δ := by
    simpa only [Subtype.dist_eq, Prod.dist_eq, dist_eq_norm] using (le_max_right _ _).trans_lt hdist
  set γ₁ := ODE.nonautFlow w A B t x
  let F₁ : ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) :=
    fun s J ↦ (fderiv ℝ (w s) (γ₁ s)).comp J
  set J₁ := ODE.nonautFlow F₁ A B t (ContinuousLinearMap.id ℝ E)
  obtain ⟨hJ₁_c, hJ₁_i, _, hJ₁_bd⟩ :=
    hasFDerivAt_nonautFlow_smooth hw_cd hw_glob hL hL0 hLip ht x
  have hγ_dist : ∀ s ∈ Icc A B, ‖γ₁ s - γ₀ s‖ < min δ_w 1 := fun s hs ↦ by
    have htrans : γ₁ s = ODE.nonautFlow w A B t₀ (γ₁ t₀) s :=
      (hw_glob.nonautFlow_comp ht ht₀ hs x).symm
    have ht₀_d : ‖γ₁ t₀ - x₀‖ ≤ ‖x - x₀‖ + M_w * |t₀ - t| := by
      have h1 := hw_glob.nonautFlow_eq_integral ht x t₀ ht₀
      have h2 : ‖γ₁ t₀ - x‖ ≤ M_w * |t₀ - t| := by
        rw [show γ₁ t₀ - x = ∫ r in t..t₀, w r (γ₁ r) by dsimp [γ₁]; rw [h1, add_sub_cancel_left]]
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦ hw_M r _
      have h3 : ‖γ₁ t₀ - x₀‖ ≤ ‖γ₁ t₀ - x‖ + ‖x - x₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (γ₁ t₀ - x) (x - x₀)
      linarith
    have hLi := (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mpr hL
    have hexp_le : Real.exp |∫ r in t₀..s, L r| ≤ C_J := by
      refine Real.exp_le_exp.mpr ?_
      rcases le_total t₀ s with hle | hle
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ hL0 _)]
        exact intervalIntegral.integral_mono_interval ht₀.1 hle hs.2 (.of_forall hL0) hLi
      · rw [intervalIntegral.integral_symm, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ hL0 _)]
        exact intervalIntegral.integral_mono_interval hs.1 hle ht₀.2 (.of_forall hL0) hLi
    have hstep := hw_glob.norm_nonautFlow_sub_le ht₀ hs hL (.of_forall hL0)
      (.of_forall hLip) (γ₁ t₀) x₀
    rw [← htrans] at hstep
    have hδ1 : δ ≤ min δ_w 1 / (C_J * (1 + M_w)) := (min_le_left _ _).trans (min_le_left _ _)
    have hsum_lt : ‖x - x₀‖ + M_w * |t₀ - t| < (1 + M_w) * δ := by
      rw [abs_sub_comm]
      nlinarith
    calc ‖γ₁ s - γ₀ s‖ ≤ ‖γ₁ t₀ - x₀‖ * Real.exp |∫ r in t₀..s, L r| := hstep
      _ ≤ ‖γ₁ t₀ - x₀‖ * C_J := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ < ((1 + M_w) * δ) * C_J := mul_lt_mul_of_pos_right (ht₀_d.trans_lt hsum_lt) hCJ_pos
      _ = C_J * (1 + M_w) * δ := by ring
      _ ≤ min δ_w 1 := by
          have hpos : 0 < C_J * (1 + M_w) := by positivity
          exact (le_div_iff₀' hpos).mp hδ1
  have hDf_diff : ∀ s ∈ Icc A B, ‖fderiv ℝ (w s) (γ₁ s) - fderiv ℝ (w s) (γ₀ s)‖ ≤ η_tol :=
    fun s hs ↦ by
      have hm₀ : (s, γ₀ s) ∈ K_box :=
        ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [hR₀ s hs, le_max_left R₀ 0])⟩
      have hm₁ : (s, γ₁ s) ∈ K_box := by
        refine ⟨hs, mem_closedBall_zero_iff.mpr ?_⟩
        have h1 : ‖γ₁ s‖ ≤ ‖γ₁ s - γ₀ s‖ + ‖γ₀ s‖ := norm_le_norm_sub_add _ _
        have h2 : ‖γ₁ s - γ₀ s‖ < 1 := (hγ_dist s hs).trans_le (min_le_right _ _)
        linarith [hR₀ s hs, le_max_left R₀ 0]
      have hd : dist (s, γ₁ s) (s, γ₀ s) < δ_w := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        exact (hγ_dist s hs).trans_le (min_le_left _ _)
      have hdw := hδ_w (s, γ₁ s) hm₁ (s, γ₀ s) hm₀ hd
      rw [dist_eq_norm] at hdw
      exact hdw.le
  have hA_cont (γ : ℝ → E) (hγ : ContinuousOn γ (Icc A B)) (J : ℝ → E →L[ℝ] E)
      (hJ : ContinuousOn J (Icc A B)) :
      ContinuousOn (fun s ↦ (fderiv ℝ (w s) (γ s)).comp (J s)) (Icc A B) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_continuousOn
      (((continuous_fderiv_slice hw_cd).comp_continuousOn (continuousOn_id.prodMk hγ)).prodMk hJ)
  have hf₁ :=
    (hA_cont γ₁ (hw_glob.continuousOn_nonautFlow ht x) J₁ hJ₁_c).integrableOn_Icc (μ := volume)
  have hf₀ :=
    (hA_cont γ₀ (hw_glob.continuousOn_nonautFlow ht₀ x₀) J₀ hJ₀_c).integrableOn_Icc (μ := volume)
  have hJ₁_t₀ :
      ∀ s ∈ Icc A B, J₁ s = J₁ t₀ + ∫ r in t₀..s, (fderiv ℝ (w r) (γ₁ r)).comp (J₁ r) :=
    fun s hs ↦ by
      have hi1 : IntervalIntegrable (fun r ↦ (fderiv ℝ (w r) (γ₁ r)).comp (J₁ r)) volume t t₀ := by
        rw [intervalIntegrable_iff]
        exact (hf₁.mono_set (uIcc_subset_Icc ht ht₀)).mono_set uIoc_subset_uIcc
      have hi2 : IntervalIntegrable (fun r ↦ (fderiv ℝ (w r) (γ₁ r)).comp (J₁ r)) volume t₀ s := by
        rw [intervalIntegrable_iff]
        exact (hf₁.mono_set (uIcc_subset_Icc ht₀ hs)).mono_set uIoc_subset_uIcc
      dsimp only [J₁]
      rw [hJ₁_i s hs, hJ₁_i t₀ ht₀, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hJ₀_init : J₀ t₀ = ContinuousLinearMap.id ℝ E := by
    simpa only [intervalIntegral.integral_same, add_zero] using hJ₀_i t₀ ht₀
  have hgr := ODE.norm_sub_le_exp_integral_of_integral_add (E := E →L[ℝ] E)
    (L := fun _ ↦ K_L) (η := fun _ ↦ C_J * η_tol) ht₀ hJ₁_c hJ₀_c hf₁ hf₀
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (.of_forall fun _ ↦ hKL0)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (.of_forall fun _ ↦ mul_nonneg hCJ_pos.le hη_pos.le) ?_ hJ₁_t₀
    (fun s hs ↦ by
      change J₀ s = J₀ t₀ + _
      rw [hJ₀_init]
      exact hJ₀_i s hs) t₁ ht₁
  · have hinit_bd : ‖J₁ t₀ - J₀ t₀‖ ≤ K_L * C_J * |t₀ - t| := by
      rw [hJ₀_init]
      dsimp only [J₁]
      rw [hJ₁_i t₀ ht₀, add_sub_cancel_left]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc A B := uIcc_subset_Icc ht ht₀ (uIoc_subset_uIcc hs)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul ((norm_fderiv_slice_le (hL0 s) (hLip s) _).trans (hLK s))
        (hJ₁_bd s hs_Icc) (norm_nonneg _) hKL0
    have hK_int : |∫ s in t₀..t₁, K_L| ≤ K_L * (B - A) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul, abs_of_nonneg hKL0]
      have h1 : |t₁ - t₀| ≤ B - A :=
        abs_le.mpr ⟨by linarith [ht₁.1, ht₀.2], by linarith [ht₁.2, ht₀.1]⟩
      exact (mul_le_mul_of_nonneg_right h1 hKL0).trans_eq (mul_comm _ _)
    have hη_int : |∫ s in t₀..t₁, C_J * η_tol| ≤ C_J * η_tol * (B - A) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul,
        abs_of_nonneg (mul_nonneg hCJ_pos.le hη_pos.le)]
      have h1 : |t₁ - t₀| ≤ B - A :=
        abs_le.mpr ⟨by linarith [ht₁.1, ht₀.2], by linarith [ht₁.2, ht₀.1]⟩
      exact (mul_le_mul_of_nonneg_right h1 (mul_nonneg hCJ_pos.le hη_pos.le)).trans_eq
        (mul_comm _ _)
    have hterm1 : K_L * C_J * |t₀ - t| * E_K < ε / 2 := by
      have hδ2 : δ ≤ ε / (2 * (K_L * C_J + 1) * E_K) := (min_le_left _ _).trans (min_le_right _ _)
      rw [abs_sub_comm]
      have hpos : 0 < 2 * (K_L * C_J + 1) * E_K := by positivity
      have h1 : K_L * C_J * |t - t₀| < (K_L * C_J + 1) * δ := by
        have : K_L * C_J * |t - t₀| ≤ K_L * C_J * δ :=
          mul_le_mul_of_nonneg_left hdt.le (by positivity)
        nlinarith
      have h2 : (K_L * C_J + 1) * δ * E_K ≤ ε / 2 := by
        have h3 : 2 * (K_L * C_J + 1) * E_K * δ ≤ ε := (le_div_iff₀' hpos).mp hδ2
        linarith
      nlinarith
    have hterm2 : C_J * η_tol * (B - A) * E_K < ε / 2 := by
      have hpos : 0 < 2 * C_J * E_K * (B - A + 1) := by positivity
      have h1 : C_J * η_tol * (B - A) * E_K = (ε / 2) * ((B - A) / (B - A + 1)) := by
        dsimp only [η_tol]; field_simp [hpos.ne', hCJ_pos.ne', hEK_pos.ne']
      rw [h1]
      have hlt : (B - A) / (B - A + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    have hdom_bd : dist (J₁ t₁) (J₀ t₁) < ε := by
      rw [dist_eq_norm]
      calc ‖J₁ t₁ - J₀ t₁‖
        _ ≤ (‖J₁ t₀ - J₀ t₀‖ + |∫ s in t₀..t₁, C_J * η_tol|) *
              Real.exp |∫ s in t₀..t₁, K_L| := hgr
        _ ≤ (K_L * C_J * |t₀ - t| + C_J * η_tol * (B - A)) * E_K :=
            mul_le_mul (add_le_add hinit_bd hη_int) (Real.exp_le_exp.mpr hK_int)
              (Real.exp_pos _).le (by positivity)
        _ = K_L * C_J * |t₀ - t| * E_K + C_J * η_tol * (B - A) * E_K := by ring
        _ < ε := by linarith
    simpa only [Set.domRestrict_apply] using hdom_bd
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hid : (fderiv ℝ (w s) (γ₁ s)).comp (J₁ s) - (fderiv ℝ (w s) (γ₀ s)).comp (J₀ s) =
        (fderiv ℝ (w s) (γ₁ s)).comp (J₁ s - J₀ s) +
          (fderiv ℝ (w s) (γ₁ s) - fderiv ℝ (w s) (γ₀ s)).comp (J₀ s) := by
      ext y; simp [sub_eq_add_neg]
    rw [hid]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right
          ((norm_fderiv_slice_le (hL0 s) (hLip s) _).trans (hLK s)) (norm_nonneg _))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (hDf_diff s hs) (hJ₀_bd s hs) (norm_nonneg _) hη_pos.le).trans_eq
          (mul_comm _ _))

section DuhamelEstimate

variable [MeasurableSpace E] [BorelSpace E]

/-- Smooth-flow Duhamel estimate for a compact-in-time `C¹` velocity field `w` vanishing outside
`[a - 1, b + 1]` and solving the continuity equation together with `v`. -/
theorem smooth_flow_duhamel {ν : ℝ → FiniteMeasure E} {v w : ℝ → E → E} {L : ℝ → ℝ}
    {a b t₁ M_w K_L B B₁ Aχ : ℝ}
    (ht₁ : t₁ ∈ Icc a b) (hν : ContinuousOn ν (Icc a b))
    (hc : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    (hw_cd : ContDiff ℝ 1 (uncurry w))
    (hw_supp : ∀ t x, t ∉ Icc (a - 1) (b + 1) → w t x = 0)
    (hM0 : 0 ≤ M_w) (hw_M : ∀ t x, ‖w t x‖ ≤ M_w)
    (hL : IntegrableOn L (Icc (a - 2) (b + 2))) (hL0 : ∀ t, 0 ≤ L t)
    (hKL0 : 0 ≤ K_L) (hLK : ∀ t, L t ≤ K_L)
    (hw_Lip : ∀ t x y, ‖w t x - w t y‖ ≤ L t * ‖x - y‖)
    {χ ψ : E → ℝ} (hχ_cd : ContDiff ℝ 1 χ) (hχ_bd : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hAχ : 0 ≤ Aχ) (hχ_df : ∀ x, ‖fderiv ℝ χ x‖ ≤ Aχ)
    (hψ_cd : ContDiff ℝ 1 ψ) (hB0 : 0 ≤ B) (hψ_bd : ∀ y, |ψ y| ≤ B)
    (hB₁0 : 0 ≤ B₁) (hψ_df : ∀ y, ‖fderiv ℝ ψ y‖ ≤ B₁) :
    |∫ y, χ y * ψ y ∂(ν t₁ : Measure E) -
      ∫ x, χ x * ψ (ODE.nonautFlow w a b a x t₁) ∂(ν a : Measure E)| ≤
      B * Aχ * (∫ t in Ioo a b, ∫ y, ‖v t y‖ ∂(ν t : Measure E)) +
      B₁ * Real.exp (∫ s in (a - 2)..(b + 2), L s) *
        (∫ t in Ioo a b, ∫ y, χ y * ‖v t y - w t y‖ ∂(ν t : Measure E)) := by
  have hab : a ≤ b := ht₁.1.trans ht₁.2
  set A : ℝ := a - 2
  set B_t : ℝ := b + 2
  have hA_def : A = a - 2 := rfl
  have hB_def : B_t = b + 2 := rfl
  have hAB : A ≤ B_t := by linarith
  have hsub_ab : Icc a b ⊆ Icc A B_t := Icc_subset_Icc (by linarith) (by linarith)
  have hw_glob : ODE.IsGlobalCaratheodoryField w A B_t :=
    (ODE.isGlobalCaratheodoryField_iff w A B_t).mpr
      ⟨fun x ↦ (hw_cd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable,
        fun _ ↦ M_w, L, integrableOn_const (hs := measure_Icc_lt_top.ne), hL, fun _ ↦ hM0, hL0,
        .of_forall hw_M, .of_forall hw_Lip⟩
  let clampAB (t : ℝ) : ℝ := max A (min B_t t)
  have hclamp_mem (t : ℝ) : clampAB t ∈ Icc A B_t :=
    ⟨le_max_left _ _, max_le hAB (min_le_left _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Icc A B_t) : clampAB t = t := by
    dsimp [clampAB]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hclamp_cont : Continuous clampAB := continuous_const.max (continuous_const.min continuous_id)
  let Φ (q : ℝ × E) : E := ODE.nonautFlow w A B_t (clampAB q.1) q.2 t₁
  let varF (q : ℝ × E) (s : ℝ) (T : E →L[ℝ] E) : E →L[ℝ] E :=
    (fderiv ℝ (w s) (ODE.nonautFlow w A B_t (clampAB q.1) q.2 s)).comp T
  let J (q : ℝ × E) : E →L[ℝ] E :=
    ODE.nonautFlow (varF q) A B_t (clampAB q.1) (ContinuousLinearMap.id ℝ E) t₁
  have ht₁_AB : t₁ ∈ Icc A B_t := hsub_ab ht₁
  have ha_AB : a ∈ Icc A B_t := hsub_ab (left_mem_Icc.mpr hab)
  have ha1_AB : a - 1 ∈ Icc A B_t := ⟨by linarith [hA_def], by linarith [hB_def, hab]⟩
  have hb1_AB : b + 1 ∈ Icc A B_t := ⟨by linarith [hA_def, hab], by linarith [hB_def]⟩
  have hΦ_const_left {t : ℝ} (ht : t ≤ a - 1) (x : E) : Φ (t, x) = Φ (a - 1, x) := by
    have hs_mem : clampAB t ∈ Icc A (a - 1) :=
      ⟨le_max_left _ _, max_le (by linarith) ((min_le_right _ _).trans ht)⟩
    have hconst : EqOn (fun _ : ℝ ↦ x) (ODE.nonautFlow w A (a - 1) (clampAB t) x)
        (Icc A (a - 1)) := by
      refine (hw_glob.mono (Icc_subset_Icc_right (by linarith))).eqOn_nonautFlow_of_integral
        hs_mem continuousOn_const fun r hr ↦ ?_
      have h0 : ∫ s in clampAB t..r, w s x = 0 := by
        rw [intervalIntegral.integral_congr_ae]
        · exact intervalIntegral.integral_zero
        · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (a - 1))] with s hs hsu
          have hs_le : s ≤ a - 1 := (uIcc_subset_Icc hs_mem hr (uIoc_subset_uIcc hsu)).2
          exact hw_supp s x fun hm ↦ hs (le_antisymm hs_le hm.1)
      rw [h0, add_zero]
    have hflow_eq : ODE.nonautFlow w A B_t (clampAB t) x (a - 1) = x := by
      have hsub1 : Icc A (a - 1) ⊆ Icc A B_t := Icc_subset_Icc_right (by linarith)
      have hres := (hw_glob.mono hsub1).eqOn_nonautFlow_of_integral hs_mem
        ((hw_glob.continuousOn_nonautFlow (hclamp_mem t) x).mono hsub1)
        (fun r hr ↦ hw_glob.nonautFlow_eq_integral (hclamp_mem t) x r (hsub1 hr))
        ⟨by linarith, le_rfl⟩
      exact hres.trans (hconst ⟨by linarith, le_rfl⟩).symm
    dsimp only [Φ]
    rw [hclamp_eq ha1_AB, ← hw_glob.nonautFlow_comp (hclamp_mem t) ha1_AB ht₁_AB x, hflow_eq]
  have hΦ_const_right {t : ℝ} (ht : b + 1 ≤ t) (x : E) : Φ (t, x) = Φ (b + 1, x) := by
    have hs_mem : clampAB t ∈ Icc (b + 1) B_t :=
      ⟨le_max_of_le_right (le_min (by linarith) ht), max_le hAB (min_le_left _ _)⟩
    have hconst : EqOn (fun _ : ℝ ↦ x) (ODE.nonautFlow w (b + 1) B_t (clampAB t) x)
        (Icc (b + 1) B_t) := by
      refine (hw_glob.mono (Icc_subset_Icc_left (by linarith))).eqOn_nonautFlow_of_integral
        hs_mem continuousOn_const fun r hr ↦ ?_
      have h0 : ∫ s in clampAB t..r, w s x = 0 := by
        rw [intervalIntegral.integral_congr_ae]
        · exact intervalIntegral.integral_zero
        · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (b + 1))] with s hs hsu
          have hs_ge : b + 1 ≤ s := (uIcc_subset_Icc hs_mem hr (uIoc_subset_uIcc hsu)).1
          exact hw_supp s x fun hm ↦ hs (le_antisymm hm.2 hs_ge)
      rw [h0, add_zero]
    have hflow_eq : ODE.nonautFlow w A B_t (clampAB t) x (b + 1) = x := by
      have hsub1 : Icc (b + 1) B_t ⊆ Icc A B_t := Icc_subset_Icc_left (by linarith)
      have hres := (hw_glob.mono hsub1).eqOn_nonautFlow_of_integral hs_mem
        ((hw_glob.continuousOn_nonautFlow (hclamp_mem t) x).mono hsub1)
        (fun r hr ↦ hw_glob.nonautFlow_eq_integral (hclamp_mem t) x r (hsub1 hr))
        ⟨le_rfl, by linarith⟩
      exact hres.trans (hconst ⟨le_rfl, by linarith⟩).symm
    dsimp only [Φ]
    rw [hclamp_eq hb1_AB, ← hw_glob.nonautFlow_comp (hclamp_mem t) hb1_AB ht₁_AB x, hflow_eq]
  have hΦ_fd : ∀ q : ℝ × E, HasFDerivAt Φ
      ((J q).comp (ContinuousLinearMap.snd ℝ ℝ E -
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (w q.1 q.2))) q := fun ⟨t, x⟩ ↦ by
    by_cases ht_in : t ∈ Ioo A B_t
    · have hJx := (hasFDerivAt_nonautFlow_smooth hw_cd hw_glob hL hL0 hw_Lip
        (Ioo_subset_Icc_self ht_in) x).2.2.1 t₁ ht₁_AB
      have hback := hasFDerivAt_nonautFlow_back hw_cd.continuous hw_glob hM0 hw_M ht_in x
      have hxeq : ODE.nonautFlow w A B_t (max A (min B_t (t, x).1)) (t, x).2 t = x := by
        dsimp only
        rw [min_eq_right ht_in.2.le, max_eq_right ht_in.1.le,
          ODE.nonautFlow_init w (Ioo_subset_Icc_self ht_in) x]
      have hJx_at : HasFDerivAt (fun y ↦ ODE.nonautFlow w A B_t t y t₁)
          (ODE.nonautFlow
            (fun s T ↦ (fderiv ℝ (w s) (ODE.nonautFlow w A B_t t x s)).comp T)
            A B_t t (ContinuousLinearMap.id ℝ E) t₁)
          (ODE.nonautFlow w A B_t (max A (min B_t (t, x).1)) (t, x).2 t) := by
        rw [hxeq]; exact hJx
      have hcomp := hJx_at.comp (t, x) hback
      have hev : Φ =ᶠ[𝓝 (t, x)] (fun y ↦ ODE.nonautFlow w A B_t t y t₁) ∘
          (fun p : ℝ × E ↦ ODE.nonautFlow w A B_t (max A (min B_t p.1)) p.2 t) := by
        filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht_in, mem_univ x⟩] with p hp
        exact (hw_glob.nonautFlow_comp (hclamp_mem p.1)
          (Ioo_subset_Icc_self ht_in) ht₁_AB p.2).symm
      rw [show J (t, x) = ODE.nonautFlow
          (fun s T ↦ (fderiv ℝ (w s) (ODE.nonautFlow w A B_t t x s)).comp T)
          A B_t t (ContinuousLinearMap.id ℝ E) t₁ by
        dsimp [J, varF]; rw [hclamp_eq (Ioo_subset_Icc_self ht_in)]]
      exact hcomp.congr_of_eventuallyEq hev
    · rcases le_or_gt t A with htA | htA
      · have hw0 : w t x = 0 := hw_supp t x fun h ↦ by linarith [h.1, hA_def, htA]
        have hJa1 := (hasFDerivAt_nonautFlow_smooth hw_cd hw_glob hL hL0 hw_Lip
          ha1_AB x).2.2.1 t₁ ht₁_AB
        have hJeq : J (t, x) = ODE.nonautFlow
            (fun s T ↦ (fderiv ℝ (w s) (ODE.nonautFlow w A B_t (a - 1) x s)).comp T)
            A B_t (a - 1) (ContinuousLinearMap.id ℝ E) t₁ := by
          have hJt := (hasFDerivAt_nonautFlow_smooth hw_cd hw_glob hL hL0 hw_Lip
            (hclamp_mem t) x).2.2.1 t₁ ht₁_AB
          have hfun : (fun y ↦ ODE.nonautFlow w A B_t (clampAB t) y t₁) =
              fun y ↦ ODE.nonautFlow w A B_t (a - 1) y t₁ := funext fun y ↦ by
            simpa only [Φ, hclamp_eq ha1_AB] using
              hΦ_const_left (by linarith [hA_def, htA] : t ≤ a - 1) y
          rw [hfun] at hJt
          exact hJt.unique hJa1
        have hev :
            Φ =ᶠ[𝓝 (t, x)] (fun y ↦ ODE.nonautFlow w A B_t (a - 1) y t₁) ∘ Prod.snd := by
          filter_upwards [(isOpen_Iio.prod isOpen_univ).mem_nhds
            ⟨(by linarith [hA_def, htA] : t < a - 1), mem_univ x⟩] with p hp
          simpa only [Function.comp_apply, Φ, hclamp_eq ha1_AB] using
            hΦ_const_left hp.1.le p.2
        rw [hw0, ContinuousLinearMap.smulRight_zero, sub_zero, hJeq]
        exact (hJa1.comp (t, x) (hasFDerivAt_snd (𝕜 := ℝ))).congr_of_eventuallyEq hev
      · have htB : B_t ≤ t := le_of_not_gt fun hlt ↦ ht_in ⟨htA, hlt⟩
        have hw0 : w t x = 0 := hw_supp t x fun h ↦ by linarith [h.2, hB_def, htB]
        have hJb1 := (hasFDerivAt_nonautFlow_smooth hw_cd hw_glob hL hL0 hw_Lip
          hb1_AB x).2.2.1 t₁ ht₁_AB
        have hJeq : J (t, x) = ODE.nonautFlow
            (fun s T ↦ (fderiv ℝ (w s) (ODE.nonautFlow w A B_t (b + 1) x s)).comp T)
            A B_t (b + 1) (ContinuousLinearMap.id ℝ E) t₁ := by
          have hJt := (hasFDerivAt_nonautFlow_smooth hw_cd hw_glob hL hL0 hw_Lip
            (hclamp_mem t) x).2.2.1 t₁ ht₁_AB
          have hfun : (fun y ↦ ODE.nonautFlow w A B_t (clampAB t) y t₁) =
              fun y ↦ ODE.nonautFlow w A B_t (b + 1) y t₁ := funext fun y ↦ by
            simpa only [Φ, hclamp_eq hb1_AB] using
              hΦ_const_right (by linarith [hB_def, htB] : b + 1 ≤ t) y
          rw [hfun] at hJt
          exact hJt.unique hJb1
        have hev :
            Φ =ᶠ[𝓝 (t, x)] (fun y ↦ ODE.nonautFlow w A B_t (b + 1) y t₁) ∘ Prod.snd := by
          filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
            ⟨(by linarith [hB_def, htB] : b + 1 < t), mem_univ x⟩] with p hp
          simpa only [Function.comp_apply, Φ, hclamp_eq hb1_AB] using
            hΦ_const_right hp.1.le p.2
        rw [hw0, ContinuousLinearMap.smulRight_zero, sub_zero, hJeq]
        exact (hJb1.comp (t, x) (hasFDerivAt_snd (𝕜 := ℝ))).congr_of_eventuallyEq hev
  have hJ_cont : Continuous J :=
    (continuousOn_variational_prod hw_cd hw_glob hM0 hw_M hL hL0 hKL0 hLK hw_Lip
      ht₁_AB).comp_continuous (hclamp_cont.comp continuous_fst |>.prodMk continuous_snd)
      fun q ↦ ⟨hclamp_mem q.1, mem_univ q.2⟩
  have hΦ_cd : ContDiff ℝ 1 Φ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun q ↦ (hΦ_fd q).differentiableAt, ?_⟩
    have heq : fderiv ℝ Φ = fun q ↦ (J q).comp (ContinuousLinearMap.snd ℝ ℝ E -
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (w q.1 q.2)) :=
      funext fun q ↦ (hΦ_fd q).fderiv
    rw [heq]
    have hsm : Continuous fun q : ℝ × E ↦
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (w q.1 q.2) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × E) E
        (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp hw_cd.continuous
    exact hJ_cont.clm_comp (continuous_const.sub hsm)
  set C_J : ℝ := Real.exp (∫ s in A..B_t, L s)
  have hJ_bd (q : ℝ × E) : ‖J q‖ ≤ C_J :=
    (hasFDerivAt_nonautFlow_smooth hw_cd hw_glob hL hL0 hw_Lip
      (hclamp_mem q.1) q.2).2.2.2 t₁ ht₁_AB
  let U (q : ℝ × E) : ℝ := χ q.2 * ψ (Φ q)
  have hU_cd : ContDiff ℝ 1 U := (hχ_cd.comp contDiff_snd).mul (hψ_cd.comp hΦ_cd)
  have hU_bd (q : ℝ × E) : ‖U q‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd q.2).1]
    exact (mul_le_mul (hχ_bd q.2).2 (hψ_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hU_fd (q : ℝ × E) : HasFDerivAt U
      (χ q.2 • ((fderiv ℝ ψ (Φ q)).comp ((J q).comp (ContinuousLinearMap.snd ℝ ℝ E -
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (w q.1 q.2)))) +
      ψ (Φ q) • ((fderiv ℝ χ q.2).comp (ContinuousLinearMap.snd ℝ ℝ E))) q := by
    have h1 : HasFDerivAt (fun p : ℝ × E ↦ χ p.2)
        ((fderiv ℝ χ q.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) q :=
      ((hχ_cd.differentiable one_ne_zero) q.2).hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ))
    have h2 : HasFDerivAt (fun p : ℝ × E ↦ ψ (Φ p))
        ((fderiv ℝ ψ (Φ q)).comp ((J q).comp (ContinuousLinearMap.snd ℝ ℝ E -
          (ContinuousLinearMap.fst ℝ ℝ E).smulRight (w q.1 q.2)))) q :=
      ((hψ_cd.differentiable one_ne_zero) (Φ q)).hasFDerivAt.comp q (hΦ_fd q)
    exact h1.mul h2
  have hnorm_snd : ‖ContinuousLinearMap.snd ℝ ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦
      (norm_snd_le p).trans_eq (one_mul _).symm
  have hDU_bd (q : ℝ × E) : ‖fderiv ℝ U q‖ ≤ B₁ * (C_J * (1 + M_w)) + B * Aχ := by
    rw [(hU_fd q).fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_bd q.2).1]
      have hL₀ : ‖ContinuousLinearMap.snd ℝ ℝ E -
          (ContinuousLinearMap.fst ℝ ℝ E).smulRight (w q.1 q.2)‖ ≤ 1 + M_w := by
        refine (norm_sub_le _ _).trans (add_le_add hnorm_snd ?_)
        refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun p ↦ ?_
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
          norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (norm_fst_le p) (hw_M q.1 q.2) (norm_nonneg _)
          (norm_nonneg _)).trans_eq (mul_comm _ _)
      calc χ q.2 * ‖(fderiv ℝ ψ (Φ q)).comp ((J q).comp _)‖
        _ ≤ 1 * (‖fderiv ℝ ψ (Φ q)‖ * (‖J q‖ * (1 + M_w))) := by
            refine mul_le_mul (hχ_bd q.2).2 ?_ (norm_nonneg _) zero_le_one
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            exact mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left hL₀ (norm_nonneg _))) (norm_nonneg _)
        _ ≤ B₁ * (C_J * (1 + M_w)) := by
            rw [one_mul]
            exact mul_le_mul (hψ_df _) (mul_le_mul_of_nonneg_right (hJ_bd q) (by linarith))
              (by positivity) hB₁0
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hψ_bd _) ?_ (norm_nonneg _) hB0
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (hχ_df q.2) hnorm_snd (norm_nonneg _) hAχ).trans_eq (mul_one _))
  have hend := hc.intervalIntegral_integral_fderiv_eq_sub hν hU_cd hU_bd hDU_bd
    (left_mem_Icc.mpr hab) ht₁
  have hUt₁ : ∀ y, U (t₁, y) = χ y * ψ y := fun y ↦ by
    simp only [U, Φ, hclamp_eq ht₁_AB, ODE.nonautFlow_init w ht₁_AB y]
  have hUa : ∀ x, U (a, x) = χ x * ψ (ODE.nonautFlow w a b a x t₁) := fun x ↦ by
    have heq := (hw_glob.mono hsub_ab).eqOn_nonautFlow_of_integral (left_mem_Icc.mpr hab)
      ((hw_glob.continuousOn_nonautFlow ha_AB x).mono hsub_ab)
      (fun r hr ↦ hw_glob.nonautFlow_eq_integral ha_AB x r (hsub_ab hr)) ht₁
    simp only [U, Φ, hclamp_eq ha_AB, heq]
  simp_rw [hUt₁, hUa] at hend
  rw [← hend, intervalIntegral.integral_of_le ht₁.1, integral_Ioc_eq_integral_Ioo]
  have hpt : ∀ t x, ‖fderiv ℝ U (t, x) (1, v t x)‖ ≤
      B * Aχ * ‖v t x‖ + B₁ * C_J * (χ x * ‖v t x - w t x‖) := fun t x ↦ by
    rw [(hU_fd (t, x)).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', one_smul, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · rw [Real.norm_eq_abs, abs_mul]
      calc |ψ (Φ (t, x))| * |fderiv ℝ χ x (v t x)|
        _ ≤ B * (Aχ * ‖v t x‖) :=
            mul_le_mul (hψ_bd _) ((fderiv ℝ χ x).le_of_opNorm_le (hχ_df x) (v t x))
              (abs_nonneg _) hB0
        _ = B * Aχ * ‖v t x‖ := by ring
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bd x).1]
      have h1 : |fderiv ℝ ψ (Φ (t, x)) (J (t, x) (v t x - w t x))| ≤
          B₁ * (C_J * ‖v t x - w t x‖) :=
        ((fderiv ℝ ψ _).le_of_opNorm_le (hψ_df _) _).trans
          (mul_le_mul_of_nonneg_left ((J (t, x)).le_of_opNorm_le (hJ_bd _) _) hB₁0)
      calc χ x * |fderiv ℝ ψ (Φ (t, x)) (J (t, x) (v t x - w t x))|
        _ ≤ χ x * (B₁ * (C_J * ‖v t x - w t x‖)) := mul_le_mul_of_nonneg_left h1 (hχ_bd x).1
        _ = B₁ * C_J * (χ x * ‖v t x - w t x‖) := by ring
  have hdiff_int : IntegrableOn (fun t ↦ ∫ y, χ y * ‖v t y - w t y‖ ∂(ν t : Measure E))
      (Ioo a b) := by
    have hF : Measurable (uncurry fun t y ↦ χ y * ‖v t y - w t y‖) :=
      (hχ_cd.continuous.measurable.comp measurable_snd).mul
        (hc.measurable_velocity.sub hw_cd.continuous.measurable).norm
    have hae_fin : ∀ᵐ t ∂volume.restrict (Ioo a b), (ν t : Measure E) univ ≠ (∞ : ℝ≥0∞) :=
      .of_forall fun _ ↦ measure_ne_top _ _
    refine (hc.integrableOn_integral_norm.add
      (hc.integrableOn_measureReal_univ.const_mul M_w)).mono'
      (hF.stronglyMeasurable.aestronglyMeasurable_integral_measure hc.measurable hae_fin) ?_
    filter_upwards [hc.ae_isFiniteMeasure_and_integrable] with t ⟨_, hvi⟩
    have hdom_x : Integrable (fun y ↦ ‖v t y‖ + M_w) (ν t : Measure E) :=
      hvi.norm.add (integrable_const M_w)
    refine (norm_integral_le_of_norm_le hdom_x (.of_forall fun y ↦ ?_)).trans_eq ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (hχ_bd y).1 (norm_nonneg _))]
      calc χ y * ‖v t y - w t y‖ ≤ 1 * (‖v t y‖ + ‖w t y‖) :=
            mul_le_mul (hχ_bd y).2 (norm_sub_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ‖v t y‖ + M_w := by rw [one_mul]; linarith [hw_M t y]
    · rw [integral_add hvi.norm (integrable_const M_w), integral_const, smul_eq_mul, mul_comm,
        Pi.add_apply]
  have hrhs_int : IntegrableOn (fun t ↦ B * Aχ * (∫ y, ‖v t y‖ ∂(ν t : Measure E)) +
      B₁ * C_J * (∫ y, χ y * ‖v t y - w t y‖ ∂(ν t : Measure E))) (Ioo a b) :=
    (hc.integrableOn_integral_norm.const_mul _).add (hdiff_int.const_mul _)
  have hinner_bd : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖∫ y, fderiv ℝ U (t, y) (1, v t y) ∂(ν t : Measure E)‖ ≤
        B * Aχ * (∫ y, ‖v t y‖ ∂(ν t : Measure E)) +
          B₁ * C_J * (∫ y, χ y * ‖v t y - w t y‖ ∂(ν t : Measure E)) := by
    filter_upwards [hc.ae_isFiniteMeasure_and_integrable] with t ⟨_, hvi⟩
    have hχvw_int : Integrable (fun y ↦ χ y * ‖v t y - w t y‖) (ν t : Measure E) := by
      have hm : Measurable fun y ↦ χ y * ‖v t y - w t y‖ :=
        hχ_cd.continuous.measurable.mul
          ((hc.measurable_velocity.comp measurable_prodMk_left).sub
            (hw_cd.continuous.comp (Continuous.prodMk_right t)).measurable).norm
      refine (hvi.norm.add (integrable_const M_w)).mono' hm.aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hχ_bd y).1 (norm_nonneg _))]
      calc χ y * ‖v t y - w t y‖ ≤ 1 * (‖v t y‖ + ‖w t y‖) :=
            mul_le_mul (hχ_bd y).2 (norm_sub_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ‖v t y‖ + M_w := by rw [one_mul]; linarith [hw_M t y]
    have hdom_i : Integrable (fun y ↦ B * Aχ * ‖v t y‖ + B₁ * C_J * (χ y * ‖v t y - w t y‖))
        (ν t : Measure E) := (hvi.norm.const_mul _).add (hχvw_int.const_mul _)
    refine (norm_integral_le_of_norm_le hdom_i (.of_forall fun y ↦ hpt t y)).trans_eq ?_
    rw [integral_add (hvi.norm.const_mul _) (hχvw_int.const_mul _),
      integral_const_mul, integral_const_mul]
  calc |∫ t in Ioo a t₁, ∫ y, fderiv ℝ U (t, y) (1, v t y) ∂(ν t : Measure E)|
    _ ≤ ∫ t in Ioo a t₁, (B * Aχ * (∫ y, ‖v t y‖ ∂(ν t : Measure E)) +
          B₁ * C_J * (∫ y, χ y * ‖v t y - w t y‖ ∂(ν t : Measure E))) :=
        norm_integral_le_of_norm_le (hrhs_int.mono_set (Ioo_subset_Ioo_right ht₁.2))
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht₁.2) hinner_bd)
    _ ≤ ∫ t in Ioo a b, (B * Aχ * (∫ y, ‖v t y‖ ∂(ν t : Measure E)) +
          B₁ * C_J * (∫ y, χ y * ‖v t y - w t y‖ ∂(ν t : Measure E))) :=
        setIntegral_mono_set hrhs_int (.of_forall fun t ↦ add_nonneg
          (mul_nonneg (mul_nonneg hB0 hAχ) (integral_nonneg fun _ ↦ norm_nonneg _))
          (mul_nonneg (mul_nonneg hB₁0 (Real.exp_nonneg _))
            (integral_nonneg fun y ↦ mul_nonneg (hχ_bd y).1 (norm_nonneg _))))
          (.of_forall fun _ ht ↦ Ioo_subset_Ioo_right ht₁.2 ht)
    _ = B * Aχ * (∫ t in Ioo a b, ∫ y, ‖v t y‖ ∂(ν t : Measure E)) +
        B₁ * C_J *
          (∫ t in Ioo a b, ∫ y, χ y * ‖v t y - w t y‖ ∂(ν t : Measure E)) := by
        rw [integral_add (hc.integrableOn_integral_norm.const_mul _) (hdiff_int.const_mul _),
          integral_const_mul, integral_const_mul]

end DuhamelEstimate

end SmoothFlowTransport

end MeasureTheory
