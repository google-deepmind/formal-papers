/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.HalfPlaneIteration.Nontangential
public import TauCeti.Analysis.Complex.Pick.Nevanlinna

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Herglotz–Nevanlinna Characterization of Parabolic Self-Maps at Infinity

Nevanlinna–Herglotz integral representation for parabolic holomorphic self-maps of
`upperHalfPlaneSet`:

1. **Cayley measure pushforward & Nevanlinna kernel properties**:
   `I_mul_herglotzTransform_map_boundaryCayley`, `differentiableOn_integral_nevanlinnaKernel`,
   `im_integral_nevanlinnaKernel`,
   `hasUHPInfNontangentialLimit_integral_nevanlinnaKernel_div_id`, and triple uniqueness
   `herglotz_representation_unique`.
2. **Herglotz characterization & reflection**: `uhpHerglotzShift`, `uhpHerglotzMeasure`,
   `IsParabolicAtInf.eq_add_uhpHerglotz`, `isParabolicAtInf_iff_exists_herglotz`, `uhpReflect`, and
   `IsParabolicAtInf.uhpReflect`.
3. **Witnesses**: parabolic real translations `z + β` (`β ≠ 0`), non-parabolic identity `id`,
   and hyperbolic scaling `2 * z` with multiplier `2 ≠ 1`.

## Main declarations

- `Complex.I_mul_herglotzTransform_map_boundaryCayley`,
  `Complex.differentiableOn_integral_nevanlinnaKernel`, `Complex.im_integral_nevanlinnaKernel`,
  `Complex.hasUHPInfNontangentialLimit_integral_nevanlinnaKernel_div_id`,
  `Complex.herglotz_representation_unique`
- `Complex.uhpHerglotzShift`, `Complex.uhpHerglotzMeasure`,
  `Complex.IsParabolicAtInf.eq_add_uhpHerglotz`,
  `Complex.IsParabolicAtInf.uhpHerglotzShift_or_uhpHerglotzMeasure_ne_zero`,
  `Complex.IsParabolicAtInf.eq_uhpHerglotzShift_and_uhpHerglotzMeasure`,
  `Complex.isParabolicAtInf_iff_exists_herglotz`
- `Complex.uhpReflect`, `Complex.IsParabolicAtInf.uhpReflect`
- `Complex.isParabolicAtInf_add_real`, `Complex.not_isParabolicAtInf_id`,
  `Complex.not_isParabolicAtInf_mul_two`

## References

* Francisco J. Cruz-Zamorano, *Characterization of finite shift via Herglotz's representation*,
  arXiv:2407.10664 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate OnePoint

namespace Complex

/-! ### Section 1: Nevanlinna Kernel Integrals and Uniqueness -/

section NevanlinnaUniqueness

private lemma tendsto_div_of_tendsto_norm_atTop {α : Type*} {l : Filter α} {f : α → ℂ}
    (hf : Tendsto (fun a ↦ ‖f a‖) l atTop) (c : ℂ) :
    Tendsto (fun a ↦ c / f a) l (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hnorm : Tendsto (fun a ↦ ‖c‖ / ‖f a‖) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hf
  exact hnorm.congr fun a ↦ (norm_div c (f a)).symm

/-- Exact Herglotz-transform representation of the Nevanlinna kernel integral of a finite measure
`μ` on `ℝ`. -/
theorem I_mul_herglotzTransform_map_boundaryCayley (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    I * (μ.map TauCeti.boundaryCayley).herglotzTransform (uhpToDisc 1 z) =
      ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ := by
  have _ : IsFiniteMeasure (μ.map TauCeti.boundaryCayley) :=
    Measure.isFiniteMeasure_map μ TauCeti.boundaryCayley
  have hpush : (μ.map TauCeti.boundaryCayley).cayleyPushforward = μ := by
    simpa using μ.cayleyPushforward_map_boundaryCayley_add_smul_dirac 0
  have h := TauCeti.I_mul_herglotzTransform_cayley_eq (μ.map TauCeti.boundaryCayley) hz
  rw [hpush, Measure.real, Measure.map_boundaryCayley_apply_one] at h
  simpa [uhpToDisc_one] using h

/-- For any finite Borel measure `μ` on `ℝ`, `z ↦ ∫ t, nevanlinnaKernel z t ∂μ` is holomorphic on
`upperHalfPlaneSet`. -/
theorem differentiableOn_integral_nevanlinnaKernel (μ : Measure ℝ) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (fun z ↦ ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ) upperHalfPlaneSet := by
  let ν : Measure Circle := μ.map TauCeti.boundaryCayley
  have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ TauCeti.boundaryCayley
  have hdiff : DifferentiableOn ℂ (fun z ↦ I * ν.herglotzTransform (uhpToDisc 1 z))
      upperHalfPlaneSet :=
    (differentiableOn_const I).mul
      (ν.differentiableOn_herglotzTransform.comp (differentiableOn_uhpToDisc_uhp 1)
        (bijOn_uhpToDisc norm_one).mapsTo)
  exact hdiff.congr (fun z hz ↦ (I_mul_herglotzTransform_map_boundaryCayley μ hz).symm)

/-- The imaginary part of `∫ t, nevanlinnaKernel z t ∂μ` for a finite measure `μ` on `ℝ` is
`∫ t, z.im * (1 + t^2) / normSq (t - z) ∂μ`. -/
theorem im_integral_nevanlinnaKernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ).im =
      ∫ t : ℝ, z.im * (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z) ∂μ := by
  have hint := TauCeti.integrable_nevanlinnaKernel hz μ
  change Complex.imCLM (∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ) = _
  rw [← Complex.imCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  exact TauCeti.nevanlinnaKernel_im z t

/-- Nonnegativity of `(∫ t, nevanlinnaKernel z t ∂μ).im` on `upperHalfPlaneSet`. -/
theorem im_integral_nevanlinnaKernel_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    0 ≤ (∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ).im := by
  rw [im_integral_nevanlinnaKernel μ hz]
  refine integral_nonneg fun t ↦ ?_
  exact div_nonneg (mul_nonneg hz.le (by positivity)) (Complex.normSq_nonneg _)

/-- At `z = I`, the Nevanlinna kernel is identically `I` for all `t : ℝ`. -/
theorem nevanlinnaKernel_I (t : ℝ) : TauCeti.nevanlinnaKernel I t = I := by
  rw [TauCeti.nevanlinnaKernel_def]
  have hden : (t : ℂ) - I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  field_simp [hden]
  rw [mul_sub, I_mul_I]
  ring

/-- Evaluation of the Nevanlinna integral at `z = I`:
`∫ t, nevanlinnaKernel I t ∂μ = μ.real univ * I`. -/
theorem integral_nevanlinnaKernel_I (μ : Measure ℝ) :
    ∫ t : ℝ, TauCeti.nevanlinnaKernel I t ∂μ = (μ.real univ : ℂ) * I := by
  simp [nevanlinnaKernel_I, integral_const]

/-- Nontangential decay of `(∫ t, nevanlinnaKernel z t ∂μ) / z → 0` as `z → ∞` within any
upper half-plane Stolz cone `uhpInfCone δ`. -/
theorem hasUHPInfNontangentialLimit_integral_nevanlinnaKernel_div_id (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    HasUHPInfNontangentialLimit (fun z ↦ (∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ) / z) 0 := by
  intro δ hδ
  have hev : ∀ᶠ z in comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ), 1 ≤ z.im ∧ z ∈ uhpInfCone δ :=
    eventually_inf_principal.mpr (Filter.eventually_comap.mpr
      (eventually_atTop.mpr ⟨1, fun y hy z hzim hz_cone ↦ ⟨hzim ▸ hy, hz_cone⟩⟩))
  have hlim : Tendsto (fun z : ℂ ↦ ∫ t : ℝ, TauCeti.nevanlinnaKernel z t / z ∂μ)
      (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 (∫ _ : ℝ, (0 : ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ δ + 2) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [hev] with z _
      exact ((TauCeti.measurable_nevanlinnaKernel z).div_const z).aestronglyMeasurable
    · filter_upwards [hev] with z ⟨hz1, hz_cone⟩
      refine ae_of_all _ fun t ↦ ?_
      obtain ⟨hz_uhp, hz_re⟩ := mem_uhpInfCone_iff.mp hz_cone
      have hzim : 0 < z.im := hz_uhp
      have htz_ge_im : z.im ≤ ‖(t : ℂ) - z‖ := by
        calc z.im = |((t : ℂ) - z).im| := by simp [abs_of_nonneg hzim.le]
          _ ≤ ‖(t : ℂ) - z‖ := Complex.abs_im_le_norm _
      have hz_norm_ge : 1 ≤ ‖z‖ := hz1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
      have htz_ne : (t : ℂ) - z ≠ 0 := norm_pos_iff.mp (hzim.trans_le htz_ge_im)
      have hsplit : TauCeti.nevanlinnaKernel z t / z =
          1 / (z * ((t : ℂ) - z)) + (t : ℂ) / ((t : ℂ) - z) := by
        rw [TauCeti.nevanlinnaKernel_def]
        field_simp [hz_ne, htz_ne]
      have ht_bd : |t| ≤ (δ + 1) * ‖(t : ℂ) - z‖ := by
        have htre : |t - z.re| ≤ ‖(t : ℂ) - z‖ := by
          simpa using Complex.abs_re_le_norm ((t : ℂ) - z)
        have htri : |t| ≤ |t - z.re| + |z.re| := by
          simpa using abs_add_le (t - z.re) z.re
        have hδ_mul : δ * z.im ≤ δ * ‖(t : ℂ) - z‖ := mul_le_mul_of_nonneg_left htz_ge_im hδ.le
        linarith
      have h1 : ‖1 / (z * ((t : ℂ) - z))‖ ≤ 1 := by
        rw [norm_div, norm_one, norm_mul]
        exact div_le_one_of_le₀
          (one_le_mul_of_one_le_of_one_le hz_norm_ge (hz1.trans htz_ge_im)) (by positivity)
      have h2 : ‖(t : ℂ) / ((t : ℂ) - z)‖ ≤ δ + 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        exact (div_le_iff₀ (hzim.trans_le htz_ge_im)).mpr ht_bd
      calc ‖TauCeti.nevanlinnaKernel z t / z‖
          = ‖1 / (z * ((t : ℂ) - z)) + (t : ℂ) / ((t : ℂ) - z)‖ := by rw [hsplit]
        _ ≤ ‖1 / (z * ((t : ℂ) - z))‖ + ‖(t : ℂ) / ((t : ℂ) - z)‖ := norm_add_le _ _
        _ ≤ 1 + (δ + 1) := add_le_add h1 h2
        _ = δ + 2 := by ring
    · refine ae_of_all _ fun t ↦ ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      refine eventually_inf_principal.mpr (Filter.eventually_comap.mpr ?_)
      rw [eventually_atTop]
      refine ⟨max (3 / ε) (max (3 * |t| / ε) 1), fun y hy z hzim hz_cone ↦ ?_⟩
      have hzim' : 0 < z.im := (mem_uhpInfCone_iff.mp hz_cone).1
      have htz_ge_im : z.im ≤ ‖(t : ℂ) - z‖ := by
        calc z.im = |((t : ℂ) - z).im| := by simp [abs_of_nonneg hzim'.le]
          _ ≤ ‖(t : ℂ) - z‖ := Complex.abs_im_le_norm _
      have hz_ge_im : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
      have htz_ne : (t : ℂ) - z ≠ 0 := norm_pos_iff.mp (hzim'.trans_le htz_ge_im)
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (hzim'.trans_le hz_ge_im)
      have h1_lt : 3 / ε ≤ z.im := hzim ▸ le_trans (le_max_left _ _) hy
      have h2_lt : 3 * |t| / ε ≤ z.im :=
        hzim ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
      have h3_lt : 1 ≤ z.im := hzim ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
      have hsplit : TauCeti.nevanlinnaKernel z t / z =
          1 / (z * ((t : ℂ) - z)) + (t : ℂ) / ((t : ℂ) - z) := by
        rw [TauCeti.nevanlinnaKernel_def]; field_simp [hz_ne, htz_ne]
      have hterm1 : ‖1 / (z * ((t : ℂ) - z))‖ ≤ ε / 3 := by
        rw [norm_div, norm_one, norm_mul, div_le_iff₀ (mul_pos (hzim'.trans_le hz_ge_im)
          (hzim'.trans_le htz_ge_im))]
        have hbd : 3 / ε ≤ ‖z‖ * ‖(t : ℂ) - z‖ := by
          calc 3 / ε ≤ z.im := h1_lt
            _ = z.im * 1 := (mul_one _).symm
            _ ≤ ‖z‖ * ‖(t : ℂ) - z‖ := mul_le_mul hz_ge_im (h3_lt.trans htz_ge_im)
                zero_le_one (hzim'.trans_le hz_ge_im).le
        have h := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ ε / 3)
        rwa [show (ε / 3) * (3 / ε) = 1 by field_simp [hε.ne']] at h
      have hterm2 : ‖(t : ℂ) / ((t : ℂ) - z)‖ ≤ ε / 3 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          div_le_iff₀ (hzim'.trans_le htz_ge_im)]
        have h := mul_le_mul_of_nonneg_left (h2_lt.trans htz_ge_im) (by positivity : 0 ≤ ε / 3)
        rwa [show (ε / 3) * (3 * |t| / ε) = |t| by field_simp [hε.ne']] at h
      rw [Complex.dist_eq, sub_zero, hsplit]
      exact (norm_add_le _ _).trans_lt (by linarith)
  rw [integral_zero] at hlim
  exact hlim.congr fun z ↦ by rw [integral_div]

/-- Full uniqueness of Nevanlinna–Herglotz triples `(α, β, μ)` on `upperHalfPlaneSet`. -/
theorem herglotz_representation_unique {α₁ α₂ β₁ β₂ : ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ z ∈ upperHalfPlaneSet,
      (α₁ : ℂ) * z + (β₁ : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ₁ =
        (α₂ : ℂ) * z + (β₂ : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ₂) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ μ₁ = μ₂ := by
  have hlim : ∀ (α β : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ],
      Tendsto (fun y : ℝ ↦
        ((α : ℂ) * ((y : ℂ) * I) + (β : ℂ) +
          ∫ t : ℝ, TauCeti.nevanlinnaKernel ((y : ℂ) * I) t ∂μ) / ((y : ℂ) * I))
        atTop (𝓝 (α : ℂ)) := by
    intro α β μ _
    have h0 := (hasUHPInfNontangentialLimit_integral_nevanlinnaKernel_div_id μ).tendsto_pure_im
    have hnorm : Tendsto (fun y : ℝ ↦ ‖(y : ℂ) * I‖) atTop atTop := by
      have heq : (fun y : ℝ ↦ ‖(y : ℂ) * I‖) = fun y : ℝ ↦ |y| := by
        ext y; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      rw [heq]
      exact Filter.tendsto_atTop_mono (fun y ↦ le_abs_self y) tendsto_id
    have hinv : Tendsto (fun y : ℝ ↦ (β : ℂ) / ((y : ℂ) * I)) atTop (𝓝 0) :=
      tendsto_div_of_tendsto_norm_atTop hnorm (β : ℂ)
    have hsum := ((tendsto_const_nhds (x := (α : ℂ))).add hinv).add h0
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    field_simp [hy0, Complex.I_ne_zero]
  have h1 := (hlim α₁ β₁ μ₁).congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hz : (y : ℂ) * I ∈ upperHalfPlaneSet := by
      change 0 < ((y : ℂ) * I).im; simpa using hy
    rw [h _ hz])
  have h2 := hlim α₂ β₂ μ₂
  have hα : α₁ = α₂ := Complex.ofReal_injective (tendsto_nhds_unique h1 h2)
  subst hα
  have hI := h I (by simp)
  rw [integral_nevanlinnaKernel_I, integral_nevanlinnaKernel_I] at hI
  have hre := congrArg Complex.re hI
  simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, zero_mul,
    add_zero, zero_add] at hre
  subst hre
  refine ⟨rfl, rfl, Measure.ext_of_integral_nevanlinnaKernel fun z hz ↦ ?_⟩
  have hz_eq := h z hz
  linear_combination hz_eq

end NevanlinnaUniqueness

/-! ### Section 2: Herglotz Characterization of Parabolic Self-Maps and Reflection -/

section HerglotzCharacterization

/-- The Herglotz shift parameter `β = (f I).re` of a parabolic self-map of `ℍ` at `∞`. -/
@[expose] noncomputable def uhpHerglotzShift (f : ℂ → ℂ) : ℝ :=
  (f I).re

/-- Definitional formula for `Complex.uhpHerglotzShift`. -/
theorem uhpHerglotzShift_def (f : ℂ → ℂ) : uhpHerglotzShift f = (f I).re := rfl

private lemma exists_herglotz_of_isParabolicAtInf {f : ℂ → ℂ} (hf : IsParabolicAtInf f) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ z ∈ upperHalfPlaneSet,
        f z = z + (f I).re + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ := by
  have him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (f z).im := fun z hz ↦ (hf.1.2.1 hz).le
  obtain ⟨ρ, α, hρ_fin, _, hrep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hf.1.1 him
  have hρ_inst : IsFiniteMeasure ρ := hρ_fin
  have hlim_div : Tendsto (fun y : ℝ ↦ f ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1) :=
    hf.2.2.tendsto_pure_im
  have hlim_nevan : Tendsto (fun y : ℝ ↦
      ((α : ℂ) * ((y : ℂ) * I) + ∫ t : ℝ, TauCeti.nevanlinnaKernel ((y : ℂ) * I) t ∂ρ +
        (f I).re) / ((y : ℂ) * I))
      atTop (𝓝 (α : ℂ)) := by
    have h0 := (hasUHPInfNontangentialLimit_integral_nevanlinnaKernel_div_id ρ).tendsto_pure_im
    have hnorm : Tendsto (fun y : ℝ ↦ ‖(y : ℂ) * I‖) atTop atTop := by
      have heq : (fun y : ℝ ↦ ‖(y : ℂ) * I‖) = fun y : ℝ ↦ |y| := by
        ext y; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      rw [heq]
      exact Filter.tendsto_atTop_mono (fun y ↦ le_abs_self y) tendsto_id
    have hinv : Tendsto (fun y : ℝ ↦ ((f I).re : ℂ) / ((y : ℂ) * I)) atTop (𝓝 0) :=
      tendsto_div_of_tendsto_norm_atTop hnorm _
    have hsum := ((tendsto_const_nhds (x := (α : ℂ))).add h0).add hinv
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    field_simp [hy0, Complex.I_ne_zero]
  have hlim_nevan' := hlim_nevan.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hz : (y : ℂ) * I ∈ upperHalfPlaneSet := by change 0 < ((y : ℂ) * I).im; simpa using hy
    rw [← hrep _ hz])
  have hα : α = 1 := Complex.ofReal_injective (tendsto_nhds_unique hlim_nevan' hlim_div)
  refine ⟨ρ, hρ_fin, fun z hz ↦ ?_⟩
  rw [hrep z hz, hα]
  push_cast
  ring_nf

/-- The canonical Herglotz–Nevanlinna measure `uhpHerglotzMeasure f : Measure ℝ` of a parabolic
self-map `f` of `ℍ` at `∞` (equal to `0` when `f` has no such representation). -/
noncomputable def uhpHerglotzMeasure (f : ℂ → ℂ) : Measure ℝ := by
  classical
  exact if h : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ z ∈ upperHalfPlaneSet, f z = z + (f I).re + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ
    then Classical.choose h else 0

/-- `Complex.uhpHerglotzMeasure f` is always a finite measure. -/
instance instIsFiniteMeasureUhpHerglotzMeasure (f : ℂ → ℂ) :
    IsFiniteMeasure (uhpHerglotzMeasure f) := by
  classical
  by_cases h : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ z ∈ upperHalfPlaneSet, f z = z + (f I).re + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ
  · have hμ := (Classical.choose_spec h).1
    have heq : uhpHerglotzMeasure f = Classical.choose h := by
      rw [uhpHerglotzMeasure]; exact dite_eq_left_of_eq_true (eq_true h)
    rwa [heq]
  · have heq : uhpHerglotzMeasure f = 0 := by
      rw [uhpHerglotzMeasure]; exact dite_eq_right_of_eq_false (eq_false h)
    rw [heq]; infer_instance

/-- **Herglotz–Nevanlinna formula** for any `IsParabolicAtInf f`:
`f z = z + uhpHerglotzShift f + ∫ t, nevanlinnaKernel z t ∂(uhpHerglotzMeasure f)` on `ℍ`. -/
theorem IsParabolicAtInf.eq_add_uhpHerglotz {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    f z = z + (uhpHerglotzShift f : ℂ) +
      ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂(uhpHerglotzMeasure f) := by
  classical
  have hex := exists_herglotz_of_isParabolicAtInf hf
  have hspec := (Classical.choose_spec hex).2 z hz
  have heq : uhpHerglotzMeasure f = Classical.choose hex := by
    rw [uhpHerglotzMeasure]; exact dite_eq_left_of_eq_true (eq_true hex)
  rw [heq, uhpHerglotzShift_def]
  exact hspec

/-- For `IsParabolicAtInf f`, the pair `(uhpHerglotzShift f, uhpHerglotzMeasure f)` is not
simultaneously zero. -/
theorem IsParabolicAtInf.uhpHerglotzShift_or_uhpHerglotzMeasure_ne_zero {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) : uhpHerglotzShift f ≠ 0 ∨ uhpHerglotzMeasure f ≠ 0 := by
  by_contra h0
  push Not at h0
  have hI := hf.eq_add_uhpHerglotz (show I ∈ upperHalfPlaneSet by simp)
  rw [h0.1, h0.2, Complex.ofReal_zero, add_zero, integral_zero_measure, add_zero] at hI
  exact hf.1.2.2 I (by simp) hI

/-- Uniqueness identification of `uhpHerglotzShift f` and `uhpHerglotzMeasure f`. -/
theorem IsParabolicAtInf.eq_uhpHerglotzShift_and_uhpHerglotzMeasure {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {β : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      f z = z + (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ) :
    β = uhpHerglotzShift f ∧ μ = uhpHerglotzMeasure f := by
  have hcmp : ∀ z ∈ upperHalfPlaneSet,
      ((1 : ℝ) : ℂ) * z + (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ =
        ((1 : ℝ) : ℂ) * z + (uhpHerglotzShift f : ℂ) +
          ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂(uhpHerglotzMeasure f) := fun z hz ↦ by
    simpa [one_mul] using (hrep z hz).symm.trans (hf.eq_add_uhpHerglotz hz)
  exact (herglotz_representation_unique hcmp).2

private lemma isParabolicAtInf_of_herglotz {f : ℂ → ℂ} {β : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hne : β ≠ 0 ∨ μ ≠ 0)
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      f z = z + (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ) :
    IsParabolicAtInf f := by
  let g : ℂ → ℂ := fun z ↦ z + (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ
  have hdiff_g : DifferentiableOn ℂ g upperHalfPlaneSet :=
    ((differentiableOn_id.add (differentiableOn_const (β : ℂ))).add
      (differentiableOn_integral_nevanlinnaKernel μ))
  have hdiff : DifferentiableOn ℂ f upperHalfPlaneSet := hdiff_g.congr fun z hz ↦ hrep z hz
  have him_ge : ∀ z ∈ upperHalfPlaneSet, z.im ≤ (f z).im := fun z hz ↦ by
    rw [hrep z hz]
    simp only [add_im, ofReal_im, add_zero]
    linarith [im_integral_nevanlinnaKernel_nonneg μ hz]
  have hmaps : MapsTo f upperHalfPlaneSet upperHalfPlaneSet := fun z hz ↦
    lt_of_lt_of_le hz (him_ge z hz)
  have hnofix : ∀ z ∈ upperHalfPlaneSet, f z ≠ z := fun z hz hfix ↦ by
    have him_eq := congrArg Complex.im (hfix.symm.trans (hrep z hz))
    simp only [add_im, ofReal_im, add_zero] at him_eq
    have hint0 : (∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ).im = 0 := by linarith
    rw [im_integral_nevanlinnaKernel μ hz] at hint0
    have hint_pos : Integrable (fun t : ℝ ↦ z.im * (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z)) μ :=
      Complex.imCLM.integrable_comp (TauCeti.integrable_nevanlinnaKernel hz μ) |>.congr
        (Eventually.of_forall fun t ↦ TauCeti.nevanlinnaKernel_im z t)
    have hae : ∀ᵐ t : ℝ ∂μ, z.im * (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t ↦ div_nonneg (mul_nonneg hz.le (by positivity))
        (Complex.normSq_nonneg _)) hint_pos).mp hint0
    have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have hsub : μ univ ≤ μ {t : ℝ | z.im * (1 + t ^ 2) / Complex.normSq ((t : ℂ) - z) ≠ 0} := by
        refine measure_mono fun t _ ↦ ?_
        have hns : 0 < Complex.normSq ((t : ℂ) - z) := Complex.normSq_pos.mpr fun h ↦ by
          have him_eq := congrArg Complex.im h
          simp only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at him_eq
          exact hz.ne' him_eq
        exact (div_pos (mul_pos hz (by positivity)) hns).ne'
      rw [ae_iff] at hae
      exact le_antisymm (hsub.trans hae.le) zero_le
    have hβ0 : β = 0 := by
      have hfz := hrep z hz
      rw [hμ0, integral_zero_measure, add_zero] at hfz
      have hre := congrArg Complex.re (hfix.symm.trans hfz)
      simp only [add_re, Complex.ofReal_re] at hre
      linarith
    rcases hne with hβ | hμ
    · exact hβ hβ0
    · exact hμ hμ0
  have hf_ne : IsNonEllipticUHP f := ⟨hdiff, hmaps, hnofix⟩
  have him_it : ∀ n : ℕ, (1 : ℝ) ≤ (f^[n] I).im := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (him_ge _ (hmaps.iterate n (by simp)))
  have hinf : uhpDenjoyWolffPt f = ∞ := by
    rcases hf_ne.uhpDenjoyWolffPt_spec.1 with hinf | ⟨t, ht⟩
    · exact hinf
    · exfalso
      have hlim := (hf_ne.uhpDenjoyWolffPt_spec.2.2.1 t ht).tendsto_at
        (show I ∈ upperHalfPlaneSet by simp)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 one_pos)
      have hdist := hN N le_rfl
      rw [Complex.dist_eq] at hdist
      have him_lt : 1 ≤ ‖f^[N] I - (t : ℂ)‖ := by
        calc (1 : ℝ) ≤ (f^[N] I).im := him_it N
          _ ≤ |(f^[N] I - (t : ℂ)).im| := by simpa using le_abs_self (f^[N] I).im
          _ ≤ ‖f^[N] I - (t : ℂ)‖ := Complex.abs_im_le_norm _
      linarith
  have hquot : HasUHPInfNontangentialLimit (fun z ↦ f z / z) 1 := by
    intro δ hδ
    have h0 := hasUHPInfNontangentialLimit_integral_nevanlinnaKernel_div_id μ δ hδ
    have hinv : Tendsto (fun z : ℂ ↦ (β : ℂ) / z)
        (comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ)) (𝓝 0) :=
      tendsto_div_of_tendsto_norm_atTop (tendsto_norm_uhpInfCone δ) (β : ℂ)
    have hsum := ((tendsto_const_nhds (x := (1 : ℂ))).add hinv).add h0
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    have hev : ∀ᶠ z in comap Complex.im atTop ⊓ 𝓟 (uhpInfCone δ),
        1 ≤ z.im ∧ z ∈ uhpInfCone δ :=
      eventually_inf_principal.mpr (Filter.eventually_comap.mpr
        (eventually_atTop.mpr ⟨1, fun y hy z hzim hz_cone ↦ ⟨hzim ▸ hy, hz_cone⟩⟩))
    filter_upwards [hev] with z hz
    have hz_uhp : z ∈ upperHalfPlaneSet := (mem_uhpInfCone_iff.mp hz.2).1
    have hz_ne : z ≠ 0 := fun h0 ↦ by have : 0 < z.im := hz_uhp; simp [h0] at this
    rw [hrep z hz_uhp]
    field_simp [hz_ne]
  exact ⟨hf_ne, hinf, hquot⟩

/-- **Herglotz–Nevanlinna Characterization**:
a map `f: ℂ → ℂ` satisfies `IsParabolicAtInf f` iff there exist `β: ℝ` and a finite positive
measure `μ` on `ℝ` with `(β, μ) ≠ (0, 0)` such that
`f z = z + β + ∫ t, nevanlinnaKernel z t ∂μ` on `upperHalfPlaneSet`; in that case
`β = uhpHerglotzShift f` and `μ = uhpHerglotzMeasure f`. -/
theorem isParabolicAtInf_iff_exists_herglotz {f : ℂ → ℂ} :
    IsParabolicAtInf f ↔
      ∃ (β : ℝ) (μ : Measure ℝ), IsFiniteMeasure μ ∧ (β ≠ 0 ∨ μ ≠ 0) ∧
        ∀ z ∈ upperHalfPlaneSet, f z = z + (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ :=
  ⟨fun hf ↦ ⟨uhpHerglotzShift f, uhpHerglotzMeasure f, inferInstance,
      hf.uhpHerglotzShift_or_uhpHerglotzMeasure_ne_zero, fun _ hz ↦ hf.eq_add_uhpHerglotz hz⟩,
   fun ⟨_, _, _, hne, hrep⟩ ↦ isParabolicAtInf_of_herglotz hne hrep⟩

/-- The upper half-plane reflection `f ↦ fun z ↦ -conj (f (-conj z))`. -/
@[expose] noncomputable def uhpReflect (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -starRingEnd ℂ (f (-starRingEnd ℂ z))

/-- Definitional formula for `Complex.uhpReflect`. -/
theorem uhpReflect_def (f : ℂ → ℂ) (z : ℂ) :
    uhpReflect f z = -starRingEnd ℂ (f (-starRingEnd ℂ z)) := rfl

@[simp]
theorem uhpReflect_re (f : ℂ → ℂ) (z : ℂ) :
    (uhpReflect f z).re = -(f (-starRingEnd ℂ z)).re := by
  simp [uhpReflect_def]

@[simp]
theorem uhpReflect_im (f : ℂ → ℂ) (z : ℂ) :
    (uhpReflect f z).im = (f (-starRingEnd ℂ z)).im := by
  simp [uhpReflect_def]

@[simp]
theorem uhpReflect_uhpReflect (f : ℂ → ℂ) (z : ℂ) : uhpReflect (uhpReflect f) z = f z := by
  simp [uhpReflect_def]

/-- `Complex.uhpReflect` preserves holomorphicity on `upperHalfPlaneSet`. -/
theorem differentiableOn_uhpReflect {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet) :
    DifferentiableOn ℂ (uhpReflect f) upperHalfPlaneSet := by
  intro z hz
  set w : ℂ := -starRingEnd ℂ z
  have hw : w ∈ upperHalfPlaneSet := by change 0 < w.im; simpa [w] using hz
  have hf_w : HasDerivAt f (deriv f w) w :=
    (hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt
  have hlim : HasDerivAt (uhpReflect f) (starRingEnd ℂ (deriv f w)) z := by
    rw [hasDerivAt_iff_tendsto]
    have hlim_w := (hasDerivAt_iff_tendsto.mp hf_w).comp
      ((continuous_neg.comp Complex.continuous_conj).continuousAt :
        Tendsto (fun z' : ℂ ↦ -starRingEnd ℂ z') (𝓝 z) (𝓝 w))
    refine hlim_w.congr fun z' ↦ ?_
    dsimp only [Function.comp_apply]
    have hsub : -starRingEnd ℂ z' - w = -starRingEnd ℂ (z' - z) := by
      dsimp [w]; simp [map_sub]; ring
    have hnorm_sub : ‖-starRingEnd ℂ z' - w‖ = ‖z' - z‖ := by
      rw [hsub, norm_neg, RCLike.norm_conj]
    have hdiff : uhpReflect f z' - uhpReflect f z - (z' - z) * starRingEnd ℂ (deriv f w) =
        -starRingEnd ℂ (f (-starRingEnd ℂ z') - f w - (-starRingEnd ℂ z' - w) * deriv f w) := by
      rw [uhpReflect_def, uhpReflect_def]
      have hconj_sub : starRingEnd ℂ (-starRingEnd ℂ z' - w) = -(z' - z) := by
        rw [hsub, map_neg, Complex.conj_conj]
      simp only [map_sub, map_mul, hconj_sub]
      ring
    rw [hnorm_sub, smul_eq_mul, smul_eq_mul, hdiff, norm_neg, RCLike.norm_conj]
  exact hlim.differentiableAt.differentiableWithinAt

private lemma uhpReflect_nevanlinnaKernel (z : ℂ) (t : ℝ) :
    -starRingEnd ℂ (TauCeti.nevanlinnaKernel (-starRingEnd ℂ z) t) =
      TauCeti.nevanlinnaKernel z (-t) := by
  rw [TauCeti.nevanlinnaKernel_def, TauCeti.nevanlinnaKernel_def]
  simp only [map_div₀, map_add, map_sub, map_mul, map_one, map_neg, Complex.conj_ofReal,
    Complex.conj_conj, Complex.ofReal_neg]
  rw [show (t : ℂ) - -z = (t : ℂ) + z by ring,
    show (-(t : ℂ) - z) = -((t : ℂ) + z) by ring, div_neg]
  ring

/-- **Reflection stability**: if `IsParabolicAtInf f`
with parameters `(β, μ)`, then `uhpReflect f` is also parabolic at `∞`, with Herglotz shift
`-β` and Herglotz measure `(μ.map Neg.neg)`. -/
theorem IsParabolicAtInf.uhpReflect {f : ℂ → ℂ} (hf : IsParabolicAtInf f) :
    IsParabolicAtInf (_root_.Complex.uhpReflect f) ∧
      uhpHerglotzShift (_root_.Complex.uhpReflect f) = -uhpHerglotzShift f ∧
      uhpHerglotzMeasure (_root_.Complex.uhpReflect f) = (uhpHerglotzMeasure f).map Neg.neg := by
  have hrep_refl : ∀ z ∈ upperHalfPlaneSet,
      _root_.Complex.uhpReflect f z = z + ((-uhpHerglotzShift f : ℝ) : ℂ) +
        ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂((uhpHerglotzMeasure f).map Neg.neg) := by
    intro z hz
    set w : ℂ := -starRingEnd ℂ z
    have hw : w ∈ upperHalfPlaneSet := by change 0 < w.im; simpa [w] using hz
    have hfw := hf.eq_add_uhpHerglotz hw
    have hmap : ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂((uhpHerglotzMeasure f).map Neg.neg) =
        ∫ t : ℝ, TauCeti.nevanlinnaKernel z (-t) ∂(uhpHerglotzMeasure f) :=
      integral_map measurable_neg.aemeasurable
        (TauCeti.continuous_nevanlinnaKernel hz.ne').aestronglyMeasurable
    have hconj_int :
        -starRingEnd ℂ (∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂(uhpHerglotzMeasure f)) =
          ∫ t : ℝ, TauCeti.nevanlinnaKernel z (-t) ∂(uhpHerglotzMeasure f) := by
      have h1 := Complex.conjCLE.integral_comp_comm (μ := uhpHerglotzMeasure f)
        (TauCeti.nevanlinnaKernel w)
      simp only [Complex.conjCLE_apply] at h1
      rw [← h1, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      exact uhpReflect_nevanlinnaKernel z t
    rw [uhpReflect_def, hfw, hmap, ← hconj_int]
    simp only [map_add, map_neg, Complex.conj_ofReal, Complex.conj_conj, w]
    push_cast; ring
  have hne : -uhpHerglotzShift f ≠ 0 ∨ (uhpHerglotzMeasure f).map Neg.neg ≠ 0 := by
    rcases hf.uhpHerglotzShift_or_uhpHerglotzMeasure_ne_zero with hβ | hμ
    · exact Or.inl (neg_ne_zero.mpr hβ)
    · refine Or.inr fun h0 ↦ hμ ?_
      have hu : ((uhpHerglotzMeasure f).map Neg.neg) univ = 0 := by simp [h0]
      rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ,
        Measure.measure_univ_eq_zero] at hu
      exact hu
  have hrefl_para := isParabolicAtInf_of_herglotz hne hrep_refl
  obtain ⟨hβ_eq, hμ_eq⟩ := hrefl_para.eq_uhpHerglotzShift_and_uhpHerglotzMeasure hrep_refl
  exact ⟨hrefl_para, hβ_eq.symm, hμ_eq.symm⟩

end HerglotzCharacterization

/-! ### Section 3: Positive and Negative Parabolicity Witnesses -/

section Witnesses

/-- Positive parabolic witness: for any `β ≠ 0`, `z ↦ z + β` is parabolic at `∞` with
Herglotz parameters `(β, 0)`. -/
theorem isParabolicAtInf_add_real {β : ℝ} (hβ : β ≠ 0) :
    IsParabolicAtInf (fun z : ℂ ↦ z + (β : ℂ)) ∧
      uhpHerglotzShift (fun z : ℂ ↦ z + (β : ℂ)) = β ∧
      uhpHerglotzMeasure (fun z : ℂ ↦ z + (β : ℂ)) = 0 := by
  have hrep : ∀ z ∈ upperHalfPlaneSet,
      z + (β : ℂ) = z + (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂(0 : Measure ℝ) :=
    fun z _ ↦ by simp
  have hp := isParabolicAtInf_of_herglotz (Or.inl hβ) hrep
  obtain ⟨hβ_eq, hμ_eq⟩ := hp.eq_uhpHerglotzShift_and_uhpHerglotzMeasure hrep
  exact ⟨hp, hβ_eq.symm, hμ_eq.symm⟩

/-- Negative sharpness witness: at `β = 0, μ = 0`, `id` is not parabolic at `∞`. -/
theorem not_isParabolicAtInf_id : ¬ IsParabolicAtInf id := fun h ↦
  not_isNonEllipticUHP_id h.1

/-- Negative hyperbolic witness: `z ↦ 2 * z` is non-elliptic with Denjoy–Wolff point `∞`,
yet `uhpInfMultiplier (fun z ↦ 2 * z) = 2 ≠ 1`, so it is hyperbolic rather than parabolic
at `∞`. -/
theorem not_isParabolicAtInf_mul_two :
    IsNonEllipticUHP (fun z : ℂ ↦ (2 : ℂ) * z) ∧
      uhpDenjoyWolffPt (fun z : ℂ ↦ (2 : ℂ) * z) = ∞ ∧
      uhpInfMultiplier (fun z : ℂ ↦ (2 : ℂ) * z) = 2 ∧
      ¬ IsParabolicAtInf (fun z : ℂ ↦ (2 : ℂ) * z) := by
  let f : ℂ → ℂ := fun z ↦ (2 : ℂ) * z
  have hf_ne : IsNonEllipticUHP f := by
    refine ⟨(differentiable_id.const_mul (2 : ℂ)).differentiableOn, fun z hz ↦ ?_,
      fun z hz hfix ↦ ?_⟩
    · have hzpos : 0 < z.im := hz
      change 0 < (2 * z).im
      simpa using mul_pos zero_lt_two hzpos
    · have hz0 : z = 0 := by linear_combination hfix
      have hzpos : 0 < z.im := hz
      simp [hz0] at hzpos
  have hit : ∀ n : ℕ, ∀ z : ℂ, f^[n] z = (2 : ℂ) ^ n * z := fun n z ↦ by
    induction n with
    | zero => simp [f]
    | succ n ih => rw [Function.iterate_succ_apply', ih]; dsimp [f]; ring
  have hinf : uhpDenjoyWolffPt f = ∞ := by
    rcases hf_ne.uhpDenjoyWolffPt_spec.1 with hinf | ⟨t, ht⟩
    · exact hinf
    · exfalso
      have hlim := (hf_ne.uhpDenjoyWolffPt_spec.2.2.1 t ht).tendsto_at
        (show I ∈ upperHalfPlaneSet by simp)
      have hlim_norm := hlim.norm
      have hdiv : Tendsto (fun n : ℕ ↦ ‖f^[n] I‖) atTop atTop := by
        have heq : (fun n : ℕ ↦ ‖f^[n] I‖) = fun n : ℕ ↦ (2 : ℝ) ^ n := by
          ext n; rw [hit n I, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_I, mul_one]
        rw [heq]
        exact tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      exact not_tendsto_atTop_of_tendsto_nhds hlim_norm hdiv
  have hdiv2 : HasUHPInfNontangentialLimit (fun z ↦ f z / z) 2 := fun δ _ ↦
    tendsto_const_nhds.congr' (eventually_inf_principal.mpr (Eventually.of_forall fun z hz ↦ by
      have hz_uhp : z ∈ upperHalfPlaneSet := (mem_uhpInfCone_iff.mp hz).1
      have hne : z ≠ 0 := fun h0 ↦ by have : 0 < z.im := hz_uhp; simp [h0] at this
      dsimp [f]; exact (mul_div_cancel_right₀ (2 : ℂ) hne).symm))
  have hmult : uhpInfMultiplier f = 2 :=
    Complex.ofReal_injective (hf_ne.uhpInfMultiplier_eq_of_tendsto_div hinf hdiv2)
  refine ⟨hf_ne, hinf, hmult, fun hp ↦ ?_⟩
  linarith [hp.uhpInfMultiplier_eq_one, hmult]

end Witnesses

end Complex
