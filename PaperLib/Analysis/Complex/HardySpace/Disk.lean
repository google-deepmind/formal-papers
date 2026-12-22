/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Vector-Valued Hardy Spaces on the Interior and Exterior Unit Disc

Banach-space-valued Hardy spaces $\mathcal{H}_2(\mathbb{D}; E)$ on $\mathbb{D}$ and exterior spaces
$h_2(\overline{\mathbb{D}}^c; E)$, $h_{2,0}(\overline{\mathbb{D}}^c; E)$ with normalized arc-length
probability measure on $\mathbb{T} = \{z \in \mathbb{C} : |z| = 1\}$. Instantiates directly to `ℂ`
and to Frobenius-normed `Matrix m n ℂ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal

namespace Complex

/-! ### Domains and Normalized Unit-Circle Measure -/

section DomainsAndMeasure

/-- The open unit disc $\mathbb{D} = \{z \in \mathbb{C} : \|z\| < 1\}$. -/
def openUnitDisk : Set ℂ := ball 0 1

/-- The closed unit disc $\overline{\mathbb{D}} = \{z \in \mathbb{C} : \|z\| \le 1\}$. -/
def closedUnitDisk : Set ℂ := closedBall 0 1

/-- The exterior unit disc $\overline{\mathbb{D}}^c = \{z \in \mathbb{C} : 1 < \|z\|\}$. -/
def extUnitDisk : Set ℂ := {z : ℂ | 1 < ‖z‖}

/-- The unit circle $\mathbb{T} = \{z \in \mathbb{C} : \|z\| = 1\}$. -/
def unitCircleSet : Set ℂ := sphere 0 1

/-- Angular parametrization $\theta \mapsto e^{i\theta}$ of the unit circle. -/
def unitCircleParam (θ : ℝ) : ℂ := exp (I * (θ : ℂ))

/-- Normalized arc-length probability measure on $\mathbb{T}$. -/
def unitCircleMeasure : Measure ℂ :=
  ENNReal.ofReal (2 * π)⁻¹ • Measure.map unitCircleParam (volume.restrict (Ioc 0 (2 * π)))

theorem openUnitDisk_def : openUnitDisk = ball 0 1 := rfl

theorem closedUnitDisk_def : closedUnitDisk = closedBall 0 1 := rfl

theorem extUnitDisk_def : extUnitDisk = {z : ℂ | 1 < ‖z‖} := rfl

theorem unitCircleSet_def : unitCircleSet = sphere 0 1 := rfl

theorem unitCircleParam_def (θ : ℝ) : unitCircleParam θ = exp (I * (θ : ℂ)) := rfl

theorem unitCircleMeasure_def : unitCircleMeasure =
    ENNReal.ofReal (2 * π)⁻¹ • Measure.map unitCircleParam (volume.restrict (Ioc 0 (2 * π))) := rfl

@[simp, grind =] theorem mem_openUnitDisk_iff {z : ℂ} : z ∈ openUnitDisk ↔ ‖z‖ < 1 := by
  simp [openUnitDisk_def]

@[simp, grind =] theorem mem_closedUnitDisk_iff {z : ℂ} : z ∈ closedUnitDisk ↔ ‖z‖ ≤ 1 := by
  simp [closedUnitDisk_def]

@[simp, grind =] theorem mem_extUnitDisk_iff {z : ℂ} : z ∈ extUnitDisk ↔ 1 < ‖z‖ := Iff.rfl

@[simp, grind =] theorem mem_unitCircleSet_iff {z : ℂ} : z ∈ unitCircleSet ↔ ‖z‖ = 1 := by
  simp [unitCircleSet_def]

theorem isOpen_openUnitDisk : IsOpen openUnitDisk := isOpen_ball

theorem isClosed_closedUnitDisk : IsClosed closedUnitDisk := isClosed_closedBall

theorem isCompact_closedUnitDisk : IsCompact closedUnitDisk := isCompact_closedBall 0 1

theorem isOpen_extUnitDisk : IsOpen extUnitDisk := isOpen_lt continuous_const continuous_norm

theorem isCompact_unitCircleSet : IsCompact unitCircleSet := isCompact_sphere 0 1

theorem measurableSet_unitCircleSet : MeasurableSet unitCircleSet := isClosed_sphere.measurableSet

@[simp, grind =] theorem norm_unitCircleParam (θ : ℝ) : ‖unitCircleParam θ‖ = 1 := by
  rw [unitCircleParam_def, mul_comm]; exact norm_exp_ofReal_mul_I θ

@[simp] theorem unitCircleParam_ne_zero (θ : ℝ) : unitCircleParam θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_unitCircleParam]; exact one_ne_zero)

theorem unitCircleParam_mem_unitCircleSet (θ : ℝ) : unitCircleParam θ ∈ unitCircleSet :=
  mem_unitCircleSet_iff.mpr (norm_unitCircleParam θ)

@[simp] theorem star_unitCircleParam (θ : ℝ) : star (unitCircleParam θ) = unitCircleParam (-θ) := by
  rw [unitCircleParam_def, unitCircleParam_def, star_def, ← exp_conj]; simp [mul_comm]

theorem inv_unitCircleParam (θ : ℝ) : (unitCircleParam θ)⁻¹ = star (unitCircleParam θ) := by
  rw [star_unitCircleParam, unitCircleParam_def, unitCircleParam_def, ← exp_neg]
  congr 1; push_cast; ring

theorem star_eq_inv_of_mem_unitCircleSet {z : ℂ} (hz : z ∈ unitCircleSet) : star z = z⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [star_def, conj_mul', mem_unitCircleSet_iff.mp hz]; simp

theorem unitCircleParam_eq_circleMap (θ : ℝ) : unitCircleParam θ = circleMap 0 1 θ := by
  simp [unitCircleParam_def, circleMap, mul_comm]

theorem continuous_unitCircleParam : Continuous unitCircleParam := by
  unfold unitCircleParam; fun_prop

theorem measurable_unitCircleParam : Measurable unitCircleParam :=
  continuous_unitCircleParam.measurable

private lemma inv_two_pi_ne_zero : ENNReal.ofReal (2 * π)⁻¹ ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'

private lemma vol_Ioc_ne_top : volume (Ioc (0 : ℝ) (2 * π)) ≠ ⊤ := by
  rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top

private lemma conj_emb : MeasurableEmbedding (star : ℂ → ℂ) :=
  conjCLE.toHomeomorph.measurableEmbedding

private def unitCircleArg (z : ℂ) : ℝ := if arg z ≤ 0 then arg z + 2 * π else arg z

private lemma measurable_unitCircleArg : Measurable unitCircleArg :=
  Measurable.ite (measurableSet_le measurable_arg measurable_const)
    (measurable_arg.add measurable_const) measurable_arg

private lemma unitCircleArg_param {θ : ℝ} (hθ : θ ∈ Ioc 0 (2 * π)) :
    unitCircleArg (unitCircleParam θ) = θ := by
  rcases le_or_gt θ π with hle | hgt
  · have harg : arg (unitCircleParam θ) = θ := by
      rw [unitCircleParam_def, mul_comm, arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩]
    simp [unitCircleArg, harg, not_le.mpr hθ.1]
  · have harg : arg (unitCircleParam θ) = θ - 2 * π := by
      rw [unitCircleParam_def, mul_comm,
        show (θ : ℂ) * I = ((θ - 2 * π : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
        exp_add, exp_two_pi_mul_I, mul_one, arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith [hθ.2]⟩]
    simp [unitCircleArg, harg, show θ - 2 * π ≤ 0 by linarith [hθ.2]]

/-- `unitCircleMeasure` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_unitCircleMeasure : IsProbabilityMeasure unitCircleMeasure := ⟨by
  rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_unitCircleParam .univ, preimage_univ,
    Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (inv_pos.mpr Real.two_pi_pos).le,
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]⟩

/-- `unitCircleMeasure` is supported on `unitCircleSet`. -/
theorem ae_mem_unitCircleSet : ∀ᵐ z ∂unitCircleMeasure, z ∈ unitCircleSet := by
  rw [ae_iff, unitCircleMeasure_def, smul_apply, smul_eq_mul]
  change ENNReal.ofReal (2 * π)⁻¹ *
      Measure.map unitCircleParam (volume.restrict (Ioc 0 (2 * π))) unitCircleSetᶜ = 0
  rw [Measure.map_apply measurable_unitCircleParam measurableSet_unitCircleSet.compl,
    show unitCircleParam ⁻¹' unitCircleSetᶜ = ∅ by ext θ; simp]; simp

theorem ae_norm_eq_one_unitCircleMeasure : ∀ᵐ z ∂unitCircleMeasure, ‖z‖ = 1 :=
  ae_mem_unitCircleSet.mono fun _ hz ↦ mem_unitCircleSet_iff.mp hz

theorem ae_ne_zero_unitCircleMeasure : ∀ᵐ z ∂unitCircleMeasure, z ≠ 0 :=
  ae_norm_eq_one_unitCircleMeasure.mono fun _ hz ↦ norm_ne_zero_iff.mp (hz ▸ one_ne_zero)

theorem ae_star_eq_inv_unitCircleMeasure : ∀ᵐ z ∂unitCircleMeasure, star z = z⁻¹ :=
  ae_mem_unitCircleSet.mono fun _ hz ↦ star_eq_inv_of_mem_unitCircleSet hz

/-- Equivalence of `AEStronglyMeasurable` on `unitCircleMeasure` and on `(0, 2π]`. -/
theorem aestronglyMeasurable_unitCircleMeasure_iff {F : Type*} [TopologicalSpace F] {f : ℂ → F} :
    AEStronglyMeasurable f unitCircleMeasure ↔
      AEStronglyMeasurable (fun θ : ℝ ↦ f (unitCircleParam θ))
        (volume.restrict (Ioc 0 (2 * π))) := by
  refine ⟨fun hf ↦ ?_, fun ⟨h, hh_sm, hh_ae⟩ ↦ ?_⟩
  · rw [unitCircleMeasure_def] at hf
    exact (hf.mono_ac (Measure.absolutelyContinuous_smul inv_two_pi_ne_zero)).comp_measurable
      measurable_unitCircleParam
  · refine ⟨h ∘ unitCircleArg, hh_sm.comp_measurable measurable_unitCircleArg, ?_⟩
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hh_ae)
    set S : Set ℂ := unitCircleArg ⁻¹' (N ∩ Ioc 0 (2 * π)) ∪ unitCircleSetᶜ
    have hS_m : MeasurableSet S :=
      (measurable_unitCircleArg (hN_meas.inter measurableSet_Ioc)).union
        measurableSet_unitCircleSet.compl
    have hsub : {z : ℂ | ¬ f z = (h ∘ unitCircleArg) z} ⊆ S := fun z hz ↦ by
      by_cases hm : z ∈ unitCircleSet
      · obtain ⟨θ, hθ, rfl⟩ : z ∈ circleMap 0 1 '' Ioc 0 (2 * π) := by
          rw [image_circleMap_Ioc, abs_one]; exact hm
        rw [← unitCircleParam_eq_circleMap θ] at hz ⊢
        refine Or.inl ⟨by rw [unitCircleArg_param hθ]; exact hN_sub (by
          simpa [Function.comp_apply, unitCircleArg_param hθ] using hz),
          by rw [unitCircleArg_param hθ]; exact hθ⟩
      · exact Or.inr hm
    have hS0 : unitCircleMeasure S = 0 := by
      rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
        Measure.map_apply measurable_unitCircleParam hS_m,
        Measure.restrict_apply (measurable_unitCircleParam hS_m),
        show unitCircleParam ⁻¹' S ∩ Ioc 0 (2 * π) = N ∩ Ioc 0 (2 * π) by
          ext θ; simp only [S, mem_inter_iff, mem_preimage, mem_union, mem_compl_iff,
            unitCircleParam_mem_unitCircleSet, not_true_eq_false, or_false]
          exact ⟨fun ⟨h1, h2⟩ ↦ by rwa [unitCircleArg_param h2] at h1,
            fun ⟨h1, h2⟩ ↦ ⟨by rw [unitCircleArg_param h2]; exact ⟨h1, h2⟩, h2⟩⟩,
        ← Measure.restrict_apply hN_meas, hN_zero, mul_zero]
    exact (ae_iff.mpr (measure_mono_null (fun _ h ↦ hsub h) hS0))

/-- Characterization of Bochner integrability with respect to `unitCircleMeasure`. -/
theorem integrable_unitCircleMeasure_iff {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} :
    Integrable f unitCircleMeasure ↔
      IntegrableOn (fun θ : ℝ ↦ f (unitCircleParam θ)) (Ioc 0 (2 * π)) volume := by
  rw [unitCircleMeasure_def, integrable_smul_measure inv_two_pi_ne_zero ENNReal.ofReal_ne_top,
    IntegrableOn]
  refine ⟨fun hf ↦ ⟨hf.aestronglyMeasurable.comp_measurable measurable_unitCircleParam, by
    simpa only [hasFiniteIntegral_def, lintegral_map' hf.aestronglyMeasurable.eNorm
      measurable_unitCircleParam.aemeasurable] using hf.hasFiniteIntegral⟩, fun hf ↦ ?_⟩
  have h1 := aestronglyMeasurable_unitCircleMeasure_iff.mpr hf.aestronglyMeasurable
  rw [unitCircleMeasure_def] at h1
  have hsm := h1.mono_ac (Measure.absolutelyContinuous_smul inv_two_pi_ne_zero)
  exact ⟨hsm, by rw [hasFiniteIntegral_def, lintegral_map' hsm.eNorm
    measurable_unitCircleParam.aemeasurable]; exact hf.hasFiniteIntegral⟩

/-- Unconditional Bochner integral formula:
`∫ z, f z ∂unitCircleMeasure = (2π)⁻¹ • ∫ θ in 0..2π, f (unitCircleParam θ)`. -/
theorem integral_unitCircleMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) :
    ∫ z, f z ∂unitCircleMeasure = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), f (unitCircleParam θ) := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  by_cases hsm : AEStronglyMeasurable f unitCircleMeasure
  · rw [unitCircleMeasure_def] at hsm ⊢
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le,
      integral_map measurable_unitCircleParam.aemeasurable
        (hsm.mono_ac (Measure.absolutelyContinuous_smul inv_two_pi_ne_zero))]
  · have hsm' : ¬ AEStronglyMeasurable (fun θ : ℝ ↦ f (unitCircleParam θ))
        (volume.restrict (Ioc 0 (2 * π))) :=
      fun h ↦ hsm (aestronglyMeasurable_unitCircleMeasure_iff.mpr h)
    rw [integral_undef (fun hi ↦ hsm hi.aestronglyMeasurable),
      integral_undef (fun hi ↦ hsm' hi.aestronglyMeasurable), smul_zero]

/-- Restricting an integral against `unitCircleMeasure` to `unitCircleSet` leaves it unchanged. -/
theorem setIntegral_unitCircleSet_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : ∫ z in unitCircleSet, f z ∂unitCircleMeasure = ∫ z, f z ∂unitCircleMeasure := by
  rw [Measure.restrict_eq_self_of_ae_mem ae_mem_unitCircleSet]

/-- Complex conjugation `star : ℂ → ℂ` preserves `unitCircleMeasure`. -/
theorem measurePreserving_star_unitCircleMeasure :
    MeasurePreserving star unitCircleMeasure unitCircleMeasure := by
  have hmeas : Measurable (star : ℂ → ℂ) := continuous_star.measurable
  have hrefl_m : Measurable (fun θ : ℝ ↦ 2 * π - θ) := measurable_const.sub measurable_id
  refine ⟨hmeas, ?_⟩
  set ν := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hrefl : Measure.map (fun θ : ℝ ↦ 2 * π - θ) ν = ν := by
    rw [show ν = volume.restrict (Ioo (0 : ℝ) (2 * π)) from
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    ext s hs
    rw [Measure.map_apply hrefl_m hs, Measure.restrict_apply (hrefl_m hs),
      Measure.restrict_apply hs, ← (volume.measurePreserving_sub_left (2 * π)).measure_preimage
        (hs.inter measurableSet_Ioo).nullMeasurableSet]
    congr 1; ext θ; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  have hcomp : star ∘ unitCircleParam = unitCircleParam ∘ fun θ : ℝ ↦ 2 * π - θ := by
    ext θ; change star (unitCircleParam θ) = unitCircleParam (2 * π - θ)
    rw [star_unitCircleParam, unitCircleParam_def, unitCircleParam_def,
      show I * ((2 * π - θ : ℝ) : ℂ) = I * ((-θ : ℝ) : ℂ) + 2 * π * I by push_cast; ring,
      exp_add, exp_two_pi_mul_I, mul_one]
  rw [unitCircleMeasure_def, Measure.map_smul _ hmeas.aemeasurable,
    Measure.map_map hmeas measurable_unitCircleParam, hcomp,
    ← Measure.map_map measurable_unitCircleParam hrefl_m, hrefl]

/-- Substitution `z ↦ star z` leaves integrals against `unitCircleMeasure` invariant. -/
theorem integral_comp_star_unitCircleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : ∫ z, f (star z) ∂unitCircleMeasure = ∫ z, f z ∂unitCircleMeasure :=
  measurePreserving_star_unitCircleMeasure.integral_comp conj_emb f

private lemma two_pi_I_inv_mul_I : ((2 * π * I : ℂ)⁻¹ * I) = (((2 * π)⁻¹ : ℝ) : ℂ) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi, I_ne_zero]

/-- Bridge from `circleIntegral` around `C(0, 1)` to `unitCircleMeasure`. -/
theorem two_pi_I_inv_smul_circleIntegral_inv_smul_eq_integral_unitCircleMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : ℂ → E) :
    ((2 * π * I : ℂ)⁻¹ • ∮ z in C(0, 1), z⁻¹ • g z) = ∫ z, g z ∂unitCircleMeasure := by
  rw [circleIntegral, integral_unitCircleMeasure_eq,
    show (fun θ : ℝ ↦ deriv (circleMap 0 1) θ • ((circleMap 0 1 θ)⁻¹ • g (circleMap 0 1 θ))) =
      fun θ : ℝ ↦ I • g (unitCircleParam θ) by
      ext θ; rw [deriv_circleMap, ← unitCircleParam_eq_circleMap, smul_smul,
        show unitCircleParam θ * I * (unitCircleParam θ)⁻¹ = I by
          field_simp [unitCircleParam_ne_zero θ]],
    intervalIntegral.integral_smul, smul_smul, two_pi_I_inv_mul_I, ← coe_smul]

end DomainsAndMeasure

/-! ### Interior-Disc Hardy Space $\mathcal{H}_2(\mathbb{D}; E)$ -/

section UnitDiskNormSq

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared $\mathcal{H}_2(\mathbb{D}; E)$ boundary norm
$\|F\|_{\mathcal{H}_2}^2 = \int_{\mathbb{T}} \|F(z)\|^2\,d\mu(z)$. -/
def unitDiskHardyNormSq (F : ℂ → E) : ℝ := ∫ z, ‖F z‖ ^ 2 ∂unitCircleMeasure

theorem unitDiskHardyNormSq_def (F : ℂ → E) :
    unitDiskHardyNormSq F = ∫ z, ‖F z‖ ^ 2 ∂unitCircleMeasure := rfl

theorem unitDiskHardyNormSq_nonneg (F : ℂ → E) : 0 ≤ unitDiskHardyNormSq F :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =] theorem unitDiskHardyNormSq_zero :
    unitDiskHardyNormSq (fun _ : ℂ ↦ (0 : E)) = 0 := by simp [unitDiskHardyNormSq_def]

@[simp] theorem unitDiskHardyNormSq_const (c : E) :
    unitDiskHardyNormSq (fun _ : ℂ ↦ c) = ‖c‖ ^ 2 := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  simp [unitDiskHardyNormSq_def]

theorem unitDiskHardyNormSq_eq_intervalIntegral (F : ℂ → E) :
    unitDiskHardyNormSq F = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖F (unitCircleParam θ)‖ ^ 2 := by
  simpa [unitDiskHardyNormSq_def, smul_eq_mul] using
    integral_unitCircleMeasure_eq (fun z ↦ ‖F z‖ ^ 2)

private lemma norm_le_one_add_sq (x : E) : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
  nlinarith [sq_nonneg (‖x‖ - 1 / 2)]

private lemma norm_add_sq_le (x y : E) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have := norm_add_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]

private lemma integral_norm_le_sqrt_two_pi {g : ℝ → E} {B : ℝ}
    (hg1 : IntegrableOn (fun θ ↦ ‖g θ‖) (Ioc 0 (2 * π)) volume)
    (hg2 : IntegrableOn (fun θ ↦ ‖g θ‖ ^ 2) (Ioc 0 (2 * π)) volume)
    (hB : ∫ θ in Ioc 0 (2 * π), ‖g θ‖ ^ 2 ≤ B) :
    ∫ θ in Ioc 0 (2 * π), ‖g θ‖ ≤ Real.sqrt (2 * π * B) := by
  set I₁ : ℝ := ∫ θ in Ioc 0 (2 * π), ‖g θ‖; set I₂ : ℝ := ∫ θ in Ioc 0 (2 * π), ‖g θ‖ ^ 2
  set c : ℝ := I₁ / (2 * π)
  have h0 : 0 ≤ ∫ θ in Ioc 0 (2 * π), (‖g θ‖ - c) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : IntegrableOn (fun θ : ℝ ↦ ‖g θ‖ ^ 2 - 2 * c * ‖g θ‖) (Ioc 0 (2 * π)) volume :=
    hg2.sub (hg1.const_mul (2 * c))
  rw [show (fun θ : ℝ ↦ (‖g θ‖ - c) ^ 2) = fun θ ↦ (‖g θ‖ ^ 2 - 2 * c * ‖g θ‖) + c ^ 2 by
      ext θ; ring,
    integral_add hsub (integrableOn_const vol_Ioc_ne_top),
    integral_sub hg2 (hg1.const_mul (2 * c)), integral_const_mul, setIntegral_const, smul_eq_mul,
    Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le] at h0
  change 0 ≤ I₂ - 2 * c * I₁ + 2 * π * c ^ 2 at h0
  rw [show I₂ - 2 * c * I₁ + 2 * π * c ^ 2 = I₂ - I₁ ^ 2 / (2 * π) by
    dsimp only [c]; field_simp [Real.two_pi_pos.ne']; ring,
    sub_nonneg, div_le_iff₀ Real.two_pi_pos] at h0
  rw [← Real.sqrt_sq (show 0 ≤ I₁ from integral_nonneg fun _ ↦ norm_nonneg _)]
  exact Real.sqrt_le_sqrt ((by linarith : I₁ ^ 2 ≤ 2 * π * I₂).trans
    (mul_le_mul_of_nonneg_left hB Real.two_pi_pos.le))

end UnitDiskNormSq

section InteriorHardy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem unitDiskHardyNormSq_smul (a : ℂ) (F : ℂ → E) :
    unitDiskHardyNormSq (fun z ↦ a • F z) = ‖a‖ ^ 2 * unitDiskHardyNormSq F := by
  simp only [unitDiskHardyNormSq_def, norm_smul, mul_pow, integral_const_mul]

/-- Membership in $\mathcal{H}_2(\mathbb{D}; E)$: holomorphic on `openUnitDisk`, uniformly bounded
concentric $L^2$ means, measurable square-integrable boundary trace on `unitCircleSet`, and $L^2$
radial boundary convergence as `r → 1⁻`. -/
structure IsInUnitDiskHardy (F : ℂ → E) : Prop where
  differentiableOn : DifferentiableOn ℂ F openUnitDisk
  exists_norm_sq_bound : ∃ M : ℝ, ∀ r : ℝ, 0 < r → r < 1 →
    (∫ θ in (0 : ℝ)..(2 * π), ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2) ≤ M
  aestronglyMeasurable :
    AEStronglyMeasurable (fun θ : ℝ ↦ F (unitCircleParam θ)) (volume.restrict (Ioc 0 (2 * π)))
  integrableOn_norm_sq :
    IntegrableOn (fun θ : ℝ ↦ ‖F (unitCircleParam θ)‖ ^ 2) (Ioc 0 (2 * π)) volume
  tendsto_radial_L2 : Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π),
      ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2) (𝓝[<] 1) (𝓝 0)

theorem isInUnitDiskHardy_def (F : ℂ → E) : IsInUnitDiskHardy F ↔
    DifferentiableOn ℂ F openUnitDisk ∧
    (∃ M : ℝ, ∀ r : ℝ, 0 < r → r < 1 →
      (∫ θ in (0 : ℝ)..(2 * π), ‖F ((r : ℂ) * unitCircleParam θ)‖ ^ 2) ≤ M) ∧
    AEStronglyMeasurable (fun θ : ℝ ↦ F (unitCircleParam θ)) (volume.restrict (Ioc 0 (2 * π))) ∧
    IntegrableOn (fun θ : ℝ ↦ ‖F (unitCircleParam θ)‖ ^ 2) (Ioc 0 (2 * π)) volume ∧
    Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π),
        ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2) (𝓝[<] 1) (𝓝 0) :=
  ⟨fun h ↦ ⟨h.differentiableOn, h.exists_norm_sq_bound, h.aestronglyMeasurable,
    h.integrableOn_norm_sq, h.tendsto_radial_L2⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

private lemma radial_cont {F : ℂ → E} (hd : DifferentiableOn ℂ F openUnitDisk)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ ↦ F ((r : ℂ) * unitCircleParam θ)) :=
  hd.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam) fun θ ↦ by
    rw [mem_openUnitDisk_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
      norm_unitCircleParam, mul_one]; exact hr1

private lemma integrableOn_radial_sub_sq {F : ℂ → E} (hF : IsInUnitDiskHardy F)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntegrableOn (fun θ : ℝ ↦ ‖F ((r : ℂ) * unitCircleParam θ) - F (unitCircleParam θ)‖ ^ 2)
      (Ioc 0 (2 * π)) volume := by
  have hFr := radial_cont hF.differentiableOn hr0 hr1
  refine (((hFr.norm.pow 2).integrableOn_Ioc.add hF.integrableOn_norm_sq).const_mul 2).mono'
    ((hFr.aestronglyMeasurable.sub hF.aestronglyMeasurable).norm.pow 2) (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sub_eq_add_neg]
  simpa [norm_neg] using norm_add_sq_le (F ((r : ℂ) * unitCircleParam θ)) (-(F (unitCircleParam θ)))

theorem IsInUnitDiskHardy.integrableOn_circle {F : ℂ → E} (hF : IsInUnitDiskHardy F) :
    IntegrableOn (fun θ : ℝ ↦ F (unitCircleParam θ)) (Ioc 0 (2 * π)) volume :=
  ((integrableOn_const vol_Ioc_ne_top).add hF.integrableOn_norm_sq).mono'
    hF.aestronglyMeasurable (ae_of_all _ fun θ ↦ norm_le_one_add_sq _)

theorem IsInUnitDiskHardy.integrable_unitCircleMeasure {F : ℂ → E} (hF : IsInUnitDiskHardy F) :
    Integrable F unitCircleMeasure := integrable_unitCircleMeasure_iff.mpr hF.integrableOn_circle

theorem IsInUnitDiskHardy.integrable_norm_sq_unitCircleMeasure {F : ℂ → E}
    (hF : IsInUnitDiskHardy F) : Integrable (fun z ↦ ‖F z‖ ^ 2) unitCircleMeasure :=
  integrable_unitCircleMeasure_iff.mpr hF.integrableOn_norm_sq

theorem IsInUnitDiskHardy.integrable_smul_unitCircleMeasure {F : ℂ → E}
    (hF : IsInUnitDiskHardy F) {k : ℂ → ℂ} (hk : ContinuousOn k unitCircleSet) :
    Integrable (fun z ↦ k z • F z) unitCircleMeasure := by
  obtain ⟨C, hC⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hk
  have hcont := hk.comp_continuous continuous_unitCircleParam unitCircleParam_mem_unitCircleSet
  refine integrable_unitCircleMeasure_iff.mpr
    ((hF.integrableOn_circle.norm.const_mul (max C 0)).mono'
      (hcont.aestronglyMeasurable.smul hF.aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right
    ((hC _ (unitCircleParam_mem_unitCircleSet θ)).trans (le_max_left _ _)) (norm_nonneg _)

theorem isInUnitDiskHardy_zero : IsInUnitDiskHardy (fun _ : ℂ ↦ (0 : E)) :=
  ⟨differentiableOn_const 0, ⟨0, fun _ _ _ ↦ by simp⟩, aestronglyMeasurable_const, by simp, by simp⟩

theorem isInUnitDiskHardy_const (c : E) : IsInUnitDiskHardy (fun _ : ℂ ↦ c) :=
  ⟨differentiableOn_const c,
    ⟨2 * π * ‖c‖ ^ 2, fun _ _ _ ↦ by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]⟩,
    aestronglyMeasurable_const, integrableOn_const vol_Ioc_ne_top, by simp⟩

private lemma tendsto_radial_sq_le {f : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hb : Tendsto b (𝓝[<] 1) (𝓝 0)) (hf0 : ∀ r θ, 0 ≤ f r θ)
    (hfg : ∀ r, 0 < r → r < 1 → ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 (2 * π)) volume ∧
      AEStronglyMeasurable (f r) (volume.restrict (Ioc 0 (2 * π))) ∧
      (∀ θ, f r θ ≤ g θ) ∧ (∫ θ in Ioc 0 (2 * π), g θ) = b r) :
    Tendsto (fun r ↦ ∫ θ in (0 : ℝ)..(2 * π), f r θ) (𝓝[<] 1) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun r ↦
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hf0 r θ) ?_ hb
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  obtain ⟨g, hgi, hfm, hle, heq⟩ := hfg r hr.1 hr.2
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← heq]
  exact setIntegral_mono_on (hgi.mono' hfm (ae_of_all _ fun θ ↦ by
    rw [Real.norm_of_nonneg (hf0 r θ)]; exact hle θ)) hgi measurableSet_Ioc fun θ _ ↦ hle θ

/-- Sum closure of `IsInUnitDiskHardy`. -/
theorem IsInUnitDiskHardy.add {F G : ℂ → E} (hF : IsInUnitDiskHardy F)
    (hG : IsInUnitDiskHardy G) : IsInUnitDiskHardy (fun z ↦ F z + G z) := by
  obtain ⟨MF, hMF⟩ := hF.exists_norm_sq_bound; obtain ⟨MG, hMG⟩ := hG.exists_norm_sq_bound
  refine ⟨hF.differentiableOn.add hG.differentiableOn, ⟨2 * (MF + MG), fun r hr0 hr1 ↦ ?_⟩,
    hF.aestronglyMeasurable.add hG.aestronglyMeasurable,
    ((hF.integrableOn_norm_sq.add hG.integrableOn_norm_sq).const_mul 2).mono'
      ((hF.aestronglyMeasurable.add hG.aestronglyMeasurable).norm.pow 2)
      (ae_of_all _ fun θ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_add_sq_le _ _), ?_⟩
  · have hFr := radial_cont hF.differentiableOn hr0.le hr1
    have hGr := radial_cont hG.differentiableOn hr0.le hr1
    have hFi := (hFr.norm.pow 2).intervalIntegrable (μ := volume) 0 (2 * π)
    have hGi := (hGr.norm.pow 2).intervalIntegrable (μ := volume) 0 (2 * π)
    have hle := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (((hFr.add hGr).norm.pow 2).intervalIntegrable _ _) ((hFi.add hGi).const_mul 2)
      fun θ _ ↦ norm_add_sq_le (F ((r : ℂ) * unitCircleParam θ)) (G ((r : ℂ) * unitCircleParam θ))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hFi hGi] at hle
    dsimp only [Pi.pow_apply, Pi.add_apply] at hle
    linarith [hMF r hr0 hr1, hMG r hr0 hr1]
  · refine tendsto_radial_sq_le
      (by simpa using (hF.tendsto_radial_L2.add hG.tendsto_radial_L2).const_mul 2)
      (fun _ _ ↦ sq_nonneg _) fun r hr0 hr1 ↦ ?_
    have hFi := integrableOn_radial_sub_sq hF hr0.le hr1
    have hGi := integrableOn_radial_sub_sq hG hr0.le hr1
    refine ⟨_, (hFi.add hGi).const_mul 2, (((radial_cont hF.differentiableOn hr0.le hr1).add
      (radial_cont hG.differentiableOn hr0.le hr1)).aestronglyMeasurable.sub
      (hF.aestronglyMeasurable.add hG.aestronglyMeasurable)).norm.pow 2,
      fun θ ↦ by rw [add_sub_add_comm]; exact norm_add_sq_le _ _, by
        simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        rw [integral_const_mul]; dsimp only [Pi.add_apply]; rw [integral_add hFi hGi]⟩

/-- Post-composition with a continuous `ℂ`-linear map preserves `IsInUnitDiskHardy`. -/
theorem IsInUnitDiskHardy.comp_continuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] (L : E →L[ℂ] E') {F : ℂ → E} (hF : IsInUnitDiskHardy F) :
    IsInUnitDiskHardy (L ∘ F) := by
  obtain ⟨M, hM⟩ := hF.exists_norm_sq_bound
  have hop : ∀ x : E, ‖L x‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
  refine ⟨L.differentiable.comp_differentiableOn hF.differentiableOn,
    ⟨‖L‖ ^ 2 * M, fun r hr0 hr1 ↦ ?_⟩,
    L.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable,
    (hF.integrableOn_norm_sq.const_mul (‖L‖ ^ 2)).mono'
      ((L.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable).norm.pow 2)
      (ae_of_all _ fun θ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hop _), ?_⟩
  · have hFr := radial_cont hF.differentiableOn hr0.le hr1
    refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (((L.continuous.comp hFr).norm.pow 2).intervalIntegrable _ _)
      (((hFr.norm.pow 2).const_mul (‖L‖ ^ 2)).intervalIntegrable _ _) fun θ _ ↦ hop _).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM r hr0 hr1) (sq_nonneg _)
  · refine tendsto_radial_sq_le (by simpa using hF.tendsto_radial_L2.const_mul (‖L‖ ^ 2))
      (fun _ _ ↦ sq_nonneg _) fun r hr0 hr1 ↦ ?_
    refine ⟨_, (integrableOn_radial_sub_sq hF hr0.le hr1).const_mul (‖L‖ ^ 2),
      (((L.continuous.comp (radial_cont hF.differentiableOn hr0.le hr1)).aestronglyMeasurable.sub
        (L.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable)).norm.pow 2),
      fun θ ↦ by rw [Function.comp_apply, Function.comp_apply, ← map_sub]; exact hop _, by
        simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]; rw [integral_const_mul]⟩

/-- Complex scalar multiplication closure of `IsInUnitDiskHardy`. -/
theorem IsInUnitDiskHardy.smul {F : ℂ → E} (hF : IsInUnitDiskHardy F) (a : ℂ) :
    IsInUnitDiskHardy (fun z ↦ a • F z) :=
  hF.comp_continuousLinearMap (a • ContinuousLinearMap.id ℂ E)

theorem IsInUnitDiskHardy.neg {F : ℂ → E} (hF : IsInUnitDiskHardy F) :
    IsInUnitDiskHardy (fun z ↦ -F z) := by simpa using hF.smul (-1 : ℂ)

theorem IsInUnitDiskHardy.sub {F G : ℂ → E} (hF : IsInUnitDiskHardy F)
    (hG : IsInUnitDiskHardy G) : IsInUnitDiskHardy (fun z ↦ F z - G z) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- **Sufficient criterion for $\mathcal{H}_2(\mathbb{D}; E)$**: continuous on `closedUnitDisk` and
holomorphic on `openUnitDisk`. -/
theorem isInUnitDiskHardy_of_continuousOn_closedBall {F : ℂ → E}
    (hc : ContinuousOn F closedUnitDisk) (hd : DifferentiableOn ℂ F openUnitDisk) :
    IsInUnitDiskHardy F := by
  obtain ⟨C, hC⟩ := isCompact_closedUnitDisk.exists_bound_of_continuousOn hc
  set B : ℝ := max C 0
  have hF_bd : Continuous (fun θ : ℝ ↦ F (unitCircleParam θ)) :=
    hc.comp_continuous continuous_unitCircleParam fun θ ↦
      mem_closedUnitDisk_iff.mpr (norm_unitCircleParam θ).le
  have hmem : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∀ θ, (r : ℂ) * unitCircleParam θ ∈ closedUnitDisk :=
    fun hr0 hr1 θ ↦ by
      rw [mem_closedUnitDisk_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
        norm_unitCircleParam, mul_one]; exact hr1
  refine ⟨hd, ⟨2 * π * B ^ 2, fun r hr0 hr1 ↦ ?_⟩,
    hF_bd.aestronglyMeasurable, (hF_bd.norm.pow 2).integrableOn_Ioc, ?_⟩
  · refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (((radial_cont hd hr0.le hr1).norm.pow 2).intervalIntegrable _ _)
      (intervalIntegrable_const (c := B ^ 2)) fun θ _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        ((hC _ (hmem hr0.le hr1.le θ)).trans (le_max_left C 0)) 2).trans_eq ?_
    simp [intervalIntegral.integral_const, smul_eq_mul]
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_closedUnitDisk.uniformContinuousOn_of_continuous hc)
      (Real.sqrt (ε / (2 * π)) / 2) (half_pos (Real.sqrt_pos.mpr (div_pos hε Real.two_pi_pos)))
    filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 hδ0))] with r hr
    have hr0 : 0 < r := (le_max_left _ _).trans_lt hr.1
    have hrδ : 1 - r < δ := by linarith [(le_max_right (0 : ℝ) (1 - δ)).trans_lt hr.1]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)]
    refine (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((((radial_cont hd hr0.le hr.2).sub hF_bd).norm.pow 2).intervalIntegrable _ _)
      (intervalIntegrable_const (c := (Real.sqrt (ε / (2 * π)) / 2) ^ 2)) fun θ _ ↦ ?_).trans_lt ?_
    · have hdist : dist ((r : ℂ) * unitCircleParam θ) (unitCircleParam θ) < δ := by
        rw [dist_eq_norm, show (r : ℂ) * unitCircleParam θ - unitCircleParam θ =
          ((r - 1 : ℝ) : ℂ) * unitCircleParam θ by push_cast; ring, norm_mul, norm_real,
          norm_unitCircleParam, mul_one, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2)]
        linarith
      have hlt := hδ _ (hmem hr0.le hr.2.le θ) _ (by simp) hdist
      rw [dist_eq_norm] at hlt; exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_pow,
        Real.sq_sqrt (div_pos hε Real.two_pi_pos).le,
        show 2 * π * (ε / (2 * π) / 2 ^ 2) = ε / 4 by field_simp [Real.two_pi_pos.ne']; ring]
      linarith

theorem isInUnitDiskHardy_id : IsInUnitDiskHardy (id : ℂ → ℂ) :=
  isInUnitDiskHardy_of_continuousOn_closedBall continuous_id.continuousOn differentiableOn_id

theorem isInUnitDiskHardy_pow (n : ℕ) : IsInUnitDiskHardy (fun z : ℂ ↦ z ^ n) :=
  isInUnitDiskHardy_of_continuousOn_closedBall (continuous_pow n).continuousOn
    (differentiable_pow n).differentiableOn

/-- Simple pole outside the closed unit disc: `1 < ‖p‖ → IsInUnitDiskHardy (fun z ↦ (z - p)⁻¹)`. -/
theorem isInUnitDiskHardy_inv_sub {p : ℂ} (hp : 1 < ‖p‖) :
    IsInUnitDiskHardy (fun z : ℂ ↦ (z - p)⁻¹) := by
  have hne : ∀ z ∈ closedUnitDisk, z - p ≠ 0 := fun z hz h0 ↦ by
    have hz1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz; rw [sub_eq_zero.mp h0] at hz1; linarith
  exact isInUnitDiskHardy_of_continuousOn_closedBall
    ((continuousOn_id.sub continuousOn_const).inv₀ hne)
    ((differentiableOn_id.sub (differentiableOn_const p)).inv fun z hz ↦
      hne z (mem_closedUnitDisk_iff.mpr (mem_openUnitDisk_iff.mp hz).le))

end InteriorHardy

/-! ### Interior-Disc Cauchy Reproducing and Derivative Kernels -/

section InteriorCauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma norm_integral_smul_le {a : ℝ → ℂ} {b : ℝ → E} {B : ℝ}
    (hint : IntegrableOn (fun θ ↦ a θ • b θ) (Ioc 0 (2 * π)) volume)
    (hb : IntegrableOn (fun θ ↦ ‖b θ‖) (Ioc 0 (2 * π)) volume)
    (hB : ∀ θ ∈ Ioc 0 (2 * π), ‖a θ‖ ≤ B) :
    ‖∫ θ in Ioc 0 (2 * π), a θ • b θ‖ ≤ B * ∫ θ in Ioc 0 (2 * π), ‖b θ‖ :=
  (norm_integral_le_integral_norm _).trans <|
    (setIntegral_mono_on hint.norm (hb.const_mul B) measurableSet_Ioc fun θ hθ ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hB θ hθ) (norm_nonneg _)).trans_eq
      (integral_const_mul _ _)

private lemma circle_kernel_ne_zero {u z : ℂ} (hu : ‖u‖ < 1) (hz : z ∈ unitCircleSet) :
    1 - u * star z ≠ 0 := fun h0 ↦ by
  have hlt : ‖u * star z‖ < 1 := by
    rw [norm_mul, norm_star, mem_unitCircleSet_iff.mp hz, mul_one]; exact hu
  rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma star_sub_eq_neg_mul {p : ℂ} (hp0 : star p ≠ 0) (z : ℂ) :
    star (z - p) = -(star p) * (1 - (star p)⁻¹ * star z) := by
  rw [star_sub]; field_simp [hp0]; ring

private lemma tendsto_radial_kernel_integral {F : ℂ → E} (hF : IsInUnitDiskHardy F)
    {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) {k : ℝ → ℂ → ℂ}
    (hk : ContinuousOn (Function.uncurry k) (Icc r₀ 1 ×ˢ unitCircleSet)) :
    Tendsto (fun r : ℝ ↦ (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
        k r (unitCircleParam θ) • F ((r : ℂ) * unitCircleParam θ))
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ z, k 1 z • F z ∂unitCircleMeasure)) := by
  have hk1 : ContinuousOn (k 1) unitCircleSet :=
    hk.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨⟨hr₀1.le, le_rfl⟩, hz⟩
  obtain ⟨B₁, hB₁⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hk1
  set K₁ : ℝ := max B₁ 1; have hK₁ : 0 < K₁ := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨M, hM⟩ := hF.exists_norm_sq_bound
  set M₀ : ℝ := max M 1; set C₁ : ℝ := Real.sqrt (2 * π * M₀)
  have hC₁ : 0 < C₁ :=
    Real.sqrt_pos.mpr (mul_pos Real.two_pi_pos (zero_lt_one.trans_le (le_max_right _ _)))
  rw [integral_unitCircleMeasure_eq, Metric.tendsto_nhds]; intro ε hε
  have hε1 : 0 < ε * π / C₁ := div_pos (mul_pos hε Real.pi_pos) hC₁
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_unitCircleSet).uniformContinuousOn_of_continuous hk)
    (ε * π / C₁) hε1
  have hL2 := hF.tendsto_radial_L2.eventually <| gt_mem_nhds <|
    div_pos (sq_pos_of_pos (div_pos (mul_pos hε Real.pi_pos) (mul_pos two_pos hK₁))) Real.two_pi_pos
  filter_upwards [Ioo_mem_nhdsLT (max_lt hr₀1 (sub_lt_self 1 hδ0)), hL2] with r hr hrL2
  have hrr₀ : r₀ < r := (le_max_left _ _).trans_lt hr.1
  have hr0 : 0 < r := hr₀0.trans hrr₀
  have hrδ : 1 - r < δ := by linarith [(le_max_right r₀ (1 - δ)).trans_lt hr.1]
  let fr : ℝ → E := fun θ ↦ F ((r : ℂ) * unitCircleParam θ)
  let f1 : ℝ → E := fun θ ↦ F (unitCircleParam θ)
  let kr : ℝ → ℂ := fun θ ↦ k r (unitCircleParam θ)
  let k1 : ℝ → ℂ := fun θ ↦ k 1 (unitCircleParam θ)
  have hkr_c : Continuous kr := (hk.comp (continuousOn_const.prodMk continuousOn_id)
    fun z hz ↦ ⟨⟨hrr₀.le, hr.2.le⟩, hz⟩).comp_continuous
    continuous_unitCircleParam unitCircleParam_mem_unitCircleSet
  have hk1_c : Continuous k1 :=
    hk1.comp_continuous continuous_unitCircleParam unitCircleParam_mem_unitCircleSet
  have hFr : Continuous fr := radial_cont hF.differentiableOn hr0.le hr.2
  have hint1 : IntegrableOn (fun θ ↦ kr θ • fr θ) (Ioc 0 (2 * π)) volume :=
    (hkr_c.smul hFr).integrableOn_Ioc
  have hint2 : IntegrableOn (fun θ ↦ k1 θ • f1 θ) (Ioc 0 (2 * π)) volume :=
    integrable_unitCircleMeasure_iff.mp (hF.integrable_smul_unitCircleMeasure hk1)
  have hp1 : IntegrableOn (fun θ ↦ (kr θ - k1 θ) • fr θ) (Ioc 0 (2 * π)) volume :=
    ((hkr_c.sub hk1_c).smul hFr).integrableOn_Ioc
  have hp2 : IntegrableOn (fun θ ↦ k1 θ • (fr θ - f1 θ)) (Ioc 0 (2 * π)) volume :=
    ((hk1_c.smul hFr).integrableOn_Ioc.sub hint2).congr (ae_of_all _ fun θ ↦ (smul_sub _ _ _).symm)
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr Real.two_pi_pos).le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change (2 * π)⁻¹ * ‖(∫ θ in Ioc 0 (2 * π), kr θ • fr θ) - ∫ θ in Ioc 0 (2 * π), k1 θ • f1 θ‖ < ε
  rw [← integral_sub hint1 hint2,
    show (fun θ ↦ kr θ • fr θ - k1 θ • f1 θ) =
      fun θ ↦ (kr θ - k1 θ) • fr θ + k1 θ • (fr θ - f1 θ) by
      ext θ; simp only [sub_smul, smul_sub]; abel, integral_add hp1 hp2]
  have hCS1 : ∫ θ in Ioc 0 (2 * π), ‖fr θ‖ ≤ C₁ :=
    integral_norm_le_sqrt_two_pi hFr.norm.integrableOn_Ioc (hFr.norm.pow 2).integrableOn_Ioc <| by
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact (hM r hr0 hr.2).trans (le_max_left _ _)
  have hnorm1 : ‖∫ θ in Ioc 0 (2 * π), (kr θ - k1 θ) • fr θ‖ ≤ ε * π := by
    refine (norm_integral_smul_le hp1 hFr.norm.integrableOn_Ioc fun θ _ ↦ ?_).trans <|
      (mul_le_mul_of_nonneg_left hCS1 hε1.le).trans_eq (by field_simp [hC₁.ne'])
    have hlt := hδ (r, unitCircleParam θ) ⟨⟨hrr₀.le, hr.2.le⟩, unitCircleParam_mem_unitCircleSet θ⟩
      (1, unitCircleParam θ) ⟨⟨hr₀1.le, le_rfl⟩, unitCircleParam_mem_unitCircleSet θ⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_of_neg (sub_neg.mpr hr.2)]; linarith)
    rw [dist_eq_norm] at hlt; exact hlt.le
  have hdiff1 : IntegrableOn (fun θ ↦ ‖fr θ - f1 θ‖) (Ioc 0 (2 * π)) volume :=
    (hFr.integrableOn_Ioc.sub hF.integrableOn_circle).norm
  have hCS2 : ∫ θ in Ioc 0 (2 * π), ‖fr θ - f1 θ‖ ≤ ε * π / (2 * K₁) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at hrL2
    refine (integral_norm_le_sqrt_two_pi hdiff1 (integrableOn_radial_sub_sq hF hr0.le hr.2)
      hrL2.le).trans_eq ?_
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Real.sqrt_sq (by positivity)]
  have hnorm2 : ‖∫ θ in Ioc 0 (2 * π), k1 θ • (fr θ - f1 θ)‖ ≤ ε * π / 2 :=
    (norm_integral_smul_le hp2 hdiff1 fun θ _ ↦
      (hB₁ _ (unitCircleParam_mem_unitCircleSet θ)).trans (le_max_left _ _)).trans <|
      (mul_le_mul_of_nonneg_left hCS2 hK₁.le).trans_eq (by field_simp [hK₁.ne'])
  have hsum : ‖(∫ θ in Ioc 0 (2 * π), (kr θ - k1 θ) • fr θ) +
      ∫ θ in Ioc 0 (2 * π), k1 θ • (fr θ - f1 θ)‖ < 2 * π * ε :=
    (norm_add_le _ _).trans_lt (by linarith [mul_pos hε Real.pi_pos])
  exact (mul_lt_mul_of_pos_left hsum (inv_pos.mpr Real.two_pi_pos)).trans_eq
    (by field_simp [Real.two_pi_pos.ne'])

/-- **General $n$-th order Cauchy derivative formula on $\mathcal{H}_2(\mathbb{D}; E)$**:
for `‖w‖ < 1` and `n : ℕ`,
`∫ z, ((star z) ^ n / (1 - w * star z) ^ (n + 1)) • F z ∂unitCircleMeasure =
(n! : ℂ)⁻¹ • iteratedDeriv n F w`. -/
theorem integral_star_pow_div_one_sub_mul_star_pow_smul_unitCircleMeasure [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardy F) {w : ℂ} (hw : ‖w‖ < 1) (n : ℕ) :
    ∫ z, ((star z) ^ n / (1 - w * star z) ^ (n + 1)) • F z ∂unitCircleMeasure =
      ((n.factorial : ℂ)⁻¹) • iteratedDeriv n F w := by
  let r₀ : ℝ := (‖w‖ + 1) / 2
  have hr₀0 : 0 < r₀ := by dsimp [r₀]; linarith [norm_nonneg w]
  have hr₀_gt : ‖w‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀1 : r₀ < 1 := by dsimp [r₀]; linarith
  let k : ℝ → ℂ → ℂ := fun r z ↦
    ((r : ℂ)⁻¹) ^ n * (star z) ^ n / (1 - (w / (r : ℂ)) * star z) ^ (n + 1)
  have hcast_ne : ∀ p ∈ Icc r₀ 1 ×ˢ unitCircleSet, (p.1 : ℂ) ≠ 0 :=
    fun _ hp ↦ ofReal_ne_zero.mpr (hr₀0.trans_le hp.1.1).ne'
  have hk_cont : ContinuousOn (Function.uncurry k) (Icc r₀ 1 ×ˢ unitCircleSet) :=
    ((((continuous_ofReal.comp continuous_fst).continuousOn.inv₀ hcast_ne).pow n).mul
      ((continuous_star.comp continuous_snd).pow n).continuousOn).div
      ((continuousOn_const.sub ((continuousOn_const.div
        (continuous_ofReal.comp continuous_fst).continuousOn hcast_ne).mul
        (continuous_star.comp continuous_snd).continuousOn)).pow (n + 1))
      fun ⟨r, z⟩ ⟨⟨hrr₀, _⟩, hz⟩ ↦ pow_ne_zero _ (circle_kernel_ne_zero (by
        have hrpos : 0 < r := hr₀0.trans_le hrr₀
        rw [norm_div, norm_real, Real.norm_of_nonneg hrpos.le, div_lt_one hrpos]
        exact hr₀_gt.trans_le hrr₀) hz)
  have hlim := tendsto_radial_kernel_integral hF hr₀0 hr₀1 hk_cont
  rw [show (fun z : ℂ ↦ k 1 z • F z) =
    fun z ↦ ((star z) ^ n / (1 - w * star z) ^ (n + 1)) • F z by ext z; simp [k]] at hlim
  have hconst : ∀ᶠ r in 𝓝[<] 1, (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
      k r (unitCircleParam θ) • F ((r : ℂ) * unitCircleParam θ) =
      ((n.factorial : ℂ)⁻¹) • iteratedDeriv n F w := by
    filter_upwards [Ioo_mem_nhdsLT hr₀1] with r hr
    have hr0 : 0 < r := hr₀0.trans hr.1
    have hdiff : DifferentiableOn ℂ F (closedBall 0 r) := hF.differentiableOn.mono fun z hz ↦
      mem_openUnitDisk_iff.mpr ((by simpa [mem_closedBall] using hz : ‖z‖ ≤ r).trans_lt hr.2)
    have hci : ((2 * π * I : ℂ)⁻¹ • ∮ z in C(0, r), (1 / (z - w) ^ (n + 1)) • F z) =
        ((n.factorial : ℂ)⁻¹) • iteratedDeriv n F w := by
      rw [hdiff.circleIntegral_one_div_sub_pow_smul n
        (by rw [mem_ball, dist_zero_right]; exact hr₀_gt.trans hr.1), smul_smul]; congr 1
      field_simp [Real.pi_ne_zero, I_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    rw [← hci, circleIntegral,
      show (fun θ : ℝ ↦ deriv (circleMap 0 r) θ •
          ((1 / (circleMap 0 r θ - w) ^ (n + 1)) • F (circleMap 0 r θ))) =
        fun θ : ℝ ↦ I • (k r (unitCircleParam θ) • F ((r : ℂ) * unitCircleParam θ)) by
        ext θ; let ζ := unitCircleParam θ
        have hcm : circleMap 0 r θ = (r : ℂ) * ζ := by
          simp [circleMap, ζ, unitCircleParam_def, mul_comm]
        rw [deriv_circleMap, hcm, smul_smul, smul_smul]; congr 1
        have hζ : ζ ≠ 0 := unitCircleParam_ne_zero θ
        have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
        have hst : star ζ = ζ⁻¹ := (inv_unitCircleParam θ).symm
        have hfac : (r : ℂ) * ζ - w = ((r : ℂ) * ζ) * (1 - (w / (r : ℂ)) * star ζ) := by
          rw [hst]; field_simp [hrC, hζ]
        dsimp only [k]
        rw [hfac, mul_pow, hst, pow_succ ((r : ℂ) * ζ) n, one_div, mul_inv, mul_inv, mul_pow,
          mul_inv, ← inv_pow, ← inv_pow]
        calc (r : ℂ) * ζ * I * ((((r : ℂ)⁻¹) ^ n * (ζ⁻¹) ^ n * ((r : ℂ) * ζ)⁻¹) *
              ((1 - w / (r : ℂ) * ζ⁻¹) ^ (n + 1))⁻¹)
            = I * (((r : ℂ) * ζ * ((r : ℂ) * ζ)⁻¹) * (((r : ℂ)⁻¹) ^ n * (ζ⁻¹) ^ n *
                ((1 - w / (r : ℂ) * ζ⁻¹) ^ (n + 1))⁻¹)) := by ring
          _ = I * (((r : ℂ)⁻¹) ^ n * (ζ⁻¹) ^ n / (1 - w / (r : ℂ) * ζ⁻¹) ^ (n + 1)) := by
              rw [mul_inv_cancel₀ (mul_ne_zero hrC hζ), one_mul, ← div_eq_mul_inv],
      intervalIntegral.integral_smul, smul_smul, two_pi_I_inv_mul_I, ← coe_smul]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))

/-- **Cauchy reproducing formula on $\mathcal{H}_2(\mathbb{D}; E)$**: for `‖w‖ < 1`,
`∫ z, (1 - w * star z)⁻¹ • F z ∂unitCircleMeasure = F w`. -/
theorem integral_inv_one_sub_mul_star_smul_unitCircleMeasure [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardy F) {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ z, (1 - w * star z)⁻¹ • F z ∂unitCircleMeasure = F w := by
  simpa using integral_star_pow_div_one_sub_mul_star_pow_smul_unitCircleMeasure hF hw 0

/-- **Cauchy derivative formula on $\mathcal{H}_2(\mathbb{D}; E)$**: for `‖w‖ < 1`,
`∫ z, (star z / (1 - w * star z) ^ 2) • F z ∂unitCircleMeasure = deriv F w`. -/
theorem integral_star_div_one_sub_mul_star_sq_smul_unitCircleMeasure [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardy F) {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ z, (star z / (1 - w * star z) ^ 2) • F z ∂unitCircleMeasure = deriv F w := by
  simpa [iteratedDeriv_one] using
    integral_star_pow_div_one_sub_mul_star_pow_smul_unitCircleMeasure hF hw 1

theorem integral_unitCircleMeasure_disk [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardy F) : ∫ z, F z ∂unitCircleMeasure = F 0 := by
  simpa using integral_inv_one_sub_mul_star_smul_unitCircleMeasure hF (by norm_num : ‖(0 : ℂ)‖ < 1)

theorem integral_star_smul_unitCircleMeasure_disk [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardy F) : ∫ z, star z • F z ∂unitCircleMeasure = deriv F 0 := by
  simpa using integral_star_div_one_sub_mul_star_sq_smul_unitCircleMeasure hF
    (by norm_num : ‖(0 : ℂ)‖ < 1)

theorem integral_star_sq_smul_unitCircleMeasure_disk [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardy F) :
    ∫ z, (star z) ^ 2 • F z ∂unitCircleMeasure = (2 : ℂ)⁻¹ • deriv (deriv F) 0 := by
  simpa [iteratedDeriv_succ, iteratedDeriv_one, Nat.factorial] using
    integral_star_pow_div_one_sub_mul_star_pow_smul_unitCircleMeasure hF
      (by norm_num : ‖(0 : ℂ)‖ < 1) 2

/-- **Pole-shifted interior Cauchy formula**: for `1 < ‖p‖`,
`∫ z, (star (z - p))⁻¹ • F z ∂unitCircleMeasure = -(star p)⁻¹ • F (star p)⁻¹`. -/
theorem integral_inv_star_sub_smul_unitCircleMeasure_disk [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardy F) {p : ℂ} (hp : 1 < ‖p‖) :
    ∫ z, (star (z - p))⁻¹ • F z ∂unitCircleMeasure = -(star p)⁻¹ • F (star p)⁻¹ := by
  have hp0 : star p ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp (by linarith))
  have hw : ‖(star p)⁻¹‖ < 1 := by rw [norm_inv, norm_star]; exact inv_lt_one_of_one_lt₀ hp
  rw [show (fun z : ℂ ↦ (star (z - p))⁻¹ • F z) =
      fun z ↦ (-(star p)⁻¹) • ((1 - (star p)⁻¹ * star z)⁻¹ • F z) by
      ext z; rw [smul_smul]; congr 1; rw [star_sub_eq_neg_mul hp0, mul_inv, neg_inv, inv_neg],
    integral_smul, integral_inv_one_sub_mul_star_smul_unitCircleMeasure hF hw, neg_smul]

/-- Pole-shifted interior derivative kernel (`1 < ‖p‖`). -/
theorem integral_star_div_star_sub_sq_smul_unitCircleMeasure_disk [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardy F) {p : ℂ} (hp : 1 < ‖p‖) :
    ∫ z, (star z / (star (z - p)) ^ 2) • F z ∂unitCircleMeasure =
      ((star p) ^ 2)⁻¹ • deriv F (star p)⁻¹ := by
  have hp0 : star p ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp (by linarith))
  have hw : ‖(star p)⁻¹‖ < 1 := by rw [norm_inv, norm_star]; exact inv_lt_one_of_one_lt₀ hp
  rw [show (fun z : ℂ ↦ (star z / (star (z - p)) ^ 2) • F z) =
      fun z ↦ ((star p) ^ 2)⁻¹ • ((star z / (1 - (star p)⁻¹ * star z) ^ 2) • F z) by
      ext z; rw [smul_smul]; congr 1
      rw [star_sub_eq_neg_mul hp0, mul_pow, neg_sq]; field_simp [hp0],
    integral_smul, integral_star_div_one_sub_mul_star_sq_smul_unitCircleMeasure hF hw]

/-- Pole-shifted interior double-pole kernel (`1 < ‖p‖`). -/
theorem integral_inv_star_sub_sq_smul_unitCircleMeasure_disk [CompleteSpace E]
    {F : ℂ → E} (hF : IsInUnitDiskHardy F) {p : ℂ} (hp : 1 < ‖p‖) :
    ∫ z, ((star (z - p)) ^ 2)⁻¹ • F z ∂unitCircleMeasure =
      ((star p) ^ 2)⁻¹ • (F (star p)⁻¹ + (star p)⁻¹ • deriv F (star p)⁻¹) := by
  have hp0 : star p ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp (by linarith))
  have hw : ‖(star p)⁻¹‖ < 1 := by rw [norm_inv, norm_star]; exact inv_lt_one_of_one_lt₀ hp
  have hne : ∀ z ∈ unitCircleSet, 1 - (star p)⁻¹ * star z ≠ 0 := fun _ ↦ circle_kernel_ne_zero hw
  have hint1 : Integrable (fun z ↦ (1 - (star p)⁻¹ * star z)⁻¹ • F z) unitCircleMeasure :=
    hF.integrable_smul_unitCircleMeasure <|
      (continuousOn_const.sub (continuousOn_const.mul continuous_star.continuousOn)).inv₀ hne
  have hint2 : Integrable (fun z ↦ (star p)⁻¹ •
      ((star z / (1 - (star p)⁻¹ * star z) ^ 2) • F z)) unitCircleMeasure :=
    Integrable.smul (star p)⁻¹ <| hF.integrable_smul_unitCircleMeasure <|
      continuous_star.continuousOn.div
        ((continuousOn_const.sub (continuousOn_const.mul continuous_star.continuousOn)).pow 2)
        fun z hz ↦ pow_ne_zero 2 (hne z hz)
  have hae : (fun z : ℂ ↦ ((star (z - p)) ^ 2)⁻¹ • F z) =ᵐ[unitCircleMeasure]
      fun z ↦ ((star p) ^ 2)⁻¹ • ((1 - (star p)⁻¹ * star z)⁻¹ • F z +
        (star p)⁻¹ • ((star z / (1 - (star p)⁻¹ * star z) ^ 2) • F z)) := by
    filter_upwards [ae_mem_unitCircleSet] with z hz
    have h1 := hne z hz
    rw [smul_add, smul_smul, smul_smul, smul_smul, ← add_smul]; congr 1
    rw [star_sub_eq_neg_mul hp0, mul_pow, neg_sq, mul_inv]
    field_simp [hp0, h1, pow_ne_zero 2 h1]; ring
  rw [integral_congr_ae hae, integral_smul, integral_add hint1 hint2, integral_smul,
    integral_inv_one_sub_mul_star_smul_unitCircleMeasure hF hw,
    integral_star_div_one_sub_mul_star_sq_smul_unitCircleMeasure hF hw]

end InteriorCauchy

/-! ### Exterior-Disc Hardy Spaces $h_2(\overline{\mathbb{D}}^c; E)$ and
$h_{2,0}(\overline{\mathbb{D}}^c; E)$ -/

section ExteriorDefs

private lemma neBot_comap_norm_atTop : (comap (norm : ℂ → ℝ) atTop).NeBot := by
  rw [comap_neBot_iff]; intro s hs; obtain ⟨R, hR⟩ := mem_atTop_sets.mp hs
  exact ⟨((max R 0 : ℝ) : ℂ), hR _ (by
    rw [norm_real, Real.norm_of_nonneg (le_max_right R 0)]; exact le_max_left R 0)⟩

private lemma tendsto_inv_comap_norm_atTop :
    Tendsto (Inv.inv : ℂ → ℂ) (comap norm atTop) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ mem_comap.mpr ⟨Ioi ε⁻¹, Ioi_mem_atTop ε⁻¹, fun z hz ↦ by
      have hlt : ε⁻¹ < ‖z‖ := hz
      change dist z⁻¹ 0 < ε; rw [dist_zero_right, norm_inv]
      exact (inv_lt_comm₀ ((inv_pos.mpr hε).trans hlt) hε).mpr hlt⟩,
    mem_comap.mpr ⟨Ioi 0, Ioi_mem_atTop 0, fun _ hz ↦
      inv_ne_zero (norm_ne_zero_iff.mp (mem_Ioi.mp hz).ne')⟩⟩

private lemma tendsto_inv_nhdsNE_zero :
    Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (comap norm atTop) := by
  rw [tendsto_comap_iff, Filter.tendsto_atTop]; intro R
  have hpos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (inv_pos.mpr hpos)),
    self_mem_nhdsWithin] with w hw hne
  rw [Function.comp_apply, norm_inv]
  exact (le_max_left R 1).trans (le_of_lt ((lt_inv_comm₀ (norm_pos_iff.mpr hne) hpos).mp
    (by simpa [mem_ball, dist_zero_right] using hw)))

/-- Inversion flip sending `F` with value `v` at `∞` to `w ↦ if w = 0 then v else F w⁻¹`. -/
def extDiskInvFlip {E : Type*} (F : ℂ → E) (v : E) : ℂ → E :=
  fun w ↦ by classical exact if w = 0 then v else F w⁻¹

theorem extDiskInvFlip_def {E : Type*} (F : ℂ → E) (v : E) (w : ℂ) :
    extDiskInvFlip F v w = by classical exact if w = 0 then v else F w⁻¹ := rfl

@[simp, grind =] theorem extDiskInvFlip_zero {E : Type*} (F : ℂ → E) (v : E) :
    extDiskInvFlip F v 0 = v := by classical simp [extDiskInvFlip_def]

@[simp, grind =] theorem extDiskInvFlip_of_ne_zero {E : Type*} (F : ℂ → E) (v : E) {w : ℂ}
    (hw : w ≠ 0) : extDiskInvFlip F v w = F w⁻¹ := by classical simp [extDiskInvFlip_def, hw]

theorem extDiskInvFlip_const {E : Type*} (c : E) :
    extDiskInvFlip (fun _ : ℂ ↦ c) c = fun _ ↦ c := by
  ext w; classical by_cases hw : w = 0 <;> simp [extDiskInvFlip_def, hw]

theorem extDiskInvFlip_add {E : Type*} [Add E] (F G : ℂ → E) (v w : E) :
    extDiskInvFlip (fun z ↦ F z + G z) (v + w) =
      fun z ↦ extDiskInvFlip F v z + extDiskInvFlip G w z := by
  ext z; classical by_cases hz : z = 0 <;> simp [extDiskInvFlip_def, hz]

theorem extDiskInvFlip_smul {E : Type*} [SMul ℂ E] (a : ℂ) (F : ℂ → E) (v : E) :
    extDiskInvFlip (fun z ↦ a • F z) (a • v) = fun z ↦ a • extDiskInvFlip F v z := by
  ext z; classical by_cases hz : z = 0 <;> simp [extDiskInvFlip_def, hz]

theorem extDiskInvFlip_comp {E E' : Type*} (L : E → E') (F : ℂ → E) (v : E) :
    extDiskInvFlip (L ∘ F) (L v) = L ∘ extDiskInvFlip F v := by
  ext z; classical by_cases hz : z = 0 <;> simp [extDiskInvFlip_def, hz]

/-- Limit of `F` at infinity along `Filter.comap norm Filter.atTop`. -/
def extDiskValAtInfty {E : Type*} [TopologicalSpace E] [Nonempty E] (F : ℂ → E) : E :=
  limUnder (comap (norm : ℂ → ℝ) atTop) F

theorem extDiskValAtInfty_def {E : Type*} [TopologicalSpace E] [Nonempty E] (F : ℂ → E) :
    extDiskValAtInfty F = limUnder (comap (norm : ℂ → ℝ) atTop) F := rfl

theorem extDiskValAtInfty_eq_of_tendsto {E : Type*} [TopologicalSpace E] [T2Space E]
    [Nonempty E] {F : ℂ → E} {v : E} (h : Tendsto F (comap norm atTop) (𝓝 v)) :
    extDiskValAtInfty F = v := by
  have : (comap (norm : ℂ → ℝ) atTop).NeBot := neBot_comap_norm_atTop; exact h.limUnder_eq

private lemma extDiskInvFlip_ae_eq {E : Type*} (F : ℂ → E) (v : E) :
    ∀ᵐ z ∂unitCircleMeasure, extDiskInvFlip F v z = F (star z) := by
  filter_upwards [ae_ne_zero_unitCircleMeasure, ae_star_eq_inv_unitCircleMeasure] with z hz0 hst
  rw [extDiskInvFlip_of_ne_zero F v hz0, hst]

/-- Squared $h_2(\overline{\mathbb{D}}^c; E)$ boundary norm. -/
def extDiskHardyNormSq {E : Type*} [NormedAddCommGroup E] (F : ℂ → E) : ℝ :=
  ∫ z, ‖F z‖ ^ 2 ∂unitCircleMeasure

theorem extDiskHardyNormSq_def {E : Type*} [NormedAddCommGroup E] (F : ℂ → E) :
    extDiskHardyNormSq F = ∫ z, ‖F z‖ ^ 2 ∂unitCircleMeasure := rfl

theorem extDiskHardyNormSq_eq_invFlip {E : Type*} [NormedAddCommGroup E] (F : ℂ → E) (v : E) :
    extDiskHardyNormSq F = unitDiskHardyNormSq (extDiskInvFlip F v) := by
  rw [extDiskHardyNormSq_def, unitDiskHardyNormSq_def, ← integral_comp_star_unitCircleMeasure]
  exact integral_congr_ae ((extDiskInvFlip_ae_eq F v).mono fun _ h ↦ by dsimp; rw [h]; rfl)

end ExteriorDefs

section ExteriorHardy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Membership in $h_2(\overline{\mathbb{D}}^c; E)$: `F` converges as `‖z‖ → ∞` and its inversion
flip lies in `IsInUnitDiskHardy`. -/
def IsInExtDiskHardy (F : ℂ → E) : Prop :=
  ∃ v : E, Tendsto F (comap norm atTop) (𝓝 v) ∧ IsInUnitDiskHardy (extDiskInvFlip F v)

theorem isInExtDiskHardy_def (F : ℂ → E) : IsInExtDiskHardy F ↔
    ∃ v : E, Tendsto F (comap norm atTop) (𝓝 v) ∧ IsInUnitDiskHardy (extDiskInvFlip F v) := Iff.rfl

/-- Membership in $h_{2,0}(\overline{\mathbb{D}}^c; E)$ (`IsInExtDiskHardy` vanishing at `∞`). -/
def IsInExtDiskHardyZero (F : ℂ → E) : Prop := IsInExtDiskHardy F ∧ extDiskValAtInfty F = 0

theorem isInExtDiskHardyZero_def (F : ℂ → E) :
    IsInExtDiskHardyZero F ↔ IsInExtDiskHardy F ∧ extDiskValAtInfty F = 0 := Iff.rfl

theorem IsInExtDiskHardy.tendsto_atInfty {F : ℂ → E} (hF : IsInExtDiskHardy F) :
    Tendsto F (comap norm atTop) (𝓝 (extDiskValAtInfty F)) := by
  obtain ⟨v, hv, _⟩ := hF; rwa [extDiskValAtInfty_eq_of_tendsto hv]

theorem IsInExtDiskHardy.isInUnitDiskHardy_invFlip {F : ℂ → E} (hF : IsInExtDiskHardy F) :
    IsInUnitDiskHardy (extDiskInvFlip F (extDiskValAtInfty F)) := by
  obtain ⟨v, hv, hinv⟩ := hF; rwa [extDiskValAtInfty_eq_of_tendsto hv]

private lemma IsInExtDiskHardyZero.tendsto_zero {F : ℂ → E} (hF : IsInExtDiskHardyZero F) :
    Tendsto F (comap norm atTop) (𝓝 0) := by
  have h := hF.1.tendsto_atInfty; rwa [hF.2] at h

theorem isInExtDiskHardy_zero : IsInExtDiskHardy (fun _ : ℂ ↦ (0 : E)) :=
  ⟨0, tendsto_const_nhds, by rw [extDiskInvFlip_const]; exact isInUnitDiskHardy_zero⟩

theorem isInExtDiskHardy_const (c : E) : IsInExtDiskHardy (fun _ : ℂ ↦ c) :=
  ⟨c, tendsto_const_nhds, by rw [extDiskInvFlip_const]; exact isInUnitDiskHardy_const c⟩

theorem IsInExtDiskHardy.add {F G : ℂ → E} (hF : IsInExtDiskHardy F) (hG : IsInExtDiskHardy G) :
    IsInExtDiskHardy (fun z ↦ F z + G z) := by
  obtain ⟨v, hv, hFv⟩ := hF; obtain ⟨w, hw, hGw⟩ := hG
  exact ⟨v + w, hv.add hw, by rw [extDiskInvFlip_add]; exact hFv.add hGw⟩

theorem IsInExtDiskHardy.smul {F : ℂ → E} (hF : IsInExtDiskHardy F) (a : ℂ) :
    IsInExtDiskHardy (fun z ↦ a • F z) := by
  obtain ⟨v, hv, hFv⟩ := hF
  exact ⟨a • v, hv.const_smul a, by rw [extDiskInvFlip_smul]; exact hFv.smul a⟩

theorem IsInExtDiskHardy.neg {F : ℂ → E} (hF : IsInExtDiskHardy F) :
    IsInExtDiskHardy (fun z ↦ -F z) := by simpa using hF.smul (-1 : ℂ)

theorem IsInExtDiskHardy.sub {F G : ℂ → E} (hF : IsInExtDiskHardy F) (hG : IsInExtDiskHardy G) :
    IsInExtDiskHardy (fun z ↦ F z - G z) := by simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem IsInExtDiskHardy.comp_continuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] (L : E →L[ℂ] E') {F : ℂ → E} (hF : IsInExtDiskHardy F) :
    IsInExtDiskHardy (L ∘ F) := by
  obtain ⟨v, hv, hFv⟩ := hF
  exact ⟨L v, (L.continuous.tendsto v).comp hv, by
    rw [extDiskInvFlip_comp]; exact hFv.comp_continuousLinearMap L⟩

theorem isInExtDiskHardyZero_zero : IsInExtDiskHardyZero (fun _ : ℂ ↦ (0 : E)) :=
  ⟨isInExtDiskHardy_zero, extDiskValAtInfty_eq_of_tendsto tendsto_const_nhds⟩

theorem IsInExtDiskHardyZero.add {F G : ℂ → E} (hF : IsInExtDiskHardyZero F)
    (hG : IsInExtDiskHardyZero G) : IsInExtDiskHardyZero (fun z ↦ F z + G z) :=
  ⟨hF.1.add hG.1, extDiskValAtInfty_eq_of_tendsto
    (by simpa using hF.tendsto_zero.add hG.tendsto_zero)⟩

theorem IsInExtDiskHardyZero.smul {F : ℂ → E} (hF : IsInExtDiskHardyZero F) (a : ℂ) :
    IsInExtDiskHardyZero (fun z ↦ a • F z) :=
  ⟨hF.1.smul a, extDiskValAtInfty_eq_of_tendsto (by simpa using hF.tendsto_zero.const_smul a)⟩

theorem IsInExtDiskHardyZero.neg {F : ℂ → E} (hF : IsInExtDiskHardyZero F) :
    IsInExtDiskHardyZero (fun z ↦ -F z) := by simpa using hF.smul (-1 : ℂ)

theorem IsInExtDiskHardyZero.sub {F G : ℂ → E} (hF : IsInExtDiskHardyZero F)
    (hG : IsInExtDiskHardyZero G) : IsInExtDiskHardyZero (fun z ↦ F z - G z) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem IsInExtDiskHardyZero.comp_continuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] (L : E →L[ℂ] E') {F : ℂ → E} (hF : IsInExtDiskHardyZero F) :
    IsInExtDiskHardyZero (L ∘ F) :=
  ⟨hF.1.comp_continuousLinearMap L,
    extDiskValAtInfty_eq_of_tendsto (by simpa using (L.continuous.tendsto 0).comp hF.tendsto_zero)⟩

/-- Every function in `IsInExtDiskHardy` is holomorphic on `extUnitDisk`. -/
theorem IsInExtDiskHardy.differentiableOn {F : ℂ → E} (hF : IsInExtDiskHardy F) :
    DifferentiableOn ℂ F extUnitDisk := fun z hz ↦ by
  let G := extDiskInvFlip F (extDiskValAtInfty F)
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [mem_extUnitDisk_iff.mp hz])
  have hG_at := hF.isInUnitDiskHardy_invFlip.differentiableOn.differentiableAt
    (isOpen_openUnitDisk.mem_nhds (by
      rw [mem_openUnitDisk_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ (mem_extUnitDisk_iff.mp hz)))
  have heq : (fun w : ℂ ↦ G w⁻¹) =ᶠ[𝓝 z] F :=
    eventually_of_mem (isOpen_ne.mem_nhds hz0) fun w hw ↦ by
      have hw0 : w ≠ 0 := hw; simp [G, hw0]
  exact ((hG_at.comp z (differentiableAt_inv hz0)).congr_of_eventuallyEq
    heq.symm).differentiableWithinAt

/-- **Sufficient criterion for $h_2(\overline{\mathbb{D}}^c; E)$** via Riemann's removable
singularity theorem at `0`. -/
theorem isInExtDiskHardy_of_continuousOn_compl_ball [CompleteSpace E] {F : ℂ → E} {v : E}
    (hc : ContinuousOn F {z : ℂ | 1 ≤ ‖z‖}) (hd : DifferentiableOn ℂ F extUnitDisk)
    (hlim : Tendsto F (comap norm atTop) (𝓝 v)) : IsInExtDiskHardy F := by
  refine ⟨v, hlim, ?_⟩
  let G := extDiskInvFlip F v
  have hG_cont0 : ContinuousAt G 0 := by
    rw [ContinuousAt, show G 0 = v from extDiskInvFlip_zero F v, Metric.tendsto_nhds]
    intro ε hε
    have ht := (hlim.comp tendsto_inv_nhdsNE_zero).congr'
      (eventually_nhdsWithin_of_forall fun w hw ↦ (extDiskInvFlip_of_ne_zero F v hw).symm)
    filter_upwards [eventually_nhdsWithin_iff.mp (ht.eventually (ball_mem_nhds v hε))] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simpa [G] using hε
    · exact hw hw0
  have hG_cont : ContinuousOn G closedUnitDisk := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hG_cont0.continuousWithinAt
    · have hinv : ∀ u ∈ closedUnitDisk, u ≠ 0 → 1 ≤ ‖u⁻¹‖ := fun u hu hu0 ↦ by
        rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hu0)).mpr (mem_closedUnitDisk_iff.mp hu)
      have hsub : ContinuousWithinAt (fun u : ℂ ↦ F u⁻¹) (closedUnitDisk ∩ {0}ᶜ) w :=
        (hc w⁻¹ (hinv w hw hw0)).comp (continuousAt_inv₀ hw0).continuousWithinAt
          fun u ⟨hu, hu0⟩ ↦ hinv u hu hu0
      exact ((continuousWithinAt_inter (isOpen_ne.mem_nhds hw0)).mp hsub).congr_of_eventuallyEq
        (eventually_of_mem (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw0))
          fun u hu ↦ extDiskInvFlip_of_ne_zero F v hu) (extDiskInvFlip_of_ne_zero F v hw0)
  have hG_diff : DifferentiableOn ℂ G (openUnitDisk \ {0}) := fun w ⟨hw, hw0⟩ ↦ by
    have hinv1 : 1 < ‖w⁻¹‖ := by
      rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr (mem_openUnitDisk_iff.mp hw)
    have heq : (fun u : ℂ ↦ F u⁻¹) =ᶠ[𝓝 w] G :=
      eventually_of_mem (isOpen_ne.mem_nhds hw0) fun u hu ↦ (extDiskInvFlip_of_ne_zero F v hu).symm
    exact (((hd.differentiableAt (isOpen_extUnitDisk.mem_nhds hinv1)).comp w
      (differentiableAt_inv hw0)).congr_of_eventuallyEq heq.symm).differentiableWithinAt
  exact isInUnitDiskHardy_of_continuousOn_closedBall hG_cont
    ((differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_openUnitDisk.mem_nhds (by rw [mem_openUnitDisk_iff]; norm_num))).mp
      ⟨hG_diff, hG_cont0⟩)

/-- **Sufficient criterion for $h_{2,0}(\overline{\mathbb{D}}^c; E)$**: continuous on
`{z | 1 ≤ ‖z‖}`, holomorphic on `extUnitDisk`, and `‖F z‖ ≤ C / ‖z‖` for `1 ≤ ‖z‖`. -/
theorem isInExtDiskHardyZero_of_norm_le_div [CompleteSpace E] {F : ℂ → E}
    (hc : ContinuousOn F {z : ℂ | 1 ≤ ‖z‖}) (hd : DifferentiableOn ℂ F extUnitDisk)
    (hdec : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖) : IsInExtDiskHardyZero F := by
  obtain ⟨C, hC⟩ := hdec
  have hlim : Tendsto F (comap norm atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (mem_comap.mpr ⟨Ici 1, Ici_mem_atTop 1, fun z hz ↦
        (hC z hz).trans (div_le_div_of_nonneg_right (le_max_left C 0)
          (by linarith [mem_Ici.mp hz]))⟩)
      ((tendsto_const_nhds.div_atTop tendsto_id).comp tendsto_comap)
  exact ⟨isInExtDiskHardy_of_continuousOn_compl_ball hc hd hlim,
    extDiskValAtInfty_eq_of_tendsto hlim⟩

/-- Simple pole inside the open unit disc: `‖μ‖ < 1 → IsInExtDiskHardyZero (fun z ↦ (z - μ)⁻¹)`. -/
theorem isInExtDiskHardyZero_inv_sub {μ : ℂ} (hμ : ‖μ‖ < 1) :
    IsInExtDiskHardyZero (fun z : ℂ ↦ (z - μ)⁻¹) := by
  have hne : ∀ z : ℂ, 1 ≤ ‖z‖ → z - μ ≠ 0 := fun z hz h0 ↦ by
    rw [sub_eq_zero.mp h0] at hz; linarith
  refine isInExtDiskHardyZero_of_norm_le_div
    ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ hne z hz)
    ((differentiableOn_id.sub (differentiableOn_const μ)).inv fun z hz ↦ hne z (le_of_lt hz))
    ⟨(1 - ‖μ‖)⁻¹, fun z hz ↦ ?_⟩
  have hlow : (1 - ‖μ‖) * ‖z‖ ≤ ‖z - μ‖ := by
    have := norm_sub_norm_le z μ; have := le_mul_of_one_le_right (norm_nonneg μ) hz; linarith
  rw [norm_inv, div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ (mul_pos (sub_pos.mpr hμ) (lt_of_lt_of_le zero_lt_one hz)) hlow

/-! ### Exterior-Disc Cauchy Kernels and Markov Coefficients -/

/-- First Markov coefficient $F_1 = (F^{\#})'(0)$ of an exterior-disc function. -/
def extDiskMarkov1 (F : ℂ → E) : E := deriv (extDiskInvFlip F (extDiskValAtInfty F)) 0

/-- Second Markov coefficient $F_2 = \frac{1}{2}(F^{\#})''(0)$ of an exterior-disc function. -/
def extDiskMarkov2 (F : ℂ → E) : E :=
  (2 : ℂ)⁻¹ • deriv (deriv (extDiskInvFlip F (extDiskValAtInfty F))) 0

theorem extDiskMarkov1_def (F : ℂ → E) :
    extDiskMarkov1 F = deriv (extDiskInvFlip F (extDiskValAtInfty F)) 0 := rfl

theorem extDiskMarkov2_def (F : ℂ → E) :
    extDiskMarkov2 F = (2 : ℂ)⁻¹ • deriv (deriv (extDiskInvFlip F (extDiskValAtInfty F))) 0 := rfl

private lemma sub_eq_mul_one_sub_mul_star {z u : ℂ} (hz0 : z ≠ 0) (hst : star z = z⁻¹) :
    z - u = z * (1 - u * star z) := by
  calc z - u = z - u * (z * star z) := by rw [hst, mul_inv_cancel₀ hz0, mul_one]
    _ = z * (1 - u * star z) := by ring

private lemma deriv_extDiskInvFlip_eq {F : ℂ → E} (hF : IsInExtDiskHardy F)
    {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    deriv (extDiskInvFlip F (extDiskValAtInfty F)) u = -((u ^ 2)⁻¹) • deriv F u⁻¹ := by
  have hinv_gt : 1 < ‖u⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hu0)).mpr hu1
  have hF_at := hF.differentiableOn.differentiableAt (isOpen_extUnitDisk.mem_nhds hinv_gt)
  have heq : extDiskInvFlip F (extDiskValAtInfty F) =ᶠ[𝓝 u] fun w ↦ F w⁻¹ :=
    eventually_of_mem (isOpen_ne.mem_nhds hu0) fun w hw ↦ extDiskInvFlip_of_ne_zero F _ hw
  rw [heq.deriv_eq]; change deriv (F ∘ Inv.inv) u = _
  rw [(hF_at.hasDerivAt.scomp u (hasDerivAt_inv hu0)).deriv]

private lemma integrable_smul_extDisk {F : ℂ → E} (hF : IsInExtDiskHardy F)
    {k : ℂ → ℂ} (hk : ContinuousOn k unitCircleSet) :
    Integrable (fun z ↦ k z • F z) unitCircleMeasure := by
  have hk' : ContinuousOn (fun z ↦ k (star z)) unitCircleSet :=
    hk.comp continuous_star.continuousOn fun z hz ↦ by simp [mem_unitCircleSet_iff.mp hz]
  rw [← measurePreserving_star_unitCircleMeasure.integrable_comp_emb conj_emb]
  refine (hF.isInUnitDiskHardy_invFlip.integrable_smul_unitCircleMeasure hk').congr ?_
  filter_upwards [extDiskInvFlip_ae_eq F (extDiskValAtInfty F)] with z hz; simp [hz]

/-- Mean value at infinity: `∫ z, F z ∂unitCircleMeasure = extDiskValAtInfty F`. -/
theorem integral_unitCircleMeasure_extDisk [CompleteSpace E] {F : ℂ → E}
    (hF : IsInExtDiskHardy F) : ∫ z, F z ∂unitCircleMeasure = extDiskValAtInfty F := by
  rw [← integral_comp_star_unitCircleMeasure F,
    integral_congr_ae ((extDiskInvFlip_ae_eq F (extDiskValAtInfty F)).mono fun _ h ↦ h.symm),
    integral_unitCircleMeasure_disk hF.isInUnitDiskHardy_invFlip, extDiskInvFlip_zero]

/-- Exterior-disc Cauchy reproducing kernel (`μ ≠ 0`, `‖μ‖ < 1`). -/
theorem integral_inv_star_sub_smul_unitCircleMeasure_extDisk [CompleteSpace E]
    {F : ℂ → E} (hF : IsInExtDiskHardy F) {μ : ℂ} (hμ : ‖μ‖ < 1) (hμ0 : μ ≠ 0) :
    ∫ z, (star (z - μ))⁻¹ • F z ∂unitCircleMeasure =
      (star μ)⁻¹ • (F (star μ)⁻¹ - extDiskValAtInfty F) := by
  let G : ℂ → E := extDiskInvFlip F (extDiskValAtInfty F)
  have hu0 : star μ ≠ 0 := star_ne_zero.mpr hμ0; have hu1 : ‖star μ‖ < 1 := by simpa using hμ
  have hG : IsInUnitDiskHardy G := hF.isInUnitDiskHardy_invFlip
  rw [← integral_comp_star_unitCircleMeasure]
  have hcont : ContinuousOn (fun z : ℂ ↦ (1 - star μ * star z)⁻¹) unitCircleSet :=
    (continuousOn_const.sub (continuousOn_const.mul continuous_star.continuousOn)).inv₀
      fun _ hz ↦ circle_kernel_ne_zero hu1 hz
  have hae : (fun z : ℂ ↦ (star (star z - μ))⁻¹ • F (star z)) =ᵐ[unitCircleMeasure]
      fun z ↦ (star μ)⁻¹ • ((1 - star μ * star z)⁻¹ • G z - G z) := by
    filter_upwards [ae_mem_unitCircleSet, ae_ne_zero_unitCircleMeasure,
      ae_star_eq_inv_unitCircleMeasure, extDiskInvFlip_ae_eq F (extDiskValAtInfty F)]
      with z hz hz0 hst hGz
    have h1 : 1 - star μ * star z ≠ 0 := circle_kernel_ne_zero hu1 hz
    have ha : (1 - star μ * star z)⁻¹ - 1 = star μ * star z * (1 - star μ * star z)⁻¹ :=
      mul_right_cancel₀ h1 (by rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ h1]; ring)
    have hcoef : (star (star z - μ))⁻¹ = (star μ)⁻¹ * ((1 - star μ * star z)⁻¹ - 1) := by
      rw [ha, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul,
        star_sub, star_star, sub_eq_mul_one_sub_mul_star hz0 hst, mul_inv, ← hst]
    rw [show G z = F (star z) from hGz, hcoef, mul_smul, sub_smul, one_smul]
  rw [integral_congr_ae hae, integral_smul,
    integral_sub (hG.integrable_smul_unitCircleMeasure hcont) hG.integrable_unitCircleMeasure,
    integral_inv_one_sub_mul_star_smul_unitCircleMeasure hG hu1, integral_unitCircleMeasure_disk hG]
  dsimp only [G]; rw [extDiskInvFlip_of_ne_zero F _ hu0, extDiskInvFlip_zero]

theorem integral_inv_star_sub_smul_unitCircleMeasure_extDiskZero [CompleteSpace E]
    {F : ℂ → E} (hF : IsInExtDiskHardyZero F) {μ : ℂ} (hμ : ‖μ‖ < 1) (hμ0 : μ ≠ 0) :
    ∫ z, (star (z - μ))⁻¹ • F z ∂unitCircleMeasure = (star μ)⁻¹ • F (star μ)⁻¹ := by
  rw [integral_inv_star_sub_smul_unitCircleMeasure_extDisk hF.1 hμ hμ0, hF.2, sub_zero]

/-- Exterior-disc derivative kernel (`μ ≠ 0`, `‖μ‖ < 1`). -/
theorem integral_star_div_star_sub_sq_smul_unitCircleMeasure_extDisk [CompleteSpace E]
    {F : ℂ → E} (hF : IsInExtDiskHardy F) {μ : ℂ} (hμ : ‖μ‖ < 1) (hμ0 : μ ≠ 0) :
    ∫ z, (star z / (star (z - μ)) ^ 2) • F z ∂unitCircleMeasure =
      -((star μ) ^ 2)⁻¹ • deriv F (star μ)⁻¹ := by
  have hu0 : star μ ≠ 0 := star_ne_zero.mpr hμ0; have hu1 : ‖star μ‖ < 1 := by simpa using hμ
  rw [← integral_comp_star_unitCircleMeasure]
  have hae : (fun z : ℂ ↦ (star (star z) / (star (star z - μ)) ^ 2) • F (star z))
      =ᵐ[unitCircleMeasure]
      fun z ↦ (star z / (1 - star μ * star z) ^ 2) • extDiskInvFlip F (extDiskValAtInfty F) z := by
    filter_upwards [ae_ne_zero_unitCircleMeasure, ae_star_eq_inv_unitCircleMeasure,
      extDiskInvFlip_ae_eq F (extDiskValAtInfty F)] with z hz0 hst hGz
    rw [hGz]; congr 1
    rw [star_sub, star_star, sub_eq_mul_one_sub_mul_star hz0 hst, mul_pow, hst]; field_simp [hz0]
  rw [integral_congr_ae hae,
    integral_star_div_one_sub_mul_star_sq_smul_unitCircleMeasure hF.isInUnitDiskHardy_invFlip hu1,
    deriv_extDiskInvFlip_eq hF hu0 hu1, neg_smul]

/-- Exterior-disc double-pole kernel (`μ ≠ 0`, `‖μ‖ < 1`). -/
theorem integral_inv_star_sub_sq_smul_unitCircleMeasure_extDisk [CompleteSpace E]
    {F : ℂ → E} (hF : IsInExtDiskHardy F) {μ : ℂ} (hμ : ‖μ‖ < 1) (hμ0 : μ ≠ 0) :
    ∫ z, ((star (z - μ)) ^ 2)⁻¹ • F z ∂unitCircleMeasure =
      -((star μ) ^ 2)⁻¹ • (F (star μ)⁻¹ - extDiskValAtInfty F) -
        ((star μ) ^ 3)⁻¹ • deriv F (star μ)⁻¹ := by
  have hu0 : star μ ≠ 0 := star_ne_zero.mpr hμ0
  have hne : ∀ z ∈ unitCircleSet, star (z - μ) ≠ 0 := fun z hz h0 ↦ by
    have hzn : ‖z‖ = 1 := mem_unitCircleSet_iff.mp hz
    rw [sub_eq_zero.mp (star_eq_zero.mp h0)] at hzn; linarith
  have hcont1 : ContinuousOn (fun z : ℂ ↦ star z / (star (z - μ)) ^ 2) unitCircleSet :=
    continuous_star.continuousOn.div
      ((continuous_star.comp (continuous_id.sub continuous_const)).pow 2).continuousOn
      fun z hz ↦ pow_ne_zero 2 (hne z hz)
  have hcont2 : ContinuousOn (fun z : ℂ ↦ (star (z - μ))⁻¹) unitCircleSet :=
    (continuous_star.comp (continuous_id.sub continuous_const)).continuousOn.inv₀ hne
  have hae : (fun z : ℂ ↦ ((star (z - μ)) ^ 2)⁻¹ • F z) =ᵐ[unitCircleMeasure]
      fun z ↦ (star μ)⁻¹ • ((star z / (star (z - μ)) ^ 2) • F z - (star (z - μ))⁻¹ • F z) := by
    filter_upwards [ae_mem_unitCircleSet] with z hz
    rw [← sub_smul, smul_smul]; congr 1
    have hne' : star z - star μ ≠ 0 := by rw [← star_sub]; exact hne z hz
    rw [star_sub]; field_simp [hu0, hne']; ring
  rw [integral_congr_ae hae, integral_smul,
    integral_sub (integrable_smul_extDisk hF hcont1) (integrable_smul_extDisk hF hcont2),
    integral_star_div_star_sub_sq_smul_unitCircleMeasure_extDisk hF hμ hμ0,
    integral_inv_star_sub_smul_unitCircleMeasure_extDisk hF hμ hμ0, smul_sub, smul_smul, smul_smul,
    show (star μ)⁻¹ * -((star μ) ^ 2)⁻¹ = -(((star μ) ^ 3)⁻¹) by field_simp [hu0],
    show (star μ)⁻¹ * (star μ)⁻¹ = ((star μ) ^ 2)⁻¹ by field_simp [hu0], neg_smul, neg_smul]
  abel

theorem integral_inv_star_sub_sq_smul_unitCircleMeasure_extDiskZero [CompleteSpace E]
    {F : ℂ → E} (hF : IsInExtDiskHardyZero F) {μ : ℂ} (hμ : ‖μ‖ < 1) (hμ0 : μ ≠ 0) :
    ∫ z, ((star (z - μ)) ^ 2)⁻¹ • F z ∂unitCircleMeasure =
      -((star μ) ^ 2)⁻¹ • F (star μ)⁻¹ - ((star μ) ^ 3)⁻¹ • deriv F (star μ)⁻¹ := by
  rw [integral_inv_star_sub_sq_smul_unitCircleMeasure_extDisk hF.1 hμ hμ0, hF.2, sub_zero]

/-- First Markov coefficient (`λ = 0`) integral formula. -/
theorem integral_inv_star_smul_unitCircleMeasure_extDisk [CompleteSpace E]
    {F : ℂ → E} (hF : IsInExtDiskHardy F) :
    ∫ z, (star z)⁻¹ • F z ∂unitCircleMeasure = extDiskMarkov1 F := by
  have hae : (fun z : ℂ ↦ (star (star z))⁻¹ • F (star z)) =ᵐ[unitCircleMeasure]
      fun z ↦ star z • extDiskInvFlip F (extDiskValAtInfty F) z := by
    filter_upwards [ae_star_eq_inv_unitCircleMeasure,
      extDiskInvFlip_ae_eq F (extDiskValAtInfty F)] with z hst hGz
    rw [star_star, hGz, hst]
  rw [← integral_comp_star_unitCircleMeasure, integral_congr_ae hae,
    integral_star_smul_unitCircleMeasure_disk hF.isInUnitDiskHardy_invFlip]; rfl

/-- Second Markov coefficient (`λ = 0`) integral formula. -/
theorem integral_inv_star_sq_smul_unitCircleMeasure_extDisk [CompleteSpace E]
    {F : ℂ → E} (hF : IsInExtDiskHardy F) :
    ∫ z, ((star z) ^ 2)⁻¹ • F z ∂unitCircleMeasure = extDiskMarkov2 F := by
  have hae : (fun z : ℂ ↦ ((star (star z)) ^ 2)⁻¹ • F (star z)) =ᵐ[unitCircleMeasure]
      fun z ↦ (star z) ^ 2 • extDiskInvFlip F (extDiskValAtInfty F) z := by
    filter_upwards [ae_star_eq_inv_unitCircleMeasure,
      extDiskInvFlip_ae_eq F (extDiskValAtInfty F)] with z hst hGz
    rw [star_star, hGz, hst, inv_pow]
  rw [← integral_comp_star_unitCircleMeasure, integral_congr_ae hae,
    integral_star_sq_smul_unitCircleMeasure_disk hF.isInUnitDiskHardy_invFlip]; rfl

/-- Asymptotic limit characterization of the first Markov coefficient:
`z • (F z - extDiskValAtInfty F) → extDiskMarkov1 F` as `‖z‖ → ∞`. -/
theorem tendsto_smul_sub_extDiskValAtInfty_eq_extDiskMarkov1 {F : ℂ → E}
    (hF : IsInExtDiskHardy F) :
    Tendsto (fun z : ℂ ↦ z • (F z - extDiskValAtInfty F))
      (comap norm atTop) (𝓝 (extDiskMarkov1 F)) := by
  let G := extDiskInvFlip F (extDiskValAtInfty F)
  have hGd : DifferentiableAt ℂ G 0 :=
    hF.isInUnitDiskHardy_invFlip.differentiableOn.differentiableAt
      (isOpen_openUnitDisk.mem_nhds (by rw [mem_openUnitDisk_iff]; norm_num))
  have hsl : Tendsto (fun w : ℂ ↦ w⁻¹ • (G w - G 0)) (𝓝[≠] 0) (𝓝 (deriv G 0)) :=
    (hasDerivAt_iff_tendsto_slope.mp hGd.hasDerivAt).congr fun w ↦ by
      simp [slope_def_module, sub_zero]
  refine (hsl.comp tendsto_inv_comap_norm_atTop).congr'
    (mem_comap.mpr ⟨Ioi 0, Ioi_mem_atTop 0, fun z hz ↦ ?_⟩)
  simp [G, Function.comp_apply, inv_ne_zero (norm_ne_zero_iff.mp (mem_Ioi.mp hz).ne')]

end ExteriorHardy

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma not_continuousAt_inv_sub (c : ℂ) : ¬ ContinuousAt (fun z : ℂ ↦ (z - c)⁻¹) c := by
  intro hcont
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp
    (hcont.norm.eventually (Iio_mem_nhds (by simp : ‖(c - c)⁻¹‖ < 1)))
  set d : ℝ := min (r / 2) (1 / 2); have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hlt := hr (y := c + (d : ℂ)) (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg hd.le]
    exact (min_le_left _ _).trans_lt (by linarith))
  rw [add_sub_cancel_left, norm_inv, norm_real, Real.norm_of_nonneg hd.le] at hlt
  linarith [(one_lt_inv₀ hd).mpr (lt_of_le_of_lt (min_le_right _ _) (by norm_num))]

private lemma tendsto_one_add_inv_sub_half :
    Tendsto (fun z : ℂ ↦ 1 + (z - (1 / 2 : ℂ))⁻¹) (comap norm atTop) (𝓝 1) := by
  have h := (isInExtDiskHardyZero_inv_sub (μ := (1 / 2 : ℂ)) (by norm_num)).tendsto_zero
  simpa using tendsto_const_nhds.add h

theorem isInUnitDiskHardy_const_one : IsInUnitDiskHardy (fun _ : ℂ ↦ (1 : ℂ)) :=
  isInUnitDiskHardy_const 1

theorem isInExtDiskHardy_const_one : IsInExtDiskHardy (fun _ : ℂ ↦ (1 : ℂ)) :=
  isInExtDiskHardy_const 1

theorem not_isInExtDiskHardyZero_const_one : ¬ IsInExtDiskHardyZero (fun _ : ℂ ↦ (1 : ℂ)) :=
  fun ⟨_, h0⟩ ↦ one_ne_zero ((extDiskValAtInfty_eq_of_tendsto tendsto_const_nhds).symm.trans h0)

theorem not_isInExtDiskHardy_id : ¬ IsInExtDiskHardy (id : ℂ → ℂ) := by
  rintro ⟨v, hv, _⟩
  have h1 := hv.norm.eventually (Iio_mem_nhds (lt_add_one ‖v‖))
  have h2 : ∀ᶠ z : ℂ in comap norm atTop, ‖v‖ + 1 ≤ ‖z‖ :=
    mem_comap.mpr ⟨Ici (‖v‖ + 1), Ici_mem_atTop _, fun _ h ↦ h⟩
  have : (comap (norm : ℂ → ℝ) atTop).NeBot := neBot_comap_norm_atTop
  obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists; simp only [id_eq] at hz1; linarith

theorem isInExtDiskHardyZero_inv : IsInExtDiskHardyZero (fun z : ℂ ↦ z⁻¹) := by
  simpa using isInExtDiskHardyZero_inv_sub (μ := (0 : ℂ)) (by norm_num)

theorem not_isInUnitDiskHardy_inv : ¬ IsInUnitDiskHardy (fun z : ℂ ↦ z⁻¹) := fun h ↦
  not_continuousAt_inv_sub 0 (by simpa only [sub_zero] using (h.differentiableOn.differentiableAt
    (isOpen_openUnitDisk.mem_nhds (by rw [mem_openUnitDisk_iff]; norm_num))).continuousAt)

theorem isInExtDiskHardy_one_add_inv_sub_half :
    IsInExtDiskHardy (fun z : ℂ ↦ 1 + (z - (1 / 2 : ℂ))⁻¹) :=
  (isInExtDiskHardy_const 1).add (isInExtDiskHardyZero_inv_sub (μ := (1 / 2 : ℂ)) (by norm_num)).1

theorem not_isInExtDiskHardyZero_one_add_inv_sub_half :
    ¬ IsInExtDiskHardyZero (fun z : ℂ ↦ 1 + (z - (1 / 2 : ℂ))⁻¹) := fun ⟨_, h0⟩ ↦
  one_ne_zero ((extDiskValAtInfty_eq_of_tendsto tendsto_one_add_inv_sub_half).symm.trans h0)

/-- The first Markov coefficient of `F(z) = 1 + (z - 1 / 2)⁻¹` equals `1`. -/
theorem extDiskMarkov1_one_add_inv_sub_half :
    extDiskMarkov1 (fun z : ℂ ↦ 1 + (z - (1 / 2 : ℂ))⁻¹) = 1 := by
  have h1 := tendsto_smul_sub_extDiskValAtInfty_eq_extDiskMarkov1
    isInExtDiskHardy_one_add_inv_sub_half
  rw [extDiskValAtInfty_eq_of_tendsto tendsto_one_add_inv_sub_half] at h1
  have hinv : Tendsto (fun z : ℂ ↦ (1 - (1 / 2 : ℂ) * z⁻¹)⁻¹) (comap norm atTop) (𝓝 1) := by
    have h0 : Tendsto (fun z : ℂ ↦ 1 - (1 / 2 : ℂ) * z⁻¹) (comap norm atTop) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_inv_comap_norm_atTop.mono_right
        nhdsWithin_le_nhds).const_mul (1 / 2 : ℂ))
    simpa using h0.inv₀ one_ne_zero
  have h2 : Tendsto (fun z : ℂ ↦ z • (1 + (z - (1 / 2 : ℂ))⁻¹ - 1)) (comap norm atTop) (𝓝 1) :=
    hinv.congr' (mem_comap.mpr ⟨Ioi 1, Ioi_mem_atTop 1, fun z hz ↦ by
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [mem_Ioi.mp hz])
      have hd : 1 - (1 / 2 : ℂ) * z⁻¹ = (z - (1 / 2 : ℂ)) * z⁻¹ := by field_simp [hz0]
      change (1 - (1 / 2 : ℂ) * z⁻¹)⁻¹ = z • (1 + (z - (1 / 2 : ℂ))⁻¹ - 1)
      rw [hd, mul_inv, inv_inv, smul_eq_mul, add_sub_cancel_left, mul_comm]⟩)
  have : (comap (norm : ℂ → ℝ) atTop).NeBot := neBot_comap_norm_atTop
  exact tendsto_nhds_unique h1 h2

theorem isInUnitDiskHardy_inv_sub_two : IsInUnitDiskHardy (fun z : ℂ ↦ (z - 2)⁻¹) :=
  isInUnitDiskHardy_inv_sub (by norm_num)

theorem not_isInExtDiskHardy_inv_sub_two : ¬ IsInExtDiskHardy (fun z : ℂ ↦ (z - 2)⁻¹) := fun h ↦
  not_continuousAt_inv_sub 2 (h.differentiableOn.differentiableAt
    (isOpen_extUnitDisk.mem_nhds (by simp : (1 : ℝ) < ‖(2 : ℂ)‖))).continuousAt

/-- Sign check witnesses verifying interior, exterior, and Markov kernel signs. -/
theorem integral_inv_star_sub_two_const_one :
    ∫ z : ℂ, (star (z - 2))⁻¹ * (1 : ℂ) ∂unitCircleMeasure = -(1 / 2 : ℂ) := by
  simpa [smul_eq_mul] using integral_inv_star_sub_smul_unitCircleMeasure_disk
    isInUnitDiskHardy_const_one (p := (2 : ℂ)) (by norm_num)

theorem integral_inv_star_sub_two_id :
    ∫ z : ℂ, (star (z - 2))⁻¹ * z ∂unitCircleMeasure = -(1 / 4 : ℂ) := by
  simpa [smul_eq_mul] using (by rw [integral_inv_star_sub_smul_unitCircleMeasure_disk
    isInUnitDiskHardy_id (p := (2 : ℂ)) (by norm_num)]; norm_num :
    ∫ z : ℂ, (star (z - 2))⁻¹ • id z ∂unitCircleMeasure = -(1 / 4 : ℂ))

theorem integral_inv_star_sub_sq_two_id :
    ∫ z : ℂ, ((star (z - 2)) ^ 2)⁻¹ * z ∂unitCircleMeasure = (1 / 4 : ℂ) := by
  simpa [smul_eq_mul] using (by rw [integral_inv_star_sub_sq_smul_unitCircleMeasure_disk
    isInUnitDiskHardy_id (p := (2 : ℂ)) (by norm_num)]; simp; norm_num :
    ∫ z : ℂ, ((star (z - 2)) ^ 2)⁻¹ • id z ∂unitCircleMeasure = (1 / 4 : ℂ))

theorem integral_inv_star_sub_half_inv :
    ∫ z : ℂ, (star (z - (1 / 2 : ℂ)))⁻¹ * z⁻¹ ∂unitCircleMeasure = 1 := by
  simpa [smul_eq_mul] using integral_inv_star_sub_smul_unitCircleMeasure_extDiskZero
    isInExtDiskHardyZero_inv (μ := (1 / 2 : ℂ)) (by norm_num) (by norm_num)

theorem integral_inv_star_inv : ∫ z : ℂ, (star z)⁻¹ * z⁻¹ ∂unitCircleMeasure = 1 := by
  have hm : extDiskMarkov1 (fun z : ℂ ↦ z⁻¹) = 1 := by
    rw [extDiskMarkov1_def, isInExtDiskHardyZero_inv.2,
      show extDiskInvFlip (fun z : ℂ ↦ z⁻¹) 0 = id by
        ext w; classical by_cases hw : w = 0 <;> simp [hw]]
    exact deriv_id 0
  simpa [smul_eq_mul, hm] using
    integral_inv_star_smul_unitCircleMeasure_extDisk isInExtDiskHardyZero_inv.1

end Witnesses

end Complex
