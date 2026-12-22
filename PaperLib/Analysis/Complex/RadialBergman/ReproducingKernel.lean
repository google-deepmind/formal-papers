/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.RadialBergman.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Radial Measure Bergman Spaces, RKHS Characterization, and Kernel Series

Develops the measure-theoretic and reproducing-kernel theory of radial weighted Bergman spaces
$L_a^2(\omega)$ on the open unit disc `Metric.ball (0 : ℂ) 1` induced by finite Borel measures
`ω` on `[0, 1)`:

1. **Radial disc measure** (`Complex.radialDiskMeasure`): pushes forward
   `(ω.restrict (Ico 0 1)).withDensity (fun r ↦ ENNReal.ofReal r)`
   crossed with `π⁻¹ • volume.restrict (Ioc 0 (2π))` along `(r, θ) ↦ circleMap 0 r θ`, yielding
   finiteness, concentration on `Metric.ball (0 : ℂ) 1`, Tonelli and Bochner polar-coordinate
   `circleAverage` Fubini identities, agreement with `Complex.diskAreaMeasure` for `ω = volume`
   and with `diskAreaMeasure.withDensity` for radial densities, and exact radial orthogonality of
   monomials.
2. **RKHS characterization** (`Complex.isBergmanRKHS_radialDiskMeasure_iff`):
   for any finite Borel measure `ω` on `[0, 1)`,
   `Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω)` holds iff `0 < ω (Set.Ico r 1)` for every
   `r ∈ Set.Ioo 0 1` (sufficiency via Cauchy's integral formula and circle-average Jensen;
   necessity via monomial test functions `z ↦ z^n`).
3. **Kernel power-series expansion** (`Complex.hasSum_measureBergmanKernel_radialDiskMeasure`):
   when `∀ r ∈ Ioo 0 1, 0 < ω (Ico r 1)`,
   `measureBergmanKernel (radialDiskMeasure ω) z w` expands as
   `∑' n, (2 * ∫ r in Ico 0 1, r ^ (2 * n + 1) ∂ω)⁻¹ * (z * star w) ^ n` on
   `Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1`, with specialization to radial densities
   `σ : ℂ → ℝ` via `Complex.isBergmanRKHS_of_radial_withDensity` and
   `Complex.hasSum_measureBergmanKernel_radial_withDensity`.

## Main declarations

* `Complex.radialDiskMeasure`, `Complex.radialDiskMeasure_def`,
  `Complex.radialDiskMeasure_zero`, `Complex.radialDiskMeasure_compl_ball`,
  `Complex.isFiniteMeasure_radialDiskMeasure`, `Complex.lintegral_radialDiskMeasure`,
  `Complex.integrableOn_circleAverage_radialDiskMeasure`,
  `Complex.integral_radialDiskMeasure_eq_integral_circleAverage`,
  `Complex.integral_radialDiskMeasure_eq_integral_circleAverage_real`,
  `Complex.radialDiskMeasure_withDensity_eq`, `Complex.radialDiskMeasure_volume`,
  `Complex.integral_star_pow_mul_pow_radialDiskMeasure`.
* `Complex.norm_eval_sq_le_of_radialDiskMeasure`,
  `Complex.isBergmanRKHS_of_radialDiskMeasure`,
  `Complex.isBergmanRKHS_radialDiskMeasure_iff`.
* `Complex.hasSum_measureBergmanKernel_radialDiskMeasure`,
  `Complex.measureBergmanKernel_radialDiskMeasure_eq_tsum`,
  `Complex.isBergmanRKHS_of_radial_withDensity`,
  `Complex.hasSum_measureBergmanKernel_radial_withDensity`.

## References

* Yuerang Li, Zipeng Wang, *On the converse of the Shimorin--Peláez--Rättyä--Wick theorem*,
  arXiv:2604.10464 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### 1. Radial disc measure `ω ⊗ m` and polar-coordinate Fubini -/

section RadialMeasure

/-- The radial weighted area measure `ω ⊗ m` on the open unit disc `Metric.ball (0 : ℂ) 1`
associated to a Borel measure `ω` on `[0, 1)`, defined by
`d(ω ⊗ m)(r e^{iθ}) = r dω(r) dθ / π`. -/
def radialDiskMeasure (ω : Measure ℝ) : Measure ℂ :=
  (((ω.restrict (Ico (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal r)).prod
    (ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))).map
    fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2

/-- Definitional expansion of `Complex.radialDiskMeasure`. -/
theorem radialDiskMeasure_def (ω : Measure ℝ) :
    radialDiskMeasure ω =
      (((ω.restrict (Ico (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal r)).prod
        (ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))).map
        fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2 :=
  rfl

/-- `Complex.radialDiskMeasure 0 = 0`. -/
@[simp, grind =]
theorem radialDiskMeasure_zero : radialDiskMeasure 0 = 0 := by
  simp [radialDiskMeasure_def]

private lemma isFiniteMeasure_withDensity_radial (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))] :
    IsFiniteMeasure ((ω.restrict (Ico (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal r)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ r in Ico (0 : ℝ) 1, ENNReal.ofReal r ∂ω
      ≤ ∫⁻ _r in Ico (0 : ℝ) 1, (1 : ℝ≥0∞) ∂ω := by
        refine setLIntegral_mono' measurableSet_Ico fun r hr ↦ ?_
        simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.2.le
    _ = ω (Ico (0 : ℝ) 1) := by simp
    _ < ⊤ := by
        have h := measure_lt_top (ω.restrict (Ico (0 : ℝ) 1)) (Ico (0 : ℝ) 1)
        simpa [Measure.restrict_apply measurableSet_Ico] using h

private lemma isFiniteMeasure_haarCircle :
    IsFiniteMeasure
      (ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
  refine ⟨?_⟩
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Whenever `ω.restrict (Ico 0 1)` is finite, `Complex.radialDiskMeasure ω` is a finite
measure. -/
instance isFiniteMeasure_radialDiskMeasure (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))] :
    IsFiniteMeasure (radialDiskMeasure ω) := by
  have _h1 := isFiniteMeasure_withDensity_radial ω
  have _h2 := isFiniteMeasure_haarCircle
  rw [radialDiskMeasure_def]
  exact Measure.isFiniteMeasure_map _ _

/-- `Complex.radialDiskMeasure ω` assigns zero measure to `(Metric.ball (0 : ℂ) 1)ᶜ`. -/
theorem radialDiskMeasure_compl_ball (ω : Measure ℝ) :
    radialDiskMeasure ω (ball (0 : ℂ) 1)ᶜ = 0 := by
  let ωr := (ω.restrict (Ico (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal r)
  let m := ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hcont : Continuous fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2 := Real.circleMap.continuous
  rw [radialDiskMeasure_def, Measure.map_apply hcont.measurable isOpen_ball.measurableSet.compl]
  have hsub : (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) ⁻¹' (ball (0 : ℂ) 1)ᶜ ⊆
      (Ico (0 : ℝ) 1)ᶜ ×ˢ (univ : Set ℝ) := by
    rintro ⟨r, θ⟩ hp
    refine ⟨fun hr ↦ hp ?_, mem_univ θ⟩
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr.1]
    exact hr.2
  refine measure_mono_null hsub ?_
  have hnull : ωr (Ico (0 : ℝ) 1)ᶜ = 0 := by
    simp [ωr, withDensity_apply, Measure.restrict_restrict measurableSet_Ico.compl]
  have _hm : IsFiniteMeasure m := isFiniteMeasure_haarCircle
  rw [Measure.prod_apply (measurableSet_Ico.compl.prod MeasurableSet.univ)]
  have hsec : ∀ r : ℝ,
      m (Prod.mk r ⁻¹' ((Ico (0 : ℝ) 1)ᶜ ×ˢ (univ : Set ℝ))) =
        (Ico (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ m univ) r := fun r ↦ by
    by_cases hr : r ∈ (Ico (0 : ℝ) 1)ᶜ
    · rw [indicator_of_mem hr]; congr 1; ext θ
      simp only [mem_preimage, mem_prod, mem_univ, and_true]
      exact iff_of_true hr trivial
    · rw [indicator_of_notMem hr]
      have he : Prod.mk r ⁻¹' ((Ico (0 : ℝ) 1)ᶜ ×ˢ (univ : Set ℝ)) = ∅ := by
        ext θ
        simp only [mem_preimage, mem_prod, mem_univ, and_true, mem_empty_iff_false, iff_false]
        exact hr
      rw [he, measure_empty]
  rw [lintegral_congr hsec, lintegral_indicator measurableSet_Ico.compl, lintegral_const,
    Measure.restrict_apply_univ, hnull, mul_zero]

private lemma ae_mem_ball_radialDiskMeasure (ω : Measure ℝ) :
    ∀ᵐ z ∂(radialDiskMeasure ω), z ∈ ball (0 : ℂ) 1 :=
  ae_iff.mpr (by simpa [compl_def] using radialDiskMeasure_compl_ball ω)

private lemma measurable_circleMap_prod : Measurable fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2 :=
  Real.circleMap.continuous.measurable

private lemma lintegral_radialDiskMeasure_aux (ω : Measure ℝ)
    (hωr : IsFiniteMeasure ((ω.restrict (Ico (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal r)))
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(radialDiskMeasure ω) =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ r in Ico (0 : ℝ) 1,
          ENNReal.ofReal r * (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 r θ)) ∂ω := by
  have _h1 := hωr
  have _h2 := isFiniteMeasure_haarCircle
  let ωr := (ω.restrict (Ico (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal r)
  let m := ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hcomp : Measurable fun p : ℝ × ℝ ↦ g (circleMap 0 p.1 p.2) :=
    hg.comp measurable_circleMap_prod
  rw [radialDiskMeasure_def, lintegral_map hg measurable_circleMap_prod]
  change ∫⁻ p, g (circleMap 0 p.1 p.2) ∂(ωr.prod m) = _
  rw [lintegral_prod _ hcomp.aemeasurable]
  have hm_eq : ∀ r : ℝ,
      ∫⁻ θ, g (circleMap 0 r θ) ∂m =
        ENNReal.ofReal Real.pi⁻¹ *
          ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 r θ) := fun r ↦ by
    dsimp only [m]
    rw [lintegral_smul_measure, smul_eq_mul]
  simp_rw [hm_eq]
  rw [lintegral_const_mul' (ENNReal.ofReal Real.pi⁻¹) _ ENNReal.ofReal_ne_top]
  refine congrArg (ENNReal.ofReal Real.pi⁻¹ * ·) ?_
  have hcirc_meas : Measurable fun r : ℝ ↦
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 r θ) :=
    hcomp.lintegral_prod_right'
  dsimp only [ωr]
  rw [lintegral_withDensity_eq_lintegral_mul (ω.restrict (Ico (0 : ℝ) 1))
    ENNReal.measurable_ofReal hcirc_meas]
  rfl

/-- Tonelli/Lebesgue integration formula for `Complex.radialDiskMeasure ω`. -/
theorem lintegral_radialDiskMeasure (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))] {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(radialDiskMeasure ω) =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ r in Ico (0 : ℝ) 1,
          ENNReal.ofReal r * (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 r θ)) ∂ω :=
  lintegral_radialDiskMeasure_aux ω (isFiniteMeasure_withDensity_radial ω) hg

/-- If `g : ℂ → ℝ` is integrable against `Complex.radialDiskMeasure ω`, then its weighted radial
`circleAverage` `r ↦ 2 * r * Real.circleAverage g 0 r` is integrable on `Ico 0 1` against `ω`. -/
theorem integrableOn_circleAverage_radialDiskMeasure (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))] {g : ℂ → ℝ}
    (hg : Integrable g (radialDiskMeasure ω)) :
    IntegrableOn (fun r : ℝ ↦ 2 * r * Real.circleAverage g 0 r) (Ico (0 : ℝ) 1) ω := by
  have _h1 := isFiniteMeasure_withDensity_radial ω
  have _h2 := isFiniteMeasure_haarCircle
  let ωr := (ω.restrict (Ico (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal r)
  let m := ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hg_map : Integrable (fun p : ℝ × ℝ ↦ g (circleMap 0 p.1 p.2)) (ωr.prod m) :=
    (integrable_map_measure hg.aestronglyMeasurable
      measurable_circleMap_prod.aemeasurable).mp hg
  have hprod_int : Integrable (fun r : ℝ ↦ ∫ θ, g (circleMap 0 r θ) ∂m) ωr :=
    hg_map.integral_prod_left
  have hm_eq : ∀ r : ℝ,
      ∫ θ, g (circleMap 0 r θ) ∂m = 2 * Real.circleAverage g 0 r := fun r ↦ by
    dsimp only [m]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
      Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul,
      smul_eq_mul]
    field_simp [Real.pi_pos.ne']
  have h2_int : Integrable (fun r : ℝ ↦ 2 * Real.circleAverage g 0 r) ωr :=
    hprod_int.congr (Eventually.of_forall hm_eq)
  rw [IntegrableOn]
  have hwd := (integrable_withDensity_iff ENNReal.measurable_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp h2_int
  refine hwd.congr ((ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hr.1]
  ring

/-- Polar-coordinate `circleAverage` Fubini formula for `Complex.radialDiskMeasure ω`
(vector-valued form). -/
theorem integral_radialDiskMeasure_eq_integral_circleAverage (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℂ → E} (hg : Integrable g (radialDiskMeasure ω)) :
    ∫ z, g z ∂(radialDiskMeasure ω) =
      ∫ r in Ico (0 : ℝ) 1, (2 * r) • Real.circleAverage g 0 r ∂ω := by
  have _h1 := isFiniteMeasure_withDensity_radial ω
  have _h2 := isFiniteMeasure_haarCircle
  let ωr := (ω.restrict (Ico (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal r)
  let m := ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hg_map : Integrable (fun p : ℝ × ℝ ↦ g (circleMap 0 p.1 p.2)) (ωr.prod m) :=
    (integrable_map_measure hg.aestronglyMeasurable
      measurable_circleMap_prod.aemeasurable).mp hg
  rw [radialDiskMeasure_def, integral_map measurable_circleMap_prod.aemeasurable
    hg.aestronglyMeasurable]
  change ∫ p, g (circleMap 0 p.1 p.2) ∂(ωr.prod m) = _
  rw [integral_prod _ hg_map]
  have hm_eq : ∀ r : ℝ,
      ∫ θ, g (circleMap 0 r θ) ∂m = (2 : ℝ) • Real.circleAverage g 0 r := fun r ↦ by
    dsimp only [m]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
      Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_smul]
    congr 1
    field_simp [Real.pi_pos.ne']
  simp_rw [hm_eq]
  dsimp only [ωr]
  rw [integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ico fun r hr ↦ ?_
  rw [ENNReal.toReal_ofReal hr.1, smul_smul, mul_comm r 2]

/-- Polar-coordinate `circleAverage` Fubini formula for real-valued functions against
`Complex.radialDiskMeasure ω`. -/
theorem integral_radialDiskMeasure_eq_integral_circleAverage_real (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))] {g : ℂ → ℝ}
    (hg : Integrable g (radialDiskMeasure ω)) :
    ∫ z, g z ∂(radialDiskMeasure ω) =
      ∫ r in Ico (0 : ℝ) 1, 2 * r * Real.circleAverage g 0 r ∂ω := by
  simpa [smul_eq_mul] using integral_radialDiskMeasure_eq_integral_circleAverage ω hg

private lemma lintegral_Ioc_two_pi_eq_Ioo_neg_pi_pi (f : ℝ → ℝ≥0∞)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), f θ) = ∫⁻ θ in Ioo (-Real.pi) Real.pi, f θ := by
  have h1 : Ioc (0 : ℝ) (2 * Real.pi) = Ioc 0 Real.pi ∪ Ioc Real.pi (2 * Real.pi) :=
    (Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
  have hd1 : Disjoint (Ioc (0 : ℝ) Real.pi) (Ioc Real.pi (2 * Real.pi)) := by
    rw [Set.disjoint_left]; intro θ h₁ h₂; linarith [h₁.2, h₂.1]
  have h2 : Ioo (-Real.pi) Real.pi = Ioo (-Real.pi) 0 ∪ Ico 0 Real.pi :=
    (Ioo_union_Ico_eq_Ioo (by linarith [Real.pi_pos]) Real.pi_pos.le).symm
  have hd2 : Disjoint (Ioo (-Real.pi) 0) (Ico (0 : ℝ) Real.pi) := by
    rw [Set.disjoint_left]; intro θ h₁ h₂; linarith [h₁.2, h₂.1]
  rw [h1, lintegral_union measurableSet_Ioc hd1, h2, lintegral_union measurableSet_Ico hd2]
  have hleft : (∫⁻ θ in Ioc (0 : ℝ) Real.pi, f θ) = ∫⁻ θ in Ico (0 : ℝ) Real.pi, f θ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
  have hright : (∫⁻ θ in Ioc Real.pi (2 * Real.pi), f θ) = ∫⁻ θ in Ioo (-Real.pi) 0, f θ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self _ (2 * Real.pi)]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Ioc (-Real.pi) 0
    · have hθ' : θ + 2 * Real.pi ∈ Ioc Real.pi (2 * Real.pi) :=
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [indicator_of_mem hθ', indicator_of_mem hθ, hf_per θ]
    · have hθ' : ¬ (θ + 2 * Real.pi ∈ Ioc Real.pi (2 * Real.pi)) := fun h ↦
        hθ ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [indicator_of_notMem hθ', indicator_of_notMem hθ]
  rw [hleft, hright, add_comm]

private lemma withDensity_Ioo_restrict_Ico_eq (σInd : ℝ → ℝ≥0∞) :
    ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity σInd).restrict (Ico (0 : ℝ) 1) =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity σInd := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  change ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity σInd) (Ico (0 : ℝ) 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ico.compl]
  have hnull : (volume.restrict (Ioo (0 : ℝ) 1)) (Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ico.compl]
    have hinter : (Ico (0 : ℝ) 1)ᶜ ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext r
      simp only [mem_inter_iff, mem_compl_iff, mem_Ico, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      exact h1 ⟨h2.1.le, h2.2⟩
    rw [hinter, measure_empty]
  simp [Measure.restrict_eq_zero.mpr hnull]

/-- For a radial nonnegative Borel function `σ : ℂ → ℝ` on `Metric.ball (0 : ℂ) 1` with
`IntegrableOn (fun r ↦ r * σ (r : ℂ)) (Ioo 0 1) volume`, the radial measure
`radialDiskMeasure ((volume.restrict (Ioo 0 1)).withDensity (fun r ↦ ENNReal.ofReal (σ (r : ℂ))))`
coincides with `Complex.diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (σ z))`. -/
theorem radialDiskMeasure_withDensity_eq {σ : ℂ → ℝ}
    (hnonneg : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ σ z)
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, σ z = σ (‖z‖ : ℂ))
    (hmeas : Measurable ((ball (0 : ℂ) 1).indicator σ))
    (hint : IntegrableOn (fun r : ℝ ↦ r * σ (r : ℂ)) (Ioo (0 : ℝ) 1) volume) :
    radialDiskMeasure
        ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal (σ (r : ℂ)))) =
      diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (σ z)) := by
  let σInd : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (((ball (0 : ℂ) 1).indicator σ) (r : ℂ))
  have hσInd_meas : Measurable σInd :=
    ENNReal.measurable_ofReal.comp (hmeas.comp Complex.continuous_ofReal.measurable)
  have hω_congr :
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal (σ (r : ℂ))) =
        (volume.restrict (Ioo (0 : ℝ) 1)).withDensity σInd := by
    refine withDensity_congr_ae ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
    have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
    simp only [σInd, indicator_of_mem hr_mem]
  let ω₀ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity σInd
  let ωr := (ω₀.restrict (Ico (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal r)
  have hω₀_eq : ω₀.restrict (Ico (0 : ℝ) 1) = ω₀ := withDensity_Ioo_restrict_Ico_eq σInd
  have hωr_fin : IsFiniteMeasure ωr := by
    refine ⟨?_⟩
    dsimp only [ωr]
    rw [hω₀_eq]
    dsimp only [ω₀]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_withDensity_eq_lintegral_mul _ hσInd_meas ENNReal.measurable_ofReal]
    have hlin : ∫⁻ r in Ioo (0 : ℝ) 1, σInd r * ENNReal.ofReal r ∂volume ≤
        ∫⁻ r in Ioo (0 : ℝ) 1, ‖r * σ (r : ℂ)‖ₑ ∂volume := by
      refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
      have hmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
      dsimp only [σInd]
      rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul (hnonneg _ hmem),
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hr.1.le (hnonneg _ hmem)), mul_comm]
    exact hlin.trans_lt hint.2
  rw [hω_congr]
  ext s hs
  rw [← lintegral_indicator_one hs,
    lintegral_radialDiskMeasure_aux ω₀ hωr_fin (measurable_one.indicator hs),
    withDensity_apply _ hs]
  have hdens_eq : (∫⁻ z in s, ENNReal.ofReal (σ z) ∂diskAreaMeasure) =
      ∫⁻ z, s.indicator (fun w ↦ ENNReal.ofReal ((ball (0 : ℂ) 1).indicator σ w)) z
        ∂diskAreaMeasure := by
    rw [← lintegral_indicator hs]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    by_cases hzs : z ∈ s
    · rw [indicator_of_mem hzs, indicator_of_mem hzs, indicator_of_mem hz]
    · rw [indicator_of_notMem hzs, indicator_of_notMem hzs]
  have hmeas_ind : Measurable
      (s.indicator (fun w ↦ ENNReal.ofReal ((ball (0 : ℂ) 1).indicator σ w))) :=
    (ENNReal.measurable_ofReal.comp hmeas).indicator hs
  rw [hdens_eq, lintegral_diskAreaMeasure_eq_polar _ hmeas_ind]
  refine congrArg (ENNReal.ofReal Real.pi⁻¹ * ·) ?_
  rw [hω₀_eq]
  dsimp only [ω₀]
  have hcirc_meas : Measurable fun r : ℝ ↦ ENNReal.ofReal r *
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), s.indicator 1 (circleMap 0 r θ) := by
    refine ENNReal.measurable_ofReal.mul ?_
    have hcomp_s : Measurable (Function.uncurry fun r θ : ℝ ↦
        s.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 r θ)) :=
      (measurable_one.indicator hs).comp measurable_circleMap_prod
    exact hcomp_s.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hσInd_meas hcirc_meas]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hmem_r : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
  have hper_s : Function.Periodic (fun θ : ℝ ↦ s.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 r θ))
      (2 * Real.pi) := fun θ ↦ by dsimp only; rw [periodic_circleMap]
  have hper_w : (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        s.indicator (fun w ↦ ENNReal.ofReal ((ball (0 : ℂ) 1).indicator σ w))
          (circleMap 0 r θ)) =
      σInd r * ∫⁻ θ in Ioo (-Real.pi) Real.pi, s.indicator 1 (circleMap 0 r θ) := by
    rw [← lintegral_const_mul' (σInd r) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
    have hmem_c : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hnorm]; exact hr.2
    by_cases hcs : circleMap 0 r θ ∈ s
    · simp only [σInd, indicator_of_mem hcs, indicator_of_mem hmem_c, indicator_of_mem hmem_r,
        Pi.one_apply, mul_one, hrad _ hmem_c, hnorm]
    · simp [indicator_of_notMem hcs]
  rw [Pi.mul_apply, hper_w, lintegral_Ioc_two_pi_eq_Ioo_neg_pi_pi _ hper_s, ← mul_assoc,
    mul_comm (σInd r) (ENNReal.ofReal r), mul_assoc]

/-- For Lebesgue measure `volume`, `Complex.radialDiskMeasure volume = Complex.diskAreaMeasure`. -/
theorem radialDiskMeasure_volume : radialDiskMeasure volume = diskAreaMeasure := by
  have h1 : (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun r ↦ ENNReal.ofReal ((fun _ : ℂ ↦ (1 : ℝ)) (r : ℂ))) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
    simp
  have h2 : radialDiskMeasure (volume.restrict (Ioo (0 : ℝ) 1)) = radialDiskMeasure volume := by
    have hres : (volume.restrict (Ioo (0 : ℝ) 1)).restrict (Ico (0 : ℝ) 1) =
        volume.restrict (Ico (0 : ℝ) 1) := by
      rw [Measure.restrict_restrict measurableSet_Ico, inter_eq_right.mpr Ioo_subset_Ico_self,
        Measure.restrict_congr_set Ioo_ae_eq_Ico]
    simp only [radialDiskMeasure_def, hres]
  have hint1 : IntegrableOn (fun r : ℝ ↦ r * (1 : ℝ)) (Ioo (0 : ℝ) 1) volume :=
    ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have h3 := radialDiskMeasure_withDensity_eq (σ := fun _ : ℂ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl)
    (measurable_const.indicator isOpen_ball.measurableSet) hint1
  rw [h1, h2] at h3
  rw [h3]
  simp

/-- Radial orthogonality of monomials in `Complex.radialDiskMeasure ω`: for any finite Borel
measure `ω` on `[0, 1)`,
`∫ z : ℂ, star (z ^ m) * z ^ n ∂(radialDiskMeasure ω) =`
`if m = n then ((2 * ∫ r in Ico 0 1, r ^ (2 * n + 1) ∂ω : ℝ) : ℂ) else 0`. -/
theorem integral_star_pow_mul_pow_radialDiskMeasure (ω : Measure ℝ)
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))] (m n : ℕ) :
    ∫ z : ℂ, star (z ^ m) * z ^ n ∂(radialDiskMeasure ω) =
      if m = n then ((2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂ω : ℝ) : ℂ) else 0 := by
  have hint : Integrable (fun z : ℂ ↦ star (z ^ m) * z ^ n) (radialDiskMeasure ω) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun z : ℂ ↦
      star (z ^ m) * z ^ n).aestronglyMeasurable ?_
    filter_upwards [ae_mem_ball_radialDiskMeasure ω] with z hz
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    rw [norm_mul, norm_star, norm_pow, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n)
      (pow_le_one₀ (norm_nonneg z) hz1) |>.trans (pow_le_one₀ (norm_nonneg z) hz1)
  rw [integral_radialDiskMeasure_eq_integral_circleAverage ω hint]
  have havg : ∀ r ∈ Ico (0 : ℝ) 1,
      (2 * r) • Real.circleAverage (fun z : ℂ ↦ star (z ^ m) * z ^ n) 0 r =
        if m = n then ((2 * r ^ (2 * n + 1) : ℝ) : ℂ) else 0 := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp only [mul_zero, zero_smul]
      split_ifs <;> simp
    · have hcirc : Real.circleAverage (fun z : ℂ ↦ star (z ^ m) * z ^ n) 0 r =
          if m = n then ((r ^ (2 * n) : ℝ) : ℂ) else 0 := by
        rw [Real.circleAverage_def]
        have hpt : ∀ θ : ℝ,
            star (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ n =
              ((r ^ (m + n) : ℝ) : ℂ) *
                Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I)) := fun θ ↦ by
          have hexp : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
            rw [Complex.star_def, ← Complex.exp_conj]; simp
          have hsr : star (r : ℂ) = (r : ℂ) := by simp
          simp only [circleMap, zero_add, mul_pow, star_mul', star_pow, hsr, hexp]
          rw [← exp_natCast_mul, ← exp_natCast_mul]
          rw [show ((r : ℂ) ^ m * Complex.exp (m * -(θ * Complex.I))) *
                ((r : ℂ) ^ n * Complex.exp (n * (θ * Complex.I))) =
              ((r : ℂ) ^ m * (r : ℂ) ^ n) *
                (Complex.exp (m * -(θ * Complex.I)) * Complex.exp (n * (θ * Complex.I))) by ring,
            ← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]
          congr 2; push_cast; ring
        simp_rw [hpt, intervalIntegral.integral_const_mul]
        split_ifs with hmn
        · subst hmn
          simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
            sub_zero, Complex.real_smul, ← two_mul]
          push_cast; field_simp [Real.two_pi_pos.ne']
        · have hnm_int : ((n : ℤ) - (m : ℤ) : ℤ) ≠ 0 :=
            sub_ne_zero.mpr (by exact_mod_cast Ne.symm hmn)
          have hnm : ((n : ℤ) - (m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hnm_int
          have hne : ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I ≠ 0 :=
            mul_ne_zero hnm Complex.I_ne_zero
          have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I)) = 0 := by
            have heq : (fun θ : ℝ ↦ Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I))) =
                (fun θ : ℝ ↦ Complex.exp ((((n : ℤ) - (m : ℤ) : ℂ) * Complex.I) * θ)) := by
              funext θ; congr 1; ring
            rw [heq, integral_exp_mul_complex hne]
            have hper : Complex.exp
                (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
              rw [show ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
                (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
                Complex.exp_int_mul_two_pi_mul_I]
            rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
          rw [hint0, mul_zero, smul_zero]
      rw [hcirc]
      split_ifs with hmn
      · rw [Complex.real_smul]
        push_cast; ring
      · simp
  rw [setIntegral_congr_fun measurableSet_Ico havg]
  split_ifs with hmn
  · have hcongr : EqOn (fun r : ℝ ↦ ((2 * r ^ (2 * n + 1) : ℝ) : ℂ))
        (fun r : ℝ ↦ Complex.ofRealCLM (2 * r ^ (2 * n + 1))) (Ico (0 : ℝ) 1) := fun _ _ ↦ rfl
    have hint_real : IntegrableOn (fun r : ℝ ↦ 2 * r ^ (2 * n + 1)) (Ico (0 : ℝ) 1) ω := by
      refine (integrable_const (2 : ℝ)).mono'
        (continuous_const.mul (continuous_pow (2 * n + 1))).aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (pow_nonneg hr.1 _))]
      exact mul_le_of_le_one_right zero_le_two (pow_le_one₀ hr.1 hr.2.le)
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      Complex.ofRealCLM.integral_comp_comm hint_real, integral_const_mul]
    simp
  · simp

end RadialMeasure

/-! ### 2. RKHS characterization for radial measures -/

section RKHSCharacterization

private lemma circleAverage_norm_sq_ge_of_holomorphic {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {R ρ : ℝ} (hR0 : 0 ≤ R) (hRρ : R < ρ)
    (hρ1 : ρ < 1) {z : ℂ} (hz : ‖z‖ ≤ R) :
    (ρ - R) ^ 2 * ‖f z‖ ^ 2 ≤ Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ := by
  have hρ_pos : 0 < ρ := hR0.trans_lt hRρ
  have hdiff_cl : DiffContOnCl ℂ f (ball (0 : ℂ) ρ) :=
    ⟨hf.mono (ball_subset_ball hρ1.le),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ1))⟩
  have hz_ball : z ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr (hz.trans_lt hRρ)
  have hcauchy := hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz_ball
  have hnorm_eq : ‖f z‖ = (2 * Real.pi)⁻¹ *
      ‖∮ ζ in C(0, ρ), (ζ - z)⁻¹ • f ζ‖ := by
    rw [← hcauchy, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hle_int : ‖∮ ζ in C(0, ρ), (ζ - z)⁻¹ • f ζ‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (ρ / (ρ - R)) * ‖f (circleMap 0 ρ θ)‖ := by
    rw [circleIntegral]
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
      (intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ fun θ _ ↦ ?_)
    · have hcont : Continuous fun θ : ℝ ↦
          ‖deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - z)⁻¹ • f (circleMap 0 ρ θ))‖ := by
        have hderiv : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ = circleMap 0 ρ θ * Complex.I := fun θ ↦ by
          simp [(hasDerivAt_circleMap 0 ρ θ).deriv]
        simp_rw [hderiv]
        refine Continuous.norm ?_
        have hinv : Continuous fun θ : ℝ ↦ (circleMap 0 ρ θ - z)⁻¹ :=
          ((continuous_circleMap 0 ρ).sub continuous_const).inv₀ fun θ ↦ by
            change circleMap 0 ρ θ - z ≠ 0
            rw [sub_ne_zero]
            intro h0
            have hnorm : ‖circleMap 0 ρ θ‖ = ‖z‖ := congrArg norm h0
            rw [norm_circleMap_zero, abs_of_pos hρ_pos] at hnorm
            linarith
        have hfc : Continuous fun θ : ℝ ↦ f (circleMap 0 ρ θ) :=
          hf.continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun θ ↦ by
            rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]; exact hρ1
        exact ((continuous_circleMap 0 ρ).mul continuous_const).smul (hinv.smul hfc)
      exact hcont.intervalIntegrable 0 (2 * Real.pi)
    · have hcont : Continuous fun θ : ℝ ↦ (ρ / (ρ - R)) * ‖f (circleMap 0 ρ θ)‖ := by
        refine continuous_const.mul (Continuous.norm ?_)
        exact hf.continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun θ ↦ by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]; exact hρ1
      exact hcont.intervalIntegrable 0 (2 * Real.pi)
    · have hderiv : deriv (circleMap 0 ρ) θ = circleMap 0 ρ θ * Complex.I := by
        simp [(hasDerivAt_circleMap 0 ρ θ).deriv]
      have hden_ge : ρ - R ≤ ‖circleMap 0 ρ θ - z‖ := by
        have htri := norm_sub_norm_le (circleMap 0 ρ θ) z
        rw [norm_circleMap_zero, abs_of_pos hρ_pos] at htri
        linarith
      have hinv_le : ‖circleMap 0 ρ θ - z‖⁻¹ ≤ (ρ - R)⁻¹ :=
        inv_anti₀ (sub_pos.mpr hRρ) hden_ge
      rw [hderiv, norm_smul, norm_smul, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
        abs_of_pos hρ_pos, norm_inv, ← mul_assoc, div_eq_mul_inv]
      gcongr
  have havg1 : ‖f z‖ ≤ (ρ / (ρ - R)) * Real.circleAverage (fun w ↦ ‖f w‖) 0 ρ := by
    rw [hnorm_eq]
    calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, ρ), (ζ - z)⁻¹ • f ζ‖
        ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (ρ / (ρ - R)) * ‖f (circleMap 0 ρ θ)‖ :=
          mul_le_mul_of_nonneg_left hle_int (by positivity)
      _ = (ρ / (ρ - R)) * Real.circleAverage (fun w ↦ ‖f w‖) 0 ρ := by
          rw [intervalIntegral.integral_const_mul, Real.circleAverage_def, smul_eq_mul]
          ring
  let μ : Measure ℝ := ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))
  have _hμ_prob : IsProbabilityMeasure μ := ⟨by
    change (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))) univ = 1
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
      inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]⟩
  have hf_cont : Continuous fun θ : ℝ ↦ f (circleMap 0 ρ θ) :=
    hf.continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]; exact hρ1
  have hf_int1 : Integrable (fun θ : ℝ ↦ ‖f (circleMap 0 ρ θ)‖) μ :=
    ((hf_cont.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
  have hf_int2 : Integrable (fun θ : ℝ ↦ ‖f (circleMap 0 ρ θ)‖ ^ (2 : ℝ)) μ :=
    (((hf_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).congr (Eventually.of_forall fun θ ↦ by simp) |>.smul_measure
      ENNReal.ofReal_ne_top
  have : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  have hjensen := DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := 2)
    (μ := μ) (g := fun θ : ℝ ↦ f (circleMap 0 ρ θ)) hf_int1 hf_int2
  have hint_eq1 : ∫ θ, ‖f (circleMap 0 ρ θ)‖ ∂μ = Real.circleAverage (fun w ↦ ‖f w‖) 0 ρ := by
    dsimp only [μ]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.two_pi_pos.le),
      Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
  have hint_eq2 : ∫ θ, ‖f (circleMap 0 ρ θ)‖ ^ (2 : ℝ) ∂μ =
      Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ := by
    dsimp only [μ]
    simp_rw [Real.rpow_two]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.two_pi_pos.le),
      Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
  rw [hint_eq1, hint_eq2, Real.rpow_two] at hjensen
  have hsq : ‖f z‖ ^ 2 ≤ ((ρ / (ρ - R)) * Real.circleAverage (fun w ↦ ‖f w‖) 0 ρ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) havg1 2
  have hρ_le_one : ρ / (ρ - R) ≤ (ρ - R)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hRρ).le) hρ1.le
  calc (ρ - R) ^ 2 * ‖f z‖ ^ 2
      ≤ (ρ - R) ^ 2 * ((ρ / (ρ - R)) ^ 2 * Real.circleAverage (fun w ↦ ‖f w‖) 0 ρ ^ 2) := by
        gcongr; rw [mul_pow] at hsq; exact hsq
    _ ≤ (ρ - R) ^ 2 * (((ρ - R)⁻¹) ^ 2 * Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ) := by
        gcongr
    _ = ((ρ - R) * (ρ - R)⁻¹) ^ 2 * Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ := by ring
    _ = Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ := by
        rw [mul_inv_cancel₀ (sub_pos.mpr hRρ).ne', one_pow, one_mul]

/-- Uniform compact evaluation bound in $L^2(\omega \otimes m)$ for any finite Borel measure `ω`
on `[0, 1)` satisfying `∀ r ∈ Ioo 0 1, 0 < ω (Ico r 1)`. -/
theorem norm_eval_sq_le_of_radialDiskMeasure {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1))
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : ℂ → ℂ⦄, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      MemLp f 2 (radialDiskMeasure ω) → ∀ z ∈ K,
        ‖f z‖ ^ 2 ≤ C * ∫ w, ‖f w‖ ^ 2 ∂(radialDiskMeasure ω) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ _ _ _ hz ↦ hz.elim⟩
  · obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    let R : ℝ := ‖z₀‖
    have hR0 : 0 ≤ R := norm_nonneg z₀
    have hR1 : R < 1 := mem_ball_zero_iff.mp (hKsub hz₀K)
    let r₀ : ℝ := (1 + R) / 2
    have hRr₀ : R < r₀ := by dsimp [r₀]; linarith
    have hr₀0 : 0 < r₀ := hR0.trans_lt hRr₀
    have hr₀1 : r₀ < 1 := by dsimp [r₀]; linarith
    have hω_r₀ : 0 < (ω.restrict (Ico (0 : ℝ) 1)).real (Ico r₀ 1) := by
      have hinter : Ico r₀ 1 ∩ Ico (0 : ℝ) 1 = Ico r₀ 1 :=
        inter_eq_left.mpr (Ico_subset_Ico_left hr₀0.le)
      have hne : (ω.restrict (Ico (0 : ℝ) 1)) (Ico r₀ 1) ≠ 0 := by
        simpa [Measure.restrict_apply measurableSet_Ico, hinter] using (hpos r₀ ⟨hr₀0, hr₀1⟩).ne'
      exact ENNReal.toReal_pos hne (measure_lt_top (ω.restrict (Ico (0 : ℝ) 1)) _).ne
    let c₀ : ℝ := 2 * r₀ * (r₀ - R) ^ 2 * (ω.restrict (Ico (0 : ℝ) 1)).real (Ico r₀ 1)
    have hc₀_pos : 0 < c₀ := by
      dsimp only [c₀]
      exact mul_pos (mul_pos (mul_pos zero_lt_two hr₀0) (sq_pos_of_pos (sub_pos.mpr hRr₀))) hω_r₀
    refine ⟨c₀⁻¹, inv_nonneg.mpr hc₀_pos.le, fun f hf hm z hz ↦ ?_⟩
    have hzR : ‖z‖ ≤ R := hz₀_max hz
    have hfn_int : Integrable (fun w : ℂ ↦ ‖f w‖ ^ 2) (radialDiskMeasure ω) := by
      simpa using hm.integrable_norm_rpow (by norm_num) (by norm_num)
    have hrad_int := integrableOn_circleAverage_radialDiskMeasure ω hfn_int
    have hrad_eq := integral_radialDiskMeasure_eq_integral_circleAverage_real ω hfn_int
    have hpt_le : ∀ ρ ∈ Ico r₀ 1,
        (2 * r₀ * (r₀ - R) ^ 2 * ‖f z‖ ^ 2) ≤
          2 * ρ * Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ := fun ρ hρ ↦ by
      have hRρ : R < ρ := hRr₀.trans_le hρ.1
      have hρ0 : 0 ≤ ρ := hr₀0.le.trans hρ.1
      have hcirc := circleAverage_norm_sq_ge_of_holomorphic hf hR0 hRρ hρ.2 hzR
      have hsub_ge : r₀ - R ≤ ρ - R := sub_le_sub_right hρ.1 R
      have hsq_le : (r₀ - R) ^ 2 ≤ (ρ - R) ^ 2 :=
        pow_le_pow_left₀ (sub_pos.mpr hRr₀).le hsub_ge 2
      calc 2 * r₀ * (r₀ - R) ^ 2 * ‖f z‖ ^ 2
          ≤ 2 * ρ * (r₀ - R) ^ 2 * ‖f z‖ ^ 2 := by gcongr; exact hρ.1
        _ = 2 * ρ * ((r₀ - R) ^ 2 * ‖f z‖ ^ 2) := by ring
        _ ≤ 2 * ρ * ((ρ - R) ^ 2 * ‖f z‖ ^ 2) := by gcongr
        _ ≤ 2 * ρ * Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ := by gcongr
    have hset_le : ∫ _ρ in Ico r₀ 1, (2 * r₀ * (r₀ - R) ^ 2 * ‖f z‖ ^ 2) ∂ω ≤
        ∫ ρ in Ico r₀ 1, 2 * ρ * Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ ∂ω := by
      have hint_const : IntegrableOn (fun _ρ : ℝ ↦ 2 * r₀ * (r₀ - R) ^ 2 * ‖f z‖ ^ 2)
          (Ico r₀ 1) ω := by
        have hsub : Ico r₀ 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_left hr₀0.le
        have hlt : ω (Ico r₀ 1) < ⊤ := by
          have := measure_lt_top (ω.restrict (Ico (0 : ℝ) 1)) (Ico r₀ 1)
          simpa [Measure.restrict_apply measurableSet_Ico,
            inter_eq_left.mpr hsub] using this
        exact integrableOn_const hlt.ne
      exact setIntegral_mono_on hint_const
        (hrad_int.mono_set (Ico_subset_Ico_left hr₀0.le)) measurableSet_Ico hpt_le
    have hsub_le : ∫ ρ in Ico r₀ 1, 2 * ρ * Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ ∂ω ≤
        ∫ ρ in Ico (0 : ℝ) 1, 2 * ρ * Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ ∂ω := by
      refine setIntegral_mono_set hrad_int ?_ (Eventually.of_forall (Ico_subset_Ico_left hr₀0.le))
      refine (ae_restrict_mem measurableSet_Ico).mono fun ρ hρ ↦ ?_
      have hnn_avg : 0 ≤ Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ :=
        Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _
      exact mul_nonneg (mul_nonneg zero_le_two hρ.1) hnn_avg
    have hconst_eq : ∫ _ρ in Ico r₀ 1, (2 * r₀ * (r₀ - R) ^ 2 * ‖f z‖ ^ 2) ∂ω =
        c₀ * ‖f z‖ ^ 2 := by
      have hinter : Ico r₀ 1 ∩ Ico (0 : ℝ) 1 = Ico r₀ 1 :=
        inter_eq_left.mpr (Ico_subset_Ico_left hr₀0.le)
      rw [setIntegral_const, smul_eq_mul, measureReal_def,
        show ω (Ico r₀ 1) = (ω.restrict (Ico (0 : ℝ) 1)) (Ico r₀ 1) by
          rw [Measure.restrict_apply measurableSet_Ico, hinter]]
      dsimp only [c₀, measureReal_def]
      ring
    have hmain : c₀ * ‖f z‖ ^ 2 ≤ ∫ w, ‖f w‖ ^ 2 ∂(radialDiskMeasure ω) := by
      calc c₀ * ‖f z‖ ^ 2
          = ∫ _ρ in Ico r₀ 1, (2 * r₀ * (r₀ - R) ^ 2 * ‖f z‖ ^ 2) ∂ω := hconst_eq.symm
        _ ≤ ∫ ρ in Ico r₀ 1, 2 * ρ * Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ ∂ω := hset_le
        _ ≤ ∫ ρ in Ico (0 : ℝ) 1, 2 * ρ * Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) 0 ρ ∂ω :=
            hsub_le
        _ = ∫ w, ‖f w‖ ^ 2 ∂(radialDiskMeasure ω) := hrad_eq.symm
    calc ‖f z‖ ^ 2
        = c₀⁻¹ * (c₀ * ‖f z‖ ^ 2) := by field_simp [hc₀_pos.ne']
      _ ≤ c₀⁻¹ * ∫ w, ‖f w‖ ^ 2 ∂(radialDiskMeasure ω) :=
          mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hc₀_pos.le)

/-- Sufficiency of positive radial tails for the Bergman RKHS property: if `ω` is finite on
`[0, 1)` and `ω ([r, 1)) > 0` for every `0 < r < 1`, then
`Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω)`. -/
theorem isBergmanRKHS_of_radialDiskMeasure {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1)) :
    IsBergmanRKHS (radialDiskMeasure ω) := by
  refine IsBergmanRKHS.of_compact_eval_bound (radialDiskMeasure_compl_ball ω) inferInstance
    (fun f hf hae z hz ↦ ?_) (fun K hK hKsub ↦ norm_eval_sq_le_of_radialDiskMeasure hpos hK hKsub)
  have hm : MemLp f 2 (radialDiskMeasure ω) :=
    (MemLp.zero (μ := radialDiskMeasure ω) (p := 2)).ae_eq (hae.mono fun w hw ↦ hw.symm)
  obtain ⟨C, _, hC⟩ := norm_eval_sq_le_of_radialDiskMeasure hpos isCompact_singleton
    (singleton_subset_iff.mpr hz)
  have hbd := hC hf hm z (mem_singleton z)
  have hint0 : ∫ w, ‖f w‖ ^ 2 ∂(radialDiskMeasure ω) = 0 := by
    have hae0 : (fun w : ℂ ↦ ‖f w‖ ^ 2) =ᵐ[radialDiskMeasure ω] fun _ ↦ (0 : ℝ) :=
      hae.mono fun w hw ↦ by simp [hw]
    rw [integral_congr_ae hae0, integral_zero]
  rw [hint0, mul_zero] at hbd
  have hnorm0 : ‖f z‖ = 0 := by
    have hle : ‖f z‖ ^ 2 ≤ 0 := hbd
    have hge : 0 ≤ ‖f z‖ ^ 2 := sq_nonneg _
    exact sq_eq_zero_iff.mp (le_antisymm hle hge)
  exact norm_eq_zero.mp hnorm0

/-- **RKHS characterization for radial weights**: for any finite Borel measure `ω` on `[0, 1)`,
`Complex.IsBergmanRKHS (Complex.radialDiskMeasure ω)` holds iff
`∀ r ∈ Ioo 0 1, 0 < ω (Ico r 1)`. -/
theorem isBergmanRKHS_radialDiskMeasure_iff {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))] :
    IsBergmanRKHS (radialDiskMeasure ω) ↔ ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1) := by
  constructor
  · intro hrkhs r hr
    by_contra! hle
    have h0 : ω (Ico r 1) = 0 := le_antisymm hle bot_le
    let z₀ : ℂ := (((1 + r) / 2 : ℝ) : ℂ)
    have hz₀_val : (1 + r) / 2 < 1 := by linarith [hr.2]
    have hz₀_pos : 0 < (1 + r) / 2 := by linarith [hr.1]
    have hz₀_mem : z₀ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hz₀_pos.le]; exact hz₀_val
    obtain ⟨C, _, hC⟩ := IsBergmanRKHS.exists_eval_bound (μ := radialDiskMeasure ω) z₀ hz₀_mem
    let M : ℝ := (ω.restrict (Ico (0 : ℝ) 1)).real (Ico (0 : ℝ) r)
    have hres_0r : ∀ n : ℕ,
        ∫ t in Ico (0 : ℝ) 1, t ^ (2 * n + 1) ∂ω ≤ r ^ (2 * n) * M := fun n ↦ by
      have hdisj : Disjoint (Ico (0 : ℝ) r) (Ico r 1) := by
        rw [Set.disjoint_left]; intro t ht1 ht2; linarith [ht1.2, ht2.1]
      have hunion : Ico (0 : ℝ) r ∪ Ico r 1 = Ico (0 : ℝ) 1 := Ico_union_Ico_eq_Ico hr.1.le hr.2.le
      have hint_pow : IntegrableOn (fun t : ℝ ↦ t ^ (2 * n + 1)) (Ico (0 : ℝ) 1) ω := by
        refine (integrable_const (1 : ℝ)).mono'
          (continuous_pow (2 * n + 1)).aestronglyMeasurable ?_
        refine (ae_restrict_mem measurableSet_Ico).mono fun t ht ↦ ?_
        rw [Real.norm_of_nonneg (pow_nonneg ht.1 _)]
        exact pow_le_one₀ ht.1 ht.2.le
      rw [← hunion, setIntegral_union hdisj measurableSet_Ico
        (hint_pow.mono_set (Ico_subset_Ico_right hr.2.le))
        (hint_pow.mono_set (Ico_subset_Ico_left hr.1.le))]
      have hzero_hi : ∫ t in Ico r 1, t ^ (2 * n + 1) ∂ω = 0 := by
        have hres : ω.restrict (Ico r 1) = 0 := Measure.restrict_eq_zero.mpr h0
        simp [hres]
      rw [hzero_hi, add_zero]
      have hle_lo : ∫ t in Ico (0 : ℝ) r, t ^ (2 * n + 1) ∂ω ≤
          ∫ _t in Ico (0 : ℝ) r, r ^ (2 * n) ∂ω := by
        refine setIntegral_mono_on (hint_pow.mono_set (Ico_subset_Ico_right hr.2.le))
          (integrableOn_const (by
            have hlt : ω (Ico (0 : ℝ) r) < ⊤ := by
              have h := measure_lt_top (ω.restrict (Ico (0 : ℝ) 1)) (Ico (0 : ℝ) r)
              simpa [Measure.restrict_apply measurableSet_Ico,
                inter_eq_left.mpr (Ico_subset_Ico_right hr.2.le)] using h
            exact hlt.ne)) measurableSet_Ico fun t ht ↦ ?_
        rw [pow_succ]
        calc t ^ (2 * n) * t
            ≤ r ^ (2 * n) * 1 :=
              mul_le_mul (pow_le_pow_left₀ ht.1 ht.2.le (2 * n)) (ht.2.le.trans hr.2.le)
                ht.1 (pow_nonneg hr.1.le _)
          _ = r ^ (2 * n) := mul_one _
      have hinter : Ico (0 : ℝ) r ∩ Ico (0 : ℝ) 1 = Ico (0 : ℝ) r :=
        inter_eq_left.mpr (Ico_subset_Ico_right hr.2.le)
      refine hle_lo.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def,
        show ω (Ico (0 : ℝ) r) = (ω.restrict (Ico (0 : ℝ) 1)) (Ico (0 : ℝ) r) by
          rw [Measure.restrict_apply measurableSet_Ico, hinter]]
      rfl
    have hcontra : ∀ n : ℕ, ((1 + r) / 2) ^ (2 * n) ≤ 2 * C * M * r ^ (2 * n) := fun n ↦ by
      let fn : ℂ → ℂ := fun z ↦ z ^ n
      have hfn_diff : DifferentiableOn ℂ fn (ball (0 : ℂ) 1) := differentiableOn_pow n
      have hfn_mem : MemLp fn 2 (radialDiskMeasure ω) := by
        refine MemLp.of_bound (continuous_pow n).aestronglyMeasurable 1 ?_
        filter_upwards [ae_mem_ball_radialDiskMeasure ω] with z hz
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
      have hbd := hC hfn_diff hfn_mem
      have hnorm_z0 : ‖fn z₀‖ ^ 2 = ((1 + r) / 2) ^ (2 * n) := by
        dsimp only [fn, z₀]
        rw [norm_pow, Complex.norm_of_nonneg hz₀_pos.le, ← pow_mul, mul_comm n 2]
      have hint_eq : ∫ w : ℂ, ‖fn w‖ ^ 2 ∂(radialDiskMeasure ω) =
          2 * ∫ t in Ico (0 : ℝ) 1, t ^ (2 * n + 1) ∂ω := by
        have hstar : ∀ w : ℂ, ((‖fn w‖ ^ 2 : ℝ) : ℂ) = star (w ^ n) * w ^ n := fun w ↦ by
          dsimp only [fn]
          rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_mul', norm_pow]
          push_cast; ring
        have heq_c : (∫ w : ℂ, ((‖fn w‖ ^ 2 : ℝ) : ℂ) ∂(radialDiskMeasure ω)) =
            ((2 * ∫ t in Ico (0 : ℝ) 1, t ^ (2 * n + 1) ∂ω : ℝ) : ℂ) := by
          simp_rw [hstar]
          simpa using integral_star_pow_mul_pow_radialDiskMeasure ω n n
        have hint_fn : Integrable (fun w : ℂ ↦ ‖fn w‖ ^ 2) (radialDiskMeasure ω) := by
          simpa using hfn_mem.integrable_norm_rpow (by norm_num) (by norm_num)
        have hcomm : (∫ w : ℂ, ((‖fn w‖ ^ 2 : ℝ) : ℂ) ∂(radialDiskMeasure ω)) =
            ((∫ w : ℂ, ‖fn w‖ ^ 2 ∂(radialDiskMeasure ω) : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm hint_fn
        rw [hcomm] at heq_c
        exact Complex.ofReal_injective heq_c
      rw [hnorm_z0, hint_eq] at hbd
      calc ((1 + r) / 2) ^ (2 * n)
          ≤ C * (2 * ∫ t in Ico (0 : ℝ) 1, t ^ (2 * n + 1) ∂ω) := hbd
        _ ≤ C * (2 * (r ^ (2 * n) * M)) := by gcongr; exact hres_0r n
        _ = 2 * C * M * r ^ (2 * n) := by ring
    let q : ℝ := ((1 + r) / 2) / r
    have hq_gt : 1 < q := (one_lt_div hr.1).mpr (by linarith)
    have hq_pow : ∀ n : ℕ, q ^ (2 * n) ≤ 2 * C * M := fun n ↦ by
      have hr2n : 0 < r ^ (2 * n) := pow_pos hr.1 _
      rw [div_pow, div_le_iff₀ hr2n]
      exact hcontra n
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max (2 * C * M) 0 + 1) hq_gt
    have hn' := hq_pow n
    have hmono : q ^ n ≤ q ^ (2 * n) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · exact pow_le_pow_right₀ hq_gt.le (by omega)
    linarith [le_max_left (2 * C * M) 0]
  · exact isBergmanRKHS_of_radialDiskMeasure

end RKHSCharacterization

/-! ### 3. Power-series formula for the Bergman kernel of a radial measure -/

section KernelSeries

/-- **Radial Bergman kernel power series**: if `ω` is a finite Borel measure on `[0, 1)` with
`∀ r ∈ Ioo 0 1, 0 < ω (Ico r 1)`, then for all `z, w ∈ Metric.ball (0 : ℂ) 1`,
`measureBergmanKernel (radialDiskMeasure ω) z w =`
`∑' n : ℕ, ((2 * ∫ r in Ico 0 1, r ^ (2 * n + 1) ∂ω)⁻¹ : ℂ) * (z * star w) ^ n`. -/
theorem hasSum_measureBergmanKernel_radialDiskMeasure {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
        ((2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂ω)⁻¹ : ℂ) * (z * star w) ^ n)
      (measureBergmanKernel (radialDiskMeasure ω) z w) := by
  have _hrkhs : IsBergmanRKHS (radialDiskMeasure ω) := isBergmanRKHS_of_radialDiskMeasure hpos
  let ω₂ : ℕ → ℝ := fun n ↦ ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂ω
  let c : ℕ → ℝ := fun n ↦ (2 * ω₂ n)⁻¹
  have hω₂_lb : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ,
      s * (ω.restrict (Ico (0 : ℝ) 1)).real (Ico s 1) * (s ^ 2) ^ n ≤ ω₂ n := fun s hs n ↦ by
    have hsub : Ico s 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_left hs.1.le
    have hinter : Ico s 1 ∩ Ico (0 : ℝ) 1 = Ico s 1 := inter_eq_left.mpr hsub
    have hint_pow : IntegrableOn (fun r : ℝ ↦ r ^ (2 * n + 1)) (Ico (0 : ℝ) 1) ω := by
      refine (integrable_const (1 : ℝ)).mono'
        (continuous_pow (2 * n + 1)).aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ ?_
      rw [Real.norm_of_nonneg (pow_nonneg hr.1 _)]
      exact pow_le_one₀ hr.1 hr.2.le
    have hmono : ∫ _r in Ico s 1, s ^ (2 * n + 1) ∂ω ≤
        ∫ r in Ico s 1, r ^ (2 * n + 1) ∂ω := by
      refine setIntegral_mono_on (integrableOn_const (by
        have hlt := measure_lt_top (ω.restrict (Ico (0 : ℝ) 1)) (Ico s 1)
        simpa [Measure.restrict_apply measurableSet_Ico, hinter] using hlt.ne))
        (hint_pow.mono_set hsub) measurableSet_Ico fun r hr ↦
          pow_le_pow_left₀ hs.1.le hr.1 _
    have hsub_le : ∫ r in Ico s 1, r ^ (2 * n + 1) ∂ω ≤ ω₂ n :=
      setIntegral_mono_set hint_pow
        ((ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ pow_nonneg hr.1 _)
        (Eventually.of_forall hsub)
    have hconst : ∫ _r in Ico s 1, s ^ (2 * n + 1) ∂ω =
        s * (ω.restrict (Ico (0 : ℝ) 1)).real (Ico s 1) * (s ^ 2) ^ n := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def,
        show ω (Ico s 1) = (ω.restrict (Ico (0 : ℝ) 1)) (Ico s 1) by
          rw [Measure.restrict_apply measurableSet_Ico, hinter], ← measureReal_def]
      rw [pow_add, pow_one, pow_mul]; ring
    exact hconst.symm.trans_le (hmono.trans hsub_le)
  have hω₂_pos : ∀ n : ℕ, 0 < ω₂ n := fun n ↦ by
    have hhalf_pos : 0 < (ω.restrict (Ico (0 : ℝ) 1)).real (Ico (1 / 2 : ℝ) 1) := by
      have hinter : Ico (1 / 2 : ℝ) 1 ∩ Ico (0 : ℝ) 1 = Ico (1 / 2 : ℝ) 1 :=
        inter_eq_left.mpr (Ico_subset_Ico_left (by norm_num))
      have hne : (ω.restrict (Ico (0 : ℝ) 1)) (Ico (1 / 2 : ℝ) 1) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ico, hinter]
        exact (hpos (1 / 2) (by norm_num)).ne'
      exact ENNReal.toReal_pos hne (measure_lt_top (ω.restrict (Ico (0 : ℝ) 1)) _).ne
    have hlb := hω₂_lb (1 / 2) (by norm_num) n
    exact lt_of_lt_of_le (by positivity) hlb
  have hsumm_c : ∀ {R : ℝ}, 0 ≤ R → R < 1 → Summable (fun n : ℕ ↦ |c n| * R ^ n) :=
    fun {R} hR0 hR1 ↦ by
      let q : ℝ := (1 + R) / 2
      have hRq : R < q := by dsimp [q]; linarith
      have hq1 : q < 1 := by dsimp [q]; linarith
      have hq0 : 0 < q := hR0.trans_lt hRq
      let s : ℝ := Real.sqrt q
      have hs0 : 0 < s := Real.sqrt_pos.mpr hq0
      have hs_sq : s ^ 2 = q := Real.sq_sqrt hq0.le
      have hs1 : s < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hq1)
      have hω_s : 0 < (ω.restrict (Ico (0 : ℝ) 1)).real (Ico s 1) := by
        have hinter : Ico s 1 ∩ Ico (0 : ℝ) 1 = Ico s 1 :=
          inter_eq_left.mpr (Ico_subset_Ico_left hs0.le)
        have hne : (ω.restrict (Ico (0 : ℝ) 1)) (Ico s 1) ≠ 0 := by
          rw [Measure.restrict_apply measurableSet_Ico, hinter]
          exact (hpos s ⟨hs0, hs1⟩).ne'
        exact ENNReal.toReal_pos hne (measure_lt_top (ω.restrict (Ico (0 : ℝ) 1)) _).ne
      let M : ℝ := (2 * s * (ω.restrict (Ico (0 : ℝ) 1)).real (Ico s 1))⁻¹
      have hM0 : 0 < M := by positivity
      have hbd : ∀ n : ℕ, |c n| * R ^ n ≤ M * (R / q) ^ n := fun n ↦ by
        have hc0 : 0 < c n := inv_pos.mpr (mul_pos zero_lt_two (hω₂_pos n))
        rw [abs_of_pos hc0]
        have hlb := hω₂_lb s ⟨hs0, hs1⟩ n
        rw [hs_sq] at hlb
        have hc_le : c n ≤ M * (q ^ n)⁻¹ := by
          dsimp only [c, M]
          rw [← mul_inv, mul_assoc 2]
          exact inv_anti₀ (by positivity) (by nlinarith)
        have hdiv_pow : (q ^ n)⁻¹ * R ^ n = (R / q) ^ n := by
          rw [div_pow R q n, div_eq_mul_inv (R ^ n) (q ^ n), mul_comm]
        calc c n * R ^ n
            ≤ (M * (q ^ n)⁻¹) * R ^ n := mul_le_mul_of_nonneg_right hc_le (pow_nonneg hR0 n)
          _ = M * ((q ^ n)⁻¹ * R ^ n) := mul_assoc _ _ _
          _ = M * (R / q) ^ n := by rw [hdiv_pow]
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbd
        ((summable_geometric_of_lt_one (div_nonneg hR0 hq0.le)
          ((div_lt_one hq0).mpr hRq)).mul_left M)
  let k : ℂ → ℂ → ℂ := fun u v ↦ ∑' n : ℕ, (c n : ℂ) * (u * star v) ^ n
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hsumm_w : Summable (fun n : ℕ ↦ |c n| * ‖w‖ ^ n) := hsumm_c (norm_nonneg w) hw_lt
  have hk_summ : ∀ u ∈ ball (0 : ℂ) 1,
      Summable (fun n : ℕ ↦ (c n : ℂ) * (u * star w) ^ n) := fun u hu ↦ by
    have hnorm : Summable (fun n : ℕ ↦ ‖(c n : ℂ) * (u * star w) ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsumm_w
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul, norm_star]
      have hu1 : ‖u‖ ≤ 1 := (mem_ball_zero_iff.mp hu).le
      calc |c n| * (‖u‖ * ‖w‖) ^ n
          ≤ |c n| * (1 * ‖w‖) ^ n := by gcongr
        _ = |c n| * ‖w‖ ^ n := by rw [one_mul]
    exact hnorm.of_norm
  have hk_bd : ∀ u ∈ ball (0 : ℂ) 1, ‖k u w‖ ≤ ∑' n : ℕ, |c n| * ‖w‖ ^ n := fun u hu ↦ by
    refine (norm_tsum_le_tsum_norm (hk_summ u hu).norm).trans ?_
    refine (hk_summ u hu).norm.tsum_le_tsum (fun n ↦ ?_) hsumm_w
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul, norm_star]
    have hu1 : ‖u‖ ≤ 1 := (mem_ball_zero_iff.mp hu).le
    calc |c n| * (‖u‖ * ‖w‖) ^ n
        ≤ |c n| * (1 * ‖w‖) ^ n := by gcongr
      _ = |c n| * ‖w‖ ^ n := by rw [one_mul]
  have hk_diff : DifferentiableOn ℂ (fun u ↦ k u w) (ball (0 : ℂ) 1) := by
    let a : ℕ → ℂ := fun n ↦ (c n : ℂ) * (star w) ^ n
    have hser_r : HasFPowerSeriesOnBall (fun u : ℂ ↦ k u w)
        (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
      refine ⟨?_, zero_lt_one, fun {u} hu ↦ ?_⟩
      · refine FormalMultilinearSeries.le_radius_of_bound _ (∑' n : ℕ, |c n| * ‖w‖ ^ n) fun n ↦ ?_
        rw [FormalMultilinearSeries.ofScalars_norm]
        dsimp only [a]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_star,
          NNReal.coe_one, one_pow, mul_one]
        exact hsumm_w.le_tsum n fun m _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg w) m)
      · rw [zero_add]
        have hu1 : u ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]
          rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hu
          exact_mod_cast hu
        refine (hk_summ u hu1).hasSum.congr_fun fun n ↦ ?_
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        dsimp only [a]
        rw [mul_pow]; ring
    exact fun u hu ↦ (hser_r.analyticAt_of_mem (by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact_mod_cast mem_ball_zero_iff.mp hu)).differentiableAt.differentiableWithinAt
  have hk_meas : AEStronglyMeasurable (fun u ↦ k u w) (radialDiskMeasure ω) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun N u ↦ ∑ n ∈ Finset.range N, (c n : ℂ) * (u * star w) ^ n)
      (fun N ↦ (Finset.measurable_sum (Finset.range N) fun n _ ↦
        measurable_const.mul ((measurable_id.mul measurable_const).pow_const n)
          ).aestronglyMeasurable) ?_
    filter_upwards [ae_mem_ball_radialDiskMeasure ω] with u hu
    exact (hk_summ u hu).hasSum.tendsto_sum_nat
  have hk_mem : MemLp (fun u ↦ k u w) 2 (radialDiskMeasure ω) :=
    MemLp.of_bound hk_meas (∑' n : ℕ, |c n| * ‖w‖ ^ n)
      ((ae_mem_ball_radialDiskMeasure ω).mono fun u hu ↦ hk_bd u hu)
  have hrep : ∀ ⦃f : MeasureBergmanSpace (radialDiskMeasure ω)⦄,
      f w = ∫ u, f u * star (k u w) ∂(radialDiskMeasure ω) := fun f ↦ by
    have hf_int1 : Integrable (f : ℂ → ℂ) (radialDiskMeasure ω) := f.memLp.integrable one_le_two
    let F : ℕ → ℂ → ℂ := fun n u ↦ (c n : ℂ) * w ^ n * ((star u) ^ n * f u)
    have hF_int : ∀ n : ℕ, Integrable (F n) (radialDiskMeasure ω) := fun n ↦ by
      have hbd : ∀ u : ℂ, ‖(star u) ^ n * f u‖ ≤ ‖f u‖ := fun u ↦ by
        by_cases hu : u ∈ ball (0 : ℂ) 1
        · rw [norm_mul, norm_pow, norm_star]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hu).le)
        · simp [f.apply_of_notMem hu]
      have hmeas : AEStronglyMeasurable (fun u ↦ (star u) ^ n * f u) (radialDiskMeasure ω) :=
        ((continuous_star.pow n).aestronglyMeasurable).mul f.memLp.aestronglyMeasurable
      exact (hf_int1.norm.mono' hmeas (Eventually.of_forall hbd)).const_mul _
    have hF_norm_bd : ∀ n : ℕ, ∫ u, ‖F n u‖ ∂(radialDiskMeasure ω) ≤
        (|c n| * ‖w‖ ^ n) * ∫ u, ‖f u‖ ∂(radialDiskMeasure ω) := fun n ↦ by
      have hpt : ∀ u : ℂ, ‖F n u‖ ≤ (|c n| * ‖w‖ ^ n) * ‖f u‖ := fun u ↦ by
        by_cases hu : u ∈ ball (0 : ℂ) 1
        · simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_star]
          have hu1 : ‖u‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hu).le
          calc |c n| * ‖w‖ ^ n * (‖u‖ ^ n * ‖f u‖)
              ≤ |c n| * ‖w‖ ^ n * (1 * ‖f u‖) := by gcongr
            _ = |c n| * ‖w‖ ^ n * ‖f u‖ := by rw [one_mul]
        · simp [F, f.apply_of_notMem hu]
      calc ∫ u, ‖F n u‖ ∂(radialDiskMeasure ω)
          ≤ ∫ u, (|c n| * ‖w‖ ^ n) * ‖f u‖ ∂(radialDiskMeasure ω) :=
            integral_mono (hF_int n).norm (hf_int1.norm.const_mul _) hpt
        _ = (|c n| * ‖w‖ ^ n) * ∫ u, ‖f u‖ ∂(radialDiskMeasure ω) := integral_const_mul _ _
    have hF_sum : Summable (fun n : ℕ ↦ ∫ u, ‖F n u‖ ∂(radialDiskMeasure ω)) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_bd
        (hsumm_w.mul_right _)
    have hswap := (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
    have hstar_k : ∀ u ∈ ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ (c n : ℂ) * (star u * w) ^ n) (star (k u w)) := fun u hu ↦ by
      have hconj := Complex.conjCLE.toContinuousLinearMap.hasSum (hk_summ u hu).hasSum
      refine hconj.congr_fun fun n ↦ ?_
      simp [mul_pow, mul_comm]
    have hsum_ae : (fun u : ℂ ↦ ∑' n : ℕ, F n u) =ᵐ[radialDiskMeasure ω]
        (fun u : ℂ ↦ f u * star (k u w)) := by
      filter_upwards [ae_mem_ball_radialDiskMeasure ω] with u hu
      have hts := ((hstar_k u hu).mul_left (f u)).tsum_eq
      rw [← hts]
      refine tsum_congr fun n ↦ ?_
      dsimp only [F]; rw [mul_pow]; ring
    rw [integral_congr_ae hsum_ae] at hswap
    rw [hswap]
    have hterm : ∀ n : ℕ, ∫ u, F n u ∂(radialDiskMeasure ω) =
        ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * w ^ n := fun n ↦ by
      have hFn : (fun u : ℂ ↦ F n u) =
          fun u ↦ (c n : ℂ) * w ^ n * ((star u) ^ n * f u) := rfl
      rw [hFn, integral_const_mul]
      have hint_st : Integrable (fun u : ℂ ↦ (star u) ^ n * f u) (radialDiskMeasure ω) := by
        have hbd : ∀ u : ℂ, ‖(star u) ^ n * f u‖ ≤ ‖f u‖ := fun u ↦ by
          by_cases hu : u ∈ ball (0 : ℂ) 1
          · rw [norm_mul, norm_pow, norm_star]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hu).le)
          · simp [f.apply_of_notMem hu]
        have hmeas : AEStronglyMeasurable (fun u ↦ (star u) ^ n * f u) (radialDiskMeasure ω) :=
          ((continuous_star.pow n).aestronglyMeasurable).mul f.memLp.aestronglyMeasurable
        exact hf_int1.norm.mono' hmeas (Eventually.of_forall hbd)
      rw [integral_radialDiskMeasure_eq_integral_circleAverage ω hint_st]
      have havg : ∫ r in Ico (0 : ℝ) 1,
          (2 * r) • Real.circleAverage (fun u ↦ (star u) ^ n * f u) 0 r ∂ω =
            ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * ((2 * ω₂ n : ℝ) : ℂ) := by
        have hcongr : EqOn
            (fun r : ℝ ↦ (2 * r) • Real.circleAverage (fun u ↦ (star u) ^ n * f u) 0 r)
            (fun r : ℝ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) *
              ((2 * r ^ (2 * n + 1) : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) := fun r ⟨hr0, hr1⟩ ↦ by
          dsimp only
          rw [circleAverage_star_pow_mul_holomorphic f.differentiableOn hr0 hr1 n,
            Complex.real_smul]
          push_cast; ring
        have hres_ico : ∀ r ∈ Ico (0 : ℝ) 1,
            (2 * r) • Real.circleAverage (fun u ↦ (star u) ^ n * f u) 0 r =
              ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) *
                ((2 * r ^ (2 * n + 1) : ℝ) : ℂ) := fun r hr ↦ by
          rcases eq_or_lt_of_le hr.1 with rfl | hr0
          · simp
          · exact hcongr ⟨hr0, hr.2⟩
        rw [setIntegral_congr_fun measurableSet_Ico hres_ico]
        have hcongr' : EqOn
            (fun r : ℝ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) *
              ((2 * r ^ (2 * n + 1) : ℝ) : ℂ))
            (fun r : ℝ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) *
              Complex.ofRealCLM (2 * r ^ (2 * n + 1))) (Ico (0 : ℝ) 1) := fun _ _ ↦ rfl
        have hint_real : IntegrableOn (fun r : ℝ ↦ 2 * r ^ (2 * n + 1)) (Ico (0 : ℝ) 1) ω := by
          refine (integrable_const (2 : ℝ)).mono'
            (continuous_const.mul (continuous_pow (2 * n + 1))).aestronglyMeasurable ?_
          refine (ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ ?_
          rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (pow_nonneg hr.1 _))]
          exact mul_le_of_le_one_right zero_le_two (pow_le_one₀ hr.1 hr.2.le)
        rw [setIntegral_congr_fun measurableSet_Ico hcongr', integral_const_mul,
          Complex.ofRealCLM.integral_comp_comm hint_real, integral_const_mul]
        rfl
      rw [havg]
      have hω_ne : (ω₂ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hω₂_pos n).ne'
      dsimp only [c]
      push_cast
      field_simp [hω_ne]
    simp_rw [hterm]
    exact ((Complex.hasSum_taylorSeries_on_ball f.differentiableOn hw).congr_fun fun n ↦ by
      simp only [sub_zero, smul_eq_mul]; ring).tsum_eq.symm
  have hberg := measureBergmanKernel_eq_of_mem_of_reproducing (μ := radialDiskMeasure ω) w
    hk_diff hk_mem hrep z hz
  rw [hberg]
  refine (hk_summ z hz).hasSum.congr_fun fun n ↦ ?_
  dsimp only [c, ω₂]
  push_cast
  rfl

/-- Closed `tsum` form of `Complex.hasSum_measureBergmanKernel_radialDiskMeasure`. -/
theorem measureBergmanKernel_radialDiskMeasure_eq_tsum {ω : Measure ℝ}
    [IsFiniteMeasure (ω.restrict (Ico (0 : ℝ) 1))]
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω (Ico r 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    measureBergmanKernel (radialDiskMeasure ω) z w =
      ∑' n : ℕ,
        ((2 * ∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂ω)⁻¹ : ℂ) * (z * star w) ^ n :=
  (hasSum_measureBergmanKernel_radialDiskMeasure hpos hz hw).tsum_eq.symm

private lemma radialWithDensity_fin_pos {σ : ℂ → ℝ}
    (hnonneg : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ σ z)
    (hmeas : Measurable ((ball (0 : ℂ) 1).indicator σ))
    (hint : IntegrableOn (fun r : ℝ ↦ σ (r : ℂ)) (Ioo (0 : ℝ) 1) volume)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < σ (r : ℂ)) :
    let σInd : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (((ball (0 : ℂ) 1).indicator σ) (r : ℂ))
    let ω₀ : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity σInd
    IsFiniteMeasure (ω₀.restrict (Ico (0 : ℝ) 1)) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω₀ (Ico r 1)) ∧
      ω₀ = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal (σ (r : ℂ))) ∧
      IntegrableOn (fun r : ℝ ↦ r * σ (r : ℂ)) (Ioo (0 : ℝ) 1) volume := by
  intro σInd ω₀
  have hσ_meas : Measurable σInd :=
    ENNReal.measurable_ofReal.comp (hmeas.comp Complex.continuous_ofReal.measurable)
  have hω₀_eq : ω₀ =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal (σ (r : ℂ))) := by
    refine withDensity_congr_ae ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
    have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
    simp only [σInd, indicator_of_mem hr_mem]
  have hω₀_fin : IsFiniteMeasure (ω₀.restrict (Ico (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    have hle : ω₀ (Ico (0 : ℝ) 1) ≤ ω₀ univ := measure_mono (subset_univ _)
    have huniv : ω₀ univ < ⊤ := by
      dsimp only [ω₀]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hlin : ∫⁻ r in Ioo (0 : ℝ) 1, σInd r ∂volume =
          ∫⁻ r in Ioo (0 : ℝ) 1, ‖σ (r : ℂ)‖ₑ ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
        dsimp only [σInd]
        rw [indicator_of_mem hmem, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg _ hmem)]
      rw [hlin]
      exact hint.2
    exact hle.trans_lt huniv
  have hω₀_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ω₀ (Ico r 1) := fun r hr ↦ by
    dsimp only [ω₀]
    rw [withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
    have hinter : Ico r 1 ∩ Ioo (0 : ℝ) 1 = Ico r 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ico, mem_Ioo]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr.1.trans_le h.1, h.2⟩⟩
    rw [hinter]
    by_contra! hle
    have h0 : ∫⁻ x in Ico r 1, σInd x ∂volume = 0 := le_antisymm hle bot_le
    have hae := (lintegral_eq_zero_iff hσ_meas).mp h0
    have hmem_pos : ∀ x ∈ Ico r 1, σInd x ≠ 0 := fun x hx ↦ by
      have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans_le hx.1, hx.2⟩
      have hx_mem : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg hx01.1.le]; exact hx01.2
      dsimp only [σInd]
      rw [indicator_of_mem hx_mem]
      exact (ENNReal.ofReal_pos.mpr (hpos x hx01)).ne'
    have hbot : ∀ᵐ x ∂(volume.restrict (Ico r 1)), False :=
      (hae.and (ae_restrict_mem measurableSet_Ico)).mono fun x ⟨h1, h2⟩ ↦ hmem_pos x h2 h1
    have hvol0 : volume (Ico r 1) = 0 := by simpa using (ae_iff.mp hbot)
    have hvol_pos : 0 < volume (Ico r 1) := by simp [Real.volume_Ico, hr.2]
    exact hvol_pos.ne' hvol0
  have hint_r : IntegrableOn (fun r : ℝ ↦ r * σ (r : ℂ)) (Ioo (0 : ℝ) 1) volume := by
    refine hint.norm.mono' (continuous_id.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
    have hmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
    rw [norm_mul, Real.norm_of_nonneg hr.1.le, Real.norm_of_nonneg (hnonneg _ hmem)]
    exact mul_le_of_le_one_left (hnonneg _ hmem) hr.2.le
  exact ⟨hω₀_fin, hω₀_pos, hω₀_eq, hint_r⟩

/-- Specialization of `isBergmanRKHS_of_radialDiskMeasure` to a radial density `σ : ℂ → ℝ` on
`Metric.ball (0 : ℂ) 1`: if `σ` is integrable on `(0, 1)` (`IntegrableOn (fun r ↦ σ r) (Ioo 0 1)`)
and strictly positive on `(0, 1)`, then `diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (σ z))`
satisfies `Complex.IsBergmanRKHS`. -/
theorem isBergmanRKHS_of_radial_withDensity {σ : ℂ → ℝ}
    (hnonneg : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ σ z)
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, σ z = σ (‖z‖ : ℂ))
    (hmeas : Measurable ((ball (0 : ℂ) 1).indicator σ))
    (hint : IntegrableOn (fun r : ℝ ↦ σ (r : ℂ)) (Ioo (0 : ℝ) 1) volume)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < σ (r : ℂ)) :
    IsBergmanRKHS (diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (σ z))) := by
  let σInd : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (((ball (0 : ℂ) 1).indicator σ) (r : ℂ))
  let ω₀ : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity σInd
  obtain ⟨hω₀_fin, hω₀_pos, hω₀_eq, hint_r⟩ := radialWithDensity_fin_pos hnonneg hmeas hint hpos
  rw [← radialDiskMeasure_withDensity_eq hnonneg hrad hmeas hint_r, ← hω₀_eq]
  exact isBergmanRKHS_of_radialDiskMeasure hω₀_pos

/-- Power-series formula for the Bergman reproducing kernel of a radial density
`diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (σ z))`. -/
theorem hasSum_measureBergmanKernel_radial_withDensity {σ : ℂ → ℝ}
    (hnonneg : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ σ z)
    (hrad : ∀ z ∈ ball (0 : ℂ) 1, σ z = σ (‖z‖ : ℂ))
    (hmeas : Measurable ((ball (0 : ℂ) 1).indicator σ))
    (hint : IntegrableOn (fun r : ℝ ↦ σ (r : ℂ)) (Ioo (0 : ℝ) 1) volume)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < σ (r : ℂ))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
        ((2 * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * σ (r : ℂ))⁻¹ : ℂ) * (z * star w) ^ n)
      (measureBergmanKernel (diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (σ z))) z w) := by
  let σInd : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (((ball (0 : ℂ) 1).indicator σ) (r : ℂ))
  have hσ_meas : Measurable σInd :=
    ENNReal.measurable_ofReal.comp (hmeas.comp Complex.continuous_ofReal.measurable)
  let ω₀ : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity σInd
  obtain ⟨hω₀_fin, hω₀_pos, hω₀_eq, hint_r⟩ := radialWithDensity_fin_pos hnonneg hmeas hint hpos
  have hmeas_eq := radialDiskMeasure_withDensity_eq hnonneg hrad hmeas hint_r
  have hsum := hasSum_measureBergmanKernel_radialDiskMeasure hω₀_pos hz hw
  rw [hω₀_eq, hmeas_eq] at hsum
  have hmom : ∀ n : ℕ,
      (∫ r in Ico (0 : ℝ) 1, r ^ (2 * n + 1) ∂ω₀) =
        ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * σ (r : ℂ) := fun n ↦ by
    rw [withDensity_Ioo_restrict_Ico_eq σInd,
      integral_withDensity_eq_integral_toReal_smul hσ_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
    dsimp only [σInd]
    rw [indicator_of_mem hr_mem, ENNReal.toReal_ofReal (hnonneg _ hr_mem), smul_eq_mul, mul_comm]
  refine hsum.congr_fun fun n ↦ ?_
  rw [← hω₀_eq, hmom n]

end KernelSeries

end Complex

end
