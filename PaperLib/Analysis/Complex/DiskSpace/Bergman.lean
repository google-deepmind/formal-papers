/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Bergman Spaces $A^p(\mathbb{D})$ on the Open Unit Disc

Constructs the Bergman spaces `Complex.DiskBergmanSpace p` ($1 \le p < \infty$) on the open unit
disc `Metric.ball (0 : ℂ) 1` with normalized area probability measure `Complex.diskAreaMeasure`,
proves completeness and the sharp interior point-evaluation bound
$|f(z)| \le (1 - |z|^2)^{-2/p} \|f\|_{A^p}$, and establishes monomials, radial orthogonality,
bounded point-evaluation and Taylor coefficient functionals, and the conjugation involution.

## Main declarations

* `Complex.diskAreaMeasure`, `Complex.instIsProbabilityMeasureDiskAreaMeasure`,
  `Complex.integral_diskAreaMeasure_eq_integral_circleAverage`,
  `Complex.integrableOn_radial_circleAverage`,
  `Complex.measurePreserving_star_diskAreaMeasure`,
  `Complex.integral_norm_rpow_mul_norm_deriv_sq_le_of_injOn`,
  `Complex.setIntegral_star_pow_mul_pow_diskAreaMeasure`:
  normalized area probability measure, polar/radial Fubini, conjugation invariance, holomorphic
  change of variables, and radial orthogonality of monomials.
* `Complex.DiskBergmanSpace`, `Complex.DiskBergmanSpace.mkOfDifferentiableOn`,
  `Complex.DiskBergmanSpace.toLp`, `Complex.DiskBergmanSpace.norm_rpow_eq_integral`,
  `Complex.DiskBergmanSpace.instCompleteSpace`, `Complex.DiskBergmanSpace.norm_eval_le`,
  `Complex.DiskBergmanSpace.evalCLM`, `Complex.DiskBergmanSpace.taylorCoeffCLM`,
  `Complex.DiskBergmanSpace.hasSum_taylorCoeffCLM_mul_pow`,
  `Complex.DiskBergmanSpace.ext_of_taylorCoeffCLM_eq`:
  Banach space structure, `Lp` isometry, sharp point evaluation, and Taylor functionals.
* `Complex.DiskBergmanSpace.monomial`, `Complex.DiskBergmanSpace.instNontrivial`,
  `Complex.DiskBergmanSpace.norm_monomial_rpow`, `Complex.DiskBergmanSpace.conjInvolution`:
  monomials, explicit monomial norms, and the conjugate-linear isometric involution.

## References

* Vincent Béhani, *Linear dynamics of an operator associated to the Collatz map*,
  arXiv:2303.03203 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Complex

/-! ### Normalized Area Probability Measure on the Unit Disc -/

section DiskAreaMeasure

/-- The normalized area probability measure $\mathrm{d}A(z) = \pi^{-1}\,\mathrm{d}x\,\mathrm{d}y$
on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
def diskAreaMeasure : Measure ℂ :=
  ENNReal.ofReal Real.pi⁻¹ • volume.restrict (ball (0 : ℂ) 1)

/-- Definitional expansion of `Complex.diskAreaMeasure`. -/
theorem diskAreaMeasure_def :
    diskAreaMeasure = ENNReal.ofReal Real.pi⁻¹ • volume.restrict (ball (0 : ℂ) 1) :=
  rfl

private lemma ofReal_pi_inv_ne_zero : ENNReal.ofReal Real.pi⁻¹ ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'

/-- `Complex.diskAreaMeasure` is a probability measure on `ℂ`. -/
instance instIsProbabilityMeasureDiskAreaMeasure : IsProbabilityMeasure diskAreaMeasure := ⟨by
  rw [diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Complex.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ← NNReal.coe_real_pi]
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le,
    inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one]⟩

/-- `Complex.diskAreaMeasure` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_diskAreaMeasure : ∀ᵐ z ∂diskAreaMeasure, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' isOpen_ball.measurableSet]
  have hcompl : {z : ℂ | ¬ z ∈ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ := by ext z; simp
  rw [hcompl, measure_empty, mul_zero]

/-- Almost every point with respect to `Complex.diskAreaMeasure` satisfies `‖z‖ < 1`. -/
theorem ae_norm_lt_one_diskAreaMeasure : ∀ᵐ z ∂diskAreaMeasure, ‖z‖ < 1 :=
  ae_mem_ball_diskAreaMeasure.mono fun _ hz ↦ mem_ball_zero_iff.mp hz

/-- Any function continuous on `Metric.ball (0 : ℂ) 1` is `AEStronglyMeasurable` with respect to
`Complex.diskAreaMeasure`. -/
theorem aestronglyMeasurable_diskAreaMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable g diskAreaMeasure := by
  rw [diskAreaMeasure_def]
  exact (hg.aestronglyMeasurable isOpen_ball.measurableSet).smul_measure _

/-- Bochner integration against `Complex.diskAreaMeasure` is `π⁻¹` times Lebesgue integration
over `Metric.ball (0 : ℂ) 1`. -/
theorem integral_diskAreaMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) :
    ∫ z, g z ∂diskAreaMeasure = Real.pi⁻¹ • ∫ z in ball (0 : ℂ) 1, g z := by
  rw [diskAreaMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr Real.pi_pos).le]

/-- Set integration against `Complex.diskAreaMeasure` over a measurable set `s`. -/
theorem setIntegral_diskAreaMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℂ} (hs : MeasurableSet s) (g : ℂ → E) :
    ∫ z in s, g z ∂diskAreaMeasure =
      Real.pi⁻¹ • ∫ z in s ∩ ball (0 : ℂ) 1, g z := by
  rw [diskAreaMeasure_def, Measure.restrict_smul, Measure.restrict_restrict hs,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr Real.pi_pos).le]

/-- Integrability with respect to `Complex.diskAreaMeasure` is equivalent to Lebesgue
integrability on `Metric.ball (0 : ℂ) 1`. -/
theorem integrable_diskAreaMeasure_iff {E : Type*} [NormedAddCommGroup E] {g : ℂ → E} :
    Integrable g diskAreaMeasure ↔ IntegrableOn g (ball (0 : ℂ) 1) volume := by
  rw [diskAreaMeasure_def,
    integrable_smul_measure ofReal_pi_inv_ne_zero ENNReal.ofReal_ne_top, IntegrableOn]

/-- `MemLp` with respect to `Complex.diskAreaMeasure` is equivalent to `MemLp` with respect
to Lebesgue measure restricted to `Metric.ball (0 : ℂ) 1`. -/
theorem memLp_diskAreaMeasure_iff {E : Type*} [NormedAddCommGroup E] {g : ℂ → E} {q : ℝ≥0∞} :
    MemLp g q diskAreaMeasure ↔ MemLp g q (volume.restrict (ball (0 : ℂ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  rw [memLp_iff_eLpNorm_of_isFiniteMeasure, memLp_iff_eLpNorm_of_isFiniteMeasure,
    diskAreaMeasure_def, eLpNorm_smul_measure_of_ne_zero ofReal_pi_inv_ne_zero, smul_eq_mul]
  have hpow_ne : (ENNReal.ofReal Real.pi⁻¹) ^ (1 / q).toReal ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos))
      ENNReal.ofReal_ne_top).ne'
  have hpow_lt : (ENNReal.ofReal Real.pi⁻¹) ^ (1 / q).toReal < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨fun hlt ↦ ?_, ENNReal.mul_lt_top hpow_lt⟩
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hpow_ne] at hlt
  exact lt_irrefl ⊤ hlt

private lemma polarCoord_symm_eq_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]

private lemma polarCoord_mem_ball_iff {R : ℝ} {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    Complex.polarCoord.symm p ∈ ball (0 : ℂ) R ↔ p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by
  simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp
  rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
  exact ⟨fun h ↦ ⟨⟨hp.1, h⟩, hp.2⟩, fun h ↦ h.1.2⟩

/-- Tonelli/polar-coordinate formula for Lebesgue integrals against `Complex.diskAreaMeasure`. -/
theorem lintegral_diskAreaMeasure_eq_polar (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂diskAreaMeasure =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ) := by
  rw [diskAreaMeasure_def, lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [← lintegral_indicator isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
  have hset : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (ball (0 : ℂ) 1).indicator g (Complex.polarCoord.symm p) =
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (circleMap 0 p.1 p.2)) p := fun p hp ↦ by
    by_cases hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hmem, indicator_of_mem ((polarCoord_mem_ball_iff hp).mp hmem),
        smul_eq_mul, polarCoord_symm_eq_circleMap]
    · rw [indicator_of_notMem hmem,
        indicator_of_notMem (mt (polarCoord_mem_ball_iff hp).mpr hmem), smul_eq_mul, mul_zero]
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hset,
    setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (circleMap 0 p.1 p.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hg.comp (Real.circleMap.continuous (c := 0)).measurable)
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  dsimp only
  exact lintegral_const_mul (ENNReal.ofReal r) (hg.comp (continuous_circleMap 0 r).measurable)

private lemma setIntegral_Ioo_neg_pi_pi_circleMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℂ → E) (r : ℝ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ) =
      (2 * Real.pi) • Real.circleAverage g 0 r := by
  have hIoo : ∫ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ) =
      ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap 0 r θ)) (2 * Real.pi) :=
    fun θ ↦ congrArg g (periodic_circleMap 0 r θ)
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [hIoo, hshift, Real.circleAverage_def, smul_smul,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]

private lemma integrableOn_polar_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {g : ℂ → E} (hg : IntegrableOn g (ball (0 : ℂ) R) volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (circleMap 0 p.1 p.2))
      (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  have hsub : Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  have hcomp := (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
    (hg.integrable_indicator isOpen_ball.measurableSet)
  have hsrc : IntegrableOn ((ball (0 : ℂ) R).indicator g ∘ Complex.measurableEquivRealProd.symm)
      (polarCoord.symm '' polarCoord.target) volume := by
    rw [polarCoord.symm_image_target_eq_source]; exact hcomp.integrableOn
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn] at hsrc
  refine (hsrc.mono_set hsub).congr_fun (fun p hp ↦ ?_)
    (measurableSet_Ioo.prod measurableSet_Ioo)
  dsimp only [Function.comp_apply]
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1,
    Complex.measurableEquivRealProd_symm_polarCoord_symm_apply,
    indicator_of_mem ((polarCoord_mem_ball_iff (hsub hp)).mpr hp), polarCoord_symm_eq_circleMap]

/-- Polar-coordinate Fubini formula on any ball `Metric.ball (0 : ℂ) R`. -/
theorem setIntegral_ball_eq_integral_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} {g : ℂ → E}
    (hg : IntegrableOn g (ball (0 : ℂ) R) volume) :
    ∫ z in ball (0 : ℂ) R, g z =
      ∫ r in Ioo (0 : ℝ) R, (2 * Real.pi * r) • Real.circleAverage g 0 r := by
  have hsub : Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  rw [← integral_indicator isOpen_ball.measurableSet, ← Complex.integral_comp_polarCoord_symm]
  have hset : ∀ p ∈ polarCoord.target,
      p.1 • (ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p) =
        (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ ↦ p.1 • g (circleMap 0 p.1 p.2)) p := fun p hp ↦ by
    by_cases hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem hmem, indicator_of_mem ((polarCoord_mem_ball_iff hp).mp hmem),
        polarCoord_symm_eq_circleMap]
    · rw [indicator_of_notMem hmem,
        indicator_of_notMem (mt (polarCoord_mem_ball_iff hp).mpr hmem), smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hset,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_right.mpr hsub, Measure.volume_eq_prod,
    setIntegral_prod _ (integrableOn_polar_prod hg)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [integral_smul, setIntegral_Ioo_neg_pi_pi_circleMap, smul_smul, mul_comm r (2 * Real.pi)]

/-- If `g : ℂ → ℝ` is integrable against `Complex.diskAreaMeasure`, then its radial
`circleAverage` weight `ρ ↦ 2 * ρ * Real.circleAverage g 0 ρ` is integrable on `(0, 1)`. -/
theorem integrableOn_radial_circleAverage {g : ℂ → ℝ} (hg : Integrable g diskAreaMeasure) :
    IntegrableOn (fun ρ : ℝ ↦ 2 * ρ * Real.circleAverage g 0 ρ) (Ioo (0 : ℝ) 1) volume := by
  have hprod := integrableOn_polar_prod (integrable_diskAreaMeasure_iff.mp hg)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
  have hpi : IntegrableOn
      (fun ρ : ℝ ↦ Real.pi⁻¹ * ∫ θ in Ioo (-Real.pi) Real.pi, ρ • g (circleMap 0 ρ θ))
      (Ioo (0 : ℝ) 1) volume :=
    hprod.integral_prod_left.const_mul Real.pi⁻¹
  refine hpi.congr_fun (fun ρ _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [integral_smul, setIntegral_Ioo_neg_pi_pi_circleMap, smul_smul, smul_eq_mul]
  field_simp [Real.pi_pos.ne']

/-- Radial `circleAverage` Fubini formula for `Complex.diskAreaMeasure` (vector-valued form). -/
theorem integral_diskAreaMeasure_eq_integral_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℂ → E} (hg : Integrable g diskAreaMeasure) :
    ∫ z, g z ∂diskAreaMeasure =
      ∫ r in Ioo (0 : ℝ) 1, (2 * r) • Real.circleAverage g 0 r := by
  rw [integral_diskAreaMeasure_eq,
    setIntegral_ball_eq_integral_circleAverage (integrable_diskAreaMeasure_iff.mp hg),
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [smul_smul]; congr 1; field_simp [Real.pi_pos.ne']

/-- Radial `circleAverage` Fubini formula for real-valued functions against
`Complex.diskAreaMeasure`. -/
theorem integral_diskAreaMeasure_eq_integral_circleAverage_real {g : ℂ → ℝ}
    (hg : Integrable g diskAreaMeasure) :
    ∫ z, g z ∂diskAreaMeasure =
      ∫ r in Ioo (0 : ℝ) 1, 2 * r * Real.circleAverage g 0 r := by
  simpa [smul_eq_mul] using integral_diskAreaMeasure_eq_integral_circleAverage hg

/-- Radial `circleAverage` Fubini formula on a concentric ball `ball 0 R` (`0 ≤ R ≤ 1`). -/
theorem setIntegral_ball_diskAreaMeasure_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (hR : R ≤ 1) {g : ℂ → E}
    (hg : IntegrableOn g (ball (0 : ℂ) R) volume) :
    ∫ z in ball (0 : ℂ) R, g z ∂diskAreaMeasure =
      ∫ r in Ioo (0 : ℝ) R, (2 * r) • Real.circleAverage g 0 r := by
  rw [setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet,
    inter_eq_left.mpr (ball_subset_ball hR),
    setIntegral_ball_eq_integral_circleAverage hg, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [smul_smul]; congr 1; field_simp [Real.pi_pos.ne']

/-- Complex conjugation `star : ℂ → ℂ` preserves `Complex.diskAreaMeasure`. -/
theorem measurePreserving_star_diskAreaMeasure :
    MeasurePreserving (star : ℂ → ℂ) diskAreaMeasure diskAreaMeasure := by
  have hvol : MeasurePreserving (star : ℂ → ℂ) volume volume := by
    convert Complex.conjLIE.measurePreserving using 1
    ext z; rfl
  have hpre : (star : ℂ → ℂ) ⁻¹' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by ext z; simp
  have hres : MeasurePreserving (star : ℂ → ℂ)
      (volume.restrict (ball (0 : ℂ) 1)) (volume.restrict (ball (0 : ℂ) 1)) := by
    refine ⟨continuous_star.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply continuous_star.measurable hs,
      Measure.restrict_apply (continuous_star.measurable hs), Measure.restrict_apply hs,
      ← hpre, ← preimage_inter]
    have hmp := hvol.measure_preimage
      (hs.inter (isOpen_ball (x := (0 : ℂ)) (ε := 1)).measurableSet).nullMeasurableSet
    simpa only [preimage_inter, hpre] using hmp
  rw [diskAreaMeasure_def]
  exact hres.smul_measure _

/-- Conjugation invariance of integrals against `Complex.diskAreaMeasure`. -/
theorem integral_star_diskAreaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) :
    ∫ z, g (star z) ∂diskAreaMeasure = ∫ z, g z ∂diskAreaMeasure :=
  measurePreserving_star_diskAreaMeasure.integral_comp
    Complex.conjCLE.toHomeomorph.measurableEmbedding g

/-- Injective holomorphic change-of-variables integrability for `Complex.diskAreaMeasure`. -/
theorem integrable_norm_rpow_mul_norm_deriv_sq_of_injOn {φ h : ℂ → ℂ} {p : ℝ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hφ_inj : InjOn φ (ball (0 : ℂ) 1))
    (hh : Integrable (fun w ↦ ‖h w‖ ^ p) diskAreaMeasure) :
    Integrable (fun z ↦ ‖h (φ z)‖ ^ p * ‖deriv φ z‖ ^ 2) diskAreaMeasure := by
  rw [integrable_diskAreaMeasure_iff] at hh ⊢
  have himg := hh.mono_set hφ_maps.image_subset
  rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
    (fun z hz ↦ hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz))
    isOpen_ball.measurableSet hφ_inj] at himg
  exact himg.congr_fun (fun z _ ↦ by simp [smul_eq_mul, mul_comm]) isOpen_ball.measurableSet

/-- Injective holomorphic change-of-variables inequality for `Complex.diskAreaMeasure`:
for any injective holomorphic self-map `φ` of the unit disc,
`∫ z, ‖h (φ z)‖ ^ p * ‖deriv φ z‖ ^ 2 ∂diskAreaMeasure ≤ ∫ w, ‖h w‖ ^ p ∂diskAreaMeasure`. -/
theorem integral_norm_rpow_mul_norm_deriv_sq_le_of_injOn {φ h : ℂ → ℂ} {p : ℝ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hφ_inj : InjOn φ (ball (0 : ℂ) 1))
    (hh : Integrable (fun w ↦ ‖h w‖ ^ p) diskAreaMeasure) :
    ∫ z, ‖h (φ z)‖ ^ p * ‖deriv φ z‖ ^ 2 ∂diskAreaMeasure ≤
      ∫ w, ‖h w‖ ^ p ∂diskAreaMeasure := by
  rw [integral_diskAreaMeasure_eq, integral_diskAreaMeasure_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
  have heq := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
    (fun z hz ↦ hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz))
    isOpen_ball.measurableSet hφ_inj (fun w ↦ ‖h w‖ ^ p)
  have hcomm : ∫ z in ball (0 : ℂ) 1, ‖h (φ z)‖ ^ p * ‖deriv φ z‖ ^ 2 =
      ∫ z in ball (0 : ℂ) 1, ‖deriv φ z‖ ^ 2 • ‖h (φ z)‖ ^ p :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [hcomm, ← heq]
  exact setIntegral_mono_set (integrable_diskAreaMeasure_iff.mp hh)
    (Eventually.of_forall fun w ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Eventually.of_forall hφ_maps.image_subset)

/-- Bijective holomorphic change-of-variables equality for `Complex.diskAreaMeasure`. -/
theorem integral_norm_rpow_mul_norm_deriv_sq_eq_of_bijOn {φ h : ℂ → ℂ} {p : ℝ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_bij : BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∫ z, ‖h (φ z)‖ ^ p * ‖deriv φ z‖ ^ 2 ∂diskAreaMeasure =
      ∫ w, ‖h w‖ ^ p ∂diskAreaMeasure := by
  rw [integral_diskAreaMeasure_eq, integral_diskAreaMeasure_eq, smul_eq_mul, smul_eq_mul]
  congr 1
  have heq := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
    (fun z hz ↦ hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz))
    isOpen_ball.measurableSet hφ_bij.injOn (fun w ↦ ‖h w‖ ^ p)
  rw [hφ_bij.image_eq] at heq
  rw [heq]
  exact setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Radial orthogonality of monomials on any concentric disc `ball (0 : ℂ) r` (`0 ≤ r ≤ 1`):
`∫ z in ball 0 r, star (z ^ m) * z ^ n ∂diskAreaMeasure` equals `r ^ (2 * n + 2) / (n + 1)`
when `m = n` and `0` otherwise. -/
theorem setIntegral_star_pow_mul_pow_diskAreaMeasure {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (m n : ℕ) :
    ∫ z in ball (0 : ℂ) r, star (z ^ m) * z ^ n ∂diskAreaMeasure =
      if m = n then ((r ^ (2 * n + 2) / (n + 1 : ℝ) : ℝ) : ℂ) else 0 := by
  have hcont : Continuous (fun z : ℂ ↦ star (z ^ m) * z ^ n) := by fun_prop
  have hint : IntegrableOn (fun z : ℂ ↦ star (z ^ m) * z ^ n) (ball (0 : ℂ) r) volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  rw [setIntegral_ball_diskAreaMeasure_eq_circleAverage hr1 hint]
  have havg : ∀ ρ : ℝ, 0 < ρ →
      Real.circleAverage (fun z : ℂ ↦ star (z ^ m) * z ^ n) 0 ρ =
        if m = n then ((ρ ^ (2 * n) : ℝ) : ℂ) else 0 := by
    intro ρ hρ
    rw [Real.circleAverage_def]
    have hpt : ∀ θ : ℝ, star (circleMap 0 ρ θ ^ m) * circleMap 0 ρ θ ^ n =
        ((ρ ^ (m + n) : ℝ) : ℂ) * Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I)) := by
      intro θ
      have hstar_ρ : star (ρ : ℂ) = (ρ : ℂ) := by simp
      have hexp : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp
      simp only [circleMap, zero_add, mul_pow, star_mul', star_pow, hstar_ρ, hexp]
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      rw [show ((ρ : ℂ) ^ m * Complex.exp (m * -(θ * Complex.I))) *
            ((ρ : ℂ) ^ n * Complex.exp (n * (θ * Complex.I))) =
          ((ρ : ℂ) ^ m * (ρ : ℂ) ^ n) *
            (Complex.exp (m * -(θ * Complex.I)) * Complex.exp (n * (θ * Complex.I))) by ring,
        ← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    split_ifs with hmn
    · subst hmn
      simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
        Complex.real_smul, ← two_mul]
      push_cast; field_simp [Real.two_pi_pos.ne']
    · have hnm_int : ((n : ℤ) - (m : ℤ) : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hmn)
      have hnm_c : ((n : ℤ) - (m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hnm_int
      have hne : ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero hnm_c Complex.I_ne_zero
      have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I)) = 0 := by
        have heq : (fun θ : ℝ ↦ Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I))) =
            (fun θ : ℝ ↦ Complex.exp ((((n : ℤ) - (m : ℤ) : ℂ) * Complex.I) * θ)) := by
          funext θ; congr 1; ring
        rw [heq, integral_exp_mul_complex hne]
        have hper : Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) =
            1 := by
          rw [show ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
            (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I]
        rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
      rw [hint0, mul_zero, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by rw [havg ρ hρ.1]]
  split_ifs with hmn
  · subst hmn
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0]
    have hfun : (fun ρ : ℝ ↦ (2 * ρ) • ((ρ ^ (2 * m) : ℝ) : ℂ)) =
        fun ρ : ℝ ↦ (((2 : ℝ) * ρ ^ (2 * m + 1) : ℝ) : ℂ) := by
      funext ρ; rw [Complex.real_smul]; push_cast; ring
    rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      integral_pow, zero_pow (by positivity), sub_zero]
    push_cast
    have hden : (2 * m + 1 + 1 : ℂ) = 2 * ((m : ℂ) + 1) := by ring
    rw [hden]
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
    field_simp [hm1]
  · simp

end DiskAreaMeasure

/-! ### The Bergman Space `DiskBergmanSpace p` -/

/-- The Bergman space $A^p(\mathbb{D})$ of holomorphic functions on `Metric.ball (0 : ℂ) 1`
(normalized to `0` outside `Metric.ball (0 : ℂ) 1`) belonging to $L^p(\mathbb{D}, \mathrm{d}A)$. -/
structure DiskBergmanSpace (p : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- `L^p` integrability with respect to `Complex.diskAreaMeasure`. -/
  memLp' : MemLp toFun (ENNReal.ofReal p) diskAreaMeasure
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace DiskBergmanSpace

section BasicAPI

variable {p : ℝ}

/-- `FunLike` instance viewing an element of `DiskBergmanSpace p` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike (DiskBergmanSpace p) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) diskAreaMeasure)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hm, h0⟩ : DiskBergmanSpace p) z = f z :=
  rfl

/-- Every element of `DiskBergmanSpace p` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : DiskBergmanSpace p) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Every element of `DiskBergmanSpace p` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : DiskBergmanSpace p) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every element of `DiskBergmanSpace p` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : DiskBergmanSpace p) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball

/-- Every element of `DiskBergmanSpace p` belongs to
`MemLp _ (ENNReal.ofReal p) diskAreaMeasure`. -/
theorem memLp (f : DiskBergmanSpace p) : MemLp f (ENNReal.ofReal p) diskAreaMeasure :=
  f.memLp'

/-- Every element of `DiskBergmanSpace p` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem apply_of_notMem (f : DiskBergmanSpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 :=
  f.eq_zero_of_notMem' hz

/-- Two elements of `DiskBergmanSpace p` are equal iff they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : DiskBergmanSpace p} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Construct an element of `DiskBergmanSpace p` from any holomorphic `L^p` function on the
open unit disc by extending it by `0` outside `Metric.ball (0 : ℂ) 1`. -/
def mkOfDifferentiableOn (p : ℝ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) diskAreaMeasure) : DiskBergmanSpace p where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  memLp' := hm.ae_eq <| ae_mem_ball_diskAreaMeasure.mono fun _ hz ↦ (indicator_of_mem hz f).symm
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `DiskBergmanSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) diskAreaMeasure) (z : ℂ) :
    mkOfDifferentiableOn p f hf hm z = (ball (0 : ℂ) 1).indicator f z :=
  rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) diskAreaMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p f hf hm z = f z :=
  indicator_of_mem hz f

/-- Outside `ball 0 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (p : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) diskAreaMeasure) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p f hf hm z = 0 :=
  indicator_of_notMem hz f

/-- Zero element of `DiskBergmanSpace p`. -/
instance instZero : Zero (DiskBergmanSpace p) where
  zero := ⟨0, differentiableOn_const 0, MemLp.zero, fun _ _ ↦ rfl⟩

/-- Addition on `DiskBergmanSpace p`. -/
instance instAdd : Add (DiskBergmanSpace p) where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn, f.memLp.add g.memLp,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Negation on `DiskBergmanSpace p`. -/
instance instNeg : Neg (DiskBergmanSpace p) where
  neg f := ⟨-f, f.differentiableOn.neg, f.memLp.neg, fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Subtraction on `DiskBergmanSpace p`. -/
instance instSub : Sub (DiskBergmanSpace p) where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn, f.memLp.sub g.memLp,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Complex scalar multiplication on `DiskBergmanSpace p`. -/
instance instSMulComplex : SMul ℂ (DiskBergmanSpace p) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c, f.memLp.const_smul c,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Real scalar multiplication on `DiskBergmanSpace p`. -/
instance instSMulReal : SMul ℝ (DiskBergmanSpace p) where
  smul c f := ⟨c • (f : ℂ → ℂ),
    by simpa [Complex.real_smul] using f.differentiableOn.const_smul (c : ℂ),
    f.memLp.const_smul c, fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : DiskBergmanSpace p) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : DiskBergmanSpace p) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : DiskBergmanSpace p) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : DiskBergmanSpace p) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : DiskBergmanSpace p) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : DiskBergmanSpace p) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := by change c • f z = _; rw [Complex.real_smul]

/-- `AddCommGroup` structure on `DiskBergmanSpace p`. -/
instance instAddCommGroup : AddCommGroup (DiskBergmanSpace p) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `DiskBergmanSpace p`. -/
instance instModuleComplex : Module ℂ (DiskBergmanSpace p) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `DiskBergmanSpace p`. -/
instance instModuleReal : Module ℝ (DiskBergmanSpace p) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → DiskBergmanSpace p`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskBergmanSpace p) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

/-- The canonical `ℂ`-linear map embedding `DiskBergmanSpace p` into
`Lp ℂ (ENNReal.ofReal p) diskAreaMeasure`. -/
def toLpLinearMap (p : ℝ) : DiskBergmanSpace p →ₗ[ℂ] Lp ℂ (ENNReal.ofReal p) diskAreaMeasure where
  toFun f := f.memLp.toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (f + g).memLp,
      Lp.coeFn_add (f.memLp.toLp f) (g.memLp.toLp g),
      MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]; rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (c • f).memLp,
      Lp.coeFn_smul c (f.memLp.toLp f), MemLp.coeFn_toLp f.memLp] with z hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]; rfl

/-- The canonical embedding `toLpLinearMap p` is injective. -/
theorem toLpLinearMap_injective (p : ℝ) : Function.Injective (toLpLinearMap p) := by
  intro f g hfg
  have hcoe : ((f.memLp.toLp f : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) : ℂ → ℂ) =
      ((g.memLp.toLp g : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) : ℂ → ℂ) := by
    change ((toLpLinearMap p f : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) : ℂ → ℂ) =
      ((toLpLinearMap p g : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) : ℂ → ℂ)
    rw [hfg]
  have hae : (f : ℂ → ℂ) =ᵐ[diskAreaMeasure] (g : ℂ → ℂ) := by
    filter_upwards [MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hf hg
    rw [← hf, ← hg, hcoe]
  rw [diskAreaMeasure_def] at hae
  exact ext (Measure.eqOn_open_of_ae_eq
    (Measure.absolutelyContinuous_smul ofReal_pi_inv_ne_zero hae)
    isOpen_ball f.continuousOn g.continuousOn)

/-- The monomial $z \mapsto z^n$ in `DiskBergmanSpace p`. -/
def monomial (p : ℝ) (n : ℕ) : DiskBergmanSpace p :=
  mkOfDifferentiableOn p (fun z ↦ z ^ n) (differentiableOn_pow n) <|
    MemLp.of_bound (continuous_pow n).aestronglyMeasurable 1 <|
      ae_norm_lt_one_diskAreaMeasure.mono fun z hz ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz.le

/-- Definitional expansion of `DiskBergmanSpace.monomial`. -/
theorem monomial_def (p : ℝ) (n : ℕ) (z : ℂ) :
    monomial p n z = (ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z :=
  rfl

@[simp, grind =]
theorem monomial_apply_of_mem (p : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial p n z = z ^ n :=
  mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

/-- Outside `ball 0 1`, `monomial p n` vanishes. -/
@[grind =]
theorem monomial_apply_of_notMem (p : ℝ) (n : ℕ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomial p n z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ _ _ hz

/-- `DiskBergmanSpace p` is nontrivial (witnessed by `monomial p 0 ≠ 0`). -/
instance instNontrivial : Nontrivial (DiskBergmanSpace p) :=
  ⟨⟨monomial p 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : DiskBergmanSpace p ↦ f 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

end BasicAPI

section NormedStructure

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Lift `Fact (1 ≤ p)` to `Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)`. -/
instance instFactOneLeOfReal : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Fact.out : 1 ≤ p)⟩

private lemma p_pos : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma ofReal_p_ne_zero : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr p_pos).ne'

/-- `NormedAddCommGroup` structure on `DiskBergmanSpace p` induced by its embedding into
`Lp ℂ (ENNReal.ofReal p) diskAreaMeasure`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DiskBergmanSpace p) :=
  NormedAddCommGroup.induced (DiskBergmanSpace p) (Lp ℂ (ENNReal.ofReal p) diskAreaMeasure)
    (toLpLinearMap p).toAddMonoidHom (toLpLinearMap_injective p)

/-- Complex `NormedSpace` structure on `DiskBergmanSpace p`. -/
instance instNormedSpace : NormedSpace ℂ (DiskBergmanSpace p) :=
  NormedSpace.induced ℂ (DiskBergmanSpace p) (Lp ℂ (ENNReal.ofReal p) diskAreaMeasure)
    (toLpLinearMap p)

/-- Real `NormedSpace` structure on `DiskBergmanSpace p`. -/
instance instNormedSpaceReal : NormedSpace ℝ (DiskBergmanSpace p) :=
  NormedSpace.restrictScalars ℝ ℂ (DiskBergmanSpace p)

end NormedStructure

section ToLp

variable (p : ℝ) [Fact (1 ≤ p)]

/-- The canonical linear isometry
`DiskBergmanSpace p →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) diskAreaMeasure`. -/
def toLp :
    DiskBergmanSpace p →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) diskAreaMeasure where
  toLinearMap := toLpLinearMap p
  norm_map' _ := rfl

end ToLp

section NormedLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskBergmanSpace.toLp`. -/
theorem toLp_def (f : DiskBergmanSpace p) : toLp p f = f.memLp.toLp f :=
  rfl

/-- `toLp p f` agrees almost everywhere with `f` under `Complex.diskAreaMeasure`. -/
theorem toLp_coeFn_ae (f : DiskBergmanSpace p) :
    (toLp p f : ℂ → ℂ) =ᵐ[diskAreaMeasure] f :=
  f.memLp.coeFn_toLp

/-- The norm of `f : DiskBergmanSpace p` equals the `eLpNorm` of `f`. -/
theorem norm_eq_eLpNorm (f : DiskBergmanSpace p) :
    ‖f‖ = (eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) diskAreaMeasure).toReal := by
  change ‖f.memLp.toLp f‖ = _
  exact Lp.norm_toLp f f.memLp

/-- For `f : DiskBergmanSpace p`, `z ↦ ‖f z‖ ^ p` is integrable against
`Complex.diskAreaMeasure`. -/
theorem integrable_norm_rpow (f : DiskBergmanSpace p) :
    Integrable (fun z ↦ ‖f z‖ ^ p) diskAreaMeasure := by
  simpa [ENNReal.toReal_ofReal p_pos.le] using
    f.memLp.integrable_norm_rpow ofReal_p_ne_zero ENNReal.ofReal_ne_top

/-- The `p`-th power of the Bergman norm equals the area integral of `‖f z‖ ^ p`. -/
theorem norm_rpow_eq_integral (f : DiskBergmanSpace p) :
    ‖f‖ ^ p = ∫ z, ‖f z‖ ^ p ∂diskAreaMeasure := by
  rw [norm_eq_eLpNorm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal ofReal_p_ne_zero ENNReal.ofReal_ne_top
      f.memLp.aestronglyMeasurable,
    ENNReal.toReal_ofReal p_pos.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel p_pos.ne', Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) f.integrable_norm_rpow.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p_pos.le]

/-- If `‖f z‖ ≤ C` on `Metric.ball (0 : ℂ) 1` (`0 ≤ C`), then `‖f‖ ≤ C`. -/
theorem norm_le_of_forall_mem_ball_norm_le {f : DiskBergmanSpace p} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) : ‖f‖ ≤ C := by
  have hpow : ‖f‖ ^ p ≤ C ^ p := by
    rw [norm_rpow_eq_integral]
    calc
      ∫ z, ‖f z‖ ^ p ∂diskAreaMeasure ≤ ∫ _z, C ^ p ∂diskAreaMeasure := by
        refine integral_mono_ae f.integrable_norm_rpow (integrable_const _) ?_
        filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
        exact Real.rpow_le_rpow (norm_nonneg _) (h z hz) p_pos.le
      _ = C ^ p := by simp
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) hC p_pos).mp hpow

/-- Explicit $A^p$-norm of monomials: `‖monomial p n‖ ^ p = 2 / (n * p + 2)`. -/
theorem norm_monomial_rpow (n : ℕ) : ‖monomial p n‖ ^ p = 2 / (n * p + 2) := by
  have hp0 : 0 < p := p_pos
  have hnp_nn : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp0.le
  rw [norm_rpow_eq_integral,
    integral_diskAreaMeasure_eq_integral_circleAverage_real (monomial p n).integrable_norm_rpow]
  have havg : ∀ r ∈ Ioo (0 : ℝ) 1,
      2 * r * Real.circleAverage (fun z ↦ ‖monomial p n z‖ ^ p) 0 r = 2 * r ^ (n * p + 1) := by
    intro r ⟨hr0, hr1⟩
    have hcongr : Real.circleAverage (fun z ↦ ‖monomial p n z‖ ^ p) 0 r =
        Real.circleAverage (fun _ ↦ r ^ (n * p)) 0 r := by
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
      have hwm : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwn]; exact hr1
      rw [monomial_apply_of_mem _ _ hwm, norm_pow, hwn, ← Real.rpow_natCast,
        ← Real.rpow_mul hr0.le]
    rw [hcongr, Real.circleAverage_const, mul_assoc,
      show r * r ^ (n * p) = r ^ (1 : ℝ) * r ^ (n * p) by rw [Real.rpow_one],
      ← Real.rpow_add hr0, add_comm (1 : ℝ)]
  rw [setIntegral_congr_fun measurableSet_Ioo havg, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith))]
  rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
  ring_nf

end NormedLemmas

/-! ### Sharp Point Evaluation, Completeness, and Taylor Coefficients -/

section PointEvaluationAndCompleteness

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Jensen's inequality for `x ↦ x ^ p` ($p \ge 1$) on any probability space. -/
theorem rpow_integral_norm_le_integral_norm_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℂ}
    (hg : Integrable (fun x ↦ ‖g x‖) μ) (hgp : Integrable (fun x ↦ ‖g x‖ ^ p) μ) :
    (∫ x, ‖g x‖ ∂μ) ^ p ≤ ∫ x, ‖g x‖ ^ p ∂μ :=
  (convexOn_rpow (Fact.out : 1 ≤ p)).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr p_pos.le) isClosed_Ici
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hg hgp

private lemma norm_apply_zero_rpow_le_integral {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hgp : Integrable (fun z ↦ ‖g z‖ ^ p) diskAreaMeasure) :
    ‖g 0‖ ^ p ≤ ∫ z, ‖g z‖ ^ p ∂diskAreaMeasure := by
  have h_le : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖g 0‖ ^ p ≤ (r ^ 2)⁻¹ * ∫ z, ‖g z‖ ^ p ∂diskAreaMeasure := by
    intro r ⟨hr0, hr1⟩
    have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
    have hvol_real : volume.real (ball (0 : ℂ) r) = Real.pi * r ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr0.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
    let μr : Measure ℂ := (volume (ball (0 : ℂ) r))⁻¹ • volume.restrict (ball (0 : ℂ) r)
    have hμr_prob : IsProbabilityMeasure μr := ⟨by
      change ((volume (ball (0 : ℂ) r))⁻¹ • volume.restrict (ball (0 : ℂ) r)) univ = 1
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel (measure_ball_pos (volume : Measure ℂ) (0 : ℂ) hr0).ne'
        measure_ball_lt_top.ne⟩
    have hinv_ne : (volume (ball (0 : ℂ) r))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (measure_ball_pos (volume : Measure ℂ) (0 : ℂ) hr0).ne'
    have hg_cont := hg.continuousOn.mono hsub
    have hg_ball_int : IntegrableOn g (ball (0 : ℂ) r) volume :=
      (hg_cont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    have hg_int : Integrable (fun w ↦ ‖g w‖) μr :=
      ((hg_cont.norm.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall).smul_measure hinv_ne
    have hgp_int : Integrable (fun w ↦ ‖g w‖ ^ p) μr :=
      (((hg_cont.norm.rpow_const fun _ _ ↦ Or.inr p_pos.le).integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall).smul_measure hinv_ne
    have hball_mvp : ∫ w in ball (0 : ℂ) r, g w = (Real.pi * r ^ 2) • g 0 := by
      rw [setIntegral_ball_eq_integral_circleAverage hg_ball_int]
      have havg : ∀ ρ ∈ Ioo (0 : ℝ) r,
          (2 * Real.pi * ρ) • Real.circleAverage g 0 ρ = (2 * Real.pi * ρ) • g 0 := fun ρ hρ ↦ by
        have hdρ : DiffContOnCl ℂ g (ball (0 : ℂ) |ρ|) := by
          rw [abs_of_pos hρ.1]
          exact ⟨hg.mono (ball_subset_ball (hρ.2.trans hr1).le),
            hg.continuousOn.mono (closure_ball_subset_closedBall.trans
              (closedBall_subset_ball (hρ.2.trans hr1)))⟩
        rw [hdρ.circleAverage]
      rw [setIntegral_congr_fun measurableSet_Ioo havg,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr0.le, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_const_mul, integral_id]
      congr 1; ring
    have hmvp : g 0 = ∫ w, g w ∂μr := by
      rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hvol_real, hball_mvp,
        smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    calc
      ‖g 0‖ ^ p ≤ (∫ w, ‖g w‖ ∂μr) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hmvp ▸ norm_integral_le_integral_norm _) p_pos.le
      _ ≤ ∫ w, ‖g w‖ ^ p ∂μr := rpow_integral_norm_le_integral_norm_rpow (p := p) hg_int hgp_int
      _ = (r ^ 2)⁻¹ * (Real.pi⁻¹ * ∫ w in ball (0 : ℂ) r, ‖g w‖ ^ p) := by
        rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hvol_real, smul_eq_mul]
        ring
      _ ≤ (r ^ 2)⁻¹ * ∫ w, ‖g w‖ ^ p ∂diskAreaMeasure := by
        rw [integral_diskAreaMeasure_eq, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
          (inv_nonneg.mpr Real.pi_pos.le)) (by positivity)
        exact setIntegral_mono_set (integrable_diskAreaMeasure_iff.mp hgp)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Eventually.of_forall (ball_subset_ball hr1.le))
  have htend : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹ * ∫ z, ‖g z‖ ^ p ∂diskAreaMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ z, ‖g z‖ ^ p ∂diskAreaMeasure)) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (r ^ 2)⁻¹) (1 : ℝ) :=
      (continuousAt_id.pow 2).inv₀ (by norm_num)
    simpa using (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul_const
      (∫ z, ‖g z‖ ^ p ∂diskAreaMeasure)
  exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) h_le)

/-- Sharp evaluation bound at the origin: `‖f 0‖ ≤ ‖f‖`. -/
theorem norm_apply_zero_le (f : DiskBergmanSpace p) : ‖f 0‖ ≤ ‖f‖ := by
  have h := norm_apply_zero_rpow_le_integral (p := p) f.differentiableOn f.integrable_norm_rpow
  rw [← norm_rpow_eq_integral] at h
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) p_pos).mp h

/-- **Sharp interior point-evaluation bound for $A^p(\mathbb{D})$**:
for every `f : DiskBergmanSpace p` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(2 / p)) * ‖f‖` with exact constant `1`. -/
theorem norm_eval_le (f : DiskBergmanSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(2 / p)) * ‖f‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let a : ℂ := -z
  have ha_lt : ‖a‖ < 1 := by simpa [a] using hz_lt
  let ψ : ℂ → ℂ := fun w ↦ (w - a) / (1 - (starRingEnd ℂ) a * w)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hψ_bij : BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    refine ⟨hψ_maps, (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt).injOn, ?_⟩
    intro u hu
    refine ⟨(u - (-a)) / (1 - (starRingEnd ℂ) (-a) * u),
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using ha_lt) hu, ?_⟩
    simpa [ψ] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
      (a := -a) (by simpa using ha_lt) hu
  have hden_slit : ∀ w ∈ ball (0 : ℂ) 1, 1 - (starRingEnd ℂ) a * w ∈ slitPlane := fun w hw ↦ by
    refine Or.inl ?_
    have hmul : ‖(starRingEnd ℂ) a * w‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg w, mem_ball_zero_iff.mp hw]
    have hre := Complex.re_le_norm ((starRingEnd ℂ) a * w)
    simp only [sub_re, one_re]; linarith
  have hden_ne : ∀ w ∈ ball (0 : ℂ) 1, 1 - (starRingEnd ℂ) a * w ≠ 0 :=
    fun w hw ↦ slitPlane_ne_zero (hden_slit w hw)
  let c : ℝ := (1 - ‖z‖ ^ 2) ^ (2 / p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos h1z_pos _
  let g : ℂ → ℂ := fun w ↦
    f (ψ w) * (c : ℂ) * (1 - (starRingEnd ℂ) a * w) ^ ((-(4 / p) : ℝ) : ℂ)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ((f.differentiableOn.comp hψ_diff hψ_maps).mul (differentiableOn_const _)).mul
      fun w hw ↦ (((differentiableAt_const _).sub ((differentiableAt_const _).mul
        differentiableAt_id)).cpow_const (hden_slit w hw)).differentiableWithinAt
  have hderiv_norm : ∀ w ∈ ball (0 : ℂ) 1,
      ‖deriv ψ w‖ = (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * w‖ ^ 2 := fun w hw ↦ by
    rw [(TauCeti.hasDerivAt_unitDiscMoebiusFormula a w (hden_ne w hw)).deriv, norm_div, norm_pow]
    congr 1
    have hza : (starRingEnd ℂ) a * a = ((‖z‖ ^ 2 : ℝ) : ℂ) := by simp [a, Complex.conj_mul']
    rw [hza, show (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg h1z_pos.le]
  have hgnorm : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ^ p = ‖f (ψ w)‖ ^ p * ‖deriv ψ w‖ ^ 2 := fun w hw ↦ by
    have hden_pos : 0 < ‖1 - (starRingEnd ℂ) a * w‖ := norm_pos_iff.mpr (hden_ne w hw)
    have hcpow : ‖(1 - (starRingEnd ℂ) a * w) ^ ((-(4 / p) : ℝ) : ℂ)‖ =
        ‖1 - (starRingEnd ℂ) a * w‖ ^ (-(4 / p)) := by
      rw [Complex.norm_cpow_of_ne_zero (hden_ne w hw)]; simp
    simp only [g, norm_mul, Complex.norm_of_nonneg hc_pos.le, hcpow]
    rw [Real.mul_rpow (mul_nonneg (norm_nonneg _) hc_pos.le) (Real.rpow_nonneg hden_pos.le _),
      Real.mul_rpow (norm_nonneg _) hc_pos.le, mul_assoc]
    congr 1
    rw [← Real.rpow_mul h1z_pos.le, div_mul_cancel₀ 2 p_pos.ne',
      ← Real.rpow_mul hden_pos.le, neg_mul, div_mul_cancel₀ 4 p_pos.ne',
      hderiv_norm w hw, div_pow, div_eq_mul_inv, Real.rpow_neg hden_pos.le]
    norm_cast; rw [← pow_mul]
  have hg_int : Integrable (fun w ↦ ‖g w‖ ^ p) diskAreaMeasure :=
    (integrable_norm_rpow_mul_norm_deriv_sq_of_injOn (p := p) hψ_diff hψ_maps hψ_bij.injOn
      f.integrable_norm_rpow).congr (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ (hgnorm w hw).symm)
  have hg_eq : ∫ w, ‖g w‖ ^ p ∂diskAreaMeasure = ∫ u, ‖f u‖ ^ p ∂diskAreaMeasure :=
    (integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ hgnorm w hw)).trans
      (integral_norm_rpow_mul_norm_deriv_sq_eq_of_bijOn hψ_diff hψ_bij)
  have hbound1 : ‖g 0‖ ≤ ‖f‖ :=
    (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) p_pos).mp <| by
      rw [norm_rpow_eq_integral, ← hg_eq]
      exact norm_apply_zero_rpow_le_integral hg_diff hg_int
  rw [show g 0 = f z * (c : ℂ) by simp [g, ψ, a], norm_mul,
    Complex.norm_of_nonneg hc_pos.le] at hbound1
  have hmul := mul_le_mul_of_nonneg_left hbound1 (Real.rpow_nonneg h1z_pos.le (-(2 / p)))
  have hcancel : (1 - ‖z‖ ^ 2) ^ (-(2 / p)) * (‖f z‖ * c) = ‖f z‖ := by
    rw [mul_left_comm, ← Real.rpow_add h1z_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  rwa [hcancel] at hmul

/-- Uniform pointwise bound on any compact subset of `Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_eval_le_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : DiskBergmanSpace p, ∀ z ∈ K, ‖f z‖ ≤ C * ‖f‖ := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have hpos : 0 < 1 - ‖z₀‖ ^ 2 := by
      nlinarith [norm_nonneg z₀, mem_ball_zero_iff.mp (hKsub hz₀)]
    refine ⟨(1 - ‖z₀‖ ^ 2) ^ (-(2 / p)), Real.rpow_nonneg hpos.le _, fun f z hz ↦ ?_⟩
    have hz_le : ‖z‖ ≤ ‖z₀‖ := hmax hz
    have hpow := Real.rpow_le_rpow_of_nonpos hpos
      (show 1 - ‖z₀‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z, norm_nonneg z₀, hz_le])
      (neg_nonpos.mpr (div_nonneg zero_le_two (p_pos (p := p)).le))
    exact (f.norm_eval_le (hKsub hz)).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg f))
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun _ _ hz ↦ (hne ▸ hz).elim⟩

/-- `DiskBergmanSpace p` ($1 \le p < \infty$) is a complete normed space (Banach space). -/
instance instCompleteSpace : CompleteSpace (DiskBergmanSpace p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    ((toLp p).isometry.uniformContinuous.comp_cauchySeq hf)
  have hunif : ∀ K : Set ℂ, K ⊆ ball (0 : ℂ) 1 → IsCompact K →
      UniformCauchySeqOn (fun n z ↦ f n z) atTop K := fun K hKsub hK ↦ by
    obtain ⟨C, hC0, hC⟩ := exists_norm_eval_le_on_compact (p := p) hK hKsub
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hbound := hC (f m - f n) z hz
    rw [sub_apply, ← dist_eq_norm] at hbound
    calc
      dist (f m z) (f n z) ≤ C * ‖f m - f n‖ := hbound
      _ ≤ (C + 1) * dist (f m) (f n) := by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hpoint : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z hz ↦
    ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
      (mem_singleton z)).tendsto_limUnder
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ f n z) g atTop (ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
      (hunif K hKsub hK).tendstoUniformlyOn_of_tendsto fun z hz ↦ hpoint z (hKsub hz)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hloc.differentiableOn (Eventually.of_forall fun n ↦ (f n).differentiableOn) isOpen_ball
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hu_ae : (u : ℂ → ℂ) =ᵐ[diskAreaMeasure] g := by
    filter_upwards [hns_lim, ae_all_iff.mpr fun n ↦ (f n).toLp_coeFn_ae,
      ae_mem_ball_diskAreaMeasure] with z hz hzf hzB
    exact tendsto_nhds_unique hz
      (((hpoint z hzB).comp hns.tendsto_atTop).congr fun n ↦ (hzf (ns n)).symm)
  let F : DiskBergmanSpace p := mkOfDifferentiableOn p g hg_diff ((Lp.memLp u).ae_eq hu_ae)
  have hF_toLp : toLp p F = u := by
    apply Lp.ext
    filter_upwards [F.toLp_coeFn_ae, hu_ae, ae_mem_ball_diskAreaMeasure] with z h1 h2 hzB
    rw [h1, mkOfDifferentiableOn_apply_of_mem _ _ _ _ hzB, ← h2]
  refine ⟨F, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn
  rw [← (toLp p).isometry.dist_eq, hF_toLp]
  exact hn

end PointEvaluationAndCompleteness

section Functionals

variable (p : ℝ) [Fact (1 ≤ p)]

/-- Bounded point-evaluation functional `f ↦ f z` on `DiskBergmanSpace p`
for `z ∈ Metric.ball (0 : ℂ) 1`. -/
def evalCLM (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    DiskBergmanSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    ((1 - ‖z‖ ^ 2) ^ (-(2 / p))) (fun f ↦ f.norm_eval_le hz)

/-- Bounded `n`-th Taylor coefficient functional `f ↦ (n!)⁻¹ * iteratedDeriv n f 0`
on `DiskBergmanSpace p`. -/
def taylorCoeffCLM (n : ℕ) : DiskBergmanSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
      map_add' := fun f g ↦ by
        have hfc : ContDiffAt ℂ n f 0 :=
          (f.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
        have hgc : ContDiffAt ℂ n g 0 :=
          (g.analyticOnNhd 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
        change (n.factorial : ℂ)⁻¹ * iteratedDeriv n ((f : ℂ → ℂ) + (g : ℂ → ℂ)) 0 = _
        rw [iteratedDeriv_add hfc hgc, mul_add]
      map_smul' := fun c f ↦ by
        change (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z ↦ c * f z) 0 = _
        rw [iteratedDeriv_const_mul_field c, RingHom.id_apply, smul_eq_mul]; ring }
    (2 ^ n * (3 / 4 : ℝ) ^ (-(2 / p)))
    (fun f ↦ by
      have hdiff : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (0 : ℂ) (1 / 2)) :=
        ⟨f.differentiableOn.mono (ball_subset_ball (by norm_num)),
          f.continuousOn.mono (closure_ball_subset_closedBall.trans
            (closedBall_subset_ball (by norm_num)))⟩
      have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
        (R := 1 / 2) (C := (3 / 4 : ℝ) ^ (-(2 / p)) * ‖f‖) (by norm_num) hdiff fun w hw ↦ by
          have hw_norm : ‖w‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hw
          have hev := f.norm_eval_le (by rw [mem_ball_zero_iff, hw_norm]; norm_num)
          rwa [hw_norm, show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num] at hev
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
      calc
        (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖
            ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * ((3 / 4 : ℝ) ^ (-(2 / p)) * ‖f‖) /
                (1 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
        _ = 2 ^ n * (3 / 4 : ℝ) ^ (-(2 / p)) * ‖f‖ := by
              rw [one_div, inv_pow, div_inv_eq_mul]; field_simp [hfac.ne'])

end Functionals

section FunctionalLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

@[simp, grind =]
theorem evalCLM_apply (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (f : DiskBergmanSpace p) :
    evalCLM p z hz f = f z :=
  rfl

/-- Sharp operator norm bound `‖evalCLM p z hz‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(2 / p))`. -/
theorem norm_evalCLM_le (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖evalCLM p z hz‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(2 / p)) := by
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  exact LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg h1z_pos.le _) _

@[simp, grind =]
theorem taylorCoeffCLM_apply (n : ℕ) (f : DiskBergmanSpace p) :
    taylorCoeffCLM p n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  rfl

/-- Every `f : DiskBergmanSpace p` is represented on `Metric.ball (0 : ℂ) 1` by its Taylor
series with coefficients `taylorCoeffCLM p n f`. -/
theorem hasSum_taylorCoeffCLM_mul_pow (f : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM p n f * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hz).congr_fun fun n ↦ by
    simp only [taylorCoeffCLM_apply, sub_zero, smul_eq_mul]; ring

/-- Two elements of `DiskBergmanSpace p` with identical Taylor coefficients at `0` are equal. -/
theorem ext_of_taylorCoeffCLM_eq {f g : DiskBergmanSpace p}
    (h : ∀ n : ℕ, taylorCoeffCLM p n f = taylorCoeffCLM p n g) : f = g :=
  ext fun z hz ↦ (f.hasSum_taylorCoeffCLM_mul_pow hz).unique
    (by simpa [h] using g.hasSum_taylorCoeffCLM_mul_pow hz)

end FunctionalLemmas

/-! ### Conjugation Involution -/

section ConjugationInvolution

/-- If `f` is holomorphic on `Metric.ball (0 : ℂ) 1`, then `z ↦ star (f (star z))` is
holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_conj_comp_conj {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (fun z ↦ star (f (star z))) (ball (0 : ℂ) 1) := by
  intro z hz
  have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have hd : HasDerivAt f (deriv f (star z)) (star z) :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hsz)).hasDerivAt
  have hdt : HasDerivAt (fun w ↦ star (f (star w))) (star (deriv f (star z))) z := by
    rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
    have hmap : Tendsto (star : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (star z)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_star.tendsto z).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun w hw ↦ by
          simpa [mem_compl_iff, mem_singleton_iff] using
            (star_injective.ne (mem_compl_singleton_iff.mp hw)))
    have hlim : Tendsto (fun w : ℂ ↦ star (slope f (star z) (star w))) (𝓝[≠] z)
        (𝓝 (star (deriv f (star z)))) :=
      (continuous_star.tendsto _).comp (hd.comp hmap)
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun w _ ↦ ?_)
    simp [slope_def_field]
  exact hdt.differentiableAt.differentiableWithinAt

/-- If `f : DiskBergmanSpace p`, then `z ↦ star (f (star z))` is in `L^p(diskAreaMeasure)`. -/
theorem memLp_conj_comp_conj {p : ℝ} (f : DiskBergmanSpace p) :
    MemLp (fun z ↦ star (f (star z))) (ENNReal.ofReal p) diskAreaMeasure := by
  have hcomp : MemLp (fun z ↦ f (star z)) (ENNReal.ofReal p) diskAreaMeasure :=
    f.memLp.comp_measurePreserving measurePreserving_star_diskAreaMeasure
  exact MemLp.of_le_mul hcomp (c := 1)
    (continuous_star.comp_aestronglyMeasurable hcomp.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by simp)

/-- Conjugate-linear isometric involution `f ↦ (z ↦ star (f (star z)))` on `DiskBergmanSpace p`. -/
def conjInvolution (p : ℝ) [Fact (1 ≤ p)] : DiskBergmanSpace p ≃ₗᵢ⋆[ℂ] DiskBergmanSpace p where
  toFun f := mkOfDifferentiableOn p (fun z ↦ star (f (star z)))
    (differentiableOn_conj_comp_conj f.differentiableOn) (memLp_conj_comp_conj f)
  invFun f := mkOfDifferentiableOn p (fun z ↦ star (f (star z)))
    (differentiableOn_conj_comp_conj f.differentiableOn) (memLp_conj_comp_conj f)
  map_add' f g := by ext z hz; simp [hz]
  map_smul' c f := by ext z hz; simp [hz]
  left_inv f := by
    ext z hz
    have hsz : (starRingEnd ℂ) z ∈ ball (0 : ℂ) 1 := by simpa using hz
    simp only [mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, Complex.star_def,
      mkOfDifferentiableOn_apply_of_mem _ _ _ _ hsz, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  right_inv f := by
    ext z hz
    have hsz : (starRingEnd ℂ) z ∈ ball (0 : ℂ) 1 := by simpa using hz
    simp only [mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, Complex.star_def,
      mkOfDifferentiableOn_apply_of_mem _ _ _ _ hsz, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  norm_map' f := by
    let F : DiskBergmanSpace p := mkOfDifferentiableOn p (fun z ↦ star (f (star z)))
      (differentiableOn_conj_comp_conj f.differentiableOn) (memLp_conj_comp_conj f)
    have hpow : ‖F‖ ^ p = ‖f‖ ^ p := by
      rw [norm_rpow_eq_integral, norm_rpow_eq_integral]
      calc
        ∫ z, ‖F z‖ ^ p ∂diskAreaMeasure
            = ∫ z, ‖f (star z)‖ ^ p ∂diskAreaMeasure :=
              integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by simp [F, hz])
        _ = ∫ z, ‖f z‖ ^ p ∂diskAreaMeasure :=
              integral_star_diskAreaMeasure (fun z ↦ ‖f z‖ ^ p)
    exact Real.rpow_left_injOn (p_pos (p := p)).ne' (norm_nonneg F) (norm_nonneg f) hpow

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskBergmanSpace.conjInvolution`. -/
theorem conjInvolution_def (f : DiskBergmanSpace p) (z : ℂ) :
    conjInvolution p f z = (ball (0 : ℂ) 1).indicator (fun w ↦ star (f (star w))) z :=
  rfl

@[simp, grind =]
theorem conjInvolution_apply_of_mem (f : DiskBergmanSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    conjInvolution p f z = star (f (star z)) := by
  rw [conjInvolution_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `conjInvolution p f` vanishes. -/
@[grind =]
theorem conjInvolution_apply_of_notMem (f : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    conjInvolution p f z = 0 := by
  rw [conjInvolution_def, indicator_of_notMem hz]

@[simp]
theorem conjInvolution_symm : (conjInvolution p).symm = conjInvolution p := rfl

end ConjugationInvolution

end DiskBergmanSpace

end Complex
