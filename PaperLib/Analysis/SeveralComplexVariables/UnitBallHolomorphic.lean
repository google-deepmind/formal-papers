/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
import PaperLib.Analysis.SeveralComplexVariables.Marty
import PaperLib.Analysis.SeveralComplexVariables.UnitBallAutomorphism
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Function Theory on the Complex Unit Ball: Schwarz–Pick, Mean Value, Hardy Means, Bergman, Montel

This module develops core estimates and representation theorems for holomorphic functions on the
complex unit ball `Metric.ball (0 : E) 1` and on `EuclideanSpace ℂ (Fin n)`:

* Schwarz–Pick estimates on the unit ball of an arbitrary complex inner product space:
  `Complex.norm_le_of_mapsTo_unitBall_zero`, `Complex.norm_ballAutomorphism_map_le`, and
  `Complex.one_sub_norm_sq_div_le_of_mapsTo_unitBall`.
* Spherical mean value property and monotonicity of Hardy `L^p` means (`p > 0`) in one and
  several complex variables: `Complex.integral_unitSphereMeasure_smul_holomorphic`,
  `Complex.circleAverage_norm_rpow_mono_pos`, and `Complex.unitSphereMeasure_norm_rpow_mono`.
* Pointwise Hardy growth, Poisson–Szegő, and subharmonic `p₀`-convexity interpolation bounds:
  `Complex.norm_eval_rpow_le_integral_unitSphereMeasure_rpow`,
  `Complex.norm_eval_rpow_le_integral_poissonSzego`, and
  `Complex.unitSphereMeasure_rpow_sq_mul_le_rpow`.
* Reproducing formula in weighted Bergman spaces `Complex.weightedBergman_reproducing`.
* Cauchy derivative estimate `Complex.norm_fderiv_le_of_uniform_bound_on_ball` and Montel's
  normal-families theorem `Complex.montel_unitBall`.

## Main declarations

* `Complex.norm_le_of_mapsTo_unitBall_zero`, `Complex.norm_ballAutomorphism_map_le`,
  `Complex.one_sub_norm_sq_div_le_of_mapsTo_unitBall`.
* `Complex.integral_unitSphereMeasure_smul_holomorphic`,
  `Complex.circleAverage_norm_rpow_mono_pos`, `Complex.unitSphereMeasure_norm_rpow_mono`.
* `Complex.norm_eval_rpow_le_integral_unitSphereMeasure_rpow`,
  `Complex.norm_eval_rpow_le_integral_poissonSzego`,
  `Complex.unitSphereMeasure_rpow_sq_mul_le_rpow`.
* `Complex.weightedBergman_reproducing`.
* `Complex.norm_fderiv_le_of_uniform_bound_on_ball`, `Complex.montel_unitBall`.

## References

* Hongxin Chen, Xuejun Zhang, *Composition Operators on $\bf H^{p,q,s}(B_{n})$ of $\bf
  \mathbb{C}^{n}$*, arXiv:2505.08661 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Complex

/-! ### 1. Schwarz–Pick estimates on the unit ball -/

section SchwarzPick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Schwarz lemma on the unit ball** of a complex inner product space: if `φ` is holomorphic on
`ball (0 : E) 1`, maps `ball (0 : E) 1` into itself, and fixes `0`, then `‖φ z‖ ≤ ‖z‖`. -/
theorem norm_le_of_mapsTo_unitBall_zero {φ : E → E}
    (hdiff : DifferentiableOn ℂ φ (Metric.ball (0 : E) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : E) 1) (Metric.ball (0 : E) 1))
    (h0 : φ 0 = 0) {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖φ z‖ ≤ ‖z‖ :=
  norm_le_norm_of_mapsTo_ball hdiff (hmaps.mono_right ball_subset_closedBall) h0
    (mem_ball_zero_iff.mp hz)

/-- **Schwarz–Pick lemma on the unit ball** of a complex inner product space: every holomorphic
self-map `φ` of `ball (0 : E) 1` contracts the pseudohyperbolic distance
`‖ballAutomorphism · ·‖`. -/
theorem norm_ballAutomorphism_map_le {φ : E → E}
    (hdiff : DifferentiableOn ℂ φ (Metric.ball (0 : E) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : E) 1) (Metric.ball (0 : E) 1))
    {w z : E} (hw : w ∈ Metric.ball (0 : E) 1) (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖ballAutomorphism (φ w) (φ z)‖ ≤ ‖ballAutomorphism w z‖ := by
  have hφw : φ w ∈ ball (0 : E) 1 := hmaps hw
  let g : E → E := ballAutomorphism (φ w) ∘ φ ∘ ballAutomorphism w
  have hg_diff : DifferentiableOn ℂ g (ball (0 : E) 1) :=
    ((differentiableOn_ballAutomorphism hφw).comp hdiff hmaps).comp
      (differentiableOn_ballAutomorphism hw) (mapsTo_ballAutomorphism hw)
  have hg_maps : MapsTo g (ball (0 : E) 1) (ball (0 : E) 1) :=
    ((mapsTo_ballAutomorphism hφw).comp hmaps).comp (mapsTo_ballAutomorphism hw)
  have hg0 : g 0 = 0 := by simp [g, ballAutomorphism_zero, ballAutomorphism_self]
  have hle := norm_le_of_mapsTo_unitBall_zero hg_diff hg_maps hg0 (mapsTo_ballAutomorphism hw hz)
  have hinvol : ballAutomorphism w (ballAutomorphism w z) = z :=
    ballAutomorphism_invol (mem_ball_zero_iff.mp hw) (mem_ball_zero_iff.mp hz).le
  simpa [g, hinvol] using hle

/-- **Boundary distortion bound** for holomorphic self-maps of `ball (0 : E) 1`:
`(1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2) ≤ (1 + ‖φ 0‖) / (1 - ‖φ 0‖)`. -/
theorem one_sub_norm_sq_div_le_of_mapsTo_unitBall {φ : E → E}
    (hdiff : DifferentiableOn ℂ φ (Metric.ball (0 : E) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : E) 1) (Metric.ball (0 : E) 1))
    {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    (1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2) ≤ (1 + ‖φ 0‖) / (1 - ‖φ 0‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h0_mem : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self zero_lt_one
  have hφ0_lt : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps h0_mem)
  have hφz_lt : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
  have hsp := norm_ballAutomorphism_map_le hdiff hmaps h0_mem hz
  have h1_φ : 1 - ‖ballAutomorphism (φ 0) (φ z)‖ ^ 2 =
      (1 - ‖φ 0‖ ^ 2) * (1 - ‖φ z‖ ^ 2) / ‖1 - ⟪φ 0, φ z⟫_ℂ‖ ^ 2 :=
    one_sub_norm_sq_ballAutomorphism hφ0_lt hφz_lt
  have h1_0 : 1 - ‖ballAutomorphism (0 : E) z‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
    simpa using one_sub_norm_sq_ballAutomorphism (w := (0 : E)) (by simp) hz_lt
  have hsq_le : 1 - ‖z‖ ^ 2 ≤
      (1 - ‖φ 0‖ ^ 2) * (1 - ‖φ z‖ ^ 2) / ‖1 - ⟪φ 0, φ z⟫_ℂ‖ ^ 2 := by
    rw [← h1_0, ← h1_φ]
    nlinarith [norm_nonneg (ballAutomorphism (φ 0) (φ z)),
      norm_nonneg (ballAutomorphism (0 : E) z), hsp]
  have h1φz_pos : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [norm_nonneg (φ z)]
  have hdiv1 : (1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2) ≤
      (1 - ‖φ 0‖ ^ 2) / ‖1 - ⟪φ 0, φ z⟫_ℂ‖ ^ 2 := by
    rw [div_le_iff₀ h1φz_pos]
    linarith [show (1 - ‖φ 0‖ ^ 2) * (1 - ‖φ z‖ ^ 2) / ‖1 - ⟪φ 0, φ z⟫_ℂ‖ ^ 2 =
      (1 - ‖φ 0‖ ^ 2) / ‖1 - ⟪φ 0, φ z⟫_ℂ‖ ^ 2 * (1 - ‖φ z‖ ^ 2) by ring]
  have hden_lb : 1 - ‖φ 0‖ ≤ ‖1 - ⟪φ 0, φ z⟫_ℂ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ⟪φ 0, φ z⟫_ℂ
    rw [norm_one] at htri
    nlinarith [norm_inner_le_norm (𝕜 := ℂ) (φ 0) (φ z), norm_nonneg (φ 0), norm_nonneg (φ z)]
  have h1φ0_pos : 0 < 1 - ‖φ 0‖ := sub_pos.mpr hφ0_lt
  have hdiv2 : (1 - ‖φ 0‖ ^ 2) / ‖1 - ⟪φ 0, φ z⟫_ℂ‖ ^ 2 ≤ (1 + ‖φ 0‖) / (1 - ‖φ 0‖) := by
    calc (1 - ‖φ 0‖ ^ 2) / ‖1 - ⟪φ 0, φ z⟫_ℂ‖ ^ 2
        ≤ (1 - ‖φ 0‖ ^ 2) / (1 - ‖φ 0‖) ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith [norm_nonneg (φ 0)]) (pow_pos h1φ0_pos 2)
            (pow_le_pow_left₀ h1φ0_pos.le hden_lb 2)
      _ = (1 + ‖φ 0‖) / (1 - ‖φ 0‖) := by field_simp [h1φ0_pos.ne']; ring
  exact hdiv1.trans hdiv2

end SchwarzPick

/-! ### 2. Spherical slice averaging, mean value property, and Hardy monotonicity -/

section MeanValueAndHardy

private lemma sphere_smul_mem_closedBall {n : ℕ} {r : ℝ}
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    z • (ξ : EuclideanSpace ℂ (Fin n)) ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r := by
  rw [mem_closedBall_zero_iff] at hz ⊢
  rwa [norm_smul, norm_eq_of_mem_sphere ξ, mul_one]

private lemma sphere_smul_mem_ball {n : ℕ} {r : ℝ} (hr : r ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    z • (ξ : EuclideanSpace ℂ (Fin n)) ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one]
  exact hz.trans_le hr

private lemma integral_unitSphereMeasure_smul_eq_integral_circleAverage
    {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : EuclideanSpace ℂ (Fin n) → F} {r : ℝ} (hr0 : 0 ≤ r)
    (hg : ContinuousOn g (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r)) :
    Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          Real.circleAverage (fun z : ℂ ↦ g (z • (ξ : EuclideanSpace ℂ (Fin n)))) 0 r)
        (unitSphereMeasure n) ∧
      ∫ ξ, g (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) =
        ∫ ξ, Real.circleAverage (fun z : ℂ ↦ g (z • (ξ : EuclideanSpace ℂ (Fin n)))) 0 r
          ∂(unitSphereMeasure n) := by
  let S := Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have _ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  let Φ : ℝ × S → F := fun p ↦ g ((circleMap 0 r p.1) • (p.2 : EuclideanSpace ℂ (Fin n)))
  have hΦ_cont : ContinuousOn Φ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ univ) := by
    have hmap : Continuous (fun p : ℝ × S ↦
        (circleMap 0 r p.1) • (p.2 : EuclideanSpace ℂ (Fin n))) :=
      (continuous_circleMap 0 r).fst'.smul continuous_subtypeVal.snd'
    refine hg.comp hmap.continuousOn fun p _ ↦ sphere_smul_mem_closedBall ?_ p.2
    rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]
  have hΦ_int : Integrable Φ (μ.prod (unitSphereMeasure n)) := by
    have hIcc : IntegrableOn Φ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ univ)
        (volume.prod (unitSphereMeasure n)) :=
      hΦ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
    have hIoc : IntegrableOn Φ (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ univ)
        (volume.prod (unitSphereMeasure n)) :=
      hIcc.mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hIoc
    exact hIoc
  have havg_int : Integrable (fun ξ : S ↦
      Real.circleAverage (fun z : ℂ ↦ g (z • (ξ : EuclideanSpace ℂ (Fin n)))) 0 r)
      (unitSphereMeasure n) := by
    have hright : Integrable (fun ξ : S ↦ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), Φ (θ, ξ))
        (unitSphereMeasure n) := hΦ_int.integral_prod_right
    have heq : (fun ξ : S ↦ Real.circleAverage
        (fun z : ℂ ↦ g (z • (ξ : EuclideanSpace ℂ (Fin n)))) 0 r) =
        fun ξ : S ↦ (2 * Real.pi)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), Φ (θ, ξ) := by
      ext ξ
      rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [heq]
    exact hright.smul (2 * Real.pi)⁻¹
  refine ⟨havg_int, ?_⟩
  have hrot : ∀ θ : ℝ,
      ∫ ξ : S, g (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) =
        ∫ ξ : S, Φ (θ, ξ) ∂(unitSphereMeasure n) := fun θ ↦ by
    have hζ : ‖circleMap 0 1 θ‖ = 1 := by simp
    rw [← integral_unitSphereMeasure_smul_unit (n := n) hζ
      (fun x : EuclideanSpace ℂ (Fin n) ↦ g (r • x))]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [Φ]
    have hsmul : r • (circleMap 0 1 θ • (ξ : EuclideanSpace ℂ (Fin n))) =
        circleMap 0 r θ • (ξ : EuclideanSpace ℂ (Fin n)) := by
      rw [← Complex.coe_smul r, smul_smul]; simp [circleMap]
    rw [hsmul]
  have hfub : (2 * Real.pi)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        (∫ ξ : S, Φ (θ, ξ) ∂(unitSphereMeasure n)) =
      ∫ ξ : S, Real.circleAverage (fun z : ℂ ↦ g (z • (ξ : EuclideanSpace ℂ (Fin n)))) 0 r
        ∂(unitSphereMeasure n) := by
    rw [← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  calc ∫ ξ : S, g (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n)
      = (2 * Real.pi)⁻¹ • ∫ _θ in Ioc (0 : ℝ) (2 * Real.pi),
          (∫ ξ : S, g (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n)) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal Real.two_pi_pos.le, ← smul_assoc, smul_eq_mul,
            inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    _ = (2 * Real.pi)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (∫ ξ : S, Φ (θ, ξ) ∂(unitSphereMeasure n)) := by
          congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ hrot θ
    _ = ∫ ξ : S, Real.circleAverage (fun z : ℂ ↦ g (z • (ξ : EuclideanSpace ℂ (Fin n)))) 0 r
          ∂(unitSphereMeasure n) := hfub

/-- **Spherical mean value property** for holomorphic functions on the complex unit ball:
for `n ≥ 1` and `0 ≤ r < 1`, the average of `h (r • ξ)` over `S_n` equals `h 0`. -/
theorem integral_unitSphereMeasure_smul_holomorphic {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ ξ, h (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) = h 0 := by
  have hsub : closedBall (0 : EuclideanSpace ℂ (Fin n)) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have havg := integral_unitSphereMeasure_smul_eq_integral_circleAverage hr0
    (hh.continuousOn.mono hsub)
  rw [havg.2]
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      Real.circleAverage (fun z : ℂ ↦ h (z • (ξ : EuclideanSpace ℂ (Fin n)))) 0 r = h 0 := by
    intro ξ
    have hdiff_ξ : DifferentiableOn ℂ (fun z : ℂ ↦ h (z • (ξ : EuclideanSpace ℂ (Fin n))))
        (ball (0 : ℂ) 1) :=
      hh.comp (differentiable_id.smul_const _).differentiableOn
        fun z hz ↦ sphere_smul_mem_ball le_rfl hz ξ
    have hdc : DiffContOnCl ℂ (fun z : ℂ ↦ h (z • (ξ : EuclideanSpace ℂ (Fin n))))
        (ball (0 : ℂ) |r|) := by
      rw [abs_of_nonneg hr0]
      exact ⟨hdiff_ξ.mono (ball_subset_ball hr1.le),
        hdiff_ξ.continuousOn.mono
          (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr1))⟩
    simpa using hdc.circleAverage
  simp_rw [hpt]
  simp [Measure.real_def]

private lemma blaschkeFactor_norm_sq_diff (R : ℝ) (u z : ℂ) :
    ‖(R : ℂ) ^ 2 - star u * z‖ ^ 2 - ‖(R : ℂ) * (z - u)‖ ^ 2 =
      (R ^ 2 - ‖u‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) := by
  have hsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, hsq]
  simp only [star_sub, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

private lemma eqOn_of_eventuallyEq_codiscreteWithin_open {U : Set ℂ} (hU : IsOpen U)
    {f g : ℂ → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (heq : f =ᶠ[codiscreteWithin U] g) :
    EqOn f g U := by
  intro x hx
  have hev_raw := (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp heq) x hx
  have hU_nhds : U ∈ 𝓝[≠] x := nhdsWithin_le_nhds (hU.mem_nhds hx)
  have hev : ∀ᶠ z in 𝓝[≠] x, f z = g z := by
    filter_upwards [hev_raw, hU_nhds] with z hz hzU
    exact hz hzU
  have hf_t : Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
    (hf.continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  have hg_t : Tendsto g (𝓝[≠] x) (𝓝 (g x)) :=
    (hg.continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hf_t.congr' hev) hg_t

private lemma norm_cpow_ofReal_exponent_ne_zero {z : ℂ} (hz : z ≠ 0) (a : ℝ) :
    ‖z ^ (a : ℂ)‖ = ‖z‖ ^ a := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma differentiableOn_finset_prod {U : Set ℂ} (F : Finset ℂ) (φ : ℂ → ℂ → ℂ)
    (hφ : ∀ u ∈ F, DifferentiableOn ℂ (φ u) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ u ∈ F, φ u z) U := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert u s hus ih =>
      have heq : (fun z ↦ ∏ v ∈ insert u s, φ v z) = fun z ↦ φ u z * ∏ v ∈ s, φ v z := by
        ext z; exact Finset.prod_insert hus
      rw [heq]
      exact (hφ u (Finset.mem_insert_self u s)).mul
        (ih fun v hv ↦ hφ v (Finset.mem_insert_of_mem hv))

private lemma circleAverage_norm_rpow_mono_pos_of_ne_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {p : ℝ} (hp : 0 < p)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) (hr₂ : r₂ < 1)
    (hne : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, f z₀ ≠ 0) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₁ ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₂ := by
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := hf.analyticOnNhd isOpen_ball
  have hord_ne_top : ∀ u ∈ ball (0 : ℂ) 1, analyticOrderAt f u ≠ ⊤ := by
    intro u hu htop
    have hzero := hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hu (analyticOrderAt_eq_top.mp htop)
    obtain ⟨z₀, hz₀, hfz₀⟩ := hne
    exact hfz₀ (hzero hz₀)
  let S : ℝ := (r₂ + 1) / 2
  have hr₂S : r₂ < S := by dsimp [S]; linarith
  have hS1 : S < 1 := by dsimp [S]; linarith
  have hS_sub : closedBall (0 : ℂ) S ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hS1
  have hf_S : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) S) := hf_an.mono hS_sub
  let Z : Set ℂ := {u ∈ closedBall (0 : ℂ) S | f u = 0}
  have hZ_sub : Z ⊆ (MeromorphicOn.divisor f (closedBall (0 : ℂ) S)).support := by
    intro u ⟨huS, hfu⟩
    have hu_ball : u ∈ ball (0 : ℂ) 1 := hS_sub huS
    have hu_an : AnalyticAt ℂ f u := hf_an u hu_ball
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hord_ne_top u hu_ball)
    have hm_nz : m ≠ 0 := by
      intro hm0
      have h0 : analyticOrderAt f u = 0 := by rw [← hm, hm0]; rfl
      exact (hu_an.analyticOrderAt_ne_zero.mpr hfu) h0
    rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply hf_S huS, ← hm]
    change ((m : ℤ) : WithTop ℤ).untop₀ ≠ 0
    rw [WithTop.untop₀_coe]
    exact Int.natCast_ne_zero.mpr hm_nz
  have hZ_fin : Z.Finite :=
    ((MeromorphicOn.divisor f (closedBall (0 : ℂ) S)).finiteSupport
      (isCompact_closedBall 0 S)).subset hZ_sub
  let T : Set ℝ := ((norm '' Z) ∩ Ioi r₂) ∪ {S}
  have hT_fin : T.Finite := ((hZ_fin.image norm).inter_of_left _).union (finite_singleton S)
  have hT_ne : hT_fin.toFinset.Nonempty := ⟨S, hT_fin.mem_toFinset.mpr (Or.inr rfl)⟩
  let r_next : ℝ := hT_fin.toFinset.min' hT_ne
  have hr_next_mem : r_next ∈ T := hT_fin.mem_toFinset.mp (Finset.min'_mem _ hT_ne)
  have hr₂_next : r₂ < r_next := by
    rcases hr_next_mem with ⟨_, hgt⟩ | hS
    · exact hgt
    · rw [hS]; exact hr₂S
  have hr_next_le_S : r_next ≤ S :=
    Finset.min'_le _ S (hT_fin.mem_toFinset.mpr (Or.inr rfl))
  have hbound : ∀ R ∈ Ioo r₂ r_next,
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₁ ≤
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 R := by
    intro R hR
    have hr₂R : r₂ < R := hR.1
    have hR_next : R < r_next := hR.2
    have hR_pos : 0 < R := lt_of_le_of_lt (hr₁.trans hlt.le) hr₂R
    let Z_in : Set ℂ := {u ∈ Z | ‖u‖ < R}
    have hZ_in_fin : Z_in.Finite := hZ_fin.subset (Set.sep_subset Z _)
    let T' : Set ℝ := {r_next} ∪ (fun u : ℂ ↦ R ^ 2 / ‖u‖) '' {u ∈ Z_in | u ≠ 0}
    have hT'_fin : T'.Finite :=
      (finite_singleton r_next).union ((hZ_in_fin.subset (Set.sep_subset Z_in _)).image _)
    have hT'_ne : hT'_fin.toFinset.Nonempty :=
      ⟨r_next, hT'_fin.mem_toFinset.mpr (Or.inl rfl)⟩
    let u_min : ℝ := hT'_fin.toFinset.min' hT'_ne
    have hu_min_mem : u_min ∈ T' := hT'_fin.mem_toFinset.mp (Finset.min'_mem _ hT'_ne)
    have hR_umin : R < u_min := by
      rcases hu_min_mem with hrn | ⟨u, ⟨hu_in, hu0⟩, hu_eq⟩
      · rwa [hrn]
      · rw [← hu_eq]
        have hu_lt : ‖u‖ < R := hu_in.2
        rw [lt_div_iff₀ (norm_pos_iff.mpr hu0)]
        nlinarith
    have hu_min_le : u_min ≤ r_next :=
      Finset.min'_le _ r_next (hT'_fin.mem_toFinset.mpr (Or.inl rfl))
    let R' : ℝ := (R + u_min) / 2
    have hRR' : R < R' := by dsimp [R']; linarith
    have hR'_umin : R' < u_min := by dsimp [R']; linarith
    have hR'_pos : 0 < R' := hR_pos.trans hRR'
    have hR'_next : R' < r_next := hR'_umin.trans_le hu_min_le
    have hR'_1 : R' < 1 := hR'_next.trans (hr_next_le_S.trans_lt hS1)
    let U : Set ℂ := ball (0 : ℂ) R'
    have hU_sub : U ⊆ ball (0 : ℂ) 1 := ball_subset_ball hR'_1.le
    have hf_U_an : AnalyticOnNhd ℂ f U := hf_an.mono hU_sub
    have h₁f : MeromorphicOn f U := hf_U_an.meromorphicOn
    have h₂f : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := fun u ↦ by
      rw [(hf_U_an u.val u.property).meromorphicOrderAt_eq]
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hord_ne_top u.val (hU_sub u.property))
      rw [← hm]
      change ((m : ℤ) : WithTop ℤ) ≠ ⊤
      exact WithTop.coe_ne_top
    have h₃f : (MeromorphicOn.divisor f U).support.Finite :=
      MeromorphicOn.divisor_ball_support_finite
        (hf_an.mono (closedBall_subset_ball hR'_1)).meromorphicOn
    obtain ⟨g, hg_an, hg_ne, hf_eq_codisc⟩ := MeromorphicOn.extract_zeros_poles h₁f h₂f h₃f
    let D := MeromorphicOn.divisor f U
    let F : Finset ℂ := h₃f.toFinset
    have hD_nonneg : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_U_an
    have hF_sub : ∀ u ∈ F, u ∈ Z_in := by
      intro u hu
      have hu_supp : u ∈ D.support := h₃f.mem_toFinset.mp hu
      have huU : u ∈ U := D.supportWithinDomain hu_supp
      have hfu : f u = 0 := by
        by_contra hnz
        have h0 : analyticOrderAt f u = 0 := (hf_U_an u huU).analyticOrderAt_eq_zero.mpr hnz
        exact (Function.mem_support.mp hu_supp)
          (by rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf_U_an huU, h0]; simp)
      have huS : u ∈ closedBall (0 : ℂ) S := by
        rw [mem_closedBall_zero_iff]
        exact (mem_ball_zero_iff.mp huU).le.trans (hR'_next.le.trans hr_next_le_S)
      have huZ : u ∈ Z := ⟨huS, hfu⟩
      have hu_le_r2 : ‖u‖ ≤ r₂ := by
        by_contra hgt
        push Not at hgt
        have hle : r_next ≤ ‖u‖ :=
          Finset.min'_le _ ‖u‖ (hT_fin.mem_toFinset.mpr (Or.inl ⟨⟨u, huZ, rfl⟩, hgt⟩))
        exact not_lt_of_ge hle ((mem_ball_zero_iff.mp huU).trans hR'_next)
      exact ⟨huZ, hu_le_r2.trans_lt hr₂R⟩
    have hprod_mul_le : ∀ u ∈ F, R' * ‖u‖ < R ^ 2 := by
      intro u hu
      have hu_in := hF_sub u hu
      by_cases hu0 : u = 0
      · subst hu0; simp [pow_pos hR_pos 2]
      · have hle : u_min ≤ R ^ 2 / ‖u‖ := Finset.min'_le _ (R ^ 2 / ‖u‖)
          (hT'_fin.mem_toFinset.mpr (Or.inr ⟨u, ⟨hu_in, hu0⟩, rfl⟩))
        rw [← lt_div_iff₀ (norm_pos_iff.mpr hu0)]
        exact hR'_umin.trans_le hle
    let d : ℂ → ℕ := fun u ↦ (D u).toNat
    have hd_eq : ∀ u, (d u : ℤ) = D u := fun u ↦ Int.toNat_of_nonneg (hD_nonneg u)
    have hf_eq_prod : ∀ z ∈ U, f z = (∏ u ∈ F, (z - u) ^ d u) * g z := by
      refine eqOn_of_eventuallyEq_codiscreteWithin_open isOpen_ball
        hf_U_an.continuousOn ((Continuous.continuousOn (by fun_prop)).mul hg_an.continuousOn) ?_
      have hsupp_sub :
          (fun u : ℂ ↦ (fun x : ℂ ↦ x - u) ^ D u).mulSupport ⊆ (F : Set ℂ) := by
        intro u hu
        rw [Function.mem_mulSupport] at hu
        exact h₃f.mem_toFinset.mpr fun h0 ↦ hu (by rw [h0, zpow_zero])
      filter_upwards [hf_eq_codisc] with z hz
      change f z = ((∏ᶠ u : ℂ, (fun x : ℂ ↦ x - u) ^ D u) • g) z at hz
      rw [hz, finprod_eq_prod_of_mulSupport_subset _ hsupp_sub]
      simp only [smul_eq_mul, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, ← hd_eq, zpow_natCast]
    let B : ℂ → ℂ := fun z ↦
      ∏ u ∈ F, (((R : ℂ) * (z - u)) / ((R : ℂ) ^ 2 - star u * z)) ^ d u
    let G : ℂ → ℂ := fun z ↦
      (∏ u ∈ F, (((R : ℂ) ^ 2 - star u * z) / (R : ℂ)) ^ d u) * g z
    have hden_ne : ∀ u ∈ F, ∀ z ∈ U, (R : ℂ) ^ 2 - star u * z ≠ 0 := by
      intro u hu z hz h0
      have hlt_norm : ‖star u * z‖ < R ^ 2 := by
        rw [norm_mul, norm_star]
        calc ‖u‖ * ‖z‖ ≤ ‖u‖ * R' :=
              mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg u)
          _ = R' * ‖u‖ := mul_comm _ _
          _ < R ^ 2 := hprod_mul_le u hu
      have heq_norm : ‖(R : ℂ) ^ 2‖ = ‖star u * z‖ := by rw [sub_eq_zero.mp h0]
      rw [Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at heq_norm
      linarith
    have hf_fac : ∀ z ∈ U, f z = B z * G z := by
      intro z hz
      rw [hf_eq_prod z hz]
      dsimp only [B, G]
      rw [← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      rw [← mul_pow]
      congr 1
      have h1 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have h2 : (R : ℂ) ^ 2 - star u * z ≠ 0 := hden_ne u hu z hz
      rw [div_mul_div_cancel₀ h2, mul_div_cancel_left₀ _ h1]
    have hG_diff : DifferentiableOn ℂ G U := by
      refine (differentiableOn_finset_prod F _ fun u _ ↦ ?_).mul hg_an.differentiableOn
      exact (((differentiableOn_const _).sub
        ((differentiableOn_const _).mul differentiableOn_id)).div_const _).pow _
    have hG_ne : ∀ z ∈ U, G z ≠ 0 := fun z hz ↦
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun u hu ↦ pow_ne_zero _
        (div_ne_zero (hden_ne u hu z hz) (Complex.ofReal_ne_zero.mpr hR_pos.ne')))
        (hg_ne ⟨z, hz⟩)
    obtain ⟨L, hL_diff, hLG⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
      ((convex_ball (0 : ℂ) R').isSimplyConnected (nonempty_ball.mpr hR'_pos))
      isOpen_ball hG_diff (by rintro ⟨z, hz, hz0⟩; exact hG_ne z hz hz0)
    let H : ℂ → ℂ := fun z ↦ Complex.exp (((p / 2 : ℝ) : ℂ) * L z)
    have hH_diff : DifferentiableOn ℂ H U := ((differentiableOn_const _).mul hL_diff).cexp
    have hHG_norm : ∀ z ∈ U, ‖H z‖ ^ (2 : ℝ) = ‖G z‖ ^ p := by
      intro z hz
      have hre : (((p / 2 : ℝ) : ℂ) * L z).re = (p / 2) * (L z).re := by simp [Complex.mul_re]
      rw [show ‖H z‖ = Real.exp ((p / 2) * (L z).re) by simp only [H, Complex.norm_exp, hre],
        show ‖G z‖ = Real.exp ((L z).re) by simp only [← hLG hz, Function.comp_apply,
          Complex.norm_exp],
        ← Real.exp_mul, ← Real.exp_mul]
      congr 1; ring
    let H₁ : ℂ → ℂ := fun w ↦ H ((R' : ℂ) * w)
    have hH₁_diff : DifferentiableOn ℂ H₁ (ball (0 : ℂ) 1) := by
      refine hH_diff.comp ((differentiable_const _).mul differentiable_id).differentiableOn ?_
      intro w hw
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR'_pos.le]
      nlinarith
    have _ : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
    have hmono_H₁ := DiskBergmanSpace.circleAverage_norm_rpow_mono (p := (2 : ℝ)) hH₁_diff
      (div_nonneg hr₁ hR'_pos.le)
      (div_le_div_of_nonneg_right (hlt.le.trans hr₂R.le) hR'_pos.le)
      ((div_lt_one hR'_pos).mpr hRR')
    have hca_scale : ∀ ρ : ℝ,
        Real.circleAverage (fun w ↦ ‖H₁ w‖ ^ (2 : ℝ)) 0 (ρ / R') =
          Real.circleAverage (fun z ↦ ‖H z‖ ^ (2 : ℝ)) 0 ρ := fun ρ ↦ by
      rw [Real.circleAverage_def, Real.circleAverage_def]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [H₁]
      have hcm : (R' : ℂ) * circleMap 0 (ρ / R') θ = circleMap 0 ρ θ := by
        simp only [circleMap, zero_add]
        rw [← mul_assoc, show (R' : ℂ) * ((ρ / R' : ℝ) : ℂ) = (ρ : ℂ) by
          rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hR'_pos.ne']]
      rw [hcm]
    rw [hca_scale r₁, hca_scale R] at hmono_H₁
    have hB_le : ∀ z ∈ closedBall (0 : ℂ) R, ‖B z‖ ≤ 1 := by
      intro z hz
      rw [show ‖B z‖ = ∏ u ∈ F, ‖(((R : ℂ) * (z - u)) /
        ((R : ℂ) ^ 2 - star u * z)) ^ d u‖ by simp [B]]
      refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun u hu ↦ ?_
      rw [norm_pow]
      refine pow_le_one₀ (norm_nonneg _) ?_
      have hden_pos : 0 < ‖(R : ℂ) ^ 2 - star u * z‖ :=
        norm_pos_iff.mpr (hden_ne u hu z (closedBall_subset_ball hRR' hz))
      rw [norm_div, div_le_one hden_pos]
      have hdiff := blaschkeFactor_norm_sq_diff R u z
      have hnn : 0 ≤ (R ^ 2 - ‖u‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) :=
        mul_nonneg (by nlinarith [(hF_sub u hu).2, norm_nonneg u])
          (by nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z])
      nlinarith [norm_nonneg ((R : ℂ) * (z - u)), norm_nonneg ((R : ℂ) ^ 2 - star u * z)]
    have hB_eq : ∀ z ∈ sphere (0 : ℂ) R, ‖B z‖ = 1 := by
      intro z hz
      rw [show ‖B z‖ = ∏ u ∈ F, ‖(((R : ℂ) * (z - u)) /
        ((R : ℂ) ^ 2 - star u * z)) ^ d u‖ by simp [B]]
      refine Finset.prod_eq_one fun u hu ↦ ?_
      have hden : ‖(R : ℂ) ^ 2 - star u * z‖ ≠ 0 := norm_ne_zero_iff.mpr
        (hden_ne u hu z (closedBall_subset_ball hRR' (sphere_subset_closedBall hz)))
      rw [norm_pow, norm_div, (div_eq_one_iff_eq hden).mpr ?_, one_pow]
      have hdiff := blaschkeFactor_norm_sq_diff R u z
      rw [mem_sphere_zero_iff_norm.mp hz, sub_self, mul_zero, sub_eq_zero] at hdiff
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdiff.symm
    have hr₁_le : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₁ ≤
        Real.circleAverage (fun z ↦ ‖H z‖ ^ (2 : ℝ)) 0 r₁ := by
      have hsub₁ : sphere (0 : ℂ) |r₁| ⊆ U := by
        rw [abs_of_nonneg hr₁]
        exact sphere_subset_closedBall.trans
          (closedBall_subset_ball ((hlt.trans hr₂R).trans hRR'))
      have hci_f : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) 0 r₁ :=
        ((hf.continuousOn.mono (hsub₁.trans hU_sub)).norm.rpow_const
          fun _ _ ↦ Or.inr hp.le).circleIntegrable'
      have hci_H : CircleIntegrable (fun z ↦ ‖H z‖ ^ (2 : ℝ)) 0 r₁ :=
        ((hH_diff.continuousOn.mono hsub₁).norm.rpow_const
          fun _ _ ↦ Or.inr (by norm_num)).circleIntegrable'
      refine Real.circleAverage_mono hci_f hci_H fun z hz ↦ ?_
      have hzU : z ∈ U := hsub₁ hz
      have hzR : z ∈ closedBall (0 : ℂ) R := by
        rw [mem_sphere_zero_iff_norm, abs_of_nonneg hr₁] at hz
        rw [mem_closedBall_zero_iff, hz]
        exact hlt.le.trans hr₂R.le
      rw [hf_fac z hzU, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← hHG_norm z hzU]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_le_one (norm_nonneg _) (hB_le z hzR) hp.le)
    have hR_eq : Real.circleAverage (fun z ↦ ‖H z‖ ^ (2 : ℝ)) 0 R =
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 R := by
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      rw [abs_of_pos hR_pos] at hz
      have hzU : z ∈ U := closedBall_subset_ball hRR' (sphere_subset_closedBall hz)
      rw [hf_fac z hzU, norm_mul, hB_eq z hz, one_mul, hHG_norm z hzU]
    exact (hr₁_le.trans hmono_H₁).trans_eq hR_eq
  have hcont_ca : ContinuousOn (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0) (Ico 0 1) := by
    refine Real.ContinuousOn.circleAverage ?_ (fun r hr ↦ hr.1)
    have hset : {z : ℂ | ‖z - 0‖ ∈ Ico (0 : ℝ) 1} = ball (0 : ℂ) 1 := by
      ext z; simp [norm_nonneg]
    rw [hset]
    exact hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le
  have htend : Tendsto (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0)
      (𝓝[Ioi r₂] r₂) (𝓝 (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₂)) := by
    refine (hcont_ca.continuousWithinAt ⟨hr₁.trans hlt.le, hr₂⟩).mono_left ?_
    rw [nhdsWithin_le_iff]
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT hr₂) fun R hR ↦
      ⟨(hr₁.trans hlt.le).trans hR.1.le, hR.2⟩
  exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr₂_next) hbound)

/-- **Monotonicity of Hardy `L^p` circle averages** for `p > 0`: for `f` holomorphic on the open
unit disc `ball (0 : ℂ) 1`, `r ↦ circleAverage (‖f ·‖ ^ p) 0 r` is nondecreasing on `[0, 1)`. -/
theorem circleAverage_norm_rpow_mono_pos {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {p : ℝ} (hp : 0 < p)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₁ ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₂ := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_cases hne : ∃ z₀ ∈ ball (0 : ℂ) 1, f z₀ ≠ 0
  · exact circleAverage_norm_rpow_mono_pos_of_ne_zero hf hp hr₁ hlt hr₂ hne
  · push Not at hne
    have hzero : ∀ r, 0 ≤ r → r < 1 →
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = 0 := fun r hr0 hr1 ↦ by
      refine Real.circleAverage_const_on_circle fun z hz ↦ ?_
      rw [mem_sphere_zero_iff_norm, abs_of_nonneg hr0] at hz
      simp [hne z (mem_ball_zero_iff.mpr (hz ▸ hr1)), Real.zero_rpow hp.ne']
    rw [hzero r₁ hr₁ (hlt.trans hr₂), hzero r₂ (hr₁.trans hlt.le) hr₂]

/-- **Monotonicity of Hardy `L^p` spherical means** on `B_n` for `p > 0` (`n ≥ 1`):
`r ↦ ∫ ξ, ‖h (r • ξ)‖ ^ p ∂(unitSphereMeasure n)` is nondecreasing on `[0, 1)`. -/
theorem unitSphereMeasure_norm_rpow_mono {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    {p : ℝ} (hp : 0 < p) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    ∫ ξ, ‖h (r₁ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) ≤
      ∫ ξ, ‖h (r₂ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) := by
  have hg_cont : ∀ r, 0 ≤ r → r < 1 →
      ContinuousOn (fun x : EuclideanSpace ℂ (Fin n) ↦ ‖h x‖ ^ p) (closedBall 0 r) :=
    fun r _ hr1 ↦ (hh.continuousOn.mono (closedBall_subset_ball hr1)).norm.rpow_const
      fun _ _ ↦ Or.inr hp.le
  have h1 := integral_unitSphereMeasure_smul_eq_integral_circleAverage hr₁
    (hg_cont r₁ hr₁ (h12.trans_lt hr₂))
  have h2 := integral_unitSphereMeasure_smul_eq_integral_circleAverage (hr₁.trans h12)
    (hg_cont r₂ (hr₁.trans h12) hr₂)
  rw [h1.2, h2.2]
  refine integral_mono h1.1 h2.1 fun ξ ↦ ?_
  have hdiff_ξ : DifferentiableOn ℂ (fun z : ℂ ↦ h (z • (ξ : EuclideanSpace ℂ (Fin n))))
      (ball (0 : ℂ) 1) :=
    hh.comp (differentiable_id.smul_const _).differentiableOn
      fun z hz ↦ sphere_smul_mem_ball le_rfl hz ξ
  exact circleAverage_norm_rpow_mono_pos hdiff_ξ hp hr₁ h12 hr₂

end MeanValueAndHardy

/-! ### 3. Pointwise Hardy growth and `p₀`-convexity interpolation -/

section HardyGrowth

private lemma one_sub_inner_re_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    0 < (1 - ⟪a, z⟫_ℂ).re := by
  have hle : (⟪a, z⟫_ℂ).re ≤ ‖⟪a, z⟫_ℂ‖ := Complex.re_le_norm _
  have hcs : ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
  have hre : (1 - ⟪a, z⟫_ℂ).re = 1 - (⟪a, z⟫_ℂ).re := by simp
  nlinarith [norm_nonneg a, norm_nonneg z]

private lemma one_sub_inner_mem_slitPlane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ⟪a, z⟫_ℂ ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_inner_re_pos ha hz))

private lemma norm_zero_rpow_le_integral_unitSphereMeasure_rpow {n : ℕ} [NeZero n]
    {K : EuclideanSpace ℂ (Fin n) → ℂ}
    (hK_diff : DifferentiableOn ℂ K (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    (hK_cont : ContinuousOn K (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1))
    {p : ℝ} (hp : 0 < p) :
    ‖K 0‖ ^ p ≤ ∫ ξ, ‖K (ξ : EuclideanSpace ℂ (Fin n))‖ ^ p ∂(unitSphereMeasure n) := by
  have hmono_K : ∀ ρ ∈ Ico (0 : ℝ) 1,
      ‖K 0‖ ^ p ≤ ∫ ξ, ‖K (ρ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) := by
    intro ρ hρ
    have h0_eq : ∫ ξ, ‖K ((0 : ℝ) • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) =
        ‖K 0‖ ^ p := by simp [Measure.real_def]
    rw [← h0_eq]
    exact unitSphereMeasure_norm_rpow_mono hK_diff hp le_rfl hρ.1 hρ.2
  have havg_cont : ContinuousOn
      (fun ρ : ℝ ↦ ∫ ξ, ‖K (ρ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n))
      (Icc 0 1) := by
    have hKp_cont : ContinuousOn (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖K z‖ ^ p)
        (closedBall 0 1) :=
      hK_cont.norm.rpow_const fun _ _ ↦ Or.inr hp.le
    have hc := ContinuousOn.integral_toSphere_smul
      (μ := (volume : Measure (EuclideanSpace ℂ (Fin n)))) hKp_cont
    have heq :
        (fun ρ : ℝ ↦ ∫ ξ, ‖K (ρ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n)) =
          fun ρ : ℝ ↦ ((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere.real univ)⁻¹ *
            ∫ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
              ‖K (ρ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂volume.toSphere := by
      ext ρ
      rw [unitSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
        smul_eq_mul]
    rw [heq]
    exact continuousOn_const.mul hc
  have hlim : Tendsto
      (fun ρ : ℝ ↦ ∫ ξ, ‖K (ρ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n))
      (𝓝[Ico 0 1] 1)
      (𝓝 (∫ ξ, ‖K ((1 : ℝ) • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n))) :=
    (havg_cont.continuousWithinAt ⟨zero_le_one, le_rfl⟩).mono_left
      (nhdsWithin_mono _ Ico_subset_Icc_self)
  have _ : NeBot (𝓝[Ico (0 : ℝ) 1] (1 : ℝ)) := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  simpa only [one_smul] using ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hmono_K)

/-- **Pointwise Hardy growth bound** on `B_n` (`n ≥ 1`, `p > 0`): for `0 < r < 1` and `‖w‖ < r`,
`‖h w‖ ^ p ≤ (1 - ‖(r⁻¹ : ℂ) • w‖ ^ 2) ^ (-n) * ∫ ξ, ‖h (r • ξ)‖ ^ p ∂σ(ξ)`. -/
theorem norm_eval_rpow_le_integral_unitSphereMeasure_rpow {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    {p : ℝ} (hp : 0 < p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {w : EuclideanSpace ℂ (Fin n)} (hw : ‖w‖ < r) :
    ‖h w‖ ^ p ≤ (1 - ‖(r⁻¹ : ℂ) • w‖ ^ 2) ^ (-(n : ℝ)) *
      ∫ ξ, ‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) := by
  let a : EuclideanSpace ℂ (Fin n) := (r⁻¹ : ℂ) • w
  have ha_norm : ‖a‖ < 1 := by
    dsimp only [a]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r⁻¹ * ‖w‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hw (inv_pos.mpr hr0)
      _ = 1 := inv_mul_cancel₀ hr0.ne'
  have ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := mem_ball_zero_iff.mpr ha_norm
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hra : (r : ℂ) • a = w := by
    dsimp only [a]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne'), one_smul]
  let H : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ h ((r : ℂ) • z)
  have h1_inv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hH_diff_r : DifferentiableOn ℂ H (ball (0 : EuclideanSpace ℂ (Fin n)) r⁻¹) := by
    refine hh.comp (differentiable_id.const_smul (r : ℂ)).differentiableOn ?_
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖z‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hz hr0
      _ = 1 := mul_inv_cancel₀ hr0.ne'
  have hH_diff_closed : ContinuousOn H (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    hH_diff_r.continuousOn.mono (closedBall_subset_ball h1_inv)
  let c : ℂ := ((-2 * (n : ℝ) / p : ℝ) : ℂ)
  let K : EuclideanSpace ℂ (Fin n) → ℂ :=
    fun z ↦ H (ballAutomorphism a z) * (1 - ⟪a, z⟫_ℂ) ^ c
  have hinner_diff : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ 1 - ⟪a, z⟫_ℂ) :=
    (differentiable_const 1).sub (innerSL ℂ a).differentiable
  have hK_diff : DifferentiableOn ℂ K (ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    ((hH_diff_r.mono (ball_subset_ball h1_inv.le)).comp
      (differentiableOn_ballAutomorphism ha) (mapsTo_ballAutomorphism ha)).mul
      fun z hz ↦ (hinner_diff.differentiableAt.cpow_const
        (one_sub_inner_mem_slitPlane ha_norm (mem_ball_zero_iff.mp hz).le)).differentiableWithinAt
  have hK_cont : ContinuousOn K (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    (hH_diff_closed.comp (continuousOn_ballAutomorphism_closedBall ha_norm)
      (mapsTo_ballAutomorphism_closedBall ha_norm)).mul
      (ContinuousOn.cpow_const hinner_diff.continuous.continuousOn
        fun z hz ↦ one_sub_inner_mem_slitPlane ha_norm (mem_closedBall_zero_iff.mp hz))
  have hK0 : K 0 = h w := by
    simp only [K, H, ballAutomorphism_zero, inner_zero_right, sub_zero, Complex.one_cpow, mul_one]
    exact congrArg h hra
  have hsphere_le : ‖h w‖ ^ p ≤
      ∫ ξ, ‖K (ξ : EuclideanSpace ℂ (Fin n))‖ ^ p ∂(unitSphereMeasure n) := by
    simpa only [hK0] using norm_zero_rpow_le_integral_unitSphereMeasure_rpow hK_diff hK_cont hp
  have hmul_le : (1 - ‖a‖ ^ 2) ^ n * ‖h w‖ ^ p ≤
      ∫ ξ, ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n *
        ‖H (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) := by
    calc (1 - ‖a‖ ^ 2) ^ n * ‖h w‖ ^ p
        ≤ (1 - ‖a‖ ^ 2) ^ n *
            ∫ ξ, ‖K (ξ : EuclideanSpace ℂ (Fin n))‖ ^ p ∂(unitSphereMeasure n) :=
          mul_le_mul_of_nonneg_left hsphere_le (pow_nonneg h1a_pos.le n)
      _ = ∫ ξ, (1 - ‖a‖ ^ 2) ^ n * ‖K (ξ : EuclideanSpace ℂ (Fin n))‖ ^ p
            ∂(unitSphereMeasure n) := (integral_const_mul _ _).symm
      _ = ∫ ξ, ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n *
            ‖H (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p
            ∂(unitSphereMeasure n) := by
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          have hξ : ‖(ξ : EuclideanSpace ℂ (Fin n))‖ ≤ 1 :=
            (mem_sphere_zero_iff_norm.mp ξ.property).le
          have hq_ne : 1 - ⟪a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ ≠ 0 :=
            Complex.slitPlane_ne_zero (one_sub_inner_mem_slitPlane ha_norm hξ)
          have hq_pos : 0 < ‖1 - ⟪a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ :=
            norm_pos_iff.mpr hq_ne
          have hrpow_p :
              (‖1 - ⟪a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-2 * (n : ℝ) / p)) ^ p =
                ((‖1 - ⟪a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n)⁻¹ := by
            rw [← Real.rpow_mul hq_pos.le,
              show (-2 * (n : ℝ) / p) * p = -((2 * n : ℕ) : ℝ) by
                push_cast; field_simp [hp.ne'],
              Real.rpow_neg hq_pos.le, Real.rpow_natCast, pow_mul]
          dsimp only [K]
          rw [norm_mul, norm_cpow_ofReal_exponent_ne_zero hq_ne (-2 * (n : ℝ) / p),
            Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg hq_pos.le _), hrpow_p, div_pow]
          ring
  let P : EuclideanSpace ℂ (Fin n) → ℝ := fun u ↦ ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, u⟫_ℂ‖ ^ 2) ^ n
  let g : EuclideanSpace ℂ (Fin n) → ℝ := fun u ↦ (P u)⁻¹ * ‖H u‖ ^ p
  have hLHS :
      ∫ ξ, P (ξ : EuclideanSpace ℂ (Fin n)) *
          ‖H (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) =
        ∫ ξ, g (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hξ : ‖(ξ : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp ξ.property).le
    have hden_ne : 1 - ⟪a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ ≠ 0 :=
      Complex.slitPlane_ne_zero (one_sub_inner_mem_slitPlane ha_norm hξ)
    have hnorm_sq : ‖1 - ⟪a, ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2 =
          (1 - ‖a‖ ^ 2) ^ 2 / ‖1 - ⟪a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2 := by
      rw [one_sub_inner_ballAutomorphism_self ha_norm hξ, norm_div, Complex.norm_real,
        Real.norm_of_nonneg h1a_pos.le, div_pow]
    have hP_inv : (P (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n))))⁻¹ =
        P (ξ : EuclideanSpace ℂ (Fin n)) := by
      dsimp only [P]
      rw [hnorm_sq, ← inv_pow]
      congr 1
      have hq_ne : ‖1 - ⟪a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_ne)
      field_simp [h1a_pos.ne', hq_ne]
    dsimp only [g]
    rw [hP_inv]
  have hRHS :
      ∫ η, P (η : EuclideanSpace ℂ (Fin n)) • g (η : EuclideanSpace ℂ (Fin n))
          ∂(unitSphereMeasure n) =
        ∫ η, ‖H (η : EuclideanSpace ℂ (Fin n))‖ ^ p ∂(unitSphereMeasure n) := by
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    have hη : ‖(η : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp η.property).le
    have hP_pos : 0 < P (η : EuclideanSpace ℂ (Fin n)) := pow_pos (div_pos h1a_pos (pow_pos
      (norm_pos_iff.mpr (Complex.slitPlane_ne_zero
        (one_sub_inner_mem_slitPlane ha_norm hη))) 2)) n
    dsimp only [g]
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hP_pos.ne', one_mul]
  have hmain : (1 - ‖a‖ ^ 2) ^ n * ‖h w‖ ^ p ≤
      ∫ η, ‖h (r • (η : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) := by
    calc (1 - ‖a‖ ^ 2) ^ n * ‖h w‖ ^ p
        ≤ ∫ ξ, P (ξ : EuclideanSpace ℂ (Fin n)) *
            ‖H (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p
            ∂(unitSphereMeasure n) := hmul_le
      _ = ∫ ξ, g (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n)))
            ∂(unitSphereMeasure n) := hLHS
      _ = ∫ η, P (η : EuclideanSpace ℂ (Fin n)) • g (η : EuclideanSpace ℂ (Fin n))
            ∂(unitSphereMeasure n) := integral_unitSphereMeasure_comp_ballAutomorphism ha g
      _ = ∫ η, ‖H (η : EuclideanSpace ℂ (Fin n))‖ ^ p ∂(unitSphereMeasure n) := hRHS
      _ = ∫ η, ‖h (r • (η : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) :=
          integral_congr_ae (ae_of_all _ fun η ↦ by simp only [H, Complex.coe_smul])
  rw [Real.rpow_neg h1a_pos.le, Real.rpow_natCast]
  calc ‖h w‖ ^ p
      = ((1 - ‖a‖ ^ 2) ^ n)⁻¹ * ((1 - ‖a‖ ^ 2) ^ n * ‖h w‖ ^ p) := by
        field_simp [(pow_pos h1a_pos n).ne']
    _ ≤ ((1 - ‖a‖ ^ 2) ^ n)⁻¹ *
          ∫ η, ‖h (r • (η : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)

/-- **Poisson–Szegő subharmonic `|h|^p` inequality** on `B_n` (`n ≥ 1`, `p > 0`): for
`0 < r < 1` and `‖w‖ < r`,
`‖h w‖ ^ p ≤ ∫ η, P_a(η) * ‖h (r • η)‖ ^ p ∂σ(η)` where `a = (r⁻¹ : ℂ) • w` and
`P_a(η) = ((1 - ‖a‖^2) / ‖1 - ⟪a, η⟫‖^2)^n`. -/
theorem norm_eval_rpow_le_integral_poissonSzego {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    {p : ℝ} (hp : 0 < p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {w : EuclideanSpace ℂ (Fin n)} (hw : ‖w‖ < r) :
    ‖h w‖ ^ p ≤
      ∫ η, ((1 - ‖(r⁻¹ : ℂ) • w‖ ^ 2) /
          ‖1 - ⟪(r⁻¹ : ℂ) • w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n *
        ‖h (r • (η : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) := by
  set a : EuclideanSpace ℂ (Fin n) := (r⁻¹ : ℂ) • w
  have ha_norm : ‖a‖ < 1 := by
    dsimp only [a]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r⁻¹ * ‖w‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hw (inv_pos.mpr hr0)
      _ = 1 := inv_mul_cancel₀ hr0.ne'
  have ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := mem_ball_zero_iff.mpr ha_norm
  have hra : (r : ℂ) • a = w := by
    dsimp only [a]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne'), one_smul]
  let H : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ h ((r : ℂ) • z)
  have h1_inv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hH_diff_r : DifferentiableOn ℂ H (ball (0 : EuclideanSpace ℂ (Fin n)) r⁻¹) := by
    refine hh.comp (differentiable_id.const_smul (r : ℂ)).differentiableOn ?_
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖z‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hz hr0
      _ = 1 := mul_inv_cancel₀ hr0.ne'
  have hH_closed : ContinuousOn H (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    hH_diff_r.continuousOn.mono (closedBall_subset_ball h1_inv)
  let K : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ H (ballAutomorphism a z)
  have hK_diff : DifferentiableOn ℂ K (ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    (hH_diff_r.mono (ball_subset_ball h1_inv.le)).comp
      (differentiableOn_ballAutomorphism ha) (mapsTo_ballAutomorphism ha)
  have hK_cont : ContinuousOn K (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    hH_closed.comp (continuousOn_ballAutomorphism_closedBall ha_norm)
      (mapsTo_ballAutomorphism_closedBall ha_norm)
  have hK0 : K 0 = h w := by simpa [K, H, ballAutomorphism_zero] using congrArg h hra
  have hstep1 : ‖h w‖ ^ p ≤
      ∫ ξ, ‖H (ballAutomorphism a (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p
        ∂(unitSphereMeasure n) := by
    simpa only [hK0] using norm_zero_rpow_le_integral_unitSphereMeasure_rpow hK_diff hK_cont hp
  have hstep2 := integral_unitSphereMeasure_comp_ballAutomorphism ha (fun u ↦ ‖H u‖ ^ p)
  have hstep3 :
      ∫ η, ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n •
          ‖H (η : EuclideanSpace ℂ (Fin n))‖ ^ p ∂(unitSphereMeasure n) =
        ∫ η, ((1 - ‖a‖ ^ 2) / ‖1 - ⟪a, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ 2) ^ n *
          ‖h (r • (η : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) :=
    integral_congr_ae (ae_of_all _ fun η ↦ by simp only [smul_eq_mul, H, Complex.coe_smul])
  exact hstep1.trans_eq (hstep2.trans hstep3)

/-- **Subharmonic `p₀`-convexity spherical mean interpolation** on `B_n` (`n ≥ 1`):
for `p > 0`, `0 < p₀ ≤ 1`, and `0 ≤ ρ < 1`,
`(1 - ρ^2)^((1 - p₀) n / p₀) ∫ ‖h (ρ^2 ξ)‖^p dσ ≤ (∫ ‖h (ρ ξ)‖^(p p₀) dσ)^(1 / p₀)`. -/
theorem unitSphereMeasure_rpow_sq_mul_le_rpow {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    {p p₀ : ℝ} (hp : 0 < p) (hp₀0 : 0 < p₀) (hp₀1 : p₀ ≤ 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (1 - ρ ^ 2) ^ ((1 - p₀) * (n : ℝ) / p₀) *
        ∫ ζ, ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) ≤
      (∫ ζ, ‖h (ρ • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ (p * p₀) ∂(unitSphereMeasure n)) ^
        (1 / p₀) := by
  rcases hρ0.eq_or_lt with rfl | hρ_pos
  · simp only [sq, mul_zero, zero_smul, sub_zero, Real.one_rpow, one_mul, integral_const,
      Measure.real_def, unitSphereMeasure_apply_univ, ENNReal.toReal_one, one_smul]
    rw [← Real.rpow_mul (norm_nonneg _), mul_assoc, mul_one_div_cancel hp₀0.ne', mul_one]
  let q : ℝ := p * p₀
  have hq : 0 < q := mul_pos hp hp₀0
  let α : ℝ := (1 - p₀) / p₀
  have hα_nn : 0 ≤ α := div_nonneg (sub_nonneg.mpr hp₀1) hp₀0.le
  have h1ρ_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  let I : ℝ := ∫ ζ, ‖h (ρ • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ q ∂(unitSphereMeasure n)
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hpt : ∀ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ p ≤
        (1 - ρ ^ 2) ^ (-((1 - p₀) * (n : ℝ) / p₀)) * I ^ α *
          ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ q := by
    intro ζ
    have hw_lt : ‖(ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n))‖ < ρ := by
      rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg (sq_nonneg ρ)]
      nlinarith
    have h7 := norm_eval_rpow_le_integral_unitSphereMeasure_rpow hh hq hρ_pos hρ1 hw_lt
    have hnorm_rw : ‖(ρ⁻¹ : ℂ) • ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ = ρ := by
      rw [norm_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        Real.norm_of_nonneg (sq_nonneg ρ), norm_eq_of_mem_sphere ζ, mul_one]
      field_simp [hρ_pos.ne']
    rw [hnorm_rw] at h7
    have hrpow_α := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h7 hα_nn
    rw [← Real.rpow_mul (norm_nonneg _), Real.mul_rpow (Real.rpow_nonneg h1ρ_pos.le _) hI_nn,
      ← Real.rpow_mul h1ρ_pos.le, show -(n : ℝ) * α = -((1 - p₀) * (n : ℝ) / p₀) by
        dsimp only [α]; ring] at hrpow_α
    have hexp1 : q * α + q = p := by dsimp only [q, α]; field_simp [hp₀0.ne']; ring
    have hdecomp : ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ p =
        ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ (q * α) *
          ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ q := by
      rw [← Real.rpow_add' (norm_nonneg _) (by positivity), hexp1]
    rw [hdecomp]
    exact mul_le_mul_of_nonneg_right hrpow_α (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_fn : ∀ r : ℝ, 0 < r → Continuous (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ r) := fun r hr ↦
    ((hh.continuousOn.mono (closedBall_subset_ball (show ρ ^ 2 < 1 by nlinarith))).comp_continuous
      (continuous_subtypeVal.const_smul (ρ ^ 2)) fun ζ ↦ by
        rw [mem_closedBall_zero_iff, Pi.smul_apply, norm_smul, norm_eq_of_mem_sphere ζ, mul_one,
          Real.norm_of_nonneg (sq_nonneg ρ)]).norm.rpow_const fun _ ↦ Or.inr hr.le
  have hint_p : Integrable (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ p) (unitSphereMeasure n) :=
    (hint_fn p hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_q : Integrable (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ q) (unitSphereMeasure n) :=
    (hint_fn q hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_le := integral_mono hint_p (hint_q.const_mul _) hpt
  rw [integral_const_mul] at hint_le
  have hmono_q : ∫ ζ, ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ q ∂(unitSphereMeasure n) ≤
      I :=
    unitSphereMeasure_norm_rpow_mono hh hq (sq_nonneg ρ) (by nlinarith) hρ1
  have hI_pow : I ^ α * I = I ^ (1 / p₀) := by
    rcases hI_nn.eq_or_lt with hI0 | hI_pos
    · rw [← hI0, mul_zero, Real.zero_rpow (one_div_ne_zero hp₀0.ne')]
    · conv_lhs => rhs; rw [← Real.rpow_one I]
      rw [← Real.rpow_add hI_pos]
      congr 1; dsimp only [α]; field_simp [hp₀0.ne']; ring
  have hstep : ∫ ζ, ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) ≤
      (1 - ρ ^ 2) ^ (-((1 - p₀) * (n : ℝ) / p₀)) * I ^ (1 / p₀) := by
    have hcoeff_nn : 0 ≤ (1 - ρ ^ 2) ^ (-((1 - p₀) * (n : ℝ) / p₀)) * I ^ α :=
      mul_nonneg (Real.rpow_nonneg h1ρ_pos.le _) (Real.rpow_nonneg hI_nn _)
    calc ∫ ζ, ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n)
        ≤ (1 - ρ ^ 2) ^ (-((1 - p₀) * (n : ℝ) / p₀)) * I ^ α *
            ∫ ζ, ‖h ((ρ ^ 2) • (ζ : EuclideanSpace ℂ (Fin n)))‖ ^ q ∂(unitSphereMeasure n) :=
          hint_le
      _ ≤ (1 - ρ ^ 2) ^ (-((1 - p₀) * (n : ℝ) / p₀)) * I ^ α * I :=
          mul_le_mul_of_nonneg_left hmono_q hcoeff_nn
      _ = (1 - ρ ^ 2) ^ (-((1 - p₀) * (n : ℝ) / p₀)) * I ^ (1 / p₀) := by rw [mul_assoc, hI_pow]
  have hmul_back := mul_le_mul_of_nonneg_left hstep
    (Real.rpow_pos_of_pos h1ρ_pos ((1 - p₀) * (n : ℝ) / p₀)).le
  rwa [← mul_assoc, ← Real.rpow_add h1ρ_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    at hmul_back

end HardyGrowth

/-! ### 4. Reproducing formula in weighted Bergman spaces -/

section WeightedBergman

private lemma cpow_mul_of_re_pos {z₁ z₂ c : ℂ} (h₁ : 0 < z₁.re) (h₂ : 0 < z₂.re) :
    (z₁ * z₂) ^ c = z₁ ^ c * z₂ ^ c := by
  have hz₁ : z₁ ≠ 0 := fun h ↦ by simp [h] at h₁
  have hz₂ : z₂ ≠ 0 := fun h ↦ by simp [h] at h₂
  obtain ⟨h1a, h1b⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₁))
  obtain ⟨h2a, h2b⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₂))
  have hadd : z₁.arg + z₂.arg ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz₁ hz₂),
    Complex.cpow_def_of_ne_zero hz₁, Complex.cpow_def_of_ne_zero hz₂,
    (Complex.log_mul_eq_add_log_iff hz₁ hz₂).mpr hadd, add_mul, Complex.exp_add]

private lemma cpow_div_of_re_pos {c : ℝ} (hc : 0 < c) {z s : ℂ} (hz : 0 < z.re) :
    ((c : ℂ) / z) ^ s = (c : ℂ) ^ s / z ^ s := by
  have hzin : 0 < (z⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hz)
  rw [div_eq_mul_inv, cpow_mul_of_re_pos (by simpa using hc) hzin]
  have harg : z.arg ≠ Real.pi := by
    linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))).2, Real.pi_pos]
  rw [Complex.inv_cpow z s harg, div_eq_mul_inv]

private lemma weightedBergman_reproducing_zero {n : ℕ} [NeZero n] {β : ℝ} (hβ : -1 < β)
    {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    (hint : Integrable h (weightedBallVolume n β)) :
    h 0 = ∫ w, h w ∂(weightedBallVolume n β) := by
  have _ : IsProbabilityMeasure (weightedBallVolume n β) :=
    isProbabilityMeasure_weightedBallVolume n hβ
  have hc_int : Integrable (fun _ : EuclideanSpace ℂ (Fin n) ↦ h 0) (weightedBallVolume n β) :=
    integrable_const (h 0)
  have hconst : ∫ _, h 0 ∂(weightedBallVolume n β) = h 0 := by simp [Measure.real_def]
  rw [← hconst, integral_weightedBallVolume_eq hβ, integral_weightedBallVolume_eq hβ,
    integral_unitBallVolume_eq_polar ((integrable_weightedBallVolume_iff hβ).mp hint),
    integral_unitBallVolume_eq_polar ((integrable_weightedBallVolume_iff hβ).mp hc_int)]
  refine (setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_).symm
  have hnorm : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖r • (ξ : EuclideanSpace ℂ (Fin n))‖ = r := fun ξ ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.1.le]
  simp_rw [hnorm]
  rw [integral_smul, integral_smul, integral_unitSphereMeasure_smul_holomorphic hh hr.1.le hr.2]
  simp [Measure.real_def]

private lemma measurable_indicator_of_continuousOn_ball {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞}
    (hf : ContinuousOn f (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)) :
    Measurable ((Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator f) := by
  classical
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hpre : ((ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator f) ⁻¹' V =
      (ball 0 1 ∩ f ⁻¹' V) ∪ (if (0 : ℝ≥0∞) ∈ V then (ball 0 1)ᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1
    · simp [hx]
    · by_cases h0 : (0 : ℝ≥0∞) ∈ V <;> simp [hx, h0]
  rw [hpre]
  refine (hf.isOpen_inter_preimage isOpen_ball hV).measurableSet.union ?_
  split_ifs
  · exact measurableSet_ball.compl
  · exact MeasurableSet.empty

/-- **Weighted Bergman reproducing formula** on `B_n` for `β > -1`: every holomorphic function
`h ∈ L^1(B_n, dv_β)` satisfies
`h z = ∫ w, h w / (1 - ⟪w, z⟫) ^ (n + 1 + β) ∂(weightedBallVolume n β)`. -/
theorem weightedBergman_reproducing {n : ℕ} {β : ℝ} (hβ : -1 < β)
    {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    (hint : Integrable h (weightedBallVolume n β))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    h z = ∫ w, h w / (1 - ⟪w, z⟫_ℂ) ^ (((n : ℝ) + 1 + β : ℝ) : ℂ) ∂(weightedBallVolume n β) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have _ : IsProbabilityMeasure (weightedBallVolume 0 β) :=
      isProbabilityMeasure_weightedBallVolume 0 hβ
    have hz0 : z = 0 := Subsingleton.elim z 0
    have hcongr : (fun w : EuclideanSpace ℂ (Fin 0) ↦
        h w / (1 - ⟪w, z⟫_ℂ) ^ (((((0 : ℕ) : ℝ) + 1 + β : ℝ) : ℂ))) =
        fun _ ↦ h z := by
      ext w; rw [Subsingleton.elim w z, hz0]; simp
    rw [hcongr]
    simp [Measure.real_def]
  have _ : NeZero n := ⟨hn⟩
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let s : ℝ := (n : ℝ) + 1 + β
  have hs_pos : 0 < s := by dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let H : EuclideanSpace ℂ (Fin n) → ℂ :=
    fun w ↦ h (ballAutomorphism z w) / (1 - ⟪z, w⟫_ℂ) ^ (s : ℂ)
  have hinner_diff : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ 1 - ⟪z, w⟫_ℂ) :=
    (differentiable_const 1).sub (innerSL ℂ z).differentiable
  have hcomp : DifferentiableOn ℂ (h ∘ ballAutomorphism z)
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    hh.comp (differentiableOn_ballAutomorphism hz) (mapsTo_ballAutomorphism hz)
  have hH_diff : DifferentiableOn ℂ H (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
    have hinv_diff : DifferentiableOn ℂ
        (fun u : EuclideanSpace ℂ (Fin n) ↦ ((1 - ⟪z, u⟫_ℂ) ^ (s : ℂ))⁻¹) (ball 0 1) :=
      fun w hw ↦ (hinner_diff.differentiableAt.cpow_const (one_sub_inner_mem_slitPlane hz_norm
        (mem_ball_zero_iff.mp hw).le)).differentiableWithinAt.inv
        ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero
          (Complex.ofReal_ne_zero.mpr hs_pos.ne')).mpr (Complex.slitPlane_ne_zero
            (one_sub_inner_mem_slitPlane hz_norm (mem_ball_zero_iff.mp hw).le)))
    rw [show H = (h ∘ ballAutomorphism z) *
        fun u : EuclideanSpace ℂ (Fin n) ↦ ((1 - ⟪z, u⟫_ℂ) ^ (s : ℂ))⁻¹ by
      ext u; simp [H, div_eq_mul_inv]]
    exact hcomp.mul hinv_diff
  have hH0 : H 0 = h z := by simp [H, ballAutomorphism_zero]
  let P : EuclideanSpace ℂ (Fin n) → ℝ := fun u ↦ (1 - ‖z‖ ^ 2) / ‖1 - ⟪z, u⟫_ℂ‖ ^ 2
  let F : EuclideanSpace ℂ (Fin n) → ℂ := fun u ↦
    ((P u) ^ (n + 1))⁻¹ •
      ((weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β) • (h u / (1 - ⟪u, z⟫_ℂ) ^ (s : ℂ)))
  have hF_invol : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      F (ballAutomorphism z w) = (weightedBallNormConst n β * (1 - ‖w‖ ^ 2) ^ β) • H w := by
    intro w hw
    have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let q : ℂ := 1 - ⟪z, w⟫_ℂ
    have hq_re : 0 < q.re := one_sub_inner_re_pos hz_norm hw_norm.le
    have hq_star_re : 0 < (star q).re := by simpa using hq_re
    have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_re
    have hq_star_ne : star q ≠ 0 := fun h0 ↦ by simp [h0] at hq_star_re
    have hP_w_pos : 0 < P w := div_pos h1z_pos (pow_pos (norm_pos_iff.mpr hq_ne) 2)
    have hinv_id := one_sub_inner_ballAutomorphism_self hz_norm hw_norm.le
    have hinv_star : 1 - ⟪ballAutomorphism z w, z⟫_ℂ = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / star q := by
      have hst := congrArg (starRingEnd ℂ) hinv_id
      simpa only [map_sub, map_one, inner_conj_symm, map_div₀, Complex.star_def,
        Complex.conj_ofReal, q] using hst
    have hP_phi : (P (ballAutomorphism z w)) ^ (n + 1) = (P w)⁻¹ ^ (n + 1) := by
      dsimp only [P]
      have hnorm_sq : ‖1 - ⟪z, ballAutomorphism z w⟫_ℂ‖ ^ 2 =
          (1 - ‖z‖ ^ 2) ^ 2 / ‖q‖ ^ 2 := by
        rw [hinv_id, norm_div, Complex.norm_real, Real.norm_of_nonneg h1z_pos.le, div_pow]
      rw [hnorm_sq]
      congr 1
      dsimp only [q]
      field_simp [h1z_pos.ne', pow_ne_zero 2 (norm_ne_zero_iff.mpr hq_ne)]
    have hball_def : (1 - ‖ballAutomorphism z w‖ ^ 2) ^ β =
        (P w) ^ β * (1 - ‖w‖ ^ 2) ^ β := by
      dsimp only [P]
      rw [one_sub_norm_sq_ballAutomorphism hz_norm hw_norm, ← div_mul_eq_mul_div]
      have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      exact Real.mul_rpow hP_w_pos.le h1w_pos.le
    have hcomb : (P w) ^ (n + 1) * (P w) ^ β = (P w) ^ s := by
      rw [← Real.rpow_natCast (P w) (n + 1), ← Real.rpow_add hP_w_pos]
      congr 1; dsimp only [s]; push_cast; ring
    have hcpow_q : (((P w) ^ s : ℝ) : ℂ) / (1 - ⟪ballAutomorphism z w, z⟫_ℂ) ^ (s : ℂ) =
        (q ^ (s : ℂ))⁻¹ := by
      have hc_cpow : (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (s : ℂ)) = (((1 - ‖z‖ ^ 2) ^ s : ℝ) : ℂ) :=
        (Complex.ofReal_cpow h1z_pos.le s).symm
      have hq_norm_sq : ((‖q‖ ^ 2 : ℝ) : ℂ) = star q * q := by
        have hm := Complex.mul_conj q
        rw [Complex.normSq_eq_norm_sq] at hm
        change q * star q = ↑(‖q‖ ^ 2) at hm
        rw [mul_comm] at hm
        exact hm.symm
      have hq2_cpow : (q ^ (s : ℂ)) * ((star q) ^ (s : ℂ)) = (((‖q‖ ^ 2) ^ s : ℝ) : ℂ) := by
        rw [mul_comm, ← cpow_mul_of_re_pos hq_star_re hq_re, ← hq_norm_sq,
          ← Complex.ofReal_cpow (sq_nonneg _) s]
      have hPs_eq : (((P w) ^ s : ℝ) : ℂ) =
          (((1 - ‖z‖ ^ 2) ^ s : ℝ) : ℂ) / (((‖q‖ ^ 2) ^ s : ℝ) : ℂ) := by
        dsimp only [P]; rw [Real.div_rpow h1z_pos.le (sq_nonneg _), Complex.ofReal_div]
      rw [hPs_eq, hinv_star, cpow_div_of_re_pos h1z_pos hq_star_re, hc_cpow, ← hq2_cpow]
      have hc_ne : (((1 - ‖z‖ ^ 2) ^ s : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h1z_pos s).ne'
      have hq_s_ne : q ^ (s : ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
        (Complex.ofReal_ne_zero.mpr hs_pos.ne')).mpr hq_ne
      have hqs_s_ne : (star q) ^ (s : ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
        (Complex.ofReal_ne_zero.mpr hs_pos.ne')).mpr hq_star_ne
      field_simp [hc_ne, hq_s_ne, hqs_s_ne]
    dsimp only [F, H]
    rw [hP_phi, inv_pow, inv_inv, hball_def, smul_smul, ← Complex.coe_smul, ← Complex.coe_smul,
      smul_eq_mul, smul_eq_mul]
    calc (((P w) ^ (n + 1) * (weightedBallNormConst n β *
            ((P w) ^ β * (1 - ‖w‖ ^ 2) ^ β)) : ℝ) : ℂ) *
            (h (ballAutomorphism z w) / (1 - ⟪ballAutomorphism z w, z⟫_ℂ) ^ (s : ℂ))
        = ((weightedBallNormConst n β * (1 - ‖w‖ ^ 2) ^ β : ℝ) : ℂ) *
            (h (ballAutomorphism z w) *
              ((((P w) ^ (n + 1) * (P w) ^ β : ℝ) : ℂ) /
                (1 - ⟪ballAutomorphism z w, z⟫_ℂ) ^ (s : ℂ))) := by push_cast; ring
      _ = ((weightedBallNormConst n β * (1 - ‖w‖ ^ 2) ^ β : ℝ) : ℂ) *
            (h (ballAutomorphism z w) * (q ^ (s : ℂ))⁻¹) := by rw [hcomb, hcpow_q]
      _ = ((weightedBallNormConst n β * (1 - ‖w‖ ^ 2) ^ β : ℝ) : ℂ) *
            (h (ballAutomorphism z w) / (1 - ⟪z, w⟫_ℂ) ^ (s : ℂ)) := by simp [q, div_eq_mul_inv]
  have hF_rhs : ∀ u ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ((P u) ^ (n + 1)) • F u =
        (weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β) • (h u / (1 - ⟪u, z⟫_ℂ) ^ (s : ℂ)) := by
    intro u hu
    have hq_ne : 1 - ⟪z, u⟫_ℂ ≠ 0 :=
      Complex.slitPlane_ne_zero (one_sub_inner_mem_slitPlane hz_norm (mem_ball_zero_iff.mp hu).le)
    have hP_pos : 0 < P u := div_pos h1z_pos (pow_pos (norm_pos_iff.mpr hq_ne) 2)
    dsimp only [F]
    rw [smul_smul, mul_inv_cancel₀ (pow_pos hP_pos (n + 1)).ne', one_smul]
  have hH_int : Integrable H (weightedBallVolume n β) := by
    rw [integrable_weightedBallVolume_iff hβ]
    have hw_cont : ContinuousOn
        (fun w : EuclideanSpace ℂ (Fin n) ↦ weightedBallNormConst n β * (1 - ‖w‖ ^ 2) ^ β)
        (ball 0 1) :=
      continuousOn_const.mul (ContinuousOn.rpow_const
        (continuous_const.sub (continuous_norm.pow 2)).continuousOn fun w hw ↦ Or.inl
          (by have := mem_ball_zero_iff.mp hw; nlinarith [norm_nonneg w]))
    have haesm : AEStronglyMeasurable
        (fun w : EuclideanSpace ℂ (Fin n) ↦
          (weightedBallNormConst n β * (1 - ‖w‖ ^ 2) ^ β) • H w)
        (unitBallVolume n) := by
      rw [unitBallVolume_def]
      exact ((hw_cont.smul hH_diff.continuousOn).aestronglyMeasurable
        measurableSet_ball).smul_measure _
    refine ⟨haesm, ?_⟩
    have hre_conj : ∀ u : EuclideanSpace ℂ (Fin n),
        (1 - ⟪u, z⟫_ℂ).re = (1 - ⟪z, u⟫_ℂ).re := fun u ↦ by
      rw [Complex.sub_re, Complex.sub_re, ← inner_conj_symm z u, Complex.conj_re]
    have hF_cont : ContinuousOn (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖F u‖ₑ)
        (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
      refine ContinuousOn.eNorm ?_
      have hP_cont : ContinuousOn P (ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
        continuousOn_const.div ((continuous_const.sub
          (continuous_const.inner continuous_id)).norm.pow 2).continuousOn fun u hu ↦
            pow_ne_zero 2 (norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero
              (one_sub_inner_mem_slitPlane hz_norm (mem_ball_zero_iff.mp hu).le)))
      have hP_inv_cont : ContinuousOn (fun u ↦ ((P u) ^ (n + 1))⁻¹) (ball 0 1) :=
        (hP_cont.pow (n + 1)).inv₀ fun u hu ↦ pow_ne_zero (n + 1)
          (div_pos h1z_pos (pow_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero
            (one_sub_inner_mem_slitPlane hz_norm (mem_ball_zero_iff.mp hu).le))) 2)).ne'
      have hden_cont : ContinuousOn (fun u : EuclideanSpace ℂ (Fin n) ↦
          (1 - ⟪u, z⟫_ℂ) ^ (s : ℂ)) (ball 0 1) :=
        ContinuousOn.cpow_const
          (continuous_const.sub (continuous_id.inner continuous_const)).continuousOn
          fun u hu ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by
            rw [hre_conj]; exact one_sub_inner_re_pos hz_norm (mem_ball_zero_iff.mp hu).le))
      refine hP_inv_cont.smul (hw_cont.smul (hh.continuousOn.div hden_cont fun u hu ↦ ?_))
      have hq_re : 0 < (1 - ⟪u, z⟫_ℂ).re := by
        rw [hre_conj]; exact one_sub_inner_re_pos hz_norm (mem_ball_zero_iff.mp hu).le
      exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
        (Complex.ofReal_ne_zero.mpr hs_pos.ne')).mpr (fun h0 ↦ by simp [h0] at hq_re)
    let G₀ : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator (fun u ↦ ‖F u‖ₑ)
    have hcov_l := lintegral_unitBallVolume_comp_ballAutomorphism hz
      (measurable_indicator_of_continuousOn_ball hF_cont)
    have h1 : ∫⁻ w, ‖(weightedBallNormConst n β * (1 - ‖w‖ ^ 2) ^ β) • H w‖ₑ
          ∂(unitBallVolume n) =
        ∫⁻ w, G₀ (ballAutomorphism z w) ∂(unitBallVolume n) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_mem_ball_unitBallVolume n] with w hw
      rw [← hF_invol w hw]
      simp [G₀, indicator_of_mem (mapsTo_ballAutomorphism hz hw)]
    have h2 : ∫⁻ u, G₀ u * ENNReal.ofReal ((P u) ^ (n + 1)) ∂(unitBallVolume n) ≤
        ENNReal.ofReal ((1 - ‖z‖) ^ (-s)) *
          ∫⁻ u, ‖(weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β) • h u‖ₑ
            ∂(unitBallVolume n) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_mem_ball_unitBallVolume n] with u hu
      have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
      have hden_ne : 1 - ⟪u, z⟫_ℂ ≠ 0 := by
        have hre : 0 < (1 - ⟪u, z⟫_ℂ).re := by
          rw [hre_conj]; exact one_sub_inner_re_pos hz_norm hu_norm.le
        intro h0; simp [h0] at hre
      have hden_lb : 1 - ‖z‖ ≤ ‖1 - ⟪u, z⟫_ℂ‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ⟪u, z⟫_ℂ
        rw [norm_one] at htri
        nlinarith [norm_inner_le_norm (𝕜 := ℂ) u z, norm_nonneg u, norm_nonneg z]
      have h1z_sub_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_norm
      have hcpow_lb : (1 - ‖z‖) ^ s ≤ ‖(1 - ⟪u, z⟫_ℂ) ^ (s : ℂ)‖ := by
        rw [norm_cpow_ofReal_exponent_ne_zero hden_ne s]
        exact Real.rpow_le_rpow h1z_sub_pos.le hden_lb hs_pos.le
      have hP_pos : 0 < P u := div_pos h1z_pos (pow_pos (norm_pos_iff.mpr
        (Complex.slitPlane_ne_zero (one_sub_inner_mem_slitPlane hz_norm hu_norm.le))) 2)
      have hmul_enorm :
          G₀ u * ENNReal.ofReal ((P u) ^ (n + 1)) = ‖((P u) ^ (n + 1)) • F u‖ₑ := by
        rw [show G₀ u = ‖F u‖ₑ by simp [G₀, indicator_of_mem hu], ← Real.eNorm_of_nonneg
          (pow_nonneg hP_pos.le _), mul_comm, ← eNorm_smul]
      have hle_norm : ‖((P u) ^ (n + 1)) • F u‖ ≤
          (1 - ‖z‖) ^ (-s) * ‖(weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β) • h u‖ := by
        rw [hF_rhs u hu, ← Complex.coe_smul, ← Complex.coe_smul, smul_eq_mul, smul_eq_mul,
          norm_mul, norm_div, ← mul_div_assoc, div_eq_inv_mul, ← norm_mul,
          Real.rpow_neg h1z_sub_pos.le]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.rpow_pos_of_pos h1z_sub_pos s) hcpow_lb) (norm_nonneg _)
      calc G₀ u * ENNReal.ofReal ((P u) ^ (n + 1))
          = ENNReal.ofReal ‖((P u) ^ (n + 1)) • F u‖ := by rw [hmul_enorm, ofReal_norm]
        _ ≤ ENNReal.ofReal ((1 - ‖z‖) ^ (-s) *
              ‖(weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β) • h u‖) :=
            ENNReal.ofReal_le_ofReal hle_norm
        _ = ENNReal.ofReal ((1 - ‖z‖) ^ (-s)) *
              ‖(weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β) • h u‖ₑ := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg h1z_sub_pos.le _), ofReal_norm]
    have hfin := ((integrable_weightedBallVolume_iff hβ).mp hint).hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    calc ∫⁻ w, ‖(weightedBallNormConst n β * (1 - ‖w‖ ^ 2) ^ β) • H w‖ₑ ∂(unitBallVolume n)
        = ∫⁻ w, G₀ (ballAutomorphism z w) ∂(unitBallVolume n) := h1
      _ = ∫⁻ u, G₀ u * ENNReal.ofReal ((P u) ^ (n + 1)) ∂(unitBallVolume n) := hcov_l
      _ ≤ ENNReal.ofReal ((1 - ‖z‖) ^ (-s)) *
            ∫⁻ u, ‖(weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β) • h u‖ₑ
              ∂(unitBallVolume n) := h2
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hLHS_int :
      ∫ w, H w ∂(weightedBallVolume n β) =
        ∫ w, F (ballAutomorphism z w) ∂(unitBallVolume n) := by
    rw [integral_weightedBallVolume_eq hβ]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_ball_unitBallVolume n] with w hw
    exact (hF_invol w hw).symm
  have hRHS_int :
      ∫ u, ((P u) ^ (n + 1)) • F u ∂(unitBallVolume n) =
        ∫ u, h u / (1 - ⟪u, z⟫_ℂ) ^ (s : ℂ) ∂(weightedBallVolume n β) := by
    rw [integral_weightedBallVolume_eq hβ]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_ball_unitBallVolume n] with u hu
    exact hF_rhs u hu
  calc h z = H 0 := hH0.symm
    _ = ∫ w, H w ∂(weightedBallVolume n β) := weightedBergman_reproducing_zero hβ hH_diff hH_int
    _ = ∫ w, F (ballAutomorphism z w) ∂(unitBallVolume n) := hLHS_int
    _ = ∫ u, ((P u) ^ (n + 1)) • F u ∂(unitBallVolume n) :=
        integral_unitBallVolume_comp_ballAutomorphism hz F
    _ = ∫ u, h u / (1 - ⟪u, z⟫_ℂ) ^ (s : ℂ) ∂(weightedBallVolume n β) := hRHS_int

end WeightedBergman

/-! ### 5. Cauchy derivative bound and Montel's theorem on the unit ball -/

section CauchyAndMontel

/-- **Cauchy first-derivative bound** on a normed complex vector space: if `h` is holomorphic on
`ball z r` (`r > 0`) and bounded by `M ≥ 0` there, then `‖fderiv ℂ h z‖ ≤ M / r`. -/
theorem norm_fderiv_le_of_uniform_bound_on_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {h : E → ℂ} {z : E} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hh : DifferentiableOn ℂ h (Metric.ball z r))
    (hbdd : ∀ w ∈ Metric.ball z r, ‖h w‖ ≤ M) :
    ‖fderiv ℂ h z‖ ≤ M / r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hr.le) fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let R : ℝ := r / ‖v‖
  have hR_pos : 0 < R := div_pos hr hv_pos
  let g : ℂ → ℂ := fun t ↦ h (z + t • v)
  have hmap : MapsTo (fun t : ℂ ↦ z + t • v) (ball (0 : ℂ) R) (ball z r) := by
    intro t ht
    rw [mem_ball_zero_iff] at ht
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    exact (lt_div_iff₀ hv_pos).mp ht
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R) :=
    hh.comp (differentiable_const z |>.add (differentiable_id.smul_const v)).differentiableOn hmap
  have hderiv_eq : deriv g 0 = fderiv ℂ h z v := by
    have hh_at : DifferentiableAt ℂ h z :=
      (hh z (mem_ball_self hr)).differentiableAt (ball_mem_nhds z hr)
    have hline : HasDerivAt (fun t : ℂ ↦ z + t • v) v (0 : ℂ) := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
    have hder : HasFDerivAt h (fderiv ℂ h z) (z + (0 : ℂ) • v) := by
      simpa using hh_at.hasFDerivAt
    exact (hder.comp_hasDerivAt (0 : ℂ) hline).deriv
  have hρ_le : ∀ ρ ∈ Ioo (0 : ℝ) R, ‖deriv g 0‖ ≤ M / ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hρ.1
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) R := closedBall_subset_ball hρ.2
    have hdc : DiffContOnCl ℂ g (ball (0 : ℂ) ρ) :=
      ⟨hg_diff.mono (ball_subset_ball hρ.2.le),
        hg_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
    have hderiv_ci : deriv g 0 =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ t in C(0, ρ), (1 / (t - 0) ^ 2) • g t := by
      rw [hdc.deriv_eq_smul_circleIntegral hρ_pos, inv_smul_smul₀]
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hderiv_ci]
    have hbound := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ_pos.le
      (f := fun t ↦ (1 / (t - 0) ^ 2) • g t) (c := 0) (C := M / ρ ^ 2) fun t ht ↦ ?_
    · calc ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ t in C(0, ρ), (1 / (t - 0) ^ 2) • g t‖
          ≤ ρ * (M / ρ ^ 2) := hbound
        _ = M / ρ := by field_simp [hρ_pos.ne']
    · have ht_ball : t ∈ ball (0 : ℂ) R := hsub (sphere_subset_closedBall ht)
      rw [smul_eq_mul, norm_mul, sub_zero, one_div, norm_inv, norm_pow,
        mem_sphere_zero_iff_norm.mp ht, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hbdd _ (hmap ht_ball)) (sq_nonneg ρ)
  have hlim : Tendsto (fun ρ : ℝ ↦ M / ρ) (𝓝[Iio R] R) (𝓝 (M / R)) :=
    (tendsto_const_nhds.div tendsto_id hR_pos.ne').mono_left nhdsWithin_le_nhds
  have _ : NeBot (𝓝[Iio R] R) := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Iio]
    exact le_rfl
  have hres : ‖deriv g 0‖ ≤ M / R :=
    ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT hR_pos) hρ_le)
  rw [hderiv_eq] at hres
  calc ‖fderiv ℂ h z v‖ ≤ M / (r / ‖v‖) := hres
    _ = M / r * ‖v‖ := by field_simp [hr.ne', hv_pos.ne']

/-- **Montel's theorem on the unit ball**: in any proper complex normed space `E`, every locally
uniformly bounded sequence of holomorphic functions `h k : E → ℂ` on `ball (0 : E) 1` admits a
subsequence converging locally uniformly on `ball (0 : E) 1` to a holomorphic function `g`. -/
theorem montel_unitBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {h : ℕ → E → ℂ} (hh : ∀ k, DifferentiableOn ℂ (h k) (Metric.ball (0 : E) 1))
    (hbdd : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∃ M : ℝ, ∀ k, ∀ z ∈ Metric.closedBall (0 : E) r,
      ‖h k z‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (g : E → ℂ), StrictMono σ ∧ DifferentiableOn ℂ g (Metric.ball (0 : E) 1) ∧
      TendstoLocallyUniformlyOn (fun k ↦ h (σ k)) g atTop (Metric.ball (0 : E) 1) := by
  have hbd_sph : ∀ K ⊆ ball (0 : E) 1, IsCompact K →
      ∃ M : ℝ, ∀ k, ∀ z ∈ K, sphericalDeriv (h k) z ≤ M := by
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ hz ↦ False.elim hz⟩
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    let r₀ : ℝ := ‖z₀‖
    have hr₀_lt : r₀ < 1 := mem_ball_zero_iff.mp (hKU hz₀_mem)
    let r₁ : ℝ := (r₀ + 1) / 2
    have hr₀_r₁ : r₀ < r₁ := by dsimp [r₁]; linarith
    have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
    have hr₁_mem : r₁ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [norm_nonneg z₀], hr₁_lt⟩
    obtain ⟨M, hM⟩ := hbdd r₁ hr₁_mem
    have hM_nn : 0 ≤ M :=
      (norm_nonneg _).trans (hM 0 0 (mem_closedBall_self (by linarith [norm_nonneg z₀])))
    let δ : ℝ := r₁ - r₀
    have hδ_pos : 0 < δ := sub_pos.mpr hr₀_r₁
    refine ⟨M / δ, fun k z hz ↦ ?_⟩
    have hball_sub : ball z δ ⊆ closedBall (0 : E) r₁ := by
      intro w hw
      rw [mem_closedBall_zero_iff]
      rw [mem_ball_iff_norm] at hw
      have hz_le : ‖z‖ ≤ r₀ := hz₀_max hz
      exact le_of_lt (calc ‖w‖ = ‖(w - z) + z‖ := by abel_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < δ + r₀ := add_lt_add_of_lt_of_le hw hz_le
        _ = r₁ := by dsimp [δ]; ring)
    have hfderiv_le : ‖fderiv ℂ (h k) z‖ ≤ M / δ :=
      norm_fderiv_le_of_uniform_bound_on_ball hδ_pos hM_nn
        ((hh k).mono (hball_sub.trans (closedBall_subset_ball hr₁_lt)))
        fun w hw ↦ hM k w (hball_sub hw)
    calc sphericalDeriv (h k) z
        = ‖fderiv ℂ (h k) z‖ / (1 + ‖h k z‖ ^ 2) := sphericalDeriv_def (h k) z
      _ ≤ ‖fderiv ℂ (h k) z‖ :=
          div_le_self (norm_nonneg _) (by linarith [sq_nonneg ‖h k z‖])
      _ ≤ M / δ := hfderiv_le
  obtain ⟨σ, hσ, hcases⟩ := exists_subseq_marty_of_bounded_sphericalDeriv
    isOpen_ball (convex_ball (0 : E) 1).isPreconnected hh hbd_sph
  rcases hcases with ⟨g, hg_diff, hconv⟩ | hdiv
  · exact ⟨σ, g, hσ, hg_diff, hconv⟩
  · exfalso
    obtain ⟨M₀, hM₀⟩ := hbdd 0 ⟨le_rfl, zero_lt_one⟩
    have h0_mem : ({(0 : E)} : Set E) ⊆ ball (0 : E) 1 :=
      singleton_subset_iff.mpr (mem_ball_self zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiv (M₀ + 1) {(0 : E)} h0_mem isCompact_singleton)
    have h1 := hN N le_rfl 0 rfl
    have h2 := hM₀ (σ N) 0 (mem_closedBall_self le_rfl)
    linarith

end CauchyAndMontel

end Complex
