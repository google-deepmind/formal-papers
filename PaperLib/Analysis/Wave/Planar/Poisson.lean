/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.EuclideanWave
public import PaperLib.MeasureTheory.Integral.SphereSlice

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Planar Poisson Wave Operator, Method of Descent, and Classical Cauchy Problem

In two spatial dimensions `EuclideanSpace ℝ (Fin 2)`, the Cauchy problem for the linear wave
equation `∂ₜ² u - Δₓ u = 0` with initial position `f` and initial velocity `g` is solved by
Poisson's explicit formula

`wavePoisson2D f g t x = (2π)⁻¹ • ∫ ξ in ball 0 1, (1 - ‖ξ‖²)^(-1/2) •`
`  (f (x + t • ξ) + t • Df(x + t • ξ)(ξ) + t • g (x + t • ξ))`.

By descending from Kirchhoff's three-dimensional spherical-means wave operator
`TauCeti.kirchhoffWaveOp` on functions independent of the third spatial coordinate via the
latitude-slice formula (`MeasureTheory.integral_toSphere_fin_succ_of_continuous`) and polar
integration (`TauCeti.setIntegral_ball_zero_eq_integral_Ioo`), this module establishes:

1. **Kernel integrability and unit-disc normalization**: `r ↦ r * (1 - r ^ 2)^(-1/2)` is
   integrable on `(0, 1)` with integral `1`, so `ξ ↦ (1 - ‖ξ‖ ^ 2)^(-1/2)` is integrable on
   `ball (0 : EuclideanSpace ℝ (Fin 2)) 1` with integral `2π`.
2. **Algebraic API for `PlanarWave.wavePoisson2D`**: defining unfolding, zero, negation, scalar
   homogeneity, additivity (`C¹ × C⁰`), and subtraction.
3. **Method of descent** (`PlanarWave.wavePoisson2D_eq_kirchhoffWaveOp`,
   `PlanarWave.kirchhoffWaveOp_comp_euclideanDropLast`): `wavePoisson2D f g t x` coincides with
   `kirchhoffWaveOp (f ∘ euclideanDropLast 2) (g ∘ euclideanDropLast 2) 0 t` evaluated at `(x, 0)`,
   uniformly for all `t : ℝ`.
4. **Classical Cauchy problem** (`PlanarWave.contDiff_wavePoisson2D`,
   `PlanarWave.wavePoisson2D_self`, `PlanarWave.deriv_wavePoisson2D_self`,
   `PlanarWave.wavePoisson2D_waveEq`, `PlanarWave.wavePoisson2D_zero_waveEq`): `C^k` joint
   regularity from `(C^(k+1), C^k)` data, Cauchy initial data recovery, and the `2D` wave PDE
   `∂ₜ² u - Δₓ u = 0`.
5. **Closed-ball representation and finite propagation speed**
   (`PlanarWave.wavePoisson2D_zero_eq_integral_closedBall`,
   `PlanarWave.wavePoisson2D_eq_zero_of_eqOn_closedBall`,
   `PlanarWave.wavePoisson2D_eq_zero_of_support_subset`).
6. **Explicit non-vacuity witnesses** (`PlanarWave.wavePoisson2D_const`,
   `PlanarWave.wavePoisson2D_witness_norm_sq`).

## Main declarations

* `PlanarWave.integrableOn_ball_inv_sqrt_one_sub_norm_sq`,
  `PlanarWave.integral_ball_inv_sqrt_one_sub_norm_sq`,
  `PlanarWave.integrableOn_ball_inv_sqrt_smul_of_continuousOn`
* `PlanarWave.wavePoisson2D`, `PlanarWave.wavePoisson2D_def`, `PlanarWave.wavePoisson2D_zero`,
  `PlanarWave.wavePoisson2D_neg`, `PlanarWave.wavePoisson2D_smul`, `PlanarWave.wavePoisson2D_add`,
  `PlanarWave.wavePoisson2D_sub`
* `PlanarWave.wavePoisson2D_eq_kirchhoffWaveOp`, `PlanarWave.kirchhoffWaveOp_comp_euclideanDropLast`
* `PlanarWave.contDiff_wavePoisson2D`, `PlanarWave.wavePoisson2D_self`,
  `PlanarWave.deriv_wavePoisson2D_self`, `PlanarWave.wavePoisson2D_waveEq`,
  `PlanarWave.wavePoisson2D_zero_waveEq`
* `PlanarWave.integrableOn_closedBall_inv_sqrt_smul`,
  `PlanarWave.wavePoisson2D_zero_eq_integral_closedBall`,
  `PlanarWave.wavePoisson2D_eq_zero_of_eqOn_closedBall`,
  `PlanarWave.wavePoisson2D_eq_zero_of_eqOn_ball`,
  `PlanarWave.wavePoisson2D_eq_zero_of_support_subset`
* `PlanarWave.wavePoisson2D_const`, `PlanarWave.wavePoisson2D_witness_norm_sq`

## References

* Masakazu Kato, Hiroyuki Takamura, Kyouhei Wakasa, *A revisit via slicing method on a quadratic
  semilinear wave equation in two space dimensions*, arXiv:2605.07290 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace PlanarWave

open TauCeti
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Radial kernel integrability and unit-disc normalization -/

section KernelIntegrability

private lemma hasDerivAt_neg_sqrt_one_sub_sq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ -Real.sqrt (1 - s ^ 2)) (r * (Real.sqrt (1 - r ^ 2))⁻¹) r := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * r)) r := by
    simpa [pow_one] using ((hasDerivAt_pow 2 r).const_sub 1)
  refine (hinner.sqrt hpos.ne').neg.congr_deriv ?_
  have hsq : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsq]

/-- The radial Poisson weight `r ↦ r * (Real.sqrt (1 - r ^ 2))⁻¹` is integrable on `(0, 1)`. -/
theorem integrableOn_Ioo_mul_inv_sqrt_one_sub_sq :
    IntegrableOn (fun r : ℝ ↦ r * (Real.sqrt (1 - r ^ 2))⁻¹) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ -Real.sqrt (1 - s ^ 2)) (Icc 0 1) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).neg.continuousOn
  have hnonneg : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ r * (Real.sqrt (1 - r ^ 2))⁻¹ := fun r hr ↦
    mul_nonneg hr.1.le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  exact (intervalIntegral.integrableOn_deriv_of_nonneg hcont
    (fun r hr ↦ hasDerivAt_neg_sqrt_one_sub_sq hr) hnonneg).mono_set Ioo_subset_Ioc_self

/-- The radial Poisson weight integrates to `1` over `(0, 1)`:
`∫ r in Ioo 0 1, r * (Real.sqrt (1 - r ^ 2))⁻¹ = 1`. -/
theorem integral_Ioo_mul_inv_sqrt_one_sub_sq :
    ∫ r in Ioo (0 : ℝ) 1, r * (Real.sqrt (1 - r ^ 2))⁻¹ = 1 := by
  have hint_ioc : IntegrableOn (fun r : ℝ ↦ r * (Real.sqrt (1 - r ^ 2))⁻¹) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact integrableOn_Ioo_mul_inv_sqrt_one_sub_sq
  have hint : IntervalIntegrable (fun r : ℝ ↦ r * (Real.sqrt (1 - r ^ 2))⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_ioc
  have hcont : ContinuousOn (fun s : ℝ ↦ -Real.sqrt (1 - s ^ 2)) (Icc 0 1) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).neg.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (fun r hr ↦ hasDerivAt_neg_sqrt_one_sub_sq hr) hint
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
  norm_num at hftc
  exact hftc

/-- The planar Poisson kernel `ξ ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹` is integrable on the unit open
disc `ball (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem integrableOn_ball_inv_sqrt_one_sub_norm_sq :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹)
      (ball 0 1) := by
  have h := (integrableOn_fun_norm_sub_addHaar (E := EuclideanSpace ℝ (Fin 2))
    (μ := volume) (f := fun r : ℝ ↦ (Real.sqrt (1 - r ^ 2))⁻¹) (c := 0) (r := 1)).mpr
  simpa [finrank_euclideanSpace_fin, sub_zero, pow_one, smul_eq_mul] using
    h (by simpa [finrank_euclideanSpace_fin, pow_one, smul_eq_mul] using
      integrableOn_Ioo_mul_inv_sqrt_one_sub_sq)

/-- The planar Poisson kernel integrates to `2 * Real.pi` on the unit open disc `ball 0 1`:
`∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ = 2 * Real.pi`. -/
theorem integral_ball_inv_sqrt_one_sub_norm_sq :
    ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ = 2 * Real.pi := by
  rw [setIntegral_ball_zero_eq_integral_Ioo integrableOn_ball_inv_sqrt_one_sub_norm_sq,
    finrank_euclideanSpace_fin]
  have hcongr : EqOn
      (fun r : ℝ ↦ r ^ (2 - 1) •
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Real.sqrt (1 - ‖r • (θ : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹ ∂volume.toSphere)
      (fun r : ℝ ↦ (2 * Real.pi) * (r * (Real.sqrt (1 - r ^ 2))⁻¹)) (Ioo 0 1) := by
    intro r hr
    have hinner : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.sqrt (1 - ‖r • (θ : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹ =
          (Real.sqrt (1 - r ^ 2))⁻¹ := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.1.le]
    simp_rw [hinner, integral_const, smul_eq_mul, MeasureTheory.toSphere_real_univ_fin_two]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    integral_Ioo_mul_inv_sqrt_one_sub_sq, mul_one]

/-- Any function `h : EuclideanSpace ℝ (Fin 2) → F` continuous on `closedBall 0 1` remains
integrable on `ball 0 1` against the singular Poisson weight `(Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹`. -/
theorem integrableOn_ball_inv_sqrt_smul_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h : EuclideanSpace ℝ (Fin 2) → F}
    (hh : ContinuousOn h (closedBall 0 1)) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • h ξ)
      (ball 0 1) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn hh
  have hker_meas : Measurable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable.inv
  have hkernel : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹)
      (volume.restrict (ball 0 1)) :=
    hker_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • h ξ)
      (volume.restrict (ball 0 1)) :=
    hkernel.smul ((hh.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
  refine (integrableOn_ball_inv_sqrt_one_sub_norm_sq.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC ξ (ball_subset_closedBall hξ))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Any globally continuous function `h : EuclideanSpace ℝ (Fin 2) → F` is integrable on
`ball 0 1` against the singular Poisson weight `(Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹`. -/
theorem integrableOn_ball_inv_sqrt_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : EuclideanSpace ℝ (Fin 2) → F} (hh : Continuous h) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • h ξ)
      (ball 0 1) :=
  integrableOn_ball_inv_sqrt_smul_of_continuousOn hh.continuousOn

end KernelIntegrability

/-! ### Planar Poisson wave operator and algebraic API -/

section Basic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **two-dimensional planar Poisson wave operator** for initial data `(f, g)` on
`EuclideanSpace ℝ (Fin 2)`, evaluated at time `t` and spatial point `x`. -/
def wavePoisson2D (f g : EuclideanSpace ℝ (Fin 2) → F) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : F :=
  (2 * Real.pi)⁻¹ • ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
    (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
      (f (x + t • ξ) + t • fderiv ℝ f (x + t • ξ) ξ + t • g (x + t • ξ))

/-- Definitional unfolding of `PlanarWave.wavePoisson2D`. -/
theorem wavePoisson2D_def (f g : EuclideanSpace ℝ (Fin 2) → F) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D f g t x = (2 * Real.pi)⁻¹ •
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
          (f (x + t • ξ) + t • fderiv ℝ f (x + t • ξ) ξ + t • g (x + t • ξ)) := by
  rfl

/-- The planar Poisson wave operator vanishes on zero initial data. -/
@[simp, grind =]
theorem wavePoisson2D_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D (0 : EuclideanSpace ℝ (Fin 2) → F) 0 t x = 0 := by
  simp [wavePoisson2D_def]

/-- Negating both initial position and initial velocity negates the planar Poisson wave. -/
@[simp]
theorem wavePoisson2D_neg (f g : EuclideanSpace ℝ (Fin 2) → F) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D (-f) (-g) t x = -wavePoisson2D f g t x := by
  rw [wavePoisson2D_def, wavePoisson2D_def]
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
      ((-f) (x + t • ξ) + t • fderiv ℝ (-f) (x + t • ξ) ξ + t • (-g) (x + t • ξ))) =
      fun ξ ↦ -((Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
        (f (x + t • ξ) + t • fderiv ℝ f (x + t • ξ) ξ + t • g (x + t • ξ))) := by
    ext ξ
    rw [← smul_neg]
    congr 1
    simp only [Pi.neg_apply, fderiv_neg, neg_apply, smul_neg]
    abel
  rw [hfun, integral_neg, smul_neg]

/-- Scalar homogeneity of the planar Poisson wave operator. -/
theorem wavePoisson2D_smul (c : ℝ) (f g : EuclideanSpace ℝ (Fin 2) → F) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D (c • f) (c • g) t x = c • wavePoisson2D f g t x := by
  rw [wavePoisson2D_def, wavePoisson2D_def]
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
      ((c • f) (x + t • ξ) + t • fderiv ℝ (c • f) (x + t • ξ) ξ + t • (c • g) (x + t • ξ))) =
      fun ξ ↦ c • ((Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
        (f (x + t • ξ) + t • fderiv ℝ f (x + t • ξ) ξ + t • g (x + t • ξ))) := by
    ext ξ
    simp only [Pi.smul_apply, fderiv_const_smul_field, smul_apply, smul_add, smul_comm _ c]
  rw [hfun, integral_smul, smul_comm]

private lemma integrableOn_wavePoisson2D_integrand {f g : EuclideanSpace ℝ (Fin 2) → F}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
      (f (x + t • ξ) + t • fderiv ℝ f (x + t • ξ) ξ + t • g (x + t • ξ))) (ball 0 1) := by
  refine integrableOn_ball_inv_sqrt_smul ?_
  have hpos : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ x + t • ξ :=
    continuous_const.add (continuous_const_smul t)
  have h1 : Continuous fun ξ ↦ f (x + t • ξ) := hf.continuous.comp hpos
  have h2 : Continuous fun ξ ↦ t • fderiv ℝ f (x + t • ξ) ξ :=
    continuous_const.smul (((hf.continuous_fderiv one_ne_zero).comp hpos).clm_apply continuous_id)
  have h3 : Continuous fun ξ ↦ t • g (x + t • ξ) := continuous_const.smul (hg.comp hpos)
  exact (h1.add h2).add h3

/-- Additivity of the planar Poisson wave operator for `C¹` initial positions and continuous
initial velocities. -/
theorem wavePoisson2D_add {f₁ f₂ g₁ g₂ : EuclideanSpace ℝ (Fin 2) → F} (hf₁ : ContDiff ℝ 1 f₁)
    (hf₂ : ContDiff ℝ 1 f₂) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D (f₁ + f₂) (g₁ + g₂) t x =
      wavePoisson2D f₁ g₁ t x + wavePoisson2D f₂ g₂ t x := by
  rw [wavePoisson2D_def, wavePoisson2D_def, wavePoisson2D_def, ← smul_add]
  congr 1
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
      ((f₁ + f₂) (x + t • ξ) + t • fderiv ℝ (f₁ + f₂) (x + t • ξ) ξ +
        t • (g₁ + g₂) (x + t • ξ))) =
      (fun ξ ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
        (f₁ (x + t • ξ) + t • fderiv ℝ f₁ (x + t • ξ) ξ + t • g₁ (x + t • ξ)) +
      (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
        (f₂ (x + t • ξ) + t • fderiv ℝ f₂ (x + t • ξ) ξ + t • g₂ (x + t • ξ))) := by
    ext ξ
    have hd1 : DifferentiableAt ℝ f₁ (x + t • ξ) := hf₁.differentiable one_ne_zero _
    have hd2 : DifferentiableAt ℝ f₂ (x + t • ξ) := hf₂.differentiable one_ne_zero _
    rw [← smul_add]
    congr 1
    rw [Pi.add_apply, Pi.add_apply, fderiv_add hd1 hd2, add_apply, smul_add, smul_add]
    abel
  rw [hfun, integral_add (integrableOn_wavePoisson2D_integrand hf₁ hg₁ t x)
    (integrableOn_wavePoisson2D_integrand hf₂ hg₂ t x)]

/-- Subtraction law for the planar Poisson wave operator under `C¹ × C⁰` regularity. -/
theorem wavePoisson2D_sub {f₁ f₂ g₁ g₂ : EuclideanSpace ℝ (Fin 2) → F} (hf₁ : ContDiff ℝ 1 f₁)
    (hf₂ : ContDiff ℝ 1 f₂) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D (f₁ - f₂) (g₁ - g₂) t x =
      wavePoisson2D f₁ g₁ t x - wavePoisson2D f₂ g₂ t x := by
  have hadd := wavePoisson2D_add hf₁ (show ContDiff ℝ 1 (-f₂) from hf₂.neg) hg₁ hg₂.neg t x
  rw [wavePoisson2D_neg] at hadd
  simpa only [sub_eq_add_neg] using hadd

end Basic

/-! ### Method of descent from three-dimensional Kirchhoff waves -/

section MethodOfDescent

private def dropLastCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := MeasureTheory.euclideanDropLast 2
  map_add' z w := by ext i; simp
  map_smul' c z := by ext i; simp
  cont := MeasureTheory.continuous_euclideanDropLast 2

private lemma dropLastCLM_apply (z : EuclideanSpace ℝ (Fin 3)) :
    dropLastCLM z = MeasureTheory.euclideanDropLast 2 z := rfl

private def embedPlaneCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := (MeasureTheory.euclideanSpaceSuccEquiv 2).symm (WithLp.toLp 2 (x, (0 : ℝ)))
  map_add' x y := by
    rw [← map_add]
    congr 1
    apply WithLp.ofLp_injective 2
    ext <;> simp
  map_smul' c x := by
    rw [← map_smul]
    congr 1
    apply WithLp.ofLp_injective 2
    ext <;> simp
  cont := (MeasureTheory.euclideanSpaceSuccEquiv 2).symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      (continuous_id.prodMk continuous_const))

private lemma embedPlaneCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    embedPlaneCLM x = (MeasureTheory.euclideanSpaceSuccEquiv 2).symm (WithLp.toLp 2 (x, (0 : ℝ))) :=
  rfl

private lemma euclideanDropLast_succ_embed (x : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.euclideanDropLast 2
      ((MeasureTheory.euclideanSpaceSuccEquiv 2).symm (WithLp.toLp 2 (x, (0 : ℝ)))) = x := by
  rw [MeasureTheory.euclideanDropLast_def, LinearIsometryEquiv.apply_symm_apply]
  rfl

private lemma euclideanDropLast_add (z w : EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.euclideanDropLast 2 (z + w) =
      MeasureTheory.euclideanDropLast 2 z + MeasureTheory.euclideanDropLast 2 w := by
  ext i; simp

private lemma fderiv_comp_euclideanDropLast {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 2) → F} (hf : ContDiff ℝ 1 f) (z w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (f ∘ MeasureTheory.euclideanDropLast 2) z w =
      fderiv ℝ f (MeasureTheory.euclideanDropLast 2 z) (MeasureTheory.euclideanDropLast 2 w) := by
  have hdf : HasFDerivAt (f ∘ dropLastCLM)
      ((fderiv ℝ f (dropLastCLM z)).comp dropLastCLM) z :=
    ((hf.differentiable one_ne_zero (dropLastCLM z)).hasFDerivAt).comp z dropLastCLM.hasFDerivAt
  change fderiv ℝ (f ∘ dropLastCLM) z w = fderiv ℝ f (dropLastCLM z) (dropLastCLM w)
  rw [hdf.fderiv, ContinuousLinearMap.comp_apply]

/-- **Latitude-slice descent identity from `S²` to `B₁(0) ⊂ ℝ²`**: for any continuous
`H : EuclideanSpace ℝ (Fin 2) → F`, averaging `H ∘ euclideanDropLast 2` over the unit `2`-sphere
equals `(2π)⁻¹` times the `B₁(0)` integral of `(1 - ‖ξ‖²)^(-1/2) • H ξ`. -/
theorem integral_sphere_fin_three_comp_euclideanDropLast {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {H : EuclideanSpace ℝ (Fin 2) → F} (hH : Continuous H) :
    (4 * Real.pi)⁻¹ • ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        H (MeasureTheory.euclideanDropLast 2 (ω : EuclideanSpace ℝ (Fin 3))) ∂volume.toSphere =
      (2 * Real.pi)⁻¹ • ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • H ξ := by
  set Φ : ℝ → F := fun r ↦
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, H (r • (η : EuclideanSpace ℝ (Fin 2)))
      ∂volume.toSphere
  have hcomp_cont : Continuous fun ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      H (MeasureTheory.euclideanDropLast 2 (ω : EuclideanSpace ℝ (Fin 3))) :=
    hH.comp ((MeasureTheory.continuous_euclideanDropLast 2).comp continuous_subtypeVal)
  have hslice := MeasureTheory.integral_toSphere_fin_succ_of_continuous 1 hcomp_cont
  simp only [pow_one, MeasureTheory.euclideanDropLast_sphereSlice] at hslice
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := hH.continuousOn.integral_toSphere_smul
  have hcos_mem : ∀ s ∈ Icc (-Real.pi / 2) (Real.pi / 2), Real.cos s ∈ Icc (0 : ℝ) 1 :=
    fun s hs ↦ ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2⟩, Real.cos_le_one s⟩
  have hint_cont : ContinuousOn (fun s : ℝ ↦ Real.cos s • Φ (Real.cos s))
      (Icc (-Real.pi / 2) (Real.pi / 2)) :=
    Real.continuous_cos.continuousOn.smul (hΦ_cont.comp Real.continuous_cos.continuousOn hcos_mem)
  have hab : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have h0_mem : (0 : ℝ) ∈ Icc (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hi1 : IntervalIntegrable (fun s ↦ Real.cos s • Φ (Real.cos s)) volume (-Real.pi / 2) 0 :=
    (hint_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab) h0_mem)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s ↦ Real.cos s • Φ (Real.cos s)) volume 0 (Real.pi / 2) :=
    (hint_cont.mono (uIcc_subset_Icc h0_mem (right_mem_Icc.mpr hab))).intervalIntegrable
  have heven : ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s • Φ (Real.cos s) =
      (2 : ℝ) • ∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s • Φ (Real.cos s) := by
    have hcomp : ∫ s in (-Real.pi / 2)..(0 : ℝ), Real.cos s • Φ (Real.cos s) =
        ∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s • Φ (Real.cos s) := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi / 2)
        (fun s ↦ Real.cos s • Φ (Real.cos s))
      simpa only [neg_zero, Real.cos_neg, neg_div] using hc.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hcomp, two_smul]
  let ψ : ℝ → F := fun r ↦ -(r * (Real.sqrt (1 - r ^ 2))⁻¹) • Φ r
  have hsub_cos : ∫ s in (0 : ℝ)..(Real.pi / 2), (-Real.sin s) • ψ (Real.cos s) =
      ∫ r in Real.cos 0..Real.cos (Real.pi / 2), ψ r := by
    change ∫ s in (0 : ℝ)..(Real.pi / 2), (-Real.sin s) • (ψ ∘ Real.cos) s =
      ∫ r in Real.cos 0..Real.cos (Real.pi / 2), ψ r
    refine intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
      Real.continuous_cos.continuousOn (fun s _ ↦ Real.hasDerivAt_cos s) fun s hs ↦ ?_
    rw [min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      max_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hs
    exact neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc
      ⟨hs.1.le, hs.2.le.trans (by linarith [Real.pi_pos])⟩)
  have hsub_lhs : ∫ s in (0 : ℝ)..(Real.pi / 2), (-Real.sin s) • ψ (Real.cos s) =
      ∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s • Φ (Real.cos s) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hs
    have hsin_pos : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans_lt (by linarith [Real.pi_pos]))
    have hsqrt : Real.sqrt (1 - Real.cos s ^ 2) = Real.sin s := by
      rw [show (1 - Real.cos s ^ 2 : ℝ) = Real.sin s ^ 2 by linarith [Real.sin_sq_add_cos_sq s]]
      exact Real.sqrt_sq hsin_pos.le
    dsimp only [ψ]
    rw [hsqrt, smul_smul]
    congr 1
    field_simp [hsin_pos.ne']
  have hsub_rhs : ∫ r in Real.cos 0..Real.cos (Real.pi / 2), ψ r =
      ∫ r in Ioo (0 : ℝ) 1, (r * (Real.sqrt (1 - r ^ 2))⁻¹) • Φ r := by
    rw [Real.cos_zero, Real.cos_pi_div_two, intervalIntegral.integral_symm,
      ← intervalIntegral.integral_neg]
    simp only [ψ, neg_smul, neg_neg]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hball : ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • H ξ =
      ∫ r in Ioo (0 : ℝ) 1, (r * (Real.sqrt (1 - r ^ 2))⁻¹) • Φ r := by
    rw [setIntegral_ball_zero_eq_integral_Ioo (integrableOn_ball_inv_sqrt_smul hH),
      finrank_euclideanSpace_fin]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hinner : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (Real.sqrt (1 - ‖r • (θ : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹ •
          H (r • (θ : EuclideanSpace ℝ (Fin 2)))) =
        fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          (Real.sqrt (1 - r ^ 2))⁻¹ • H (r • (θ : EuclideanSpace ℝ (Fin 2))) := by
      ext θ
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.1.le]
    rw [hinner, integral_smul, pow_one, smul_smul]
  rw [hslice, heven, ← hsub_lhs, hsub_cos, hsub_rhs, ← hball, smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

/-- **Arbitrary-point three-dimensional descent identity**: for `f ∈ C^1(ℝ², F)` and
`g ∈ C^0(ℝ², F)`, the three-dimensional Kirchhoff wave operator of the lifted data
`(f ∘ euclideanDropLast 2, g ∘ euclideanDropLast 2)` at `(0, t, z)` equals `wavePoisson2D` at
`(t, euclideanDropLast 2 z)`. -/
theorem kirchhoffWaveOp_comp_euclideanDropLast {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : EuclideanSpace ℝ (Fin 2) → F}
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) (t : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffWaveOp (f ∘ MeasureTheory.euclideanDropLast 2)
        (g ∘ MeasureTheory.euclideanDropLast 2) 0 t z =
      wavePoisson2D f g t (MeasureTheory.euclideanDropLast 2 z) := by
  have hf3 : ContDiff ℝ 1 (f ∘ MeasureTheory.euclideanDropLast 2) := hf.comp dropLastCLM.contDiff
  have hm : Continuous fun ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      z + t • (ω : EuclideanSpace ℝ (Fin 3)) :=
    continuous_const.add ((continuous_const_smul t).comp continuous_subtypeVal)
  have hif : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (f ∘ MeasureTheory.euclideanDropLast 2) (z + t • (ω : EuclideanSpace ℝ (Fin 3))))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (hf3.continuous.comp hm).integrable_toSphere
  have hidf : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      t • fderiv ℝ (f ∘ MeasureTheory.euclideanDropLast 2)
        (z + t • (ω : EuclideanSpace ℝ (Fin 3))) (ω : EuclideanSpace ℝ (Fin 3)))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (continuous_const.smul (((hf3.continuous_fderiv one_ne_zero).comp hm).clm_apply
      continuous_subtypeVal)).integrable_toSphere
  have hig : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      t • (g ∘ MeasureTheory.euclideanDropLast 2) (z + t • (ω : EuclideanSpace ℝ (Fin 3))))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (continuous_const.smul ((hg.comp dropLastCLM.continuous).comp hm)).integrable_toSphere
  have hsum :
      (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (f ∘ MeasureTheory.euclideanDropLast 2) (z + t • (ω : EuclideanSpace ℝ (Fin 3)))
          ∂volume.toSphere +
        ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          t • fderiv ℝ (f ∘ MeasureTheory.euclideanDropLast 2)
            (z + t • (ω : EuclideanSpace ℝ (Fin 3))) (ω : EuclideanSpace ℝ (Fin 3))
          ∂volume.toSphere) +
        ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          t • (g ∘ MeasureTheory.euclideanDropLast 2) (z + t • (ω : EuclideanSpace ℝ (Fin 3)))
          ∂volume.toSphere =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((f ∘ MeasureTheory.euclideanDropLast 2) (z + t • (ω : EuclideanSpace ℝ (Fin 3))) +
          t • fderiv ℝ (f ∘ MeasureTheory.euclideanDropLast 2)
            (z + t • (ω : EuclideanSpace ℝ (Fin 3))) (ω : EuclideanSpace ℝ (Fin 3)) +
          t • (g ∘ MeasureTheory.euclideanDropLast 2) (z + t • (ω : EuclideanSpace ℝ (Fin 3))))
        ∂volume.toSphere := by
    rw [← integral_add hif hidf]
    exact (integral_add (hif.add hidf) hig).symm
  rw [kirchhoffWaveOp_eq_expanded hf3, kirchhoffWaveOpExpanded_def, sub_zero,
    sphericalMean_eq_integral, radialDerivSphericalMean_eq_integral, sphericalMean_eq_integral,
    MeasureTheory.toSphere_real_univ_fin_three, smul_comm t (4 * Real.pi)⁻¹,
    smul_comm t (4 * Real.pi)⁻¹, ← smul_add, ← smul_add,
    ← integral_smul t, ← integral_smul t, hsum]
  let H : EuclideanSpace ℝ (Fin 2) → F := fun ξ ↦
    f (MeasureTheory.euclideanDropLast 2 z + t • ξ) +
      t • fderiv ℝ f (MeasureTheory.euclideanDropLast 2 z + t • ξ) ξ +
      t • g (MeasureTheory.euclideanDropLast 2 z + t • ξ)
  have hpos : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      MeasureTheory.euclideanDropLast 2 z + t • ξ :=
    continuous_const.add (continuous_const_smul t)
  have hH_cont : Continuous H :=
    ((hf.continuous.comp hpos).add
      (continuous_const.smul (((hf.continuous_fderiv one_ne_zero).comp hpos).clm_apply
        continuous_id))).add
      (continuous_const.smul (hg.comp hpos))
  have hcongr : (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (f ∘ MeasureTheory.euclideanDropLast 2) (z + t • (ω : EuclideanSpace ℝ (Fin 3))) +
        t • fderiv ℝ (f ∘ MeasureTheory.euclideanDropLast 2)
          (z + t • (ω : EuclideanSpace ℝ (Fin 3))) (ω : EuclideanSpace ℝ (Fin 3)) +
        t • (g ∘ MeasureTheory.euclideanDropLast 2) (z + t • (ω : EuclideanSpace ℝ (Fin 3)))) =
      fun ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        H (MeasureTheory.euclideanDropLast 2 (ω : EuclideanSpace ℝ (Fin 3))) := by
    ext ω
    simp only [Function.comp_apply, euclideanDropLast_add, MeasureTheory.euclideanDropLast_smul,
      fderiv_comp_euclideanDropLast hf, H]
  rw [hcongr, integral_sphere_fin_three_comp_euclideanDropLast hH_cont, wavePoisson2D_def]

/-- **Method of descent from three-dimensional Kirchhoff waves**: for `f ∈ C^1(ℝ², F)` and
`g ∈ C^0(ℝ², F)`, `wavePoisson2D f g t x` equals the three-dimensional Kirchhoff wave operator
for the third-coordinate-independent lifts `(f ∘ euclideanDropLast 2, g ∘ euclideanDropLast 2)` at
`(0, t, (x, 0))`. -/
theorem wavePoisson2D_eq_kirchhoffWaveOp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : EuclideanSpace ℝ (Fin 2) → F} (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D f g t x =
      kirchhoffWaveOp (f ∘ MeasureTheory.euclideanDropLast 2)
        (g ∘ MeasureTheory.euclideanDropLast 2) 0 t
        ((MeasureTheory.euclideanSpaceSuccEquiv 2).symm (WithLp.toLp 2 (x, (0 : ℝ)))) := by
  rw [kirchhoffWaveOp_comp_euclideanDropLast hf hg t, euclideanDropLast_succ_embed]

end MethodOfDescent

/-! ### Classical Cauchy problem: regularity, initial data, and 2D wave equation -/

section CauchyProblem

private lemma laplacian_comp_euclideanDropLast {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : EuclideanSpace ℝ (Fin 2) → F} (hu : ContDiff ℝ 2 u)
    (z : EuclideanSpace ℝ (Fin 3)) :
    Δ (u ∘ MeasureTheory.euclideanDropLast 2) z = Δ u (MeasureTheory.euclideanDropLast 2 z) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  have hcomp : iteratedFDeriv ℝ 2 (u ∘ dropLastCLM) z =
      (iteratedFDeriv ℝ 2 u (dropLastCLM z)).compContinuousLinearMap fun _ ↦ dropLastCLM :=
    dropLastCLM.iteratedFDeriv_comp_right hu z le_rfl
  change ∑ i : Fin 3, iteratedFDeriv ℝ 2 (u ∘ dropLastCLM) z
      ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] = _
  rw [hcomp, Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin 2,
      dropLastCLM (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) =
        EuclideanSpace.basisFun (Fin 2) ℝ i := fun i ↦ by
    ext j
    fin_cases i <;> fin_cases j <;> simp [dropLastCLM_apply, EuclideanSpace.basisFun_apply]
  have hlast : dropLastCLM (EuclideanSpace.basisFun (Fin 3) ℝ (Fin.last 2)) = 0 := by
    ext j
    fin_cases j <;> simp [dropLastCLM_apply, EuclideanSpace.basisFun_apply]
  have hzero : ((iteratedFDeriv ℝ 2 u (dropLastCLM z)).compContinuousLinearMap
      fun _ ↦ dropLastCLM) ![EuclideanSpace.basisFun (Fin 3) ℝ (Fin.last 2),
        EuclideanSpace.basisFun (Fin 3) ℝ (Fin.last 2)] = 0 := by
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) hlast
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext k
  fin_cases k
  · exact hcast i
  · exact hcast i

/-- **Joint `C^k` regularity of the planar Poisson wave operator.** If `f ∈ C^(k + 1)(ℝ², F)` and
`g ∈ C^k(ℝ², F)` (`k : ℕ∞`), then `(t, x) ↦ wavePoisson2D f g t x` belongs to `C^k(ℝ × ℝ², F)`.
-/
theorem contDiff_wavePoisson2D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {f g : EuclideanSpace ℝ (Fin 2) → F} (hf : ContDiff ℝ (k + 1) f)
    (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ wavePoisson2D f g p.1 p.2) := by
  by_cases hF : CompleteSpace F
  · have h1 : (1 : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast le_add_left (a := (1 : ℕ∞)) (b := k) le_rfl
    have hf1 : ContDiff ℝ 1 f := hf.of_le h1
    have hg0 : Continuous g := hg.continuous
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ wavePoisson2D f g p.1 p.2) =
        (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          kirchhoffWaveOp (f ∘ MeasureTheory.euclideanDropLast 2)
            (g ∘ MeasureTheory.euclideanDropLast 2) 0 q.1 q.2) ∘
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (p.1, embedPlaneCLM p.2)) := funext fun p ↦
      wavePoisson2D_eq_kirchhoffWaveOp hf1 hg0 p.1 p.2
    rw [hfun]
    exact (contDiff_kirchhoffWaveOp (hf.comp dropLastCLM.contDiff)
      (hg.comp dropLastCLM.contDiff) 0).comp
      (contDiff_fst.prodMk (embedPlaneCLM.contDiff.comp contDiff_snd))
  · have hzero : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ wavePoisson2D f g p.1 p.2) =
        fun _ ↦ (0 : F) := funext fun p ↦ by
      rw [wavePoisson2D_def, integral_of_not_completeSpace hF, smul_zero]
    rw [hzero]
    exact contDiff_const

/-- **Initial position evaluation.** In a real Banach space `F`, if `f ∈ C^1(ℝ², F)` and
`g ∈ C^0(ℝ², F)`, then `wavePoisson2D f g 0 x = f x` for every `x ∈ ℝ²`. -/
theorem wavePoisson2D_self {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : EuclideanSpace ℝ (Fin 2) → F} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D f g 0 x = f x := by
  have hf3 : ContDiff ℝ 1 (f ∘ MeasureTheory.euclideanDropLast 2) := hf.comp dropLastCLM.contDiff
  rw [wavePoisson2D_eq_kirchhoffWaveOp hf hg 0 x, kirchhoffWaveOp_self hf3,
    Function.comp_apply, euclideanDropLast_succ_embed]

/-- **Initial velocity evaluation.** In a real Banach space `F`, if `f ∈ C^2(ℝ², F)` and
`g ∈ C^1(ℝ², F)`, then `∂ₜ wavePoisson2D f g t x |_{t=0} = g x` for every `x ∈ ℝ²`. -/
theorem deriv_wavePoisson2D_self {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f g : EuclideanSpace ℝ (Fin 2) → F} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun t ↦ wavePoisson2D f g t x) 0 = g x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf3 : ContDiff ℝ 2 (f ∘ MeasureTheory.euclideanDropLast 2) := hf.comp dropLastCLM.contDiff
  have hg3 : ContDiff ℝ 1 (g ∘ MeasureTheory.euclideanDropLast 2) := hg.comp dropLastCLM.contDiff
  rw [show (fun t ↦ wavePoisson2D f g t x) = fun t ↦
      kirchhoffWaveOp (f ∘ MeasureTheory.euclideanDropLast 2)
        (g ∘ MeasureTheory.euclideanDropLast 2) 0 t (embedPlaneCLM x) from
      funext fun t ↦ wavePoisson2D_eq_kirchhoffWaveOp hf1 hg.continuous t x,
    deriv_kirchhoffWaveOp_self hf3 hg3, Function.comp_apply, embedPlaneCLM_apply,
    euclideanDropLast_succ_embed]

/-- **Classical two-dimensional wave equation (Cauchy problem).** For `f ∈ C^3(ℝ², F)` and
`g ∈ C^2(ℝ², F)` with values in a real Banach space `F`, `u(t, x) = wavePoisson2D f g t x` solves
`∂ₜ² u - Δₓ u = 0` everywhere on `ℝ × ℝ²`. -/
theorem wavePoisson2D_waveEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : EuclideanSpace ℝ (Fin 2) → F} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (fun s ↦ wavePoisson2D f g s x)) t -
      Δ (fun y ↦ wavePoisson2D f g t y) x = 0 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf3 : ContDiff ℝ 3 (f ∘ MeasureTheory.euclideanDropLast 2) := hf.comp dropLastCLM.contDiff
  have hg3 : ContDiff ℝ 2 (g ∘ MeasureTheory.euclideanDropLast 2) := hg.comp dropLastCLM.contDiff
  have htime : (fun s ↦ wavePoisson2D f g s x) = fun s ↦
      kirchhoffWaveOp (f ∘ MeasureTheory.euclideanDropLast 2)
        (g ∘ MeasureTheory.euclideanDropLast 2) 0 s (embedPlaneCLM x) :=
    funext fun s ↦ wavePoisson2D_eq_kirchhoffWaveOp hf1 hg.continuous s x
  have hspace : (fun z ↦ kirchhoffWaveOp (f ∘ MeasureTheory.euclideanDropLast 2)
        (g ∘ MeasureTheory.euclideanDropLast 2) 0 t z) =
      (fun y ↦ wavePoisson2D f g t y) ∘ MeasureTheory.euclideanDropLast 2 :=
    funext fun z ↦ kirchhoffWaveOp_comp_euclideanDropLast hf1 hg.continuous t z
  have hu2 : ContDiff ℝ 2 (fun y ↦ wavePoisson2D f g t y) :=
    (contDiff_wavePoisson2D (k := 2) hf hg).comp (contDiff_const.prodMk contDiff_id)
  have hlap : Δ (fun y ↦ wavePoisson2D f g t y) x =
      Δ (fun z ↦ kirchhoffWaveOp (f ∘ MeasureTheory.euclideanDropLast 2)
        (g ∘ MeasureTheory.euclideanDropLast 2) 0 t z) (embedPlaneCLM x) := by
    rw [hspace, laplacian_comp_euclideanDropLast hu2, embedPlaneCLM_apply,
      euclideanDropLast_succ_embed]
  rw [htime, hlap]
  exact kirchhoffWaveOp_waveEq (by simp) hf3 hg3 0 t (embedPlaneCLM x)

/-- **Classical two-dimensional wave equation with zero initial position** (`g ∈ C^2(ℝ², F)`). -/
theorem wavePoisson2D_zero_waveEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : EuclideanSpace ℝ (Fin 2) → F} (hg : ContDiff ℝ 2 g) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (fun s ↦ wavePoisson2D (0 : EuclideanSpace ℝ (Fin 2) → F) g s x)) t -
      Δ (fun y ↦ wavePoisson2D (0 : EuclideanSpace ℝ (Fin 2) → F) g t y) x = 0 :=
  wavePoisson2D_waveEq contDiff_const hg t x

end CauchyProblem

/-! ### Closed-ball integral representation and finite propagation speed -/

section ClosedBallAndSupport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For `t > 0` and any function `g : ℝ² → F` continuous on `closedBall x t`, the light-cone
integrand `(t² - ‖x - y‖²)^(-1/2) • g y` is integrable on `closedBall x t`. -/
theorem integrableOn_closedBall_inv_sqrt_smul {g : EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (ht : 0 < t) {x : EuclideanSpace ℝ (Fin 2)} (hg : ContinuousOn g (closedBall x t)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ • g y)
      (closedBall x t) := by
  let H : EuclideanSpace ℝ (Fin 2) → F := fun y ↦ (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ • g y
  have hrestrict : (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (closedBall x t) =
      volume.restrict (ball x t) := by
    have hsplit : closedBall x t = ball x t ∪ sphere x t := by
      ext y; simp [le_iff_lt_or_eq]
    rw [hsplit, Measure.restrict_union (disjoint_left.mpr fun y h1 h2 ↦
      (mem_ball.mp h1).ne (mem_sphere.mp h2)) isClosed_sphere.measurableSet,
      Measure.restrict_eq_zero.mpr (Measure.addHaar_sphere volume x t), add_zero]
  change Integrable H (volume.restrict (closedBall x t))
  rw [hrestrict]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.addLeft x).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_left volume x
  have hpre : e ⁻¹' ball x t = ball (0 : EuclideanSpace ℝ (Fin 2)) t := by
    ext z; simp [e, dist_eq_norm]
  have h1 : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      t⁻¹ • ((Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • g (x + t • ξ))) (ball 0 1) := by
    refine (integrableOn_ball_inv_sqrt_smul_of_continuousOn ?_).smul t⁻¹
    refine hg.comp (continuous_const.add (continuous_const_smul t)).continuousOn fun ξ hξ ↦ ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.mp hξ)
  have h2 : Integrable ((ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
      (fun ξ ↦ H (x + t • ξ))) volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine h1.congr_fun (fun ξ _ ↦ ?_) measurableSet_ball
    have hsqrt : Real.sqrt (t ^ 2 - ‖x - (x + t • ξ)‖ ^ 2) = t * Real.sqrt (1 - ‖ξ‖ ^ 2) := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
        ← mul_one_sub, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    simp only [H, hsqrt, mul_inv, smul_smul]
  have h3 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ((ball (0 : EuclideanSpace ℝ (Fin 2)) t).indicator (fun z ↦ H (x + z))) (t • ξ)) volume := by
    refine h2.congr (ae_of_all _ fun ξ ↦ ?_)
    have hmem : t • ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) t ↔
        ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_lt_iff_lt_one_right ht
    by_cases hξ : ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · simp [hξ, hmem.mpr hξ]
    · simp [hξ, mt hmem.mp hξ]
  have h4 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ H (x + z)) (ball 0 t) := by
    rw [← integrable_indicator_iff measurableSet_ball]
    exact (integrable_comp_smul_iff volume _ ht.ne').mp h3
  rw [← hpre] at h4
  exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp h4

/-- **Closed-ball representation for zero initial position.** For `t > 0` and any
`g : ℝ² → F`, substituting `y = x + t • ξ` converts `wavePoisson2D 0 g t x` to the light-cone
kernel integral over `closedBall x t`:
`wavePoisson2D 0 g t x = (2π)⁻¹ • ∫ y in closedBall x t, (t² - ‖x - y‖²)^(-1/2) • g y`. -/
theorem wavePoisson2D_zero_eq_integral_closedBall (g : EuclideanSpace ℝ (Fin 2) → F)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D (0 : EuclideanSpace ℝ (Fin 2) → F) g t x =
      (2 * Real.pi)⁻¹ • ∫ y in closedBall x t, (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ • g y := by
  let H : EuclideanSpace ℝ (Fin 2) → F := fun y ↦
    (Real.sqrt (t ^ 2 - ‖x - y‖ ^ 2))⁻¹ • g y
  have hcongr : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
      ((0 : EuclideanSpace ℝ (Fin 2) → F) (x + t • ξ) +
        t • fderiv ℝ (0 : EuclideanSpace ℝ (Fin 2) → F) (x + t • ξ) ξ + t • g (x + t • ξ))) =
      fun ξ ↦ t ^ 2 • H (x + t • ξ) := by
    ext ξ
    have hsqrt : Real.sqrt (t ^ 2 - ‖x - (x + t • ξ)‖ ^ 2) = t * Real.sqrt (1 - ‖ξ‖ ^ 2) := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
        ← mul_one_sub, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2) → F) (x + t • ξ) +
        t • fderiv ℝ (0 : EuclideanSpace ℝ (Fin 2) → F) (x + t • ξ) ξ + t • g (x + t • ξ) =
        t • g (x + t • ξ) := by
      rw [show (0 : EuclideanSpace ℝ (Fin 2) → F) = fun _ ↦ (0 : F) from rfl]
      simp
    rw [h0]
    simp only [H, hsqrt, mul_inv, smul_smul]
    congr 1
    rw [sq t, mul_assoc t t, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul, mul_comm]
  have hsmul_ball : t • ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      ball (0 : EuclideanSpace ℝ (Fin 2)) t := by
    ext z
    simp only [mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht, mul_one]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.addLeft x).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_left volume x
  have hpre : e ⁻¹' ball x t = ball (0 : EuclideanSpace ℝ (Fin 2)) t := by
    ext z
    simp [e, dist_eq_norm]
  have hball_eq_closed : (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (closedBall x t) =
      volume.restrict (ball x t) := by
    have hsplit : closedBall x t = ball x t ∪ sphere x t := by
      ext y; simp [le_iff_lt_or_eq]
    rw [hsplit, Measure.restrict_union (disjoint_left.mpr fun y h1 h2 ↦
      (mem_ball.mp h1).ne (mem_sphere.mp h2)) isClosed_sphere.measurableSet,
      Measure.restrict_eq_zero.mpr (Measure.addHaar_sphere volume x t), add_zero]
  have hchange : ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, t ^ 2 • H (x + t • ξ) =
      ∫ y in closedBall x t, H y := by
    rw [integral_smul,
      Measure.setIntegral_comp_smul_of_pos volume (fun z ↦ H (x + z)) (ball 0 1) ht,
      finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 ht.ne'), one_smul,
      hsmul_ball, ← hpre]
    have he_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ H (x + z)) = fun z ↦ H (e z) := rfl
    rw [he_eq, hmp.setIntegral_preimage_emb e.measurableEmbedding H (ball x t), ← hball_eq_closed]
  rw [wavePoisson2D_def, hcongr, hchange]

/-- **Support locality on closed light-cone discs.** If `f` and `g` vanish identically on
`closedBall x |t|` (including `t = 0`, where `closedBall x 0 = {x}`), then
`wavePoisson2D f g t x = 0`. -/
theorem wavePoisson2D_eq_zero_of_eqOn_closedBall {f g : EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : EqOn f 0 (closedBall x |t|))
    (hg : EqOn g 0 (closedBall x |t|)) :
    wavePoisson2D f g t x = 0 := by
  rw [wavePoisson2D_def]
  suffices hzero : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
        (f (x + t • ξ) + t • fderiv ℝ f (x + t • ξ) ξ + t • g (x + t • ξ)) = 0 by
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero, smul_zero]
  intro ξ hξ
  rcases eq_or_ne t 0 with rfl | ht
  · have hx_mem : x ∈ closedBall x |0| := mem_closedBall_self (abs_nonneg 0)
    simp [hf hx_mem]
  · have hmem_ball : x + t • ξ ∈ ball x |t| := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hξ) (abs_pos.mpr ht)
    have hev : f =ᶠ[𝓝 (x + t • ξ)] (0 : EuclideanSpace ℝ (Fin 2) → F) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball x |t|, isOpen_ball.mem_nhds hmem_ball, fun y hy ↦ hf (ball_subset_closedBall hy)⟩
    rw [hf (ball_subset_closedBall hmem_ball), hg (ball_subset_closedBall hmem_ball),
      hev.fderiv_eq]
    simp

/-- **Support locality on open light-cone discs (`t ≠ 0`).** If `t ≠ 0` and `f, g` vanish
identically on `ball x |t|`, then `wavePoisson2D f g t x = 0`. -/
theorem wavePoisson2D_eq_zero_of_eqOn_ball {f g : EuclideanSpace ℝ (Fin 2) → F} {t : ℝ}
    (ht : t ≠ 0) {x : EuclideanSpace ℝ (Fin 2)} (hf : EqOn f 0 (ball x |t|))
    (hg : EqOn g 0 (ball x |t|)) :
    wavePoisson2D f g t x = 0 := by
  rw [wavePoisson2D_def]
  suffices hzero : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
        (f (x + t • ξ) + t • fderiv ℝ f (x + t • ξ) ξ + t • g (x + t • ξ)) = 0 by
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero, smul_zero]
  intro ξ hξ
  have hmem_ball : x + t • ξ ∈ ball x |t| := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hξ) (abs_pos.mpr ht)
  have hev : f =ᶠ[𝓝 (x + t • ξ)] (0 : EuclideanSpace ℝ (Fin 2) → F) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x |t|, isOpen_ball.mem_nhds hmem_ball, hf⟩
  rw [hf hmem_ball, hg hmem_ball, hev.fderiv_eq]
  simp

/-- **Finite propagation speed (exterior of the light cone).** If `f` and `g` are supported inside
`closedBall x₀ R` and `|t| < ‖x - x₀‖ - R`, then `wavePoisson2D f g t x = 0`. -/
theorem wavePoisson2D_eq_zero_of_support_subset {f g : EuclideanSpace ℝ (Fin 2) → F}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hsupp_f : Function.support f ⊆ closedBall x₀ R)
    (hsupp_g : Function.support g ⊆ closedBall x₀ R) {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hlt : |t| < ‖x - x₀‖ - R) :
    wavePoisson2D f g t x = 0 := by
  have hnot : ∀ y ∈ closedBall x |t|, y ∉ closedBall x₀ R := fun y hy hyR ↦ by
    have htri := dist_triangle x y x₀
    rw [dist_comm x y, dist_eq_norm x x₀] at htri
    linarith [mem_closedBall.mp hy, mem_closedBall.mp hyR]
  exact wavePoisson2D_eq_zero_of_eqOn_closedBall
    (fun y hy ↦ Function.notMem_support.mp fun hf ↦ hnot y hy (hsupp_f hf))
    (fun y hy ↦ Function.notMem_support.mp fun hg ↦ hnot y hy (hsupp_g hg))

end ClosedBallAndSupport

/-! ### Non-vacuity witnesses -/

section Witness

/-- Explicit evaluation on constant initial data:
`wavePoisson2D (fun _ ↦ c₀) (fun _ ↦ c₁) t x = c₀ + t • c₁`. -/
theorem wavePoisson2D_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (c₀ c₁ : F) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D (fun _ ↦ c₀) (fun _ ↦ c₁) t x = c₀ + t • c₁ := by
  rw [wavePoisson2D_def]
  have hcongr : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
      (c₀ + t • fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀) (x + t • ξ) ξ + t • c₁)) =
      fun ξ ↦ (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ • (c₀ + t • c₁) := by
    ext ξ
    simp
  rw [hcongr, integral_smul_const, integral_ball_inv_sqrt_one_sub_norm_sq, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]

/-- Explicit non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for `f y = ‖y‖ ^ 2` and `g = 0`,
`wavePoisson2D f 0 t x = ‖x‖ ^ 2 + 2 * t ^ 2` solves `∂ₜ² u - Δₓ u = 0`. -/
theorem wavePoisson2D_witness_norm_sq (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) 0 t x = ‖x‖ ^ 2 + 2 * t ^ 2 ∧
      deriv (deriv (fun s ↦
        wavePoisson2D (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) 0 s x)) t -
        Δ (fun y ↦
          wavePoisson2D (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) 0 t y) x = 0 := by
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hf3 : ContDiff ℝ 3 f := contDiff_norm_sq ℝ
  refine ⟨?_, wavePoisson2D_waveEq hf3 contDiff_const t x⟩
  have hf1 : ContDiff ℝ 1 f := hf3.of_le (by norm_num)
  have h0_comp : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∘ MeasureTheory.euclideanDropLast 2 = 0 := rfl
  rw [wavePoisson2D_eq_kirchhoffWaveOp hf1 continuous_zero t x, kirchhoffWaveOp_def,
    h0_comp, sphericalMean_zero, smul_zero, add_zero]
  have hodd : ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ⟪x, (η : EuclideanSpace ℝ (Fin 2))⟫_ℝ
      ∂volume.toSphere = 0 := by
    have hmean := sphericalMean_neg_radius (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, y⟫_ℝ) 1 0
    simp only [sphericalMean_def, zero_add, neg_smul, one_smul, inner_neg_right,
      average_fun_neg] at hmean
    have h0 : ⨍ η : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ⟪x, (η : EuclideanSpace ℝ (Fin 2))⟫_ℝ ∂volume.toSphere = 0 := by linarith
    rw [average_eq, smul_eq_mul, mul_eq_zero, MeasureTheory.toSphere_real_univ_fin_two] at h0
    exact h0.resolve_left (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  have hlin_zero : ∀ s : ℝ,
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪x, MeasureTheory.euclideanDropLast 2 (θ : EuclideanSpace ℝ (Fin 3))⟫_ℝ
        ∂volume.toSphere = 0 := fun _ ↦ by
    have hc : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪x, MeasureTheory.euclideanDropLast 2 (θ : EuclideanSpace ℝ (Fin 3))⟫_ℝ :=
      continuous_const.inner ((MeasureTheory.continuous_euclideanDropLast 2).comp
        continuous_subtypeVal)
    rw [MeasureTheory.integral_toSphere_fin_succ_of_continuous 1 hc]
    have hslice : ∀ u : ℝ,
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ⟪x, MeasureTheory.euclideanDropLast 2
            (MeasureTheory.sphereSlice η u : EuclideanSpace ℝ (Fin 3))⟫_ℝ ∂volume.toSphere) = 0 :=
      fun u ↦ by
        simp_rw [MeasureTheory.euclideanDropLast_sphereSlice, real_inner_smul_right,
          integral_const_mul, hodd, mul_zero]
    simp_rw [hslice, smul_zero, intervalIntegral.integral_zero]
  have hsq_drop :
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖MeasureTheory.euclideanDropLast 2 (θ : EuclideanSpace ℝ (Fin 3))‖ ^ 2
        ∂volume.toSphere = (8 / 3 : ℝ) * Real.pi := by
    have hm : AEStronglyMeasurable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ‖MeasureTheory.euclideanDropLast 2 (θ : EuclideanSpace ℝ (Fin 3))‖ ^ 2)
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
      (((continuous_norm.comp (MeasureTheory.continuous_euclideanDropLast 2)).pow 2).comp
        continuous_subtypeVal).aestronglyMeasurable
    have hred := MeasureTheory.integral_toSphere_fin_succ_mul_cos_pow 1 2
      (g := fun θ ↦ ‖MeasureTheory.euclideanDropLast 2 (θ : EuclideanSpace ℝ (Fin 3))‖ ^ 2)
      (f := fun _ ↦ (1 : ℝ)) hm (integrable_const 1) fun η u _ ↦ by
        rw [MeasureTheory.euclideanDropLast_sphereSlice, norm_smul, norm_eq_of_mem_sphere η,
          mul_one, Real.norm_eq_abs, sq_abs, one_mul]
    rw [hred, integral_const, smul_eq_mul, mul_one, MeasureTheory.toSphere_real_univ_fin_two,
      show (1 + 2 : ℕ) = 1 + 2 from rfl, MeasureTheory.integral_cos_pow_neg_pi_div_two_succ 1,
      MeasureTheory.integral_cos_pow_neg_pi_div_two_one]
    norm_num
    ring
  have hmean_eq : ∀ s : ℝ,
      sphericalMean (f ∘ MeasureTheory.euclideanDropLast 2) s
          ((MeasureTheory.euclideanSpaceSuccEquiv 2).symm (WithLp.toLp 2 (x, (0 : ℝ)))) =
        ‖x‖ ^ 2 + (2 / 3 : ℝ) * s ^ 2 := fun s ↦ by
    have hpt : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (f ∘ MeasureTheory.euclideanDropLast 2)
          ((MeasureTheory.euclideanSpaceSuccEquiv 2).symm (WithLp.toLp 2 (x, (0 : ℝ))) +
            s • (θ : EuclideanSpace ℝ (Fin 3))) =
          ‖x‖ ^ 2 + (2 * s) * ⟪x, MeasureTheory.euclideanDropLast 2 (θ : _)⟫_ℝ +
            s ^ 2 * ‖MeasureTheory.euclideanDropLast 2 (θ : _)‖ ^ 2 := fun θ ↦ by
      dsimp only [Function.comp_apply, f]
      rw [euclideanDropLast_add, euclideanDropLast_succ_embed, MeasureTheory.euclideanDropLast_smul,
        norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      ring
    have hi1 : Integrable (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ ‖x‖ ^ 2)
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := integrable_const _
    have hi2 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (2 * s) * ⟪x, MeasureTheory.euclideanDropLast 2 (θ : _)⟫_ℝ)
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
      (continuous_const.mul (continuous_const.inner
        ((MeasureTheory.continuous_euclideanDropLast 2).comp
          continuous_subtypeVal))).integrable_toSphere
    have hi3 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        s ^ 2 * ‖MeasureTheory.euclideanDropLast 2 (θ : _)‖ ^ 2)
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
      (continuous_const.mul (((continuous_norm.comp
        (MeasureTheory.continuous_euclideanDropLast 2)).pow 2).comp
          continuous_subtypeVal)).integrable_toSphere
    have hadd1 : (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (‖x‖ ^ 2 + (2 * s) * ⟪x, MeasureTheory.euclideanDropLast 2 (θ : _)⟫_ℝ) ∂volume.toSphere) =
        (∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖x‖ ^ 2 ∂volume.toSphere) +
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (2 * s) * ⟪x, MeasureTheory.euclideanDropLast 2 (θ : _)⟫_ℝ ∂volume.toSphere :=
      integral_add hi1 hi2
    have hadd2 : (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (‖x‖ ^ 2 + (2 * s) * ⟪x, MeasureTheory.euclideanDropLast 2 (θ : _)⟫_ℝ +
          s ^ 2 * ‖MeasureTheory.euclideanDropLast 2 (θ : _)‖ ^ 2) ∂volume.toSphere) =
        (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (‖x‖ ^ 2 + (2 * s) * ⟪x, MeasureTheory.euclideanDropLast 2 (θ : _)⟫_ℝ)
          ∂volume.toSphere) +
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            s ^ 2 * ‖MeasureTheory.euclideanDropLast 2 (θ : _)‖ ^ 2 ∂volume.toSphere :=
      integral_add (hi1.add hi2) hi3
    rw [sphericalMean_eq_integral, MeasureTheory.toSphere_real_univ_fin_three]
    simp_rw [hpt]
    rw [hadd2, hadd1, integral_const, MeasureTheory.toSphere_real_univ_fin_three,
      integral_const_mul, integral_const_mul, hlin_zero s, hsq_drop]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp [Real.pi_ne_zero]
    ring
  have hfun : (fun s : ℝ ↦ (s - 0) •
      sphericalMean (f ∘ MeasureTheory.euclideanDropLast 2) (s - 0)
        ((MeasureTheory.euclideanSpaceSuccEquiv 2).symm (WithLp.toLp 2 (x, (0 : ℝ))))) =
      fun s ↦ s * ‖x‖ ^ 2 + (2 / 3 : ℝ) * s ^ 3 := funext fun s ↦ by
    rw [sub_zero, hmean_eq s, smul_eq_mul]
    ring
  rw [hfun]
  exact (((hasDerivAt_id' t).mul_const (‖x‖ ^ 2)).add
    ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))).congr_deriv (by ring) |>.deriv

end Witness

end PlanarWave

end
