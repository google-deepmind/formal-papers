/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.PDE.HeatKernel.Smoothing
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Planar Heat-Kernel Polar Integration, Quadratic Laplace Bridge, and Disk Masses

This module develops two-dimensional ($\dim_{\mathbb{R}} E = 2$) radial integration, the quadratic
change of variables $\rho = r^2$, the Gaussian–Laplace transform bridge, exact centered disk and
exterior masses of `TauCeti.heatKernel`, and radial origin convolution formulas:

1. **Planar polar formula and $\rho = r^2$ Laplace bridge**: exact polar integration in dimension
   $2$ (`MeasureTheory.integrable_radial_two_iff`, `MeasureTheory.integral_radial_two_eq_smul`,
   `MeasureTheory.integral_radial_two_eq`), the quadratic substitution $\rho = r^2$ on $(0, \infty)$
   (`MeasureTheory.integrableOn_Ioi_mul_comp_sq_iff`, `MeasureTheory.integral_mul_comp_sq_Ioi`,
   `MeasureTheory.integral_mul_exp_sq_eq_integral_sqrt`), and Gaussian–Laplace equivalence
   (`MeasureTheory.integrable_exp_neg_div_mul_radial_iff`,
   `MeasureTheory.integral_exp_neg_div_mul_radial_eq`).
2. **Exact centered disk/complement masses and origin convolution**: exact planar heat-kernel
   masses (`MeasureTheory.integral_heatKernel_ball_two`,
   `MeasureTheory.integral_heatKernel_closedBall_two`,
   `MeasureTheory.integral_heatKernel_compl_ball_two`), radial origin evaluation
   (`MeasureTheory.heatKernel_convolution_two_origin_eq`,
   `MeasureTheory.heatKernel_convolution_two_origin_eq_laplace`), and parabolic disk evaluation on
   `EuclideanSpace ℝ (Fin 2)` (`MeasureTheory.integral_heatKernel_ball_two_sqrt`).

## Main declarations

* `MeasureTheory.integrable_radial_two_iff`, `MeasureTheory.integral_radial_two_eq_smul`,
  `MeasureTheory.integral_radial_two_eq`, `MeasureTheory.integrableOn_Ioi_mul_comp_sq_iff`,
  `MeasureTheory.integral_mul_comp_sq_Ioi`, `MeasureTheory.integral_mul_exp_sq_eq_integral_sqrt`,
  `MeasureTheory.integrable_exp_neg_div_mul_radial_iff`,
  `MeasureTheory.integral_exp_neg_div_mul_radial_eq`:
  planar radial substitution and Gaussian–Laplace bridge.
* `MeasureTheory.integral_heatKernel_ball_two`, `MeasureTheory.integral_heatKernel_closedBall_two`,
  `MeasureTheory.integral_heatKernel_compl_ball_two`,
  `MeasureTheory.heatKernel_convolution_two_origin_eq`,
  `MeasureTheory.heatKernel_convolution_two_origin_eq_laplace`:
  exact centered disk/exterior masses and origin Laplace formulas.
* `MeasureTheory.integral_heatKernel_ball_two_sqrt`:
  parabolic disk witness on `EuclideanSpace ℝ (Fin 2)`.

## References

* Patrick Maheux, *Upper bounds for the blow-up time of the 2-D parabolic-elliptic
  Patlak-Keller-Segel model of chemotaxis*, arXiv:2306.07076 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Module Real Set Topology TauCeti
open scoped Convolution ENNReal InnerProductSpace NNReal

/-! ### 1. Planar radial integration and quadratic Laplace bridge -/

section PlanarLaplaceBridge

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In dimension `2`, `volume.real (ball 0 1) = π`. -/
private lemma real_volume_unit_ball_two (hdim : finrank ℝ E = 2) :
    volume.real (Metric.ball (0 : E) 1) = π := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := InnerProductSpace.volume_ball_of_dim_even (E := E) (k := 1) (by omega) 0 1
  simp only [ENNReal.ofReal_one, one_pow, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    one_mul] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal pi_nonneg]

/-- In dimension `2`, integrability of a radial function `x ↦ g ‖x‖` is equivalent to
integrability of `r ↦ r • g r` on `(0, ∞)`. -/
theorem integrable_radial_two_iff (hdim : finrank ℝ E = 2) (g : ℝ → F) :
    Integrable (fun x : E ↦ g ‖x‖) ↔ IntegrableOn (fun r : ℝ ↦ r • g r) (Ioi 0) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  simpa [hdim] using integrable_fun_norm_addHaar (μ := (volume : Measure E)) (f := g)

/-- In dimension `2`, the vector-valued Bochner integral of a radial function `x ↦ g ‖x‖`
equals `(2 * π) • ∫ r in Ioi 0, r • g r`. -/
theorem integral_radial_two_eq_smul (hdim : finrank ℝ E = 2) (g : ℝ → F) :
    ∫ x : E, g ‖x‖ = (2 * π) • ∫ r in Ioi (0 : ℝ), r • g r := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [integral_fun_norm_addHaar (μ := (volume : Measure E)) g, hdim,
    real_volume_unit_ball_two hdim]
  simp only [Nat.reduceSub, pow_one]
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul]

/-- In dimension `2`, the real-valued Bochner integral of a radial function `x ↦ g ‖x‖`
equals `2 * π * ∫ r in Ioi 0, r * g r`. -/
theorem integral_radial_two_eq (hdim : finrank ℝ E = 2) (g : ℝ → ℝ) :
    ∫ x : E, g ‖x‖ = 2 * π * ∫ r in Ioi (0 : ℝ), r * g r := by
  simpa only [smul_eq_mul] using integral_radial_two_eq_smul hdim g

/-- The substitution `ρ = r ^ 2` on `Ioi 0` preserves `IntegrableOn` against the weight `r`. -/
theorem integrableOn_Ioi_mul_comp_sq_iff (g : ℝ → F) :
    IntegrableOn (fun r : ℝ ↦ r • g (r ^ 2)) (Ioi 0) ↔ IntegrableOn g (Ioi 0) := by
  have h := integrableOn_Ioi_comp_rpow_iff g (p := 2) (by norm_num)
  have heq : (fun r : ℝ ↦ (|(2 : ℝ)| * r ^ ((2 : ℝ) - 1)) • g (r ^ (2 : ℝ))) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] fun r ↦ (2 : ℝ) • (r • g (r ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [mem_Ioi] at hr
    norm_num [rpow_two, rpow_one, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_smul, mul_comm]
  rw [integrableOn_congr_fun_ae heq] at h
  rw [← h]
  exact (integrable_smul_iff (by norm_num : (2 : ℝ) ≠ 0)
    (f := fun r : ℝ ↦ r • g (r ^ 2))).symm

/-- The `ρ = r ^ 2` (`dρ = 2 r dr`) substitution on `(0, ∞)`:
`2 * ∫ r in Ioi 0, r * g (r ^ 2) = ∫ ρ in Ioi 0, g ρ`. -/
theorem integral_mul_comp_sq_Ioi (g : ℝ → ℝ) :
    2 * ∫ r in Ioi (0 : ℝ), r * g (r ^ 2) = ∫ ρ in Ioi (0 : ℝ), g ρ := by
  have h := integral_comp_rpow_Ioi_of_pos (g := g) (p := 2) zero_lt_two
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [mem_Ioi] at hr
  norm_num [rpow_two, rpow_one, smul_eq_mul]
  ring

/-- Planar radial Gaussian substitution `ρ = r ^ 2`:
`2 * π * ∫ r in Ioi 0, r * exp (-c * r ^ 2) * h r = π * ∫ ρ in Ioi 0, exp (-c * ρ) * h (√ρ)`. -/
theorem integral_mul_exp_sq_eq_integral_sqrt (c : ℝ) (h : ℝ → ℝ) :
    2 * π * ∫ r in Ioi (0 : ℝ), r * exp (-c * r ^ 2) * h r =
      π * ∫ ρ in Ioi (0 : ℝ), exp (-c * ρ) * h (√ρ) := by
  let g' : ℝ → ℝ := fun ρ ↦ exp (-c * ρ) * h (√ρ)
  have heq : ∫ r in Ioi (0 : ℝ), r * exp (-c * r ^ 2) * h r =
      ∫ r in Ioi (0 : ℝ), r * g' (r ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [mem_Ioi] at hr
    dsimp only [g']
    rw [sqrt_sq hr.le]
    ring
  have heq2 : 2 * π * ∫ r in Ioi (0 : ℝ), r * g' (r ^ 2) =
      π * (2 * ∫ r in Ioi (0 : ℝ), r * g' (r ^ 2)) := by ring
  rw [heq, heq2, integral_mul_comp_sq_Ioi g']

/-- In dimension `2`, integrability of `x ↦ exp (-‖x‖ ^ 2 / (4 * t)) * h ‖x‖` reduces to
integrability of the Laplace integrand `ρ ↦ exp (-ρ / (4 * t)) * h (√ρ)` on `(0, ∞)`. -/
theorem integrable_exp_neg_div_mul_radial_iff (hdim : finrank ℝ E = 2)
    (t : ℝ) (h : ℝ → ℝ) :
    Integrable (fun x : E ↦ exp (-‖x‖ ^ 2 / (4 * t)) * h ‖x‖) ↔
      IntegrableOn (fun ρ : ℝ ↦ exp (-ρ / (4 * t)) * h (√ρ)) (Ioi 0) := by
  have hc : (fun x : E ↦ exp (-‖x‖ ^ 2 / (4 * t)) * h ‖x‖) =
      fun x ↦ (fun r : ℝ ↦ exp (-r ^ 2 / (4 * t)) * h r) ‖x‖ := rfl
  rw [hc, integrable_radial_two_iff hdim (fun r : ℝ ↦ exp (-r ^ 2 / (4 * t)) * h r)]
  have heq : (fun r : ℝ ↦ r • (exp (-r ^ 2 / (4 * t)) * h r)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r : ℝ ↦ r • (fun ρ : ℝ ↦ exp (-ρ / (4 * t)) * h (√ρ)) (r ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [mem_Ioi] at hr
    simp only [smul_eq_mul, sqrt_sq hr.le]
  rw [integrableOn_congr_fun_ae heq]
  exact integrableOn_Ioi_mul_comp_sq_iff (fun ρ : ℝ ↦ exp (-ρ / (4 * t)) * h (√ρ))

/-- **Planar Gaussian-radial Laplace bridge.** In dimension `2`, for any `t : ℝ` and `h : ℝ → ℝ`:
`∫ x : E, exp (-‖x‖ ^ 2 / (4 * t)) * h ‖x‖ = π * ∫ ρ in Ioi 0, exp (-ρ / (4 * t)) * h (√ρ)`. -/
theorem integral_exp_neg_div_mul_radial_eq (hdim : finrank ℝ E = 2)
    (t : ℝ) (h : ℝ → ℝ) :
    ∫ x : E, exp (-‖x‖ ^ 2 / (4 * t)) * h ‖x‖ =
      π * ∫ ρ in Ioi (0 : ℝ), exp (-ρ / (4 * t)) * h (√ρ) := by
  have heq : (fun x : E ↦ exp (-‖x‖ ^ 2 / (4 * t)) * h ‖x‖) =
      fun x ↦ (fun r : ℝ ↦ exp (-r ^ 2 / (4 * t)) * h r) ‖x‖ := rfl
  rw [heq, integral_radial_two_eq hdim (fun r : ℝ ↦ exp (-r ^ 2 / (4 * t)) * h r)]
  have heq2 : (fun r : ℝ ↦ r * (exp (-r ^ 2 / (4 * t)) * h r)) =
      fun r ↦ r * exp (-(4 * t)⁻¹ * r ^ 2) * h r := funext fun r ↦ by ring_nf
  have heq3 : (fun ρ : ℝ ↦ exp (-(4 * t)⁻¹ * ρ) * h (√ρ)) =
      fun ρ ↦ exp (-ρ / (4 * t)) * h (√ρ) := funext fun ρ ↦ by ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrFun heq2 r,
    integral_mul_exp_sq_eq_integral_sqrt (4 * t)⁻¹ h,
    setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ congrFun heq3 ρ]

/-! ### 2. Centered disk and complement masses and origin Laplace formulas -/

/-- **Exact planar heat-kernel mass on a centered open disk.** For `finrank ℝ E = 2`, `0 < t`,
and `0 ≤ R`: `∫ x in ball 0 R, heatKernel t x = 1 - exp (-R ^ 2 / (4 * t))`. -/
theorem integral_heatKernel_ball_two (hdim : finrank ℝ E = 2) {t : ℝ} (ht : 0 < t)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : E) R, heatKernel t x = 1 - exp (-R ^ 2 / (4 * t)) := by
  have h4πt : (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) = (4 * π * t)⁻¹ := by
    rw [hdim]
    norm_num [rpow_neg_one]
  let g : ℝ → ℝ := (Iio R).indicator fun r ↦ (4 * π * t)⁻¹ * exp (-r ^ 2 / (4 * t))
  have hind : ∫ x in Metric.ball (0 : E) R, heatKernel t x = ∫ x : E, g ‖x‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball (0 : E) R
    · have hxr : ‖x‖ ∈ Iio R := by simpa [mem_ball_zero_iff] using hx
      simp [g, hx, hxr, heatKernel_apply, h4πt]
    · have hxr : ‖x‖ ∉ Iio R := by simpa [mem_ball_zero_iff] using hx
      simp [g, hx, hxr]
  rw [hind, integral_radial_two_eq hdim g]
  have hIoo : ∫ r in Ioi (0 : ℝ), r * g r =
      ∫ r in (0 : ℝ)..R, (4 * π * t)⁻¹ * (r * exp (-r ^ 2 / (4 * t))) := by
    rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hr0 : 0 < r
    · by_cases hrR : r < R
      · dsimp only [g]
        rw [indicator_of_mem (mem_Ioi.2 hr0), indicator_of_mem (mem_Iio.2 hrR),
          indicator_of_mem (mem_Ioo.2 ⟨hr0, hrR⟩)]
        ring
      · simp [g, hr0, hrR]
    · simp [g, hr0]
  rw [hIoo, intervalIntegral.integral_const_mul]
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun s : ℝ ↦ -(2 * t) * exp (-s ^ 2 / (4 * t)))
        (r * exp (-r ^ 2 / (4 * t))) r := fun r _ ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (4 * t)) (-r / (2 * t)) r := by
      have := (hasDerivAt_pow 2 r).neg.div_const (4 * t)
      refine this.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    refine (hsq.exp.const_mul (-(2 * t))).congr_deriv ?_
    have htne : t ≠ 0 := ht.ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.mul (continuous_exp.comp
      ((continuous_pow 2).neg.div_const _))).intervalIntegrable 0 R)]
  have hpi : π ≠ 0 := pi_ne_zero
  have htne : t ≠ 0 := ht.ne'
  norm_num
  field_simp
  ring

/-- **Exact planar heat-kernel mass on a centered closed disk.** For `finrank ℝ E = 2`, `0 < t`,
and `0 ≤ R`: `∫ x in closedBall 0 R, heatKernel t x = 1 - exp (-R ^ 2 / (4 * t))`. -/
theorem integral_heatKernel_closedBall_two (hdim : finrank ℝ E = 2) {t : ℝ} (ht : 0 < t)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Metric.closedBall (0 : E) R, heatKernel t x = 1 - exp (-R ^ 2 / (4 * t)) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [setIntegral_congr_set (Measure.addHaar_closedBall_ae_eq_ball volume 0 R),
    integral_heatKernel_ball_two hdim ht hR]

/-- **Exact planar heat-kernel tail mass outside a centered disk.** For `finrank ℝ E = 2`,
`0 < t`, and `0 ≤ R`: `∫ x in (ball 0 R)ᶜ, heatKernel t x = exp (-R ^ 2 / (4 * t))`. -/
theorem integral_heatKernel_compl_ball_two (hdim : finrank ℝ E = 2) {t : ℝ} (ht : 0 < t)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (Metric.ball (0 : E) R)ᶜ, heatKernel t x = exp (-R ^ 2 / (4 * t)) := by
  rw [setIntegral_compl measurableSet_ball (integrable_heatKernel ht), integral_heatKernel ht,
    integral_heatKernel_ball_two hdim ht hR]
  ring

/-- In dimension `2`, for a radial function `u x = g ‖x‖`, `(heatKernel t ⋆ u) 0` equals
`(2 * t)⁻¹ * ∫ r in Ioi 0, r * exp (-r ^ 2 / (4 * t)) * g r`. -/
theorem heatKernel_convolution_two_origin_eq (hdim : finrank ℝ E = 2) {t : ℝ} (ht : 0 < t)
    {u : E → ℝ} {g : ℝ → ℝ} (hu : ∀ x : E, u x = g ‖x‖) :
    (heatKernel t ⋆ u) 0 =
      (2 * t)⁻¹ * ∫ r in Ioi (0 : ℝ), r * exp (-r ^ 2 / (4 * t)) * g r := by
  have h4πt : (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) = (4 * π * t)⁻¹ := by
    rw [hdim]
    norm_num [rpow_neg_one]
  rw [convolution_lsmul]
  have heq : (fun y : E ↦ heatKernel t y • u (0 - y)) =
      fun y ↦ (fun r : ℝ ↦ (4 * π * t)⁻¹ * (exp (-r ^ 2 / (4 * t)) * g r)) ‖y‖ := by
    ext y
    rw [smul_eq_mul, zero_sub, hu (-y), norm_neg, heatKernel_apply, h4πt, mul_assoc]
  rw [heq, integral_radial_two_eq hdim
    (fun r : ℝ ↦ (4 * π * t)⁻¹ * (exp (-r ^ 2 / (4 * t)) * g r))]
  have heq2 : (fun r : ℝ ↦ r * ((4 * π * t)⁻¹ * (exp (-r ^ 2 / (4 * t)) * g r))) =
      fun r ↦ (4 * π * t)⁻¹ * (r * exp (-r ^ 2 / (4 * t)) * g r) := funext fun r ↦ by ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrFun heq2 r,
    integral_const_mul, ← mul_assoc]
  congr 1
  have hpi : π ≠ 0 := pi_ne_zero
  have htne : t ≠ 0 := ht.ne'
  field_simp
  ring

/-- In dimension `2`, for a radial function `u x = g ‖x‖`, `(heatKernel t ⋆ u) 0` equals the
Laplace integral `(4 * t)⁻¹ * ∫ ρ in Ioi 0, exp (-ρ / (4 * t)) * g (√ρ)`. -/
theorem heatKernel_convolution_two_origin_eq_laplace (hdim : finrank ℝ E = 2) {t : ℝ} (ht : 0 < t)
    {u : E → ℝ} {g : ℝ → ℝ} (hu : ∀ x : E, u x = g ‖x‖) :
    (heatKernel t ⋆ u) 0 =
      (4 * t)⁻¹ * ∫ ρ in Ioi (0 : ℝ), exp (-ρ / (4 * t)) * g (√ρ) := by
  rw [heatKernel_convolution_two_origin_eq hdim ht hu]
  have hpi : π ≠ 0 := pi_ne_zero
  have htne : t ≠ 0 := ht.ne'
  have hbridge := integral_mul_exp_sq_eq_integral_sqrt (4 * t)⁻¹ g
  have h1 : (fun r : ℝ ↦ r * exp (-(4 * t)⁻¹ * r ^ 2) * g r) =
      fun r ↦ r * exp (-r ^ 2 / (4 * t)) * g r := funext fun r ↦ by ring_nf
  have h2 : (fun ρ : ℝ ↦ exp (-(4 * t)⁻¹ * ρ) * g (√ρ)) =
      fun ρ ↦ exp (-ρ / (4 * t)) * g (√ρ) := funext fun ρ ↦ by ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrFun h1 r,
    setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ congrFun h2 ρ] at hbridge
  calc (2 * t)⁻¹ * ∫ r in Ioi (0 : ℝ), r * exp (-r ^ 2 / (4 * t)) * g r
      = (4 * π * t)⁻¹ * (2 * π * ∫ r in Ioi (0 : ℝ), r * exp (-r ^ 2 / (4 * t)) * g r) := by
        field_simp; ring
    _ = (4 * π * t)⁻¹ * (π * ∫ ρ in Ioi (0 : ℝ), exp (-ρ / (4 * t)) * g (√ρ)) := by
        rw [hbridge]
    _ = (4 * t)⁻¹ * ∫ ρ in Ioi (0 : ℝ), exp (-ρ / (4 * t)) * g (√ρ) := by
        field_simp

end PlanarLaplaceBridge

/-! ### 3. Concrete parabolic disk witness -/

section Witness

/-- Positive witness: in `EuclideanSpace ℝ (Fin 2)`, the heat kernel mass on the parabolic ball
of radius `2 * √t` equals `1 - exp (-1)` for every `0 < t`. -/
theorem integral_heatKernel_ball_two_sqrt {t : ℝ} (ht : 0 < t) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * √t), heatKernel t x =
      1 - exp (-1) := by
  rw [integral_heatKernel_ball_two (by simp) ht (by positivity)]
  have hsq : -(2 * √t) ^ 2 / (4 * t) = -1 := by
    rw [mul_pow, sq_sqrt ht.le]
    field_simp
    ring
  rw [hsq]

end Witness

end MeasureTheory
