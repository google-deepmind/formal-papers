module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import PaperLib.Analysis.Fourier.RieszPotential

/-!
# Polar Coordinates, Angular Bessel Integrals, and the 2D Hankel Transform

This module develops polar-coordinate integration on `EuclideanSpace ℝ (Fin 2)`, the complex
angular Bessel integrals, the order-`n` Hankel transform `hankelTransform`, and the exact action
of both the physics-normalized (`fourierPhys2D`, `fourierPhysInv2D`, as 2D specializations of
`MeasureTheory.fourierPhys`) and Mathlib-normalized (`𝓕`, `𝓕⁻`) two-dimensional Fourier
transforms on angular modes `g(r) exp(i n θ)`.

## Main declarations

* **Angular Bessel integrals** (`namespace Complex`):
  `Complex.integral_exp_angular_besselJ`, `Complex.integral_exp_angular_besselJ_zero_two_pi`,
  `Complex.integral_exp_angular_sub_besselJ`,
  `Complex.integral_exp_angular_sub_besselJ_zero_two_pi`,
  `Complex.integral_exp_angular_add_besselJ`,
  `Complex.integral_exp_angular_add_besselJ_zero_two_pi`.
* **Polar coordinates on `EuclideanSpace ℝ (Fin 2)`** (`namespace MeasureTheory`):
  `MeasureTheory.polarVec2D`, `MeasureTheory.norm_polarVec2D`, `MeasureTheory.inner_polarVec2D`,
  `MeasureTheory.integrable_polar_euclideanFinTwo_iff`,
  `MeasureTheory.integral_eq_polar_euclideanFinTwo`,
  `MeasureTheory.integral_eq_polar_euclideanFinTwo_zero_two_pi`,
  `MeasureTheory.lintegral_eq_polar_euclideanFinTwo`.
* **Order-`n` Hankel transform**:
  `MeasureTheory.hankelTransform`, `MeasureTheory.hankelTransform_add`,
  `MeasureTheory.hankelTransform_smul`, `MeasureTheory.hankelTransform_neg_order`,
  `MeasureTheory.hankelTransform_neg_arg`, `MeasureTheory.norm_hankelTransform_le`,
  `MeasureTheory.continuous_hankelTransform`.
* **2D Fourier transforms on angular modes**:
  `MeasureTheory.fourierPhys2D`, `MeasureTheory.fourierPhysInv2D`,
  `MeasureTheory.fourierPhys2D_eq_fourier`, `MeasureTheory.fourier_eq_fourierPhys2D`,
  `MeasureTheory.fourierPhysInv2D_eq_fourierInv`, `MeasureTheory.fourierInv_eq_fourierPhysInv2D`,
  `MeasureTheory.integrable_angularMode_iff`, `MeasureTheory.fourierPhys2D_angularMode`,
  `MeasureTheory.fourierPhys2D_angularMode_of_radial`,
  `MeasureTheory.fourierPhysInv2D_angularMode_raw`, `MeasureTheory.fourierPhysInv2D_angularMode`,
  `MeasureTheory.radialMultiplier_angularMode`,
  `MeasureTheory.fourierPhysInv2D_fourierPhys2D_angularMode`,
  `MeasureTheory.fourier_angularMode`, `MeasureTheory.fourierInv_angularMode`.
* **Witnesses**:
  `MeasureTheory.gaussianAngularMode`, `MeasureTheory.integrable_gaussianAngularMode`,
  `MeasureTheory.hankelTransform_gaussian_zero`,
  `MeasureTheory.fourierPhys2D_gaussianAngularMode_zero`,
  `MeasureTheory.integral_exp_angular_besselJ_zero_arg`,
  `MeasureTheory.exists_nonzero_and_zero_mean_angularMode`.

## References

* Luca Guido Molinari, *Some Neumann-Bessel series and the Laplacian on polygons*,
  arXiv:2012.08944 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal InnerProductSpace FourierTransform

/-! ### Section 1: Angular Bessel integrals -/

namespace Complex

private lemma periodic_exp_int_mul_sub_sin (n : ℤ) (z : ℂ) :
    Function.Periodic (fun θ : ℝ ↦ exp (I * (n * θ - z * Real.sin θ))) (2 * π) := by
  intro θ; dsimp only
  rw [Real.sin_add_two_pi, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

private lemma periodic_exp_int_mul_sub_cos (n : ℤ) (z : ℂ) (φ : ℝ) :
    Function.Periodic (fun θ : ℝ ↦ exp (I * (n * θ - z * Real.cos (θ - φ)))) (2 * π) := by
  intro θ; dsimp only
  rw [show θ + 2 * π - φ = (θ - φ) + 2 * π by ring, Real.cos_add_two_pi,
    Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

private lemma intervalIntegral_shift_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f (2 * π)) (c : ℝ) :
    (∫ θ in (-π)..π, f θ) = ∫ ψ in (-π)..π, f (ψ + c) := by
  have hcomp := intervalIntegral.integral_comp_add_right (a := -π) (b := π) f c
  have hper := hf.intervalIntegral_add_eq (-π) (-π + c)
  rw [show -π + 2 * π = π by ring, show -π + c + 2 * π = π + c by ring] at hper
  exact hper.trans hcomp.symm

private lemma intervalIntegral_zero_two_pi_eq_neg_pi_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Function.Periodic f (2 * π)) :
    (∫ θ in (0 : ℝ)..(2 * π), f θ) = ∫ θ in (-π)..π, f θ := by
  have hper := hf.intervalIntegral_add_eq 0 (-π)
  rwa [zero_add, show -π + 2 * π = π by ring] at hper

private lemma neg_I_zpow_mul_I_zpow (n : ℤ) : (-I : ℂ) ^ n * I ^ n = 1 := by
  rw [← mul_zpow, show (-I : ℂ) * I = 1 by simp [neg_mul, I_mul_I], one_zpow]

private lemma exp_I_mul_int_mul_pi_div_two (n : ℤ) :
    exp (I * (n : ℂ) * ((π / 2 : ℝ) : ℂ)) = I ^ n := by
  rw [show I * (n : ℂ) * ((π / 2 : ℝ) : ℂ) = (n : ℂ) * (((π / 2 : ℝ) : ℂ) * I) by ring,
    exp_intCast_mul, Complex.exp_mul_I]; simp

/-- Angular Bessel integral on `[-π, π]`:
`∫ ψ in (-π)..π, exp (i (n ψ - z cos ψ)) = 2π (-i)^n J_n(z)`. -/
theorem integral_exp_angular_besselJ (n : ℤ) (z : ℂ) :
    ∫ ψ in (-π)..π, exp (I * (n * ψ - z * Real.cos ψ)) =
      2 * (π : ℂ) * (-I) ^ n * besselJ n z := by
  have hpi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hJ : 2 * (π : ℂ) * besselJ n z = ∫ θ in (-π)..π, exp (I * (z * Real.sin θ - n * θ)) := by
    rw [besselJ_int_eq_integral, mul_inv_cancel_left₀ hpi]
  have hneg : (∫ θ in (-π)..π, exp (I * (z * Real.sin θ - n * θ))) =
      ∫ θ in (-π)..π, exp (I * (n * θ - z * Real.sin θ)) := by
    have h := (intervalIntegral.integral_comp_neg (a := -π) (b := π)
      (fun θ : ℝ ↦ exp (I * (z * Real.sin θ - n * θ)))).symm
    rw [neg_neg] at h; rw [h]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.sin_neg]; congr 1; push_cast; ring
  have hshift := intervalIntegral_shift_pi (periodic_exp_int_mul_sub_sin n z) (π / 2)
  have hfactor : (∫ ψ in (-π)..π,
        exp (I * (n * ((ψ + π / 2 : ℝ) : ℂ) - z * Real.sin (ψ + π / 2)))) =
      I ^ n * ∫ ψ in (-π)..π, exp (I * (n * ψ - z * Real.cos ψ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    rw [Real.sin_add_pi_div_two, ← exp_I_mul_int_mul_pi_div_two n, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcomb : 2 * (π : ℂ) * besselJ n z =
      I ^ n * ∫ ψ in (-π)..π, exp (I * (n * ψ - z * Real.cos ψ)) :=
    hJ.trans (hneg.trans (hshift.trans hfactor))
  have hmul : (-I : ℂ) ^ n * (2 * (π : ℂ) * besselJ n z) =
      ∫ ψ in (-π)..π, exp (I * (n * ψ - z * Real.cos ψ)) := by
    rw [hcomb, ← mul_assoc, neg_I_zpow_mul_I_zpow, one_mul]
  rw [← hmul]; ring

/-- Angular Bessel integral on `[0, 2π]`. -/
theorem integral_exp_angular_besselJ_zero_two_pi (n : ℤ) (z : ℂ) :
    ∫ ψ in (0 : ℝ)..(2 * π), exp (I * (n * ψ - z * Real.cos ψ)) =
      2 * (π : ℂ) * (-I) ^ n * besselJ n z := by
  have hper := intervalIntegral_zero_two_pi_eq_neg_pi_pi (periodic_exp_int_mul_sub_cos n z 0)
  simp only [sub_zero] at hper; exact hper.trans (integral_exp_angular_besselJ n z)

/-- Phase-shifted angular Bessel integral on `[-π, π]`. -/
theorem integral_exp_angular_sub_besselJ (n : ℤ) (φ : ℝ) (z : ℂ) :
    ∫ θ in (-π)..π, exp (I * (n * θ - z * Real.cos (θ - φ))) =
      2 * (π : ℂ) * (-I) ^ n * exp (I * n * φ) * besselJ n z := by
  rw [intervalIntegral_shift_pi (periodic_exp_int_mul_sub_cos n z φ) φ]
  have hfactor : (∫ ψ in (-π)..π,
        exp (I * (n * ((ψ + φ : ℝ) : ℂ) - z * Real.cos (ψ + φ - φ)))) =
      exp (I * n * φ) * ∫ ψ in (-π)..π, exp (I * (n * ψ - z * Real.cos ψ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ψ _ ↦ by
      rw [add_sub_cancel_right, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hfactor, integral_exp_angular_besselJ]; ring

/-- Phase-shifted angular Bessel integral on `[0, 2π]`. -/
theorem integral_exp_angular_sub_besselJ_zero_two_pi (n : ℤ) (φ : ℝ) (z : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * π), exp (I * (n * θ - z * Real.cos (θ - φ))) =
      2 * (π : ℂ) * (-I) ^ n * exp (I * n * φ) * besselJ n z :=
  (intervalIntegral_zero_two_pi_eq_neg_pi_pi (periodic_exp_int_mul_sub_cos n z φ)).trans
    (integral_exp_angular_sub_besselJ n φ z)

/-- Positive-sign phase-shifted angular Bessel integral on `[-π, π]`. -/
theorem integral_exp_angular_add_besselJ (n : ℤ) (φ : ℝ) (z : ℂ) :
    ∫ θ in (-π)..π, exp (I * (n * θ + z * Real.cos (θ - φ))) =
      2 * (π : ℂ) * I ^ n * exp (I * n * φ) * besselJ n z := by
  have hlhs : (∫ θ in (-π)..π, exp (I * (n * θ + z * Real.cos (θ - φ)))) =
      ∫ θ in (-π)..π, exp (I * (n * θ - (-z) * Real.cos (θ - φ))) :=
    intervalIntegral.integral_congr fun θ _ ↦ by congr 1; ring
  rw [hlhs, integral_exp_angular_sub_besselJ, Complex.besselJ_int_neg n z]
  have hpow : (-I : ℂ) ^ n * (-1 : ℂ) ^ n = I ^ n := by rw [← mul_zpow]; simp
  rw [show 2 * (π : ℂ) * (-I) ^ n * exp (I * n * φ) * ((-1 : ℂ) ^ n * besselJ n z) =
      2 * (π : ℂ) * ((-I) ^ n * (-1 : ℂ) ^ n) * exp (I * n * φ) * besselJ n z by ring, hpow]

/-- Positive-sign phase-shifted angular Bessel integral on `[0, 2π]`. -/
theorem integral_exp_angular_add_besselJ_zero_two_pi (n : ℤ) (φ : ℝ) (z : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * π), exp (I * (n * θ + z * Real.cos (θ - φ))) =
      2 * (π : ℂ) * I ^ n * exp (I * n * φ) * besselJ n z := by
  have hper : Function.Periodic
      (fun θ : ℝ ↦ exp (I * (n * θ + z * Real.cos (θ - φ)))) (2 * π) := fun θ ↦ by
    dsimp only; simpa only [neg_mul, sub_neg_eq_add] using periodic_exp_int_mul_sub_cos n (-z) φ θ
  exact (intervalIntegral_zero_two_pi_eq_neg_pi_pi hper).trans
    (integral_exp_angular_add_besselJ n φ z)

end Complex

/-! ### Section 2: Polar coordinates on `EuclideanSpace ℝ (Fin 2)` -/

namespace MeasureTheory

private lemma two_pi_ne_zero_real : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero

private lemma two_pi_ne_zero_complex : (2 * (π : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- Polar coordinate vector `(r cos θ, r sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def polarVec2D (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

/-- Unfolding identity for `polarVec2D`. -/
theorem polarVec2D_def (r θ : ℝ) :
    polarVec2D r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by rw [polarVec2D]

@[simp, grind =] theorem polarVec2D_apply_zero (r θ : ℝ) : polarVec2D r θ 0 = r * Real.cos θ := by
  rw [polarVec2D_def]; rfl

@[simp, grind =] theorem polarVec2D_apply_one (r θ : ℝ) : polarVec2D r θ 1 = r * Real.sin θ := by
  rw [polarVec2D_def]; rfl

@[simp] theorem polarVec2D_zero (θ : ℝ) : polarVec2D 0 θ = 0 := by ext i; fin_cases i <;> simp

@[simp] theorem polarVec2D_neg_radius (r θ : ℝ) : polarVec2D (-r) θ = -polarVec2D r θ := by
  ext i; fin_cases i <;> simp

@[simp] theorem polarVec2D_add_two_pi (r θ : ℝ) : polarVec2D r (θ + 2 * π) = polarVec2D r θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For fixed radius `r`, `θ ↦ polarVec2D r θ` is `2π`-periodic. -/
theorem periodic_polarVec2D (r : ℝ) : Function.Periodic (polarVec2D r) (2 * π) :=
  fun θ ↦ polarVec2D_add_two_pi r θ

/-- Real scalar multiplication scales the radius of `polarVec2D`. -/
theorem smul_polarVec2D (c r θ : ℝ) : c • polarVec2D r θ = polarVec2D (c * r) θ := by
  ext i; fin_cases i <;> simp [mul_assoc]

/-- The Euclidean norm of `polarVec2D r θ` is `|r|`. -/
@[simp] theorem norm_polarVec2D (r θ : ℝ) : ‖polarVec2D r θ‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, polarVec2D_apply_zero, polarVec2D_apply_one]
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
      r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one,
    Real.sqrt_sq_eq_abs]

/-- For nonnegative radius `0 ≤ r`, `‖polarVec2D r θ‖ = r`. -/
theorem norm_polarVec2D_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarVec2D r θ‖ = r := by
  rw [norm_polarVec2D, abs_of_nonneg hr]

/-- The Euclidean inner product of two polar vectors is `r * ρ * cos (θ - φ)`. -/
theorem inner_polarVec2D (r θ ρ φ : ℝ) :
    ⟪polarVec2D r θ, polarVec2D ρ φ⟫_ℝ = r * ρ * Real.cos (θ - φ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, polarVec2D_apply_zero, polarVec2D_apply_one]
  rw [Real.cos_sub]; ring

/-- `polarVec2D` is jointly continuous in `(r, θ)`. -/
@[fun_prop] theorem continuous_polarVec2D : Continuous (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) := by
  have hpi : Continuous (fun q : ℝ × ℝ ↦ ![q.1 * Real.cos q.2, q.1 * Real.sin q.2]) :=
    continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  rw [show (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) =
      WithLp.toLp 2 ∘ fun q : ℝ × ℝ ↦ ![q.1 * Real.cos q.2, q.1 * Real.sin q.2] from
    funext fun p ↦ polarVec2D_def p.1 p.2]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi

/-- For fixed radius `r`, `θ ↦ polarVec2D r θ` is continuous. -/
@[fun_prop] theorem continuous_polarVec2D_right (r : ℝ) : Continuous (polarVec2D r) :=
  continuous_polarVec2D.comp (continuous_const.prodMk continuous_id)

/-- `polarVec2D` is jointly measurable in `(r, θ)`. -/
@[fun_prop] theorem measurable_polarVec2D : Measurable (fun p : ℝ × ℝ ↦ polarVec2D p.1 p.2) :=
  continuous_polarVec2D.measurable

private def equivProd2D : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem volume_preserving_equivProd2D : MeasurePreserving equivProd2D volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private theorem equivProd2D_symm_polarCoord_symm (p : ℝ × ℝ) :
    equivProd2D.symm (polarCoord.symm p) = polarVec2D p.1 p.2 := by
  ext i; fin_cases i <;> simp [equivProd2D, polarVec2D_def]

/-- Exact polar-coordinate integrability criterion on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_polar_euclideanFinTwo_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} :
    Integrable f volume ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (polarVec2D p.1 p.2))
        (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
  have h1 : Integrable f volume ↔ Integrable (f ∘ equivProd2D.symm) volume :=
    (volume_preserving_equivProd2D.symm.integrable_comp_emb
      equivProd2D.symm.measurableEmbedding).symm
  have h2 : Integrable (f ∘ equivProd2D.symm) volume ↔
      IntegrableOn (f ∘ equivProd2D.symm) polarCoord.source volume := by
    rw [← integrableOn_univ]
    exact integrableOn_congr_set_ae polarCoord_source_ae_eq_univ.symm
  have h3 : IntegrableOn (f ∘ equivProd2D.symm) polarCoord.source volume ↔
      IntegrableOn (fun p : ℝ × ℝ ↦
        |(fderivPolarCoordSymm p).det| • (f ∘ equivProd2D.symm) (polarCoord.symm p))
        polarCoord.target volume := by
    rw [← polarCoord.symm_image_target_eq_source]
    exact integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (μ := (volume : Measure (ℝ × ℝ))) polarCoord.open_target.measurableSet
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn (f ∘ equivProd2D.symm)
  rw [h1, h2, h3, polarCoord_target]
  refine integrableOn_congr_fun_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  simp only [Function.comp_apply, det_fderivPolarCoordSymm, abs_of_pos hp.1,
    equivProd2D_symm_polarCoord_symm]

/-- Polar disintegration on `EuclideanSpace ℝ (Fin 2)` over `[-π, π]`. -/
theorem integral_eq_polar_euclideanFinTwo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Integrable f volume) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f x =
      ∫ r in Ioi (0 : ℝ), r • ∫ θ in (-π)..π, f (polarVec2D r θ) := by
  have hprod := integrable_polar_euclideanFinTwo_iff.mp hf
  have hchange : (∫ x : EuclideanSpace ℝ (Fin 2), f x) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 • f (polarVec2D p.1 p.2) := by
    rw [← volume_preserving_equivProd2D.symm.integral_comp equivProd2D.symm.measurableEmbedding,
      ← integral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ f (equivProd2D.symm p)), polarCoord_target]
    simp_rw [equivProd2D_symm_polarCoord_symm]
  rw [hchange, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hprod
  rw [setIntegral_prod _ hprod]
  simp only [integral_smul, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]

/-- Polar disintegration on `EuclideanSpace ℝ (Fin 2)` over `[0, 2π]`. -/
theorem integral_eq_polar_euclideanFinTwo_zero_two_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Integrable f volume) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f x =
      ∫ r in Ioi (0 : ℝ), r • ∫ θ in (0 : ℝ)..(2 * π), f (polarVec2D r θ) := by
  rw [integral_eq_polar_euclideanFinTwo hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  congr 1
  have h := ((periodic_polarVec2D r).comp f).intervalIntegral_add_eq (-π) 0
  rwa [show -π + 2 * π = π by ring, zero_add] at h

/-- Polar Tonelli disintegration (`lintegral`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lintegral_eq_polar_euclideanFinTwo {f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), f x =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (polarVec2D r θ) := by
  have hchange : (∫⁻ x : EuclideanSpace ℝ (Fin 2), f x) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * f (polarVec2D p.1 p.2) := by
    rw [← volume_preserving_equivProd2D.symm.lintegral_comp_emb
        equivProd2D.symm.measurableEmbedding,
      ← lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ f (equivProd2D.symm p)), polarCoord_target]
    simp_rw [smul_eq_mul, equivProd2D_symm_polarCoord_symm]
  rw [hchange, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp only
    exact lintegral_const_mul _ (hf.comp (continuous_polarVec2D_right r).measurable)
  · exact (ENNReal.measurable_ofReal.comp measurable_fst |>.mul
      (hf.comp measurable_polarVec2D)).aemeasurable

/-! ### Section 3: The order-`n` Hankel transform -/

/-- The order-`n` Hankel transform `hankelTransform n g ρ = ∫ r in Ioi 0, g r * J_n(r * ρ) * r`. -/
def hankelTransform (n : ℤ) (g : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), g r * (Real.besselJ n (r * ρ) : ℂ) * (r : ℂ)

/-- Unfolding identity for `hankelTransform`. -/
theorem hankelTransform_def (n : ℤ) (g : ℝ → ℂ) (ρ : ℝ) :
    hankelTransform n g ρ =
      ∫ r in Ioi (0 : ℝ), g r * (Real.besselJ n (r * ρ) : ℂ) * (r : ℂ) := by rw [hankelTransform]

/-- Complex-Bessel formulation of `hankelTransform`. -/
theorem hankelTransform_eq_complex (n : ℤ) (g : ℝ → ℂ) (ρ : ℝ) :
    hankelTransform n g ρ =
      ∫ r in Ioi (0 : ℝ), g r * Complex.besselJ n ((r * ρ : ℝ) : ℂ) * (r : ℂ) := by
  rw [hankelTransform_def]; simp_rw [Real.ofReal_besselJ_intCast]

@[simp]
theorem hankelTransform_zero (n : ℤ) (ρ : ℝ) : hankelTransform n 0 ρ = 0 := by
  simp [hankelTransform_def]

/-- Congruence of `hankelTransform` for radial profiles agreeing a.e. on `(0, ∞)`. -/
theorem hankelTransform_congr_ae {n : ℤ} {g₁ g₂ : ℝ → ℂ}
    (hg : g₁ =ᵐ[volume.restrict (Ioi (0 : ℝ))] g₂) (ρ : ℝ) :
    hankelTransform n g₁ ρ = hankelTransform n g₂ ρ := by
  rw [hankelTransform_def, hankelTransform_def]
  exact integral_congr_ae (by filter_upwards [hg] with r hr; rw [hr])

/-- Complex scalar homogeneity of `hankelTransform`. -/
theorem hankelTransform_smul (n : ℤ) (c : ℂ) (g : ℝ → ℂ) (ρ : ℝ) :
    hankelTransform n (c • g) ρ = c * hankelTransform n g ρ := by
  rw [hankelTransform_def, hankelTransform_def, ← integral_const_mul]
  congr 1 with r; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Negation commutes with `hankelTransform`. -/
theorem hankelTransform_neg (n : ℤ) (g : ℝ → ℂ) (ρ : ℝ) :
    hankelTransform n (-g) ρ = -hankelTransform n g ρ := by
  rw [show -g = (-1 : ℂ) • g by ext r; simp, hankelTransform_smul]; ring

private lemma norm_hankelIntegrand_le (n : ℤ) (g : ℝ → ℂ) (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖g r * (Real.besselJ n (r * ρ) : ℂ) * (r : ℂ)‖ ≤ ‖g r‖ * r := by
  rw [show ‖g r * (Real.besselJ n (r * ρ) : ℂ) * (r : ℂ)‖ =
      (‖g r‖ * r) * |Real.besselJ n (r * ρ)| by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; ring]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hr.le)
    (Real.abs_besselJ_int_le_one n (r * ρ))

/-- Characterization of radial weighted integrability `r ↦ g r * r` on `(0, ∞)`. -/
theorem integrableOn_mul_ofReal_iff {g : ℝ → ℂ} :
    IntegrableOn (fun r : ℝ ↦ g r * (r : ℂ)) (Ioi (0 : ℝ)) volume ↔
      AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) ∧
        IntegrableOn (fun r : ℝ ↦ ‖g r‖ * r) (Ioi (0 : ℝ)) volume := by
  constructor
  · intro hg
    refine ⟨?_, IntegrableOn.congr_fun hg.norm (fun r hr ↦ ?_) measurableSet_Ioi⟩
    · refine (hg.aestronglyMeasurable.mul
        Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr hr.ne') _
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  · rintro ⟨hmeas, hnorm⟩
    refine Integrable.mono' hnorm (hmeas.mul Complex.continuous_ofReal.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, le_rfl]

/-- Integrability of the Hankel integrand whenever `r ↦ g r * r` is integrable on `(0, ∞)`. -/
theorem integrableOn_hankelIntegrand {n : ℤ} {g : ℝ → ℂ}
    (hg : IntegrableOn (fun r : ℝ ↦ g r * (r : ℂ)) (Ioi (0 : ℝ)) volume) (ρ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ g r * (Real.besselJ n (r * ρ) : ℂ) * (r : ℂ))
      (Ioi (0 : ℝ)) volume := by
  have hJ : Continuous fun r : ℝ ↦ (Real.besselJ n (r * ρ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_besselJ_int n).comp (continuous_id.mul continuous_const))
  have hm : AEStronglyMeasurable
      (fun r : ℝ ↦ g r * (Real.besselJ n (r * ρ) : ℂ) * (r : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (hg.aestronglyMeasurable.mul hJ.aestronglyMeasurable).congr
      (ae_of_all _ fun r ↦ mul_right_comm (g r) (r : ℂ) _)
  refine Integrable.mono' (integrableOn_mul_ofReal_iff.mp hg).2 hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact norm_hankelIntegrand_le n g ρ hr

/-- Additivity of `hankelTransform` for radially weighted integrable profiles. -/
theorem hankelTransform_add {n : ℤ} {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IntegrableOn (fun r : ℝ ↦ g₁ r * (r : ℂ)) (Ioi (0 : ℝ)) volume)
    (hg₂ : IntegrableOn (fun r : ℝ ↦ g₂ r * (r : ℂ)) (Ioi (0 : ℝ)) volume) (ρ : ℝ) :
    hankelTransform n (g₁ + g₂) ρ = hankelTransform n g₁ ρ + hankelTransform n g₂ ρ := by
  rw [hankelTransform_def, hankelTransform_def, hankelTransform_def,
    ← integral_add (integrableOn_hankelIntegrand hg₁ ρ) (integrableOn_hankelIntegrand hg₂ ρ)]
  congr 1 with r; simp only [Pi.add_apply]; ring

/-- Order reflection symmetry `hankelTransform (-n) g ρ = (-1)^n * hankelTransform n g ρ`. -/
theorem hankelTransform_neg_order (n : ℤ) (g : ℝ → ℂ) (ρ : ℝ) :
    hankelTransform (-n) g ρ = (-1 : ℂ) ^ n * hankelTransform n g ρ := by
  rw [hankelTransform_def, hankelTransform_def, ← integral_const_mul]
  congr 1 with r; rw [Real.besselJ_neg_int n (r * ρ)]; push_cast; ring

/-- Radial parity `hankelTransform n g (-ρ) = (-1)^n * hankelTransform n g ρ`. -/
theorem hankelTransform_neg_arg (n : ℤ) (g : ℝ → ℂ) (ρ : ℝ) :
    hankelTransform n g (-ρ) = (-1 : ℂ) ^ n * hankelTransform n g ρ := by
  rw [hankelTransform_def, hankelTransform_def, ← integral_const_mul]
  congr 1 with r; rw [mul_neg, Real.besselJ_int_neg n (r * ρ)]; push_cast; ring

/-- At `ρ = 0`, `hankelTransform n g 0` vanishes whenever `n ≠ 0`. -/
theorem hankelTransform_zero_arg_of_ne_zero {n : ℤ} (hn : n ≠ 0) (g : ℝ → ℂ) :
    hankelTransform n g 0 = 0 := by
  rw [hankelTransform_def]; simp [Real.besselJ_zero, Int.cast_ne_zero.mpr hn]

/-- At `n = 0` and `ρ = 0`, `hankelTransform 0 g 0 = ∫ r in Ioi 0, g r * r`. -/
theorem hankelTransform_zero_zero (g : ℝ → ℂ) :
    hankelTransform 0 g 0 = ∫ r in Ioi (0 : ℝ), g r * (r : ℂ) := by
  rw [hankelTransform_def]; simp [Real.besselJ_zero]

/-- Uniform bound `‖hankelTransform n g ρ‖ ≤ ∫ r in Ioi 0, ‖g r‖ * r`. -/
theorem norm_hankelTransform_le {n : ℤ} {g : ℝ → ℂ}
    (hg : IntegrableOn (fun r : ℝ ↦ ‖g r‖ * r) (Ioi (0 : ℝ)) volume) (ρ : ℝ) :
    ‖hankelTransform n g ρ‖ ≤ ∫ r in Ioi (0 : ℝ), ‖g r‖ * r := by
  rw [hankelTransform_def]
  by_cases hint : IntegrableOn
      (fun r : ℝ ↦ g r * (Real.besselJ n (r * ρ) : ℂ) * (r : ℂ)) (Ioi (0 : ℝ)) volume
  · refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm hg ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact norm_hankelIntegrand_le n g ρ hr
  · rw [integral_undef hint, norm_zero]
    exact setIntegral_nonneg measurableSet_Ioi fun r hr ↦ mul_nonneg (norm_nonneg _) hr.le

/-- Global continuity of `ρ ↦ hankelTransform n g ρ` via dominated convergence. -/
theorem continuous_hankelTransform {n : ℤ} {g : ℝ → ℂ}
    (hg : IntegrableOn (fun r : ℝ ↦ g r * (r : ℂ)) (Ioi (0 : ℝ)) volume) :
    Continuous (hankelTransform n g) := by
  refine continuous_of_dominated (bound := fun r : ℝ ↦ ‖g r‖ * r)
    (fun ρ ↦ (integrableOn_hankelIntegrand hg ρ).aestronglyMeasurable) (fun ρ ↦ ?_)
    (integrableOn_mul_ofReal_iff.mp hg).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact norm_hankelIntegrand_le n g ρ hr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_besselJ_int n).comp (continuous_const.mul continuous_id)))).mul
      continuous_const

/-! ### Section 4: 2D Fourier transforms and angular modes -/

section FourierPhys2D

variable (f : EuclideanSpace ℝ (Fin 2) → ℂ) (ξ x : EuclideanSpace ℝ (Fin 2))

/-- Physics-normalized 2D Fourier transform `∫ x, exp (-i ⟪x, ξ⟫_ℝ) * f x`. -/
def fourierPhys2D : ℂ :=
  fourierPhys f ξ

/-- Unfolding identity for `fourierPhys2D`. -/
theorem fourierPhys2D_def :
    fourierPhys2D f ξ =
      ∫ y : EuclideanSpace ℝ (Fin 2), Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) * f y := by
  rw [fourierPhys2D, fourierPhys_def]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul]

/-- Physics-normalized 2D inverse Fourier transform `(2π)⁻¹ ^ 2 * ∫ ξ, exp (i ⟪x, ξ⟫_ℝ) * f ξ`. -/
def fourierPhysInv2D : ℂ :=
  (2 * (π : ℂ))⁻¹ ^ 2 * fourierPhys f (-x)

/-- Unfolding identity for `fourierPhysInv2D`. -/
theorem fourierPhysInv2D_def :
    fourierPhysInv2D f x = (2 * (π : ℂ))⁻¹ ^ 2 *
      ∫ η : EuclideanSpace ℝ (Fin 2), Complex.exp (Complex.I * (⟪x, η⟫_ℝ : ℂ)) * f η := by
  rw [fourierPhysInv2D, fourierPhys_def]
  congr 1
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  rw [inner_neg_right, real_inner_comm]
  push_cast
  ring

@[simp] theorem fourierPhys2D_zero : fourierPhys2D 0 ξ = 0 := fourierPhys_zero ξ

@[simp] theorem fourierPhysInv2D_zero : fourierPhysInv2D 0 x = 0 := by simp [fourierPhysInv2D]

/-- Scalar homogeneity of `fourierPhys2D`. -/
theorem fourierPhys2D_smul (c : ℂ) : fourierPhys2D (c • f) ξ = c * fourierPhys2D f ξ := by
  change fourierPhys (fun y ↦ c * f y) ξ = c * fourierPhys f ξ
  exact fourierPhys_const_mul c f ξ

/-- Bridge from physics-normalized `fourierPhys2D` to Mathlib's `𝓕`. -/
theorem fourierPhys2D_eq_fourier : fourierPhys2D f ξ = 𝓕 f ((2 * π)⁻¹ • ξ) :=
  fourierPhys_eq_fourier f ξ

/-- Bridge from Mathlib's `𝓕` to physics-normalized `fourierPhys2D`. -/
theorem fourier_eq_fourierPhys2D : 𝓕 f ξ = fourierPhys2D f ((2 * π) • ξ) :=
  fourier_eq_fourierPhys f ξ

/-- Relation between `fourierPhysInv2D` and `fourierPhys2D` at the negated argument. -/
theorem fourierPhysInv2D_eq_fourierPhys2D_neg :
    fourierPhysInv2D f x = (2 * (π : ℂ))⁻¹ ^ 2 * fourierPhys2D f (-x) := by
  rw [fourierPhysInv2D, fourierPhys2D]

/-- Bridge from physics-normalized `fourierPhysInv2D` to Mathlib's `𝓕⁻`. -/
theorem fourierPhysInv2D_eq_fourierInv :
    fourierPhysInv2D f x = (2 * (π : ℂ))⁻¹ ^ 2 * 𝓕⁻ f ((2 * π)⁻¹ • x) := by
  rw [fourierPhysInv2D_eq_fourierPhys2D_neg, fourierPhys2D_eq_fourier, smul_neg,
    Real.fourierInv_eq_fourier_neg]

/-- Bridge from Mathlib's `𝓕⁻` to physics-normalized `fourierPhysInv2D`. -/
theorem fourierInv_eq_fourierPhysInv2D :
    𝓕⁻ f x = (2 * (π : ℂ)) ^ 2 * fourierPhysInv2D f ((2 * π) • x) := by
  rw [fourierPhysInv2D_eq_fourierInv, inv_smul_smul₀ two_pi_ne_zero_real]
  field_simp [two_pi_ne_zero_complex]

/-- Scalar homogeneity of `fourierPhysInv2D`. -/
theorem fourierPhysInv2D_smul (c : ℂ) :
    fourierPhysInv2D (c • f) x = c * fourierPhysInv2D f x := by
  rw [fourierPhysInv2D_eq_fourierPhys2D_neg, fourierPhysInv2D_eq_fourierPhys2D_neg,
    fourierPhys2D_smul]; ring

/-- Uniform `L∞` bound `‖fourierPhys2D f ξ‖ ≤ ∫ x, ‖f x‖`. -/
theorem norm_fourierPhys2D_le :
    ‖fourierPhys2D f ξ‖ ≤ ∫ y : EuclideanSpace ℝ (Fin 2), ‖f y‖ :=
  norm_fourierPhys_le f ξ

end FourierPhys2D

/-- Exact `L¹` integrability criterion for an `n`-th angular mode on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_angularMode_iff {n : ℤ} {g : ℝ → ℂ} {W : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hW : ∀ r > 0, ∀ θ, W (polarVec2D r θ) = g r * Complex.exp (Complex.I * n * θ)) :
    Integrable W volume ↔ IntegrableOn (fun r : ℝ ↦ g r * (r : ℂ)) (Ioi (0 : ℝ)) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  have hcongr : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • W (polarVec2D p.1 p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ (g p.1 * (p.1 : ℂ)) * Complex.exp (Complex.I * n * p.2))
        (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume :=
    integrableOn_congr_fun_ae (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
      rw [hW p.1 hp.1 p.2, Complex.real_smul]; ring)
  rw [hcongr]
  change Integrable (fun p : ℝ × ℝ ↦ (g p.1 * (p.1 : ℂ)) * Complex.exp (Complex.I * n * p.2)) _ ↔ _
  rw [show (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π)) by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]]
  constructor
  · intro h
    have hcont : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * n * p.2) := by fun_prop
    have hmul : Integrable (fun p : ℝ × ℝ ↦ g p.1 * (p.1 : ℂ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))) := by
      refine (Integrable.bdd_mul (c := 1) h hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ by
        rw [show -Complex.I * (n : ℂ) * (p.2 : ℂ) = (((-(n : ℝ) * p.2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])).congr (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [mul_left_comm, mul_comm (Complex.exp _), ← Complex.exp_add,
        show Complex.I * (n : ℂ) * (p.2 : ℂ) + -Complex.I * (n : ℂ) * (p.2 : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one]
    have hint := hmul.integral_prod_left
    have heval : (fun r : ℝ ↦ ∫ _ in Ioo (-π) π, g r * (r : ℂ)) =
        fun r : ℝ ↦ (2 * (π : ℂ)) * (g r * (r : ℂ)) := funext fun r ↦ by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, show π - -π = 2 * π by ring,
        ENNReal.toReal_ofReal (by positivity), Complex.real_smul]; push_cast; rfl
    rw [heval] at hint
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr two_pi_ne_zero_complex) _).mp hint
  · intro hg
    have hcont : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * n * θ) := by fun_prop
    exact hg.mul_prod ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)

/-- **2D Fourier transform of an angular mode** (physics normalization). -/
theorem fourierPhys2D_angularMode {n : ℤ} {g : ℝ → ℂ} {W : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hW : ∀ r > 0, ∀ θ, W (polarVec2D r θ) = g r * Complex.exp (Complex.I * n * θ))
    (hint : Integrable W volume) (ρ φ : ℝ) :
    fourierPhys2D W (polarVec2D ρ φ) =
      2 * (π : ℂ) * (-Complex.I) ^ n * hankelTransform n g ρ *
        Complex.exp (Complex.I * n * φ) := by
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (⟪x, polarVec2D ρ φ⟫_ℝ : ℂ)) * W x) volume := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * (⟪x, polarVec2D ρ φ⟫_ℝ : ℂ)) := by fun_prop
    refine Integrable.bdd_mul (c := 1) hint hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [show -Complex.I * (⟪x, polarVec2D ρ φ⟫_ℝ : ℂ) =
        ((-⟪x, polarVec2D ρ φ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [fourierPhys2D_def, integral_eq_polar_euclideanFinTwo hf_int]
  have hradial : (∫ r in Ioi (0 : ℝ), r • ∫ θ in (-π)..π,
        Complex.exp (-Complex.I * (⟪polarVec2D r θ, polarVec2D ρ φ⟫_ℝ : ℂ)) *
          W (polarVec2D r θ)) =
      ∫ r in Ioi (0 : ℝ), (2 * (π : ℂ) * (-Complex.I) ^ n * Complex.exp (Complex.I * n * φ)) *
        (g r * (Real.besselJ n (r * ρ) : ℂ) * (r : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hang : (∫ θ in (-π)..π,
          Complex.exp (-Complex.I * (⟪polarVec2D r θ, polarVec2D ρ φ⟫_ℝ : ℂ)) *
            W (polarVec2D r θ)) =
        g r * ∫ θ in (-π)..π,
          Complex.exp (Complex.I * ((n : ℂ) * θ - ((r * ρ : ℝ) : ℂ) * Real.cos (θ - φ))) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        rw [inner_polarVec2D, hW r hr θ, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hang, Complex.integral_exp_angular_sub_besselJ, ← Real.ofReal_besselJ_intCast,
      Complex.real_smul]; ring
  rw [hradial, integral_const_mul, ← hankelTransform_def]; ring

/-- Radial-integrability variant of `fourierPhys2D_angularMode`. -/
theorem fourierPhys2D_angularMode_of_radial {n : ℤ} {g : ℝ → ℂ}
    {W : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hW : ∀ r > 0, ∀ θ, W (polarVec2D r θ) = g r * Complex.exp (Complex.I * n * θ))
    (hg : IntegrableOn (fun r : ℝ ↦ g r * (r : ℂ)) (Ioi (0 : ℝ)) volume) (ρ φ : ℝ) :
    fourierPhys2D W (polarVec2D ρ φ) =
      2 * (π : ℂ) * (-Complex.I) ^ n * hankelTransform n g ρ *
        Complex.exp (Complex.I * n * φ) :=
  fourierPhys2D_angularMode hW ((integrable_angularMode_iff hW).mpr hg) ρ φ

/-- **Inverse 2D Fourier transform of an angular mode** (unscaled profile). -/
theorem fourierPhysInv2D_angularMode_raw {n : ℤ} {h : ℝ → ℂ} {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hH : ∀ ρ > 0, ∀ φ, H (polarVec2D ρ φ) = h ρ * Complex.exp (Complex.I * n * φ))
    (hint : Integrable H volume) (r θ : ℝ) :
    fourierPhysInv2D H (polarVec2D r θ) =
      (2 * (π : ℂ))⁻¹ * Complex.I ^ n * hankelTransform n h r *
        Complex.exp (Complex.I * n * θ) := by
  rw [fourierPhysInv2D_eq_fourierPhys2D_neg, ← polarVec2D_neg_radius,
    fourierPhys2D_angularMode hH hint, hankelTransform_neg_arg]
  have hpow : (-Complex.I : ℂ) ^ n * (-1 : ℂ) ^ n = Complex.I ^ n := by rw [← mul_zpow]; simp
  rw [show (2 * (π : ℂ))⁻¹ ^ 2 * (2 * (π : ℂ) * (-Complex.I) ^ n *
        ((-1 : ℂ) ^ n * hankelTransform n h r) * Complex.exp (Complex.I * n * θ)) =
      ((2 * (π : ℂ))⁻¹ ^ 2 * (2 * (π : ℂ))) * ((-Complex.I) ^ n * (-1 : ℂ) ^ n) *
        hankelTransform n h r * Complex.exp (Complex.I * n * θ) by ring, hpow]
  field_simp [two_pi_ne_zero_complex]

/-- **Inverse 2D Fourier transform of a scaled angular mode**. -/
theorem fourierPhysInv2D_angularMode {n : ℤ} {h : ℝ → ℂ} {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hH : ∀ ρ > 0, ∀ φ, H (polarVec2D ρ φ) =
      (2 * (π : ℂ) * (-Complex.I) ^ n * h ρ) * Complex.exp (Complex.I * n * φ))
    (hint : Integrable H volume) (r θ : ℝ) :
    fourierPhysInv2D H (polarVec2D r θ) =
      hankelTransform n h r * Complex.exp (Complex.I * n * θ) := by
  have hraw := fourierPhysInv2D_angularMode_raw (h := (2 * (π : ℂ) * (-Complex.I) ^ n) • h)
    (fun ρ hρ φ ↦ by simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using hH ρ hρ φ) hint r θ
  have hI : Complex.I ^ n * (-Complex.I) ^ n = 1 := by
    rw [mul_comm, ← mul_zpow, show (-Complex.I) * Complex.I = 1 by simp [neg_mul, Complex.I_mul_I],
      one_zpow]
  rw [hraw, hankelTransform_smul, show (2 * (π : ℂ))⁻¹ * Complex.I ^ n *
      (2 * (π : ℂ) * (-Complex.I) ^ n * hankelTransform n h r) * Complex.exp (Complex.I * n * θ) =
      ((2 * (π : ℂ))⁻¹ * (2 * (π : ℂ))) * (Complex.I ^ n * (-Complex.I) ^ n) *
      hankelTransform n h r * Complex.exp (Complex.I * n * θ) by ring,
    inv_mul_cancel₀ two_pi_ne_zero_complex, hI, one_mul, one_mul]

/-- **Radial multiplier invariance on angular modes**: a radial Fourier multiplier `ξ ↦ m ‖ξ‖`
preserves the `n`-th angular mode eigenspace and conjugates `g` by `hankelTransform n`. -/
theorem radialMultiplier_angularMode {n : ℤ} {g m : ℝ → ℂ} {W : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hW : ∀ r > 0, ∀ θ, W (polarVec2D r θ) = g r * Complex.exp (Complex.I * n * θ))
    (hW_int : Integrable W volume)
    (hm_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ m ‖ξ‖ * fourierPhys2D W ξ) volume)
    (r θ : ℝ) :
    fourierPhysInv2D (fun ξ ↦ m ‖ξ‖ * fourierPhys2D W ξ) (polarVec2D r θ) =
      hankelTransform n (fun ρ ↦ m ρ * hankelTransform n g ρ) r *
        Complex.exp (Complex.I * n * θ) := by
  refine fourierPhysInv2D_angularMode (fun ρ hρ φ ↦ ?_) hm_int r θ
  rw [norm_polarVec2D_of_nonneg hρ.le φ, fourierPhys2D_angularMode hW hW_int ρ φ]; ring

/-- Special case `m = 1`: `fourierPhysInv2D (fourierPhys2D W)` applies `hankelTransform n` twice. -/
theorem fourierPhysInv2D_fourierPhys2D_angularMode {n : ℤ} {g : ℝ → ℂ}
    {W : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hW : ∀ r > 0, ∀ θ, W (polarVec2D r θ) = g r * Complex.exp (Complex.I * n * θ))
    (hW_int : Integrable W volume) (hhat_int : Integrable (fourierPhys2D W) volume) (r θ : ℝ) :
    fourierPhysInv2D (fourierPhys2D W) (polarVec2D r θ) =
      hankelTransform n (hankelTransform n g) r * Complex.exp (Complex.I * n * θ) := by
  simpa only [one_mul] using radialMultiplier_angularMode (m := fun _ ↦ (1 : ℂ)) hW hW_int
    (by simpa only [one_mul] using hhat_int) r θ

/-- **Mathlib-normalized Fourier transform `𝓕` of an angular mode**. -/
theorem fourier_angularMode {n : ℤ} {g : ℝ → ℂ} {W : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hW : ∀ r > 0, ∀ θ, W (polarVec2D r θ) = g r * Complex.exp (Complex.I * n * θ))
    (hint : Integrable W volume) (ρ φ : ℝ) :
    𝓕 W (polarVec2D ρ φ) =
      2 * (π : ℂ) * (-Complex.I) ^ n * hankelTransform n g (2 * π * ρ) *
        Complex.exp (Complex.I * n * φ) := by
  rw [fourier_eq_fourierPhys2D, smul_polarVec2D, fourierPhys2D_angularMode hW hint]

/-- **Mathlib-normalized inverse Fourier transform `𝓕⁻` of an angular mode**. -/
theorem fourierInv_angularMode {n : ℤ} {h : ℝ → ℂ} {H : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hH : ∀ ρ > 0, ∀ φ, H (polarVec2D ρ φ) = h ρ * Complex.exp (Complex.I * n * φ))
    (hint : Integrable H volume) (r θ : ℝ) :
    𝓕⁻ H (polarVec2D r θ) =
      2 * (π : ℂ) * Complex.I ^ n * hankelTransform n h (2 * π * r) *
        Complex.exp (Complex.I * n * θ) := by
  rw [fourierInv_eq_fourierPhysInv2D, smul_polarVec2D, fourierPhysInv2D_angularMode_raw hH hint]
  field_simp [two_pi_ne_zero_complex]

/-! ### Section 5: Positive and negative witnesses -/

/-- Explicit Gaussian `n`-th angular mode on `EuclideanSpace ℝ (Fin 2)`:
`exp (-‖x‖² / 2) * ((x 0 + i x 1) / ‖x‖)^n` for `x ≠ 0`, and `0` at `0`. -/
def gaussianAngularMode (n : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if x = 0 then 0
  else ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) *
    (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)) ^ n

/-- Unfolding identity for `gaussianAngularMode`. -/
theorem gaussianAngularMode_def (n : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianAngularMode n x = if x = 0 then 0 else ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) *
      (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)) ^ n := by rw [gaussianAngularMode]

/-- On positive radii `r > 0`, `gaussianAngularMode n` has radial profile `exp (-r² / 2)`. -/
theorem gaussianAngularMode_polar (n : ℤ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    gaussianAngularMode n (polarVec2D r θ) =
      ((Real.exp (-(r ^ 2) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * n * θ) := by
  have hne : polarVec2D r θ ≠ 0 := fun h0 ↦ by
    have := congrArg norm h0; rw [norm_polarVec2D_of_nonneg hr.le, norm_zero] at this
    exact hr.ne' this
  rw [gaussianAngularMode_def, ite_eq_right hne, norm_polarVec2D_of_nonneg hr.le,
    polarVec2D_apply_zero, polarVec2D_apply_one]
  congr 1
  have hdiv : ((r * Real.cos θ : ℝ) : ℂ) + Complex.I * ((r * Real.sin θ : ℝ) : ℂ) =
      (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]; push_cast; ring
  rw [hdiv, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.exp_intCast_mul]
  congr 1; ring

private lemma tendsto_neg_exp_sq_div_two :
    Tendsto (fun r : ℝ ↦ -Real.exp (-(r ^ 2) / 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  simpa [neg_div, neg_zero] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).neg

private lemma hasDerivAt_neg_exp_sq_div_two (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-(t ^ 2) / 2)) (Real.exp (-(r ^ 2) / 2) * r) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-r) r := by
    convert (hasDerivAt_pow 2 r).neg.div_const (2 : ℝ) using 1; ring
  convert h1.exp.neg using 1; ring

private lemma integrableOn_gaussian_mul_radius :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-(r ^ 2) / 2) * r) (Ioi (0 : ℝ)) volume :=
  integrableOn_Ioi_deriv_of_nonneg (hasDerivAt_neg_exp_sq_div_two 0).continuousAt.continuousWithinAt
    (fun r _ ↦ hasDerivAt_neg_exp_sq_div_two r)
    (fun _ hr ↦ mul_nonneg (Real.exp_pos _).le (le_of_lt hr)) tendsto_neg_exp_sq_div_two

private lemma integral_gaussian_mul_radius :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(r ^ 2) / 2) * r = 1 := by
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto
    (hasDerivAt_neg_exp_sq_div_two 0).continuousAt.continuousWithinAt
    (fun r _ ↦ hasDerivAt_neg_exp_sq_div_two r)
    integrableOn_gaussian_mul_radius tendsto_neg_exp_sq_div_two

/-- Every `gaussianAngularMode n` is integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_gaussianAngularMode (n : ℤ) : Integrable (gaussianAngularMode n) volume := by
  rw [integrable_angularMode_iff (fun r hr θ ↦ gaussianAngularMode_polar n hr θ),
    show (fun r : ℝ ↦ ((Real.exp (-(r ^ 2) / 2) : ℝ) : ℂ) * (r : ℂ)) =
      fun r : ℝ ↦ ((Real.exp (-(r ^ 2) / 2) * r : ℝ) : ℂ) by ext r; push_cast; rfl]
  exact Complex.ofRealCLM.integrable_comp integrableOn_gaussian_mul_radius

/-- Positive and negative witness for `hankelTransform` at zero frequency: `1` at `n = 0`, `0`
otherwise. -/
theorem hankelTransform_gaussian_zero (n : ℤ) :
    hankelTransform n (fun r : ℝ ↦ ((Real.exp (-(r ^ 2) / 2) : ℝ) : ℂ)) 0 =
      if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, hankelTransform_zero_zero]
    rw [show (fun r : ℝ ↦ ((Real.exp (-(r ^ 2) / 2) : ℝ) : ℂ) * (r : ℂ)) =
        fun r : ℝ ↦ Complex.ofRealCLM (Real.exp (-(r ^ 2) / 2) * r) by
          ext r; simp [Complex.ofRealCLM_apply],
      ContinuousLinearMap.integral_comp_comm _ integrableOn_gaussian_mul_radius,
      integral_gaussian_mul_radius]; simp
  · simp only [hn, ↓reduceIte]; exact hankelTransform_zero_arg_of_ne_zero hn _

/-- Sharpness witness for `fourierPhys2D`: `2π` at `n = 0`, `0` (zero mean) for every `n ≠ 0`. -/
theorem fourierPhys2D_gaussianAngularMode_zero (n : ℤ) :
    fourierPhys2D (gaussianAngularMode n) 0 = if n = 0 then 2 * (π : ℂ) else 0 := by
  have h := fourierPhys2D_angularMode (fun r hr θ ↦ gaussianAngularMode_polar n hr θ)
    (integrable_gaussianAngularMode n) 0 0
  rw [polarVec2D_zero, hankelTransform_gaussian_zero n] at h
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using h
  · rw [ite_eq_right hn] at h ⊢; simpa only [mul_zero, zero_mul] using h

/-- Angular Bessel witness at `z = 0`: `2π` if `n = 0` and `0` otherwise. -/
theorem integral_exp_angular_besselJ_zero_arg (n : ℤ) :
    ∫ ψ in (-π)..π, Complex.exp (Complex.I * ((n : ℂ) * ψ)) =
      if n = 0 then 2 * (π : ℂ) else 0 := by
  have h := Complex.integral_exp_angular_besselJ n 0
  simp only [zero_mul, sub_zero] at h
  rw [h, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, ← Real.ofReal_besselJ_intCast, Real.besselJ_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, Int.cast_ne_zero.mpr hn]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: exhibits an integrable radial mode with
nonzero mean (`2π`) and a nonzero integrable angular mode with zero mean. -/
theorem exists_nonzero_and_zero_mean_angularMode :
    (∃ f : EuclideanSpace ℝ (Fin 2) → ℂ, Integrable f volume ∧ fourierPhys2D f 0 ≠ 0) ∧
    (∃ f : EuclideanSpace ℝ (Fin 2) → ℂ, Integrable f volume ∧ f ≠ 0 ∧ fourierPhys2D f 0 = 0) := by
  refine ⟨⟨gaussianAngularMode 0, integrable_gaussianAngularMode 0, ?_⟩,
    ⟨gaussianAngularMode 1, integrable_gaussianAngularMode 1, ?_, ?_⟩⟩
  · rw [fourierPhys2D_gaussianAngularMode_zero 0]; simp [Real.pi_ne_zero]
  · intro hzero; have hval := congrFun hzero (polarVec2D 1 0)
    rw [gaussianAngularMode_polar 1 one_pos 0] at hval; simp at hval
  · rw [fourierPhys2D_gaussianAngularMode_zero 1]; simp

end MeasureTheory
