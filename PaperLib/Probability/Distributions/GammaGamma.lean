/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gamma–Gamma Distribution

This module defines the two-parameter Gamma–Gamma probability density function
`ProbabilityTheory.gammaGammaPDF` and Borel probability measure
`ProbabilityTheory.gammaGammaMeasure` on `ℝ` supported on `(0, ∞)` with positive shape parameters
`ρ > 0` and `β > 0`, arising as the product of two independent unit-mean Gamma random variables.

Using the Heine–Basset Mellin transform `Real.integral_rpow_mul_besselK` for Macdonald's modified
Bessel function of the second kind `Real.besselK`, we establish:
* nonnegativity of the density on `(0, ∞)`;
* integrability and closed-form evaluation of all nonnegative real-power moments
  `∫ x in Ioi 0, x ^ p * gammaGammaPDF ρ β x = Γ(β + p) Γ(ρ + p) / ((ρ * β) ^ p Γ(ρ) Γ(β))`;
* total mass normalization (`∫ x in Ioi 0, gammaGammaPDF ρ β x = 1`), unit mean
  (`∫ x in Ioi 0, x * gammaGammaPDF ρ β x = 1`), and second raw moment
  (`∫ x in Ioi 0, x ^ 2 * gammaGammaPDF ρ β x = (1 + 1 / ρ) * (1 + 1 / β)`);
* the probability measure instance `IsProbabilityMeasure (gammaGammaMeasure ρ β)` for `ρ > 0` and
  `β > 0`.

## Main declarations

* `ProbabilityTheory.gammaGammaPDF`, `ProbabilityTheory.gammaGammaPDF_def`,
  `ProbabilityTheory.gammaGammaPDF_nonneg`: Gamma–Gamma probability density function on `(0, ∞)`,
  definitional unfolding formula, and nonnegativity.
* `ProbabilityTheory.integrableOn_rpow_mul_gammaGammaPDF`,
  `ProbabilityTheory.integral_Ioi_rpow_mul_gammaGammaPDF`: fractional and integer raw moment
  integrability and Mellin evaluation for `p ≥ 0`.
* `ProbabilityTheory.integrableOn_gammaGammaPDF`,
  `ProbabilityTheory.integral_Ioi_gammaGammaPDF`: Lebesgue integrability and unit normalization.
* `ProbabilityTheory.integrableOn_id_mul_gammaGammaPDF`,
  `ProbabilityTheory.integral_Ioi_id_mul_gammaGammaPDF`,
  `ProbabilityTheory.integral_Ioi_sq_mul_gammaGammaPDF`: first-moment integrability, unit mean, and
  second raw moment `(1 + 1 / ρ) * (1 + 1 / β)`.
* `ProbabilityTheory.gammaGammaMeasure`, `ProbabilityTheory.gammaGammaMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_gammaGammaMeasure`: Gamma–Gamma Borel measure on `ℝ` and
  probability measure instance.

## References

* Shenjie Huang, Yichen Li, Cheng Chen, Mohammad Dehghani Soltani, Robert Henderson, et al.,
  *Performance Analysis of SPAD-Based Optical Wireless Communication with OFDM*,
  arXiv:2206.02062 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Gamma–Gamma probability density function -/

/-- Gamma–Gamma probability density function on `(0, ∞)` with positive shape parameters `ρ` and
`β`, given by
`2 * (ρ * β) ^ ((ρ + β) / 2) / (Γ(ρ) * Γ(β)) * x ^ ((ρ + β) / 2 - 1) * K_{ρ - β}(2 √(ρ β x))`.
-/
def gammaGammaPDF (ρ β x : ℝ) : ℝ :=
  2 * (ρ * β) ^ ((ρ + β) / 2) / (Real.Gamma ρ * Real.Gamma β) *
    x ^ ((ρ + β) / 2 - 1) * Real.besselK (ρ - β) (2 * Real.sqrt (ρ * β * x))

/-- Definitional formula for `gammaGammaPDF`. -/
theorem gammaGammaPDF_def (ρ β x : ℝ) :
    gammaGammaPDF ρ β x =
      2 * (ρ * β) ^ ((ρ + β) / 2) / (Real.Gamma ρ * Real.Gamma β) *
        x ^ ((ρ + β) / 2 - 1) * Real.besselK (ρ - β) (2 * Real.sqrt (ρ * β * x)) := by rfl

/-- Nonnegativity of `gammaGammaPDF ρ β x` for positive shape parameters `ρ > 0`, `β > 0` and
`x > 0`. -/
theorem gammaGammaPDF_nonneg {ρ β x : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hx : 0 < x) :
    0 ≤ gammaGammaPDF ρ β x := by
  rw [gammaGammaPDF_def]
  have hΓρ := Real.Gamma_pos_of_pos hρ
  have hΓβ := Real.Gamma_pos_of_pos hβ
  have hK := Real.besselK_pos (ρ - β) (show 0 < 2 * Real.sqrt (ρ * β * x) by positivity)
  positivity

/-! ### Change-of-variables reduction and Mellin moments -/

private lemma ggSub_image {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    (fun u : ℝ ↦ u ^ 2 / (4 * ρ * β)) '' Ioi 0 = Ioi 0 := by
  ext x
  simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨_, _, h⟩ ↦ h ▸ by positivity,
    fun hx ↦ ⟨Real.sqrt (4 * ρ * β * x), by positivity, ?_⟩⟩
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hρ.ne', hβ.ne']

private lemma ggSub_injOn {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    InjOn (fun u : ℝ ↦ u ^ 2 / (4 * ρ * β)) (Ioi 0) := fun _ hu₁ _ hu₂ h ↦
  (sq_eq_sq₀ hu₁.le hu₂.le).mp ((div_left_inj₀ (by positivity : (0 : ℝ) < 4 * ρ * β).ne').mp h)

private lemma ggSub_deriv {ρ β : ℝ} (u : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 / (4 * ρ * β)) (2 * u / (4 * ρ * β)) (Ioi 0) u :=
  (((hasDerivAt_pow 2 u).div_const (4 * ρ * β)).congr_deriv (by ring)).hasDerivWithinAt

private lemma ggSub_integrand_eq {ρ β p : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) {u : ℝ} (hu : 0 < u) :
    |2 * u / (4 * ρ * β)| •
        ((u ^ 2 / (4 * ρ * β)) ^ p * gammaGammaPDF ρ β (u ^ 2 / (4 * ρ * β))) =
      ((2 : ℝ) ^ (2 - (ρ + β + 2 * p)) / ((ρ * β) ^ p * Real.Gamma ρ * Real.Gamma β)) *
        (u ^ (ρ + β + 2 * p - 1) * Real.besselK (ρ - β) u) := by
  have hc_pos : 0 < 4 * ρ * β := by positivity
  have hsqrt_u : 2 * Real.sqrt (ρ * β * (u ^ 2 / (4 * ρ * β))) = u := by
    rw [show ρ * β * (u ^ 2 / (4 * ρ * β)) = (u / 2) ^ 2 by field_simp [hρ.ne', hβ.ne']; ring,
      Real.sqrt_sq (by linarith)]
    ring
  rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * u / (4 * ρ * β)), gammaGammaPDF_def, hsqrt_u]
  set a : ℝ := (ρ + β) / 2 + p
  have ha2 : 2 * a = ρ + β + 2 * p := by simp only [a]; ring
  have hxpow : (u ^ 2 / (4 * ρ * β)) ^ p * (u ^ 2 / (4 * ρ * β)) ^ ((ρ + β) / 2 - 1) =
      (u ^ 2 / (4 * ρ * β)) ^ (a - 1) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    simp only [a]
    ring
  have hrhs : (u ^ 2 / (4 * ρ * β)) ^ (a - 1) = u ^ (2 * a - 2) * (4 * ρ * β) ^ (1 - a) := by
    rw [Real.div_rpow (by positivity) hc_pos.le, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le,
      div_eq_mul_inv, ← Real.rpow_neg hc_pos.le]
    congr 1 <;> [congr 1; congr 1] <;> [push_cast; skip] <;> ring
  have hu1 : u * u ^ (2 * a - 2) = u ^ (2 * a - 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have hc1 : (4 * ρ * β)⁻¹ * (4 * ρ * β) ^ (1 - a) = (4 * ρ * β) ^ (-a) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc_pos]
    congr 1
    ring
  have hc_pow : (4 * ρ * β) ^ (-a) = (2 : ℝ) ^ (-(2 * a)) * (ρ * β) ^ (-a) := by
    rw [show 4 * ρ * β = (2 : ℝ) ^ (2 : ℕ) * (ρ * β) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by positivity)]
    congr 2
    push_cast
    ring
  have h2pow : 2 * (2 * (2 : ℝ) ^ (-(2 * a))) = (2 : ℝ) ^ (2 - (ρ + β + 2 * p)) := by
    have h4 : (2 : ℝ) * 2 = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [← mul_assoc, h4, ← Real.rpow_add two_pos, ha2, sub_eq_add_neg]
  have hrb_pow : (ρ * β) ^ ((ρ + β) / 2) * (ρ * β) ^ (-a) = ((ρ * β) ^ p)⁻¹ := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1
    simp only [a]
    ring
  have hpref : 2 * u / (4 * ρ * β) * (u ^ 2 / (4 * ρ * β)) ^ (a - 1) =
      2 * u ^ (2 * a - 1) * (4 * ρ * β) ^ (-a) := by
    rw [hrhs]
    linear_combination
      2 * ((4 * ρ * β)⁻¹ * (4 * ρ * β) ^ (1 - a) * hu1 + u ^ (2 * a - 1) * hc1)
  calc
    2 * u / (4 * ρ * β) * ((u ^ 2 / (4 * ρ * β)) ^ p *
        (2 * (ρ * β) ^ ((ρ + β) / 2) / (Real.Gamma ρ * Real.Gamma β) *
          (u ^ 2 / (4 * ρ * β)) ^ ((ρ + β) / 2 - 1) * Real.besselK (ρ - β) u))
        = (2 * u / (4 * ρ * β) * (u ^ 2 / (4 * ρ * β)) ^ (a - 1)) *
            (2 * (ρ * β) ^ ((ρ + β) / 2) / (Real.Gamma ρ * Real.Gamma β)) *
            Real.besselK (ρ - β) u := by rw [← hxpow]; ring
    _ = ((2 * (2 * (2 : ℝ) ^ (-(2 * a)))) * ((ρ * β) ^ ((ρ + β) / 2) * (ρ * β) ^ (-a)) /
            (Real.Gamma ρ * Real.Gamma β)) * (u ^ (2 * a - 1) * Real.besselK (ρ - β) u) := by
          rw [hpref, hc_pow]; ring
    _ = _ := by rw [h2pow, hrb_pow, ha2]; ring

/-- Integrability of `x ↦ x ^ p * gammaGammaPDF ρ β x` on `(0, ∞)` for `ρ > 0`, `β > 0`, and
`p ≥ 0`. -/
theorem integrableOn_rpow_mul_gammaGammaPDF {ρ β p : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (hp : 0 ≤ p) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * gammaGammaPDF ρ β x) (Ioi 0) := by
  have hs : |ρ - β| < ρ + β + 2 * p := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hbase : IntegrableOn (fun u : ℝ ↦
      ((2 : ℝ) ^ (2 - (ρ + β + 2 * p)) / ((ρ * β) ^ p * Real.Gamma ρ * Real.Gamma β)) *
        (u ^ (ρ + β + 2 * p - 1) * Real.besselK (ρ - β) u)) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_besselK hs).const_mul _
  rw [← ggSub_image hρ hβ, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ggSub_deriv u) (ggSub_injOn hρ hβ)]
  exact hbase.congr_fun (fun u (hu : 0 < u) ↦ (ggSub_integrand_eq hρ hβ hu).symm) measurableSet_Ioi

/-- Mellin transform / raw moment formula for the Gamma–Gamma density: for `ρ > 0`, `β > 0`, and
`p ≥ 0`,
`∫ x in Ioi 0, x ^ p * gammaGammaPDF ρ β x = (Γ(β + p) * Γ(ρ + p)) / ((ρ * β) ^ p * Γ(ρ) * Γ(β))`.
-/
theorem integral_Ioi_rpow_mul_gammaGammaPDF {ρ β p : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (hp : 0 ≤ p) :
    ∫ x in Ioi (0 : ℝ), x ^ p * gammaGammaPDF ρ β x =
      (Real.Gamma (β + p) * Real.Gamma (ρ + p)) /
        ((ρ * β) ^ p * Real.Gamma ρ * Real.Gamma β) := by
  have hs : |ρ - β| < ρ + β + 2 * p := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ggSub_deriv u) (ggSub_injOn hρ hβ)
    (fun x : ℝ ↦ x ^ p * gammaGammaPDF ρ β x)
  rw [ggSub_image hρ hβ] at hsub
  rw [hsub, setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ ggSub_integrand_eq hρ hβ hu),
    integral_const_mul, Real.integral_rpow_mul_besselK hs]
  have hpow2 : (2 : ℝ) ^ (2 - (ρ + β + 2 * p)) * (2 : ℝ) ^ (ρ + β + 2 * p - 2) = 1 := by
    rw [← Real.rpow_add two_pos, show 2 - (ρ + β + 2 * p) + (ρ + β + 2 * p - 2) = 0 by ring,
      Real.rpow_zero]
  rw [show (ρ + β + 2 * p - (ρ - β)) / 2 = β + p by ring,
    show (ρ + β + 2 * p + (ρ - β)) / 2 = ρ + p by ring]
  linear_combination ((Real.Gamma (β + p) * Real.Gamma (ρ + p)) /
    ((ρ * β) ^ p * Real.Gamma ρ * Real.Gamma β)) * hpow2

/-! ### Normalization, moments, and probability measure -/

/-- Integrability of `gammaGammaPDF ρ β` on `(0, ∞)` for positive parameters `ρ > 0` and
`β > 0`. -/
theorem integrableOn_gammaGammaPDF {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    IntegrableOn (gammaGammaPDF ρ β) (Ioi 0) :=
  (integrableOn_rpow_mul_gammaGammaPDF hρ hβ le_rfl).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi

/-- Total mass normalization of the Gamma–Gamma density: for `ρ > 0` and `β > 0`,
`∫ x in Ioi 0, gammaGammaPDF ρ β x = 1`. -/
theorem integral_Ioi_gammaGammaPDF {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), gammaGammaPDF ρ β x = 1 := by
  have h := integral_Ioi_rpow_mul_gammaGammaPDF hρ hβ le_rfl
  rw [setIntegral_congr_fun (g := gammaGammaPDF ρ β) measurableSet_Ioi (fun _ _ ↦ by simp)] at h
  rw [h, add_zero, add_zero, Real.rpow_zero, one_mul]
  field_simp [(Real.Gamma_pos_of_pos hρ).ne', (Real.Gamma_pos_of_pos hβ).ne']

/-- First-moment integrability of `x ↦ x * gammaGammaPDF ρ β x` on `(0, ∞)` for `ρ > 0` and
`β > 0`. -/
theorem integrableOn_id_mul_gammaGammaPDF {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ x * gammaGammaPDF ρ β x) (Ioi 0) :=
  (integrableOn_rpow_mul_gammaGammaPDF hρ hβ zero_le_one).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi

/-- Unit mean of the Gamma–Gamma distribution: for `ρ > 0` and `β > 0`,
`∫ x in Ioi 0, x * gammaGammaPDF ρ β x = 1`. -/
theorem integral_Ioi_id_mul_gammaGammaPDF {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), x * gammaGammaPDF ρ β x = 1 := by
  have h := integral_Ioi_rpow_mul_gammaGammaPDF hρ hβ zero_le_one
  rw [setIntegral_congr_fun (g := fun x : ℝ ↦ x * gammaGammaPDF ρ β x) measurableSet_Ioi
    (fun _ _ ↦ by simp)] at h
  rw [h, Real.rpow_one, Real.Gamma_add_one hβ.ne', Real.Gamma_add_one hρ.ne']
  field_simp [hρ.ne', hβ.ne', (Real.Gamma_pos_of_pos hρ).ne', (Real.Gamma_pos_of_pos hβ).ne']

/-- Second raw moment of the Gamma–Gamma distribution: for `ρ > 0` and `β > 0`,
`∫ x in Ioi 0, x ^ 2 * gammaGammaPDF ρ β x = (1 + 1 / ρ) * (1 + 1 / β)`. -/
theorem integral_Ioi_sq_mul_gammaGammaPDF {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * gammaGammaPDF ρ β x = (1 + 1 / ρ) * (1 + 1 / β) := by
  have h := integral_Ioi_rpow_mul_gammaGammaPDF hρ hβ (by norm_num : (0 : ℝ) ≤ 2)
  rw [setIntegral_congr_fun (g := fun x : ℝ ↦ x ^ 2 * gammaGammaPDF ρ β x) measurableSet_Ioi
    (fun x _ ↦ by rw [Real.rpow_two])] at h
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hρ1 : ρ + 1 ≠ 0 := by linarith
  have hΓβ2 : Real.Gamma (β + 2) = (β + 1) * β * Real.Gamma β := by
    rw [show β + 2 = (β + 1) + 1 by ring, Real.Gamma_add_one hβ1, Real.Gamma_add_one hβ.ne']
    ring
  have hΓρ2 : Real.Gamma (ρ + 2) = (ρ + 1) * ρ * Real.Gamma ρ := by
    rw [show ρ + 2 = (ρ + 1) + 1 by ring, Real.Gamma_add_one hρ1, Real.Gamma_add_one hρ.ne']
    ring
  rw [h, hΓβ2, hΓρ2, Real.rpow_two]
  field_simp [hρ.ne', hβ.ne', (Real.Gamma_pos_of_pos hρ).ne', (Real.Gamma_pos_of_pos hβ).ne']

/-- Gamma–Gamma Borel measure on `ℝ` supported on `(0, ∞)` with Lebesgue density
`gammaGammaPDF ρ β`. -/
def gammaGammaMeasure (ρ β : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (gammaGammaPDF ρ β x))

/-- Definitional formula for `gammaGammaMeasure`. -/
theorem gammaGammaMeasure_def (ρ β : ℝ) :
    gammaGammaMeasure ρ β =
      (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (gammaGammaPDF ρ β x)) := by
  rfl

/-- For positive shape parameters `ρ > 0` and `β > 0`, `gammaGammaMeasure ρ β` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_gammaGammaMeasure {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    IsProbabilityMeasure (gammaGammaMeasure ρ β) := by
  rw [MeasureTheory.isProbabilityMeasure_iff, gammaGammaMeasure_def,
    withDensity_apply' _ univ, Measure.restrict_univ]
  have hint : ENNReal.ofReal (∫ x in Ioi (0 : ℝ), gammaGammaPDF ρ β x) =
      ∫⁻ x, ENNReal.ofReal (gammaGammaPDF ρ β x) ∂(volume.restrict (Ioi 0)) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_gammaGammaPDF hρ hβ)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ gammaGammaPDF_nonneg hρ hβ hx)
  rw [← hint, integral_Ioi_gammaGammaPDF hρ hβ, ENNReal.ofReal_one]

end ProbabilityTheory
