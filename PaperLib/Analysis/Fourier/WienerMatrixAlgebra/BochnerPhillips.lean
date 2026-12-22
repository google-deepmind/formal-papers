/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.WienerAlgebra
public import PaperLib.Analysis.Fourier.WienerMatrixAlgebra.BanachConvolution

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bochner--Phillips Theorem for Banach-Algebra-Valued Wiener Series

This module constructs periodic tent and trapezoidal Wiener localizers on `UnitAddCircle`,
establishes quantitative Wiener-norm decay of trapezoidal commutator differences via integration by
parts and Bessel's inequality, proves finite tent partitions of unity, and proves the
Bochner--Phillips invertibility theorem `AddCircle.bochnerPhillips_inv` for Banach-algebra-valued
Wiener series $A(\mathbb{T}, B)$.

## Main declarations

* `AddCircle.wienerTent`, `AddCircle.wienerTentMap`, `AddCircle.fourierCoeff_wienerTent_zero`,
  `AddCircle.fourierCoeff_wienerTent_ne_zero`, `AddCircle.wienerNorm_wienerTent`: tent localizers,
  exact non-negative Fourier coefficients, and unit Wiener norm.
* `AddCircle.wienerTrapezoid`, `AddCircle.wienerTrapezoidMap`,
  `AddCircle.wienerNorm_wienerTrapezoid_le`, `AddCircle.wienerNorm_trapezoid_mul_fourier_sub_le`,
  `AddCircle.tendsto_wienerNorm_trapezoid_mul_fourier_sub`: trapezoidal localizers and
  commutator decay as $\delta \to 0^+$.
* `AddCircle.sum_wienerTent_eq_one`: finite tent partitions of unity for $M \ge 5$.
* `AddCircle.bochnerPhillips_inv`: Bochner--Phillips inversion theorem for $A(\mathbb{T}, B)$.

## References

* Alexander Ulanovskii, Ilya Zlotnikov, *Periodic Non-uniqueness Sets for Shift-invariant Spaces
  and Parity-Based Obstructions to the Frame Property for Gabor Systems*, arXiv:2606.31450
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace AddCircle
open DiscreteConvolution
/-! ### Tent functions, trapezoidal localizers, and Bochner--Phillips theorem -/
section TentAndTrapezoid
private theorem fourier_add_arg (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp_rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- The periodic tent function `max 0 (1 - ‖θ‖ / δ)` on `UnitAddCircle`. -/
def wienerTent (δ : ℝ) (θ : UnitAddCircle) : ℂ := ((max (0 : ℝ) (1 - ‖θ‖ / δ) : ℝ) : ℂ)

@[simp, grind =] theorem wienerTent_apply (δ : ℝ) (θ : UnitAddCircle) :
    wienerTent δ θ = ((max (0 : ℝ) (1 - ‖θ‖ / δ) : ℝ) : ℂ) := (rfl)

theorem wienerTent_zero (δ : ℝ) : wienerTent δ 0 = 1 := by simp [wienerTent_apply]

theorem wienerTent_eq_zero_of_le_norm {δ : ℝ} (hδ : 0 < δ) {θ : UnitAddCircle} (hθ : δ ≤ ‖θ‖) :
    wienerTent δ θ = 0 := by
  simp [wienerTent_apply, max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 hθ))]

theorem wienerTent_coe_of_abs_le (δ : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    wienerTent δ (t : UnitAddCircle) = ((max (0 : ℝ) (1 - |t| / δ) : ℝ) : ℂ) := by
  rw [wienerTent_apply, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using ht)]

@[fun_prop] theorem continuous_wienerTent (δ : ℝ) : Continuous (wienerTent δ) :=
  Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub
    (continuous_norm.div_const δ)))

/-- Continuous map wrapper `wienerTentMap δ : C(UnitAddCircle, ℂ)`. -/
def wienerTentMap (δ : ℝ) : C(UnitAddCircle, ℂ) := ⟨wienerTent δ, continuous_wienerTent δ⟩

@[simp] theorem coe_wienerTentMap (δ : ℝ) : (wienerTentMap δ : UnitAddCircle → ℂ) = wienerTent δ :=
  (rfl)

private theorem integral_eq_integral_of_vanish_abs_ge {f : ℝ → ℂ} {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / 2) (hf : Continuous f) (hzero : ∀ t : ℝ, δ ≤ |t| → |t| ≤ 1 / 2 → f t = 0) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), f t = ∫ t in (-δ)..δ, f t := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-1 / 2) (-δ)) (hf.intervalIntegrable (μ := volume) (-δ) δ)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-1 / 2) δ) (hf.intervalIntegrable (μ := volume) δ (1 / 2))
  have hL : ∫ t in (-1 / 2 : ℝ)..(-δ), f t = 0 := intervalIntegral.integral_zero_ae
    (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le (by linarith)] at ht
      exact hzero t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
        (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have hR : ∫ t in δ..(1 / 2 : ℝ), f t = 0 := intervalIntegral.integral_zero_ae
    (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le (by linarith)] at ht
      exact hzero t (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
        (abs_le.2 ⟨by linarith [ht.1], ht.2⟩))
  rw [← h2, ← h1, hL, hR, zero_add, add_zero]

private theorem fourierCoeff_wienerTent_eq_cos_integral {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (n : ℤ) :
    fourierCoeff (wienerTent δ) n =
      ((2 * ∫ u in (0 : ℝ)..δ, (1 - u / δ) * Real.cos (2 * Real.pi * n * u) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ n (-1 / 2), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    one_div_one, one_smul]
  have hf_cont : Continuous fun t : ℝ ↦
      fourier (-n) (t : UnitAddCircle) • wienerTent δ (t : UnitAddCircle) :=
    ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' 1)).smul
      ((continuous_wienerTent δ).comp (AddCircle.continuous_mk' 1))
  rw [integral_eq_integral_of_vanish_abs_ge hδ₀ hδ₁ hf_cont fun t hge hle ↦ by
    have hn : δ ≤ ‖(t : UnitAddCircle)‖ := by
      rwa [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hle)]
    rw [wienerTent_eq_zero_of_le_norm hδ₀ hn, smul_zero],
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-δ) 0)
      (hf_cont.intervalIntegrable (μ := volume) 0 δ)]
  have hneg : ∫ t in (-δ)..0, fourier (-n) (t : UnitAddCircle) • wienerTent δ (t : UnitAddCircle) =
      ∫ u in (0 : ℝ)..δ, fourier n (u : UnitAddCircle) • ((1 - u / δ : ℝ) : ℂ) := by
    have hcongr : ∫ t in (-δ)..0,
        fourier (-n) (t : UnitAddCircle) • wienerTent δ (t : UnitAddCircle) =
        ∫ t in (-δ)..0, fourier n ((-t : ℝ) : UnitAddCircle) • ((1 - (-t) / δ : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht
        rw [wienerTent_coe_of_abs_le δ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩),
          abs_of_nonpos ht.2, max_eq_right (sub_nonneg.2 ((div_le_one hδ₀).2 (by linarith [ht.1])))]
        congr 1; simp
    rw [hcongr, intervalIntegral.integral_comp_neg
      (fun u : ℝ ↦ fourier n (u : UnitAddCircle) • ((1 - u / δ : ℝ) : ℂ)), neg_zero, neg_neg]
  have hpos : ∫ t in (0 : ℝ)..δ,
      fourier (-n) (t : UnitAddCircle) • wienerTent δ (t : UnitAddCircle) =
      ∫ u in (0 : ℝ)..δ, fourier (-n) (u : UnitAddCircle) • ((1 - u / δ : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hδ₀.le] at ht
      rw [wienerTent_coe_of_abs_le δ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩),
        abs_of_nonneg ht.1, max_eq_right (sub_nonneg.2 ((div_le_one hδ₀).2 ht.2))]
  rw [hneg, hpos, ← intervalIntegral.integral_add]
  · have heq : (fun u : ℝ ↦ fourier n (u : UnitAddCircle) • ((1 - u / δ : ℝ) : ℂ) +
        fourier (-n) (u : UnitAddCircle) • ((1 - u / δ : ℝ) : ℂ)) =
        fun u : ℝ ↦ ((2 * ((1 - u / δ) * Real.cos (2 * Real.pi * n * u)) : ℝ) : ℂ) := by
      ext u
      have hsum : fourier n (u : UnitAddCircle) + fourier (-n) (u : UnitAddCircle) =
          ((2 * Real.cos (2 * Real.pi * n * u) : ℝ) : ℂ) := by
        rw [fourier_neg, Complex.add_conj, fourier_coe_apply, Complex.ofReal_one, div_one,
          show (2 * Real.pi * Complex.I * n * u : ℂ) =
            ((2 * Real.pi * n * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
      rw [smul_eq_mul, smul_eq_mul, ← add_mul, hsum]; push_cast; ring
    rw [heq, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  · exact (((fourier n).continuous.comp (AddCircle.continuous_mk' 1)).smul
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.div_const δ))))
      |>.intervalIntegrable _ _
  · exact (((fourier (-n)).continuous.comp (AddCircle.continuous_mk' 1)).smul
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.div_const δ))))
      |>.intervalIntegrable _ _

/-- The zeroth Fourier coefficient of `wienerTent δ` (`0 < δ < 1/2`) equals `δ`. -/
theorem fourierCoeff_wienerTent_zero {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    fourierCoeff (wienerTent δ) 0 = (δ : ℂ) := by
  rw [fourierCoeff_wienerTent_eq_cos_integral hδ₀ hδ₁ 0, show (fun u : ℝ ↦
      (1 - u / δ) * Real.cos (2 * Real.pi * (0 : ℤ) * u)) = fun u : ℝ ↦ 1 - u / δ by ext; simp]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) δ,
      HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / (2 * δ)) (1 - u / δ) u := fun u _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * δ)) (2 * u / (2 * δ)) u :=
      ((hasDerivAt_pow 2 u).div_const (2 * δ)).congr_deriv (by simp)
    refine ((hasDerivAt_id u).sub h2).congr_deriv ?_
    have h20 : (2 * δ : ℝ) ≠ 0 := by positivity
    simp [div_eq_mul_inv]; field_simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub (continuous_id.div_const δ)).intervalIntegrable 0 δ)
  have hδne : δ ≠ 0 := hδ₀.ne'; rw [hftc]; congr 1; field_simp; ring

/-- For `n ≠ 0` and `0 < δ < 1/2`, the `n`-th Fourier coefficient of `wienerTent δ` is
`Real.sin (Real.pi * n * δ) ^ 2 / (δ * (Real.pi * n) ^ 2)`. -/
theorem fourierCoeff_wienerTent_ne_zero {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff (wienerTent δ) n =
      ((Real.sin (Real.pi * n * δ) ^ 2 / (δ * (Real.pi * n) ^ 2) : ℝ) : ℂ) := by
  rw [fourierCoeff_wienerTent_eq_cos_integral hδ₀ hδ₁ n]
  set a : ℝ := 2 * Real.pi * n
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.2 hn)
  let F : ℝ → ℝ := fun u ↦ (1 - u / δ) * Real.sin (a * u) / a - Real.cos (a * u) / (δ * a ^ 2)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) δ, HasDerivAt F ((1 - u / δ) * Real.cos (a * u)) u := by
    intro u _
    have hu := by simpa using ((hasDerivAt_id u).div_const δ).const_sub (1 : ℝ)
    have hlin := by simpa using (hasDerivAt_id u).const_mul a
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (a * Real.cos (a * u)) u := by
      simpa [Function.comp_def, mul_comm (Real.cos _) a] using
        (Real.hasDerivAt_sin (a * u)).comp u hlin
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-a * Real.sin (a * u)) u := by
      simpa [Function.comp_def, mul_comm, neg_mul] using (Real.hasDerivAt_cos (a * u)).comp u hlin
    refine (((hu.mul hsin).div_const a).sub (hcos.div_const (δ * a ^ 2))).congr_deriv ?_
    have hδne : δ ≠ 0 := hδ₀.ne'; field_simp; ring
  have hint_eq : ∫ u in (0 : ℝ)..δ, (1 - u / δ) * Real.cos (2 * Real.pi * n * u) = F δ - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub (continuous_id.div_const δ)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 δ)
  have hcos2 : 1 - Real.cos (a * δ) = 2 * Real.sin (Real.pi * n * δ) ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (Real.pi * n * δ)
    rw [show 2 * (Real.pi * n * δ) = a * δ by simp only [a]; ring] at h; linarith
  have hFδ : F δ = -Real.cos (a * δ) / (δ * a ^ 2) := by simp [F, div_self hδ₀.ne']; ring
  have hF0 : F 0 = -(1 / (δ * a ^ 2)) := by simp [F]
  rw [hint_eq, hFδ, hF0, show 2 * (-Real.cos (a * δ) / (δ * a ^ 2) - -(1 / (δ * a ^ 2))) =
      2 * (1 - Real.cos (a * δ)) / (δ * a ^ 2) by ring, hcos2]
  have hδne := hδ₀.ne'; have hpi := Real.pi_ne_zero
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn; simp only [a]; congr 1; field_simp

theorem fourierCoeff_wienerTent_nonneg_ofReal {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (n : ℤ) :
    0 ≤ (fourierCoeff (wienerTent δ) n).re ∧
      fourierCoeff (wienerTent δ) n = ((fourierCoeff (wienerTent δ) n).re : ℂ) := by
  by_cases hn : n = 0
  · subst hn; rw [fourierCoeff_wienerTent_zero hδ₀ hδ₁, Complex.ofReal_re]; exact ⟨hδ₀.le, rfl⟩
  · rw [fourierCoeff_wienerTent_ne_zero hδ₀ hδ₁ hn, Complex.ofReal_re]; exact ⟨by positivity, rfl⟩

theorem norm_fourierCoeff_wienerTent_eq_re {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (n : ℤ) :
    ‖fourierCoeff (wienerTent δ) n‖ = (fourierCoeff (wienerTent δ) n).re := by
  obtain ⟨hre, heq⟩ := fourierCoeff_wienerTent_nonneg_ofReal hδ₀ hδ₁ n
  conv_lhs => rw [heq]; rw [Complex.norm_real, Real.norm_of_nonneg hre]

/-- For `0 < δ < 1/2`, `wienerTent δ` has an absolutely summable Fourier series. -/
theorem hasAbsSummableFourier_wienerTent {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    HasAbsSummableFourier (wienerTent δ) := by
  rw [hasAbsSummableFourier_iff]
  have hsum_inv : Summable fun n : ℤ ↦ (1 : ℝ) / ((n : ℝ) ^ 2) := by
    simpa using (Real.summable_one_div_int_pow (p := 2)).2 (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hsum_inv.mul_left (1 / (δ * Real.pi ^ 2))).add (hasSum_ite_eq (0 : ℤ) δ).summable)
  by_cases hn : n = 0
  · subst hn
    rw [norm_fourierCoeff_wienerTent_eq_re hδ₀ hδ₁ 0, fourierCoeff_wienerTent_zero hδ₀ hδ₁]; simp
  · rw [norm_fourierCoeff_wienerTent_eq_re hδ₀ hδ₁ n, fourierCoeff_wienerTent_ne_zero hδ₀ hδ₁ hn,
      Complex.ofReal_re, ite_eq_right_iff.2 (fun h ↦ absurd h hn), add_zero]
    have hsin : Real.sin (Real.pi * n * δ) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * n * δ), sq_nonneg (Real.cos (Real.pi * n * δ))]
    have hden : 0 < δ * (Real.pi * n) ^ 2 := by
      have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn; positivity
    calc Real.sin (Real.pi * n * δ) ^ 2 / (δ * (Real.pi * n) ^ 2)
        ≤ 1 / (δ * (Real.pi * n) ^ 2) := by gcongr
      _ = 1 / (δ * Real.pi ^ 2) * (1 / (n : ℝ) ^ 2) := by ring

/-- For `0 < δ < 1/2`, `wienerTent δ` has Wiener norm `1`. -/
theorem wienerNorm_wienerTent {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    wienerNorm (wienerTent δ) = 1 := by
  have hsum : Summable (fourierCoeff (wienerTentMap δ)) :=
    Summable.of_norm ((hasAbsSummableFourier_iff _).1 (hasAbsSummableFourier_wienerTent hδ₀ hδ₁))
  have hre := (hasSum_fourier_series_apply_of_summable hsum (0 : UnitAddCircle)).mapL
    Complex.reCLM
  have hterm (n : ℤ) : Complex.reCLM
      (fourierCoeff (wienerTentMap δ) n • fourier n (0 : UnitAddCircle)) =
      ‖fourierCoeff (wienerTent δ) n‖ := by simp [norm_fourierCoeff_wienerTent_eq_re hδ₀ hδ₁ n]
  simp only [hterm, show (Complex.reCLM (wienerTentMap δ 0) : ℝ) = 1 by simp] at hre
  rw [wienerNorm_def]; exact hre.tsum_eq

/-- For `0 < δ < 1/2`, `wienerTentMap δ` belongs to `wienerSubalgebra 1`. -/
theorem wienerTentMap_mem_wienerSubalgebra {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    wienerTentMap δ ∈ wienerSubalgebra 1 :=
  (mem_wienerSubalgebra_iff _).2 (hasAbsSummableFourier_wienerTent hδ₀ hδ₁)

/-- The trapezoidal localizer `2 • wienerTent (2 * δ) - wienerTent δ` on `UnitAddCircle`. -/
def wienerTrapezoid (δ : ℝ) : UnitAddCircle → ℂ := 2 • wienerTent (2 * δ) - wienerTent δ

@[simp, grind =] theorem wienerTrapezoid_apply (δ : ℝ) (θ : UnitAddCircle) :
    wienerTrapezoid δ θ = 2 * wienerTent (2 * δ) θ - wienerTent δ θ := by
  simp [wienerTrapezoid, two_smul, two_mul]

@[fun_prop] theorem continuous_wienerTrapezoid (δ : ℝ) : Continuous (wienerTrapezoid δ) :=
  (continuous_const.smul (continuous_wienerTent (2 * δ))).sub (continuous_wienerTent δ)

/-- Continuous map wrapper `wienerTrapezoidMap δ : C(UnitAddCircle, ℂ)`. -/
def wienerTrapezoidMap (δ : ℝ) : C(UnitAddCircle, ℂ) :=
  ⟨wienerTrapezoid δ, continuous_wienerTrapezoid δ⟩

@[simp] theorem coe_wienerTrapezoidMap (δ : ℝ) :
    (wienerTrapezoidMap δ : UnitAddCircle → ℂ) = wienerTrapezoid δ := (rfl)

theorem wienerTrapezoid_eq_one_of_norm_le {δ : ℝ} (hδ₀ : 0 < δ) {θ : UnitAddCircle}
    (hθ : ‖θ‖ ≤ δ) : wienerTrapezoid δ θ = 1 := by
  rw [wienerTrapezoid_apply, wienerTent_apply, wienerTent_apply,
    max_eq_right (sub_nonneg.2 ((div_le_one hδ₀).2 hθ)),
    max_eq_right (sub_nonneg.2 ((div_le_one (by linarith)).2 (hθ.trans (by linarith))))]
  push_cast; field_simp; ring

theorem wienerTrapezoid_eq_zero_of_le_norm {δ : ℝ} (hδ₀ : 0 < δ) {θ : UnitAddCircle}
    (hθ : 2 * δ ≤ ‖θ‖) : wienerTrapezoid δ θ = 0 := by
  rw [wienerTrapezoid_apply, wienerTent_eq_zero_of_le_norm (by linarith) hθ,
    wienerTent_eq_zero_of_le_norm hδ₀ (by linarith)]; ring

theorem norm_wienerTrapezoid_le_one (δ : ℝ) (θ : UnitAddCircle) : ‖wienerTrapezoid δ θ‖ ≤ 1 := by
  rw [wienerTrapezoid_apply, wienerTent_apply, wienerTent_apply]
  have hdiv : ‖θ‖ / (2 * δ) = (‖θ‖ / δ) / 2 := by ring
  have hr : 0 ≤ 2 * max (0 : ℝ) (1 - ‖θ‖ / (2 * δ)) - max (0 : ℝ) (1 - ‖θ‖ / δ) ∧
      2 * max (0 : ℝ) (1 - ‖θ‖ / (2 * δ)) - max (0 : ℝ) (1 - ‖θ‖ / δ) ≤ 1 := by
    rw [hdiv]; rcases le_or_gt (‖θ‖ / δ) 1 with h1 | h1
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
    · rcases le_or_gt (‖θ‖ / δ) 2 with h2 | h2
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; constructor <;> linarith
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; constructor <;> linarith
  rw [show 2 * ((max (0 : ℝ) (1 - ‖θ‖ / (2 * δ)) : ℝ) : ℂ) -
      ((max (0 : ℝ) (1 - ‖θ‖ / δ) : ℝ) : ℂ) =
      ((2 * max (0 : ℝ) (1 - ‖θ‖ / (2 * δ)) - max (0 : ℝ) (1 - ‖θ‖ / δ) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2

/-- For `0 < δ < 1/4`, `wienerTrapezoid δ` has an absolutely summable Fourier series. -/
theorem hasAbsSummableFourier_wienerTrapezoid {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 4) :
    HasAbsSummableFourier (wienerTrapezoid δ) := by
  have hmem : (2 : ℂ) • wienerTentMap (2 * δ) - wienerTentMap δ ∈ wienerSubalgebra 1 :=
    sub_mem ((wienerSubalgebra 1).smul_mem
      (wienerTentMap_mem_wienerSubalgebra (by linarith) (by linarith)) 2)
      (wienerTentMap_mem_wienerSubalgebra hδ₀ (by linarith))
  have heq : (⇑((2 : ℂ) • wienerTentMap (2 * δ) - wienerTentMap δ) : UnitAddCircle → ℂ) =
      wienerTrapezoid δ := by ext θ; simp [wienerTrapezoid_apply]
  rw [← heq]; exact (mem_wienerSubalgebra_iff _).1 hmem

/-- For `0 < δ < 1/4`, `wienerNorm (wienerTrapezoid δ) ≤ 3`. -/
theorem wienerNorm_wienerTrapezoid_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 4) :
    wienerNorm (wienerTrapezoid δ) ≤ 3 := by
  have hcoeff (n : ℤ) : fourierCoeff (wienerTrapezoid δ) n =
      2 * fourierCoeff (wienerTent (2 * δ)) n - fourierCoeff (wienerTent δ) n := by
    have hi1 : Integrable (wienerTent (2 * δ)) haarAddCircle :=
      (continuous_wienerTent _).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi2 : Integrable (wienerTent δ) haarAddCircle :=
      (continuous_wienerTent _).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hfun : wienerTrapezoid δ = (2 : ℂ) • wienerTent (2 * δ) + -(wienerTent δ) := by
      ext θ; simp [wienerTrapezoid_apply, sub_eq_add_neg]
    rw [hfun, congrFun (fourierCoeff_add (hi1.smul (2 : ℂ)) hi2.neg) n, Pi.add_apply,
      fourierCoeff_const_smul, show -(wienerTent δ) = (-1 : ℂ) • wienerTent δ by ext; simp,
      fourierCoeff_const_smul]; simp [smul_eq_mul, sub_eq_add_neg]
  have hle (n : ℤ) : ‖fourierCoeff (wienerTrapezoid δ) n‖ ≤
      2 * ‖fourierCoeff (wienerTent (2 * δ)) n‖ + ‖fourierCoeff (wienerTent δ) n‖ := by
    rw [hcoeff n]; exact (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_ofNat])
  have hs1 := (hasAbsSummableFourier_iff _).1 (hasAbsSummableFourier_wienerTent hδ₀ (by linarith))
  have hs2 := (hasAbsSummableFourier_iff _).1
    (hasAbsSummableFourier_wienerTent (by linarith : 0 < 2 * δ) (by linarith))
  have hsum : wienerNorm (wienerTrapezoid δ) ≤
      2 * wienerNorm (wienerTent (2 * δ)) + wienerNorm (wienerTent δ) := by
    rw [wienerNorm_def, wienerNorm_def, wienerNorm_def]
    calc ∑' n : ℤ, ‖fourierCoeff (wienerTrapezoid δ) n‖
        ≤ ∑' n : ℤ, (2 * ‖fourierCoeff (wienerTent (2 * δ)) n‖ +
            ‖fourierCoeff (wienerTent δ) n‖) :=
          Summable.tsum_le_tsum hle ((hasAbsSummableFourier_iff _).1
            (hasAbsSummableFourier_wienerTrapezoid hδ₀ hδ₁)) ((hs2.mul_left 2).add hs1)
      _ = 2 * ∑' n : ℤ, ‖fourierCoeff (wienerTent (2 * δ)) n‖ +
            ∑' n : ℤ, ‖fourierCoeff (wienerTent δ) n‖ := by
          rw [(hs2.mul_left 2).tsum_add hs1, tsum_mul_left]
  rw [wienerNorm_wienerTent (by linarith) (by linarith),
    wienerNorm_wienerTent hδ₀ (by linarith)] at hsum; linarith

private theorem norm_fourier_coe_sub_one_le (m : ℤ) (t : ℝ) :
    ‖fourier m (t : UnitAddCircle) - 1‖ ≤ 2 * Real.pi * |(m : ℝ)| * |t| := by
  have hbound : ∀ u ∈ uIcc (0 : ℝ) t,
      ‖deriv (fun y : ℝ ↦ fourier m (y : UnitAddCircle)) u‖ ≤ 2 * Real.pi * |(m : ℝ)| := by
    intro u _
    rw [(hasDerivAt_fourier 1 m u).deriv, Complex.ofReal_one, div_one, norm_mul, norm_mul,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_intCast, fourier_apply,
      Circle.norm_coe, mul_one, mul_one]
  simpa [fourier_eval_zero, Real.norm_eq_abs] using
    (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ differentiableAt_fourier 1 m u) hbound left_mem_uIcc right_mem_uIcc

private noncomputable def trapProfile (δ t : ℝ) : ℝ := max 0 (min 1 (2 - |t| / δ))

private noncomputable def trapProfileDeriv (δ t : ℝ) : ℝ :=
  if -2 * δ < t ∧ t < -δ then 1 / δ else if δ < t ∧ t < 2 * δ then -(1 / δ) else 0

private theorem trapProfileDeriv_eq_zero_of_two_mul_lt {δ t : ℝ} (hδ₀ : 0 < δ)
    (ht : 2 * δ < |t|) : trapProfileDeriv δ t = 0 := by
  rcases lt_or_gt_of_ne (by intro h0; subst h0; simp at ht; linarith : t ≠ 0) with hlt | hgt
  · have : t < -2 * δ := by rw [abs_of_neg hlt] at ht; linarith
    unfold trapProfileDeriv; split_ifs <;> linarith
  · have : 2 * δ < t := by rw [abs_of_pos hgt] at ht; linarith
    unfold trapProfileDeriv; split_ifs <;> linarith

private theorem trapProfile_eq_wienerTrapezoid_re (δ : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ((trapProfile δ t : ℝ) : ℂ) = wienerTrapezoid δ (t : UnitAddCircle) := by
  rw [wienerTrapezoid_apply, wienerTent_coe_of_abs_le (2 * δ) ht, wienerTent_coe_of_abs_le δ ht]
  have hr : trapProfile δ t =
      2 * max (0 : ℝ) (1 - |t| / (2 * δ)) - max (0 : ℝ) (1 - |t| / δ) := by
    unfold trapProfile; rw [show |t| / (2 * δ) = (|t| / δ) / 2 by ring]
    rcases le_or_gt (|t| / δ) 1 with h1 | h1
    · rw [min_eq_left (by linarith), max_eq_right zero_le_one,
        max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rcases le_or_gt (|t| / δ) 2 with h2 | h2
      · rw [min_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  rw [hr]; push_cast; ring

private theorem trapProfile_eq_zero_of_two_mul_le {δ t : ℝ} (hδ₀ : 0 < δ) (ht : 2 * δ ≤ |t|) :
    trapProfile δ t = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 ((le_div_iff₀ hδ₀).2 ht)))

private theorem trapProfile_abs_le_one {δ t : ℝ} : |trapProfile δ t| ≤ 1 := by
  unfold trapProfile; rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

private theorem hasDerivAt_trapProfile_off {δ t : ℝ} (hδ₀ : 0 < δ)
    (ht : t ∉ ({-2 * δ, -δ, δ, 2 * δ} : Set ℝ)) :
    HasDerivAt (trapProfile δ) (trapProfileDeriv δ t) t := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  rcases ht with ⟨h1, h2, h3, h4⟩
  rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
  · rw [show trapProfileDeriv δ t = 0 by
        unfold trapProfileDeriv; split_ifs with hA hB; · linarith [hA.1]
        · linarith [hB.1]
        · rfl]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt1] with s (hs : s < -2 * δ)
    exact trapProfile_eq_zero_of_two_mul_le hδ₀ (by rw [abs_of_nonpos (by linarith)]; linarith)
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · rw [show trapProfileDeriv δ t = 1 / δ by
          unfold trapProfileDeriv; split_ifs with hA hB; · rfl
          · linarith [hB.1]
          · exact absurd ⟨hgt1, hlt2⟩ hA]
      refine (by simpa using ((hasDerivAt_id t).div_const δ).const_add (2 : ℝ) :
        HasDerivAt (fun s : ℝ ↦ 2 + s / δ) (1 / δ) t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
      have habs : |s| = -s := abs_of_nonpos (by linarith [hs.2])
      have hd0 : 0 ≤ 2 - |s| / δ := by
        rw [habs]; linarith [(div_lt_iff₀ hδ₀).2 (by linarith [hs.1] : -s < 2 * δ)]
      have hd1 : 2 - |s| / δ ≤ 1 := by
        rw [habs]; linarith [(one_lt_div hδ₀).2 (by linarith [hs.2] : δ < -s)]
      unfold trapProfile; rw [min_eq_right hd1, max_eq_right hd0, habs]; ring
    · rcases lt_or_gt_of_ne h3 with hlt3 | hgt3
      · rw [show trapProfileDeriv δ t = 0 by
            unfold trapProfileDeriv; split_ifs with hA hB; · linarith [hA.2]
            · linarith [hB.1]
            · rfl]
        refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt2 hlt3] with s hs
        unfold trapProfile
        rw [min_eq_left (by linarith [(div_lt_one hδ₀).2 (abs_lt.2 hs)]), max_eq_right zero_le_one]
      · rcases lt_or_gt_of_ne h4 with hlt4 | hgt4
        · rw [show trapProfileDeriv δ t = -(1 / δ) by
              unfold trapProfileDeriv; split_ifs with hA hB; · linarith [hA.2]
              · rfl
              · exact absurd ⟨hgt3, hlt4⟩ hB]
          refine (by simpa using ((hasDerivAt_id t).div_const δ).const_sub (2 : ℝ) :
            HasDerivAt (fun s : ℝ ↦ 2 - s / δ) (-(1 / δ)) t).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hgt3 hlt4] with s hs
          have habs : |s| = s := abs_of_nonneg (by linarith [hs.1])
          have hd1 : 2 - |s| / δ ≤ 1 := by rw [habs]; linarith [(one_lt_div hδ₀).2 hs.1]
          have hd0 : 0 ≤ 2 - |s| / δ := by rw [habs]; linarith [(div_lt_iff₀ hδ₀).2 hs.2]
          unfold trapProfile; rw [min_eq_right hd1, max_eq_right hd0, habs]
        · rw [show trapProfileDeriv δ t = 0 by
              unfold trapProfileDeriv; split_ifs with hA hB; · linarith [hA.2]
              · linarith [hB.2]
              · rfl]
          refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hgt4] with s (hs : 2 * δ < s)
          exact trapProfile_eq_zero_of_two_mul_le hδ₀
            (by rw [abs_of_nonneg (by linarith)]; linarith)

/-- Quantitative Wiener-norm decay of the trapezoidal commutator difference at `θ₀ = 0`:
for `0 < δ < 1/4`, `wienerNorm (fun θ ↦ wienerTrapezoid δ θ * (fourier m θ - 1))` is bounded by
`8 * δ + C * |m| * √δ`. -/
theorem wienerNorm_trapezoid_mul_fourier_sub_le (m : ℤ) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / 4) :
    wienerNorm (fun θ ↦ wienerTrapezoid δ θ * (fourier m θ - 1)) ≤
      8 * δ + Real.sqrt (∑' n : ℤ, if n = 0 then (0 : ℝ) else
        (1 : ℝ) / (2 * Real.pi * |(n : ℝ)|) ^ 2) * (12 * Real.pi * |(m : ℝ)| * Real.sqrt δ) := by
  let g : UnitAddCircle → ℂ := fun θ ↦ wienerTrapezoid δ θ * (fourier m θ - 1)
  let G : ℝ → ℂ := fun t ↦ (trapProfile δ t : ℂ) * (fourier m (t : UnitAddCircle) - 1)
  let G' : ℝ → ℂ := fun t ↦
    (trapProfileDeriv δ t : ℂ) * (fourier m (t : UnitAddCircle) - 1) +
      (trapProfile δ t : ℂ) * ((2 * Real.pi * Complex.I * m) * fourier m (t : UnitAddCircle))
  have hab : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
  have hcoeff_g (n : ℤ) : fourierCoeff g n = fourierCoeffOn hab G n := by
    rw [fourierCoeff_eq_intervalIntegral g n (-1 / 2), fourierCoeffOn_eq_integral,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num,
      one_div_one, one_smul, one_smul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht; dsimp only [G, g]
    rw [trapProfile_eq_wienerTrapezoid_re δ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  have hzero_bound : ‖fourierCoeff g 0‖ ≤ 8 * δ := by
    rw [fourierCoeff_eq_intervalIntegral g 0 (-1 / 2), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      one_div_one, one_smul, show ∫ t in (-1 / 2 : ℝ)..(1 / 2),
        fourier (-(0 : ℤ)) (t : UnitAddCircle) • g (t : UnitAddCircle) =
        ∫ t in (-1 / 2 : ℝ)..(1 / 2), g (t : UnitAddCircle) from
      intervalIntegral.integral_congr fun _ _ ↦ by simp]
    have hg_cont : Continuous fun t : ℝ ↦ g (t : UnitAddCircle) :=
      ((continuous_wienerTrapezoid δ).mul ((fourier m).continuous.sub continuous_const)).comp
        (AddCircle.continuous_mk' 1)
    rw [integral_eq_integral_of_vanish_abs_ge (δ := 2 * δ) (by linarith) (by linarith) hg_cont
      fun t hge hle ↦ by
        have hn : 2 * δ ≤ ‖(t : UnitAddCircle)‖ := by
          rwa [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hle)]
        simp only [g]; rw [wienerTrapezoid_eq_zero_of_le_norm hδ₀ hn, zero_mul]]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2) fun t _ ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (by linarith)]; ring)
    have h2 : ‖fourier m (t : UnitAddCircle) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [fourier_apply, Circle.norm_coe, norm_one]; norm_num)
    calc ‖g (t : UnitAddCircle)‖
        = ‖wienerTrapezoid δ (t : UnitAddCircle)‖ * ‖fourier m (t : UnitAddCircle) - 1‖ :=
          norm_mul _ _
      _ ≤ 1 * 2 := mul_le_mul (norm_wienerTrapezoid_le_one δ _) h2 (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hG'_bound (t : ℝ) : ‖G' t‖ ≤ 6 * Real.pi * |(m : ℝ)| := by
    have hsecond : ‖(trapProfile δ t : ℂ) * ((2 * Real.pi * Complex.I * m) *
        fourier m (t : UnitAddCircle))‖ ≤ 2 * Real.pi * |(m : ℝ)| := by
      rw [norm_mul, Complex.norm_real, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, Complex.norm_intCast, fourier_apply, Circle.norm_coe, mul_one, mul_one]
      exact mul_le_of_le_one_left (by positivity) trapProfile_abs_le_one
    have hfirst : ‖(trapProfileDeriv δ t : ℂ) * (fourier m (t : UnitAddCircle) - 1)‖ ≤
        4 * Real.pi * |(m : ℝ)| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hwin : |t| ≤ 2 * δ
      · have hd : |trapProfileDeriv δ t| ≤ 1 / δ := by
          unfold trapProfileDeriv; split_ifs <;> simp [abs_of_pos hδ₀, hδ₀.le]
        calc |trapProfileDeriv δ t| * ‖fourier m (t : UnitAddCircle) - 1‖
            ≤ (1 / δ) * (2 * Real.pi * |(m : ℝ)| * |t|) :=
              mul_le_mul hd (norm_fourier_coe_sub_one_le m t) (norm_nonneg _) (by positivity)
          _ ≤ (1 / δ) * (2 * Real.pi * |(m : ℝ)| * (2 * δ)) := by gcongr
          _ = 4 * Real.pi * |(m : ℝ)| := by have := hδ₀.ne'; field_simp; ring
      · rw [trapProfileDeriv_eq_zero_of_two_mul_lt hδ₀ (lt_of_not_ge hwin), abs_zero, zero_mul]
        positivity
    exact (norm_add_le _ _).trans (by linarith)
  have hG'_meas : AEStronglyMeasurable G' (volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2))) := by
    have hm1 : Measurable (trapProfileDeriv δ) := by
      unfold trapProfileDeriv
      exact Measurable.ite measurableSet_Ioo measurable_const
        (Measurable.ite measurableSet_Ioo measurable_const measurable_const)
    have hm2 : Continuous (trapProfile δ) := continuous_const.max
      (continuous_const.min (continuous_const.sub (continuous_abs.div_const δ)))
    have hm3 : Continuous (fun t : ℝ ↦ fourier m (t : UnitAddCircle)) :=
      (fourier m).continuous.comp (AddCircle.continuous_mk' 1)
    exact ((Complex.continuous_ofReal.measurable.comp hm1).mul
      (hm3.measurable.sub measurable_const)).add
      ((Complex.continuous_ofReal.measurable.comp hm2.measurable).mul
        (measurable_const.mul hm3.measurable)) |>.aestronglyMeasurable
  have hG'_memLp : MemLp G' 2 (volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2))) :=
    MemLp.of_bound hG'_meas (6 * Real.pi * |(m : ℝ)|) (ae_of_all _ hG'_bound)
  have hG_deriv_off : ∀ t ∉ ({-2 * δ, -δ, δ, 2 * δ} : Set ℝ), HasDerivAt G (G' t) t := fun t ht ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_trapProfile_off hδ₀ ht)).mul
      (by simpa [div_one] using (hasDerivAt_fourier 1 m t).sub_const (1 : ℂ))
  have hG_cont : Continuous G :=
    (Complex.continuous_ofReal.comp (continuous_const.max
      (continuous_const.min (continuous_const.sub (continuous_abs.div_const δ))))).mul
      (((fourier m).continuous.comp (AddCircle.continuous_mk' 1)).sub continuous_const)
  have hG_ac : AbsolutelyContinuousOnInterval G (-1 / 2) (1 / 2) :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hG_cont.continuousOn
      (Set.Finite.countable (by simp)) (fun t ht ↦ hG_deriv_off t ht.2)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 (hG'_memLp.integrable one_le_two))
  have hG_ae : ∀ᵐ t, t ∈ uIoc (-1 / 2 : ℝ) (1 / 2) → HasDerivAt G (G' t) t := by
    filter_upwards [compl_mem_ae_iff.mpr
      ((Set.toFinite ({-2 * δ, -δ, δ, 2 * δ} : Set ℝ)).measure_zero volume)] with t ht _
    exact hG_deriv_off t ht
  have hG_end : G (-1 / 2) = G (1 / 2) := by
    have hL := trapProfile_eq_zero_of_two_mul_le hδ₀ (by norm_num; linarith : 2 * δ ≤ |-1 / 2|)
    have hR := trapProfile_eq_zero_of_two_mul_le hδ₀ (by norm_num; linarith : 2 * δ ≤ |1 / 2|)
    rw [show G (-1 / 2) = 0 by dsimp [G]; rw [hL, Complex.ofReal_zero, zero_mul],
      show G (1 / 2) = 0 by dsimp [G]; rw [hR, Complex.ofReal_zero, zero_mul]]
  have hderiv_coeff (n : ℤ) : fourierCoeffOn hab G' n =
      (2 * Real.pi * Complex.I * n) * fourierCoeff g n := by
    rw [hcoeff_g n]
    have hfc := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints hab hG_ac hG_ae hG_end n
    rw [show ((1 / 2 : ℝ) - (-1 / 2 : ℝ) : ℂ) = 1 by push_cast; norm_num, div_one,
      smul_eq_mul] at hfc; exact hfc
  have hparseval := hasSum_sq_fourierCoeffOn hab hG'_memLp
  rw [show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, inv_one, one_smul] at hparseval
  have hint_sq_bound : ∫ t in (-1 / 2 : ℝ)..(1 / 2), ‖G' t‖ ^ 2 ≤
      4 * δ * (6 * Real.pi * |(m : ℝ)|) ^ 2 := by
    let ind : ℝ → ℝ :=
      Set.indicator (Icc (-2 * δ) (2 * δ)) fun _ : ℝ ↦ (6 * Real.pi * |(m : ℝ)|) ^ 2
    have hind_int : IntervalIntegrable ind volume (-1 / 2) (1 / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
        (intervalIntegrable_const.1.indicator measurableSet_Icc : IntegrableOn ind _ _)
    have hG'2_int : IntervalIntegrable (fun t : ℝ ↦ ‖G' t‖ ^ 2) volume (-1 / 2) (1 / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 <|
        IntegrableOn.of_bound measure_Ioc_lt_top (hG'_meas.norm.pow 2)
          ((6 * Real.pi * |(m : ℝ)|) ^ 2) (ae_of_all _ fun t ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _)
              (hG'_bound t) 2)
    have hmono : ∫ t in (-1 / 2 : ℝ)..(1 / 2), ‖G' t‖ ^ 2 ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2), ind t :=
      intervalIntegral.integral_mono_on hab.le hG'2_int hind_int fun t _ ↦ by
        dsimp only [ind]
        by_cases ht : t ∈ Icc (-2 * δ) (2 * δ)
        · rw [Set.indicator_of_mem ht]; exact pow_le_pow_left₀ (norm_nonneg _) (hG'_bound t) 2
        · rw [Set.indicator_of_notMem ht]
          have hgt : 2 * δ < |t| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht; rcases ht with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          simp [G', trapProfile_eq_zero_of_two_mul_le hδ₀ hgt.le,
            trapProfileDeriv_eq_zero_of_two_mul_lt hδ₀ hgt]
    have hinter : Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Icc (-2 * δ) (2 * δ) = Icc (-2 * δ) (2 * δ) :=
      Set.inter_eq_right.2 fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_of_le hab.le, setIntegral_indicator measurableSet_Icc, hinter,
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
  have htsum_sq_le : (∑' n : ℤ, ‖fourierCoeffOn hab G' n‖ ^ 2) ≤
      (12 * Real.pi * |(m : ℝ)| * Real.sqrt δ) ^ 2 := by
    rw [hparseval.tsum_eq]
    exact hint_sq_bound.trans_eq (by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hδ₀.le]; ring)
  have hinv_sum : Summable fun n : ℤ ↦ if n = 0 then (0 : ℝ) else
      (1 : ℝ) / (2 * Real.pi * |(n : ℝ)|) ^ 2 := by
    have hsum_inv : Summable fun n : ℤ ↦ (1 : ℝ) / ((n : ℝ) ^ 2) := by
      simpa using (Real.summable_one_div_int_pow (p := 2)).2 (by norm_num)
    refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
      (hsum_inv.mul_left (1 / (4 * Real.pi ^ 2)))
    by_cases hn : n = 0
    · subst hn; simp
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hn), mul_pow, mul_pow, sq_abs]; ring_nf; rfl
  have hsummable_g : Summable fun n : ℤ ↦ ‖fourierCoeff g n‖ := by
    have h1 : wienerTrapezoidMap δ ∈ wienerSubalgebra 1 :=
      (mem_wienerSubalgebra_iff _).2 (hasAbsSummableFourier_wienerTrapezoid hδ₀ hδ₁)
    have h2 : (fourier (T := 1) m - 1 : C(UnitAddCircle, ℂ)) ∈ wienerSubalgebra 1 :=
      sub_mem (fourier_mem_wienerSubalgebra m) (wienerSubalgebra 1).one_mem
    have heq : (⇑(wienerTrapezoidMap δ * (fourier (T := 1) m - 1)) : UnitAddCircle → ℂ) = g := by
      ext θ; simp [g]
    rw [← heq]
    exact (hasAbsSummableFourier_iff _).1 ((mem_wienerSubalgebra_iff _).1
      ((wienerSubalgebra 1).mul_mem h1 h2))
  have hfin_bound : ∀ s : Finset ℤ, (∑ n ∈ s, ‖fourierCoeff g n‖) ≤ 8 * δ +
      Real.sqrt (∑' n : ℤ, if n = 0 then (0 : ℝ) else
        (1 : ℝ) / (2 * Real.pi * |(n : ℝ)|) ^ 2) *
        (12 * Real.pi * |(m : ℝ)| * Real.sqrt δ) := fun s ↦ by
    let s0 : Finset ℤ := s.erase 0
    have hs_le : (∑ n ∈ s, ‖fourierCoeff g n‖) ≤
        ‖fourierCoeff g 0‖ + ∑ n ∈ s0, ‖fourierCoeff g n‖ := by
      by_cases h0 : (0 : ℤ) ∈ s
      · rw [← Finset.add_sum_erase s _ h0]
      · dsimp only [s0]; rw [Finset.erase_eq_of_notMem h0]
        linarith [norm_nonneg (fourierCoeff g 0)]
    have hterm_eq : ∀ n ∈ s0, ‖fourierCoeff g n‖ =
        (1 / (2 * Real.pi * |(n : ℝ)|)) * ‖fourierCoeffOn hab G' n‖ := fun n hn ↦ by
      have hne : n ≠ 0 := (Finset.mem_erase.1 hn).1
      have hden : 2 * Real.pi * |(n : ℝ)| ≠ 0 := by
        have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hne; positivity
      rw [hderiv_coeff n, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
        Complex.norm_intCast, mul_one]; field_simp [hden]
    have hcs : (∑ n ∈ s0, ‖fourierCoeff g n‖) ≤
        Real.sqrt (∑ n ∈ s0, (1 / (2 * Real.pi * |(n : ℝ)|)) ^ 2) *
          Real.sqrt (∑ n ∈ s0, ‖fourierCoeffOn hab G' n‖ ^ 2) := by
      rw [Finset.sum_congr rfl hterm_eq]; exact Real.sum_mul_le_sqrt_mul_sqrt s0 _ _
    have h1_le : (∑ n ∈ s0, (1 / (2 * Real.pi * |(n : ℝ)|)) ^ 2) ≤
        ∑' n : ℤ, if n = 0 then (0 : ℝ) else (1 : ℝ) / (2 * Real.pi * |(n : ℝ)|) ^ 2 := by
      have heq1 : (∑ n ∈ s0, (1 / (2 * Real.pi * |(n : ℝ)|)) ^ 2) =
          ∑ n ∈ s0, if n = 0 then (0 : ℝ) else (1 : ℝ) / (2 * Real.pi * |(n : ℝ)|) ^ 2 :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h (Finset.mem_erase.1 hn).1), one_div_pow]
      rw [heq1]; exact hinv_sum.sum_le_tsum s0 fun _ _ ↦ by split_ifs <;> positivity
    have hsqrt2 : Real.sqrt (∑ n ∈ s0, ‖fourierCoeffOn hab G' n‖ ^ 2) ≤
        12 * Real.pi * |(m : ℝ)| * Real.sqrt δ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 12 * Real.pi * |(m : ℝ)| * Real.sqrt δ)]
      exact Real.sqrt_le_sqrt
        ((hparseval.summable.sum_le_tsum s0 fun _ _ ↦ sq_nonneg _).trans htsum_sq_le)
    have hcs2 := hcs.trans (mul_le_mul (Real.sqrt_le_sqrt h1_le) hsqrt2 (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
    linarith [hzero_bound]
  rw [wienerNorm_def]; exact le_of_tendsto hsummable_g.hasSum (Eventually.of_forall hfin_bound)

theorem wienerNorm_trapezoid_translate_mul_fourier_sub_eq (δ : ℝ) (m : ℤ) (θ₀ : UnitAddCircle) :
    wienerNorm (fun θ ↦ wienerTrapezoid δ (θ - θ₀) * (fourier m θ - fourier m θ₀)) =
      wienerNorm (fun θ ↦ wienerTrapezoid δ θ * (fourier m θ - 1)) := by
  rw [wienerNorm_def, wienerNorm_def]
  refine tsum_congr fun n ↦ ?_
  have hcoeff : fourierCoeff (fun θ ↦ wienerTrapezoid δ (θ - θ₀) * (fourier m θ - fourier m θ₀)) n =
      (fourier m θ₀ * fourier (-n) θ₀) *
        fourierCoeff (fun θ ↦ wienerTrapezoid δ θ * (fourier m θ - 1)) n := by
    rw [fourierCoeff, fourierCoeff, ← integral_add_right_eq_self _ θ₀, ← smul_eq_mul,
      ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    have hfm : fourier m (θ + θ₀) - fourier m θ₀ = fourier m θ₀ * (fourier m θ - 1) := by
      rw [fourier_add_arg]; ring
    have hfn : fourier (-n) (θ + θ₀) = fourier (-n) θ₀ * fourier (-n) θ := by
      rw [fourier_add_arg]; ring
    simp only [smul_eq_mul, add_sub_cancel_right, hfm, hfn]; ring
  rw [hcoeff, norm_mul, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe,
    one_mul, one_mul]

/-- The Wiener norm of `wienerTrapezoid δ (θ - θ₀) * (fourier m θ - fourier m θ₀)` tends to `0`
as `δ → 0+`. -/
theorem tendsto_wienerNorm_trapezoid_mul_fourier_sub (m : ℤ) (θ₀ : UnitAddCircle) :
    Tendsto (fun δ ↦ wienerNorm
      (fun θ ↦ wienerTrapezoid δ (θ - θ₀) * (fourier m θ - fourier m θ₀))) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [wienerNorm_trapezoid_translate_mul_fourier_sub_eq]
  set C₀ : ℝ := Real.sqrt (∑' n : ℤ, if n = 0 then (0 : ℝ) else
    (1 : ℝ) / (2 * Real.pi * |(n : ℝ)|) ^ 2)
  have h1 : Tendsto (fun δ : ℝ ↦ 8 * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun δ : ℝ ↦ (8 : ℝ) * δ) (𝓝[>] 0) (𝓝 (8 * 0)))
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun δ : ℝ ↦ C₀ * (12 * Real.pi * |(m : ℝ)| * Real.sqrt δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul hsqrt)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ?_) ?_ (by simpa using h1.add h2)
  · rw [wienerNorm_def]; exact tsum_nonneg fun _ ↦ norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with δ hδ
    exact wienerNorm_trapezoid_mul_fourier_sub_le m hδ.1 hδ.2

end TentAndTrapezoid

section PartitionOfUnity

/-- Finite tent partition of unity on `UnitAddCircle` for `M ≥ 5`. -/
theorem sum_wienerTent_eq_one {M : ℕ} (hM : 5 ≤ M) (θ : UnitAddCircle) :
    (∑ k : Fin M, wienerTent (1 / (M : ℝ)) (θ - (((k : ℕ) : ℝ) / (M : ℝ) : UnitAddCircle))) =
      1 := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hδ_pos : (0 : ℝ) < 1 / (M : ℝ) := one_div_pos.2 hM_pos
  induction θ using QuotientAddGroup.induction_on with | _ r =>
  let t : ℝ := Int.fract r
  have ht0 : 0 ≤ t := Int.fract_nonneg r
  have ht1 : t < 1 := Int.fract_lt_one r
  have hr_eq : (r : UnitAddCircle) = (t : UnitAddCircle) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]; refine ⟨⌊r⌋, ?_⟩; dsimp [t]; rw [Int.fract]
    simp [zsmul_eq_mul]
  rw [hr_eq]
  let j : ℕ := ⌊(M : ℝ) * t⌋₊
  have hj_lt : j < M := by rw [Nat.floor_lt (mul_nonneg hM_pos.le ht0)]; nlinarith
  have hj_le : (j : ℝ) ≤ (M : ℝ) * t := Nat.floor_le (mul_nonneg hM_pos.le ht0)
  have hlt_j1 : (M : ℝ) * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  let j0 : Fin M := ⟨j, hj_lt⟩
  let j1 : Fin M := ⟨(j + 1) % M, Nat.mod_lt _ (by omega)⟩
  have hj01 : j0 ≠ j1 := fun heq ↦ by
    have hval : j = (j + 1) % M := congrArg Fin.val heq
    by_cases hjm : j + 1 < M
    · rw [Nat.mod_eq_of_lt hjm] at hval; omega
    · rw [show j + 1 = M by omega, Nat.mod_self] at hval; omega
  let pt (k : Fin M) : UnitAddCircle := (((k : ℕ) : ℝ) / (M : ℝ) : UnitAddCircle)
  have hzero (k : Fin M) (hk0 : k ≠ j0) (hk1 : k ≠ j1) :
      wienerTent (1 / (M : ℝ)) ((t : UnitAddCircle) - pt k) = 0 := by
    apply wienerTent_eq_zero_of_le_norm hδ_pos
    rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    by_contra! hlt; set m : ℤ := round (t - ((k : ℕ) : ℝ) / M)
    have hlt_m : |(M : ℝ) * t - ((k : ℕ) + (M : ℝ) * m)| < 1 := calc
      |(M : ℝ) * t - ((k : ℕ) + (M : ℝ) * m)|
          = |(M : ℝ) * (t - ((k : ℕ) : ℝ) / M - m)| := by congr 1; field_simp; ring
      _ = (M : ℝ) * |t - ((k : ℕ) : ℝ) / M - m| := by rw [abs_mul, abs_of_pos hM_pos]
      _ < (M : ℝ) * (1 / (M : ℝ)) := mul_lt_mul_of_pos_left hlt hM_pos
      _ = 1 := mul_one_div_cancel hM_ne
    have hkm_range : (k : ℤ) + (M : ℤ) * m = j ∨ (k : ℤ) + (M : ℤ) * m = (j : ℤ) + 1 := by
      have hZ1 : (j : ℤ) - 1 < (k : ℤ) + (M : ℤ) * m := by
        exact_mod_cast (by have := (abs_lt.1 hlt_m).2; push_cast; linarith :
          ((j : ℤ) : ℝ) - 1 < ((k : ℤ) + (M : ℤ) * m : ℤ))
      have hZ2 : (k : ℤ) + (M : ℤ) * m < (j : ℤ) + 2 := by
        exact_mod_cast (by have := (abs_lt.1 hlt_m).1; push_cast; linarith :
          ((k : ℤ) + (M : ℤ) * m : ℤ) < ((j : ℤ) : ℝ) + 2)
      omega
    have hk_lt : (k : ℤ) < M := by exact_mod_cast k.isLt
    have hk_nn : (0 : ℤ) ≤ k := by omega
    have hj_ltZ : (j : ℤ) < M := by exact_mod_cast hj_lt
    rcases hkm_range with hcase | hcase
    · have hm0 : m = 0 := by nlinarith
      rw [hm0, mul_zero, add_zero] at hcase; exact hk0 (Fin.ext (show (k : ℕ) = j by omega))
    · by_cases hjm : j + 1 < M
      · have hm0 : m = 0 := by nlinarith
        rw [hm0, mul_zero, add_zero] at hcase
        exact hk1 (Fin.ext (show (k : ℕ) = (j + 1) % M by rw [Nat.mod_eq_of_lt hjm]; omega))
      · have hjm_eq : j + 1 = M := by omega
        have hm1 : m = 1 := by nlinarith
        rw [hm1, mul_one] at hcase
        exact hk1 (Fin.ext (show (k : ℕ) = (j + 1) % M by rw [hjm_eq, Nat.mod_self]; omega))
  have hsum_pair : (∑ k : Fin M, wienerTent (1 / (M : ℝ)) ((t : UnitAddCircle) - pt k)) =
      wienerTent (1 / (M : ℝ)) ((t : UnitAddCircle) - pt j0) +
        wienerTent (1 / (M : ℝ)) ((t : UnitAddCircle) - pt j1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase (Finset.univ.erase j0) _
        (Finset.mem_erase.2 ⟨hj01.symm, Finset.mem_univ j1⟩),
      Finset.sum_eq_zero fun k hk ↦
        hzero k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1,
      add_zero]
  let u : ℝ := t - (j : ℝ) / M
  have hu0 : 0 ≤ u := by have := (div_le_iff₀ hM_pos).2 (by linarith : (j : ℝ) ≤ t * M); linarith
  have hu1 : u < 1 / (M : ℝ) := by
    have := (lt_div_iff₀ hM_pos).2 (by linarith : t * M < (j : ℝ) + 1)
    have heq : ((j : ℝ) + 1) / M - (j : ℝ) / M = 1 / M := by ring
    linarith
  have hMu : (M : ℝ) * u < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hM_pos).1 hu1
  have h1M : 1 / (M : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ M))
  have hval0 : wienerTent (1 / (M : ℝ)) ((t : UnitAddCircle) - pt j0) =
      ((1 - (M : ℝ) * u : ℝ) : ℂ) := by
    rw [← QuotientAddGroup.mk_sub, wienerTent_coe_of_abs_le _
      (show |u| ≤ 1 / 2 by rw [abs_of_nonneg hu0]; exact hu1.le.trans h1M)]
    rw [show |t - ((j0 : ℕ) : ℝ) / M| = |u| from rfl, abs_of_nonneg hu0, div_div_eq_mul_div,
      div_one, mul_comm u M, max_eq_right (by linarith)]
  have hval1 : wienerTent (1 / (M : ℝ)) ((t : UnitAddCircle) - pt j1) =
      (((M : ℝ) * u : ℝ) : ℂ) := by
    have hmk : (t : UnitAddCircle) - pt j1 = ((u - 1 / M : ℝ) : UnitAddCircle) := by
      dsimp only [pt]
      by_cases hjm : j + 1 < M
      · have hj1_val : (j1 : ℕ) = j + 1 := Nat.mod_eq_of_lt hjm
        rw [← QuotientAddGroup.mk_sub, hj1_val]; congr 1; push_cast; simp [u]; ring
      · have hjm_eq : j + 1 = M := by omega
        have hj1_val : (j1 : ℕ) = 0 := by simp [j1, hjm_eq]
        rw [hj1_val, Nat.cast_zero, zero_div, QuotientAddGroup.mk_zero, sub_zero,
          QuotientAddGroup.eq_iff_sub_mem]
        refine ⟨1, ?_⟩
        rw [show t - (u - 1 / M) = (j + 1 : ℝ) / M by simp [u]; ring,
          show (j : ℝ) + 1 = M by exact_mod_cast hjm_eq, div_self hM_ne]; simp
    rw [hmk, wienerTent_coe_of_abs_le _ (by rw [abs_of_nonpos (by linarith)]; linarith),
      abs_of_nonpos (by linarith), div_div_eq_mul_div, div_one,
      show 1 - -(u - 1 / M) * M = M * u by field_simp; ring,
      max_eq_right (mul_nonneg hM_pos.le hu0)]
  change (∑ k : Fin M, wienerTent (1 / (M : ℝ)) ((t : UnitAddCircle) - pt k)) = 1
  rw [hsum_pair, hval0, hval1]; push_cast; ring

end PartitionOfUnity

section BochnerPhillips

private theorem hasAbsSummableFourier_translate {f : UnitAddCircle → ℂ} (θ₀ : UnitAddCircle)
    (hf : HasAbsSummableFourier f) : HasAbsSummableFourier (fun θ ↦ f (θ - θ₀)) := by
  rw [hasAbsSummableFourier_iff] at hf ⊢
  refine hf.congr fun n ↦ ?_
  have h : fourierCoeff (fun θ ↦ f (θ - θ₀)) n = fourier (-n) θ₀ * fourierCoeff f n := by
    rw [fourierCoeff, fourierCoeff, ← integral_add_right_eq_self _ θ₀, ← smul_eq_mul,
      ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    have hfn : fourier (-n) (θ + θ₀) = fourier (-n) θ₀ * fourier (-n) θ := by
      rw [fourier_add_arg]; ring
    simp only [smul_eq_mul, add_sub_cancel_right, hfn]; ring
  rw [h, norm_mul, fourier_apply, Circle.norm_coe, one_mul]

private theorem wienerNorm_sub_one_le (m : ℤ) :
    wienerNorm (fun θ : UnitAddCircle ↦ fourier m θ - 1) ≤ 2 := by
  let a : AddLpOneAlgebra ℤ := AddLpOneAlgebra.single m 1 - AddLpOneAlgebra.single 0 1
  have hsyn : (fourierSynthesis 1 a : UnitAddCircle → ℂ) =
      fun θ : UnitAddCircle ↦ fourier m θ - 1 := by
    ext θ
    simp only [a, sub_eq_add_neg, fourierSynthesis_add, add_apply,
      show -AddLpOneAlgebra.single (0 : ℤ) (1 : ℂ) = (-1 : ℂ) • AddLpOneAlgebra.single 0 1 from
        (neg_one_smul ℂ _).symm,
      fourierSynthesis_smul, fourierSynthesis_single, smul_apply, smul_eq_mul,
      one_mul, fourier_zero, neg_mul]
  rw [← hsyn, wienerNorm_fourierSynthesis]
  exact (norm_sub_le _ _).trans (by norm_num)

private theorem wienerNorm_trapezoid_mul_fourier_sub_le_six {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / 4) (m : ℤ) :
    wienerNorm (fun θ ↦ wienerTrapezoid δ θ * (fourier m θ - 1)) ≤ 6 := by
  let g₁ : wienerSubalgebra 1 :=
    ⟨⟨wienerTrapezoid δ, continuous_wienerTrapezoid δ⟩,
      (mem_wienerSubalgebra_iff _).2 (hasAbsSummableFourier_wienerTrapezoid hδ₀ hδ₁)⟩
  let g₂ : wienerSubalgebra 1 :=
    ⟨fourier (T := 1) m - 1, sub_mem (fourier_mem_wienerSubalgebra m) (wienerSubalgebra 1).one_mem⟩
  let a₁ := (fourierSynthesisStarAlgEquiv 1).symm g₁
  let a₂ := (fourierSynthesisStarAlgEquiv 1).symm g₂
  have hsyn1 : (fourierSynthesis 1 a₁ : UnitAddCircle → ℂ) = wienerTrapezoid δ := by
    ext θ; rw [← coe_fourierSynthesisStarAlgEquiv_apply, StarAlgEquiv.apply_symm_apply]; rfl
  have hsyn2 : (fourierSynthesis 1 a₂ : UnitAddCircle → ℂ) = fun θ ↦ fourier m θ - 1 := by
    ext θ; rw [← coe_fourierSynthesisStarAlgEquiv_apply, StarAlgEquiv.apply_symm_apply]; rfl
  have hprod_syn : (fourierSynthesis 1 (a₁ * a₂) : UnitAddCircle → ℂ) =
      fun θ ↦ wienerTrapezoid δ θ * (fourier m θ - 1) := by
    ext θ; rw [fourierSynthesis_mul, mul_apply, hsyn1, hsyn2]
  rw [← hprod_syn, wienerNorm_fourierSynthesis]
  calc ‖a₁ * a₂‖ ≤ ‖a₁‖ * ‖a₂‖ := AddLpOneAlgebra.norm_mul_le a₁ a₂
    _ = wienerNorm (wienerTrapezoid δ) * wienerNorm (fun θ : UnitAddCircle ↦ fourier m θ - 1) := by
        rw [← wienerNorm_fourierSynthesis (T := 1) a₁, hsyn1,
          ← wienerNorm_fourierSynthesis (T := 1) a₂, hsyn2]
    _ ≤ 3 * 2 := mul_le_mul (wienerNorm_wienerTrapezoid_le hδ₀ hδ₁) (wienerNorm_sub_one_le m)
        (by rw [wienerNorm_def]; exact tsum_nonneg fun _ ↦ norm_nonneg _) (by norm_num)
    _ = 6 := by norm_num

private theorem convAct_trapezoid_norm_lt {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (a : ℤ → B) (ha : Summable fun m : ℤ ↦ ‖a m‖)
    {δ ε : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 4) (hε : 0 < ε) (s₀ : Finset ℤ)
    (htail_a : ∀ t : Finset ℤ, Disjoint t s₀ → (∑ m ∈ t, ‖a m‖) ≤ ε / 13)
    (hs₀_small : ∀ m ∈ s₀,
      wienerNorm (fun θ ↦ wienerTrapezoid δ θ * (fourier m θ - 1)) * ‖a m‖ <
        ε / (2 * (s₀.card + 1))) (θ₀ : UnitAddCircle) :
    let x : BanachAddLpOneAlgebra ℤ B :=
      BanachAddLpOneAlgebra.toConv ⟨a, memℓp_gen (by simpa using ha)⟩
    let trapMap : wienerSubalgebra 1 :=
      ⟨⟨fun θ ↦ wienerTrapezoid δ (θ - θ₀),
        (continuous_wienerTrapezoid δ).comp (continuous_id.sub continuous_const)⟩,
        (mem_wienerSubalgebra_iff _).2
          (hasAbsSummableFourier_translate θ₀ (hasAbsSummableFourier_wienerTrapezoid hδ₀ hδ₁))⟩
    let φ : AddLpOneAlgebra ℤ := (fourierSynthesisStarAlgEquiv 1).symm trapMap
    ‖BanachAddLpOneAlgebra.convAct φ
      (x - BanachAddLpOneAlgebra.single 0 (BanachAddLpOneAlgebra.banachFourierEval θ₀ x))‖ <
      ε := by
  intro x trapMap φ
  let Fθ₀ : B := BanachAddLpOneAlgebra.banachFourierEval θ₀ x
  have hx_sum : HasSum (fun m : ℤ ↦ BanachAddLpOneAlgebra.single m (a m)) x := by
    simpa [x] using BanachAddLpOneAlgebra.hasSum_single x
  let single0CLM : B →L[ℂ] BanachAddLpOneAlgebra ℤ B := LinearMap.mkContinuous
    { toFun := BanachAddLpOneAlgebra.single 0
      map_add' _ _ := by ext m; by_cases hm : m = 0 <;> simp [hm]
      map_smul' _ _ := by ext m; by_cases hm : m = 0 <;> simp [hm] } 1 fun b ↦ by simp
  have hF_sum : HasSum (fun m : ℤ ↦ fourier m θ₀ • a m) Fθ₀ := by
    dsimp only [Fθ₀]; rw [BanachAddLpOneAlgebra.banachFourierEval_apply]
    exact (Summable.of_norm (by simpa [norm_smul, fourier_apply] using ha)).hasSum
  have hact_sum : HasSum (fun m : ℤ ↦ BanachAddLpOneAlgebra.convAct φ
      (BanachAddLpOneAlgebra.single m (a m) -
        BanachAddLpOneAlgebra.single 0 (fourier m θ₀ • a m)))
      (BanachAddLpOneAlgebra.convAct φ (x - BanachAddLpOneAlgebra.single 0 Fθ₀)) := by
    simpa [single0CLM, BanachAddLpOneAlgebra.smul_single] using
      (hx_sum.sub (hF_sum.mapL single0CLM)).mapL (BanachAddLpOneAlgebra.convActCLM (B := B) φ)
  let termNorm (m : ℤ) : ℝ :=
    wienerNorm (fun θ ↦ wienerTrapezoid δ θ * (fourier m θ - 1)) * ‖a m‖
  have hterm_eq (m : ℤ) : ‖BanachAddLpOneAlgebra.convAct φ
      (BanachAddLpOneAlgebra.single m (a m) -
        BanachAddLpOneAlgebra.single 0 (fourier m θ₀ • a m))‖ = termNorm m := by
    let dφ : AddLpOneAlgebra ℤ :=
      φ * (AddLpOneAlgebra.single m 1 - AddLpOneAlgebra.single 0 (fourier m θ₀))
    have hnorm1 : ‖BanachAddLpOneAlgebra.convAct φ
        (BanachAddLpOneAlgebra.single m (a m) -
          BanachAddLpOneAlgebra.single 0 (fourier m θ₀ • a m))‖ = ‖dφ‖ * ‖a m‖ := by
      rw [← BanachAddLpOneAlgebra.tsum_norm_ofConv, ← AddLpOneAlgebra.tsum_norm_ofConv,
        ← tsum_mul_right]
      exact tsum_congr fun n ↦ by
        rw [BanachAddLpOneAlgebra.convAct_single_sub_single φ m θ₀ (a m) n, norm_smul]
    have hsyn_dφ : (fourierSynthesis 1 dφ : UnitAddCircle → ℂ) =
        fun θ ↦ wienerTrapezoid δ (θ - θ₀) * (fourier m θ - fourier m θ₀) := by
      ext θ
      have hφ_syn : fourierSynthesis 1 φ θ = wienerTrapezoid δ (θ - θ₀) := by
        rw [← coe_fourierSynthesisStarAlgEquiv_apply, StarAlgEquiv.apply_symm_apply]; rfl
      have hsub_syn : (fourierSynthesis 1 (AddLpOneAlgebra.single m (1 : ℂ) -
          AddLpOneAlgebra.single 0 (fourier m θ₀)) : UnitAddCircle → ℂ) θ =
          fourier m θ - fourier m θ₀ := by
        simp only [sub_eq_add_neg, fourierSynthesis_add, add_apply,
          show -AddLpOneAlgebra.single (0 : ℤ) (fourier m θ₀) =
            (-1 : ℂ) • AddLpOneAlgebra.single 0 (fourier m θ₀) from (neg_one_smul ℂ _).symm,
          fourierSynthesis_smul, fourierSynthesis_single, smul_apply, smul_eq_mul,
          one_mul, fourier_zero, mul_one, neg_mul]
      simp only [dφ, fourierSynthesis_mul, mul_apply, hφ_syn, hsub_syn]
    rw [hnorm1, ← wienerNorm_fourierSynthesis (T := 1) dφ, hsyn_dφ,
      wienerNorm_trapezoid_translate_mul_fourier_sub_eq]
  have hterm_le_six (m : ℤ) : termNorm m ≤ 6 * ‖a m‖ :=
    mul_le_mul_of_nonneg_right (wienerNorm_trapezoid_mul_fourier_sub_le_six hδ₀ hδ₁ m)
      (norm_nonneg _)
  have hterm_nn (m : ℤ) : 0 ≤ termNorm m :=
    mul_nonneg (by rw [wienerNorm_def]; exact tsum_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)
  have hterm_summable : Summable termNorm :=
    Summable.of_nonneg_of_le hterm_nn hterm_le_six (ha.mul_left 6)
  have hnorm_le_sum :
      ‖BanachAddLpOneAlgebra.convAct φ (x - BanachAddLpOneAlgebra.single 0 Fθ₀)‖ ≤
        ∑' m : ℤ, termNorm m := by
    rw [← hact_sum.tsum_eq]
    exact (norm_tsum_le_tsum_norm (hterm_summable.congr fun m ↦ (hterm_eq m).symm)).trans_eq
      (tsum_congr hterm_eq)
  have hfin_lt : (∑ m ∈ s₀, termNorm m) ≤ ε / 2 := by
    by_cases hcard : s₀.card = 0
    · rw [Finset.card_eq_zero.1 hcard, Finset.sum_empty]; positivity
    · refine (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 (Nat.pos_of_ne_zero hcard))
        hs₀_small).le.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (s₀.card : ℝ) * (ε / (2 * (s₀.card + 1)))
          ≤ (s₀.card + 1 : ℝ) * (ε / (2 * (s₀.card + 1))) := by gcongr; linarith
        _ = ε / 2 := by field_simp
  have hsum_bound : ∀ s : Finset ℤ, (∑ m ∈ s, termNorm m) ≤ 25 / 26 * ε := fun s ↦ by
    have hs_split : (∑ m ∈ s, termNorm m) =
        (∑ m ∈ s ∩ s₀, termNorm m) + ∑ m ∈ s \ s₀, termNorm m := by
      rw [← Finset.sum_union (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right),
        show (s ∩ s₀) ∪ (s \ s₀) = s by ext k; by_cases hk : k ∈ s₀ <;> simp]
    have h1 : (∑ m ∈ s ∩ s₀, termNorm m) ≤ ∑ m ∈ s₀, termNorm m :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ hterm_nn _
    have h2 : (∑ m ∈ s \ s₀, termNorm m) ≤ 6 * (ε / 13) := calc
      (∑ m ∈ s \ s₀, termNorm m) ≤ ∑ m ∈ s \ s₀, 6 * ‖a m‖ :=
        Finset.sum_le_sum fun m _ ↦ hterm_le_six m
      _ = 6 * ∑ m ∈ s \ s₀, ‖a m‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ 6 * (ε / 13) := by gcongr; exact htail_a (s \ s₀) disjoint_sdiff_self_left
    rw [hs_split]; linarith
  linarith [le_of_tendsto hterm_summable.hasSum (Eventually.of_forall hsum_bound)]

/-- **Bochner--Phillips invertibility theorem** for Banach-algebra-valued Wiener series
$A(\mathbb{T}, B)$: if $a \in \ell^1(\mathbb{Z}, B)$ and
$F(\theta) = \sum_{m \in \mathbb{Z}} e^{2\pi i m \theta} a_m$ is a unit in $B$ for every
$\theta \in \mathbb{R}$, then $F(\theta)^{-1}$ also admits an $\ell^1(\mathbb{Z}, B)$ Fourier
expansion. -/
theorem bochnerPhillips_inv {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (a : ℤ → B) (ha : Summable fun m : ℤ ↦ ‖a m‖)
    (hu : ∀ θ : ℝ, IsUnit (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • a m)) :
    ∃ b : ℤ → B, (Summable fun m : ℤ ↦ ‖b m‖) ∧
      ∀ θ : ℝ,
        (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • a m) *
          (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • b m) = 1 ∧
        (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • b m) *
          (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • a m) = 1 := by
  let x : BanachAddLpOneAlgebra ℤ B :=
    BanachAddLpOneAlgebra.toConv ⟨a, memℓp_gen (by simpa using ha)⟩
  let F : UnitAddCircle → B := fun θ ↦ BanachAddLpOneAlgebra.banachFourierEval θ x
  have hF_eval (θ : ℝ) :
      F (θ : UnitAddCircle) = ∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • a m := by
    change BanachAddLpOneAlgebra.banachFourierEval (θ : UnitAddCircle) x = _
    rw [BanachAddLpOneAlgebra.banachFourierEval_apply]; exact tsum_congr fun m ↦ by simp [x]
  have hu_circle : ∀ θ : UnitAddCircle, IsUnit (F θ) := fun θ ↦ by
    induction θ using QuotientAddGroup.induction_on with | _ r => rw [hF_eval r]; exact hu r
  have hinv_cont : Continuous fun θ : UnitAddCircle ↦ Ring.inverse (F θ) :=
    continuous_iff_continuousAt.2 fun θ ↦ by
      obtain ⟨u, hu_eq⟩ := hu_circle θ
      exact (hu_eq ▸ NormedRing.inverse_continuousAt u).comp
        (BanachAddLpOneAlgebra.continuous_banachFourierEval x).continuousAt
  obtain ⟨C, hC_pos, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ θ : UnitAddCircle, ‖Ring.inverse (F θ)‖ ≤ C := by
    obtain ⟨K, hK⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp hinv_cont).continuousOn
    exact ⟨max K 1, by positivity, fun θ ↦ (hK ⟨θ, Set.mem_univ θ, rfl⟩).trans (le_max_left _ _)⟩
  let ε : ℝ := (2 * C)⁻¹
  have hε_pos : 0 < ε := by positivity
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.1 ha.hasSum (ε / 13) (by positivity)
  have htail_a : ∀ t : Finset ℤ, Disjoint t s₀ → (∑ m ∈ t, ‖a m‖) ≤ ε / 13 := fun t hdisj ↦ by
    have hsum_union : (∑ m ∈ s₀, ‖a m‖) + ∑ m ∈ t, ‖a m‖ = ∑ m ∈ s₀ ∪ t, ‖a m‖ :=
      (Finset.sum_union hdisj.symm).symm
    have hle_tsum := ha.sum_le_tsum (s₀ ∪ t) fun _ _ ↦ norm_nonneg _
    have hdist := hs₀ s₀ le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (ha.sum_le_tsum s₀ fun _ _ ↦ norm_nonneg _)),
      neg_sub] at hdist; linarith
  have hall_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) (1 / 4) ∧
      ∀ m ∈ s₀, wienerNorm (fun θ ↦ wienerTrapezoid δ θ * (fourier m θ - 1)) * ‖a m‖ <
        ε / (2 * (s₀.card + 1)) :=
    Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num)) <| s₀.eventually_all.2 fun m _ ↦
      (tendsto_order.1 (by simpa [wienerNorm_trapezoid_translate_mul_fourier_sub_eq _ m 0] using
        (tendsto_wienerNorm_trapezoid_mul_fourier_sub m 0).mul_const ‖a m‖)).2 _ (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_mem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall_small
  let M : ℕ := max 5 (Nat.ceil (δ₀⁻¹) + 1)
  have hM5 : 5 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let δ : ℝ := 1 / (M : ℝ)
  have hδ_pos : 0 < δ := one_div_pos.2 hM_pos
  have hδ_lt_δ₀ : δ < δ₀ := by
    have h2 : (Nat.ceil (δ₀⁻¹) : ℝ) + 1 ≤ M := by
      exact_mod_cast le_max_right 5 (Nat.ceil (δ₀⁻¹) + 1)
    dsimp only [δ]; rw [one_div, inv_lt_comm₀ hM_pos hδ₀_pos]; linarith [Nat.le_ceil (δ₀⁻¹)]
  have hδ_spec := hδ₀_mem ⟨hδ_pos, hδ_lt_δ₀⟩
  have hδ_lt4 : δ < 1 / 4 := hδ_spec.1.2
  let trapMap (θ₀ : UnitAddCircle) : wienerSubalgebra 1 :=
    ⟨⟨fun θ ↦ wienerTrapezoid δ (θ - θ₀),
      (continuous_wienerTrapezoid δ).comp (continuous_id.sub continuous_const)⟩,
      (mem_wienerSubalgebra_iff _).2
        (hasAbsSummableFourier_translate θ₀ (hasAbsSummableFourier_wienerTrapezoid hδ_pos hδ_lt4))⟩
  let trapAlg (θ₀ : UnitAddCircle) : AddLpOneAlgebra ℤ :=
    (fourierSynthesisStarAlgEquiv 1).symm (trapMap θ₀)
  have hdiff_bound (θ₀ : UnitAddCircle) :=
    convAct_trapezoid_norm_lt a ha hδ_pos hδ_lt4 hε_pos s₀ htail_a hδ_spec.2 θ₀
  let θ_pt (k : Fin M) : UnitAddCircle := (((k : ℕ) : ℝ) / (M : ℝ) : UnitAddCircle)
  let U₀ (θ₀ : UnitAddCircle) : (BanachAddLpOneAlgebra ℤ B)ˣ :=
    { val := BanachAddLpOneAlgebra.single 0 (F θ₀)
      inv := BanachAddLpOneAlgebra.single 0 (Ring.inverse (F θ₀))
      val_inv := by obtain ⟨u, hu_eq⟩ := hu_circle θ₀; rw [BanachAddLpOneAlgebra.single_zero_mul,
        ← hu_eq, Ring.inverse_unit, Units.mul_inv, BanachAddLpOneAlgebra.one_def]
      inv_val := by obtain ⟨u, hu_eq⟩ := hu_circle θ₀; rw [BanachAddLpOneAlgebra.single_zero_mul,
        ← hu_eq, Ring.inverse_unit, Units.inv_mul, BanachAddLpOneAlgebra.one_def] }
  let t₀ (θ₀ : UnitAddCircle) : BanachAddLpOneAlgebra ℤ B :=
    BanachAddLpOneAlgebra.convAct (trapAlg θ₀) (x - BanachAddLpOneAlgebra.single 0 (F θ₀))
  have ht_lt (θ₀ : UnitAddCircle) :
      ‖-((U₀ θ₀)⁻¹ : (BanachAddLpOneAlgebra ℤ B)ˣ).val * t₀ θ₀‖ < 1 := by
    rw [neg_mul, norm_neg]
    have hinv_norm : ‖((U₀ θ₀)⁻¹ : (BanachAddLpOneAlgebra ℤ B)ˣ).val‖ ≤ C := by
      change ‖BanachAddLpOneAlgebra.single (0 : ℤ) (Ring.inverse (F θ₀))‖ ≤ C
      rw [BanachAddLpOneAlgebra.norm_single]; exact hC θ₀
    calc ‖((U₀ θ₀)⁻¹ : (BanachAddLpOneAlgebra ℤ B)ˣ).val * t₀ θ₀‖
        ≤ ‖((U₀ θ₀)⁻¹ : (BanachAddLpOneAlgebra ℤ B)ˣ).val‖ * ‖t₀ θ₀‖ := norm_mul_le _ _
      _ ≤ C * ‖t₀ θ₀‖ := mul_le_mul_of_nonneg_right hinv_norm (norm_nonneg _)
      _ < C * ε := mul_lt_mul_of_pos_left (hdiff_bound θ₀) hC_pos
      _ = 1 / 2 := by simp only [ε]; field_simp
      _ < 1 := by norm_num
  let W_unit (θ₀ : UnitAddCircle) : (BanachAddLpOneAlgebra ℤ B)ˣ :=
    U₀ θ₀ * Units.oneSub (-((U₀ θ₀)⁻¹ : (BanachAddLpOneAlgebra ℤ B)ˣ).val * t₀ θ₀) (ht_lt θ₀)
  have hL_inv (k : Fin M) {θ : UnitAddCircle} (hθ : ‖θ - θ_pt k‖ ≤ δ) :
      BanachAddLpOneAlgebra.banachFourierEval θ
          (↑(W_unit (θ_pt k))⁻¹ : BanachAddLpOneAlgebra ℤ B) * F θ = 1 ∧
        F θ * BanachAddLpOneAlgebra.banachFourierEval θ
          (↑(W_unit (θ_pt k))⁻¹ : BanachAddLpOneAlgebra ℤ B) = 1 := by
    have hW_val : (W_unit (θ_pt k) : BanachAddLpOneAlgebra ℤ B) =
        BanachAddLpOneAlgebra.single 0 (F (θ_pt k)) + t₀ (θ_pt k) := by
      dsimp only [W_unit]; rw [Units.val_mul, Units.val_oneSub, neg_mul, sub_neg_eq_add, mul_add,
        mul_one, ← mul_assoc, Units.mul_inv, one_mul]
    have hW_eval : BanachAddLpOneAlgebra.banachFourierEval θ
        (W_unit (θ_pt k) : BanachAddLpOneAlgebra ℤ B) = F θ := by
      rw [hW_val, map_add, BanachAddLpOneAlgebra.banachFourierEval_single, fourier_zero, one_smul,
        BanachAddLpOneAlgebra.banachFourierEval_convAct, show fourierSynthesis 1 (trapAlg (θ_pt k))
          θ = wienerTrapezoid δ (θ - θ_pt k) by
            rw [← coe_fourierSynthesisStarAlgEquiv_apply, StarAlgEquiv.apply_symm_apply]; rfl,
        wienerTrapezoid_eq_one_of_norm_le hδ_pos hθ, one_smul, map_sub,
        BanachAddLpOneAlgebra.banachFourierEval_single, fourier_zero, one_smul]
      exact add_sub_cancel _ _
    have h1 :=
      congrArg (BanachAddLpOneAlgebra.banachFourierEval (B := B) θ) (W_unit (θ_pt k)).inv_mul
    have h2 :=
      congrArg (BanachAddLpOneAlgebra.banachFourierEval (B := B) θ) (W_unit (θ_pt k)).mul_inv
    rw [map_mul, map_one, hW_eval] at h1 h2; exact ⟨h1, h2⟩
  let tentMap (k : Fin M) : wienerSubalgebra 1 :=
    ⟨⟨fun θ ↦ wienerTent δ (θ - θ_pt k),
      (continuous_wienerTent δ).comp (continuous_id.sub continuous_const)⟩,
      (mem_wienerSubalgebra_iff _).2 (hasAbsSummableFourier_translate (θ_pt k)
        (hasAbsSummableFourier_wienerTent hδ_pos (by linarith)))⟩
  let tentAlg (k : Fin M) : AddLpOneAlgebra ℤ := (fourierSynthesisStarAlgEquiv 1).symm (tentMap k)
  let y : BanachAddLpOneAlgebra ℤ B := ∑ k : Fin M,
    BanachAddLpOneAlgebra.convAct (tentAlg k) (↑(W_unit (θ_pt k))⁻¹ : BanachAddLpOneAlgebra ℤ B)
  refine ⟨y.ofConv, y.summable_norm_ofConv, fun θ ↦ ?_⟩
  have hG_eval : (∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * m * θ) • y.ofConv m) =
      BanachAddLpOneAlgebra.banachFourierEval (θ : UnitAddCircle) y := by
    rw [BanachAddLpOneAlgebra.banachFourierEval_apply]; exact tsum_congr fun m ↦ by simp
  rw [← hF_eval θ, hG_eval]
  set θc : UnitAddCircle := (θ : UnitAddCircle)
  have hy_eval : BanachAddLpOneAlgebra.banachFourierEval θc y =
      ∑ k : Fin M, wienerTent δ (θc - θ_pt k) •
        BanachAddLpOneAlgebra.banachFourierEval θc
          (↑(W_unit (θ_pt k))⁻¹ : BanachAddLpOneAlgebra ℤ B) := by
    simp only [y, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [BanachAddLpOneAlgebra.banachFourierEval_convAct,
      show fourierSynthesis 1 (tentAlg k) θc = wienerTent δ (θc - θ_pt k) by
        rw [← coe_fourierSynthesisStarAlgEquiv_apply, StarAlgEquiv.apply_symm_apply]; rfl]
  have hpart : (∑ k : Fin M, wienerTent δ (θc - θ_pt k)) = 1 := sum_wienerTent_eq_one hM5 θc
  constructor
  · rw [hy_eval, Finset.mul_sum]; calc
      (∑ k : Fin M, F θc * (wienerTent δ (θc - θ_pt k) • BanachAddLpOneAlgebra.banachFourierEval θc
          (↑(W_unit (θ_pt k))⁻¹ : BanachAddLpOneAlgebra ℤ B)))
        = ∑ k : Fin M, wienerTent δ (θc - θ_pt k) • (1 : B) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [mul_smul_comm]
              by_cases hnorm : ‖θc - θ_pt k‖ ≤ δ
              · rw [(hL_inv k hnorm).2]
              · rw [wienerTent_eq_zero_of_le_norm hδ_pos (lt_of_not_ge hnorm).le,
                  zero_smul, zero_smul]
      _ = (∑ k : Fin M, wienerTent δ (θc - θ_pt k)) • (1 : B) := (Finset.sum_smul ..).symm
      _ = 1 := by rw [hpart, one_smul]
  · rw [hy_eval, Finset.sum_mul]; calc
      (∑ k : Fin M, (wienerTent δ (θc - θ_pt k) • BanachAddLpOneAlgebra.banachFourierEval θc
          (↑(W_unit (θ_pt k))⁻¹ : BanachAddLpOneAlgebra ℤ B)) * F θc)
        = ∑ k : Fin M, wienerTent δ (θc - θ_pt k) • (1 : B) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [smul_mul_assoc]
              by_cases hnorm : ‖θc - θ_pt k‖ ≤ δ
              · rw [(hL_inv k hnorm).1]
              · rw [wienerTent_eq_zero_of_le_norm hδ_pos (lt_of_not_ge hnorm).le,
                  zero_smul, zero_smul]
      _ = (∑ k : Fin M, wienerTent δ (θc - θ_pt k)) • (1 : B) := (Finset.sum_smul ..).symm
      _ = 1 := by rw [hpart, one_smul]

end BochnerPhillips

end AddCircle
