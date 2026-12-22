/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.SelbergRatio

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trapezoid Mellin Kernel and Ideal-Sum Expansion for the Selberg Large Sieve

This module provides the analytic and algebraic building blocks for `SelbergLargeSieve`:

* `trapWeight` and `trapKernel`: piecewise-linear trapezoid weight and its Mellin-integrated
  kernel `H(x) = ∫ ψ(u) e^{-x / e^u} e^{-u} du`, with `H(x) ≥ (10 x)⁻¹` on `[e^{u₂}, e^{u₃}/2]`
  and `O(1 / (Rw τ²))` Fourier decay (`norm_fourier_trapWeight_le`).
* `sum_inv_sq_well_spaced`: `∑_{s ≠ r} (γ_r - γ_s)⁻² ≤ δ⁻²` for `2 δ`-well-spaced ordinates.
* `tsum_ideal_dvd_eq_normCoeff_mellin`: regrouping `∑_{𝔇 ∣ I}` into `normCoeff` Mellin sums.
* `norm_sq_rayClass_sum_le`: the `Modulus.one` positivity lift on the character diagonal.
-/

public noncomputable section

open Complex ComplexConjugate Filter IsDedekindDomain MeasureTheory Metric Set Topology
open scoped BigOperators nonZeroDivisors NumberField Real

attribute [local instance] Classical.propDecidable

namespace TauCeti.LFunctions

/-! ### 1. Trapezoid Weight and Mellin-Integrated Kernel -/

/-- Piecewise-linear trapezoid supported on `[u₁, u₄]` and equal to `1` on `[u₂, u₃]`. -/
def trapWeight (u₁ u₂ u₃ u₄ u : ℝ) : ℝ :=
  if u ≤ u₁ then 0
  else if u ≤ u₂ then (u - u₁) / (u₂ - u₁)
  else if u ≤ u₃ then 1
  else if u ≤ u₄ then (u₄ - u) / (u₄ - u₃)
  else 0

theorem trapWeight_def (u₁ u₂ u₃ u₄ u : ℝ) :
    trapWeight u₁ u₂ u₃ u₄ u =
      if u ≤ u₁ then 0
      else if u ≤ u₂ then (u - u₁) / (u₂ - u₁)
      else if u ≤ u₃ then 1
      else if u ≤ u₄ then (u₄ - u) / (u₄ - u₃)
      else 0 := (rfl)

theorem trapWeight_nonneg {u₁ u₂ u₃ u₄ : ℝ} (h12 : u₁ < u₂)
    (h34 : u₃ < u₄) (u : ℝ) : 0 ≤ trapWeight u₁ u₂ u₃ u₄ u := by
  rw [trapWeight_def]
  split_ifs with h1 h2 h3 h4
  · exact le_rfl
  · exact div_nonneg (by linarith) (by linarith)
  · exact zero_le_one
  · exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

theorem trapWeight_le_one {u₁ u₂ u₃ u₄ : ℝ} (h12 : u₁ < u₂)
    (h34 : u₃ < u₄) (u : ℝ) : trapWeight u₁ u₂ u₃ u₄ u ≤ 1 := by
  rw [trapWeight_def]
  split_ifs with h1 h2 h3 h4
  · exact zero_le_one
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · exact le_rfl
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · exact zero_le_one

theorem trapWeight_eq_one_of_mem {u₁ u₂ u₃ u₄ u : ℝ} (h12 : u₁ < u₂)
    (hlo : u₂ < u) (hhi : u ≤ u₃) : trapWeight u₁ u₂ u₃ u₄ u = 1 := by
  rw [trapWeight_def, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hhi]

theorem continuous_trapWeight {u₁ u₂ u₃ u₄ : ℝ} (h12 : u₁ < u₂) (h23 : u₂ ≤ u₃)
    (h34 : u₃ < u₄) : Continuous (trapWeight u₁ u₂ u₃ u₄) := by
  have heq : trapWeight u₁ u₂ u₃ u₄ = fun u ↦
      max 0 (min 1 (min ((u - u₁) / (u₂ - u₁)) ((u₄ - u) / (u₄ - u₃)))) := by
    ext u; rw [trapWeight_def]
    have hd1 : 0 < u₂ - u₁ := by linarith
    have hd2 : 0 < u₄ - u₃ := by linarith
    split_ifs with h1 h2 h3 h4
    · have ha : (u - u₁) / (u₂ - u₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd1.le
      have hb : min ((u - u₁) / (u₂ - u₁)) ((u₄ - u) / (u₄ - u₃)) ≤ 0 := (min_le_left _ _).trans ha
      have hc : min 1 (min ((u - u₁) / (u₂ - u₁)) ((u₄ - u) / (u₄ - u₃))) ≤ 0 :=
        (min_le_right _ _).trans hb
      rw [max_eq_left hc]
    · have ha : 0 ≤ (u - u₁) / (u₂ - u₁) := div_nonneg (by linarith) hd1.le
      have ha1 : (u - u₁) / (u₂ - u₁) ≤ 1 := (div_le_one hd1).mpr (by linarith)
      have hb1 : 1 ≤ (u₄ - u) / (u₄ - u₃) := (one_le_div hd2).mpr (by linarith)
      rw [min_eq_left (ha1.trans hb1), min_eq_right ha1, max_eq_right ha]
    · have ha1 : 1 ≤ (u - u₁) / (u₂ - u₁) := (one_le_div hd1).mpr (by linarith)
      have hb1 : 1 ≤ (u₄ - u) / (u₄ - u₃) := (one_le_div hd2).mpr (by linarith)
      rw [min_eq_left (le_min ha1 hb1), max_eq_right zero_le_one]
    · have hb : 0 ≤ (u₄ - u) / (u₄ - u₃) := div_nonneg (by linarith) hd2.le
      have hb1 : (u₄ - u) / (u₄ - u₃) ≤ 1 := (div_le_one hd2).mpr (by linarith)
      have ha1 : 1 ≤ (u - u₁) / (u₂ - u₁) := (one_le_div hd1).mpr (by linarith)
      rw [min_eq_right (hb1.trans ha1), min_eq_right hb1, max_eq_right hb]
    · have hb : (u₄ - u) / (u₄ - u₃) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le
      have hc : min 1 (min ((u - u₁) / (u₂ - u₁)) ((u₄ - u) / (u₄ - u₃))) ≤ 0 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans hb)
      rw [max_eq_left hc]
  rw [heq]
  exact continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const _).min
      ((continuous_const.sub continuous_id).div_const _)))

private lemma intervalIntegral_affine_mul_cexp {a b c d τ : ℝ} (hτ : τ ≠ 0) :
    (∫ u in a..b, (((c * u + d : ℝ) : ℂ)) * Complex.exp (-(τ : ℂ) * I * (u : ℂ))) =
      (((c * b + d : ℝ) : ℂ) * Complex.exp (-(τ : ℂ) * I * (b : ℂ)) / (-(τ : ℂ) * I) -
        ((c : ℂ) * Complex.exp (-(τ : ℂ) * I * (b : ℂ)) / (-(τ : ℂ) * I) ^ 2)) -
      (((c * a + d : ℝ) : ℂ) * Complex.exp (-(τ : ℂ) * I * (a : ℂ)) / (-(τ : ℂ) * I) -
        ((c : ℂ) * Complex.exp (-(τ : ℂ) * I * (a : ℂ)) / (-(τ : ℂ) * I) ^ 2)) := by
  set α : ℂ := -(τ : ℂ) * I
  have hα : α ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hτ)) Complex.I_ne_zero
  let F : ℝ → ℂ := fun u ↦
    ((c : ℂ) * (u : ℂ) + (d : ℂ)) * Complex.exp (α * (u : ℂ)) / α -
      (c : ℂ) * Complex.exp (α * (u : ℂ)) / α ^ 2
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt F ((((c * u + d : ℝ) : ℂ)) * Complex.exp (α * (u : ℂ))) u := by
    intro u _
    have hu : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ (c : ℂ) * (t : ℂ) + (d : ℂ)) (c : ℂ) u := by
      simpa using (hu.const_mul (c : ℂ)).add_const (d : ℂ)
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (u : ℂ)) * α) u := by
      simpa using (hu.const_mul α).cexp
    have hd := ((hlin.mul hexp).div_const α).sub ((hexp.const_mul (c : ℂ)).div_const (α ^ 2))
    convert hd using 1
    push_cast; field_simp [hα]; ring
  have hcont : Continuous (fun u : ℝ ↦ (((c * u + d : ℝ) : ℂ)) * Complex.exp (α * (u : ℂ))) :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  dsimp only [F]; push_cast; rfl

theorem norm_fourier_trapWeight_le {u₁ u₂ u₃ u₄ : ℝ} (h12 : u₁ < u₂) (h23 : u₂ ≤ u₃)
    (h34 : u₃ < u₄) (hR : u₄ - u₃ = u₂ - u₁) (τ : ℝ) :
    (τ = 0 → ‖∫ u in u₁..u₄, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
        Complex.exp (-(τ : ℂ) * I * (u : ℂ))‖ ≤ u₄ - u₁) ∧
    (τ ≠ 0 → ‖∫ u in u₁..u₄, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
        Complex.exp (-(τ : ℂ) * I * (u : ℂ))‖ ≤ 4 / ((u₂ - u₁) * τ ^ 2)) := by
  have hcont : Continuous (fun u : ℝ ↦ (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
      Complex.exp (-(τ : ℂ) * I * (u : ℂ))) :=
    (Complex.continuous_ofReal.comp (continuous_trapWeight h12 h23 h34)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  constructor
  · intro hτ; subst hτ
    have hle : ∀ u ∈ Ioc u₁ u₄, ‖(trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
        Complex.exp (-((0 : ℝ) : ℂ) * I * (u : ℂ))‖ ≤ 1 := fun u _ ↦ by
      rw [Complex.ofReal_zero, neg_zero, zero_mul, zero_mul, Complex.exp_zero, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (trapWeight_nonneg h12 h34 u)]
      exact trapWeight_le_one h12 h34 u
    calc ‖∫ u in u₁..u₄, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
            Complex.exp (-((0 : ℝ) : ℂ) * I * (u : ℂ))‖
        ≤ 1 * |u₄ - u₁| := intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu ↦ by
            rw [Set.uIoc_of_le (by linarith)] at hu; exact hle u hu)
      _ = u₄ - u₁ := by rw [one_mul, abs_of_nonneg (by linarith)]
  · intro hτ
    set Rw : ℝ := u₂ - u₁
    have hRw : 0 < Rw := by dsimp only [Rw]; linarith
    have hsplit : (∫ u in u₁..u₄, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
          Complex.exp (-(τ : ℂ) * I * (u : ℂ))) =
        (∫ u in u₁..u₂, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
          Complex.exp (-(τ : ℂ) * I * (u : ℂ))) +
        (∫ u in u₂..u₃, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
          Complex.exp (-(τ : ℂ) * I * (u : ℂ))) +
        (∫ u in u₃..u₄, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
          Complex.exp (-(τ : ℂ) * I * (u : ℂ))) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable u₁ u₂) (hcont.intervalIntegrable u₂ u₃),
        intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable u₁ u₃) (hcont.intervalIntegrable u₃ u₄)]
    have hI1 : (∫ u in u₁..u₂, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
          Complex.exp (-(τ : ℂ) * I * (u : ℂ))) =
        ∫ u in u₁..u₂, (((Rw⁻¹ * u + (-u₁ * Rw⁻¹) : ℝ) : ℂ)) *
          Complex.exp (-(τ : ℂ) * I * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le h12.le] at hu
      have htw : trapWeight u₁ u₂ u₃ u₄ u = Rw⁻¹ * u + -u₁ * Rw⁻¹ := by
        rw [trapWeight_def]
        by_cases hle1 : u ≤ u₁
        · have heq : u = u₁ := le_antisymm hle1 hu.1
          rw [ite_eq_left hle1, heq]; ring
        · rw [ite_eq_right hle1, ite_eq_left hu.2]; dsimp only [Rw]; ring
      rw [htw]
    have hI2 : (∫ u in u₂..u₃, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
          Complex.exp (-(τ : ℂ) * I * (u : ℂ))) =
        ∫ u in u₂..u₃, (((0 * u + 1 : ℝ) : ℂ)) *
          Complex.exp (-(τ : ℂ) * I * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le h23] at hu
      have htw : trapWeight u₁ u₂ u₃ u₄ u = 1 := by
        rw [trapWeight_def, ite_eq_right (by linarith [hu.1])]
        by_cases hle2 : u ≤ u₂
        · have heq : u = u₂ := le_antisymm hle2 hu.1
          rw [ite_eq_left hle2, heq, div_self (by linarith)]
        · rw [ite_eq_right hle2, ite_eq_left hu.2]
      rw [htw]; simp
    have hI3 : (∫ u in u₃..u₄, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
          Complex.exp (-(τ : ℂ) * I * (u : ℂ))) =
        ∫ u in u₃..u₄, ((((-Rw⁻¹) * u + u₄ * Rw⁻¹ : ℝ) : ℂ)) *
          Complex.exp (-(τ : ℂ) * I * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le h34.le] at hu
      have hRw_eq : Rw = u₄ - u₃ := by dsimp only [Rw]; linarith
      have htw : trapWeight u₁ u₂ u₃ u₄ u = (-Rw⁻¹) * u + u₄ * Rw⁻¹ := by
        rw [trapWeight_def, ite_eq_right (by linarith [hu.1])]
        by_cases hle2 : u ≤ u₂
        · have heq : u = u₃ := le_antisymm (hle2.trans h23) hu.1
          have heq2 : u₂ = u₃ := le_antisymm h23 (hu.1.trans hle2)
          rw [ite_eq_left hle2, heq, ← heq2, div_self (by linarith), heq2, hRw_eq]
          field_simp [(by linarith : u₄ - u₃ ≠ 0)]; ring
        · rw [ite_eq_right hle2]
          by_cases hle3 : u ≤ u₃
          · have heq : u = u₃ := le_antisymm hle3 hu.1
            rw [ite_eq_left hle3, heq, hRw_eq]
            field_simp [(by linarith : u₄ - u₃ ≠ 0)]; ring
          · rw [ite_eq_right hle3, ite_eq_left hu.2, hR]; dsimp only [Rw]; ring
      rw [htw]
    rw [hsplit, hI1, hI2, hI3,
      intervalIntegral_affine_mul_cexp hτ,
      intervalIntegral_affine_mul_cexp hτ,
      intervalIntegral_affine_mul_cexp hτ]
    have hc1 : Rw⁻¹ * u₂ + -u₁ * Rw⁻¹ = 1 := by dsimp only [Rw]; field_simp [hRw.ne']; ring
    have hc2 : Rw⁻¹ * u₁ + -u₁ * Rw⁻¹ = 0 := by ring
    have hc3 : (-Rw⁻¹) * u₄ + u₄ * Rw⁻¹ = 0 := by ring
    have hc4 : (-Rw⁻¹) * u₃ + u₄ * Rw⁻¹ = 1 := by
      rw [show (-Rw⁻¹) * u₃ + u₄ * Rw⁻¹ = (u₄ - u₃) / Rw by ring, hR]
      exact div_self hRw.ne'
    have hsq : (-(τ : ℂ) * I) ^ 2 = -((τ ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, Complex.I_sq]; ring
    simp only [hc1, hc2, hc3, hc4, zero_mul, zero_add, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.ofReal_neg, Complex.ofReal_inv, zero_div, one_mul, hsq]
    have hsimp :
        (Complex.exp (-(τ : ℂ) * I * ↑u₂) / (-(τ : ℂ) * I) -
            (Rw : ℂ)⁻¹ * Complex.exp (-(τ : ℂ) * I * ↑u₂) / -↑(τ ^ 2)) -
          (0 - (Rw : ℂ)⁻¹ * Complex.exp (-(τ : ℂ) * I * ↑u₁) / -↑(τ ^ 2)) +
        (Complex.exp (-(τ : ℂ) * I * ↑u₃) / (-(τ : ℂ) * I) - 0 -
          (Complex.exp (-(τ : ℂ) * I * ↑u₂) / (-(τ : ℂ) * I) - 0)) +
        ((0 - -(Rw : ℂ)⁻¹ * Complex.exp (-(τ : ℂ) * I * ↑u₄) / -↑(τ ^ 2)) -
          (Complex.exp (-(τ : ℂ) * I * ↑u₃) / (-(τ : ℂ) * I) -
            -(Rw : ℂ)⁻¹ * Complex.exp (-(τ : ℂ) * I * ↑u₃) / -↑(τ ^ 2))) =
        ((Complex.exp (-(τ : ℂ) * I * ↑u₂) - Complex.exp (-(τ : ℂ) * I * ↑u₁)) -
          (Complex.exp (-(τ : ℂ) * I * ↑u₄) - Complex.exp (-(τ : ℂ) * I * ↑u₃))) /
          ((Rw * τ ^ 2 : ℝ) : ℂ) := by
      have hα : -(τ : ℂ) * I ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hτ)) Complex.I_ne_zero
      have hRwC : (Rw : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRw.ne'
      have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
      have hτ2 : (τ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hτC
      rw [Complex.ofReal_mul, Complex.ofReal_pow]
      field_simp [hRwC, hτC, hτ2, hα]; ring
    rw [hsimp, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnorm_e (v : ℝ) : ‖Complex.exp (-(τ : ℂ) * I * (v : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    calc ‖(Complex.exp (-(τ : ℂ) * I * ↑u₂) - Complex.exp (-(τ : ℂ) * I * ↑u₁)) -
            (Complex.exp (-(τ : ℂ) * I * ↑u₄) - Complex.exp (-(τ : ℂ) * I * ↑u₃))‖
        ≤ ‖Complex.exp (-(τ : ℂ) * I * ↑u₂) - Complex.exp (-(τ : ℂ) * I * ↑u₁)‖ +
            ‖Complex.exp (-(τ : ℂ) * I * ↑u₄) - Complex.exp (-(τ : ℂ) * I * ↑u₃)‖ :=
          norm_sub_le _ _
      _ ≤ (‖Complex.exp (-(τ : ℂ) * I * ↑u₂)‖ + ‖Complex.exp (-(τ : ℂ) * I * ↑u₁)‖) +
            (‖Complex.exp (-(τ : ℂ) * I * ↑u₄)‖ + ‖Complex.exp (-(τ : ℂ) * I * ↑u₃)‖) :=
          add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ = 4 := by rw [hnorm_e, hnorm_e, hnorm_e, hnorm_e]; norm_num

/-- Mellin-integrated trapezoid kernel `H(x) = ∫ ψ(u) e^{-x / e^u} e^{-u} du`. -/
def trapKernel (u₁ u₂ u₃ u₄ x : ℝ) : ℝ :=
  ∫ u in u₁..u₄, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-x * Real.exp (-u)) * Real.exp (-u)

theorem trapKernel_def (u₁ u₂ u₃ u₄ x : ℝ) :
    trapKernel u₁ u₂ u₃ u₄ x =
      ∫ u in u₁..u₄, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-x * Real.exp (-u)) * Real.exp (-u) :=
  (rfl)

theorem trapKernel_nonneg {u₁ u₂ u₃ u₄ : ℝ} (h12 : u₁ < u₂) (h23 : u₂ ≤ u₃)
    (h34 : u₃ < u₄) (x : ℝ) : 0 ≤ trapKernel u₁ u₂ u₃ u₄ x := by
  rw [trapKernel_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun u _ ↦
    mul_nonneg (mul_nonneg (trapWeight_nonneg h12 h34 u) (Real.exp_pos _).le)
      (Real.exp_pos _).le

theorem trapKernel_ge_inv_ten {u₁ u₂ u₃ u₄ x : ℝ} (h12 : u₁ < u₂) (h34 : u₃ < u₄)
    (hx : 0 < x) (hlo : u₂ ≤ Real.log x) (hhi : Real.log x + Real.log 2 ≤ u₃) :
    (10 * x)⁻¹ ≤ trapKernel u₁ u₂ u₃ u₄ x := by
  have h23 : u₂ ≤ u₃ := by linarith [Real.log_pos one_lt_two]
  rw [trapKernel_def]
  set a : ℝ := Real.log x
  set b : ℝ := Real.log x + Real.log 2
  have hab : a ≤ b := by dsimp only [a, b]; linarith [Real.log_pos one_lt_two]
  have hcont : Continuous (fun u : ℝ ↦
      trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-x * Real.exp (-u)) * Real.exp (-u)) :=
    ((continuous_trapWeight h12 h23 h34).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)))).mul
      (Real.continuous_exp.comp continuous_neg)
  have hsplit1 : (∫ u in u₁..u₄, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-x * Real.exp (-u)) *
      Real.exp (-u)) =
      (∫ u in u₁..a, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-x * Real.exp (-u)) * Real.exp (-u)) +
      (∫ u in a..b, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-x * Real.exp (-u)) * Real.exp (-u)) +
      (∫ u in b..u₄, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-x * Real.exp (-u)) * Real.exp (-u)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable u₁ a) (hcont.intervalIntegrable a b),
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable u₁ b) (hcont.intervalIntegrable b u₄)]
  have hnn1 : 0 ≤ ∫ u in u₁..a, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-x * Real.exp (-u)) *
      Real.exp (-u) :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ ↦
      mul_nonneg (mul_nonneg (trapWeight_nonneg h12 h34 u) (Real.exp_pos _).le)
        (Real.exp_pos _).le
  have hnn3 : 0 ≤ ∫ u in b..u₄, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-x * Real.exp (-u)) *
      Real.exp (-u) :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ ↦
      mul_nonneg (mul_nonneg (trapWeight_nonneg h12 h34 u) (Real.exp_pos _).le)
        (Real.exp_pos _).le
  have hmid : Real.log 2 * (Real.exp (-1) * (2 * x)⁻¹) ≤
      ∫ u in a..b, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-x * Real.exp (-u)) * Real.exp (-u) := by
    have hconst : Real.log 2 * (Real.exp (-1) * (2 * x)⁻¹) =
        ∫ _ in a..b, Real.exp (-1) * (2 * x)⁻¹ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [a, b]; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const) (hcont.intervalIntegrable a b) fun u hu ↦ ?_
    have htw1 : trapWeight u₁ u₂ u₃ u₄ u = 1 := by
      rw [trapWeight_def]
      by_cases h1 : u ≤ u₁
      · exfalso; linarith [hu.1]
      · rw [ite_eq_right h1]
        by_cases h2 : u ≤ u₂
        · have heq : u = u₂ := le_antisymm h2 (hlo.trans hu.1)
          rw [ite_eq_left h2, heq, div_self (by linarith)]
        · rw [ite_eq_right h2, ite_eq_left (hu.2.trans hhi)]
    rw [htw1, one_mul]
    have h1 : Real.exp (-1) ≤ Real.exp (-x * Real.exp (-u)) := by
      refine Real.exp_le_exp.mpr ?_
      have hu_ge : x ≤ Real.exp u := by
        rw [← Real.exp_log hx]; exact Real.exp_le_exp.mpr hu.1
      rw [Real.exp_neg]
      have hdiv : x * (Real.exp u)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (Real.exp_pos u)]; exact hu_ge
      linarith
    have h2 : (2 * x)⁻¹ ≤ Real.exp (-u) := by
      rw [Real.exp_neg, inv_le_inv₀ (by positivity) (Real.exp_pos u)]
      have hle_exp : Real.exp u ≤ Real.exp b := Real.exp_le_exp.mpr hu.2
      have hbe : Real.exp b = 2 * x := by
        dsimp only [b]; rw [Real.exp_add, Real.exp_log hx, Real.exp_log zero_lt_two]; ring
      linarith
    exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  have hnum : (10 * x)⁻¹ ≤ Real.log 2 * (Real.exp (-1) * (2 * x)⁻¹) := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have heinv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith
    have hc : (1 / 5 : ℝ) ≤ Real.log 2 * Real.exp (-1) := by nlinarith
    have hrew : (10 * x)⁻¹ = (1 / 5 : ℝ) * (2 * x)⁻¹ := by field_simp [hx.ne']; norm_num
    rw [hrew, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  linarith

/-! ### 2. Well-Spaced Inverse-Square Sum and Ideal Regrouping -/

theorem sum_inv_sq_well_spaced {ι : Type*} (S : Finset ι) (γ : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsp : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → 2 * δ ≤ |γ r - γ s|) (r : ι) (hr : r ∈ S) :
    ∑ s ∈ S.erase r, ((γ r - γ s) ^ 2)⁻¹ ≤ 1 / δ ^ 2 := by
  classical
  let bin : ι → ℕ := fun s ↦ ⌊|γ r - γ s| / (2 * δ)⌋₊
  have hbin_pos : ∀ s ∈ S.erase r, 1 ≤ bin s := fun s hs ↦ by
    have hne : r ≠ s := (Finset.ne_of_mem_erase hs).symm
    have hge := hsp r hr s (Finset.mem_of_mem_erase hs) hne
    exact Nat.le_floor (by exact_mod_cast (one_le_div (by positivity)).mpr hge)
  have hbin_card : ∀ k : ℕ, ((S.erase r).filter (fun s ↦ bin s = k)).card ≤ 2 := by
    intro k
    let posS := ((S.erase r).filter (fun s ↦ bin s = k)).filter (fun s ↦ γ r ≤ γ s)
    let negS := ((S.erase r).filter (fun s ↦ bin s = k)).filter (fun s ↦ ¬ γ r ≤ γ s)
    have hpos1 : posS.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun s₁ h1 s₂ h2 ↦ ?_
      by_contra hne
      have hs1 := Finset.mem_filter.mp h1; have hs2 := Finset.mem_filter.mp h2
      have hb1 := (Finset.mem_filter.mp hs1.1).2; have hb2 := (Finset.mem_filter.mp hs2.1).2
      have hm1 := Finset.mem_of_mem_erase (Finset.mem_filter.mp hs1.1).1
      have hm2 := Finset.mem_of_mem_erase (Finset.mem_filter.mp hs2.1).1
      have hlt1 : |γ r - γ s₁| / (2 * δ) < (k : ℝ) + 1 :=
        hb1 ▸ Nat.lt_floor_add_one (|γ r - γ s₁| / (2 * δ))
      have hge1 : (k : ℝ) ≤ |γ r - γ s₁| / (2 * δ) :=
        hb1 ▸ Nat.floor_le (div_nonneg (abs_nonneg _) (by positivity))
      have hlt2 : |γ r - γ s₂| / (2 * δ) < (k : ℝ) + 1 :=
        hb2 ▸ Nat.lt_floor_add_one (|γ r - γ s₂| / (2 * δ))
      have hge2 : (k : ℝ) ≤ |γ r - γ s₂| / (2 * δ) :=
        hb2 ▸ Nat.floor_le (div_nonneg (abs_nonneg _) (by positivity))
      have ha1 : |γ r - γ s₁| = γ s₁ - γ r := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hs1.2])]
      have ha2 : |γ r - γ s₂| = γ s₂ - γ r := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hs2.2])]
      have hdiff := hsp s₁ hm1 s₂ hm2 hne
      rw [div_lt_iff₀ (by positivity)] at hlt1 hlt2
      rw [le_div_iff₀ (by positivity)] at hge1 hge2
      rw [ha1] at hlt1 hge1; rw [ha2] at hlt2 hge2
      rcases abs_cases (γ s₁ - γ s₂) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
    have hneg1 : negS.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun s₁ h1 s₂ h2 ↦ ?_
      by_contra hne
      have hs1 := Finset.mem_filter.mp h1; have hs2 := Finset.mem_filter.mp h2
      have hb1 := (Finset.mem_filter.mp hs1.1).2; have hb2 := (Finset.mem_filter.mp hs2.1).2
      have hm1 := Finset.mem_of_mem_erase (Finset.mem_filter.mp hs1.1).1
      have hm2 := Finset.mem_of_mem_erase (Finset.mem_filter.mp hs2.1).1
      have hlt1 : |γ r - γ s₁| / (2 * δ) < (k : ℝ) + 1 :=
        hb1 ▸ Nat.lt_floor_add_one (|γ r - γ s₁| / (2 * δ))
      have hge1 : (k : ℝ) ≤ |γ r - γ s₁| / (2 * δ) :=
        hb1 ▸ Nat.floor_le (div_nonneg (abs_nonneg _) (by positivity))
      have hlt2 : |γ r - γ s₂| / (2 * δ) < (k : ℝ) + 1 :=
        hb2 ▸ Nat.lt_floor_add_one (|γ r - γ s₂| / (2 * δ))
      have hge2 : (k : ℝ) ≤ |γ r - γ s₂| / (2 * δ) :=
        hb2 ▸ Nat.floor_le (div_nonneg (abs_nonneg _) (by positivity))
      have ha1 : |γ r - γ s₁| = γ r - γ s₁ := abs_of_nonneg (by linarith [hs1.2])
      have ha2 : |γ r - γ s₂| = γ r - γ s₂ := abs_of_nonneg (by linarith [hs2.2])
      have hdiff := hsp s₁ hm1 s₂ hm2 hne
      rw [div_lt_iff₀ (by positivity)] at hlt1 hlt2
      rw [le_div_iff₀ (by positivity)] at hge1 hge2
      rw [ha1] at hlt1 hge1; rw [ha2] at hlt2 hge2
      rcases abs_cases (γ s₁ - γ s₂) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (S.erase r).filter (fun s ↦ bin s = k)) (p := fun s ↦ γ r ≤ γ s)
    dsimp only [posS, negS] at hpos1 hneg1; omega
  set Kmax : ℕ := (S.erase r).sup bin
  have hmaps : ∀ s ∈ S.erase r, bin s ∈ Finset.Icc 1 Kmax := fun s hs ↦
    Finset.mem_Icc.mpr ⟨hbin_pos s hs, Finset.le_sup (f := bin) hs⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have htele : ∑ k ∈ Finset.Icc 1 Kmax, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have hstep (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) ^ 2)⁻¹ ≤
        if k = 1 then (1 : ℝ) else ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹ := by
      by_cases hk1 : k = 1
      · subst hk1; norm_num
      · rw [ite_eq_right hk1]
        have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < k - 1)
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
        rw [inv_sub_inv hk1pos.ne' hkpos.ne', hsub, sub_sub_cancel, one_div]
        exact inv_anti₀ (by nlinarith) (by nlinarith)
    have hsum1 : ∑ k ∈ Finset.Icc 1 Kmax, ((k : ℝ) ^ 2)⁻¹ ≤
        ∑ k ∈ Finset.Icc 1 Kmax,
          (if k = 1 then (1 : ℝ) else ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) :=
      Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Icc.mp hk).1
    have hsum2 : (∑ k ∈ Finset.Icc 1 Kmax,
        (if k = 1 then (1 : ℝ) else ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹)) ≤ 2 := by
      have ht : ∀ N : ℕ, 1 ≤ N → (∑ k ∈ Finset.Icc 1 N,
          (if k = 1 then (1 : ℝ) else ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹)) =
          2 - (N : ℝ)⁻¹ := by
        intro N hN
        induction N with
        | zero => omega
        | succ j ihj =>
          by_cases hj : j = 0
          · subst hj; norm_num
          · have hI : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), ite_eq_right (by omega : j + 1 ≠ 1),
              Nat.add_sub_cancel, ihj (by omega)]
            ring
      by_cases hK : Kmax = 0
      · rw [hK]; simp
      · rw [ht Kmax (Nat.pos_of_ne_zero hK)]
        linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) Kmax)]
    exact hsum1.trans hsum2
  calc ∑ k ∈ Finset.Icc 1 Kmax, ∑ s ∈ (S.erase r).filter (fun s ↦ bin s = k),
          ((γ r - γ s) ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.Icc 1 Kmax, (2 : ℝ) * (((2 * δ * (k : ℝ)) ^ 2)⁻¹) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
        calc ∑ s ∈ (S.erase r).filter (fun s ↦ bin s = k), ((γ r - γ s) ^ 2)⁻¹
            ≤ ∑ _ ∈ (S.erase r).filter (fun s ↦ bin s = k), ((2 * δ * (k : ℝ)) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              have hb : bin s = k := (Finset.mem_filter.mp hs).2
              have hge : (k : ℝ) ≤ |γ r - γ s| / (2 * δ) :=
                hb ▸ Nat.floor_le (div_nonneg (abs_nonneg _) (by positivity))
              rw [le_div_iff₀ (by positivity)] at hge
              refine inv_anti₀ (by positivity) ?_
              rw [← sq_abs (γ r - γ s)]
              exact pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = (((S.erase r).filter (fun s ↦ bin s = k)).card : ℝ) * ((2 * δ * (k : ℝ)) ^ 2)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * ((2 * δ * (k : ℝ)) ^ 2)⁻¹ := by
              gcongr; exact_mod_cast hbin_card k
    _ = (1 / (2 * δ ^ 2)) * ∑ k ∈ Finset.Icc 1 Kmax, ((k : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hδ.ne']
    _ ≤ (1 / (2 * δ ^ 2)) * 2 := mul_le_mul_of_nonneg_left htele (by positivity)
    _ = 1 / δ ^ 2 := by field_simp [hδ.ne']

theorem tsum_ideal_dvd_eq_normCoeff_mellin {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    {𝔇 : Ideal (𝓞 K)} (h𝔇 : 𝔇 ≠ ⊥) (τ Y : ℝ) (hY : 0 < Y)
    (hsum_one : Summable (fun m : ℕ ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / Y))) :
    Summable (fun I : (Ideal (𝓞 K))⁰ ↦
      if 𝔇 ∣ (I : Ideal (𝓞 K)) then
        χ.toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I) *
          (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Y) : ℂ)
      else 0) ∧
    (∑' I : (Ideal (𝓞 K))⁰,
      if 𝔇 ∣ (I : Ideal (𝓞 K)) then
        χ.toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I) *
          (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Y) : ℂ)
      else 0) =
      χ.toMultiplicativeIdealWeight 𝔇 * (Ideal.absNorm 𝔇 : ℂ) ^ (-(τ : ℂ) * Complex.I) *
        ∑' m : ℕ, TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction m *
          (m : ℂ) ^ (-(τ : ℂ) * Complex.I) *
          (Real.exp (-(m : ℝ) / (Y / (Ideal.absNorm 𝔇 : ℝ))) : ℂ) := by
  classical
  have h𝔇_mem : 𝔇 ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero h𝔇
  set D : (Ideal (𝓞 K))⁰ := ⟨𝔇, h𝔇_mem⟩
  have hND_pos : (0 : ℝ) < (Ideal.absNorm 𝔇 : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔇))
  have hsum_all_real : Summable (fun I : (Ideal (𝓞 K))⁰ ↦
      Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Y)) := by
    refine summable_iff_vanishing_norm.mpr ?_
    have hfib : Summable (fun m : ℕ ↦ ∑ I ∈ Ideal.absNormFiber (𝓞 K) m,
        Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Y)) := by
      refine hsum_one.congr fun m ↦ ?_
      rw [normCoeff_one_eq_natCast, Complex.natCast_re, Finset.sum_congr rfl (fun I hI ↦ by
        rw [show Ideal.absNorm (I : Ideal (𝓞 K)) = m from Ideal.mem_absNormFiber.1 hI]),
        Finset.sum_const, nsmul_eq_mul]
    rw [summable_iff_vanishing_norm] at hfib
    intro ε hε
    obtain ⟨t, ht⟩ := hfib ε hε
    refine ⟨t.biUnion (Ideal.absNormFiber (𝓞 K)), fun s hs ↦ ?_⟩
    set M := s.image (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)))
    have hdisj : Disjoint M t := Finset.disjoint_left.mpr fun m hmM hmt ↦ by
      obtain ⟨I, hIs, rfl⟩ := Finset.mem_image.mp hmM
      exact Finset.disjoint_left.mp hs hIs
        (Finset.mem_biUnion.mpr ⟨_, hmt, Ideal.mem_absNormFiber.mpr rfl⟩)
    have hle : ‖∑ I ∈ s, Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Y)‖ ≤
        ‖∑ m ∈ M, ∑ I ∈ Ideal.absNormFiber (𝓞 K) m,
          Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Y)‖ := by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le),
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          (Real.exp_pos _).le)]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun I : (Ideal (𝓞 K))⁰ ↦
          Ideal.absNorm (I : Ideal (𝓞 K))) (fun I hI ↦
            Finset.mem_image_of_mem (fun J : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (J : Ideal (𝓞 K))) hI)]
      exact Finset.sum_le_sum fun m _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (fun I hI ↦
          Ideal.mem_absNormFiber.mpr (Finset.mem_filter.mp hI).2)
          (fun _ _ _ ↦ (Real.exp_pos _).le)
    exact hle.trans_lt (ht M hdisj)
  have hnorm_le (I : (Ideal (𝓞 K))⁰) :
      ‖(if 𝔇 ∣ (I : Ideal (𝓞 K)) then
        χ.toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I) *
          (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Y) : ℂ)
      else 0)‖ ≤ Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Y) := by
    split_ifs
    · have hNpos : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
          (mem_nonZeroDivisors_iff_ne_zero.mp I.property)))
      have hw : ‖χ.toMultiplicativeIdealWeight (I : Ideal (𝓞 K))‖ ≤ 1 := by
        simpa [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight] using
          χ.toUnitaryIdealWeight.norm_le_one I
      have hcp : ‖(Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ = 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]; simp
      rw [norm_mul, norm_mul, hcp, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hw
    · rw [norm_zero]; exact (Real.exp_pos _).le
  have hsum_I := Summable.of_norm_bounded hsum_all_real hnorm_le
  refine ⟨hsum_I, ?_⟩
  let f : (Ideal (𝓞 K))⁰ → ℂ := fun J ↦
    χ.toMultiplicativeIdealWeight (J : Ideal (𝓞 K)) *
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I) *
      (Real.exp (-(Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) / (Y / (Ideal.absNorm 𝔇 : ℝ))) : ℂ)
  have hmul_inj : Function.Injective (fun J : (Ideal (𝓞 K))⁰ ↦ D * J) := fun J₁ J₂ h ↦
    Subtype.ext (mul_left_cancel₀ h𝔇 (congrArg Subtype.val h))
  have hstep1 : (∑' I : (Ideal (𝓞 K))⁰,
      if 𝔇 ∣ (I : Ideal (𝓞 K)) then
        χ.toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I) *
          (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Y) : ℂ)
      else 0) =
      ∑' J : (Ideal (𝓞 K))⁰,
        χ.toMultiplicativeIdealWeight ((D * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
          (Ideal.absNorm ((D * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I) *
          (Real.exp (-(Ideal.absNorm ((D * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) / Y) : ℂ) := by
    let gI : (Ideal (𝓞 K))⁰ → ℂ := fun I ↦
      if 𝔇 ∣ (I : Ideal (𝓞 K)) then
        χ.toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I) *
          (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Y) : ℂ)
      else 0
    have hcomp : (fun J : (Ideal (𝓞 K))⁰ ↦
        χ.toMultiplicativeIdealWeight ((D * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
          (Ideal.absNorm ((D * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I) *
          (Real.exp (-(Ideal.absNorm ((D * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) / Y) : ℂ)) =
        fun J ↦ gI (D * J) := funext fun J ↦ by
      dsimp only [gI]; rw [ite_eq_left ⟨J.val, rfl⟩]
    rw [hcomp, ← tsum_range (f := gI) hmul_inj]
    refine tsum_eq_tsum_of_ne_zero_bij (fun x ↦ x.val.val)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) ?_ ?_
    · intro I hI
      have hdvd : 𝔇 ∣ (I : Ideal (𝓞 K)) := by
        by_contra hn; exact hI (by dsimp only [gI]; rw [ite_eq_right hn])
      obtain ⟨J₀, hJ₀⟩ := hdvd
      have hJ₀_ne : J₀ ≠ ⊥ := fun h0 ↦ by
        rw [h0, Ideal.mul_bot] at hJ₀
        exact mem_nonZeroDivisors_iff_ne_zero.mp I.property hJ₀
      exact ⟨⟨⟨I, ⟨⟨J₀, mem_nonZeroDivisors_of_ne_zero hJ₀_ne⟩, Subtype.ext hJ₀.symm⟩⟩, hI⟩, rfl⟩
    · intro _; rfl
  have hstep2 : ∀ J : (Ideal (𝓞 K))⁰,
      χ.toMultiplicativeIdealWeight ((D * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
        (Ideal.absNorm ((D * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I) *
        (Real.exp (-(Ideal.absNorm ((D * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) / Y) : ℂ) =
      χ.toMultiplicativeIdealWeight 𝔇 * (Ideal.absNorm 𝔇 : ℂ) ^ (-(τ : ℂ) * Complex.I) * f J := by
    intro J
    have hmul_w : χ.toMultiplicativeIdealWeight (𝔇 * (J : Ideal (𝓞 K))) =
        χ.toMultiplicativeIdealWeight 𝔇 * χ.toMultiplicativeIdealWeight (J : Ideal (𝓞 K)) :=
      map_mul χ.toMultiplicativeIdealWeight 𝔇 J.val
    have hmul_N : ((Ideal.absNorm (𝔇 * (J : Ideal (𝓞 K))) : ℕ) : ℂ) ^ (-(τ : ℂ) * Complex.I) =
        (Ideal.absNorm 𝔇 : ℂ) ^ (-(τ : ℂ) * Complex.I) *
          (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I) := by
      rw [map_mul, Nat.cast_mul, ← Complex.ofReal_natCast,
        Complex.ofReal_mul_cpow hND_pos.le]
    have hdiv_N : -(Ideal.absNorm (𝔇 * (J : Ideal (𝓞 K))) : ℝ) / Y =
        -(Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) / (Y / (Ideal.absNorm 𝔇 : ℝ)) := by
      rw [map_mul, Nat.cast_mul]; field_simp [hY.ne', hND_pos.ne']
    change χ.toMultiplicativeIdealWeight (𝔇 * J.val) *
        (Ideal.absNorm (𝔇 * J.val) : ℂ) ^ (-(τ : ℂ) * Complex.I) *
        (Real.exp (-(Ideal.absNorm (𝔇 * J.val) : ℝ) / Y) : ℂ) = _
    rw [hmul_w, hmul_N, hdiv_N]; dsimp only [f]; ring
  rw [hstep1, tsum_congr hstep2, tsum_mul_left]
  congr 1
  have hsum_f : Summable f := by
    have hsum_div : Summable (fun J : (Ideal (𝓞 K))⁰ ↦
        Real.exp (-(Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) / (Y / (Ideal.absNorm 𝔇 : ℝ)))) := by
      have h1 : Summable (fun J : (Ideal (𝓞 K))⁰ ↦
          Real.exp (-(Ideal.absNorm ((D * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) / Y)) :=
        hsum_all_real.comp_injective hmul_inj
      exact h1.congr fun J ↦ by
        change Real.exp (-(Ideal.absNorm (𝔇 * J.val) : ℝ) / Y) = _
        rw [map_mul, Nat.cast_mul]; congr 1; field_simp [hY.ne', hND_pos.ne']
    refine Summable.of_norm_bounded hsum_div fun J ↦ ?_
    have hNJ_pos : (0 : ℝ) < (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
        (mem_nonZeroDivisors_iff_ne_zero.mp J.property)))
    have hw : ‖χ.toMultiplicativeIdealWeight (J : Ideal (𝓞 K))‖ ≤ 1 := by
      simpa [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight] using
        χ.toUnitaryIdealWeight.norm_le_one J
    have hcp : ‖(Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ = 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNJ_pos]; simp
    dsimp only [f]
    rw [norm_mul, norm_mul, hcp, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hw
  rw [← (hsum_f.hasSum.tsum_fiberwise
    (fun J : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (J : Ideal (𝓞 K)))).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [← Ideal.coe_absNormFiber, Finset.tsum_subtype' (Ideal.absNormFiber (𝓞 K) m) f,
    TauCeti.normCoeff_eq_sum_absNormFiber, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJm : Ideal.absNorm (J : Ideal (𝓞 K)) = m := Ideal.mem_absNormFiber.1 hJ
  dsimp only [f]
  rw [hJm, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
    GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]

private lemma norm_rayClass_onIdeals_eq_one {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    (J : GlobalNumberFields.integralIdealsPrimeTo 𝔪) :
    ‖(χ.onIdeals J : ℂ)‖ = 1 := by
  have hpow : (χ.onIdeals J : ℂ) ^ Nat.card (GlobalNumberFields.RayClassGroup 𝔪) = 1 := by
    rw [GlobalNumberFields.RayClassCharacter.onIdeals_apply]
    have h1 : (χ (GlobalNumberFields.idealClass 𝔪 J)) ^
        Nat.card (GlobalNumberFields.RayClassGroup 𝔪) = 1 := by
      rw [← map_pow, pow_card_eq_one', map_one]
    have h2 := congrArg (Units.val : ℂˣ → ℂ) h1
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h2
  have hnp : ‖(χ.onIdeals J : ℂ)‖ ^ Nat.card (GlobalNumberFields.RayClassGroup 𝔪) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Nat.card_pos.ne').mp hnp

theorem norm_sq_rayClass_sum_le {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {ι : Type*} (R : Finset ι)
    (χ : ι → GlobalNumberFields.RayClassCharacter 𝔪) (γ : ι → ℝ) (c : ι → ℂ)
    (I : (Ideal (𝓞 K))⁰) :
    ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2 ≤
      (∑ r ∈ R, ∑ s ∈ R, c r * conj (c s) *
        (if χ r = χ s then (1 : ℂ)
          else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I)).re := by
  classical
  have hNI_pos : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      (mem_nonZeroDivisors_iff_ne_zero.mp I.property)))
  have hcpow_conj (r s : ι) :
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I) *
        conj ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ s : ℂ) * Complex.I)) =
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) := by
    rw [← Complex.ofReal_natCast,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hNI_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hNI_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hNI_pos.ne'),
      ← Complex.exp_conj, ← Complex.exp_add, ← Complex.ofReal_log hNI_pos.le]
    congr 1; simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hsq_eq (S : Finset ι) (w : ι → ℂ) :
      (‖∑ r ∈ S, w r‖ ^ 2 : ℝ) = (∑ r ∈ S, ∑ s ∈ S, w r * conj (w s)).re := by
    have h1 : ((‖∑ r ∈ S, w r‖ ^ 2 : ℝ) : ℂ) =
        (∑ r ∈ S, w r) * conj (∑ s ∈ S, w s) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (∑ r ∈ S, w r) * conj (∑ s ∈ S, w s) = ∑ r ∈ S, ∑ s ∈ S, w r * conj (w s) := by
      rw [map_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
    have hre := congrArg Complex.re (h1.trans h2)
    simpa only [Complex.ofReal_re] using hre
  by_cases hprime : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) 𝔪.support
  · refine le_of_eq ?_
    rw [hsq_eq]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hχ_conj : (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
        conj ((χ s).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) =
        if χ r = χ s then (1 : ℂ)
        else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) := by
      have hws_unit : ‖(χ s).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))‖ = 1 := by
        rw [GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
          _ hprime]
        exact norm_rayClass_onIdeals_eq_one (χ s) _
      have hconj_eq_inv : conj ((χ s).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) =
          ((χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) := by
        have hne : (χ s).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hws_unit; norm_num at hws_unit
        have hm1 : (χ s).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
            conj ((χ s).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hws_unit]; norm_num
        have hm2 : (χ s).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
            ((χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) = 1 := by
          have h1 := congrFun (congrArg DFunLike.coe
            (GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_mul (χ s) (χ s)⁻¹))
            (I : Ideal (𝓞 K))
          rw [mul_inv_cancel,
            GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
              _ hprime] at h1
          simpa using h1.symm
        exact mul_left_cancel₀ hne (hm1.trans hm2.symm)
      have hprod : (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
          conj ((χ s).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) =
          (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) := by
        rw [hconj_eq_inv]
        exact (congrFun (congrArg DFunLike.coe
          (GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_mul (χ r) (χ s)⁻¹))
          (I : Ideal (𝓞 K))).symm
      rw [hprod]
      by_cases heq : χ r = χ s
      · rw [ite_eq_left heq, heq, mul_inv_cancel,
          GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
            _ hprime]
        simp
      · rw [ite_eq_right heq]
    calc c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I) *
          conj (c s * (χ s).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ s : ℂ) * Complex.I))
        = c r * conj (c s) *
            ((χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
              conj ((χ s).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)))) *
            ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I) *
              conj ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ s : ℂ) * Complex.I))) := by
          simp only [map_mul]; ring
      _ = c r * conj (c s) *
            (if χ r = χ s then (1 : ℂ)
              else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) := by
          rw [hχ_conj, hcpow_conj]
  · have hlhs : ∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
          _ hprime]
        simp
    rw [hlhs, norm_zero, sq, zero_mul]
    have hdiag : (∑ r ∈ R, ∑ s ∈ R, c r * conj (c s) *
        (if χ r = χ s then (1 : ℂ)
          else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I)) =
        ∑ χ₀ ∈ R.image χ, ∑ r ∈ R.filter (fun r ↦ χ r = χ₀), ∑ s ∈ R.filter (fun s ↦ χ s = χ₀),
          (c r * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)) *
            conj (c s * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ s : ℂ) * Complex.I)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := χ) (fun r hr ↦ Finset.mem_image_of_mem χ hr)]
      refine Finset.sum_congr rfl fun χ₀ _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
      have hrχ : χ r = χ₀ := (Finset.mem_filter.mp hr).2
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : χ s = χ₀
      · rw [ite_eq_left hs, ite_eq_left (hrχ.trans hs.symm), mul_one, ← hcpow_conj]
        simp only [map_mul]; ring
      · have hne : χ r ≠ χ s := fun h ↦ hs (h.symm.trans hrχ)
        rw [ite_eq_right hs, ite_eq_right hne,
          GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
            _ hprime]
        simp
    rw [hdiag, Complex.re_sum]
    refine Finset.sum_nonneg fun χ₀ _ ↦ ?_
    rw [← hsq_eq]
    exact sq_nonneg _

end TauCeti.LFunctions
