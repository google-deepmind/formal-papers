/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# One-Dimensional Periodic Sobolev Inequalities

This module establishes explicit `L∞` Sobolev embeddings on the one-dimensional torus `ℝ / Tℤ`
(`T > 0`) controlling pointwise values in terms of periodic `H¹` and `H²` quadratic energies,
alongside an average-value comparison lemma and a constant-function base case.

## Main declarations

* `PeriodicDispersive.periodic_abs_sq_le_of_helmholtz_energy`: periodic `H¹ ↪ L∞` bound
  controlling `f x ^ 2` by `∫ y in 0..T, (f y ^ 2 + μ * deriv f y ^ 2)` for `μ > 0`.
* `PeriodicDispersive.periodic_abs_le_of_biharmonic_energy`: periodic `H² ↪ L∞` bound
  controlling `|f x|` linearly by `∫ y in 0..T, (f y ^ 2 + iteratedDeriv 2 f y ^ 2)`.
* `PeriodicDispersive.periodic_abs_sq_const_eq`: equality case of the average bound on constant
  periodic functions.

## Source correspondence

Elementary fundamental-theorem-of-calculus and Rolle's-theorem proof of the 1D periodic Sobolev
embeddings `H¹(ℝ / Tℤ) ↪ L∞(ℝ)` and `H²(ℝ / Tℤ) ↪ L∞(ℝ)` used for global dispersive a priori
bounds.

## References

* Qifeng Zhang, Tong Yan, Guang-hua Gao, *The energy method for high-order invariants in shallow
  water wave equations*, arXiv:2301.00990 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace PeriodicDispersive

private lemma exists_sq_le_avg_periodic {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) T, f x₀ ^ 2 ≤ (1 / T) * ∫ y in (0 : ℝ)..T, f y ^ 2 := by
  by_contra h
  push Not at h
  have hf2 : Continuous (fun y : ℝ ↦ f y ^ 2) := hf.pow 2
  set c : ℝ := (1 / T) * ∫ y in (0 : ℝ)..T, f y ^ 2
  have hc_lt : ∀ y ∈ Set.Icc (0 : ℝ) T, c < f y ^ 2 := h
  have hmin := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, hT.le⟩ hf2.continuousOn
  obtain ⟨x₁, hx₁, hx₁_min⟩ := hmin
  set ε : ℝ := f x₁ ^ 2 - c
  have hε : 0 < ε := sub_pos.mpr (hc_lt x₁ hx₁)
  have hle : ∀ y ∈ Set.Icc (0 : ℝ) T, c + ε ≤ f y ^ 2 := fun y hy ↦ by
    have hmin_y : f x₁ ^ 2 ≤ f y ^ 2 := hx₁_min hy
    dsimp only [ε]
    linarith
  have hint_const : (∫ _ in (0 : ℝ)..T, (c + ε)) ≤ ∫ y in (0 : ℝ)..T, f y ^ 2 :=
    intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
      (hf2.intervalIntegrable 0 T) hle
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_const
  have hcT : T * c = ∫ y in (0 : ℝ)..T, f y ^ 2 := by
    simp only [c]
    field_simp [hT.ne']
  nlinarith [hT, hε, hcT]

private lemma norm_intervalIntegral_le_integral_abs_on_Icc {g : ℝ → ℝ} {T x₀ x₁ : ℝ}
    (hT : 0 < T) (hg : Continuous g) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) T)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) T) :
    |∫ y in x₀..x₁, g y| ≤ ∫ y in (0 : ℝ)..T, |g y| := by
  rcases le_total x₀ x₁ with h | h
  · rw [intervalIntegral.integral_of_le h]
    calc |∫ y in Set.Ioc x₀ x₁, g y|
        ≤ ∫ y in Set.Ioc x₀ x₁, |g y| := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm g
      _ ≤ ∫ y in Set.Ioc 0 T, |g y| := by
          refine MeasureTheory.setIntegral_mono_set hg.abs.integrableOn_Ioc ?_ ?_
          · exact Eventually.of_forall fun _ ↦ abs_nonneg _
          · exact Filter.Eventually.of_forall fun y hy ↦
              ⟨hx₀.1.trans_lt hy.1, hy.2.trans hx₁.2⟩
      _ = ∫ y in (0 : ℝ)..T, |g y| := (intervalIntegral.integral_of_le hT.le).symm
  · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le h]
    calc |∫ y in Set.Ioc x₁ x₀, g y|
        ≤ ∫ y in Set.Ioc x₁ x₀, |g y| := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm g
      _ ≤ ∫ y in Set.Ioc 0 T, |g y| := by
          refine MeasureTheory.setIntegral_mono_set hg.abs.integrableOn_Ioc ?_ ?_
          · exact Eventually.of_forall fun _ ↦ abs_nonneg _
          · exact Filter.Eventually.of_forall fun y hy ↦
              ⟨hx₁.1.trans_lt hy.1, hy.2.trans hx₀.2⟩
      _ = ∫ y in (0 : ℝ)..T, |g y| := (intervalIntegral.integral_of_le hT.le).symm

/-- Periodic one-dimensional `H¹ ↪ L∞` bound: for `0 < μ`, `0 < T`, and any `C¹` `T`-periodic
function `f : ℝ → ℝ`,
`f x ^ 2 ≤ (1 / T + (Real.sqrt μ)⁻¹) * ∫ y in 0..T, (f y ^ 2 + μ * f' y ^ 2)`. -/
theorem periodic_abs_sq_le_of_helmholtz_energy {μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f T) (x : ℝ) :
    f x ^ 2 ≤ (1 / T + (Real.sqrt μ)⁻¹) *
      ∫ y in (0 : ℝ)..T, (f y ^ 2 + μ * deriv f y ^ 2) := by
  obtain ⟨y, hy_ico, hxy⟩ := hper.exists_mem_Ico hT x 0
  rw [zero_add] at hy_ico
  have hy_icc : y ∈ Set.Icc (0 : ℝ) T := Set.Ico_subset_Icc_self hy_ico
  obtain ⟨x₀, hx₀_icc, hx₀_le⟩ := exists_sq_le_avg_periodic hT hf.continuous
  have hf_d : ∀ z, HasDerivAt f (deriv f z) z :=
    fun z ↦ (hf.differentiable one_ne_zero z).hasDerivAt
  have hd_cont : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 le_rfl
  have hf2_d : ∀ z, HasDerivAt (fun w ↦ f w ^ 2) (2 * f z * deriv f z) z := fun z ↦ by
    simpa [mul_assoc] using (hf_d z).fun_pow 2
  have hint_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hf2_d z)
    (((continuous_const.mul hf.continuous).mul hd_cont).intervalIntegrable x₀ y)
  have hfy2 : f y ^ 2 ≤ f x₀ ^ 2 + |∫ z in x₀..y, 2 * f z * deriv f z| := by
    have hsub : f y ^ 2 - f x₀ ^ 2 = ∫ z in x₀..y, 2 * f z * deriv f z := hint_ftc.symm
    linarith [le_abs_self (∫ z in x₀..y, 2 * f z * deriv f z)]
  have hint_abs : |∫ z in x₀..y, 2 * f z * deriv f z| ≤
      ∫ z in (0 : ℝ)..T, |2 * f z * deriv f z| :=
    norm_intervalIntegral_le_integral_abs_on_Icc hT
      ((continuous_const.mul hf.continuous).mul hd_cont) hx₀_icc hy_icc
  set s : ℝ := Real.sqrt μ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hμ
  have hs2 : s ^ 2 = μ := Real.sq_sqrt hμ.le
  have hamgm : ∀ z : ℝ, |2 * f z * deriv f z| ≤ s⁻¹ * (f z ^ 2 + μ * deriv f z ^ 2) := fun z ↦ by
    have hsq : 0 ≤ (f z - s * deriv f z) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (f z + s * deriv f z) ^ 2 := sq_nonneg _
    have h1 : 2 * f z * deriv f z ≤ s⁻¹ * (f z ^ 2 + μ * deriv f z ^ 2) := by
      have hmul : 0 ≤ s⁻¹ * (f z - s * deriv f z) ^ 2 := mul_nonneg (inv_nonneg.mpr hs_pos.le) hsq
      have hcalc : s⁻¹ * (f z - s * deriv f z) ^ 2 =
          s⁻¹ * (f z ^ 2 + μ * deriv f z ^ 2) - 2 * f z * deriv f z := by
        rw [← hs2]
        field_simp [hs_pos.ne']
        ring
      linarith
    have h2 : -(2 * f z * deriv f z) ≤ s⁻¹ * (f z ^ 2 + μ * deriv f z ^ 2) := by
      have hmul : 0 ≤ s⁻¹ * (f z + s * deriv f z) ^ 2 := mul_nonneg (inv_nonneg.mpr hs_pos.le) hsq2
      have hcalc : s⁻¹ * (f z + s * deriv f z) ^ 2 =
          s⁻¹ * (f z ^ 2 + μ * deriv f z ^ 2) + 2 * f z * deriv f z := by
        rw [← hs2]
        field_simp [hs_pos.ne']
        ring
      linarith
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hint_quad : (∫ z in (0 : ℝ)..T, |2 * f z * deriv f z|) ≤
      s⁻¹ * ∫ z in (0 : ℝ)..T, (f z ^ 2 + μ * deriv f z ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT.le
      ((((continuous_const.mul hf.continuous).mul hd_cont).abs).intervalIntegrable 0 T)
      ((((hf.continuous.pow 2).add ((hd_cont.pow 2).const_mul μ)).const_mul s⁻¹).intervalIntegrable
        0 T) fun z _ ↦ hamgm z
  have hf2_le_E : (∫ z in (0 : ℝ)..T, f z ^ 2) ≤
      ∫ z in (0 : ℝ)..T, (f z ^ 2 + μ * deriv f z ^ 2) :=
    intervalIntegral.integral_mono_on hT.le ((hf.continuous.pow 2).intervalIntegrable 0 T)
      (((hf.continuous.pow 2).add ((hd_cont.pow 2).const_mul μ)).intervalIntegrable 0 T)
      fun z _ ↦ le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg _))
  have hx₀_le_E : f x₀ ^ 2 ≤ (1 / T) * ∫ z in (0 : ℝ)..T, (f z ^ 2 + μ * deriv f z ^ 2) :=
    hx₀_le.trans (mul_le_mul_of_nonneg_left hf2_le_E (by positivity))
  rw [hxy]
  calc f y ^ 2 ≤ f x₀ ^ 2 + |∫ z in x₀..y, 2 * f z * deriv f z| := hfy2
    _ ≤ ((1 / T) * ∫ z in (0 : ℝ)..T, (f z ^ 2 + μ * deriv f z ^ 2)) +
          s⁻¹ * ∫ z in (0 : ℝ)..T, (f z ^ 2 + μ * deriv f z ^ 2) := add_le_add hx₀_le_E
            (hint_abs.trans hint_quad)
    _ = (1 / T + (Real.sqrt μ)⁻¹) * ∫ z in (0 : ℝ)..T, (f z ^ 2 + μ * deriv f z ^ 2) := by
          simp only [s]
          ring

/-- Periodic one-dimensional `H² ↪ L∞` bound: for `0 < T` and any `C²` `T`-periodic function
`f : ℝ → ℝ`, `|f x|` is controlled linearly by
`∫ y in 0..T, (f y ^ 2 + iteratedDeriv 2 f y ^ 2)`. -/
theorem periodic_abs_le_of_biharmonic_energy {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T) (x : ℝ) :
    |f x| ≤ (1 / 2 + T ^ 2 / 2) +
      (1 / (2 * T) + T / 2) * ∫ y in (0 : ℝ)..T, (f y ^ 2 + iteratedDeriv 2 f y ^ 2) := by
  obtain ⟨y, hy_ico, hxy⟩ := hper.exists_mem_Ico hT x 0
  rw [zero_add] at hy_ico
  have hy_icc : y ∈ Set.Icc (0 : ℝ) T := Set.Ico_subset_Icc_self hy_ico
  obtain ⟨x₀, hx₀_icc, hx₀_le⟩ := exists_sq_le_avg_periodic hT hf.continuous
  obtain ⟨x₁, hx₁_ioo, hx₁_deriv⟩ :=
    exists_deriv_eq_zero hT hf.continuous.continuousOn (by simpa using (hper 0).symm)
  have hx₁_icc : x₁ ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self hx₁_ioo
  have hd1_cont : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num)
  have hd2_cont : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  have hd1_d : ∀ z, HasDerivAt (deriv f) (iteratedDeriv 2 f z) z := fun z ↦ by
    rw [iteratedDeriv_succ]
    simpa only [iteratedDeriv_one] using
      (hf.differentiable_iteratedDeriv 1 (by norm_num) z).hasDerivAt
  have hd1_bound : ∀ z ∈ Set.Icc (0 : ℝ) T,
      |deriv f z| ≤ T / 2 + (1 / 2) * ∫ w in (0 : ℝ)..T, (f w ^ 2 + iteratedDeriv 2 f w ^ 2) := by
    intro z hz
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ ↦ hd1_d w) (hd2_cont.intervalIntegrable x₁ z)
    have hz_eq : deriv f z = ∫ w in x₁..z, iteratedDeriv 2 f w := by
      have : deriv f z - deriv f x₁ = ∫ w in x₁..z, iteratedDeriv 2 f w := hftc.symm
      rw [hx₁_deriv, sub_zero] at this
      exact this
    have h1 : |deriv f z| ≤ ∫ w in (0 : ℝ)..T, |iteratedDeriv 2 f w| := by
      rw [hz_eq]
      exact norm_intervalIntegral_le_integral_abs_on_Icc hT hd2_cont hx₁_icc hz
    have h2 : (∫ w in (0 : ℝ)..T, |iteratedDeriv 2 f w|) ≤
        ∫ w in (0 : ℝ)..T, ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (f w ^ 2 + iteratedDeriv 2 f w ^ 2)) := by
      refine intervalIntegral.integral_mono_on hT.le (hd2_cont.abs.intervalIntegrable 0 T)
        (((continuous_const.add (((hf.continuous.pow 2).add (hd2_cont.pow 2)).const_mul
          (1 / 2)))).intervalIntegrable 0 T) fun w _ ↦ ?_
      have h_sq1 : 2 * iteratedDeriv 2 f w ≤ 1 + iteratedDeriv 2 f w ^ 2 := by
        nlinarith [sq_nonneg (iteratedDeriv 2 f w - 1)]
      have h_sq2 : -(2 * iteratedDeriv 2 f w) ≤ 1 + iteratedDeriv 2 f w ^ 2 := by
        nlinarith [sq_nonneg (iteratedDeriv 2 f w + 1)]
      have habs : |iteratedDeriv 2 f w| ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) * iteratedDeriv 2 f w ^ 2 := by
        rw [abs_le]
        constructor <;> linarith
      nlinarith [sq_nonneg (f w)]
    have h3 : (∫ w in (0 : ℝ)..T,
          ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (f w ^ 2 + iteratedDeriv 2 f w ^ 2))) =
        T / 2 + (1 / 2) * ∫ w in (0 : ℝ)..T, (f w ^ 2 + iteratedDeriv 2 f w ^ 2) := by
      have h_split : (∫ w in (0 : ℝ)..T,
            ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (f w ^ 2 + iteratedDeriv 2 f w ^ 2))) =
          (∫ _ in (0 : ℝ)..T, (1 / 2 : ℝ)) +
            ∫ w in (0 : ℝ)..T, ((1 / 2 : ℝ) * (f w ^ 2 + iteratedDeriv 2 f w ^ 2)) :=
        intervalIntegral.integral_add intervalIntegrable_const
          ((((hf.continuous.pow 2).add (hd2_cont.pow 2)).const_mul (1 / 2)).intervalIntegrable 0 T)
      rw [h_split, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      ring
    exact (h1.trans h2).trans_eq h3
  have hf_d : ∀ z, HasDerivAt f (deriv f z) z :=
    fun z ↦ (hf.differentiable (by norm_num) z).hasDerivAt
  have hf_diff_eq : f y - f x₀ = ∫ z in x₀..y, deriv f z :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hf_d z) (hd1_cont.intervalIntegrable x₀ y)).symm
  have hfy_diff : |f y - f x₀| ≤
      T * (T / 2 + (1 / 2) * ∫ w in (0 : ℝ)..T, (f w ^ 2 + iteratedDeriv 2 f w ^ 2)) := by
    rw [hf_diff_eq]
    refine (norm_intervalIntegral_le_integral_abs_on_Icc hT hd1_cont hx₀_icc hy_icc).trans ?_
    set M := T / 2 + (1 / 2) * ∫ w in (0 : ℝ)..T, (f w ^ 2 + iteratedDeriv 2 f w ^ 2)
    have hle : (∫ z in (0 : ℝ)..T, |deriv f z|) ≤ ∫ _ in (0 : ℝ)..T, M :=
      intervalIntegral.integral_mono_on hT.le (hd1_cont.abs.intervalIntegrable 0 T)
        intervalIntegrable_const hd1_bound
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  have hfx₀_abs : |f x₀| ≤ 1 / 2 + (1 / 2) * f x₀ ^ 2 := by
    have h1 : 2 * f x₀ ≤ 1 + f x₀ ^ 2 := by nlinarith [sq_nonneg (f x₀ - 1)]
    have h2 : -(2 * f x₀) ≤ 1 + f x₀ ^ 2 := by nlinarith [sq_nonneg (f x₀ + 1)]
    rw [abs_le]
    constructor <;> linarith
  have hf2_le_E : (∫ w in (0 : ℝ)..T, f w ^ 2) ≤
      ∫ w in (0 : ℝ)..T, (f w ^ 2 + iteratedDeriv 2 f w ^ 2) :=
    intervalIntegral.integral_mono_on hT.le ((hf.continuous.pow 2).intervalIntegrable 0 T)
      (((hf.continuous.pow 2).add (hd2_cont.pow 2)).intervalIntegrable 0 T)
      fun w _ ↦ le_add_of_nonneg_right (sq_nonneg _)
  have hfx₀_E : |f x₀| ≤
      1 / 2 + (1 / (2 * T)) * ∫ w in (0 : ℝ)..T, (f w ^ 2 + iteratedDeriv 2 f w ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (hx₀_le.trans (mul_le_mul_of_nonneg_left hf2_le_E
      (by positivity))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hring : (1 / 2 : ℝ) * ((1 / T) * ∫ w in (0 : ℝ)..T, (f w ^ 2 + iteratedDeriv 2 f w ^ 2)) =
        (1 / (2 * T)) * ∫ w in (0 : ℝ)..T, (f w ^ 2 + iteratedDeriv 2 f w ^ 2) := by
      field_simp [hT.ne']
    linarith
  rw [hxy]
  calc |f y| = |(f y - f x₀) + f x₀| := by ring_nf
    _ ≤ |f y - f x₀| + |f x₀| := abs_add_le _ _
    _ ≤ T * (T / 2 + (1 / 2) * ∫ w in (0 : ℝ)..T, (f w ^ 2 + iteratedDeriv 2 f w ^ 2)) +
          (1 / 2 + (1 / (2 * T)) * ∫ w in (0 : ℝ)..T, (f w ^ 2 + iteratedDeriv 2 f w ^ 2)) :=
          add_le_add hfy_diff hfx₀_E
    _ = (1 / 2 + T ^ 2 / 2) +
          (1 / (2 * T) + T / 2) * ∫ w in (0 : ℝ)..T, (f w ^ 2 + iteratedDeriv 2 f w ^ 2) := by
          ring

/-- Constant base case: on a constant periodic function `fun _ ↦ c`, the average `L²` energy
equals `c ^ 2` whenever `T ≠ 0`. -/
theorem periodic_abs_sq_const_eq {T : ℝ} (hT : T ≠ 0) (c : ℝ) :
    (1 / T) * ∫ _ in (0 : ℝ)..T, c ^ 2 = c ^ 2 := by
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hT]

end PeriodicDispersive

end
