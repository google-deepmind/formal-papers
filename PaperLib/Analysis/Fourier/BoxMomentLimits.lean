/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Polynomial Fourier Moments on Symmetric Intervals and Continuum Derivative Limits

This module studies normalized one-dimensional polynomial Fourier moments
`boxMoment L k n = L⁻¹ ∫_{-L/2}^{L/2} s^k exp(-2π i n s / L) ds` on `(-L/2, L/2)` and proves
their large-period (`L → ∞`) continuum derivative limits against smooth compactly supported test
functions via the alternating Basel identity and paired second-difference estimates for
alternating sample series, under standard Lean axioms.

## Main declarations

* `Fourier.boxMoment`, `Fourier.boxMoment_def`, `Fourier.boxMoment_eq_waveVector_integral`,
  `Fourier.boxMoment_eq_fourierCoeffOn`: normalized symmetric interval polynomial Fourier moments
  and bridges to wave-vector integrals and `fourierCoeffOn`.
* `Fourier.boxMoment_zero`, `Fourier.boxMoment_one`, `Fourier.boxMoment_two`,
  `Fourier.boxMoment_three`: closed-form evaluations for degrees `0 ≤ k ≤ 3`.
* `Fourier.hasSum_neg_one_pow_div_sq`, `Fourier.tendsto_alternating_sample_sum`: alternating Basel
  identity and continuum limit of alternating sample sums.
* `Fourier.tendsto_boxMoment_one_sum`, `Fourier.tendsto_boxMoment_two_sum`: large-period limits
  recovering `i c φ'(P)` and `-c² φ''(P)`.

## References

* Mihail Nedjalkov, Mauro Ballicchia, Robert Kosik, Josef Weinbub, *Gauge-Invariant
  Semi-Discrete Wigner Theory*, arXiv:2208.09208 (2022) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ContDiff ENNReal Interval

namespace Fourier

section Moments

/-- Normalized symmetric interval polynomial Fourier moment of degree `k` and mode `n` on
`(-L / 2, L / 2)`. -/
def boxMoment (L : ℝ) (k : ℕ) (n : ℤ) : ℂ :=
  (L : ℂ)⁻¹ * ∫ s in (-(L / 2))..(L / 2),
    (s : ℂ) ^ k * Complex.exp (-Complex.I * (2 * Real.pi * (n : ℂ) / (L : ℂ)) * (s : ℂ))

/-- Defining integral formula for `boxMoment`. -/
theorem boxMoment_def (L : ℝ) (k : ℕ) (n : ℤ) :
    boxMoment L k n = (L : ℂ)⁻¹ * ∫ s in (-(L / 2))..(L / 2),
      (s : ℂ) ^ k * Complex.exp (-Complex.I * (2 * Real.pi * (n : ℂ) / (L : ℂ)) * (s : ℂ)) := by
  rw [boxMoment]

/-- Identification of the wave-vector interval integral of `t^k` on `(-(L / 2), L / 2)` with
`boxMoment L k n`. -/
theorem boxMoment_eq_waveVector_integral (L : ℝ) (k : ℕ) (n : ℤ) :
    ((L : ℂ)⁻¹ * ∫ t in (-(L / 2))..(L / 2),
      Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) / L) * t : ℝ)) * (t : ℂ) ^ k) =
      boxMoment L k n := by
  rw [boxMoment_def]
  refine congrArg ((L : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
  rw [mul_comm]; congr 2; push_cast; ring

/-- Bridge between `boxMoment` and `fourierCoeffOn` on `[-(L / 2), L / 2]`. -/
theorem boxMoment_eq_fourierCoeffOn {L : ℝ} (hL : 0 < L) (k : ℕ) (n : ℤ) :
    boxMoment L k n =
      AddCircle.fourierCoeffOn (by linarith : -(L / 2) < L / 2) (fun s : ℝ ↦ (s : ℂ) ^ k) n := by
  rw [boxMoment_def, AddCircle.fourierCoeffOn_eq_integral, show L / 2 - -(L / 2) = L by ring]
  simp only [real_smul, one_div, Complex.ofReal_inv]
  refine congrArg ((L : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
  rw [smul_eq_mul, AddCircle.fourier_coe_apply]
  have hexp : 2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (s : ℂ) / (L : ℂ) =
      -Complex.I * (2 * Real.pi * (n : ℂ) / (L : ℂ)) * (s : ℂ) := by push_cast; ring
  rw [hexp, mul_comm]

/-- Zeroth symmetric interval Fourier moment: `1` at `n = 0` and `0` at `n ≠ 0`. -/
theorem boxMoment_zero {L : ℝ} (hL : 0 < L) (n : ℤ) :
    boxMoment L 0 n = if n = 0 then 1 else 0 := by
  rw [boxMoment_eq_fourierCoeffOn hL 0 n]
  have h0 : (fun s : ℝ ↦ (s : ℂ) ^ 0) =
      fun s : ℝ ↦ AddCircle.fourier 0 (s : AddCircle (L / 2 - -(L / 2))) := by ext s; simp
  rw [h0, TauCeti.fourierCoeffOn_fourier (by linarith) 0 n, Pi.single_apply]

private theorem fourier_neg_half_period {L : ℝ} (hL : 0 < L) (n : ℤ) :
    AddCircle.fourier (-n) ((-(L / 2) : ℝ) : AddCircle (L / 2 - -(L / 2))) = (-1 : ℂ) ^ n := by
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  rw [show L / 2 - -(L / 2) = L by ring, AddCircle.fourier_coe_apply,
    show 2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (-(L / 2) : ℝ) / (L : ℂ) =
      (n : ℂ) * (Real.pi * Complex.I) by push_cast; field_simp,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

private theorem boxMoment_succ_of_ne_zero {L : ℝ} (hL : 0 < L) (k : ℕ) {n : ℤ} (hn : n ≠ 0) :
    boxMoment L (k + 1) n =
      Complex.I * (-1 : ℂ) ^ n * (L : ℂ) ^ (k + 1) * (1 + (-1 : ℂ) ^ k) /
          (2 ^ (k + 1) * (2 * Real.pi * (n : ℂ))) +
        ((k + 1 : ℂ) * (L : ℂ) / (2 * Real.pi * Complex.I * (n : ℂ))) * boxMoment L k n := by
  rw [boxMoment_eq_fourierCoeffOn hL (k + 1) n, boxMoment_eq_fourierCoeffOn hL k n]
  have hf : ∀ s ∈ [[-(L / 2), L / 2]],
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1)) ((k + 1 : ℂ) * (s : ℂ) ^ k) s := fun s _ ↦ by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (hasDerivAt_pow (k + 1) (s : ℂ)).comp_ofReal
  rw [AddCircle.fourierCoeffOn_of_hasDerivAt (by linarith : -(L / 2) < L / 2) hn hf
    (Continuous.intervalIntegrable (by fun_prop) _ _), fourier_neg_half_period hL n,
    AddCircle.fourierCoeffOn_const_mul]
  have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  rw [show (-((L : ℂ) / 2)) ^ (k + 1) = -((-1 : ℂ) ^ k) * ((L : ℂ) / 2) ^ (k + 1) by
    rw [neg_eq_neg_one_mul, mul_pow, pow_succ]; ring, div_pow]
  field_simp; rw [Complex.I_sq]; ring

private theorem boxMoment_zero_freq {L : ℝ} (hL : 0 < L) (k : ℕ) :
    boxMoment L k 0 = ((L : ℂ) / 2) ^ k * (1 + (-1 : ℂ) ^ k) / (2 * (k + 1 : ℂ)) := by
  rw [boxMoment_def]
  simp only [Int.cast_zero, mul_zero, zero_div, zero_mul, Complex.exp_zero, mul_one]
  have hk0 : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hd : ∀ s ∈ [[-(L / 2), L / 2]],
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1) / (k + 1 : ℂ)) ((s : ℂ) ^ k) s := fun s _ ↦ by
    simpa [Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hk0] using
      (hasDerivAt_pow (k + 1) (s : ℂ)).comp_ofReal.div_const (k + 1 : ℂ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  push_cast
  rw [show (-((L : ℂ) / 2)) ^ (k + 1) = -((-1 : ℂ) ^ k) * ((L : ℂ) / 2) ^ (k + 1) by
    rw [neg_eq_neg_one_mul, mul_pow, pow_succ]; ring, pow_succ]
  field_simp; ring

/-- First symmetric interval Fourier moment on `(-L / 2, L / 2)`. -/
theorem boxMoment_one {L : ℝ} (hL : 0 < L) (n : ℤ) :
    boxMoment L 1 n =
      if n = 0 then 0 else Complex.I * (-1 : ℂ) ^ n * (L : ℂ) / (2 * Real.pi * (n : ℂ)) := by
  by_cases hn : n = 0
  · subst hn; simp [boxMoment_zero_freq hL 1]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), boxMoment_succ_of_ne_zero hL 0 hn,
      boxMoment_zero hL n, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [pow_zero, mul_zero, add_zero]; field_simp; ring

/-- Second symmetric interval Fourier moment on `(-L / 2, L / 2)`. -/
theorem boxMoment_two {L : ℝ} (hL : 0 < L) (n : ℤ) :
    boxMoment L 2 n = if n = 0 then (L : ℂ) ^ 2 / 12
      else 2 * (-1 : ℂ) ^ n * (L : ℂ) ^ 2 / (2 * Real.pi * (n : ℂ)) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), boxMoment_zero_freq hL 2]
    norm_num; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), boxMoment_succ_of_ne_zero hL 1 hn,
      boxMoment_one hL n, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [pow_one, add_neg_cancel, mul_zero, zero_div, zero_add]; field_simp; ring

/-- Third symmetric interval Fourier moment on `(-L / 2, L / 2)`. -/
theorem boxMoment_three {L : ℝ} (hL : 0 < L) (n : ℤ) :
    boxMoment L 3 n = if n = 0 then 0
      else Complex.I * (-1 : ℂ) ^ n * (L : ℂ) ^ 3 * ((2 * Real.pi * (n : ℂ)) ^ 2 - 24) /
        (4 * (2 * Real.pi * (n : ℂ)) ^ 3) := by
  by_cases hn : n = 0
  · subst hn; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), boxMoment_zero_freq hL 3]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), boxMoment_succ_of_ne_zero hL 2 hn,
      boxMoment_two hL n, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp; norm_num; ring_nf

end Moments

section Limits

/-- Alternating Basel identity: `∑_{n=0}^∞ (-1)^(n + 1) / (n + 1)^2 = -π^2 / 12`. -/
theorem hasSum_neg_one_pow_div_sq :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) (-(Real.pi ^ 2 / 12)) := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ 2
  have hzeta : HasSum g (Real.pi ^ 2 / 6) := by
    simpa [g, Nat.cast_add, Nat.cast_one] using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have hodd_g : HasSum (fun k : ℕ ↦ g (2 * k + 1)) (Real.pi ^ 2 / 24) := by
    convert hzeta.mul_left (1 / 4 : ℝ) using 1
    · ext k; simp only [g]
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [show ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) by push_cast; ring]
      field_simp; ring
    · ring
  have hev_sum : Summable fun k : ℕ ↦ g (2 * k) :=
    hzeta.summable.comp_injective fun a b hab ↦ by omega
  have hev_val : ∑' k : ℕ, g (2 * k) = Real.pi ^ 2 / 8 := by
    linarith [hzeta.unique (hev_sum.hasSum.even_add_odd hodd_g)]
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)
  have hev : HasSum (fun k : ℕ ↦ f (2 * k)) (-(Real.pi ^ 2 / 8)) := by
    refine (hev_val ▸ hev_sum.hasSum.neg).congr_fun fun k ↦ ?_
    have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    simp only [f, g, h1]; ring
  have hodd : HasSum (fun k : ℕ ↦ f (2 * k + 1)) (Real.pi ^ 2 / 24) := by
    refine hodd_g.congr_fun fun k ↦ ?_
    have h1 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
    simp [f, g, h1]
  simpa [show -(Real.pi ^ 2 / 8) + Real.pi ^ 2 / 24 = -(Real.pi ^ 2 / 12) by ring] using
    hev.even_add_odd hodd

private lemma two_mul_alt_sum_add_head {α : Type*} [CommRing α] (a : ℕ → α) (K : ℕ) :
    2 * (∑ m ∈ Finset.range (2 * K), (-1 : α) ^ (m + 1) * a m) + a 0 =
      a (2 * K) + ∑ k ∈ Finset.range K,
        ((a (2 * k + 1) - a (2 * k)) - (a (2 * k + 2) - a (2 * k + 1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have h2K : (-1 : α) ^ (2 * K + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have h2K1 : (-1 : α) ^ (2 * K + 1 + 1) = 1 := by
      rw [show 2 * K + 1 + 1 = 2 * (K + 1) by omega, pow_mul, neg_one_sq, one_pow]
    rw [h2K, h2K1]; linear_combination ih

private lemma norm_second_diff_le_of_deriv_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F} (hf : Differentiable ℝ f)
    (hfc : Continuous (deriv f)) {a h δ : ℝ} (hh : 0 ≤ h)
    (hbound : ∀ t ∈ Set.Icc 0 h, ‖deriv f (a + t) - deriv f (a + h + t)‖ ≤ δ) :
    ‖(f (a + h) - f a) - (f (a + 2 * h) - f (a + h))‖ ≤ δ * h := by
  have hint1 : IntervalIntegrable (fun t ↦ deriv f (a + t)) volume 0 h :=
    (hfc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
  have hint2 : IntervalIntegrable (fun t ↦ deriv f (a + h + t)) volume 0 h :=
    (hfc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
  have h1 : f (a + h) - f a = ∫ t in (0 : ℝ)..h, deriv f (a + t) := by
    have hd : ∀ t ∈ [[(0 : ℝ), h]], HasDerivAt (fun t ↦ f (a + t)) (deriv f (a + t)) t :=
      fun t _ ↦ by
        simpa [Function.comp_def] using
          (hf (a + t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_add a)
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1).symm
  have h2 : f (a + 2 * h) - f (a + h) = ∫ t in (0 : ℝ)..h, deriv f (a + h + t) := by
    have hd : ∀ t ∈ [[(0 : ℝ), h]],
        HasDerivAt (fun t ↦ f (a + h + t)) (deriv f (a + h + t)) t := fun t _ ↦ by
      simpa [Function.comp_def] using
        (hf (a + h + t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_add (a + h))
    simpa [add_assoc, two_mul] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2).symm
  rw [h1, h2, ← intervalIntegral.integral_sub hint1 hint2]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
    (f := fun t ↦ deriv f (a + t) - deriv f (a + h + t)) (C := δ) fun t ht ↦ by
      rw [uIoc_of_le hh] at ht; exact hbound t ⟨ht.1.le, ht.2⟩
  simpa [Real.norm_of_nonneg hh, abs_of_nonneg hh] using hnorm

private lemma exists_radius_vanish_of_hasCompactSupport {F : Type*} [Zero F] {g : ℝ → F}
    (hsupp : HasCompactSupport g) : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → g x = 0 := by
  obtain ⟨r, hr⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0 + 1, by positivity, fun x hx ↦ ?_⟩
  by_contra hgx
  have hmem := hr (subset_tsupport g hgx)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  linarith [le_max_left r 0]

private lemma abs_add_sub_ge_of_abs_ge {R P x : ℝ} (hx : R + |P| ≤ |x|) :
    R ≤ |P - x| ∧ R ≤ |P + x| := by
  have h1 := abs_sub_abs_le_abs_sub x P; rw [abs_sub_comm x P] at h1
  have h2 := abs_sub_abs_le_abs_sub x (-P)
  simp only [sub_neg_eq_add, abs_neg, add_comm x P] at h2
  exact ⟨by linarith, by linarith⟩

private lemma summable_int_mul_comp {φ : ℝ → ℂ} (w : ℤ → ℂ) (P : ℝ) {h : ℝ} (hh : 0 < h)
    {R : ℝ} (hR : ∀ x, R ≤ |x| → φ x = 0) :
    Summable fun m : ℤ ↦ w m * φ (P - (m : ℝ) * h) := by
  set N : ℤ := Nat.ceil ((R + |P|) / h) + 1
  refine summable_of_ne_finset_zero (s := Finset.Icc (-N) N) fun m hm ↦ ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hm
  have hm_abs : (Nat.ceil ((R + |P|) / h) : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast (show (Nat.ceil ((R + |P|) / h) : ℤ) ≤ |m| by
      by_cases h1 : -N ≤ m
      · exact le_trans (by omega) (le_abs_self _)
      · push Not at h1; exact le_trans (by omega) (neg_le_abs _))
  have hmR : R + |P| ≤ |(m : ℝ) * h| := by
    rw [abs_mul, abs_of_pos hh]; exact (div_le_iff₀ hh).1 ((Nat.le_ceil _).trans hm_abs)
  rw [hR _ (abs_add_sub_ge_of_abs_ge hmR).1, mul_zero]

/-- Alternating sample sum limit: `∑_{m ≥ 0} (-1)^(m + 1) g ((m + 1) h) → -(1 / 2) g(0)` as
`h → 0⁺`. -/
theorem tendsto_alternating_sample_sum {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) :
    Tendsto (fun h : ℝ ↦ ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * g ((m + 1 : ℝ) * h))
      (𝓝[>] 0) (𝓝 (-(1 / 2 : ℂ) * g 0)) := by
  obtain ⟨R, hRpos, hR⟩ := exists_radius_vanish_of_hasCompactSupport hsupp
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hdg_uc : UniformContinuous (deriv g) :=
    hsupp.deriv.uniformContinuous_of_continuous hdg_cont
  let S : ℝ → ℂ := fun h ↦ ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * g ((m + 1 : ℝ) * h)
  have h_err : Tendsto (fun h : ℝ ↦ 2 * S h + g h) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨η, hη, hη_uc⟩ :=
      Metric.uniformContinuous_iff.1 hdg_uc (ε / (2 * (R + 1))) (by positivity)
    refine ⟨min η (1 / 4), lt_min hη (by norm_num), fun h hh_pos hh_lt ↦ ?_⟩
    have hh0 : 0 < h := Set.mem_Ioi.1 hh_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hh_lt
    have hh_η : h < η := lt_of_lt_of_le hh_lt (min_le_left _ _)
    have hh_quarter : h < 1 / 4 := lt_of_lt_of_le hh_lt (min_le_right _ _)
    set K : ℕ := Nat.ceil (R / (2 * h)) + 1
    have h2h : 0 < 2 * h := by linarith
    have hK_bound : R ≤ (2 * K : ℝ) * h := by
      have hceil1 : R / (2 * h) ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      calc R = (R / (2 * h)) * (2 * h) := (div_mul_cancel₀ R h2h.ne').symm
        _ ≤ (K : ℝ) * (2 * h) := mul_le_mul_of_nonneg_right hceil1 h2h.le
        _ = (2 * K : ℝ) * h := by ring
    have htail : ∀ m ≥ 2 * K, g ((m + 1 : ℝ) * h) = 0 := fun m hm ↦ hR _ <|
      (hK_bound.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (hm.trans (Nat.le_succ m))) hh0.le)).trans (le_abs_self _)
    have hS_fin : S h = ∑ m ∈ Finset.range (2 * K), (-1 : ℂ) ^ (m + 1) * g ((m + 1 : ℝ) * h) :=
      tsum_eq_sum fun m hm ↦ by rw [Finset.mem_range, not_lt] at hm; simp [htail m hm]
    have h2S : 2 * S h + g h = ∑ k ∈ Finset.range K,
        ((g ((2 * k + 2 : ℝ) * h) - g ((2 * k + 1 : ℝ) * h)) -
          (g ((2 * k + 3 : ℝ) * h) - g ((2 * k + 2 : ℝ) * h))) := by
      rw [hS_fin]
      have hpair := two_mul_alt_sum_add_head (fun m : ℕ ↦ g ((m + 1 : ℝ) * h)) K
      simp only [Nat.cast_zero, zero_add, one_mul, htail (2 * K) le_rfl] at hpair
      convert hpair using 2 with k; push_cast; ring_nf
    have hKh : (K : ℝ) * h ≤ R + 1 := by
      have hceil := Nat.ceil_lt_add_one (div_nonneg hRpos.le h2h.le)
      have hK_lt : (K : ℝ) < R / (2 * h) + 2 := by
        have hKdef : (K : ℝ) = (Nat.ceil (R / (2 * h)) : ℝ) + 1 := by simp [K]
        linarith
      calc (K : ℝ) * h ≤ (R / (2 * h) + 2) * h := mul_le_mul_of_nonneg_right hK_lt.le hh0.le
        _ = R / 2 + 2 * h := by field_simp [hh0.ne']
        _ ≤ R + 1 := by linarith
    have hnorm : ‖2 * S h + g h‖ < ε := by
      rw [h2S]
      calc ‖∑ k ∈ Finset.range K, ((g ((2 * k + 2 : ℝ) * h) - g ((2 * k + 1 : ℝ) * h)) -
            (g ((2 * k + 3 : ℝ) * h) - g ((2 * k + 2 : ℝ) * h)))‖
          ≤ ∑ k ∈ Finset.range K, ‖(g ((2 * k + 2 : ℝ) * h) - g ((2 * k + 1 : ℝ) * h)) -
              (g ((2 * k + 3 : ℝ) * h) - g ((2 * k + 2 : ℝ) * h))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range K, (ε / (2 * (R + 1))) * h := Finset.sum_le_sum fun k _ ↦ by
            have hcalc := norm_second_diff_le_of_deriv_bound hg_diff hdg_cont
              (a := (2 * k + 1 : ℝ) * h) (h := h) (δ := ε / (2 * (R + 1))) hh0.le fun t _ ↦ by
                have hdist : dist ((2 * k + 1 : ℝ) * h + t) ((2 * k + 1 : ℝ) * h + h + t) < η := by
                  rw [Real.dist_eq]; simpa [abs_of_pos hh0] using hh_η
                rw [← Complex.dist_eq]; exact (hη_uc hdist).le
            convert hcalc using 2; ring_nf
        _ = (ε / (2 * (R + 1))) * ((K : ℝ) * h) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (ε / (2 * (R + 1))) * (R + 1) := mul_le_mul_of_nonneg_left hKh (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    simpa [Complex.dist_eq] using hnorm
  have h2S_lim : Tendsto (fun h ↦ 2 * S h) (𝓝[>] 0) (𝓝 (-g 0)) := by
    simpa [sub_eq_add_neg] using h_err.sub hg.continuous.continuousWithinAt
  convert h2S_lim.const_mul (1 / 2 : ℂ) using 2 with h <;> ring

private lemma tendsto_scale_inv_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ ↦ 2 * Real.pi * c / L) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id,
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hL ↦ div_pos (by positivity) hL⟩

private lemma neg_one_zpow_neg_nat (k : ℕ) : (-1 : ℂ) ^ (-(k + 1 : ℤ)) = (-1 : ℂ) ^ (k + 1) := by
  rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  exact inv_eq_of_mul_eq_one_left (by
    rw [← pow_add, show (k + 1) + (k + 1) = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow])

private lemma neg_one_zpow_nat_succ (k : ℕ) : (-1 : ℂ) ^ ((k : ℤ) + 1) = (-1 : ℂ) ^ (k + 1) := by
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast]

private lemma tsum_int_split {f : ℤ → ℂ} (hf : Summable f) :
    ∑' m : ℤ, f m = f 0 + ∑' k : ℕ, (f (k + 1) + f (-(k + 1))) := by
  have hnat : Summable fun n : ℕ ↦ f n := hf.comp_injective Nat.cast_injective
  have hnat1 : Summable fun k : ℕ ↦ f (k + 1) := hnat.comp_injective fun a b hab ↦ by omega
  have hneg : Summable fun k : ℕ ↦ f (-(k + 1 : ℤ)) := hf.comp_injective fun a b hab ↦ by omega
  rw [← tsum_nat_add_neg_add_one hf, Summable.tsum_add hnat hneg, hnat.tsum_eq_zero_add, add_assoc]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]; rw [← hnat1.tsum_add hneg]

/-- First-moment continuum derivative limit as `L → ∞`. -/
theorem tendsto_boxMoment_one_sum {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) {c : ℝ} (hc : 0 < c) (P : ℝ) :
    Tendsto (fun L : ℝ ↦ ∑' m : ℤ, boxMoment L 1 m * φ (P - (m : ℝ) * (2 * Real.pi * c / L)))
      atTop (𝓝 (Complex.I * (c : ℂ) * deriv φ P)) := by
  let g₁ : ℝ → ℂ := fun x ↦ -∫ t in (-1 : ℝ)..1, deriv φ (P + t * x)
  have hdφ : ContDiff ℝ 1 (deriv φ) := by
    simpa [iteratedDeriv_one] using
      ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1)).1 hφ).2
  have hg₁_cd : ContDiff ℝ 1 g₁ :=
    (hdφ.comp (contDiff_const.add (contDiff_snd.mul contDiff_fst))).parametric_intervalIntegral.neg
  have hg₁_zero : g₁ 0 = -2 * deriv φ P := by
    simp only [g₁, mul_zero, add_zero, intervalIntegral.integral_const, sub_neg_eq_add,
      one_add_one_eq_two, Complex.real_smul]; norm_num
  have hg₁_ne : ∀ {x : ℝ}, x ≠ 0 → g₁ x = (φ (P - x) - φ (P + x)) / (x : ℂ) := fun {x} hx ↦ by
    have hdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hd : ∀ t ∈ [[(-1 : ℝ), 1]],
        HasDerivAt (fun t ↦ φ (P + t * x)) ((x : ℂ) * deriv φ (P + t * x)) t := fun t _ ↦ by
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using
        (hdiff (P + t * x)).hasDerivAt.scomp t (((hasDerivAt_id t).mul_const x).const_add P)
    have hint : IntervalIntegrable (fun t ↦ (x : ℂ) * deriv φ (P + t * x)) volume (-1) 1 :=
      ((hdφ.continuous.comp (continuous_const.add
        (continuous_id.mul continuous_const))).const_mul (x : ℂ)).intervalIntegrable (-1) 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [intervalIntegral.integral_const_mul] at hftc
    simp only [g₁, one_mul, neg_one_mul, ← sub_eq_add_neg] at hftc ⊢
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 hx)]; linear_combination -hftc
  obtain ⟨R, _, hR⟩ := exists_radius_vanish_of_hasCompactSupport hsupp
  have hg₁_supp : HasCompactSupport g₁ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(R + |P| + 1)) (b := R + |P| + 1)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx; rw [Set.mem_Icc]; by_contra hnot
    have hbig : R + |P| + 1 ≤ |x| := by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
        by_contra hlt <;> exact hnot ⟨by linarith [abs_nonneg P], by linarith [abs_nonneg P]⟩
    have hx0 : x ≠ 0 := fun h0 ↦ by subst h0; simp at hbig; linarith [abs_nonneg P]
    have hbd := abs_add_sub_ge_of_abs_ge (by linarith : R + |P| ≤ |x|)
    exact hx (by rw [hg₁_ne hx0, hR _ hbd.1, hR _ hbd.2, sub_self, zero_div])
  have hlim := ((tendsto_alternating_sample_sum hg₁_cd hg₁_supp).const_mul
    (Complex.I * (c : ℂ))).comp (tendsto_scale_inv_nhdsGT hc)
  have heq : ∀ᶠ L : ℝ in atTop,
      (Complex.I * (c : ℂ) * ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) *
          g₁ ((m + 1 : ℝ) * (2 * Real.pi * c / L))) =
        ∑' m : ℤ, boxMoment L 1 m * φ (P - (m : ℝ) * (2 * Real.pi * c / L)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    set h := 2 * Real.pi * c / L
    have hh : 0 < h := div_pos (by positivity) hL
    rw [tsum_int_split (summable_int_mul_comp (boxMoment L 1) P hh hR), boxMoment_one hL 0,
      ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), zero_mul, zero_add, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk_pos : 0 < ((k : ℝ) + 1) * h := mul_pos (by positivity) hh
    rw [boxMoment_one hL (k + 1), boxMoment_one hL (-(k + 1)),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
      neg_one_zpow_neg_nat, neg_one_zpow_nat_succ, hg₁_ne (by exact_mod_cast hk_pos.ne')]
    have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hkC : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [h]; push_cast; field_simp; ring_nf
  refine (hlim.congr' heq).trans_eq ?_; rw [hg₁_zero]; ring_nf

private lemma integral_one_sub_mul_iteratedDeriv_two {φ : ℝ → ℂ} (hφ : ContDiff ℝ 3 φ)
    (P : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * iteratedDeriv 2 φ (P + t * x) =
      (φ (P + x) - φ P - (x : ℂ) * deriv φ P) / (x : ℂ) ^ 2 := by
  have hdiff : Differentiable ℝ φ := by
    simpa using (contDiff_nat_iff_iteratedDeriv (n := 3)).1 hφ |>.2 0 (by omega)
  have hddiff : Differentiable ℝ (deriv φ) := by
    simpa [iteratedDeriv_one] using (contDiff_nat_iff_iteratedDeriv (n := 3)).1 hφ |>.2 1 (by omega)
  have hd2c : Continuous (iteratedDeriv 2 φ) := hφ.continuous_iteratedDeriv 2 (by norm_num)
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  let u : ℝ → ℂ := fun t ↦ 1 - (t : ℂ)
  let v : ℝ → ℂ := fun t ↦ deriv φ (P + t * x) / (x : ℂ)
  have hu : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt u (-1) t := fun t _ ↦ by
    simpa [u, Function.comp_def, Pi.sub_apply] using
      ((hasDerivAt_const (t : ℂ) (1 : ℂ)).sub (hasDerivAt_id (t : ℂ))).comp_ofReal
  have hv : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt v (iteratedDeriv 2 φ (P + t * x)) t := fun t _ ↦ by
    have hd1 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ (P + t * x)) (P + t * x) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hddiff (P + t * x)).hasDerivAt
    simpa [v, Function.comp_def, Complex.real_smul, mul_div_cancel_left₀ _ hxC] using
      (hd1.scomp t (((hasDerivAt_id t).mul_const x).const_add P)).div_const (x : ℂ)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    ((hd2c.comp (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
  have hftc : ∫ t in (0 : ℝ)..1, deriv φ (P + t * x) = (φ (P + x) - φ P) / (x : ℂ) := by
    have hd : ∀ t ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun t ↦ φ (P + t * x)) ((x : ℂ) * deriv φ (P + t * x)) t := fun t _ ↦ by
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using
        (hdiff (P + t * x)).hasDerivAt.scomp t (((hasDerivAt_id t).mul_const x).const_add P)
    have hint : IntervalIntegrable (fun t ↦ (x : ℂ) * deriv φ (P + t * x)) volume 0 1 :=
      ((hddiff.continuous.comp
        (continuous_const.add (continuous_id.mul continuous_const))).const_mul
        (x : ℂ)).intervalIntegrable 0 1
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [intervalIntegral.integral_const_mul] at h1
    simp only [one_mul, zero_mul, add_zero] at h1; rw [eq_div_iff hxC]; linear_combination h1
  have hibp_rhs : ∫ t in (0 : ℝ)..1, (-1 : ℂ) * v t = -((φ (P + x) - φ P) / (x : ℂ) ^ 2) := by
    simp only [v, neg_one_mul, intervalIntegral.integral_neg, intervalIntegral.integral_div, hftc]
    rw [div_div, sq]
  rw [hibp, hibp_rhs]
  simp only [u, v, Complex.ofReal_one, sub_self, zero_mul, Complex.ofReal_zero, sub_zero, one_mul,
    add_zero, zero_sub]; field_simp; ring

private def tailBump (R₀ : ℝ) (hR₀ : 1 ≤ R₀) : ContDiffBump (0 : ℝ) :=
  ⟨R₀, R₀ + 1, by linarith, by linarith⟩

private def bumpTail (R₀ : ℝ) (hR₀ : 1 ≤ R₀) (x : ℝ) : ℝ :=
  (1 - tailBump R₀ hR₀ x) / x ^ 2

private lemma bump_tail_contDiff_and_bound (R₀ : ℝ) (hR₀ : 1 ≤ R₀) :
    ContDiff ℝ 2 (bumpTail R₀ hR₀) ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 ≤ x → |iteratedDeriv 2 (bumpTail R₀ hR₀) x| ≤ C / (1 + x ^ 4) := by
  have hθ_ball : ∀ x ∈ Metric.ball (0 : ℝ) R₀, bumpTail R₀ hR₀ x = 0 := fun x hx ↦ by
    simp [bumpTail, (tailBump R₀ hR₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  have hcd : ContDiff ℝ 2 (bumpTail R₀ hR₀) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x = 0
    · subst hx
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))
          hθ_ball)
    · exact (contDiffAt_const.sub ((tailBump R₀ hR₀).contDiffAt (n := 2))).div
        (contDiffAt_id.pow 2) (pow_ne_zero 2 hx)
  have hderiv_tail : ∀ x : ℝ, R₀ + 1 < x → iteratedDeriv 2 (bumpTail R₀ hR₀) x = 6 / x ^ 4 :=
    fun x hx ↦ by
      have hnhds : Ioi (R₀ + 1) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
      have heq : bumpTail R₀ hR₀ =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ (-2 : ℤ) :=
        Filter.eventually_of_mem hnhds fun y hy ↦ by
          simp [bumpTail, (tailBump R₀ hR₀).zero_of_le_dist
            (by rw [Real.dist_eq, sub_zero, tailBump]; linarith [le_abs_self y, hy.out]), zpow_neg]
      rw [heq.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
      have heq1 : deriv (fun y : ℝ ↦ y ^ (-2 : ℤ)) =ᶠ[𝓝 x] fun y : ℝ ↦ -2 * y ^ (-3 : ℤ) :=
        Filter.eventually_of_mem hnhds fun y hy ↦ by
          convert (hasDerivAt_zpow (-2) y (Or.inl (by linarith [Set.mem_Ioi.1 hy]))).deriv using 1
          norm_num
      rw [heq1.deriv_eq]
      have hd2 : HasDerivAt (fun y : ℝ ↦ -2 * y ^ (-3 : ℤ)) (6 * x ^ (-4 : ℤ)) x := by
        convert (hasDerivAt_zpow (-3) x (Or.inl (by linarith))).const_mul (-2) using 1
        norm_num; ring
      rw [hd2.deriv, zpow_neg]; norm_cast
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R₀ + 2)).exists_bound_of_continuousOn
    (hcd.continuous_iteratedDeriv 2 le_rfl).continuousOn
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using hM 0 ⟨le_rfl, by linarith⟩)
  refine ⟨hcd, max (M * (1 + (R₀ + 2) ^ 4)) 12, by positivity, fun x hx ↦ ?_⟩
  by_cases hle : x ≤ R₀ + 2
  · have hMx : |iteratedDeriv 2 (bumpTail R₀ hR₀) x| ≤ M := by
      simpa [Real.norm_eq_abs] using hM x ⟨hx, hle⟩
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul hMx (by gcongr) (by positivity) hM0).trans (le_max_left _ _)
  · push Not at hle; have hx0 : 0 < x := by linarith
    rw [hderiv_tail x (by linarith), abs_div, abs_of_pos (by positivity : (0 : ℝ) < 6),
      abs_of_pos (by positivity : (0 : ℝ) < x ^ 4)]
    have hpow : 1 + x ^ 4 ≤ 2 * x ^ 4 := by linarith [one_le_pow₀ (n := 4) (by linarith : 1 ≤ x)]
    calc 6 / x ^ 4 = 12 / (2 * x ^ 4) := by ring
      _ ≤ 12 / (1 + x ^ 4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ ≤ max (M * (1 + (R₀ + 2) ^ 4)) 12 / (1 + x ^ 4) := by gcongr; exact le_max_right _ _

private lemma summable_tail_inv_quartic (K₀ : ℕ) (hK₀ : 1 ≤ K₀) :
    Summable (fun k : ℕ ↦ 1 / ((k + K₀ + 1 : ℝ) ^ 4)) ∧
      ∑' k : ℕ, (1 / ((k + K₀ + 1 : ℝ) ^ 4)) ≤ 1 / ((K₀ : ℝ) ^ 3) := by
  have hs : Summable (fun k : ℕ ↦ 1 / ((k + K₀ + 1 : ℝ) ^ 4)) := by
    have h4 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 4) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    simpa [Nat.cast_add, add_assoc] using (summable_nat_add_iff (K₀ + 1)).2 h4
  have htel : HasSum (fun k : ℕ ↦ 1 / ((k + K₀ : ℝ) ^ 3) - 1 / ((k + K₀ + 1 : ℝ) ^ 3))
      (1 / ((K₀ : ℝ) ^ 3)) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).2 ?_
    · have : (k + K₀ : ℝ) ≤ (k + K₀ + 1 : ℝ) := by linarith
      have : (0 : ℝ) < k + K₀ := by positivity
      exact sub_nonneg.2 (by gcongr)
    · have hps : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          (1 / ((k + K₀ : ℝ) ^ 3) - 1 / ((k + K₀ + 1 : ℝ) ^ 3)) =
          1 / ((K₀ : ℝ) ^ 3) - 1 / ((N + K₀ : ℝ) ^ 3) := fun N ↦ by
        have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (((k : ℝ) + K₀) ^ 3)) N
        simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at hsub
        rw [← hsub]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (k : ℝ) + 1 + K₀ = k + K₀ + 1 by ring]
      simp_rw [hps]
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  refine ⟨hs, hasSum_le (fun k ↦ ?_) hs.hasSum htel⟩
  have ha : (0 : ℝ) < (k + K₀ : ℝ) := by positivity
  have hb : (0 : ℝ) < (k + K₀ + 1 : ℝ) := by positivity
  rw [div_sub_div _ _ (pow_ne_zero 3 ha.ne') (pow_ne_zero 3 hb.ne'),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : ((1 * (k + K₀ + 1 : ℝ) ^ 3 - (k + K₀ : ℝ) ^ 3 * 1) * (k + K₀ + 1 : ℝ) ^ 4) -
      1 * ((k + K₀ : ℝ) ^ 3 * (k + K₀ + 1 : ℝ) ^ 3) =
      (2 * (k + K₀ : ℝ) ^ 3 + 6 * (k + K₀ : ℝ) ^ 2 + 4 * (k + K₀ : ℝ) + 1) *
        (k + K₀ + 1 : ℝ) ^ 3 := by ring
  linarith [show (0 : ℝ) ≤ (2 * (k + K₀ : ℝ) ^ 3 + 6 * (k + K₀ : ℝ) ^ 2 + 4 * (k + K₀ : ℝ) + 1) *
    (k + K₀ + 1 : ℝ) ^ 3 by positivity]

private lemma summable_alt_tail_real (R₀ : ℝ) (hR₀ : 1 ≤ R₀) {h : ℝ} (hh : 0 < h) :
    Summable fun m : ℕ ↦ (-1 : ℝ) ^ (m + 1) * bumpTail R₀ hR₀ ((m + 1 : ℝ) * h) := by
  have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (1 / h ^ 2) * (1 / ((m + 1 : ℝ) ^ 2)))
    (((summable_nat_add_iff 1).2 h2).mul_left (1 / h ^ 2) |>.congr fun m ↦ by push_cast; ring)
    fun m ↦ ?_
  have h01 : 0 ≤ 1 - tailBump R₀ hR₀ ((m + 1 : ℝ) * h) ∧
      1 - tailBump R₀ hR₀ ((m + 1 : ℝ) * h) ≤ 1 :=
    ⟨sub_nonneg.2 (tailBump R₀ hR₀).le_one, sub_le_self _ (tailBump R₀ hR₀).nonneg⟩
  have hxpos : 0 < ((m : ℝ) + 1) * h := mul_pos (by positivity) hh
  rw [bumpTail, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_div, abs_of_nonneg h01.1, abs_of_pos (sq_pos_of_ne_zero hxpos.ne')]
  exact (div_le_div_of_nonneg_right h01.2 (sq_nonneg _)).trans_eq (by field_simp)

private lemma second_diff_bound_of_iteratedDeriv_two {θ : ℝ → ℝ} (hθ : ContDiff ℝ 2 θ) {C : ℝ}
    (hC0 : 0 ≤ C) (hbd : ∀ x : ℝ, 0 ≤ x → |iteratedDeriv 2 θ x| ≤ C / (1 + x ^ 4))
    {h : ℝ} (hh : 0 < h) (k : ℕ) :
    |(θ ((2 * k + 2 : ℝ) * h) - θ ((2 * k + 1 : ℝ) * h)) -
        (θ ((2 * k + 3 : ℝ) * h) - θ ((2 * k + 2 : ℝ) * h))| ≤
      C * h ^ 2 / (1 + ((k + 1 : ℝ) * h) ^ 4) := by
  have hθ_diff : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  have hdθ_diff : Differentiable ℝ (deriv θ) := by
    simpa [iteratedDeriv_one] using
      (contDiff_nat_iff_iteratedDeriv (n := 2)).1 hθ |>.2 1 (by omega)
  have hd2θ_cont : Continuous (iteratedDeriv 2 θ) := hθ.continuous_iteratedDeriv 2 le_rfl
  have hcalc := norm_second_diff_le_of_deriv_bound hθ_diff hdθ_diff.continuous
    (a := (2 * k + 1 : ℝ) * h) (h := h) (δ := C * h / (1 + ((k + 1 : ℝ) * h) ^ 4)) hh.le
    fun t ht ↦ ?_
  · convert hcalc using 1
    · rw [Real.norm_eq_abs]; ring_nf
    · ring
  · have hd_sub : deriv θ ((2 * k + 1 : ℝ) * h + h + t) - deriv θ ((2 * k + 1 : ℝ) * h + t) =
        ∫ s in (0 : ℝ)..h, iteratedDeriv 2 θ ((2 * k + 1 : ℝ) * h + t + s) := by
      have hd : ∀ s ∈ [[(0 : ℝ), h]],
          HasDerivAt (fun s ↦ deriv θ ((2 * k + 1 : ℝ) * h + t + s))
            (iteratedDeriv 2 θ ((2 * k + 1 : ℝ) * h + t + s)) s := fun s _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        simpa [Function.comp_def] using
          (hdθ_diff ((2 * k + 1 : ℝ) * h + t + s)).hasDerivAt.scomp s
            ((hasDerivAt_id s).const_add ((2 * k + 1 : ℝ) * h + t))
      have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hd2θ_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h)).symm
      rwa [show (2 * (k : ℝ) + 1) * h + t + h = (2 * k + 1) * h + h + t by ring,
        show (2 * (k : ℝ) + 1) * h + t + 0 = (2 * k + 1) * h + t by ring] at hftc
    rw [Real.norm_eq_abs, abs_sub_comm, hd_sub]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
      (f := fun s ↦ iteratedDeriv 2 θ ((2 * k + 1 : ℝ) * h + t + s))
      (C := C / (1 + ((k + 1 : ℝ) * h) ^ 4)) fun s hs ↦ by
        rw [uIoc_of_le hh.le] at hs
        have hs0 : 0 ≤ (2 * k + 1 : ℝ) * h + t + s := by nlinarith [ht.1, hs.1]
        have hk_le : (k + 1 : ℝ) * h ≤ (2 * k + 1 : ℝ) * h + t + s := by
          nlinarith [ht.1, hs.1, show (k + 1 : ℝ) ≤ 2 * k + 1 by linarith]
        rw [Real.norm_eq_abs]
        refine (hbd _ hs0).trans (div_le_div_of_nonneg_left hC0 (by positivity) ?_)
        linarith [show ((k + 1 : ℝ) * h) ^ 4 ≤ ((2 * k + 1 : ℝ) * h + t + s) ^ 4 by gcongr]
    simpa [Real.norm_of_nonneg hh.le, abs_of_nonneg hh.le, div_mul_eq_mul_div] using h1

private lemma tendsto_alternating_tail_sum {R₀ : ℝ} (hR₀ : 1 ≤ R₀) :
    Tendsto (fun h : ℝ ↦ ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * (bumpTail R₀ hR₀ ((m + 1 : ℝ) * h) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  let θ := bumpTail R₀ hR₀
  obtain ⟨hθ_cd, C, hC0, hθ_bound⟩ := bump_tail_contDiff_and_bound R₀ hR₀
  have hreal : Tendsto (fun h : ℝ ↦ ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * θ ((m + 1 : ℝ) * h))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    refine ⟨min (min 1 R₀) (ε / (5 * C + 1)), by positivity, fun h hh_pos hh_lt ↦ ?_⟩
    have hh0 : 0 < h := Set.mem_Ioi.1 hh_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hh_lt
    have hh1 : h < 1 := lt_of_lt_of_le (lt_of_lt_of_le hh_lt (min_le_left _ _)) (min_le_left _ _)
    have hhR : h < R₀ := lt_of_lt_of_le (lt_of_lt_of_le hh_lt (min_le_left _ _)) (min_le_right _ _)
    have hhε : h < ε / (5 * C + 1) := lt_of_lt_of_le hh_lt (min_le_right _ _)
    have hθ_le_inv : ∀ {x : ℝ}, x ≠ 0 → |θ x| ≤ 1 / x ^ 2 := fun {x} hx ↦ by
      have h01 : 0 ≤ 1 - tailBump R₀ hR₀ x ∧ 1 - tailBump R₀ hR₀ x ≤ 1 :=
        ⟨sub_nonneg.2 (tailBump R₀ hR₀).le_one, sub_le_self _ (tailBump R₀ hR₀).nonneg⟩
      dsimp only [θ]; rw [bumpTail, abs_div, abs_of_nonneg h01.1, abs_of_pos (sq_pos_of_ne_zero hx)]
      exact div_le_div_of_nonneg_right h01.2 (sq_nonneg x)
    have hS_sum : Summable fun m : ℕ ↦ (-1 : ℝ) ^ (m + 1) * θ ((m + 1 : ℝ) * h) :=
      summable_alt_tail_real R₀ hR₀ hh0
    let D : ℕ → ℝ := fun k ↦ (θ ((2 * k + 2 : ℝ) * h) - θ ((2 * k + 1 : ℝ) * h)) -
      (θ ((2 * k + 3 : ℝ) * h) - θ ((2 * k + 2 : ℝ) * h))
    have hD_bound : ∀ k : ℕ, |D k| ≤ C * h ^ 2 / (1 + ((k + 1 : ℝ) * h) ^ 4) :=
      second_diff_bound_of_iteratedDeriv_two hθ_cd hC0 hθ_bound hh0
    have hD_sum : Summable D := by
      have h4 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 4) :=
        Real.summable_one_div_nat_pow.2 (by norm_num)
      refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (C / h ^ 2) * (1 / ((k + 1 : ℝ) ^ 4)))
        (((summable_nat_add_iff 1).2 h4).mul_left (C / h ^ 2) |>.congr fun k ↦ by push_cast; ring)
        fun k ↦ ?_
      have hpos : 0 < ((k : ℝ) + 1) * h := mul_pos (by positivity) hh0
      rw [Real.norm_eq_abs]
      exact (hD_bound k).trans ((div_le_div_of_nonneg_left (by positivity) (pow_pos hpos 4)
        (by linarith)).trans_eq (by field_simp))
    let K₀ : ℕ := Nat.floor (1 / h)
    have hK₀_pos : 1 ≤ K₀ := (Nat.one_le_floor_iff (1 / h)).2 (by rw [le_div_iff₀ hh0]; linarith)
    have hK₀_le : (K₀ : ℝ) ≤ 1 / h := Nat.floor_le (by positivity)
    have hK₀_dbl : 1 / h < 2 * (K₀ : ℝ) := by
      linarith [Nat.lt_floor_add_one (1 / h), show (1 : ℝ) ≤ K₀ by exact_mod_cast hK₀_pos]
    have hsum_abs : ∑' k : ℕ, |D k| ≤ 9 * C * h := by
      rw [← hD_sum.abs.sum_add_tsum_nat_add K₀]
      have hhead : ∑ k ∈ Finset.range K₀, |D k| ≤ C * h :=
        calc ∑ k ∈ Finset.range K₀, |D k|
            ≤ ∑ _k ∈ Finset.range K₀, C * h ^ 2 := Finset.sum_le_sum fun k _ ↦
              (hD_bound k).trans (div_le_self (by positivity)
                (by linarith [sq_nonneg (((k + 1 : ℝ) * h) ^ 2)]))
          _ = (K₀ : ℝ) * (C * h ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (1 / h) * (C * h ^ 2) := mul_le_mul_of_nonneg_right hK₀_le (by positivity)
          _ = C * h := by field_simp [hh0.ne']
      obtain ⟨htail_sum, htail_le⟩ := summable_tail_inv_quartic K₀ hK₀_pos
      have htail : ∑' k : ℕ, |D (k + K₀)| ≤ 8 * C * h := by
        calc ∑' k : ℕ, |D (k + K₀)|
            ≤ ∑' k : ℕ, (C / h ^ 2) * (1 / ((k + K₀ + 1 : ℝ) ^ 4)) :=
              (hD_sum.abs.comp_injective fun _ _ h ↦ by omega).tsum_le_tsum (fun k ↦ by
                have hpos : 0 < ((k : ℝ) + K₀ + 1) * h := mul_pos (by positivity) hh0
                refine (hD_bound (k + K₀)).trans ((div_le_div_of_nonneg_left (by positivity)
                  (pow_pos hpos 4) ?_).trans_eq (by field_simp))
                push_cast; linarith) (htail_sum.mul_left (C / h ^ 2))
          _ = (C / h ^ 2) * ∑' k : ℕ, (1 / ((k + K₀ + 1 : ℝ) ^ 4)) := tsum_mul_left
          _ ≤ (C / h ^ 2) * (1 / ((K₀ : ℝ) ^ 3)) :=
              mul_le_mul_of_nonneg_left htail_le (by positivity)
          _ ≤ (C * (4 * (K₀ : ℝ) ^ 2)) * (1 / ((K₀ : ℝ) ^ 3)) := by
              have hinv2 : 1 / h ^ 2 ≤ 4 * (K₀ : ℝ) ^ 2 := by
                have h1 : (1 / h) ^ 2 ≤ (2 * (K₀ : ℝ)) ^ 2 := by gcongr
                linarith [show (1 / h) ^ 2 = 1 / h ^ 2 by ring,
                  show (2 * (K₀ : ℝ)) ^ 2 = 4 * (K₀ : ℝ) ^ 2 by ring]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              simpa [div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left hinv2 hC0
          _ = 4 * C * (1 / (K₀ : ℝ)) := by
              have hK₀_ne : (K₀ : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK₀_pos
              field_simp
          _ ≤ 4 * C * (2 * h) := mul_le_mul_of_nonneg_left
              ((div_le_iff₀ (by positivity)).2 (by linarith [(div_lt_iff₀ hh0).1 hK₀_dbl]))
              (by positivity)
          _ = 8 * C * h := by ring
      linarith
    have htwo : 2 * ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * θ ((m + 1 : ℝ) * h) = ∑' k : ℕ, D k := by
      have hLHS : Tendsto (fun K : ℕ ↦ 2 * ∑ m ∈ Finset.range (2 * K),
          (-1 : ℝ) ^ (m + 1) * θ ((m + 1 : ℝ) * h) + θ h) atTop
          (𝓝 (2 * ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * θ ((m + 1 : ℝ) * h))) := by
        have hb1 : tailBump R₀ hR₀ h = 1 := (tailBump R₀ hR₀).one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hh0, tailBump]
          exact hhR.le)
        have hθ0 : θ h = 0 := by simp [θ, bumpTail, hb1]
        simp_rw [hθ0, add_zero]
        exact (hS_sum.hasSum.tendsto_sum_nat.comp
          (tendsto_atTop_mono
            (fun K : ℕ ↦ Nat.le_mul_of_pos_left K two_pos) tendsto_id)).const_mul 2
      have hRHS : Tendsto (fun K : ℕ ↦ θ ((2 * K + 1 : ℝ) * h) + ∑ k ∈ Finset.range K, D k) atTop
          (𝓝 (0 + ∑' k : ℕ, D k)) := by
        have htail0 : Tendsto (fun K : ℕ ↦ θ ((2 * K + 1 : ℝ) * h)) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.2 <|
            squeeze_zero (g := fun K : ℕ ↦ 1 / ((2 * (K : ℝ) + 1) * h) ^ 2)
              (fun _ ↦ norm_nonneg _)
              (fun K ↦ by rw [Real.norm_eq_abs]; exact hθ_le_inv (mul_pos (by positivity) hh0).ne')
              (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
                (((tendsto_natCast_atTop_atTop.const_mul_atTop
                  (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds).atTop_mul_const hh0)))
        exact htail0.add hD_sum.hasSum.tendsto_sum_nat
      rw [zero_add] at hRHS
      refine tendsto_nhds_unique hLHS (hRHS.congr' (Filter.Eventually.of_forall fun K ↦ ?_))
      dsimp only [Function.comp_apply]
      have hpair := two_mul_alt_sum_add_head (fun m : ℕ ↦ θ ((m + 1 : ℝ) * h)) K
      simp only [Nat.cast_zero, zero_add, one_mul] at hpair
      rw [hpair]; congr 1
      · congr 1; push_cast; ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [D]; push_cast; ring_nf
    have hdist : |∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * θ ((m + 1 : ℝ) * h)| < ε := by
      have h1 : 2 * |∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * θ ((m + 1 : ℝ) * h)| = |∑' k : ℕ, D k| := by
        rw [← htwo, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : |∑' k : ℕ, D k| ≤ ∑' k : ℕ, |D k| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hD_sum.norm
      have h4 : 5 * C * h < ε :=
        calc 5 * C * h ≤ (5 * C + 1) * h := mul_le_mul_of_nonneg_right (by linarith) hh0.le
          _ < (5 * C + 1) * (ε / (5 * C + 1)) := mul_lt_mul_of_pos_left hhε (by positivity)
          _ = ε := by field_simp
      linarith [mul_nonneg hC0 hh0.le]
    simpa [Real.dist_eq] using hdist
  have hcast := Complex.ofRealCLM.continuous.continuousAt.tendsto.comp hreal
  rw [map_zero] at hcast
  refine hcast.congr' (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
  have hsum := summable_alt_tail_real R₀ hR₀ (Set.mem_Ioi.1 hh)
  dsimp only [θ, Function.comp_apply]
  rw [Complex.ofRealCLM.map_tsum hsum]
  refine tsum_congr fun m ↦ ?_
  rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]

private def symmTaylorRem (φ : ℝ → ℂ) (P x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    (1 - (t : ℂ)) * (iteratedDeriv 2 φ (P + t * x) + iteratedDeriv 2 φ (P - t * x))

private lemma symm_taylor_rem_two {φ : ℝ → ℂ} (hφ : ContDiff ℝ 3 φ) (P : ℝ) :
    ContDiff ℝ 1 (symmTaylorRem φ P) ∧ symmTaylorRem φ P 0 = iteratedDeriv 2 φ P ∧
      ∀ {x : ℝ}, x ≠ 0 →
        symmTaylorRem φ P x = (φ (P + x) + φ (P - x) - 2 * φ P) / (x : ℂ) ^ 2 := by
  have hd2φ : ContDiff ℝ 1 (iteratedDeriv 2 φ) :=
    ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 2)).1 hφ).2
  have hr_cd : ContDiff ℝ 1 (symmTaylorRem φ P) := by
    have hker : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ (1 - (p.2 : ℂ)) *
        (iteratedDeriv 2 φ (P + p.2 * p.1) + iteratedDeriv 2 φ (P - p.2 * p.1)) :=
      (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
        ((hd2φ.comp (contDiff_const.add (contDiff_snd.mul contDiff_fst))).add
          (hd2φ.comp (contDiff_const.sub (contDiff_snd.mul contDiff_fst))))
    exact hker.parametric_intervalIntegral
  have hr_zero : symmTaylorRem φ P 0 = iteratedDeriv 2 φ P := by
    have hint1 : ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) = (1 / 2 : ℂ) := by
      have hd : ∀ t ∈ [[(0 : ℝ), 1]],
          HasDerivAt (fun t : ℝ ↦ (t : ℂ) - (t : ℂ) ^ 2 / 2) (1 - (t : ℂ)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := by
          simpa [Function.comp_def] using (hasDerivAt_id (t : ℂ)).comp_ofReal
        have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 / 2) (t : ℂ) t := by
          convert ((hasDerivAt_pow 2 (t : ℂ)).comp_ofReal).div_const (2 : ℂ) using 1; norm_num
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
    have hfun : (fun t : ℝ ↦ (1 - (t : ℂ)) * (iteratedDeriv 2 φ P + iteratedDeriv 2 φ P)) =
        fun t : ℝ ↦ (1 - (t : ℂ)) * (2 * iteratedDeriv 2 φ P) := funext fun _ ↦ by ring
    simp only [symmTaylorRem, mul_zero, add_zero, sub_zero]
    rw [hfun, intervalIntegral.integral_mul_const, hint1]; ring
  refine ⟨hr_cd, hr_zero, fun {x} hx ↦ ?_⟩
  have hd2c : Continuous (iteratedDeriv 2 φ) := hd2φ.continuous
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 - (t : ℂ)) * iteratedDeriv 2 φ (P + t * x))
      volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 - (t : ℂ)) * iteratedDeriv 2 φ (P - t * x))
      volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hsplit : symmTaylorRem φ P x =
      (∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * iteratedDeriv 2 φ (P + t * x)) +
        ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * iteratedDeriv 2 φ (P + t * (-x)) := by
    simp only [symmTaylorRem, mul_add]
    rw [intervalIntegral.integral_add hi1 (by simpa [mul_neg, sub_eq_add_neg] using hi2)]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring_nf
  have hnx : ((-x : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by push_cast; ring
  have hx2 : (x : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hx)
  rw [hsplit, integral_one_sub_mul_iteratedDeriv_two hφ P hx,
    integral_one_sub_mul_iteratedDeriv_two hφ P (neg_ne_zero.2 hx),
    show P + -x = P - x by ring, hnx]
  push_cast; field_simp [hx2]; ring_nf

/-- Second-moment continuum derivative limit as `L → ∞`. -/
theorem tendsto_boxMoment_two_sum {φ : ℝ → ℂ} (hφ : ContDiff ℝ 3 φ)
    (hsupp : HasCompactSupport φ) {c : ℝ} (hc : 0 < c) (P : ℝ) :
    Tendsto (fun L : ℝ ↦ ∑' m : ℤ, boxMoment L 2 m * φ (P - (m : ℝ) * (2 * Real.pi * c / L)))
      atTop (𝓝 (-((c : ℂ) ^ 2) * iteratedDeriv 2 φ P)) := by
  obtain ⟨R, hRpos, hR⟩ := exists_radius_vanish_of_hasCompactSupport hsupp
  set R₀ : ℝ := R + |P| + 1
  have hR₀ : 1 ≤ R₀ := by linarith [abs_nonneg P]
  obtain ⟨hr_cd, hr_zero, hr_ne⟩ := symm_taylor_rem_two hφ P
  let b := tailBump R₀ hR₀
  let θ := bumpTail R₀ hR₀
  let g₂ : ℝ → ℂ := fun x ↦ (b x : ℂ) * symmTaylorRem φ P x
  have hg₂_cd : ContDiff ℝ 1 g₂ :=
    (Complex.ofRealCLM.contDiff.comp (b.contDiff (n := 1))).mul hr_cd
  have hg₂_supp : HasCompactSupport g₂ :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hg₂_zero : g₂ 0 = iteratedDeriv 2 φ P := by
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by
      dsimp only [b, tailBump]; linarith))
    simp [g₂, hb0, hr_zero]
  have hlim := (((tendsto_alternating_sample_sum hg₂_cd hg₂_supp).const_mul (2 * (c : ℂ) ^ 2)).sub
    ((tendsto_alternating_tail_sum hR₀).const_mul (4 * (c : ℂ) ^ 2 * φ P))).comp
    (tendsto_scale_inv_nhdsGT hc)
  have htarget : 2 * (c : ℂ) ^ 2 * (-(1 / 2 : ℂ) * g₂ 0) - 4 * (c : ℂ) ^ 2 * φ P * 0 =
      -((c : ℂ) ^ 2) * iteratedDeriv 2 φ P := by rw [hg₂_zero]; ring_nf
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  set h := 2 * Real.pi * c / L
  have hh : 0 < h := div_pos (by positivity) hL
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  have hS_g₂ : Summable fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * g₂ ((m + 1 : ℝ) * h) := by
    obtain ⟨Rg, _, hRg⟩ := exists_radius_vanish_of_hasCompactSupport hg₂_supp
    refine summable_of_ne_finset_zero (s := Finset.range (Nat.ceil (Rg / h) + 1)) fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    have hmRg : Rg ≤ |(m + 1 : ℝ) * h| := by
      rw [abs_of_pos (mul_pos (by positivity : 0 < (m : ℝ) + 1) hh)]
      exact (div_le_iff₀ hh).1 ((Nat.le_ceil _).trans
        (by exact_mod_cast (by omega : ⌈Rg / h⌉₊ ≤ m + 1)))
    rw [hRg _ hmRg, mul_zero]
  have hS_θ : Summable fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * (θ ((m + 1 : ℝ) * h) : ℂ) :=
    (Complex.ofRealCLM.hasSum (summable_alt_tail_real R₀ hR₀ hh).hasSum).summable.congr fun m ↦ by
      dsimp only [θ]
      rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one]
  have hdecomp : ∀ x : ℝ, 0 < x →
      g₂ x - 2 * φ P * (θ x : ℂ) = (φ (P + x) + φ (P - x) - 2 * φ P) / (x : ℂ) ^ 2 := by
    intro x hx; dsimp only [g₂, θ]; rw [bumpTail, hr_ne hx.ne']
    by_cases hbx : x < R₀
    · have hb1 : b x = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hx]; exact hbx.le)
      simp [b, hb1]
    · push Not at hbx
      have hbd := abs_add_sub_ge_of_abs_ge (by rw [abs_of_pos hx]; linarith : R + |P| ≤ |x|)
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
      rw [hR _ hbd.2, hR _ hbd.1]; simp only [b, zero_add, zero_sub]; push_cast; field_simp; ring_nf
  have hzeta_alt : boxMoment L 2 0 * φ P = ∑' k : ℕ, 2 * (c : ℂ) ^ 2 * (-1 : ℂ) ^ (k + 1) *
      ((-2 * φ P) / (((k + 1 : ℝ) * h : ℂ) ^ 2)) := by
    have hC' : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) / ((k + 1 : ℂ) ^ 2))
        (-(Real.pi ^ 2 / 12 : ℂ)) := by
      simpa using Complex.ofRealCLM.hasSum hasSum_neg_one_pow_div_sq
    have hmul := hC'.mul_left (-(4 * (c : ℂ) ^ 2 * φ P / (h : ℂ) ^ 2))
    rw [boxMoment_two hL 0, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)]
    calc ((L : ℂ) ^ 2 / 12) * φ P
        = -(4 * (c : ℂ) ^ 2 * φ P / (h : ℂ) ^ 2) * -(Real.pi ^ 2 / 12 : ℂ) := by
          simp only [h]; push_cast; field_simp; ring_nf
      _ = _ := hmul.tsum_eq.symm
      _ = _ := tsum_congr fun k ↦ by
          have hkC : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          push_cast; field_simp; ring_nf
  have hLHS : 2 * (c : ℂ) ^ 2 * ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * g₂ ((m + 1 : ℝ) * h) -
      4 * (c : ℂ) ^ 2 * φ P * ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * (θ ((m + 1 : ℝ) * h) : ℂ) =
      ∑' m : ℕ, 2 * (c : ℂ) ^ 2 * (-1 : ℂ) ^ (m + 1) *
        ((φ (P + (m + 1 : ℝ) * h) + φ (P - (m + 1 : ℝ) * h) - 2 * φ P) /
          (((m + 1 : ℝ) * h : ℂ) ^ 2)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hS_g₂.mul_left _).tsum_sub (hS_θ.mul_left _)]
    refine tsum_congr fun m ↦ ?_
    calc 2 * (c : ℂ) ^ 2 * ((-1 : ℂ) ^ (m + 1) * g₂ ((m + 1 : ℝ) * h)) -
          4 * (c : ℂ) ^ 2 * φ P * ((-1 : ℂ) ^ (m + 1) * (θ ((m + 1 : ℝ) * h) : ℂ))
        = 2 * (c : ℂ) ^ 2 * (-1 : ℂ) ^ (m + 1) *
            (g₂ ((m + 1 : ℝ) * h) - 2 * φ P * (θ ((m + 1 : ℝ) * h) : ℂ)) := by ring
      _ = _ := by rw [hdecomp _ (mul_pos (by positivity : 0 < (m : ℝ) + 1) hh)]; push_cast; ring_nf
  have hRHS_pos : Summable fun m : ℕ ↦ 2 * (c : ℂ) ^ 2 * (-1 : ℂ) ^ (m + 1) *
      ((φ (P + (m + 1 : ℝ) * h) + φ (P - (m + 1 : ℝ) * h)) / (((m + 1 : ℝ) * h : ℂ) ^ 2)) := by
    refine summable_of_ne_finset_zero
      (s := Finset.range (Nat.ceil ((R + |P|) / h) + 1)) fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    have hmR : R + |P| ≤ |(m + 1 : ℝ) * h| := by
      rw [abs_of_pos (mul_pos (by positivity : 0 < (m : ℝ) + 1) hh)]
      exact (div_le_iff₀ hh).1 ((Nat.le_ceil _).trans
        (by exact_mod_cast (by omega : ⌈(R + |P|) / h⌉₊ ≤ m + 1)))
    have hbd := abs_add_sub_ge_of_abs_ge hmR
    rw [hR _ hbd.2, hR _ hbd.1]; simp
  have hRHS_const : Summable fun m : ℕ ↦ 2 * (c : ℂ) ^ 2 * (-1 : ℂ) ^ (m + 1) *
      ((-2 * φ P) / (((m + 1 : ℝ) * h : ℂ) ^ 2)) := by
    refine ((Complex.ofRealCLM.hasSum hasSum_neg_one_pow_div_sq).summable.mul_left
      (-(4 * (c : ℂ) ^ 2 * φ P / (h : ℂ) ^ 2))).congr fun k ↦ ?_
    have hkC : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [Complex.ofRealCLM_apply]; push_cast; field_simp; ring_nf
  have hRHS : ∑' m : ℤ, boxMoment L 2 m * φ (P - (m : ℝ) * h) = boxMoment L 2 0 * φ P +
      ∑' m : ℕ, 2 * (c : ℂ) ^ 2 * (-1 : ℂ) ^ (m + 1) *
        ((φ (P + (m + 1 : ℝ) * h) + φ (P - (m + 1 : ℝ) * h)) / (((m + 1 : ℝ) * h : ℂ) ^ 2)) := by
    rw [tsum_int_split (summable_int_mul_comp (boxMoment L 2) P hh hR)]
    simp only [Int.cast_zero, zero_mul, sub_zero]; congr 1; refine tsum_congr fun k ↦ ?_
    rw [boxMoment_two hL (k + 1), boxMoment_two hL (-(k + 1)),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
      neg_one_zpow_neg_nat, neg_one_zpow_nat_succ]
    have hkC : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [h]; push_cast; field_simp; ring_nf
  rw [Function.comp_apply, hLHS, hRHS, hzeta_alt, add_comm, ← hRHS_pos.tsum_add hRHS_const]
  refine tsum_congr fun m ↦ ?_
  have hm0 : (((m + 1 : ℝ) * h : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hh0)
  field_simp [hm0]; ring_nf

end Limits

end Fourier
