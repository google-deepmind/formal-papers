/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.StripBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weiss Zero-Free Region and Lagarias–Odlyzko Band Zero Counts for Hecke `L`-Functions

This module combines the analytic strip, band-count, and Hadamard zero-retaining bounds from
`StripBounds.lean` with termwise logarithmic-derivative positivity inequalities and the four-case
Weiss zero-free region argument to establish the complete Part 3 theorem unconditionally from a
parametric Hecke–Tate analytic-continuation hypothesis `hHT` for primitive ray class characters:

1. **Positivity on `Re s > 1`**: `3-4-1` inequality, four-character real inequality
   `1 + χ₁ + χ₂ + χ₁χ₂ ≥ 0`, `1 + χ ≥ 0`, and trivial positivity.
2. **Complex characters** (`χ ^ 2 ≠ 1`): `3-4-1` de la Vallée Poussin argument at `σ = 1 + δ`.
3. **Real characters, large imaginary part** (`χ ^ 2 = 1`, `|Im ρ| ≥ 4 δ`): `3-4-1` with small
   pole contributions at `s = σ + i γ` and `s = σ + 2 i γ`.
4. **Real characters, small nonzero imaginary part** (`χ ^ 2 = 1`, `0 < |Im ρ| < 4 δ`): pairing
   the conjugate zeros `ρ, conj ρ` at real `σ = 1 + 10 δ`.
5. **Real characters, real zeros** (`χ ^ 2 = 1`, `Im ρ = 0`): at most one real zero in the
   region across all characters `χ mod 𝔪`, and that exceptional zero `β₁` is simple (`deriv ≠ 0`).

## Main results

* `TauCeti.LFunctions.weiss_zero_free_region_and_band_counts`: Lagarias–Odlyzko band zero counts,
  `Re s = -1 / 2` logarithmic-derivative bound, `[-1 / 2, 0] \ {0}` nonvanishing, origin order
  bound `≤ [K : ℚ]`, and the full Weiss zero-free region with at most one simple real exceptional
  zero.
-/

public noncomputable section

open Complex Filter IsDedekindDomain Metric Set Topology
open scoped BigOperators NumberField Real

namespace TauCeti.LFunctions

open PaperLib.LSeries

/-! ### 1. Termwise Positivity Inequalities for Ray Class `L`-Series on `Re s > 1` -/

private lemma rayClassCharacter_prime_value {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    (P : HeightOneSpectrum (𝓞 K)) :
    (P ∈ 𝔪.support → χ.toUnitaryIdealWeight.val P.asIdeal = 0) ∧
    (P ∉ 𝔪.support → ‖χ.toUnitaryIdealWeight.val P.asIdeal‖ = 1) := by
  constructor
  · intro hP
    rw [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
      ← TauCeti.MultiplicativeIdealWeight.mem_badPrimes,
      GlobalNumberFields.RayClassCharacter.badPrimes_toMultiplicativeIdealWeight]
    exact hP
  · intro hP
    have hbad : P ∉ χ.toUnitaryIdealWeight.val.badPrimes := by
      rw [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
        GlobalNumberFields.RayClassCharacter.badPrimes_toMultiplicativeIdealWeight]
      exact hP
    exact χ.toUnitaryIdealWeight.property P hbad

private lemma rayClassCharacter_one_prime_val {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {P : HeightOneSpectrum (𝓞 K)} (hP : P ∉ 𝔪.support) :
    (1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight.val P.asIdeal = 1 := by
  have hgood : Ideal.IsPrimeTo P.asIdeal 𝔪.support :=
    Ideal.isPrimeTo_asIdeal_iff.mpr (by simpa using hP)
  rw [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
    GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hgood,
    GlobalNumberFields.RayClassCharacter.onIdeals_apply, MonoidHom.one_apply, Units.val_one]

private lemma rayClassCharacter_mul_prime_val {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ₁ χ₂ : GlobalNumberFields.RayClassCharacter 𝔪)
    (P : HeightOneSpectrum (𝓞 K)) :
    (χ₁ * χ₂).toUnitaryIdealWeight.val P.asIdeal =
      χ₁.toUnitaryIdealWeight.val P.asIdeal * χ₂.toUnitaryIdealWeight.val P.asIdeal := by
  rw [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
    GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
    GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
    GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_mul,
    TauCeti.MultiplicativeIdealWeight.mul_apply]

private lemma rayClassCharacter_prime_re_eq {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) (σ t : ℝ) :
    ((χ.toUnitaryIdealWeight.val P.asIdeal /
        (Ideal.absNorm P.asIdeal : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ (e + 1)).re =
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * σ) *
        ((χ.toUnitaryIdealWeight.val P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * Complex.I))) ^ (e + 1)).re := by
  have hNpos : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) :=
    lt_of_lt_of_le zero_lt_two (TauCeti.two_le_absNorm_asIdeal_real P)
  have hN0 : (Ideal.absNorm P.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hNpos.ne')
  have hdiv : (Ideal.absNorm P.asIdeal : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      (((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
    rw [neg_add, Complex.cpow_add _ _ hN0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_neg, ← Complex.ofReal_cpow hNpos.le]
  have hpow_real : (((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) ^ (e + 1) =
      (((Ideal.absNorm P.asIdeal : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 2; ring
  have hrew : (χ.toUnitaryIdealWeight.val P.asIdeal /
        (Ideal.absNorm P.asIdeal : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ (e + 1) =
      (((Ideal.absNorm P.asIdeal : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) *
        (χ.toUnitaryIdealWeight.val P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * Complex.I))) ^ (e + 1) := by
    rw [div_eq_mul_inv, ← Complex.cpow_neg, hdiv,
      show χ.toUnitaryIdealWeight.val P.asIdeal *
        ((((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * Complex.I))) =
        (((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (χ.toUnitaryIdealWeight.val P.asIdeal *
            (Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * Complex.I))) by ring,
      mul_pow, hpow_real]
  rw [hrew, Complex.re_ofReal_mul]

private lemma positivity_three_four_one {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-logDeriv (LSeries (TauCeti.normCoeff K
          ((1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight
            |>.toIdealArithmeticFunction)))
          (σ : ℂ)).re +
        4 * (-logDeriv (LSeries (TauCeti.normCoeff K
            χ.toUnitaryIdealWeight.toIdealArithmeticFunction))
          ((σ : ℂ) + (t : ℂ) * Complex.I)).re +
        (-logDeriv (LSeries (TauCeti.normCoeff K
            (χ ^ 2).toUnitaryIdealWeight.toIdealArithmeticFunction))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re := by
  obtain ⟨hS1, hE1⟩ := re_neg_logDeriv_LSeries_eq_tsum
    (1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight (s := (σ : ℂ)) (by simpa)
  obtain ⟨hS2, hE2⟩ := re_neg_logDeriv_LSeries_eq_tsum χ.toUnitaryIdealWeight
    (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ])
  obtain ⟨hS3, hE3⟩ := re_neg_logDeriv_LSeries_eq_tsum (χ ^ 2).toUnitaryIdealWeight
    (s := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) (by simp [hσ])
  rw [hE1, hE2, hE3, ← tsum_mul_left, ← tsum_mul_left,
    ← (hS1.mul_left 3).tsum_add (hS2.mul_left 4),
    ← ((hS1.mul_left 3).add (hS2.mul_left 4)).tsum_add hS3]
  refine tsum_nonneg fun pe ↦ ?_
  have hlog_nn : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) :=
    Real.log_nonneg (one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real pe.1))
  by_cases hP : pe.1 ∈ 𝔪.support
  · rw [(rayClassCharacter_prime_value (1 : GlobalNumberFields.RayClassCharacter 𝔪) pe.1).1 hP,
      (rayClassCharacter_prime_value χ pe.1).1 hP,
      (rayClassCharacter_prime_value (χ ^ 2) pe.1).1 hP]
    simp
  · have hre1 := rayClassCharacter_prime_re_eq
      (1 : GlobalNumberFields.RayClassCharacter 𝔪) pe.1 pe.2 σ 0
    have hre2 := rayClassCharacter_prime_re_eq χ pe.1 pe.2 σ t
    have hre3 := rayClassCharacter_prime_re_eq (χ ^ 2) pe.1 pe.2 σ (2 * t)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, neg_zero, Complex.cpow_zero,
      mul_one] at hre1
    rw [hre1, hre2, hre3]
    set r : ℝ := Real.log (Ideal.absNorm pe.1.asIdeal) *
      (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ)
    have hr_nn : 0 ≤ r := mul_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    set z : ℂ := (χ.toUnitaryIdealWeight.val pe.1.asIdeal *
      (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((t : ℂ) * Complex.I))) ^ (pe.2 + 1)
    have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) :=
      lt_of_lt_of_le zero_lt_two (TauCeti.two_le_absNorm_asIdeal_real pe.1)
    have hN0 : (Ideal.absNorm pe.1.asIdeal : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by exact_mod_cast hNpos.ne')
    have hz_norm : ‖z‖ = 1 := by
      have hcpow : ‖(Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((t : ℂ) * Complex.I))‖ = 1 := by
        rw [show (Ideal.absNorm pe.1.asIdeal : ℂ) = ((Ideal.absNorm pe.1.asIdeal : ℝ) : ℂ) from rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hNpos]; simp
      rw [norm_pow, norm_mul, (rayClassCharacter_prime_value χ pe.1).2 hP, hcpow, mul_one, one_pow]
    have hsq_eq : ((χ ^ 2).toUnitaryIdealWeight.val pe.1.asIdeal *
        (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * Complex.I))) ^ (pe.2 + 1) =
        z ^ 2 := by
      have hwsq : (χ ^ 2).toUnitaryIdealWeight.val pe.1.asIdeal =
          (χ.toUnitaryIdealWeight.val pe.1.asIdeal) ^ 2 := by
        rw [sq, rayClassCharacter_mul_prime_val, ← sq]
      have hcp : (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * Complex.I)) =
          ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((t : ℂ) * Complex.I))) ^ 2 := by
        rw [sq, ← Complex.cpow_add _ _ hN0]; congr 1; push_cast; ring
      rw [hwsq, hcp, ← mul_pow, ← pow_mul, mul_comm 2 (pe.2 + 1), pow_mul]
    have hnormsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz_norm, one_pow, Complex.normSq_apply] at this; linarith
    have htrig : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by rw [sq, Complex.mul_re]; nlinarith
    rw [hsq_eq, rayClassCharacter_one_prime_val hP, one_pow, Complex.one_re, mul_one]
    have hcomb : 3 * (Real.log (Ideal.absNorm pe.1.asIdeal) *
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ)) +
        4 * (Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) * z.re)) +
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) * (z ^ 2).re) =
        r * (3 + 4 * z.re + (z ^ 2).re) := by dsimp only [r]; ring
    rw [hcomb]
    exact mul_nonneg hr_nn htrig

private lemma realChar_prime_val_eq_one_or_neg_one {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪}
    (hreal : χ ^ 2 = 1) (P : HeightOneSpectrum (𝓞 K)) (hP : P ∉ 𝔪.support) :
    χ.toUnitaryIdealWeight.val P.asIdeal = 1 ∨ χ.toUnitaryIdealWeight.val P.asIdeal = -1 := by
  have hsq : (χ.toUnitaryIdealWeight.val P.asIdeal) ^ 2 = 1 := by
    rw [sq, ← rayClassCharacter_mul_prime_val, ← sq, hreal]
    exact rayClassCharacter_one_prime_val hP
  exact sq_eq_one_iff.mp hsq

private lemma positivity_four_real {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {χ₁ χ₂ : GlobalNumberFields.RayClassCharacter 𝔪}
    (hreal₁ : χ₁ ^ 2 = 1) (hreal₂ : χ₂ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (LSeries (TauCeti.normCoeff K
          ((1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight
            |>.toIdealArithmeticFunction)))
          (σ : ℂ)).re +
        (-logDeriv (LSeries (TauCeti.normCoeff K
            χ₁.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re +
        (-logDeriv (LSeries (TauCeti.normCoeff K
            χ₂.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re +
        (-logDeriv (LSeries (TauCeti.normCoeff K
            (χ₁ * χ₂).toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re := by
  obtain ⟨hS0, hE0⟩ := re_neg_logDeriv_LSeries_eq_tsum
    (1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight (s := (σ : ℂ)) (by simpa)
  obtain ⟨hS1, hE1⟩ := re_neg_logDeriv_LSeries_eq_tsum χ₁.toUnitaryIdealWeight
    (s := (σ : ℂ)) (by simpa)
  obtain ⟨hS2, hE2⟩ := re_neg_logDeriv_LSeries_eq_tsum χ₂.toUnitaryIdealWeight
    (s := (σ : ℂ)) (by simpa)
  obtain ⟨hS3, hE3⟩ := re_neg_logDeriv_LSeries_eq_tsum (χ₁ * χ₂).toUnitaryIdealWeight
    (s := (σ : ℂ)) (by simpa)
  rw [hE0, hE1, hE2, hE3, ← hS0.tsum_add hS1, ← (hS0.add hS1).tsum_add hS2,
    ← ((hS0.add hS1).add hS2).tsum_add hS3]
  refine tsum_nonneg fun pe ↦ ?_
  have hlog_nn : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) :=
    Real.log_nonneg (one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real pe.1))
  by_cases hP : pe.1 ∈ 𝔪.support
  · rw [(rayClassCharacter_prime_value (1 : GlobalNumberFields.RayClassCharacter 𝔪) pe.1).1 hP,
      (rayClassCharacter_prime_value χ₁ pe.1).1 hP,
      (rayClassCharacter_prime_value χ₂ pe.1).1 hP,
      (rayClassCharacter_prime_value (χ₁ * χ₂) pe.1).1 hP]; simp
  · have hre0 := rayClassCharacter_prime_re_eq
      (1 : GlobalNumberFields.RayClassCharacter 𝔪) pe.1 pe.2 σ 0
    have hre1 := rayClassCharacter_prime_re_eq χ₁ pe.1 pe.2 σ 0
    have hre2 := rayClassCharacter_prime_re_eq χ₂ pe.1 pe.2 σ 0
    have hre3 := rayClassCharacter_prime_re_eq (χ₁ * χ₂) pe.1 pe.2 σ 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, neg_zero, Complex.cpow_zero,
      mul_one] at hre0 hre1 hre2 hre3
    rw [hre0, hre1, hre2, hre3, rayClassCharacter_one_prime_val hP, one_pow, Complex.one_re,
      mul_one, rayClassCharacter_mul_prime_val, mul_pow]
    have hge : 0 ≤ 1 + (χ₁.toUnitaryIdealWeight.val pe.1.asIdeal ^ (pe.2 + 1)).re +
        (χ₂.toUnitaryIdealWeight.val pe.1.asIdeal ^ (pe.2 + 1)).re +
        (χ₁.toUnitaryIdealWeight.val pe.1.asIdeal ^ (pe.2 + 1) *
          χ₂.toUnitaryIdealWeight.val pe.1.asIdeal ^ (pe.2 + 1)).re := by
      rcases realChar_prime_val_eq_one_or_neg_one hreal₁ pe.1 hP with ha | ha <;>
        rcases realChar_prime_val_eq_one_or_neg_one hreal₂ pe.1 hP with hb | hb
      · rw [ha, hb]; norm_num
      · rw [ha, hb, one_pow, one_mul]
        rcases neg_one_pow_eq_or ℂ (pe.2 + 1) with hp | hp <;> rw [hp] <;> norm_num
      · rw [ha, hb, one_pow, mul_one]
        rcases neg_one_pow_eq_or ℂ (pe.2 + 1) with hp | hp <;> rw [hp] <;> norm_num
      · rw [ha, hb]
        rcases neg_one_pow_eq_or ℂ (pe.2 + 1) with hp | hp <;> rw [hp] <;> norm_num
    have hr_nn : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) *
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) :=
      mul_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    nlinarith

private lemma positivity_one_add_real {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪}
    (hreal : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (LSeries (TauCeti.normCoeff K
          ((1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight
            |>.toIdealArithmeticFunction)))
          (σ : ℂ)).re +
        (-logDeriv (LSeries (TauCeti.normCoeff K
            χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re := by
  have h := positivity_four_real (χ₁ := χ) (χ₂ := 1) hreal (by simp) hσ
  rw [mul_one] at h; linarith

private lemma positivity_trivial {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (LSeries (TauCeti.normCoeff K
          ((1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight
            |>.toIdealArithmeticFunction)))
          (σ : ℂ)).re := by
  have h := positivity_one_add_real (χ := (1 : GlobalNumberFields.RayClassCharacter 𝔪))
    (by simp) hσ
  linarith

/-! ### 2. Four-Case Weiss Zero-Free Region Arguments -/

private lemma one_le_log_abs_add_three_zfr (t : ℝ) : (1 : ℝ) ≤ Real.log (|t| + 3) := by
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he
    _ ≤ Real.log (|t| + 3) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])

private lemma weiss_zfr_complex_char {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    {A L : ℝ} (hA : 1 ≤ A) (hL1 : 1 ≤ L) {ρ : ℂ} (hρ : ρ ∈ criticalStrip)
    (hB1 : ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
        ((1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight
          |>.toIdealArithmeticFunction)))
        (σ : ℂ)).re ≤ (σ - 1)⁻¹ + A * L)
    (hB2 : ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          χ.toUnitaryIdealWeight.toIdealArithmeticFunction))
        ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤ A * L - (σ - ρ.re)⁻¹)
    (hB3 : ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          (χ ^ 2).toUnitaryIdealWeight.toIdealArithmeticFunction))
        ((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * Complex.I)).re ≤ A * L) :
    (1 / (9600 * A)) / L ≤ 1 - ρ.re := by
  rw [mem_criticalStrip_iff] at hρ
  set δ : ℝ := (1 / (640 * A)) / L
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := by
    dsimp only [δ]; rw [div_div, one_div]; exact inv_le_one_of_one_le₀ (by nlinarith)
  set σ : ℝ := 1 + δ
  have hpos := positivity_three_four_one χ (by linarith : 1 < σ) ρ.im
  have hb1 := hB1 σ (by linarith) (by linarith)
  have hb2 := hB2 σ (by linarith) (by linarith)
  have hb3 := hB3 σ (by linarith) (by linarith)
  rw [show σ - 1 = δ by dsimp only [σ]; ring] at hb1
  rw [show σ - ρ.re = δ + (1 - ρ.re) by dsimp only [σ]; ring] at hb2
  have h8AL : 8 * A * L = (1 / 80) * δ⁻¹ := by dsimp only [δ]; field_simp; ring
  have hcomb : 4 * (δ + (1 - ρ.re))⁻¹ ≤ (3 + 1 / 80) * δ⁻¹ := by linarith
  have hden_pos : 0 < δ + (1 - ρ.re) := by linarith [hρ.2]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hδ_pos.le) hden_pos.le
  have hl : δ * (4 * (δ + (1 - ρ.re))⁻¹) * (δ + (1 - ρ.re)) = 4 * δ := by field_simp
  have hr : δ * ((3 + 1 / 80) * δ⁻¹) * (δ + (1 - ρ.re)) = (3 + 1 / 80) * (δ + (1 - ρ.re)) := by
    field_simp
  have heq : (1 / (9600 * A)) / L = (1 / 15) * δ := by dsimp only [δ]; ring
  linarith

private lemma weiss_zfr_real_char_nonzero_im {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪}
    (hreal : χ ^ 2 = 1) {A L : ℝ} (hA : 1 ≤ A) (hL1 : 1 ≤ L) {ρ : ℂ} (hρ : ρ ∈ criticalStrip)
    (hB1 : ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
        ((1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight
          |>.toIdealArithmeticFunction)))
        (σ : ℂ)).re ≤ (σ - 1)⁻¹ + A * L)
    (hB2 : ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          χ.toUnitaryIdealWeight.toIdealArithmeticFunction))
        ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + ρ.im ^ 2) + A * L - (σ - ρ.re)⁻¹)
    (hB3 : ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          (χ ^ 2).toUnitaryIdealWeight.toIdealArithmeticFunction))
        ((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * Complex.I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + (2 * ρ.im) ^ 2) + A * L)
    (hB_real1 : χ = 1 → ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
        (σ - 1)⁻¹ + A * L - 2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2))
    (hB_real0 : χ ≠ 1 → ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
        A * L - 2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2)) :
    (1 / (9600 * A)) / L ≤ 1 - ρ.re := by
  rw [mem_criticalStrip_iff] at hρ
  set δ : ℝ := (1 / (640 * A)) / L
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 640 := by
    dsimp only [δ]; rw [div_div, one_div, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  by_cases hlarge : 4 * δ ≤ |ρ.im|
  · set σ : ℝ := 1 + δ
    have hpos := positivity_three_four_one χ (by linarith : 1 < σ) ρ.im
    have hb1 := hB1 σ (by linarith) (by linarith)
    have hb2 := hB2 σ (by linarith) (by linarith)
    have hb3 := hB3 σ (by linarith) (by linarith)
    rw [show σ - 1 = δ by dsimp only [σ]; ring] at hb1 hb2 hb3
    rw [show σ - ρ.re = δ + (1 - ρ.re) by dsimp only [σ]; ring] at hb2
    have him2 : 16 * δ ^ 2 ≤ ρ.im ^ 2 := by
      have : (4 * δ) ^ 2 ≤ |ρ.im| ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_abs]; exact hlarge)
      rw [sq_abs] at this; linarith
    have hmul16 : 16 * δ ≤ ρ.im ^ 2 * δ⁻¹ := by rw [le_mul_inv_iff₀ hδ_pos]; nlinarith
    have hpole2 : δ / (δ ^ 2 + ρ.im ^ 2) ≤ (1 / 17) * δ⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have hrew : (1 / 17) * δ⁻¹ * (δ ^ 2 + ρ.im ^ 2) = (1 / 17) * (δ + ρ.im ^ 2 * δ⁻¹) := by
        field_simp
      linarith
    have hpole3 : δ / (δ ^ 2 + (2 * ρ.im) ^ 2) ≤ (1 / 65) * δ⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have hrew : (1 / 65) * δ⁻¹ * (δ ^ 2 + (2 * ρ.im) ^ 2) =
          (1 / 65) * (δ + 4 * ρ.im ^ 2 * δ⁻¹) := by field_simp; ring
      linarith
    have h8AL : 8 * A * L = (1 / 80) * δ⁻¹ := by dsimp only [δ]; field_simp; ring
    have hpos_inv : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
    have hcomb : 4 * (δ + (1 - ρ.re))⁻¹ ≤ (15 / 4) * δ⁻¹ := by linarith
    have hden_pos : 0 < δ + (1 - ρ.re) := by linarith [hρ.2]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hδ_pos.le) hden_pos.le
    have hl : δ * (4 * (δ + (1 - ρ.re))⁻¹) * (δ + (1 - ρ.re)) = 4 * δ := by field_simp
    have hr : δ * ((15 / 4) * δ⁻¹) * (δ + (1 - ρ.re)) = (15 / 4) * (δ + (1 - ρ.re)) := by
      field_simp
    have heq : (1 / (9600 * A)) / L = (1 / 15) * δ := by dsimp only [δ]; ring
    linarith
  · push Not at hlarge
    set δ' : ℝ := 10 * δ
    have hδ'_pos : 0 < δ' := by positivity
    set σ : ℝ := 1 + δ'
    have hσ1 : 1 < σ := by linarith
    have hσ2 : σ ≤ 2 := by linarith
    have hsub1 : σ - 1 = δ' := by dsimp only [σ]; ring
    have hσρ : σ - ρ.re = δ' + (1 - ρ.re) := by dsimp only [σ]; ring
    have h2AL : 2 * A * L = (1 / 32) * δ'⁻¹ := by dsimp only [δ', δ]; field_simp; ring
    have hkey : 2 * (δ' + (1 - ρ.re)) / ((δ' + (1 - ρ.re)) ^ 2 + ρ.im ^ 2) ≤ (33 / 32) * δ'⁻¹ := by
      by_cases h1 : χ = 1
      · have hpos := positivity_trivial (𝔪 := 𝔪) hσ1
        have hb := hB_real1 h1 σ hσ1 hσ2
        rw [hsub1, hσρ, h1] at hb
        have hAL_nn : 0 ≤ A * L := by positivity
        linarith
      · have hpos := positivity_one_add_real hreal hσ1
        have hb1 := hB1 σ hσ1 hσ2; rw [hsub1] at hb1
        have hb2 := hB_real0 h1 σ hσ1 hσ2; rw [hσρ] at hb2
        linarith
    have hstep : (1 / 4) * δ' ≤ 1 - ρ.re := by
      by_contra hlt; push Not at hlt
      set u : ℝ := δ' + (1 - ρ.re)
      have hu_lo : δ' < u := by linarith [hρ.2]
      have hu_hi : u < (5 / 4) * δ' := by linarith
      have him_lt : ρ.im ^ 2 < (4 / 25) * u ^ 2 := by
        have h1 : |ρ.im| < (2 / 5) * δ' := by dsimp only [δ']; linarith
        have h2 : ρ.im ^ 2 < ((2 / 5) * δ') ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ.im]
        nlinarith
      have hden_lt : u ^ 2 + ρ.im ^ 2 < (29 / 25) * u ^ 2 := by linarith
      have hlhs_gt : (40 / 29) * δ'⁻¹ < 2 * u / (u ^ 2 + ρ.im ^ 2) := by
        rw [lt_div_iff₀ (by nlinarith)]
        have h1 : (40 / 29) * δ'⁻¹ * ((29 / 25) * u ^ 2) = (8 / 5) * (u * (u * δ'⁻¹)) := by
          field_simp; ring
        have h2 : (40 / 29) * δ'⁻¹ * (u ^ 2 + ρ.im ^ 2) <
            (40 / 29) * δ'⁻¹ * ((29 / 25) * u ^ 2) :=
          mul_lt_mul_of_pos_left hden_lt (by positivity)
        have h3 : u * δ'⁻¹ < 5 / 4 := by rw [mul_inv_lt_iff₀ hδ'_pos]; linarith
        have h4 : (8 / 5) * (u * (u * δ'⁻¹)) < 2 * u := by nlinarith
        linarith
      have hpos_inv : 0 < δ'⁻¹ := inv_pos.mpr hδ'_pos
      linarith
    have heq : (1 / (9600 * A)) / L = (1 / 150) * δ' := by dsimp only [δ', δ]; ring
    linarith

private lemma weiss_zfr_no_two_real_zeros_same_char {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪}
    (hreal : χ ^ 2 = 1) {A L₀ : ℝ} (hA : 1 ≤ A) (hL₀ : 1 ≤ L₀)
    (hB1 : ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
        ((1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight
          |>.toIdealArithmeticFunction)))
        (σ : ℂ)).re ≤ (σ - 1)⁻¹ + A * L₀)
    (hB_two1 : χ = 1 → ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
        (σ - 1)⁻¹ + A * L₀ - 2 * ((σ - 1) + (1 / (9600 * A)) / L₀)⁻¹)
    (hB_two0 : χ ≠ 1 → ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          χ.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
        A * L₀ - 2 * ((σ - 1) + (1 / (9600 * A)) / L₀)⁻¹) : False := by
  set δ₀ : ℝ := (1 / (16 * A)) / L₀
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 := by
    dsimp only [δ₀]; rw [div_div, one_div]; exact inv_le_one_of_one_le₀ (by nlinarith)
  set σ : ℝ := 1 + δ₀
  have hsub1 : σ - 1 = δ₀ := by dsimp only [σ]; ring
  have h2AL : 2 * A * L₀ = (1 / 8) * δ₀⁻¹ := by dsimp only [δ₀]; field_simp; ring
  set c : ℝ := (1 / (9600 * A)) / L₀
  have hkey : 2 * (δ₀ + c)⁻¹ ≤ (9 / 8) * δ₀⁻¹ := by
    by_cases h1 : χ = 1
    · have hpos := positivity_trivial (𝔪 := 𝔪) (by linarith : 1 < σ)
      have hb := hB_two1 h1 σ (by linarith) (by linarith)
      rw [hsub1, h1] at hb
      have hAL_nn : 0 ≤ A * L₀ := by positivity
      linarith
    · have hpos := positivity_one_add_real hreal (by linarith : 1 < σ)
      have hb1 := hB1 σ (by linarith) (by linarith); rw [hsub1] at hb1
      have hb2 := hB_two0 h1 σ (by linarith) (by linarith); rw [hsub1] at hb2
      linarith
  have hc_le : c ≤ (1 / 2) * δ₀ := by
    dsimp only [c, δ₀]; rw [div_le_iff₀ (by positivity)]
    rw [show (1 / 2) * (1 / (16 * A) / L₀) * L₀ = 1 / (32 * A) by field_simp; ring,
      one_div, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hdc_pos : 0 < δ₀ + c := by positivity
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hδ₀_pos.le) hdc_pos.le
  have hl : δ₀ * (2 * (δ₀ + c)⁻¹) * (δ₀ + c) = 2 * δ₀ := by field_simp
  have hr : δ₀ * ((9 / 8) * δ₀⁻¹) * (δ₀ + c) = (9 / 8) * (δ₀ + c) := by field_simp
  linarith

private lemma weiss_zfr_no_two_real_chars {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K}
    {χ₁ χ₂ : GlobalNumberFields.RayClassCharacter 𝔪}
    (hreal₁ : χ₁ ^ 2 = 1) (hreal₂ : χ₂ ^ 2 = 1) (hne : χ₁ ≠ χ₂)
    {A L₀ : ℝ} (hA : 1 ≤ A) (hL₀ : 1 ≤ L₀)
    (hB0 : ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
        ((1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight
          |>.toIdealArithmeticFunction)))
        (σ : ℂ)).re ≤ (σ - 1)⁻¹ + A * L₀)
    (hB1_1 : χ₁ = 1 → ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          χ₁.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
        (σ - 1)⁻¹ + A * L₀ - ((σ - 1) + (1 / (9600 * A)) / L₀)⁻¹)
    (hB1_0 : χ₁ ≠ 1 → ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          χ₁.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
        A * L₀ - ((σ - 1) + (1 / (9600 * A)) / L₀)⁻¹)
    (hB2_1 : χ₂ = 1 → ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          χ₂.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
        (σ - 1)⁻¹ + A * L₀ - ((σ - 1) + (1 / (9600 * A)) / L₀)⁻¹)
    (hB2_0 : χ₂ ≠ 1 → ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          χ₂.toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
        A * L₀ - ((σ - 1) + (1 / (9600 * A)) / L₀)⁻¹)
    (hB12 : χ₁ ≠ 1 → χ₂ ≠ 1 → ∀ (σ : ℝ), 1 < σ → σ ≤ 2 →
      (-logDeriv (LSeries (TauCeti.normCoeff K
          (χ₁ * χ₂).toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤ A * L₀) :
    False := by
  set δ₀ : ℝ := (1 / (16 * A)) / L₀
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 := by
    dsimp only [δ₀]; rw [div_div, one_div]; exact inv_le_one_of_one_le₀ (by nlinarith)
  set σ : ℝ := 1 + δ₀
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have hsub1 : σ - 1 = δ₀ := by dsimp only [σ]; ring
  set c : ℝ := (1 / (9600 * A)) / L₀
  have h4AL : 4 * A * L₀ = (1 / 4) * δ₀⁻¹ := by dsimp only [δ₀]; field_simp; ring
  have hkey : 2 * (δ₀ + c)⁻¹ ≤ (5 / 4) * δ₀⁻¹ := by
    by_cases h1 : χ₁ = 1
    · have h2 : χ₂ ≠ 1 := fun h ↦ hne (h1.trans h.symm)
      have hpos := positivity_one_add_real hreal₂ hσ1
      have hb1 := hB1_1 h1 σ hσ1 hσ2; rw [h1, hsub1] at hb1
      have hb2 := hB2_0 h2 σ hσ1 hσ2; rw [hsub1] at hb2
      have hAL_nn : 0 ≤ A * L₀ := by positivity
      linarith
    · by_cases h2 : χ₂ = 1
      · have hpos := positivity_one_add_real hreal₁ hσ1
        have hb1 := hB1_0 h1 σ hσ1 hσ2; rw [hsub1] at hb1
        have hb2 := hB2_1 h2 σ hσ1 hσ2; rw [h2, hsub1] at hb2
        have hAL_nn : 0 ≤ A * L₀ := by positivity
        linarith
      · have hpos := positivity_four_real hreal₁ hreal₂ hσ1
        have hb0 := hB0 σ hσ1 hσ2; rw [hsub1] at hb0
        have hb1 := hB1_0 h1 σ hσ1 hσ2; rw [hsub1] at hb1
        have hb2 := hB2_0 h2 σ hσ1 hσ2; rw [hsub1] at hb2
        have hb12 := hB12 h1 h2 σ hσ1 hσ2
        linarith
  have hc_le : c ≤ (1 / 2) * δ₀ := by
    dsimp only [c, δ₀]; rw [div_le_iff₀ (by positivity)]
    rw [show (1 / 2) * (1 / (16 * A) / L₀) * L₀ = 1 / (32 * A) by field_simp; ring,
      one_div, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hdc_pos : 0 < δ₀ + c := by positivity
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hδ₀_pos.le) hdc_pos.le
  have hl : δ₀ * (2 * (δ₀ + c)⁻¹) * (δ₀ + c) = 2 * δ₀ := by field_simp
  have hr : δ₀ * ((5 / 4) * δ₀⁻¹) * (δ₀ + c) = (5 / 4) * (δ₀ + c) := by field_simp
  linarith

/-! ### 3. Master Theorem: Weiss Zero-Free Region and Lagarias–Odlyzko Band Zero Counts -/

/-- **Part 3 Master Theorem: Lagarias–Odlyzko band zero counts, `Re s = -1 / 2` logarithmic
derivative bound, `[-1 / 2, 0]` nonvanishing, origin order bound, and full Weiss zero-free region
for Hecke `L`-functions**, proved unconditionally from the Hecke–Tate analytic continuation
hypothesis `hHT`. -/
theorem weiss_zero_free_region_and_band_counts
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData,
        d.degree = Module.finrank ℚ K ∧
        (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
        d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
        (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧
        (∀ ν ∈ d.gammaC, ν = 0) ∧
        (χ.character ≠ 1 → d.polarOrder = 0) ∧
        (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
        d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
        d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
        (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) :
    ∃ (C_LO c_ZFR : ℝ), 0 < C_LO ∧ 0 < c_ZFR ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K),
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (t : ℝ),
          (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
            Set.univ (criticalHorizontalBand t 1) : ℝ) ≤ C_LO *
            (Real.log ((NumberField.discr K).natAbs *
              Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
             (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (t : ℝ),
          ‖-(deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                (-1 / 2 + (t : ℂ) * Complex.I) /
              heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character
                (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤ C_LO *
            (Real.log ((NumberField.discr K).natAbs *
              Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
             (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) ∧
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (s : ℂ),
          -1 / 2 ≤ s.re → s.re ≤ 0 → s ≠ 0 →
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character s ≠ 0) ∧
        (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪),
          analyticOrderNatAt (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) 0 ≤
            Module.finrank ℚ K) ∧
        (∃ exc : Option (GlobalNumberFields.RayClassCharacter 𝔪 × ℝ),
          (∀ χ₁ β₁, exc = some (χ₁, β₁) →
            ClassFieldTheory.IsRealGaloisChar χ₁ ∧
            1 - c_ZFR / Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              (3 : ℝ) ^ Module.finrank ℚ K) < β₁ ∧
            β₁ < 1 ∧
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 ∧
            deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character) (β₁ : ℂ) ≠ 0) ∧
          (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
            ρ ∈ criticalStrip →
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character ρ = 0 →
            (exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0) →
            c_ZFR / Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re)) := by
  obtain ⟨C_LO, A, hC_LO, hA1, hAll⟩ := hecke_strip_and_band_bounds hHT
  set c_ZFR : ℝ := 1 / (9600 * A)
  refine ⟨C_LO, c_ZFR, hC_LO, by positivity, fun K _ _ 𝔪 ↦ ?_⟩
  obtain ⟨hBand, hNegHalf, hNoZero, hOrigin, hDrop, hOneZero, hPairConj, hDouble, hTwoReal⟩ :=
    hAll K 𝔪
  refine ⟨hBand, hNegHalf, hNoZero, hOrigin, ?_⟩
  set Qm : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
    (Module.finrank ℚ K) ^ (Module.finrank ℚ K)
  let Lval : ℝ → ℝ := fun γ ↦ Real.log ((Qm : ℝ) * (|γ| + 3) ^ (Module.finrank ℚ K))
  have hQm1 : 1 ≤ Qm := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
    (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero)))
    (Nat.one_le_pow _ _ Module.finrank_pos)
  have hL_ge1 (γ : ℝ) : 1 ≤ Lval γ := by
    dsimp only [Lval]
    rw [Real.log_mul (Nat.cast_pos.mpr hQm1).ne' (by positivity), Real.log_pow]
    have h1 : 0 ≤ Real.log (Qm : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hQm1)
    have h2 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
    nlinarith [one_le_log_abs_add_three_zfr γ]
  have hL0_eq : Lval 0 = Real.log ((Qm : ℝ) * (3 : ℝ) ^ Module.finrank ℚ K) := by
    dsimp only [Lval]; simp
  have hc_lt1 : c_ZFR / Lval 0 < 1 := by
    rw [div_lt_one (by linarith [hL_ge1 0])]
    have : c_ZFR < 1 := by dsimp only [c_ZFR]; rw [div_lt_one (by positivity)]; linarith
    linarith [hL_ge1 0]
  have hp0 (σ : ℝ) : ((((σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) - 1)⁻¹).re = (σ - 1)⁻¹ := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hB_triv (γ σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
      (-logDeriv (LSeries (TauCeti.normCoeff K
        ((1 : GlobalNumberFields.RayClassCharacter 𝔪).toUnitaryIdealWeight
          |>.toIdealArithmeticFunction)))
        (σ : ℂ)).re ≤ (σ - 1)⁻¹ + A * Lval γ := by
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
      hDrop (1 : GlobalNumberFields.RayClassCharacter 𝔪) (t := 0) (γ := γ) (P := (σ - 1)⁻¹)
        hσ1 hσ2 (by simp) (fun _ ↦ (hp0 σ).symm) (fun h ↦ absurd rfl h)
  have hRealUniqueAndSimple (χ : GlobalNumberFields.RayClassCharacter 𝔪) (hreal : χ ^ 2 = 1)
      {β₁ : ℝ} (hβ₁_lo : 1 - c_ZFR / Lval 0 < β₁) (hβ₁_hi : β₁ < 1)
      (hβ₁_zero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character (β₁ : ℂ) = 0) :
      deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) (β₁ : ℂ) ≠ 0 ∧
      ∀ β₂ : ℝ, 1 - c_ZFR / Lval 0 < β₂ → β₂ < 1 →
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character (β₂ : ℂ) = 0 → β₂ = β₁ := by
    constructor
    · intro hderiv0
      refine weiss_zfr_no_two_real_zeros_same_char hreal hA1 (hL_ge1 0) (hB_triv 0)
        (fun h1 σ hσ1 hσ2 ↦ ?_) (fun h0' σ hσ1 hσ2 ↦ ?_)
      · have hd := hDouble χ (by linarith) hβ₁_hi hβ₁_zero hderiv0 (P := (σ - 1)⁻¹) hσ1 hσ2
          (fun _ ↦ rfl) (fun hn ↦ absurd h1 hn)
        rw [← hL0_eq] at hd
        have hi : ((σ - 1) + c_ZFR / Lval 0)⁻¹ ≤ (σ - β₁)⁻¹ := inv_anti₀ (by linarith) (by linarith)
        linarith
      · have hd := hDouble χ (by linarith) hβ₁_hi hβ₁_zero hderiv0 (P := 0) hσ1 hσ2
          (fun h1 ↦ absurd h1 h0') (fun _ ↦ rfl)
        rw [← hL0_eq, zero_add] at hd
        have hi : ((σ - 1) + c_ZFR / Lval 0)⁻¹ ≤ (σ - β₁)⁻¹ := inv_anti₀ (by linarith) (by linarith)
        linarith
    · intro β₂ hβ₂_lo hβ₂_hi hβ₂_zero
      by_contra hne
      refine weiss_zfr_no_two_real_zeros_same_char hreal hA1 (hL_ge1 0) (hB_triv 0)
        (fun h1 σ hσ1 hσ2 ↦ ?_) (fun h0' σ hσ1 hσ2 ↦ ?_)
      · have hd := hTwoReal χ (by linarith) hβ₁_hi (by linarith) hβ₂_hi (Ne.symm hne)
          hβ₁_zero hβ₂_zero (P := (σ - 1)⁻¹) hσ1 hσ2 (fun _ ↦ rfl) (fun hn ↦ absurd h1 hn)
        rw [← hL0_eq] at hd
        have hi1 : ((σ - 1) + c_ZFR / Lval 0)⁻¹ ≤ (σ - β₁)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith)
        have hi2 : ((σ - 1) + c_ZFR / Lval 0)⁻¹ ≤ (σ - β₂)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith)
        linarith
      · have hd := hTwoReal χ (by linarith) hβ₁_hi (by linarith) hβ₂_hi (Ne.symm hne)
          hβ₁_zero hβ₂_zero (P := 0) hσ1 hσ2 (fun h1 ↦ absurd h1 h0') (fun _ ↦ rfl)
        rw [← hL0_eq, zero_add] at hd
        have hi1 : ((σ - 1) + c_ZFR / Lval 0)⁻¹ ≤ (σ - β₁)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith)
        have hi2 : ((σ - 1) + c_ZFR / Lval 0)⁻¹ ≤ (σ - β₂)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith)
        linarith
  have hRealCharUnique (χ₁ χ₂ : GlobalNumberFields.RayClassCharacter 𝔪)
      (hreal₁ : χ₁ ^ 2 = 1) (hreal₂ : χ₂ ^ 2 = 1) {β₁ β₂ : ℝ}
      (hβ₁_lo : 1 - c_ZFR / Lval 0 < β₁) (hβ₁_hi : β₁ < 1)
      (hβ₁_zero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0)
      (hβ₂_lo : 1 - c_ZFR / Lval 0 < β₂) (hβ₂_hi : β₂ < 1)
      (hβ₂_zero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ₂).character (β₂ : ℂ) = 0) :
      χ₁ = χ₂ := by
    by_contra hne
    have hB_one1 (χ : GlobalNumberFields.RayClassCharacter 𝔪) {β : ℝ}
        (hβ_lo : 1 - c_ZFR / Lval 0 < β) (hβ_hi : β < 1)
        (hβ_zero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character (β : ℂ) = 0)
        (h1 : χ = 1) (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
        (-logDeriv (LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction))
            (σ : ℂ)).re ≤ (σ - 1)⁻¹ + A * Lval 0 - ((σ - 1) + c_ZFR / Lval 0)⁻¹ := by
      have ho := hOneZero χ
        (by rw [mem_criticalStrip_iff]; exact ⟨by simp; linarith, by simp; linarith⟩)
        hβ_zero (t := 0) (γ := 0) (P := (σ - 1)⁻¹) hσ1 hσ2 (by simp)
        (fun _ ↦ (hp0 σ).symm) (fun hn ↦ absurd h1 hn)
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at ho
      have hv : ((((σ : ℂ) - (β : ℂ))⁻¹)).re = (σ - β)⁻¹ := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [hv, show Real.log ((Qm : ℝ) * (|(0 : ℝ)| + 3) ^ Module.finrank ℚ K) = Lval 0 from rfl]
        at ho
      have hi : ((σ - 1) + c_ZFR / Lval 0)⁻¹ ≤ (σ - β)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      linarith
    have hB_one0 (χ : GlobalNumberFields.RayClassCharacter 𝔪) {β : ℝ}
        (hβ_lo : 1 - c_ZFR / Lval 0 < β) (hβ_hi : β < 1)
        (hβ_zero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character (β : ℂ) = 0)
        (h0' : χ ≠ 1) (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
        (-logDeriv (LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction))
            (σ : ℂ)).re ≤ A * Lval 0 - ((σ - 1) + c_ZFR / Lval 0)⁻¹ := by
      have ho := hOneZero χ
        (by rw [mem_criticalStrip_iff]; exact ⟨by simp; linarith, by simp; linarith⟩)
        hβ_zero (t := 0) (γ := 0) (P := 0) hσ1 hσ2 (by simp)
        (fun h1 ↦ absurd h1 h0') (fun _ ↦ rfl)
      simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add] at ho
      have hv : ((((σ : ℂ) - (β : ℂ))⁻¹)).re = (σ - β)⁻¹ := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [hv, show Real.log ((Qm : ℝ) * (|(0 : ℝ)| + 3) ^ Module.finrank ℚ K) = Lval 0 from rfl]
        at ho
      have hi : ((σ - 1) + c_ZFR / Lval 0)⁻¹ ≤ (σ - β)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      linarith
    have hB12 (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
        (-logDeriv (LSeries (TauCeti.normCoeff K
            (χ₁ * χ₂).toUnitaryIdealWeight.toIdealArithmeticFunction)) (σ : ℂ)).re ≤
          A * Lval 0 := by
      have hprod_ne : χ₁ * χ₂ ≠ 1 := fun hmul ↦ hne (by
        calc χ₁ = χ₁ * 1 := (mul_one χ₁).symm
          _ = χ₁ * (χ₁ * χ₂) := by rw [hmul]
          _ = (χ₁ ^ 2) * χ₂ := by rw [sq, mul_assoc]
          _ = χ₂ := by rw [hreal₁, one_mul])
      simpa only [Complex.ofReal_zero, zero_mul, add_zero, zero_add] using
        hDrop (χ₁ * χ₂) (t := 0) (γ := 0) (P := 0) hσ1 hσ2 (by simp)
          (fun h ↦ absurd h hprod_ne) (fun _ ↦ rfl)
    exact weiss_zfr_no_two_real_chars hreal₁ hreal₂ hne hA1 (hL_ge1 0) (hB_triv 0)
      (hB_one1 χ₁ hβ₁_lo hβ₁_hi hβ₁_zero) (hB_one0 χ₁ hβ₁_lo hβ₁_hi hβ₁_zero)
      (hB_one1 χ₂ hβ₂_lo hβ₂_hi hβ₂_zero) (hB_one0 χ₂ hβ₂_lo hβ₂_hi hβ₂_zero) hB12
  classical
  let P : Prop := ∃ (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ : ℝ),
    ClassFieldTheory.IsRealGaloisChar χ₁ ∧ 1 - c_ZFR / Lval 0 < β₁ ∧ β₁ < 1 ∧
    heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0
  refine ⟨if h : P then some (h.choose, h.choose_spec.choose) else none, ?_, ?_⟩
  · intro χ₁ β₁ hexc
    by_cases hP : P
    · simp only [hP, ↓reduceDIte] at hexc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hexc)
      obtain ⟨hreal, hlo, hhi, hzero⟩ := hP.choose_spec.choose_spec
      rw [← hL0_eq]
      exact ⟨hreal, hlo, hhi, hzero,
        (hRealUniqueAndSimple _ ((ClassFieldTheory.isRealGaloisChar_iff _).mp hreal)
          hlo hhi hzero).1⟩
    · simp only [hP, ↓reduceDIte] at hexc; cases hexc
  · intro χ ρ hρ hρ0 hnotexc
    have hρ' := (mem_criticalStrip_iff ρ).mp hρ
    by_cases hreal : χ ^ 2 = 1
    · by_cases him : ρ.im = 0
      · have hnot : (if h : P then some (h.choose, h.choose_spec.choose) else none) ≠
            some (χ, ρ.re) := hnotexc.resolve_right (not_not.mpr him)
        by_contra hlt; push Not at hlt
        have hρ_eq : (ρ.re : ℂ) = ρ := by apply Complex.ext <;> simp [him]
        have hlo : 1 - c_ZFR / Lval 0 < ρ.re := by
          have : 1 - ρ.re < c_ZFR / Lval 0 := by rwa [show Lval 0 = Lval ρ.im by rw [him]]
          linarith
        have hP : P :=
          ⟨χ, ρ.re, (ClassFieldTheory.isRealGaloisChar_iff _).mpr hreal, hlo, hρ'.2,
            by rw [hρ_eq]; exact hρ0⟩
        simp only [hP, ↓reduceDIte] at hnot
        obtain ⟨hreal₁, hlo₁, hhi₁, hzero₁⟩ := hP.choose_spec.choose_spec
        have hreal₁' := (ClassFieldTheory.isRealGaloisChar_iff _).mp hreal₁
        have hχ_eq := hRealCharUnique χ hP.choose hreal hreal₁' hlo hρ'.2
          (by rw [hρ_eq]; exact hρ0) hlo₁ hhi₁ hzero₁
        subst hχ_eq
        have hβ_eq := (hRealUniqueAndSimple _ hreal₁' hlo₁ hhi₁ hzero₁).2 ρ.re hlo hρ'.2
          (by rw [hρ_eq]; exact hρ0)
        exact hnot (congrArg some (Prod.ext rfl hβ_eq.symm))
      · have hp2 (σ : ℝ) : ((((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - 1)⁻¹).re =
            (σ - 1) / ((σ - 1) ^ 2 + ρ.im ^ 2) := by
          rw [Complex.inv_re, Complex.normSq_apply]; simp [sq]
        have hv2 (σ : ℝ) : ((((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - ρ)⁻¹).re = (σ - ρ.re)⁻¹ := by
          have hsub : ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re]
        have hB2 (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
            (-logDeriv (LSeries (TauCeti.normCoeff K
                χ.toUnitaryIdealWeight.toIdealArithmeticFunction))
              ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
              (σ - 1) / ((σ - 1) ^ 2 + ρ.im ^ 2) + A * Lval ρ.im - (σ - ρ.re)⁻¹ := by
          by_cases h1 : χ = 1
          · have ho := hOneZero χ hρ hρ0 (t := ρ.im) (γ := ρ.im)
              (P := (σ - 1) / ((σ - 1) ^ 2 + ρ.im ^ 2)) hσ1 hσ2 (by linarith [abs_nonneg ρ.im])
              (fun _ ↦ (hp2 σ).symm) (fun hn ↦ absurd h1 hn)
            rw [hv2 σ] at ho; exact ho
          · have ho := hOneZero χ hρ hρ0 (t := ρ.im) (γ := ρ.im) (P := 0)
              hσ1 hσ2 (by linarith [abs_nonneg ρ.im]) (fun hc ↦ absurd hc h1) (fun _ ↦ rfl)
            rw [hv2 σ] at ho
            have hnn : 0 ≤ (σ - 1) / ((σ - 1) ^ 2 + ρ.im ^ 2) :=
              div_nonneg (by linarith) (by positivity)
            linarith
        have hB3 (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
            (-logDeriv (LSeries (TauCeti.normCoeff K
                (χ ^ 2).toUnitaryIdealWeight.toIdealArithmeticFunction))
              ((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * Complex.I)).re ≤
              (σ - 1) / ((σ - 1) ^ 2 + (2 * ρ.im) ^ 2) + A * Lval ρ.im := by
          have hp3 : ((((σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * Complex.I) - 1)⁻¹).re =
              (σ - 1) / ((σ - 1) ^ 2 + (2 * ρ.im) ^ 2) := by
            rw [Complex.inv_re, Complex.normSq_apply]; simp [sq]
          exact hDrop (χ ^ 2) (t := 2 * ρ.im) (γ := ρ.im)
            (P := (σ - 1) / ((σ - 1) ^ 2 + (2 * ρ.im) ^ 2)) hσ1 hσ2
            (by rw [abs_mul, abs_of_pos zero_lt_two]) (fun _ ↦ hp3.symm) (fun hn ↦ absurd hreal hn)
        exact weiss_zfr_real_char_nonzero_im hreal hA1 (hL_ge1 ρ.im) hρ (hB_triv ρ.im) hB2 hB3
          (fun h1 σ hσ1 hσ2 ↦ hPairConj χ hreal hρ him hρ0 hσ1 hσ2 (fun _ ↦ rfl)
            (fun hn ↦ absurd h1 hn))
          (fun h0' σ hσ1 hσ2 ↦ by
            simpa only [zero_add] using
              hPairConj χ hreal hρ him hρ0 hσ1 hσ2 (fun h1 ↦ absurd h1 h0') (fun _ ↦ rfl))
    · have hχ1 : χ ≠ 1 := fun hc ↦ hreal (by rw [hc, one_pow])
      have hv2 (σ : ℝ) : ((((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - ρ)⁻¹).re = (σ - ρ.re)⁻¹ := by
        have hsub : ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re]
      refine weiss_zfr_complex_char χ hA1 (hL_ge1 ρ.im) hρ (hB_triv ρ.im) (fun σ hσ1 hσ2 ↦ ?_)
        (fun σ hσ1 hσ2 ↦ ?_)
      · have ho := hOneZero χ hρ hρ0 (t := ρ.im) (γ := ρ.im) (P := 0) hσ1 hσ2
          (by linarith [abs_nonneg ρ.im]) (fun hc ↦ absurd hc hχ1) (fun _ ↦ rfl)
        rw [zero_add, hv2 σ] at ho; exact ho
      · simpa only [zero_add] using hDrop (χ ^ 2) (t := 2 * ρ.im) (γ := ρ.im) (P := 0) hσ1 hσ2
          (by rw [abs_mul, abs_of_pos zero_lt_two]) (fun hc ↦ absurd hc hreal) (fun _ ↦ rfl)

end TauCeti.LFunctions
