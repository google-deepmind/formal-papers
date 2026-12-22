/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.SelbergKernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus

/-!
# Ideal-Norm Selberg–Halász–Montgomery Large Sieve

This module proves the `n`-uniform prime-ideal large sieve inequality for ray class characters
over arbitrary number fields `K`, combining the ideal Selberg sieve weights of `TuranPowerSum`,
the unconditional ratio bound `ρ_K / selbergG K (M ^ A₀) ≤ (Real.log M)⁻¹` of `SelbergRatio`,
and the trapezoid Mellin kernel of `SelbergKernel`.

## Main results

* `TauCeti.LFunctions.selberg_large_sieve_prime_mean`: mean-value estimate for `2 δ`-well-spaced
  ray class character twists over prime ideals in `(M ^ A₁, M ^ A₂]`.
-/

public noncomputable section

open Complex ComplexConjugate Filter IsDedekindDomain MeasureTheory Metric Set Topology
open scoped BigOperators nonZeroDivisors NumberField Real

attribute [local instance] Classical.propDecidable

namespace TauCeti.LFunctions

private lemma continuousOn_mellin_tsum {C_mel : ℝ} (hMellin : MellinPart1Hyp C_mel)
    {K : Type} [Field K] [NumberField K] (f : TauCeti.IdealArithmeticFunction K)
    (hf : ∀ m : ℕ, ‖TauCeti.normCoeff K f m‖ ≤
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re)
    {ND u₁ u₄ : ℝ} (hND : 0 < ND) (hu : u₁ ≤ u₄) (τ : ℝ) :
    ContinuousOn (fun u : ℝ ↦ ∑' m : ℕ, TauCeti.normCoeff K f m *
      (m : ℂ) ^ (-(τ : ℂ) * Complex.I) *
      (Real.exp (-(m : ℝ) / (Real.exp u / ND)) : ℂ)) (uIcc u₁ u₄) := by
  rw [uIcc_of_le hu]
  have hdom := (mellin_one_real_bound hMellin K (Real.exp u₄ / ND)
    (div_pos (Real.exp_pos u₄) hND)).1
  refine continuousOn_tsum (u := fun m ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / (Real.exp u₄ / ND)))
    (fun m ↦ (continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.div (Real.continuous_exp.div_const _)
        fun u ↦ (div_pos (Real.exp_pos u) hND).ne')))).continuousOn)
    hdom (fun m u hu_mem ↦ ?_)
  have hcp : ‖(m : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ ≤ 1 := by
    by_cases hm0 : m = 0
    · subst hm0; by_cases hτ : τ = 0
      · simp [hτ]
      · rw [Nat.cast_zero, Complex.zero_cpow
          (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hτ)) Complex.I_ne_zero),
          norm_zero]; exact zero_le_one
    · rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))]; simp
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-(m : ℝ) / (Real.exp u / ND)) ≤
      Real.exp (-(m : ℝ) / (Real.exp u₄ / ND)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (div_pos (Real.exp_pos u) hND)
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hu_mem.2) hND.le)
  have hnn : 0 ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re := by
    rw [normCoeff_one_eq_natCast, Complex.natCast_re]; exact Nat.cast_nonneg _
  calc ‖TauCeti.normCoeff K f m‖ * ‖(m : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ *
        Real.exp (-(m : ℝ) / (Real.exp u / ND))
      ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * 1 *
          Real.exp (-(m : ℝ) / (Real.exp u₄ / ND)) :=
        mul_le_mul (mul_le_mul (hf m) hcp (norm_nonneg _) hnn)
          hexp (Real.exp_pos _).le (mul_nonneg hnn zero_le_one)
    _ = _ := by ring

private lemma norm_normCoeff_rayClass_le {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) (m : ℕ) :
    ‖TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction m‖ ≤
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re := by
  calc ‖TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction m‖
      ≤ ‖TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m‖ :=
        TauCeti.UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K χ.toUnitaryIdealWeight m
    _ = (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re := by
        rw [TauCeti.normCoeff_one_apply, Complex.norm_natCast, Complex.natCast_re]

/-- **Uniform Selberg–Halász–Montgomery prime-ideal large sieve**: for any `2 δ`-well-spaced
family of ray class characters and ordinates `(χ_r, γ_r)` (`|γ_r| ≤ T`) and any prime-ideal
coefficients `a` supported on `M ^ A₁ < N(P) ≤ M ^ A₂`, the squared `L¹` prime-sum norm is
controlled by the weighted `L²` norm of `a` times
`((A₂ + 1) + 8 / (A₁ (δ log M)²)) |R| + C_err |R|² M^{2 A₀ + 18 - A₁ / 4}`. -/
theorem selberg_large_sieve_prime_mean {C_mel : ℝ} (hC : 0 < C_mel)
    (hMellin : MellinPart1Hyp C_mel) :
    ∃ (A₀ : ℕ) (C_err : ℝ), 1 ≤ A₀ ∧ 0 < C_err ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
        (T A₁ A₂ δ : ℝ),
        1 ≤ T →
        2 ≤ (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K →
        2 * (A₀ : ℝ) ≤ A₁ → A₁ + 1 ≤ A₂ → 0 < δ →
        ∀ {ι : Type*} (R : Finset ι)
        (χ : ι → GlobalNumberFields.RayClassCharacter 𝔪) (γ : ι → ℝ),
        (∀ r ∈ R, |γ r| ≤ T) →
        (∀ r ∈ R, ∀ s ∈ R, r ≠ s → χ r = χ s → 2 * δ ≤ |γ r - γ s|) →
        ∀ (S_P : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ P ∈ S_P,
          ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              T ^ Module.finrank ℚ K) ^ A₁ < (Ideal.absNorm P.asIdeal : ℝ) ∧
          (Ideal.absNorm P.asIdeal : ℝ) ≤
            ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              T ^ Module.finrank ℚ K) ^ A₂) →
        ∀ (a : HeightOneSpectrum (𝓞 K) → ℂ),
        (∑ r ∈ R, ‖∑ P ∈ S_P, a P * (χ r).toMultiplicativeIdealWeight P.asIdeal *
            (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖) ^ 2 ≤
          10 * (∑ P ∈ S_P, (Ideal.absNorm P.asIdeal : ℝ) * ‖a P‖ ^ 2) *
            (((A₂ + 1) + 8 / (A₁ * (δ * Real.log ((((NumberField.discr K).natAbs *
                Ideal.absNorm 𝔪.finitePart *
                (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                T ^ Module.finrank ℚ K)) ^ 2)) * (R.card : ℝ) +
              C_err * (R.card : ℝ) ^ 2 *
                ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
                  (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                  T ^ Module.finrank ℚ K) ^ (2 * (A₀ : ℝ) + 18 - A₁ / 4)) := by
  classical
  obtain ⟨A₀, hA₀1, hG_ratio⟩ := dedekindZeta_residue_div_selbergG_le hC hMellin
  obtain ⟨C_card, hCcard, hcard_le⟩ := idealNormLeFinset_card_le hC hMellin
  refine ⟨A₀, 6250 * C_mel * C_card ^ 2, hA₀1, by positivity, ?_⟩
  intro K _ _ 𝔪 T A₁ A₂ δ hT hM2 hA1 hA2 hδ ι R χ γ hγ hsp S_P hSP a
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  set Q₀ : ℕ := (NumberField.discr K).natAbs * n ^ n
  set M : ℝ := (Q : ℝ) * T ^ n
  set L : ℝ := Real.log M
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hMpos : 0 < M := by linarith
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hM1 : 1 ≤ Ideal.absNorm 𝔪.finitePart :=
    Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)
  have hQ₀_le_Q : (Q₀ : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (show Q₀ ≤ Q by
      dsimp only [Q₀, Q]
      calc (NumberField.discr K).natAbs * n ^ n
          ≤ (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n :=
            Nat.mul_le_mul_right _ (le_mul_of_one_le_right (Nat.zero_le _) hM1))
  have hQ_le_M : (Q : ℝ) ≤ M :=
    le_mul_of_one_le_right (Nat.cast_nonneg Q) (one_le_pow₀ hT)
  have hQ₀_le_M : (Q₀ : ℝ) ≤ M := hQ₀_le_Q.trans hQ_le_M
  set z : ℝ := M ^ A₀
  have hz1 : 1 ≤ z := one_le_pow₀ (by linarith)
  have hA1_pos : 0 < A₁ := by
    have hA0 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀1
    linarith
  set u₁ : ℝ := (A₁ / 2) * L
  set u₂ : ℝ := A₁ * L
  set u₃ : ℝ := (A₂ + 1) * L
  set u₄ : ℝ := (A₂ + 1 + A₁ / 2) * L
  have h12 : u₁ < u₂ := by dsimp only [u₁, u₂]; nlinarith
  have h23 : u₂ ≤ u₃ := by dsimp only [u₂, u₃]; nlinarith
  have h34 : u₃ < u₄ := by dsimp only [u₃, u₄]; nlinarith
  have hR_eq : u₄ - u₃ = u₂ - u₁ := by dsimp only [u₁, u₂, u₃, u₄]; ring
  let c : ι → ℂ := fun r ↦
    let S := ∑ P ∈ S_P, a P * (χ r).toMultiplicativeIdealWeight P.asIdeal *
      (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)
    if S = 0 then 0 else conj S / (‖S‖ : ℂ)
  have hc_norm (r : ι) : ‖c r‖ ≤ 1 := by
    dsimp only [c]; split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hc_pick (r : ι) :
      ‖∑ P ∈ S_P, a P * (χ r).toMultiplicativeIdealWeight P.asIdeal *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ =
      (c r * ∑ P ∈ S_P, a P * (χ r).toMultiplicativeIdealWeight P.asIdeal *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)).re := by
    dsimp only [c]; split_ifs with h0
    · rw [h0]; simp
    · set S := ∑ P ∈ S_P, a P * (χ r).toMultiplicativeIdealWeight P.asIdeal *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)
      have hne : ‖S‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      have heq : conj S / (‖S‖ : ℂ) * S = (‖S‖ : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hne)]
      rw [heq, Complex.ofReal_re]
  let W : (Ideal (𝓞 K))⁰ → ℝ := fun I ↦
    trapKernel u₁ u₂ u₃ u₄ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) *
      (∑ 𝔡 ∈ selbergDivisors K z, if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2
  have hW_nn (I : (Ideal (𝓞 K))⁰) : 0 ≤ W I :=
    mul_nonneg (trapKernel_nonneg h12 h23 h34 _) (sq_nonneg _)
  have hW_prime (P : HeightOneSpectrum (𝓞 K)) (hP : P ∈ S_P) :
      (10 * (Ideal.absNorm P.asIdeal : ℝ))⁻¹ ≤
        W ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ := by
    dsimp only [W]
    have hP_pos : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot))
    have hPz : z < (Ideal.absNorm P.asIdeal : ℝ) := by
      have h1 : M ^ (A₀ : ℝ) ≤ M ^ A₁ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_natCast] at h1
      exact lt_of_le_of_lt h1 (hSP P hP).1
    rw [selbergSieveWeight_prime_eq_one hz1 hPz, one_pow, mul_one]
    refine trapKernel_ge_inv_ten h12 h34 hP_pos ?_ ?_
    · have hlog1 := Real.log_le_log (Real.rpow_pos_of_pos hMpos A₁) (hSP P hP).1.le
      rw [Real.log_rpow hMpos] at hlog1; dsimp only [u₂, L]; linarith
    · have hlog2 := Real.log_le_log hP_pos (hSP P hP).2
      rw [Real.log_rpow hMpos] at hlog2
      have hlog2M : Real.log 2 ≤ L := Real.log_le_log zero_lt_two hM2
      dsimp only [u₃, L]; linarith
  -- Step 1: Halász–Montgomery Cauchy–Schwarz on `S_P`
  have hCS : (∑ r ∈ R, ‖∑ P ∈ S_P, a P * (χ r).toMultiplicativeIdealWeight P.asIdeal *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖) ^ 2 ≤
      10 * (∑ P ∈ S_P, (Ideal.absNorm P.asIdeal : ℝ) * ‖a P‖ ^ 2) *
        (∑ P ∈ S_P, W ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ *
          ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
            (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2) := by
    have hlhs_le : (∑ r ∈ R, ‖∑ P ∈ S_P, a P * (χ r).toMultiplicativeIdealWeight P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖) ≤
        ∑ P ∈ S_P, ‖a P‖ * ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ := by
      calc (∑ r ∈ R, ‖∑ P ∈ S_P, a P * (χ r).toMultiplicativeIdealWeight P.asIdeal *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖)
          = (∑ r ∈ R, ∑ P ∈ S_P, c r * (a P * (χ r).toMultiplicativeIdealWeight P.asIdeal *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I))).re := by
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hc_pick r, Finset.mul_sum]
        _ = (∑ P ∈ S_P, a P * ∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)).re := by
            rw [Finset.sum_comm]; congr 1
            refine Finset.sum_congr rfl fun P _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ ‖∑ P ∈ S_P, a P * ∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ := Complex.re_le_norm _
        _ ≤ ∑ P ∈ S_P, ‖a P * ∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ := norm_sum_le _ _
        _ = ∑ P ∈ S_P, ‖a P‖ * ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ :=
            Finset.sum_congr rfl fun P _ ↦ norm_mul _ _
    have hsplit_P : ∑ P ∈ S_P, ‖a P‖ * ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ≤
        ∑ P ∈ S_P, (Real.sqrt (10 * (Ideal.absNorm P.asIdeal : ℝ)) * ‖a P‖) *
          (Real.sqrt (W ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩) *
            ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖) := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      have hP_pos : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot))
      have h1 : 1 ≤ Real.sqrt (10 * (Ideal.absNorm P.asIdeal : ℝ)) *
          Real.sqrt (W ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩) := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.one_le_sqrt.mpr ?_
        have hW := hW_prime P hP
        have hmul := mul_le_mul_of_nonneg_left hW
          (by positivity : (0 : ℝ) ≤ 10 * (Ideal.absNorm P.asIdeal : ℝ))
        rwa [mul_inv_cancel₀ (by positivity)] at hmul
      calc ‖a P‖ * ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖
          ≤ (Real.sqrt (10 * (Ideal.absNorm P.asIdeal : ℝ)) *
              Real.sqrt (W ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩)) *
            (‖a P‖ * ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖) :=
            le_mul_of_one_le_left (by positivity) h1
        _ = (Real.sqrt (10 * (Ideal.absNorm P.asIdeal : ℝ)) * ‖a P‖) *
            (Real.sqrt (W ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩) *
              ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
                (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖) := by ring
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (hlhs_le.trans hsplit_P) 2
    refine hsq.trans ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_P
      (fun P ↦ Real.sqrt (10 * (Ideal.absNorm P.asIdeal : ℝ)) * ‖a P‖)
      (fun P ↦ Real.sqrt (W ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩) *
        ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖)
    refine hcs.trans (le_of_eq ?_)
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    · refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hW_nn _)]
  -- Step 2: Bound the dual quadratic form via the `Modulus.one` positivity lift and Mellin method
  refine hCS.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let S_I : Finset (Ideal (𝓞 K))⁰ :=
    S_P.map ⟨fun P ↦ ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩,
      fun P₁ P₂ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h)⟩
  have hSP_eq : (∑ P ∈ S_P, W ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ *
        ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2) =
      ∑ I ∈ S_I, W I *
        ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2 := by
    dsimp only [S_I]; rw [Finset.sum_map]; rfl
  rw [hSP_eq]
  have hinf_ne (𝔡₁ 𝔡₂ : Ideal (𝓞 K)) (h1 : 𝔡₁ ∈ selbergDivisors K z)
      (h2 : 𝔡₂ ∈ selbergDivisors K z) : 𝔡₁ ⊓ 𝔡₂ ≠ ⊥ := fun hbot ↦ by
    have hmul := Ideal.sup_mul_inf 𝔡₁ 𝔡₂; rw [hbot, Ideal.mul_bot] at hmul
    exact mul_ne_zero (mem_selbergDivisors.mp h1).1 (mem_selbergDivisors.mp h2).1 hmul.symm
  let innerSum : ι → ι → Ideal (𝓞 K) → Ideal (𝓞 K) → ℝ → ℂ := fun r s 𝔡₁ 𝔡₂ u ↦
    if χ r = χ s then
      (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) *
        ∑' m : ℕ, TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m *
          (m : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) *
          (Real.exp (-(m : ℝ) / (Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ))) : ℂ)
    else
      (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (𝔡₁ ⊓ 𝔡₂) *
        (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) *
        ∑' m : ℕ, TauCeti.normCoeff K
            (χ r * (χ s)⁻¹).toUnitaryIdealWeight.toIdealArithmeticFunction m *
          (m : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) *
          (Real.exp (-(m : ℝ) / (Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ))) : ℂ)
  have hcont_inner (r s : ι) (𝔡₁ : Ideal (𝓞 K)) (h1 : 𝔡₁ ∈ selbergDivisors K z)
      (𝔡₂ : Ideal (𝓞 K)) (h2 : 𝔡₂ ∈ selbergDivisors K z) :
      ContinuousOn (fun u : ℝ ↦ innerSum r s 𝔡₁ 𝔡₂ u) (uIcc u₁ u₄) := by
    have hND_pos : (0 : ℝ) < (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hinf_ne 𝔡₁ 𝔡₂ h1 h2)))
    dsimp only [innerSum]
    split_ifs
    · refine continuousOn_const.mul (continuousOn_mellin_tsum hMellin 1 (fun m ↦ ?_) hND_pos
        (by linarith) (γ r - γ s))
      rw [normCoeff_one_eq_natCast, Complex.norm_natCast, Complex.natCast_re]
    · exact continuousOn_const.mul (continuousOn_mellin_tsum hMellin _
        (norm_normCoeff_rayClass_le (χ r * (χ s)⁻¹)) hND_pos (by linarith) (γ r - γ s))
  have hcont_rhs : ContinuousOn (fun u : ℝ ↦ trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
      (∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
        c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
          innerSum r s 𝔡₁ 𝔡₂ u).re) (uIcc u₁ u₄) :=
    (((continuous_trapWeight h12 h23 h34).mul
      (Real.continuous_exp.comp continuous_neg)).continuousOn).mul
      (Complex.continuous_re.comp_continuousOn
        (continuousOn_finsetSum R fun r _ ↦ continuousOn_finsetSum R fun s _ ↦
          continuousOn_finsetSum (selbergDivisors K z) fun 𝔡₁ h1 ↦
            continuousOn_finsetSum (selbergDivisors K z) fun 𝔡₂ h2 ↦
              continuousOn_const.mul (hcont_inner r s 𝔡₁ h1 𝔡₂ h2)))
  -- Step 2a: Expand the finite sum over `S_I` into the integral of the full ideal sum
  have hQ_le_int : (∑ I ∈ S_I, W I *
        ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2) ≤
      ∫ u in u₁..u₄, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
        (∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
          c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
            innerSum r s 𝔡₁ 𝔡₂ u).re := by
    have hpt (u : ℝ) :
        (∑ I ∈ S_I, Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
          (∑ 𝔡 ∈ selbergDivisors K z,
            if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
          ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2) ≤
        (∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
          c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
            innerSum r s 𝔡₁ 𝔡₂ u).re := by
      have hterm_eq (I : (Ideal (𝓞 K))⁰) :
          Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
            (∑ 𝔡 ∈ selbergDivisors K z,
              if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
            (∑ r ∈ R, ∑ s ∈ R, c r * conj (c s) *
              (if χ r = χ s then (1 : ℂ)
                else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I)).re =
          (∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
            c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
              (if (𝔡₁ ⊓ 𝔡₂) ∣ (I : Ideal (𝓞 K)) then
                (if χ r = χ s then (1 : ℂ)
                  else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
                (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) *
                (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Real.exp u) : ℂ)
              else 0)).re := by
        rw [← Complex.re_ofReal_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [sq, Finset.sum_mul_sum, Complex.ofReal_mul, Complex.ofReal_sum,
          mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun 𝔡₁ _ ↦ ?_
        rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun 𝔡₂ _ ↦ ?_
        have hdvd_iff : (𝔡₁ ⊓ 𝔡₂) ∣ (I : Ideal (𝓞 K)) ↔
            𝔡₁ ∣ (I : Ideal (𝓞 K)) ∧ 𝔡₂ ∣ (I : Ideal (𝓞 K)) := by
          simp only [Ideal.dvd_iff_le, le_inf_iff]
        rw [hdvd_iff, show -(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u) =
          -(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Real.exp u by rw [Real.exp_neg, div_eq_mul_inv]]
        by_cases h1 : 𝔡₁ ∣ (I : Ideal (𝓞 K)) <;> by_cases h2 : 𝔡₂ ∣ (I : Ideal (𝓞 K)) <;>
          simp [h1, h2]; ring_nf
      have hnn_rhs (I : (Ideal (𝓞 K))⁰) :
          0 ≤ Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
            (∑ 𝔡 ∈ selbergDivisors K z,
              if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
            (∑ r ∈ R, ∑ s ∈ R, c r * conj (c s) *
              (if χ r = χ s then (1 : ℂ)
                else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I)).re :=
        le_trans (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_sq_rayClass_sum_le R χ γ c I)
            (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
      have hterm_inner (r s : ι) (𝔡₁ : Ideal (𝓞 K)) (h1 : 𝔡₁ ∈ selbergDivisors K z)
          (𝔡₂ : Ideal (𝓞 K)) (h2 : 𝔡₂ ∈ selbergDivisors K z) :
          Summable (fun I : (Ideal (𝓞 K))⁰ ↦
            if (𝔡₁ ⊓ 𝔡₂) ∣ (I : Ideal (𝓞 K)) then
              (if χ r = χ s then (1 : ℂ)
                else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) *
              (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Real.exp u) : ℂ)
            else 0) ∧
          (∑' I : (Ideal (𝓞 K))⁰,
            if (𝔡₁ ⊓ 𝔡₂) ∣ (I : Ideal (𝓞 K)) then
              (if χ r = χ s then (1 : ℂ)
                else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) *
              (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Real.exp u) : ℂ)
            else 0) = innerSum r s 𝔡₁ 𝔡₂ u := by
        have hne := hinf_ne 𝔡₁ 𝔡₂ h1 h2
        have hm_one := (mellin_one_real_bound hMellin K (Real.exp u) (Real.exp_pos u)).1
        by_cases hχ : χ r = χ s
        · have hts := tsum_ideal_dvd_eq_normCoeff_mellin
            (1 : GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K))
            hne (γ r - γ s) (Real.exp u) (Real.exp_pos u) hm_one
          have hw1 : ∀ J : Ideal (𝓞 K), J ≠ ⊥ →
              (1 : GlobalNumberFields.RayClassCharacter
                (GlobalNumberFields.Modulus.one K)).toMultiplicativeIdealWeight J = 1 :=
            fun J hJ ↦ by
              rw [
                GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
                  _ (by rw [GlobalNumberFields.Modulus.support_one, Finset.coe_empty]
                        exact Ideal.isPrimeTo_empty.mpr hJ)]
              simp
          have hcoeff1 : (1 : GlobalNumberFields.RayClassCharacter
              (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight.toIdealArithmeticFunction =
              (1 : TauCeti.IdealArithmeticFunction K) := by
            rw [GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
              TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
          simp only [hχ, ite_true, innerSum]
          have hfun_eq : (fun I : (Ideal (𝓞 K))⁰ ↦
              if (𝔡₁ ⊓ 𝔡₂) ∣ (I : Ideal (𝓞 K)) then
                (1 : GlobalNumberFields.RayClassCharacter
                  (GlobalNumberFields.Modulus.one K)).toMultiplicativeIdealWeight
                    (I : Ideal (𝓞 K)) *
                (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) *
                (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Real.exp u) : ℂ)
              else 0) =
              fun I : (Ideal (𝓞 K))⁰ ↦
              if (𝔡₁ ⊓ 𝔡₂) ∣ (I : Ideal (𝓞 K)) then
                1 * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) *
                (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) / Real.exp u) : ℂ)
              else 0 := funext fun I ↦ by
            rw [hw1 I.val (mem_nonZeroDivisors_iff_ne_zero.mp I.property)]
          rw [hfun_eq, hw1 (𝔡₁ ⊓ 𝔡₂) hne, hcoeff1, one_mul] at hts
          exact hts
        · have hts := tsum_ideal_dvd_eq_normCoeff_mellin (χ r * (χ s)⁻¹) hne (γ r - γ s)
            (Real.exp u) (Real.exp_pos u) hm_one
          simp only [hχ, ite_false, innerSum]
          exact hts
      have hsumC := summable_sum (s := R) fun r _ ↦ summable_sum (s := R) fun s _ ↦
        summable_sum (s := selbergDivisors K z) fun 𝔡₁ h1 ↦
          summable_sum (s := selbergDivisors K z) fun 𝔡₂ h2 ↦
            (hterm_inner r s 𝔡₁ h1 𝔡₂ h2).1.mul_left
              (c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ))
      have hsum_full : Summable (fun I : (Ideal (𝓞 K))⁰ ↦
          Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
            (∑ 𝔡 ∈ selbergDivisors K z,
              if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
            (∑ r ∈ R, ∑ s ∈ R, c r * conj (c s) *
              (if χ r = χ s then (1 : ℂ)
                else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I)).re) :=
        (Complex.reCLM.summable hsumC).congr fun I ↦ (hterm_eq I).symm
      have htsum_eq : (∑' I : (Ideal (𝓞 K))⁰,
          Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
            (∑ 𝔡 ∈ selbergDivisors K z,
              if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
            (∑ r ∈ R, ∑ s ∈ R, c r * conj (c s) *
              (if χ r = χ s then (1 : ℂ)
                else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I)).re) =
          (∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
            c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
              innerSum r s 𝔡₁ 𝔡₂ u).re := by
        rw [tsum_congr hterm_eq, ← Complex.re_tsum hsumC]
        congr 1
        rw [Summable.tsum_finsetSum fun r _ ↦ summable_sum fun s _ ↦
            summable_sum fun 𝔡₁ h1 ↦ summable_sum fun 𝔡₂ h2 ↦
              (hterm_inner r s 𝔡₁ h1 𝔡₂ h2).1.mul_left _]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Summable.tsum_finsetSum fun s _ ↦ summable_sum fun 𝔡₁ h1 ↦ summable_sum fun 𝔡₂ h2 ↦
            (hterm_inner r s 𝔡₁ h1 𝔡₂ h2).1.mul_left _]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Summable.tsum_finsetSum fun 𝔡₁ h1 ↦ summable_sum fun 𝔡₂ h2 ↦
            (hterm_inner r s 𝔡₁ h1 𝔡₂ h2).1.mul_left _]
        refine Finset.sum_congr rfl fun 𝔡₁ h1 ↦ ?_
        rw [Summable.tsum_finsetSum fun 𝔡₂ h2 ↦ (hterm_inner r s 𝔡₁ h1 𝔡₂ h2).1.mul_left _]
        refine Finset.sum_congr rfl fun 𝔡₂ h2 ↦ ?_
        rw [tsum_mul_left, (hterm_inner r s 𝔡₁ h1 𝔡₂ h2).2]
      calc (∑ I ∈ S_I, Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
              (∑ 𝔡 ∈ selbergDivisors K z,
                if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
              ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
                (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2)
          ≤ ∑ I ∈ S_I, Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
              (∑ 𝔡 ∈ selbergDivisors K z,
                if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
              (∑ r ∈ R, ∑ s ∈ R, c r * conj (c s) *
                (if χ r = χ s then (1 : ℂ)
                  else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
                (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^
                  (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I)).re :=
            Finset.sum_le_sum fun I _ ↦ mul_le_mul_of_nonneg_left
              (norm_sq_rayClass_sum_le R χ γ c I) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        _ ≤ ∑' I : (Ideal (𝓞 K))⁰,
              Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
              (∑ 𝔡 ∈ selbergDivisors K z,
                if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
              (∑ r ∈ R, ∑ s ∈ R, c r * conj (c s) *
                (if χ r = χ s then (1 : ℂ)
                  else (χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (I : Ideal (𝓞 K))) *
                (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^
                  (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I)).re :=
            hsum_full.sum_le_tsum S_I (fun I _ ↦ hnn_rhs I)
        _ = _ := htsum_eq
    have hlhs_int : (∑ I ∈ S_I, W I *
          ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2) =
        ∫ u in u₁..u₄, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
          (∑ I ∈ S_I, Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
            (∑ 𝔡 ∈ selbergDivisors K z,
              if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
            ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2) := by
      have hcontI (I : (Ideal (𝓞 K))⁰) : Continuous (fun u : ℝ ↦
          trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
            (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
              (∑ 𝔡 ∈ selbergDivisors K z,
                if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
              ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
                (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2)) :=
        ((continuous_trapWeight h12 h23 h34).mul (Real.continuous_exp.comp continuous_neg)).mul
          (((Real.continuous_exp.comp
            (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).mul
            continuous_const).mul continuous_const)
      rw [show (fun u : ℝ ↦ trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
            ∑ I ∈ S_I, Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
              (∑ 𝔡 ∈ selbergDivisors K z,
                if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
              ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
                (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2) =
          fun u ↦ ∑ I ∈ S_I, trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
            (Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
              (∑ 𝔡 ∈ selbergDivisors K z,
                if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
              ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
                (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2)
          from funext fun u ↦ Finset.mul_sum _ _ _,
        intervalIntegral.integral_finsetSum fun I _ ↦ (hcontI I).intervalIntegrable u₁ u₄]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      dsimp only [W]; rw [trapKernel_def, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    have hcont_lhs : Continuous (fun u : ℝ ↦ trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
        (∑ I ∈ S_I, Real.exp (-(Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) * Real.exp (-u)) *
          (∑ 𝔡 ∈ selbergDivisors K z,
            if 𝔡 ∣ (I : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
          ‖∑ r ∈ R, c r * (χ r).toMultiplicativeIdealWeight (I : Ideal (𝓞 K)) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖ ^ 2)) :=
      ((continuous_trapWeight h12 h23 h34).mul (Real.continuous_exp.comp continuous_neg)).mul
        (continuous_finsetSum S_I fun I _ ↦
          ((Real.continuous_exp.comp
            (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).mul
            continuous_const).mul continuous_const)
    rw [hlhs_int]
    exact intervalIntegral.integral_mono_on (by linarith)
      (hcont_lhs.intervalIntegrable u₁ u₄) hcont_rhs.intervalIntegrable fun u _ ↦
        mul_le_mul_of_nonneg_left (hpt u)
          (mul_nonneg (trapWeight_nonneg h12 h34 u) (Real.exp_pos _).le)
  -- Step 2b: Split `innerSum` into Main Term + Mellin Error Term
  refine hQ_le_int.trans ?_
  let mainTerm : ι → ι → Ideal (𝓞 K) → Ideal (𝓞 K) → ℝ → ℂ := fun r s 𝔡₁ 𝔡₂ u ↦
    if χ r = χ s then
      (NumberField.dedekindZeta_residue K : ℂ) *
        ((Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)⁻¹ : ℂ) *
        Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) * (u : ℂ))
    else 0
  let errTerm : ι → ι → Ideal (𝓞 K) → Ideal (𝓞 K) → ℝ → ℂ := fun r s 𝔡₁ 𝔡₂ u ↦
    innerSum r s 𝔡₁ 𝔡₂ u - mainTerm r s 𝔡₁ 𝔡₂ u
  have herr_norm (r : ι) (hr : r ∈ R) (s : ι) (hs : s ∈ R) (𝔡₁ : Ideal (𝓞 K))
      (h1 : 𝔡₁ ∈ selbergDivisors K z) (𝔡₂ : Ideal (𝓞 K)) (h2 : 𝔡₂ ∈ selbergDivisors K z)
      (u : ℝ) :
      ‖errTerm r s 𝔡₁ 𝔡₂ u‖ ≤ 3125 * C_mel * M ^ 6 * Real.exp (u / 2) := by
    have hne := hinf_ne 𝔡₁ 𝔡₂ h1 h2
    have hND_ge1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hne))
    have hND_pos : (0 : ℝ) < (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) := by linarith
    have hY_pos : 0 < Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) :=
      div_pos (Real.exp_pos u) hND_pos
    have htau_le : |γ r - γ s| + 3 ≤ 5 * T := by
      have htr : |γ r - γ s| ≤ |γ r| + |γ s| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (γ r) (-(γ s))
      linarith [hγ r hr, hγ s hs]
    have hpow_tau : (|γ r - γ s| + 3) ^ n ≤ 3125 * (Q : ℝ) * T ^ n := by
      have h5 := five_pow_le_mul_pow_self n hn1
      have hnn : ((n ^ n : ℕ) : ℝ) ≤ (Q : ℝ) := by
        have hD1 : 1 ≤ (NumberField.discr K).natAbs :=
          Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
        exact_mod_cast le_mul_of_one_le_left (Nat.zero_le _) (Nat.mul_le_mul hD1 hM1)
      calc (|γ r - γ s| + 3) ^ n ≤ (5 * T) ^ n := pow_le_pow_left₀ (by positivity) htau_le n
        _ = (5 : ℝ) ^ n * T ^ n := mul_pow 5 T n
        _ ≤ (3125 * ((n ^ n : ℕ) : ℝ)) * T ^ n := by gcongr
        _ ≤ (3125 * (Q : ℝ)) * T ^ n := by gcongr
        _ = 3125 * (Q : ℝ) * T ^ n := by ring
    have hsqrt_le : (Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) ^ (1 / 2 : ℝ) ≤
        Real.exp (u / 2) := by
      calc (Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (Real.exp u) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hY_pos.le (div_le_self (Real.exp_pos u).le hND_ge1) (by norm_num)
        _ = Real.exp (u / 2) := by rw [← Real.exp_mul]; ring_nf
    have hcpD : ‖(Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I)‖ = 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hND_pos]; simp
    dsimp only [errTerm, innerSum, mainTerm]
    by_cases hχ : χ r = χ s
    · simp only [hχ, ite_true]
      have hm := (hMellin K (GlobalNumberFields.Modulus.one K) 1 (γ r - γ s)
        (Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) hY_pos).2
      have hcoeff1 : (1 : GlobalNumberFields.RayClassCharacter
          (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight.toIdealArithmeticFunction =
          (1 : TauCeti.IdealArithmeticFunction K) := by
        rw [GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
          TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
      rw [hcoeff1, ite_eq_left rfl, rayClassResidue_modulus_one,
        GlobalNumberFields.Modulus.one_finitePart, Ideal.absNorm_top, mul_one] at hm
      have hmain_eq : (NumberField.dedekindZeta_residue K : ℂ) *
            ((Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)⁻¹ : ℂ) *
            Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) * (u : ℂ)) =
          (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) *
            ((NumberField.dedekindZeta_residue K : ℂ) *
              (((Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) : ℝ) : ℂ) ^
                (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I)) *
              Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I)) := by
        have hcp_div : (((Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) : ℝ) : ℂ) ^
              (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I)) =
            Complex.exp ((1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) * (u : ℂ)) *
              ((Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)⁻¹ : ℂ) *
              ((Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I))⁻¹ := by
          have hlogY : Complex.log (((Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) : ℝ) : ℂ)) =
              (u : ℂ) - (Real.log (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_log hY_pos.le, Real.log_div (Real.exp_pos u).ne' hND_pos.ne',
              Real.log_exp, Complex.ofReal_sub]
          have hlogD : Complex.log (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℂ) =
              (Real.log (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hND_pos.le]
          have hND_exp : ((Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) : ℂ)⁻¹ =
              Complex.exp (-(Real.log (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) : ℂ)) := by
            rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
              Real.exp_log hND_pos]
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY_pos.ne'),
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hND_pos.ne'),
            hlogY, hlogD, ← Complex.exp_neg, hND_exp, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; ring
        have hcp_ne :
            (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hcpD; norm_num at hcpD
        rw [hcp_div]
        set cD := (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℂ) ^ (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I)
        calc (NumberField.dedekindZeta_residue K : ℂ) * ((Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)⁻¹ : ℂ) *
                Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) * (u : ℂ))
            = (NumberField.dedekindZeta_residue K : ℂ) * ((Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)⁻¹ : ℂ) *
                Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) * (u : ℂ)) *
                (cD * cD⁻¹) := by rw [mul_inv_cancel₀ hcp_ne, mul_one]
          _ = _ := by ring
      rw [hmain_eq, ← mul_sub, norm_mul, hcpD, one_mul]
      calc ‖_‖ ≤ C_mel * (Q₀ : ℝ) ^ 5 * (|γ r - γ s| + 3) ^ n *
              (Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) ^ (1 / 2 : ℝ) := hm
        _ ≤ C_mel * (Q : ℝ) ^ 5 * (3125 * (Q : ℝ) * T ^ n) * Real.exp (u / 2) := by gcongr
        _ = 3125 * C_mel * ((Q : ℝ) ^ 5 * M) * Real.exp (u / 2) := by dsimp only [M]; ring
        _ ≤ 3125 * C_mel * (M ^ 5 * M) * Real.exp (u / 2) := by gcongr
        _ = 3125 * C_mel * M ^ 6 * Real.exp (u / 2) := by ring
    · simp only [hχ, ite_false, sub_zero]
      have hne_char : χ r * (χ s)⁻¹ ≠ 1 := fun h ↦ hχ (mul_inv_eq_one.mp h)
      have hm := (hMellin K 𝔪 (χ r * (χ s)⁻¹) (γ r - γ s)
        (Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) hY_pos).2
      rw [ite_eq_right hne_char, sub_zero] at hm
      have hw : ‖(χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (𝔡₁ ⊓ 𝔡₂)‖ ≤ 1 := by
        simpa [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight] using
          (χ r * (χ s)⁻¹).toUnitaryIdealWeight.norm_le_one (𝔡₁ ⊓ 𝔡₂)
      rw [norm_mul, norm_mul, hcpD, mul_one]
      calc ‖(χ r * (χ s)⁻¹).toMultiplicativeIdealWeight (𝔡₁ ⊓ 𝔡₂)‖ * ‖_‖
          ≤ 1 * (C_mel * (Q : ℝ) ^ 5 * (|γ r - γ s| + 3) ^ n *
              (Real.exp u / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul hw hm (norm_nonneg _) zero_le_one
        _ ≤ C_mel * (Q : ℝ) ^ 5 * (3125 * (Q : ℝ) * T ^ n) * Real.exp (u / 2) := by
            rw [one_mul]; gcongr
        _ = 3125 * C_mel * ((Q : ℝ) ^ 5 * M) * Real.exp (u / 2) := by dsimp only [M]; ring
        _ ≤ 3125 * C_mel * (M ^ 5 * M) * Real.exp (u / 2) := by gcongr
        _ = 3125 * C_mel * M ^ 6 * Real.exp (u / 2) := by ring
  let mainF : ℝ → ℝ := fun u ↦ trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
    (∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
      c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
        mainTerm r s 𝔡₁ 𝔡₂ u).re
  let errF : ℝ → ℝ := fun u ↦ trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
    (∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
      c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
        errTerm r s 𝔡₁ 𝔡₂ u).re
  have hsplit_u (u : ℝ) :
      trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
        (∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
          c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
            innerSum r s 𝔡₁ 𝔡₂ u).re = mainF u + errF u := by
    dsimp only [mainF, errF, errTerm]
    rw [← mul_add, ← Complex.add_re]
    congr 2; simp only [← Finset.sum_add_distrib, ← mul_add, add_sub_cancel]
  have hmain_cont : Continuous mainF :=
    ((continuous_trapWeight h12 h23 h34).mul (Real.continuous_exp.comp continuous_neg)).mul
      (Complex.continuous_re.comp (continuous_finsetSum R fun r _ ↦
        continuous_finsetSum R fun s _ ↦ continuous_finsetSum (selbergDivisors K z) fun 𝔡₁ _ ↦
          continuous_finsetSum (selbergDivisors K z) fun 𝔡₂ _ ↦ by
            dsimp only [mainTerm]; split_ifs
            · exact continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
                (continuous_const.mul Complex.continuous_ofReal)))
            · exact continuous_const))
  have herr_int : IntervalIntegrable errF volume u₁ u₄ := by
    have hfull_int : IntervalIntegrable (fun u ↦ mainF u + errF u) volume u₁ u₄ := by
      have heq_f : (fun u ↦ mainF u + errF u) = fun u ↦ trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
          (∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
            c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
              innerSum r s 𝔡₁ 𝔡₂ u).re := funext fun u ↦ (hsplit_u u).symm
      rw [heq_f]; exact hcont_rhs.intervalIntegrable
    simpa only [add_sub_cancel_left] using hfull_int.sub (hmain_cont.intervalIntegrable u₁ u₄)
  rw [intervalIntegral.integral_congr (fun u _ ↦ hsplit_u u),
    intervalIntegral.integral_add (hmain_cont.intervalIntegrable u₁ u₄) herr_int]
  refine add_le_add ?_ ?_
  · -- Main Term bound
    have hmain_diag (u : ℝ) :
        mainF u = (∑ r ∈ R, ∑ s ∈ R, if χ r = χ s then
          c r * conj (c s) *
            ((NumberField.dedekindZeta_residue K / selbergG K z : ℝ) : ℂ) *
            Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
            ((trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
              Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ)))
        else 0).re := by
      dsimp only [mainF]
      rw [← Complex.re_ofReal_mul]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hχ : χ r = χ s
      · simp only [hχ, ite_true, mainTerm]
        have hdiagC : (∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
            ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
              ((Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)⁻¹ : ℂ)) = ((selbergG K z)⁻¹ : ℂ) := by
          rw [← Complex.ofReal_inv, ← sum_selbergWeight_sq_div_absNorm_inf (K := K) hz1,
            Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun 𝔡₁ _ ↦ ?_
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun 𝔡₂ _ ↦ by push_cast; rw [div_eq_mul_inv]
        have hexp_u : (Real.exp (-u) : ℂ) *
            Complex.exp ((1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) * (u : ℂ)) =
            Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
        have hpull : (∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
            c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
              ((NumberField.dedekindZeta_residue K : ℂ) * ((Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)⁻¹ : ℂ) *
                Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) * (u : ℂ)))) =
            (c r * conj (c s) * (NumberField.dedekindZeta_residue K : ℂ) *
              Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) * (u : ℂ))) *
            (∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
              ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
                ((Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)⁻¹ : ℂ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun 𝔡₁ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun 𝔡₂ _ ↦ by ring
        rw [hpull, hdiagC, Complex.ofReal_mul, Complex.ofReal_div]
        calc ((trapWeight u₁ u₂ u₃ u₄ u : ℂ) * (Real.exp (-u) : ℂ)) *
              (c r * conj (c s) * (NumberField.dedekindZeta_residue K : ℂ) *
                Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) * (u : ℂ)) *
                ((selbergG K z)⁻¹ : ℂ))
            = c r * conj (c s) *
                ((NumberField.dedekindZeta_residue K : ℂ) / (selbergG K z : ℂ)) *
                Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
                ((trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
                  ((Real.exp (-u) : ℂ) *
                    Complex.exp ((1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) * (u : ℂ)))) := by
              rw [div_eq_mul_inv]; ring
          _ = _ := by rw [hexp_u]
      · simp [hχ, mainTerm]
    rw [intervalIntegral.integral_congr (fun u _ ↦ hmain_diag u)]
    have hcont_rs (r s : ι) : Continuous (fun u : ℝ ↦ (if χ r = χ s then
        c r * conj (c s) *
          ((NumberField.dedekindZeta_residue K / selbergG K z : ℝ) : ℂ) *
          Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
          ((trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
            Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ)))
        else 0).re) := by
      split_ifs
      · exact Complex.continuous_re.comp (continuous_const.mul
          ((Complex.continuous_ofReal.comp (continuous_trapWeight h12 h23 h34)).mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
      · exact continuous_const
    rw [show (fun u : ℝ ↦ (∑ r ∈ R, ∑ s ∈ R, if χ r = χ s then
            c r * conj (c s) *
              ((NumberField.dedekindZeta_residue K / selbergG K z : ℝ) : ℂ) *
              Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
              ((trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
                Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ)))
          else 0).re) =
        fun u ↦ ∑ r ∈ R, ∑ s ∈ R, (if χ r = χ s then
            c r * conj (c s) *
              ((NumberField.dedekindZeta_residue K / selbergG K z : ℝ) : ℂ) *
              Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
              ((trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
                Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ)))
          else 0).re from funext fun _ ↦ by simp only [Complex.re_sum],
      intervalIntegral.integral_finsetSum fun r _ ↦
        (continuous_finsetSum R fun s _ ↦ hcont_rs r s).intervalIntegrable u₁ u₄]
    have hGr := hG_ratio K M hM2 hQ₀_le_M
    have hGr_nn : 0 ≤ NumberField.dedekindZeta_residue K / selbergG K z :=
      div_nonneg (NumberField.dedekindZeta_residue_pos K).le
        (lt_of_lt_of_le zero_lt_one (one_le_selbergG hz1)).le
    have hrow (r : ι) (hr : r ∈ R) :
        (∫ u in u₁..u₄, ∑ s ∈ R, (if χ r = χ s then
            c r * conj (c s) *
              ((NumberField.dedekindZeta_residue K / selbergG K z : ℝ) : ℂ) *
              Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
              ((trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
                Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ)))
          else 0).re) ≤ (A₂ + 1) + 8 / (A₁ * (δ * L) ^ 2) := by
      rw [intervalIntegral.integral_finsetSum fun s _ ↦ (hcont_rs r s).intervalIntegrable u₁ u₄]
      have hterm_bd (s : ι) (hs : s ∈ R) :
          (∫ u in u₁..u₄, (if χ r = χ s then
              c r * conj (c s) *
                ((NumberField.dedekindZeta_residue K / selbergG K z : ℝ) : ℂ) *
                Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
                ((trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
                  Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ)))
            else 0).re) ≤
          if s = r then A₂ + 1
          else if χ r = χ s then (8 / (A₁ * L ^ 2)) * ((γ r - γ s) ^ 2)⁻¹
          else 0 := by
        by_cases hχ : χ r = χ s
        · simp only [hχ, ite_true]
          have hint_eq : (∫ u in u₁..u₄,
              (c r * conj (c s) *
                ((NumberField.dedekindZeta_residue K / selbergG K z : ℝ) : ℂ) *
                Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
                ((trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
                  Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ)))).re) =
              (c r * conj (c s) *
                ((NumberField.dedekindZeta_residue K / selbergG K z : ℝ) : ℂ) *
                Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
                ∫ u in u₁..u₄, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
                  Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ))).re := by
            have hcont_c : Continuous (fun u : ℝ ↦
                c r * conj (c s) *
                  ((NumberField.dedekindZeta_residue K / selbergG K z : ℝ) : ℂ) *
                  Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
                  ((trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
                    Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ)))) :=
              continuous_const.mul ((Complex.continuous_ofReal.comp
                (continuous_trapWeight h12 h23 h34)).mul
                (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
            have hre_comm :=
              Complex.reCLM.intervalIntegral_comp_comm
                (hcont_c.intervalIntegrable (μ := volume) u₁ u₄)
            simp only [Complex.reCLM_apply] at hre_comm
            rw [hre_comm, intervalIntegral.integral_const_mul]
          rw [hint_eq]
          have hGamma_le : ‖Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
            have hre : 0 < (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I).re := by simp
            rw [Complex.Gamma_eq_integral hre, Complex.GammaIntegral]
            calc ‖∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) : ℂ) *
                    (x : ℂ) ^ (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I - 1)‖
                ≤ ∫ x in Set.Ioi (0 : ℝ), ‖(Real.exp (-x) : ℂ) *
                    (x : ℂ) ^ (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I - 1)‖ :=
                  MeasureTheory.norm_integral_le_integral_norm _
              _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((1 : ℝ) - 1) := by
                  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
                    Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
              _ = Real.Gamma 1 := (Real.Gamma_eq_integral zero_lt_one).symm
              _ = 1 := Real.Gamma_one
          have hnorm_step :
              (c r * conj (c s) *
                ((NumberField.dedekindZeta_residue K / selbergG K z : ℝ) : ℂ) *
                Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I) *
                ∫ u in u₁..u₄, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
                  Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ))).re ≤
              L⁻¹ * ‖∫ u in u₁..u₄, (trapWeight u₁ u₂ u₃ u₄ u : ℂ) *
                Complex.exp (-(((γ r - γ s : ℝ) : ℂ)) * Complex.I * (u : ℂ))‖ := by
            refine (Complex.re_le_norm _).trans ?_
            rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj,
              Complex.norm_real, Real.norm_of_nonneg hGr_nn]
            have h1 : ‖c r‖ * ‖c s‖ * (NumberField.dedekindZeta_residue K / selbergG K z) *
                ‖Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I)‖ ≤ L⁻¹ := by
              calc ‖c r‖ * ‖c s‖ * (NumberField.dedekindZeta_residue K / selbergG K z) *
                    ‖Complex.Gamma (1 - ((γ r - γ s : ℝ) : ℂ) * Complex.I)‖
                  ≤ 1 * 1 * L⁻¹ * 1 := by
                    gcongr
                    · exact hc_norm r
                    · exact hc_norm s
                _ = L⁻¹ := by ring
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          have hft := norm_fourier_trapWeight_le h12 h23 h34 hR_eq (γ r - γ s)
          by_cases hsr : s = r
          · subst hsr; simp only [ite_true]
            refine hnorm_step.trans ?_
            have hf0 := hft.1 (sub_self _)
            calc L⁻¹ * ‖_‖ ≤ L⁻¹ * (u₄ - u₁) := mul_le_mul_of_nonneg_left hf0 (by positivity)
              _ = A₂ + 1 := by dsimp only [u₁, u₄]; field_simp [hLpos.ne']; ring
          · simp only [hsr, ite_false]
            have hne_tau : γ r - γ s ≠ 0 := by
              intro h0
              have hge := hsp r hr s hs (Ne.symm hsr) hχ
              rw [h0, abs_zero] at hge; linarith
            refine hnorm_step.trans ?_
            have hfn := hft.2 hne_tau
            calc L⁻¹ * ‖_‖ ≤ L⁻¹ * (4 / ((u₂ - u₁) * (γ r - γ s) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hfn (by positivity)
              _ = (8 / (A₁ * L ^ 2)) * ((γ r - γ s) ^ 2)⁻¹ := by
                  dsimp only [u₁, u₂]; field_simp [hLpos.ne', hA1_pos.ne', hne_tau]; ring
        · simp only [hχ, ite_false, Complex.zero_re, intervalIntegral.integral_zero]
          split_ifs
          · linarith
          · positivity
      calc (∑ s ∈ R, ∫ u in u₁..u₄, _)
          ≤ ∑ s ∈ R, (if s = r then A₂ + 1
              else if χ r = χ s then (8 / (A₁ * L ^ 2)) * ((γ r - γ s) ^ 2)⁻¹ else 0) :=
            Finset.sum_le_sum hterm_bd
        _ = (A₂ + 1) + ∑ s ∈ R.erase r,
              (if χ r = χ s then (8 / (A₁ * L ^ 2)) * ((γ r - γ s) ^ 2)⁻¹ else 0) := by
            rw [← Finset.add_sum_erase _ _ hr, ite_eq_left rfl]
            congr 1; refine Finset.sum_congr rfl fun s hs ↦ by
              rw [ite_eq_right (Finset.ne_of_mem_erase hs)]
        _ = (A₂ + 1) + (8 / (A₁ * L ^ 2)) *
              ∑ s ∈ (R.filter (fun s ↦ χ s = χ r)).erase r, ((γ r - γ s) ^ 2)⁻¹ := by
            congr 1; rw [Finset.mul_sum, ← Finset.sum_filter]
            have hfilt : (R.erase r).filter (fun s ↦ χ r = χ s) =
                (R.filter (fun s ↦ χ s = χ r)).erase r := by
              ext s; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [hfilt]
        _ ≤ (A₂ + 1) + (8 / (A₁ * L ^ 2)) * (1 / δ ^ 2) := by
            gcongr
            exact sum_inv_sq_well_spaced (R.filter (fun s ↦ χ s = χ r)) γ hδ
              (fun s₁ h1 s₂ h2 hne ↦ hsp s₁ (Finset.mem_filter.mp h1).1 s₂
                (Finset.mem_filter.mp h2).1 hne
                ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
              r (Finset.mem_filter.mpr ⟨hr, rfl⟩)
        _ = (A₂ + 1) + 8 / (A₁ * (δ * L) ^ 2) := by
            field_simp [hA1_pos.ne', hδ.ne', hLpos.ne']
    calc (∑ r ∈ R, ∫ u in u₁..u₄, _)
        ≤ ∑ _ ∈ R, ((A₂ + 1) + 8 / (A₁ * (δ * L) ^ 2)) := Finset.sum_le_sum hrow
      _ = ((A₂ + 1) + 8 / (A₁ * (δ * L) ^ 2)) * (R.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · -- Error Term bound
    have hcard_sel : ((selbergDivisors K z).card : ℝ) ≤ C_card * M ^ (A₀ + 6) := by
      have hsub : (selbergDivisors K z).card ≤ (idealNormLeFinset K z).card :=
        Finset.card_le_card (Finset.subset_iff.mpr fun 𝔡 h𝔡 ↦
          mem_idealNormLeFinset.mpr ⟨(mem_selbergDivisors.mp h𝔡).1,
            (mem_selbergDivisors.mp h𝔡).2.2⟩)
      calc ((selbergDivisors K z).card : ℝ)
          ≤ ((idealNormLeFinset K z).card : ℝ) := Nat.cast_le.mpr hsub
        _ ≤ C_card * (Q₀ : ℝ) ^ 6 * z := hcard_le K z hz1
        _ ≤ C_card * M ^ 6 * M ^ A₀ := by gcongr
        _ = C_card * M ^ (A₀ + 6) := by rw [pow_add]; ring
    have herr_pt (u : ℝ) :
        errF u ≤ 3125 * C_mel * C_card ^ 2 * (R.card : ℝ) ^ 2 *
          M ^ (2 * (A₀ : ℝ) + 18) * Real.exp (-u / 2) := by
      dsimp only [errF]
      have hnorm_le : ‖∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
            c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
              errTerm r s 𝔡₁ 𝔡₂ u‖ ≤
          (R.card : ℝ) ^ 2 * ((selbergDivisors K z).card : ℝ) ^ 2 *
            (3125 * C_mel * M ^ 6 * Real.exp (u / 2)) := by
        calc ‖∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z, _‖
            ≤ ∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
                ‖c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
                  errTerm r s 𝔡₁ 𝔡₂ u‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ (norm_sum_le _ _).trans
                  (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)))
          _ ≤ ∑ _ ∈ R, ∑ _ ∈ R, ∑ _ ∈ selbergDivisors K z, ∑ _ ∈ selbergDivisors K z,
                (3125 * C_mel * M ^ 6 * Real.exp (u / 2)) := by
              refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun s hs ↦
                Finset.sum_le_sum fun 𝔡₁ h1 ↦ Finset.sum_le_sum fun 𝔡₂ h2 ↦ ?_
              rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
                Real.norm_eq_abs, abs_mul]
              have hw1 : |selbergWeight K z 𝔡₁| ≤ 1 := abs_selbergWeight_le_one hz1 𝔡₁
              have hw2 : |selbergWeight K z 𝔡₂| ≤ 1 := abs_selbergWeight_le_one hz1 𝔡₂
              have hfac :
                  ‖c r‖ * ‖c s‖ * (|selbergWeight K z 𝔡₁| * |selbergWeight K z 𝔡₂|) ≤ 1 := by
                calc ‖c r‖ * ‖c s‖ * (|selbergWeight K z 𝔡₁| * |selbergWeight K z 𝔡₂|)
                    ≤ 1 * 1 * (1 * 1) := by
                      gcongr
                      · exact hc_norm r
                      · exact hc_norm s
                  _ = 1 := by ring
              calc ‖c r‖ * ‖c s‖ * (|selbergWeight K z 𝔡₁| * |selbergWeight K z 𝔡₂|) *
                    ‖errTerm r s 𝔡₁ 𝔡₂ u‖
                  ≤ 1 * (3125 * C_mel * M ^ 6 * Real.exp (u / 2)) :=
                    mul_le_mul hfac (herr_norm r hr s hs 𝔡₁ h1 𝔡₂ h2 u) (norm_nonneg _) zero_le_one
                _ = _ := one_mul _
          _ = (R.card : ℝ) ^ 2 * ((selbergDivisors K z).card : ℝ) ^ 2 *
                (3125 * C_mel * M ^ 6 * Real.exp (u / 2)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
      have hwt_nn : 0 ≤ trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) :=
        mul_nonneg (trapWeight_nonneg h12 h34 u) (Real.exp_pos _).le
      have hwt_le : trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) ≤ Real.exp (-u) :=
        mul_le_of_le_one_left (Real.exp_pos _).le (trapWeight_le_one h12 h34 u)
      have hexp_comb : Real.exp (-u) * Real.exp (u / 2) = Real.exp (-u / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hM_exp : (C_card * M ^ (A₀ + 6)) ^ 2 * M ^ 6 =
          C_card ^ 2 * M ^ (2 * (A₀ : ℝ) + 18) := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, ← Real.rpow_natCast M]
        congr 2; push_cast; ring
      have hcard_sq : ((selbergDivisors K z).card : ℝ) ^ 2 * M ^ 6 ≤
          (C_card * M ^ (A₀ + 6)) ^ 2 * M ^ 6 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_sel 2) (pow_nonneg hMpos.le 6)
      have hpref_nn : 0 ≤ 3125 * C_mel * (R.card : ℝ) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hC.le) (sq_nonneg _)
      calc trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
              (∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
                c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
                  errTerm r s 𝔡₁ 𝔡₂ u).re
          ≤ trapWeight u₁ u₂ u₃ u₄ u * Real.exp (-u) *
              ‖∑ r ∈ R, ∑ s ∈ R, ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
                c r * conj (c s) * ((selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ : ℝ) : ℂ) *
                  errTerm r s 𝔡₁ 𝔡₂ u‖ :=
            mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hwt_nn
        _ ≤ Real.exp (-u) * ((R.card : ℝ) ^ 2 * ((selbergDivisors K z).card : ℝ) ^ 2 *
              (3125 * C_mel * M ^ 6 * Real.exp (u / 2))) :=
            mul_le_mul hwt_le hnorm_le (norm_nonneg _) (Real.exp_pos _).le
        _ = 3125 * C_mel * (R.card : ℝ) ^ 2 *
              (((selbergDivisors K z).card : ℝ) ^ 2 * M ^ 6) * Real.exp (-u / 2) := by
            rw [← hexp_comb]; ring
        _ ≤ 3125 * C_mel * (R.card : ℝ) ^ 2 *
              ((C_card * M ^ (A₀ + 6)) ^ 2 * M ^ 6) * Real.exp (-u / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_sq hpref_nn)
              (Real.exp_pos _).le
        _ = 3125 * C_mel * C_card ^ 2 * (R.card : ℝ) ^ 2 *
              M ^ (2 * (A₀ : ℝ) + 18) * Real.exp (-u / 2) := by rw [hM_exp]; ring
    have hint_exp : ∫ u in u₁..u₄, Real.exp (-u / 2) ≤ 2 * M ^ (-(A₁ / 4)) := by
      have hderiv : ∀ u ∈ uIcc u₁ u₄,
          HasDerivAt (fun t : ℝ ↦ -2 * Real.exp (-t / 2)) (Real.exp (-u / 2)) u := fun u _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2 : ℝ) u :=
          ((hasDerivAt_id u).neg).div_const 2
        convert (h1.exp).const_mul (-2) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_neg.div_const 2)).intervalIntegrable u₁ u₄)]
      have hu1_eq : Real.exp (-u₁ / 2) = M ^ (-(A₁ / 4)) := by
        dsimp only [u₁, L]
        rw [Real.rpow_def_of_pos hMpos]; congr 1; ring
      rw [hu1_eq]; linarith [Real.exp_pos (-u₄ / 2)]
    have hcoeff_nn : 0 ≤ 3125 * C_mel * C_card ^ 2 * (R.card : ℝ) ^ 2 *
        M ^ (2 * (A₀ : ℝ) + 18) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (sq_nonneg _))
        (sq_nonneg _)) (Real.rpow_nonneg hMpos.le _)
    calc ∫ u in u₁..u₄, errF u
        ≤ ∫ u in u₁..u₄, 3125 * C_mel * C_card ^ 2 * (R.card : ℝ) ^ 2 *
            M ^ (2 * (A₀ : ℝ) + 18) * Real.exp (-u / 2) :=
          intervalIntegral.integral_mono_on (by linarith) herr_int
            ((continuous_const.mul
              (Real.continuous_exp.comp (continuous_neg.div_const 2))).intervalIntegrable u₁ u₄)
            fun u _ ↦ herr_pt u
      _ = 3125 * C_mel * C_card ^ 2 * (R.card : ℝ) ^ 2 * M ^ (2 * (A₀ : ℝ) + 18) *
            ∫ u in u₁..u₄, Real.exp (-u / 2) := intervalIntegral.integral_const_mul _ _
      _ ≤ 3125 * C_mel * C_card ^ 2 * (R.card : ℝ) ^ 2 * M ^ (2 * (A₀ : ℝ) + 18) *
            (2 * M ^ (-(A₁ / 4))) := mul_le_mul_of_nonneg_left hint_exp hcoeff_nn
      _ = 6250 * C_mel * C_card ^ 2 * (R.card : ℝ) ^ 2 *
            (M ^ (2 * (A₀ : ℝ) + 18) * M ^ (-(A₁ / 4))) := by ring
      _ = 6250 * C_mel * C_card ^ 2 * (R.card : ℝ) ^ 2 * M ^ (2 * (A₀ : ℝ) + 18 - A₁ / 4) := by
          rw [← Real.rpow_add hMpos, sub_eq_add_neg]

end TauCeti.LFunctions
