/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ZeroDetectorCauchy

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.StripBounds
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.TuranPowerSum

/-!
# Prime-Polynomial Zero Detector for Hecke L-Functions

This module combines `cauchy_iteratedDeriv_near_zeros_bound`,
`iteratedDeriv_neg_logDeriv_LSeries_eq_tsum`, and `exists_turan_powerSum_ge` to construct the
unconditional prime-polynomial zero detector `exists_prime_poly_large_of_zero`.

## Main declarations

* `TauCeti.LFunctions.exists_prime_poly_large_of_zero`: unconditional prime-polynomial zero
  detector for primitive ray-class Hecke `L`-functions in `Re ρ₀ ∈ [σ, 1)`, `|Im ρ₀| ≤ T`.
-/

public section

open scoped ComplexConjugate NumberField nonZeroDivisors Topology
open Complex Filter Metric Set IsDedekindDomain

namespace TauCeti.LFunctions

/-! ### 2. Elementary Real-Analysis Tail and L² Bounds -/

private lemma pow_div_factorial_le_half_pow_of_small {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : 1 ≤ k)
    (hle : u ≤ (k : ℝ) / 8) :
    u ^ k / (k.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have he_le : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9; linarith
  have hkk : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hinv_fac : 1 / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    rw [div_pow, ← Real.exp_natCast_mul, mul_one,
      div_le_div_iff₀ hfac_pos (pow_pos hk_pos k), one_mul]
    exact (div_le_iff₀ hfac_pos).mp hkk
  calc u ^ k / (k.factorial : ℝ)
      = u ^ k * (1 / (k.factorial : ℝ)) := by ring
    _ ≤ ((k : ℝ) / 8) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
        mul_le_mul (pow_le_pow_left₀ hu hle k) hinv_fac (by positivity) (by positivity)
    _ = (Real.exp 1 / 8) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [hk_pos.ne']
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k

private lemma pow_div_factorial_mul_exp_neg_le_half_pow_of_large {u : ℝ} {k : ℕ}
    (hge : 24 * (k : ℝ) ≤ u) :
    u ^ k / (k.factorial : ℝ) * Real.exp (-u / 4) ≤ (1 / 2 : ℝ) ^ k := by
  have hu : 0 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : (u / 8) ^ k / (k.factorial : ℝ) ≤ Real.exp (u / 8) :=
    Real.pow_div_factorial_le_exp (u / 8) (by linarith) k
  have h2 : u ^ k / (k.factorial : ℝ) ≤ 8 ^ k * Real.exp (u / 8) := by
    rw [show u ^ k / (k.factorial : ℝ) = 8 ^ k * ((u / 8) ^ k / (k.factorial : ℝ)) by
      rw [div_pow]; field_simp]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have he3 : (16 : ℝ) ≤ Real.exp 3 := by
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow ⊢; linarith
  calc u ^ k / (k.factorial : ℝ) * Real.exp (-u / 4)
      ≤ 8 ^ k * Real.exp (u / 8) * Real.exp (-u / 4) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 8 ^ k * Real.exp (-u / 8) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 8 ^ k * Real.exp (-(3 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = (8 / Real.exp 3) ^ k := by
        rw [div_pow, div_eq_mul_inv, ← Real.exp_natCast_mul, ← Real.exp_neg, mul_comm (k : ℝ) 3]
    _ ≤ (1 / 2 : ℝ) ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        rw [div_le_div_iff₀ (Real.exp_pos 3) (by norm_num)]; linarith

private lemma l2_kernel_bound {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ (2 * k + 1) / (k.factorial : ℝ) ^ 2 * Real.exp (-x / 2) ≤ (32 : ℝ) ^ (k + 1) := by
  have h1 : (x / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) ≤ Real.exp (x / 2) :=
    Real.pow_div_factorial_le_exp (x / 2) (by linarith) (2 * k + 1)
  have hfac_pos : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hx_bd : x ^ (2 * k + 1) * Real.exp (-x / 2) ≤
      (2 : ℝ) ^ (2 * k + 1) * ((2 * k + 1).factorial : ℝ) := by
    have h2 : (x / 2) ^ (2 * k + 1) ≤ Real.exp (x / 2) * ((2 * k + 1).factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp h1
    rw [div_pow] at h2
    have h3 : x ^ (2 * k + 1) ≤ (2 : ℝ) ^ (2 * k + 1) *
        (Real.exp (x / 2) * ((2 * k + 1).factorial : ℝ)) :=
      ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (2 * k + 1))).mp h2).trans_eq (mul_comm _ _)
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-x / 2)).le
    have hexp : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
      rw [← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero]
    calc x ^ (2 * k + 1) * Real.exp (-x / 2)
        ≤ (2 : ℝ) ^ (2 * k + 1) * (Real.exp (x / 2) * ((2 * k + 1).factorial : ℝ)) *
            Real.exp (-x / 2) := h4
      _ = (2 : ℝ) ^ (2 * k + 1) * ((2 * k + 1).factorial : ℝ) *
            (Real.exp (x / 2) * Real.exp (-x / 2)) := by ring
      _ = (2 : ℝ) ^ (2 * k + 1) * ((2 * k + 1).factorial : ℝ) := by rw [hexp, mul_one]
  have hbinom : ((2 * k).factorial : ℝ) / (k.factorial : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
    have hch : Nat.choose (2 * k) k * (k.factorial * k.factorial) = (2 * k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
      rw [show 2 * k - k = k by omega, mul_assoc] at h
      exact h
    have hle : Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := by
      have hsum := Nat.sum_range_choose (2 * k)
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))).trans hsum.le
    have hleR : ((2 * k).factorial : ℝ) ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 := by
      have hcast : ((2 * k).factorial : ℝ) =
          (Nat.choose (2 * k) k : ℝ) * (k.factorial : ℝ) ^ 2 := by
        rw [← hch]; push_cast; ring
      rw [hcast]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hpow : (2 ^ (2 * k) : ℕ) = 4 ^ k := by rw [pow_mul]; norm_num
      exact_mod_cast hle.trans_eq hpow
    exact (div_le_iff₀ (sq_pos_of_pos hkfac_pos)).mpr hleR
  have hlin : (2 * k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have hnat : ∀ n : ℕ, 2 * n + 1 ≤ 2 ^ (n + 1) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        have h2 : 2 ≤ 2 ^ (n + 1) := by
          rw [pow_succ]; have := Nat.one_le_pow n 2 (by norm_num); omega
        calc 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
          _ ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := Nat.add_le_add ih h2
          _ = 2 ^ (n + 1 + 1) := by ring
    exact_mod_cast hnat k
  calc x ^ (2 * k + 1) / (k.factorial : ℝ) ^ 2 * Real.exp (-x / 2)
      = (x ^ (2 * k + 1) * Real.exp (-x / 2)) / (k.factorial : ℝ) ^ 2 := by ring
    _ ≤ ((2 : ℝ) ^ (2 * k + 1) * ((2 * k + 1).factorial : ℝ)) / (k.factorial : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hx_bd (sq_nonneg _)
    _ = (2 : ℝ) ^ (2 * k + 1) * (2 * k + 1 : ℝ) *
          (((2 * k).factorial : ℝ) / (k.factorial : ℝ) ^ 2) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one]
        ring
    _ ≤ (2 : ℝ) ^ (2 * k + 1) * (2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k := by
        gcongr
    _ = (32 : ℝ) ^ k * 4 := by
        rw [show (4 : ℝ) ^ k = ((2 : ℝ) ^ 2) ^ k by norm_num, ← pow_mul,
          show (32 : ℝ) ^ k = ((2 : ℝ) ^ 5) ^ k by norm_num, ← pow_mul]
        ring
    _ ≤ (32 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 32) k]

private lemma prime_power_tail_bound {K : Type} [Field K] [NumberField K]
    {η B_half : ℝ} (hη0 : 0 < η) (hη100 : η ≤ 1 / 100) (k : ℕ)
    (hsum_half : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (3 / 2 : ℝ)) ^ (pe.2 + 1)))
    (hB_half : (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (3 / 2 : ℝ)) ^ (pe.2 + 1)) ≤ B_half) :
    Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      if pe.2 = 0 then (0 : ℝ)
      else (2 * η) ^ (k + 1) * Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
          (k.factorial : ℝ)) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + η))) ∧
    (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      if pe.2 = 0 then (0 : ℝ)
      else (2 * η) ^ (k + 1) * Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
          (k.factorial : ℝ)) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + η))) ≤
      (8 * η * B_half) * (1 / 2 : ℝ) ^ k := by
  have hsumP : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      Real.log (Ideal.absNorm P.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (3 / 2 : ℝ))) := by
    have hcomp := hsum_half.comp_injective
      (show Function.Injective (fun P : HeightOneSpectrum (𝓞 K) ↦ (P, 0)) from
        fun _ _ h ↦ (Prod.mk.inj h).1)
    exact hcomp.congr fun P ↦ by simp [Function.comp_apply, pow_one]
  have hP_le : (∑' P : HeightOneSpectrum (𝓞 K),
      Real.log (Ideal.absNorm P.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (3 / 2 : ℝ))) ≤ B_half := by
    have hle1 : (∑' P : HeightOneSpectrum (𝓞 K),
        Real.log (Ideal.absNorm P.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (3 / 2 : ℝ))) ≤
        ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
          Real.log (Ideal.absNorm pe.1.asIdeal) *
            ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (3 / 2 : ℝ)) ^ (pe.2 + 1) :=
      hsumP.tsum_le_tsum_of_inj (fun P : HeightOneSpectrum (𝓞 K) ↦ (P, 0))
        (fun _ _ h ↦ (Prod.mk.inj h).1)
        (fun pe _ ↦ by
          have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
            TauCeti.two_le_absNorm_asIdeal_real pe.1
          have hlog : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) := Real.log_nonneg (by linarith)
          positivity)
        (fun P ↦ by simp [pow_one]) hsum_half
    exact hle1.trans hB_half
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    rw [show r = ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ by dsimp only [r]; rw [Real.rpow_neg (by norm_num)]]
    exact inv_lt_one_of_one_lt₀ h1
  have hr_sum_le : (1 - r)⁻¹ ≤ 4 := by
    have hr_le34 : r ≤ 3 / 4 := by
      have hsq : r ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [show r ^ 2 = (2 : ℝ) ^ (-(1 : ℝ)) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
        norm_num
      nlinarith [hr_pos]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  let dom : HeightOneSpectrum (𝓞 K) × ℕ → ℝ := fun pe ↦
    if pe.2 = 0 then 0
    else (2 * η * (1 / 2 : ℝ) ^ k) *
      (Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (3 / 2 : ℝ))) * r ^ (pe.2 - 1)
  have hsum_dom : Summable dom := by
    have hsum_r : Summable (fun e : ℕ ↦ if e = 0 then (0 : ℝ) else r ^ (e - 1)) := by
      have hg : Summable (fun e : ℕ ↦ r ^ (e - 1)) := by
        refine (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (r⁻¹) |>.of_nonneg_of_le
          (fun _ ↦ by positivity) (fun e ↦ ?_)
        rcases e with _ | e
        · simp only [zero_tsub, pow_zero, mul_one]
          rw [one_le_inv₀ hr_pos]; exact hr_lt.le
        · simp only [Nat.add_sub_cancel, pow_succ']
          rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
      exact hg.of_nonneg_of_le
        (fun e ↦ by split_ifs <;> positivity)
        (fun e ↦ by
          by_cases h : e = 0
          · rw [ite_eq_left h]; positivity
          · rw [ite_eq_right h])
    have hprod := (hsumP.mul_left (2 * η * (1 / 2 : ℝ) ^ k)).mul_of_nonneg hsum_r
      (fun P ↦ by
        have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) :=
          TauCeti.two_le_absNorm_asIdeal_real P
        have hlog : 0 ≤ Real.log (Ideal.absNorm P.asIdeal) := Real.log_nonneg (by linarith)
        positivity)
      (fun e ↦ by split_ifs <;> positivity)
    exact hprod.congr fun pe ↦ by dsimp only [dom]; by_cases h : pe.2 = 0 <;> simp [h]
  have hpt (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      (if pe.2 = 0 then (0 : ℝ)
        else (2 * η) ^ (k + 1) * Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
            (k.factorial : ℝ)) /
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + η))) ≤ dom pe := by
    dsimp only [dom]
    by_cases he : pe.2 = 0
    · simp [he]
    · simp only [he, ↓reduceIte]
      have he1 : 1 ≤ pe.2 := Nat.pos_of_ne_zero he
      have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
        TauCeti.two_le_absNorm_asIdeal_real pe.1
      have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) := by linarith
      have hlog : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) := Real.log_nonneg (by linarith)
      set m : ℝ := ((pe.2 + 1 : ℕ) : ℝ)
      have hm2 : 2 ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 2 ≤ pe.2 + 1)
      have h1 : (m * Real.log (Ideal.absNorm pe.1.asIdeal) / 8) ^ k / (k.factorial : ℝ) ≤
          Real.exp (m * Real.log (Ideal.absNorm pe.1.asIdeal) / 8) :=
        Real.pow_div_factorial_le_exp _ (by positivity) k
      have h2 : (2 * η) ^ k * ((m * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
          (k.factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ k * (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (m / 8) := by
        have hrew : (2 * η) ^ k * ((m * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
            (k.factorial : ℝ)) = (16 * η) ^ k *
              ((m * Real.log (Ideal.absNorm pe.1.asIdeal) / 8) ^ k / (k.factorial : ℝ)) := by
          rw [div_pow, show (16 * η) ^ k = (8 : ℝ) ^ k * (2 * η) ^ k by
            rw [← mul_pow]; congr 1; ring]
          field_simp
        have hrexp : (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (m / 8) =
            Real.exp (m * Real.log (Ideal.absNorm pe.1.asIdeal) / 8) := by
          rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
        rw [hrew, hrexp]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k) h1
          (by positivity) (by positivity)
      have hexp_ge : 3 / 2 + ((pe.2 - 1 : ℕ) : ℝ) * (1 / 2) ≤ m * (7 / 8) := by
        have hsub : ((pe.2 - 1 : ℕ) : ℝ) = m - 2 := by
          dsimp only [m]; rw [Nat.cast_sub he1]; push_cast; ring
        rw [hsub]; linarith
      have hpow_le : (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (m / 8) /
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (m * (1 + η)) ≤
          ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (3 / 2 : ℝ)) * r ^ (pe.2 - 1) := by
        rw [← Real.rpow_sub hNpos, one_div, ← Real.rpow_neg hNpos.le]
        have hle_exp : m / 8 - m * (1 + η) ≤ -(3 / 2 + ((pe.2 - 1 : ℕ) : ℝ) * (1 / 2)) := by
          nlinarith [hη0, hm2]
        have hrpow : (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (m / 8 - m * (1 + η)) ≤
            (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-(3 / 2 + ((pe.2 - 1 : ℕ) : ℝ) * (1 / 2))) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hle_exp
        refine hrpow.trans ?_
        rw [neg_add, Real.rpow_add hNpos]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hNpos _).le
        rw [show r ^ (pe.2 - 1) = (2 : ℝ) ^ (-(((pe.2 - 1 : ℕ) : ℝ) * (1 / 2))) by
          dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring]
        rw [Real.rpow_neg hNpos.le, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) hN2 (by positivity))
      calc (2 * η) ^ (k + 1) * Real.log (Ideal.absNorm pe.1.asIdeal) *
            ((m * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k / (k.factorial : ℝ)) /
            (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (m * (1 + η))
          = (2 * η) * Real.log (Ideal.absNorm pe.1.asIdeal) *
              ((2 * η) ^ k * ((m * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
                (k.factorial : ℝ))) /
              (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (m * (1 + η)) := by rw [pow_succ]; ring
        _ ≤ (2 * η) * Real.log (Ideal.absNorm pe.1.asIdeal) *
              ((1 / 2 : ℝ) ^ k * (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (m / 8)) /
              (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (m * (1 + η)) := by gcongr
        _ = (2 * η * (1 / 2 : ℝ) ^ k) * Real.log (Ideal.absNorm pe.1.asIdeal) *
              ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (m / 8) /
                (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (m * (1 + η))) := by ring
        _ ≤ (2 * η * (1 / 2 : ℝ) ^ k) * Real.log (Ideal.absNorm pe.1.asIdeal) *
              (((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (3 / 2 : ℝ)) * r ^ (pe.2 - 1)) := by
            gcongr
        _ = (2 * η * (1 / 2 : ℝ) ^ k) *
              (Real.log (Ideal.absNorm pe.1.asIdeal) *
                ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (3 / 2 : ℝ))) * r ^ (pe.2 - 1) := by
            ring
  have hsum_lhs : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      if pe.2 = 0 then (0 : ℝ)
      else (2 * η) ^ (k + 1) * Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
          (k.factorial : ℝ)) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + η))) :=
    hsum_dom.of_nonneg_of_le (fun pe ↦ by
      split_ifs
      · exact le_rfl
      · have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
          TauCeti.two_le_absNorm_asIdeal_real pe.1
        have hlog : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) := Real.log_nonneg (by linarith)
        positivity) hpt
  refine ⟨hsum_lhs, (hsum_lhs.tsum_le_tsum hpt hsum_dom).trans ?_⟩
  rw [hsum_dom.tsum_prod' (fun P ↦ hsum_dom.comp_injective
    (show Function.Injective (fun e : ℕ ↦ (P, e)) from fun _ _ h ↦ (Prod.mk.inj h).2))]
  have hinner (P : HeightOneSpectrum (𝓞 K)) :
      (∑' e : ℕ, dom (P, e)) = (2 * η * (1 / 2 : ℝ) ^ k) *
        (Real.log (Ideal.absNorm P.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (3 / 2 : ℝ))) * (1 - r)⁻¹ := by
    have hfac_e : ∀ e : ℕ, dom (P, e) =
        ((2 * η * (1 / 2 : ℝ) ^ k) * (Real.log (Ideal.absNorm P.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (3 / 2 : ℝ)))) *
          (if e = 0 then (0 : ℝ) else r ^ (e - 1)) := fun e ↦ by
      dsimp only [dom]; by_cases h : e = 0 <;> simp [h]
    simp_rw [hfac_e]
    rw [tsum_mul_left]
    congr 1
    rw [(by
      have hg := summable_geometric_of_lt_one hr_pos.le hr_lt
      exact (hg.mul_left r⁻¹).of_nonneg_of_le
        (fun e ↦ by split_ifs <;> positivity)
        (fun e ↦ by
          rcases e with _ | e
          · simp only [↓reduceIte, pow_zero, mul_one, inv_nonneg]; exact hr_pos.le
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, pow_succ']
            rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]) :
      Summable (fun e : ℕ ↦ if e = 0 then (0 : ℝ) else r ^ (e - 1))).tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    exact tsum_geometric_of_lt_one hr_pos.le hr_lt
  simp_rw [hinner, tsum_mul_right, tsum_mul_left]
  have hP_nn : 0 ≤ ∑' P : HeightOneSpectrum (𝓞 K),
      Real.log (Ideal.absNorm P.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (3 / 2 : ℝ)) :=
    tsum_nonneg fun P ↦ by
      have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) :=
        TauCeti.two_le_absNorm_asIdeal_real P
      have hlog : 0 ≤ Real.log (Ideal.absNorm P.asIdeal) := Real.log_nonneg (by linarith)
      positivity
  have hB_nn : 0 ≤ B_half := hP_nn.trans hP_le
  calc (2 * η * (1 / 2 : ℝ) ^ k) *
        (∑' P : HeightOneSpectrum (𝓞 K), Real.log (Ideal.absNorm P.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (3 / 2 : ℝ))) * (1 - r)⁻¹
      ≤ (2 * η * (1 / 2 : ℝ) ^ k) * B_half * 4 := by gcongr
    _ = (8 * η * B_half) * (1 / 2 : ℝ) ^ k := by ring

/-! ### 3. Unconditional Prime-Polynomial Zero Detector -/

private lemma turan_lower_bound_exp {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    Real.exp (-(m : ℝ) / 8 - 8 * (N : ℝ)) ≤
      ((N : ℝ) / (24 * Real.exp 1 * ((m : ℝ) + (N : ℝ)))) ^ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_pos : 0 < (N : ℝ) / (24 * Real.exp 1 * ((m : ℝ) + (N : ℝ))) := by positivity
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]
  refine Real.exp_le_exp.mpr ?_
  have hlog_inv : -Real.log ((N : ℝ) / (24 * Real.exp 1 * ((m : ℝ) + (N : ℝ)))) =
      Real.log (24 * Real.exp 1 * ((m : ℝ) + (N : ℝ)) / (N : ℝ)) := by
    rw [← Real.log_inv, inv_div]
  have h192 : Real.log (192 * Real.exp 1) ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he1_u : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have h7 : (2.7 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he1 7
    rw [← Real.exp_natCast_mul] at h7
    norm_num at h7 ⊢; linarith
  have hlog_le : Real.log (24 * Real.exp 1 * ((m : ℝ) + (N : ℝ)) / (N : ℝ)) ≤
      7 + ((m : ℝ) + (N : ℝ)) / (8 * (N : ℝ)) := by
    rw [show 24 * Real.exp 1 * ((m : ℝ) + (N : ℝ)) / (N : ℝ) =
      (192 * Real.exp 1) * (((m : ℝ) + (N : ℝ)) / (8 * (N : ℝ))) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < ((m : ℝ) + (N : ℝ)) / (8 * (N : ℝ)))
    linarith
  have hmul := mul_le_mul_of_nonneg_right hlog_le hNpos.le
  rw [show (7 + ((m : ℝ) + (N : ℝ)) / (8 * (N : ℝ))) * (N : ℝ) =
    (m : ℝ) / 8 + (57 / 8 : ℝ) * (N : ℝ) by field_simp [hNpos.ne']; ring] at hmul
  rw [← hlog_inv] at hmul
  linarith

private lemma prime_poly_tail_pointwise {K : Type} [Field K] [NumberField K]
    {M A₁ A₂ η : ℝ} {k : ℕ}
    (hM2 : 2 ≤ M) (hη0 : 0 < η) (hk1 : 1 ≤ k)
    (hA₁_k : 16 * A₁ * (η * Real.log M) ≤ (k : ℝ))
    (hA₂_k : 12 * (k : ℝ) ≤ A₂ * (η * Real.log M))
    (P : HeightOneSpectrum (𝓞 K))
    (hcases : (Ideal.absNorm P.asIdeal : ℝ) ≤ M ^ A₁ ∨ M ^ A₂ < (Ideal.absNorm P.asIdeal : ℝ)) :
    (2 * η) ^ (k + 1) * Real.log (Ideal.absNorm P.asIdeal) *
        (Real.log (Ideal.absNorm P.asIdeal) ^ k / (k.factorial : ℝ)) /
        (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η) ≤
      (2 * η * (1 / 2 : ℝ) ^ k) * (Real.log (Ideal.absNorm P.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))) +
      (2 * η * (1 / 2 : ℝ) ^ k) * (Real.log (Ideal.absNorm P.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η / 2))) := by
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) :=
    TauCeti.two_le_absNorm_asIdeal_real P
  have hNpos : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by linarith
  have hlog : 0 ≤ Real.log (Ideal.absNorm P.asIdeal) := Real.log_nonneg (by linarith)
  have hds_nn : 0 ≤ (2 * η * (1 / 2 : ℝ) ^ k) * (Real.log (Ideal.absNorm P.asIdeal) *
      ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))) := by positivity
  have hdl_nn : 0 ≤ (2 * η * (1 / 2 : ℝ) ^ k) * (Real.log (Ideal.absNorm P.asIdeal) *
      ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η / 2))) := by positivity
  rcases hcases with hle_A1 | hgt_A2
  · have hu_le : 2 * η * Real.log (Ideal.absNorm P.asIdeal) ≤ (k : ℝ) / 8 := by
      have hlog_le : Real.log (Ideal.absNorm P.asIdeal) ≤ A₁ * Real.log M := by
        have h1 := Real.log_le_log hNpos hle_A1
        rwa [Real.log_rpow (by linarith : (0 : ℝ) < M)] at h1
      have h1 : 2 * η * Real.log (Ideal.absNorm P.asIdeal) ≤ 2 * η * (A₁ * Real.log M) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have h2 : 2 * η * (A₁ * Real.log M) = (16 * A₁ * (η * Real.log M)) / 8 := by ring
      linarith
    have hfac := pow_div_factorial_le_half_pow_of_small (by positivity) hk1 hu_le
    have hle_s : (2 * η) ^ (k + 1) * Real.log (Ideal.absNorm P.asIdeal) *
        (Real.log (Ideal.absNorm P.asIdeal) ^ k / (k.factorial : ℝ)) /
        (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η) ≤
        (2 * η * (1 / 2 : ℝ) ^ k) * (Real.log (Ideal.absNorm P.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))) := by
      rw [pow_succ, show (2 * η) ^ k * (2 * η) * Real.log (Ideal.absNorm P.asIdeal) *
        (Real.log (Ideal.absNorm P.asIdeal) ^ k / (k.factorial : ℝ)) /
        (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η) =
        (2 * η) * ((2 * η * Real.log (Ideal.absNorm P.asIdeal)) ^ k / (k.factorial : ℝ)) *
        (Real.log (Ideal.absNorm P.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))) by rw [mul_pow]; ring]
      calc (2 * η) * ((2 * η * Real.log (Ideal.absNorm P.asIdeal)) ^ k / (k.factorial : ℝ)) *
            (Real.log (Ideal.absNorm P.asIdeal) *
              ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η)))
          ≤ (2 * η) * (1 / 2 : ℝ) ^ k *
              (Real.log (Ideal.absNorm P.asIdeal) *
                ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))) := by gcongr
        _ = _ := by ring
    linarith
  · have hu_ge : 24 * (k : ℝ) ≤ 2 * η * Real.log (Ideal.absNorm P.asIdeal) := by
      have hlog_ge : A₂ * Real.log M ≤ Real.log (Ideal.absNorm P.asIdeal) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hgt_A2.le
        rwa [Real.log_rpow (by linarith : (0 : ℝ) < M)] at h1
      have h1 : 2 * η * (A₂ * Real.log M) ≤ 2 * η * Real.log (Ideal.absNorm P.asIdeal) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      have h2 : 2 * η * (A₂ * Real.log M) = 2 * (A₂ * (η * Real.log M)) := by ring
      linarith
    have hfac := pow_div_factorial_mul_exp_neg_le_half_pow_of_large hu_ge
    have hexp_eq : Real.exp (-(2 * η * Real.log (Ideal.absNorm P.asIdeal)) / 4) =
        (Ideal.absNorm P.asIdeal : ℝ) ^ (-(η / 2)) := by
      rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
    have hpow_sp : (1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η) =
        Real.exp (-(2 * η * Real.log (Ideal.absNorm P.asIdeal)) / 4) *
          ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η / 2)) := by
      rw [hexp_eq, one_div, one_div, ← Real.rpow_neg hNpos.le, ← Real.rpow_neg hNpos.le,
        ← Real.rpow_add hNpos]
      congr 1; ring
    have hle_l : (2 * η) ^ (k + 1) * Real.log (Ideal.absNorm P.asIdeal) *
        (Real.log (Ideal.absNorm P.asIdeal) ^ k / (k.factorial : ℝ)) /
        (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η) ≤
        (2 * η * (1 / 2 : ℝ) ^ k) * (Real.log (Ideal.absNorm P.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η / 2))) := by
      rw [pow_succ, show (2 * η) ^ k * (2 * η) * Real.log (Ideal.absNorm P.asIdeal) *
        (Real.log (Ideal.absNorm P.asIdeal) ^ k / (k.factorial : ℝ)) /
        (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η) =
        (2 * η) * ((2 * η * Real.log (Ideal.absNorm P.asIdeal)) ^ k / (k.factorial : ℝ)) *
        Real.log (Ideal.absNorm P.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η)) by rw [mul_pow]; ring, hpow_sp]
      calc (2 * η) * ((2 * η * Real.log (Ideal.absNorm P.asIdeal)) ^ k / (k.factorial : ℝ)) *
            Real.log (Ideal.absNorm P.asIdeal) *
            (Real.exp (-(2 * η * Real.log (Ideal.absNorm P.asIdeal)) / 4) *
              ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η / 2)))
          = (2 * η) * (((2 * η * Real.log (Ideal.absNorm P.asIdeal)) ^ k / (k.factorial : ℝ)) *
              Real.exp (-(2 * η * Real.log (Ideal.absNorm P.asIdeal)) / 4)) *
              (Real.log (Ideal.absNorm P.asIdeal) *
                ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η / 2))) := by ring
        _ ≤ (2 * η) * (1 / 2 : ℝ) ^ k *
              (Real.log (Ideal.absNorm P.asIdeal) *
                ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η / 2))) := by gcongr
        _ = _ := by ring
    linarith

private lemma prime_poly_dirichlet_tail_bound {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    {M A₁ A₂ C η γ : ℝ} {k : ℕ}
    (hM2 : 2 ≤ M) (hη0 : 0 < η) (hη100 : η ≤ 1 / 100) (hk1 : 1 ≤ k)
    (hA₁_k : 16 * A₁ * (η * Real.log M) ≤ (k : ℝ))
    (hA₂_k : 12 * (k : ℝ) ≤ A₂ * (η * Real.log M))
    (S_P : Finset (HeightOneSpectrum (𝓞 K)))
    (hSP : ∀ P : HeightOneSpectrum (𝓞 K), P ∈ S_P ↔
      M ^ A₁ < (Ideal.absNorm P.asIdeal : ℝ) ∧ (Ideal.absNorm P.asIdeal : ℝ) ≤ M ^ A₂)
    (hprime_sum_le : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + r)) ^ (pe.2 + 1)) ∧
      (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + r)) ^ (pe.2 + 1)) ≤
        1 / r + C * Real.log M)
    (hdir_sum : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      (Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
        (((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
          (k.factorial : ℝ) : ℝ) : ℂ) *
        ((PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.val pe.1.asIdeal /
          (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I)) ^
          (pe.2 + 1))) :
    let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I
    let term : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun pe ↦
      ((2 * η : ℝ) : ℂ) ^ (k + 1) *
        ((Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
          (((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
            (k.factorial : ℝ) : ℝ) : ℂ) *
          ((PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.val pe.1.asIdeal /
            (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1))
    ‖(∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, term pe) -
      ∑ P ∈ S_P, term (P, 0)‖ ≤
      (22 + 12 * C * (η * Real.log M)) * (1 / 2 : ℝ) ^ k := by
  classical
  dsimp only
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  set L : ℝ := Real.log M
  set lam : ℝ := η * L
  set term : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun pe ↦
    ((2 * η : ℝ) : ℂ) ^ (k + 1) *
      ((Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
        (((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
          (k.factorial : ℝ) : ℝ) : ℂ) *
        ((PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.val pe.1.asIdeal /
          (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1))
  have hterm_sum : Summable term := hdir_sum.mul_left _
  set S_pe : Finset (HeightOneSpectrum (𝓞 K) × ℕ) := S_P.image fun P ↦ (P, 0)
  have hsum_eq : (∑ P ∈ S_P, term (P, 0)) = ∑ pe ∈ S_pe, term pe :=
    (Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)).symm
  rw [hsum_eq]
  have hsplit_tsum : (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, term pe) - ∑ pe ∈ S_pe, term pe =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, if pe ∈ S_pe then 0 else term pe := by
    rw [← hterm_sum.sum_add_tsum_compl (s := S_pe), add_sub_cancel_left]
    rw [← tsum_subtype_eq_of_support_subset (s := (S_pe : Set _)ᶜ)
      (f := fun pe ↦ if pe ∈ S_pe then 0 else term pe) (fun pe hpe ↦ by
        simp only [Function.mem_support] at hpe
        by_contra hmem
        rw [Set.mem_compl_iff, Finset.mem_coe, not_not] at hmem
        exact hpe (ite_eq_left hmem))]
    exact tsum_congr fun pe ↦
      (ite_eq_right (show (pe : HeightOneSpectrum (𝓞 K) × ℕ) ∉ S_pe from pe.property)).symm
  rw [hsplit_tsum]
  have hterm_norm (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      ‖term pe‖ ≤ (2 * η) ^ (k + 1) * Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
          (k.factorial : ℝ)) /
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + η)) := by
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
      TauCeti.two_le_absNorm_asIdeal_real pe.1
    have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) := by linarith
    have hlog : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) := Real.log_nonneg (by linarith)
    have hcpow_n : ‖(Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀‖ =
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + η) := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.cast_pos.mp hNpos)]; simp [s₀]
    have hpow_eq : ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + η)) ^ (pe.2 + 1) =
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + η)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm]
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_div, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg hlog, Real.norm_of_nonneg (by positivity), hcpow_n, div_pow, hpow_eq]
    have hw1 : ‖(PrimitiveRayClassCharacter.of
        χ).character.toUnitaryIdealWeight.val pe.1.asIdeal‖ ^ (pe.2 + 1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _)
        ((PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.norm_le_one _)
    calc (2 * η) ^ (k + 1) * (Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
            (k.factorial : ℝ)) *
          (‖(PrimitiveRayClassCharacter.of
            χ).character.toUnitaryIdealWeight.val pe.1.asIdeal‖ ^ (pe.2 + 1) /
            (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + η))))
        ≤ (2 * η) ^ (k + 1) * (Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
            (k.factorial : ℝ)) *
          (1 / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + η)))) := by
          gcongr
      _ = _ := by ring
  obtain ⟨hsum_η, htsum_η⟩ := hprime_sum_le η hη0 (by linarith)
  obtain ⟨hsum_η2, htsum_η2⟩ := hprime_sum_le (η / 2) (by positivity) (by linarith)
  obtain ⟨hsum_half, htsum_half⟩ := hprime_sum_le (1 / 2) (by norm_num) le_rfl
  have hsum_half' : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (3 / 2 : ℝ)) ^ (pe.2 + 1)) :=
    hsum_half.congr fun pe ↦ by rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
  have htsum_half' : (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (3 / 2 : ℝ)) ^ (pe.2 + 1)) ≤
      2 + C * L := by
    have h1 : (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (3 / 2 : ℝ)) ^ (pe.2 + 1)) =
        ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
          Real.log (Ideal.absNorm pe.1.asIdeal) *
            ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + 1 / 2 : ℝ)) ^ (pe.2 + 1) :=
      tsum_congr fun pe ↦ by rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
    rw [h1]; exact htsum_half.trans (by norm_num)
  obtain ⟨hsum_pp, htsum_pp⟩ := prime_power_tail_bound hη0 hη100 k hsum_half' htsum_half'
  let dom_small : HeightOneSpectrum (𝓞 K) × ℕ → ℝ := fun pe ↦
    (2 * η * (1 / 2 : ℝ) ^ k) * (Real.log (Ideal.absNorm pe.1.asIdeal) *
      ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + η)) ^ (pe.2 + 1))
  let dom_large : HeightOneSpectrum (𝓞 K) × ℕ → ℝ := fun pe ↦
    (2 * η * (1 / 2 : ℝ) ^ k) * (Real.log (Ideal.absNorm pe.1.asIdeal) *
      ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + η / 2)) ^ (pe.2 + 1))
  let dom_pp : HeightOneSpectrum (𝓞 K) × ℕ → ℝ := fun pe ↦
    if pe.2 = 0 then (0 : ℝ)
    else (2 * η) ^ (k + 1) * Real.log (Ideal.absNorm pe.1.asIdeal) *
      ((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
        (k.factorial : ℝ)) /
      (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (((pe.2 + 1 : ℕ) : ℝ) * (1 + η))
  have hsum_tot : Summable (fun pe ↦ dom_small pe + dom_large pe + dom_pp pe) :=
    ((hsum_η.mul_left _).add (hsum_η2.mul_left _)).add hsum_pp
  have hpt_tot (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      ‖if pe ∈ S_pe then 0 else term pe‖ ≤ dom_small pe + dom_large pe + dom_pp pe := by
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
      TauCeti.two_le_absNorm_asIdeal_real pe.1
    have hlog : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) := Real.log_nonneg (by linarith)
    have hds_nn : 0 ≤ dom_small pe := by dsimp only [dom_small]; positivity
    have hdl_nn : 0 ≤ dom_large pe := by dsimp only [dom_large]; positivity
    have hdp_nn : 0 ≤ dom_pp pe := by dsimp only [dom_pp]; split_ifs <;> positivity
    by_cases hmem : pe ∈ S_pe
    · rw [ite_eq_left hmem, norm_zero]; linarith
    · rw [ite_eq_right hmem]
      by_cases he0 : pe.2 = 0
      · have hnotSP : pe.1 ∉ S_P := fun hP ↦
          hmem (Finset.mem_image.mpr ⟨pe.1, hP, Prod.ext rfl he0.symm⟩)
        have hcases : (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ M ^ A₁ ∨
            M ^ A₂ < (Ideal.absNorm pe.1.asIdeal : ℝ) := by
          have hiff := hSP pe.1
          by_contra hno; push Not at hno
          exact hnotSP (hiff.mpr hno)
        have htn := hterm_norm pe
        rw [he0] at htn
        simp only [zero_add, Nat.cast_one, one_mul] at htn
        have hpw := prime_poly_tail_pointwise hM2 hη0 hk1 hA₁_k hA₂_k pe.1 hcases
        have hds_eq : dom_small pe = (2 * η * (1 / 2 : ℝ) ^ k) *
            (Real.log (Ideal.absNorm pe.1.asIdeal) *
              ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + η))) := by
          dsimp only [dom_small]; rw [he0, zero_add, pow_one]
        have hdl_eq : dom_large pe = (2 * η * (1 / 2 : ℝ) ^ k) *
            (Real.log (Ideal.absNorm pe.1.asIdeal) *
              ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + η / 2))) := by
          dsimp only [dom_large]; rw [he0, zero_add, pow_one]
        rw [hds_eq, hdl_eq]; linarith
      · have hle_p : ‖term pe‖ ≤ dom_pp pe := by
          dsimp only [dom_pp]; rw [ite_eq_right he0]; exact hterm_norm pe
        linarith
  have hsum_norm : Summable (fun pe ↦ ‖if pe ∈ S_pe then 0 else term pe‖) :=
    hsum_tot.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_tot
  have htsum_small : (∑' pe, dom_small pe) ≤ (2 + 2 * C * lam) * (1 / 2 : ℝ) ^ k := by
    have hmul : (∑' pe, dom_small pe) = (2 * η * (1 / 2 : ℝ) ^ k) *
        (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + η)) ^ (pe.2 + 1)) :=
      tsum_mul_left
    have h1 := mul_le_mul_of_nonneg_left htsum_η
      (show (0 : ℝ) ≤ 2 * η * (1 / 2 : ℝ) ^ k by positivity)
    rw [hmul]
    exact h1.trans_eq (by dsimp only [lam, L]; field_simp [hη0.ne'])
  have htsum_large : (∑' pe, dom_large pe) ≤ (4 + 2 * C * lam) * (1 / 2 : ℝ) ^ k := by
    have hmul : (∑' pe, dom_large pe) = (2 * η * (1 / 2 : ℝ) ^ k) *
        (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + η / 2)) ^ (pe.2 + 1)) :=
      tsum_mul_left
    have h1 := mul_le_mul_of_nonneg_left htsum_η2
      (show (0 : ℝ) ≤ 2 * η * (1 / 2 : ℝ) ^ k by positivity)
    rw [hmul]
    exact h1.trans_eq (by dsimp only [lam, L]; field_simp [hη0.ne']; ring)
  have htsum_pp_le : (∑' pe, dom_pp pe) ≤ (16 + 8 * C * lam) * (1 / 2 : ℝ) ^ k := by
    refine htsum_pp.trans ?_
    have h1 : 8 * η * (2 + C * L) ≤ 16 + 8 * C * lam := by
      have h16 : 16 * η ≤ 16 := by linarith
      have hlam_eq : 8 * η * (2 + C * L) = 16 * η + 8 * C * lam := by dsimp only [lam]; ring
      linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc ‖∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, if pe ∈ S_pe then 0 else term pe‖
      ≤ ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, ‖if pe ∈ S_pe then 0 else term pe‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' pe, (dom_small pe + dom_large pe + dom_pp pe) :=
        hsum_norm.tsum_le_tsum hpt_tot hsum_tot
    _ = (∑' pe, dom_small pe) + (∑' pe, dom_large pe) + (∑' pe, dom_pp pe) := by
        rw [Summable.tsum_add ((hsum_η.mul_left _).add (hsum_η2.mul_left _)) hsum_pp,
          Summable.tsum_add (hsum_η.mul_left _) (hsum_η2.mul_left _)]
    _ ≤ (2 + 2 * C * lam) * (1 / 2 : ℝ) ^ k + (4 + 2 * C * lam) * (1 / 2 : ℝ) ^ k +
          (16 + 8 * C * lam) * (1 / 2 : ℝ) ^ k :=
        add_le_add (add_le_add htsum_small htsum_large) htsum_pp_le
    _ = (22 + 12 * C * lam) * (1 / 2 : ℝ) ^ k := by ring

private lemma prime_poly_l2_bound {K : Type} [Field K] [NumberField K]
    {η L lam₀ K_hi C : ℝ} {k : ℕ}
    (hη0 : 0 < η) (hlam₀ : 0 < lam₀) (hC0 : 0 ≤ C) (hlam_ge : lam₀ ≤ η * L)
    (hk_le : (k : ℝ) ≤ K_hi * (η * L))
    (S_P : Finset (HeightOneSpectrum (𝓞 K)))
    (hsum_η : Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + η)) ^ (pe.2 + 1)))
    (htsum_η : (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + η)) ^ (pe.2 + 1)) ≤
      1 / η + C * L) :
    (∑ P ∈ S_P, (Ideal.absNorm P.asIdeal : ℝ) *
      ‖(((2 * η : ℝ) : ℂ) ^ (k + 1) *
        ((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) ^ (k + 1) / (k.factorial : ℂ)) /
        (Ideal.absNorm P.asIdeal : ℂ) ^ ((1 + η : ℝ) : ℂ)‖ ^ 2) ≤
      Real.exp ((4 * (K_hi + 1 / lam₀) + (2 / lam₀ + 2 * C)) * (η * L)) := by
  set lam : ℝ := η * L
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀ hlam_ge
  have h1_le_lam : 1 ≤ lam / lam₀ := (one_le_div hlam₀).mpr hlam_ge
  have hsumP_η : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      Real.log (Ideal.absNorm P.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))) :=
    (hsum_η.comp_injective
      (show Function.Injective (fun P : HeightOneSpectrum (𝓞 K) ↦ (P, 0)) from
        fun _ _ h ↦ (Prod.mk.inj h).1)).congr fun P ↦ by simp [Function.comp_apply, pow_one]
  have hterm_le (P : HeightOneSpectrum (𝓞 K)) :
      (Ideal.absNorm P.asIdeal : ℝ) *
          ‖(((2 * η : ℝ) : ℂ) ^ (k + 1) *
            ((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) ^ (k + 1) / (k.factorial : ℂ)) /
            (Ideal.absNorm P.asIdeal : ℂ) ^ ((1 + η : ℝ) : ℂ)‖ ^ 2 ≤
        ((32 : ℝ) ^ (k + 1) * (2 * η)) *
          (Real.log (Ideal.absNorm P.asIdeal) *
            ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))) := by
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) :=
      TauCeti.two_le_absNorm_asIdeal_real P
    have hNpos : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by linarith
    have hlog : 0 ≤ Real.log (Ideal.absNorm P.asIdeal) := Real.log_nonneg (by linarith)
    have hnorm_cpow : ‖(Ideal.absNorm P.asIdeal : ℂ) ^ ((1 + η : ℝ) : ℂ)‖ =
        (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hNpos _).le]
    rw [norm_div, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * η),
      Real.norm_of_nonneg hlog, hnorm_cpow]
    set x : ℝ := 2 * η * Real.log (Ideal.absNorm P.asIdeal)
    have hker := l2_kernel_bound (by positivity : 0 ≤ x) k
    have hexp_eq : Real.exp (-x / 2) = (Ideal.absNorm P.asIdeal : ℝ) ^ (-η) := by
      rw [Real.rpow_def_of_pos hNpos]; congr 1; dsimp only [x]; ring
    have hpow_split : (Ideal.absNorm P.asIdeal : ℝ) /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η)) ^ 2 =
        ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η)) * Real.exp (-x / 2) := by
      rw [hexp_eq, one_div, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos, sq,
        ← Real.rpow_add hNpos, div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
      nth_rw 1 [← Real.rpow_one (Ideal.absNorm P.asIdeal : ℝ)]
      rw [← Real.rpow_add hNpos]
      congr 1; ring
    have hlhs_eq : (Ideal.absNorm P.asIdeal : ℝ) *
        ((2 * η) ^ (k + 1) * Real.log (Ideal.absNorm P.asIdeal) ^ (k + 1) / (k.factorial : ℝ) /
          (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η)) ^ 2 =
        (x ^ (2 * k + 1) / (k.factorial : ℝ) ^ 2 * Real.exp (-x / 2)) *
          ((2 * η) * (Real.log (Ideal.absNorm P.asIdeal) *
            ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η)))) := by
      rw [div_pow, div_pow, mul_pow]
      have hmul_div : (Ideal.absNorm P.asIdeal : ℝ) *
          (((2 * η) ^ (k + 1)) ^ 2 * (Real.log (Ideal.absNorm P.asIdeal) ^ (k + 1)) ^ 2 /
            (k.factorial : ℝ) ^ 2 / ((Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η)) ^ 2) =
          (((2 * η) ^ (k + 1)) ^ 2 * (Real.log (Ideal.absNorm P.asIdeal) ^ (k + 1)) ^ 2 /
            (k.factorial : ℝ) ^ 2) *
            ((Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η)) ^ 2) := by
        ring
      rw [hmul_div, hpow_split]
      dsimp only [x]
      rw [← pow_mul (2 * η), ← pow_mul (Real.log _),
        show (k + 1) * 2 = (2 * k + 1) + 1 by omega,
        pow_succ (2 * η), pow_succ (Real.log _), mul_pow (2 * η)]
      ring
    rw [hlhs_eq]
    calc (x ^ (2 * k + 1) / (k.factorial : ℝ) ^ 2 * Real.exp (-x / 2)) *
          ((2 * η) * (Real.log (Ideal.absNorm P.asIdeal) *
            ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))))
        ≤ (32 : ℝ) ^ (k + 1) * ((2 * η) * (Real.log (Ideal.absNorm P.asIdeal) *
            ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η)))) := by
          gcongr
      _ = ((32 : ℝ) ^ (k + 1) * (2 * η)) * (Real.log (Ideal.absNorm P.asIdeal) *
            ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))) := by ring
  have hsum_P_le : (∑ P ∈ S_P, Real.log (Ideal.absNorm P.asIdeal) *
      ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))) ≤ 1 / η + C * L := by
    have h1 := hsumP_η.sum_le_tsum S_P (fun P _ ↦ by
      have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) :=
        TauCeti.two_le_absNorm_asIdeal_real P
      have hlog : 0 ≤ Real.log (Ideal.absNorm P.asIdeal) := Real.log_nonneg (by linarith)
      positivity)
    have h2 : (∑' P : HeightOneSpectrum (𝓞 K), Real.log (Ideal.absNorm P.asIdeal) *
        ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))) ≤
        ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + η)) ^ (pe.2 + 1) :=
      hsumP_η.tsum_le_tsum_of_inj (fun P : HeightOneSpectrum (𝓞 K) ↦ (P, 0))
        (fun _ _ h ↦ (Prod.mk.inj h).1)
        (fun pe _ ↦ by
          have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
            TauCeti.two_le_absNorm_asIdeal_real pe.1
          have hlog : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) := Real.log_nonneg (by linarith)
          positivity)
        (fun P ↦ by simp [pow_one]) hsum_η
    exact h1.trans (h2.trans htsum_η)
  have h32_exp : (32 : ℝ) ^ (k + 1) ≤ Real.exp (4 * ((k : ℝ) + 1)) := by
    have h32 : (32 : ℝ) ≤ Real.exp 4 := by
      have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
      rw [← Real.exp_natCast_mul] at h4
      norm_num at h4 ⊢; linarith
    calc (32 : ℝ) ^ (k + 1) ≤ (Real.exp 4) ^ (k + 1) := pow_le_pow_left₀ (by norm_num) h32 _
      _ = Real.exp (4 * ((k : ℝ) + 1)) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hpre_exp : 2 + 2 * C * lam ≤ Real.exp ((2 / lam₀ + 2 * C) * lam) := by
    have h1 : 2 + 2 * C * lam ≤ (2 / lam₀ + 2 * C) * lam := by
      have : 2 ≤ (2 / lam₀) * lam := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlam₀]; linarith
      linarith
    linarith [Real.add_one_le_exp ((2 / lam₀ + 2 * C) * lam)]
  calc (∑ P ∈ S_P, (Ideal.absNorm P.asIdeal : ℝ) *
        ‖(((2 * η : ℝ) : ℂ) ^ (k + 1) *
          ((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) ^ (k + 1) / (k.factorial : ℂ)) /
          (Ideal.absNorm P.asIdeal : ℂ) ^ ((1 + η : ℝ) : ℂ)‖ ^ 2)
      ≤ ∑ P ∈ S_P, ((32 : ℝ) ^ (k + 1) * (2 * η)) *
          (Real.log (Ideal.absNorm P.asIdeal) *
            ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η))) :=
        Finset.sum_le_sum fun P _ ↦ hterm_le P
    _ = ((32 : ℝ) ^ (k + 1) * (2 * η)) *
          ∑ P ∈ S_P, Real.log (Ideal.absNorm P.asIdeal) *
            ((1 : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ (1 + η)) := by rw [← Finset.mul_sum]
    _ ≤ ((32 : ℝ) ^ (k + 1) * (2 * η)) * (1 / η + C * L) :=
        mul_le_mul_of_nonneg_left hsum_P_le (by positivity)
    _ = (32 : ℝ) ^ (k + 1) * (2 + 2 * C * lam) := by
        dsimp only [lam]; field_simp [hη0.ne']
    _ ≤ Real.exp (4 * ((k : ℝ) + 1)) * Real.exp ((2 / lam₀ + 2 * C) * lam) :=
        mul_le_mul h32_exp hpre_exp (by positivity) (Real.exp_pos _).le
    _ = Real.exp (4 * ((k : ℝ) + 1) + (2 / lam₀ + 2 * C) * lam) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((4 * (K_hi + 1 / lam₀) + (2 / lam₀ + 2 * C)) * lam) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (1 : ℝ) ≤ (1 / lam₀) * lam := by
          rw [one_div_mul_eq_div]; exact h1_le_lam
        have h2 : (k : ℝ) + 1 ≤ (K_hi + 1 / lam₀) * lam := by
          linarith [show (K_hi + 1 / lam₀) * lam = K_hi * lam + (1 / lam₀) * lam by ring]
        linarith [show (4 * (K_hi + 1 / lam₀) + (2 / lam₀ + 2 * C)) * lam =
          4 * ((K_hi + 1 / lam₀) * lam) + (2 / lam₀ + 2 * C) * lam by ring]

/-- **Prime-polynomial zero detector**: given `A₁ ≥ 1` and `lam₀ > 0`, there exist
absolute constants `A₂ ≥ A₁ + 1`, `K_hi ≥ 1`, `C_det ≥ 1`, `C_L2 ≥ 1` such that whenever
`M = Q * T ^ n ≥ 2`, `1 - 1/100 ≤ σ < 1`, and `λ = (1 - σ) log M ≥ lam₀`, the `L²` norm of the
prime-polynomial weights on `S_P = {P | M^{A₁} < N(P) ≤ M^{A₂}}` is at most `exp (C_L2 λ)`, and
every critical zero `ρ₀` of `heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character` in
`σ ≤ Re ρ₀ < 1`, `|Im ρ₀| ≤ T` (avoiding `χ = 1 ∧ |Im ρ₀| ≤ 32 (1 - σ)`) produces an index
`k ∈ [1, ⌊K_hi λ⌋₊]` where the prime polynomial has modulus `≥ exp (-C_det λ)`. -/
theorem exists_prime_poly_large_of_zero
    {A₁ lam₀ : ℝ} (hA₁ : 1 ≤ A₁) (hlam₀ : 0 < lam₀) :
    ∃ (A₂ K_hi C_det C_L2 : ℝ),
      A₁ + 1 ≤ A₂ ∧ 1 ≤ K_hi ∧ 1 ≤ C_det ∧ 1 ≤ C_L2 ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
        (T σ : ℝ),
        1 ≤ T →
        2 ≤ (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K →
        1 - 1 / 100 ≤ σ → σ < 1 →
        lam₀ ≤ (1 - σ) * Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K) →
        ∀ (S_P : Finset (HeightOneSpectrum (𝓞 K))),
          (∀ P : HeightOneSpectrum (𝓞 K),
            P ∈ S_P ↔
              ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
                (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                T ^ Module.finrank ℚ K) ^ A₁ < (Ideal.absNorm P.asIdeal : ℝ) ∧
              (Ideal.absNorm P.asIdeal : ℝ) ≤
                ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
                  (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                  T ^ Module.finrank ℚ K) ^ A₂) →
          (∀ (k : ℕ), 1 ≤ k →
            (k : ℝ) ≤ K_hi * ((1 - σ) * Real.log ((((NumberField.discr K).natAbs *
              Ideal.absNorm 𝔪.finitePart * (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              T ^ Module.finrank ℚ K)) →
            ∑ P ∈ S_P, (Ideal.absNorm P.asIdeal : ℝ) *
              ‖(((2 * (1 - σ) : ℝ) : ℂ) ^ (k + 1) *
                ((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) ^ (k + 1) / (k.factorial : ℂ)) /
                (Ideal.absNorm P.asIdeal : ℂ) ^ ((1 + (1 - σ) : ℝ) : ℂ)‖ ^ 2 ≤
              Real.exp (C_L2 * ((1 - σ) * Real.log ((((NumberField.discr K).natAbs *
                Ideal.absNorm 𝔪.finitePart *
                (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                T ^ Module.finrank ℚ K)))) ∧
          (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) {ρ₀ : ℂ},
            σ ≤ ρ₀.re → ρ₀.re < 1 → |ρ₀.im| ≤ T →
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character ρ₀ = 0 →
            ¬ (χ = 1 ∧ |ρ₀.im| ≤ 32 * (1 - σ)) →
            ∃ k ∈ Finset.Icc 1 ⌊K_hi * ((1 - σ) * Real.log ((((NumberField.discr K).natAbs *
              Ideal.absNorm 𝔪.finitePart * (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
              T ^ Module.finrank ℚ K))⌋₊,
              Real.exp (-C_det * ((1 - σ) * Real.log ((((NumberField.discr K).natAbs *
                Ideal.absNorm 𝔪.finitePart *
                (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                T ^ Module.finrank ℚ K))) ≤
                ‖∑ P ∈ S_P,
                  ((((2 * (1 - σ) : ℝ) : ℂ) ^ (k + 1) *
                    ((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) ^ (k + 1) / (k.factorial : ℂ)) /
                    (Ideal.absNorm P.asIdeal : ℂ) ^ ((1 + (1 - σ) : ℝ) : ℂ)) *
                  χ.toMultiplicativeIdealWeight P.asIdeal *
                  (Ideal.absNorm P.asIdeal : ℂ) ^ (-(ρ₀.im : ℂ) * Complex.I)‖) := by
  obtain ⟨C₁, hC₁1, hLoc⟩ := zeroCount_disk_and_sum_inv_sq_le
  obtain ⟨C₂, hC₂1, hCauchy⟩ := cauchy_iteratedDeriv_near_zeros_bound
  set C : ℝ := max C₁ C₂
  have hC1 : 1 ≤ C := le_trans hC₁1 (le_max_left _ _)
  have hC1_le : C₁ ≤ C := le_max_left _ _
  have hC2_le : C₂ ≤ C := le_max_right _ _
  set C_N : ℝ := 15 / lam₀ + 165 * C
  have hCN_pos : 0 < C_N := by positivity
  set C_E : ℝ := 444 / lam₀ + 152 * C
  have hCE_pos : 0 < C_E := by positivity
  set K_m : ℝ := max (16 * A₁ + 1) (max (64 * C_N) (max (16 * C_E) (8 / lam₀)))
  have hKm_pos : 0 < K_m := lt_of_lt_of_le (by positivity : (0 : ℝ) < 16 * A₁ + 1) (le_max_left _ _)
  set K_hi : ℝ := K_m + 1 / lam₀ + C_N
  have hKhi1 : 1 ≤ K_hi := by
    have : 16 * A₁ + 1 ≤ K_m := le_max_left _ _
    have : 0 < 1 / lam₀ := by positivity
    linarith
  set A₂ : ℝ := 12 * K_hi
  have hA2_ge : A₁ + 1 ≤ A₂ := by
    have : 16 * A₁ + 1 ≤ K_m := le_max_left _ _
    have : 0 < 1 / lam₀ := by positivity
    linarith
  set C_det : ℝ := K_hi / 8 + 8 * C_N + 1 / lam₀
  have hCdet1 : 1 ≤ C_det := by
    have h1 : 1 ≤ 8 * C_N := by
      have : 165 * C ≤ C_N := by
        dsimp only [C_N]; linarith [div_pos (by norm_num : (0 : ℝ) < 15) hlam₀]
      linarith
    have h2 : 0 ≤ K_hi / 8 := by positivity
    have h3 : 0 < 1 / lam₀ := by positivity
    dsimp only [C_det]; linarith
  set C_L2 : ℝ := 4 * (K_hi + 1 / lam₀) + (2 / lam₀ + 2 * C)
  have hCL2_1 : 1 ≤ C_L2 := by
    have : 0 < 1 / lam₀ := by positivity
    have : 0 < 2 / lam₀ := by positivity
    linarith
  refine ⟨A₂, K_hi, C_det, C_L2, hA2_ge, hKhi1, hCdet1, hCL2_1, ?_⟩
  intro K _ _ 𝔪 T σ hT hM2 hσ_lo hσ_hi hlam_ge S_P hSP
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  set M : ℝ := (Q : ℝ) * T ^ n
  set L : ℝ := Real.log M
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set η : ℝ := 1 - σ
  have hη0 : 0 < η := by linarith
  have hη100 : η ≤ 1 / 100 := by linarith
  set lam : ℝ := η * L
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀ hlam_ge
  have h1_le_lam : 1 ≤ lam / lam₀ := (one_le_div hlam₀).mpr hlam_ge
  let d₁ := rayClassLFunctionData
    (PrimitiveRayClassCharacter.of (1 : GlobalNumberFields.RayClassCharacter 𝔪))
  have hd₁_spec := heckeTateDataSpec_rayClassLFunctionData
    (PrimitiveRayClassCharacter.of (1 : GlobalNumberFields.RayClassCharacter 𝔪))
  obtain ⟨hzeta_bd, _, _, _, _⟩ := hLoc K 𝔪 1 T hT hM2 d₁ hd₁_spec
  have hprime_sum_le (r : ℝ) (hr0 : 0 < r) (hr12 : r ≤ 1 / 2) :
      Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + r)) ^ (pe.2 + 1)) ∧
      (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + r)) ^ (pe.2 + 1)) ≤
        1 / r + C * L := by
    have hre_s : (1 : ℝ) < ((1 + r : ℝ) : ℂ).re := by simp [hr0]
    obtain ⟨hs1, heq1⟩ := re_neg_logDeriv_LSeries_eq_tsum
      (1 : GlobalNumberFields.RayClassCharacter
        (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight hre_s
    have hcongr (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
        Real.log (Ideal.absNorm pe.1.asIdeal) *
            (((1 : GlobalNumberFields.RayClassCharacter
                (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight.val pe.1.asIdeal /
              (Ideal.absNorm pe.1.asIdeal : ℂ) ^ ((1 + r : ℝ) : ℂ)) ^ (pe.2 + 1)).re =
          Real.log (Ideal.absNorm pe.1.asIdeal) *
            ((1 : ℝ) / (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (1 + r)) ^ (pe.2 + 1) := by
      have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) := by
        linarith [TauCeti.two_le_absNorm_asIdeal_real pe.1]
      have hw1 : (1 : GlobalNumberFields.RayClassCharacter
          (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight.val pe.1.asIdeal = 1 := by
        rw [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
          GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _
            (by rw [GlobalNumberFields.Modulus.support_one, Finset.coe_empty]
                exact Ideal.isPrimeTo_empty.mpr pe.1.ne_bot)]
        simp
      rw [hw1, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hNpos.le,
        ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.ofReal_re]
    refine ⟨hs1.congr hcongr, ?_⟩
    rw [← tsum_congr hcongr, ← heq1]
    exact (hzeta_bd hr0 hr12).trans (by nlinarith [hL_pos, hC1_le])
  constructor
  · intro k _ hk_le
    obtain ⟨hsum_η, htsum_η⟩ := hprime_sum_le η hη0 (by linarith)
    exact prime_poly_l2_bound hη0 hlam₀ (by linarith) hlam_ge hk_le S_P hsum_η htsum_η
  · intro χ ρ₀ hρ_lo hρ_hi hρ_im hρ_zero hnotpole
    set γ : ℝ := ρ₀.im
    set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * Complex.I
    let d := rayClassLFunctionData (PrimitiveRayClassCharacter.of χ)
    have hspec := heckeTateDataSpec_rayClassLFunctionData (PrimitiveRayClassCharacter.of χ)
    obtain ⟨hZ_fin, hZ_props⟩ := hCauchy K 𝔪 χ T hT hM2 d hspec hη0 hη100 hρ_im hnotpole
    obtain ⟨hN_le_raw, hcauchy_k⟩ := hZ_props hZ_fin
    have hN_le : (∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℝ)) ≤
        C_N * lam := by
      have h1 : 15 ≤ (15 / lam₀) * lam := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlam₀]; linarith
      have h2 : 165 * C₂ * lam ≤ 165 * C * lam :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hC2_le (by norm_num : (0 : ℝ) ≤ 165)) hlam_pos.le
      dsimp only [C_N]
      have h3 : (15 / lam₀ + 165 * C) * lam = (15 / lam₀) * lam + 165 * C * lam := by ring
      linarith [hN_le_raw]
    have hρ₀_ord_pos : 0 < analyticOrderNatAt d.entireCompletion ρ₀ := by
      have h0_ne : d.entireCompletion 0 ≠ 0 := fun h0 ↦ by
        have := (entireCompletion_zero_in_strip_zd hspec h0).1; simp at this
      have hρp : d.polarOrder ρ₀ = 0 := polarOrder_eq_zero_of_ne_zero_one hspec
        (fun h0 ↦ by subst h0; simp at hρ_lo; linarith)
        (fun h1 ↦ by subst h1; simp at hρ_hi)
      have hord := analyticOrderNatAt_entireCompletion_eq_lFunction_zd
        hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.1 h0_ne
        (by linarith : 0 < ρ₀.re) hρp
      have hEρ : d.entireCompletion ρ₀ = 0 :=
        hord.1.mpr (by rw [heckeLFunctionC_eq_lFunction_zd hspec]; exact hρ_zero)
      have hE_an : AnalyticAt ℂ d.entireCompletion ρ₀ :=
        hspec.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion.analyticAt ρ₀
      have hE_ntop : analyticOrderAt d.entireCompletion ρ₀ ≠ ⊤ := fun htop ↦
        h0_ne (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun z _ ↦ hspec.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion.analyticAt z)
          isPreconnected_univ (mem_univ ρ₀) (analyticOrderAt_eq_top.mp htop) (mem_univ 0))
      have hE_ne0 : analyticOrderAt d.entireCompletion ρ₀ ≠ 0 :=
        mt hE_an.analyticOrderAt_eq_zero.mp (not_not.mpr hEρ)
      cases ho : analyticOrderAt d.entireCompletion ρ₀ with
      | top => exact absurd ho hE_ntop
      | coe m =>
        simp only [analyticOrderNatAt, ho, ENat.toNat_natCast]
        have hm0 : m ≠ 0 := by intro hm; rw [hm] at ho; exact hE_ne0 ho
        omega
    have hρ₀_dist : ‖ρ₀ - s₀‖ ≤ 2 * η := by
      have hsub : ρ₀ - s₀ = ((ρ₀.re - (1 + η) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [s₀, γ]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hρ₀_mem : ρ₀ ∈ hZ_fin.toFinset :=
      hZ_fin.mem_toFinset.mpr ⟨hρ₀_ord_pos.ne', by linarith⟩
    have hρ₀_z_ge : 1 ≤ ‖((2 * η : ℝ) : ℂ) / (s₀ - ρ₀)‖ := by
      have hsub : s₀ - ρ₀ = ((1 + η - ρ₀.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [s₀, γ]
      rw [hsub, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith),
        one_le_div (by linarith)]
      linarith
    set idx : Finset (Σ ρ : ℂ, Fin (analyticOrderNatAt d.entireCompletion ρ)) :=
      hZ_fin.toFinset.sigma fun ρ ↦ Finset.univ
    have hidx_card : idx.card = ∑ ρ ∈ hZ_fin.toFinset, analyticOrderNatAt d.entireCompletion ρ := by
      simp [idx]
    have hi₀_mem : (⟨ρ₀, ⟨0, hρ₀_ord_pos⟩⟩ :
        Σ ρ : ℂ, Fin (analyticOrderNatAt d.entireCompletion ρ)) ∈ idx :=
      Finset.mem_sigma.mpr ⟨hρ₀_mem, Finset.mem_univ _⟩
    set m : ℕ := ⌈K_m * lam⌉₊
    have hm_ge : K_m * lam ≤ (m : ℝ) := Nat.le_ceil _
    have hm_le : (m : ℝ) ≤ K_m * lam + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hm_ge8 : 8 ≤ m := by
      have h8 : (8 : ℝ) ≤ K_m * lam := by
        have h1 : 8 / lam₀ ≤ K_m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _))
        have h2 : (8 / lam₀) * lam ≤ K_m * lam := mul_le_mul_of_nonneg_right h1 hlam_pos.le
        have h3 : (8 : ℝ) ≤ (8 / lam₀) * lam := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlam₀]; linarith
        linarith
      exact_mod_cast h8.trans hm_ge
    obtain ⟨kp, hkp_mem, hturan⟩ := exists_turan_powerSum_ge idx ⟨_, hi₀_mem⟩
      (fun x ↦ ((2 * η : ℝ) : ℂ) / (s₀ - x.1)) hi₀_mem hρ₀_z_ge m
    have hkp_ge : m + 1 ≤ kp := (Finset.mem_Icc.mp hkp_mem).1
    have hkp_le : kp ≤ m + idx.card := (Finset.mem_Icc.mp hkp_mem).2
    set k : ℕ := kp - 1
    have hkp_eq : kp = k + 1 := by omega
    have hk_ge_m : m ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    have hk_le_Khi : (k : ℝ) ≤ K_hi * lam := by
      have hcardR : (idx.card : ℝ) ≤ C_N * lam := by
        rw [hidx_card, Nat.cast_sum]; exact hN_le
      have hk_nat : k ≤ m + idx.card := by omega
      have h1 : (1 : ℝ) ≤ (1 / lam₀) * lam := by rw [one_div_mul_eq_div]; exact h1_le_lam
      have hkR : (k : ℝ) ≤ (m : ℝ) + (idx.card : ℝ) := by exact_mod_cast hk_nat
      have hKhi_eq : K_hi * lam = K_m * lam + (1 / lam₀) * lam + C_N * lam := by
        dsimp only [K_hi]; ring
      linarith [hm_le, hcardR, h1, hkR, hKhi_eq]
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hk_le_Khi⟩, ?_⟩
    have hpow_sum_eq : (∑ x ∈ idx, (((2 * η : ℝ) : ℂ) / (s₀ - x.1)) ^ kp) =
        ∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
          (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1) := by
      rw [hkp_eq, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hpow_sum_eq] at hturan
    have hidx_pos : 1 ≤ idx.card := Finset.one_le_card.mpr ⟨_, hi₀_mem⟩
    have hturan_exp : Real.exp (-(m : ℝ) / 8 - 8 * (idx.card : ℝ)) ≤
        ‖∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
          (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)‖ :=
      (turan_lower_bound_exp hidx_pos (by omega)).trans hturan
    have hcauchy_err := hcauchy_k hk1
    have hs₀_re1 : 1 < s₀.re := by simp [s₀]; linarith
    obtain ⟨hdir_sum, hdir_eq⟩ := iteratedDeriv_neg_logDeriv_LSeries_eq_tsum
      (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight hs₀_re1 k
    set term : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun pe ↦
      ((2 * η : ℝ) : ℂ) ^ (k + 1) *
        ((Real.log (Ideal.absNorm pe.1.asIdeal) : ℂ) *
          (((((pe.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm pe.1.asIdeal)) ^ k /
            (k.factorial : ℝ) : ℝ) : ℂ) *
          ((PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.val pe.1.asIdeal /
            (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s₀) ^ (pe.2 + 1))
    have hterm_sum : Summable term := hdir_sum.mul_left _
    have hdir_scaled : ((2 * η : ℝ) : ℂ) ^ (k + 1) *
        (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          iteratedDeriv k (fun z : ℂ ↦
            -logDeriv (LSeries (TauCeti.normCoeff K
              (PrimitiveRayClassCharacter.of
                χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction)) z) s₀) =
        ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, term pe := by
      rw [hdir_eq, ← tsum_mul_left]
    have hmain_eq : (∑ P ∈ S_P, term (P, 0)) =
        ∑ P ∈ S_P,
          ((((2 * η : ℝ) : ℂ) ^ (k + 1) *
            ((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) ^ (k + 1) / (k.factorial : ℂ)) /
            (Ideal.absNorm P.asIdeal : ℂ) ^ ((1 + η : ℝ) : ℂ)) *
          χ.toMultiplicativeIdealWeight P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      have hNP_gt : M ^ A₁ < (Ideal.absNorm P.asIdeal : ℝ) := ((hSP P).mp hP).1
      have hNpos : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
        linarith [TauCeti.two_le_absNorm_asIdeal_real P]
      have hNne : (Ideal.absNorm P.asIdeal : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      have hNP_gt_m : Ideal.absNorm 𝔪.finitePart < Ideal.absNorm P.asIdeal := by
        have hM_ge : (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ M ^ A₁ := by
          have h1 : Ideal.absNorm 𝔪.finitePart ≤ Q := by
            dsimp only [Q]
            have hd1 : 1 ≤ (NumberField.discr K).natAbs :=
              Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
            have hn1 : 1 ≤ n ^ n := Nat.pow_pos Module.finrank_pos
            calc Ideal.absNorm 𝔪.finitePart
                = 1 * Ideal.absNorm 𝔪.finitePart * 1 := by ring
              _ ≤ (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ hd1) hn1
          have h2 : (Q : ℝ) ≤ M :=
            le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hT)
          have h3 : M ≤ M ^ A₁ := by
            conv_lhs => rw [← Real.rpow_one M]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) hA₁
          exact (Nat.cast_le.mpr h1).trans (h2.trans h3)
        exact_mod_cast lt_of_le_of_lt hM_ge hNP_gt
      have hnot_mem : P ∉ 𝔪.support := by
        intro hmem
        have hdvd : P.asIdeal ∣ 𝔪.finitePart :=
          (GlobalNumberFields.Modulus.mem_support_iff 𝔪 P).mp hmem
        have hle := Nat.le_of_dvd
          (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero))
          (Ideal.absNorm.map_dvd hdvd)
        exact absurd hle (not_le_of_gt hNP_gt_m)
      have hprime_to : Ideal.IsPrimeTo P.asIdeal 𝔪.support :=
        Ideal.isPrimeTo_asIdeal_iff.mpr hnot_mem
      have hw_eq : (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.val P.asIdeal =
          χ.toMultiplicativeIdealWeight P.asIdeal := by
        have h1 := congrArg (fun w : TauCeti.UnitaryIdealWeight K ↦ w.val P.asIdeal)
          (GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_induced
            (PrimitiveRayClassCharacter.conductor_of_dvd χ)
            (PrimitiveRayClassCharacter.of χ).character)
        rw [PrimitiveRayClassCharacter.induced_character_of χ,
          GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
          TauCeti.UnitaryIdealWeight.val_restrictAway,
          TauCeti.MultiplicativeIdealWeight.restrictAway_apply, ite_eq_left hprime_to] at h1
        exact h1.symm
      have hcpow_split : (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ =
          (Ideal.absNorm P.asIdeal : ℂ) ^ ((1 + η : ℝ) : ℂ) *
            ((Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ : ℂ) * Complex.I))⁻¹ := by
        rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hNne]
        congr 1; dsimp only [s₀]; ring
      dsimp only [term]
      rw [hw_eq, hcpow_split]
      simp only [zero_add, Nat.cast_one, one_mul, pow_one, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_natCast]
      have hne1 : (Ideal.absNorm P.asIdeal : ℂ) ^ ((1 + η : ℝ) : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl hNne)
      have hne2 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ : ℂ) * Complex.I) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl hNne)
      have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [pow_succ ((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) k]
      field_simp [hne1, hne2, hfac_ne]
    have hA₁_k : 16 * A₁ * (η * Real.log M) ≤ (k : ℝ) := by
      have hkm_A1 : 16 * A₁ ≤ K_m := le_trans (by linarith) (le_max_left _ _)
      have hkR : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge_m
      have h1 : (16 * A₁) * lam ≤ K_m * lam := mul_le_mul_of_nonneg_right hkm_A1 hlam_pos.le
      dsimp only [lam] at h1 hm_ge
      linarith
    have hA₂_k : 12 * (k : ℝ) ≤ A₂ * (η * Real.log M) := by
      dsimp only [A₂]
      have h1 : 12 * (k : ℝ) ≤ 12 * (K_hi * lam) :=
        mul_le_mul_of_nonneg_left hk_le_Khi (by norm_num)
      dsimp only [lam] at h1
      linarith [show 12 * K_hi * (η * Real.log M) = 12 * (K_hi * (η * Real.log M)) by ring]
    have htail_norm : ‖(∑' pe : HeightOneSpectrum (𝓞 K) × ℕ, term pe) -
        ∑ P ∈ S_P, term (P, 0)‖ ≤ (22 + 12 * C * lam) * (1 / 2 : ℝ) ^ k :=
      prime_poly_dirichlet_tail_bound χ hM2 hη0 hη100 hk1 hA₁_k hA₂_k S_P hSP
        hprime_sum_le hdir_sum
    have htotal_err : ‖(∑ P ∈ S_P, term (P, 0)) +
        ∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
          (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)‖ ≤
        (222 + 76 * C * lam) * (1 / 2 : ℝ) ^ k := by
      have hid : (∑ P ∈ S_P, term (P, 0)) +
          ∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
            (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1) =
          (((∑' pe, term pe) +
            ∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
              (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)) -
            ((∑' pe, term pe) - ∑ P ∈ S_P, term (P, 0))) := by ring
      rw [hid]
      have hc1 : ‖(∑' pe, term pe) +
          ∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
            (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)‖ ≤
          (200 + 64 * C * lam) * (1 / 2 : ℝ) ^ k := by
        rw [← hdir_scaled]
        refine hcauchy_err.trans ?_
        have h1 : (1 / 8 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) k
        have h2 : 2 * (100 + 32 * C₂ * lam) ≤ 200 + 64 * C * lam := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC2_le (by norm_num : (0 : ℝ) ≤ 64)) hlam_pos.le
          linarith
        exact mul_le_mul h2 h1 (by positivity) (by positivity)
      calc ‖((∑' pe, term pe) +
              ∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
                (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)) -
              ((∑' pe, term pe) - ∑ P ∈ S_P, term (P, 0))‖
          ≤ ‖(∑' pe, term pe) +
              ∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
                (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)‖ +
            ‖(∑' pe, term pe) - ∑ P ∈ S_P, term (P, 0)‖ := norm_sub_le _ _
        _ ≤ (200 + 64 * C * lam) * (1 / 2 : ℝ) ^ k + (22 + 12 * C * lam) * (1 / 2 : ℝ) ^ k :=
            add_le_add hc1 htail_norm
        _ = (222 + 76 * C * lam) * (1 / 2 : ℝ) ^ k := by ring
    have herr_le_half : (222 + 76 * C * lam) * (1 / 2 : ℝ) ^ k ≤
        (1 / 2 : ℝ) * Real.exp (-(m : ℝ) / 8 - 8 * (idx.card : ℝ)) := by
      have h2_le_exp : 2 * (222 + 76 * C * lam) ≤ Real.exp ((m : ℝ) / 8) := by
        have h1 : 2 * (222 + 76 * C * lam) ≤ C_E * lam := by
          have h444 : 444 ≤ (444 / lam₀) * lam := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlam₀]; linarith
          dsimp only [C_E]
          linarith [show (444 / lam₀ + 152 * C) * lam = (444 / lam₀) * lam + 152 * C * lam by ring]
        have h2 : 16 * C_E ≤ K_m :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have h3 : (16 * C_E) * lam ≤ K_m * lam := mul_le_mul_of_nonneg_right h2 hlam_pos.le
        have h4 : C_E * lam ≤ (m : ℝ) / 8 := by linarith [hm_ge]
        linarith [Real.add_one_le_exp ((m : ℝ) / 8)]
      have hhalf_exp : (1 / 2 : ℝ) ^ k ≤ Real.exp (-(m : ℝ) / 2) := by
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h2e : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
              rw [← Real.exp_natCast_mul]; norm_num
              linarith [Real.exp_one_lt_d9]
            exact le_of_sq_le_sq hsq (by norm_num)
          exact (Real.le_log_iff_exp_le (by norm_num)).mpr h2e
        have hk_geR : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge_m
        have hprod : (m : ℝ) / 2 ≤ (k : ℝ) * Real.log 2 := by
          have h1 : (m : ℝ) * (1 / 2 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
            mul_le_mul hk_geR hlog2 (by norm_num) (Nat.cast_nonneg k)
          linarith
        calc (1 / 2 : ℝ) ^ k = (Real.exp (-Real.log 2)) ^ k := by
              rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
          _ = Real.exp (-((k : ℝ) * Real.log 2)) := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ Real.exp (-(m : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith)
      have hN_small : 8 * (idx.card : ℝ) ≤ (m : ℝ) / 8 := by
        have hcardR : (idx.card : ℝ) ≤ C_N * lam := by
          rw [hidx_card, Nat.cast_sum]; exact hN_le
        have h64 : 64 * C_N ≤ K_m := le_trans (le_max_left _ _) (le_max_right _ _)
        have h64_lam : (64 * C_N) * lam ≤ K_m * lam := mul_le_mul_of_nonneg_right h64 hlam_pos.le
        linarith [hm_ge]
      have h2_prod : 2 * ((222 + 76 * C * lam) * (1 / 2 : ℝ) ^ k) ≤
          Real.exp (-(m : ℝ) / 8 - 8 * (idx.card : ℝ)) := by
        calc 2 * ((222 + 76 * C * lam) * (1 / 2 : ℝ) ^ k)
            = (2 * (222 + 76 * C * lam)) * (1 / 2 : ℝ) ^ k := by ring
          _ ≤ Real.exp ((m : ℝ) / 8) * Real.exp (-(m : ℝ) / 2) :=
              mul_le_mul h2_le_exp hhalf_exp (by positivity) (Real.exp_pos _).le
          _ = Real.exp ((m : ℝ) / 8 + -(m : ℝ) / 2) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-(m : ℝ) / 8 - 8 * (idx.card : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
      linarith
    have hmain_ge : (1 / 2 : ℝ) * Real.exp (-(m : ℝ) / 8 - 8 * (idx.card : ℝ)) ≤
        ‖∑ P ∈ S_P, term (P, 0)‖ := by
      have hrev : ‖∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
            (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)‖ ≤
          ‖∑ P ∈ S_P, term (P, 0)‖ +
          ‖(∑ P ∈ S_P, term (P, 0)) +
            ∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
              (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)‖ := by
        have hsub : (∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
              (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)) =
            ((∑ P ∈ S_P, term (P, 0)) +
              ∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
                (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)) - ∑ P ∈ S_P, term (P, 0) := by ring
        conv_lhs => rw [hsub]
        linarith [norm_sub_le ((∑ P ∈ S_P, term (P, 0)) +
          ∑ ρ ∈ hZ_fin.toFinset, (analyticOrderNatAt d.entireCompletion ρ : ℂ) *
            (((2 * η : ℝ) : ℂ) / (s₀ - ρ)) ^ (k + 1)) (∑ P ∈ S_P, term (P, 0))]
      linarith
    rw [← hmain_eq]
    refine le_trans ?_ hmain_ge
    have h2_exp : (1 / 2 : ℝ) ≥ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    calc Real.exp (-C_det * lam)
        ≤ Real.exp (-1 + (-(m : ℝ) / 8 - 8 * (idx.card : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have hcardR : (idx.card : ℝ) ≤ C_N * lam := by
            rw [hidx_card, Nat.cast_sum]; exact hN_le
          have h1 : (1 : ℝ) ≤ (1 / lam₀) * lam := by rw [one_div_mul_eq_div]; exact h1_le_lam
          have hm_le_Khi : (m : ℝ) ≤ K_hi * lam := by
            have hKhi_eq : K_hi * lam = K_m * lam + (1 / lam₀) * lam + C_N * lam := by
              dsimp only [K_hi]; ring
            have hCN_nn : 0 ≤ C_N * lam := by positivity
            linarith [hm_le, h1, hKhi_eq]
          have hdet_eq : C_det * lam = (K_hi * lam) / 8 + 8 * (C_N * lam) + (1 / lam₀) * lam := by
            dsimp only [C_det]; ring
          linarith [hdet_eq, hm_le_Khi, hcardR, h1]
      _ = Real.exp (-1) * Real.exp (-(m : ℝ) / 8 - 8 * (idx.card : ℝ)) := Real.exp_add _ _
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(m : ℝ) / 8 - 8 * (idx.card : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_exp (Real.exp_pos _).le

end TauCeti.LFunctions
