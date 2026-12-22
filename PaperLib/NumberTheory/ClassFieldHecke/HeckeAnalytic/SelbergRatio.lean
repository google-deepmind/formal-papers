/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.MellinShift
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.TuranPowerSum

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus

/-!
# Residue Bounds and Unconditional Selberg Sieve Ratio

This module establishes the `n`-uniform residue, ideal-count, and Selberg-sieve ratio estimates
from Part 1 of `MellinShift`:

* `mellin_one_real_bound`: real-valued smooth Mellin asymptotic for the ideal counting function.
* `idealNormLeFinset_card_le`: `#{𝔞 ≠ ⊥ : N(𝔞) ≤ z} ≤ C_card * Q₀^6 * z`.
* `dedekindZeta_residue_div_selbergG_le`: `ρ_K / selbergG K (M ^ A₀) ≤ (Real.log M)⁻¹`
  unconditionally for all `M ≥ 2` dominating `Q₀ = |d_K| * n^n` (no Siegel-zero lower bound on
  `ρ_K` is required).
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Metric Set Topology
open scoped BigOperators nonZeroDivisors NumberField Real

attribute [local instance] Classical.propDecidable

namespace TauCeti.LFunctions

/-- Smooth twisted Mellin asymptotic bound (Part 1 of `hecke_mellin_bounds`). -/
abbrev MellinPart1Hyp (C_mel : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
    (χ : GlobalNumberFields.RayClassCharacter 𝔪) (τ Y : ℝ), 0 < Y →
      Summable (fun n : ℕ ↦
          TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction n *
          (n : ℂ) ^ (-(τ : ℂ) * I) * (Real.exp (-(n : ℝ) / Y) : ℂ)) ∧
      ‖(∑' n : ℕ, TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction n *
          (n : ℂ) ^ (-(τ : ℂ) * I) * (Real.exp (-(n : ℝ) / Y) : ℂ)) -
        (if χ = 1 then (rayClassResidue K 𝔪 : ℂ) * (Y : ℂ) ^ (1 - (τ : ℂ) * I) *
          Complex.Gamma (1 - (τ : ℂ) * I) else 0)‖ ≤
        C_mel * (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 5 *
        (|τ| + 3) ^ (Module.finrank ℚ K) * Y ^ (1 / 2 : ℝ)

/-! ### 1. Elementary Numeric and Ideal-Norm Sum Helpers -/

private lemma pow_base_le_const_mul_pow_self (c : ℝ) (hc : 1 ≤ c) (k : ℕ) (hk : 1 ≤ k) :
    c ^ k ≤ c ^ ⌈c⌉₊ * ((k ^ k : ℕ) : ℝ) := by
  have hcpos : 0 < c := by linarith
  by_cases hkc : k ≤ ⌈c⌉₊
  · have h1 : c ^ k ≤ c ^ ⌈c⌉₊ := pow_le_pow_right₀ hc hkc
    have hkk : (1 : ℝ) ≤ ((k ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k k hk
    nlinarith [pow_nonneg hcpos.le ⌈c⌉₊]
  · push Not at hkc
    have hck : c ≤ (k : ℝ) := (Nat.le_ceil c).trans (by exact_mod_cast hkc.le)
    have h1 : c ^ k ≤ ((k ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ hcpos.le hck k
    have hc1 : 1 ≤ c ^ ⌈c⌉₊ := one_le_pow₀ hc
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) k]

theorem five_pow_le_mul_pow_self (k : ℕ) (hk : 1 ≤ k) :
    (5 : ℝ) ^ k ≤ 3125 * ((k ^ k : ℕ) : ℝ) := by
  have h := pow_base_le_const_mul_pow_self 5 (by norm_num) k hk
  have hc : ⌈(5 : ℝ)⌉₊ = 5 := by norm_num
  rw [hc, show (5 : ℝ) ^ 5 = 3125 by norm_num] at h; exact h

theorem three_pow_le_mul_pow_self (k : ℕ) (hk : 1 ≤ k) :
    (3 : ℝ) ^ k ≤ 27 * ((k ^ k : ℕ) : ℝ) := by
  have h := pow_base_le_const_mul_pow_self 3 (by norm_num) k hk
  have hc : ⌈(3 : ℝ)⌉₊ = 3 := by norm_num
  rw [hc, show (3 : ℝ) ^ 3 = 27 by norm_num] at h; exact h

theorem normCoeff_one_eq_natCast (K : Type) [Field K] [NumberField K] (m : ℕ) :
    TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m =
      ((Ideal.absNormFiber (𝓞 K) m).card : ℂ) := by
  rw [TauCeti.normCoeff_eq_sum_absNormFiber]
  have h1 : ∀ I ∈ Ideal.absNormFiber (𝓞 K) m, (1 : TauCeti.IdealArithmeticFunction K) I = 1 :=
    fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma normCoeff_one_re (K : Type) [Field K] [NumberField K] (m : ℕ) :
    (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re =
      ((Ideal.absNormFiber (𝓞 K) m).card : ℝ) := by
  rw [normCoeff_one_eq_natCast]; simp

private lemma normCoeff_one_im (K : Type) [Field K] [NumberField K] (m : ℕ) :
    (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).im = 0 := by
  rw [normCoeff_one_eq_natCast]; simp

private lemma normCoeff_one_nonneg (K : Type) [Field K] [NumberField K] (m : ℕ) :
    0 ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re := by
  rw [normCoeff_one_re]; exact Nat.cast_nonneg _

theorem rayClassResidue_modulus_one (K : Type) [Field K] [NumberField K] :
    rayClassResidue K (GlobalNumberFields.Modulus.one K) = NumberField.dedekindZeta_residue K := by
  rw [rayClassResidue_def, GlobalNumberFields.Modulus.support_one, Finset.prod_empty, mul_one]

private lemma sum_idealNormLeFinset_eq_sum_Icc (K : Type) [Field K] [NumberField K]
    (z : ℝ) (g : ℕ → ℝ) :
    ∑ 𝔞 ∈ idealNormLeFinset K z, g (Ideal.absNorm 𝔞) =
      ∑ m ∈ Finset.Icc 1 ⌊z⌋₊,
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * g m := by
  classical
  have hmaps : ∀ 𝔞 ∈ idealNormLeFinset K z, Ideal.absNorm 𝔞 ∈ Finset.Icc 1 ⌊z⌋₊ := by
    intro 𝔞 h𝔞
    rcases mem_idealNormLeFinset.mp h𝔞 with ⟨h0, hle⟩
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h0),
      Nat.le_floor hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [normCoeff_one_re]
  have hcard : ((idealNormLeFinset K z).filter (fun 𝔞 ↦ Ideal.absNorm 𝔞 = m)).card =
      (Ideal.absNormFiber (𝓞 K) m).card := by
    refine Finset.card_bij (fun 𝔞 h𝔞 ↦ ⟨𝔞, mem_nonZeroDivisors_of_ne_zero
        (mem_idealNormLeFinset.mp (Finset.mem_filter.mp h𝔞).1).1⟩) ?_ ?_ ?_
    · intro 𝔞 h𝔞
      exact Ideal.mem_absNormFiber.mpr (Finset.mem_filter.mp h𝔞).2
    · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
    · intro I hI
      have hIm : Ideal.absNorm (I : Ideal (𝓞 K)) = m := Ideal.mem_absNormFiber.mp hI
      have hI0 : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
      have hmz : (m : ℝ) ≤ z := by
        have hfl := (Finset.mem_Icc.mp hm).2
        have h0z : 0 ≤ z := by
          by_contra hz; push Not at hz
          rw [Nat.floor_of_nonpos hz.le] at hfl
          linarith [(Finset.mem_Icc.mp hm).1]
        exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le h0z)
      exact ⟨I.val, Finset.mem_filter.mpr ⟨mem_idealNormLeFinset.mpr ⟨hI0, hIm.symm ▸ hmz⟩, hIm⟩,
        Subtype.ext rfl⟩
  rw [Finset.sum_congr rfl (fun 𝔞 h𝔞 ↦ by rw [(Finset.mem_filter.mp h𝔞).2]),
    Finset.sum_const, nsmul_eq_mul, hcard]

theorem mellin_one_real_bound {C_mel : ℝ} (hMellin : MellinPart1Hyp C_mel)
    (K : Type) [Field K] [NumberField K] (Y : ℝ) (hY : 0 < Y) :
    Summable (fun m : ℕ ↦
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          Real.exp (-(m : ℝ) / Y)) ∧
    |(∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          Real.exp (-(m : ℝ) / Y)) - NumberField.dedekindZeta_residue K * Y| ≤
      27 * C_mel * (((NumberField.discr K).natAbs *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 6 * Y ^ (1 / 2 : ℝ) := by
  have h1 := hMellin K (GlobalNumberFields.Modulus.one K) 1 0 Y hY
  have hcoeff : (1 : GlobalNumberFields.RayClassCharacter
      (GlobalNumberFields.Modulus.one K)).toUnitaryIdealWeight.toIdealArithmeticFunction =
      (1 : TauCeti.IdealArithmeticFunction K) := by
    rw [GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  have hterm (m : ℕ) :
      TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m *
          (m : ℂ) ^ (-((0 : ℝ) : ℂ) * I) * (Real.exp (-(m : ℝ) / Y) : ℂ) =
        (((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          Real.exp (-(m : ℝ) / Y) : ℝ) : ℂ) := by
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one,
        Complex.ofReal_mul]
      congr 1; exact Complex.ext rfl (by rw [normCoeff_one_im, Complex.ofReal_im])
  have hsumC : Summable (fun m : ℕ ↦
      (((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / Y) : ℝ) : ℂ)) := by
    rw [hcoeff] at h1; exact h1.1.congr hterm
  have hsumR : Summable (fun m : ℕ ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / Y)) :=
    (Complex.reCLM.summable hsumC).congr fun m ↦ by
      simp only [Complex.reCLM_apply, Complex.ofReal_re]
  refine ⟨hsumR, ?_⟩
  have hbd := h1.2
  rw [hcoeff, ite_eq_left rfl, rayClassResidue_modulus_one,
    GlobalNumberFields.Modulus.one_finitePart, Ideal.absNorm_top, mul_one] at hbd
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.cpow_one, Complex.Gamma_one,
    mul_one, abs_zero, zero_add] at hbd
  have htsum : (∑' m : ℕ, TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m *
        (m : ℂ) ^ (-((0 : ℝ) : ℂ) * I) * (Real.exp (-(m : ℝ) / Y) : ℂ)) =
      (((∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / Y)) : ℝ) : ℂ) := by
    rw [tsum_congr hterm, Complex.ofReal_tsum]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one] at htsum hbd
  rw [htsum, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hbd
  set Q₀ : ℕ := (NumberField.discr K).natAbs * (Module.finrank ℚ K) ^ (Module.finrank ℚ K)
  have hD1 : 1 ≤ (NumberField.discr K).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  have h3le : (3 : ℝ) ^ Module.finrank ℚ K ≤ 27 * (Q₀ : ℝ) := by
    have h3 := three_pow_le_mul_pow_self (Module.finrank ℚ K) Module.finrank_pos
    have hnn : (((Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ≤ (Q₀ : ℝ) := by
      exact_mod_cast le_mul_of_one_le_left (Nat.zero_le _) hD1
    nlinarith
  have hCmel_nn : 0 ≤ C_mel := by
    by_contra hlt; push Not at hlt
    have hQpos : (0 : ℝ) < (Q₀ : ℝ) := by
      exact_mod_cast Nat.mul_pos hD1 (Nat.one_le_pow _ _ Module.finrank_pos)
    have hneg : C_mel * (Q₀ : ℝ) ^ 5 * (3 : ℝ) ^ Module.finrank ℚ K * Y ^ (1 / 2 : ℝ) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlt (by positivity))
        (by positivity)) (by positivity)
    linarith [abs_nonneg ((∑' m : ℕ,
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / Y)) - NumberField.dedekindZeta_residue K * Y)]
  calc |(∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            Real.exp (-(m : ℝ) / Y)) - NumberField.dedekindZeta_residue K * Y|
      ≤ C_mel * (Q₀ : ℝ) ^ 5 * (3 : ℝ) ^ Module.finrank ℚ K * Y ^ (1 / 2 : ℝ) := hbd
    _ ≤ C_mel * (Q₀ : ℝ) ^ 5 * (27 * (Q₀ : ℝ)) * Y ^ (1 / 2 : ℝ) := by gcongr
    _ = 27 * C_mel * (Q₀ : ℝ) ^ 6 * Y ^ (1 / 2 : ℝ) := by ring

/-! ### 2. Residue Bound, Ideal Count Bound, and `ρ_K / selbergG K (M ^ A₀) ≤ (log M)⁻¹` -/

private lemma dedekindZeta_residue_le_pow_six {C_mel : ℝ} (hC : 0 < C_mel)
    (hMellin : MellinPart1Hyp C_mel) :
    ∃ C_ρ > (0 : ℝ), ∀ (K : Type) [Field K] [NumberField K],
      NumberField.dedekindZeta_residue K ≤
        C_ρ * (((NumberField.discr K).natAbs *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 6 := by
  obtain ⟨C₁, hC₁, hdir⟩ := norm_LSeries_unitary_le_exp_finrank
  obtain ⟨Ce, hCe, hCe_le⟩ := exp_linear_le_const_mul_pow_self C₁
  refine ⟨2 * Ce + 27 * C_mel, by positivity, fun K _ _ ↦ ?_⟩
  set n : ℕ := Module.finrank ℚ K
  set Q₀ : ℕ := (NumberField.discr K).natAbs * n ^ n
  have hD1 : 1 ≤ (NumberField.discr K).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hD1 (Nat.one_le_pow n n Module.finrank_pos)
  have hnn_le : ((n ^ n : ℕ) : ℝ) ≤ (Q₀ : ℝ) := by
    exact_mod_cast le_mul_of_one_le_left (Nat.zero_le _) hD1
  have hm := mellin_one_real_bound hMellin K 1 zero_lt_one
  have hsub := (abs_sub_le_iff.mp hm.2).2
  simp only [mul_one, Real.one_rpow] at hsub
  have hexp_le : ∀ m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
      Real.exp (-(m : ℝ) / 1) ≤
      2 * ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        (m : ℝ) ^ (-(3 / 2 : ℝ))) := fun m ↦ by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hquad : (m : ℝ) ^ (3 / 2 : ℝ) / 2 ≤ Real.exp (m : ℝ) := by
        have h1 : (m : ℝ) ^ (3 / 2 : ℝ) ≤ (m : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        have h2 : (m : ℝ) ^ 2 / 2 ≤ Real.exp (m : ℝ) := by
          have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ m)
          linarith
        rw [Real.rpow_two] at h1; linarith
      have hinv : Real.exp (-(m : ℝ) / 1) ≤ 2 * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
        calc Real.exp (-(m : ℝ) / 1)
            = (Real.exp (m : ℝ))⁻¹ := by rw [div_one, Real.exp_neg]
          _ ≤ ((m : ℝ) ^ (3 / 2 : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) hquad
          _ = 2 * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [inv_div, div_eq_mul_inv, Real.rpow_neg (by linarith)]
      have hnn := normCoeff_one_nonneg K m
      calc (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            Real.exp (-(m : ℝ) / 1)
          ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
              (2 * (m : ℝ) ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hinv hnn
        _ = 2 * ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
              (m : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
  have hLsum : LSeriesSummable
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) (3 / 2 : ℂ) := by
    have h1 := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re
      (1 : TauCeti.UnitaryIdealWeight K) (s := (3 / 2 : ℂ)) (by norm_num)
    rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one] at h1
    exact TauCeti.LSeriesSummable_normCoeff K h1
  have htermL (m : ℕ) :
      LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) (3 / 2 : ℂ) m =
        (((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    by_cases hm0 : m = 0
    · subst hm0; simp [LSeries.term]
    · simp only [LSeries.term, hm0, ite_false, div_eq_mul_inv, Complex.ofReal_mul]
      congr 1
      · exact Complex.ext rfl (by rw [normCoeff_one_im, Complex.ofReal_im])
      · rw [Real.rpow_neg (Nat.cast_nonneg m), Complex.ofReal_inv,
          Complex.ofReal_cpow (Nat.cast_nonneg m), Complex.ofReal_natCast]
        norm_num
  have hsumL_R : Summable (fun m : ℕ ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (Complex.reCLM.summable (hLsum.congr htermL)).congr fun m ↦ by simp
  have htsum_L : (∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
      (m : ℝ) ^ (-(3 / 2 : ℝ))) ≤ Real.exp (C₁ * (n : ℝ)) := by
    have heq : LSeries (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) (3 / 2 : ℂ) =
        (((∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-(3 / 2 : ℝ))) : ℝ) : ℂ) := by
      rw [LSeries, tsum_congr htermL, Complex.ofReal_tsum]
    have hnn : 0 ≤ ∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        (m : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_nonneg fun m ↦
      mul_nonneg (normCoeff_one_nonneg K m) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    have hbd := hdir K (1 : TauCeti.UnitaryIdealWeight K) (s := (3 / 2 : ℂ)) (by norm_num)
    rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one, heq, Complex.norm_real,
      Real.norm_of_nonneg hnn] at hbd
    exact hbd
  have hsum_bd : (∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
      Real.exp (-(m : ℝ) / 1)) ≤ 2 * Ce * (Q₀ : ℝ) ^ 6 := by
    calc (∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            Real.exp (-(m : ℝ) / 1))
        ≤ ∑' m : ℕ, 2 * ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            (m : ℝ) ^ (-(3 / 2 : ℝ))) := hm.1.tsum_le_tsum hexp_le (hsumL_R.mul_left 2)
      _ = 2 * ∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            (m : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
      _ ≤ 2 * Real.exp (C₁ * (n : ℝ)) := mul_le_mul_of_nonneg_left htsum_L zero_le_two
      _ ≤ 2 * (Ce * ((n ^ n : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hCe_le n Module.finrank_pos) zero_le_two
      _ ≤ 2 * (Ce * (Q₀ : ℝ)) := by gcongr
      _ ≤ 2 * (Ce * (Q₀ : ℝ) ^ 6) := by
            gcongr; exact le_self_pow₀ hQ1 (by norm_num)
      _ = 2 * Ce * (Q₀ : ℝ) ^ 6 := by ring
  linarith

theorem idealNormLeFinset_card_le {C_mel : ℝ} (hC : 0 < C_mel)
    (hMellin : MellinPart1Hyp C_mel) :
    ∃ C_card > (0 : ℝ), ∀ (K : Type) [Field K] [NumberField K] (z : ℝ), 1 ≤ z →
      ((idealNormLeFinset K z).card : ℝ) ≤
        C_card * (((NumberField.discr K).natAbs *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 6 * z := by
  obtain ⟨C_ρ, hCρ, hρ_le⟩ := dedekindZeta_residue_le_pow_six hC hMellin
  refine ⟨Real.exp 1 * (C_ρ + 27 * C_mel), by positivity, fun K _ _ z hz ↦ ?_⟩
  set Q₀ : ℕ := (NumberField.discr K).natAbs * (Module.finrank ℚ K) ^ (Module.finrank ℚ K)
  have hm := mellin_one_real_bound hMellin K z (by linarith)
  have hcard_le : ((idealNormLeFinset K z).card : ℝ) ≤
      Real.exp 1 * ∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / z) := by
    have h1 : ((idealNormLeFinset K z).card : ℝ) =
        ∑ 𝔞 ∈ idealNormLeFinset K z, (1 : ℝ) := by simp
    have h2 : ∑ 𝔞 ∈ idealNormLeFinset K z, (1 : ℝ) ≤
        ∑ 𝔞 ∈ idealNormLeFinset K z, Real.exp 1 * Real.exp (-(Ideal.absNorm 𝔞 : ℝ) / z) := by
      refine Finset.sum_le_sum fun 𝔞 h𝔞 ↦ ?_
      rw [← Real.exp_add]
      have hle := (mem_idealNormLeFinset.mp h𝔞).2
      have hdiv : (Ideal.absNorm 𝔞 : ℝ) / z ≤ 1 := (div_le_one (by linarith)).mpr hle
      exact Real.one_le_exp (by rw [neg_div]; linarith)
    rw [h1]
    calc (∑ 𝔞 ∈ idealNormLeFinset K z, (1 : ℝ))
        ≤ ∑ 𝔞 ∈ idealNormLeFinset K z, Real.exp 1 * Real.exp (-(Ideal.absNorm 𝔞 : ℝ) / z) := h2
      _ = Real.exp 1 * ∑ 𝔞 ∈ idealNormLeFinset K z, Real.exp (-(Ideal.absNorm 𝔞 : ℝ) / z) := by
            rw [Finset.mul_sum]
      _ = Real.exp 1 * ∑ m ∈ Finset.Icc 1 ⌊z⌋₊,
            (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
              Real.exp (-(m : ℝ) / z) := by
            rw [sum_idealNormLeFinset_eq_sum_Icc K z (fun m ↦ Real.exp (-(m : ℝ) / z))]
      _ ≤ Real.exp 1 * ∑' m : ℕ,
            (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
              Real.exp (-(m : ℝ) / z) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
            exact hm.1.sum_le_tsum _ fun m _ ↦
              mul_nonneg (normCoeff_one_nonneg K m) (Real.exp_pos _).le
  have htop := (abs_sub_le_iff.mp hm.2).1
  have hz_half : z ^ (1 / 2 : ℝ) ≤ z := by
    have := Real.rpow_le_rpow_of_exponent_le (z := (1 : ℝ)) hz (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hsum_le : (∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
      Real.exp (-(m : ℝ) / z)) ≤ (C_ρ + 27 * C_mel) * (Q₀ : ℝ) ^ 6 * z := by
    have hρ := hρ_le K
    calc (∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            Real.exp (-(m : ℝ) / z))
        ≤ NumberField.dedekindZeta_residue K * z + 27 * C_mel * (Q₀ : ℝ) ^ 6 * z ^ (1 / 2 : ℝ) := by
          linarith
      _ ≤ C_ρ * (Q₀ : ℝ) ^ 6 * z + 27 * C_mel * (Q₀ : ℝ) ^ 6 * z := by gcongr
      _ = (C_ρ + 27 * C_mel) * (Q₀ : ℝ) ^ 6 * z := by ring
  calc ((idealNormLeFinset K z).card : ℝ)
      ≤ Real.exp 1 * ((C_ρ + 27 * C_mel) * (Q₀ : ℝ) ^ 6 * z) :=
        hcard_le.trans (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos 1).le)
    _ = Real.exp 1 * (C_ρ + 27 * C_mel) * (Q₀ : ℝ) ^ 6 * z := by ring

private lemma intervalIntegral_exp_neg_div_sq {x Y₁ Y₂ : ℝ} (hx : 0 < x)
    (hY₁ : 0 < Y₁) (hY : Y₁ ≤ Y₂) :
    ∫ Y in Y₁..Y₂, Real.exp (-x / Y) * Y⁻¹ ^ 2 =
      (Real.exp (-x / Y₂) - Real.exp (-x / Y₁)) / x := by
  have hderiv : ∀ Y ∈ uIcc Y₁ Y₂,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-x / t) / x) (Real.exp (-x / Y) * Y⁻¹ ^ 2) Y := by
    intro Y hYmem
    rw [uIcc_of_le hY] at hYmem
    have hYpos : 0 < Y := lt_of_lt_of_le hY₁ hYmem.1
    have h1 : HasDerivAt (fun t : ℝ ↦ -x / t) (x / Y ^ 2) Y := by
      have hi := hasDerivAt_inv hYpos.ne'
      have hm := hi.const_mul (-x)
      convert hm using 1
      · ext t; ring
      · field_simp [hYpos.ne']
    have h2 := (h1.exp).div_const x
    convert h2 using 1
    field_simp [hx.ne', hYpos.ne']
  have hcont : ContinuousOn (fun Y : ℝ ↦ Real.exp (-x / Y) * Y⁻¹ ^ 2) (uIcc Y₁ Y₂) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuousOn_id fun Y hYmem ↦ by
      rw [uIcc_of_le hY] at hYmem; exact (lt_of_lt_of_le hY₁ hYmem.1).ne')).mul
      ((continuousOn_inv₀.mono fun Y hYmem ↦ by
        rw [uIcc_of_le hY] at hYmem; exact (lt_of_lt_of_le hY₁ hYmem.1).ne').pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, sub_div]

/-- **Unconditional ratio bound `ρ_K / selbergG K (M ^ A₀) ≤ (Real.log M)⁻¹`** for all number
fields `K` and all `M ≥ 2` dominating `|d_K| * [K : ℚ]^[K : ℚ]`. Requires no lower bound on the
Dedekind zeta residue `ρ_K`. -/
theorem dedekindZeta_residue_div_selbergG_le {C_mel : ℝ} (hC : 0 < C_mel)
    (hMellin : MellinPart1Hyp C_mel) :
    ∃ A₀ : ℕ, 1 ≤ A₀ ∧ ∀ (K : Type) [Field K] [NumberField K] (M : ℝ), 2 ≤ M →
      (((NumberField.discr K).natAbs *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ≤ M →
      NumberField.dedekindZeta_residue K / selbergG K (M ^ A₀) ≤ (Real.log M)⁻¹ := by
  set k₀ : ℕ := Nat.ceil (Real.log (81 * C_mel + 1) / Real.log 2) + 8
  set B₁ : ℕ := 2 * k₀
  refine ⟨B₁ + 4, by omega, fun K _ _ M hM hQM ↦ ?_⟩
  set Q₀ : ℕ := (NumberField.discr K).natAbs * (Module.finrank ℚ K) ^ (Module.finrank ℚ K)
  set Y₁ : ℝ := M ^ B₁
  set Y₂ : ℝ := M ^ (B₁ + 4)
  have hMpos : 0 < M := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hY₁_pos : 0 < Y₁ := pow_pos hMpos B₁
  have hY₂_pos : 0 < Y₂ := pow_pos hMpos (B₁ + 4)
  have hY₁_le_Y₂ : Y₁ ≤ Y₂ := pow_le_pow_right₀ (by linarith) (by omega)
  have hY₂_ge1 : 1 ≤ Y₂ := one_le_pow₀ (by linarith)
  have hGpos : 0 < selbergG K Y₂ := lt_of_lt_of_le zero_lt_one (one_le_selbergG hY₂_ge1)
  have hQ_nn : (0 : ℝ) ≤ (Q₀ : ℝ) := Nat.cast_nonneg _
  have hY₁_sqrt : Y₁ ^ (1 / 2 : ℝ) = M ^ k₀ := by
    dsimp only [Y₁, B₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
    push_cast; rw [show (2 : ℝ) * (k₀ : ℝ) * (1 / 2 : ℝ) = (k₀ : ℝ) by ring, Real.rpow_natCast]
  have herr_le_one : 81 * C_mel * (Q₀ : ℝ) ^ 6 * Y₁ ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    have hpow2 : 81 * C_mel + 1 ≤ (2 : ℝ) ^ (k₀ - 6) := by
      have hk6 : Real.log (81 * C_mel + 1) / Real.log 2 ≤ ((k₀ - 6 : ℕ) : ℝ) := by
        have h1 : Real.log (81 * C_mel + 1) / Real.log 2 ≤
            (Nat.ceil (Real.log (81 * C_mel + 1) / Real.log 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.log (81 * C_mel + 1) / Real.log 2) : ℝ) ≤ ((k₀ - 6 : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp only [k₀]; omega : Nat.ceil _ ≤ k₀ - 6)
        linarith
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hexp : Real.log (81 * C_mel + 1) ≤ ((k₀ - 6 : ℕ) : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2).mp hk6
      have h3 := Real.exp_le_exp.mpr hexp
      rw [Real.exp_log (by positivity), Real.exp_natCast_mul, Real.exp_log zero_lt_two] at h3
      exact h3
    have hMpow : 81 * C_mel * M ^ 6 ≤ M ^ k₀ := by
      have hMk : (2 : ℝ) ^ (k₀ - 6) ≤ M ^ (k₀ - 6) := pow_le_pow_left₀ zero_le_two hM _
      have hsplit : M ^ k₀ = M ^ (k₀ - 6) * M ^ 6 := by
        rw [← pow_add, Nat.sub_add_cancel (by dsimp only [k₀]; omega)]
      rw [hsplit]
      have hcoef : 81 * C_mel ≤ M ^ (k₀ - 6) := by linarith
      exact mul_le_mul_of_nonneg_right hcoef (pow_nonneg hMpos.le 6)
    rw [Real.rpow_neg hY₁_pos.le, hY₁_sqrt, ← div_eq_mul_inv, div_le_one (pow_pos hMpos k₀)]
    calc 81 * C_mel * (Q₀ : ℝ) ^ 6 ≤ 81 * C_mel * M ^ 6 := by gcongr
      _ ≤ M ^ k₀ := hMpow
  set F : ℝ → ℝ := fun Y ↦
    ∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
      Real.exp (-(m : ℝ) / Y)
  have hF_cont : ContinuousOn F (uIcc Y₁ Y₂) := by
    rw [uIcc_of_le hY₁_le_Y₂]
    refine continuousOn_tsum (u := fun m ↦
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          Real.exp (-(m : ℝ) / Y₂))
      (fun m ↦ continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun Y hY ↦ (lt_of_lt_of_le hY₁_pos hY.1).ne')))
      (mellin_one_real_bound hMellin K Y₂ hY₂_pos).1 (fun m Y hY ↦ ?_)
    have hYp : 0 < Y := lt_of_lt_of_le hY₁_pos hY.1
    rw [Real.norm_of_nonneg (mul_nonneg (normCoeff_one_nonneg K m) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (normCoeff_one_nonneg K m)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hYp hY.2
  have hI_eq : (∫ Y in Y₁..Y₂, F Y * Y⁻¹ ^ 2) =
      ∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        (if m = 0 then (0 : ℝ) else (Real.exp (-(m : ℝ) / Y₂) - Real.exp (-(m : ℝ) / Y₁)) / m) := by
    let g : ℕ → ℝ → ℝ := fun m Y ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / Y) * Y⁻¹ ^ 2
    have hF_eq : ∀ Y ∈ uIcc Y₁ Y₂, F Y * Y⁻¹ ^ 2 = ∑' m : ℕ, g m Y := fun Y _ ↦ by
      dsimp only [F, g]; rw [← tsum_mul_right]
    rw [intervalIntegral.integral_congr hF_eq, intervalIntegral.integral_of_le hY₁_le_Y₂]
    have hmeas : ∀ m : ℕ, AEStronglyMeasurable (g m) (volume.restrict (Ioc Y₁ Y₂)) := fun m ↦
      ContinuousOn.aestronglyMeasurable
        ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun Y (hY : Y ∈ Ioc Y₁ Y₂) ↦
            (lt_of_lt_of_le hY₁_pos hY.1.le).ne'))).mul
          ((continuousOn_inv₀.mono fun Y (hY : Y ∈ Ioc Y₁ Y₂) ↦
            (lt_of_lt_of_le hY₁_pos hY.1.le).ne').pow 2))
        measurableSet_Ioc
    have hsum_ne_top : (∑' m : ℕ, ∫⁻ Y, ‖g m Y‖ₑ ∂volume.restrict (Ioc Y₁ Y₂)) ≠ ⊤ := by
      have hm2 := (mellin_one_real_bound hMellin K Y₂ hY₂_pos).1
      have hdom_ne : (∑' m : ℕ, ENNReal.ofReal ((Y₂ - Y₁) * Y₁⁻¹ ^ 2 *
          ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            Real.exp (-(m : ℝ) / Y₂)))) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hY₁_le_Y₂) (by positivity))
              (mul_nonneg (normCoeff_one_nonneg K m) (Real.exp_pos _).le)) (hm2.mul_left _)]
        exact ENNReal.ofReal_ne_top
      refine ne_top_of_le_ne_top hdom_ne
        (CompleteLattice.summable.tsum_le_tsum (fun m ↦ ?_) CompleteLattice.summable)
      calc ∫⁻ Y in Ioc Y₁ Y₂, ‖g m Y‖ₑ
          ≤ ∫⁻ _ in Ioc Y₁ Y₂, ENNReal.ofReal (Y₁⁻¹ ^ 2 *
              ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
                Real.exp (-(m : ℝ) / Y₂))) := by
            refine setLIntegral_mono_ae measurable_const.aemeasurable
              (Eventually.of_forall fun Y hY ↦ ?_)
            have hYp : 0 < Y := lt_of_lt_of_le hY₁_pos hY.1.le
            have hnn_g : 0 ≤ g m Y := mul_nonneg (mul_nonneg (normCoeff_one_nonneg K m)
              (Real.exp_pos _).le) (by positivity)
            rw [Real.eNorm_eq_ofReal hnn_g]
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp : Real.exp (-(m : ℝ) / Y) ≤ Real.exp (-(m : ℝ) / Y₂) := by
              refine Real.exp_le_exp.mpr ?_
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hYp hY.2
            have hinv : Y⁻¹ ^ 2 ≤ Y₁⁻¹ ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr hYp.le)
                ((inv_le_inv₀ hYp hY₁_pos).mpr hY.1.le) 2
            have hnnm : 0 ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re :=
              normCoeff_one_nonneg K m
            dsimp only [g]
            calc (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
                    Real.exp (-(m : ℝ) / Y) * Y⁻¹ ^ 2
                ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
                    Real.exp (-(m : ℝ) / Y₂) * Y₁⁻¹ ^ 2 := by gcongr
              _ = Y₁⁻¹ ^ 2 * ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
                    Real.exp (-(m : ℝ) / Y₂)) := by ring
        _ = ENNReal.ofReal ((Y₂ - Y₁) * Y₁⁻¹ ^ 2 *
              ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
                Real.exp (-(m : ℝ) / Y₂))) := by
            rw [setLIntegral_const, Real.volume_Ioc,
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
                (mul_nonneg (normCoeff_one_nonneg K m) (Real.exp_pos _).le))]
            congr 1; ring
    rw [MeasureTheory.integral_tsum hmeas hsum_ne_top]
    refine tsum_congr fun m ↦ ?_
    rw [← intervalIntegral.integral_of_le hY₁_le_Y₂]
    by_cases hm0 : m = 0
    · subst hm0; simp [g]
    · simp only [hm0, ite_false]
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hg_eq : g m = fun Y : ℝ ↦
          (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            (Real.exp (-(m : ℝ) / Y) * Y⁻¹ ^ 2) := funext fun Y ↦ by dsimp only [g]; ring
      rw [hg_eq, intervalIntegral.integral_const_mul,
        intervalIntegral_exp_neg_div_sq hmpos hY₁_pos hY₁_le_Y₂]
  have hI_lower : NumberField.dedekindZeta_residue K * (4 * Real.log M) -
      54 * C_mel * (Q₀ : ℝ) ^ 6 * Y₁ ^ (-(1 / 2 : ℝ)) ≤ ∫ Y in Y₁..Y₂, F Y * Y⁻¹ ^ 2 := by
    let lo : ℝ → ℝ := fun Y ↦
      NumberField.dedekindZeta_residue K * Y⁻¹ -
        27 * C_mel * (Q₀ : ℝ) ^ 6 * Y ^ (-(3 / 2 : ℝ))
    have hlo_le : ∀ Y ∈ Icc Y₁ Y₂, lo Y ≤ F Y * Y⁻¹ ^ 2 := fun Y hY ↦ by
      have hYp : 0 < Y := lt_of_lt_of_le hY₁_pos hY.1
      have hbd := (abs_sub_le_iff.mp (mellin_one_real_bound hMellin K Y hYp).2).2
      have hFY : NumberField.dedekindZeta_residue K * Y -
          27 * C_mel * (Q₀ : ℝ) ^ 6 * Y ^ (1 / 2 : ℝ) ≤ F Y := by linarith
      have hmul := mul_le_mul_of_nonneg_right hFY (by positivity : (0 : ℝ) ≤ Y⁻¹ ^ 2)
      refine le_trans (le_of_eq ?_) hmul
      dsimp only [lo]
      have hpow : Y ^ (1 / 2 : ℝ) * Y⁻¹ ^ 2 = Y ^ (-(3 / 2 : ℝ)) := by
        rw [inv_pow, ← Real.rpow_natCast Y 2, ← Real.rpow_neg hYp.le, ← Real.rpow_add hYp]
        norm_num
      have hYinv : Y * Y⁻¹ ^ 2 = Y⁻¹ := by field_simp [hYp.ne']
      calc NumberField.dedekindZeta_residue K * Y⁻¹ - 27 * C_mel * (Q₀ : ℝ) ^ 6 * Y ^ (-(3 / 2 : ℝ))
          = NumberField.dedekindZeta_residue K * (Y * Y⁻¹ ^ 2) -
              27 * C_mel * (Q₀ : ℝ) ^ 6 * (Y ^ (1 / 2 : ℝ) * Y⁻¹ ^ 2) := by rw [hYinv, hpow]
        _ = (NumberField.dedekindZeta_residue K * Y -
              27 * C_mel * (Q₀ : ℝ) ^ 6 * Y ^ (1 / 2 : ℝ)) * Y⁻¹ ^ 2 := by ring
    have hlo_int : IntervalIntegrable lo volume Y₁ Y₂ := by
      refine ContinuousOn.intervalIntegrable fun Y hY ↦ ?_
      rw [uIcc_of_le hY₁_le_Y₂] at hY
      have hYp : 0 < Y := lt_of_lt_of_le hY₁_pos hY.1
      exact ((continuousAt_const.mul (continuousAt_id.inv₀ hYp.ne')).sub
        (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hYp.ne')))).continuousWithinAt
    have hF_int : IntervalIntegrable (fun Y ↦ F Y * Y⁻¹ ^ 2) volume Y₁ Y₂ :=
      (hF_cont.mul ((continuousOn_inv₀.mono fun Y hY ↦ by
        rw [uIcc_of_le hY₁_le_Y₂] at hY
        exact (lt_of_lt_of_le hY₁_pos hY.1).ne').pow 2)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hY₁_le_Y₂ hlo_int hF_int hlo_le
    have hlog_int : ∫ Y in Y₁..Y₂, Y⁻¹ = 4 * Real.log M := by
      rw [integral_inv_of_pos hY₁_pos hY₂_pos]
      have hdiv : Y₂ / Y₁ = M ^ 4 := by
        dsimp only [Y₁, Y₂]
        rw [pow_add, mul_div_cancel_left₀ _ (pow_pos hMpos B₁).ne']
      rw [hdiv, Real.log_pow]; norm_num
    have hrpow_int : ∫ Y in Y₁..Y₂, Y ^ (-(3 / 2 : ℝ)) ≤ 2 * Y₁ ^ (-(1 / 2 : ℝ)) := by
      rw [integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
        rw [uIcc_of_le hY₁_le_Y₂] at h; linarith [h.1]⟩)]
      have hsub : (-(3 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) := by norm_num
      rw [hsub]
      have hnn : 0 ≤ Y₂ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hY₂_pos.le _
      have heq : (Y₂ ^ (-(1 / 2 : ℝ)) - Y₁ ^ (-(1 / 2 : ℝ))) / -(1 / 2 : ℝ) =
          2 * Y₁ ^ (-(1 / 2 : ℝ)) - 2 * Y₂ ^ (-(1 / 2 : ℝ)) := by ring
      rw [heq]; linarith
    have hlo_eval : NumberField.dedekindZeta_residue K * (4 * Real.log M) -
        54 * C_mel * (Q₀ : ℝ) ^ 6 * Y₁ ^ (-(1 / 2 : ℝ)) ≤ ∫ Y in Y₁..Y₂, lo Y := by
      have hint1 : IntervalIntegrable (fun Y : ℝ ↦ NumberField.dedekindZeta_residue K * Y⁻¹)
          volume Y₁ Y₂ :=
        (continuousOn_const.mul (continuousOn_inv₀.mono fun Y hY ↦ by
          rw [uIcc_of_le hY₁_le_Y₂] at hY
          exact (lt_of_lt_of_le hY₁_pos hY.1).ne')).intervalIntegrable
      have hint2 : IntervalIntegrable
          (fun Y : ℝ ↦ 27 * C_mel * (Q₀ : ℝ) ^ 6 * Y ^ (-(3 / 2 : ℝ))) volume Y₁ Y₂ :=
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun Y hY ↦ Or.inl (by
          rw [uIcc_of_le hY₁_le_Y₂] at hY
          exact (lt_of_lt_of_le hY₁_pos hY.1).ne'))).intervalIntegrable
      dsimp only [lo]
      rw [intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hlog_int]
      have hmul : 27 * C_mel * (Q₀ : ℝ) ^ 6 * (∫ Y in Y₁..Y₂, Y ^ (-(3 / 2 : ℝ))) ≤
          27 * C_mel * (Q₀ : ℝ) ^ 6 * (2 * Y₁ ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hrpow_int (by positivity)
      linarith
    exact hlo_eval.trans hmono
  have hI_upper : (∫ Y in Y₁..Y₂, F Y * Y⁻¹ ^ 2) ≤
      selbergG K Y₂ + NumberField.dedekindZeta_residue K +
        27 * C_mel * (Q₀ : ℝ) ^ 6 * Y₁ ^ (-(1 / 2 : ℝ)) := by
    rw [hI_eq]
    let term : ℕ → ℝ := fun m ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        (if m = 0 then (0 : ℝ) else (Real.exp (-(m : ℝ) / Y₂) - Real.exp (-(m : ℝ) / Y₁)) / m)
    have hterm_nn (m : ℕ) : 0 ≤ term m := by
      dsimp only [term]; by_cases hm0 : m = 0
      · simp [hm0]
      · simp only [hm0, ite_false]
        refine mul_nonneg (normCoeff_one_nonneg K m) (div_nonneg ?_ (Nat.cast_nonneg m))
        have : -(m : ℝ) / Y₁ ≤ -(m : ℝ) / Y₂ := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hY₁_pos hY₁_le_Y₂
        linarith [Real.exp_le_exp.mpr this]
    let tail : ℕ → ℝ := fun m ↦
      if m ∈ Finset.Icc 1 ⌊Y₂⌋₊ then 0
      else (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / Y₂) / Y₂
    have hm2 := (mellin_one_real_bound hMellin K Y₂ hY₂_pos).1
    have htail_sum : Summable tail := by
      refine Summable.of_nonneg_of_le (fun m ↦ by
          dsimp only [tail]; split_ifs
          · exact le_rfl
          · exact div_nonneg (mul_nonneg (normCoeff_one_nonneg K m) (Real.exp_pos _).le)
              hY₂_pos.le)
        (fun m ↦ by
          dsimp only [tail]; split_ifs
          · exact div_nonneg (mul_nonneg (normCoeff_one_nonneg K m) (Real.exp_pos _).le)
              hY₂_pos.le
          · exact le_rfl)
        (hm2.div_const Y₂)
    have hterm_le (m : ℕ) : term m ≤
        (if m ∈ Finset.Icc 1 ⌊Y₂⌋₊ then
          (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * (m : ℝ)⁻¹ else 0) +
        tail m := by
      by_cases hm0 : m = 0
      · subst hm0; simp [term, tail]
      · by_cases hmem : m ∈ Finset.Icc 1 ⌊Y₂⌋₊
        · simp only [hmem, ite_true, tail, add_zero, term, hm0, ite_false]
          refine mul_le_mul_of_nonneg_left ?_ (normCoeff_one_nonneg K m)
          rw [div_eq_mul_inv]
          have he1 : Real.exp (-(m : ℝ) / Y₂) ≤ 1 := Real.exp_le_one_iff.mpr (by
            rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg m) hY₂_pos.le))
          have he2 : 0 < Real.exp (-(m : ℝ) / Y₁) := Real.exp_pos _
          exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg m)) (by linarith)
        · simp only [hmem, ite_false, zero_add, tail, term, hm0]
          have hgt : Y₂ < (m : ℝ) := by
            have h1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
            have hnot : ¬ m ≤ ⌊Y₂⌋₊ := fun hle ↦ hmem (Finset.mem_Icc.mpr ⟨h1, hle⟩)
            exact (Nat.lt_floor_add_one Y₂).trans_le (by exact_mod_cast (by omega : ⌊Y₂⌋₊ + 1 ≤ m))
          have hdiv : (Real.exp (-(m : ℝ) / Y₂) - Real.exp (-(m : ℝ) / Y₁)) / (m : ℝ) ≤
              Real.exp (-(m : ℝ) / Y₂) / Y₂ := by
            calc (Real.exp (-(m : ℝ) / Y₂) - Real.exp (-(m : ℝ) / Y₁)) / (m : ℝ)
                ≤ Real.exp (-(m : ℝ) / Y₂) / (m : ℝ) :=
                  div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(m : ℝ) / Y₁)])
                    (Nat.cast_nonneg m)
              _ ≤ Real.exp (-(m : ℝ) / Y₂) / Y₂ :=
                  div_le_div_of_nonneg_left (Real.exp_pos _).le hY₂_pos hgt.le
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hdiv (normCoeff_one_nonneg K m)
    have hfin_sum : Summable (fun m : ℕ ↦ if m ∈ Finset.Icc 1 ⌊Y₂⌋₊ then
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * (m : ℝ)⁻¹ else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊Y₂⌋₊) fun m hm ↦ by simp [hm]
    have hterm_sum : Summable term :=
      Summable.of_nonneg_of_le hterm_nn hterm_le (hfin_sum.add htail_sum)
    have hhead_le : (∑' m : ℕ, if m ∈ Finset.Icc 1 ⌊Y₂⌋₊ then
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * (m : ℝ)⁻¹ else 0) ≤
        selbergG K Y₂ := by
      rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Y₂⌋₊) (fun m hm ↦ ite_eq_right hm),
        Finset.sum_congr rfl (fun m hm ↦ ite_eq_left hm),
        ← sum_idealNormLeFinset_eq_sum_Icc K Y₂ (fun m ↦ (m : ℝ)⁻¹)]
      exact sum_inv_absNorm_le_selbergG hY₂_ge1
    have htail_le : (∑' m : ℕ, tail m) ≤ NumberField.dedekindZeta_residue K +
        27 * C_mel * (Q₀ : ℝ) ^ 6 * Y₁ ^ (-(1 / 2 : ℝ)) := by
      have h1 : (∑' m : ℕ, tail m) ≤ F Y₂ / Y₂ := by
        rw [← tsum_div_const]
        exact htail_sum.tsum_le_tsum (fun m ↦ by
          dsimp only [tail]; split_ifs
          · exact div_nonneg (mul_nonneg (normCoeff_one_nonneg K m) (Real.exp_pos _).le) hY₂_pos.le
          · exact le_rfl) (hm2.div_const Y₂)
      have h2 := (abs_sub_le_iff.mp (mellin_one_real_bound hMellin K Y₂ hY₂_pos).2).1
      have h3 : F Y₂ / Y₂ ≤ NumberField.dedekindZeta_residue K +
          27 * C_mel * (Q₀ : ℝ) ^ 6 * Y₂ ^ (-(1 / 2 : ℝ)) := by
        rw [div_le_iff₀ hY₂_pos]
        have hpow : Y₂ ^ (-(1 / 2 : ℝ)) * Y₂ = Y₂ ^ (1 / 2 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one Y₂]
          rw [← Real.rpow_add hY₂_pos]; norm_num
        rw [add_mul, mul_assoc (27 * C_mel * (Q₀ : ℝ) ^ 6), hpow]; linarith
      have hY_dec : Y₂ ^ (-(1 / 2 : ℝ)) ≤ Y₁ ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hY₁_pos hY₁_le_Y₂ (by norm_num)
      calc (∑' m : ℕ, tail m)
          ≤ NumberField.dedekindZeta_residue K +
              27 * C_mel * (Q₀ : ℝ) ^ 6 * Y₂ ^ (-(1 / 2 : ℝ)) := h1.trans h3
        _ ≤ NumberField.dedekindZeta_residue K +
              27 * C_mel * (Q₀ : ℝ) ^ 6 * Y₁ ^ (-(1 / 2 : ℝ)) := by gcongr
    calc (∑' m : ℕ, term m)
        ≤ ∑' m : ℕ, ((if m ∈ Finset.Icc 1 ⌊Y₂⌋₊ then
            (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * (m : ℝ)⁻¹ else 0) +
            tail m) := hterm_sum.tsum_le_tsum hterm_le (hfin_sum.add htail_sum)
      _ = (∑' m : ℕ, if m ∈ Finset.Icc 1 ⌊Y₂⌋₊ then
            (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * (m : ℝ)⁻¹ else 0) +
            (∑' m : ℕ, tail m) := hfin_sum.tsum_add htail_sum
      _ ≤ selbergG K Y₂ + (NumberField.dedekindZeta_residue K +
            27 * C_mel * (Q₀ : ℝ) ^ 6 * Y₁ ^ (-(1 / 2 : ℝ))) := add_le_add hhead_le htail_le
      _ = selbergG K Y₂ + NumberField.dedekindZeta_residue K +
            27 * C_mel * (Q₀ : ℝ) ^ 6 * Y₁ ^ (-(1 / 2 : ℝ)) := by ring
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log M := by
    have h1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log M := Real.log_le_log zero_lt_two hM
    linarith
  have hcomb : NumberField.dedekindZeta_residue K * (4 * Real.log M - 1) ≤
      selbergG K Y₂ + 81 * C_mel * (Q₀ : ℝ) ^ 6 * Y₁ ^ (-(1 / 2 : ℝ)) := by linarith
  have hcomb2 : NumberField.dedekindZeta_residue K * (2 * Real.log M) ≤ 2 * selbergG K Y₂ := by
    have h1 : 2 * Real.log M ≤ 4 * Real.log M - 1 := by linarith
    have h2 : NumberField.dedekindZeta_residue K * (2 * Real.log M) ≤
        NumberField.dedekindZeta_residue K * (4 * Real.log M - 1) :=
      mul_le_mul_of_nonneg_left h1 (NumberField.dedekindZeta_residue_pos K).le
    have hG1 : 1 ≤ selbergG K Y₂ := one_le_selbergG hY₂_ge1
    linarith
  rw [div_le_iff₀ hGpos, inv_mul_eq_div, le_div_iff₀ hlogM_pos]
  linarith

end TauCeti.LFunctions
