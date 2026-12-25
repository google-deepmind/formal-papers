/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.BorelLandau
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.HeckeStripBound

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.GammaStripBounds
import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P1.SummatoryAsymptotic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.PrimeSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Moebius
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Positivity and Landau Sum-Over-Zeros Bounds for Unitary Hecke L-Functions

This module supplies the analytic inputs for the classical de la Vallée Poussin–Landau zero-free
region of `unitaryHeckeLFunctionC χ hχ` for any unitary Hecke character `χ : HeckeCharacter K`
(`χ.shift = 0`) over a number field `K : Type*`:

1. **Positivity inequalities on `Re s > 1`** for arbitrary unitary Hecke characters:
   - `positivity_trivial_unitary`: `0 ≤ Re (-ζ_K'/ζ_K)(σ)`;
   - `positivity_three_four_one_unitary`: the `3-4-1` inequality for `ζ_K`, `L_f(s, χ)`, and
     `L_f(s, χ ^ 2)` (including primes ramified for `χ` that become unramified for `χ ^ 2`);
   - `positivity_one_add_unitary`: `0 ≤ Re (-ζ_K'/ζ_K)(σ) + Re (-L_f'/L_f)(σ, χ)`.
2. **Nonvanishing on `Re s ≥ 1`** and removable-singularity completion `subOneMulDedekindZeta`:
   - `unitaryHeckeLFunctionC_ne_zero_of_one_le_re`,
     `unitaryHeckeLFunctionC_one_ne_zero_of_one_le_re`;
   - `subOneMulDedekindZeta`, `differentiable_subOneMulDedekindZeta`, and order-of-vanishing
     lemmas.
3. **Landau sum-over-zeros upper bounds**:
   - `landau_sum_zeros_bound_entire` (entire unitary Hecke L-functions);
   - `landau_sum_zeros_bound_one` (Dedekind zeta function `χ = 1`).
4. **Pure algebraic de la Vallée Poussin inequalities**:
   - `zfr_complex_algebra`, `zfr_real_nonzero_im_algebra`, `zfr_no_two_real_algebra`.

## Main declarations

* `HeckeAnalytic.positivity_trivial_unitary`
* `HeckeAnalytic.positivity_three_four_one_unitary`
* `HeckeAnalytic.positivity_one_add_unitary`
* `HeckeAnalytic.unitaryHeckeLFunctionC_ne_zero_of_one_lt_re`
* `HeckeAnalytic.unitaryHeckeLFunctionC_ne_zero_of_one_le_re`
* `HeckeAnalytic.unitaryHeckeLFunctionC_one_ne_zero_of_one_le_re`
* `HeckeAnalytic.subOneMulDedekindZeta`
* `HeckeAnalytic.differentiable_subOneMulDedekindZeta`
* `HeckeAnalytic.landau_sum_zeros_bound_entire`
* `HeckeAnalytic.landau_sum_zeros_bound_one`
* `HeckeAnalytic.zfr_complex_algebra`
* `HeckeAnalytic.zfr_real_nonzero_im_algebra`
* `HeckeAnalytic.zfr_no_two_real_algebra`
-/

public noncomputable section

open Complex ComplexConjugate Filter IsDedekindDomain Metric NumberField Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions Topology
open scoped BigOperators NumberField Real nonZeroDivisors

namespace HeckeAnalytic

attribute [local instance] Classical.propDecidable

section LandauPositivity

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Positivity inequalities on `Re s > 1` for arbitrary unitary Hecke characters -/

private lemma normPow_I_mul_eq_one_imp_zero {t : ℝ}
    (ht : (1 : HeckeCharacter K) = normPow K (I * (t : ℂ))) : t = 0 :=
  normPow_I_mul_injective (show normPow K (I * (t : ℂ)) = normPow K (I * ((0 : ℝ) : ℂ)) by
    rw [ofReal_zero, mul_zero, normPow_zero]; exact ht.symm)

private lemma idealAbscissaOfAbsConv_unitary_lt_re (w : UnitaryIdealWeight K)
    {s : ℂ} (hs : 1 < s.re) :
    TauCeti.idealAbscissaOfAbsConv K w.val.toIdealArithmeticFunction < (s.re : EReal) :=
  TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded
    (f := w.val.toIdealArithmeticFunction) (C := 1)
    (fun I ↦ by
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]; exact w.norm_le_one _)
    hs

private lemma summable_prime_pow_logDeriv_unitary (w : UnitaryIdealWeight K)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ‖w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s‖ ^ (pe.2 + 1) := by
  obtain ⟨σ₀, h1σ, hσs⟩ := exists_between hs
  have hsum0 : Summable (TauCeti.idealTerm K w.val.toIdealArithmeticFunction (σ₀ : ℂ)) := by
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact summable_idealTerm_of_unitary_of_one_lt_re w (by simpa)
  exact w.val.summable_log_absNorm_mul_norm_prime_pow (s := (σ₀ : ℂ)) (s' := s)
    (by simpa using hσs) hsum0

private lemma re_neg_logDeriv_unitary_eq_tsum (w : UnitaryIdealWeight K)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re) ∧
    (-logDeriv (LSeries (normCoeff K w.toIdealArithmeticFunction)) s).re =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re := by
  have hlog := w.val.logDeriv_LSeries_eq_tsum_prime_pow (idealAbscissaOfAbsConv_unitary_lt_re w hs)
  have hneg : -logDeriv (LSeries (normCoeff K w.toIdealArithmeticFunction)) s =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
          (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) := by
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, hlog, ← tsum_neg]
    exact tsum_congr fun _ ↦ by ring
  have hcsum : Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) :=
    Summable.of_norm ((summable_prime_pow_logDeriv_unitary w hs).congr fun pe ↦ by
      have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
        TauCeti.two_le_absNorm_asIdeal_real pe.1
      rw [norm_mul, norm_pow, ← ofReal_natCast, ← ofReal_log (by linarith),
        Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))])
  have hterm (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      (Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re =
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re := by
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm pe.1.asIdeal : ℝ) :=
      TauCeti.two_le_absNorm_asIdeal_real pe.1
    rw [← ofReal_natCast, ← ofReal_log (by linarith), re_ofReal_mul]
  have hre_sum : Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re :=
    (Complex.reCLM.hasSum hcsum.hasSum).summable.congr hterm
  refine ⟨hre_sum, ?_⟩
  rw [hneg]
  have hts : (∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
      Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
        (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        (Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) *
          (w.val pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1)).re :=
    (Complex.reCLM.hasSum hcsum.hasSum).tsum_eq.symm
  rw [hts]
  exact tsum_congr hterm

private lemma unitary_prime_re_eq (w : UnitaryIdealWeight K)
    (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) (σ t : ℝ) :
    ((w.val P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) ^ (e + 1)).re =
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * σ) *
        ((w.val P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * I))) ^ (e + 1)).re := by
  have hNpos : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) :=
    lt_of_lt_of_le zero_lt_two (TauCeti.two_le_absNorm_asIdeal_real P)
  have hN0 : (Ideal.absNorm P.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by exact_mod_cast hNpos.ne')
  have hdiv : (Ideal.absNorm P.asIdeal : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      (((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * I)) := by
    rw [neg_add, cpow_add _ _ hN0, ← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow hNpos.le]
  have hpow_real : (((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) ^ (e + 1) =
      (((Ideal.absNorm P.asIdeal : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) := by
    rw [← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 2; ring
  rw [show (w.val P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) ^ (e + 1) =
        (((Ideal.absNorm P.asIdeal : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) *
          (w.val P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * I))) ^ (e + 1) by
      rw [div_eq_mul_inv, ← cpow_neg, hdiv,
        show w.val P.asIdeal * ((((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * I))) =
          (((Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) *
            (w.val P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-((t : ℂ) * I))) by ring,
        mul_pow, hpow_real], re_ofReal_mul]

private lemma unitaryHeckeWeight_prime_one (P : HeightOneSpectrum (𝓞 K)) :
    (unitaryHeckeWeight (1 : HeckeCharacter K) shift_one).val P.asIdeal = 1 := by
  rw [unitaryHeckeWeight_one, UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply,
    ite_eq_right P.ne_bot]

private lemma unitaryHeckeWeight_prime_norm_or_zero (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (P : HeightOneSpectrum (𝓞 K)) :
    (P ∈ (finiteConductorModulus χ).support → (unitaryHeckeWeight χ hχ).val P.asIdeal = 0) ∧
    (P ∉ (finiteConductorModulus χ).support → ‖(unitaryHeckeWeight χ hχ).val P.asIdeal‖ = 1) := by
  have hbad := badPrimes_unitaryHeckeWeight χ hχ
  constructor
  · intro hP
    exact MultiplicativeIdealWeight.mem_badPrimes.mp (hbad ▸ Finset.mem_coe.mpr hP)
  · intro hP
    exact (unitaryHeckeWeight χ hχ).property P (by rwa [hbad, Finset.mem_coe])

private lemma unitaryHeckeWeight_sq_prime_apply (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {P : HeightOneSpectrum (𝓞 K)} (hP : P ∉ (finiteConductorModulus χ).support) :
    (unitaryHeckeWeight (χ ^ 2) (by rw [sq, shift_mul, hχ, add_zero])).val P.asIdeal =
      ((unitaryHeckeWeight χ hχ).val P.asIdeal) ^ 2 := by
  have hsq := congrArg (fun w : UnitaryIdealWeight K ↦ w.val P.asIdeal)
    (unitaryHeckeWeight_sq_eq_restrictAway χ hχ)
  have hprimeTo : P.asIdeal.IsPrimeTo
      ((finiteConductorModulus χ).support : Set (HeightOneSpectrum (𝓞 K))) :=
    Ideal.isPrimeTo_asIdeal_iff.mpr (by simpa [Finset.mem_coe] using hP)
  rw [UnitaryIdealWeight.val_pow, MultiplicativeIdealWeight.pow_apply _ two_ne_zero,
    UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
    ite_eq_left hprimeTo] at hsq
  exact hsq.symm

/-- Nonnegativity of `Re (-ζ_K'/ζ_K)(σ)` for real `σ > 1`. -/
theorem positivity_trivial_unitary {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) (σ : ℂ)).re := by
  have hlog : logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) (σ : ℂ) =
      logDeriv (LSeries (normCoeff K
        (unitaryHeckeWeight (1 : HeckeCharacter K) shift_one).toIdealArithmeticFunction))
        (σ : ℂ) :=
    (logDeriv_congr_nhds (Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hσ))
      fun z hz ↦ unitaryHeckeLFunctionC_eq_LSeries 1 shift_one hz)).eq_of_nhds
  rw [hlog]
  obtain ⟨_, hE⟩ := re_neg_logDeriv_unitary_eq_tsum
    (unitaryHeckeWeight (1 : HeckeCharacter K) shift_one) (s := (σ : ℂ)) (by simpa)
  rw [hE]
  refine tsum_nonneg fun pe ↦ ?_
  have hre := unitary_prime_re_eq (unitaryHeckeWeight (1 : HeckeCharacter K) shift_one)
    pe.1 pe.2 σ 0
  simp only [ofReal_zero, zero_mul, add_zero, neg_zero, cpow_zero, mul_one,
    unitaryHeckeWeight_prime_one, one_pow, one_re] at hre
  rw [unitaryHeckeWeight_prime_one, hre]
  exact mul_nonneg (Real.log_nonneg (one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real pe.1)))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Classical `3-4-1` positivity inequality on `Re s > 1` for an arbitrary unitary Hecke character
`χ` of `K` (including primes ramified for `χ` that become unramified for `χ ^ 2`). -/
theorem positivity_three_four_one_unitary (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) (σ : ℂ)).re +
        4 * (-logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (t : ℂ) * I)).re +
        (-logDeriv (unitaryHeckeLFunctionC (χ ^ 2) (by rw [sq, shift_mul, hχ, add_zero]))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
  have hχ2 : (χ ^ 2).shift = 0 := by rw [sq, shift_mul, hχ, add_zero]
  have hld (ψ : HeckeCharacter K) (hψ : ψ.shift = 0) (s : ℂ) (hs : 1 < s.re) :
      logDeriv (unitaryHeckeLFunctionC ψ hψ) s =
        logDeriv (LSeries (normCoeff K (unitaryHeckeWeight ψ hψ).toIdealArithmeticFunction)) s :=
    (logDeriv_congr_nhds (Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
      fun z hz ↦ unitaryHeckeLFunctionC_eq_LSeries ψ hψ hz)).eq_of_nhds
  rw [hld 1 shift_one (σ : ℂ) (by simpa),
    hld χ hχ ((σ : ℂ) + (t : ℂ) * I) (by simp [hσ]),
    hld (χ ^ 2) hχ2 ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simp [hσ])]
  obtain ⟨hS1, hE1⟩ := re_neg_logDeriv_unitary_eq_tsum
    (unitaryHeckeWeight (1 : HeckeCharacter K) shift_one) (s := (σ : ℂ)) (by simpa)
  obtain ⟨hS2, hE2⟩ := re_neg_logDeriv_unitary_eq_tsum
    (unitaryHeckeWeight χ hχ) (s := (σ : ℂ) + (t : ℂ) * I) (by simp [hσ])
  obtain ⟨hS3, hE3⟩ := re_neg_logDeriv_unitary_eq_tsum
    (unitaryHeckeWeight (χ ^ 2) hχ2) (s := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simp [hσ])
  rw [hE1, hE2, hE3, ← tsum_mul_left, ← tsum_mul_left,
    ← (hS1.mul_left 3).tsum_add (hS2.mul_left 4),
    ← ((hS1.mul_left 3).add (hS2.mul_left 4)).tsum_add hS3]
  refine tsum_nonneg fun pe ↦ ?_
  have hlog_nn : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) :=
    Real.log_nonneg (one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real pe.1))
  have hre1 := unitary_prime_re_eq (unitaryHeckeWeight (1 : HeckeCharacter K) shift_one)
    pe.1 pe.2 σ 0
  have hre2 := unitary_prime_re_eq (unitaryHeckeWeight χ hχ) pe.1 pe.2 σ t
  have hre3 := unitary_prime_re_eq (unitaryHeckeWeight (χ ^ 2) hχ2) pe.1 pe.2 σ (2 * t)
  simp only [ofReal_zero, zero_mul, add_zero, neg_zero, cpow_zero, mul_one,
    unitaryHeckeWeight_prime_one, one_pow, one_re] at hre1
  rw [unitaryHeckeWeight_prime_one, hre1, hre2, hre3]
  set r : ℝ := Real.log (Ideal.absNorm pe.1.asIdeal) *
    (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ)
  have hr_nn : 0 ≤ r := mul_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hNpos : (0 : ℝ) < (Ideal.absNorm pe.1.asIdeal : ℝ) :=
    lt_of_lt_of_le zero_lt_two (TauCeti.two_le_absNorm_asIdeal_real pe.1)
  have hN0 : (Ideal.absNorm pe.1.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by exact_mod_cast hNpos.ne')
  by_cases hP : pe.1 ∈ (finiteConductorModulus χ).support
  · rw [(unitaryHeckeWeight_prime_norm_or_zero χ hχ pe.1).1 hP, zero_mul,
      zero_pow (Nat.succ_ne_zero _), zero_re, mul_zero, mul_zero, mul_zero, add_zero]
    set z3 : ℂ := ((unitaryHeckeWeight (χ ^ 2) hχ2).val pe.1.asIdeal *
      (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I))) ^ (pe.2 + 1)
    have hz3_norm : ‖z3‖ ≤ 1 := by
      have hcpow : ‖(Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I))‖ = 1 := by
        rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hNpos]; simp
      rw [norm_pow, norm_mul, hcpow, mul_one]
      exact pow_le_one₀ (norm_nonneg _) ((unitaryHeckeWeight (χ ^ 2) hχ2).norm_le_one _)
    have hre3_ge : -1 ≤ z3.re := (abs_le.mp ((abs_re_le_norm z3).trans hz3_norm)).1
    have hcomb : 3 * (Real.log (Ideal.absNorm pe.1.asIdeal) *
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ)) +
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) * z3.re) =
        r * (3 + z3.re) := by dsimp only [r]; ring
    rw [hcomb]; exact mul_nonneg hr_nn (by linarith)
  · set z : ℂ := ((unitaryHeckeWeight χ hχ).val pe.1.asIdeal *
      (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((t : ℂ) * I))) ^ (pe.2 + 1)
    have hz_norm : ‖z‖ = 1 := by
      have hcpow : ‖(Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
        rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hNpos]; simp
      rw [norm_pow, norm_mul, (unitaryHeckeWeight_prime_norm_or_zero χ hχ pe.1).2 hP,
        hcpow, mul_one, one_pow]
    have hsq_eq : ((unitaryHeckeWeight (χ ^ 2) hχ2).val pe.1.asIdeal *
        (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I))) ^ (pe.2 + 1) = z ^ 2 := by
      have hcp : (Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * I)) =
          ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (-((t : ℂ) * I))) ^ 2 := by
        rw [sq, ← cpow_add _ _ hN0]; congr 1; push_cast; ring
      rw [unitaryHeckeWeight_sq_prime_apply χ hχ hP, hcp, ← mul_pow, ← pow_mul,
        mul_comm 2 (pe.2 + 1), pow_mul]
    have hnormsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z; rw [hz_norm, one_pow, normSq_apply] at this; linarith
    have htrig : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by rw [sq, mul_re]; nlinarith
    rw [hsq_eq]
    have hcomb : 3 * (Real.log (Ideal.absNorm pe.1.asIdeal) *
          (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ)) +
        4 * (Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) * z.re)) +
        Real.log (Ideal.absNorm pe.1.asIdeal) *
          ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) * (z ^ 2).re) =
        r * (3 + 4 * z.re + (z ^ 2).re) := by dsimp only [r]; ring
    rw [hcomb]; exact mul_nonneg hr_nn htrig

/-- Positivity inequality `0 ≤ Re (-ζ_K'/ζ_K)(σ) + Re (-L_f'/L_f)(σ, χ)` for real `σ > 1`. -/
theorem positivity_one_add_unitary (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) (σ : ℂ)).re +
        (-logDeriv (unitaryHeckeLFunctionC χ hχ) (σ : ℂ)).re := by
  have hld (ψ : HeckeCharacter K) (hψ : ψ.shift = 0) :
      logDeriv (unitaryHeckeLFunctionC ψ hψ) (σ : ℂ) =
        logDeriv (LSeries (normCoeff K (unitaryHeckeWeight ψ hψ).toIdealArithmeticFunction))
          (σ : ℂ) :=
    (logDeriv_congr_nhds (Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hσ))
      fun z hz ↦ unitaryHeckeLFunctionC_eq_LSeries ψ hψ hz)).eq_of_nhds
  rw [hld 1 shift_one, hld χ hχ]
  obtain ⟨hS1, hE1⟩ := re_neg_logDeriv_unitary_eq_tsum
    (unitaryHeckeWeight (1 : HeckeCharacter K) shift_one) (s := (σ : ℂ)) (by simpa)
  obtain ⟨hS2, hE2⟩ := re_neg_logDeriv_unitary_eq_tsum
    (unitaryHeckeWeight χ hχ) (s := (σ : ℂ)) (by simpa)
  rw [hE1, hE2, ← hS1.tsum_add hS2]
  refine tsum_nonneg fun pe ↦ ?_
  have hlog_nn : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal) :=
    Real.log_nonneg (one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real pe.1))
  have hre1 := unitary_prime_re_eq (unitaryHeckeWeight (1 : HeckeCharacter K) shift_one)
    pe.1 pe.2 σ 0
  have hre2 := unitary_prime_re_eq (unitaryHeckeWeight χ hχ) pe.1 pe.2 σ 0
  simp only [ofReal_zero, zero_mul, add_zero, neg_zero, cpow_zero, mul_one,
    unitaryHeckeWeight_prime_one, one_pow, one_re] at hre1 hre2
  rw [unitaryHeckeWeight_prime_one, hre1, hre2]
  set r : ℝ := Real.log (Ideal.absNorm pe.1.asIdeal) *
    (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ)
  have hr_nn : 0 ≤ r := mul_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hw_le : ‖((unitaryHeckeWeight χ hχ).val pe.1.asIdeal) ^ (pe.2 + 1)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((unitaryHeckeWeight χ hχ).norm_le_one _)
  have hre_ge : -1 ≤ (((unitaryHeckeWeight χ hχ).val pe.1.asIdeal) ^ (pe.2 + 1)).re :=
    (abs_le.mp ((abs_re_le_norm _).trans hw_le)).1
  have hcomb : Real.log (Ideal.absNorm pe.1.asIdeal) *
        (Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) +
      Real.log (Ideal.absNorm pe.1.asIdeal) *
        ((Ideal.absNorm pe.1.asIdeal : ℝ) ^ (-((pe.2 + 1 : ℕ) : ℝ) * σ) *
          (((unitaryHeckeWeight χ hχ).val pe.1.asIdeal) ^ (pe.2 + 1)).re) =
      r * (1 + (((unitaryHeckeWeight χ hχ).val pe.1.asIdeal) ^ (pe.2 + 1)).re) := by
    dsimp only [r]; ring
  rw [hcomb]; exact mul_nonneg hr_nn (by linarith)

/-! ### 2. Nonvanishing on `Re s ≥ 1` and Landau sum-over-zeros upper bounds -/

private lemma norm_unitaryHeckeLFunctionC_at_two_add_im_ge
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ∃ c > (0 : ℝ), ∀ t : ℝ, c ≤ ‖unitaryHeckeLFunctionC χ hχ ((2 : ℂ) + (t : ℂ) * I)‖ := by
  have hsum : Summable fun I : (Ideal (𝓞 K))⁰ ↦
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(2 : ℝ)) :=
    (TauCeti.summable_absNorm_rpow_ideal_iff (K := K)).mpr one_lt_two
  set Z2 : ℝ := ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(2 : ℝ))
  have hZ2_ge1 : 1 ≤ Z2 := by
    have h1 : (Ideal.absNorm ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ^ (-(2 : ℝ)) = 1 := by
      simp [Ideal.one_eq_top]
    rw [← h1]
    exact hsum.le_tsum (1 : (Ideal (𝓞 K))⁰) fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨Z2⁻¹, inv_pos.mpr (by linarith), fun t ↦ ?_⟩
  have hs : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
  rw [unitaryHeckeLFunctionC_eq_LSeries χ hχ hs]
  let w := unitaryHeckeWeight χ hχ
  let g : IdealArithmeticFunction K := fun J ↦
    (IdealArithmeticFunction.moebius : IdealArithmeticFunction K) J * w.toIdealArithmeticFunction J
  have hmoeb_norm (J : (Ideal (𝓞 K))⁰) :
      ‖(IdealArithmeticFunction.moebius : IdealArithmeticFunction K) J‖ ≤ 1 := by
    by_cases hsq : Squarefree (J : Ideal (𝓞 K))
    · rw [IdealArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
    · rw [IdealArithmeticFunction.moebius_of_not_squarefree hsq, norm_zero]; exact zero_le_one
  have hg_norm (J : (Ideal (𝓞 K))⁰) : ‖g J‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, UnitaryIdealWeight.toIdealArithmeticFunction_apply]
    calc ‖(IdealArithmeticFunction.moebius : IdealArithmeticFunction K) J‖ *
          ‖(unitaryHeckeWeight χ hχ).val (J : Ideal (𝓞 K))‖
        ≤ 1 * 1 := mul_le_mul (hmoeb_norm J) (w.norm_le_one _) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hg_sum : Summable (idealTerm K g ((2 : ℂ) + (t : ℂ) * I)) :=
    summable_idealTerm_of_bounded_of_one_lt_re hg_norm hs
  have hw_sum : Summable (idealTerm K w.toIdealArithmeticFunction ((2 : ℂ) + (t : ℂ) * I)) :=
    summable_idealTerm_of_unitary_of_one_lt_re w hs
  have hconv_eq :
      g.convolution w.toIdealArithmeticFunction = IdealArithmeticFunction.delta := by
    ext A
    rw [IdealArithmeticFunction.convolution_apply]
    have hterm : ∑ p ∈ TauCeti.Ideal.divisorsAntidiagonal A,
        g p.1 * w.toIdealArithmeticFunction p.2 =
        w.toIdealArithmeticFunction A *
          ∑ p ∈ TauCeti.Ideal.divisorsAntidiagonal A,
            (IdealArithmeticFunction.moebius : IdealArithmeticFunction K) p.1 *
              (1 : IdealArithmeticFunction K) p.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_eq : (p.1 : Ideal (𝓞 K)) * p.2 = A :=
        congrArg Subtype.val (TauCeti.Ideal.mem_divisorsAntidiagonal.mp hp)
      dsimp only [g]
      simp only [Pi.one_apply, mul_one, UnitaryIdealWeight.toIdealArithmeticFunction_apply]
      have hw_mul : w.val (A : Ideal (𝓞 K)) =
          w.val (p.1 : Ideal (𝓞 K)) * w.val (p.2 : Ideal (𝓞 K)) := by
        rw [← hp_eq, map_mul]
      rw [hw_mul]; ring
    have hmoeb_sum :
        (∑ p ∈ TauCeti.Ideal.divisorsAntidiagonal A,
          (IdealArithmeticFunction.moebius : IdealArithmeticFunction K) p.1 *
            (1 : IdealArithmeticFunction K) p.2) = IdealArithmeticFunction.delta A := by
      rw [← IdealArithmeticFunction.convolution_apply,
        IdealArithmeticFunction.convolution_moebius_one]
    rw [hterm, hmoeb_sum]
    by_cases hA : A = 1
    · subst hA
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply, Submonoid.coe_one, map_one,
        IdealArithmeticFunction.delta_one, mul_one]
    · rw [IdealArithmeticFunction.delta_of_ne_one hA, mul_zero]
  have hprod := TauCeti.hasSum_idealTerm_convolution hg_sum.hasSum hw_sum.hasSum
  rw [hconv_eq] at hprod
  have hdelta_tsum :
      (∑' J : (Ideal (𝓞 K))⁰,
        idealTerm K IdealArithmeticFunction.delta ((2 : ℂ) + (t : ℂ) * I) J) = 1 := by
    rw [tsum_eq_single (1 : (Ideal (𝓞 K))⁰)]
    · simp [idealTerm_def, Ideal.one_eq_top]
    · intro J hJ
      simp [idealTerm_def, IdealArithmeticFunction.delta_of_ne_one hJ]
  have hmul_one :
      (∑' J : (Ideal (𝓞 K))⁰, idealTerm K g ((2 : ℂ) + (t : ℂ) * I) J) *
        LSeries (normCoeff K w.toIdealArithmeticFunction) ((2 : ℂ) + (t : ℂ) * I) = 1 := by
    rw [TauCeti.LSeries_normCoeff K hw_sum, ← hprod.tsum_eq, hdelta_tsum]
  have hg_bound :
      ‖∑' J : (Ideal (𝓞 K))⁰, idealTerm K g ((2 : ℂ) + (t : ℂ) * I) J‖ ≤ Z2 := by
    refine (norm_tsum_le_tsum_norm hg_sum.norm).trans (hg_sum.norm.tsum_le_tsum (fun J ↦ ?_) hsum)
    rw [norm_idealTerm, show ((2 : ℂ) + (t : ℂ) * I).re = 2 by simp,
      Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (hg_norm J)
  have hnorm_prod : (1 : ℝ) =
      ‖∑' J : (Ideal (𝓞 K))⁰, idealTerm K g ((2 : ℂ) + (t : ℂ) * I) J‖ *
        ‖LSeries (normCoeff K w.toIdealArithmeticFunction) ((2 : ℂ) + (t : ℂ) * I)‖ := by
    rw [← norm_mul, hmul_one, norm_one]
  have h1_le : (1 : ℝ) ≤
      Z2 * ‖LSeries (normCoeff K w.toIdealArithmeticFunction) ((2 : ℂ) + (t : ℂ) * I)‖ := by
    rw [hnorm_prod]
    exact mul_le_mul_of_nonneg_right hg_bound (norm_nonneg _)
  exact (inv_le_iff_one_le_mul₀' (by linarith)).mpr h1_le

/-- Nonvanishing of `unitaryHeckeLFunctionC χ hχ` on the open half-plane `Re s > 1`. -/
theorem unitaryHeckeLFunctionC_ne_zero_of_one_lt_re
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    unitaryHeckeLFunctionC χ hχ s ≠ 0 := by
  rw [unitaryHeckeLFunctionC_eq_LSeries χ hχ hs,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  have hsum := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum
  exact (unitaryHeckeWeight χ hχ).val.LSeries_ne_zero_of_summable_idealTerm hsum

/-- Nonvanishing on `Re s ≥ 1` for every non-norm-power unitary Hecke character. -/
theorem unitaryHeckeLFunctionC_ne_zero_of_one_le_re
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))) {s : ℂ} (hs : 1 ≤ s.re) :
    unitaryHeckeLFunctionC χ hχ s ≠ 0 :=
  unitaryHeckeLFunction_ne_zero_of_one_le_re hχ hnt
    (fun z _ ↦ (differentiable_unitaryHeckeLFunctionC_of_forall_ne_normPow hχ hnt).analyticAt z)
    (fun _ hz ↦ unitaryHeckeLFunctionC_eq_LSeries χ hχ hz) hs

/-- Nonvanishing of `unitaryHeckeLFunctionC 1` on `Re s ≥ 1` away from the pole `s = 1`. -/
theorem unitaryHeckeLFunctionC_one_ne_zero_of_one_le_re {s : ℂ}
    (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one s ≠ 0 := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · exact unitaryHeckeLFunctionC_ne_zero_of_one_lt_re 1 shift_one hlt
  · have han : AnalyticAt ℂ (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) s :=
      analyticAt_unitaryHeckeLFunctionC_of_ne_pole shift_one fun t ht ↦ by
        have ht0 := normPow_I_mul_eq_one_imp_zero ht
        subst ht0; simpa using hs1
    refine TauCeti.ne_zero_of_eqOn_dedekindZeta (K := K) heq.symm hs1 han.differentiableAt
      fun z hz ↦ ?_
    rw [unitaryHeckeLFunctionC_eq_LSeries 1 shift_one hz, unitaryHeckeWeight_one,
      UnitaryIdealWeight.toIdealArithmeticFunction_one, dedekindZeta_eq_LSeries_normCoeff_one]

end LandauPositivity

/-- Entire function `z ↦ (z - 1) * ζ_K(z)` with its removable singularity at `z = 1` filled by
`dedekindZeta_residue K`. -/
def subOneMulDedekindZeta (K : Type*) [Field K] [NumberField K] : ℂ → ℂ :=
  Function.update
    (fun z : ℂ ↦ (z - 1) * unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one z)
    1 (NumberField.dedekindZeta_residue K : ℂ)

/-- Definitional expansion of `subOneMulDedekindZeta`. -/
theorem subOneMulDedekindZeta_def (K : Type*) [Field K] [NumberField K] :
    subOneMulDedekindZeta K =
      Function.update
        (fun z : ℂ ↦ (z - 1) * unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one z)
        1 (NumberField.dedekindZeta_residue K : ℂ) := by
  rw [subOneMulDedekindZeta]

section LandauPositivity

variable {K : Type*} [Field K] [NumberField K]

/-- Value of `subOneMulDedekindZeta K` away from `z = 1`. -/
theorem subOneMulDedekindZeta_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    subOneMulDedekindZeta K z =
      (z - 1) * unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one z :=
  Function.update_of_ne hz _ _

/-- Value of `subOneMulDedekindZeta K` at `z = 1` equals `dedekindZeta_residue K`. -/
@[simp]
theorem subOneMulDedekindZeta_one :
    subOneMulDedekindZeta K 1 = (NumberField.dedekindZeta_residue K : ℂ) :=
  Function.update_self 1 _ _

/-- `subOneMulDedekindZeta K` is entire on `ℂ`. -/
theorem differentiable_subOneMulDedekindZeta :
    Differentiable ℂ (subOneMulDedekindZeta K) := by
  obtain ⟨G, hG_diff, hG_eq⟩ := TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K
  set a : ℝ := 1 - 1 / (Module.finrank ℚ K : ℝ)
  have ha_lt1 : a < 1 := by
    dsimp only [a]
    have hpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) :=
      Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
    have hinv : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) := div_pos one_pos hpos
    linarith
  set U : Set ℂ := {z : ℂ | a < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h1_mem : (1 : ℂ) ∈ U := by change a < (1 : ℂ).re; simpa using ha_lt1
  let H : ℂ → ℂ := fun z ↦ (z - 1) * G z + (NumberField.dedekindZeta_residue K : ℂ)
  have hH_diff : DifferentiableOn ℂ H U :=
    (((differentiable_id.sub (differentiable_const 1)).differentiableOn).mul hG_diff).add_const _
  have hH_eq_on_gt1 : ∀ z : ℂ, 1 < z.re → H z = subOneMulDedekindZeta K z := by
    intro z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    rw [subOneMulDedekindZeta_of_ne_one hz1, unitaryHeckeLFunctionC_eq_LSeries 1 shift_one hz,
      unitaryHeckeWeight_one, UnitaryIdealWeight.toIdealArithmeticFunction_one,
      ← dedekindZeta_eq_LSeries_normCoeff_one]
    dsimp only [H]
    rw [hG_eq z hz, mul_sub, mul_div_cancel₀ _ (sub_ne_zero.mpr hz1), sub_add_cancel]
  -- Cover `U \ {1}` by three convex open half-planes/quadrants intersecting on `{Re > 1}`.
  have hU_sub_conn : IsPreconnected (U \ {1}) := by
    set S₁ : Set ℂ := {z : ℂ | 1 < z.re}
    set S₂ : Set ℂ := {z : ℂ | a < z.re ∧ 0 < z.im}
    set S₃ : Set ℂ := {z : ℂ | a < z.re ∧ z.im < 0}
    set S₄ : Set ℂ := {z : ℂ | a < z.re ∧ z.re < 1}
    have hS₁_pc : IsPreconnected S₁ := (convex_halfSpace_re_gt 1).isPreconnected
    have hS₂_pc : IsPreconnected S₂ :=
      ((convex_halfSpace_re_gt a).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hS₃_pc : IsPreconnected S₃ :=
      ((convex_halfSpace_re_gt a).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have hS₄_pc : IsPreconnected S₄ :=
      ((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt 1)).isPreconnected
    have h12 : IsPreconnected (S₁ ∪ S₂) :=
      hS₁_pc.union' ⟨(2 : ℂ) + I, by simp [S₁], by simp [S₂]; linarith⟩ hS₂_pc
    have h123 : IsPreconnected ((S₁ ∪ S₂) ∪ S₃) :=
      h12.union' ⟨(2 : ℂ) - I, Or.inl (by simp [S₁]), by simp [S₃]; linarith⟩ hS₃_pc
    have h1234 : IsPreconnected (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) :=
      h123.union' ⟨(((a + 1) / 2 : ℝ) : ℂ) + I,
        Or.inl (Or.inr ⟨by simp; linarith, by simp⟩),
        ⟨by simp; linarith, by simp; linarith⟩⟩ hS₄_pc
    have hEq : U \ {1} = ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ := by
      ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, U, S₁, S₂, S₃, S₄,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz, hz1⟩
        rcases lt_trichotomy z.re 1 with hlt | heq | hgt
        · exact Or.inr ⟨hz, hlt⟩
        · have him : z.im ≠ 0 := fun h0 ↦ hz1 (Complex.ext heq h0)
          rcases lt_or_gt_of_ne him with hneg | hpos
          · exact Or.inl (Or.inr ⟨hz, hneg⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨hz, hpos⟩))
        · exact Or.inl (Or.inl (Or.inl hgt))
      · rintro (((hgt | ⟨hz, hpos⟩) | ⟨hz, hneg⟩) | ⟨hz, hlt⟩)
        · exact ⟨by linarith, fun h ↦ by simp [h] at hgt⟩
        · exact ⟨hz, fun h ↦ by simp [h] at hpos⟩
        · exact ⟨hz, fun h ↦ by simp [h] at hneg⟩
        · exact ⟨hz, fun h ↦ by simp [h] at hlt⟩
    rwa [hEq]
  have hSub_an : AnalyticOnNhd ℂ (subOneMulDedekindZeta K) (U \ {1}) := fun z hz ↦ by
    have han_zeta : AnalyticAt ℂ (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) z :=
      analyticAt_unitaryHeckeLFunctionC_of_ne_pole shift_one fun t ht ↦ by
        have ht0 := normPow_I_mul_eq_one_imp_zero ht
        subst ht0; simpa using hz.2
    exact ((analyticAt_id.sub analyticAt_const).mul han_zeta).congr <| by
      filter_upwards [isOpen_ne.mem_nhds hz.2] with w hw
      exact (subOneMulDedekindZeta_of_ne_one hw).symm
  have hH_an : AnalyticOnNhd ℂ H (U \ {1}) :=
    (hH_diff.analyticOnNhd hU_open).mono Set.sdiff_subset
  have h2_mem : (2 : ℂ) ∈ U \ {1} :=
    ⟨by change a < (2 : ℂ).re; simp; linarith, by norm_num⟩
  have hev2 : H =ᶠ[𝓝 (2 : ℂ)] subOneMulDedekindZeta K := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hH_eq_on_gt1 z hz
  have hEq_U : EqOn H (subOneMulDedekindZeta K) U := fun z hz ↦ by
    by_cases hz1 : z = 1
    · subst hz1; simp [H, subOneMulDedekindZeta_one]
    · exact hH_an.eqOn_of_preconnected_of_eventuallyEq hSub_an hU_sub_conn h2_mem hev2 ⟨hz, hz1⟩
  intro z
  by_cases hz1 : z = 1
  · subst hz1
    exact (hH_diff.differentiableAt (hU_open.mem_nhds h1_mem)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU_open.mem_nhds h1_mem) fun w hw ↦ (hEq_U hw).symm)
  · have han_zeta : AnalyticAt ℂ (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) z :=
      analyticAt_unitaryHeckeLFunctionC_of_ne_pole shift_one fun t ht ↦ by
        have ht0 := normPow_I_mul_eq_one_imp_zero ht
        subst ht0; simpa using hz1
    exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
      han_zeta.differentiableAt).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz1)
          fun w hw ↦ subOneMulDedekindZeta_of_ne_one hw))

private lemma exists_ball_ratio_bound_entire {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))) :
    ∃ B ≥ (1 : ℝ), ∀ t : ℝ, ∀ z ∈ Metric.ball ((2 : ℂ) + (t : ℂ) * I) 2,
      ‖unitaryHeckeLFunctionC χ hχ z‖ ≤
        (B * (|t| + 3) ^ (Module.finrank ℚ K + 1)) *
          ‖unitaryHeckeLFunctionC χ hχ ((2 : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨C, hC, hpoly⟩ := exists_halfPlane_poly_bound_entire hχ hnt
  obtain ⟨c, hc, hlow⟩ := norm_unitaryHeckeLFunctionC_at_two_add_im_ge χ hχ
  set N : ℕ := Module.finrank ℚ K + 1
  refine ⟨max (C * c⁻¹ * 2 ^ N) 1, le_max_right _ _, fun t z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hz_re : -1 / 2 ≤ z.re := by
    have hre := abs_le.mp ((abs_re_le_norm (z - ((2 : ℂ) + (t : ℂ) * I))).trans hz.le)
    simp at hre; linarith
  have hz_im : |z.im| + 3 ≤ 2 * (|t| + 3) := by
    have him := abs_le.mp ((abs_im_le_norm (z - ((2 : ℂ) + (t : ℂ) * I))).trans hz.le)
    simp at him
    have hzim : |z.im| ≤ |t| + 2 := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le t, le_abs_self t]
    linarith [abs_nonneg t]
  have h1 := hpoly z hz_re
  have h2 : (|z.im| + 3) ^ N ≤ 2 ^ N * (|t| + 3) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hz_im N
  have h3 := hlow t
  calc ‖unitaryHeckeLFunctionC χ hχ z‖
      ≤ C * (|z.im| + 3) ^ N := h1
    _ ≤ C * (2 ^ N * (|t| + 3) ^ N) := mul_le_mul_of_nonneg_left h2 hC.le
    _ = (C * c⁻¹ * 2 ^ N * (|t| + 3) ^ N) * c := by field_simp [hc.ne']
    _ ≤ (max (C * c⁻¹ * 2 ^ N) 1 * (|t| + 3) ^ N) *
          ‖unitaryHeckeLFunctionC χ hχ ((2 : ℂ) + (t : ℂ) * I)‖ := by
        refine mul_le_mul ?_ h3 hc.le (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private lemma exists_ball_ratio_bound_subOneMulDedekindZeta :
    ∃ B ≥ (1 : ℝ), ∀ t : ℝ, ∀ z ∈ Metric.ball ((2 : ℂ) + (t : ℂ) * I) 2,
      ‖subOneMulDedekindZeta K z‖ ≤
        (B * (|t| + 3) ^ (Module.finrank ℚ K + 2)) *
          ‖subOneMulDedekindZeta K ((2 : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨C, hC, hstrip⟩ := exists_strip_poly_bound_normalized (1 : HeckeCharacter K)
    shift_one heckeAvgImShift_one
  obtain ⟨c, hc, hlow⟩ :=
    norm_unitaryHeckeLFunctionC_at_two_add_im_ge (1 : HeckeCharacter K) shift_one
  set Z32 : ℝ := ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(3 / 2 : ℝ))
  have hZ32_nn : 0 ≤ Z32 := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  set N : ℕ := Module.finrank ℚ K + 1
  set C₁ : ℝ := max (max C (5 * Z32 + 1)) (NumberField.dedekindZeta_residue K + 1)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hC ((le_max_left _ _).trans (le_max_left _ _))
  have hhalf (z : ℂ) (hz1 : -1 / 2 ≤ z.re) (hz2 : z.re ≤ 4) :
      ‖subOneMulDedekindZeta K z‖ ≤ C₁ * (|z.im| + 3) ^ (N + 1) := by
    by_cases hz_eq1 : z = 1
    · subst hz_eq1; rw [subOneMulDedekindZeta_one, Complex.norm_real,
        Real.norm_of_nonneg (NumberField.dedekindZeta_residue_pos K).le]
      have hle : NumberField.dedekindZeta_residue K ≤ C₁ :=
        (by linarith : NumberField.dedekindZeta_residue K ≤
          NumberField.dedekindZeta_residue K + 1).trans (le_max_right _ _)
      exact hle.trans (le_mul_of_one_le_right hC₁.le (one_le_pow₀ (by simp)))
    · rw [subOneMulDedekindZeta_of_ne_one hz_eq1]
      by_cases hle : z.re ≤ 3 / 2
      · exact (hstrip z hz1 hle).trans <| (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)).trans <|
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith [abs_nonneg z.im]) (Nat.le_succ N)) hC₁.le
      · push Not at hle
        rw [unitaryHeckeLFunctionC_eq_LSeries 1 shift_one (by linarith), norm_mul]
        have hL := norm_LSeries_unitary_le_of_re_ge (1 : HeckeCharacter K) shift_one
          (by norm_num : (1 : ℝ) < 3 / 2) hle.le
        have hlin : ‖z - 1‖ ≤ 5 * (|z.im| + 3) := by
          have hre : |(z - 1).re| ≤ 3 := by rw [abs_le]; simp; constructor <;> linarith
          have him : |(z - 1).im| = |z.im| := by simp
          linarith [norm_le_abs_re_add_abs_im (z - 1), abs_nonneg z.im]
        have hpow : |z.im| + 3 ≤ (|z.im| + 3) ^ (N + 1) :=
          le_self_pow₀ (by linarith [abs_nonneg z.im]) (Nat.succ_ne_zero _)
        calc ‖z - 1‖ * ‖LSeries _ z‖
            ≤ (5 * (|z.im| + 3)) * Z32 := mul_le_mul hlin hL (norm_nonneg _) (by positivity)
          _ = (5 * Z32) * (|z.im| + 3) := by ring
          _ ≤ C₁ * (|z.im| + 3) ^ (N + 1) :=
              mul_le_mul ((by linarith : 5 * Z32 ≤ 5 * Z32 + 1).trans
                ((le_max_right _ _).trans (le_max_left _ _))) hpow (by positivity) hC₁.le
  refine ⟨max (C₁ * c⁻¹ * 2 ^ (N + 1)) 1, le_max_right _ _, fun t z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hre := abs_le.mp ((abs_re_le_norm (z - ((2 : ℂ) + (t : ℂ) * I))).trans hz.le)
  have him := abs_le.mp ((abs_im_le_norm (z - ((2 : ℂ) + (t : ℂ) * I))).trans hz.le)
  have hz_re_lo : -1 / 2 ≤ z.re := by
    have h1 := hre.1
    simp only [sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero] at h1
    linarith
  have hz_re_hi : z.re ≤ 4 := by
    have h2 := hre.2
    simp only [sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero] at h2
    linarith
  have hz_im : |z.im| + 3 ≤ 2 * (|t| + 3) := by
    have hzim : |z.im| ≤ |t| + 2 := by
      have him1 := him.1
      have him2 := him.2
      simp only [sub_im, add_im, im_ofNat, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero, zero_add] at him1 him2
      rw [abs_le]; constructor <;> linarith [neg_abs_le t, le_abs_self t]
    linarith [abs_nonneg t]
  have h1 := hhalf z hz_re_lo hz_re_hi
  have h2 : (|z.im| + 3) ^ (N + 1) ≤ 2 ^ (N + 1) * (|t| + 3) ^ (N + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hz_im (N + 1)
  have h2t_ne1 : (2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hlin_ge1 : 1 ≤ ‖((2 : ℂ) + (t : ℂ) * I) - 1‖ := by
    have hre1 : (((2 : ℂ) + (t : ℂ) * I) - 1).re = 1 := by simp; norm_num
    rw [← hre1]; exact re_le_norm _
  have hlow_prod : c ≤ ‖subOneMulDedekindZeta K ((2 : ℂ) + (t : ℂ) * I)‖ := by
    rw [subOneMulDedekindZeta_of_ne_one h2t_ne1, norm_mul]
    exact (one_mul c).symm.trans_le (mul_le_mul hlin_ge1 (hlow t) hc.le (by linarith))
  calc ‖subOneMulDedekindZeta K z‖
      ≤ C₁ * (|z.im| + 3) ^ (N + 1) := h1
    _ ≤ C₁ * (2 ^ (N + 1) * (|t| + 3) ^ (N + 1)) := mul_le_mul_of_nonneg_left h2 hC₁.le
    _ = (C₁ * c⁻¹ * 2 ^ (N + 1) * (|t| + 3) ^ (N + 1)) * c := by field_simp [hc.ne']
    _ ≤ (max (C₁ * c⁻¹ * 2 ^ (N + 1)) 1 * (|t| + 3) ^ (N + 1)) *
          ‖subOneMulDedekindZeta K ((2 : ℂ) + (t : ℂ) * I)‖ := by
        refine mul_le_mul ?_ hlow_prod hc.le (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private lemma landau_const_le_250_zfr :
    8 * ((3 : ℝ) / 2) / ((3 : ℝ) / 2 - 1) ^ 2 +
      ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) *
        Real.log (((19 : ℝ) / 10) / ((3 : ℝ) / 2))) ≤ 250 := by
  have hlog : (4 : ℝ) / 19 ≤ Real.log (((19 : ℝ) / 10) / ((3 : ℝ) / 2)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < (19 / 10) / (3 / 2))
    linarith
  have hdiv : ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) *
      Real.log (((19 : ℝ) / 10) / ((3 : ℝ) / 2))) ≤
      ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) * ((4 : ℝ) / 19)) := by gcongr
  linarith [show 8 * ((3 : ℝ) / 2) / ((3 : ℝ) / 2 - 1) ^ 2 +
    ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) * ((4 : ℝ) / 19)) ≤ 250 by
    norm_num]

/-- Landau sum-over-zeros upper bound for an entire unitary Hecke L-function. -/
theorem landau_sum_zeros_bound_entire {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))) :
    ∃ B ≥ (1 : ℝ), ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
          unitaryHeckeLFunctionC χ hχ ρ = 0 → ρ ∈ Z) ∧
        (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
        (-logDeriv (unitaryHeckeLFunctionC χ hχ) ((σ : ℂ) + (t : ℂ) * I)).re +
          (∑ ρ ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
          250 * Real.log (B * (|t| + 3) ^ (Module.finrank ℚ K + 1)) := by
  obtain ⟨B, hB1, hratio⟩ := exists_ball_ratio_bound_entire hχ hnt
  refine ⟨B, hB1, fun t σ hσ1 hσ2 ↦ ?_⟩
  set s₁ : ℂ := (2 : ℂ) + (t : ℂ) * I
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set M : ℝ := B * (|t| + 3) ^ (Module.finrank ℚ K + 1)
  have hM1 : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ (by linarith [abs_nonneg t]))
  have hf_diff : DifferentiableOn ℂ (unitaryHeckeLFunctionC χ hχ) (Metric.ball s₁ 2) :=
    (differentiable_unitaryHeckeLFunctionC_of_forall_ne_normPow hχ hnt).differentiableOn
  have hf2 : unitaryHeckeLFunctionC χ hχ s₁ ≠ 0 :=
    unitaryHeckeLFunctionC_ne_zero_of_one_lt_re χ hχ (by simp [s₁])
  have hfσ : unitaryHeckeLFunctionC χ hχ s ≠ 0 :=
    unitaryHeckeLFunctionC_ne_zero_of_one_lt_re χ hχ (by simp [s, hσ1])
  have hlandau := landau_logDeriv_ball (s₁ := s₁) (r₁ := 1) (r₂ := 3 / 2) (R' := 19 / 10) (R := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM1 hf_diff hf2 (hratio t)
  set Z : Finset ℂ :=
    (finite_zeros_closedBall_of_differentiableOn (r₂ := 3 / 2) (R := 2)
      (by norm_num) hf_diff hf2).toFinset
  have hs_mem : s ∈ Metric.closedBall s₁ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, show s - s₁ = ((σ - 2 : ℝ) : ℂ) by
        dsimp [s, s₁]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  refine ⟨Z, fun ρ hρ h0 ↦ (Set.Finite.mem_toFinset _).mpr ⟨hρ, h0⟩, fun ρ hρ ↦ ?_, ?_⟩
  · have hρ0 : unitaryHeckeLFunctionC χ hχ ρ = 0 := ((Set.Finite.mem_toFinset _).mp hρ).2
    have hρ_le : ρ.re ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact unitaryHeckeLFunctionC_ne_zero_of_one_lt_re χ hχ hgt hρ0
    have hsub_re : 0 < (s - ρ).re := by simp [s]; linarith
    rw [div_eq_mul_inv, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, inv_re]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hsub_re.le (normSq_nonneg _))
  · rw [← add_re, logDeriv_apply, show -(deriv (unitaryHeckeLFunctionC χ hχ) s /
        unitaryHeckeLFunctionC χ hχ s) +
        ∑ ρ ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) / (s - ρ) =
        -(deriv (unitaryHeckeLFunctionC χ hχ) s / unitaryHeckeLFunctionC χ hχ s -
          ∑ ρ ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) / (s - ρ)) by ring]
    have hnorm_neg : ‖-(deriv (unitaryHeckeLFunctionC χ hχ) s / unitaryHeckeLFunctionC χ hχ s -
          ∑ ρ ∈ Z, (analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ : ℂ) / (s - ρ))‖ ≤
        (8 * ((3 : ℝ) / 2) / ((3 : ℝ) / 2 - 1) ^ 2 +
          ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) *
            Real.log (((19 : ℝ) / 10) / ((3 : ℝ) / 2)))) * Real.log M := by
      rw [norm_neg]; exact hlandau.2 s hs_mem hfσ
    exact (re_le_norm _).trans <| hnorm_neg.trans <|
      mul_le_mul_of_nonneg_right landau_const_le_250_zfr (Real.log_nonneg hM1)

/-- Landau sum-over-zeros upper bound for `χ = 1` (Dedekind zeta). -/
theorem landau_sum_zeros_bound_one :
    ∃ B ≥ (1 : ℝ), ∀ (t σ : ℝ), 1 < σ → σ ≤ 2 →
      ∃ Z : Finset ℂ,
        (∀ ρ ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * I) (3 / 2),
          ρ ≠ 1 → unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one ρ = 0 → ρ ∈ Z) ∧
        (∀ ρ ∈ Z, 0 ≤ ((analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re) ∧
        (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one)
            ((σ : ℂ) + (t : ℂ) * I)).re +
          (∑ ρ ∈ Z, (analyticOrderNatAt (subOneMulDedekindZeta K) ρ : ℂ) /
            (((σ : ℂ) + (t : ℂ) * I) - ρ)).re ≤
          (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) +
            250 * Real.log (B * (|t| + 3) ^ (Module.finrank ℚ K + 2)) := by
  obtain ⟨B, hB1, hratio⟩ := exists_ball_ratio_bound_subOneMulDedekindZeta (K := K)
  refine ⟨B, hB1, fun t σ hσ1 hσ2 ↦ ?_⟩
  set f := subOneMulDedekindZeta K
  set s₁ : ℂ := (2 : ℂ) + (t : ℂ) * I
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set M : ℝ := B * (|t| + 3) ^ (Module.finrank ℚ K + 2)
  have hM1 : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ (by linarith [abs_nonneg t]))
  have hs₁_ne1 : s₁ ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp [s₁] at this
  have hs_ne1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
  have hf_diff : DifferentiableOn ℂ f (Metric.ball s₁ 2) :=
    (differentiable_subOneMulDedekindZeta (K := K)).differentiableOn
  have hf2 : f s₁ ≠ 0 := by
    dsimp only [f]
    rw [subOneMulDedekindZeta_of_ne_one hs₁_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hs₁_ne1)
      (unitaryHeckeLFunctionC_ne_zero_of_one_lt_re 1 shift_one (by simp [s₁]))
  have hfσ : f s ≠ 0 := by
    dsimp only [f]
    rw [subOneMulDedekindZeta_of_ne_one hs_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hs_ne1)
      (unitaryHeckeLFunctionC_ne_zero_of_one_lt_re 1 shift_one (by simp [s, hσ1]))
  have hlandau := landau_logDeriv_ball (s₁ := s₁) (r₁ := 1) (r₂ := 3 / 2) (R' := 19 / 10) (R := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM1 hf_diff hf2 (hratio t)
  set Z : Finset ℂ :=
    (finite_zeros_closedBall_of_differentiableOn (r₂ := 3 / 2) (R := 2)
      (by norm_num) hf_diff hf2).toFinset
  have hs_mem : s ∈ Metric.closedBall s₁ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, show s - s₁ = ((σ - 2 : ℝ) : ℂ) by
        dsimp [s, s₁]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hld_rel : deriv f s / f s =
      logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) s + (s - 1)⁻¹ := by
    have hev : f =ᶠ[𝓝 s] fun z ↦ (z - 1) * unitaryHeckeLFunctionC 1 shift_one z :=
      Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hs_ne1) fun z hz ↦
        subOneMulDedekindZeta_of_ne_one hz
    have hζ_diff : DifferentiableAt ℂ (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) s :=
      (analyticAt_unitaryHeckeLFunctionC_of_ne_pole shift_one fun u hu ↦ by
        have hu0 := normPow_I_mul_eq_one_imp_zero hu
        subst hu0; simpa using hs_ne1).differentiableAt
    have hlin_diff : DifferentiableAt ℂ (fun z : ℂ ↦ z - 1) s :=
      differentiableAt_id.sub (differentiableAt_const 1)
    have hζ_ne : unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one s ≠ 0 :=
      unitaryHeckeLFunctionC_ne_zero_of_one_lt_re 1 shift_one (by simp [s, hσ1])
    have hmul_ld : logDeriv ((fun z : ℂ ↦ z - 1) *
        unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) s =
        logDeriv (fun z : ℂ ↦ z - 1) s +
          logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) s :=
      logDeriv_mul s (sub_ne_zero.mpr hs_ne1) hζ_ne hlin_diff hζ_diff
    rw [← logDeriv_apply, (logDeriv_congr_nhds hev).eq_of_nhds,
      show (fun z ↦ (z - 1) * unitaryHeckeLFunctionC 1 shift_one z) =
        (fun z : ℂ ↦ z - 1) * unitaryHeckeLFunctionC 1 shift_one from rfl,
      hmul_ld, logDeriv_apply, show deriv (fun z : ℂ ↦ z - 1) s = 1 from by
        simp, one_div, add_comm]
  have hpole_re : ((s - 1)⁻¹).re = (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) := by
    rw [inv_re, normSq_apply]; simp [s, sq]
  refine ⟨Z, fun ρ hρ hρ1 hρ0 ↦ (Set.Finite.mem_toFinset _).mpr ⟨hρ, by
      dsimp only [f]; rw [subOneMulDedekindZeta_of_ne_one hρ1, hρ0, mul_zero]⟩, fun ρ hρ ↦ ?_, ?_⟩
  · have hρ0 : f ρ = 0 := ((Set.Finite.mem_toFinset _).mp hρ).2
    have hρ_le : ρ.re ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hgt
      dsimp only [f] at hρ0
      rw [subOneMulDedekindZeta_of_ne_one hρ1] at hρ0
      exact mul_ne_zero (sub_ne_zero.mpr hρ1)
        (unitaryHeckeLFunctionC_ne_zero_of_one_lt_re 1 shift_one hgt) hρ0
    have hsub_re : 0 < (s - ρ).re := by simp [s]; linarith
    rw [div_eq_mul_inv, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, inv_re]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hsub_re.le (normSq_nonneg _))
  · have hbd : (-(deriv f s / f s) + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)).re ≤
        250 * Real.log M := by
      rw [show -(deriv f s / f s) + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ) =
          -(deriv f s / f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)) by ring]
      have hnorm_le : ‖-(deriv f s / f s -
          ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ))‖ ≤
          (8 * ((3 : ℝ) / 2) / ((3 : ℝ) / 2 - 1) ^ 2 +
            ((3 : ℝ) / 2) / ((((19 : ℝ) / 10) ^ 2 - ((3 : ℝ) / 2) * 1) *
              Real.log (((19 : ℝ) / 10) / ((3 : ℝ) / 2)))) * Real.log M := by
        rw [norm_neg]; exact hlandau.2 s hs_mem hfσ
      exact (re_le_norm _).trans <| hnorm_le.trans <|
        mul_le_mul_of_nonneg_right landau_const_le_250_zfr (Real.log_nonneg hM1)
    rw [hld_rel, neg_add, add_re, add_re, Complex.neg_re, Complex.neg_re, hpole_re] at hbd
    have hbd' : (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) s).re +
        (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + 250 * Real.log M := by
      have heq_neg : (-logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) s).re =
          -(logDeriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) s).re :=
        Complex.neg_re _
      linarith
    exact hbd'

private lemma analyticOrderAt_ne_top_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {w₀ : ℂ} (hw₀ : f w₀ ≠ 0) (ρ : ℂ) : analyticOrderAt f ρ ≠ ⊤ := by
  have hne : analyticOrderAt f w₀ ≠ ⊤ := by
    rw [(hf.analyticAt w₀).analyticOrderAt_eq_zero.mpr hw₀]; exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (fun z _ ↦ hf.analyticAt z) isPreconnected_univ (mem_univ w₀) (mem_univ ρ) hne

/-- Any zero of an entire unitary Hecke L-function has analytic order at least `1`. -/
theorem analyticOrderNatAt_ge_one_of_zero_entire {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))) {ρ : ℂ}
    (hρ0 : unitaryHeckeLFunctionC χ hχ ρ = 0) :
    1 ≤ analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ := by
  have hf_diff := differentiable_unitaryHeckeLFunctionC_of_forall_ne_normPow hχ hnt
  have hne_top : analyticOrderAt (unitaryHeckeLFunctionC χ hχ) ρ ≠ ⊤ :=
    analyticOrderAt_ne_top_of_entire hf_diff
      (unitaryHeckeLFunctionC_ne_zero_of_one_lt_re χ hχ (s := 2) (by norm_num)) ρ
  have hne0 : analyticOrderAt (unitaryHeckeLFunctionC χ hχ) ρ ≠ 0 :=
    (hf_diff.analyticAt ρ).analyticOrderAt_ne_zero.mpr hρ0
  exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne0 <| by
    have := Nat.cast_analyticOrderNatAt hne_top; rw [h0, Nat.cast_zero] at this; exact this.symm

/-- A zero with vanishing derivative of an entire unitary Hecke L-function has order at least
`2`. -/
theorem analyticOrderNatAt_ge_two_of_zero_and_deriv_entire {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) (hnt : ∀ t : ℝ, χ ≠ normPow K (I * (t : ℂ))) {ρ : ℂ}
    (hρ0 : unitaryHeckeLFunctionC χ hχ ρ = 0)
    (hd0 : deriv (unitaryHeckeLFunctionC χ hχ) ρ = 0) :
    2 ≤ analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ := by
  have h1 := analyticOrderNatAt_ge_one_of_zero_entire hχ hnt hρ0
  have hf_diff := differentiable_unitaryHeckeLFunctionC_of_forall_ne_normPow hχ hnt
  have hf_an := hf_diff.analyticAt ρ
  have hne_top : analyticOrderAt (unitaryHeckeLFunctionC χ hχ) ρ ≠ ⊤ :=
    analyticOrderAt_ne_top_of_entire hf_diff
      (unitaryHeckeLFunctionC_ne_zero_of_one_lt_re χ hχ (s := 2) (by norm_num)) ρ
  by_contra hlt; push Not at hlt
  have hord1 : analyticOrderNatAt (unitaryHeckeLFunctionC χ hχ) ρ = 1 := by omega
  have hord_eq : analyticOrderAt (unitaryHeckeLFunctionC χ hχ) ρ = 1 := by
    rw [← Nat.cast_analyticOrderNatAt hne_top, hord1]; simp
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := hf_an.analyticOrderAt_eq_natCast.mp hord_eq
  have hd : deriv (unitaryHeckeLFunctionC χ hχ) ρ = g ρ := by
    have h1' : HasDerivAt (fun z : ℂ ↦ z - ρ) 1 ρ := (hasDerivAt_id ρ).sub_const ρ
    have hmul : HasDerivAt ((fun z : ℂ ↦ z - ρ) * g) (1 * g ρ + (ρ - ρ) * deriv g ρ) ρ :=
      h1'.mul hg_an.differentiableAt.hasDerivAt
    have hfg' : unitaryHeckeLFunctionC χ hχ =ᶠ[𝓝 ρ] ((fun z : ℂ ↦ z - ρ) * g) :=
      Filter.Eventually.mono hfg fun z hz ↦ by simp [hz, smul_eq_mul]
    simpa using (Filter.EventuallyEq.deriv_eq hfg').trans hmul.deriv
  exact hg_ne (hd.symm.trans hd0)

/-- Any zero `ρ ≠ 1` of `ζ_K` has analytic order at least `1` in `subOneMulDedekindZeta K`. -/
theorem analyticOrderNatAt_ge_one_of_zero_one {ρ : ℂ} (hρ1 : ρ ≠ 1)
    (hρ0 : unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one ρ = 0) :
    1 ≤ analyticOrderNatAt (subOneMulDedekindZeta K) ρ := by
  have hf_diff := differentiable_subOneMulDedekindZeta (K := K)
  have hf_ρ0 : subOneMulDedekindZeta K ρ = 0 := by
    rw [subOneMulDedekindZeta_of_ne_one hρ1, hρ0, mul_zero]
  have hf2 : subOneMulDedekindZeta K 2 ≠ 0 := by
    rw [subOneMulDedekindZeta_of_ne_one (by norm_num)]
    exact mul_ne_zero (by norm_num)
      (unitaryHeckeLFunctionC_ne_zero_of_one_lt_re 1 shift_one (s := 2) (by norm_num))
  have hne_top := analyticOrderAt_ne_top_of_entire hf_diff hf2 ρ
  have hne0 := (hf_diff.analyticAt ρ).analyticOrderAt_ne_zero.mpr hf_ρ0
  exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne0 <| by
    have := Nat.cast_analyticOrderNatAt hne_top; rw [h0, Nat.cast_zero] at this; exact this.symm

/-- A zero `ρ ≠ 1` with vanishing derivative of `ζ_K` has order at least `2` in
`subOneMulDedekindZeta K`. -/
theorem analyticOrderNatAt_ge_two_of_zero_and_deriv_one {ρ : ℂ} (hρ1 : ρ ≠ 1)
    (hρ0 : unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one ρ = 0)
    (hd0 : deriv (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) ρ = 0) :
    2 ≤ analyticOrderNatAt (subOneMulDedekindZeta K) ρ := by
  have hf_diff := differentiable_subOneMulDedekindZeta (K := K)
  have hf_ρ0 : subOneMulDedekindZeta K ρ = 0 := by
    rw [subOneMulDedekindZeta_of_ne_one hρ1, hρ0, mul_zero]
  have hfd0 : deriv (subOneMulDedekindZeta K) ρ = 0 := by
    have hev : subOneMulDedekindZeta K =ᶠ[𝓝 ρ]
        fun z ↦ (z - 1) * unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one z :=
      Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hρ1) fun z hz ↦
        subOneMulDedekindZeta_of_ne_one hz
    have hζ_diff : DifferentiableAt ℂ (unitaryHeckeLFunctionC (1 : HeckeCharacter K) shift_one) ρ :=
      (analyticAt_unitaryHeckeLFunctionC_of_ne_pole shift_one fun t ht ↦ by
        have ht0 := normPow_I_mul_eq_one_imp_zero ht
        subst ht0; simpa using hρ1).differentiableAt
    have hmul : HasDerivAt (fun z ↦ (z - 1) * unitaryHeckeLFunctionC 1 shift_one z)
        (1 * unitaryHeckeLFunctionC 1 shift_one ρ +
          (ρ - 1) * deriv (unitaryHeckeLFunctionC 1 shift_one) ρ) ρ :=
      (((hasDerivAt_id ρ).sub_const 1).mul hζ_diff.hasDerivAt)
    rw [Filter.EventuallyEq.deriv_eq hev, hmul.deriv, hρ0, hd0, mul_zero, mul_zero, add_zero]
  have h1 := analyticOrderNatAt_ge_one_of_zero_one hρ1 hρ0
  have hf2 : subOneMulDedekindZeta K 2 ≠ 0 := by
    rw [subOneMulDedekindZeta_of_ne_one (by norm_num)]
    exact mul_ne_zero (by norm_num)
      (unitaryHeckeLFunctionC_ne_zero_of_one_lt_re 1 shift_one (s := 2) (by norm_num))
  have hne_top := analyticOrderAt_ne_top_of_entire hf_diff hf2 ρ
  by_contra hlt; push Not at hlt
  have hord1 : analyticOrderNatAt (subOneMulDedekindZeta K) ρ = 1 := by omega
  have hord_eq : analyticOrderAt (subOneMulDedekindZeta K) ρ = 1 := by
    rw [← Nat.cast_analyticOrderNatAt hne_top, hord1]; simp
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := (hf_diff.analyticAt ρ).analyticOrderAt_eq_natCast.mp hord_eq
  have hd : deriv (subOneMulDedekindZeta K) ρ = g ρ := by
    have h1' : HasDerivAt (fun z : ℂ ↦ z - ρ) 1 ρ := (hasDerivAt_id ρ).sub_const ρ
    have hmul : HasDerivAt ((fun z : ℂ ↦ z - ρ) * g) (1 * g ρ + (ρ - ρ) * deriv g ρ) ρ :=
      h1'.mul hg_an.differentiableAt.hasDerivAt
    have hfg' : subOneMulDedekindZeta K =ᶠ[𝓝 ρ] ((fun z : ℂ ↦ z - ρ) * g) :=
      Filter.Eventually.mono hfg fun z hz ↦ by simp [hz, smul_eq_mul]
    simpa using (Filter.EventuallyEq.deriv_eq hfg').trans hmul.deriv
  exact hg_ne (hd.symm.trans hfd0)

/-! ### 3. Pure algebraic de la Vallée Poussin inequalities -/

/-- De la Vallée Poussin algebraic step for complex (non-quadratic) characters. -/
theorem zfr_complex_algebra {A_val L β : ℝ} (hA : 1 ≤ A_val) (hL : 1 ≤ L)
    (hβ : β < 1)
    (hpos : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      0 ≤ 3 * ((σ - 1)⁻¹ + A_val * L) + 4 * (A_val * L - (σ - β)⁻¹) + A_val * L) :
    (1 / (9600 * A_val)) / L ≤ 1 - β := by
  set δ : ℝ := (1 / (640 * A_val)) / L
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := by
    dsimp only [δ]; rw [div_div, one_div]; exact inv_le_one_of_one_le₀ (by nlinarith)
  set σ : ℝ := 1 + δ
  have hp := hpos σ (by linarith) (by linarith)
  rw [show σ - 1 = δ by dsimp only [σ]; ring,
    show σ - β = δ + (1 - β) by dsimp only [σ]; ring] at hp
  have h8AL : 8 * A_val * L = (1 / 80) * δ⁻¹ := by dsimp only [δ]; field_simp; ring
  have hcomb : 4 * (δ + (1 - β))⁻¹ ≤ (3 + 1 / 80) * δ⁻¹ := by linarith
  have hden_pos : 0 < δ + (1 - β) := by linarith
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hδ_pos.le) hden_pos.le
  have hl : δ * (4 * (δ + (1 - β))⁻¹) * (δ + (1 - β)) = 4 * δ := by field_simp
  have hr : δ * ((3 + 1 / 80) * δ⁻¹) * (δ + (1 - β)) = (3 + 1 / 80) * (δ + (1 - β)) := by
    field_simp
  have heq : (1 / (9600 * A_val)) / L = (1 / 15) * δ := by dsimp only [δ]; ring
  linarith

/-- De la Vallée Poussin algebraic step for non-real zeros of quadratic characters (and `ζ_K`). -/
theorem zfr_real_nonzero_im_algebra {A_val L β γ : ℝ} (hA : 1 ≤ A_val) (hL : 1 ≤ L)
    (hβ : β < 1)
    (hpos341 : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      0 ≤ 3 * ((σ - 1)⁻¹ + A_val * L) +
        4 * ((σ - 1) / ((σ - 1) ^ 2 + γ ^ 2) + A_val * L - (σ - β)⁻¹) +
        ((σ - 1) / ((σ - 1) ^ 2 + (2 * γ) ^ 2) + A_val * L))
    (hpos_pair : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      0 ≤ (σ - 1)⁻¹ + 2 * A_val * L - 2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2)) :
    (1 / (9600 * A_val)) / L ≤ 1 - β := by
  set δ : ℝ := (1 / (640 * A_val)) / L
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 640 := by
    dsimp only [δ]; rw [div_div, one_div, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  by_cases hlarge : 4 * δ ≤ |γ|
  · set σ : ℝ := 1 + δ
    have hp := hpos341 σ (by linarith) (by linarith)
    rw [show σ - 1 = δ by dsimp only [σ]; ring,
      show σ - β = δ + (1 - β) by dsimp only [σ]; ring] at hp
    have him2 : 16 * δ ^ 2 ≤ γ ^ 2 := by
      have : (4 * δ) ^ 2 ≤ |γ| ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_abs]; exact hlarge)
      rw [sq_abs] at this; linarith
    have hmul16 : 16 * δ ≤ γ ^ 2 * δ⁻¹ := by rw [le_mul_inv_iff₀ hδ_pos]; nlinarith
    have hpole2 : δ / (δ ^ 2 + γ ^ 2) ≤ (1 / 17) * δ⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have hrew : (1 / 17) * δ⁻¹ * (δ ^ 2 + γ ^ 2) = (1 / 17) * (δ + γ ^ 2 * δ⁻¹) := by field_simp
      linarith
    have hpole3 : δ / (δ ^ 2 + (2 * γ) ^ 2) ≤ (1 / 65) * δ⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have hrew : (1 / 65) * δ⁻¹ * (δ ^ 2 + (2 * γ) ^ 2) =
          (1 / 65) * (δ + 4 * γ ^ 2 * δ⁻¹) := by field_simp; ring
      linarith
    have h8AL : 8 * A_val * L = (1 / 80) * δ⁻¹ := by dsimp only [δ]; field_simp; ring
    have hcomb : 4 * (δ + (1 - β))⁻¹ ≤ (15 / 4) * δ⁻¹ := by linarith [inv_pos.mpr hδ_pos]
    have hden_pos : 0 < δ + (1 - β) := by linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hδ_pos.le) hden_pos.le
    have hl : δ * (4 * (δ + (1 - β))⁻¹) * (δ + (1 - β)) = 4 * δ := by field_simp
    have hr : δ * ((15 / 4) * δ⁻¹) * (δ + (1 - β)) = (15 / 4) * (δ + (1 - β)) := by field_simp
    have heq : (1 / (9600 * A_val)) / L = (1 / 15) * δ := by dsimp only [δ]; ring
    linarith
  · push Not at hlarge
    set δ' : ℝ := 10 * δ
    have hδ'_pos : 0 < δ' := by positivity
    set σ : ℝ := 1 + δ'
    have hp := hpos_pair σ (by linarith) (by linarith)
    rw [show σ - 1 = δ' by dsimp only [σ]; ring,
      show σ - β = δ' + (1 - β) by dsimp only [σ]; ring] at hp
    have h2AL : 2 * A_val * L = (1 / 32) * δ'⁻¹ := by dsimp only [δ', δ]; field_simp; ring
    have hkey : 2 * (δ' + (1 - β)) / ((δ' + (1 - β)) ^ 2 + γ ^ 2) ≤ (33 / 32) * δ'⁻¹ := by linarith
    have hstep : (1 / 4) * δ' ≤ 1 - β := by
      by_contra hlt; push Not at hlt
      set u : ℝ := δ' + (1 - β)
      have hu_lo : δ' < u := by linarith
      have hu_hi : u < (5 / 4) * δ' := by linarith
      have him_lt : γ ^ 2 < (4 / 25) * u ^ 2 := by
        have h1 : |γ| < (2 / 5) * δ' := by dsimp only [δ']; linarith
        have h2 : γ ^ 2 < ((2 / 5) * δ') ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg γ]
        nlinarith
      have hden_lt : u ^ 2 + γ ^ 2 < (29 / 25) * u ^ 2 := by linarith
      have hlhs_gt : (40 / 29) * δ'⁻¹ < 2 * u / (u ^ 2 + γ ^ 2) := by
        rw [lt_div_iff₀ (by nlinarith)]
        have h1 : (40 / 29) * δ'⁻¹ * ((29 / 25) * u ^ 2) = (8 / 5) * (u * (u * δ'⁻¹)) := by
          field_simp; ring
        have h2 : (40 / 29) * δ'⁻¹ * (u ^ 2 + γ ^ 2) <
            (40 / 29) * δ'⁻¹ * ((29 / 25) * u ^ 2) :=
          mul_lt_mul_of_pos_left hden_lt (by positivity)
        have h3 : u * δ'⁻¹ < 5 / 4 := by rw [mul_inv_lt_iff₀ hδ'_pos]; linarith
        have h4 : (8 / 5) * (u * (u * δ'⁻¹)) < 2 * u := by nlinarith
        linarith
      linarith [inv_pos.mpr hδ'_pos]
    have heq : (1 / (9600 * A_val)) / L = (1 / 150) * δ' := by dsimp only [δ', δ]; ring
    linarith

/-- De la Vallée Poussin algebraic step excluding two real zeros (or a double real zero) close to
`1` for a quadratic character. -/
theorem zfr_no_two_real_algebra {A_val L₀ : ℝ} (hA : 1 ≤ A_val) (hL₀ : 1 ≤ L₀)
    (hpos : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      0 ≤ (σ - 1)⁻¹ + 2 * A_val * L₀ - 2 * ((σ - 1) + (1 / (9600 * A_val)) / L₀)⁻¹) : False := by
  set δ₀ : ℝ := (1 / (16 * A_val)) / L₀
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 := by
    dsimp only [δ₀]; rw [div_div, one_div]; exact inv_le_one_of_one_le₀ (by nlinarith)
  set σ : ℝ := 1 + δ₀
  set c : ℝ := (1 / (9600 * A_val)) / L₀
  have hp := hpos σ (by linarith) (by linarith)
  rw [show σ - 1 = δ₀ by dsimp only [σ]; ring] at hp
  have h2AL : 2 * A_val * L₀ = (1 / 8) * δ₀⁻¹ := by dsimp only [δ₀]; field_simp; ring
  have hkey : 2 * (δ₀ + c)⁻¹ ≤ (9 / 8) * δ₀⁻¹ := by linarith
  have hc_le : c ≤ (1 / 2) * δ₀ := by
    dsimp only [c, δ₀]; rw [div_le_iff₀ (by positivity)]
    rw [show (1 / 2) * (1 / (16 * A_val) / L₀) * L₀ = 1 / (32 * A_val) by field_simp; ring,
      one_div, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hdc_pos : 0 < δ₀ + c := by positivity
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hδ₀_pos.le) hdc_pos.le
  have hl : δ₀ * (2 * (δ₀ + c)⁻¹) * (δ₀ + c) = 2 * δ₀ := by field_simp
  have hr : δ₀ * ((9 / 8) * δ₀⁻¹) * (δ₀ + c) = (9 / 8) * (δ₀ + c) := by field_simp
  linarith

end LandauPositivity

end HeckeAnalytic
