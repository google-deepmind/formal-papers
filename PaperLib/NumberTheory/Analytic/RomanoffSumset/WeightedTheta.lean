/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.CircleMethod.DiagonalQuadTheta
public import PaperLib.NumberTheory.Analytic.GaussianTheta

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Quaternary Sign Vector, Rational Poisson Transformation, and Truncated Lorentzian Error

This module specializes the canonical circle-method sign `CircleMethod.intSign`, diagonal quadratic
theta series `CircleMethod.diagQuadTheta`, and balanced signed Lorentzian kernel
`CircleMethod.signedLorentzian` (from `CircleMethod.DiagonalQuadTheta`) to the quaternary sign
vector `quatSignInt` (`(1, 1, -1, -1)` on `Fin 4`) and unary theta series
`PaperLib.NumberTheory.Analytic.weightedTheta` (from `GaussianTheta`).

All declarations here are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt`

## Main results

- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_eq_intSign`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_def`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_zero`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_one`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_two`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_three`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_unit`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_abs_le_one`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.weightedTheta_poisson_at_rational`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.prod_four_cpow_half_eq_lorentzian`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.lorentzian_main_err_le`

## References

- R. C. Vaughan, *The Hardy-Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  Cambridge University Press, 1997 (`doi:10.1017/cbo9780511470929`).
- H. D. Kloosterman, *On the representation of numbers in the form $ax^2 + by^2 + cz^2 + dt^2$*,
  Acta Math. **49** (1926), 407–464 (`doi:10.1007/BF02564120`).
-/

public section

namespace PaperLib.NumberTheory.Analytic.RomanoffSumset

open Filter Finset MeasureTheory Real
open scoped Topology
open PaperLib.NumberTheory.Analytic
open PaperLib.NumberTheory.RomanoffSumset (quadGaussSum_def addCharZMod_def)

/-! ### 1. Quaternary Sign Vector -/

/-- Sign vector `(1, 1, -1, -1)` for the quaternary form `x₀² + x₁² - x₂² - x₃²`,
specialized from `CircleMethod.intSign`. -/
def quatSignInt (j : Fin 4) : ℤ :=
  CircleMethod.intSign (3 - 2 * (j.val : ℤ))

/-- Identification of `quatSignInt` with `CircleMethod.intSign`. -/
theorem quatSignInt_eq_intSign (j : Fin 4) :
    quatSignInt j = CircleMethod.intSign (3 - 2 * (j.val : ℤ)) := by
  rfl

/-- Value of `quatSignInt` at index `0`. -/
@[simp] theorem quatSignInt_zero : quatSignInt 0 = 1 := by
  exact CircleMethod.intSign_eq_one_of_pos (by norm_num)

/-- Value of `quatSignInt` at index `1`. -/
@[simp] theorem quatSignInt_one : quatSignInt 1 = 1 := by
  exact CircleMethod.intSign_eq_one_of_pos (by norm_num)

/-- Value of `quatSignInt` at index `2`. -/
@[simp] theorem quatSignInt_two : quatSignInt 2 = -1 := by
  exact CircleMethod.intSign_eq_neg_one_of_neg (by norm_num)

/-- Value of `quatSignInt` at index `3`. -/
@[simp] theorem quatSignInt_three : quatSignInt 3 = -1 := by
  exact CircleMethod.intSign_eq_neg_one_of_neg (by norm_num)

/-- Definitional unfolding of `quatSignInt`. -/
theorem quatSignInt_def (j : Fin 4) : quatSignInt j = if j.val < 2 then 1 else -1 := by
  fin_cases j <;> simp [quatSignInt_zero, quatSignInt_one, quatSignInt_two, quatSignInt_three]

/-- Every coordinate of `quatSignInt` equals `1` or `-1`. -/
theorem quatSignInt_unit (j : Fin 4) : quatSignInt j = 1 ∨ quatSignInt j = -1 := by
  fin_cases j <;> simp [quatSignInt_zero, quatSignInt_one, quatSignInt_two, quatSignInt_three]

/-- Every coordinate of `quatSignInt` has absolute value at most `1`. -/
theorem quatSignInt_abs_le_one (j : Fin 4) : |quatSignInt j| ≤ 1 := by
  rcases quatSignInt_unit j with h | h <;> simp [h]

/-! ### 2. Poisson Transformation at Rational Points and Square-Root Pairing -/

private lemma cpow_half_pi_div_pi_sq_mul {D : ℕ} (hD : 1 ≤ D) {z : ℂ} (hz : 0 < z.re) :
    ((Real.pi : ℂ) / ((Real.pi : ℂ) * (D : ℂ) ^ 2 * z)) ^ ((1 : ℂ) / 2) =
      1 / ((D : ℂ) * z ^ ((1 : ℂ) / 2)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hD_ne : (D : ℂ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  let w : ℂ := (D : ℂ) ^ 2 * z
  have hw_re : 0 < w.re := by
    have hc : (D : ℂ) ^ 2 = (((D : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [show w = (((D : ℝ) ^ 2 : ℝ) : ℂ) * z from by rw [← hc], Complex.re_ofReal_mul]
    positivity
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  have hdiv_eq : (Real.pi : ℂ) / ((Real.pi : ℂ) * (D : ℂ) ^ 2 * z) = w⁻¹ := by
    dsimp only [w]
    field_simp [hpi_ne, hD_ne, hz_ne]
  have hwinv_re : 0 < w⁻¹.re := by
    rw [Complex.inv_re]
    have := Complex.normSq_pos.mpr hw_ne
    positivity
  have harg_sum : w.arg + w⁻¹.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    have h2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwinv_re)
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hmul : w ^ ((1 : ℂ) / 2) * w⁻¹ ^ ((1 : ℂ) / 2) = 1 := by
    rw [← Complex.mul_cpow harg_sum, mul_inv_cancel₀ hw_ne, Complex.one_cpow]
  have hcpow_w : w ^ ((1 : ℂ) / 2) = (D : ℂ) * z ^ ((1 : ℂ) / 2) := by
    have hcast : (D : ℂ) ^ 2 = (((D : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [show w = (((D : ℝ) ^ 2 : ℝ) : ℂ) * z from by rw [← hcast], Complex.mul_cpow]
    · congr 1
      have hhalf : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hhalf, ← Complex.ofReal_cpow (sq_nonneg (D : ℝ))]
      norm_cast
      rw [← Real.sqrt_eq_rpow, Nat.cast_pow, Real.sqrt_sq hD_pos.le]
    · rw [Complex.arg_ofReal_of_nonneg (sq_nonneg (D : ℝ)), zero_add]
      exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
  have hinv : w⁻¹ ^ ((1 : ℂ) / 2) = (w ^ ((1 : ℂ) / 2))⁻¹ :=
    (inv_eq_of_mul_eq_one_right hmul).symm
  rw [hdiv_eq, hinv, hcpow_w]
  ring

/-- Poisson transformation of `weightedTheta D Y` at `ε * (a / q + β)` for any integer `ε : ℤ`,
deduced from `CircleMethod.diagQuadTheta_poisson_at_rational`. -/
theorem weightedTheta_poisson_at_rational
    {D : ℕ} (hD : 1 ≤ D) {Y : ℝ} (hY : 0 < Y) {q : ℕ} (hq : 1 ≤ q)
    (a : ℤ) (ε : ℤ) (β : ℝ) :
    weightedTheta D Y ((ε : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
      (1 / ((q : ℂ) * (D : ℂ) *
        ((((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε : ℂ) * (β : ℂ)) ^ (1 / 2 : ℂ)))) *
        ∑' h : ℤ,
          (∑ r ∈ Finset.range q,
            Complex.exp (2 * Real.pi * Complex.I *
              ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℂ) / (q : ℂ))) *
          Complex.exp (-(Real.pi : ℂ) * (h : ℂ) ^ 2 /
            ((q : ℂ) ^ 2 * (D : ℂ) ^ 2 *
              (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε : ℂ) * (β : ℂ)))) := by
  let z : ℂ := ((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε : ℂ) * (β : ℂ)
  have hz_re : 0 < z.re := by
    have hre : z.re = Y ^ (-2 : ℤ) := by
      simp only [z, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im]
      ring
    rw [hre]
    positivity
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hD_ne : (D : ℤ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hq0 : 0 < q := by omega
  have hexp_eq : ∀ h : ℤ,
      -((Real.pi * (h : ℂ)) ^ 2) / ((q : ℂ) ^ 2 * ((Real.pi : ℂ) * (D : ℂ) ^ 2 * z)) =
        -(Real.pi : ℂ) * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * (D : ℂ) ^ 2 * z) := fun h ↦ by
    have h1 : (Real.pi * (h : ℂ)) ^ 2 = (Real.pi : ℂ) * ((Real.pi : ℂ) * (h : ℂ) ^ 2) := by ring
    have h2 : (q : ℂ) ^ 2 * ((Real.pi : ℂ) * (D : ℂ) ^ 2 * z) =
        (Real.pi : ℂ) * ((q : ℂ) ^ 2 * (D : ℂ) ^ 2 * z) := by ring
    rw [h1, h2, neg_div, mul_div_mul_left _ _ hpi_ne, ← neg_div, neg_mul]
  by_cases hε : ε = 0
  · subst hε
    let b : ℤ := (D : ℤ) ^ 2
    let Y' : ℝ := Y / Real.sqrt Real.pi
    have hb : b ≠ 0 := pow_ne_zero 2 hD_ne
    have hY' : 0 < Y' := by positivity
    have hdecay : (b.natAbs : ℝ) / Y' ^ 2 = Real.pi * (D : ℝ) ^ 2 * Y ^ (-2 : ℤ) := by
      have habs : (b.natAbs : ℝ) = (D : ℝ) ^ 2 := by
        simp [b, Int.natAbs_pow, Int.natAbs_natCast]
      rw [habs]
      simp only [Y', div_pow, Real.sq_sqrt Real.pi_pos.le, zpow_neg, zpow_ofNat]
      field_simp [hY.ne', Real.pi_pos.ne']
    have hdecayC : (↑(b.natAbs : ℝ) / (Y' : ℂ) ^ 2) -
        2 * Real.pi * Complex.I * (b : ℂ) * ((0 : ℝ) : ℂ) =
        (Real.pi : ℂ) * (D : ℂ) ^ 2 * z := by
      have h1 : (↑(b.natAbs : ℝ) / (Y' : ℂ) ^ 2) =
          (((b.natAbs : ℝ) / Y' ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, hdecay]
      simp only [z, Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
      push_cast
      ring
    have hlhs : weightedTheta D Y ((0 : ℤ) * ((a : ℝ) / (q : ℝ) + β)) =
        CircleMethod.diagQuadTheta b Y' ((0 : ℤ) / (q : ℝ) + 0) := by
      rw [weightedTheta_def, CircleMethod.diagQuadTheta_def]
      refine tsum_congr fun n ↦ ?_
      congr 1
      have h1 : (↑(b.natAbs : ℝ) / (Y' : ℂ) ^ 2) =
          (((Real.pi * (D : ℝ) ^ 2 * Y ^ (-2 : ℤ) : ℝ) : ℂ)) := by
        rw [← hdecay]; push_cast; rfl
      rw [h1]
      push_cast
      ring
    rw [hlhs, CircleMethod.diagQuadTheta_poisson_at_rational hb hq0 0 hY' 0, hdecayC,
      cpow_half_pi_div_pi_sq_mul hD hz_re]
    have hpref : (1 / ((D : ℂ) * z ^ ((1 : ℂ) / 2)) / (q : ℂ)) =
        1 / ((q : ℂ) * (D : ℂ) * z ^ ((1 : ℂ) / 2)) := by
      ring
    rw [hpref]
    congr 1
    refine tsum_congr fun h ↦ ?_
    congr 1
    · rw [quadGaussSum_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [addCharZMod_def]
      simp
    · rw [hexp_eq h]
  · let b : ℤ := ε * (D : ℤ) ^ 2
    let Y' : ℝ := Y * Real.sqrt ((ε.natAbs : ℝ) / Real.pi)
    have hb : b ≠ 0 := mul_ne_zero hε (pow_ne_zero 2 hD_ne)
    have hεabs_pos : (0 : ℝ) < (ε.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hε
    have hY' : 0 < Y' := by positivity
    have hdecay : (b.natAbs : ℝ) / Y' ^ 2 = Real.pi * (D : ℝ) ^ 2 * Y ^ (-2 : ℤ) := by
      have habs : (b.natAbs : ℝ) = (ε.natAbs : ℝ) * (D : ℝ) ^ 2 := by
        simp [b, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      rw [habs]
      simp only [Y', mul_pow, Real.sq_sqrt (div_nonneg hεabs_pos.le Real.pi_pos.le),
        zpow_neg, zpow_ofNat]
      field_simp [hY.ne', Real.pi_pos.ne', hεabs_pos.ne']
    have hdecayC : (↑(b.natAbs : ℝ) / (Y' : ℂ) ^ 2) -
        2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ) =
        (Real.pi : ℂ) * (D : ℂ) ^ 2 * z := by
      have h1 : (↑(b.natAbs : ℝ) / (Y' : ℂ) ^ 2) =
          (((b.natAbs : ℝ) / Y' ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, hdecay]
      simp only [b, z]
      push_cast
      ring
    have hlhs : weightedTheta D Y ((ε : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
        CircleMethod.diagQuadTheta b Y' ((a : ℝ) / (q : ℝ) + β) := by
      rw [weightedTheta_def, CircleMethod.diagQuadTheta_def]
      refine tsum_congr fun n ↦ ?_
      congr 1
      have h1 : (↑(b.natAbs : ℝ) / (Y' : ℂ) ^ 2) =
          (((Real.pi * (D : ℝ) ^ 2 * Y ^ (-2 : ℤ) : ℝ) : ℂ)) := by
        rw [← hdecay]; push_cast; rfl
      rw [h1]
      simp only [b]
      push_cast
      ring
    rw [hlhs, CircleMethod.diagQuadTheta_poisson_at_rational hb hq0 a hY' β, hdecayC,
      cpow_half_pi_div_pi_sq_mul hD hz_re]
    have hpref : (1 / ((D : ℂ) * z ^ ((1 : ℂ) / 2)) / (q : ℂ)) =
        1 / ((q : ℂ) * (D : ℂ) * z ^ ((1 : ℂ) / 2)) := by
      ring
    rw [hpref]
    congr 1
    refine tsum_congr fun h ↦ ?_
    congr 1
    · rw [quadGaussSum_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [addCharZMod_def]
      congr 1
      simp only [b]
      push_cast
      ring
    · rw [hexp_eq h]

/-- The four square-root factors over `quatSignInt = (1, 1, -1, -1)` pair cleanly into the real
Lorentzian denominator `Y ^ (-4 : ℤ) + 4 * β ^ 2`, deduced from
`prod_cpow_half_balanced_eq_lorentzian`. -/
theorem prod_four_cpow_half_eq_lorentzian {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    (∏ j : Fin 4,
      ((((Y ^ (-2 : ℤ) : ℝ) : ℂ) -
        2 * Complex.I * (quatSignInt j : ℂ) * (β : ℂ)) ^ (1 / 2 : ℂ))) =
      (((Y ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ)) := by
  have hfilt1 : (Finset.univ.filter fun j : Fin 4 ↦ quatSignInt j = 1) = {0, 1} := by
    ext j
    fin_cases j <;> simp [quatSignInt_zero, quatSignInt_one, quatSignInt_two, quatSignInt_three]
  have hfiltM1 : (Finset.univ.filter fun j : Fin 4 ↦ quatSignInt j = -1) = {2, 3} := by
    ext j
    fin_cases j <;> simp [quatSignInt_zero, quatSignInt_one, quatSignInt_two, quatSignInt_three]
  have hcard1 : (Finset.univ.filter fun j : Fin 4 ↦ quatSignInt j = 1).card = 2 := by
    rw [hfilt1]; decide
  have hcardM1 : (Finset.univ.filter fun j : Fin 4 ↦ quatSignInt j = -1).card = 2 := by
    rw [hfiltM1]; decide
  have hbal : (Finset.univ.filter fun j : Fin 4 ↦ quatSignInt j = 1).card =
      (Finset.univ.filter fun j : Fin 4 ↦ quatSignInt j = -1).card :=
    hcard1.trans hcardM1.symm
  have h := prod_cpow_half_balanced_eq_lorentzian quatSignInt_unit hbal hY β
  rw [hcard1] at h
  refine h.trans ?_
  congr 1
  exact Real.sq_sqrt (by positivity)

/-! ### 3. Truncated Lorentzian Fourier Integral Error Bound -/

/-- Truncated Lorentzian Fourier integral error bound: for `Y > 0`, `A > 0`, and `m : ℝ`,
`‖(∫ β in (-A)..A, exp (-2π i m β) / (Y ^ (-4) + 4 β²)) - (π / 2) Y² exp (-π |m| / Y²)‖ ≤
1 / (2 A)`. -/
theorem lorentzian_main_err_le {Y A : ℝ} (hY : 0 < Y) (hA : 0 < A) (m : ℝ) :
    ‖(∫ β in (-A)..A,
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) /
          (((Y ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ))) -
      ((Real.pi / 2 * Y ^ 2 * Real.exp (-Real.pi * |m| / Y ^ 2) : ℝ) : ℂ)‖ ≤
      1 / (2 * A) := by
  let Y' : ℝ := Y / Real.sqrt Real.pi
  have hY' : 0 < Y' := by positivity
  have hs : ∀ j : Fin 4, quatSignInt j ^ 2 = 1 := fun j ↦ by
    rcases quatSignInt_unit j with h | h <;> simp [h]
  have hbal : ∑ j : Fin 4, quatSignInt j = 0 := by
    rw [Fin.sum_univ_four]
    simp [quatSignInt_zero, quatSignInt_one, quatSignInt_two, quatSignInt_three]
  have hY'2 : Y' ^ 2 = Y ^ 2 / Real.pi := by
    simp only [Y', div_pow, Real.sq_sqrt Real.pi_pos.le]
  have hY'4 : Y' ^ (-4 : ℤ) = Real.pi ^ 2 * Y ^ (-4 : ℤ) := by
    have h4 : Y' ^ 4 = Y ^ 4 / Real.pi ^ 2 := by
      calc Y' ^ 4 = (Y' ^ 2) ^ 2 := by ring
        _ = (Y ^ 2 / Real.pi) ^ 2 := by rw [hY'2]
        _ = Y ^ 4 / Real.pi ^ 2 := by ring
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, h4]
    field_simp [hY.ne', Real.pi_pos.ne']
  have hkern : ∀ β : ℝ,
      CircleMethod.signedLorentzian quatSignInt Y' β *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) /
        (((Y ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ)) := fun β ↦ by
    rw [CircleMethod.prod_four_cpow_half_eq_lorentzian_of_balanced hs hbal hY' β, hY'4]
    have hreal : Real.pi ^ 2 / (Real.pi ^ 2 * Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) =
        1 / (Y ^ (-4 : ℤ) + 4 * β ^ 2) := by
      have hpos : 0 < Y ^ (-4 : ℤ) + 4 * β ^ 2 := by positivity
      field_simp [Real.pi_pos.ne', hpos.ne']
    rw [hreal, Complex.ofReal_div, Complex.ofReal_one, one_div_mul_eq_div]
  have hsing : CircleMethod.signedSingularIntegral quatSignInt Y' m =
      ((Real.pi / 2 * Y ^ 2 * Real.exp (-Real.pi * |m| / Y ^ 2) : ℝ) : ℂ) := by
    rw [CircleMethod.signedSingularIntegral_eq_of_balanced hs hbal hY' m, hY'2]
    congr 1
    have harg : -|m| / (Y ^ 2 / Real.pi) = -Real.pi * |m| / Y ^ 2 := by
      field_simp [Real.pi_pos.ne', hY.ne']
    rw [harg]
    field_simp [Real.pi_pos.ne']
  have hmain := CircleMethod.signedLorentzian_main_err_le hs hY' hA hA m
  simp_rw [hkern] at hmain
  rw [hsing] at hmain
  have hsum : 1 / (4 * A) + 1 / (4 * A) = 1 / (2 * A) := by ring
  linarith [hmain, hsum]

/-! ### 4. Sanity Checks -/

example (β : ℝ) :
    (∏ j : Fin 4,
      ((((1 : ℝ) ^ (-2 : ℤ) : ℝ) : ℂ) -
        2 * Complex.I * (quatSignInt j : ℂ) * (β : ℂ)) ^ (1 / 2 : ℂ)) =
      (((1 ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ)) :=
  prod_four_cpow_half_eq_lorentzian one_pos β

example :
    ‖(∫ β in (-1 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (0 : ℂ) * (β : ℂ)) /
          ((((1 : ℝ) ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ))) -
      ((Real.pi / 2 * (1 : ℝ) ^ 2 * Real.exp (-Real.pi * |(0 : ℝ)| / (1 : ℝ) ^ 2) : ℝ) : ℂ)‖ ≤
      1 / (2 * 1) :=
  lorentzian_main_err_le one_pos one_pos 0

end PaperLib.NumberTheory.Analytic.RomanoffSumset
