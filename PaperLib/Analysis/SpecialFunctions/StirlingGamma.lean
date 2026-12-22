module

public import PaperLib.Analysis.SpecialFunctions.StirlingBinet

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Continuous Real Stirling Bounds for Euler's Gamma Function

This module derives continuous real Stirling inequalities for `Real.Gamma` on `(0, ∞)` directly
from Binet's first integral formula (`Real.log_Gamma_eq_binetMu`) and the bounds on Binet's Laplace
integral `Real.binetMu` proved in `PaperLib.Analysis.SpecialFunctions.StirlingBinet`:

1. **Continuous two-sided Stirling bounds**: for every `t > 0`,
   `√(2 * π) * t ^ (t - 1 / 2) * exp (-t) < Gamma t` and
   `Gamma t < √(2 * π) * t ^ (t - 1 / 2) * exp (-t) * exp (1 / (12 * t))`,
   together with the non-strict lower bounds on `(0, ∞)` and `[1, ∞)`.
2. **Robbins's continuous lower bound**: for every real `t ≥ 1`,
   `1 / (12 * t + 1) < Real.binetMu t`, yielding
   `√(2 * π) * t ^ (t - 1 / 2) * exp (-t) * exp (1 / (12 * t + 1)) < Gamma t`.
3. **Unit-ball Gamma-ratio bounds**: algebraic simplifications and lower bounds for
   `Gamma ((m + 2) / 2) / (π ^ (m / 2) * (√m) ^ m)` and
   `Gamma ((m + 2) / 2) / (π ^ (m / 2) * (m + 2) ^ (m / 2))` in terms of `(2 * π * e) ^ (-m / 2)`.
4. **Non-tautology and boundary witnesses**: specializations at `t = 1` and `t = 1 / 2`, together
   with negative-argument (`t = -1 / 2`) and missing-exponential (`t = 2`) sharpness witnesses.

## Main declarations

* `Real.sqrt_two_pi_mul_rpow_lt_Gamma`, `Real.sqrt_two_pi_mul_rpow_le_Gamma`,
  `Real.stirling_le_Gamma_of_one_le`: strict and non-strict continuous Stirling lower bounds for
  `Real.Gamma t`.
* `Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp`: strict continuous Stirling upper bound for
  `Real.Gamma t` (`0 < t`).
* `Real.one_div_twelve_mul_add_one_lt_binetMu`, `Real.sqrt_two_pi_mul_rpow_exp_lt_Gamma`:
  Robbins's continuous logarithmic and multiplicative lower bounds for `Real.Gamma t` (`1 ≤ t`).
* `Real.stirling_half_add_one_div_pi_mul_sqrt_pow_eq`,
  `Real.stirling_half_add_one_div_pi_mul_add_two_eq`,
  `Real.stirling_half_add_one_div_pi_mul_half_pow_eq`,
  `Real.Gamma_half_add_one_div_pi_rpow_ge`, `Real.Gamma_half_add_one_div_pi_rpow_gt`,
  `Real.Gamma_half_add_one_div_pi_mul_add_two_rpow_gt`: algebraic identities and lower bounds for
  the unit-ball Gamma ratio.
* `Real.stirling_lower_witness_one`, `Real.stirling_lower_witness_one_half`,
  `Real.Gamma_neg_one_half_eq`, `Real.Gamma_neg_one_half_neg`,
  `Real.Gamma_two_lt_sqrt_two_pi_mul_rpow`: concrete specializations and domain/factor sharpness
  witnesses.

## References

* Karlheinz Gröchenig, Joaquim Ortega-Cerdà, *Marcinkiewicz-Zygmund Inequalities for Polynomials
  in Fock Space*, arXiv:2109.11825 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-! ### Continuous Stirling lower and upper bounds for `Real.Gamma` -/

private theorem exp_stirling_rpow_eq {t : ℝ} (ht : 0 < t) :
    exp ((t - 1 / 2) * log t - t + log (2 * Real.pi) / 2) =
      sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * exp (-t) := by
  have h1 : exp (log (2 * Real.pi) / 2) = sqrt (2 * Real.pi) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (by positivity)]
    congr 1
    ring
  have h2 : exp ((t - 1 / 2) * log t) = t ^ (t - 1 / 2) := by
    rw [rpow_def_of_pos ht, mul_comm]
  rw [show (t - 1 / 2) * log t - t + log (2 * Real.pi) / 2 =
      log (2 * Real.pi) / 2 + (t - 1 / 2) * log t + -t by ring,
    exp_add, exp_add, h1, h2]

/-- **Strict continuous Stirling lower bound** for Euler's Gamma function (`0 < t`):
`√(2 * π) * t ^ (t - 1 / 2) * exp (-t) < Gamma t`. -/
theorem sqrt_two_pi_mul_rpow_lt_Gamma {t : ℝ} (ht : 0 < t) :
    sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * exp (-t) < Gamma t := by
  have hlog : (t - 1 / 2) * log t - t + log (2 * Real.pi) / 2 < log (Gamma t) := by
    rw [log_Gamma_eq_binetMu ht]
    linarith [binetMu_pos ht]
  have hexp := exp_lt_exp.mpr hlog
  rwa [exp_stirling_rpow_eq ht, exp_log (Gamma_pos_of_pos ht)] at hexp

/-- **Continuous Stirling lower bound** for Euler's Gamma function (`0 < t`):
`√(2 * π) * t ^ (t - 1 / 2) * exp (-t) ≤ Gamma t`. -/
theorem sqrt_two_pi_mul_rpow_le_Gamma {t : ℝ} (ht : 0 < t) :
    sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * exp (-t) ≤ Gamma t :=
  (sqrt_two_pi_mul_rpow_lt_Gamma ht).le

/-- **Continuous Stirling lower bound** for Euler's Gamma function on `[1, ∞)`:
`√(2 * π) * t ^ (t - 1 / 2) * exp (-t) ≤ Gamma t`. -/
theorem stirling_le_Gamma_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * exp (-t) ≤ Gamma t :=
  sqrt_two_pi_mul_rpow_le_Gamma (by linarith)

/-- **Strict continuous Stirling upper bound** for Euler's Gamma function (`0 < t`):
`Gamma t < √(2 * π) * t ^ (t - 1 / 2) * exp (-t) * exp (1 / (12 * t))`. -/
theorem Gamma_lt_sqrt_two_pi_mul_rpow_exp {t : ℝ} (ht : 0 < t) :
    Gamma t < sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * exp (-t) * exp (1 / (12 * t)) := by
  have hlog : log (Gamma t) <
      (t - 1 / 2) * log t - t + log (2 * Real.pi) / 2 + 1 / (12 * t) := by
    rw [log_Gamma_eq_binetMu ht]
    linarith [binetMu_lt_inv_twelve_mul ht]
  have hexp := exp_lt_exp.mpr hlog
  rwa [exp_add, exp_stirling_rpow_eq ht, exp_log (Gamma_pos_of_pos ht)] at hexp

/-! ### Robbins's continuous lower bound for `1 ≤ t` -/

/-- **Robbins's continuous logarithmic lower bound**: for every real `t ≥ 1`,
`1 / (12 * t + 1) < binetMu t`. -/
theorem one_div_twelve_mul_add_one_lt_binetMu {t : ℝ} (ht : 1 ≤ t) :
    1 / (12 * t + 1) < binetMu t := by
  have ht_pos : 0 < t := by linarith
  have h2 := neg_one_pow_mul_binetMu_sub_sum_pos ht_pos 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    mul_zero, mul_one, Nat.reduceAdd, Nat.reduceMul, pow_one, bernoulli_two, bernoulli_four] at h2
  norm_num at h2
  have h2' : 1 / (12 * t) - 1 / (360 * t ^ 3) < binetMu t := by
    have heq : 6⁻¹ / (2 * t) + -(30⁻¹) / (12 * t ^ 3) =
        1 / (12 * t) - 1 / (360 * t ^ 3) := by ring
    linarith
  have halg : 1 / (12 * t + 1) < 1 / (12 * t) - 1 / (360 * t ^ 3) := by
    have hdiff : (1 / (12 * t) - 1 / (360 * t ^ 3)) - 1 / (12 * t + 1) =
        (30 * t ^ 2 - 12 * t - 1) / (360 * t ^ 3 * (12 * t + 1)) := by
      field_simp [ht_pos.ne', (by positivity : 12 * t + 1 ≠ 0)]
      ring
    have hnum : 0 < 30 * t ^ 2 - 12 * t - 1 := by nlinarith
    have hden : 0 < 360 * t ^ 3 * (12 * t + 1) := by positivity
    linarith [div_pos hnum hden]
  exact halg.trans h2'

/-- **Robbins's continuous multiplicative lower bound** for Euler's Gamma function (`1 ≤ t`):
`√(2 * π) * t ^ (t - 1 / 2) * exp (-t) * exp (1 / (12 * t + 1)) < Gamma t`. -/
theorem sqrt_two_pi_mul_rpow_exp_lt_Gamma {t : ℝ} (ht : 1 ≤ t) :
    sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * exp (-t) * exp (1 / (12 * t + 1)) < Gamma t := by
  have ht_pos : 0 < t := by linarith
  have hlog : (t - 1 / 2) * log t - t + log (2 * Real.pi) / 2 + 1 / (12 * t + 1) <
      log (Gamma t) := by
    rw [log_Gamma_eq_binetMu ht_pos]
    linarith [one_div_twelve_mul_add_one_lt_binetMu ht]
  have hexp := exp_lt_exp.mpr hlog
  rwa [exp_add, exp_stirling_rpow_eq ht_pos, exp_log (Gamma_pos_of_pos ht_pos)] at hexp

/-! ### Unit-ball Gamma-ratio algebraic simplifications and lower bounds -/

private theorem stirling_half_add_one_num_factor (m : ℕ) :
    sqrt (2 * Real.pi) * (((m : ℝ) + 2) / 2) ^ (((m : ℝ) + 1) / 2) *
        exp (-(((m : ℝ) + 2) / 2)) =
      sqrt (Real.pi * ((m : ℝ) + 2)) / exp 1 *
        (((m : ℝ) + 2) ^ ((m : ℝ) / 2) / (2 : ℝ) ^ ((m : ℝ) / 2)) *
        (exp 1 ^ ((m : ℝ) / 2))⁻¹ := by
  have hm2 : 0 < ((m : ℝ) + 2) / 2 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hpow : (((m : ℝ) + 2) / 2) ^ (((m : ℝ) + 1) / 2) =
      sqrt (((m : ℝ) + 2) / 2) * (((m : ℝ) + 2) / 2) ^ ((m : ℝ) / 2) := by
    rw [show (((m : ℝ) + 1) / 2) = (1 / 2 : ℝ) + (m : ℝ) / 2 by ring,
      rpow_add hm2, sqrt_eq_rpow]
  have hdiv_rpow : (((m : ℝ) + 2) / 2) ^ ((m : ℝ) / 2) =
      ((m : ℝ) + 2) ^ ((m : ℝ) / 2) / (2 : ℝ) ^ ((m : ℝ) / 2) :=
    div_rpow hm2_pos.le zero_le_two _
  have hsqrt : sqrt (2 * Real.pi) * sqrt (((m : ℝ) + 2) / 2) =
      sqrt (Real.pi * ((m : ℝ) + 2)) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    ring
  have hexp : exp (-(((m : ℝ) + 2) / 2)) = (exp 1)⁻¹ * (exp 1 ^ ((m : ℝ) / 2))⁻¹ := by
    rw [show -(((m : ℝ) + 2) / 2) = -1 + -((m : ℝ) / 2) by ring, exp_add, exp_neg 1]
    congr 1
    rw [← rpow_neg (exp_pos 1).le, ← exp_one_rpow]
  rw [hpow, hdiv_rpow, hexp]
  calc (sqrt (2 * Real.pi) * (sqrt (((m : ℝ) + 2) / 2) *
        (((m : ℝ) + 2) ^ ((m : ℝ) / 2) / (2 : ℝ) ^ ((m : ℝ) / 2)))) *
      ((exp 1)⁻¹ * (exp 1 ^ ((m : ℝ) / 2))⁻¹)
      = (sqrt (2 * Real.pi) * sqrt (((m : ℝ) + 2) / 2)) / exp 1 *
        (((m : ℝ) + 2) ^ ((m : ℝ) / 2) / (2 : ℝ) ^ ((m : ℝ) / 2)) *
        (exp 1 ^ ((m : ℝ) / 2))⁻¹ := by ring
    _ = sqrt (Real.pi * ((m : ℝ) + 2)) / exp 1 *
        (((m : ℝ) + 2) ^ ((m : ℝ) / 2) / (2 : ℝ) ^ ((m : ℝ) / 2)) *
        (exp 1 ^ ((m : ℝ) / 2))⁻¹ := by rw [hsqrt]

private theorem two_pi_exp_neg_half_rpow_eq (m : ℕ) :
    (2 * Real.pi * exp 1) ^ (-((m : ℝ) / 2)) =
      ((2 : ℝ) ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2) * exp 1 ^ ((m : ℝ) / 2))⁻¹ := by
  rw [rpow_neg (by positivity), mul_rpow (by positivity) (exp_pos 1).le,
    mul_rpow zero_le_two pi_pos.le]

/-- Algebraic simplification of the Stirling lower bound for `Gamma ((m + 2) / 2)` divided by
`π ^ (m / 2) * (√m) ^ m` (`1 ≤ m`). -/
theorem stirling_half_add_one_div_pi_mul_sqrt_pow_eq {m : ℕ} (hm : 1 ≤ m) :
    sqrt (2 * Real.pi) * (((m : ℝ) + 2) / 2) ^ (((m : ℝ) + 1) / 2) *
        exp (-(((m : ℝ) + 2) / 2)) / (Real.pi ^ ((m : ℝ) / 2) * Real.sqrt m ^ m) =
      sqrt (Real.pi * ((m : ℝ) + 2)) / exp 1 * (((m : ℝ) + 2) / m) ^ ((m : ℝ) / 2) *
        (2 * Real.pi * exp 1) ^ (-((m : ℝ) / 2)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hsqrt_pow : Real.sqrt m ^ m = (m : ℝ) ^ ((m : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hm_pos.le]
    congr 1
    ring
  have hratio_rpow : (((m : ℝ) + 2) / m) ^ ((m : ℝ) / 2) =
      ((m : ℝ) + 2) ^ ((m : ℝ) / 2) / (m : ℝ) ^ ((m : ℝ) / 2) :=
    div_rpow hm2_pos.le hm_pos.le _
  rw [stirling_half_add_one_num_factor, hsqrt_pow, hratio_rpow, two_pi_exp_neg_half_rpow_eq]
  have h2 : (2 : ℝ) ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hpi : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hm_r : (m : ℝ) ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hm_pos _).ne'
  have he : exp 1 ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos (exp_pos 1) _).ne'
  field_simp [h2, hpi, hm_r, he]

/-- Algebraic simplification of the Stirling lower bound for `Gamma ((m + 2) / 2)` divided by
`π ^ (m / 2) * (m + 2) ^ (m / 2)` (`m : ℕ`). -/
theorem stirling_half_add_one_div_pi_mul_add_two_eq (m : ℕ) :
    sqrt (2 * Real.pi) * (((m : ℝ) + 2) / 2) ^ (((m : ℝ) + 1) / 2) *
        exp (-(((m : ℝ) + 2) / 2)) /
          (Real.pi ^ ((m : ℝ) / 2) * ((m : ℝ) + 2) ^ ((m : ℝ) / 2)) =
      sqrt (Real.pi * ((m : ℝ) + 2)) / exp 1 * (2 * Real.pi * exp 1) ^ (-((m : ℝ) / 2)) := by
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  rw [stirling_half_add_one_num_factor, two_pi_exp_neg_half_rpow_eq]
  have h2 : (2 : ℝ) ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hpi : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hm2_r : ((m : ℝ) + 2) ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hm2_pos _).ne'
  have he : exp 1 ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos (exp_pos 1) _).ne'
  field_simp [h2, hpi, hm2_r, he]

/-- Algebraic simplification of the Stirling lower bound for `Gamma ((m + 2) / 2)` divided by
`π ^ (m / 2) * (m / 2) ^ (m / 2)` (`1 ≤ m`). -/
theorem stirling_half_add_one_div_pi_mul_half_pow_eq {m : ℕ} (hm : 1 ≤ m) :
    sqrt (2 * Real.pi) * (((m : ℝ) + 2) / 2) ^ (((m : ℝ) + 1) / 2) *
        exp (-(((m : ℝ) + 2) / 2)) /
          (Real.pi ^ ((m : ℝ) / 2) * ((m : ℝ) / 2) ^ ((m : ℝ) / 2)) =
      sqrt (Real.pi * ((m : ℝ) + 2)) / exp 1 * (((m : ℝ) + 2) / m) ^ ((m : ℝ) / 2) *
        (Real.pi * exp 1) ^ (-((m : ℝ) / 2)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hhalf_rpow : ((m : ℝ) / 2) ^ ((m : ℝ) / 2) =
      (m : ℝ) ^ ((m : ℝ) / 2) / (2 : ℝ) ^ ((m : ℝ) / 2) :=
    div_rpow hm_pos.le zero_le_two _
  have hratio_rpow : (((m : ℝ) + 2) / m) ^ ((m : ℝ) / 2) =
      ((m : ℝ) + 2) ^ ((m : ℝ) / 2) / (m : ℝ) ^ ((m : ℝ) / 2) :=
    div_rpow hm2_pos.le hm_pos.le _
  have hbase_rpow : (Real.pi * exp 1) ^ (-((m : ℝ) / 2)) =
      (Real.pi ^ ((m : ℝ) / 2) * exp 1 ^ ((m : ℝ) / 2))⁻¹ := by
    rw [rpow_neg (by positivity), mul_rpow pi_pos.le (exp_pos 1).le]
  rw [stirling_half_add_one_num_factor, hhalf_rpow, hratio_rpow, hbase_rpow]
  have h2 : (2 : ℝ) ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hpi : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hm_r : (m : ℝ) ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hm_pos _).ne'
  have he : exp 1 ^ ((m : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos (exp_pos 1) _).ne'
  field_simp [h2, hpi, hm_r, he]

/-- **Strict unit-ball Gamma-ratio lower bound** (`1 ≤ m`):
`(2 * π * e) ^ (-m / 2) < Gamma ((m + 2) / 2) / (π ^ (m / 2) * (√m) ^ m)`. -/
theorem Gamma_half_add_one_div_pi_rpow_gt {m : ℕ} (hm : 1 ≤ m) :
    (2 * Real.pi * exp 1) ^ (-((m : ℝ) / 2)) <
      Gamma (((m : ℝ) + 2) / 2) / (Real.pi ^ ((m : ℝ) / 2) * Real.sqrt m ^ m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : (0 : ℝ) < ((m : ℝ) + 2) / 2 := by positivity
  have hst := sqrt_two_pi_mul_rpow_lt_Gamma ht
  have hden : (0 : ℝ) < Real.pi ^ ((m : ℝ) / 2) * Real.sqrt m ^ m := by positivity
  have hdiv : sqrt (2 * Real.pi) * (((m : ℝ) + 2) / 2) ^ (((m : ℝ) + 2) / 2 - 1 / 2) *
      exp (-(((m : ℝ) + 2) / 2)) / (Real.pi ^ ((m : ℝ) / 2) * Real.sqrt m ^ m) <
      Gamma (((m : ℝ) + 2) / 2) / (Real.pi ^ ((m : ℝ) / 2) * Real.sqrt m ^ m) :=
    div_lt_div_of_pos_right hst hden
  rw [show ((m : ℝ) + 2) / 2 - 1 / 2 = ((m : ℝ) + 1) / 2 by ring,
    stirling_half_add_one_div_pi_mul_sqrt_pow_eq hm] at hdiv
  have hfac1 : 1 < sqrt (Real.pi * ((m : ℝ) + 2)) / exp 1 := by
    rw [one_lt_div (exp_pos 1), lt_sqrt (exp_pos 1).le]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpi : 3 < Real.pi := pi_gt_three
    have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    nlinarith [(exp_pos 1).le]
  have hfac2 : 1 < (((m : ℝ) + 2) / m) ^ ((m : ℝ) / 2) := by
    refine one_lt_rpow ?_ (by positivity)
    rw [one_lt_div hm_pos]
    linarith
  have hprod : 1 < sqrt (Real.pi * ((m : ℝ) + 2)) / exp 1 *
      (((m : ℝ) + 2) / m) ^ ((m : ℝ) / 2) := by
    nlinarith
  have hbase_pos : 0 < (2 * Real.pi * exp 1) ^ (-((m : ℝ) / 2)) := by positivity
  have hmul : (2 * Real.pi * exp 1) ^ (-((m : ℝ) / 2)) <
      sqrt (Real.pi * ((m : ℝ) + 2)) / exp 1 * (((m : ℝ) + 2) / m) ^ ((m : ℝ) / 2) *
        (2 * Real.pi * exp 1) ^ (-((m : ℝ) / 2)) := by
    simpa [one_mul] using mul_lt_mul_of_pos_right hprod hbase_pos
  exact hmul.trans hdiv

/-- **Unit-ball Gamma-ratio lower bound** (`m : ℕ`):
`(2 * π * e) ^ (-m / 2) ≤ Gamma ((m + 2) / 2) / (π ^ (m / 2) * (√m) ^ m)`. -/
theorem Gamma_half_add_one_div_pi_rpow_ge (m : ℕ) :
    (2 * Real.pi * exp 1) ^ (-((m : ℝ) / 2)) ≤
      Gamma (((m : ℝ) + 2) / 2) / (Real.pi ^ ((m : ℝ) / 2) * Real.sqrt m ^ m) := by
  by_cases hm : m = 0
  · subst hm
    norm_num [Gamma_one]
  · exact (Gamma_half_add_one_div_pi_rpow_gt (Nat.one_le_iff_ne_zero.mpr hm)).le

/-- **Strict unit-ball Gamma-ratio lower bound with `(m + 2) ^ (m / 2)` scaling** (`m : ℕ`):
`√(π * (m + 2)) / e * (2 * π * e) ^ (-m / 2) <
Gamma ((m + 2) / 2) / (π ^ (m / 2) * (m + 2) ^ (m / 2))`. -/
theorem Gamma_half_add_one_div_pi_mul_add_two_rpow_gt (m : ℕ) :
    sqrt (Real.pi * ((m : ℝ) + 2)) / exp 1 * (2 * Real.pi * exp 1) ^ (-((m : ℝ) / 2)) <
      Gamma (((m : ℝ) + 2) / 2) / (Real.pi ^ ((m : ℝ) / 2) * ((m : ℝ) + 2) ^ ((m : ℝ) / 2)) := by
  have ht : (0 : ℝ) < ((m : ℝ) + 2) / 2 := by positivity
  have hst := sqrt_two_pi_mul_rpow_lt_Gamma ht
  have hden : (0 : ℝ) < Real.pi ^ ((m : ℝ) / 2) * ((m : ℝ) + 2) ^ ((m : ℝ) / 2) := by positivity
  have hdiv := div_lt_div_of_pos_right hst hden
  rw [show ((m : ℝ) + 2) / 2 - 1 / 2 = ((m : ℝ) + 1) / 2 by ring,
    stirling_half_add_one_div_pi_mul_add_two_eq m] at hdiv
  exact hdiv

/-! ### Non-tautology and boundary witnesses -/

/-- Specialization of `Real.sqrt_two_pi_mul_rpow_lt_Gamma` at `t = 1`: `√(2 * π) * e⁻¹ < 1`. -/
theorem stirling_lower_witness_one : sqrt (2 * Real.pi) * exp (-1) < 1 := by
  have h := sqrt_two_pi_mul_rpow_lt_Gamma one_pos
  simpa [Gamma_one] using h

/-- Specialization of `Real.sqrt_two_pi_mul_rpow_lt_Gamma` at `t = 1 / 2`:
`√(2 * π) * exp (-(1 / 2)) < √π`. -/
theorem stirling_lower_witness_one_half :
    sqrt (2 * Real.pi) * exp (-(1 / 2)) < sqrt Real.pi := by
  have h := sqrt_two_pi_mul_rpow_lt_Gamma (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Gamma_one_half_eq] at h
  simpa using h

/-- Exact value of `Real.Gamma` at `-1 / 2`: `Gamma (-1 / 2) = -2 * √π`. -/
theorem Gamma_neg_one_half_eq : Gamma (-1 / 2) = -2 * sqrt Real.pi := by
  have hrec := Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Gamma_one_half_eq] at hrec
  linarith

/-- Negative-argument witness showing `0 < t` is essential in Stirling's Gamma lower bound:
`Gamma (-1 / 2) < 0`. -/
theorem Gamma_neg_one_half_neg : Gamma (-1 / 2) < 0 := by
  rw [Gamma_neg_one_half_eq]
  have hpi : 0 < sqrt Real.pi := sqrt_pos.mpr pi_pos
  linarith

/-- Sharpness witness showing the exponential decay factor `exp (-t)` cannot be dropped from
Stirling's lower bound: at `t = 2`, `Gamma 2 = 1 < √(2 * π) * 2 ^ (3 / 2)`. -/
theorem Gamma_two_lt_sqrt_two_pi_mul_rpow :
    Gamma 2 < sqrt (2 * Real.pi) * (2 : ℝ) ^ (3 / 2 : ℝ) := by
  have hG2 : Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, one_mul, Gamma_one]
  rw [hG2]
  have hsqrt : (2 : ℝ) < sqrt (2 * Real.pi) := by
    rw [lt_sqrt (by norm_num)]
    linarith [pi_gt_three]
  have hpow : (1 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) :=
    one_lt_rpow one_lt_two (by norm_num)
  nlinarith

end Real
