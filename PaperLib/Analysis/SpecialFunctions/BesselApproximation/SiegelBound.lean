/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselProduct
public import PaperLib.Analysis.SpecialFunctions.CentralBinom

import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rayleigh–Kishore Majorants, Turning-Point Monotonicity, and Siegel's Bound

This module develops Siegel's sub-turning-point exponential bound and Watson's first turning-point
monotonicity theorem for Bessel functions of the first kind `Real.besselJ` via Rayleigh–Kishore
majorization of the logarithmic derivative of the normalized entire Bessel factor against
square-root Catalan generating series:

1. **Siegel's exponent function (`Real.siegelPsi`)**:
   `ψ(p) = log p + √(1 - p^2) - log (1 + √(1 - p^2))`, its continuity on `(0, 1]`, derivative
   `ψ'(p) = √(1 - p^2) / p > 0` on `(0, 1)`, strict monotonicity and negativity on `(0, 1)`,
   elementary upper bounds `ψ(p) ≤ log p + 1 - log 2` and `exp(ψ(p)) ≤ e p / 2` on `(0, 1]`, and
   logarithmic divergence `lim_{p → 0⁺} ψ(p) = -∞`.
2. **Square-root majorant series (`Real.besselSqrtMajorantCoeff`) and Rayleigh–Kishore dominance**:
   `d_n(a) = c_{n - 1} / (2 n) * a ^ (1 - 2 n)` (`n ≥ 1`, `d_0(a) = 0`), its generating series
   `∑_{n = 0}^∞ d_n(a) w^n = a - √(a^2 - w)` on `|w| < a^2`, quadratic convolution recursion
   `d_n(a) = (2 a)⁻¹ ∑_{m = 1}^{n - 1} d_m(a) d_{n - m}(a)` (`n ≥ 2`), and dominance
   `2 σ_n(ν) ≤ d_n(a)` for `ν > -1` and `0 < a ≤ ν + 1` (with strict inequalities at `n = 1` for
   `a < ν + 1` and at `n = 2` for `a = ν + 1`).
3. **Watson's turning-point enclosure and strict monotonicity**:
   `ν + 1 ≤ j_{ν, 1}` (`ν > -1`), `√(ν (ν + 2)) < j_{ν, 1}` (`ν > 0`), positivity of `J_ν(x)` and
   `J_ν'(x)` on `(0, √(ν (ν + 2))]`, and `StrictMonoOn (besselJ ν) (Icc 0 √(ν (ν + 2)))`.
4. **Siegel's exponential bound and concrete witnesses**:
   `0 < J_ν(ν p) ≤ J_ν(ν) exp(ν ψ(p))` on `(0, 1]` (strict on `(0, 1)`), integer-order bounds
   `|J_n(n p)| ≤ exp(n ψ(p))` (`n ≥ 1`) and `|J_k(x)| ≤ exp(|k| ψ(x / |k|))` (`k ∈ ℤ \ {0}`,
   `0 < x ≤ |k|`), a concrete strict witness at `n = 1, p = 1 / 2`, and sharpness counterexamples
   at `ν = 0` and `ν = -1 / 2`.

## Main declarations

* `Real.siegelPsi`, `Real.siegelPsi_def`, `Real.siegelPsi_one`, `Real.continuousOn_siegelPsi`,
  `Real.hasDerivAt_siegelPsi`, `Real.deriv_siegelPsi`, `Real.deriv_siegelPsi_pos`,
  `Real.strictMonoOn_siegelPsi`, `Real.siegelPsi_neg`, `Real.siegelPsi_nonpos`,
  `Real.siegelPsi_le_log_add_one_sub_log_two`, `Real.exp_siegelPsi_le`,
  `Real.tendsto_siegelPsi_nhdsGT_zero`: Siegel's exponent function and its calculus and bounds.
* `Real.besselSqrtMajorantCoeff`, `Real.besselSqrtMajorantCoeff_def`,
  `Real.besselSqrtMajorantCoeff_zero`, `Real.besselSqrtMajorantCoeff_succ`,
  `Real.besselSqrtMajorantCoeff_one`, `Real.besselSqrtMajorantCoeff_two`,
  `Real.besselSqrtMajorantCoeff_pos`, `Real.hasSum_besselSqrtMajorantCoeff`,
  `Real.besselSqrtMajorantCoeff_rec`, `Real.two_mul_besselRayleighSum_le`,
  `Real.two_mul_besselRayleighSum_one_lt`, `Real.two_mul_besselRayleighSum_two_lt`: square-root
  majorant coefficients, generating series, quadratic recursion, and Rayleigh–Kishore dominance.
* `Real.nu_add_one_le_besselJOrderZero_one`, `Real.sqrt_mul_add_two_lt_besselJOrderZero_one`,
  `Real.besselJ_pos_of_le_sqrt_mul_add_two`, `Real.deriv_besselJ_pos_of_le_sqrt_mul_add_two`,
  `Real.strictMonoOn_besselJ_Icc_sqrt`: Watson's first-zero lower bound and sub-turning-point
  strict monotonicity.
* `Real.besselJ_mul_pos_of_le_one`, `Real.besselJ_lt_mul_exp_siegelPsi`,
  `Real.besselJ_le_mul_exp_siegelPsi`, `Real.abs_besselJ_natCast_mul_le_exp_siegelPsi`,
  `Real.abs_besselJ_intCast_le_exp_siegelPsi`: Siegel's exponential inequalities for positive real
  orders and nonzero integer orders.
* `Real.besselJ_one_one_half_lt_exp_siegelPsi`, `Real.deriv_besselJ_zero_one_neg`,
  `Real.besselJ_zero_one_half_gt_exp_siegelPsi`, `Real.besselJ_neg_one_half_gt_exp_siegelPsi`:
  concrete non-vacuity and hypothesis-sharpness witnesses.

## References

* Paul G. Beckman, Michael O’Neil, *A Nonuniform Fast Hankel Transform*, arXiv:2411.09583 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Nat Topology Real

namespace Real

/-! ### 1. Siegel's exponent function and calculus on `(0, 1]` -/

/-- **Siegel's exponent function** `ψ(p) = log p + √(1 - p^2) - log (1 + √(1 - p^2))`. -/
def siegelPsi (p : ℝ) : ℝ :=
  Real.log p + Real.sqrt (1 - p ^ 2) - Real.log (1 + Real.sqrt (1 - p ^ 2))

/-- Defining formula for `Real.siegelPsi`. -/
theorem siegelPsi_def (p : ℝ) :
    siegelPsi p = Real.log p + Real.sqrt (1 - p ^ 2) - Real.log (1 + Real.sqrt (1 - p ^ 2)) := by
  rfl

/-- Endpoint value `ψ(1) = 0` for `Real.siegelPsi`. -/
@[simp, grind =]
theorem siegelPsi_one : siegelPsi 1 = 0 := by
  simp [siegelPsi_def]

/-- Continuity of `Real.siegelPsi` on `(0, 1]`. -/
theorem continuousOn_siegelPsi : ContinuousOn siegelPsi (Set.Ioc 0 1) := by
  have h1 : ContinuousOn Real.log (Set.Ioc 0 1) :=
    continuousOn_log.mono fun _ hp ↦ Set.mem_compl_singleton_iff.mpr hp.1.ne'
  have h2 : ContinuousOn (fun p : ℝ ↦ Real.sqrt (1 - p ^ 2)) (Set.Ioc 0 1) :=
    (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
  have h3 : ContinuousOn (fun p : ℝ ↦ Real.log (1 + Real.sqrt (1 - p ^ 2))) (Set.Ioc 0 1) :=
    (continuousOn_const.add h2).log fun p _ ↦ by
      dsimp only [Pi.add_apply]
      linarith [Real.sqrt_nonneg (1 - p ^ 2)]
  exact (h1.add h2).sub h3

/-- Derivative `ψ'(p) = √(1 - p^2) / p` of `Real.siegelPsi` at every `p ∈ (0, 1)`. -/
theorem hasDerivAt_siegelPsi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt siegelPsi (Real.sqrt (1 - p ^ 2) / p) p := by
  have h1p : 0 < 1 - p ^ 2 := by nlinarith
  set s := Real.sqrt (1 - p ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1p
  have hs_sq : s ^ 2 = 1 - p ^ 2 := Real.sq_sqrt h1p.le
  have h1s_pos : 0 < 1 + s := by linarith
  have hq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * p)) p := by
    simpa using (hasDerivAt_pow 2 p).const_sub 1
  have hds : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (-p / s) p :=
    (hq.sqrt h1p.ne').congr_deriv (by dsimp only [s]; field_simp [hs_pos.ne'])
  have hdlog1 : HasDerivAt Real.log p⁻¹ p := Real.hasDerivAt_log hp0.ne'
  have hdlog2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.sqrt (1 - t ^ 2)))
      ((-p / s) / (1 + s)) p :=
    (hds.const_add 1).log h1s_pos.ne'
  refine (((hdlog1.add hds).sub hdlog2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hp_sq : p ^ 2 = 1 - s ^ 2 := by linarith [hs_sq]
  field_simp [hp0.ne', hs_pos.ne', h1s_pos.ne']
  rw [hp_sq]
  ring

/-- Pointwise derivative `deriv siegelPsi p = √(1 - p^2) / p` for `0 < p < 1`. -/
theorem deriv_siegelPsi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv siegelPsi p = Real.sqrt (1 - p ^ 2) / p :=
  (hasDerivAt_siegelPsi hp0 hp1).deriv

/-- Strict positivity `0 < deriv siegelPsi p` for `0 < p < 1`. -/
theorem deriv_siegelPsi_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < deriv siegelPsi p := by
  rw [deriv_siegelPsi hp0 hp1]
  exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) hp0

/-- `Real.siegelPsi` is strictly increasing on `(0, 1]`. -/
theorem strictMonoOn_siegelPsi : StrictMonoOn siegelPsi (Set.Ioc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) continuousOn_siegelPsi fun p hp ↦ ?_
  rw [interior_Ioc] at hp
  exact deriv_siegelPsi_pos hp.1 hp.2

/-- Strict negativity `siegelPsi p < 0` for `0 < p < 1`. -/
theorem siegelPsi_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : siegelPsi p < 0 := by
  simpa only [siegelPsi_one] using strictMonoOn_siegelPsi ⟨hp0, hp1.le⟩ ⟨zero_lt_one, le_rfl⟩ hp1

/-- Nonpositivity `siegelPsi p ≤ 0` for `0 < p ≤ 1`. -/
theorem siegelPsi_nonpos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : siegelPsi p ≤ 0 := by
  simpa only [siegelPsi_one] using
    strictMonoOn_siegelPsi.monotoneOn ⟨hp0, hp1⟩ ⟨zero_lt_one, le_rfl⟩ hp1

/-- Elementary logarithmic upper bound `siegelPsi p ≤ log p + 1 - log 2` on `(0, 1]`. -/
theorem siegelPsi_le_log_add_one_sub_log_two {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    siegelPsi p ≤ Real.log p + 1 - Real.log 2 := by
  have hp_sq_pos : 0 < p ^ 2 := sq_pos_of_pos hp0
  have hp_sq_le : p ^ 2 ≤ 1 := by nlinarith
  set s := Real.sqrt (1 - p ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h1s_pos : 0 < 1 + s := by linarith
  have hquot_ne : 2 / (1 + s) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq h1s_pos.ne']
    linarith
  have hlog : Real.log (2 / (1 + s)) < 2 / (1 + s) - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) hquot_ne
  rw [Real.log_div two_ne_zero h1s_pos.ne'] at hlog
  have hdiv : 2 / (1 + s) - 1 ≤ 1 - s := by
    rw [show 2 / (1 + s) - 1 = (1 - s) / (1 + s) by field_simp [h1s_pos.ne']; ring]
    exact div_le_self (by linarith) (by linarith)
  rw [siegelPsi_def]
  linarith

/-- Elementary exponential upper bound `exp (siegelPsi p) ≤ exp 1 * p / 2` on `(0, 1]`. -/
theorem exp_siegelPsi_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Real.exp (siegelPsi p) ≤ Real.exp 1 * p / 2 := by
  calc Real.exp (siegelPsi p)
      ≤ Real.exp (Real.log p + 1 - Real.log 2) :=
        Real.exp_le_exp.mpr (siegelPsi_le_log_add_one_sub_log_two hp0 hp1)
    _ = Real.exp 1 * p / 2 := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log hp0, Real.exp_log two_pos, mul_comm]

/-- Logarithmic divergence `lim_{p → 0⁺} siegelPsi p = -∞`. -/
theorem tendsto_siegelPsi_nhdsGT_zero :
    Filter.Tendsto siegelPsi (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have hlog : Tendsto (fun p : ℝ ↦ Real.log p + (1 - Real.log 2)) (𝓝[>] 0) atBot :=
    (Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ hp ↦ ne_of_gt hp)).atBot_add
      tendsto_const_nhds
  refine tendsto_atBot_mono' (𝓝[>] 0) ?_ hlog
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  simpa only [add_sub_assoc] using siegelPsi_le_log_add_one_sub_log_two hp.1 hp.2.le

/-! ### 2. Square-root majorant series and Rayleigh–Kishore dominance -/

/-- Square-root generating series coefficients `d_n(a)` (`d_0(a) = 0` and
`d_{m + 1}(a) = c_m / (2 (m + 1)) * a ^ (1 - 2 (m + 1))` for `m : ℕ`), generating
`a - √(a^2 - w)` on `|w| < a^2`. -/
def besselSqrtMajorantCoeff (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => centralBinomHalf m / (2 * (m + 1 : ℝ)) * a ^ (1 - 2 * (m + 1 : ℤ))

/-- Defining formula for `Real.besselSqrtMajorantCoeff`. -/
theorem besselSqrtMajorantCoeff_def (a : ℝ) (n : ℕ) :
    besselSqrtMajorantCoeff a n = match n with
      | 0 => 0
      | m + 1 => centralBinomHalf m / (2 * (m + 1 : ℝ)) * a ^ (1 - 2 * (m + 1 : ℤ)) := by
  cases n <;> rfl

/-- Vanishing at index zero: `besselSqrtMajorantCoeff a 0 = 0`. -/
@[simp, grind =]
theorem besselSqrtMajorantCoeff_zero (a : ℝ) : besselSqrtMajorantCoeff a 0 = 0 := by rfl

/-- Formula at positive indices `m + 1`:
`besselSqrtMajorantCoeff a (m + 1) = c_m / (2 (m + 1)) * a ^ (1 - 2 (m + 1))`. -/
@[grind =]
theorem besselSqrtMajorantCoeff_succ (a : ℝ) (m : ℕ) :
    besselSqrtMajorantCoeff a (m + 1) =
      centralBinomHalf m / (2 * (m + 1 : ℝ)) * a ^ (1 - 2 * (m + 1 : ℤ)) := by rfl

/-- First coefficient `besselSqrtMajorantCoeff a 1 = (2 * a)⁻¹`. -/
@[simp, grind =]
theorem besselSqrtMajorantCoeff_one (a : ℝ) : besselSqrtMajorantCoeff a 1 = (2 * a)⁻¹ := by
  rw [besselSqrtMajorantCoeff_succ, centralBinomHalf_zero]
  norm_num
  ring

/-- Second coefficient `besselSqrtMajorantCoeff a 2 = (8 * a ^ 3)⁻¹`. -/
theorem besselSqrtMajorantCoeff_two (a : ℝ) : besselSqrtMajorantCoeff a 2 = (8 * a ^ 3)⁻¹ := by
  rw [besselSqrtMajorantCoeff_succ, centralBinomHalf_one]
  norm_num
  ring

/-- Strict positivity `0 < besselSqrtMajorantCoeff a n` for `a > 0` and `n ≥ 1`. -/
theorem besselSqrtMajorantCoeff_pos {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    0 < besselSqrtMajorantCoeff a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [besselSqrtMajorantCoeff_succ]
  exact mul_pos (div_pos (centralBinomHalf_pos m) (by positivity)) (zpow_pos ha _)

/-- **Square-root generating series**: for `a > 0` and `|w| < a^2`,
`∑_{n = 0}^∞ d_n(a) w^n = a - √(a^2 - w)`. -/
theorem hasSum_besselSqrtMajorantCoeff {a w : ℝ} (ha : 0 < a) (hw : |w| < a ^ 2) :
    HasSum (fun n : ℕ ↦ besselSqrtMajorantCoeff a n * w ^ n) (a - Real.sqrt (a ^ 2 - w)) := by
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
  have hr : |-w / a ^ 2| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos ha2_pos, div_lt_one ha2_pos]
    exact hw
  have hnewt := (hasSum_ringChoose_one_half_mul_pow hr).mul_left (-a)
  have hsqrt : -a * Real.sqrt (1 + -w / a ^ 2) = -Real.sqrt (a ^ 2 - w) := by
    have h1 : Real.sqrt (a ^ 2) * Real.sqrt (1 + -w / a ^ 2) = Real.sqrt (a ^ 2 - w) := by
      rw [← Real.sqrt_mul (sq_nonneg a)]
      congr 1
      field_simp [ha2_pos.ne']
      ring
    rw [Real.sqrt_sq ha.le] at h1
    linarith
  rw [hsqrt] at hnewt
  refine ((hasSum_ite_eq 0 a).add hnewt).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, besselSqrtMajorantCoeff_succ,
      choose_one_half_succ]
    have hneg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hpow_w : (-w / a ^ 2) ^ (m + 1) =
        (-1 : ℝ) ^ (m + 1) * w ^ (m + 1) * a ^ (-2 * (m + 1 : ℤ)) := by
      rw [div_eq_mul_inv, show -w = (-1 : ℝ) * w by ring, mul_pow, mul_pow,
        ← zpow_natCast (a ^ 2)⁻¹, inv_zpow, ← zpow_natCast a 2, ← zpow_mul, ← zpow_neg]
      congr 1
    have hzpow : a * a ^ (-2 * (m + 1 : ℤ)) = a ^ (1 - 2 * (m + 1 : ℤ)) := by
      nth_rw 1 [← zpow_one a]
      rw [← zpow_add₀ ha.ne']
      congr 1
    rw [hpow_w]
    symm
    calc -a * ((-1 : ℝ) ^ m * centralBinomHalf m / (2 * (m + 1 : ℝ)) *
            ((-1 : ℝ) ^ (m + 1) * w ^ (m + 1) * a ^ (-2 * (m + 1 : ℤ))))
        = -((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1)) * (centralBinomHalf m / (2 * (m + 1 : ℝ))) *
            (a * a ^ (-2 * (m + 1 : ℤ))) * w ^ (m + 1) := by ring
      _ = centralBinomHalf m / (2 * (m + 1 : ℝ)) * a ^ (1 - 2 * (m + 1 : ℤ)) * w ^ (m + 1) := by
          rw [hneg, neg_neg, one_mul, hzpow]

private lemma sum_range_centralBinomHalf_div_mul (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        centralBinomHalf j / (2 * (j + 1 : ℝ)) * centralBinomHalf (k - j) =
      centralBinomHalf (k + 1) := by
  have hcongr : ∑ j ∈ Finset.range (k + 1),
        centralBinomHalf j / (2 * (j + 1 : ℝ)) * centralBinomHalf (k - j) =
      (∑ j ∈ Finset.range (k + 1), centralBinomHalf j * centralBinomHalf (k - j)) -
        ∑ j ∈ Finset.range (k + 1),
          centralBinomHalf (j + 1) * centralBinomHalf (k + 1 - (j + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_sub_add_right, ← centralBinomHalf_sub_succ, sub_mul]
  have h1 := sum_range_centralBinomHalf_mul k
  have h2 := sum_range_centralBinomHalf_mul (k + 1)
  rw [Finset.sum_range_succ', Nat.sub_zero, centralBinomHalf_zero, one_mul] at h2
  linarith

/-- **Quadratic convolution recursion** for `Real.besselSqrtMajorantCoeff`: for `a > 0` and
`n ≥ 2`, `d_n(a) = (2 * a)⁻¹ * ∑ m ∈ Finset.Ico 1 n, d_m(a) * d_{n - m}(a)`. -/
theorem besselSqrtMajorantCoeff_rec {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) :
    besselSqrtMajorantCoeff a n =
      (2 * a)⁻¹ * ∑ m ∈ Finset.Ico 1 n,
        besselSqrtMajorantCoeff a m * besselSqrtMajorantCoeff a (n - m) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have hmap : Finset.Ico 1 (k + 2) =
      (Finset.range (k + 1)).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨j, hj, hjm⟩ ↦ by omega⟩
  rw [hmap, Finset.sum_map]
  have hterms : ∑ j ∈ Finset.range (k + 1),
        besselSqrtMajorantCoeff a (j + 1) * besselSqrtMajorantCoeff a (k + 2 - (j + 1)) =
      a ^ (2 - 2 * ((k : ℤ) + 2)) * ∑ j ∈ Finset.range (k + 1),
        (centralBinomHalf j / (2 * (j + 1 : ℝ))) *
          (centralBinomHalf (k - j) / (2 * ((k - j : ℕ) + 1 : ℝ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 2 - (j + 1) = (k - j) + 1 by omega, besselSqrtMajorantCoeff_succ,
      besselSqrtMajorantCoeff_succ]
    have hzpow : a ^ (1 - 2 * (j + 1 : ℤ)) * a ^ (1 - 2 * (((k - j : ℕ) : ℤ) + 1)) =
        a ^ (2 - 2 * ((k : ℤ) + 2)) := by rw [← zpow_add₀ ha.ne']; congr 1; omega
    calc centralBinomHalf j / (2 * (j + 1 : ℝ)) * a ^ (1 - 2 * (j + 1 : ℤ)) *
            (centralBinomHalf (k - j) / (2 * ((k - j : ℕ) + 1 : ℝ)) *
              a ^ (1 - 2 * (((k - j : ℕ) : ℤ) + 1)))
        = (a ^ (1 - 2 * (j + 1 : ℤ)) * a ^ (1 - 2 * (((k - j : ℕ) : ℤ) + 1))) *
            (centralBinomHalf j / (2 * (j + 1 : ℝ)) *
              (centralBinomHalf (k - j) / (2 * ((k - j : ℕ) + 1 : ℝ)))) := by ring
      _ = a ^ (2 - 2 * ((k : ℤ) + 2)) *
            (centralBinomHalf j / (2 * (j + 1 : ℝ)) *
              (centralBinomHalf (k - j) / (2 * ((k - j : ℕ) + 1 : ℝ)))) := by rw [hzpow]
  have hpf : ∑ j ∈ Finset.range (k + 1),
        (centralBinomHalf j / (2 * (j + 1 : ℝ))) *
          (centralBinomHalf (k - j) / (2 * ((k - j : ℕ) + 1 : ℝ))) =
      (2 * ((k : ℝ) + 2))⁻¹ *
        ((∑ j ∈ Finset.range (k + 1),
            centralBinomHalf j / (2 * (j + 1 : ℝ)) * centralBinomHalf (k - j)) +
          ∑ j ∈ Finset.range (k + 1),
            centralBinomHalf j * (centralBinomHalf (k - j) / (2 * ((k - j : ℕ) + 1 : ℝ)))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := Nat.cast_sub hjk
    have hj1 : (2 * ((j : ℝ) + 1)) ≠ 0 := by positivity
    have hkj1 : (2 * (((k - j : ℕ) : ℝ) + 1)) ≠ 0 := by positivity
    have hk2 : (2 * ((k : ℝ) + 2)) ≠ 0 := by positivity
    field_simp [hj1, hkj1, hk2]; rw [hcast]; ring
  have hrefl : ∑ j ∈ Finset.range (k + 1),
        centralBinomHalf j * (centralBinomHalf (k - j) / (2 * ((k - j : ℕ) + 1 : ℝ))) =
      ∑ j ∈ Finset.range (k + 1),
        centralBinomHalf j / (2 * (j + 1 : ℝ)) * centralBinomHalf (k - j) := by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega, mul_comm]
  change besselSqrtMajorantCoeff a (k + 1 + 1) =
    (2 * a)⁻¹ * ∑ j ∈ Finset.range (k + 1),
      besselSqrtMajorantCoeff a (j + 1) * besselSqrtMajorantCoeff a (k + 2 - (j + 1))
  rw [hterms, hpf, hrefl, sum_range_centralBinomHalf_div_mul, besselSqrtMajorantCoeff_succ]
  have hzpow_final : a⁻¹ * a ^ (2 - 2 * ((k : ℤ) + 2)) = a ^ (1 - 2 * ((k + 1 : ℕ) + 1 : ℤ)) := by
    rw [← zpow_neg_one a, ← zpow_add₀ ha.ne']; congr 1; push_cast; ring
  have hk2 : (2 * ((k : ℝ) + 2)) ≠ 0 := by positivity
  rw [mul_inv, show (2 : ℝ)⁻¹ * a⁻¹ *
      (a ^ (2 - 2 * ((k : ℤ) + 2)) *
        ((2 * ((k : ℝ) + 2))⁻¹ * (centralBinomHalf (k + 1) + centralBinomHalf (k + 1)))) =
    (centralBinomHalf (k + 1) * (2⁻¹ * (2 * ((k : ℝ) + 2))⁻¹ * 2)) *
      (a⁻¹ * a ^ (2 - 2 * ((k : ℤ) + 2))) by ring, hzpow_final]
  congr 1; push_cast; field_simp [hk2]; ring

/-- **Rayleigh–Kishore coefficient dominance**: for `ν > -1`, `0 < a ≤ ν + 1`, and `n ≥ 1`,
`2 * besselRayleighSum ν n ≤ besselSqrtMajorantCoeff a n`. -/
theorem two_mul_besselRayleighSum_le {ν a : ℝ} (hν : -1 < ν) (ha : 0 < a) (haν : a ≤ ν + 1)
    {n : ℕ} (hn : 1 ≤ n) :
    2 * besselRayleighSum ν n ≤ besselSqrtMajorantCoeff a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [besselRayleighSum_one hν, besselSqrtMajorantCoeff_one,
        show 2 * (4 * (ν + 1))⁻¹ = (2 * (ν + 1))⁻¹ by field_simp [show ν + 1 ≠ 0 by linarith]; ring]
      exact inv_anti₀ (by positivity) (by linarith)
    · rw [besselRayleighSum_rec hν hn2, besselSqrtMajorantCoeff_rec ha hn2]
      have hnν_pos : 0 < (n : ℝ) + ν := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have ha_le_nν : a ≤ (n : ℝ) + ν := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have hrew : 2 * (((n : ℝ) + ν)⁻¹ *
            ∑ m ∈ Finset.Ico 1 n, besselRayleighSum ν m * besselRayleighSum ν (n - m)) =
          (2 * ((n : ℝ) + ν))⁻¹ *
            ∑ m ∈ Finset.Ico 1 n,
              (2 * besselRayleighSum ν m) * (2 * besselRayleighSum ν (n - m)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        field_simp [hnν_pos.ne']
      rw [hrew]
      have hsum_le : ∑ m ∈ Finset.Ico 1 n,
            (2 * besselRayleighSum ν m) * (2 * besselRayleighSum ν (n - m)) ≤
          ∑ m ∈ Finset.Ico 1 n,
            besselSqrtMajorantCoeff a m * besselSqrtMajorantCoeff a (n - m) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        exact mul_le_mul (ih m hm.2 hm.1) (ih (n - m) (by omega) (by omega))
          (mul_nonneg zero_le_two (besselRayleighSum_pos hν (by omega)).le)
          (besselSqrtMajorantCoeff_pos ha hm.1).le
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 1 n,
          (2 * besselRayleighSum ν m) * (2 * besselRayleighSum ν (n - m)) :=
        Finset.sum_nonneg fun m hm ↦ by
          rw [Finset.mem_Ico] at hm
          exact mul_nonneg (mul_nonneg zero_le_two (besselRayleighSum_pos hν hm.1).le)
            (mul_nonneg zero_le_two (besselRayleighSum_pos hν (by omega)).le)
      exact mul_le_mul (inv_anti₀ (by positivity) (by linarith)) hsum_le hsum_nn (by positivity)

/-- Strict Rayleigh–Kishore dominance at `n = 1` whenever `0 < a < ν + 1`. -/
theorem two_mul_besselRayleighSum_one_lt {ν a : ℝ} (hν : -1 < ν) (ha : 0 < a) (haν : a < ν + 1) :
    2 * besselRayleighSum ν 1 < besselSqrtMajorantCoeff a 1 := by
  rw [besselRayleighSum_one hν, besselSqrtMajorantCoeff_one,
    show 2 * (4 * (ν + 1))⁻¹ = (2 * (ν + 1))⁻¹ by field_simp [show ν + 1 ≠ 0 by linarith]; ring]
  exact inv_strictAnti₀ (by positivity) (by linarith)

/-- Strict Rayleigh–Kishore dominance at `n = 2` and `a = ν + 1` for every `ν > -1`. -/
theorem two_mul_besselRayleighSum_two_lt {ν : ℝ} (hν : -1 < ν) :
    2 * besselRayleighSum ν 2 < besselSqrtMajorantCoeff (ν + 1) 2 := by
  have hν1 : 0 < ν + 1 := by linarith
  have hν2 : 0 < ν + 2 := by linarith
  rw [besselRayleighSum_two hν, besselSqrtMajorantCoeff_two,
    show 2 * (16 * (ν + 1) ^ 2 * (ν + 2))⁻¹ = (8 * (ν + 1) ^ 2 * (ν + 2))⁻¹ by
      field_simp [hν1.ne', hν2.ne']; ring]
  refine inv_strictAnti₀ (by positivity) ?_
  have hsq : 0 < (ν + 1) ^ 2 := sq_pos_of_pos hν1
  nlinarith

/-! ### 3. Watson's turning-point enclosure and strict monotonicity -/

private lemma hasSum_besselSqrtMajorantCoeff_succ {a w : ℝ} (ha : 0 < a) (hw : |w| < a ^ 2) :
    HasSum (fun m : ℕ ↦ besselSqrtMajorantCoeff a (m + 1) * w ^ (m + 1))
      (a - Real.sqrt (a ^ 2 - w)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_besselSqrtMajorantCoeff ha hw)
  simpa only [Finset.sum_range_one, besselSqrtMajorantCoeff_zero, zero_mul, sub_zero] using h

/-- Lower bound `ν + 1 ≤ j_{ν, 1}` on the first positive zero of `J_ν` for `ν > -1`. -/
theorem nu_add_one_le_besselJOrderZero_one {ν : ℝ} (hν : -1 < ν) :
    ν + 1 ≤ besselJOrderZero ν 1 := by
  by_contra! hlt
  set j₁ := besselJOrderZero ν 1
  have hj₁ : 0 < j₁ := besselJOrderZero_pos hν le_rfl
  have hν1 : 0 < ν + 1 := by linarith
  have hν3 : 0 < ν + 3 := by linarith
  set w : ℝ := (ν + 2) / (ν + 3) * j₁ ^ 2
  have hw_pos : 0 < w := mul_pos (div_pos (by linarith) hν3) (sq_pos_of_pos hj₁)
  have hw_lt_j : w < j₁ ^ 2 := by
    have hdiv : (ν + 2) / (ν + 3) < 1 := (div_lt_one hν3).mpr (by linarith)
    nlinarith [sq_pos_of_pos hj₁]
  have hw_lt_a : |w| < (ν + 1) ^ 2 := by
    rw [abs_of_pos hw_pos]
    exact hw_lt_j.trans (pow_lt_pow_left₀ hlt hj₁.le two_ne_zero)
  have hw_norm : ‖(w : ℂ)‖ < j₁ ^ 2 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
  have hw_ne : ∀ k : ℕ, (w : ℂ) ≠ (besselJOrderZero ν (k + 1) : ℂ) ^ 2 := fun k hk ↦ by
    have hre : w = besselJOrderZero ν (k + 1) ^ 2 := by
      simpa only [← Complex.ofReal_pow, Complex.ofReal_inj] using hk
    have hle : j₁ ^ 2 ≤ besselJOrderZero ν (k + 1) ^ 2 :=
      pow_le_pow_left₀ hj₁.le ((strictMono_besselJOrderZero hν).monotone (Nat.succ_pos k)) 2
    linarith
  set L : ℝ := (-deriv (Complex.besselJNormalized (ν : ℂ)) (w : ℂ) /
    Complex.besselJNormalized (ν : ℂ) (w : ℂ)).re
  have hpf : HasSum (fun k : ℕ ↦ (besselJOrderZero ν (k + 1) ^ 2 - w)⁻¹) L := by
    have hc := Complex.reCLM.hasSum (Complex.hasSum_logDeriv_besselJNormalized hν hw_ne).neg
    rw [Complex.reCLM_apply, ← neg_div] at hc
    refine hc.congr_fun fun k ↦ ?_
    simp only [Complex.reCLM_apply, neg_neg, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  have hser : HasSum (fun m : ℕ ↦ 2 * besselRayleighSum ν (m + 1) * w ^ (m + 1))
      (2 * w * L) := by
    have hc := (Complex.reCLM.hasSum
      (Complex.hasSum_neg_deriv_div_besselJNormalized_besselRayleighSum hν hw_norm)).mul_left
      (2 * w)
    refine hc.congr_fun fun m ↦ ?_
    simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [pow_succ]
    ring
  have hmaj := hasSum_besselSqrtMajorantCoeff_succ hν1 hw_lt_a
  have hlow : 2 * (ν + 2) ≤ 2 * w * L := by
    have h0 : (j₁ ^ 2 - w)⁻¹ ≤ L := by
      rw [← hpf.tsum_eq]
      exact hpf.summable.le_tsum 0 fun k _ ↦ by
        have hle : j₁ ^ 2 ≤ besselJOrderZero ν (k + 1) ^ 2 :=
          pow_le_pow_left₀ hj₁.le ((strictMono_besselJOrderZero hν).monotone (Nat.succ_pos k)) 2
        exact inv_nonneg.mpr (by linarith)
    have hval : 2 * w * (j₁ ^ 2 - w)⁻¹ = 2 * (ν + 2) := by
      have hsub : j₁ ^ 2 - w = j₁ ^ 2 / (ν + 3) := by
        dsimp only [w]
        field_simp [hν3.ne']
        ring
      rw [hsub]
      dsimp only [w]
      field_simp [hj₁.ne', hν3.ne']
    nlinarith [mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 * w)]
  have hhigh : 2 * w * L ≤ ν + 1 := by
    have h1 : 2 * w * L ≤ (ν + 1) - Real.sqrt ((ν + 1) ^ 2 - w) := by
      rw [← hser.tsum_eq, ← hmaj.tsum_eq]
      exact hser.summable.tsum_le_tsum
        (fun m ↦ mul_le_mul_of_nonneg_right
          (two_mul_besselRayleighSum_le hν hν1 le_rfl (Nat.succ_pos m)) (pow_nonneg hw_pos.le _))
        hmaj.summable
    linarith [Real.sqrt_nonneg ((ν + 1) ^ 2 - w)]
  linarith

/-- **Watson's turning-point zero bound**: for every `ν > 0`, `√(ν * (ν + 2)) < j_{ν, 1}`. -/
theorem sqrt_mul_add_two_lt_besselJOrderZero_one {ν : ℝ} (hν : 0 < ν) :
    Real.sqrt (ν * (ν + 2)) < besselJOrderZero ν 1 := by
  have hlt : Real.sqrt (ν * (ν + 2)) < ν + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  exact hlt.trans_le (nu_add_one_le_besselJOrderZero_one (by linarith))

/-- Positivity `0 < besselJ ν x` on `(0, √(ν * (ν + 2))]` for `ν > 0`. -/
theorem besselJ_pos_of_le_sqrt_mul_add_two {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x)
    (hx : x ≤ Real.sqrt (ν * (ν + 2))) : 0 < besselJ ν x :=
  besselJ_pos_of_pos_of_lt_first_zero (by linarith) hx0
    (hx.trans_lt (sqrt_mul_add_two_lt_besselJOrderZero_one hν))

private lemma hasSum_two_mul_besselRayleighSum_mul_sq_pow {ν x : ℝ} (hν : -1 < ν) (hx0 : 0 < x)
    (hx1 : x < besselJOrderZero ν 1) :
    HasSum (fun m : ℕ ↦ 2 * besselRayleighSum ν (m + 1) * (x ^ 2) ^ (m + 1))
      (ν - x * deriv (besselJ ν) x / besselJ ν x) := by
  have hG : Gamma (ν + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hJ_pos : 0 < besselJ ν x := besselJ_pos_of_pos_of_lt_first_zero hν hx0 hx1
  have hsq : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
    simpa using (hasDerivAt_pow 2 (x : ℂ)).comp_ofReal
  have hF_c : HasDerivAt (fun y : ℝ ↦ Complex.besselJNormalized (ν : ℂ) ((y : ℂ) ^ 2))
      (2 * (x : ℂ) * deriv (Complex.besselJNormalized (ν : ℂ)) ((x : ℂ) ^ 2)) x :=
    ((Complex.differentiable_besselJNormalized (ν : ℂ) _).hasDerivAt.comp x hsq).congr_deriv
      (by ring)
  have hd_norm : HasDerivAt (fun y : ℝ ↦ (y / 2) ^ (-ν) * besselJ ν y)
      (2 * x * (deriv (Complex.besselJNormalized (ν : ℂ)) ((x : ℂ) ^ 2)).re / Gamma (ν + 1)) x := by
    have hc := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hF_c).div_const (Gamma (ν + 1))
    refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx0] with y (hy : 0 < y)
      simp only [Function.comp_apply, Complex.reCLM_apply, ← Complex.ofReal_pow,
        ← besselJNormalized_eq_re]
      have hpow_y : (y / 2) ^ (-ν) * (y / 2) ^ ν = 1 := by
        rw [← rpow_add (half_pos hy), neg_add_cancel, rpow_zero]
      rw [besselJ_eq_rpow_mul_besselJNormalized hν y]
      field_simp [hG]
      rw [hpow_y, one_mul]
    · simp only [Complex.reCLM_apply]
      rw [show (2 : ℂ) * (x : ℂ) * deriv (Complex.besselJNormalized (ν : ℂ)) ((x : ℂ) ^ 2) =
        ((2 * x : ℝ) : ℂ) * deriv (Complex.besselJNormalized (ν : ℂ)) ((x : ℂ) ^ 2) by
          push_cast; ring, Complex.re_ofReal_mul]
  have hd_eq := (hasDerivAt_rpow_neg_mul_besselJ ν hx0).unique hd_norm
  have hFx_eq : Complex.besselJNormalized (ν : ℂ) ((x : ℂ) ^ 2) =
      (besselJNormalized ν (x ^ 2) : ℂ) := by
    rw [← Complex.ofReal_pow]
    exact Complex.ext (besselJNormalized_eq_re ν (x ^ 2)).symm
      (Complex.besselJNormalized_ofReal_im ν (x ^ 2))
  have hJx := besselJ_eq_rpow_mul_besselJNormalized hν x
  have hFx_ne : besselJNormalized ν (x ^ 2) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hJx
    exact hJ_pos.ne' hJx
  have hpow_inv : (x / 2) ^ (-ν) * (x / 2) ^ ν = 1 := by
    rw [← rpow_add (half_pos hx0), neg_add_cancel, rpow_zero]
  have hJx1 : besselJ (ν + 1) x =
      -((x / 2) ^ ν / Gamma (ν + 1)) *
        (2 * x * (deriv (Complex.besselJNormalized (ν : ℂ)) ((x : ℂ) ^ 2)).re) := by
    have hmul := congrArg (fun u ↦ -(x / 2) ^ ν * u) hd_eq
    rw [show -(x / 2) ^ ν * (-(x / 2) ^ (-ν) * besselJ (ν + 1) x) =
      ((x / 2) ^ (-ν) * (x / 2) ^ ν) * besselJ (ν + 1) x by ring, hpow_inv, one_mul] at hmul
    rw [hmul]
    ring
  have hlogd : ν - x * deriv (besselJ ν) x / besselJ ν x =
      2 * x ^ 2 * (-deriv (Complex.besselJNormalized (ν : ℂ)) ((x : ℂ) ^ 2) /
        Complex.besselJNormalized (ν : ℂ) ((x : ℂ) ^ 2)).re := by
    have hfac_ne : (x / 2) ^ ν / Gamma (ν + 1) ≠ 0 :=
      div_ne_zero (rpow_pos_of_pos (half_pos hx0) _).ne' hG
    rw [deriv_besselJ ν hx0,
      show ν - x * (ν / x * besselJ ν x - besselJ (ν + 1) x) / besselJ ν x =
        x * (besselJ (ν + 1) x / besselJ ν x) by field_simp [hx0.ne', hJ_pos.ne']; ring,
      hJx1, hJx, hFx_eq, div_eq_mul_inv (-deriv _ _), ← Complex.ofReal_inv, mul_comm (-deriv _ _),
      Complex.re_ofReal_mul, Complex.neg_re]
    field_simp [hfac_ne, hFx_ne]
  have hw_norm : ‖((x : ℂ) ^ 2)‖ < (besselJOrderZero ν 1) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg x)]
    exact pow_lt_pow_left₀ hx1 hx0.le two_ne_zero
  have hser := (Complex.reCLM.hasSum
    (Complex.hasSum_neg_deriv_div_besselJNormalized_besselRayleighSum hν hw_norm)).mul_left
    (2 * x ^ 2)
  rw [Complex.reCLM_apply, ← hlogd] at hser
  refine hser.congr_fun fun m ↦ ?_
  simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [pow_succ]
  ring

/-- Strict positivity `0 < deriv (besselJ ν) x` on `(0, √(ν * (ν + 2))]` for `ν > 0`. -/
theorem deriv_besselJ_pos_of_le_sqrt_mul_add_two {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x)
    (hx : x ≤ Real.sqrt (ν * (ν + 2))) : 0 < deriv (besselJ ν) x := by
  have hν' : -1 < ν := by linarith
  have hν1 : 0 < ν + 1 := by linarith
  have hx1 : x < besselJOrderZero ν 1 :=
    hx.trans_lt (sqrt_mul_add_two_lt_besselJOrderZero_one hν)
  have hx_sq : x ^ 2 ≤ ν * (ν + 2) := by
    have h := pow_le_pow_left₀ hx0.le hx 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hw : |x ^ 2| < (ν + 1) ^ 2 := by
    rw [abs_of_pos (sq_pos_of_pos hx0)]
    nlinarith
  have hray := hasSum_two_mul_besselRayleighSum_mul_sq_pow hν' hx0 hx1
  have hmaj := hasSum_besselSqrtMajorantCoeff_succ hν1 hw
  have hlt : ν - x * deriv (besselJ ν) x / besselJ ν x <
      (ν + 1) - Real.sqrt ((ν + 1) ^ 2 - x ^ 2) := by
    rw [← hray.tsum_eq, ← hmaj.tsum_eq]
    refine Summable.tsum_lt_tsum (i := 1)
      (fun m ↦ mul_le_mul_of_nonneg_right
        (two_mul_besselRayleighSum_le hν' hν1 le_rfl (Nat.succ_pos m))
        (pow_nonneg (sq_nonneg x) _))
      (mul_lt_mul_of_pos_right (two_mul_besselRayleighSum_two_lt hν')
        (pow_pos (sq_pos_of_pos hx0) 2))
      hray.summable hmaj.summable
  have hsqrt_ge : 1 ≤ Real.sqrt ((ν + 1) ^ 2 - x ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hquot_pos : 0 < x * deriv (besselJ ν) x / besselJ ν x := by linarith
  have hJ_pos : 0 < besselJ ν x := besselJ_pos_of_le_sqrt_mul_add_two hν hx0 hx
  have hxderiv : 0 < x * deriv (besselJ ν) x := (div_pos_iff_of_pos_right hJ_pos).mp hquot_pos
  exact (mul_pos_iff_of_pos_left hx0).mp hxderiv

private lemma continuous_besselJ_of_pos {ν : ℝ} (hν : 0 < ν) : Continuous (besselJ ν) := by
  rw [show besselJ ν = fun r : ℝ ↦ (r / 2) ^ ν * besselJOrderReduced ν (r ^ 2) from
    funext (besselJ_eq_rpow_mul_besselJOrderReduced ν)]
  exact ((continuous_id.div_const 2).rpow_const fun _ ↦ Or.inr hν.le).mul
    ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2))

/-- **Sub-turning-point strict monotonicity**: for every `ν > 0`, `Real.besselJ ν` is strictly
increasing on `[0, √(ν * (ν + 2))]`. -/
theorem strictMonoOn_besselJ_Icc_sqrt {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (besselJ ν) (Set.Icc 0 (Real.sqrt (ν * (ν + 2)))) := by
  set R := Real.sqrt (ν * (ν + 2))
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 R) (continuous_besselJ_of_pos hν).continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_besselJ_pos_of_le_sqrt_mul_add_two hν hx.1 hx.2.le

/-! ### 4. Siegel's sub-turning-point exponential bound -/

/-- Strict positivity `0 < besselJ ν (ν * p)` for `ν > 0` and `p ∈ (0, 1]`. -/
theorem besselJ_mul_pos_of_le_one {ν p : ℝ} (hν : 0 < ν) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < besselJ ν (ν * p) := by
  refine besselJ_pos_of_le_sqrt_mul_add_two hν (mul_pos hν hp0) ?_
  have h1 : ν * p ≤ ν := mul_le_of_le_one_right hν.le hp1
  exact h1.trans (Real.le_sqrt_of_sq_le (by nlinarith))

/-- **Siegel's strict exponential bound** for positive real order: for every `ν > 0` and
`p ∈ (0, 1)`, `besselJ ν (ν * p) < besselJ ν ν * exp (ν * siegelPsi p)`. -/
theorem besselJ_lt_mul_exp_siegelPsi {ν p : ℝ} (hν : 0 < ν) (hp0 : 0 < p) (hp1 : p < 1) :
    besselJ ν (ν * p) < besselJ ν ν * Real.exp (ν * siegelPsi p) := by
  have hν' : -1 < ν := by linarith
  let g : ℝ → ℝ := fun t ↦ Real.log (besselJ ν (ν * t)) - ν * siegelPsi t
  have hg_cont : ContinuousOn g (Icc p 1) := by
    have hJ_cont : ContinuousOn (fun t : ℝ ↦ besselJ ν (ν * t)) (Icc p 1) :=
      ((continuous_besselJ_of_pos hν).comp (continuous_const.mul continuous_id)).continuousOn
    have hlog_cont : ContinuousOn (fun t : ℝ ↦ Real.log (besselJ ν (ν * t))) (Icc p 1) :=
      hJ_cont.log fun t ht ↦ (besselJ_mul_pos_of_le_one hν (hp0.trans_le ht.1) ht.2).ne'
    have hpsi_cont : ContinuousOn (fun t : ℝ ↦ ν * siegelPsi t) (Icc p 1) :=
      continuousOn_const.mul (continuousOn_siegelPsi.mono fun t ht ↦ ⟨hp0.trans_le ht.1, ht.2⟩)
    exact hlog_cont.sub hpsi_cont
  have hg_deriv : ∀ t ∈ Ioo p 1,
      HasDerivAt g
        ((ν - (ν * Real.sqrt (1 - t ^ 2))) / t -
          (ν - (ν * t) * deriv (besselJ ν) (ν * t) / besselJ ν (ν * t)) / t) t := by
    intro t ht
    have ht0 : 0 < t := hp0.trans ht.1
    have hνt_pos : 0 < ν * t := mul_pos hν ht0
    have hJ_pos : 0 < besselJ ν (ν * t) := besselJ_mul_pos_of_le_one hν ht0 ht.2.le
    have hdJ : HasDerivAt (fun u : ℝ ↦ besselJ ν (ν * u)) (ν * deriv (besselJ ν) (ν * t)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ ν * u) ν t := by
        simpa using (hasDerivAt_id' t).const_mul ν
      exact (((hasDerivAt_besselJ ν hνt_pos).differentiableAt.hasDerivAt).comp t hlin).congr_deriv
        (mul_comm _ _)
    have hdlog : HasDerivAt (fun u : ℝ ↦ Real.log (besselJ ν (ν * u)))
        (ν * deriv (besselJ ν) (ν * t) / besselJ ν (ν * t)) t :=
      hdJ.log hJ_pos.ne'
    have hdpsi : HasDerivAt (fun u : ℝ ↦ ν * siegelPsi u) (ν * (Real.sqrt (1 - t ^ 2) / t)) t :=
      (hasDerivAt_siegelPsi ht0 ht.2).const_mul ν
    refine (hdlog.sub hdpsi).congr_deriv ?_
    field_simp [ht0.ne', hJ_pos.ne']
    ring
  have hg_mono : StrictMonoOn g (Icc p 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc p 1) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht0 : 0 < t := hp0.trans ht.1
    have hνt_pos : 0 < ν * t := mul_pos hν ht0
    have hνt_lt : ν * t < besselJOrderZero ν 1 := by
      have hle : ν * t ≤ Real.sqrt (ν * (ν + 2)) :=
        (mul_le_of_le_one_right hν.le ht.2.le).trans (Real.le_sqrt_of_sq_le (by nlinarith))
      exact hle.trans_lt (sqrt_mul_add_two_lt_besselJOrderZero_one hν)
    have hw : |(ν * t) ^ 2| < ν ^ 2 := by
      rw [abs_of_pos (sq_pos_of_pos hνt_pos), mul_pow]
      have ht_sq : t ^ 2 < 1 := by nlinarith [ht.2]
      nlinarith [sq_pos_of_pos hν]
    have hray := hasSum_two_mul_besselRayleighSum_mul_sq_pow hν' hνt_pos hνt_lt
    have hmaj := hasSum_besselSqrtMajorantCoeff_succ hν hw
    have hlt_ser : ν - (ν * t) * deriv (besselJ ν) (ν * t) / besselJ ν (ν * t) <
        ν - Real.sqrt (ν ^ 2 - (ν * t) ^ 2) := by
      rw [← hray.tsum_eq, ← hmaj.tsum_eq]
      refine Summable.tsum_lt_tsum (i := 0)
        (fun m ↦ mul_le_mul_of_nonneg_right
          (two_mul_besselRayleighSum_le hν' hν (by linarith) (Nat.succ_pos m))
          (pow_nonneg (sq_nonneg _) _))
        (mul_lt_mul_of_pos_right
          (two_mul_besselRayleighSum_one_lt hν' hν (by linarith))
          (pow_pos (sq_pos_of_pos hνt_pos) 1))
        hray.summable hmaj.summable
    have hsqrt_eq : Real.sqrt (ν ^ 2 - (ν * t) ^ 2) = ν * Real.sqrt (1 - t ^ 2) := by
      rw [show ν ^ 2 - (ν * t) ^ 2 = ν ^ 2 * (1 - t ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν.le]
    rw [hsqrt_eq] at hlt_ser
    rw [(hg_deriv t ht).deriv, ← sub_div]
    exact div_pos (by linarith) ht0
  have hgp_lt : g p < g 1 := hg_mono ⟨le_rfl, hp1.le⟩ ⟨hp1.le, le_rfl⟩ hp1
  dsimp only [g] at hgp_lt
  rw [mul_one, siegelPsi_one, mul_zero, sub_zero] at hgp_lt
  have hJp : 0 < besselJ ν (ν * p) := besselJ_mul_pos_of_le_one hν hp0 hp1.le
  have hJ1 : 0 < besselJ ν ν := by
    simpa only [mul_one] using besselJ_mul_pos_of_le_one hν zero_lt_one le_rfl
  have hlog_lt : Real.log (besselJ ν (ν * p)) < Real.log (besselJ ν ν) + ν * siegelPsi p := by
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rwa [Real.exp_log hJp, Real.exp_add, Real.exp_log hJ1] at hexp

/-- **Siegel's exponential bound** for positive real order: for every `ν > 0` and `p ∈ (0, 1]`,
`besselJ ν (ν * p) ≤ besselJ ν ν * exp (ν * siegelPsi p)`. -/
theorem besselJ_le_mul_exp_siegelPsi {ν p : ℝ} (hν : 0 < ν) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    besselJ ν (ν * p) ≤ besselJ ν ν * Real.exp (ν * siegelPsi p) := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · simp
  · exact (besselJ_lt_mul_exp_siegelPsi hν hp0 hp1').le

/-- **Siegel's exponential bound** for positive natural orders `n ≥ 1`: for every `p ∈ (0, 1]`,
`|besselJ n (n * p)| ≤ exp (n * siegelPsi p)`. -/
theorem abs_besselJ_natCast_mul_le_exp_siegelPsi {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    |besselJ (n : ℝ) ((n : ℝ) * p)| ≤ Real.exp ((n : ℝ) * siegelPsi p) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hJp_pos : 0 < besselJ (n : ℝ) ((n : ℝ) * p) :=
    besselJ_mul_pos_of_le_one hn_pos hp0 hp1
  have hJn_le : besselJ (n : ℝ) (n : ℝ) ≤ 1 :=
    (le_abs_self _).trans (abs_besselJ_natCast_le_one n (n : ℝ))
  rw [abs_of_pos hJp_pos]
  calc besselJ (n : ℝ) ((n : ℝ) * p)
      ≤ besselJ (n : ℝ) (n : ℝ) * Real.exp ((n : ℝ) * siegelPsi p) :=
        besselJ_le_mul_exp_siegelPsi hn_pos hp0 hp1
    _ ≤ 1 * Real.exp ((n : ℝ) * siegelPsi p) :=
        mul_le_mul_of_nonneg_right hJn_le (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * siegelPsi p) := one_mul _

/-- **Siegel's exponential bound** in rescaled nonzero integer form: for every `k : ℤ` (`k ≠ 0`)
and `0 < x ≤ |k|`, `|besselJ k x| ≤ exp (|k| * siegelPsi (x / |k|))`. -/
theorem abs_besselJ_intCast_le_exp_siegelPsi {k : ℤ} (hk : k ≠ 0) {x : ℝ} (hx0 : 0 < x)
    (hx : x ≤ |(k : ℝ)|) :
    |besselJ (k : ℝ) x| ≤ Real.exp (|(k : ℝ)| * siegelPsi (x / |(k : ℝ)|)) := by
  set n : ℕ := k.natAbs
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have habs_k : |(k : ℝ)| = (n : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs_J : |besselJ (k : ℝ) x| = |besselJ (n : ℝ) x| := by
    rcases Int.natAbs_eq k with hkeq | hkeq
    · rw [hkeq, Int.cast_natCast]
    · rw [hkeq, besselJ_neg_int (n : ℤ) x, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
        one_mul, Int.cast_natCast]
  rw [habs_J, habs_k]
  rw [habs_k] at hx
  have hmul : (n : ℝ) * (x / (n : ℝ)) = x := mul_div_cancel₀ x hn_pos.ne'
  have hbound := abs_besselJ_natCast_mul_le_exp_siegelPsi hn1 (div_pos hx0 hn_pos)
    ((div_le_one hn_pos).mpr hx)
  rwa [hmul] at hbound

/-! ### 5. Concrete non-vacuity and hypothesis-sharpness witnesses -/

/-- Concrete active strict witness at `n = 1, p = 1 / 2`:
`0 < J_1(1 / 2) < exp (siegelPsi (1 / 2)) ≤ e / 4`. -/
theorem besselJ_one_one_half_lt_exp_siegelPsi :
    0 < besselJ 1 (1 / 2) ∧ besselJ 1 (1 / 2) < Real.exp (siegelPsi (1 / 2)) ∧
      Real.exp (siegelPsi (1 / 2)) ≤ Real.exp 1 / 4 := by
  have hpos : 0 < besselJ 1 (1 / 2) := by
    simpa using besselJ_mul_pos_of_le_one (ν := 1) (p := 1 / 2)
      zero_lt_one (by norm_num) (by norm_num)
  have hlt : besselJ 1 (1 / 2) < besselJ 1 1 * Real.exp (siegelPsi (1 / 2)) := by
    simpa using besselJ_lt_mul_exp_siegelPsi (ν := 1) (p := 1 / 2)
      zero_lt_one (by norm_num) (by norm_num)
  have hJ1 : besselJ 1 1 ≤ 1 := by
    simpa using (le_abs_self _).trans (abs_besselJ_natCast_le_one 1 1)
  have hexp_le : Real.exp (siegelPsi (1 / 2)) ≤ Real.exp 1 / 4 := by
    have h := exp_siegelPsi_le (p := 1 / 2) (by norm_num) (by norm_num)
    linarith
  exact ⟨hpos, hlt.trans_le (by simpa using mul_le_mul_of_nonneg_right hJ1 (Real.exp_pos _).le),
    hexp_le⟩

/-- **Sharpness witness at `ν = 0` for turning-point monotonicity**: `J_0'(1) < 0`, showing that
positivity of `J_ν'` near `0` fails when `ν > 0` is relaxed to `ν = 0`. -/
theorem deriv_besselJ_zero_one_neg : deriv (besselJ 0) 1 < 0 := by
  rw [deriv_besselJ_zero_eq_neg_besselJ_one, neg_lt_zero]
  exact besselJ_pos_of_le_sqrt_mul_add_two zero_lt_one zero_lt_one
    (Real.le_sqrt_of_sq_le (by norm_num))

/-- **Sharpness witness at `k = 0` (`n = 0`) for Siegel's integer bound**:
`exp (siegelPsi (1 / 2)) < J_0(1 / 2)`, showing that `J_0(p)` exceeds `exp (siegelPsi p)` on
`(0, 1]` because `J_0(0) = 1` whereas `exp (siegelPsi p) → 0` as `p → 0⁺`. -/
theorem besselJ_zero_one_half_gt_exp_siegelPsi :
    Real.exp (siegelPsi (1 / 2)) < besselJ 0 (1 / 2) := by
  have hexp_lt : Real.exp (siegelPsi (1 / 2)) < 3 / 4 := by
    have h1 := exp_siegelPsi_le (p := 1 / 2) (by norm_num) (by norm_num)
    linarith [Real.exp_one_lt_d9]
  let f : ℝ → ℝ := fun t ↦ besselJ ((0 : ℕ) : ℝ) t + (1 / 4) * t
  have hf_cont : Continuous f :=
    (continuous_besselJ_natCast 0).add (continuous_const.mul continuous_id)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-besselJ 1 t + 1 / 4) t := fun t ↦ by
    have h0 : HasDerivAt (besselJ ((0 : ℕ) : ℝ)) (-besselJ 1 t) t := by
      have hd := (analyticAt_besselJ_natCast 0 t).differentiableAt.hasDerivAt
      simpa only [Nat.cast_zero, deriv_besselJ_zero_eq_neg_besselJ_one] using hd
    exact ((h0.add ((hasDerivAt_id' t).const_mul (1 / 4))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hf_mono : MonotoneOn f (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hf_cont.continuousOn
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hf_deriv t).deriv]
    have hJ1 : |besselJ 1 t| ≤ 1 / 4 := by
      have hb := abs_besselJ_le_div_Gamma (ν := 1) (x := t) (by norm_num) ht.1
      rw [rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two, div_one] at hb
      linarith [ht.2]
    linarith [(abs_le.mp hJ1).2]
  have hf_le : f 0 ≤ f (1 / 2) := hf_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  dsimp only [f] at hf_le
  rw [Nat.cast_zero, besselJ_zero_zero, mul_zero, add_zero] at hf_le
  linarith

/-- **Sharpness witness at non-integer negative order `ν = -1 / 2`**:
`exp (|-1 / 2| * siegelPsi ((1 / 32) / |-1 / 2|)) < |J_{-1 / 2}(1 / 32)|`, showing that
`abs_besselJ_intCast_le_exp_siegelPsi` fails for non-integer negative orders `ν ∈ (-1, 0)`. -/
theorem besselJ_neg_one_half_gt_exp_siegelPsi :
    Real.exp (|(-1 / 2 : ℝ)| * siegelPsi ((1 / 32 : ℝ) / |(-1 / 2 : ℝ)|)) <
      |besselJ (-1 / 2) (1 / 32)| := by
  have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have hneg : siegelPsi ((1 / 32 : ℝ) / (1 / 2)) < 0 :=
    siegelPsi_neg (by norm_num) (by norm_num)
  have hexp_lt : Real.exp ((1 / 2 : ℝ) * siegelPsi ((1 / 32 : ℝ) / (1 / 2))) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (1 / 32) := by
    rw [← Real.cos_pi_div_three]
    exact Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_gt_three]⟩
      ⟨by positivity, by linarith [Real.pi_gt_three]⟩ (by linarith [Real.pi_gt_three])
  have hsqrt_gt : 2 < Real.sqrt (2 / (π * (1 / 32))) := by
    rw [Real.lt_sqrt (by positivity), lt_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  have hJ_gt : 1 < besselJ (-1 / 2) (1 / 32) := by
    rw [besselJ_neg_one_half (by norm_num)]
    nlinarith
  rw [habs, abs_of_pos (zero_lt_one.trans hJ_gt)]
  exact hexp_lt.trans hJ_gt

end Real

end
