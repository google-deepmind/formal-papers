/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Algorithmic Stability Recurrence Unrolling and Stepsize Bounds

This module provides linear recurrence unrolling, constant-stepsize geometric envelopes, harmonic
product and telescoping sum inequalities, discrete burn-in time-splitting optimization, and
elementary Lambert-free power bounds for algorithmic stability and generalization analysis of
first-order iterative optimization methods.

## Main results

- **Linear recurrence unrolling**: `PaperLib.Optimization.unroll_linear_recurrence_Ico`,
  `PaperLib.Optimization.unroll_linear_recurrence_Ico_zero`,
  `PaperLib.Optimization.unroll_linear_recurrence_Icc`, and
  `PaperLib.Optimization.unroll_linear_recurrence_Icc_zero` unroll one-step linear recurrences
  with nonnegative multipliers over `Finset.Ico` and `Finset.Icc`.
- **Constant-stepsize stability bounds**: `PaperLib.Optimization.mul_sum_const_prod_one_add_eq`,
  `PaperLib.Optimization.sum_const_prod_one_add_le_exp_sub_one`,
  `PaperLib.Optimization.sum_const_prod_one_add_le_log_of_pos`, and
  `PaperLib.Optimization.sum_const_prod_one_add_le_log` establish exact geometric telescoping,
  exponential envelopes, and logarithmic stepsize thresholds.
- **Harmonic products and telescoping sums**: `PaperLib.Optimization.prod_one_add_div_le`,
  `PaperLib.Optimization.prod_one_add_div_le_exp`,
  `PaperLib.Optimization.sum_div_mul_prod_one_add_div_eq`,
  `PaperLib.Optimization.sum_inv_Icc_le_log_exp_mul`, and
  `PaperLib.Optimization.sum_decreasing_prod_le_min` bound harmonic amplification products and
  decreasing-stepsize sums.
- **Discrete time-splitting optimization**:
  `PaperLib.Optimization.exists_time_split_le_max_generalization_bound` selects a burn-in index
  `t₀ ≤ T` achieving the minimax tradeoff between initial burn-in `t₀ / n` and tail harmonic
  accumulation.
- **Lambert-free power bounds**: `PaperLib.Optimization.rpow_one_div_add_one_le_three_halves` and
  `PaperLib.Optimization.rpow_one_div_add_one_mul_le` provide elementary upper bounds on
  `w ^ (1 / (1 + w))` and `x ^ (1 / (1 + a * x))`.

## References

- M. Hardt, B. Recht, and Y. Singer, *Train faster, generalize better: Stability of stochastic
  gradient descent*, 2015, DOI: 10.48550/arxiv.1509.01240.
- Y. Nesterov, *Introductory Lectures on Convex Optimization*, Springer, 2004,
  DOI: 10.1007/978-1-4419-8853-9.
- A. Beck, *First-Order Methods in Optimization*, SIAM, 2017,
  DOI: 10.1137/1.9781611974997.
* Konstantinos E. Nikolakakis, Farzin Haddadpour, Dionysios S. Kalogerias, Amin Karbasi,
  *Black-Box Generalization: Stability of Zeroth-Order Learning*, arXiv:2202.06880 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.Optimization

section IntervalHelpers

private lemma Icc_sdiff_left (a b : ℕ) :
    Finset.Icc a b \ {a} = Finset.Icc (a + 1) b := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
  omega

private lemma Icc_sdiff_right (a b : ℕ) :
    Finset.Icc a (b + 1) \ {b + 1} = Finset.Icc a b := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
  omega

private lemma prod_Icc_succ_left (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∏ j ∈ Finset.Icc a b, f j = f a * ∏ j ∈ Finset.Icc (a + 1) b, f j := by
  have ha : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
  rw [← Finset.mul_prod_erase (Finset.Icc a b) f ha, Finset.erase_eq, Icc_sdiff_left a b]

private lemma sum_Icc_succ_left (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, f j = f a + ∑ j ∈ Finset.Icc (a + 1) b, f j := by
  have ha : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
  rw [← Finset.add_sum_erase (Finset.Icc a b) f ha, Finset.erase_eq, Icc_sdiff_left a b]

private lemma prod_Icc_succ_right (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b + 1) :
    ∏ j ∈ Finset.Icc a (b + 1), f j = (∏ j ∈ Finset.Icc a b, f j) * f (b + 1) := by
  have hb : b + 1 ∈ Finset.Icc a (b + 1) := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
  rw [← Finset.mul_prod_erase (Finset.Icc a (b + 1)) f hb, Finset.erase_eq,
    Icc_sdiff_right a b, mul_comm]

private lemma sum_Icc_succ_right (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b + 1) :
    ∑ j ∈ Finset.Icc a (b + 1), f j = (∑ j ∈ Finset.Icc a b, f j) + f (b + 1) := by
  have hb : b + 1 ∈ Finset.Icc a (b + 1) := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
  rw [← Finset.add_sum_erase (Finset.Icc a (b + 1)) f hb, Finset.erase_eq,
    Icc_sdiff_right a b, add_comm]

private lemma sum_Icc_sub_pred (Q : ℕ → ℝ) {t₀ T : ℕ} (hT : t₀ ≤ T) :
    ∑ t ∈ Finset.Icc (t₀ + 1) T, (Q (t - 1) - Q t) = Q t₀ - Q T := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Icc_succ_right (fun t ↦ Q (t - 1) - Q t) (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sum_Icc_sub_pred' (Q : ℕ → ℝ) {t₀ T : ℕ} (hT : t₀ ≤ T) :
    ∑ t ∈ Finset.Icc (t₀ + 1) T, (Q t - Q (t - 1)) = Q T - Q t₀ := by
  have h := sum_Icc_sub_pred (fun k ↦ -Q k) hT
  simpa [sub_eq_add_neg, add_comm] using h

private lemma inv_le_log_sub_log_pred {j : ℕ} (hj : 2 ≤ j) :
    1 / (j : ℝ) ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hp_eq : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hp_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
    rw [hp_eq]
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hlog : Real.log (((j - 1 : ℕ) : ℝ) / (j : ℝ)) ≤
      ((j - 1 : ℕ) : ℝ) / (j : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp_pos hj_pos)
  rw [Real.log_div hp_pos.ne' hj_pos.ne', hp_eq] at hlog
  have hdiv : ((j : ℝ) - 1) / (j : ℝ) - 1 = -(1 / (j : ℝ)) := by
    field_simp
    ring
  rw [hp_eq]
  linarith

end IntervalHelpers

section LinearRecurrence

/-! ### Linear stability recurrence unrolling -/

/-- Unroll a 0-based linear recurrence `x (t + 1) ≤ a t * x t + b t` over `t ∈ Finset.Ico t₀ T`
when all multipliers `a t` are nonnegative and `t₀ ≤ T`. -/
theorem unroll_linear_recurrence_Ico {x a b : ℕ → ℝ} {t₀ T : ℕ}
    (ha : ∀ t, 0 ≤ a t)
    (hx : ∀ t ∈ Finset.Ico t₀ T, x (t + 1) ≤ a t * x t + b t)
    (hT : t₀ ≤ T) :
    x T ≤ (∏ j ∈ Finset.Ico t₀ T, a j) * x t₀ +
      ∑ t ∈ Finset.Ico t₀ T, b t * ∏ j ∈ Finset.Ico (t + 1) T, a j := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hx_prev : ∀ t ∈ Finset.Ico t₀ k, x (t + 1) ≤ a t * x t + b t :=
      fun t ht ↦ hx t (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp ht).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp ht).2⟩)
    have h_step : x (k + 1) ≤ a k * x k + b k :=
      hx k (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩)
    have h_mul : a k * x k ≤
        a k * ((∏ j ∈ Finset.Ico t₀ k, a j) * x t₀ +
          ∑ t ∈ Finset.Ico t₀ k, b t * ∏ j ∈ Finset.Ico (t + 1) k, a j) :=
      mul_le_mul_of_nonneg_left (ih hx_prev) (ha k)
    have h_prod : a k * ((∏ j ∈ Finset.Ico t₀ k, a j) * x t₀) =
        (∏ j ∈ Finset.Ico t₀ (k + 1), a j) * x t₀ := by
      rw [Finset.prod_Ico_succ_top hk]
      ring
    have h_sum_terms : a k * ∑ t ∈ Finset.Ico t₀ k, b t * ∏ j ∈ Finset.Ico (t + 1) k, a j =
        ∑ t ∈ Finset.Ico t₀ k, b t * ∏ j ∈ Finset.Ico (t + 1) (k + 1), a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t + 1 ≤ k := (Finset.mem_Ico.mp ht).2
      rw [Finset.prod_Ico_succ_top htk]
      ring
    have h_sum_all : (∑ t ∈ Finset.Ico t₀ k, b t * ∏ j ∈ Finset.Ico (t + 1) (k + 1), a j) + b k =
        ∑ t ∈ Finset.Ico t₀ (k + 1), b t * ∏ j ∈ Finset.Ico (t + 1) (k + 1), a j := by
      rw [Finset.sum_Ico_succ_top hk]
      simp
    linarith [h_step, h_mul]

/-- Unroll a 0-based linear recurrence `x (t + 1) ≤ a t * x t + b t` over `Finset.Ico t₀ T`
starting from `x t₀ = 0`. -/
theorem unroll_linear_recurrence_Ico_zero {x a b : ℕ → ℝ} {t₀ T : ℕ}
    (ha : ∀ t, 0 ≤ a t)
    (hx : ∀ t ∈ Finset.Ico t₀ T, x (t + 1) ≤ a t * x t + b t)
    (hT : t₀ ≤ T) (hx₀ : x t₀ = 0) :
    x T ≤ ∑ t ∈ Finset.Ico t₀ T, b t * ∏ j ∈ Finset.Ico (t + 1) T, a j := by
  have h := unroll_linear_recurrence_Ico ha hx hT
  simpa [hx₀] using h

/-- Unroll a 1-based linear recurrence `x t ≤ a t * x (t - 1) + b t` over
`t ∈ Finset.Icc (t₀ + 1) T` when all multipliers `a t` are nonnegative and `t₀ ≤ T`. -/
theorem unroll_linear_recurrence_Icc {x a b : ℕ → ℝ} {t₀ T : ℕ}
    (ha : ∀ t, 0 ≤ a t)
    (hx : ∀ t ∈ Finset.Icc (t₀ + 1) T, x t ≤ a t * x (t - 1) + b t)
    (hT : t₀ ≤ T) :
    x T ≤ (∏ j ∈ Finset.Icc (t₀ + 1) T, a j) * x t₀ +
      ∑ t ∈ Finset.Icc (t₀ + 1) T, b t * ∏ j ∈ Finset.Icc (t + 1) T, a j := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hx_prev : ∀ t ∈ Finset.Icc (t₀ + 1) k, x t ≤ a t * x (t - 1) + b t :=
      fun t ht ↦ hx t (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩)
    have h_step : x (k + 1) ≤ a (k + 1) * x k + b (k + 1) := by
      simpa [Nat.add_sub_cancel] using hx (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have h_mul : a (k + 1) * x k ≤
        a (k + 1) * ((∏ j ∈ Finset.Icc (t₀ + 1) k, a j) * x t₀ +
          ∑ t ∈ Finset.Icc (t₀ + 1) k, b t * ∏ j ∈ Finset.Icc (t + 1) k, a j) :=
      mul_le_mul_of_nonneg_left (ih hx_prev) (ha (k + 1))
    have h_prod : a (k + 1) * ((∏ j ∈ Finset.Icc (t₀ + 1) k, a j) * x t₀) =
        (∏ j ∈ Finset.Icc (t₀ + 1) (k + 1), a j) * x t₀ := by
      rw [prod_Icc_succ_right a (by omega)]
      ring
    have h_sum_terms :
        a (k + 1) * ∑ t ∈ Finset.Icc (t₀ + 1) k, b t * ∏ j ∈ Finset.Icc (t + 1) k, a j =
          ∑ t ∈ Finset.Icc (t₀ + 1) k, b t * ∏ j ∈ Finset.Icc (t + 1) (k + 1), a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t + 1 ≤ k + 1 := by
        have ht_le : t ≤ k := (Finset.mem_Icc.mp ht).2
        omega
      rw [prod_Icc_succ_right a htk]
      ring
    have h_sum_all :
        (∑ t ∈ Finset.Icc (t₀ + 1) k, b t * ∏ j ∈ Finset.Icc (t + 1) (k + 1), a j) + b (k + 1) =
          ∑ t ∈ Finset.Icc (t₀ + 1) (k + 1), b t * ∏ j ∈ Finset.Icc (t + 1) (k + 1), a j := by
      rw [sum_Icc_succ_right (fun t ↦ b t * ∏ j ∈ Finset.Icc (t + 1) (k + 1), a j) (by omega)]
      simp
    linarith [h_step, h_mul]

/-- Unroll a 1-based linear recurrence `x t ≤ a t * x (t - 1) + b t` over `Finset.Icc (t₀ + 1) T`
starting from `x t₀ = 0`. -/
theorem unroll_linear_recurrence_Icc_zero {x a b : ℕ → ℝ} {t₀ T : ℕ}
    (ha : ∀ t, 0 ≤ a t)
    (hx : ∀ t ∈ Finset.Icc (t₀ + 1) T, x t ≤ a t * x (t - 1) + b t)
    (hT : t₀ ≤ T) (hx₀ : x t₀ = 0) :
    x T ≤ ∑ t ∈ Finset.Icc (t₀ + 1) T, b t * ∏ j ∈ Finset.Icc (t + 1) T, a j := by
  have h := unroll_linear_recurrence_Icc ha hx hT
  simpa [hx₀] using h

end LinearRecurrence

section ConstantStepsize

/-! ### Constant-stepsize stability recurrence bounds -/

/-- Exact telescoping identity `r * ∑_{t=1}^T α (1 + α r)^{T - t} = (1 + α r)^T - 1`. -/
theorem mul_sum_const_prod_one_add_eq (T : ℕ) (α r : ℝ) :
    r * ∑ t ∈ Finset.Icc 1 T, α * ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α * r) =
      (1 + α * r) ^ T - 1 := by
  let Q : ℕ → ℝ := fun s ↦ ∏ _j ∈ Finset.Icc (s + 1) T, (1 + α * r)
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      r * (α * Q t) = Q (t - 1) - Q t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_eq : (t - 1) + 1 = t := Nat.sub_add_cancel ht.1
    have hQ : Q (t - 1) = (1 + α * r) * Q t := by
      dsimp [Q]
      rw [ht_eq]
      exact prod_Icc_succ_left (fun _ ↦ 1 + α * r) ht.2
    rw [hQ]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, sum_Icc_sub_pred Q (Nat.zero_le T)]
  have hQ0 : Q 0 = (1 + α * r) ^ T := by
    dsimp [Q]
    simp [Finset.prod_const, Nat.card_Icc]
  have hQT : Q T = 1 := by
    dsimp [Q]
    simp
  rw [hQ0, hQT]

private lemma one_add_mul_pow_le_exp (T : ℕ) {α r : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r) :
    (1 + α * r) ^ T ≤ Real.exp ((T : ℝ) * α * r) := by
  have hbase_nonneg : 0 ≤ 1 + α * r := by positivity
  have hbase_le : 1 + α * r ≤ Real.exp (α * r) := by
    simpa [add_comm] using Real.add_one_le_exp (α * r)
  have hpow : (1 + α * r) ^ T ≤ (Real.exp (α * r)) ^ T :=
    pow_le_pow_left₀ hbase_nonneg hbase_le T
  rw [← Real.exp_natCast_mul] at hpow
  simpa [mul_assoc] using hpow

/-- Exponential constant-stepsize stability bound for positive expansivity `r > 0` and
stepsize `0 ≤ α ≤ C / T`. -/
theorem sum_const_prod_one_add_le_exp_sub_one {T : ℕ} {C r α : ℝ}
    (hT : 1 ≤ T) (hr : 0 < r) (hα0 : 0 ≤ α) (hα : α ≤ C / (T : ℝ)) :
    ∑ t ∈ Finset.Icc 1 T, α * ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α * r) ≤
      (Real.exp (C * r) - 1) / r := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hid := mul_sum_const_prod_one_add_eq T α r
  have hpow := one_add_mul_pow_le_exp T hα0 hr.le
  have hTar : (T : ℝ) * α * r ≤ C * r := by
    have hTa : (T : ℝ) * α ≤ C := (le_div_iff₀' hT_pos).mp hα
    exact mul_le_mul_of_nonneg_right hTa hr.le
  have hexp : Real.exp ((T : ℝ) * α * r) ≤ Real.exp (C * r) := Real.exp_le_exp.mpr hTar
  have hsum_eq : ∑ t ∈ Finset.Icc 1 T, α * ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α * r) =
      ((1 + α * r) ^ T - 1) / r := by
    rw [← hid, mul_div_cancel_left₀ _ hr.ne']
  rw [hsum_eq]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (hpow.trans hexp) 1) hr.le

/-- Logarithmic stepsize threshold bound for constant-stepsize stability under positive
expansivity `r > 0`. -/
theorem sum_const_prod_one_add_le_log_of_pos {T : ℕ} {B r C α : ℝ}
    (hT : 1 ≤ T) (hB : 0 ≤ B) (hr : 0 < r) (hC : 0 < C)
    (hα0 : 0 ≤ α) (hα : α ≤ Real.log (1 + C * r) / ((T : ℝ) * r)) :
    B * ∑ t ∈ Finset.Icc 1 T, α * ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α * r) ≤ B * C := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hTr_pos : (0 : ℝ) < (T : ℝ) * r := mul_pos hT_pos hr
  have hid := mul_sum_const_prod_one_add_eq T α r
  have hpow := one_add_mul_pow_le_exp T hα0 hr.le
  have hTar : (T : ℝ) * α * r ≤ Real.log (1 + C * r) := by
    rw [mul_assoc, mul_comm α r, ← mul_assoc]
    exact (le_div_iff₀' hTr_pos).mp hα
  have h1Cr_pos : 0 < 1 + C * r := by positivity
  have hexp : Real.exp ((T : ℝ) * α * r) ≤ 1 + C * r := by
    calc Real.exp ((T : ℝ) * α * r)
        ≤ Real.exp (Real.log (1 + C * r)) := Real.exp_le_exp.mpr hTar
      _ = 1 + C * r := Real.exp_log h1Cr_pos
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, α * ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α * r) ≤ C := by
    have hsum_eq : ∑ t ∈ Finset.Icc 1 T, α * ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α * r) =
        ((1 + α * r) ^ T - 1) / r := by
      rw [← hid, mul_div_cancel_left₀ _ hr.ne']
    rw [hsum_eq, div_le_iff₀ hr]
    linarith
  exact mul_le_mul_of_nonneg_left hsum_le hB

/-- Logarithmic stepsize threshold bound for constant-stepsize stability across all `r ≥ 0`,
reducing to `α ≤ C / T` at `r = 0` and `α ≤ log (1 + C * r) / (T * r)` for `r > 0`. -/
theorem sum_const_prod_one_add_le_log {T : ℕ} {B r C α : ℝ}
    (hT : 1 ≤ T) (hB : 0 ≤ B) (hr : 0 ≤ r) (hC : 0 < C)
    (hα0 : 0 ≤ α)
    (hα : α ≤ if r = 0 then C / (T : ℝ) else Real.log (1 + C * r) / ((T : ℝ) * r)) :
    B * ∑ t ∈ Finset.Icc 1 T, α * ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α * r) ≤ B * C := by
  split_ifs at hα with hr0
  · subst hr0
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hsum : ∑ _t ∈ Finset.Icc 1 T, α * ∏ _j ∈ Finset.Icc (_t + 1) T, (1 + α * (0 : ℝ)) =
        (T : ℝ) * α := by
      simp [Finset.sum_const, Nat.card_Icc]
    rw [hsum]
    have hTa : (T : ℝ) * α ≤ C := (le_div_iff₀' hT_pos).mp hα
    exact mul_le_mul_of_nonneg_left hTa hB
  · exact sum_const_prod_one_add_le_log_of_pos hT hB
      (lt_of_le_of_ne hr (Ne.symm hr0)) hC hα0 hα

end ConstantStepsize

section HarmonicBounds

/-! ### Harmonic product and exact telescoping harmonic-sum bounds -/

/-- Harmonic product upper bound `∏_{j=t+1}^T (1 + q / j) ≤ (T / t)^q` for `1 ≤ t ≤ T` and
`q ≥ 0`. -/
theorem prod_one_add_div_le {q : ℝ} {t T : ℕ}
    (hq : 0 ≤ q) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    ∏ j ∈ Finset.Icc (t + 1) T, (1 + q / (j : ℝ)) ≤ ((T : ℝ) / (t : ℝ)) ^ q := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hterm : ∀ j ∈ Finset.Icc (t + 1) T,
      1 + q / (j : ℝ) ≤ Real.exp (q * (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj2 : 2 ≤ j := by omega
    have h1 : 1 + q / (j : ℝ) ≤ Real.exp (q / (j : ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp (q / (j : ℝ))
    have h2 : q / (j : ℝ) ≤ q * (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (inv_le_log_sub_log_pred hj2) hq
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hprod : ∏ j ∈ Finset.Icc (t + 1) T, (1 + q / (j : ℝ)) ≤
      ∏ j ∈ Finset.Icc (t + 1) T,
        Real.exp (q * (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ))) := by
    gcongr with j hj
    exact hterm j hj
  rw [← Real.exp_sum, ← Finset.mul_sum, sum_Icc_sub_pred' (fun k ↦ Real.log (k : ℝ)) htT,
    ← Real.log_div hT_pos.ne' ht_pos.ne', mul_comm,
    ← Real.rpow_def_of_pos (div_pos hT_pos ht_pos)] at hprod
  exact hprod

/-- Harmonic product upper bound `∏_{j=t+1}^T (1 + q / j) ≤ (e * T / (t + 1))^q` for
`0 ≤ t ≤ T`, `1 ≤ T`, and `q ≥ 0`. -/
theorem prod_one_add_div_le_exp {q : ℝ} {t T : ℕ}
    (hq : 0 ≤ q) (hT : 1 ≤ T) (htT : t ≤ T) :
    ∏ j ∈ Finset.Icc (t + 1) T, (1 + q / (j : ℝ)) ≤
      (Real.exp 1 * (T : ℝ) / ((t : ℝ) + 1)) ^ q := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · have hsplit : ∏ j ∈ Finset.Icc (0 + 1) T, (1 + q / (j : ℝ)) =
        (1 + q) * ∏ j ∈ Finset.Icc (1 + 1) T, (1 + q / (j : ℝ)) := by
      simpa using prod_Icc_succ_left (fun j ↦ 1 + q / (j : ℝ)) hT
    have h1q : 1 + q ≤ (Real.exp 1) ^ q := by
      have h1 : 1 + q ≤ Real.exp q := by simpa [add_comm] using Real.add_one_le_exp q
      have h2 : Real.exp q = (Real.exp 1) ^ q := by
        rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
      exact h1.trans_eq h2
    have htail : ∏ j ∈ Finset.Icc (1 + 1) T, (1 + q / (j : ℝ)) ≤ (T : ℝ) ^ q := by
      simpa using prod_one_add_div_le hq le_rfl hT
    rw [hsplit]
    have hmul : (1 + q) * ∏ j ∈ Finset.Icc (1 + 1) T, (1 + q / (j : ℝ)) ≤
        (Real.exp 1) ^ q * (T : ℝ) ^ q :=
      mul_le_mul h1q htail (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    rw [← Real.mul_rpow (Real.exp_pos 1).le hT_pos.le] at hmul
    simpa using hmul
  · have hbase := prod_one_add_div_le hq ht1 htT
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have ht1_le : (t : ℝ) + 1 ≤ Real.exp 1 * (t : ℝ) := by
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      nlinarith
    have hratio : (T : ℝ) / (t : ℝ) ≤ Real.exp 1 * (T : ℝ) / ((t : ℝ) + 1) := by
      rw [div_le_div_iff₀ ht_pos (by positivity)]
      calc (T : ℝ) * ((t : ℝ) + 1)
          ≤ (T : ℝ) * (Real.exp 1 * (t : ℝ)) := mul_le_mul_of_nonneg_left ht1_le hT_pos.le
        _ = Real.exp 1 * (T : ℝ) * (t : ℝ) := by ring
    exact hbase.trans (Real.rpow_le_rpow (by positivity) hratio hq)

/-- Exact telescoping identity for harmonic-weighted tails of harmonic products:
for any `q ≠ 0` and `t₀ ≤ T`,
`∑_{t=t₀+1}^T (1 / t) * ∏_{j=t+1}^T (1 + q / j) = (∏_{j=t₀+1}^T (1 + q / j) - 1) / q`. -/
theorem sum_div_mul_prod_one_add_div_eq {q : ℝ} {t₀ T : ℕ}
    (hq : q ≠ 0) (htT : t₀ ≤ T) :
    ∑ t ∈ Finset.Icc (t₀ + 1) T,
        (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + q / (j : ℝ)) =
      (∏ j ∈ Finset.Icc (t₀ + 1) T, (1 + q / (j : ℝ)) - 1) / q := by
  let Q : ℕ → ℝ := fun s ↦ ∏ j ∈ Finset.Icc (s + 1) T, (1 + q / (j : ℝ))
  have hterm : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      (1 / (t : ℝ)) * Q t = (Q (t - 1) - Q t) / q := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have ht_eq : (t - 1) + 1 = t := Nat.sub_add_cancel (by omega)
    have hQ : Q (t - 1) = (1 + q / (t : ℝ)) * Q t := by
      dsimp [Q]
      rw [ht_eq]
      exact prod_Icc_succ_left (fun j ↦ 1 + q / (j : ℝ)) ht.2
    rw [hQ]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsum_div : ∑ t ∈ Finset.Icc (t₀ + 1) T, (Q (t - 1) - Q t) / q =
      (∑ t ∈ Finset.Icc (t₀ + 1) T, (Q (t - 1) - Q t)) / q := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsum_div, sum_Icc_sub_pred Q htT]
  have hQT : Q T = 1 := by
    dsimp [Q]
    simp
  rw [hQT]

/-- Harmonic sum upper bound `∑_{t=1}^T (1 / t) ≤ log (e * T)` for all `T ≥ 1`. -/
theorem sum_inv_Icc_le_log_exp_mul {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (1 / (t : ℝ)) ≤ Real.log (Real.exp 1 * (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  rw [sum_Icc_succ_left (fun t : ℕ ↦ 1 / (t : ℝ)) hT]
  have htail : ∑ t ∈ Finset.Icc (1 + 1) T, (1 / (t : ℝ)) ≤ Real.log (T : ℝ) := by
    have hle : ∑ t ∈ Finset.Icc (1 + 1) T, (1 / (t : ℝ)) ≤
        ∑ t ∈ Finset.Icc (1 + 1) T, (Real.log (t : ℝ) - Real.log ((t - 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun t ht ↦ inv_le_log_sub_log_pred (Finset.mem_Icc.mp ht).1
    have htel := sum_Icc_sub_pred' (fun k ↦ Real.log (k : ℝ)) hT
    simp only [Nat.cast_one, Real.log_one, sub_zero] at htel
    exact hle.trans_eq htel
  have hlog : Real.log (Real.exp 1 * (T : ℝ)) = 1 + Real.log (T : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hT_pos.ne', Real.log_exp]
  rw [hlog]
  simp only [Nat.cast_one, div_one]
  linarith [htail]

/-- Unified min-envelope bound for decreasing-stepsize stability recurrences:
for `T ≥ 1`, `C > 0`, and `β > 0`,
`∑_{t=1}^T (C / t) ∏_{j=t+1}^T (1 + C β / j) ≤ (e T)^{C β} min (C + β⁻¹) (C log (e T))`. -/
theorem sum_decreasing_prod_le_min {T : ℕ} {C β : ℝ}
    (hT : 1 ≤ T) (hC : 0 < C) (hβ : 0 < β) :
    ∑ t ∈ Finset.Icc 1 T,
        (C / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) ≤
      (Real.exp 1 * (T : ℝ)) ^ (C * β) *
        min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ))) := by
  have hq_pos : 0 < C * β := mul_pos hC hβ
  have heT_nonneg : 0 ≤ Real.exp 1 * (T : ℝ) := by positivity
  have hpow_nonneg : 0 ≤ (Real.exp 1 * (T : ℝ)) ^ (C * β) :=
    Real.rpow_nonneg heT_nonneg (C * β)
  rw [mul_min_of_nonneg _ _ hpow_nonneg]
  refine le_min ?_ ?_
  · have hrewrite : ∑ t ∈ Finset.Icc 1 T,
        (C / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) =
        C * ∑ t ∈ Finset.Icc 1 T,
          (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hrewrite, sum_div_mul_prod_one_add_div_eq hq_pos.ne' (Nat.zero_le T)]
    have hprod_le : ∏ j ∈ Finset.Icc (0 + 1) T, (1 + (C * β) / (j : ℝ)) ≤
        (Real.exp 1 * (T : ℝ)) ^ (C * β) := by
      simpa using prod_one_add_div_le_exp hq_pos.le hT (Nat.zero_le T)
    have hcancel : C * ((∏ j ∈ Finset.Icc (0 + 1) T, (1 + (C * β) / (j : ℝ)) - 1) / (C * β)) =
        (∏ j ∈ Finset.Icc (0 + 1) T, (1 + (C * β) / (j : ℝ)) - 1) * β⁻¹ := by
      field_simp
    rw [hcancel]
    have h1 : (∏ j ∈ Finset.Icc (0 + 1) T, (1 + (C * β) / (j : ℝ)) - 1) * β⁻¹ ≤
        (Real.exp 1 * (T : ℝ)) ^ (C * β) * β⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hβ.le)
    have h2 : (Real.exp 1 * (T : ℝ)) ^ (C * β) * β⁻¹ ≤
        (Real.exp 1 * (T : ℝ)) ^ (C * β) * (C + β⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) hpow_nonneg
    exact h1.trans h2
  · have hterm : ∀ t ∈ Finset.Icc 1 T,
        (C / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) ≤
          (Real.exp 1 * (T : ℝ)) ^ (C * β) * C * (1 / (t : ℝ)) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have hprod_t := prod_one_add_div_le_exp hq_pos.le hT ht.2
      have hden_ge1 : (1 : ℝ) ≤ (t : ℝ) + 1 :=
        le_add_of_nonneg_left (Nat.cast_nonneg t)
      have hbase_le : Real.exp 1 * (T : ℝ) / ((t : ℝ) + 1) ≤ Real.exp 1 * (T : ℝ) :=
        div_le_self heT_nonneg hden_ge1
      have hprod_le : ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) ≤
          (Real.exp 1 * (T : ℝ)) ^ (C * β) :=
        hprod_t.trans (Real.rpow_le_rpow (by positivity) hbase_le hq_pos.le)
      have hCt_nonneg : 0 ≤ C / (t : ℝ) := by positivity
      calc (C / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ))
          ≤ (C / (t : ℝ)) * (Real.exp 1 * (T : ℝ)) ^ (C * β) :=
            mul_le_mul_of_nonneg_left hprod_le hCt_nonneg
        _ = (Real.exp 1 * (T : ℝ)) ^ (C * β) * C * (1 / (t : ℝ)) := by ring
    have hsum : ∑ t ∈ Finset.Icc 1 T,
        (C / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) ≤
        (Real.exp 1 * (T : ℝ)) ^ (C * β) * C * ∑ t ∈ Finset.Icc 1 T, (1 / (t : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hhar := sum_inv_Icc_le_log_exp_mul hT
    have hmul := mul_le_mul_of_nonneg_left hhar (mul_nonneg hpow_nonneg hC.le)
    linarith [hsum, hmul]

end HarmonicBounds

section TimeSplitting

/-! ### Discrete time-splitting optimization theorem -/

private lemma time_split_envelope_mono {T : ℕ} {q : ℝ} (hT : 1 ≤ T) (hq : 0 < q) :
    MonotoneOn
      (fun z : ℝ ↦ (1 + 1 / q) * z - z ^ (q + 1) / (q * (T : ℝ) ^ q))
      (Set.Icc 0 (T : ℝ)) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  let F : ℝ → ℝ := fun z ↦ (1 + 1 / q) * z - z ^ (q + 1) / (q * (T : ℝ) ^ q)
  let F' : ℝ → ℝ := fun z ↦ (1 + 1 / q) - ((q + 1) * z ^ q) / (q * (T : ℝ) ^ q)
  have hcont : Continuous F :=
    (continuous_const.mul continuous_id).sub
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _)
  have hderiv : ∀ c ∈ Set.Ioo a b, HasDerivAt F (F' c) c := by
    intro c hc
    have hc_pos : 0 < c := lt_of_le_of_lt ha.1 hc.1
    have hpow := Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl hc_pos.ne')
    have hpow' : HasDerivAt (fun z : ℝ ↦ z ^ (q + 1)) ((q + 1) * c ^ q) c := by
      simpa [add_sub_cancel_right] using hpow
    exact ((HasDerivAt.const_mul (1 + 1 / q) (hasDerivAt_id c)).fun_sub
      (HasDerivAt.div_const hpow' (q * (T : ℝ) ^ q))).congr_deriv (by ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hab_lt hcont.continuousOn hderiv
  have hc_pos : 0 < c := lt_of_le_of_lt ha.1 hc.1
  have hc_le : c ≤ (T : ℝ) := le_trans hc.2.le hb.2
  have hratio_le : (c / (T : ℝ)) ^ q ≤ 1 :=
    Real.rpow_le_one (div_nonneg hc_pos.le hT_pos.le) ((div_le_one hT_pos).mpr hc_le) hq.le
  have hF'_nonneg : 0 ≤ F' c := by
    have hEq : F' c = ((q + 1) / q) * (1 - (c / (T : ℝ)) ^ q) := by
      dsimp [F']
      rw [Real.div_rpow hc_pos.le hT_pos.le q]
      field_simp
    rw [hEq]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hratio_le)
  have hdiff_nonneg : 0 ≤ (F b - F a) / (b - a) := hslope ▸ hF'_nonneg
  have hpos : 0 < b - a := sub_pos.mpr hab_lt
  have hsub : 0 ≤ F b - F a := by
    calc 0 ≤ ((F b - F a) / (b - a)) * (b - a) := mul_nonneg hdiff_nonneg hpos.le
      _ = F b - F a := div_mul_cancel₀ _ hpos.ne'
  exact sub_nonneg.mp hsub

private lemma time_split_h_nonneg {s : ℕ} {q r : ℝ}
    (hs : 1 ≤ s) (hq : 0 < q)
    (hr_lo : ((s - 1 : ℕ) : ℝ) / (s : ℝ) ≤ r) (hr_hi : r ≤ 1) :
    0 ≤ (1 - (s : ℝ)) + (s : ℝ) * (1 + 1 / q) * r - (1 + (s : ℝ) / q) * r ^ (q + 1) := by
  let h : ℝ → ℝ :=
    fun x ↦ (1 - (s : ℝ)) + (s : ℝ) * (1 + 1 / q) * x - (1 + (s : ℝ) / q) * x ^ (q + 1)
  change 0 ≤ h r
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hq1_ne : q + 1 ≠ 0 := by linarith
  have h1 : h 1 = 0 := by
    dsimp [h]
    rw [Real.one_rpow]
    field_simp
    ring
  let p : ℝ := ((s - 1 : ℕ) : ℝ) / (s : ℝ)
  have hp_nonneg : 0 ≤ p := by positivity
  have hp_val : 0 ≤ h p := by
    rcases eq_or_lt_of_le hs with rfl | hs2
    · have hp0 : p = 0 := by simp [p]
      rw [hp0]
      dsimp [h]
      rw [Real.zero_rpow hq1_ne]
      norm_num
    · have hp_eq : p = 1 - 1 / (s : ℝ) := by
        dsimp [p]
        rw [Nat.cast_sub hs, Nat.cast_one]
        field_simp
      have hp_pos : 0 < p := by
        dsimp [p]
        have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < s - 1)
        exact div_pos hs1_pos hs_pos
      have hp_pow : p ^ (q + 1) = p * p ^ q := by
        rw [Real.rpow_add hp_pos q 1, Real.rpow_one]
        ring
      have h_factor : h p = (((s : ℝ) - 1) / q) *
          (1 - (1 + q / (s : ℝ)) * (1 - 1 / (s : ℝ)) ^ q) := by
        dsimp [h]
        rw [hp_pow, hp_eq]
        field_simp
        ring
      have h_exp1 : 1 + q / (s : ℝ) ≤ Real.exp (q / (s : ℝ)) := by
        simpa [add_comm] using Real.add_one_le_exp (q / (s : ℝ))
      have h_exp2 : (1 - 1 / (s : ℝ)) ^ q ≤ Real.exp (-(q / (s : ℝ))) := by
        have h1s_pos : 0 < 1 - 1 / (s : ℝ) := hp_eq ▸ hp_pos
        have hbase : 1 - 1 / (s : ℝ) ≤ Real.exp (-(1 / (s : ℝ))) := by
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (s : ℝ)))
        have hpow := Real.rpow_le_rpow h1s_pos.le hbase hq.le
        rw [← Real.exp_mul] at hpow
        have hmul_eq : -(1 / (s : ℝ)) * q = -(q / (s : ℝ)) := by ring
        rwa [hmul_eq] at hpow
      have h_prod_le : (1 + q / (s : ℝ)) * (1 - 1 / (s : ℝ)) ^ q ≤ 1 := by
        have h1s_nonneg : 0 ≤ (1 - 1 / (s : ℝ)) ^ q :=
          Real.rpow_nonneg (hp_eq ▸ hp_pos.le) q
        calc (1 + q / (s : ℝ)) * (1 - 1 / (s : ℝ)) ^ q
            ≤ Real.exp (q / (s : ℝ)) * Real.exp (-(q / (s : ℝ))) :=
              mul_le_mul h_exp1 h_exp2 h1s_nonneg (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [h_factor]
      have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      exact mul_nonneg (div_nonneg (by linarith) hq.le) (sub_nonneg.mpr h_prod_le)
  have hcont : Continuous h :=
    (continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))
  let h' : ℝ → ℝ :=
    fun x ↦ (s : ℝ) * (1 + 1 / q) - (1 + (s : ℝ) / q) * ((q + 1) * x ^ q)
  have hderiv : ∀ c : ℝ, 0 < c → HasDerivAt h (h' c) c := by
    intro c hc
    have hpow := Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl hc.ne')
    have hpow' : HasDerivAt (fun x : ℝ ↦ x ^ (q + 1)) ((q + 1) * c ^ q) c := by
      simpa [add_sub_cancel_right] using hpow
    exact (((hasDerivAt_const c (1 - (s : ℝ))).fun_add
      (HasDerivAt.const_mul ((s : ℝ) * (1 + 1 / q)) (hasDerivAt_id c))).fun_sub
      (HasDerivAt.const_mul (1 + (s : ℝ) / q) hpow')).congr_deriv (by ring)
  have hh'_eq : ∀ x : ℝ, h' x = ((q + 1) / q) * ((s : ℝ) - ((s : ℝ) + q) * x ^ q) := by
    intro x
    dsimp [h']
    field_simp
    ring
  let r₀ : ℝ := ((s : ℝ) / ((s : ℝ) + q)) ^ (1 / q)
  have hr₀_pow : r₀ ^ q = (s : ℝ) / ((s : ℝ) + q) := by
    dsimp [r₀]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
  by_cases hrr₀ : r ≤ r₀
  · rcases eq_or_lt_of_le hr_lo with rfl | hpr
    · exact hp_val
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hpr hcont.continuousOn
        (fun c hc ↦ hderiv c (lt_of_le_of_lt hp_nonneg hc.1))
      have hc_pos : 0 < c := lt_of_le_of_lt hp_nonneg hc.1
      have hcq : c ^ q ≤ (s : ℝ) / ((s : ℝ) + q) :=
        (Real.rpow_le_rpow hc_pos.le (hc.2.le.trans hrr₀) hq.le).trans_eq hr₀_pow
      have hh'_nonneg : 0 ≤ h' c := by
        rw [hh'_eq]
        have hmul : ((s : ℝ) + q) * c ^ q ≤ (s : ℝ) := (le_div_iff₀' (by positivity)).mp hcq
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hmul)
      have hdiff : 0 ≤ (h r - h p) / (r - p) := hslope ▸ hh'_nonneg
      have hpos : 0 < r - p := sub_pos.mpr hpr
      have hsub : 0 ≤ h r - h p := by
        calc 0 ≤ ((h r - h p) / (r - p)) * (r - p) := mul_nonneg hdiff hpos.le
          _ = h r - h p := div_mul_cancel₀ _ hpos.ne'
      exact hp_val.trans (sub_nonneg.mp hsub)
  · push Not at hrr₀
    rcases eq_or_lt_of_le hr_hi with rfl | hr1
    · exact h1.ge
    · have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) (1 / q)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hr1 hcont.continuousOn
        (fun c hc ↦ hderiv c (lt_trans (lt_trans hr₀_pos hrr₀) hc.1))
      have hcq : (s : ℝ) / ((s : ℝ) + q) ≤ c ^ q :=
        hr₀_pow.symm.trans_le (Real.rpow_le_rpow hr₀_pos.le (hrr₀.le.trans hc.1.le) hq.le)
      have hh'_nonpos : h' c ≤ 0 := by
        rw [hh'_eq]
        have hmul : (s : ℝ) ≤ ((s : ℝ) + q) * c ^ q := (div_le_iff₀' (by positivity)).mp hcq
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hmul)
      have hdiff : (h 1 - h r) / (1 - r) ≤ 0 := hslope ▸ hh'_nonpos
      have hnum : h 1 - h r ≤ 0 := by
        have hpos : 0 < 1 - r := sub_pos.mpr hr1
        calc h 1 - h r = ((h 1 - h r) / (1 - r)) * (1 - r) := (div_mul_cancel₀ _ hpos.ne').symm
          _ ≤ 0 * (1 - r) := mul_le_mul_of_nonneg_right hdiff hpos.le
          _ = 0 := zero_mul _
      linarith [h1]

/-- Discrete time-splitting optimization theorem: for any `T ≥ 1`, `n ≥ 1`, `q > 0`, and `A ≥ 0`,
there exists a burn-in index `t₀ ≤ T` achieving the continuous time-splitting minimax
generalization bound up to universal constants. -/
theorem exists_time_split_le_max_generalization_bound
    {T n : ℕ} {q A : ℝ}
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hq : 0 < q) (hA : 0 ≤ A) :
    ∃ t₀ ≤ T,
      (t₀ : ℝ) / (n : ℝ) +
          (A / (n : ℝ)) * ∑ t ∈ Finset.Icc (t₀ + 1) T,
            (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + q / (j : ℝ)) ≤
        (1 / (n : ℝ)) * max
          (A ^ (1 / (q + 1)) * (Real.exp 1 * (T : ℝ)) ^ (q / (q + 1)))
          ((1 + 1 / q) * A ^ (1 / (q + 1)) *
            (Real.exp 1 * (T : ℝ)) ^ (q / (q + 1)) - (A / q) * Real.exp q) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  let X : ℝ := A ^ (1 / (q + 1)) * (Real.exp 1 * (T : ℝ)) ^ (q / (q + 1))
  have hX_nonneg : 0 ≤ X := by positivity
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · refine ⟨0, Nat.zero_le T, ?_⟩
    simp only [Nat.cast_zero, zero_div, zero_add, zero_mul, add_zero]
    exact mul_nonneg (by positivity) (le_max_of_le_left hX_nonneg)
  let u : ℝ := A ^ (1 / (q + 1)) * (T : ℝ) ^ (q / (q + 1))
  have hu_pos : 0 < u := by positivity
  have hu_le_X : u ≤ X := by
    have h1e : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hTeT : (T : ℝ) ≤ Real.exp 1 * (T : ℝ) := le_mul_of_one_le_left hT_pos.le h1e
    have hpow : (T : ℝ) ^ (q / (q + 1)) ≤ (Real.exp 1 * (T : ℝ)) ^ (q / (q + 1)) :=
      Real.rpow_le_rpow hT_pos.le hTeT (by positivity)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  by_cases hTu : (T : ℝ) ≤ u
  · refine ⟨T, le_rfl, ?_⟩
    have hsum_zero : ∑ t ∈ Finset.Icc (T + 1) T,
        (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + q / (j : ℝ)) = 0 := by simp
    rw [hsum_zero, mul_zero, add_zero, ← one_div_mul_eq_div]
    exact mul_le_mul_of_nonneg_left (le_max_of_le_left (hTu.trans hu_le_X)) (by positivity)
  push Not at hTu
  let t₀ : ℕ := Nat.floor u
  have ht₀_le_u : (t₀ : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hu_lt_succ : u < (t₀ : ℝ) + 1 := Nat.lt_floor_add_one u
  have ht₀_lt_T : t₀ < T := by
    have hlt : (t₀ : ℝ) < (T : ℝ) := ht₀_le_u.trans_lt hTu
    exact_mod_cast hlt
  have ht₀_le_T : t₀ ≤ T := ht₀_lt_T.le
  refine ⟨t₀, ht₀_le_T, ?_⟩
  let s : ℕ := t₀ + 1
  have hs1 : 1 ≤ s := Nat.succ_pos t₀
  have hsT : s ≤ T := ht₀_lt_T
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  let Q : ℕ → ℝ := fun m ↦ ∏ j ∈ Finset.Icc (m + 1) T, (1 + q / (j : ℝ))
  have hsum_split : ∑ t ∈ Finset.Icc s T, (1 / (t : ℝ)) * Q t =
      (1 / (s : ℝ) + 1 / q) * Q s - 1 / q := by
    rw [sum_Icc_succ_left (fun t ↦ (1 / (t : ℝ)) * Q t) hsT,
      sum_div_mul_prod_one_add_div_eq hq.ne' hsT]
    dsimp [Q]
    ring
  have hQs_le : Q s ≤ ((T : ℝ) / (s : ℝ)) ^ q := prod_one_add_div_le hq.le hs1 hsT
  have hsum_le : ∑ t ∈ Finset.Icc s T, (1 / (t : ℝ)) * Q t ≤
      (1 / (s : ℝ) + 1 / q) * ((T : ℝ) / (s : ℝ)) ^ q - 1 / q := by
    rw [hsum_split]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hQs_le (by positivity)) (1 / q)
  have hq1_ne : q + 1 ≠ 0 := by linarith
  have hu_pow : u ^ (q + 1) = A * (T : ℝ) ^ q := by
    dsimp [u]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hA_pos.le, one_div_mul_cancel hq1_ne, Real.rpow_one,
      ← Real.rpow_mul hT_pos.le, div_mul_cancel₀ q hq1_ne]
  have hA_eq : A = u ^ (q + 1) / (T : ℝ) ^ q := by
    rw [hu_pow, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hT_pos q).ne']
  let F : ℝ → ℝ := fun z ↦ (1 + 1 / q) * z - z ^ (q + 1) / (q * (T : ℝ) ^ q)
  have h_core_le_Fu : (t₀ : ℝ) + A * ∑ t ∈ Finset.Icc s T, (1 / (t : ℝ)) * Q t ≤ F u := by
    have hstep1 : (t₀ : ℝ) + A * ∑ t ∈ Finset.Icc s T, (1 / (t : ℝ)) * Q t ≤
        (t₀ : ℝ) + A * ((1 / (s : ℝ) + 1 / q) * ((T : ℝ) / (s : ℝ)) ^ q - 1 / q) := by
      gcongr
    let r : ℝ := u / (s : ℝ)
    have hr_lo : ((s - 1 : ℕ) : ℝ) / (s : ℝ) ≤ r := by
      have hsm1 : ((s - 1 : ℕ) : ℝ) = (t₀ : ℝ) := by simp [s]
      rw [hsm1]
      exact div_le_div_of_nonneg_right ht₀_le_u hs_pos.le
    have hr_hi : r ≤ 1 := by
      have hus : u ≤ (s : ℝ) := by
        have hs_eq : (s : ℝ) = (t₀ : ℝ) + 1 := by simp [s]
        rw [hs_eq]
        exact hu_lt_succ.le
      exact (div_le_one hs_pos).mpr hus
    have hh_nonneg := time_split_h_nonneg hs1 hq hr_lo hr_hi
    have hdiff_eq :
        F u - ((t₀ : ℝ) + A * ((1 / (s : ℝ) + 1 / q) * ((T : ℝ) / (s : ℝ)) ^ q - 1 / q)) =
          (1 - (s : ℝ)) + (s : ℝ) * (1 + 1 / q) * r - (1 + (s : ℝ) / q) * r ^ (q + 1) := by
      have ht₀_eq : (t₀ : ℝ) = (s : ℝ) - 1 := by
        simp only [s, Nat.cast_add, Nat.cast_one]
        ring
      have hr_pow : r ^ (q + 1) = u ^ (q + 1) / (s : ℝ) ^ (q + 1) :=
        Real.div_rpow hu_pos.le hs_pos.le (q + 1)
      have hTs_q : ((T : ℝ) / (s : ℝ)) ^ q = (T : ℝ) ^ q / (s : ℝ) ^ q :=
        Real.div_rpow hT_pos.le hs_pos.le q
      have hs_pow : (s : ℝ) ^ (q + 1) = (s : ℝ) * (s : ℝ) ^ q := by
        rw [Real.rpow_add hs_pos q 1, Real.rpow_one]
        ring
      dsimp [F, r]
      rw [hA_eq, hTs_q, hr_pow, hs_pow, ht₀_eq]
      field_simp
      ring
    linarith
  have hFu_le_max : F u ≤ max X
      ((1 + 1 / q) * X - (A / q) * Real.exp q) := by
    have hmono := time_split_envelope_mono hT hq
    by_cases hXT : X ≤ (T : ℝ)
    · have hFX : F X = (1 + 1 / q) * X - (A / q) * Real.exp q := by
        have hX_pow : X ^ (q + 1) = A * (T : ℝ) ^ q * Real.exp q := by
          dsimp [X]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (Real.exp_pos 1).le hT_pos.le,
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hA_pos.le, one_div_mul_cancel hq1_ne, Real.rpow_one,
            ← Real.rpow_mul (Real.exp_pos 1).le, div_mul_cancel₀ q hq1_ne,
            ← Real.rpow_mul hT_pos.le, div_mul_cancel₀ q hq1_ne,
            Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
          ring
        dsimp [F]
        rw [hX_pow]
        field_simp
      have hFuX : F u ≤ F X :=
        hmono ⟨hu_pos.le, hTu.le⟩ ⟨hX_nonneg, hXT⟩ hu_le_X
      exact hFuX.trans (hFX ▸ le_max_right _ _)
    · push Not at hXT
      have hFT : F (T : ℝ) = (T : ℝ) := by
        have hT_pow : (T : ℝ) ^ (q + 1) = (T : ℝ) * (T : ℝ) ^ q := by
          rw [Real.rpow_add hT_pos q 1, Real.rpow_one]
          ring
        dsimp [F]
        rw [hT_pow]
        field_simp
        ring
      have hFuT : F u ≤ F (T : ℝ) :=
        hmono ⟨hu_pos.le, hTu.le⟩ ⟨hT_pos.le, le_rfl⟩ hTu.le
      calc F u ≤ F (T : ℝ) := hFuT
        _ = (T : ℝ) := hFT
        _ ≤ X := hXT.le
        _ ≤ max X ((1 + 1 / q) * X - (A / q) * Real.exp q) := le_max_left _ _
  have hLHS_eq : (t₀ : ℝ) / (n : ℝ) +
      (A / (n : ℝ)) * ∑ t ∈ Finset.Icc (t₀ + 1) T,
        (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + q / (j : ℝ)) =
      (1 / (n : ℝ)) * ((t₀ : ℝ) + A * ∑ t ∈ Finset.Icc s T, (1 / (t : ℝ)) * Q t) := by
    dsimp [s, Q]
    ring
  rw [hLHS_eq]
  dsimp [X] at hFu_le_max
  rw [← mul_assoc (1 + 1 / q)] at hFu_le_max
  exact mul_le_mul_of_nonneg_left (h_core_le_Fu.trans hFu_le_max) (by positivity)

end TimeSplitting

section LambertFreePower

/-! ### Lambert-free dimensional-free power bound -/

/-- Elementary Lambert-free power inequality: `w ^ (1 / (1 + w)) ≤ 3 / 2` for all `w > 0`. -/
theorem rpow_one_div_add_one_le_three_halves {w : ℝ} (hw : 0 < w) :
    w ^ (1 / (1 + w)) ≤ 3 / 2 := by
  by_cases hw1 : w ≤ 1
  · have h1 : w ^ (1 / (1 + w)) ≤ 1 := Real.rpow_le_one hw.le hw1 (by positivity)
    linarith
  · push Not at hw1
    have hlog_le : Real.log w ≤ w / Real.exp 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hw (Real.exp_pos 1))
      rw [Real.log_div hw.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      linarith
    have harg_le : Real.log w / (1 + w) ≤ (Real.exp 1)⁻¹ := by
      have hlog_pos : 0 < Real.log w := Real.log_pos hw1
      have h1 : Real.log w / (1 + w) ≤ Real.log w / w :=
        div_le_div_of_nonneg_left hlog_pos.le hw (by linarith)
      have h2 : Real.log w / w ≤ (Real.exp 1)⁻¹ := by
        rw [div_le_iff₀ hw, inv_mul_eq_div]
        exact hlog_le
      exact h1.trans h2
    have hrpow_eq : w ^ (1 / (1 + w)) = Real.exp (Real.log w / (1 + w)) := by
      rw [Real.rpow_def_of_pos hw, mul_one_div]
    have hexp_le : Real.exp ((Real.exp 1)⁻¹) ≤ 3 / 2 := by
      have hinv_lt : (Real.exp 1)⁻¹ < 37 / 100 := by
        have h27 : (100 / 37 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
      have h_sub_pos : (0 : ℝ) < 363 / 400 := by norm_num
      have h_quarter : (363 / 400 : ℝ) ≤ (Real.exp ((Real.exp 1)⁻¹ / 4))⁻¹ := by
        rw [← Real.exp_neg]
        have h1 : 1 - (Real.exp 1)⁻¹ / 4 ≤ Real.exp (-((Real.exp 1)⁻¹ / 4)) := by
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((Real.exp 1)⁻¹ / 4))
        linarith
      have hexp_q : Real.exp ((Real.exp 1)⁻¹ / 4) ≤ 400 / 363 := by
        have hinv := inv_anti₀ h_sub_pos h_quarter
        simpa using hinv
      have hexp_pow : Real.exp ((Real.exp 1)⁻¹) = (Real.exp ((Real.exp 1)⁻¹ / 4)) ^ 4 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        norm_num
        ring
      rw [hexp_pow]
      have h4 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_q 4
      linarith [h4, show (400 / 363 : ℝ) ^ 4 ≤ 3 / 2 by norm_num]
    rw [hrpow_eq]
    exact (Real.exp_le_exp.mpr harg_le).trans hexp_le

/-- Dimensional-free Lambert-free power bound:
for all `x ≥ 1` and `a > 0`, `x ^ (1 / (1 + a * x)) ≤ (3 / 2) * (1 + a⁻¹)`. -/
theorem rpow_one_div_add_one_mul_le {x a : ℝ} (hx : 1 ≤ x) (ha : 0 < a) :
    x ^ (1 / (1 + a * x)) ≤ (3 / 2 : ℝ) * (1 + a⁻¹) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hax_pos : 0 < a * x := mul_pos ha hx_pos
  have hsplit : x = a⁻¹ * (a * x) := by field_simp
  let p : ℝ := 1 / (1 + a * x)
  have hp_pos : 0 < p := by positivity
  have hp_le1 : p ≤ 1 := by
    dsimp [p]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hainv_le : (a⁻¹) ^ p ≤ 1 + a⁻¹ := by
    by_cases hainv1 : a⁻¹ ≤ 1
    · have h1 : (a⁻¹) ^ p ≤ 1 := Real.rpow_le_one (inv_nonneg.mpr ha.le) hainv1 hp_pos.le
      linarith [inv_pos.mpr ha]
    · push Not at hainv1
      have h1 : (a⁻¹) ^ p ≤ (a⁻¹) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hainv1.le hp_le1
      rw [Real.rpow_one] at h1
      linarith
  have hax_le : (a * x) ^ p ≤ 3 / 2 := rpow_one_div_add_one_le_three_halves hax_pos
  calc x ^ p
      = (a⁻¹ * (a * x)) ^ p := by rw [← hsplit]
    _ = (a⁻¹) ^ p * (a * x) ^ p := Real.mul_rpow (inv_nonneg.mpr ha.le) hax_pos.le
    _ ≤ (1 + a⁻¹) * (3 / 2 : ℝ) :=
        mul_le_mul hainv_le hax_le (Real.rpow_nonneg hax_pos.le p) (by positivity)
    _ = (3 / 2 : ℝ) * (1 + a⁻¹) := by ring

end LambertFreePower

section Witnesses

/-! ### Non-vacuity and sharpness witnesses -/

private theorem harmonic_telescoping_witness :
    ∑ t ∈ Finset.Icc (1 : ℕ) 2,
        (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) (2 : ℕ), (1 + (1 : ℝ) / (j : ℝ)) = 2 := by
  have h := sum_div_mul_prod_one_add_div_eq (q := (1 : ℝ)) (t₀ := 0) (T := 2) one_ne_zero
    (Nat.zero_le 2)
  have hprod : ∏ j ∈ Finset.Icc (0 + 1) (2 : ℕ), (1 + (1 : ℝ) / (j : ℝ)) = 3 := by
    rw [prod_Icc_succ_left (fun j : ℕ ↦ 1 + (1 : ℝ) / (j : ℝ)) (by omega)]
    simp only [Finset.Icc_self, Finset.prod_singleton]
    norm_num
  rw [hprod] at h
  simpa using h.trans (by norm_num)

private theorem const_stepsize_recurrence_sharpness_witness :
    (2 : ℝ) * ∑ t ∈ Finset.Icc (1 : ℕ) 2,
        (3 / 2 : ℝ) * ∏ _j ∈ Finset.Icc (t + 1) (2 : ℕ), (1 + (3 / 2 : ℝ) * 0) =
      (2 : ℝ) * 3 := by
  have hle := sum_const_prod_one_add_le_log (T := 2) (B := 2) (r := 0) (C := 3) (α := 3 / 2)
    (by omega) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hge : (2 : ℝ) * 3 ≤ (2 : ℝ) * ∑ t ∈ Finset.Icc (1 : ℕ) 2,
      (3 / 2 : ℝ) * ∏ _j ∈ Finset.Icc (t + 1) (2 : ℕ), (1 + (3 / 2 : ℝ) * 0) := by
    simp [Finset.sum_const, Nat.card_Icc]
    norm_num
  exact le_antisymm hle hge

private theorem time_split_generalization_witness :
    ∃ t₀ : ℕ, t₀ ≤ 2 ∧
      (t₀ : ℝ) / (1 : ℝ) +
          ((1 : ℝ) / (1 : ℝ)) * ∑ t ∈ Finset.Icc (t₀ + 1) (2 : ℕ),
            (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) (2 : ℕ), (1 + (1 : ℝ) / (j : ℝ)) ≤
        (1 / (1 : ℝ)) * max
          ((1 : ℝ) ^ (1 / ((1 : ℝ) + 1)) *
            (Real.exp 1 * (2 : ℝ)) ^ ((1 : ℝ) / ((1 : ℝ) + 1)))
          ((1 + 1 / (1 : ℝ)) * (1 : ℝ) ^ (1 / ((1 : ℝ) + 1)) *
            (Real.exp 1 * (2 : ℝ)) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) -
            ((1 : ℝ) / (1 : ℝ)) * Real.exp 1) := by
  simpa using exists_time_split_le_max_generalization_bound (T := 2) (n := 1) (q := 1) (A := 1)
    (by omega) (by omega) one_pos zero_le_one

private theorem rpow_one_div_add_one_witnesses :
    (1 : ℝ) ^ (1 / (1 + (1 : ℝ) * 1)) = 1 ∧
      (2 : ℝ) ^ (1 / (1 + (1 : ℝ) * 2)) ≤ (3 / 2 : ℝ) * (1 + (1 : ℝ)⁻¹) ∧
      (131 / 100 : ℝ) < (3 : ℝ) ^ (1 / (1 + (3 : ℝ))) := by
  refine ⟨Real.one_rpow _, rpow_one_div_add_one_mul_le (by norm_num) one_pos, ?_⟩
  have h1 : ((131 / 100 : ℝ) ^ (4 : ℕ)) ^ (1 / (4 : ℝ)) <
      (3 : ℝ) ^ (1 / (1 + (3 : ℝ))) := by
    have hbase : (131 / 100 : ℝ) ^ (4 : ℕ) < 3 := by norm_num
    have hpow := Real.rpow_lt_rpow (by positivity) hbase (by norm_num : (0 : ℝ) < 1 / 4)
    have h13 : (1 : ℝ) + 3 = 4 := by norm_num
    rwa [h13]
  have h2 : ((131 / 100 : ℝ) ^ (4 : ℕ)) ^ (1 / (4 : ℝ)) = 131 / 100 := by
    rw [← Real.rpow_natCast (131 / 100 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  rwa [h2] at h1

end Witnesses

end PaperLib.Optimization
