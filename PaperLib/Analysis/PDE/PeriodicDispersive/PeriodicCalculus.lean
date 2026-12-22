/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic Calculus for Dispersive Partial Differential Equations

This module develops periodic interval integration by parts, derivative-vanishing and
skew-adjointness identities for dispersive operators, higher-order cubic jet integral identities,
and parametric Leibniz differentiation under periodic interval integrals on open time domains.

## Main declarations

* **Periodic integration by parts and derivative vanishing**:
  `PeriodicDispersive.intervalIntegral_eq_zero_of_hasDerivAt_periodic`,
  `PeriodicDispersive.intervalIntegral_deriv_eq_zero`,
  `PeriodicDispersive.intervalIntegral_iteratedDeriv_succ_eq_zero`,
  `PeriodicDispersive.intervalIntegral_mul_deriv_eq_neg`,
  `PeriodicDispersive.intervalIntegral_iteratedDeriv_mul_succ_eq_neg`,
  `PeriodicDispersive.intervalIntegral_pow_mul_deriv_eq_zero`,
  `PeriodicDispersive.intervalIntegral_iteratedDeriv_mul_succ_self_eq_zero`.
* **Higher-order cubic periodic jet identities**:
  `PeriodicDispersive.intervalIntegral_deriv_sq_mul_iteratedDeriv_three`,
  `PeriodicDispersive.intervalIntegral_mul_iteratedDeriv_two_mul_three`,
  `PeriodicDispersive.intervalIntegral_sq_mul_deriv_mul_iteratedDeriv_two`,
  `PeriodicDispersive.intervalIntegral_cube_mul_iteratedDeriv_three`,
  `PeriodicDispersive.intervalIntegral_mul_deriv_mul_iteratedDeriv_four`.
* **Skew-adjointness and symmetry of periodic dispersive operators**:
  `PeriodicDispersive.intervalIntegral_deriv_mul_helmholtz_eq_zero`,
  `PeriodicDispersive.intervalIntegral_deriv_mul_biharmonic_eq_zero`,
  `PeriodicDispersive.intervalIntegral_helmholtz_self_eq`,
  `PeriodicDispersive.intervalIntegral_biharmonic_self_eq`.
* **Parametric differentiation under periodic interval integrals**:
  `PeriodicDispersive.contDiffOn_deriv_snd_of_contDiffOn`,
  `PeriodicDispersive.contDiffOn_iteratedDeriv_snd_of_contDiffOn`,
  `PeriodicDispersive.hasDerivAt_deriv_snd_of_contDiffOn`,
  `PeriodicDispersive.hasDerivAt_iteratedDeriv_snd_of_contDiffOn`,
  `PeriodicDispersive.hasDerivAt_intervalIntegral_of_contDiffOn_prod`,
  `PeriodicDispersive.hasDerivAt_intervalIntegral_zero_of_periodic_flux`,
  `PeriodicDispersive.eq_on_of_isPreconnected_hasDerivAt_zero`.

## Source correspondence

Reusable periodic dispersive calculus infrastructure supporting conservation laws,
skew-adjointness, energy identities, and time-invariance of conserved functionals on open time
intervals $I \subseteq \mathbb{R}$.

## References

* Qifeng Zhang, Tong Yan, Guang-hua Gao, *The energy method for high-order invariants in shallow
  water wave equations*, arXiv:2301.00990 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PeriodicDispersive

/-! ### Internal regularity and derivative helpers -/

private lemma hasDerivAt_iteratedDeriv_of_contDiff {n : WithTop ℕ∞} {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hk : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k
    (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk) x).hasDerivAt

private lemma continuous_iteratedDeriv_of_contDiff {n : WithTop ℕ∞} {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hk : (k : WithTop ℕ∞) ≤ n) :
    Continuous (iteratedDeriv k f) :=
  hf.continuous_iteratedDeriv k hk

private lemma hasDerivAt_self_of_contDiff {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hn : (1 : WithTop ℕ∞) ≤ n) (x : ℝ) :
    HasDerivAt f (deriv f x) x := by
  simpa only [Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv_of_contDiff (k := 0) hf hn x

private lemma hasDerivAt_deriv_of_contDiff {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hn : (2 : WithTop ℕ∞) ≤ n) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiff (k := 1) hf hn x

private lemma continuous_deriv_of_contDiff {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hn : (1 : WithTop ℕ∞) ≤ n) :
    Continuous (deriv f) := by
  simpa only [iteratedDeriv_one] using continuous_iteratedDeriv_of_contDiff (k := 1) hf hn

private lemma periodic_pow {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) (k : ℕ) :
    Function.Periodic (fun x ↦ f x ^ k) T := fun x ↦ by
  simp [hf x]

private lemma periodic_const_mul {f : ℝ → ℝ} {T : ℝ} (c : ℝ) (hf : Function.Periodic f T) :
    Function.Periodic (fun x ↦ c * f x) T := fun x ↦ by
  simp [hf x]

/-! ### Periodic interval integration by parts and derivative vanishing -/

/-- If `F : ℝ → ℝ` is `T`-periodic with continuous derivative `h` everywhere on `ℝ`, then the
interval integral of `h` over `[0, T]` vanishes. -/
theorem intervalIntegral_eq_zero_of_hasDerivAt_periodic {F h : ℝ → ℝ} {T : ℝ}
    (hF : ∀ x, HasDerivAt F (h x) x) (hh : Continuous h) (hper : Function.Periodic F T) :
    ∫ x in (0 : ℝ)..T, h x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) (hh.intervalIntegrable 0 T),
    sub_eq_zero]
  simpa using hper 0

/-- The interval integral of `deriv f` over one period `[0, T]` vanishes for every `C¹`
`T`-periodic function `f : ℝ → ℝ`. -/
theorem intervalIntegral_deriv_eq_zero {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, deriv f x = 0 :=
  intervalIntegral_eq_zero_of_hasDerivAt_periodic (fun x ↦ hasDerivAt_self_of_contDiff hf le_rfl x)
    (continuous_deriv_of_contDiff hf le_rfl) hper

/-- For every `n : ℕ`, the interval integral of `iteratedDeriv (n + 1) f` over one period `[0, T]`
vanishes for every `C^(n + 1)` `T`-periodic function `f : ℝ → ℝ`. -/
theorem intervalIntegral_iteratedDeriv_succ_eq_zero {n : ℕ} {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ (n + 1) f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, iteratedDeriv (n + 1) f x = 0 :=
  intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (fun x ↦ hasDerivAt_iteratedDeriv_of_contDiff hf le_rfl x)
    (continuous_iteratedDeriv_of_contDiff hf le_rfl) (hper.iteratedDeriv n)

/-- Periodic integration by parts on `[0, T]`: for `C¹` `T`-periodic functions `f, g : ℝ → ℝ`,
`∫ x in (0 : ℝ)..T, f x * deriv g x = - ∫ x in (0 : ℝ)..T, deriv f x * g x`. -/
theorem intervalIntegral_mul_deriv_eq_neg {f g : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hperf : Function.Periodic f T) (hperg : Function.Periodic g T) :
    ∫ x in (0 : ℝ)..T, f x * deriv g x = - ∫ x in (0 : ℝ)..T, deriv f x * g x := by
  have hdf := continuous_deriv_of_contDiff hf le_rfl
  have hdg := continuous_deriv_of_contDiff hg le_rfl
  have int1 : IntervalIntegrable (fun x ↦ deriv f x * g x) volume 0 T :=
    (hdf.mul hg.continuous).intervalIntegrable 0 T
  have int2 : IntervalIntegrable (fun x ↦ f x * deriv g x) volume 0 T :=
    (hf.continuous.mul hdg).intervalIntegrable 0 T
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ f x * g x) (h := fun x ↦ deriv f x * g x + f x * deriv g x)
    (fun x ↦ (hasDerivAt_self_of_contDiff hf le_rfl x).mul
      (hasDerivAt_self_of_contDiff hg le_rfl x))
    ((hdf.mul hg.continuous).add (hf.continuous.mul hdg)) (hperf.mul hperg)
  rw [intervalIntegral.integral_add int1 int2] at hzero
  linarith

/-- Higher-order periodic integration by parts on `[0, T]`: for `j, m : ℕ`, `C^(j + 1)` `T`-periodic
`f`, and `C^(m + 1)` `T`-periodic `g`, shifting one derivative reverses the sign of the integral. -/
theorem intervalIntegral_iteratedDeriv_mul_succ_eq_neg {j m : ℕ} {f g : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ (j + 1) f) (hg : ContDiff ℝ (m + 1) g)
    (hperf : Function.Periodic f T) (hperg : Function.Periodic g T) :
    ∫ x in (0 : ℝ)..T, iteratedDeriv j f x * iteratedDeriv (m + 1) g x =
      - ∫ x in (0 : ℝ)..T, iteratedDeriv (j + 1) f x * iteratedDeriv m g x := by
  have hfj := continuous_iteratedDeriv_of_contDiff hf (by exact_mod_cast Nat.le_succ j)
  have hfj1 := continuous_iteratedDeriv_of_contDiff hf le_rfl
  have hgm := continuous_iteratedDeriv_of_contDiff hg (by exact_mod_cast Nat.le_succ m)
  have hgm1 := continuous_iteratedDeriv_of_contDiff hg le_rfl
  have int1 : IntervalIntegrable (fun x ↦ iteratedDeriv (j + 1) f x * iteratedDeriv m g x)
      volume 0 T := (hfj1.mul hgm).intervalIntegrable 0 T
  have int2 : IntervalIntegrable (fun x ↦ iteratedDeriv j f x * iteratedDeriv (m + 1) g x)
      volume 0 T := (hfj.mul hgm1).intervalIntegrable 0 T
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ iteratedDeriv j f x * iteratedDeriv m g x)
    (h := fun x ↦ iteratedDeriv (j + 1) f x * iteratedDeriv m g x +
      iteratedDeriv j f x * iteratedDeriv (m + 1) g x)
    (fun x ↦ (hasDerivAt_iteratedDeriv_of_contDiff hf le_rfl x).mul
      (hasDerivAt_iteratedDeriv_of_contDiff hg le_rfl x))
    ((hfj1.mul hgm).add (hfj.mul hgm1))
    ((hperf.iteratedDeriv j).mul (hperg.iteratedDeriv m))
  rw [intervalIntegral.integral_add int1 int2] at hzero
  linarith

/-- For every `n : ℕ` and `C¹` `T`-periodic function `f : ℝ → ℝ`, the integral of
`f x ^ n * deriv f x` over `[0, T]` vanishes. -/
theorem intervalIntegral_pow_mul_deriv_eq_zero {n : ℕ} {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, f x ^ n * deriv f x = 0 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  refine intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ (1 / ((n : ℝ) + 1)) * f x ^ (n + 1))
    (fun x ↦ ?_)
    ((hf.continuous.pow n).mul (continuous_deriv_of_contDiff hf le_rfl))
    (periodic_const_mul (1 / ((n : ℝ) + 1)) (periodic_pow hper (n + 1)))
  refine (((hasDerivAt_self_of_contDiff hf le_rfl x).fun_pow (n + 1)).const_mul
    (1 / ((n : ℝ) + 1))).congr_deriv ?_
  push_cast
  field_simp

/-- For every `k : ℕ` and `C^(k + 1)` `T`-periodic function `f : ℝ → ℝ`, the integral of
`iteratedDeriv k f x * iteratedDeriv (k + 1) f x` over `[0, T]` vanishes. -/
theorem intervalIntegral_iteratedDeriv_mul_succ_self_eq_zero {k : ℕ} {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ (k + 1) f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, iteratedDeriv k f x * iteratedDeriv (k + 1) f x = 0 := by
  have hibp := intervalIntegral_iteratedDeriv_mul_succ_eq_neg hf hf hper hper
  have hcomm : (∫ x in (0 : ℝ)..T, iteratedDeriv (k + 1) f x * iteratedDeriv k f x) =
      ∫ x in (0 : ℝ)..T, iteratedDeriv k f x * iteratedDeriv (k + 1) f x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  linarith

/-! ### Higher-order cubic periodic integral identities -/

/-- For a `C³` `T`-periodic function `f : ℝ → ℝ`, integrating `(f')^2 f'''` over `[0, T]` equals
`-2` times the integral of `f' (f'')^2`. -/
theorem intervalIntegral_deriv_sq_mul_iteratedDeriv_three {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ 3 f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, deriv f x ^ 2 * iteratedDeriv 3 f x =
      -2 * ∫ x in (0 : ℝ)..T, deriv f x * iteratedDeriv 2 f x ^ 2 := by
  have hd1 := continuous_deriv_of_contDiff hf (by norm_num)
  have hd2 := continuous_iteratedDeriv_of_contDiff hf (k := 2) (by norm_num)
  have hd3 := continuous_iteratedDeriv_of_contDiff hf (k := 3) le_rfl
  have int1 : IntervalIntegrable (fun x ↦ 2 * (deriv f x * iteratedDeriv 2 f x ^ 2)) volume 0 T :=
    ((hd1.mul (hd2.pow 2)).const_mul 2).intervalIntegrable 0 T
  have int2 : IntervalIntegrable (fun x ↦ deriv f x ^ 2 * iteratedDeriv 3 f x) volume 0 T :=
    ((hd1.pow 2).mul hd3).intervalIntegrable 0 T
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ deriv f x ^ 2 * iteratedDeriv 2 f x)
    (h := fun x ↦ 2 * (deriv f x * iteratedDeriv 2 f x ^ 2) +
      deriv f x ^ 2 * iteratedDeriv 3 f x)
    (fun x ↦ (((hasDerivAt_deriv_of_contDiff hf (by norm_num) x).fun_pow 2).mul
      (hasDerivAt_iteratedDeriv_of_contDiff hf (k := 2) le_rfl x)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring))
    (((hd1.mul (hd2.pow 2)).const_mul 2).add ((hd1.pow 2).mul hd3))
    ((periodic_pow hper.deriv 2).mul (hper.iteratedDeriv 2))
  rw [intervalIntegral.integral_add int1 int2, intervalIntegral.integral_const_mul] at hzero
  linarith

/-- For a `C³` `T`-periodic function `f : ℝ → ℝ`, integrating `f f'' f'''` over `[0, T]` equals
`-(1 / 2)` times the integral of `f' (f'')^2`. -/
theorem intervalIntegral_mul_iteratedDeriv_two_mul_three {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ 3 f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, f x * iteratedDeriv 2 f x * iteratedDeriv 3 f x =
      -(1 / 2) * ∫ x in (0 : ℝ)..T, deriv f x * iteratedDeriv 2 f x ^ 2 := by
  have hd1 := continuous_deriv_of_contDiff hf (by norm_num)
  have hd2 := continuous_iteratedDeriv_of_contDiff hf (k := 2) (by norm_num)
  have hd3 := continuous_iteratedDeriv_of_contDiff hf (k := 3) le_rfl
  have int1 : IntervalIntegrable (fun x ↦ (1 / 2) * (deriv f x * iteratedDeriv 2 f x ^ 2))
      volume 0 T := ((hd1.mul (hd2.pow 2)).const_mul (1 / 2)).intervalIntegrable 0 T
  have int2 : IntervalIntegrable (fun x ↦ f x * iteratedDeriv 2 f x * iteratedDeriv 3 f x)
      volume 0 T := ((hf.continuous.mul hd2).mul hd3).intervalIntegrable 0 T
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ (1 / 2) * (f x * iteratedDeriv 2 f x ^ 2))
    (h := fun x ↦ (1 / 2) * (deriv f x * iteratedDeriv 2 f x ^ 2) +
      f x * iteratedDeriv 2 f x * iteratedDeriv 3 f x)
    (fun x ↦ (((hasDerivAt_self_of_contDiff hf (by norm_num) x).mul
      ((hasDerivAt_iteratedDeriv_of_contDiff hf (k := 2) le_rfl x).fun_pow 2)).const_mul
      (1 / 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring))
    (((hd1.mul (hd2.pow 2)).const_mul (1 / 2)).add ((hf.continuous.mul hd2).mul hd3))
    (periodic_const_mul (1 / 2) (hper.mul (periodic_pow (hper.iteratedDeriv 2) 2)))
  rw [intervalIntegral.integral_add int1 int2, intervalIntegral.integral_const_mul] at hzero
  linarith

/-- For a `C²` `T`-periodic function `f : ℝ → ℝ`, integrating `f^2 f' f''` over `[0, T]` equals
the negation of the integral of `f (f')^3`. -/
theorem intervalIntegral_sq_mul_deriv_mul_iteratedDeriv_two {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, f x ^ 2 * deriv f x * iteratedDeriv 2 f x =
      - ∫ x in (0 : ℝ)..T, f x * deriv f x ^ 3 := by
  have hd1 := continuous_deriv_of_contDiff hf (by norm_num)
  have hd2 := continuous_iteratedDeriv_of_contDiff hf (k := 2) le_rfl
  have int1 : IntervalIntegrable (fun x ↦ f x * deriv f x ^ 3) volume 0 T :=
    (hf.continuous.mul (hd1.pow 3)).intervalIntegrable 0 T
  have int2 : IntervalIntegrable (fun x ↦ f x ^ 2 * deriv f x * iteratedDeriv 2 f x) volume 0 T :=
    (((hf.continuous.pow 2).mul hd1).mul hd2).intervalIntegrable 0 T
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ (1 / 2) * (f x ^ 2 * deriv f x ^ 2))
    (h := fun x ↦ f x * deriv f x ^ 3 + f x ^ 2 * deriv f x * iteratedDeriv 2 f x)
    (fun x ↦ ((((hasDerivAt_self_of_contDiff hf (by norm_num) x).fun_pow 2).mul
      ((hasDerivAt_deriv_of_contDiff hf le_rfl x).fun_pow 2)).const_mul (1 / 2)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring))
    ((hf.continuous.mul (hd1.pow 3)).add (((hf.continuous.pow 2).mul hd1).mul hd2))
    (periodic_const_mul (1 / 2) ((periodic_pow hper 2).mul (periodic_pow hper.deriv 2)))
  rw [intervalIntegral.integral_add int1 int2] at hzero
  linarith

/-- For a `C³` `T`-periodic function `f : ℝ → ℝ`, integrating `f^3 f'''` over `[0, T]` equals
`3` times the integral of `f (f')^3`. -/
theorem intervalIntegral_cube_mul_iteratedDeriv_three {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ 3 f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, f x ^ 3 * iteratedDeriv 3 f x =
      3 * ∫ x in (0 : ℝ)..T, f x * deriv f x ^ 3 := by
  have hd1 := continuous_deriv_of_contDiff hf (by norm_num)
  have hd3 := continuous_iteratedDeriv_of_contDiff hf (k := 3) le_rfl
  have int1 : IntervalIntegrable (fun x ↦ f x ^ 3 * iteratedDeriv 3 f x) volume 0 T :=
    ((hf.continuous.pow 3).mul hd3).intervalIntegrable 0 T
  have int2 : IntervalIntegrable (fun x ↦ 3 * (f x * deriv f x ^ 3)) volume 0 T :=
    ((hf.continuous.mul (hd1.pow 3)).const_mul 3).intervalIntegrable 0 T
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ f x ^ 3 * iteratedDeriv 2 f x - (3 / 2) * (f x ^ 2 * deriv f x ^ 2))
    (h := fun x ↦ f x ^ 3 * iteratedDeriv 3 f x - 3 * (f x * deriv f x ^ 3))
    (fun x ↦ ((((hasDerivAt_self_of_contDiff hf (by norm_num) x).fun_pow 3).mul
      (hasDerivAt_iteratedDeriv_of_contDiff hf (k := 2) le_rfl x)).sub
      ((((hasDerivAt_self_of_contDiff hf (by norm_num) x).fun_pow 2).mul
        ((hasDerivAt_deriv_of_contDiff hf (by norm_num) x).fun_pow 2)).const_mul
        (3 / 2))).congr_deriv (by simp only [Nat.cast_ofNat]; ring))
    (((hf.continuous.pow 3).mul hd3).sub ((hf.continuous.mul (hd1.pow 3)).const_mul 3))
    (((periodic_pow hper 3).mul (hper.iteratedDeriv 2)).sub
      (periodic_const_mul (3 / 2) ((periodic_pow hper 2).mul (periodic_pow hper.deriv 2))))
  rw [intervalIntegral.integral_sub int1 int2, intervalIntegral.integral_const_mul] at hzero
  linarith

/-- For a `C⁴` `T`-periodic function `f : ℝ → ℝ`, integrating `f f' f''''` over `[0, T]` equals
`5 / 2` times the integral of `f' (f'')^2`. -/
theorem intervalIntegral_mul_deriv_mul_iteratedDeriv_four {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ 4 f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, f x * deriv f x * iteratedDeriv 4 f x =
      (5 / 2) * ∫ x in (0 : ℝ)..T, deriv f x * iteratedDeriv 2 f x ^ 2 := by
  have hd1 := continuous_deriv_of_contDiff hf (by norm_num)
  have hd2 := continuous_iteratedDeriv_of_contDiff hf (k := 2) (by norm_num)
  have hd3 := continuous_iteratedDeriv_of_contDiff hf (k := 3) (by norm_num)
  have hd4 := continuous_iteratedDeriv_of_contDiff hf (k := 4) le_rfl
  have int1 : IntervalIntegrable (fun x ↦ deriv f x ^ 2 * iteratedDeriv 3 f x) volume 0 T :=
    ((hd1.pow 2).mul hd3).intervalIntegrable 0 T
  have int2 : IntervalIntegrable (fun x ↦ f x * iteratedDeriv 2 f x * iteratedDeriv 3 f x)
      volume 0 T := ((hf.continuous.mul hd2).mul hd3).intervalIntegrable 0 T
  have int3 : IntervalIntegrable (fun x ↦ f x * deriv f x * iteratedDeriv 4 f x) volume 0 T :=
    ((hf.continuous.mul hd1).mul hd4).intervalIntegrable 0 T
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ f x * deriv f x * iteratedDeriv 3 f x)
    (h := fun x ↦ (deriv f x ^ 2 * iteratedDeriv 3 f x +
      f x * iteratedDeriv 2 f x * iteratedDeriv 3 f x) +
      f x * deriv f x * iteratedDeriv 4 f x)
    (fun x ↦ (((hasDerivAt_self_of_contDiff hf (by norm_num) x).mul
      (hasDerivAt_deriv_of_contDiff hf (by norm_num) x)).mul
      (hasDerivAt_iteratedDeriv_of_contDiff hf (k := 3) le_rfl x)).congr_deriv
      (by simp only [Pi.mul_apply]; ring))
    ((((hd1.pow 2).mul hd3).add ((hf.continuous.mul hd2).mul hd3)).add
      ((hf.continuous.mul hd1).mul hd4))
    ((hper.mul hper.deriv).mul (hper.iteratedDeriv 3))
  rw [intervalIntegral.integral_add (int1.add int2) int3,
    intervalIntegral.integral_add int1 int2] at hzero
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have h1 := intervalIntegral_deriv_sq_mul_iteratedDeriv_three hf3 hper
  have h2 := intervalIntegral_mul_iteratedDeriv_two_mul_three hf3 hper
  linarith

/-! ### Skew-adjointness and symmetry of periodic dispersive operators -/

/-- Skew-adjointness of `∂ₓ` against the Helmholtz operator `1 - μ ∂ₓ²` on `T`-periodic `C³`
functions. -/
theorem intervalIntegral_deriv_mul_helmholtz_eq_zero {μ T : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (hper : Function.Periodic g T) :
    ∫ x in (0 : ℝ)..T, deriv g x * (g x - μ * iteratedDeriv 2 g x) = 0 := by
  have hd1 := continuous_deriv_of_contDiff hg (by norm_num)
  have hd2 := continuous_iteratedDeriv_of_contDiff hg (k := 2) (by norm_num)
  refine intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ (1 / 2) * (g x ^ 2 - μ * deriv g x ^ 2))
    (fun x ↦ ?_)
    (hd1.mul (hg.continuous.sub (hd2.const_mul μ)))
    (periodic_const_mul (1 / 2) ((periodic_pow hper 2).sub
      (periodic_const_mul μ (periodic_pow hper.deriv 2))))
  refine ((((hasDerivAt_self_of_contDiff hg (by norm_num) x).fun_pow 2).sub
    (((hasDerivAt_deriv_of_contDiff hg (by norm_num) x).fun_pow 2).const_mul μ)).const_mul
    (1 / 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

/-- Skew-adjointness of `∂ₓ` against the biharmonic operator `1 + ∂ₓ⁴` on `T`-periodic `C⁵`
functions. -/
theorem intervalIntegral_deriv_mul_biharmonic_eq_zero {T : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 5 g) (hper : Function.Periodic g T) :
    ∫ x in (0 : ℝ)..T, deriv g x * (g x + iteratedDeriv 4 g x) = 0 := by
  have hd1 := continuous_deriv_of_contDiff hg (by norm_num)
  have hd4 := continuous_iteratedDeriv_of_contDiff hg (k := 4) (by norm_num)
  refine intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ (1 / 2) * g x ^ 2 + deriv g x * iteratedDeriv 3 g x -
      (1 / 2) * iteratedDeriv 2 g x ^ 2)
    (fun x ↦ ?_)
    (hd1.mul (hg.continuous.add hd4))
    (((periodic_const_mul (1 / 2) (periodic_pow hper 2)).add
      (hper.deriv.mul (hper.iteratedDeriv 3))).sub
      (periodic_const_mul (1 / 2) (periodic_pow (hper.iteratedDeriv 2) 2)))
  refine (((((hasDerivAt_self_of_contDiff hg (by norm_num) x).fun_pow 2).const_mul (1 / 2)).add
    ((hasDerivAt_deriv_of_contDiff hg (by norm_num) x).mul
      (hasDerivAt_iteratedDeriv_of_contDiff hg (k := 3) (by norm_num) x))).sub
    (((hasDerivAt_iteratedDeriv_of_contDiff hg (k := 2) (by norm_num) x).fun_pow 2).const_mul
      (1 / 2))).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

/-- Integration-by-parts quadratic form identity for the Helmholtz operator `1 - μ ∂ₓ²` on
`T`-periodic `C²` functions. -/
theorem intervalIntegral_helmholtz_self_eq {μ T : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, (f x - μ * iteratedDeriv 2 f x) * f x =
      ∫ x in (0 : ℝ)..T, (f x ^ 2 + μ * deriv f x ^ 2) := by
  have hd1 := continuous_deriv_of_contDiff hf (by norm_num)
  have hd2 := continuous_iteratedDeriv_of_contDiff hf (k := 2) le_rfl
  have int1 : IntervalIntegrable (fun x ↦ f x ^ 2 + μ * deriv f x ^ 2) volume 0 T :=
    ((hf.continuous.pow 2).add ((hd1.pow 2).const_mul μ)).intervalIntegrable 0 T
  have int2 : IntervalIntegrable (fun x ↦ (f x - μ * iteratedDeriv 2 f x) * f x) volume 0 T :=
    ((hf.continuous.sub (hd2.const_mul μ)).mul hf.continuous).intervalIntegrable 0 T
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ μ * (f x * deriv f x))
    (h := fun x ↦ (f x ^ 2 + μ * deriv f x ^ 2) - (f x - μ * iteratedDeriv 2 f x) * f x)
    (fun x ↦ (((hasDerivAt_self_of_contDiff hf (by norm_num) x).mul
      (hasDerivAt_deriv_of_contDiff hf le_rfl x)).const_mul μ).congr_deriv (by ring))
    (((hf.continuous.pow 2).add ((hd1.pow 2).const_mul μ)).sub
      ((hf.continuous.sub (hd2.const_mul μ)).mul hf.continuous))
    (periodic_const_mul μ (hper.mul hper.deriv))
  rw [intervalIntegral.integral_sub int1 int2] at hzero
  linarith

/-- Integration-by-parts quadratic form identity for the biharmonic operator `1 + ∂ₓ⁴` on
`T`-periodic `C⁴` functions. -/
theorem intervalIntegral_biharmonic_self_eq {T : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hper : Function.Periodic f T) :
    ∫ x in (0 : ℝ)..T, (f x + iteratedDeriv 4 f x) * f x =
      ∫ x in (0 : ℝ)..T, (f x ^ 2 + iteratedDeriv 2 f x ^ 2) := by
  have hd2 := continuous_iteratedDeriv_of_contDiff hf (k := 2) (by norm_num)
  have hd4 := continuous_iteratedDeriv_of_contDiff hf (k := 4) le_rfl
  have int1 : IntervalIntegrable (fun x ↦ (f x + iteratedDeriv 4 f x) * f x) volume 0 T :=
    ((hf.continuous.add hd4).mul hf.continuous).intervalIntegrable 0 T
  have int2 : IntervalIntegrable (fun x ↦ f x ^ 2 + iteratedDeriv 2 f x ^ 2) volume 0 T :=
    ((hf.continuous.pow 2).add (hd2.pow 2)).intervalIntegrable 0 T
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic
    (F := fun x ↦ f x * iteratedDeriv 3 f x - deriv f x * iteratedDeriv 2 f x)
    (h := fun x ↦ (f x + iteratedDeriv 4 f x) * f x - (f x ^ 2 + iteratedDeriv 2 f x ^ 2))
    (fun x ↦ (((hasDerivAt_self_of_contDiff hf (by norm_num) x).mul
      (hasDerivAt_iteratedDeriv_of_contDiff hf (k := 3) le_rfl x)).sub
      ((hasDerivAt_deriv_of_contDiff hf (by norm_num) x).mul
        (hasDerivAt_iteratedDeriv_of_contDiff hf (k := 2) (by norm_num) x))).congr_deriv
      (by ring))
    (((hf.continuous.add hd4).mul hf.continuous).sub ((hf.continuous.pow 2).add (hd2.pow 2)))
    ((hper.mul (hper.iteratedDeriv 3)).sub (hper.deriv.mul (hper.iteratedDeriv 2)))
  rw [intervalIntegral.integral_sub int1 int2] at hzero
  linarith

/-! ### Parametric differentiation under periodic interval integrals on open sets -/

/-- If `Function.uncurry u` is `C^(n + 1)` on `I ×ˢ Set.univ` with `I` open, then the spatial
derivative `(t, x) ↦ deriv (u t) x` is `C^n` on `I ×ˢ Set.univ`. -/
theorem contDiffOn_deriv_snd_of_contDiffOn {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ (n + 1) (Function.uncurry u) (I ×ˢ Set.univ)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (I ×ˢ Set.univ) := by
  have hu' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry u) (I ×ˢ Set.univ) := by
    exact_mod_cast hu
  have hswap : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1)
      (fun q : ℝ × ℝ ↦ u q.2 q.1) (Set.univ ×ˢ I) :=
    hu'.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq ↦ ⟨hq.2, hq.1⟩
  have hfderiv : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun q : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ u q.2 y) q.1 1) (Set.univ ×ˢ I) :=
    (hswap.fderiv_partial_of_isOpen (isOpen_univ.prod hI)).clm_apply
      (contDiffOn_const (c := (1 : ℝ)))
  have hcomp : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ fderiv ℝ (u p.1) p.2 1) (I ×ˢ Set.univ) :=
    hfderiv.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦
      ⟨Set.mem_univ p.2, hp.1⟩
  exact hcomp.congr fun p _ ↦ fderiv_apply_one_eq_deriv

/-- If `Function.uncurry u` is `C^(n + m)` on `I ×ˢ Set.univ` with `I` open, then the `m`-th
spatial derivative `(t, x) ↦ iteratedDeriv m (u t) x` is `C^n` on `I ×ˢ Set.univ`. -/
theorem contDiffOn_iteratedDeriv_snd_of_contDiffOn {n m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ (n + m) (Function.uncurry u) (I ×ˢ Set.univ)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ iteratedDeriv m (u p.1) p.2) (I ×ˢ Set.univ) := by
  induction m generalizing n with
  | zero =>
    have hu0 : ContDiffOn ℝ n (Function.uncurry u) (I ×ˢ Set.univ) := by
      rwa [Nat.cast_zero, add_zero] at hu
    exact hu0.congr fun p _ ↦ by rw [iteratedDeriv_zero]; rfl
  | succ m ih =>
    have hcast : ((n : WithTop ℕ∞) + ((m + 1 : ℕ) : WithTop ℕ∞)) =
        (((n + 1 : ℕ) : WithTop ℕ∞) + (m : WithTop ℕ∞)) := by
      push_cast
      ring
    have hu' : ContDiffOn ℝ ((n + 1 : ℕ) + m) (Function.uncurry u) (I ×ˢ Set.univ) :=
      hcast ▸ hu
    have hvm : ContDiffOn ℝ (n + 1)
        (Function.uncurry fun s y ↦ iteratedDeriv m (u s) y) (I ×ˢ Set.univ) :=
      ih hu'
    have hdv := contDiffOn_deriv_snd_of_contDiffOn hI hvm
    exact hdv.congr fun p _ ↦ by rw [iteratedDeriv_succ]

/-- Mixed partial derivative identity for a `C²` family on `I ×ˢ Set.univ` with `I` open:
`s ↦ deriv (u s) x` has derivative `deriv (fun y ↦ deriv (fun s ↦ u s y) t) x` at `t ∈ I`. -/
theorem hasDerivAt_deriv_snd_of_contDiffOn {I : Set ℝ} (hI : IsOpen I) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (I ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun s ↦ deriv (u s) x) (deriv (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  have hcd : ContDiffAt ℝ 2 (Function.uncurry u) (t, x) :=
    hu.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ x⟩)
  exact deriv_deriv_comm (g := Function.uncurry u) (by simpa using hcd) ▸
    hcd.differentiableAt_deriv_snd.hasDerivAt

/-- Higher-order mixed partial derivative identity for a `C^(m + 1)` family on `I ×ˢ Set.univ`
with `I` open: `s ↦ iteratedDeriv m (u s) x` has derivative
`iteratedDeriv m (fun y ↦ deriv (fun s ↦ u s y) t) x` at `t ∈ I`. -/
theorem hasDerivAt_iteratedDeriv_snd_of_contDiffOn {m : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ (m + 1) (Function.uncurry u) (I ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv m (u s) x)
      (iteratedDeriv m (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  induction m generalizing u with
  | zero =>
    have hcd : ContDiffAt ℝ 1 (Function.uncurry u) (t, x) :=
      hu.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ x⟩)
    have hd := TauCeti.hasDerivAt_parameterCurve_uncurry (hcd.differentiableAt one_ne_zero)
    have hderiv : deriv (fun s ↦ u s x) t = fderiv ℝ (Function.uncurry u) (t, x) (1, 0) :=
      hd.deriv
    simpa only [iteratedDeriv_zero, hderiv] using hd
  | succ m ih =>
    let v : ℝ → ℝ → ℝ := fun s y ↦ deriv (u s) y
    have hv : ContDiffOn ℝ (m + 1) (Function.uncurry v) (I ×ˢ Set.univ) :=
      contDiffOn_deriv_snd_of_contDiffOn hI hu
    have h1 := ih hv
    have hu2 : ContDiffOn ℝ 2 (Function.uncurry u) (I ×ˢ Set.univ) :=
      hu.of_le (by exact_mod_cast (by omega : 2 ≤ (m + 1) + 1))
    have hcomm : (fun y ↦ deriv (fun s ↦ v s y) t) =
        deriv (fun r ↦ deriv (fun s ↦ u s r) t) :=
      funext fun y ↦ (hasDerivAt_deriv_snd_of_contDiffOn hI hu2 ht y).deriv
    have h2 : HasDerivAt (fun s ↦ iteratedDeriv (m + 1) (u s) x)
        (iteratedDeriv (m + 1) (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
      simpa only [iteratedDeriv_succ', v, hcomm] using h1
    exact h2

/-- Parametric differentiation under an interval integral on `I ×ˢ Set.univ` with `I` open:
if `G` is `C¹` on `I ×ˢ Set.univ`, `t ∈ I`, and `G_t x` is the parameter derivative of
`s ↦ G (s, x)` at `t` for every `x`, then `s ↦ ∫ x in (0 : ℝ)..T, G (s, x)` has derivative
`∫ x in (0 : ℝ)..T, G_t x` at `t`. -/
theorem hasDerivAt_intervalIntegral_of_contDiffOn_prod {I : Set ℝ} (hI : IsOpen I)
    {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ)) {G_t : ℝ → ℝ} {T t : ℝ}
    (ht : t ∈ I) (hpart : ∀ x, HasDerivAt (fun s ↦ G (s, x)) (G_t x) t) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, G (s, x)) (∫ x in (0 : ℝ)..T, G_t x) t := by
  have hW : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
  have hsub : {t} ×ˢ Set.uIcc 0 T ⊆ I ×ˢ (Set.univ : Set ℝ) :=
    fun p hp ↦ ⟨hp.1 ▸ ht, Set.mem_univ p.2⟩
  obtain ⟨_, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hW hG hsub
  have hfeq : ∀ x : ℝ, fderiv ℝ G (t, x) (1, 0) = G_t x := fun x ↦ by
    have hdiff : DifferentiableAt ℝ G (t, x) :=
      (hG.differentiableOn one_ne_zero (t, x) ⟨ht, Set.mem_univ x⟩).differentiableAt
        (hW.mem_nhds ⟨ht, Set.mem_univ x⟩)
    simpa only [timeFDeriv_apply] using (hasDerivAt_parameterCurve hdiff).unique (hpart x)
  simpa only [hfeq] using hd

/-- Conservation law derivative criterion: if `G` is `C¹` on `I ×ˢ Set.univ` with `I` open and
at `t ∈ I` the parameter derivative `s ↦ G (s, x)` equals the spatial derivative of a
`T`-periodic function `Q`, then `s ↦ ∫ x in (0 : ℝ)..T, G (s, x)` has derivative `0` at `t`. -/
theorem hasDerivAt_intervalIntegral_zero_of_periodic_flux {I : Set ℝ} (hI : IsOpen I)
    {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ)) {Q var : ℝ → ℝ} {T t : ℝ}
    (ht : t ∈ I) (hflux : ∀ x, HasDerivAt Q (var x) x)
    (hpart : ∀ x, HasDerivAt (fun s ↦ G (s, x)) (var x) t)
    (hper : Function.Periodic Q T) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, G (s, x)) 0 t := by
  have hd : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, G (s, x)) (∫ x in (0 : ℝ)..T, var x) t :=
    hasDerivAt_intervalIntegral_of_contDiffOn_prod hI hG ht hpart
  have hW : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
  have hvar_eq : var = fun x ↦ fderiv ℝ G (t, x) (1, 0) := funext fun x ↦ by
    have hdiff : DifferentiableAt ℝ G (t, x) :=
      (hG.differentiableOn one_ne_zero (t, x) ⟨ht, Set.mem_univ x⟩).differentiableAt
        (hW.mem_nhds ⟨ht, Set.mem_univ x⟩)
    simpa only [timeFDeriv_apply] using (hpart x).unique (hasDerivAt_parameterCurve hdiff)
  have hvar_cont : Continuous var := by
    rw [hvar_eq]
    have hfderiv : ContinuousOn (fun x : ℝ ↦ fderiv ℝ G (t, x)) Set.univ :=
      (hG.continuousOn_fderiv_of_isOpen hW le_rfl).comp
        (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨ht, Set.mem_univ x⟩
    exact continuousOn_univ.mp (hfderiv.clm_apply continuousOn_const)
  have hint_zero : (∫ x in (0 : ℝ)..T, var x) = 0 :=
    intervalIntegral_eq_zero_of_hasDerivAt_periodic hflux hvar_cont hper
  rwa [hint_zero] at hd

/-- If `I : Set ℝ` is preconnected and `Φ : ℝ → ℝ` has derivative `0` at every `t ∈ I`, then `Φ`
is constant on `I`. -/
theorem eq_on_of_isPreconnected_hasDerivAt_zero {I : Set ℝ} (hI_conn : IsPreconnected I)
    {Φ : ℝ → ℝ} (hΦ : ∀ t ∈ I, HasDerivAt Φ 0 t) :
    ∀ t₁ ∈ I, ∀ t₂ ∈ I, Φ t₁ = Φ t₂ := by
  intro t₁ ht₁ t₂ ht₂
  have hsub : Set.uIcc t₁ t₂ ⊆ I := hI_conn.convex.ordConnected.uIcc_subset ht₁ ht₂
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hΦ t (hsub ht)) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  linarith

end PeriodicDispersive

end
