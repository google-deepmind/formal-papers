/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ZetaValues

/-!
# Arbitrary-Half-Plane Euler–Maclaurin Formula for `riemannZeta`

This module establishes the order-`2 r` Euler–Maclaurin expansion of `riemannZeta s` and the
corresponding asymptotic expansion of partial Dirichlet sums $\sum_{1 \le n < N} n^{-s}$ on every
left-extended half-plane $\mathrm{Re}(s) > 1 - 2 r$ ($s \neq 1$, $r \ge 1$).

## Main declarations

* `Asymptotics.zetaEMMain`, `Asymptotics.zetaEMMain_def`: order-`2 r` Euler–Maclaurin main
  approximation to `riemannZeta s` with cutoff `N`.
* `Asymptotics.norm_eval_ascPochhammer`: norm identity for the rising factorial polynomial
  `ascPochhammer ℂ m` evaluated at `s : ℂ`.
* `Asymptotics.norm_riemannZeta_sub_zetaEMMain_le`: explicit remainder bound on the full
  half-plane `1 - (2 * r : ℝ) < s.re` (`s ≠ 1`).
* `Asymptotics.sum_Ico_cpow_neg_sub_zeta_isBigO`: asymptotic expansion of partial sums
  $\sum_{n=1}^{N-1} n^{-s}$ with $O(N^{-(\mathrm{Re}(s) + 2r - 1)})$ error on
  `1 - (2 * r : ℝ) < s.re` (`s ≠ 1`).
* `Asymptotics.iteratedDeriv_one_sub_cpow_neg`: exact higher derivatives of
  `u ↦ ((1 - u : ℝ) : ℂ) ^ (-w)` on `u < 1` in terms of `ascPochhammer ℂ m`.
* `Asymptotics.not_sum_Ico_cpow_neg_one_isBigO_const`: sharpness witness at `s = 1`.

## References

* Anders Karlsson, Massimiliano Pallich, *Volumes of spheres and special values of zeta
  functions of $\mathbb{Z}$ and $\mathbb{Z}/n\mathbb{Z}$*, arXiv:2209.03590 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Real BigOperators Topology Interval
open Complex Filter Set MeasureTheory Asymptotics

namespace Asymptotics

/-! ### Rising Factorial Norm and Even Bernoulli Bound -/

/-- Norm of the rising factorial `(ascPochhammer ℂ m).eval s`. -/
theorem norm_eval_ascPochhammer (s : ℂ) (m : ℕ) :
    ‖(_root_.ascPochhammer ℂ m).eval s‖ = ∏ j ∈ Finset.range m, ‖s + (j : ℂ)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [_root_.ascPochhammer_succ_eval, norm_mul, ih, Finset.prod_range_succ]

/-- Explicit value `|(bernoulliFun (2 * k) x)| ≤ |(bernoulli (2 * k) : ℝ)|` for `x ∈ [0, 1]` and
`k ≠ 0`. -/
private lemma abs_bernoulliFun_even_le {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |bernoulliFun (2 * k) x| ≤ |(bernoulli (2 * k) : ℝ)| := by
  have hcos := hasSum_one_div_nat_pow_mul_cos hk hx
  have hzeta := hasSum_zeta_nat hk
  set c : ℝ := (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k).factorial : ℝ)
  have hc_pos : 0 < c := by positivity
  have hcos_eq : ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) * Real.cos (2 * Real.pi * n * x) =
      (-1 : ℝ) ^ (k + 1) * c * bernoulliFun (2 * k) x := by
    rw [hcos.tsum_eq, bernoulliFun]
    simp only [c]
    ring
  have hzeta_eq : ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) =
      (-1 : ℝ) ^ (k + 1) * c * (bernoulli (2 * k) : ℝ) := by
    rw [hzeta.tsum_eq]
    have h2 : (2 : ℝ) ^ (2 * k - 1) = (2 : ℝ) ^ (2 * k) / 2 := by
      rw [eq_div_iff (two_ne_zero' ℝ), ← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [c, h2, mul_pow]
    ring
  have hterm : ∀ n : ℕ, ‖1 / (n : ℝ) ^ (2 * k) * Real.cos (2 * Real.pi * n * x)‖ ≤
      1 / (n : ℝ) ^ (2 * k) := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖1 / (n : ℝ) ^ (2 * k) * Real.cos (2 * Real.pi * n * x)‖) :=
    hzeta.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have habs_le : |∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) * Real.cos (2 * Real.pi * n * x)| ≤
      ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) := by
    have hnorm := norm_tsum_le_tsum_norm hnorm_sum
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (Summable.tsum_le_tsum hterm hnorm_sum hzeta.summable)
  rw [hcos_eq, hzeta_eq] at habs_le
  have hzeta_nn : 0 ≤ (-1 : ℝ) ^ (k + 1) * c * (bernoulli (2 * k) : ℝ) := by
    rw [← hzeta_eq]
    exact tsum_nonneg fun _ ↦ by positivity
  have h1 : c * |bernoulliFun (2 * k) x| ≤ c * |(bernoulli (2 * k) : ℝ)| := by
    calc c * |bernoulliFun (2 * k) x|
        = |(-1 : ℝ) ^ (k + 1) * c * bernoulliFun (2 * k) x| := by
          simp [abs_mul, abs_pow, abs_of_pos hc_pos]
      _ ≤ (-1 : ℝ) ^ (k + 1) * c * (bernoulli (2 * k) : ℝ) := habs_le
      _ = |(-1 : ℝ) ^ (k + 1) * c * (bernoulli (2 * k) : ℝ)| := (abs_of_nonneg hzeta_nn).symm
      _ = c * |(bernoulli (2 * k) : ℝ)| := by
          simp [abs_mul, abs_pow, abs_of_pos hc_pos]
  exact le_of_mul_le_mul_left h1 hc_pos

/-! ### Euler–Maclaurin Main Approximation and Remainder Cells -/

/-- Order-`2 r` Euler–Maclaurin main approximation to `riemannZeta s` with cutoff `N`. -/
noncomputable def zetaEMMain (r N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
    (N : ℂ) ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
    ∑ k ∈ Finset.Icc 1 r,
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        (_root_.ascPochhammer ℂ (2 * k - 1)).eval s * (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))

/-- Definitional unfolding of `zetaEMMain`. -/
theorem zetaEMMain_def (r N : ℕ) (s : ℂ) :
    zetaEMMain r N s =
      (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
        (N : ℂ) ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
        ∑ k ∈ Finset.Icc 1 r,
          ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
            (_root_.ascPochhammer ℂ (2 * k - 1)).eval s *
            (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ))) := rfl

private noncomputable def emCell (k n : ℕ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (bernoulliFun k u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))

private lemma hasDerivAt_shift_cpow {n : ℕ} (hn : 1 ≤ n) (w : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ ↦ (((n : ℝ) + t : ℝ) : ℂ) ^ w)
      (w * (((n : ℝ) + u : ℝ) : ℂ) ^ (w - 1)) u := by
  have hpos : (0 : ℝ) < (n : ℝ) + u := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hslit : (((n : ℝ) + u : ℝ) : ℂ) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hpos]))
  have h1 : HasDerivAt (fun z : ℂ ↦ ((n : ℝ) : ℂ) + z) 1 (u : ℂ) :=
    (hasDerivAt_id (u : ℂ)).const_add ((n : ℝ) : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ (((n : ℝ) : ℂ) + z) ^ w)
      (w * (((n : ℝ) : ℂ) + (u : ℂ)) ^ (w - 1) * 1) (u : ℂ) :=
    h1.cpow_const (by simpa [ofReal_add] using hslit)
  simpa [Function.comp_def, ofReal_add] using h2.comp_ofReal

private lemma continuousOn_shift_cpow {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (((n : ℝ) + t : ℝ) : ℂ) ^ w) (uIcc (0 : ℝ) 1) := by
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  exact (hasDerivAt_shift_cpow hn w hu.1).continuousAt.continuousWithinAt

private lemma emCell_zero {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 1) :
    emCell 0 n s =
      ((((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s)) := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (((n : ℝ) + t : ℝ) : ℂ) ^ (1 - s) / (1 - s))
        ((bernoulliFun 0 u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + ((0 : ℕ) : ℂ)))) u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have h := (hasDerivAt_shift_cpow hn (1 - s) hu.1).div_const (1 - s)
    convert h using 1
    simp only [bernoulliFun_zero, ofReal_one, one_mul, Nat.cast_zero, add_zero]
    rw [mul_div_cancel_left₀ _ h1s]
    congr 1; ring
  have hcont : ContinuousOn
      (fun u : ℝ ↦ (bernoulliFun 0 u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + ((0 : ℕ) : ℂ))))
      (uIcc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun 0)).continuousOn.mul
      (continuousOn_shift_cpow hn _)
  rw [emCell, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hcast : (((n : ℝ) + (1 : ℝ) : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  have hcast0 : (((n : ℝ) + (0 : ℝ) : ℝ) : ℂ) = (n : ℂ) := by simp
  rw [hcast, hcast0, sub_div]

private lemma emCell_step_zero {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 1) :
    (1 / 2 : ℂ) * ((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) =
      (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) - s * emCell 1 n s := by
  let u : ℝ → ℂ := fun t ↦ (((n : ℝ) + t : ℝ) : ℂ) ^ (-s)
  let u' : ℝ → ℂ := fun t ↦ (-s) * (((n : ℝ) + t : ℝ) : ℂ) ^ (-(s + 1))
  let v : ℝ → ℂ := fun t ↦ (bernoulliFun 1 t : ℂ)
  let v' : ℝ → ℂ := fun t ↦ (bernoulliFun 0 t : ℂ)
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) 1) := continuousOn_shift_cpow hn (-s)
  have hv_cont : ContinuousOn v (uIcc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun 1)).continuousOn
  have hu_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' t) t := by
    intro t ht
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one, mem_Ioo] at ht
    have h := hasDerivAt_shift_cpow hn (-s) ht.1.le
    convert h using 1
    dsimp [u']; congr 2; ring
  have hv_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' t) t := fun t _ ↦ by
    simpa [v, v'] using (hasDerivAt_bernoulliFun 1 t).ofReal_comp
  have hu'_int : IntervalIntegrable u' volume 0 1 :=
    (continuousOn_const.mul (continuousOn_shift_cpow hn (-(s + 1)))).intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume 0 1 :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun 0)).continuousOn.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hLHS : ∫ t in (0 : ℝ)..1, u t * v' t = emCell 0 n s := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [u, v', mul_comm]
  have hRHS_int : ∫ t in (0 : ℝ)..1, u' t * v t = (-s) * emCell 1 n s := by
    rw [emCell, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [u', v]; push_cast; ring
  rw [hLHS, emCell_zero hn hs, hRHS_int] at hibp
  have hv1 : v 1 = (1 / 2 : ℂ) := by simp [v, bernoulliFun_one]; norm_num
  have hv0 : v 0 = -(1 / 2 : ℂ) := by simp [v, bernoulliFun_one]
  have hu1 : u 1 = ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    simp only [u]; congr 1; push_cast; rfl
  have hu0 : u 0 = (n : ℂ) ^ (-s) := by simp [u]
  rw [hv1, hv0, hu1, hu0] at hibp
  linear_combination -hibp

private lemma emCell_step {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (s : ℂ) :
    emCell k n s =
      ((bernoulli (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ)) *
        (((n + 1 : ℕ) : ℂ) ^ (-(s + (k : ℂ))) - (n : ℂ) ^ (-(s + (k : ℂ)))) +
      ((s + (k : ℂ)) / ((k + 1 : ℕ) : ℂ)) * emCell (k + 1) n s := by
  let u : ℝ → ℂ := fun t ↦ (((n : ℝ) + t : ℝ) : ℂ) ^ (-(s + (k : ℂ)))
  let u' : ℝ → ℂ := fun t ↦
    (-(s + (k : ℂ))) * (((n : ℝ) + t : ℝ) : ℂ) ^ (-(s + ((k + 1 : ℕ) : ℂ)))
  let v : ℝ → ℂ := fun t ↦ ((bernoulliFun (k + 1) t / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)
  let v' : ℝ → ℂ := fun t ↦ (bernoulliFun k t : ℂ)
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) 1) := continuousOn_shift_cpow hn _
  have hv_cont : ContinuousOn v (uIcc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp ((continuous_bernoulliFun (k + 1)).div_const _)).continuousOn
  have hu_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' t) t := by
    intro t ht
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one, mem_Ioo] at ht
    have h := hasDerivAt_shift_cpow hn (-(s + (k : ℂ))) ht.1.le
    convert h using 1
    dsimp [u']; congr 2; push_cast; ring
  have hv_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' t) t := fun t _ ↦ by
    simpa [v, v'] using (antideriv_bernoulliFun k t).ofReal_comp
  have hu'_int : IntervalIntegrable u' volume 0 1 :=
    (continuousOn_const.mul (continuousOn_shift_cpow hn _)).intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume 0 1 :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun k)).continuousOn.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hLHS : ∫ t in (0 : ℝ)..1, u t * v' t = emCell k n s := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [u, v', mul_comm]
  have hRHS_int : ∫ t in (0 : ℝ)..1, u' t * v t =
      (-(s + (k : ℂ)) / ((k + 1 : ℕ) : ℂ)) * emCell (k + 1) n s := by
    rw [emCell, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [u', v]; push_cast; ring
  have hk1 : k + 1 ≠ 1 := by omega
  have hv1 : v 1 = (bernoulli (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) := by
    simp [v, bernoulliFun_endpoints_eq_of_ne_one hk1, bernoulliFun_eval_zero]
  have hv0 : v 0 = (bernoulli (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) := by
    simp [v, bernoulliFun_eval_zero]
  have hu1 : u 1 = ((n + 1 : ℕ) : ℂ) ^ (-(s + (k : ℂ))) := by
    simp only [u]; congr 1; push_cast; rfl
  have hu0 : u 0 = (n : ℂ) ^ (-(s + (k : ℂ))) := by simp [u]
  rw [hLHS, hRHS_int, hv1, hv0, hu1, hu0] at hibp
  linear_combination hibp

private lemma emCell_expand {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℂ) * ((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) =
      (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) -
      (∑ j ∈ Finset.Ico 1 m,
        ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) * (_root_.ascPochhammer ℂ j).eval s *
          (((n + 1 : ℕ) : ℂ) ^ (-(s + (j : ℂ))) - (n : ℂ) ^ (-(s + (j : ℂ))))) -
      ((_root_.ascPochhammer ℂ m).eval s / (m.factorial : ℂ)) * emCell m n s := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, sub_zero, _root_.ascPochhammer_one,
      Polynomial.eval_X, Nat.factorial_one, Nat.cast_one, div_one]
    exact emCell_step_zero hn hs
  | succ m hm ih =>
    rw [ih, emCell_step hm hn s, Finset.sum_Ico_succ_top hm]
    have hfac : ((m + 1).factorial : ℂ) = (m.factorial : ℂ) * ((m + 1 : ℕ) : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [_root_.ascPochhammer_succ_eval, hfac]
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfn : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
    ring

private lemma emCell_sum_even_eq (r : ℕ) (s : ℂ) (a : ℕ → ℂ) :
    (∑ j ∈ Finset.Ico 1 (2 * r),
        ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) *
          (_root_.ascPochhammer ℂ j).eval s * a j) =
      ∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          (_root_.ascPochhammer ℂ (2 * k - 1)).eval s * a (2 * k - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · have hIco' : Finset.Ico 1 (2 * (r + 1)) =
          insert (2 * r + 1) (insert (2 * r) (Finset.Ico 1 (2 * r))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hIcc' : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hodd : bernoulli (2 * r + 1) = 0 :=
        bernoulli_eq_zero_of_odd ⟨r, rfl⟩ (by omega)
      rw [hIco', Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        hodd, Rat.cast_zero, zero_div, zero_mul, zero_mul, zero_add, ih,
        hIcc', Finset.sum_insert (by simp),
        show 2 * (r + 1) - 1 = 2 * r + 1 by omega, show 2 * (r + 1) = 2 * r + 1 + 1 by omega]

private lemma norm_emCell_even_le {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {s : ℂ}
    (hs : 1 - (2 * r : ℝ) < s.re) :
    ‖emCell (2 * r) n s‖ ≤
      |(bernoulli (2 * r) : ℝ)| / (s.re + (2 * r : ℝ) - 1) *
        ((n : ℝ) ^ (-(s.re + (2 * r : ℝ) - 1)) -
          ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (2 * r : ℝ) - 1))) := by
  have hα_pos : 0 < s.re + (2 * r : ℝ) - 1 := by linarith
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hint_bd : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖(bernoulliFun (2 * r) u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + ((2 * r : ℕ) : ℂ)))‖ ≤
        |(bernoulli (2 * r) : ℝ)| * ((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ))) := fun u hu ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
    have hre : (-(s + ((2 * r : ℕ) : ℂ))).re = -(s.re + (2 * r : ℝ)) := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right
      (abs_bernoulliFun_even_le (k := r) (by omega) ⟨hu.1.le, hu.2⟩)
      (Real.rpow_nonneg (by linarith [hu.1]) _)
  have hcont_rhs : ContinuousOn (fun u : ℝ ↦ |(bernoulli (2 * r) : ℝ)| *
      ((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ)))) (uIcc (0 : ℝ) 1) := by
    refine continuousOn_const.mul ?_
    refine ((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [Pi.add_apply, id_eq]
    linarith [hu.1]
  have hnorm_le : ‖emCell (2 * r) n s‖ ≤
      ∫ u in (0 : ℝ)..1, |(bernoulli (2 * r) : ℝ)| * ((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ))) := by
    rw [emCell]
    exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall hint_bd) hcont_rhs.intervalIntegrable
  have heval : ∫ u in (0 : ℝ)..1, ((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ))) =
      ((n : ℝ) ^ (-(s.re + (2 * r : ℝ) - 1)) -
        ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (2 * r : ℝ) - 1))) / (s.re + (2 * r : ℝ) - 1) := by
    set α : ℝ := s.re + (2 * r : ℝ) - 1
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(((n : ℝ) + t) ^ (-α) / α))
          (((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ)))) u := fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu
      have hpos : 0 < (n : ℝ) + u := by linarith [hu.1]
      have h1 : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + t) ^ (-α))
          ((-α) * ((n : ℝ) + u) ^ (-α - 1)) u := by
        simpa using ((hasDerivAt_id u).const_add (n : ℝ)).rpow_const (Or.inl hpos.ne') (p := -α)
      convert (h1.div_const α).neg using 1
      have hαne : α ≠ 0 := hα_pos.ne'
      rw [show -α - 1 = -(s.re + (2 * r : ℝ)) by dsimp [α]; ring]
      field_simp
    have hcont : ContinuousOn (fun u : ℝ ↦ ((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ))))
        (uIcc (0 : ℝ) 1) := by
      refine ((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_
      rw [uIcc_of_le zero_le_one] at hu
      simp only [Pi.add_apply, id_eq]
      linarith [hu.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hcast : (n : ℝ) + (1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, add_zero]; ring
  rw [intervalIntegral.integral_const_mul, heval] at hnorm_le
  exact hnorm_le.trans_eq (by ring)

private lemma hasSum_telesc_rpow_neg {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    HasSum (fun m : ℕ ↦ ((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α))
      ((N : ℝ) ^ (-α)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ M : ℕ, ∑ m ∈ Finset.range M,
        (((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α)) =
        (N : ℝ) ^ (-α) - ((N + M : ℕ) : ℝ) ^ (-α) := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; ring
    simp_rw [hsum]
    have hadd : Tendsto (fun M : ℕ ↦ N + M) atTop atTop := by
      simpa [add_comm] using tendsto_add_atTop_nat N
    have hlim : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop.comp hadd)
    simpa using tendsto_const_nhds.sub hlim
  · intro m
    rw [sub_nonneg]
    have hle : ((N + m : ℕ) : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + m by omega)
    exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)

private lemma summable_emCell_even {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) {s : ℂ}
    (hs : 1 - (2 * r : ℝ) < s.re) :
    Summable (fun m : ℕ ↦ emCell (2 * r) (N + m) s) := by
  set α : ℝ := s.re + (2 * r : ℝ) - 1
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hdom : Summable (fun m : ℕ ↦
      |(bernoulli (2 * r) : ℝ)| / α *
        (((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α))) :=
    (hasSum_telesc_rpow_neg hN hα_pos).summable.mul_left _
  exact Summable.of_norm_bounded hdom fun m ↦ norm_emCell_even_le hr (by omega) hs

private lemma norm_tsum_emCell_even_le {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) {s : ℂ}
    (hs : 1 - (2 * r : ℝ) < s.re) :
    ‖∑' m : ℕ, emCell (2 * r) (N + m) s‖ ≤
      |(bernoulli (2 * r) : ℝ)| /
        ((s.re + (2 * r : ℝ) - 1) * (N : ℝ) ^ (s.re + (2 * r : ℝ) - 1)) := by
  set α : ℝ := s.re + (2 * r : ℝ) - 1
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hdom := (hasSum_telesc_rpow_neg hN hα_pos).mul_left (|(bernoulli (2 * r) : ℝ)| / α)
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖emCell (2 * r) (N + m) s‖) :=
    (summable_emCell_even hr hN hs).norm
  calc ‖∑' m : ℕ, emCell (2 * r) (N + m) s‖
      ≤ ∑' m : ℕ, ‖emCell (2 * r) (N + m) s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, (|(bernoulli (2 * r) : ℝ)| / α *
          (((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α))) :=
        Summable.tsum_le_tsum (fun m ↦ norm_emCell_even_le hr (by omega) hs) hnorm_sum
          hdom.summable
    _ = |(bernoulli (2 * r) : ℝ)| / α * (N : ℝ) ^ (-α) := hdom.tsum_eq
    _ = |(bernoulli (2 * r) : ℝ)| / (α * (N : ℝ) ^ α) := by
        rw [Real.rpow_neg (by positivity), div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]

private lemma differentiable_emCell {k n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℂ (fun s : ℂ ↦ emCell k n s) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s u ↦ (bernoulliFun k u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun s u ↦
    -(bernoulliFun k u : ℂ) * Complex.log (((n : ℝ) + u : ℝ) : ℂ) *
      (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))
  have hpos_u : ∀ u ∈ Icc (0 : ℝ) 1, (0 : ℝ) < (n : ℝ) + u := fun u hu ↦ by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hu.1]
  have hcont_F : ∀ s : ℂ, ContinuousOn (F s) (uIcc (0 : ℝ) 1) := fun s ↦
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun k)).continuousOn.mul
      (continuousOn_shift_cpow hn _)
  have hcont_prod : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2)
      (Metric.closedBall s₀ 1 ×ˢ Icc (0 : ℝ) 1) := by
    intro p hp
    have hpos : (0 : ℝ) < (n : ℝ) + p.2 := hpos_u p.2 hp.2
    have hslit : (((n : ℝ) + p.2 : ℝ) : ℂ) ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hpos]))
    have hq : ContinuousAt (fun q : ℂ × ℝ ↦ (((n : ℝ) + q.2 : ℝ) : ℂ)) p := by fun_prop
    have hlog : ContinuousAt (fun q : ℂ × ℝ ↦ Complex.log (((n : ℝ) + q.2 : ℝ) : ℂ)) p :=
      ContinuousAt.comp (f := fun q : ℂ × ℝ ↦ (((n : ℝ) + q.2 : ℝ) : ℂ))
        (Complex.hasDerivAt_log hslit).continuousAt hq
    have hcpow : ContinuousAt (fun q : ℂ × ℝ ↦
        (((n : ℝ) + q.2 : ℝ) : ℂ) ^ (-(q.1 + (k : ℂ)))) p :=
      ContinuousAt.cpow (by fun_prop) (by fun_prop) (Or.inl (by simp [hpos]))
    have hbern : ContinuousAt (fun q : ℂ × ℝ ↦ -(bernoulliFun k q.2 : ℂ)) p := by fun_prop
    exact ((hbern.mul hlog).mul hcpow).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall s₀ 1 |>.prod isCompact_Icc).exists_bound_of_continuousOn
    hcont_prod
  have hcont_F' : ContinuousOn (F' s₀) (uIcc (0 : ℝ) 1) := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    have hc := hcont_prod (s₀, u) ⟨Metric.mem_closedBall_self zero_le_one, hu⟩
    exact hc.comp (continuous_const.prodMk continuous_id).continuousWithinAt
      fun v hv ↦ ⟨Metric.mem_closedBall_self zero_le_one,
        by simpa [uIcc_of_le zero_le_one] using hv⟩
  have hsub : uIoc (0 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one, uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (s := Metric.closedBall s₀ 1)
    (F := F) (F' := F') (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦ ((hcont_F s).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (hcont_F s₀).intervalIntegrable
    ((hcont_F'.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun u hu s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      exact hC (s, u) ⟨hs, hu.1.le, hu.2⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun u hu s _ ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      have hpos : (0 : ℝ) < (n : ℝ) + u := hpos_u u ⟨hu.1.le, hu.2⟩
      have hne : (((n : ℝ) + u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hlin : HasDerivAt (fun w : ℂ ↦ -(w + (k : ℂ))) (-1) s :=
        ((hasDerivAt_id s).add_const (k : ℂ)).neg
      convert (hlin.const_cpow (Or.inl hne)).const_mul (bernoulliFun k u : ℂ) using 1
      dsimp [F']; ring)
  exact hdiff.2.differentiableAt

private lemma riemannZeta_eq_em_of_one_lt_re {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      zetaEMMain r N s -
        ((_root_.ascPochhammer ℂ (2 * r)).eval s / ((2 * r).factorial : ℂ)) *
          ∑' m : ℕ, emCell (2 * r) (N + m) s := by
  have hs_ne1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; linarith
  have hzeta_has : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    exact hsum.hasSum
  have hLHS_telesc : ∀ M : ℕ,
      (∑ m ∈ Finset.range M,
          (1 / 2 : ℂ) * (((N + m : ℕ) : ℂ) ^ (-s) + ((N + m + 1 : ℕ) : ℂ) ^ (-s))) =
      (∑ m ∈ Finset.range M, ((N + m : ℕ) : ℂ) ^ (-s)) -
        (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (1 / 2 : ℂ) * ((N + M : ℕ) : ℂ) ^ (-s) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hcast : ((N + (M + 1) : ℕ) : ℂ) = ((N + M + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast]; ring
  have htelesc_pow : ∀ (w : ℂ) (M : ℕ),
      ∑ m ∈ Finset.range M,
          (((N + m + 1 : ℕ) : ℂ) ^ w - ((N + m : ℕ) : ℂ) ^ w) =
        ((N + M : ℕ) : ℂ) ^ w - (N : ℂ) ^ w := fun w M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((N + (M + 1) : ℕ) : ℂ) = ((N + M + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast]; ring
  have hpart : ∀ M : ℕ,
      (∑ n ∈ Finset.Ico 1 (N + M), (n : ℂ) ^ (-s)) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
        (1 / 2 : ℂ) * ((N + M : ℕ) : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
        (((N + M : ℕ) : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) -
      (∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          (_root_.ascPochhammer ℂ (2 * k - 1)).eval s *
          (((N + M : ℕ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ))) -
            (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ))))) -
      ((_root_.ascPochhammer ℂ (2 * r)).eval s / ((2 * r).factorial : ℂ)) *
        ∑ m ∈ Finset.range M, emCell (2 * r) (N + m) s := by
    intro M
    have hsplit : ∑ n ∈ Finset.Ico 1 (N + M), (n : ℂ) ^ (-s) =
        (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
          ∑ m ∈ Finset.range M, ((N + m : ℕ) : ℂ) ^ (-s) := by
      rw [← Finset.sum_Ico_consecutive (f := fun n : ℕ ↦ (n : ℂ) ^ (-s)) hN (Nat.le_add_right N M)]
      congr 1
      exact (Finset.sum_Ico_eq_sum_range (fun n : ℕ ↦ (n : ℂ) ^ (-s)) N (N + M)).trans (by simp)
    have hcell_sum :
        (∑ m ∈ Finset.range M,
            (1 / 2 : ℂ) * (((N + m : ℕ) : ℂ) ^ (-s) + ((N + m + 1 : ℕ) : ℂ) ^ (-s))) =
        (∑ m ∈ Finset.range M,
            ((((N + m + 1 : ℕ) : ℂ) ^ (1 - s) - ((N + m : ℕ) : ℂ) ^ (1 - s)) / (1 - s))) -
        (∑ j ∈ Finset.Ico 1 (2 * r),
            ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) *
              (_root_.ascPochhammer ℂ j).eval s *
              (∑ m ∈ Finset.range M,
                (((N + m + 1 : ℕ) : ℂ) ^ (-(s + (j : ℂ))) -
                  ((N + m : ℕ) : ℂ) ^ (-(s + (j : ℂ)))))) -
        ((_root_.ascPochhammer ℂ (2 * r)).eval s / ((2 * r).factorial : ℂ)) *
          ∑ m ∈ Finset.range M, emCell (2 * r) (N + m) s := by
      have hpt : ∀ m : ℕ,
          (1 / 2 : ℂ) * (((N + m : ℕ) : ℂ) ^ (-s) + ((N + m + 1 : ℕ) : ℂ) ^ (-s)) =
          ((((N + m + 1 : ℕ) : ℂ) ^ (1 - s) - ((N + m : ℕ) : ℂ) ^ (1 - s)) / (1 - s)) -
          (∑ j ∈ Finset.Ico 1 (2 * r),
            ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) *
              (_root_.ascPochhammer ℂ j).eval s *
              (((N + m + 1 : ℕ) : ℂ) ^ (-(s + (j : ℂ))) -
                ((N + m : ℕ) : ℂ) ^ (-(s + (j : ℂ))))) -
          ((_root_.ascPochhammer ℂ (2 * r)).eval s / ((2 * r).factorial : ℂ)) *
            emCell (2 * r) (N + m) s :=
        fun m ↦ emCell_expand (by omega) hs_ne1 (2 * r) (by omega)
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    have hpole_tel :
        (∑ m ∈ Finset.range M,
            (((N + m + 1 : ℕ) : ℂ) ^ (1 - s) - ((N + m : ℕ) : ℂ) ^ (1 - s)) / (1 - s)) =
          (((N + M : ℕ) : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
      rw [← Finset.sum_div, htelesc_pow]
    simp_rw [htelesc_pow] at hcell_sum
    rw [hpole_tel, emCell_sum_even_eq] at hcell_sum
    rw [hsplit]
    linear_combination hcell_sum - hLHS_telesc M
  have hlim_pow : ∀ w : ℂ, w.re < 0 →
      Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℂ) ^ w) atTop (𝓝 0) := by
    intro w hw
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ M : ℕ, ‖((N + M : ℕ) : ℂ) ^ w‖ = ((N + M : ℕ) : ℝ) ^ w.re := fun M ↦ by
      have hpos : (0 : ℝ) < ((N + M : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + M by omega)
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos w
    simp_rw [hnorm]
    have hadd : Tendsto (fun M : ℕ ↦ N + M) atTop atTop := by
      simpa [add_comm] using tendsto_add_atTop_nat N
    have h1 : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hadd
    simpa [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop (show 0 < -w.re by linarith)).comp h1
  have hlim_zeta : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Ico 1 (N + M), (n : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    refine (hzeta_has.tendsto_sum_nat.comp (tendsto_add_atTop_nat (N - 1))).congr fun M ↦ ?_
    dsimp only [Function.comp_apply]
    have hNM : M + (N - 1) = N + M - 1 := by omega
    rw [hNM, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show ((1 + m : ℕ) : ℂ) = (m : ℂ) + 1 by push_cast; ring, one_div, cpow_neg]
  have hlim_LHS : Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.Ico 1 (N + M), (n : ℂ) ^ (-s)) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
        (1 / 2 : ℂ) * ((N + M : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s - (1 / 2 : ℂ) * (N : ℂ) ^ (-s))) := by
    simpa using (hlim_zeta.sub tendsto_const_nhds).add
      ((hlim_pow (-s) (by simp; linarith)).const_mul (1 / 2 : ℂ))
  have hlim_pole : Tendsto (fun M : ℕ ↦
      (((N + M : ℕ) : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s))
      atTop (𝓝 ((N : ℂ) ^ (1 - s) / (s - 1))) := by
    have h := ((hlim_pow (1 - s) (by simp; linarith)).sub
      (tendsto_const_nhds (x := (N : ℂ) ^ (1 - s)))).div_const (1 - s)
    convert h using 2
    rw [zero_sub, neg_div, ← div_neg, neg_sub]
  have hlim_bern : Tendsto (fun M : ℕ ↦
      ∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          (_root_.ascPochhammer ℂ (2 * k - 1)).eval s *
          (((N + M : ℕ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ))) -
            (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))))
      atTop (𝓝 (-(∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          (_root_.ascPochhammer ℂ (2 * k - 1)).eval s *
          (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))))) := by
    rw [← Finset.sum_neg_distrib]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hre : (-(s + (2 * k - 1 : ℕ))).re < 0 := by
      simp only [neg_re, add_re, natCast_re]
      have : (0 : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by positivity
      linarith
    have h := ((hlim_pow _ hre).sub
      (tendsto_const_nhds (x := (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))))).const_mul
      (((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        (_root_.ascPochhammer ℂ (2 * k - 1)).eval s)
    simpa using h
  have hlim_rem : Tendsto (fun M : ℕ ↦
      ((_root_.ascPochhammer ℂ (2 * r)).eval s / ((2 * r).factorial : ℂ)) *
        ∑ m ∈ Finset.range M, emCell (2 * r) (N + m) s)
      atTop (𝓝 (((_root_.ascPochhammer ℂ (2 * r)).eval s / ((2 * r).factorial : ℂ)) *
        ∑' m : ℕ, emCell (2 * r) (N + m) s)) :=
    ((summable_emCell_even hr hN (by linarith)).hasSum.tendsto_sum_nat).const_mul _
  have hlim_RHS :=
    ((tendsto_const_nhds (x := ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)).add hlim_pole).sub
      hlim_bern).sub hlim_rem
  have heq := tendsto_nhds_unique (hlim_LHS.congr hpart) hlim_RHS
  rw [zetaEMMain]
  linear_combination heq

private lemma differentiableOn_tsum_emCell_even {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {σ₀ : ℝ} (hσ₀ : 1 - (2 * r : ℝ) < σ₀) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' m : ℕ, emCell (2 * r) (N + m) s) {s : ℂ | σ₀ < s.re} := by
  let U : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set α₀ : ℝ := σ₀ + (2 * r : ℝ) - 1
  have hα₀_pos : 0 < α₀ := by dsimp [α₀]; linarith
  have hu_sum : Summable (fun m : ℕ ↦ |(bernoulli (2 * r) : ℝ)| / α₀ *
      (((N + m : ℕ) : ℝ) ^ (-α₀) - ((N + m + 1 : ℕ) : ℝ) ^ (-α₀))) :=
    (hasSum_telesc_rpow_neg hN hα₀_pos).summable.mul_left _
  refine differentiableOn_tsum_of_summable_norm hu_sum
    (fun m ↦ (differentiable_emCell (k := 2 * r) (n := N + m) (by omega)).differentiableOn)
    hU_open fun m s hs ↦ ?_
  have hs0 : σ₀ < s.re := hs
  have h1m : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + m by omega)
  change ‖emCell (2 * r) (N + m) s‖ ≤ _
  rw [emCell]
  have hnorm_le : ‖∫ u in (0 : ℝ)..1,
      (bernoulliFun (2 * r) u : ℂ) * ((((N + m : ℕ) : ℝ) + u : ℝ) : ℂ) ^
        (-(s + ((2 * r : ℕ) : ℂ)))‖ ≤
      ∫ u in (0 : ℝ)..1,
        |(bernoulli (2 * r) : ℝ)| * (((N + m : ℕ) : ℝ) + u) ^ (-(σ₀ + (2 * r : ℝ))) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun u hu ↦ ?_) ?_
    · have h1u : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) + u := by linarith [hu.1, h1m]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have hre : (-(s + ((2 * r : ℕ) : ℂ))).re ≤ -(σ₀ + (2 * r : ℝ)) := by
        simp only [neg_re, add_re, natCast_re]
        push_cast
        linarith [hs0]
      exact mul_le_mul (abs_bernoulliFun_even_le (k := r) (by omega) ⟨hu.1.le, hu.2⟩)
        (Real.rpow_le_rpow_of_exponent_le h1u hre) (by positivity) (abs_nonneg _)
    · refine (continuousOn_const.mul
        (((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_))
        |>.intervalIntegrable
      rw [uIcc_of_le zero_le_one] at hu
      simp only [Pi.add_apply, id_eq]; linarith [hu.1, h1m]
  have heval : ∫ u in (0 : ℝ)..1, (((N + m : ℕ) : ℝ) + u) ^ (-(σ₀ + (2 * r : ℝ))) =
      (((N + m : ℕ) : ℝ) ^ (-α₀) - ((N + m + 1 : ℕ) : ℝ) ^ (-α₀)) / α₀ := by
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -((((N + m : ℕ) : ℝ) + t) ^ (-α₀) / α₀))
          ((((N + m : ℕ) : ℝ) + u) ^ (-(σ₀ + (2 * r : ℝ)))) u := fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu
      have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith [hu.1, h1m]
      have h1' : HasDerivAt (fun t : ℝ ↦ (((N + m : ℕ) : ℝ) + t) ^ (-α₀))
          ((-α₀) * (((N + m : ℕ) : ℝ) + u) ^ (-α₀ - 1)) u := by
        simpa using ((hasDerivAt_id u).const_add ((N + m : ℕ) : ℝ)).rpow_const
          (Or.inl hpos.ne') (p := -α₀)
      convert (h1'.div_const α₀).neg using 1
      have hαne : α₀ ≠ 0 := hα₀_pos.ne'
      rw [show -α₀ - 1 = -(σ₀ + (2 * r : ℝ)) by dsimp [α₀]; ring]
      field_simp
    have hcont : ContinuousOn (fun u : ℝ ↦ (((N + m : ℕ) : ℝ) + u) ^ (-(σ₀ + (2 * r : ℝ))))
        (uIcc (0 : ℝ) 1) := by
      refine ((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_
      rw [uIcc_of_le zero_le_one] at hu
      simp only [Pi.add_apply, id_eq]; linarith [hu.1, h1m]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hcast : ((N + m : ℕ) : ℝ) + (1 : ℝ) = ((N + m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, add_zero]; ring
  rw [intervalIntegral.integral_const_mul, heval] at hnorm_le
  exact hnorm_le.trans_eq (by ring)

private lemma isPreconnected_re_gt_diff_one {σ₀ : ℝ} (hσ₀ : σ₀ < 1) :
    IsPreconnected ({s : ℂ | σ₀ < s.re} \ {1}) := by
  let U : Set ℂ := {s : ℂ | σ₀ < s.re} \ {1}
  let A : Set ℂ := {s : ℂ | σ₀ < s.re ∧ 0 < s.im}
  let B : Set ℂ := {s : ℂ | σ₀ < s.re ∧ s.im < 0}
  let C : Set ℂ := {s : ℂ | 1 < s.re}
  let L : ℝ → Set ℂ := fun x ↦ {s : ℂ | s.re = x ∧ 0 ≤ s.im}
  have hA : IsPreconnected A := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    simp only [A, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_im, mul_im] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy.1, hy.2]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hB : IsPreconnected B := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    simp only [B, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_im, mul_im] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy.1, hy.2]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hC : IsPreconnected C := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    simp only [C, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · nlinarith
  have hM : IsPreconnected ((A ∪ C) ∪ B) := by
    have hAC : IsPreconnected (A ∪ C) :=
      hA.union ((2 : ℂ) + I) (by simp [A]; linarith) (by simp [C]) hC
    exact hAC.union ((2 : ℂ) - I) (Or.inr (by simp [C])) (by simp [B]; linarith) hB
  let M : Set ℂ := (A ∪ C) ∪ B
  have hL : ∀ x : ℝ, IsPreconnected (L x) := fun x ↦ by
    refine Convex.isPreconnected fun z hz w hw a b ha hb hab ↦ ?_
    simp only [L, mem_ofPred_eq, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_zero] at hz hw ⊢
    exact ⟨by linear_combination x * hab + a * hz.1 + b * hw.1,
      add_nonneg (mul_nonneg ha hz.2) (mul_nonneg hb hw.2)⟩
  have hML : ∀ x ∈ Ioo σ₀ 1, IsPreconnected (M ∪ L x) := fun x hx ↦
    hM.union ((x : ℂ) + I)
      (Or.inl (Or.inl (by simp [A, hx.1]))) (by simp [L]) (hL x)
  have hU_eq : (M ∪ ⋃ x ∈ Ioo σ₀ 1, M ∪ L x) = U := by
    ext z
    simp only [M, U, A, B, C, L, mem_union, mem_iUnion, mem_ofPred_eq, Set.mem_sdiff,
      mem_singleton_iff, exists_prop]
    constructor
    · rintro ((((⟨hr, hi⟩ | hr) | ⟨hr, hi⟩)) |
        ⟨x, hx, (((⟨hr, hi⟩ | hr) | ⟨hr, hi⟩) | ⟨hr, hi⟩)⟩)
      · exact ⟨hr, fun h ↦ by rw [h, one_im] at hi; linarith⟩
      · exact ⟨by linarith, fun h ↦ by rw [h, one_re] at hr; linarith⟩
      · exact ⟨hr, fun h ↦ by rw [h, one_im] at hi; linarith⟩
      · exact ⟨hr, fun h ↦ by rw [h, one_im] at hi; linarith⟩
      · exact ⟨by linarith, fun h ↦ by rw [h, one_re] at hr; linarith⟩
      · exact ⟨hr, fun h ↦ by rw [h, one_im] at hi; linarith⟩
      · exact ⟨hr ▸ hx.1, fun h ↦ by rw [h, one_re] at hr; linarith [hx.2]⟩
    · rintro ⟨hr, hne⟩
      rcases lt_trichotomy z.im 0 with hi | hi | hi
      · exact Or.inl (Or.inr ⟨hr, hi⟩)
      · rcases lt_trichotomy z.re 1 with hlt | heq | hgt
        · exact Or.inr ⟨z.re, ⟨hr, hlt⟩, Or.inr ⟨rfl, hi.ge⟩⟩
        · exact absurd (Complex.ext (by simp [heq]) (by simp [hi])) hne
        · exact Or.inl (Or.inl (Or.inr hgt))
      · exact Or.inl (Or.inl (Or.inl ⟨hr, hi⟩))
  change IsPreconnected U
  rw [← hU_eq]
  refine hM.union (2 : ℂ) (Or.inl (Or.inr (by simp [C])))
    (mem_iUnion.mpr ⟨(σ₀ + 1) / 2, mem_iUnion.mpr
      ⟨⟨by linarith, by linarith⟩, Or.inl (Or.inl (Or.inr (by simp [C])))⟩⟩) ?_
  rw [← Set.sUnion_image]
  refine isPreconnected_sUnion (2 : ℂ) (c := (fun x ↦ M ∪ L x) '' Ioo σ₀ 1) ?_ ?_
  · rintro _ ⟨_, _, rfl⟩
    exact Or.inl (Or.inl (Or.inr (by simp [C])))
  · rintro _ ⟨x, hx, rfl⟩
    exact hML x hx

private lemma differentiableOn_zetaEMMain {r N : ℕ} (hN : 1 ≤ N) {σ₀ : ℝ} :
    DifferentiableOn ℂ (zetaEMMain r N) ({s : ℂ | σ₀ < s.re} \ {1}) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let U : Set ℂ := {s : ℂ | σ₀ < s.re} \ {1}
  have h1 : DifferentiableOn ℂ (fun s : ℂ ↦ ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) U := by
    refine DifferentiableOn.fun_sum fun n hn ↦ ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      rw [Finset.mem_Ico] at hn; exact_mod_cast (show n ≠ 0 by omega)
    exact (differentiable_id.neg.const_cpow (Or.inl hn0)).differentiableOn
  have h2 : DifferentiableOn ℂ (fun s : ℂ ↦ (N : ℂ) ^ (1 - s) / (s - 1)) U :=
    ((differentiable_const (1 : ℂ) |>.sub differentiable_id).const_cpow
      (Or.inl hN0)).differentiableOn.div (differentiable_id.sub_const 1).differentiableOn
      fun s hs ↦ sub_ne_zero.mpr hs.2
  have h3 : DifferentiableOn ℂ (fun s : ℂ ↦ (1 / 2 : ℂ) * (N : ℂ) ^ (-s)) U :=
    ((differentiable_id.neg.const_cpow (Or.inl hN0)).const_mul _).differentiableOn
  have h4 : DifferentiableOn ℂ (fun s : ℂ ↦ ∑ k ∈ Finset.Icc 1 r,
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        (_root_.ascPochhammer ℂ (2 * k - 1)).eval s * (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))) U := by
    refine DifferentiableOn.fun_sum fun k _ ↦ ?_
    exact ((((_root_.ascPochhammer ℂ (2 * k - 1)).differentiable).const_mul _).mul
      ((differentiable_id.add_const _).neg.const_cpow (Or.inl hN0))).differentiableOn
  exact ((h1.add h2).add h3).add h4

private lemma riemannZeta_eq_em {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1 - (2 * r : ℝ) < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      zetaEMMain r N s -
        ((_root_.ascPochhammer ℂ (2 * r)).eval s / ((2 * r).factorial : ℂ)) *
          ∑' m : ℕ, emCell (2 * r) (N + m) s := by
  let σ₀ : ℝ := min ((1 - (2 * r : ℝ) + s.re) / 2) 0
  have hσ₀_gt : 1 - (2 * r : ℝ) < σ₀ := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact lt_min (by linarith) (by linarith)
  have hσ₀_lt1 : σ₀ < 1 := (min_le_right _ _).trans_lt zero_lt_one
  have hs_re_gt : σ₀ < s.re := by
    rcases le_or_gt s.re 0 with h | h
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact (min_le_right _ _).trans_lt h
  let U : Set ℂ := {z : ℂ | σ₀ < z.re} \ {1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  let g : ℂ → ℂ := fun z ↦ zetaEMMain r N z -
    ((_root_.ascPochhammer ℂ (2 * r)).eval z / ((2 * r).factorial : ℂ)) *
      ∑' m : ℕ, emCell (2 * r) (N + m) z
  have hζ_an : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_riemannZeta hz.2).differentiableWithinAt) hU_open
  have hg_diff : DifferentiableOn ℂ g U :=
    (differentiableOn_zetaEMMain hN).sub
      ((((_root_.ascPochhammer ℂ (2 * r)).differentiable).div_const _).differentiableOn.mul
        ((differentiableOn_tsum_emCell_even hr hN hσ₀_gt).mono sdiff_subset))
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have h2U : (2 : ℂ) ∈ U :=
    ⟨(min_le_right _ _).trans_lt (by norm_num : (0 : ℝ) < (2 : ℂ).re), by norm_num⟩
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] g := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact riemannZeta_eq_em_of_one_lt_re hr hN hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hζ_an hg_an
    (isPreconnected_re_gt_diff_one hσ₀_lt1) h2U hev ⟨hs_re_gt, hs1⟩

/-! ### Half-Plane Remainder Bound and Asymptotic Expansion -/

/-- Explicit order-`2 r` Euler–Maclaurin remainder bound for `riemannZeta s` on the half-plane
`1 - 2 r < s.re` (`s ≠ 1`). -/
theorem norm_riemannZeta_sub_zetaEMMain_le {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1 - (2 * r : ℝ) < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - zetaEMMain r N s‖ ≤
      |(bernoulli (2 * r) : ℝ)| / ((2 * r).factorial : ℝ) *
        ‖(_root_.ascPochhammer ℂ (2 * r)).eval s‖ /
          ((s.re + (2 * r : ℝ) - 1) * (N : ℝ) ^ (s.re + (2 * r : ℝ) - 1)) := by
  have heq := riemannZeta_eq_em hr hN hs hs1
  have hsub : riemannZeta s - zetaEMMain r N s =
      -((_root_.ascPochhammer ℂ (2 * r)).eval s / ((2 * r).factorial : ℂ)) *
        ∑' m : ℕ, emCell (2 * r) (N + m) s := by
    linear_combination heq
  rw [hsub, norm_mul, norm_neg, norm_div, Complex.norm_natCast]
  have hrem := norm_tsum_emCell_even_le hr hN hs
  exact (mul_le_mul_of_nonneg_left hrem
    (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))).trans_eq (by ring)

/-- All-orders asymptotic Euler–Maclaurin expansion of $\sum_{n=1}^{N-1} n^{-s}$ valid on every
half-plane $\mathrm{Re}(s) > 1 - 2 r$ ($s \neq 1$, $r \ge 1$). -/
theorem sum_Ico_cpow_neg_sub_zeta_isBigO (r : ℕ) (hr : 1 ≤ r) {s : ℂ}
    (hs : 1 - (2 * r : ℝ) < s.re) (hs1 : s ≠ 1) :
    (fun N : ℕ ↦ (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) -
      (riemannZeta s - (N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) -
        ∑ k ∈ Finset.Icc 1 r,
          ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
            (_root_.ascPochhammer ℂ (2 * k - 1)).eval s * (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))))
      =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-(s.re + (2 * r : ℝ) - 1))) := by
  set C : ℝ := |(bernoulli (2 * r) : ℝ)| / ((2 * r).factorial : ℝ) *
    ‖(_root_.ascPochhammer ℂ (2 * r)).eval s‖ / (s.re + (2 * r : ℝ) - 1)
  refine IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hbound := norm_riemannZeta_sub_zetaEMMain_le hr hN hs hs1
  have hid : (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) -
      (riemannZeta s - (N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) -
        ∑ k ∈ Finset.Icc 1 r,
          ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
            (_root_.ascPochhammer ℂ (2 * k - 1)).eval s *
            (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))) =
      -(riemannZeta s - zetaEMMain r N s) := by
    rw [zetaEMMain_def]; ring
  rw [hid, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  refine hbound.trans_eq ?_
  rw [Real.rpow_neg (Nat.cast_nonneg N), div_mul_eq_div_div, div_eq_mul_inv]

/-! ### Higher Derivatives of `(1 - u) ^ (-w)` and Sharpness Witness -/

/-- For `u < 1` and `w : ℂ`, the `m`-th derivative of `t ↦ ((1 - t : ℝ) : ℂ) ^ (-w)` equals
`(ascPochhammer ℂ m).eval w * ((1 - u : ℝ) : ℂ) ^ (-(w + m))`. -/
theorem iteratedDeriv_one_sub_cpow_neg (m : ℕ) (w : ℂ) {u : ℝ} (hu : u < 1) :
    iteratedDeriv m (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-w)) u =
      (_root_.ascPochhammer ℂ m).eval w * ((1 - u : ℝ) : ℂ) ^ (-(w + (m : ℂ))) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-w)) =ᶠ[𝓝 u]
        fun t : ℝ ↦ (_root_.ascPochhammer ℂ m).eval w * ((1 - t : ℝ) : ℂ) ^ (-(w + (m : ℂ))) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      exact ih ht
    rw [hfun.deriv_eq]
    have hslit : ((1 - u : ℝ) : ℂ) ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have h1 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - z) (-1) (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).const_sub (1 : ℂ)
    have h2 : HasDerivAt (fun z : ℂ ↦ ((1 : ℂ) - z) ^ (-(w + (m : ℂ))))
        ((-(w + (m : ℂ)) * ((1 : ℂ) - (u : ℂ)) ^ (-(w + (m : ℂ)) - 1)) * (-1)) (u : ℂ) :=
      h1.cpow_const (by simpa [ofReal_sub, ofReal_one] using hslit)
    have h2r : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(w + (m : ℂ))))
        ((-(w + (m : ℂ)) * ((1 - u : ℝ) : ℂ) ^ (-(w + (m : ℂ)) - 1)) * (-1)) u := by
      simpa [Function.comp_def, ofReal_sub, ofReal_one] using h2.comp_ofReal
    rw [(h2r.const_mul ((_root_.ascPochhammer ℂ m).eval w)).deriv, _root_.ascPochhammer_succ_eval,
      show -(w + (m : ℂ)) - 1 = -(w + ((m + 1 : ℕ) : ℂ)) by push_cast; ring]
    ring

/-- Sharpness witness for `sum_Ico_cpow_neg_sub_zeta_isBigO` at `s = 1`: the harmonic partial sums
$\sum_{k=1}^{N-1} k^{-1}$ are not $O(1)$. -/
theorem not_sum_Ico_cpow_neg_one_isBigO_const :
    ¬ (fun N : ℕ ↦ ∑ k ∈ Finset.Ico 1 N, (k : ℂ) ^ (-(1 : ℂ))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  rw [eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  have hharm : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) atTop atTop := by
    have hsub := Real.tendsto_harmonic_sub_log
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact Tendsto.congr (fun n ↦ by dsimp [Function.comp_def]; ring) (hlog.atTop_add hsub)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hharm.eventually_gt_atTop C)
  let N : ℕ := max N₀ (N₁ + 1) + 1
  have hbd := hN₀ N (by omega)
  have hharm_lt : C < (harmonic (N - 1) : ℝ) := hN₁ (N - 1) (by omega)
  have hsum_eq : ∑ k ∈ Finset.Ico 1 N, (k : ℂ) ^ (-(1 : ℂ)) =
      ((harmonic (N - 1) : ℝ) : ℂ) := by
    rw [harmonic, Rat.cast_sum, Complex.ofReal_sum, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [cpow_neg_one, add_comm]
  have hharm_nn : 0 ≤ (harmonic (N - 1) : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hharm_nn, norm_one,
    mul_one] at hbd
  linarith

end Asymptotics
