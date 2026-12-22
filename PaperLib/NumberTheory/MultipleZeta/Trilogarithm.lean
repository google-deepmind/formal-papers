/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko

import PaperLib.NumberTheory.MultipleZeta.IteratedIntegral
import PaperLib.NumberTheory.MultipleZeta.PolylogIdentities
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Higher-Order Polylogarithms, Landen's Dilogarithm Identity, and Logarithmic Power Integrals

This module develops calculus, special values, functional identities, and logarithmic power
integrals for real polylogarithms $\mathrm{Li}_k$ on $[-1, 1]$ unconditionally under standard Lean
axioms:
* termwise differentiation $\frac{d}{dx}\mathrm{Li}_{k+1}(x) = \frac{\mathrm{Li}_k(x)}{x}$ on
  $(-1, 1) \setminus \{0\}$ and $\mathrm{Li}_k'(0) = 1$ for $k \ge 1$;
* interval integration recurrences $\int_a^b \frac{\mathrm{Li}_k(x)}{x}\,dx =
  \mathrm{Li}_{k+1}(b) - \mathrm{Li}_{k+1}(a)$ for $k \ge 2$ and
  $\int_a^b \frac{\mathrm{Li}_k(-x)}{x}\,dx = \mathrm{Li}_{k+1}(-b) - \mathrm{Li}_{k+1}(-a)$
  for $k \ge 1$ on $[0, 1]$, together with $\int_0^b \frac{-\log(1 - x)}{x}\,dx = \mathrm{Li}_2(b)$;
* boundary and special values $\mathrm{Li}_1(1/2) = \log 2$,
  $\mathrm{Li}_k(1) = \mathrm{Re}\,\zeta(k)$, and
  $\mathrm{Li}_k(-1) = -(1 - 2^{1-k})\,\mathrm{Re}\,\zeta(k)$ for $k \ge 2$;
* Landen's dilogarithm inversion identity
  $\mathrm{Li}_2(x) + \mathrm{Li}_2\!\bigl(-\frac{x}{1-x}\bigr) = -\frac{1}{2}\log^2(1 - x)$ for
  $x \in (0, 1/2]$;
* closed evaluations of the logarithmic power integrals
  $\int_0^1 \frac{\log(1 + x)^q}{x}\,dx$ ($q \ge 1$),
  $\int_0^1 \frac{\log(1 + x)^2}{x}\,dx = \frac{1}{4}\mathrm{Re}\,\zeta(3)$, and
  $\int_0^1 \frac{\log(1 - x)^2}{x}\,dx = 2\,\mathrm{Re}\,\zeta(3)$.

## Main results

- `MultipleZeta.hasDerivAt_polylog_succ`, `MultipleZeta.hasDerivAt_polylog_at_zero`:
  derivatives of $\mathrm{Li}_{k+1}$ on $(-1, 1) \setminus \{0\}$ and $\mathrm{Li}_k$ at $0$
- `MultipleZeta.intervalIntegral_polylog_div`, `MultipleZeta.intervalIntegral_polylog_neg_div`,
  `MultipleZeta.intervalIntegral_neg_log_one_sub_div`: interval integration recurrences on $[0, 1]$
- `MultipleZeta.polylog_one_one_half`, `MultipleZeta.polylog_eq_riemannZeta_re`,
  `MultipleZeta.polylog_neg_one_eq`: special values at $1/2$, $1$, and $-1$
- `MultipleZeta.polylog_two_add_polylog_two_neg_div`: Landen's dilogarithm inversion identity
- `MultipleZeta.integral_log_one_add_pow_div_self`,
  `MultipleZeta.integral_log_one_add_sq_div_self`,
  `MultipleZeta.integral_log_one_sub_sq_div_self`: logarithmic power integrals on $[0, 1]$

## References

* L. Lewin, *Polylogarithms and Associated Functions* (1981), North-Holland Publishing Co., New
  York--Amsterdam, Chapters 1, 6, and 7, ISBN 0-444-00550-1.
* Vincent Nguyen, *On Some Series Involving Harmonic and Skew-Harmonic Numbers*,
  arXiv:2304.11614 (2023) (source licensed under CC BY 4.0).

## Tags

polylogarithm, trilogarithm, dilogarithm, Landen identity, Riemann zeta, logarithmic integral
-/

public section

namespace MultipleZeta

open Filter MeasureTheory Set
open scoped Topology

/-! ### Polylogarithm Calculus and Special Values -/

section CalculusAndSpecialValues

/-- For $k \ge 1$ and $x \in (-1, 1) \setminus \{0\}$, the polylogarithm $\mathrm{Li}_{k+1}$ is
differentiable at $x$ with derivative $\frac{\mathrm{Li}_k(x)}{x}$. -/
theorem hasDerivAt_polylog_succ {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasDerivAt (polylog (k + 1)) (polylog k x / x) x := by
  simpa only [Nat.add_sub_cancel] using
    hasDerivAt_polylog_of_two_le (k := k + 1) (by omega) hx0 hx

/-- For $k \ge 1$, the polylogarithm $\mathrm{Li}_k$ is differentiable at $0$ with derivative
$1$. -/
theorem hasDerivAt_polylog_at_zero {k : ℕ} (hk : 1 ≤ k) : HasDerivAt (polylog k) 1 0 := by
  have hfun : polylog k = fun z : ℝ ↦ ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ k) :=
    funext fun z ↦ polylog_def k z
  rw [hfun]
  have hd : HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ k))
      (∑' n : ℕ, (0 : ℝ) ^ n / ((n + 1 : ℝ) ^ (k - 1))) 0 := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n z ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ k))
      (g' := fun n z ↦ z ^ n / ((n + 1 : ℝ) ^ (k - 1)))
      (u := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) (by norm_num : (0 : ℝ) ∈ Ioo (-(1 / 2)) (1 / 2))
      ?_ (by norm_num : (0 : ℝ) ∈ Ioo (-(1 / 2)) (1 / 2))
    · refine ((hasDerivAt_pow (n + 1) y).div_const _).congr_deriv ?_
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      push_cast
      field_simp [hn]
    · have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (k - 1) :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ) ^ (k - 1) by positivity)]
      calc
        |y| ^ n / ((n + 1 : ℝ) ^ (k - 1)) ≤ |y| ^ n :=
          div_le_self (pow_nonneg (abs_nonneg y) n) hn1
        _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le n
    · simp only [pow_succ, mul_zero, zero_div]
      exact summable_zero
  refine hd.congr_deriv ?_
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private lemma continuousOn_polylog_div_series {k : ℕ} (hk : 2 ≤ k) :
    ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, x ^ n / ((n + 1 : ℝ) ^ k)) (Icc (-1) 1) := by
  have hs : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
    simpa only [one_pow] using summable_polylog_of_abs_le_one (k := 2) le_rfl (z := 1) (by norm_num)
  refine continuousOn_tsum (fun n ↦ ((continuous_pow n).div_const _).continuousOn) hs
    fun n z hz ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow_le : (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ k := pow_le_pow_right₀ hn1 hk
  have hnum : |z| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg z) (abs_le.mpr hz)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ) ^ k by positivity)]
  exact div_le_div₀ zero_le_one hnum (by positivity) hpow_le

private lemma polylog_div_eq_series_of_ne_zero {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx0 : x ≠ 0) (hx : |x| ≤ 1) :
    polylog k x / x = ∑' n : ℕ, x ^ n / ((n + 1 : ℝ) ^ k) := by
  have h1 : HasSum (fun n : ℕ ↦ (x ^ (n + 1) / ((n + 1 : ℝ) ^ k)) / x) (polylog k x / x) :=
    (hasSum_polylog_of_abs_le_one hk hx).div_const x
  have hcongr : (fun n : ℕ ↦ (x ^ (n + 1) / ((n + 1 : ℝ) ^ k)) / x) =
      fun n : ℕ ↦ x ^ n / ((n + 1 : ℝ) ^ k) := by
    funext n
    rw [pow_succ, div_div, mul_comm ((n + 1 : ℝ) ^ k) x, ← div_div,
      mul_div_cancel_right₀ _ hx0]
  rw [hcongr] at h1
  exact h1.tsum_eq.symm

/-- For $k \ge 2$ and $0 \le a \le b \le 1$, integrating $\mathrm{Li}_k(x) / x$ over $[a, b]$
yields $\mathrm{Li}_{k+1}(b) - \mathrm{Li}_{k+1}(a)$. -/
theorem intervalIntegral_polylog_div {k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ x in a..b, polylog k x / x = polylog (k + 1) b - polylog (k + 1) a := by
  let g : ℝ → ℝ := fun x ↦ ∑' n : ℕ, x ^ n / ((n + 1 : ℝ) ^ k)
  have hg_int : IntervalIntegrable g volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (continuousOn_polylog_div_series hk).mono fun x hx ↦
      ⟨by linarith [hx.1], hx.2.trans hb1⟩
  have hint : IntervalIntegrable (fun x : ℝ ↦ polylog k x / x) volume a b := by
    refine hg_int.congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2.le.trans hb1⟩
    exact (polylog_div_eq_series_of_ne_zero hk hx0 hx_abs).symm
  have hcont : ContinuousOn (polylog (k + 1)) (Icc a b) :=
    (continuousOn_polylog_of_two_le (by omega : 2 ≤ k + 1)).mono fun x hx ↦
      ⟨by linarith [hx.1], hx.2.trans hb1⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont (fun x hx ↦ ?_) hint
  exact hasDerivAt_polylog_succ (by omega : 1 ≤ k) (by linarith [hx.1])
    (abs_lt.mpr ⟨by linarith [hx.1], hx.2.trans_le hb1⟩)

/-- For $k \ge 1$ and $0 \le a \le b \le 1$, integrating $\mathrm{Li}_k(-x) / x$ over $[a, b]$
yields $\mathrm{Li}_{k+1}(-b) - \mathrm{Li}_{k+1}(-a)$. -/
theorem intervalIntegral_polylog_neg_div {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ x in a..b, polylog k (-x) / x = polylog (k + 1) (-b) - polylog (k + 1) (-a) := by
  have hint_full : IntegrableOn (fun x : ℝ ↦ polylog k (-x) / x) (Ioo 0 1) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ polylog 1 (-x) / x)
          (volume.restrict (Ioo 0 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        have hcongr : EqOn (fun x : ℝ ↦ polylog 1 (-x) / x)
            (fun x : ℝ ↦ -Real.log (1 + x) / x) (Ioo 0 1) := fun x hx ↦ by
          dsimp only
          have hx_abs : |-x| < 1 := abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
          rw [polylog_one_eq_neg_log hx_abs, sub_neg_eq_add]
        refine ContinuousOn.congr (fun x hx ↦ ?_) hcongr
        have h1x : 1 + x ≠ 0 := by linarith [hx.1]
        have hx0 : x ≠ 0 := hx.1.ne'
        exact (((Real.continuousAt_log h1x).comp (by fun_prop)).neg.div
          continuousAt_id hx0).continuousWithinAt
      have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp intervalIntegrable_const
      refine hconst.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
      have hx_abs : |-x| < 1 := abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [polylog_one_eq_neg_log hx_abs, sub_neg_eq_add, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos hx.1, abs_of_nonneg (Real.log_nonneg (by linarith [hx.1]))]
      have hle : Real.log (1 + x) ≤ x := by
        linarith [Real.log_le_sub_one_of_pos (by linarith [hx.1] : 0 < 1 + x)]
      exact (div_le_one hx.1).mpr hle
    · let g : ℝ → ℝ := fun x ↦ ∑' n : ℕ, (-x) ^ n / ((n + 1 : ℝ) ^ k)
      have hg_cont : ContinuousOn (fun x : ℝ ↦ -g x) (Icc 0 1) :=
        ((continuousOn_polylog_div_series hk2).comp continuousOn_neg fun x hx ↦
          ⟨by linarith [hx.2], by linarith [hx.1]⟩).neg
      have hg_int : IntegrableOn (fun x : ℝ ↦ -g x) (Ioo 0 1) :=
        (hg_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      refine hg_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      have hx0 : -x ≠ 0 := by linarith [hx.1]
      have hx_abs : |-x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hdiv := polylog_div_eq_series_of_ne_zero hk2 hx0 hx_abs
      dsimp only [g]
      linarith [show polylog k (-x) / (-x) = -(polylog k (-x) / x) by ring]
  have hint : IntervalIntegrable (fun x : ℝ ↦ polylog k (-x) / x) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hint_full.mono_set (Ioo_subset_Ioo ha0 hb1))
  have hcont : ContinuousOn (fun x : ℝ ↦ polylog (k + 1) (-x)) (Icc a b) :=
    (continuousOn_polylog_of_two_le (by omega : 2 ≤ k + 1)).comp continuousOn_neg fun x hx ↦
      ⟨by linarith [hx.2, hb1], by linarith [hx.1, ha0]⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont (fun x hx ↦ ?_) hint
  have hx_abs : |-x| < 1 := abs_lt.mpr ⟨by linarith [hx.2, hb1], by linarith [hx.1, ha0]⟩
  have hcomp := (hasDerivAt_polylog_succ hk (by linarith [hx.1]) hx_abs).comp x
    ((hasDerivAt_id x).neg)
  refine hcomp.congr_deriv ?_
  ring

/-- For $0 \le b \le 1$, integrating $-\frac{\log(1 - x)}{x}$ over $[0, b]$ equals
$\mathrm{Li}_2(b)$. -/
theorem intervalIntegral_neg_log_one_sub_div {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ x in (0 : ℝ)..b, -Real.log (1 - x) / x = polylog 2 b := by
  have hint_full : IntegrableOn (fun x : ℝ ↦ -Real.log (1 - x) / x) (Ioo 0 1) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ -Real.log (1 - x) / x)
        (volume.restrict (Ioo 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioo
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hx0 : x ≠ 0 := hx.1.ne'
      exact (((Real.continuousAt_log h1x).comp (by fun_prop)).neg.div
        continuousAt_id hx0).continuousWithinAt
    have hlog_int : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x)) volume 0 1 := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).comp_sub_left 1
      simpa only [sub_self, sub_zero] using h.symm
    have hdom_int : IntegrableOn (fun x : ℝ ↦ 2 + 2 * (-Real.log (1 - x))) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegrable_const.add (hlog_int.neg.const_mul 2))
    refine hdom_int.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
    have hneg_log_pos : 0 < -Real.log (1 - x) :=
      neg_pos.mpr (Real.log_neg h1x_pos (by linarith [hx.1]))
    rw [Real.norm_of_nonneg (div_nonneg hneg_log_pos.le hx.1.le)]
    rcases le_or_gt x (1 / 2) with hx_half | hx_half
    · have hlog_inv : -Real.log (1 - x) ≤ (1 - x)⁻¹ - 1 := by
        rw [← Real.log_inv]
        exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
      have hrew : (1 - x)⁻¹ - 1 = x / (1 - x) := by
        field_simp [h1x_pos.ne']
        ring
      have hdiv_le : -Real.log (1 - x) / x ≤ (1 - x)⁻¹ := by
        rw [hrew] at hlog_inv
        calc
          -Real.log (1 - x) / x ≤ (x / (1 - x)) / x := div_le_div_of_nonneg_right hlog_inv hx.1.le
          _ = (1 - x)⁻¹ := by field_simp [hx.1.ne', h1x_pos.ne']
      have hinv_le : (1 - x)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1x_pos two_pos]
        linarith
      linarith
    · have hx_inv : x⁻¹ < 2 := by
        rw [inv_lt_comm₀ hx.1 two_pos]
        linarith
      have hmul : -Real.log (1 - x) / x ≤ 2 * (-Real.log (1 - x)) := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right hx_inv.le hneg_log_pos.le
      linarith
  have hint : IntervalIntegrable (fun x : ℝ ↦ -Real.log (1 - x) / x) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb0).mpr
      (hint_full.mono_set (Ioo_subset_Ioo_right hb1))
  have hcont : ContinuousOn (polylog 2) (Icc 0 b) :=
    (continuousOn_polylog_of_two_le le_rfl).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans hb1⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0 hcont (fun x hx ↦
    hasDerivAt_polylog_two hx.1.ne' (abs_lt.mpr ⟨by linarith [hx.1], hx.2.trans_le hb1⟩)) hint
  simpa only [polylog_zero_right, sub_zero] using hftc

/-- Exact value of $\mathrm{Li}_1$ at $1/2$: $\mathrm{Li}_1(1/2) = \log 2$. -/
theorem polylog_one_one_half : polylog 1 (1 / 2) = Real.log 2 := by
  rw [polylog_one_eq_neg_log (by norm_num)]
  norm_num
  rw [one_div, Real.log_inv, neg_neg]

/-- For $k \ge 2$, $\mathrm{Li}_k(1)$ equals the real part of the Riemann zeta value
$\zeta(k)$. -/
theorem polylog_eq_riemannZeta_re {k : ℕ} (hk : 2 ≤ k) :
    polylog k 1 = (riemannZeta (k : ℂ)).re := by
  rw [← polylog_one_eq_riemannZeta hk, Complex.ofReal_re]

/-- For $k \ge 2$, $\mathrm{Li}_k(-1) = -\bigl(1 - 2^{-(k-1)}\bigr)\,\mathrm{Re}\,\zeta(k)$. -/
theorem polylog_neg_one_eq {k : ℕ} (hk : 2 ≤ k) :
    polylog k (-1) = -((1 - 1 / (2 : ℝ) ^ (k - 1)) * (riemannZeta (k : ℂ)).re) := by
  rw [polylog_neg_one hk, polylog_eq_riemannZeta_re hk]
  ring

end CalculusAndSpecialValues

/-! ### Landen's Dilogarithm Inversion Identity -/

section LandenIdentities

/-- Landen's dilogarithm inversion identity: for every $x \in (0, 1/2]$,
$\mathrm{Li}_2(x) + \mathrm{Li}_2\!\bigl(-\frac{x}{1-x}\bigr) = -\frac{1}{2}\log(1 - x)^2$. -/
theorem polylog_two_add_polylog_two_neg_div {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    polylog 2 x + polylog 2 (-x / (1 - x)) = -(Real.log (1 - x) ^ 2 / 2) := by
  rw [polylog_two_landen (by linarith) hx1]
  ring

end LandenIdentities

/-! ### Logarithmic Power Integrals -/

section LogarithmicPowerIntegrals

private lemma image_exp_neg_Ioi : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
  ext t
  simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    fun ⟨h0, h1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1),
      by rw [neg_neg, Real.exp_log h0]⟩⟩

private lemma hasDerivWithinAt_exp_neg_Ioi : ∀ u ∈ Ioi (0 : ℝ),
    HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) (Ioi 0) u :=
  fun u _ ↦ (((hasDerivAt_neg u).exp).congr_deriv (by ring)).hasDerivWithinAt

private lemma inv_pow_mul_exp_neg_mul_pow (k : ℕ) {b : ℝ} (hb : b ≠ 0) (u : ℝ) :
    (b ^ k)⁻¹ * (Real.exp (-(b * u)) * (b * u) ^ k) = u ^ k * Real.exp (-(b * u)) := by
  rw [mul_pow, ← mul_assoc, mul_comm ((b ^ k)⁻¹), mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero k hb), mul_comm]

private lemma abs_neg_exp_smul_neg_log_pow_mul_pow (q n : ℕ) (u : ℝ) :
    |-Real.exp (-u)| • ((-Real.log (Real.exp (-u))) ^ q * Real.exp (-u) ^ n) =
      u ^ q * Real.exp (-((n + 1 : ℝ) * u)) := by
  simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-u)), Real.log_exp, neg_neg]
  rw [← Real.exp_natCast_mul, mul_comm (Real.exp (-u)), mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma integrableOn_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-(b * u))) (Ioi 0) := by
  have hgamma : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ k) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb).mpr (by simpa only [mul_zero] using hgamma)
  exact IntegrableOn.congr_fun (hcomp.const_mul (b ^ k)⁻¹)
    (fun u _ ↦ inv_pow_mul_exp_neg_mul_pow k hb.ne' u) measurableSet_Ioi

private lemma integral_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(b * u))) = (k.factorial : ℝ) / b ^ (k + 1) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun u _ ↦ (inv_pow_mul_exp_neg_mul_pow k hb.ne' u).symm),
    integral_const_mul,
    integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb,
    mul_zero, smul_eq_mul,
    show (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ k) = (k.factorial : ℝ) by
      simpa only [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_natCast] using
        (Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)).symm,
    pow_succ, div_eq_mul_inv, mul_inv]
  ring

private lemma integrableOn_Ioo_neg_log_pow_mul_pow (q n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ q * u ^ n) (Ioo 0 1) := by
  rw [← image_exp_neg_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
  exact (integrableOn_Ioi_pow_mul_exp_neg_mul q (b := (n + 1 : ℝ)) (by positivity)).congr_fun
    (fun u _ ↦ (abs_neg_exp_smul_neg_log_pow_mul_pow q n u).symm) measurableSet_Ioi

private lemma integral_Ioo_neg_log_pow_mul_pow (q n : ℕ) :
    (∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ q * u ^ n) =
      (q.factorial : ℝ) / ((n + 1 : ℝ) ^ (q + 1)) := by
  rw [← image_exp_neg_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)),
    setIntegral_congr_fun measurableSet_Ioi
      (fun u _ ↦ abs_neg_exp_smul_neg_log_pow_mul_pow q n u)]
  exact integral_Ioi_pow_mul_exp_neg_mul q (by positivity)

private lemma integrableOn_Ioo_neg_log_pow_div_one_sub {q : ℕ} (hq : 1 ≤ q) :
    IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ q / (1 - u)) (Ioo 0 1) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (-Real.log u) ^ q / (1 - u))
      (volume.restrict (Ioo 0 1)) := by
    refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioo
    exact ((((Real.continuousAt_log hu.1.ne').neg).pow q).div (by fun_prop)
      (by linarith [hu.2])).continuousWithinAt
  have hdom : IntegrableOn (fun u : ℝ ↦ 2 * (-Real.log u) ^ q + 2 * (-Real.log u) ^ (q - 1))
      (Ioo 0 1) := by
    have hq0 : IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ q) (Ioo 0 1) := by
      simpa only [pow_zero, mul_one] using integrableOn_Ioo_neg_log_pow_mul_pow q 0
    have hq1 : IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ (q - 1)) (Ioo 0 1) := by
      simpa only [pow_zero, mul_one] using integrableOn_Ioo_neg_log_pow_mul_pow (q - 1) 0
    exact (hq0.const_mul 2).add (hq1.const_mul 2)
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hlog_nn q) h1u.le)]
  rcases le_or_gt u (1 / 2) with hu_half | hu_half
  · have hinv : (1 - u)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1u two_pos]
      linarith
    calc
      (-Real.log u) ^ q / (1 - u) = (1 - u)⁻¹ * (-Real.log u) ^ q := by rw [div_eq_inv_mul]
      _ ≤ 2 * (-Real.log u) ^ q := mul_le_mul_of_nonneg_right hinv (pow_nonneg hlog_nn q)
      _ ≤ 2 * (-Real.log u) ^ q + 2 * (-Real.log u) ^ (q - 1) := by
          linarith [pow_nonneg hlog_nn (q - 1)]
  · have hlog_le : -Real.log u ≤ (1 - u) / u := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu.1)
      rw [Real.log_inv] at h
      calc
        -Real.log u ≤ u⁻¹ - 1 := h
        _ = (1 - u) / u := by
          field_simp [hu.1.ne']
    have hdiv_le : -Real.log u / (1 - u) ≤ 2 := by
      calc
        -Real.log u / (1 - u) ≤ ((1 - u) / u) / (1 - u) :=
          div_le_div_of_nonneg_right hlog_le h1u.le
        _ = u⁻¹ := by field_simp [hu.1.ne', h1u.ne']
        _ ≤ 2 := by
          rw [inv_le_comm₀ hu.1 two_pos]
          linarith
    have hpow_q : (-Real.log u) ^ q = (-Real.log u) * (-Real.log u) ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by omega, pow_add, pow_one]
    calc
      (-Real.log u) ^ q / (1 - u) = (-Real.log u / (1 - u)) * (-Real.log u) ^ (q - 1) := by
        rw [hpow_q, mul_div_right_comm]
      _ ≤ 2 * (-Real.log u) ^ (q - 1) :=
        mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hlog_nn (q - 1))
      _ ≤ 2 * (-Real.log u) ^ q + 2 * (-Real.log u) ^ (q - 1) := by
        linarith [pow_nonneg hlog_nn q]

private lemma integral_Ioo_neg_log_pow_div_one_sub {q : ℕ} (hq : 1 ≤ q) :
    (∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ q / (1 - u)) =
      (q.factorial : ℝ) * (riemannZeta ((q + 1 : ℕ) : ℂ)).re := by
  let F : ℕ → ℝ → ℝ := fun n u ↦ (-Real.log u) ^ q * u ^ n
  have hcongr : EqOn (fun u : ℝ ↦ (-Real.log u) ^ q / (1 - u))
      (fun u : ℝ ↦ ∑' n : ℕ, F n u) (Ioo 0 1) := fun u hu ↦ by
    dsimp only [F]
    rw [div_eq_mul_inv, ← (hasSum_geometric_of_lt_one hu.1.le hu.2).tsum_eq, ← tsum_mul_left]
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo 0 1) := fun n ↦
    integrableOn_Ioo_neg_log_pow_mul_pow q n
  have hF_nn : ∀ n : ℕ, ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ F n u := fun n u hu ↦ by
    have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)
    exact mul_nonneg (pow_nonneg hlog_nn q) (pow_nonneg hu.1.le n)
  have hF_norm : ∀ n : ℕ, (∫ u in Ioo (0 : ℝ) 1, ‖F n u‖) =
      (q.factorial : ℝ) / ((n + 1 : ℝ) ^ (q + 1)) := fun n ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ Real.norm_of_nonneg (hF_nn n u hu))]
    exact integral_Ioo_neg_log_pow_mul_pow q n
  have hF_sum : Summable (fun n : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, ‖F n u‖) := by
    simp_rw [hF_norm]
    have hpoly := (summable_polylog_of_abs_le_one (k := q + 1) (by omega)
      (z := (1 : ℝ)) (by norm_num)).mul_left (q.factorial : ℝ)
    simpa only [one_pow, mul_one_div] using hpoly
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have heval : (∑' n : ℕ, ∫ u in Ioo (0 : ℝ) 1, F n u) =
      (q.factorial : ℝ) * polylog (q + 1) 1 := by
    dsimp only [F]
    simp_rw [integral_Ioo_neg_log_pow_mul_pow q]
    rw [polylog_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [one_pow]
    ring
  rw [heval, polylog_eq_riemannZeta_re (by omega : 2 ≤ q + 1)]

private lemma integral_Ioo_zero_one_half_neg_log_pow_div_one_sub (q : ℕ) :
    (∫ u in Ioo (0 : ℝ) (1 / 2), (-Real.log u) ^ q / (1 - u)) =
      (q.factorial : ℝ) * ∑ k ∈ Finset.range (q + 1),
        Real.log 2 ^ (q - k) / ((q - k).factorial : ℝ) * polylog (k + 1) (1 / 2) := by
  have hfac_ne : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hpull : (∫ u in Ioo (0 : ℝ) (1 / 2), (-Real.log u) ^ q / (1 - u)) =
      (q.factorial : ℝ) *
        ∫ u in Ioo (0 : ℝ) (1 / 2), (-Real.log u) ^ q / (q.factorial : ℝ) / (1 - u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    field_simp [hfac_ne]
  rw [hpull]
  congr 1
  let G : ℕ → ℝ → ℝ := fun n u ↦ (-Real.log u) ^ q / (q.factorial : ℝ) * u ^ n
  have hcongr : EqOn (fun u : ℝ ↦ (-Real.log u) ^ q / (q.factorial : ℝ) / (1 - u))
      (fun u : ℝ ↦ ∑' n : ℕ, G n u) (Ioo 0 (1 / 2)) := fun u hu ↦ by
    dsimp only [G]
    rw [div_eq_mul_inv, ← (hasSum_geometric_of_lt_one hu.1.le (by linarith [hu.2])).tsum_eq,
      ← tsum_mul_left]
  have hG_int : ∀ n : ℕ, IntegrableOn (G n) (Ioo 0 (1 / 2)) := fun n ↦ by
    have hsub := (integrableOn_Ioo_neg_log_pow_mul_pow q n).mono_set
      (Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact IntegrableOn.congr_fun (hsub.const_mul ((q.factorial : ℝ)⁻¹))
      (fun u _ ↦ by dsimp only [G]; ring) measurableSet_Ioo
  have hG_nn : ∀ n : ℕ, ∀ u ∈ Ioo (0 : ℝ) (1 / 2), 0 ≤ G n u := fun n u hu ↦ by
    have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le (by linarith [hu.2]))
    dsimp only [G]
    exact mul_nonneg (div_nonneg (pow_nonneg hlog_nn q) (by positivity)) (pow_nonneg hu.1.le n)
  let T : ℕ → ℕ → ℝ := fun k n ↦ Real.log 2 ^ (q - k) / ((q - k).factorial : ℝ) *
    ((1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ (k + 1)))
  have hG_eval : ∀ n : ℕ, (∫ u in Ioo (0 : ℝ) (1 / 2), G n u) =
      ∑ k ∈ Finset.range (q + 1), T k n := fun n ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      integral_neg_log_pow_div_factorial_mul_pow (v := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ n q]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [T]
    rw [one_div, Real.log_inv, neg_neg]
  have hG_norm : ∀ n : ℕ, (∫ u in Ioo (0 : ℝ) (1 / 2), ‖G n u‖) =
      ∑ k ∈ Finset.range (q + 1), T k n := fun n ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ Real.norm_of_nonneg (hG_nn n u hu))]
    exact hG_eval n
  have hT_sum : ∀ k ∈ Finset.range (q + 1), Summable (fun n : ℕ ↦ T k n) := fun k _ ↦
    (summable_polylog (k + 1) (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left _
  have hG_sum : Summable (fun n : ℕ ↦ ∫ u in Ioo (0 : ℝ) (1 / 2), ‖G n u‖) := by
    simp_rw [hG_norm]
    exact summable_sum hT_sum
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_tsum_of_summable_integral_norm hG_int hG_sum]
  simp_rw [hG_eval]
  rw [Summable.tsum_finsetSum hT_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [T]
  rw [tsum_mul_left, (hasSum_polylog (k + 1) (by norm_num : |(1 / 2 : ℝ)| < 1)).tsum_eq]

/-- For every integer $q \ge 1$,
$\int_0^1 \frac{\log(1 + x)^q}{x}\,dx = \frac{(\log 2)^{q+1}}{q + 1} +
q!\,\mathrm{Re}\,\zeta(q + 1) -
q!\sum_{k=0}^q \frac{(\log 2)^{q-k}}{(q-k)!}\,\mathrm{Li}_{k+1}(1/2)$. -/
theorem integral_log_one_add_pow_div_self {q : ℕ} (hq : 1 ≤ q) :
    ∫ x in (0 : ℝ)..1, Real.log (1 + x) ^ q / x =
      Real.log 2 ^ (q + 1) / ((q : ℝ) + 1) +
        (q.factorial : ℝ) * (riemannZeta ((q + 1 : ℕ) : ℂ)).re -
        (q.factorial : ℝ) * ∑ k ∈ Finset.range (q + 1),
          Real.log 2 ^ (q - k) / ((q - k).factorial : ℝ) * polylog (k + 1) (1 / 2) := by
  -- Step 1: Change variables `x = u⁻¹ - 1` from `(0, 1)` to `(1 / 2, 1)` and split by partial
  -- fractions.
  have himg : (fun u : ℝ ↦ u⁻¹ - 1) '' Ioo (1 / 2 : ℝ) 1 = Ioo 0 1 := by
    ext x
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have hu_pos : 0 < u := by linarith
      refine ⟨sub_pos.mpr ((one_lt_inv₀ hu_pos).mpr hu1), ?_⟩
      have hlt : u⁻¹ < 2 := by
        rw [inv_lt_comm₀ hu_pos two_pos]
        linarith
      linarith
    · rintro ⟨hx0, hx1⟩
      have h1x_pos : 0 < 1 + x := by linarith
      refine ⟨(1 + x)⁻¹, ⟨?_, (inv_lt_one_iff₀.mpr (Or.inr (by linarith)))⟩, ?_⟩
      · rw [one_div, inv_lt_inv₀ two_pos h1x_pos]
        linarith
      · rw [inv_inv, add_sub_cancel_left]
  have hderiv : ∀ u ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivWithinAt (fun v : ℝ ↦ v⁻¹ - 1) (-(u ^ 2)⁻¹) (Ioo (1 / 2) 1) u := fun u hu ↦
    ((hasDerivAt_inv (by linarith [hu.1] : u ≠ 0)).sub_const 1).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u⁻¹ - 1) (Ioo (1 / 2 : ℝ) 1) :=
    fun _ _ _ _ h ↦ inv_injective (sub_left_injective h)
  have hlhs : (∫ x in (0 : ℝ)..1, Real.log (1 + x) ^ q / x) =
      ∫ u in Ioo (1 / 2 : ℝ) 1, (-Real.log u) ^ q / u + (-Real.log u) ^ q / (1 - u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_pos : 0 < u := by linarith [hu.1]
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    simp only [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu_pos)),
      add_sub_cancel, Real.log_inv]
    have hrew : (u ^ 2)⁻¹ * ((-Real.log u) ^ q / (u⁻¹ - 1)) =
        (-Real.log u) ^ q / (u * (1 - u)) := by
      have hsub : u⁻¹ - 1 = (1 - u) / u := by
        field_simp [hu_pos.ne']
      rw [hsub]
      field_simp [hu_pos.ne', h1u_pos.ne']
    rw [hrew]
    field_simp [hu_pos.ne', h1u_pos.ne']
    ring
  -- Step 2: Establish integrability of both pieces on `(1 / 2, 1)` and `(0, 1 / 2)`.
  have hint1 : IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ q / u) (Ioo (1 / 2) 1) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (-Real.log u) ^ q / u) (Icc (1 / 2) 1) := fun u hu ↦
      ((((Real.continuousAt_log (by linarith [hu.1])).neg).pow q).div (continuousAt_id' u)
        (by linarith [hu.1])).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_full := integrableOn_Ioo_neg_log_pow_div_one_sub hq
  have hint2 : IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ q / (1 - u)) (Ioo (1 / 2) 1) :=
    hint_full.mono_set (Ioo_subset_Ioo_left (by norm_num))
  have hint_0_half : IntervalIntegrable (fun u : ℝ ↦ (-Real.log u) ^ q / (1 - u))
      volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      (hint_full.mono_set (Ioo_subset_Ioo_right (by norm_num)))
  have hint_half_1 : IntervalIntegrable (fun u : ℝ ↦ (-Real.log u) ^ q / (1 - u))
      volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hint2
  -- Step 3: Evaluate `∫ u in Ioo (1 / 2) 1, (-Real.log u) ^ q / u` via FTC.
  have heval1 : (∫ u in Ioo (1 / 2 : ℝ) 1, (-Real.log u) ^ q / u) =
      Real.log 2 ^ (q + 1) / ((q : ℝ) + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    let P : ℝ → ℝ := fun u ↦ -((-Real.log u) ^ (q + 1) / ((q : ℝ) + 1))
    have hP_cont : ContinuousOn P (Icc (1 / 2) 1) := fun u hu ↦
      ((((Real.continuousAt_log (by linarith [hu.1])).neg).pow (q + 1)).div_const
        ((q : ℝ) + 1)).neg.continuousWithinAt
    have hP_deriv : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, HasDerivAt P ((-Real.log u) ^ q / u) u := fun u hu ↦ by
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd := ((((Real.hasDerivAt_log hu0).fun_neg).fun_pow (q + 1)).div_const
        ((q : ℝ) + 1)).fun_neg
      refine hd.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp [hu0, hq1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hP_cont
      hP_deriv ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hint1)
    rw [hftc]
    dsimp only [P]
    rw [Real.log_one, neg_zero, zero_pow (Nat.succ_ne_zero q), zero_div, neg_zero, zero_sub,
      neg_neg, one_div, Real.log_inv, neg_neg]
  -- Step 4: Split `∫_{1/2}^1 (-log u)^q / (1 - u) = ∫_0^1 - ∫_0^{1/2}` and assemble.
  have hsplit : (∫ u in Ioo (1 / 2 : ℝ) 1, (-Real.log u) ^ q / (1 - u)) =
      (∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ q / (1 - u)) -
        ∫ u in Ioo (0 : ℝ) (1 / 2), (-Real.log u) ^ q / (1 - u) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_0_half hint_half_1
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hadj
    linarith
  rw [hlhs, integral_add hint1 hint2, heval1, hsplit,
    integral_Ioo_neg_log_pow_div_one_sub hq,
    integral_Ioo_zero_one_half_neg_log_pow_div_one_sub q]
  ring

/-- Specializing the logarithmic power integral at $q = 2$:
$\int_0^1 \frac{\log(1 + x)^2}{x}\,dx = \frac{1}{4}\mathrm{Re}\,\zeta(3)$. -/
theorem integral_log_one_add_sq_div_self :
    ∫ x in (0 : ℝ)..1, Real.log (1 + x) ^ 2 / x = (riemannZeta 3).re / 4 := by
  have h := integral_log_one_add_pow_div_self (q := 2) (by omega)
  have hsum : (∑ k ∈ Finset.range (2 + 1),
      Real.log 2 ^ (2 - k) / ((2 - k).factorial : ℝ) * polylog (k + 1) (1 / 2)) =
      Real.log 2 ^ 2 / 2 * polylog 1 (1 / 2) + Real.log 2 * polylog 2 (1 / 2) +
        polylog 3 (1 / 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
  rw [hsum, polylog_one_one_half, polylog_two_one_half, polylog_three_one_half,
    polylog_eq_riemannZeta_re (k := 3) (by omega), polylog_two_one] at h
  norm_num [Nat.factorial] at h
  linarith

/-- Evaluation of $\int_0^1 \frac{\log(1 - x)^2}{x}\,dx = 2\,\mathrm{Re}\,\zeta(3)$. -/
theorem integral_log_one_sub_sq_div_self :
    ∫ x in (0 : ℝ)..1, Real.log (1 - x) ^ 2 / x = 2 * (riemannZeta 3).re := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ (-Real.log u) ^ 2 / (1 - u)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  have hcongr : (fun x : ℝ ↦ (-Real.log (1 - x)) ^ 2 / (1 - (1 - x))) =
      fun x : ℝ ↦ Real.log (1 - x) ^ 2 / x := by
    ext x
    rw [neg_sq, sub_sub_cancel]
  rw [hcongr] at hcomp
  simp only [sub_zero, sub_self] at hcomp
  rw [hcomp, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_neg_log_pow_div_one_sub (q := 2) (by omega)]
  norm_num [Nat.factorial]

end LogarithmicPowerIntegrals

end MultipleZeta
