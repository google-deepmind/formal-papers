module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scaling, Taylor Remainder, and Growth Bounds for `sinhc` and `Shi`

This module extends `PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral` with scaling
integral identities, improper-limit representations, local polynomial remainder bounds, and
superlinear/exponential growth estimates for the real hyperbolic cardinal sine
$\mathrm{sinhc}(x) = (\sinh x) / x$ and hyperbolic sine integral
$\mathrm{Shi}(x) = \int_0^x \mathrm{sinhc}(t)\,dt$.

## Main declarations

* `Real.mul_sinhc`, `Real.one_add_sq_div_six_le_sinhc`: product identity $x\,\mathrm{sinhc}(x) =
  \sinh x$ and global quadratic lower bound $1 + x^2 / 6 \le \mathrm{sinhc}(x)$.
* `Real.integral_sinh_mul_div`, `Real.tendsto_integral_sinh_div_nhdsGT_zero`: linear scaling
  integral $\int_0^R \frac{\sinh(c u)}{u}\,du = \mathrm{Shi}(c R)$ and improper lower-endpoint
  limit $\lim_{\varepsilon \to 0^+} \int_\varepsilon^x \frac{\sinh t}{t}\,dt = \mathrm{Shi}(x)$.
* `Real.add_cube_div_eighteen_le_hyperbolicSineIntegral`,
  `Real.one_add_sq_div_eighteen_le_hyperbolicSineIntegral_div`,
  `Real.tendsto_hyperbolicSineIntegral_div_zero`,
  `Real.abs_hyperbolicSineIntegral_sub_poly_le`,
  `Real.tendsto_hyperbolicSineIntegral_div_atTop`,
  `Real.sinh_half_div_two_le_hyperbolicSineIntegral_of_nonneg`,
  `Real.sinh_half_div_two_le_hyperbolicSineIntegral`: cubic and normalized quadratic lower bounds,
  small-argument limit $\mathrm{Shi}(x)/x \to 1$, explicit fifth-order Taylor remainder bound
  $|\mathrm{Shi}(x) - x - x^3/18| \le (|x|^5/600)\cosh x$, superlinear divergence
  $\mathrm{Shi}(x)/x \to +\infty$, and exponential lower bound $\sinh(x/2)/2 \le \mathrm{Shi}(x)$
  for $x \ge 0$ (and in particular for $x \ge 2$).
* `Real.three_le_hyperbolicSineIntegral_six_div_six`: concrete superlinear-growth witness
  $3 \le \mathrm{Shi}(6)/6$.

## References

* Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas, Monika Pandey, *The
  Complex-Step Integral Transform*, arXiv:2512.09459 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Nat

namespace Real

/-! ### Identities and lower bounds for `sinhc` -/

/-- Product identity `x * sinhc x = sinh x` for every `x : ℝ`. -/
@[simp, grind =]
theorem mul_sinhc (x : ℝ) : x * sinhc x = sinh x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinhc_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-- Quadratic lower bound `1 + x ^ 2 / 6 ≤ Real.sinhc x` for every `x : ℝ`. -/
theorem one_add_sq_div_six_le_sinhc (x : ℝ) : 1 + x ^ 2 / 6 ≤ sinhc x := by
  have hsum := hasSum_sinhc x
  have hle := hsum.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ by
    exact div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _)
  rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hle
  norm_num [Nat.factorial] at hle
  linarith

/-! ### Scaling integral and improper-limit representation for `Shi` -/

/-- Linear scaling identity: $\int_0^R \frac{\sinh(c u)}{u}\,du = \mathrm{Shi}(c R)$. -/
theorem integral_sinh_mul_div (c R : ℝ) :
    ∫ u in (0 : ℝ)..R, sinh (c * u) / u = hyperbolicSineIntegral (c * R) := by
  rw [hyperbolicSineIntegral_eq_integral_sinh_div]
  by_cases hc : c = 0
  · subst hc; simp
  · have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := R)
      (fun v : ℝ ↦ sinh v / v) hc
    simp only [mul_zero, smul_eq_mul] at h
    have h' : ∫ v in (0 : ℝ)..c * R, sinh v / v =
        c * ∫ u in (0 : ℝ)..R, sinh (c * u) / (c * u) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [h', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    by_cases hu : u = 0
    · subst hu; simp
    · field_simp [hc, hu]

/-- Improper-limit formula at the lower endpoint: for every `x > 0`,
$\lim_{\varepsilon \to 0^+} \int_\varepsilon^x \frac{\sinh t}{t}\,dt = \mathrm{Shi}(x)$. -/
theorem tendsto_integral_sinh_div_nhdsGT_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ ↦ ∫ t in ε..x, sinh t / t) (𝓝[>] 0) (𝓝 (hyperbolicSineIntegral x)) := by
  have hcont : Tendsto (fun ε : ℝ ↦ hyperbolicSineIntegral x - hyperbolicSineIntegral ε)
      (𝓝[>] 0) (𝓝 (hyperbolicSineIntegral x)) := by
    have h0 : Tendsto hyperbolicSineIntegral (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Tendsto hyperbolicSineIntegral (𝓝 (0 : ℝ)) (𝓝 (hyperbolicSineIntegral 0)) :=
        continuous_hyperbolicSineIntegral.continuousAt.tendsto
      rw [hyperbolicSineIntegral_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with ε hε
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (continuous_sinhc.intervalIntegrable (μ := volume) 0 ε)
    (continuous_sinhc.intervalIntegrable (μ := volume) ε x)
  have heq : ∫ t in ε..x, sinhc t = ∫ t in ε..x, sinh t / t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hε.2.le] at ht
    exact sinhc_of_ne_zero (hε.1.trans_le ht.1).ne'
  change hyperbolicSineIntegral x - hyperbolicSineIntegral ε = ∫ t in ε..x, sinh t / t
  rw [hyperbolicSineIntegral_def, hyperbolicSineIntegral_def, ← hadd, add_sub_cancel_left, heq]

/-! ### Taylor remainder and superlinear/exponential growth bounds for `Shi` -/

/-- Cubic lower bound for `x ≥ 0`: `x + x ^ 3 / 18 ≤ Real.hyperbolicSineIntegral x`. -/
theorem add_cube_div_eighteen_le_hyperbolicSineIntegral {x : ℝ} (hx : 0 ≤ x) :
    x + x ^ 3 / 18 ≤ hyperbolicSineIntegral x := by
  rw [hyperbolicSineIntegral_def]
  have hmono := intervalIntegral.integral_mono_on hx
    ((continuous_const.add ((continuous_pow 2).div_const 6)).intervalIntegrable (μ := volume) 0 x)
    (continuous_sinhc.intervalIntegrable (μ := volume) 0 x) fun t _ ↦ one_add_sq_div_six_le_sinhc t
  have heval : ∫ t in (0 : ℝ)..x, (1 + t ^ 2 / 6 : ℝ) = x + x ^ 3 / 18 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_pow 2).div_const 6 |>.intervalIntegrable (μ := volume) 0 x),
      intervalIntegral.integral_div, integral_pow]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    ring
  change ∫ t in (0 : ℝ)..x, (1 + t ^ 2 / 6 : ℝ) ≤ ∫ t in (0 : ℝ)..x, sinhc t at hmono
  linarith

/-- Quadratic lower bound on the normalized quotient for all nonzero `x : ℝ`:
`1 + x ^ 2 / 18 ≤ Real.hyperbolicSineIntegral x / x`. -/
theorem one_add_sq_div_eighteen_le_hyperbolicSineIntegral_div {x : ℝ} (hx : x ≠ 0) :
    1 + x ^ 2 / 18 ≤ hyperbolicSineIntegral x / x := by
  suffices h : ∀ y : ℝ, 0 < y → 1 + y ^ 2 / 18 ≤ hyperbolicSineIntegral y / y by
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · have hpos := h (-x) (neg_pos.mpr hx')
      rw [neg_sq, hyperbolicSineIntegral_neg, neg_div_neg_eq] at hpos
      exact hpos
    · exact h x hx'
  intro y hy
  rw [le_div_iff₀ hy]
  have h := add_cube_div_eighteen_le_hyperbolicSineIntegral hy.le
  linarith

/-- Small-argument limit `lim_{x → 0} Shi(x) / x = 1`. -/
theorem tendsto_hyperbolicSineIntegral_div_zero :
    Tendsto (fun x : ℝ ↦ hyperbolicSineIntegral x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hd := hasDerivAt_hyperbolicSineIntegral 0
  rw [sinhc_zero, hasDerivAt_iff_tendsto_slope] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp [slope_def_field]

private lemma factorial_five_mul_le (m : ℕ) :
    600 * (2 * m)! ≤ (2 * (m + 2) + 1) * (2 * (m + 2) + 1)! := by
  have h1 : 120 * (2 * m)! ≤ (2 * (m + 2) + 1)! := by
    rw [show 2 * (m + 2) + 1 = 2 * m + 5 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    have hstep : 120 ≤ (2 * m + 5) * (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) := by
      have p1 : 20 ≤ (2 * m + 5) * (2 * m + 4) := by nlinarith
      have p2 : 6 ≤ (2 * m + 3) * (2 * m + 2) := by nlinarith
      have p3 : 1 ≤ 2 * m + 1 := by omega
      calc 120 = 20 * 6 * 1 := by norm_num
        _ ≤ ((2 * m + 5) * (2 * m + 4)) * ((2 * m + 3) * (2 * m + 2)) * (2 * m + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul p1 p2) p3
        _ = (2 * m + 5) * (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) := by ring
    have hmul := Nat.mul_le_mul_right (2 * m)! hstep
    simpa only [Nat.mul_assoc] using hmul
  have h5 : 5 ≤ 2 * (m + 2) + 1 := by omega
  have h2 := Nat.mul_le_mul h5 h1
  linarith

/-- Explicit fifth-order Taylor remainder bound for `Real.hyperbolicSineIntegral`:
for every `x : ℝ`, $|\mathrm{Shi}(x) - x - x^3 / 18| \le (|x|^5 / 600) \cosh x$. -/
theorem abs_hyperbolicSineIntegral_sub_poly_le (x : ℝ) :
    |hyperbolicSineIntegral x - x - x ^ 3 / 18| ≤ |x| ^ 5 / 600 * cosh x := by
  let a : ℕ → ℝ := fun n ↦ x ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1)! : ℝ))
  have hsum : HasSum a (hyperbolicSineIntegral x) := hasSum_hyperbolicSineIntegral x
  have hshift := (hasSum_nat_add_iff' 2).mpr hsum
  have hhead : ∑ i ∈ Finset.range 2, a i = x + x ^ 3 / 18 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [a, Nat.factorial]
    norm_num
  rw [hhead] at hshift
  have htail_eq : hyperbolicSineIntegral x - x - x ^ 3 / 18 = ∑' m : ℕ, a (m + 2) := by
    rw [hshift.tsum_eq]; ring
  have hcosh_sum : HasSum (fun m : ℕ ↦ |x| ^ (2 * m) / ((2 * m)! : ℝ)) (cosh |x|) := by
    have hC := Complex.hasSum_cosh ((|x| : ℝ) : ℂ)
    have hR := hC.map Complex.reCLM Complex.reCLM.continuous
    rw [← Complex.ofReal_cosh, Complex.reCLM_apply, Complex.ofReal_re] at hR
    refine hR.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hmaj_sum : HasSum (fun m : ℕ ↦ |x| ^ 5 / 600 * (|x| ^ (2 * m) / ((2 * m)! : ℝ)))
      (|x| ^ 5 / 600 * cosh x) := by
    rw [← cosh_abs]
    exact hcosh_sum.mul_left (|x| ^ 5 / 600)
  have hterm_le : ∀ m : ℕ,
      ‖a (m + 2)‖ ≤ |x| ^ 5 / 600 * (|x| ^ (2 * m) / ((2 * m)! : ℝ)) := fun m ↦ by
    dsimp only [a]
    have hden_pos : (0 : ℝ) < (((2 * (m + 2) + 1 : ℕ) : ℝ) * ((2 * (m + 2) + 1)! : ℝ)) := by
      positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden_pos]
    have hfac : (600 : ℝ) * ((2 * m)! : ℝ) ≤
        (((2 * (m + 2) + 1 : ℕ) : ℝ) * ((2 * (m + 2) + 1)! : ℝ)) := by
      exact_mod_cast factorial_five_mul_le m
    have hpow : |x| ^ (2 * (m + 2) + 1) = |x| ^ 5 * |x| ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, show |x| ^ 5 / 600 * (|x| ^ (2 * m) / ((2 * m)! : ℝ)) =
      (|x| ^ 5 * |x| ^ (2 * m)) / (600 * ((2 * m)! : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos _))) hfac
  have habs_le : ‖∑' m : ℕ, a (m + 2)‖ ≤
      ∑' m : ℕ, |x| ^ 5 / 600 * (|x| ^ (2 * m) / ((2 * m)! : ℝ)) := by
    have hnorm_sum : Summable fun m : ℕ ↦ ‖a (m + 2)‖ :=
      hmaj_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    calc ‖∑' m : ℕ, a (m + 2)‖
        ≤ ∑' m : ℕ, ‖a (m + 2)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' m : ℕ, |x| ^ 5 / 600 * (|x| ^ (2 * m) / ((2 * m)! : ℝ)) :=
          hnorm_sum.tsum_le_tsum hterm_le hmaj_sum.summable
  rw [htail_eq, ← Real.norm_eq_abs]
  exact habs_le.trans_eq hmaj_sum.tsum_eq

/-- Superlinear growth of `Real.hyperbolicSineIntegral`: `Shi(x) / x → +∞` as `x → +∞`. -/
theorem tendsto_hyperbolicSineIntegral_div_atTop :
    Tendsto (fun x : ℝ ↦ hyperbolicSineIntegral x / x) atTop atTop := by
  have hquad : Tendsto (fun x : ℝ ↦ 1 + x ^ 2 / 18) atTop atTop := by
    have hsq : Tendsto (fun x : ℝ ↦ x * x) atTop atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id
    have hdiv : Tendsto (fun x : ℝ ↦ x ^ 2 / 18) atTop atTop := by
      refine (hsq.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 18)).congr fun x ↦ ?_
      ring
    exact tendsto_const_nhds.add_atTop hdiv
  refine tendsto_atTop_mono' atTop ?_ hquad
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact one_add_sq_div_eighteen_le_hyperbolicSineIntegral_div hx.ne'

/-- Exponential lower bound for `x ≥ 0`: `sinh (x / 2) / 2 ≤ Real.hyperbolicSineIntegral x`. -/
theorem sinh_half_div_two_le_hyperbolicSineIntegral_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    sinh (x / 2) / 2 ≤ hyperbolicSineIntegral x := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp only [zero_div, sinh_zero, hyperbolicSineIntegral_zero]
    exact le_rfl
  have hxh : 0 ≤ x / 2 := by linarith
  have hxh_le : x / 2 ≤ x := by linarith
  rw [hyperbolicSineIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_sinhc.intervalIntegrable (μ := volume) 0 (x / 2))
      (continuous_sinhc.intervalIntegrable (μ := volume) (x / 2) x)]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..(x / 2), sinhc t :=
    intervalIntegral.integral_nonneg hxh fun t _ ↦ (sinhc_pos t).le
  have h2 : sinh (x / 2) / 2 ≤ ∫ t in (x / 2)..x, sinhc t := by
    have hmono := intervalIntegral.integral_mono_on hxh_le
      (intervalIntegrable_const (c := sinh (x / 2) / x) (μ := volume) (a := x / 2) (b := x))
      (continuous_sinhc.intervalIntegrable (μ := volume) (x / 2) x) fun t ht ↦ ?_
    · have hc : ∫ _ in (x / 2)..x, sinh (x / 2) / x = sinh (x / 2) / 2 := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        field_simp [hx0.ne']
        ring
      linarith
    · have ht_pos : 0 < t := by linarith [ht.1]
      rw [sinhc_of_ne_zero ht_pos.ne']
      have hsinh_le : sinh (x / 2) ≤ sinh t := sinh_le_sinh.mpr ht.1
      have hsinh_nn : 0 ≤ sinh (x / 2) := sinh_nonneg_iff.mpr hxh
      calc sinh (x / 2) / x
          ≤ sinh (x / 2) / t := div_le_div_of_nonneg_left hsinh_nn ht_pos ht.2
        _ ≤ sinh t / t := div_le_div_of_nonneg_right hsinh_le ht_pos.le
  linarith

/-- Exponential lower bound for `x ≥ 2`: `sinh (x / 2) / 2 ≤ Real.hyperbolicSineIntegral x`. -/
theorem sinh_half_div_two_le_hyperbolicSineIntegral {x : ℝ} (hx : 2 ≤ x) :
    sinh (x / 2) / 2 ≤ hyperbolicSineIntegral x :=
  sinh_half_div_two_le_hyperbolicSineIntegral_of_nonneg (by linarith)

/-! ### Concrete superlinear-growth witness -/

/-- Superlinear-growth witness: `3 ≤ Real.hyperbolicSineIntegral 6 / 6`. -/
theorem three_le_hyperbolicSineIntegral_six_div_six :
    3 ≤ hyperbolicSineIntegral 6 / 6 := by
  have h := one_add_sq_div_eighteen_le_hyperbolicSineIntegral_div (by norm_num : (6 : ℝ) ≠ 0)
  norm_num at h
  exact h

end Real
