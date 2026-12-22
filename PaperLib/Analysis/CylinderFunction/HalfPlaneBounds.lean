module

public import PaperLib.Analysis.CylinderFunction.ComplexLargeArg

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Right-Half-Plane Origin Limits and Global Modulus Bounds for Cylinder Functions

This module establishes punctured right-half-plane (`0 < z.re`) origin limits as `z → 0` and
uniform global modulus bounds across the entire open right half-plane `{z : ℂ | 0 < z.re}` for the
Hankel function `Complex.hankelH2`, the Bessel function of the first kind `Complex.besselJ`, their
complex derivatives, and the leading cosine asymptotic remainder of `Complex.besselJ`:

* **Origin limits (`z → 0` in `{0 < z.re}`)**:
  - `Complex.tendsto_besselJ_nhdsWithin_zero_re_pos`: `J_ν(z) → 0` for `0 < ν.re`.
  - `Complex.tendsto_cpow_half_mul_hankelH2_nhdsWithin_zero_re_pos`: `z^{1/2} H_ν^{(2)}(z) → 0`
    for `0 ≤ ν.re < 1 / 2` (including the logarithmic case `ν = 0`).
* **Global right-half-plane bounds (`0 < z.re`)**:
  - `Complex.exists_norm_hankelH2_le_of_re_pos`: `‖H_ν^{(2)}(z)‖ ≤ C / √‖z‖ * e^{Im z}` for
    `0 ≤ ν.re < 1 / 2`.
  - `Complex.exists_norm_deriv_hankelH2_le_of_re_pos`:
    `‖(H_ν^{(2)})'(z)‖ ≤ D * (1 / √‖z‖ + 1 / ‖z‖^{3/2}) * e^{Im z}` for `0 ≤ ν.re < 1 / 2`.
  - `Complex.exists_norm_besselJ_le_of_re_pos`: `‖J_ν(z)‖ ≤ D / √‖z‖ * e^{|Im z|}` for
    `1 / 2 ≤ ν.re`.
  - `Complex.exists_norm_deriv_besselJ_le_of_re_pos`: `‖J_ν'(z)‖ ≤ E / √‖z‖ * e^{|Im z|}` for
    `1 / 2 < ν.re`.
  - `Complex.exists_norm_besselJ_sub_cos_le_rpow_five_fourths`:
    `‖J_ν(z) - (2 / (π z))^{1/2} cos(z - π ν / 2 - π / 4)‖ ≤ C / ‖z‖^{5/4} * e^{|Im z|}` for
    `1 / 2 < ν.re`.

## Main declarations

* `Complex.tendsto_besselJ_nhdsWithin_zero_re_pos`
* `Complex.tendsto_cpow_half_mul_hankelH2_nhdsWithin_zero_re_pos`
* `Complex.exists_norm_hankelH2_le_of_re_pos`
* `Complex.exists_norm_deriv_hankelH2_le_of_re_pos`
* `Complex.exists_norm_besselJ_le_of_re_pos`
* `Complex.exists_norm_deriv_besselJ_le_of_re_pos`
* `Complex.exists_norm_besselJ_sub_cos_le_rpow_five_fourths`

## References

* Peter Schlosser, *Time evolution of superoscillations for the Schr\"odinger equation in
  $\mathbb{R}\setminus\{0\}$*, arXiv:2203.10055 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Metric
open scoped Nat Topology Real

namespace Complex

/-! ### Elementary power, logarithm, harmonic, and leading-term bounds on `{0 < z.re}` -/

private lemma norm_ne_zero_of_re_pos {z : ℂ} (hre : 0 < z.re) : 0 < ‖z‖ :=
  norm_pos_iff.mpr (slitPlane_ne_zero (Or.inl hre))

private lemma abs_arg_div_two_le_pi_div_two {z : ℂ} (hre : 0 < z.re) :
    |(z / 2).arg| ≤ Real.pi / 2 := by
  refine abs_arg_le_pi_div_two_iff.mpr ?_
  have h : (z / 2).re = z.re / 2 := by simp
  linarith

private lemma norm_div_two_cpow_le (μ : ℂ) {z : ℂ} (hre : 0 < z.re) :
    ‖(z / 2) ^ μ‖ ≤ (2 ^ (-μ.re) * Real.exp (Real.pi / 2 * |μ.im|)) * ‖z‖ ^ μ.re := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hre)
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  rw [norm_cpow_of_ne_zero hz2, div_eq_mul_inv, ← Real.exp_neg]
  have hnorm : ‖z / 2‖ ^ μ.re = 2 ^ (-μ.re) * ‖z‖ ^ μ.re := by
    rw [norm_div, Complex.norm_ofNat, div_eq_mul_inv,
      Real.mul_rpow (norm_nonneg z) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), mul_comm]
  have hexp : Real.exp (-((z / 2).arg * μ.im)) ≤ Real.exp (Real.pi / 2 * |μ.im|) := by
    refine Real.exp_le_exp.mpr ?_
    calc -((z / 2).arg * μ.im) ≤ |(z / 2).arg * μ.im| := neg_le_abs _
      _ = |(z / 2).arg| * |μ.im| := abs_mul _ _
      _ ≤ Real.pi / 2 * |μ.im| :=
        mul_le_mul_of_nonneg_right (abs_arg_div_two_le_pi_div_two hre) (abs_nonneg _)
  rw [hnorm]
  calc 2 ^ (-μ.re) * ‖z‖ ^ μ.re * Real.exp (-((z / 2).arg * μ.im))
      ≤ 2 ^ (-μ.re) * ‖z‖ ^ μ.re * Real.exp (Real.pi / 2 * |μ.im|) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (2 ^ (-μ.re) * Real.exp (Real.pi / 2 * |μ.im|)) * ‖z‖ ^ μ.re := by ring

private lemma norm_two_div_pi_mul_cpow_half {z : ℂ} (hre : 0 < z.re) :
    ‖(2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)‖ = Real.sqrt (2 / Real.pi) / Real.sqrt ‖z‖ := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hre)
  have hw0 : 2 / ((Real.pi : ℂ) * z) ≠ 0 :=
    div_ne_zero two_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hz0)
  rw [norm_cpow_of_ne_zero hw0]
  have hre_half : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have him_half : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [hre_half, him_half, mul_zero, Real.exp_zero, div_one, norm_div, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow Real.pi_pos.le (norm_nonneg z), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), div_div]

private lemma norm_hankelH2_lead_le (μ : ℂ) {z : ℂ} (hre : 0 < z.re) :
    ‖((2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)) *
      exp (-I * (z - (Real.pi : ℂ) * μ / 2 - (Real.pi : ℂ) / 4))‖ ≤
      (Real.sqrt (2 / Real.pi) * Real.exp (Real.pi * |μ.im| / 2)) / Real.sqrt ‖z‖ *
        Real.exp z.im := by
  rw [norm_mul, norm_two_div_pi_mul_cpow_half hre, norm_exp]
  have hre_exp : (-I * (z - (Real.pi : ℂ) * μ / 2 - (Real.pi : ℂ) / 4)).re ≤
      Real.pi * |μ.im| / 2 + z.im := by
    have h1 : (-I * (z - (Real.pi : ℂ) * μ / 2 - (Real.pi : ℂ) / 4)).re =
        z.im - Real.pi * μ.im / 2 := by simp
    rw [h1]
    have habs : -μ.im ≤ |μ.im| := neg_le_abs μ.im
    have hmul : Real.pi * (-μ.im) / 2 ≤ Real.pi * |μ.im| / 2 := by gcongr
    linarith
  calc Real.sqrt (2 / Real.pi) / Real.sqrt ‖z‖ *
        Real.exp (-I * (z - (Real.pi : ℂ) * μ / 2 - (Real.pi : ℂ) / 4)).re
      ≤ Real.sqrt (2 / Real.pi) / Real.sqrt ‖z‖ *
          Real.exp (Real.pi * |μ.im| / 2 + z.im) := by gcongr
    _ = (Real.sqrt (2 / Real.pi) * Real.exp (Real.pi * |μ.im| / 2)) / Real.sqrt ‖z‖ *
          Real.exp z.im := by
        rw [Real.exp_add]; ring

private lemma norm_cos_phase_le (μ : ℂ) (z : ℂ) :
    ‖cos (z - (Real.pi : ℂ) * μ / 2 - (Real.pi : ℂ) / 4)‖ ≤
      Real.exp (Real.pi * |μ.im| / 2) * Real.exp |z.im| := by
  set ω : ℂ := z - (Real.pi : ℂ) * μ / 2 - (Real.pi : ℂ) / 4
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have him : |ω.im| ≤ Real.pi * |μ.im| / 2 + |z.im| := by
    have h1 : ω.im = z.im - Real.pi * μ.im / 2 := by simp [ω]
    rw [h1]
    calc |z.im - Real.pi * μ.im / 2|
        ≤ |z.im| + |Real.pi * μ.im / 2| := abs_sub _ _
      _ = Real.pi * |μ.im| / 2 + |z.im| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          add_comm]
  have he1 : ‖exp (ω * I)‖ ≤ Real.exp (Real.pi * |μ.im| / 2 + |z.im|) := by
    rw [norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre1 : (ω * I).re = -ω.im := by simp
    linarith [neg_le_abs ω.im]
  have he2 : ‖exp (-ω * I)‖ ≤ Real.exp (Real.pi * |μ.im| / 2 + |z.im|) := by
    rw [norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre2 : (-ω * I).re = ω.im := by simp
    linarith [le_abs_self ω.im]
  calc ‖exp (ω * I) + exp (-ω * I)‖ / 2
      ≤ (‖exp (ω * I)‖ + ‖exp (-ω * I)‖) / 2 := by gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp (Real.pi * |μ.im| / 2 + |z.im|) +
          Real.exp (Real.pi * |μ.im| / 2 + |z.im|)) / 2 := by gcongr
    _ = Real.exp (Real.pi * |μ.im| / 2) * Real.exp |z.im| := by rw [Real.exp_add]; ring

private lemma norm_besselJ_cos_lead_le (μ : ℂ) {z : ℂ} (hre : 0 < z.re) :
    ‖((2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)) *
      cos (z - (Real.pi : ℂ) * μ / 2 - (Real.pi : ℂ) / 4)‖ ≤
      (Real.sqrt (2 / Real.pi) * Real.exp (Real.pi * |μ.im| / 2)) / Real.sqrt ‖z‖ *
        Real.exp |z.im| := by
  rw [norm_mul, norm_two_div_pi_mul_cpow_half hre]
  calc Real.sqrt (2 / Real.pi) / Real.sqrt ‖z‖ *
        ‖cos (z - (Real.pi : ℂ) * μ / 2 - (Real.pi : ℂ) / 4)‖
      ≤ Real.sqrt (2 / Real.pi) / Real.sqrt ‖z‖ *
          (Real.exp (Real.pi * |μ.im| / 2) * Real.exp |z.im|) :=
        mul_le_mul_of_nonneg_left (norm_cos_phase_le μ z) (by positivity)
    _ = (Real.sqrt (2 / Real.pi) * Real.exp (Real.pi * |μ.im| / 2)) / Real.sqrt ‖z‖ *
          Real.exp |z.im| := by ring

private lemma harmonic_cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    have : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    linarith

private lemma harmonic_cast_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
    linarith

private lemma norm_log_div_two_le {z : ℂ} (hre : 0 < z.re) (hz1 : ‖z‖ ≤ 1) :
    ‖log (z / 2)‖ ≤ -Real.log ‖z‖ + Real.log 2 + Real.pi / 2 := by
  have hzpos : 0 < ‖z‖ := norm_ne_zero_of_re_pos hre
  have hle1 : ‖z / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hlog_nonpos : Real.log ‖z / 2‖ ≤ 0 :=
    Real.log_nonpos (norm_nonneg _) hle1
  have habs_re : |(log (z / 2)).re| = -Real.log ‖z‖ + Real.log 2 := by
    rw [log_re, abs_of_nonpos hlog_nonpos, norm_div, Complex.norm_ofNat,
      Real.log_div hzpos.ne' (by positivity)]
    ring
  have habs_im : |(log (z / 2)).im| ≤ Real.pi / 2 := by
    rw [log_im]
    exact abs_arg_div_two_le_pi_div_two hre
  calc ‖log (z / 2)‖ ≤ |(log (z / 2)).re| + |(log (z / 2)).im| := norm_le_abs_re_add_abs_im _
    _ ≤ (-Real.log ‖z‖ + Real.log 2) + Real.pi / 2 := by linarith
    _ = -Real.log ‖z‖ + Real.log 2 + Real.pi / 2 := by ring

private lemma neg_log_le_four_mul_rpow_neg_quarter {r : ℝ} (hr0 : 0 < r) :
    -Real.log r ≤ 4 * r ^ (-(1 / 4 : ℝ)) := by
  have h1 := Real.log_le_rpow_div (inv_pos.mpr hr0).le (by norm_num : (0 : ℝ) < 1 / 4)
  rw [Real.log_inv, Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le] at h1
  linarith

private lemma neg_log_mul_le_four {r : ℝ} (hr0 : 0 < r) : -Real.log r * r ≤ 4 := by
  have h1 := neg_log_le_four_mul_rpow_neg_quarter hr0
  by_cases hr1 : r ≤ 1
  · calc -Real.log r * r ≤ (4 * r ^ (-(1 / 4 : ℝ))) * r :=
          mul_le_mul_of_nonneg_right h1 hr0.le
      _ = 4 * r ^ (3 / 4 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add_one hr0.ne']
          norm_num
      _ ≤ 4 * 1 := by
          gcongr
          exact Real.rpow_le_one hr0.le hr1 (by norm_num)
      _ = 4 := mul_one 4
  · push Not at hr1
    have hlog_pos : 0 < Real.log r := Real.log_pos hr1
    have hneg : -Real.log r * r < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hlog_pos) hr0
    linarith

private lemma one_le_exp_one_mul_exp_im {z : ℂ} (hz1 : ‖z‖ ≤ 1) :
    1 ≤ Real.exp 1 * Real.exp z.im := by
  rw [← Real.exp_add]
  refine Real.one_le_exp ?_
  have him : -1 ≤ z.im := by
    linarith [neg_le_of_abs_le ((abs_im_le_norm z).trans hz1)]
  linarith

private lemma one_le_exp_abs_im (z : ℂ) : 1 ≤ Real.exp |z.im| :=
  Real.one_le_exp (abs_nonneg z.im)

private lemma rpow_neg_three_halves_le_inv_sqrt {r : ℝ} (hr1 : 1 ≤ r) :
    r ^ (-(3 / 2 : ℝ)) ≤ 1 / Real.sqrt r := by
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)

/-! ### Small-argument (`0 < z.re`, `‖z‖ ≤ 1`) bounds for `besselJ`, `besselY`, and `hankelH2` -/

private lemma exists_norm_besselJ_le_rpow_of_norm_le_one (μ : ℂ) :
    ∃ K ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ 1 → ‖besselJ μ z‖ ≤ K * ‖z‖ ^ μ.re := by
  have hcont : Continuous (fun z : ℂ ↦ regularizedHGFun 0 {μ + 1} (-(z / 2) ^ 2)) := by
    have hhg : Differentiable ℂ (regularizedHGFun 0 {μ + 1}) :=
      fun w ↦ (analyticAt_regularizedHGFun_zero w).differentiableAt
    exact hhg.continuous.comp (((continuous_id.div_const 2).pow 2).neg)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont.continuousOn
  set C₀ : ℝ := 2 ^ (-μ.re) * Real.exp (Real.pi / 2 * |μ.im|)
  refine ⟨max M 0 * C₀, by positivity, fun z hre hz1 ↦ ?_⟩
  have hmem : z ∈ closedBall (0 : ℂ) 1 := by simpa using hz1
  have hfg : ‖regularizedHGFun 0 {μ + 1} (-(z / 2) ^ 2)‖ ≤ max M 0 :=
    (hM z hmem).trans (le_max_left M 0)
  rw [besselJ_def, norm_mul]
  calc ‖(z / 2) ^ μ‖ * ‖regularizedHGFun 0 {μ + 1} (-(z / 2) ^ 2)‖
      ≤ (C₀ * ‖z‖ ^ μ.re) * max M 0 :=
        mul_le_mul (norm_div_two_cpow_le μ hre) hfg (norm_nonneg _) (by positivity)
    _ = (max M 0 * C₀) * ‖z‖ ^ μ.re := by ring

private lemma norm_deriv_order_besselJ_zero_le {z : ℂ} (hre : 0 < z.re) (hz1 : ‖z‖ ≤ 1) :
    ‖deriv (fun κ : ℂ ↦ besselJ κ z) 0‖ ≤
      Real.exp 1 *
        (-Real.log ‖z‖ + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant| + 1) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hre)
  have hsum := hasSum_deriv_order_besselJ_natCast hz0 0
  set L : ℝ := -Real.log ‖z‖ + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant| + 1
  have hL0 : 0 ≤ L := by
    have hlog0 : 0 ≤ -Real.log ‖z‖ :=
      neg_nonneg.mpr (Real.log_nonpos (norm_nonneg z) hz1)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hterm : ∀ j : ℕ,
      ‖(-1 : ℂ) ^ j * (z / 2) ^ (2 * j + 0) / ((j.factorial : ℂ) * (j + 0).factorial) *
        (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 0))‖ ≤
        L * (1 / j.factorial) := by
    intro j
    have hz2_le : ‖z / 2‖ ≤ 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
    have hpow_le : ‖z / 2‖ ^ (2 * j + 0) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz2_le
    have hfac_ge : (1 : ℝ) ≤ ((j + 0).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    have hlog_fac : ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 0)‖ ≤
        (-Real.log ‖z‖ + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant|) + j := by
      have h1 : ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 0)‖ ≤
          ‖log (z / 2)‖ + ‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖(harmonic (j + 0) : ℂ)‖ := by
        calc ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 0)‖
            ≤ ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖ + ‖(harmonic (j + 0) : ℂ)‖ :=
              norm_sub_le _ _
          _ ≤ ‖log (z / 2)‖ + ‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖(harmonic (j + 0) : ℂ)‖ := by
            gcongr; exact norm_add_le _ _
      have h2 : ‖(Real.eulerMascheroniConstant : ℂ)‖ = |Real.eulerMascheroniConstant| :=
        Complex.norm_real _
      have h3 : ‖(harmonic (j + 0) : ℂ)‖ ≤ j := by
        rw [Nat.add_zero,
          show ((harmonic j : ℚ) : ℂ) = (((harmonic j : ℚ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (harmonic_cast_nonneg j)]
        exact harmonic_cast_le_nat j
      linarith [norm_log_div_two_le hre hz1]
    have hj_div : (j : ℝ) / ((j + 0).factorial : ℝ) ≤ 1 := by
      rw [Nat.add_zero, div_le_one (by positivity)]
      exact_mod_cast j.self_le_factorial
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    set A : ℝ := -Real.log ‖z‖ + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant|
    have hA0 : 0 ≤ A := by
      have hlog0 : 0 ≤ -Real.log ‖z‖ := neg_nonneg.mpr (Real.log_nonpos (norm_nonneg z) hz1)
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    calc ‖z / 2‖ ^ (2 * j + 0) / ((j.factorial : ℝ) * (j + 0).factorial) *
          ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 0)‖
        ≤ 1 / ((j.factorial : ℝ) * (j + 0).factorial) * (A + j) := by
          gcongr
      _ = (A / (j + 0).factorial + (j : ℝ) / (j + 0).factorial) * (1 / j.factorial) := by ring
      _ ≤ (A / 1 + 1) * (1 / j.factorial) := by gcongr
      _ = L * (1 / j.factorial) := by simp [L, A]
  have hs_maj : Summable (fun j : ℕ ↦ L * (1 / (j.factorial : ℝ))) := by
    simpa only [one_pow] using (Real.summable_pow_div_factorial 1).mul_left L
  have hs_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs_maj
  have hsum0 : deriv (fun κ : ℂ ↦ besselJ κ z) 0 =
      ∑' j : ℕ, (-1 : ℂ) ^ j * (z / 2) ^ (2 * j + 0) / ((j.factorial : ℂ) * (j + 0).factorial) *
        (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 0)) := by
    simpa using hsum.tsum_eq.symm
  rw [hsum0]
  have hexp1 : (∑' j : ℕ, 1 / (j.factorial : ℝ)) = Real.exp 1 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [one_pow]
  calc ‖∑' j : ℕ, (-1 : ℂ) ^ j * (z / 2) ^ (2 * j + 0) / ((j.factorial : ℂ) * (j + 0).factorial) *
        (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (j + 0))‖
      ≤ ∑' j : ℕ, L * (1 / (j.factorial : ℝ)) :=
        (norm_tsum_le_tsum_norm hs_norm).trans (Summable.tsum_le_tsum hterm hs_norm hs_maj)
    _ = L * ∑' j : ℕ, 1 / (j.factorial : ℝ) := tsum_mul_left
    _ = Real.exp 1 * L := by rw [hexp1, mul_comm]

private lemma exists_norm_hankelH2_zero_le_rpow_neg_quarter :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ 1 →
      ‖hankelH2 0 z‖ ≤ C * ‖z‖ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨K₀, hK₀, hJ₀⟩ := exists_norm_besselJ_le_rpow_of_norm_le_one 0
  set B₀ : ℝ := Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant| + 1
  set C : ℝ := K₀ + (2 / Real.pi) * Real.exp 1 * (4 + B₀)
  refine ⟨C, by positivity, fun z hre hz1 ↦ ?_⟩
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hre)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hrpow1 : (1 : ℝ) ≤ ‖z‖ ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hzpos.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hzpos _) |>.mpr
      (Real.rpow_le_one hzpos.le hz1 (by norm_num))
  have hY0 : besselY 0 z = (2 / (Real.pi : ℂ)) * deriv (fun κ : ℂ ↦ besselJ κ z) 0 := by
    have h := besselY_intCast 0 hz0
    simp only [Int.cast_zero, neg_zero, zpow_zero, one_mul] at h
    rw [h]; ring
  have hY_le : ‖besselY 0 z‖ ≤ (2 / Real.pi) * Real.exp 1 * (4 + B₀) * ‖z‖ ^ (-(1 / 4 : ℝ)) := by
    rw [hY0, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hd := norm_deriv_order_besselJ_zero_le hre hz1
    have hlog := neg_log_le_four_mul_rpow_neg_quarter hzpos
    have hB₀ : 0 ≤ B₀ := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    calc 2 / Real.pi * ‖deriv (fun κ : ℂ ↦ besselJ κ z) 0‖
        ≤ 2 / Real.pi * (Real.exp 1 * (-Real.log ‖z‖ + B₀)) := by
          gcongr
          simpa [B₀, add_assoc] using hd
      _ ≤ 2 / Real.pi * (Real.exp 1 * (4 * ‖z‖ ^ (-(1 / 4 : ℝ)) + B₀ * ‖z‖ ^ (-(1 / 4 : ℝ)))) := by
          gcongr
          linarith [le_mul_of_one_le_right hB₀ hrpow1]
      _ = (2 / Real.pi) * Real.exp 1 * (4 + B₀) * ‖z‖ ^ (-(1 / 4 : ℝ)) := by ring
  have hJ_le : ‖besselJ 0 z‖ ≤ K₀ * ‖z‖ ^ (-(1 / 4 : ℝ)) := by
    have h1 := hJ₀ z hre hz1
    simp only [zero_re, Real.rpow_zero, mul_one] at h1
    exact h1.trans (le_mul_of_one_le_right hK₀ hrpow1)
  rw [hankelH2_eq 0 hz0]
  calc ‖besselJ 0 z - I * besselY 0 z‖
      ≤ ‖besselJ 0 z‖ + ‖I * besselY 0 z‖ := norm_sub_le _ _
    _ = ‖besselJ 0 z‖ + ‖besselY 0 z‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ K₀ * ‖z‖ ^ (-(1 / 4 : ℝ)) +
          (2 / Real.pi) * Real.exp 1 * (4 + B₀) * ‖z‖ ^ (-(1 / 4 : ℝ)) := add_le_add hJ_le hY_le
    _ = C * ‖z‖ ^ (-(1 / 4 : ℝ)) := by simp only [C]; ring

private lemma norm_deriv_order_besselJ_one_series_le {z : ℂ} (hre : 0 < z.re) (hz1 : ‖z‖ ≤ 1)
    (h : ℕ → ℕ) (hh : ∀ m, h m ≤ m + 1) :
    ‖∑' m : ℕ, (-1 : ℂ) ^ m * (z / 2) ^ (2 * m + 1) / ((m.factorial : ℂ) * (m + 1).factorial) *
      (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (h m))‖ ≤
      Real.exp 1 * (2 + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant| + 1) := by
  have hzpos : 0 < ‖z‖ := norm_ne_zero_of_re_pos hre
  set B₁ : ℝ := 2 + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant| + 1
  have hterm : ∀ m : ℕ,
      ‖(-1 : ℂ) ^ m * (z / 2) ^ (2 * m + 1) / ((m.factorial : ℂ) * (m + 1).factorial) *
        (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (h m))‖ ≤
        B₁ * (1 / m.factorial) := by
    intro m
    have hz2_le : ‖z / 2‖ ≤ 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
    have hpow_le : ‖z / 2‖ ^ (2 * m + 1) ≤ ‖z‖ / 2 := by
      rw [pow_succ, mul_comm]
      have h1 : ‖z / 2‖ ^ (2 * m) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz2_le
      have h2 : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      calc ‖z / 2‖ * ‖z / 2‖ ^ (2 * m) ≤ ‖z / 2‖ * 1 :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖z‖ / 2 := by rw [mul_one, h2]
    have hlog_fac : ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (h m)‖ ≤
        (-Real.log ‖z‖ + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant|) + (m + 1) := by
      have h1 : ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (h m)‖ ≤
          ‖log (z / 2)‖ + ‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖(harmonic (h m) : ℂ)‖ := by
        calc ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (h m)‖
            ≤ ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ)‖ + ‖(harmonic (h m) : ℂ)‖ :=
              norm_sub_le _ _
          _ ≤ ‖log (z / 2)‖ + ‖(Real.eulerMascheroniConstant : ℂ)‖ + ‖(harmonic (h m) : ℂ)‖ := by
            gcongr; exact norm_add_le _ _
      have h2 : ‖(Real.eulerMascheroniConstant : ℂ)‖ = |Real.eulerMascheroniConstant| :=
        Complex.norm_real _
      have h3 : ‖(harmonic (h m) : ℂ)‖ ≤ (m : ℝ) + 1 := by
        rw [show ((harmonic (h m) : ℚ) : ℂ) = (((harmonic (h m) : ℚ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (harmonic_cast_nonneg (h m))]
        exact (harmonic_cast_le_nat (h m)).trans (by exact_mod_cast hh m)
      linarith [norm_log_div_two_le hre hz1]
    have hm1_div : ((m : ℝ) + 1) / ((m + 1).factorial : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (m + 1).self_le_factorial
    have hfac1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    have hprod_le : (‖z‖ / 2) *
        ((-Real.log ‖z‖ + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant|) + (m + 1)) /
          ((m + 1).factorial : ℝ) ≤ B₁ := by
      set C₀ : ℝ := Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant|
      have hC₀ : 0 ≤ C₀ := by
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity
      have hz_half_le : ‖z‖ / 2 ≤ 1 := by linarith
      have hrlog : (‖z‖ / 2) * (-Real.log ‖z‖) ≤ 2 := by
        linarith [neg_log_mul_le_four hzpos]
      have hnum : (‖z‖ / 2) * (-Real.log ‖z‖ + C₀) ≤ 2 + C₀ := by
        calc (‖z‖ / 2) * (-Real.log ‖z‖ + C₀)
            = (‖z‖ / 2) * (-Real.log ‖z‖) + (‖z‖ / 2) * C₀ := by ring
          _ ≤ 2 + 1 * C₀ := add_le_add hrlog (mul_le_mul_of_nonneg_right hz_half_le hC₀)
          _ = 2 + C₀ := by ring
      have hassoc : -Real.log ‖z‖ + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant| =
          -Real.log ‖z‖ + C₀ := by simp [C₀]; ring
      rw [hassoc]
      calc (‖z‖ / 2) * ((-Real.log ‖z‖ + C₀) + ((m : ℝ) + 1)) / ((m + 1).factorial : ℝ)
          = ((‖z‖ / 2) * (-Real.log ‖z‖ + C₀)) / ((m + 1).factorial : ℝ) +
              (‖z‖ / 2) * (((m : ℝ) + 1) / ((m + 1).factorial : ℝ)) := by ring
        _ ≤ (2 + C₀) / 1 + 1 * 1 := by
            refine add_le_add ?_ (mul_le_mul hz_half_le hm1_div (by positivity) zero_le_one)
            exact div_le_div₀ (by positivity) hnum zero_lt_one hfac1
        _ = B₁ := by simp [B₁, C₀]; ring
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_natCast]
    calc ‖(z / 2) ^ (2 * m + 1)‖ / ((m.factorial : ℝ) * (m + 1).factorial) *
          ‖log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (h m)‖
        ≤ (‖z‖ / 2) / ((m.factorial : ℝ) * (m + 1).factorial) *
            ((-Real.log ‖z‖ + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant|) +
              (m + 1)) := by
          rw [norm_pow]
          gcongr
      _ = ((‖z‖ / 2) *
            ((-Real.log ‖z‖ + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant|) +
              (m + 1)) / ((m + 1).factorial : ℝ)) * (1 / m.factorial) := by ring
      _ ≤ B₁ * (1 / m.factorial) := mul_le_mul_of_nonneg_right hprod_le (by positivity)
  have hs_maj : Summable (fun m : ℕ ↦ B₁ * (1 / (m.factorial : ℝ))) := by
    simpa only [one_pow] using (Real.summable_pow_div_factorial 1).mul_left B₁
  have hs_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs_maj
  have hexp1 : (∑' m : ℕ, 1 / (m.factorial : ℝ)) = Real.exp 1 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [one_pow]
  calc ‖∑' m : ℕ, (-1 : ℂ) ^ m * (z / 2) ^ (2 * m + 1) / ((m.factorial : ℂ) * (m + 1).factorial) *
        (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic (h m))‖
      ≤ ∑' m : ℕ, B₁ * (1 / (m.factorial : ℝ)) :=
        (norm_tsum_le_tsum_norm hs_norm).trans (Summable.tsum_le_tsum hterm hs_norm hs_maj)
    _ = B₁ * ∑' m : ℕ, 1 / (m.factorial : ℝ) := tsum_mul_left
    _ = Real.exp 1 * B₁ := by rw [hexp1, mul_comm]

private lemma exists_norm_hankelH2_one_le_div_norm :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ 1 → ‖hankelH2 1 z‖ ≤ C / ‖z‖ := by
  obtain ⟨K₁, hK₁, hJ₁⟩ := exists_norm_besselJ_le_rpow_of_norm_le_one 1
  set S₁ : ℝ := Real.exp 1 * (2 + Real.log 2 + Real.pi / 2 + |Real.eulerMascheroniConstant| + 1)
  set C : ℝ := K₁ + (1 / Real.pi) * (2 * S₁ + 2)
  refine ⟨C, by positivity, fun z hre hz1 ↦ ?_⟩
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hre)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hinv1 : 1 ≤ 1 / ‖z‖ := one_le_div hzpos |>.mpr hz1
  have hY1 : besselY 1 z =
      (1 / (Real.pi : ℂ)) *
        (deriv (fun κ : ℂ ↦ besselJ κ z) 1 + (-1 : ℂ) * deriv (fun κ : ℂ ↦ besselJ κ z) (-1)) := by
    simpa using besselY_intCast 1 hz0
  have hd_pos : ‖deriv (fun κ : ℂ ↦ besselJ κ z) 1‖ ≤ S₁ := by
    have hsum1 := hasSum_deriv_order_besselJ_natCast hz0 1
    simp only [Nat.cast_one] at hsum1
    rw [← hsum1.tsum_eq]
    exact norm_deriv_order_besselJ_one_series_le hre hz1 (fun m ↦ m + 1) (fun _ ↦ le_rfl)
  have hd_neg : ‖(-1 : ℂ) * deriv (fun κ : ℂ ↦ besselJ κ z) (-1)‖ ≤ S₁ + 2 / ‖z‖ := by
    have hsum := hasSum_deriv_order_besselJ_neg_natCast hz0 1
    simp only [Nat.cast_one, pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero, mul_zero, zero_sub,
      zpow_neg, zpow_one] at hsum
    have heq : (-1 : ℂ) * deriv (fun κ : ℂ ↦ besselJ κ z) (-1) =
        (∑' m : ℕ, (-1 : ℂ) ^ m * (z / 2) ^ (2 * m + 1) / ((m.factorial : ℂ) * (m + 1).factorial) *
          (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic m)) - (z / 2)⁻¹ := by
      linear_combination hsum.tsum_eq.symm
    have hinv_norm : ‖(z / 2)⁻¹‖ = 2 / ‖z‖ := by
      rw [inv_div, norm_div, Complex.norm_ofNat]
    rw [heq]
    calc ‖(∑' m : ℕ, (-1 : ℂ) ^ m * (z / 2) ^ (2 * m + 1) /
            ((m.factorial : ℂ) * (m + 1).factorial) *
            (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic m)) - (z / 2)⁻¹‖
        ≤ ‖∑' m : ℕ, (-1 : ℂ) ^ m * (z / 2) ^ (2 * m + 1) /
            ((m.factorial : ℂ) * (m + 1).factorial) *
            (log (z / 2) + (Real.eulerMascheroniConstant : ℂ) - harmonic m)‖ + ‖(z / 2)⁻¹‖ :=
          norm_sub_le _ _
      _ ≤ S₁ + 2 / ‖z‖ := by
          rw [hinv_norm]
          gcongr
          exact norm_deriv_order_besselJ_one_series_le hre hz1 id (fun m ↦ Nat.le_succ m)
  have hY_le : ‖besselY 1 z‖ ≤ (1 / Real.pi) * (2 * S₁ + 2) / ‖z‖ := by
    rw [hY1, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hS₁0 : 0 ≤ S₁ := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    calc 1 / Real.pi * ‖deriv (fun κ : ℂ ↦ besselJ κ z) 1 +
          (-1 : ℂ) * deriv (fun κ : ℂ ↦ besselJ κ z) (-1)‖
        ≤ 1 / Real.pi * (‖deriv (fun κ : ℂ ↦ besselJ κ z) 1‖ +
            ‖(-1 : ℂ) * deriv (fun κ : ℂ ↦ besselJ κ z) (-1)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ 1 / Real.pi * (S₁ + (S₁ + 2 / ‖z‖)) := by gcongr
      _ = 1 / Real.pi * (2 * S₁ * 1 + 2 * (1 / ‖z‖)) := by ring
      _ ≤ 1 / Real.pi * (2 * S₁ * (1 / ‖z‖) + 2 * (1 / ‖z‖)) := by gcongr
      _ = (1 / Real.pi) * (2 * S₁ + 2) / ‖z‖ := by ring
  have hJ_le : ‖besselJ 1 z‖ ≤ K₁ / ‖z‖ := by
    have h1 := hJ₁ z hre hz1
    simp only [one_re, Real.rpow_one] at h1
    have hle1 : K₁ * ‖z‖ ≤ K₁ * 1 := mul_le_mul_of_nonneg_left hz1 hK₁
    have hle2 : K₁ * 1 ≤ K₁ * (1 / ‖z‖) := mul_le_mul_of_nonneg_left hinv1 hK₁
    simpa [div_eq_mul_inv] using h1.trans (hle1.trans hle2)
  rw [hankelH2_eq 1 hz0]
  calc ‖besselJ 1 z - I * besselY 1 z‖
      ≤ ‖besselJ 1 z‖ + ‖I * besselY 1 z‖ := norm_sub_le _ _
    _ = ‖besselJ 1 z‖ + ‖besselY 1 z‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ K₁ / ‖z‖ + (1 / Real.pi) * (2 * S₁ + 2) / ‖z‖ := add_le_add hJ_le hY_le
    _ = C / ‖z‖ := by simp only [C]; ring

private lemma exists_norm_hankelH2_le_of_sin_ne_zero {μ : ℂ} (hsin : sin (Real.pi * μ) ≠ 0) :
    ∃ K ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ 1 →
      ‖hankelH2 μ z‖ ≤ K * ‖z‖ ^ (-|μ.re|) := by
  obtain ⟨K₁, hK₁, hJ₁⟩ := exists_norm_besselJ_le_rpow_of_norm_le_one μ
  obtain ⟨K₂, hK₂, hJ₂⟩ := exists_norm_besselJ_le_rpow_of_norm_le_one (-μ)
  set A : ℝ := ‖exp (I * (Real.pi : ℂ) * μ)‖
  set S : ℝ := ‖sin ((Real.pi : ℂ) * μ)‖
  have hS_pos : 0 < S := norm_pos_iff.mpr hsin
  refine ⟨(A * K₁ + K₂) / S, by positivity, fun z hre hz1 ↦ ?_⟩
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hre)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr1 : ‖z‖ ^ μ.re ≤ ‖z‖ ^ (-|μ.re|) :=
    Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (neg_abs_le μ.re)
  have hr2 : ‖z‖ ^ (-μ).re ≤ ‖z‖ ^ (-|μ.re|) := by
    rw [neg_re]
    exact Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (by linarith [le_abs_self μ.re])
  rw [hankelH2_eq_of_sin_ne_zero hz0 hsin, norm_div, norm_mul, norm_I, one_mul]
  calc ‖exp (I * (Real.pi : ℂ) * μ) * besselJ μ z - besselJ (-μ) z‖ / S
      ≤ (‖exp (I * (Real.pi : ℂ) * μ) * besselJ μ z‖ + ‖besselJ (-μ) z‖) / S := by
        gcongr; exact norm_sub_le _ _
    _ = (A * ‖besselJ μ z‖ + ‖besselJ (-μ) z‖) / S := by rw [norm_mul]
    _ ≤ (A * (K₁ * ‖z‖ ^ μ.re) + K₂ * ‖z‖ ^ (-μ).re) / S := by
        gcongr
        · exact hJ₁ z hre hz1
        · exact hJ₂ z hre hz1
    _ ≤ (A * (K₁ * ‖z‖ ^ (-|μ.re|)) + K₂ * ‖z‖ ^ (-|μ.re|)) / S := by gcongr
    _ = (A * K₁ + K₂) / S * ‖z‖ ^ (-|μ.re|) := by ring

private lemma sin_pi_mul_ne_zero_of_re_in_strip {ν : ℂ} (hν0 : 0 ≤ ν.re) (hν1 : ν.re < 1 / 2)
    (hν_ne : ν ≠ 0) : sin (Real.pi * ν) ≠ 0 := by
  intro hsin
  obtain ⟨k, rfl⟩ := (sin_pi_mul_eq_zero_iff ν).mp hsin
  rw [intCast_re] at hν0 hν1
  have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hν0
  have hk1 : k < 1 := by
    by_contra hk
    push Not at hk
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk_eq : k = 0 := by omega
  exact hν_ne (by simp [hk_eq])

private lemma exists_rpow_bound_hankelH2_norm_le_one {ν : ℂ} (hν0 : 0 ≤ ν.re)
    (hν1 : ν.re < 1 / 2) :
    ∃ α : ℝ, α < 1 / 2 ∧ ∃ K ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ 1 →
      ‖hankelH2 ν z‖ ≤ K * ‖z‖ ^ (-α) := by
  rcases eq_or_ne ν 0 with rfl | hν_ne
  · refine ⟨1 / 4, by norm_num, ?_⟩
    exact exists_norm_hankelH2_zero_le_rpow_neg_quarter
  · refine ⟨ν.re, hν1, ?_⟩
    obtain ⟨K, hK0, hbd⟩ :=
      exists_norm_hankelH2_le_of_sin_ne_zero (sin_pi_mul_ne_zero_of_re_in_strip hν0 hν1 hν_ne)
    refine ⟨K, hK0, fun z hre hz1 ↦ ?_⟩
    simpa [abs_of_nonneg hν0] using hbd z hre hz1

/-! ### Punctured right-half-plane origin limits (`z → 0`, `0 < z.re`) -/

/-- **Origin limit of `Complex.besselJ` in the right half-plane**: for every `ν : ℂ` with
`0 < ν.re`, `besselJ ν z → 0` as `z → 0` within `{z : ℂ | 0 < z.re}`. -/
theorem tendsto_besselJ_nhdsWithin_zero_re_pos {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (besselJ ν) (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 0) := by
  obtain ⟨K, _, hbd⟩ := exists_norm_besselJ_le_rpow_of_norm_le_one ν
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm_lim : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 0) := by
    simpa using tendsto_norm_zero.mono_left nhdsWithin_le_nhds
  have hrpow_lim : Tendsto (fun z : ℂ ↦ K * ‖z‖ ^ ν.re) (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 0) := by
    have h0 := (Real.continuousAt_rpow_const 0 ν.re (Or.inr hν.le)).tendsto.comp hnorm_lim
    rw [Real.zero_rpow hν.ne'] at h0
    simpa using h0.const_mul K
  have hev_le1 : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re}] 0, ‖z‖ ≤ 1 := by
    have hball : closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds 0 zero_lt_one
    filter_upwards [nhdsWithin_le_nhds hball] with z hz
    simpa using hz
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow_lim
  filter_upwards [self_mem_nhdsWithin, hev_le1] with z hre hz1
  exact hbd z hre hz1

/-- **Origin limit of `z^{1/2} H_ν^{(2)}(z)` in the right half-plane**: for every `ν : ℂ` with
`0 ≤ ν.re < 1 / 2`, `z ^ (1 / 2 : ℂ) * hankelH2 ν z → 0` as `z → 0` within
`{z : ℂ | 0 < z.re}`. -/
theorem tendsto_cpow_half_mul_hankelH2_nhdsWithin_zero_re_pos {ν : ℂ}
    (hν0 : 0 ≤ ν.re) (hν1 : ν.re < 1 / 2) :
    Tendsto (fun z : ℂ ↦ z ^ (1 / 2 : ℂ) * hankelH2 ν z) (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 0) := by
  obtain ⟨α, hα, K, _, hbd⟩ := exists_rpow_bound_hankelH2_norm_le_one hν0 hν1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hexp_pos : 0 < 1 / 2 - α := by linarith
  have hnorm_lim : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 0) := by
    simpa using tendsto_norm_zero.mono_left nhdsWithin_le_nhds
  have hrpow_lim :
      Tendsto (fun z : ℂ ↦ K * ‖z‖ ^ (1 / 2 - α)) (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 0) := by
    have h0 := (Real.continuousAt_rpow_const 0 (1 / 2 - α) (Or.inr hexp_pos.le)).tendsto.comp
      hnorm_lim
    rw [Real.zero_rpow hexp_pos.ne'] at h0
    simpa using h0.const_mul K
  have hev_le1 : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re}] 0, ‖z‖ ≤ 1 := by
    filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) zero_lt_one)] with z hz
    simpa using hz
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow_lim
  filter_upwards [self_mem_nhdsWithin, hev_le1] with z hre hz1
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hre)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hcpow : ‖z ^ (1 / 2 : ℂ)‖ = ‖z‖ ^ (1 / 2 : ℝ) := by
    rw [norm_cpow_of_ne_zero hz0]
    have h1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have h2 : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [h1, h2, mul_zero, Real.exp_zero, div_one]
  rw [norm_mul, hcpow]
  calc ‖z‖ ^ (1 / 2 : ℝ) * ‖hankelH2 ν z‖
      ≤ ‖z‖ ^ (1 / 2 : ℝ) * (K * ‖z‖ ^ (-α)) :=
        mul_le_mul_of_nonneg_left (hbd z hre hz1) (by positivity)
    _ = K * (‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (-α)) := by ring
    _ = K * ‖z‖ ^ (1 / 2 - α) := by rw [← Real.rpow_add hzpos, sub_eq_add_neg]

/-! ### Global right-half-plane modulus bounds (`0 < z.re`) -/

private lemma exists_norm_hankelH2_le_of_one_le_norm (μ : ℂ) :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ →
      ‖hankelH2 μ z‖ ≤ C / Real.sqrt ‖z‖ * Real.exp z.im := by
  obtain ⟨C₁, hC₁, hrem⟩ := exists_norm_hankelH2_sub_lead_le μ
  set L : ℝ := Real.sqrt (2 / Real.pi) * Real.exp (Real.pi * |μ.im| / 2)
  refine ⟨L + C₁, by positivity, fun z hre hz1 ↦ ?_⟩
  set lead : ℂ := ((2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)) *
    exp (-I * (z - (Real.pi : ℂ) * μ / 2 - (Real.pi : ℂ) / 4))
  have hr : ‖z‖ ^ (-(3 / 2 : ℝ)) ≤ 1 / Real.sqrt ‖z‖ := rpow_neg_three_halves_le_inv_sqrt hz1
  calc ‖hankelH2 μ z‖
      = ‖lead + (hankelH2 μ z - lead)‖ := by ring_nf
    _ ≤ ‖lead‖ + ‖hankelH2 μ z - lead‖ := norm_add_le _ _
    _ ≤ L / Real.sqrt ‖z‖ * Real.exp z.im +
          C₁ * Real.exp z.im * ‖z‖ ^ (-(3 / 2 : ℝ)) :=
        add_le_add (norm_hankelH2_lead_le μ hre) (hrem z hre hz1)
    _ ≤ L / Real.sqrt ‖z‖ * Real.exp z.im +
          C₁ * Real.exp z.im * (1 / Real.sqrt ‖z‖) := by gcongr
    _ = (L + C₁) / Real.sqrt ‖z‖ * Real.exp z.im := by ring

/-- **Global right-half-plane modulus bound for `Complex.hankelH2`**: for every `ν : ℂ` with
`0 ≤ ν.re < 1 / 2`, there exists `C ≥ 0` such that for all `z : ℂ` with `0 < z.re`,
`‖hankelH2 ν z‖ ≤ C / √‖z‖ * e^{Im z}`. -/
theorem exists_norm_hankelH2_le_of_re_pos {ν : ℂ} (hν0 : 0 ≤ ν.re) (hν1 : ν.re < 1 / 2) :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re →
      ‖hankelH2 ν z‖ ≤ C / Real.sqrt ‖z‖ * Real.exp z.im := by
  obtain ⟨α, hα, K, hK0, hsmall⟩ := exists_rpow_bound_hankelH2_norm_le_one hν0 hν1
  obtain ⟨C_lg, hClg0, hlarge⟩ := exists_norm_hankelH2_le_of_one_le_norm ν
  refine ⟨max (K * Real.exp 1) C_lg, by positivity, fun z hre ↦ ?_⟩
  by_cases hz1 : ‖z‖ ≤ 1
  · have hzpos : 0 < ‖z‖ := norm_ne_zero_of_re_pos hre
    have hrpow : ‖z‖ ^ (-α) ≤ 1 / Real.sqrt ‖z‖ := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hzpos.le]
      exact Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (by linarith)
    have hexp : 1 ≤ Real.exp 1 * Real.exp z.im := one_le_exp_one_mul_exp_im hz1
    calc ‖hankelH2 ν z‖
        ≤ K * ‖z‖ ^ (-α) := hsmall z hre hz1
      _ ≤ K * (1 / Real.sqrt ‖z‖) * 1 := by rw [mul_one]; gcongr
      _ ≤ K * (1 / Real.sqrt ‖z‖) * (Real.exp 1 * Real.exp z.im) := by gcongr
      _ = (K * Real.exp 1) / Real.sqrt ‖z‖ * Real.exp z.im := by ring
      _ ≤ max (K * Real.exp 1) C_lg / Real.sqrt ‖z‖ * Real.exp z.im := by
          gcongr; exact le_max_left _ _
  · push Not at hz1
    exact (hlarge z hre hz1.le).trans (by gcongr; exact le_max_right _ _)

/-- **Global right-half-plane derivative bound for `Complex.hankelH2`**: for every `ν : ℂ` with
`0 ≤ ν.re < 1 / 2`, there exists `D ≥ 0` such that for all `z : ℂ` with `0 < z.re`,
`‖deriv (hankelH2 ν) z‖ ≤ D * (1 / √‖z‖ + 1 / ‖z‖^{3/2}) * e^{Im z}`. -/
theorem exists_norm_deriv_hankelH2_le_of_re_pos {ν : ℂ} (hν0 : 0 ≤ ν.re) (hν1 : ν.re < 1 / 2) :
    ∃ D ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re →
      ‖deriv (hankelH2 ν) z‖ ≤
        D * (1 / Real.sqrt ‖z‖ + 1 / ‖z‖ ^ (3 / 2 : ℝ)) * Real.exp z.im := by
  obtain ⟨C₀, hC₀, hH₀⟩ := exists_norm_hankelH2_le_of_re_pos hν0 hν1
  obtain ⟨C_m1, hCm1, hHm1⟩ := exists_norm_hankelH2_le_of_one_le_norm (ν - 1)
  obtain ⟨C_p1, hCp1, hHp1⟩ := exists_norm_hankelH2_le_of_one_le_norm (ν + 1)
  have hsmall_p1 : ∃ K₁ ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ 1 →
      ‖hankelH2 (ν + 1) z‖ ≤ K₁ / ‖z‖ ^ (3 / 2 : ℝ) := by
    rcases eq_or_ne ν 0 with rfl | hν_ne
    · obtain ⟨K₁, hK₁, hbd₁⟩ := exists_norm_hankelH2_one_le_div_norm
      refine ⟨K₁, hK₁, fun z hre hz1 ↦ ?_⟩
      have hzpos : 0 < ‖z‖ := norm_ne_zero_of_re_pos hre
      have hr : 1 / ‖z‖ ≤ 1 / ‖z‖ ^ (3 / 2 : ℝ) := by
        rw [one_div, one_div, ← Real.rpow_neg_one, ← Real.rpow_neg hzpos.le]
        exact Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (by norm_num)
      rw [zero_add]
      refine (hbd₁ z hre hz1).trans ?_
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hr hK₁
    · have hsin_p1 : sin (Real.pi * (ν + 1)) ≠ 0 := by
        rw [show (Real.pi : ℂ) * (ν + 1) = Real.pi * ν + Real.pi by ring, sin_add_pi]
        exact neg_ne_zero.mpr (sin_pi_mul_ne_zero_of_re_in_strip hν0 hν1 hν_ne)
      obtain ⟨K₁, hK₁, hbd₁⟩ := exists_norm_hankelH2_le_of_sin_ne_zero hsin_p1
      refine ⟨K₁, hK₁, fun z hre hz1 ↦ ?_⟩
      have hzpos : 0 < ‖z‖ := norm_ne_zero_of_re_pos hre
      have hre_p1 : |(ν + 1).re| < 3 / 2 := by
        simp only [add_re, one_re]
        rw [abs_of_pos (by linarith)]
        linarith
      have hr : ‖z‖ ^ (-|(ν + 1).re|) ≤ 1 / ‖z‖ ^ (3 / 2 : ℝ) := by
        rw [one_div, ← Real.rpow_neg hzpos.le]
        exact Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (by linarith)
      refine (hbd₁ z hre hz1).trans ?_
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hr hK₁
  obtain ⟨K₁, hK₁, hbd_p1⟩ := hsmall_p1
  set D_sm : ℝ := ‖ν‖ * C₀ + K₁ * Real.exp 1
  set D_lg : ℝ := (C_m1 + C_p1) / 2
  refine ⟨max D_sm D_lg, by positivity, fun z hre ↦ ?_⟩
  by_cases hz1 : ‖z‖ ≤ 1
  · have hzpos : 0 < ‖z‖ := norm_ne_zero_of_re_pos hre
    rw [(hasDerivAt_hankelH2 ν (Or.inl hre)).deriv]
    have hterm1 : ‖ν / z * hankelH2 ν z‖ ≤ ‖ν‖ * C₀ / ‖z‖ ^ (3 / 2 : ℝ) * Real.exp z.im := by
      have hsq : ‖z‖ * Real.sqrt ‖z‖ = ‖z‖ ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hzpos.le (by norm_num)]
        norm_num
      rw [norm_mul, norm_div]
      calc ‖ν‖ / ‖z‖ * ‖hankelH2 ν z‖
          ≤ ‖ν‖ / ‖z‖ * (C₀ / Real.sqrt ‖z‖ * Real.exp z.im) :=
            mul_le_mul_of_nonneg_left (hH₀ z hre) (by positivity)
        _ = ‖ν‖ * C₀ / (‖z‖ * Real.sqrt ‖z‖) * Real.exp z.im := by ring
        _ = ‖ν‖ * C₀ / ‖z‖ ^ (3 / 2 : ℝ) * Real.exp z.im := by rw [hsq]
    have hterm2 : ‖hankelH2 (ν + 1) z‖ ≤ K₁ * Real.exp 1 / ‖z‖ ^ (3 / 2 : ℝ) * Real.exp z.im := by
      have hexp := one_le_exp_one_mul_exp_im hz1
      calc ‖hankelH2 (ν + 1) z‖
          ≤ (K₁ / ‖z‖ ^ (3 / 2 : ℝ)) * 1 := by rw [mul_one]; exact hbd_p1 z hre hz1
        _ ≤ (K₁ / ‖z‖ ^ (3 / 2 : ℝ)) * (Real.exp 1 * Real.exp z.im) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = K₁ * Real.exp 1 / ‖z‖ ^ (3 / 2 : ℝ) * Real.exp z.im := by ring
    have hnonneg : 0 ≤ 1 / Real.sqrt ‖z‖ := by positivity
    calc ‖ν / z * hankelH2 ν z - hankelH2 (ν + 1) z‖
        ≤ ‖ν / z * hankelH2 ν z‖ + ‖hankelH2 (ν + 1) z‖ := norm_sub_le _ _
      _ ≤ ‖ν‖ * C₀ / ‖z‖ ^ (3 / 2 : ℝ) * Real.exp z.im +
            K₁ * Real.exp 1 / ‖z‖ ^ (3 / 2 : ℝ) * Real.exp z.im := add_le_add hterm1 hterm2
      _ = D_sm * (0 + 1 / ‖z‖ ^ (3 / 2 : ℝ)) * Real.exp z.im := by simp only [D_sm]; ring
      _ ≤ max D_sm D_lg * (1 / Real.sqrt ‖z‖ + 1 / ‖z‖ ^ (3 / 2 : ℝ)) * Real.exp z.im := by
          gcongr
          exact le_max_left _ _
  · push Not at hz1
    rw [(hasDerivAt_hankelH2_div ν (Or.inl hre)).deriv, norm_div, Complex.norm_ofNat]
    have hnonneg : 0 ≤ 1 / ‖z‖ ^ (3 / 2 : ℝ) := by positivity
    calc ‖hankelH2 (ν - 1) z - hankelH2 (ν + 1) z‖ / 2
        ≤ (‖hankelH2 (ν - 1) z‖ + ‖hankelH2 (ν + 1) z‖) / 2 := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (C_m1 / Real.sqrt ‖z‖ * Real.exp z.im + C_p1 / Real.sqrt ‖z‖ * Real.exp z.im) / 2 := by
          gcongr
          · exact hHm1 z hre hz1.le
          · exact hHp1 z hre hz1.le
      _ = D_lg * (1 / Real.sqrt ‖z‖ + 0) * Real.exp z.im := by simp only [D_lg]; ring
      _ ≤ max D_sm D_lg * (1 / Real.sqrt ‖z‖ + 1 / ‖z‖ ^ (3 / 2 : ℝ)) * Real.exp z.im := by
          gcongr
          exact le_max_right _ _

private lemma exists_norm_besselJ_le_of_one_le_norm (μ : ℂ) :
    ∃ D ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ →
      ‖besselJ μ z‖ ≤ D / Real.sqrt ‖z‖ * Real.exp |z.im| := by
  obtain ⟨C₁, hC₁, hrem⟩ := exists_norm_besselJ_sub_cos_le μ
  set L : ℝ := Real.sqrt (2 / Real.pi) * Real.exp (Real.pi * |μ.im| / 2)
  refine ⟨L + C₁, by positivity, fun z hre hz1 ↦ ?_⟩
  set lead : ℂ := ((2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)) *
    cos (z - (Real.pi : ℂ) * μ / 2 - (Real.pi : ℂ) / 4)
  have hr : ‖z‖ ^ (-(3 / 2 : ℝ)) ≤ 1 / Real.sqrt ‖z‖ := rpow_neg_three_halves_le_inv_sqrt hz1
  calc ‖besselJ μ z‖
      = ‖lead + (besselJ μ z - lead)‖ := by ring_nf
    _ ≤ ‖lead‖ + ‖besselJ μ z - lead‖ := norm_add_le _ _
    _ ≤ L / Real.sqrt ‖z‖ * Real.exp |z.im| +
          C₁ * Real.exp |z.im| * ‖z‖ ^ (-(3 / 2 : ℝ)) :=
        add_le_add (norm_besselJ_cos_lead_le μ hre) (hrem z hre hz1)
    _ ≤ L / Real.sqrt ‖z‖ * Real.exp |z.im| +
          C₁ * Real.exp |z.im| * (1 / Real.sqrt ‖z‖) := by gcongr
    _ = (L + C₁) / Real.sqrt ‖z‖ * Real.exp |z.im| := by ring

/-- **Global right-half-plane modulus bound for `Complex.besselJ`**: for every `ν : ℂ` with
`1 / 2 ≤ ν.re`, there exists `D ≥ 0` such that for all `z : ℂ` with `0 < z.re`,
`‖besselJ ν z‖ ≤ D / √‖z‖ * e^{|Im z|}`. -/
theorem exists_norm_besselJ_le_of_re_pos {ν : ℂ} (hν : 1 / 2 ≤ ν.re) :
    ∃ D ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re →
      ‖besselJ ν z‖ ≤ D / Real.sqrt ‖z‖ * Real.exp |z.im| := by
  obtain ⟨K, hK0, hsmall⟩ := exists_norm_besselJ_le_rpow_of_norm_le_one ν
  obtain ⟨D_lg, hDlg0, hlarge⟩ := exists_norm_besselJ_le_of_one_le_norm ν
  refine ⟨max K D_lg, by positivity, fun z hre ↦ ?_⟩
  by_cases hz1 : ‖z‖ ≤ 1
  · have hzpos : 0 < ‖z‖ := norm_ne_zero_of_re_pos hre
    have hrpow : ‖z‖ ^ ν.re ≤ 1 / Real.sqrt ‖z‖ := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hzpos.le]
      exact Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (by linarith)
    calc ‖besselJ ν z‖
        ≤ K * ‖z‖ ^ ν.re := hsmall z hre hz1
      _ ≤ K * (1 / Real.sqrt ‖z‖) * 1 := by rw [mul_one]; gcongr
      _ ≤ K * (1 / Real.sqrt ‖z‖) * Real.exp |z.im| :=
          mul_le_mul_of_nonneg_left (one_le_exp_abs_im z) (by positivity)
      _ = K / Real.sqrt ‖z‖ * Real.exp |z.im| := by ring
      _ ≤ max K D_lg / Real.sqrt ‖z‖ * Real.exp |z.im| := by gcongr; exact le_max_left _ _
  · push Not at hz1
    exact (hlarge z hre hz1.le).trans (by gcongr; exact le_max_right _ _)

/-- **Global right-half-plane derivative bound for `Complex.besselJ`**: for every `ν : ℂ` with
`1 / 2 < ν.re`, there exists `E ≥ 0` such that for all `z : ℂ` with `0 < z.re`,
`‖deriv (besselJ ν) z‖ ≤ E / √‖z‖ * e^{|Im z|}`. -/
theorem exists_norm_deriv_besselJ_le_of_re_pos {ν : ℂ} (hν : 1 / 2 < ν.re) :
    ∃ E ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re →
      ‖deriv (besselJ ν) z‖ ≤ E / Real.sqrt ‖z‖ * Real.exp |z.im| := by
  obtain ⟨K_m1, hKm1, hsm_m1⟩ := exists_norm_besselJ_le_rpow_of_norm_le_one (ν - 1)
  obtain ⟨K_p1, hKp1, hsm_p1⟩ := exists_norm_besselJ_le_rpow_of_norm_le_one (ν + 1)
  obtain ⟨D_m1, hDm1, hlg_m1⟩ := exists_norm_besselJ_le_of_one_le_norm (ν - 1)
  obtain ⟨D_p1, hDp1, hlg_p1⟩ := exists_norm_besselJ_le_of_one_le_norm (ν + 1)
  set E_sm : ℝ := (K_m1 + K_p1) / 2
  set E_lg : ℝ := (D_m1 + D_p1) / 2
  refine ⟨max E_sm E_lg, by positivity, fun z hre ↦ ?_⟩
  rw [deriv_besselJ_eq_sub_div ν (Or.inl hre), norm_div, Complex.norm_ofNat]
  by_cases hz1 : ‖z‖ ≤ 1
  · have hzpos : 0 < ‖z‖ := norm_ne_zero_of_re_pos hre
    have hr_m1 : ‖z‖ ^ (ν - 1).re ≤ 1 / Real.sqrt ‖z‖ := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hzpos.le]
      exact Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (by simp; linarith)
    have hr_p1 : ‖z‖ ^ (ν + 1).re ≤ 1 / Real.sqrt ‖z‖ := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hzpos.le]
      exact Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (by simp; linarith)
    calc ‖besselJ (ν - 1) z - besselJ (ν + 1) z‖ / 2
        ≤ (‖besselJ (ν - 1) z‖ + ‖besselJ (ν + 1) z‖) / 2 := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (K_m1 * ‖z‖ ^ (ν - 1).re + K_p1 * ‖z‖ ^ (ν + 1).re) / 2 := by
          gcongr
          · exact hsm_m1 z hre hz1
          · exact hsm_p1 z hre hz1
      _ ≤ (K_m1 * (1 / Real.sqrt ‖z‖) + K_p1 * (1 / Real.sqrt ‖z‖)) / 2 * 1 := by
          rw [mul_one]; gcongr
      _ ≤ (K_m1 * (1 / Real.sqrt ‖z‖) + K_p1 * (1 / Real.sqrt ‖z‖)) / 2 * Real.exp |z.im| :=
          mul_le_mul_of_nonneg_left (one_le_exp_abs_im z) (by positivity)
      _ = E_sm / Real.sqrt ‖z‖ * Real.exp |z.im| := by simp only [E_sm]; ring
      _ ≤ max E_sm E_lg / Real.sqrt ‖z‖ * Real.exp |z.im| := by gcongr; exact le_max_left _ _
  · push Not at hz1
    calc ‖besselJ (ν - 1) z - besselJ (ν + 1) z‖ / 2
        ≤ (‖besselJ (ν - 1) z‖ + ‖besselJ (ν + 1) z‖) / 2 := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (D_m1 / Real.sqrt ‖z‖ * Real.exp |z.im| +
            D_p1 / Real.sqrt ‖z‖ * Real.exp |z.im|) / 2 := by
          gcongr
          · exact hlg_m1 z hre hz1.le
          · exact hlg_p1 z hre hz1.le
      _ = E_lg / Real.sqrt ‖z‖ * Real.exp |z.im| := by simp only [E_lg]; ring
      _ ≤ max E_sm E_lg / Real.sqrt ‖z‖ * Real.exp |z.im| := by gcongr; exact le_max_right _ _

/-- **Global right-half-plane `‖z‖^{-5/4}` cosine asymptotic remainder bound for
`Complex.besselJ`**: for every `ν : ℂ` with `1 / 2 < ν.re`, there exists `C ≥ 0` such that for
all `z : ℂ` with `0 < z.re`,
`‖J_ν(z) - (2 / (π z))^{1/2} cos(z - π ν / 2 - π / 4)‖ ≤ C / ‖z‖^{5/4} * e^{|Im z|}`. -/
theorem exists_norm_besselJ_sub_cos_le_rpow_five_fourths {ν : ℂ} (hν : 1 / 2 < ν.re) :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, 0 < z.re →
      ‖besselJ ν z -
        ((2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)) *
          cos (z - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)‖ ≤
        C / ‖z‖ ^ (5 / 4 : ℝ) * Real.exp |z.im| := by
  obtain ⟨K, hK0, hsmall⟩ := exists_norm_besselJ_le_rpow_of_norm_le_one ν
  obtain ⟨C_lg, hClg0, hlarge⟩ := exists_norm_besselJ_sub_cos_le ν
  set L : ℝ := Real.sqrt (2 / Real.pi) * Real.exp (Real.pi * |ν.im| / 2)
  refine ⟨max (K + L) C_lg, by positivity, fun z hre ↦ ?_⟩
  set lead : ℂ := ((2 / ((Real.pi : ℂ) * z)) ^ (1 / 2 : ℂ)) *
    cos (z - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)
  by_cases hz1 : ‖z‖ ≤ 1
  · have hzpos : 0 < ‖z‖ := norm_ne_zero_of_re_pos hre
    have hr_J : ‖z‖ ^ ν.re ≤ 1 / ‖z‖ ^ (5 / 4 : ℝ) := by
      rw [one_div, ← Real.rpow_neg hzpos.le]
      exact Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (by linarith)
    have hr_lead : 1 / Real.sqrt ‖z‖ ≤ 1 / ‖z‖ ^ (5 / 4 : ℝ) := by
      have h1 : 1 / Real.sqrt ‖z‖ = ‖z‖ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hzpos.le, one_div]
      have h2 : 1 / ‖z‖ ^ (5 / 4 : ℝ) = ‖z‖ ^ (-(5 / 4 : ℝ)) := by
        rw [Real.rpow_neg hzpos.le, one_div]
      rw [h1, h2]
      exact Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (by norm_num)
    have hJ_le : ‖besselJ ν z‖ ≤ K / ‖z‖ ^ (5 / 4 : ℝ) * Real.exp |z.im| := by
      calc ‖besselJ ν z‖
          ≤ K * ‖z‖ ^ ν.re := hsmall z hre hz1
        _ ≤ K * (1 / ‖z‖ ^ (5 / 4 : ℝ)) * 1 := by rw [mul_one]; gcongr
        _ ≤ K * (1 / ‖z‖ ^ (5 / 4 : ℝ)) * Real.exp |z.im| :=
            mul_le_mul_of_nonneg_left (one_le_exp_abs_im z) (by positivity)
        _ = K / ‖z‖ ^ (5 / 4 : ℝ) * Real.exp |z.im| := by ring
    have hlead_le : ‖lead‖ ≤ L / ‖z‖ ^ (5 / 4 : ℝ) * Real.exp |z.im| := by
      have h0 : ‖lead‖ ≤ L / Real.sqrt ‖z‖ * Real.exp |z.im| := norm_besselJ_cos_lead_le ν hre
      calc ‖lead‖
          ≤ L / Real.sqrt ‖z‖ * Real.exp |z.im| := h0
        _ = L * (1 / Real.sqrt ‖z‖) * Real.exp |z.im| := by ring
        _ ≤ L * (1 / ‖z‖ ^ (5 / 4 : ℝ)) * Real.exp |z.im| := by gcongr
        _ = L / ‖z‖ ^ (5 / 4 : ℝ) * Real.exp |z.im| := by ring
    calc ‖besselJ ν z - lead‖
        ≤ ‖besselJ ν z‖ + ‖lead‖ := norm_sub_le _ _
      _ ≤ K / ‖z‖ ^ (5 / 4 : ℝ) * Real.exp |z.im| +
            L / ‖z‖ ^ (5 / 4 : ℝ) * Real.exp |z.im| := add_le_add hJ_le hlead_le
      _ = (K + L) / ‖z‖ ^ (5 / 4 : ℝ) * Real.exp |z.im| := by ring
      _ ≤ max (K + L) C_lg / ‖z‖ ^ (5 / 4 : ℝ) * Real.exp |z.im| := by
          gcongr; exact le_max_left _ _
  · push Not at hz1
    have hr : ‖z‖ ^ (-(3 / 2 : ℝ)) ≤ 1 / ‖z‖ ^ (5 / 4 : ℝ) := by
      rw [one_div, ← Real.rpow_neg (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hz1.le (by norm_num)
    calc ‖besselJ ν z - lead‖
        ≤ C_lg * Real.exp |z.im| * ‖z‖ ^ (-(3 / 2 : ℝ)) := hlarge z hre hz1.le
      _ ≤ C_lg * Real.exp |z.im| * (1 / ‖z‖ ^ (5 / 4 : ℝ)) := by gcongr
      _ = C_lg / ‖z‖ ^ (5 / 4 : ℝ) * Real.exp |z.im| := by ring
      _ ≤ max (K + L) C_lg / ‖z‖ ^ (5 / 4 : ℝ) * Real.exp |z.im| := by
          gcongr; exact le_max_right _ _

end Complex
