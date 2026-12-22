module

public import PaperLib.Analysis.Approximation.LegendreProjection

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Mehler Integral Representations, Fejér–Szegő Positivity, and Filtered Legendre Kernel

Develops Mehler's first and second integral representations for classical Legendre polynomials
`Polynomial.legendre k`, both in singular trigonometric form (`(0, θ)` and `(θ, π)`) and in
nonsingular angular coordinates `Polynomial.mehlerAngleFirst` and `Polynomial.mehlerAngleSecond`
on `[0, π / 2]`. Uses the second representation to establish Fejér's Legendre partial-sum
positivity `Polynomial.sum_legendre_nonneg` on `[-1, 1]`, combines generating functions and
squared Chebyshev-II polynomials via Cauchy products to prove Szegő's §9.7(2) weighted
positivity inequality `Polynomial.sum_choose_add_two_mul_legendre_nonneg`, and transfers
positivity to the two-variable filtered Legendre kernel `Polynomial.filteredLegendreKernel` on
`[0, 1] × [0, 1]` via the azimuthal Fourier projection of the spherical harmonic addition theorem.

## Main declarations

* `Polynomial.mehlerAngleFirst` (`_def`, `_zero_right`, `_pi_div_two`,
  `continuous_mehlerAngleFirst`, `sin_mehlerAngleFirst_div_two`,
  `cos_mehlerAngleFirst_div_two`, `cos_mehlerAngleFirst`),
  `Polynomial.legendre_cos_eq_integral_mehlerAngleFirst`,
  `Polynomial.legendre_cos_eq_integral_first`.
* `Polynomial.mehlerAngleSecond` (`_def`, `_zero_right`, `_pi_div_two`,
  `continuous_mehlerAngleSecond`, `cos_mehlerAngleSecond_div_two`,
  `sin_mehlerAngleSecond_div_two`, `cos_mehlerAngleSecond`),
  `Polynomial.legendre_cos_eq_integral_mehlerAngleSecond`,
  `Polynomial.legendre_cos_eq_integral_second`.
* `Polynomial.sum_legendre_nonneg`,
  `Polynomial.sum_choose_add_two_mul_legendre_eq_sum_chebyshevU_sq`,
  `Polynomial.sum_choose_add_two_mul_legendre_nonneg`.
* `Polynomial.filteredLegendreKernel` (`_def`, `_zero`, `_comm`,
  `continuous_filteredLegendreKernel`, `integral_filteredLegendreKernel`,
  `filteredLegendreKernel_nonneg`), `Polynomial.filteredLegendreKernel_zero_witness`,
  `Polynomial.not_sum_legendre_nonneg_outside`.

## References

* JungHo Lee, Edward H. Kennedy, *Minimax Rates for Learning Smooth Populations of Parameters*,
  arXiv:2610.04135 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology ENNReal NNReal

namespace Polynomial

/-! ### Section 1: Analytic, Trigonometric, and Integral Helpers -/

section Helpers

private lemma one_sub_two_mul_add_sq_pos {r x : ℝ} (hr : |r| < 1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 - 2 * r * x + r ^ 2 := by
  have hrx : r * x ≤ |r| := (le_abs_self _).trans <| by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg r)).trans_eq
      (mul_one _)
  nlinarith [sq_abs r, sq_pos_of_pos (sub_pos.mpr hr)]

private lemma one_sub_two_mul_cos_add_sq_pos {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    0 < 1 - 2 * r * Real.cos t + r ^ 2 :=
  one_sub_two_mul_add_sq_pos hr ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩

private lemma cos_eq_one_sub_two_sin_sq_half (θ : ℝ) :
    Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
  conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
  linear_combination 2 * Real.sin_sq_add_cos_sq (θ / 2)

private lemma cos_eq_two_cos_sq_half_sub_one (θ : ℝ) :
    Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
  conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]

private lemma nonneg_on_Icc_of_Ioo {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ f y) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ f x :=
  ((isClosed_Ici.preimage hf).closure_subset_iff.mpr h)
    (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1) ▸ hx)

private lemma summable_linear_mul_pow (a b : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun k : ℕ ↦ (a * (k : ℝ) + b) * ρ ^ k :=
  (((summable_pow_mul_geometric_of_norm_lt_one 1
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])).mul_left a).add
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left b)).congr fun k ↦ by rw [pow_one]; ring

private lemma hasSum_cauchy_pow {a b : ℕ → ℝ} {r sa sb : ℝ}
    (ha_norm : Summable fun k ↦ ‖a k * r ^ k‖) (hb_norm : Summable fun m ↦ ‖b m * r ^ m‖)
    (ha : HasSum (fun k ↦ a k * r ^ k) sa) (hb : HasSum (fun m ↦ b m * r ^ m) sb) :
    HasSum (fun p ↦ (∑ k ∈ Finset.range (p + 1), a k * b (p - k)) * r ^ p) (sa * sb) := by
  have hprod := hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm
  rw [ha.tsum_eq, hb.tsum_eq] at hprod; refine hprod.congr_fun fun p ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc a k * b (p - k) * r ^ p = a k * b (p - k) * (r ^ k * r ^ (p - k)) := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
    _ = a k * r ^ k * (b (p - k) * r ^ (p - k)) := by ring

private lemma eq_of_hasSum_of_lt {a b : ℕ → ℝ} {f g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ r : ℝ, |r| < R → HasSum (fun n ↦ a n * r ^ n) (f r))
    (hb : ∀ r : ℝ, |r| < R → HasSum (fun n ↦ b n * r ^ n) (g r))
    (hfg : ∀ r : ℝ, |r| < R → f r = g r) (k : ℕ) : a k = b k := by
  let r₀ : ℝ≥0 := ⟨R / 2, by positivity⟩
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := half_pos hR
  have hr₀_lt : (r₀ : ℝ) < R := half_lt_self hR
  have mk_ps (c : ℕ → ℝ) (h : ℝ → ℝ)
      (hc : ∀ r : ℝ, |r| < R → HasSum (fun n ↦ c n * r ^ n) (h r)) :
      HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℝ c) 0 (r₀ : ℝ≥0∞) := by
    have hlim := (hc (r₀ : ℝ) (by rw [abs_of_pos hr₀_pos]; exact hr₀_lt)).summable
    have hev : ∀ᶠ n in atTop,
        ‖FormalMultilinearSeries.ofScalars ℝ c n‖ * (r₀ : ℝ) ^ n ≤ 1 := by
      filter_upwards [hlim.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds 0 zero_lt_one)]
        with n hn
      rw [Real.dist_eq, sub_zero] at hn; rw [FormalMultilinearSeries.ofScalars_norm,
        Real.norm_eq_abs, ← abs_of_nonneg (pow_nonneg hr₀_pos.le n), ← abs_mul]; exact hn.le
    refine ⟨FormalMultilinearSeries.le_radius_of_eventually_le _ 1 hev,
      ENNReal.coe_pos.mpr (by exact_mod_cast hr₀_pos), fun {y} hy ↦ ?_⟩
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_coe_iff (abs_nonneg y)] at hy; rw [zero_add]
    exact (hc y (hy.trans hr₀_lt)).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have heq : f =ᶠ[𝓝 (0 : ℝ)] g := Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR) fun r hr ↦
    hfg r (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hr)
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ)
    ((mk_ps a f ha).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      (mk_ps b g hb).hasFPowerSeriesAt heq)) k

private lemma exp_I_ofReal_eq (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma reCLM_ofReal_add_mul_I (a b : ℝ) :
    Complex.reCLM ((a : ℂ) + (b : ℂ) * Complex.I) = a := by
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma imCLM_ofReal_add_mul_I (a b : ℝ) :
    Complex.imCLM ((a : ℂ) + (b : ℂ) * Complex.I) = b := by
  simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma hasSum_pow_mul_cos_sin_half (r t : ℝ) (hr : |r| < 1) :
    HasSum (fun k : ℕ ↦ r ^ k * Real.cos (((k : ℝ) + 1 / 2) * t))
      ((1 - r) * Real.cos (t / 2) / (1 - 2 * r * Real.cos t + r ^ 2)) ∧
    HasSum (fun k : ℕ ↦ r ^ k * Real.sin (((k : ℝ) + 1 / 2) * t))
      ((1 + r) * Real.sin (t / 2) / (1 - 2 * r * Real.cos t + r ^ 2)) := by
  let w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  have hw : ‖w‖ < 1 := by
    dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr
  have hden_pos := one_sub_two_mul_cos_add_sq_pos hr t
  have h1w : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := congrArg norm h; rw [norm_one] at this; linarith
  let num : ℂ := Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) -
    (r : ℂ) * Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ))
  let den : ℝ := 1 - 2 * r * Real.cos t + r ^ 2
  have hlim_eq : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * (1 - w)⁻¹ = num / (den : ℂ) := by
    rw [← div_eq_mul_inv, div_eq_div_iff h1w (Complex.ofReal_ne_zero.mpr hden_pos.ne')]
    have hcos : Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-Complex.I * (t : ℂ)) =
        ((2 * Real.cos t : ℝ) : ℂ) := by
      rw [show -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring,
        exp_I_ofReal_eq t, exp_I_ofReal_eq (-t), Real.cos_neg, Real.sin_neg]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]; ring
    have hexp2 : Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) =
        Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp3 : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * Complex.exp (-Complex.I * (t : ℂ)) =
        Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp [num, den, w]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat] at hcos ⊢
    linear_combination (r : ℂ) * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * hcos -
      (r : ℂ) * hexp3 - (r : ℂ) ^ 2 * hexp2
  have hsum_c : HasSum
      (fun k : ℕ ↦ (r : ℂ) ^ k * Complex.exp (Complex.I * ((((k : ℝ) + 1 / 2) * t : ℝ) : ℂ)))
      (num / (den : ℂ)) := by
    have hg := (hasSum_geometric_of_norm_lt_one hw).mul_left
      (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)))
    rw [hlim_eq] at hg; refine hg.congr_fun fun k ↦ ?_
    calc (r : ℂ) ^ k * Complex.exp (Complex.I * ((((k : ℝ) + 1 / 2) * t : ℝ) : ℂ))
        = (r : ℂ) ^ k * (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) *
            Complex.exp ((k : ℂ) * (Complex.I * (t : ℂ)))) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * w ^ k := by
            dsimp [w]; rw [mul_pow, ← Complex.exp_natCast_mul]; ring
  have hdiv : num / (den : ℂ) = (((1 - r) * Real.cos (t / 2) / den : ℝ) : ℂ) +
      (((1 + r) * Real.sin (t / 2) / den : ℝ) : ℂ) * Complex.I := by
    have hnum_exp : num = (((1 - r) * Real.cos (t / 2) : ℝ) : ℂ) +
        (((1 + r) * Real.sin (t / 2) : ℝ) : ℂ) * Complex.I := by
      dsimp [num]
      rw [show -Complex.I * ((t / 2 : ℝ) : ℂ) = Complex.I * ((-(t / 2) : ℝ) : ℂ) by push_cast; ring,
        exp_I_ofReal_eq (t / 2), exp_I_ofReal_eq (-(t / 2)), Real.cos_neg, Real.sin_neg]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_one]; ring
    rw [hnum_exp, add_div, mul_div_right_comm, ← Complex.ofReal_div, ← Complex.ofReal_div]
  have hterm_exp (k : ℕ) :
      (r : ℂ) ^ k * Complex.exp (Complex.I * ((((k : ℝ) + 1 / 2) * t : ℝ) : ℂ)) =
        ((r ^ k * Real.cos (((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) +
          ((r ^ k * Real.sin (((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) * Complex.I := by
    rw [exp_I_ofReal_eq]; simp only [Complex.ofReal_pow, Complex.ofReal_mul]; ring
  have hre := Complex.reCLM.hasSum hsum_c; have him := Complex.imCLM.hasSum hsum_c
  rw [hdiv, reCLM_ofReal_add_mul_I] at hre; rw [hdiv, imCLM_ofReal_add_mul_I] at him
  exact ⟨hre.congr_fun fun k ↦ by rw [hterm_exp k, reCLM_ofReal_add_mul_I],
    him.congr_fun fun k ↦ by rw [hterm_exp k, imCLM_ofReal_add_mul_I]⟩

private lemma cos_sq_add_sin_sq_weighted_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    0 < a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 := by
  have hmin : min (a ^ 2) (b ^ 2) ≤ a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 := by
    nlinarith [min_le_left (a ^ 2) (b ^ 2), min_le_right (a ^ 2) (b ^ 2),
      sq_nonneg (Real.cos α), sq_nonneg (Real.sin α), Real.cos_sq_add_sin_sq α]
  exact lt_of_lt_of_le (lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)) hmin

private lemma integral_div_sq_cos_add_sq_sin_quarter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ α in (0 : ℝ)..(π / 4), a / (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) =
      Real.arctan (b / a) / b := by
  have hcont : Continuous fun α : ℝ ↦
      a / (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) :=
    continuous_const.div (by fun_prop) fun α ↦ (cos_sq_add_sin_sq_weighted_pos ha hb α).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦
      Real.arctan (b / a * Real.tan x) / b) (fun α hα ↦ by
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hα
    have hcos : Real.cos α ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩).ne'
    refine (((Real.hasDerivAt_tan hcos).const_mul (b / a)).arctan.div_const b).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    field_simp [ha.ne', hb.ne', hcos, (cos_sq_add_sin_sq_weighted_pos ha hb α).ne'])
    (hcont.intervalIntegrable _ _)]
  simp [Real.tan_pi_div_four, Real.tan_zero]

private lemma integral_div_sq_cos_add_sq_sin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ α in (0 : ℝ)..(π / 2), a / (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) =
      π / (2 * b) := by
  have hcont : Continuous fun α : ℝ ↦
      a / (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) :=
    continuous_const.div (by fun_prop) fun α ↦ (cos_sq_add_sin_sq_weighted_pos ha hb α).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (π / 4)) (hcont.intervalIntegrable (π / 4) (π / 2))]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun α : ℝ ↦ a / (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2)) (π / 2)
    (a := (0 : ℝ)) (b := π / 4)
  rw [sub_zero, show (π / 2 : ℝ) - π / 4 = π / 4 by ring] at hsub
  rw [show ∫ α in (π / 4 : ℝ)..(π / 2), a / (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) =
      (a / b) * ∫ β in (0 : ℝ)..(π / 4), b / (b ^ 2 * Real.cos β ^ 2 + a ^ 2 * Real.sin β ^ 2) by
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun β _ ↦ by
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm (a ^ 2 * Real.sin β ^ 2)]
      field_simp [hb.ne', (cos_sq_add_sin_sq_weighted_pos hb ha β).ne'],
    integral_div_sq_cos_add_sq_sin_quarter ha hb, integral_div_sq_cos_add_sq_sin_quarter hb ha,
    ← show (b / a)⁻¹ = a / b by field_simp, Real.arctan_inv_of_pos (div_pos hb ha)]
  field_simp [ha.ne', hb.ne']; ring

private lemma integral_div_sq_cos_add_sq_sin_swap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ α in (0 : ℝ)..(π / 2), a / (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2) =
      π / (2 * b) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun α : ℝ ↦ a / (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2)) (π / 2)
    (a := (0 : ℝ)) (b := π / 2)
  rw [sub_self, sub_zero] at hsub; rw [← integral_div_sq_cos_add_sq_sin ha hb, ← hsub]
  exact intervalIntegral.integral_congr fun α _ ↦ by
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm]

private lemma legendre_cos_eq_integral_of_series {θ M : ℝ} (hM : 0 < M)
    (g : ℕ → ℝ → ℝ) (hg_cont : ∀ n, Continuous (g n)) (hg_bd : ∀ n α, |g n α| ≤ M)
    (hg_sum : ∀ r : ℝ, |r| < 1 →
      (2 / π) * ∫ α in (0 : ℝ)..(π / 2), ∑' n : ℕ, r ^ n * g n α =
        (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2))⁻¹)
    (k : ℕ) :
    (legendre k).eval (Real.cos θ) = (2 / π) * ∫ α in (0 : ℝ)..(π / 2), g k α := by
  let c : ℕ → ℝ := fun n ↦ (2 / π) * ∫ α in (0 : ℝ)..(π / 2), g n α
  let f : ℝ → ℝ := fun r ↦ (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2))⁻¹
  have hc_sum (r : ℝ) (hr : |r| < 1) : HasSum (fun n ↦ c n * r ^ n) (f r) := by
    let F (n : ℕ) (α : ℝ) : ℝ := r ^ n * g n α
    have hF_bd (n : ℕ) :
        ∫ α in Set.Ioc (0 : ℝ) (π / 2), ‖F n α‖ ≤ (π / 2 * M) * |r| ^ n :=
      (integral_mono_of_nonneg (g := fun _ ↦ M * |r| ^ n)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrableOn_const measure_Ioc_lt_top.ne)
        (Eventually.of_forall fun α ↦ by
          dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm (|r| ^ n)]
          exact mul_le_mul_of_nonneg_right (hg_bd n α) (by positivity))).trans_eq <| by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
    have hswap : ∫ α in (0 : ℝ)..(π / 2), ∑' n : ℕ, F n α =
        ∑' n : ℕ, ∫ α in (0 : ℝ)..(π / 2), F n α := by
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
      exact (MeasureTheory.integral_tsum_of_summable_integral_norm (F := F)
        (fun n ↦ ((continuous_const.mul (hg_cont n)).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self))
        (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_bd
          ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left _))).symm
    have hcn_eq (n : ℕ) : c n * r ^ n = (2 / π) * ∫ α in (0 : ℝ)..(π / 2), F n α := by
      dsimp only [c, F]; rw [mul_assoc, ← intervalIntegral.integral_mul_const]
      congr 1; exact intervalIntegral.integral_congr fun α _ ↦ by ring
    have hsumm : Summable fun n : ℕ ↦ c n * r ^ n :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left M)
        fun n ↦ by
        rw [hcn_eq n, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π),
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
        have h1 := (norm_integral_le_integral_norm (fun α ↦ F n α)).trans (hF_bd n)
        rw [Real.norm_eq_abs] at h1
        calc (2 / π) * |∫ α in Set.Ioc 0 (π / 2), F n α|
            ≤ (2 / π) * ((π / 2 * M) * |r| ^ n) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = M * |r| ^ n := by field_simp [Real.pi_ne_zero]
    have htsum_c : ∑' n : ℕ, c n * r ^ n = f r := by
      calc ∑' n : ℕ, c n * r ^ n = (2 / π) * ∑' n : ℕ, ∫ α in (0 : ℝ)..(π / 2), F n α := by
            rw [← tsum_mul_left]; exact tsum_congr hcn_eq
        _ = (2 / π) * ∫ α in (0 : ℝ)..(π / 2), ∑' n : ℕ, F n α := by rw [hswap]
        _ = f r := hg_sum r hr
    exact htsum_c ▸ hsumm.hasSum
  have hp_sum (r : ℝ) (hr : |r| < 1) :
      HasSum (fun n ↦ (legendre n).eval (Real.cos θ) * r ^ n) (f r) := by
    have hx : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hs := (summable_pow_mul_legendre hr hx).hasSum
    rw [tsum_pow_mul_legendre hr hx] at hs; exact hs.congr_fun fun n ↦ mul_comm _ _
  exact (eq_of_hasSum_of_lt zero_lt_one hp_sum hc_sum (fun _ _ ↦ rfl) k).trans rfl

private lemma integral_Ioo_pi_div_two_eq_of_deriv_pos {φ φ' : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc 0 (π / 2)))
    (hderiv : ∀ α ∈ Ioo 0 (π / 2), HasDerivWithinAt φ (φ' α) (Ioo 0 (π / 2)) α)
    (hpos : ∀ α ∈ Ioo 0 (π / 2), 0 < φ' α) {g h : ℝ → ℝ}
    (heq : ∀ α ∈ Ioo 0 (π / 2), φ' α * g (φ α) = h α) :
    ∫ α in (0 : ℝ)..(π / 2), h α = ∫ t in φ 0..φ (π / 2), g t := by
  have hmono : StrictMonoOn φ (Icc 0 (π / 2)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (π / 2)) hcont
      (by simpa [interior_Icc] using hderiv) (by simpa [interior_Icc] using hpos)
  have himg : φ '' Ioo 0 (π / 2) = Ioo (φ 0) (φ (π / 2)) :=
    Subset.antisymm (fun _ ⟨α, hα, hαeq⟩ ↦ hαeq ▸ ⟨hmono ⟨le_rfl, by positivity⟩
      (Ioo_subset_Icc_self hα) hα.1, hmono (Ioo_subset_Icc_self hα) ⟨by positivity, le_rfl⟩ hα.2⟩)
      (intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ π / 2) hcont)
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2),
    intervalIntegral.integral_of_le
      (hmono.monotoneOn ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
      (hmono.injOn.mono Ioo_subset_Icc_self)]
  simp only [smul_eq_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ by
    rw [abs_of_pos (hpos α hα), (heq α hα).symm]

end Helpers

/-! ### Section 2: Mehler's First Integral Representation -/

section MehlerFirst

/-- First Mehler angular coordinate on $[0, \pi / 2]$:
$\phi_\theta(\alpha) = 2 \arcsin(\sin(\theta / 2) \sin\alpha)$. -/
def mehlerAngleFirst (θ α : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sin (θ / 2) * Real.sin α)

/-- Definitional unfolding of `Polynomial.mehlerAngleFirst`. -/
lemma mehlerAngleFirst_def (θ α : ℝ) :
    mehlerAngleFirst θ α = 2 * Real.arcsin (Real.sin (θ / 2) * Real.sin α) := rfl

@[simp, grind =] theorem mehlerAngleFirst_zero_right (θ : ℝ) : mehlerAngleFirst θ 0 = 0 := by
  simp [mehlerAngleFirst_def]

@[simp, grind =] theorem mehlerAngleFirst_pi_div_two {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π) :
    mehlerAngleFirst θ (π / 2) = θ := by
  rw [mehlerAngleFirst_def, Real.sin_pi_div_two, mul_one,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]; ring

@[fun_prop] theorem continuous_mehlerAngleFirst (θ : ℝ) : Continuous (mehlerAngleFirst θ) := by
  have heq : mehlerAngleFirst θ = fun α ↦ 2 * Real.arcsin (Real.sin (θ / 2) * Real.sin α) := by
    ext α; exact mehlerAngleFirst_def θ α
  rw [heq]; fun_prop

private lemma abs_sin_mul_sin_le_one (θ α : ℝ) : |Real.sin (θ / 2) * Real.sin α| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one _)

/-- Exact sine of the half-angle `mehlerAngleFirst θ α / 2`. -/
@[simp, grind =] theorem sin_mehlerAngleFirst_div_two (θ α : ℝ) :
    Real.sin (mehlerAngleFirst θ α / 2) = Real.sin (θ / 2) * Real.sin α := by
  rw [mehlerAngleFirst_def, mul_div_cancel_left₀ _ two_ne_zero]
  exact Real.sin_arcsin' (abs_le.mp (abs_sin_mul_sin_le_one θ α))

/-- Exact cosine of the half-angle `mehlerAngleFirst θ α / 2`. -/
theorem cos_mehlerAngleFirst_div_two (θ α : ℝ) :
    Real.cos (mehlerAngleFirst θ α / 2) =
      Real.sqrt (1 - (Real.sin (θ / 2) * Real.sin α) ^ 2) := by
  rw [mehlerAngleFirst_def, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arcsin]

/-- Cosine of `mehlerAngleFirst θ α`:
$\cos(\phi_\theta(\alpha)) = 1 - 2 \sin^2(\theta/2)\sin^2\alpha$. -/
theorem cos_mehlerAngleFirst (θ α : ℝ) :
    Real.cos (mehlerAngleFirst θ α) = 1 - 2 * Real.sin (θ / 2) ^ 2 * Real.sin α ^ 2 := by
  rw [show mehlerAngleFirst θ α = 2 * (mehlerAngleFirst θ α / 2) by ring, Real.cos_two_mul,
    ← Real.cos_sq_add_sin_sq (mehlerAngleFirst θ α / 2), sin_mehlerAngleFirst_div_two]; ring

private lemma cos_mehlerAngleFirst_div_two_ge {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) (α : ℝ) :
    Real.cos (θ / 2) ≤ Real.cos (mehlerAngleFirst θ α / 2) := by
  rw [cos_mehlerAngleFirst_div_two,
    ← Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
  refine Real.sqrt_le_sqrt ?_
  have hsq : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hsq, mul_pow]; nlinarith [sq_nonneg (Real.sin (θ / 2)), Real.sin_sq_le_one α]

private lemma cos_mehlerAngleFirst_div_two_pos {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) (α : ℝ) :
    0 < Real.cos (mehlerAngleFirst θ α / 2) :=
  lt_of_lt_of_le (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    (cos_mehlerAngleFirst_div_two_ge hθ0 hθpi α)

private lemma hasDerivAt_mehlerAngleFirst {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) (α : ℝ) :
    HasDerivAt (mehlerAngleFirst θ)
      (2 * Real.sin (θ / 2) * Real.cos α / Real.cos (mehlerAngleFirst θ α / 2)) α := by
  have hsin_lt : Real.sin (θ / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have habs : |Real.sin (θ / 2) * Real.sin α| < 1 := by
    rw [abs_mul, abs_of_pos hsin_pos]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hsin_pos.le (Real.abs_sin_le_one α)) hsin_lt
  refine (((Real.hasDerivAt_arcsin
    (fun h ↦ by have : |(-1 : ℝ)| < 1 := h ▸ habs; norm_num at this)
    (fun h ↦ by have : |(1 : ℝ)| < 1 := h ▸ habs; norm_num at this)).comp α
    ((Real.hasDerivAt_sin α).const_mul _)).const_mul 2).congr_deriv ?_
  rw [cos_mehlerAngleFirst_div_two]; ring

/-- **Mehler's First Integral Representation (angular form)**: for every `k : ℕ` and
`θ ∈ (0, π)`,
$P_k(\cos\theta) = \frac{2}{\pi} \int_0^{\pi/2}
\frac{\cos((k + 1/2)\,\phi_\theta(\alpha))}{\cos(\phi_\theta(\alpha)/2)}\,d\alpha$. -/
theorem legendre_cos_eq_integral_mehlerAngleFirst (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) :
    (legendre k).eval (Real.cos θ) =
      (2 / Real.pi) *
        ∫ α in (0 : ℝ)..(Real.pi / 2),
          Real.cos (((k : ℝ) + 1 / 2) * mehlerAngleFirst θ α) /
            Real.cos (mehlerAngleFirst θ α / 2) := by
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine legendre_cos_eq_integral_of_series (inv_pos.mpr hcos_pos)
    (fun n α ↦ Real.cos (((n : ℝ) + 1 / 2) * mehlerAngleFirst θ α) /
      Real.cos (mehlerAngleFirst θ α / 2))
    (fun n ↦ (by fun_prop : Continuous fun α : ℝ ↦ _).div (by fun_prop) fun α ↦
      (cos_mehlerAngleFirst_div_two_pos hθ0 hθpi α).ne')
    (fun n α ↦ by
      rw [abs_div, abs_of_pos (cos_mehlerAngleFirst_div_two_pos hθ0 hθpi α)]
      exact (div_le_div₀ zero_le_one (Real.abs_cos_le_one _) hcos_pos
        (cos_mehlerAngleFirst_div_two_ge hθ0 hθpi α)).trans_eq (one_div _))
    (fun r hr ↦ ?_) k
  have hden_pos := one_sub_two_mul_cos_add_sq_pos hr θ
  have htsum_pt (α : ℝ) :
      ∑' n : ℕ, r ^ n * (Real.cos (((n : ℝ) + 1 / 2) * mehlerAngleFirst θ α) /
          Real.cos (mehlerAngleFirst θ α / 2)) =
        (1 - r) / (1 - 2 * r * Real.cos (mehlerAngleFirst θ α) + r ^ 2) := by
    have hs := (((hasSum_pow_mul_cos_sin_half r (mehlerAngleFirst θ α) hr).1).div_const
      (Real.cos (mehlerAngleFirst θ α / 2))).congr_fun fun n ↦ (mul_div_assoc _ _ _).symm
    rw [hs.tsum_eq]
    field_simp [(cos_mehlerAngleFirst_div_two_pos hθ0 hθpi α).ne',
      (one_sub_two_mul_cos_add_sq_pos hr (mehlerAngleFirst θ α)).ne']
  have hden_eq (α : ℝ) : 1 - 2 * r * Real.cos (mehlerAngleFirst θ α) + r ^ 2 =
      (1 - r) ^ 2 * Real.cos α ^ 2 +
        (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2)) ^ 2 * Real.sin α ^ 2 := by
    rw [Real.sq_sqrt hden_pos.le, cos_mehlerAngleFirst, cos_eq_one_sub_two_sin_sq_half θ]
    linear_combination (1 - r) ^ 2 * (Real.cos_sq_add_sin_sq α).symm
  simp_rw [htsum_pt, hden_eq]
  rw [integral_div_sq_cos_add_sq_sin (by linarith [abs_lt.mp hr]) (Real.sqrt_pos.mpr hden_pos)]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hden_pos).ne']

/-- **Mehler's First Integral Representation**: for every `k : ℕ` and `θ ∈ (0, π)`,
$P_k(\cos\theta) = \frac{2}{\pi} \int_0^\theta
\frac{\cos((k + 1/2) t)}{\sqrt{2(\cos t - \cos\theta)}}\,dt$. -/
theorem legendre_cos_eq_integral_first (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    (legendre k).eval (Real.cos θ) =
      (2 / Real.pi) *
        ∫ t in (0 : ℝ)..θ,
          Real.cos (((k : ℝ) + 1 / 2) * t) / Real.sqrt (2 * (Real.cos t - Real.cos θ)) := by
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [legendre_cos_eq_integral_mehlerAngleFirst k hθ0 hθpi]
  have hint := integral_Ioo_pi_div_two_eq_of_deriv_pos
    (continuous_mehlerAngleFirst θ).continuousOn
    (fun α _ ↦ (hasDerivAt_mehlerAngleFirst hθ0 hθpi α).hasDerivWithinAt)
    (fun α hα ↦ div_pos (mul_pos (by positivity) (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩)) (cos_mehlerAngleFirst_div_two_pos hθ0 hθpi α))
    (g := fun t ↦ Real.cos (((k : ℝ) + 1 / 2) * t) / Real.sqrt (2 * (Real.cos t - Real.cos θ)))
    (h := fun α ↦ Real.cos (((k : ℝ) + 1 / 2) * mehlerAngleFirst θ α) /
      Real.cos (mehlerAngleFirst θ α / 2)) fun α hα ↦ by
      have hcosα := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
      have hcos_half := cos_mehlerAngleFirst_div_two_pos hθ0 hθpi α
      have hrad : 2 * (Real.cos (mehlerAngleFirst θ α) - Real.cos θ) =
          (2 * Real.sin (θ / 2) * Real.cos α) ^ 2 := by
        rw [cos_mehlerAngleFirst, cos_eq_one_sub_two_sin_sq_half θ]
        linear_combination -(4 * Real.sin (θ / 2) ^ 2 * Real.sin_sq_add_cos_sq α)
      rw [hrad, Real.sqrt_sq (by positivity)]; field_simp [hsin_pos.ne', hcosα.ne', hcos_half.ne']
  rw [mehlerAngleFirst_zero_right, mehlerAngleFirst_pi_div_two hθ0.le hθpi.le] at hint; rw [hint]

end MehlerFirst

/-! ### Section 3: Mehler's Second Integral Representation -/

section MehlerSecond

/-- Second Mehler angular coordinate on $[0, \pi / 2]$:
$\psi_\theta(\alpha) = 2 \arccos(\cos(\theta / 2) \cos\alpha)$. -/
def mehlerAngleSecond (θ α : ℝ) : ℝ :=
  2 * Real.arccos (Real.cos (θ / 2) * Real.cos α)

/-- Definitional unfolding of `Polynomial.mehlerAngleSecond`. -/
lemma mehlerAngleSecond_def (θ α : ℝ) :
    mehlerAngleSecond θ α = 2 * Real.arccos (Real.cos (θ / 2) * Real.cos α) := rfl

@[simp, grind =] theorem mehlerAngleSecond_zero_right {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π) :
    mehlerAngleSecond θ 0 = θ := by
  rw [mehlerAngleSecond_def, Real.cos_zero, mul_one,
    Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]; ring

@[simp, grind =] theorem mehlerAngleSecond_pi_div_two (θ : ℝ) :
    mehlerAngleSecond θ (π / 2) = π := by
  rw [mehlerAngleSecond_def, Real.cos_pi_div_two, mul_zero, Real.arccos_zero]; ring

@[fun_prop] theorem continuous_mehlerAngleSecond (θ : ℝ) : Continuous (mehlerAngleSecond θ) := by
  have heq : mehlerAngleSecond θ = fun α ↦ 2 * Real.arccos (Real.cos (θ / 2) * Real.cos α) := by
    ext α; exact mehlerAngleSecond_def θ α
  rw [heq]; fun_prop

private lemma abs_cos_mul_cos_le_one (θ α : ℝ) : |Real.cos (θ / 2) * Real.cos α| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one _)

/-- Exact cosine of the half-angle `mehlerAngleSecond θ α / 2`. -/
@[simp, grind =] theorem cos_mehlerAngleSecond_div_two (θ α : ℝ) :
    Real.cos (mehlerAngleSecond θ α / 2) = Real.cos (θ / 2) * Real.cos α := by
  rw [mehlerAngleSecond_def, mul_div_cancel_left₀ _ two_ne_zero]
  have h := abs_le.mp (abs_cos_mul_cos_le_one θ α); exact Real.cos_arccos h.1 h.2

/-- Exact sine of the half-angle `mehlerAngleSecond θ α / 2`. -/
theorem sin_mehlerAngleSecond_div_two (θ α : ℝ) :
    Real.sin (mehlerAngleSecond θ α / 2) =
      Real.sqrt (1 - (Real.cos (θ / 2) * Real.cos α) ^ 2) := by
  rw [mehlerAngleSecond_def, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos]

/-- Cosine of `mehlerAngleSecond θ α`:
$\cos(\psi_\theta(\alpha)) = 2 \cos^2(\theta/2)\cos^2\alpha - 1$. -/
theorem cos_mehlerAngleSecond (θ α : ℝ) :
    Real.cos (mehlerAngleSecond θ α) = 2 * Real.cos (θ / 2) ^ 2 * Real.cos α ^ 2 - 1 := by
  rw [show mehlerAngleSecond θ α = 2 * (mehlerAngleSecond θ α / 2) by ring, Real.cos_two_mul,
    cos_mehlerAngleSecond_div_two]; ring

private lemma sin_mehlerAngleSecond_div_two_ge {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) (α : ℝ) :
    Real.sin (θ / 2) ≤ Real.sin (mehlerAngleSecond θ α / 2) := by
  rw [sin_mehlerAngleSecond_div_two, ← Real.sqrt_sq
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le]
  refine Real.sqrt_le_sqrt ?_
  have hsq : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hsq, mul_pow]; nlinarith [sq_nonneg (Real.cos (θ / 2)), Real.cos_sq_le_one α]

private lemma sin_mehlerAngleSecond_div_two_pos {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) (α : ℝ) :
    0 < Real.sin (mehlerAngleSecond θ α / 2) :=
  lt_of_lt_of_le (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (sin_mehlerAngleSecond_div_two_ge hθ0 hθpi α)

private lemma hasDerivAt_mehlerAngleSecond {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) (α : ℝ) :
    HasDerivAt (mehlerAngleSecond θ)
      (2 * Real.cos (θ / 2) * Real.sin α / Real.sin (mehlerAngleSecond θ α / 2)) α := by
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_lt : Real.cos (θ / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have habs : |Real.cos (θ / 2) * Real.cos α| < 1 := by
    rw [abs_mul, abs_of_pos hcos_pos]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hcos_pos.le (Real.abs_cos_le_one α)) hcos_lt
  have hd_inner : HasDerivAt (fun x : ℝ ↦ Real.cos (θ / 2) * Real.cos x)
      (-(Real.cos (θ / 2) * Real.sin α)) α := by
    simpa [mul_neg] using (Real.hasDerivAt_cos α).const_mul (Real.cos (θ / 2))
  refine (((Real.hasDerivAt_arccos
    (fun h ↦ by have : |(-1 : ℝ)| < 1 := h ▸ habs; norm_num at this)
    (fun h ↦ by have : |(1 : ℝ)| < 1 := h ▸ habs; norm_num at this)).comp α
    hd_inner).const_mul 2).congr_deriv ?_
  rw [sin_mehlerAngleSecond_div_two]; ring

/-- **Mehler's Second Integral Representation (angular form)**: for every `k : ℕ` and
`θ ∈ (0, π)`,
$P_k(\cos\theta) = \frac{2}{\pi} \int_0^{\pi/2}
\frac{\sin((k + 1/2)\,\psi_\theta(\alpha))}{\sin(\psi_\theta(\alpha)/2)}\,d\alpha$. -/
theorem legendre_cos_eq_integral_mehlerAngleSecond (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) :
    (legendre k).eval (Real.cos θ) =
      (2 / Real.pi) *
        ∫ α in (0 : ℝ)..(Real.pi / 2),
          Real.sin (((k : ℝ) + 1 / 2) * mehlerAngleSecond θ α) /
            Real.sin (mehlerAngleSecond θ α / 2) := by
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine legendre_cos_eq_integral_of_series (inv_pos.mpr hsin_pos)
    (fun n α ↦ Real.sin (((n : ℝ) + 1 / 2) * mehlerAngleSecond θ α) /
      Real.sin (mehlerAngleSecond θ α / 2))
    (fun n ↦ (by fun_prop : Continuous fun α : ℝ ↦ _).div (by fun_prop) fun α ↦
      (sin_mehlerAngleSecond_div_two_pos hθ0 hθpi α).ne')
    (fun n α ↦ by
      rw [abs_div, abs_of_pos (sin_mehlerAngleSecond_div_two_pos hθ0 hθpi α)]
      exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hsin_pos
        (sin_mehlerAngleSecond_div_two_ge hθ0 hθpi α)).trans_eq (one_div _))
    (fun r hr ↦ ?_) k
  have hden_pos := one_sub_two_mul_cos_add_sq_pos hr θ
  have htsum_pt (α : ℝ) :
      ∑' n : ℕ, r ^ n * (Real.sin (((n : ℝ) + 1 / 2) * mehlerAngleSecond θ α) /
          Real.sin (mehlerAngleSecond θ α / 2)) =
        (1 + r) / (1 - 2 * r * Real.cos (mehlerAngleSecond θ α) + r ^ 2) := by
    have hs := (((hasSum_pow_mul_cos_sin_half r (mehlerAngleSecond θ α) hr).2).div_const
      (Real.sin (mehlerAngleSecond θ α / 2))).congr_fun fun n ↦ (mul_div_assoc _ _ _).symm
    rw [hs.tsum_eq]
    field_simp [(sin_mehlerAngleSecond_div_two_pos hθ0 hθpi α).ne',
      (one_sub_two_mul_cos_add_sq_pos hr (mehlerAngleSecond θ α)).ne']
  have hden_eq (α : ℝ) : 1 - 2 * r * Real.cos (mehlerAngleSecond θ α) + r ^ 2 =
      (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2)) ^ 2 * Real.cos α ^ 2 +
        (1 + r) ^ 2 * Real.sin α ^ 2 := by
    rw [Real.sq_sqrt hden_pos.le, cos_mehlerAngleSecond, cos_eq_two_cos_sq_half_sub_one θ]
    linear_combination (1 + r) ^ 2 * (Real.cos_sq_add_sin_sq α).symm
  simp_rw [htsum_pt, hden_eq]
  rw [integral_div_sq_cos_add_sq_sin_swap (by linarith [abs_lt.mp hr])
    (Real.sqrt_pos.mpr hden_pos)]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hden_pos).ne']

/-- **Mehler's Second Integral Representation**: for every `k : ℕ` and `θ ∈ (0, π)`,
$P_k(\cos\theta) = \frac{2}{\pi} \int_\theta^\pi
\frac{\sin((k + 1/2) t)}{\sqrt{2(\cos\theta - \cos t)}}\,dt$. -/
theorem legendre_cos_eq_integral_second (k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    (legendre k).eval (Real.cos θ) =
      (2 / Real.pi) *
        ∫ t in θ..Real.pi,
          Real.sin (((k : ℝ) + 1 / 2) * t) / Real.sqrt (2 * (Real.cos θ - Real.cos t)) := by
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [legendre_cos_eq_integral_mehlerAngleSecond k hθ0 hθpi]
  have hint := integral_Ioo_pi_div_two_eq_of_deriv_pos
    (continuous_mehlerAngleSecond θ).continuousOn
    (fun α _ ↦ (hasDerivAt_mehlerAngleSecond hθ0 hθpi α).hasDerivWithinAt)
    (fun α hα ↦ div_pos (mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hα.1
      (by linarith [hα.2, Real.pi_pos]))) (sin_mehlerAngleSecond_div_two_pos hθ0 hθpi α))
    (g := fun t ↦ Real.sin (((k : ℝ) + 1 / 2) * t) / Real.sqrt (2 * (Real.cos θ - Real.cos t)))
    (h := fun α ↦ Real.sin (((k : ℝ) + 1 / 2) * mehlerAngleSecond θ α) /
      Real.sin (mehlerAngleSecond θ α / 2)) fun α hα ↦ by
      have hsinα := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
      have hsin_half := sin_mehlerAngleSecond_div_two_pos hθ0 hθpi α
      have hrad : 2 * (Real.cos θ - Real.cos (mehlerAngleSecond θ α)) =
          (2 * Real.cos (θ / 2) * Real.sin α) ^ 2 := by
        rw [cos_mehlerAngleSecond, cos_eq_two_cos_sq_half_sub_one θ]
        linear_combination -(4 * Real.cos (θ / 2) ^ 2 * Real.sin_sq_add_cos_sq α)
      rw [hrad, Real.sqrt_sq (by positivity)]; field_simp [hcos_pos.ne', hsinα.ne', hsin_half.ne']
  rw [mehlerAngleSecond_zero_right hθ0.le hθpi.le, mehlerAngleSecond_pi_div_two] at hint; rw [hint]

end MehlerSecond

/-! ### Section 4: Fejér's Legendre Sum Positivity and Szegő §9.7(2) Weighted Positivity -/

section FejerSzego

private lemma sum_sin_add_half_mul_sin_half (n : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range (n + 1), Real.sin (((k : ℝ) + 1 / 2) * t)) * Real.sin (t / 2) =
      (Real.sin (((n : ℝ) + 1) * t / 2)) ^ 2 := by
  have hterm (k : ℕ) :
      2 * (Real.sin (((k : ℝ) + 1 / 2) * t) * Real.sin (t / 2)) =
        Real.cos ((k : ℝ) * t) - Real.cos (((k + 1 : ℕ) : ℝ) * t) := by
    have h1 := Real.cos_sub (((k : ℝ) + 1 / 2) * t) (t / 2)
    have h2 := Real.cos_add (((k : ℝ) + 1 / 2) * t) (t / 2)
    rw [show ((k : ℝ) + 1 / 2) * t - t / 2 = (k : ℝ) * t by ring] at h1
    rw [show ((k : ℝ) + 1 / 2) * t + t / 2 = ((k + 1 : ℕ) : ℝ) * t by push_cast; ring] at h2
    linarith
  have hsum : 2 * ((∑ k ∈ Finset.range (n + 1), Real.sin (((k : ℝ) + 1 / 2) * t)) *
      Real.sin (t / 2)) = 2 * (Real.sin (((n : ℝ) + 1) * t / 2)) ^ 2 := by
    rw [Finset.sum_mul, Finset.mul_sum]; simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun k : ℕ ↦ Real.cos ((k : ℝ) * t)) (n + 1)]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Nat.cast_add, Nat.cast_one]
    rw [cos_eq_one_sub_two_sin_sq_half (((n : ℝ) + 1) * t)]; ring
  linarith

/-- **Fejér's Legendre Sum Positivity**: for all `n : ℕ` and `x ∈ [-1, 1]`,
$\sum_{k=0}^n P_k(x) \ge 0$. -/
theorem sum_legendre_nonneg (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ ∑ k ∈ Finset.range (n + 1), (legendre k).eval x := by
  refine nonneg_on_Icc_of_Ioo (by fun_prop : Continuous fun y : ℝ ↦
    ∑ k ∈ Finset.range (n + 1), (legendre k).eval y) (fun y hy ↦ ?_) hx
  let θ := Real.arccos y
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hy.2
  have hθpi : θ < π := Real.arccos_lt_pi.mpr hy.1
  have hy_cos : Real.cos θ = y := Real.cos_arccos hy.1.le hy.2.le
  have hcont_k (k : ℕ) : Continuous fun α : ℝ ↦
      Real.sin (((k : ℝ) + 1 / 2) * mehlerAngleSecond θ α) /
        Real.sin (mehlerAngleSecond θ α / 2) :=
    (by fun_prop : Continuous fun α : ℝ ↦ _).div (by fun_prop) fun α ↦
      (sin_mehlerAngleSecond_div_two_pos hθ0 hθpi α).ne'
  rw [show ∑ k ∈ Finset.range (n + 1), (legendre k).eval y = (2 / π) * ∫ α in (0 : ℝ)..(π / 2),
      (∑ k ∈ Finset.range (n + 1), Real.sin (((k : ℝ) + 1 / 2) * mehlerAngleSecond θ α)) /
        Real.sin (mehlerAngleSecond θ α / 2) by
    simp_rw [← hy_cos, legendre_cos_eq_integral_mehlerAngleSecond _ hθ0 hθpi, ← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum fun k _ ↦ (hcont_k k).intervalIntegrable 0 (π / 2),
      Finset.sum_div]]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun α _ ↦ ?_)
  have hs_pos := sin_mehlerAngleSecond_div_two_pos hθ0 hθpi α
  rw [show (∑ k ∈ Finset.range (n + 1), Real.sin (((k : ℝ) + 1 / 2) * mehlerAngleSecond θ α)) /
        Real.sin (mehlerAngleSecond θ α / 2) =
      (Real.sin (((n : ℝ) + 1) * mehlerAngleSecond θ α / 2) /
        Real.sin (mehlerAngleSecond θ α / 2)) ^ 2 by
    rw [div_pow, ← sum_sin_add_half_mul_sin_half n (mehlerAngleSecond θ α),
      div_eq_div_iff hs_pos.ne' (pow_ne_zero 2 hs_pos.ne')]; ring]
  exact sq_nonneg _

private lemma hasSum_sum_legendre_mul_pow {x r : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (legendre k).eval x) * r ^ n)
      (((1 - r) * Real.sqrt (1 - 2 * r * x + r ^ 2))⁻¹) := by
  have h_leg : HasSum (fun k : ℕ ↦ (legendre k).eval x * r ^ k)
      (Real.sqrt (1 - 2 * r * x + r ^ 2))⁻¹ := by
    have hs := (summable_pow_mul_legendre hr hx).hasSum
    rw [tsum_pow_mul_legendre hr hx] at hs; exact hs.congr_fun fun k ↦ mul_comm _ _
  have h_leg_norm : Summable fun k : ℕ ↦ ‖(legendre k).eval x * r ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact (mul_le_mul_of_nonneg_right (abs_legendre_eval_le_one k hx)
        (by positivity)).trans_eq (one_mul _)) (summable_geometric_of_lt_one (abs_nonneg r) hr)
  have h_geom := hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs])
  have h_geom_norm : Summable fun p : ℕ ↦ ‖(1 : ℝ) * r ^ p‖ := by
    simpa [Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg r) hr
  have hprod := hasSum_cauchy_pow h_leg_norm h_geom_norm h_leg (by simpa using h_geom)
  rw [← mul_inv, mul_comm _ (1 - r)] at hprod
  exact hprod.congr_fun fun n ↦ by simp only [mul_one]

private lemma hasSum_chebyshevU_sq_mul_pow {θ r : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) (hr : |r| < 1) :
    HasSum (fun m : ℕ ↦ (Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (θ / 2)) ^ 2 * r ^ m)
      ((1 + r) / ((1 - r) * (1 - 2 * r * Real.cos θ + r ^ 2))) := by
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
  have h1c_pos : 0 < 1 - Real.cos θ := by linarith
  have hden_pos := one_sub_two_mul_cos_add_sq_pos hr θ
  have h1r_ne : 1 - r ≠ 0 := by linarith [abs_lt.mp hr]
  have hu_sq (m : ℕ) : (Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (θ / 2)) ^ 2 =
      (1 - Real.cos (((m : ℝ) + 1) * θ)) / (1 - Real.cos θ) := by
    rw [PaperLib.Polynomial.Chebyshev.U_real_cos_eq_div hsin_pos.ne' m, div_pow,
      cos_eq_one_sub_two_sin_sq_half θ,
      cos_eq_one_sub_two_sin_sq_half (((m : ℝ) + 1) * θ),
      show ((m : ℝ) + 1) * θ / 2 = ((m : ℝ) + 1) * (θ / 2) by ring]
    field_simp [hsin_pos.ne']; ring
  have hcos_sum : HasSum (fun m : ℕ ↦ Real.cos (((m : ℝ) + 1) * θ) * r ^ m)
      ((Real.cos θ - r) / (1 - 2 * r * Real.cos θ + r ^ 2)) := by
    have hdiff := ((hasSum_pow_mul_cos_sin_half r θ hr).1.mul_left (Real.cos (θ / 2))).sub
      ((hasSum_pow_mul_cos_sin_half r θ hr).2.mul_left (Real.sin (θ / 2)))
    have hct : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      rw [cos_eq_two_cos_sq_half_sub_one θ]; linear_combination Real.sin_sq_add_cos_sq (θ / 2)
    have hnum_eq : Real.cos (θ / 2) * ((1 - r) * Real.cos (θ / 2)) -
        Real.sin (θ / 2) * ((1 + r) * Real.sin (θ / 2)) = Real.cos θ - r := by
      rw [hct]; linear_combination -r * Real.cos_sq_add_sin_sq (θ / 2)
    have hlim_eq :
        Real.cos (θ / 2) * ((1 - r) * Real.cos (θ / 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) -
            Real.sin (θ / 2) * ((1 + r) * Real.sin (θ / 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) =
          (Real.cos θ - r) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, hnum_eq]
    rw [hlim_eq] at hdiff; refine hdiff.congr_fun fun m ↦ ?_
    have hca : Real.cos (((m : ℝ) + 1) * θ) =
        Real.cos (((m : ℝ) + 1 / 2) * θ) * Real.cos (θ / 2) -
          Real.sin (((m : ℝ) + 1 / 2) * θ) * Real.sin (θ / 2) := by
      rw [← Real.cos_add]; congr 1; ring
    rw [hca]; ring
  have hgeom : HasSum (fun m : ℕ ↦ r ^ m) (1 - r)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs])
  have hsub := (hgeom.sub hcos_sum).div_const (1 - Real.cos θ)
  have hd : (1 - r) * (1 - 2 * r * Real.cos θ + r ^ 2) * (1 - Real.cos θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1r_ne hden_pos.ne') h1c_pos.ne'
  have hrhs : ((1 - r)⁻¹ - (Real.cos θ - r) / (1 - 2 * r * Real.cos θ + r ^ 2)) /
      (1 - Real.cos θ) = (1 + r) / ((1 - r) * (1 - 2 * r * Real.cos θ + r ^ 2)) := by
    rw [inv_eq_one_div, div_sub_div _ _ h1r_ne hden_pos.ne', div_div,
      div_eq_div_iff hd (mul_ne_zero h1r_ne hden_pos.ne')]; ring
  rw [hrhs] at hsub; exact hsub.congr_fun fun m ↦ by rw [hu_sq m]; ring

private lemma hasSum_choose_add_two_mul_pow {r : ℝ} (hr : |r| < 1) :
    HasSum (fun p : ℕ ↦ ((p + 2).choose 2 : ℝ) * r ^ p) (((1 - r) ^ 3)⁻¹) := by
  have hball : r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr hr
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero 3).hasSum hball
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
  rw [show 1 / (1 - r) ^ (3 : ℝ) = ((1 - r) ^ 3)⁻¹ by
    rw [one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at hs
  exact hs.congr_fun fun p ↦ by
    rw [show (3 : ℝ) + (p : ℝ) - 1 = ((p + 2 : ℕ) : ℝ) by push_cast; ring,
      Ring.choose_natCast, Nat.choose_symm_add]

private lemma hasSum_two_mul_add_one_mul_legendre_mul_pow {x r : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hr : |r| < 1) :
    HasSum (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * (legendre k).eval x * r ^ k)
      ((1 - r ^ 2) / (Real.sqrt (1 - 2 * r * x + r ^ 2)) ^ 3) := by
  let ρ : ℝ := (|r| + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hu_sum : Summable fun k : ℕ ↦ (k : ℝ) * ρ ^ (k - 1) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      summable_linear_mul_pow 1 1 hρ0.le hρ1
  have hd_ser : HasDerivAt (fun s : ℝ ↦ ∑' k : ℕ, s ^ k * (legendre k).eval x)
      (∑' k : ℕ, (k : ℝ) * r ^ (k - 1) * (legendre k).eval x) r :=
    (hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) ρ) (y₀ := 0)
      (g := fun k s ↦ s ^ k * (legendre k).eval x)
      (g' := fun k s ↦ (k : ℝ) * s ^ (k - 1) * (legendre k).eval x)
      hu_sum Metric.isOpen_ball (convex_ball (0 : ℝ) ρ).isPreconnected
      (fun k s _ ↦ (hasDerivAt_pow k s).mul_const _)
      (fun k s hs ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg s) hs.le (k - 1)) (Nat.cast_nonneg k))
          (abs_legendre_eval_le_one k hx) (abs_nonneg _) (by positivity)).trans_eq (mul_one _))
      (Metric.mem_ball_self hρ0) (summable_pow_mul_legendre (by simp) hx)
      (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; dsimp [ρ]; linarith))
  have hden_pos := one_sub_two_mul_add_sq_pos hr hx
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * r * x + r ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (1 - 2 * s * x + s ^ 2))⁻¹)
      ((x - r) / (Real.sqrt (1 - 2 * r * x + r ^ 2)) ^ 3) r := by
    have hq : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * x + s ^ 2) (2 * (r - x)) r :=
      (((hasDerivAt_const r (1 : ℝ)).sub (((hasDerivAt_id r).const_mul 2).mul_const x)).add
        (hasDerivAt_pow 2 r)).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring)
    refine ((hq.sqrt hden_pos.ne').inv hsqrt_pos.ne').congr_deriv ?_
    have hsq := Real.sq_sqrt hden_pos.le; field_simp [hsqrt_pos.ne']; ring
  have hev_eq : (fun s : ℝ ↦ ∑' k : ℕ, s ^ k * (legendre k).eval x) =ᶠ[𝓝 r]
      fun s : ℝ ↦ (Real.sqrt (1 - 2 * s * x + s ^ 2))⁻¹ :=
    Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : ℝ)) (ε := 1)).mem_nhds
      (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hr)) fun s hs ↦
      tsum_pow_mul_legendre (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hs) hx
  have hsum_d : HasSum (fun k : ℕ ↦ (k : ℝ) * r ^ (k - 1) * (legendre k).eval x)
      ((x - r) / (Real.sqrt (1 - 2 * r * x + r ^ 2)) ^ 3) := by
    rw [← (hd_ser.congr_of_eventuallyEq hev_eq.symm).unique hd_rhs]
    refine (Summable.of_norm_bounded hu_sum fun k ↦ ?_).hasSum
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg r) (by dsimp [ρ]; linarith) (k - 1)) (Nat.cast_nonneg k))
      (abs_legendre_eval_le_one k hx) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hsum_2k : HasSum (fun k : ℕ ↦ 2 * (k : ℝ) * (legendre k).eval x * r ^ k)
      (2 * r * ((x - r) / (Real.sqrt (1 - 2 * r * x + r ^ 2)) ^ 3)) :=
    (hsum_d.mul_left (2 * r)).congr_fun fun k ↦ by
      cases k with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]; ring
  have hsum_0 : HasSum (fun k : ℕ ↦ (legendre k).eval x * r ^ k)
      ((Real.sqrt (1 - 2 * r * x + r ^ 2))⁻¹) := by
    have hs := (summable_pow_mul_legendre hr hx).hasSum
    rw [tsum_pow_mul_legendre hr hx] at hs; exact hs.congr_fun fun k ↦ mul_comm _ _
  have hsum_tot := hsum_2k.add hsum_0
  rw [show 2 * r * ((x - r) / (Real.sqrt (1 - 2 * r * x + r ^ 2)) ^ 3) +
      (Real.sqrt (1 - 2 * r * x + r ^ 2))⁻¹ =
      (1 - r ^ 2) / (Real.sqrt (1 - 2 * r * x + r ^ 2)) ^ 3 by
    rw [eq_div_iff (pow_ne_zero 3 hsqrt_pos.ne'), add_mul, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 3 hsqrt_pos.ne'),
      show (Real.sqrt (1 - 2 * r * x + r ^ 2))⁻¹ * (Real.sqrt (1 - 2 * r * x + r ^ 2)) ^ 3 =
        Real.sqrt (1 - 2 * r * x + r ^ 2) ^ 2 by
          rw [pow_succ' _ 2, inv_mul_cancel_left₀ hsqrt_pos.ne'], Real.sq_sqrt hden_pos.le]; ring]
    at hsum_tot
  exact hsum_tot.congr_fun fun k ↦ by ring

private lemma hasSum_szego_lhs {x r : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hr : |r| < 1) :
    HasSum (fun p ↦ (∑ k ∈ Finset.range (p + 1),
        (((p - k + 2).choose 2 : ℝ) * (2 * (k : ℝ) + 1)) * (legendre k).eval x) * r ^ p)
      ((1 - r ^ 2) / ((1 - r) ^ 3 * (Real.sqrt (1 - 2 * r * x + r ^ 2)) ^ 3)) := by
  have h1_norm : Summable fun k : ℕ ↦ ‖(2 * (k : ℝ) + 1) * (legendre k).eval x * r ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k + 1),
        abs_pow]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (abs_legendre_eval_le_one k hx)
        (by positivity)).trans_eq (mul_one _)) (by positivity))
      (summable_linear_mul_pow 2 1 (abs_nonneg r) hr)
  have h2_norm : Summable fun p : ℕ ↦ ‖((p + 2).choose 2 : ℝ) * r ^ p‖ :=
    (hasSum_choose_add_two_mul_pow (r := |r|) (by rwa [abs_abs])).summable.congr fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact congrArg (· * |r| ^ p) (abs_of_nonneg (Nat.cast_nonneg _)).symm
  have hprod := hasSum_cauchy_pow h1_norm h2_norm
    (hasSum_two_mul_add_one_mul_legendre_mul_pow hx hr) (hasSum_choose_add_two_mul_pow hr)
  rw [div_eq_mul_inv (1 - r ^ 2), mul_assoc, ← mul_inv, mul_comm ((Real.sqrt _) ^ 3),
    ← div_eq_mul_inv] at hprod
  exact hprod.congr_fun fun p ↦ by congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasSum_szego_rhs {θ r : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) (hr : |r| < 1) :
    HasSum (fun p ↦ (∑ n ∈ Finset.range (p + 1),
        (∑ k ∈ Finset.range (n + 1), (legendre k).eval (Real.cos θ)) *
          (Chebyshev.U ℝ ((p - n : ℕ) : ℤ)).eval (Real.cos (θ / 2)) ^ 2) * r ^ p)
      ((1 - r ^ 2) / ((1 - r) ^ 3 * (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2)) ^ 3)) := by
  have hx : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1r_pos : 0 < 1 - r := by linarith [abs_lt.mp hr]
  have hden_pos := one_sub_two_mul_cos_add_sq_pos hr θ
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2) := Real.sqrt_pos.mpr hden_pos
  have h1_norm : Summable fun n : ℕ ↦
      ‖(∑ k ∈ Finset.range (n + 1), (legendre k).eval (Real.cos θ)) * r ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hbd : |∑ k ∈ Finset.range (n + 1), (legendre k).eval (Real.cos θ)| ≤
          1 * (n : ℝ) + 1 := (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun k _ ↦ abs_legendre_eval_le_one k hx).trans_eq (by simp)
      exact mul_le_mul_of_nonneg_right hbd (by positivity))
      (summable_linear_mul_pow 1 1 (abs_nonneg r) hr)
  have h2_norm : Summable fun m : ℕ ↦
      ‖(Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (θ / 2)) ^ 2 * r ^ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow,
        PaperLib.Polynomial.Chebyshev.U_real_cos_eq_div hsin_pos.ne' m, div_pow]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)) (by positivity))
      ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left (1 / Real.sin (θ / 2) ^ 2))
  have hprod := hasSum_cauchy_pow h1_norm h2_norm (hasSum_sum_legendre_mul_pow hx hr)
    (hasSum_chebyshevU_sq_mul_pow hθ0 hθpi hr)
  rwa [show ((1 - r) * Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2))⁻¹ *
        ((1 + r) / ((1 - r) * (1 - 2 * r * Real.cos θ + r ^ 2))) =
      (1 - r ^ 2) / ((1 - r) ^ 3 * (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2)) ^ 3) by
    rw [inv_eq_one_div, div_mul_div_comm, one_mul,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h1r_pos.ne' hsqrt_pos.ne')
        (mul_ne_zero h1r_pos.ne' hden_pos.ne'))
        (mul_ne_zero (pow_ne_zero 3 h1r_pos.ne') (pow_ne_zero 3 hsqrt_pos.ne')),
      show (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2)) ^ 3 =
        (Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2)) ^ 2 *
          Real.sqrt (1 - 2 * r * Real.cos θ + r ^ 2) by ring, Real.sq_sqrt hden_pos.le]; ring]
    at hprod

/-- Szegő's §9.7(2) exact algebraic identity on $(0, \pi)$:
$\sum_{k=0}^j \binom{j - k + 2}{2} (2k + 1) P_k(\cos\theta)
= \sum_{n=0}^j \left(\sum_{k=0}^n P_k(\cos\theta)\right) U_{j-n}(\cos(\theta/2))^2$. -/
theorem sum_choose_add_two_mul_legendre_eq_sum_chebyshevU_sq (j : ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ∑ k ∈ Finset.range (j + 1),
        (((j - k + 2).choose 2 : ℝ) * (2 * (k : ℝ) + 1)) * (legendre k).eval (Real.cos θ) =
      ∑ n ∈ Finset.range (j + 1),
        (∑ k ∈ Finset.range (n + 1), (legendre k).eval (Real.cos θ)) *
          (Chebyshev.U ℝ ((j - n : ℕ) : ℤ)).eval (Real.cos (θ / 2)) ^ 2 :=
  eq_of_hasSum_of_lt zero_lt_one
    (fun _ hr ↦ hasSum_szego_lhs ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ hr)
    (fun _ hr ↦ hasSum_szego_rhs hθ0 hθpi hr) (fun _ _ ↦ rfl) j

/-- **Szegő §9.7(2) 1D Weighted Positivity**: for all `j : ℕ` and `x ∈ [-1, 1]`,
$\sum_{k=0}^j \binom{j - k + 2}{2} (2k + 1) P_k(x) \ge 0$. -/
theorem sum_choose_add_two_mul_legendre_nonneg (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ ∑ k ∈ Finset.range (j + 1),
      (((j - k + 2).choose 2 : ℝ) * (2 * (k : ℝ) + 1)) * (legendre k).eval x := by
  refine nonneg_on_Icc_of_Ioo (by fun_prop : Continuous fun y : ℝ ↦
    ∑ k ∈ Finset.range (j + 1),
      (((j - k + 2).choose 2 : ℝ) * (2 * (k : ℝ) + 1)) * (legendre k).eval y)
    (fun y hy ↦ ?_) hx
  let θ := Real.arccos y
  rw [← Real.cos_arccos hy.1.le hy.2.le, sum_choose_add_two_mul_legendre_eq_sum_chebyshevU_sq j
    (Real.arccos_pos.mpr hy.2) (Real.arccos_lt_pi.mpr hy.1)]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg
    (sum_legendre_nonneg n ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩) (sq_nonneg _)

end FejerSzego

/-! ### Section 5: 2D Filtered Legendre Kernel Positivity and Witnesses -/

section FilteredLegendreKernel

/-- Two-variable filtered Legendre kernel on `[0, 1] × [0, 1]`:
$K_j(q, v) = \sum_{k=0}^j \binom{j - k + 2}{2} \varphi_k(q) \varphi_k(v)$,
where $\varphi_k(x) = \sqrt{2k + 1}\,P_k(2x - 1)$ is `Polynomial.shiftedLegendreOrthonormal`. -/
def filteredLegendreKernel (j : ℕ) (q v : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1),
    ((j - k + 2).choose 2 : ℝ) * shiftedLegendreOrthonormal k q *
      shiftedLegendreOrthonormal k v

/-- Definitional unfolding of `Polynomial.filteredLegendreKernel`. -/
lemma filteredLegendreKernel_def (j : ℕ) (q v : ℝ) :
    filteredLegendreKernel j q v =
      ∑ k ∈ Finset.range (j + 1),
        ((j - k + 2).choose 2 : ℝ) * shiftedLegendreOrthonormal k q *
          shiftedLegendreOrthonormal k v := rfl

@[simp, grind =] theorem filteredLegendreKernel_zero (q v : ℝ) :
    filteredLegendreKernel 0 q v = 1 := by simp [filteredLegendreKernel_def]

/-- Symmetry of `Polynomial.filteredLegendreKernel` in its two spatial variables. -/
theorem filteredLegendreKernel_comm (j : ℕ) (q v : ℝ) :
    filteredLegendreKernel j q v = filteredLegendreKernel j v q := by
  simp only [filteredLegendreKernel_def]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Joint continuity of `Polynomial.filteredLegendreKernel j` on `ℝ × ℝ`. -/
theorem continuous_filteredLegendreKernel (j : ℕ) :
    Continuous (Function.uncurry (filteredLegendreKernel j)) := by
  have heq : Function.uncurry (filteredLegendreKernel j) = fun p : ℝ × ℝ ↦
      ∑ k ∈ Finset.range (j + 1), ((j - k + 2).choose 2 : ℝ) *
        shiftedLegendreOrthonormal k p.1 * shiftedLegendreOrthonormal k p.2 := by
    ext p; exact filteredLegendreKernel_def j p.1 p.2
  rw [heq]; fun_prop

@[fun_prop] theorem continuous_filteredLegendreKernel_right (j : ℕ) (q : ℝ) :
    Continuous (filteredLegendreKernel j q) :=
  (continuous_filteredLegendreKernel j).comp (continuous_const.prodMk continuous_id)

@[fun_prop] theorem continuous_filteredLegendreKernel_left (j : ℕ) (v : ℝ) :
    Continuous (fun q ↦ filteredLegendreKernel j q v) :=
  (continuous_filteredLegendreKernel j).comp (continuous_id.prodMk continuous_const)

/-- Exact `[0, 1]` mass of `Polynomial.filteredLegendreKernel`:
$\int_0^1 K_j(q, v)\,dv = \binom{j + 2}{2}$. -/
theorem integral_filteredLegendreKernel (j : ℕ) (q : ℝ) :
    ∫ v in (0 : ℝ)..1, filteredLegendreKernel j q v = ((j + 2).choose 2 : ℝ) := by
  have hfun : (fun v ↦ filteredLegendreKernel j q v) = fun v ↦ ∑ k ∈ Finset.range (j + 1),
      (((j - k + 2).choose 2 : ℝ) * shiftedLegendreOrthonormal k q) *
        (shiftedLegendreOrthonormal k v * shiftedLegendreOrthonormal 0 v) := by
    ext v; rw [filteredLegendreKernel_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [shiftedLegendreOrthonormal_zero, mul_one, mul_assoc]
  rw [hfun, intervalIntegral.integral_finsetSum fun k _ ↦
    (by fun_prop : Continuous fun v ↦ _).intervalIntegrable 0 1]
  simp_rw [intervalIntegral.integral_const_mul, integral_shiftedLegendreOrthonormal_mul]
  rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ by simp [hk0])
    (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0)]
  simp

private lemma legendre_cos_mul_cos_eq_integral_sphericalCos (k : ℕ) {φ φ' : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) π) (hφ' : φ' ∈ Set.Icc (0 : ℝ) π) :
    (legendre k).eval (Real.cos φ) * (legendre k).eval (Real.cos φ') =
      (1 / (2 * π)) *
        ∫ θ in (0 : ℝ)..(2 * π), (legendre k).eval (SphericalHarmonic.sphericalCos θ φ 0 φ') := by
  have hfour := SphericalHarmonic.fourier_legendre_sphericalCos k 0 hφ hφ'
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    SphericalHarmonic.sphericalHarmonic_zero_right, Complex.star_def, Complex.conj_ofReal] at hfour
  have hsqrt := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) / (4 * π))
  have hmul : ((4 * π / (2 * (k : ℝ) + 1) : ℝ) : ℂ) *
      (((Real.sqrt ((2 * (k : ℝ) + 1) / (4 * π)) * (legendre k).eval (Real.cos φ) : ℝ) : ℂ) *
        ((Real.sqrt ((2 * (k : ℝ) + 1) / (4 * π)) *
          (legendre k).eval (Real.cos φ') : ℝ) : ℂ)) =
      (((legendre k).eval (Real.cos φ) * (legendre k).eval (Real.cos φ') : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
    rw [show 4 * π / (2 * (k : ℝ) + 1) * (Real.sqrt _ * _ * (Real.sqrt _ * _)) =
        (4 * π / (2 * (k : ℝ) + 1)) * (Real.sqrt ((2 * (k : ℝ) + 1) / (4 * π)) *
          Real.sqrt ((2 * (k : ℝ) + 1) / (4 * π))) *
          ((legendre k).eval (Real.cos φ) * (legendre k).eval (Real.cos φ')) by ring, hsqrt]
    field_simp [(by positivity : 2 * (k : ℝ) + 1 ≠ 0), (by positivity : 4 * π ≠ 0)]
  rw [hmul, intervalIntegral.integral_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul] at hfour
  exact (Complex.ofReal_injective hfour).symm

/-- **2D Filtered Legendre Kernel Positivity**: for all `j : ℕ` and `q, v ∈ [0, 1]`,
$K_j(q, v) \ge 0$. -/
theorem filteredLegendreKernel_nonneg (j : ℕ) {q v : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ filteredLegendreKernel j q v := by
  let φ := Real.arccos (2 * q - 1); let φ' := Real.arccos (2 * v - 1)
  have hφ : φ ∈ Set.Icc (0 : ℝ) π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hφ' : φ' ∈ Set.Icc (0 : ℝ) π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_q : Real.cos φ = 2 * q - 1 := Real.cos_arccos (by linarith [hq.1]) (by linarith [hq.2])
  have hcos_v : Real.cos φ' = 2 * v - 1 := Real.cos_arccos (by linarith [hv.1]) (by linarith [hv.2])
  have hterm (k : ℕ) : ((j - k + 2).choose 2 : ℝ) * shiftedLegendreOrthonormal k q *
        shiftedLegendreOrthonormal k v = (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π),
          (((j - k + 2).choose 2 : ℝ) * (2 * (k : ℝ) + 1)) *
            (legendre k).eval (SphericalHarmonic.sphericalCos θ φ 0 φ') := by
    have hprod : shiftedLegendreOrthonormal k q * shiftedLegendreOrthonormal k v =
        (2 * (k : ℝ) + 1) * ((legendre k).eval (Real.cos φ) * (legendre k).eval (Real.cos φ')) := by
      rw [shiftedLegendreOrthonormal_apply, shiftedLegendreOrthonormal_apply, ← hcos_q, ← hcos_v,
        show Real.sqrt _ * _ * (Real.sqrt _ * _) = (Real.sqrt (2 * (k : ℝ) + 1) *
          Real.sqrt (2 * (k : ℝ) + 1)) * ((legendre k).eval (Real.cos φ) *
            (legendre k).eval (Real.cos φ')) by ring, Real.mul_self_sqrt (by positivity)]
    rw [mul_assoc, hprod, legendre_cos_mul_cos_eq_integral_sphericalCos k hφ hφ',
      intervalIntegral.integral_const_mul]; ring
  have hcont (k : ℕ) : Continuous fun θ : ℝ ↦ (((j - k + 2).choose 2 : ℝ) *
      (2 * (k : ℝ) + 1)) * (legendre k).eval (SphericalHarmonic.sphericalCos θ φ 0 φ') := by
    have hsc : Continuous fun θ : ℝ ↦ SphericalHarmonic.sphericalCos θ φ 0 φ' := by
      simp_rw [SphericalHarmonic.sphericalCos_def]; fun_prop
    exact continuous_const.mul ((legendre k).continuous.comp hsc)
  rw [filteredLegendreKernel_def]; simp_rw [hterm]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ ↦
    (hcont k).intervalIntegrable 0 (2 * π)]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦
    sum_choose_add_two_mul_legendre_nonneg j (SphericalHarmonic.sphericalCos_mem_Icc θ φ 0 φ'))

/-- Concrete base-case and boundary zero-attainment witnesses for
`Polynomial.filteredLegendreKernel`. -/
theorem filteredLegendreKernel_zero_witness :
    filteredLegendreKernel 0 (1 / 2) (1 / 2) = 1 ∧
    filteredLegendreKernel 1 0 1 = 0 ∧
    filteredLegendreKernel 1 0 (1 / 2) = 3 := by
  refine ⟨by simp, ?_, ?_⟩
  · simp only [filteredLegendreKernel_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero,
      shiftedLegendreOrthonormal_eval_zero, shiftedLegendreOrthonormal_one]; norm_num
  · simp only [filteredLegendreKernel_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero,
      shiftedLegendreOrthonormal_apply, legendre_zero, legendre_one, eval_one, eval_X]; norm_num

/-- Sharpness witness for Fejér's Legendre sum positivity: outside $[-1, 1]$, partial sums of
Legendre polynomials can be strictly negative (already for $n = 1$ at $x = -2$, where
$P_0(-2) + P_1(-2) = -1 < 0$). -/
theorem not_sum_legendre_nonneg_outside :
    ∃ n : ℕ, ∃ x ∉ Set.Icc (-1 : ℝ) 1,
      ¬ (0 ≤ ∑ k ∈ Finset.range (n + 1), (legendre k).eval x) := by
  refine ⟨1, -2, by simp, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, legendre_zero, legendre_one, eval_one, eval_X]
  norm_num

end FilteredLegendreKernel

end Polynomial
