/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Quarter-Integer Catalan Integrals and the Barnes G Ratio

This module establishes the classical definite logarithmic trigonometric and Gamma integrals on
$[0, \pi / 4]$ and $[1 / 4, 3 / 4]$ in terms of Catalan's constant
$K = \mathrm{Im}\,\mathrm{Li}_2(i)$, together with the exact logarithmic Barnes $G$-function ratio
$\log\bigl(G(3 / 4) / G(1 / 4)\bigr) = \frac{3}{4}\log\Gamma(1 / 4) - \frac{1}{4}\log\Gamma(3 / 4)
+ \frac{K}{2\pi}$.

## Main declarations

* `Real.integral_log_tan_zero_pi_div_four`, `Real.integral_log_cos_zero_pi_div_four`,
  `Real.integral_log_sin_pi_mul_quarter_three_quarters`,
  `Real.integral_log_Gamma_quarter_three_quarters`: Catalan log-trigonometric and log-Gamma
  integrals on $[0, \pi / 4]$ and $[1 / 4, 3 / 4]$.
* `Real.log_barnesG_three_quarters_div_one_quarter`: exact logarithmic Barnes $G$-ratio at $3 / 4$
  and $1 / 4$.

## References

* Joshua W. E. Farrell, *Wallis-type products with polynomial exponents and the Dirichlet beta
  function at negative integers*, arXiv:2608.29741 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Real

private lemma summable_inv_two_mul_add_one_sq :
    Summable (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) ^ 2) := by
  have hs : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine hs.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
  gcongr; linarith

private lemma hasSum_catalan_im_polylog :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2)
      (TauCeti.Polylog.polylog 2 Complex.I).im := by
  rw [TauCeti.Polylog.polylog_two_I_im]
  refine Summable.hasSum (summable_inv_two_mul_add_one_sq.of_norm_bounded fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity)]

private lemma intervalIntegrable_pow_mul_log (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ k * Real.log t) volume 0 1 := by
  simpa only [mul_comm] using
    intervalIntegral.intervalIntegrable_log'.mul_continuousOn (continuous_pow k).continuousOn

private lemma integral_pow_mul_log_zero_one (k : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ k * Real.log t = -1 / ((k : ℝ) + 1) ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ t ^ k * (t * Real.log t)
  have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
    ((continuous_pow k).mul Real.continuous_mul_log).continuousOn
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (((k : ℝ) + 1) * (t ^ k * Real.log t) + t ^ k) t := by
    intro t ht
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    have hmul : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) * Real.log x)
        (((k + 1 : ℕ) : ℝ) * t ^ k * Real.log t + t ^ (k + 1) * t⁻¹) t :=
      hpow.mul (Real.hasDerivAt_log ht.1.ne')
    have hEq : (fun x : ℝ ↦ x ^ (k + 1) * Real.log x) = F := by
      funext x; dsimp only [F]; rw [pow_succ]; ring
    rw [hEq] at hmul
    refine hmul.congr_deriv ?_
    rw [pow_succ, mul_assoc (t ^ k) t t⁻¹, mul_inv_cancel₀ ht.1.ne', mul_one]
    push_cast; ring
  have hint_deriv : IntervalIntegrable
      (fun t : ℝ ↦ ((k : ℝ) + 1) * (t ^ k * Real.log t) + t ^ k) volume 0 1 :=
    ((intervalIntegrable_pow_mul_log k).const_mul _).add
      ((continuous_pow k).intervalIntegrable 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
    hF_deriv hint_deriv
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 0 := by simp [F]
  rw [hF1, hF0, sub_zero, intervalIntegral.integral_add
      ((intervalIntegrable_pow_mul_log k).const_mul _)
      ((continuous_pow k).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero] at hftc
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hcancel : (1 : ℝ) / ((k : ℝ) + 1) * ((k : ℝ) + 1) = 1 := one_div_mul_cancel hk1
  rw [eq_div_iff (pow_ne_zero 2 hk1)]
  linear_combination ((k : ℝ) + 1) * hftc - hcancel

private lemma integral_log_div_one_add_sq_zero_one :
    ∫ t in (0 : ℝ)..1, Real.log t / (1 + t ^ 2) = -(TauCeti.Polylog.polylog 2 Complex.I).im := by
  have hint_main : IntervalIntegrable (fun t : ℝ ↦ Real.log t / (1 + t ^ 2)) volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Set.uIcc 0 1) :=
      (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity).continuousOn
    simpa [div_eq_mul_inv] using intervalIntegral.intervalIntegrable_log'.mul_continuousOn hcont
  have htend_rem : Tendsto
      (fun N : ℕ ↦
        (∫ t in (0 : ℝ)..1, Real.log t / (1 + t ^ 2)) -
          ∑ n ∈ Finset.range N, -((-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun N : ℕ ↦ 1 / (2 * (N : ℝ) + 1) ^ 2) atTop (𝓝 0) by
        refine tendsto_const_nhds.div_atTop ?_
        have hlin : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right atTop 1
            (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
        exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    have hsum_int :
        ∑ n ∈ Finset.range N, -((-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) =
          ∫ t in (0 : ℝ)..1,
            ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (t ^ (2 * n) * Real.log t) := by
      have hint_term (n : ℕ) :
          IntervalIntegrable (fun t : ℝ ↦ (-1 : ℝ) ^ n * (t ^ (2 * n) * Real.log t))
            volume 0 1 :=
        (intervalIntegrable_pow_mul_log (2 * n)).const_mul _
      rw [intervalIntegral.integral_finsetSum fun n _ ↦ hint_term n]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow_mul_log_zero_one]; push_cast; ring
    have hgeom : ∀ t : ℝ,
        Real.log t / (1 + t ^ 2) -
          ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (t ^ (2 * n) * Real.log t) =
        (-1 : ℝ) ^ N * (t ^ (2 * N) * Real.log t) / (1 + t ^ 2) := by
      intro t
      have hden : 1 + t ^ 2 ≠ 0 := by positivity
      have hgs : (1 + t ^ 2) * ∑ n ∈ Finset.range N, (-t ^ 2) ^ n = 1 - (-t ^ 2) ^ N := by
        linear_combination -mul_geom_sum (-t ^ 2) N
      have hdiv : 1 / (1 + t ^ 2) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * t ^ (2 * n) =
          (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) := by
        have hsum_eq : ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * t ^ (2 * n) =
            ∑ n ∈ Finset.range N, (-t ^ 2) ^ n := Finset.sum_congr rfl fun n _ ↦ by
          rw [show -t ^ 2 = (-1 : ℝ) * t ^ 2 by ring, mul_pow, pow_mul]
        have hpow_eq : (-t ^ 2) ^ N = (-1 : ℝ) ^ N * t ^ (2 * N) := by
          rw [show -t ^ 2 = (-1 : ℝ) * t ^ 2 by ring, mul_pow, pow_mul]
        rw [hsum_eq, eq_div_iff hden, sub_mul, one_div_mul_cancel hden]
        linear_combination -hgs - hpow_eq
      calc Real.log t / (1 + t ^ 2) -
              ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (t ^ (2 * n) * Real.log t)
          = (1 / (1 + t ^ 2) - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * t ^ (2 * n)) *
              Real.log t := by
            rw [sub_mul, Finset.sum_mul, one_div_mul_eq_div]
            congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
        _ = (-1 : ℝ) ^ N * (t ^ (2 * N) * Real.log t) / (1 + t ^ 2) := by
            rw [hdiv]; ring
    have hint_poly : IntervalIntegrable
        (fun t : ℝ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (t ^ (2 * n) * Real.log t))
        volume 0 1 := by
      have hsum_int := IntervalIntegrable.sum (Finset.range N)
        (f := fun n t ↦ (-1 : ℝ) ^ n * (t ^ (2 * n) * Real.log t))
        (fun n _ ↦ (intervalIntegrable_pow_mul_log (2 * n)).const_mul _)
      have hfn :
          (fun t : ℝ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (t ^ (2 * n) * Real.log t)) =
            ∑ n ∈ Finset.range N, fun t : ℝ ↦ (-1 : ℝ) ^ n * (t ^ (2 * n) * Real.log t) := by
        ext t; simp only [Finset.sum_apply]
      rw [hfn]; exact hsum_int
    rw [hsum_int, ← intervalIntegral.integral_sub hint_main hint_poly]
    simp_rw [hgeom]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
      (f := fun t : ℝ ↦ (-1 : ℝ) ^ N * (t ^ (2 * N) * Real.log t) / (1 + t ^ 2))
    have hint_abs : IntervalIntegrable (fun t : ℝ ↦ -(t ^ (2 * N) * Real.log t)) volume 0 1 :=
      (intervalIntegrable_pow_mul_log (2 * N)).neg
    have hrem_int : IntervalIntegrable
        (fun t : ℝ ↦ ‖(-1 : ℝ) ^ N * (t ^ (2 * N) * Real.log t) / (1 + t ^ 2)‖)
        volume 0 1 := by
      have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Set.uIcc 0 1) :=
        (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity).continuousOn
      have hi := ((intervalIntegrable_pow_mul_log (2 * N)).const_mul
        ((-1 : ℝ) ^ N)).mul_continuousOn hcont
      exact (hi.congr fun t _ ↦ by ring).norm
    have hle_int :
        (∫ t in (0 : ℝ)..1, ‖(-1 : ℝ) ^ N * (t ^ (2 * N) * Real.log t) / (1 + t ^ 2)‖) ≤
          ∫ t in (0 : ℝ)..1, -(t ^ (2 * N) * Real.log t) := by
      refine intervalIntegral.integral_mono_on zero_le_one hrem_int hint_abs fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_mul, abs_of_nonneg (pow_nonneg ht.1 (2 * N)),
        abs_of_nonpos (Real.log_nonpos ht.1 ht.2),
        abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2), mul_neg]
      exact div_le_self (by
        have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.1 ht.2
        have hpow : 0 ≤ t ^ (2 * N) := pow_nonneg ht.1 (2 * N)
        nlinarith) (by linarith [sq_nonneg t])
    have heval : ∫ t in (0 : ℝ)..1, -(t ^ (2 * N) * Real.log t) = 1 / (2 * (N : ℝ) + 1) ^ 2 := by
      rw [intervalIntegral.integral_neg, integral_pow_mul_log_zero_one (2 * N)]
      push_cast; ring
    exact (hnorm.trans hle_int).trans_eq heval
  have hsum : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, -((-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2))
      atTop (𝓝 (-(TauCeti.Polylog.polylog 2 Complex.I).im)) := by
    simpa only [Finset.sum_neg_distrib] using hasSum_catalan_im_polylog.tendsto_sum_nat.neg
  have hsub := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..1, Real.log t / (1 + t ^ 2))).sub hsum
  have heq : (∫ t in (0 : ℝ)..1, Real.log t / (1 + t ^ 2)) -
      -(TauCeti.Polylog.polylog 2 Complex.I).im = 0 := tendsto_nhds_unique hsub htend_rem
  linarith

/-- Catalan log-tangent integral:
$\int_0^{\pi / 4} \log(\tan x)\,dx = -\mathrm{Im}\,\mathrm{Li}_2(i)$. -/
theorem integral_log_tan_zero_pi_div_four :
    ∫ x in (0 : ℝ)..(π / 4), Real.log (Real.tan x) = -(TauCeti.Polylog.polylog 2 Complex.I).im := by
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt Real.arctan (1 / (1 + t ^ 2)) (Set.Ioo 0 1) t :=
    fun t _ ↦ (Real.hasDerivAt_arctan t).hasDerivWithinAt
  have hinj : Set.InjOn Real.arctan (Set.Ioo (0 : ℝ) 1) :=
    Real.arctan_strictMono.injective.injOn
  have himg : Real.arctan '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (π / 4) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.arctan_zero ▸ Real.arctan_strictMono ht.1,
        Real.arctan_one ▸ Real.arctan_strictMono ht.2⟩
    · intro hx
      refine ⟨Real.tan x, ?_, Real.arctan_tan (by linarith [hx.1, pi_pos])
        (by linarith [hx.2, pi_pos])⟩
      have hx_pi2 : x < π / 2 := by linarith [hx.2, pi_pos]
      have htan0 : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx_pi2
      have htan1 : Real.tan x < 1 := by
        rw [← Real.tan_pi_div_four]
        exact Real.strictMonoOn_tan
          ⟨by linarith [hx.1, pi_pos], hx_pi2⟩
          ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hx.2
      exact ⟨htan0, htan1⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun x ↦ Real.log (Real.tan x))
  rw [himg] at hcov
  have heq : ∫ x in Set.Ioo (0 : ℝ) (π / 4), Real.log (Real.tan x) =
      ∫ t in Set.Ioo (0 : ℝ) 1, Real.log t / (1 + t ^ 2) := by
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 1 / (1 + t ^ 2)),
      Real.tan_arctan, one_div_mul_eq_div]
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo, heq,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_log_div_one_add_sq_zero_one]

private lemma intervalIntegrable_log_sin_sub (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (Real.sin x)) volume a b :=
  intervalIntegrable_log_sin

private lemma intervalIntegrable_log_cos_sub (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (Real.cos x)) volume a b :=
  intervalIntegrable_log_cos

/-- Exact log-cosine integral on $[0, \pi / 4]$:
$\int_0^{\pi / 4} \log(\cos x)\,dx = -\frac{\pi}{4}\log 2 +
\frac{1}{2}\mathrm{Im}\,\mathrm{Li}_2(i)$. -/
theorem integral_log_cos_zero_pi_div_four :
    ∫ x in (0 : ℝ)..(π / 4), Real.log (Real.cos x) =
      -π * Real.log 2 / 4 + (TauCeti.Polylog.polylog 2 Complex.I).im / 2 := by
  have hi_sin := intervalIntegrable_log_sin_sub 0 (π / 4)
  have hi_cos := intervalIntegrable_log_cos_sub 0 (π / 4)
  have hsum :
      (∫ x in (0 : ℝ)..(π / 4), Real.log (Real.sin x)) +
        (∫ x in (0 : ℝ)..(π / 4), Real.log (Real.cos x)) = -π * Real.log 2 / 2 := by
    rw [← intervalIntegral.integral_add hi_sin hi_cos]
    have hcongr : ∫ x in (0 : ℝ)..(π / 4), (Real.log (Real.sin x) + Real.log (Real.cos x)) =
        ∫ x in (0 : ℝ)..(π / 4), (Real.log (Real.sin (2 * x)) - Real.log 2) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
      rw [Set.uIoc_of_le (by positivity)] at hx
      have hsin : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
      have hcos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
      have hsin2 : 0 < Real.sin (2 * x) := by rw [Real.sin_two_mul]; positivity
      rw [← Real.log_mul hsin.ne' hcos.ne',
        show Real.sin x * Real.cos x = Real.sin (2 * x) / 2 by rw [Real.sin_two_mul]; ring,
        Real.log_div hsin2.ne' two_ne_zero]
    have hi_sin2 :
        IntervalIntegrable (fun x : ℝ ↦ Real.log (Real.sin (2 * x))) volume 0 (π / 4) := by
      have h := (intervalIntegrable_log_sin_sub 0 (π / 2)).comp_mul_left (c := (2 : ℝ))
      rwa [zero_div, show (π / 2 : ℝ) / 2 = π / 4 by ring] at h
    rw [hcongr, intervalIntegral.integral_sub hi_sin2 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun y ↦ Real.log (Real.sin y))
      (a := (0 : ℝ)) (b := π / 4) two_ne_zero
    rw [mul_zero, show 2 * (π / 4) = π / 2 by ring, smul_eq_mul,
      _root_.integral_log_sin_zero_pi_div_two] at hcomp
    rw [hcomp]; ring
  have hdiff :
      (∫ x in (0 : ℝ)..(π / 4), Real.log (Real.sin x)) -
        (∫ x in (0 : ℝ)..(π / 4), Real.log (Real.cos x)) =
        -(TauCeti.Polylog.polylog 2 Complex.I).im := by
    rw [← intervalIntegral.integral_sub hi_sin hi_cos, ← integral_log_tan_zero_pi_div_four]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [Set.uIoc_of_le (by positivity)] at hx
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
    have hcos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
    rw [Real.tan_eq_sin_div_cos, Real.log_div hsin.ne' hcos.ne']
  linarith

/-- Exact log-sine integral on $[1 / 4, 3 / 4]$:
$\int_{1/4}^{3/4} \log(\sin(\pi u))\,du = -\frac{\log 2}{2} +
\frac{\mathrm{Im}\,\mathrm{Li}_2(i)}{\pi}$. -/
theorem integral_log_sin_pi_mul_quarter_three_quarters :
    ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Real.sin (π * u)) =
      -Real.log 2 / 2 + (TauCeti.Polylog.polylog 2 Complex.I).im / π := by
  have hsub1 : ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Real.sin (π * u)) =
      (1 / π) * ∫ x in -(π / 4)..(π / 4), Real.log (Real.cos x) := by
    have hcomp := intervalIntegral.integral_comp_mul_sub (fun t : ℝ ↦ Real.log (Real.cos t))
      (a := (1 / 4 : ℝ)) (b := 3 / 4) Real.pi_ne_zero (π / 2)
    have hlin : ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Real.cos (π * u - π / 2)) =
        ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Real.sin (π * u)) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [show π * u - π / 2 = -(π / 2 - π * u) by ring, Real.cos_neg,
          Real.cos_pi_div_two_sub]
    rw [hlin, show π * (1 / 4 : ℝ) - π / 2 = -(π / 4) by ring,
      show π * (3 / 4 : ℝ) - π / 2 = π / 4 by ring, smul_eq_mul, inv_eq_one_div] at hcomp
    exact hcomp
  have heven : ∫ x in -(π / 4)..(π / 4), Real.log (Real.cos x) =
      2 * ∫ x in (0 : ℝ)..(π / 4), Real.log (Real.cos x) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_cos_sub (-(π / 4)) 0)
      (intervalIntegrable_log_cos_sub 0 (π / 4))
    have hneg : ∫ x in -(π / 4)..(0 : ℝ), Real.log (Real.cos x) =
        ∫ x in (0 : ℝ)..(π / 4), Real.log (Real.cos x) := by
      have hc := intervalIntegral.integral_comp_neg (fun x : ℝ ↦ Real.log (Real.cos x))
        (a := (0 : ℝ)) (b := π / 4)
      rw [neg_zero] at hc
      have hcos_neg : ∫ x in (0 : ℝ)..(π / 4), Real.log (Real.cos (-x)) =
          ∫ x in (0 : ℝ)..(π / 4), Real.log (Real.cos x) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [Real.cos_neg]
      rw [hcos_neg] at hc; exact hc.symm
    rw [← hadd, hneg, two_mul]
  rw [hsub1, heven, integral_log_cos_zero_pi_div_four]
  field_simp [Real.pi_ne_zero]; ring

/-- Exact log-Gamma integral on $[1 / 4, 3 / 4]$:
$\int_{1/4}^{3/4} \log \Gamma(u)\,du = \frac{\log(2\pi)}{4} -
\frac{\mathrm{Im}\,\mathrm{Li}_2(i)}{2\pi}$. -/
theorem integral_log_Gamma_quarter_three_quarters :
    ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Gamma u) =
      Real.log (2 * π) / 4 - (TauCeti.Polylog.polylog 2 Complex.I).im / (2 * π) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.log (Gamma u)) (Set.uIcc (1 / 4) (3 / 4)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    exact ((Real.differentiableAt_Gamma fun m hm ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.log
      (Real.Gamma_pos_of_pos hu_pos).ne').continuousWithinAt
  have hcont1 :
      ContinuousOn (fun u : ℝ ↦ Real.log (Gamma (1 - u))) (Set.uIcc (1 / 4) (3 / 4)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro u hu
    have hu1_pos : 0 < 1 - u := by linarith [hu.2]
    exact (((Real.differentiableAt_Gamma fun m hm ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.log
      (Real.Gamma_pos_of_pos hu1_pos).ne').comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  have hsymm : ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Gamma (1 - u)) =
      ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Gamma u) := by
    have h := intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ Real.log (Gamma v)) (1 : ℝ)
      (a := (1 / 4 : ℝ)) (b := 3 / 4)
    norm_num at h; exact h
  have hrefl :
      (∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Gamma u)) +
        (∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Gamma (1 - u))) =
      1 / 2 * Real.log π - ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Real.sin (π * u)) := by
    rw [← intervalIntegral.integral_add hcont.intervalIntegrable hcont1.intervalIntegrable]
    have hsub_int : ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ),
        (Real.log (Gamma u) + Real.log (Gamma (1 - u))) =
        ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), (Real.log π - Real.log (Real.sin (π * u))) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
      have hu1_pos : 0 < 1 - u := by linarith [hu.2]
      have hsin_pos : 0 < Real.sin (π * u) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu_pos) (by nlinarith [hu.2, Real.pi_pos])
      rw [← Real.log_mul (Real.Gamma_pos_of_pos hu_pos).ne' (Real.Gamma_pos_of_pos hu1_pos).ne',
        Real.Gamma_mul_Gamma_one_sub, Real.log_div Real.pi_ne_zero hsin_pos.ne']
    have hsin_cont : ContinuousOn (fun u : ℝ ↦ Real.log (Real.sin (π * u)))
        (Set.uIcc (1 / 4) (3 / 4)) := by
      rw [Set.uIcc_of_le (by norm_num)]
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
      have hsin_pos : 0 < Real.sin (π * u) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu_pos) (by nlinarith [hu.2, Real.pi_pos])
      exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.log
        hsin_pos.ne').continuousWithinAt
    rw [hsub_int,
      intervalIntegral.integral_sub intervalIntegrable_const hsin_cont.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hsymm, integral_log_sin_pi_mul_quarter_three_quarters] at hrefl
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
  have hdiv2 : (TauCeti.Polylog.polylog 2 Complex.I).im / (2 * π) =
      ((TauCeti.Polylog.polylog 2 Complex.I).im / π) / 2 := by ring
  linarith

/-- Exact logarithmic Barnes $G$-function ratio at $3 / 4$ and $1 / 4$:
$\log\frac{G(3 / 4)}{G(1 / 4)} = \frac{3}{4}\log\Gamma(1 / 4) -
\frac{1}{4}\log\Gamma(3 / 4) + \frac{\mathrm{Im}\,\mathrm{Li}_2(i)}{2\pi}$. -/
theorem log_barnesG_three_quarters_div_one_quarter :
    Real.log (barnesG (3 / 4) / barnesG (1 / 4)) =
      3 / 4 * Real.log (Gamma (1 / 4)) - 1 / 4 * Real.log (Gamma (3 / 4)) +
        (TauCeti.Polylog.polylog 2 Complex.I).im / (2 * π) := by
  have hG34 : 0 < barnesG (3 / 4) := barnesG_pos (by norm_num)
  have hG14 : 0 < barnesG (1 / 4) := barnesG_pos (by norm_num)
  have h34 := log_barnesG_add_one_eq_integral (x := -1 / 4) (by norm_num)
  have h14 := log_barnesG_add_one_eq_integral (x := -3 / 4) (by norm_num)
  rw [show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num] at h34
  rw [show (-3 / 4 : ℝ) + 1 = 1 / 4 by norm_num] at h14
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log (Gamma (t + 1))) (Set.Icc (-3 / 4) 0) := by
    intro t ht
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    have hlogG : ContinuousAt (fun x : ℝ ↦ Real.log (Gamma x)) (t + 1) :=
      ((Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.log
        (Real.Gamma_pos_of_pos ht1).ne')
    exact (ContinuousAt.comp (f := fun s : ℝ ↦ s + 1) hlogG
      (continuous_id.add continuous_const).continuousAt).continuousWithinAt
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma (t + 1)))
      volume (-3 / 4) (-1 / 4) :=
    (hcont.mono (by
      rw [Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma (t + 1))) volume (-1 / 4) 0 :=
    (hcont.mono (by
      rw [Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hshift : ∫ t in (-3 / 4 : ℝ)..(-1 / 4 : ℝ), Real.log (Gamma (t + 1)) =
      ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Gamma u) := by
    have hc := intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ Real.log (Gamma u)) (1 : ℝ)
      (a := (-3 / 4 : ℝ)) (b := -1 / 4)
    norm_num at hc
    rw [show -(3 / 4 : ℝ) = -3 / 4 by norm_num,
      show -(1 / 4 : ℝ) = -1 / 4 by norm_num] at hc
    exact hc
  have hsym1 : ∫ t in (0 : ℝ)..(-1 / 4 : ℝ), Real.log (Gamma (t + 1)) =
      -∫ t in (-1 / 4 : ℝ)..(0 : ℝ), Real.log (Gamma (t + 1)) :=
    intervalIntegral.integral_symm (-1 / 4) 0
  have hsym2 : ∫ t in (0 : ℝ)..(-3 / 4 : ℝ), Real.log (Gamma (t + 1)) =
      -∫ t in (-3 / 4 : ℝ)..(0 : ℝ), Real.log (Gamma (t + 1)) :=
    intervalIntegral.integral_symm (-3 / 4) 0
  rw [Real.log_div hG34.ne' hG14.ne', h34, h14, hsym1, hsym2]
  have hgam_int :
      (-∫ t in (-1 / 4 : ℝ)..(0 : ℝ), Real.log (Gamma (t + 1))) -
        (-∫ t in (-3 / 4 : ℝ)..(0 : ℝ), Real.log (Gamma (t + 1))) =
      Real.log (2 * π) / 4 - (TauCeti.Polylog.polylog 2 Complex.I).im / (2 * π) := by
    rw [← hadj, hshift, integral_log_Gamma_quarter_three_quarters]; ring
  linarith

end Real
