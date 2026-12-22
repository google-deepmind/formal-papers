module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Mittag-Leffler and Prabhakar Special Functions and Their Laplace Transforms

Develops the complex and real three-parameter Prabhakar function $E_{\alpha, \beta}^\gamma(z)$,
two-parameter Mittag-Leffler function $E_{\alpha, \beta}(z)$, and one-parameter Mittag-Leffler
function $E_\alpha(z) = E_{\alpha, 1}(z)$ for $\mathrm{Re}(\alpha) > 0$: absolute convergence,
entireness on $\mathbb{C}$, $C^\infty$ smoothness and strict positivity on $\mathbb{R}$, classical
exponential/hyperbolic/trigonometric special cases, parameter-shift and differential recurrences,
fractional power-kernel derivatives on $(0, \infty)$, and unilateral Laplace transforms.

## Main declarations

- `Complex.prabhakar`, `Complex.mittagLeffler`, `Complex.mittagLefflerOne`, `Real.prabhakar`,
  `Real.mittagLeffler`, `Real.mittagLefflerOne`: Prabhakar and Mittag-Leffler special functions.
- `Complex.analyticOnNhd_prabhakar`, `Complex.analyticOnNhd_mittagLeffler`,
  `Complex.differentiable_prabhakar`, `Complex.differentiable_mittagLeffler`,
  `Real.contDiff_prabhakar`, `Real.contDiff_mittagLeffler`, `Real.prabhakar_pos`,
  `Real.mittagLeffler_pos`: entireness, smoothness, and strict positivity.
- `Complex.mittagLeffler_one_one`, `Complex.mul_mittagLeffler_one_two`,
  `Complex.mittagLeffler_two_one_sq`, `Complex.mittagLeffler_two_one_neg_sq`,
  `Complex.mul_mittagLeffler_two_two_sq`, `Complex.mul_mittagLeffler_two_two_neg_sq`,
  `Real.mittagLefflerOne_three_neg_cube`, `Real.mittagLefflerOne_four_neg_pow_four`: classical
  exponential, hyperbolic, trigonometric, and higher-integer special cases.
- `Complex.mul_mittagLeffler_add_left`, `Complex.sub_one_mul_prabhakar_add`,
  `Complex.hasDerivAt_prabhakar`, `Complex.hasDerivAt_mittagLeffler`,
  `Real.hasDerivAt_mittagLefflerOne`, `Real.mul_deriv_mittagLefflerOne`,
  `Real.hasDerivAt_rpow_mul_prabhakar`, `Real.hasDerivAt_mittagLefflerOne_mul_rpow`: parameter and
  fractional power-kernel differential recurrences.
- `Real.integrableOn_exp_neg_mul_rpow_mul_prabhakar`,
  `Real.integral_exp_neg_mul_rpow_mul_prabhakar`,
  `Real.integral_exp_neg_mul_rpow_mul_mittagLeffler`, `Real.integral_exp_neg_mul_mittagLefflerOne`,
  `LaplaceTransform.realLaplaceTransform_rpow_mul_prabhakar`,
  `LaplaceTransform.realLaplaceTransform_rpow_mul_mittagLeffler`,
  `LaplaceTransform.realLaplaceTransform_mittagLefflerOne`: Laplace transforms on $|w| < s^\alpha$.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Nat Real Topology

namespace Complex

/-! ### Complex Definitions, Origin Evaluations, and Pochhammer Reductions -/
/-- Three-parameter complex Prabhakar function $E_{\alpha, \beta}^\gamma(z) = \sum_{n=0}^\infty
\frac{(\gamma)_n}{n!\,\Gamma(\alpha n + \beta)} z^n$. -/
@[expose] noncomputable def prabhakar (α β γ z : ℂ) : ℂ :=
  ∑' n : ℕ, (ascPochhammer ℂ n).eval γ / ((n.factorial : ℂ) * Complex.Gamma (α * n + β)) * z ^ n

/-- Definitional unfolding of `Complex.prabhakar`. -/
lemma prabhakar_def (α β γ z : ℂ) : prabhakar α β γ z = ∑' n : ℕ,
      (ascPochhammer ℂ n).eval γ / ((n.factorial : ℂ) * Complex.Gamma (α * n + β)) * z ^ n := rfl

/-- Two-parameter complex Mittag-Leffler function $E_{\alpha, \beta}(z) = \sum_{n=0}^\infty
\frac{z^n}{\Gamma(\alpha n + \beta)}$. -/
@[expose] noncomputable def mittagLeffler (α β z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / Complex.Gamma (α * n + β)

/-- Definitional unfolding of `Complex.mittagLeffler`. -/
lemma mittagLeffler_def (α β z : ℂ) :
    mittagLeffler α β z = ∑' n : ℕ, z ^ n / Complex.Gamma (α * n + β) := rfl

/-- One-parameter complex Mittag-Leffler function $E_\alpha(z) = E_{\alpha, 1}(z)$. -/
@[expose] noncomputable def mittagLefflerOne (α z : ℂ) : ℂ := mittagLeffler α 1 z

/-- Definitional unfolding of `Complex.mittagLefflerOne`. -/
lemma mittagLefflerOne_def (α z : ℂ) : mittagLefflerOne α z = mittagLeffler α 1 z := rfl

/-- Origin value $E_{\alpha, \beta}^\gamma(0) = \Gamma(\beta)^{-1}$. -/
@[simp, grind =] theorem prabhakar_zero (α β γ : ℂ) : prabhakar α β γ 0 = (Complex.Gamma β)⁻¹ := by
  rw [prabhakar_def, tsum_eq_single 0]
  · simp [one_div]
  · exact fun n hn ↦ by simp [zero_pow hn]

/-- Origin value $E_{\alpha, \beta}(0) = \Gamma(\beta)^{-1}$. -/
@[simp, grind =]
theorem mittagLeffler_zero (α β : ℂ) : mittagLeffler α β 0 = (Complex.Gamma β)⁻¹ := by
  rw [mittagLeffler_def, tsum_eq_single 0]
  · simp [one_div]
  · exact fun n hn ↦ by simp [zero_pow hn]

/-- Origin value $E_\alpha(0) = 1$. -/
@[simp, grind =] theorem mittagLefflerOne_zero (α : ℂ) : mittagLefflerOne α 0 = 1 := by
  rw [mittagLefflerOne_def, mittagLeffler_zero, Complex.Gamma_one, inv_one]

/-- Parameter reduction $E_{\alpha, \beta}^0(z) = \Gamma(\beta)^{-1}$. -/
@[simp, grind =]
theorem prabhakar_zero_gamma (α β z : ℂ) : prabhakar α β 0 z = (Complex.Gamma β)⁻¹ := by
  rw [prabhakar_def, tsum_eq_single 0]
  · simp [one_div]
  · exact fun n hn ↦ by simp [ascPochhammer_ne_zero_eval_zero (S := ℂ) hn]

/-- Parameter reduction $E_{\alpha, \beta}^1(z) = E_{\alpha, \beta}(z)$. -/
@[simp, grind =]
theorem prabhakar_one_gamma (α β z : ℂ) : prabhakar α β 1 z = mittagLeffler α β z := by
  rw [prabhakar_def, mittagLeffler_def]; congr 1; ext n
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ascPochhammer_eval_one]; field_simp [hfac]

end Complex

namespace Real

/-! ### Real Definitions, Origin Evaluations, and Pochhammer Reductions -/
/-- Three-parameter real Prabhakar function $E_{\alpha, \beta}^\gamma(x)$, defined as the real
part of `Complex.prabhakar` along $\mathbb{R}$. -/
@[expose] noncomputable def prabhakar (α β γ x : ℝ) : ℝ := (Complex.prabhakar α β γ x).re

/-- Definitional unfolding of `Real.prabhakar`. -/
lemma prabhakar_def (α β γ x : ℝ) : prabhakar α β γ x = (Complex.prabhakar α β γ x).re := rfl

/-- Two-parameter real Mittag-Leffler function $E_{\alpha, \beta}(x)$. -/
@[expose] noncomputable def mittagLeffler (α β x : ℝ) : ℝ := (Complex.mittagLeffler α β x).re

/-- Definitional unfolding of `Real.mittagLeffler`. -/
lemma mittagLeffler_def (α β x : ℝ) : mittagLeffler α β x = (Complex.mittagLeffler α β x).re := rfl

/-- One-parameter real Mittag-Leffler function $E_\alpha(x) = E_{\alpha, 1}(x)$. -/
@[expose] noncomputable def mittagLefflerOne (α x : ℝ) : ℝ := mittagLeffler α 1 x

/-- Definitional unfolding of `Real.mittagLefflerOne`. -/
lemma mittagLefflerOne_def (α x : ℝ) : mittagLefflerOne α x = mittagLeffler α 1 x := rfl

/-- Real origin value $E_{\alpha, \beta}^\gamma(0) = \Gamma(\beta)^{-1}$. -/
@[simp, grind =] theorem prabhakar_zero (α β γ : ℝ) : prabhakar α β γ 0 = (Real.Gamma β)⁻¹ := by
  rw [prabhakar_def, Complex.ofReal_zero, Complex.prabhakar_zero, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, Complex.ofReal_re]

/-- Real origin value $E_{\alpha, \beta}(0) = \Gamma(\beta)^{-1}$. -/
@[simp, grind =] theorem mittagLeffler_zero (α β : ℝ) : mittagLeffler α β 0 = (Real.Gamma β)⁻¹ := by
  rw [mittagLeffler_def, Complex.ofReal_zero, Complex.mittagLeffler_zero, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, Complex.ofReal_re]

/-- Real origin value $E_\alpha(0) = 1$. -/
@[simp, grind =] theorem mittagLefflerOne_zero (α : ℝ) : mittagLefflerOne α 0 = 1 := by
  rw [mittagLefflerOne_def, mittagLeffler_zero, Real.Gamma_one, inv_one]

/-- Real parameter reduction $E_{\alpha, \beta}^0(x) = \Gamma(\beta)^{-1}$. -/
@[simp, grind =]
theorem prabhakar_zero_gamma (α β x : ℝ) : prabhakar α β 0 x = (Real.Gamma β)⁻¹ := by
  rw [prabhakar_def, Complex.ofReal_zero, Complex.prabhakar_zero_gamma, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, Complex.ofReal_re]

/-- Real parameter reduction $E_{\alpha, \beta}^1(x) = E_{\alpha, \beta}(x)$. -/
@[simp, grind =]
theorem prabhakar_one_gamma (α β x : ℝ) : prabhakar α β 1 x = mittagLeffler α β x := by
  rw [prabhakar_def, mittagLeffler_def, Complex.ofReal_one, Complex.prabhakar_one_gamma]

end Real

namespace Complex

/-! ### Coercion Bridges, Absolute Convergence, and Entireness (`0 < α.re`) -/
private lemma ofReal_prabhakar_term (α β γ x : ℝ) (n : ℕ) : (((ascPochhammer ℝ n).eval γ /
      ((n.factorial : ℝ) * Real.Gamma (α * n + β)) * x ^ n : ℝ) : ℂ) =
      (ascPochhammer ℂ n).eval (γ : ℂ) /
        ((n.factorial : ℂ) * Complex.Gamma ((α : ℂ) * n + (β : ℂ))) * (x : ℂ) ^ n := by
  have hp : (((ascPochhammer ℝ n).eval γ : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (γ : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih,
        Complex.ofReal_add, Complex.ofReal_natCast]
  have hG : (Real.Gamma (α * n + β) : ℂ) = Complex.Gamma ((α : ℂ) * n + (β : ℂ)) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, hp, hG]

/-- Real coercion identity `(Real.prabhakar α β γ x : ℂ) = Complex.prabhakar α β γ x`. -/
@[simp, norm_cast] theorem ofReal_prabhakar (α β γ x : ℝ) :
    (Real.prabhakar α β γ x : ℂ) = prabhakar α β γ x := by
  have hval : prabhakar (α : ℂ) (β : ℂ) (γ : ℂ) (x : ℂ) = ((∑' n : ℕ, (ascPochhammer ℝ n).eval γ /
        ((n.factorial : ℝ) * Real.Gamma (α * n + β)) * x ^ n : ℝ) : ℂ) := by
    rw [prabhakar_def, ← funext (ofReal_prabhakar_term α β γ x), Complex.ofReal_tsum]
  rw [Real.prabhakar_def, hval, Complex.ofReal_re]

/-- Real coercion identity `(Real.mittagLeffler α β x : ℂ) = Complex.mittagLeffler α β x`. -/
@[simp, norm_cast] theorem ofReal_mittagLeffler (α β x : ℝ) :
    (Real.mittagLeffler α β x : ℂ) = mittagLeffler α β x := by
  rw [← Real.prabhakar_one_gamma, ofReal_prabhakar, Complex.ofReal_one, prabhakar_one_gamma]

/-- Real coercion identity `(Real.mittagLefflerOne α x : ℂ) = Complex.mittagLefflerOne α x`. -/
@[simp, norm_cast] theorem ofReal_mittagLefflerOne (α x : ℝ) :
    (Real.mittagLefflerOne α x : ℂ) = mittagLefflerOne α x := by
  rw [Real.mittagLefflerOne_def, mittagLefflerOne_def, ofReal_mittagLeffler, Complex.ofReal_one]

private lemma norm_ascPochhammer_div_factorial_le (γ : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval γ‖ / (n.factorial : ℝ) ≤ (‖γ‖ + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h1 : ‖γ + (n : ℂ)‖ ≤ (‖γ‖ + 1) * ((n : ℝ) + 1) := by
      calc ‖γ + (n : ℂ)‖ ≤ ‖γ‖ + ‖(n : ℂ)‖ := norm_add_le _ _
        _ = ‖γ‖ + (n : ℝ) := by simp
        _ ≤ (‖γ‖ + 1) * ((n : ℝ) + 1) := by nlinarith [norm_nonneg γ, Nat.cast_nonneg (α := ℝ) n]
    have h2 : ‖(ascPochhammer ℂ n).eval γ‖ * ‖γ + (n : ℂ)‖ / (((n : ℝ) + 1) * n.factorial) ≤
        (‖(ascPochhammer ℂ n).eval γ‖ / n.factorial) * (‖γ‖ + 1) := by
      rw [div_mul_eq_div_div, div_le_iff₀ (by positivity)]
      calc ‖(ascPochhammer ℂ n).eval γ‖ * ‖γ + (n : ℂ)‖ / ((n : ℝ) + 1)
          ≤ ‖(ascPochhammer ℂ n).eval γ‖ * ((‖γ‖ + 1) * ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by gcongr
        _ = ‖(ascPochhammer ℂ n).eval γ‖ / n.factorial * (‖γ‖ + 1) * n.factorial := by field_simp
    simpa [Nat.cast_add, Nat.cast_one] using
      h2.trans (mul_le_mul_of_nonneg_right ih (by positivity))

/-- When $\mathrm{Re}(\alpha) > 0$, $\sum_{n=0}^\infty R^n / \|\Gamma(\alpha n + \beta)\|$ is
summable for every $\beta \in \mathbb{C}$ and $R \ge 0$. -/
theorem summable_pow_div_norm_Gamma {α : ℂ} (hα : 0 < α.re) (β : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ n / ‖Complex.Gamma (α * n + β)‖ := by
  let s : ℕ → ℂ := fun n ↦ α * n + β
  have hs_re : Tendsto (fun n : ℕ ↦ (s n).re) atTop atTop := by
    rw [show (fun n : ℕ ↦ (s n).re) = fun n : ℕ ↦ α.re * (n : ℝ) + β.re from
      funext fun n ↦ by simp [s]]
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop' hα).atTop_add tendsto_const_nhds
  have hs_norm : Tendsto (fun n : ℕ ↦ ‖s n‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Complex.re_le_norm (s n)) hs_re
  have hs_log : Tendsto (fun n : ℕ ↦ Real.log ‖s n‖) atTop atTop :=
    Real.tendsto_log_atTop.comp hs_norm
  let A : ℝ := α.re / 2
  have hA : 0 < A := half_pos hα
  let K : ℝ := (π + 1) * (‖α‖ + ‖β‖ + 1) + Real.log (2 * R + 2) + 4
  have hlin : ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ≤ (s n).re - 1 / 2 := by
    have hdiff : Tendsto (fun n : ℕ ↦ A * (n : ℝ) + (β.re - 1 / 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop' hA).atTop_add tendsto_const_nhds
    filter_upwards [hdiff.eventually_ge_atTop 0] with n hn
    have hre : (s n).re = α.re * (n : ℝ) + β.re := by simp [s]
    dsimp only [A] at hn ⊢; linarith
  have hev : ∀ᶠ n : ℕ in atTop, R ^ n / ‖Complex.Gamma (s n)‖ ≤ (1 / 2 : ℝ) ^ n := by
    filter_upwards [eventually_ge_atTop 1, hs_re.eventually_gt_atTop 0,
      hs_norm.eventually_ge_atTop 1, hs_log.eventually_ge_atTop (K / A), hlin] with
      n hn1 hs_pos hnorm1 hlog hre_lin
    have hs_ne : s n ≠ 0 := fun h ↦ by simp [h] at hs_pos
    have harg : |(s n).arg| ≤ π - π / 2 := by
      linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_pos)]
    have hst := (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (δ := π / 2)
      (by positivity) harg hs_ne).le
    have hsin : Real.sin (π / 2 / 2) ^ 2 = 1 / 2 := by
      rw [show (π / 2 / 2 : ℝ) = π / 4 by ring, Real.sin_pi_div_four, div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsin, show (12 : ℝ) * (1 / 2) = 6 by norm_num] at hst
    have herr : 1 / (6 * ‖s n‖) ≤ 2 :=
      div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
    have hsn_le : ‖s n‖ ≤ (‖α‖ + ‖β‖ + 1) * (n : ℝ) := by
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      calc ‖s n‖ ≤ ‖α * (n : ℂ)‖ + ‖β‖ := norm_add_le _ _
        _ = ‖α‖ * (n : ℝ) + ‖β‖ := by simp
        _ ≤ (‖α‖ + ‖β‖ + 1) * (n : ℝ) := by nlinarith [norm_nonneg α, norm_nonneg β]
    have him_arg : |(s n).im * (s n).arg| ≤ π * ‖s n‖ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (Complex.abs_arg_le_pi _) (Complex.abs_im_le_norm _)
        (abs_nonneg _) Real.pi_nonneg
    have hmain : K * (n : ℝ) ≤ ((s n).re - 1 / 2) * Real.log ‖s n‖ := by
      calc K * (n : ℝ) = (K / A) * (A * (n : ℝ)) := by field_simp [hA.ne']
        _ ≤ Real.log ‖s n‖ * ((s n).re - 1 / 2) :=
            mul_le_mul hlog hre_lin (by positivity) (Real.log_nonneg hnorm1)
        _ = ((s n).re - 1 / 2) * Real.log ‖s n‖ := mul_comm _ _
    have hlogG : (n : ℝ) * Real.log (2 * R + 2) ≤ Real.log ‖Complex.Gamma (s n)‖ := by
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hlog2pi : 0 ≤ Real.log (2 * π) / 2 :=
        div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
      have hpi1 : (π + 1) * ‖s n‖ ≤ ((π + 1) * (‖α‖ + ‖β‖ + 1)) * (n : ℝ) := by
        calc (π + 1) * ‖s n‖ ≤ (π + 1) * ((‖α‖ + ‖β‖ + 1) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hsn_le (by positivity)
          _ = ((π + 1) * (‖α‖ + ‖β‖ + 1)) * (n : ℝ) := (mul_assoc _ _ _).symm
      have hlow := (abs_le.mp hst).1
      have hre_le := Complex.re_le_norm (s n)
      have hpi2 : π * ‖s n‖ + (s n).re ≤ (π + 1) * ‖s n‖ := by nlinarith
      dsimp only [K] at hmain
      have hmain' : ((π + 1) * (‖α‖ + ‖β‖ + 1)) * (n : ℝ) +
          (n : ℝ) * Real.log (2 * R + 2) + 4 * (n : ℝ) ≤
          ((s n).re - 1 / 2) * Real.log ‖s n‖ := by linear_combination hmain
      linarith [(abs_le.mp him_arg).1, (abs_le.mp him_arg).2]
    have hG_pos : 0 < ‖Complex.Gamma (s n)‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs_pos)
    have hpow_le : (2 * R + 2) ^ n ≤ ‖Complex.Gamma (s n)‖ := by
      rw [← Real.exp_log hG_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      exact Real.exp_le_exp.mpr (by linarith)
    calc R ^ n / ‖Complex.Gamma (s n)‖ ≤ R ^ n / (2 * R + 2) ^ n := by gcongr
      _ = (R / (2 * R + 2)) ^ n := (div_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith) n
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ hN (k + N) (Nat.le_add_left N k))
    (summable_geometric_two.comp_injective (add_left_injective N))

/-- When $\mathrm{Re}(\alpha) > 0$, the Prabhakar general term is norm-summable. -/
theorem summable_norm_prabhakar_term {α : ℂ} (hα : 0 < α.re) (β γ z : ℂ) : Summable fun n : ℕ ↦
      ‖(ascPochhammer ℂ n).eval γ / ((n.factorial : ℂ) * Complex.Gamma (α * n + β)) * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_pow_div_norm_Gamma hα β (R := (‖γ‖ + 1) * ‖z‖) (by positivity))
  rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
  calc ‖(ascPochhammer ℂ n).eval γ‖ / ((n.factorial : ℝ) * ‖Complex.Gamma (α * n + β)‖) * ‖z‖ ^ n
      = (‖(ascPochhammer ℂ n).eval γ‖ / n.factorial) *
          (‖z‖ ^ n / ‖Complex.Gamma (α * n + β)‖) := by ring
    _ ≤ (‖γ‖ + 1) ^ n * (‖z‖ ^ n / ‖Complex.Gamma (α * n + β)‖) :=
        mul_le_mul_of_nonneg_right (norm_ascPochhammer_div_factorial_le γ n) (by positivity)
    _ = (‖γ‖ + 1) ^ n * ‖z‖ ^ n / ‖Complex.Gamma (α * n + β)‖ := by ring

/-- When $\mathrm{Re}(\alpha) > 0$, the Prabhakar power series sums to `Complex.prabhakar`. -/
theorem hasSum_prabhakar {α : ℂ} (hα : 0 < α.re) (β γ z : ℂ) : HasSum (fun n : ℕ ↦
      (ascPochhammer ℂ n).eval γ / ((n.factorial : ℂ) * Complex.Gamma (α * n + β)) * z ^ n)
      (prabhakar α β γ z) :=
  (summable_norm_prabhakar_term hα β γ z).of_norm.hasSum

/-- When $\mathrm{Re}(\alpha) > 0$, the Mittag-Leffler general term is norm-summable. -/
theorem summable_norm_mittagLeffler_term {α : ℂ} (hα : 0 < α.re) (β z : ℂ) :
    Summable fun n : ℕ ↦ ‖z ^ n / Complex.Gamma (α * n + β)‖ := by
  simpa only [norm_div, norm_pow] using summable_pow_div_norm_Gamma hα β (norm_nonneg z)

/-- When $\mathrm{Re}(\alpha) > 0$, the Mittag-Leffler series sums to `Complex.mittagLeffler`. -/
theorem hasSum_mittagLeffler {α : ℂ} (hα : 0 < α.re) (β z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / Complex.Gamma (α * n + β)) (mittagLeffler α β z) :=
  (summable_norm_mittagLeffler_term hα β z).of_norm.hasSum

/-- For $\mathrm{Re}(\alpha) > 0$, `Complex.prabhakar α β γ` is entire analytic on $\mathbb{C}$. -/
theorem analyticOnNhd_prabhakar {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) :
    AnalyticOnNhd ℂ (prabhakar α β γ) Set.univ := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
    (ascPochhammer ℂ n).eval γ / ((n.factorial : ℂ) * Complex.Gamma (α * n + β))
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_summable_norm ?_
    refine (summable_norm_prabhakar_term hα β γ (Complex.ofReal r.val)).congr fun n ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.val_nonneg]
    rfl
  have hp : HasFPowerSeriesOnBall (prabhakar α β γ) p 0 ⊤ := by
    have h0 := p.hasFPowerSeriesOnBall (by simp [hrad])
    rw [hrad] at h0; refine h0.congr fun z _ ↦ ?_
    rw [FormalMultilinearSeries.sum, prabhakar_def]; congr 1; ext n; dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  exact fun _ _ ↦ hp.analyticAt_of_mem (by simp)

/-- For $\mathrm{Re}(\alpha) > 0$, `Complex.prabhakar α β γ` is entire on $\mathbb{C}$. -/
theorem differentiable_prabhakar {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) :
    Differentiable ℂ (prabhakar α β γ) :=
  fun z ↦ (analyticOnNhd_prabhakar hα β γ z (mem_univ z)).differentiableAt

/-- For $\mathrm{Re}(\alpha) > 0$, `Complex.mittagLeffler α β` is analytic on $\mathbb{C}$. -/
theorem analyticOnNhd_mittagLeffler {α : ℂ} (hα : 0 < α.re) (β : ℂ) :
    AnalyticOnNhd ℂ (mittagLeffler α β) Set.univ := by
  rw [show mittagLeffler α β = prabhakar α β 1 from funext fun z ↦ (prabhakar_one_gamma α β z).symm]
  exact analyticOnNhd_prabhakar hα β 1

/-- For $\mathrm{Re}(\alpha) > 0$, `Complex.mittagLeffler α β` is entire on $\mathbb{C}$. -/
theorem differentiable_mittagLeffler {α : ℂ} (hα : 0 < α.re) (β : ℂ) :
    Differentiable ℂ (mittagLeffler α β) :=
  fun z ↦ (analyticOnNhd_mittagLeffler hα β z (mem_univ z)).differentiableAt

/-- For $\mathrm{Re}(\alpha) > 0$, `Complex.mittagLefflerOne α` is analytic on $\mathbb{C}$. -/
theorem analyticOnNhd_mittagLefflerOne {α : ℂ} (hα : 0 < α.re) :
    AnalyticOnNhd ℂ (mittagLefflerOne α) Set.univ :=
  analyticOnNhd_mittagLeffler hα 1

/-- For $\mathrm{Re}(\alpha) > 0$, `Complex.mittagLefflerOne α` is entire on $\mathbb{C}$. -/
theorem differentiable_mittagLefflerOne {α : ℂ} (hα : 0 < α.re) :
    Differentiable ℂ (mittagLefflerOne α) :=
  differentiable_mittagLeffler hα 1

end Complex

namespace Real

/-! ### Real Power Series, Smoothness, and Strict Positivity (`0 < α`) -/
/-- For $\alpha > 0$, the real Prabhakar general term is norm-summable. -/
theorem summable_norm_prabhakar_term {α : ℝ} (hα : 0 < α) (β γ x : ℝ) : Summable fun n : ℕ ↦
      ‖(ascPochhammer ℝ n).eval γ / ((n.factorial : ℝ) * Real.Gamma (α * n + β)) * x ^ n‖ := by
  refine (Complex.summable_norm_prabhakar_term (α := (α : ℂ))
    (by simpa using hα) β γ x).congr fun n ↦ ?_
  rw [← Complex.ofReal_prabhakar_term, Complex.norm_real]

/-- For $\alpha > 0$, the real Prabhakar series sums to `Real.prabhakar α β γ x`. -/
theorem hasSum_prabhakar {α : ℝ} (hα : 0 < α) (β γ x : ℝ) : HasSum (fun n : ℕ ↦
      (ascPochhammer ℝ n).eval γ / ((n.factorial : ℝ) * Real.Gamma (α * n + β)) * x ^ n)
      (prabhakar α β γ x) := by
  refine Complex.hasSum_ofReal.mp ?_
  rw [Complex.ofReal_prabhakar]
  exact (Complex.hasSum_prabhakar (α := (α : ℂ)) (by simpa using hα) β γ x).congr_fun
    (Complex.ofReal_prabhakar_term α β γ x)

/-- For $\alpha > 0$, the real Mittag-Leffler series sums to `Real.mittagLeffler α β x`. -/
theorem hasSum_mittagLeffler {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / Real.Gamma (α * n + β)) (mittagLeffler α β x) := by
  rw [← prabhakar_one_gamma]; refine (hasSum_prabhakar hα β 1 x).congr_fun fun n ↦ ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ascPochhammer_eval_one]; field_simp [hfac]

/-- For $\alpha > 0$, `Real.prabhakar α β γ` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_prabhakar {α : ℝ} (hα : 0 < α) (β γ : ℝ) : ContDiff ℝ ∞ (prabhakar α β γ) := by
  have hc : ContDiff ℝ ∞ (Complex.prabhakar (α : ℂ) (β : ℂ) (γ : ℂ)) :=
    (contDiff_iff_contDiffAt.mpr fun z ↦
      (Complex.analyticOnNhd_prabhakar (α := (α : ℂ)) (by simpa using hα) β γ z
        (mem_univ z)).contDiffAt).restrict_scalars ℝ
  exact Complex.reCLM.contDiff.comp (hc.comp Complex.ofRealCLM.contDiff)

/-- For $\alpha > 0$, `Real.mittagLeffler α β` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) : ContDiff ℝ ∞ (mittagLeffler α β) := by
  rw [show mittagLeffler α β = prabhakar α β 1 from funext fun x ↦ (prabhakar_one_gamma α β x).symm]
  exact contDiff_prabhakar hα β 1

/-- For $\alpha > 0$, `Real.mittagLefflerOne α` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_mittagLefflerOne {α : ℝ} (hα : 0 < α) : ContDiff ℝ ∞ (mittagLefflerOne α) :=
  contDiff_mittagLeffler hα 1

/-- Strict positivity of `Real.prabhakar` on $[0, \infty)$ when $\alpha, \beta, \gamma > 0$. -/
theorem prabhakar_pos {α β γ x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hx : 0 ≤ x) :
    0 < prabhakar α β γ x := by
  rw [← (hasSum_prabhakar hα β γ x).tsum_eq]
  refine (summable_norm_prabhakar_term hα β γ x).of_norm.tsum_pos (fun n ↦ ?_) 0 ?_
  · exact mul_nonneg (div_nonneg (ascPochhammer_pos n γ hγ).le
      (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le))
      (pow_nonneg hx n)
  · simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, one_mul,
      Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one, one_div, inv_pos]
    exact Real.Gamma_pos_of_pos hβ

/-- Strict positivity of `Real.mittagLeffler` on $[0, \infty)$ when $\alpha, \beta > 0$. -/
theorem mittagLeffler_pos {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) :
    0 < mittagLeffler α β x := by
  rw [← prabhakar_one_gamma]; exact prabhakar_pos hα hβ zero_lt_one hx

/-- Strict positivity of `Real.mittagLefflerOne` on $[0, \infty)$ when $\alpha > 0$. -/
theorem mittagLefflerOne_pos {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : 0 < mittagLefflerOne α x :=
  mittagLeffler_pos hα zero_lt_one hx

end Real

namespace Complex

/-! ### Parameter Shift, Contiguous Identities, and Differential Recurrences -/
/-- Parameter-shift recurrence $z E_{\alpha, \alpha + \beta}(z) = E_{\alpha, \beta}(z) -
\Gamma(\beta)^{-1}$ for $\mathrm{Re}(\alpha) > 0$. -/
theorem mul_mittagLeffler_add_left {α : ℂ} (hα : 0 < α.re) (β z : ℂ) :
    z * mittagLeffler α (α + β) z = mittagLeffler α β z - (Complex.Gamma β)⁻¹ := by
  have hs := (summable_norm_mittagLeffler_term hα β z).of_norm
  nth_rw 2 [mittagLeffler_def]
  rw [hs.tsum_eq_zero_add]; simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, one_div]
  have hshift : (∑' n : ℕ, z ^ (n + 1) / Complex.Gamma (α * ((n + 1 : ℕ) : ℂ) + β)) =
      z * mittagLeffler α (α + β) z := by
    rw [mittagLeffler_def, ← tsum_mul_left]
    congr 1; ext n
    rw [pow_succ', mul_div_assoc,
      show α * ((n + 1 : ℕ) : ℂ) + β = α * (n : ℂ) + (α + β) by push_cast; ring]
  rw [hshift]; ring

/-- Three-term parameter identity $(\beta - 1) E_{\alpha, \beta}^\gamma(z) + \alpha \gamma z
E_{\alpha, \alpha + \beta}^{\gamma + 1}(z) = E_{\alpha, \beta - 1}^\gamma(z)$ for
$\mathrm{Re}(\alpha) > 0$. -/
theorem sub_one_mul_prabhakar_add {α : ℂ} (hα : 0 < α.re) (β γ z : ℂ) :
    (β - 1) * prabhakar α β γ z + α * γ * z * prabhakar α (α + β) (γ + 1) z =
      prabhakar α (β - 1) γ z := by
  have hs₁ := (summable_norm_prabhakar_term hα β γ z).of_norm
  have hs₂ := (summable_norm_prabhakar_term hα (α + β) (γ + 1) z).of_norm
  have hs₃ := (summable_norm_prabhakar_term hα (β - 1) γ z).of_norm
  rw [prabhakar_def, hs₁.tsum_eq_zero_add, prabhakar_def, prabhakar_def, hs₃.tsum_eq_zero_add]
  have h0 : (β - 1) * ((ascPochhammer ℂ 0).eval γ /
      (((0 : ℕ).factorial : ℂ) * Complex.Gamma (α * (0 : ℕ) + β)) * z ^ 0) =
      (ascPochhammer ℂ 0).eval γ /
        (((0 : ℕ).factorial : ℂ) * Complex.Gamma (α * (0 : ℕ) + (β - 1))) * z ^ 0 := by
    simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, one_mul,
      Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one]
    simpa [sub_add_cancel] using
      (Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (β - 1)).symm
  have htail₁ : Summable fun n : ℕ ↦ (β - 1) * ((ascPochhammer ℂ (n + 1)).eval γ /
      (((n + 1).factorial : ℂ) * Complex.Gamma (α * ((n + 1 : ℕ) : ℂ) + β)) * z ^ (n + 1)) :=
    (hs₁.comp_injective (add_left_injective 1)).mul_left (β - 1)
  have htail₂ : Summable fun n : ℕ ↦ (α * γ * z) * ((ascPochhammer ℂ n).eval (γ + 1) /
      ((n.factorial : ℂ) * Complex.Gamma (α * (n : ℂ) + (α + β))) * z ^ n) :=
    hs₂.mul_left (α * γ * z)
  rw [mul_add, h0, ← tsum_mul_left, ← tsum_mul_left, add_assoc, ← htail₁.tsum_add htail₂]
  congr 2; ext n
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
    (α * ((n + 1 : ℕ) : ℂ) + (β - 1))
  rw [show α * ((n + 1 : ℕ) : ℂ) + (β - 1) + 1 = α * ((n + 1 : ℕ) : ℂ) + β by ring] at hG
  rw [show α * (n : ℂ) + (α + β) = α * ((n + 1 : ℕ) : ℂ) + β by push_cast; ring,
    ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Nat.factorial_succ,
    Nat.cast_mul, pow_succ']
  have hG' : (α * ((n + 1 : ℕ) : ℂ) + (β - 1)) / Complex.Gamma (α * ((n + 1 : ℕ) : ℂ) + β) =
      1 / Complex.Gamma (α * ((n + 1 : ℕ) : ℂ) + (β - 1)) := by
    simpa [div_eq_mul_inv] using hG.symm
  calc (β - 1) * (γ * (ascPochhammer ℂ n).eval (γ + 1) /
          ((((n + 1 : ℕ) : ℂ) * n.factorial) * Complex.Gamma (α * ((n + 1 : ℕ) : ℂ) + β)) *
          (z * z ^ n)) + α * γ * z * ((ascPochhammer ℂ n).eval (γ + 1) /
          ((n.factorial : ℂ) * Complex.Gamma (α * ((n + 1 : ℕ) : ℂ) + β)) * z ^ n)
      = γ * (ascPochhammer ℂ n).eval (γ + 1) / (((n + 1 : ℕ) : ℂ) * n.factorial) * (z * z ^ n) *
          ((α * ((n + 1 : ℕ) : ℂ) + (β - 1)) / Complex.Gamma (α * ((n + 1 : ℕ) : ℂ) + β)) := by
        field_simp [hfac, hn1]; push_cast; ring
    _ = _ := by rw [hG']; ring

/-- Termwise complex derivative of `Complex.prabhakar`: for $\mathrm{Re}(\alpha) > 0$,
$\frac{\mathrm{d}}{\mathrm{d}z} E_{\alpha, \beta}^\gamma(z) = \gamma E_{\alpha, \alpha +
\beta}^{\gamma + 1}(z)$. -/
theorem hasDerivAt_prabhakar {α : ℂ} (hα : 0 < α.re) (β γ z : ℂ) :
    HasDerivAt (prabhakar α β γ) (γ * prabhakar α (α + β) (γ + 1) z) z := by
  let R : ℝ := ‖z‖ + 1
  let c : ℕ → ℂ := fun n ↦
    (ascPochhammer ℂ n).eval γ / ((n.factorial : ℂ) * Complex.Gamma (α * n + β))
  have hd := hasSum_deriv_of_summable_norm (summable_norm_prabhakar_term hα β γ (R : ℂ))
    (F := fun n w ↦ c n * w ^ n) (U := Metric.ball 0 R)
    (fun n ↦ ((differentiable_pow n).const_mul (c n)).differentiableOn) Metric.isOpen_ball
    (fun n w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw; dsimp only [c]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      gcongr)
    (z := z) (by simp [R])
  have hfun : prabhakar α β γ = fun w ↦ ∑' n : ℕ, c n * w ^ n := funext (prabhakar_def α β γ)
  have hsum : HasSum (fun n : ℕ ↦ deriv (fun w ↦ c n * w ^ n) z)
      (γ * prabhakar α (α + β) (γ + 1) z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, mul_one, deriv_const, sub_zero]
    refine ((hasSum_prabhakar hα (α + β) (γ + 1) z).mul_left γ).congr_fun fun n ↦ ?_
    have hd_n : deriv (fun w : ℂ ↦ c (n + 1) * w ^ (n + 1)) z =
        c (n + 1) * (((n + 1 : ℕ) : ℂ) * z ^ n) := by
      simp
    rw [hd_n]; dsimp only [c]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Nat.factorial_succ,
      Nat.cast_mul, show α * ((n + 1 : ℕ) : ℂ) + β = α * (n : ℂ) + (α + β) by push_cast; ring]
    field_simp [hfac, hn1]
  rw [← hfun] at hd; rw [← hd.unique hsum]; exact (differentiable_prabhakar hα β γ z).hasDerivAt

/-- Termwise complex derivative of `Complex.mittagLeffler`: for $\mathrm{Re}(\alpha) > 0$,
$\frac{\mathrm{d}}{\mathrm{d}z} E_{\alpha, \beta}(z) = E_{\alpha, \alpha + \beta}^2(z)$. -/
theorem hasDerivAt_mittagLeffler {α : ℂ} (hα : 0 < α.re) (β z : ℂ) :
    HasDerivAt (mittagLeffler α β) (prabhakar α (α + β) 2 z) z := by
  rw [show mittagLeffler α β = prabhakar α β 1 from funext fun w ↦ (prabhakar_one_gamma α β w).symm]
  simpa [one_add_one_eq_two] using hasDerivAt_prabhakar hα β 1 z

end Complex

namespace Real

/-- Real parameter-shift recurrence $x E_{\alpha, \alpha + \beta}(x) = E_{\alpha, \beta}(x) -
\Gamma(\beta)^{-1}$ for $\alpha > 0$. -/
theorem mul_mittagLeffler_add_left {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    x * mittagLeffler α (α + β) x = mittagLeffler α β x - (Real.Gamma β)⁻¹ := by
  apply Complex.ofReal_injective; push_cast
  rw [← Complex.Gamma_ofReal]
  simpa using Complex.mul_mittagLeffler_add_left (α := (α : ℂ)) (by simpa using hα) β x

/-- Real three-term parameter identity $(\beta - 1) E_{\alpha, \beta}^\gamma(x) + \alpha \gamma x
E_{\alpha, \alpha + \beta}^{\gamma + 1}(x) = E_{\alpha, \beta - 1}^\gamma(x)$ for $\alpha > 0$. -/
theorem sub_one_mul_prabhakar_add {α : ℝ} (hα : 0 < α) (β γ x : ℝ) :
    (β - 1) * prabhakar α β γ x + α * γ * x * prabhakar α (α + β) (γ + 1) x =
      prabhakar α (β - 1) γ x := by
  apply Complex.ofReal_injective; push_cast
  simpa using Complex.sub_one_mul_prabhakar_add (α := (α : ℂ)) (by simpa using hα) β γ x

/-- Derivative of `Real.prabhakar α β γ` on $\mathbb{R}$ for $\alpha > 0$. -/
theorem hasDerivAt_prabhakar {α : ℝ} (hα : 0 < α) (β γ x : ℝ) :
    HasDerivAt (prabhakar α β γ) (γ * prabhakar α (α + β) (γ + 1) x) x := by
  have hc := (Complex.hasDerivAt_prabhakar (α := (α : ℂ)) (by simpa using hα) β γ x).comp_ofReal
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
  have hrhs : (γ : ℂ) * Complex.prabhakar (α : ℂ) ((α : ℂ) + (β : ℂ)) ((γ : ℂ) + 1) (x : ℂ) =
      ((γ * prabhakar α (α + β) (γ + 1) x : ℝ) : ℂ) := by push_cast; rfl
  change Complex.reCLM _ = _; rw [hrhs]; exact Complex.ofReal_re _

/-- Derivative of `Real.mittagLeffler α β` on $\mathbb{R}$ for $\alpha > 0$. -/
theorem hasDerivAt_mittagLeffler {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    HasDerivAt (mittagLeffler α β) (prabhakar α (α + β) 2 x) x := by
  rw [show mittagLeffler α β = prabhakar α β 1 from funext fun y ↦ (prabhakar_one_gamma α β y).symm]
  simpa [one_add_one_eq_two] using hasDerivAt_prabhakar hα β 1 x

/-- Derivative of the one-parameter Mittag-Leffler function: for $\alpha > 0$ and
$x \in \mathbb{R}$, $\frac{\mathrm{d}}{\mathrm{d}x} E_\alpha(x) = E_{\alpha, \alpha}(x) / \alpha$.
-/
theorem hasDerivAt_mittagLefflerOne {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (Real.mittagLefflerOne α) (Real.mittagLeffler α α x / α) x := by
  have hd : HasDerivAt (Real.mittagLefflerOne α) (Real.prabhakar α (α + 1) 2 x) x := by
    rw [show Real.mittagLefflerOne α = Real.mittagLeffler α 1 from
      funext fun y ↦ Real.mittagLefflerOne_def α y]
    exact Real.hasDerivAt_mittagLeffler hα 1 x
  refine hd.congr_deriv ?_
  by_cases hx : x = 0
  · subst hx
    rw [Real.prabhakar_zero, Real.mittagLeffler_zero, Real.Gamma_add_one hα.ne', mul_inv,
      div_eq_mul_inv, mul_comm]
  · have h1 := Real.sub_one_mul_prabhakar_add hα 1 1 x
    have h2 := Real.mul_mittagLeffler_add_left hα 0 x
    rw [sub_self, zero_mul, zero_add, mul_one, one_add_one_eq_two,
      Real.prabhakar_one_gamma] at h1
    rw [add_zero, Real.Gamma_zero, inv_zero, sub_zero] at h2
    have h3 : α * x * Real.prabhakar α (α + 1) 2 x = x * Real.mittagLeffler α α x :=
      h1.trans h2.symm
    have h4 : α * Real.prabhakar α (α + 1) 2 x = Real.mittagLeffler α α x := by
      apply mul_right_cancel₀ hx
      linarith
    rw [← h4, mul_div_cancel_left₀ _ hα.ne']

/-- Scaled derivative identity $\alpha E_\alpha'(x) = E_{\alpha, \alpha}(x)$ for $\alpha > 0$. -/
theorem mul_deriv_mittagLefflerOne {α : ℝ} (hα : 0 < α) (x : ℝ) :
    α * deriv (Real.mittagLefflerOne α) x = Real.mittagLeffler α α x := by
  rw [(hasDerivAt_mittagLefflerOne hα x).deriv, mul_div_cancel₀ _ hα.ne']

/-- Fractional power-kernel derivative on $(0, \infty)$: for $\alpha > 0$ and $t > 0$ (for all
$\beta, \gamma, w \in \mathbb{R}$, including $\beta > 1$), the derivative of $t \mapsto t^{\beta
- 1} E_{\alpha, \beta}^\gamma(w t^\alpha)$ at $t$ is $t^{\beta - 2} E_{\alpha, \beta -
1}^\gamma(w t^\alpha)$. -/
theorem hasDerivAt_rpow_mul_prabhakar {α t : ℝ} (hα : 0 < α) (β γ w : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ t ^ (β - 1) * prabhakar α β γ (w * t ^ α))
      (t ^ (β - 2) * prabhakar α (β - 1) γ (w * t ^ α)) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (β - 1)) ((β - 1) * t ^ (β - 1 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd_in : HasDerivAt (fun s : ℝ ↦ w * s ^ α) (w * (α * t ^ (α - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul w
  have hd2 := (hasDerivAt_prabhakar hα β γ (w * t ^ α)).comp t hd_in
  refine (hd1.mul hd2).congr_deriv ?_
  have hpow1 : t ^ (β - 1 - 1) = t ^ (β - 2) := by congr 1; ring
  have hpow2 : t ^ (β - 1) * t ^ (α - 1) = t ^ (β - 2) * t ^ α := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  rw [hpow1, ← sub_one_mul_prabhakar_add hα β γ (w * t ^ α)]
  dsimp only [Function.comp_apply]
  linear_combination α * γ * w * prabhakar α (α + β) (γ + 1) (w * t ^ α) * hpow2

/-- One-parameter Mittag-Leffler power-kernel derivative on $(0, \infty)$: for $\alpha > 0$ and
$t > 0$, the derivative of $t \mapsto E_\alpha(w t^\alpha)$ at $t$ is $w t^{\alpha - 1}
E_{\alpha, \alpha}(w t^\alpha)$. -/
theorem hasDerivAt_mittagLefflerOne_mul_rpow {α t : ℝ} (hα : 0 < α) (w : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ mittagLefflerOne α (w * t ^ α))
      (w * t ^ (α - 1) * mittagLeffler α α (w * t ^ α)) t := by
  have hd := hasDerivAt_rpow_mul_prabhakar hα 1 1 w ht
  have hfun : (fun s : ℝ ↦ s ^ ((1 : ℝ) - 1) * prabhakar α 1 1 (w * s ^ α)) =
      fun s : ℝ ↦ mittagLefflerOne α (w * s ^ α) := by
    ext s; rw [sub_self, Real.rpow_zero, one_mul, prabhakar_one_gamma, mittagLefflerOne_def]
  rw [hfun] at hd; refine hd.congr_deriv ?_; rw [sub_self, prabhakar_one_gamma]
  have hshift := mul_mittagLeffler_add_left hα 0 (w * t ^ α)
  rw [add_zero, Real.Gamma_zero, inv_zero, sub_zero] at hshift
  have hpow : t ^ ((1 : ℝ) - 2) * t ^ α = t ^ (α - 1) := by rw [← Real.rpow_add ht]; congr 1; ring
  rw [← hshift]
  linear_combination w * mittagLeffler α α (w * t ^ α) * hpow

end Real

namespace Complex

/-! ### Classical Exponential, Hyperbolic, and Trigonometric Special Cases -/
/-- Classical exponential special case $E_{1, 1}(z) = \mathrm{e}^z$. -/
@[simp] theorem mittagLeffler_one_one (z : ℂ) : mittagLeffler 1 1 z = Complex.exp z := by
  rw [mittagLeffler_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  congr 1; ext n; rw [one_mul, Complex.Gamma_nat_eq_factorial]

/-- Classical exponential special case $E_1(z) = \mathrm{e}^z$. -/
@[simp] theorem mittagLefflerOne_one (z : ℂ) : mittagLefflerOne 1 z = Complex.exp z :=
  mittagLeffler_one_one z

/-- Classical special case $z E_{1, 2}(z) = \mathrm{e}^z - 1$. -/
theorem mul_mittagLeffler_one_two (z : ℂ) : z * mittagLeffler 1 2 z = Complex.exp z - 1 := by
  simpa [one_add_one_eq_two, Complex.Gamma_one] using
    mul_mittagLeffler_add_left (α := 1) (by simp) 1 z

/-- Parity decomposition $\mathrm{e}^z = E_{2, 1}(z^2) + z E_{2, 2}(z^2)$. -/
theorem exp_eq_mittagLeffler_add (z : ℂ) :
    Complex.exp z = mittagLeffler 2 1 (z ^ 2) + z * mittagLeffler 2 2 (z ^ 2) := by
  have hf : Summable fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) :=
    NormedSpace.expSeries_div_summable (𝔸 := ℂ) z
  have hev : Summable fun k : ℕ ↦ z ^ (2 * k) / ((2 * k).factorial : ℂ) :=
    hf.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have hod : Summable fun k : ℕ ↦ z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ) :=
    hf.comp_injective fun _ _ h ↦ by omega
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]; dsimp only
  rw [← tsum_even_add_odd hev hod, mittagLeffler_def, mittagLeffler_def, ← tsum_mul_left]; congr 1
  · congr 1; ext k
    rw [pow_mul, show (2 : ℂ) * (k : ℂ) + 1 = ((2 * k : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  · congr 1; ext k
    rw [pow_succ', ← pow_mul, mul_div_assoc,
      show (2 : ℂ) * (k : ℂ) + 2 = ((2 * k + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]

/-- Hyperbolic cosine special case $E_{2, 1}(z^2) = \cosh z$. -/
theorem mittagLeffler_two_one_sq (z : ℂ) : mittagLeffler 2 1 (z ^ 2) = Complex.cosh z := by
  have h1 := exp_eq_mittagLeffler_add z
  have h2 := exp_eq_mittagLeffler_add (-z)
  rw [neg_sq, neg_mul] at h2; rw [Complex.cosh, h1, h2]; ring

/-- Trigonometric cosine special case $E_{2, 1}(-z^2) = \cos z$. -/
theorem mittagLeffler_two_one_neg_sq (z : ℂ) : mittagLeffler 2 1 (-z ^ 2) = Complex.cos z := by
  rw [show -z ^ 2 = (z * Complex.I) ^ 2 by rw [mul_pow, Complex.I_sq]; ring,
    mittagLeffler_two_one_sq, Complex.cosh_mul_I]

/-- Hyperbolic sine special case $z E_{2, 2}(z^2) = \sinh z$. -/
theorem mul_mittagLeffler_two_two_sq (z : ℂ) : z * mittagLeffler 2 2 (z ^ 2) = Complex.sinh z := by
  have h1 := exp_eq_mittagLeffler_add z
  have h2 := exp_eq_mittagLeffler_add (-z)
  rw [neg_sq, neg_mul] at h2; rw [Complex.sinh, h1, h2]; ring

/-- Trigonometric sine special case $z E_{2, 2}(-z^2) = \sin z$. -/
theorem mul_mittagLeffler_two_two_neg_sq (z : ℂ) :
    z * mittagLeffler 2 2 (-z ^ 2) = Complex.sin z := by
  have h := mul_mittagLeffler_two_two_sq (z * Complex.I)
  rw [show (z * Complex.I) ^ 2 = -z ^ 2 by rw [mul_pow, Complex.I_sq]; ring,
    Complex.sinh_mul_I] at h
  exact mul_right_cancel₀ Complex.I_ne_zero (by linear_combination h)

end Complex

namespace Real

/-- Real exponential special case $E_{1, 1}(x) = \mathrm{e}^x$. -/
@[simp] theorem mittagLeffler_one_one (x : ℝ) : mittagLeffler 1 1 x = Real.exp x :=
  Complex.ofReal_injective <| by simp

/-- Real exponential special case $E_1(x) = \mathrm{e}^x$. -/
@[simp] theorem mittagLefflerOne_one (x : ℝ) : mittagLefflerOne 1 x = Real.exp x :=
  mittagLeffler_one_one x

/-- Real special case $x E_{1, 2}(x) = \mathrm{e}^x - 1$. -/
theorem mul_mittagLeffler_one_two (x : ℝ) : x * mittagLeffler 1 2 x = Real.exp x - 1 :=
  Complex.ofReal_injective <| by simpa using Complex.mul_mittagLeffler_one_two (x : ℂ)

/-- Real hyperbolic cosine special case $E_{2, 1}(x^2) = \cosh x$. -/
theorem mittagLeffler_two_one_sq (x : ℝ) : mittagLeffler 2 1 (x ^ 2) = Real.cosh x :=
  Complex.ofReal_injective <| by
    simpa [Complex.ofReal_cosh] using Complex.mittagLeffler_two_one_sq (x : ℂ)

/-- Real trigonometric cosine special case $E_{2, 1}(-x^2) = \cos x$. -/
theorem mittagLeffler_two_one_neg_sq (x : ℝ) : mittagLeffler 2 1 (-x ^ 2) = Real.cos x :=
  Complex.ofReal_injective <| by
    simpa [Complex.ofReal_cos] using Complex.mittagLeffler_two_one_neg_sq (x : ℂ)

/-- Real hyperbolic sine special case $x E_{2, 2}(x^2) = \sinh x$. -/
theorem mul_mittagLeffler_two_two_sq (x : ℝ) : x * mittagLeffler 2 2 (x ^ 2) = Real.sinh x :=
  Complex.ofReal_injective <| by
    simpa [Complex.ofReal_sinh] using Complex.mul_mittagLeffler_two_two_sq (x : ℂ)

/-- Real trigonometric sine special case $x E_{2, 2}(-x^2) = \sin x$. -/
theorem mul_mittagLeffler_two_two_neg_sq (x : ℝ) : x * mittagLeffler 2 2 (-x ^ 2) = Real.sin x :=
  Complex.ofReal_injective <| by
    simpa [Complex.ofReal_sin] using Complex.mul_mittagLeffler_two_two_neg_sq (x : ℂ)

private lemma tsum_nat_mul_add_fin {m : ℕ} (hm : 0 < m) {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, ∑ r : Fin m, f (m * k + r) := by
  let e : ℕ × Fin m ≃ ℕ :=
    { toFun := fun p ↦ m * p.1 + p.2
      invFun := fun n ↦ (n / m, ⟨n % m, Nat.mod_lt n hm⟩)
      left_inv := fun ⟨k, ⟨r, hr⟩⟩ ↦ by
        ext
        · dsimp only
          rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      right_inv := fun n ↦ Nat.div_add_mod n m }
  rw [← e.tsum_eq f]
  have hf_prod : Summable (f ∘ e) := hf.comp_injective e.injective
  change (∑' p : ℕ × Fin m, (f ∘ e) p) = _
  rw [hf_prod.tsum_prod' (fun k ↦ (hasSum_fintype _).summable)]
  congr 1; ext k; exact tsum_fintype _

/-- Closed-form evaluation for $\alpha = 3$:
$E_3(-x^3) = \frac{1}{3} \mathrm{e}^{-x} + \frac{2}{3} \mathrm{e}^{x/2} \cos(\frac{\sqrt{3}}{2} x)$.
-/
theorem mittagLefflerOne_three_neg_cube (x : ℝ) :
    Real.mittagLefflerOne 3 (-(x ^ 3)) =
      (1 / 3) * Real.exp (-x) + (2 / 3) * Real.exp (x / 2) * Real.cos (Real.sqrt 3 * x / 2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mittagLefflerOne]
  let ζ₁ : ℂ := -1
  let ζ₂ : ℂ := ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) / 2
  let ζ₃ : ℂ := ((1 : ℂ) - (Real.sqrt 3 : ℂ) * Complex.I) / 2
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsq3_3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
    rw [pow_succ, hsq3]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  have hζ₁3 : ζ₁ ^ 3 = -1 := by dsimp [ζ₁]; ring
  have hζ₂3 : ζ₂ ^ 3 = -1 := by
    dsimp [ζ₂]; ring_nf; rw [hsq3, hsq3_3, Complex.I_sq, hI3]; ring
  have hζ₃3 : ζ₃ ^ 3 = -1 := by
    dsimp [ζ₃]; ring_nf; rw [hsq3, hsq3_3, Complex.I_sq, hI3]; ring
  have hs1 : ζ₁ + ζ₂ + ζ₃ = 0 := by dsimp [ζ₁, ζ₂, ζ₃]; ring
  have hs2 : ζ₁ ^ 2 + ζ₂ ^ 2 + ζ₃ ^ 2 = 0 := by
    dsimp [ζ₁, ζ₂, ζ₃]; ring_nf; rw [hsq3, Complex.I_sq]; ring
  have hcomb : ((1 / 3 : ℝ) : ℂ) * (Complex.exp (ζ₁ * x) + Complex.exp (ζ₂ * x) +
      Complex.exp (ζ₃ * x)) =
      ((1 / 3) * Real.exp (-x) +
        (2 / 3) * Real.exp (x / 2) * Real.cos (Real.sqrt 3 * x / 2) : ℝ) := by
    have h23 : Complex.exp (ζ₂ * x) + Complex.exp (ζ₃ * x) =
        2 * Complex.exp ((x / 2 : ℝ) : ℂ) * Complex.cos ((Real.sqrt 3 * x / 2 : ℝ) : ℂ) := by
      rw [Complex.cos]
      have harg2 : ζ₂ * x = ((x / 2 : ℝ) : ℂ) + ((Real.sqrt 3 * x / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp [ζ₂]; push_cast; ring
      have harg3 : ζ₃ * x = ((x / 2 : ℝ) : ℂ) - ((Real.sqrt 3 * x / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp [ζ₃]; push_cast; ring
      rw [harg2, harg3, Complex.exp_add, sub_eq_add_neg, Complex.exp_add, neg_mul]
      ring
    rw [show ζ₁ * x = ((-x : ℝ) : ℂ) by dsimp [ζ₁]; push_cast; ring, add_assoc, h23]
    push_cast
    ring
  rw [← hcomb]
  have hf : ∀ ζ : ℂ, Summable fun n : ℕ ↦ (ζ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    fun ζ ↦ NormedSpace.expSeries_div_summable (𝔸 := ℂ) (ζ * x)
  have hexp : ∀ ζ : ℂ,
      Complex.exp (ζ * x) = ∑' n : ℕ, (ζ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    fun ζ ↦ by rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp ζ₁, hexp ζ₂, hexp ζ₃, ← (hf ζ₁).tsum_add (hf ζ₂),
    ← ((hf ζ₁).add (hf ζ₂)).tsum_add (hf ζ₃)]
  have hsum_all : Summable fun n : ℕ ↦
      (ζ₁ * (x : ℂ)) ^ n / (n.factorial : ℂ) + (ζ₂ * (x : ℂ)) ^ n / (n.factorial : ℂ) +
        (ζ₃ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    ((hf ζ₁).add (hf ζ₂)).add (hf ζ₃)
  rw [tsum_nat_mul_add_fin (by decide : 0 < 3) hsum_all, ← tsum_mul_left,
    Complex.mittagLefflerOne_def, Complex.mittagLeffler_def]
  congr 1; ext k
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have hpow : ∀ (ζ : ℂ), ζ ^ 3 = -1 → ∀ r : ℕ, (ζ * (x : ℂ)) ^ (3 * k + r) =
      (-1 : ℂ) ^ k * ζ ^ r * (x : ℂ) ^ (3 * k + r) := by
    intro ζ hζ r
    rw [mul_pow, pow_add, pow_mul, hζ]
  rw [hpow ζ₁ hζ₁3 0, hpow ζ₂ hζ₂3 0, hpow ζ₃ hζ₃3 0,
    hpow ζ₁ hζ₁3 1, hpow ζ₂ hζ₂3 1, hpow ζ₃ hζ₃3 1,
    hpow ζ₁ hζ₁3 2, hpow ζ₂ hζ₂3 2, hpow ζ₃ hζ₃3 2]
  simp only [add_zero]
  have hG : Complex.Gamma (((3 : ℝ) : ℂ) * (k : ℂ) + 1) = ((3 * k).factorial : ℂ) := by
    rw [show ((3 : ℝ) : ℂ) * (k : ℂ) + 1 = ((3 * k : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  rw [hG]
  have hpowx : ((-(x ^ 3) : ℝ) : ℂ) ^ k = (-1 : ℂ) ^ k * (x : ℂ) ^ (3 * k) := by
    push_cast
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm]
  rw [hpowx]
  have hr1 : (-1 : ℂ) ^ k * ζ₁ ^ 1 * (x : ℂ) ^ (3 * k + 1) / ((3 * k + 1).factorial : ℂ) +
      (-1 : ℂ) ^ k * ζ₂ ^ 1 * (x : ℂ) ^ (3 * k + 1) / ((3 * k + 1).factorial : ℂ) +
      (-1 : ℂ) ^ k * ζ₃ ^ 1 * (x : ℂ) ^ (3 * k + 1) / ((3 * k + 1).factorial : ℂ) = 0 := by
    linear_combination
      ((-1 : ℂ) ^ k * (x : ℂ) ^ (3 * k + 1) / ((3 * k + 1).factorial : ℂ)) * hs1
  have hr2 : (-1 : ℂ) ^ k * ζ₁ ^ 2 * (x : ℂ) ^ (3 * k + 2) / ((3 * k + 2).factorial : ℂ) +
      (-1 : ℂ) ^ k * ζ₂ ^ 2 * (x : ℂ) ^ (3 * k + 2) / ((3 * k + 2).factorial : ℂ) +
      (-1 : ℂ) ^ k * ζ₃ ^ 2 * (x : ℂ) ^ (3 * k + 2) / ((3 * k + 2).factorial : ℂ) = 0 := by
    linear_combination
      ((-1 : ℂ) ^ k * (x : ℂ) ^ (3 * k + 2) / ((3 * k + 2).factorial : ℂ)) * hs2
  push_cast
  rw [hr1, hr2]; ring

/-- Closed-form evaluation for $\alpha = 4$:
$E_4(-x^4) = \cos(x / \sqrt{2}) \cosh(x / \sqrt{2})$. -/
theorem mittagLefflerOne_four_neg_pow_four (x : ℝ) :
    Real.mittagLefflerOne 4 (-(x ^ 4)) =
      Real.cos (x / Real.sqrt 2) * Real.cosh (x / Real.sqrt 2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mittagLefflerOne]
  let s2 : ℂ := (Real.sqrt 2 : ℂ)
  have hs2_sq : s2 ^ 2 = 2 := by dsimp [s2]; norm_cast; exact Real.sq_sqrt (by norm_num)
  have hs2_ne : s2 ≠ 0 := by intro h; rw [h] at hs2_sq; norm_num at hs2_sq
  let ξ₁ : ℂ := (1 + Complex.I) / s2
  let ξ₂ : ℂ := (1 - Complex.I) / s2
  let ξ₃ : ℂ := (-1 + Complex.I) / s2
  let ξ₄ : ℂ := (-1 - Complex.I) / s2
  have hξ : ∀ a b : ℂ, a ^ 2 = 1 → b ^ 2 = 1 → ((a + b * Complex.I) / s2) ^ 4 = -1 := by
    intro a b ha hb
    have hsq : ((a + b * Complex.I) / s2) ^ 2 = a * b * Complex.I := by
      field_simp [hs2_ne]
      ring_nf
      rw [ha, hb, Complex.I_sq, hs2_sq]
      ring
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, mul_pow, mul_pow, ha, hb, Complex.I_sq]
    ring
  have hξ₁4 : ξ₁ ^ 4 = -1 := by simpa [ξ₁] using hξ 1 1 (by ring) (by ring)
  have hξ₂4 : ξ₂ ^ 4 = -1 := by
    simpa [ξ₂, sub_eq_add_neg] using hξ 1 (-1) (by ring) (by ring)
  have hξ₃4 : ξ₃ ^ 4 = -1 := by simpa [ξ₃] using hξ (-1) 1 (by ring) (by ring)
  have hξ₄4 : ξ₄ ^ 4 = -1 := by
    simpa [ξ₄, sub_eq_add_neg] using hξ (-1) (-1) (by ring) (by ring)
  have hs1 : ξ₁ + ξ₂ + ξ₃ + ξ₄ = 0 := by dsimp [ξ₁, ξ₂, ξ₃, ξ₄]; ring
  have hs2 : ξ₁ ^ 2 + ξ₂ ^ 2 + ξ₃ ^ 2 + ξ₄ ^ 2 = 0 := by
    dsimp [ξ₁, ξ₂, ξ₃, ξ₄]; field_simp [hs2_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hs3 : ξ₁ ^ 3 + ξ₂ ^ 3 + ξ₃ ^ 3 + ξ₄ ^ 3 = 0 := by
    dsimp [ξ₁, ξ₂, ξ₃, ξ₄]; field_simp [hs2_ne]; ring
  have hcomb : ((1 / 4 : ℝ) : ℂ) * (Complex.exp (ξ₁ * x) + Complex.exp (ξ₂ * x) +
      Complex.exp (ξ₃ * x) + Complex.exp (ξ₄ * x)) =
      ((Real.cos (x / Real.sqrt 2) * Real.cosh (x / Real.sqrt 2) : ℝ) : ℂ) := by
    let u : ℂ := ((x / Real.sqrt 2 : ℝ) : ℂ)
    have h1 : ξ₁ * x = u + u * Complex.I := by dsimp [ξ₁, u, s2]; push_cast; ring
    have h2 : ξ₂ * x = u - u * Complex.I := by dsimp [ξ₂, u, s2]; push_cast; ring
    have h3 : ξ₃ * x = -u + u * Complex.I := by dsimp [ξ₃, u, s2]; push_cast; ring
    have h4 : ξ₄ * x = -u - u * Complex.I := by dsimp [ξ₄, u, s2]; push_cast; ring
    have hprod_cos :
        2 * Complex.cos u * (2 * Complex.cosh u) =
          Complex.exp (u + u * Complex.I) + Complex.exp (u - u * Complex.I) +
            Complex.exp (-u + u * Complex.I) + Complex.exp (-u - u * Complex.I) := by
      rw [Complex.cos, Complex.cosh]
      calc 2 * ((Complex.exp (u * Complex.I) + Complex.exp (-u * Complex.I)) / 2) *
              (2 * ((Complex.exp u + Complex.exp (-u)) / 2))
          = (Complex.exp (u * Complex.I) + Complex.exp (-u * Complex.I)) *
              (Complex.exp u + Complex.exp (-u)) := by ring
        _ = Complex.exp u * Complex.exp (u * Complex.I) +
              Complex.exp u * Complex.exp (-u * Complex.I) +
              Complex.exp (-u) * Complex.exp (u * Complex.I) +
              Complex.exp (-u) * Complex.exp (-u * Complex.I) := by ring
        _ = _ := by
              simp only [sub_eq_add_neg, Complex.exp_add, neg_mul]
    have hquarter : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by push_cast; rfl
    rw [hquarter, h1, h2, h3, h4, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_cosh,
      show Complex.cos ((x / Real.sqrt 2 : ℝ) : ℂ) = Complex.cos u from rfl,
      show Complex.cosh ((x / Real.sqrt 2 : ℝ) : ℂ) = Complex.cosh u from rfl]
    linear_combination (1 / 4 : ℂ) * hprod_cos.symm
  rw [← hcomb]
  have hf : ∀ ξ : ℂ, Summable fun n : ℕ ↦ (ξ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    fun ξ ↦ NormedSpace.expSeries_div_summable (𝔸 := ℂ) (ξ * x)
  have hexp : ∀ ξ : ℂ,
      Complex.exp (ξ * x) = ∑' n : ℕ, (ξ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    fun ξ ↦ by rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp ξ₁, hexp ξ₂, hexp ξ₃, hexp ξ₄, ← (hf ξ₁).tsum_add (hf ξ₂),
    ← ((hf ξ₁).add (hf ξ₂)).tsum_add (hf ξ₃),
    ← (((hf ξ₁).add (hf ξ₂)).add (hf ξ₃)).tsum_add (hf ξ₄)]
  have hsum_all : Summable fun n : ℕ ↦
      (ξ₁ * (x : ℂ)) ^ n / (n.factorial : ℂ) + (ξ₂ * (x : ℂ)) ^ n / (n.factorial : ℂ) +
        (ξ₃ * (x : ℂ)) ^ n / (n.factorial : ℂ) + (ξ₄ * (x : ℂ)) ^ n / (n.factorial : ℂ) :=
    (((hf ξ₁).add (hf ξ₂)).add (hf ξ₃)).add (hf ξ₄)
  rw [tsum_nat_mul_add_fin (by decide : 0 < 4) hsum_all, ← tsum_mul_left,
    Complex.mittagLefflerOne_def, Complex.mittagLeffler_def]
  congr 1; ext k
  rw [Fin.sum_univ_four]
  have hfin3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfin3]
  have hpow : ∀ (ξ : ℂ), ξ ^ 4 = -1 → ∀ r : ℕ, (ξ * (x : ℂ)) ^ (4 * k + r) =
      (-1 : ℂ) ^ k * ξ ^ r * (x : ℂ) ^ (4 * k + r) := by
    intro ξ hξ4 r
    rw [mul_pow, pow_add, pow_mul, hξ4]
  rw [hpow ξ₁ hξ₁4 0, hpow ξ₂ hξ₂4 0, hpow ξ₃ hξ₃4 0, hpow ξ₄ hξ₄4 0,
    hpow ξ₁ hξ₁4 1, hpow ξ₂ hξ₂4 1, hpow ξ₃ hξ₃4 1, hpow ξ₄ hξ₄4 1,
    hpow ξ₁ hξ₁4 2, hpow ξ₂ hξ₂4 2, hpow ξ₃ hξ₃4 2, hpow ξ₄ hξ₄4 2,
    hpow ξ₁ hξ₁4 3, hpow ξ₂ hξ₂4 3, hpow ξ₃ hξ₃4 3, hpow ξ₄ hξ₄4 3]
  simp only [add_zero]
  have hG : Complex.Gamma (((4 : ℝ) : ℂ) * (k : ℂ) + 1) = ((4 * k).factorial : ℂ) := by
    rw [show ((4 : ℝ) : ℂ) * (k : ℂ) + 1 = ((4 * k : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  rw [hG]
  have hpowx : ((-(x ^ 4) : ℝ) : ℂ) ^ k = (-1 : ℂ) ^ k * (x : ℂ) ^ (4 * k) := by
    push_cast
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm]
  rw [hpowx]
  have hr1 : (-1 : ℂ) ^ k * ξ₁ ^ 1 * (x : ℂ) ^ (4 * k + 1) / ((4 * k + 1).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₂ ^ 1 * (x : ℂ) ^ (4 * k + 1) / ((4 * k + 1).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₃ ^ 1 * (x : ℂ) ^ (4 * k + 1) / ((4 * k + 1).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₄ ^ 1 * (x : ℂ) ^ (4 * k + 1) / ((4 * k + 1).factorial : ℂ) = 0 := by
    linear_combination
      ((-1 : ℂ) ^ k * (x : ℂ) ^ (4 * k + 1) / ((4 * k + 1).factorial : ℂ)) * hs1
  have hr2 : (-1 : ℂ) ^ k * ξ₁ ^ 2 * (x : ℂ) ^ (4 * k + 2) / ((4 * k + 2).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₂ ^ 2 * (x : ℂ) ^ (4 * k + 2) / ((4 * k + 2).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₃ ^ 2 * (x : ℂ) ^ (4 * k + 2) / ((4 * k + 2).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₄ ^ 2 * (x : ℂ) ^ (4 * k + 2) / ((4 * k + 2).factorial : ℂ) = 0 := by
    linear_combination
      ((-1 : ℂ) ^ k * (x : ℂ) ^ (4 * k + 2) / ((4 * k + 2).factorial : ℂ)) * hs2
  have hr3 : (-1 : ℂ) ^ k * ξ₁ ^ 3 * (x : ℂ) ^ (4 * k + 3) / ((4 * k + 3).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₂ ^ 3 * (x : ℂ) ^ (4 * k + 3) / ((4 * k + 3).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₃ ^ 3 * (x : ℂ) ^ (4 * k + 3) / ((4 * k + 3).factorial : ℂ) +
      (-1 : ℂ) ^ k * ξ₄ ^ 3 * (x : ℂ) ^ (4 * k + 3) / ((4 * k + 3).factorial : ℂ) = 0 := by
    linear_combination
      ((-1 : ℂ) ^ k * (x : ℂ) ^ (4 * k + 3) / ((4 * k + 3).factorial : ℂ)) * hs3
  push_cast
  rw [hr1, hr2, hr3]; ring

/-! ### Laplace Transforms of Prabhakar and Mittag-Leffler Kernels -/
private noncomputable def prabhakarLaplaceTerm (α β γ w s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-s * t) * (t ^ (β - 1) * ((ascPochhammer ℝ n).eval γ /
    ((n.factorial : ℝ) * Real.Gamma (α * n + β)) * (w * t ^ α) ^ n))

private lemma multichoose_eq_ascPochhammer_div_factorial (γ : ℝ) (n : ℕ) :
    Ring.multichoose γ n = (ascPochhammer ℝ n).eval γ / (n.factorial : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← h]; field_simp [hfac]

private lemma prabhakarLaplaceTerm_eq_on {α β γ w s t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) (n : ℕ) :
    prabhakarLaplaceTerm α β γ w s n t =
      ((ascPochhammer ℝ n).eval γ / ((n.factorial : ℝ) * Real.Gamma (α * n + β)) * w ^ n) *
        (t ^ (α * n + β - 1) * Real.exp (-(s * t))) := by
  have ht0 : 0 < t := mem_Ioi.mp ht
  dsimp only [prabhakarLaplaceTerm]
  rw [mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht0.le, neg_mul,
    show t ^ (α * n + β - 1) = t ^ (β - 1) * t ^ (α * (n : ℝ)) by
      rw [← Real.rpow_add ht0]; congr 1; ring]; ring

private lemma integrableOn_prabhakarLaplaceTerm {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ w : ℝ) (hs : 0 < s) (n : ℕ) :
    IntegrableOn (prabhakarLaplaceTerm α β γ w s n) (Ioi 0) := by
  have hpos : 0 < α * (n : ℝ) + β := by positivity
  have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (s * t) ^ (α * n + β - 1))
      (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (α * n + β - 1)) 0 hs).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hpos)).congr_fun
      (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have hbase : IntegrableOn (fun t : ℝ ↦ t ^ (α * n + β - 1) * Real.exp (-(s * t))) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hscale.const_mul (s ^ (-(α * n + β - 1)))) (fun t ht ↦ ?_)
      measurableSet_Ioi
    have hs_c : s ^ (-(α * n + β - 1)) * s ^ (α * n + β - 1) = 1 := by
      rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
    rw [Real.mul_rpow hs.le (mem_Ioi.mp ht).le, neg_mul]
    linear_combination t ^ (α * n + β - 1) * Real.exp (-(s * t)) * hs_c
  exact IntegrableOn.congr_fun (hbase.const_mul _)
    (fun t ht ↦ (prabhakarLaplaceTerm_eq_on ht n).symm) measurableSet_Ioi

private lemma integral_prabhakarLaplaceTerm {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ w : ℝ) (hs : 0 < s) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), prabhakarLaplaceTerm α β γ w s n t) =
      s ^ (-β) * (Ring.multichoose γ n * (w / s ^ α) ^ n) := by
  have hpos : 0 < α * (n : ℝ) + β := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ prabhakarLaplaceTerm_eq_on ht n,
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hs]
  have hG_ne : Real.Gamma (α * (n : ℝ) + β) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hspow : (1 / s) ^ (α * (n : ℝ) + β) = s ^ (-β) / (s ^ α) ^ n := by
    rw [one_div, Real.inv_rpow hs.le, Real.rpow_add hs, Real.rpow_mul hs.le, Real.rpow_natCast,
      Real.rpow_neg hs.le]; field_simp [(pow_pos hsα_pos n).ne']
  rw [hspow, multichoose_eq_ascPochhammer_div_factorial, div_pow]
  field_simp [hG_ne, (pow_pos hsα_pos n).ne',
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℝ) ≠ 0)]

private lemma summable_integral_norm_prabhakarLaplaceTerm {α β γ w s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s) (hw : |w| < s ^ α) :
    Summable fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖prabhakarLaplaceTerm α β γ w s n t‖ := by
  have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hq : |(|w| / s ^ α)| < 1 := by
    rwa [abs_of_nonneg (div_nonneg (abs_nonneg w) hsα_pos.le), div_lt_one hsα_pos]
  refine ((TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
    (r := γ) hq).summable.mul_left (s ^ (-β))).congr fun n ↦ ?_
  rw [← integral_prabhakarLaplaceTerm hα hβ γ |w| hs n]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hp : 0 ≤ (ascPochhammer ℝ n).eval γ := (ascPochhammer_pos n γ hγ).le
  have hG : 0 < Real.Gamma (α * n + β) := Real.Gamma_pos_of_pos (by positivity)
  dsimp only [prabhakarLaplaceTerm]
  symm; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos ht0 _),
    abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_nonneg hp, Nat.abs_cast, abs_of_pos hG]

/-- Half-line integrability of the damped Prabhakar kernel for $\alpha, \beta, \gamma > 0$ and
$s > 0$ with $|w| < s^\alpha$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_prabhakar {α β γ w s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s) (hw : |w| < s ^ α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (β - 1) * prabhakar α β γ (w * t ^ α)))
      (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℝ := prabhakarLaplaceTerm α β γ w s
  have hF_int : ∀ n : ℕ, Integrable (F n) μ :=
    fun n ↦ integrableOn_prabhakarLaplaceTerm hα hβ γ w hs n
  have hsum_norm : Summable fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ :=
    summable_integral_norm_prabhakarLaplaceTerm hα hβ hγ hs hw
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (β - 1) * prabhakar α β γ (w * t ^ α))) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Continuous.continuousOn (by fun_prop)).mul ((ContinuousOn.rpow_const continuousOn_id
      fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_)
    exact (contDiff_prabhakar hα β γ).continuous.comp_continuousOn (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
  refine ⟨hmeas, ?_⟩
  have hae : (fun t : ℝ ↦ ‖Real.exp (-s * t) * (t ^ (β - 1) * prabhakar α β γ (w * t ^ α))‖ₑ) ≤ᵐ[μ]
      fun t : ℝ ↦ ∑' n : ℕ, ‖F n t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [F, prabhakarLaplaceTerm]
    rw [← (hasSum_prabhakar hα β γ (w * t ^ α)).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
    exact eNorm_tsum_le_tsum_eNorm (f := fun n ↦ F n t)
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_tsum fun n ↦ (hF_int n).1.eNorm]
  have hl (n : ℕ) : ∫⁻ t, ‖F n t‖ₑ ∂μ = ‖∫ t, ‖F n t‖ ∂μ‖ₑ := by
    dsimp only [eNorm]
    rw [lintegral_coe_eq_integral _ (hF_int n).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [coe_nnNorm]
  simp_rw [hl]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top

/-- Exact Laplace transform of the Prabhakar kernel for $\alpha, \beta, \gamma > 0$,
$w \in \mathbb{R}$, and $s > 0$ with $|w| < s^\alpha$. -/
theorem integral_exp_neg_mul_rpow_mul_prabhakar {α β γ w s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s) (hw : |w| < s ^ α) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (t ^ (β - 1) * prabhakar α β γ (w * t ^ α))) =
      s ^ (α * γ - β) / (s ^ α - w) ^ γ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℝ := prabhakarLaplaceTerm α β γ w s
  have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hq : |w / s ^ α| < 1 := by rwa [abs_div, abs_of_pos hsα_pos, div_lt_one hsα_pos]
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun n ↦ integrableOn_prabhakarLaplaceTerm hα hβ γ w hs n)
    (summable_integral_norm_prabhakarLaplaceTerm hα hβ hγ hs hw)
  have hint_eq : (∫ t in Ioi (0 : ℝ),
      Real.exp (-s * t) * (t ^ (β - 1) * prabhakar α β γ (w * t ^ α))) =
      ∫ t, (∑' n : ℕ, F n t) ∂μ :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [F, prabhakarLaplaceTerm]
      rw [← (hasSum_prabhakar hα β γ (w * t ^ α)).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  have hbinom := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := γ) hq).mul_left
    (s ^ (-β))
  rw [funext (integral_prabhakarLaplaceTerm hα hβ γ w hs)] at htsum
  rw [hint_eq, htsum.unique hbinom]
  have hsub_pos : 0 < s ^ α - w := by linarith [(abs_lt.mp hw).2]
  rw [show 1 - w / s ^ α = (s ^ α - w) / s ^ α by field_simp [hsα_pos.ne'],
    Real.div_rpow hsub_pos.le hsα_pos.le, ← Real.rpow_mul hs.le, one_div_div, mul_div_assoc',
    ← Real.rpow_add hs, show -β + α * γ = α * γ - β by ring]

/-- Half-line integrability of the damped two-parameter Mittag-Leffler kernel for
$\alpha, \beta > 0$ and $s > 0$ with $|w| < s^\alpha$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_mittagLeffler {α β w s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (hw : |w| < s ^ α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (β - 1) * mittagLeffler α β (w * t ^ α)))
      (Ioi 0) := by
  simpa only [prabhakar_one_gamma] using
    integrableOn_exp_neg_mul_rpow_mul_prabhakar hα hβ zero_lt_one hs hw

/-- Exact Laplace transform of the two-parameter Mittag-Leffler kernel for $\alpha, \beta > 0$,
$w \in \mathbb{R}$, and $s > 0$ with $|w| < s^\alpha$. -/
theorem integral_exp_neg_mul_rpow_mul_mittagLeffler {α β w s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (hw : |w| < s ^ α) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (t ^ (β - 1) * mittagLeffler α β (w * t ^ α))) =
      s ^ (α - β) / (s ^ α - w) := by
  simpa only [prabhakar_one_gamma, mul_one, Real.rpow_one] using
    integral_exp_neg_mul_rpow_mul_prabhakar (w := w) hα hβ zero_lt_one hs hw

/-- Half-line integrability of the damped one-parameter Mittag-Leffler kernel for $\alpha > 0$ and
$s > 0$ with $|w| < s^\alpha$. -/
theorem integrableOn_exp_neg_mul_mittagLefflerOne {α w s : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hw : |w| < s ^ α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * mittagLefflerOne α (w * t ^ α)) (Ioi 0) := by
  simpa only [sub_self, Real.rpow_zero, one_mul, mittagLefflerOne_def] using
    integrableOn_exp_neg_mul_rpow_mul_mittagLeffler (w := w) hα zero_lt_one hs hw

/-- Exact Laplace transform of the one-parameter Mittag-Leffler kernel for $\alpha > 0$,
$w \in \mathbb{R}$, and $s > 0$ with $|w| < s^\alpha$. -/
theorem integral_exp_neg_mul_mittagLefflerOne {α w s : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hw : |w| < s ^ α) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * mittagLefflerOne α (w * t ^ α)) =
      s ^ (α - 1) / (s ^ α - w) := by
  simpa only [sub_self, Real.rpow_zero, one_mul, mittagLefflerOne_def] using
    integral_exp_neg_mul_rpow_mul_mittagLeffler (w := w) hα zero_lt_one hs hw

end Real

namespace LaplaceTransform

/-- Unilateral real Laplace transform of the Prabhakar power kernel for $\alpha, \beta, \gamma >
0$ and $s > 0$ with $|w| < s^\alpha$. -/
theorem realLaplaceTransform_rpow_mul_prabhakar {α β γ w s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s) (hw : |w| < s ^ α) :
    realLaplaceTransform (fun t ↦ t ^ (β - 1) * Real.prabhakar α β γ (w * t ^ α)) s =
      s ^ (α * γ - β) / (s ^ α - w) ^ γ := by
  rw [realLaplaceTransform_def]; exact Real.integral_exp_neg_mul_rpow_mul_prabhakar hα hβ hγ hs hw

/-- Unilateral real Laplace transform of the two-parameter Mittag-Leffler power kernel for
$\alpha, \beta > 0$ and $s > 0$ with $|w| < s^\alpha$. -/
theorem realLaplaceTransform_rpow_mul_mittagLeffler {α β w s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (hw : |w| < s ^ α) :
    realLaplaceTransform (fun t ↦ t ^ (β - 1) * Real.mittagLeffler α β (w * t ^ α)) s =
      s ^ (α - β) / (s ^ α - w) := by
  rw [realLaplaceTransform_def]
  exact Real.integral_exp_neg_mul_rpow_mul_mittagLeffler hα hβ hs hw

/-- Unilateral real Laplace transform of the one-parameter Mittag-Leffler kernel for $\alpha > 0$
and $s > 0$ with $|w| < s^\alpha$. -/
theorem realLaplaceTransform_mittagLefflerOne {α w s : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hw : |w| < s ^ α) :
    realLaplaceTransform (fun t ↦ Real.mittagLefflerOne α (w * t ^ α)) s =
      s ^ (α - 1) / (s ^ α - w) := by
  rw [realLaplaceTransform_def]; exact Real.integral_exp_neg_mul_mittagLefflerOne hα hs hw

/-- Unilateral complex Laplace transform at a real frequency $s > 0$ of the Prabhakar power
kernel for $\alpha, \beta, \gamma > 0$ with $|w| < s^\alpha$. -/
theorem laplaceTransform_ofReal_rpow_mul_prabhakar {α β γ w s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s) (hw : |w| < s ^ α) :
    laplaceTransform (fun t ↦ t ^ (β - 1) * Real.prabhakar α β γ (w * t ^ α)) (s : ℂ) =
      ((s ^ (α * γ - β) / (s ^ α - w) ^ γ : ℝ) : ℂ) := by
  rw [laplaceTransform_ofReal, realLaplaceTransform_rpow_mul_prabhakar hα hβ hγ hs hw]

end LaplaceTransform
