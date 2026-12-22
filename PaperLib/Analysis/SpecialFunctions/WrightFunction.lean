module

public import PaperLib.Analysis.Contour.Hankel
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Two-Parameter Complex and Real Wright Special Functions

Develops the complex and real two-parameter Wright generalized hypergeometric function
$$W_{\lambda, \mu}(z) = \sum_{n=0}^\infty \frac{z^n}{n!\,\Gamma(\lambda n + \mu)}$$
for $\mathrm{Re}(\lambda) > -1$: origin and exponential specializations, absolute convergence across
all three parameter regimes ($\mathrm{Re}(\lambda) > 0$, $\lambda = 0$, and
$-1 < \mathrm{Re}(\lambda) \le 0$ via Euler reflection and complex Stirling asymptotics), entireness
on $\mathbb{C}$, $C^\infty$-smoothness on $\mathbb{R}$, termwise differentiation, three-term
parameter recurrences, positivity on $[0, \infty)$, divergence sharpness at the critical threshold
$\lambda = -1$, right half-plane Laplace--Gamma integrals, and Hankel contour integral
representations under standard Lean axioms.

## Main declarations

- `Complex.wrightFn`, `Real.wrightFn`: complex and real two-parameter Wright functions.
- `Complex.wrightFn_zero`, `Complex.wrightFn_zero_left`, `Complex.wrightFn_zero_one`,
  `Complex.ofReal_wrightFn`, `Real.wrightFn_zero`, `Real.wrightFn_zero_left`,
  `Real.wrightFn_zero_one`: origin values, $\lambda = 0$ exponential reductions, and unconditional
  real-to-complex coercion.
- `Complex.summable_pow_mul_norm_Gamma_div_factorial`, `Complex.summable_norm_wrightFn_term`,
  `Complex.hasSum_wrightFn`, `Complex.analyticOnNhd_wrightFn`, `Complex.differentiable_wrightFn`,
  `Complex.hasDerivAt_wrightFn`, `Complex.mul_wrightFn_add_sub_one_mul_wrightFn`: Stirling ratio
  summability, convergence, entireness, termwise derivative, and three-term parameter recurrence
  for $\mathrm{Re}(\lambda) > -1$.
- `Real.summable_norm_wrightFn_term`, `Real.hasSum_wrightFn`, `Real.contDiff_wrightFn`,
  `Real.hasDerivAt_wrightFn`, `Real.mul_wrightFn_add_sub_one_mul_wrightFn`: real convergence,
  $C^\infty$-smoothness, derivative, and recurrence for $\lambda > -1$.
- `Complex.integral_cpow_mul_exp_neg_mul`,
  `Complex.hankelContourIntegral_eq_hankelLogPolarIntegral`,
  `Complex.hankelLogPolarIntegral_congr_of_abs_im_lt_pi`,
  `Complex.hankelContourIntegral_cpow_neg_mul_exp`, `Real.integrableOn_exp_mul_sub_mul_exp`,
  `Real.integral_exp_mul_sub_mul_exp_le`, `Complex.wrightFn_eq_hankelContourIntegral`: right
  half-plane complex Laplace--Gamma integral, log-polar Hankel contour bridges, reciprocal Gamma
  Hankel representation, ray majorants, and Hankel contour representation of $W_{\lambda, \mu}(z)$.
- `Real.wrightFn_pos`, `Real.not_summable_norm_wrightFn_term_neg_one`,
  `Real.not_summable_wrightFn_term_neg_one_two`: positivity on $[0, \infty)$ and critical-line
  divergence at $\lambda = -1$.

## References

* Luciano Abadias, Edgardo Alvarez, Stiven Díaz, *Subordination principle, Wright functions and
  large-time behaviour for the discrete in time fractional diffusion equation*, arXiv:2102.10105
  (2021) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace Complex

/-! ### Complex Wright Function, Origin Value, and Exponential Reduction -/

/-- Two-parameter complex Wright function
$W_{\lambda, \mu}(z) = \sum_{n=0}^\infty \frac{z^n}{n!\,\Gamma(\lambda n + \mu)}$. -/
noncomputable def wrightFn (lam mu z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / ((n.factorial : ℂ) * Complex.Gamma (lam * n + mu))

/-- Series definition of `Complex.wrightFn`. -/
theorem wrightFn_def (lam mu z : ℂ) :
    wrightFn lam mu z = ∑' n : ℕ, z ^ n / ((n.factorial : ℂ) * Complex.Gamma (lam * n + mu)) := by
  rfl

/-- Origin evaluation $W_{\lambda, \mu}(0) = \Gamma(\mu)^{-1}$. -/
@[simp, grind =]
theorem wrightFn_zero (lam mu : ℂ) : wrightFn lam mu 0 = (Complex.Gamma mu)⁻¹ := by
  rw [wrightFn_def, tsum_eq_single 0]
  · simp
  · exact fun n hn ↦ by simp [zero_pow hn]

/-- Exponential specialization at $\lambda = 0$:
$W_{0, \mu}(z) = \mathrm{e}^z / \Gamma(\mu)$. -/
theorem wrightFn_zero_left (mu z : ℂ) : wrightFn 0 mu z = Complex.exp z / Complex.Gamma mu := by
  rw [wrightFn_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_div_const]
  congr 1; ext n
  simp [div_div]

/-- Exponential reduction $W_{0, 1}(z) = \mathrm{e}^z$. -/
@[simp, grind =]
theorem wrightFn_zero_one (z : ℂ) : wrightFn 0 1 z = Complex.exp z := by
  rw [wrightFn_zero_left, Complex.Gamma_one, div_one]

end Complex

namespace Real

/-! ### Real Wright Function, Origin Value, and Exponential Reduction -/

/-- Two-parameter real Wright function $W_{\lambda, \mu}(x)$, defined as the real part of
`Complex.wrightFn` along $\mathbb{R}$. -/
noncomputable def wrightFn (lam mu x : ℝ) : ℝ :=
  (Complex.wrightFn lam mu x).re

/-- Unfolding of `Real.wrightFn` as the real part of `Complex.wrightFn`. -/
theorem wrightFn_def (lam mu x : ℝ) : wrightFn lam mu x = (Complex.wrightFn lam mu x).re := by
  rfl

/-- Real origin evaluation $W_{\lambda, \mu}(0) = \Gamma(\mu)^{-1}$. -/
@[simp, grind =]
theorem wrightFn_zero (lam mu : ℝ) : wrightFn lam mu 0 = (Real.Gamma mu)⁻¹ := by
  rw [wrightFn_def, Complex.ofReal_zero, Complex.wrightFn_zero, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, Complex.ofReal_re]

/-- Real exponential specialization at $\lambda = 0$:
$W_{0, \mu}(x) = \mathrm{e}^x / \Gamma(\mu)$. -/
theorem wrightFn_zero_left (mu x : ℝ) : wrightFn 0 mu x = Real.exp x / Real.Gamma mu := by
  rw [wrightFn_def, Complex.ofReal_zero, Complex.wrightFn_zero_left, ← Complex.ofReal_exp,
    Complex.Gamma_ofReal, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Real exponential reduction $W_{0, 1}(x) = \mathrm{e}^x$. -/
@[simp, grind =]
theorem wrightFn_zero_one (x : ℝ) : wrightFn 0 1 x = Real.exp x := by
  rw [wrightFn_zero_left, Real.Gamma_one, div_one]

end Real

namespace Complex

/-! ### Coercion Bridge, Convergence, Entireness, Derivative, and Recurrence -/

private lemma ofReal_wrightFn_term (lam mu x : ℝ) (n : ℕ) :
    ((x ^ n / ((n.factorial : ℝ) * Real.Gamma (lam * n + mu)) : ℝ) : ℂ) =
      (x : ℂ) ^ n / ((n.factorial : ℂ) * Complex.Gamma ((lam : ℂ) * n + (mu : ℂ))) := by
  have hG : (Real.Gamma (lam * n + mu) : ℂ) = Complex.Gamma ((lam : ℂ) * n + (mu : ℂ)) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast, hG]

/-- Unconditional real-to-complex coercion
`(Real.wrightFn lam mu x : ℂ) = Complex.wrightFn lam mu x` for all `lam mu x : ℝ`. -/
@[simp, norm_cast]
theorem ofReal_wrightFn (lam mu x : ℝ) :
    (Real.wrightFn lam mu x : ℂ) = wrightFn lam mu x := by
  have hval : wrightFn (lam : ℂ) (mu : ℂ) (x : ℂ) =
      ((∑' n : ℕ, x ^ n / ((n.factorial : ℝ) * Real.Gamma (lam * n + mu)) : ℝ) : ℂ) := by
    rw [wrightFn_def, ← funext (ofReal_wrightFn_term lam mu x), Complex.ofReal_tsum]
  rw [Real.wrightFn_def, hval, Complex.ofReal_re]

private lemma abs_arg_le_two_pi_div_three {w : ℂ} (hw_pos : 0 < ‖w‖)
    (hre : -(1 / 2) * ‖w‖ ≤ w.re) : |w.arg| ≤ π - π / 3 := by
  have hcos_eq : Real.cos (π - π / 3) = -(1 / 2) := by
    rw [Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos_le : Real.cos (π - π / 3) ≤ Real.cos |w.arg| := by
    rw [Real.cos_abs, hcos_eq]
    have hmul := Complex.norm_mul_cos_arg w
    rw [← hmul, mul_comm] at hre
    exact le_of_mul_le_mul_left hre hw_pos
  by_contra hlt
  push Not at hlt
  have hanti := Real.strictAntiOn_cos
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ hlt
  linarith

private lemma norm_inv_Gamma_one_sub_le (w : ℂ) (hw : |w.arg| ≤ π - π / 3) (hw0 : w ≠ 0) :
    ‖(Complex.Gamma (1 - w))⁻¹‖ ≤ Real.exp (π * |w.im|) * ‖Complex.Gamma w‖ / π := by
  by_cases hG1 : Complex.Gamma (1 - w) = 0
  · rw [hG1, inv_zero, norm_zero]
    positivity
  · have hw_neg : ∀ m : ℕ, w ≠ -(m : ℂ) := by
      intro m hm
      rcases eq_or_ne m 0 with rfl | hm0
      · exact hw0 (by simpa using hm)
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have harg : w.arg = π :=
          Complex.arg_eq_pi_iff.mpr ⟨by simp [hm, hm_pos], by simp [hm]⟩
        rw [harg, abs_of_pos Real.pi_pos] at hw
        linarith [Real.pi_pos]
    have hGw : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hw_neg
    have href := Complex.Gamma_mul_Gamma_one_sub w
    have hprod_ne : Complex.Gamma w * Complex.Gamma (1 - w) ≠ 0 := mul_ne_zero hGw hG1
    have hsin_ne : Complex.sin (π * w) ≠ 0 := by
      intro hs; rw [hs, div_zero] at href; exact hprod_ne href
    have hinv : (Complex.Gamma (1 - w))⁻¹ = Complex.sin (π * w) * Complex.Gamma w / π := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [eq_div_iff hpi, inv_mul_eq_div, div_eq_iff hG1]
      calc (π : ℂ) = (π / Complex.sin (π * w)) * Complex.sin (π * w) :=
            (div_mul_cancel₀ _ hsin_ne).symm
        _ = Complex.sin (π * w) * Complex.Gamma w * Complex.Gamma (1 - w) := by
            rw [← href]; ring
    have hsin_le : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |w.im|) := by
      rw [Complex.sin, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have h1 : ‖Complex.exp (-(π * w) * I) - Complex.exp (π * w * I)‖ ≤
          Real.exp (π * |w.im|) + Real.exp (π * |w.im|) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.I_re, mul_zero, Complex.mul_im,
            add_zero, Complex.I_im, mul_one, zero_sub, neg_neg]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le
        · rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.I_re, mul_zero, Complex.mul_im, add_zero, Complex.I_im, mul_one, zero_sub]
          calc -(π * w.im) = π * (-w.im) := by ring
            _ ≤ π * |w.im| := mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le
      linarith
    rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    gcongr

/-- Stirling summability of $n \mapsto R^n \|\Gamma(\lambda' n + w_0)\| / n!$ whenever
$\lambda' \neq 0$, $0 \le \mathrm{Re}(\lambda') < 1$, and $R \ge 0$. -/
theorem summable_pow_mul_norm_Gamma_div_factorial {lam' : ℂ} (hlam_ne : lam' ≠ 0)
    (hlam₀ : 0 ≤ lam'.re) (hlam₁ : lam'.re < 1) (w₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ n * ‖Complex.Gamma (lam' * n + w₀)‖ / (n.factorial : ℝ) := by
  let w : ℕ → ℂ := fun n ↦ lam' * n + w₀
  have hnorm_pos : 0 < ‖lam'‖ := norm_pos_iff.mpr hlam_ne
  have hw_tendsto : Tendsto (fun n : ℕ ↦ ‖w n‖) atTop atTop :=
    tendsto_atTop_mono
      (fun n ↦ by
        have h := norm_sub_norm_le (lam' * (n : ℂ)) (-w₀)
        simp only [norm_mul, Complex.norm_natCast, norm_neg, sub_neg_eq_add] at h
        dsimp only [w]; linarith)
      ((tendsto_natCast_atTop_atTop.const_mul_atTop' hnorm_pos).atTop_add
        (tendsto_const_nhds (x := -‖w₀‖)))
  have hfac_st : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * Real.log (n : ℝ) - 3 * (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    filter_upwards [Stirling.tendsto_log_factorial_sub_stirling.eventually
      (Metric.ball_mem_nhds 0 zero_lt_one), eventually_ge_atTop 1] with n hn hn1
    rw [Real.dist_0_eq_abs] at hn
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < n) (by linarith : (n : ℝ) ≤ n + 1)
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hlog2pi : 0 ≤ Real.log (2 * π) / 2 :=
      div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
    have hmul : (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ) + 1 / 2) * Real.log ((n : ℝ) + 1) :=
      (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans (by nlinarith)
    linarith [(abs_lt.mp hn).1]
  let C₁ : ℝ := |Real.log (2 * ‖lam'‖ + 1)|
  let C₂ : ℝ := (‖w₀‖ + 1) * (1 + C₁) + C₁ + (π + 1) * (2 * ‖lam'‖ + 1) +
    |Real.log (2 * π) / 2| + 16
  let K : ℝ := C₂ + 3 + Real.log (R + 1) + Real.log 2
  have hη : 0 < 1 - lam'.re := sub_pos.mpr hlam₁
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      R ^ n * ‖Complex.Gamma (w n)‖ / (n.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
    filter_upwards [eventually_ge_atTop 1, hw_tendsto.eventually_ge_atTop (2 * ‖w₀‖ + 1),
      eventually_ge_atTop (Nat.ceil ‖w₀‖ + 1), hfac_st,
      hlog_top.eventually_ge_atTop (K / (1 - lam'.re))] with n hn1 hwn_ge hwn_up hfac hlogn
    by_cases hG0 : Complex.Gamma (w n) = 0
    · rw [hG0, norm_zero, mul_zero, zero_div]; positivity
    · have hwn_pos : 0 < ‖w n‖ := by linarith [norm_nonneg w₀]
      have harg : |(w n).arg| ≤ π - π / 3 := abs_arg_le_two_pi_div_three hwn_pos (by
        have hre : (w n).re = lam'.re * (n : ℝ) + w₀.re := by simp [w]
        linarith [neg_le_of_abs_le (Complex.abs_re_le_norm w₀),
          mul_nonneg hlam₀ (Nat.cast_nonneg n)])
      have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_lt (s := w n) (δ := π / 3)
        (by positivity) harg (norm_ne_zero_iff.mp hwn_pos.ne')
      have herr : 1 / (12 * Real.sin (π / 3 / 2) ^ 2 * ‖w n‖) ≤ 16 := by
        rw [show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six, div_le_iff₀ (by positivity)]
        nlinarith [show (1 : ℝ) ≤ ‖w n‖ by linarith [norm_nonneg w₀]]
      have hwn_upper : ‖w n‖ ≤ (2 * ‖lam'‖ + 1) * (n : ℝ) := by
        have hn_w0 : ‖w₀‖ ≤ (n : ℝ) :=
          (Nat.le_ceil ‖w₀‖).trans (by exact_mod_cast Nat.le_of_succ_le hwn_up)
        exact (norm_add_le _ _).trans (by simp; nlinarith [norm_nonneg lam'])
      have hlog_wn : Real.log ‖w n‖ ≤ Real.log (n : ℝ) + C₁ := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        exact (Real.log_le_log hwn_pos hwn_upper).trans
          ((Real.log_mul (by positivity) hn_pos.ne').trans_le
            (by linarith [le_abs_self (Real.log (2 * ‖lam'‖ + 1))]))
      have hlog_nn : 0 ≤ Real.log ‖w n‖ := Real.log_nonneg (by linarith [norm_nonneg w₀])
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hlogn_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hterm1 : ((w n).re - 1 / 2) * Real.log ‖w n‖ ≤
          lam'.re * (n : ℝ) * Real.log (n : ℝ) +
            ((‖w₀‖ + 1) * (1 + C₁) + C₁) * (n : ℝ) := by
        have hre_ub : (w n).re - 1 / 2 ≤ lam'.re * (n : ℝ) + (‖w₀‖ + 1) := by
          have hre : (w n).re = lam'.re * (n : ℝ) + w₀.re := by simp [w]
          linarith [Complex.re_le_norm w₀]
        have hmul1 := mul_le_mul hre_ub hlog_wn hlog_nn (by positivity)
        have hC1_nn : 0 ≤ C₁ := abs_nonneg _
        have hp1 := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left hC1_nn hlam₁.le) (Nat.cast_nonneg n)
        have hp2 := mul_le_mul_of_nonneg_left hlogn_le_n (by positivity : 0 ≤ ‖w₀‖ + 1)
        have hp3 := le_mul_of_one_le_right (by positivity : 0 ≤ (‖w₀‖ + 1) * C₁) hn_ge1
        linarith
      have him_arg : -((w n).im * (w n).arg) - (w n).re ≤
          (π + 1) * (2 * ‖lam'‖ + 1) * (n : ℝ) := by
        have h1 : |(w n).im * (w n).arg| ≤ π * ‖w n‖ := by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (Complex.abs_arg_le_pi _) (Complex.abs_im_le_norm _)
            (abs_nonneg _) Real.pi_nonneg
        have h2 := Complex.abs_re_le_norm (w n)
        exact (show -((w n).im * (w n).arg) - (w n).re ≤ (π + 1) * ‖w n‖ by
          linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]).trans
          ((mul_le_mul_of_nonneg_left hwn_upper (by positivity)).trans_eq (by ring))
      have hlogG : Real.log ‖Complex.Gamma (w n)‖ ≤
          lam'.re * (n : ℝ) * Real.log (n : ℝ) + C₂ * (n : ℝ) := by
        have h2pi := (le_abs_self (Real.log (2 * π) / 2)).trans
          (le_mul_of_one_le_right (abs_nonneg _) hn_ge1)
        dsimp only [C₂]; linarith [(abs_lt.mp hst).2]
      have hdom : K * (n : ℝ) ≤ (1 - lam'.re) * (n : ℝ) * Real.log (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlogn (mul_nonneg hη.le (Nat.cast_nonneg n))
        calc K * (n : ℝ) = ((1 - lam'.re) * (n : ℝ)) * (K / (1 - lam'.re)) := by
              field_simp [hη.ne']
          _ ≤ (1 - lam'.re) * (n : ℝ) * Real.log (n : ℝ) := by linear_combination hmul
      have hG_pos : 0 < ‖Complex.Gamma (w n)‖ := norm_pos_iff.mpr hG0
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
      have hexp_le :
          (R + 1) ^ n * ‖Complex.Gamma (w n)‖ / (n.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
        rw [div_le_iff₀ hfac_pos, ← Real.exp_log (by positivity : 0 < (R + 1) ^ n),
          ← Real.exp_log hG_pos, ← Real.exp_log hfac_pos, ← Real.exp_add, Real.log_pow,
          show (1 / 2 : ℝ) ^ n = Real.exp (-(n : ℝ) * Real.log 2) by
            rw [one_div, inv_pow, ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ n),
              Real.log_pow, ← Real.exp_neg, neg_mul], ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp only [K] at hdom; linarith)
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hR (by linarith) n) hG_pos.le) hfac_pos.le).trans hexp_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ hN (k + N) (Nat.le_add_left N k))
    (summable_geometric_two.comp_injective (add_left_injective N))

/-- When $\mathrm{Re}(\lambda) > -1$, the general term of `Complex.wrightFn lam mu z` is
norm-summable for all $\mu, z \in \mathbb{C}$. -/
theorem summable_norm_wrightFn_term {lam : ℂ} (hlam : -1 < lam.re) (mu z : ℂ) :
    Summable fun n : ℕ ↦ ‖z ^ n / ((n.factorial : ℂ) * Complex.Gamma (lam * n + mu))‖ := by
  by_cases hpos : 0 < lam.re
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (Complex.summable_pow_div_norm_Gamma hpos mu (norm_nonneg z))
    rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast]
    by_cases hG : Complex.Gamma (lam * n + mu) = 0
    · rw [hG, norm_zero, mul_zero, div_zero]
    · exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) n) (norm_pos_iff.mpr hG)
        (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast n.factorial_pos))
  · push Not at hpos
    rcases eq_or_ne lam 0 with rfl | hne
    · refine ((Real.summable_pow_div_factorial ‖z‖).mul_left ‖(Complex.Gamma mu)⁻¹‖).congr
        fun n ↦ by
          rw [zero_mul, zero_add, norm_div, norm_pow, norm_mul, Complex.norm_natCast, norm_inv]
          ring
    · let lam' : ℂ := -lam; let w₀ : ℂ := 1 - mu
      have hlam'_ne : lam' ≠ 0 := neg_ne_zero.mpr hne
      let R : ℝ := ‖z‖ * Real.exp (π * |lam'.im|)
      have hmaj := (summable_pow_mul_norm_Gamma_div_factorial hlam'_ne (by simp [lam', hpos])
        (by simp [lam']; linarith) w₀ (R := R) (by positivity)).mul_left
        (Real.exp (π * |w₀.im|) / π)
      have hw_tendsto : Tendsto (fun n : ℕ ↦ ‖lam' * (n : ℂ) + w₀‖) atTop atTop :=
        tendsto_atTop_mono
          (fun n ↦ by
            have h := norm_sub_norm_le (lam' * (n : ℂ)) (-w₀)
            simp only [norm_mul, Complex.norm_natCast, norm_neg, sub_neg_eq_add] at h
            linarith)
          ((tendsto_natCast_atTop_atTop.const_mul_atTop'
            (norm_pos_iff.mpr hlam'_ne)).atTop_add (tendsto_const_nhds (x := -‖w₀‖)))
      have hev : ∀ᶠ n : ℕ in atTop,
          ‖z ^ n / ((n.factorial : ℂ) * Complex.Gamma (lam * n + mu))‖ ≤
            (Real.exp (π * |w₀.im|) / π) *
              (R ^ n * ‖Complex.Gamma (lam' * n + w₀)‖ / (n.factorial : ℝ)) := by
        filter_upwards [hw_tendsto.eventually_ge_atTop (2 * ‖w₀‖ + 1)] with n hwn_ge
        set w := lam' * (n : ℂ) + w₀
        have hw_pos : 0 < ‖w‖ := by linarith [norm_nonneg w₀]
        have harg : |w.arg| ≤ π - π / 3 := abs_arg_le_two_pi_div_three hw_pos (by
          have hre : w.re = lam'.re * (n : ℝ) + w₀.re := by simp [w]
          have hnn : 0 ≤ lam'.re * (n : ℝ) :=
            mul_nonneg (by simp [lam', hpos]) (Nat.cast_nonneg n)
          linarith [neg_le_of_abs_le (Complex.abs_re_le_norm w₀)])
        have href := norm_inv_Gamma_one_sub_le w harg (norm_ne_zero_iff.mp hw_pos.ne')
        have him : |w.im| ≤ |lam'.im| * (n : ℝ) + |w₀.im| := by
          rw [show w.im = lam'.im * (n : ℝ) + w₀.im by simp [w]]
          exact (abs_add_le _ _).trans (by rw [abs_mul, Nat.abs_cast])
        have hexp_im : Real.exp (π * |w.im|) ≤
            Real.exp (π * |w₀.im|) * (Real.exp (π * |lam'.im|)) ^ n := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        rw [show lam * (n : ℂ) + mu = 1 - w by dsimp only [w, lam', w₀]; ring,
          norm_div, norm_pow, norm_mul, Complex.norm_natCast, div_mul_eq_div_div,
          div_eq_mul_inv (‖z‖ ^ n / _), ← norm_inv]
        exact (mul_le_mul_of_nonneg_left href (by positivity)).trans
          ((by gcongr : (‖z‖ ^ n / (n.factorial : ℝ)) *
              (Real.exp (π * |w.im|) * ‖Complex.Gamma w‖ / π) ≤
              (‖z‖ ^ n / (n.factorial : ℝ)) * ((Real.exp (π * |w₀.im|) *
              (Real.exp (π * |lam'.im|)) ^ n) * ‖Complex.Gamma w‖ / π)).trans_eq
            (by dsimp only [R]; rw [mul_pow]; ring))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      rw [← summable_nat_add_iff N]
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ hN (k + N) (Nat.le_add_left N k)) (hmaj.comp_injective (add_left_injective N))

/-- When $\mathrm{Re}(\lambda) > -1$, the Wright series sums to `Complex.wrightFn lam mu z`. -/
theorem hasSum_wrightFn {lam : ℂ} (hlam : -1 < lam.re) (mu z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / ((n.factorial : ℂ) * Complex.Gamma (lam * n + mu)))
      (wrightFn lam mu z) := by
  exact (summable_norm_wrightFn_term hlam mu z).of_norm.hasSum

/-- When $\mathrm{Re}(\lambda) > -1$, `Complex.wrightFn lam mu` is complex-analytic on
$\mathbb{C}$. -/
theorem analyticOnNhd_wrightFn {lam : ℂ} (hlam : -1 < lam.re) (mu : ℂ) :
    AnalyticOnNhd ℂ (wrightFn lam mu) Set.univ := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
    ((n.factorial : ℂ) * Complex.Gamma (lam * n + mu))⁻¹
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_summable_norm ?_
    refine (summable_norm_wrightFn_term hlam mu (r.val : ℂ)).congr fun n ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg r.val_nonneg, div_eq_inv_mul]
    rfl
  have hp : HasFPowerSeriesOnBall (wrightFn lam mu) p 0 ⊤ := by
    have h0 := p.hasFPowerSeriesOnBall (by simp [hrad])
    rw [hrad] at h0
    refine h0.congr fun z _ ↦ ?_
    rw [FormalMultilinearSeries.sum, wrightFn_def]
    congr 1; ext n; dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_eq_inv_mul]
  exact fun _ _ ↦ hp.analyticAt_of_mem (by simp)

/-- When $\mathrm{Re}(\lambda) > -1$, `Complex.wrightFn lam mu` is entire on $\mathbb{C}$. -/
theorem differentiable_wrightFn {lam : ℂ} (hlam : -1 < lam.re) (mu : ℂ) :
    Differentiable ℂ (wrightFn lam mu) := by
  exact fun z ↦ (analyticOnNhd_wrightFn hlam mu z (mem_univ z)).differentiableAt

/-- Termwise complex derivative $\frac{\mathrm{d}}{\mathrm{d}z} W_{\lambda, \mu}(z) =
W_{\lambda, \lambda + \mu}(z)$ for $\mathrm{Re}(\lambda) > -1$. -/
theorem hasDerivAt_wrightFn {lam : ℂ} (hlam : -1 < lam.re) (mu z : ℂ) :
    HasDerivAt (wrightFn lam mu) (wrightFn lam (lam + mu) z) z := by
  let R : ℝ := ‖z‖ + 1
  let c : ℕ → ℂ := fun n ↦ ((n.factorial : ℂ) * Complex.Gamma (lam * n + mu))⁻¹
  have hd := hasSum_deriv_of_summable_norm (summable_norm_wrightFn_term hlam mu (R : ℂ))
    (F := fun n w ↦ c n * w ^ n) (U := Metric.ball 0 R)
    (fun n ↦ ((differentiable_pow n).const_mul (c n)).differentiableOn) Metric.isOpen_ball
    (fun n w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw
      dsimp only [c]
      rw [norm_mul, norm_div, norm_pow, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
      gcongr)
    (z := z) (by simp [R])
  have hfun : wrightFn lam mu = fun w ↦ ∑' n : ℕ, c n * w ^ n := by
    ext w; rw [wrightFn_def]; congr 1; ext n; dsimp only [c]; rw [div_eq_inv_mul]
  have hsum : HasSum (fun n : ℕ ↦ deriv (fun w ↦ c n * w ^ n) z)
      (wrightFn lam (lam + mu) z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, mul_one, deriv_const, sub_zero]
    refine (hasSum_wrightFn hlam (lam + mu) z).congr_fun fun n ↦ ?_
    have hd_n : deriv (fun w : ℂ ↦ c (n + 1) * w ^ (n + 1)) z =
        c (n + 1) * (((n + 1 : ℕ) : ℂ) * z ^ n) := by simp
    rw [hd_n]; dsimp only [c]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul,
      show lam * ((n + 1 : ℕ) : ℂ) + mu = lam * (n : ℂ) + (lam + mu) by push_cast; ring]
    field_simp [hfac, hn1]
  rw [← hfun] at hd
  rw [← hd.unique hsum]
  exact (differentiable_wrightFn hlam mu z).hasDerivAt

/-- Three-term parameter recurrence $\lambda z W_{\lambda, \lambda + \mu}(z) +
(\mu - 1) W_{\lambda, \mu}(z) = W_{\lambda, \mu - 1}(z)$ for $\mathrm{Re}(\lambda) > -1$. -/
theorem mul_wrightFn_add_sub_one_mul_wrightFn {lam : ℂ} (hlam : -1 < lam.re) (mu z : ℂ) :
    lam * z * wrightFn lam (lam + mu) z + (mu - 1) * wrightFn lam mu z =
      wrightFn lam (mu - 1) z := by
  have hs₁ := (summable_norm_wrightFn_term hlam (lam + mu) z).of_norm
  have hs₂ := (summable_norm_wrightFn_term hlam mu z).of_norm
  have hs₃ := (summable_norm_wrightFn_term hlam (mu - 1) z).of_norm
  rw [wrightFn_def, wrightFn_def, hs₂.tsum_eq_zero_add, wrightFn_def, hs₃.tsum_eq_zero_add]
  have h0 :
      (mu - 1) * (z ^ 0 / (((0 : ℕ).factorial : ℂ) * Complex.Gamma (lam * (0 : ℕ) + mu))) =
        z ^ 0 / (((0 : ℕ).factorial : ℂ) * Complex.Gamma (lam * (0 : ℕ) + (mu - 1))) := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero,
      zero_add, one_div]
    simpa [sub_add_cancel] using
      (Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (mu - 1)).symm
  have htail₁ : Summable fun n : ℕ ↦ (lam * z) *
      (z ^ n / ((n.factorial : ℂ) * Complex.Gamma (lam * (n : ℂ) + (lam + mu)))) :=
    hs₁.mul_left (lam * z)
  have htail₂ : Summable fun n : ℕ ↦ (mu - 1) *
      (z ^ (n + 1) /
        (((n + 1).factorial : ℂ) * Complex.Gamma (lam * ((n + 1 : ℕ) : ℂ) + mu))) :=
    (hs₂.comp_injective (add_left_injective 1)).mul_left (mu - 1)
  rw [mul_add, h0, ← tsum_mul_left, ← tsum_mul_left, add_left_comm, ← htail₁.tsum_add htail₂,
    add_right_inj]
  refine tsum_congr fun n ↦ ?_
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
    (lam * ((n + 1 : ℕ) : ℂ) + (mu - 1))
  rw [show lam * ((n + 1 : ℕ) : ℂ) + (mu - 1) + 1 =
    lam * ((n + 1 : ℕ) : ℂ) + mu by ring] at hG
  have hG' : (lam * ((n + 1 : ℕ) : ℂ) + (mu - 1)) /
      Complex.Gamma (lam * ((n + 1 : ℕ) : ℂ) + mu) =
      1 / Complex.Gamma (lam * ((n + 1 : ℕ) : ℂ) + (mu - 1)) := by
    simpa [div_eq_mul_inv] using hG.symm
  rw [show lam * (n : ℂ) + (lam + mu) = lam * ((n + 1 : ℕ) : ℂ) + mu by push_cast; ring,
    Nat.factorial_succ, Nat.cast_mul, pow_succ']
  calc lam * z * (z ^ n / ((n.factorial : ℂ) * Complex.Gamma (lam * ((n + 1 : ℕ) : ℂ) + mu))) +
        (mu - 1) * (z * z ^ n /
          ((((n + 1 : ℕ) : ℂ) * n.factorial) * Complex.Gamma (lam * ((n + 1 : ℕ) : ℂ) + mu)))
      = (z * z ^ n / (((n + 1 : ℕ) : ℂ) * n.factorial)) *
          ((lam * ((n + 1 : ℕ) : ℂ) + (mu - 1)) /
            Complex.Gamma (lam * ((n + 1 : ℕ) : ℂ) + mu)) := by
        field_simp [hfac, hn1]
    _ = _ := by rw [hG']; ring

end Complex

namespace Real

/-! ### Real Convergence, Smoothness, Derivative, Recurrence, Positivity, and Sharpness -/

/-- When $\lambda > -1$, the real Wright general term is norm-summable. -/
theorem summable_norm_wrightFn_term {lam : ℝ} (hlam : -1 < lam) (mu x : ℝ) :
    Summable fun n : ℕ ↦ ‖x ^ n / ((n.factorial : ℝ) * Real.Gamma (lam * n + mu))‖ := by
  refine (Complex.summable_norm_wrightFn_term (lam := (lam : ℂ))
    (by simpa using hlam) mu x).congr fun n ↦ ?_
  rw [← Complex.ofReal_wrightFn_term, Complex.norm_real]

/-- When $\lambda > -1$, the real Wright series sums to `Real.wrightFn lam mu x`. -/
theorem hasSum_wrightFn {lam : ℝ} (hlam : -1 < lam) (mu x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / ((n.factorial : ℝ) * Real.Gamma (lam * n + mu)))
      (wrightFn lam mu x) := by
  refine Complex.hasSum_ofReal.mp ?_
  rw [Complex.ofReal_wrightFn]
  exact (Complex.hasSum_wrightFn (lam := (lam : ℂ)) (by simpa using hlam) mu x).congr_fun
    (Complex.ofReal_wrightFn_term lam mu x)

/-- When $\lambda > -1$, `Real.wrightFn lam mu` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_wrightFn {lam : ℝ} (hlam : -1 < lam) (mu : ℝ) :
    ContDiff ℝ ∞ (wrightFn lam mu) := by
  have hc : ContDiff ℝ ∞ (Complex.wrightFn (lam : ℂ) (mu : ℂ)) :=
    (contDiff_iff_contDiffAt.mpr fun z ↦
      (Complex.analyticOnNhd_wrightFn (lam := (lam : ℂ)) (by simpa using hlam) mu z
        (mem_univ z)).contDiffAt).restrict_scalars ℝ
  exact Complex.reCLM.contDiff.comp (hc.comp Complex.ofRealCLM.contDiff)

/-- Real derivative $\frac{\mathrm{d}}{\mathrm{d}x} W_{\lambda, \mu}(x) =
W_{\lambda, \lambda + \mu}(x)$ for $\lambda > -1$. -/
theorem hasDerivAt_wrightFn {lam : ℝ} (hlam : -1 < lam) (mu x : ℝ) :
    HasDerivAt (wrightFn lam mu) (wrightFn lam (lam + mu) x) x := by
  have hc :=
    (Complex.hasDerivAt_wrightFn (lam := (lam : ℂ)) (by simpa using hlam) mu x).comp_ofReal
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
  have hrhs : Complex.wrightFn (lam : ℂ) ((lam : ℂ) + (mu : ℂ)) (x : ℂ) =
      ((wrightFn lam (lam + mu) x : ℝ) : ℂ) := by push_cast; rfl
  change Complex.reCLM _ = _
  rw [hrhs]
  exact Complex.ofReal_re _

/-- Real three-term parameter recurrence $\lambda x W_{\lambda, \lambda + \mu}(x) +
(\mu - 1) W_{\lambda, \mu}(x) = W_{\lambda, \mu - 1}(x)$ for $\lambda > -1$. -/
theorem mul_wrightFn_add_sub_one_mul_wrightFn {lam : ℝ} (hlam : -1 < lam) (mu x : ℝ) :
    lam * x * wrightFn lam (lam + mu) x + (mu - 1) * wrightFn lam mu x =
      wrightFn lam (mu - 1) x := by
  apply Complex.ofReal_injective; push_cast
  simpa using Complex.mul_wrightFn_add_sub_one_mul_wrightFn (lam := (lam : ℂ))
    (by simpa using hlam) mu x

/-- Strict positivity $W_{\lambda, \mu}(x) > 0$ for $\lambda \ge 0$, $\mu > 0$, and $x \ge 0$. -/
theorem wrightFn_pos {lam mu x : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hx : 0 ≤ x) :
    0 < wrightFn lam mu x := by
  have hsum := hasSum_wrightFn (by linarith : -1 < lam) mu x
  rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add]
  have h0 : 0 < x ^ 0 / (((0 : ℕ).factorial : ℝ) * Real.Gamma (lam * (0 : ℕ) + mu)) := by
    simp [Real.Gamma_pos_of_pos hmu]
  have htail : 0 ≤ ∑' n : ℕ, x ^ (n + 1) /
      (((n + 1).factorial : ℝ) * Real.Gamma (lam * ((n + 1 : ℕ) : ℝ) + mu)) :=
    tsum_nonneg fun n ↦ div_nonneg (pow_nonneg hx _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le)
  linarith

private lemma factorial_mul_abs_Gamma_neg_add_half (n : ℕ) :
    0 < (n.factorial : ℝ) * |Real.Gamma ((-1 : ℝ) * (n : ℝ) + 1 / 2)| ∧
      (n.factorial : ℝ) * |Real.Gamma ((-1 : ℝ) * (n : ℝ) + 1 / 2)| ≤
        Real.Gamma (1 / 2) * ((n : ℝ) + 1) := by
  have hGhalf : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  induction n with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero, zero_add,
      mul_one]
    exact ⟨abs_pos.mpr hGhalf.ne', (abs_of_pos hGhalf).le⟩
  | succ n ih =>
    obtain ⟨hpos, hle⟩ := ih
    set z : ℝ := (-1 : ℝ) * ((n + 1 : ℕ) : ℝ) + 1 / 2
    have hz_eq : z = -((n : ℝ) + 1 / 2) := by dsimp only [z]; push_cast; ring
    have hz_neg : z < 0 := by rw [hz_eq]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hz1 : z + 1 = (-1 : ℝ) * (n : ℝ) + 1 / 2 := by dsimp only [z]; push_cast; ring
    have hGrec : Real.Gamma ((-1 : ℝ) * (n : ℝ) + 1 / 2) = z * Real.Gamma z := by
      rw [← hz1, Real.Gamma_add_one hz_neg.ne]
    have hGz_ne : Real.Gamma z ≠ 0 := by
      intro h0
      rw [hGrec, h0, mul_zero, abs_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (n + 1).factorial_pos
    refine ⟨mul_pos hfac_pos (abs_pos.mpr hGz_ne), ?_⟩
    have habs : |Real.Gamma ((-1 : ℝ) * (n : ℝ) + 1 / 2)| =
        ((n : ℝ) + 1 / 2) * |Real.Gamma z| := by
      rw [hGrec, abs_mul, hz_eq, abs_neg, abs_of_pos (by positivity)]
    have hstep : ((n : ℝ) + 1 / 2) * (((n + 1).factorial : ℝ) * |Real.Gamma z|) =
        ((n : ℝ) + 1) * ((n.factorial : ℝ) * |Real.Gamma ((-1 : ℝ) * (n : ℝ) + 1 / 2)|) := by
      rw [habs, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hsq : ((n : ℝ) + 1) * (Real.Gamma (1 / 2) * ((n : ℝ) + 1)) ≤
        ((n : ℝ) + 1 / 2) * (Real.Gamma (1 / 2) * (((n + 1 : ℕ) : ℝ) + 1)) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 2)
    calc ((n : ℝ) + 1 / 2) * (((n + 1).factorial : ℝ) * |Real.Gamma z|)
        = ((n : ℝ) + 1) * ((n.factorial : ℝ) *
            |Real.Gamma ((-1 : ℝ) * (n : ℝ) + 1 / 2)|) := hstep
      _ ≤ ((n : ℝ) + 1) * (Real.Gamma (1 / 2) * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ ((n : ℝ) + 1 / 2) * (Real.Gamma (1 / 2) * (((n + 1 : ℕ) : ℝ) + 1)) := hsq

/-- Sharpness of $-1 < \lambda$: at $\lambda = -1$, $\mu = 1 / 2$, and $x = 1$, the Wright
series fails to be norm-summable by comparison with the harmonic series. -/
theorem not_summable_norm_wrightFn_term_neg_one :
    ¬ Summable fun n : ℕ ↦
      ‖(1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma ((-1 : ℝ) * n + 1 / 2))‖ := by
  intro hs
  have hGhalf : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hmaj : Summable fun n : ℕ ↦ (Real.Gamma (1 / 2))⁻¹ * (((n + 1 : ℕ) : ℝ))⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs
    obtain ⟨hpos, hle⟩ := factorial_mul_abs_Gamma_neg_add_half n
    rw [one_pow, Real.norm_eq_abs, abs_div, abs_one, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n.factorial)]
    calc (Real.Gamma (1 / 2))⁻¹ * (((n + 1 : ℕ) : ℝ))⁻¹
        = 1 / (Real.Gamma (1 / 2) * ((n : ℝ) + 1)) := by push_cast; field_simp
      _ ≤ 1 / ((n.factorial : ℝ) * |Real.Gamma ((-1 : ℝ) * (n : ℝ) + 1 / 2)|) :=
          one_div_le_one_div_of_le hpos hle
  have hshift : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹ :=
    (hmaj.mul_left (Real.Gamma (1 / 2))).congr fun n ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ hGhalf.ne', one_mul]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hshift)

/-- Sharpness of entireness at $\lambda = -1$: at $\lambda = -1$, $\mu = 1 / 2$, and $x = 2$,
the Wright series diverges (its terms do not even tend to $0$). -/
theorem not_summable_wrightFn_term_neg_one_two :
    ¬ Summable fun n : ℕ ↦
      (2 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma ((-1 : ℝ) * n + 1 / 2)) := by
  intro hs
  have hGhalf : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hlim := hs.norm.tendsto_atTop_zero
  have hlb : ∀ n : ℕ, (Real.Gamma (1 / 2))⁻¹ ≤
      ‖(2 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma ((-1 : ℝ) * n + 1 / 2))‖ := by
    intro n
    obtain ⟨hpos, hle⟩ := factorial_mul_abs_Gamma_neg_add_half n
    have hn2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      have hnat : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n.factorial)]
    calc (Real.Gamma (1 / 2))⁻¹
        = ((n : ℝ) + 1) / (Real.Gamma (1 / 2) * ((n : ℝ) + 1)) := by
          field_simp [hGhalf.ne']
      _ ≤ (2 : ℝ) ^ n / (Real.Gamma (1 / 2) * ((n : ℝ) + 1)) := by gcongr
      _ ≤ (2 : ℝ) ^ n / ((n.factorial : ℝ) * |Real.Gamma ((-1 : ℝ) * (n : ℝ) + 1 / 2)|) :=
          div_le_div_of_nonneg_left (by positivity) hpos hle
  have hle0 : (Real.Gamma (1 / 2))⁻¹ ≤ 0 :=
    ge_of_tendsto' hlim hlb
  linarith [inv_pos.mpr hGhalf]

/-! ### Complex Laplace--Gamma Integral and Log-Polar Ray Majorants -/

/-- Integrability of $u \mapsto \exp(\gamma u - c \mathrm{e}^u)$ on $(a, \infty)$ for $c > 0$
and $\gamma > 0$. -/
theorem integrableOn_exp_mul_sub_mul_exp {a c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (γ * u - c * Real.exp u)) (Ioi a) := by
  let g : ℝ → ℝ := fun r ↦ r ^ (γ - 1) * Real.exp (-c * r)
  have himg : Real.exp '' Ioi a = Ioi (Real.exp a) := by simp
  have hsub : Ioi (Real.exp a) ⊆ Ioi 0 := Ioi_subset_Ioi (Real.exp_pos a).le
  have hpull : (fun u : ℝ ↦ Real.exp (γ * u - c * Real.exp u)) =
      fun u : ℝ ↦ |Real.exp u| • g (Real.exp u) := by
    ext u; dsimp only [g]
    rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos u),
      Real.log_exp, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hg_int : IntegrableOn g (Ioi 0) := by
    simpa [g] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < γ - 1)
      zero_lt_one hc
  rw [hpull]
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn g).mp
    (himg.symm ▸ hg_int.mono_set hsub)

/-- Upper Gamma bound $\int_a^\infty \exp(\gamma u - c \mathrm{e}^u)\,\mathrm{d}u \le
\Gamma(\gamma) c^{-\gamma}$ for $c > 0$ and $\gamma > 0$. -/
theorem integral_exp_mul_sub_mul_exp_le {a c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∫ u in Ioi a, Real.exp (γ * u - c * Real.exp u) ≤ Real.Gamma γ * c ^ (-γ) := by
  let g : ℝ → ℝ := fun r ↦ r ^ (γ - 1) * Real.exp (-c * r)
  have himg : Real.exp '' Ioi a = Ioi (Real.exp a) := by simp
  have hsub : Ioi (Real.exp a) ⊆ Ioi 0 := Ioi_subset_Ioi (Real.exp_pos a).le
  have hpull : (fun u : ℝ ↦ Real.exp (γ * u - c * Real.exp u)) =
      fun u : ℝ ↦ |Real.exp u| • g (Real.exp u) := by
    ext u; dsimp only [g]
    rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos u),
      Real.log_exp, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hg_int : IntegrableOn g (Ioi 0) := by
    simpa [g] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < γ - 1)
      zero_lt_one hc
  have hval : ∫ r in Ioi (0 : ℝ), g r = Real.Gamma γ * c ^ (-γ) := by
    simpa [g, mul_comm] using
      integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := γ - 1) (b := c) zero_lt_one (by linarith) hc
  rw [hpull, ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn g, himg, ← hval]
  refine setIntegral_mono_set hg_int ?_ (Eventually.of_forall hsub)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _) (Real.exp_pos _).le

end Real

namespace Complex

/-- **Complex Laplace--Gamma integral on the open right half-plane**: for $\mathrm{Re}(w) > -1$
and $\mathrm{Re}(z) > 0$,
$$\int_0^\infty s^w \mathrm{e}^{-s z}\,\mathrm{d}s = \Gamma(w + 1)\,z^{-(w + 1)}.$$ -/
theorem integral_cpow_mul_exp_neg_mul {w z : ℂ} (hw : -1 < w.re) (hz : 0 < z.re) :
    (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ w * Complex.exp (-(s : ℂ) * z)) =
      Complex.Gamma (w + 1) * z ^ (-(w + 1)) := by
  let U : Set ℂ := {ζ : ℂ | 0 < ζ.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    change 0 < z₁.re at hz₁; change 0 < z₂.re at hz₂
    change 0 < (a • z₁ + b • z₂).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; linarith
    · nlinarith
  let L : ℂ → ℂ := fun ζ ↦ ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ w * Complex.exp (-(s : ℂ) * ζ)
  let R : ℂ → ℂ := fun ζ ↦ Complex.Gamma (w + 1) * ζ ^ (-(w + 1))
  have hcpow_cont : ContinuousOn (fun s : ℝ ↦ (s : ℂ) ^ w) (Ioi 0) := fun s hs ↦
    ((differentiableAt_id.cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hs)))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hF_meas : ∀ ζ : ℂ, AEStronglyMeasurable
      (fun s : ℝ ↦ (s : ℂ) ^ w * Complex.exp (-(s : ℂ) * ζ)) (volume.restrict (Ioi 0)) :=
    fun ζ ↦ (hcpow_cont.mul ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.neg).mul continuous_const)).continuousOn)).aestronglyMeasurable
      measurableSet_Ioi
  have hL_an : AnalyticOnNhd ℂ L U := by
    refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) hU_open
    have hz₀_pos : 0 < z₀.re := hz₀
    set c := z₀.re / 2; have hc : 0 < c := half_pos hz₀_pos
    have hbd_int : IntegrableOn (fun s : ℝ ↦ s ^ (w.re + 1) * Real.exp (-c * s)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < w.re + 1)
        zero_lt_one hc
    have hdom_int : IntegrableOn (fun s : ℝ ↦ s ^ w.re * Real.exp (-z₀.re * s)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hw zero_lt_one hz₀_pos
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun ζ s ↦ (s : ℂ) ^ w * Complex.exp (-(s : ℂ) * ζ))
      (F' := fun ζ s ↦ -(s : ℂ) * ((s : ℂ) ^ w * Complex.exp (-(s : ℂ) * ζ)))
      (bound := fun s ↦ s ^ (w.re + 1) * Real.exp (-c * s))
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz₀_pos))
      (Eventually.of_forall hF_meas) ?_
      ((Complex.continuous_ofReal.neg.continuousOn.aestronglyMeasurable measurableSet_Ioi).mul
        (hF_meas z₀)) ?_ hbd_int ?_
    · exact hd.2.differentiableAt.differentiableWithinAt
    · refine hdom_int.mono' (hF_meas z₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := mem_Ioi.mp hs
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs_pos, Complex.norm_exp]
      exact le_of_eq (by simp [Complex.mul_re, mul_comm])
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs ζ hζ
      have hs_pos : 0 < s := mem_Ioi.mp hs
      have hζ_gt : c < ζ.re := hζ
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hs_pos, Complex.norm_exp,
        show s * (s ^ w.re * Real.exp ((-(s : ℂ) * ζ).re)) =
          s ^ (w.re + 1) * Real.exp (-ζ.re * s) by
          rw [← mul_assoc, ← Real.rpow_one_add' hs_pos.le (by linarith), add_comm 1 w.re]
          simp [Complex.mul_re, mul_comm]]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _ ζ _
      exact ((((hasDerivAt_id ζ).const_mul (-(s : ℂ)) |>.congr_deriv (mul_one _)).cexp).const_mul
        ((s : ℂ) ^ w)).congr_deriv (by dsimp only [id]; ring)
  have hR_an : AnalyticOnNhd ℂ R U := DifferentiableOn.analyticOnNhd (fun ζ hζ ↦
    ((differentiableAt_id.cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl hζ))).const_mul _).differentiableWithinAt) hU_open
  have hreal : ∀ r : ℝ, 0 < r → L (r : ℂ) = R (r : ℂ) := by
    intro r hr
    have hI := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := w + 1) (by simp; linarith) hr
    have hcongr : L (r : ℂ) =
        ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ ((w + 1) - 1) * Complex.exp (-((r : ℂ) * (s : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        rw [add_sub_cancel_right, neg_mul, mul_comm (s : ℂ) (r : ℂ)]
    dsimp only [R]
    rw [hcongr, hI, one_div, Complex.inv_cpow_ofReal_nonneg hr.le, ← Complex.cpow_neg, mul_comm]
  let xseq : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hlim_seq : Tendsto (fun n : ℕ ↦ (xseq n : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h1 : Tendsto xseq atTop (𝓝 1) := by
        simpa [xseq, add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      exact ((Complex.continuous_ofReal.tendsto 1).comp h1).congr fun _ ↦ rfl
    · simp only [xseq, mem_compl_iff, mem_singleton_iff]
      exact Complex.ofReal_ne_one.mpr
        (ne_of_gt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (1 : ℂ), (L ζ - R ζ) = 0 :=
    hlim_seq.frequently <| Frequently.of_forall fun n ↦
      sub_eq_zero.mpr (hreal (xseq n) (by dsimp only [xseq]; positivity))
  exact sub_eq_zero.mp <| (hL_an.sub hR_an).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hU_conv.isPreconnected (by change (0 : ℝ) < (1 : ℂ).re; simp) hfreq hz

/-! ### Hankel Contour Representations of Reciprocal Gamma and Wright Functions -/

private lemma exp_add_mul_I_eq_hankelRayPoint (u φ : ℝ) :
    Complex.exp ((u : ℂ) + (φ : ℂ) * I) = PaperLib.Complex.hankelRayPoint φ (Real.exp u) := by
  rw [PaperLib.Complex.hankelRayPoint_def, Complex.exp_add, Complex.ofReal_exp, mul_comm I]

private lemma image_exp_Ioi_log {κ : ℝ} (hκ : 0 < κ) :
    Real.exp '' Ioi (Real.log κ) = Ioi κ := by
  ext r; simp only [mem_image, mem_Ioi]
  refine ⟨?_, fun hr ↦ ⟨Real.log r, Real.log_lt_log hκ hr, Real.exp_log (hκ.trans hr)⟩⟩
  rintro ⟨u, hu, rfl⟩
  simpa [Real.exp_log hκ] using Real.exp_lt_exp.mpr hu

/-- Log-polar change of variables $\sigma = \mathrm{e}^\zeta$ expressing
`PaperLib.Complex.hankelContourIntegral` in terms of `Complex.hankelLogPolarIntegral`. -/
theorem hankelContourIntegral_eq_hankelLogPolarIntegral {θ κ : ℝ} (hκ : 0 < κ)
    (hθ₀ : 0 ≤ θ) (F : ℂ → ℂ) :
    PaperLib.Complex.hankelContourIntegral θ κ F =
      hankelLogPolarIntegral (Real.log κ) θ (fun ζ ↦ Complex.exp ζ * F (Complex.exp ζ)) := by
  set a := Real.log κ
  have hexpa : Real.exp a = κ := Real.exp_log hκ
  have hray : ∀ φ : ℝ,
      ∫ r in Ici κ, PaperLib.Complex.hankelRayTangent φ •
        F (PaperLib.Complex.hankelRayPoint φ r) =
      ∫ u in Ioi a, Complex.exp ((u : ℂ) + (φ : ℂ) * I) *
        F (Complex.exp ((u : ℂ) + (φ : ℂ) * I)) := by
    intro φ
    rw [integral_Ici_eq_integral_Ioi, ← image_exp_Ioi_log hκ,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, smul_eq_mul, ← mul_assoc,
      PaperLib.Complex.hankelRayTangent_def, Complex.ofReal_exp, ← Complex.exp_add, mul_comm I,
      exp_add_mul_I_eq_hankelRayPoint]
  have hlo :
      ∫ r in Ici κ, (-PaperLib.Complex.hankelRayTangent (-θ)) •
        F (PaperLib.Complex.hankelRayPoint (-θ) r) =
      -∫ u in Ioi a, Complex.exp ((u : ℂ) - (θ : ℂ) * I) *
        F (Complex.exp ((u : ℂ) - (θ : ℂ) * I)) := by
    have h1 : (∫ r in Ici κ, (-PaperLib.Complex.hankelRayTangent (-θ)) •
        F (PaperLib.Complex.hankelRayPoint (-θ) r)) =
        -∫ r in Ici κ, PaperLib.Complex.hankelRayTangent (-θ) •
          F (PaperLib.Complex.hankelRayPoint (-θ) r) := by
      rw [← integral_neg]; congr 1; ext r; simp
    rw [h1, hray (-θ)]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [sub_eq_add_neg]
  have harc :
      ∫ φ in Icc (-θ) θ, PaperLib.Complex.hankelArcTangent κ φ •
        F (PaperLib.Complex.hankelArcPoint κ φ) =
      I * ∫ φ in -θ..θ, Complex.exp ((a : ℂ) + (φ : ℂ) * I) *
        F (Complex.exp ((a : ℂ) + (φ : ℂ) * I)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [smul_eq_mul, PaperLib.Complex.hankelArcTangent_def, PaperLib.Complex.hankelArcPoint_def,
      ← hexpa, Complex.ofReal_exp, mul_comm I (φ : ℂ), mul_assoc I, ← Complex.exp_add]
    ring
  rw [PaperLib.Complex.hankelContourIntegral_def, hankelLogPolarIntegral_def, hlo, harc, hray θ]
  ring

/-- Congruence of `Complex.hankelLogPolarIntegral` for integrands agreeing on the principal strip
$|\mathrm{Im}(\zeta)| < \pi$ when $0 \le \theta < \pi$. -/
theorem hankelLogPolarIntegral_congr_of_abs_im_lt_pi {a θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₂ : θ < π)
    {G₁ G₂ : ℂ → ℂ} (h : ∀ ζ : ℂ, |ζ.im| < π → G₁ ζ = G₂ ζ) :
    hankelLogPolarIntegral a θ G₁ = hankelLogPolarIntegral a θ G₂ := by
  rw [hankelLogPolarIntegral_def, hankelLogPolarIntegral_def,
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ h _ (by simp [abs_of_nonneg hθ₀, hθ₂]),
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ h _ (by simp [abs_of_nonneg hθ₀, hθ₂])]
  congr 2
  refine intervalIntegral.integral_congr fun φ hφ ↦ h _ ?_
  rw [uIcc_of_le (by linarith)] at hφ
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  exact (abs_le.mpr hφ).trans_lt hθ₂

/-- **Hankel's reciprocal Gamma contour integral**: for $\kappa > 0$, $\pi / 2 < \theta < \pi$,
and every $w \in \mathbb{C}$,
$$\frac{1}{2\pi\mathrm{i}} \int_{\Gamma_{\theta, \kappa}} \sigma^{-w} \mathrm{e}^\sigma\,
\mathrm{d}\sigma = \frac{1}{\Gamma(w)}.$$ -/
theorem hankelContourIntegral_cpow_neg_mul_exp {θ κ : ℝ} (hκ : 0 < κ)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (w : ℂ) :
    (2 * Real.pi * Complex.I)⁻¹ *
        PaperLib.Complex.hankelContourIntegral θ κ (fun σ ↦ σ ^ (-w) * Complex.exp σ) =
      (Complex.Gamma w)⁻¹ := by
  have hθ₀ : 0 ≤ θ := by linarith [Real.pi_pos]
  rw [hankelContourIntegral_eq_hankelLogPolarIntegral hκ hθ₀,
    inv_Gamma_eq_hankelLogPolarIntegral (Real.log κ) hθ₁ hθ₂ w]
  congr 1
  refine hankelLogPolarIntegral_congr_of_abs_im_lt_pi hθ₀ hθ₂ fun ζ hζ ↦ ?_
  rw [TauCeti.exp_cpow (abs_lt.mp hζ).1 (abs_lt.mp hζ).2.le, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

/-- **Hankel contour representation of `Complex.wrightFn`** for $\mathrm{Re}(\lambda) > -1$:
for $\kappa > 0$, $\pi / 2 < \theta < \pi$, and all $\mu, z \in \mathbb{C}$,
$$W_{\lambda, \mu}(z) = \frac{1}{2\pi\mathrm{i}} \int_{\Gamma_{\theta, \kappa}}
\sigma^{-\mu} \exp\!\bigl(\sigma + z \sigma^{-\lambda}\bigr)\,\mathrm{d}\sigma.$$ -/
theorem wrightFn_eq_hankelContourIntegral {lam : ℂ} (hlam : -1 < lam.re) {θ κ : ℝ} (hκ : 0 < κ)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (mu z : ℂ) :
    wrightFn lam mu z = (2 * Real.pi * Complex.I)⁻¹ *
      PaperLib.Complex.hankelContourIntegral θ κ
        (fun σ ↦ σ ^ (-mu) * Complex.exp (σ + z * σ ^ (-lam))) := by
  have hθ₀ : 0 ≤ θ := by linarith [Real.pi_pos]
  set a := Real.log κ
  let term : ℕ → ℂ → ℂ := fun n ζ ↦
    (z ^ n / (n.factorial : ℂ)) * Complex.exp (Complex.exp ζ + (1 - (lam * n + mu)) * ζ)
  have hpt : ∀ ζ : ℂ, |ζ.im| < π →
      Complex.exp ζ * (Complex.exp ζ ^ (-mu) *
        Complex.exp (Complex.exp ζ + z * Complex.exp ζ ^ (-lam))) = ∑' n : ℕ, term n ζ := by
    intro ζ hζ
    have hζ' := abs_lt.mp hζ
    rw [TauCeti.exp_cpow hζ'.1 hζ'.2.le, TauCeti.exp_cpow hζ'.1 hζ'.2.le, Complex.exp_add,
      congrFun Complex.exp_eq_exp_ℂ (z * _), NormedSpace.exp_eq_tsum_div,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [term]; rw [mul_pow, ← exp_natCast_mul]
    calc Complex.exp ζ * (Complex.exp (-mu * ζ) * (Complex.exp (Complex.exp ζ) *
          (z ^ n * Complex.exp (↑n * (-lam * ζ)) / ↑n.factorial)))
        = (z ^ n / ↑n.factorial) * (Complex.exp (Complex.exp ζ) *
            (Complex.exp ζ * Complex.exp (-mu * ζ) * Complex.exp (↑n * (-lam * ζ)))) := by ring
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
  have hc_pos : 0 < -Real.cos θ :=
    neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith [Real.pi_pos]))
  let p : ℝ := max (1 / 2) (-lam.re)
  have hp₀ : 0 < p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hp₁ : p < 1 := max_lt (by norm_num) (by linarith)
  let q : ℝ := max 1 (1 - mu.re)
  have hq₀ : 0 < q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let A : ℝ := ‖z‖ * Real.exp ((-lam.re - p) * a + |lam.im| * θ)
  let C₀ : ℝ := Real.exp ((1 - mu.re - q) * a + |mu.im| * θ)
  have hray_bound : ∀ (σ : ℝ), |σ| = θ → ∀ (n : ℕ) (u : ℝ), a < u →
      ‖term n ((u : ℂ) + (σ : ℂ) * I)‖ ≤
        C₀ * (A ^ n / (n.factorial : ℝ)) *
          Real.exp ((p * (n : ℝ) + q) * u - (-Real.cos θ) * Real.exp u) := by
    intro σ hσ n u hu
    have hcos : Real.cos σ = Real.cos θ := by rw [← Real.cos_abs σ, hσ]
    dsimp only [term]; rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_exp]
    have hre : (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
        (1 - (lam * (n : ℂ) + mu)) * ((u : ℂ) + (σ : ℂ) * I)).re =
        Real.exp u * Real.cos θ + (1 - mu.re - lam.re * (n : ℝ)) * u +
          (lam.im * (n : ℝ) + mu.im) * σ := by
      rw [Complex.add_re, Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, hcos]
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hre]
    have hp_le :=
      mul_le_mul_of_nonneg_right (le_max_right (1 / 2) (-lam.re)) (sub_pos.mpr hu).le
    have hq_le := mul_le_mul_of_nonneg_right (le_max_right 1 (1 - mu.re)) (sub_pos.mpr hu).le
    have him1 : lam.im * (n : ℝ) * σ ≤ |lam.im| * θ * (n : ℝ) :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, Nat.abs_cast, hσ]; ring)
    have him2 : mu.im * σ ≤ |mu.im| * θ := (le_abs_self _).trans_eq (by rw [abs_mul, hσ])
    have hexp_le : Real.exp (Real.exp u * Real.cos θ + (1 - mu.re - lam.re * (n : ℝ)) * u +
          (lam.im * (n : ℝ) + mu.im) * σ) ≤
        C₀ * (Real.exp ((-lam.re - p) * a + |lam.im| * θ)) ^ n *
          Real.exp ((p * (n : ℝ) + q) * u - (-Real.cos θ) * Real.exp u) := by
      dsimp only [C₀]; rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (by nlinarith [mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg n)])
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq
      (by dsimp only [A]; rw [mul_pow]; ring)
  have hsum_maj : Summable fun n : ℕ ↦
      C₀ * (-Real.cos θ) ^ (-q) *
        ((A * (-Real.cos θ) ^ (-p)) ^ n * Real.Gamma (p * (n : ℝ) + q) /
          (n.factorial : ℝ)) := by
    have hbase := summable_pow_mul_norm_Gamma_div_factorial (lam' := (p : ℂ))
      (Complex.ofReal_ne_zero.mpr hp₀.ne') (by simpa using hp₀.le) (by simpa using hp₁) (q : ℂ)
      (R := A * (-Real.cos θ) ^ (-p)) (by positivity)
    refine (hbase.mul_left (C₀ * (-Real.cos θ) ^ (-q))).congr fun n ↦ ?_
    have hG : Complex.Gamma ((p : ℂ) * (n : ℂ) + (q : ℂ)) =
        (Real.Gamma (p * (n : ℝ) + q) : ℂ) := by rw [← Complex.Gamma_ofReal]; push_cast; rfl
    rw [hG, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  have hray_exch : ∀ (σ : ℝ), |σ| = θ →
      HasSum (fun n : ℕ ↦ ∫ u in Ioi a, term n ((u : ℂ) + (σ : ℂ) * I))
        (∫ u in Ioi a, ∑' n : ℕ, term n ((u : ℂ) + (σ : ℂ) * I)) := by
    intro σ hσ
    refine hasSum_integral_of_summable_integral_norm (fun n ↦ ?_)
      (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) hsum_maj)
    · exact ((Real.integrableOn_exp_mul_sub_mul_exp (a := a) hc_pos (γ := p * (n : ℝ) + q)
        (by positivity)).const_mul (C₀ * (A ^ n / (n.factorial : ℝ)))).mono'
        (Continuous.aestronglyMeasurable (by dsimp only [term]; fun_prop))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact hray_bound σ hσ n u (mem_Ioi.mp hu))
    · have hdom_int := Real.integrableOn_exp_mul_sub_mul_exp (a := a) hc_pos
        (γ := p * (n : ℝ) + q) (by positivity)
      have hdom_le := Real.integral_exp_mul_sub_mul_exp_le (a := a) hc_pos
        (γ := p * (n : ℝ) + q) (by positivity)
      have hint_n : IntegrableOn (fun u : ℝ ↦ ‖term n ((u : ℂ) + (σ : ℂ) * I)‖) (Ioi a) :=
        (hdom_int.const_mul (C₀ * (A ^ n / (n.factorial : ℝ)))).mono'
          (Continuous.aestronglyMeasurable (by dsimp only [term]; fun_prop))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact hray_bound σ hσ n u (mem_Ioi.mp hu))
      refine (setIntegral_mono_on hint_n (hdom_int.const_mul _) measurableSet_Ioi
        fun u hu ↦ hray_bound σ hσ n u hu).trans ?_
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hdom_le (by positivity)).trans_eq ?_
      rw [Real.rpow_add hc_pos (-p * (n : ℝ)) (-q) |>.symm |>.trans
        (by congr 1; ring : (-Real.cos θ) ^ ((-p * (n : ℝ)) + -q) =
          (-Real.cos θ) ^ (-(p * (n : ℝ) + q))) |>.symm,
        show -p * (n : ℝ) = (-p) * (n : ℝ) by ring, Real.rpow_mul hc_pos.le,
        Real.rpow_natCast, mul_pow]
      ring
  have harc_exch : HasSum (fun n : ℕ ↦ ∫ φ in -θ..θ, term n ((a : ℂ) + (φ : ℂ) * I))
      (∫ φ in -θ..θ, ∑' n : ℕ, term n ((a : ℂ) + (φ : ℂ) * I)) := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -θ ≤ θ)]
    let K_arc : ℝ := Real.exp (Real.exp a + (1 + |mu.re|) * |a| + |mu.im| * θ)
    let R_arc : ℝ := ‖z‖ * Real.exp (|lam.re| * |a| + |lam.im| * θ)
    have hbd : ∀ (n : ℕ) (φ : ℝ), φ ∈ Ioc (-θ) θ →
        ‖term n ((a : ℂ) + (φ : ℂ) * I)‖ ≤ K_arc * (R_arc ^ n / (n.factorial : ℝ)) := by
      intro n φ hφ
      have hφ_abs : |φ| ≤ θ := abs_le.mpr ⟨hφ.1.le, hφ.2⟩
      dsimp only [term]; rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_exp]
      have hre : (Complex.exp ((a : ℂ) + (φ : ℂ) * I) +
          (1 - (lam * (n : ℂ) + mu)) * ((a : ℂ) + (φ : ℂ) * I)).re ≤
          Real.exp a + (1 + |mu.re|) * |a| + |mu.im| * θ +
            (|lam.re| * |a| + |lam.im| * θ) * (n : ℝ) := by
        rw [Complex.add_re, Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
        simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
          Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
          add_zero, zero_sub, Complex.I_re, Complex.I_im, mul_one, zero_add]
        have hcos_le := mul_le_of_le_one_right (Real.exp_pos a).le (Real.cos_le_one φ)
        have h1 : (1 - mu.re) * a ≤ (1 + |mu.re|) * |a| := (le_abs_self _).trans <| by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by simp)) (abs_nonneg a)
        have h2 : -(lam.re * (n : ℝ)) * a ≤ |lam.re| * |a| * (n : ℝ) :=
          (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, abs_mul, Nat.abs_cast]; ring)
        have h3 : mu.im * φ ≤ |mu.im| * θ := (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hφ_abs (by positivity))
        have h4 : lam.im * (n : ℝ) * φ ≤ |lam.im| * θ * (n : ℝ) := (le_abs_self _).trans <| by
          rw [abs_mul, abs_mul, Nat.abs_cast]
          exact (mul_le_mul_of_nonneg_left hφ_abs (by positivity)).trans_eq (by ring)
        linarith
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)).trans_eq (by
        dsimp only [K_arc, R_arc]
        rw [Real.exp_add, mul_comm (_ + _) (n : ℝ), Real.exp_natCast_mul, mul_pow]; ring)
    refine hasSum_integral_of_summable_integral_norm
      (fun n ↦ (Continuous.continuousOn (by dsimp only [term]; fun_prop)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((Real.summable_pow_div_factorial R_arc).mul_left (2 * θ * K_arc)))
    refine (setIntegral_mono_on
      ((Continuous.continuousOn (by dsimp only [term]; fun_prop)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      ((integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc (hbd n)).trans ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
    exact le_of_eq (by ring)
  rw [hankelContourIntegral_eq_hankelLogPolarIntegral hκ hθ₀,
    hankelLogPolarIntegral_congr_of_abs_im_lt_pi hθ₀ hθ₂ hpt, hankelLogPolarIntegral_def]
  have hlo : (∫ u in Ioi a, ∑' n : ℕ, term n ((u : ℂ) - (θ : ℂ) * I)) =
      ∫ u in Ioi a, ∑' n : ℕ, term n ((u : ℂ) + ((-θ : ℝ) : ℂ) * I) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [sub_eq_add_neg]
  rw [hlo]
  have hcomb := (((hray_exch θ (abs_of_nonneg hθ₀)).sub
    (hray_exch (-θ) (by rw [abs_neg, abs_of_nonneg hθ₀]))).add
    (harc_exch.mul_left I)).mul_left (2 * (π : ℂ) * I)⁻¹
  refine (hasSum_wrightFn hlam mu z).unique (hcomb.congr_fun fun n ↦ ?_)
  have hn_int : (∫ u in Ioi a, term n ((u : ℂ) + (θ : ℂ) * I)) -
        (∫ u in Ioi a, term n ((u : ℂ) + ((-θ : ℝ) : ℂ) * I)) +
        I * ∫ φ in -θ..θ, term n ((a : ℂ) + (φ : ℂ) * I) =
      (z ^ n / (n.factorial : ℂ)) * hankelLogPolarIntegral a θ
        (fun ζ ↦ Complex.exp (Complex.exp ζ + (1 - (lam * n + mu)) * ζ)) := by
    dsimp only [term, hankelLogPolarIntegral_def]
    simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, integral_const_mul,
      intervalIntegral.integral_const_mul]; ring
  rw [hn_int, ← mul_assoc, mul_comm (2 * (π : ℂ) * I)⁻¹, mul_assoc,
    ← inv_Gamma_eq_hankelLogPolarIntegral a hθ₁ hθ₂ (lam * n + mu), div_mul_eq_div_div,
    div_eq_mul_inv]

end Complex
