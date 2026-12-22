module

public import PaperLib.Probability.Distributions.GammaConvolution
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Exponential-Power Moments and Variance of Gamma Laws

This module develops general exponential-power moment identities, shape-scale and mean-variance
specializations, `L²` integrability, and strict variance positivity for
`ProbabilityTheory.gammaMeasure` and `ProbabilityTheory.gammaScaleMeasure`.

For positive shape `a > 0` and rate `r > 0`, multiplying the Gamma density on `(0, ∞)` by
`x ^ q * exp (-(τ * x))` shifts the shape parameter from `a` to `a + q` and the rate parameter
from `r` to `r + τ`. Integrating via Euler's Gamma integral characterizes exact integrability on
`(-a, ∞) × (-r, ∞)` and yields the closed-form identity

`∫ x, x ^ q * exp (-(τ * x)) ∂gammaMeasure a r = r ^ a * Γ (a + q) / (Γ a * (r + τ) ^ (a + q))`.

Rewriting in shape-scale parameters `(k, θ)` (`r = θ⁻¹`) and specializing to `n : ℕ` (`n = 1, 2`)
and mean-variance parameters `k = μ ^ 2 / s`, `θ = s / μ` gives the moment formulas used in
Laplace-tilted moment calculations, together with strict positivity of the variance of
`x ↦ x * exp (-(τ * x))` for `-(2 * θ)⁻¹ < τ` (in particular `τ ≥ 0`).

## Main declarations

- `ProbabilityTheory.integrable_rpow_mul_exp_neg_mul_gammaMeasure_iff`,
  `ProbabilityTheory.integrable_rpow_mul_exp_neg_mul_gammaMeasure`,
  `ProbabilityTheory.integral_rpow_mul_exp_neg_mul_gammaMeasure`,
  `ProbabilityTheory.integral_rpow_mul_exp_neg_mul_gammaMeasure_eq_div`:
  exact integrability criterion `-a < q ∧ -r < τ` and exponential-power moment identities for
  `gammaMeasure a r`.
- `ProbabilityTheory.integrable_pow_mul_exp_neg_mul_gammaMeasure_iff`,
  `ProbabilityTheory.integrable_pow_mul_exp_neg_mul_gammaMeasure`,
  `ProbabilityTheory.integral_pow_mul_exp_neg_mul_gammaMeasure`,
  `ProbabilityTheory.integral_id_mul_exp_neg_mul_gammaMeasure`,
  `ProbabilityTheory.integral_sq_mul_exp_neg_mul_gammaMeasure`:
  natural-power exponential moments and first/second-order specializations for `gammaMeasure a r`.
- `ProbabilityTheory.integrable_rpow_mul_exp_neg_mul_gammaScaleMeasure_iff`,
  `ProbabilityTheory.integrable_rpow_mul_exp_neg_mul_gammaScaleMeasure`,
  `ProbabilityTheory.integral_rpow_mul_exp_neg_mul_gammaScaleMeasure`,
  `ProbabilityTheory.integrable_pow_mul_exp_neg_mul_gammaScaleMeasure_iff`,
  `ProbabilityTheory.integrable_pow_mul_exp_neg_mul_gammaScaleMeasure`,
  `ProbabilityTheory.integral_pow_mul_exp_neg_mul_gammaScaleMeasure`,
  `ProbabilityTheory.integral_id_mul_exp_neg_mul_gammaScaleMeasure`,
  `ProbabilityTheory.integral_sq_mul_exp_neg_mul_gammaScaleMeasure`:
  shape-scale (`gammaScaleMeasure k θ`) exponential-power moment identities for `-θ⁻¹ < τ`.
- `ProbabilityTheory.integral_id_mul_exp_neg_mul_gammaScaleMeasure_of_mean_var`,
  `ProbabilityTheory.integral_sq_mul_exp_neg_mul_gammaScaleMeasure_of_mean_var`:
  mean-variance (`k = μ ^ 2 / s`, `θ = s / μ`) specializations.
- `ProbabilityTheory.memLp_id_mul_exp_neg_mul_gammaScaleMeasure`,
  `ProbabilityTheory.integral_sq_id_mul_exp_neg_mul_gammaScaleMeasure`,
  `ProbabilityTheory.variance_id_mul_exp_neg_mul_gammaScaleMeasure`,
  `ProbabilityTheory.variance_id_mul_exp_neg_mul_gammaScaleMeasure_pos`,
  `ProbabilityTheory.integral_id_mul_exp_neg_mul_gammaScaleMeasure_sq_lt`,
  `ProbabilityTheory.gammaScaleMeasure_exp_second_moment_sub_sq_mean_pos`,
  `ProbabilityTheory.gammaScaleMeasure_exp_second_moment_sub_sq_mean_pos_of_mean_var`:
  `L²` integrability, closed-form variance, strict variance positivity, and second-moment vs.
  squared-mean inequalities.
- `ProbabilityTheory.integral_rpow_mul_exp_neg_mul_expMeasure`,
  `ProbabilityTheory.integral_pow_mul_exp_neg_mul_expMeasure`,
  `ProbabilityTheory.integral_id_mul_exp_neg_mul_gammaScaleMeasure_one`,
  `ProbabilityTheory.integral_id_mul_exp_neg_one_expMeasure_one`,
  `ProbabilityTheory.not_integrable_rpow_mul_exp_neg_mul_gammaMeasure_of_le`,
  `ProbabilityTheory.not_integrable_pow_mul_exp_neg_mul_gammaMeasure_of_le`,
  `ProbabilityTheory.not_integrable_id_mul_exp_gammaMeasure_one_one`,
  `ProbabilityTheory.not_integrable_inv_mul_exp_neg_one_gammaMeasure_one`:
  exponential specializations and boundary sharpness witnesses.
- `ProbabilityTheory.gammaPDFReal_integral_eq_one`,
  `ProbabilityTheory.gammaPDFReal_mean_eq_div`,
  `ProbabilityTheory.gammaPDFReal_secondMoment_eq`,
  `ProbabilityTheory.gammaPDFReal_variance_eq`,
  `ProbabilityTheory.gammaPDFReal_exp_integrableOn`,
  `ProbabilityTheory.gammaPDFReal_exp_integral`:
  density-form unit normalization, raw moments, variance, and exponential moments of
  `gammaPDFReal` on `(0, ∞)`.

## References

* Haiyan Wang, Melinda Wang, *Necessary and Sufficient Conditions for Existence of a Unique
  Solution to Gamma Moment Closure for the Stochastic Ricker Equation*, arXiv:2601.20523 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

/-! ### Private Algebraic and Integrability Helpers -/

private lemma gammaWeight_mul_rpow_mul_exp_neg_mul {a r q τ x : ℝ} (hx : 0 < x) :
    (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) *
        (x ^ q * Real.exp (-(τ * x))) =
      r ^ a / Real.Gamma a * (x ^ (a + q - 1) * Real.exp (-((r + τ) * x))) := by
  have hpow : x ^ (a - 1) * x ^ q = x ^ (a + q - 1) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hexp : Real.exp (-(r * x)) * Real.exp (-(τ * x)) = Real.exp (-((r + τ) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) *
          (x ^ q * Real.exp (-(τ * x)))
        = r ^ a / Real.Gamma a *
            ((x ^ (a - 1) * x ^ q) * (Real.exp (-(r * x)) * Real.exp (-(τ * x)))) := by
          ring
    _ = r ^ a / Real.Gamma a * (x ^ (a + q - 1) * Real.exp (-((r + τ) * x))) := by
          rw [hpow, hexp]

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi_of_integrable
    {a r q τ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ x ^ q * Real.exp (-(τ * x))) (gammaMeasure a r)) :
    IntegrableOn (fun x : ℝ ↦ x ^ (a + q - 1) * Real.exp (-((r + τ) * x))) (Ioi 0) := by
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hr] at hint
  simp only [smul_eq_mul] at hint
  have hC : IsUnit (r ^ a / Real.Gamma a) :=
    isUnit_iff_ne_zero.mpr (div_ne_zero (Real.rpow_pos_of_pos hr _).ne'
      (Real.Gamma_pos_of_pos ha).ne')
  have hcongr : IntegrableOn
      (fun x : ℝ ↦ r ^ a / Real.Gamma a * (x ^ (a + q - 1) * Real.exp (-((r + τ) * x))))
      (Ioi 0) :=
    hint.congr_fun (fun x hx ↦ gammaWeight_mul_rpow_mul_exp_neg_mul hx) measurableSet_Ioi
  simpa only [IntegrableOn, integrable_const_mul_iff hC] using hcongr

private lemma neg_lt_of_integrableOn_rpow_mul_exp_Ioi {a r q τ : ℝ}
    (hint : IntegrableOn (fun x : ℝ ↦ x ^ (a + q - 1) * Real.exp (-((r + τ) * x))) (Ioi 0)) :
    -a < q := by
  have hsmall := hint.mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0)
  have hexp_pos : (0 : ℝ) < Real.exp (-|r + τ|) := Real.exp_pos _
  have hscaled : IntegrableOn (fun x : ℝ ↦ Real.exp (-|r + τ|) * x ^ (a + q - 1)) (Ioo 0 1) := by
    refine Integrable.mono' hsmall (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hle : -|r + τ| ≤ -((r + τ) * x) := by
      have h1 : (r + τ) * x ≤ |r + τ| * 1 :=
        mul_le_mul (le_abs_self _) hx.2.le hx.1.le (abs_nonneg _)
      linarith
    have hexp : Real.exp (-|r + τ|) ≤ Real.exp (-((r + τ) * x)) := Real.exp_le_exp.mpr hle
    have hxpow : 0 ≤ x ^ (a + q - 1) := Real.rpow_nonneg hx.1.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hexp_pos.le hxpow)]
    calc
      Real.exp (-|r + τ|) * x ^ (a + q - 1) = x ^ (a + q - 1) * Real.exp (-|r + τ|) := by ring
      _ ≤ x ^ (a + q - 1) * Real.exp (-((r + τ) * x)) := mul_le_mul_of_nonneg_left hexp hxpow
  have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (a + q - 1)) (Ioo 0 1) := by
    simpa only [IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hexp_pos.ne')] using
      hscaled
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hpow
  linarith

private lemma neg_rate_lt_of_integrableOn_rpow_mul_exp_Ioi {a r q τ : ℝ} (hq : -a < q)
    (hint : IntegrableOn (fun x : ℝ ↦ x ^ (a + q - 1) * Real.exp (-((r + τ) * x))) (Ioi 0)) :
    -r < τ := by
  by_contra hle
  have hrt : r + τ ≤ 0 := by linarith
  have hlarge := hint.mono_set (Ioi_subset_Ioi zero_le_one : Ioi (1 : ℝ) ⊆ Ioi 0)
  have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (a + q - 1)) (Ioi 1) := by
    refine Integrable.mono' hlarge (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 ≤ x ^ (a + q - 1) := Real.rpow_nonneg (zero_le_one.trans hx1.le) _
    have hexp : (1 : ℝ) ≤ Real.exp (-((r + τ) * x)) := by
      rw [Real.one_le_exp_iff]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hrt (zero_le_one.trans hx1.le))
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    calc
      x ^ (a + q - 1) = x ^ (a + q - 1) * 1 := by ring
      _ ≤ x ^ (a + q - 1) * Real.exp (-((r + τ) * x)) := mul_le_mul_of_nonneg_left hexp hx0
  rw [integrableOn_Ioi_rpow_iff one_pos] at hpow
  linarith

/-! ### Section 1: Exponential-Power Moments of `gammaMeasure` -/

section GammaMeasure

/-- Exact integrability characterization for `x ↦ x ^ q * Real.exp (-(τ * x))` under
`gammaMeasure a r` (`0 < a`, `0 < r`): integrability holds if and only if `-a < q` and `-r < τ`. -/
theorem integrable_rpow_mul_exp_neg_mul_gammaMeasure_iff {a r q τ : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ x ^ q * Real.exp (-(τ * x))) (gammaMeasure a r) ↔
      -a < q ∧ -r < τ := by
  constructor
  · intro hint
    have hIoi := integrableOn_rpow_mul_exp_neg_mul_Ioi_of_integrable ha hr hint
    have hq : -a < q := neg_lt_of_integrableOn_rpow_mul_exp_Ioi hIoi
    exact ⟨hq, neg_rate_lt_of_integrableOn_rpow_mul_exp_Ioi hq hIoi⟩
  · rintro ⟨hq, hτ⟩
    rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hr]
    simp only [smul_eq_mul]
    refine IntegrableOn.congr_fun ?_
      (fun x hx ↦ (gammaWeight_mul_rpow_mul_exp_neg_mul hx).symm) measurableSet_Ioi
    have hkernel : IntegrableOn (fun x : ℝ ↦ x ^ (a + q - 1) * Real.exp (-((r + τ) * x)))
        (Ioi 0) := by
      simpa only [Real.rpow_one, neg_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := a + q - 1) (b := r + τ)
          (by linarith) one_pos (by linarith))
    exact hkernel.const_mul _

/-- For `0 < a`, `0 < r`, `-a < q`, and `-r < τ`, the function `x ↦ x ^ q * Real.exp (-(τ * x))`
is integrable under `gammaMeasure a r`. -/
theorem integrable_rpow_mul_exp_neg_mul_gammaMeasure {a r q τ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq : -a < q) (hτ : -r < τ) :
    Integrable (fun x : ℝ ↦ x ^ q * Real.exp (-(τ * x))) (gammaMeasure a r) :=
  (integrable_rpow_mul_exp_neg_mul_gammaMeasure_iff ha hr).2 ⟨hq, hτ⟩

/-- Exact real-power exponential moment of `gammaMeasure a r`: for `0 < a`, `0 < r`, `-a < q`, and
`-r < τ`,
`∫ x, x ^ q * Real.exp (-(τ * x)) ∂gammaMeasure a r =`
`r ^ a * Real.Gamma (a + q) / (Real.Gamma a * (r + τ) ^ (a + q))`. -/
theorem integral_rpow_mul_exp_neg_mul_gammaMeasure {a r q τ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq : -a < q) (hτ : -r < τ) :
    ∫ x : ℝ, x ^ q * Real.exp (-(τ * x)) ∂gammaMeasure a r =
      r ^ a * Real.Gamma (a + q) / (Real.Gamma a * (r + τ) ^ (a + q)) := by
  have haq : 0 < a + q := by linarith
  have hrt : 0 < r + τ := by linarith
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun x hx ↦ gammaWeight_mul_rpow_mul_exp_neg_mul hx),
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi haq hrt, one_div,
    Real.inv_rpow hrt.le]
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hrt_pow : (r + τ) ^ (a + q) ≠ 0 := (Real.rpow_pos_of_pos hrt _).ne'
  field_simp

/-- Equivalent ratio-power presentation of `integral_rpow_mul_exp_neg_mul_gammaMeasure`:
`(r / (r + τ)) ^ a * Real.Gamma (a + q) / (Real.Gamma a * (r + τ) ^ q)`. -/
theorem integral_rpow_mul_exp_neg_mul_gammaMeasure_eq_div {a r q τ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hq : -a < q) (hτ : -r < τ) :
    ∫ x : ℝ, x ^ q * Real.exp (-(τ * x)) ∂gammaMeasure a r =
      (r / (r + τ)) ^ a * Real.Gamma (a + q) / (Real.Gamma a * (r + τ) ^ q) := by
  have hrt : 0 < r + τ := by linarith
  rw [integral_rpow_mul_exp_neg_mul_gammaMeasure ha hr hq hτ,
    Real.div_rpow hr.le hrt.le, Real.rpow_add hrt]
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hrt_a : (r + τ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hrt a).ne'
  have hrt_q : (r + τ) ^ q ≠ 0 := (Real.rpow_pos_of_pos hrt q).ne'
  field_simp

/-- Exact integrability characterization for `x ↦ x ^ n * Real.exp (-(τ * x))` (`n : ℕ`) under
`gammaMeasure a r` (`0 < a`, `0 < r`): integrability holds if and only if `-r < τ`. -/
theorem integrable_pow_mul_exp_neg_mul_gammaMeasure_iff {a r τ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(τ * x))) (gammaMeasure a r) ↔ -r < τ := by
  have hcongr : (fun x : ℝ ↦ x ^ n * Real.exp (-(τ * x))) =
      fun x : ℝ ↦ x ^ (n : ℝ) * Real.exp (-(τ * x)) := by
    ext x
    rw [Real.rpow_natCast]
  rw [hcongr, integrable_rpow_mul_exp_neg_mul_gammaMeasure_iff ha hr]
  have hq : -a < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨fun h ↦ h.2, fun hτ ↦ ⟨hq, hτ⟩⟩

/-- For `n : ℕ`, `0 < a`, `0 < r`, and `-r < τ`, `x ↦ x ^ n * Real.exp (-(τ * x))` is integrable
under `gammaMeasure a r`. -/
theorem integrable_pow_mul_exp_neg_mul_gammaMeasure {a r τ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hτ : -r < τ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(τ * x))) (gammaMeasure a r) :=
  (integrable_pow_mul_exp_neg_mul_gammaMeasure_iff ha hr n).2 hτ

/-- Exact natural-power exponential moment of `gammaMeasure a r`: for `n : ℕ`, `0 < a`, `0 < r`,
and `-r < τ`,
`∫ x, x ^ n * Real.exp (-(τ * x)) ∂gammaMeasure a r =`
`(Real.Gamma (a + n) / Real.Gamma a) * r ^ a / (r + τ) ^ (a + n)`. -/
theorem integral_pow_mul_exp_neg_mul_gammaMeasure {a r τ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hτ : -r < τ) (n : ℕ) :
    ∫ x : ℝ, x ^ n * Real.exp (-(τ * x)) ∂gammaMeasure a r =
      (Real.Gamma (a + n) / Real.Gamma a) * r ^ a / (r + τ) ^ (a + n) := by
  have hq : -a < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integral_rpow_mul_exp_neg_mul_gammaMeasure ha hr hq hτ
  simp only [Real.rpow_natCast] at h
  rw [h]
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hrt : (r + τ) ^ (a + (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  field_simp

/-- First-order exponential moment of `gammaMeasure a r` (`0 < a`, `0 < r`, `-r < τ`):
`∫ x, x * Real.exp (-(τ * x)) ∂gammaMeasure a r = a * r ^ a / (r + τ) ^ (a + 1)`. -/
theorem integral_id_mul_exp_neg_mul_gammaMeasure {a r τ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hτ : -r < τ) :
    ∫ x : ℝ, x * Real.exp (-(τ * x)) ∂gammaMeasure a r =
      a * r ^ a / (r + τ) ^ (a + 1) := by
  have h := integral_pow_mul_exp_neg_mul_gammaMeasure ha hr hτ 1
  simp only [pow_one, Nat.cast_one] at h
  rw [h, Real.Gamma_add_one ha.ne']
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

/-- Second-order exponential moment of `gammaMeasure a r` (`0 < a`, `0 < r`, `-r < τ`):
`∫ x, x ^ 2 * Real.exp (-(τ * x)) ∂gammaMeasure a r = a * (a + 1) * r ^ a / (r + τ) ^ (a + 2)`. -/
theorem integral_sq_mul_exp_neg_mul_gammaMeasure {a r τ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hτ : -r < τ) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(τ * x)) ∂gammaMeasure a r =
      a * (a + 1) * r ^ a / (r + τ) ^ (a + 2) := by
  have h := integral_pow_mul_exp_neg_mul_gammaMeasure ha hr hτ 2
  norm_num only [Nat.cast_ofNat] at h
  have ha1 : a + 1 ≠ 0 := by linarith
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have harg : a + 2 = (a + 1) + 1 := by ring
  rw [h, harg, Real.Gamma_add_one ha1, Real.Gamma_add_one ha.ne']
  field_simp

end GammaMeasure

/-! ### Section 2: Shape-Scale and Mean-Variance Exponential-Power Moments -/

section GammaScaleMeasure

private lemma gammaScale_rate_add {θ τ : ℝ} (hθ : 0 < θ) (hτ : -θ⁻¹ < τ) :
    0 < θ⁻¹ + τ ∧ 0 < 1 + τ * θ ∧ θ⁻¹ + τ = (1 + τ * θ) * θ⁻¹ := by
  have h1 : 0 < θ⁻¹ + τ := by linarith
  have h2 : 0 < 1 + τ * θ := by
    have := mul_lt_mul_of_pos_right hτ hθ
    rw [neg_mul, inv_mul_cancel₀ hθ.ne'] at this
    linarith
  have h3 : θ⁻¹ + τ = (1 + τ * θ) * θ⁻¹ := by
    field_simp [hθ.ne']
  exact ⟨h1, h2, h3⟩

private lemma gammaScale_rpow_ratio {k θ q τ : ℝ} (hθ : 0 < θ) (hτ : -θ⁻¹ < τ) :
    (θ⁻¹) ^ k / (θ⁻¹ + τ) ^ (k + q) = θ ^ q / (1 + τ * θ) ^ (k + q) := by
  obtain ⟨hrt, h1τθ, hadd⟩ := gammaScale_rate_add hθ hτ
  rw [hadd, Real.mul_rpow h1τθ.le (inv_pos.mpr hθ).le, Real.inv_rpow hθ.le,
    Real.inv_rpow hθ.le, Real.rpow_add hθ]
  have hθk : θ ^ k ≠ 0 := (Real.rpow_pos_of_pos hθ k).ne'
  have hθq : θ ^ q ≠ 0 := (Real.rpow_pos_of_pos hθ q).ne'
  have h1p : (1 + τ * θ) ^ (k + q) ≠ 0 := (Real.rpow_pos_of_pos h1τθ _).ne'
  field_simp

/-- Exact integrability characterization for `x ↦ x ^ q * Real.exp (-(τ * x))` under
`gammaScaleMeasure k θ` (`0 < k`, `0 < θ`): integrability holds iff `-k < q` and `-θ⁻¹ < τ`. -/
theorem integrable_rpow_mul_exp_neg_mul_gammaScaleMeasure_iff {k θ q τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) :
    Integrable (fun x : ℝ ↦ x ^ q * Real.exp (-(τ * x))) (gammaScaleMeasure k θ) ↔
      -k < q ∧ -θ⁻¹ < τ := by
  rw [gammaScaleMeasure_def]
  exact integrable_rpow_mul_exp_neg_mul_gammaMeasure_iff hk (inv_pos.mpr hθ)

/-- For `0 < k`, `0 < θ`, `-k < q`, and `-θ⁻¹ < τ`, `x ↦ x ^ q * Real.exp (-(τ * x))` is
integrable under `gammaScaleMeasure k θ`. -/
theorem integrable_rpow_mul_exp_neg_mul_gammaScaleMeasure {k θ q τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hq : -k < q) (hτ : -θ⁻¹ < τ) :
    Integrable (fun x : ℝ ↦ x ^ q * Real.exp (-(τ * x))) (gammaScaleMeasure k θ) :=
  (integrable_rpow_mul_exp_neg_mul_gammaScaleMeasure_iff hk hθ).2 ⟨hq, hτ⟩

/-- Exact real-power exponential moment of `gammaScaleMeasure k θ`: for `0 < k`, `0 < θ`,
`-k < q`, and `-θ⁻¹ < τ`,
`∫ x, x ^ q * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ =`
`(Real.Gamma (k + q) / Real.Gamma k) * θ ^ q / (1 + τ * θ) ^ (k + q)`. -/
theorem integral_rpow_mul_exp_neg_mul_gammaScaleMeasure {k θ q τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hq : -k < q) (hτ : -θ⁻¹ < τ) :
    ∫ x : ℝ, x ^ q * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ =
      (Real.Gamma (k + q) / Real.Gamma k) * θ ^ q / (1 + τ * θ) ^ (k + q) := by
  rw [gammaScaleMeasure_def,
    integral_rpow_mul_exp_neg_mul_gammaMeasure hk (inv_pos.mpr hθ) hq hτ]
  have hratio := gammaScale_rpow_ratio (k := k) (q := q) hθ hτ
  have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  obtain ⟨hrt, h1τθ, _⟩ := gammaScale_rate_add hθ hτ
  have hrt_p : (θ⁻¹ + τ) ^ (k + q) ≠ 0 := (Real.rpow_pos_of_pos hrt _).ne'
  have h1p : (1 + τ * θ) ^ (k + q) ≠ 0 := (Real.rpow_pos_of_pos h1τθ _).ne'
  calc
    (θ⁻¹) ^ k * Real.Gamma (k + q) / (Real.Gamma k * (θ⁻¹ + τ) ^ (k + q))
        = (Real.Gamma (k + q) / Real.Gamma k) * ((θ⁻¹) ^ k / (θ⁻¹ + τ) ^ (k + q)) := by
          field_simp
    _ = (Real.Gamma (k + q) / Real.Gamma k) * (θ ^ q / (1 + τ * θ) ^ (k + q)) := by
          rw [hratio]
    _ = (Real.Gamma (k + q) / Real.Gamma k) * θ ^ q / (1 + τ * θ) ^ (k + q) := by
          field_simp

/-- Exact integrability characterization for `x ↦ x ^ n * Real.exp (-(τ * x))` (`n : ℕ`) under
`gammaScaleMeasure k θ` (`0 < k`, `0 < θ`): integrability holds if and only if `-θ⁻¹ < τ`. -/
theorem integrable_pow_mul_exp_neg_mul_gammaScaleMeasure_iff {k θ τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(τ * x))) (gammaScaleMeasure k θ) ↔ -θ⁻¹ < τ := by
  rw [gammaScaleMeasure_def]
  exact integrable_pow_mul_exp_neg_mul_gammaMeasure_iff hk (inv_pos.mpr hθ) n

/-- For `n : ℕ`, `0 < k`, `0 < θ`, and `-θ⁻¹ < τ`, `x ↦ x ^ n * Real.exp (-(τ * x))` is
integrable under `gammaScaleMeasure k θ`. -/
theorem integrable_pow_mul_exp_neg_mul_gammaScaleMeasure {k θ τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hτ : -θ⁻¹ < τ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(τ * x))) (gammaScaleMeasure k θ) :=
  (integrable_pow_mul_exp_neg_mul_gammaScaleMeasure_iff hk hθ n).2 hτ

/-- Exact natural-power exponential moment of `gammaScaleMeasure k θ`: for `n : ℕ`, `0 < k`,
`0 < θ`, and `-θ⁻¹ < τ`,
`∫ x, x ^ n * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ =`
`(Real.Gamma (k + n) / Real.Gamma k) * θ ^ n / (1 + τ * θ) ^ (k + n)`. -/
theorem integral_pow_mul_exp_neg_mul_gammaScaleMeasure {k θ τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hτ : -θ⁻¹ < τ) (n : ℕ) :
    ∫ x : ℝ, x ^ n * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ =
      (Real.Gamma (k + n) / Real.Gamma k) * θ ^ n / (1 + τ * θ) ^ (k + n) := by
  have hq : -k < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integral_rpow_mul_exp_neg_mul_gammaScaleMeasure hk hθ hq hτ
  simpa only [Real.rpow_natCast] using h

/-- First-order exponential moment of `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`, `-θ⁻¹ < τ`):
`∫ x, x * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ = k * θ / (1 + τ * θ) ^ (k + 1)`. -/
theorem integral_id_mul_exp_neg_mul_gammaScaleMeasure {k θ τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hτ : -θ⁻¹ < τ) :
    ∫ x : ℝ, x * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ =
      k * θ / (1 + τ * θ) ^ (k + 1) := by
  have h := integral_pow_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ 1
  simp only [pow_one, Nat.cast_one] at h
  rw [h, Real.Gamma_add_one hk.ne']
  have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  field_simp

/-- Second-order exponential moment of `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`, `-θ⁻¹ < τ`):
`∫ x, x ^ 2 * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ =`
`k * (k + 1) * θ ^ 2 / (1 + τ * θ) ^ (k + 2)`. -/
theorem integral_sq_mul_exp_neg_mul_gammaScaleMeasure {k θ τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hτ : -θ⁻¹ < τ) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ =
      k * (k + 1) * θ ^ 2 / (1 + τ * θ) ^ (k + 2) := by
  have h := integral_pow_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ 2
  norm_num only [Nat.cast_ofNat] at h
  have hk1 : k + 1 ≠ 0 := by linarith
  have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  have harg : k + 2 = (k + 1) + 1 := by ring
  rw [h, harg, Real.Gamma_add_one hk1, Real.Gamma_add_one hk.ne']
  field_simp

/-- Mean-variance (`k = μ ^ 2 / s`, `θ = s / μ`) specialization of the first-order exponential
moment for `0 < μ`, `0 < s`, and `0 ≤ τ`. -/
theorem integral_id_mul_exp_neg_mul_gammaScaleMeasure_of_mean_var {μ s τ : ℝ}
    (hμ : 0 < μ) (hs : 0 < s) (hτ : 0 ≤ τ) :
    ∫ x : ℝ, x * Real.exp (-(τ * x)) ∂gammaScaleMeasure (μ ^ 2 / s) (s / μ) =
      μ / (1 + τ * (s / μ)) ^ (μ ^ 2 / s + 1) := by
  have hk : 0 < μ ^ 2 / s := div_pos (sq_pos_of_pos hμ) hs
  have hθ : 0 < s / μ := div_pos hs hμ
  have hτ' : -(s / μ)⁻¹ < τ := lt_of_lt_of_le (neg_lt_zero.mpr (inv_pos.mpr hθ)) hτ
  rw [integral_id_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ']
  have hmean : μ ^ 2 / s * (s / μ) = μ := by
    field_simp [hμ.ne', hs.ne']
  rw [hmean]

/-- Mean-variance (`k = μ ^ 2 / s`, `θ = s / μ`) specialization of the second-order exponential
moment for `0 < μ`, `0 < s`, and `0 ≤ τ`. -/
theorem integral_sq_mul_exp_neg_mul_gammaScaleMeasure_of_mean_var {μ s τ : ℝ}
    (hμ : 0 < μ) (hs : 0 < s) (hτ : 0 ≤ τ) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(τ * x)) ∂gammaScaleMeasure (μ ^ 2 / s) (s / μ) =
      (μ ^ 2 + s) / (1 + τ * (s / μ)) ^ (μ ^ 2 / s + 2) := by
  have hk : 0 < μ ^ 2 / s := div_pos (sq_pos_of_pos hμ) hs
  have hθ : 0 < s / μ := div_pos hs hμ
  have hτ' : -(s / μ)⁻¹ < τ := lt_of_lt_of_le (neg_lt_zero.mpr (inv_pos.mpr hθ)) hτ
  rw [integral_sq_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ']
  have hsec : μ ^ 2 / s * (μ ^ 2 / s + 1) * (s / μ) ^ 2 = μ ^ 2 + s := by
    field_simp [hμ.ne', hs.ne']
  rw [hsec]

end GammaScaleMeasure

/-! ### Section 3: Square-Integrability and Strict Variance Positivity -/

section VariancePositivity

private lemma exp_neg_mul_not_ae_const_gammaMeasure {a r τ c : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    ¬ (fun x : ℝ ↦ x * Real.exp (-(τ * x))) =ᵐ[gammaMeasure a r] fun _ ↦ c := by
  intro hae
  have hae_vol : ∀ᵐ x ∂volume, gammaPDF a r x ≠ 0 → x * Real.exp (-(τ * x)) = c :=
    (ae_withDensity_iff (μ := (volume : Measure ℝ))
      (TauCeti.Probability.measurable_gammaPDF a r)).mp hae
  let U : Set ℝ := Ioi 0 ∩ {x : ℝ | x * Real.exp (-(τ * x)) ≠ c}
  have hU_open : IsOpen U :=
    isOpen_Ioi.inter ((isClosed_singleton (x := c)).isOpen_compl.preimage (by fun_prop))
  have hU_null : volume U = 0 := by
    rw [ae_iff] at hae_vol
    refine measure_mono_null (fun x hx ↦ ?_) hae_vol
    simp only [Set.mem_ofPred_eq, not_imp]
    refine ⟨?_, hx.2⟩
    rw [gammaPDF, ENNReal.ofReal_ne_zero_iff]
    exact gammaPDFReal_pos ha hr hx.1
  have hU_empty : U = ∅ := (hU_open.measure_eq_zero_iff (μ := (volume : Measure ℝ))).mp hU_null
  have hconst (x : ℝ) (hx : 0 < x) : x * Real.exp (-(τ * x)) = c := by
    by_contra hne
    have hmem : x ∈ U := ⟨hx, hne⟩
    rw [hU_empty] at hmem
    exact hmem
  have h1 : Real.exp (-τ) = c := by simpa using hconst 1 one_pos
  have h2 : 2 * Real.exp (-(2 * τ)) = c := by
    simpa [mul_comm τ 2] using hconst 2 (by norm_num)
  have h3 : 3 * Real.exp (-(3 * τ)) = c := by
    simpa [mul_comm τ 3] using hconst 3 (by norm_num)
  set u : ℝ := Real.exp (-τ)
  have hu_pos : 0 < u := Real.exp_pos (-τ)
  have hu2 : 2 * u ^ 2 = u := by
    calc
      2 * u ^ 2 = 2 * Real.exp (-(2 * τ)) := by
        rw [sq, ← Real.exp_add]
        congr 2
        ring
      _ = c := h2
      _ = u := h1.symm
  have hu3 : 3 * u ^ 3 = u := by
    calc
      3 * u ^ 3 = 3 * Real.exp (-(3 * τ)) := by
        rw [pow_succ, sq, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      _ = c := h3
      _ = u := h1.symm
  have hu_half : u = 1 / 2 := by
    have hmul : (2 * u - 1) * u = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd h hu_pos.ne'
  rw [hu_half] at hu3
  norm_num at hu3

private lemma neg_two_inv_lt_two_mul {θ τ : ℝ} (hθ : 0 < θ) (hτ : -(2 * θ)⁻¹ < τ) :
    -θ⁻¹ < τ ∧ -θ⁻¹ < 2 * τ := by
  have hhalf : θ⁻¹ = 2 * (2 * θ)⁻¹ := by
    field_simp [hθ.ne']
  have hpos : 0 < (2 * θ)⁻¹ := inv_pos.mpr (mul_pos two_pos hθ)
  exact ⟨by linarith, by linarith⟩

private lemma sq_id_mul_exp_neg_mul (τ : ℝ) :
    (fun x : ℝ ↦ (x * Real.exp (-(τ * x))) ^ 2) =
      fun x : ℝ ↦ x ^ 2 * Real.exp (-(2 * τ * x)) := by
  ext x
  rw [mul_pow, ← exp_natCast_mul]
  congr 2
  ring

/-- For `0 < k`, `0 < θ`, and `-(2 * θ)⁻¹ < τ` (in particular `0 ≤ τ`), the function
`x ↦ x * Real.exp (-(τ * x))` belongs to `L²(gammaScaleMeasure k θ)`. -/
theorem memLp_id_mul_exp_neg_mul_gammaScaleMeasure {k θ τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hτ : -(2 * θ)⁻¹ < τ) :
    MemLp (fun x : ℝ ↦ x * Real.exp (-(τ * x))) 2 (gammaScaleMeasure k θ) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  rw [sq_id_mul_exp_neg_mul τ]
  exact integrable_pow_mul_exp_neg_mul_gammaScaleMeasure hk hθ
    (neg_two_inv_lt_two_mul hθ hτ).2 2

/-- Second moment of `x ↦ x * Real.exp (-(τ * x))` under `gammaScaleMeasure k θ` for `0 < k`,
`0 < θ`, and `-(2 * θ)⁻¹ < τ`. -/
theorem integral_sq_id_mul_exp_neg_mul_gammaScaleMeasure {k θ τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hτ : -(2 * θ)⁻¹ < τ) :
    ∫ x : ℝ, (x * Real.exp (-(τ * x))) ^ 2 ∂gammaScaleMeasure k θ =
      k * (k + 1) * θ ^ 2 / (1 + 2 * τ * θ) ^ (k + 2) := by
  rw [sq_id_mul_exp_neg_mul τ, integral_sq_mul_exp_neg_mul_gammaScaleMeasure hk hθ
    (neg_two_inv_lt_two_mul hθ hτ).2]

/-- Exact variance of `x ↦ x * Real.exp (-(τ * x))` under `gammaScaleMeasure k θ` for `0 < k`,
`0 < θ`, and `-(2 * θ)⁻¹ < τ`. -/
theorem variance_id_mul_exp_neg_mul_gammaScaleMeasure {k θ τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hτ : -(2 * θ)⁻¹ < τ) :
    Var[fun x : ℝ ↦ x * Real.exp (-(τ * x)); gammaScaleMeasure k θ] =
      k * (k + 1) * θ ^ 2 / (1 + 2 * τ * θ) ^ (k + 2) -
        (k * θ / (1 + τ * θ) ^ (k + 1)) ^ 2 := by
  have _ : IsProbabilityMeasure (gammaScaleMeasure k θ) :=
    isProbabilityMeasure_gammaScaleMeasure hk hθ
  rw [variance_eq_sub (memLp_id_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ)]
  simp only [Pi.pow_apply]
  rw [integral_sq_id_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ,
    integral_id_mul_exp_neg_mul_gammaScaleMeasure hk hθ (neg_two_inv_lt_two_mul hθ hτ).1]

/-- Strict positivity of the variance of `x ↦ x * Real.exp (-(τ * x))` under
`gammaScaleMeasure k θ` for `0 < k`, `0 < θ`, and `-(2 * θ)⁻¹ < τ` (in particular `0 ≤ τ`). -/
theorem variance_id_mul_exp_neg_mul_gammaScaleMeasure_pos {k θ τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hτ : -(2 * θ)⁻¹ < τ) :
    0 < Var[fun x : ℝ ↦ x * Real.exp (-(τ * x)); gammaScaleMeasure k θ] := by
  have _ : IsProbabilityMeasure (gammaScaleMeasure k θ) :=
    isProbabilityMeasure_gammaScaleMeasure hk hθ
  refine lt_of_le_of_ne (variance_nonneg _ _) fun heq ↦ ?_
  have hae := ae_eq_integral_of_variance_eq_zero
    (memLp_id_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ) heq.symm
  rw [gammaScaleMeasure_def] at hae
  exact exp_neg_mul_not_ae_const_gammaMeasure hk (inv_pos.mpr hθ) hae

/-- Strict Cauchy-Schwarz / Jensen gap for `x ↦ x * Real.exp (-(τ * x))` under
`gammaScaleMeasure k θ` (`0 < k`, `0 < θ`, `-(2 * θ)⁻¹ < τ`): the squared mean is strictly less
than the second moment. -/
theorem integral_id_mul_exp_neg_mul_gammaScaleMeasure_sq_lt {k θ τ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hτ : -(2 * θ)⁻¹ < τ) :
    (∫ x : ℝ, x * Real.exp (-(τ * x)) ∂gammaScaleMeasure k θ) ^ 2 <
      ∫ x : ℝ, (x * Real.exp (-(τ * x))) ^ 2 ∂gammaScaleMeasure k θ := by
  have _ : IsProbabilityMeasure (gammaScaleMeasure k θ) :=
    isProbabilityMeasure_gammaScaleMeasure hk hθ
  have hvar := variance_id_mul_exp_neg_mul_gammaScaleMeasure_pos hk hθ hτ
  rw [variance_eq_sub (memLp_id_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ)] at hvar
  simpa only [Pi.pow_apply, sub_pos] using hvar

/-- Explicit positive gap between `v` times the second moment and the squared first moment of
`x ↦ x * Real.exp (-(τ * x))` under `gammaScaleMeasure k θ` for any `v ≥ 1`, `0 < k`, `0 < θ`,
and `-(2 * θ)⁻¹ < τ`. -/
theorem gammaScaleMeasure_exp_second_moment_sub_sq_mean_pos {k θ τ v : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hτ : -(2 * θ)⁻¹ < τ) (hv : 1 ≤ v) :
    0 < v * (k * (k + 1) * θ ^ 2 / (1 + 2 * τ * θ) ^ (k + 2)) -
      (k * θ) ^ 2 / (1 + τ * θ) ^ (2 * (k + 1)) := by
  have hvar := variance_id_mul_exp_neg_mul_gammaScaleMeasure_pos hk hθ hτ
  rw [variance_id_mul_exp_neg_mul_gammaScaleMeasure hk hθ hτ] at hvar
  have h1τθ : 0 < 1 + τ * θ := (gammaScale_rate_add hθ (neg_two_inv_lt_two_mul hθ hτ).1).2.1
  have h1_2τθ : 0 < 1 + 2 * τ * θ := by
    have h2 : 0 < 1 + (2 * τ) * θ :=
      (gammaScale_rate_add hθ (neg_two_inv_lt_two_mul hθ hτ).2).2.1
    linarith
  have hpow_eq : ((1 + τ * θ) ^ (k + 1)) ^ 2 = (1 + τ * θ) ^ (2 * (k + 1)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul h1τθ.le]
    congr 1
    ring
  have hsq_eq : (k * θ / (1 + τ * θ) ^ (k + 1)) ^ 2 =
      (k * θ) ^ 2 / (1 + τ * θ) ^ (2 * (k + 1)) := by
    rw [div_pow, hpow_eq]
  have hsec_pos : 0 ≤ k * (k + 1) * θ ^ 2 / (1 + 2 * τ * θ) ^ (k + 2) := by positivity
  have hv_le : k * (k + 1) * θ ^ 2 / (1 + 2 * τ * θ) ^ (k + 2) ≤
      v * (k * (k + 1) * θ ^ 2 / (1 + 2 * τ * θ) ^ (k + 2)) :=
    le_mul_of_one_le_left hsec_pos hv
  linarith [hvar, hsq_eq]

/-- Mean-variance (`k = μ ^ 2 / s`, `θ = s / μ`) form of
`gammaScaleMeasure_exp_second_moment_sub_sq_mean_pos` for `0 < μ`, `0 < s`, `0 ≤ τ`, and
`1 ≤ v`. -/
theorem gammaScaleMeasure_exp_second_moment_sub_sq_mean_pos_of_mean_var {μ s τ v : ℝ}
    (hμ : 0 < μ) (hs : 0 < s) (hτ : 0 ≤ τ) (hv : 1 ≤ v) :
    0 < v * ((μ ^ 2 + s) / (1 + 2 * τ * (s / μ)) ^ (μ ^ 2 / s + 2)) -
      μ ^ 2 / (1 + τ * (s / μ)) ^ (2 * (μ ^ 2 / s + 1)) := by
  have hk : 0 < μ ^ 2 / s := div_pos (sq_pos_of_pos hμ) hs
  have hθ : 0 < s / μ := div_pos hs hμ
  have hτ' : -(2 * (s / μ))⁻¹ < τ :=
    lt_of_lt_of_le (neg_lt_zero.mpr (inv_pos.mpr (mul_pos two_pos hθ))) hτ
  have hpos := gammaScaleMeasure_exp_second_moment_sub_sq_mean_pos hk hθ hτ' hv
  have hmean : μ ^ 2 / s * (s / μ) = μ := by field_simp [hμ.ne', hs.ne']
  have hsec : μ ^ 2 / s * (μ ^ 2 / s + 1) * (s / μ) ^ 2 = μ ^ 2 + s := by
    field_simp [hμ.ne', hs.ne']
  rwa [hmean, hsec] at hpos

end VariancePositivity

/-! ### Section 4: Exponential Specializations and Sharpness Witnesses -/

section Witnesses

/-- Exponential-power moment specialization for `expMeasure r = gammaMeasure 1 r`: for `0 < r`,
`-1 < q`, and `-r < τ`,
`∫ x, x ^ q * Real.exp (-(τ * x)) ∂expMeasure r = r * Real.Gamma (1 + q) / (r + τ) ^ (1 + q)`. -/
theorem integral_rpow_mul_exp_neg_mul_expMeasure {r q τ : ℝ}
    (hr : 0 < r) (hq : -1 < q) (hτ : -r < τ) :
    ∫ x : ℝ, x ^ q * Real.exp (-(τ * x)) ∂expMeasure r =
      r * Real.Gamma (1 + q) / (r + τ) ^ (1 + q) := by
  rw [expMeasure, integral_rpow_mul_exp_neg_mul_gammaMeasure one_pos hr hq hτ,
    Real.rpow_one, Real.Gamma_one, one_mul]

/-- Natural-power exponential moment specialization for `expMeasure r`: for `n : ℕ`, `0 < r`,
and `-r < τ`,
`∫ x, x ^ n * Real.exp (-(τ * x)) ∂expMeasure r = n ! * r / (r + τ) ^ (n + 1)`. -/
theorem integral_pow_mul_exp_neg_mul_expMeasure {r τ : ℝ}
    (hr : 0 < r) (hτ : -r < τ) (n : ℕ) :
    ∫ x : ℝ, x ^ n * Real.exp (-(τ * x)) ∂expMeasure r =
      (Nat.factorial n : ℝ) * r / (r + τ) ^ (n + 1) := by
  have hq : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integral_rpow_mul_exp_neg_mul_expMeasure hr hq hτ
  simp only [Real.rpow_natCast] at h
  rw [h, add_comm (1 : ℝ) (n : ℝ), Real.Gamma_nat_eq_factorial,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, mul_comm r]

/-- Unit-shape (`k = 1`) exponential specialization of
`integral_id_mul_exp_neg_mul_gammaScaleMeasure`:
`∫ x, x * Real.exp (-(τ * x)) ∂gammaScaleMeasure 1 θ = θ / (1 + τ * θ) ^ 2`. -/
theorem integral_id_mul_exp_neg_mul_gammaScaleMeasure_one {θ τ : ℝ}
    (hθ : 0 < θ) (hτ : -θ⁻¹ < τ) :
    ∫ x : ℝ, x * Real.exp (-(τ * x)) ∂gammaScaleMeasure 1 θ = θ / (1 + τ * θ) ^ 2 := by
  rw [integral_id_mul_exp_neg_mul_gammaScaleMeasure one_pos hθ hτ, one_mul, one_add_one_eq_two,
    Real.rpow_two]

/-- Concrete numerical witness (`k = 1`, `θ = 1`, `τ = 1`):
`∫ x, x * Real.exp (-x) ∂expMeasure 1 = 1 / 4`. -/
theorem integral_id_mul_exp_neg_one_expMeasure_one :
    ∫ x : ℝ, x * Real.exp (-x) ∂expMeasure 1 = 1 / 4 := by
  have h := integral_id_mul_exp_neg_mul_gammaScaleMeasure_one one_pos (τ := 1) (by norm_num)
  rw [gammaScaleMeasure_one_eq_expMeasure, inv_one] at h
  simpa using h.trans (by norm_num)

/-- **Rate sharpness witness**: when `τ ≤ -r`, `x ↦ x ^ q * Real.exp (-(τ * x))` is not
integrable under `gammaMeasure a r` for any exponent `q : ℝ`. -/
theorem not_integrable_rpow_mul_exp_neg_mul_gammaMeasure_of_le {a r q τ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hτ : τ ≤ -r) :
    ¬ Integrable (fun x : ℝ ↦ x ^ q * Real.exp (-(τ * x))) (gammaMeasure a r) := by
  rw [integrable_rpow_mul_exp_neg_mul_gammaMeasure_iff ha hr]
  intro h
  linarith [h.2]

/-- **Natural-power rate sharpness witness**: when `τ ≤ -r`, `x ↦ x ^ n * Real.exp (-(τ * x))`
is not integrable under `gammaMeasure a r` for any `n : ℕ`. -/
theorem not_integrable_pow_mul_exp_neg_mul_gammaMeasure_of_le {a r τ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hτ : τ ≤ -r) (n : ℕ) :
    ¬ Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(τ * x))) (gammaMeasure a r) := by
  rw [integrable_pow_mul_exp_neg_mul_gammaMeasure_iff ha hr n]
  linarith

/-- Concrete boundary rate sharpness witness (`a = 1`, `r = 1`, `n = 1`, `τ = -1 = -r`):
`x ↦ x * Real.exp x` is not integrable under `gammaMeasure 1 1`. -/
theorem not_integrable_id_mul_exp_gammaMeasure_one_one :
    ¬ Integrable (fun x : ℝ ↦ x * Real.exp x) (gammaMeasure 1 1) := by
  have h := not_integrable_pow_mul_exp_neg_mul_gammaMeasure_of_le
    one_pos one_pos (τ := -1) le_rfl 1
  simpa only [pow_one, neg_mul, neg_neg, one_mul] using h

/-- Concrete boundary power sharpness witness (`a = 1`, `r = 1`, `q = -1 = -a`, `τ = 1 > -r`):
`x ↦ x ^ (-1 : ℝ) * Real.exp (-x)` is not integrable under `gammaMeasure 1 1`. -/
theorem not_integrable_inv_mul_exp_neg_one_gammaMeasure_one :
    ¬ Integrable (fun x : ℝ ↦ x ^ (-1 : ℝ) * Real.exp (-x)) (gammaMeasure 1 1) := by
  rw [show (fun x : ℝ ↦ x ^ (-1 : ℝ) * Real.exp (-x)) =
      fun x : ℝ ↦ x ^ (-1 : ℝ) * Real.exp (-(1 * x)) by ext x; simp,
    integrable_rpow_mul_exp_neg_mul_gammaMeasure_iff one_pos one_pos]
  norm_num

end Witnesses

/-! ### Section 5: Density-Form Moments and Exponential Integrability on `(0, ∞)` -/

section GammaPDFReal

private lemma integrableOn_Ioi_mul_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {f : ℝ → ℝ} (hf : Integrable f (gammaMeasure a r)) :
    IntegrableOn (fun s ↦ f s * gammaPDFReal a r s) (Ioi 0) := by
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hr] at hf
  refine hf.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg (mem_Ioi.mp hs).le, mul_comm]

private lemma integral_Ioi_mul_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), f s * gammaPDFReal a r s = ∫ s : ℝ, f s ∂gammaMeasure a r := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr f]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  simp only [smul_eq_mul]
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg (mem_Ioi.mp hs).le, mul_comm]

private lemma integrableOn_pow_mul_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * gammaPDFReal a r s) (Ioi 0) :=
  integrableOn_Ioi_mul_gammaPDFReal ha hr (TauCeti.Probability.integrable_pow_gammaMeasure ha hr k)

/-- Unit integral of `gammaPDFReal a r` on `(0, ∞)`:
`∫ s in Ioi 0, gammaPDFReal a r s = 1`. -/
theorem gammaPDFReal_integral_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), gammaPDFReal a r s = 1 := by
  have _ : IsProbabilityMeasure (gammaMeasure a r) :=
    isProbabilityMeasure_gammaMeasure ha hr
  have h := integral_Ioi_mul_gammaPDFReal ha hr (fun _ : ℝ ↦ (1 : ℝ))
  simp only [one_mul, integral_const, smul_eq_mul, Measure.real, measure_univ,
    ENNReal.toReal_one, mul_one] at h
  exact h

/-- First moment of `gammaPDFReal a r` on `(0, ∞)`:
`∫ s in Ioi 0, s * gammaPDFReal a r s = a / r`. -/
theorem gammaPDFReal_mean_eq_div {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), s * gammaPDFReal a r s = a / r :=
  (integral_Ioi_mul_gammaPDFReal ha hr (fun s : ℝ ↦ s)).trans
    (TauCeti.Probability.integral_id_gammaMeasure ha hr)

/-- Second raw moment of `gammaPDFReal a r` on `(0, ∞)`:
`∫ s in Ioi 0, s ^ 2 * gammaPDFReal a r s = a * (a + 1) / r ^ 2`. -/
theorem gammaPDFReal_secondMoment_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), s ^ 2 * gammaPDFReal a r s = a * (a + 1) / r ^ 2 :=
  (integral_Ioi_mul_gammaPDFReal ha hr (fun s : ℝ ↦ s ^ 2)).trans
    (TauCeti.Probability.integral_sq_gammaMeasure ha hr)

/-- Variance of `gammaPDFReal a r` on `(0, ∞)`:
`∫ s in Ioi 0, (s - a / r) ^ 2 * gammaPDFReal a r s = a / r ^ 2`. -/
theorem gammaPDFReal_variance_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), (s - a / r) ^ 2 * gammaPDFReal a r s = a / r ^ 2 := by
  have h2 : IntegrableOn (fun s : ℝ ↦ s ^ 2 * gammaPDFReal a r s) (Ioi 0) :=
    integrableOn_pow_mul_gammaPDFReal ha hr 2
  have h1_base : IntegrableOn (fun s : ℝ ↦ s * gammaPDFReal a r s) (Ioi 0) := by
    simpa only [pow_one] using integrableOn_pow_mul_gammaPDFReal ha hr 1
  have h1 : IntegrableOn (fun s : ℝ ↦ (2 * (a / r)) * (s * gammaPDFReal a r s)) (Ioi 0) :=
    h1_base.const_mul (2 * (a / r))
  have h0 : IntegrableOn (fun s : ℝ ↦ (a / r) ^ 2 * gammaPDFReal a r s) (Ioi 0) :=
    ((TauCeti.Probability.integrable_gammaPDFReal ha hr).integrableOn).const_mul ((a / r) ^ 2)
  have hcongr : EqOn (fun s : ℝ ↦ (s - a / r) ^ 2 * gammaPDFReal a r s)
      (fun s : ℝ ↦ (s ^ 2 * gammaPDFReal a r s -
        (2 * (a / r)) * (s * gammaPDFReal a r s)) +
        (a / r) ^ 2 * gammaPDFReal a r s) (Ioi 0) := fun s _ ↦ by ring1
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hadd : (∫ s in Ioi (0 : ℝ),
      (s ^ 2 * gammaPDFReal a r s - (2 * (a / r)) * (s * gammaPDFReal a r s)) +
      (a / r) ^ 2 * gammaPDFReal a r s) =
      (∫ s in Ioi (0 : ℝ),
        (s ^ 2 * gammaPDFReal a r s - (2 * (a / r)) * (s * gammaPDFReal a r s))) +
      ∫ s in Ioi (0 : ℝ), (a / r) ^ 2 * gammaPDFReal a r s :=
    integral_add (h2.sub h1) h0
  have hsub : (∫ s in Ioi (0 : ℝ),
      (s ^ 2 * gammaPDFReal a r s - (2 * (a / r)) * (s * gammaPDFReal a r s))) =
      (∫ s in Ioi (0 : ℝ), s ^ 2 * gammaPDFReal a r s) -
      ∫ s in Ioi (0 : ℝ), (2 * (a / r)) * (s * gammaPDFReal a r s) :=
    integral_sub h2 h1
  rw [hadd, hsub, integral_const_mul, integral_const_mul,
    gammaPDFReal_secondMoment_eq ha hr, gammaPDFReal_mean_eq_div ha hr,
    gammaPDFReal_integral_eq_one ha hr]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp
  ring1

/-- Exponentially weighted integrability of `gammaPDFReal a r` on `(0, ∞)` for `ρ < r`. -/
theorem gammaPDFReal_exp_integrableOn {a r ρ : ℝ} (ha : 0 < a) (hr : 0 < r) (hρ : ρ < r) :
    IntegrableOn (fun s ↦ Real.exp (ρ * s) * gammaPDFReal a r s) (Ioi 0) := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 0 * Real.exp (-((-ρ) * x))) (gammaMeasure a r) :=
    integrable_pow_mul_exp_neg_mul_gammaMeasure ha hr (by linarith) 0
  refine (integrableOn_Ioi_mul_gammaPDFReal ha hr hint).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  simp only [pow_zero, one_mul, neg_mul, neg_neg]

/-- Exponential moment of `gammaPDFReal a r` on `(0, ∞)`:
`∫ s in Ioi 0, exp (ρ * s) * gammaPDFReal a r s = (r / (r - ρ)) ^ a` for `ρ < r`. -/
theorem gammaPDFReal_exp_integral {a r ρ : ℝ} (ha : 0 < a) (hr : 0 < r) (hρ : ρ < r) :
    ∫ s in Ioi (0 : ℝ), Real.exp (ρ * s) * gammaPDFReal a r s = (r / (r - ρ)) ^ a := by
  have h := integral_Ioi_mul_gammaPDFReal ha hr (fun x : ℝ ↦ x ^ 0 * Real.exp (-((-ρ) * x)))
  rw [integral_pow_mul_exp_neg_mul_gammaMeasure ha hr (by linarith) 0] at h
  simp only [pow_zero, one_mul, neg_mul, neg_neg] at h
  rw [h, Nat.cast_zero, add_zero, div_self (Real.Gamma_pos_of_pos ha).ne', one_mul,
    ← sub_eq_add_neg, Real.div_rpow hr.le (sub_pos.mpr hρ).le]

end GammaPDFReal

end ProbabilityTheory
