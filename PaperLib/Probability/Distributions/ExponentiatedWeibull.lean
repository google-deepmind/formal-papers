/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Survival.MonotoneHazard
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Probability.Distributions.GeneralizedSibuya.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Univariate Exponentiated Weibull Distribution

Formalizes the three-parameter Mudholkar--Srivastava exponentiated Weibull family
$\mathrm{EW}(a, b, \theta)$ on $\mathbb{R}$ with shape $a > 0$, rate $b > 0$, and outer exponent
$\theta > 0$, defined on $(0, \infty)$ by cumulative distribution function
$F(x) = (1 - e^{-b x^a})^\theta$ and Lebesgue density
$$f(x) = \theta a b x^{a - 1} e^{-b x^a} (1 - e^{-b x^a})^{\theta - 1}.$$

For $\theta = 1$, $\mathrm{EW}(a, b, 1)$ reduces to
`TauCeti.Probability.weibullMeasure a (b ^ (-1 / a))`.
For $0 < \theta \le 1$, expanding $(1 - e^{-b x^a})^{\theta - 1}$ via the generalized binomial
series yields a nonnegative Sibuya-weighted Weibull mixture representation for $x^r f(x)$, giving
real-power moments for all $r \ge 0$ in both Sibuya and $\binom{\theta - 1}{j}$ forms. Combining the
hazard-rate characterization `ProbabilityTheory.isDFR_iff_antitoneOn_hazard` with Cauchy--Schwarz
on the Sibuya series establishes decreasing failure rate (`ProbabilityTheory.IsDFR`) whenever
$0 < a \le 1$ and $0 < \theta \le 1$, contrasting with `¬ IsDFR (ewMeasure a b 1)` for $a > 1$.

## Main declarations

* **Sibuya series helpers**:
  `ProbabilityTheory.sibuyaTerm_eq_prod`, `ProbabilityTheory.sibuyaTermPos`,
  `ProbabilityTheory.sibuyaTermNonneg`, `ProbabilityTheory.sibuyaTerm_le_one`,
  `ProbabilityTheory.hasSum_sibuyaTerm_one`, `ProbabilityTheory.hasSum_sibuyaTerm_mul_sq`.
* **Scaled Weibull--Gamma integral helper**:
  `ProbabilityTheory.integral_Ioi_scaled_weibull_rpow`.
* **Density, measure, CDF, and survival**:
  `ProbabilityTheory.ewPDFReal`, `ProbabilityTheory.ewPDFReal_def`,
  `ProbabilityTheory.ewPDFReal_of_pos`, `ProbabilityTheory.ewPDFReal_of_nonpos`,
  `ProbabilityTheory.ewPDFReal_of_shape_nonpos`, `ProbabilityTheory.ewPDFReal_of_rate_nonpos`,
  `ProbabilityTheory.ewPDFReal_of_power_nonpos`, `ProbabilityTheory.ewPDF`,
  `ProbabilityTheory.ewPDF_def`, `ProbabilityTheory.ewPDF_eq_ofReal`,
  `ProbabilityTheory.ewPDF_of_pos`, `ProbabilityTheory.ewPDF_of_nonpos`,
  `ProbabilityTheory.ewPDF_of_shape_nonpos`, `ProbabilityTheory.ewPDF_of_rate_nonpos`,
  `ProbabilityTheory.ewPDF_of_power_nonpos`, `ProbabilityTheory.toReal_ewPDF`,
  `ProbabilityTheory.ewPDFReal_nonneg`, `ProbabilityTheory.ewPDFReal_pos_iff`,
  `ProbabilityTheory.measurable_ewPDFReal`, `ProbabilityTheory.measurable_ewPDF`,
  `ProbabilityTheory.ewMeasure`, `ProbabilityTheory.ewMeasure_def`,
  `ProbabilityTheory.ewMeasure_of_not_pos`, `ProbabilityTheory.ewMeasure_Iic_zero`,
  `ProbabilityTheory.ae_pos_ewMeasure`, `ProbabilityTheory.nullSingletonClass_ewMeasure`,
  `ProbabilityTheory.integrable_ewMeasure_iff`, `ProbabilityTheory.integral_ewMeasure_eq`,
  `ProbabilityTheory.ewCDF`, `ProbabilityTheory.ewCDF_def`, `ProbabilityTheory.ewCDF_of_nonneg`,
  `ProbabilityTheory.ewCDF_of_neg`, `ProbabilityTheory.ewCDF_of_nonpos`,
  `ProbabilityTheory.ewSurvival`, `ProbabilityTheory.ewSurvival_def`,
  `ProbabilityTheory.ewSurvival_of_nonneg`, `ProbabilityTheory.ewSurvival_of_neg`,
  `ProbabilityTheory.ewSurvival_of_nonpos`, `ProbabilityTheory.ewSurvival_eq_one_sub_ewCDF`,
  `ProbabilityTheory.continuous_ewCDF`, `ProbabilityTheory.hasDerivAt_ewCDF`.
* **Normalization, CDF/survival identification, and Weibull reduction**:
  `ProbabilityTheory.integral_Ioi_ewPDFReal`, `ProbabilityTheory.integrable_ewPDFReal`,
  `ProbabilityTheory.integral_ewPDFReal`, `ProbabilityTheory.lintegral_ewPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_ewMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_ewMeasure_iff`, `ProbabilityTheory.cdf_ewMeasure_eq`,
  `ProbabilityTheory.survivalFun_ewMeasure_eq`,
  `ProbabilityTheory.ewMeasure_theta_one_eq_weibullMeasure`.
* **Real-power and natural moments**:
  `ProbabilityTheory.integrable_rpow_ewMeasure`, `ProbabilityTheory.integral_rpow_ewMeasure`,
  `ProbabilityTheory.integral_rpow_ewMeasure_eq_choose_sub_one`,
  `ProbabilityTheory.integrable_pow_ewMeasure`, `ProbabilityTheory.integral_pow_ewMeasure`.
* **Decreasing failure rate (DFR) characterization and witnesses**:
  `ProbabilityTheory.isDFR_ewMeasure_of_le_one`,
  `ProbabilityTheory.not_isDFR_ewMeasure_of_one_lt`,
  `ProbabilityTheory.isProbabilityMeasure_ewMeasure_witness`,
  `ProbabilityTheory.isDFR_ewMeasure_witness`,
  `ProbabilityTheory.not_isDFR_ewMeasure_witness`.

## References

* Ashok Kumar Pathak, Mohd. Arshad, Qazi J. Azhad, Mukti Khetan, Arvind Pandey, *A Novel
  Bivariate Generalized Weibull Distribution with Properties and Applications*, arXiv:2107.11998
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Generalized binomial series and Sibuya term helpers -/

section BinomialAndSibuya

private lemma mul_choose_succ (θ : ℝ) (j : ℕ) :
    θ * Ring.choose (θ - 1) j = (j + 1 : ℝ) * Ring.choose θ (j + 1) := by
  have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
    descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
    Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one,
    npow_one, npow_zero, one_smul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hfac, hj1]

/-- Product representation of the $j$-th Sibuya binomial term:
$(-1)^j \binom{\theta}{j + 1} = \frac{\theta}{j + 1} \prod_{i=0}^{j-1} (1 - \theta / (i + 1))$. -/
theorem sibuyaTerm_eq_prod (θ : ℝ) (j : ℕ) :
    (-1 : ℝ) ^ j * Ring.choose θ (j + 1) =
      (θ / (j + 1 : ℝ)) * ∏ i ∈ Finset.range j, (1 - θ / (i + 1 : ℝ)) := by
  rw [← genSibuyaPMF_one_left_eq_choose, genSibuyaPMF_eq_prod le_rfl (Nat.le_add_left 1 j)]
  simp only [Nat.cast_one, Nat.cast_add]
  congr 1
  · ring
  · refine Finset.prod_congr rfl fun i _hi ↦ ?_
    ring

/-- Strict positivity of the Sibuya binomial term $(-1)^j \binom{\theta}{j + 1}$ for
$0 < \theta < 1$. (At $\theta = 1$, the term vanishes for all $j \ge 1$; see
`ProbabilityTheory.sibuyaTermNonneg`.) -/
theorem sibuyaTermPos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (j : ℕ) :
    0 < (-1 : ℝ) ^ j * Ring.choose θ (j + 1) := by
  rw [← genSibuyaPMF_one_left_eq_choose]
  exact genSibuyaPMF_pos le_rfl hθ0 (by simpa using hθ1) (Nat.le_add_left 1 j)

/-- Nonnegativity of the Sibuya binomial term $(-1)^j \binom{\theta}{j + 1}$ for
$0 \le \theta \le 1$. -/
theorem sibuyaTermNonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (j : ℕ) :
    0 ≤ (-1 : ℝ) ^ j * Ring.choose θ (j + 1) := by
  rw [← genSibuyaPMF_one_left_eq_choose]
  exact genSibuyaPMF_nonneg le_rfl hθ0 (by simpa using hθ1) (j + 1)

/-- Upper bound $(-1)^j \binom{\theta}{j + 1} \le 1$ for $0 \le \theta \le 1$. -/
theorem sibuyaTerm_le_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (j : ℕ) :
    (-1 : ℝ) ^ j * Ring.choose θ (j + 1) ≤ 1 := by
  rw [sibuyaTerm_eq_prod]
  have h2 : ∏ i ∈ Finset.range j, (1 - θ / (i + 1 : ℝ)) ≤ 1 := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hk_nonneg : 0 ≤ 1 - θ / (k + 1 : ℝ) :=
        sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
      have hk_le : 1 - θ / (k + 1 : ℝ) ≤ 1 := sub_le_self 1 (div_nonneg hθ0 (by positivity))
      exact (mul_le_mul ih hk_le hk_nonneg zero_le_one).trans_eq (one_mul 1)
  have h1 : θ / (j + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range j, (1 - θ / (i + 1 : ℝ)) :=
    Finset.prod_nonneg fun i _hi ↦ sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  exact (mul_le_mul h1 h2 hprod_nonneg zero_le_one).trans_eq (one_mul 1)

private lemma hasSum_sibuyaTerm_one_of_le_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1)) 1 := by
  have hs := hasSum_genSibuyaPMF (m := 1) le_rfl hθ0 (by simpa using hθ1)
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.range_one, Finset.sum_singleton, genSibuyaPMF_zero, sub_zero,
    genSibuyaPMF_one_left_eq_choose] at hs
  exact hs

private lemma hasSum_sibuyaTerm_one_add_one {θ : ℝ}
    (hθ : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1)) 1) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose (θ + 1) (j + 1)) 1 := by
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * Ring.choose θ j
  have hf_succ : HasSum (fun j : ℕ ↦ f (j + 1)) (-1) := by
    refine hθ.neg.congr_fun fun j ↦ ?_
    simp only [f, pow_succ]
    ring
  have hf : HasSum f 0 := by
    have h0 := hf_succ.zero_add
    have hf0 : f 0 = 1 := by simp [f]
    rwa [hf0, add_neg_cancel] at h0
  simpa only [zero_add] using (hf.add hθ).congr_fun fun j ↦ by
    simp only [f, Ring.choose_succ_succ]
    ring

/-- For every $\theta > 0$, the Sibuya binomial series sums to $1$:
$\sum_{j=0}^\infty (-1)^j \binom{\theta}{j + 1} = 1$. -/
theorem hasSum_sibuyaTerm_one {θ : ℝ} (hθ : 0 < θ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1)) 1 := by
  set k : ℕ := Nat.ceil θ - 1
  have hk_ceil : Nat.ceil θ = k + 1 := (Nat.sub_add_cancel (Nat.ceil_pos.mpr hθ)).symm
  have hk_lt : (k : ℝ) < θ := by
    have hlt := Nat.ceil_lt_add_one hθ.le
    rw [hk_ceil, Nat.cast_add, Nat.cast_one] at hlt
    linarith
  have hk_le : θ ≤ (k : ℝ) + 1 := by
    have hle := Nat.le_ceil θ
    rwa [hk_ceil, Nat.cast_add, Nat.cast_one] at hle
  set θ₀ : ℝ := θ - (k : ℝ)
  have hθ₀_pos : 0 < θ₀ := sub_pos.mpr hk_lt
  have hθ₀_le : θ₀ ≤ 1 := sub_le_iff_le_add'.mpr hk_le
  have hind : ∀ n : ℕ,
      HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose (θ₀ + (n : ℝ)) (j + 1)) 1 := by
    intro n
    induction n with
    | zero => simpa using hasSum_sibuyaTerm_one_of_le_one hθ₀_pos hθ₀_le
    | succ n ih =>
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using hasSum_sibuyaTerm_one_add_one ih
  simpa [θ₀] using hind k

/-- Second-moment Sibuya exponential series for $\theta \in \mathbb{R}$ and $z > 0$:
$\sum_{j=0}^\infty (-1)^j \binom{\theta}{j + 1} (j + 1)^2 e^{-(j + 1) z}
  = \theta e^{-z} (1 - e^{-z})^{\theta - 2} (1 - \theta e^{-z})$. -/
theorem hasSum_sibuyaTerm_mul_sq (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ 2) *
        Real.exp (-((j + 1 : ℝ) * z)))
      (θ * Real.exp (-z) * (1 - Real.exp (-z)) ^ (θ - 2) * (1 - θ * Real.exp (-z))) := by
  set x : ℝ := Real.exp (-z)
  have hx_pos : 0 < x := Real.exp_pos (-z)
  have hx_lt : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have hx_neg_abs : |-x| < 1 := by rw [abs_neg]; exact abs_lt.mpr ⟨by linarith, hx_lt⟩
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt
  have hs1 := Real.hasSum_ringChoose_mul_pow (θ - 1) hx_neg_abs
  have hs2 := (Real.hasSum_ringChoose_mul_pow (θ - 2) hx_neg_abs).mul_left (-((θ - 1) * x))
  rw [← sub_eq_add_neg] at hs1 hs2
  let g : ℕ → ℝ := fun j ↦ (j : ℝ) * Ring.choose (θ - 1) j * (-x) ^ j
  have hs2' : HasSum g (0 + -((θ - 1) * x) * (1 - x) ^ (θ - 2)) := by
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    refine HasSum.zero_add (hs2.congr_fun fun k ↦ ?_)
    have hmc : (θ - 1) * Ring.choose (θ - 2) k = (k + 1 : ℝ) * Ring.choose (θ - 1) (k + 1) := by
      simpa [show (θ - 1 : ℝ) - 1 = θ - 2 by ring] using mul_choose_succ (θ - 1) k
    have hterm :
        -((θ - 1) * x) * (Ring.choose (θ - 2) k * (-x) ^ k) =
          ((k + 1 : ℕ) : ℝ) * Ring.choose (θ - 1) (k + 1) * (-x) ^ (k + 1) := by
      rw [Nat.cast_add, Nat.cast_one, pow_succ (-x)]
      calc
        -((θ - 1) * x) * (Ring.choose (θ - 2) k * (-x) ^ k)
            = ((θ - 1) * Ring.choose (θ - 2) k) * ((-x) ^ k * -x) := by ring
        _ = (k + 1 : ℝ) * Ring.choose (θ - 1) (k + 1) * ((-x) ^ k * -x) := by rw [hmc]
    exact hterm.symm
  have hs_add := (hs1.add hs2').mul_left (θ * x)
  have hrhs :
      (θ * x) * ((1 - x) ^ (θ - 1) + (0 + -((θ - 1) * x) * (1 - x) ^ (θ - 2))) =
        θ * x * (1 - x) ^ (θ - 2) * (1 - θ * x) := by
    have hrpow : (1 - x) ^ (θ - 1) = (1 - x) ^ (θ - 2) * (1 - x) := by
      rw [show θ - 1 = (θ - 2) + 1 by ring, Real.rpow_add h1x_pos, Real.rpow_one]
    rw [hrpow]
    ring
  rw [hrhs] at hs_add
  refine hs_add.congr_fun fun j ↦ ?_
  have hmc := mul_choose_succ θ j
  have hexp : x * x ^ j = Real.exp (-((j + 1 : ℝ) * z)) := by
    simp only [x]
    rw [← exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  have hneg : (-x) ^ j = (-1 : ℝ) ^ j * x ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
  have hterm :
      (θ * x) * (Ring.choose (θ - 1) j * (-x) ^ j + (j : ℝ) * Ring.choose (θ - 1) j * (-x) ^ j) =
        (-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ 2) *
          Real.exp (-((j + 1 : ℝ) * z)) := by
    rw [hneg]
    calc
      (θ * x) * (Ring.choose (θ - 1) j * ((-1 : ℝ) ^ j * x ^ j) +
          (j : ℝ) * Ring.choose (θ - 1) j * ((-1 : ℝ) ^ j * x ^ j))
          = (-1 : ℝ) ^ j * (θ * Ring.choose (θ - 1) j) * (j + 1 : ℝ) * (x * x ^ j) := by ring
      _ = (-1 : ℝ) ^ j * ((j + 1 : ℝ) * Ring.choose θ (j + 1)) * (j + 1 : ℝ) *
            Real.exp (-((j + 1 : ℝ) * z)) := by rw [hmc, hexp]
      _ = (-1 : ℝ) ^ j * Ring.choose θ (j + 1) * ((j + 1 : ℝ) ^ 2) *
            Real.exp (-((j + 1 : ℝ) * z)) := by ring
  exact hterm.symm

end BinomialAndSibuya

/-! ### 2. Scaled Weibull--Gamma integral helper -/

section GammaIntegrals

/-- Normalized scaled Weibull--Gamma moment integral over $(0, \infty)$ for $a > 0$, $c > 0$,
and $r > -a$:
$\int_0^\infty a c x^{r + a - 1} e^{-c x^a}\,\mathrm{d}x = \frac{\Gamma(1 + r / a)}{c^{r / a}}$. -/
theorem integral_Ioi_scaled_weibull_rpow {a c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hr : -a < r) :
    ∫ x in Set.Ioi (0 : ℝ), a * c * x ^ (r + a - 1) * Real.exp (-c * x ^ a) =
      Real.Gamma (1 + r / a) / c ^ (r / a) := by
  have hq : -1 < r + a - 1 := by linarith
  have hcongr :
      (fun x : ℝ ↦ a * c * x ^ (r + a - 1) * Real.exp (-c * x ^ a)) =
        fun x : ℝ ↦ (a * c) * (x ^ (r + a - 1) * Real.exp (-c * x ^ a)) := by
    ext x; ring
  rw [hcongr, integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow ha hq hc,
    show r + a - 1 + 1 = r + a by ring, neg_div, Real.rpow_neg hc.le ((r + a) / a)]
  have hdiv : (r + a) / a = 1 + r / a := by field_simp [ha.ne']; ring
  have hpow : c ^ (1 + r / a) = c * c ^ (r / a) := by
    rw [Real.rpow_add hc, Real.rpow_one]
  rw [hdiv, hpow]
  have hcr : c ^ (r / a) ≠ 0 := (Real.rpow_pos_of_pos hc (r / a)).ne'
  field_simp [ha.ne', hc.ne', hcr]

end GammaIntegrals

/-! ### 3. Exponentiated Weibull density, measure, CDF, and survival -/

section EwDefs

variable {a b θ x : ℝ}

/-- Real-valued Lebesgue density of the exponentiated Weibull distribution
$\mathrm{EW}(a, b, \theta)$:
$\theta a b x^{a - 1} e^{-b x^a} (1 - e^{-b x^a})^{\theta - 1}$ for $a, b, \theta, x > 0$, and $0$
otherwise. -/
def ewPDFReal (a b θ x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < θ ∧ 0 < x then
    θ * a * b * x ^ (a - 1) * Real.exp (-b * x ^ a) *
      (1 - Real.exp (-b * x ^ a)) ^ (θ - 1)
  else 0

/-- Definitional expansion of `ProbabilityTheory.ewPDFReal`. -/
theorem ewPDFReal_def (a b θ x : ℝ) :
    ewPDFReal a b θ x =
      if 0 < a ∧ 0 < b ∧ 0 < θ ∧ 0 < x then
        θ * a * b * x ^ (a - 1) * Real.exp (-b * x ^ a) *
          (1 - Real.exp (-b * x ^ a)) ^ (θ - 1)
      else 0 := rfl

/-- Evaluation of `ProbabilityTheory.ewPDFReal` at positive parameters and positive point. -/
@[simp, grind =]
theorem ewPDFReal_of_pos (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hx : 0 < x) :
    ewPDFReal a b θ x =
      θ * a * b * x ^ (a - 1) * Real.exp (-b * x ^ a) *
        (1 - Real.exp (-b * x ^ a)) ^ (θ - 1) := by
  simp [ewPDFReal, ha, hb, hθ, hx]

/-- `ProbabilityTheory.ewPDFReal` vanishes on the nonpositive half-line. -/
@[simp, grind =]
theorem ewPDFReal_of_nonpos (hx : x ≤ 0) (a b θ : ℝ) : ewPDFReal a b θ x = 0 := by
  simp [ewPDFReal, not_lt.mpr hx]

/-- `ProbabilityTheory.ewPDFReal` vanishes when the shape parameter $a \le 0$. -/
@[simp, grind =]
theorem ewPDFReal_of_shape_nonpos (ha : a ≤ 0) (b θ x : ℝ) : ewPDFReal a b θ x = 0 := by
  simp [ewPDFReal, not_lt.mpr ha]

/-- `ProbabilityTheory.ewPDFReal` vanishes when the rate parameter $b \le 0$. -/
@[simp, grind =]
theorem ewPDFReal_of_rate_nonpos (hb : b ≤ 0) (a θ x : ℝ) : ewPDFReal a b θ x = 0 := by
  simp [ewPDFReal, not_lt.mpr hb]

/-- `ProbabilityTheory.ewPDFReal` vanishes when the outer exponent $\theta \le 0$. -/
@[simp, grind =]
theorem ewPDFReal_of_power_nonpos (hθ : θ ≤ 0) (a b x : ℝ) : ewPDFReal a b θ x = 0 := by
  simp [ewPDFReal, not_lt.mpr hθ]

/-- Extended nonnegative Lebesgue density of the exponentiated Weibull distribution
$\mathrm{EW}(a, b, \theta)$. -/
def ewPDF (a b θ x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (ewPDFReal a b θ x)

/-- Definitional expansion of `ProbabilityTheory.ewPDF`. -/
theorem ewPDF_def (a b θ x : ℝ) : ewPDF a b θ x = ENNReal.ofReal (ewPDFReal a b θ x) := rfl

/-- Coercion relation between `ProbabilityTheory.ewPDF` and `ProbabilityTheory.ewPDFReal`. -/
theorem ewPDF_eq_ofReal (a b θ x : ℝ) : ewPDF a b θ x = ENNReal.ofReal (ewPDFReal a b θ x) := rfl

/-- Evaluation of `ProbabilityTheory.ewPDF` at positive parameters and positive point. -/
@[simp, grind =]
theorem ewPDF_of_pos (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hx : 0 < x) :
    ewPDF a b θ x = ENNReal.ofReal
      (θ * a * b * x ^ (a - 1) * Real.exp (-b * x ^ a) *
        (1 - Real.exp (-b * x ^ a)) ^ (θ - 1)) := by
  rw [ewPDF_def, ewPDFReal_of_pos ha hb hθ hx]

/-- `ProbabilityTheory.ewPDF` vanishes on the nonpositive half-line. -/
@[simp, grind =]
theorem ewPDF_of_nonpos (hx : x ≤ 0) (a b θ : ℝ) : ewPDF a b θ x = 0 := by
  rw [ewPDF_def, ewPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- `ProbabilityTheory.ewPDF` vanishes when $a \le 0$. -/
@[simp, grind =]
theorem ewPDF_of_shape_nonpos (ha : a ≤ 0) (b θ x : ℝ) : ewPDF a b θ x = 0 := by
  rw [ewPDF_def, ewPDFReal_of_shape_nonpos ha, ENNReal.ofReal_zero]

/-- `ProbabilityTheory.ewPDF` vanishes when $b \le 0$. -/
@[simp, grind =]
theorem ewPDF_of_rate_nonpos (hb : b ≤ 0) (a θ x : ℝ) : ewPDF a b θ x = 0 := by
  rw [ewPDF_def, ewPDFReal_of_rate_nonpos hb, ENNReal.ofReal_zero]

/-- `ProbabilityTheory.ewPDF` vanishes when $\theta \le 0$. -/
@[simp, grind =]
theorem ewPDF_of_power_nonpos (hθ : θ ≤ 0) (a b x : ℝ) : ewPDF a b θ x = 0 := by
  rw [ewPDF_def, ewPDFReal_of_power_nonpos hθ, ENNReal.ofReal_zero]

/-- Nonnegativity of `ProbabilityTheory.ewPDFReal` everywhere on $\mathbb{R}$. -/
theorem ewPDFReal_nonneg (a b θ x : ℝ) : 0 ≤ ewPDFReal a b θ x := by
  rw [ewPDFReal_def]
  split_ifs with h
  · rcases h with ⟨ha, hb, hθ, hx⟩
    have hexp : Real.exp (-b * x ^ a) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.rpow_pos_of_pos hx a])
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hθ.le ha.le) hb.le)
      (Real.rpow_nonneg hx.le _)) (Real.exp_pos _).le)
      (Real.rpow_nonneg (sub_nonneg.mpr hexp.le) _)
  · exact le_rfl

/-- Strict positivity of `ProbabilityTheory.ewPDFReal` at positive parameters iff $0 < x$. -/
theorem ewPDFReal_pos_iff (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) :
    0 < ewPDFReal a b θ x ↔ 0 < x := by
  constructor
  · contrapose!
    intro hx
    rw [ewPDFReal_of_nonpos hx a b θ]
  · intro hx
    rw [ewPDFReal_of_pos ha hb hθ hx]
    have hexp : Real.exp (-b * x ^ a) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.rpow_pos_of_pos hx a])
    have h1e : 0 < 1 - Real.exp (-b * x ^ a) := sub_pos.mpr hexp
    positivity

/-- Converting `ProbabilityTheory.ewPDF` back to $\mathbb{R}$ recovers
`ProbabilityTheory.ewPDFReal`. -/
@[simp]
theorem toReal_ewPDF (a b θ x : ℝ) : (ewPDF a b θ x).toReal = ewPDFReal a b θ x :=
  ENNReal.toReal_ofReal (ewPDFReal_nonneg a b θ x)

/-- Borel measurability of `ProbabilityTheory.ewPDFReal`. -/
@[fun_prop]
theorem measurable_ewPDFReal (a b θ : ℝ) : Measurable (ewPDFReal a b θ) := by
  have heq : ewPDFReal a b θ = fun x ↦
      if 0 < a ∧ 0 < b ∧ 0 < θ ∧ 0 < x then
        θ * a * b * x ^ (a - 1) * Real.exp (-b * x ^ a) *
          (1 - Real.exp (-b * x ^ a)) ^ (θ - 1)
      else 0 := funext (ewPDFReal_def a b θ)
  rw [heq]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Borel measurability of `ProbabilityTheory.ewPDF`. -/
@[fun_prop]
theorem measurable_ewPDF (a b θ : ℝ) : Measurable (ewPDF a b θ) :=
  (measurable_ewPDFReal a b θ).ennreal_ofReal

/-- The exponentiated Weibull measure $\mathrm{EW}(a, b, \theta)$ on $\mathbb{R}$, defined as
Lebesgue measure weighted by `ProbabilityTheory.ewPDF a b θ`. -/
def ewMeasure (a b θ : ℝ) : Measure ℝ := volume.withDensity (ewPDF a b θ)

/-- Definitional expansion of `ProbabilityTheory.ewMeasure`. -/
theorem ewMeasure_def (a b θ : ℝ) : ewMeasure a b θ = volume.withDensity (ewPDF a b θ) := rfl

/-- Outside the positive orthant $a, b, \theta > 0$, `ProbabilityTheory.ewMeasure` is the zero
measure. -/
@[simp]
theorem ewMeasure_of_not_pos (h : ¬ (0 < a ∧ 0 < b ∧ 0 < θ)) : ewMeasure a b θ = 0 := by
  have hpdf : ewPDF a b θ = 0 := by
    funext y
    simp only [ewPDF_def, ewPDFReal_def]
    rw [ite_eq_right (fun hy ↦ h ⟨hy.1, hy.2.1, hy.2.2.1⟩), ENNReal.ofReal_zero]
    rfl
  rw [ewMeasure_def, hpdf, withDensity_zero]

/-- `ProbabilityTheory.ewMeasure` assigns zero mass to $(-\infty, 0]$. -/
@[simp, grind =]
theorem ewMeasure_Iic_zero (a b θ : ℝ) : ewMeasure a b θ (Set.Iic 0) = 0 := by
  rw [ewMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  simpa only [Pi.zero_apply] using ewPDF_of_nonpos hy a b θ

/-- An exponentiated Weibull random variable is almost surely strictly positive. -/
theorem ae_pos_ewMeasure (a b θ : ℝ) : ∀ᵐ x ∂ewMeasure a b θ, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Set.Iic_def] using ewMeasure_Iic_zero a b θ

/-- Every exponentiated Weibull measure has null singletons. -/
instance nullSingletonClass_ewMeasure (a b θ : ℝ) :
    NullSingletonClass (ewMeasure a b θ) := by
  rw [ewMeasure_def]
  infer_instance

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability transfer for `ProbabilityTheory.ewMeasure`. -/
theorem integrable_ewMeasure_iff (a b θ : ℝ) {g : ℝ → E} :
    Integrable g (ewMeasure a b θ) ↔ Integrable (fun x ↦ ewPDFReal a b θ x • g x) := by
  rw [ewMeasure_def, funext (ewPDF_eq_ofReal a b θ)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_ewPDFReal a b θ).aemeasurable (ae_of_all _ (ewPDFReal_nonneg a b θ))

/-- Bochner integral transfer for `ProbabilityTheory.ewMeasure`. -/
theorem integral_ewMeasure_eq (a b θ : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂ewMeasure a b θ = ∫ x, ewPDFReal a b θ x • g x := by
  rw [ewMeasure_def, funext (ewPDF_eq_ofReal a b θ)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_ewPDFReal a b θ).aemeasurable (ae_of_all _ (ewPDFReal_nonneg a b θ)) g

end Transfer

/-- Closed-form cumulative distribution function of $\mathrm{EW}(a, b, \theta)$:
$(1 - e^{-b x^a})^\theta$ for $x \ge 0$, and $0$ for $x < 0$. -/
def ewCDF (a b θ x : ℝ) : ℝ :=
  if 0 ≤ x then (1 - Real.exp (-b * x ^ a)) ^ θ else 0

/-- Definitional expansion of `ProbabilityTheory.ewCDF`. -/
theorem ewCDF_def (a b θ x : ℝ) :
    ewCDF a b θ x = if 0 ≤ x then (1 - Real.exp (-b * x ^ a)) ^ θ else 0 := rfl

/-- Evaluation of `ProbabilityTheory.ewCDF` on $[0, \infty)$. -/
@[simp, grind =]
theorem ewCDF_of_nonneg (hx : 0 ≤ x) (a b θ : ℝ) :
    ewCDF a b θ x = (1 - Real.exp (-b * x ^ a)) ^ θ := by
  simp [ewCDF_def, hx]

/-- Evaluation of `ProbabilityTheory.ewCDF` on $(-\infty, 0)$. -/
@[simp, grind =]
theorem ewCDF_of_neg (hx : x < 0) (a b θ : ℝ) : ewCDF a b θ x = 0 := by
  simp [ewCDF_def, not_le.mpr hx]

/-- Evaluation of `ProbabilityTheory.ewCDF` on $(-\infty, 0]$ when $a > 0$ and $\theta > 0$. -/
@[simp, grind =]
theorem ewCDF_of_nonpos (ha : 0 < a) (hθ : 0 < θ) (hx : x ≤ 0) (b : ℝ) :
    ewCDF a b θ x = 0 := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow ha.ne', Real.zero_rpow hθ.ne']
  · exact ewCDF_of_neg hlt a b θ

/-- Closed-form survival function of $\mathrm{EW}(a, b, \theta)$:
$1 - (1 - e^{-b x^a})^\theta$ for $x \ge 0$, and $1$ for $x < 0$. -/
def ewSurvival (a b θ x : ℝ) : ℝ :=
  if 0 ≤ x then 1 - (1 - Real.exp (-b * x ^ a)) ^ θ else 1

/-- Definitional expansion of `ProbabilityTheory.ewSurvival`. -/
theorem ewSurvival_def (a b θ x : ℝ) :
    ewSurvival a b θ x = if 0 ≤ x then 1 - (1 - Real.exp (-b * x ^ a)) ^ θ else 1 := rfl

/-- Evaluation of `ProbabilityTheory.ewSurvival` on $[0, \infty)$. -/
@[simp, grind =]
theorem ewSurvival_of_nonneg (hx : 0 ≤ x) (a b θ : ℝ) :
    ewSurvival a b θ x = 1 - (1 - Real.exp (-b * x ^ a)) ^ θ := by
  simp [ewSurvival_def, hx]

/-- Evaluation of `ProbabilityTheory.ewSurvival` on $(-\infty, 0)$. -/
@[simp, grind =]
theorem ewSurvival_of_neg (hx : x < 0) (a b θ : ℝ) : ewSurvival a b θ x = 1 := by
  simp [ewSurvival_def, not_le.mpr hx]

/-- Evaluation of `ProbabilityTheory.ewSurvival` on $(-\infty, 0]$ when $a > 0$ and $\theta > 0$. -/
@[simp, grind =]
theorem ewSurvival_of_nonpos (ha : 0 < a) (hθ : 0 < θ) (hx : x ≤ 0) (b : ℝ) :
    ewSurvival a b θ x = 1 := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow ha.ne', Real.zero_rpow hθ.ne']
  · exact ewSurvival_of_neg hlt a b θ

/-- Complement relation between `ProbabilityTheory.ewSurvival` and `ProbabilityTheory.ewCDF`. -/
theorem ewSurvival_eq_one_sub_ewCDF (a b θ x : ℝ) :
    ewSurvival a b θ x = 1 - ewCDF a b θ x := by
  rw [ewSurvival_def, ewCDF_def]
  split_ifs <;> ring

/-- Continuity of `ProbabilityTheory.ewCDF a b θ` on $\mathbb{R}$ when $a > 0$ and $\theta > 0$. -/
theorem continuous_ewCDF (ha : 0 < a) (hθ : 0 < θ) : Continuous (ewCDF a b θ) := by
  let g : ℝ → ℝ := fun t ↦ (1 - Real.exp (-b * t ^ a)) ^ θ
  have hg_cont : Continuous g := by
    refine Continuous.rpow_const ?_ (fun _t ↦ Or.inr hθ.le)
    exact continuous_const.sub (continuous_const.mul
      (continuous_id.rpow_const (fun _t ↦ Or.inr ha.le))).rexp
  have hIci : ContinuousOn (ewCDF a b θ) (Set.Ici 0) :=
    hg_cont.continuousOn.congr (fun t ht ↦ ewCDF_of_nonneg ht a b θ)
  have hIic : ContinuousOn (ewCDF a b θ) (Set.Iic 0) :=
    continuousOn_const.congr (fun t ht ↦ ewCDF_of_nonpos ha hθ ht b)
  rw [← continuousOn_univ, ← Set.Ici_union_Iic]
  exact hIci.union_of_isClosed hIic isClosed_Ici isClosed_Iic

/-- Pointwise derivative of `ProbabilityTheory.ewCDF a b θ` on $(0, \infty)$:
$\frac{\mathrm{d}}{\mathrm{d}x} F(x) = f(x)$ for $a, b, \theta, x > 0$. -/
theorem hasDerivAt_ewCDF (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (ewCDF a b θ) (ewPDFReal a b θ x) x := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ a) (a * x ^ (a - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  have hd_exp :
      HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-b * t ^ a))
        (-(Real.exp (-b * x ^ a) * (-b * (a * x ^ (a - 1))))) x := by
    simpa using (hasDerivAt_const x 1).fun_sub (hd_pow.const_mul (-b)).exp
  have hexp_lt : Real.exp (-b * x ^ a) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.rpow_pos_of_pos hx a])
  have h1e_ne : 1 - Real.exp (-b * x ^ a) ≠ 0 := (sub_pos.mpr hexp_lt).ne'
  have hd_outer :
      HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-b * t ^ a)) ^ θ)
        (θ * (1 - Real.exp (-b * x ^ a)) ^ (θ - 1) *
          (-(Real.exp (-b * x ^ a) * (-b * (a * x ^ (a - 1)))))) x := by
    convert (hd_exp.rpow_const (p := θ) (Or.inl h1e_ne)) using 1
    ring
  have heq : ewCDF a b θ =ᶠ[𝓝 x] fun t : ℝ ↦ (1 - Real.exp (-b * t ^ a)) ^ θ := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact ewCDF_of_nonneg ht.le a b θ
  refine (hd_outer.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [ewPDFReal_of_pos ha hb hθ hx]
  ring

end EwDefs

/-! ### 4. Normalization, CDF/survival identification, and Weibull reduction -/

section NormalizationAndLaw

variable {a b θ x : ℝ}

private lemma tendsto_ewCDF_atTop (ha : 0 < a) (hb : 0 < b) :
    Tendsto (ewCDF a b θ) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-b * t ^ a)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ b * t ^ a) atTop atTop :=
      (tendsto_rpow_atTop ha).const_mul_atTop hb
    have hneg : Tendsto (fun t : ℝ ↦ -b * t ^ a) atTop atBot := by
      simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hpow
    exact Real.tendsto_exp_atBot.comp hneg
  have hcont : ContinuousAt (fun u : ℝ ↦ u ^ θ) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  have h2 : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-b * t ^ a)) ^ θ) atTop (𝓝 ((1 : ℝ) ^ θ)) :=
    hcont.tendsto.comp (by simpa only [sub_zero] using tendsto_const_nhds.sub h1)
  rw [Real.one_rpow] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (ewCDF_of_nonneg ht a b θ).symm

/-- Upper-tail integral of `ProbabilityTheory.ewPDFReal` over $(x, \infty)$ for $x \ge 0$:
$\int_x^\infty f(t)\,\mathrm{d}t = 1 - (1 - e^{-b x^a})^\theta$. -/
theorem integral_Ioi_ewPDFReal (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hx : 0 ≤ x) :
    ∫ t in Set.Ioi x, ewPDFReal a b θ t = 1 - (1 - Real.exp (-b * x ^ a)) ^ θ := by
  have hcont : ContinuousWithinAt (ewCDF a b θ) (Set.Ici x) x :=
    (continuous_ewCDF ha hθ).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioi x, HasDerivAt (ewCDF a b θ) (ewPDFReal a b θ t) t :=
    fun t ht ↦ hasDerivAt_ewCDF ha hb hθ (hx.trans_lt ht)
  have hnonneg : ∀ t ∈ Set.Ioi x, 0 ≤ ewPDFReal a b θ t :=
    fun t _ht ↦ ewPDFReal_nonneg a b θ t
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    hcont hderiv hnonneg (tendsto_ewCDF_atTop ha hb)
  rwa [ewCDF_of_nonneg hx a b θ] at hint

/-- Lebesgue integrability of `ProbabilityTheory.ewPDFReal a b θ` on $\mathbb{R}$ for all
parameters $a, b, \theta \in \mathbb{R}$. -/
theorem integrable_ewPDFReal (a b θ : ℝ) : Integrable (ewPDFReal a b θ) := by
  by_cases hvalid : 0 < a ∧ 0 < b ∧ 0 < θ
  · rcases hvalid with ⟨ha, hb, hθ⟩
    have hcont : ContinuousWithinAt (ewCDF a b θ) (Set.Ici 0) 0 :=
      (continuous_ewCDF ha hθ).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (ewCDF a b θ) (ewPDFReal a b θ t) t :=
      fun t ht ↦ hasDerivAt_ewCDF ha hb hθ ht
    have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ ewPDFReal a b θ t :=
      fun t _ht ↦ ewPDFReal_nonneg a b θ t
    have hint_Ioi : IntegrableOn (ewPDFReal a b θ) (Set.Ioi 0) :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
        hcont hderiv hnonneg (tendsto_ewCDF_atTop ha hb)
    refine (integrableOn_iff_integrable_of_support_subset fun t ht ↦ ?_).mp hint_Ioi
    by_contra ht'
    exact ht (ewPDFReal_of_nonpos (not_lt.mp ht') a b θ)
  · have hzero : ewPDFReal a b θ = fun _t ↦ 0 := by
      funext t
      simp only [ewPDFReal_def]
      exact ite_eq_right (fun ht ↦ hvalid ⟨ht.1, ht.2.1, ht.2.2.1⟩)
    rw [hzero]
    exact integrable_zero ℝ ℝ volume

/-- Unit total integral of `ProbabilityTheory.ewPDFReal a b θ` for $a, b, \theta > 0$. -/
theorem integral_ewPDFReal (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) :
    ∫ t, ewPDFReal a b θ t = 1 := by
  have hsupp : ∀ t ∉ Set.Ioi (0 : ℝ), ewPDFReal a b θ t = 0 :=
    fun t ht ↦ ewPDFReal_of_nonpos (not_lt.mp ht) a b θ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    integral_Ioi_ewPDFReal ha hb hθ le_rfl]
  simp [Real.zero_rpow ha.ne', Real.zero_rpow hθ.ne']

/-- Unit Lebesgue integral of `ProbabilityTheory.ewPDF a b θ` for $a, b, \theta > 0$. -/
theorem lintegral_ewPDF_eq_one (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) :
    ∫⁻ t, ewPDF a b θ t = 1 := by
  simp_rw [ewPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ewPDFReal a b θ)
    (ae_of_all _ (ewPDFReal_nonneg a b θ)), integral_ewPDFReal ha hb hθ, ENNReal.ofReal_one]

/-- `ProbabilityTheory.ewMeasure a b θ` is a probability measure whenever $a, b, \theta > 0$. -/
theorem isProbabilityMeasure_ewMeasure (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) :
    IsProbabilityMeasure (ewMeasure a b θ) := by
  refine ⟨?_⟩
  rw [ewMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_ewPDF_eq_one ha hb hθ]

/-- Characterization of when `ProbabilityTheory.ewMeasure a b θ` is a probability measure. -/
@[simp]
theorem isProbabilityMeasure_ewMeasure_iff :
    IsProbabilityMeasure (ewMeasure a b θ) ↔ 0 < a ∧ 0 < b ∧ 0 < θ := by
  refine ⟨fun hp ↦ ?_, fun ⟨ha, hb, hθ⟩ ↦ isProbabilityMeasure_ewMeasure ha hb hθ⟩
  by_contra h
  rw [ewMeasure_of_not_pos h] at hp
  have hone : (0 : Measure ℝ) Set.univ = 1 := hp.measure_univ
  simp at hone

private lemma measureReal_ewMeasure {s : Set ℝ} (hs : MeasurableSet s) :
    (ewMeasure a b θ).real s = ∫ t in s, ewPDFReal a b θ t := by
  rw [ewMeasure_def, funext (ewPDF_eq_ofReal a b θ)]
  exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (ae_of_all _ (ewPDFReal_nonneg a b θ)) hs.nullMeasurableSet
    (integrable_ewPDFReal a b θ).integrableOn.aemeasurable

/-- Closed-form CDF of `ProbabilityTheory.ewMeasure a b θ` for $a, b, \theta > 0$. -/
theorem cdf_ewMeasure_eq (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (x : ℝ) :
    cdf (ewMeasure a b θ) x = ewCDF a b θ x := by
  have hp : IsProbabilityMeasure (ewMeasure a b θ) := isProbabilityMeasure_ewMeasure ha hb hθ
  rw [cdf_eq_real]
  by_cases hx : x ≤ 0
  · rw [measureReal_ewMeasure measurableSet_Iic, ewCDF_of_nonpos ha hθ hx b]
    exact integral_eq_zero_of_ae
      ((ae_restrict_mem measurableSet_Iic).mono fun t ht ↦ ewPDFReal_of_nonpos (ht.trans hx) a b θ)
  · have hx_pos : 0 < x := not_le.mp hx
    have huniv : (ewMeasure a b θ).real Set.univ = 1 := by
      simp [measureReal_def, hp.measure_univ]
    rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, huniv,
      measureReal_ewMeasure measurableSet_Ioi, integral_Ioi_ewPDFReal ha hb hθ hx_pos.le,
      ewCDF_of_nonneg hx_pos.le a b θ]
    ring

/-- Closed-form survival function of `ProbabilityTheory.ewMeasure a b θ` for $a, b, \theta > 0$. -/
theorem survivalFun_ewMeasure_eq (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (x : ℝ) :
    survivalFun (ewMeasure a b θ) x = ewSurvival a b θ x := by
  rw [survivalFun_def, cdf_ewMeasure_eq ha hb hθ x, ewSurvival_eq_one_sub_ewCDF]

/-- Weibull specialization at $\theta = 1$: for $a > 0$ and $b > 0$,
`ewMeasure a b 1 = TauCeti.Probability.weibullMeasure a (b ^ (-1 / a))`. -/
theorem ewMeasure_theta_one_eq_weibullMeasure (ha : 0 < a) (hb : 0 < b) :
    ewMeasure a b 1 = TauCeti.Probability.weibullMeasure a (b ^ (-1 / a)) := by
  set lam : ℝ := b ^ (-1 / a)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hb (-1 / a)
  rw [ewMeasure_def, TauCeti.Probability.weibullMeasure_def]
  congr 1
  funext y
  rw [ewPDF_eq_ofReal, TauCeti.Probability.weibullPDF_eq_ofReal]
  congr 1
  by_cases hy : 0 < y
  · rw [ewPDFReal_of_pos ha hb one_pos hy, TauCeti.Probability.weibullPDFReal_of_pos ha hlam hy]
    have hlam_a : lam ^ a = b⁻¹ := by
      simp only [lam]
      rw [← Real.rpow_mul hb.le, show (-1 / a) * a = -1 by field_simp [ha.ne'],
        Real.rpow_neg_one]
    have hexp : -(y / lam) ^ a = -b * y ^ a := by
      rw [Real.div_rpow hy.le hlam.le, hlam_a, div_inv_eq_mul]
      ring
    have hpow : (y / lam) ^ (a - 1) = y ^ (a - 1) / (b⁻¹ / lam) := by
      rw [Real.div_rpow hy.le hlam.le, Real.rpow_sub_one hlam.ne', hlam_a]
    rw [hexp, hpow, sub_self, Real.rpow_zero, mul_one, one_mul]
    field_simp [hb.ne', hlam.ne']
  · have hy' : y ≤ 0 := not_lt.mp hy
    rw [ewPDFReal_of_nonpos hy' a b 1, TauCeti.Probability.weibullPDFReal_of_nonpos hy' a lam]

end NormalizationAndLaw

/-! ### 5. Real-power and natural moments -/

section Moments

private noncomputable def ewMomentTerm (a b θ r : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
      (a * ((j + 1 : ℝ) * b) * x ^ (r + a - 1) * Real.exp (-((j + 1 : ℝ) * b) * x ^ a))
  else 0

private lemma measurable_ewMomentTerm (a b θ r : ℝ) (j : ℕ) :
    Measurable (ewMomentTerm a b θ r j) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma ewMomentTerm_nonneg {a b θ r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (j : ℕ) (x : ℝ) :
    0 ≤ ewMomentTerm a b θ r j x := by
  simp only [ewMomentTerm]
  split_ifs with hx
  · exact mul_nonneg (sibuyaTermNonneg hθ0 hθ1 j) (by positivity)
  · exact le_rfl

private lemma hasSum_ewMomentTerm {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (r x : ℝ) :
    HasSum (fun j : ℕ ↦ ewMomentTerm a b θ r j x) (ewPDFReal a b θ x * x ^ r) := by
  by_cases hx : 0 < x
  · set u : ℝ := Real.exp (-b * x ^ a)
    have hu_pos : 0 < u := Real.exp_pos (-b * x ^ a)
    have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.rpow_pos_of_pos hx a])
    have hu_neg_abs : |-u| < 1 := by rw [abs_neg]; exact abs_lt.mpr ⟨by linarith, hu_lt⟩
    set C : ℝ := θ * a * b * x ^ (r + a - 1) * Real.exp (-b * x ^ a)
    have hs := (Real.hasSum_ringChoose_mul_pow (θ - 1) hu_neg_abs).mul_left C
    rw [← sub_eq_add_neg] at hs
    have hrhs : C * (1 - u) ^ (θ - 1) = ewPDFReal a b θ x * x ^ r := by
      rw [ewPDFReal_of_pos ha hb hθ hx]
      have hxpow : x ^ (r + a - 1) = x ^ (a - 1) * x ^ r := by
        rw [show r + a - 1 = (a - 1) + r by ring, Real.rpow_add hx]
      simp only [C, u, hxpow]
      ring
    rw [hrhs] at hs
    refine hs.congr_fun fun j ↦ ?_
    have hmc := mul_choose_succ θ j
    have hexp : Real.exp (-b * x ^ a) * u ^ j = Real.exp (-((j + 1 : ℝ) * b) * x ^ a) := by
      simp only [u]
      rw [← exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    have hneg : (-u) ^ j = (-1 : ℝ) ^ j * u ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
    have hterm :
        C * (Ring.choose (θ - 1) j * (-u) ^ j) =
          ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
            (a * ((j + 1 : ℝ) * b) * x ^ (r + a - 1) *
              Real.exp (-((j + 1 : ℝ) * b) * x ^ a)) := by
      rw [hneg]
      calc
        C * (Ring.choose (θ - 1) j * ((-1 : ℝ) ^ j * u ^ j))
            = (-1 : ℝ) ^ j * (θ * Ring.choose (θ - 1) j) *
                (a * b * x ^ (r + a - 1) * (Real.exp (-b * x ^ a) * u ^ j)) := by
          simp only [C]; ring
        _ = (-1 : ℝ) ^ j * ((j + 1 : ℝ) * Ring.choose θ (j + 1)) *
              (a * b * x ^ (r + a - 1) * Real.exp (-((j + 1 : ℝ) * b) * x ^ a)) := by
          rw [hmc, hexp]
        _ = ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
              (a * ((j + 1 : ℝ) * b) * x ^ (r + a - 1) *
                Real.exp (-((j + 1 : ℝ) * b) * x ^ a)) := by
          ring
    simpa only [ewMomentTerm, ite_eq_left hx] using hterm.symm
  · have hterm0 : ∀ j : ℕ, ewMomentTerm a b θ r j x = 0 := fun j ↦ by
      rw [ewMomentTerm, ite_eq_right hx]
    simp_rw [hterm0, ewPDFReal_of_nonpos (not_lt.mp hx), zero_mul]
    exact hasSum_zero

private lemma integrable_ewMomentTerm {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) {r : ℝ} (hr : -a < r) (j : ℕ) :
    Integrable (ewMomentTerm a b θ r j) := by
  set c : ℝ := (j + 1 : ℝ) * b
  have hc : 0 < c := by positivity
  set lam : ℝ := c ^ (-1 / a)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hc (-1 / a)
  have hw_int : Integrable (fun x : ℝ ↦ TauCeti.Probability.weibullPDFReal a lam x * x ^ r) := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_weibullMeasure_iff a lam).mp
        ((TauCeti.Probability.integrable_rpow_weibullMeasure_iff ha hlam r).mpr hr)
  refine (hw_int.const_mul ((-1 : ℝ) ^ j * Ring.choose θ (j + 1))).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : 0 < x
  · rw [ewMomentTerm, ite_eq_left hx, TauCeti.Probability.weibullPDFReal_of_pos ha hlam hx]
    have hlam_a : lam ^ a = c⁻¹ := by
      simp only [lam]
      rw [← Real.rpow_mul hc.le, show (-1 / a) * a = -1 by field_simp [ha.ne'],
        Real.rpow_neg_one]
    have hexp : -(x / lam) ^ a = -c * x ^ a := by
      rw [Real.div_rpow hx.le hlam.le, hlam_a, div_inv_eq_mul]
      ring
    have hpow : (x / lam) ^ (a - 1) * x ^ r = x ^ (r + a - 1) / (c⁻¹ / lam) := by
      rw [Real.div_rpow hx.le hlam.le, Real.rpow_sub_one hlam.ne', hlam_a,
        show r + a - 1 = (a - 1) + r by ring, Real.rpow_add hx]
      ring
    rw [hexp, mul_assoc ((a / lam) * (x / lam) ^ (a - 1)),
      mul_comm (Real.exp (-c * x ^ a)) (x ^ r), ← mul_assoc ((a / lam) * (x / lam) ^ (a - 1)),
      mul_assoc (a / lam), hpow]
    dsimp only [c]
    field_simp [hc.ne', hlam.ne']
  · have hx' : x ≤ 0 := not_lt.mp hx
    rw [ewMomentTerm, ite_eq_right hx, TauCeti.Probability.weibullPDFReal_of_nonpos hx' a lam,
      zero_mul, mul_zero]

private lemma integral_ewMomentTerm {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) {r : ℝ} (hr : -a < r) (j : ℕ) :
    ∫ x, ewMomentTerm a b θ r j x =
      (Real.Gamma (1 + r / a) / b ^ (r / a)) *
        ((-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ (r / a))) := by
  have hsupp : ∀ x ∉ Set.Ioi (0 : ℝ), ewMomentTerm a b θ r j x = 0 := fun x hx ↦ by
    have hx' : ¬ 0 < x := fun h ↦ hx (Set.mem_Ioi.mpr h)
    rw [ewMomentTerm, ite_eq_right hx']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hcongr :
      Set.EqOn (ewMomentTerm a b θ r j)
        (fun x : ℝ ↦ ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
          (a * ((j + 1 : ℝ) * b) * x ^ (r + a - 1) * Real.exp (-((j + 1 : ℝ) * b) * x ^ a)))
        (Set.Ioi 0) := fun x hx ↦ by
    have hx' : 0 < x := Set.mem_Ioi.mp hx
    dsimp only
    rw [ewMomentTerm, ite_eq_left hx']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_scaled_weibull_rpow ha (by positivity : 0 < (j + 1 : ℝ) * b) hr,
    Real.mul_rpow (by positivity) hb.le]
  ring

private lemma summable_sibuyaTerm_div_rpow {θ q : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hq : 0 ≤ q) :
    Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ q)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (hasSum_sibuyaTerm_one hθ0).summable
  · exact div_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (by positivity)
  · exact div_le_self (sibuyaTermNonneg hθ0.le hθ1 j) (Real.one_le_rpow (by linarith) hq)

private lemma ennreal_ofReal_tsum_of_nonneg {f : ℕ → ℝ} {S : ℝ}
    (hf_nonneg : ∀ j : ℕ, 0 ≤ f j) (hsum : HasSum f S) :
    ∑' j : ℕ, ENNReal.ofReal (f j) = ENNReal.ofReal S := by
  have h1 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, ENNReal.ofReal (f j))
      atTop (𝓝 (∑' j : ℕ, ENNReal.ofReal (f j))) :=
    (CompleteLattice.summable (f := fun j : ℕ ↦ ENNReal.ofReal (f j))).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∑ j ∈ Finset.range n, f j))
      atTop (𝓝 (ENNReal.ofReal S)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum.tendsto_sum_nat
  have heq : (fun n : ℕ ↦ ∑ j ∈ Finset.range n, ENNReal.ofReal (f j)) =
      fun n : ℕ ↦ ENNReal.ofReal (∑ j ∈ Finset.range n, f j) := by
    ext n
    exact (ENNReal.ofReal_sum_of_nonneg fun j _hj ↦ hf_nonneg j).symm
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma integrable_and_integral_ewPDFReal_mul_rpow {a b θ r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) :
    Integrable (fun x : ℝ ↦ ewPDFReal a b θ x * x ^ r) ∧
      ∫ x : ℝ, ewPDFReal a b θ x * x ^ r =
        (Real.Gamma (1 + r / a) / b ^ (r / a)) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ (r / a)) := by
  let I : ℕ → ℝ := fun j ↦
    (Real.Gamma (1 + r / a) / b ^ (r / a)) *
      ((-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ (r / a)))
  have hI_nonneg : ∀ j : ℕ, 0 ≤ I j := fun j ↦
    mul_nonneg (by positivity) (div_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (by positivity))
  have hI_sum : Summable I :=
    (summable_sibuyaTerm_div_rpow hθ0 hθ1 (div_nonneg hr ha.le)).mul_left _
  have hlint :
      ∫⁻ x : ℝ, ENNReal.ofReal (ewPDFReal a b θ x * x ^ r) = ENNReal.ofReal (∑' j : ℕ, I j) := by
    have hpt :
        (fun x : ℝ ↦ ENNReal.ofReal (ewPDFReal a b θ x * x ^ r)) =
          fun x : ℝ ↦ ∑' j : ℕ, ENNReal.ofReal (ewMomentTerm a b θ r j x) := by
      ext x
      exact (ennreal_ofReal_tsum_of_nonneg (fun j ↦ ewMomentTerm_nonneg ha hb hθ0.le hθ1 j x)
        (hasSum_ewMomentTerm ha hb hθ0 r x)).symm
    rw [hpt, lintegral_tsum fun j ↦ (measurable_ewMomentTerm a b θ r j).ennreal_ofReal.aemeasurable]
    have hterm_lint : ∀ j : ℕ,
        ∫⁻ x : ℝ, ENNReal.ofReal (ewMomentTerm a b θ r j x) = ENNReal.ofReal (I j) := by
      intro j
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_ewMomentTerm ha hb (by linarith) j)
        (ae_of_all _ (ewMomentTerm_nonneg ha hb hθ0.le hθ1 j)),
        integral_ewMomentTerm ha hb (by linarith) j]
    simp_rw [hterm_lint]
    exact ennreal_ofReal_tsum_of_nonneg hI_nonneg hI_sum.hasSum
  have hprod_nonneg : ∀ x : ℝ, 0 ≤ ewPDFReal a b θ x * x ^ r := fun x ↦ by
    by_cases hx : 0 < x
    · exact mul_nonneg (ewPDFReal_nonneg a b θ x) (Real.rpow_nonneg hx.le r)
    · rw [ewPDFReal_of_nonpos (not_lt.mp hx), zero_mul]
  have hint : Integrable (fun x : ℝ ↦ ewPDFReal a b θ x * x ^ r) := by
    refine ⟨(by fun_prop : Measurable (fun x : ℝ ↦ ewPDFReal a b θ x * x ^ r)).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hprod_nonneg _)]
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hprod_nonneg)
  rw [hlint] at hofReal
  have htoReal := congr_arg ENNReal.toReal hofReal
  rw [ENNReal.toReal_ofReal (integral_nonneg hprod_nonneg),
    ENNReal.toReal_ofReal (tsum_nonneg hI_nonneg)] at htoReal
  rw [htoReal, tsum_mul_left]

/-- Integrability of $x \mapsto x^r$ against `ProbabilityTheory.ewMeasure a b θ` for
$a, b > 0$, $0 < \theta \le 1$, and $r \ge 0$. -/
theorem integrable_rpow_ewMeasure {a b θ r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) :
    Integrable (fun x : ℝ ↦ x ^ r) (ewMeasure a b θ) := by
  rw [integrable_ewMeasure_iff]
  simpa only [smul_eq_mul] using
    (integrable_and_integral_ewPDFReal_mul_rpow ha hb hθ0 hθ1 hr).1

/-- Real-power moment of `ProbabilityTheory.ewMeasure a b θ` for $a, b > 0$, $0 < \theta \le 1$,
and $r \ge 0$ in Sibuya series form:
$\mathbb{E}[X^r] = \frac{\Gamma(1 + r / a)}{b^{r / a}}
  \sum_{j=0}^\infty \frac{(-1)^j \binom{\theta}{j + 1}}{(j + 1)^{r / a}}$. -/
theorem integral_rpow_ewMeasure {a b θ r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) :
    ∫ x, x ^ r ∂(ewMeasure a b θ) =
      (Real.Gamma (1 + r / a) / b ^ (r / a)) *
        ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ (r / a)) := by
  rw [integral_ewMeasure_eq]
  simpa only [smul_eq_mul] using
    (integrable_and_integral_ewPDFReal_mul_rpow ha hb hθ0 hθ1 hr).2

/-- Real-power moment of `ProbabilityTheory.ewMeasure a b θ` for $a, b > 0$, $0 < \theta \le 1$,
and $r \ge 0$ in shifted binomial form:
$\mathbb{E}[X^r] = \frac{\theta \Gamma(1 + r / a)}{b^{r / a}}
  \sum_{j=0}^\infty \frac{(-1)^j \binom{\theta - 1}{j}}{(j + 1)^{1 + r / a}}$. -/
theorem integral_rpow_ewMeasure_eq_choose_sub_one {a b θ r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) :
    ∫ x, x ^ r ∂(ewMeasure a b θ) =
      (θ * Real.Gamma (1 + r / a) / b ^ (r / a)) *
        ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose (θ - 1) j / ((j + 1 : ℝ) ^ (1 + r / a)) := by
  rw [integral_rpow_ewMeasure ha hb hθ0 hθ1 hr]
  have hterm :
      (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ (r / a))) =
        fun j : ℕ ↦
          θ * ((-1 : ℝ) ^ j * Ring.choose (θ - 1) j / ((j + 1 : ℝ) ^ (1 + r / a))) := by
    ext j
    have hj : (0 : ℝ) < (j + 1 : ℝ) := by positivity
    have hmc : Ring.choose θ (j + 1) = θ * Ring.choose (θ - 1) j / (j + 1 : ℝ) := by
      rw [eq_div_iff hj.ne', mul_comm, mul_choose_succ]
    have hrpow : (j + 1 : ℝ) ^ (1 + r / a) = (j + 1 : ℝ) * (j + 1 : ℝ) ^ (r / a) := by
      rw [Real.rpow_add hj, Real.rpow_one]
    rw [hmc, hrpow]
    have hjr : (j + 1 : ℝ) ^ (r / a) ≠ 0 := (Real.rpow_pos_of_pos hj (r / a)).ne'
    field_simp [hj.ne', hjr]
  rw [hterm, tsum_mul_left]
  ring

/-- Integrability of natural moments $x \mapsto x^n$ against `ProbabilityTheory.ewMeasure a b θ`
for $a, b > 0$ and $0 < \theta \le 1$. -/
theorem integrable_pow_ewMeasure {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (ewMeasure a b θ) := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_ewMeasure ha hb hθ0 hθ1 (Nat.cast_nonneg n)

/-- Natural moment $\mathbb{E}[X^n]$ of `ProbabilityTheory.ewMeasure a b θ` for $a, b > 0$
and $0 < \theta \le 1$. -/
theorem integral_pow_ewMeasure {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    ∫ x, x ^ n ∂(ewMeasure a b θ) =
      (Real.Gamma (1 + (n : ℝ) / a) / b ^ ((n : ℝ) / a)) *
        ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ ((n : ℝ) / a)) := by
  simpa only [Real.rpow_natCast] using
    integral_rpow_ewMeasure ha hb hθ0 hθ1 (Nat.cast_nonneg n)

end Moments

/-! ### 6. Decreasing failure rate (DFR) characterization and witnesses -/

section DecreasingFailureRate

private lemma ewSurvival_pos_of_nonneg {a b θ x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hx : 0 ≤ x) :
    0 < ewSurvival a b θ x := by
  rw [ewSurvival_of_nonneg hx]
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.zero_rpow ha.ne', Real.zero_rpow hθ.ne']
  · have hexp_pos : 0 < Real.exp (-b * x ^ a) := Real.exp_pos _
    have hexp_lt : Real.exp (-b * x ^ a) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.rpow_pos_of_pos hx_pos a])
    have hrpow : (1 - Real.exp (-b * x ^ a)) ^ θ < 1 :=
      Real.rpow_lt_one (sub_nonneg.mpr hexp_lt.le) (sub_lt_self 1 hexp_pos) hθ
    linarith

private lemma isDFR_ewMeasure_iff_antitoneOn_hazard {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) :
    IsDFR (ewMeasure a b θ) ↔
      AntitoneOn (fun t ↦ ewPDFReal a b θ t / survivalFun (ewMeasure a b θ) t) (Set.Ioi 0) := by
  refine isDFR_iff_antitoneOn_hazard (fun t ht ↦ ?_) ?_ (fun t ht ↦ ?_)
  · rw [survivalFun_ewMeasure_eq ha hb hθ t]
    exact ewSurvival_pos_of_nonneg ha hb hθ ht
  · have heq : survivalFun (ewMeasure a b θ) = fun t ↦ 1 - ewCDF a b θ t :=
      funext fun t ↦ by rw [survivalFun_ewMeasure_eq ha hb hθ t, ewSurvival_eq_one_sub_ewCDF]
    rw [heq]
    exact (continuous_const.sub (continuous_ewCDF ha hθ)).continuousOn
  · have heq : cdf (ewMeasure a b θ) = ewCDF a b θ := funext (cdf_ewMeasure_eq ha hb hθ)
    rw [heq]
    exact hasDerivAt_ewCDF ha hb hθ ht

private lemma antitoneOn_ewHazardCore {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    AntitoneOn
      (fun z : ℝ ↦
        θ * Real.exp (-z) * (1 - Real.exp (-z)) ^ (θ - 1) / (1 - (1 - Real.exp (-z)) ^ θ))
      (Set.Ioi 0) := by
  let N : ℝ → ℝ := fun z ↦ θ * Real.exp (-z) * (1 - Real.exp (-z)) ^ (θ - 1)
  let D : ℝ → ℝ := fun z ↦ 1 - (1 - Real.exp (-z)) ^ θ
  let M : ℝ → ℝ := fun z ↦
    θ * Real.exp (-z) * (1 - Real.exp (-z)) ^ (θ - 2) * (1 - θ * Real.exp (-z))
  let φ : ℝ → ℝ := fun z ↦ N z / D z
  have hderiv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivAt φ ((N z ^ 2 - M z * D z) / D z ^ 2) z := by
    intro z hz
    have hexp_pos : 0 < Real.exp (-z) := Real.exp_pos (-z)
    have hexp_lt : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
    have h1e_pos : 0 < 1 - Real.exp (-z) := sub_pos.mpr hexp_lt
    have hD_pos : 0 < D z :=
      sub_pos.mpr (Real.rpow_lt_one h1e_pos.le (sub_lt_self 1 hexp_pos) hθ0)
    have hd1 : HasDerivAt (fun w : ℝ ↦ 1 - Real.exp (-w)) (Real.exp (-z)) z := by
      simpa using (hasDerivAt_const z 1).fun_sub (hasDerivAt_neg z).exp
    have hdD : HasDerivAt D (-N z) z := by
      have h2 := hd1.rpow_const (p := θ) (Or.inl h1e_pos.ne')
      refine ((hasDerivAt_const z 1).fun_sub h2).congr_deriv ?_
      simp only [N]
      ring
    have hdN : HasDerivAt N (-M z) z := by
      have h_left : HasDerivAt (fun w : ℝ ↦ θ * Real.exp (-w)) (-(θ * Real.exp (-z))) z := by
        simpa using (hasDerivAt_neg z).exp.const_mul θ
      have h_right := hd1.rpow_const (p := θ - 1) (Or.inl h1e_pos.ne')
      refine (h_left.fun_mul h_right).congr_deriv ?_
      have hrpow :
          (1 - Real.exp (-z)) ^ (θ - 1) = (1 - Real.exp (-z)) ^ (θ - 2) * (1 - Real.exp (-z)) := by
        rw [show θ - 1 = (θ - 2) + 1 by ring, Real.rpow_add h1e_pos, Real.rpow_one]
      have hexp_sub : θ - 1 - 1 = θ - 2 := by ring
      simp only [M]
      rw [hexp_sub, hrpow]
      ring
    refine (hdN.div hdD hD_pos.ne').congr_deriv ?_
    ring
  have hnonpos : ∀ z ∈ Set.Ioi (0 : ℝ), (N z ^ 2 - M z * D z) / D z ^ 2 ≤ 0 := by
    intro z hz
    have hexp_lt : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
    have hx_neg_abs : |-Real.exp (-z)| < 1 := by
      rw [abs_neg]; exact abs_lt.mpr ⟨by linarith [Real.exp_pos (-z)], hexp_lt⟩
    let w : ℕ → ℝ := fun j ↦
      (-1 : ℝ) ^ j * Ring.choose θ (j + 1) * Real.exp (-((j + 1 : ℝ) * z))
    have hw_nonneg : ∀ j : ℕ, 0 ≤ w j := fun j ↦
      mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (Real.exp_pos _).le
    have hw0 : HasSum w (D z) := by
      have hs := Real.hasSum_ringChoose_mul_pow θ hx_neg_abs
      rw [← sub_eq_add_neg, ← hasSum_nat_add_iff' 1] at hs
      simp only [Finset.range_one, Finset.sum_singleton, Ring.choose_zero_right,
        pow_zero, mul_one] at hs
      have hsum_eq : -((1 - Real.exp (-z)) ^ θ - 1) = D z := by
        simp only [D]
        ring
      rw [← hsum_eq]
      refine hs.neg.congr_fun fun j ↦ ?_
      dsimp only [w]
      have hexp : Real.exp (-z) ^ j * Real.exp (-z) = Real.exp (-((j + 1 : ℝ) * z)) := by
        rw [← exp_natCast_mul, ← Real.exp_add]
        congr 1
        ring
      rw [neg_eq_neg_one_mul (Real.exp (-z)), mul_pow, pow_succ (-1 : ℝ),
        pow_succ (Real.exp (-z)), ← hexp]
      ring
    have hw1 : HasSum (fun j : ℕ ↦ (j + 1 : ℝ) * w j) (N z) := by
      have hs := (Real.hasSum_ringChoose_mul_pow (θ - 1) hx_neg_abs).mul_left (θ * Real.exp (-z))
      rw [← sub_eq_add_neg] at hs
      refine hs.congr_fun fun j ↦ ?_
      have hmc := mul_choose_succ θ j
      have hexp : Real.exp (-z) * Real.exp (-z) ^ j = Real.exp (-((j + 1 : ℝ) * z)) := by
        rw [← exp_natCast_mul, ← Real.exp_add]
        congr 1
        ring
      have hneg : (-Real.exp (-z)) ^ j = (-1 : ℝ) ^ j * Real.exp (-z) ^ j := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hterm :
          (θ * Real.exp (-z)) * (Ring.choose (θ - 1) j * (-Real.exp (-z)) ^ j) =
            (j + 1 : ℝ) * w j := by
        dsimp only [w]
        rw [hneg]
        calc
          (θ * Real.exp (-z)) * (Ring.choose (θ - 1) j * ((-1 : ℝ) ^ j * Real.exp (-z) ^ j))
              = (-1 : ℝ) ^ j * (θ * Ring.choose (θ - 1) j) *
                  (Real.exp (-z) * Real.exp (-z) ^ j) := by ring
          _ = (-1 : ℝ) ^ j * ((j + 1 : ℝ) * Ring.choose θ (j + 1)) *
                Real.exp (-((j + 1 : ℝ) * z)) := by rw [hmc, hexp]
          _ = (j + 1 : ℝ) *
                ((-1 : ℝ) ^ j * Ring.choose θ (j + 1) * Real.exp (-((j + 1 : ℝ) * z))) := by ring
      exact hterm.symm
    have hw2 : HasSum (fun j : ℕ ↦ (j + 1 : ℝ) ^ 2 * w j) (M z) := by
      refine (hasSum_sibuyaTerm_mul_sq θ hz).congr_fun fun j ↦ ?_
      dsimp only [w]
      ring
    have hcs_K : ∀ K : ℕ,
        (∑ j ∈ Finset.range K, (j + 1 : ℝ) * w j) ^ 2 ≤
          (∑ j ∈ Finset.range K, w j) * (∑ j ∈ Finset.range K, (j + 1 : ℝ) ^ 2 * w j) := by
      intro K
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
        (fun j ↦ Real.sqrt (w j)) (fun j ↦ (j + 1 : ℝ) * Real.sqrt (w j))
      have h1 :
          ∑ j ∈ Finset.range K, Real.sqrt (w j) * ((j + 1 : ℝ) * Real.sqrt (w j)) =
            ∑ j ∈ Finset.range K, (j + 1 : ℝ) * w j := by
        refine Finset.sum_congr rfl fun j _hj ↦ ?_
        calc
          Real.sqrt (w j) * ((j + 1 : ℝ) * Real.sqrt (w j))
              = (j + 1 : ℝ) * (Real.sqrt (w j) * Real.sqrt (w j)) := by ring
          _ = (j + 1 : ℝ) * w j := by rw [Real.mul_self_sqrt (hw_nonneg j)]
      have h2 : ∑ j ∈ Finset.range K, Real.sqrt (w j) ^ 2 = ∑ j ∈ Finset.range K, w j := by
        refine Finset.sum_congr rfl fun j _hj ↦ Real.sq_sqrt (hw_nonneg j)
      have h3 :
          ∑ j ∈ Finset.range K, ((j + 1 : ℝ) * Real.sqrt (w j)) ^ 2 =
            ∑ j ∈ Finset.range K, (j + 1 : ℝ) ^ 2 * w j := by
        refine Finset.sum_congr rfl fun j _hj ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hw_nonneg j)]
      rwa [h1, h2, h3] at hcs
    have hle : N z ^ 2 ≤ D z * M z :=
      le_of_tendsto_of_tendsto' (hw1.tendsto_sum_nat.pow 2)
        (hw0.tendsto_sum_nat.mul hw2.tendsto_sum_nat) hcs_K
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg (D z))
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun z ↦ (N z ^ 2 - M z * D z) / D z ^ 2)
    (convex_Ioi (0 : ℝ)) (fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun z hz ↦ (hderiv z hz).hasDerivWithinAt
  · rw [interior_Ioi]
    exact hnonpos

/-- Decreasing failure rate (DFR) property for `ProbabilityTheory.ewMeasure a b θ`: whenever
$0 < a \le 1$, $b > 0$, and $0 < \theta \le 1$, `ewMeasure a b θ` belongs to `IsDFR`. -/
theorem isDFR_ewMeasure_of_le_one {a b θ : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsDFR (ewMeasure a b θ) := by
  rw [isDFR_ewMeasure_iff_antitoneOn_hazard ha0 hb hθ0]
  let φ : ℝ → ℝ := fun z ↦
    θ * Real.exp (-z) * (1 - Real.exp (-z)) ^ (θ - 1) / (1 - (1 - Real.exp (-z)) ^ θ)
  have hfactor : ∀ x ∈ Set.Ioi (0 : ℝ),
      ewPDFReal a b θ x / survivalFun (ewMeasure a b θ) x =
        (a * b * x ^ (a - 1)) * φ (b * x ^ a) := by
    intro x hx
    rw [ewPDFReal_of_pos ha0 hb hθ0 hx, survivalFun_ewMeasure_eq ha0 hb hθ0 x,
      ewSurvival_of_nonneg hx.le]
    have hneg : -(b * x ^ a) = -b * x ^ a := by ring
    simp only [φ, hneg]
    ring
  intro s hs t ht hst
  have hs0 : 0 < s := hs
  have ht0 : 0 < t := ht
  dsimp only
  rw [hfactor s hs, hfactor t ht]
  have hpow_anti : t ^ (a - 1) ≤ s ^ (a - 1) :=
    Real.rpow_le_rpow_of_nonpos hs0 hst (sub_nonpos.mpr ha1)
  have hleft : a * b * t ^ (a - 1) ≤ a * b * s ^ (a - 1) :=
    mul_le_mul_of_nonneg_left hpow_anti (by positivity)
  have hbs : 0 < b * s ^ a := by positivity
  have hbt : 0 < b * t ^ a := by positivity
  have hbst : b * s ^ a ≤ b * t ^ a :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0.le hst ha0.le) hb.le
  have hright : φ (b * t ^ a) ≤ φ (b * s ^ a) :=
    antitoneOn_ewHazardCore hθ0 hθ1 hbs hbt hbst
  have hphi_nonneg : 0 ≤ φ (b * t ^ a) := by
    have hexp_pos : 0 < Real.exp (-(b * t ^ a)) := Real.exp_pos _
    have hexp_lt : Real.exp (-(b * t ^ a)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1e_pos : 0 < 1 - Real.exp (-(b * t ^ a)) := sub_pos.mpr hexp_lt
    have hD_pos : 0 < 1 - (1 - Real.exp (-(b * t ^ a))) ^ θ :=
      sub_pos.mpr (Real.rpow_lt_one h1e_pos.le (sub_lt_self 1 hexp_pos) hθ0)
    simp only [φ]
    positivity
  exact mul_le_mul hleft hright hphi_nonneg (by positivity)

/-- Failure of DFR for Weibull shape $a > 1$: for $a > 1$ and $b > 0$, `ewMeasure a b 1` is not
in `IsDFR`. -/
theorem not_isDFR_ewMeasure_of_one_lt {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    ¬ IsDFR (ewMeasure a b 1) := by
  intro hdfr
  have ha0 : 0 < a := by linarith
  have hanti := (isDFR_ewMeasure_iff_antitoneOn_hazard ha0 hb one_pos).mp hdfr
  have hle := hanti (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num)
  have hval : ∀ x : ℝ, 0 < x →
      ewPDFReal a b 1 x / survivalFun (ewMeasure a b 1) x = a * b * x ^ (a - 1) := by
    intro x hx
    rw [ewPDFReal_of_pos ha0 hb one_pos hx, survivalFun_ewMeasure_eq ha0 hb one_pos x,
      ewSurvival_of_nonneg hx.le]
    simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, sub_sub_cancel]
    field_simp [(Real.exp_pos (-b * x ^ a)).ne']
  dsimp only at hle
  rw [hval 2 (by norm_num), hval 1 (by norm_num), Real.one_rpow, mul_one] at hle
  have hrpow_le : (2 : ℝ) ^ (a - 1) ≤ 1 := by
    have hab : 0 < a * b := mul_pos ha0 hb
    nlinarith
  have hrpow_lt : 1 < (2 : ℝ) ^ (a - 1) := Real.one_lt_rpow one_lt_two (sub_pos.mpr ha)
  linarith

/-- Concrete probability-measure witness: $\mathrm{EW}(2, 1, 1/2)$ is a probability measure. -/
theorem isProbabilityMeasure_ewMeasure_witness :
    IsProbabilityMeasure (ewMeasure 2 1 (1 / 2)) :=
  isProbabilityMeasure_ewMeasure (by norm_num) (by norm_num) (by norm_num)

/-- Concrete DFR witness: $\mathrm{EW}(1, 1, 1/2)$ has decreasing failure rate. -/
theorem isDFR_ewMeasure_witness :
    IsDFR (ewMeasure 1 1 (1 / 2)) :=
  isDFR_ewMeasure_of_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete non-DFR witness: $\mathrm{EW}(2, 1, 1)$ does not have decreasing failure rate. -/
theorem not_isDFR_ewMeasure_witness :
    ¬ IsDFR (ewMeasure 2 1 1) :=
  not_isDFR_ewMeasure_of_one_lt (by norm_num) (by norm_num)

end DecreasingFailureRate

end ProbabilityTheory

end
