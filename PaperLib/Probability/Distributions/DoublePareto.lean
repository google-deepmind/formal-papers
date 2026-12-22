module

public import PaperLib.Analysis.SpecialFunctions.GaussianReciprocalIntegral

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lognormal and Double Pareto Distributions

Density functions, complementary cumulative distribution functions (CCDFs), normalization,
moments, and the exponential-observation-time geometric Brownian motion mixture representation
of the classical double Pareto distribution.

## Main declarations

- `ProbabilityTheory.lognormalPDFReal`, `ProbabilityTheory.lognormalCCDFReal`: probability density
  and complementary cumulative distribution functions of the lognormal distribution with
  log-mean `μ` and log-standard-deviation `σ > 0`.
- `ProbabilityTheory.integral_Ioi_lognormalPDFReal_eq_lognormalCCDFReal`,
  `ProbabilityTheory.integral_Ioi_zero_lognormalPDFReal`: tail integral and unit normalization of
  `ProbabilityTheory.lognormalPDFReal`.
- `ProbabilityTheory.integral_Ioi_zero_rpow_mul_lognormalPDFReal`,
  `ProbabilityTheory.integral_Ioi_zero_pow_mul_lognormalPDFReal`: exact real-order and
  natural-number moments $\int_0^\infty x^p f_{\mathrm{LN}}(x;\mu,\sigma^2)\,\mathrm{d}x =
  \exp(p\mu + p^2\sigma^2/2)$.
- `ProbabilityTheory.doubleParetoUpperExponent`, `ProbabilityTheory.doubleParetoLowerExponent`,
  `ProbabilityTheory.doubleParetoPDFReal`: upper and lower tail exponents $\alpha, \beta > 0$
  and two-sided power-law density of the double Pareto distribution.
- `ProbabilityTheory.integral_Ioi_zero_exp_mul_lognormalPDFReal`: representation of the double
  Pareto density as an exponential time mixture $\int_0^\infty \lambda e^{-\lambda t}
  f_{\mathrm{LN}}(x;\log S_0 + \tilde{\mu}t, \sigma\sqrt{t})\,\mathrm{d}t$.
- `ProbabilityTheory.integral_Ioi_zero_doubleParetoPDFReal`,
  `ProbabilityTheory.integrableOn_rpow_mul_doubleParetoPDFReal_iff`: unit normalization and exact
  moment integrability threshold $-\beta < p < \alpha$ (in particular $p < \alpha$ for $p \ge 0$).

## References

* Ken Yamamoto, Takashi Bando, Hirokazu Yanagawa, Yoshihiro Yamazaki, *Deformation of power law
  in the double Pareto distribution using uniformly distributed observation time*,
  arXiv:2403.12091 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Lognormal density, CCDF, normalization, and moments -/

/-- Probability density function of the lognormal distribution with log-mean `μ` and
log-standard-deviation `σ` on `(0, ∞)` (extended by `0` on `(-∞, 0]`). -/
def lognormalPDFReal (μ σ x : ℝ) : ℝ :=
  if 0 < x then
    (Real.sqrt (2 * Real.pi) * σ * x)⁻¹ * Real.exp (-((Real.log x - μ) ^ 2 / (2 * σ ^ 2)))
  else 0

/-- Defining formula for `ProbabilityTheory.lognormalPDFReal`. -/
theorem lognormalPDFReal_def (μ σ x : ℝ) :
    lognormalPDFReal μ σ x =
      if 0 < x then
        (Real.sqrt (2 * Real.pi) * σ * x)⁻¹ * Real.exp (-((Real.log x - μ) ^ 2 / (2 * σ ^ 2)))
      else 0 := by
  simp [lognormalPDFReal]

/-- Evaluation of `ProbabilityTheory.lognormalPDFReal` at `x > 0`. -/
@[simp, grind =]
theorem lognormalPDFReal_of_pos (μ σ : ℝ) {x : ℝ} (hx : 0 < x) :
    lognormalPDFReal μ σ x =
      (Real.sqrt (2 * Real.pi) * σ * x)⁻¹ * Real.exp (-((Real.log x - μ) ^ 2 / (2 * σ ^ 2))) := by
  simp [lognormalPDFReal_def, hx]

/-- Vanishing of `ProbabilityTheory.lognormalPDFReal` for `x ≤ 0`. -/
@[simp, grind =]
theorem lognormalPDFReal_of_nonpos (μ σ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    lognormalPDFReal μ σ x = 0 := by
  simp [lognormalPDFReal_def, not_lt.mpr hx]

/-- Positivity of `ProbabilityTheory.lognormalPDFReal` for `σ > 0` and `x > 0`. -/
theorem lognormalPDFReal_pos (μ : ℝ) {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    0 < lognormalPDFReal μ σ x := by
  rw [lognormalPDFReal_of_pos μ σ hx]
  positivity

/-- Nonnegativity of `ProbabilityTheory.lognormalPDFReal` for `σ ≥ 0`. -/
theorem lognormalPDFReal_nonneg (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) :
    0 ≤ lognormalPDFReal μ σ x := by
  by_cases hx : 0 < x
  · rw [lognormalPDFReal_of_pos μ σ hx]; positivity
  · rw [lognormalPDFReal_of_nonpos μ σ (not_lt.mp hx)]

/-- Complementary cumulative distribution function of the lognormal distribution with log-mean
`μ` and log-standard-deviation `σ > 0`. -/
def lognormalCCDFReal (μ σ x : ℝ) : ℝ :=
  if 0 < x then TauCeti.Real.erfc ((Real.log x - μ) / (Real.sqrt 2 * σ)) / 2 else 1

/-- Defining formula for `ProbabilityTheory.lognormalCCDFReal`. -/
theorem lognormalCCDFReal_def (μ σ x : ℝ) :
    lognormalCCDFReal μ σ x =
      if 0 < x then TauCeti.Real.erfc ((Real.log x - μ) / (Real.sqrt 2 * σ)) / 2 else 1 := by
  simp [lognormalCCDFReal]

/-- Evaluation of `ProbabilityTheory.lognormalCCDFReal` at `x > 0`. -/
@[simp, grind =]
theorem lognormalCCDFReal_of_pos (μ σ : ℝ) {x : ℝ} (hx : 0 < x) :
    lognormalCCDFReal μ σ x = TauCeti.Real.erfc ((Real.log x - μ) / (Real.sqrt 2 * σ)) / 2 := by
  simp [lognormalCCDFReal_def, hx]

/-- Evaluation of `ProbabilityTheory.lognormalCCDFReal` for `x ≤ 0`. -/
@[simp, grind =]
theorem lognormalCCDFReal_of_nonpos (μ σ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    lognormalCCDFReal μ σ x = 1 := by
  simp [lognormalCCDFReal_def, not_lt.mpr hx]

private lemma integrableOn_rpow_mul_lognormalPDFReal_Ioi_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (p : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * lognormalPDFReal μ σ x) (Set.Ioi 0) := by
  rw [← MeasureTheory.integrable_comp_exp]
  have hgauss : Integrable (fun t : ℝ ↦
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
        Real.exp (p * μ + p ^ 2 * σ ^ 2 / 2) *
        Real.exp (-((2 * σ ^ 2)⁻¹ * (t - (μ + p * σ ^ 2)) ^ 2))) := by
    have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
    have h0 := (integrable_exp_neg_mul_sq hb).comp_sub_right (μ + p * σ ^ 2)
    simpa [Function.comp_def] using h0.const_mul
      ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (p * μ + p ^ 2 * σ ^ 2 / 2))
  refine hgauss.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [lognormalPDFReal_of_pos μ σ (Real.exp_pos t), Real.log_exp, ← Real.exp_mul]
  have hsq : -((t - μ) ^ 2 / (2 * σ ^ 2)) + t * p =
      (p * μ + p ^ 2 * σ ^ 2 / 2) + -((2 * σ ^ 2)⁻¹ * (t - (μ + p * σ ^ 2)) ^ 2) := by
    field_simp [hσ.ne']; ring
  calc
    (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (p * μ + p ^ 2 * σ ^ 2 / 2) *
        Real.exp (-((2 * σ ^ 2)⁻¹ * (t - (μ + p * σ ^ 2)) ^ 2))
      = (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
          Real.exp ((p * μ + p ^ 2 * σ ^ 2 / 2) +
            -((2 * σ ^ 2)⁻¹ * (t - (μ + p * σ ^ 2)) ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((t - μ) ^ 2 / (2 * σ ^ 2)) + t * p) := by
        rw [← hsq]
    _ = Real.exp t * (Real.exp (t * p) *
          ((Real.sqrt (2 * Real.pi) * σ * Real.exp t)⁻¹ *
            Real.exp (-((t - μ) ^ 2 / (2 * σ ^ 2))))) := by
        have hexp_cancel : Real.exp t * (Real.exp t)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.exp_pos t).ne'
        calc
          (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((t - μ) ^ 2 / (2 * σ ^ 2)) + t * p)
            = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (Real.exp t * (Real.exp t)⁻¹) *
                (Real.exp (t * p) * Real.exp (-((t - μ) ^ 2 / (2 * σ ^ 2)))) := by
              rw [hexp_cancel, mul_one, Real.exp_add]; ring
          _ = Real.exp t * (Real.exp (t * p) *
                ((Real.sqrt (2 * Real.pi) * σ * Real.exp t)⁻¹ *
                  Real.exp (-((t - μ) ^ 2 / (2 * σ ^ 2))))) := by
              rw [mul_inv_rev]; ring

/-- Integrability of `ProbabilityTheory.lognormalPDFReal μ σ` on `(0, ∞)` for `σ > 0`. -/
theorem integrableOn_lognormalPDFReal_Ioi_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (lognormalPDFReal μ σ) (Set.Ioi 0) := by
  simpa using integrableOn_rpow_mul_lognormalPDFReal_Ioi_zero μ hσ 0

private lemma hasDerivAt_neg_lognormalCCDFReal (μ : ℝ) {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ -(TauCeti.Real.erfc ((Real.log x - μ) / (Real.sqrt 2 * σ)) / 2))
      (lognormalPDFReal μ σ y) y := by
  have harg : HasDerivAt (fun x : ℝ ↦ (Real.log x - μ) / (Real.sqrt 2 * σ))
      ((Real.sqrt 2 * σ * y)⁻¹) y := by
    have hlog := (Real.hasDerivAt_log hy.ne').sub_const μ
    convert hlog.div_const (Real.sqrt 2 * σ) using 1
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hσ.ne', hy.ne']
  have herfc :=
    (((TauCeti.Real.hasDerivAt_erfc ((Real.log y - μ) / (Real.sqrt 2 * σ))).comp y harg).div_const
      2).neg
  refine herfc.congr_deriv ?_
  rw [lognormalPDFReal_of_pos μ σ hy]
  have hsq : -(((Real.log y - μ) / (Real.sqrt 2 * σ)) ^ 2) =
      -((Real.log y - μ) ^ 2 / (2 * σ ^ 2)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  rw [hsq, hsqrt]
  field_simp [hpi, htwo, hσ.ne', hy.ne']

/-- Tail integral of `ProbabilityTheory.lognormalPDFReal` on `(x, ∞)` equals
`ProbabilityTheory.lognormalCCDFReal μ σ x` for `σ > 0` and `x > 0`. -/
theorem integral_Ioi_lognormalPDFReal_eq_lognormalCCDFReal (μ : ℝ) {σ x : ℝ} (hσ : 0 < σ)
    (hx : 0 < x) :
    ∫ y in Set.Ioi x, lognormalPDFReal μ σ y = lognormalCCDFReal μ σ x := by
  let F : ℝ → ℝ := fun y ↦ -(TauCeti.Real.erfc ((Real.log y - μ) / (Real.sqrt 2 * σ)) / 2)
  have hderiv : ∀ y ∈ Set.Ici x, HasDerivAt F (lognormalPDFReal μ σ y) y := by
    intro y hy
    exact hasDerivAt_neg_lognormalCCDFReal μ hσ (lt_of_lt_of_le hx hy)
  have hint : IntegrableOn (lognormalPDFReal μ σ) (Set.Ioi x) :=
    (integrableOn_lognormalPDFReal_Ioi_zero μ hσ).mono_set (Set.Ioi_subset_Ioi hx.le)
  have harg_top : Tendsto (fun y : ℝ ↦ (Real.log y - μ) / (Real.sqrt 2 * σ)) atTop atTop :=
    (Real.tendsto_log_atTop.atTop_add tendsto_const_nhds).atTop_div_const
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ)
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using ((TauCeti.Real.tendsto_erfc_atTop.comp harg_top).div_const 2).neg
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop,
    lognormalCCDFReal_of_pos μ σ hx]
  simp [F]

/-- Unit normalization $\int_0^\infty f_{\mathrm{LN}}(x;\mu,\sigma^2)\,\mathrm{d}x = 1$ for
`σ > 0`. -/
theorem integral_Ioi_zero_lognormalPDFReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in Set.Ioi 0, lognormalPDFReal μ σ x = 1 := by
  have hint := integrableOn_lognormalPDFReal_Ioi_zero μ hσ
  have hcov : AECover (volume.restrict (Set.Ioi (0 : ℝ))) (𝓝[>] (0 : ℝ))
      (fun x : ℝ ↦ Set.Ioi x) :=
    aecover_Ioi_of_Ioi (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have ht1 : Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioi x, lognormalPDFReal μ σ y) (𝓝[>] 0)
      (𝓝 (∫ y in Set.Ioi 0, lognormalPDFReal μ σ y)) := by
    refine (hcov.integral_tendsto_of_countably_generated hint).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hx.le)]
  have harg_bot : Tendsto (fun x : ℝ ↦ (Real.log x - μ) / (Real.sqrt 2 * σ)) (𝓝[>] 0) atBot :=
    (Real.tendsto_log_nhdsGT_zero.atBot_add tendsto_const_nhds).atBot_div_const
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ)
  have ht2 : Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioi x, lognormalPDFReal μ σ y) (𝓝[>] 0) (𝓝 1) := by
    have hlim : Tendsto (fun x : ℝ ↦ TauCeti.Real.erfc ((Real.log x - μ) / (Real.sqrt 2 * σ)) / 2)
        (𝓝[>] 0) (𝓝 1) := by
      simpa using (TauCeti.Real.tendsto_erfc_atBot.comp harg_bot).div_const 2
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [integral_Ioi_lognormalPDFReal_eq_lognormalCCDFReal μ hσ hx, lognormalCCDFReal_of_pos μ σ hx]
  exact tendsto_nhds_unique ht1 ht2

/-- Real-order moment formula $\int_0^\infty x^p f_{\mathrm{LN}}(x;\mu,\sigma^2)\,\mathrm{d}x
= \exp(p\mu + p^2\sigma^2 / 2)$ for `σ > 0` and any `p : ℝ`. -/
theorem integral_Ioi_zero_rpow_mul_lognormalPDFReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ) :
    ∫ x in Set.Ioi 0, x ^ p * lognormalPDFReal μ σ x = Real.exp (p * μ + p ^ 2 * σ ^ 2 / 2) := by
  rw [← MeasureTheory.integral_comp_exp]
  have heq : (fun t : ℝ ↦ Real.exp t • ((Real.exp t) ^ p * lognormalPDFReal μ σ (Real.exp t))) =
      fun t : ℝ ↦
        ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (p * μ + p ^ 2 * σ ^ 2 / 2)) *
          Real.exp (-((2 * σ ^ 2)⁻¹ * (t - (μ + p * σ ^ 2)) ^ 2)) := by
    ext t
    dsimp only [smul_eq_mul]
    rw [lognormalPDFReal_of_pos μ σ (Real.exp_pos t), Real.log_exp, ← Real.exp_mul]
    have hsq : -((t - μ) ^ 2 / (2 * σ ^ 2)) + t * p =
        (p * μ + p ^ 2 * σ ^ 2 / 2) + -((2 * σ ^ 2)⁻¹ * (t - (μ + p * σ ^ 2)) ^ 2) := by
      field_simp [hσ.ne']; ring
    have hexp_cancel : Real.exp t * (Real.exp t)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.exp_pos t).ne'
    calc
      Real.exp t * (Real.exp (t * p) *
          ((Real.sqrt (2 * Real.pi) * σ * Real.exp t)⁻¹ *
            Real.exp (-((t - μ) ^ 2 / (2 * σ ^ 2)))))
        = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (Real.exp t * (Real.exp t)⁻¹) *
            (Real.exp (t * p) * Real.exp (-((t - μ) ^ 2 / (2 * σ ^ 2)))) := by
          rw [mul_inv_rev]; ring
      _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((t - μ) ^ 2 / (2 * σ ^ 2)) + t * p) := by
          rw [hexp_cancel, mul_one, Real.exp_add]; ring
      _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
            Real.exp ((p * μ + p ^ 2 * σ ^ 2 / 2) +
              -((2 * σ ^ 2)⁻¹ * (t - (μ + p * σ ^ 2)) ^ 2)) := by
          rw [hsq]
      _ = ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (p * μ + p ^ 2 * σ ^ 2 / 2)) *
            Real.exp (-((2 * σ ^ 2)⁻¹ * (t - (μ + p * σ ^ 2)) ^ 2)) := by
          rw [Real.exp_add, ← mul_assoc]
  have hgauss_int : ∫ s : ℝ, Real.exp (-((2 * σ ^ 2)⁻¹ * s ^ 2)) =
      Real.sqrt (Real.pi / (2 * σ ^ 2)⁻¹) := by
    rw [← integral_gaussian ((2 * σ ^ 2)⁻¹)]
    congr 1
    ext s
    congr 1
    ring
  rw [heq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self
      (fun s : ℝ ↦ Real.exp (-((2 * σ ^ 2)⁻¹ * s ^ 2))) (μ + p * σ ^ 2),
    hgauss_int]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hrad : Real.sqrt (Real.pi / (2 * σ ^ 2)⁻¹) = Real.sqrt 2 * Real.sqrt Real.pi * σ := by
    rw [div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul zero_le_two,
      Real.sqrt_sq hσ.le]
    ring
  have hsqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  rw [hrad, hsqrt]
  field_simp [hpi, htwo, hσ.ne']

/-- Natural-number moment formula $\int_0^\infty x^k f_{\mathrm{LN}}(x;\mu,\sigma^2)\,\mathrm{d}x
= \exp(k\mu + k^2\sigma^2 / 2)$ for `σ > 0` and `k : ℕ`. -/
theorem integral_Ioi_zero_pow_mul_lognormalPDFReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∫ x in Set.Ioi 0, x ^ k * lognormalPDFReal μ σ x =
      Real.exp ((k : ℝ) * μ + (k : ℝ) ^ 2 * σ ^ 2 / 2) := by
  simpa [Real.rpow_natCast] using integral_Ioi_zero_rpow_mul_lognormalPDFReal μ hσ (k : ℝ)

/-! ### Classical double Pareto distribution -/

/-- Upper power-law tail exponent
$\alpha = (-\tilde{\mu} + \sqrt{\tilde{\mu}^2 + 2\sigma^2\lambda}) / \sigma^2$
of the double Pareto distribution. -/
def doubleParetoUpperExponent (mutilde sigma lam : ℝ) : ℝ :=
  (-mutilde + Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam)) / sigma ^ 2

/-- Lower power-law exponent
$\beta = (\tilde{\mu} + \sqrt{\tilde{\mu}^2 + 2\sigma^2\lambda}) / \sigma^2$
of the double Pareto distribution. -/
def doubleParetoLowerExponent (mutilde sigma lam : ℝ) : ℝ :=
  (mutilde + Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam)) / sigma ^ 2

/-- Positivity of `ProbabilityTheory.doubleParetoUpperExponent` for `σ > 0` and `λ > 0`. -/
theorem doubleParetoUpperExponent_pos (mutilde : ℝ) {sigma lam : ℝ} (hσ : 0 < sigma)
    (hlam : 0 < lam) :
    0 < doubleParetoUpperExponent mutilde sigma lam := by
  rw [doubleParetoUpperExponent]
  refine div_pos ?_ (sq_pos_of_pos hσ)
  have hlt : |mutilde| < Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have : 0 < 2 * sigma ^ 2 * lam := by positivity
    linarith
  have hle : mutilde ≤ |mutilde| := le_abs_self mutilde
  linarith

/-- Positivity of `ProbabilityTheory.doubleParetoLowerExponent` for `σ > 0` and `λ > 0`. -/
theorem doubleParetoLowerExponent_pos (mutilde : ℝ) {sigma lam : ℝ} (hσ : 0 < sigma)
    (hlam : 0 < lam) :
    0 < doubleParetoLowerExponent mutilde sigma lam := by
  rw [doubleParetoLowerExponent]
  refine div_pos ?_ (sq_pos_of_pos hσ)
  have hlt : |mutilde| < Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have : 0 < 2 * sigma ^ 2 * lam := by positivity
    linarith
  have hle : -mutilde ≤ |mutilde| := neg_le_abs mutilde
  linarith

/-- Sum identity $\alpha + \beta = 2\sqrt{\tilde{\mu}^2 + 2\sigma^2\lambda} / \sigma^2$. -/
theorem doubleParetoUpperExponent_add_lowerExponent (mutilde sigma lam : ℝ) :
    doubleParetoUpperExponent mutilde sigma lam + doubleParetoLowerExponent mutilde sigma lam =
      2 * Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam) / sigma ^ 2 := by
  simp only [doubleParetoUpperExponent, doubleParetoLowerExponent]
  ring

/-- Product identity $\alpha \beta = 2\lambda / \sigma^2$ for `σ ≠ 0` and `λ ≥ 0`. -/
theorem doubleParetoUpperExponent_mul_lowerExponent (mutilde : ℝ) {sigma lam : ℝ}
    (hσ : sigma ≠ 0) (hlam : 0 ≤ lam) :
    doubleParetoUpperExponent mutilde sigma lam * doubleParetoLowerExponent mutilde sigma lam =
      2 * lam / sigma ^ 2 := by
  simp only [doubleParetoUpperExponent, doubleParetoLowerExponent]
  have hnonneg : 0 ≤ mutilde ^ 2 + 2 * sigma ^ 2 * lam := by positivity
  calc
    ((-mutilde + Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam)) / sigma ^ 2) *
        ((mutilde + Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam)) / sigma ^ 2)
      = (Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam) ^ 2 - mutilde ^ 2) / (sigma ^ 2) ^ 2 := by
        ring
    _ = ((mutilde ^ 2 + 2 * sigma ^ 2 * lam) - mutilde ^ 2) / (sigma ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hnonneg]
    _ = 2 * lam / sigma ^ 2 := by
        field_simp [hσ]; ring

/-- Probability density function of the double Pareto distribution with threshold `s0 > 0`,
drift `mutilde`, volatility `sigma > 0`, and exponential rate `lam > 0`. -/
def doubleParetoPDFReal (s0 mutilde sigma lam x : ℝ) : ℝ :=
  if 0 < x then
    (lam / (s0 * Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam))) *
      (if s0 ≤ x then
        (x / s0) ^ (-doubleParetoUpperExponent mutilde sigma lam - 1)
      else
        (x / s0) ^ (doubleParetoLowerExponent mutilde sigma lam - 1))
  else 0

/-- Defining formula for `ProbabilityTheory.doubleParetoPDFReal`. -/
theorem doubleParetoPDFReal_def (s0 mutilde sigma lam x : ℝ) :
    doubleParetoPDFReal s0 mutilde sigma lam x =
      if 0 < x then
        (lam / (s0 * Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam))) *
          (if s0 ≤ x then
            (x / s0) ^ (-doubleParetoUpperExponent mutilde sigma lam - 1)
          else
            (x / s0) ^ (doubleParetoLowerExponent mutilde sigma lam - 1))
      else 0 := by
  simp [doubleParetoPDFReal]

/-- Evaluation of `ProbabilityTheory.doubleParetoPDFReal` for `s0 > 0` and `s0 ≤ x`. -/
@[simp, grind =]
theorem doubleParetoPDFReal_of_ge {s0 : ℝ} (hs0 : 0 < s0) (mutilde sigma lam : ℝ) {x : ℝ}
    (hx : s0 ≤ x) :
    doubleParetoPDFReal s0 mutilde sigma lam x =
      (lam / (s0 * Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam))) *
        (x / s0) ^ (-doubleParetoUpperExponent mutilde sigma lam - 1) := by
  simp [doubleParetoPDFReal_def, lt_of_lt_of_le hs0 hx, hx]

/-- Evaluation of `ProbabilityTheory.doubleParetoPDFReal` for `0 < x < s0`. -/
@[simp, grind =]
theorem doubleParetoPDFReal_of_lt (s0 mutilde sigma lam : ℝ) {x : ℝ} (hx0 : 0 < x)
    (hxs : x < s0) :
    doubleParetoPDFReal s0 mutilde sigma lam x =
      (lam / (s0 * Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam))) *
        (x / s0) ^ (doubleParetoLowerExponent mutilde sigma lam - 1) := by
  simp [doubleParetoPDFReal_def, hx0, not_le.mpr hxs]

/-- Vanishing of `ProbabilityTheory.doubleParetoPDFReal` for `x ≤ 0`. -/
@[simp, grind =]
theorem doubleParetoPDFReal_of_nonpos (s0 mutilde sigma lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    doubleParetoPDFReal s0 mutilde sigma lam x = 0 := by
  simp [doubleParetoPDFReal_def, not_lt.mpr hx]

/-- Nonnegativity of `ProbabilityTheory.doubleParetoPDFReal` for `s0 > 0` and `lam ≥ 0`. -/
theorem doubleParetoPDFReal_nonneg {s0 : ℝ} (hs0 : 0 < s0) (mutilde sigma : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : ℝ) :
    0 ≤ doubleParetoPDFReal s0 mutilde sigma lam x := by
  by_cases hx : 0 < x
  · rw [doubleParetoPDFReal_def]
    simp only [hx, ↓reduceIte]
    split_ifs <;> positivity
  · rw [doubleParetoPDFReal_of_nonpos s0 mutilde sigma lam (not_lt.mp hx)]

/-- Exponential-observation-time lognormal mixture identity: for `s0 > 0`, `sigma > 0`, `lam > 0`,
and `x > 0`,
$$\int_0^\infty \lambda e^{-\lambda t} f_{\mathrm{LN}}(x; \log s_0 + \tilde{\mu} t,
\sigma\sqrt{t})\,\mathrm{d}t = f_{\mathrm{DP}}(x).$$ -/
theorem integral_Ioi_zero_exp_mul_lognormalPDFReal {s0 mutilde sigma lam x : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigma) (hlam : 0 < lam) (hx : 0 < x) :
    ∫ t in Set.Ioi 0,
        lam * Real.exp (-lam * t) *
          lognormalPDFReal (Real.log s0 + mutilde * t) (sigma * Real.sqrt t) x =
      doubleParetoPDFReal s0 mutilde sigma lam x := by
  rw [← MeasureTheory.integral_comp_rpow_Ioi_of_pos (p := 2) zero_lt_two]
  let a : ℝ := Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam) / (Real.sqrt 2 * sigma)
  let b : ℝ := |Real.log (x / s0)| / (Real.sqrt 2 * sigma)
  have ha : 0 < a := by
    dsimp [a]
    have hrad : 0 < mutilde ^ 2 + 2 * sigma ^ 2 * lam := by positivity
    positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqrt_prod : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ ((2 : ℝ) * u ^ ((2 : ℝ) - 1)) •
        (lam * Real.exp (-lam * u ^ (2 : ℝ)) *
          lognormalPDFReal (Real.log s0 + mutilde * u ^ (2 : ℝ))
            (sigma * Real.sqrt (u ^ (2 : ℝ))) x))
      (fun u : ℝ ↦
        (2 * lam / (Real.sqrt (2 * Real.pi) * sigma * x) *
          (x / s0) ^ (mutilde / sigma ^ 2)) *
          Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2))
      (Set.Ioi 0) := by
    intro u (hu : 0 < u)
    dsimp only [smul_eq_mul]
    norm_num
    rw [Real.sqrt_sq hu.le, lognormalPDFReal_of_pos _ _ hx,
      Real.rpow_def_of_pos (div_pos hx hs0)]
    have hlog_div : Real.log x - (Real.log s0 + mutilde * u ^ 2) =
        Real.log (x / s0) - mutilde * u ^ 2 := by
      rw [Real.log_div hx.ne' hs0.ne']; ring
    have hexp_sq : -lam * u ^ 2 +
        -((Real.log (x / s0) - mutilde * u ^ 2) ^ 2 / (2 * (sigma * u) ^ 2)) =
        mutilde / sigma ^ 2 * Real.log (x / s0) + (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) := by
      dsimp [a, b]
      have hrad_nn : 0 ≤ mutilde ^ 2 + 2 * sigma ^ 2 * lam := by positivity
      rw [div_pow, mul_pow, Real.sq_sqrt hrad_nn,
        div_pow, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
      field_simp [hσ.ne', hu.ne']
      ring
    rw [hlog_div]
    calc
      2 * u * (lam * Real.exp (-(lam * u ^ 2)) *
          ((Real.sqrt (2 * Real.pi) * (sigma * u) * x)⁻¹ *
            Real.exp (-((Real.log (x / s0) - mutilde * u ^ 2) ^ 2 / (2 * (sigma * u) ^ 2)))))
        = 2 * lam / (Real.sqrt (2 * Real.pi) * sigma * x) *
            Real.exp (-lam * u ^ 2 +
              -((Real.log (x / s0) - mutilde * u ^ 2) ^ 2 / (2 * (sigma * u) ^ 2))) := by
          rw [Real.exp_add]; field_simp [hu.ne', hσ.ne', hx.ne', hsqrt_prod, hpi, htwo]
      _ = 2 * lam / (Real.sqrt (2 * Real.pi) * sigma * x) *
            Real.exp (mutilde / sigma ^ 2 * Real.log (x / s0) +
              (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)) := by
          rw [hexp_sq]
      _ = 2 * lam / (Real.sqrt (2 * Real.pi) * sigma * x) *
            Real.exp (Real.log (x / s0) * (mutilde / sigma ^ 2)) *
            Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2) := by
          rw [Real.exp_add, ← mul_assoc, mul_comm (mutilde / sigma ^ 2)]
      _ = 2 * lam / (Real.sqrt 2 * Real.sqrt Real.pi * sigma * x) *
            Real.exp (Real.log (x / s0) * (mutilde / sigma ^ 2)) *
            Real.exp (-(a ^ 2 * u ^ 2) - b ^ 2 / u ^ 2) := by
          rw [hsqrt_prod]
          congr 2
          ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul, Real.integral_Ioi_zero_exp_neg_sq_sub_div_sq ha hb]
  have hab : 2 * a * b =
      Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam) / sigma ^ 2 * |Real.log (x / s0)| := by
    dsimp [a, b]
    field_simp [htwo, hσ.ne']
    rw [Real.sq_sqrt zero_le_two]
  have hpre : 2 * lam / (Real.sqrt (2 * Real.pi) * sigma * x) * (Real.sqrt Real.pi / (2 * a)) =
      lam / (x * Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam)) := by
    dsimp [a]
    have hrad_pos : 0 < Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam) := by positivity
    rw [hsqrt_prod]
    field_simp [hpi, htwo, hσ.ne', hx.ne', hrad_pos.ne']
  have hcombine : (2 * lam / (Real.sqrt (2 * Real.pi) * sigma * x) *
        (x / s0) ^ (mutilde / sigma ^ 2)) *
      (Real.sqrt Real.pi / (2 * a) * Real.exp (-2 * a * b)) =
      (lam / (s0 * Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam))) *
        ((x / s0) ^ (-1 : ℝ) * (x / s0) ^ (mutilde / sigma ^ 2) * Real.exp (-2 * a * b)) := by
    rw [Real.rpow_neg_one, inv_div]
    calc
      (2 * lam / (Real.sqrt (2 * Real.pi) * sigma * x) * (x / s0) ^ (mutilde / sigma ^ 2)) *
          (Real.sqrt Real.pi / (2 * a) * Real.exp (-2 * a * b))
        = (2 * lam / (Real.sqrt (2 * Real.pi) * sigma * x) * (Real.sqrt Real.pi / (2 * a))) *
            ((x / s0) ^ (mutilde / sigma ^ 2) * Real.exp (-2 * a * b)) := by ring
      _ = (lam / (x * Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam))) *
            ((x / s0) ^ (mutilde / sigma ^ 2) * Real.exp (-2 * a * b)) := by rw [hpre]
      _ = (lam / (s0 * Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam))) *
            (s0 / x * (x / s0) ^ (mutilde / sigma ^ 2) * Real.exp (-2 * a * b)) := by
          field_simp [hs0.ne', hx.ne']
  rw [hcombine]
  by_cases hxs : s0 ≤ x
  · rw [doubleParetoPDFReal_of_ge hs0 mutilde sigma lam hxs]
    congr 1
    have hlog_nn : 0 ≤ Real.log (x / s0) :=
      Real.log_nonneg ((one_le_div hs0).mpr hxs)
    have hexp_rpow : Real.exp (-2 * a * b) =
        (x / s0) ^ (-(Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam) / sigma ^ 2)) := by
      have hneg : -2 * a * b = -(2 * a * b) := by ring
      rw [hneg, hab, abs_of_nonneg hlog_nn, Real.rpow_def_of_pos (div_pos hx hs0)]
      congr 1; ring
    rw [hexp_rpow, ← Real.rpow_add (div_pos hx hs0), ← Real.rpow_add (div_pos hx hs0)]
    congr 1
    simp only [doubleParetoUpperExponent]
    ring
  · have hlt : x < s0 := not_le.mp hxs
    rw [doubleParetoPDFReal_of_lt s0 mutilde sigma lam hx hlt]
    congr 1
    have hlog_neg : Real.log (x / s0) < 0 :=
      Real.log_neg (div_pos hx hs0) ((div_lt_one hs0).mpr hlt)
    have hexp_rpow : Real.exp (-2 * a * b) =
        (x / s0) ^ (Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam) / sigma ^ 2) := by
      have hneg : -2 * a * b = -(2 * a * b) := by ring
      rw [hneg, hab, abs_of_neg hlog_neg, Real.rpow_def_of_pos (div_pos hx hs0)]
      congr 1; ring
    rw [hexp_rpow, ← Real.rpow_add (div_pos hx hs0), ← Real.rpow_add (div_pos hx hs0)]
    congr 1
    simp only [doubleParetoLowerExponent]
    ring

private lemma integrableOn_Ioc_zero_rpow_of_lt {s0 q : ℝ} (hs0 : 0 < s0) (hq : -1 < q) :
    IntegrableOn (fun x : ℝ ↦ x ^ q) (Set.Ioc 0 s0) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hs0.le]
  exact intervalIntegral.intervalIntegrable_rpow' hq

private lemma integrableOn_Ioc_zero_rpow_iff {s0 q : ℝ} (hs0 : 0 < s0) :
    IntegrableOn (fun x : ℝ ↦ x ^ q) (Set.Ioc 0 s0) ↔ -1 < q := by
  constructor
  · intro h
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-1 - 1 : ℝ) •
        (Set.Ioi (s0⁻¹)).indicator (fun y : ℝ ↦ y ^ (-q - 2)) (x ^ (-1 : ℝ))) (Set.Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      have hcongr : Set.EqOn
          ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ x ^ (-1 - 1 : ℝ) •
            (Set.Ioi (s0⁻¹)).indicator (fun y : ℝ ↦ y ^ (-q - 2)) (x ^ (-1 : ℝ))))
          ((Set.Ioo (0 : ℝ) s0).indicator (fun x : ℝ ↦ x ^ q)) Set.univ := by
        intro x _
        by_cases hx0 : 0 < x
        · rw [Set.indicator_of_mem hx0]
          dsimp only [smul_eq_mul]
          rw [Real.rpow_neg_one]
          by_cases hxs : x < s0
          · have hmem : x⁻¹ ∈ Set.Ioi (s0⁻¹) := inv_strictAnti₀ hx0 hxs
            rw [Set.indicator_of_mem hmem,
              Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) s0 from ⟨hx0, hxs⟩),
              Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]
            congr 1; ring
          · have hnmem : x⁻¹ ∉ Set.Ioi (s0⁻¹) := by
              simp only [Set.mem_Ioi, not_lt]
              exact inv_anti₀ hs0 (not_lt.mp hxs)
            have hnmem' : x ∉ Set.Ioo (0 : ℝ) s0 := fun hmem ↦ hxs hmem.2
            rw [Set.indicator_of_notMem hnmem, mul_zero, Set.indicator_of_notMem hnmem']
        · have hnmem' : x ∉ Set.Ioo (0 : ℝ) s0 := fun hmem ↦ hx0 hmem.1
          rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hnmem']
      exact ((h.mono_set Set.Ioo_subset_Ioc_self).integrable_indicator measurableSet_Ioo).congr
        (ae_of_all _ fun x ↦ (hcongr trivial).symm)
    rw [MeasureTheory.integrableOn_Ioi_comp_rpow_iff'
      ((Set.Ioi (s0⁻¹)).indicator (fun y : ℝ ↦ y ^ (-q - 2))) (by norm_num : (-1 : ℝ) ≠ 0),
      ← integrable_indicator_iff measurableSet_Ioi,
      Set.indicator_indicator,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (inv_nonneg.mpr hs0.le)),
      integrable_indicator_iff measurableSet_Ioi] at h1
    have hlt := (integrableOn_Ioi_rpow_iff (inv_pos.mpr hs0)).mp h1
    linarith
  · exact integrableOn_Ioc_zero_rpow_of_lt hs0

/-- Unit normalization $\int_0^\infty f_{\mathrm{DP}}(x)\,\mathrm{d}x = 1$ for `s0 > 0`,
`sigma > 0`, and `lam > 0`. -/
theorem integral_Ioi_zero_doubleParetoPDFReal {s0 mutilde sigma lam : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigma) (hlam : 0 < lam) :
    ∫ x in Set.Ioi 0, doubleParetoPDFReal s0 mutilde sigma lam x = 1 := by
  let α : ℝ := doubleParetoUpperExponent mutilde sigma lam
  let β : ℝ := doubleParetoLowerExponent mutilde sigma lam
  let C : ℝ := lam / (s0 * Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam))
  have hα : 0 < α := doubleParetoUpperExponent_pos mutilde hσ hlam
  have hβ : 0 < β := doubleParetoLowerExponent_pos mutilde hσ hlam
  have h1 : IntegrableOn (fun x : ℝ ↦ C * (x / s0) ^ (β - 1)) (Set.Ioc 0 s0) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ (C / s0 ^ (β - 1)) * x ^ (β - 1)) (Set.Ioc 0 s0) :=
      (integrableOn_Ioc_zero_rpow_of_lt hs0 (by linarith : -1 < β - 1)).const_mul _
    refine h0.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    rw [Real.div_rpow hx.1.le hs0.le]; ring
  have h2 : IntegrableOn (fun x : ℝ ↦ C * (x / s0) ^ (-α - 1)) (Set.Ioi s0) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ (C / s0 ^ (-α - 1)) * x ^ (-α - 1)) (Set.Ioi s0) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hs0).const_mul _
    refine h0.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [Real.div_rpow (lt_trans hs0 hx).le hs0.le]; ring
  have heq_Ioc : Set.EqOn (doubleParetoPDFReal s0 mutilde sigma lam)
      (fun x : ℝ ↦ C * (x / s0) ^ (β - 1)) (Set.Ioo 0 s0) := by
    intro x hx
    exact doubleParetoPDFReal_of_lt s0 mutilde sigma lam hx.1 hx.2
  have heq_Ioi : Set.EqOn (doubleParetoPDFReal s0 mutilde sigma lam)
      (fun x : ℝ ↦ C * (x / s0) ^ (-α - 1)) (Set.Ioi s0) := by
    intro x hx
    exact doubleParetoPDFReal_of_ge hs0 mutilde sigma lam hx.le
  have h1' : IntegrableOn (doubleParetoPDFReal s0 mutilde sigma lam) (Set.Ioc 0 s0) :=
    ((h1.mono_set Set.Ioo_subset_Ioc_self).congr_fun heq_Ioc.symm measurableSet_Ioo).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  have h2' : IntegrableOn (doubleParetoPDFReal s0 mutilde sigma lam) (Set.Ioi s0) :=
    h2.congr_fun heq_Ioi.symm measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi hs0.le,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1' h2',
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq_Ioc,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_Ioi,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have int1 : ∫ x in Set.Ioc 0 s0, C * (x / s0) ^ (β - 1) = C * s0 / β := by
    have hrewrite : ∫ x in Set.Ioc 0 s0, C * (x / s0) ^ (β - 1) =
        (C / s0 ^ (β - 1)) * ∫ x in (0 : ℝ)..s0, x ^ (β - 1) := by
      rw [intervalIntegral.integral_of_le hs0.le, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [Real.div_rpow hx.1.le hs0.le]; ring
    rw [hrewrite, integral_rpow (Or.inl (by linarith : -1 < β - 1))]
    simp only [sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]
    have hs0_pow : s0 ^ β = s0 * s0 ^ (β - 1) := by
      conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hs0, Real.rpow_one]
    rw [hs0_pow]
    field_simp [(Real.rpow_pos_of_pos hs0 _).ne', hβ.ne']
  have int2 : ∫ x in Set.Ioi s0, C * (x / s0) ^ (-α - 1) = C * s0 / α := by
    have hrewrite : ∫ x in Set.Ioi s0, C * (x / s0) ^ (-α - 1) =
        (C / s0 ^ (-α - 1)) * ∫ x in Set.Ioi s0, x ^ (-α - 1) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [Real.div_rpow (lt_trans hs0 hx).le hs0.le]; ring
    rw [hrewrite, integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hs0]
    have hexp : -α - 1 + 1 = -α := by ring
    rw [hexp]
    have hs0_pow : s0 ^ (-α - 1) = s0⁻¹ * s0 ^ (-α) := by
      rw [show -α - 1 = -1 + (-α) by ring, Real.rpow_add hs0, Real.rpow_neg_one]
    rw [hs0_pow]
    field_simp [(Real.rpow_pos_of_pos hs0 _).ne', hs0.ne', hα.ne']
  rw [int1, int2]
  have hsum_div : C * s0 / β + C * s0 / α = C * s0 * ((α + β) / (α * β)) := by
    field_simp [hα.ne', hβ.ne']
  rw [hsum_div]
  dsimp [C, α, β]
  rw [doubleParetoUpperExponent_add_lowerExponent,
    doubleParetoUpperExponent_mul_lowerExponent mutilde hσ.ne' hlam.le]
  have hrad_pos : 0 < Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam) := by positivity
  field_simp [hs0.ne', hσ.ne', hlam.ne', hrad_pos.ne']

/-- Exact moment integrability threshold for the double Pareto density on `(0, ∞)`:
$x \mapsto x^p f_{\mathrm{DP}}(x)$ is integrable on `(0, ∞)` if and only if
$-\beta < p < \alpha$. In particular, for $p \ge 0$, the $p$-th moment is finite if and only
if $p < \alpha$. -/
theorem integrableOn_rpow_mul_doubleParetoPDFReal_iff {s0 mutilde sigma lam p : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigma) (hlam : 0 < lam) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * doubleParetoPDFReal s0 mutilde sigma lam x) (Set.Ioi 0) ↔
      -doubleParetoLowerExponent mutilde sigma lam < p ∧
        p < doubleParetoUpperExponent mutilde sigma lam := by
  let α : ℝ := doubleParetoUpperExponent mutilde sigma lam
  let β : ℝ := doubleParetoLowerExponent mutilde sigma lam
  let C : ℝ := lam / (s0 * Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam))
  have hC : 0 < C := by
    dsimp [C]
    have hrad : 0 < Real.sqrt (mutilde ^ 2 + 2 * sigma ^ 2 * lam) := by positivity
    positivity
  rw [← Set.Ioc_union_Ioi_eq_Ioi hs0.le, MeasureTheory.integrableOn_union]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h1' : IntegrableOn (fun x : ℝ ↦ x ^ (p + β - 1)) (Set.Ioc 0 s0) := by
        have hconst : IntegrableOn
            (fun x : ℝ ↦
              (s0 ^ (β - 1) / C) * (x ^ p * doubleParetoPDFReal s0 mutilde sigma lam x))
            (Set.Ioo 0 s0) :=
          (h1.mono_set Set.Ioo_subset_Ioc_self).const_mul _
        refine (hconst.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo).congr_set_ae
          Ioo_ae_eq_Ioc.symm
        rw [doubleParetoPDFReal_of_lt s0 mutilde sigma lam hx.1 hx.2, Real.div_rpow hx.1.le hs0.le]
        dsimp [C, β]
        have hpow : x ^ (p + doubleParetoLowerExponent mutilde sigma lam - 1) =
            x ^ p * x ^ (doubleParetoLowerExponent mutilde sigma lam - 1) := by
          rw [← Real.rpow_add hx.1]; congr 1; ring
        rw [hpow]
        field_simp [hC.ne', (Real.rpow_pos_of_pos hs0 _).ne']
      have hlt := (integrableOn_Ioc_zero_rpow_iff hs0).mp h1'
      linarith
    · have h2' : IntegrableOn (fun x : ℝ ↦ x ^ (p - α - 1)) (Set.Ioi s0) := by
        have hconst : IntegrableOn
            (fun x : ℝ ↦
              (s0 ^ (-α - 1) / C) * (x ^ p * doubleParetoPDFReal s0 mutilde sigma lam x))
            (Set.Ioi s0) :=
          h2.const_mul _
        refine hconst.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
        dsimp only
        have hx0 : 0 < x := lt_trans hs0 hx
        rw [doubleParetoPDFReal_of_ge hs0 mutilde sigma lam hx.le, Real.div_rpow hx0.le hs0.le]
        dsimp [C, α]
        have hpow : x ^ (p - doubleParetoUpperExponent mutilde sigma lam - 1) =
            x ^ p * x ^ (-doubleParetoUpperExponent mutilde sigma lam - 1) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        rw [hpow]
        field_simp [hC.ne', (Real.rpow_pos_of_pos hs0 _).ne']
      have hlt := (integrableOn_Ioi_rpow_iff hs0).mp h2'
      linarith
  · rintro ⟨hp_low, hp_high⟩
    constructor
    · have hbase : IntegrableOn
          (fun x : ℝ ↦ (C / s0 ^ (β - 1)) * x ^ (p + β - 1)) (Set.Ioo 0 s0) :=
        ((integrableOn_Ioc_zero_rpow_of_lt hs0 (by linarith : -1 < p + β - 1)).mono_set
          Set.Ioo_subset_Ioc_self).const_mul _
      refine (hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo).congr_set_ae
        Ioo_ae_eq_Ioc.symm
      rw [doubleParetoPDFReal_of_lt s0 mutilde sigma lam hx.1 hx.2, Real.div_rpow hx.1.le hs0.le]
      dsimp [C, β]
      have hpow : x ^ (p + doubleParetoLowerExponent mutilde sigma lam - 1) =
          x ^ p * x ^ (doubleParetoLowerExponent mutilde sigma lam - 1) := by
        rw [← Real.rpow_add hx.1]; congr 1; ring
      rw [hpow]; ring
    · have hbase : IntegrableOn
          (fun x : ℝ ↦ (C / s0 ^ (-α - 1)) * x ^ (p - α - 1)) (Set.Ioi s0) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : p - α - 1 < -1) hs0).const_mul _
      refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      dsimp only
      have hx0 : 0 < x := lt_trans hs0 hx
      rw [doubleParetoPDFReal_of_ge hs0 mutilde sigma lam hx.le, Real.div_rpow hx0.le hs0.le]
      dsimp [C, α]
      have hpow : x ^ (p - doubleParetoUpperExponent mutilde sigma lam - 1) =
          x ^ p * x ^ (-doubleParetoUpperExponent mutilde sigma lam - 1) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      rw [hpow]; ring

end ProbabilityTheory
