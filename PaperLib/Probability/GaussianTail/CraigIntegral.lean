module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Craig's Integral Representation and Exponential Expectations for the Gaussian Tail Function

This module formalizes Craig's finite-interval trigonometric integral representation for the
standard Gaussian upper tail function `ProbabilityTheory.gaussianQ` on $[0, \infty)$,
$$
  Q(x) = \frac{1}{\pi} \int_0^{\pi / 2} \exp\!\left(-\frac{x^2}{2 \sin^2 \theta}\right)
    \mathrm{d}\theta \qquad (x \ge 0),
$$
regularity and integrability of the trigonometric integrand, negative-axis sharpness witnesses
showing failure of the identity for $x < 0$, Craig's moment-generating function expectation identity
for $Q(\sqrt{c\,\Omega})$ on general finite measure spaces, the Laplace transform of
`ProbabilityTheory.expMeasure` at nonnegative arguments, and the resulting closed-form exponential
expectations, monotonicity, high-SNR asymptotics, and derivative/product-integral identities for
$Q(\sqrt{a Y})$ and $Q(\sqrt{a Y})\,Q(\sqrt{b Y})$ under $Y \sim \mathrm{Exp}(r)$ ($r > 0$).

## Main definitions

- `ProbabilityTheory.craigIntegrand`: the angular integrand
  $\exp\bigl(-x^2 / (2 \sin^2 \theta)\bigr)$ appearing in Craig's representation.

## Main results

- `ProbabilityTheory.craigIntegrand_def`, `ProbabilityTheory.craigIntegrand_zero`,
  `ProbabilityTheory.exp_neg_sq_div_two_mul_sin_sq_nonneg`,
  `ProbabilityTheory.exp_neg_sq_div_two_mul_sin_sq_le_one`,
  `ProbabilityTheory.continuousOn_exp_neg_sq_div_two_mul_sin_sq`,
  `ProbabilityTheory.integrableOn_exp_neg_sq_div_two_mul_sin_sq`,
  `ProbabilityTheory.intervalIntegrable_exp_neg_sq_div_two_mul_sin_sq`,
  `ProbabilityTheory.intervalIntegral_exp_neg_sq_div_two_mul_sin_sq_eq_setIntegral`: pointwise
  definition, bounds, continuity on $(0, \pi / 2)$, and Lebesgue/interval integrability of Craig's
  integrand.
- `ProbabilityTheory.gaussianQ_eq_craigIntegral`,
  `ProbabilityTheory.gaussianQ_eq_craig_setIntegral`: Craig's interval-integral and set-integral
  identities for `ProbabilityTheory.gaussianQ` on $[0, \infty)$, proved under standard Lean axioms.
- `ProbabilityTheory.craig_integral_zero`, `ProbabilityTheory.craig_integral_le_half`,
  `ProbabilityTheory.craig_integral_lt_gaussianQ_of_neg`,
  `ProbabilityTheory.not_gaussianQ_eq_craig_integral_of_neg`: evaluation at $x = 0$, global upper
  bound $1 / 2$, and strict reversal on $(-\infty, 0)$.
- `ProbabilityTheory.intervalIntegrable_mgf_neg_div_two_mul_sin_sq`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_mul_eq_craig_mgf`,
  `ProbabilityTheory.mgf_neg_expMeasure`: general MGF averaging identity on finite measure spaces
  and Laplace transform of `ProbabilityTheory.expMeasure`.
- `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_mul_expMeasure`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_inv`,
  `ProbabilityTheory.HasLaw.integral_gaussianQ_sqrt_expMeasure`,
  `ProbabilityTheory.HasLaw.integral_gaussianQ_sqrt_expMeasure_inv`,
  `ProbabilityTheory.integral_sum_gaussianQ_sqrt_expMeasure`,
  `ProbabilityTheory.HasLaw.integral_sum_gaussianQ_sqrt_expMeasure`: closed-form exponential
  expectations, double-integral product formula, `HasLaw` pushforwards, and finite linear
  combinations.
- `ProbabilityTheory.hasDerivAt_gaussianQ_sqrt_mul`,
  `ProbabilityTheory.hasDerivAt_exp_neg_mul_gaussianQ_sqrt_antideriv`,
  `ProbabilityTheory.integrableOn_exp_mul_gaussianQ_sqrt`,
  `ProbabilityTheory.integrable_gaussianQ_sqrt_expMeasure`,
  `ProbabilityTheory.integral_Ioi_exp_mul_gaussianQ_sqrt`: derivative/antiderivative cancellation
  and improper-integral forms.
- `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_zero_scale`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_pos`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_le_half`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_lt_half`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_mono_rate`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_strictMono_rate`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_inv_anti`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_inv_strictAnti`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_anti_scale`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_strictAnti_scale`,
  `ProbabilityTheory.tendsto_integral_gaussianQ_sqrt_expMeasure_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_integral_gaussianQ_sqrt_expMeasure_inv_atTop`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_one_one`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_three_one`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_nonpos`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_expMeasure_nonpos_ne_half`: bounds, parameter
  monotonicity, high-SNR limits, and non-vacuity / boundary witnesses.

## References

- John W. Craig, *A new, simple and exact result for calculating the probability of error for
  two-dimensional signal constellations*, IEEE Military Communications Conference (MILCOM), 1991,
  pp. 571–575.
- Marvin K. Simon and Mohamed-Slim Alouini, *Digital Communication over Fading Channels*, 2nd ed.,
  Wiley, 2005, Chapter 5.
- Andrea Goldsmith, *Wireless Communications*, Cambridge University Press, 2005, Chapter 6.

## References

* Selma Benouadah, Mojtaba Vaezi, Ruizhan Shen, Hamid Jafarkhani, *End-to-End NOMA with Perfect
  and Quantized CSI Over Rayleigh Fading Channels*, arXiv:2602.13446 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Craig's angular integrand and regularity -/

/-- The angular integrand $\exp\bigl(-x^2 / (2 \sin^2 \theta)\bigr)$ appearing in Craig's
finite-interval integral representation of `ProbabilityTheory.gaussianQ`. -/
def craigIntegrand (x θ : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))

/-- Pointwise formula for `ProbabilityTheory.craigIntegrand`. -/
@[grind =]
theorem craigIntegrand_def (x θ : ℝ) :
    craigIntegrand x θ = Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  rfl

/-- At $x = 0$, Craig's integrand equals $1$ for every angle $\theta \in \mathbb{R}$. -/
theorem craigIntegrand_zero (θ : ℝ) :
    craigIntegrand 0 θ = 1 := by
  simp [craigIntegrand_def]

/-- Pointwise nonnegativity of Craig's trigonometric integrand on $\mathbb{R}$. -/
theorem exp_neg_sq_div_two_mul_sin_sq_nonneg (x θ : ℝ) :
    0 ≤ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) :=
  (Real.exp_pos _).le

/-- Pointwise upper bound $\exp(-x^2 / (2\sin^2\theta)) \le 1$ on $\mathbb{R}$ (including at
multiples of $\pi$ under real division by zero). -/
theorem exp_neg_sq_div_two_mul_sin_sq_le_one (x θ : ℝ) :
    Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) ≤ 1 := by
  refine Real.exp_le_one_iff.mpr ?_
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) (by positivity)

/-- Continuity of Craig's integrand $\theta \mapsto \exp(-x^2 / (2\sin^2\theta))$ on the open
first-quadrant interval $(0, \pi / 2)$. -/
theorem continuousOn_exp_neg_sq_div_two_mul_sin_sq (x : ℝ) :
    ContinuousOn (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      (Set.Ioo 0 (Real.pi / 2)) := by
  refine ContinuousOn.rexp (continuousOn_const.div ?_ fun θ hθ ↦ ?_)
  · exact (continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn
  · have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (half_lt_self Real.pi_pos))
    positivity

/-- Lebesgue integrability of Craig's integrand on $(0, \pi / 2)$. -/
theorem integrableOn_exp_neg_sq_div_two_mul_sin_sq (x : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      (Set.Ioo 0 (Real.pi / 2)) := by
  have : Fact (volume (Set.Ioo (0 : ℝ) (Real.pi / 2)) < ⊤) := ⟨measure_Ioo_lt_top⟩
  refine MeasureTheory.Integrable.of_bound
    ((continuousOn_exp_neg_sq_div_two_mul_sin_sq x).aestronglyMeasurable measurableSet_Ioo) 1 ?_
  filter_upwards with θ
  rw [Real.norm_of_nonneg (exp_neg_sq_div_two_mul_sin_sq_nonneg x θ)]
  exact exp_neg_sq_div_two_mul_sin_sq_le_one x θ

/-- Interval integrability of Craig's integrand on $[0, \pi / 2]$. -/
theorem intervalIntegrable_exp_neg_sq_div_two_mul_sin_sq (x : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_div_two_pos.le).mpr
    (integrableOn_exp_neg_sq_div_two_mul_sin_sq x)

/-- Equality between the interval integral over $0..\pi/2$ and the set integral over
$(0, \pi / 2)$ for Craig's integrand. -/
theorem intervalIntegral_exp_neg_sq_div_two_mul_sin_sq_eq_setIntegral (x : ℝ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) =
      ∫ θ in Set.Ioo 0 (Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le, integral_Ioc_eq_integral_Ioo]

/-! ### Analytic lemmas for Craig's integral -/

private lemma sin_pos_of_mem_Ioc_pi_div_two {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

private lemma craigIntegrand_le_exp_neg_sq_div_two (x : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) ≤ Real.exp (-x ^ 2 / 2) := by
  have hsin_pos : 0 < Real.sin θ := sin_pos_of_mem_Ioc_pi_div_two hθ
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hsin_sq_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsin_pos
  have hsin_sq_le : Real.sin θ ^ 2 ≤ 1 := by nlinarith
  apply Real.exp_le_exp.mpr
  have hle : x ^ 2 / 2 ≤ x ^ 2 / (2 * Real.sin θ ^ 2) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith [sq_nonneg x]
  linarith [show -x ^ 2 / (2 * Real.sin θ ^ 2) = -(x ^ 2 / (2 * Real.sin θ ^ 2)) by ring,
    show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring]

private lemma continuousOn_craigIntegrand (x : ℝ) :
    ContinuousOn (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      (Ioc 0 (Real.pi / 2)) := by
  refine ContinuousOn.rexp (continuousOn_const.div ?_ ?_)
  · exact continuousOn_const.mul ((Real.continuous_sin.pow 2).continuousOn)
  · intro θ hθ
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (sin_pos_of_mem_Ioc_pi_div_two hθ).ne')

private lemma craigDeriv_norm_le {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    ‖-(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))‖ ≤ 2 / x := by
  by_cases hsin : Real.sin θ = 0
  · rw [hsin, sq, mul_zero, div_zero, neg_zero, zero_mul, norm_zero]
    positivity
  · have hsin_sq : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
    set t : ℝ := x ^ 2 / (2 * Real.sin θ ^ 2)
    have ht_pos : 0 < t := by positivity
    have hte : t * Real.exp (-t) ≤ 1 := by
      have h1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      calc
        t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hnonneg : 0 ≤ (x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
      positivity
    rw [neg_mul, norm_neg, Real.norm_of_nonneg hnonneg, le_div_iff₀ hx]
    have hid : (x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) * x =
        2 * (t * Real.exp (-t)) := by
      dsimp only [t]
      rw [show -x ^ 2 / (2 * Real.sin θ ^ 2) = -(x ^ 2 / (2 * Real.sin θ ^ 2)) by ring]
      ring
    linarith

private lemma hasDerivAt_craigIntegrand_x (x θ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2 / (2 * Real.sin θ ^ 2)))
      (-(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) x := by
  have hquad : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * Real.sin θ ^ 2))
      (-(x / Real.sin θ ^ 2)) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).fun_neg
    refine (h1.div_const (2 * Real.sin θ ^ 2)).congr_deriv ?_
    by_cases hsin : Real.sin θ = 0
    · simp [hsin]
    · field_simp [hsin]
  refine (hquad.exp).congr_deriv ?_
  ring

private lemma hasDerivAt_craigAntideriv {x θ : ℝ} (hx : 0 < x)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt
      (fun t : ℝ ↦ -Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) *
        gaussianQ (x * Real.cos t / Real.sin t))
      (-(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) θ := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hcot : HasDerivAt (fun t : ℝ ↦ x * Real.cos t / Real.sin t)
      (-(x / Real.sin θ ^ 2)) θ := by
    have hnum : HasDerivAt (fun t : ℝ ↦ x * Real.cos t) (x * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul x
    refine (hnum.div (Real.hasDerivAt_sin θ) hsin_ne).congr_deriv ?_
    field_simp [hsin_ne]
    rw [hcos_sq]
    ring
  have hQ : HasDerivAt (fun t : ℝ ↦ gaussianQ (x * Real.cos t / Real.sin t))
      (-gaussianPDFReal 0 1 (x * Real.cos θ / Real.sin θ) * (-(x / Real.sin θ ^ 2))) θ :=
    (hasDerivAt_gaussianQ (x * Real.cos θ / Real.sin θ)).comp θ hcot
  refine (hQ.const_mul (-Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2))).congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_eq : -x ^ 2 / 2 + -((x * Real.cos θ / Real.sin θ) ^ 2 / 2) =
      -x ^ 2 / (2 * Real.sin θ ^ 2) := by
    field_simp [hsin_ne]
    linarith [Real.sin_sq_add_cos_sq θ]
  calc
    -Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) *
        (-((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((x * Real.cos θ / Real.sin θ) ^ 2 / 2))) *
          -(x / Real.sin θ ^ 2))
      = -(Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
          (x / Real.sin θ ^ 2) *
          (Real.exp (-x ^ 2 / 2) *
            Real.exp (-((x * Real.cos θ / Real.sin θ) ^ 2 / 2))) := by ring
    _ = -(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
      rw [mul_inv_cancel₀ hsp, ← Real.exp_add, hexp_eq]
      ring

private lemma tendsto_mul_cos_div_sin_nhdsGT_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun θ : ℝ ↦ x * Real.cos θ / Real.sin θ) (𝓝[>] 0) atTop := by
  have hsin_nhds : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : ContinuousAt Real.sin 0 := Real.continuous_sin.continuousAt
      simpa only [Real.sin_zero] using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hinv : Tendsto (fun θ : ℝ ↦ (Real.sin θ)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin_nhds
  have hnum : Tendsto (fun θ : ℝ ↦ x * Real.cos θ) (𝓝[>] 0) (𝓝 x) := by
    have h0 : ContinuousAt Real.cos 0 := Real.continuous_cos.continuousAt
    simpa only [Real.cos_zero, mul_one] using
      (h0.tendsto.const_mul x).mono_left nhdsWithin_le_nhds
  exact (Filter.Tendsto.pos_mul_atTop hx hnum hinv).congr fun θ ↦ (div_eq_mul_inv _ _).symm

private lemma integral_craigDeriv_eq {x : ℝ} (hx : 0 < x) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      -(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) =
      -(Real.sqrt (2 * Real.pi) / 2) * Real.exp (-x ^ 2 / 2) := by
  set G : ℝ → ℝ := fun θ ↦
    -Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2) *
      gaussianQ (x * Real.cos θ / Real.sin θ)
  have hpi2 : (0 : ℝ) < Real.pi / 2 := div_pos Real.pi_pos two_pos
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ -(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2.le]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 / x)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine (ContinuousOn.neg (continuousOn_const.div ?_ ?_)).mul
        (continuousOn_craigIntegrand x)
      · exact (Real.continuous_sin.pow 2).continuousOn
      · intro θ hθ
        exact pow_ne_zero 2 (sin_pos_of_mem_Ioc_pi_div_two hθ).ne'
    · exact Filter.Eventually.of_forall (craigDeriv_norm_le hx)
  have hG0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hQ0 : Tendsto (fun θ : ℝ ↦ gaussianQ (x * Real.cos θ / Real.sin θ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_gaussianQ_atTop.comp (tendsto_mul_cos_div_sin_nhdsGT_zero hx)
    simpa [G] using hQ0.const_mul (-Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2))
  have hGpi2 : Tendsto G (𝓝[<] (Real.pi / 2))
      (𝓝 (-(Real.sqrt (2 * Real.pi) / 2) * Real.exp (-x ^ 2 / 2))) := by
    have hcot_cont : ContinuousAt (fun θ : ℝ ↦ x * Real.cos θ / Real.sin θ) (Real.pi / 2) := by
      refine ((continuousAt_const.mul Real.continuous_cos.continuousAt).div
        Real.continuous_sin.continuousAt ?_)
      rw [Real.sin_pi_div_two]
      exact one_ne_zero
    have hG_cont : ContinuousAt G (Real.pi / 2) :=
      continuousAt_const.mul (continuous_gaussianQ.continuousAt.comp hcot_cont)
    have hval : G (Real.pi / 2) = -(Real.sqrt (2 * Real.pi) / 2) * Real.exp (-x ^ 2 / 2) := by
      dsimp only [G]
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_div, gaussianQ_zero]
      ring
    exact hval ▸ hG_cont.tendsto.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hpi2
    (fun θ hθ ↦ hasDerivAt_craigAntideriv hx hθ) hint hG0 hGpi2, sub_zero]

private lemma hasDerivAt_craigIntegral {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt
      (fun x : ℝ ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      (-gaussianPDFReal 0 1 x₀) x₀ := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  set μ : Measure ℝ := volume.restrict (Ioc 0 (Real.pi / 2))
  let F : ℝ → ℝ → ℝ := fun x θ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))
  let F' : ℝ → ℝ → ℝ := fun x θ ↦
    -(x / Real.sin θ ^ 2) * Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))
  have hs : Ioi (x₀ / 2) ∈ 𝓝 x₀ := Ioi_mem_nhds (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
    Filter.Eventually.of_forall fun x ↦
      (continuousOn_craigIntegrand x).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F x₀) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2).mp
      (intervalIntegrable_exp_neg_sq_div_two_mul_sin_sq x₀)
  have hF'_meas : AEStronglyMeasurable (F' x₀) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (ContinuousOn.neg (continuousOn_const.div ?_ ?_)).mul
      (continuousOn_craigIntegrand x₀)
    · exact (Real.continuous_sin.pow 2).continuousOn
    · intro θ hθ
      exact pow_ne_zero 2 (sin_pos_of_mem_Ioc_pi_div_two hθ).ne'
  have h_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Ioi (x₀ / 2), ‖F' x θ‖ ≤ 4 / x₀ := by
    refine Filter.Eventually.of_forall fun θ x hx ↦ ?_
    rw [mem_Ioi] at hx
    have hx_pos : 0 < x := by linarith
    refine (craigDeriv_norm_le hx_pos θ).trans ?_
    rw [div_le_div_iff₀ hx_pos hx₀]
    linarith
  have bound_int : Integrable (fun _ : ℝ ↦ 4 / x₀) μ :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h_diff : ∀ᵐ θ ∂μ, ∀ x ∈ Ioi (x₀ / 2), HasDerivAt (F · θ) (F' x θ) x :=
    Filter.Eventually.of_forall fun θ x _ ↦ hasDerivAt_craigIntegrand_x x θ
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound bound_int h_diff).2
  have hconv : (fun x : ℝ ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), F x θ) =
      fun x : ℝ ↦ Real.pi⁻¹ * ∫ θ, F x θ ∂μ := by
    ext x
    rw [intervalIntegral.integral_of_le hpi2]
  change HasDerivAt (fun x : ℝ ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), F x θ)
    (-gaussianPDFReal 0 1 x₀) x₀
  rw [hconv]
  refine (hparam.const_mul Real.pi⁻¹).congr_deriv ?_
  rw [← intervalIntegral.integral_of_le hpi2, integral_craigDeriv_eq hx₀,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hs2p : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [show -x₀ ^ 2 / 2 = -(x₀ ^ 2 / 2) by ring]
  field_simp [hs2p, hpi_ne]
  rw [Real.sq_sqrt (by positivity)]

private lemma tendsto_craigIntegral_atTop :
    Tendsto
      (fun x : ℝ ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      atTop (𝓝 0) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hquad : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot := by
    have hlin : Tendsto (fun x : ℝ ↦ -x + 1) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := (1 : ℝ)))
    refine tendsto_atBot_mono (fun x ↦ ?_) hlin
    nlinarith [sq_nonneg (x - 1)]
  have hexp : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hquad).const_mul (1 / 2 : ℝ)
  refine squeeze_zero (fun x ↦ ?_) (fun x ↦ ?_) hexp
  · refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg hpi2
      fun θ _ ↦ exp_neg_sq_div_two_mul_sin_sq_nonneg x θ
  · have hint_le : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) ≤
        ∫ _ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / 2) := by
      rw [intervalIntegral.integral_of_le hpi2, intervalIntegral.integral_of_le hpi2]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2).mp
          (intervalIntegrable_exp_neg_sq_div_two_mul_sin_sq x))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun θ hθ ↦ craigIntegrand_le_exp_neg_sq_div_two x hθ
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    calc
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))
        ≤ Real.pi⁻¹ * ((Real.pi / 2) * Real.exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (1 / 2) * Real.exp (-x ^ 2 / 2) := by
          field_simp [Real.pi_pos.ne']

/-! ### Craig's integral identity and negative-axis sharpness -/

/-- **Craig's integral representation** for the standard Gaussian upper tail function: for every
$x \ge 0$,
$$
  Q(x) = \frac{1}{\pi} \int_0^{\pi / 2} \exp\!\left(-\frac{x^2}{2 \sin^2 \theta}\right)
    \mathrm{d}\theta.
$$ -/
theorem gaussianQ_eq_craigIntegral {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, gaussianQ_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    field_simp [Real.pi_pos.ne']
  · let D : ℝ → ℝ := fun u ↦
      (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-u ^ 2 / (2 * Real.sin θ ^ 2))) - gaussianQ u
    have hD_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt D 0 u := by
      intro u hu
      simpa using (hasDerivAt_craigIntegral hu).fun_sub (hasDerivAt_gaussianQ u)
    have hD_diff : DifferentiableOn ℝ D (Ioi 0) :=
      fun u hu ↦ (hD_deriv u hu).differentiableAt.differentiableWithinAt
    have hD_zero : EqOn (deriv D) 0 (Ioi 0) :=
      fun u hu ↦ (hD_deriv u hu).deriv
    have hD_const : ∀ y ∈ Ioi (0 : ℝ), D y = D x := fun y hy ↦
      IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi hD_diff hD_zero hy hx_pos
    have hD_tendsto_zero : Tendsto D atTop (𝓝 0) := by
      simpa using tendsto_craigIntegral_atTop.sub tendsto_gaussianQ_atTop
    have hD_tendsto_const : Tendsto D atTop (𝓝 (D x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact (hD_const y hy).symm
    have hDx : D x = 0 := tendsto_nhds_unique hD_tendsto_const hD_tendsto_zero
    dsimp only [D] at hDx
    linarith

/-- **Craig's set-integral representation** of the standard Gaussian tail function: for every
$x \ge 0$,
$$Q(x) = \frac{1}{\pi} \int_{(0, \pi / 2)}
  \exp\!\left(-\frac{x^2}{2\sin^2\theta}\right) d\theta.$$ -/
theorem gaussianQ_eq_craig_setIntegral {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x =
      Real.pi⁻¹ * ∫ θ in Set.Ioo 0 (Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  rw [gaussianQ_eq_craigIntegral hx,
    intervalIntegral_exp_neg_sq_div_two_mul_sin_sq_eq_setIntegral]

/-- Evaluation of Craig's trigonometric integral at $x = 0$, matching $Q(0) = 1 / 2$. -/
theorem craig_integral_zero :
    Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-(0 : ℝ) ^ 2 / (2 * Real.sin θ ^ 2)) = 1 / 2 := by
  rw [← gaussianQ_eq_craigIntegral le_rfl, gaussianQ_zero]

/-- For every real $x \in \mathbb{R}$ (positive, zero, or negative), Craig's trigonometric
integral is bounded above by $1 / 2$. -/
theorem craig_integral_le_half (x : ℝ) :
    Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) ≤ 1 / 2 := by
  have hmono : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) ≤
      ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) :=
    intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
      (intervalIntegrable_exp_neg_sq_div_two_mul_sin_sq x) intervalIntegrable_const
      fun θ _ ↦ exp_neg_sq_div_two_mul_sin_sq_le_one x θ
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.pi_pos.le)
  have hpi : Real.pi⁻¹ * (Real.pi / 2) = 1 / 2 := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- Strict reversal of Craig's formula on $(-\infty, 0)$: for every $x < 0$,
$\pi^{-1} \int_0^{\pi/2} \exp(-x^2 / (2\sin^2\theta))\,d\theta < Q(x)$. -/
theorem craig_integral_lt_gaussianQ_of_neg {x : ℝ} (hx : x < 0) :
    Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) < gaussianQ x :=
  (craig_integral_le_half x).trans_lt (half_lt_gaussianQ_of_neg hx)

/-- Domain sharpness of Craig's formula: for every negative $x < 0$, $Q(x)$ does not equal
Craig's trigonometric integral. -/
theorem not_gaussianQ_eq_craig_integral_of_neg {x : ℝ} (hx : x < 0) :
    ¬ gaussianQ x = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) :=
  (craig_integral_lt_gaussianQ_of_neg hx).ne'

/-! ### Craig's moment-generating function expectation identity -/

private lemma integrable_craigMGFKernel {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {Ω : α → ℝ} (hΩm : AEMeasurable Ω P) (hΩ : ∀ᵐ ω ∂P, 0 ≤ Ω ω)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun p : α × ℝ ↦ Real.exp (-(c / (2 * Real.sin p.2 ^ 2)) * Ω p.1))
      (P.prod (volume.restrict (Set.Ioo 0 (Real.pi / 2)))) := by
  let μθ : Measure ℝ := volume.restrict (Set.Ioo 0 (Real.pi / 2))
  have : Fact (volume (Set.Ioo (0 : ℝ) (Real.pi / 2)) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hmeas_Ω : AEMeasurable (fun p : α × ℝ ↦ Ω p.1) (P.prod μθ) :=
    hΩm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hmeas_t : Measurable (fun p : α × ℝ ↦ -(c / (2 * Real.sin p.2 ^ 2))) :=
    (measurable_const.div
      (measurable_const.mul ((Real.measurable_sin.comp measurable_snd).pow_const 2))).neg
  have haesm : AEStronglyMeasurable
      (fun p : α × ℝ ↦ Real.exp (-(c / (2 * Real.sin p.2 ^ 2)) * Ω p.1)) (P.prod μθ) :=
    (hmeas_t.aemeasurable.mul hmeas_Ω).exp.aestronglyMeasurable
  have hae_nn : ∀ᵐ p : α × ℝ ∂P.prod μθ, 0 ≤ Ω p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hΩ
  refine MeasureTheory.Integrable.of_bound haesm 1 ?_
  filter_upwards [hae_nn] with p hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have hcoef : 0 ≤ c / (2 * Real.sin p.2 ^ 2) := by positivity
  nlinarith

/-- Interval integrability of $\theta \mapsto M_\Omega(-c / (2\sin^2\theta))$ over $[0, \pi / 2]$
for any nonnegative measurable function $\Omega$ on a finite measure space and any $c \ge 0$. -/
theorem intervalIntegrable_mgf_neg_div_two_mul_sin_sq {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {Ω : α → ℝ} (hΩm : AEMeasurable Ω P)
    (hΩ : ∀ᵐ ω ∂P, 0 ≤ Ω ω) {c : ℝ} (hc : 0 ≤ c) :
    IntervalIntegrable (fun θ : ℝ ↦ mgf Ω P (-(c / (2 * Real.sin θ ^ 2))))
      volume 0 (Real.pi / 2) := by
  have hint_prod := integrable_craigMGFKernel hΩm hΩ hc
  have hint_on : IntegrableOn (fun θ : ℝ ↦ mgf Ω P (-(c / (2 * Real.sin θ ^ 2))))
      (Set.Ioo 0 (Real.pi / 2)) := by
    rw [IntegrableOn]
    simpa only [mgf] using hint_prod.integral_prod_right
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_div_two_pos.le).mpr hint_on

/-- **Craig's MGF expectation identity**: for any almost surely nonnegative measurable function
$\Omega$ on a finite measure space $(\Omega_0, \mathcal{F}, P)$ and any $c \ge 0$,
$$\int Q(\sqrt{c\,\Omega})\,dP
  = \frac{1}{\pi} \int_0^{\pi/2} M_\Omega\!\left(-\frac{c}{2\sin^2\theta}\right) d\theta,$$
where $M_\Omega(t) = \int e^{t\Omega}\,dP$ is `ProbabilityTheory.mgf`. -/
theorem integral_gaussianQ_sqrt_mul_eq_craig_mgf {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {Ω : α → ℝ} (hΩm : AEMeasurable Ω P)
    (hΩ : ∀ᵐ ω ∂P, 0 ≤ Ω ω) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, gaussianQ (Real.sqrt (c * Ω ω)) ∂P =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), mgf Ω P (-(c / (2 * Real.sin θ ^ 2))) := by
  have hae_q : (fun ω ↦ gaussianQ (Real.sqrt (c * Ω ω))) =ᵐ[P]
      fun ω ↦ Real.pi⁻¹ * ∫ θ in Set.Ioo 0 (Real.pi / 2),
        Real.exp (-(c / (2 * Real.sin θ ^ 2)) * Ω ω) := by
    filter_upwards [hΩ] with ω hω
    have hcω : 0 ≤ c * Ω ω := mul_nonneg hc hω
    rw [gaussianQ_eq_craig_setIntegral (Real.sqrt_nonneg _)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    congr 1
    rw [Real.sq_sqrt hcω]
    ring
  have hswap := integral_integral_swap
    (f := fun ω θ ↦ Real.exp (-(c / (2 * Real.sin θ ^ 2)) * Ω ω))
    (integrable_craigMGFKernel hΩm hΩ hc)
  have hint_eq : (∫ θ in (0 : ℝ)..(Real.pi / 2), mgf Ω P (-(c / (2 * Real.sin θ ^ 2)))) =
      ∫ θ in Set.Ioo 0 (Real.pi / 2), mgf Ω P (-(c / (2 * Real.sin θ ^ 2))) := by
    rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le, integral_Ioc_eq_integral_Ioo]
  rw [integral_congr_ae hae_q, integral_const_mul, hswap, hint_eq]
  simp only [mgf]

/-! ### Exponential Laplace transform and MGF averaging of Gaussian tails -/

/-- Laplace transform of the exponential distribution `ProbabilityTheory.expMeasure` at a
nonnegative argument: for $r > 0$ and $s \ge 0$,
$$
  \int e^{-s y}\,\mathrm{d}(\mathrm{expMeasure}\;r)(y) = \frac{r}{r + s}.
$$ -/
theorem mgf_neg_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ y, Real.exp (-s * y) ∂expMeasure r = r / (r + s) := by
  have hrs : 0 < r + s := by linarith
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  have hcongr : (∫ y in Ioi (0 : ℝ), (r * Real.exp (-(r * y))) • Real.exp (-s * y)) =
      ∫ y in Ioi (0 : ℝ), r * Real.exp (-((r + s) * y)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hcongr]
  have hderiv : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(r / (r + s)) * Real.exp (-((r + s) * t)))
        (r * Real.exp (-((r + s) * y))) y := by
    intro y _
    have hlin : HasDerivAt (fun t : ℝ ↦ -((r + s) * t)) (-(r + s)) y := by
      simpa using ((hasDerivAt_id' y).const_mul (r + s)).fun_neg
    refine (hlin.exp.const_mul (-(r / (r + s)))).congr_deriv ?_
    field_simp [hrs.ne']
  have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ r * Real.exp (-((r + s) * y)) :=
    fun y _ ↦ by positivity
  have htendsto : Tendsto (fun t : ℝ ↦ -(r / (r + s)) * Real.exp (-((r + s) * t)))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -((r + s) * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hrs tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-(r / (r + s)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto]
  simp

private lemma trig_resolvent_hasDerivAt {c θ : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt
      (fun t : ℝ ↦ t - Real.sqrt (c / (1 + c)) *
        Real.arctan (Real.sqrt ((1 + c) / c) * Real.tan t))
      (Real.sin θ ^ 2 / (Real.sin θ ^ 2 + c)) θ := by
  have h1c : 0 < 1 + c := by linarith
  set s : ℝ := Real.sqrt (c / (1 + c))
  set k : ℝ := Real.sqrt ((1 + c) / c)
  have hsk : s * k = 1 := by
    dsimp only [s, k]
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ h1c.ne', div_self hc.ne',
      Real.sqrt_one]
  have hk_sq : k ^ 2 = (1 + c) / c := Real.sq_sqrt (by positivity)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have htan : HasDerivAt (fun t : ℝ ↦ k * Real.tan t) (k * (1 / Real.cos θ ^ 2)) θ :=
    (Real.hasDerivAt_tan hcos_ne).const_mul k
  have harctan : HasDerivAt (fun t : ℝ ↦ Real.arctan (k * Real.tan t))
      ((1 / (1 + (k * Real.tan θ) ^ 2)) * (k * (1 / Real.cos θ ^ 2))) θ := by
    change HasDerivAt (Real.arctan ∘ fun t : ℝ ↦ k * Real.tan t) _ θ
    exact (Real.hasDerivAt_arctan (k * Real.tan θ)).comp θ htan
  refine ((hasDerivAt_id' θ).fun_sub (harctan.const_mul s)).congr_deriv ?_
  have hden_pos : 0 < Real.sin θ ^ 2 + c := by positivity
  rw [Real.tan_eq_sin_div_cos, mul_pow, hk_sq, div_pow]
  have hinner_ne : 1 + (1 + c) / c * (Real.sin θ ^ 2 / Real.cos θ ^ 2) ≠ 0 := by positivity
  have hnum_eq : s * (1 / (1 + (1 + c) / c * (Real.sin θ ^ 2 / Real.cos θ ^ 2)) *
      (k * (1 / Real.cos θ ^ 2))) = c / (Real.sin θ ^ 2 + c) := by
    calc
      s * (1 / (1 + (1 + c) / c * (Real.sin θ ^ 2 / Real.cos θ ^ 2)) *
          (k * (1 / Real.cos θ ^ 2)))
        = (s * k) * (1 / (1 + (1 + c) / c * (Real.sin θ ^ 2 / Real.cos θ ^ 2)) *
            (1 / Real.cos θ ^ 2)) := by ring
      _ = c / (Real.sin θ ^ 2 + c) := by
          rw [hsk, one_mul]
          field_simp [hc.ne', hcos_ne, hden_pos.ne', hinner_ne]
          rw [hcos_sq]
          ring
  rw [hnum_eq]
  field_simp [hden_pos.ne']
  ring

private lemma integral_sin_sq_div_sin_sq_add {c : ℝ} (hc : 0 < c) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 / (Real.sin θ ^ 2 + c)) =
      (Real.pi / 2) * (1 - Real.sqrt (c / (1 + c))) := by
  have h1c : 0 < 1 + c := by linarith
  set s : ℝ := Real.sqrt (c / (1 + c))
  set k : ℝ := Real.sqrt ((1 + c) / c)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by positivity)
  set G : ℝ → ℝ := fun θ ↦ θ - s * Real.arctan (k * Real.tan θ)
  have hpi2 : (0 : ℝ) < Real.pi / 2 := div_pos Real.pi_pos two_pos
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ 2 / (Real.sin θ ^ 2 + c))
      volume 0 (Real.pi / 2) := by
    refine Continuous.intervalIntegrable ?_ 0 (Real.pi / 2)
    exact (Real.continuous_sin.pow 2).div
      ((Real.continuous_sin.pow 2).add continuous_const) fun θ ↦ by positivity
  have hG0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have htan0 : ContinuousAt Real.tan 0 := by
      refine Real.continuousAt_tan.mpr ?_
      rw [Real.cos_zero]
      exact one_ne_zero
    have hG_cont : ContinuousAt G 0 :=
      continuousAt_id.sub (continuousAt_const.mul
        (Real.continuous_arctan.continuousAt.comp (continuousAt_const.mul htan0)))
    have hval : G 0 = 0 := by simp [G]
    simpa only [hval] using hG_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hGpi2 : Tendsto G (𝓝[<] (Real.pi / 2)) (𝓝 ((Real.pi / 2) * (1 - s))) := by
    have hktan : Tendsto (fun θ : ℝ ↦ k * Real.tan θ) (𝓝[<] (Real.pi / 2)) atTop :=
      Filter.Tendsto.const_mul_atTop hk_pos Real.tendsto_tan_pi_div_two
    have harctan : Tendsto (fun θ : ℝ ↦ Real.arctan (k * Real.tan θ))
        (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hktan
    have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hsub := hid.sub (harctan.const_mul s)
    convert hsub using 2
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hpi2
    (fun θ hθ ↦ trig_resolvent_hasDerivAt hc hθ) hint hG0 hGpi2, sub_zero]

/-- Exact expectation of $Q(\sqrt{a Y})$ when $Y$ follows `ProbabilityTheory.expMeasure r`
($r > 0$, $a \ge 0$):
$$
  \int Q(\sqrt{a y})\,\mathrm{d}(\mathrm{expMeasure}\;r)(y)
    = \frac{1}{2}\left(1 - \sqrt{\frac{a}{2 r + a}}\right).
$$ -/
theorem integral_gaussianQ_sqrt_expMeasure {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ∫ y, gaussianQ (Real.sqrt (a * y)) ∂expMeasure r =
      (1 - Real.sqrt (a / (2 * r + a))) / 2 := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [gaussianQ_zero]
  · have hmgf := integral_gaussianQ_sqrt_mul_eq_craig_mgf aemeasurable_id
      (TauCeti.Probability.ae_pos_expMeasure r |>.mono fun _ hy ↦ hy.le) ha
    simp only [id_eq] at hmgf
    rw [hmgf]
    set c : ℝ := a / (2 * r)
    have hc_pos : 0 < c := by positivity
    have hinner : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        mgf id (expMeasure r) (-(a / (2 * Real.sin θ ^ 2)))) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 / (Real.sin θ ^ 2 + c) := by
      have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
      rw [intervalIntegral.integral_of_le hpi2, intervalIntegral.integral_of_le hpi2]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
      simp only [mgf, id_eq]
      rw [mgf_neg_expMeasure hr (by positivity)]
      have hsin_ne : Real.sin θ ≠ 0 := (sin_pos_of_mem_Ioc_pi_div_two hθ).ne'
      dsimp only [c]
      field_simp [hr.ne', hsin_ne]
    rw [hinner, integral_sin_sq_div_sin_sq_add hc_pos]
    have hc_eq : c / (1 + c) = a / (2 * r + a) := by
      dsimp only [c]
      have h2ra : 2 * r + a ≠ 0 := by positivity
      field_simp [hr.ne', h2ra]
    rw [hc_eq]
    field_simp [Real.pi_pos.ne']

/-- Exact double-integral expectation formula for the product
$Q(\sqrt{a Y})\,Q(\sqrt{b Y})$ under `ProbabilityTheory.expMeasure r` ($r > 0$, $a, b \ge 0$):
$$
  \int Q(\sqrt{a y})\,Q(\sqrt{b y})\,\mathrm{d}(\mathrm{expMeasure}\;r)(y)
    = \frac{1}{\pi^2} \int_0^{\pi / 2} \int_0^{\pi / 2}
      \left(1 + \frac{a / \sin^2 \theta_1 + b / \sin^2 \theta_2}{2 r}\right)^{-1}
      \mathrm{d}\theta_2\,\mathrm{d}\theta_1.
$$ -/
theorem integral_gaussianQ_sqrt_mul_expMeasure {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ∫ y, gaussianQ (Real.sqrt (a * y)) * gaussianQ (Real.sqrt (b * y)) ∂expMeasure r =
      (Real.pi ^ 2)⁻¹ * ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
        (1 + (a / Real.sin θ₁ ^ 2 + b / Real.sin θ₂ ^ 2) / (2 * r))⁻¹ := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let K : ℝ → ℝ → ℝ → ℝ := fun θ₁ θ₂ y ↦
    Real.exp (-(a / (2 * Real.sin θ₁ ^ 2) + b / (2 * Real.sin θ₂ ^ 2)) * y)
  have hae : (fun y : ℝ ↦ gaussianQ (Real.sqrt (a * y)) * gaussianQ (Real.sqrt (b * y)))
      =ᵐ[expMeasure r]
      fun y : ℝ ↦ (Real.pi ^ 2)⁻¹ * ∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
        ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), K θ₁ θ₂ y := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with y hy
    rw [gaussianQ_eq_craigIntegral (Real.sqrt_nonneg (a * y)),
      gaussianQ_eq_craigIntegral (Real.sqrt_nonneg (b * y))]
    set I₁ : ℝ := ∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-Real.sqrt (a * y) ^ 2 / (2 * Real.sin θ₁ ^ 2))
    set I₂ : ℝ := ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-Real.sqrt (b * y) ^ 2 / (2 * Real.sin θ₂ ^ 2))
    rw [show Real.pi⁻¹ * I₁ * (Real.pi⁻¹ * I₂) = (Real.pi ^ 2)⁻¹ * (I₁ * I₂) by ring]
    congr 1
    dsimp only [I₁, I₂]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
    dsimp only [K]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Real.exp_add]
    congr 1
    ring
  rw [integral_congr_ae hae, integral_const_mul]
  congr 1
  set ν : Measure ℝ := volume.restrict (uIoc 0 (Real.pi / 2))
  have hν_fin : IsFiniteMeasure ν := by
    dsimp only [ν]
    rw [uIoc_of_le hpi2]
    infer_instance
  let g : ℝ → ℝ → ℝ := fun θ₁ y ↦ ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), K θ₁ θ₂ y
  have hg_int : Integrable (Function.uncurry g) (ν.prod (expMeasure r)) := by
    refine (integrable_const (Real.pi / 2)).mono' ?_ ?_
    · have hmeasK : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ K q.1.1 q.2 q.1.2) := by
        refine Measurable.stronglyMeasurable ?_
        dsimp only [K]
        fun_prop
      have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ θ₂, K p.1 θ₂ p.2 ∂ν) :=
        hmeasK.integral_prod_right'
      refine hsm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry, g, ν]
      rw [uIoc_of_le hpi2, ← intervalIntegral.integral_of_le hpi2]
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (TauCeti.Probability.ae_pos_expMeasure r)] with p hp
      dsimp only [Function.uncurry, g]
      have hK_int : IntervalIntegrable (fun θ₂ ↦ K p.1 θ₂ p.2) volume 0 (Real.pi / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2]
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono' ?_ ?_
        · refine Measurable.aestronglyMeasurable ?_
          dsimp only [K]
          fun_prop
        · refine Filter.Eventually.of_forall fun θ₂ ↦ ?_
          dsimp only [K]
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          have hs : 0 ≤ a / (2 * Real.sin p.1 ^ 2) + b / (2 * Real.sin θ₂ ^ 2) := by positivity
          nlinarith
      have hnn : 0 ≤ ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), K p.1 θ₂ p.2 :=
        intervalIntegral.integral_nonneg hpi2 fun θ₂ _ ↦ (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      have hle : (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), K p.1 θ₂ p.2) ≤
          ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hpi2 hK_int intervalIntegrable_const fun θ₂ _ ↦ ?_
        dsimp only [K]
        rw [Real.exp_le_one_iff]
        have hs : 0 ≤ a / (2 * Real.sin p.1 ^ 2) + b / (2 * Real.sin θ₂ ^ 2) := by positivity
        nlinarith
      simpa using hle
  rw [← intervalIntegral_integral_swap hg_int]
  refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
  dsimp only [g]
  have hh_int : Integrable (Function.uncurry (fun θ₂ y ↦ K θ₁ θ₂ y))
      (ν.prod (expMeasure r)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      dsimp only [Function.uncurry, K]
      fun_prop
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (TauCeti.Probability.ae_pos_expMeasure r)] with p hp
      dsimp only [Function.uncurry, K]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hs : 0 ≤ a / (2 * Real.sin θ₁ ^ 2) + b / (2 * Real.sin p.1 ^ 2) := by positivity
      nlinarith
  rw [← intervalIntegral_integral_swap hh_int]
  refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
  dsimp only [K]
  set s : ℝ := a / (2 * Real.sin θ₁ ^ 2) + b / (2 * Real.sin θ₂ ^ 2)
  have hs_nonneg : 0 ≤ s := by positivity
  rw [mgf_neg_expMeasure hr hs_nonneg]
  have hrs_ne : r + s ≠ 0 := by linarith
  have hs_div : s / r = (a / Real.sin θ₁ ^ 2 + b / Real.sin θ₂ ^ 2) / (2 * r) := by
    dsimp only [s]
    rw [div_mul_eq_div_div_swap a 2, div_mul_eq_div_div_swap b 2]
    field_simp [hr.ne']
  rw [← hs_div, show 1 + s / r = (r + s) / r by field_simp [hr.ne'], inv_div]

/-! ### Derivatives, integrability, and exponential expectations for $Q(\sqrt{2 c \gamma})$ -/

private lemma integral_gaussianQ_sqrt_two_mul_expMeasure_aux {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r =
      (1 - Real.sqrt (c / (r + c))) / 2 := by
  have h1 := integral_gaussianQ_sqrt_expMeasure hr (mul_nonneg zero_le_two hc)
  have hfrac : 2 * c / (2 * r + 2 * c) = c / (r + c) := by
    have hrc : r + c ≠ 0 := by linarith
    field_simp [hrc]
  simpa only [mul_assoc, hfrac] using h1

/-- Derivative of the composite Gaussian tail function $\gamma \mapsto Q(\sqrt{2 c \gamma})$ at
every $\gamma > 0$ when $c > 0$. -/
theorem hasDerivAt_gaussianQ_sqrt_mul {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    HasDerivAt (fun x : ℝ ↦ gaussianQ (Real.sqrt (2 * c * x)))
      (-(Real.sqrt c / (2 * Real.sqrt (Real.pi * γ))) * Real.exp (-(c * γ))) γ := by
  have harg : 0 < 2 * c * γ := by positivity
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * c * x))
      ((2 * c) / (2 * Real.sqrt (2 * c * γ))) γ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * c * x) (2 * c) γ := by
      simpa using (hasDerivAt_id γ).const_mul (2 * c)
    exact hlin.sqrt harg.ne'
  have hcomp : HasDerivAt (fun x : ℝ ↦ gaussianQ (Real.sqrt (2 * c * x)))
      ((-gaussianPDFReal 0 1 (Real.sqrt (2 * c * γ))) *
        ((2 * c) / (2 * Real.sqrt (2 * c * γ)))) γ :=
    (hasDerivAt_gaussianQ (Real.sqrt (2 * c * γ))).comp γ hsqrt
  refine hcomp.congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sq_sqrt harg.le]
  have hsqrt_split : Real.sqrt (2 * c * γ) =
      Real.sqrt 2 * Real.sqrt c * Real.sqrt γ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hsqrt_pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have hsqrt_piγ : Real.sqrt (Real.pi * γ) = Real.sqrt Real.pi * Real.sqrt γ :=
    Real.sqrt_mul Real.pi_pos.le γ
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsγ : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hsπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  rw [show -((2 * c * γ) / 2) = -(c * γ) by ring, hsqrt_split, hsqrt_pi, hsqrt_piγ]
  field_simp [hs2, hsc, hsγ, hsπ]
  rw [hs2_sq, hsc_sq]
  ring

/-- Explicit elementary antiderivative identity for
$\gamma \mapsto e^{-r \gamma} Q(\sqrt{2 c \gamma})$ on $(0, \infty)$ for every rate $r > 0$
and scale $c \ge 0$. -/
theorem hasDerivAt_exp_neg_mul_gaussianQ_sqrt_antideriv {r c γ : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hγ : 0 < γ) :
    HasDerivAt
      (fun x : ℝ ↦
        -(r⁻¹) * Real.exp (-(r * x)) * gaussianQ (Real.sqrt (2 * c * x)) +
          r⁻¹ * Real.sqrt (c / (r + c)) * gaussianQ (Real.sqrt (2 * (r + c) * x)))
      (Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ))) γ := by
  have hexp : HasDerivAt (fun x : ℝ ↦ -(r⁻¹) * Real.exp (-(r * x)))
      (Real.exp (-(r * γ))) γ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(r * x))) (-r * Real.exp (-(r * γ))) γ := by
      have hneg : HasDerivAt (fun x : ℝ ↦ -(r * x)) (-r) γ := by
        simpa [neg_mul, id_eq] using (hasDerivAt_id γ).const_mul (-r)
      exact hneg.exp.congr_deriv (by ring)
    refine (h1.const_mul (-(r⁻¹))).congr_deriv ?_
    have hr0 : r ≠ 0 := hr.ne'
    field_simp [hr0]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · refine (hexp.mul_const (1 / 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
    · simp [gaussianQ_zero]
    · simp
  · have hrc : 0 < r + c := by linarith
    have hq1 := hasDerivAt_gaussianQ_sqrt_mul hc_pos hγ
    have hterm1 := hexp.mul hq1
    have hq2 := hasDerivAt_gaussianQ_sqrt_mul hrc hγ
    have hterm2 := hq2.const_mul (r⁻¹ * Real.sqrt (c / (r + c)))
    refine (hterm1.add hterm2).congr_deriv ?_
    have hsqrt_prod : Real.sqrt (c / (r + c)) * Real.sqrt (r + c) = Real.sqrt c := by
      rw [Real.sqrt_div hc_pos.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hrc).ne']
    have hexp_add : Real.exp (-(r * γ)) * Real.exp (-(c * γ)) = Real.exp (-((r + c) * γ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hcancel :
        -(r⁻¹) * Real.exp (-(r * γ)) *
            (-(Real.sqrt c / (2 * Real.sqrt (Real.pi * γ))) * Real.exp (-(c * γ))) +
          r⁻¹ * Real.sqrt (c / (r + c)) *
            (-(Real.sqrt (r + c) / (2 * Real.sqrt (Real.pi * γ))) *
              Real.exp (-((r + c) * γ))) = 0 := by
      calc
        -(r⁻¹) * Real.exp (-(r * γ)) *
              (-(Real.sqrt c / (2 * Real.sqrt (Real.pi * γ))) * Real.exp (-(c * γ))) +
            r⁻¹ * Real.sqrt (c / (r + c)) *
              (-(Real.sqrt (r + c) / (2 * Real.sqrt (Real.pi * γ))) *
                Real.exp (-((r + c) * γ)))
            = r⁻¹ * (Real.exp (-(r * γ)) * Real.exp (-(c * γ))) *
                (Real.sqrt c / (2 * Real.sqrt (Real.pi * γ))) -
              r⁻¹ * Real.exp (-((r + c) * γ)) *
                ((Real.sqrt (c / (r + c)) * Real.sqrt (r + c)) /
                  (2 * Real.sqrt (Real.pi * γ))) := by ring
        _ = 0 := by rw [hexp_add, hsqrt_prod]; ring
    linarith

/-- The composite Gaussian tail function $\gamma \mapsto Q(\sqrt{2 c \gamma})$ is integrable under
`expMeasure r` for every $r > 0$ and $c \ge 0$. -/
theorem integrable_gaussianQ_sqrt_expMeasure {r c : ℝ} (hr : 0 < r) (_hc : 0 ≤ c) :
    Integrable (fun γ ↦ gaussianQ (Real.sqrt (2 * c * γ))) (expMeasure r) := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hcont : Continuous (fun γ : ℝ ↦ gaussianQ (Real.sqrt (2 * c * γ))) := by fun_prop
  refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards with γ
  rw [Real.norm_of_nonneg (gaussianQ_nonneg _)]
  exact (gaussianQ_lt_one _).le

/-- The Rayleigh-fading Gaussian-tail integrand
$\gamma \mapsto r e^{-r \gamma} Q(\sqrt{2 c \gamma})$ is Lebesgue integrable on $(0, \infty)$ for
every $r > 0$ and $c \ge 0$. -/
theorem integrableOn_exp_mul_gaussianQ_sqrt {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    IntegrableOn (fun γ ↦ r * Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ)))
      (Set.Ioi 0) := by
  have hint := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr _).mp
    (integrable_gaussianQ_sqrt_expMeasure hr hc)
  have hfun : (fun x ↦ (r * Real.exp (-(r * x))) • gaussianQ (Real.sqrt (2 * c * x))) =
      fun γ ↦ r * Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ)) := by
    funext γ
    simp [smul_eq_mul]
  rwa [← hfun]

/-- Closed-form improper integral of $\gamma \mapsto r e^{-r \gamma} Q(\sqrt{2 c \gamma})$ over
$(0, \infty)$ for $r > 0$ and $c \ge 0$. -/
theorem integral_Ioi_exp_mul_gaussianQ_sqrt {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ γ in Set.Ioi (0 : ℝ), r * Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ)) =
      (1 - Real.sqrt (c / (r + c))) / 2 := by
  have hfun : (fun x ↦ (r * Real.exp (-(r * x))) • gaussianQ (Real.sqrt (2 * c * x))) =
      fun γ ↦ r * Real.exp (-(r * γ)) * gaussianQ (Real.sqrt (2 * c * γ)) := by
    funext γ
    simp [smul_eq_mul]
  rw [← hfun, ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  exact integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr hc

/-- Mean-parametrized form of the exponential Gaussian-tail expectation: for mean
$\sigma^2 > 0$ ($r = \sigma^{-2}$) and $c \ge 0$, the expectation equals
$\frac{1}{2}(1 - \sqrt{c \sigma^2 / (1 + c \sigma^2)})$. -/
theorem integral_gaussianQ_sqrt_expMeasure_inv {σSq c : ℝ} (hσ : 0 < σSq) (hc : 0 ≤ c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σSq⁻¹ =
      (1 - Real.sqrt (c * σSq / (1 + c * σSq))) / 2 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure_aux (inv_pos.mpr hσ) hc]
  have hσ0 : σSq ≠ 0 := hσ.ne'
  have hfrac : c / (σSq⁻¹ + c) = c * σSq / (1 + c * σSq) := by
    field_simp [hσ0]
  rw [hfrac]

/-- A random variable $\Gamma$ with law `expMeasure r` ($r > 0$) composes with
$\gamma \mapsto Q(\sqrt{2 c \gamma})$ ($c \ge 0$) to an integrable random variable. -/
theorem HasLaw.integrable_gaussianQ_sqrt_expMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Γ : Ω → ℝ} {r c : ℝ} (hΓ : HasLaw Γ (expMeasure r) P)
    (hr : 0 < r) (hc : 0 ≤ c) :
    Integrable (fun ω ↦ gaussianQ (Real.sqrt (2 * c * Γ ω))) P :=
  hΓ.integrable_fun_comp (_root_.ProbabilityTheory.integrable_gaussianQ_sqrt_expMeasure hr hc)

/-- Closed-form expectation of $\omega \mapsto Q(\sqrt{2 c \Gamma(\omega)})$ for any random
variable $\Gamma$ having exponential law `expMeasure r` ($r > 0$, $c \ge 0$). -/
theorem HasLaw.integral_gaussianQ_sqrt_expMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Γ : Ω → ℝ} {r c : ℝ} (hΓ : HasLaw Γ (expMeasure r) P)
    (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ ω, gaussianQ (Real.sqrt (2 * c * Γ ω)) ∂P = (1 - Real.sqrt (c / (r + c))) / 2 := by
  have hcont : Continuous (fun γ : ℝ ↦ gaussianQ (Real.sqrt (2 * c * γ))) := by fun_prop
  calc
    ∫ ω, gaussianQ (Real.sqrt (2 * c * Γ ω)) ∂P
        = ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r := by
      simpa [Function.comp_def] using hΓ.integral_comp hcont.aestronglyMeasurable
    _ = (1 - Real.sqrt (c / (r + c))) / 2 :=
      integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr hc

/-- Mean-parametrized `HasLaw` form: if $\Gamma$ has law `expMeasure σSq⁻¹` with $\sigma^2 > 0$,
then $\mathbb{E}[Q(\sqrt{2 c \Gamma})] = \frac{1}{2}(1 - \sqrt{c \sigma^2 / (1 + c \sigma^2)})$.
-/
theorem HasLaw.integral_gaussianQ_sqrt_expMeasure_inv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Γ : Ω → ℝ} {σSq c : ℝ} (hΓ : HasLaw Γ (expMeasure σSq⁻¹) P)
    (hσ : 0 < σSq) (hc : 0 ≤ c) :
    ∫ ω, gaussianQ (Real.sqrt (2 * c * Γ ω)) ∂P =
      (1 - Real.sqrt (c * σSq / (1 + c * σSq))) / 2 := by
  rw [hΓ.integral_gaussianQ_sqrt_expMeasure (inv_pos.mpr hσ) hc]
  have hσ0 : σSq ≠ 0 := hσ.ne'
  have hfrac : c / (σSq⁻¹ + c) = c * σSq / (1 + c * σSq) := by
    field_simp [hσ0]
  rw [hfrac]

/-! ### Finite linear combinations, bounds, monotonicity, and limits -/

/-- Closed-form exponential expectation of a finite weighted sum of scaled Gaussian tail functions
$\gamma \mapsto \sum_{q \in s} w_q\,Q(\sqrt{2 c_q \gamma})$ under `expMeasure r`. -/
theorem integral_sum_gaussianQ_sqrt_expMeasure {ι : Type*} (s : Finset ι) (w c : ι → ℝ)
    {r : ℝ} (hr : 0 < r) (hc : ∀ q ∈ s, 0 ≤ c q) :
    ∫ γ, (∑ q ∈ s, w q * gaussianQ (Real.sqrt (2 * c q * γ))) ∂expMeasure r =
      ∑ q ∈ s, w q * ((1 - Real.sqrt (c q / (r + c q))) / 2) := by
  have hint : ∀ q ∈ s, Integrable (fun γ ↦ w q * gaussianQ (Real.sqrt (2 * c q * γ)))
      (expMeasure r) :=
    fun q hq ↦ (integrable_gaussianQ_sqrt_expMeasure hr (hc q hq)).const_mul (w q)
  rw [MeasureTheory.integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [MeasureTheory.integral_const_mul,
    integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr (hc q hq)]

/-- `HasLaw` counterpart of `ProbabilityTheory.integral_sum_gaussianQ_sqrt_expMeasure`. -/
theorem HasLaw.integral_sum_gaussianQ_sqrt_expMeasure {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Γ : Ω → ℝ} {r : ℝ} (s : Finset ι) (w c : ι → ℝ)
    (hΓ : HasLaw Γ (expMeasure r) P) (hr : 0 < r) (hc : ∀ q ∈ s, 0 ≤ c q) :
    ∫ ω, (∑ q ∈ s, w q * gaussianQ (Real.sqrt (2 * c q * Γ ω))) ∂P =
      ∑ q ∈ s, w q * ((1 - Real.sqrt (c q / (r + c q))) / 2) := by
  have hint : ∀ q ∈ s, Integrable (fun ω ↦ w q * gaussianQ (Real.sqrt (2 * c q * Γ ω))) P :=
    fun q hq ↦ (hΓ.integrable_gaussianQ_sqrt_expMeasure hr (hc q hq)).const_mul (w q)
  rw [MeasureTheory.integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [MeasureTheory.integral_const_mul, hΓ.integral_gaussianQ_sqrt_expMeasure hr (hc q hq)]

/-- Boundary case $c = 0$: the exponential expectation equals $1 / 2$ for every rate $r > 0$. -/
theorem integral_gaussianQ_sqrt_expMeasure_zero_scale {r : ℝ} (hr : 0 < r) :
    ∫ γ, gaussianQ (Real.sqrt (2 * 0 * γ)) ∂expMeasure r = 1 / 2 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr le_rfl]
  simp

/-- Positivity of the Rayleigh-fading Gaussian-tail expectation for every $r > 0$ and $c \ge 0$. -/
theorem integral_gaussianQ_sqrt_expMeasure_pos {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    0 < ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr hc]
  have hlt : c / (r + c) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsqrt_lt : Real.sqrt (c / (r + c)) < 1 := by
    simpa using Real.sqrt_lt_sqrt (div_nonneg hc (by linarith)) hlt
  linarith

/-- Non-strict upper bound $1 / 2$ for the exponential expectation when $r > 0$ and $c \ge 0$. -/
theorem integral_gaussianQ_sqrt_expMeasure_le_half {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r ≤ 1 / 2 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr hc]
  linarith [Real.sqrt_nonneg (c / (r + c))]

/-- Strict upper bound $< 1 / 2$ for the exponential expectation when $r > 0$ and $c > 0$. -/
theorem integral_gaussianQ_sqrt_expMeasure_lt_half {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r < 1 / 2 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr hc.le]
  have hpos : 0 < Real.sqrt (c / (r + c)) := Real.sqrt_pos.mpr (div_pos hc (by linarith))
  linarith

/-- Increasing the exponential rate $r$ (equivalently, decreasing the mean SNR) increases the
Rayleigh-fading Gaussian-tail expectation. -/
theorem integral_gaussianQ_sqrt_expMeasure_mono_rate {r₁ r₂ c : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hc : 0 ≤ c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r₁ ≤
      ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r₂ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr₁ hc,
    integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr₂ hc]
  have hdiv : c / (r₂ + c) ≤ c / (r₁ + c) :=
    div_le_div_of_nonneg_left hc (by linarith) (by linarith)
  have hsqrt : Real.sqrt (c / (r₂ + c)) ≤ Real.sqrt (c / (r₁ + c)) :=
    Real.sqrt_le_sqrt hdiv
  linarith

/-- Strict rate monotonicity when $c > 0$ and $r_1 < r_2$. -/
theorem integral_gaussianQ_sqrt_expMeasure_strictMono_rate {r₁ r₂ c : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hc : 0 < c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r₁ <
      ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr₁ hc.le,
    integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr₂ hc.le]
  have hdiv : c / (r₂ + c) < c / (r₁ + c) :=
    div_lt_div_of_pos_left hc (by linarith) (by linarith)
  have hsqrt : Real.sqrt (c / (r₂ + c)) < Real.sqrt (c / (r₁ + c)) :=
    Real.sqrt_lt_sqrt (div_nonneg hc.le (by linarith)) hdiv
  linarith

/-- Mean-parametrized antitonicity: increasing the mean $\sigma^2 > 0$ decreases the
Rayleigh-fading Gaussian-tail expectation. -/
theorem integral_gaussianQ_sqrt_expMeasure_inv_anti {σ₁ σ₂ c : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) (hc : 0 ≤ c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σ₂⁻¹ ≤
      ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σ₁⁻¹ :=
  integral_gaussianQ_sqrt_expMeasure_mono_rate (inv_pos.mpr (lt_of_lt_of_le hσ₁ hσ))
    (inv_anti₀ hσ₁ hσ) hc

/-- Strict mean-parametrized antitonicity when $c > 0$ and $0 < \sigma_1 < \sigma_2$. -/
theorem integral_gaussianQ_sqrt_expMeasure_inv_strictAnti {σ₁ σ₂ c : ℝ}
    (hσ₁ : 0 < σ₁) (hσ : σ₁ < σ₂) (hc : 0 < c) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σ₂⁻¹ <
      ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σ₁⁻¹ :=
  integral_gaussianQ_sqrt_expMeasure_strictMono_rate (inv_pos.mpr (hσ₁.trans hσ))
    (inv_strictAnti₀ hσ₁ hσ) hc

/-- Increasing the scale $c \ge 0$ decreases the Rayleigh-fading Gaussian-tail expectation. -/
theorem integral_gaussianQ_sqrt_expMeasure_anti_scale {r c₁ c₂ : ℝ}
    (hr : 0 < r) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c₂ * γ)) ∂expMeasure r ≤
      ∫ γ, gaussianQ (Real.sqrt (2 * c₁ * γ)) ∂expMeasure r := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr hc₁,
    integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr hc₂]
  have hdiv : c₁ / (r + c₁) ≤ c₂ / (r + c₂) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsqrt : Real.sqrt (c₁ / (r + c₁)) ≤ Real.sqrt (c₂ / (r + c₂)) :=
    Real.sqrt_le_sqrt hdiv
  linarith

/-- Strict scale antitonicity when $r > 0$ and $0 \le c_1 < c_2$. -/
theorem integral_gaussianQ_sqrt_expMeasure_strictAnti_scale {r c₁ c₂ : ℝ}
    (hr : 0 < r) (hc₁ : 0 ≤ c₁) (hc : c₁ < c₂) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c₂ * γ)) ∂expMeasure r <
      ∫ γ, gaussianQ (Real.sqrt (2 * c₁ * γ)) ∂expMeasure r := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc.le
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr hc₁,
    integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr hc₂]
  have hdiv : c₁ / (r + c₁) < c₂ / (r + c₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsqrt : Real.sqrt (c₁ / (r + c₁)) < Real.sqrt (c₂ / (r + c₂)) :=
    Real.sqrt_lt_sqrt (div_nonneg hc₁ (by linarith)) hdiv
  linarith

/-- High-SNR asymptotic limit: for $c > 0$, as $r \to 0^+$, the exponential expectation of
$Q(\sqrt{2 c \gamma})$ vanishes. -/
theorem tendsto_integral_gaussianQ_sqrt_expMeasure_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r ↦ ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hclosed : Tendsto (fun r : ℝ ↦ (1 - Real.sqrt (c / (r + c))) / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hadd : Tendsto (fun r : ℝ ↦ r + c) (𝓝[>] (0 : ℝ)) (𝓝 (0 + c)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add tendsto_const_nhds
    rw [zero_add] at hadd
    have hdiv : Tendsto (fun r : ℝ ↦ c / (r + c)) (𝓝[>] (0 : ℝ)) (𝓝 (c / c)) :=
      tendsto_const_nhds.div hadd hc.ne'
    rw [div_self hc.ne'] at hdiv
    have hsqrt : Tendsto (fun r : ℝ ↦ Real.sqrt (c / (r + c))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hdiv
    have hlim : Tendsto (fun r : ℝ ↦ (1 - Real.sqrt (c / (r + c))) / 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 - 1) / 2)) :=
      (tendsto_const_nhds.sub hsqrt).div_const 2
    simpa using hlim
  refine hclosed.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (integral_gaussianQ_sqrt_two_mul_expMeasure_aux hr hc.le).symm

/-- Mean-parametrized high-SNR asymptotic limit: for $c > 0$, as $\sigma^2 \to +\infty$, the
exponential expectation under `expMeasure σSq⁻¹` tends to $0$. -/
theorem tendsto_integral_gaussianQ_sqrt_expMeasure_inv_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σSq : ℝ ↦ ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure σSq⁻¹)
      atTop (𝓝 0) :=
  (tendsto_integral_gaussianQ_sqrt_expMeasure_nhdsGT_zero hc).comp tendsto_inv_atTop_nhdsGT_zero

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity evaluation at unit rate and unit scale ($r = 1$, $c = 1$). -/
theorem integral_gaussianQ_sqrt_expMeasure_one_one :
    ∫ γ, gaussianQ (Real.sqrt (2 * 1 * γ)) ∂expMeasure 1 = (1 - Real.sqrt (1 / 2)) / 2 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure_aux one_pos zero_le_one]
  norm_num

/-- Exact rational evaluation at $r = 3$, $c = 1$, giving $1 / 4$. -/
theorem integral_gaussianQ_sqrt_expMeasure_three_one :
    ∫ γ, gaussianQ (Real.sqrt (2 * 1 * γ)) ∂expMeasure 3 = 1 / 4 := by
  rw [integral_gaussianQ_sqrt_two_mul_expMeasure_aux (by norm_num) zero_le_one]
  have hsq : Real.sqrt ((1 : ℝ) / (3 + 1)) = 1 / 2 := by
    rw [show (1 : ℝ) / (3 + 1) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

/-- Boundary sharpness at nonpositive rate $r \le 0$: `expMeasure r = 0`, so the integral
vanishes identically. -/
theorem integral_gaussianQ_sqrt_expMeasure_nonpos {r : ℝ} (hr : r ≤ 0) (c : ℝ) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r = 0 := by
  rw [expMeasure_of_nonpos hr, integral_zero_measure]

/-- Separation witness showing that the boundary limit $1 / 2$ at $c = 0$ fails when $r \le 0$. -/
theorem integral_gaussianQ_sqrt_expMeasure_nonpos_ne_half {r : ℝ} (hr : r ≤ 0) (c : ℝ) :
    ∫ γ, gaussianQ (Real.sqrt (2 * c * γ)) ∂expMeasure r ≠ 1 / 2 := by
  rw [integral_gaussianQ_sqrt_expMeasure_nonpos hr c]
  norm_num

end ProbabilityTheory

end
