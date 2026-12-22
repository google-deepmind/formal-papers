module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.Probability.Distributions.Gamma

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Differential Entropy of the Gamma Distribution and Trigamma Information Bounds

This module establishes the logarithmic Euler Gamma integrals on `(0, ∞)`, the logarithmic moment
`∫ log x d(gammaMeasure a r) = ψ(a) - log r` of `ProbabilityTheory.gammaMeasure`, the closed-form
Lebesgue differential entropy `diffEntropy (gammaMeasure a r)` together with its exact rate-entropy
inversion `gammaRateOfEntropy`, and sharp rational trigamma bounds and endpoint asymptotics derived
from the Laplace representation of `Real.polygamma 1` and Binet's kernel `Real.binetKernel`.

## Main declarations

- `Real.integrableOn_rpow_mul_log_mul_exp_neg_Ioi`, `Real.integral_rpow_mul_log_mul_exp_neg_Ioi`,
  `Real.integrableOn_log_mul_rpow_mul_exp_neg_mul_Ioi`,
  `Real.integral_log_mul_rpow_mul_exp_neg_mul_Ioi`: unscaled and scaled logarithmic Euler Gamma
  integrals on `(0, ∞)`.
- `ProbabilityTheory.integrable_log_gammaMeasure`, `ProbabilityTheory.integral_log_gammaMeasure`:
  integrability and closed-form expectation of `Real.log` under `gammaMeasure a r`.
- `InformationTheory.gammaDiffEntropyReal`, `InformationTheory.gammaRateOfEntropy`,
  `InformationTheory.integrable_gammaPDFReal_mul_log`,
  `InformationTheory.integral_neg_log_gammaPDFReal_gammaMeasure`,
  `InformationTheory.diffEntropy_gammaMeasure`,
  `InformationTheory.toReal_diffEntropy_gammaMeasure`,
  `InformationTheory.diffEntropy_gammaMeasure_gammaRateOfEntropy`: closed-form differential entropy
  and rate inversion for the Gamma family.
- `Real.inv_add_inv_two_mul_sq_lt_polygamma_one`,
  `Real.polygamma_one_lt_inv_add_inv_two_mul_sq_add_inv_six_mul_cube`,
  `Real.inv_two_mul_lt_mul_polygamma_one_sub_one`,
  `Real.mul_polygamma_one_sub_one_lt_inv_two_mul_add_inv_six_mul_sq`,
  `Real.mul_polygamma_one_sub_one_pos`, `Real.one_lt_mul_polygamma_one`,
  `Real.gamma_entropy_asymp_var_pos`, `Real.tendsto_sq_mul_polygamma_one_nhdsGT_zero`,
  `Real.tendsto_mul_mul_polygamma_one_sub_one_nhdsGT_zero`,
  `Real.tendsto_mul_polygamma_one_atTop`, `Real.tendsto_mul_mul_polygamma_one_sub_one_atTop`:
  two-sided rational trigamma bounds, Fisher-information and asymptotic entropy-variance positivity,
  and endpoint limits at `0⁺` and `+∞`.

## References

* Eduardo Ramos, Osafu A. Egbon, Pedro L. Ramos, Francisco A. Rodrigues, Francisco Louzada,
  *Objective Bayesian Analysis for the Differential Entropy of the Gamma Distribution*,
  arXiv:2012.14081 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Euler logarithmic Gamma integrals -/

namespace Real

private lemma abs_log_le_two_div_mul_rpow_add_self {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    |Real.log t| ≤ 2 / a * t ^ (-a / 2) + t := by
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [abs_of_nonneg (Real.log_nonneg ht1)]
    have hlog : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht).trans (by linarith)
    linarith [show 0 ≤ 2 / a * t ^ (-a / 2) by positivity]
  · rw [abs_of_neg (Real.log_neg ht ht1)]
    have hpow_pos : 0 < t ^ (-(a / 2)) := Real.rpow_pos_of_pos ht _
    have hlog_pow : -(a / 2) * Real.log t ≤ t ^ (-(a / 2)) := by
      have h := Real.log_le_sub_one_of_pos hpow_pos
      rw [Real.log_rpow ht] at h
      linarith
    have hdiv : -Real.log t ≤ 2 / a * t ^ (-a / 2) := by
      rw [show -a / 2 = -(a / 2) by ring,
        show -Real.log t = 2 / a * (-(a / 2) * Real.log t) by field_simp [ha.ne']]
      exact mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    linarith

/-- For `a > 0`, `t ↦ t ^ (a - 1) * (Real.log t * Real.exp (-t))` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_log_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (Real.log t * Real.exp (-t))) (Set.Ioi 0) := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ 2 / a * (t ^ (a / 2 - 1) * Real.exp (-t))) (Ioi 0) :=
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos ha) zero_lt_one).congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi).const_mul (2 / a)
  have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ (a + 1 - 1) * Real.exp (-t)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < a + 1)
      zero_lt_one).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  refine (hint1.add hint2).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
    abs_of_pos (Real.exp_pos _)]
  have hpow1 : t ^ (a - 1) * t ^ (-a / 2) = t ^ (a / 2 - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hpow2 : t ^ (a - 1) * t = t ^ (a + 1 - 1) := by
    rw [← Real.rpow_add_one ht.ne']; congr 1; ring
  calc
    t ^ (a - 1) * (|Real.log t| * Real.exp (-t))
      ≤ t ^ (a - 1) * ((2 / a * t ^ (-a / 2) + t) * Real.exp (-t)) := by
        gcongr
        exact abs_log_le_two_div_mul_rpow_add_self ha ht
    _ = 2 / a * (t ^ (a - 1) * t ^ (-a / 2)) * Real.exp (-t) +
          (t ^ (a - 1) * t) * Real.exp (-t) := by ring
    _ = 2 / a * (t ^ (a / 2 - 1) * Real.exp (-t)) + t ^ (a + 1 - 1) * Real.exp (-t) := by
        rw [hpow1, hpow2, mul_assoc]

/-- **Logarithmic Euler Gamma integral**: for `a > 0`,
`∫_{t > 0} t ^ (a - 1) * (log t * exp (-t)) dt = Γ(a) * ψ(a)`. -/
theorem integral_rpow_mul_log_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * (Real.log t * Real.exp (-t))) =
      Real.Gamma a * Real.digamma a := by
  have hd := (Real.hasDerivAt_Gamma_of_pos ha).deriv
  rw [← hd, Real.digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos ha).ne']

private lemma scaled_log_gamma_kernel_eq {a b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    b ^ (1 - a) *
        ((b * s) ^ (a - 1) * (Real.log (b * s) * Real.exp (-(b * s))) -
          Real.log b * ((b * s) ^ (a - 1) * Real.exp (-(b * s)))) =
      Real.log s * s ^ (a - 1) * Real.exp (-(b * s)) := by
  have hlog : Real.log (b * s) - Real.log b = Real.log s := by
    rw [Real.log_mul hb.ne' hs.ne']; ring
  have hpow : b ^ (1 - a) * (b * s) ^ (a - 1) = s ^ (a - 1) := by
    rw [Real.mul_rpow hb.le hs.le, ← mul_assoc, ← Real.rpow_add hb,
      show 1 - a + (a - 1) = 0 by ring, Real.rpow_zero, one_mul]
  calc
    b ^ (1 - a) *
        ((b * s) ^ (a - 1) * (Real.log (b * s) * Real.exp (-(b * s))) -
          Real.log b * ((b * s) ^ (a - 1) * Real.exp (-(b * s))))
      = (b ^ (1 - a) * (b * s) ^ (a - 1)) * (Real.log (b * s) - Real.log b) *
          Real.exp (-(b * s)) := by ring
    _ = Real.log s * s ^ (a - 1) * Real.exp (-(b * s)) := by
        rw [hpow, hlog, mul_comm (s ^ (a - 1))]

/-- For `a > 0` and `b > 0`, `s ↦ Real.log s * s ^ (a - 1) * Real.exp (-(b * s))` is integrable on
`(0, ∞)`. -/
theorem integrableOn_log_mul_rpow_mul_exp_neg_mul_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ ↦ Real.log s * s ^ (a - 1) * Real.exp (-(b * s))) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ b ^ (1 - a) *
    (t ^ (a - 1) * (Real.log t * Real.exp (-t)) - Real.log b * (t ^ (a - 1) * Real.exp (-t)))
  have hg_int : IntegrableOn g (Ioi (b * 0)) := by
    rw [mul_zero]
    have h0 : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha zero_lt_one).congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi
    exact ((integrableOn_rpow_mul_log_mul_exp_neg_Ioi ha).sub
      (h0.const_mul (Real.log b))).const_mul (b ^ (1 - a))
  exact ((integrableOn_Ioi_comp_mul_left_iff g 0 hb).mpr hg_int).congr_fun
    (fun s (hs : 0 < s) ↦ scaled_log_gamma_kernel_eq hb hs) measurableSet_Ioi

/-- **Scaled logarithmic Euler Gamma integral**: for `a > 0` and `b > 0`,
`∫_{s > 0} log s * s ^ (a - 1) * exp (-(b * s)) ds = Γ(a) / b ^ a * (ψ(a) - log b)`. -/
theorem integral_log_mul_rpow_mul_exp_neg_mul_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s in Set.Ioi (0 : ℝ), Real.log s * s ^ (a - 1) * Real.exp (-(b * s))) =
      Real.Gamma a / b ^ a * (Real.digamma a - Real.log b) := by
  let g : ℝ → ℝ := fun t ↦ b ^ (1 - a) *
    (t ^ (a - 1) * (Real.log t * Real.exp (-t)) - Real.log b * (t ^ (a - 1) * Real.exp (-t)))
  have hcongr : (∫ s in Ioi (0 : ℝ), Real.log s * s ^ (a - 1) * Real.exp (-(b * s))) =
      ∫ s in Ioi (0 : ℝ), g (b * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦
      (scaled_log_gamma_kernel_eq hb hs).symm
  have h0_int : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha zero_lt_one).congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi
  have h0_val : (∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t)) = Real.Gamma a := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha zero_lt_one
    simpa using h
  rw [hcongr, integral_comp_mul_left_Ioi g 0 hb, mul_zero, smul_eq_mul]
  dsimp only [g]
  rw [integral_const_mul,
    integral_sub (integrableOn_rpow_mul_log_mul_exp_neg_Ioi ha) (h0_int.const_mul (Real.log b)),
    integral_const_mul, integral_rpow_mul_log_mul_exp_neg_Ioi ha, h0_val]
  have hbpow : b⁻¹ * b ^ (1 - a) = (b ^ a)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hb, show -1 + (1 - a) = -a by ring,
      Real.rpow_neg hb.le]
  calc
    b⁻¹ * (b ^ (1 - a) * (Real.Gamma a * Real.digamma a - Real.log b * Real.Gamma a))
      = (b⁻¹ * b ^ (1 - a)) * (Real.Gamma a * (Real.digamma a - Real.log b)) := by ring
    _ = Real.Gamma a / b ^ a * (Real.digamma a - Real.log b) := by
        rw [hbpow, div_eq_mul_inv]; ring

end Real

/-! ### Logarithmic moment of `ProbabilityTheory.gammaMeasure` -/

namespace ProbabilityTheory

/-- Under `gammaMeasure a r` (`a > 0`, `r > 0`), `Real.log` is integrable. -/
theorem integrable_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable Real.log (gammaMeasure a r) := by
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hr]
  have hc : IntegrableOn
      (fun x : ℝ ↦ (r ^ a / Real.Gamma a) * (Real.log x * x ^ (a - 1) * Real.exp (-(r * x))))
      (Ioi 0) :=
    (Real.integrableOn_log_mul_rpow_mul_exp_neg_mul_Ioi ha hr).const_mul (r ^ a / Real.Gamma a)
  refine hc.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  ring

/-- **Logarithmic moment of the Gamma distribution**: for `a > 0` and `r > 0`,
`∫ x, log x ∂(gammaMeasure a r) = ψ(a) - log r`. -/
theorem integral_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, Real.log x ∂gammaMeasure a r) = Real.digamma a - Real.log r := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr]
  have hcongr : (∫ x in Ioi (0 : ℝ),
        (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) • Real.log x) =
      ∫ x in Ioi (0 : ℝ),
        (r ^ a / Real.Gamma a) * (Real.log x * x ^ (a - 1) * Real.exp (-(r * x))) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp only [smul_eq_mul]; ring
  rw [hcongr, integral_const_mul, Real.integral_log_mul_rpow_mul_exp_neg_mul_Ioi ha hr]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hr a).ne']

end ProbabilityTheory

/-! ### Differential entropy and rate inversion of `ProbabilityTheory.gammaMeasure` -/

namespace InformationTheory

/-- Closed-form real differential entropy formula `a - log r + log Γ(a) + (1 - a) ψ(a)` of the
Gamma distribution with shape `a` and rate `r`. -/
noncomputable def gammaDiffEntropyReal (a r : ℝ) : ℝ :=
  a - Real.log r + Real.log (Real.Gamma a) + (1 - a) * Real.digamma a

/-- Definitional unfolding of `InformationTheory.gammaDiffEntropyReal`. -/
theorem gammaDiffEntropyReal_def (a r : ℝ) :
    gammaDiffEntropyReal a r =
      a - Real.log r + Real.log (Real.Gamma a) + (1 - a) * Real.digamma a := rfl

/-- At unit shape `a = 1`, `gammaDiffEntropyReal 1 r = 1 - log r`. -/
@[simp, grind =]
theorem gammaDiffEntropyReal_one (r : ℝ) : gammaDiffEntropyReal 1 r = 1 - Real.log r := by
  simp [gammaDiffEntropyReal_def]

/-- Rate parameter `exp (w + log Γ(w) + (1 - w) ψ(w) - h)` achieving differential entropy `h` at
Gamma shape `w`. -/
noncomputable def gammaRateOfEntropy (w h : ℝ) : ℝ :=
  Real.exp (w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w - h)

/-- Definitional unfolding of `InformationTheory.gammaRateOfEntropy`. -/
theorem gammaRateOfEntropy_def (w h : ℝ) :
    gammaRateOfEntropy w h =
      Real.exp (w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w - h) := rfl

/-- For all `w, h : ℝ`, `gammaRateOfEntropy w h` is strictly positive. -/
theorem gammaRateOfEntropy_pos (w h : ℝ) : 0 < gammaRateOfEntropy w h :=
  Real.exp_pos _

private lemma gammaRateOfEntropy_eq_Gamma_mul_exp {w : ℝ} (hw : 0 < w) (h : ℝ) :
    gammaRateOfEntropy w h =
      Real.Gamma w * Real.exp (w + (1 - w) * Real.digamma w - h) := by
  rw [gammaRateOfEntropy_def,
    show w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w - h =
      Real.log (Real.Gamma w) + (w + (1 - w) * Real.digamma w - h) by ring,
    Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos hw)]

/-- Evaluating `gammaDiffEntropyReal w` at `gammaRateOfEntropy w h` (`w > 0`) recovers `h`. -/
@[simp, grind =]
theorem gammaDiffEntropyReal_gammaRateOfEntropy {w : ℝ} (hw : 0 < w) (h : ℝ) :
    gammaDiffEntropyReal w (gammaRateOfEntropy w h) = h := by
  rw [gammaDiffEntropyReal_def, gammaRateOfEntropy_eq_Gamma_mul_exp hw h,
    Real.log_mul (Real.Gamma_pos_of_pos hw).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Evaluating `gammaRateOfEntropy a` at `gammaDiffEntropyReal a r` (`a > 0`, `r > 0`) recovers
`r`. -/
@[simp, grind =]
theorem gammaRateOfEntropy_gammaDiffEntropyReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    gammaRateOfEntropy a (gammaDiffEntropyReal a r) = r := by
  rw [gammaRateOfEntropy_eq_Gamma_mul_exp ha, gammaDiffEntropyReal_def,
    show a + (1 - a) * Real.digamma a -
        (a - Real.log r + Real.log (Real.Gamma a) + (1 - a) * Real.digamma a) =
      Real.log r - Real.log (Real.Gamma a) by ring,
    Real.exp_sub, Real.exp_log hr, Real.exp_log (Real.Gamma_pos_of_pos ha),
    mul_div_cancel₀ _ (Real.Gamma_pos_of_pos ha).ne']

private lemma neg_log_gammaPDFReal_eq_of_pos {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    -Real.log (gammaPDFReal a r x) =
      (Real.log (Real.Gamma a) - a * Real.log r) + (1 - a) * Real.log x + r * x := by
  have hdiv : 0 < r ^ a / Real.Gamma a :=
    div_pos (Real.rpow_pos_of_pos hr a) (Real.Gamma_pos_of_pos ha)
  have hmul : 0 < r ^ a / Real.Gamma a * x ^ (a - 1) :=
    mul_pos hdiv (Real.rpow_pos_of_pos hx (a - 1))
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    Real.log_mul hmul.ne' (Real.exp_pos _).ne',
    Real.log_mul hdiv.ne' (Real.rpow_pos_of_pos hx (a - 1)).ne',
    Real.log_div (Real.rpow_pos_of_pos hr a).ne' (Real.Gamma_pos_of_pos ha).ne',
    Real.log_rpow hr, Real.log_rpow hx, Real.log_exp]
  ring

private lemma integrable_neg_log_gammaPDFReal_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ -Real.log (gammaPDFReal a r x)) (gammaMeasure a r) := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure a r) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
  have hsum : Integrable
      (fun x : ℝ ↦ (Real.log (Real.Gamma a) - a * Real.log r) + (1 - a) * Real.log x + r * x)
      (gammaMeasure a r) :=
    ((integrable_const _).add ((integrable_log_gammaMeasure ha hr).const_mul (1 - a))).add
      (hid.const_mul r)
  refine hsum.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx
  exact (neg_log_gammaPDFReal_eq_of_pos ha hr hx).symm

/-- For `a > 0` and `r > 0`, the Boltzmann integrand
`x ↦ gammaPDFReal a r x * log (gammaPDFReal a r x)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_gammaPDFReal_mul_log {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ gammaPDFReal a r x * Real.log (gammaPDFReal a r x)) volume := by
  have hlog : Integrable (fun x : ℝ ↦ Real.log (gammaPDFReal a r x)) (gammaMeasure a r) := by
    simpa using (integrable_neg_log_gammaPDFReal_gammaMeasure ha hr).neg
  simpa only [smul_eq_mul] using (TauCeti.Probability.integrable_gammaMeasure_iff ha hr).mp hlog

/-- For `a > 0` and `r > 0`, the surprisal expectation
`∫ x, -log (gammaPDFReal a r x) ∂(gammaMeasure a r)` equals `gammaDiffEntropyReal a r`. -/
theorem integral_neg_log_gammaPDFReal_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, -Real.log (gammaPDFReal a r x) ∂gammaMeasure a r) = gammaDiffEntropyReal a r := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure a r) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
  have h1 : Integrable (fun x : ℝ ↦ Real.log (Real.Gamma a) - a * Real.log r)
      (gammaMeasure a r) := integrable_const _
  have h2 : Integrable (fun x : ℝ ↦ (1 - a) * Real.log x) (gammaMeasure a r) :=
    (integrable_log_gammaMeasure ha hr).const_mul (1 - a)
  have h12 : Integrable
      (fun x : ℝ ↦ (Real.log (Real.Gamma a) - a * Real.log r) + (1 - a) * Real.log x)
      (gammaMeasure a r) := h1.add h2
  have h3 : Integrable (fun x : ℝ ↦ r * x) (gammaMeasure a r) := hid.const_mul r
  have hae : (fun x : ℝ ↦ -Real.log (gammaPDFReal a r x)) =ᵐ[gammaMeasure a r]
      fun x : ℝ ↦ (Real.log (Real.Gamma a) - a * Real.log r) + (1 - a) * Real.log x + r * x := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx
    exact neg_log_gammaPDFReal_eq_of_pos ha hr hx
  rw [integral_congr_ae hae, integral_add h12 h3, integral_add h1 h2, integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_log_gammaMeasure ha hr,
    integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure ha hr,
    mul_div_cancel₀ _ hr.ne', gammaDiffEntropyReal_def]
  ring

/-- **Closed-form Lebesgue differential entropy of the Gamma distribution**: for `a > 0` and
`r > 0`, `diffEntropy (gammaMeasure a r) = (gammaDiffEntropyReal a r : EReal)`. -/
theorem diffEntropy_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    diffEntropy (gammaMeasure a r) = (gammaDiffEntropyReal a r : EReal) := by
  have hac : gammaMeasure a r ≪ (volume : Measure ℝ) :=
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal a r ▸
      withDensity_absolutelyContinuous volume _
  have hrn : (fun x : ℝ ↦ ((gammaMeasure a r).rnDeriv volume x).toReal) =ᵐ[volume]
      gammaPDFReal a r := by
    filter_upwards [TauCeti.Probability.rnDeriv_gammaMeasure a r] with x hx
    rw [hx, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x)]
  have hae : (fun x : ℝ ↦ ((gammaMeasure a r).rnDeriv volume x).toReal *
        Real.log (((gammaMeasure a r).rnDeriv volume x).toReal)) =ᵐ[volume]
      fun x : ℝ ↦ gammaPDFReal a r x * Real.log (gammaPDFReal a r x) :=
    hrn.mono fun x (hx : ((gammaMeasure a r).rnDeriv volume x).toReal = gammaPDFReal a r x) ↦ by
      dsimp only
      rw [hx]
  have hint := (integrable_gammaPDFReal_mul_log ha hr).congr hae.symm
  rw [diffEntropy_def, relDiffEntropy_of_integrable hac hint, integral_congr_ae hae]
  have hval : -∫ x : ℝ, gammaPDFReal a r x * Real.log (gammaPDFReal a r x) =
      gammaDiffEntropyReal a r := by
    rw [← integral_neg, ← integral_neg_log_gammaPDFReal_gammaMeasure ha hr,
      TauCeti.Probability.integral_gammaMeasure_eq ha hr]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_eq_mul, mul_neg])
  rw [hval]

/-- Real projection `(diffEntropy (gammaMeasure a r)).toReal` for `a > 0` and `r > 0`. -/
theorem toReal_diffEntropy_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (diffEntropy (gammaMeasure a r)).toReal = gammaDiffEntropyReal a r := by
  rw [diffEntropy_gammaMeasure ha hr, EReal.toReal_coe]

/-- For `w > 0` and any `h : ℝ`, `gammaMeasure w (gammaRateOfEntropy w h)` has differential entropy
`(h : EReal)`. -/
theorem diffEntropy_gammaMeasure_gammaRateOfEntropy {w : ℝ} (hw : 0 < w) (h : ℝ) :
    diffEntropy (gammaMeasure w (gammaRateOfEntropy w h)) = (h : EReal) := by
  rw [diffEntropy_gammaMeasure hw (gammaRateOfEntropy_pos w h),
    gammaDiffEntropyReal_gammaRateOfEntropy hw h]

end InformationTheory

/-! ### Sharp trigamma rational bounds, information positivity, and endpoint asymptotics -/

namespace Real

private lemma trigamma_kernel_eq_add_binetKernel {t : ℝ} (ht : 0 < t) :
    t / (1 - Real.exp (-t)) = 1 + t / 2 + t ^ 2 * Real.binetKernel t := by
  have het : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
  have h1et : 1 - Real.exp (-t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  have hmul : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.binetKernel_def]
  field_simp [ht.ne', het, h1et]
  linear_combination 2 * t * hmul

private lemma setIntegral_Ioi_pos_of_pos {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0))
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    0 < ∫ t in Ioi (0 : ℝ), f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support f ∩ Ioi 0 = Ioi 0 :=
      inter_eq_right.mpr fun t ht ↦ (hpos t ht).ne'
    rw [hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos t ht).le
  · exact hint

private lemma polygamma_one_sub_rational_eq_integral {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.binetKernel t * Real.exp (-x * t)) (Ioi 0) ∧
      Real.polygamma 1 x - (1 / x + 1 / (2 * x ^ 2)) =
        ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.binetKernel t * Real.exp (-x * t) := by
  have hlap := Real.neg_one_pow_mul_polygamma_eq_integral (le_refl 1) hx
  simp only [Nat.reduceAdd, even_two, Even.neg_one_pow, one_mul, pow_one] at hlap
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-x * t) / (1 - Real.exp (-t))) (Ioi 0) :=
    (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (le_refl 1) hx).congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi
  have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hx).congr_fun
      (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
  have hint1 : IntegrableOn (fun t : ℝ ↦ 1 / 2 * (t * Real.exp (-x * t))) (Ioi 0) :=
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi two_pos hx).congr_fun
      (fun t _ ↦ by norm_num [neg_mul]) measurableSet_Ioi).const_mul (1 / 2)
  have hval0 : ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) = 1 / x := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hx
    simpa [neg_mul] using h
  have hval1 : ∫ t in Ioi (0 : ℝ), 1 / 2 * (t * Real.exp (-x * t)) = 1 / (2 * x ^ 2) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hx
    have hcongr : ∫ t in Ioi (0 : ℝ), t * Real.exp (-x * t) =
        ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-(x * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by norm_num [neg_mul]
    rw [integral_const_mul, hcongr, h, show (2 : ℝ) = (1 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one, one_div (1 + 1),
      one_div x, Real.inv_rpow hx.le, show x ^ ((1 : ℝ) + 1) = x ^ 2 by norm_cast]
    ring
  have hint01 : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-x * t) + 1 / 2 * (t * Real.exp (-x * t))) (Ioi 0) :=
    hint0.add hint1
  have hdiff_eq : ∀ t ∈ Ioi (0 : ℝ),
      t ^ 2 * Real.binetKernel t * Real.exp (-x * t) =
        t * Real.exp (-x * t) / (1 - Real.exp (-t)) -
          (Real.exp (-x * t) + 1 / 2 * (t * Real.exp (-x * t))) := fun t ht ↦ by
    have h := congrArg (· * Real.exp (-x * t)) (trigamma_kernel_eq_add_binetKernel ht)
    change t / (1 - Real.exp (-t)) * Real.exp (-x * t) =
      (1 + t / 2 + t ^ 2 * Real.binetKernel t) * Real.exp (-x * t) at h
    rw [div_mul_eq_mul_div] at h
    linarith
  have hint_rem : IntegrableOn
      (fun t : ℝ ↦ t ^ 2 * Real.binetKernel t * Real.exp (-x * t)) (Ioi 0) :=
    (hint_lhs.sub hint01).congr_fun (fun t ht ↦ (hdiff_eq t ht).symm) measurableSet_Ioi
  refine ⟨hint_rem, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hdiff_eq,
    integral_sub hint_lhs hint01, integral_add hint0 hint1, ← hlap, hval0, hval1]

/-- **Sharp rational lower bound for the trigamma function**: for `x > 0`,
`1 / x + 1 / (2 * x ^ 2) < Real.polygamma 1 x`. -/
theorem inv_add_inv_two_mul_sq_lt_polygamma_one {x : ℝ} (hx : 0 < x) :
    1 / x + 1 / (2 * x ^ 2) < Real.polygamma 1 x := by
  obtain ⟨hint, heq⟩ := polygamma_one_sub_rational_eq_integral hx
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.binetKernel t * Real.exp (-x * t) :=
    setIntegral_Ioi_pos_of_pos hint fun t (ht : 0 < t) ↦
      mul_pos (mul_pos (sq_pos_of_pos ht) (Real.binetKernel_pos ht)) (Real.exp_pos _)
  linarith

/-- **Sharp rational upper bound for the trigamma function**: for `x > 0`,
`Real.polygamma 1 x < 1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3)`. -/
theorem polygamma_one_lt_inv_add_inv_two_mul_sq_add_inv_six_mul_cube {x : ℝ} (hx : 0 < x) :
    Real.polygamma 1 x < 1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) := by
  obtain ⟨hint_rem, heq⟩ := polygamma_one_sub_rational_eq_integral hx
  have hint2 : IntegrableOn (fun t : ℝ ↦ 1 / 12 * (t ^ 2 * Real.exp (-x * t))) (Ioi 0) := by
    refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3)
      hx).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi).const_mul (1 / 12)
    rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, neg_mul]
  have hval2 : ∫ t in Ioi (0 : ℝ), 1 / 12 * (t ^ 2 * Real.exp (-x * t)) = 1 / (6 * x ^ 3) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3) hx
    have hcongr : ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-x * t) =
        ∫ t in Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) * Real.exp (-(x * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, neg_mul]
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.Gamma_add_one two_ne_zero,
        show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      norm_num
    rw [integral_const_mul, hcongr, h, hG3, one_div x, Real.inv_rpow hx.le,
      show x ^ (3 : ℝ) = x ^ 3 by exact_mod_cast Real.rpow_natCast x 3]
    ring
  have hint_gap : IntegrableOn
      (fun t : ℝ ↦ t ^ 2 * (1 / 12 - Real.binetKernel t) * Real.exp (-x * t)) (Ioi 0) :=
    (hint2.sub hint_rem).congr_fun (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi
  have hgap_pos : 0 < ∫ t in Ioi (0 : ℝ),
      t ^ 2 * (1 / 12 - Real.binetKernel t) * Real.exp (-x * t) :=
    setIntegral_Ioi_pos_of_pos hint_gap fun t (ht : 0 < t) ↦
      mul_pos (mul_pos (sq_pos_of_pos ht) (sub_pos.mpr (Real.binetKernel_lt ht))) (Real.exp_pos _)
  have hgap_eq : (∫ t in Ioi (0 : ℝ),
      t ^ 2 * (1 / 12 - Real.binetKernel t) * Real.exp (-x * t)) =
        1 / (6 * x ^ 3) - (Real.polygamma 1 x - (1 / x + 1 / (2 * x ^ 2))) := by
    have hcongr2 : (∫ t in Ioi (0 : ℝ),
          t ^ 2 * (1 / 12 - Real.binetKernel t) * Real.exp (-x * t)) =
        ∫ t in Ioi (0 : ℝ),
          (1 / 12 * (t ^ 2 * Real.exp (-x * t)) -
            t ^ 2 * Real.binetKernel t * Real.exp (-x * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hcongr2, integral_sub hint2 hint_rem, hval2, ← heq]
  linarith

/-- For `x > 0`, `1 / (2 * x) < x * Real.polygamma 1 x - 1`. -/
theorem inv_two_mul_lt_mul_polygamma_one_sub_one {x : ℝ} (hx : 0 < x) :
    1 / (2 * x) < x * Real.polygamma 1 x - 1 := by
  have hmul := mul_lt_mul_of_pos_left (inv_add_inv_two_mul_sq_lt_polygamma_one hx) hx
  have hlhs : x * (1 / x + 1 / (2 * x ^ 2)) = 1 + 1 / (2 * x) := by
    field_simp [hx.ne']
  linarith

/-- For `x > 0`, `x * Real.polygamma 1 x - 1 < 1 / (2 * x) + 1 / (6 * x ^ 2)`. -/
theorem mul_polygamma_one_sub_one_lt_inv_two_mul_add_inv_six_mul_sq {x : ℝ} (hx : 0 < x) :
    x * Real.polygamma 1 x - 1 < 1 / (2 * x) + 1 / (6 * x ^ 2) := by
  have hmul := mul_lt_mul_of_pos_left
    (polygamma_one_lt_inv_add_inv_two_mul_sq_add_inv_six_mul_cube hx) hx
  have hrhs : x * (1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3)) =
      1 + 1 / (2 * x) + 1 / (6 * x ^ 2) := by
    field_simp [hx.ne']
  linarith

/-- Strict positivity `0 < x * Real.polygamma 1 x - 1` of the joint Gamma Fisher-information
determinant factor for `x > 0`. -/
theorem mul_polygamma_one_sub_one_pos {x : ℝ} (hx : 0 < x) :
    0 < x * Real.polygamma 1 x - 1 :=
  (by positivity : 0 < 1 / (2 * x)).trans (inv_two_mul_lt_mul_polygamma_one_sub_one hx)

/-- Strict inequality `1 < x * Real.polygamma 1 x` for `x > 0`. -/
theorem one_lt_mul_polygamma_one {x : ℝ} (hx : 0 < x) :
    1 < x * Real.polygamma 1 x := by
  linarith [mul_polygamma_one_sub_one_pos hx]

/-- Strict positivity `0 < (1 - x) ^ 2 * Real.polygamma 1 x + 2 - x` of the asymptotic Gamma
entropy-estimation variance factor for `x > 0`. -/
theorem gamma_entropy_asymp_var_pos {x : ℝ} (hx : 0 < x) :
    0 < (1 - x) ^ 2 * Real.polygamma 1 x + 2 - x := by
  have hle : (1 - x) ^ 2 * (1 / x + 1 / (2 * x ^ 2)) + 2 - x ≤
      (1 - x) ^ 2 * Real.polygamma 1 x + 2 - x := by
    gcongr
    exact (inv_add_inv_two_mul_sq_lt_polygamma_one hx).le
  have halg : (1 - x) ^ 2 * (1 / x + 1 / (2 * x ^ 2)) + 2 - x = (1 + x ^ 2) / (2 * x ^ 2) := by
    field_simp [hx.ne']
    ring
  have hpos : 0 < (1 + x ^ 2) / (2 * x ^ 2) := by positivity
  linarith

/-- Small-shape limit `lim_{x → 0⁺} x ^ 2 * Real.polygamma 1 x = 1`. -/
theorem tendsto_sq_mul_polygamma_one_nhdsGT_zero :
    Filter.Tendsto (fun x : ℝ ↦ x ^ 2 * Real.polygamma 1 x) (𝓝[>] 0) (𝓝 1) := by
  have hcont1 : ContinuousAt (Real.polygamma 1) 1 :=
    (Real.contDiffAt_polygamma 1 fun k ↦ by positivity).continuousAt
  have hshift : Tendsto (fun x : ℝ ↦ 1 + x ^ 2 * Real.polygamma 1 (x + 1)) (𝓝 0) (𝓝 1) := by
    have hadd : Tendsto (fun x : ℝ ↦ x + 1) (𝓝 (0 : ℝ)) (𝓝 1) := by
      simpa using (continuous_add_const (1 : ℝ)).continuousAt.tendsto (x := (0 : ℝ))
    have hcomp : Tendsto (fun x : ℝ ↦ Real.polygamma 1 (x + 1)) (𝓝 0) (𝓝 (Real.polygamma 1 1)) :=
      hcont1.tendsto.comp hadd
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_pow 2).continuousAt.tendsto (x := (0 : ℝ))
    simpa using tendsto_const_nhds.add (hsq.mul hcomp)
  refine (hshift.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hrec := Real.polygamma_add_one_of_pos (le_refl 1) hx
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, Nat.reduceAdd, neg_div] at hrec
  have hmul : x ^ 2 * Real.polygamma 1 (x + 1) = x ^ 2 * Real.polygamma 1 x - 1 := by
    rw [hrec]
    field_simp [hx.ne']
    ring
  linarith

/-- Small-shape limit `lim_{x → 0⁺} x * (x * Real.polygamma 1 x - 1) = 1`. -/
theorem tendsto_mul_mul_polygamma_one_sub_one_nhdsGT_zero :
    Filter.Tendsto (fun x : ℝ ↦ x * (x * Real.polygamma 1 x - 1)) (𝓝[>] 0) (𝓝 1) := by
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub := tendsto_sq_mul_polygamma_one_nhdsGT_zero.sub hid
  rw [sub_zero] at hsub
  exact hsub.congr fun x ↦ by ring

/-- Large-shape limit `lim_{x → +∞} x * Real.polygamma 1 x = 1`. -/
theorem tendsto_mul_polygamma_one_atTop :
    Filter.Tendsto (fun x : ℝ ↦ x * Real.polygamma 1 x) Filter.atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 / (2 * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have h2 : Tendsto (fun x : ℝ ↦ 1 / (6 * x ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 6))
  have htop : Tendsto (fun x : ℝ ↦ 1 + (1 / (2 * x) + 1 / (6 * x ^ 2))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (h1.add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (one_lt_mul_polygamma_one hx).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    linarith [mul_polygamma_one_sub_one_lt_inv_two_mul_add_inv_six_mul_sq hx]

/-- Large-shape limit `lim_{x → +∞} x * (x * Real.polygamma 1 x - 1) = 1 / 2`. -/
theorem tendsto_mul_mul_polygamma_one_sub_one_atTop :
    Filter.Tendsto (fun x : ℝ ↦ x * (x * Real.polygamma 1 x - 1)) Filter.atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 / (6 * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 6))
  have htop : Tendsto (fun x : ℝ ↦ 1 / 2 + 1 / (6 * x)) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmul := mul_lt_mul_of_pos_left (inv_two_mul_lt_mul_polygamma_one_sub_one hx) hx
    have hlhs : x * (1 / (2 * x)) = 1 / 2 := by field_simp [hx.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmul := mul_lt_mul_of_pos_left
      (mul_polygamma_one_sub_one_lt_inv_two_mul_add_inv_six_mul_sq hx) hx
    have hrhs : x * (1 / (2 * x) + 1 / (6 * x ^ 2)) = 1 / 2 + 1 / (6 * x) := by
      field_simp [hx.ne']
    linarith

end Real
