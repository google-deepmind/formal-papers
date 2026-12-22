module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Balance
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CubeArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.ProductZeroOne
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.UnitArgumentThreeTerm
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.WellPoisedSums

/-!
# Parameter Derivatives and Quotient Monotonicity for Kummer's Function

This module develops logarithmic-derivative sign criteria, global digamma logarithmic bounds on
$(0, \infty)$, shifted Gamma-ratio derivative signs, real Kummer series positivity and termwise
parameter differentiation in both the upper and lower parameters, and exact derivative-sign
theorems for parameter quotients of `Real.kummerM`:

1. **Logarithmic derivative sign helpers**: multiplicativity and quotient identities for
   `Real.sign`, logarithmic-derivative sign preservation `Real.sign_deriv_log_comp`, and same-sign
   product / opposite-sign quotient derivative rules (`Real.sign_deriv_mul_of_eq` and
   `Real.sign_deriv_div_of_eq_neg`).
2. **Global digamma logarithmic bounds**: combining Gauss's digamma integral
   `Real.digamma_eq_integral_Ioi` with Frullani's exponential integral yields the kernel identity
   `Real.digamma x - Real.log x = -∫_{t > 0} (1 / (1 - e^{-t}) - 1 / t) e^{-x t} dt`, whence
   the kernel bounds `1 / 2 < 1 / (1 - e^{-t}) - 1 / t < 1` imply
   `Real.log x - x⁻¹ < Real.digamma x < Real.log x - (2 * x)⁻¹` for every `0 < x`.
3. **Gamma-ratio derivative sign**: for `0 < x` and `0 < x + c`,
   `Real.sign (deriv (fun u ↦ Real.Gamma u / Real.Gamma (u + c)) x) = -Real.sign c`.
4. **Real Kummer power series and positivity**: absolute convergence, `HasSum`/`tsum`
   representations of `Real.kummerM`, and strict positivity `0 < Real.kummerM a b x` for
   `0 ≤ a`, `0 < b`, `0 ≤ x`.
5. **Parameter derivatives of `Real.kummerM`**: rising-factorial differentiation
   `Real.hasDerivAt_ascPochhammer_eval` and termwise differentiation of `Real.kummerM a b x` in
   both `a` (`Real.hasDerivAt_kummerM_fst`) and `b` (`Real.hasDerivAt_kummerM_snd`), in both
   harmonic-sum and `Real.digamma` forms.
6. **Quotient derivative signs via monotone likelihood ratio**: discrete Chebyshev
   antisymmetrization and Pochhammer cross-ratio monotonicity prove that for `x > 0` and positive
   parameters, `Real.sign (deriv (fun u ↦ kummerM u c₁ x / kummerM u c₂ x) a) = sign (c₂ - c₁)`
   and `Real.sign (deriv (fun v ↦ kummerM a₁ v x / kummerM a₂ v x) c) = sign (a₂ - a₁)`.
7. **Non-vacuity and sharpness witnesses**: concrete derivative evaluations and counterexamples
   showing sharpness of the positivity assumptions on `x`.

## Main declarations

* `Real.sign_mul`, `Real.sign_div`, `Real.sign_div_of_pos`, `Real.sign_deriv_log_comp`,
  `Real.sign_deriv_of_hasDerivAt_log_comp`, `Real.sign_hasDerivAt_mul_of_eq`,
  `Real.sign_deriv_mul_of_eq`, `Real.sign_hasDerivAt_div_of_eq_neg`,
  `Real.sign_deriv_div_of_eq_neg`.
* `Real.integrableOn_digamma_sub_log_kernel_Ioi`, `Real.digamma_sub_log_eq_neg_integral`,
  `Real.log_sub_inv_lt_digamma`, `Real.digamma_lt_log_sub_inv_two_mul`.
* `Real.hasDerivAt_Gamma_div_Gamma_add`, `Real.deriv_Gamma_div_Gamma_add`,
  `Real.sign_deriv_Gamma_div_Gamma_add`.
* `Real.hasSum_kummerM`, `Real.hasSum_kummerM_of_pos`, `Real.kummerM_eq_tsum`,
  `Real.kummerM_eq_tsum_of_pos`, `Real.summable_abs_kummerM`, `Real.one_le_kummerM_of_nonneg`,
  `Real.kummerM_pos_of_nonneg`.
* `Real.hasDerivAt_ascPochhammer_eval`, `Real.hasDerivAt_inv_ascPochhammer_eval`,
  `Real.sum_inv_add_eq_digamma_sub`, `Real.summable_abs_kummerM_deriv_fst`,
  `Real.hasDerivAt_kummerM_fst`, `Real.deriv_kummerM_fst`, `Real.hasDerivAt_kummerM_fst_digamma`,
  `Real.deriv_kummerM_fst_eq_tsum_digamma`, `Real.summable_abs_kummerM_deriv_snd`,
  `Real.hasDerivAt_kummerM_snd`, `Real.deriv_kummerM_snd`, `Real.hasDerivAt_kummerM_snd_digamma`,
  `Real.deriv_kummerM_snd_eq_tsum_digamma`.
* `Real.sum_mul_sub_sum_mul_eq_sum_range_lt`, `Real.ascPochhammer_mul_le_mul`,
  `Real.deriv_kummerM_div_fst_pos_of_lt`, `Real.deriv_kummerM_div_fst_neg_of_lt`,
  `Real.sign_deriv_kummerM_div_fst`, `Real.strictMonoOn_kummerM_div_fst`,
  `Real.deriv_kummerM_div_snd_pos_of_lt`, `Real.deriv_kummerM_div_snd_neg_of_lt`,
  `Real.sign_deriv_kummerM_div_snd`, `Real.strictMonoOn_kummerM_div_snd`.
* `Real.deriv_kummerM_div_fst_one_two_three_pos`, `Real.deriv_kummerM_div_snd_one_two_three_pos`,
  `Real.deriv_Gamma_div_Gamma_add_one_one`, `Real.sign_deriv_Gamma_div_Gamma_add_one_one`,
  `Real.deriv_kummerM_div_fst_zero_eq_zero`, `Real.kummerM_two_one_neg_two`,
  `Real.kummerM_two_one_neg_two_neg`.

## References

* Zakaria Derbazi, *An Optimal Selection Problem Associated with the Poisson Process*,
  arXiv:2406.15616 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Real

/-! ### Logarithmic derivative sign helpers -/

/-- Multiplicativity of `Real.sign`. -/
theorem sign_mul (a b : ℝ) : sign (a * b) = sign a * sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [sign_of_neg ha, sign_of_neg hb, sign_of_pos (mul_pos_of_neg_of_neg ha hb)]; norm_num
    · simp
    · rw [sign_of_neg ha, sign_of_pos hb, sign_of_neg (mul_neg_of_neg_of_pos ha hb)]; norm_num
  · simp
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [sign_of_pos ha, sign_of_neg hb, sign_of_neg (mul_neg_of_pos_of_neg ha hb)]; norm_num
    · simp
    · rw [sign_of_pos ha, sign_of_pos hb, sign_of_pos (mul_pos ha hb)]; norm_num

/-- Quotient rule for `Real.sign` (valid unconditionally, including division by zero). -/
theorem sign_div (a b : ℝ) : sign (a / b) = sign a * sign b := by
  rw [div_eq_mul_inv, sign_mul, sign_inv]

/-- Dividing by a strictly positive real number preserves `Real.sign`. -/
theorem sign_div_of_pos {a b : ℝ} (hb : 0 < b) : sign (a / b) = sign a := by
  rw [sign_div, sign_of_pos hb, mul_one]

/-- The derivative of `t ↦ Real.log (f t)` at `x` has the same `Real.sign` as `deriv f x`
whenever `f` is differentiable at `x` and `0 < f x`. -/
theorem sign_deriv_log_comp {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hx : 0 < f x) :
    sign (deriv (fun t ↦ log (f t)) x) = sign (deriv f x) := by
  rw [(hf.hasDerivAt.log hx.ne').deriv, sign_div_of_pos hx]

/-- If `t ↦ Real.log (f t)` has derivative `d` at `x` while `f` is differentiable at `x` with
`0 < f x`, then `Real.sign (deriv f x) = Real.sign d`. -/
theorem sign_deriv_of_hasDerivAt_log_comp {f : ℝ → ℝ} {d x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hx : 0 < f x)
    (hlog : HasDerivAt (fun t ↦ log (f t)) d x) :
    sign (deriv f x) = sign d := by
  rw [← sign_deriv_log_comp hf hx, hlog.deriv]

/-- Product-rule sign principle (`HasDerivAt` form): if `f, g` are positive at `x` and their
derivatives at `x` have equal `Real.sign`, then the derivative of `f * g` has the same
`Real.sign`. -/
theorem sign_hasDerivAt_mul_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hfx : 0 < f x) (hgx : 0 < g x) (heq : sign f' = sign g') :
    sign (deriv (fun t ↦ f t * g t) x) = sign f' := by
  have hmul : HasDerivAt (fun t ↦ f t * g t) (f' * g x + f x * g') x := hf.mul hg
  rw [hmul.deriv]
  rcases sign_apply_eq f' with hf' | hf' | hf'
  · have hf_neg : f' < 0 := by
      by_contra h
      push Not at h
      rcases lt_or_eq_of_le h with hp | rfl
      · rw [sign_of_pos hp] at hf'; norm_num at hf'
      · rw [sign_zero] at hf'; norm_num at hf'
    have hg_neg : g' < 0 := by
      rw [hf'] at heq
      by_contra h
      push Not at h
      rcases lt_or_eq_of_le h with hp | rfl
      · rw [sign_of_pos hp] at heq; norm_num at heq
      · rw [sign_zero] at heq; norm_num at heq
    have hsum : f' * g x + f x * g' < 0 := by nlinarith
    rw [hf', sign_of_neg hsum]
  · have hf_zero : f' = 0 := sign_eq_zero_iff.mp hf'
    have hg_zero : g' = 0 := sign_eq_zero_iff.mp (hf' ▸ heq).symm
    simp [hf_zero, hg_zero]
  · have hf_pos : 0 < f' := by
      by_contra h
      push Not at h
      rcases lt_or_eq_of_le h with hn | rfl
      · rw [sign_of_neg hn] at hf'; norm_num at hf'
      · rw [sign_zero] at hf'; norm_num at hf'
    have hg_pos : 0 < g' := by
      rw [hf'] at heq
      by_contra h
      push Not at h
      rcases lt_or_eq_of_le h with hn | rfl
      · rw [sign_of_neg hn] at heq; norm_num at heq
      · rw [sign_zero] at heq; norm_num at heq
    have hsum : 0 < f' * g x + f x * g' := by nlinarith
    rw [hf', sign_of_pos hsum]

/-- Product-rule sign principle: if `f, g` are differentiable and positive at `x` and
`Real.sign (deriv f x) = Real.sign (deriv g x)`, then
`Real.sign (deriv (fun t ↦ f t * g t) x) = Real.sign (deriv f x)`. -/
theorem sign_deriv_mul_of_eq {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hfx : 0 < f x) (hgx : 0 < g x)
    (heq : sign (deriv f x) = sign (deriv g x)) :
    sign (deriv (fun t ↦ f t * g t) x) = sign (deriv f x) :=
  sign_hasDerivAt_mul_of_eq hf.hasDerivAt hg.hasDerivAt hfx hgx heq

/-- Quotient-rule sign principle (`HasDerivAt` form): if `f, g` are positive at `x` and
`Real.sign f' = -Real.sign g'`, then `Real.sign (deriv (fun t ↦ f t / g t) x) = Real.sign f'`. -/
theorem sign_hasDerivAt_div_of_eq_neg {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hfx : 0 < f x) (hgx : 0 < g x) (heq : sign f' = -sign g') :
    sign (deriv (fun t ↦ f t / g t) x) = sign f' := by
  have hdiv : HasDerivAt (fun t ↦ f t / g t) ((f' * g x - f x * g') / g x ^ 2) x :=
    hf.div hg hgx.ne'
  rw [hdiv.deriv, sign_div_of_pos (sq_pos_of_pos hgx)]
  rcases sign_apply_eq f' with hf' | hf' | hf'
  · have hf_neg : f' < 0 := by
      by_contra h
      push Not at h
      rcases lt_or_eq_of_le h with hp | rfl
      · rw [sign_of_pos hp] at hf'; norm_num at hf'
      · rw [sign_zero] at hf'; norm_num at hf'
    have hg_pos : 0 < g' := by
      have hg1 : sign g' = 1 := by linarith
      by_contra h
      push Not at h
      rcases lt_or_eq_of_le h with hn | rfl
      · rw [sign_of_neg hn] at hg1; norm_num at hg1
      · rw [sign_zero] at hg1; norm_num at hg1
    have hnum : f' * g x - f x * g' < 0 := by nlinarith
    rw [hf', sign_of_neg hnum]
  · have hf_zero : f' = 0 := sign_eq_zero_iff.mp hf'
    have hg_zero : g' = 0 := sign_eq_zero_iff.mp (by linarith)
    simp [hf_zero, hg_zero]
  · have hf_pos : 0 < f' := by
      by_contra h
      push Not at h
      rcases lt_or_eq_of_le h with hn | rfl
      · rw [sign_of_neg hn] at hf'; norm_num at hf'
      · rw [sign_zero] at hf'; norm_num at hf'
    have hg_neg : g' < 0 := by
      have hg1 : sign g' = -1 := by linarith
      by_contra h
      push Not at h
      rcases lt_or_eq_of_le h with hp | rfl
      · rw [sign_of_pos hp] at hg1; norm_num at hg1
      · rw [sign_zero] at hg1; norm_num at hg1
    have hnum : 0 < f' * g x - f x * g' := by nlinarith
    rw [hf', sign_of_pos hnum]

/-- Quotient-rule sign principle: if `f, g` are differentiable and positive at `x` and
`Real.sign (deriv f x) = -Real.sign (deriv g x)`, then
`Real.sign (deriv (fun t ↦ f t / g t) x) = Real.sign (deriv f x)`. -/
theorem sign_deriv_div_of_eq_neg {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hfx : 0 < f x) (hgx : 0 < g x)
    (heq : sign (deriv f x) = -sign (deriv g x)) :
    sign (deriv (fun t ↦ f t / g t) x) = sign (deriv f x) :=
  sign_hasDerivAt_div_of_eq_neg hf.hasDerivAt hg.hasDerivAt hfx hgx heq

/-! ### Global digamma logarithmic bounds on `(0, ∞)` -/

private theorem integrableOn_frullani_exp_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (exp (-t) - exp (-x * t)) / t) (Ioi 0) := by
  let m : ℝ := min 1 x
  have hm : 0 < m := lt_min zero_lt_one hx
  have hmaj : IntegrableOn (fun t : ℝ ↦ |1 - x| * exp (-m * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm) 0).const_mul |1 - x|
  refine hmaj.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  rcases le_total x 1 with hx1 | hx1
  · have hm_eq : m = x := min_eq_right hx1
    have hsub : exp (-t) ≤ exp (-x * t) := exp_le_exp.mpr (by nlinarith)
    have hfac : exp (-x * t) - exp (-t) = exp (-x * t) * (1 - exp (-((1 - x) * t))) := by
      rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
    rw [abs_of_nonpos (sub_nonpos.mpr hsub), neg_sub, hfac, abs_of_nonneg (sub_nonneg.mpr hx1)]
    have h1 : 1 - exp (-((1 - x) * t)) ≤ (1 - x) * t := by
      linarith [add_one_le_exp (-((1 - x) * t))]
    rw [hm_eq]
    calc exp (-x * t) * (1 - exp (-((1 - x) * t)))
        ≤ exp (-x * t) * ((1 - x) * t) := mul_le_mul_of_nonneg_left h1 (exp_nonneg _)
      _ = (1 - x) * exp (-x * t) * t := by ring
  · have hm_eq : m = 1 := min_eq_left hx1
    have hsub : exp (-x * t) ≤ exp (-t) := exp_le_exp.mpr (by nlinarith)
    have hfac : exp (-t) - exp (-x * t) = exp (-t) * (1 - exp (-((x - 1) * t))) := by
      rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
    rw [abs_of_nonneg (sub_nonneg.mpr hsub), hfac, abs_of_nonpos (sub_nonpos.mpr hx1), neg_sub]
    have h1 : 1 - exp (-((x - 1) * t)) ≤ (x - 1) * t := by
      linarith [add_one_le_exp (-((x - 1) * t))]
    rw [hm_eq, neg_one_mul]
    calc exp (-t) * (1 - exp (-((x - 1) * t)))
        ≤ exp (-t) * ((x - 1) * t) := mul_le_mul_of_nonneg_left h1 (exp_nonneg _)
      _ = (x - 1) * exp (-t) * t := by ring

private theorem integral_frullani_exp_Ioi {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), (exp (-t) - exp (-x * t)) / t = log x := by
  have hf : LocallyIntegrableOn (fun u : ℝ ↦ exp (-u)) (Ioi 0) :=
    (by fun_prop : Continuous fun u : ℝ ↦ exp (-u)).locallyIntegrable.locallyIntegrableOn _
  have hL : Tendsto (fun u : ℝ ↦ exp (-u)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ ↦ exp (-u)) (𝓝 0) (𝓝 (exp (-0))) :=
      (by fun_prop : Continuous fun u : ℝ ↦ exp (-u)).continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (exp (-(1 * t)) - exp (-(x * t)))) (Ioi 0) :=
    (integrableOn_frullani_exp_Ioi hx).congr_fun
      (fun t _ ↦ by simp only [smul_eq_mul, div_eq_inv_mul, one_mul, neg_mul]) measurableSet_Ioi
  have hfr := Frullani.integral_Ioi_eq hf one_pos hx hL tendsto_exp_neg_atTop_nhds_zero hint
  simp only [sub_zero, smul_eq_mul, mul_one, div_one] at hfr
  rw [← hfr]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    simp only [div_eq_inv_mul, one_mul, neg_mul]

/-- Integrability of `(1 / (1 - e^{-t}) - 1 / t) e^{-x t}` on `(0, ∞)` for `0 < x`. -/
theorem integrableOn_digamma_sub_log_kernel_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t)) (Set.Ioi 0) := by
  have hsub := (integrableOn_frullani_exp_Ioi hx).sub (integrableOn_gauss_digamma_Ioi hx)
  refine hsub.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply]
  ring

/-- **Gauss–Frullani integral representation for `Real.digamma x - Real.log x`**: for all `0 < x`,
`Real.digamma x - Real.log x = -∫_{t > 0} (1 / (1 - e^{-t}) - 1 / t) e^{-x t} dt`. -/
theorem digamma_sub_log_eq_neg_integral {x : ℝ} (hx : 0 < x) :
    digamma x - log x =
      -∫ t in Set.Ioi 0, (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t) := by
  have h1 := digamma_eq_integral_Ioi hx
  have h2 := integral_frullani_exp_Ioi hx
  rw [h1, ← h2,
    ← integral_sub (integrableOn_gauss_digamma_Ioi hx) (integrableOn_frullani_exp_Ioi hx),
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

private theorem digamma_kernel_bounds {t : ℝ} (ht : 0 < t) :
    1 / 2 < 1 / (1 - exp (-t)) - 1 / t ∧ 1 / (1 - exp (-t)) - 1 / t < 1 := by
  have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have h_hi : 1 / (1 - exp (-t)) - 1 / t < 1 := by
    have hexp := add_one_lt_exp ht.ne'
    have hmul : (t + 1) * exp (-t) < exp t * exp (-t) := mul_lt_mul_of_pos_right hexp (exp_pos _)
    rw [← exp_add, add_neg_cancel, exp_zero] at hmul
    rw [div_sub_div _ _ hden.ne' ht.ne', one_mul, mul_one, div_lt_one (mul_pos hden ht)]
    linarith
  have h_lo : 1 / 2 < 1 / (1 - exp (-t)) - 1 / t := by
    let G : ℝ → ℝ := fun u ↦ u * (1 + exp (-u)) - 2 * (1 - exp (-u))
    have hcont : ContinuousOn G (Ici 0) :=
      ((continuous_id.mul (continuous_const.add (continuous_exp.comp continuous_neg))).sub
        (continuous_const.mul
          (continuous_const.sub (continuous_exp.comp continuous_neg)))).continuousOn
    have hmono : StrictMonoOn G (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun u hu ↦ ?_
      rw [interior_Ici, Set.mem_Ioi] at hu
      have hexp_neg : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-u)) u := by
        refine ((hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv ?_
        ring
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + exp (-s)) (-exp (-u)) u := by
        simpa using hexp_neg.const_add 1
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 - exp (-s)) (exp (-u)) u := by
        refine ((hasDerivAt_const u (1 : ℝ)).sub hexp_neg).congr_deriv ?_
        ring
      have hd : HasDerivAt G (1 - (u + 1) * exp (-u)) u := by
        refine (((hasDerivAt_id u).mul h1).sub (h2.const_mul 2)).congr_deriv ?_
        simp only [id]
        ring
      rw [hd.deriv]
      have hexp := add_one_lt_exp hu.ne'
      have hmul : (u + 1) * exp (-u) < exp u * exp (-u) := mul_lt_mul_of_pos_right hexp (exp_pos _)
      rw [← exp_add, add_neg_cancel, exp_zero] at hmul
      linarith
    have hexp_half : 2 * (1 - exp (-t)) < t * (1 + exp (-t)) := by
      have h0 : G 0 = 0 := by simp [G]
      have hGt : 0 < G t := by
        rw [← h0]
        exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
      dsimp only [G] at hGt
      linarith
    rw [div_sub_div _ _ hden.ne' ht.ne', one_mul, mul_one, lt_div_iff₀ (mul_pos hden ht)]
    linarith
  exact ⟨h_lo, h_hi⟩

/-- **Lower logarithmic bound for `Real.digamma`**: for every `0 < x`,
`Real.log x - x⁻¹ < Real.digamma x`. -/
theorem log_sub_inv_lt_digamma {x : ℝ} (hx : 0 < x) : log x - x⁻¹ < digamma x := by
  have hint_exp : IntegrableOn (fun t : ℝ ↦ exp (-x * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0
  have hint_ker := integrableOn_digamma_sub_log_kernel_Ioi hx
  have hint_diff : IntegrableOn
      (fun t : ℝ ↦ exp (-x * t) - (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t)) (Ioi 0) :=
    hint_exp.sub hint_ker
  have hpos_int : 0 < ∫ t in Ioi (0 : ℝ),
      (exp (-x * t) - (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t)) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_diff).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hk := (digamma_kernel_bounds ht).2
      have hmul : 0 < (1 - (1 / (1 - exp (-t)) - 1 / t)) * exp (-x * t) :=
        mul_pos (sub_pos.mpr hk) (exp_pos _)
      have heq : exp (-x * t) - (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t) =
          (1 - (1 / (1 - exp (-t)) - 1 / t)) * exp (-x * t) := by ring
      rw [Pi.zero_apply, heq]
      exact hmul.le
    · have hsub : Ioo (0 : ℝ) 1 ⊆
          Function.support (fun t : ℝ ↦
            exp (-x * t) - (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t)) ∩ Ioi 0 := by
        intro t ht
        refine ⟨?_, ht.1⟩
        have hk := (digamma_kernel_bounds ht.1).2
        have hmul : 0 < (1 - (1 / (1 - exp (-t)) - 1 / t)) * exp (-x * t) :=
          mul_pos (sub_pos.mpr hk) (exp_pos _)
        have hp : 0 < exp (-x * t) - (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t) := by linarith
        exact hp.ne'
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have heval_exp : ∫ t in Ioi (0 : ℝ), exp (-x * t) = x⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hx) 0, mul_zero, exp_zero, neg_div_neg_eq, one_div]
  rw [integral_sub hint_exp hint_ker, heval_exp] at hpos_int
  linarith [digamma_sub_log_eq_neg_integral hx]

/-- **Upper logarithmic bound for `Real.digamma`**: for every `0 < x`,
`Real.digamma x < Real.log x - (2 * x)⁻¹`. -/
theorem digamma_lt_log_sub_inv_two_mul {x : ℝ} (hx : 0 < x) :
    digamma x < log x - (2 * x)⁻¹ := by
  have hint_half : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * exp (-x * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0).const_mul (1 / 2 : ℝ)
  have hint_ker := integrableOn_digamma_sub_log_kernel_Ioi hx
  have hint_diff : IntegrableOn
      (fun t : ℝ ↦ (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t) - (1 / 2 : ℝ) * exp (-x * t))
      (Ioi 0) :=
    hint_ker.sub hint_half
  have hpos_int : 0 < ∫ t in Ioi (0 : ℝ),
      ((1 / (1 - exp (-t)) - 1 / t) * exp (-x * t) - (1 / 2 : ℝ) * exp (-x * t)) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_diff).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hk := (digamma_kernel_bounds ht).1
      have hmul : 0 < ((1 / (1 - exp (-t)) - 1 / t) - 1 / 2) * exp (-x * t) :=
        mul_pos (sub_pos.mpr hk) (exp_pos _)
      have heq : (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t) - (1 / 2 : ℝ) * exp (-x * t) =
          ((1 / (1 - exp (-t)) - 1 / t) - 1 / 2) * exp (-x * t) := by ring
      rw [Pi.zero_apply, heq]
      exact hmul.le
    · have hsub : Ioo (0 : ℝ) 1 ⊆
          Function.support (fun t : ℝ ↦
            (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t) - (1 / 2 : ℝ) * exp (-x * t)) ∩ Ioi 0 := by
        intro t ht
        refine ⟨?_, ht.1⟩
        have hk := (digamma_kernel_bounds ht.1).1
        have hmul : 0 < ((1 / (1 - exp (-t)) - 1 / t) - 1 / 2) * exp (-x * t) :=
          mul_pos (sub_pos.mpr hk) (exp_pos _)
        have hp : 0 < (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t) - (1 / 2 : ℝ) * exp (-x * t) := by
          linarith
        exact hp.ne'
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have heval_half : ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * exp (-x * t) = (2 * x)⁻¹ := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hx) 0, mul_zero, exp_zero,
      neg_div_neg_eq]
    ring
  rw [integral_sub hint_ker hint_half, heval_half] at hpos_int
  linarith [digamma_sub_log_eq_neg_integral hx]

/-! ### Shifted Gamma-ratio derivative and sign -/

/-- Derivative of `u ↦ Real.Gamma u / Real.Gamma (u + c)` at `x` for `0 < x` and `0 < x + c`. -/
theorem hasDerivAt_Gamma_div_Gamma_add {x c : ℝ} (hx : 0 < x) (hxc : 0 < x + c) :
    HasDerivAt (fun u : ℝ ↦ Gamma u / Gamma (u + c))
      ((Gamma x / Gamma (x + c)) * (digamma x - digamma (x + c))) x := by
  have h := hasDerivAt_shiftedGammaRatio (a := 0) (b := c) (x := x)
    (by simpa using hx) (by linarith)
  have hfun : shiftedGammaRatio 0 c = fun u : ℝ ↦ Gamma u / Gamma (u + c) := by
    ext u; simp [shiftedGammaRatio_def, add_comm c u]
  rw [hfun] at h
  simpa [add_comm c x] using h

/-- Explicit derivative formula for `u ↦ Real.Gamma u / Real.Gamma (u + c)` at `x` when
`0 < x` and `0 < x + c`. -/
theorem deriv_Gamma_div_Gamma_add {x c : ℝ} (hx : 0 < x) (hxc : 0 < x + c) :
    deriv (fun u : ℝ ↦ Gamma u / Gamma (u + c)) x =
      (Gamma x / Gamma (x + c)) * (digamma x - digamma (x + c)) :=
  (hasDerivAt_Gamma_div_Gamma_add hx hxc).deriv

/-- Derivative sign of the shifted Gamma ratio: for `0 < x` and `0 < x + c`,
`Real.sign (deriv (fun u ↦ Real.Gamma u / Real.Gamma (u + c)) x) = -Real.sign c`. -/
theorem sign_deriv_Gamma_div_Gamma_add {x c : ℝ} (hx : 0 < x) (hxc : 0 < x + c) :
    sign (deriv (fun u : ℝ ↦ Gamma u / Gamma (u + c)) x) = -sign c := by
  rw [deriv_Gamma_div_Gamma_add hx hxc, sign_mul,
    sign_of_pos (div_pos (Gamma_pos_of_pos hx) (Gamma_pos_of_pos hxc)), one_mul]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [sign_of_neg hc]
    have hlt : digamma (x + c) < digamma x :=
      strictMonoOn_digamma_Ioi (mem_Ioi.mpr hxc) (mem_Ioi.mpr hx) (by linarith)
    rw [sign_of_pos (sub_pos.mpr hlt)]; norm_num
  · simp
  · rw [sign_of_pos hc]
    have hlt : digamma x < digamma (x + c) :=
      strictMonoOn_digamma_Ioi (mem_Ioi.mpr hx) (mem_Ioi.mpr hxc) (by linarith)
    rw [sign_of_neg (sub_neg.mpr hlt)]

/-! ### Power-series evaluation and positivity of `Real.kummerM` -/

private theorem add_natCast_ne_zero_of_pos {b : ℝ} (hb : 0 < b) (n : ℕ) : b + n ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

/-- When `b + n ≠ 0` for all `n : ℕ`, the real Kummer series converges to `Real.kummerM a b x`. -/
theorem hasSum_kummerM (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n)
      (kummerM a b x) := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ hb n (by exact_mod_cast h)
  have hc := Complex.hasSum_re (Complex.hasSum_kummerM (a : ℂ) hbC (x : ℂ))
  rw [complex_kummerM_ofReal, Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  have hcast : (ascPochhammer ℂ n).eval (a : ℂ) /
      ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) * (x : ℂ) ^ n =
      ((((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n : ℝ)) : ℂ) := by
    push_cast [ofReal_ascPochhammer_eval]; rfl
  rw [hcast, Complex.ofReal_re]

/-- Specialization of `Real.hasSum_kummerM` to `0 < b`. -/
theorem hasSum_kummerM_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n)
      (kummerM a b x) :=
  hasSum_kummerM a (add_natCast_ne_zero_of_pos hb) x

/-- Series formula for `Real.kummerM a b x` whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_eq_tsum (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    kummerM a b x =
      ∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n :=
  (hasSum_kummerM a hb x).tsum_eq.symm

/-- Series formula for `Real.kummerM a b x` whenever `0 < b`. -/
theorem kummerM_eq_tsum_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    kummerM a b x =
      ∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n :=
  (hasSum_kummerM_of_pos a hb x).tsum_eq.symm

/-- Absolute summability of the real Kummer series when `b + n ≠ 0` for all `n : ℕ`. -/
theorem summable_abs_kummerM (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    Summable (fun n : ℕ ↦
      |(ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n|) := by
  have hb' : ∀ k : ℕ, (b : ℂ) ≠ -k := fun k hk ↦ hb k (by
    have hre := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith)
  have hΓ : Complex.Gamma (b : ℂ) ≠ 0 := Complex.Gamma_ne_zero hb'
  have hs := (Complex.summable_norm_regularizedHGFun (a := {(a : ℂ)}) (b := {(b : ℂ)})
    (by simp) (x : ℂ)).mul_left ‖Complex.Gamma (b : ℂ)‖
  refine hs.congr fun n ↦ ?_
  have hbn : Complex.Gamma ((b : ℂ) + n) =
      (ascPochhammer ℂ n).eval (b : ℂ) * Complex.Gamma (b : ℂ) :=
    (div_eq_iff hΓ).mp (Complex.Gamma_add_nat_div_Gamma_eq (n := n) (b : ℂ) hb')
  have hterm : ‖Complex.Gamma (b : ℂ)‖ *
      ‖Complex.regularizedHGFunCoeff {(a : ℂ)} {(b : ℂ)} n * (x : ℂ) ^ n‖ =
      ‖(ascPochhammer ℂ n).eval (a : ℂ) /
        ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) * (x : ℂ) ^ n‖ := by
    rw [← norm_mul, ← mul_assoc, Complex.regularizedHGFunCoeff]
    simp only [Multiset.map_singleton, Multiset.prod_singleton, hbn]
    congr 1
    field_simp [hΓ]
  rw [hterm]
  have hcast : (ascPochhammer ℂ n).eval (a : ℂ) /
      ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) * (x : ℂ) ^ n =
      ((((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n : ℝ)) : ℂ) := by
    push_cast [ofReal_ascPochhammer_eval]; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

private theorem ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Unit lower bound `1 ≤ Real.kummerM a b x` for `0 ≤ a`, `0 < b`, and `0 ≤ x`. -/
theorem one_le_kummerM_of_nonneg {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ x) :
    1 ≤ kummerM a b x := by
  have hs := hasSum_kummerM_of_pos a hb x
  have hterm (n : ℕ) : 0 ≤
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n := by
    have ha_nn : 0 ≤ (ascPochhammer ℝ n).eval a := ascPochhammer_eval_nonneg ha n
    have hb_pos : 0 < (ascPochhammer ℝ n).eval b := ascPochhammer_pos n b hb
    positivity
  have hle := hs.summable.le_tsum 0 fun n _ ↦ hterm n
  simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
    pow_zero] at hle
  rwa [← hs.tsum_eq]

/-- Strict positivity `0 < Real.kummerM a b x` for all `0 ≤ a`, `0 < b`, and `0 ≤ x`. -/
theorem kummerM_pos_of_nonneg {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ x) :
    0 < kummerM a b x :=
  zero_lt_one.trans_le (one_le_kummerM_of_nonneg ha hb hx)

/-! ### Parameter derivatives of `Real.kummerM` -/

/-- Derivative of `u ↦ (ascPochhammer ℝ n).eval u` at `a` whenever `a + j ≠ 0` for all `j < n`. -/
theorem hasDerivAt_ascPochhammer_eval {n : ℕ} {a : ℝ} (ha : ∀ j < n, a + j ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (ascPochhammer ℝ n).eval u)
      ((ascPochhammer ℝ n).eval a * ∑ j ∈ Finset.range n, (a + j)⁻¹) a := by
  induction n with
  | zero => simpa using hasDerivAt_const a (1 : ℝ)
  | succ k ih =>
    have ih' := ih fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)
    have hak : a + (k : ℝ) ≠ 0 := ha k (Nat.lt_succ_self k)
    have hmul := ih'.mul ((hasDerivAt_id a).add_const (k : ℝ))
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp only [ascPochhammer_succ_eval, id, Pi.mul_apply]
    · simp only [id, mul_one, ascPochhammer_succ_eval, Finset.sum_range_succ]
      field_simp [hak]

/-- Derivative of `v ↦ ((ascPochhammer ℝ n).eval v)⁻¹` at `b` whenever `b + j ≠ 0` for all
`j < n`. -/
theorem hasDerivAt_inv_ascPochhammer_eval {n : ℕ} {b : ℝ} (hb : ∀ j < n, b + j ≠ 0) :
    HasDerivAt (fun v : ℝ ↦ ((ascPochhammer ℝ n).eval v)⁻¹)
      (-((ascPochhammer ℝ n).eval b)⁻¹ * ∑ j ∈ Finset.range n, (b + j)⁻¹) b := by
  have hne : (ascPochhammer ℝ n).eval b ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, hj, hbj⟩
    exact hb j hj (by linear_combination hbj)
  refine ((hasDerivAt_ascPochhammer_eval hb).inv hne).congr_deriv ?_
  field_simp [hne]

/-- Harmonic-sum bridge to `Real.digamma`: for `0 < a` and `n : ℕ`,
`∑ j ∈ Finset.range n, (a + j)⁻¹ = Real.digamma (a + n) - Real.digamma a`. -/
theorem sum_inv_add_eq_digamma_sub {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ j ∈ Finset.range n, (a + j)⁻¹ = digamma (a + n) - digamma a := by
  have hreg : ∀ m : ℕ, a ≠ -(m : ℝ) := fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith [digamma_apply_add_nat hreg n]

private theorem ascPochhammer_eval_le_of_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    (ascPochhammer ℝ n).eval u ≤ (ascPochhammer ℝ n).eval v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (ascPochhammer_eval_nonneg (hu.trans huv) k)

/-- Absolute summability of the first-parameter derivative series of `Real.kummerM` for `0 < a`
and `0 < b`. -/
theorem summable_abs_kummerM_deriv_fst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    Summable (fun n : ℕ ↦
      |(ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (a + j)⁻¹) * x ^ n|) := by
  have hmaj : Summable (fun n : ℕ ↦
      (1 / a) * |(ascPochhammer ℝ n).eval (a + 1) /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * (2 * x) ^ n|) :=
    (summable_abs_kummerM (a + 1) (add_natCast_ne_zero_of_pos hb) (2 * x)).mul_left (1 / a)
  refine hmaj.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
  have han : 0 ≤ (ascPochhammer ℝ n).eval a := ascPochhammer_eval_nonneg ha.le n
  have hbn : 0 < (ascPochhammer ℝ n).eval b := ascPochhammer_pos n b hb
  have ha1n : (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval (a + 1) :=
    ascPochhammer_eval_le_of_le ha.le (by linarith) n
  have hsum_le : ∑ j ∈ Finset.range n, (a + j)⁻¹ ≤ (n : ℝ) * (1 / a) := by
    calc ∑ j ∈ Finset.range n, (a + j)⁻¹
        ≤ ∑ _j ∈ Finset.range n, (1 / a) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [one_div]
          exact inv_anti₀ ha (by linarith [Nat.cast_nonneg (α := ℝ) j])
      _ = (n : ℝ) * (1 / a) := by simp
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range n, (a + j)⁻¹ :=
    Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hlhs : |(ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (a + j)⁻¹) * x ^ n| =
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (a + j)⁻¹) * |x| ^ n := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (div_nonneg han (by positivity)),
      abs_of_nonneg hsum_nonneg]
  have hrhs : |(ascPochhammer ℝ n).eval (a + 1) / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (2 * x) ^ n| =
      (ascPochhammer ℝ n).eval (a + 1) / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        ((2 : ℝ) ^ n * |x| ^ n) := by
    rw [abs_mul, abs_pow, abs_mul, abs_two, mul_pow,
      abs_of_nonneg (div_nonneg (ascPochhammer_eval_nonneg (by linarith) n) (by positivity))]
  rw [hlhs, hrhs]
  calc (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (a + j)⁻¹) * |x| ^ n
      ≤ (ascPochhammer ℝ n).eval (a + 1) / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
          ((2 : ℝ) ^ n * (1 / a)) * |x| ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (div_le_div_of_nonneg_right ha1n (by positivity))
            (hsum_le.trans (mul_le_mul_of_nonneg_right hn2 (by positivity)))
            hsum_nonneg (div_nonneg (ascPochhammer_eval_nonneg (by linarith) n) (by positivity)))
          (pow_nonneg (abs_nonneg x) n)
    _ = (1 / a) * ((ascPochhammer ℝ n).eval (a + 1) /
          ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * ((2 : ℝ) ^ n * |x| ^ n)) := by ring

/-- **First-parameter derivative of `Real.kummerM`** (`HasDerivAt` form) for `0 < a`, `0 < b`,
and `x : ℝ`. -/
theorem hasDerivAt_kummerM_fst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ kummerM u b x)
      (∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (a + j)⁻¹) * x ^ n) a := by
  let t : Set ℝ := Ioo (a / 2) (a + 1)
  let g : ℕ → ℝ → ℝ := fun n u ↦
    (ascPochhammer ℝ n).eval u / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n
  let g' : ℕ → ℝ → ℝ := fun n u ↦
    (ascPochhammer ℝ n).eval u / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
      (∑ j ∈ Finset.range n, (u + j)⁻¹) * x ^ n
  let maj : ℕ → ℝ := fun n ↦
    (2 / a) * |(ascPochhammer ℝ n).eval (a + 1) /
      ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * (2 * x) ^ n|
  have hmaj : Summable maj :=
    (summable_abs_kummerM (a + 1) (add_natCast_ne_zero_of_pos hb) (2 * x)).mul_left (2 / a)
  have ha_mem : a ∈ t := ⟨by linarith, by linarith⟩
  have hg_deriv (n : ℕ) (u : ℝ) (hu : u ∈ t) : HasDerivAt (g n) (g' n u) u := by
    have hu_pos : 0 < u := by linarith [hu.1]
    have hreg : ∀ j < n, u + j ≠ 0 := fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hd := (((hasDerivAt_ascPochhammer_eval hreg).div_const
      ((ascPochhammer ℝ n).eval b * (n ! : ℝ))).mul_const (x ^ n))
    refine hd.congr_deriv ?_
    dsimp only [g']
    ring
  have hg_bound (n : ℕ) (u : ℝ) (hu : u ∈ t) : ‖g' n u‖ ≤ maj n := by
    have hu_pos : 0 < u := by linarith [hu.1]
    have hbn : 0 < (ascPochhammer ℝ n).eval b := ascPochhammer_pos n b hb
    have hun : 0 ≤ (ascPochhammer ℝ n).eval u := ascPochhammer_eval_nonneg hu_pos.le n
    have hu_le : (ascPochhammer ℝ n).eval u ≤ (ascPochhammer ℝ n).eval (a + 1) :=
      ascPochhammer_eval_le_of_le hu_pos.le hu.2.le n
    have hsum_le : ∑ j ∈ Finset.range n, (u + j)⁻¹ ≤ (n : ℝ) * (2 / a) := by
      calc ∑ j ∈ Finset.range n, (u + j)⁻¹
          ≤ ∑ _j ∈ Finset.range n, (2 / a) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have ha2 : 0 < a / 2 := half_pos ha
            simpa only [one_div, inv_div] using
              inv_anti₀ ha2 (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) j])
        _ = (n : ℝ) * (2 / a) := by simp
    have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, (u + j)⁻¹ :=
      Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hlhs : ‖g' n u‖ =
        (ascPochhammer ℝ n).eval u / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
          (∑ j ∈ Finset.range n, (u + j)⁻¹) * |x| ^ n := by
      dsimp only [g']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (div_nonneg hun (by positivity)), abs_of_nonneg hsum_nn]
    have hrhs : maj n = (2 / a) *
        ((ascPochhammer ℝ n).eval (a + 1) / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
          ((2 : ℝ) ^ n * |x| ^ n)) := by
      dsimp only [maj]
      rw [abs_mul, abs_pow, abs_mul, abs_two, mul_pow,
        abs_of_nonneg (div_nonneg (ascPochhammer_eval_nonneg (by linarith) n) (by positivity))]
    rw [hlhs, hrhs]
    calc (ascPochhammer ℝ n).eval u / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
          (∑ j ∈ Finset.range n, (u + j)⁻¹) * |x| ^ n
        ≤ (ascPochhammer ℝ n).eval (a + 1) / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
            ((2 : ℝ) ^ n * (2 / a)) * |x| ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (div_le_div_of_nonneg_right hu_le (by positivity))
              (hsum_le.trans (mul_le_mul_of_nonneg_right hn2 (by positivity)))
              hsum_nn (div_nonneg (ascPochhammer_eval_nonneg (by linarith) n) (by positivity)))
            (pow_nonneg (abs_nonneg x) n)
      _ = (2 / a) * ((ascPochhammer ℝ n).eval (a + 1) /
            ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * ((2 : ℝ) ^ n * |x| ^ n)) := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hmaj isOpen_Ioo isPreconnected_Ioo hg_deriv
    hg_bound ha_mem (hasSum_kummerM_of_pos a hb x).summable ha_mem
  refine htsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  exact kummerM_eq_tsum_of_pos u hb x

/-- **First-parameter derivative of `Real.kummerM`** (`deriv` form) for `0 < a`, `0 < b`, and
`x : ℝ`. -/
theorem deriv_kummerM_fst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    deriv (fun u : ℝ ↦ kummerM u b x) a =
      ∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (a + j)⁻¹) * x ^ n :=
  (hasDerivAt_kummerM_fst ha hb x).deriv

/-- **First-parameter derivative of `Real.kummerM` in digamma form** (`HasDerivAt`) for `0 < a`,
`0 < b`, and `x : ℝ`. -/
theorem hasDerivAt_kummerM_fst_digamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ kummerM u b x)
      (∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (digamma (a + n) - digamma a) * x ^ n) a := by
  have hd := hasDerivAt_kummerM_fst ha hb x
  have hfun : (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * (∑ j ∈ Finset.range n, (a + j)⁻¹) * x ^ n) =
      fun n : ℕ ↦ (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * (digamma (a + n) - digamma a) * x ^ n := by
    ext n; rw [sum_inv_add_eq_digamma_sub ha n]
  rwa [← hfun]

/-- **First-parameter derivative of `Real.kummerM` in digamma form** (`deriv`) for `0 < a`,
`0 < b`, and `x : ℝ`. -/
theorem deriv_kummerM_fst_eq_tsum_digamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    deriv (fun u : ℝ ↦ kummerM u b x) a =
      ∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (digamma (a + n) - digamma a) * x ^ n :=
  (hasDerivAt_kummerM_fst_digamma ha hb x).deriv

/-- Absolute summability of the second-parameter derivative series of `Real.kummerM` for
`a : ℝ` and `0 < b`. -/
theorem summable_abs_kummerM_deriv_snd (a : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Summable (fun n : ℕ ↦
      |(ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (b + j)⁻¹) * x ^ n|) := by
  have hmaj : Summable (fun n : ℕ ↦
      (1 / b) * |(ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * (2 * x) ^ n|) :=
    (summable_abs_kummerM a (add_natCast_ne_zero_of_pos hb) (2 * x)).mul_left (1 / b)
  refine hmaj.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
  have hsum_le : ∑ j ∈ Finset.range n, (b + j)⁻¹ ≤ (n : ℝ) * (1 / b) := by
    calc ∑ j ∈ Finset.range n, (b + j)⁻¹
        ≤ ∑ _j ∈ Finset.range n, (1 / b) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [one_div]
          exact inv_anti₀ hb (by linarith [Nat.cast_nonneg (α := ℝ) j])
      _ = (n : ℝ) * (1 / b) := by simp
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, (b + j)⁻¹ :=
    Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hsum_nn, abs_mul, abs_pow, abs_mul, abs_two,
    mul_pow]
  calc |(ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ))| *
        (∑ j ∈ Finset.range n, (b + j)⁻¹) * |x| ^ n
      ≤ |(ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ))| *
          ((2 : ℝ) ^ n * (1 / b)) * |x| ^ n := by
        gcongr
        exact hsum_le.trans (mul_le_mul_of_nonneg_right hn2 (by positivity))
    _ = (1 / b) * (|(ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ))| *
          ((2 : ℝ) ^ n * |x| ^ n)) := by ring

/-- **Second-parameter derivative of `Real.kummerM`** (`HasDerivAt` form) for `a : ℝ`, `0 < b`,
and `x : ℝ`. -/
theorem hasDerivAt_kummerM_snd (a : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun v : ℝ ↦ kummerM a v x)
      (-(∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (b + j)⁻¹) * x ^ n)) b := by
  let t : Set ℝ := Ioo (b / 2) (b + 1)
  let g : ℕ → ℝ → ℝ := fun n v ↦
    (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval v * (n ! : ℝ)) * x ^ n
  let g' : ℕ → ℝ → ℝ := fun n v ↦
    -((ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval v * (n ! : ℝ)) *
      (∑ j ∈ Finset.range n, (v + j)⁻¹) * x ^ n)
  let maj : ℕ → ℝ := fun n ↦
    (2 / b) * |(ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval (b / 2) * (n ! : ℝ)) * (2 * x) ^ n|
  have hb2 : 0 < b / 2 := half_pos hb
  have hmaj : Summable maj :=
    (summable_abs_kummerM a (add_natCast_ne_zero_of_pos hb2) (2 * x)).mul_left (2 / b)
  have hb_mem : b ∈ t := ⟨by linarith, by linarith⟩
  have hg_deriv (n : ℕ) (v : ℝ) (hv : v ∈ t) : HasDerivAt (g n) (g' n v) v := by
    have hv_pos : 0 < v := by linarith [hv.1]
    have hreg : ∀ j < n, v + j ≠ 0 := fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hconst := ((hasDerivAt_inv_ascPochhammer_eval hreg).const_mul
      ((ascPochhammer ℝ n).eval a / (n ! : ℝ) * x ^ n))
    refine (hconst.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · dsimp only [g]; rw [div_eq_mul_inv, mul_inv]; ring
    · dsimp only [g']; ring
  have hg_bound (n : ℕ) (v : ℝ) (hv : v ∈ t) : ‖g' n v‖ ≤ maj n := by
    have hv_pos : 0 < v := by linarith [hv.1]
    have hb2_pos : 0 < (ascPochhammer ℝ n).eval (b / 2) := ascPochhammer_pos n (b / 2) hb2
    have hv_pos_p : 0 < (ascPochhammer ℝ n).eval v := ascPochhammer_pos n v hv_pos
    have hle_p : (ascPochhammer ℝ n).eval (b / 2) ≤ (ascPochhammer ℝ n).eval v :=
      ascPochhammer_eval_le_of_le hb2.le hv.1.le n
    have hsum_le : ∑ j ∈ Finset.range n, (v + j)⁻¹ ≤ (n : ℝ) * (2 / b) := by
      calc ∑ j ∈ Finset.range n, (v + j)⁻¹
          ≤ ∑ _j ∈ Finset.range n, (2 / b) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simpa only [one_div, inv_div] using
              inv_anti₀ hb2 (by linarith [hv.1, Nat.cast_nonneg (α := ℝ) j])
        _ = (n : ℝ) * (2 / b) := by simp
    have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, (v + j)⁻¹ :=
      Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hcoeff_le : |(ascPochhammer ℝ n).eval a| / ((ascPochhammer ℝ n).eval v * (n ! : ℝ)) ≤
        |(ascPochhammer ℝ n).eval a| / ((ascPochhammer ℝ n).eval (b / 2) * (n ! : ℝ)) := by
      gcongr
    dsimp only [g', maj]
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_div,
      abs_of_pos (mul_pos hv_pos_p (by positivity)), abs_of_nonneg hsum_nn, abs_pow,
      abs_mul, abs_div, abs_of_pos (mul_pos hb2_pos (by positivity)), abs_pow, abs_mul, abs_two,
      mul_pow]
    calc |(ascPochhammer ℝ n).eval a| / ((ascPochhammer ℝ n).eval v * (n ! : ℝ)) *
          (∑ j ∈ Finset.range n, (v + j)⁻¹) * |x| ^ n
        ≤ |(ascPochhammer ℝ n).eval a| / ((ascPochhammer ℝ n).eval (b / 2) * (n ! : ℝ)) *
            ((2 : ℝ) ^ n * (2 / b)) * |x| ^ n := by
          gcongr
          exact hsum_le.trans (mul_le_mul_of_nonneg_right hn2 (by positivity))
      _ = (2 / b) * (|(ascPochhammer ℝ n).eval a| /
            ((ascPochhammer ℝ n).eval (b / 2) * (n ! : ℝ)) * ((2 : ℝ) ^ n * |x| ^ n)) := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hmaj isOpen_Ioo isPreconnected_Ioo hg_deriv
    hg_bound hb_mem (hasSum_kummerM_of_pos a hb x).summable hb_mem
  have hev : (fun v : ℝ ↦ kummerM a v x) =ᶠ[𝓝 b] fun v : ℝ ↦ ∑' n : ℕ, g n v := by
    filter_upwards [isOpen_Ioo.mem_nhds hb_mem] with v hv
    exact kummerM_eq_tsum_of_pos a (by linarith [hv.1]) x
  refine (htsum.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [g']
  rw [tsum_neg]

/-- **Second-parameter derivative of `Real.kummerM`** (`deriv` form) for `a : ℝ`, `0 < b`, and
`x : ℝ`. -/
theorem deriv_kummerM_snd (a : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    deriv (fun v : ℝ ↦ kummerM a v x) b =
      -(∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (b + j)⁻¹) * x ^ n) :=
  (hasDerivAt_kummerM_snd a hb x).deriv

/-- **Second-parameter derivative of `Real.kummerM` in digamma form** (`HasDerivAt`) for
`a : ℝ`, `0 < b`, and `x : ℝ`. -/
theorem hasDerivAt_kummerM_snd_digamma (a : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun v : ℝ ↦ kummerM a v x)
      (-(∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (digamma (b + n) - digamma b) * x ^ n)) b := by
  have hd := hasDerivAt_kummerM_snd a hb x
  have hfun : (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * (∑ j ∈ Finset.range n, (b + j)⁻¹) * x ^ n) =
      fun n : ℕ ↦ (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * (digamma (b + n) - digamma b) * x ^ n := by
    ext n; rw [sum_inv_add_eq_digamma_sub hb n]
  rwa [← hfun]

/-- **Second-parameter derivative of `Real.kummerM` in digamma form** (`deriv`) for `a : ℝ`,
`0 < b`, and `x : ℝ`. -/
theorem deriv_kummerM_snd_eq_tsum_digamma (a : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    deriv (fun v : ℝ ↦ kummerM a v x) b =
      -(∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
        (digamma (b + n) - digamma b) * x ^ n) :=
  (hasDerivAt_kummerM_snd_digamma a hb x).deriv

/-! ### Quotient derivative signs via monotone likelihood ratio -/

private theorem sum_diag_antisymmetrize (f : ℕ → ℕ → ℝ) (hf : ∀ n : ℕ, f n n = 0) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, f n m =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range n, (f n m + f m n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih, hf N, add_zero]
    ring

/-- **Discrete Chebyshev antisymmetrization identity** for weighted partial sums. -/
theorem sum_mul_sub_sum_mul_eq_sum_range_lt (p q H : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, p n * H n) * (∑ m ∈ Finset.range N, q m) -
        (∑ n ∈ Finset.range N, p n) * (∑ m ∈ Finset.range N, q m * H m) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range n, (p n * q m - p m * q n) * (H n - H m) := by
  have h1 : (∑ n ∈ Finset.range N, p n * H n) * (∑ m ∈ Finset.range N, q m) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, p n * q m * H n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have h2 : (∑ n ∈ Finset.range N, p n) * (∑ m ∈ Finset.range N, q m * H m) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, p n * q m * H m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have h3 : (∑ n ∈ Finset.range N,
      ((∑ m ∈ Finset.range N, p n * q m * H n) - ∑ m ∈ Finset.range N, p n * q m * H m)) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, p n * q m * (H n - H m) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h3, sum_diag_antisymmetrize (fun n m ↦ p n * q m * (H n - H m)) (fun n ↦ by simp)]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Pochhammer cross-ratio inequality**: for `0 ≤ u ≤ v` and `m ≤ n`,
`(u)_n * (v)_m ≤ (u)_m * (v)_n`. -/
theorem ascPochhammer_mul_le_mul {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) {m n : ℕ} (hmn : m ≤ n) :
    (ascPochhammer ℝ n).eval u * (ascPochhammer ℝ m).eval v ≤
      (ascPochhammer ℝ m).eval u * (ascPochhammer ℝ n).eval v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hb0 : 0 ≤ (ascPochhammer ℝ m).eval u * (ascPochhammer ℝ (m + k)).eval v :=
      mul_nonneg (ascPochhammer_eval_nonneg hu _) (ascPochhammer_eval_nonneg (hu.trans huv) _)
    have hr : 0 ≤ u + (m + k : ℕ) := by positivity
    calc (ascPochhammer ℝ (m + k)).eval u * (u + (m + k : ℕ)) * (ascPochhammer ℝ m).eval v
        = ((ascPochhammer ℝ (m + k)).eval u * (ascPochhammer ℝ m).eval v) *
            (u + (m + k : ℕ)) := by ring
      _ ≤ ((ascPochhammer ℝ m).eval u * (ascPochhammer ℝ (m + k)).eval v) *
            (v + (m + k : ℕ)) := mul_le_mul (ih (Nat.le_add_right m k)) (by linarith) hr hb0
      _ = (ascPochhammer ℝ m).eval u *
            ((ascPochhammer ℝ (m + k)).eval v * (v + (m + k : ℕ))) := by ring

private theorem sum_inv_add_nonneg_diff {a : ℝ} (ha : 0 < a) {m n : ℕ} (hmn : m ≤ n) :
    0 ≤ ∑ j ∈ Finset.range n, (a + j)⁻¹ - ∑ j ∈ Finset.range m, (a + j)⁻¹ := by
  have hsub : ∑ j ∈ Finset.range m, (a + j)⁻¹ ≤ ∑ j ∈ Finset.range n, (a + j)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun j _ _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  linarith

private theorem sum_range_double_ge_one_zero {F : ℕ → ℕ → ℝ} (hF : ∀ n m, m < n → 0 ≤ F n m)
    {N : ℕ} (hN : 2 ≤ N) :
    F 1 0 ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range n, F n m := by
  have h1N : 1 ∈ Finset.range N := Finset.mem_range.mpr hN
  have h01 : 0 ∈ Finset.range 1 := Finset.mem_range.mpr one_pos
  have hinner : F 1 0 ≤ ∑ m ∈ Finset.range 1, F 1 m :=
    Finset.single_le_sum (fun m hm ↦ hF 1 m (Finset.mem_range.mp hm)) h01
  have houter : ∑ m ∈ Finset.range 1, F 1 m ≤
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range n, F n m :=
    Finset.single_le_sum (fun n _ ↦ Finset.sum_nonneg fun m hm ↦
      hF n m (Finset.mem_range.mp hm)) h1N
  exact hinner.trans houter

/-- Strict positivity of the first-parameter derivative of `u ↦ Real.kummerM u c₁ x /
Real.kummerM u c₂ x` when `0 < x`, `0 < a`, and `0 < c₁ < c₂`. -/
theorem deriv_kummerM_div_fst_pos_of_lt {x a c₁ c₂ : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hc₁ : 0 < c₁) (hcc : c₁ < c₂) :
    0 < deriv (fun u : ℝ ↦ kummerM u c₁ x / kummerM u c₂ x) a := by
  have hc₂ : 0 < c₂ := hc₁.trans hcc
  have hf := hasDerivAt_kummerM_fst ha hc₁ x
  have hg := hasDerivAt_kummerM_fst ha hc₂ x
  have hf_pos : 0 < kummerM a c₁ x := kummerM_pos_of_nonneg ha.le hc₁ hx.le
  have hg_pos : 0 < kummerM a c₂ x := kummerM_pos_of_nonneg ha.le hc₂ hx.le
  have hderiv : deriv (fun u : ℝ ↦ kummerM u c₁ x / kummerM u c₂ x) a = _ :=
    (hf.div hg hg_pos.ne').deriv
  rw [hderiv]
  refine div_pos ?_ (sq_pos_of_pos hg_pos)
  let p : ℕ → ℝ := fun n ↦
    (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c₁ * (n ! : ℝ)) * x ^ n
  let q : ℕ → ℝ := fun n ↦
    (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c₂ * (n ! : ℝ)) * x ^ n
  let H : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, (a + j)⁻¹
  let S : ℕ → ℝ := fun N ↦
    (∑ n ∈ Finset.range N, p n * H n) * (∑ m ∈ Finset.range N, q m) -
      (∑ n ∈ Finset.range N, p n) * (∑ m ∈ Finset.range N, q m * H m)
  have hpH_sum : Summable (fun n ↦ p n * H n) := by
    have hs := summable_abs_kummerM_deriv_fst ha hc₁ x
    refine Summable.of_norm (hs.congr fun n ↦ ?_)
    dsimp only [p, H]
    rw [Real.norm_eq_abs]; congr 1; ring
  have hqH_sum : Summable (fun n ↦ q n * H n) := by
    have hs := summable_abs_kummerM_deriv_fst ha hc₂ x
    refine Summable.of_norm (hs.congr fun n ↦ ?_)
    dsimp only [q, H]
    rw [Real.norm_eq_abs]; congr 1; ring
  have hp_sum : Summable p := (hasSum_kummerM_of_pos a hc₁ x).summable
  have hq_sum : Summable q := (hasSum_kummerM_of_pos a hc₂ x).summable
  have hS_lim : Tendsto S atTop (𝓝 ((∑' n, p n * H n) * (∑' m, q m) -
      (∑' n, p n) * (∑' m, q m * H m))) :=
    ((hpH_sum.hasSum.tendsto_sum_nat.mul hq_sum.hasSum.tendsto_sum_nat).sub
      (hp_sum.hasSum.tendsto_sum_nat.mul hqH_sum.hasSum.tendsto_sum_nat))
  have hF_nonneg : ∀ n m, m < n → 0 ≤ (p n * q m - p m * q n) * (H n - H m) := by
    intro n m hmn
    have hH : 0 ≤ H n - H m := sum_inv_add_nonneg_diff ha hmn.le
    have hnum : 0 ≤ p n * q m - p m * q n := by
      have hc1n : 0 < (ascPochhammer ℝ n).eval c₁ := ascPochhammer_pos n c₁ hc₁
      have hc2n : 0 < (ascPochhammer ℝ n).eval c₂ := ascPochhammer_pos n c₂ hc₂
      have hc1m : 0 < (ascPochhammer ℝ m).eval c₁ := ascPochhammer_pos m c₁ hc₁
      have hc2m : 0 < (ascPochhammer ℝ m).eval c₂ := ascPochhammer_pos m c₂ hc₂
      have han : 0 ≤ (ascPochhammer ℝ n).eval a := ascPochhammer_eval_nonneg ha.le n
      have ham : 0 ≤ (ascPochhammer ℝ m).eval a := ascPochhammer_eval_nonneg ha.le m
      have hcross := ascPochhammer_mul_le_mul hc₁.le hcc.le hmn.le
      have heq : p n * q m - p m * q n =
          ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ m).eval a * x ^ (n + m) /
            ((ascPochhammer ℝ n).eval c₁ * (ascPochhammer ℝ n).eval c₂ *
              (ascPochhammer ℝ m).eval c₁ * (ascPochhammer ℝ m).eval c₂ *
              (n ! : ℝ) * (m ! : ℝ))) *
            ((ascPochhammer ℝ n).eval c₂ * (ascPochhammer ℝ m).eval c₁ -
              (ascPochhammer ℝ m).eval c₂ * (ascPochhammer ℝ n).eval c₁) := by
        dsimp only [p, q]
        rw [pow_add]
        field_simp [hc1n.ne', hc2n.ne', hc1m.ne', hc2m.ne']
      rw [heq]
      refine mul_nonneg (by positivity) ?_
      linarith
    exact mul_nonneg hnum hH
  have h10 : (p 1 * q 0 - p 0 * q 1) * (H 1 - H 0) = x * (c₂ - c₁) / (c₁ * c₂) := by
    dsimp only [p, q, H]
    simp only [ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, Finset.range_zero, Finset.sum_empty,
      Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, sub_zero]
    field_simp [ha.ne', hc₁.ne', hc₂.ne']
  have hS_ge : ∀ N : ℕ, 2 ≤ N → x * (c₂ - c₁) / (c₁ * c₂) ≤ S N := fun N hN ↦ by
    dsimp only [S]
    rw [sum_mul_sub_sum_mul_eq_sum_range_lt, ← h10]
    exact sum_range_double_ge_one_zero hF_nonneg hN
  have hlim_ge : x * (c₂ - c₁) / (c₁ * c₂) ≤
      (∑' n, p n * H n) * (∑' m, q m) - (∑' n, p n) * (∑' m, q m * H m) :=
    ge_of_tendsto hS_lim (eventually_atTop.mpr ⟨2, hS_ge⟩)
  have hpos_lb : 0 < x * (c₂ - c₁) / (c₁ * c₂) := div_pos (mul_pos hx (sub_pos.mpr hcc))
    (mul_pos hc₁ hc₂)
  have hrew1 : (∑' n : ℕ, (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval c₁ * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (a + j)⁻¹) * x ^ n) = ∑' n, p n * H n := by
    refine tsum_congr fun n ↦ ?_; dsimp only [p, H]; ring
  have hrew2 : (∑' n : ℕ, (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval c₂ * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (a + j)⁻¹) * x ^ n) = ∑' m, q m * H m := by
    refine tsum_congr fun n ↦ ?_; dsimp only [q, H]; ring
  have hrew3 : kummerM a c₁ x = ∑' n, p n := kummerM_eq_tsum_of_pos a hc₁ x
  have hrew4 : kummerM a c₂ x = ∑' m, q m := kummerM_eq_tsum_of_pos a hc₂ x
  rw [hrew1, hrew2, hrew3, hrew4]
  exact lt_of_lt_of_le hpos_lb hlim_ge

/-- Strict negativity of the first-parameter derivative of
`u ↦ Real.kummerM u c₁ x / Real.kummerM u c₂ x` when `0 < x`, `0 < a`, and `0 < c₂ < c₁`. -/
theorem deriv_kummerM_div_fst_neg_of_lt {x a c₁ c₂ : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hc₂ : 0 < c₂) (hcc : c₂ < c₁) :
    deriv (fun u : ℝ ↦ kummerM u c₁ x / kummerM u c₂ x) a < 0 := by
  have hc₁ : 0 < c₁ := hc₂.trans hcc
  have hf := hasDerivAt_kummerM_fst ha hc₁ x
  have hg := hasDerivAt_kummerM_fst ha hc₂ x
  have hf_pos : 0 < kummerM a c₁ x := kummerM_pos_of_nonneg ha.le hc₁ hx.le
  have hg_pos : 0 < kummerM a c₂ x := kummerM_pos_of_nonneg ha.le hc₂ hx.le
  have hswap := deriv_kummerM_div_fst_pos_of_lt hx ha hc₂ hcc
  have hderiv_swap : deriv (fun u : ℝ ↦ kummerM u c₂ x / kummerM u c₁ x) a = _ :=
    (hg.div hf hf_pos.ne').deriv
  have hderiv : deriv (fun u : ℝ ↦ kummerM u c₁ x / kummerM u c₂ x) a = _ :=
    (hf.div hg hg_pos.ne').deriv
  rw [hderiv_swap] at hswap
  rw [hderiv]
  have hnum_pos : 0 <
      (∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c₂ * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (a + j)⁻¹) * x ^ n) * kummerM a c₁ x -
      kummerM a c₂ x *
      (∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c₁ * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (a + j)⁻¹) * x ^ n) := by
    by_contra hle
    push Not at hle
    have := div_nonpos_of_nonpos_of_nonneg hle (sq_nonneg (kummerM a c₁ x))
    linarith
  refine div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hg_pos)

/-- **First-parameter Kummer quotient derivative sign**: for `0 < x`, `0 < a`, `0 < c₁`, and
`0 < c₂`, `Real.sign (deriv (fun u ↦ Real.kummerM u c₁ x / Real.kummerM u c₂ x) a) =`
`Real.sign (c₂ - c₁)`. -/
theorem sign_deriv_kummerM_div_fst {x a c₁ c₂ : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    sign (deriv (fun u : ℝ ↦ kummerM u c₁ x / kummerM u c₂ x) a) = sign (c₂ - c₁) := by
  rcases lt_trichotomy c₁ c₂ with hcc | rfl | hcc
  · rw [sign_of_pos (deriv_kummerM_div_fst_pos_of_lt hx ha hc₁ hcc),
      sign_of_pos (sub_pos.mpr hcc)]
  · have hconst : (fun u : ℝ ↦ kummerM u c₁ x / kummerM u c₁ x) =ᶠ[𝓝 a] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ha] with u hu
      have hpos : kummerM u c₁ x ≠ 0 := (kummerM_pos_of_nonneg (le_of_lt hu) hc₁ hx.le).ne'
      exact div_self hpos
    rw [hconst.deriv_eq, deriv_const, sub_self, sign_zero]
  · rw [sign_of_neg (deriv_kummerM_div_fst_neg_of_lt hx ha hc₂ hcc),
      sign_of_neg (sub_neg.mpr hcc)]

/-- Strict monotonicity of `u ↦ Real.kummerM u c₁ x / Real.kummerM u c₂ x` on `(0, ∞)` when
`0 < x` and `0 < c₁ < c₂`. -/
theorem strictMonoOn_kummerM_div_fst {x c₁ c₂ : ℝ} (hx : 0 < x) (hc₁ : 0 < c₁)
    (hcc : c₁ < c₂) :
    StrictMonoOn (fun u : ℝ ↦ kummerM u c₁ x / kummerM u c₂ x) (Ioi 0) := by
  have hc₂ : 0 < c₂ := hc₁.trans hcc
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro u hu
    have hu' : 0 < u := hu
    have hpos : kummerM u c₂ x ≠ 0 := (kummerM_pos_of_nonneg hu'.le hc₂ hx.le).ne'
    exact ((hasDerivAt_kummerM_fst hu' hc₁ x).div (hasDerivAt_kummerM_fst hu' hc₂ x)
      hpos).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    exact deriv_kummerM_div_fst_pos_of_lt hx hu hc₁ hcc

/-- Strict positivity of the second-parameter derivative of `v ↦ Real.kummerM a₁ v x /
Real.kummerM a₂ v x` when `0 < x`, `0 < a₁ < a₂`, and `0 < c`. -/
theorem deriv_kummerM_div_snd_pos_of_lt {x a₁ a₂ c : ℝ} (hx : 0 < x) (ha₁ : 0 < a₁)
    (haa : a₁ < a₂) (hc : 0 < c) :
    0 < deriv (fun v : ℝ ↦ kummerM a₁ v x / kummerM a₂ v x) c := by
  have ha₂ : 0 < a₂ := ha₁.trans haa
  have hf := hasDerivAt_kummerM_snd a₁ hc x
  have hg := hasDerivAt_kummerM_snd a₂ hc x
  have hf_pos : 0 < kummerM a₁ c x := kummerM_pos_of_nonneg ha₁.le hc hx.le
  have hg_pos : 0 < kummerM a₂ c x := kummerM_pos_of_nonneg ha₂.le hc hx.le
  have hderiv : deriv (fun v : ℝ ↦ kummerM a₁ v x / kummerM a₂ v x) c = _ :=
    (hf.div hg hg_pos.ne').deriv
  rw [hderiv]
  refine div_pos ?_ (sq_pos_of_pos hg_pos)
  let p : ℕ → ℝ := fun n ↦
    (ascPochhammer ℝ n).eval a₁ / ((ascPochhammer ℝ n).eval c * (n ! : ℝ)) * x ^ n
  let q : ℕ → ℝ := fun n ↦
    (ascPochhammer ℝ n).eval a₂ / ((ascPochhammer ℝ n).eval c * (n ! : ℝ)) * x ^ n
  let H : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, (c + j)⁻¹
  let T : ℕ → ℝ := fun N ↦
    (∑ m ∈ Finset.range N, q m * H m) * (∑ n ∈ Finset.range N, p n) -
      (∑ m ∈ Finset.range N, q m) * (∑ n ∈ Finset.range N, p n * H n)
  have hpH_sum : Summable (fun n ↦ p n * H n) := by
    have hs := summable_abs_kummerM_deriv_snd a₁ hc x
    refine Summable.of_norm (hs.congr fun n ↦ ?_)
    dsimp only [p, H]
    rw [Real.norm_eq_abs]; congr 1; ring
  have hqH_sum : Summable (fun n ↦ q n * H n) := by
    have hs := summable_abs_kummerM_deriv_snd a₂ hc x
    refine Summable.of_norm (hs.congr fun n ↦ ?_)
    dsimp only [q, H]
    rw [Real.norm_eq_abs]; congr 1; ring
  have hp_sum : Summable p := (hasSum_kummerM_of_pos a₁ hc x).summable
  have hq_sum : Summable q := (hasSum_kummerM_of_pos a₂ hc x).summable
  have hT_lim : Tendsto T atTop (𝓝 ((∑' m, q m * H m) * (∑' n, p n) -
      (∑' m, q m) * (∑' n, p n * H n))) :=
    ((hqH_sum.hasSum.tendsto_sum_nat.mul hp_sum.hasSum.tendsto_sum_nat).sub
      (hq_sum.hasSum.tendsto_sum_nat.mul hpH_sum.hasSum.tendsto_sum_nat))
  have hF_nonneg : ∀ n m, m < n → 0 ≤ (q n * p m - q m * p n) * (H n - H m) := by
    intro n m hmn
    have hH : 0 ≤ H n - H m := sum_inv_add_nonneg_diff hc hmn.le
    have hnum : 0 ≤ q n * p m - q m * p n := by
      have hcn : 0 < (ascPochhammer ℝ n).eval c := ascPochhammer_pos n c hc
      have hcm : 0 < (ascPochhammer ℝ m).eval c := ascPochhammer_pos m c hc
      have hcross := ascPochhammer_mul_le_mul ha₁.le haa.le hmn.le
      have heq : q n * p m - q m * p n =
          (x ^ (n + m) / ((ascPochhammer ℝ n).eval c * (ascPochhammer ℝ m).eval c *
            (n ! : ℝ) * (m ! : ℝ))) *
            ((ascPochhammer ℝ m).eval a₁ * (ascPochhammer ℝ n).eval a₂ -
              (ascPochhammer ℝ n).eval a₁ * (ascPochhammer ℝ m).eval a₂) := by
        dsimp only [p, q]
        rw [pow_add]
        field_simp [hcn.ne', hcm.ne']
      rw [heq]
      refine mul_nonneg (by positivity) ?_
      linarith
    exact mul_nonneg hnum hH
  have h10 : (q 1 * p 0 - q 0 * p 1) * (H 1 - H 0) = x * (a₂ - a₁) / c ^ 2 := by
    dsimp only [p, q, H]
    simp only [ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, Finset.range_zero, Finset.sum_empty,
      Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, sub_zero]
    field_simp [hc.ne']
  have hT_ge : ∀ N : ℕ, 2 ≤ N → x * (a₂ - a₁) / c ^ 2 ≤ T N := fun N hN ↦ by
    dsimp only [T]
    rw [sum_mul_sub_sum_mul_eq_sum_range_lt, ← h10]
    exact sum_range_double_ge_one_zero hF_nonneg hN
  have hlim_ge : x * (a₂ - a₁) / c ^ 2 ≤
      (∑' m, q m * H m) * (∑' n, p n) - (∑' m, q m) * (∑' n, p n * H n) :=
    ge_of_tendsto hT_lim (eventually_atTop.mpr ⟨2, hT_ge⟩)
  have hpos_lb : 0 < x * (a₂ - a₁) / c ^ 2 :=
    div_pos (mul_pos hx (sub_pos.mpr haa)) (sq_pos_of_pos hc)
  have hrew1 : (∑' n : ℕ, (ascPochhammer ℝ n).eval a₁ /
        ((ascPochhammer ℝ n).eval c * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (c + j)⁻¹) * x ^ n) = ∑' n, p n * H n := by
    refine tsum_congr fun n ↦ ?_; dsimp only [p, H]; ring
  have hrew2 : (∑' n : ℕ, (ascPochhammer ℝ n).eval a₂ /
        ((ascPochhammer ℝ n).eval c * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (c + j)⁻¹) * x ^ n) = ∑' m, q m * H m := by
    refine tsum_congr fun n ↦ ?_; dsimp only [q, H]; ring
  have hrew3 : kummerM a₁ c x = ∑' n, p n := kummerM_eq_tsum_of_pos a₁ hc x
  have hrew4 : kummerM a₂ c x = ∑' m, q m := kummerM_eq_tsum_of_pos a₂ hc x
  rw [hrew1, hrew2, hrew3, hrew4]
  have hnum_eq : (-(∑' n, p n * H n)) * (∑' m, q m) - (∑' n, p n) * (-(∑' m, q m * H m)) =
      (∑' m, q m * H m) * (∑' n, p n) - (∑' m, q m) * (∑' n, p n * H n) := by ring
  rw [hnum_eq]
  exact lt_of_lt_of_le hpos_lb hlim_ge

/-- Strict negativity of the second-parameter derivative of
`v ↦ Real.kummerM a₁ v x / Real.kummerM a₂ v x` when `0 < x`, `0 < a₂ < a₁`, and `0 < c`. -/
theorem deriv_kummerM_div_snd_neg_of_lt {x a₁ a₂ c : ℝ} (hx : 0 < x) (ha₂ : 0 < a₂)
    (haa : a₂ < a₁) (hc : 0 < c) :
    deriv (fun v : ℝ ↦ kummerM a₁ v x / kummerM a₂ v x) c < 0 := by
  have ha₁ : 0 < a₁ := ha₂.trans haa
  have hf := hasDerivAt_kummerM_snd a₁ hc x
  have hg := hasDerivAt_kummerM_snd a₂ hc x
  have hf_pos : 0 < kummerM a₁ c x := kummerM_pos_of_nonneg ha₁.le hc hx.le
  have hg_pos : 0 < kummerM a₂ c x := kummerM_pos_of_nonneg ha₂.le hc hx.le
  have hswap := deriv_kummerM_div_snd_pos_of_lt hx ha₂ haa hc
  have hderiv_swap : deriv (fun v : ℝ ↦ kummerM a₂ v x / kummerM a₁ v x) c = _ :=
    (hg.div hf hf_pos.ne').deriv
  have hderiv : deriv (fun v : ℝ ↦ kummerM a₁ v x / kummerM a₂ v x) c = _ :=
    (hf.div hg hg_pos.ne').deriv
  rw [hderiv_swap] at hswap
  rw [hderiv]
  have hnum_pos : 0 <
      (-(∑' n : ℕ, (ascPochhammer ℝ n).eval a₂ / ((ascPochhammer ℝ n).eval c * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (c + j)⁻¹) * x ^ n)) * kummerM a₁ c x -
      kummerM a₂ c x *
      (-(∑' n : ℕ, (ascPochhammer ℝ n).eval a₁ / ((ascPochhammer ℝ n).eval c * (n ! : ℝ)) *
        (∑ j ∈ Finset.range n, (c + j)⁻¹) * x ^ n)) := by
    by_contra hle
    push Not at hle
    have := div_nonpos_of_nonpos_of_nonneg hle (sq_nonneg (kummerM a₁ c x))
    linarith
  refine div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hg_pos)

/-- **Second-parameter Kummer quotient derivative sign**: for `0 < x`, `0 < a₁`, `0 < a₂`, and
`0 < c`, `Real.sign (deriv (fun v ↦ Real.kummerM a₁ v x / Real.kummerM a₂ v x) c) =`
`Real.sign (a₂ - a₁)`. -/
theorem sign_deriv_kummerM_div_snd {x a₁ a₂ c : ℝ} (hx : 0 < x) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hc : 0 < c) :
    sign (deriv (fun v : ℝ ↦ kummerM a₁ v x / kummerM a₂ v x) c) = sign (a₂ - a₁) := by
  rcases lt_trichotomy a₁ a₂ with haa | rfl | haa
  · rw [sign_of_pos (deriv_kummerM_div_snd_pos_of_lt hx ha₁ haa hc),
      sign_of_pos (sub_pos.mpr haa)]
  · have hconst : (fun v : ℝ ↦ kummerM a₁ v x / kummerM a₁ v x) =ᶠ[𝓝 c] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hc] with v hv
      have hpos : kummerM a₁ v x ≠ 0 := (kummerM_pos_of_nonneg ha₁.le hv hx.le).ne'
      exact div_self hpos
    rw [hconst.deriv_eq, deriv_const, sub_self, sign_zero]
  · rw [sign_of_neg (deriv_kummerM_div_snd_neg_of_lt hx ha₂ haa hc),
      sign_of_neg (sub_neg.mpr haa)]

/-- Strict monotonicity of `v ↦ Real.kummerM a₁ v x / Real.kummerM a₂ v x` on `(0, ∞)` when
`0 < x` and `0 < a₁ < a₂`. -/
theorem strictMonoOn_kummerM_div_snd {x a₁ a₂ : ℝ} (hx : 0 < x) (ha₁ : 0 < a₁)
    (haa : a₁ < a₂) :
    StrictMonoOn (fun v : ℝ ↦ kummerM a₁ v x / kummerM a₂ v x) (Ioi 0) := by
  have ha₂ : 0 < a₂ := ha₁.trans haa
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro v hv
    have hv' : 0 < v := hv
    have hpos : kummerM a₂ v x ≠ 0 := (kummerM_pos_of_nonneg ha₂.le hv' hx.le).ne'
    exact ((hasDerivAt_kummerM_snd a₁ hv' x).div (hasDerivAt_kummerM_snd a₂ hv' x)
      hpos).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ioi] at hv
    exact deriv_kummerM_div_snd_pos_of_lt hx ha₁ haa hv

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for first-parameter Kummer quotient monotonicity:
`deriv (fun u ↦ Real.kummerM u 2 1 / Real.kummerM u 3 1) 1 > 0`. -/
theorem deriv_kummerM_div_fst_one_two_three_pos :
    0 < deriv (fun u : ℝ ↦ kummerM u 2 1 / kummerM u 3 1) 1 :=
  deriv_kummerM_div_fst_pos_of_lt one_pos one_pos (by norm_num) (by norm_num)

/-- Non-vacuity witness for second-parameter Kummer quotient monotonicity:
`deriv (fun v ↦ Real.kummerM 1 v 1 / Real.kummerM 2 v 1) 3 > 0`. -/
theorem deriv_kummerM_div_snd_one_two_three_pos :
    0 < deriv (fun v : ℝ ↦ kummerM 1 v 1 / kummerM 2 v 1) 3 :=
  deriv_kummerM_div_snd_pos_of_lt one_pos one_pos (by norm_num) (by norm_num)

/-- Concrete evaluation of `deriv (fun u ↦ Real.Gamma u / Real.Gamma (u + 1)) 1 = -1`. -/
theorem deriv_Gamma_div_Gamma_add_one_one :
    deriv (fun u : ℝ ↦ Gamma u / Gamma (u + 1)) 1 = -1 := by
  rw [deriv_Gamma_div_Gamma_add one_pos (by norm_num)]
  have h11 : (1 + 1 : ℝ) = 2 := by norm_num
  have h2 : digamma 2 = digamma 1 + 1 := by
    simpa [h11] using digamma_apply_add_one (x := (1 : ℝ)) (fun m h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [h11, Gamma_one, Gamma_two, h2]
  ring

/-- Concrete derivative-sign witness for the shifted Gamma ratio at `(x, c) = (1, 1)`. -/
theorem sign_deriv_Gamma_div_Gamma_add_one_one :
    sign (deriv (fun u : ℝ ↦ Gamma u / Gamma (u + 1)) 1) = -1 := by
  rw [sign_deriv_Gamma_div_Gamma_add one_pos (by norm_num), sign_one]

/-- Sharpness witness for `0 < x` in `Real.sign_deriv_kummerM_div_fst`: at `x = 0`, the ratio
`u ↦ Real.kummerM u 2 0 / Real.kummerM u 3 0` is identically `1` and has derivative `0` at `a = 1`,
whereas `Real.sign (3 - 2) = 1`. -/
theorem deriv_kummerM_div_fst_zero_eq_zero :
    deriv (fun u : ℝ ↦ kummerM u 2 0 / kummerM u 3 0) 1 = 0 := by
  have hfun : (fun u : ℝ ↦ kummerM u 2 0 / kummerM u 3 0) = fun _ ↦ (1 : ℝ) := by
    ext u; simp
  rw [hfun, deriv_const]

/-- Exact closed form `Real.kummerM 2 1 (-2) = -Real.exp (-2)`. -/
theorem kummerM_two_one_neg_two : kummerM 2 1 (-2) = -exp (-2) := by
  have hs := hasSum_kummerM_of_pos 2 one_pos (-2)
  have h1 : HasSum (fun n : ℕ ↦ (-2 : ℝ) ^ n / (n ! : ℝ)) (exp (-2)) := by
    rw [exp_eq_exp_ℝ]
    simpa only [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp (-2 : ℝ)
  have h2 : HasSum (fun n : ℕ ↦ (n : ℝ) * (-2 : ℝ) ^ n / (n ! : ℝ)) (-2 * exp (-2)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    refine (h1.mul_left (-2)).congr_fun fun n ↦ ?_
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1]
  have hsum : HasSum (fun n : ℕ ↦
      (ascPochhammer ℝ n).eval 2 / ((ascPochhammer ℝ n).eval 1 * (n ! : ℝ)) * (-2) ^ n)
      (exp (-2) + -2 * exp (-2)) := by
    refine (h1.add h2).congr_fun fun n ↦ ?_
    have hp2 : (ascPochhammer ℝ n).eval (2 : ℝ) = ((1 + n)! : ℝ) := by
      have h := factorial_mul_ascPochhammer ℝ 1 n
      norm_num at h
      exact h
    have hp1 : (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := ascPochhammer_eval_one ℝ n
    rw [hp2, hp1, add_comm 1 n, Nat.factorial_succ]
    push_cast
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hn_ne]
    ring
  rw [hs.unique hsum]
  ring

/-- Sharpness witness for `0 ≤ x` in `Real.kummerM_pos_of_nonneg`: when `a > b`, `Real.kummerM` can
be negative at negative arguments (`Real.kummerM 2 1 (-2) < 0`). -/
theorem kummerM_two_one_neg_two_neg : kummerM 2 1 (-2) < 0 := by
  rw [kummerM_two_one_neg_two]
  exact neg_lt_zero.mpr (exp_pos (-2))

end Real

end

