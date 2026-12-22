module

public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Erlang Lead-Time Calculus, Exponentially Tilted Integrals, and Finite-Buffer Sojourn Mixtures

Analytic, probabilistic, and queueing-theoretic foundations for Erlang($n + 1, \mu$) lead times,
exponentially tilted tail integrals for CARA utility, and finite-buffer $M/M/1/n_0$ sojourn-time
mixtures:

1. **Erlang($n+1, \mu$) density, survival, hazard rate, and expected excess**:
   `ProbabilityTheory.erlangPDF`, `ProbabilityTheory.erlangSurvival`,
   `ProbabilityTheory.erlangHazardRate`, and `ProbabilityTheory.erlangExpectedExcess`, built
   directly on `ProbabilityTheory.gammaPDFReal`, `ProbabilityTheory.gammaMeasure`, and
   `TauCeti.regularizedGamma`, together with closed-form survival polynomials, hazard inversion
   and rate/horizon monotonicity, survival-ratio decay, and closed-form expected lateness.
2. **Exponential-tilt Erlang integrals**: exact integrability threshold (`a < μ`), moment
   generating formula, tail and truncated interval integrals for
   $\int e^{a x} f_n(\mu, x)\,\mathrm{d}x$ across `a < μ`, `a = μ`, and `a > μ`.
3. **Finite-buffer $M/M/1/n_0$ steady state and Erlang sojourn mixture**:
   `ProbabilityTheory.mm1FinSteadyState`, `ProbabilityTheory.mm1FinJoinWeight`,
   `ProbabilityTheory.mm1FinSojournPDF`, `ProbabilityTheory.mm1FinSojournSurvival`,
   `ProbabilityTheory.mm1FinSojournHazard`, and `ProbabilityTheory.expTaylorSum`, with joining
   probability monotonicity in buffer size, hazard-rate inversion via Taylor ratios, strict
   rate-monotonicity and time-monotonicity of the mixture hazard rate, and strict decay to zero of
   the survival ratio across service rates.

## Main declarations

- `ProbabilityTheory.expTaylorSum`, `ProbabilityTheory.expTaylorSum_div_antiOn`,
  `ProbabilityTheory.expTaylorSum_div_strictAntiOn`.
- `ProbabilityTheory.erlangPDF`, `ProbabilityTheory.erlangPDF_of_nonneg`,
  `ProbabilityTheory.erlangPDF_of_neg`, `ProbabilityTheory.integrable_erlangPDF`,
  `ProbabilityTheory.continuousOn_erlangPDF`.
- `ProbabilityTheory.erlangSurvival`, `ProbabilityTheory.erlangSurvival_eq_measureReal_Ioi`,
  `ProbabilityTheory.erlangSurvival_eq_exp_mul_sum`, `ProbabilityTheory.hasDerivAt_erlangSurvival`,
  `ProbabilityTheory.hasDerivWithinAt_erlangSurvival_Ici`,
  `ProbabilityTheory.tendsto_erlangSurvival_atTop`,
  `ProbabilityTheory.erlangSurvival_strictAntiOn_Ici`,
  `ProbabilityTheory.erlangSurvival_mono_shape`, `ProbabilityTheory.erlangSurvival_strictAnti_rate`.
- `ProbabilityTheory.erlangHazardRate`, `ProbabilityTheory.inv_erlangHazardRate_eq`,
  `ProbabilityTheory.erlangHazardRate_strictMono_rate`,
  `ProbabilityTheory.erlangHazardRate_monoOn_Ioi`,
  `ProbabilityTheory.erlangSurvival_div_strictAntiOn_Ici`,
  `ProbabilityTheory.tendsto_erlangSurvival_div_atTop`.
- `ProbabilityTheory.erlangExpectedExcess`, `ProbabilityTheory.integrable_pos_sub_gammaMeasure`,
  `ProbabilityTheory.erlangExpectedExcess_eq_setIntegral_Ioi`,
  `ProbabilityTheory.erlangExpectedExcess_eq`, `ProbabilityTheory.hasDerivAt_erlangExpectedExcess`,
  `ProbabilityTheory.hasDerivWithinAt_erlangExpectedExcess_Ici`,
  `ProbabilityTheory.erlangExpectedExcess_succ_sub`,
  `ProbabilityTheory.erlangExpectedExcess_strictMono_shape`,
  `ProbabilityTheory.erlangExpectedExcess_strictAntiOn_Ici`,
  `ProbabilityTheory.tendsto_erlangExpectedExcess_atTop`.
- `ProbabilityTheory.integrable_exp_mul_gammaMeasure_iff`,
  `ProbabilityTheory.integral_exp_mul_gammaMeasure`,
  `ProbabilityTheory.integrableOn_Ioi_exp_mul_erlangPDF`,
  `ProbabilityTheory.not_integrableOn_Ioi_exp_mul_erlangPDF`,
  `ProbabilityTheory.integral_Ioi_exp_mul_erlangPDF`,
  `ProbabilityTheory.integral_Ioc_exp_mul_erlangPDF`,
  `ProbabilityTheory.integral_Ioc_exp_eq_mul_erlangPDF`.
- `ProbabilityTheory.mm1FinSteadyState`, `ProbabilityTheory.sum_mm1FinSteadyState_eq_one`,
  `ProbabilityTheory.sum_mm1FinSteadyState_range_mono`, `ProbabilityTheory.mm1FinJoinWeight`,
  `ProbabilityTheory.mm1FinSojournPDF`, `ProbabilityTheory.mm1FinSojournSurvival`,
  `ProbabilityTheory.mm1FinSojournHazard`, `ProbabilityTheory.inv_mm1FinSojournHazard_eq`,
  `ProbabilityTheory.mm1FinSojournHazard_strictMono_rate`,
  `ProbabilityTheory.mm1FinSojournHazard_monoOn_Ici`,
  `ProbabilityTheory.mm1FinSojournSurvival_div_strictAntiOn_Ici`,
  `ProbabilityTheory.tendsto_mm1FinSojournSurvival_div_atTop`.

## References

* Myron Benioudakis, Apostolos Burnetas, George Ioannou, *Single vs Dynamic Lead-Time Quotations
  in Make-To-Order Systems with Delay-Averse Customers*, arXiv:2101.03610 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace ProbabilityTheory

/-! ### 1. Erlang($n+1, \mu$) Density, Survival, Hazard Rate, and Expected Excess -/

section ExponentialTaylorSum

/-- Truncated exponential Taylor polynomial $\sum_{k=0}^m y^k / k!$. -/
def expTaylorSum (m : ℕ) (y : ℝ) : ℝ := ∑ k ∈ Finset.range (m + 1), y ^ k / (k ! : ℝ)

lemma expTaylorSum_def (m : ℕ) (y : ℝ) :
    expTaylorSum m y = ∑ k ∈ Finset.range (m + 1), y ^ k / (k ! : ℝ) := rfl

@[simp, grind =] lemma expTaylorSum_zero_left (y : ℝ) : expTaylorSum 0 y = 1 := by
  simp [expTaylorSum_def]

@[simp, grind =] lemma expTaylorSum_zero_right (m : ℕ) : expTaylorSum m 0 = 1 := by
  rw [expTaylorSum_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0

lemma expTaylorSum_succ (m : ℕ) (y : ℝ) :
    expTaylorSum (m + 1) y = expTaylorSum m y + y ^ (m + 1) / ((m + 1)! : ℝ) := by
  rw [expTaylorSum_def, Finset.sum_range_succ, expTaylorSum_def]

lemma one_le_expTaylorSum {m : ℕ} {y : ℝ} (hy : 0 ≤ y) : 1 ≤ expTaylorSum m y := by
  rw [expTaylorSum_def]
  simpa using Finset.single_le_sum (f := fun k ↦ y ^ k / (k ! : ℝ)) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.succ_pos m))

lemma expTaylorSum_pos {m : ℕ} {y : ℝ} (hy : 0 ≤ y) : 0 < expTaylorSum m y :=
  zero_lt_one.trans_le (one_le_expTaylorSum hy)

lemma expTaylorSum_nonneg {m : ℕ} {y : ℝ} (hy : 0 ≤ y) : 0 ≤ expTaylorSum m y :=
  (expTaylorSum_pos hy).le

@[fun_prop] lemma continuous_expTaylorSum (m : ℕ) : Continuous (expTaylorSum m) := by
  rw [show expTaylorSum m = fun y ↦ ∑ k ∈ Finset.range (m + 1), y ^ k / (k ! : ℝ)
    from funext (expTaylorSum_def m)]
  fun_prop

lemma hasDerivAt_expTaylorSum (m : ℕ) (y : ℝ) :
    HasDerivAt (expTaylorSum m) (expTaylorSum m y - y ^ m / (m ! : ℝ)) y := by
  induction m with
  | zero => simpa [funext expTaylorSum_zero_left] using hasDerivAt_const y (1 : ℝ)
  | succ m ih =>
    have hpow : HasDerivAt (fun t ↦ t ^ (m + 1) / ((m + 1)! : ℝ))
        (((m + 1 : ℕ) : ℝ) * y ^ m / ((m + 1)! : ℝ)) y := by
      simpa using (hasDerivAt_pow (m + 1) y).div_const ((m + 1)! : ℝ)
    have hfac : ((m + 1 : ℕ) : ℝ) * y ^ m / ((m + 1)! : ℝ) = y ^ m / (m ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp
    rw [show expTaylorSum (m + 1) = fun t ↦ expTaylorSum m t + t ^ (m + 1) / ((m + 1)! : ℝ)
      from funext (expTaylorSum_succ m)]
    convert ih.fun_add hpow using 1
    dsimp only; rw [hfac]; ring

private lemma hasDerivAt_exp_neg_mul_expTaylorSum_id (n : ℕ) (y : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-t) * expTaylorSum n t)
      (-(y ^ n * Real.exp (-y) / (n ! : ℝ))) y := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-y)) y := by
    simpa using (hasDerivAt_id y).neg.exp
  convert hexp.fun_mul (hasDerivAt_expTaylorSum n y) using 1
  ring

private lemma hasDerivAt_exp_neg_mul_expTaylorSum (n : ℕ) (b x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-(b * t)) * expTaylorSum n (b * t))
      (-(b ^ (n + 1) * x ^ n * Real.exp (-(b * x)) / (n ! : ℝ))) x := by
  have hlin : HasDerivAt (fun t ↦ b * t) b x := by simpa using (hasDerivAt_id x).const_mul b
  have hc := (hasDerivAt_exp_neg_mul_expTaylorSum_id n (b * x)).comp x hlin
  rw [show (fun t ↦ Real.exp (-t) * expTaylorSum n t) ∘ (fun t ↦ b * t) =
    fun t ↦ Real.exp (-(b * t)) * expTaylorSum n (b * t) from rfl] at hc
  convert hc using 1
  rw [mul_pow, pow_succ]; ring

private lemma strictAntiOn_exp_neg_mul_expTaylorSum (n : ℕ) :
    StrictAntiOn (fun y ↦ Real.exp (-y) * expTaylorSum n y) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (by fun_prop) fun y hy ↦ ?_
  rw [interior_Ici, mem_Ioi] at hy
  rw [(hasDerivAt_exp_neg_mul_expTaylorSum_id n y).deriv]
  exact neg_lt_zero.mpr (by positivity)

end ExponentialTaylorSum

section ErlangPDF

/-- Probability density function of the $\mathrm{Erlang}(n + 1, \mu)$ distribution, defined as
`ProbabilityTheory.gammaPDFReal (n + 1 : ℕ) μ`. -/
def erlangPDF (n : ℕ) (μ x : ℝ) : ℝ := gammaPDFReal (n + 1 : ℕ) μ x

lemma erlangPDF_def (n : ℕ) (μ x : ℝ) : erlangPDF n μ x = gammaPDFReal (n + 1 : ℕ) μ x := rfl

lemma erlangPDF_eq_gammaPDFReal (n : ℕ) (μ x : ℝ) :
    erlangPDF n μ x = gammaPDFReal ((n : ℝ) + 1) μ x := by rw [erlangPDF_def, Nat.cast_succ]

/-- Explicit closed form of `ProbabilityTheory.erlangPDF` on $[0, \infty)$. -/
theorem erlangPDF_of_nonneg (n : ℕ) (μ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    erlangPDF n μ x = μ ^ (n + 1) * x ^ n * Real.exp (-(μ * x)) / (n ! : ℝ) := by
  rw [erlangPDF_def, TauCeti.Probability.gammaPDFReal_nat_eq (Nat.succ_pos n) hx]
  simp only [Nat.succ_sub_one, pow_succ']; ring

@[simp, grind =] lemma erlangPDF_of_neg (n : ℕ) (μ : ℝ) {x : ℝ} (hx : x < 0) :
    erlangPDF n μ x = 0 := by rw [erlangPDF_def, gammaPDFReal, ite_eq_right (not_le.mpr hx)]

/-- Strict positivity of `ProbabilityTheory.erlangPDF` on $(0, \infty)$ for $\mu > 0$. -/
theorem erlangPDF_pos {n : ℕ} {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) : 0 < erlangPDF n μ x := by
  rw [erlangPDF_of_nonneg n μ hx.le]; positivity

/-- Nonnegativity of `ProbabilityTheory.erlangPDF` for $\mu \ge 0$. -/
theorem erlangPDF_nonneg {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (x : ℝ) : 0 ≤ erlangPDF n μ x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [erlangPDF_of_nonneg n μ hx]; positivity
  · rw [erlangPDF_of_neg n μ hx]

@[fun_prop] theorem measurable_erlangPDF (n : ℕ) (μ : ℝ) : Measurable (erlangPDF n μ) :=
  measurable_gammaPDFReal _ _

/-- Global Lebesgue integrability of `ProbabilityTheory.erlangPDF` for $\mu > 0$. -/
theorem integrable_erlangPDF {n : ℕ} {μ : ℝ} (hμ : 0 < μ) : Integrable (erlangPDF n μ) :=
  TauCeti.Probability.integrable_gammaPDFReal (by positivity) hμ

@[fun_prop] theorem continuousOn_erlangPDF (n : ℕ) (μ : ℝ) :
    ContinuousOn (erlangPDF n μ) (Ici 0) :=
  ContinuousOn.congr (f := fun x ↦ μ ^ (n + 1) * x ^ n * Real.exp (-(μ * x)) / (n ! : ℝ))
    (by fun_prop) fun _ hx ↦ erlangPDF_of_nonneg n μ hx

private lemma mul_erlangPDF_eq (n : ℕ) {μ : ℝ} (hμ : μ ≠ 0) (x : ℝ) :
    x * erlangPDF n μ x = ((n + 1 : ℝ) / μ) * erlangPDF (n + 1) μ x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [erlangPDF_of_nonneg n μ hx, erlangPDF_of_nonneg (n + 1) μ hx,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  · rw [erlangPDF_of_neg n μ hx, erlangPDF_of_neg (n + 1) μ hx, mul_zero, mul_zero]

end ErlangPDF

section ErlangSurvival

/-- Survival function $\overline{F}_n(\mu, d) = 1 - F_{\mathrm{Gamma}(n + 1, \mu)}(d)$ of the
$\mathrm{Erlang}(n + 1, \mu)$ distribution. -/
def erlangSurvival (n : ℕ) (μ d : ℝ) : ℝ := 1 - cdf (gammaMeasure ((n : ℝ) + 1) μ) d

lemma erlangSurvival_def (n : ℕ) (μ d : ℝ) :
    erlangSurvival n μ d = 1 - cdf (gammaMeasure ((n : ℝ) + 1) μ) d := rfl

/-- Expression of `ProbabilityTheory.erlangSurvival` in terms of `TauCeti.regularizedGamma`. -/
theorem erlangSurvival_eq_one_sub_regularizedGamma {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (d : ℝ) :
    erlangSurvival n μ d = 1 - TauCeti.regularizedGamma ((n : ℝ) + 1) (μ * d) := by
  rw [erlangSurvival_def, TauCeti.Probability.cdf_gammaMeasure_eq (by positivity) hμ]

/-- Tail measure identity
`(gammaMeasure ((n : ℝ) + 1) μ).real (Set.Ioi d) = erlangSurvival n μ d`. -/
theorem erlangSurvival_eq_measureReal_Ioi {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (d : ℝ) :
    (gammaMeasure ((n : ℝ) + 1) μ).real (Ioi d) = erlangSurvival n μ d := by
  rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure (by positivity) hμ,
    erlangSurvival_eq_one_sub_regularizedGamma hμ]

theorem erlangSurvival_of_nonpos {n : ℕ} {μ d : ℝ} (hμ : 0 < μ) (hd : d ≤ 0) :
    erlangSurvival n μ d = 1 := by
  rw [erlangSurvival_eq_one_sub_regularizedGamma hμ,
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (mul_nonpos_of_nonneg_of_nonpos hμ.le hd),
    sub_zero]

@[simp] lemma erlangSurvival_zero {n : ℕ} {μ : ℝ} (hμ : 0 < μ) : erlangSurvival n μ 0 = 1 :=
  erlangSurvival_of_nonpos hμ le_rfl

/-- Closed-form finite Poisson-sum representation of `ProbabilityTheory.erlangSurvival` for
$\mu > 0$ and $d \ge 0$. -/
theorem erlangSurvival_eq_exp_mul_sum {n : ℕ} {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) :
    erlangSurvival n μ d =
      Real.exp (-(μ * d)) * ∑ k ∈ Finset.range (n + 1), (μ * d) ^ k / (k ! : ℝ) := by
  rw [erlangSurvival_eq_one_sub_regularizedGamma hμ, ← Nat.cast_succ,
    TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero n) (mul_nonneg hμ.le hd)]
  ring

lemma erlangSurvival_eq_exp_mul_expTaylorSum {n : ℕ} {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) :
    erlangSurvival n μ d = Real.exp (-(μ * d)) * expTaylorSum n (μ * d) :=
  erlangSurvival_eq_exp_mul_sum hμ hd

/-- Strict positivity of `ProbabilityTheory.erlangSurvival` for $\mu > 0$ and $d \in \mathbb{R}$. -/
theorem erlangSurvival_pos {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (d : ℝ) : 0 < erlangSurvival n μ d := by
  rw [erlangSurvival_def]
  exact sub_pos.mpr (TauCeti.Probability.cdf_gammaMeasure_lt_one (by positivity) hμ d)

/-- Upper bound `erlangSurvival n μ d ≤ 1` for $\mu > 0$. -/
theorem erlangSurvival_le_one {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (d : ℝ) : erlangSurvival n μ d ≤ 1 := by
  rw [erlangSurvival_eq_one_sub_regularizedGamma hμ]
  exact sub_le_self 1 (TauCeti.regularizedGamma_nonneg _ _)

/-- Strict upper bound `erlangSurvival n μ d < 1` for $\mu > 0$ and $d > 0$. -/
theorem erlangSurvival_lt_one {n : ℕ} {μ d : ℝ} (hμ : 0 < μ) (hd : 0 < d) :
    erlangSurvival n μ d < 1 := by
  rw [erlangSurvival_eq_one_sub_regularizedGamma hμ]
  exact sub_lt_self 1 (TauCeti.regularizedGamma_pos (by positivity) (mul_pos hμ hd))

/-- On $(0, \infty)$, `ProbabilityTheory.erlangSurvival n μ` has two-sided derivative
`-erlangPDF n μ d`. -/
theorem hasDerivAt_erlangSurvival {n : ℕ} {μ d : ℝ} (hμ : 0 < μ) (hd : 0 < d) :
    HasDerivAt (erlangSurvival n μ) (-erlangPDF n μ d) d := by
  have hev : erlangSurvival n μ =ᶠ[𝓝 d] fun t ↦ Real.exp (-(μ * t)) * expTaylorSum n (μ * t) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hd) fun _ ht ↦
      erlangSurvival_eq_exp_mul_expTaylorSum hμ ht.le
  have hder := (hasDerivAt_exp_neg_mul_expTaylorSum n μ d).congr_of_eventuallyEq hev
  rwa [← erlangPDF_of_nonneg n μ hd.le] at hder

/-- On $[0, \infty)$, `ProbabilityTheory.erlangSurvival n μ` has within derivative
`-erlangPDF n μ d`. -/
theorem hasDerivWithinAt_erlangSurvival_Ici {n : ℕ} {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) :
    HasDerivWithinAt (erlangSurvival n μ) (-erlangPDF n μ d) (Ici 0) d := by
  have hder := (hasDerivAt_exp_neg_mul_expTaylorSum n μ d).hasDerivWithinAt.congr
    (fun _ ht ↦ erlangSurvival_eq_exp_mul_expTaylorSum hμ (mem_Ici.mp ht))
    (erlangSurvival_eq_exp_mul_expTaylorSum hμ hd)
  rwa [← erlangPDF_of_nonneg n μ hd] at hder

@[fun_prop] theorem continuous_erlangSurvival (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    Continuous (erlangSurvival n μ) := by
  rw [show erlangSurvival n μ = fun d ↦ 1 - cdf (gammaMeasure ((n : ℝ) + 1) μ) d
    from funext (erlangSurvival_def n μ)]
  exact continuous_const.sub (TauCeti.Probability.continuous_cdf_gammaMeasure (by positivity) hμ)

/-- Survival probability tends to $0$ as the lead time tends to $+\infty$. -/
theorem tendsto_erlangSurvival_atTop (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (erlangSurvival n μ) atTop (𝓝 0) := by
  rw [show erlangSurvival n μ = fun d ↦ 1 - TauCeti.regularizedGamma ((n : ℝ) + 1) (μ * d)
    from funext (erlangSurvival_eq_one_sub_regularizedGamma hμ)]
  have hreg := (TauCeti.tendsto_regularizedGamma_atTop (s := (n : ℝ) + 1) (by positivity)).comp
    (tendsto_id.const_mul_atTop hμ)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hreg

/-- Survival `d ↦ erlangSurvival n μ d` is strictly decreasing on $[0, \infty)$ for $\mu > 0$. -/
theorem erlangSurvival_strictAntiOn_Ici (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (erlangSurvival n μ) (Ici 0) := fun d₁ hd₁ d₂ hd₂ hlt ↦ by
  rw [erlangSurvival_eq_exp_mul_expTaylorSum hμ hd₁, erlangSurvival_eq_exp_mul_expTaylorSum hμ hd₂]
  exact strictAntiOn_exp_neg_mul_expTaylorSum n (mul_nonneg hμ.le hd₁) (mul_nonneg hμ.le hd₂)
    (mul_lt_mul_of_pos_left hlt hμ)

/-- Larger Erlang shape gives larger survival probability at every threshold. -/
theorem erlangSurvival_mono_shape {m n : ℕ} {μ : ℝ} (hμ : 0 < μ) (hmn : m ≤ n) (d : ℝ) :
    erlangSurvival m μ d ≤ erlangSurvival n μ d := by
  rcases le_or_gt d 0 with hd | hd
  · rw [erlangSurvival_of_nonpos hμ hd, erlangSurvival_of_nonpos hμ hd]
  · rw [erlangSurvival_eq_exp_mul_sum hμ hd.le, erlangSurvival_eq_exp_mul_sum hμ hd.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmn 1))
      fun _ _ _ ↦ by positivity

/-- Strictly larger Erlang shape gives strictly larger survival probability for $d > 0$ and
$\mu > 0$. -/
theorem erlangSurvival_strictMono_shape {m n : ℕ} {μ d : ℝ} (hμ : 0 < μ) (hd : 0 < d)
    (hmn : m < n) : erlangSurvival m μ d < erlangSurvival n μ d := by
  rw [erlangSurvival_eq_exp_mul_sum hμ hd.le, erlangSurvival_eq_exp_mul_sum hμ hd.le]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  exact Finset.sum_lt_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hmn.le 1))
    (Finset.mem_range.mpr (Nat.add_lt_add_right hmn 1)) Finset.notMem_range_self
    (by positivity) fun _ _ _ ↦ by positivity

/-- Faster service rate strictly decreases survival probability at any positive threshold. -/
theorem erlangSurvival_strictAnti_rate (n : ℕ) {d v μ : ℝ} (hd : 0 < d) (hv : 0 < v)
    (hvu : v < μ) : erlangSurvival n μ d < erlangSurvival n v d := by
  have hμ : 0 < μ := hv.trans hvu
  rw [erlangSurvival_eq_exp_mul_expTaylorSum hμ hd.le,
    erlangSurvival_eq_exp_mul_expTaylorSum hv hd.le]
  exact strictAntiOn_exp_neg_mul_expTaylorSum n (mul_nonneg hv.le hd.le)
    (mul_nonneg hμ.le hd.le) (mul_lt_mul_of_pos_right hvu hd)

private lemma integral_Ioi_erlangPDF {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (d : ℝ) :
    ∫ x in Ioi d, erlangPDF n μ x = erlangSurvival n μ d := by
  have hprob : IsProbabilityMeasure (gammaMeasure ((n : ℝ) + 1) μ) :=
    isProbabilityMeasure_gammaMeasure (by positivity) hμ
  have hmeas : (gammaMeasure ((n : ℝ) + 1) μ).real (Ioi d) =
      ∫ x, (Ioi d).indicator (fun _ ↦ (1 : ℝ)) x ∂gammaMeasure ((n : ℝ) + 1) μ := by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
  rw [← erlangSurvival_eq_measureReal_Ioi hμ, hmeas,
    TauCeti.Probability.integral_gammaMeasure_eq (by positivity) hμ]
  have hcongr : (fun x ↦ gammaPDFReal ((n : ℝ) + 1) μ x • (Ioi d).indicator (fun _ ↦ (1 : ℝ)) x) =
      (Ioi d).indicator (erlangPDF n μ) := by
    ext x; simp [erlangPDF_eq_gammaPDFReal, Set.indicator_apply]
  rw [hcongr, integral_indicator measurableSet_Ioi]

end ErlangSurvival

section ErlangHazardRate

/-- Hazard rate $h_n(\mu, d) = f_n(\mu, d) / \overline{F}_n(\mu, d)$ of the
$\mathrm{Erlang}(n + 1, \mu)$ distribution. -/
def erlangHazardRate (n : ℕ) (μ d : ℝ) : ℝ := erlangPDF n μ d / erlangSurvival n μ d

lemma erlangHazardRate_def (n : ℕ) (μ d : ℝ) :
    erlangHazardRate n μ d = erlangPDF n μ d / erlangSurvival n μ d := rfl

@[simp] lemma erlangHazardRate_of_neg (n : ℕ) (μ : ℝ) {d : ℝ} (hd : d < 0) :
    erlangHazardRate n μ d = 0 := by rw [erlangHazardRate_def, erlangPDF_of_neg n μ hd, zero_div]

/-- For $n = 0$ (exponential distribution), the hazard rate equals $\mu$ on $[0, \infty)$. -/
theorem erlangHazardRate_zero_shape {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) :
    erlangHazardRate 0 μ d = μ := by
  rw [erlangHazardRate_def, erlangPDF_of_nonneg 0 μ hd, erlangSurvival_eq_exp_mul_sum hμ hd]
  simp only [zero_add, pow_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    Finset.range_one, Finset.sum_singleton]
  have hexp : Real.exp (-(μ * d)) ≠ 0 := Real.exp_ne_zero _
  field_simp

/-- Positivity of `ProbabilityTheory.erlangHazardRate` on $(0, \infty)$ for $\mu > 0$. -/
theorem erlangHazardRate_pos {n : ℕ} {μ d : ℝ} (hμ : 0 < μ) (hd : 0 < d) :
    0 < erlangHazardRate n μ d := div_pos (erlangPDF_pos hμ hd) (erlangSurvival_pos hμ d)

/-- Nonnegativity of `ProbabilityTheory.erlangHazardRate` for $\mu > 0$. -/
theorem erlangHazardRate_nonneg {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (d : ℝ) :
    0 ≤ erlangHazardRate n μ d := by
  rcases le_or_gt 0 d with hd | hd
  · exact div_nonneg (erlangPDF_nonneg hμ.le d) (erlangSurvival_pos hμ d).le
  · rw [erlangHazardRate_of_neg n μ hd]

/-- Reciprocal hazard rate formula using natural powers:
$(h_n(\mu, d))^{-1} = \sum_{k=0}^n \frac{n!}{k!} \mu^{-(n + 1 - k)} d^{-(n - k)}$
for $\mu > 0$ and $d > 0$. -/
theorem inv_erlangHazardRate_eq (n : ℕ) {μ d : ℝ} (hμ : 0 < μ) (hd : 0 < d) :
    (erlangHazardRate n μ d)⁻¹ =
      ∑ k ∈ Finset.range (n + 1),
        ((n ! : ℝ) / (k ! : ℝ)) * (μ ^ (n + 1 - k))⁻¹ * (d ^ (n - k))⁻¹ := by
  rw [erlangHazardRate_def, inv_div, erlangSurvival_eq_exp_mul_sum hμ hd.le,
    erlangPDF_of_nonneg n μ hd.le, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hμk : μ ^ (n + 1) = μ ^ k * μ ^ (n + 1 - k) := by
    rw [← pow_add, Nat.add_sub_of_le (hk_le.trans (Nat.le_succ n))]
  have hdk : d ^ n = d ^ k * d ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hexp : Real.exp (-(μ * d)) ≠ 0 := Real.exp_ne_zero _
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_pow, hμk, hdk]; field_simp

/-- Increasing the service rate $\mu$ strictly increases the Erlang hazard rate at every $d > 0$. -/
theorem erlangHazardRate_strictMono_rate (n : ℕ) {d v μ : ℝ} (hd : 0 < d) (hv : 0 < v)
    (hvu : v < μ) : erlangHazardRate n v d < erlangHazardRate n μ d := by
  have hμ : 0 < μ := hv.trans hvu
  rw [← inv_lt_inv₀ (erlangHazardRate_pos hμ hd) (erlangHazardRate_pos hv hd),
    inv_erlangHazardRate_eq n hμ hd, inv_erlangHazardRate_eq n hv hd]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
  · have hinv : (μ ^ (n + 1 - k))⁻¹ ≤ (v ^ (n + 1 - k))⁻¹ :=
      inv_anti₀ (pow_pos hv _) (pow_le_pow_left₀ hv.le hvu.le _)
    gcongr
  · have hinv : (μ ^ (n + 1 - 0))⁻¹ < (v ^ (n + 1 - 0))⁻¹ :=
      inv_strictAnti₀ (pow_pos hv _) (pow_lt_pow_left₀ hvu hv.le (by omega))
    have hpos1 : (0 : ℝ) < (n ! : ℝ) / ((0 : ℕ)! : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (d ^ (n - 0))⁻¹ := by positivity
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hinv hpos1) hpos2

/-- The Erlang hazard rate is monotonically increasing on $(0, \infty)$. -/
theorem erlangHazardRate_monoOn_Ioi (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    MonotoneOn (erlangHazardRate n μ) (Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hle
  rw [← inv_le_inv₀ (erlangHazardRate_pos hμ hd₂) (erlangHazardRate_pos hμ hd₁),
    inv_erlangHazardRate_eq n hμ hd₁, inv_erlangHazardRate_eq n hμ hd₂]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hinv : (d₂ ^ (n - k))⁻¹ ≤ (d₁ ^ (n - k))⁻¹ :=
    inv_anti₀ (pow_pos hd₁ _) (pow_le_pow_left₀ hd₁.le hle _)
  gcongr

/-- The Erlang hazard rate is monotonically increasing on $[0, \infty)$. -/
theorem erlangHazardRate_monoOn_Ici (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    MonotoneOn (erlangHazardRate n μ) (Ici 0) := by
  intro d₁ hd₁ d₂ hd₂ hle
  rcases eq_or_lt_of_le hd₁ with rfl | hd₁'
  · rcases eq_or_lt_of_le hd₂ with rfl | hd₂'
    · exact le_rfl
    · cases n with
      | zero => rw [erlangHazardRate_zero_shape hμ le_rfl, erlangHazardRate_zero_shape hμ hd₂'.le]
      | succ m =>
        have hz : erlangHazardRate (m + 1) μ 0 = 0 := by
          rw [erlangHazardRate_def, erlangPDF_of_nonneg (m + 1) μ le_rfl,
            zero_pow (Nat.succ_ne_zero m)]
          simp
        rw [hz]; exact erlangHazardRate_nonneg hμ d₂
  · exact erlangHazardRate_monoOn_Ioi n hμ hd₁' (hd₁'.trans_le hle) hle

/-- Ratio of survival functions at higher versus lower rate is strictly decreasing on
$[0, \infty)$. -/
theorem erlangSurvival_div_strictAntiOn_Ici (n : ℕ) {v μ : ℝ} (hv : 0 < v) (hvu : v < μ) :
    StrictAntiOn (fun d ↦ erlangSurvival n μ d / erlangSurvival n v d) (Ici 0) := by
  have hμ : 0 < μ := hv.trans hvu
  have hcont : ContinuousOn (fun d ↦ erlangSurvival n μ d / erlangSurvival n v d) (Ici 0) :=
    ((continuous_erlangSurvival n hμ).div (continuous_erlangSurvival n hv)
      fun d ↦ (erlangSurvival_pos hv d).ne').continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun d hd ↦ ?_
  rw [interior_Ici] at hd
  rw [((hasDerivAt_erlangSurvival (n := n) hμ hd).fun_div
    (hasDerivAt_erlangSurvival (n := n) hv hd) (erlangSurvival_pos hv d).ne').deriv]
  have hSμ : erlangSurvival n μ d ≠ 0 := (erlangSurvival_pos hμ d).ne'
  have hSv : erlangSurvival n v d ≠ 0 := (erlangSurvival_pos hv d).ne'
  have hid : ((-erlangPDF n μ d) * erlangSurvival n v d -
        erlangSurvival n μ d * (-erlangPDF n v d)) / (erlangSurvival n v d) ^ 2 =
      (erlangSurvival n μ d / erlangSurvival n v d) *
        (erlangHazardRate n v d - erlangHazardRate n μ d) := by
    rw [erlangHazardRate_def, erlangHazardRate_def]; field_simp [hSμ, hSv]; ring
  rw [hid]
  exact mul_neg_of_pos_of_neg (div_pos (erlangSurvival_pos hμ d) (erlangSurvival_pos hv d))
    (sub_neg.mpr (erlangHazardRate_strictMono_rate n hd hv hvu))

/-- Exponentially damped survival ratio at higher versus lower rate tends to $0$ as
$d \to \infty$. -/
theorem tendsto_erlangSurvival_div_mul_exp_atTop (n : ℕ) {v μ a : ℝ} (hv : 0 < v)
    (hvu : v < μ) (ha : 0 ≤ a) :
    Tendsto (fun d ↦ (erlangSurvival n μ d / erlangSurvival n v d) * Real.exp (-a * d))
      atTop (𝓝 0) := by
  have hμ : 0 < μ := hv.trans hvu
  have hbound : ∀ d ≥ (0 : ℝ), (erlangSurvival n μ d / erlangSurvival n v d) * Real.exp (-a * d) ≤
      (μ / v) ^ n * Real.exp (-((μ - v + a) * d)) := by
    intro d hd
    rw [erlangSurvival_eq_exp_mul_expTaylorSum hμ hd, erlangSurvival_eq_exp_mul_expTaylorSum hv hd]
    have hsum_le : expTaylorSum n (μ * d) ≤ (μ / v) ^ n * expTaylorSum n (v * d) := by
      rw [expTaylorSum_def, expTaylorSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hpow : (μ / v) ^ k ≤ (μ / v) ^ n :=
        pow_le_pow_right₀ ((one_le_div hv).mpr hvu.le) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [show (μ * d) ^ k = (μ / v) ^ k * (v * d) ^ k by rw [← mul_pow]; congr 1; field_simp,
        div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    have hSv : 0 < Real.exp (-(v * d)) * expTaylorSum n (v * d) :=
      mul_pos (Real.exp_pos _) (expTaylorSum_pos (mul_nonneg hv.le hd))
    rw [mul_comm _ (Real.exp (-a * d)), ← mul_div_assoc, div_le_iff₀ hSv]
    calc Real.exp (-a * d) * (Real.exp (-(μ * d)) * expTaylorSum n (μ * d))
        ≤ Real.exp (-a * d) * (Real.exp (-(μ * d)) * ((μ / v) ^ n * expTaylorSum n (v * d))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = (μ / v) ^ n * (Real.exp (-a * d) * Real.exp (-(μ * d))) * expTaylorSum n (v * d) := by
          ring
      _ = (μ / v) ^ n * Real.exp (-((μ - v + a) * d)) *
            (Real.exp (-(v * d)) * expTaylorSum n (v * d)) := by
          rw [← Real.exp_add, show -a * d + -(μ * d) = -((μ - v + a) * d) + -(v * d) by ring,
            Real.exp_add]
          ring
  have hnonneg : ∀ d : ℝ, 0 ≤ (erlangSurvival n μ d / erlangSurvival n v d) * Real.exp (-a * d) :=
    fun d ↦ mul_nonneg (div_nonneg (erlangSurvival_pos hμ d).le (erlangSurvival_pos hv d).le)
      (Real.exp_pos _).le
  have hrate : 0 < μ - v + a := by linarith
  have hlim : Tendsto (fun d : ℝ ↦ (μ / v) ^ n * Real.exp (-((μ - v + a) * d))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrate))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall hnonneg) (eventually_ge_atTop 0 |>.mono fun d hd ↦ hbound d hd)

/-- Ratio of survival functions at higher versus lower rate tends to $0$ as $d \to \infty$. -/
theorem tendsto_erlangSurvival_div_atTop (n : ℕ) {v μ : ℝ} (hv : 0 < v) (hvu : v < μ) :
    Tendsto (fun d ↦ erlangSurvival n μ d / erlangSurvival n v d) atTop (𝓝 0) := by
  simpa using tendsto_erlangSurvival_div_mul_exp_atTop n hv hvu le_rfl

end ErlangHazardRate

section ErlangExpectedExcess

/-- Expected excess (lateness) $\mathbb{E}[\max(X - d, 0)]$ of an $\mathrm{Erlang}(n + 1, \mu)$
lead time $X$ past due date $d$. -/
def erlangExpectedExcess (n : ℕ) (μ d : ℝ) : ℝ :=
  ∫ x, max (x - d) 0 ∂gammaMeasure ((n : ℝ) + 1) μ

lemma erlangExpectedExcess_def (n : ℕ) (μ d : ℝ) :
    erlangExpectedExcess n μ d = ∫ x, max (x - d) 0 ∂gammaMeasure ((n : ℝ) + 1) μ := rfl

/-- Integrability of $x \mapsto \max(x - d, 0)$ under `gammaMeasure ((n : ℝ) + 1) μ`. -/
theorem integrable_pos_sub_gammaMeasure (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (d : ℝ) :
    Integrable (fun x ↦ max (x - d) 0) (gammaMeasure ((n : ℝ) + 1) μ) := by
  have hprob : IsProbabilityMeasure (gammaMeasure ((n : ℝ) + 1) μ) :=
    isProbabilityMeasure_gammaMeasure (by positivity) hμ
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure ((n : ℝ) + 1) μ) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure (a := (n : ℝ) + 1) (r := μ)
      (by positivity) hμ 1
  refine Integrable.mono' (hid.norm.add (integrable_const |d|))
    ((measurable_id.sub_const d).max measurable_const).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  dsimp only [Pi.add_apply]
  rcases le_total (x - d) 0 with hx | hx
  · rw [max_eq_right hx]; exact add_nonneg (norm_nonneg x) (abs_nonneg d)
  · rw [max_eq_left hx, Real.norm_eq_abs]; linarith [le_abs_self x, neg_le_abs d]

/-- Set-integral representation of `ProbabilityTheory.erlangExpectedExcess` on $(d, \infty)$. -/
theorem erlangExpectedExcess_eq_setIntegral_Ioi (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (d : ℝ) :
    erlangExpectedExcess n μ d = ∫ x in Ioi d, (x - d) * erlangPDF n μ x := by
  rw [erlangExpectedExcess_def, TauCeti.Probability.integral_gammaMeasure_eq (by positivity) hμ]
  have hcompl : ∀ x ∉ Ioi d, gammaPDFReal ((n : ℝ) + 1) μ x • max (x - d) 0 = 0 := by
    intro x hx; rw [mem_Ioi, not_lt] at hx
    rw [smul_eq_mul, max_eq_right (sub_nonpos.mpr hx), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [smul_eq_mul, erlangPDF_eq_gammaPDFReal, max_eq_left (sub_pos.mpr hx).le, mul_comm]

/-- Closed form of `ProbabilityTheory.erlangExpectedExcess` in terms of survival functions. -/
theorem erlangExpectedExcess_eq (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (d : ℝ) :
    erlangExpectedExcess n μ d =
      ((n + 1 : ℝ) / μ) * erlangSurvival (n + 1) μ d - d * erlangSurvival n μ d := by
  rw [erlangExpectedExcess_eq_setIntegral_Ioi n hμ d]
  have hint1 : IntegrableOn (fun x ↦ x * erlangPDF n μ x) (Ioi d) := by
    rw [show (fun x ↦ x * erlangPDF n μ x) = fun x ↦ ((n + 1 : ℝ) / μ) * erlangPDF (n + 1) μ x
      from funext (mul_erlangPDF_eq n hμ.ne')]
    exact ((integrable_erlangPDF hμ).const_mul _).integrableOn
  have hint2 : IntegrableOn (fun x ↦ d * erlangPDF n μ x) (Ioi d) :=
    ((integrable_erlangPDF hμ).const_mul d).integrableOn
  rw [show (fun x ↦ (x - d) * erlangPDF n μ x) = fun x ↦ x * erlangPDF n μ x - d * erlangPDF n μ x
    from funext fun _ ↦ by ring, integral_sub hint1 hint2]
  simp_rw [mul_erlangPDF_eq n hμ.ne', integral_const_mul, integral_Ioi_erlangPDF hμ d]

@[simp] lemma erlangExpectedExcess_zero (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    erlangExpectedExcess n μ 0 = (n + 1 : ℝ) / μ := by
  rw [erlangExpectedExcess_eq n hμ 0, erlangSurvival_zero hμ, mul_one, zero_mul, sub_zero]

/-- `ProbabilityTheory.erlangExpectedExcess n μ` is everywhere differentiable with derivative
`-erlangSurvival n μ d`. -/
theorem hasDerivAt_erlangExpectedExcess (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (d : ℝ) :
    HasDerivAt (erlangExpectedExcess n μ) (-erlangSurvival n μ d) d := by
  rw [show erlangExpectedExcess n μ =
    fun t ↦ ((n + 1 : ℝ) / μ) * erlangSurvival (n + 1) μ t - t * erlangSurvival n μ t
    from funext (erlangExpectedExcess_eq n hμ)]
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · have hev : (fun t ↦ ((n + 1 : ℝ) / μ) * erlangSurvival (n + 1) μ t -
        t * erlangSurvival n μ t) =ᶠ[𝓝 d] fun t ↦ (n + 1 : ℝ) / μ - t :=
      Filter.eventually_of_mem (Iio_mem_nhds hd) fun t ht ↦ by
        dsimp only; rw [erlangSurvival_of_nonpos hμ ht.le, erlangSurvival_of_nonpos hμ ht.le]; ring
    rw [erlangSurvival_of_nonpos hμ hd.le]
    simpa using ((hasDerivAt_const d ((n + 1 : ℝ) / μ)).fun_sub
      (hasDerivAt_id d)).congr_of_eventuallyEq hev
  · rw [erlangSurvival_zero hμ]
    have hS1 : HasDerivAt (erlangSurvival (n + 1) μ) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_left_right]
      refine ⟨tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun y hy ↦ by
          rw [slope_def_field, erlangSurvival_of_nonpos hμ (le_of_lt hy), erlangSurvival_zero hμ,
            sub_self, zero_div])), ?_⟩
      have hpos : slope (erlangSurvival (n + 1) μ) 0 =ᶠ[𝓝[>] 0]
          slope (fun t ↦ Real.exp (-(μ * t)) * expTaylorSum (n + 1) (μ * t)) 0 :=
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun y hy ↦ by
          rw [slope_def_field, slope_def_field,
            erlangSurvival_eq_exp_mul_expTaylorSum hμ (le_of_lt hy), erlangSurvival_zero hμ]
          simp)
      have hd0 := (hasDerivAt_exp_neg_mul_expTaylorSum (n + 1) μ 0).tendsto_slope
      have hd0_val : -(μ ^ (n + 1 + 1) * (0 : ℝ) ^ (n + 1) * Real.exp (-(μ * 0)) /
          ((n + 1)! : ℝ)) = 0 := by simp [zero_pow (Nat.succ_ne_zero n)]
      rw [hd0_val] at hd0
      exact (hd0.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)).congr' hpos.symm
    have hIdS : HasDerivAt (fun t ↦ t * erlangSurvival n μ t) 1 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hsl : slope (fun t ↦ t * erlangSurvival n μ t) 0 =ᶠ[𝓝[≠] 0] erlangSurvival n μ :=
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun y hy ↦ by
          rw [slope_def_field]; simp only [sub_zero, zero_mul]
          exact mul_div_cancel_left₀ _ hy)
      have hcont : ContinuousAt (erlangSurvival n μ) 0 :=
        (continuous_erlangSurvival n hμ).continuousAt
      rw [ContinuousAt, erlangSurvival_zero hμ] at hcont
      exact (hcont.mono_left nhdsWithin_le_nhds).congr' hsl.symm
    simpa using (hS1.const_mul ((n + 1 : ℝ) / μ)).fun_sub hIdS
  · have hdS1 := (hasDerivAt_erlangSurvival (n := n + 1) hμ hd).const_mul ((n + 1 : ℝ) / μ)
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 d := hasDerivAt_id d
    have hdIdS := hid.fun_mul (hasDerivAt_erlangSurvival (n := n) hμ hd)
    convert hdS1.fun_sub hdIdS using 1
    have hcancel : ((n + 1 : ℝ) / μ) * erlangPDF (n + 1) μ d = d * erlangPDF n μ d :=
      (mul_erlangPDF_eq n hμ.ne' d).symm
    linear_combination hcancel

/-- On $[0, \infty)$, `ProbabilityTheory.erlangExpectedExcess n μ` has within derivative
`-erlangSurvival n μ d`. -/
lemma hasDerivWithinAt_erlangExpectedExcess_Ici (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (d : ℝ) :
    HasDerivWithinAt (erlangExpectedExcess n μ) (-erlangSurvival n μ d) (Ici 0) d :=
  (hasDerivAt_erlangExpectedExcess n hμ d).hasDerivWithinAt

/-- Strict positivity of `ProbabilityTheory.erlangExpectedExcess` for $\mu > 0$. -/
theorem erlangExpectedExcess_pos (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (d : ℝ) :
    0 < erlangExpectedExcess n μ d := by
  rcases lt_or_ge d 0 with hd | hd
  · rw [erlangExpectedExcess_eq n hμ d, erlangSurvival_of_nonpos hμ hd.le,
      erlangSurvival_of_nonpos hμ hd.le]
    have h1 : (0 : ℝ) < (n + 1 : ℝ) / μ := by positivity
    linarith
  · have hsucc : erlangExpectedExcess n μ (d + 1) < erlangExpectedExcess n μ d :=
      strictAnti_of_hasDerivAt_neg (hasDerivAt_erlangExpectedExcess n hμ)
        (fun t ↦ neg_neg_iff_pos.mpr (erlangSurvival_pos hμ t)) (lt_add_one d)
    have hnonneg : 0 ≤ erlangExpectedExcess n μ (d + 1) := by
      rw [erlangExpectedExcess_def]; exact integral_nonneg fun _ ↦ le_max_right _ _
    linarith

/-- Shape increment identity for `ProbabilityTheory.erlangExpectedExcess`:
$\mathbb{E}[(X_{n+1} - d)^+] - \mathbb{E}[(X_n - d)^+] = \mu^{-1} \overline{F}_{n+1}(\mu, d)$. -/
theorem erlangExpectedExcess_succ_sub (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (d : ℝ) :
    erlangExpectedExcess (n + 1) μ d - erlangExpectedExcess n μ d =
      (1 / μ) * erlangSurvival (n + 1) μ d := by
  rw [erlangExpectedExcess_eq (n + 1) hμ d, erlangExpectedExcess_eq n hμ d]
  rcases le_or_gt 0 d with hd | hd
  · rw [erlangSurvival_eq_exp_mul_expTaylorSum hμ hd, erlangSurvival_eq_exp_mul_expTaylorSum hμ hd,
      erlangSurvival_eq_exp_mul_expTaylorSum hμ hd, expTaylorSum_succ (n + 1), expTaylorSum_succ n]
    have hexp_eq : ((n + 1 + 1 : ℝ) / μ) * ((Real.exp (-(μ * d)) *
        ((μ * d) ^ (n + 2) / ((n + 2)! : ℝ)))) -
        d * (Real.exp (-(μ * d)) * ((μ * d) ^ (n + 1) / ((n + 1)! : ℝ))) = 0 := by
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ (n + 1), Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have hf1 : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      push_cast; field_simp; ring
    push_cast; linear_combination hexp_eq
  · rw [erlangSurvival_of_nonpos hμ hd.le, erlangSurvival_of_nonpos hμ hd.le,
      erlangSurvival_of_nonpos hμ hd.le]
    push_cast; ring

/-- Strictly larger Erlang shape gives strictly larger expected excess. -/
theorem erlangExpectedExcess_strictMono_shape {m n : ℕ} {μ : ℝ} (hμ : 0 < μ) (hmn : m < n)
    (d : ℝ) : erlangExpectedExcess m μ d < erlangExpectedExcess n μ d := by
  refine (strictMono_nat_of_lt_succ (f := fun k ↦ erlangExpectedExcess k μ d) fun k ↦ ?_) hmn
  have hdiff := erlangExpectedExcess_succ_sub k hμ d
  have hpos : 0 < (1 / μ) * erlangSurvival (k + 1) μ d :=
    mul_pos (one_div_pos.mpr hμ) (erlangSurvival_pos hμ d)
  linarith

/-- `ProbabilityTheory.erlangExpectedExcess n μ` is strictly decreasing on $[0, \infty)$. -/
theorem erlangExpectedExcess_strictAntiOn_Ici (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (erlangExpectedExcess n μ) (Ici 0) :=
  (strictAnti_of_hasDerivAt_neg (hasDerivAt_erlangExpectedExcess n hμ)
    fun t ↦ neg_neg_iff_pos.mpr (erlangSurvival_pos hμ t)).strictAntiOn (Ici 0)

/-- Expected excess tends to $0$ as the due date tends to $+\infty$. -/
theorem tendsto_erlangExpectedExcess_atTop (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (erlangExpectedExcess n μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d ↦ ((n + 1 : ℝ) / μ) * erlangSurvival (n + 1) μ d) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_erlangSurvival_atTop (n + 1) hμ)
  have h2 : Tendsto (fun d ↦ d * erlangSurvival n μ d) atTop (𝓝 0) := by
    have hbound : ∀ d ≥ max 1 μ⁻¹, d * erlangSurvival n μ d ≤
        (expTaylorSum n 1 * μ⁻¹) * ((μ * d) ^ (n + 1) * Real.exp (-(μ * d))) := by
      intro d hd
      have hd0 : 0 ≤ d := zero_le_one.trans ((le_max_left 1 μ⁻¹).trans hd)
      have hμd1 : 1 ≤ μ * d := (mul_inv_cancel₀ hμ.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left ((le_max_right 1 μ⁻¹).trans hd) hμ.le)
      have hsum : expTaylorSum n (μ * d) ≤ (μ * d) ^ n * expTaylorSum n 1 := by
        rw [expTaylorSum_def, expTaylorSum_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hpow : (μ * d) ^ k ≤ (μ * d) ^ n :=
          pow_le_pow_right₀ hμd1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        rw [one_pow, one_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hpow (by positivity)
      rw [erlangSurvival_eq_exp_mul_expTaylorSum hμ hd0]
      calc d * (Real.exp (-(μ * d)) * expTaylorSum n (μ * d))
          ≤ d * (Real.exp (-(μ * d)) * ((μ * d) ^ n * expTaylorSum n 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le) hd0
        _ = (expTaylorSum n 1 * μ⁻¹) * ((μ * d) ^ (n + 1) * Real.exp (-(μ * d))) := by
            rw [pow_succ']; field_simp [hμ.ne']
    have hlim : Tendsto (fun d ↦ (expTaylorSum n 1 * μ⁻¹) *
        ((μ * d) ^ (n + 1) * Real.exp (-(μ * d)))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).comp
          (tendsto_id.const_mul_atTop hμ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (eventually_ge_atTop 0 |>.mono fun d hd ↦ mul_nonneg hd (erlangSurvival_pos hμ d).le)
      (eventually_ge_atTop (max 1 μ⁻¹) |>.mono hbound)
  simpa using (h1.sub h2).congr (fun d ↦ (erlangExpectedExcess_eq n hμ d).symm)

end ErlangExpectedExcess

/-! ### 2. Exponential-Tilt Erlang Integrals -/

section ExponentialTilt

/-- Exact integrability threshold for exponential tilting of an $\mathrm{Erlang}(n + 1, \mu)$
law: $e^{a x}$ is integrable iff $a < \mu$. -/
theorem integrable_exp_mul_gammaMeasure_iff (n : ℕ) {μ : ℝ} (hμ : 0 < μ) (a : ℝ) :
    Integrable (fun x ↦ Real.exp (a * x)) (gammaMeasure ((n : ℝ) + 1) μ) ↔ a < μ := by
  refine ⟨fun h ↦ ?_, fun ha ↦
    TauCeti.Probability.integrable_exp_mul_id_gammaMeasure (by positivity) hμ ha⟩
  by_contra hge
  exact TauCeti.Probability.not_integrable_exp_mul_id_gammaMeasure (a := (n : ℝ) + 1)
    (by positivity) hμ (not_lt.mp hge) h

/-- Moment-generating function identity for `gammaMeasure ((n : ℝ) + 1) μ` when $a < \mu$. -/
theorem integral_exp_mul_gammaMeasure (n : ℕ) {μ a : ℝ} (hμ : 0 < μ) (ha : a < μ) :
    ∫ x, Real.exp (a * x) ∂gammaMeasure ((n : ℝ) + 1) μ = (μ / (μ - a)) ^ (n + 1) := by
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure (a := (n : ℝ) + 1) (r := μ)
    (by positivity) hμ ha
  have hlhs : ∫ x, Real.exp (a * x) ∂gammaMeasure ((n : ℝ) + 1) μ =
      mgf id (gammaMeasure ((n : ℝ) + 1) μ) a := by simp [mgf]
  have hone : (1 - a / μ) ^ (-((n : ℝ) + 1)) = ((μ - a) / μ) ^ (-((n : ℝ) + 1)) := by
    congr 1; field_simp
  rw [hlhs, hmgf, hone, Real.rpow_neg (div_nonneg (sub_nonneg.mpr ha.le) hμ.le),
    Real.div_rpow (sub_nonneg.mpr ha.le) hμ.le, inv_div,
    ← Real.div_rpow hμ.le (sub_nonneg.mpr ha.le), ← Nat.cast_succ, Real.rpow_natCast]

/-- Tail exponential-tilt integrability of `ProbabilityTheory.erlangPDF` when $a < \mu$. -/
theorem integrableOn_Ioi_exp_mul_erlangPDF (n : ℕ) {μ a : ℝ} (hμ : 0 < μ) (ha : a < μ) (d : ℝ) :
    IntegrableOn (fun x ↦ Real.exp (a * x) * erlangPDF n μ x) (Ioi d) := by
  have hint : Integrable (fun x ↦ erlangPDF n μ x * Real.exp (a * x)) := by
    have hgam := (TauCeti.Probability.integrable_gammaMeasure_iff (a := (n : ℝ) + 1) (r := μ)
      (by positivity) hμ).mp ((integrable_exp_mul_gammaMeasure_iff n hμ a).mpr ha)
    simpa [erlangPDF_eq_gammaPDFReal, smul_eq_mul] using hgam
  exact (hint.congr (ae_of_all _ fun x ↦ mul_comm _ _)).integrableOn

/-- Divergence of the tail exponential-tilt integral of `ProbabilityTheory.erlangPDF` when
$\mu \le a$. -/
theorem not_integrableOn_Ioi_exp_mul_erlangPDF (n : ℕ) {μ a : ℝ} (hμ : 0 < μ) (ha : μ ≤ a)
    (d : ℝ) : ¬ IntegrableOn (fun x ↦ Real.exp (a * x) * erlangPDF n μ x) (Ioi d) := by
  intro hint
  let c : ℝ := max d 1
  have hconst_le : ∀ x ∈ Ioi c, μ ^ (n + 1) / (n ! : ℝ) ≤
      Real.exp (a * x) * erlangPDF n μ x := by
    intro x hx
    have hx1 : (1 : ℝ) < x := (le_max_right d 1).trans_lt hx
    rw [erlangPDF_of_nonneg n μ (zero_le_one.trans hx1.le)]
    have hexp : 1 ≤ Real.exp (a * x) * Real.exp (-(μ * x)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hpow : 1 ≤ x ^ n := one_le_pow₀ hx1.le
    calc μ ^ (n + 1) / (n ! : ℝ) = (μ ^ (n + 1) / (n ! : ℝ)) * 1 * 1 := by ring
      _ ≤ (μ ^ (n + 1) / (n ! : ℝ)) * x ^ n * (Real.exp (a * x) * Real.exp (-(μ * x))) := by
          gcongr
      _ = Real.exp (a * x) * (μ ^ (n + 1) * x ^ n * Real.exp (-(μ * x)) / (n ! : ℝ)) := by ring
  have hint_c : IntegrableOn (fun _ : ℝ ↦ μ ^ (n + 1) / (n ! : ℝ)) (Ioi c) := by
    refine Integrable.mono' (hint.mono_set (Ioi_subset_Ioi (le_max_left d 1)))
      aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hconst_le x hx
  rw [integrableOn_const_iff] at hint_c
  rcases hint_c with hzero | hfin
  · rw [eNorm_eq_zero] at hzero
    exact absurd hzero (by positivity)
  · exact absurd hfin (by simp [Real.volume_Ioi])

/-- Exponential-tilt tail integral identity for $a < \mu$. -/
theorem integral_Ioi_exp_mul_erlangPDF (n : ℕ) {μ a : ℝ} (hμ : 0 < μ) (ha : a < μ) (d : ℝ) :
    ∫ x in Ioi d, Real.exp (a * x) * erlangPDF n μ x =
      (μ / (μ - a)) ^ (n + 1) * erlangSurvival n (μ - a) d := by
  have hma : 0 < μ - a := sub_pos.mpr ha
  have hpt : ∀ x : ℝ, Real.exp (a * x) * erlangPDF n μ x =
      (μ / (μ - a)) ^ (n + 1) * erlangPDF n (μ - a) x := fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [erlangPDF_of_nonneg n μ hx, erlangPDF_of_nonneg n (μ - a) hx, div_pow]
      have hexp : Real.exp (a * x) * Real.exp (-(μ * x)) = Real.exp (-((μ - a) * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hma_ne : μ - a ≠ 0 := hma.ne'
      calc Real.exp (a * x) * (μ ^ (n + 1) * x ^ n * Real.exp (-(μ * x)) / (n ! : ℝ))
          = μ ^ (n + 1) * x ^ n * (Real.exp (a * x) * Real.exp (-(μ * x))) / (n ! : ℝ) := by ring
        _ = (μ ^ (n + 1) / (μ - a) ^ (n + 1)) *
              ((μ - a) ^ (n + 1) * x ^ n * Real.exp (-((μ - a) * x)) / (n ! : ℝ)) := by
            rw [hexp]; field_simp
    · rw [erlangPDF_of_neg n μ hx, erlangPDF_of_neg n (μ - a) hx, mul_zero, mul_zero]
  simp_rw [hpt]
  rw [integral_const_mul, integral_Ioi_erlangPDF hma d]

/-- Exponential-tilt interval integral on $(0, d]$ for $a \ne \mu$ and $d \ge 0$. -/
theorem integral_Ioc_exp_mul_erlangPDF (n : ℕ) {μ a d : ℝ} (hμ : 0 < μ) (ha : a ≠ μ)
    (hd : 0 ≤ d) :
    ∫ x in Ioc 0 d, Real.exp (a * x) * erlangPDF n μ x =
      (μ / (μ - a)) ^ (n + 1) *
        (1 - Real.exp (-((μ - a) * d)) *
          ∑ k ∈ Finset.range (n + 1), ((μ - a) * d) ^ k / (k ! : ℝ)) := by
  have hma : μ - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hpt : ∀ x ∈ Ioc 0 d, Real.exp (a * x) * erlangPDF n μ x =
      (μ / (μ - a)) ^ (n + 1) *
        ((μ - a) ^ (n + 1) * x ^ n * Real.exp (-((μ - a) * x)) / (n ! : ℝ)) := by
    intro x hx
    rw [erlangPDF_of_nonneg n μ hx.1.le, div_pow]
    have hexp : Real.exp (a * x) * Real.exp (-(μ * x)) = Real.exp (-((μ - a) * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (a * x) * (μ ^ (n + 1) * x ^ n * Real.exp (-(μ * x)) / (n ! : ℝ))
        = μ ^ (n + 1) * x ^ n * (Real.exp (a * x) * Real.exp (-(μ * x))) / (n ! : ℝ) := by ring
      _ = (μ ^ (n + 1) / (μ - a) ^ (n + 1)) *
            ((μ - a) ^ (n + 1) * x ^ n * Real.exp (-((μ - a) * x)) / (n ! : ℝ)) := by
          rw [hexp]; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul,
    ← intervalIntegral.integral_of_le hd]
  let F : ℝ → ℝ := fun t ↦ -(Real.exp (-((μ - a) * t)) * expTaylorSum n ((μ - a) * t))
  have hderiv : ∀ t ∈ uIcc 0 d, HasDerivAt F
      ((μ - a) ^ (n + 1) * t ^ n * Real.exp (-((μ - a) * t)) / (n ! : ℝ)) t := fun t _ ↦ by
    simpa [F] using (hasDerivAt_exp_neg_mul_expTaylorSum n (μ - a) t).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 d)]
  dsimp only [F]
  rw [mul_zero, neg_zero, Real.exp_zero, expTaylorSum_zero_right, mul_one, expTaylorSum_def]
  ring

/-- Exponential-tilt interval integral on $(0, d]$ at the critical rate $a = \mu$ for $d \ge 0$. -/
theorem integral_Ioc_exp_eq_mul_erlangPDF (n : ℕ) (μ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∫ x in Ioc 0 d, Real.exp (μ * x) * erlangPDF n μ x =
      (μ * d) ^ (n + 1) / ((n + 1)! : ℝ) := by
  have hpt : ∀ x ∈ Ioc 0 d, Real.exp (μ * x) * erlangPDF n μ x =
      (μ ^ (n + 1) / (n ! : ℝ)) * x ^ n := by
    intro x hx
    rw [erlangPDF_of_nonneg n μ hx.1.le]
    have hexp : Real.exp (μ * x) * Real.exp (-(μ * x)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp (μ * x) * (μ ^ (n + 1) * x ^ n * Real.exp (-(μ * x)) / (n ! : ℝ))
        = (μ ^ (n + 1) / (n ! : ℝ)) * x ^ n * (Real.exp (μ * x) * Real.exp (-(μ * x))) := by ring
      _ = (μ ^ (n + 1) / (n ! : ℝ)) * x ^ n := by rw [hexp, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul,
    ← intervalIntegral.integral_of_le hd, integral_pow]
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    sub_zero]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

end ExponentialTilt

/-! ### 3. Finite-Buffer $M/M/1/n_0$ Steady State and Erlang Sojourn Mixture -/

section MM1FiniteBuffer

/-- Stationary state probability $\pi_n = \rho^n / \sum_{k=0}^{n_0} \rho^k$ ($n \le n_0$) of a
finite-buffer $M/M/1/n_0$ queue with traffic intensity $\rho$. -/
def mm1FinSteadyState (ρ : ℝ) (n₀ n : ℕ) : ℝ :=
  if n ≤ n₀ then ρ ^ n / ∑ k ∈ Finset.range (n₀ + 1), ρ ^ k else 0

lemma mm1FinSteadyState_def (ρ : ℝ) (n₀ n : ℕ) :
    mm1FinSteadyState ρ n₀ n =
      if n ≤ n₀ then ρ ^ n / ∑ k ∈ Finset.range (n₀ + 1), ρ ^ k else 0 := rfl

@[simp, grind =] lemma mm1FinSteadyState_of_gt {ρ : ℝ} {n₀ n : ℕ} (hn : n₀ < n) :
    mm1FinSteadyState ρ n₀ n = 0 := by
  rw [mm1FinSteadyState_def, ite_eq_right (not_le.mpr hn)]

lemma mm1FinSteadyState_of_le {ρ : ℝ} {n₀ n : ℕ} (hn : n ≤ n₀) :
    mm1FinSteadyState ρ n₀ n = ρ ^ n / ∑ k ∈ Finset.range (n₀ + 1), ρ ^ k := by
  rw [mm1FinSteadyState_def, ite_eq_left hn]

private lemma sum_geom_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (n₀ : ℕ) :
    0 < ∑ k ∈ Finset.range (n₀ + 1), ρ ^ k := by
  have h0 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (n₀ + 1), ρ ^ k := by
    simpa using Finset.single_le_sum (f := fun k ↦ ρ ^ k)
      (fun k _ ↦ pow_nonneg hρ k) (Finset.mem_range.mpr (Nat.succ_pos n₀))
  linarith

/-- Normalization of `ProbabilityTheory.mm1FinSteadyState`: probabilities over
$0 \le n \le n_0$ sum to $1$. -/
theorem sum_mm1FinSteadyState_eq_one {ρ : ℝ} (hρ : 0 ≤ ρ) (n₀ : ℕ) :
    ∑ n ∈ Finset.range (n₀ + 1), mm1FinSteadyState ρ n₀ n = 1 := by
  have hcongr : ∀ n ∈ Finset.range (n₀ + 1),
      mm1FinSteadyState ρ n₀ n = ρ ^ n / ∑ k ∈ Finset.range (n₀ + 1), ρ ^ k := fun n hn ↦
    mm1FinSteadyState_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, div_self (sum_geom_pos hρ n₀).ne']

theorem mm1FinSteadyState_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (n₀ n : ℕ) :
    0 ≤ mm1FinSteadyState ρ n₀ n := by
  rcases le_or_gt n n₀ with hn | hn
  · rw [mm1FinSteadyState_of_le hn]; exact div_nonneg (pow_nonneg hρ n) (sum_geom_pos hρ n₀).le
  · rw [mm1FinSteadyState_of_gt hn]

theorem mm1FinSteadyState_pos {ρ : ℝ} (hρ : 0 < ρ) {n₀ n : ℕ} (hn : n ≤ n₀) :
    0 < mm1FinSteadyState ρ n₀ n := by
  rw [mm1FinSteadyState_of_le hn]; exact div_pos (pow_pos hρ n) (sum_geom_pos hρ.le n₀)

/-- Detailed balance recurrence $\pi_{n+1} = \rho \pi_n$ for $n < n_0$. -/
theorem mm1FinSteadyState_succ (ρ : ℝ) {n₀ n : ℕ} (hn : n < n₀) :
    mm1FinSteadyState ρ n₀ (n + 1) = ρ * mm1FinSteadyState ρ n₀ n := by
  rw [mm1FinSteadyState_of_le (Nat.succ_le_of_lt hn), mm1FinSteadyState_of_le hn.le, pow_succ']
  ring

/-- Joining probability $\sum_{n < n_0} \pi_n$ in an $M/M/1/n_0$ queue is strictly increasing in the
buffer capacity $n_0$ for $\rho > 0$. -/
theorem sum_mm1FinSteadyState_range_mono {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMono (fun n₀ ↦ ∑ n ∈ Finset.range n₀, mm1FinSteadyState ρ n₀ n) := by
  refine strictMono_nat_of_lt_succ fun n₀ ↦ ?_
  have hsum0 : ∑ n ∈ Finset.range n₀, mm1FinSteadyState ρ n₀ n =
      1 - mm1FinSteadyState ρ n₀ n₀ := by
    have h := sum_mm1FinSteadyState_eq_one hρ.le n₀; rw [Finset.sum_range_succ] at h; linarith
  have hsum1 : ∑ n ∈ Finset.range (n₀ + 1), mm1FinSteadyState ρ (n₀ + 1) n =
      1 - mm1FinSteadyState ρ (n₀ + 1) (n₀ + 1) := by
    have h := sum_mm1FinSteadyState_eq_one hρ.le (n₀ + 1); rw [Finset.sum_range_succ] at h; linarith
  rw [hsum0, hsum1, sub_lt_sub_iff_left, mm1FinSteadyState_of_le le_rfl,
    mm1FinSteadyState_of_le le_rfl,
    div_lt_div_iff₀ (sum_geom_pos hρ.le (n₀ + 1)) (sum_geom_pos hρ.le n₀),
    Finset.mul_sum, Finset.mul_sum]
  have hsplit : ∑ k ∈ Finset.range (n₀ + 2), ρ ^ n₀ * ρ ^ k =
      ρ ^ n₀ + ∑ k ∈ Finset.range (n₀ + 1), ρ ^ n₀ * ρ ^ (k + 1) := by
    rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
  have hmatch : ∑ k ∈ Finset.range (n₀ + 1), ρ ^ (n₀ + 1) * ρ ^ k =
      ∑ k ∈ Finset.range (n₀ + 1), ρ ^ n₀ * ρ ^ (k + 1) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← pow_add, ← pow_add]; congr 1; ring
  rw [hsplit, hmatch]
  exact lt_add_of_pos_left _ (pow_pos hρ n₀)

/-- Conditional steady-state joining weight
$\pi_n / \sum_{k=0}^{n_0 - 1} \pi_k = (\lambda/\mu)^n / \sum_{k=0}^{n_0 - 1} (\lambda/\mu)^k$
for $n < n_0$. -/
def mm1FinJoinWeight (lam μ : ℝ) (n₀ n : ℕ) : ℝ :=
  if n < n₀ then (lam / μ) ^ n / ∑ k ∈ Finset.range n₀, (lam / μ) ^ k else 0

lemma mm1FinJoinWeight_def (lam μ : ℝ) (n₀ n : ℕ) :
    mm1FinJoinWeight lam μ n₀ n =
      if n < n₀ then (lam / μ) ^ n / ∑ k ∈ Finset.range n₀, (lam / μ) ^ k else 0 := rfl

@[simp, grind =] lemma mm1FinJoinWeight_of_ge {lam μ : ℝ} {n₀ n : ℕ} (hn : n₀ ≤ n) :
    mm1FinJoinWeight lam μ n₀ n = 0 := by rw [mm1FinJoinWeight_def, ite_eq_right (not_lt.mpr hn)]

lemma mm1FinJoinWeight_of_lt {lam μ : ℝ} {n₀ n : ℕ} (hn : n < n₀) :
    mm1FinJoinWeight lam μ n₀ n = (lam / μ) ^ n / ∑ k ∈ Finset.range n₀, (lam / μ) ^ k := by
  rw [mm1FinJoinWeight_def, ite_eq_left hn]

lemma mm1FinJoinWeight_eq_mm1FinSteadyState (lam μ : ℝ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (n : ℕ) :
    mm1FinJoinWeight lam μ n₀ n = mm1FinSteadyState (lam / μ) (n₀ - 1) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn₀
  rw [mm1FinJoinWeight_def, mm1FinSteadyState_def]; simp

/-- Normalization of `ProbabilityTheory.mm1FinJoinWeight` when $n_0 \ge 1$, $\lambda \ge 0$, and
$\mu > 0$. -/
theorem sum_mm1FinJoinWeight_eq_one {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam μ : ℝ} (hlam : 0 ≤ lam)
    (hμ : 0 < μ) : ∑ n ∈ Finset.range n₀, mm1FinJoinWeight lam μ n₀ n = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn₀
  simp_rw [mm1FinJoinWeight_eq_mm1FinSteadyState lam μ hn₀, Nat.add_sub_cancel]
  exact sum_mm1FinSteadyState_eq_one (div_nonneg hlam hμ.le) m

theorem mm1FinJoinWeight_nonneg {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (n₀ n : ℕ) :
    0 ≤ mm1FinJoinWeight lam μ n₀ n := by
  rcases lt_or_ge n n₀ with hn | hn
  · rw [mm1FinJoinWeight_of_lt hn]
    exact div_nonneg (pow_nonneg (div_nonneg hlam hμ) n)
      (Finset.sum_nonneg fun k _ ↦ pow_nonneg (div_nonneg hlam hμ) k)
  · rw [mm1FinJoinWeight_of_ge hn]

theorem mm1FinJoinWeight_zero_pos {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam μ : ℝ} (hlam : 0 ≤ lam)
    (hμ : 0 < μ) : 0 < mm1FinJoinWeight lam μ n₀ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn₀
  rw [mm1FinJoinWeight_of_lt (Nat.succ_pos m), pow_zero]
  exact div_pos zero_lt_one (sum_geom_pos (div_nonneg hlam hμ.le) m)

theorem mm1FinJoinWeight_pos {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) {n₀ n : ℕ}
    (hn : n < n₀) : 0 < mm1FinJoinWeight lam μ n₀ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hn)
  rw [mm1FinJoinWeight_eq_mm1FinSteadyState lam μ (Nat.succ_pos m), Nat.succ_sub_one]
  exact mm1FinSteadyState_pos (div_pos hlam hμ) (Nat.lt_succ_iff.mp hn)

/-- Probability density function of the conditional sojourn time of a joining customer in an
$M/M/1/n_0$ queue, as a finite mixture of $\mathrm{Erlang}(n + 1, \mu)$ densities. -/
def mm1FinSojournPDF (n₀ : ℕ) (lam μ x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range n₀, mm1FinJoinWeight lam μ n₀ n * erlangPDF n μ x

lemma mm1FinSojournPDF_def (n₀ : ℕ) (lam μ x : ℝ) :
    mm1FinSojournPDF n₀ lam μ x =
      ∑ n ∈ Finset.range n₀, mm1FinJoinWeight lam μ n₀ n * erlangPDF n μ x := rfl

@[simp] lemma mm1FinSojournPDF_zero (lam μ x : ℝ) : mm1FinSojournPDF 0 lam μ x = 0 := by
  simp [mm1FinSojournPDF_def]

@[simp] lemma mm1FinSojournPDF_of_neg (n₀ : ℕ) (lam μ : ℝ) {x : ℝ} (hx : x < 0) :
    mm1FinSojournPDF n₀ lam μ x = 0 := by simp [mm1FinSojournPDF_def, erlangPDF_of_neg _ _ hx]

/-- Survival function of the conditional sojourn time of a joining customer in an $M/M/1/n_0$
queue. -/
def mm1FinSojournSurvival (n₀ : ℕ) (lam μ d : ℝ) : ℝ :=
  ∑ n ∈ Finset.range n₀, mm1FinJoinWeight lam μ n₀ n * erlangSurvival n μ d

lemma mm1FinSojournSurvival_def (n₀ : ℕ) (lam μ d : ℝ) :
    mm1FinSojournSurvival n₀ lam μ d =
      ∑ n ∈ Finset.range n₀, mm1FinJoinWeight lam μ n₀ n * erlangSurvival n μ d := rfl

@[simp] lemma mm1FinSojournSurvival_zero (lam μ d : ℝ) : mm1FinSojournSurvival 0 lam μ d = 0 := by
  simp [mm1FinSojournSurvival_def]

lemma mm1FinSojournSurvival_zero_right {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam μ : ℝ} (hlam : 0 ≤ lam)
    (hμ : 0 < μ) : mm1FinSojournSurvival n₀ lam μ 0 = 1 := by
  simp [mm1FinSojournSurvival_def, erlangSurvival_zero hμ, sum_mm1FinJoinWeight_eq_one hn₀ hlam hμ]

lemma mm1FinSojournSurvival_pos {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam μ : ℝ} (hlam : 0 ≤ lam)
    (hμ : 0 < μ) (d : ℝ) : 0 < mm1FinSojournSurvival n₀ lam μ d := by
  rw [mm1FinSojournSurvival_def]
  exact Finset.sum_pos'
    (fun n _ ↦ mul_nonneg (mm1FinJoinWeight_nonneg hlam hμ.le n₀ n) (erlangSurvival_pos hμ d).le)
    ⟨0, Finset.mem_range.mpr hn₀,
      mul_pos (mm1FinJoinWeight_zero_pos hn₀ hlam hμ) (erlangSurvival_pos hμ d)⟩

@[fun_prop] lemma continuous_mm1FinSojournSurvival (n₀ : ℕ) (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Continuous (mm1FinSojournSurvival n₀ lam μ) := by
  rw [show mm1FinSojournSurvival n₀ lam μ =
    fun d ↦ ∑ n ∈ Finset.range n₀, mm1FinJoinWeight lam μ n₀ n * erlangSurvival n μ d
    from funext (mm1FinSojournSurvival_def n₀ lam μ)]
  fun_prop

/-- Hazard rate of the conditional sojourn time in a finite-buffer $M/M/1/n_0$ queue. -/
def mm1FinSojournHazard (n₀ : ℕ) (lam μ d : ℝ) : ℝ :=
  mm1FinSojournPDF n₀ lam μ d / mm1FinSojournSurvival n₀ lam μ d

lemma mm1FinSojournHazard_def (n₀ : ℕ) (lam μ d : ℝ) :
    mm1FinSojournHazard n₀ lam μ d =
      mm1FinSojournPDF n₀ lam μ d / mm1FinSojournSurvival n₀ lam μ d := rfl

lemma hasDerivAt_mm1FinSojournSurvival {n₀ : ℕ} {lam μ d : ℝ} (hμ : 0 < μ) (hd : 0 < d) :
    HasDerivAt (mm1FinSojournSurvival n₀ lam μ) (-mm1FinSojournPDF n₀ lam μ d) d := by
  rw [show mm1FinSojournSurvival n₀ lam μ =
      fun t ↦ ∑ n ∈ Finset.range n₀, mm1FinJoinWeight lam μ n₀ n * erlangSurvival n μ t
      from funext (mm1FinSojournSurvival_def n₀ lam μ),
    mm1FinSojournPDF_def, ← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum fun n _ ↦ by
    simpa only [mul_neg] using (hasDerivAt_erlangSurvival hμ hd).const_mul _

lemma hasDerivWithinAt_mm1FinSojournSurvival_Ici {n₀ : ℕ} {lam μ d : ℝ} (hμ : 0 < μ)
    (hd : 0 ≤ d) :
    HasDerivWithinAt (mm1FinSojournSurvival n₀ lam μ)
      (-mm1FinSojournPDF n₀ lam μ d) (Ici 0) d := by
  rw [show mm1FinSojournSurvival n₀ lam μ =
      fun t ↦ ∑ n ∈ Finset.range n₀, mm1FinJoinWeight lam μ n₀ n * erlangSurvival n μ t
      from funext (mm1FinSojournSurvival_def n₀ lam μ),
    mm1FinSojournPDF_def, ← Finset.sum_neg_distrib]
  exact HasDerivWithinAt.fun_sum fun n _ ↦ by
    simpa only [mul_neg] using (hasDerivWithinAt_erlangSurvival_Ici hμ hd).const_mul _

private lemma mm1FinSojournPDF_eq_exp_mul_expTaylorSum {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam μ d : ℝ}
    (hμ : 0 < μ) (hd : 0 ≤ d) :
    mm1FinSojournPDF n₀ lam μ d =
      (μ * Real.exp (-(μ * d)) / ∑ k ∈ Finset.range n₀, (lam / μ) ^ k) *
        expTaylorSum (n₀ - 1) (lam * d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn₀
  rw [mm1FinSojournPDF_def, Nat.add_sub_cancel, expTaylorSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [mm1FinJoinWeight_of_lt (Finset.mem_range.mp hn), erlangPDF_of_nonneg n μ hd]
  have hμn : μ ≠ 0 := hμ.ne'
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_pow, mul_pow, pow_succ]; field_simp

private lemma mm1FinSojournHazard_pos {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam μ d : ℝ} (hlam : 0 ≤ lam)
    (hμ : 0 < μ) (hd : 0 ≤ d) : 0 < mm1FinSojournHazard n₀ lam μ d := by
  rw [mm1FinSojournHazard_def]
  refine div_pos ?_ (mm1FinSojournSurvival_pos hn₀ hlam hμ d)
  rw [mm1FinSojournPDF_eq_exp_mul_expTaylorSum hn₀ hμ hd]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn₀
  have hZ := sum_geom_pos (div_nonneg hlam hμ.le) m
  have hE := expTaylorSum_pos (m := m + 1 - 1) (mul_nonneg hlam hd)
  positivity

private lemma sum_pow_mul_expTaylorSum (m : ℕ) (a b : ℝ) :
    ∑ n ∈ Finset.range (m + 1), a ^ n * expTaylorSum n b =
      ∑ j ∈ Finset.range (m + 1), a ^ j * expTaylorSum (m - j) (a * b) := by
  simp_rw [expTaylorSum_def, Finset.mul_sum]
  let S₁ : Finset (ℕ × ℕ) :=
    ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter (fun p ↦ p.2 ≤ p.1)
  let S₂ : Finset (ℕ × ℕ) :=
    ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter (fun q ↦ q.1 + q.2 ≤ m)
  have hL : ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        a ^ n * (b ^ k / (k ! : ℝ)) = ∑ p ∈ S₁, a ^ p.1 * (b ^ p.2 / (p.2 ! : ℝ)) := by
    symm; rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun _ _ ↦ rfl
  have hR : ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - j + 1),
        a ^ j * ((a * b) ^ k / (k ! : ℝ)) = ∑ q ∈ S₂, a ^ q.1 * ((a * b) ^ q.2 / (q.2 ! : ℝ)) := by
    symm; rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun _ _ ↦ rfl
  rw [hL, hR]
  refine Finset.sum_nbij' (fun p ↦ (p.1 - p.2, p.2)) (fun q ↦ (q.1 + q.2, q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
  · intro q hq
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢; omega
  · intro p hp; simp only [S₁, Finset.mem_filter] at hp; ext <;> simp [Nat.sub_add_cancel hp.2]
  · intro q _; ext <;> simp
  · intro p hp
    simp only [S₁, Finset.mem_filter] at hp
    have hpow : a ^ p.1 = a ^ (p.1 - p.2) * a ^ p.2 := by rw [← pow_add, Nat.sub_add_cancel hp.2]
    rw [hpow, mul_pow]; ring

private lemma mm1FinSojournSurvival_eq_exp_mul_sum {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam μ d : ℝ}
    (hμ : 0 < μ) (hd : 0 ≤ d) :
    mm1FinSojournSurvival n₀ lam μ d =
      (Real.exp (-(μ * d)) / ∑ k ∈ Finset.range n₀, (lam / μ) ^ k) *
        ∑ j ∈ Finset.range n₀, (lam / μ) ^ j * expTaylorSum (n₀ - 1 - j) (lam * d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn₀
  rw [mm1FinSojournSurvival_def, Nat.add_sub_cancel]
  have h1 : ∑ n ∈ Finset.range (m + 1), mm1FinJoinWeight lam μ (m + 1) n * erlangSurvival n μ d =
      (Real.exp (-(μ * d)) / ∑ k ∈ Finset.range (m + 1), (lam / μ) ^ k) *
        ∑ n ∈ Finset.range (m + 1), (lam / μ) ^ n * expTaylorSum n (μ * d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [mm1FinJoinWeight_of_lt (Finset.mem_range.mp hn),
      erlangSurvival_eq_exp_mul_expTaylorSum hμ hd]
    ring
  rw [h1, sum_pow_mul_expTaylorSum]
  have hmul : (lam / μ) * (μ * d) = lam * d := by have hμ0 : μ ≠ 0 := hμ.ne'; field_simp
  rw [hmul]

/-- Reciprocal hazard rate of the conditional finite-buffer $M/M/1/n_0$ sojourn time as a
weighted sum of truncated exponential Taylor ratios. -/
theorem inv_mm1FinSojournHazard_eq {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam μ d : ℝ} (hlam : 0 ≤ lam)
    (hμ : 0 < μ) (hd : 0 ≤ d) :
    (mm1FinSojournHazard n₀ lam μ d)⁻¹ =
      μ⁻¹ * ∑ j ∈ Finset.range n₀,
        (lam / μ) ^ j *
          (expTaylorSum (n₀ - 1 - j) (lam * d) / expTaylorSum (n₀ - 1) (lam * d)) := by
  have hZ : 0 < ∑ k ∈ Finset.range n₀, (lam / μ) ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn₀
    exact sum_geom_pos (div_nonneg hlam hμ.le) m
  have hE : 0 < expTaylorSum (n₀ - 1) (lam * d) := expTaylorSum_pos (mul_nonneg hlam hd)
  rw [mm1FinSojournHazard_def, inv_div, mm1FinSojournSurvival_eq_exp_mul_sum hn₀ hμ hd,
    mm1FinSojournPDF_eq_exp_mul_expTaylorSum hn₀ hμ hd]
  have hdiv : ∀ S : ℝ,
      ((Real.exp (-(μ * d)) / ∑ k ∈ Finset.range n₀, (lam / μ) ^ k) * S) /
        ((μ * Real.exp (-(μ * d)) / ∑ k ∈ Finset.range n₀, (lam / μ) ^ k) *
          expTaylorSum (n₀ - 1) (lam * d)) =
        μ⁻¹ * (S / expTaylorSum (n₀ - 1) (lam * d)) := fun S ↦ by
    have hexp : Real.exp (-(μ * d)) ≠ 0 := Real.exp_ne_zero _
    have hZ0 : (∑ k ∈ Finset.range n₀, (lam / μ) ^ k) ≠ 0 := hZ.ne'
    have hE0 : expTaylorSum (n₀ - 1) (lam * d) ≠ 0 := hE.ne'
    have hμ0 : μ ≠ 0 := hμ.ne'
    field_simp
  rw [hdiv]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma factorial_mul_le_factorial_mul {k m d : ℕ} (hk : k ≤ m) :
    (d + k)! * m ! ≤ k ! * (m + d)! := by
  have hch : Nat.choose (k + d) d ≤ Nat.choose (m + d) d :=
    Nat.choose_le_choose d (Nat.add_le_add_right hk d)
  have hmul := Nat.mul_le_mul_right (k ! * d ! * m !) hch
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d k)
  rw [Nat.add_sub_cancel_right] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d m)
  rw [Nat.add_sub_cancel_right] at h2
  have hL : Nat.choose (k + d) d * (k ! * d ! * m !) = (d + k)! * m ! := by
    calc Nat.choose (k + d) d * (k ! * d ! * m !)
        = (Nat.choose (k + d) d * d ! * k !) * m ! := by ring
      _ = (k + d)! * m ! := by rw [h1]
      _ = (d + k)! * m ! := by rw [Nat.add_comm k d]
  have hR : Nat.choose (m + d) d * (k ! * d ! * m !) = k ! * (m + d)! := by
    calc Nat.choose (m + d) d * (k ! * d ! * m !)
        = k ! * (Nat.choose (m + d) d * d ! * m !) := by ring
      _ = k ! * (m + d)! := by rw [h2]
  rwa [hL, hR] at hmul

/-- Strict anti-monotonicity on $[0, \infty)$ of `expTaylorSum m y / expTaylorSum M y` when
$m < M$. -/
theorem expTaylorSum_div_strictAntiOn {m M : ℕ} (hmM : m < M) :
    StrictAntiOn (fun y ↦ expTaylorSum m y / expTaylorSum M y) (Ici 0) := by
  have hcont : ContinuousOn (fun y ↦ expTaylorSum m y / expTaylorSum M y) (Ici 0) :=
    (continuous_expTaylorSum m).continuousOn.div (continuous_expTaylorSum M).continuousOn
      fun y hy ↦ (expTaylorSum_pos hy).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun y hy ↦ ?_
  rw [interior_Ici, mem_Ioi] at hy
  have hE_pos : 0 < expTaylorSum M y := expTaylorSum_pos hy.le
  rw [((hasDerivAt_expTaylorSum m y).fun_div (hasDerivAt_expTaylorSum M y) hE_pos.ne').deriv]
  let d : ℕ := M - m
  have hM_eq : M = m + d := (Nat.add_sub_of_le hmM.le).symm
  have hsplit : expTaylorSum M y = (∑ j ∈ Finset.range d, y ^ j / (j ! : ℝ)) +
      ∑ k ∈ Finset.range (m + 1), y ^ (d + k) / ((d + k)! : ℝ) := by
    rw [expTaylorSum_def, show M + 1 = d + (m + 1) by omega, Finset.sum_range_add]
  have hrem_pos : 0 < (∑ j ∈ Finset.range d, y ^ j / (j ! : ℝ)) * (y ^ m / (m ! : ℝ)) := by
    have h0 : 1 ≤ ∑ j ∈ Finset.range d, y ^ j / (j ! : ℝ) := by
      simpa using Finset.single_le_sum (f := fun j ↦ y ^ j / (j ! : ℝ))
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.sub_pos_of_lt hmM))
    exact mul_pos (zero_lt_one.trans_le h0) (by positivity)
  have hsum_le : expTaylorSum m y * (y ^ M / (M ! : ℝ)) ≤
      (∑ k ∈ Finset.range (m + 1), y ^ (d + k) / ((d + k)! : ℝ)) * (y ^ m / (m ! : ℝ)) := by
    rw [expTaylorSum_def, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_eq : y ^ k * y ^ M = y ^ (d + k) * y ^ m := by
      rw [← pow_add, ← pow_add, hM_eq]; congr 1; omega
    have hfac : ((d + k)! : ℝ) * (m ! : ℝ) ≤ (k ! : ℝ) * (M ! : ℝ) := by
      have hnat := factorial_mul_le_factorial_mul (d := d) hk_le
      rw [← hM_eq] at hnat; exact_mod_cast hnat
    calc (y ^ k / (k ! : ℝ)) * (y ^ M / (M ! : ℝ))
        = (y ^ k * y ^ M) / ((k ! : ℝ) * (M ! : ℝ)) := by ring
      _ ≤ (y ^ (d + k) * y ^ m) / (((d + k)! : ℝ) * (m ! : ℝ)) := by
          rw [hpow_eq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = (y ^ (d + k) / ((d + k)! : ℝ)) * (y ^ m / (m ! : ℝ)) := by ring
  have hneg : (expTaylorSum m y - y ^ m / (m ! : ℝ)) * expTaylorSum M y -
      expTaylorSum m y * (expTaylorSum M y - y ^ M / (M ! : ℝ)) < 0 := by
    rw [show (expTaylorSum m y - y ^ m / (m ! : ℝ)) * expTaylorSum M y -
        expTaylorSum m y * (expTaylorSum M y - y ^ M / (M ! : ℝ)) =
      expTaylorSum m y * (y ^ M / (M ! : ℝ)) - expTaylorSum M y * (y ^ m / (m ! : ℝ)) from by ring,
      hsplit, add_mul]
    linarith
  exact div_neg_of_neg_of_pos hneg (sq_pos_of_pos hE_pos)

/-- Weak anti-monotonicity on $[0, \infty)$ of `expTaylorSum m y / expTaylorSum M y` for
$m \le M$. -/
theorem expTaylorSum_div_antiOn {m M : ℕ} (hmM : m ≤ M) :
    AntitoneOn (fun y ↦ expTaylorSum m y / expTaylorSum M y) (Ici 0) := by
  rcases hmM.eq_or_lt with rfl | hlt
  · intro y₁ hy₁ y₂ hy₂ _
    dsimp only; rw [div_self (expTaylorSum_pos hy₁).ne', div_self (expTaylorSum_pos hy₂).ne']
  · exact (expTaylorSum_div_strictAntiOn hlt).antitoneOn

/-- Increasing the service rate $\mu$ strictly increases the finite-buffer $M/M/1/n_0$ sojourn
hazard rate at every $d \ge 0$. -/
theorem mm1FinSojournHazard_strictMono_rate {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam d v μ : ℝ}
    (hlam : 0 ≤ lam) (hd : 0 ≤ d) (hv : 0 < v) (hvu : v < μ) :
    mm1FinSojournHazard n₀ lam v d < mm1FinSojournHazard n₀ lam μ d := by
  have hμ : 0 < μ := hv.trans hvu
  rw [← inv_lt_inv₀ (mm1FinSojournHazard_pos hn₀ hlam hμ hd)
      (mm1FinSojournHazard_pos hn₀ hlam hv hd),
    inv_mm1FinSojournHazard_eq hn₀ hlam hμ hd, inv_mm1FinSojournHazard_eq hn₀ hlam hv hd]
  have hsum_le :
      ∑ j ∈ Finset.range n₀,
        (lam / μ) ^ j * (expTaylorSum (n₀ - 1 - j) (lam * d) / expTaylorSum (n₀ - 1) (lam * d)) ≤
      ∑ j ∈ Finset.range n₀,
        (lam / v) ^ j * (expTaylorSum (n₀ - 1 - j) (lam * d) / expTaylorSum (n₀ - 1) (lam * d)) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hlam hμ.le) (div_le_div_of_nonneg_left hlam hv hvu.le) j)
      (div_nonneg (expTaylorSum_nonneg (mul_nonneg hlam hd))
        (expTaylorSum_pos (mul_nonneg hlam hd)).le)
  have hsum_pos :
      0 < ∑ j ∈ Finset.range n₀,
        (lam / v) ^ j * (expTaylorSum (n₀ - 1 - j) (lam * d) / expTaylorSum (n₀ - 1) (lam * d)) :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (pow_nonneg (div_nonneg hlam hv.le) j)
      (div_nonneg (expTaylorSum_nonneg (mul_nonneg hlam hd))
        (expTaylorSum_pos (mul_nonneg hlam hd)).le))
      ⟨0, Finset.mem_range.mpr hn₀, by simp [div_self (expTaylorSum_pos (mul_nonneg hlam hd)).ne']⟩
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hμ.le)).trans_lt
    (mul_lt_mul_of_pos_right (inv_strictAnti₀ hv hvu) hsum_pos)

/-- The finite-buffer $M/M/1/n_0$ sojourn hazard rate is monotonically increasing in $d$ on
$[0, \infty)$. -/
theorem mm1FinSojournHazard_monoOn_Ici {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam μ : ℝ} (hlam : 0 ≤ lam)
    (hμ : 0 < μ) : MonotoneOn (mm1FinSojournHazard n₀ lam μ) (Ici 0) := by
  intro d₁ hd₁ d₂ hd₂ hle
  rw [← inv_le_inv₀ (mm1FinSojournHazard_pos hn₀ hlam hμ hd₂)
      (mm1FinSojournHazard_pos hn₀ hlam hμ hd₁),
    inv_mm1FinSojournHazard_eq hn₀ hlam hμ hd₂, inv_mm1FinSojournHazard_eq hn₀ hlam hμ hd₁]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr hμ.le)
  exact mul_le_mul_of_nonneg_left
    (expTaylorSum_div_antiOn (Nat.sub_le _ _) (mul_nonneg hlam hd₁) (mul_nonneg hlam hd₂)
      (mul_le_mul_of_nonneg_left hle hlam))
    (pow_nonneg (div_nonneg hlam hμ.le) j)

/-- Ratio of conditional finite-buffer $M/M/1/n_0$ sojourn survival functions at higher versus
lower rate is strictly decreasing on $[0, \infty)$. -/
theorem mm1FinSojournSurvival_div_strictAntiOn_Ici {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam v μ : ℝ}
    (hlam : 0 ≤ lam) (hv : 0 < v) (hvu : v < μ) :
    StrictAntiOn (fun d ↦ mm1FinSojournSurvival n₀ lam μ d / mm1FinSojournSurvival n₀ lam v d)
      (Ici 0) := by
  have hμ : 0 < μ := hv.trans hvu
  have hcont : ContinuousOn
      (fun d ↦ mm1FinSojournSurvival n₀ lam μ d / mm1FinSojournSurvival n₀ lam v d) (Ici 0) :=
    ((continuous_mm1FinSojournSurvival n₀ lam hμ).div (continuous_mm1FinSojournSurvival n₀ lam hv)
      fun d ↦ (mm1FinSojournSurvival_pos hn₀ hlam hv d).ne').continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun d hd ↦ ?_
  rw [interior_Ici] at hd
  rw [((hasDerivAt_mm1FinSojournSurvival (n₀ := n₀) (lam := lam) hμ hd).fun_div
    (hasDerivAt_mm1FinSojournSurvival (n₀ := n₀) (lam := lam) hv hd)
    (mm1FinSojournSurvival_pos hn₀ hlam hv d).ne').deriv]
  have hSμ : mm1FinSojournSurvival n₀ lam μ d ≠ 0 :=
    (mm1FinSojournSurvival_pos hn₀ hlam hμ d).ne'
  have hSv : mm1FinSojournSurvival n₀ lam v d ≠ 0 :=
    (mm1FinSojournSurvival_pos hn₀ hlam hv d).ne'
  have hid :
      ((-mm1FinSojournPDF n₀ lam μ d) * mm1FinSojournSurvival n₀ lam v d -
        mm1FinSojournSurvival n₀ lam μ d * (-mm1FinSojournPDF n₀ lam v d)) /
          (mm1FinSojournSurvival n₀ lam v d) ^ 2 =
      (mm1FinSojournSurvival n₀ lam μ d / mm1FinSojournSurvival n₀ lam v d) *
        (mm1FinSojournHazard n₀ lam v d - mm1FinSojournHazard n₀ lam μ d) := by
    rw [mm1FinSojournHazard_def, mm1FinSojournHazard_def]; field_simp [hSμ, hSv]; ring
  rw [hid]
  exact mul_neg_of_pos_of_neg
    (div_pos (mm1FinSojournSurvival_pos hn₀ hlam hμ d) (mm1FinSojournSurvival_pos hn₀ hlam hv d))
    (sub_neg.mpr (mm1FinSojournHazard_strictMono_rate hn₀ hlam hd.le hv hvu))

/-- Ratio of conditional finite-buffer $M/M/1/n_0$ sojourn survival functions at higher versus
lower rate tends to $0$ as $d \to \infty$. -/
theorem tendsto_mm1FinSojournSurvival_div_atTop {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {lam v μ : ℝ}
    (hlam : 0 ≤ lam) (hv : 0 < v) (hvu : v < μ) :
    Tendsto (fun d ↦ mm1FinSojournSurvival n₀ lam μ d / mm1FinSojournSurvival n₀ lam v d)
      atTop (𝓝 0) := by
  have hμ : 0 < μ := hv.trans hvu
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn₀
  let Zμ : ℝ := ∑ k ∈ Finset.range (m + 1), (lam / μ) ^ k
  let Zv : ℝ := ∑ k ∈ Finset.range (m + 1), (lam / v) ^ k
  have hZμ : 0 < Zμ := sum_geom_pos (div_nonneg hlam hμ.le) m
  have hZv : 0 < Zv := sum_geom_pos (div_nonneg hlam hv.le) m
  have hbound : ∀ d ≥ (0 : ℝ),
      mm1FinSojournSurvival (m + 1) lam μ d / mm1FinSojournSurvival (m + 1) lam v d ≤
        (Zv / Zμ) * Real.exp (-((μ - v) * d)) := by
    intro d hd
    rw [mm1FinSojournSurvival_eq_exp_mul_sum hn₀ hμ hd,
      mm1FinSojournSurvival_eq_exp_mul_sum hn₀ hv hd]
    have hsum_le :
        ∑ j ∈ Finset.range (m + 1), (lam / μ) ^ j * expTaylorSum (m + 1 - 1 - j) (lam * d) ≤
          ∑ j ∈ Finset.range (m + 1), (lam / v) ^ j * expTaylorSum (m + 1 - 1 - j) (lam * d) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg hlam hμ.le) (div_le_div_of_nonneg_left hlam hv hvu.le) j)
        (expTaylorSum_nonneg (mul_nonneg hlam hd))
    have hS_pos : 0 < ∑ j ∈ Finset.range (m + 1),
        (lam / v) ^ j * expTaylorSum (m + 1 - 1 - j) (lam * d) :=
      Finset.sum_pos' (fun j _ ↦ mul_nonneg (pow_nonneg (div_nonneg hlam hv.le) j)
        (expTaylorSum_nonneg (mul_nonneg hlam hd)))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), by simp [expTaylorSum_pos (mul_nonneg hlam hd)]⟩
    rw [div_le_iff₀ (mul_pos (div_pos (Real.exp_pos _) hZv) hS_pos)]
    have hexp_eq : Real.exp (-(μ * d)) = Real.exp (-((μ - v) * d)) * Real.exp (-(v * d)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp (-(μ * d)) / Zμ) * ∑ j ∈ Finset.range (m + 1),
            (lam / μ) ^ j * expTaylorSum (m + 1 - 1 - j) (lam * d)
        ≤ (Real.exp (-(μ * d)) / Zμ) * ∑ j ∈ Finset.range (m + 1),
            (lam / v) ^ j * expTaylorSum (m + 1 - 1 - j) (lam * d) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg (Real.exp_pos _).le hZμ.le)
      _ = ((Zv / Zμ) * Real.exp (-((μ - v) * d))) *
            ((Real.exp (-(v * d)) / Zv) * ∑ j ∈ Finset.range (m + 1),
              (lam / v) ^ j * expTaylorSum (m + 1 - 1 - j) (lam * d)) := by
          rw [hexp_eq]; field_simp [hZv.ne', hZμ.ne']
  have hnonneg : ∀ d : ℝ,
      0 ≤ mm1FinSojournSurvival (m + 1) lam μ d / mm1FinSojournSurvival (m + 1) lam v d :=
    fun d ↦ div_nonneg (mm1FinSojournSurvival_pos hn₀ hlam hμ d).le
      (mm1FinSojournSurvival_pos hn₀ hlam hv d).le
  have hlim : Tendsto (fun d : ℝ ↦ (Zv / Zμ) * Real.exp (-((μ - v) * d))) atTop (𝓝 0) := by
    have h1 :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hvu))
    simpa using tendsto_const_nhds.mul h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall hnonneg) (eventually_ge_atTop 0 |>.mono fun d hd ↦ hbound d hd)

end MM1FiniteBuffer

section Witnesses

/-- Concrete non-vacuity witness at shape $n = 1$ ($\mathrm{Erlang}(2, 2)$), rate $\mu = 2$,
lead time $d = 1$, and buffer $n_0 = 2$ with $\rho = 1/2$. -/
theorem erlangLeadTime_witness :
    erlangExpectedExcess 1 2 0 = 1 ∧ (erlangHazardRate 1 2 1)⁻¹ = 3 / 4 ∧
      mm1FinSteadyState (1 / 2) 2 1 = 2 / 7 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [erlangExpectedExcess_zero 1 (by norm_num)]; norm_num
  · rw [inv_erlangHazardRate_eq 1 (by norm_num) (by norm_num), Finset.sum_range_succ,
      Finset.sum_range_one]; norm_num
  · rw [mm1FinSteadyState_of_le (by norm_num), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; norm_num

end Witnesses

end ProbabilityTheory
