module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import PaperLib.Analysis.SpecialFunctions.IncompleteGammaTail
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Parameter Derivative and Geddes Series of the Upper Incomplete Gamma Function

This module develops the real analytic theory of the shape-parameter derivative
$\frac{\partial}{\partial s}\Gamma(s, x)$ of the upper incomplete Gamma function
`Real.upperIncompleteGamma` for $x > 0$, its exact power-series representation at positive integer
shapes $j \ge 1$ due to Geddes, Glasser, Moore, and Scott (1990), alternating-series remainder
bounds on $[0, 1]$, and exponential-tail remainder bounds for large $x > 0$ (Volkmer and Wood,
2014):

- **Integrability and differentiation under the integral sign**: for every $s \in \mathbb{R}$ and
  $x > 0$, $t \mapsto \log t \, t^{s - 1} \mathrm{e}^{-t}$ is Lebesgue integrable on $(x, \infty)$
  and $a \mapsto \Gamma(a, x)$ has derivative
  $\int_x^\infty \log t \, t^{s - 1} \mathrm{e}^{-t}\,\mathrm{d}t$ at $s$.
- **Geddes--Glasser--Moore--Scott integer-shape identity**: for every integer $j \ge 1$ and real
  $x > 0$,
  \[
    \left.\frac{\partial}{\partial a}\Gamma(a, x)\right|_{a = j}
    = \log x\,\Gamma(j, x) - \Gamma(j)\bigl(\log x + \gamma - H_{j - 1}\bigr)
      + \sum_{i = 0}^\infty \frac{(-1)^i x^{j + i}}{i!\,(j + i)^2}.
  \]
- **Small-argument alternating-series bounds**: for $j \ge 1$ and $x \in [0, 1]$, the Geddes
  series is nonnegative, satisfies the $n$-term Leibniz remainder estimate, and in particular obeys
  $|G_j(x)| \le x^j / j^2$ and $|G_1(x) - x| \le x^2 / 4$.
- **Large-argument tail bounds and asymptotics**: for every $s \in \mathbb{R}$ and $x > 0$,
  \[
    0 \le \frac{\partial}{\partial s}\Gamma(s, x) - \log x\,\Gamma(s, x)
    = \int_x^\infty \log(t / x)\,t^{s - 1}\mathrm{e}^{-t}\,\mathrm{d}t
    \le \frac{\Gamma(s + 1, x)}{x} - \Gamma(s, x),
  \]
  yielding quantitative $\mathcal{O}(x^{j - 1}\mathrm{e}^{-x})$ and $\mathcal{O}(x^{-j})$ decay as
  $x \to +\infty$ for $G_j(x) - \Gamma(j)(\log x + \gamma - H_{j - 1})$.

## References

* K. O. Geddes, M. L. Glasser, R. A. Moore, and T. C. Scott, *Evaluation of classes of definite
  integrals involving elementary functions via differentiation of special functions*, Applicable
  Algebra in Engineering, Communication and Computing 1 (1990), 149--165.
* H. Volkmer and J. J. Wood, *A note on the asymptotic expansion of the derivative of the
  incomplete gamma function*, Analysis and Applications 12 (2014), 107--115.
* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark (eds.), *NIST Handbook of
  Mathematical Functions*, Cambridge University Press, 2010, Sections 8.8 and 8.11.
* Lotte Weedage, Clara Stegehuis, Suzan Bayhan, *Impact of Multi-connectivity on Channel
  Capacity and Outage Probability in Wireless Networks*, arXiv:2104.09823 (2021) (source
  licensed under CC BY 4.0).

## Main declarations

* `Real.integrableOn_log_mul_rpow_mul_exp_neg_Ioi`, `Real.hasDerivAt_upperIncompleteGamma_left`,
  `Real.differentiableAt_upperIncompleteGamma_left`,
  `Real.differentiable_upperIncompleteGamma_left`,
  `Real.deriv_upperIncompleteGamma_left`: Lebesgue integrability and shape-parameter derivative of
  `Real.upperIncompleteGamma`.
* `Real.geddesIncompleteGammaTerm`, `Real.geddesIncompleteGammaSeries`,
  `Real.summable_geddesIncompleteGammaTerm`, `Real.deriv_upperIncompleteGamma_nat_left`:
  the Geddes--Glasser--Moore--Scott power series and its exact identity at positive integer shapes.
* `Real.geddesIncompleteGammaSeries_nonneg`, `Real.abs_geddesIncompleteGammaSeries_sub_sum_le`,
  `Real.abs_geddesIncompleteGammaSeries_le`, `Real.abs_geddesIncompleteGammaSeries_one_sub_le`:
  small-$x$ alternating-series positivity and remainder bounds on $[0, 1]$.
* `Real.deriv_upperIncompleteGamma_sub_log_mul_eq_integral`,
  `Real.deriv_upperIncompleteGamma_sub_log_mul_nonneg`,
  `Real.deriv_upperIncompleteGamma_sub_log_mul_le`,
  `Real.deriv_upperIncompleteGamma_sub_log_mul_le_div`,
  `Real.deriv_upperIncompleteGamma_one_sub_log_mul_eq`,
  `Real.geddesIncompleteGammaSeries_sub_eq_deriv_sub`,
  `Real.geddesIncompleteGammaSeries_sub_nonneg`,
  `Real.geddesIncompleteGammaSeries_sub_le`,
  `Real.geddesIncompleteGammaSeries_sub_le_rpow_mul_exp`,
  `Real.isBigO_geddesIncompleteGammaSeries_sub_rpow_mul_exp_atTop`,
  `Real.isBigO_geddesIncompleteGammaSeries_sub_rpow_atTop`,
  `Real.isBigO_geddesIncompleteGammaSeries_sub_atTop`:
  large-$x$ remainder bounds and asymptotic decay.
* `Real.deriv_upperIncompleteGamma_one_one`,
  `Real.deriv_upperIncompleteGamma_one_one_eq_expIntegralE1`,
  `Real.deriv_upperIncompleteGamma_one_one_pos`,
  `Real.deriv_upperIncompleteGamma_two_one`: concrete special-value benchmarks at $x = 1$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Integrability and differentiation with respect to the shape parameter -/

private lemma abs_log_le_abs_log_add_self {x t : ℝ} (hx : 0 < x) (ht : x ≤ t) :
    |Real.log t| ≤ |Real.log x| + t := by
  have ht0 : 0 < t := hx.trans_le ht
  rcases le_or_gt t 1 with ht1 | ht1
  · have hlog_t : Real.log t ≤ 0 := log_nonpos ht0.le ht1
    have hlog_le : Real.log x ≤ Real.log t := log_le_log hx ht
    have hlog_x : Real.log x ≤ 0 := hlog_le.trans hlog_t
    rw [abs_of_nonpos hlog_t, abs_of_nonpos hlog_x]
    linarith
  · have hlog_t : 0 < Real.log t := log_pos ht1
    have hle : Real.log t ≤ t - 1 := log_le_sub_one_of_pos ht0
    rw [abs_of_pos hlog_t]
    linarith [abs_nonneg (Real.log x)]

private lemma continuousOn_log_mul_rpow_mul_exp_neg (s : ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.log t * t ^ (s - 1) * Real.exp (-t)) (Ioi 0) :=
  fun t ht ↦ (((continuousAt_log (ne_of_gt ht)).mul
    (continuousAt_rpow_const t (s - 1) (Or.inl (ne_of_gt ht)))).mul
    (continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt

/-- For every `s : ℝ` and `0 < x`, the parameter-derivative kernel
`t ↦ log t * t ^ (s - 1) * exp (-t)` is Lebesgue integrable on `(x, ∞)`. -/
theorem integrableOn_log_mul_rpow_mul_exp_neg_Ioi (s : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.log t * t ^ (s - 1) * Real.exp (-t)) (Set.Ioi x) := by
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi x) :=
    integrableOn_rpow_mul_exp_neg_Ioi hx
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ s * Real.exp (-t)) (Ioi x) := by
    simpa only [add_sub_cancel_right] using integrableOn_rpow_mul_exp_neg_Ioi (s := s + 1) hx
  have hdom : IntegrableOn
      (fun t : ℝ ↦ |Real.log x| * (t ^ (s - 1) * Real.exp (-t)) + t ^ s * Real.exp (-t))
      (Ioi x) :=
    (hint0.const_mul |Real.log x|).add hint1
  refine hdom.mono'
    (((continuousOn_log_mul_rpow_mul_exp_neg s).mono
      (Ioi_subset_Ioi hx.le)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  have ht0 : 0 < t := hx.trans ht
  have hts : t * t ^ (s - 1) = t ^ s := by
    have h := rpow_add ht0 1 (s - 1)
    rw [rpow_one, add_sub_cancel] at h
    exact h.symm
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos ht0 _),
    abs_of_pos (exp_pos _)]
  calc
    |Real.log t| * t ^ (s - 1) * Real.exp (-t)
      ≤ (|Real.log x| + t) * (t ^ (s - 1) * Real.exp (-t)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_log_le_abs_log_add_self hx ht.le)
          (mul_nonneg (rpow_nonneg ht0.le _) (exp_nonneg _))
    _ = |Real.log x| * (t ^ (s - 1) * Real.exp (-t)) + t ^ s * Real.exp (-t) := by
        rw [add_mul, ← mul_assoc t, hts]

private lemma hasDerivAt_rpow_sub_one_mul_exp_neg {t : ℝ} (ht : 0 < t) (a : ℝ) :
    HasDerivAt (fun u : ℝ ↦ t ^ (u - 1) * Real.exp (-t))
      (Real.log t * t ^ (a - 1) * Real.exp (-t)) a := by
  have hrpow := (hasDerivAt_const a t).rpow ((hasDerivAt_id' a).sub_const 1) ht
  exact (hrpow.mul_const (Real.exp (-t))).congr_deriv (by ring)

/-- Differentiation under the integral sign for `Real.upperIncompleteGamma` with respect to its
first (shape) parameter: for every `s : ℝ` and `0 < x`, `a ↦ upperIncompleteGamma a x` has
derivative `∫ t in Set.Ioi x, log t * t ^ (s - 1) * exp (-t)` at `s`. -/
theorem hasDerivAt_upperIncompleteGamma_left (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun a : ℝ ↦ Real.upperIncompleteGamma a x)
      (∫ t in Set.Ioi x, Real.log t * t ^ (s - 1) * Real.exp (-t)) s := by
  let μ : Measure ℝ := volume.restrict (Ioi x)
  let F : ℝ → ℝ → ℝ := fun a t ↦ t ^ (a - 1) * Real.exp (-t)
  let F' : ℝ → ℝ → ℝ := fun a t ↦ Real.log t * t ^ (a - 1) * Real.exp (-t)
  let bound : ℝ → ℝ := fun t ↦ ‖F' (s - 1) t‖ + ‖F' (s + 1) t‖
  have hball : Metric.ball s 1 ∈ 𝓝 s := Metric.ball_mem_nhds s zero_lt_one
  have hF_meas : ∀ᶠ a in 𝓝 s, AEStronglyMeasurable (F a) μ :=
    Eventually.of_forall fun a ↦
      (integrableOn_rpow_mul_exp_neg_Ioi (s := a) hx).aestronglyMeasurable
  have hF_int : Integrable (F s) μ := integrableOn_rpow_mul_exp_neg_Ioi hx
  have hF'_meas : AEStronglyMeasurable (F' s) μ :=
    (integrableOn_log_mul_rpow_mul_exp_neg_Ioi s hx).aestronglyMeasurable
  have hbound_int : Integrable bound μ :=
    ((integrableOn_log_mul_rpow_mul_exp_neg_Ioi (s - 1) hx).norm).add
      ((integrableOn_log_mul_rpow_mul_exp_neg_Ioi (s + 1) hx).norm)
  have hbound : ∀ᵐ t ∂μ, ∀ a ∈ Metric.ball s 1, ‖F' a t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t) a ha
    have ht0 : 0 < t := hx.trans ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha
    dsimp only [F', bound]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos ht0 _),
      abs_of_pos (exp_pos _)]
    rcases le_total t 1 with ht1 | ht1
    · have hrpow : t ^ (a - 1) ≤ t ^ (s - 1 - 1) :=
        rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith [ha.1])
      have hle : |Real.log t| * t ^ (a - 1) * Real.exp (-t) ≤
          |Real.log t| * t ^ (s - 1 - 1) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)) (exp_nonneg _)
      exact hle.trans (le_add_of_nonneg_right (by positivity))
    · have hrpow : t ^ (a - 1) ≤ t ^ (s + 1 - 1) :=
        rpow_le_rpow_of_exponent_le ht1 (by linarith [ha.2])
      have hle : |Real.log t| * t ^ (a - 1) * Real.exp (-t) ≤
          |Real.log t| * t ^ (s + 1 - 1) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)) (exp_nonneg _)
      exact hle.trans (le_add_of_nonneg_left (by positivity))
  have hdiff : ∀ᵐ t ∂μ, ∀ a ∈ Metric.ball s 1, HasDerivAt (F · t) (F' a t) a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t) a _
    exact hasDerivAt_rpow_sub_one_mul_exp_neg (hx.trans ht) a
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    hbound hbound_int hdiff).2
  exact hmain.congr_of_eventuallyEq
    (Eventually.of_forall fun a ↦ upperIncompleteGamma_eq_integral hx.le)

/-- For every `s : ℝ` and `0 < x`, `a ↦ upperIncompleteGamma a x` is differentiable at `s`. -/
theorem differentiableAt_upperIncompleteGamma_left (s : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (fun a : ℝ ↦ Real.upperIncompleteGamma a x) s :=
  (hasDerivAt_upperIncompleteGamma_left s hx).differentiableAt

/-- For every `0 < x`, `a ↦ upperIncompleteGamma a x` is differentiable on all of `ℝ`. -/
theorem differentiable_upperIncompleteGamma_left {x : ℝ} (hx : 0 < x) :
    Differentiable ℝ (fun a : ℝ ↦ Real.upperIncompleteGamma a x) :=
  fun s ↦ differentiableAt_upperIncompleteGamma_left s hx

/-- Formula for the first-parameter derivative of `Real.upperIncompleteGamma`: for every `s : ℝ`
and `0 < x`,
`deriv (fun a ↦ upperIncompleteGamma a x) s = ∫ t in Set.Ioi x, log t * t ^ (s - 1) * exp (-t)`. -/
theorem deriv_upperIncompleteGamma_left (s : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a x) s =
      ∫ t in Set.Ioi x, Real.log t * t ^ (s - 1) * Real.exp (-t) :=
  (hasDerivAt_upperIncompleteGamma_left s hx).deriv

/-! ### Geddes–Glasser–Moore–Scott series at positive integer shapes -/

/-- The `i`-th term `(-1) ^ i * x ^ (j + i) / (i! * (j + i) ^ 2)` of the
Geddes–Glasser–Moore–Scott power series for the shape-parameter derivative of `upperIncompleteGamma`
at positive integer shape `j`. -/
def geddesIncompleteGammaTerm (j : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * x ^ (j + i) / ((i.factorial : ℝ) * ((j + i : ℕ) : ℝ) ^ 2)

/-- Definitional unfolding lemma for `Real.geddesIncompleteGammaTerm`. -/
theorem geddesIncompleteGammaTerm_def :
    geddesIncompleteGammaTerm = fun (j : ℕ) (x : ℝ) (i : ℕ) ↦
      (-1 : ℝ) ^ i * x ^ (j + i) / ((i.factorial : ℝ) * ((j + i : ℕ) : ℝ) ^ 2) := by
  rfl

/-- Pointwise evaluation of `Real.geddesIncompleteGammaTerm`. -/
@[simp, grind =]
theorem geddesIncompleteGammaTerm_apply (j : ℕ) (x : ℝ) (i : ℕ) :
    geddesIncompleteGammaTerm j x i =
      (-1 : ℝ) ^ i * x ^ (j + i) / ((i.factorial : ℝ) * ((j + i : ℕ) : ℝ) ^ 2) := by
  rfl

/-- The Geddes–Glasser–Moore–Scott entire power series
`G_j(x) = ∑' i : ℕ, (-1) ^ i * x ^ (j + i) / (i! * (j + i) ^ 2)`. -/
def geddesIncompleteGammaSeries (j : ℕ) (x : ℝ) : ℝ :=
  ∑' i : ℕ, geddesIncompleteGammaTerm j x i

/-- Definitional unfolding lemma for `Real.geddesIncompleteGammaSeries`. -/
theorem geddesIncompleteGammaSeries_def :
    geddesIncompleteGammaSeries =
      fun (j : ℕ) (x : ℝ) ↦ ∑' i : ℕ, geddesIncompleteGammaTerm j x i := by
  rfl

/-- Pointwise evaluation of `Real.geddesIncompleteGammaSeries`. -/
@[simp, grind =]
theorem geddesIncompleteGammaSeries_apply (j : ℕ) (x : ℝ) :
    geddesIncompleteGammaSeries j x = ∑' i : ℕ, geddesIncompleteGammaTerm j x i := by
  rfl

/-- For every `1 ≤ j`, the Geddes series vanishes at `x = 0`. -/
theorem geddesIncompleteGammaSeries_zero_right {j : ℕ} (hj : 1 ≤ j) :
    geddesIncompleteGammaSeries j 0 = 0 := by
  rw [geddesIncompleteGammaSeries_apply]
  have hterm : ∀ i : ℕ, geddesIncompleteGammaTerm j 0 i = 0 := fun i ↦ by
    rw [geddesIncompleteGammaTerm_apply, zero_pow (by omega : j + i ≠ 0), mul_zero, zero_div]
  simp only [hterm, tsum_zero]

/-- For every `1 ≤ j` and `x : ℝ`, the sequence `geddesIncompleteGammaTerm j x` is summable. -/
theorem summable_geddesIncompleteGammaTerm {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    Summable (geddesIncompleteGammaTerm j x) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |x|).mul_left (|x| ^ j))
    fun i ↦ ?_
  rw [geddesIncompleteGammaTerm_apply, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_pow, pow_add, mul_div_assoc]
  have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos i)
  have hji_ge : (1 : ℝ) ≤ ((j + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + i)
  have hsq_ge : (1 : ℝ) ≤ ((j + i : ℕ) : ℝ) ^ 2 := by nlinarith
  rw [abs_of_pos (mul_pos hfac_pos (by positivity))]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) i) hfac_pos
      (le_mul_of_one_le_right hfac_pos.le hsq_ge))
    (pow_nonneg (abs_nonneg x) j)

private def lowerGammaSeriesTerm (j : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * x ^ (j + i) / ((i.factorial : ℝ) * ((j + i : ℕ) : ℝ))

private lemma summable_lowerGammaSeriesTerm {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    Summable (lowerGammaSeriesTerm j x) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |x|).mul_left (|x| ^ j))
    fun i ↦ ?_
  dsimp only [lowerGammaSeriesTerm]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    pow_add, mul_div_assoc]
  have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos i)
  have hji_ge : (1 : ℝ) ≤ ((j + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + i)
  rw [abs_of_pos (mul_pos hfac_pos (by positivity))]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) i) hfac_pos
      (le_mul_of_one_le_right hfac_pos.le hji_ge))
    (pow_nonneg (abs_nonneg x) j)

private lemma lowerIncompleteGamma_nat_eq_tsum {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.lowerIncompleteGamma (j : ℝ) x = ∑' i : ℕ, lowerGammaSeriesTerm j x i := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, TauCeti.lowerIncompleteGamma_one hx]
    have hexp : Real.exp (-x) = ∑' i : ℕ, (-x) ^ i / (i.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hsplit := (Real.summable_pow_div_factorial (-x)).tsum_eq_zero_add
    rw [hexp, hsplit]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [show 1 - (1 + ∑' b : ℕ, (-x) ^ (b + 1) / ((b + 1).factorial : ℝ)) =
        -(∑' b : ℕ, (-x) ^ (b + 1) / ((b + 1).factorial : ℝ)) by ring, ← tsum_neg]
    refine tsum_congr fun i ↦ ?_
    dsimp only [lowerGammaSeriesTerm]
    have hfac : ((i + 1).factorial : ℝ) = ((i + 1 : ℕ) : ℝ) * (i.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ i
    have h1i : (1 + i : ℕ) = i + 1 := Nat.add_comm 1 i
    rw [hfac, h1i, neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : ℝ)]
    ring
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    rw [Nat.cast_succ, TauCeti.lowerIncompleteGamma_add_one hk_pos hx, rpow_natCast, ih]
    have hexp : x ^ k * Real.exp (-x) =
        ∑' i : ℕ, (-1 : ℝ) ^ i * x ^ (k + i) / (i.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      rw [neg_eq_neg_one_mul x, mul_pow, pow_add]
      ring
    have hsum_exp : Summable (fun i : ℕ ↦ (-1 : ℝ) ^ i * x ^ (k + i) / (i.factorial : ℝ)) := by
      refine ((Real.summable_pow_div_factorial (-x)).mul_left (x ^ k)).congr fun i ↦ ?_
      rw [neg_eq_neg_one_mul x, mul_pow, pow_add]
      ring
    rw [← tsum_mul_left, hexp,
      ← ((summable_lowerGammaSeriesTerm hk x).mul_left (k : ℝ)).tsum_sub hsum_exp]
    have hdiff_sum : Summable (fun i : ℕ ↦
        (k : ℝ) * lowerGammaSeriesTerm k x i -
          (-1 : ℝ) ^ i * x ^ (k + i) / (i.factorial : ℝ)) :=
      ((summable_lowerGammaSeriesTerm hk x).mul_left (k : ℝ)).sub hsum_exp
    rw [hdiff_sum.tsum_eq_zero_add]
    have hzero : (k : ℝ) * lowerGammaSeriesTerm k x 0 -
        (-1 : ℝ) ^ 0 * x ^ (k + 0) / ((0 : ℕ).factorial : ℝ) = 0 := by
      dsimp only [lowerGammaSeriesTerm]
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      simp only [pow_zero, one_mul, add_zero, Nat.factorial_zero, Nat.cast_one]
      field_simp [hk_ne]
      ring
    rw [hzero, zero_add]
    refine tsum_congr fun m ↦ ?_
    dsimp only [lowerGammaSeriesTerm]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hexp_shift : k + (m + 1) = k + 1 + m := by omega
    rw [hfac, pow_succ (-1 : ℝ)]
    simp only [hexp_shift]
    have hcast : ((k + 1 + m : ℕ) : ℝ) = (k : ℝ) + 1 + (m : ℝ) := by push_cast; ring
    have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hkm_ne' : (k : ℝ) + 1 + (m : ℝ) ≠ 0 := by positivity
    have hm1_ne' : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [hcast, hm_cast]
    field_simp [hm1_ne', hfac_ne, hkm_ne']
    ring

private lemma geddesIncompleteGammaSeries_succ {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    geddesIncompleteGammaSeries (j + 1) x =
      (j : ℝ) * geddesIncompleteGammaSeries j x - TauCeti.lowerIncompleteGamma (j : ℝ) x := by
  rw [geddesIncompleteGammaSeries_apply, geddesIncompleteGammaSeries_apply,
    lowerIncompleteGamma_nat_eq_tsum hj hx, ← tsum_mul_left]
  have hsum1 := (summable_geddesIncompleteGammaTerm hj x).mul_left (j : ℝ)
  have hsum2 := summable_lowerGammaSeriesTerm hj x
  rw [← hsum1.tsum_sub hsum2, (hsum1.sub hsum2).tsum_eq_zero_add]
  have hj_ne : (j : ℝ) ≠ 0 := (Nat.cast_pos.2 hj).ne'
  have hzero : (j : ℝ) * geddesIncompleteGammaTerm j x 0 - lowerGammaSeriesTerm j x 0 = 0 := by
    rw [geddesIncompleteGammaTerm_apply]
    dsimp only [lowerGammaSeriesTerm]
    simp only [pow_zero, one_mul, add_zero, Nat.factorial_zero, Nat.cast_one]
    field_simp [hj_ne]
    ring
  rw [hzero, zero_add]
  refine (tsum_congr fun m ↦ ?_).symm
  rw [geddesIncompleteGammaTerm_apply, geddesIncompleteGammaTerm_apply]
  dsimp only [lowerGammaSeriesTerm]
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have hexp_shift : j + (m + 1) = j + 1 + m := by omega
  rw [hfac, pow_succ (-1 : ℝ)]
  simp only [hexp_shift]
  have hcast : ((j + 1 + m : ℕ) : ℝ) = (j : ℝ) + 1 + (m : ℝ) := by push_cast; ring
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hjm_ne' : (j : ℝ) + 1 + (m : ℝ) ≠ 0 := by positivity
  have hm1_ne' : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hcast, hm_cast]
  field_simp [hm1_ne', hfac_ne, hjm_ne']
  ring

private lemma tendsto_log_mul_rpow_mul_exp_neg_atTop (p : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.log t * t ^ p * Real.exp (-t)) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun t : ℝ ↦ t ^ (p + 1) * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 1) 1 zero_lt_one
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hlog_nonneg : 0 ≤ Real.log t := log_nonneg ht
  have hlog_le : Real.log t ≤ t := (log_le_sub_one_of_pos ht0).trans (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hlog_nonneg (rpow_nonneg ht0.le p))
    (exp_nonneg _))]
  calc
    Real.log t * t ^ p * Real.exp (-t)
      ≤ t * t ^ p * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog_le (rpow_nonneg ht0.le p))
          (exp_nonneg _)
    _ = t ^ (p + 1) * Real.exp (-t) := by
        rw [rpow_add_one ht0.ne' p]
        ring

private lemma deriv_upperIncompleteGamma_one_left {x : ℝ} (hx : 0 < x) :
    deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a x) 1 =
      Real.log x * Real.upperIncompleteGamma 1 x + Real.expIntegralE1 x := by
  rw [deriv_upperIncompleteGamma_left 1 hx, upperIncompleteGamma_one_left hx.le,
    expIntegralE1_apply]
  have hint_log : IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioi x) := by
    refine (integrableOn_log_mul_rpow_mul_exp_neg_Ioi 1 hx).congr_fun (fun t _ ↦ ?_)
      measurableSet_Ioi
    simp only [sub_self, rpow_zero, mul_one]
  have hint_div : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / t) (Ioi x) :=
    integrableOn_exp_neg_div_Ioi hx
  have hderiv : ∀ t ∈ Ici x, HasDerivAt (fun u : ℝ ↦ -(Real.log u * Real.exp (-u)))
      (Real.log t * Real.exp (-t) - Real.exp (-t) / t) t := fun t ht ↦ by
    have ht0 : 0 < t := hx.trans_le ht
    have h1 : HasDerivAt Real.log t⁻¹ t := hasDerivAt_log ht0.ne'
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    refine (h1.mul h2).neg.congr_deriv ?_
    rw [div_eq_inv_mul]
    ring
  have htend : Tendsto (fun u : ℝ ↦ -(Real.log u * Real.exp (-u))) atTop (𝓝 0) := by
    have h0 := (tendsto_log_mul_rpow_mul_exp_neg_atTop 0).neg
    simpa only [rpow_zero, mul_one, neg_zero] using h0
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint_log.sub hint_div) htend
  rw [integral_sub hint_log hint_div, zero_sub, neg_neg] at hftc
  have hsimp : ∫ t in Ioi x, Real.log t * t ^ ((1 : ℝ) - 1) * Real.exp (-t) =
      ∫ t in Ioi x, Real.log t * Real.exp (-t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [sub_self, rpow_zero, mul_one]
  rw [hsimp]
  linarith

private lemma deriv_upperIncompleteGamma_succ_left (j : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a x) ((j + 1 : ℕ) : ℝ) =
      Real.log x * x ^ j * Real.exp (-x) + Real.upperIncompleteGamma (j : ℝ) x +
        (j : ℝ) * deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a x) (j : ℝ) := by
  rw [deriv_upperIncompleteGamma_left ((j + 1 : ℕ) : ℝ) hx,
    deriv_upperIncompleteGamma_left (j : ℝ) hx, upperIncompleteGamma_eq_integral hx.le]
  have hcast_sub : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
  rw [hcast_sub]
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.log t * t ^ (j : ℝ) * Real.exp (-t)) (Ioi x) := by
    simpa only [hcast_sub] using integrableOn_log_mul_rpow_mul_exp_neg_Ioi ((j + 1 : ℕ) : ℝ) hx
  have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ ((j : ℝ) - 1) * Real.exp (-t)) (Ioi x) :=
    integrableOn_rpow_mul_exp_neg_Ioi hx
  have hint12 : IntegrableOn
      (fun t : ℝ ↦
        Real.log t * t ^ (j : ℝ) * Real.exp (-t) - t ^ ((j : ℝ) - 1) * Real.exp (-t))
      (Ioi x) := hint1.sub hint2
  have hint3 : IntegrableOn
      (fun t : ℝ ↦ (j : ℝ) * (Real.log t * t ^ ((j : ℝ) - 1) * Real.exp (-t))) (Ioi x) :=
    (integrableOn_log_mul_rpow_mul_exp_neg_Ioi (j : ℝ) hx).const_mul (j : ℝ)
  have hderiv :
      ∀ t ∈ Ici x,
        HasDerivAt (fun u : ℝ ↦ -(Real.log u * u ^ (j : ℝ) * Real.exp (-u)))
          ((Real.log t * t ^ (j : ℝ) * Real.exp (-t) - t ^ ((j : ℝ) - 1) * Real.exp (-t)) -
            (j : ℝ) * (Real.log t * t ^ ((j : ℝ) - 1) * Real.exp (-t))) t :=
    fun t ht ↦ by
      have ht0 : 0 < t := hx.trans_le ht
      have h1 : HasDerivAt Real.log t⁻¹ t := hasDerivAt_log ht0.ne'
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (j : ℝ)) ((j : ℝ) * t ^ ((j : ℝ) - 1)) t :=
        hasDerivAt_rpow_const (Or.inl ht0.ne')
      have h3 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have ht_inv : t⁻¹ * t ^ (j : ℝ) = t ^ ((j : ℝ) - 1) := by
        rw [rpow_sub_one ht0.ne' (j : ℝ), div_eq_inv_mul]
      refine ((h1.mul h2).mul h3).neg.congr_deriv ?_
      calc
        -(((t⁻¹ * t ^ (j : ℝ) + Real.log t * ((j : ℝ) * t ^ ((j : ℝ) - 1))) * Real.exp (-t)) +
            Real.log t * t ^ (j : ℝ) * -Real.exp (-t))
          = -(((t ^ ((j : ℝ) - 1) + Real.log t * ((j : ℝ) * t ^ ((j : ℝ) - 1))) *
              Real.exp (-t)) +
              Real.log t * t ^ (j : ℝ) * -Real.exp (-t)) := by rw [ht_inv]
        _ = (Real.log t * t ^ (j : ℝ) * Real.exp (-t) - t ^ ((j : ℝ) - 1) * Real.exp (-t)) -
              (j : ℝ) * (Real.log t * t ^ ((j : ℝ) - 1) * Real.exp (-t)) := by ring
  have htend :
      Tendsto (fun u : ℝ ↦ -(Real.log u * u ^ (j : ℝ) * Real.exp (-u))) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_log_mul_rpow_mul_exp_neg_atTop (j : ℝ)).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint12.sub hint3) htend
  rw [integral_sub hint12 hint3, integral_sub hint1 hint2, integral_const_mul,
    zero_sub, neg_neg, rpow_natCast] at hftc
  linarith

/-- **Geddes–Glasser–Moore–Scott series representation** for the first-parameter derivative of
`Real.upperIncompleteGamma` at positive integer shape `j ≥ 1` and argument `x > 0`:
`∂_a Γ(a, x)|_{a = j} = log x * Γ(j, x) - Γ(j) * (log x + γ - H_{j - 1}) + G_j(x)`. -/
theorem deriv_upperIncompleteGamma_nat_left {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a x) (j : ℝ) =
      Real.log x * Real.upperIncompleteGamma (j : ℝ) x -
        Real.Gamma (j : ℝ) *
          (Real.log x + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)) +
        geddesIncompleteGammaSeries j x := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, deriv_upperIncompleteGamma_one_left hx, expIntegralE1_eq_tsum hx,
      Gamma_one, Nat.sub_self, harmonic_zero, Rat.cast_zero, sub_zero, one_mul,
      geddesIncompleteGammaSeries_apply]
    have htsum :
        (∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) =
          ∑' i : ℕ, geddesIncompleteGammaTerm 1 x i := by
      refine tsum_congr fun i ↦ ?_
      rw [geddesIncompleteGammaTerm_apply, Nat.add_comm 1 i]
      have hfac : ((i + 1).factorial : ℝ) = ((i + 1 : ℕ) : ℝ) * (i.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ i
      rw [hfac]
      ring
    rw [htsum]
    ring
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    rw [deriv_upperIncompleteGamma_succ_left k hx, ih]
    have hrec_u : Real.upperIncompleteGamma ((k + 1 : ℕ) : ℝ) x =
        (k : ℝ) * Real.upperIncompleteGamma (k : ℝ) x + x ^ k * Real.exp (-x) := by
      rw [Nat.cast_succ, upperIncompleteGamma_add_one hk_pos hx.le, rpow_natCast]
    have hrec_G : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k : ℝ) * Real.Gamma (k : ℝ) := by
      rw [Nat.cast_succ, Gamma_add_one hk_pos.ne']
    have hharm : (harmonic ((k + 1) - 1) : ℝ) = (harmonic (k - 1) : ℝ) + ((k : ℝ))⁻¹ := by
      have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
      have hk2 : (k - 1) + 1 = k := by omega
      rw [hk1, harmonic_succ, hk2]
      push_cast
      rfl
    have hcomp := lowerIncompleteGamma_add_upperIncompleteGamma hk_pos x
    have hged := geddesIncompleteGammaSeries_succ hk hx.le
    rw [hrec_u, hrec_G, hharm, hged]
    have hk_inv : (k : ℝ) * ((k : ℝ))⁻¹ = 1 := mul_inv_cancel₀ hk_pos.ne'
    have hrhs_G : ((k : ℝ) * Real.Gamma (k : ℝ)) *
        (Real.log x + Real.eulerMascheroniConstant -
          ((harmonic (k - 1) : ℝ) + ((k : ℝ))⁻¹)) =
        (k : ℝ) * Real.Gamma (k : ℝ) *
          (Real.log x + Real.eulerMascheroniConstant - (harmonic (k - 1) : ℝ)) -
          Real.Gamma (k : ℝ) := by
      calc
        ((k : ℝ) * Real.Gamma (k : ℝ)) *
            (Real.log x + Real.eulerMascheroniConstant -
              ((harmonic (k - 1) : ℝ) + ((k : ℝ))⁻¹))
          = (k : ℝ) * Real.Gamma (k : ℝ) *
              (Real.log x + Real.eulerMascheroniConstant - (harmonic (k - 1) : ℝ)) -
              Real.Gamma (k : ℝ) * ((k : ℝ) * ((k : ℝ))⁻¹) := by ring
        _ = (k : ℝ) * Real.Gamma (k : ℝ) *
              (Real.log x + Real.eulerMascheroniConstant - (harmonic (k - 1) : ℝ)) -
              Real.Gamma (k : ℝ) := by rw [hk_inv, mul_one]
    rw [hrhs_G]
    linarith

/-! ### Small-argument alternating-series bounds on `[0, 1]` -/

private def geddesAbsTerm (j : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  x ^ (j + i) / ((i.factorial : ℝ) * ((j + i : ℕ) : ℝ) ^ 2)

private lemma geddesIncompleteGammaTerm_eq_alt (j : ℕ) (x : ℝ) (i : ℕ) :
    geddesIncompleteGammaTerm j x i = (-1 : ℝ) ^ i * geddesAbsTerm j x i := by
  rw [geddesIncompleteGammaTerm_apply]
  dsimp only [geddesAbsTerm]
  exact mul_div_assoc ((-1 : ℝ) ^ i) _ _

private lemma antitone_geddesAbsTerm {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Antitone (geddesAbsTerm j x) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  dsimp only [geddesAbsTerm]
  have hnum_le : x ^ (j + (i + 1)) ≤ x ^ (j + i) := by
    rw [← Nat.add_assoc, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hx0 _) hx1
  have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos i)
  have hji_pos : (0 : ℝ) < ((j + i : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hden_pos : (0 : ℝ) < (i.factorial : ℝ) * ((j + i : ℕ) : ℝ) ^ 2 :=
    mul_pos hfac_pos (sq_pos_of_pos hji_pos)
  have hfac_le : (i.factorial : ℝ) ≤ ((i + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ i)
  have hji_le : ((j + i : ℕ) : ℝ) ≤ ((j + (i + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : j + i ≤ j + (i + 1))
  have hsq_le : ((j + i : ℕ) : ℝ) ^ 2 ≤ ((j + (i + 1) : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hji_pos.le hji_le 2
  have hden_le : (i.factorial : ℝ) * ((j + i : ℕ) : ℝ) ^ 2 ≤
      ((i + 1).factorial : ℝ) * ((j + (i + 1) : ℕ) : ℝ) ^ 2 :=
    mul_le_mul hfac_le hsq_le (by positivity) (by positivity)
  exact div_le_div₀ (pow_nonneg hx0 _) hnum_le hden_pos hden_le

private lemma summable_geddesAbsTerm {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx0 : 0 ≤ x) :
    Summable (geddesAbsTerm j x) := by
  refine (summable_geddesIncompleteGammaTerm hj x).norm.congr fun i ↦ ?_
  rw [geddesIncompleteGammaTerm_apply, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg hx0 _), abs_of_nonneg (by positivity)]
  rfl

/-- For `1 ≤ j` and `x ∈ [0, 1]`, the Geddes series `geddesIncompleteGammaSeries j x` is
nonnegative. -/
theorem geddesIncompleteGammaSeries_nonneg {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : 0 ≤ geddesIncompleteGammaSeries j x := by
  rw [geddesIncompleteGammaSeries_apply]
  have heq : (∑' i : ℕ, geddesIncompleteGammaTerm j x i) =
      ∑' i : ℕ, (-1 : ℝ) ^ i * geddesAbsTerm j x i :=
    tsum_congr (geddesIncompleteGammaTerm_eq_alt j x)
  rw [heq]
  have hlim := (summable_geddesAbsTerm hj hx0).tendsto_alternating_series_tsum
  have hlow := (antitone_geddesAbsTerm hj hx0 hx1).alternating_series_le_tendsto hlim 0
  simpa using hlow

/-- Alternating-series remainder bound for the Geddes series on `[0, 1]`: for every `1 ≤ j`,
`x ∈ [0, 1]`, and truncation order `n : ℕ`, the tail after `n` terms has absolute value at most
`x ^ (j + n) / (n! * (j + n) ^ 2)`. -/
theorem abs_geddesIncompleteGammaSeries_sub_sum_le {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (n : ℕ) :
    |geddesIncompleteGammaSeries j x -
        ∑ i ∈ Finset.range n, geddesIncompleteGammaTerm j x i| ≤
      x ^ (j + n) / ((n.factorial : ℝ) * ((j + n : ℕ) : ℝ) ^ 2) := by
  rw [geddesIncompleteGammaSeries_apply]
  have htsum : (∑' i : ℕ, geddesIncompleteGammaTerm j x i) =
      ∑' i : ℕ, (-1 : ℝ) ^ i * geddesAbsTerm j x i :=
    tsum_congr (geddesIncompleteGammaTerm_eq_alt j x)
  have hsum : (∑ i ∈ Finset.range n, geddesIncompleteGammaTerm j x i) =
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * geddesAbsTerm j x i :=
    Finset.sum_congr rfl fun i _ ↦ geddesIncompleteGammaTerm_eq_alt j x i
  rw [htsum, hsum]
  exact alternating_series_error_bound (geddesAbsTerm j x)
    (antitone_geddesAbsTerm hj hx0 hx1) (summable_geddesAbsTerm hj hx0) n

/-- Leading-term bound on the Geddes series for `1 ≤ j` and `x ∈ [0, 1]`:
`|geddesIncompleteGammaSeries j x| ≤ x ^ j / j ^ 2`. -/
theorem abs_geddesIncompleteGammaSeries_le {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    |geddesIncompleteGammaSeries j x| ≤ x ^ j / (j : ℝ) ^ 2 := by
  have h := abs_geddesIncompleteGammaSeries_sub_sum_le hj hx0 hx1 0
  rw [Finset.range_zero, Finset.sum_empty, sub_zero, add_zero, Nat.factorial_zero,
    Nat.cast_one, one_mul] at h
  exact h

/-- Quadratic remainder bound on `geddesIncompleteGammaSeries 1 x` for `x ∈ [0, 1]`:
`|geddesIncompleteGammaSeries 1 x - x| ≤ x ^ 2 / 4`. -/
theorem abs_geddesIncompleteGammaSeries_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |geddesIncompleteGammaSeries 1 x - x| ≤ x ^ 2 / 4 := by
  have h := abs_geddesIncompleteGammaSeries_sub_sum_le le_rfl hx0 hx1 1
  have h0 : ∑ i ∈ Finset.range 1, geddesIncompleteGammaTerm 1 x i = x := by
    rw [Finset.sum_range_one, geddesIncompleteGammaTerm_apply]
    norm_num
  have h1 : x ^ (1 + 1) / (((1 : ℕ).factorial : ℝ) * ((1 + 1 : ℕ) : ℝ) ^ 2) = x ^ 2 / 4 := by
    norm_num
  rwa [h0, h1] at h

/-! ### Large-argument remainder bounds and Volkmer–Wood asymptotics -/

/-- Shifted logarithmic integral representation for every `s : ℝ` and `0 < x`:
`∂_a Γ(a, x)|_{a = s} - log x * Γ(s, x)` equals
`∫ t in Set.Ioi x, log (t / x) * t ^ (s - 1) * exp (-t)`. -/
theorem deriv_upperIncompleteGamma_sub_log_mul_eq_integral (s : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a x) s -
        Real.log x * Real.upperIncompleteGamma s x =
      ∫ t in Set.Ioi x, Real.log (t / x) * t ^ (s - 1) * Real.exp (-t) := by
  rw [deriv_upperIncompleteGamma_left s hx, upperIncompleteGamma_eq_integral hx.le,
    ← integral_const_mul, ← integral_sub (integrableOn_log_mul_rpow_mul_exp_neg_Ioi s hx)
      ((integrableOn_rpow_mul_exp_neg_Ioi hx).const_mul (Real.log x))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ ?_
  rw [Real.log_div (hx.trans ht).ne' hx.ne']
  ring

/-- For every `s : ℝ` and `0 < x`,
`0 ≤ deriv (fun a ↦ upperIncompleteGamma a x) s - log x * upperIncompleteGamma s x`. -/
theorem deriv_upperIncompleteGamma_sub_log_mul_nonneg (s : ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a x) s -
      Real.log x * Real.upperIncompleteGamma s x := by
  rw [deriv_upperIncompleteGamma_sub_log_mul_eq_integral s hx]
  refine setIntegral_nonneg measurableSet_Ioi fun t (ht : x < t) ↦ ?_
  have ht0 : 0 < t := hx.trans ht
  have hlog : 0 ≤ Real.log (t / x) := log_nonneg ((one_le_div hx).2 ht.le)
  exact mul_nonneg (mul_nonneg hlog (rpow_nonneg ht0.le _)) (exp_nonneg _)

/-- Quantitative upper bound on the logarithmic remainder integral: for every `s : ℝ` and `0 < x`,
`∂_a Γ(a, x)|_{a = s} - log x * Γ(s, x) ≤ Γ(s + 1, x) / x - Γ(s, x)`. -/
theorem deriv_upperIncompleteGamma_sub_log_mul_le (s : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a x) s -
        Real.log x * Real.upperIncompleteGamma s x ≤
      Real.upperIncompleteGamma (s + 1) x / x - Real.upperIncompleteGamma s x := by
  rw [deriv_upperIncompleteGamma_sub_log_mul_eq_integral s hx,
    upperIncompleteGamma_eq_integral hx.le, upperIncompleteGamma_eq_integral hx.le]
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ Real.log (t / x) * t ^ (s - 1) * Real.exp (-t)) (Ioi x) := by
    refine ((integrableOn_log_mul_rpow_mul_exp_neg_Ioi s hx).sub
      ((integrableOn_rpow_mul_exp_neg_Ioi (s := s) hx).const_mul (Real.log x))).congr_fun
      (fun t (ht : x < t) ↦ ?_) measurableSet_Ioi
    rw [Pi.sub_apply, Real.log_div (hx.trans ht).ne' hx.ne']
    ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (s + 1 - 1) * Real.exp (-t)) (Ioi x) :=
    integrableOn_rpow_mul_exp_neg_Ioi (s := s + 1) hx
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi x) :=
    integrableOn_rpow_mul_exp_neg_Ioi (s := s) hx
  rw [← integral_div x, ← integral_sub (hint1.div_const x) hint0]
  refine setIntegral_mono_on hint_lhs ((hint1.div_const x).sub hint0) measurableSet_Ioi
    fun t (ht : x < t) ↦ ?_
  have ht0 : 0 < t := hx.trans ht
  have hlog : Real.log (t / x) ≤ t / x - 1 := log_le_sub_one_of_pos (div_pos ht0 hx)
  have hts : t * t ^ (s - 1) = t ^ (s + 1 - 1) := by
    rw [add_sub_cancel_right]
    have h := rpow_add ht0 1 (s - 1)
    rw [rpow_one, add_sub_cancel] at h
    exact h.symm
  calc
    Real.log (t / x) * t ^ (s - 1) * Real.exp (-t)
      ≤ (t / x - 1) * t ^ (s - 1) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlog (rpow_nonneg ht0.le _)) (exp_nonneg _)
    _ = (t * t ^ (s - 1)) * Real.exp (-t) / x - t ^ (s - 1) * Real.exp (-t) := by ring
    _ = (t ^ (s + 1 - 1) * Real.exp (-t)) / x - t ^ (s - 1) * Real.exp (-t) := by rw [hts]

/-- Simplified upper bound `∂_a Γ(a, x)|_{a = s} - log x * Γ(s, x) ≤ Γ(s + 1, x) / x` for every
`s : ℝ` and `0 < x`. -/
theorem deriv_upperIncompleteGamma_sub_log_mul_le_div (s : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a x) s -
        Real.log x * Real.upperIncompleteGamma s x ≤
      Real.upperIncompleteGamma (s + 1) x / x :=
  (deriv_upperIncompleteGamma_sub_log_mul_le s hx).trans
    (sub_le_self _ (upperIncompleteGamma_nonneg s x))

/-- Exact evaluation at `s = 1`: for every `0 < x`,
`deriv (fun a ↦ upperIncompleteGamma a x) 1 - log x * upperIncompleteGamma 1 x` equals
`expIntegralE1 x`. -/
theorem deriv_upperIncompleteGamma_one_sub_log_mul_eq {x : ℝ} (hx : 0 < x) :
    deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a x) 1 -
      Real.log x * Real.upperIncompleteGamma 1 x = Real.expIntegralE1 x := by
  linarith [deriv_upperIncompleteGamma_one_left hx]

/-- Rearranged Geddes identity expressing the logarithmic asymptotic remainder of
`geddesIncompleteGammaSeries j x` (`1 ≤ j`, `0 < x`) as the parameter-derivative remainder of
`upperIncompleteGamma`. -/
theorem geddesIncompleteGammaSeries_sub_eq_deriv_sub {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    geddesIncompleteGammaSeries j x -
        Real.Gamma (j : ℝ) *
          (Real.log x + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)) =
      deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a x) (j : ℝ) -
        Real.log x * Real.upperIncompleteGamma (j : ℝ) x := by
  linarith [deriv_upperIncompleteGamma_nat_left hj hx]

/-- Nonnegativity of the Geddes logarithmic remainder for `1 ≤ j` and `0 < x`:
`0 ≤ G_j(x) - Γ(j) * (log x + γ - H_{j - 1})`. -/
theorem geddesIncompleteGammaSeries_sub_nonneg {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    0 ≤ geddesIncompleteGammaSeries j x -
      Real.Gamma (j : ℝ) *
        (Real.log x + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)) := by
  rw [geddesIncompleteGammaSeries_sub_eq_deriv_sub hj hx]
  exact deriv_upperIncompleteGamma_sub_log_mul_nonneg (j : ℝ) hx

/-- Incomplete-Gamma upper bound on the Geddes logarithmic remainder for `1 ≤ j` and `0 < x`:
`G_j(x) - Γ(j) * (log x + γ - H_{j - 1}) ≤ Γ(j + 1, x) / x - Γ(j, x)`. -/
theorem geddesIncompleteGammaSeries_sub_le {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 < x) :
    geddesIncompleteGammaSeries j x -
        Real.Gamma (j : ℝ) *
          (Real.log x + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)) ≤
      Real.upperIncompleteGamma ((j : ℝ) + 1) x / x - Real.upperIncompleteGamma (j : ℝ) x := by
  rw [geddesIncompleteGammaSeries_sub_eq_deriv_sub hj hx]
  exact deriv_upperIncompleteGamma_sub_log_mul_le (j : ℝ) hx

/-- Explicit exponential-tail upper bound on the Geddes logarithmic remainder in the Volkmer–Wood
regime `j + 1 ≤ x` (`1 ≤ j`):
`G_j(x) - Γ(j) * (log x + γ - H_{j - 1}) ≤ (j + 1) * x ^ (j - 1) * exp (-x)`. -/
theorem geddesIncompleteGammaSeries_sub_le_rpow_mul_exp {j : ℕ} (hj : 1 ≤ j) {x : ℝ}
    (hx : (j : ℝ) + 1 ≤ x) :
    geddesIncompleteGammaSeries j x -
        Real.Gamma (j : ℝ) *
          (Real.log x + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)) ≤
      ((j : ℝ) + 1) * x ^ ((j : ℝ) - 1) * Real.exp (-x) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj
  have hx0 : 0 < x := by linarith
  rw [geddesIncompleteGammaSeries_sub_eq_deriv_sub hj hx0]
  refine (deriv_upperIncompleteGamma_sub_log_mul_le_div (j : ℝ) hx0).trans ?_
  have hgab := upperIncompleteGamma_le_mul_rpow_mul_exp (a := (j : ℝ) + 1) (by linarith) hx
  have hdiv := div_le_div_of_nonneg_right hgab hx0.le
  refine hdiv.trans_eq ?_
  rw [add_sub_cancel_right]
  have hx_pow : x ^ (j : ℝ) / x = x ^ ((j : ℝ) - 1) := (rpow_sub_one hx0.ne' (j : ℝ)).symm
  calc
    ((j : ℝ) + 1) * x ^ (j : ℝ) * Real.exp (-x) / x
      = ((j : ℝ) + 1) * (x ^ (j : ℝ) / x) * Real.exp (-x) := by ring
    _ = ((j : ℝ) + 1) * x ^ ((j : ℝ) - 1) * Real.exp (-x) := by rw [hx_pow]

/-- Exponential asymptotic bound at `+∞` for `1 ≤ j`:
`G_j(x) - Γ(j) * (log x + γ - H_{j - 1}) = O(x ^ (j - 1) * exp (-x))` as `x → ∞`. -/
theorem isBigO_geddesIncompleteGammaSeries_sub_rpow_mul_exp_atTop {j : ℕ} (hj : 1 ≤ j) :
    (fun x : ℝ ↦
      geddesIncompleteGammaSeries j x -
        Real.Gamma (j : ℝ) *
          (Real.log x + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((j : ℝ) - 1) * Real.exp (-x)) := by
  refine IsBigO.of_bound ((j : ℝ) + 1) ?_
  filter_upwards [eventually_ge_atTop ((j : ℝ) + 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  rw [Real.norm_of_nonneg (geddesIncompleteGammaSeries_sub_nonneg hj hx0),
    Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hx0.le _) (exp_nonneg _)), ← mul_assoc]
  exact geddesIncompleteGammaSeries_sub_le_rpow_mul_exp hj hx

/-- Arbitrary-power asymptotic decay at `+∞` for `1 ≤ j` and any `p : ℝ`:
`G_j(x) - Γ(j) * (log x + γ - H_{j - 1}) = O(x ^ p)` as `x → ∞`. -/
theorem isBigO_geddesIncompleteGammaSeries_sub_rpow_atTop {j : ℕ} (hj : 1 ≤ j) (p : ℝ) :
    (fun x : ℝ ↦
      geddesIncompleteGammaSeries j x -
        Real.Gamma (j : ℝ) *
          (Real.log x + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ p) := by
  refine (isBigO_geddesIncompleteGammaSeries_sub_rpow_mul_exp_atTop hj).trans ?_
  have htend : Tendsto (fun x : ℝ ↦ x ^ ((j : ℝ) - 1 - p) * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((j : ℝ) - 1 - p) 1 zero_lt_one
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx hball
  rw [dist_zero_right,
    Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hx.le _) (exp_nonneg _))] at hball
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hx.le _) (exp_nonneg _)),
    Real.norm_of_nonneg (rpow_nonneg hx.le p)]
  have hmul := mul_le_mul_of_nonneg_right hball.le (rpow_nonneg hx.le p)
  have hrpow : x ^ ((j : ℝ) - 1 - p) * x ^ p = x ^ ((j : ℝ) - 1) := by
    rw [← rpow_add hx, sub_add_cancel]
  calc
    x ^ ((j : ℝ) - 1) * Real.exp (-x)
      = x ^ ((j : ℝ) - 1 - p) * Real.exp (-x) * x ^ p := by rw [← hrpow]; ring
    _ ≤ 1 * x ^ p := hmul
    _ = x ^ p := one_mul _

/-- Inverse-power asymptotic bound at `+∞` for `1 ≤ j`:
`G_j(x) - Γ(j) * (log x + γ - H_{j - 1}) = O(x ^ (-j))` as `x → ∞`. -/
theorem isBigO_geddesIncompleteGammaSeries_sub_atTop {j : ℕ} (hj : 1 ≤ j) :
    (fun x : ℝ ↦
      geddesIncompleteGammaSeries j x -
        Real.Gamma (j : ℝ) *
          (Real.log x + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)))
      =O[Filter.atTop] (fun x : ℝ ↦ x ^ (-(j : ℝ))) :=
  isBigO_geddesIncompleteGammaSeries_sub_rpow_atTop hj (-(j : ℝ))

/-! ### Concrete special-value benchmarks at `x = 1` -/

/-- Special value at `(j, x) = (1, 1)`:
`deriv (fun a ↦ upperIncompleteGamma a 1) 1 = -eulerMascheroniConstant + G_1(1)`. -/
theorem deriv_upperIncompleteGamma_one_one :
    deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a 1) 1 =
      -Real.eulerMascheroniConstant + geddesIncompleteGammaSeries 1 1 := by
  have h := deriv_upperIncompleteGamma_nat_left (j := 1) le_rfl zero_lt_one
  rw [Nat.cast_one, Real.log_one, zero_mul, zero_add, Gamma_one, one_mul, Nat.sub_self,
    harmonic_zero, Rat.cast_zero, sub_zero] at h
  linarith

/-- Identification at `(j, x) = (1, 1)` with the exponential integral `E_1(1)`:
`deriv (fun a ↦ upperIncompleteGamma a 1) 1 = expIntegralE1 1`. -/
theorem deriv_upperIncompleteGamma_one_one_eq_expIntegralE1 :
    deriv (fun a : ℝ ↦ upperIncompleteGamma a 1) 1 = Real.expIntegralE1 1 := by
  have h := deriv_upperIncompleteGamma_one_sub_log_mul_eq zero_lt_one
  rw [Real.log_one, zero_mul, sub_zero] at h
  exact h

/-- Strict positivity witness at `(j, x) = (1, 1)`:
`0 < deriv (fun a ↦ upperIncompleteGamma a 1) 1`. -/
theorem deriv_upperIncompleteGamma_one_one_pos :
    0 < deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a 1) 1 := by
  rw [deriv_upperIncompleteGamma_one_one_eq_expIntegralE1]
  exact expIntegralE1_pos zero_lt_one

/-- Special value at `(j, x) = (2, 1)`:
`deriv (fun a ↦ upperIncompleteGamma a 1) 2 = 1 - eulerMascheroniConstant + G_2(1)`. -/
theorem deriv_upperIncompleteGamma_two_one :
    deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a 1) 2 =
      1 - Real.eulerMascheroniConstant + geddesIncompleteGammaSeries 2 1 := by
  have h := deriv_upperIncompleteGamma_nat_left (j := 2) (by decide) zero_lt_one
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hh1 : (harmonic (2 - 1) : ℝ) = 1 := by
    norm_num [harmonic_succ, harmonic_zero]
  rw [Nat.cast_ofNat, Real.log_one, zero_mul, zero_add, hG2, hh1] at h
  linarith

end Real

end
