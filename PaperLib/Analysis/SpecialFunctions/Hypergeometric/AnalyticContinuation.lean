module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Real Analytic Continuation of Gauss's Hypergeometric Function on `(-∞, 1)`

This module defines and develops the real analytic continuation `Real.hypergeometricAnalytic` of
Gauss's ordinary hypergeometric function `₂F₁(a, b; c; x)` from `(-1, 1)` to the full half-line
`(-∞, 1)` via Pfaff's fractional linear transformation:
```
hypergeometricAnalytic a b c x =
  if x < 1 / 2 then (1 - x) ^ (-a) * ₂F₁(a, c - b; c; x / (x - 1))
  else ₂F₁(a, b; c; x).
```

## Main declarations

* `Real.hypergeometricAnalytic`, `Real.hypergeometricAnalytic_def`,
  `Real.hypergeometricAnalytic_eq_pfaff`,
  `Real.hypergeometricAnalytic_eq_ordinaryHypergeometric_of_le`,
  `Real.hypergeometricAnalytic_eq_ordinaryHypergeometric`, `Real.hypergeometricAnalytic_zero`,
  `Real.hypergeometricAnalytic_zero_left`, `Real.hypergeometricAnalytic_zero_right`,
  `Real.hypergeometricAnalytic_self_right`: definition, branch formulas, unit-ball agreement, and
  elementary special values.
* `Real.analyticAt_hypergeometricAnalytic`, `Real.analyticOnNhd_hypergeometricAnalytic`,
  `Real.contDiffOn_hypergeometricAnalytic`, `Real.continuousOn_hypergeometricAnalytic`:
  one-variable real analyticity, `C^∞` smoothness, and continuity on `(-∞, 1)`.
* `Real.tendstoUniformlyOn_ordinaryHypergeometric_box`,
  `Real.continuousOn_ordinaryHypergeometric_prod`, `Real.continuousOn_hypergeometricAnalytic_prod`,
  `Real.continuousOn_hypergeometricAnalytic_param`,
  `Real.measurable_hypergeometricAnalytic_uncurry`,
  `Real.measurable_hypergeometricAnalytic_param`,
  `Real.aestronglyMeasurable_hypergeometricAnalytic_param`:
  uniform convergence on compact parameter boxes, joint continuity in `(a, b, c, x)` on
  `ℝ × ℝ × (0, ∞) × (-∞, 1)`, and global Borel measurability.
* `Real.hypergeometricAnalytic_symm`, `Real.hypergeometricAnalytic_pfaff_transform`,
  `Real.hypergeometricAnalytic_pfaff_transform_right`,
  `Real.hypergeometricAnalytic_euler_transform`,
  `Real.intervalIntegrable_euler_hypergeometricAnalytic`,
  `Real.hypergeometricAnalytic_eq_euler_integral`:
  symmetry, Pfaff and Euler transformations, and Euler's Beta integral representation on `(-∞, 1)`.
* `Real.hasDerivAt_hypergeometricAnalytic`, `Real.deriv_hypergeometricAnalytic`,
  `Real.hypergeometricAnalytic_ode`, `Real.hasDerivAt_rpow_mul_hypergeometricAnalytic_neg`:
  differentiation, Gauss's differential equation on `(-∞, 1)`, and the contiguous power-weighted
  derivative `d/dt [t ^ c * hypergeometricAnalytic a b (c + 1) (-t)]` on `(0, ∞)`.
* `Hypergeometric.hypergeometricAnalytic_one_one_two_neg_two`,
  `Hypergeometric.ordinaryHypergeometric_one_one_two_neg_two_eq_zero`,
  `Hypergeometric.hypergeometricAnalytic_ne_ordinaryHypergeometric_neg_two`,
  `Hypergeometric.hypergeometricAnalytic_symm_neg_two_witness`,
  `Hypergeometric.hasDerivAt_rpow_mul_hypergeometricAnalytic_neg_witness`:
  concrete non-vacuity and divergence-contrast witnesses at `x = -2` and `u = 2`.

## References

* Hubert Woszczek, Agnieszka Wyłomańska, Aleksei Chechkin, *Riemann-Liouville fractional
  Brownian motion with random Hurst exponent*, arXiv:2410.11546 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set Topology
open scoped ContDiff Nat

namespace Real

/-! ### 1. Definition and Basic API -/
section Basic

/-- Real analytic continuation of Gauss's ordinary hypergeometric function `₂F₁(a, b; c; x)` to
the half-line `x < 1` via Pfaff's transformation for `x < 1 / 2`. -/
@[expose] def hypergeometricAnalytic (a b c x : ℝ) : ℝ :=
  if x < 1 / 2 then (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))
  else ordinaryHypergeometric a b c x

/-- Unfolding identity for `Real.hypergeometricAnalytic`. -/
theorem hypergeometricAnalytic_def (a b c x : ℝ) :
    hypergeometricAnalytic a b c x =
      if x < 1 / 2 then (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))
      else ordinaryHypergeometric a b c x :=
  rfl

/-- On `x < 1 / 2`, `Real.hypergeometricAnalytic` evaluates to the Pfaff branch
`(1 - x) ^ (-a) * ₂F₁(a, c - b; c; x / (x - 1))`. -/
theorem hypergeometricAnalytic_eq_pfaff (a b c : ℝ) {x : ℝ} (hx : x < 1 / 2) :
    hypergeometricAnalytic a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
  rw [hypergeometricAnalytic_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- On `1 / 2 ≤ x`, `Real.hypergeometricAnalytic` agrees directly with `ordinaryHypergeometric`. -/
theorem hypergeometricAnalytic_eq_ordinaryHypergeometric_of_le (a b c : ℝ) {x : ℝ}
    (hx₁ : 1 / 2 ≤ x) :
    hypergeometricAnalytic a b c x = ordinaryHypergeometric a b c x := by
  rw [hypergeometricAnalytic_def, ite_eq_right_iff]
  exact fun h ↦ absurd hx₁ (not_le.mpr h)

private lemma abs_div_sub_one_lt_one {x : ℝ} (hx : x < 1 / 2) : |x / (x - 1)| < 1 := by
  have hx1 : 0 < 1 - x := by linarith
  rw [abs_div, show |x - 1| = 1 - x by rw [abs_sub_comm, abs_of_pos hx1], div_lt_one hx1, abs_lt]
  constructor <;> linarith

private lemma div_sub_one_lt_one {x : ℝ} (hx : x < 1) : x / (x - 1) < 1 := by
  have hx1 : x - 1 < 0 := sub_neg.mpr hx
  rw [div_lt_one_of_neg hx1]
  linarith

private lemma one_sub_div_sub_one_eq_inv {x : ℝ} (hx : x ≠ 1) :
    1 - x / (x - 1) = (1 - x)⁻¹ := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp [hx1, h1x]
  ring

private lemma add_natCast_ne_zero_succ {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) :
    (c + 1) + n ≠ 0 := by
  simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)

private lemma ascPochhammer_eval_ne_zero_real {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) :
    (ascPochhammer ℝ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma ascPochhammer_eval_add_nat (a : ℝ) (n d : ℕ) :
    (ascPochhammer ℝ (n + d)).eval a =
      (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ d).eval (a + n) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma continuous_ascPochhammer_eval (n : ℕ) :
    Continuous (fun y : ℝ ↦ (ascPochhammer ℝ n).eval y) := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    have heq : (fun y : ℝ ↦ (ascPochhammer ℝ (n + 1)).eval y) =
        fun y : ℝ ↦ (ascPochhammer ℝ n).eval y * (y + (n : ℝ)) := by
      ext y
      exact ascPochhammer_succ_eval n y
    rw [heq]
    exact ih.mul (continuous_id.add continuous_const)

private lemma neg_one_pow_mul_ringChoose_neg' (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval b :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg_real (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n) ((1 - y) ^ (-b)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg']

/-- On the unit interval `|x| < 1`, `Real.hypergeometricAnalytic` agrees with the Gauss power
series `ordinaryHypergeometric` whenever `c` avoids nonpositive integers. -/
theorem hypergeometricAnalytic_eq_ordinaryHypergeometric (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : |x| < 1) :
    hypergeometricAnalytic a b c x = ordinaryHypergeometric a b c x := by
  by_cases hx12 : x < 1 / 2
  · rw [hypergeometricAnalytic_eq_pfaff a b c hx12]
    exact (ordinaryHypergeometric_pfaff_transform a b hc (abs_lt.mp hx).1 hx12).symm
  · exact hypergeometricAnalytic_eq_ordinaryHypergeometric_of_le a b c (not_lt.mp hx12)

/-- Evaluation at the origin: `Real.hypergeometricAnalytic a b c 0 = 1`. -/
@[simp, grind =]
theorem hypergeometricAnalytic_zero (a b c : ℝ) :
    hypergeometricAnalytic a b c 0 = 1 := by
  rw [hypergeometricAnalytic_eq_pfaff a b c (by norm_num), sub_zero, one_rpow, one_mul,
    zero_div, ordinaryHypergeometric_zero]

/-- Zero first-parameter evaluation: `Real.hypergeometricAnalytic 0 b c x = 1`. -/
@[simp, grind =]
theorem hypergeometricAnalytic_zero_left (b c x : ℝ) :
    hypergeometricAnalytic 0 b c x = 1 := by
  by_cases hx12 : x < 1 / 2
  · rw [hypergeometricAnalytic_eq_pfaff 0 b c hx12, neg_zero, rpow_zero, one_mul]
    simpa [ordinaryHypergeometricCoefficient] using
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 0 (c - b) c (x / (x - 1))
  · rw [hypergeometricAnalytic_eq_ordinaryHypergeometric_of_le 0 b c (not_lt.mp hx12)]
    simpa [ordinaryHypergeometricCoefficient] using
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 0 b c x

/-- Zero second-parameter evaluation: `Real.hypergeometricAnalytic a 0 c x = 1` whenever
`c + n ≠ 0` for all `n : ℕ`. -/
theorem hypergeometricAnalytic_zero_right (a : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (x : ℝ) :
    hypergeometricAnalytic a 0 c x = 1 := by
  by_cases hx12 : x < 1 / 2
  · have h1x : 0 < 1 - x := by linarith
    have hx_ne1 : x ≠ 1 := by linarith
    have hy : |x / (x - 1)| < 1 := abs_div_sub_one_lt_one hx12
    have hsum : HasSum (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient a (c - 0) c n * (x / (x - 1)) ^ n)
        ((1 - x / (x - 1)) ^ (-a)) := by
      refine (hasSum_one_sub_rpow_neg_real a hy).congr_fun fun n ↦ ?_
      have hc_ne := ascPochhammer_eval_ne_zero_real hc n
      simp only [sub_zero, ordinaryHypergeometricCoefficient]
      field_simp [hc_ne]
    have hy_norm : ‖x / (x - 1)‖ < 1 := by
      rw [Real.norm_eq_abs]
      exact hy
    have h2F1 : ordinaryHypergeometric a (c - 0) c (x / (x - 1)) = (1 - x / (x - 1)) ^ (-a) :=
      (hasSum_ordinaryHypergeometric a (c - 0) c hy_norm).unique hsum
    rw [hypergeometricAnalytic_eq_pfaff a 0 c hx12, h2F1, one_sub_div_sub_one_eq_inv hx_ne1,
      inv_rpow h1x.le]
    exact mul_inv_cancel₀ (rpow_pos_of_pos h1x (-a)).ne'
  · rw [hypergeometricAnalytic_eq_ordinaryHypergeometric_of_le a 0 c (not_lt.mp hx12),
      ordinaryHypergeometric_symm]
    simpa [ordinaryHypergeometricCoefficient] using
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 0 a c x

/-- Diagonal upper-lower evaluation: `Real.hypergeometricAnalytic a c c x = (1 - x) ^ (-a)` for
`x < 1` whenever `c + n ≠ 0` for all `n : ℕ`. -/
theorem hypergeometricAnalytic_self_right (a : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hx : x < 1) :
    hypergeometricAnalytic a c c x = (1 - x) ^ (-a) := by
  by_cases hx12 : x < 1 / 2
  · rw [hypergeometricAnalytic_eq_pfaff a c c hx12, sub_self, ordinaryHypergeometric_symm]
    have h0 : ordinaryHypergeometric 0 a c (x / (x - 1)) = 1 := by
      simpa [ordinaryHypergeometricCoefficient] using
        Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 0 a c (x / (x - 1))
    rw [h0, mul_one]
  · have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx⟩
    rw [hypergeometricAnalytic_eq_ordinaryHypergeometric_of_le a c c (not_lt.mp hx12)]
    refine (hasSum_ordinaryHypergeometric a c c
      (by simpa [Real.norm_eq_abs] using hx_abs)).unique ?_
    refine (hasSum_one_sub_rpow_neg_real a hx_abs).congr_fun fun n ↦ ?_
    have hc_ne := ascPochhammer_eval_ne_zero_real hc n
    simp only [ordinaryHypergeometricCoefficient]
    field_simp [hc_ne]

end Basic

/-! ### 2. Analyticity, Joint Continuity, and Measurability -/
section Regularity

private lemma analyticAt_one_sub_rpow (a x : ℝ) (hx : x < 1) :
    AnalyticAt ℝ (fun y : ℝ ↦ (1 - y) ^ (-a)) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hev : (fun y : ℝ ↦ (1 - y) ^ (-a)) =ᶠ[𝓝 x]
      fun y : ℝ ↦ Real.exp (Real.log (1 - y) * (-a)) := by
    filter_upwards [(isOpen_Ioi.preimage (continuous_const.sub continuous_id)).mem_nhds h1x]
      with y hy
    exact rpow_def_of_pos hy (-a)
  refine AnalyticAt.congr ?_ hev.symm
  exact ((analyticAt_const.sub analyticAt_id).log h1x |>.mul analyticAt_const).rexp'

/-- Real analyticity of `Real.hypergeometricAnalytic a b c` at every point `x < 1` when
`c + n ≠ 0` (`∀ n : ℕ`). -/
theorem analyticAt_hypergeometricAnalytic (a b : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hx : x < 1) :
    AnalyticAt ℝ (hypergeometricAnalytic a b c) x := by
  by_cases hx12 : x < 1 / 2
  · have hev : hypergeometricAnalytic a b c =ᶠ[𝓝 x]
        fun y : ℝ ↦ (1 - y) ^ (-a) * ordinaryHypergeometric a (c - b) c (y / (y - 1)) := by
      filter_upwards [isOpen_Iio.mem_nhds hx12] with y hy
      exact hypergeometricAnalytic_eq_pfaff a b c hy
    refine AnalyticAt.congr ?_ hev.symm
    have hdiv : AnalyticAt ℝ (fun y : ℝ ↦ y / (y - 1)) x :=
      analyticAt_id.div (analyticAt_id.sub analyticAt_const) (by linarith)
    have hmem : x / (x - 1) ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact abs_div_sub_one_lt_one hx12
    have h2f1 : AnalyticAt ℝ (ordinaryHypergeometric a (c - b) c) (x / (x - 1)) :=
      TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a (c - b) c _ hmem
    exact (analyticAt_one_sub_rpow a x hx).mul
      (AnalyticAt.comp (g := ordinaryHypergeometric a (c - b) c)
        (f := fun y : ℝ ↦ y / (y - 1)) h2f1 hdiv)
  · have hx_ball : x ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, hx⟩
    have hev : hypergeometricAnalytic a b c =ᶠ[𝓝 x] ordinaryHypergeometric a b c := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      exact hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc hy
    exact (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c x hx_ball).congr hev.symm

/-- `Real.hypergeometricAnalytic a b c` is real-analytic on `(-∞, 1)` when `c + n ≠ 0`
(`∀ n : ℕ`). -/
theorem analyticOnNhd_hypergeometricAnalytic (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    AnalyticOnNhd ℝ (hypergeometricAnalytic a b c) (Set.Iio 1) :=
  fun _ hx ↦ analyticAt_hypergeometricAnalytic a b hc hx

/-- `Real.hypergeometricAnalytic a b c` is `C^∞`-smooth on `(-∞, 1)` when `c + n ≠ 0`
(`∀ n : ℕ`). -/
theorem contDiffOn_hypergeometricAnalytic (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    ContDiffOn ℝ ∞ (hypergeometricAnalytic a b c) (Set.Iio 1) :=
  ((analyticOnNhd_hypergeometricAnalytic a b hc).contDiffOn isOpen_Iio.uniqueDiffOn).of_le le_top

/-- `Real.hypergeometricAnalytic a b c` is continuous on `(-∞, 1)` when `c + n ≠ 0`
(`∀ n : ℕ`). -/
theorem continuousOn_hypergeometricAnalytic (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    ContinuousOn (hypergeometricAnalytic a b c) (Set.Iio 1) :=
  (analyticOnNhd_hypergeometricAnalytic a b hc).continuousOn

private lemma exists_nat_quad_ratio_le (M : ℝ) {c₀ R : ℝ} (hc₀ : 0 < c₀)
    (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      (M + (j : ℝ)) ^ 2 ≤ R⁻¹ * (((j : ℝ) + 1) * (c₀ + (j : ℝ))) := by
  have hlim_num : Tendsto (fun j : ℕ ↦ (M + (j : ℝ)) ^ 2 / ((j : ℝ) ^ 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun j : ℕ ↦ M / (j : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
      ((tendsto_const_nhds (x := M)).div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at h1
    refine ((h1.pow 2).congr' ?_).trans (by norm_num)
    filter_upwards [eventually_ne_atTop 0] with j hj
    have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    field_simp [hj']
  have hlim_den : Tendsto (fun j : ℕ ↦ (((j : ℝ) + 1) * (c₀ + (j : ℝ))) / ((j : ℝ) ^ 2))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun j : ℕ ↦ 1 + 1 / (j : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun j : ℕ ↦ c₀ / (j : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
      ((tendsto_const_nhds (x := c₀)).div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [add_zero] at h1
    rw [zero_add] at h2
    refine ((h1.mul h2).congr' ?_).trans (by norm_num)
    filter_upwards [eventually_ne_atTop 0] with j hj
    have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    field_simp [hj']
  have hlim : Tendsto (fun j : ℕ ↦ (M + (j : ℝ)) ^ 2 / (((j : ℝ) + 1) * (c₀ + (j : ℝ))))
      atTop (𝓝 1) := by
    have hq := hlim_num.div hlim_den one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with j hj
    have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hjc : c₀ + (j : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp [hj', hj1, hjc]
  have hRinv : 1 < R⁻¹ := (one_lt_inv₀ hR0).mpr hR1
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hRinv))
  refine ⟨J, fun j hj ↦ ?_⟩
  have hpos : 0 < ((j : ℝ) + 1) * (c₀ + (j : ℝ)) := by positivity
  exact (div_le_iff₀ hpos).mp (hJ j hj).le

private lemma abs_ascPochhammer_le_box {M : ℝ} (hM : 0 ≤ M) {y : ℝ} (hy : |y| ≤ M)
    {J n : ℕ} (hn : n ≤ J) : |(ascPochhammer ℝ n).eval y| ≤ (ascPochhammer ℝ J).eval (M + 1) := by
  have h1 : ∀ m : ℕ, |(ascPochhammer ℝ m).eval y| ≤ (ascPochhammer ℝ m).eval (M + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
      refine mul_le_mul ih ?_ (abs_nonneg _) (ascPochhammer_pos m (M + 1) (by positivity)).le
      have hm0 : |(m : ℝ)| = m := abs_of_nonneg (Nat.cast_nonneg m)
      linarith [abs_add_le y (m : ℝ)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine (h1 n).trans ?_
  rw [ascPochhammer_eval_add_nat]
  have hone : ∀ k : ℕ, 1 ≤ (ascPochhammer ℝ k).eval ((M + 1) + (n : ℝ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ihk => rw [ascPochhammer_succ_eval]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact le_mul_of_one_le_right (ascPochhammer_pos n (M + 1) (by positivity)).le (hone d)

private lemma pow_le_ascPochhammer_of_le {c₀ c : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (n : ℕ) :
    c₀ ^ n ≤ (ascPochhammer ℝ n).eval c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith [Nat.cast_nonneg (α := ℝ) n]) hc₀.le
      (ascPochhammer_pos n c (hc₀.trans_le hc)).le

private lemma box_coeff_bound {M c₀ R : ℝ} (hc₀ : 0 < c₀) (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a b c : ℝ}, |a| ≤ M → |b| ≤ M → c₀ ≤ c →
      ∀ n : ℕ, |ordinaryHypergeometricCoefficient a b c n| ≤ K * (R⁻¹) ^ n := by
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  obtain ⟨J, hJ⟩ := exists_nat_quad_ratio_le M₀ hc₀ hR0 hR1
  have hm_pos : 0 < min c₀ 1 := lt_min hc₀ one_pos
  have hpoch_nn : 0 ≤ (ascPochhammer ℝ J).eval (M₀ + 1) :=
    (ascPochhammer_pos J (M₀ + 1) (by positivity)).le
  set K : ℝ := ((ascPochhammer ℝ J).eval (M₀ + 1)) ^ 2 / (min c₀ 1) ^ J
  have hK_pos : 0 < K :=
    div_pos (pow_pos (ascPochhammer_pos J (M₀ + 1) (by positivity)) 2) (pow_pos hm_pos J)
  refine ⟨K, hK_pos, fun {a b c} ha hb hc n ↦ ?_⟩
  have ha₀ : |a| ≤ M₀ := ha.trans (le_max_left M 0)
  have hb₀ : |b| ≤ M₀ := hb.trans (le_max_left M 0)
  have hle_J : ∀ m ≤ J, |ordinaryHypergeometricCoefficient a b c m| ≤ K * (R⁻¹) ^ m := fun m hm ↦ by
    have hc_pos : 0 < c := hc₀.trans_le hc
    have hden_c : (min c₀ 1) ^ J ≤ |(ascPochhammer ℝ m).eval c| := by
      rw [abs_of_pos (ascPochhammer_pos m c hc_pos)]
      calc (min c₀ 1) ^ J ≤ (min c₀ 1) ^ m := pow_le_pow_of_le_one hm_pos.le (min_le_right _ _) hm
        _ ≤ c₀ ^ m := pow_le_pow_left₀ hm_pos.le (min_le_left _ _) m
        _ ≤ (ascPochhammer ℝ m).eval c := pow_le_ascPochhammer_of_le hc₀ hc m
    have h1 : |(m ! : ℝ)|⁻¹ ≤ 1 := by
      rw [abs_of_pos (Nat.cast_pos.mpr m.factorial_pos)]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos m)
    have h3 := mul_le_mul h1 (abs_ascPochhammer_le_box hM₀ ha₀ hm) (abs_nonneg _) zero_le_one
    have h4 := mul_le_mul h3 (abs_ascPochhammer_le_box hM₀ hb₀ hm) (abs_nonneg _)
      (mul_nonneg zero_le_one hpoch_nn)
    have hbase : |ordinaryHypergeometricCoefficient a b c m| ≤ K := by
      simp only [ordinaryHypergeometricCoefficient, abs_mul, abs_inv]
      exact (mul_le_mul h4 (inv_anti₀ (pow_pos hm_pos J) hden_c)
        (inv_nonneg.mpr (abs_nonneg _))
        (mul_nonneg (mul_nonneg zero_le_one hpoch_nn) hpoch_nn)).trans_eq
          (by dsimp only [K]; ring)
    exact hbase.trans (le_mul_of_one_le_right hK_pos.le
      (one_le_pow₀ ((one_le_inv₀ hR0).mpr hR1.le)))
  by_cases hn : n ≤ J
  · exact hle_J n hn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : J ≤ n)
    clear hn
    induction d with
    | zero => simpa using hle_J J le_rfl
    | succ d ih =>
      have hc_pos : 0 < c := hc₀.trans_le hc
      have hcd_ne : c + ((J + d : ℕ) : ℝ) ≠ 0 :=
        (add_pos_of_pos_of_nonneg hc_pos (Nat.cast_nonneg _)).ne'
      have hfac_ne : ((J + d)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (J + d).factorial_ne_zero
      have hrec : |ordinaryHypergeometricCoefficient a b c (J + (d + 1))| =
          |ordinaryHypergeometricCoefficient a b c (J + d)| *
            (|a + ((J + d : ℕ) : ℝ)| * |b + ((J + d : ℕ) : ℝ)| /
              ((((J + d : ℕ) : ℝ) + 1) * |c + ((J + d : ℕ) : ℝ)|)) := by
        rw [show J + (d + 1) = (J + d) + 1 by omega]
        simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, ascPochhammer_succ_eval,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, abs_mul, abs_inv]
        rw [abs_of_pos (by positivity : (0 : ℝ) < (J : ℝ) + (d : ℝ) + 1)]
        push_cast at hcd_ne ⊢
        field_simp [hfac_ne, abs_ne_zero.mpr hcd_ne]
      have hratio : |a + ((J + d : ℕ) : ℝ)| * |b + ((J + d : ℕ) : ℝ)| /
          ((((J + d : ℕ) : ℝ) + 1) * |c + ((J + d : ℕ) : ℝ)|) ≤ R⁻¹ := by
        have hjd_abs : |((J + d : ℕ) : ℝ)| = ((J + d : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        have ha_bd : |a + ((J + d : ℕ) : ℝ)| ≤ M₀ + ((J + d : ℕ) : ℝ) := by
          linarith [abs_add_le a ((J + d : ℕ) : ℝ)]
        have hb_bd : |b + ((J + d : ℕ) : ℝ)| ≤ M₀ + ((J + d : ℕ) : ℝ) := by
          linarith [abs_add_le b ((J + d : ℕ) : ℝ)]
        have hnum : |a + ((J + d : ℕ) : ℝ)| * |b + ((J + d : ℕ) : ℝ)| ≤
            (M₀ + ((J + d : ℕ) : ℝ)) ^ 2 := by
          rw [sq]
          exact mul_le_mul ha_bd hb_bd (abs_nonneg _) (by positivity)
        have hc_bd : c₀ + ((J + d : ℕ) : ℝ) ≤ |c + ((J + d : ℕ) : ℝ)| :=
          (by linarith : c₀ + ((J + d : ℕ) : ℝ) ≤ c + ((J + d : ℕ) : ℝ)).trans (le_abs_self _)
        have hden : (((J + d : ℕ) : ℝ) + 1) * (c₀ + ((J + d : ℕ) : ℝ)) ≤
            (((J + d : ℕ) : ℝ) + 1) * |c + ((J + d : ℕ) : ℝ)| :=
          mul_le_mul_of_nonneg_left hc_bd (by positivity)
        have hden_pos : 0 < (((J + d : ℕ) : ℝ) + 1) * |c + ((J + d : ℕ) : ℝ)| :=
          lt_of_lt_of_le (by positivity) hden
        have hstep := hJ (J + d) (Nat.le_add_right J d)
        exact (div_le_iff₀ hden_pos).mpr (hnum.trans (hstep.trans (mul_le_mul_of_nonneg_left hden
          (by positivity))))
      rw [hrec, show J + (d + 1) = (J + d) + 1 by omega, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hratio (by positivity) (by positivity)

private lemma continuousOn_ordinaryHypergeometricCoeff_box (n : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ContinuousOn
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ ordinaryHypergeometricCoefficient p.1 p.2.1 p.2.2.1 n * p.2.2.2 ^ n)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ici c₀ ×ˢ Set.univ) := by
  intro p hp
  have hc_pos : 0 < p.2.2.1 := hc₀.trans_le hp.2.2.1
  have hpc_ne : (ascPochhammer ℝ n).eval p.2.2.1 ≠ 0 :=
    (ascPochhammer_pos n p.2.2.1 hc_pos).ne'
  have h1 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ (ascPochhammer ℝ n).eval q.1) p :=
    (continuous_ascPochhammer_eval n).continuousAt.comp continuous_fst.continuousAt
  have h2 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ (ascPochhammer ℝ n).eval q.2.1) p :=
    (continuous_ascPochhammer_eval n).continuousAt.comp
      (continuous_fst.continuousAt.comp continuous_snd.continuousAt)
  have h3 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ ((ascPochhammer ℝ n).eval q.2.2.1)⁻¹) p :=
    ((continuous_ascPochhammer_eval n).continuousAt.comp
      (continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp
        continuous_snd.continuousAt))).inv₀ hpc_ne
  have h4 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2 ^ n) p :=
    ((continuous_pow n).continuousAt.comp
      (continuous_snd.continuousAt.comp (continuous_snd.continuousAt.comp
        continuous_snd.continuousAt)))
  exact (((((continuousAt_const.mul h1).mul h2).mul h3).mul h4)).continuousWithinAt

/-- Uniform convergence of the Gauss hypergeometric series on compact parameter boxes
`[-M, M] × [-M, M] × [c₀, C₀] × [-r, r]` for `0 < c₀` and `0 ≤ r < 1`. -/
theorem tendstoUniformlyOn_ordinaryHypergeometric_box {M c₀ C₀ r : ℝ}
    (hc₀ : 0 < c₀) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun p : ℝ × ℝ × ℝ × ℝ ↦
        ∑ n ∈ Finset.range N,
          ordinaryHypergeometricCoefficient p.1 p.2.1 p.2.2.1 n * p.2.2.2 ^ n)
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ ordinaryHypergeometric p.1 p.2.1 p.2.2.1 p.2.2.2)
      atTop (Set.Icc (-M) M ×ˢ Set.Icc (-M) M ×ˢ Set.Icc c₀ C₀ ×ˢ Set.Icc (-r) r) := by
  set R : ℝ := (r + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  obtain ⟨K, _, hK⟩ := box_coeff_bound (M := M) hc₀ hR0 hR1
  have hsum : Summable (fun n : ℕ ↦ K * (r / R) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hR0.le)
      ((div_lt_one hR0).mpr (by dsimp only [R]; linarith))).mul_left K
  have hbound : ∀ n : ℕ, ∀ p : ℝ × ℝ × ℝ × ℝ,
      p ∈ Set.Icc (-M) M ×ˢ Set.Icc (-M) M ×ˢ Set.Icc c₀ C₀ ×ˢ Set.Icc (-r) r →
      ‖ordinaryHypergeometricCoefficient p.1 p.2.1 p.2.2.1 n * p.2.2.2 ^ n‖ ≤ K * (r / R) ^ n := by
    intro n p hp
    have ha : |p.1| ≤ M := abs_le.mpr hp.1
    have hb : |p.2.1| ≤ M := abs_le.mpr hp.2.1
    have hc : c₀ ≤ p.2.2.1 := hp.2.2.1.1
    have hx : |p.2.2.2| ≤ r := abs_le.mpr hp.2.2.2
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |ordinaryHypergeometricCoefficient p.1 p.2.1 p.2.2.1 n| * |p.2.2.2| ^ n
        ≤ (K * (R⁻¹) ^ n) * r ^ n :=
          mul_le_mul (hK ha hb hc n) (pow_le_pow_left₀ (abs_nonneg _) hx n) (by positivity)
            (by positivity)
      _ = K * (r / R) ^ n := by rw [div_eq_mul_inv, mul_pow, mul_comm (r ^ n)]; ring
  refine (tendstoUniformlyOn_tsum_nat hsum hbound).congr_right fun p hp ↦ ?_
  have hx1 : ‖p.2.2.2‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact (abs_le.mpr hp.2.2.2).trans_lt hr1
  exact (hasSum_ordinaryHypergeometric p.1 p.2.1 p.2.2.1 hx1).tsum_eq

/-- Joint continuity of `(a, b, c, x) ↦ ordinaryHypergeometric a b c x` on
`ℝ × ℝ × (0, ∞) × (-1, 1)`. -/
theorem continuousOn_ordinaryHypergeometric_prod :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ ordinaryHypergeometric p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  intro p hp
  rcases hp with ⟨_, _, hc0, hx1⟩
  change 0 < p.2.2.1 at hc0
  change p.2.2.2 ∈ Set.Ioo (-1 : ℝ) 1 at hx1
  set M : ℝ := max |p.1| |p.2.1| + 1
  set c₀ : ℝ := p.2.2.1 / 2
  set C₀ : ℝ := p.2.2.1 + 1
  set r : ℝ := (|p.2.2.2| + 1) / 2
  have hc₀_pos : 0 < c₀ := half_pos hc0
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr1 : r < 1 := by
    have hxp : |p.2.2.2| < 1 := abs_lt.mpr hx1
    dsimp only [r]
    linarith
  let box : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc (-M) M ×ˢ Set.Icc (-M) M ×ˢ Set.Icc c₀ C₀ ×ˢ Set.Icc (-r) r
  let openBox : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Ioo (-M) M ×ˢ Set.Ioo (-M) M ×ˢ Set.Ioo c₀ C₀ ×ˢ Set.Ioo (-r) r
  have hopen : IsOpen openBox :=
    isOpen_Ioo.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  have hp_mem : p ∈ openBox := by
    refine ⟨abs_lt.mp ?_, abs_lt.mp ?_,
      ⟨by dsimp only [c₀]; linarith, by dsimp only [C₀]; linarith⟩, abs_lt.mp ?_⟩
    · exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    · exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    · have hxp : |p.2.2.2| < 1 := abs_lt.mpr hx1
      dsimp only [r]
      linarith
  have hsub : openBox ⊆ box :=
    Set.prod_mono Ioo_subset_Icc_self
      (Set.prod_mono Ioo_subset_Icc_self
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hbox_sub : box ⊆ Set.univ ×ˢ Set.univ ×ˢ Set.Ici c₀ ×ˢ Set.univ := by
    rintro q ⟨_, _, hqc, _⟩
    exact ⟨trivial, trivial, hqc.1, trivial⟩
  have hcont_box : ContinuousOn
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ ordinaryHypergeometric q.1 q.2.1 q.2.2.1 q.2.2.2) box := by
    refine (tendstoUniformlyOn_ordinaryHypergeometric_box (M := M) (C₀ := C₀) hc₀_pos hr0
      hr1).continuousOn (Frequently.of_forall fun N ↦ ?_)
    exact continuousOn_finsetSum _ fun n _ ↦
      (continuousOn_ordinaryHypergeometricCoeff_box n hc₀_pos).mono hbox_sub
  exact ((hcont_box.mono hsub).continuousAt (hopen.mem_nhds hp_mem)).continuousWithinAt

/-- Joint continuity of `(a, b, c, x) ↦ Real.hypergeometricAnalytic a b c x` on
`ℝ × ℝ × (0, ∞) × (-∞, 1)`. -/
theorem continuousOn_hypergeometricAnalytic_prod :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ hypergeometricAnalytic p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Iio (1 : ℝ)) := by
  let U₁ : Set (ℝ × ℝ × ℝ × ℝ) := Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Iio (1 / 2 : ℝ)
  let U₂ : Set (ℝ × ℝ × ℝ × ℝ) := Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1
  have hU₁_open : IsOpen U₁ := isOpen_univ.prod (isOpen_univ.prod (isOpen_Ioi.prod isOpen_Iio))
  have hU₂_open : IsOpen U₂ := isOpen_univ.prod (isOpen_univ.prod (isOpen_Ioi.prod isOpen_Ioo))
  have hcont₁ : ContinuousOn
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ hypergeometricAnalytic p.1 p.2.1 p.2.2.1 p.2.2.2) U₁ := by
    have hbranch : ContinuousOn
        (fun p : ℝ × ℝ × ℝ × ℝ ↦
          (1 - p.2.2.2) ^ (-p.1) *
            ordinaryHypergeometric p.1 (p.2.2.1 - p.2.1) p.2.2.1 (p.2.2.2 / (p.2.2.2 - 1))) U₁ := by
      have hpow : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ (1 - p.2.2.2) ^ (-p.1)) U₁ := fun q hq ↦ by
        have h1q : 1 - q.2.2.2 ≠ 0 := by
          have : q.2.2.2 < 1 / 2 := hq.2.2.2
          linarith
        have hbase : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ (1 - p.2.2.2, -p.1)) q := by fun_prop
        exact (ContinuousAt.comp (g := fun r : ℝ × ℝ ↦ r.1 ^ r.2)
          (f := fun p : ℝ × ℝ × ℝ × ℝ ↦ (1 - p.2.2.2, -p.1))
          (continuousAt_rpow_of_ne (1 - q.2.2.2, -q.1) h1q) hbase).continuousWithinAt
      have hmaps : MapsTo (fun p : ℝ × ℝ × ℝ × ℝ ↦
          (p.1, p.2.2.1 - p.2.1, p.2.2.1, p.2.2.2 / (p.2.2.2 - 1)))
          U₁ (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1) := by
        rintro q ⟨_, _, hqc, hqx⟩
        exact ⟨trivial, trivial, hqc, abs_lt.mp (abs_div_sub_one_lt_one hqx)⟩
      have harg_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦
          (p.1, p.2.2.1 - p.2.1, p.2.2.1, p.2.2.2 / (p.2.2.2 - 1))) U₁ := by
        intro q hq
        have hqx_ne : q.2.2.2 - 1 ≠ 0 := by
          have : q.2.2.2 < 1 / 2 := hq.2.2.2
          linarith
        have hdiv : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2 / (p.2.2.2 - 1)) q :=
          ((continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt).div
            (((continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt).sub
              continuousAt_const) hqx_ne
        exact (continuous_fst.continuousAt.prodMk
          (((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.sub
            (continuous_fst.comp continuous_snd).continuousAt).prodMk
              ((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.prodMk
                hdiv))).continuousWithinAt
      exact hpow.mul (continuousOn_ordinaryHypergeometric_prod.comp harg_cont hmaps)
    exact hbranch.congr fun p hp ↦ hypergeometricAnalytic_eq_pfaff p.1 p.2.1 p.2.2.1 hp.2.2.2
  have hcont₂ : ContinuousOn
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ hypergeometricAnalytic p.1 p.2.1 p.2.2.1 p.2.2.2) U₂ := by
    refine continuousOn_ordinaryHypergeometric_prod.congr fun p hp ↦ ?_
    have hcp : ∀ n : ℕ, p.2.2.1 + n ≠ 0 := fun n ↦ by
      have : 0 < p.2.2.1 := hp.2.2.1
      positivity
    exact hypergeometricAnalytic_eq_ordinaryHypergeometric p.1 p.2.1 hcp (abs_lt.mpr hp.2.2.2)
  intro p hp
  rcases hp with ⟨_, _, hpc, hpx⟩
  by_cases hpx12 : p.2.2.2 < 1 / 2
  · exact ((hcont₁.continuousAt
      (hU₁_open.mem_nhds ⟨trivial, trivial, hpc, hpx12⟩))).continuousWithinAt
  · have hmem₂ : p ∈ U₂ := ⟨trivial, trivial, hpc, ⟨by linarith, hpx⟩⟩
    exact ((hcont₂.continuousAt (hU₂_open.mem_nhds hmem₂))).continuousWithinAt

/-- Parameterized continuity of `h ↦ Real.hypergeometricAnalytic (a h) (b h) (c h) (x h)` on a set
`s` whenever `a, b, c, x` are continuous on `s` with `0 < c h` and `x h < 1` on `s`. -/
theorem continuousOn_hypergeometricAnalytic_param {α : Type*} [TopologicalSpace α]
    {a b c x : α → ℝ} {s : Set α}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hc : ContinuousOn c s) (hx : ContinuousOn x s)
    (hc_pos : ∀ h ∈ s, 0 < c h) (hx_lt : ∀ h ∈ s, x h < 1) :
    ContinuousOn (fun h ↦ hypergeometricAnalytic (a h) (b h) (c h) (x h)) s :=
  continuousOn_hypergeometricAnalytic_prod.comp (ha.prodMk (hb.prodMk (hc.prodMk hx)))
    fun h hh ↦ ⟨trivial, trivial, hc_pos h hh, hx_lt h hh⟩

private lemma measurable_ordinaryHypergeometric_uncurry :
    Measurable (fun p : ℝ × ℝ × ℝ × ℝ ↦ ordinaryHypergeometric p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have heq : (fun p : ℝ × ℝ × ℝ × ℝ ↦ ordinaryHypergeometric p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient p.1 p.2.1 p.2.2.1 n * p.2.2.2 ^ n := by
    ext p
    rw [ordinaryHypergeometric_eq_tsum]
    simp only [smul_eq_mul, ordinaryHypergeometricCoefficient]
  rw [heq]
  refine Measurable.tsum fun n ↦ ?_
  have ha : Measurable (fun p : ℝ × ℝ × ℝ × ℝ ↦ (ascPochhammer ℝ n).eval p.1) :=
    (continuous_ascPochhammer_eval n).measurable.comp measurable_fst
  have hb : Measurable (fun p : ℝ × ℝ × ℝ × ℝ ↦ (ascPochhammer ℝ n).eval p.2.1) :=
    (continuous_ascPochhammer_eval n).measurable.comp (measurable_fst.comp measurable_snd)
  have hc : Measurable (fun p : ℝ × ℝ × ℝ × ℝ ↦ ((ascPochhammer ℝ n).eval p.2.2.1)⁻¹) :=
    ((continuous_ascPochhammer_eval n).measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).inv
  have hx : Measurable (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2 ^ n) :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).pow_const n
  exact (((measurable_const.mul ha).mul hb).mul hc).mul hx

/-- Global Borel measurability of `(a, b, c, x) ↦ Real.hypergeometricAnalytic a b c x` on `ℝ⁴`. -/
theorem measurable_hypergeometricAnalytic_uncurry :
    Measurable (fun p : ℝ × ℝ × ℝ × ℝ ↦ hypergeometricAnalytic p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have heq : (fun p : ℝ × ℝ × ℝ × ℝ ↦ hypergeometricAnalytic p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p ↦ if p.2.2.2 < 1 / 2 then
        (1 - p.2.2.2) ^ (-p.1) *
          ordinaryHypergeometric p.1 (p.2.2.1 - p.2.1) p.2.2.1 (p.2.2.2 / (p.2.2.2 - 1))
      else ordinaryHypergeometric p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    ext p
    exact hypergeometricAnalytic_def p.1 p.2.1 p.2.2.1 p.2.2.2
  rw [heq]
  have hs : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | p.2.2.2 < 1 / 2} :=
    measurableSet_lt (measurable_snd.comp (measurable_snd.comp measurable_snd)) measurable_const
  refine Measurable.ite hs ?_ measurable_ordinaryHypergeometric_uncurry
  have h1x : Measurable (fun p : ℝ × ℝ × ℝ × ℝ ↦ 1 - p.2.2.2) :=
    measurable_const.sub (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hpow : Measurable (fun p : ℝ × ℝ × ℝ × ℝ ↦ (1 - p.2.2.2) ^ (-p.1)) :=
    h1x.pow measurable_fst.neg
  have harg : Measurable (fun p : ℝ × ℝ × ℝ × ℝ ↦
      (p.1, p.2.2.1 - p.2.1, p.2.2.1, p.2.2.2 / (p.2.2.2 - 1))) :=
    measurable_fst.prodMk
      (((measurable_fst.comp (measurable_snd.comp measurable_snd)).sub
        (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            ((measurable_snd.comp (measurable_snd.comp measurable_snd)).div
              ((measurable_snd.comp (measurable_snd.comp measurable_snd)).sub measurable_const))))
  exact hpow.mul (measurable_ordinaryHypergeometric_uncurry.comp harg)

/-- Parameterized Borel measurability of
`h ↦ Real.hypergeometricAnalytic (a h) (b h) (c h) (x h)`. -/
theorem measurable_hypergeometricAnalytic_param {α : Type*} [MeasurableSpace α]
    {a b c x : α → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hx : Measurable x) :
    Measurable (fun h ↦ hypergeometricAnalytic (a h) (b h) (c h) (x h)) :=
  measurable_hypergeometricAnalytic_uncurry.comp (ha.prodMk (hb.prodMk (hc.prodMk hx)))

/-- Parameterized `AEMeasurable` composition for `Real.hypergeometricAnalytic`. -/
theorem aestronglyMeasurable_hypergeometricAnalytic_param {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b c x : α → ℝ}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) (hc : AEMeasurable c μ)
    (hx : AEMeasurable x μ) :
    AEStronglyMeasurable (fun h ↦ hypergeometricAnalytic (a h) (b h) (c h) (x h)) μ :=
  (measurable_hypergeometricAnalytic_uncurry.comp_aemeasurable
    (ha.prodMk (hb.prodMk (hc.prodMk hx)))).aestronglyMeasurable

end Regularity

/-! ### 3. Symmetry, Pfaff and Euler Transformations, and Euler Integral on `(-∞, 1)` -/
section Transforms

/-- Upper-parameter symmetry of `Real.hypergeometricAnalytic` on `(-∞, 1)` when `c + n ≠ 0`
(`∀ n : ℕ`). -/
theorem hypergeometricAnalytic_symm (a b : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (hx : x < 1) :
    hypergeometricAnalytic a b c x = hypergeometricAnalytic b a c x := by
  have hev : hypergeometricAnalytic a b c =ᶠ[𝓝 (0 : ℝ)] hypergeometricAnalytic b a c := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc hy,
      hypergeometricAnalytic_eq_ordinaryHypergeometric b a hc hy, ordinaryHypergeometric_symm]
  exact (analyticOnNhd_hypergeometricAnalytic a b hc).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_hypergeometricAnalytic b a hc) isPreconnected_Iio
    (show (0 : ℝ) ∈ Set.Iio 1 by norm_num) hev hx

/-- **Pfaff's transformation** on the full half-line `x < 1` when `c + n ≠ 0` (`∀ n : ℕ`):
`hypergeometricAnalytic a b c x =`
`(1 - x) ^ (-a) * hypergeometricAnalytic a (c - b) c (x / (x - 1))`. -/
theorem hypergeometricAnalytic_pfaff_transform (a b : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hx : x < 1) :
    hypergeometricAnalytic a b c x =
      (1 - x) ^ (-a) * hypergeometricAnalytic a (c - b) c (x / (x - 1)) := by
  have hg_ana : AnalyticOnNhd ℝ
      (fun y : ℝ ↦ (1 - y) ^ (-a) * hypergeometricAnalytic a (c - b) c (y / (y - 1)))
      (Set.Iio 1) := by
    intro y hy
    have hdiv : AnalyticAt ℝ (fun u : ℝ ↦ u / (u - 1)) y :=
      analyticAt_id.div (analyticAt_id.sub analyticAt_const) (by linarith [show y < 1 from hy])
    have hcomp : AnalyticAt ℝ (fun u : ℝ ↦ hypergeometricAnalytic a (c - b) c (u / (u - 1))) y :=
      AnalyticAt.comp (g := hypergeometricAnalytic a (c - b) c)
        (f := fun u : ℝ ↦ u / (u - 1))
        (analyticAt_hypergeometricAnalytic a (c - b) hc (div_sub_one_lt_one hy)) hdiv
    exact (analyticAt_one_sub_rpow a y hy).mul hcomp
  have hev : hypergeometricAnalytic a b c =ᶠ[𝓝 (0 : ℝ)]
      fun y : ℝ ↦ (1 - y) ^ (-a) * hypergeometricAnalytic a (c - b) c (y / (y - 1)) := by
    filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
    rw [hypergeometricAnalytic_eq_pfaff a b c hy,
      hypergeometricAnalytic_eq_ordinaryHypergeometric a (c - b) hc (abs_div_sub_one_lt_one hy)]
  exact (analyticOnNhd_hypergeometricAnalytic a b hc).eqOn_of_preconnected_of_eventuallyEq
    hg_ana isPreconnected_Iio (show (0 : ℝ) ∈ Set.Iio 1 by norm_num) hev hx

/-- Symmetric Pfaff transformation on `x < 1`:
`hypergeometricAnalytic a b c x =`
`(1 - x) ^ (-b) * hypergeometricAnalytic (c - a) b c (x / (x - 1))`. -/
theorem hypergeometricAnalytic_pfaff_transform_right (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : x < 1) :
    hypergeometricAnalytic a b c x =
      (1 - x) ^ (-b) * hypergeometricAnalytic (c - a) b c (x / (x - 1)) := by
  rw [hypergeometricAnalytic_symm a b hc hx, hypergeometricAnalytic_pfaff_transform b a hc hx,
    hypergeometricAnalytic_symm b (c - a) hc (div_sub_one_lt_one hx)]

/-- **Euler's transformation** on the full half-line `x < 1` when `c + n ≠ 0` (`∀ n : ℕ`):
`hypergeometricAnalytic a b c x =`
`(1 - x) ^ (c - a - b) * hypergeometricAnalytic (c - a) (c - b) c x`. -/
theorem hypergeometricAnalytic_euler_transform (a b : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hx : x < 1) :
    hypergeometricAnalytic a b c x =
      (1 - x) ^ (c - a - b) * hypergeometricAnalytic (c - a) (c - b) c x := by
  have hg_ana : AnalyticOnNhd ℝ
      (fun y : ℝ ↦ (1 - y) ^ (c - a - b) * hypergeometricAnalytic (c - a) (c - b) c y)
      (Set.Iio 1) := fun y hy ↦ by
    have hpow : AnalyticAt ℝ (fun u : ℝ ↦ (1 - u) ^ (c - a - b)) y := by
      simpa only [neg_neg] using analyticAt_one_sub_rpow (-(c - a - b)) y hy
    exact hpow.mul (analyticAt_hypergeometricAnalytic (c - a) (c - b) hc hy)
  have hev : hypergeometricAnalytic a b c =ᶠ[𝓝 (0 : ℝ)]
      fun y : ℝ ↦ (1 - y) ^ (c - a - b) * hypergeometricAnalytic (c - a) (c - b) c y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc hy,
      hypergeometricAnalytic_eq_ordinaryHypergeometric (c - a) (c - b) hc hy]
    exact ordinaryHypergeometric_euler_transform a b hc hy
  exact (analyticOnNhd_hypergeometricAnalytic a b hc).eqOn_of_preconnected_of_eventuallyEq
    hg_ana isPreconnected_Iio (show (0 : ℝ) ∈ Set.Iio 1 by norm_num) hev hx

/-- Integrability of Euler's hypergeometric integrand
`t ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b)` on `[0, 1]` for `0 < a < c`
and `x < 1`. -/
theorem intervalIntegrable_euler_hypergeometricAnalytic {a : ℝ} (b : ℝ) {c x : ℝ}
    (ha : 0 < a) (hac : a < c) (hx : x < 1) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b))
      volume 0 1 := by
  have hbeta : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha (sub_pos.mpr hac)
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - x * t) ^ (-b)) (Set.Icc 0 1) := fun t ht ↦ by
    have h1xt : 1 - x * t ≠ 0 := by
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      by_cases ht_eq : t = 0
      · simp [ht_eq]
      · have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have h1x : 0 < 1 - x := sub_pos.mpr hx
        have hsum : 0 < (1 - t) + (1 - x) * t := add_pos_of_nonneg_of_pos h1t (mul_pos h1x hpos)
        linarith
    have hbase : ContinuousAt (fun u : ℝ ↦ (1 - x * u, -b)) t := by fun_prop
    exact (ContinuousAt.comp (g := fun r : ℝ × ℝ ↦ r.1 ^ r.2)
      (f := fun u : ℝ ↦ (1 - x * u, -b))
      (continuousAt_rpow_of_ne (1 - x * t, -b) h1xt) hbase).continuousWithinAt
  exact hbeta.mul_continuousOn (by simpa [Set.uIcc_of_le zero_le_one] using hcont)

/-- **Euler's integral representation** on the full half-line `x < 1` for `0 < a < c`:
`hypergeometricAnalytic a b c x =`
`Γ(c) / (Γ(a) * Γ(c - a)) * ∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b)`.
-/
theorem hypergeometricAnalytic_eq_euler_integral {a : ℝ} (b : ℝ) {c x : ℝ}
    (ha : 0 < a) (hac : a < c) (hx : x < 1) :
    hypergeometricAnalytic a b c x =
      Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a)) *
        ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b) := by
  by_cases hx12 : x < 1 / 2
  · have h1x : 0 < 1 - x := sub_pos.mpr hx
    have hx_ne1 : x ≠ 1 := hx.ne
    set y : ℝ := x / (x - 1)
    have hy : |y| < 1 := abs_div_sub_one_lt_one hx12
    have hpfaff_int := ordinaryHypergeometric_eq_euler_integral (c - b) ha hac hy
    rw [hypergeometricAnalytic_eq_pfaff a b c hx12, hpfaff_int]
    let g : ℝ → ℝ := fun t ↦ (1 - x) * t / (1 - x * t)
    let g' : ℝ → ℝ := fun t ↦ (1 - x) / (1 - x * t) ^ 2
    let k₀ : ℝ → ℝ := fun s ↦ s ^ (a - 1) * (1 - s) ^ (c - a - 1) * (1 - y * s) ^ (-(c - b))
    let k : ℝ → ℝ := fun t ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b)
    have h1xt_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 - x * t := fun t ht ↦ by
      have : 1 - x * t = (1 - t) + (1 - x) * t := by ring
      rw [this]
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      positivity
    have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Ioo 0 1) t := by
      intro t ht
      have hne : 1 - x * t ≠ 0 := (h1xt_pos t ht).ne'
      have hden_deriv : HasDerivAt (fun u : ℝ ↦ 1 - x * u) (-x) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul x) using 1
        ring
      have hnum_deriv : HasDerivAt (fun u : ℝ ↦ (1 - x) * u) (1 - x) t := by
        simpa using (hasDerivAt_id' t).const_mul (1 - x)
      have hd : HasDerivAt g
          (((1 - x) * (1 - x * t) - (1 - x) * t * (-x)) / (1 - x * t) ^ 2) t :=
        hnum_deriv.div hden_deriv hne
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      dsimp only [g']
      ring
    have hg_inj : Set.InjOn g (Set.Ioo 0 1) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hne1 : 1 - x * t₁ ≠ 0 := (h1xt_pos t₁ ht₁).ne'
      have hne2 : 1 - x * t₂ ≠ 0 := (h1xt_pos t₂ ht₂).ne'
      have hcross : (1 - x) * t₁ * (1 - x * t₂) = (1 - x) * t₂ * (1 - x * t₁) :=
        (div_eq_div_iff hne1 hne2).mp heq
      have hmul : (1 - x) * (t₁ - t₂) = 0 := by linear_combination hcross
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact absurd h0 h1x.ne'
      · exact sub_eq_zero.mp h0
    have hg_img : g '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
      ext s
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hpos : 0 < 1 - x * t := h1xt_pos t ht
        have hnum : 0 < (1 - x) * t := mul_pos h1x ht.1
        have hlt : (1 - x) * t < 1 - x * t := by
          have : 1 - x * t - (1 - x) * t = 1 - t := by ring
          linarith [ht.2]
        exact ⟨div_pos hnum hpos, (div_lt_one hpos).mpr hlt⟩
      · intro hs
        have hden : 0 < 1 - x * (1 - s) := by
          have : 1 - x * (1 - s) = s + (1 - x) * (1 - s) := by ring
          rw [this]
          have hs0 : 0 < s := hs.1
          have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
          positivity
        refine ⟨s / (1 - x * (1 - s)), ⟨div_pos hs.1 hden, (div_lt_one hden).mpr ?_⟩, ?_⟩
        · have : 1 - x * (1 - s) - s = (1 - x) * (1 - s) := by ring
          linarith [mul_pos h1x (sub_pos.mpr hs.2)]
        · dsimp only [g]
          have heq : 1 - x * (s / (1 - x * (1 - s))) = (1 - x) / (1 - x * (1 - s)) := by
            field_simp [hden.ne']
            ring
          rw [heq]
          field_simp [hden.ne', h1x.ne']
    have hcov : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |g' t| • k₀ (g t) = (1 - x) ^ a * k t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      have h1xt : 0 < 1 - x * t := h1xt_pos t ht
      have hg'_pos : 0 < g' t := div_pos h1x (sq_pos_of_pos h1xt)
      have h1_sub_g : 1 - g t = (1 - t) / (1 - x * t) := by
        dsimp only [g]
        field_simp [h1xt.ne']
        ring
      have h1_sub_yg : 1 - y * g t = (1 - x * t)⁻¹ := by
        dsimp only [y, g]
        have hx1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx_ne1
        field_simp [hx1_ne, h1xt.ne']
        ring
      have hr1 : g t ^ (a - 1) =
          (1 - x) ^ (a - 1) * t ^ (a - 1) * ((1 - x * t) ^ (a - 1))⁻¹ := by
        dsimp only [g]
        rw [div_rpow (mul_nonneg h1x.le ht0.le) h1xt.le, mul_rpow h1x.le ht0.le, div_eq_mul_inv]
      have hr2 : (1 - g t) ^ (c - a - 1) =
          (1 - t) ^ (c - a - 1) * ((1 - x * t) ^ (c - a - 1))⁻¹ := by
        rw [h1_sub_g, div_rpow ht1.le h1xt.le, div_eq_mul_inv]
      have hr3 : (1 - y * g t) ^ (-(c - b)) = (1 - x * t) ^ (c - b) := by
        rw [h1_sub_yg, inv_rpow h1xt.le, rpow_neg h1xt.le, inv_inv]
      have hr_x : (1 - x) * (1 - x) ^ (a - 1) = (1 - x) ^ a := by
        calc (1 - x) * (1 - x) ^ (a - 1) = (1 - x) ^ (1 : ℝ) * (1 - x) ^ (a - 1) := by
              rw [rpow_one]
          _ = (1 - x) ^ (1 + (a - 1)) := (rpow_add h1x 1 (a - 1)).symm
          _ = (1 - x) ^ a := by ring_nf
      have hr_xt : ((1 - x * t) ^ 2)⁻¹ * ((1 - x * t) ^ (a - 1))⁻¹ *
          ((1 - x * t) ^ (c - a - 1))⁻¹ * (1 - x * t) ^ (c - b) = (1 - x * t) ^ (-b) := by
        rw [← rpow_two (1 - x * t), ← rpow_neg h1xt.le 2, ← rpow_neg h1xt.le (a - 1),
          ← rpow_neg h1xt.le (c - a - 1), ← rpow_add h1xt, ← rpow_add h1xt, ← rpow_add h1xt]
        congr 1
        ring
      rw [smul_eq_mul, abs_of_pos hg'_pos]
      dsimp only [k₀, k, g']
      rw [hr1, hr2, hr3, div_eq_mul_inv]
      calc (1 - x) * ((1 - x * t) ^ 2)⁻¹ *
            ((1 - x) ^ (a - 1) * t ^ (a - 1) * ((1 - x * t) ^ (a - 1))⁻¹ *
              ((1 - t) ^ (c - a - 1) * ((1 - x * t) ^ (c - a - 1))⁻¹) *
              (1 - x * t) ^ (c - b))
          = ((1 - x) * (1 - x) ^ (a - 1)) * (t ^ (a - 1) * (1 - t) ^ (c - a - 1) *
              (((1 - x * t) ^ 2)⁻¹ * ((1 - x * t) ^ (a - 1))⁻¹ *
                ((1 - x * t) ^ (c - a - 1))⁻¹ * (1 - x * t) ^ (c - b))) := by ring
        _ = (1 - x) ^ a * (t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b)) := by
              rw [hr_x, hr_xt]
    have hsubst := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg_deriv hg_inj k₀
    rw [hg_img, setIntegral_congr_fun measurableSet_Ioo hcov, integral_const_mul] at hsubst
    have hI_k₀ : ∫ s in (0 : ℝ)..1, k₀ s = ∫ s in Set.Ioo (0 : ℝ) 1, k₀ s := by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hI_k : ∫ t in (0 : ℝ)..1, k t = ∫ t in Set.Ioo (0 : ℝ) 1, k t := by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc]
    change (1 - x) ^ (-a) * (Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a)) *
        ∫ s in (0 : ℝ)..1, k₀ s) =
      Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a)) * ∫ t in (0 : ℝ)..1, k t
    rw [hI_k₀, hI_k, hsubst]
    have hcancel : (1 - x) ^ (-a) * (1 - x) ^ a = 1 := by
      rw [rpow_neg h1x.le]
      exact inv_mul_cancel₀ (rpow_pos_of_pos h1x a).ne'
    linear_combination (Real.Gamma c / (Real.Gamma a * Real.Gamma (c - a)) *
      ∫ t in Set.Ioo (0 : ℝ) 1, k t) * hcancel
  · have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx⟩
    rw [hypergeometricAnalytic_eq_ordinaryHypergeometric_of_le a b c (not_lt.mp hx12)]
    exact ordinaryHypergeometric_eq_euler_integral b ha hac hx_abs

end Transforms

/-! ### 4. Differentiation, Hypergeometric ODE, and Contiguous Power-Weighted Derivative -/
section Derivatives

/-- Derivative of `Real.hypergeometricAnalytic a b c` in `HasDerivAt` form on `(-∞, 1)` when
`c + n ≠ 0` (`∀ n : ℕ`). -/
theorem hasDerivAt_hypergeometricAnalytic (a b : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hx : x < 1) :
    HasDerivAt (hypergeometricAnalytic a b c)
      (a * b / c * hypergeometricAnalytic (a + 1) (b + 1) (c + 1) x) x := by
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := add_natCast_ne_zero_succ hc
  have hderiv_ana : AnalyticOnNhd ℝ (deriv (hypergeometricAnalytic a b c)) (Set.Iio 1) :=
    fun y hy ↦ (analyticAt_hypergeometricAnalytic a b hc hy).deriv
  have hrhs_ana : AnalyticOnNhd ℝ
      (fun y : ℝ ↦ a * b / c * hypergeometricAnalytic (a + 1) (b + 1) (c + 1) y) (Set.Iio 1) :=
    fun y hy ↦ analyticAt_const.mul (analyticAt_hypergeometricAnalytic (a + 1) (b + 1) hc1 hy)
  have hev : deriv (hypergeometricAnalytic a b c) =ᶠ[𝓝 (0 : ℝ)]
      fun y : ℝ ↦ a * b / c * hypergeometricAnalytic (a + 1) (b + 1) (c + 1) y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy_abs : |y| < 1 := by simpa [Real.norm_eq_abs] using hy
    have hfun_eq : hypergeometricAnalytic a b c =ᶠ[𝓝 y] ordinaryHypergeometric a b c := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show y ∈ Metric.ball (0 : ℝ) 1 by simpa [Metric.mem_ball, dist_zero_right] using hy)]
        with w hw
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
      exact hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc hw
    rw [hfun_eq.deriv_eq, deriv_ordinaryHypergeometric a b hc hy,
      hypergeometricAnalytic_eq_ordinaryHypergeometric (a + 1) (b + 1) hc1 hy_abs]
  have hderiv_eq := hderiv_ana.eqOn_of_preconnected_of_eventuallyEq hrhs_ana isPreconnected_Iio
    (show (0 : ℝ) ∈ Set.Iio 1 by norm_num) hev hx
  dsimp only at hderiv_eq
  rw [← hderiv_eq]
  exact (analyticAt_hypergeometricAnalytic a b hc hx).differentiableAt.hasDerivAt

/-- Derivative formula
`deriv (Real.hypergeometricAnalytic a b c) x =`
`a * b / c * Real.hypergeometricAnalytic (a + 1) (b + 1) (c + 1) x` on `(-∞, 1)`. -/
theorem deriv_hypergeometricAnalytic (a b : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hx : x < 1) :
    deriv (hypergeometricAnalytic a b c) x =
      a * b / c * hypergeometricAnalytic (a + 1) (b + 1) (c + 1) x :=
  (hasDerivAt_hypergeometricAnalytic a b hc hx).deriv

/-- **Gauss's hypergeometric differential equation** for `Real.hypergeometricAnalytic` on
`(-∞, 1)` when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem hypergeometricAnalytic_ode (a b : ℝ) {c x : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (hx : x < 1) :
    x * (1 - x) * deriv (deriv (hypergeometricAnalytic a b c)) x +
      (c - (a + b + 1) * x) * deriv (hypergeometricAnalytic a b c) x -
      a * b * hypergeometricAnalytic a b c x = 0 := by
  let f : ℝ → ℝ := hypergeometricAnalytic a b c
  let L : ℝ → ℝ := fun y ↦ y * (1 - y) * deriv (deriv f) y + (c - (a + b + 1) * y) * deriv f y -
    a * b * f y
  have hf_ana : AnalyticOnNhd ℝ f (Set.Iio 1) := analyticOnNhd_hypergeometricAnalytic a b hc
  have hd1_ana : AnalyticOnNhd ℝ (deriv f) (Set.Iio 1) := fun y hy ↦ (hf_ana y hy).deriv
  have hd2_ana : AnalyticOnNhd ℝ (deriv (deriv f)) (Set.Iio 1) := fun y hy ↦ (hd1_ana y hy).deriv
  have hL_ana : AnalyticOnNhd ℝ L (Set.Iio 1) := fun y hy ↦
    (((analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul (hd2_ana y hy)).add
      ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul (hd1_ana y hy))).sub
      (analyticAt_const.mul (hf_ana y hy))
  have hev : L =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hfun_eq : f =ᶠ[𝓝 y] ordinaryHypergeometric a b c := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show y ∈ Metric.ball (0 : ℝ) 1 by simpa [Metric.mem_ball, dist_zero_right] using hy)]
        with w hw
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
      exact hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc hw
    have hd1_eq : deriv f =ᶠ[𝓝 y] deriv (ordinaryHypergeometric a b c) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show y ∈ Metric.ball (0 : ℝ) 1 by simpa [Metric.mem_ball, dist_zero_right] using hy)]
        with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hloc : f =ᶠ[𝓝 w] ordinaryHypergeometric a b c := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (show w ∈ Metric.ball (0 : ℝ) 1 by simpa [Metric.mem_ball, dist_zero_right] using hw)]
          with u hu
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
        exact hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc hu
      exact hloc.deriv_eq
    have hy_abs : |y| < 1 := by simpa [Real.norm_eq_abs] using hy
    dsimp only [L, f, Pi.zero_apply]
    rw [hd1_eq.deriv_eq, hfun_eq.deriv_eq,
      hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc hy_abs]
    exact ordinaryHypergeometric_ode a b hc hy
  exact hL_ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Iio
    (show (0 : ℝ) ∈ Set.Iio 1 by norm_num) hev hx

private lemma analyticAt_rpow_Ioi (r u : ℝ) (hu : 0 < u) :
    AnalyticAt ℝ (fun t : ℝ ↦ t ^ r) u := by
  have hev : (fun t : ℝ ↦ t ^ r) =ᶠ[𝓝 u] fun t : ℝ ↦ Real.exp (Real.log t * r) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    exact rpow_def_of_pos ht r
  exact ((analyticAt_id.log hu).mul analyticAt_const).rexp'.congr hev.symm

/-- **Contiguous power-weighted derivative** on `(0, ∞)`: for `c > 0` and `u > 0`,
`HasDerivAt (fun t ↦ t ^ c * hypergeometricAnalytic a b (c + 1) (-t))`
`(c * u ^ (c - 1) * hypergeometricAnalytic a b c (-u)) u`. -/
theorem hasDerivAt_rpow_mul_hypergeometricAnalytic_neg (a b : ℝ) {c u : ℝ} (hc : 0 < c)
    (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ t ^ c * hypergeometricAnalytic a b (c + 1) (-t))
      (c * u ^ (c - 1) * hypergeometricAnalytic a b c (-u)) u := by
  have hc0 : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by positivity
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by positivity
  have hc2 : ∀ n : ℕ, (c + 2) + n ≠ 0 := fun n ↦ by positivity
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ s ^ c * hypergeometricAnalytic a b (c + 1) (-s))
        (c * t ^ (c - 1) * hypergeometricAnalytic a b (c + 1) (-t) -
          t ^ c * (a * b / (c + 1) * hypergeometricAnalytic (a + 1) (b + 1) (c + 2) (-t))) t := by
    intro t ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ c) (c * t ^ (c - 1)) t :=
      hasDerivAt_rpow_const (Or.inl (show t ≠ 0 from ht.ne'))
    have hhg : HasDerivAt (fun s : ℝ ↦ hypergeometricAnalytic a b (c + 1) (-s))
        (-(a * b / (c + 1) * hypergeometricAnalytic (a + 1) (b + 1) (c + 2) (-t))) t := by
      have hneg := (hasDerivAt_hypergeometricAnalytic a b hc1
        (by linarith [show 0 < t from ht])).comp t (hasDerivAt_neg t)
      have hneg' : HasDerivAt (fun s : ℝ ↦ hypergeometricAnalytic a b (c + 1) (-s))
          ((a * b / (c + 1) * hypergeometricAnalytic (a + 1) (b + 1) (c + 1 + 1) (-t)) * (-1)) t :=
        hneg
      simpa only [show c + 1 + 1 = c + 2 by ring, mul_neg, mul_one] using hneg'
    have hprod : HasDerivAt (fun s : ℝ ↦ s ^ c * hypergeometricAnalytic a b (c + 1) (-s))
        (c * t ^ (c - 1) * hypergeometricAnalytic a b (c + 1) (-t) +
          t ^ c * -(a * b / (c + 1) * hypergeometricAnalytic (a + 1) (b + 1) (c + 2) (-t))) t :=
      hpow.mul hhg
    simpa only [mul_neg, ← sub_eq_add_neg] using hprod
  let L : ℝ → ℝ := fun t ↦ c * t ^ (c - 1) * hypergeometricAnalytic a b (c + 1) (-t) -
    t ^ c * (a * b / (c + 1) * hypergeometricAnalytic (a + 1) (b + 1) (c + 2) (-t))
  let R : ℝ → ℝ := fun t ↦ c * t ^ (c - 1) * hypergeometricAnalytic a b c (-t)
  have hL_ana : AnalyticOnNhd ℝ L (Set.Ioi 0) := fun t ht ↦ by
    have hneg1 : AnalyticAt ℝ (fun s : ℝ ↦ hypergeometricAnalytic a b (c + 1) (-s)) t :=
      (analyticAt_hypergeometricAnalytic a b hc1 (by linarith [show 0 < t from ht])).comp
        analyticAt_id.neg
    have hneg2 : AnalyticAt ℝ (fun s : ℝ ↦ hypergeometricAnalytic (a + 1) (b + 1) (c + 2) (-s)) t :=
      (analyticAt_hypergeometricAnalytic (a + 1) (b + 1) hc2
        (by linarith [show 0 < t from ht])).comp analyticAt_id.neg
    exact ((analyticAt_const.mul (analyticAt_rpow_Ioi (c - 1) t ht)).mul hneg1).sub
      ((analyticAt_rpow_Ioi c t ht).mul (analyticAt_const.mul hneg2))
  have hR_ana : AnalyticOnNhd ℝ R (Set.Ioi 0) := fun t ht ↦ by
    have hneg0 : AnalyticAt ℝ (fun s : ℝ ↦ hypergeometricAnalytic a b c (-s)) t :=
      (analyticAt_hypergeometricAnalytic a b hc0 (by linarith [show 0 < t from ht])).comp
        analyticAt_id.neg
    exact (analyticAt_const.mul (analyticAt_rpow_Ioi (c - 1) t ht)).mul hneg0
  have hev : L =ᶠ[𝓝 (1 / 2 : ℝ)] R := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)] with t ht
    have ht0 : 0 < t := ht.1
    have ht_abs : |-t| < 1 := by rw [abs_neg, abs_of_pos ht0]; exact ht.2
    have ht_norm : ‖-t‖ < 1 := by simpa [Real.norm_eq_abs] using ht_abs
    have hsum1 := (hasSum_ordinaryHypergeometric a b (c + 1) ht_norm).mul_left c
    have hsum2 := ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 2) ht_norm).mul_left
      (a * b / (c + 1))).mul_left t
    have hsum_rhs := (hasSum_ordinaryHypergeometric a b c ht_norm).mul_left c
    have hterm2 : HasSum (fun n : ℕ ↦
        (n : ℝ) * ordinaryHypergeometricCoefficient a b (c + 1) n * (-t) ^ n)
        (-t * (a * b / (c + 1) * ordinaryHypergeometric (a + 1) (b + 1) (c + 2) (-t))) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
      rw [neg_mul]
      refine (hsum2.neg).congr_fun fun m ↦ ?_
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hc1_0 : c + 1 ≠ 0 := by positivity
      have hsucc : (ascPochhammer ℝ (m + 1)).eval (c + 1) =
          (c + 1) * (ascPochhammer ℝ m).eval (c + 2) := by
        rw [eval_ascPochhammer_succ_left_real m (c + 1), show c + 1 + 1 = c + 2 by ring]
      have hsucc_a : (ascPochhammer ℝ (m + 1)).eval a = a * (ascPochhammer ℝ m).eval (a + 1) :=
        eval_ascPochhammer_succ_left_real m a
      have hsucc_b : (ascPochhammer ℝ (m + 1)).eval b = b * (ascPochhammer ℝ m).eval (b + 1) :=
        eval_ascPochhammer_succ_left_real m b
      simp only [ordinaryHypergeometricCoefficient, hsucc, hsucc_a, hsucc_b, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      rw [mul_inv, mul_inv]
      field_simp [hc1_0, hm1]
    have hcomb := hsum1.add hterm2
    have hseries_eq : c * ordinaryHypergeometric a b (c + 1) (-t) -
        t * (a * b / (c + 1) * ordinaryHypergeometric (a + 1) (b + 1) (c + 2) (-t)) =
        c * ordinaryHypergeometric a b c (-t) := by
      have hid := hcomb.unique (hsum_rhs.congr_fun fun n ↦ ?_)
      · linear_combination hid
      · have hc1n : (ascPochhammer ℝ n).eval (c + 1) ≠ 0 :=
          ascPochhammer_eval_ne_zero_real hc1 n
        have hcn : (ascPochhammer ℝ n).eval c ≠ 0 := ascPochhammer_eval_ne_zero_real hc0 n
        have hcs : c * (ascPochhammer ℝ n).eval (c + 1) =
            (ascPochhammer ℝ n).eval c * (c + n) := by
          have hL := ascPochhammer_succ_eval n c
          have hR := eval_ascPochhammer_succ_left_real n c
          linarith
        simp only [ordinaryHypergeometricCoefficient]
        calc c * ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
              ((ascPochhammer ℝ n).eval (c + 1))⁻¹ * (-t) ^ n) +
              (n : ℝ) * ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
                ((ascPochhammer ℝ n).eval (c + 1))⁻¹) * (-t) ^ n
            = (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (-t) ^ n *
                ((c + n) * ((ascPochhammer ℝ n).eval (c + 1))⁻¹) := by ring
          _ = (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (-t) ^ n *
                (c * ((ascPochhammer ℝ n).eval c)⁻¹) := by
              congr 1
              field_simp [hc1n, hcn]
              rw [mul_comm _ (c + (n : ℝ))] at hcs
              exact hcs.symm
          _ = c * ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
                ((ascPochhammer ℝ n).eval c)⁻¹ * (-t) ^ n) := by ring
    have hpow_split : t ^ c = t ^ (c - 1) * t := by
      calc t ^ c = t ^ ((c - 1) + 1) := by ring_nf
        _ = t ^ (c - 1) * t ^ (1 : ℝ) := rpow_add ht0 (c - 1) 1
        _ = t ^ (c - 1) * t := by rw [rpow_one]
    dsimp only [L, R]
    rw [hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc1 ht_abs,
      hypergeometricAnalytic_eq_ordinaryHypergeometric (a + 1) (b + 1) hc2 ht_abs,
      hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc0 ht_abs, hpow_split]
    linear_combination t ^ (c - 1) * hseries_eq
  have hLR := hL_ana.eqOn_of_preconnected_of_eventuallyEq hR_ana isPreconnected_Ioi
    (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num) hev hu
  exact (hderiv u hu).congr_deriv hLR

end Derivatives

end Real

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/
namespace Hypergeometric

/-- Exact closed-form evaluation outside the unit disk at `x = -2`:
`Real.hypergeometricAnalytic 1 1 2 (-2) = Real.log 3 / 2`. -/
theorem hypergeometricAnalytic_one_one_two_neg_two :
    Real.hypergeometricAnalytic (1 : ℝ) 1 2 (-2) = Real.log 3 / 2 := by
  have hint := Real.hypergeometricAnalytic_eq_euler_integral (a := (1 : ℝ)) 1
    (c := 2) (x := -2) zero_lt_one one_lt_two (by norm_num)
  have hsimp : (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1 - 1) *
      (1 - (-2 : ℝ) * t) ^ (-(1 : ℝ))) = fun t : ℝ ↦ (2 * t + 1)⁻¹ := by
    ext t
    rw [sub_self, show (2 : ℝ) - 1 - 1 = 0 by norm_num, Real.rpow_zero, Real.rpow_zero, one_mul,
      one_mul, Real.rpow_neg_one]
    ring_nf
  have heval : ∫ t in (0 : ℝ)..1, (2 * t + 1)⁻¹ = Real.log 3 / 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.log (2 * s + 1) / 2) ((2 * t + 1)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : 2 * t + 1 ≠ 0 := by linarith [ht.1]
      have harg : HasDerivAt (fun s : ℝ ↦ 2 * s + 1) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).add_const (1 : ℝ)
      have hlog := (harg.log hpos).div_const 2
      refine hlog.congr_deriv ?_
      field_simp
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuousOn_const.mul continuousOn_id |>.add continuousOn_const).inv₀
        (fun t ht ↦ by
          rw [Set.uIcc_of_le zero_le_one] at ht
          dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
          linarith [ht.1])).intervalIntegrable
    rw [hint_eq]
    norm_num
  rw [hint, hsimp, show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_two, Real.Gamma_one, mul_one,
    div_one, one_mul, heval]

/-- Outside the disk of convergence at `x = -2`, the uncontinued Gauss series diverges and takes
the junk value `0`. -/
theorem ordinaryHypergeometric_one_one_two_neg_two_eq_zero :
    ordinaryHypergeometric (1 : ℝ) 1 2 (-2 : ℝ) = 0 := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  refine tsum_eq_zero_of_not_summable fun hs ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦ ‖((n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval 1 *
      (ascPochhammer ℝ n).eval 1 * ((ascPochhammer ℝ n).eval 2)⁻¹) • (-2 : ℝ) ^ n‖)
      atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hs.tendsto_cofinite_zero.norm
  have hge : ∀ n : ℕ, 1 ≤ ‖((n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval 1 *
      (ascPochhammer ℝ n).eval 1 * ((ascPochhammer ℝ n).eval 2)⁻¹) • (-2 : ℝ) ^ n‖ := by
    intro n
    have hpow : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ, pow_succ]
        have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
    have hpoch1 : (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by
      simp [ascPochhammer_eval_one]
    have hpoch2 : (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1)! : ℝ) := by
      have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
      have hL : (ascPochhammer ℝ (n + 1)).eval (1 : ℝ) = (ascPochhammer ℝ n).eval (2 : ℝ) := by
        rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
        simp [one_add_one_eq_two]
      have hR := ascPochhammer_succ_eval n (1 : ℝ)
      rw [hL] at hR
      rw [hR, hpoch1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_neg, abs_two,
      hpoch1, hpoch2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hterm : ((n ! : ℝ)⁻¹ * (n ! : ℝ) * (n ! : ℝ) * (((n : ℝ) + 1) * (n ! : ℝ))⁻¹) *
        (2 : ℝ) ^ n = (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
      field_simp [hn_ne, hn1_ne]
    rw [hterm, one_le_div (by positivity)]
    exact hpow
  exact absurd (ge_of_tendsto htend (Eventually.of_forall hge)) (by norm_num)

/-- Divergence contrast witness at `x = -2`: `Real.hypergeometricAnalytic 1 1 2 (-2)` takes the
positive value `Real.log 3 / 2`, whereas `ordinaryHypergeometric 1 1 2 (-2) = 0`. -/
theorem hypergeometricAnalytic_ne_ordinaryHypergeometric_neg_two :
    Real.hypergeometricAnalytic (1 : ℝ) 1 2 (-2) ≠
      ordinaryHypergeometric (1 : ℝ) 1 2 (-2 : ℝ) := by
  rw [hypergeometricAnalytic_one_one_two_neg_two,
    ordinaryHypergeometric_one_one_two_neg_two_eq_zero]
  exact div_ne_zero (Real.log_pos (by norm_num)).ne' two_ne_zero

/-- Symmetry witness outside the unit disk at `x = -2`:
`Real.hypergeometricAnalytic 1 2 3 (-2) = Real.hypergeometricAnalytic 2 1 3 (-2)`. -/
theorem hypergeometricAnalytic_symm_neg_two_witness :
    Real.hypergeometricAnalytic (1 : ℝ) 2 3 (-2) =
      Real.hypergeometricAnalytic (2 : ℝ) 1 3 (-2) :=
  Real.hypergeometricAnalytic_symm 1 2 (fun n ↦ by positivity) (by norm_num)

/-- Concrete witness for `Real.hasDerivAt_rpow_mul_hypergeometricAnalytic_neg` at `u = 2 > 1`:
`d/dt [t ^ 1 * Real.hypergeometricAnalytic 1 1 2 (-t)]|_{t = 2} = 1 / 3`. -/
theorem hasDerivAt_rpow_mul_hypergeometricAnalytic_neg_witness :
    HasDerivAt (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.hypergeometricAnalytic 1 1 2 (-t)) (1 / 3) 2 := by
  have hd := Real.hasDerivAt_rpow_mul_hypergeometricAnalytic_neg 1 1
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
  have hval : (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) - 1) * Real.hypergeometricAnalytic 1 1 1 (-2) =
      1 / 3 := by
    rw [sub_self, Real.rpow_zero, one_mul, one_mul,
      Real.hypergeometricAnalytic_self_right 1 (fun n ↦ by positivity) (by norm_num)]
    norm_num
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num, hval] using hd

end Hypergeometric

end
