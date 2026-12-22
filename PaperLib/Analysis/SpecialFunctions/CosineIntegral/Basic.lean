module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Real Cosine Integral: Series, Improper Integral, and Asymptotic Expansion

This module develops the real modified cosine integral $\mathrm{Cin}(x)$ and the real cosine
integral $\mathrm{Ci}(x)$ on $\mathbb{R}$, together with their factorial and double-factorial
power series, differentiation and integral representations, improper oscillatory integral
identity, vanishing at $+\infty$, and repeated integration-by-parts asymptotic expansions with
explicit remainder bounds.

## Main declarations

* `Nat.two_mul_factorial_eq`, `Nat.two_mul_factorial_eq_sub_one`: even-factorial decomposition
  $(2(n+1))! = 2^{n+1} (n+1)!\, (2n+1)!!$.
* `Real.modifiedCosineIntegral`, `Real.modifiedCosineIntegral_def`,
  `Real.summable_modifiedCosineIntegral_term`, `Real.hasSum_modifiedCosineIntegral`,
  `Real.modifiedCosineIntegral_zero`, `Real.modifiedCosineIntegral_neg`,
  `Real.modifiedCosineIntegral_eq_doubleFactorial_tsum`,
  `Real.hasDerivAt_modifiedCosineIntegral`, `Real.hasDerivAt_modifiedCosineIntegral_zero`,
  `Real.continuous_modifiedCosineIntegral`, `Real.modifiedCosineIntegral_eq_integral`:
  entire modified cosine integral $\mathrm{Cin}(x) = \int_0^x \frac{1 - \cos t}{t}\,dt$.
* `Real.cosineIntegral`, `Real.cosineIntegral_def`, `Real.cosineIntegral_of_ne_zero`,
  `Real.cosineIntegral_of_pos`, `Real.cosineIntegral_zero`, `Real.cosineIntegral_neg`,
  `Real.cosineIntegral_eq_add_tsum`, `Real.cosineIntegral_eq_doubleFactorial_tsum`,
  `Real.hasDerivAt_cosineIntegral`, `Real.continuousOn_cosineIntegral_Ioi`,
  `Real.cosineIntegral_sub_cosineIntegral`, `Real.tendsto_cosineIntegral_nhdsGT_zero`:
  real cosine integral $\mathrm{Ci}(x) = \gamma + \log|x| - \mathrm{Cin}(x)$ for $x \neq 0$
  (totalized to $0$ at $0$).
* `Real.tendsto_cosineIntegral_atTop`, `Real.tendsto_neg_integral_cos_div_eq_cosineIntegral`:
  vanishing at $+\infty$ and improper oscillatory integral
  $\lim_{R \to \infty} (-\int_x^R \frac{\cos u}{u}\,du) = \mathrm{Ci}(x)$ for $x > 0$.
* `Real.cosineIntegral_eq_sin_div_sub_integral`, `Real.abs_cosineIntegral_sub_sin_div_le`,
  `Real.abs_cosineIntegral_sub_two_term_le`, `Real.cosineIntegral_asymptotic_order_eight`,
  `Real.abs_cosineIntegral_sub_asymptotic_order_eight_le`,
  `Real.abs_cosineIntegral_asymptotic_remainder_nine_le`:
  repeated integration-by-parts asymptotic expansions and explicit remainder estimates.

## References

* Miroslav Krstić, Velimir Todorovski, Kwang Hak Kim, Alessandro Astolfi, *Integrator Forwading
  Design for Unicycles with Constant and Actuated Velocity in Polar Coordinates*,
  arXiv:2509.25579 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Nat

namespace Nat

/-- Even factorial decomposition into powers of `2`, factorials, and odd double factorials:
`(2 * (n + 1))! = 2 ^ (n + 1) * (n + 1)! * (2 * n + 1)‼`. -/
theorem two_mul_factorial_eq (n : ℕ) :
    (2 * (n + 1)).factorial =
      2 ^ (n + 1) * (n + 1).factorial * (2 * n + 1).doubleFactorial := by
  have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [h1, factorial_eq_mul_doubleFactorial, ← h1, doubleFactorial_two_mul]

/-- Even factorial decomposition `(2 * n)! = 2 ^ n * n! * (2 * n - 1)‼` for `1 ≤ n`. -/
theorem two_mul_factorial_eq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (2 * n).factorial = 2 ^ n * n.factorial * (2 * n - 1).doubleFactorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  exact two_mul_factorial_eq m

end Nat

namespace Real

/-! ### Modified cosine integral `Cin` -/

/-- The real modified cosine integral
$\mathrm{Cin}(x) = \sum_{n=0}^\infty \frac{(-1)^n x^{2(n+1)}}{2(n+1)\,(2(n+1))!}$. -/
noncomputable def modifiedCosineIntegral (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (2 * (n + 1)) /
    ((2 * (n + 1) : ℝ) * ((2 * (n + 1)).factorial : ℝ))

/-- Definitional expansion of `Real.modifiedCosineIntegral`. -/
theorem modifiedCosineIntegral_def (x : ℝ) :
    modifiedCosineIntegral x =
      ∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (2 * (n + 1)) /
        ((2 * (n + 1) : ℝ) * ((2 * (n + 1)).factorial : ℝ)) :=
  rfl

/-- The series defining `Real.modifiedCosineIntegral x` is summable for every `x : ℝ`. -/
theorem summable_modifiedCosineIntegral_term (x : ℝ) :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * x ^ (2 * (n + 1)) /
      ((2 * (n + 1) : ℝ) * ((2 * (n + 1)).factorial : ℝ)) := by
  have hdom : Summable fun n : ℕ ↦ |x| ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
    have hcosh := (Real.hasSum_cosh |x|).summable.comp_injective (add_left_injective 1)
    simpa [Function.comp_def, add_comm] using hcosh
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  have hden : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfac : (0 : ℝ) < ((2 * (n + 1)).factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_pos (mul_pos (by linarith) hfac)]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) _) hfac
    (le_mul_of_one_le_left hfac.le hden)

/-- `HasSum` characterization of `Real.modifiedCosineIntegral`. -/
theorem hasSum_modifiedCosineIntegral (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * x ^ (2 * (n + 1)) /
        ((2 * (n + 1) : ℝ) * ((2 * (n + 1)).factorial : ℝ)))
      (modifiedCosineIntegral x) :=
  (summable_modifiedCosineIntegral_term x).hasSum

@[simp, grind =]
theorem modifiedCosineIntegral_zero : modifiedCosineIntegral 0 = 0 := by
  rw [modifiedCosineIntegral_def]
  simp [zero_pow (by omega : 2 * (_ + 1) ≠ 0)]

@[simp, grind =]
theorem modifiedCosineIntegral_neg (x : ℝ) :
    modifiedCosineIntegral (-x) = modifiedCosineIntegral x := by
  rw [modifiedCosineIntegral_def, modifiedCosineIntegral_def]
  refine tsum_congr fun n ↦ ?_
  rw [pow_mul (-x) 2 (n + 1), neg_sq, ← pow_mul]

/-- Double-factorial power series representation of `Real.modifiedCosineIntegral`. -/
theorem modifiedCosineIntegral_eq_doubleFactorial_tsum (x : ℝ) :
    modifiedCosineIntegral x =
      ∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (2 * (n + 1)) /
        ((2 : ℝ) ^ (n + 2) * (n + 1 : ℝ) * ((n + 1).factorial : ℝ) *
          ((2 * n + 1).doubleFactorial : ℝ)) := by
  rw [modifiedCosineIntegral_def]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hfac : ((2 * (n + 1)).factorial : ℝ) =
      (2 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) * ((2 * n + 1).doubleFactorial : ℝ) := by
    exact_mod_cast Nat.two_mul_factorial_eq n
  rw [hfac, pow_succ' (2 : ℝ) (n + 1)]
  ring

private lemma summable_modifiedCosineIntegral_deriv_bound (R : ℝ) :
    Summable fun n : ℕ ↦ |R| ^ (2 * n + 1) / ((2 * (n + 1)).factorial : ℝ) := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b h ↦ by dsimp at h; omega
  have hsub := (Real.summable_pow_div_factorial |R|).comp_injective hinj
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsub
  dsimp [Function.comp_def]
  gcongr
  omega

private lemma tsum_modifiedCosineIntegral_deriv_eq (x : ℝ) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * (n + 1)).factorial : ℝ)) =
      (1 - cos x) / x := by
  by_cases hx : x = 0
  · subst hx; simp [zero_pow (Nat.succ_ne_zero _)]
  have hmul : x * (∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (2 * n + 1) /
      ((2 * (n + 1)).factorial : ℝ)) = 1 - cos x := by
    rw [← tsum_mul_left]
    have hcos := ((hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos x)).neg
    simp only [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, neg_sub] at hcos
    rw [← hcos.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hpow : x * x ^ (2 * n + 1) = x ^ (2 * (n + 1)) := by
      rw [← pow_succ', show (2 * n + 1) + 1 = 2 * (n + 1) by omega]
    rw [mul_div_assoc', ← mul_assoc, mul_comm x ((-1 : ℝ) ^ n), mul_assoc, hpow,
      pow_succ (-1 : ℝ) n]
    ring
  exact eq_div_of_mul_eq hx (by linarith)

/-- Derivative of `Real.modifiedCosineIntegral` at every real point `x`
(equal to `(1 - cos x) / x`, which evaluates to `0` at `x = 0`). -/
theorem hasDerivAt_modifiedCosineIntegral (x : ℝ) :
    HasDerivAt modifiedCosineIntegral ((1 - cos x) / x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 ≤ R := by positivity
  let f : ℕ → ℝ → ℝ := fun n y ↦ (-1 : ℝ) ^ n * y ^ (2 * (n + 1)) /
    ((2 * (n + 1) : ℝ) * ((2 * (n + 1)).factorial : ℝ))
  let f' : ℕ → ℝ → ℝ := fun n y ↦ (-1 : ℝ) ^ n * y ^ (2 * n + 1) /
    ((2 * (n + 1)).factorial : ℝ)
  have hf_deriv : ∀ n : ℕ, ∀ y ∈ Metric.ball x 1, HasDerivAt (f n) (f' n y) y := by
    intro n y _
    dsimp [f, f']
    have hmul := ((hasDerivAt_pow (2 * (n + 1)) y).const_mul ((-1 : ℝ) ^ n)).div_const
      ((2 * (n + 1) : ℝ) * ((2 * (n + 1)).factorial : ℝ))
    refine hmul.congr_deriv ?_
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    push_cast
    have hne : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
    field_simp [hne]
  have hf_bound : ∀ n : ℕ, ∀ y ∈ Metric.ball x 1,
      ‖f' n y‖ ≤ |R| ^ (2 * n + 1) / ((2 * (n + 1)).factorial : ℝ) := by
    intro n y hy
    rw [Real.norm_eq_abs]
    dsimp [f']
    have hyR : |y| ≤ |R| := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rw [abs_of_nonneg hR]; linarith [abs_sub_abs_le_abs_sub y x]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * (n + 1)).factorial : ℝ))]
    gcongr
  have htsum : HasDerivAt (fun y ↦ ∑' n, f n y) (∑' n, f' n x) x :=
    hasDerivAt_tsum_of_isPreconnected (summable_modifiedCosineIntegral_deriv_bound R)
      Metric.isOpen_ball (convex_ball x 1).isPreconnected hf_deriv hf_bound
      (Metric.mem_ball_self zero_lt_one) (summable_modifiedCosineIntegral_term x)
      (Metric.mem_ball_self zero_lt_one)
  simpa only [f, f', ← modifiedCosineIntegral_def, tsum_modifiedCosineIntegral_deriv_eq] using htsum

/-- Derivative of `Real.modifiedCosineIntegral` at `0` equals `0`. -/
theorem hasDerivAt_modifiedCosineIntegral_zero : HasDerivAt modifiedCosineIntegral 0 0 := by
  simpa using hasDerivAt_modifiedCosineIntegral 0

/-- `Real.modifiedCosineIntegral` is continuous on `ℝ`. -/
theorem continuous_modifiedCosineIntegral : Continuous modifiedCosineIntegral :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_modifiedCosineIntegral x).continuousAt

private lemma continuous_one_sub_cos_div : Continuous fun t : ℝ ↦ (1 - cos t) / t := by
  have heq : (fun t : ℝ ↦ (1 - cos t) / t) =
      fun t ↦ ∑' n : ℕ, (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * (n + 1)).factorial : ℝ) :=
    funext fun t ↦ (tsum_modifiedCosineIntegral_deriv_eq t).symm
  rw [heq, continuous_iff_continuousAt]
  intro x
  let R : ℝ := |x| + 1
  have hR : 0 ≤ R := by positivity
  have hcont_on : ContinuousOn
      (fun t : ℝ ↦ ∑' n : ℕ, (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * (n + 1)).factorial : ℝ))
      (Metric.ball x 1) := by
    refine continuousOn_tsum (u := fun n ↦ |R| ^ (2 * n + 1) / ((2 * (n + 1)).factorial : ℝ))
      (fun n ↦ ((continuous_const.mul (continuous_pow (2 * n + 1))).div_const _).continuousOn)
      (summable_modifiedCosineIntegral_deriv_bound R) fun n y hy ↦ ?_
    have hyR : |y| ≤ |R| := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rw [abs_of_nonneg hR]; linarith [abs_sub_abs_le_abs_sub y x]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * (n + 1)).factorial : ℝ))]
    gcongr
  exact hcont_on.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

/-- Integral representation of the modified cosine integral:
$\mathrm{Cin}(x) = \int_0^x \frac{1 - \cos t}{t}\,dt$ for all $x \in \mathbb{R}$. -/
theorem modifiedCosineIntegral_eq_integral (x : ℝ) :
    modifiedCosineIntegral x = ∫ t in (0 : ℝ)..x, (1 - cos t) / t := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_modifiedCosineIntegral t)
    (continuous_one_sub_cos_div.intervalIntegrable 0 x)
  rw [modifiedCosineIntegral_zero, sub_zero] at hftc
  exact hftc.symm

/-! ### Real cosine integral `Ci` -/

/-- The real cosine integral $\mathrm{Ci}(x) = \gamma + \log |x| - \mathrm{Cin}(x)$ for $x \neq 0$,
totalized to $0$ at $x = 0$. -/
noncomputable def cosineIntegral (x : ℝ) : ℝ :=
  if x = 0 then 0 else eulerMascheroniConstant + log |x| - modifiedCosineIntegral x

/-- Definitional expansion of `Real.cosineIntegral`. -/
theorem cosineIntegral_def (x : ℝ) :
    cosineIntegral x =
      if x = 0 then 0 else eulerMascheroniConstant + log |x| - modifiedCosineIntegral x :=
  rfl

/-- Evaluation of `Real.cosineIntegral` away from zero. -/
theorem cosineIntegral_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    cosineIntegral x = eulerMascheroniConstant + log |x| - modifiedCosineIntegral x := by
  simp [cosineIntegral_def, hx]

/-- Evaluation of `Real.cosineIntegral` for positive `x`. -/
theorem cosineIntegral_of_pos {x : ℝ} (hx : 0 < x) :
    cosineIntegral x = eulerMascheroniConstant + log x - modifiedCosineIntegral x := by
  rw [cosineIntegral_of_ne_zero hx.ne', abs_of_pos hx]

@[simp, grind =]
theorem cosineIntegral_zero : cosineIntegral 0 = 0 := by
  simp [cosineIntegral_def]

@[simp, grind =]
theorem cosineIntegral_neg (x : ℝ) : cosineIntegral (-x) = cosineIntegral x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [cosineIntegral_of_ne_zero (neg_ne_zero.mpr hx), cosineIntegral_of_ne_zero hx,
      abs_neg, modifiedCosineIntegral_neg]

private lemma neg_neg_one_pow_mul_pow_even (x : ℝ) (n : ℕ) :
    -((-1 : ℝ) ^ n * x ^ (2 * (n + 1))) = (-x ^ 2) ^ (n + 1) := by
  have h1 : (-x ^ 2) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * (x ^ 2) ^ (n + 1) := by
    rw [← mul_pow]; congr 1; ring
  rw [h1, ← pow_mul, pow_succ (-1 : ℝ) n]; ring

/-- Factorial power series expansion of `Real.cosineIntegral` for `0 < x`:
$\mathrm{Ci}(x) = \gamma + \log x + \sum_{n=0}^\infty \frac{(-x^2)^{n+1}}{2(n+1)(2(n+1))!}$. -/
theorem cosineIntegral_eq_add_tsum {x : ℝ} (hx : 0 < x) :
    cosineIntegral x = eulerMascheroniConstant + log x +
      ∑' n : ℕ, (-x ^ 2) ^ (n + 1) /
        ((2 * (n + 1) : ℝ) * ((2 * (n + 1)).factorial : ℝ)) := by
  rw [cosineIntegral_of_pos hx, sub_eq_add_neg, modifiedCosineIntegral_def, ← tsum_neg]
  congr 1
  exact tsum_congr fun n ↦ by rw [← neg_div, neg_neg_one_pow_mul_pow_even]

/-- Double-factorial power series expansion of `Real.cosineIntegral` for `0 < x`. -/
theorem cosineIntegral_eq_doubleFactorial_tsum {x : ℝ} (hx : 0 < x) :
    cosineIntegral x = eulerMascheroniConstant + log x +
      ∑' n : ℕ, (-x ^ 2) ^ (n + 1) /
        ((2 : ℝ) ^ (n + 2) * (n + 1 : ℝ) * ((n + 1).factorial : ℝ) *
          ((2 * n + 1).doubleFactorial : ℝ)) := by
  rw [cosineIntegral_of_pos hx, sub_eq_add_neg, modifiedCosineIntegral_eq_doubleFactorial_tsum,
    ← tsum_neg]
  congr 1
  exact tsum_congr fun n ↦ by rw [← neg_div, neg_neg_one_pow_mul_pow_even]

/-- Derivative of `Real.cosineIntegral` away from zero: $\mathrm{Ci}'(x) = \frac{\cos x}{x}$. -/
theorem hasDerivAt_cosineIntegral {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt cosineIntegral (cos x / x) x := by
  have hev : cosineIntegral =ᶠ[𝓝 x]
      fun t ↦ eulerMascheroniConstant + log t - modifiedCosineIntegral t := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    rw [cosineIntegral_of_ne_zero ht, log_abs]
  have hd : HasDerivAt (fun t ↦ eulerMascheroniConstant + log t - modifiedCosineIntegral t)
      (cos x / x) x := by
    have h1 := ((hasDerivAt_const x eulerMascheroniConstant).add (hasDerivAt_log hx)).sub
      (hasDerivAt_modifiedCosineIntegral x)
    refine h1.congr_deriv ?_
    field_simp [hx]; ring
  exact hd.congr_of_eventuallyEq hev

/-- `Real.cosineIntegral` is continuous on `(0, ∞)`. -/
theorem continuousOn_cosineIntegral_Ioi : ContinuousOn cosineIntegral (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_cosineIntegral (mem_Ioi.mp hx).ne').continuousAt.continuousWithinAt

/-- Fundamental theorem of calculus for `Real.cosineIntegral` on `(0, ∞)`. -/
theorem cosineIntegral_sub_cosineIntegral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cosineIntegral b - cosineIntegral a = ∫ u in a..b, cos u / u := by
  have hpos : ∀ u ∈ uIcc a b, u ≠ 0 := fun u hu ↦
    (lt_min ha hb |>.trans_le (mem_uIcc.mp hu |>.elim (fun h ↦ (min_le_left _ _).trans h.1)
      (fun h ↦ (min_le_right _ _).trans h.1))).ne'
  have hint : IntervalIntegrable (fun u ↦ cos u / u) volume a b :=
    (continuous_cos.continuousOn.div continuousOn_id hpos).intervalIntegrable
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hasDerivAt_cosineIntegral (hpos u hu)) hint).symm

/-- As $x \to 0^+$, $\mathrm{Ci}(x) \to -\infty$. -/
theorem tendsto_cosineIntegral_nhdsGT_zero : Tendsto cosineIntegral (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun x : ℝ ↦ eulerMascheroniConstant + log x) (𝓝[>] 0) atBot :=
    tendsto_atBot_add_const_left _ eulerMascheroniConstant tendsto_log_nhdsGT_zero
  have h2 : Tendsto (fun x : ℝ ↦ -modifiedCosineIntegral x) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ -modifiedCosineIntegral x) 0 :=
      continuous_modifiedCosineIntegral.neg.continuousAt
    simpa only [modifiedCosineIntegral_zero, neg_zero] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun x : ℝ ↦ eulerMascheroniConstant + log x - modifiedCosineIntegral x)
      (𝓝[>] 0) atBot := by
    simpa only [sub_eq_add_neg] using h1.atBot_add h2
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (cosineIntegral_of_pos hx).symm

/-! ### Improper oscillatory integral and vanishing at `+∞` -/

private lemma abs_exp_neg_sub_cos_div_le {u : ℝ} (hu : 0 < u) :
    |exp (-u) - cos u| / u ≤ 2 := by
  have h1 : |exp (-u) - 1| ≤ u := by
    have ha : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hb : 1 - u ≤ exp (-u) := by linarith [add_one_le_exp (-u)]
    rw [abs_le]; constructor <;> linarith
  have h2 : |1 - cos u| ≤ u := by
    have hm : |cos u - cos 0| ≤ 1 * |u - 0| :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := cos) (f' := fun t ↦ -sin t) (s := univ)
        (fun t _ ↦ (hasDerivAt_cos t).hasDerivWithinAt)
        (fun t _ ↦ by simpa only [Real.norm_eq_abs, abs_neg] using abs_sin_le_one t)
        convex_univ (mem_univ _) (mem_univ _)
    simp only [cos_zero, sub_zero, one_mul, abs_of_pos hu] at hm
    rwa [abs_sub_comm] at hm
  exact (div_le_iff₀ hu).mpr (by
    calc |exp (-u) - cos u| = |(exp (-u) - 1) + (1 - cos u)| := by ring_nf
      _ ≤ |exp (-u) - 1| + |1 - cos u| := abs_add_le _ _
      _ ≤ 2 * u := by linarith)

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ exp (-c * u)) (Ioi 0) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ), exp (-c * u) = 1 / c := by
  have h := integral_exp_mul_Ioi (a := -c) (by linarith) 0
  simp only [mul_zero, exp_zero, neg_div_neg_eq] at h
  simpa [neg_mul] using h

private lemma integrableOn_inv_pow_Ioi {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun u : ℝ ↦ 1 / u ^ m) (Ioi x) := by
  have h1 : (-m : ℝ) < -1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  refine (integrableOn_Ioi_rpow_of_lt h1 hx).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
  dsimp; rw [rpow_neg (hx.trans hu).le, rpow_natCast, one_div]

private lemma integral_inv_pow_Ioi {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    ∫ u in Ioi x, (1 : ℝ) / u ^ m = 1 / (((m : ℝ) - 1) * x ^ (m - 1)) := by
  have h1 : (-m : ℝ) < -1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcongr : ∫ u in Ioi x, (1 : ℝ) / u ^ m = ∫ u in Ioi x, u ^ (-m : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [rpow_neg (hx.trans hu).le, rpow_natCast, one_div]
  rw [hcongr, integral_Ioi_rpow_of_lt h1 hx]
  have hpow : x ^ ((-m : ℝ) + 1) = (x ^ (m - 1))⁻¹ := by
    have hm1 : (-m : ℝ) + 1 = -((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
    rw [hm1, rpow_neg hx.le, rpow_natCast]
  rw [hpow]
  have hne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hne' : -(m : ℝ) + 1 ≠ 0 := by linarith
  have hxne : x ^ (m - 1) ≠ 0 := pow_ne_zero _ hx.ne'
  field_simp [hne, hne', hxne]; ring

private lemma integrableOn_exp_neg_mul_bdd_div_Ioi {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ u ∈ Ioi (1 : ℝ), |f u| ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ exp (-a * u) * (f u / u)) (Ioi 1) := by
  refine ((integrableOn_exp_neg_mul_Ioi ha).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div,
    abs_of_pos (zero_lt_one.trans hu)]
  exact mul_le_of_le_one_right (exp_nonneg _)
    ((div_le_one (zero_lt_one.trans hu)).mpr ((hb u hu).trans hu.le))

private lemma integrableOn_exp_neg_mul_bdd_div_sq_Ioi {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ u, |f u| ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ exp (-a * u) * (f u / u ^ 2)) (Ioi 1) := by
  refine (integrableOn_inv_pow_Ioi zero_lt_one le_rfl).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div,
    abs_of_pos (pow_pos (zero_lt_one.trans hu) 2)]
  have hex : exp (-a * u) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  exact (mul_le_of_le_one_left (by positivity) hex).trans
    (div_le_div_of_nonneg_right (hb u) (by positivity))

private lemma tendsto_exp_neg_mul_bdd_div_zero {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hb : ∀ u, |f u| ≤ 1) :
    Tendsto (fun u : ℝ ↦ exp (-a * u) * (f u / u)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ exp (-a * u)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div,
    abs_of_pos (zero_lt_one.trans hu)]
  exact mul_le_of_le_one_right (exp_nonneg _)
    ((div_le_one (zero_lt_one.trans hu)).mpr ((hb u).trans hu.le))

private lemma integral_exp_neg_mul_cos_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), exp (-a * u) * cos u = a / (a ^ 2 + 1) := by
  have hden : a ^ 2 + 1 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun u ↦ exp (-a * u) * (sin u - a * cos u) / (a ^ 2 + 1)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (exp (-a * u) * cos u) u := by
    intro u _
    have he : HasDerivAt (fun t ↦ exp (-a * t)) (-a * exp (-a * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-a)).exp
    have ht : HasDerivAt (fun t ↦ sin t - a * cos t) (cos u + a * sin u) u := by
      simpa [sub_eq_add_neg, mul_neg] using
        (hasDerivAt_sin u).fun_sub ((hasDerivAt_cos u).const_mul a)
    refine ((he.mul ht).div_const (a ^ 2 + 1)).congr_deriv ?_
    field_simp [hden]; ring
  have hint : IntegrableOn (fun u : ℝ ↦ exp (-a * u) * cos u) (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_Ioi ha).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_nonneg _) (abs_cos_le_one u)
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ (1 + a) / (a ^ 2 + 1) * exp (-a * u)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ exp (-a * u)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
      simpa only [mul_zero] using h0.const_mul ((1 + a) / (a ^ 2 + 1))
    refine squeeze_zero_norm (fun u ↦ ?_) h1
    dsimp [F]
    rw [abs_div, abs_mul, abs_of_pos (exp_pos _),
      abs_of_pos (by positivity : 0 < a ^ 2 + 1)]
    have htri : |sin u - a * cos u| ≤ 1 + a := by
      calc |sin u - a * cos u| ≤ |sin u| + |a * cos u| := abs_sub _ _
        _ = |sin u| + a * |cos u| := by rw [abs_mul, abs_of_pos ha]
        _ ≤ 1 + a * 1 := add_le_add (abs_sin_le_one u)
            (mul_le_mul_of_nonneg_left (abs_cos_le_one u) ha.le)
        _ = 1 + a := by ring
    calc exp (-a * u) * |sin u - a * cos u| / (a ^ 2 + 1)
        ≤ exp (-a * u) * (1 + a) / (a ^ 2 + 1) := by gcongr
      _ = (1 + a) / (a ^ 2 + 1) * exp (-a * u) := by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  dsimp [F]; simp only [mul_zero, exp_zero, sin_zero, cos_zero, one_mul, mul_one, zero_sub]; ring

private lemma integral_exp_neg_sub_cos_div_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), exp (-a * u) * ((exp (-u) - cos u) / u) =
      (1 / 2) * log (a ^ 2 + 1) - log (a + 1) := by
  let G : ℝ → ℝ := fun t ↦ ∫ u in Ioi (0 : ℝ), exp (-t * u) * ((exp (-u) - cos u) / u)
  let H : ℝ → ℝ := fun t ↦ (1 / 2) * log (t ^ 2 + 1) - log (t + 1)
  have hG_deriv : ∀ t : ℝ, 0 < t → HasDerivAt G (t / (t ^ 2 + 1) - 1 / (t + 1)) t := by
    intro t ht
    have hball : Ioo (t / 2) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    have hbound_int : IntegrableOn (fun u : ℝ ↦ 2 * exp (-(t / 2) * u)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi (half_pos ht)).const_mul 2
    have hF_int : IntegrableOn (fun u : ℝ ↦ exp (-t * u) * ((exp (-u) - cos u) / u)) (Ioi 0) := by
      refine hbound_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div, abs_of_pos hu]
      calc exp (-t * u) * (|exp (-u) - cos u| / u)
          ≤ exp (-(t / 2) * u) * 2 :=
            mul_le_mul (exp_le_exp.mpr (by nlinarith)) (abs_exp_neg_sub_cos_div_le hu)
              (by positivity) (exp_nonneg _)
        _ = 2 * exp (-(t / 2) * u) := mul_comm _ _
    have hd_all := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun s u ↦ exp (-s * u) * ((exp (-u) - cos u) / u))
      (F' := fun s u ↦ -exp (-s * u) * (exp (-u) - cos u))
      (bound := fun u ↦ 2 * exp (-(t / 2) * u)) hball
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) hF_int
      (Measurable.aestronglyMeasurable (by fun_prop))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) s hs
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos _)]
        have htri : |exp (-u) - cos u| ≤ 2 := by
          calc |exp (-u) - cos u| ≤ |exp (-u)| + |cos u| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add
                (by rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.mpr (by linarith))
                (abs_cos_le_one u)
            _ = 2 := by norm_num
        calc exp (-s * u) * |exp (-u) - cos u|
            ≤ exp (-(t / 2) * u) * 2 :=
              mul_le_mul (exp_le_exp.mpr (by nlinarith [hs.1])) htri (abs_nonneg _) (exp_nonneg _)
          _ = 2 * exp (-(t / 2) * u) := mul_comm _ _)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) s _
        have he : HasDerivAt (fun r ↦ exp (-r * u)) (-u * exp (-s * u)) s := by
          have hlin : HasDerivAt (fun r ↦ -r * u) (-u) s := by
            simpa using ((hasDerivAt_id s).neg).mul_const u
          simpa [mul_comm] using hlin.exp
        refine (he.mul_const ((exp (-u) - cos u) / u)).congr_deriv ?_
        field_simp [hu.ne'])
    refine hd_all.2.congr_deriv ?_
    have hint1 : IntegrableOn (fun u : ℝ ↦ exp (-(t + 1) * u)) (Ioi 0) :=
      integrableOn_exp_neg_mul_Ioi (by linarith)
    have hint2 : IntegrableOn (fun u : ℝ ↦ exp (-t * u) * cos u) (Ioi 0) := by
      refine (integrableOn_exp_neg_mul_Ioi ht).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_nonneg _) (abs_cos_le_one u)
    have hsplit : (fun u : ℝ ↦ -exp (-t * u) * (exp (-u) - cos u)) =
        fun u ↦ exp (-t * u) * cos u - exp (-(t + 1) * u) := by
      funext u
      have hadd : exp (-t * u) * exp (-u) = exp (-(t + 1) * u) := by rw [← exp_add]; congr 1; ring
      linarith
    rw [hsplit, integral_sub hint2 hint1, integral_exp_neg_mul_cos_Ioi ht,
      integral_exp_neg_mul_Ioi (by linarith)]
  have hH_deriv : ∀ t : ℝ, 0 < t → HasDerivAt H (t / (t ^ 2 + 1) - 1 / (t + 1)) t := by
    intro t ht
    have hd1 : HasDerivAt (fun r ↦ log (r ^ 2 + 1)) ((2 * t) / (t ^ 2 + 1)) t :=
      (by simpa using (hasDerivAt_pow 2 t).add_const 1 : HasDerivAt (fun r ↦ r ^ 2 + 1) (2 * t) t)
        |>.log (by positivity)
    have hd2 : HasDerivAt (fun r ↦ log (r + 1)) (1 / (t + 1)) t :=
      (by simpa using (hasDerivAt_id t).add_const 1 : HasDerivAt (fun r ↦ r + 1) 1 t)
        |>.log (by positivity)
    exact ((hd1.const_mul (1 / 2)).fun_sub hd2).congr_deriv (by ring)
  have hconst : ∀ t ∈ Ioi (0 : ℝ), G t - H t = G a - H a := fun t ht ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr ↦ ((hG_deriv r hr).fun_sub (hH_deriv r hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by rw [((hG_deriv r hr).fun_sub (hH_deriv r hr)).deriv, sub_self]; rfl) ht ha
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ ↦ 2 / t) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hbound : ∀ u ∈ Ioi (0 : ℝ),
        ‖exp (-t * u) * ((exp (-u) - cos u) / u)‖ ≤ 2 * exp (-t * u) := by
      intro u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div, abs_of_pos hu]
      calc exp (-t * u) * (|exp (-u) - cos u| / u)
          ≤ exp (-t * u) * 2 := mul_le_mul_of_nonneg_left (abs_exp_neg_sub_cos_div_le hu)
              (exp_nonneg _)
        _ = 2 * exp (-t * u) := mul_comm _ _
    calc ‖G t‖
        ≤ ∫ u in Ioi (0 : ℝ), ‖exp (-t * u) * ((exp (-u) - cos u) / u)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ), 2 * exp (-t * u) :=
          setIntegral_mono_on
            (((integrableOn_exp_neg_mul_Ioi ht).const_mul 2).mono'
              (Measurable.aestronglyMeasurable (by fun_prop))
              ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
                simpa only [norm_norm] using hbound u hu))
            ((integrableOn_exp_neg_mul_Ioi ht).const_mul 2) measurableSet_Ioi hbound
      _ = 2 / t := by
          rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_Ioi ht]; ring
  have hH_lim : Tendsto H atTop (𝓝 0) := by
    have hev : ∀ᶠ t : ℝ in atTop, H t = (1 / 2) * log ((t ^ 2 + 1) / (t + 1) ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp [H]; rw [log_div (by positivity) (by positivity), log_pow]; ring
    have hrat : Tendsto (fun t : ℝ ↦ (t ^ 2 + 1) / (t + 1) ^ 2) atTop (𝓝 1) := by
      have hnum : Tendsto (fun t : ℝ ↦ (1 : ℝ) + t⁻¹ ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.pow 2)
      have hden : Tendsto (fun t : ℝ ↦ ((1 : ℝ) + t⁻¹) ^ 2) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).pow 2
      have hdiv : Tendsto (fun t : ℝ ↦ (1 + t⁻¹ ^ 2) / (1 + t⁻¹) ^ 2) atTop (𝓝 1) := by
        convert hnum.div hden one_ne_zero using 1; norm_num
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [ht.ne']
    have hlog : Tendsto (fun t : ℝ ↦ (1 / 2) * log ((t ^ 2 + 1) / (t + 1) ^ 2)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun t : ℝ ↦ log ((t ^ 2 + 1) / (t + 1) ^ 2)) atTop (𝓝 (log 1)) :=
        (continuousAt_log one_ne_zero).tendsto.comp hrat
      simpa only [log_one, mul_zero] using hcomp.const_mul (1 / 2)
    exact hlog.congr' (hev.mono fun _ h ↦ h.symm)
  have hdiff0 : Tendsto (fun t ↦ G t - H t) atTop (𝓝 0) := by
    simpa only [sub_self] using hG_lim.sub hH_lim
  have hdiff_const : Tendsto (fun t ↦ G t - H t) atTop (𝓝 (G a - H a)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hconst t ht).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_const hdiff0)

private lemma integral_one_sub_exp_div_sub_exp_div_eq_gamma :
    (∫ u in Ioc (0 : ℝ) 1, (1 - exp (-u)) / u) - (∫ u in Ioi (1 : ℝ), exp (-u) / u) =
      eulerMascheroniConstant := by
  have hint_log_01 : IntegrableOn (fun u : ℝ ↦ log u * exp (-u)) (Ioc 0 1) := by
    have hrpow : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))).const_mul 2
    refine hrpow.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hneg : log u ≤ 0 := log_nonpos hu.1.le hu.2
    have hlog_le : -log u ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
      have h1 : log (u ^ (-(1 / 2 : ℝ))) ≤ u ^ (-(1 / 2 : ℝ)) :=
        (log_le_sub_one_of_pos (rpow_pos_of_pos hu.1 _)).trans (by linarith)
      rw [log_rpow hu.1] at h1
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hneg, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (by linarith) (exp_le_one_iff.mpr (by linarith [hu.1]))).trans
      hlog_le
  have hint_log_1inf : IntegrableOn (fun u : ℝ ↦ log u * exp (-u)) (Ioi 1) := by
    have hdom := (integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2)).mono_set
      (Ioi_subset_Ioi zero_le_one)
    refine (hdom.const_mul 2).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hlog_le : log u ≤ 2 * exp (u / 2) := by
      have h1 : log u ≤ u := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : u / 2 ≤ exp (u / 2) := by linarith [add_one_le_exp (u / 2)]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (log_nonneg hu.le), abs_of_pos (exp_pos _)]
    calc log u * exp (-u) ≤ (2 * exp (u / 2)) * exp (-u) :=
          mul_le_mul_of_nonneg_right hlog_le (exp_nonneg _)
      _ = 2 * exp (-(1 / 2 : ℝ) * u) := by rw [mul_assoc, ← exp_add]; congr 2; ring
  have hint_01 : IntegrableOn (fun u : ℝ ↦ (1 - exp (-u)) / u) (Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hnn : 0 ≤ 1 - exp (-u) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [hu.1]))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hu.1.le)]
    exact (div_le_one hu.1).mpr (by linarith [add_one_le_exp (-u)])
  have hint_1inf : IntegrableOn (fun u : ℝ ↦ exp (-u) / u) (Ioi 1) := by
    refine ((integrableOn_exp_neg_mul_Ioi zero_lt_one).mono_set
      (Ioi_subset_Ioi zero_le_one)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (exp_pos _) (by linarith))]
    simpa [neg_one_mul] using div_le_self (exp_nonneg (-u)) hu.le
  have hpart1 : ∫ u in Ioc (0 : ℝ) 1, (1 - exp (-u)) / u =
      -∫ u in Ioc (0 : ℝ) 1, log u * exp (-u) := by
    have hbdry0 : Tendsto (fun u : ℝ ↦ (1 - exp (-u)) * log u) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ |log u * u ^ (1 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
        simpa only [abs_zero] using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).abs
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      have hnn : 0 ≤ 1 - exp (-u) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [hu.1]))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, rpow_one, abs_mul, abs_of_pos hu.1,
        mul_comm |log u| u]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-u)]) (abs_nonneg _)
    have hbdry1 : Tendsto (fun u : ℝ ↦ (1 - exp (-u)) * log u) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℝ ↦ (1 - exp (-u)) * log u) 1 := by
        fun_prop (disch := norm_num)
      simpa only [log_one, mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (f := fun u ↦ (1 - exp (-u)) * log u)
      (f' := fun u ↦ log u * exp (-u) + (1 - exp (-u)) / u)
      (fun u hu ↦ by
        have h1 : HasDerivAt (fun t ↦ 1 - exp (-t)) (exp (-u)) u := by
          simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).neg.exp)
        exact (h1.mul (hasDerivAt_log hu.1.ne')).congr_deriv (by ring))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hint_log_01.add hint_01)) hbdry0 hbdry1
    rw [sub_self, intervalIntegral.integral_of_le zero_le_one,
      integral_add hint_log_01 hint_01] at hftc
    linarith
  have hpart2 : ∫ u in Ioi (1 : ℝ), exp (-u) / u = ∫ u in Ioi (1 : ℝ), log u * exp (-u) := by
    have hbdry : Tendsto (fun u : ℝ ↦ exp (-u) * log u) atTop (𝓝 0) := by
      have hdom : Tendsto (fun u : ℝ ↦ 2 * exp (-(1 / 2 : ℝ) * u)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun u : ℝ ↦ exp (-(1 / 2 : ℝ) * u)) atTop (𝓝 0) :=
          tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
        simpa only [mul_zero] using h1.const_mul 2
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      have hlog_le : log u ≤ 2 * exp (u / 2) := by
        have h1 : log u ≤ u := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        have h2 : u / 2 ≤ exp (u / 2) := by linarith [add_one_le_exp (u / 2)]
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (log_nonneg hu.le)]
      calc exp (-u) * log u ≤ exp (-u) * (2 * exp (u / 2)) :=
            mul_le_mul_of_nonneg_left hlog_le (exp_nonneg _)
        _ = 2 * exp (-(1 / 2 : ℝ) * u) := by rw [mul_left_comm, ← exp_add]; congr 2; ring
    have heval := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun u ↦ exp (-u) * log u) (f' := fun u ↦ exp (-u) / u - log u * exp (-u))
      (fun u hu ↦ by
        have hu0 : 0 < u := zero_lt_one.trans_le hu
        have h1 : HasDerivAt (fun t ↦ exp (-t)) (-exp (-u)) u := by
          simpa using (hasDerivAt_id u).neg.exp
        exact (h1.mul (hasDerivAt_log hu0.ne')).congr_deriv (by ring))
      (hint_1inf.sub hint_log_1inf) hbdry
    rw [integral_sub hint_1inf hint_log_1inf, log_one, mul_zero, sub_zero] at heval
    linarith
  rw [hpart1, hpart2, eulerMascheroniConstant_eq_neg_integral_log,
    ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_log_01 hint_log_1inf]
  ring

private lemma integrableOn_sin_div_pow_Ioi {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun u : ℝ ↦ sin u / u ^ m) (Ioi x) := by
  refine (integrableOn_inv_pow_Ioi hx hm).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx.trans hu) m)]
  exact div_le_div_of_nonneg_right (abs_sin_le_one u) (pow_nonneg (hx.trans hu).le m)

private lemma integrableOn_cos_div_pow_Ioi {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun u : ℝ ↦ cos u / u ^ m) (Ioi x) := by
  refine (integrableOn_inv_pow_Ioi hx hm).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx.trans hu) m)]
  exact div_le_div_of_nonneg_right (abs_cos_le_one u) (pow_nonneg (hx.trans hu).le m)

private lemma intervalIntegral_cos_div_eq_ibp {x R : ℝ} (hx : 0 < x) (hR : x ≤ R) :
    ∫ u in x..R, cos u / u = sin R / R - sin x / x + ∫ u in x..R, sin u / u ^ 2 := by
  have hpos : ∀ u ∈ uIcc x R, u ≠ 0 := fun u hu ↦ (hx.trans_le ((uIcc_of_le hR ▸ hu).1)).ne'
  have hint1 : IntervalIntegrable (fun u ↦ cos u / u) volume x R :=
    (continuous_cos.continuousOn.div continuousOn_id hpos).intervalIntegrable
  have hint2 : IntervalIntegrable (fun u ↦ sin u / u ^ 2) volume x R :=
    (continuous_sin.continuousOn.div (continuous_pow 2).continuousOn
      (fun u hu ↦ pow_ne_zero 2 (hpos u hu))).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ sin u / u)
    (fun u hu ↦ by
      have hu0 := hpos u hu
      exact ((hasDerivAt_sin u).fun_div (hasDerivAt_id u) hu0).congr_deriv (by
        simp only [id_eq]; field_simp [hu0]))
    (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  linarith

private lemma tendsto_integral_cos_div_Ioi_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦ ∫ u in x..R, cos u / u) atTop
      (𝓝 (-sin x / x + ∫ u in Ioi x, sin u / u ^ 2)) := by
  have hsin : Tendsto (fun R : ℝ ↦ sin R / R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ ↦ (1 : ℝ) / R) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (abs_sin_le_one R) hR.le
  have hint := intervalIntegral_tendsto_integral_Ioi x
    (integrableOn_sin_div_pow_Ioi hx le_rfl) tendsto_id
  have hcomb := (hsin.sub_const (sin x / x)).add hint
  rw [zero_sub, ← neg_div] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop x] with R hR
  exact (intervalIntegral_cos_div_eq_ibp hx hR).symm

private lemma integral_exp_neg_mul_cos_div_Ioi_ibp {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u) =
      -exp (-a) * sin 1 + (∫ u in Ioi (1 : ℝ), exp (-a * u) * (sin u / u ^ 2)) +
        a * ∫ u in Ioi (1 : ℝ), exp (-a * u) * (sin u / u) := by
  have hint_c := integrableOn_exp_neg_mul_bdd_div_Ioi ha continuous_cos.measurable
    fun u _ ↦ abs_cos_le_one u
  have hint_s := integrableOn_exp_neg_mul_bdd_div_Ioi ha continuous_sin.measurable
    fun u _ ↦ abs_sin_le_one u
  have hint_s2 := integrableOn_exp_neg_mul_bdd_div_sq_Ioi ha continuous_sin.measurable
    abs_sin_le_one
  have hint_cs : IntegrableOn
      (fun u : ℝ ↦ exp (-a * u) * (cos u / u) - exp (-a * u) * (sin u / u ^ 2)) (Ioi 1) :=
    hint_c.sub hint_s2
  have hF : ∀ u ∈ Ici (1 : ℝ),
      HasDerivAt (fun t ↦ exp (-a * t) * (sin t / t))
        (exp (-a * u) * (cos u / u) - exp (-a * u) * (sin u / u ^ 2) -
          a * (exp (-a * u) * (sin u / u))) u := by
    intro u hu
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    have he : HasDerivAt (fun t ↦ exp (-a * t)) (-a * exp (-a * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-a)).exp
    have hs : HasDerivAt (fun t ↦ sin t / t) ((cos u * u - sin u) / u ^ 2) u := by
      simpa using (hasDerivAt_sin u).fun_div (hasDerivAt_id u) hu0.ne'
    refine (he.mul hs).congr_deriv ?_
    field_simp [hu0.ne']; ring
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hF
    (hint_cs.sub (hint_s.const_mul a))
    (tendsto_exp_neg_mul_bdd_div_zero ha abs_sin_le_one)
  rw [integral_sub hint_cs (hint_s.const_mul a), integral_sub hint_c hint_s2,
    MeasureTheory.integral_const_mul, mul_one, div_one, zero_sub, ← neg_mul] at heval
  linarith

private lemma abs_integral_exp_neg_mul_sin_div_le {a : ℝ} (ha : 0 < a) :
    |∫ u in Ioi (1 : ℝ), exp (-a * u) * (sin u / u)| ≤ 3 := by
  have hint_s := integrableOn_exp_neg_mul_bdd_div_Ioi ha continuous_sin.measurable
    fun u _ ↦ abs_sin_le_one u
  have hint_c := integrableOn_exp_neg_mul_bdd_div_Ioi ha continuous_cos.measurable
    fun u _ ↦ abs_cos_le_one u
  have hint_c2 := integrableOn_exp_neg_mul_bdd_div_sq_Ioi ha continuous_cos.measurable
    abs_cos_le_one
  have hint_sc : IntegrableOn
      (fun u : ℝ ↦ exp (-a * u) * (sin u / u) + exp (-a * u) * (cos u / u ^ 2)) (Ioi 1) :=
    hint_s.add hint_c2
  have hF : ∀ u ∈ Ici (1 : ℝ),
      HasDerivAt (fun t ↦ -(exp (-a * t) * (cos t / t)))
        (exp (-a * u) * (sin u / u) + exp (-a * u) * (cos u / u ^ 2) +
          a * (exp (-a * u) * (cos u / u))) u := by
    intro u hu
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    have he : HasDerivAt (fun t ↦ exp (-a * t)) (-a * exp (-a * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-a)).exp
    have hc : HasDerivAt (fun t ↦ cos t / t) ((-sin u * u - cos u) / u ^ 2) u := by
      simpa using (hasDerivAt_cos u).fun_div (hasDerivAt_id u) hu0.ne'
    refine (he.mul hc).fun_neg.congr_deriv ?_
    field_simp [hu0.ne']; ring
  have htend : Tendsto (fun u : ℝ ↦ -(exp (-a * u) * (cos u / u))) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_exp_neg_mul_bdd_div_zero ha abs_cos_le_one).neg
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hF
    (hint_sc.add (hint_c.const_mul a)) htend
  rw [integral_add hint_sc (hint_c.const_mul a), integral_add hint_s hint_c2,
    MeasureTheory.integral_const_mul, mul_one, div_one, zero_sub, neg_neg] at heval
  have h1 : |exp (-a) * cos 1| ≤ 1 := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by linarith))).trans
      (abs_cos_le_one 1)
  have h2 : |∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u ^ 2)| ≤ 1 := by
    calc |∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u ^ 2)|
        = ‖∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u ^ 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Ioi (1 : ℝ), ‖exp (-a * u) * (cos u / u ^ 2)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (1 : ℝ), (1 : ℝ) / u ^ 2 := by
          refine setIntegral_mono_on hint_c2.norm (integrableOn_inv_pow_Ioi zero_lt_one le_rfl)
            measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div,
            abs_of_pos (pow_pos (zero_lt_one.trans hu) 2)]
          exact (mul_le_of_le_one_left (by positivity)
            (exp_le_one_iff.mpr (by nlinarith))).trans
            (div_le_div_of_nonneg_right (abs_cos_le_one u) (by positivity))
      _ = 1 := by rw [integral_inv_pow_Ioi zero_lt_one le_rfl]; norm_num
  have h3 : |a * ∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u)| ≤ 1 := by
    rw [abs_mul, abs_of_pos ha]
    have hle : |∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u)| ≤ 1 / a := by
      calc |∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u)|
          = ‖∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ u in Ioi (1 : ℝ), ‖exp (-a * u) * (cos u / u)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ u in Ioi (1 : ℝ), exp (-a * u) := by
            refine setIntegral_mono_on hint_c.norm
              ((integrableOn_exp_neg_mul_Ioi ha).mono_set (Ioi_subset_Ioi zero_le_one))
              measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div,
              abs_of_pos (zero_lt_one.trans hu)]
            exact mul_le_of_le_one_right (exp_nonneg _)
              ((div_le_one (zero_lt_one.trans hu)).mpr ((abs_cos_le_one u).trans hu.le))
        _ ≤ ∫ u in Ioi (0 : ℝ), exp (-a * u) :=
            setIntegral_mono_set (integrableOn_exp_neg_mul_Ioi ha)
              (Eventually.of_forall fun _ ↦ exp_nonneg _)
              (Ioi_subset_Ioi zero_le_one).eventuallySubset
        _ = 1 / a := integral_exp_neg_mul_Ioi ha
    calc a * |∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u)|
        ≤ a * (1 / a) := mul_le_mul_of_nonneg_left hle ha.le
      _ = 1 := mul_one_div_cancel ha.ne'
  have hrew : ∫ u in Ioi (1 : ℝ), exp (-a * u) * (sin u / u) =
      exp (-a) * cos 1 - (∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u ^ 2)) -
        a * ∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u) := by linarith
  rw [hrew]
  calc |exp (-a) * cos 1 - (∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u ^ 2)) -
          a * ∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u)|
      ≤ |exp (-a) * cos 1 - ∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u ^ 2)| +
          |a * ∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u)| := abs_sub _ _
    _ ≤ |exp (-a) * cos 1| + |∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u ^ 2)| +
          |a * ∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u)| := by
        linarith [abs_sub (exp (-a) * cos 1)
          (∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u ^ 2))]
    _ ≤ 3 := by linarith

private lemma cosineIntegral_one_eq_sin_one_sub_integral :
    cosineIntegral 1 = sin 1 - ∫ u in Ioi (1 : ℝ), sin u / u ^ 2 := by
  have hsplit : ∀ a : ℝ, 0 < a →
      (1 / 2) * log (a ^ 2 + 1) - log (a + 1) =
        (∫ u in Ioc (0 : ℝ) 1, exp (-a * u) * ((exp (-u) - cos u) / u)) +
        (∫ u in Ioi (1 : ℝ), exp (-a * u) * (exp (-u) / u)) -
        (-exp (-a) * sin 1 + (∫ u in Ioi (1 : ℝ), exp (-a * u) * (sin u / u ^ 2)) +
          a * ∫ u in Ioi (1 : ℝ), exp (-a * u) * (sin u / u)) := by
    intro a ha
    rw [← integral_exp_neg_sub_cos_div_Ioi ha, ← integral_exp_neg_mul_cos_div_Ioi_ibp ha]
    have hint_all : IntegrableOn (fun u : ℝ ↦ exp (-a * u) * ((exp (-u) - cos u) / u)) (Ioi 0) := by
      refine ((integrableOn_exp_neg_mul_Ioi ha).const_mul 2).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div, abs_of_pos hu]
      calc exp (-a * u) * (|exp (-u) - cos u| / u)
          ≤ exp (-a * u) * 2 := mul_le_mul_of_nonneg_left (abs_exp_neg_sub_cos_div_le hu)
              (exp_nonneg _)
        _ = 2 * exp (-a * u) := mul_comm _ _
    have hint_e := integrableOn_exp_neg_mul_bdd_div_Ioi ha (f := fun u ↦ exp (-u)) (by fun_prop)
      fun u (hu : 1 < u) ↦ by rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.mpr (by linarith)
    have hint_c := integrableOn_exp_neg_mul_bdd_div_Ioi ha continuous_cos.measurable
      fun u _ ↦ abs_cos_le_one u
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self)
        (hint_all.mono_set (Ioi_subset_Ioi zero_le_one))]
    have hfun : ∫ u in Ioi (1 : ℝ), exp (-a * u) * ((exp (-u) - cos u) / u) =
        (∫ u in Ioi (1 : ℝ), exp (-a * u) * (exp (-u) / u)) -
          ∫ u in Ioi (1 : ℝ), exp (-a * u) * (cos u / u) := by
      rw [← integral_sub hint_e hint_c]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    rw [hfun]; ring
  have hL : Tendsto (fun a : ℝ ↦ (1 / 2) * log (a ^ 2 + 1) - log (a + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun a : ℝ ↦ (1 / 2) * log (a ^ 2 + 1) - log (a + 1)) 0 := by
      fun_prop (disch := norm_num)
    simpa only [sq, mul_zero, zero_add, log_one, sub_self] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun a : ℝ ↦ ∫ u in Ioc (0 : ℝ) 1, exp (-a * u) * ((exp (-u) - cos u) / u))
      (𝓝[>] 0) (𝓝 (∫ u in Ioc (0 : ℝ) 1, (exp (-u) - cos u) / u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
      ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div, abs_of_pos hu.1]
      exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hu.1.le)
        (exp_le_one_iff.mpr (by nlinarith [hu.1]))).trans (abs_exp_neg_sub_cos_div_le hu.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
      have hc : ContinuousAt (fun a : ℝ ↦ exp (-a * u) * ((exp (-u) - cos u) / u)) 0 := by
        fun_prop
      simpa only [neg_zero, zero_mul, exp_zero, one_mul] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun a : ℝ ↦ ∫ u in Ioi (1 : ℝ), exp (-a * u) * (exp (-u) / u))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (1 : ℝ), exp (-u) / u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ exp (-u))
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
      ?_ ((integrableOn_exp_neg_mul_Ioi zero_lt_one).mono_set (Ioi_subset_Ioi zero_le_one)
        |>.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi) ?_
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div, abs_of_pos (exp_pos _),
        abs_of_pos (zero_lt_one.trans hu)]
      exact (mul_le_of_le_one_left (div_nonneg (exp_nonneg _) (zero_lt_one.trans hu).le)
        (exp_le_one_iff.mpr (by nlinarith))).trans (div_le_self (exp_nonneg _) hu.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hc : ContinuousAt (fun a : ℝ ↦ exp (-a * u) * (exp (-u) / u)) 0 := by fun_prop
      simpa only [neg_zero, zero_mul, exp_zero, one_mul] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun a : ℝ ↦ ∫ u in Ioi (1 : ℝ), exp (-a * u) * (sin u / u ^ 2))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (1 : ℝ), sin u / u ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ 1 / u ^ 2)
      (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
      ?_ (integrableOn_inv_pow_Ioi zero_lt_one le_rfl) ?_
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div,
        abs_of_pos (pow_pos (zero_lt_one.trans hu) 2)]
      exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) (by positivity))
        (exp_le_one_iff.mpr (by nlinarith))).trans
        (div_le_div_of_nonneg_right (abs_sin_le_one u) (by positivity))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hc : ContinuousAt (fun a : ℝ ↦ exp (-a * u) * (sin u / u ^ 2)) 0 := by fun_prop
      simpa only [neg_zero, zero_mul, exp_zero, one_mul] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun a : ℝ ↦ a * ∫ u in Ioi (1 : ℝ), exp (-a * u) * (sin u / u))
      (𝓝[>] 0) (𝓝 0) := by
    have h3a : Tendsto (fun a : ℝ ↦ 3 * a) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun a : ℝ ↦ 3 * a) 0 := by fun_prop
      simpa only [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h3a
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_integral_exp_neg_mul_sin_div_le ha) ha.le
  have h5 : Tendsto (fun a : ℝ ↦ -exp (-a) * sin 1) (𝓝[>] 0) (𝓝 (-sin 1)) := by
    have hc : ContinuousAt (fun a : ℝ ↦ -exp (-a) * sin 1) 0 := by fun_prop
    simpa only [neg_zero, exp_zero, neg_one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hR := (h1.add h2).sub ((h5.add h3).add h4)
  have hcongr : Tendsto (fun a : ℝ ↦ (1 / 2) * log (a ^ 2 + 1) - log (a + 1)) (𝓝[>] 0)
      (𝓝 ((∫ u in Ioc (0 : ℝ) 1, (exp (-u) - cos u) / u) +
        (∫ u in Ioi (1 : ℝ), exp (-u) / u) - (-sin 1 + (∫ u in Ioi (1 : ℝ), sin u / u ^ 2) + 0))) :=
    hR.congr' (by filter_upwards [self_mem_nhdsWithin] with a ha; exact (hsplit a ha).symm)
  have hzero := tendsto_nhds_unique hcongr hL
  have hcin1 : ∫ u in Ioc (0 : ℝ) 1, (1 - cos u) / u = modifiedCosineIntegral 1 := by
    rw [modifiedCosineIntegral_eq_integral, intervalIntegral.integral_of_le zero_le_one]
  have hint_cin1 : IntegrableOn (fun u : ℝ ↦ (1 - cos u) / u) (Ioc 0 1) :=
    (continuous_one_sub_cos_div.intervalIntegrable 0 1).1
  have hint_exp1 : IntegrableOn (fun u : ℝ ↦ (1 - exp (-u)) / u) (Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hnn : 0 ≤ 1 - exp (-u) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [hu.1]))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hu.1.le)]
    exact (div_le_one hu.1).mpr (by linarith [add_one_le_exp (-u)])
  have hsub01 : ∫ u in Ioc (0 : ℝ) 1, (exp (-u) - cos u) / u =
      modifiedCosineIntegral 1 - ∫ u in Ioc (0 : ℝ) 1, (1 - exp (-u)) / u := by
    rw [← hcin1, ← integral_sub hint_cin1 hint_exp1]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring
  rw [cosineIntegral_of_pos zero_lt_one, log_one, add_zero]
  linarith [hzero, hsub01, integral_one_sub_exp_div_sub_exp_div_eq_gamma]

/-- The real cosine integral vanishes at $+\infty$: $\lim_{x \to +\infty} \mathrm{Ci}(x) = 0$. -/
theorem tendsto_cosineIntegral_atTop : Tendsto cosineIntegral atTop (𝓝 0) := by
  have hev : ∀ᶠ R : ℝ in atTop,
      cosineIntegral R = cosineIntegral 1 + ∫ u in (1 : ℝ)..R, cos u / u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    linarith [cosineIntegral_sub_cosineIntegral zero_lt_one hR]
  have hlim := (tendsto_integral_cos_div_Ioi_limit zero_lt_one).const_add (cosineIntegral 1)
  have hval : cosineIntegral 1 + (-sin 1 / 1 + ∫ u in Ioi (1 : ℝ), sin u / u ^ 2) = 0 := by
    rw [cosineIntegral_one_eq_sin_one_sub_integral, div_one]; ring
  rw [hval] at hlim
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- Improper oscillatory integral representation of the real cosine integral:
for every $x > 0$,
$\lim_{R \to +\infty} \left(-\int_x^R \frac{\cos u}{u}\,du\right) = \mathrm{Ci}(x)$. -/
theorem tendsto_neg_integral_cos_div_eq_cosineIntegral {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦ -∫ u in x..R, cos u / u) atTop (𝓝 (cosineIntegral x)) := by
  have hev : ∀ᶠ R : ℝ in atTop,
      -∫ u in x..R, cos u / u = cosineIntegral x - cosineIntegral R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    linarith [cosineIntegral_sub_cosineIntegral hx hR]
  have hlim : Tendsto (fun R : ℝ ↦ cosineIntegral x - cosineIntegral R) atTop
      (𝓝 (cosineIntegral x)) := by
    simpa only [sub_zero] using tendsto_cosineIntegral_atTop.const_sub (cosineIntegral x)
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-! ### Repeated integration-by-parts asymptotic expansions -/

/-- First integration-by-parts identity for the cosine integral:
for $x > 0$, $\mathrm{Ci}(x) = \frac{\sin x}{x} - \int_x^\infty \frac{\sin u}{u^2}\,du$. -/
theorem cosineIntegral_eq_sin_div_sub_integral {x : ℝ} (hx : 0 < x) :
    cosineIntegral x = sin x / x - ∫ u in Ioi x, sin u / u ^ 2 := by
  have heq := tendsto_nhds_unique (tendsto_neg_integral_cos_div_eq_cosineIntegral hx)
    (tendsto_integral_cos_div_Ioi_limit hx).neg
  rw [heq, neg_add, neg_div, neg_neg, sub_eq_add_neg]

private lemma ibp_sin_div_pow_Ioi {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    ∫ u in Ioi x, sin u / u ^ m =
      cos x / x ^ m - (m : ℝ) * ∫ u in Ioi x, cos u / u ^ (m + 1) := by
  have hint_s := integrableOn_sin_div_pow_Ioi hx hm
  have hint_c := integrableOn_cos_div_pow_Ioi hx (by omega : 2 ≤ m + 1)
  have hF : ∀ u ∈ Ici x,
      HasDerivAt (fun t ↦ -cos t / t ^ m)
        (sin u / u ^ m + (m : ℝ) * (cos u / u ^ (m + 1))) u := by
    intro u hu
    have hu0 : 0 < u := hx.trans_le hu
    have hd := (hasDerivAt_cos u).fun_neg.fun_div (hasDerivAt_pow m u) (pow_ne_zero m hu0.ne')
    refine hd.congr_deriv ?_
    have hpow : u ^ (m - 1) * u = u ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpow2 : u ^ (m + 1) = u ^ m * u := pow_succ u m
    have hm_ne : u ^ m ≠ 0 := pow_ne_zero m hu0.ne'
    rw [hpow2]
    field_simp [hu0.ne', hm_ne]
    calc (sin u * u ^ m - -(cos u * (m : ℝ) * u ^ (m - 1))) * u
        = sin u * (u ^ m * u) + cos u * (m : ℝ) * (u ^ (m - 1) * u) := by ring
      _ = sin u * (u ^ m * u) + cos u * (m : ℝ) * u ^ m := by rw [hpow]
      _ = u ^ m * (sin u * u + cos u * (m : ℝ)) := by ring
  have htend : Tendsto (fun u : ℝ ↦ -cos u / u ^ m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : m ≠ 0)) :
        Tendsto (fun u : ℝ ↦ (1 : ℝ) / u ^ m) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (pow_pos hu m)]
    exact div_le_div_of_nonneg_right (abs_cos_le_one u) (pow_nonneg hu.le m)
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hF
    (hint_s.add (hint_c.const_mul (m : ℝ))) htend
  rw [integral_add hint_s (hint_c.const_mul (m : ℝ)), MeasureTheory.integral_const_mul,
    zero_sub, neg_div, neg_neg] at heval
  linarith

private lemma ibp_cos_div_pow_Ioi {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    ∫ u in Ioi x, cos u / u ^ m =
      -sin x / x ^ m + (m : ℝ) * ∫ u in Ioi x, sin u / u ^ (m + 1) := by
  have hint_c := integrableOn_cos_div_pow_Ioi hx hm
  have hint_s := integrableOn_sin_div_pow_Ioi hx (by omega : 2 ≤ m + 1)
  have hF : ∀ u ∈ Ici x,
      HasDerivAt (fun t ↦ sin t / t ^ m)
        (cos u / u ^ m - (m : ℝ) * (sin u / u ^ (m + 1))) u := by
    intro u hu
    have hu0 : 0 < u := hx.trans_le hu
    have hd := (hasDerivAt_sin u).fun_div (hasDerivAt_pow m u) (pow_ne_zero m hu0.ne')
    refine hd.congr_deriv ?_
    have hpow : u ^ (m - 1) * u = u ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpow2 : u ^ (m + 1) = u ^ m * u := pow_succ u m
    have hm_ne : u ^ m ≠ 0 := pow_ne_zero m hu0.ne'
    rw [hpow2]
    field_simp [hu0.ne', hm_ne]
    calc (cos u * u ^ m - sin u * (m : ℝ) * u ^ (m - 1)) * u
        = cos u * (u ^ m * u) - sin u * (m : ℝ) * (u ^ (m - 1) * u) := by ring
      _ = cos u * (u ^ m * u) - sin u * (m : ℝ) * u ^ m := by rw [hpow]
      _ = u ^ m * (cos u * u - sin u * (m : ℝ)) := by ring
  have htend : Tendsto (fun u : ℝ ↦ sin u / u ^ m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : m ≠ 0)) :
        Tendsto (fun u : ℝ ↦ (1 : ℝ) / u ^ m) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hu m)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one u) (pow_nonneg hu.le m)
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hF
    (hint_c.sub (hint_s.const_mul (m : ℝ))) htend
  rw [integral_sub hint_c (hint_s.const_mul (m : ℝ)), MeasureTheory.integral_const_mul,
    zero_sub, ← neg_div] at heval
  linarith

private lemma abs_integral_bdd_div_pow_le {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) {f : ℝ → ℝ}
    (hint : IntegrableOn (fun u : ℝ ↦ f u / u ^ m) (Ioi x)) (hb : ∀ u, |f u| ≤ 1) :
    |∫ u in Ioi x, f u / u ^ m| ≤ 1 / (((m : ℝ) - 1) * x ^ (m - 1)) := by
  calc |∫ u in Ioi x, f u / u ^ m|
      = ‖∫ u in Ioi x, f u / u ^ m‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u in Ioi x, ‖f u / u ^ m‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi x, (1 : ℝ) / u ^ m := by
        refine setIntegral_mono_on hint.norm (integrableOn_inv_pow_Ioi hx hm)
          measurableSet_Ioi fun u hu ↦ ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx.trans hu) m)]
        exact div_le_div_of_nonneg_right (hb u) (pow_nonneg (hx.trans hu).le m)
    _ = 1 / (((m : ℝ) - 1) * x ^ (m - 1)) := integral_inv_pow_Ioi hx hm

private lemma abs_integral_sin_div_pow_le_two_div {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    |∫ u in Ioi x, sin u / u ^ m| ≤ 2 / x ^ m := by
  rw [ibp_sin_div_pow_Ioi hx hm]
  have h1 : |cos x / x ^ m| ≤ 1 / x ^ m := by
    rw [abs_div, abs_of_pos (pow_pos hx m)]
    exact div_le_div_of_nonneg_right (abs_cos_le_one x) (pow_nonneg hx.le m)
  have h2 : |(m : ℝ) * ∫ u in Ioi x, cos u / u ^ (m + 1)| ≤ 1 / x ^ m := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    have hb := abs_integral_bdd_div_pow_le hx (by omega : 2 ≤ m + 1)
      (integrableOn_cos_div_pow_Ioi hx (by omega)) abs_cos_le_one
    rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
      show (m + 1) - 1 = m by omega] at hb
    calc (m : ℝ) * |∫ u in Ioi x, cos u / u ^ (m + 1)|
        ≤ (m : ℝ) * (1 / ((m : ℝ) * x ^ m)) :=
          mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)
      _ = 1 / x ^ m := by field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
  calc |cos x / x ^ m - (m : ℝ) * ∫ u in Ioi x, cos u / u ^ (m + 1)|
      ≤ |cos x / x ^ m| + |(m : ℝ) * ∫ u in Ioi x, cos u / u ^ (m + 1)| := abs_sub _ _
    _ ≤ 1 / x ^ m + 1 / x ^ m := add_le_add h1 h2
    _ = 2 / x ^ m := by ring

private lemma abs_integral_cos_div_pow_le_two_div {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    |∫ u in Ioi x, cos u / u ^ m| ≤ 2 / x ^ m := by
  rw [ibp_cos_div_pow_Ioi hx hm]
  have h1 : |-sin x / x ^ m| ≤ 1 / x ^ m := by
    rw [abs_div, abs_neg, abs_of_pos (pow_pos hx m)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one x) (pow_nonneg hx.le m)
  have h2 : |(m : ℝ) * ∫ u in Ioi x, sin u / u ^ (m + 1)| ≤ 1 / x ^ m := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    have hb := abs_integral_bdd_div_pow_le hx (by omega : 2 ≤ m + 1)
      (integrableOn_sin_div_pow_Ioi hx (by omega)) abs_sin_le_one
    rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
      show (m + 1) - 1 = m by omega] at hb
    calc (m : ℝ) * |∫ u in Ioi x, sin u / u ^ (m + 1)|
        ≤ (m : ℝ) * (1 / ((m : ℝ) * x ^ m)) :=
          mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)
      _ = 1 / x ^ m := by field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
  calc |-sin x / x ^ m + (m : ℝ) * ∫ u in Ioi x, sin u / u ^ (m + 1)|
      ≤ |-sin x / x ^ m| + |(m : ℝ) * ∫ u in Ioi x, sin u / u ^ (m + 1)| := abs_add_le _ _
    _ ≤ 1 / x ^ m + 1 / x ^ m := add_le_add h1 h2
    _ = 2 / x ^ m := by ring

/-- First-order asymptotic remainder estimate for `Real.cosineIntegral`:
for every $x > 0$, $|\mathrm{Ci}(x) - \frac{\sin x}{x}| \le \frac{2}{x^2}$. -/
theorem abs_cosineIntegral_sub_sin_div_le {x : ℝ} (hx : 0 < x) :
    |cosineIntegral x - sin x / x| ≤ 2 / x ^ 2 := by
  rw [cosineIntegral_eq_sin_div_sub_integral hx, sub_sub_cancel_left, abs_neg]
  exact abs_integral_sin_div_pow_le_two_div hx le_rfl

/-- Second-order asymptotic remainder estimate for `Real.cosineIntegral`:
for every $x > 0$,
$|\mathrm{Ci}(x) - (\frac{\sin x}{x} - \frac{\cos x}{x^2})| \le \frac{6}{x^3}$. -/
theorem abs_cosineIntegral_sub_two_term_le {x : ℝ} (hx : 0 < x) :
    |cosineIntegral x - (sin x / x - cos x / x ^ 2)| ≤ 6 / x ^ 3 := by
  rw [cosineIntegral_eq_sin_div_sub_integral hx, ibp_sin_div_pow_Ioi hx (m := 2) le_rfl]
  have hrew : sin x / x - (cos x / x ^ 2 - (2 : ℕ) * ∫ u in Ioi x, cos u / u ^ 3) -
      (sin x / x - cos x / x ^ 2) = 2 * ∫ u in Ioi x, cos u / u ^ 3 := by
    norm_num
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |∫ u in Ioi x, cos u / u ^ 3|
      ≤ 2 * (2 / x ^ 3) := mul_le_mul_of_nonneg_left
          (abs_integral_cos_div_pow_le_two_div hx (by omega)) (by norm_num)
    _ ≤ 6 / x ^ 3 := by
        have hpos : 0 < x ^ 3 := pow_pos hx 3
        rw [show 2 * (2 / x ^ 3) = 4 / x ^ 3 by ring]
        gcongr; norm_num

/-- Eighth-order integration-by-parts asymptotic expansion of `Real.cosineIntegral` for `x > 0`:
$\mathrm{Ci}(x) = \sin x (\frac{1}{x} - \frac{2!}{x^3} + \frac{4!}{x^5} - \frac{6!}{x^7}) -
\cos x (\frac{1}{x^2} - \frac{3!}{x^4} + \frac{5!}{x^6} - \frac{7!}{x^8}) -
8! \int_x^\infty \frac{\cos u}{u^9}\,du$. -/
theorem cosineIntegral_asymptotic_order_eight {x : ℝ} (hx : 0 < x) :
    cosineIntegral x =
      sin x * (1 / x - ((2 : ℕ).factorial : ℝ) / x ^ 3 +
          ((4 : ℕ).factorial : ℝ) / x ^ 5 - ((6 : ℕ).factorial : ℝ) / x ^ 7) -
        cos x * (1 / x ^ 2 - ((3 : ℕ).factorial : ℝ) / x ^ 4 +
          ((5 : ℕ).factorial : ℝ) / x ^ 6 - ((7 : ℕ).factorial : ℝ) / x ^ 8) -
        ((8 : ℕ).factorial : ℝ) * ∫ u in Ioi x, cos u / u ^ 9 := by
  rw [cosineIntegral_eq_sin_div_sub_integral hx,
    ibp_sin_div_pow_Ioi hx (m := 2) (by omega),
    ibp_cos_div_pow_Ioi hx (m := 3) (by omega),
    ibp_sin_div_pow_Ioi hx (m := 4) (by omega),
    ibp_cos_div_pow_Ioi hx (m := 5) (by omega),
    ibp_sin_div_pow_Ioi hx (m := 6) (by omega),
    ibp_cos_div_pow_Ioi hx (m := 7) (by omega),
    ibp_sin_div_pow_Ioi hx (m := 8) (by omega)]
  norm_num [Nat.factorial]
  ring

/-- Explicit ninth-order remainder bound for the eighth-order asymptotic expansion of
`Real.cosineIntegral`: for every $x > 0$, $|R_9(x)| \le \frac{9!}{x^9}$. -/
theorem abs_cosineIntegral_sub_asymptotic_order_eight_le {x : ℝ} (hx : 0 < x) :
    |cosineIntegral x -
      (sin x * (1 / x - ((2 : ℕ).factorial : ℝ) / x ^ 3 +
          ((4 : ℕ).factorial : ℝ) / x ^ 5 - ((6 : ℕ).factorial : ℝ) / x ^ 7) -
        cos x * (1 / x ^ 2 - ((3 : ℕ).factorial : ℝ) / x ^ 4 +
          ((5 : ℕ).factorial : ℝ) / x ^ 6 - ((7 : ℕ).factorial : ℝ) / x ^ 8))| ≤
      ((9 : ℕ).factorial : ℝ) / x ^ 9 := by
  rw [cosineIntegral_asymptotic_order_eight hx, sub_sub_cancel_left, abs_neg, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hb := abs_integral_cos_div_pow_le_two_div hx (m := 9) (by omega)
  have hpos : 0 < x ^ 9 := pow_pos hx 9
  calc ((8 : ℕ).factorial : ℝ) * |∫ u in Ioi x, cos u / u ^ 9|
      ≤ ((8 : ℕ).factorial : ℝ) * (2 / x ^ 9) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ ≤ ((9 : ℕ).factorial : ℝ) / x ^ 9 := by
        rw [mul_div_assoc']; gcongr; norm_num [Nat.factorial]

/-- Refined bound on the eighth-order asymptotic remainder
$R_9(x) = -8! \int_x^\infty \frac{\cos u}{u^9}\,du$, isolating the $\frac{\sin x}{x^9}$ term so
that $R_9(x) = \mathcal{O}(x^{-10})$ whenever $\sin x = \mathcal{O}(x^{-1})$. -/
theorem abs_cosineIntegral_asymptotic_remainder_nine_le {x : ℝ} (hx : 0 < x) :
    |((8 : ℕ).factorial : ℝ) * ∫ u in Ioi x, cos u / u ^ 9| ≤
      ((8 : ℕ).factorial : ℝ) * |sin x| / x ^ 9 +
        2 * ((9 : ℕ).factorial : ℝ) / x ^ 10 := by
  rw [ibp_cos_div_pow_Ioi hx (m := 9) (by omega), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 : |-sin x / x ^ 9| = |sin x| / x ^ 9 := by
    rw [abs_div, abs_neg, abs_of_pos (pow_pos hx 9)]
  have h2 : |(9 : ℕ) * ∫ u in Ioi x, sin u / u ^ 10| ≤ 9 * (2 / x ^ 10) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_integral_sin_div_pow_le_two_div hx (by omega))
      (by norm_num)
  calc ((8 : ℕ).factorial : ℝ) * |-sin x / x ^ 9 + (9 : ℕ) * ∫ u in Ioi x, sin u / u ^ 10|
      ≤ ((8 : ℕ).factorial : ℝ) *
          (|-sin x / x ^ 9| + |(9 : ℕ) * ∫ u in Ioi x, sin u / u ^ 10|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg _)
    _ ≤ ((8 : ℕ).factorial : ℝ) * (|sin x| / x ^ 9 + 9 * (2 / x ^ 10)) := by
        rw [h1]; gcongr
    _ = ((8 : ℕ).factorial : ℝ) * |sin x| / x ^ 9 +
          2 * ((9 : ℕ).factorial : ℝ) / x ^ 10 := by
        norm_num [Nat.factorial]; ring

end Real
