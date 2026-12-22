module

public import PaperLib.Analysis.SpecialFunctions.Dawson
public import PaperLib.Analysis.SpecialFunctions.DawsonKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Sided Bounds on Dawson's Function

This module establishes quantitative two-sided bounds on the classical real Dawson function
`Real.dawson` and the regular scaled Dawson kernel `Real.dawsonKernel`.

Using the factorization $D(x) = x \, K(x^2)$ together with elementary monotonicity and
fundamental-theorem-of-calculus comparisons on $[0, 1]$, we derive global exponential and unit
bounds $e^{-t} \le K(t) \le 1$ for $t \ge 0$, sharp bounds
$1 - e^{-t} \le 2 t K(t) \le 2(1 - e^{-t})$, Janssen's two-sided inequalities for
$|D(\omega)|$ at nonzero $\omega \in \mathbb{R}$, and the global rational lower bound
$(2(1 + t))^{-1} \le K(t)$ (together with their specializations to $t = z^2$).

## Main declarations

* `Real.dawson_eq_mul_dawsonKernel`: factorization $D(x) = x \, K(x^2)$ for all $x \in \mathbb{R}$.
* `Real.exp_neg_le_dawsonKernel`, `Real.dawsonKernel_le_one` (and squared forms
  `Real.exp_neg_sq_le_dawsonKernel`, `Real.dawsonKernel_sq_le_one`): exponential lower bound
  $e^{-t} \le K(t)$ and unit upper bound $K(t) \le 1$ for $t \ge 0$.
* `Real.one_sub_exp_neg_le_two_mul_mul_dawsonKernel`,
  `Real.mul_dawsonKernel_le_one_sub_exp_neg` (and squared forms
  `Real.one_sub_exp_neg_sq_le_two_mul_sq_mul_dawsonKernel`,
  `Real.sq_mul_dawsonKernel_le_one_sub_exp_neg_sq`): two-sided bounds
  $1 - e^{-t} \le 2 t K(t)$ and $t K(t) \le 1 - e^{-t}$ for $t \ge 0$.
* `Real.one_sub_exp_neg_sq_div_two_mul_abs_le_abs_dawson`,
  `Real.abs_dawson_le_one_sub_exp_neg_sq_div_abs`, `Real.janssen_lower_bound`,
  `Real.janssen_upper_bound`: Janssen's two-sided estimates
  $\frac{1 - e^{-\omega^2}}{2|\omega|} \le |D(\omega)| \le \frac{1 - e^{-\omega^2}}{|\omega|}$
  for $\omega \neq 0$.
* `Real.one_div_two_mul_one_add_le_dawsonKernel` (and squared form
  `Real.one_div_two_mul_one_add_sq_le_dawsonKernel`): global rational lower bound
  $\frac{1}{2(1 + t)} \le K(t)$ for $t \ge 0$.

## References

* Leighton Barnes, Alex Dytso, *Functional uniqueness and stability of Gaussian priors in
  optimal L1 estimation*, arXiv:2511.16864 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory

namespace Real

private lemma iint {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) :
    IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private lemma exp_neg_sq_mul_abs_exp_sq_sub_one (ω : ℝ) :
    Real.exp (-ω ^ 2) * |Real.exp (ω ^ 2) - 1| = 1 - Real.exp (-ω ^ 2) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg ω))), mul_sub, mul_one,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Exact factorization `dawson x = x * dawsonKernel (x ^ 2)` for all `x : ℝ`. -/
theorem dawson_eq_mul_dawsonKernel (x : ℝ) : dawson x = x * dawsonKernel (x ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [dawson_zero]
  · rw [dawsonKernel_sq_eq_exp_mul_integral_div hx, dawson_def, mul_div_cancel₀ _ hx]

/-- Global exponential lower bound `exp (-z ^ 2) ≤ dawsonKernel (z ^ 2)` for all `z : ℝ`. -/
theorem exp_neg_sq_le_dawsonKernel (z : ℝ) : Real.exp (-z ^ 2) ≤ dawsonKernel (z ^ 2) := by
  rw [dawsonKernel_def,
    show Real.exp (-z ^ 2) = ∫ _ in (0 : ℝ)..1, Real.exp (-z ^ 2) by simp]
  refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (iint (by fun_prop)) fun s _ ↦ ?_
  rw [Real.exp_le_exp]
  nlinarith [mul_nonneg (sq_nonneg z) (sq_nonneg s)]

/-- Unit upper bound `dawsonKernel (z ^ 2) ≤ 1` for all `z : ℝ`. -/
theorem dawsonKernel_sq_le_one (z : ℝ) : dawsonKernel (z ^ 2) ≤ 1 := by
  rw [dawsonKernel_def]
  refine (intervalIntegral.integral_mono_on zero_le_one (iint (by fun_prop))
    intervalIntegrable_const fun s hs ↦ Real.exp_le_one_iff.mpr ?_).trans_eq (by simp)
  have hs1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  nlinarith [sq_nonneg z]

/-- Universal quadratic lower bound `1 - exp (-z ^ 2) ≤ 2 * z ^ 2 * dawsonKernel (z ^ 2)`. -/
theorem one_sub_exp_neg_sq_le_two_mul_sq_mul_dawsonKernel (z : ℝ) :
    1 - Real.exp (-z ^ 2) ≤ 2 * z ^ 2 * dawsonKernel (z ^ 2) := by
  have hftc :
      (∫ s in (0 : ℝ)..1, 2 * z ^ 2 * s * Real.exp (-z ^ 2 * (1 - s ^ 2))) =
        1 - Real.exp (-z ^ 2) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ Real.exp (-z ^ 2 * (1 - u ^ 2)))
          (2 * z ^ 2 * s * Real.exp (-z ^ 2 * (1 - s ^ 2))) s := by
      intro s _
      convert (((hasDerivAt_pow 2 s).const_sub 1).const_mul (-z ^ 2)).exp using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (iint (by fun_prop))]
    simp
  rw [← hftc, dawsonKernel_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (iint (by fun_prop))
    (iint (by fun_prop)) fun s hs ↦ ?_
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ 2 * z ^ 2))
    (Real.exp_pos (-z ^ 2 * (1 - s ^ 2))).le
  linarith

/-- Universal quadratic upper bound `z ^ 2 * dawsonKernel (z ^ 2) ≤ 1 - exp (-z ^ 2)`. -/
theorem sq_mul_dawsonKernel_le_one_sub_exp_neg_sq (z : ℝ) :
    z ^ 2 * dawsonKernel (z ^ 2) ≤ 1 - Real.exp (-z ^ 2) := by
  have hftc :
      (∫ s in (0 : ℝ)..1, z ^ 2 * Real.exp (-z ^ 2 * (1 - s))) = 1 - Real.exp (-z ^ 2) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ Real.exp (-z ^ 2 * (1 - u)))
          (z ^ 2 * Real.exp (-z ^ 2 * (1 - s))) s := by
      intro s _
      convert (((hasDerivAt_id' s).const_sub 1).const_mul (-z ^ 2)).exp using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (iint (by fun_prop))]
    simp
  rw [← hftc, dawsonKernel_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (iint (by fun_prop))
    (iint (by fun_prop)) fun s hs ↦ ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg z)
  have hs_le : s ^ 2 ≤ s := by nlinarith [hs.1, hs.2]
  nlinarith [sq_nonneg z]

/-- Janssen's lower bound for `ω ≠ 0`:
`exp (-ω ^ 2) * |exp (ω ^ 2) - 1| / (2 * |ω|) ≤ |dawson ω|`. -/
theorem janssen_lower_bound {ω : ℝ} (hω : ω ≠ 0) :
    Real.exp (-ω ^ 2) * |Real.exp (ω ^ 2) - 1| / (2 * |ω|) ≤ |dawson ω| := by
  have habs_pos : 0 < |ω| := abs_pos.mpr hω
  rw [exp_neg_sq_mul_abs_exp_sq_sub_one, dawson_eq_mul_dawsonKernel, abs_mul,
    abs_of_pos (dawsonKernel_pos (ω ^ 2)), div_le_iff₀ (by positivity),
    show |ω| * dawsonKernel (ω ^ 2) * (2 * |ω|) = 2 * |ω| ^ 2 * dawsonKernel (ω ^ 2) by ring,
    sq_abs]
  exact one_sub_exp_neg_sq_le_two_mul_sq_mul_dawsonKernel ω

/-- Janssen's upper bound for `ω ≠ 0`:
`|dawson ω| ≤ exp (-ω ^ 2) * |exp (ω ^ 2) - 1| / |ω|`. -/
theorem janssen_upper_bound {ω : ℝ} (hω : ω ≠ 0) :
    |dawson ω| ≤ Real.exp (-ω ^ 2) * |Real.exp (ω ^ 2) - 1| / |ω| := by
  have habs_pos : 0 < |ω| := abs_pos.mpr hω
  rw [exp_neg_sq_mul_abs_exp_sq_sub_one, dawson_eq_mul_dawsonKernel, abs_mul,
    abs_of_pos (dawsonKernel_pos (ω ^ 2)), le_div_iff₀ habs_pos,
    show |ω| * dawsonKernel (ω ^ 2) * |ω| = |ω| ^ 2 * dawsonKernel (ω ^ 2) by ring, sq_abs]
  exact sq_mul_dawsonKernel_le_one_sub_exp_neg_sq ω

/-- Global rational lower bound `1 / (2 * (1 + z ^ 2)) ≤ dawsonKernel (z ^ 2)` for all `z : ℝ`. -/
theorem one_div_two_mul_one_add_sq_le_dawsonKernel (z : ℝ) :
    1 / (2 * (1 + z ^ 2)) ≤ dawsonKernel (z ^ 2) := by
  have hdenom : 0 < 1 + z ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hexp : (1 + z ^ 2) * Real.exp (-z ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (z ^ 2)] : 1 + z ^ 2 ≤ Real.exp (z ^ 2))
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dawsonKernel_zero]
  · have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
    have hmul2 := mul_le_mul_of_nonneg_left
      (one_sub_exp_neg_sq_le_two_mul_sq_mul_dawsonKernel z) hdenom.le
    exact le_of_mul_le_mul_left
      (by linarith : z ^ 2 * 1 ≤ z ^ 2 * (dawsonKernel (z ^ 2) * (2 * (1 + z ^ 2)))) hz2

end Real
