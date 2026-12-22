module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.Harmonic.Defs

import Mathlib.NumberTheory.ZetaValues

/-!
# Complex Harmonic Numbers and Half-Integer Odd-Harmonic Evaluations

This module defines the complex harmonic numbers of orders one and two, `Complex.harmonicNumber`
and `Complex.harmonicNumberTwo`, in terms of `Complex.digamma`, `Complex.polygamma`,
`Real.eulerMascheroniConstant`, and $\pi^2 / 6$, and develops their algebraic, analytic,
partial-fraction, and half-integer odd-harmonic theory.

## Main declarations

- `Complex.harmonicNumber`, `Complex.harmonicNumberTwo`: complex harmonic numbers
  $H_x = \psi(x + 1) + \gamma$ and $H_x^{(2)} = \pi^2 / 6 - \psi^{(1)}(x + 1)$, with
  `Complex.harmonicNumber_def`, `Complex.harmonicNumberTwo_def`, `Complex.harmonicNumber_zero`,
  `Complex.harmonicNumberTwo_zero`, `Complex.harmonicNumber_natCast`,
  `Complex.harmonicNumberTwo_natCast`, and `Complex.harmonicNumberTwo_natCast_eq_sum`.
- `Complex.harmonicNumber_add_one`, `Complex.harmonicNumber_sub_one`,
  `Complex.harmonicNumberTwo_add_one`, `Complex.harmonicNumberTwo_sub_one`,
  `Complex.harmonicNumber_sub_harmonicNumber`, `Complex.harmonicNumberTwo_sub_harmonicNumberTwo`,
  `Complex.harmonicNumber_neg_one_pole_avoidance`,
  `Complex.harmonicNumberTwo_neg_one_pole_avoidance`: unit-shift recurrences, differences, and
  sharpness witnesses at the pole $x = -1$.
- `Complex.analyticAt_harmonicNumber`, `Complex.differentiableAt_harmonicNumber`,
  `Complex.hasDerivAt_harmonicNumber`, `Complex.hasDerivAt_harmonicNumberTwo`,
  `Complex.tendsto_harmonicNumber_div_self`, `Complex.harmonicNumber_eq_tsum`,
  `Complex.harmonicNumberTwo_eq_tsum`: holomorphy, complex derivatives, origin slope
  $\lim_{b \to 0} H_b / b = \pi^2 / 6$, and Gauss/Hurwitz partial-fraction series.
- `Complex.harmonicNumber_neg_one_half`, `Complex.harmonicNumber_one_half`,
  `Complex.harmonicNumber_neg_three_halves`, `Complex.harmonicNumber_nat_sub_half`,
  `Complex.harmonicNumber_nat_add_half`, `Complex.harmonicNumberTwo_neg_one_half`,
  `Complex.harmonicNumberTwo_nat_sub_half`, `Harmonic.harmonic_two_mul`,
  `Harmonic.harmonic_two_mul_sub_one`: half-integer evaluations in terms of
  `Harmonic.oddHarmonic`, logarithm-free half-integer difference identities, and dyadic parity
  formulas for classical harmonic numbers.

## References

* Kunle Adegoke, Robert Frontczak, *Some notes on an identity of Frisch*, arXiv:2405.10978
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Complex

/-! ### Definitions and Basic Evaluations -/

/-- The complex harmonic number `H_x = ψ(x + 1) + γ`, extending the classical harmonic numbers
to `ℂ` (with totalized value `γ` at poles `x ∈ -ℕ≥1`). -/
def harmonicNumber (x : ℂ) : ℂ := digamma (x + 1) + Real.eulerMascheroniConstant

/-- The second-order complex harmonic number `H_x^{(2)} = π² / 6 - ψ^{(1)}(x + 1)`, extending
the order-two generalized harmonic numbers to `ℂ`. -/
def harmonicNumberTwo (x : ℂ) : ℂ := (Real.pi : ℂ) ^ 2 / 6 - polygamma 1 (x + 1)

/-- Definitional unfolding of `Complex.harmonicNumber`. -/
theorem harmonicNumber_def (x : ℂ) :
    harmonicNumber x = digamma (x + 1) + Real.eulerMascheroniConstant := (rfl)

/-- Definitional unfolding of `Complex.harmonicNumberTwo`. -/
theorem harmonicNumberTwo_def (x : ℂ) :
    harmonicNumberTwo x = (Real.pi : ℂ) ^ 2 / 6 - polygamma 1 (x + 1) := (rfl)

/-- At `x = 0`, `H_0 = 0`. -/
@[simp, grind =]
theorem harmonicNumber_zero : harmonicNumber 0 = 0 := by
  simp [harmonicNumber_def, digamma_one]

/-- At `x = 0`, `H_0^{(2)} = 0`. -/
@[simp, grind =]
theorem harmonicNumberTwo_zero : harmonicNumberTwo 0 = 0 := by
  simp [harmonicNumberTwo_def, polygamma_one_one]

/-- At natural numbers `n : ℕ`, `Complex.harmonicNumber n` agrees with the classical rational
harmonic number `(harmonic n : ℂ)`. -/
@[simp, grind =]
theorem harmonicNumber_natCast (n : ℕ) : harmonicNumber (n : ℂ) = (harmonic n : ℂ) := by
  rw [harmonicNumber_def, digamma_nat_add_one, sub_add_cancel]

/-- At natural numbers `n : ℕ`, `Complex.harmonicNumberTwo n` equals the finite reciprocal-square
sum `∑ k ∈ Finset.Icc 1 n, 1 / (k : ℂ) ^ 2`. -/
theorem harmonicNumberTwo_natCast_eq_sum (n : ℕ) :
    harmonicNumberTwo (n : ℂ) = ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℂ) ^ 2 := by
  have h1 : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k hk ↦ by
    have hr := congrArg Complex.re hk
    simp only [add_re, one_re, natCast_re, zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpg := polygamma_add_nat (le_refl 1) h1 n
  rw [add_comm (1 : ℂ) (n : ℂ), polygamma_one_one] at hpg
  rw [harmonicNumberTwo_def, hpg]
  have hsum : (Real.pi : ℂ) ^ 2 / 6 -
      ((Real.pi : ℂ) ^ 2 / 6 + ∑ k ∈ Finset.range n, (-1 : ℂ) ^ 1 * (1 : ℕ).factorial /
        ((1 : ℂ) + k) ^ (1 + 1)) =
      ∑ k ∈ Finset.range n, 1 / ((k : ℂ) + 1) ^ 2 := by
    rw [sub_add_cancel_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [add_comm (1 : ℂ) (k : ℂ), div_eq_mul_inv]
  rw [hsum]
  clear hpg hsum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    push_cast; rfl

/-- At natural numbers `n : ℕ`, `Complex.harmonicNumberTwo n` agrees with the generalized harmonic
number `(Harmonic.genHarmonic n 2 : ℂ)`. -/
@[simp, grind =]
theorem harmonicNumberTwo_natCast (n : ℕ) :
    harmonicNumberTwo (n : ℂ) = (Harmonic.genHarmonic n 2 : ℂ) := by
  rw [harmonicNumberTwo_natCast_eq_sum]
  have hreal : Harmonic.genHarmonic n ((2 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2 := Harmonic.genHarmonic_natCast n 2
  norm_num at hreal
  rw [hreal]
  push_cast [one_div]
  rfl

/-- Concrete evaluation `H_1 = 1`. -/
theorem harmonicNumber_one : harmonicNumber 1 = 1 := by
  simpa using harmonicNumber_natCast 1

/-- Concrete evaluation `H_1^{(2)} = 1`. -/
theorem harmonicNumberTwo_one : harmonicNumberTwo 1 = 1 := by
  simpa using harmonicNumberTwo_natCast 1

/-! ### Shift Recurrences, Differences, and Pole Sharpness -/

private theorem add_nat_ne_zero_of_ne_neg_nat {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) (k : ℕ) :
    z + k ≠ 0 :=
  fun h ↦ hz k (by linear_combination h)

/-- **Unit forward-shift recurrence** for `Complex.harmonicNumber`: for every `x : ℂ` with
`∀ m : ℕ, x + 1 ≠ -(m : ℂ)`, `H_{x+1} = H_x + 1 / (x + 1)`. -/
theorem harmonicNumber_add_one {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    harmonicNumber (x + 1) = harmonicNumber x + 1 / (x + 1) := by
  rw [harmonicNumber_def, harmonicNumber_def, digamma_apply_add_one (x + 1) hx, one_div]
  ring

/-- **Unit backward-shift recurrence** for `Complex.harmonicNumber`: for every `x : ℂ` with
`∀ m : ℕ, x ≠ -(m : ℂ)`, `H_x = H_{x-1} + 1 / x`. -/
theorem harmonicNumber_sub_one {x : ℂ} (hx : ∀ m : ℕ, x ≠ -(m : ℂ)) :
    harmonicNumber x = harmonicNumber (x - 1) + 1 / x := by
  have hx1 : ∀ m : ℕ, (x - 1) + 1 ≠ -(m : ℂ) := by simpa only [sub_add_cancel] using hx
  simpa only [sub_add_cancel] using harmonicNumber_add_one hx1

/-- **Unit forward-shift recurrence** for `Complex.harmonicNumberTwo`: for every `x : ℂ` with
`∀ m : ℕ, x + 1 ≠ -(m : ℂ)`, `H_{x+1}^{(2)} = H_x^{(2)} + 1 / (x + 1)^2`. -/
theorem harmonicNumberTwo_add_one {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    harmonicNumberTwo (x + 1) = harmonicNumberTwo x + 1 / (x + 1) ^ 2 := by
  have hpg := polygamma_add_one (le_refl 1) (add_nat_ne_zero_of_ne_neg_nat hx)
  rw [harmonicNumberTwo_def, harmonicNumberTwo_def, hpg]
  norm_num [Nat.factorial]
  ring

/-- **Unit backward-shift recurrence** for `Complex.harmonicNumberTwo`: for every `x : ℂ` with
`∀ m : ℕ, x ≠ -(m : ℂ)`, `H_x^{(2)} = H_{x-1}^{(2)} + 1 / x^2`. -/
theorem harmonicNumberTwo_sub_one {x : ℂ} (hx : ∀ m : ℕ, x ≠ -(m : ℂ)) :
    harmonicNumberTwo x = harmonicNumberTwo (x - 1) + 1 / x ^ 2 := by
  have hx1 : ∀ m : ℕ, (x - 1) + 1 ≠ -(m : ℂ) := by simpa only [sub_add_cancel] using hx
  simpa only [sub_add_cancel] using harmonicNumberTwo_add_one hx1

/-- Difference of complex harmonic numbers in terms of `Complex.digamma`:
`H_x - H_y = ψ(x + 1) - ψ(y + 1)` unconditionally on `ℂ`. -/
theorem harmonicNumber_sub_harmonicNumber (x y : ℂ) :
    harmonicNumber x - harmonicNumber y = digamma (x + 1) - digamma (y + 1) := by
  rw [harmonicNumber_def, harmonicNumber_def]; ring

/-- Difference of second-order complex harmonic numbers in terms of `Complex.polygamma 1`:
`H_y^{(2)} - H_x^{(2)} = ψ^{(1)}(x + 1) - ψ^{(1)}(y + 1)` unconditionally on `ℂ`. -/
theorem harmonicNumberTwo_sub_harmonicNumberTwo (x y : ℂ) :
    harmonicNumberTwo y - harmonicNumberTwo x = polygamma 1 (x + 1) - polygamma 1 (y + 1) := by
  rw [harmonicNumberTwo_def, harmonicNumberTwo_def]; ring

/-- Totalized pole evaluation `H_{-1} = γ`. -/
theorem harmonicNumber_neg_one : harmonicNumber (-1) = Real.eulerMascheroniConstant := by
  rw [harmonicNumber_def, neg_add_cancel, digamma_zero, zero_add]

/-- Pole-avoidance sharpness witness for `Complex.harmonicNumber_add_one`: at `x = -1` (where
`x + 1 = 0`), the shift recurrence fails (`H_{-1+1} ≠ H_{-1} + 1 / (-1 + 1)`). -/
theorem harmonicNumber_neg_one_pole_avoidance :
    harmonicNumber (-1 + 1) ≠ harmonicNumber (-1) + 1 / (-1 + 1) := by
  rw [neg_add_cancel, harmonicNumber_zero, harmonicNumber_neg_one, div_zero, add_zero]
  intro h
  have h0 : (Real.eulerMascheroniConstant : ℝ) = 0 := ofReal_injective h.symm
  linarith [Real.one_half_lt_eulerMascheroniConstant]

private theorem not_differentiableAt_digamma_zero : ¬DifferentiableAt ℂ digamma 0 := by
  intro hd
  have hlim0 : Tendsto (fun n : ℕ ↦ digamma (((n : ℂ) + 1)⁻¹)) atTop (𝓝 (digamma 0)) := by
    refine hd.continuousAt.tendsto.comp ?_
    have hr : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, ofReal_inv, ofReal_add, ofReal_natCast, ofReal_one, ofReal_zero]
      using continuous_ofReal.continuousAt.tendsto.comp hr
  have hlim1 : Tendsto (fun n : ℕ ↦ digamma (((n : ℂ) + 1)⁻¹ + 1)) atTop (𝓝 (digamma 1)) := by
    have h1 : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
      have hr := congrArg Complex.re hm
      simp only [one_re, neg_re, natCast_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have ha1 : AnalyticAt ℂ digamma 1 := by
      simpa only [polygamma_zero] using analyticAt_polygamma 0 h1
    refine ha1.continuousAt.tendsto.comp ?_
    have hr : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ + 1 : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop)).add_const (1 : ℝ)
    simpa only [Function.comp_def, ofReal_add, ofReal_inv, ofReal_natCast, ofReal_one]
      using continuous_ofReal.continuousAt.tendsto.comp hr
  have hdiff : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)) atTop (𝓝 (digamma 1 - digamma 0)) := by
    refine (hlim1.sub hlim0).congr fun n ↦ ?_
    have hpos : ∀ m : ℕ, ((n : ℂ) + 1)⁻¹ ≠ -(m : ℂ) := fun m hm ↦ by
      have hr := congrArg Complex.re hm
      have hre : 0 < (((n : ℂ) + 1)⁻¹).re := by
        rw [show ((n : ℂ) + 1)⁻¹ = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
        positivity
      simp only [neg_re, natCast_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [digamma_apply_add_one _ hpos, inv_inv]; ring
  have hre : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop (𝓝 (digamma 1 - digamma 0).re) := by
    simpa only [Function.comp_def, add_re, natCast_re, one_re] using
      continuous_re.continuousAt.tendsto.comp hdiff
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop) _ hre

/-- Totalized pole evaluation `H_{-1}^{(2)} = π² / 6`. -/
theorem harmonicNumberTwo_neg_one : harmonicNumberTwo (-1) = (Real.pi : ℂ) ^ 2 / 6 := by
  rw [harmonicNumberTwo_def, neg_add_cancel, polygamma_one,
    deriv_zero_of_not_differentiableAt not_differentiableAt_digamma_zero, sub_zero]

/-- Pole-avoidance sharpness witness for `Complex.harmonicNumberTwo_add_one`: at `x = -1` (where
`x + 1 = 0`), the order-two shift recurrence fails
(`H_{-1+1}^{(2)} ≠ H_{-1}^{(2)} + 1 / (-1 + 1)^2`). -/
theorem harmonicNumberTwo_neg_one_pole_avoidance :
    harmonicNumberTwo (-1 + 1) ≠ harmonicNumberTwo (-1) + 1 / (-1 + 1) ^ 2 := by
  rw [neg_add_cancel, harmonicNumberTwo_zero, harmonicNumberTwo_neg_one, zero_pow (by decide),
    div_zero, add_zero]
  intro h
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 := div_ne_zero (pow_ne_zero 2 hpi) (by norm_num)
  exact hsq h.symm

/-! ### Analyticity, Derivatives, Origin Slope, and Series -/

/-- `Complex.harmonicNumber` is complex analytic at every `x : ℂ` with `∀ m : ℕ, x + 1 ≠ -(m : ℂ)`.
-/
@[fun_prop]
theorem analyticAt_harmonicNumber {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    AnalyticAt ℂ harmonicNumber x := by
  have hadd : AnalyticAt ℂ (fun u : ℂ ↦ u + 1) x := by fun_prop
  have hcomp : AnalyticAt ℂ (fun u : ℂ ↦ polygamma 0 (u + 1)) x :=
    (analyticAt_polygamma 0 hx).comp (f := fun u : ℂ ↦ u + 1) hadd
  have hpg : AnalyticAt ℂ (fun u : ℂ ↦ polygamma 0 (u + 1) + Real.eulerMascheroniConstant) x :=
    hcomp.fun_add analyticAt_const
  simpa only [funext harmonicNumber_def, polygamma_zero] using hpg

/-- `Complex.harmonicNumber` is complex differentiable at every `x : ℂ` with
`∀ m : ℕ, x + 1 ≠ -(m : ℂ)`. -/
@[fun_prop]
theorem differentiableAt_harmonicNumber {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    DifferentiableAt ℂ harmonicNumber x :=
  (analyticAt_harmonicNumber hx).differentiableAt

/-- Derivative of `Complex.harmonicNumber`: for `∀ m : ℕ, x + 1 ≠ -(m : ℂ)`,
`HasDerivAt harmonicNumber (polygamma 1 (x + 1)) x`. -/
theorem hasDerivAt_harmonicNumber {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    HasDerivAt harmonicNumber (polygamma 1 (x + 1)) x := by
  have hdiff : HasDerivAt (polygamma 0) (polygamma 1 (x + 1)) (x + 1) :=
    hasDerivAt_polygamma 0 hx
  have hcomp := (hdiff.comp x ((hasDerivAt_id' x).add_const (1 : ℂ))).add_const
    (Real.eulerMascheroniConstant : ℂ)
  simpa only [funext harmonicNumber_def, Function.comp_def, polygamma_zero, mul_one] using hcomp

/-- `Complex.harmonicNumberTwo` is complex analytic at every `x : ℂ` with
`∀ m : ℕ, x + 1 ≠ -(m : ℂ)`. -/
@[fun_prop]
theorem analyticAt_harmonicNumberTwo {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    AnalyticAt ℂ harmonicNumberTwo x := by
  have hadd : AnalyticAt ℂ (fun u : ℂ ↦ u + 1) x := by fun_prop
  have hcomp : AnalyticAt ℂ (fun u : ℂ ↦ polygamma 1 (u + 1)) x :=
    (analyticAt_polygamma 1 hx).comp (f := fun u : ℂ ↦ u + 1) hadd
  have hpg : AnalyticAt ℂ (fun u : ℂ ↦ (Real.pi : ℂ) ^ 2 / 6 - polygamma 1 (u + 1)) x :=
    analyticAt_const.fun_sub hcomp
  simpa only [funext harmonicNumberTwo_def] using hpg

/-- `Complex.harmonicNumberTwo` is complex differentiable at every `x : ℂ` with
`∀ m : ℕ, x + 1 ≠ -(m : ℂ)`. -/
@[fun_prop]
theorem differentiableAt_harmonicNumberTwo {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    DifferentiableAt ℂ harmonicNumberTwo x :=
  (analyticAt_harmonicNumberTwo hx).differentiableAt

/-- Derivative of `Complex.harmonicNumberTwo`: for `∀ m : ℕ, x + 1 ≠ -(m : ℂ)`,
`HasDerivAt harmonicNumberTwo (-polygamma 2 (x + 1)) x`. -/
theorem hasDerivAt_harmonicNumberTwo {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    HasDerivAt harmonicNumberTwo (-polygamma 2 (x + 1)) x := by
  have hdiff : HasDerivAt (polygamma 1) (polygamma 2 (x + 1)) (x + 1) :=
    hasDerivAt_polygamma 1 hx
  have hcomp := ((hasDerivAt_const x ((Real.pi : ℂ) ^ 2 / 6)).fun_sub
    (hdiff.comp x ((hasDerivAt_id' x).add_const (1 : ℂ))))
  simpa only [funext harmonicNumberTwo_def, Function.comp_def, mul_one, zero_sub] using hcomp

/-- Punctured origin limit `H_b / b → π² / 6` as `b → 0` (`b ≠ 0`), deduced directly from
`hasDerivAt_harmonicNumber` at `0`. -/
theorem tendsto_harmonicNumber_div_self :
    Tendsto (fun b : ℂ ↦ harmonicNumber b / b) (𝓝[≠] 0) (𝓝 ((Real.pi : ℂ) ^ 2 / 6)) := by
  have h0 : ∀ m : ℕ, (0 : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have hr := congrArg Complex.re hm
    simp only [zero_add, one_re, neg_re, natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd := (hasDerivAt_harmonicNumber h0).tendsto_slope_zero
  rw [zero_add, polygamma_one_one] at hd
  refine hd.congr fun b ↦ ?_
  rw [zero_add, harmonicNumber_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]

/-- For every `x : ℂ`, the Gauss partial-fraction series
`∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / (x + k + 1))` is summable. -/
theorem summable_harmonicNumber_series (x : ℂ) :
    Summable fun k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / (x + k + 1) := by
  simpa only [add_right_comm x (1 : ℂ) _] using summable_gaussSeries (x + 1)

/-- `HasSum` version of the Gauss partial-fraction expansion of `Complex.harmonicNumber`. -/
theorem hasSum_harmonicNumber {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / (x + k + 1)) (harmonicNumber x) := by
  have hsum := (summable_harmonicNumber_series x).hasSum
  have heq := digamma_eq_gaussSeries hx
  rw [harmonicNumber_def, heq, neg_add_cancel_comm]
  simpa only [add_right_comm x (1 : ℂ) _] using hsum

/-- **Gauss partial-fraction series for `Complex.harmonicNumber`**: for every `x : ℂ` with
`∀ m : ℕ, x + 1 ≠ -(m : ℂ)`, `H_x = ∑' k : ℕ, (1 / (k + 1) - 1 / (x + k + 1))`. -/
theorem harmonicNumber_eq_tsum {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    harmonicNumber x = ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / (x + k + 1)) :=
  (hasSum_harmonicNumber hx).tsum_eq.symm

private theorem hasSum_zeta_two_complex :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) ^ 2) ((Real.pi : ℂ) ^ 2 / 6) := by
  have hreal : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), div_zero,
      sub_zero, Nat.cast_add, Nat.cast_one] at hz
    exact hz
  have hc := hreal.map Complex.ofRealHom Complex.continuous_ofReal
  simpa only [Function.comp_def, Complex.ofRealHom_eq_coe, ofReal_div, ofReal_one, ofReal_pow,
    ofReal_add, ofReal_natCast, ofReal_ofNat] using hc

/-- For every `x : ℂ`, the paired order-two partial-fraction series
`∑' k : ℕ, (1 / ((k : ℂ) + 1)^2 - 1 / (x + k + 1)^2)` is summable. -/
theorem summable_harmonicNumberTwo_series (x : ℂ) :
    Summable fun k : ℕ ↦ 1 / ((k : ℂ) + 1) ^ 2 - 1 / (x + k + 1) ^ 2 := by
  have hp : Summable fun k : ℕ ↦ 1 / (x + k + 1) ^ 2 :=
    .of_norm <| (summable_norm_polygamma_series (le_refl 1) (x + 1)).congr fun k ↦ by
      simp [add_comm (k : ℂ) (x + 1), add_right_comm x (1 : ℂ) (k : ℂ), div_eq_mul_inv]
  exact hasSum_zeta_two_complex.summable.sub hp

/-- `HasSum` version of the paired order-two partial-fraction expansion of
`Complex.harmonicNumberTwo`. -/
theorem hasSum_harmonicNumberTwo {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) ^ 2 - 1 / (x + k + 1) ^ 2) (harmonicNumberTwo x) := by
  have hp : HasSum (fun k : ℕ ↦ 1 / (x + k + 1) ^ 2) (polygamma 1 (x + 1)) := by
    refine (hasSum_polygamma (le_refl 1) hx).congr_fun fun k ↦ ?_
    simp [add_comm (k : ℂ) (x + 1), add_right_comm x (1 : ℂ) (k : ℂ), div_eq_mul_inv]
  rw [harmonicNumberTwo_def]
  exact hasSum_zeta_two_complex.sub hp

/-- **Paired Hurwitz series for `Complex.harmonicNumberTwo`**: for every `x : ℂ` with
`∀ m : ℕ, x + 1 ≠ -(m : ℂ)`, `H_x^{(2)} = ∑' k : ℕ, (1 / (k + 1)^2 - 1 / (x + k + 1)^2)`. -/
theorem harmonicNumberTwo_eq_tsum {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ)) :
    harmonicNumberTwo x = ∑' k : ℕ, (1 / ((k : ℂ) + 1) ^ 2 - 1 / (x + k + 1) ^ 2) :=
  (hasSum_harmonicNumberTwo hx).tsum_eq.symm

/-! ### Half-Integer Evaluations and Odd Harmonic Numbers -/

private theorem nat_add_half_ne_neg_nat (n : ℕ) : ∀ m : ℕ, ((n : ℂ) + 1 / 2) ≠ -(m : ℂ) := by
  intro m hm
  have hr := congrArg Complex.re hm
  simp only [add_re, natCast_re, one_div, inv_re, re_ofNat, normSq_ofNat, neg_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

/-- Half-integer evaluation `H_{-1/2} = -2 * Complex.log 2`. -/
theorem harmonicNumber_neg_one_half : harmonicNumber (-1 / 2) = -2 * Complex.log 2 := by
  rw [harmonicNumber_def, show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, digamma_one_half]
  ring

/-- Half-integer evaluation `H_{1/2} = 2 - 2 * Complex.log 2`. -/
theorem harmonicNumber_one_half : harmonicNumber (1 / 2) = 2 - 2 * Complex.log 2 := by
  have h0 : ∀ m : ℕ, (-1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
    simpa only [show (-1 / 2 : ℂ) + 1 = ((0 : ℕ) : ℂ) + 1 / 2 by norm_num]
      using nat_add_half_ne_neg_nat 0
  have hs := harmonicNumber_add_one h0
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, harmonicNumber_neg_one_half] at hs
  rw [hs]
  ring

/-- Half-integer evaluation `H_{-3/2} = 2 - 2 * Complex.log 2`. -/
theorem harmonicNumber_neg_three_halves : harmonicNumber (-3 / 2) = 2 - 2 * Complex.log 2 := by
  have h0 : ∀ m : ℕ, (-1 / 2 : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hr := congrArg Complex.re hm
    have h2 : (-1 / 2 : ℂ).re = -1 / 2 := by norm_num
    simp only [h2, neg_re, natCast_re] at hr
    have hm_int : (1 : ℝ) = 2 * (m : ℝ) := by linarith
    have hm_nat : 1 = 2 * m := by exact_mod_cast hm_int
    omega
  have hs := harmonicNumber_sub_one h0
  rw [show (-1 / 2 : ℂ) - 1 = -3 / 2 by ring, harmonicNumber_neg_one_half] at hs
  linear_combination -hs

/-- Half-integer evaluation `H_{n - 1/2} = 2 * O_n - 2 * Complex.log 2` for `n : ℕ`, where
`O_n = Harmonic.oddHarmonic n 1 = ∑ k ∈ Icc 1 n, 1 / (2k - 1)`. -/
theorem harmonicNumber_nat_sub_half (n : ℕ) :
    harmonicNumber ((n : ℂ) - 1 / 2) = 2 * (Harmonic.oddHarmonic n 1 : ℂ) - 2 * Complex.log 2 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, Harmonic.oddHarmonic_zero_left, ofReal_zero, mul_zero]
    rw [show -(1 / 2 : ℂ) = -1 / 2 by ring, harmonicNumber_neg_one_half]
    ring
  | succ n ih =>
    have hn1 : ∀ m : ℕ, ((n : ℂ) - 1 / 2) + 1 ≠ -(m : ℂ) := by
      simpa only [show ((n : ℂ) - 1 / 2) + 1 = (n : ℂ) + 1 / 2 by ring]
        using nat_add_half_ne_neg_nat n
    have h2n : (2 * (n : ℂ) + 1) ≠ 0 := by
      simpa only [show 2 * (n : ℂ) + 1 = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring]
        using Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * n))
    rw [show ((n + 1 : ℕ) : ℂ) - 1 / 2 = ((n : ℂ) - 1 / 2) + 1 by push_cast; ring,
      harmonicNumber_add_one hn1, ih, Harmonic.oddHarmonic_succ, Real.rpow_neg_one]
    push_cast
    rw [show ((n : ℂ) - 1 / 2) + 1 = (2 * (n : ℂ) + 1) / 2 by ring]
    field_simp [h2n]
    ring

/-- Half-integer evaluation `H_{n + 1/2} = 2 * O_{n+1} - 2 * Complex.log 2` for `n : ℕ`. -/
theorem harmonicNumber_nat_add_half (n : ℕ) :
    harmonicNumber ((n : ℂ) + 1 / 2) =
      2 * (Harmonic.oddHarmonic (n + 1) 1 : ℂ) - 2 * Complex.log 2 := by
  simpa only [Nat.cast_add, Nat.cast_one, show (n : ℂ) + 1 - 1 / 2 = (n : ℂ) + 1 / 2 by ring]
    using harmonicNumber_nat_sub_half (n + 1)

/-- Half-integer difference `H_{n - 1/2} - H_{-1/2} = 2 * Harmonic.oddHarmonic n 1`. -/
theorem harmonicNumber_nat_sub_half_sub_neg_one_half (n : ℕ) :
    harmonicNumber ((n : ℂ) - 1 / 2) - harmonicNumber (-1 / 2) =
      2 * (Harmonic.oddHarmonic n 1 : ℂ) := by
  rw [harmonicNumber_nat_sub_half, harmonicNumber_neg_one_half]; ring

/-- Half-integer difference `H_{n - 1/2} - H_{1/2} = 2 * (Harmonic.oddHarmonic n 1 - 1)`. -/
theorem harmonicNumber_nat_sub_half_sub_one_half (n : ℕ) :
    harmonicNumber ((n : ℂ) - 1 / 2) - harmonicNumber (1 / 2) =
      2 * ((Harmonic.oddHarmonic n 1 : ℂ) - 1) := by
  rw [harmonicNumber_nat_sub_half, harmonicNumber_one_half]; ring

/-- Half-integer difference `H_{n + 1/2} - H_{-1/2} = 2 * Harmonic.oddHarmonic (n + 1) 1`. -/
theorem harmonicNumber_nat_add_half_sub_neg_one_half (n : ℕ) :
    harmonicNumber ((n : ℂ) + 1 / 2) - harmonicNumber (-1 / 2) =
      2 * (Harmonic.oddHarmonic (n + 1) 1 : ℂ) := by
  rw [harmonicNumber_nat_add_half, harmonicNumber_neg_one_half]; ring

/-- Half-integer difference `H_{n + 1/2} - H_{1/2} = 2 * (Harmonic.oddHarmonic (n + 1) 1 - 1)`. -/
theorem harmonicNumber_nat_add_half_sub_one_half (n : ℕ) :
    harmonicNumber ((n : ℂ) + 1 / 2) - harmonicNumber (1 / 2) =
      2 * ((Harmonic.oddHarmonic (n + 1) 1 : ℂ) - 1) := by
  rw [harmonicNumber_nat_add_half, harmonicNumber_one_half]; ring

/-- Half-integer difference `H_{n + 1/2} - H_{n - 1/2} = 2 / (2n + 1)`. -/
theorem harmonicNumber_nat_add_half_sub_nat_sub_half (n : ℕ) :
    harmonicNumber ((n : ℂ) + 1 / 2) - harmonicNumber ((n : ℂ) - 1 / 2) =
      2 / (2 * (n : ℂ) + 1) := by
  rw [harmonicNumber_nat_add_half, harmonicNumber_nat_sub_half, Harmonic.oddHarmonic_succ,
    Real.rpow_neg_one]
  push_cast
  ring

/-- Half-integer difference `H_{n - 1/2} - H_{-3/2} = 2 * (Harmonic.oddHarmonic n 1 - 1)`. -/
theorem harmonicNumber_nat_sub_half_sub_neg_three_halves (n : ℕ) :
    harmonicNumber ((n : ℂ) - 1 / 2) - harmonicNumber (-3 / 2) =
      2 * ((Harmonic.oddHarmonic n 1 : ℂ) - 1) := by
  rw [harmonicNumber_nat_sub_half, harmonicNumber_neg_three_halves]; ring

/-- Half-integer difference `H_{n + 1/2} - H_{-3/2} = 2 * (Harmonic.oddHarmonic (n + 1) 1 - 1)`. -/
theorem harmonicNumber_nat_add_half_sub_neg_three_halves (n : ℕ) :
    harmonicNumber ((n : ℂ) + 1 / 2) - harmonicNumber (-3 / 2) =
      2 * ((Harmonic.oddHarmonic (n + 1) 1 : ℂ) - 1) := by
  rw [harmonicNumber_nat_add_half, harmonicNumber_neg_three_halves]; ring

/-- Second-order half-integer evaluation `H_{-1/2}^{(2)} = -π² / 3`. -/
theorem harmonicNumberTwo_neg_one_half :
    harmonicNumberTwo (-1 / 2) = -((Real.pi : ℂ) ^ 2 / 3) := by
  rw [harmonicNumberTwo_def, show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, polygamma_one_one_half]
  ring

/-- Second-order half-integer evaluation `H_{1/2}^{(2)} = -π² / 3 + 4`. -/
theorem harmonicNumberTwo_one_half :
    harmonicNumberTwo (1 / 2) = -((Real.pi : ℂ) ^ 2 / 3) + 4 := by
  have h0 : ∀ m : ℕ, (-1 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
    simpa only [show (-1 / 2 : ℂ) + 1 = ((0 : ℕ) : ℂ) + 1 / 2 by norm_num]
      using nat_add_half_ne_neg_nat 0
  have hs := harmonicNumberTwo_add_one h0
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, harmonicNumberTwo_neg_one_half] at hs
  rw [hs]
  norm_num

/-- Second-order half-integer evaluation `H_{n - 1/2}^{(2)} = -π² / 3 + 4 * O_n^{(2)}` for
`n : ℕ`, where `O_n^{(2)} = Harmonic.oddHarmonic n 2`. -/
theorem harmonicNumberTwo_nat_sub_half (n : ℕ) :
    harmonicNumberTwo ((n : ℂ) - 1 / 2) =
      -((Real.pi : ℂ) ^ 2 / 3) + 4 * (Harmonic.oddHarmonic n 2 : ℂ) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, Harmonic.oddHarmonic_zero_left, ofReal_zero, mul_zero,
      add_zero]
    rw [show -(1 / 2 : ℂ) = -1 / 2 by ring, harmonicNumberTwo_neg_one_half]
  | succ n ih =>
    have hn1 : ∀ m : ℕ, ((n : ℂ) - 1 / 2) + 1 ≠ -(m : ℂ) := by
      simpa only [show ((n : ℂ) - 1 / 2) + 1 = (n : ℂ) + 1 / 2 by ring]
        using nat_add_half_ne_neg_nat n
    rw [show ((n + 1 : ℕ) : ℂ) - 1 / 2 = ((n : ℂ) - 1 / 2) + 1 by push_cast; ring,
      harmonicNumberTwo_add_one hn1, ih, Harmonic.oddHarmonic_succ,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    push_cast
    rw [show ((n : ℂ) - 1 / 2) + 1 = (2 * (n : ℂ) + 1) / 2 by ring]
    field_simp
    ring

/-- Second-order half-integer evaluation `H_{n + 1/2}^{(2)} = -π² / 3 + 4 * O_{n+1}^{(2)}` for
`n : ℕ`. -/
theorem harmonicNumberTwo_nat_add_half (n : ℕ) :
    harmonicNumberTwo ((n : ℂ) + 1 / 2) =
      -((Real.pi : ℂ) ^ 2 / 3) + 4 * (Harmonic.oddHarmonic (n + 1) 2 : ℂ) := by
  simpa only [Nat.cast_add, Nat.cast_one, show (n : ℂ) + 1 - 1 / 2 = (n : ℂ) + 1 / 2 by ring]
    using harmonicNumberTwo_nat_sub_half (n + 1)

end Complex

namespace Harmonic

/-- Even-index dyadic parity identity for classical harmonic numbers:
`H_{2n} = H_n / 2 + oddHarmonic n 1`. -/
theorem harmonic_two_mul (n : ℕ) :
    (harmonic (2 * n) : ℝ) = (harmonic n : ℝ) / 2 + oddHarmonic n 1 := by
  have h := genHarmonic_two_mul n 1
  rw [genHarmonic_one, genHarmonic_one, Real.rpow_neg_one] at h
  linarith

/-- Odd-index dyadic parity identity for classical harmonic numbers (`1 ≤ n`):
`H_{2n - 1} = H_{n - 1} / 2 + oddHarmonic n 1`. -/
theorem harmonic_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (harmonic (2 * n - 1) : ℝ) = (harmonic (n - 1) : ℝ) / 2 + oddHarmonic n 1 := by
  have h := genHarmonic_two_mul_sub_one hn 1
  rw [genHarmonic_one, genHarmonic_one, Real.rpow_neg_one] at h
  linarith

end Harmonic
