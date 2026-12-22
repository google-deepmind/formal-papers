/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Binary Logarithmic Mean, Partial Derivatives, and Entropy-Weighted Absorption Bounds

This module develops the real-analytic theory of the binary **logarithmic mean**
`θ(a, b) = (a - b) / (log a - log b)` (extended continuously by `θ(a, a) = a` on `(0, ∞)` and by
`0` outside `(0, ∞) × (0, ∞)`), its first partial derivatives `θ₁(a, b)` and `θ₂(a, b)`, the
entropy weight `ζ(x) = x (1 - log x)`, and the ratio-free derivative balance and uniform
absorption estimates used in discrete Wasserstein--Fisher entropy-Hessian analysis.

## Main declarations

* `Real.logarithmicMean`, `Real.logarithmicMeanDeriv₁`, `Real.logarithmicMeanDeriv₂`,
  `Real.entropyWeight`, `Real.logarithmicMean_mul_sub_log`: canonical definitions on `ℝ` with
  explicit domain guards against Mathlib totalized defaults (`log 0 = 0`, `log (-x) = log x`),
  together with `_def`, `@[simp, grind =]`, and quotient identity APIs.
* `Real.logarithmicMean_eq_integral`, `Real.min_le_logarithmicMean`,
  `Real.logarithmicMean_le_max`, `Real.sqrt_mul_le_logarithmicMean`,
  `Real.logarithmicMean_le_add_div_two`, `Real.logarithmicMean_mono`: integral representation
  `∫ t in 0..1, a ^ t * b ^ (1 - t)`, geometric--logarithmic--arithmetic mean sandwich, and
  joint monotonicity on `[0, ∞) × [0, ∞)`.
* `Real.logarithmicMeanDeriv₁_eq_integral`, `Real.logarithmicMeanDeriv₂_eq_integral`,
  `Real.contDiffOn_logarithmicMean`, `Real.continuousOn_logarithmicMean`,
  `Real.continuousOn_logarithmicMeanDeriv₁`, `Real.continuousOn_logarithmicMeanDeriv₂`,
  `Real.hasFDerivAt_logarithmicMean`, `Real.hasDerivAt_logarithmicMean_left`,
  `Real.hasDerivAt_logarithmicMean_right`: integral representations of the partial derivatives,
  `C^∞` smoothness on `(0, ∞) × (0, ∞)`, joint continuity of `θ`, `θ₁`, and `θ₂`, and full
  Fréchet and partial differentiability across the diagonal `a = b`.
* `Real.logarithmicMean_euler`, `Real.logarithmicMean_le_deriv_linear`,
  `Real.logarithmicMean_le_linearization`, `Real.concaveOn_logarithmicMean`,
  `Real.logarithmicMeanDeriv_sub_mul_log`, `Real.logarithmicMeanDeriv_log_identity`: Euler's
  degree-one homogeneity identity, tangent linearization bounds and joint concavity on
  `[0, ∞) × [0, ∞)`, and the logarithmic directional derivative identity.
* `Real.logarithmicMean_mul_neg_log_add_le`, `Real.logMeanBalanceBound`,
  `Real.logarithmicMeanDeriv_balance`, `Real.logMeanAbsorptionFactor`,
  `Real.entropyWeight_div_logarithmicMeanDeriv_le`, `Real.tendsto_logMeanAbsorption_zero`,
  `Real.logarithmicMeanDeriv₂_ge_div_sq`, `Real.logarithmicMeanDeriv₂_ge_of_small`:
  entropy-weighted edge-log control, ratio-free derivative balance `θ₁(a, b) + c θ₂(a, b) ≥ δ(c)`,
  uniform absorption `ζ(b) / (θ₁(a, b) + a θ₂(a, b)) → 0` as `a ↓ 0` uniformly in `b ∈ (0, 1]`,
  and the small-endpoint derivative lower bound.
* Concrete witnesses: exact evaluations at `(1, 1)`, `(1, e)`, and `(1, e²)`, strict
  geometric--logarithmic--arithmetic separation, derivative asymmetry at `(1, e)`, active
  witnesses for the balance and absorption bounds, sign-change witness for `entropyWeight`, and a
  zero-boundary witness showing the necessity of the positivity guard.

## References

* Ge Yan, Sharanjeet Kaur, Jeffery W. Banks, Jason E. Hicken, *Entropy-stable discontinuous
  Galerkin difference methods for hyperbolic conservation laws*, arXiv:2103.03826 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### 1. Core Definitions and Basic Algebraic API -/

section Defs

/-- The binary **logarithmic mean** of `a` and `b`, defined on `(0, ∞) × (0, ∞)` by
`(a - b) / (log a - log b)` for `a ≠ b` and `a` for `a = b`, and extended by `0` whenever
`a ≤ 0` or `b ≤ 0`. -/
noncomputable def logarithmicMean (a b : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then
    if a = b then a else (a - b) / (log a - log b)
  else 0

/-- Definitional expansion of `Real.logarithmicMean`. -/
theorem logarithmicMean_def (a b : ℝ) :
    logarithmicMean a b =
      if 0 < a ∧ 0 < b then
        if a = b then a else (a - b) / (log a - log b)
      else 0 := rfl

/-- On the diagonal `a ≥ 0`, `Real.logarithmicMean a a = a`. -/
@[simp, grind =] theorem logarithmicMean_self {a : ℝ} (ha : 0 ≤ a) :
    logarithmicMean a a = a := by
  rw [logarithmicMean_def]
  rcases eq_or_lt_of_le ha with rfl | hpos <;> simp [*]

/-- Outside the positive quadrant on the left, `Real.logarithmicMean a b = 0`. -/
@[simp, grind =] theorem logarithmicMean_of_nonpos_left {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    logarithmicMean a b = 0 := by simp [logarithmicMean_def, not_lt.mpr ha]

/-- Outside the positive quadrant on the right, `Real.logarithmicMean a b = 0`. -/
@[simp, grind =] theorem logarithmicMean_of_nonpos_right (a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    logarithmicMean a b = 0 := by simp [logarithmicMean_def, not_lt.mpr hb]

/-- Off-diagonal formula for `Real.logarithmicMean` on `(0, ∞) × (0, ∞)`. -/
theorem logarithmicMean_of_pos_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    logarithmicMean a b = (a - b) / (log a - log b) := by simp [logarithmicMean_def, ha, hb, hab]

/-- `Real.logarithmicMean` is symmetric in its two arguments on all of `ℝ × ℝ`. -/
theorem logarithmicMean_comm (a b : ℝ) : logarithmicMean a b = logarithmicMean b a := by
  rw [logarithmicMean_def, logarithmicMean_def]
  by_cases h : 0 < a ∧ 0 < b
  · simp only [h]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, Ne.symm hab, ↓reduceIte]
      rw [← neg_sub b a, ← neg_sub (log b) (log a), neg_div_neg_eq]
  · have h' : ¬(0 < b ∧ 0 < a) := fun p ↦ h ⟨p.2, p.1⟩
    simp [h, h']

/-- `Real.logarithmicMean` is nonnegative everywhere on `ℝ × ℝ`. -/
theorem logarithmicMean_nonneg (a b : ℝ) : 0 ≤ logarithmicMean a b := by
  rw [logarithmicMean_def]
  split_ifs with h hab
  · exact h.1.le
  · rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr (log_lt_log h.1 hlt).le)
    · exact div_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr (log_lt_log h.2 hlt).le)
  · exact le_rfl

/-- `Real.logarithmicMean a b` is strictly positive whenever `a > 0` and `b > 0`. -/
theorem logarithmicMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < logarithmicMean a b := by
  rw [logarithmicMean_def]
  simp only [ha, hb, and_self, ↓reduceIte]
  split_ifs with hab
  · exact ha
  · rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (log_lt_log ha hlt))
    · exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr (log_lt_log hb hlt))

/-- Positive homogeneity of degree `1` for `Real.logarithmicMean`. -/
theorem logarithmicMean_smul {c a b : ℝ} (hc : 0 ≤ c) :
    logarithmicMean (c * a) (c * b) = c * logarithmicMean a b := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · by_cases hab : a = b
      · subst hab; simp [ha.le, (mul_pos hcpos ha).le]
      · have hcab : c * a ≠ c * b := fun h ↦ hab (mul_left_cancel₀ hcpos.ne' h)
        rw [logarithmicMean_of_pos_ne (mul_pos hcpos ha) (mul_pos hcpos hb) hcab,
          logarithmicMean_of_pos_ne ha hb hab, log_mul hcpos.ne' ha.ne', log_mul hcpos.ne' hb.ne']
        ring
    · have hb' : b ≤ 0 := not_lt.mp hb
      rw [logarithmicMean_of_nonpos_right _ (mul_nonpos_of_nonneg_of_nonpos hcpos.le hb'),
        logarithmicMean_of_nonpos_right _ hb', mul_zero]
  · have ha' : a ≤ 0 := not_lt.mp ha
    rw [logarithmicMean_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hcpos.le ha'),
      logarithmicMean_of_nonpos_left ha', mul_zero]

/-- Quotient identity for `Real.logarithmicMean`:
`θ(a, b) * (log a - log b) = a - b` for all `a, b > 0`. -/
theorem logarithmicMean_mul_sub_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logarithmicMean a b * (log a - log b) = a - b := by
  by_cases hab : a = b
  · subst hab; simp
  · have hlog : log a - log b ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (log_injOn_pos ha hb h)
    rw [logarithmicMean_of_pos_ne ha hb hab, div_mul_cancel₀ _ hlog]

/-- The first partial derivative `θ₁(a, b) = ∂_a θ(a, b)` of the logarithmic mean on
`(0, ∞) × (0, ∞)`, equal to `1 / 2` on the diagonal `a = b`, `(log (a / b) - 1 + b / a) /
(log a - log b) ^ 2` off the diagonal, and `0` outside `(0, ∞) × (0, ∞)`. -/
noncomputable def logarithmicMeanDeriv₁ (a b : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then
    if a = b then 1 / 2 else (log (a / b) - 1 + b / a) / (log a - log b) ^ 2
  else 0

/-- The second partial derivative `θ₂(a, b) = ∂_b θ(a, b) = θ₁(b, a)` of the logarithmic
mean. -/
noncomputable def logarithmicMeanDeriv₂ (a b : ℝ) : ℝ := logarithmicMeanDeriv₁ b a

/-- Definitional expansion of `Real.logarithmicMeanDeriv₁`. -/
theorem logarithmicMeanDeriv₁_def (a b : ℝ) :
    logarithmicMeanDeriv₁ a b =
      if 0 < a ∧ 0 < b then
        if a = b then 1 / 2 else (log (a / b) - 1 + b / a) / (log a - log b) ^ 2
      else 0 := by
  unfold logarithmicMeanDeriv₁
  rfl

/-- Definitional expansion of `Real.logarithmicMeanDeriv₂` as `logarithmicMeanDeriv₁ b a`. -/
@[simp, grind =] theorem logarithmicMeanDeriv₂_def (a b : ℝ) :
    logarithmicMeanDeriv₂ a b = logarithmicMeanDeriv₁ b a := rfl

/-- On the positive diagonal `a > 0`, `Real.logarithmicMeanDeriv₁ a a = 1 / 2`. -/
@[simp, grind =] theorem logarithmicMeanDeriv₁_self {a : ℝ} (ha : 0 < a) :
    logarithmicMeanDeriv₁ a a = 1 / 2 := by simp [logarithmicMeanDeriv₁_def, ha]

/-- On the positive diagonal `a > 0`, `Real.logarithmicMeanDeriv₂ a a = 1 / 2`. -/
@[grind =] theorem logarithmicMeanDeriv₂_self {a : ℝ} (ha : 0 < a) :
    logarithmicMeanDeriv₂ a a = 1 / 2 := by simp [logarithmicMeanDeriv₁_self ha]

/-- Outside the positive quadrant on the left, `Real.logarithmicMeanDeriv₁ a b = 0`. -/
@[simp, grind =] theorem logarithmicMeanDeriv₁_of_nonpos_left {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    logarithmicMeanDeriv₁ a b = 0 := by simp [logarithmicMeanDeriv₁_def, not_lt.mpr ha]

/-- Outside the positive quadrant on the right, `Real.logarithmicMeanDeriv₁ a b = 0`. -/
@[simp, grind =] theorem logarithmicMeanDeriv₁_of_nonpos_right (a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    logarithmicMeanDeriv₁ a b = 0 := by simp [logarithmicMeanDeriv₁_def, not_lt.mpr hb]

/-- Outside the positive quadrant on the left, `Real.logarithmicMeanDeriv₂ a b = 0`. -/
@[grind =] theorem logarithmicMeanDeriv₂_of_nonpos_left {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    logarithmicMeanDeriv₂ a b = 0 := by simp [logarithmicMeanDeriv₁_of_nonpos_right b ha]

/-- Outside the positive quadrant on the right, `Real.logarithmicMeanDeriv₂ a b = 0`. -/
@[grind =] theorem logarithmicMeanDeriv₂_of_nonpos_right (a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    logarithmicMeanDeriv₂ a b = 0 := by simp [logarithmicMeanDeriv₁_of_nonpos_left hb a]

/-- Off-diagonal formula for `Real.logarithmicMeanDeriv₁` on `(0, ∞) × (0, ∞)`. -/
theorem logarithmicMeanDeriv₁_of_pos_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    logarithmicMeanDeriv₁ a b = (log (a / b) - 1 + b / a) / (log a - log b) ^ 2 := by
  rw [logarithmicMeanDeriv₁_def]
  simp [ha, hb, hab]

/-- Off-diagonal formula for `Real.logarithmicMeanDeriv₂` on `(0, ∞) × (0, ∞)`. -/
theorem logarithmicMeanDeriv₂_of_pos_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    logarithmicMeanDeriv₂ a b = (a / b - 1 - log (a / b)) / (log a - log b) ^ 2 := by
  rw [logarithmicMeanDeriv₂_def, logarithmicMeanDeriv₁_of_pos_ne hb ha (Ne.symm hab),
    log_div hb.ne' ha.ne', log_div ha.ne' hb.ne']
  ring

/-- Positive homogeneity of degree `0` for `Real.logarithmicMeanDeriv₁`. -/
theorem logarithmicMeanDeriv₁_smul {c a b : ℝ} (hc : 0 < c) :
    logarithmicMeanDeriv₁ (c * a) (c * b) = logarithmicMeanDeriv₁ a b := by
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · by_cases hab : a = b
      · subst hab; simp [ha, mul_pos hc ha]
      · have hcab : c * a ≠ c * b := fun h ↦ hab (mul_left_cancel₀ hc.ne' h)
        rw [logarithmicMeanDeriv₁_of_pos_ne (mul_pos hc ha) (mul_pos hc hb) hcab,
          logarithmicMeanDeriv₁_of_pos_ne ha hb hab, mul_div_mul_left _ _ hc.ne',
          mul_div_mul_left _ _ hc.ne', log_mul hc.ne' ha.ne', log_mul hc.ne' hb.ne']
        ring_nf
    · have hb' : b ≤ 0 := not_lt.mp hb
      rw [logarithmicMeanDeriv₁_of_nonpos_right _ (mul_nonpos_of_nonneg_of_nonpos hc.le hb'),
        logarithmicMeanDeriv₁_of_nonpos_right _ hb']
  · have ha' : a ≤ 0 := not_lt.mp ha
    rw [logarithmicMeanDeriv₁_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hc.le ha'),
      logarithmicMeanDeriv₁_of_nonpos_left ha']

/-- Positive homogeneity of degree `0` for `Real.logarithmicMeanDeriv₂`. -/
theorem logarithmicMeanDeriv₂_smul {c a b : ℝ} (hc : 0 < c) :
    logarithmicMeanDeriv₂ (c * a) (c * b) = logarithmicMeanDeriv₂ a b :=
  logarithmicMeanDeriv₁_smul hc

/-- The **entropy weight** `ζ(x) = x (1 - log x)` for `x ≥ 0`, extended by `0` for `x < 0`. -/
noncomputable def entropyWeight (x : ℝ) : ℝ := if 0 ≤ x then x * (1 - log x) else 0

/-- Definitional expansion of `Real.entropyWeight`. -/
theorem entropyWeight_def (x : ℝ) :
    entropyWeight x = if 0 ≤ x then x * (1 - log x) else 0 := rfl

/-- `Real.entropyWeight 0 = 0`. -/
@[grind =] theorem entropyWeight_zero : entropyWeight 0 = 0 := by simp [entropyWeight_def]

/-- `Real.entropyWeight 1 = 1`. -/
@[simp, grind =] theorem entropyWeight_one : entropyWeight 1 = 1 := by simp [entropyWeight_def]

/-- Outside `[0, ∞)`, `Real.entropyWeight x = 0`. -/
@[simp, grind =] theorem entropyWeight_of_nonpos {x : ℝ} (hx : x ≤ 0) : entropyWeight x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hneg
  · exact entropyWeight_zero
  · simp [entropyWeight_def, not_le.mpr hneg]

/-- Formula for `Real.entropyWeight` on `[0, ∞)`. -/
theorem entropyWeight_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    entropyWeight x = x * (1 - log x) := by simp [entropyWeight_def, hx]

/-- Relation `ζ(x) = x + negMulLog x` on `[0, ∞)`. -/
theorem entropyWeight_eq_add_negMulLog {x : ℝ} (hx : 0 ≤ x) :
    entropyWeight x = x + negMulLog x := by rw [entropyWeight_of_nonneg hx, negMulLog_def]; ring

/-- Nonnegativity of `Real.entropyWeight` for all `x ≤ exp 1`. -/
theorem entropyWeight_nonneg {x : ℝ} (hx : x ≤ exp 1) : 0 ≤ entropyWeight x := by
  by_cases h0 : 0 ≤ x
  · rw [entropyWeight_of_nonneg h0]
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · simp
    · exact mul_nonneg h0 (sub_nonneg.mpr ((log_le_iff_le_exp hpos).mpr hx))
  · rw [entropyWeight_of_nonpos (le_of_not_ge h0)]

/-- Global upper bound `Real.entropyWeight x ≤ 1` for all `x : ℝ`. -/
theorem entropyWeight_le_one (x : ℝ) : entropyWeight x ≤ 1 := by
  by_cases h0 : 0 ≤ x
  · rw [entropyWeight_eq_add_negMulLog h0]; linarith [negMulLog_le_one_sub_self h0]
  · rw [entropyWeight_of_nonpos (le_of_not_ge h0)]; norm_num

/-- On `[0, 1]`, `x ≤ Real.entropyWeight x`. -/
theorem self_le_entropyWeight {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ entropyWeight x := by
  rw [entropyWeight_eq_add_negMulLog hx]; linarith [negMulLog_nonneg hx hx1]

/-- Global continuity of `Real.entropyWeight` on `ℝ`. -/
theorem continuous_entropyWeight : Continuous entropyWeight := by
  have hfun : entropyWeight = fun x ↦ max x 0 - max x 0 * log (max x 0) := by
    ext x
    by_cases hx : 0 ≤ x
    · simp [entropyWeight_of_nonneg hx, max_eq_left hx]; ring
    · simp [entropyWeight_of_nonpos (le_of_not_ge hx), max_eq_right (le_of_not_ge hx)]
  rw [hfun]
  have hmax : Continuous fun x : ℝ ↦ max x 0 := continuous_id.max continuous_const
  exact hmax.sub (continuous_mul_log.comp hmax)

end Defs

/-! ### 2. Integral Representations and Mean Inequalities -/

section MeanInequalities

private lemma integral_id_mul_const_eq (α c : ℝ) :
    ∫ t in α..1, t * c = ((1 - α ^ 2) / 2) * c := by
  rw [intervalIntegral.integral_mul_const, integral_id]; ring

private lemma integral_rpow_pair_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, a ^ t * b ^ (1 - t) = logarithmicMean a b := by
  by_cases hab : a = b
  · subst hab; rw [logarithmicMean_self ha.le]
    have hconst : (fun t : ℝ ↦ a ^ t * a ^ (1 - t)) = fun _ ↦ a := by
      ext t; rw [← rpow_add ha, add_sub_cancel, rpow_one]
    simp [hconst]
  · rw [logarithmicMean_of_pos_ne ha hb hab]
    have hlog_ne : log (a / b) ≠ 0 := by
      rw [log_div ha.ne' hb.ne', sub_ne_zero]; exact fun h ↦ hab (log_injOn_pos ha hb h)
    have hrew : (fun t : ℝ ↦ a ^ t * b ^ (1 - t)) = fun t : ℝ ↦ b * exp (t * log (a / b)) := by
      ext t
      rw [rpow_def_of_pos ha, rpow_def_of_pos hb, log_div ha.ne' hb.ne', ← exp_add,
        show log a * t + log b * (1 - t) = log b + t * (log a - log b) by ring, exp_add, exp_log hb]
    rw [hrew]
    have hderiv : ∀ t ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun s : ℝ ↦ (b / log (a / b)) * exp (s * log (a / b)))
          (b * exp (t * log (a / b))) t := fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s * log (a / b)) (log (a / b)) t := by
        simpa using (hasDerivAt_id t).mul_const (log (a / b))
      refine (((hasDerivAt_exp (t * log (a / b))).comp t hd).const_mul
        (b / log (a / b))).congr_deriv ?_
      field_simp [hlog_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ b * exp (t * log (a / b))).intervalIntegrable 0 1)]
    simp only [zero_mul, exp_zero, mul_one, one_mul]
    rw [exp_log (div_pos ha hb), log_div ha.ne' hb.ne']
    field_simp [hb.ne', hlog_ne]

/-- **Integral representation of the logarithmic mean**: for all `a, b ≥ 0`,
`logarithmicMean a b = ∫ t in 0..1, a ^ t * b ^ (1 - t)`. -/
theorem logarithmicMean_eq_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logarithmicMean a b = ∫ t in (0 : ℝ)..1, a ^ t * b ^ (1 - t) := by
  by_cases hap : 0 < a
  · by_cases hbp : 0 < b
    · exact (integral_rpow_pair_of_pos hap hbp).symm
    · have hb0 : b = 0 := le_antisymm (not_lt.mp hbp) hb
      subst hb0
      rw [logarithmicMean_of_nonpos_right a le_rfl, intervalIntegral.integral_of_le zero_le_one]
      have hae : (fun t : ℝ ↦ a ^ t * (0 : ℝ) ^ (1 - t)) =ᶠ[ae (volume.restrict (Ioc 0 1))]
          fun _ ↦ 0 := by
        filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ 1} = 0))]
          with t ht1
        rw [zero_rpow (sub_ne_zero.mpr (Ne.symm ht1)), mul_zero]
      rw [integral_congr_ae hae, integral_zero]
  · have ha0 : a = 0 := le_antisymm (not_lt.mp hap) ha
    subst ha0
    rw [logarithmicMean_of_nonpos_left le_rfl b, intervalIntegral.integral_of_le zero_le_one]
    have hae : (fun t : ℝ ↦ (0 : ℝ) ^ t * b ^ (1 - t)) =ᶠ[ae (volume.restrict (Ioc 0 1))]
        fun _ ↦ 0 := by
      filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ 0} = 0))]
        with t ht0
      rw [zero_rpow ht0, zero_mul]
    rw [integral_congr_ae hae, integral_zero]

private lemma continuousOn_rpow_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun t : ℝ ↦ a ^ t * b ^ (1 - t)) (Icc 0 1) :=
  ((continuous_const.rpow continuous_id fun _ ↦ Or.inl ha.ne').mul
    (continuous_const.rpow (continuous_const.sub continuous_id)
      fun _ ↦ Or.inl hb.ne')).continuousOn

/-- Lower bound by the minimum: `min a b ≤ logarithmicMean a b` for `0 ≤ a, 0 ≤ b`. -/
theorem min_le_logarithmicMean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ logarithmicMean a b := by
  by_cases hap : 0 < a
  · by_cases hbp : 0 < b
    · rw [logarithmicMean_eq_integral ha hb]
      have hm := intervalIntegral.integral_mono_on zero_le_one
        (continuous_const.intervalIntegrable (μ := volume) 0 1)
        ((continuousOn_rpow_pair hap hbp).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ by
        have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        calc min a b = (min a b) ^ t * (min a b) ^ (1 - t) := by
              rw [← rpow_add (lt_min hap hbp), add_sub_cancel, rpow_one]
          _ ≤ a ^ t * b ^ (1 - t) := by gcongr; exacts [min_le_left a b, min_le_right a b]
      simpa using hm
    · rw [le_antisymm (not_lt.mp hbp) hb]; simp [min_eq_right ha]
  · rw [le_antisymm (not_lt.mp hap) ha]; simp [min_eq_left hb]

/-- Upper bound by the maximum: `logarithmicMean a b ≤ max a b` for `0 ≤ a, 0 ≤ b`. -/
theorem logarithmicMean_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logarithmicMean a b ≤ max a b := by
  by_cases hap : 0 < a
  · by_cases hbp : 0 < b
    · rw [logarithmicMean_eq_integral ha hb]
      have hm := intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_rpow_pair hap hbp).intervalIntegrable_of_Icc zero_le_one)
        (continuous_const.intervalIntegrable (μ := volume) 0 1) fun t ht ↦ by
        have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        calc a ^ t * b ^ (1 - t) ≤ (max a b) ^ t * (max a b) ^ (1 - t) := by
              gcongr; exacts [le_max_left a b, le_max_right a b]
          _ = max a b := by rw [← rpow_add (lt_max_of_lt_left hap), add_sub_cancel, rpow_one]
      simpa using hm
    · rw [le_antisymm (not_lt.mp hbp) hb]; simp [le_max_of_le_left ha]
  · rw [le_antisymm (not_lt.mp hap) ha]; simp [le_max_of_le_right hb]

/-- Geometric--logarithmic mean inequality: `√(a * b) ≤ logarithmicMean a b` for
`0 ≤ a, 0 ≤ b`. -/
theorem sqrt_mul_le_logarithmicMean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) ≤ logarithmicMean a b := by
  by_cases hap : 0 < a
  · by_cases hbp : 0 < b
    · rw [logarithmicMean_eq_integral ha hb]
      have hsqrt_pos : 0 < √(a * b) := sqrt_pos.mpr (mul_pos hap hbp)
      have hrew : ∀ t : ℝ,
          √(a * b) * exp ((t - 1 / 2) * log (a / b)) = a ^ t * b ^ (1 - t) := fun t ↦ by
        rw [sqrt_eq_rpow, rpow_def_of_pos (mul_pos hap hbp), log_mul hap.ne' hbp.ne',
          log_div hap.ne' hbp.ne', ← exp_add, rpow_def_of_pos hap, rpow_def_of_pos hbp, ← exp_add]
        congr 1; ring
      have hle : ∀ t ∈ Icc (0 : ℝ) 1,
          √(a * b) + √(a * b) * log (a / b) * (t - 1 / 2) ≤ a ^ t * b ^ (1 - t) := fun t _ ↦ by
        calc √(a * b) + √(a * b) * log (a / b) * (t - 1 / 2)
            = √(a * b) * (1 + (t - 1 / 2) * log (a / b)) := by ring
          _ ≤ √(a * b) * exp ((t - 1 / 2) * log (a / b)) :=
              mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((t - 1 / 2) * log (a / b))])
                hsqrt_pos.le
          _ = a ^ t * b ^ (1 - t) := hrew t
      have hm := intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun t : ℝ ↦
          √(a * b) + √(a * b) * log (a / b) * (t - 1 / 2)).intervalIntegrable (μ := volume) 0 1)
        ((continuousOn_rpow_pair hap hbp).intervalIntegrable_of_Icc zero_le_one) hle
      have hint : ∫ t in (0 : ℝ)..1, (√(a * b) + √(a * b) * log (a / b) * (t - 1 / 2)) =
          √(a * b) := by
        have hrew2 : (fun t : ℝ ↦ √(a * b) + √(a * b) * log (a / b) * (t - 1 / 2)) =
            fun t : ℝ ↦ (√(a * b) - √(a * b) * log (a / b) / 2) +
              (√(a * b) * log (a / b)) * t := by ext t; ring
        rw [hrew2, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
            (Continuous.intervalIntegrable (by fun_prop) 0 1),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id]
        norm_num; ring
      linarith
    · rw [le_antisymm (not_lt.mp hbp) hb]; simp
  · rw [le_antisymm (not_lt.mp hap) ha]; simp

/-- Logarithmic--arithmetic mean inequality: `logarithmicMean a b ≤ (a + b) / 2` for
`0 ≤ a, 0 ≤ b`. -/
theorem logarithmicMean_le_add_div_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logarithmicMean a b ≤ (a + b) / 2 := by
  by_cases hap : 0 < a
  · by_cases hbp : 0 < b
    · rw [logarithmicMean_eq_integral ha hb]
      have hm := intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_rpow_pair hap hbp).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        ((by fun_prop : Continuous fun t : ℝ ↦ t * a + (1 - t) * b).intervalIntegrable 0 1)
        fun t ht ↦ geom_mean_le_arith_mean2_weighted ht.1 (sub_nonneg.mpr ht.2) ha hb
          (by ring : t + (1 - t) = 1)
      have hint : ∫ t in (0 : ℝ)..1, (t * a + (1 - t) * b) = (a + b) / 2 := by
        have hi1 : IntervalIntegrable (fun _ : ℝ ↦ b) volume 0 1 :=
          continuous_const.intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ (a - b) * t) volume 0 1 :=
          (continuous_const.mul continuous_id).intervalIntegrable 0 1
        rw [show (fun t : ℝ ↦ t * a + (1 - t) * b) = fun t ↦ b + (a - b) * t by ext t; ring,
          intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, integral_id]
        norm_num; ring
      linarith
    · rw [le_antisymm (not_lt.mp hbp) hb, logarithmicMean_of_nonpos_right a le_rfl]; linarith
  · rw [le_antisymm (not_lt.mp hap) ha, logarithmicMean_of_nonpos_left le_rfl b]; linarith

/-- Joint monotonicity of `Real.logarithmicMean` on `[0, ∞) × [0, ∞)`. -/
theorem logarithmicMean_mono {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    logarithmicMean a₁ b₁ ≤ logarithmicMean a₂ b₂ := by
  by_cases ha₁p : 0 < a₁
  · by_cases hb₁p : 0 < b₁
    · have ha₂p : 0 < a₂ := lt_of_lt_of_le ha₁p ha
      have hb₂p : 0 < b₂ := lt_of_lt_of_le hb₁p hb
      rw [logarithmicMean_eq_integral ha₁ hb₁, logarithmicMean_eq_integral ha₂p.le hb₂p.le]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_rpow_pair ha₁p hb₁p).intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_rpow_pair ha₂p hb₂p).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
      exact mul_le_mul (rpow_le_rpow ha₁ ha ht.1) (rpow_le_rpow hb₁ hb (sub_nonneg.mpr ht.2))
        (rpow_nonneg hb₁ _) (rpow_nonneg ha₂p.le _)
    · rw [le_antisymm (not_lt.mp hb₁p) hb₁, logarithmicMean_of_nonpos_right a₁ le_rfl]
      exact logarithmicMean_nonneg a₂ b₂
  · rw [le_antisymm (not_lt.mp ha₁p) ha₁, logarithmicMean_of_nonpos_left le_rfl b₁]
    exact logarithmicMean_nonneg a₂ b₂

end MeanInequalities

/-! ### 3. Derivative Integrals, Smoothness, and Differentiability -/

section Calculus

/-- Integral representation of the first partial derivative:
`logarithmicMeanDeriv₁ a b = ∫ t in 0..1, t * a ^ (t - 1) * b ^ (1 - t)` for `a, b > 0`. -/
theorem logarithmicMeanDeriv₁_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logarithmicMeanDeriv₁ a b = ∫ t in (0 : ℝ)..1, t * a ^ (t - 1) * b ^ (1 - t) := by
  by_cases hab : a = b
  · subst hab; rw [logarithmicMeanDeriv₁_self ha]
    have hrew : (fun t : ℝ ↦ t * a ^ (t - 1) * a ^ (1 - t)) = fun t ↦ t := by
      ext t; rw [mul_assoc, ← rpow_add ha, show (t - 1) + (1 - t) = 0 by ring, rpow_zero, mul_one]
    rw [hrew, integral_id]; norm_num
  · rw [logarithmicMeanDeriv₁_of_pos_ne ha hb hab]
    let v := log (a / b)
    have hv_ne : v ≠ 0 := by
      rw [ne_eq, show v = log a - log b from log_div ha.ne' hb.ne', sub_eq_zero]
      exact fun h ↦ hab (log_injOn_pos ha hb h)
    have hrew : (fun t : ℝ ↦ t * a ^ (t - 1) * b ^ (1 - t)) =
        fun t : ℝ ↦ t * exp ((t - 1) * v) := by
      ext t; rw [mul_assoc, rpow_def_of_pos ha, rpow_def_of_pos hb, ← exp_add]
      dsimp [v]; rw [log_div ha.ne' hb.ne']; congr 2; ring
    rw [hrew]
    have hderiv : ∀ t ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun s : ℝ ↦ ((s * v - 1) / v ^ 2) * exp ((s - 1) * v))
          (t * exp ((t - 1) * v)) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s * v - 1) / v ^ 2) (1 / v) t := by
        refine ((((hasDerivAt_id t).mul_const v).sub_const 1).div_const (v ^ 2)).congr_deriv ?_
        field_simp [hv_ne]
      have hd2 : HasDerivAt (fun s : ℝ ↦ exp ((s - 1) * v)) (v * exp ((t - 1) * v)) t := by
        refine ((hasDerivAt_exp ((t - 1) * v)).comp t
          (((hasDerivAt_id t).sub_const 1).mul_const v)).congr_deriv ?_
        ring
      refine (hd1.mul hd2).congr_deriv ?_
      field_simp [hv_ne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ t * exp ((t - 1) * v)).intervalIntegrable 0 1)]
    simp only [one_mul, zero_mul, sub_self, exp_zero, mul_one, zero_sub, neg_one_mul]
    rw [exp_neg, exp_log (div_pos ha hb), inv_div]
    dsimp [v]; rw [log_div ha.ne' hb.ne']; ring

/-- Ratio form of the integral representation of `Real.logarithmicMeanDeriv₁`:
`logarithmicMeanDeriv₁ a b = ∫ t in 0..1, t * exp ((t - 1) * log (a / b))` for `a, b > 0`. -/
theorem logarithmicMeanDeriv₁_eq_integral_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logarithmicMeanDeriv₁ a b = ∫ t in (0 : ℝ)..1, t * exp ((t - 1) * log (a / b)) := by
  rw [logarithmicMeanDeriv₁_eq_integral ha hb]
  congr 1 with t
  rw [mul_assoc, rpow_def_of_pos ha, rpow_def_of_pos hb, ← exp_add, log_div ha.ne' hb.ne']
  congr 2; ring

/-- Integral representation of the second partial derivative:
`logarithmicMeanDeriv₂ a b = ∫ t in 0..1, (1 - t) * a ^ t * b ^ (-t)` for `a, b > 0`. -/
theorem logarithmicMeanDeriv₂_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logarithmicMeanDeriv₂ a b = ∫ t in (0 : ℝ)..1, (1 - t) * a ^ t * b ^ (-t) := by
  rw [logarithmicMeanDeriv₂_def, logarithmicMeanDeriv₁_eq_integral hb ha]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s : ℝ ↦ s * b ^ (s - 1) * a ^ (1 - s)) 1 (a := 0) (b := 1)
  norm_num at hsub
  rw [← hsub]
  congr 1 with t; ring_nf

/-- Positivity of `Real.logarithmicMeanDeriv₁` on `(0, ∞) × (0, ∞)`. -/
theorem logarithmicMeanDeriv₁_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < logarithmicMeanDeriv₁ a b := by
  rw [logarithmicMeanDeriv₁_eq_integral_exp ha hb]
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩
  · exact (by fun_prop : Continuous fun t : ℝ ↦ t * exp ((t - 1) * log (a / b))).continuousOn
  · exact fun t ht ↦ mul_nonneg ht.1.le (exp_pos _).le

/-- Positivity of `Real.logarithmicMeanDeriv₂` on `(0, ∞) × (0, ∞)`. -/
theorem logarithmicMeanDeriv₂_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < logarithmicMeanDeriv₂ a b := logarithmicMeanDeriv₁_pos hb ha

/-- Nonnegativity of `Real.logarithmicMeanDeriv₁` everywhere on `ℝ × ℝ`. -/
theorem logarithmicMeanDeriv₁_nonneg (a b : ℝ) : 0 ≤ logarithmicMeanDeriv₁ a b := by
  by_cases h : 0 < a ∧ 0 < b
  · exact (logarithmicMeanDeriv₁_pos h.1 h.2).le
  · rcases not_and_or.mp h with ha | hb
    · rw [logarithmicMeanDeriv₁_of_nonpos_left (not_lt.mp ha)]
    · rw [logarithmicMeanDeriv₁_of_nonpos_right a (not_lt.mp hb)]

/-- Nonnegativity of `Real.logarithmicMeanDeriv₂` everywhere on `ℝ × ℝ`. -/
theorem logarithmicMeanDeriv₂_nonneg (a b : ℝ) : 0 ≤ logarithmicMeanDeriv₂ a b :=
  logarithmicMeanDeriv₁_nonneg b a

/-- When `0 < a ≤ b`, `1 / 2 ≤ logarithmicMeanDeriv₁ a b`. -/
theorem one_half_le_logarithmicMeanDeriv₁ {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    1 / 2 ≤ logarithmicMeanDeriv₁ a b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [logarithmicMeanDeriv₁_eq_integral_exp ha hb]
  have hlog : log (a / b) ≤ 0 := log_nonpos (div_nonneg ha.le hb.le) ((div_le_one hb).mpr hab)
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (continuous_id.intervalIntegrable (μ := volume) 0 1)
    ((by fun_prop : Continuous fun t : ℝ ↦ t * exp ((t - 1) * log (a / b))).intervalIntegrable 0 1)
    fun t ht ↦ le_mul_of_one_le_right ht.1
      (one_le_exp (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) hlog))
  simp only [id_eq, integral_id] at hm; norm_num at hm; linarith

/-- When `0 < b ≤ a`, `1 / 2 ≤ logarithmicMeanDeriv₂ a b`. -/
theorem one_half_le_logarithmicMeanDeriv₂ {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    1 / 2 ≤ logarithmicMeanDeriv₂ a b :=
  one_half_le_logarithmicMeanDeriv₁ hb hba

private lemma rpow_sub_one_eq {a t : ℝ} (ha : 0 < a) : a ^ (t - 1) = a ^ t * a⁻¹ := by
  rw [sub_eq_add_neg, rpow_add ha, rpow_neg_one]

private lemma by_neg_rpow {b : ℝ} (hb : 0 < b) (t : ℝ) : b ^ (-t) = b ^ (1 - t) * b⁻¹ := by
  rw [show (-t : ℝ) = (1 - t) + (-1) by ring, rpow_add hb, rpow_neg_one]

private noncomputable def logMeanKernel (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  exp (t * log p.1 + (1 - t) * log p.2)

private lemma logMeanKernel_eq_rpow {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMeanKernel (a, b) t = a ^ t * b ^ (1 - t) := by
  simp only [logMeanKernel, exp_add, ← rpow_def_of_pos ha, ← rpow_def_of_pos hb, mul_comm t,
    mul_comm (1 - t)]

private lemma contDiffOn_logMeanKernel :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry logMeanKernel)
      ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ [[(0 : ℝ), 1]]) := by
  let S := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ [[(0 : ℝ), 1]]
  have hfst : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) S :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have hsnd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) S :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  have ht : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.2) S := contDiff_snd.contDiffOn
  exact ((ht.mul fun q hq ↦ (hfst q hq).log hq.1.1.ne').add
    ((contDiffOn_const.sub ht).mul fun q hq ↦ (hsnd q hq).log hq.1.2.ne')).exp

private lemma hasFDerivAt_logMeanKernel {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ logMeanKernel p t)
      ((t * a ^ (t - 1) * b ^ (1 - t)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 - t) * a ^ t * b ^ (-t)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ t * log p.1)
      ((t * a⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (a, b) := by
    have hl := ((hasDerivAt_log ha.ne').comp_hasFDerivAt (a, b)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).const_mul t
    rwa [← mul_smul] at hl
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 - t) * log p.2)
      (((1 - t) * b⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
    have hl := ((hasDerivAt_log hb.ne').comp_hasFDerivAt (a, b)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).const_mul (1 - t)
    rwa [← mul_smul] at hl
  refine ((hasDerivAt_exp (t * log a + (1 - t) * log b)).comp_hasFDerivAt (a, b)
    (h1.add h2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, exp_add, ← rpow_def_of_pos ha, ← rpow_def_of_pos hb, mul_comm t, mul_comm (1 - t)]
  rw [rpow_sub_one_eq ha, by_neg_rpow hb t]; ring

/-- Smoothness (`C^∞`) of `Function.uncurry Real.logarithmicMean` on `(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_logarithmicMean :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry logarithmicMean) (Ioi 0 ×ˢ Ioi 0) := by
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, logMeanKernel p t)
      (Ioi 0 ×ˢ Ioi 0) :=
    contDiffOn_logMeanKernel.parametric_intervalIntegral (isOpen_Ioi.prod isOpen_Ioi)
  refine hg.congr fun p hp ↦ ?_
  rw [Function.uncurry_apply_pair, logarithmicMean_eq_integral hp.1.le hp.2.le]
  congr 1 with t; exact (logMeanKernel_eq_rpow hp.1 hp.2).symm

/-- Joint continuity of `Function.uncurry Real.logarithmicMean` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_logarithmicMean :
    ContinuousOn (Function.uncurry logarithmicMean) (Ioi 0 ×ˢ Ioi 0) :=
  contDiffOn_logarithmicMean.continuousOn

/-- Total Fréchet derivative of `Function.uncurry Real.logarithmicMean` on `(0, ∞) × (0, ∞)`:
`Dθ(a, b) (v₁, v₂) = θ₁(a, b) v₁ + θ₂(a, b) v₂`. -/
theorem hasFDerivAt_logarithmicMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasFDerivAt (Function.uncurry logarithmicMean)
      (logarithmicMeanDeriv₁ a b • ContinuousLinearMap.fst ℝ ℝ ℝ +
        logarithmicMeanDeriv₂ a b • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  have hU : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (a, b) :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ha, hb⟩
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) hU
    (contDiffOn_logMeanKernel.of_le (by simp))
  have hcongr : (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, logMeanKernel p t) =ᶠ[𝓝 (a, b)]
      Function.uncurry logarithmicMean := by
    filter_upwards [hU] with p hp
    rw [Function.uncurry_apply_pair, logarithmicMean_eq_integral hp.1.le hp.2.le]
    congr 1 with t; exact logMeanKernel_eq_rpow hp.1 hp.2
  have hfd' := hfd.congr_of_eventuallyEq hcongr.symm
  have hderiv_eq : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun p : ℝ × ℝ ↦ logMeanKernel p t) (a, b)) =
      logarithmicMeanDeriv₁ a b • ContinuousLinearMap.fst ℝ ℝ ℝ +
        logarithmicMeanDeriv₂ a b • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    have hpt : ∀ t : ℝ, fderiv ℝ (fun p : ℝ × ℝ ↦ logMeanKernel p t) (a, b) =
        (t * a ^ (t - 1) * b ^ (1 - t)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 - t) * a ^ t * b ^ (-t)) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      fun t ↦ (hasFDerivAt_logMeanKernel ha hb).fderiv
    simp_rw [hpt]
    have hc1 : Continuous fun t : ℝ ↦
        (t * a ^ (t - 1) * b ^ (1 - t)) • ContinuousLinearMap.fst ℝ ℝ ℝ :=
      ((continuous_id.mul (continuous_const.rpow (continuous_id.sub continuous_const)
          fun _ ↦ Or.inl ha.ne')).mul
        (continuous_const.rpow (continuous_const.sub continuous_id)
          fun _ ↦ Or.inl hb.ne')).smul continuous_const
    have hc2 : Continuous fun t : ℝ ↦
        ((1 - t) * a ^ t * b ^ (-t)) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      (((continuous_const.sub continuous_id).mul
          (continuous_const.rpow continuous_id fun _ ↦ Or.inl ha.ne')).mul
        (continuous_const.rpow continuous_neg fun _ ↦ Or.inl hb.ne')).smul continuous_const
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      ← logarithmicMeanDeriv₁_eq_integral ha hb, ← logarithmicMeanDeriv₂_eq_integral ha hb]
  rwa [hderiv_eq] at hfd'

/-- Partial derivative with respect to the first variable on `(0, ∞) × (0, ∞)`. -/
theorem hasDerivAt_logarithmicMean_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x ↦ logarithmicMean x b) (logarithmicMeanDeriv₁ a b) a := by
  have hmk : HasFDerivAt (fun x : ℝ ↦ (x, b))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)
  refine (((hasFDerivAt_logarithmicMean ha hb).comp a hmk).hasDerivAt).congr_deriv ?_
  simp

/-- Partial derivative with respect to the second variable on `(0, ∞) × (0, ∞)`. -/
theorem hasDerivAt_logarithmicMean_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun y ↦ logarithmicMean a y) (logarithmicMeanDeriv₂ a b) b := by
  have hmk : HasFDerivAt (fun y : ℝ ↦ (a, y))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  refine (((hasFDerivAt_logarithmicMean ha hb).comp b hmk).hasDerivAt).congr_deriv ?_
  simp

/-- Joint continuity of `Function.uncurry Real.logarithmicMeanDeriv₁` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_logarithmicMeanDeriv₁ :
    ContinuousOn (Function.uncurry logarithmicMeanDeriv₁) (Ioi 0 ×ˢ Ioi 0) := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hpair := (contDiffOn_logarithmicMean.of_le (by simp)).continuousOn_fderivWithin_apply
    hU.uniqueDiffOn le_rfl
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      fderivWithin ℝ (Function.uncurry logarithmicMean) (Ioi 0 ×ˢ Ioi 0) p (1, 0))
      (Ioi 0 ×ˢ Ioi 0) :=
    hpair.comp (continuousOn_id.prodMk continuousOn_const) fun _ hp ↦ ⟨hp, mem_univ _⟩
  refine hcont.congr ?_
  rintro ⟨a, b⟩ hp
  have hd := hasFDerivAt_logarithmicMean hp.1 hp.2
  change logarithmicMeanDeriv₁ a b =
    (fderivWithin ℝ (Function.uncurry logarithmicMean) (Ioi 0 ×ˢ Ioi 0) (a, b)) (1, 0)
  rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hp) hd.differentiableAt, hd.fderiv]
  simp

/-- Joint continuity of `Function.uncurry Real.logarithmicMeanDeriv₂` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_logarithmicMeanDeriv₂ :
    ContinuousOn (Function.uncurry logarithmicMeanDeriv₂) (Ioi 0 ×ˢ Ioi 0) :=
  continuousOn_logarithmicMeanDeriv₁.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩

end Calculus

/-! ### 4. Euler Identity, Concavity Linearization, and Logarithmic Identities -/

section EulerConcavity

/-- **Euler's homogeneity identity** for the logarithmic mean:
`a * θ₁(a, b) + b * θ₂(a, b) = θ(a, b)` for all `a, b ∈ ℝ`. -/
theorem logarithmicMean_euler (a b : ℝ) :
    a * logarithmicMeanDeriv₁ a b + b * logarithmicMeanDeriv₂ a b = logarithmicMean a b := by
  by_cases h : 0 < a ∧ 0 < b
  · rcases h with ⟨ha, hb⟩
    by_cases hab : a = b
    · subst hab
      rw [logarithmicMeanDeriv₁_self ha, logarithmicMeanDeriv₂_self ha, logarithmicMean_self ha.le]
      ring
    · rw [logarithmicMeanDeriv₁_of_pos_ne ha hb hab, logarithmicMeanDeriv₂_of_pos_ne ha hb hab,
        logarithmicMean_of_pos_ne ha hb hab, log_div ha.ne' hb.ne']
      have hlog : log a - log b ≠ 0 := sub_ne_zero.mpr fun p ↦ hab (log_injOn_pos ha hb p)
      field_simp [ha.ne', hb.ne', hlog]; ring
  · rcases not_and_or.mp h with ha | hb
    · have ha' : a ≤ 0 := not_lt.mp ha
      rw [logarithmicMeanDeriv₁_of_nonpos_left ha', logarithmicMeanDeriv₂_of_nonpos_left ha',
        logarithmicMean_of_nonpos_left ha']; ring
    · have hb' : b ≤ 0 := not_lt.mp hb
      rw [logarithmicMeanDeriv₁_of_nonpos_right _ hb', logarithmicMeanDeriv₂_of_nonpos_right _ hb',
        logarithmicMean_of_nonpos_right _ hb']; ring

/-- Linear upper bound by partial derivatives:
`θ(c, d) ≤ c * θ₁(a, b) + d * θ₂(a, b)` for `a, b > 0` and `c, d ≥ 0`. -/
theorem logarithmicMean_le_deriv_linear {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    logarithmicMean c d ≤ c * logarithmicMeanDeriv₁ a b + d * logarithmicMeanDeriv₂ a b := by
  by_cases hcd : 0 < c ∧ 0 < d
  · rw [logarithmicMean_eq_integral hc hd, logarithmicMeanDeriv₁_eq_integral ha hb,
      logarithmicMeanDeriv₂_eq_integral ha hb, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ c * (t * a ^ (t - 1) * b ^ (1 - t))) volume 0 1 :=
      (continuous_const.mul ((continuous_id.mul (continuous_const.rpow
        (continuous_id.sub continuous_const) fun _ ↦ Or.inl ha.ne')).mul
        (continuous_const.rpow (continuous_const.sub continuous_id)
          fun _ ↦ Or.inl hb.ne'))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ d * ((1 - t) * a ^ t * b ^ (-t))) volume 0 1 :=
      (continuous_const.mul (((continuous_const.sub continuous_id).mul (continuous_const.rpow
        continuous_id fun _ ↦ Or.inl ha.ne')).mul
        (continuous_const.rpow continuous_neg fun _ ↦ Or.inl hb.ne'))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_rpow_pair hcd.1 hcd.2).intervalIntegrable_of_Icc zero_le_one)
      (hi1.add hi2) fun t ht ↦ ?_
    have hgm := geom_mean_le_arith_mean2_weighted ht.1 (sub_nonneg.mpr ht.2)
      (div_nonneg hc ha.le) (div_nonneg hd hb.le) (by ring : t + (1 - t) = 1)
    have hmul : c ^ t * d ^ (1 - t) =
        ((c / a) ^ t * (d / b) ^ (1 - t)) * (a ^ t * b ^ (1 - t)) := by
      rw [div_rpow hc ha.le, div_rpow hd hb.le]
      field_simp [(rpow_pos_of_pos ha t).ne', (rpow_pos_of_pos hb (1 - t)).ne']
    rw [hmul]
    refine (mul_le_mul_of_nonneg_right hgm
      (mul_nonneg (rpow_nonneg ha.le t) (rpow_nonneg hb.le (1 - t)))).trans_eq ?_
    rw [show a ^ (t - 1) = a ^ t * a⁻¹ by rw [sub_eq_add_neg, rpow_add ha, rpow_neg_one],
      show b ^ (-t) = b ^ (1 - t) * b⁻¹ from by_neg_rpow hb t]
    ring
  · have h0 : logarithmicMean c d = 0 := by
      rcases not_and_or.mp hcd with hc' | hd'
      · exact logarithmicMean_of_nonpos_left (not_lt.mp hc') d
      · exact logarithmicMean_of_nonpos_right c (not_lt.mp hd')
    rw [h0]
    exact add_nonneg (mul_nonneg hc (logarithmicMeanDeriv₁_nonneg a b))
      (mul_nonneg hd (logarithmicMeanDeriv₂_nonneg a b))

/-- Tangent linearization upper bound (concavity inequality):
`θ(c, d) ≤ θ(a, b) + θ₁(a, b) (c - a) + θ₂(a, b) (d - b)` for `a, b > 0` and `c, d ≥ 0`. -/
theorem logarithmicMean_le_linearization {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    logarithmicMean c d ≤
      logarithmicMean a b + logarithmicMeanDeriv₁ a b * (c - a) +
        logarithmicMeanDeriv₂ a b * (d - b) := by
  have h := logarithmicMean_le_deriv_linear ha hb hc hd
  linarith [logarithmicMean_euler a b]

private lemma mul_logarithmicMean_eq_zero_of_mul_eq_zero {s t x₁ x₂ y₁ y₂ : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hm : s * x₁ + t * y₁ = 0) :
    s * logarithmicMean x₁ x₂ + t * logarithmicMean y₁ y₂ = 0 := by
  have hsx : s * x₁ = 0 := by nlinarith [mul_nonneg hs hx₁, mul_nonneg ht hy₁]
  have hty : t * y₁ = 0 := by nlinarith [mul_nonneg hs hx₁, mul_nonneg ht hy₁]
  have hlx : s * logarithmicMean x₁ x₂ = 0 := by rcases mul_eq_zero.mp hsx with rfl | h <;> simp [*]
  have hly : t * logarithmicMean y₁ y₂ = 0 := by rcases mul_eq_zero.mp hty with rfl | h <;> simp [*]
  linarith

/-- Joint concavity of `Function.uncurry Real.logarithmicMean` on `[0, ∞) × [0, ∞)`. -/
theorem concaveOn_logarithmicMean :
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (Function.uncurry logarithmicMean) := by
  refine ⟨(convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ)), ?_⟩
  rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy s t hs ht -
  let m₁ := s * x₁ + t * y₁
  let m₂ := s * x₂ + t * y₂
  have hm₁ : 0 ≤ m₁ := add_nonneg (mul_nonneg hs hx.1) (mul_nonneg ht hy.1)
  have hm₂ : 0 ≤ m₂ := add_nonneg (mul_nonneg hs hx.2) (mul_nonneg ht hy.2)
  change s * logarithmicMean x₁ x₂ + t * logarithmicMean y₁ y₂ ≤ logarithmicMean m₁ m₂
  by_cases hmp : 0 < m₁ ∧ 0 < m₂
  · have hx_le := logarithmicMean_le_deriv_linear hmp.1 hmp.2 hx.1 hx.2
    have hy_le := logarithmicMean_le_deriv_linear hmp.1 hmp.2 hy.1 hy.2
    have heul := logarithmicMean_euler m₁ m₂
    nlinarith
  · rcases not_and_or.mp hmp with hm₁0 | hm₂0
    · have hm₁_eq : m₁ = 0 := le_antisymm (not_lt.mp hm₁0) hm₁
      rw [mul_logarithmicMean_eq_zero_of_mul_eq_zero hs ht hx.1 hy.1 hm₁_eq, hm₁_eq,
        logarithmicMean_of_nonpos_left le_rfl]
    · have hm₂_eq : m₂ = 0 := le_antisymm (not_lt.mp hm₂0) hm₂
      rw [logarithmicMean_comm x₁ x₂, logarithmicMean_comm y₁ y₂,
        mul_logarithmicMean_eq_zero_of_mul_eq_zero hs ht hx.2 hy.2 hm₂_eq, hm₂_eq,
        logarithmicMean_of_nonpos_right m₁ le_rfl]

/-- Algebraic difference identity for the weighted partial derivatives:
`(a θ₁(a, b) - b θ₂(a, b)) (log a - log b) = a + b - 2 θ(a, b)` for `a, b > 0`. -/
theorem logarithmicMeanDeriv_sub_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * logarithmicMeanDeriv₁ a b - b * logarithmicMeanDeriv₂ a b) * (log a - log b) =
      a + b - 2 * logarithmicMean a b := by
  by_cases hab : a = b
  · subst hab; simp [ha.le]; ring
  · rw [logarithmicMeanDeriv₁_of_pos_ne ha hb hab, logarithmicMeanDeriv₂_of_pos_ne ha hb hab,
      logarithmicMean_of_pos_ne ha hb hab, log_div ha.ne' hb.ne']
    have hlog : log a - log b ≠ 0 := sub_ne_zero.mpr fun p ↦ hab (log_injOn_pos ha hb p)
    field_simp [ha.ne', hb.ne', hlog]; ring

/-- **Logarithmic directional derivative identity**: whenever `a, b > 0` and
`u - v = log a - log b`,
`a θ₁(a, b) u + b θ₂(a, b) v = (a + b) / 2 + θ(a, b) / 2 * (u + v - 2)`. -/
theorem logarithmicMeanDeriv_log_identity {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (huv : u - v = log a - log b) :
    a * logarithmicMeanDeriv₁ a b * u + b * logarithmicMeanDeriv₂ a b * v =
      (a + b) / 2 + logarithmicMean a b / 2 * (u + v - 2) := by
  have heul := logarithmicMean_euler a b
  have hsub := logarithmicMeanDeriv_sub_mul_log ha hb
  rw [← huv] at hsub
  have hsplit : a * logarithmicMeanDeriv₁ a b * u + b * logarithmicMeanDeriv₂ a b * v =
      (u + v) / 2 * (a * logarithmicMeanDeriv₁ a b + b * logarithmicMeanDeriv₂ a b) +
        (a * logarithmicMeanDeriv₁ a b - b * logarithmicMeanDeriv₂ a b) * (u - v) / 2 := by ring
  rw [hsplit, heul, hsub]; ring

end EulerConcavity

/-! ### 5. Entropy-Weighted Control, Derivative Balance, and Uniform Absorption -/

section EntropyAbsorption

/-- Entropy-weighted logarithmic-mean bound: for all `a, b ∈ [0, 1]`,
`θ(a, b) (-log a - log b) ≤ 2 (ζ(a) + ζ(b))`. -/
theorem logarithmicMean_mul_neg_log_add_le {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    logarithmicMean a b * (-log a - log b) ≤ 2 * (entropyWeight a + entropyWeight b) := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ x →
      logarithmicMean x y * (-log x - log y) ≤ 2 * (entropyWeight x + entropyWeight y) by
    rcases le_total b a with hba | hab
    · exact h a b ha₀ ha₁ hb₀ hba
    · rw [logarithmicMean_comm, add_comm (entropyWeight a),
        show -log a - log b = -log b - log a by ring]
      exact h b a hb₀ hb₁ ha₀ hab
  intro x y hx0 hx1 hy0 hyx
  have hzx : 0 ≤ entropyWeight x := entropyWeight_nonneg (hx1.trans (by linarith [exp_one_gt_d9]))
  by_cases hyp : 0 < y
  · have hxp : 0 < x := lt_of_lt_of_le hyp hyx
    have hx_neg : 0 ≤ -log x := neg_nonneg.mpr (log_nonpos hx0 hx1)
    have hzy : 0 ≤ entropyWeight y :=
      entropyWeight_nonneg (hyx.trans (hx1.trans (by linarith [exp_one_gt_d9])))
    by_cases hxy : y = x
    · subst hxy; rw [logarithmicMean_self hy0, entropyWeight_of_nonneg hy0]; nlinarith
    · have hyx_lt : y < x := lt_of_le_of_ne hyx hxy
      let v := log (x / y)
      have hv_pos : 0 < v := log_pos ((one_lt_div hyp).mpr hyx_lt)
      have hlog_eq : log x - log y = v := (log_div hxp.ne' hyp.ne').symm
      have hy_exp : y = x * exp (-v) := by
        rw [exp_neg, exp_log (div_pos hxp hyp), inv_div]; field_simp [hxp.ne']
      have htheta : logarithmicMean x y = x * (1 - exp (-v)) / v := by
        rw [logarithmicMean_of_pos_ne hxp hyp (ne_of_gt hyx_lt), hlog_eq, hy_exp]; ring
      have hsum_log : -log x - log y = 2 * (-log x) + v := by rw [← hlog_eq]; ring
      have hdecomp : logarithmicMean x y * (-log x - log y) =
          x * (1 - exp (-v)) + 2 * (x * (-log x)) * ((1 - exp (-v)) / v) := by
        rw [htheta, hsum_log]; field_simp [hv_pos.ne']; ring
      have hm1 : x * (1 - exp (-v)) ≤ x := mul_le_of_le_one_right hx0 (by linarith [exp_pos (-v)])
      have hm2 : 2 * (x * (-log x)) * ((1 - exp (-v)) / v) ≤ 2 * (x * (-log x)) :=
        mul_le_of_le_one_right (by positivity)
          ((div_le_one hv_pos).mpr (by linarith [add_one_le_exp (-v)]))
      have hzeta : x + 2 * x * (-log x) ≤ 2 * entropyWeight x := by
        rw [entropyWeight_of_nonneg hx0]; nlinarith
      linarith
  · rw [le_antisymm (not_lt.mp hyp) hy0, logarithmicMean_of_nonpos_right x le_rfl, zero_mul,
      entropyWeight_zero, add_zero]
    exact mul_nonneg (by norm_num) hzx

/-- Explicit positive lower-bound function
`δ(c) = 1 / (4 * exp 1 * (1 + |log c|))` appearing in `Real.logarithmicMeanDeriv_balance`. -/
noncomputable def logMeanBalanceBound (c : ℝ) : ℝ := 1 / (4 * exp 1 * (1 + |log c|))

/-- Definitional expansion of `Real.logMeanBalanceBound`. -/
theorem logMeanBalanceBound_def (c : ℝ) :
    logMeanBalanceBound c = 1 / (4 * exp 1 * (1 + |log c|)) := rfl

/-- Strict positivity of `Real.logMeanBalanceBound c` for every `c : ℝ`. -/
theorem logMeanBalanceBound_pos (c : ℝ) : 0 < logMeanBalanceBound c := by
  rw [logMeanBalanceBound_def]; positivity

private lemma two_mul_exp_add_two_le_exp_of_four_le {v : ℝ} (hv : 4 ≤ v) :
    2 * (1 + v) ≤ exp v := by
  have hsum := sum_le_exp_of_nonneg (by linarith : 0 ≤ v) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  nlinarith

private lemma exp_div_sq_mono_on {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    exp u / u ^ 2 ≤ exp v / v ^ 2 := by
  let h := v - u
  have hh : 0 ≤ h := sub_nonneg.mpr huv
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hratio : (1 + h / u) ^ 2 ≤ exp h := by
    have h1 : 1 + h / u ≤ 1 + h / 2 := by gcongr
    have h2 : 1 + h / 2 ≤ exp (h / 2) := by linarith [add_one_le_exp (h / 2)]
    have h3 : (1 + h / u) ^ 2 ≤ (exp (h / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
    rwa [← exp_natCast_mul, show (2 : ℕ) * (h / 2) = h by ring] at h3
  have hv_eq : v = u * (1 + h / u) := by dsimp [h]; field_simp [hu_pos.ne']; ring
  have hexp_v : exp v = exp u * exp h := by rw [show v = u + h by ring, exp_add]
  rw [div_le_div_iff₀ (pow_pos hu_pos 2) (pow_pos hv_pos 2), hexp_v, hv_eq, mul_pow]
  calc exp u * (u ^ 2 * (1 + h / u) ^ 2) = exp u * u ^ 2 * (1 + h / u) ^ 2 := by ring
    _ ≤ exp u * u ^ 2 * exp h := by gcongr
    _ = exp u * exp h * u ^ 2 := by ring

private lemma sum5_le_exp {v : ℝ} (hv : 0 ≤ v) :
    1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 ≤ exp v := by
  have hsum := sum_le_exp_of_nonneg hv 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  norm_num [Nat.factorial] at hsum
  exact hsum

private lemma sq_le_exp_of_two_le {L : ℝ} (hL : 2 ≤ L) : L ^ 2 ≤ exp L := by
  have hsum := sum5_le_exp (by linarith : 0 ≤ L)
  have hsq : 4 ≤ L ^ 2 := by nlinarith
  nlinarith [sq_nonneg L]

/-- **Ratio-free derivative balance**: for `0 < c ≤ e⁻²` and arbitrary `a, b > 0`,
`logMeanBalanceBound c ≤ θ₁(a, b) + c θ₂(a, b)`. -/
theorem logarithmicMeanDeriv_balance {a b c : ℝ} (hc₀ : 0 < c) (hc : c ≤ exp (-2))
    (ha : 0 < a) (hb : 0 < b) :
    logMeanBalanceBound c ≤ logarithmicMeanDeriv₁ a b + c * logarithmicMeanDeriv₂ a b := by
  have hd2 : 0 ≤ c * logarithmicMeanDeriv₂ a b :=
    mul_nonneg hc₀.le (logarithmicMeanDeriv₂_nonneg a b)
  have hdelta_le_half : logMeanBalanceBound c ≤ 1 / 2 := by
    rw [logMeanBalanceBound_def, div_le_iff₀ (by positivity)]
    have he1 : 1 ≤ exp 1 := by linarith [exp_one_gt_d9]
    have h1 : 1 ≤ 1 + |log c| := by linarith [abs_nonneg (log c)]
    nlinarith
  by_cases hab : a ≤ b
  · exact hdelta_le_half.trans (by linarith [one_half_le_logarithmicMeanDeriv₁ ha hab])
  · have hba : b < a := not_le.mp hab
    let v := log (a / b)
    have hv_pos : 0 < v := log_pos ((one_lt_div hb).mpr hba)
    let L := |log c|
    have hlc : log c ≤ -2 := (log_le_iff_le_exp hc₀).mpr hc
    have hL_eq : L = -log c := abs_of_nonpos (by linarith)
    have hL_ge : 2 ≤ L := by linarith
    have hc_eq : c = exp (-L) := by rw [hL_eq, neg_neg, exp_log hc₀]
    by_cases hv1 : v ≤ 1
    · have h1e : 1 / (2 * exp 1) ≤ logarithmicMeanDeriv₁ a b := by
        rw [logarithmicMeanDeriv₁_eq_integral_exp ha hb]
        have hm : ∫ t in (0 : ℝ)..1, t * exp (-1) ≤
            ∫ t in (0 : ℝ)..1, t * exp ((t - 1) * v) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
            ((by fun_prop : Continuous fun t : ℝ ↦
              t * exp ((t - 1) * v)).intervalIntegrable 0 1) fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [ht.1, ht.2])) ht.1
        rw [integral_id_mul_const_eq, exp_neg] at hm
        have h12 : (1 - (0 : ℝ) ^ 2) / 2 * (exp 1)⁻¹ = 1 / (2 * exp 1) := by ring
        linarith
      have hdl : logMeanBalanceBound c ≤ 1 / (2 * exp 1) := by
        rw [logMeanBalanceBound_def, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [exp_pos 1]
      linarith
    · have hv_gt1 : 1 < v := not_le.mp hv1
      by_cases hv2L : v ≤ 2 * L
      · let α := 1 - (1 + v)⁻¹
        have hα0 : 0 ≤ α := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
        have hα1 : α ≤ 1 := sub_le_self 1 (inv_nonneg.mpr (by linarith))
        have hi : IntervalIntegrable (fun t : ℝ ↦ t * exp ((t - 1) * v)) volume 0 1 :=
          (by fun_prop : Continuous fun t : ℝ ↦ t * exp ((t - 1) * v)).intervalIntegrable 0 1
        have hsplit : ∫ t in (0 : ℝ)..1, t * exp ((t - 1) * v) =
            (∫ t in (0 : ℝ)..α, t * exp ((t - 1) * v)) +
              ∫ t in α..1, t * exp ((t - 1) * v) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hi.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hα0, hα1⟩))))
            (hi.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hα0, hα1⟩))))).symm
        have hhead : 0 ≤ ∫ t in (0 : ℝ)..α, t * exp ((t - 1) * v) :=
          intervalIntegral.integral_nonneg hα0 fun t ht ↦ mul_nonneg ht.1 (exp_pos _).le
        have hm : ∫ t in α..1, t * exp (-1) ≤ ∫ t in α..1, t * exp ((t - 1) * v) := by
          refine intervalIntegral.integral_mono_on hα1
            ((continuous_id.mul continuous_const).intervalIntegrable α 1)
            ((by fun_prop : Continuous fun t : ℝ ↦
              t * exp ((t - 1) * v)).intervalIntegrable α 1) fun t ht ↦ ?_
          have h1t : -(1 + v)⁻¹ ≤ t - 1 := by dsimp [α] at ht; linarith [ht.1]
          have hle' : -(v / (1 + v)) ≤ (t - 1) * v := by
            have := mul_le_mul_of_nonneg_right h1t hv_pos.le
            linarith [show -(1 + v)⁻¹ * v = -(v / (1 + v)) by ring]
          have hv1v : v / (1 + v) ≤ 1 := (div_le_one (by linarith : 0 < 1 + v)).mpr (by linarith)
          exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (hα0.trans ht.1)
        rw [integral_id_mul_const_eq] at hm
        have hlow : 1 / (2 * exp 1 * (1 + v)) ≤ ((1 - α ^ 2) / 2) * exp (-1) := by
          have h1α : 1 - α = (1 + v)⁻¹ := by dsimp [α]; ring
          have h1α2 : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
          have h1pα : 1 ≤ 1 + α := by linarith
          have hstep : 1 / (2 * exp 1 * (1 + v)) = ((1 + v)⁻¹ * 1 / 2) * (exp 1)⁻¹ := by
            field_simp [(exp_pos 1).ne', (by linarith : 1 + v ≠ 0)]
          rw [h1α2, h1α, exp_neg, hstep]; gcongr
        have htheta1 : 1 / (2 * exp 1 * (1 + v)) ≤ logarithmicMeanDeriv₁ a b := by
          rw [logarithmicMeanDeriv₁_eq_integral_exp ha hb, hsplit]; linarith
        have hdl : logMeanBalanceBound c ≤ 1 / (2 * exp 1 * (1 + v)) := by
          rw [logMeanBalanceBound_def, div_le_div_iff₀ (by positivity) (by positivity)]
          dsimp [L] at hv2L; nlinarith [exp_pos 1]
        linarith
      · have hv_gt2L : 2 * L < v := not_le.mp hv2L
        have hexp_half : exp v / 2 ≤ exp v - 1 - v := by
          linarith [two_mul_exp_add_two_le_exp_of_four_le (by linarith : 4 ≤ v)]
        have hexp_v : exp v = a / b := exp_log (div_pos ha hb)
        have htheta2 : exp v / (2 * v ^ 2) ≤ logarithmicMeanDeriv₂ a b := by
          rw [logarithmicMeanDeriv₂_of_pos_ne ha hb (ne_of_gt hba), log_div ha.ne' hb.ne',
            ← log_div ha.ne' hb.ne', ← hexp_v, log_exp,
            div_le_div_iff₀ (by positivity) (pow_pos hv_pos 2)]
          nlinarith [pow_pos hv_pos 2]
        have hmono := exp_div_sq_mono_on (by linarith : 2 ≤ 2 * L) hv_gt2L.le
        have h1 : c * (exp (2 * L) / (2 * (2 * L) ^ 2)) ≤ c * (exp v / (2 * v ^ 2)) := by
          have := mul_le_mul_of_nonneg_left hmono hc₀.le
          have heq1 :
              c * (exp (2 * L) / (2 * (2 * L) ^ 2)) = (c * (exp (2 * L) / (2 * L) ^ 2)) / 2 := by
            ring
          have heq2 : c * (exp v / (2 * v ^ 2)) = (c * (exp v / v ^ 2)) / 2 := by ring
          linarith
        have h2 : c * (exp (2 * L) / (2 * (2 * L) ^ 2)) = exp L / (8 * L ^ 2) := by
          rw [hc_eq, show 2 * L = L + L by ring, exp_add, exp_neg]
          field_simp [(by linarith : L ≠ 0), (exp_pos L).ne']; ring
        have h3 : 1 / 8 ≤ exp L / (8 * L ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [sq_le_exp_of_two_le hL_ge]
        have hd_lt : logMeanBalanceBound c ≤ 1 / 8 := by
          rw [logMeanBalanceBound_def, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [exp_one_gt_d9]
        have hct2 : c * (exp v / (2 * v ^ 2)) ≤ c * logarithmicMeanDeriv₂ a b :=
          mul_le_mul_of_nonneg_left htheta2 hc₀.le
        linarith [logarithmicMeanDeriv₁_nonneg a b]

/-- Uniform absorption factor
`(1 - log a) * (2 a / δ(a) + 2 (1 + e²) a + 2 a (log a)²)` for `a > 0`, and `0` for `a ≤ 0`. -/
noncomputable def logMeanAbsorptionFactor (a : ℝ) : ℝ :=
  if 0 < a then
    (1 - log a) * (2 * a / logMeanBalanceBound a + 2 * (1 + exp 2) * a + 2 * a * (log a) ^ 2)
  else 0

/-- Definitional expansion of `Real.logMeanAbsorptionFactor`. -/
theorem logMeanAbsorptionFactor_def (a : ℝ) :
    logMeanAbsorptionFactor a =
      if 0 < a then
        (1 - log a) * (2 * a / logMeanBalanceBound a + 2 * (1 + exp 2) * a + 2 * a * (log a) ^ 2)
      else 0 := rfl

/-- Formula for `Real.logMeanAbsorptionFactor` at `a > 0`. -/
theorem logMeanAbsorptionFactor_of_pos {a : ℝ} (ha : 0 < a) :
    logMeanAbsorptionFactor a = (1 - log a) *
      (2 * a / logMeanBalanceBound a + 2 * (1 + exp 2) * a + 2 * a * (log a) ^ 2) := by
  simp [logMeanAbsorptionFactor_def, ha]

/-- Outside `(0, ∞)`, `Real.logMeanAbsorptionFactor a = 0`. -/
@[simp, grind =] theorem logMeanAbsorptionFactor_of_nonpos {a : ℝ} (ha : a ≤ 0) :
    logMeanAbsorptionFactor a = 0 := by simp [logMeanAbsorptionFactor_def, not_lt.mpr ha]

/-- Nonnegativity of `Real.logMeanAbsorptionFactor a` for `a ≤ exp 1`. -/
theorem logMeanAbsorptionFactor_nonneg {a : ℝ} (ha : a ≤ exp 1) :
    0 ≤ logMeanAbsorptionFactor a := by
  by_cases hpos : 0 < a
  · rw [logMeanAbsorptionFactor_of_pos hpos]
    have hlog : log a ≤ 1 := (log_le_iff_le_exp hpos).mpr ha
    have hdelta := logMeanBalanceBound_pos a
    positivity
  · rw [logMeanAbsorptionFactor_of_nonpos (not_lt.mp hpos)]

private lemma three_add_two_mul_le_exp_of_two_le {v : ℝ} (hv : 2 ≤ v) :
    3 + 2 * v ≤ exp v := by
  have hsum := sum5_le_exp (by linarith : 0 ≤ v)
  have hsq : 4 ≤ v ^ 2 := by nlinarith
  nlinarith

private lemma mul_neg_log_le_of_le {a b : ℝ} (hb₀ : 0 < b) (hba : b ≤ a) (ha : a ≤ exp (-1)) :
    b * (-log b) ≤ a * (-log a) := by
  let t := log (a / b)
  have ht0 : 0 ≤ t := log_nonneg ((one_le_div hb₀).mpr hba)
  have ha_eq : a = b * exp t := by
    rw [exp_log (div_pos (lt_of_lt_of_le hb₀ hba) hb₀)]; field_simp [hb₀.ne']
  have hLa : 1 ≤ -log a := by
    have := (log_le_iff_le_exp (lt_of_lt_of_le hb₀ hba)).mpr ha; linarith
  have hlog_b : -log b = -log a + t := by
    rw [ha_eq, log_mul hb₀.ne' (exp_pos t).ne', log_exp]; ring
  rw [hlog_b]
  have hab_t : b * t ≤ a - b := by rw [ha_eq]; nlinarith [add_one_le_exp t]
  have h1 : b * t ≤ (a - b) * (-log a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (by linarith : 0 ≤ -log a)]
  linarith

/-- **Uniform entropy-weight absorption**: for `0 < a ≤ e⁻²` and `0 < b ≤ 1`,
`ζ(b) / (θ₁(a, b) + a θ₂(a, b)) ≤ logMeanAbsorptionFactor a`. -/
theorem entropyWeight_div_logarithmicMeanDeriv_le {a b : ℝ} (ha₀ : 0 < a) (ha : a ≤ exp (-2))
    (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    entropyWeight b / (logarithmicMeanDeriv₁ a b + a * logarithmicMeanDeriv₂ a b) ≤
      logMeanAbsorptionFactor a := by
  let D := logarithmicMeanDeriv₁ a b + a * logarithmicMeanDeriv₂ a b
  let L := -log a
  let V := 2 * a / logMeanBalanceBound a + 2 * (1 + exp 2) * a + 2 * a * (log a) ^ 2
  have hdb_pos : 0 < logMeanBalanceBound a := logMeanBalanceBound_pos a
  have hD_bal : logMeanBalanceBound a ≤ D := logarithmicMeanDeriv_balance ha₀ ha ha₀ hb₀
  have hD_pos : 0 < D := lt_of_lt_of_le hdb_pos hD_bal
  have hL_ge : 2 ≤ L := by have := (log_le_iff_le_exp ha₀).mpr ha; dsimp [L]; linarith
  have hV1_pos : 0 ≤ 2 * a / logMeanBalanceBound a := by positivity
  have hV2_pos : 0 ≤ 2 * (1 + exp 2) * a := by positivity
  have hV3_pos : 0 ≤ 2 * a * (log a) ^ 2 := by positivity
  have hsum_le : (a + b) / D ≤ V := by
    by_cases hba : b ≤ a
    · calc (a + b) / D ≤ (2 * a) / D := by gcongr; linarith
        _ ≤ 2 * a / logMeanBalanceBound a := by gcongr
        _ ≤ V := by linarith
    · have hab : a < b := not_le.mp hba
      by_cases hbe : b ≤ exp 2 * a
      · have hD_half : 1 / 2 ≤ D := by
          have hd1 := one_half_le_logarithmicMeanDeriv₁ ha₀ hab.le
          have hd2 := mul_nonneg ha₀.le (logarithmicMeanDeriv₂_nonneg a b)
          linarith
        calc (a + b) / D ≤ ((1 + exp 2) * a) / D := by gcongr; linarith
          _ ≤ ((1 + exp 2) * a) / (1 / 2) := by gcongr
          _ = 2 * (1 + exp 2) * a := by ring
          _ ≤ V := by linarith
      · have heb : exp 2 * a < b := not_le.mp hbe
        let v := log (b / a)
        have hv_gt2 : 2 < v := by
          rw [← log_exp 2]; exact log_lt_log (exp_pos 2) ((lt_div_iff₀ ha₀).mpr heb)
        have hv_le_L : v ≤ L := by
          dsimp [v, L]; rw [log_div hb₀.ne' ha₀.ne']; linarith [log_nonpos hb₀.le hb₁]
        have htheta1 : (b / a + 1) / (2 * v ^ 2) ≤ logarithmicMeanDeriv₁ a b := by
          rw [logarithmicMeanDeriv₁_of_pos_ne ha₀ hb₀ (ne_of_lt hab),
            show log (a / b) = -v by
              dsimp [v]; rw [log_div ha₀.ne' hb₀.ne', log_div hb₀.ne' ha₀.ne']; ring,
            show (log a - log b) ^ 2 = v ^ 2 by dsimp [v]; rw [log_div hb₀.ne' ha₀.ne']; ring]
          have hexp_v : exp v = b / a := exp_log (div_pos hb₀ ha₀)
          have hdiff : 3 + 2 * v ≤ exp v := three_add_two_mul_le_exp_of_two_le hv_gt2.le
          rw [div_le_div_iff₀ (by positivity) (pow_pos (by linarith) 2)]
          nlinarith [pow_pos (by linarith : 0 < v) 2]
        have hD_low : (a + b) / (2 * a * v ^ 2) ≤ D := by
          have hd2 := mul_nonneg ha₀.le (logarithmicMeanDeriv₂_nonneg a b)
          have heq : (a + b) / (2 * a * v ^ 2) = (b / a + 1) / (2 * v ^ 2) := by
            field_simp [ha₀.ne']; ring
          linarith
        calc (a + b) / D ≤ (a + b) / ((a + b) / (2 * a * v ^ 2)) := by gcongr
          _ = 2 * a * v ^ 2 := by field_simp [(by linarith : a + b ≠ 0)]
          _ ≤ 2 * a * (log a) ^ 2 := by
              have hsq : v ^ 2 ≤ (log a) ^ 2 := by
                rw [show (log a) ^ 2 = L ^ 2 by dsimp [L]; ring]
                exact pow_le_pow_left₀ (by linarith) hv_le_L 2
              gcongr
          _ ≤ V := by linarith
  have hb_le_V : b / D ≤ V := (div_le_div_of_nonneg_right (by linarith) hD_pos.le).trans hsum_le
  have hblog_le : b * (-log b) / D ≤ L * V := by
    by_cases hba : a ≤ b
    · have hlogb : -log b ≤ L := by dsimp [L]; linarith [log_le_log ha₀ hba]
      calc b * (-log b) / D ≤ (b * L) / D := by gcongr
        _ = L * (b / D) := by ring
        _ ≤ L * V := by gcongr
    · have hba_le : b ≤ a := (not_le.mp hba).le
      have hml := mul_neg_log_le_of_le hb₀ hba_le (ha.trans (exp_le_exp.mpr (by norm_num)))
      calc b * (-log b) / D ≤ (a * L) / D := by gcongr
        _ ≤ (a * L) / logMeanBalanceBound a := by gcongr
        _ = L * (a / logMeanBalanceBound a) := by ring
        _ ≤ L * (2 * a / logMeanBalanceBound a) := by gcongr; linarith
        _ ≤ L * V := by gcongr; linarith
  rw [entropyWeight_of_nonneg hb₀.le, logMeanAbsorptionFactor_of_pos ha₀,
    show b * (1 - log b) / D = b / D + b * (-log b) / D by ring]
  change b / D + b * (-log b) / D ≤ (1 + L) * V
  linarith

/-- Limit of the uniform absorption factor as `a ↓ 0`:
`Tendsto logMeanAbsorptionFactor (𝓝[>] 0) (𝓝 0)`. -/
theorem tendsto_logMeanAbsorption_zero :
    Tendsto logMeanAbsorptionFactor (𝓝[>] 0) (𝓝 0) := by
  have hneg : Tendsto (fun a : ℝ ↦ -log a) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hpow : ∀ n : ℕ, Tendsto (fun a : ℝ ↦ (-log a) ^ n * a) (𝓝[>] 0) (𝓝 0) := fun n ↦ by
    have hsub : (fun a : ℝ ↦ (-log a) ^ n * a) =ᶠ[𝓝[>] 0]
        fun a : ℝ ↦ (-log a) ^ n * exp (-(-log a)) := by
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      rw [neg_neg, exp_log ha]
    exact (tendsto_congr' hsub).mpr ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hneg)
  let upper : ℝ → ℝ := fun a ↦ (1 + (-log a)) *
    (8 * exp 1 * (a + (-log a) * a) + 2 * (1 + exp 2) * a + 2 * ((-log a) ^ 2 * a))
  have hupper_lim : Tendsto upper (𝓝[>] 0) (𝓝 0) := by
    have h0 := hpow 0; have h1 := hpow 1; have h2 := hpow 2; have h3 := hpow 3
    simp only [pow_zero, one_mul, pow_one] at h0 h1
    have hrew : upper = fun a : ℝ ↦
        (8 * exp 1 + 2 * (1 + exp 2)) * a + (16 * exp 1 + 2 * (1 + exp 2)) * ((-log a) * a) +
          (8 * exp 1 + 2) * ((-log a) ^ 2 * a) + 2 * ((-log a) ^ 3 * a) := by
      ext a; dsimp [upper]; ring
    rw [hrew]
    simpa using (((h0.const_mul (8 * exp 1 + 2 * (1 + exp 2))).add
      (h1.const_mul (16 * exp 1 + 2 * (1 + exp 2)))).add
      (h2.const_mul (8 * exp 1 + 2))).add (h3.const_mul 2)
  refine squeeze_zero' ?_ ?_ hupper_lim
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1)] with a ha
    exact logMeanAbsorptionFactor_nonneg (ha.2.le.trans (by linarith [exp_one_gt_d9]))
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1)] with a ha
    have ha0 : 0 < a := ha.1
    rw [logMeanAbsorptionFactor_of_pos ha0, logMeanBalanceBound_def,
      abs_of_nonpos (log_nonpos ha0.le ha.2.le)]
    dsimp [upper]
    rw [show 2 * a / (1 / (4 * exp 1 * (1 + -log a))) = 8 * exp 1 * (a + (-log a) * a) by
      field_simp; ring]
    exact le_of_eq (by ring)

/-- Quantitative lower bound for `Real.logarithmicMeanDeriv₂` when `b > 0` and `e² b ≤ a`:
`a / (2 b (log (a / b))²) ≤ θ₂(a, b)`. -/
theorem logarithmicMeanDeriv₂_ge_div_sq {a b : ℝ} (hb : 0 < b) (hab : exp 2 * b ≤ a) :
    a / (2 * b * (log (a / b)) ^ 2) ≤ logarithmicMeanDeriv₂ a b := by
  have ha : 0 < a := lt_of_lt_of_le (mul_pos (exp_pos 2) hb) hab
  have hba : b < a := by
    have he2 : 1 < exp 2 := one_lt_exp_iff.mpr (by norm_num)
    nlinarith
  let v := log (a / b)
  have hv_ge2 : 2 ≤ v := by
    rw [← log_exp 2]; exact log_le_log (exp_pos 2) ((le_div_iff₀ hb).mpr hab)
  have hv_pos : 0 < v := by linarith
  have hexp_v : exp v = a / b := exp_log (div_pos ha hb)
  have hhalf : a / (2 * b) ≤ a / b - 1 - v := by
    have hdiff := three_add_two_mul_le_exp_of_two_le hv_ge2
    rw [hexp_v] at hdiff
    have h1 : a / (2 * b) = (a / b) / 2 := by ring
    linarith
  rw [logarithmicMeanDeriv₂_of_pos_ne ha hb (ne_of_gt hba), log_div ha.ne' hb.ne',
    ← log_div ha.ne' hb.ne']
  change a / (2 * b * v ^ 2) ≤ (a / b - 1 - v) / v ^ 2
  have hmul_eq : a * v ^ 2 = (a / (2 * b)) * (2 * b * v ^ 2) := by field_simp [hb.ne']
  rw [div_le_div_iff₀ (by positivity) (pow_pos hv_pos 2), hmul_eq]
  exact mul_le_mul_of_nonneg_right hhalf (by positivity)

/-- Small-endpoint derivative lower bound: if `0 < m ≤ a ≤ 1` and `0 < b ≤ m * e⁻²`, then
`m / (2 * b * (log b) ^ 2) ≤ θ₂(a, b)`. -/
theorem logarithmicMeanDeriv₂_ge_of_small {m a b : ℝ} (hm : 0 < m) (hma : m ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 < b) (hbm : b ≤ m * exp (-2)) :
    m / (2 * b * (log b) ^ 2) ≤ logarithmicMeanDeriv₂ a b := by
  have he2b : exp 2 * b ≤ m := by
    rw [← le_div_iff₀' (exp_pos 2), div_eq_mul_inv, ← exp_neg]; exact hbm
  have hab : exp 2 * b ≤ a := he2b.trans hma
  have ha : 0 < a := lt_of_lt_of_le hm hma
  have hlog_ge2 : 2 ≤ log (a / b) := by
    rw [← log_exp 2]; exact log_le_log (exp_pos 2) ((le_div_iff₀ hb₀).mpr hab)
  have hlog_le : log (a / b) ≤ -log b := by
    rw [log_div ha.ne' hb₀.ne']; linarith [log_nonpos ha.le ha₁]
  have hsq : (log (a / b)) ^ 2 ≤ (log b) ^ 2 := by
    rw [show (log b) ^ 2 = (-log b) ^ 2 by ring]; exact pow_le_pow_left₀ (by linarith) hlog_le 2
  have h1 : m / (2 * b * (log b) ^ 2) ≤ a / (2 * b * (log (a / b)) ^ 2) :=
    div_le_div₀ (by positivity) hma (by positivity) (mul_le_mul_of_nonneg_left hsq (by positivity))
  exact h1.trans (logarithmicMeanDeriv₂_ge_div_sq hb₀ hab)

end EntropyAbsorption

/-! ### 6. Concrete Evaluation and Separation Witnesses -/

section Witnesses

/-- Diagonal evaluation `Real.logarithmicMean 1 1 = 1`. -/
theorem logarithmicMean_one_one : logarithmicMean 1 1 = 1 := logarithmicMean_self zero_le_one

/-- Exact evaluation `Real.logarithmicMean 1 (exp 1) = exp 1 - 1`. -/
theorem logarithmicMean_one_exp : logarithmicMean 1 (exp 1) = exp 1 - 1 := by
  have hne : (1 : ℝ) ≠ exp 1 := ne_of_lt (lt_trans (by norm_num) exp_one_gt_d9)
  rw [logarithmicMean_of_pos_ne one_pos (exp_pos 1) hne, log_one, log_exp]; ring

/-- Exact evaluation `Real.logarithmicMean 1 (exp 2) = (exp 2 - 1) / 2`. -/
theorem logarithmicMean_one_exp_two : logarithmicMean 1 (exp 2) = (exp 2 - 1) / 2 := by
  have hne : (1 : ℝ) ≠ exp 2 := ne_of_lt (one_lt_exp_iff.mpr (by norm_num))
  rw [logarithmicMean_of_pos_ne one_pos (exp_pos 2) hne, log_one, log_exp]; ring

/-- Strict geometric-mean separation witness at `(1, exp 2)`:
`√(1 * exp 2) < Real.logarithmicMean 1 (exp 2)`. -/
theorem sqrt_mul_lt_logarithmicMean_one_exp_two :
    √(1 * exp 2) < logarithmicMean 1 (exp 2) := by
  rw [logarithmicMean_one_exp_two, one_mul,
    show exp 2 = (exp 1) ^ 2 by rw [← exp_natCast_mul]; norm_num, sqrt_sq (exp_pos 1).le]
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  nlinarith

/-- Strict arithmetic-mean separation witness at `(1, exp 2)`:
`Real.logarithmicMean 1 (exp 2) < (1 + exp 2) / 2`. -/
theorem logarithmicMean_lt_add_div_two_one_exp_two :
    logarithmicMean 1 (exp 2) < (1 + exp 2) / 2 := by rw [logarithmicMean_one_exp_two]; linarith

/-- Exact evaluation `Real.logarithmicMeanDeriv₁ 1 (exp 1) = exp 1 - 2`. -/
theorem logarithmicMeanDeriv₁_one_exp : logarithmicMeanDeriv₁ 1 (exp 1) = exp 1 - 2 := by
  have hne : (1 : ℝ) ≠ exp 1 := ne_of_lt (lt_trans (by norm_num) exp_one_gt_d9)
  rw [logarithmicMeanDeriv₁_of_pos_ne one_pos (exp_pos 1) hne, one_div, log_inv, log_one, log_exp,
    div_one]; ring

/-- Exact evaluation `Real.logarithmicMeanDeriv₂ 1 (exp 1) = (exp 1)⁻¹`. -/
theorem logarithmicMeanDeriv₂_one_exp : logarithmicMeanDeriv₂ 1 (exp 1) = (exp 1)⁻¹ := by
  have hne : (1 : ℝ) ≠ exp 1 := ne_of_lt (lt_trans (by norm_num) exp_one_gt_d9)
  rw [logarithmicMeanDeriv₂_of_pos_ne one_pos (exp_pos 1) hne, one_div, log_inv, log_one, log_exp]
  ring

/-- Asymmetry witness for partial derivatives:
`Real.logarithmicMeanDeriv₁ 1 (exp 1) ≠ Real.logarithmicMeanDeriv₂ 1 (exp 1)`. -/
theorem logarithmicMeanDeriv₁_one_exp_ne_deriv₂ :
    logarithmicMeanDeriv₁ 1 (exp 1) ≠ logarithmicMeanDeriv₂ 1 (exp 1) := by
  rw [logarithmicMeanDeriv₁_one_exp, logarithmicMeanDeriv₂_one_exp]
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have hinv : (exp 1)⁻¹ < 0.4 := by rw [inv_lt_comm₀ (exp_pos 1) (by norm_num)]; linarith
  linarith

/-- Active witness satisfying all hypotheses of `Real.logarithmicMeanDeriv_balance`. -/
theorem logarithmicMeanDeriv_balance_witness :
    0 < exp (-2) ∧ exp (-2) ≤ exp (-2) ∧
      logMeanBalanceBound (exp (-2)) ≤
        logarithmicMeanDeriv₁ 1 (exp (-2)) + exp (-2) * logarithmicMeanDeriv₂ 1 (exp (-2)) :=
  ⟨exp_pos (-2), le_rfl, logarithmicMeanDeriv_balance (exp_pos (-2)) le_rfl one_pos (exp_pos (-2))⟩

/-- Active witness satisfying all hypotheses of `Real.entropyWeight_div_logarithmicMeanDeriv_le`. -/
theorem entropyWeight_absorption_witness :
    0 < exp (-2) ∧ exp (-2) ≤ exp (-2) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      entropyWeight 1 /
          (logarithmicMeanDeriv₁ (exp (-2)) 1 + exp (-2) * logarithmicMeanDeriv₂ (exp (-2)) 1) ≤
        logMeanAbsorptionFactor (exp (-2)) :=
  ⟨exp_pos (-2), le_rfl, one_pos, le_rfl,
    entropyWeight_div_logarithmicMeanDeriv_le (exp_pos (-2)) le_rfl one_pos le_rfl⟩

/-- Non-tautology sign separation witness for `Real.entropyWeight`:
`0 < entropyWeight 1` while `entropyWeight 4 < 0`. -/
theorem entropyWeight_pos_and_neg_witness : 0 < entropyWeight 1 ∧ entropyWeight 4 < 0 := by
  refine ⟨by simp, ?_⟩
  rw [entropyWeight_of_nonneg (by norm_num)]
  have h1 : 1 < log 4 := (lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  nlinarith

/-- Zero-boundary witness showing why `Real.logarithmicMean` is guarded outside `(0, ∞) × (0, ∞)`:
`Real.logarithmicMean 0 2 = 0 ≠ (0 - 2) / (Real.log 0 - Real.log 2)`. -/
theorem logarithmicMean_zero_boundary_witness :
    logarithmicMean 0 2 = 0 ∧ (0 - 2) / (log 0 - log 2) ≠ 0 := by
  refine ⟨logarithmicMean_of_nonpos_left le_rfl 2, ?_⟩
  rw [log_zero, zero_sub, zero_sub, neg_div_neg_eq]
  exact div_ne_zero (by norm_num) (log_pos one_lt_two).ne'

end Witnesses

end Real
