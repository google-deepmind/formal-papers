/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Real.LogarithmicMean
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Identric and Stolarsky One-Parameter Means

This module develops the real-analytic theory of the binary **identric mean**
`I(a, b) = (exp 1)⁻¹ * exp ((b * log b - a * log a) / (b - a))` and **Stolarsky's one-parameter
mean** `S_α(a, b)` on `(0, ∞) × (0, ∞)` (extended continuously by `a` on the diagonal `a = b` and
by `0` outside `(0, ∞) × (0, ∞)`).

## Main declarations

* `PaperLib.Real.identricMean`, `PaperLib.Real.stolarskyMean`: canonical definitions with explicit
  positivity guards against totalized division, logarithm, and power defaults, together with `_def`,
  `@[simp, grind =]` diagonal, boundary-guard, and `α = 0, 1` specialization APIs.
* `PaperLib.Real.identricMean_comm`, `PaperLib.Real.stolarskyMean_comm`,
  `PaperLib.Real.identricMean_pos`, `PaperLib.Real.identricMean_nonneg`,
  `PaperLib.Real.stolarskyMean_pos`, `PaperLib.Real.stolarskyMean_nonneg`,
  `PaperLib.Real.identricMean_smul`, `PaperLib.Real.stolarskyMean_smul`: symmetry, positivity,
  nonnegativity, and positive `1`-homogeneity.
* `PaperLib.Real.stolarskyMean_rpow_sub_one`, `PaperLib.Real.stolarskyMean_rpow_sub_one_mul`,
  `PaperLib.Real.stolarskyMean_rpow_sub_one_mul'`, `PaperLib.Real.stolarskyMean_zero_mul_sub_log`,
  `PaperLib.Real.stolarskyMean_zero_inv_mul`, `PaperLib.Real.log_identricMean`,
  `PaperLib.Real.identricMean_log_add_one_mul`, `PaperLib.Real.stolarskyMean_one_log_add_one_mul`:
  mean-value divided-difference characterizations across all parameter regimes.
* `PaperLib.Real.stolarskyMean_two`, `PaperLib.Real.stolarskyMean_neg_one`,
  `PaperLib.Real.stolarskyMean_one_half`: exact identifications with the arithmetic mean, geometric
  mean, and power mean of order `1 / 2`.
* `PaperLib.Real.identricMean_eq_exp_integral`, `PaperLib.Real.log_identricMean_eq_integral`,
  `PaperLib.Real.stolarskyMean_rpow_sub_one_eq_integral`, `PaperLib.Real.stolarskyMean_eq_integral`:
  affine-segment integral representations.
* `PaperLib.Real.min_lt_logarithmicMean`, `PaperLib.Real.logarithmicMean_lt_max`,
  `PaperLib.Real.min_lt_identricMean`, `PaperLib.Real.identricMean_lt_max`,
  `PaperLib.Real.min_le_identricMean`, `PaperLib.Real.identricMean_le_max`,
  `PaperLib.Real.min_lt_stolarskyMean`, `PaperLib.Real.stolarskyMean_lt_max`,
  `PaperLib.Real.min_le_stolarskyMean`, `PaperLib.Real.stolarskyMean_le_max`: strict and non-strict
  mean betweenness bounds.
* `PaperLib.Real.identricMean_strictMonoOn_left`, `PaperLib.Real.identricMean_strictMonoOn_right`,
  `PaperLib.Real.identricMean_mono`, `PaperLib.Real.stolarskyMean_strictMonoOn_left`,
  `PaperLib.Real.stolarskyMean_strictMonoOn_right`, `PaperLib.Real.stolarskyMean_mono`:
  coordinatewise strict monotonicity on `(0, ∞)` and joint weak monotonicity on
  `[0, ∞) × [0, ∞)`.
* `PaperLib.Real.continuousAt_identricMean`, `PaperLib.Real.continuousOn_identricMean`,
  `PaperLib.Real.tendsto_identricMean_self`, `PaperLib.Real.continuousAt_stolarskyMean`,
  `PaperLib.Real.continuousOn_stolarskyMean`, `PaperLib.Real.tendsto_stolarskyMean_self`: joint
  continuity on `(0, ∞) × (0, ∞)` across the diagonal and diagonal limit convergence.
* Concrete evaluations: `PaperLib.Real.identricMean_one_exp`,
  `PaperLib.Real.stolarskyMean_neg_one_one_four`, `PaperLib.Real.stolarskyMean_one_half_one_four`,
  `PaperLib.Real.stolarskyMean_two_one_four`, and `PaperLib.Real.stolarskyMean_one_four_separation`.

## References

* Zarif O. Ibragimov, Farrukh Mukhammadiev, *On functions whose mean value abscissas are
  Stolarsky means of endpoints*, arXiv:2109.04199 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Real
open scoped Topology Interval

namespace PaperLib.Real

/-! ### 1. Core Definitions and Basic Algebraic API -/

section Defs

/-- The binary **identric mean** of `a` and `b`, defined on `(0, ∞) × (0, ∞)` by
`(exp 1)⁻¹ * exp ((b * log b - a * log a) / (b - a))` for `a ≠ b` and `a` for `a = b`, and
extended by `0` whenever `a ≤ 0` or `b ≤ 0`. -/
noncomputable def identricMean (a b : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then
    if a = b then a else (exp 1)⁻¹ * exp ((b * log b - a * log a) / (b - a))
  else 0

/-- Definitional expansion of `PaperLib.Real.identricMean`. -/
theorem identricMean_def (a b : ℝ) :
    identricMean a b =
      if 0 < a ∧ 0 < b then
        if a = b then a else (exp 1)⁻¹ * exp ((b * log b - a * log a) / (b - a))
      else 0 := by rfl

/-- On the diagonal `0 ≤ a`, `PaperLib.Real.identricMean a a = a`. -/
@[simp, grind =] theorem identricMean_self {a : ℝ} (ha : 0 ≤ a) :
    identricMean a a = a := by
  rw [identricMean_def]
  rcases eq_or_lt_of_le ha with rfl | hpos <;> simp [*]

/-- Outside the positive quadrant on the left, `PaperLib.Real.identricMean a b = 0`. -/
@[simp, grind =] theorem identricMean_of_nonpos_left {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    identricMean a b = 0 := by
  simp [identricMean_def, not_lt.mpr ha]

/-- Outside the positive quadrant on the right, `PaperLib.Real.identricMean a b = 0`. -/
@[simp, grind =] theorem identricMean_of_nonpos_right (a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    identricMean a b = 0 := by
  simp [identricMean_def, not_lt.mpr hb]

/-- Off-diagonal formula for `PaperLib.Real.identricMean` on `(0, ∞) × (0, ∞)`. -/
theorem identricMean_of_pos_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    identricMean a b = (exp 1)⁻¹ * exp ((b * log b - a * log a) / (b - a)) := by
  simp [identricMean_def, ha, hb, hab]

/-- Exponential-difference off-diagonal form for `PaperLib.Real.identricMean` on `(0, ∞) × (0, ∞)`.
-/
theorem identricMean_of_pos_ne_exp_sub_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    identricMean a b = exp ((b * log b - a * log a) / (b - a) - 1) := by
  rw [identricMean_of_pos_ne ha hb hab, ← exp_neg, ← exp_add, neg_add_eq_sub]

/-- **Stolarsky's one-parameter mean** `S_α(a, b)` of order `α : ℝ`, defined on `(0, ∞) × (0, ∞)`
by `a` when `a = b`, `Real.logarithmicMean a b` when `α = 0`, `PaperLib.Real.identricMean a b` when
`α = 1`, and `((b ^ α - a ^ α) / (α * (b - a))) ^ (1 / (α - 1))` when `α ∉ {0, 1}`, and
extended by `0` whenever `a ≤ 0` or `b ≤ 0`. -/
noncomputable def stolarskyMean (α a b : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then
    if a = b then a
    else if α = 0 then logarithmicMean a b
    else if α = 1 then identricMean a b
    else ((b ^ α - a ^ α) / (α * (b - a))) ^ (1 / (α - 1))
  else 0

/-- Definitional expansion of `PaperLib.Real.stolarskyMean`. -/
theorem stolarskyMean_def (α a b : ℝ) :
    stolarskyMean α a b =
      if 0 < a ∧ 0 < b then
        if a = b then a
        else if α = 0 then logarithmicMean a b
        else if α = 1 then identricMean a b
        else ((b ^ α - a ^ α) / (α * (b - a))) ^ (1 / (α - 1))
      else 0 := by rfl

/-- On the diagonal `0 ≤ a`, `PaperLib.Real.stolarskyMean α a a = a`. -/
@[simp, grind =] theorem stolarskyMean_self (α : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    stolarskyMean α a a = a := by
  rw [stolarskyMean_def]
  rcases eq_or_lt_of_le ha with rfl | hpos <;> simp [*]

/-- Outside the positive quadrant on the left, `PaperLib.Real.stolarskyMean α a b = 0`. -/
@[simp, grind =] theorem stolarskyMean_of_nonpos_left (α : ℝ) {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    stolarskyMean α a b = 0 := by
  simp [stolarskyMean_def, not_lt.mpr ha]

/-- Outside the positive quadrant on the right, `PaperLib.Real.stolarskyMean α a b = 0`. -/
@[simp, grind =] theorem stolarskyMean_of_nonpos_right (α a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    stolarskyMean α a b = 0 := by
  simp [stolarskyMean_def, not_lt.mpr hb]

/-- At parameter `α = 0`, `PaperLib.Real.stolarskyMean 0 a b = Real.logarithmicMean a b` everywhere
on `ℝ × ℝ`. -/
@[simp, grind =] theorem stolarskyMean_zero (a b : ℝ) :
    stolarskyMean 0 a b = logarithmicMean a b := by
  by_cases h : 0 < a ∧ 0 < b
  · by_cases hab : a = b
    · subst hab; simp [stolarskyMean_def, h.1, logarithmicMean_self h.1.le]
    · simp [stolarskyMean_def, h.1, h.2, hab]
  · rcases not_and_or.mp h with ha | hb
    · rw [stolarskyMean_of_nonpos_left 0 (not_lt.mp ha),
        logarithmicMean_of_nonpos_left (not_lt.mp ha)]
    · rw [stolarskyMean_of_nonpos_right 0 a (not_lt.mp hb),
        logarithmicMean_of_nonpos_right a (not_lt.mp hb)]

/-- At parameter `α = 1`, `PaperLib.Real.stolarskyMean 1 a b = Real.identricMean a b` everywhere on
`ℝ × ℝ`. -/
@[simp, grind =] theorem stolarskyMean_one (a b : ℝ) :
    stolarskyMean 1 a b = identricMean a b := by
  by_cases h : 0 < a ∧ 0 < b
  · by_cases hab : a = b
    · subst hab; simp [stolarskyMean_def, h.1, identricMean_self h.1.le]
    · simp [stolarskyMean_def, h.1, h.2, hab]
  · rcases not_and_or.mp h with ha | hb
    · rw [stolarskyMean_of_nonpos_left 1 (not_lt.mp ha),
        identricMean_of_nonpos_left (not_lt.mp ha)]
    · rw [stolarskyMean_of_nonpos_right 1 a (not_lt.mp hb),
        identricMean_of_nonpos_right a (not_lt.mp hb)]

/-- Off-diagonal formula for `PaperLib.Real.stolarskyMean` when `α ≠ 0`, `α ≠ 1`, and `a, b > 0`
with `a ≠ b`. -/
theorem stolarskyMean_of_pos_ne {α a b : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    stolarskyMean α a b = ((b ^ α - a ^ α) / (α * (b - a))) ^ (1 / (α - 1)) := by
  simp [stolarskyMean_def, ha, hb, hab, hα0, hα1]

/-- Off-diagonal formula for `PaperLib.Real.stolarskyMean 0 a b` on `(0, ∞) × (0, ∞)` using `(b - a)
/ (log b - log a)`. -/
theorem stolarskyMean_zero_of_pos_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    stolarskyMean 0 a b = (b - a) / (log b - log a) := by
  rw [stolarskyMean_zero, logarithmicMean_of_pos_ne ha hb hab, ← neg_sub b a,
    ← neg_sub (log b) (log a), neg_div_neg_eq]

end Defs

/-! ### 2. Symmetry, Positivity, Homogeneity, and Mean-Value Equations -/

section Algebraic

private lemma div_rpow_sub_div_mul_pos {α a b : ℝ} (hα0 : α ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    0 < (b ^ α - a ^ α) / (α * (b - a)) := by
  wlog hlt : a < b generalizing a b
  · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
    have hswap := this hb ha hab.symm hgt
    have heq : (b ^ α - a ^ α) / (α * (b - a)) = (a ^ α - b ^ α) / (α * (a - b)) := by
      rw [← neg_sub a b, ← neg_sub (a ^ α) (b ^ α), mul_neg, neg_div_neg_eq]
    rwa [heq]
  · rcases lt_or_gt_of_ne hα0 with hαneg | hαpos
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (rpow_lt_rpow_of_neg ha hlt hαneg))
        (mul_neg_of_neg_of_pos hαneg (sub_pos.mpr hlt))
    · exact div_pos (sub_pos.mpr (rpow_lt_rpow ha.le hlt hαpos))
        (mul_pos hαpos (sub_pos.mpr hlt))

/-- `PaperLib.Real.identricMean` is symmetric in its two arguments on all of `ℝ × ℝ`. -/
theorem identricMean_comm (a b : ℝ) : identricMean a b = identricMean b a := by
  by_cases h : 0 < a ∧ 0 < b
  · by_cases hab : a = b
    · subst hab; simp [h.1.le]
    · rw [identricMean_of_pos_ne h.1 h.2 hab, identricMean_of_pos_ne h.2 h.1 (Ne.symm hab),
        ← neg_sub (a * log a) (b * log b), ← neg_sub a b, neg_div_neg_eq]
  · rcases not_and_or.mp h with ha | hb
    · rw [identricMean_of_nonpos_left (not_lt.mp ha),
        identricMean_of_nonpos_right b (not_lt.mp ha)]
    · rw [identricMean_of_nonpos_right a (not_lt.mp hb),
        identricMean_of_nonpos_left (not_lt.mp hb)]

/-- `PaperLib.Real.stolarskyMean α` is symmetric in its two arguments on all of `ℝ × ℝ`. -/
theorem stolarskyMean_comm (α a b : ℝ) : stolarskyMean α a b = stolarskyMean α b a := by
  by_cases hα0 : α = 0
  · subst hα0; simp [logarithmicMean_comm]
  by_cases hα1 : α = 1
  · subst hα1; simp [identricMean_comm]
  by_cases h : 0 < a ∧ 0 < b
  · by_cases hab : a = b
    · subst hab; simp [h.1.le]
    · rw [stolarskyMean_of_pos_ne hα0 hα1 h.1 h.2 hab,
        stolarskyMean_of_pos_ne hα0 hα1 h.2 h.1 (Ne.symm hab),
        ← neg_sub (a ^ α) (b ^ α), ← neg_sub a b, mul_neg, neg_div_neg_eq]
  · rcases not_and_or.mp h with ha | hb
    · rw [stolarskyMean_of_nonpos_left α (not_lt.mp ha),
        stolarskyMean_of_nonpos_right α b (not_lt.mp ha)]
    · rw [stolarskyMean_of_nonpos_right α a (not_lt.mp hb),
        stolarskyMean_of_nonpos_left α (not_lt.mp hb)]

/-- Strict positivity of `PaperLib.Real.identricMean a b` whenever `a > 0` and `b > 0`. -/
theorem identricMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < identricMean a b := by
  by_cases hab : a = b
  · subst hab; simpa [ha.le]
  · rw [identricMean_of_pos_ne ha hb hab]; positivity

/-- Nonnegativity of `PaperLib.Real.identricMean` everywhere on `ℝ × ℝ`. -/
theorem identricMean_nonneg (a b : ℝ) : 0 ≤ identricMean a b := by
  by_cases h : 0 < a ∧ 0 < b
  · exact (identricMean_pos h.1 h.2).le
  · rcases not_and_or.mp h with ha | hb
    · rw [identricMean_of_nonpos_left (not_lt.mp ha)]
    · rw [identricMean_of_nonpos_right a (not_lt.mp hb)]

/-- Strict positivity of `PaperLib.Real.stolarskyMean α a b` whenever `a > 0` and `b > 0`. -/
theorem stolarskyMean_pos (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < stolarskyMean α a b := by
  by_cases hα0 : α = 0
  · subst hα0; simpa using logarithmicMean_pos ha hb
  by_cases hα1 : α = 1
  · subst hα1; simpa using identricMean_pos ha hb
  by_cases hab : a = b
  · subst hab; simpa [ha.le]
  · rw [stolarskyMean_of_pos_ne hα0 hα1 ha hb hab]
    exact rpow_pos_of_pos (div_rpow_sub_div_mul_pos hα0 ha hb hab) _

/-- Nonnegativity of `PaperLib.Real.stolarskyMean α` everywhere on `ℝ × ℝ`. -/
theorem stolarskyMean_nonneg (α a b : ℝ) : 0 ≤ stolarskyMean α a b := by
  by_cases h : 0 < a ∧ 0 < b
  · exact (stolarskyMean_pos α h.1 h.2).le
  · rcases not_and_or.mp h with ha | hb
    · rw [stolarskyMean_of_nonpos_left α (not_lt.mp ha)]
    · rw [stolarskyMean_of_nonpos_right α a (not_lt.mp hb)]

/-- Positive homogeneity of degree `1` for `PaperLib.Real.identricMean`. -/
theorem identricMean_smul {c a b : ℝ} (hc : 0 ≤ c) :
    identricMean (c * a) (c * b) = c * identricMean a b := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · by_cases hab : a = b
      · subst hab; simp [ha.le, (mul_pos hcpos ha).le]
      · have hcab : c * a ≠ c * b := fun h ↦ hab (mul_left_cancel₀ hcpos.ne' h)
        rw [identricMean_of_pos_ne (mul_pos hcpos ha) (mul_pos hcpos hb) hcab,
          identricMean_of_pos_ne ha hb hab, log_mul hcpos.ne' hb.ne', log_mul hcpos.ne' ha.ne']
        have harg : (c * b * (log c + log b) - c * a * (log c + log a)) / (c * b - c * a) =
            log c + (b * log b - a * log a) / (b - a) := by
          have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
          field_simp [hcpos.ne', hba]; ring
        rw [harg, exp_add, exp_log hcpos]; ring
    · have hb' : b ≤ 0 := not_lt.mp hb
      rw [identricMean_of_nonpos_right _ (mul_nonpos_of_nonneg_of_nonpos hcpos.le hb'),
        identricMean_of_nonpos_right _ hb', mul_zero]
  · have ha' : a ≤ 0 := not_lt.mp ha
    rw [identricMean_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hcpos.le ha'),
      identricMean_of_nonpos_left ha', mul_zero]

/-- Positive homogeneity of degree `1` for `PaperLib.Real.stolarskyMean α`. -/
theorem stolarskyMean_smul {α c a b : ℝ} (hc : 0 ≤ c) :
    stolarskyMean α (c * a) (c * b) = c * stolarskyMean α a b := by
  by_cases hα0 : α = 0
  · subst hα0; simp [logarithmicMean_smul hc]
  by_cases hα1 : α = 1
  · subst hα1; simp [identricMean_smul hc]
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · by_cases hab : a = b
      · subst hab; simp [ha.le, (mul_pos hcpos ha).le]
      · have hcab : c * a ≠ c * b := fun h ↦ hab (mul_left_cancel₀ hcpos.ne' h)
        have hbase := div_rpow_sub_div_mul_pos hα0 ha hb hab
        rw [stolarskyMean_of_pos_ne hα0 hα1 (mul_pos hcpos ha) (mul_pos hcpos hb) hcab,
          stolarskyMean_of_pos_ne hα0 hα1 ha hb hab, mul_rpow hcpos.le hb.le,
          mul_rpow hcpos.le ha.le]
        have hquo : (c ^ α * b ^ α - c ^ α * a ^ α) / (α * (c * b - c * a)) =
            c ^ (α - 1) * ((b ^ α - a ^ α) / (α * (b - a))) := by
          rw [show α - 1 = α + (-1) by ring, rpow_add hcpos, rpow_neg_one]
          have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
          field_simp [hcpos.ne', hα0, hba]
        have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
        rw [hquo, mul_rpow (rpow_nonneg hcpos.le _) hbase.le,
          ← rpow_mul hcpos.le, mul_one_div_cancel hα1', rpow_one]
    · have hb' : b ≤ 0 := not_lt.mp hb
      rw [stolarskyMean_of_nonpos_right _ _ (mul_nonpos_of_nonneg_of_nonpos hcpos.le hb'),
        stolarskyMean_of_nonpos_right _ _ hb', mul_zero]
  · have ha' : a ≤ 0 := not_lt.mp ha
    rw [stolarskyMean_of_nonpos_left _ (mul_nonpos_of_nonneg_of_nonpos hcpos.le ha'),
      stolarskyMean_of_nonpos_left _ ha', mul_zero]

/-- Mean-value abscissa identity for `α ∉ {0, 1}` off the diagonal:
`0 < (b ^ α - a ^ α) / (α * (b - a))` and
`(stolarskyMean α a b) ^ (α - 1) = (b ^ α - a ^ α) / (α * (b - a))`. -/
theorem stolarskyMean_rpow_sub_one {α a b : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (ha : 0 < a)
    (hb : 0 < b) (hab : a ≠ b) :
    0 < (b ^ α - a ^ α) / (α * (b - a)) ∧
      (stolarskyMean α a b) ^ (α - 1) = (b ^ α - a ^ α) / (α * (b - a)) := by
  have hpos := div_rpow_sub_div_mul_pos hα0 ha hb hab
  refine ⟨hpos, ?_⟩
  rw [stolarskyMean_of_pos_ne hα0 hα1 ha hb hab, ← rpow_mul hpos.le,
    one_div_mul_cancel (sub_ne_zero.mpr hα1), rpow_one]

/-- Ratio-free mean-value divided-difference identity for `α ∉ {0, 1}` on all of
`(0, ∞) × (0, ∞)`: `α * (b - a) * (stolarskyMean α a b) ^ (α - 1) = b ^ α - a ^ α`. -/
theorem stolarskyMean_rpow_sub_one_mul {α a b : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (ha : 0 < a)
    (hb : 0 < b) :
    α * (b - a) * (stolarskyMean α a b) ^ (α - 1) = b ^ α - a ^ α := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [(stolarskyMean_rpow_sub_one hα0 hα1 ha hb hab).2]
    have hden : α * (b - a) ≠ 0 := mul_ne_zero hα0 (sub_ne_zero.mpr (Ne.symm hab))
    exact mul_div_cancel₀ _ hden

/-- Symmetrized factor order of `PaperLib.Real.stolarskyMean_rpow_sub_one_mul`:
`(stolarskyMean α a b) ^ (α - 1) * (α * (b - a)) = b ^ α - a ^ α`. -/
theorem stolarskyMean_rpow_sub_one_mul' {α a b : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (ha : 0 < a)
    (hb : 0 < b) :
    (stolarskyMean α a b) ^ (α - 1) * (α * (b - a)) = b ^ α - a ^ α := by
  rw [mul_comm, stolarskyMean_rpow_sub_one_mul hα0 hα1 ha hb]

/-- Quotient product identity at `α = 0`:
`stolarskyMean 0 a b * (log b - log a) = b - a` for all `a, b > 0`. -/
theorem stolarskyMean_zero_mul_sub_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    stolarskyMean 0 a b * (log b - log a) = b - a := by
  rw [stolarskyMean_zero, logarithmicMean_comm]
  exact logarithmicMean_mul_sub_log hb ha

/-- Inverse divided-difference identity at `α = 0`:
`(b - a) * (stolarskyMean 0 a b)⁻¹ = log b - log a` for all `a, b > 0`. -/
theorem stolarskyMean_zero_inv_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) * (stolarskyMean 0 a b)⁻¹ = log b - log a := by
  have hpos : stolarskyMean 0 a b ≠ 0 := (stolarskyMean_pos 0 ha hb).ne'
  rw [← stolarskyMean_zero_mul_sub_log ha hb, mul_comm (stolarskyMean 0 a b) _,
    mul_assoc, mul_inv_cancel₀ hpos, mul_one]

/-- Logarithmic identity for `PaperLib.Real.identricMean` off the diagonal:
`log (identricMean a b) + 1 = (b * log b - a * log a) / (b - a)` for `a, b > 0`, `a ≠ b`. -/
theorem log_identricMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    log (identricMean a b) + 1 = (b * log b - a * log a) / (b - a) := by
  rw [identricMean_of_pos_ne_exp_sub_one ha hb hab, log_exp]
  ring

/-- Ratio-free divided-difference identity for `PaperLib.Real.identricMean` on all of `(0, ∞) × (0,
∞)`: `(b - a) * (log (identricMean a b) + 1) = b * log b - a * log a`. -/
theorem identricMean_log_add_one_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) * (log (identricMean a b) + 1) = b * log b - a * log a := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [log_identricMean ha hb hab, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hab))]

/-- Ratio-free divided-difference identity at `α = 1` on all of `(0, ∞) × (0, ∞)`:
`(b - a) * (log (stolarskyMean 1 a b) + 1) = b * log b - a * log a`. -/
theorem stolarskyMean_one_log_add_one_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) * (log (stolarskyMean 1 a b) + 1) = b * log b - a * log a := by
  simpa using identricMean_log_add_one_mul ha hb

end Algebraic

/-! ### 3. Special Parameter Values -/

section SpecialValues

/-- At `α = 2`, `PaperLib.Real.stolarskyMean 2 a b = (a + b) / 2` (arithmetic mean) for `a, b > 0`.
-/
theorem stolarskyMean_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    stolarskyMean 2 a b = (a + b) / 2 := by
  by_cases hab : a = b
  · subst hab; simp [ha.le]
  · have hmul := stolarskyMean_rpow_sub_one_mul (by norm_num : (2 : ℝ) ≠ 0)
      (by norm_num : (2 : ℝ) ≠ 1) ha hb
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    norm_num at hmul
    have hsq : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
    rw [hsq] at hmul
    have heq : 2 * stolarskyMean 2 a b = a + b := by
      apply mul_left_cancel₀ hba
      linarith
    linarith

/-- At `α = -1`, `PaperLib.Real.stolarskyMean (-1) a b = √(a * b)` (geometric mean) for `a, b > 0`.
-/
theorem stolarskyMean_neg_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    stolarskyMean (-1) a b = √(a * b) := by
  by_cases hab : a = b
  · subst hab; simp [ha.le, sqrt_mul_self ha.le]
  · rw [stolarskyMean_of_pos_ne (by norm_num) (by norm_num) ha hb hab]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hbase : (b ^ (-1 : ℝ) - a ^ (-1 : ℝ)) / ((-1 : ℝ) * (b - a)) = (a * b)⁻¹ := by
      rw [rpow_neg_one, rpow_neg_one]
      field_simp [ha.ne', hb.ne', hba]; ring
    have hexp : (1 : ℝ) / ((-1 : ℝ) - 1) = -(1 / 2) := by norm_num
    rw [hbase, hexp, rpow_neg (inv_nonneg.mpr (mul_pos ha hb).le), inv_rpow (mul_pos ha hb).le,
      inv_inv, sqrt_eq_rpow]

/-- At `α = 1 / 2`, `PaperLib.Real.stolarskyMean (1 / 2) a b = ((√a + √b) / 2) ^ 2` (power mean of
order `1 / 2`) for `a, b > 0`. -/
theorem stolarskyMean_one_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    stolarskyMean (1 / 2) a b = ((√a + √b) / 2) ^ 2 := by
  by_cases hab : a = b
  · subst hab; simp [ha.le]
  · rw [stolarskyMean_of_pos_ne (by norm_num) (by norm_num) ha hb hab]
    have hsqrt_pos : 0 < √a + √b := by positivity
    have hdiff_ne : √b - √a ≠ 0 := by
      intro h
      have hsq : √b = √a := sub_eq_zero.mp h
      exact hab ((sqrt_inj ha.le hb.le).mp hsq.symm)
    have hba_eq : b - a = (√b - √a) * (√b + √a) := by
      have hsq : (√b - √a) * (√b + √a) = (√b) ^ 2 - (√a) ^ 2 := by ring
      rw [hsq, sq_sqrt hb.le, sq_sqrt ha.le]
    have hbase : (b ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (b - a)) =
        2 / (√a + √b) := by
      rw [← sqrt_eq_rpow, ← sqrt_eq_rpow, hba_eq]
      field_simp [hdiff_ne, hsqrt_pos.ne']
      ring
    have hexp : (1 : ℝ) / ((1 / 2 : ℝ) - 1) = (-2 : ℤ) := by norm_num
    rw [hbase, hexp, rpow_intCast, zpow_neg, zpow_two, ← sq, ← inv_pow, inv_div]

end SpecialValues

/-! ### 4. Affine-Segment Integral Representations -/

section IntegralRep

private lemma affine_pos_on_Icc {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (1 - t) * a + t * b := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hm : min a b ≤ (1 - t) * a + t * b := by
    calc min a b = (1 - t) * min a b + t * min a b := by ring
      _ ≤ (1 - t) * a + t * b := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left a b) ht1)
          (mul_le_mul_of_nonneg_left (min_le_right a b) ht0)
  exact lt_of_lt_of_le (lt_min ha hb) hm

private lemma continuousOn_affine_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun t : ℝ ↦ log ((1 - t) * a + t * b)) (Icc 0 1) :=
  fun t ht ↦ ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * a + s * b).continuousAt.log
    (affine_pos_on_Icc ha hb ht).ne').continuousWithinAt

private lemma continuousOn_affine_rpow {α a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun t : ℝ ↦ ((1 - t) * a + t * b) ^ (α - 1)) (Icc 0 1) := by
  intro t ht
  exact ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * a + s * b).continuousAt.rpow_const
    (Or.inl (affine_pos_on_Icc ha hb ht).ne')).continuousWithinAt

/-- Affine-segment integral representation of `log (Real.identricMean a b)` on `(0, ∞) × (0, ∞)`:
`log (identricMean a b) = ∫ t in 0..1, log ((1 - t) * a + t * b)`. -/
theorem log_identricMean_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (identricMean a b) = ∫ t in (0 : ℝ)..1, log ((1 - t) * a + t * b) := by
  by_cases hab : a = b
  · subst hab
    have hconst : (fun t : ℝ ↦ log ((1 - t) * a + t * a)) = fun _ ↦ log a := by
      ext t; congr 1; ring
    simp [ha.le, hconst]
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hderiv : ∀ t ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun s : ℝ ↦
            (((1 - s) * a + s * b) * log ((1 - s) * a + s * b) - ((1 - s) * a + s * b)) /
              (b - a))
          (log ((1 - t) * a + t * b)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hu_pos : 0 < (1 - t) * a + t * b := affine_pos_on_Icc ha hb ht
      have hu : HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (b - a) t := by
        have hrew : (fun s : ℝ ↦ (1 - s) * a + s * b) = fun s : ℝ ↦ (b - a) * s + a := by
          ext s; ring
        rw [hrew]
        simpa using ((hasDerivAt_id t).const_mul (b - a)).add_const a
      have hmul_log : HasDerivAt (fun x : ℝ ↦ x * log x - x) (log ((1 - t) * a + t * b))
          ((1 - t) * a + t * b) :=
        ((hasDerivAt_mul_log hu_pos.ne').sub (hasDerivAt_id _)).congr_deriv (by ring)
      have hcomp := (hmul_log.comp t hu).div_const (b - a)
      refine hcomp.congr_deriv ?_
      field_simp [hba]
    have hint : IntervalIntegrable (fun t : ℝ ↦ log ((1 - t) * a + t * b)) volume 0 1 :=
      (continuousOn_affine_log ha hb).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [sub_self, zero_mul, sub_zero, one_mul, zero_add, add_zero]
    have hlog := log_identricMean ha hb hab
    have hcalc : (b * log b - b) / (b - a) - (a * log a - a) / (b - a) =
        (b * log b - a * log a) / (b - a) - 1 := by
      field_simp [hba]; ring
    linarith

/-- Affine-segment exponential integral representation of `PaperLib.Real.identricMean` on
`(0, ∞) × (0, ∞)`. -/
theorem identricMean_eq_exp_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    identricMean a b = exp (∫ t in (0 : ℝ)..1, log ((1 - t) * a + t * b)) := by
  rw [← log_identricMean_eq_integral ha hb, exp_log (identricMean_pos ha hb)]

/-- Affine-segment power integral representation for `(stolarskyMean α a b) ^ (α - 1)` when
`α ∉ {0, 1}` and `a, b > 0`. -/
theorem stolarskyMean_rpow_sub_one_eq_integral {α a b : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (ha : 0 < a) (hb : 0 < b) :
    (stolarskyMean α a b) ^ (α - 1) = ∫ t in (0 : ℝ)..1, ((1 - t) * a + t * b) ^ (α - 1) := by
  by_cases hab : a = b
  · subst hab
    have hconst : (fun t : ℝ ↦ ((1 - t) * a + t * a) ^ (α - 1)) = fun _ ↦ a ^ (α - 1) := by
      ext t; congr 1; ring
    simp [ha.le, hconst]
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hderiv : ∀ t ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun s : ℝ ↦ (((1 - s) * a + s * b) ^ α) / (α * (b - a)))
          (((1 - t) * a + t * b) ^ (α - 1)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hu_pos : 0 < (1 - t) * a + t * b := affine_pos_on_Icc ha hb ht
      have hu : HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (b - a) t := by
        have hrew : (fun s : ℝ ↦ (1 - s) * a + s * b) = fun s : ℝ ↦ (b - a) * s + a := by
          ext s; ring
        rw [hrew]
        simpa using ((hasDerivAt_id t).const_mul (b - a)).add_const a
      have hrp : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * ((1 - t) * a + t * b) ^ (α - 1))
          ((1 - t) * a + t * b) := hasDerivAt_rpow_const (Or.inl hu_pos.ne')
      have hcomp := (hrp.comp t hu).div_const (α * (b - a))
      refine hcomp.congr_deriv ?_
      field_simp [hα0, hba]
    have hint : IntervalIntegrable (fun t : ℝ ↦ ((1 - t) * a + t * b) ^ (α - 1)) volume 0 1 :=
      (continuousOn_affine_rpow (α := α) ha hb).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [sub_self, zero_mul, sub_zero, one_mul, zero_add, add_zero]
    rw [(stolarskyMean_rpow_sub_one hα0 hα1 ha hb hab).2, sub_div]

/-- Affine-segment integral representation of `PaperLib.Real.stolarskyMean α a b` when `α ∉ {0, 1}`
and `a, b > 0`. -/
theorem stolarskyMean_eq_integral {α a b : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (ha : 0 < a)
    (hb : 0 < b) :
    stolarskyMean α a b =
      (∫ t in (0 : ℝ)..1, ((1 - t) * a + t * b) ^ (α - 1)) ^ (1 / (α - 1)) := by
  have hpos := stolarskyMean_pos α ha hb
  rw [← stolarskyMean_rpow_sub_one_eq_integral hα0 hα1 ha hb, ← rpow_mul hpos.le,
    mul_one_div_cancel (sub_ne_zero.mpr hα1), rpow_one]

end IntegralRep

/-! ### 5. Betweenness, Coordinatewise Monotonicity, and Joint Continuity -/

section BoundsAndContinuity

private lemma continuousOn_rpow_pair_local {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun t : ℝ ↦ a ^ t * b ^ (1 - t)) (Icc 0 1) :=
  ((continuous_const.rpow continuous_id fun _ ↦ Or.inl ha.ne').mul
    (continuous_const.rpow (continuous_const.sub continuous_id)
      fun _ ↦ Or.inl hb.ne')).continuousOn

/-- Strict lower bound for `Real.logarithmicMean`: `min a b < logarithmicMean a b` whenever
`a, b > 0` and `a ≠ b`. -/
theorem min_lt_logarithmicMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    min a b < logarithmicMean a b := by
  rw [logarithmicMean_eq_integral ha.le hb.le]
  have hm_pos : 0 < min a b := lt_min ha hb
  have hconst : min a b = ∫ _ in (0 : ℝ)..1, min a b := by simp
  rw [hconst]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    continuousOn_const (continuousOn_rpow_pair_local ha hb) ?_ ?_
  · intro t ht
    calc min a b = (min a b) ^ t * (min a b) ^ (1 - t) := by
          rw [← rpow_add hm_pos, add_sub_cancel, rpow_one]
      _ ≤ a ^ t * b ^ (1 - t) := mul_le_mul
          (rpow_le_rpow hm_pos.le (min_le_left a b) ht.1.le)
          (rpow_le_rpow hm_pos.le (min_le_right a b) (sub_nonneg.mpr ht.2))
          (rpow_nonneg hm_pos.le _) (rpow_nonneg ha.le _)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hprod : (min a b) ^ 2 < a * b := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [min_eq_left hlt.le]; nlinarith
      · rw [min_eq_right hlt.le]; nlinarith
    have hsqrt : min a b < √(a * b) := by
      rw [← sqrt_sq hm_pos.le]
      exact sqrt_lt_sqrt (sq_nonneg _) hprod
    have heq : a ^ (1 / 2 : ℝ) * b ^ (1 - (1 / 2 : ℝ)) = √(a * b) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← mul_rpow ha.le hb.le, ← sqrt_eq_rpow]
    rw [heq]
    exact hsqrt

/-- Strict upper bound for `Real.logarithmicMean`: `logarithmicMean a b < max a b` whenever
`a, b > 0` and `a ≠ b`. -/
theorem logarithmicMean_lt_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    logarithmicMean a b < max a b := by
  rw [logarithmicMean_eq_integral ha.le hb.le]
  have hM_pos : 0 < max a b := lt_max_of_lt_left ha
  have hconst : max a b = ∫ _ in (0 : ℝ)..1, max a b := by simp
  rw [hconst]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_rpow_pair_local ha hb) continuousOn_const ?_ ?_
  · intro t ht
    calc a ^ t * b ^ (1 - t) ≤ (max a b) ^ t * (max a b) ^ (1 - t) := mul_le_mul
          (rpow_le_rpow ha.le (le_max_left a b) ht.1.le)
          (rpow_le_rpow hb.le (le_max_right a b) (sub_nonneg.mpr ht.2))
          (rpow_nonneg hb.le _) (rpow_nonneg hM_pos.le _)
      _ = max a b := by rw [← rpow_add hM_pos, add_sub_cancel, rpow_one]
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hprod : a * b < (max a b) ^ 2 := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [max_eq_right hlt.le]; nlinarith
      · rw [max_eq_left hlt.le]; nlinarith
    have hsqrt : √(a * b) < max a b := by
      rw [← sqrt_sq hM_pos.le]
      exact sqrt_lt_sqrt (mul_pos ha hb).le hprod
    have heq : a ^ (1 / 2 : ℝ) * b ^ (1 - (1 / 2 : ℝ)) = √(a * b) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← mul_rpow ha.le hb.le, ← sqrt_eq_rpow]
    rw [heq]
    exact hsqrt

/-- Strict lower bound for `PaperLib.Real.identricMean`: `min a b < identricMean a b` whenever
`a, b > 0` and `a ≠ b`. -/
theorem min_lt_identricMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    min a b < identricMean a b := by
  have hm_pos : 0 < min a b := lt_min ha hb
  rw [← log_lt_log_iff hm_pos (identricMean_pos ha hb), log_identricMean_eq_integral ha hb]
  have hconst : log (min a b) = ∫ _ in (0 : ℝ)..1, log (min a b) := by simp
  rw [hconst]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    continuousOn_const (continuousOn_affine_log ha hb) ?_ ?_
  · intro t ht
    refine log_le_log hm_pos ?_
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc min a b = (1 - t) * min a b + t * min a b := by ring
      _ ≤ (1 - t) * a + t * b := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left a b) ht1)
          (mul_le_mul_of_nonneg_left (min_le_right a b) ht.1.le)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    refine log_lt_log hm_pos ?_
    have hmid : min a b < (a + b) / 2 := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [min_eq_left hlt.le]; linarith
      · rw [min_eq_right hlt.le]; linarith
    linarith [show (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring]

/-- Strict upper bound for `PaperLib.Real.identricMean`: `identricMean a b < max a b` whenever
`a, b > 0` and `a ≠ b`. -/
theorem identricMean_lt_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    identricMean a b < max a b := by
  have hM_pos : 0 < max a b := lt_max_of_lt_left ha
  rw [← log_lt_log_iff (identricMean_pos ha hb) hM_pos, log_identricMean_eq_integral ha hb]
  have hconst : log (max a b) = ∫ _ in (0 : ℝ)..1, log (max a b) := by simp
  rw [hconst]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_affine_log ha hb) continuousOn_const ?_ ?_
  · intro t ht
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    refine log_le_log (affine_pos_on_Icc ha hb ⟨ht.1.le, ht.2⟩) ?_
    calc (1 - t) * a + t * b ≤ (1 - t) * max a b + t * max a b := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left a b) ht1)
          (mul_le_mul_of_nonneg_left (le_max_right a b) ht.1.le)
      _ = max a b := by ring
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    refine log_lt_log (affine_pos_on_Icc ha hb ⟨by norm_num, by norm_num⟩) ?_
    have hmid : (a + b) / 2 < max a b := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [max_eq_right hlt.le]; linarith
      · rw [max_eq_left hlt.le]; linarith
    linarith [show (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring]

/-- Lower bound for `PaperLib.Real.identricMean` on `[0, ∞) × [0, ∞)`: `min a b ≤ identricMean a b`.
-/
theorem min_le_identricMean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ identricMean a b := by
  by_cases hap : 0 < a
  · by_cases hbp : 0 < b
    · by_cases hab : a = b
      · subst hab; simp [ha]
      · exact (min_lt_identricMean hap hbp hab).le
    · rw [le_antisymm (not_lt.mp hbp) hb]; simp [min_eq_right ha]
  · rw [le_antisymm (not_lt.mp hap) ha]; simp [min_eq_left hb]

/-- Upper bound for `PaperLib.Real.identricMean` on `[0, ∞) × [0, ∞)`: `identricMean a b ≤ max a b`.
-/
theorem identricMean_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    identricMean a b ≤ max a b := by
  by_cases hap : 0 < a
  · by_cases hbp : 0 < b
    · by_cases hab : a = b
      · subst hab; simp [ha]
      · exact (identricMean_lt_max hap hbp hab).le
    · rw [le_antisymm (not_lt.mp hbp) hb]; simp [le_max_of_le_left ha]
  · rw [le_antisymm (not_lt.mp hap) ha]; simp [le_max_of_le_right hb]

/-- Strict lower bound for `PaperLib.Real.stolarskyMean α`: `min a b < stolarskyMean α a b` whenever
`a, b > 0` and `a ≠ b`. -/
theorem min_lt_stolarskyMean (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    min a b < stolarskyMean α a b := by
  by_cases hα0 : α = 0
  · subst hα0; simpa using min_lt_logarithmicMean ha hb hab
  by_cases hα1 : α = 1
  · subst hα1; simpa using min_lt_identricMean ha hb hab
  have hm_pos : 0 < min a b := lt_min ha hb
  have hs_pos : 0 < stolarskyMean α a b := stolarskyMean_pos α ha hb
  have hmid : min a b < (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b := by
    have h0 : min a b < (a + b) / 2 := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [min_eq_left hlt.le]; linarith
      · rw [min_eq_right hlt.le]; linarith
    linarith [show (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring]
  have hle_seg : ∀ t ∈ Ioc (0 : ℝ) 1, min a b ≤ (1 - t) * a + t * b := fun t ht ↦ by
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc min a b = (1 - t) * min a b + t * min a b := by ring
      _ ≤ (1 - t) * a + t * b := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left a b) ht1)
          (mul_le_mul_of_nonneg_left (min_le_right a b) ht.1.le)
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hα1) with hlt1 | hgt1
  · have hint : (stolarskyMean α a b) ^ (α - 1) < (min a b) ^ (α - 1) := by
      rw [stolarskyMean_rpow_sub_one_eq_integral hα0 hα1 ha hb,
        show (min a b) ^ (α - 1) = ∫ _ in (0 : ℝ)..1, (min a b) ^ (α - 1) by simp]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (continuousOn_affine_rpow (α := α) ha hb) continuousOn_const ?_ ?_
      · intro t ht
        exact rpow_le_rpow_of_nonpos hm_pos (hle_seg t ht) hlt1.le
      · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rpow_lt_rpow_of_neg hm_pos hmid hlt1⟩
    exact (rpow_lt_rpow_iff_of_neg hs_pos hm_pos hlt1).mp hint
  · have hint : (min a b) ^ (α - 1) < (stolarskyMean α a b) ^ (α - 1) := by
      rw [stolarskyMean_rpow_sub_one_eq_integral hα0 hα1 ha hb,
        show (min a b) ^ (α - 1) = ∫ _ in (0 : ℝ)..1, (min a b) ^ (α - 1) by simp]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        continuousOn_const (continuousOn_affine_rpow (α := α) ha hb) ?_ ?_
      · intro t ht
        exact rpow_le_rpow hm_pos.le (hle_seg t ht) hgt1.le
      · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rpow_lt_rpow hm_pos.le hmid hgt1⟩
    exact (rpow_lt_rpow_iff hm_pos.le hs_pos.le hgt1).mp hint

/-- Strict upper bound for `PaperLib.Real.stolarskyMean α`: `stolarskyMean α a b < max a b` whenever
`a, b > 0` and `a ≠ b`. -/
theorem stolarskyMean_lt_max (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    stolarskyMean α a b < max a b := by
  by_cases hα0 : α = 0
  · subst hα0; simpa using logarithmicMean_lt_max ha hb hab
  by_cases hα1 : α = 1
  · subst hα1; simpa using identricMean_lt_max ha hb hab
  have hM_pos : 0 < max a b := lt_max_of_lt_left ha
  have hs_pos : 0 < stolarskyMean α a b := stolarskyMean_pos α ha hb
  have hmid : (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b < max a b := by
    have h0 : (a + b) / 2 < max a b := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [max_eq_right hlt.le]; linarith
      · rw [max_eq_left hlt.le]; linarith
    linarith [show (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring]
  have hle_seg : ∀ t ∈ Ioc (0 : ℝ) 1, (1 - t) * a + t * b ≤ max a b := fun t ht ↦ by
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc (1 - t) * a + t * b ≤ (1 - t) * max a b + t * max a b := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left a b) ht1)
          (mul_le_mul_of_nonneg_left (le_max_right a b) ht.1.le)
      _ = max a b := by ring
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hα1) with hlt1 | hgt1
  · have hint : (max a b) ^ (α - 1) < (stolarskyMean α a b) ^ (α - 1) := by
      rw [stolarskyMean_rpow_sub_one_eq_integral hα0 hα1 ha hb,
        show (max a b) ^ (α - 1) = ∫ _ in (0 : ℝ)..1, (max a b) ^ (α - 1) by simp]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        continuousOn_const (continuousOn_affine_rpow (α := α) ha hb) ?_ ?_
      · intro t ht
        exact rpow_le_rpow_of_nonpos (affine_pos_on_Icc ha hb ⟨ht.1.le, ht.2⟩) (hle_seg t ht)
          hlt1.le
      · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          rpow_lt_rpow_of_neg (affine_pos_on_Icc ha hb ⟨by norm_num, by norm_num⟩) hmid hlt1⟩
    exact (rpow_lt_rpow_iff_of_neg hM_pos hs_pos hlt1).mp hint
  · have hint : (stolarskyMean α a b) ^ (α - 1) < (max a b) ^ (α - 1) := by
      rw [stolarskyMean_rpow_sub_one_eq_integral hα0 hα1 ha hb,
        show (max a b) ^ (α - 1) = ∫ _ in (0 : ℝ)..1, (max a b) ^ (α - 1) by simp]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (continuousOn_affine_rpow (α := α) ha hb) continuousOn_const ?_ ?_
      · intro t ht
        exact rpow_le_rpow (affine_pos_on_Icc ha hb ⟨ht.1.le, ht.2⟩).le (hle_seg t ht) hgt1.le
      · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          rpow_lt_rpow (affine_pos_on_Icc ha hb ⟨by norm_num, by norm_num⟩).le hmid hgt1⟩
    exact (rpow_lt_rpow_iff hs_pos.le hM_pos.le hgt1).mp hint

/-- Lower bound for `PaperLib.Real.stolarskyMean α` on `[0, ∞) × [0, ∞)`: `min a b ≤ stolarskyMean α
a b`. -/
theorem min_le_stolarskyMean (α : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ stolarskyMean α a b := by
  by_cases hap : 0 < a
  · by_cases hbp : 0 < b
    · by_cases hab : a = b
      · subst hab; simp [ha]
      · exact (min_lt_stolarskyMean α hap hbp hab).le
    · rw [le_antisymm (not_lt.mp hbp) hb]; simp [min_eq_right ha]
  · rw [le_antisymm (not_lt.mp hap) ha]; simp [min_eq_left hb]

/-- Upper bound for `PaperLib.Real.stolarskyMean α` on `[0, ∞) × [0, ∞)`: `stolarskyMean α a b ≤ max
a b`. -/
theorem stolarskyMean_le_max (α : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    stolarskyMean α a b ≤ max a b := by
  by_cases hap : 0 < a
  · by_cases hbp : 0 < b
    · by_cases hab : a = b
      · subst hab; simp [ha]
      · exact (stolarskyMean_lt_max α hap hbp hab).le
    · rw [le_antisymm (not_lt.mp hbp) hb]; simp [le_max_of_le_left ha]
  · rw [le_antisymm (not_lt.mp hap) ha]; simp [le_max_of_le_right hb]

/-- Strict monotonicity of `a ↦ Real.identricMean a b` on `(0, ∞)` for fixed `b > 0`. -/
theorem identricMean_strictMonoOn_left {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun a ↦ identricMean a b) (Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  dsimp only
  rw [← log_lt_log_iff (identricMean_pos ha₁ hb) (identricMean_pos ha₂ hb),
    log_identricMean_eq_integral ha₁ hb, log_identricMean_eq_integral ha₂ hb]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_affine_log ha₁ hb) (continuousOn_affine_log ha₂ hb) ?_ ?_
  · intro t ht
    refine log_le_log (affine_pos_on_Icc ha₁ hb ⟨ht.1.le, ht.2⟩) ?_
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    gcongr
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using log_lt_log ha₁ hlt⟩

/-- Strict monotonicity of `b ↦ Real.identricMean a b` on `(0, ∞)` for fixed `a > 0`. -/
theorem identricMean_strictMonoOn_right {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun b ↦ identricMean a b) (Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  dsimp only
  rw [identricMean_comm a b₁, identricMean_comm a b₂]
  exact identricMean_strictMonoOn_left ha hb₁ hb₂ hlt

/-- Joint weak monotonicity of `PaperLib.Real.identricMean` on `[0, ∞) × [0, ∞)`. -/
theorem identricMean_mono {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    identricMean a₁ b₁ ≤ identricMean a₂ b₂ := by
  by_cases ha₁p : 0 < a₁
  · by_cases hb₁p : 0 < b₁
    · have ha₂p : 0 < a₂ := lt_of_lt_of_le ha₁p ha
      have hb₂p : 0 < b₂ := lt_of_lt_of_le hb₁p hb
      calc identricMean a₁ b₁ ≤ identricMean a₂ b₁ :=
            (identricMean_strictMonoOn_left hb₁p).monotoneOn ha₁p ha₂p ha
        _ ≤ identricMean a₂ b₂ :=
            (identricMean_strictMonoOn_right ha₂p).monotoneOn hb₁p hb₂p hb
    · rw [le_antisymm (not_lt.mp hb₁p) hb₁, identricMean_of_nonpos_right a₁ le_rfl]
      exact identricMean_nonneg a₂ b₂
  · rw [le_antisymm (not_lt.mp ha₁p) ha₁, identricMean_of_nonpos_left le_rfl b₁]
    exact identricMean_nonneg a₂ b₂

private lemma logarithmicMean_strictMonoOn_left {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun a ↦ logarithmicMean a b) (Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  dsimp only
  rw [logarithmicMean_eq_integral ha₁.le hb.le, logarithmicMean_eq_integral ha₂.le hb.le]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_rpow_pair_local ha₁ hb) (continuousOn_rpow_pair_local ha₂ hb) ?_ ?_
  · intro t ht
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow ha₁.le hlt.le ht.1.le)
      (rpow_nonneg hb.le _)
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simpa using hlt

/-- Strict monotonicity of `a ↦ Real.stolarskyMean α a b` on `(0, ∞)` for fixed `b > 0`. -/
theorem stolarskyMean_strictMonoOn_left (α : ℝ) {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun a ↦ stolarskyMean α a b) (Ioi 0) := by
  by_cases hα0 : α = 0
  · subst hα0
    intro a₁ ha₁ a₂ ha₂ hlt
    simpa using logarithmicMean_strictMonoOn_left hb ha₁ ha₂ hlt
  by_cases hα1 : α = 1
  · subst hα1
    intro a₁ ha₁ a₂ ha₂ hlt
    simpa using identricMean_strictMonoOn_left hb ha₁ ha₂ hlt
  intro a₁ ha₁ a₂ ha₂ hlt
  dsimp only
  have hs₁ : 0 < stolarskyMean α a₁ b := stolarskyMean_pos α ha₁ hb
  have hs₂ : 0 < stolarskyMean α a₂ b := stolarskyMean_pos α ha₂ hb
  have hle_seg : ∀ t ∈ Ioc (0 : ℝ) 1, (1 - t) * a₁ + t * b ≤ (1 - t) * a₂ + t * b := fun t ht ↦ by
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    gcongr
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hα1) with hlt1 | hgt1
  · have hint : (stolarskyMean α a₂ b) ^ (α - 1) < (stolarskyMean α a₁ b) ^ (α - 1) := by
      rw [stolarskyMean_rpow_sub_one_eq_integral hα0 hα1 ha₂ hb,
        stolarskyMean_rpow_sub_one_eq_integral hα0 hα1 ha₁ hb]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (continuousOn_affine_rpow (α := α) ha₂ hb)
        (continuousOn_affine_rpow (α := α) ha₁ hb) ?_ ?_
      · intro t ht
        exact rpow_le_rpow_of_nonpos (affine_pos_on_Icc ha₁ hb ⟨ht.1.le, ht.2⟩) (hle_seg t ht)
          hlt1.le
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using rpow_lt_rpow_of_neg ha₁ hlt hlt1⟩
    exact (rpow_lt_rpow_iff_of_neg hs₂ hs₁ hlt1).mp hint
  · have hint : (stolarskyMean α a₁ b) ^ (α - 1) < (stolarskyMean α a₂ b) ^ (α - 1) := by
      rw [stolarskyMean_rpow_sub_one_eq_integral hα0 hα1 ha₁ hb,
        stolarskyMean_rpow_sub_one_eq_integral hα0 hα1 ha₂ hb]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (continuousOn_affine_rpow (α := α) ha₁ hb)
        (continuousOn_affine_rpow (α := α) ha₂ hb) ?_ ?_
      · intro t ht
        exact rpow_le_rpow (affine_pos_on_Icc ha₁ hb ⟨ht.1.le, ht.2⟩).le (hle_seg t ht) hgt1.le
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using rpow_lt_rpow ha₁.le hlt hgt1⟩
    exact (rpow_lt_rpow_iff hs₁.le hs₂.le hgt1).mp hint

/-- Strict monotonicity of `b ↦ Real.stolarskyMean α a b` on `(0, ∞)` for fixed `a > 0`. -/
theorem stolarskyMean_strictMonoOn_right (α : ℝ) {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun b ↦ stolarskyMean α a b) (Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  dsimp only
  rw [stolarskyMean_comm α a b₁, stolarskyMean_comm α a b₂]
  exact stolarskyMean_strictMonoOn_left α ha hb₁ hb₂ hlt

/-- Joint weak monotonicity of `PaperLib.Real.stolarskyMean α` on `[0, ∞) × [0, ∞)`. -/
theorem stolarskyMean_mono (α : ℝ) {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    stolarskyMean α a₁ b₁ ≤ stolarskyMean α a₂ b₂ := by
  by_cases ha₁p : 0 < a₁
  · by_cases hb₁p : 0 < b₁
    · have ha₂p : 0 < a₂ := lt_of_lt_of_le ha₁p ha
      have hb₂p : 0 < b₂ := lt_of_lt_of_le hb₁p hb
      calc stolarskyMean α a₁ b₁ ≤ stolarskyMean α a₂ b₁ :=
            (stolarskyMean_strictMonoOn_left α hb₁p).monotoneOn ha₁p ha₂p ha
        _ ≤ stolarskyMean α a₂ b₂ :=
            (stolarskyMean_strictMonoOn_right α ha₂p).monotoneOn hb₁p hb₂p hb
    · rw [le_antisymm (not_lt.mp hb₁p) hb₁, stolarskyMean_of_nonpos_right α a₁ le_rfl]
      exact stolarskyMean_nonneg α a₂ b₂
  · rw [le_antisymm (not_lt.mp ha₁p) ha₁, stolarskyMean_of_nonpos_left α le_rfl b₁]
    exact stolarskyMean_nonneg α a₂ b₂

/-- Joint continuity of `Function.uncurry Real.identricMean` at every point `(a₀, b₀)` of
`(0, ∞) × (0, ∞)` (including across the diagonal `a₀ = b₀`). -/
theorem continuousAt_identricMean {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    ContinuousAt (Function.uncurry identricMean) (a₀, b₀) := by
  by_cases hab : a₀ = b₀
  · subst hab
    rw [ContinuousAt, Function.uncurry_apply_pair, identricMean_self ha₀.le]
    have hU : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (a₀, a₀) :=
      (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ha₀, ha₀⟩
    have hmin : Tendsto (fun p : ℝ × ℝ ↦ min p.1 p.2) (𝓝 (a₀, a₀)) (𝓝 a₀) := by
      have h : ContinuousAt (fun p : ℝ × ℝ ↦ min p.1 p.2) (a₀, a₀) :=
        continuous_fst.continuousAt.min continuous_snd.continuousAt
      simpa [min_self] using h.tendsto
    have hmax : Tendsto (fun p : ℝ × ℝ ↦ max p.1 p.2) (𝓝 (a₀, a₀)) (𝓝 a₀) := by
      have h : ContinuousAt (fun p : ℝ × ℝ ↦ max p.1 p.2) (a₀, a₀) :=
        continuous_fst.continuousAt.max continuous_snd.continuousAt
      simpa [max_self] using h.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
    · filter_upwards [hU] with p hp
      exact min_le_identricMean hp.1.le hp.2.le
    · filter_upwards [hU] with p hp
      exact identricMean_le_max hp.1.le hp.2.le
  · let V : Set (ℝ × ℝ) := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' {(0 : ℝ)}ᶜ)
    have hV_open : IsOpen V :=
      (isOpen_Ioi.prod isOpen_Ioi).inter
        (isOpen_compl_singleton.preimage (continuous_fst.sub continuous_snd))
    have hV_mem : V ∈ 𝓝 (a₀, b₀) := hV_open.mem_nhds ⟨⟨ha₀, hb₀⟩, sub_ne_zero.mpr hab⟩
    have heq : (fun p : ℝ × ℝ ↦
        (exp 1)⁻¹ * exp ((p.2 * log p.2 - p.1 * log p.1) / (p.2 - p.1))) =ᶠ[𝓝 (a₀, b₀)]
        Function.uncurry identricMean := by
      filter_upwards [hV_mem] with p hp
      exact (identricMean_of_pos_ne hp.1.1 hp.1.2 (sub_ne_zero.mp hp.2)).symm
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦
        (exp 1)⁻¹ * exp ((p.2 * log p.2 - p.1 * log p.1) / (p.2 - p.1))) (a₀, b₀) := by
      have hlog1 : ContinuousAt (fun p : ℝ × ℝ ↦ log p.1) (a₀, b₀) :=
        ContinuousAt.comp (f := Prod.fst) (g := log) (continuousAt_log ha₀.ne')
          continuous_fst.continuousAt
      have hlog2 : ContinuousAt (fun p : ℝ × ℝ ↦ log p.2) (a₀, b₀) :=
        ContinuousAt.comp (f := Prod.snd) (g := log) (continuousAt_log hb₀.ne')
          continuous_snd.continuousAt
      refine continuousAt_const.mul (ContinuousAt.rexp (ContinuousAt.div ?_ ?_ ?_))
      · exact (continuous_snd.continuousAt.mul hlog2).sub
          (continuous_fst.continuousAt.mul hlog1)
      · exact continuous_snd.continuousAt.sub continuous_fst.continuousAt
      · exact sub_ne_zero.mpr (Ne.symm hab)
    exact hcont.congr heq

/-- Joint continuity of `Function.uncurry Real.identricMean` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_identricMean :
    ContinuousOn (Function.uncurry identricMean) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨a, b⟩ hp
  exact (continuousAt_identricMean hp.1 hp.2).continuousWithinAt

/-- Diagonal limit for `PaperLib.Real.identricMean`: `identricMean a₀ b → a₀` as `b → a₀` for `a₀ >
0`. -/
theorem tendsto_identricMean_self {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto (fun b ↦ identricMean a₀ b) (𝓝 a₀) (𝓝 a₀) := by
  have hcomp : ContinuousAt (fun b ↦ Function.uncurry identricMean (a₀, b)) a₀ :=
    (continuousAt_identricMean ha₀ ha₀).comp (continuousAt_const.prodMk continuousAt_id)
  simpa [identricMean_self ha₀.le] using hcomp.tendsto

/-- Joint continuity of `Function.uncurry (Real.stolarskyMean α)` at every point `(a₀, b₀)` of
`(0, ∞) × (0, ∞)` (including across the diagonal `a₀ = b₀`). -/
theorem continuousAt_stolarskyMean (α : ℝ) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    ContinuousAt (Function.uncurry (stolarskyMean α)) (a₀, b₀) := by
  by_cases hα0 : α = 0
  · subst hα0
    have heq : Function.uncurry (stolarskyMean 0) = Function.uncurry logarithmicMean := by
      ext p; exact stolarskyMean_zero p.1 p.2
    rw [heq]
    exact continuousOn_logarithmicMean.continuousAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ha₀, hb₀⟩)
  by_cases hα1 : α = 1
  · subst hα1
    have heq : Function.uncurry (stolarskyMean 1) = Function.uncurry identricMean := by
      ext p; exact stolarskyMean_one p.1 p.2
    rw [heq]
    exact continuousAt_identricMean ha₀ hb₀
  by_cases hab : a₀ = b₀
  · subst hab
    rw [ContinuousAt, Function.uncurry_apply_pair, stolarskyMean_self α ha₀.le]
    have hU : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (a₀, a₀) :=
      (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ha₀, ha₀⟩
    have hmin : Tendsto (fun p : ℝ × ℝ ↦ min p.1 p.2) (𝓝 (a₀, a₀)) (𝓝 a₀) := by
      have h : ContinuousAt (fun p : ℝ × ℝ ↦ min p.1 p.2) (a₀, a₀) :=
        continuous_fst.continuousAt.min continuous_snd.continuousAt
      simpa [min_self] using h.tendsto
    have hmax : Tendsto (fun p : ℝ × ℝ ↦ max p.1 p.2) (𝓝 (a₀, a₀)) (𝓝 a₀) := by
      have h : ContinuousAt (fun p : ℝ × ℝ ↦ max p.1 p.2) (a₀, a₀) :=
        continuous_fst.continuousAt.max continuous_snd.continuousAt
      simpa [max_self] using h.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
    · filter_upwards [hU] with p hp
      exact min_le_stolarskyMean α hp.1.le hp.2.le
    · filter_upwards [hU] with p hp
      exact stolarskyMean_le_max α hp.1.le hp.2.le
  · let V : Set (ℝ × ℝ) := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' {(0 : ℝ)}ᶜ)
    have hV_open : IsOpen V :=
      (isOpen_Ioi.prod isOpen_Ioi).inter
        (isOpen_compl_singleton.preimage (continuous_fst.sub continuous_snd))
    have hV_mem : V ∈ 𝓝 (a₀, b₀) := hV_open.mem_nhds ⟨⟨ha₀, hb₀⟩, sub_ne_zero.mpr hab⟩
    have heq : (fun p : ℝ × ℝ ↦
        ((p.2 ^ α - p.1 ^ α) / (α * (p.2 - p.1))) ^ (1 / (α - 1))) =ᶠ[𝓝 (a₀, b₀)]
        Function.uncurry (stolarskyMean α) := by
      filter_upwards [hV_mem] with p hp
      exact (stolarskyMean_of_pos_ne hα0 hα1 hp.1.1 hp.1.2 (sub_ne_zero.mp hp.2)).symm
    have hbase_pos : 0 < (b₀ ^ α - a₀ ^ α) / (α * (b₀ - a₀)) :=
      div_rpow_sub_div_mul_pos hα0 ha₀ hb₀ hab
    have hbase : ContinuousAt (fun p : ℝ × ℝ ↦
        (p.2 ^ α - p.1 ^ α) / (α * (p.2 - p.1))) (a₀, b₀) := by
      refine ContinuousAt.div ?_ ?_ (mul_ne_zero hα0 (sub_ne_zero.mpr (Ne.symm hab)))
      · exact (continuous_snd.continuousAt.rpow_const (Or.inl hb₀.ne')).sub
          (continuous_fst.continuousAt.rpow_const (Or.inl ha₀.ne'))
      · exact continuousAt_const.mul (continuous_snd.continuousAt.sub continuous_fst.continuousAt)
    exact (hbase.rpow_const (Or.inl hbase_pos.ne')).congr heq

/-- Joint continuity of `Function.uncurry (Real.stolarskyMean α)` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_stolarskyMean (α : ℝ) :
    ContinuousOn (Function.uncurry (stolarskyMean α)) (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨a, b⟩ hp
  exact (continuousAt_stolarskyMean α hp.1 hp.2).continuousWithinAt

/-- Diagonal limit for `PaperLib.Real.stolarskyMean α`: `stolarskyMean α a₀ b → a₀` as `b → a₀` for
`a₀ > 0`. -/
theorem tendsto_stolarskyMean_self (α : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto (fun b ↦ stolarskyMean α a₀ b) (𝓝 a₀) (𝓝 a₀) := by
  have hcomp : ContinuousAt (fun b ↦ Function.uncurry (stolarskyMean α) (a₀, b)) a₀ :=
    (continuousAt_stolarskyMean α ha₀ ha₀).comp (continuousAt_const.prodMk continuousAt_id)
  simpa [stolarskyMean_self α ha₀.le] using hcomp.tendsto

end BoundsAndContinuity

/-! ### 6. Concrete Evaluation and Separation Witnesses -/

section Witnesses

/-- Exact evaluation `PaperLib.Real.identricMean 1 (exp 1) = exp (1 / (exp 1 - 1))`. -/
theorem identricMean_one_exp : identricMean 1 (exp 1) = exp (1 / (exp 1 - 1)) := by
  have he_gt : (1 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have hne : (1 : ℝ) ≠ exp 1 := ne_of_lt he_gt
  rw [identricMean_of_pos_ne_exp_sub_one one_pos (exp_pos 1) hne, log_one, log_exp,
    mul_one, mul_zero, sub_zero]
  congr 1
  field_simp [sub_ne_zero.mpr (ne_of_gt he_gt)]
  ring

/-- Exact evaluation `PaperLib.Real.stolarskyMean (-1) 1 4 = 2`. -/
theorem stolarskyMean_neg_one_one_four : stolarskyMean (-1) 1 4 = 2 := by
  rw [stolarskyMean_neg_one (by norm_num) (by norm_num), one_mul,
    show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- Exact evaluation `PaperLib.Real.stolarskyMean (1 / 2) 1 4 = 9 / 4`. -/
theorem stolarskyMean_one_half_one_four : stolarskyMean (1 / 2) 1 4 = 9 / 4 := by
  rw [stolarskyMean_one_half (by norm_num) (by norm_num), sqrt_one,
    show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num

/-- Exact evaluation `PaperLib.Real.stolarskyMean 2 1 4 = 5 / 2`. -/
theorem stolarskyMean_two_one_four : stolarskyMean 2 1 4 = 5 / 2 := by
  rw [stolarskyMean_two (by norm_num) (by norm_num)]
  norm_num

/-- Strict separation witness at `(1, 4)`:
`S_{-1}(1, 4) < S_{1/2}(1, 4) < S_2(1, 4)`. -/
theorem stolarskyMean_one_four_separation :
    stolarskyMean (-1) 1 4 < stolarskyMean (1 / 2) 1 4 ∧
      stolarskyMean (1 / 2) 1 4 < stolarskyMean 2 1 4 := by
  rw [stolarskyMean_neg_one_one_four, stolarskyMean_one_half_one_four, stolarskyMean_two_one_four]
  norm_num

-- Zero-boundary guard witness for `PaperLib.Real.identricMean`:
-- `identricMean 0 2 = 0 ≠ (exp 1)⁻¹ * exp ((2 * log 2 - 0 * log 0) / (2 - 0))`.
private theorem identricMean_zero_boundary_witness :
    identricMean 0 2 = 0 ∧
      (exp 1)⁻¹ * exp ((2 * log 2 - 0 * log 0) / (2 - 0)) ≠ 0 :=
  ⟨identricMean_of_nonpos_left le_rfl 2, by positivity⟩

-- Zero-boundary guard witness for `PaperLib.Real.stolarskyMean`:
-- `stolarskyMean 2 0 2 = 0 ≠ (((2 : ℝ) ^ (2 : ℝ) - (0 : ℝ) ^ (2 : ℝ)) / (2 * (2 - 0))) ^
-- (1 / (2 - 1 : ℝ))`.
private theorem stolarskyMean_zero_boundary_witness :
    stolarskyMean 2 0 2 = 0 ∧
      (((2 : ℝ) ^ (2 : ℝ) - (0 : ℝ) ^ (2 : ℝ)) / (2 * (2 - 0))) ^ (1 / (2 - 1 : ℝ)) ≠ 0 := by
  refine ⟨stolarskyMean_of_nonpos_left 2 le_rfl 2, ?_⟩
  rw [show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) from rpow_natCast 2 2,
    show (0 : ℝ) ^ (2 : ℝ) = 0 from zero_rpow (by norm_num),
    show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num, rpow_one]
  norm_num

end Witnesses

end PaperLib.Real
