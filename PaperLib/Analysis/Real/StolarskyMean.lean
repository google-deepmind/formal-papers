/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Real.LogarithmicMean

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Stolarsky Mean, Ratio-Integral Monotonicity, and Sharp Mean Comparisons

This module develops the real-analytic theory of the **Stolarsky power-difference mean**
`S_γ(a, b) = ((γ - 1) / γ) * ((a ^ γ - b ^ γ) / (a ^ (γ - 1) - b ^ (γ - 1)))` for `γ > 1` on
`[0, ∞) × [0, ∞)` (extended continuously by `a` on the diagonal `a = b` and by `0` outside
`[0, ∞) × [0, ∞) × (1, ∞)`), together with the power-ratio integral representation
`R_t(a, b) = (∫ x in a..b, x ^ (t + 1)) / (∫ x in a..b, x ^ t)` on `0 < a < b`.

## Main declarations

* `Real.stolarskyDiffMean`, `Real.stolarskyRatioIntegral`: canonical definitions on `ℝ` with
  explicit domain guards, together with `Real.stolarskyDiffMean_def`,
  `Real.stolarskyRatioIntegral_def`, `@[simp, grind =]` boundary/diagonal rules
  (`Real.stolarskyDiffMean_self`, `Real.stolarskyDiffMean_of_neg_left`,
  `Real.stolarskyDiffMean_of_neg_right`, `Real.stolarskyDiffMean_of_le_one`,
  `Real.stolarskyDiffMean_zero_left`, `Real.stolarskyDiffMean_zero_right`),
  and algebraic/order API (`Real.stolarskyDiffMean_of_ne`, `Real.stolarskyDiffMean_comm`,
  `Real.stolarskyDiffMean_nonneg`, `Real.stolarskyDiffMean_pos_iff`, `Real.stolarskyDiffMean_pos`,
  `Real.stolarskyDiffMean_two`, `Real.stolarskyDiffMean_smul`,
  `Real.stolarskyDiffMean_mul_sub_rpow`, `Real.min_le_stolarskyDiffMean`,
  `Real.stolarskyDiffMean_le_max`).
* `Real.stolarskyRatioIntegral_zero`, `Real.stolarskyRatioIntegral_neg_one`,
  `Real.stolarskyRatioIntegral_eq_stolarskyDiffMean`, `Real.lt_stolarskyRatioIntegral`,
  `Real.stolarskyRatioIntegral_lt`, `Real.strictMono_stolarskyRatioIntegral`: identification of
  `R_0`, `R_{-1}`, and `R_{γ - 2}` with the arithmetic, logarithmic, and Stolarsky means, endpoint
  enclosure, and strict monotonicity of `t ↦ R_t(a, b)` via the symmetrized double integral of
  `(x - y) * (x ^ t₂ * y ^ t₁ - x ^ t₁ * y ^ t₂)` over `(Set.Ioc a b) ×ˢ (Set.Ioc a b)`.
* `Real.stolarskyDiffMean_le_arithMean`, `Real.stolarskyDiffMean_lt_arithMean`,
  `Real.arithMean_lt_stolarskyDiffMean`, `Real.arithMean_le_stolarskyDiffMean`,
  `Real.logarithmicMean_le_stolarskyDiffMean`, `Real.logarithmicMean_lt_stolarskyDiffMean`,
  `Real.stolarskyDiffMean_lt_stolarskyDiffMean`, `Real.stolarskyDiffMean_le_stolarskyDiffMean`:
  sharp global and strict comparison theorems across the logarithmic, Stolarsky, and arithmetic
  means.
* Concrete witnesses: `Real.stolarskyDiffMean_three_halves_one_four`,
  `Real.stolarskyDiffMean_three_halves_one_four_lt`, `Real.stolarskyDiffMean_three_one_two`,
  `Real.arithMean_lt_stolarskyDiffMean_three_one_two`,
  `Real.stolarskyDiffMean_domain_guard_witness`.

## References

* Marco Artiano, Oswald Knoth, Peter Spichtinger, Hendrik Ranocha, *Structure-Preserving
  High-Order Methods for the Compressible Euler Equations in Potential Temperature Formulation
  for Atmospheric Flows*, arXiv:2509.10311 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval

namespace Real

/-! ### 1. Core Definitions and Algebraic API -/

section Defs

private lemma rpow_sub_rpow_ne_zero {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    (hp : 0 < p) : a ^ p - b ^ p ≠ 0 := by
  refine sub_ne_zero.mpr ?_
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact (rpow_lt_rpow ha hlt hp).ne
  · exact (rpow_lt_rpow hb hlt hp).ne'

/-- The **Stolarsky mean** of order `γ > 1` on `[0, ∞) × [0, ∞)`, defined by
`((γ - 1) / γ) * ((a ^ γ - b ^ γ) / (a ^ (γ - 1) - b ^ (γ - 1)))` for `a ≠ b` and `a` for `a = b`,
and extended by `0` outside `0 ≤ a ∧ 0 ≤ b ∧ 1 < γ`. -/
noncomputable def stolarskyDiffMean (γ a b : ℝ) : ℝ :=
  if 0 ≤ a ∧ 0 ≤ b ∧ 1 < γ then
    if a = b then a else ((γ - 1) / γ) * ((a ^ γ - b ^ γ) / (a ^ (γ - 1) - b ^ (γ - 1)))
  else 0

/-- Definitional expansion of `Real.stolarskyDiffMean`. -/
theorem stolarskyDiffMean_def (γ a b : ℝ) :
    stolarskyDiffMean γ a b =
      if 0 ≤ a ∧ 0 ≤ b ∧ 1 < γ then
        if a = b then a else ((γ - 1) / γ) * ((a ^ γ - b ^ γ) / (a ^ (γ - 1) - b ^ (γ - 1)))
      else 0 := rfl

/-- On the diagonal `a ≥ 0` for `γ > 1`, `Real.stolarskyDiffMean γ a a = a`. -/
@[simp, grind =] theorem stolarskyDiffMean_self {γ a : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) :
    stolarskyDiffMean γ a a = a := by
  simp [stolarskyDiffMean_def, hγ, ha]

/-- When `a < 0`, `Real.stolarskyDiffMean γ a b = 0`. -/
@[simp, grind =] theorem stolarskyDiffMean_of_neg_left (γ : ℝ) {a : ℝ} (ha : a < 0) (b : ℝ) :
    stolarskyDiffMean γ a b = 0 := by
  simp [stolarskyDiffMean_def, not_le.mpr ha]

/-- When `b < 0`, `Real.stolarskyDiffMean γ a b = 0`. -/
@[simp, grind =] theorem stolarskyDiffMean_of_neg_right (γ a : ℝ) {b : ℝ} (hb : b < 0) :
    stolarskyDiffMean γ a b = 0 := by
  simp [stolarskyDiffMean_def, not_le.mpr hb]

/-- When `γ ≤ 1`, `Real.stolarskyDiffMean γ a b = 0`. -/
@[simp, grind =] theorem stolarskyDiffMean_of_le_one {γ : ℝ} (hγ : γ ≤ 1) (a b : ℝ) :
    stolarskyDiffMean γ a b = 0 := by
  simp [stolarskyDiffMean_def, not_lt.mpr hγ]

/-- Off-diagonal formula for `Real.stolarskyDiffMean` on `0 ≤ a`, `0 ≤ b`, `1 < γ`. -/
theorem stolarskyDiffMean_of_ne {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    stolarskyDiffMean γ a b = ((γ - 1) / γ) * ((a ^ γ - b ^ γ) / (a ^ (γ - 1) - b ^ (γ - 1))) := by
  simp [stolarskyDiffMean_def, hγ, ha, hb, hab]

/-- `Real.stolarskyDiffMean γ` is symmetric in its two arguments on all of `ℝ × ℝ`. -/
theorem stolarskyDiffMean_comm (γ a b : ℝ) : stolarskyDiffMean γ a b = stolarskyDiffMean γ b a := by
  rw [stolarskyDiffMean_def, stolarskyDiffMean_def]
  by_cases h : 0 ≤ a ∧ 0 ≤ b ∧ 1 < γ
  · simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, Ne.symm hab, ↓reduceIte]
      rw [← neg_sub (b ^ γ) (a ^ γ), ← neg_sub (b ^ (γ - 1)) (a ^ (γ - 1)), neg_div_neg_eq]
  · have h' : ¬(0 ≤ b ∧ 0 ≤ a ∧ 1 < γ) := fun p ↦ h ⟨p.2.1, p.1, p.2.2⟩
    simp [h, h']

/-- `Real.stolarskyDiffMean` is nonnegative everywhere on `ℝ × ℝ × ℝ`. -/
theorem stolarskyDiffMean_nonneg (γ a b : ℝ) : 0 ≤ stolarskyDiffMean γ a b := by
  rw [stolarskyDiffMean_def]
  split_ifs with h hab
  · exact h.1
  · have hcoef : 0 ≤ (γ - 1) / γ := div_nonneg (by linarith [h.2.2]) (by linarith [h.2.2])
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · refine mul_nonneg hcoef (div_nonneg_of_nonpos ?_ ?_)
      · exact sub_nonpos.mpr (rpow_le_rpow h.1 hlt.le (by linarith [h.2.2]))
      · exact sub_nonpos.mpr (rpow_le_rpow h.1 hlt.le (by linarith [h.2.2]))
    · refine mul_nonneg hcoef (div_nonneg ?_ ?_)
      · exact sub_nonneg.mpr (rpow_le_rpow h.2.1 hlt.le (by linarith [h.2.2]))
      · exact sub_nonneg.mpr (rpow_le_rpow h.2.1 hlt.le (by linarith [h.2.2]))
  · exact le_rfl

/-- Characterization of strict positivity of `Real.stolarskyDiffMean`. -/
theorem stolarskyDiffMean_pos_iff {γ a b : ℝ} :
    0 < stolarskyDiffMean γ a b ↔ 1 < γ ∧ 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) := by
  constructor
  · intro hpos
    by_cases hdom : 0 ≤ a ∧ 0 ≤ b ∧ 1 < γ
    · refine ⟨hdom.2.2, hdom.1, hdom.2.1, ?_⟩
      by_contra hzero
      push Not at hzero
      have ha0 : a = 0 := le_antisymm hzero.1 hdom.1
      have hb0 : b = 0 := le_antisymm hzero.2 hdom.2.1
      subst ha0 hb0
      rw [stolarskyDiffMean_self hdom.2.2 le_rfl] at hpos
      exact lt_irrefl 0 hpos
    · exfalso
      simp only [stolarskyDiffMean_def, hdom, ↓reduceIte] at hpos
      exact lt_irrefl 0 hpos
  · rintro ⟨hγ, ha, hb, hab0⟩
    by_cases hab : a = b
    · subst hab
      rw [stolarskyDiffMean_self hγ ha]
      rcases hab0 with h | h <;> exact h
    · rw [stolarskyDiffMean_of_ne hγ ha hb hab]
      have hcoef : 0 < (γ - 1) / γ := div_pos (by linarith) (by linarith)
      refine mul_pos hcoef ?_
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact div_pos_of_neg_of_neg (sub_neg.mpr (rpow_lt_rpow ha hlt (by linarith)))
          (sub_neg.mpr (rpow_lt_rpow ha hlt (by linarith)))
      · exact div_pos (sub_pos.mpr (rpow_lt_rpow hb hlt (by linarith)))
          (sub_pos.mpr (rpow_lt_rpow hb hlt (by linarith)))

/-- `Real.stolarskyDiffMean γ a b` is strictly positive whenever `γ > 1`, `a > 0`, and `b > 0`. -/
theorem stolarskyDiffMean_pos {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 < a) (hb : 0 < b) :
    0 < stolarskyDiffMean γ a b :=
  stolarskyDiffMean_pos_iff.mpr ⟨hγ, ha.le, hb.le, Or.inl ha⟩

/-- Left zero endpoint evaluation: `stolarskyDiffMean γ 0 b = ((γ - 1) / γ) * b` for `1 < γ`,
`0 ≤ b`. -/
@[simp, grind =] theorem stolarskyDiffMean_zero_left {γ b : ℝ} (hγ : 1 < γ) (hb : 0 ≤ b) :
    stolarskyDiffMean γ 0 b = ((γ - 1) / γ) * b := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp [hγ]
  · rw [stolarskyDiffMean_of_ne hγ le_rfl hb hbpos.ne, zero_rpow (by linarith),
      zero_rpow (by linarith), zero_sub, zero_sub, neg_div_neg_eq]
    have hpow := rpow_add_one hbpos.ne' (γ - 1)
    rw [sub_add_cancel] at hpow
    rw [hpow, mul_div_cancel_left₀ _ (rpow_pos_of_pos hbpos _).ne']

/-- Right zero endpoint evaluation: `stolarskyDiffMean γ a 0 = ((γ - 1) / γ) * a` for `1 < γ`,
`0 ≤ a`. -/
@[simp, grind =] theorem stolarskyDiffMean_zero_right {γ a : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) :
    stolarskyDiffMean γ a 0 = ((γ - 1) / γ) * a := by
  rw [stolarskyDiffMean_comm, stolarskyDiffMean_zero_left hγ ha]

/-- Specialization at `γ = 2`: `Real.stolarskyDiffMean 2 a b = (a + b) / 2` for `0 ≤ a, 0 ≤ b`. -/
theorem stolarskyDiffMean_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    stolarskyDiffMean 2 a b = (a + b) / 2 := by
  by_cases hab : a = b
  · subst hab; rw [stolarskyDiffMean_self (by norm_num) ha]; ring
  · rw [stolarskyDiffMean_of_ne (by norm_num) ha hb hab]
    norm_num [rpow_two]
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    field_simp
    ring

/-- Positive homogeneity of degree `1` for `Real.stolarskyDiffMean`. -/
theorem stolarskyDiffMean_smul {γ c a b : ℝ} (hc : 0 ≤ c) :
    stolarskyDiffMean γ (c * a) (c * b) = c * stolarskyDiffMean γ a b := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · by_cases hγ : 1 < γ
    · simp [hγ]
    · simp [not_lt.mp hγ]
  by_cases hdom : 0 ≤ a ∧ 0 ≤ b ∧ 1 < γ
  · rcases hdom with ⟨ha, hb, hγ⟩
    by_cases hab : a = b
    · subst hab
      rw [stolarskyDiffMean_self hγ ha, stolarskyDiffMean_self hγ (mul_nonneg hcpos.le ha)]
    · have hcab : c * a ≠ c * b := fun h ↦ hab (mul_left_cancel₀ hcpos.ne' h)
      rw [stolarskyDiffMean_of_ne hγ (mul_nonneg hcpos.le ha) (mul_nonneg hcpos.le hb) hcab,
        stolarskyDiffMean_of_ne hγ ha hb hab, mul_rpow hcpos.le ha, mul_rpow hcpos.le hb,
        mul_rpow hcpos.le ha, mul_rpow hcpos.le hb]
      have hcγ := rpow_add_one hcpos.ne' (γ - 1)
      rw [sub_add_cancel] at hcγ
      have hc1 : c ^ (γ - 1) ≠ 0 := (rpow_pos_of_pos hcpos _).ne'
      have hden : a ^ (γ - 1) - b ^ (γ - 1) ≠ 0 :=
        rpow_sub_rpow_ne_zero ha hb hab (by linarith)
      rw [hcγ]
      field_simp
  · have hdom' : ¬(0 ≤ c * a ∧ 0 ≤ c * b ∧ 1 < γ) := by
      rintro ⟨hca, hcb, hγ⟩
      exact hdom ⟨nonneg_of_mul_nonneg_right hca hcpos, nonneg_of_mul_nonneg_right hcb hcpos, hγ⟩
    simp [stolarskyDiffMean_def, hdom, hdom']

/-- Ratio-free power-difference identity for `Real.stolarskyDiffMean`:
`S_γ(a, b) * (a ^ (γ - 1) - b ^ (γ - 1)) = ((γ - 1) / γ) * (a ^ γ - b ^ γ)`. -/
theorem stolarskyDiffMean_mul_sub_rpow {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    stolarskyDiffMean γ a b * (a ^ (γ - 1) - b ^ (γ - 1)) = ((γ - 1) / γ) * (a ^ γ - b ^ γ) := by
  by_cases hab : a = b
  · subst hab; simp
  · have hden : a ^ (γ - 1) - b ^ (γ - 1) ≠ 0 :=
      rpow_sub_rpow_ne_zero ha hb hab (by linarith)
    rw [stolarskyDiffMean_of_ne hγ ha hb hab, mul_assoc, div_mul_cancel₀ _ hden]

/-- The **power-ratio integral** `R_t(a, b) = (∫ x in a..b, x ^ (t + 1)) / (∫ x in a..b, x ^ t)`.
-/
noncomputable def stolarskyRatioIntegral (t a b : ℝ) : ℝ :=
  (∫ x in a..b, x ^ (t + 1)) / (∫ x in a..b, x ^ t)

/-- Definitional expansion of `Real.stolarskyRatioIntegral`. -/
theorem stolarskyRatioIntegral_def (t a b : ℝ) :
    stolarskyRatioIntegral t a b = (∫ x in a..b, x ^ (t + 1)) / (∫ x in a..b, x ^ t) := rfl

end Defs

/-! ### 2. Ratio-Integral Representations, Endpoint Bounds, and Strict Monotonicity -/

section RatioIntegral

private lemma continuousOn_rpow_Icc {a b : ℝ} (ha : 0 < a) (t : ℝ) :
    ContinuousOn (fun x : ℝ ↦ x ^ t) (Icc a b) :=
  continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ha.trans_le hx.1).ne'

private lemma intervalIntegral_rpow_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (t : ℝ) :
    0 < ∫ x in a..b, x ^ t :=
  intervalIntegral.integral_pos hab (continuousOn_rpow_Icc ha t)
    (fun _ hx ↦ (rpow_pos_of_pos (ha.trans hx.1) t).le)
    ⟨a, left_mem_Icc.mpr hab.le, rpow_pos_of_pos ha t⟩

/-- At `t = 0`, `Real.stolarskyRatioIntegral 0 a b` equals the arithmetic mean `(a + b) / 2`
for `0 < a < b`. -/
theorem stolarskyRatioIntegral_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    stolarskyRatioIntegral 0 a b = (a + b) / 2 := by
  rw [stolarskyRatioIntegral_def, zero_add]
  have hnot : (0 : ℝ) ∉ [[a, b]] := notMem_uIcc_of_lt ha (ha.trans hab)
  rw [integral_rpow (Or.inr ⟨by norm_num, hnot⟩),
    integral_rpow (Or.inr ⟨by norm_num, hnot⟩)]
  norm_num [rpow_two]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp
  ring

/-- At `t = -1`, `Real.stolarskyRatioIntegral (-1) a b` equals `Real.logarithmicMean a b`
for `0 < a < b`. -/
theorem stolarskyRatioIntegral_neg_one {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    stolarskyRatioIntegral (-1) a b = logarithmicMean a b := by
  have hb : 0 < b := ha.trans hab
  rw [stolarskyRatioIntegral_def, neg_add_cancel, logarithmicMean_of_pos_ne ha hb hab.ne]
  simp_rw [rpow_zero, rpow_neg_one]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
    integral_inv_of_pos ha hb, log_div hb.ne' ha.ne']
  have hlog : log b - log a ≠ 0 := sub_ne_zero.mpr (log_lt_log ha hab).ne'
  have hlog' : log a - log b ≠ 0 := sub_ne_zero.mpr (log_lt_log ha hab).ne
  field_simp
  ring

/-- At `t = γ - 2` (`1 < γ`), `Real.stolarskyRatioIntegral (γ - 2) a b` equals
`Real.stolarskyDiffMean γ a b` for `0 < a < b`. -/
theorem stolarskyRatioIntegral_eq_stolarskyDiffMean {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 < a)
    (hab : a < b) :
    stolarskyRatioIntegral (γ - 2) a b = stolarskyDiffMean γ a b := by
  have hb : 0 < b := ha.trans hab
  have hsub : γ - 2 + 1 = γ - 1 := by ring
  rw [stolarskyRatioIntegral_def, stolarskyDiffMean_of_ne hγ ha.le hb.le hab.ne, hsub,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, hsub]
  have hden : a ^ (γ - 1) - b ^ (γ - 1) ≠ 0 :=
    rpow_sub_rpow_ne_zero ha.le hb.le hab.ne (by linarith)
  have hden' : b ^ (γ - 1) - a ^ (γ - 1) ≠ 0 :=
    rpow_sub_rpow_ne_zero hb.le ha.le hab.ne' (by linarith)
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Strict lower endpoint bound `a < Real.stolarskyRatioIntegral t a b` for `0 < a < b`. -/
theorem lt_stolarskyRatioIntegral {t a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a < stolarskyRatioIntegral t a b := by
  have hden : 0 < ∫ x in a..b, x ^ t := intervalIntegral_rpow_pos ha hab t
  rw [stolarskyRatioIntegral_def, lt_div_iff₀ hden, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    (continuousOn_const.mul (continuousOn_rpow_Icc ha t)) (continuousOn_rpow_Icc ha (t + 1)) ?_ ?_
  · intro x hx
    rw [rpow_add_one (ha.trans hx.1).ne', mul_comm (x ^ t) x]
    exact mul_le_mul_of_nonneg_right hx.1.le (rpow_pos_of_pos (ha.trans hx.1) t).le
  · refine ⟨b, right_mem_Icc.mpr hab.le, ?_⟩
    rw [rpow_add_one (ha.trans hab).ne', mul_comm (b ^ t) b]
    exact mul_lt_mul_of_pos_right hab (rpow_pos_of_pos (ha.trans hab) t)

/-- Strict upper endpoint bound `Real.stolarskyRatioIntegral t a b < b` for `0 < a < b`. -/
theorem stolarskyRatioIntegral_lt {t a b : ℝ} (ha : 0 < a) (hab : a < b) :
    stolarskyRatioIntegral t a b < b := by
  have hden : 0 < ∫ x in a..b, x ^ t := intervalIntegral_rpow_pos ha hab t
  rw [stolarskyRatioIntegral_def, div_lt_iff₀ hden, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    (continuousOn_rpow_Icc ha (t + 1)) (continuousOn_const.mul (continuousOn_rpow_Icc ha t)) ?_ ?_
  · intro x hx
    rw [rpow_add_one (ha.trans hx.1).ne', mul_comm (x ^ t) x]
    exact mul_le_mul_of_nonneg_right hx.2 (rpow_pos_of_pos (ha.trans hx.1) t).le
  · refine ⟨a, left_mem_Icc.mpr hab.le, ?_⟩
    rw [rpow_add_one ha.ne', mul_comm (a ^ t) a]
    exact mul_lt_mul_of_pos_right hab (rpow_pos_of_pos ha t)

private lemma continuousOn_prod_rpow {a b : ℝ} (ha : 0 < a) (p : ℝ) (fst : Bool) :
    ContinuousOn (fun z : ℝ × ℝ ↦ (if fst then z.1 else z.2) ^ p) (Icc a b ×ˢ Icc a b) := by
  cases fst
  · exact continuousOn_snd.rpow_const fun z hz ↦ Or.inl (ha.trans_le hz.2.1).ne'
  · exact continuousOn_fst.rpow_const fun z hz ↦ Or.inl (ha.trans_le hz.1.1).ne'

private lemma integrableOn_prod_rpow {a b : ℝ} (ha : 0 < a) (p q : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ p * z.2 ^ q) (Ioc a b ×ˢ Ioc a b) :=
  (((continuousOn_prod_rpow ha p true).mul
    (continuousOn_prod_rpow ha q false)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma integrableOn_prod_rpow_swap {a b : ℝ} (ha : 0 < a) (p q : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ ↦ z.2 ^ p * z.1 ^ q) (Ioc a b ×ˢ Ioc a b) := by
  simpa only [mul_comm] using integrableOn_prod_rpow ha q p

private lemma doubleIntegral_stolarsky_kernel_eq {a b t₁ t₂ : ℝ} (ha : 0 < a) (hab : a < b) :
    2 * ((∫ x in a..b, x ^ (t₂ + 1)) * (∫ y in a..b, y ^ t₁) -
        (∫ x in a..b, x ^ (t₁ + 1)) * (∫ y in a..b, y ^ t₂)) =
      ∫ z in Ioc a b ×ˢ Ioc a b,
        (z.1 - z.2) * (z.1 ^ t₂ * z.2 ^ t₁ - z.1 ^ t₁ * z.2 ^ t₂) := by
  let S := Ioc a b ×ˢ Ioc a b
  have hIoc1 : (∫ x in a..b, x ^ (t₂ + 1)) * (∫ y in a..b, y ^ t₁) =
      ∫ z in S, z.1 ^ (t₂ + 1) * z.2 ^ t₁ := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      Measure.volume_eq_prod, ← setIntegral_prod_mul]
  have hIoc2 : (∫ x in a..b, x ^ (t₁ + 1)) * (∫ y in a..b, y ^ t₂) =
      ∫ z in S, z.1 ^ (t₁ + 1) * z.2 ^ t₂ := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      Measure.volume_eq_prod, ← setIntegral_prod_mul]
  have h12 := integrableOn_prod_rpow (b := b) ha (t₂ + 1) t₁
  have h21 := integrableOn_prod_rpow (b := b) ha (t₁ + 1) t₂
  have h12s := integrableOn_prod_rpow_swap (b := b) ha (t₂ + 1) t₁
  have h21s := integrableOn_prod_rpow_swap (b := b) ha (t₁ + 1) t₂
  have hdiff : (∫ x in a..b, x ^ (t₂ + 1)) * (∫ y in a..b, y ^ t₁) -
      (∫ x in a..b, x ^ (t₁ + 1)) * (∫ y in a..b, y ^ t₂) =
      ∫ z in S, (z.1 ^ (t₂ + 1) * z.2 ^ t₁ - z.1 ^ (t₁ + 1) * z.2 ^ t₂) := by
    rw [hIoc1, hIoc2, ← integral_sub h12 h21]
  have hswap : ∫ z in S, (z.2 ^ (t₂ + 1) * z.1 ^ t₁ - z.2 ^ (t₁ + 1) * z.1 ^ t₂) =
      ∫ z in S, (z.1 ^ (t₂ + 1) * z.2 ^ t₁ - z.1 ^ (t₁ + 1) * z.2 ^ t₂) := by
    simpa [Measure.volume_eq_prod] using
      setIntegral_prod_swap (μ := volume) (ν := volume) (Ioc a b) (Ioc a b)
        (fun z : ℝ × ℝ ↦ z.1 ^ (t₂ + 1) * z.2 ^ t₁ - z.1 ^ (t₁ + 1) * z.2 ^ t₂)
  have hsum :
      (∫ z in S, (z.1 ^ (t₂ + 1) * z.2 ^ t₁ - z.1 ^ (t₁ + 1) * z.2 ^ t₂)) +
          (∫ z in S, (z.2 ^ (t₂ + 1) * z.1 ^ t₁ - z.2 ^ (t₁ + 1) * z.1 ^ t₂)) =
        ∫ z in S, ((z.1 ^ (t₂ + 1) * z.2 ^ t₁ - z.1 ^ (t₁ + 1) * z.2 ^ t₂) +
          (z.2 ^ (t₂ + 1) * z.1 ^ t₁ - z.2 ^ (t₁ + 1) * z.1 ^ t₂)) := by
    simpa using (integral_add (h12.sub h21) (h12s.sub h21s)).symm
  rw [hdiff, two_mul]
  nth_rw 2 [← hswap]
  rw [hsum]
  refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun z hz ↦ ?_
  have hx0 : z.1 ≠ 0 := (ha.trans hz.1.1).ne'
  have hy0 : z.2 ≠ 0 := (ha.trans hz.2.1).ne'
  rw [rpow_add_one hx0, rpow_add_one hx0, rpow_add_one hy0, rpow_add_one hy0]
  ring

private lemma stolarsky_kernel_eq {t₁ t₂ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x - y) * (x ^ t₂ * y ^ t₁ - x ^ t₁ * y ^ t₂) =
      (x - y) * ((x ^ t₁ * y ^ t₁) * (x ^ (t₂ - t₁) - y ^ (t₂ - t₁))) := by
  have hx2 : x ^ t₂ = x ^ t₁ * x ^ (t₂ - t₁) := by rw [← rpow_add hx, add_sub_cancel]
  have hy2 : y ^ t₂ = y ^ t₁ * y ^ (t₂ - t₁) := by rw [← rpow_add hy, add_sub_cancel]
  rw [hx2, hy2]
  ring

private lemma stolarsky_kernel_nonneg {t₁ t₂ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t₁ < t₂) :
    0 ≤ (x - y) * (x ^ t₂ * y ^ t₁ - x ^ t₁ * y ^ t₂) := by
  rw [stolarsky_kernel_eq hx hy]
  have hpos : 0 ≤ x ^ t₁ * y ^ t₁ := mul_nonneg (rpow_pos_of_pos hx _).le (rpow_pos_of_pos hy _).le
  rcases le_total x y with hxy | hyx
  · have hrp : x ^ (t₂ - t₁) ≤ y ^ (t₂ - t₁) := rpow_le_rpow hx.le hxy (sub_pos.mpr ht).le
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
      (mul_nonpos_of_nonneg_of_nonpos hpos (sub_nonpos.mpr hrp))
  · have hrp : y ^ (t₂ - t₁) ≤ x ^ (t₂ - t₁) := rpow_le_rpow hy.le hyx (sub_pos.mpr ht).le
    exact mul_nonneg (sub_nonneg.mpr hyx) (mul_nonneg hpos (sub_nonneg.mpr hrp))

private lemma stolarsky_kernel_pos_of_lt {t₁ t₂ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x < y) (ht : t₁ < t₂) :
    0 < (x - y) * (x ^ t₂ * y ^ t₁ - x ^ t₁ * y ^ t₂) := by
  rw [stolarsky_kernel_eq hx hy]
  have hpos : 0 < x ^ t₁ * y ^ t₁ := mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)
  have hrp : x ^ (t₂ - t₁) < y ^ (t₂ - t₁) := rpow_lt_rpow hx.le hxy (sub_pos.mpr ht)
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hxy) (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hrp))

/-- Strict monotonicity of `t ↦ Real.stolarskyRatioIntegral t a b` on `ℝ` for `0 < a < b`. -/
theorem strictMono_stolarskyRatioIntegral {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictMono (fun t ↦ stolarskyRatioIntegral t a b) := by
  intro t₁ t₂ ht
  dsimp only
  have hden₁ : 0 < ∫ x in a..b, x ^ t₁ := intervalIntegral_rpow_pos ha hab t₁
  have hden₂ : 0 < ∫ x in a..b, x ^ t₂ := intervalIntegral_rpow_pos ha hab t₂
  rw [stolarskyRatioIntegral_def, stolarskyRatioIntegral_def, div_lt_div_iff₀ hden₁ hden₂,
    ← sub_pos]
  let S := Ioc a b ×ˢ Ioc a b
  let F : ℝ × ℝ → ℝ := fun z ↦ (z.1 - z.2) * (z.1 ^ t₂ * z.2 ^ t₁ - z.1 ^ t₁ * z.2 ^ t₂)
  have hInt : IntegrableOn F S := by
    have hcont : ContinuousOn F (Icc a b ×ˢ Icc a b) :=
      (continuousOn_fst.sub continuousOn_snd).mul
        (((continuousOn_prod_rpow ha t₂ true).mul (continuousOn_prod_rpow ha t₁ false)).sub
          ((continuousOn_prod_rpow ha t₁ true).mul (continuousOn_prod_rpow ha t₂ false)))
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hnn : 0 ≤ᵐ[volume.restrict S] F := by
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun z hz ↦ ?_
    exact stolarsky_kernel_nonneg (ha.trans hz.1.1) (ha.trans hz.2.1) ht
  have hpos_int : 0 < ∫ z in S, F z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hInt]
    let m := (a + b) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    have hsub : Ioo a m ×ˢ Ioo m b ⊆ Function.support F ∩ S := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      refine ⟨?_, ⟨⟨hx.1, hx.2.le.trans hmb.le⟩, ⟨ham.trans hy.1, hy.2.le⟩⟩⟩
      exact (stolarsky_kernel_pos_of_lt (ha.trans hx.1) (ha.trans (ham.trans hy.1))
        (hx.2.trans hy.1) ht).ne'
    have hvol : 0 < volume (Ioo a m ×ˢ Ioo m b) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr ham)).ne'
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hmb)).ne'
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  have hdbl := doubleIntegral_stolarsky_kernel_eq (t₁ := t₁) (t₂ := t₂) ha hab
  change 2 * ((∫ x in a..b, x ^ (t₂ + 1)) * (∫ y in a..b, y ^ t₁) -
      (∫ x in a..b, x ^ (t₁ + 1)) * (∫ y in a..b, y ^ t₂)) = ∫ z in S, F z at hdbl
  linarith

end RatioIntegral

/-! ### 3. Order Enclosure and Sharp Mean Comparisons -/

section Comparisons

/-- Strict lower enclosure `min a b < Real.stolarskyDiffMean γ a b` for `1 < γ`, `0 ≤ a, 0 ≤ b`,
and `a ≠ b`. -/
theorem min_lt_stolarskyDiffMean {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    min a b < stolarskyDiffMean γ a b := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → x < y → min x y < stolarskyDiffMean γ x y by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact h a b ha hlt
    · rw [min_comm, stolarskyDiffMean_comm]
      exact h b a hb hlt
  intro x y hx hxy
  rcases eq_or_lt_of_le hx with rfl | hxp
  · rw [min_eq_left hxy.le, stolarskyDiffMean_zero_left hγ hxy.le]
    exact mul_pos (div_pos (by linarith) (by linarith)) hxy
  · rw [min_eq_left hxy.le, ← stolarskyRatioIntegral_eq_stolarskyDiffMean hγ hxp hxy]
    exact lt_stolarskyRatioIntegral hxp hxy

/-- Lower bound by the minimum: `min a b ≤ Real.stolarskyDiffMean γ a b` for `1 < γ`, `0 ≤ a`,
`0 ≤ b`. -/
theorem min_le_stolarskyDiffMean {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ stolarskyDiffMean γ a b := by
  by_cases hab : a = b
  · subst hab; simp [hγ, ha]
  · exact (min_lt_stolarskyDiffMean hγ ha hb hab).le

/-- Strict upper enclosure `Real.stolarskyDiffMean γ a b < max a b` for `1 < γ`, `0 ≤ a, 0 ≤ b`,
and `a ≠ b`. -/
theorem stolarskyDiffMean_lt_max {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    stolarskyDiffMean γ a b < max a b := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → x < y → stolarskyDiffMean γ x y < max x y by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact h a b ha hlt
    · rw [max_comm, stolarskyDiffMean_comm]
      exact h b a hb hlt
  intro x y hx hxy
  rcases eq_or_lt_of_le hx with rfl | hxp
  · rw [max_eq_right hxy.le, stolarskyDiffMean_zero_left hγ hxy.le]
    have hcoef : (γ - 1) / γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  · rw [max_eq_right hxy.le, ← stolarskyRatioIntegral_eq_stolarskyDiffMean hγ hxp hxy]
    exact stolarskyRatioIntegral_lt hxp hxy

/-- Upper bound by the maximum: `Real.stolarskyDiffMean γ a b ≤ max a b` for `1 < γ`, `0 ≤ a`,
`0 ≤ b`. -/
theorem stolarskyDiffMean_le_max {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    stolarskyDiffMean γ a b ≤ max a b := by
  by_cases hab : a = b
  · subst hab; simp [hγ, ha]
  · exact (stolarskyDiffMean_lt_max hγ ha hb hab).le

/-- Strict monotonicity of `γ ↦ Real.stolarskyDiffMean γ a b` on `(1, ∞)` for distinct positive
arguments `a, b > 0`. -/
theorem stolarskyDiffMean_lt_stolarskyDiffMean {γ₁ γ₂ a b : ℝ} (hγ₁ : 1 < γ₁) (hγ : γ₁ < γ₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    stolarskyDiffMean γ₁ a b < stolarskyDiffMean γ₂ a b := by
  have hγ₂ : 1 < γ₂ := hγ₁.trans hγ
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · rw [← stolarskyRatioIntegral_eq_stolarskyDiffMean hγ₁ ha hlt,
      ← stolarskyRatioIntegral_eq_stolarskyDiffMean hγ₂ ha hlt]
    exact strictMono_stolarskyRatioIntegral ha hlt (by linarith)
  · rw [stolarskyDiffMean_comm γ₁, stolarskyDiffMean_comm γ₂,
      ← stolarskyRatioIntegral_eq_stolarskyDiffMean hγ₁ hb hlt,
      ← stolarskyRatioIntegral_eq_stolarskyDiffMean hγ₂ hb hlt]
    exact strictMono_stolarskyRatioIntegral hb hlt (by linarith)

/-- Monotonicity of `γ ↦ Real.stolarskyDiffMean γ a b` on `(1, ∞)` for `0 ≤ a, 0 ≤ b`. -/
theorem stolarskyDiffMean_le_stolarskyDiffMean {γ₁ γ₂ a b : ℝ} (hγ₁ : 1 < γ₁) (hγ : γ₁ ≤ γ₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    stolarskyDiffMean γ₁ a b ≤ stolarskyDiffMean γ₂ a b := by
  have hγ₂ : 1 < γ₂ := hγ₁.trans_le hγ
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · exact le_rfl
  by_cases hab : a = b
  · subst hab; simp [hγ₁, hγ₂, ha]
  rcases eq_or_lt_of_le ha with rfl | hap
  · rw [stolarskyDiffMean_zero_left hγ₁ hb, stolarskyDiffMean_zero_left hγ₂ hb]
    have hcoef : (γ₁ - 1) / γ₁ ≤ (γ₂ - 1) / γ₂ := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoef hb
  rcases eq_or_lt_of_le hb with rfl | hbp
  · rw [stolarskyDiffMean_zero_right hγ₁ hap.le, stolarskyDiffMean_zero_right hγ₂ hap.le]
    have hcoef : (γ₁ - 1) / γ₁ ≤ (γ₂ - 1) / γ₂ := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoef hap.le
  exact (stolarskyDiffMean_lt_stolarskyDiffMean hγ₁ hlt hap hbp hab).le

/-- Strict upper comparison against the arithmetic mean for `1 < γ < 2`:
`Real.stolarskyDiffMean γ a b < (a + b) / 2` for distinct `a, b > 0`. -/
theorem stolarskyDiffMean_lt_arithMean {γ a b : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    stolarskyDiffMean γ a b < (a + b) / 2 := by
  simpa [stolarskyDiffMean_two ha.le hb.le] using
    stolarskyDiffMean_lt_stolarskyDiffMean hγ₁ hγ₂ ha hb hab

/-- Upper comparison against the arithmetic mean for `1 < γ ≤ 2`:
`Real.stolarskyDiffMean γ a b ≤ (a + b) / 2` for `0 ≤ a, 0 ≤ b`. -/
theorem stolarskyDiffMean_le_arithMean {γ a b : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    stolarskyDiffMean γ a b ≤ (a + b) / 2 := by
  simpa [stolarskyDiffMean_two ha hb] using stolarskyDiffMean_le_stolarskyDiffMean hγ₁ hγ₂ ha hb

/-- Strict lower comparison against the arithmetic mean for `γ > 2`:
`(a + b) / 2 < Real.stolarskyDiffMean γ a b` for distinct `a, b > 0`. -/
theorem arithMean_lt_stolarskyDiffMean {γ a b : ℝ} (hγ : 2 < γ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    (a + b) / 2 < stolarskyDiffMean γ a b := by
  simpa [stolarskyDiffMean_two ha.le hb.le] using
    stolarskyDiffMean_lt_stolarskyDiffMean (by norm_num) hγ ha hb hab

/-- Lower comparison against the arithmetic mean for `γ ≥ 2`:
`(a + b) / 2 ≤ Real.stolarskyDiffMean γ a b` for `0 ≤ a, 0 ≤ b`. -/
theorem arithMean_le_stolarskyDiffMean {γ a b : ℝ} (hγ : 2 ≤ γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / 2 ≤ stolarskyDiffMean γ a b := by
  simpa [stolarskyDiffMean_two ha hb] using
    stolarskyDiffMean_le_stolarskyDiffMean (by norm_num) hγ ha hb

/-- Strict logarithmic--Stolarsky mean inequality:
`Real.logarithmicMean a b < Real.stolarskyDiffMean γ a b` for `1 < γ`, `0 ≤ a, 0 ≤ b`, `a ≠ b`. -/
theorem logarithmicMean_lt_stolarskyDiffMean {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≠ b) :
    logarithmicMean a b < stolarskyDiffMean γ a b := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → x < y → logarithmicMean x y < stolarskyDiffMean γ x y by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact h a b ha hlt
    · rw [logarithmicMean_comm, stolarskyDiffMean_comm]
      exact h b a hb hlt
  intro x y hx hxy
  rcases eq_or_lt_of_le hx with rfl | hxp
  · rw [logarithmicMean_of_nonpos_left le_rfl, stolarskyDiffMean_zero_left hγ hxy.le]
    exact mul_pos (div_pos (by linarith) (by linarith)) hxy
  · rw [← stolarskyRatioIntegral_neg_one hxp hxy,
      ← stolarskyRatioIntegral_eq_stolarskyDiffMean hγ hxp hxy]
    exact strictMono_stolarskyRatioIntegral hxp hxy (by linarith)

/-- Logarithmic--Stolarsky mean inequality:
`Real.logarithmicMean a b ≤ Real.stolarskyDiffMean γ a b` for `1 < γ`, `0 ≤ a, 0 ≤ b`. -/
theorem logarithmicMean_le_stolarskyDiffMean {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logarithmicMean a b ≤ stolarskyDiffMean γ a b := by
  by_cases hab : a = b
  · subst hab; rw [logarithmicMean_self ha, stolarskyDiffMean_self hγ ha]
  · exact (logarithmicMean_lt_stolarskyDiffMean hγ ha hb hab).le

end Comparisons

/-! ### 4. Concrete Evaluation and Separation Witnesses -/

section Witnesses

/-- Exact evaluation `Real.stolarskyDiffMean (3 / 2) 1 4 = 7 / 3`. -/
theorem stolarskyDiffMean_three_halves_one_four :
    stolarskyDiffMean (3 / 2) 1 4 = 7 / 3 := by
  rw [stolarskyDiffMean_of_ne (by norm_num) zero_le_one (by norm_num) (by norm_num)]
  have h412 : (4 : ℝ) ^ (3 / 2 - 1 : ℝ) = 2 := by
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← rpow_natCast (2 : ℝ) 2,
      ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h432 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← rpow_natCast (2 : ℝ) 2,
      ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [one_rpow, one_rpow, h412, h432]
  norm_num

/-- Strict arithmetic-mean separation witness for `γ < 2`:
`Real.stolarskyDiffMean (3 / 2) 1 4 < 5 / 2`. -/
theorem stolarskyDiffMean_three_halves_one_four_lt :
    stolarskyDiffMean (3 / 2) 1 4 < 5 / 2 := by
  rw [stolarskyDiffMean_three_halves_one_four]
  norm_num

/-- Exact evaluation `Real.stolarskyDiffMean 3 1 2 = 14 / 9`. -/
theorem stolarskyDiffMean_three_one_two :
    stolarskyDiffMean 3 1 2 = 14 / 9 := by
  rw [stolarskyDiffMean_of_ne (by norm_num) zero_le_one (by norm_num) (by norm_num)]
  norm_num [show (3 - 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]

/-- Strict arithmetic-mean separation witness for `γ > 2`:
`3 / 2 < Real.stolarskyDiffMean 3 1 2`. -/
theorem arithMean_lt_stolarskyDiffMean_three_one_two :
    (3 : ℝ) / 2 < stolarskyDiffMean 3 1 2 := by
  rw [stolarskyDiffMean_three_one_two]
  norm_num

/-- Domain-guard witness for `Real.stolarskyDiffMean` outside `0 ≤ a ∧ 0 ≤ b ∧ 1 < γ`. -/
theorem stolarskyDiffMean_domain_guard_witness :
    stolarskyDiffMean (1 / 2) 1 4 = 0 ∧ stolarskyDiffMean 2 (-1) 4 = 0 :=
  ⟨stolarskyDiffMean_of_le_one (by norm_num) 1 4, stolarskyDiffMean_of_neg_left 2 (by norm_num) 4⟩

end Witnesses

end Real
