/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Real.QuadraticSubfield
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Metallic Ratios and Real Quadratic Units

For each natural number `m : ℕ`, this module defines the `m`-th **metallic ratio** (or metallic
mean) `Real.metallicRatio m = (m + √(m ^ 2 + 4)) / 2` and its **metallic conjugate**
`Real.metallicConj m = (m - √(m ^ 2 + 4)) / 2`, the positive and negative real roots of the
quadratic polynomial `X ^ 2 - m * X - 1`.

At `m = 0, 1, 2, 4`, `Real.metallicRatio m` recovers `1`, the golden ratio `Real.goldenRatio`, the
silver ratio `1 + √2`, and the golden-ratio cube `2 + √5 = Real.goldenRatio ^ 3`. We establish
positivity, unit-length integer-interval bounds `m < metallicRatio m ≤ m + 1` (strict for
`1 ≤ m`), strict monotonicity and injectivity of `Real.metallicRatio`, Vieta and reciprocal
identities, root characterizations for `x ^ 2 ∓ m * x - 1 = 0`, the Cayley-transform identity
`(1 - x) / (1 + x) = ((metallicRatio m)⁻¹) ^ 2 ↔ x = m / √(m ^ 2 + 4)` (for `0 ≤ x`), membership
in the rational quadratic subfield `Real.IsRatSqrt (m ^ 2 + 4)`, and sharp irrationality criteria
(`1 ≤ m` vs `m = 0`).

## Main declarations

* `Real.metallicRatio`, `Real.metallicConj`, `Real.metallicRatio_def`, `Real.metallicConj_def`:
  the `m`-th metallic ratio `((m : ℝ) + √((m : ℝ) ^ 2 + 4)) / 2` and its conjugate.
* `Real.metallicRatio_zero`, `Real.metallicConj_zero`, `Real.metallicRatio_one`,
  `Real.metallicConj_one`, `Real.metallicRatio_two`, `Real.metallicConj_two`,
  `Real.inv_metallicRatio_two`, `Real.metallicRatio_four`, `Real.metallicConj_four`,
  `Real.metallicRatio_four_eq_goldenRatio_cube`, `Real.inv_metallicRatio_four`,
  `Real.inv_metallicRatio_four_eq_inv_goldenRatio_cube`: special values at `m = 0, 1, 2, 4`.
* `Real.metallicRatio_pos`, `Real.metallicRatio_ne_zero`, `Real.one_le_metallicRatio`,
  `Real.one_lt_metallicRatio`, `Real.natCast_lt_metallicRatio`,
  `Real.metallicRatio_le_natCast_add_one`, `Real.metallicRatio_lt_natCast_add_one`,
  `Real.strictMono_metallicRatio`, `Real.metallicRatio_injective`, `Real.metallicConj_neg`,
  `Real.metallicConj_ne_zero`, `Real.neg_one_le_metallicConj`, `Real.neg_one_lt_metallicConj`,
  `Real.inv_metallicRatio_pos`, `Real.inv_metallicRatio_le_one`, `Real.inv_metallicRatio_lt_one`:
  positivity, enclosures, strict monotonicity, injectivity, and reciprocal bounds.
* `Real.metallicRatio_sq`, `Real.metallicConj_sq`, `Real.metallicRatio_add_metallicConj`,
  `Real.metallicRatio_sub_metallicConj`, `Real.metallicRatio_mul_metallicConj`,
  `Real.inv_metallicRatio_eq_neg_metallicConj`, `Real.inv_metallicRatio`,
  `Real.sq_sub_mul_sub_one_eq_zero_iff`, `Real.sq_add_mul_sub_one_eq_zero_iff`,
  `Real.inv_metallicRatio_sq_eq_div`, `Real.div_sub_div_add_eq_inv_metallicRatio_sq_iff`:
  defining quadratics, Vieta formulas, reciprocals, and Cayley-transform characterization.
* `Real.not_isSquare_sq_add_four`, `Real.isRatSqrt_metallicRatio`, `Real.isRatSqrt_metallicConj`,
  `Real.isRatSqrt_inv_metallicRatio`, `Real.isRatSqrt_metallicRatio_conj`,
  `Real.irrational_metallicRatio`, `Real.irrational_metallicConj`,
  `Real.irrational_inv_metallicRatio`, `Real.not_irrational_metallicRatio_zero`:
  non-square discriminants, `ℚ(√(m ^ 2 + 4))` membership, Galois conjugation, and sharp
  irrationality.

## References

* Dmitry Mekhontsev, *The aspect ratio of the Twin Dragon is $1/ϕ$*, arXiv:2604.05010 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-! ### 1. Definitions and special values (`m = 0, 1, 2, 4`) -/

/-- The `m`-th **metallic ratio** (or metallic mean) `((m : ℝ) + √((m : ℝ) ^ 2 + 4)) / 2`, the
unique positive root of `X ^ 2 - m * X - 1 = 0`. -/
noncomputable def metallicRatio (m : ℕ) : ℝ :=
  ((m : ℝ) + √((m : ℝ) ^ 2 + 4)) / 2

/-- The `m`-th **metallic conjugate** `((m : ℝ) - √((m : ℝ) ^ 2 + 4)) / 2`, the unique negative
root of `X ^ 2 - m * X - 1 = 0`. -/
noncomputable def metallicConj (m : ℕ) : ℝ :=
  ((m : ℝ) - √((m : ℝ) ^ 2 + 4)) / 2

/-- Definitional unfolding of `Real.metallicRatio`. -/
theorem metallicRatio_def (m : ℕ) :
    metallicRatio m = ((m : ℝ) + √((m : ℝ) ^ 2 + 4)) / 2 := by
  rfl

/-- Definitional unfolding of `Real.metallicConj`. -/
theorem metallicConj_def (m : ℕ) :
    metallicConj m = ((m : ℝ) - √((m : ℝ) ^ 2 + 4)) / 2 := by
  rfl

private lemma sq_sqrt_sq_add_four (m : ℕ) :
    √((m : ℝ) ^ 2 + 4) ^ 2 = (m : ℝ) ^ 2 + 4 :=
  Real.sq_sqrt (by positivity)

private lemma sqrt_sq_add_four_pos (m : ℕ) : 0 < √((m : ℝ) ^ 2 + 4) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma sqrt_zero_sq_add_four : √((0 : ℝ) ^ 2 + 4) = 2 := by
  rw [show (0 : ℝ) ^ 2 + 4 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

private lemma sqrt_two_sq_add_four : √((2 : ℝ) ^ 2 + 4) = 2 * √2 := by
  rw [show (2 : ℝ) ^ 2 + 4 = (2 : ℝ) ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma sqrt_four_sq_add_four : √((4 : ℝ) ^ 2 + 4) = 2 * √5 := by
  rw [show (4 : ℝ) ^ 2 + 4 = (2 : ℝ) ^ 2 * 5 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- At `m = 0`, the zeroth metallic ratio equals `1`. -/
@[simp, grind =]
theorem metallicRatio_zero : metallicRatio 0 = 1 := by
  rw [metallicRatio_def]; push_cast; rw [sqrt_zero_sq_add_four]; norm_num

/-- At `m = 0`, the zeroth metallic conjugate equals `-1`. -/
@[simp, grind =]
theorem metallicConj_zero : metallicConj 0 = -1 := by
  rw [metallicConj_def]; push_cast; rw [sqrt_zero_sq_add_four]; norm_num

/-- At `m = 1`, the first metallic ratio coincides with the golden ratio `Real.goldenRatio`. -/
@[simp, grind =]
theorem metallicRatio_one : metallicRatio 1 = goldenRatio := by
  rw [metallicRatio_def, goldenRatio]
  norm_num

/-- At `m = 1`, the first metallic conjugate coincides with `Real.goldenConj`. -/
@[simp, grind =]
theorem metallicConj_one : metallicConj 1 = goldenConj := by
  rw [metallicConj_def, goldenConj]
  norm_num

/-- At `m = 2`, the second metallic ratio (the silver ratio) equals `1 + √2`. -/
theorem metallicRatio_two : metallicRatio 2 = 1 + √2 := by
  rw [metallicRatio_def]; push_cast; rw [sqrt_two_sq_add_four]; ring

/-- At `m = 2`, the second metallic conjugate equals `1 - √2`. -/
theorem metallicConj_two : metallicConj 2 = 1 - √2 := by
  rw [metallicConj_def]; push_cast; rw [sqrt_two_sq_add_four]; ring

/-- The reciprocal of the silver ratio `Real.metallicRatio 2` equals `√2 - 1`. -/
theorem inv_metallicRatio_two : (metallicRatio 2)⁻¹ = √2 - 1 := by
  rw [metallicRatio_two]
  apply inv_eq_of_mul_eq_one_right
  calc (1 + √2) * (√2 - 1) = √2 ^ 2 - 1 := by ring
    _ = 1 := by rw [Real.sq_sqrt (by positivity)]; norm_num

/-- At `m = 4`, the fourth metallic ratio equals `2 + √5`. -/
theorem metallicRatio_four : metallicRatio 4 = 2 + √5 := by
  rw [metallicRatio_def]; push_cast; rw [sqrt_four_sq_add_four]; ring

/-- At `m = 4`, the fourth metallic conjugate equals `2 - √5`. -/
theorem metallicConj_four : metallicConj 4 = 2 - √5 := by
  rw [metallicConj_def]; push_cast; rw [sqrt_four_sq_add_four]; ring

/-- The fourth metallic ratio equals the cube of the golden ratio:
`metallicRatio 4 = goldenRatio ^ 3`. -/
theorem metallicRatio_four_eq_goldenRatio_cube : metallicRatio 4 = goldenRatio ^ 3 := by
  rw [metallicRatio_four]
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  calc 2 + √5 = 2 * goldenRatio + 1 := by rw [goldenRatio]; ring
    _ = goldenRatio * (goldenRatio + 1) := by linarith [hsq]
    _ = goldenRatio ^ 3 := by rw [← hsq]; ring

/-- The reciprocal of `Real.metallicRatio 4` equals `√5 - 2`. -/
theorem inv_metallicRatio_four : (metallicRatio 4)⁻¹ = √5 - 2 := by
  rw [metallicRatio_four]
  apply inv_eq_of_mul_eq_one_right
  calc (2 + √5) * (√5 - 2) = √5 ^ 2 - 4 := by ring
    _ = 1 := by rw [Real.sq_sqrt (by positivity)]; norm_num

/-- The reciprocal of `Real.metallicRatio 4` equals `(goldenRatio ^ 3)⁻¹`. -/
theorem inv_metallicRatio_four_eq_inv_goldenRatio_cube :
    (metallicRatio 4)⁻¹ = (goldenRatio ^ 3)⁻¹ := by
  rw [metallicRatio_four_eq_goldenRatio_cube]

/-! ### 2. Positivity, order bounds, strict monotonicity, and injectivity -/

/-- Every metallic ratio `Real.metallicRatio m` is strictly positive. -/
theorem metallicRatio_pos (m : ℕ) : 0 < metallicRatio m := by
  rw [metallicRatio_def]
  have h := sqrt_sq_add_four_pos m
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- Every metallic ratio `Real.metallicRatio m` is nonzero. -/
theorem metallicRatio_ne_zero (m : ℕ) : metallicRatio m ≠ 0 :=
  (metallicRatio_pos m).ne'

/-- Every metallic ratio satisfies `1 ≤ metallicRatio m`. -/
theorem one_le_metallicRatio (m : ℕ) : 1 ≤ metallicRatio m := by
  rw [metallicRatio_def]
  have h2 : (2 : ℝ) ≤ √((m : ℝ) ^ 2 + 4) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (m : ℝ)])
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- The sequence `Real.metallicRatio` is strictly increasing on `ℕ`. -/
theorem strictMono_metallicRatio : StrictMono metallicRatio := by
  intro m₁ m₂ hm
  rw [metallicRatio_def, metallicRatio_def]
  have hmR : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm
  have hsq : (m₁ : ℝ) ^ 2 + 4 < (m₂ : ℝ) ^ 2 + 4 := by
    have hm₁ : (0 : ℝ) ≤ m₁ := m₁.cast_nonneg
    nlinarith
  have hsqrt : √((m₁ : ℝ) ^ 2 + 4) < √((m₂ : ℝ) ^ 2 + 4) :=
    Real.sqrt_lt_sqrt (by positivity) hsq
  linarith

/-- The map `Real.metallicRatio : ℕ → ℝ` is injective. -/
theorem metallicRatio_injective : Function.Injective metallicRatio :=
  strictMono_metallicRatio.injective

/-- For `1 ≤ m`, the metallic ratio satisfies `1 < metallicRatio m`. -/
theorem one_lt_metallicRatio {m : ℕ} (hm : 1 ≤ m) : 1 < metallicRatio m := by
  rw [← metallicRatio_zero]
  exact strictMono_metallicRatio hm

private lemma natCast_lt_sqrt_sq_add_four (m : ℕ) : (m : ℝ) < √((m : ℝ) ^ 2 + 4) := by
  conv_lhs => rw [← Real.sqrt_sq m.cast_nonneg]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

private lemma sqrt_sq_add_four_le_add_two (m : ℕ) : √((m : ℝ) ^ 2 + 4) ≤ (m : ℝ) + 2 := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2)]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma sqrt_sq_add_four_lt_add_two {m : ℕ} (hm : 1 ≤ m) :
    √((m : ℝ) ^ 2 + 4) < (m : ℝ) + 2 := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2)]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- For every `m : ℕ`, `(m : ℝ) < metallicRatio m`. -/
theorem natCast_lt_metallicRatio (m : ℕ) : (m : ℝ) < metallicRatio m := by
  rw [metallicRatio_def]
  linarith [natCast_lt_sqrt_sq_add_four m]

/-- For every `m : ℕ`, `metallicRatio m ≤ (m : ℝ) + 1` (with equality at `m = 0`). -/
theorem metallicRatio_le_natCast_add_one (m : ℕ) : metallicRatio m ≤ (m : ℝ) + 1 := by
  rw [metallicRatio_def]
  linarith [sqrt_sq_add_four_le_add_two m]

/-- For `1 ≤ m`, `metallicRatio m < (m : ℝ) + 1`. -/
theorem metallicRatio_lt_natCast_add_one {m : ℕ} (hm : 1 ≤ m) :
    metallicRatio m < (m : ℝ) + 1 := by
  rw [metallicRatio_def]
  linarith [sqrt_sq_add_four_lt_add_two hm]

/-- Every metallic conjugate `Real.metallicConj m` is strictly negative. -/
theorem metallicConj_neg (m : ℕ) : metallicConj m < 0 := by
  rw [metallicConj_def]
  linarith [natCast_lt_sqrt_sq_add_four m]

/-- Every metallic conjugate `Real.metallicConj m` is nonzero. -/
theorem metallicConj_ne_zero (m : ℕ) : metallicConj m ≠ 0 :=
  (metallicConj_neg m).ne

/-- Every metallic conjugate satisfies `-1 ≤ metallicConj m`. -/
theorem neg_one_le_metallicConj (m : ℕ) : -1 ≤ metallicConj m := by
  rw [metallicConj_def]
  linarith [sqrt_sq_add_four_le_add_two m]

/-- For `1 ≤ m`, `-1 < metallicConj m`. -/
theorem neg_one_lt_metallicConj {m : ℕ} (hm : 1 ≤ m) : -1 < metallicConj m := by
  rw [metallicConj_def]
  linarith [sqrt_sq_add_four_lt_add_two hm]

/-- The reciprocal `(metallicRatio m)⁻¹` is strictly positive for every `m : ℕ`. -/
theorem inv_metallicRatio_pos (m : ℕ) : 0 < (metallicRatio m)⁻¹ :=
  inv_pos.mpr (metallicRatio_pos m)

/-- For every `m : ℕ`, `(metallicRatio m)⁻¹ ≤ 1`. -/
theorem inv_metallicRatio_le_one (m : ℕ) : (metallicRatio m)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_metallicRatio m)

/-- For `1 ≤ m`, `(metallicRatio m)⁻¹ < 1`. -/
theorem inv_metallicRatio_lt_one {m : ℕ} (hm : 1 ≤ m) : (metallicRatio m)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_metallicRatio hm)

/-! ### 3. Algebraic, Vieta, quadratic-root, and Cayley-transform identities -/

/-- Defining quadratic relation `metallicRatio m ^ 2 = (m : ℝ) * metallicRatio m + 1`. -/
theorem metallicRatio_sq (m : ℕ) : metallicRatio m ^ 2 = (m : ℝ) * metallicRatio m + 1 := by
  rw [metallicRatio_def]
  calc (((m : ℝ) + √((m : ℝ) ^ 2 + 4)) / 2) ^ 2
    _ = ((m : ℝ) ^ 2 + 2 * (m : ℝ) * √((m : ℝ) ^ 2 + 4) + √((m : ℝ) ^ 2 + 4) ^ 2) / 4 := by ring
    _ = ((m : ℝ) ^ 2 + 2 * (m : ℝ) * √((m : ℝ) ^ 2 + 4) + ((m : ℝ) ^ 2 + 4)) / 4 := by
      rw [sq_sqrt_sq_add_four]
    _ = (m : ℝ) * (((m : ℝ) + √((m : ℝ) ^ 2 + 4)) / 2) + 1 := by ring

/-- Defining quadratic relation `metallicConj m ^ 2 = (m : ℝ) * metallicConj m + 1`. -/
theorem metallicConj_sq (m : ℕ) : metallicConj m ^ 2 = (m : ℝ) * metallicConj m + 1 := by
  rw [metallicConj_def]
  calc (((m : ℝ) - √((m : ℝ) ^ 2 + 4)) / 2) ^ 2
    _ = ((m : ℝ) ^ 2 - 2 * (m : ℝ) * √((m : ℝ) ^ 2 + 4) + √((m : ℝ) ^ 2 + 4) ^ 2) / 4 := by ring
    _ = ((m : ℝ) ^ 2 - 2 * (m : ℝ) * √((m : ℝ) ^ 2 + 4) + ((m : ℝ) ^ 2 + 4)) / 4 := by
      rw [sq_sqrt_sq_add_four]
    _ = (m : ℝ) * (((m : ℝ) - √((m : ℝ) ^ 2 + 4)) / 2) + 1 := by ring

/-- Trace identity `metallicRatio m + metallicConj m = m`. -/
@[simp, grind =]
theorem metallicRatio_add_metallicConj (m : ℕ) : metallicRatio m + metallicConj m = m := by
  rw [metallicRatio_def, metallicConj_def]
  ring

/-- Radical difference identity `metallicRatio m - metallicConj m = √((m : ℝ) ^ 2 + 4)`. -/
theorem metallicRatio_sub_metallicConj (m : ℕ) :
    metallicRatio m - metallicConj m = √((m : ℝ) ^ 2 + 4) := by
  rw [metallicRatio_def, metallicConj_def]
  ring

/-- Norm identity `metallicRatio m * metallicConj m = -1`. -/
@[simp, grind =]
theorem metallicRatio_mul_metallicConj (m : ℕ) : metallicRatio m * metallicConj m = -1 := by
  rw [metallicRatio_def, metallicConj_def]
  calc ((m : ℝ) + √((m : ℝ) ^ 2 + 4)) / 2 * (((m : ℝ) - √((m : ℝ) ^ 2 + 4)) / 2)
    _ = ((m : ℝ) ^ 2 - √((m : ℝ) ^ 2 + 4) ^ 2) / 4 := by ring
    _ = ((m : ℝ) ^ 2 - ((m : ℝ) ^ 2 + 4)) / 4 := by rw [sq_sqrt_sq_add_four]
    _ = -1 := by ring

/-- The reciprocal of `Real.metallicRatio m` equals `-Real.metallicConj m`. -/
theorem inv_metallicRatio_eq_neg_metallicConj (m : ℕ) :
    (metallicRatio m)⁻¹ = -metallicConj m := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg, metallicRatio_mul_metallicConj, neg_neg]

/-- Explicit radical formula `(metallicRatio m)⁻¹ = (√((m : ℝ) ^ 2 + 4) - (m : ℝ)) / 2`. -/
theorem inv_metallicRatio (m : ℕ) :
    (metallicRatio m)⁻¹ = (√((m : ℝ) ^ 2 + 4) - (m : ℝ)) / 2 := by
  rw [inv_metallicRatio_eq_neg_metallicConj, metallicConj_def]
  ring

/-- The real roots of `x ^ 2 - (m : ℝ) * x - 1 = 0` are precisely `metallicRatio m` and
`metallicConj m`. -/
theorem sq_sub_mul_sub_one_eq_zero_iff (m : ℕ) (x : ℝ) :
    x ^ 2 - (m : ℝ) * x - 1 = 0 ↔ x = metallicRatio m ∨ x = metallicConj m := by
  have hfac : x ^ 2 - (m : ℝ) * x - 1 = (x - metallicRatio m) * (x - metallicConj m) := by
    calc x ^ 2 - (m : ℝ) * x - 1
      _ = x ^ 2 - (metallicRatio m + metallicConj m) * x + (-1) := by
        rw [metallicRatio_add_metallicConj]; ring
      _ = x ^ 2 - (metallicRatio m + metallicConj m) * x +
            metallicRatio m * metallicConj m := by
        rw [metallicRatio_mul_metallicConj]
      _ = (x - metallicRatio m) * (x - metallicConj m) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The real roots of `t ^ 2 + (m : ℝ) * t - 1 = 0` are precisely `(metallicRatio m)⁻¹` and
`-metallicRatio m`. -/
theorem sq_add_mul_sub_one_eq_zero_iff (m : ℕ) (t : ℝ) :
    t ^ 2 + (m : ℝ) * t - 1 = 0 ↔ t = (metallicRatio m)⁻¹ ∨ t = -metallicRatio m := by
  have hfac : t ^ 2 + (m : ℝ) * t - 1 = (t - (metallicRatio m)⁻¹) * (t + metallicRatio m) := by
    have hdiff : metallicRatio m - (metallicRatio m)⁻¹ = m := by
      rw [inv_metallicRatio_eq_neg_metallicConj, sub_neg_eq_add, metallicRatio_add_metallicConj]
    have hmul : (metallicRatio m)⁻¹ * metallicRatio m = 1 :=
      inv_mul_cancel₀ (metallicRatio_ne_zero m)
    calc t ^ 2 + (m : ℝ) * t - 1
      _ = t ^ 2 + (metallicRatio m - (metallicRatio m)⁻¹) * t -
            (metallicRatio m)⁻¹ * metallicRatio m := by rw [hdiff, hmul]
      _ = (t - (metallicRatio m)⁻¹) * (t + metallicRatio m) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Quotient representation of the squared reciprocal metallic ratio:
`((metallicRatio m)⁻¹) ^ 2 = (√((m : ℝ) ^ 2 + 4) - (m : ℝ)) / (√((m : ℝ) ^ 2 + 4) + (m : ℝ))`. -/
theorem inv_metallicRatio_sq_eq_div (m : ℕ) :
    ((metallicRatio m)⁻¹) ^ 2 =
      (√((m : ℝ) ^ 2 + 4) - (m : ℝ)) / (√((m : ℝ) ^ 2 + 4) + (m : ℝ)) := by
  have hden : 0 < √((m : ℝ) ^ 2 + 4) + (m : ℝ) :=
    add_pos_of_pos_of_nonneg (sqrt_sq_add_four_pos m) m.cast_nonneg
  rw [eq_div_iff hden.ne', inv_metallicRatio]
  calc ((√((m : ℝ) ^ 2 + 4) - (m : ℝ)) / 2) ^ 2 * (√((m : ℝ) ^ 2 + 4) + (m : ℝ))
    _ = ((√((m : ℝ) ^ 2 + 4) ^ 2 - (m : ℝ) ^ 2) * (√((m : ℝ) ^ 2 + 4) - (m : ℝ))) / 4 := by ring
    _ = (((m : ℝ) ^ 2 + 4 - (m : ℝ) ^ 2) * (√((m : ℝ) ^ 2 + 4) - (m : ℝ))) / 4 := by
      rw [sq_sqrt_sq_add_four]
    _ = √((m : ℝ) ^ 2 + 4) - (m : ℝ) := by ring

/-- Cayley-transform characterization of the squared reciprocal metallic ratio on `[0, ∞)`:
`(1 - x) / (1 + x) = ((metallicRatio m)⁻¹) ^ 2` holds if and only if
`x = (m : ℝ) / √((m : ℝ) ^ 2 + 4)`. -/
theorem div_sub_div_add_eq_inv_metallicRatio_sq_iff {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (1 - x) / (1 + x) = ((metallicRatio m)⁻¹) ^ 2 ↔ x = (m : ℝ) / √((m : ℝ) ^ 2 + 4) := by
  have h1x : 0 < 1 + x := by linarith
  have hS : 0 < √((m : ℝ) ^ 2 + 4) := sqrt_sq_add_four_pos m
  have hSm : 0 < √((m : ℝ) ^ 2 + 4) + (m : ℝ) :=
    add_pos_of_pos_of_nonneg hS m.cast_nonneg
  rw [inv_metallicRatio_sq_eq_div, div_eq_div_iff h1x.ne' hSm.ne', eq_div_iff hS.ne']
  constructor <;> intro h <;> linarith

/-! ### 4. Non-square discriminants, `ℚ(√(m ^ 2 + 4))` membership, and irrationality -/

/-- For every `m ≥ 1`, the discriminant `m ^ 2 + 4` is not a square in `ℕ`. -/
theorem not_isSquare_sq_add_four {m : ℕ} (hm : 1 ≤ m) : ¬ IsSquare (m ^ 2 + 4) := by
  rintro ⟨k, hk⟩
  have hmk : m < k := by nlinarith
  have hsq : (m + 1) * (m + 1) ≤ k * k := Nat.mul_le_mul hmk hmk
  have hm1 : m = 1 := by nlinarith
  subst hm1
  have hk2 : 2 ≤ k := hmk
  have hk3 : k < 3 := by nlinarith
  have hk_eq : k = 2 := by omega
  subst hk_eq
  norm_num at hk

private lemma metallicRatio_eq_ratCast_add (m : ℕ) :
    metallicRatio m = (((m : ℚ) / 2 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * √((m ^ 2 + 4 : ℕ) : ℝ) := by
  rw [metallicRatio_def]
  push_cast
  ring

private lemma metallicConj_eq_ratCast_add (m : ℕ) :
    metallicConj m = (((m : ℚ) / 2 : ℚ) : ℝ) + ((-1 / 2 : ℚ) : ℝ) * √((m ^ 2 + 4 : ℕ) : ℝ) := by
  rw [metallicConj_def]
  push_cast
  ring

/-- Every metallic ratio `Real.metallicRatio m` belongs to `ℚ(√(m ^ 2 + 4))`. -/
theorem isRatSqrt_metallicRatio (m : ℕ) : IsRatSqrt (m ^ 2 + 4) (metallicRatio m) :=
  isRatSqrt_iff.mpr ⟨(m : ℚ) / 2, 1 / 2, metallicRatio_eq_ratCast_add m⟩

/-- Every metallic conjugate `Real.metallicConj m` belongs to `ℚ(√(m ^ 2 + 4))`. -/
theorem isRatSqrt_metallicConj (m : ℕ) : IsRatSqrt (m ^ 2 + 4) (metallicConj m) :=
  isRatSqrt_iff.mpr ⟨(m : ℚ) / 2, -1 / 2, metallicConj_eq_ratCast_add m⟩

/-- Every reciprocal metallic ratio `(Real.metallicRatio m)⁻¹` belongs to `ℚ(√(m ^ 2 + 4))`. -/
theorem isRatSqrt_inv_metallicRatio (m : ℕ) : IsRatSqrt (m ^ 2 + 4) (metallicRatio m)⁻¹ :=
  (isRatSqrt_metallicRatio m).inv

/-- For `1 ≤ m`, the Galois conjugate of `Real.metallicRatio m` in `ℚ(√(m ^ 2 + 4))` equals
`Real.metallicConj m`. -/
theorem isRatSqrt_metallicRatio_conj {m : ℕ} (hm : 1 ≤ m) :
    (isRatSqrt_metallicRatio m).conj = metallicConj m := by
  rw [(isRatSqrt_metallicRatio m).conj_eq_of_eq (not_isSquare_sq_add_four hm)
    (metallicRatio_eq_ratCast_add m), metallicConj_def]
  push_cast
  ring

/-- For `1 ≤ m`, the metallic ratio `Real.metallicRatio m` is irrational. -/
theorem irrational_metallicRatio {m : ℕ} (hm : 1 ≤ m) : Irrational (metallicRatio m) := by
  rw [metallicRatio_eq_ratCast_add]
  exact (irrational_rat_add_rat_mul_sqrt_natCast_iff (not_isSquare_sq_add_four hm)).mpr
    (by norm_num)

/-- For `1 ≤ m`, the metallic conjugate `Real.metallicConj m` is irrational. -/
theorem irrational_metallicConj {m : ℕ} (hm : 1 ≤ m) : Irrational (metallicConj m) := by
  rw [metallicConj_eq_ratCast_add]
  exact (irrational_rat_add_rat_mul_sqrt_natCast_iff (not_isSquare_sq_add_four hm)).mpr
    (by norm_num)

/-- For `1 ≤ m`, the reciprocal metallic ratio `(Real.metallicRatio m)⁻¹` is irrational. -/
theorem irrational_inv_metallicRatio {m : ℕ} (hm : 1 ≤ m) :
    Irrational (metallicRatio m)⁻¹ :=
  (irrational_metallicRatio hm).inv

/-- At `m = 0`, `Real.metallicRatio 0 = 1` is rational and hence not irrational. -/
theorem not_irrational_metallicRatio_zero : ¬ Irrational (metallicRatio 0) := by
  rw [metallicRatio_zero]
  exact not_irrational_one

end Real

end
