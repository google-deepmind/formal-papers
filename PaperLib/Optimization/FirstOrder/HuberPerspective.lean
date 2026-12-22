/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

/-!
# Perspective of the Huber Loss, Short-Step Gains, and Sublevel Inversion

In conditional-gradient (Frank–Wolfe) and clipped smooth descent methods, minimizing a scalar
quadratic upper model `γ ↦ -γ * x + M * d / 2 * γ ^ 2` over unit step sizes `γ ∈ [0, 1]` yields a
single-step objective gain equal to the perspective of `unitHuberLoss` evaluated at gap `x` and
curvature scale `b = M * d`. Bridging `huberPerspective` to `TauCeti.realPerspective` and
`VariationalAnalysis.huberLoss` under standard Lean axioms provides joint convexity, finite-sum
subadditivity, an infimal-convolution quadratic envelope on `[0, +∞)`, and exact sublevel
inversion.

## Main declarations

* `Optimization.unitHuberLoss`, `Optimization.huberSlope`: unit Huber loss (bridged to
  `VariationalAnalysis.huberLoss 1` via `unitHuberLoss_eq_huberLoss`) and clipped slope, with
  envelope bounds (`abs_sub_half_le_unitHuberLoss`, `sub_half_le_unitHuberLoss`,
  `unitHuberLoss_le_sq_div_two`), monotonicity (`strictMonoOn_unitHuberLoss_Ici`), supporting
  subgradient (`unitHuberLoss_add_huberSlope_mul_le`), and convexity
  (`convexOn_univ_unitHuberLoss`, `strictConvexOn_Icc_unitHuberLoss`).
* `Optimization.huberPerspective`: perspective of `unitHuberLoss`, bridged via
  `huberPerspective_eq_realPerspective` and `huberPerspective_eq_huberLoss`, with joint/strict
  convexity (`convexOn_huberPerspective`, `strictConvex_huberPerspective_of_ne`), homogeneity,
  tangent/quadratic bounds, and monotonicity/antitonicity.
* `Optimization.shortStepCoeff`: clipped short-step minimizer on `[0, 1]` with optimality
  (`isMinOn_shortStepCoeff`) and exact Huber perspective gain
  (`shortStepCoeff_quad_eq_huberPerspective`, `mul_sub_quad_le_huberPerspective`).
* `Optimization.huberPerspective_sum_le`, `Optimization.huberPerspective_add_le`,
  `Optimization.huberPerspective_le_sub_sq_div_add`, `Optimization.isLeast_sub_sq_div_add`,
  `Optimization.huberPerspective_le_iff`: degenerate-safe subadditivity, quadratic envelope on
  `[0, +∞)`, sublevel inversion, and strictness/tightness witnesses.

## References

* Gábor Braun, Jannis Halbey, Sebastian Pokutta, Zev Woodstock, *Flexible block-iterative
  analysis for the Frank-Wolfe algorithm*, arXiv:2409.06931 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Set
open scoped BigOperators

namespace Optimization

/-! ### Unit Huber loss and clipped slope -/

section UnitHuberLoss

/-- The *unit Huber loss* `x ^ 2 / 2` on `|x| ≤ 1` and `|x| - 1 / 2` on `|x| > 1`. -/
noncomputable def unitHuberLoss (x : ℝ) : ℝ := if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2

/-- The defining `ite` formula of `unitHuberLoss`. -/
theorem unitHuberLoss_def (x : ℝ) :
    unitHuberLoss x = if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2 := by rfl

/-- Identification of `unitHuberLoss` with `VariationalAnalysis.huberLoss 1`. -/
theorem unitHuberLoss_eq_huberLoss (x : ℝ) :
    unitHuberLoss x = VariationalAnalysis.huberLoss 1 x := by
  rw [unitHuberLoss_def, VariationalAnalysis.huberLoss_def, mul_one]

@[simp, grind =] theorem unitHuberLoss_zero : unitHuberLoss 0 = 0 := by
  rw [unitHuberLoss_def]; norm_num

@[simp, grind =] theorem unitHuberLoss_one : unitHuberLoss 1 = 1 / 2 := by
  rw [unitHuberLoss_def]; norm_num

@[simp, grind =] theorem unitHuberLoss_neg (x : ℝ) : unitHuberLoss (-x) = unitHuberLoss x := by
  simp only [unitHuberLoss_def, abs_neg, neg_sq]

@[simp, grind =] theorem unitHuberLoss_abs (x : ℝ) : unitHuberLoss |x| = unitHuberLoss x := by
  simp only [unitHuberLoss_def, abs_abs, sq_abs]

/-- On the quadratic core `|x| ≤ 1`, `unitHuberLoss x = x ^ 2 / 2`. -/
theorem unitHuberLoss_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : unitHuberLoss x = x ^ 2 / 2 := by
  rw [unitHuberLoss_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- On the outer region `1 ≤ |x|` (including `|x| = 1`), `unitHuberLoss x = |x| - 1 / 2`. -/
theorem unitHuberLoss_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : unitHuberLoss x = |x| - 1 / 2 := by
  rw [unitHuberLoss_def]; split_ifs with h
  · have habs : |x| = 1 := le_antisymm h hx
    rw [show x ^ 2 = 1 by rw [← sq_abs, habs, one_pow], habs]; ring
  · rfl

/-- `unitHuberLoss` is nonnegative everywhere on `ℝ`. -/
theorem unitHuberLoss_nonneg (x : ℝ) : 0 ≤ unitHuberLoss x := by
  rw [unitHuberLoss_def]; split_ifs with h
  · positivity
  · linarith

/-- `unitHuberLoss x = 0` if and only if `x = 0`. -/
@[simp, grind =] theorem unitHuberLoss_eq_zero_iff {x : ℝ} : unitHuberLoss x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [unitHuberLoss_def] at h; split_ifs at h with hx
  · nlinarith [sq_nonneg x]
  · linarith

/-- `0 < unitHuberLoss x` if and only if `x ≠ 0`. -/
theorem unitHuberLoss_pos_iff {x : ℝ} : 0 < unitHuberLoss x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (unitHuberLoss_nonneg x), ne_comm, Ne,
    unitHuberLoss_eq_zero_iff]

/-- Global symmetric affine lower bound `|x| - 1 / 2 ≤ unitHuberLoss x`. -/
theorem abs_sub_half_le_unitHuberLoss (x : ℝ) : |x| - 1 / 2 ≤ unitHuberLoss x := by
  rw [unitHuberLoss_def]; split_ifs <;> nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

/-- Global affine lower bound `x - 1 / 2 ≤ unitHuberLoss x`. -/
theorem sub_half_le_unitHuberLoss (x : ℝ) : x - 1 / 2 ≤ unitHuberLoss x :=
  (sub_le_sub_right (le_abs_self x) _).trans (abs_sub_half_le_unitHuberLoss x)

/-- Global quadratic upper bound `unitHuberLoss x ≤ x ^ 2 / 2`. -/
theorem unitHuberLoss_le_sq_div_two (x : ℝ) : unitHuberLoss x ≤ x ^ 2 / 2 := by
  rw [unitHuberLoss_def]; split_ifs <;> nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

/-- `unitHuberLoss` is strictly increasing on `[0, +∞)`. -/
theorem strictMonoOn_unitHuberLoss_Ici : StrictMonoOn unitHuberLoss (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have ha₁ : |x₁| = x₁ := abs_of_nonneg hx₁
  have ha₂ : |x₂| = x₂ := abs_of_nonneg hx₂
  have hx₁_nn : 0 ≤ x₁ := hx₁
  by_cases h₂ : x₂ ≤ 1
  · rw [unitHuberLoss_of_abs_le_one (ha₁.trans_le (hlt.le.trans h₂)),
      unitHuberLoss_of_abs_le_one (ha₂.trans_le h₂)]
    nlinarith
  · push Not at h₂
    rw [unitHuberLoss_of_one_le_abs (x := x₂) (by linarith), ha₂]
    by_cases h₁ : x₁ ≤ 1
    · rw [unitHuberLoss_of_abs_le_one (ha₁.trans_le h₁)]; nlinarith
    · push Not at h₁
      rw [unitHuberLoss_of_one_le_abs (x := x₁) (by linarith), ha₁]; linarith

/-- `unitHuberLoss` is nondecreasing on `[0, +∞)`. -/
theorem monotoneOn_unitHuberLoss_Ici : MonotoneOn unitHuberLoss (Ici 0) :=
  strictMonoOn_unitHuberLoss_Ici.monotoneOn

/-- `unitHuberLoss` is monotone with respect to absolute values. -/
theorem unitHuberLoss_mono_abs {x₁ x₂ : ℝ} (hle : |x₁| ≤ |x₂|) :
    unitHuberLoss x₁ ≤ unitHuberLoss x₂ := by
  rw [← unitHuberLoss_abs x₁, ← unitHuberLoss_abs x₂]
  exact monotoneOn_unitHuberLoss_Ici (abs_nonneg x₁) (abs_nonneg x₂) hle

/-- The *clipped unit slope* `max (-1) (min 1 y)` associated with `unitHuberLoss`. -/
noncomputable def huberSlope (y : ℝ) : ℝ := max (-1) (min 1 y)

/-- The defining formula of `huberSlope`. -/
theorem huberSlope_def (y : ℝ) : huberSlope y = max (-1) (min 1 y) := by rfl

@[simp, grind =] theorem huberSlope_zero : huberSlope 0 = 0 := by rw [huberSlope_def]; norm_num

/-- `huberSlope` takes values in `[-1, 1]`. -/
theorem huberSlope_mem_Icc (y : ℝ) : huberSlope y ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Global first-order supporting inequality for `unitHuberLoss`: for all `x y : ℝ`,
`unitHuberLoss y + huberSlope y * (x - y) ≤ unitHuberLoss x`. -/
theorem unitHuberLoss_add_huberSlope_mul_le (x y : ℝ) :
    unitHuberLoss y + huberSlope y * (x - y) ≤ unitHuberLoss x := by
  by_cases hy_hi : 1 < y
  · have hslope : huberSlope y = 1 := by
      rw [huberSlope_def, min_eq_left hy_hi.le, max_eq_right (by norm_num)]
    have hy_val : unitHuberLoss y = y - 1 / 2 := by
      rw [unitHuberLoss_of_one_le_abs (by linarith [le_abs_self y]), abs_of_pos (by linarith)]
    rw [hslope, hy_val]; linarith [sub_half_le_unitHuberLoss x]
  · push Not at hy_hi
    by_cases hy_lo : y < -1
    · have hslope : huberSlope y = -1 := by
        rw [huberSlope_def, min_eq_right hy_hi, max_eq_left hy_lo.le]
      have hy_val : unitHuberLoss y = -y - 1 / 2 := by
        rw [unitHuberLoss_of_one_le_abs (by linarith [neg_le_abs y]), abs_of_neg (by linarith)]
      rw [hslope, hy_val]; linarith [abs_sub_half_le_unitHuberLoss x, neg_le_abs x]
    · push Not at hy_lo
      have hy_abs : |y| ≤ 1 := abs_le.2 ⟨hy_lo, hy_hi⟩
      have hslope : huberSlope y = y := by
        rw [huberSlope_def, min_eq_right hy_hi, max_eq_right hy_lo]
      rw [hslope, unitHuberLoss_of_abs_le_one hy_abs]
      by_cases hx_abs : |x| ≤ 1
      · rw [unitHuberLoss_of_abs_le_one hx_abs]; nlinarith [sq_nonneg (x - y)]
      · push Not at hx_abs
        rw [unitHuberLoss_of_one_le_abs hx_abs.le]
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hx_abs ⊢; nlinarith [sq_nonneg (1 - y)]
        · rw [abs_of_neg hx0] at hx_abs ⊢; nlinarith [sq_nonneg (1 + y)]

/-- `unitHuberLoss` is globally convex on `ℝ`. -/
theorem convexOn_univ_unitHuberLoss : ConvexOn ℝ univ unitHuberLoss := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set y : ℝ := a * x₁ + b * x₂
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_left (unitHuberLoss_add_huberSlope_mul_le x₁ y) ha)
    (mul_le_mul_of_nonneg_left (unitHuberLoss_add_huberSlope_mul_le x₂ y) hb)
  have hcomb : a * (unitHuberLoss y + huberSlope y * (x₁ - y)) +
      b * (unitHuberLoss y + huberSlope y * (x₂ - y)) =
      (a + b) * unitHuberLoss y + huberSlope y * (y - (a + b) * y) := by ring
  rw [hcomb, hab] at hsum; linarith

/-- `unitHuberLoss` is strictly convex on its quadratic core `[-1, 1]`. -/
theorem strictConvexOn_Icc_unitHuberLoss : StrictConvexOn ℝ (Icc (-1) 1) unitHuberLoss := by
  refine ⟨convex_Icc (-1) 1, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
  have hmem := (convex_Icc (-1 : ℝ) 1) hx₁ hx₂ ha.le hb.le hab
  simp only [smul_eq_mul] at hmem ⊢
  rw [unitHuberLoss_of_abs_le_one (abs_le.2 hmem), unitHuberLoss_of_abs_le_one (abs_le.2 hx₁),
    unitHuberLoss_of_abs_le_one (abs_le.2 hx₂)]
  have hdiff_pos : 0 < a * b * (x₁ - x₂) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hne))
  have hid : a * (x₁ ^ 2 / 2) + b * (x₂ ^ 2 / 2) - (a * x₁ + b * x₂) ^ 2 / 2 =
      ((a + b) * (a * x₁ ^ 2 + b * x₂ ^ 2) - (a * x₁ + b * x₂) ^ 2) / 2 -
        (a + b - 1) * (a * x₁ ^ 2 + b * x₂ ^ 2) / 2 := by ring
  have hlagrange : (a + b) * (a * x₁ ^ 2 + b * x₂ ^ 2) - (a * x₁ + b * x₂) ^ 2 =
      a * b * (x₁ - x₂) ^ 2 := by ring
  rw [hlagrange, hab, sub_self, zero_mul, zero_div, sub_zero] at hid; linarith

end UnitHuberLoss

/-! ### Huber perspective function -/

section HuberPerspective

/-- The *Huber perspective function* `x ^ 2 / (2 * b)` for `0 < b` and `|x| ≤ b`,
`|x| - b / 2` for `0 < b` and `|x| > b`, and `0` for `b ≤ 0`. -/
noncomputable def huberPerspective (x b : ℝ) : ℝ :=
  if 0 < b then (if |x| ≤ b then x ^ 2 / (2 * b) else |x| - b / 2) else 0

/-- The defining `ite` formula of `huberPerspective`. -/
theorem huberPerspective_def (x b : ℝ) :
    huberPerspective x b =
      if 0 < b then (if |x| ≤ b then x ^ 2 / (2 * b) else |x| - b / 2) else 0 := by rfl

/-- Exact identification of `huberPerspective x b` with
`TauCeti.realPerspective unitHuberLoss (x, b)`. -/
theorem huberPerspective_eq_realPerspective (x b : ℝ) :
    huberPerspective x b = TauCeti.realPerspective unitHuberLoss (x, b) := by
  by_cases hb : 0 < b
  · rw [huberPerspective_def, ite_eq_left_iff.mpr fun h ↦ absurd hb h,
      TauCeti.realPerspective_of_pos unitHuberLoss hb]
    simp only [smul_eq_mul, unitHuberLoss_def]
    have habs : |b⁻¹ * x| = |x| / b := by rw [abs_mul, abs_inv, abs_of_pos hb, inv_mul_eq_div]
    have hiff : |b⁻¹ * x| ≤ 1 ↔ |x| ≤ b := by rw [habs, div_le_one hb]
    by_cases hx : |x| ≤ b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hiff.2 hx) h]; field_simp [hb.ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
        ite_eq_right_iff.mpr fun h ↦ absurd (hiff.1 h) hx, habs]; field_simp [hb.ne']
  · rw [huberPerspective_def, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
      TauCeti.realPerspective_of_nonpos unitHuberLoss (not_lt.1 hb)]

/-- Exact identification of `huberPerspective x b` for `0 < b` with
`VariationalAnalysis.huberLoss b x`. -/
theorem huberPerspective_eq_huberLoss {b : ℝ} (hb : 0 < b) (x : ℝ) :
    huberPerspective x b = VariationalAnalysis.huberLoss b x := by
  rw [huberPerspective_def, ite_eq_left_iff.mpr fun h ↦ absurd hb h,
    VariationalAnalysis.huberLoss_def]

@[simp, grind =] theorem huberPerspective_one_right (x : ℝ) :
    huberPerspective x 1 = unitHuberLoss x := by
  rw [huberPerspective_eq_realPerspective, TauCeti.realPerspective_one]

/-- On nonpositive curvature scales `b ≤ 0`, `huberPerspective x b = 0`. -/
theorem huberPerspective_of_nonpos {b : ℝ} (hb : b ≤ 0) (x : ℝ) : huberPerspective x b = 0 := by
  rw [huberPerspective_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hb)]

@[simp, grind =] theorem huberPerspective_zero_left (b : ℝ) : huberPerspective 0 b = 0 := by
  by_cases hb : 0 < b
  · rw [huberPerspective_def, ite_eq_left_iff.mpr fun h ↦ absurd hb h, abs_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hb.le h]; ring
  · exact huberPerspective_of_nonpos (not_lt.1 hb) 0

@[simp, grind =] theorem huberPerspective_zero_right (x : ℝ) : huberPerspective x 0 = 0 :=
  huberPerspective_of_nonpos le_rfl x

@[simp, grind =] theorem huberPerspective_neg_left (x b : ℝ) :
    huberPerspective (-x) b = huberPerspective x b := by
  simp only [huberPerspective_def, abs_neg, neg_sq]

@[simp, grind =] theorem huberPerspective_abs_left (x b : ℝ) :
    huberPerspective |x| b = huberPerspective x b := by
  simp only [huberPerspective_def, abs_abs, sq_abs]

/-- In the quadratic regime `0 < b` and `|x| ≤ b`, `huberPerspective x b = x ^ 2 / (2 * b)`. -/
theorem huberPerspective_of_abs_le {x b : ℝ} (hb : 0 < b) (hx : |x| ≤ b) :
    huberPerspective x b = x ^ 2 / (2 * b) := by
  rw [huberPerspective_eq_huberLoss hb, VariationalAnalysis.huberLoss_of_abs_le hx]

/-- In the affine regime `0 < b` and `b ≤ |x|` (including `|x| = b`),
`huberPerspective x b = |x| - b / 2`. -/
theorem huberPerspective_of_le_abs {x b : ℝ} (hb : 0 < b) (hx : b ≤ |x|) :
    huberPerspective x b = |x| - b / 2 := by
  rw [huberPerspective_def, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
  split_ifs with h
  · have habs : |x| = b := le_antisymm h hx
    have hsq : x ^ 2 = b ^ 2 := by rw [← sq_abs, habs]
    rw [hsq, habs]; field_simp [hb.ne']; ring
  · rfl

/-- At the transition point `x = b > 0`, `huberPerspective b b = b / 2`. -/
theorem huberPerspective_self_pos {b : ℝ} (hb : 0 < b) : huberPerspective b b = b / 2 := by
  rw [huberPerspective_of_le_abs hb (by rw [abs_of_pos hb]), abs_of_pos hb]; ring

/-- `huberPerspective x b` is nonnegative for all `x b : ℝ`. -/
theorem huberPerspective_nonneg (x b : ℝ) : 0 ≤ huberPerspective x b := by
  by_cases hb : 0 < b
  · rw [huberPerspective_eq_realPerspective, TauCeti.realPerspective_of_pos unitHuberLoss hb]
    exact mul_nonneg hb.le (unitHuberLoss_nonneg _)
  · rw [huberPerspective_of_nonpos (not_lt.1 hb)]

/-- For `0 < b`, `huberPerspective x b = 0` if and only if `x = 0`. -/
theorem huberPerspective_eq_zero_iff {x b : ℝ} (hb : 0 < b) :
    huberPerspective x b = 0 ↔ x = 0 := by
  rw [huberPerspective_eq_realPerspective, TauCeti.realPerspective_of_pos unitHuberLoss hb,
    mul_eq_zero, or_iff_right hb.ne', unitHuberLoss_eq_zero_iff, smul_eq_mul,
    mul_eq_zero, or_iff_right (inv_ne_zero hb.ne')]

/-- For `0 < b`, `0 < huberPerspective x b` if and only if `x ≠ 0`. -/
theorem huberPerspective_pos_iff {x b : ℝ} (hb : 0 < b) : 0 < huberPerspective x b ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (huberPerspective_nonneg x b), ne_comm, Ne,
    huberPerspective_eq_zero_iff hb]

/-- Joint convexity of `(x, b) ↦ huberPerspective x b` on `{p : ℝ × ℝ | 0 < p.2}`. -/
theorem convexOn_huberPerspective :
    ConvexOn ℝ {p : ℝ × ℝ | 0 < p.2} (fun p ↦ huberPerspective p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ huberPerspective p.1 p.2) =
      TauCeti.realPerspective unitHuberLoss :=
    funext fun ⟨x, b⟩ ↦ huberPerspective_eq_realPerspective x b
  have hset : {p : ℝ × ℝ | 0 < p.2} =
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ (univ : Set ℝ)} := by ext p; simp
  rw [hfun, hset]; exact TauCeti.convexOn_realPerspective convexOn_univ_unitHuberLoss

/-- Strict convexity of `huberPerspective` along non-radial segments inside the quadratic cone
`{(x, b) | 0 < b ∧ |x| ≤ b}`. -/
theorem strictConvex_huberPerspective_of_ne {p₁ p₂ : ℝ × ℝ} (hp₁ : 0 < p₁.2) (hx₁ : |p₁.1| ≤ p₁.2)
    (hp₂ : 0 < p₂.2) (hx₂ : |p₂.1| ≤ p₂.2) (hne : p₁.1 / p₁.2 ≠ p₂.1 / p₂.2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    huberPerspective (α * p₁.1 + β * p₂.1) (α * p₁.2 + β * p₂.2) <
      α * huberPerspective p₁.1 p₁.2 + β * huberPerspective p₂.1 p₂.2 := by
  rcases p₁ with ⟨x₁, b₁⟩; rcases p₂ with ⟨x₂, b₂⟩
  have hm₁ : (x₁, b₁) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Icc (-1 : ℝ) 1} := by
    refine ⟨hp₁, abs_le.1 ?_⟩
    rwa [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hp₁, inv_mul_eq_div, div_le_one hp₁]
  have hm₂ : (x₂, b₂) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Icc (-1 : ℝ) 1} := by
    refine ⟨hp₂, abs_le.1 ?_⟩
    rwa [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hp₂, inv_mul_eq_div, div_le_one hp₂]
  have hne' : b₁⁻¹ • x₁ ≠ b₂⁻¹ • x₂ := by simpa [smul_eq_mul, inv_mul_eq_div] using hne
  have hlt := TauCeti.strictConvex_realPerspective_of_ne strictConvexOn_Icc_unitHuberLoss hm₁ hm₂
    hne' hα hβ hαβ
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← huberPerspective_eq_realPerspective]
    using hlt

/-- Positive homogeneity of degree `1` of `huberPerspective` for `0 < c`. -/
theorem huberPerspective_smul_of_pos {c : ℝ} (hc : 0 < c) (x b : ℝ) :
    huberPerspective (c * x) (c * b) = c * huberPerspective x b := by
  by_cases hb : 0 < b
  · rw [huberPerspective_eq_realPerspective, huberPerspective_eq_realPerspective]
    exact TauCeti.realPerspective_smul_of_pos unitHuberLoss hc (p := (x, b)) hb
  · have hcb : c * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hb)
    rw [huberPerspective_of_nonpos hcb, huberPerspective_of_nonpos (not_lt.1 hb), mul_zero]

/-- Nonnegative homogeneity of degree `1` of `huberPerspective` for `0 ≤ c`. -/
theorem huberPerspective_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x b : ℝ) :
    huberPerspective (c * x) (c * b) = c * huberPerspective x b := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp
  · exact huberPerspective_smul_of_pos hc' x b

/-- Symmetric tangent lower bound `|x| - b / 2 ≤ huberPerspective x b` for `0 < b`. -/
theorem abs_sub_div_two_le_huberPerspective {b : ℝ} (hb : 0 < b) (x : ℝ) :
    |x| - b / 2 ≤ huberPerspective x b := by
  rw [huberPerspective_eq_realPerspective, TauCeti.realPerspective_of_pos unitHuberLoss hb]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_sub_half_le_unitHuberLoss (b⁻¹ • x)) hb.le)
  simp only [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hb]; field_simp [hb.ne']; exact le_rfl

/-- Tangent lower bound `x - b / 2 ≤ huberPerspective x b` for `0 < b`. -/
theorem sub_div_two_le_huberPerspective {b : ℝ} (hb : 0 < b) (x : ℝ) :
    x - b / 2 ≤ huberPerspective x b :=
  (sub_le_sub_right (le_abs_self x) _).trans (abs_sub_div_two_le_huberPerspective hb x)

/-- Quadratic upper bound `huberPerspective x b ≤ x ^ 2 / (2 * b)` for `0 < b`. -/
theorem huberPerspective_le_sq_div {b : ℝ} (hb : 0 < b) (x : ℝ) :
    huberPerspective x b ≤ x ^ 2 / (2 * b) := by
  rw [huberPerspective_eq_realPerspective, TauCeti.realPerspective_of_pos unitHuberLoss hb]
  refine (mul_le_mul_of_nonneg_left (unitHuberLoss_le_sq_div_two (b⁻¹ • x)) hb.le).trans_eq ?_
  simp only [smul_eq_mul]; field_simp [hb.ne']

/-- Strict monotonicity of `x ↦ huberPerspective x b` on `[0, +∞)` for `0 < b`. -/
theorem huberPerspective_strictMono_left {x₁ x₂ b : ℝ} (hb : 0 < b) (hx₁ : 0 ≤ x₁)
    (hlt : x₁ < x₂) : huberPerspective x₁ b < huberPerspective x₂ b := by
  rw [huberPerspective_eq_realPerspective, huberPerspective_eq_realPerspective,
    TauCeti.realPerspective_of_pos unitHuberLoss hb,
    TauCeti.realPerspective_of_pos unitHuberLoss hb]
  simp only [smul_eq_mul]
  have hlt' : b⁻¹ * x₁ < b⁻¹ * x₂ := mul_lt_mul_of_pos_left hlt (inv_pos.2 hb)
  have hx₁' : 0 ≤ b⁻¹ * x₁ := mul_nonneg (inv_pos.2 hb).le hx₁
  exact mul_lt_mul_of_pos_left (strictMonoOn_unitHuberLoss_Ici hx₁' (hx₁'.trans hlt'.le) hlt') hb

/-- Monotonicity of `x ↦ huberPerspective x b` on `[0, +∞)` for every `b : ℝ`. -/
theorem huberPerspective_mono_left {x₁ x₂ b : ℝ} (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) :
    huberPerspective x₁ b ≤ huberPerspective x₂ b := by
  by_cases hb : 0 < b
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (huberPerspective_strictMono_left hb hx₁ hlt).le
  · rw [huberPerspective_of_nonpos (not_lt.1 hb), huberPerspective_of_nonpos (not_lt.1 hb)]

/-- Monotonicity of `huberPerspective` in `|x|` for every `b : ℝ`. -/
theorem huberPerspective_mono_abs {x₁ x₂ b : ℝ} (hle : |x₁| ≤ |x₂|) :
    huberPerspective x₁ b ≤ huberPerspective x₂ b := by
  rw [← huberPerspective_abs_left x₁, ← huberPerspective_abs_left x₂]
  exact huberPerspective_mono_left (abs_nonneg x₁) hle

/-- Antitonicity of `b ↦ huberPerspective x b` on `(0, +∞)`. -/
theorem huberPerspective_anti_right {x b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hle : b₁ ≤ b₂) :
    huberPerspective x b₂ ≤ huberPerspective x b₁ := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hle
  rw [← huberPerspective_abs_left x b₂, ← huberPerspective_abs_left x b₁]
  set u : ℝ := |x|
  have hu : 0 ≤ u := abs_nonneg x
  by_cases hu₁ : u ≤ b₁
  · rw [huberPerspective_of_abs_le hb₂ (by rw [abs_of_nonneg hu]; exact hu₁.trans hle),
      huberPerspective_of_abs_le hb₁ (by rwa [abs_of_nonneg hu])]
    exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
  · push Not at hu₁
    rw [huberPerspective_of_le_abs hb₁ (by rw [abs_of_nonneg hu]; exact hu₁.le), abs_of_nonneg hu]
    by_cases hu₂ : u ≤ b₂
    · rw [huberPerspective_of_abs_le hb₂ (by rwa [abs_of_nonneg hu])]
      have hu_pos : 0 < u := hb₁.trans hu₁
      have hdiv : u ^ 2 / (2 * b₂) ≤ u ^ 2 / (2 * u) :=
        div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
      have hhalf : u ^ 2 / (2 * u) = u / 2 := by field_simp [hu_pos.ne']
      linarith
    · push Not at hu₂
      rw [huberPerspective_of_le_abs hb₂ (by rw [abs_of_nonneg hu]; exact hu₂.le),
        abs_of_nonneg hu]
      linarith

end HuberPerspective

/-! ### Short-step scalar quadratic minimization identity -/

section ShortStep

/-- Clipped short-step coefficient `1` when `d = 0` and `min 1 (x / (M * d))` when `d ≠ 0`. -/
noncomputable def shortStepCoeff (x M d : ℝ) : ℝ := if d = 0 then 1 else min 1 (x / (M * d))

/-- The defining `ite` formula of `shortStepCoeff`. -/
theorem shortStepCoeff_def (x M d : ℝ) :
    shortStepCoeff x M d = if d = 0 then 1 else min 1 (x / (M * d)) := by rfl

@[simp, grind =] theorem shortStepCoeff_zero_right (x M : ℝ) : shortStepCoeff x M 0 = 1 := by
  rw [shortStepCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

@[simp, grind =] theorem shortStepCoeff_of_ne_zero (x M : ℝ) {d : ℝ} (hd : d ≠ 0) :
    shortStepCoeff x M d = min 1 (x / (M * d)) := by
  rw [shortStepCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd]

/-- `shortStepCoeff x M d ≤ 1` unconditionally for all `x M d : ℝ`. -/
theorem shortStepCoeff_le_one (x M d : ℝ) : shortStepCoeff x M d ≤ 1 := by
  rw [shortStepCoeff_def]; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- For `0 ≤ x`, `0 < M`, and `0 ≤ d`, `shortStepCoeff x M d` lies in `[0, 1]`. -/
theorem shortStepCoeff_mem_Icc {x M d : ℝ} (hx : 0 ≤ x) (hM : 0 < M) (hd : 0 ≤ d) :
    shortStepCoeff x M d ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, shortStepCoeff_le_one x M d⟩
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp
  · rw [shortStepCoeff_of_ne_zero x M hd_pos.ne']
    exact le_min zero_le_one (div_nonneg hx (mul_pos hM hd_pos).le)

/-- For `0 ≤ x`, `0 < M`, and `0 ≤ d`, `0 ≤ shortStepCoeff x M d`. -/
theorem shortStepCoeff_nonneg {x M d : ℝ} (hx : 0 ≤ x) (hM : 0 < M) (hd : 0 ≤ d) :
    0 ≤ shortStepCoeff x M d := (shortStepCoeff_mem_Icc hx hM hd).1

/-- Curvature-gap dominance `M * d * shortStepCoeff x M d ^ 2 ≤ shortStepCoeff x M d * x` for
`0 ≤ x`, `0 < M`, and `0 ≤ d`. -/
theorem mul_sq_shortStepCoeff_le {x M d : ℝ} (hx : 0 ≤ x) (hM : 0 < M) (hd : 0 ≤ d) :
    M * d * shortStepCoeff x M d ^ 2 ≤ shortStepCoeff x M d * x := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp [hx]
  · have hMd : 0 < M * d := mul_pos hM hd_pos
    have hγ₀ : 0 ≤ shortStepCoeff x M d := shortStepCoeff_nonneg hx hM hd
    have hle : shortStepCoeff x M d ≤ x / (M * d) := by
      rw [shortStepCoeff_of_ne_zero x M hd_pos.ne']; exact min_le_right _ _
    have hγmul := mul_le_mul_of_nonneg_left ((le_div_iff₀' hMd).1 hle) hγ₀
    linarith [show shortStepCoeff x M d * (M * d * shortStepCoeff x M d) =
      M * d * shortStepCoeff x M d ^ 2 by ring]

/-- `shortStepCoeff x M d` minimizes `γ ↦ -γ * x + M * d / 2 * γ ^ 2` over `γ ∈ [0, 1]` whenever
`0 ≤ x`, `0 < M`, and `0 ≤ d`. -/
theorem isMinOn_shortStepCoeff {x M d : ℝ} (hx : 0 ≤ x) (hM : 0 < M) (hd : 0 ≤ d) :
    IsMinOn (fun γ : ℝ ↦ -γ * x + M * d / 2 * γ ^ 2) (Icc 0 1) (shortStepCoeff x M d) := by
  rw [isMinOn_iff]; rintro γ ⟨hγ₀, hγ₁⟩
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp only [shortStepCoeff_zero_right, mul_zero, zero_div, zero_mul, add_zero]; nlinarith
  · set b : ℝ := M * d
    have hb : 0 < b := mul_pos hM hd_pos
    rw [shortStepCoeff_of_ne_zero x M hd_pos.ne']
    by_cases hxb : x ≤ b
    · rw [min_eq_right ((div_le_one hb).2 hxb)]
      have hdiff : (-γ * x + b / 2 * γ ^ 2) - (-(x / b) * x + b / 2 * (x / b) ^ 2) =
          (b * γ - x) ^ 2 / (2 * b) := by field_simp [hb.ne']; ring
      linarith [div_nonneg (sq_nonneg (b * γ - x)) (by positivity : (0 : ℝ) ≤ 2 * b)]
    · push Not at hxb
      rw [min_eq_left ((one_le_div hb).2 hxb.le)]
      have hdiff : (-γ * x + b / 2 * γ ^ 2) - (-1 * x + b / 2 * 1 ^ 2) =
          (1 - γ) * (x - b / 2 * (1 + γ)) := by ring
      linarith [mul_nonneg (by linarith : 0 ≤ 1 - γ) (by nlinarith : 0 ≤ x - b / 2 * (1 + γ))]

/-- Exact short-step gain identity: when `0 ≤ x`, `0 < M`, `0 ≤ d`, and `d = 0 → x = 0`,
`shortStepCoeff x M d * x - M * d / 2 * shortStepCoeff x M d ^ 2 = huberPerspective x (M * d)`. -/
theorem shortStepCoeff_quad_eq_huberPerspective {x M d : ℝ} (hx : 0 ≤ x) (hM : 0 < M)
    (hd : 0 ≤ d) (hzero : d = 0 → x = 0) :
    shortStepCoeff x M d * x - M * d / 2 * shortStepCoeff x M d ^ 2 =
      huberPerspective x (M * d) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · rw [hzero rfl]; simp
  · set b : ℝ := M * d
    have hb : 0 < b := mul_pos hM hd_pos
    rw [shortStepCoeff_of_ne_zero x M hd_pos.ne']
    by_cases hxb : x ≤ b
    · rw [min_eq_right ((div_le_one hb).2 hxb),
        huberPerspective_of_abs_le hb (by rwa [abs_of_nonneg hx])]; field_simp [hb.ne']; ring
    · push Not at hxb
      rw [min_eq_left ((one_le_div hb).2 hxb.le),
        huberPerspective_of_le_abs hb (by rw [abs_of_nonneg hx]; exact hxb.le), abs_of_nonneg hx]
      ring

/-- Variational upper bound: for every `γ ∈ [0, 1]`, `0 ≤ x`, `0 < M`, `0 ≤ d`, and
`d = 0 → x = 0`, one has `γ * x - M * d / 2 * γ ^ 2 ≤ huberPerspective x (M * d)`. -/
theorem mul_sub_quad_le_huberPerspective {x M d γ : ℝ} (hx : 0 ≤ x) (hM : 0 < M) (hd : 0 ≤ d)
    (hzero : d = 0 → x = 0) (hγ : γ ∈ Icc (0 : ℝ) 1) :
    γ * x - M * d / 2 * γ ^ 2 ≤ huberPerspective x (M * d) := by
  rw [← shortStepCoeff_quad_eq_huberPerspective hx hM hd hzero]
  linarith [show -shortStepCoeff x M d * x + M * d / 2 * shortStepCoeff x M d ^ 2 ≤
    -γ * x + M * d / 2 * γ ^ 2 from isMinOn_shortStepCoeff hx hM hd hγ]

end ShortStep

/-! ### Finite-sum subadditivity, quadratic envelope, and sublevel inversion -/

section SubadditivityEnvelopeInversion

/-- Finite-sum subadditivity of `huberPerspective` for positive curvature scales `0 < b i`. -/
theorem huberPerspective_sum_le_of_pos {ι : Type*} (s : Finset ι) (x b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) :
    huberPerspective (∑ i ∈ s, x i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, huberPerspective (x i) (b i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · simp only [huberPerspective_eq_realPerspective]
    exact (TauCeti.realPerspective_sum_le convexOn_univ_unitHuberLoss hs hb
      (fun _ _ ↦ mem_univ _)).2

/-- Degenerate-safe finite-sum subadditivity of `huberPerspective` for nonnegative curvature
scales `0 ≤ b i` satisfying zero-dominance `b i = 0 → x i = 0`. -/
theorem huberPerspective_sum_le {ι : Type*} (s : Finset ι) (x b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hzero : ∀ i ∈ s, b i = 0 → x i = 0) :
    huberPerspective (∑ i ∈ s, x i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, huberPerspective (x i) (b i) := by
  classical
  let sPos : Finset ι := s.filter (fun i ↦ 0 < b i)
  have hvanish : ∀ i ∈ s, i ∉ sPos → b i = 0 ∧ x i = 0 := by
    intro i hi hni
    have hbi : b i = 0 :=
      le_antisymm (not_lt.1 fun hpos ↦ hni (Finset.mem_filter.2 ⟨hi, hpos⟩)) (hb i hi)
    exact ⟨hbi, hzero i hi hbi⟩
  have hsum_x : ∑ i ∈ s, x i = ∑ i ∈ sPos, x i :=
    (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni ↦ (hvanish i hi hni).2).symm
  have hsum_b : ∑ i ∈ s, b i = ∑ i ∈ sPos, b i :=
    (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni ↦ (hvanish i hi hni).1).symm
  have hsum_h :
      ∑ i ∈ s, huberPerspective (x i) (b i) = ∑ i ∈ sPos, huberPerspective (x i) (b i) :=
    (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hni ↦ by
      rw [(hvanish i hi hni).1, huberPerspective_zero_right]).symm
  rw [hsum_x, hsum_b, hsum_h]
  exact huberPerspective_sum_le_of_pos sPos x b fun i hi ↦ (Finset.mem_filter.1 hi).2

/-- Binary subadditivity of `huberPerspective` for nonnegative zero-dominated curvature scales. -/
theorem huberPerspective_add_le {x₁ x₂ b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hz₁ : b₁ = 0 → x₁ = 0) (hz₂ : b₂ = 0 → x₂ = 0) :
    huberPerspective (x₁ + x₂) (b₁ + b₂) ≤ huberPerspective x₁ b₁ + huberPerspective x₂ b₂ := by
  have h := huberPerspective_sum_le (Finset.univ : Finset (Fin 2)) ![x₁, x₂] ![b₁, b₂]
    (by intro i _; fin_cases i <;> assumption) (by intro i _; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using h

/-- Binary subadditivity of `huberPerspective` for positive curvature scales. -/
theorem huberPerspective_add_le_of_pos {x₁ x₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    huberPerspective (x₁ + x₂) (b₁ + b₂) ≤ huberPerspective x₁ b₁ + huberPerspective x₂ b₂ :=
  huberPerspective_add_le hb₁.le hb₂.le (fun h ↦ absurd h hb₁.ne') (fun h ↦ absurd h hb₂.ne')

/-- Strict subadditivity of `huberPerspective` on non-collinear rays inside the quadratic cone
`|x₁| ≤ b₁`, `|x₂| ≤ b₂` (`x₁ / b₁ ≠ x₂ / b₂`). -/
theorem huberPerspective_add_lt_of_ne_div {x₁ x₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hx₁ : |x₁| ≤ b₁) (hx₂ : |x₂| ≤ b₂) (hne : x₁ / b₁ ≠ x₂ / b₂) :
    huberPerspective (x₁ + x₂) (b₁ + b₂) < huberPerspective x₁ b₁ + huberPerspective x₂ b₂ := by
  have hmid := strictConvex_huberPerspective_of_ne (p₁ := (x₁, b₁)) (p₂ := (x₂, b₂))
    hb₁ hx₁ hb₂ hx₂ hne (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hmul := mul_lt_mul_of_pos_left hmid (by norm_num : (0 : ℝ) < 2)
  rw [← huberPerspective_smul_of_pos (by norm_num : (0 : ℝ) < 2)] at hmul
  rw [show 2 * (1 / 2 * x₁ + 1 / 2 * x₂) = x₁ + x₂ by ring,
    show 2 * (1 / 2 * b₁ + 1 / 2 * b₂) = b₁ + b₂ by ring] at hmul
  linarith

/-- Concrete non-collinear witness mixing the quadratic and affine regimes (`3 / 2 < 7 / 4`). -/
theorem huberPerspective_add_lt_witness :
    huberPerspective (1 + 2) (2 + 1) = 3 / 2 ∧
      huberPerspective 1 2 + huberPerspective 2 1 = 7 / 4 ∧
      huberPerspective (1 + 2) (2 + 1) < huberPerspective 1 2 + huberPerspective 2 1 := by
  have h12 : huberPerspective 1 2 = 1 / 4 := by
    rw [huberPerspective_of_abs_le (by norm_num) (by norm_num)]; norm_num
  have h21 : huberPerspective 2 1 = 3 / 2 := by
    rw [huberPerspective_of_le_abs (by norm_num) (by norm_num)]; norm_num
  have h33 : huberPerspective (1 + 2) (2 + 1) = 3 / 2 := by norm_num [huberPerspective_def]
  exact ⟨h33, by rw [h12, h21]; norm_num, by rw [h12, h21, h33]; norm_num⟩

/-- Infimal-convolution quadratic envelope: for `0 ≤ x`, `0 ≤ c`, and `0 < b`,
`huberPerspective x b ≤ (x - c) ^ 2 / (2 * b) + c`. -/
theorem huberPerspective_le_sub_sq_div_add {x c b : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hb : 0 < b) :
    huberPerspective x b ≤ (x - c) ^ 2 / (2 * b) + c := by
  by_cases hxb : x ≤ b
  · rw [huberPerspective_of_abs_le hb (by rwa [abs_of_nonneg hx])]
    have hdiff : ((x - c) ^ 2 / (2 * b) + c) - x ^ 2 / (2 * b) =
        (c ^ 2 + 2 * c * (b - x)) / (2 * b) := by field_simp [hb.ne']; ring
    linarith [div_nonneg (by nlinarith : 0 ≤ c ^ 2 + 2 * c * (b - x))
      (by positivity : (0 : ℝ) ≤ 2 * b)]
  · push Not at hxb
    rw [huberPerspective_of_le_abs hb (by rw [abs_of_nonneg hx]; exact hxb.le), abs_of_nonneg hx]
    have hdiff : ((x - c) ^ 2 / (2 * b) + c) - (x - b / 2) =
        (x - c - b) ^ 2 / (2 * b) := by field_simp [hb.ne']; ring
    linarith [div_nonneg (sq_nonneg (x - c - b)) (by positivity : (0 : ℝ) ≤ 2 * b)]

/-- Exact attainment of the quadratic envelope at `c = max 0 (x - b)` for `0 ≤ x` and `0 < b`. -/
theorem huberPerspective_eq_sub_sq_div_add_max {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    huberPerspective x b = (x - max 0 (x - b)) ^ 2 / (2 * b) + max 0 (x - b) := by
  by_cases hxb : x ≤ b
  · rw [max_eq_left (sub_nonpos.2 hxb), sub_zero, add_zero,
      huberPerspective_of_abs_le hb (by rwa [abs_of_nonneg hx])]
  · push Not at hxb
    rw [max_eq_right (sub_nonneg.2 hxb.le),
      huberPerspective_of_le_abs hb (by rw [abs_of_nonneg hx]; exact hxb.le), abs_of_nonneg hx]
    field_simp [hb.ne']; ring

/-- For `0 ≤ x` and `0 < b`, `huberPerspective x b` is the least element of
`{(x - c) ^ 2 / (2 * b) + c | 0 ≤ c}`. -/
theorem isLeast_sub_sq_div_add {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    IsLeast ((fun c : ℝ ↦ (x - c) ^ 2 / (2 * b) + c) '' Ici 0) (huberPerspective x b) := by
  refine ⟨⟨max 0 (x - b), le_max_left 0 (x - b),
    (huberPerspective_eq_sub_sq_div_add_max hx hb).symm⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩; exact huberPerspective_le_sub_sq_div_add hx hc hb

/-- Concrete witness for quadratic-envelope tightness at `c = max 0 (x - b)` in both regimes,
with strict improvement over the unshifted quadratic bound when `b < x`. -/
theorem huberPerspective_quad_envelope_witness :
    huberPerspective 1 2 = (1 - max 0 (1 - 2)) ^ 2 / (2 * 2) + max 0 (1 - 2) ∧
      huberPerspective 3 1 = (3 - max 0 (3 - 1)) ^ 2 / (2 * 1) + max 0 (3 - 1) ∧
      huberPerspective 3 1 < 3 ^ 2 / (2 * 1) := by
  refine ⟨huberPerspective_eq_sub_sq_div_add_max (by norm_num) (by norm_num),
    huberPerspective_eq_sub_sq_div_add_max (by norm_num) (by norm_num), ?_⟩
  rw [huberPerspective_of_le_abs (by norm_num) (by norm_num)]; norm_num

/-- Sublevel-set inversion in the affine regime `b / 2 ≤ y`: for `0 < b` and `0 ≤ x`,
`huberPerspective x b ≤ y ↔ x ≤ y + b / 2`. -/
theorem huberPerspective_le_iff_of_half_le {x y b : ℝ} (hb : 0 < b) (hx : 0 ≤ x)
    (hy : b / 2 ≤ y) : huberPerspective x b ≤ y ↔ x ≤ y + b / 2 := by
  have hz_pos : 0 < y + b / 2 := by linarith
  have hy_eq : y = huberPerspective (y + b / 2) b := by
    rw [huberPerspective_of_le_abs hb (by rw [abs_of_pos hz_pos]; linarith), abs_of_pos hz_pos]
    ring
  have hsm : StrictMonoOn (fun u ↦ huberPerspective u b) (Ici 0) :=
    fun _ hu₁ _ _ hlt ↦ huberPerspective_strictMono_left hb hu₁ hlt
  conv_lhs => rw [hy_eq]
  exact hsm.le_iff_le hx hz_pos.le

/-- Sublevel-set inversion in the quadratic regime `0 ≤ y ≤ b / 2`: for `0 < b` and `0 ≤ x`,
`huberPerspective x b ≤ y ↔ x ≤ Real.sqrt (2 * b * y)`. -/
theorem huberPerspective_le_iff_of_le_half {x y b : ℝ} (hb : 0 < b) (hx : 0 ≤ x)
    (hy₀ : 0 ≤ y) (hy : y ≤ b / 2) :
    huberPerspective x b ≤ y ↔ x ≤ Real.sqrt (2 * b * y) := by
  set z : ℝ := Real.sqrt (2 * b * y)
  have h2by_nn : 0 ≤ 2 * b * y := mul_nonneg (by positivity) hy₀
  have hz_nn : 0 ≤ z := Real.sqrt_nonneg _
  have hz_le_b : z ≤ b := by rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hy_eq : y = huberPerspective z b := by
    rw [huberPerspective_of_abs_le hb (by rwa [abs_of_nonneg hz_nn]), Real.sq_sqrt h2by_nn]
    field_simp [hb.ne']
  have hsm : StrictMonoOn (fun u ↦ huberPerspective u b) (Ici 0) :=
    fun _ hu₁ _ _ hlt ↦ huberPerspective_strictMono_left hb hu₁ hlt
  conv_lhs => rw [hy_eq]
  exact hsm.le_iff_le hx hz_nn

/-- Unified sublevel-set inversion on `[0, +∞)`: for `0 < b`, `0 ≤ x`, and `0 ≤ y`,
`huberPerspective x b ≤ y ↔ x ≤ if y ≤ b / 2 then Real.sqrt (2 * b * y) else y + b / 2`. -/
theorem huberPerspective_le_iff {x y b : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    huberPerspective x b ≤ y ↔
      x ≤ if y ≤ b / 2 then Real.sqrt (2 * b * y) else y + b / 2 := by
  split_ifs with h
  · exact huberPerspective_le_iff_of_le_half hb hx hy h
  · exact huberPerspective_le_iff_of_half_le hb hx (not_le.1 h).le

end SubadditivityEnvelopeInversion

end Optimization
