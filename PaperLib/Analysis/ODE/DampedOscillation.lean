/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Analysis.ODE.Sturm

import Mathlib.Analysis.Calculus.Monotone

/-!
# Damped Second-Order Linear Oscillation, Sturm–Picone Comparison, and Barrier Invariance

Oscillation, non-oscillation, and exponential cone-invariance theory for second-order damped
linear equations `u''(t) + c * u'(t) + q(t) * u(t) = 0` and associated nonlinear differential
inequalities, built directly on `PaperLib.Analysis.ODE.Sturm` (`ODE.IsSturmLiouvilleSolOn`,
`ODE.sturm_picone_comparison`, `ODE.exists_mem_Ioo_eq_zero_of_lt_q`) and
`PaperLib.Analysis.ODE.Riccati` (`ODE.IsRiccatiSolOn`,
`ODE.isRiccatiSolOn_neg_div_of_quasiDeriv`, `ODE.coleHopfSol_quasiDeriv_correspondence`).

## Main declarations

* **Characteristic roots**: `ODE.dampedDiscriminant`, `ODE.dampedRoot1`, `ODE.dampedRoot2`,
  `ODE.dampedRoot1_add_dampedRoot2`, `ODE.dampedRoot1_sub_dampedRoot2`,
  `ODE.dampedRoot1_mul_dampedRoot2`, `ODE.dampedRoot1_char_poly`, `ODE.dampedRoot2_char_poly`,
  `ODE.damped_char_poly_factor`, `ODE.dampedRoot1_neg_of_pos`, `ODE.dampedRoot2_neg_of_pos`,
  `ODE.dampedRoot1_pos_of_neg`, `ODE.dampedRoot2_neg_of_neg`, `ODE.strictAnti_dampedRoot1_of_neg`,
  `ODE.strictAnti_dampedRoot2_of_neg`, `ODE.strictMonoOn_dampedRoot1_of_pos`,
  `ODE.strictAntiOn_dampedRoot2_of_pos`, `ODE.tendsto_dampedRoot1_atTop`,
  `ODE.dampedComplexRootPlus`, `ODE.dampedComplexRootMinus`, `ODE.conj_dampedComplexRootPlus`,
  `ODE.star_dampedComplexRootPlus`, `ODE.damped_char_poly_complex_factor`.
* **Integrating-factor bridges**: `ODE.isSturmLiouvilleSolOn_of_dampedSecondOrder`,
  `ODE.isSturmLiouvilleSolOn_exp_of_deriv`, `ODE.dampedSecondOrder_of_isSturmLiouvilleSolOn`,
  `ODE.isRiccatiSolOn_exp_neg_div_of_dampedSecondOrder`,
  `ODE.isRiccatiSolOn_neg_div_of_dampedSecondOrder`, `ODE.isRiccatiSolOn_div_of_dampedSecondOrder`.
* **Underdamped oscillation & Riccati blowup**: `ODE.underdampedRef`,
  `ODE.isSturmLiouvilleSolOn_underdampedRef`, `ODE.isSturmLiouvilleSolOn_underdampedRef_of_le`,
  `ODE.sturm_picone_underdamped`, `ODE.exists_zero_of_underdamped_lt_q`,
  `ODE.exists_zero_of_underdamped_ne_zero_endpoint`, `ODE.not_forall_pos_of_underdamped_le`,
  `ODE.not_forall_neg_of_underdamped_ge`, `ODE.not_forall_pos_Ici_of_underdamped_le`,
  `ODE.not_forall_neg_Ici_of_underdamped_ge`, `ODE.exists_zero_of_underdamped_dampedSecondOrder`,
  `ODE.exists_zero_of_underdamped_dampedSecondOrder_deriv`,
  `ODE.not_exists_isRiccatiSolOn_of_underdamped`.
* **Overdamped barrier**: `ODE.pos_of_overdamped_barrier`, `ODE.neg_of_overdamped_barrier`,
  `ODE.pos_of_overdamped_barrier_Ici`, `ODE.pos_of_overdamped_barrier_dampedRoot1`,
  `ODE.pos_of_overdamped_barrier_dampedRoot2`.
* **Witnesses**: `ODE.criticalDampedRef`, `ODE.isSturmLiouvilleSolOn_criticalDampedRef`,
  `ODE.isSturmLiouvilleSolOn_overdampedExp`, `ODE.witness_underdamped_sharp_half_period`,
  `ODE.witness_overdamped_sharp_barrier`, `ODE.witness_critical_damping_no_oscillation`,
  `ODE.not_exists_isRiccatiSolOn_underdamped_witness`.

## References

* Sachin Bhalekar, Jayvant Patade, *A Novel Third Order Numerical Method for Solving Volterra
  Integro-Differential Equations*, arXiv:1604.08863 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace ODE

/-! ### 1. Characteristic Roots and Discriminants -/

section CharacteristicRoots

/-- Discriminant `c ^ 2 - 4 * α` of the damped characteristic polynomial `r ^ 2 + c * r + α`. -/
def dampedDiscriminant (c α : ℝ) : ℝ := c ^ 2 - 4 * α

theorem dampedDiscriminant_def : dampedDiscriminant = fun c α : ℝ ↦ c ^ 2 - 4 * α := rfl

@[simp, grind =]
theorem dampedDiscriminant_apply (c α : ℝ) : dampedDiscriminant c α = c ^ 2 - 4 * α := rfl

theorem dampedDiscriminant_nonneg_iff (c α : ℝ) :
    0 ≤ dampedDiscriminant c α ↔ 4 * α ≤ c ^ 2 := sub_nonneg

theorem dampedDiscriminant_pos_iff (c α : ℝ) :
    0 < dampedDiscriminant c α ↔ 4 * α < c ^ 2 := sub_pos

theorem dampedDiscriminant_neg_iff (c α : ℝ) :
    dampedDiscriminant c α < 0 ↔ c ^ 2 < 4 * α := sub_neg

/-- Larger real root `(-c + √(c ^ 2 - 4 * α)) / 2` of `r ^ 2 + c * r + α = 0`
(totalized to `-c / 2` when `c ^ 2 < 4 * α`). -/
def dampedRoot1 (c α : ℝ) : ℝ := (-c + Real.sqrt (c ^ 2 - 4 * α)) / 2

theorem dampedRoot1_def :
    dampedRoot1 = fun c α : ℝ ↦ (-c + Real.sqrt (c ^ 2 - 4 * α)) / 2 := rfl

@[simp, grind =]
theorem dampedRoot1_apply (c α : ℝ) :
    dampedRoot1 c α = (-c + Real.sqrt (c ^ 2 - 4 * α)) / 2 := rfl

/-- Smaller real root `(-c - √(c ^ 2 - 4 * α)) / 2` of `r ^ 2 + c * r + α = 0`
(totalized to `-c / 2` when `c ^ 2 < 4 * α`). -/
def dampedRoot2 (c α : ℝ) : ℝ := (-c - Real.sqrt (c ^ 2 - 4 * α)) / 2

theorem dampedRoot2_def :
    dampedRoot2 = fun c α : ℝ ↦ (-c - Real.sqrt (c ^ 2 - 4 * α)) / 2 := rfl

@[simp, grind =]
theorem dampedRoot2_apply (c α : ℝ) :
    dampedRoot2 c α = (-c - Real.sqrt (c ^ 2 - 4 * α)) / 2 := rfl

/-- Vieta sum identity `dampedRoot1 c α + dampedRoot2 c α = -c`. -/
theorem dampedRoot1_add_dampedRoot2 (c α : ℝ) : dampedRoot1 c α + dampedRoot2 c α = -c := by
  simp only [dampedRoot1_apply, dampedRoot2_apply]; ring

/-- Difference identity `dampedRoot1 c α - dampedRoot2 c α = √(c ^ 2 - 4 * α)`. -/
theorem dampedRoot1_sub_dampedRoot2 (c α : ℝ) :
    dampedRoot1 c α - dampedRoot2 c α = Real.sqrt (c ^ 2 - 4 * α) := by
  simp only [dampedRoot1_apply, dampedRoot2_apply]; ring

/-- Vieta product identity `dampedRoot1 c α * dampedRoot2 c α = α` when `4 * α ≤ c ^ 2`. -/
theorem dampedRoot1_mul_dampedRoot2 {c α : ℝ} (h : 4 * α ≤ c ^ 2) :
    dampedRoot1 c α * dampedRoot2 c α = α := by
  simp only [dampedRoot1_apply, dampedRoot2_apply]
  linear_combination -(Real.sq_sqrt (sub_nonneg.2 h) / 4)

/-- `ODE.dampedRoot1 c α` solves `r ^ 2 + c * r + α = 0` when `4 * α ≤ c ^ 2`. -/
theorem dampedRoot1_char_poly {c α : ℝ} (h : 4 * α ≤ c ^ 2) :
    dampedRoot1 c α ^ 2 + c * dampedRoot1 c α + α = 0 := by
  simp only [dampedRoot1_apply]; linear_combination Real.sq_sqrt (sub_nonneg.2 h) / 4

/-- `ODE.dampedRoot2 c α` solves `r ^ 2 + c * r + α = 0` when `4 * α ≤ c ^ 2`. -/
theorem dampedRoot2_char_poly {c α : ℝ} (h : 4 * α ≤ c ^ 2) :
    dampedRoot2 c α ^ 2 + c * dampedRoot2 c α + α = 0 := by
  simp only [dampedRoot2_apply]; linear_combination Real.sq_sqrt (sub_nonneg.2 h) / 4

/-- Real quadratic factorization `r ^ 2 + c * r + α = (r - r₁) * (r - r₂)` when `4 * α ≤ c ^ 2`. -/
theorem damped_char_poly_factor {c α : ℝ} (h : 4 * α ≤ c ^ 2) (r : ℝ) :
    r ^ 2 + c * r + α = (r - dampedRoot1 c α) * (r - dampedRoot2 c α) := by
  linear_combination r * dampedRoot1_add_dampedRoot2 c α - dampedRoot1_mul_dampedRoot2 h

/-- Ordering `dampedRoot2 c α ≤ dampedRoot1 c α`. -/
theorem dampedRoot2_le_dampedRoot1 (c α : ℝ) : dampedRoot2 c α ≤ dampedRoot1 c α := by
  linarith [dampedRoot1_sub_dampedRoot2 c α, Real.sqrt_nonneg (c ^ 2 - 4 * α)]

/-- Strict ordering `dampedRoot2 c α < dampedRoot1 c α` when `4 * α < c ^ 2`. -/
theorem dampedRoot2_lt_dampedRoot1_of_gt {c α : ℝ} (h : 4 * α < c ^ 2) :
    dampedRoot2 c α < dampedRoot1 c α := by
  linarith [dampedRoot1_sub_dampedRoot2 c α, Real.sqrt_pos.2 (sub_pos.2 h)]

/-- For `0 < c` and `0 < α`, `dampedRoot1 c α < 0`. -/
theorem dampedRoot1_neg_of_pos {c α : ℝ} (hc : 0 < c) (hα : 0 < α) : dampedRoot1 c α < 0 := by
  have hlt := (Real.sqrt_lt' hc).2 (show c ^ 2 - 4 * α < c ^ 2 by linarith)
  simp only [dampedRoot1_apply]; linarith

/-- For `0 < c` and arbitrary `α : ℝ`, `dampedRoot2 c α < 0`. -/
theorem dampedRoot2_neg_of_pos {c : ℝ} (hc : 0 < c) (α : ℝ) : dampedRoot2 c α < 0 := by
  simp only [dampedRoot2_apply]; linarith [Real.sqrt_nonneg (c ^ 2 - 4 * α)]

private lemma abs_lt_sqrt_of_neg (c : ℝ) {α : ℝ} (hα : α < 0) :
    |c| < Real.sqrt (c ^ 2 - 4 * α) :=
  (Real.sqrt_sq_eq_abs c).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)

/-- For `α < 0` (saddle equilibrium), `0 < dampedRoot1 c α` for every `c : ℝ`. -/
theorem dampedRoot1_pos_of_neg (c : ℝ) {α : ℝ} (hα : α < 0) : 0 < dampedRoot1 c α := by
  simp only [dampedRoot1_apply]; linarith [(le_abs_self c).trans_lt (abs_lt_sqrt_of_neg c hα)]

/-- For `α < 0` (saddle equilibrium), `dampedRoot2 c α < 0` for every `c : ℝ`. -/
theorem dampedRoot2_neg_of_neg (c : ℝ) {α : ℝ} (hα : α < 0) : dampedRoot2 c α < 0 := by
  simp only [dampedRoot2_apply]; linarith [(neg_le_abs c).trans_lt (abs_lt_sqrt_of_neg c hα)]

/-- For `α < 0`, `c ↦ dampedRoot1 c α` is strictly antitone on `ℝ`. -/
theorem strictAnti_dampedRoot1_of_neg {α : ℝ} (hα : α < 0) :
    StrictAnti (fun c ↦ dampedRoot1 c α) := by
  intro c₁ c₂ hlt
  set s₁ := Real.sqrt (c₁ ^ 2 - 4 * α); set s₂ := Real.sqrt (c₂ ^ 2 - 4 * α)
  have hs₁ : c₁ < s₁ := (le_abs_self c₁).trans_lt (abs_lt_sqrt_of_neg c₁ hα)
  have hs₂ : c₂ < s₂ := (le_abs_self c₂).trans_lt (abs_lt_sqrt_of_neg c₂ hα)
  have hdiff : (s₂ - s₁) * (s₁ + s₂) = (c₂ - c₁) * (c₁ + c₂) := by
    linear_combination Real.sq_sqrt (show 0 ≤ c₂ ^ 2 - 4 * α by nlinarith) -
      Real.sq_sqrt (show 0 ≤ c₁ ^ 2 - 4 * α by nlinarith)
  have hpos : 0 < s₁ + s₂ :=
    add_pos (Real.sqrt_pos.2 (by nlinarith)) (Real.sqrt_pos.2 (by nlinarith))
  have : s₂ - s₁ < c₂ - c₁ := by
    nlinarith [mul_lt_mul_of_pos_left (add_lt_add hs₁ hs₂) (sub_pos.2 hlt)]
  simp only [dampedRoot1_apply]; linarith

/-- For `α < 0`, `c ↦ dampedRoot2 c α` is strictly antitone on `ℝ`. -/
theorem strictAnti_dampedRoot2_of_neg {α : ℝ} (hα : α < 0) :
    StrictAnti (fun c ↦ dampedRoot2 c α) := by
  intro c₁ c₂ hlt
  set s₁ := Real.sqrt (c₁ ^ 2 - 4 * α); set s₂ := Real.sqrt (c₂ ^ 2 - 4 * α)
  have hs₁ : -c₁ < s₁ := (neg_le_abs c₁).trans_lt (abs_lt_sqrt_of_neg c₁ hα)
  have hs₂ : -c₂ < s₂ := (neg_le_abs c₂).trans_lt (abs_lt_sqrt_of_neg c₂ hα)
  have hdiff : (s₁ - s₂) * (s₁ + s₂) = (c₂ - c₁) * (-(c₁ + c₂)) := by
    linear_combination Real.sq_sqrt (show 0 ≤ c₁ ^ 2 - 4 * α by nlinarith) -
      Real.sq_sqrt (show 0 ≤ c₂ ^ 2 - 4 * α by nlinarith)
  have hpos : 0 < s₁ + s₂ :=
    add_pos (Real.sqrt_pos.2 (by nlinarith)) (Real.sqrt_pos.2 (by nlinarith))
  have : s₁ - s₂ < c₂ - c₁ := by
    nlinarith [mul_lt_mul_of_pos_left (by linarith : -(c₁ + c₂) < s₁ + s₂) (sub_pos.2 hlt)]
  simp only [dampedRoot2_apply]; linarith

private lemma four_mul_le_sq_of_mem_Ici {α c : ℝ} (hα : 0 ≤ α) (hc : c ∈ Ici (2 * Real.sqrt α)) :
    4 * α ≤ c ^ 2 := by
  have h0 : 0 ≤ 2 * Real.sqrt α := mul_nonneg zero_le_two (Real.sqrt_nonneg α)
  have hsq : (2 * Real.sqrt α) ^ 2 = 4 * α := by rw [mul_pow, Real.sq_sqrt hα]; norm_num
  have hc' : 2 * Real.sqrt α ≤ c := hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc') (add_nonneg (h0.trans hc') h0)]

/-- For `0 < α`, `c ↦ dampedRoot2 c α` is strictly decreasing on `[2 * √α, ∞)`. -/
theorem strictAntiOn_dampedRoot2_of_pos {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun c ↦ dampedRoot2 c α) (Ici (2 * Real.sqrt α)) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have h0 : 0 ≤ c₁ := (mul_nonneg zero_le_two (Real.sqrt_nonneg α)).trans hc₁
  have hsqrt := Real.sqrt_lt_sqrt (sub_nonneg.2 (four_mul_le_sq_of_mem_Ici hα.le hc₁))
    (show c₁ ^ 2 - 4 * α < c₂ ^ 2 - 4 * α by nlinarith)
  simp only [dampedRoot2_apply]; linarith

/-- For `0 < α`, `c ↦ dampedRoot1 c α` is strictly increasing on `[2 * √α, ∞)`. -/
theorem strictMonoOn_dampedRoot1_of_pos {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun c ↦ dampedRoot1 c α) (Ici (2 * Real.sqrt α)) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hc₁_pos : 0 < c₁ := (mul_pos zero_lt_two (Real.sqrt_pos.2 hα)).trans_le hc₁
  have hr₂_lt := strictAntiOn_dampedRoot2_of_pos hα hc₁ hc₂ hlt
  have hr₂_neg₁ : dampedRoot2 c₁ α < 0 := dampedRoot2_neg_of_pos hc₁_pos α
  have hr₂_neg₂ : dampedRoot2 c₂ α < 0 := dampedRoot2_neg_of_pos (hc₁_pos.trans hlt) α
  have hm₁ : dampedRoot1 c₁ α = α / dampedRoot2 c₁ α :=
    eq_div_of_mul_eq hr₂_neg₁.ne (dampedRoot1_mul_dampedRoot2 (four_mul_le_sq_of_mem_Ici hα.le hc₁))
  have hm₂ : dampedRoot1 c₂ α = α / dampedRoot2 c₂ α :=
    eq_div_of_mul_eq hr₂_neg₂.ne (dampedRoot1_mul_dampedRoot2 (four_mul_le_sq_of_mem_Ici hα.le hc₂))
  dsimp only; rw [hm₁, hm₂]
  have hdiv : -(α / dampedRoot2 c₂ α) < -(α / dampedRoot2 c₁ α) := by
    simpa only [div_neg] using div_lt_div_of_pos_left hα (neg_pos.2 hr₂_neg₁) (neg_lt_neg hr₂_lt)
  linarith

/-- For every `α : ℝ`, the larger characteristic root `dampedRoot1 c α` tends to `0` as `c → ∞`. -/
theorem tendsto_dampedRoot1_atTop (α : ℝ) : Tendsto (fun c ↦ dampedRoot1 c α) atTop (𝓝 0) := by
  have hlim : Tendsto (fun c : ℝ ↦ |2 * α| / c) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (max 1 (2 * Real.sqrt |α|))] with c hc
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hc)
  have h4α : 4 * α ≤ c ^ 2 := (mul_le_mul_of_nonneg_left (le_abs_self α) (by norm_num)).trans
    (four_mul_le_sq_of_mem_Ici (abs_nonneg α) ((le_max_right _ _).trans hc))
  have hden : 0 < c + Real.sqrt (c ^ 2 - 4 * α) :=
    add_pos_of_pos_of_nonneg hc_pos (Real.sqrt_nonneg _)
  have hrat : dampedRoot1 c α = -(2 * α) / (c + Real.sqrt (c ^ 2 - 4 * α)) := by
    rw [dampedRoot1_apply, eq_div_iff hden.ne']
    linear_combination (Real.sq_sqrt (sub_nonneg.2 h4α)) / 2
  rw [Real.norm_eq_abs, hrat, abs_div, abs_neg, abs_of_pos hden]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc_pos
    (by linarith [Real.sqrt_nonneg (c ^ 2 - 4 * α)])

/-- Upper complex conjugate root `(-c / 2) + (√(4 * α - c ^ 2) / 2) * I` of
`z ^ 2 + c * z + α = 0`. -/
def dampedComplexRootPlus (c α : ℝ) : ℂ := ⟨-c / 2, Real.sqrt (4 * α - c ^ 2) / 2⟩

theorem dampedComplexRootPlus_def :
    dampedComplexRootPlus = fun c α : ℝ ↦ (⟨-c / 2, Real.sqrt (4 * α - c ^ 2) / 2⟩ : ℂ) := rfl

@[simp, grind =]
theorem dampedComplexRootPlus_re (c α : ℝ) : (dampedComplexRootPlus c α).re = -c / 2 := rfl

@[simp, grind =]
theorem dampedComplexRootPlus_im (c α : ℝ) :
    (dampedComplexRootPlus c α).im = Real.sqrt (4 * α - c ^ 2) / 2 := rfl

/-- Lower complex conjugate root `(-c / 2) - (√(4 * α - c ^ 2) / 2) * I` of
`z ^ 2 + c * z + α = 0`. -/
def dampedComplexRootMinus (c α : ℝ) : ℂ := ⟨-c / 2, -(Real.sqrt (4 * α - c ^ 2) / 2)⟩

theorem dampedComplexRootMinus_def :
    dampedComplexRootMinus =
      fun c α : ℝ ↦ (⟨-c / 2, -(Real.sqrt (4 * α - c ^ 2) / 2)⟩ : ℂ) := rfl

@[simp, grind =]
theorem dampedComplexRootMinus_re (c α : ℝ) : (dampedComplexRootMinus c α).re = -c / 2 := rfl

@[simp, grind =]
theorem dampedComplexRootMinus_im (c α : ℝ) :
    (dampedComplexRootMinus c α).im = -(Real.sqrt (4 * α - c ^ 2) / 2) := rfl

/-- Complex conjugation swaps `dampedComplexRootPlus` and `dampedComplexRootMinus`. -/
@[simp, grind =]
theorem conj_dampedComplexRootPlus (c α : ℝ) :
    starRingEnd ℂ (dampedComplexRootPlus c α) = dampedComplexRootMinus c α := by
  apply Complex.ext <;> simp

/-- `star` maps `dampedComplexRootPlus` to `dampedComplexRootMinus`. -/
theorem star_dampedComplexRootPlus (c α : ℝ) :
    star (dampedComplexRootPlus c α) = dampedComplexRootMinus c α := conj_dampedComplexRootPlus c α

/-- When `c ^ 2 < 4 * α`, `dampedComplexRootPlus c α` has strictly positive imaginary part. -/
theorem dampedComplexRootPlus_im_pos {c α : ℝ} (h : c ^ 2 < 4 * α) :
    0 < (dampedComplexRootPlus c α).im := div_pos (Real.sqrt_pos.2 (sub_pos.2 h)) zero_lt_two

/-- When `c ^ 2 < 4 * α`, `dampedComplexRootMinus c α` has strictly negative imaginary part. -/
theorem dampedComplexRootMinus_im_neg {c α : ℝ} (h : c ^ 2 < 4 * α) :
    (dampedComplexRootMinus c α).im < 0 :=
  neg_lt_zero.2 (div_pos (Real.sqrt_pos.2 (sub_pos.2 h)) zero_lt_two)

/-- Vieta sum of `dampedComplexRootPlus` and `dampedComplexRootMinus`. -/
theorem dampedComplexRootPlus_add_minus (c α : ℝ) :
    dampedComplexRootPlus c α + dampedComplexRootMinus c α = -(c : ℂ) := by
  apply Complex.ext <;> simp [sub_eq_add_neg]

/-- Vieta product of `dampedComplexRootPlus` and `dampedComplexRootMinus` when `c ^ 2 ≤ 4 * α`. -/
theorem dampedComplexRootPlus_mul_minus {c α : ℝ} (h : c ^ 2 ≤ 4 * α) :
    dampedComplexRootPlus c α * dampedComplexRootMinus c α = (α : ℂ) := by
  have hsq : Real.sqrt (4 * α - c ^ 2) ^ 2 = 4 * α - c ^ 2 := Real.sq_sqrt (sub_nonneg.2 h)
  apply Complex.ext
  · simp only [Complex.mul_re, dampedComplexRootPlus_re, dampedComplexRootMinus_re,
      dampedComplexRootPlus_im, dampedComplexRootMinus_im, Complex.ofReal_re]
    linear_combination hsq / 4
  · simp only [Complex.mul_im, dampedComplexRootPlus_re, dampedComplexRootMinus_re,
      dampedComplexRootPlus_im, dampedComplexRootMinus_im, Complex.ofReal_im]; ring

/-- Complex quadratic factorization `z ^ 2 + c * z + α = (z - z₊) * (z - z₋)` for
`c ^ 2 ≤ 4 * α`. -/
theorem damped_char_poly_complex_factor {c α : ℝ} (h : c ^ 2 ≤ 4 * α) (z : ℂ) :
    z ^ 2 + (c : ℂ) * z + (α : ℂ) =
      (z - dampedComplexRootPlus c α) * (z - dampedComplexRootMinus c α) := by
  linear_combination z * dampedComplexRootPlus_add_minus c α - dampedComplexRootPlus_mul_minus h

/-- `ODE.dampedComplexRootPlus c α` solves `z ^ 2 + c * z + α = 0` when `c ^ 2 ≤ 4 * α`. -/
theorem dampedComplexRootPlus_char_poly {c α : ℝ} (h : c ^ 2 ≤ 4 * α) :
    dampedComplexRootPlus c α ^ 2 + (c : ℂ) * dampedComplexRootPlus c α + (α : ℂ) = 0 := by
  rw [damped_char_poly_complex_factor h, sub_self, zero_mul]

/-- `ODE.dampedComplexRootMinus c α` solves `z ^ 2 + c * z + α = 0` when `c ^ 2 ≤ 4 * α`. -/
theorem dampedComplexRootMinus_char_poly {c α : ℝ} (h : c ^ 2 ≤ 4 * α) :
    dampedComplexRootMinus c α ^ 2 + (c : ℂ) * dampedComplexRootMinus c α + (α : ℂ) = 0 := by
  rw [damped_char_poly_complex_factor h, sub_self, mul_zero]

end CharacteristicRoots

/-! ### 2. Sturm–Liouville and Riccati Integrating-Factor Bridges -/

section IntegratingFactorBridge

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  (((hasDerivAt_id' t).const_mul c).exp).congr_deriv (by ring)

private lemma hasDerivAt_exp_neg_half (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-c * s / 2)) ((-c / 2) * Real.exp (-c * t / 2)) t :=
  ((((hasDerivAt_id' t).const_mul (-c)).div_const 2).exp).congr_deriv (by ring)

private lemma exp_neg_mul_exp (a : ℝ) : Real.exp (-a) * Real.exp a = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **Sturm–Liouville integrating-factor bridge.** Every solution `(u, u')` of
`u'' + c * u' + q(t) * u = 0` on `I` satisfies `ODE.IsSturmLiouvilleSolOn` with weight
`p(t) = exp (c * t)`, potential `exp (c * t) * q(t)`, and quasi-derivative `exp (c * t) * u'(t)`. -/
theorem isSturmLiouvilleSolOn_of_dampedSecondOrder {c : ℝ} {q u u' : ℝ → ℝ} {I : Set ℝ}
    (hu : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t)
    (hu' : ∀ t ∈ I, HasDerivWithinAt u' (-(c * u' t + q t * u t)) I t) :
    IsSturmLiouvilleSolOn (fun t ↦ Real.exp (c * t)) (fun t ↦ Real.exp (c * t) * q t)
      u (fun t ↦ Real.exp (c * t) * u' t) I := by
  rw [isSturmLiouvilleSolOn_iff]
  intro t ht; have hpos : 0 < Real.exp (c * t) := Real.exp_pos _
  exact ⟨hpos, (hu t ht).congr_deriv (by field_simp [hpos.ne']),
    (((hasDerivAt_exp_const_mul c t).hasDerivWithinAt).fun_mul (hu' t ht)).congr_deriv (by ring)⟩

/-- Specialization of `ODE.isSturmLiouvilleSolOn_of_dampedSecondOrder` to `deriv u` and
`deriv (deriv u)`. -/
theorem isSturmLiouvilleSolOn_exp_of_deriv {c : ℝ} {q u : ℝ → ℝ} {I : Set ℝ}
    (hu : ∀ t ∈ I, HasDerivWithinAt u (deriv u t) I t)
    (hu' : ∀ t ∈ I, HasDerivWithinAt (deriv u) (deriv (deriv u) t) I t)
    (heq : ∀ t ∈ I, deriv (deriv u) t + c * deriv u t + q t * u t = 0) :
    IsSturmLiouvilleSolOn (fun t ↦ Real.exp (c * t)) (fun t ↦ Real.exp (c * t) * q t)
      u (fun t ↦ Real.exp (c * t) * deriv u t) I :=
  isSturmLiouvilleSolOn_of_dampedSecondOrder hu fun t ht ↦
    (hu' t ht).congr_deriv (by linarith [heq t ht])

/-- **Converse Sturm–Liouville integrating-factor bridge**: recovers a solution of
`u'' + c * u' + q * u = 0` via `u'(t) = exp (-c * t) * u₁(t)`. -/
theorem dampedSecondOrder_of_isSturmLiouvilleSolOn {c : ℝ} {q u u₁ : ℝ → ℝ} {I : Set ℝ}
    (h : IsSturmLiouvilleSolOn (fun t ↦ Real.exp (c * t)) (fun t ↦ Real.exp (c * t) * q t)
      u u₁ I) :
    (∀ t ∈ I, HasDerivWithinAt u (Real.exp (-c * t) * u₁ t) I t) ∧
      ∀ t ∈ I, HasDerivWithinAt (fun s ↦ Real.exp (-c * s) * u₁ s)
        (-(c * (Real.exp (-c * t) * u₁ t) + q t * u t)) I t := by
  refine ⟨fun t ht ↦ (h.hasDerivWithinAt_left ht).congr_deriv
    (by rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm, neg_mul]), fun t ht ↦ ?_⟩
  refine (((hasDerivAt_exp_const_mul (-c) t).hasDerivWithinAt).fun_mul
    (h.hasDerivWithinAt_right ht)).congr_deriv ?_
  have hmul : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    simpa only [neg_mul] using exp_neg_mul_exp (c * t)
  linear_combination -q t * u t * hmul

/-- Weighted Riccati correspondence `w₁(t) = -(exp (c * t) * u'(t)) / u(t)` via
`ODE.isRiccatiSolOn_neg_div_of_quasiDeriv`. -/
theorem isRiccatiSolOn_exp_neg_div_of_dampedSecondOrder {c : ℝ} {q u u' : ℝ → ℝ} {I : Set ℝ}
    (hu_ne : ∀ t ∈ I, u t ≠ 0) (hu : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t)
    (hu' : ∀ t ∈ I, HasDerivWithinAt u' (-(c * u' t + q t * u t)) I t) :
    IsRiccatiSolOn (fun t ↦ Real.exp (c * t) * q t) 0 (fun t ↦ (Real.exp (c * t))⁻¹)
      (fun t ↦ -(Real.exp (c * t) * u' t) / u t) I := by
  have hsl := isSturmLiouvilleSolOn_of_dampedSecondOrder hu hu'
  exact isRiccatiSolOn_neg_div_of_quasiDeriv (fun t ht ↦ hsl.ne_zero_weight ht) hu_ne
    (fun t ht ↦ hsl.hasDerivWithinAt_left ht) (fun t ht ↦ hsl.hasDerivWithinAt_right ht)

/-- Unweighted Riccati correspondence: `w(t) = -u'(t) / u(t)` solves `w' = q - c * w + w ^ 2`
via `ODE.IsRiccatiSolOn.affine_gauge` with `α(t) = exp (-c * t)`. -/
theorem isRiccatiSolOn_neg_div_of_dampedSecondOrder {c : ℝ} {q u u' : ℝ → ℝ} {I : Set ℝ}
    (hu_ne : ∀ t ∈ I, u t ≠ 0) (hu : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t)
    (hu' : ∀ t ∈ I, HasDerivWithinAt u' (-(c * u' t + q t * u t)) I t) :
    IsRiccatiSolOn q (fun _ ↦ -c) 1 (fun t ↦ -u' t / u t) I := by
  have hgauge := (isRiccatiSolOn_exp_neg_div_of_dampedSecondOrder hu_ne hu hu').affine_gauge
    (α := fun t ↦ Real.exp (-c * t)) (α' := fun t ↦ -c * Real.exp (-c * t))
    (β := fun _ ↦ 0) (β' := fun _ ↦ 0)
    (fun t _ ↦ (hasDerivAt_exp_const_mul (-c) t).hasDerivWithinAt)
    (fun t _ ↦ (Real.exp_pos _).ne') (fun t _ ↦ hasDerivWithinAt_const t I (0 : ℝ))
  refine hgauge.congr (fun t _ ↦ ?_) (fun t _ ↦ ?_) (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · have hmul : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
      simpa only [neg_mul] using exp_neg_mul_exp (c * t)
    simp only [mul_zero, zero_div, sub_zero, zero_pow two_ne_zero, add_zero, Pi.zero_apply]
    linear_combination q t * hmul
  · have hne : Real.exp (-c * t) ≠ 0 := (Real.exp_pos _).ne'
    simp only [Pi.zero_apply, add_zero, mul_zero, zero_div, sub_zero]; field_simp [hne]
  · simp only [Pi.one_apply]; rw [← Real.exp_neg, neg_mul, div_self (Real.exp_pos _).ne']
  · have hmul : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
      simpa only [neg_mul] using exp_neg_mul_exp (c * t)
    simp only [add_zero]; rw [← mul_div_assoc, mul_neg, ← mul_assoc, hmul, one_mul]

/-- Logarithmic-derivative Riccati equation: `v(t) = u'(t) / u(t)` solves
`v' = -q - c * v - v ^ 2` on `I`. -/
theorem isRiccatiSolOn_div_of_dampedSecondOrder {c : ℝ} {q u u' : ℝ → ℝ} {I : Set ℝ}
    (hu_ne : ∀ t ∈ I, u t ≠ 0) (hu : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t)
    (hu' : ∀ t ∈ I, HasDerivWithinAt u' (-(c * u' t + q t * u t)) I t) :
    IsRiccatiSolOn (-q) (fun _ ↦ -c) (-1) (fun t ↦ u' t / u t) I :=
  (isRiccatiSolOn_neg_div_of_dampedSecondOrder hu_ne hu hu').neg.congr
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [Pi.neg_apply, neg_div])

end IntegratingFactorBridge

/-! ### 3. Underdamped Reference Profile and Sturm–Picone Oscillation -/

section UnderdampedOscillation

/-- Constant-coefficient underdamped reference profile `exp (-c * t / 2) * sin (ω * (t - a))`,
solving `v'' + c * v' + (c ^ 2 / 4 + ω ^ 2) * v = 0` with zeros at `a` and `a + π / ω`. -/
def underdampedRef (c ω a t : ℝ) : ℝ := Real.exp (-c * t / 2) * Real.sin (ω * (t - a))

theorem underdampedRef_def (c ω a : ℝ) :
    underdampedRef c ω a = fun t ↦ Real.exp (-c * t / 2) * Real.sin (ω * (t - a)) := rfl

@[simp, grind =]
theorem underdampedRef_apply (c ω a t : ℝ) :
    underdampedRef c ω a t = Real.exp (-c * t / 2) * Real.sin (ω * (t - a)) := rfl

/-- `ODE.underdampedRef c ω a` vanishes at `a`. -/
theorem underdampedRef_left (c ω a : ℝ) : underdampedRef c ω a a = 0 := by
  simp [underdampedRef_apply]

/-- `ODE.underdampedRef c ω a` vanishes at `a + π / ω` whenever `ω ≠ 0`. -/
theorem underdampedRef_right (c : ℝ) {ω : ℝ} (hω : ω ≠ 0) (a : ℝ) :
    underdampedRef c ω a (a + Real.pi / ω) = 0 := by
  simp [underdampedRef_apply, mul_div_cancel₀ _ hω]

/-- `ODE.underdampedRef c ω a` is strictly positive on `Ioo a (a + π / ω)` for `0 < ω`. -/
theorem underdampedRef_pos_of_mem_Ioo (c : ℝ) {ω a t : ℝ} (hω : 0 < ω)
    (ht : t ∈ Ioo a (a + Real.pi / ω)) : 0 < underdampedRef c ω a t :=
  mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω (sub_pos.2 ht.1))
    ((lt_div_iff₀' hω).1 (by linarith [ht.2])))

/-- `ODE.underdampedRef c ω a` is nonnegative on `Icc a (a + π / ω)` for `0 < ω`. -/
theorem underdampedRef_nonneg_of_mem_Icc (c : ℝ) {ω a t : ℝ} (hω : 0 < ω)
    (ht : t ∈ Icc a (a + Real.pi / ω)) : 0 ≤ underdampedRef c ω a t :=
  mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg hω.le (sub_nonneg.2 ht.1)) ((le_div_iff₀' hω).1 (by linarith [ht.2])))

/-- First derivative of `ODE.underdampedRef c ω a`. -/
theorem hasDerivAt_underdampedRef (c ω a t : ℝ) :
    HasDerivAt (underdampedRef c ω a)
      (Real.exp (-c * t / 2) *
        ((-c / 2) * Real.sin (ω * (t - a)) + ω * Real.cos (ω * (t - a)))) t := by
  have harg : HasDerivAt (fun s ↦ ω * (s - a)) ω t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul ω
  rw [underdampedRef_def]
  refine ((hasDerivAt_exp_neg_half c t).fun_mul
    ((Real.hasDerivAt_sin (ω * (t - a))).scomp t harg)).congr_deriv ?_
  simp only [Function.comp_apply, smul_eq_mul]; ring

/-- Second-order ODE satisfied by `ODE.underdampedRef c ω a`:
`v'' + c * v' + (c ^ 2 / 4 + ω ^ 2) * v = 0`. -/
theorem hasDerivAt_underdampedRef_deriv (c ω a t : ℝ) :
    HasDerivAt
      (fun s ↦ Real.exp (-c * s / 2) *
        ((-c / 2) * Real.sin (ω * (s - a)) + ω * Real.cos (ω * (s - a))))
      (-(c * (Real.exp (-c * t / 2) *
          ((-c / 2) * Real.sin (ω * (t - a)) + ω * Real.cos (ω * (t - a)))) +
        (c ^ 2 / 4 + ω ^ 2) * underdampedRef c ω a t)) t := by
  have harg : HasDerivAt (fun s ↦ ω * (s - a)) ω t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul ω
  have hsin := (Real.hasDerivAt_sin (ω * (t - a))).scomp t harg
  have hcos := (Real.hasDerivAt_cos (ω * (t - a))).scomp t harg
  refine ((hasDerivAt_exp_neg_half c t).fun_mul
    ((hsin.const_mul (-c / 2)).fun_add (hcos.const_mul ω))).congr_deriv ?_
  simp only [Function.comp_apply, smul_eq_mul, underdampedRef_apply]; ring

/-- `ODE.underdampedRef c ω a` solves `ODE.IsSturmLiouvilleSolOn` with weight `exp (c * t)` and
constant potential `c ^ 2 / 4 + ω ^ 2` on every `S : Set ℝ`. -/
theorem isSturmLiouvilleSolOn_underdampedRef (c ω a : ℝ) (S : Set ℝ) :
    IsSturmLiouvilleSolOn (fun t ↦ Real.exp (c * t))
      (fun t ↦ Real.exp (c * t) * (c ^ 2 / 4 + ω ^ 2)) (underdampedRef c ω a)
      (fun t ↦ Real.exp (c * t) * (Real.exp (-c * t / 2) *
        ((-c / 2) * Real.sin (ω * (t - a)) + ω * Real.cos (ω * (t - a))))) S :=
  isSturmLiouvilleSolOn_of_dampedSecondOrder
    (fun t _ ↦ (hasDerivAt_underdampedRef c ω a t).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_underdampedRef_deriv c ω a t).hasDerivWithinAt)

/-- Specialization of `ODE.isSturmLiouvilleSolOn_underdampedRef` to `ω = √(4 * m - c ^ 2) / 2`
when `c ^ 2 ≤ 4 * m`, solving `v'' + c * v' + m * v = 0`. -/
theorem isSturmLiouvilleSolOn_underdampedRef_of_le {c m : ℝ} (hm : c ^ 2 ≤ 4 * m)
    (a : ℝ) (S : Set ℝ) :
    IsSturmLiouvilleSolOn (fun t ↦ Real.exp (c * t)) (fun t ↦ Real.exp (c * t) * m)
      (underdampedRef c (Real.sqrt (4 * m - c ^ 2) / 2) a)
      (fun t ↦ Real.exp (c * t) * (Real.exp (-c * t / 2) *
        ((-c / 2) * Real.sin (Real.sqrt (4 * m - c ^ 2) / 2 * (t - a)) +
          Real.sqrt (4 * m - c ^ 2) / 2 *
            Real.cos (Real.sqrt (4 * m - c ^ 2) / 2 * (t - a))))) S := by
  have hωsq : c ^ 2 / 4 + (Real.sqrt (4 * m - c ^ 2) / 2) ^ 2 = m := by
    linear_combination (Real.sq_sqrt (sub_nonneg.2 hm)) / 4
  have heq : (fun t ↦ Real.exp (c * t) * (c ^ 2 / 4 + (Real.sqrt (4 * m - c ^ 2) / 2) ^ 2)) =
      fun t ↦ Real.exp (c * t) * m := funext fun _ ↦ by rw [hωsq]
  exact heq ▸ isSturmLiouvilleSolOn_underdampedRef c (Real.sqrt (4 * m - c ^ 2) / 2) a S

private lemma continuousOn_exp_const_mul (c : ℝ) (S : Set ℝ) :
    ContinuousOn (fun t ↦ Real.exp (c * t)) S :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

/-- **Half-period Sturm–Picone comparison and rigidity** for `u'' + c * u' + q(t) * u = 0` in the
underdamped regime `c ^ 2 < 4 * m` with `q` continuous and `m ≤ q` on `[a, a + π / ω]`, derived
directly from `ODE.sturm_picone_comparison`. -/
theorem sturm_picone_underdamped {c m a : ℝ} {q u u' : ℝ → ℝ} (hm : c ^ 2 < 4 * m)
    (hq_cont : ContinuousOn q (Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2))))
    (hq : ∀ t ∈ Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)), m ≤ q t)
    (hu : ∀ t ∈ Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)),
      HasDerivWithinAt u (u' t) (Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2))) t)
    (hu' : ∀ t ∈ Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)),
      HasDerivWithinAt u' (-(c * u' t + q t * u t))
        (Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2))) t) :
    (∃ t ∈ Ioo a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)), u t = 0) ∨
      (u a = 0 ∧ u (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)) = 0 ∧
        ∃ k : ℝ, k ≠ 0 ∧
          (∀ t ∈ Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)),
            u t = k * underdampedRef c (Real.sqrt (4 * m - c ^ 2) / 2) a t) ∧
          ∀ t ∈ Ioo a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)), q t = m) := by
  set ω := Real.sqrt (4 * m - c ^ 2) / 2; set b := a + Real.pi / ω
  have hω : 0 < ω := div_pos (Real.sqrt_pos.2 (sub_pos.2 hm)) zero_lt_two
  have hab : a < b := by linarith [div_pos Real.pi_pos hω]
  have hp_cont := continuousOn_exp_const_mul c (Icc a b)
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rcases sturm_picone_comparison hab hp_cont (hp_cont.mul continuousOn_const)
      hp_cont (hp_cont.mul hq_cont) (fun _ _ ↦ le_rfl)
      (fun t ht ↦ mul_le_mul_of_nonneg_left (hq t ht) (Real.exp_pos _).le)
      (isSturmLiouvilleSolOn_underdampedRef_of_le hm.le a (Icc a b))
      (isSturmLiouvilleSolOn_of_dampedSecondOrder hu hu')
      (underdampedRef_left c ω a) (underdampedRef_right c hω.ne' a)
      ⟨(a + b) / 2, Ioo_subset_Icc_self hmid, (underdampedRef_pos_of_mem_Ioo c hω hmid).ne'⟩ with
    hzero | ⟨hua, hub, k, hk, hu_eq, hvan⟩
  · exact Or.inl hzero
  · refine Or.inr ⟨hua, hub, k, hk, hu_eq, fun t ht ↦ ?_⟩
    have hprod := (hvan t (Ioo_subset_Icc_self ht)).1
    simp only [Pi.mul_apply] at hprod
    have hfac : Real.exp (c * t) * (q t - m) * underdampedRef c ω a t ^ 2 = 0 := by
      linear_combination hprod
    have hqm : q t - m = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right
      (sq_pos_of_pos (underdampedRef_pos_of_mem_Ioo c hω ht)).ne')).resolve_left
      (Real.exp_pos _).ne'
    linarith

/-- **Strict-potential interior zero corollary** via `ODE.exists_mem_Ioo_eq_zero_of_lt_q`. -/
theorem exists_zero_of_underdamped_lt_q {c m a : ℝ} {q u u' : ℝ → ℝ} (hm : c ^ 2 < 4 * m)
    (hq_cont : ContinuousOn q (Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2))))
    (hq : ∀ t ∈ Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)), m ≤ q t)
    (hu : ∀ t ∈ Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)),
      HasDerivWithinAt u (u' t) (Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2))) t)
    (hu' : ∀ t ∈ Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)),
      HasDerivWithinAt u' (-(c * u' t + q t * u t))
        (Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2))) t)
    (hlt : ∃ t₀ ∈ Ioo a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)), m < q t₀) :
    ∃ t ∈ Ioo a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)), u t = 0 := by
  set ω := Real.sqrt (4 * m - c ^ 2) / 2; set b := a + Real.pi / ω
  have hω : 0 < ω := div_pos (Real.sqrt_pos.2 (sub_pos.2 hm)) zero_lt_two
  have hab : a < b := by linarith [div_pos Real.pi_pos hω]
  have hp_cont := continuousOn_exp_const_mul c (Icc a b)
  obtain ⟨t₀, ht₀, hqt₀⟩ := hlt
  exact exists_mem_Ioo_eq_zero_of_lt_q hab hp_cont (hp_cont.mul continuousOn_const)
    hp_cont (hp_cont.mul hq_cont) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ mul_le_mul_of_nonneg_left (hq t ht) (Real.exp_pos _).le)
    (isSturmLiouvilleSolOn_underdampedRef_of_le hm.le a (Icc a b))
    (isSturmLiouvilleSolOn_of_dampedSecondOrder hu hu')
    (underdampedRef_left c ω a) (underdampedRef_right c hω.ne' a)
    ⟨t₀, Ioo_subset_Icc_self ht₀, mul_lt_mul_of_pos_left hqt₀ (Real.exp_pos _),
      (underdampedRef_pos_of_mem_Ioo c hω ht₀).ne'⟩

/-- **Nonzero-endpoint interior zero corollary** from `ODE.sturm_picone_underdamped`. -/
theorem exists_zero_of_underdamped_ne_zero_endpoint {c m a : ℝ} {q u u' : ℝ → ℝ}
    (hm : c ^ 2 < 4 * m)
    (hq_cont : ContinuousOn q (Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2))))
    (hq : ∀ t ∈ Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)), m ≤ q t)
    (hu : ∀ t ∈ Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)),
      HasDerivWithinAt u (u' t) (Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2))) t)
    (hu' : ∀ t ∈ Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)),
      HasDerivWithinAt u' (-(c * u' t + q t * u t))
        (Icc a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2))) t)
    (hend : u a ≠ 0 ∨ u (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)) ≠ 0) :
    ∃ t ∈ Ioo a (a + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)), u t = 0 := by
  rcases sturm_picone_underdamped hm hq_cont hq hu hu' with hzero | ⟨hua, hub, _⟩
  · exact hzero
  · exact hend.elim (fun h ↦ (h hua).elim) (fun h ↦ (h hub).elim)

/-- **Nonlinear underdamped wave nonexistence (positive sign).** If `c ^ 2 < 4 * m`,
`π / (√(4 * m - c ^ 2) / 2) ≤ b - a`, and `u'' + c * u' + m * u ≤ 0` wherever `0 < u` on
`[a, b]` (with no continuity assumption on `u''`), then `u` cannot stay strictly positive on
`[a, b]`. -/
theorem not_forall_pos_of_underdamped_le {c m a b : ℝ} {u u' u'' : ℝ → ℝ}
    (hm : c ^ 2 < 4 * m) (hlen : Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2) ≤ b - a)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hu' : ∀ t ∈ Icc a b, HasDerivWithinAt u' (u'' t) (Icc a b) t)
    (hineq : ∀ t ∈ Icc a b, 0 < u t → u'' t + c * u' t + m * u t ≤ 0) :
    ¬ (∀ t ∈ Icc a b, 0 < u t) := by
  intro hpos
  set ω := Real.sqrt (4 * m - c ^ 2) / 2; set b₁ := a + Real.pi / ω
  have hω : 0 < ω := div_pos (Real.sqrt_pos.2 (sub_pos.2 hm)) zero_lt_two
  have hab₁ : a < b₁ := by linarith [div_pos Real.pi_pos hω]
  have hsub : Icc a b₁ ⊆ Icc a b := Icc_subset_Icc_right (by linarith)
  have hωsq : c ^ 2 / 4 + ω ^ 2 = m := by linear_combination (Real.sq_sqrt (sub_nonneg.2 hm.le)) / 4
  let v := underdampedRef c ω a
  let v' : ℝ → ℝ := fun s ↦ Real.exp (-c * s / 2) *
    ((-c / 2) * Real.sin (ω * (s - a)) + ω * Real.cos (ω * (s - a)))
  let W : ℝ → ℝ := fun s ↦ Real.exp (c * s) * (u' s * v s - u s * v' s)
  have hW_deriv : ∀ t ∈ Icc a b₁,
      HasDerivWithinAt W (Real.exp (c * t) * (u'' t + c * u' t + m * u t) * v t) (Icc a b₁) t := by
    intro t ht
    have hdv' : HasDerivWithinAt v' (-(c * v' t + m * v t)) (Icc a b₁) t := by
      simpa only [hωsq] using (hasDerivAt_underdampedRef_deriv c ω a t).hasDerivWithinAt
    refine (((hasDerivAt_exp_const_mul c t).hasDerivWithinAt).fun_mul
      ((((hu' t (hsub ht)).mono hsub).fun_mul
        (hasDerivAt_underdampedRef c ω a t).hasDerivWithinAt).fun_sub
        (((hu t (hsub ht)).mono hsub).fun_mul hdv'))).congr_deriv (by ring)
  have hanti : AntitoneOn W (Icc a b₁) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b₁)
    (fun t ht ↦ (hW_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hW_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (hineq t (hsub (interior_subset ht)) (hpos t (hsub (interior_subset ht)))))
      (underdampedRef_nonneg_of_mem_Icc c hω (interior_subset ht)))
  have hW_le := hanti (left_mem_Icc.2 hab₁.le) (right_mem_Icc.2 hab₁.le) hab₁.le
  have hWa_neg : W a < 0 := by
    have hva : v a = 0 := underdampedRef_left c ω a
    have hv'a : v' a = Real.exp (-c * a / 2) * ω := by simp [v']
    simp only [W, hva, hv'a, mul_zero, zero_sub]
    linarith [mul_pos (Real.exp_pos (c * a)) (mul_pos (hpos a (hsub (left_mem_Icc.2 hab₁.le)))
      (mul_pos (Real.exp_pos (-c * a / 2)) hω))]
  have hWb₁_pos : 0 < W b₁ := by
    have hvb₁ : v b₁ = 0 := underdampedRef_right c hω.ne' a
    have harg : ω * (b₁ - a) = Real.pi := by simp [b₁, mul_div_cancel₀ _ hω.ne']
    have hv'b₁ : v' b₁ = -(Real.exp (-c * b₁ / 2) * ω) := by
      simp [v', harg, Real.sin_pi, Real.cos_pi]
    simp only [W, hvb₁, hv'b₁, mul_zero, mul_neg, sub_neg_eq_add, zero_add]
    exact mul_pos (Real.exp_pos _)
      (mul_pos (hpos b₁ (hsub (right_mem_Icc.2 hab₁.le))) (mul_pos (Real.exp_pos _) hω))
  linarith

/-- **Nonlinear underdamped wave nonexistence (negative sign).** If `u'' + c * u' + m * u ≥ 0`
whenever `u < 0` on `[a, b]` with `π / ω ≤ b - a`, then `u` cannot stay strictly negative on
`[a, b]`. -/
theorem not_forall_neg_of_underdamped_ge {c m a b : ℝ} {u u' u'' : ℝ → ℝ}
    (hm : c ^ 2 < 4 * m) (hlen : Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2) ≤ b - a)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hu' : ∀ t ∈ Icc a b, HasDerivWithinAt u' (u'' t) (Icc a b) t)
    (hineq : ∀ t ∈ Icc a b, u t < 0 → 0 ≤ u'' t + c * u' t + m * u t) :
    ¬ (∀ t ∈ Icc a b, u t < 0) := fun hneg ↦
  not_forall_pos_of_underdamped_le hm hlen (u := -u) (u' := -u') (u'' := -u'')
    (fun t ht ↦ (hu t ht).neg) (fun t ht ↦ (hu' t ht).neg)
    (fun t ht hp ↦ by simp only [Pi.neg_apply]; linarith [hineq t ht (neg_pos.1 hp)])
    (fun t ht ↦ neg_pos.2 (hneg t ht))

/-- **Half-line underdamped oscillation (positive sign).** No solution of `u'' + c u' + m u ≤ 0`
on `{u > 0}` stays strictly positive on `[t₀, ∞)` when `c ^ 2 < 4 * m`. -/
theorem not_forall_pos_Ici_of_underdamped_le {c m t₀ : ℝ} {u u' u'' : ℝ → ℝ}
    (hm : c ^ 2 < 4 * m)
    (hu : ∀ t ∈ Ici t₀, HasDerivWithinAt u (u' t) (Ici t₀) t)
    (hu' : ∀ t ∈ Ici t₀, HasDerivWithinAt u' (u'' t) (Ici t₀) t)
    (hineq : ∀ t ∈ Ici t₀, 0 < u t → u'' t + c * u' t + m * u t ≤ 0) :
    ¬ (∀ t ∈ Ici t₀, 0 < u t) := fun hpos ↦
  not_forall_pos_of_underdamped_le (b := t₀ + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)) hm
    (by linarith) (fun t ht ↦ (hu t ht.1).mono Icc_subset_Ici_self)
    (fun t ht ↦ (hu' t ht.1).mono Icc_subset_Ici_self)
    (fun t ht h ↦ hineq t ht.1 h) (fun t ht ↦ hpos t ht.1)

/-- **Half-line underdamped oscillation (negative sign).** No solution of `u'' + c u' + m u ≥ 0`
on `{u < 0}` stays strictly negative on `[t₀, ∞)` when `c ^ 2 < 4 * m`. -/
theorem not_forall_neg_Ici_of_underdamped_ge {c m t₀ : ℝ} {u u' u'' : ℝ → ℝ}
    (hm : c ^ 2 < 4 * m)
    (hu : ∀ t ∈ Ici t₀, HasDerivWithinAt u (u' t) (Ici t₀) t)
    (hu' : ∀ t ∈ Ici t₀, HasDerivWithinAt u' (u'' t) (Ici t₀) t)
    (hineq : ∀ t ∈ Ici t₀, u t < 0 → 0 ≤ u'' t + c * u' t + m * u t) :
    ¬ (∀ t ∈ Ici t₀, u t < 0) := fun hneg ↦
  not_forall_neg_of_underdamped_ge (b := t₀ + Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)) hm
    (by linarith) (fun t ht ↦ (hu t ht.1).mono Icc_subset_Ici_self)
    (fun t ht ↦ (hu' t ht.1).mono Icc_subset_Ici_self)
    (fun t ht h ↦ hineq t ht.1 h) (fun t ht ↦ hneg t ht.1)

/-- **Underdamped Sturm–Picone oscillation theorem.** If `c ^ 2 < 4 * m`,
`π / (√(4 * m - c ^ 2) / 2) < b - a`, and `(u, u')` solves `u'' + c * u' + q(t) * u = 0` on
`[a, b]` with `m ≤ q(t)` on `[a, b]` (with zero continuity assumption on `q`), then `u` vanishes
at some interior point `t ∈ Ioo a b`. -/
theorem exists_zero_of_underdamped_dampedSecondOrder {c m a b : ℝ} {q u u' : ℝ → ℝ}
    (hm : c ^ 2 < 4 * m) (hlen : Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2) < b - a)
    (hq : ∀ t ∈ Icc a b, m ≤ q t)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hu' : ∀ t ∈ Icc a b, HasDerivWithinAt u' (-(c * u' t + q t * u t)) (Icc a b) t) :
    ∃ t ∈ Ioo a b, u t = 0 := by
  by_contra hno; push Not at hno
  let L := Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2); let δ := (b - a - L) / 2
  have hδ : 0 < δ := by dsimp only [δ, L]; linarith
  let a' := a + δ; let b' := a' + L
  have hsub_oo : Icc a' b' ⊆ Ioo a b := fun t ht ↦
    ⟨by dsimp only [a', δ, L] at ht hδ ⊢; linarith [ht.1],
     by dsimp only [b', a', δ, L] at ht hδ ⊢; linarith [ht.2]⟩
  have hsub : Icc a' b' ⊆ Icc a b := hsub_oo.trans Ioo_subset_Icc_self
  have hlen' : Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2) ≤ b' - a' := by
    dsimp only [b', a', L]; linarith
  have hu_cont : ContinuousOn u (Ioo a b) :=
    fun t ht ↦ ((hu t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self).continuousWithinAt
  rcases isPreconnected_Ioo.mapsTo_Ioi_or_Iio hu_cont hno with hpos | hneg
  · exact not_forall_pos_of_underdamped_le hm hlen' (fun t ht ↦ (hu t (hsub ht)).mono hsub)
      (fun t ht ↦ (hu' t (hsub ht)).mono hsub)
      (fun t ht hut ↦ by nlinarith [hq t (hsub ht)]) (fun t ht ↦ hpos (hsub_oo ht))
  · exact not_forall_neg_of_underdamped_ge hm hlen' (fun t ht ↦ (hu t (hsub ht)).mono hsub)
      (fun t ht ↦ (hu' t (hsub ht)).mono hsub)
      (fun t ht hut ↦ by nlinarith [hq t (hsub ht)]) (fun t ht ↦ hneg (hsub_oo ht))

/-- Specialization of `ODE.exists_zero_of_underdamped_dampedSecondOrder` to `deriv u` and
`deriv (deriv u)`. -/
theorem exists_zero_of_underdamped_dampedSecondOrder_deriv {c m a b : ℝ} {q u : ℝ → ℝ}
    (hm : c ^ 2 < 4 * m) (hlen : Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2) < b - a)
    (hq : ∀ t ∈ Icc a b, m ≤ q t)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (deriv u t) (Icc a b) t)
    (hu' : ∀ t ∈ Icc a b, HasDerivWithinAt (deriv u) (deriv (deriv u) t) (Icc a b) t)
    (heq : ∀ t ∈ Icc a b, deriv (deriv u) t + c * deriv u t + q t * u t = 0) :
    ∃ t ∈ Ioo a b, u t = 0 :=
  exists_zero_of_underdamped_dampedSecondOrder hm hlen hq hu fun t ht ↦
    (hu' t ht).congr_deriv (by linarith [heq t ht])

/-- **Underdamped Riccati blowup / failure of disconjugacy.** If `c ^ 2 < 4 * m`,
`π / (√(4 * m - c ^ 2) / 2) ≤ b - a`, and `m ≤ q` on `[a, b]` (without continuity on `q`), then
`w' = q - c * w + w ^ 2` admits no solution on `[a, b]`. -/
theorem not_exists_isRiccatiSolOn_of_underdamped {c m a b : ℝ} {q : ℝ → ℝ}
    (hm : c ^ 2 < 4 * m) (hlen : Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2) ≤ b - a)
    (hq : ∀ t ∈ Icc a b, m ≤ q t) :
    ¬ ∃ w : ℝ → ℝ, IsRiccatiSolOn q (fun _ ↦ -c) 1 w (Icc a b) := by
  rintro ⟨w, hw⟩
  have hω : 0 < Real.sqrt (4 * m - c ^ 2) / 2 :=
    div_pos (Real.sqrt_pos.2 (sub_pos.2 hm)) zero_lt_two
  have hab : a ≤ b := by linarith [div_pos Real.pi_pos hω]
  have hgauge := hw.affine_gauge
    (α := fun t ↦ Real.exp (c * t)) (α' := fun t ↦ c * Real.exp (c * t))
    (β := fun _ ↦ 0) (β' := fun _ ↦ 0)
    (fun t _ ↦ (hasDerivAt_exp_const_mul c t).hasDerivWithinAt)
    (fun t _ ↦ (Real.exp_pos _).ne') (fun t _ ↦ hasDerivWithinAt_const t (Icc a b) (0 : ℝ))
  have hw₁ : IsRiccatiSolOn (fun t ↦ Real.exp (c * t) * q t) 0
      (fun t ↦ (Real.exp (c * t))⁻¹) (fun t ↦ Real.exp (c * t) * w t) (Icc a b) :=
    hgauge.congr (fun _ _ ↦ by simp)
      (fun t _ ↦ by
        have hne : Real.exp (c * t) ≠ 0 := (Real.exp_pos _).ne'
        simp only [Pi.zero_apply, mul_zero, zero_div, sub_zero]; field_simp [hne]; ring)
      (fun _ _ ↦ by simp [one_div]) (fun _ _ ↦ by simp)
  have hcorr := (coleHopfSol_quasiDeriv_correspondence ordConnected_Icc
    (continuousOn_exp_const_mul c (Icc a b))
    (fun t _ ↦ Real.exp_pos (c * t)) hw₁ (left_mem_Icc.2 hab)).2
  have hsl : IsSturmLiouvilleSolOn (fun t ↦ Real.exp (c * t)) (fun t ↦ Real.exp (c * t) * q t)
      (coleHopfSol (fun t ↦ Real.exp (c * t)) (fun t ↦ Real.exp (c * t) * w t) a)
      (fun s ↦ -(Real.exp (c * s) * w s) *
        coleHopfSol (fun t ↦ Real.exp (c * t)) (fun t ↦ Real.exp (c * t) * w t) a s)
      (Icc a b) := by
    rw [isSturmLiouvilleSolOn_iff]
    exact fun t ht ↦ ⟨Real.exp_pos _, (hcorr t ht).2.1, (hcorr t ht).2.2.1⟩
  obtain ⟨hu, hu'⟩ := dampedSecondOrder_of_isSturmLiouvilleSolOn hsl
  exact not_forall_pos_of_underdamped_le hm hlen hu hu'
    (fun t ht hut ↦ by nlinarith [hq t ht]) (fun t ht ↦ (hcorr t ht).1)

end UnderdampedOscillation

/-! ### 4. Overdamped Barrier and Exponential Cone Invariance -/

section OverdampedBarrier

private lemma barrier_step_of_pos_Ico {c m r t₀ s : ℝ} {z z' z'' : ℝ → ℝ}
    (hr : r ^ 2 + c * r + m = 0) (hs : t₀ ≤ s)
    (hz : ∀ t ∈ Icc t₀ s, HasDerivWithinAt z (z' t) (Icc t₀ s) t)
    (hz' : ∀ t ∈ Icc t₀ s, HasDerivWithinAt z' (z'' t) (Icc t₀ s) t)
    (hcone₀ : r * z t₀ ≤ z' t₀) (hpos_ico : ∀ t ∈ Ico t₀ s, 0 < z t)
    (hineq : ∀ t ∈ Icc t₀ s, 0 < z t → 0 ≤ z'' t + c * z' t + m * z t) :
    ∀ t ∈ Icc t₀ s, z t₀ * Real.exp (r * (t - t₀)) ≤ z t ∧ r * z t ≤ z' t := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp ((c + r) * t) * (z' t - r * z t)
  have hφ_deriv : ∀ t ∈ Icc t₀ s,
      HasDerivWithinAt φ (Real.exp ((c + r) * t) * (z'' t + c * z' t + m * z t)) (Icc t₀ s) t :=
    fun t ht ↦ (((hasDerivAt_exp_const_mul (c + r) t).hasDerivWithinAt).fun_mul
      ((hz' t ht).fun_sub ((hz t ht).const_mul r))).congr_deriv
      (by linear_combination -Real.exp ((c + r) * t) * z t * hr)
  have hφ_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ s)
    (fun t ht ↦ (hφ_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact mul_nonneg (Real.exp_pos _).le
        (hineq t (Ioo_subset_Icc_self ht) (hpos_ico t (Ioo_subset_Ico_self ht))))
  have hcone : ∀ t ∈ Icc t₀ s, r * z t ≤ z' t := fun t ht ↦ sub_nonneg.1
    (nonneg_of_mul_nonneg_right ((mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 hcone₀)).trans
      (hφ_mono (left_mem_Icc.2 hs) ht ht.1)) (Real.exp_pos _))
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * z t
  have hψ_deriv : ∀ t ∈ Icc t₀ s,
      HasDerivWithinAt ψ (Real.exp (-r * t) * (z' t - r * z t)) (Icc t₀ s) t :=
    fun t ht ↦ (((hasDerivAt_exp_const_mul (-r) t).hasDerivWithinAt).fun_mul
      (hz t ht)).congr_deriv (by ring)
  have hψ_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ s)
    (fun t ht ↦ (hψ_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hψ_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hcone t (interior_subset ht))))
  intro t ht; refine ⟨?_, hcone t ht⟩
  have hmul := mul_le_mul_of_nonneg_left (hψ_mono (left_mem_Icc.2 hs) ht ht.1)
    (Real.exp_pos (r * t)).le
  have hL : Real.exp (r * t) * (Real.exp (-r * t₀) * z t₀) = z t₀ * Real.exp (r * (t - t₀)) := by
    rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring
  have hR : Real.exp (r * t) * (Real.exp (-r * t) * z t) = z t := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]
  linarith

/-- **Overdamped exponential barrier and cone invariance on `[t₀, T]`.** If `r ^ 2 + c * r + m = 0`,
`z t₀ > 0`, `r * z t₀ ≤ z' t₀`, and `z'' + c * z' + m * z ≥ 0` holds at every `t ∈ [t₀, T]` where
`z t > 0`, then `z t₀ * exp (r * (t - t₀)) ≤ z t` and `r * z t ≤ z' t` for all `t ∈ [t₀, T]`. -/
theorem pos_of_overdamped_barrier {c m r t₀ T : ℝ} {z z' z'' : ℝ → ℝ}
    (hr : r ^ 2 + c * r + m = 0) (hT : t₀ ≤ T)
    (hz : ∀ t ∈ Icc t₀ T, HasDerivWithinAt z (z' t) (Icc t₀ T) t)
    (hz' : ∀ t ∈ Icc t₀ T, HasDerivWithinAt z' (z'' t) (Icc t₀ T) t)
    (hz₀ : 0 < z t₀) (hcone₀ : r * z t₀ ≤ z' t₀)
    (hineq : ∀ t ∈ Icc t₀ T, 0 < z t → 0 ≤ z'' t + c * z' t + m * z t) :
    ∀ t ∈ Icc t₀ T, z t₀ * Real.exp (r * (t - t₀)) ≤ z t ∧ r * z t ≤ z' t := by
  have hall_pos : ∀ t ∈ Icc t₀ T, 0 < z t := by
    by_contra hnot; push Not at hnot; obtain ⟨t, ht, hzt⟩ := hnot
    let S : Set ℝ := Icc t₀ T ∩ z ⁻¹' Iic 0
    have hz_cont : ContinuousOn z (Icc t₀ T) := fun x hx ↦ (hz x hx).continuousWithinAt
    have hS_closed : IsClosed S := hz_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    obtain ⟨s, hs_mem, hs_least⟩ :=
      (isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left).exists_isLeast ⟨t, ht, hzt⟩
    have hsub : Icc t₀ s ⊆ Icc t₀ T := Icc_subset_Icc_right hs_mem.1.2
    have hpos_ico : ∀ x ∈ Ico t₀ s, 0 < z x := fun x hx ↦ by
      by_contra hle; push Not at hle
      exact not_le_of_gt hx.2 (hs_least ⟨⟨hx.1, hx.2.le.trans hs_mem.1.2⟩, hle⟩)
    have hstep := barrier_step_of_pos_Ico hr hs_mem.1.1
      (fun x hx ↦ (hz x (hsub hx)).mono hsub) (fun x hx ↦ (hz' x (hsub hx)).mono hsub)
      hcone₀ hpos_ico (fun x hx h ↦ hineq x (hsub hx) h) s (right_mem_Icc.2 hs_mem.1.1)
    exact not_le_of_gt ((mul_pos hz₀ (Real.exp_pos _)).trans_le hstep.1) hs_mem.2
  exact barrier_step_of_pos_Ico hr hT hz hz' hcone₀
    (fun t ht ↦ hall_pos t (Ico_subset_Icc_self ht)) hineq

/-- **Symmetric negative-cone overdamped barrier on `[t₀, T]`.** -/
theorem neg_of_overdamped_barrier {c m r t₀ T : ℝ} {z z' z'' : ℝ → ℝ}
    (hr : r ^ 2 + c * r + m = 0) (hT : t₀ ≤ T)
    (hz : ∀ t ∈ Icc t₀ T, HasDerivWithinAt z (z' t) (Icc t₀ T) t)
    (hz' : ∀ t ∈ Icc t₀ T, HasDerivWithinAt z' (z'' t) (Icc t₀ T) t)
    (hz₀ : z t₀ < 0) (hcone₀ : z' t₀ ≤ r * z t₀)
    (hineq : ∀ t ∈ Icc t₀ T, z t < 0 → z'' t + c * z' t + m * z t ≤ 0) :
    ∀ t ∈ Icc t₀ T, z t ≤ z t₀ * Real.exp (r * (t - t₀)) ∧ z' t ≤ r * z t := by
  have h := pos_of_overdamped_barrier hr hT (z := -z) (z' := -z') (z'' := -z'')
    (fun t ht ↦ (hz t ht).neg) (fun t ht ↦ (hz' t ht).neg)
    (neg_pos.2 hz₀) (by simp only [Pi.neg_apply]; linarith)
    (fun t ht hp ↦ by simp only [Pi.neg_apply] at hp ⊢; linarith [hineq t ht (neg_pos.1 hp)])
  intro t ht; obtain ⟨h1, h2⟩ := h t ht; simp only [Pi.neg_apply] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **Global half-line overdamped barrier on `[t₀, ∞)`.** -/
theorem pos_of_overdamped_barrier_Ici {c m r t₀ : ℝ} {z z' z'' : ℝ → ℝ}
    (hr : r ^ 2 + c * r + m = 0)
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (z' t) (Ici t₀) t)
    (hz' : ∀ t ∈ Ici t₀, HasDerivWithinAt z' (z'' t) (Ici t₀) t)
    (hz₀ : 0 < z t₀) (hcone₀ : r * z t₀ ≤ z' t₀)
    (hineq : ∀ t ∈ Ici t₀, 0 < z t → 0 ≤ z'' t + c * z' t + m * z t) :
    ∀ t ∈ Ici t₀, z t₀ * Real.exp (r * (t - t₀)) ≤ z t ∧ r * z t ≤ z' t := fun t ht ↦
  pos_of_overdamped_barrier hr ht (fun s hs ↦ (hz s hs.1).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hz' s hs.1).mono Icc_subset_Ici_self)
    hz₀ hcone₀ (fun s hs hp ↦ hineq s hs.1 hp) t (right_mem_Icc.2 ht)

/-- Overdamped barrier on `[t₀, ∞)` anchored at `ODE.dampedRoot1 c m`. -/
theorem pos_of_overdamped_barrier_dampedRoot1 {c m t₀ : ℝ} {z z' z'' : ℝ → ℝ}
    (hm : 4 * m ≤ c ^ 2)
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (z' t) (Ici t₀) t)
    (hz' : ∀ t ∈ Ici t₀, HasDerivWithinAt z' (z'' t) (Ici t₀) t)
    (hz₀ : 0 < z t₀) (hcone₀ : dampedRoot1 c m * z t₀ ≤ z' t₀)
    (hineq : ∀ t ∈ Ici t₀, 0 < z t → 0 ≤ z'' t + c * z' t + m * z t) :
    ∀ t ∈ Ici t₀,
      z t₀ * Real.exp (dampedRoot1 c m * (t - t₀)) ≤ z t ∧ dampedRoot1 c m * z t ≤ z' t :=
  pos_of_overdamped_barrier_Ici (dampedRoot1_char_poly hm) hz hz' hz₀ hcone₀ hineq

/-- Overdamped barrier on `[t₀, ∞)` anchored at `ODE.dampedRoot2 c m`. -/
theorem pos_of_overdamped_barrier_dampedRoot2 {c m t₀ : ℝ} {z z' z'' : ℝ → ℝ}
    (hm : 4 * m ≤ c ^ 2)
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (z' t) (Ici t₀) t)
    (hz' : ∀ t ∈ Ici t₀, HasDerivWithinAt z' (z'' t) (Ici t₀) t)
    (hz₀ : 0 < z t₀) (hcone₀ : dampedRoot2 c m * z t₀ ≤ z' t₀)
    (hineq : ∀ t ∈ Ici t₀, 0 < z t → 0 ≤ z'' t + c * z' t + m * z t) :
    ∀ t ∈ Ici t₀,
      z t₀ * Real.exp (dampedRoot2 c m * (t - t₀)) ≤ z t ∧ dampedRoot2 c m * z t ≤ z' t :=
  pos_of_overdamped_barrier_Ici (dampedRoot2_char_poly hm) hz hz' hz₀ hcone₀ hineq

end OverdampedBarrier

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Critically damped secular profile `t * exp (-c * t / 2)`, solving
`u'' + c * u' + (c ^ 2 / 4) * u = 0` with unique zero at `0`. -/
def criticalDampedRef (c t : ℝ) : ℝ := t * Real.exp (-c * t / 2)

theorem criticalDampedRef_def (c : ℝ) :
    criticalDampedRef c = fun t ↦ t * Real.exp (-c * t / 2) := rfl

@[simp, grind =]
theorem criticalDampedRef_apply (c t : ℝ) :
    criticalDampedRef c t = t * Real.exp (-c * t / 2) := rfl

/-- First derivative of `ODE.criticalDampedRef c`. -/
theorem hasDerivAt_criticalDampedRef (c t : ℝ) :
    HasDerivAt (criticalDampedRef c) ((1 - c * t / 2) * Real.exp (-c * t / 2)) t := by
  rw [criticalDampedRef_def]
  exact ((hasDerivAt_id' t).fun_mul (hasDerivAt_exp_neg_half c t)).congr_deriv (by ring)

/-- `ODE.criticalDampedRef c` solves `ODE.IsSturmLiouvilleSolOn` with weight `exp (c * t)` and
critical potential `c ^ 2 / 4` on every `S : Set ℝ`. -/
theorem isSturmLiouvilleSolOn_criticalDampedRef (c : ℝ) (S : Set ℝ) :
    IsSturmLiouvilleSolOn (fun t ↦ Real.exp (c * t)) (fun t ↦ Real.exp (c * t) * (c ^ 2 / 4))
      (criticalDampedRef c)
      (fun t ↦ Real.exp (c * t) * ((1 - c * t / 2) * Real.exp (-c * t / 2))) S := by
  refine isSturmLiouvilleSolOn_of_dampedSecondOrder
    (fun t _ ↦ (hasDerivAt_criticalDampedRef c t).hasDerivWithinAt) (fun t _ ↦ ?_)
  have hlin : HasDerivAt (fun s ↦ 1 - c * s / 2) (-c / 2) t :=
    ((((hasDerivAt_id' t).const_mul c).div_const 2).const_sub 1).congr_deriv (by ring)
  exact ((hlin.fun_mul (hasDerivAt_exp_neg_half c t)).hasDerivWithinAt).congr_deriv
    (by rw [criticalDampedRef_apply]; ring)

/-- Every real root `r` of `r ^ 2 + c * r + m = 0` generates an overdamped exponential solution
`exp (r * t)` of `ODE.IsSturmLiouvilleSolOn` with weight `exp (c * t)` and potential `m`. -/
theorem isSturmLiouvilleSolOn_overdampedExp {c m r : ℝ} (hr : r ^ 2 + c * r + m = 0)
    (S : Set ℝ) :
    IsSturmLiouvilleSolOn (fun t ↦ Real.exp (c * t)) (fun t ↦ Real.exp (c * t) * m)
      (fun t ↦ Real.exp (r * t)) (fun t ↦ Real.exp (c * t) * (r * Real.exp (r * t))) S :=
  isSturmLiouvilleSolOn_of_dampedSecondOrder
    (fun t _ ↦ (hasDerivAt_exp_const_mul r t).hasDerivWithinAt)
    (fun t _ ↦ (((hasDerivAt_exp_const_mul r t).const_mul r).hasDerivWithinAt).congr_deriv
      (by linear_combination Real.exp (r * t) * hr))

/-- **Sharpness witness for `π / ω < b - a`**: for `c = 2`, `m = 2` (`ω = 1`),
`exp (-t) * sin t` solves `u'' + 2 * u' + 2 * u = 0` on `[0, π]`, vanishes at `0` and `π`, and
stays strictly positive on `(0, π)`. -/
theorem witness_underdamped_sharp_half_period :
    dampedDiscriminant 2 2 = -4 ∧ underdampedRef 2 1 0 0 = 0 ∧
      underdampedRef 2 1 0 Real.pi = 0 ∧ (∀ t ∈ Ioo 0 Real.pi, 0 < underdampedRef 2 1 0 t) ∧
      IsSturmLiouvilleSolOn (fun t ↦ Real.exp (2 * t)) (fun t ↦ Real.exp (2 * t) * 2)
        (underdampedRef 2 1 0)
        (fun t ↦ Real.exp (2 * t) * (Real.exp (-2 * t / 2) *
          ((-2 / 2) * Real.sin (1 * (t - 0)) + 1 * Real.cos (1 * (t - 0)))))
        (Icc 0 Real.pi) := by
  refine ⟨by norm_num, underdampedRef_left 2 1 0,
    by simpa only [zero_add, div_one] using underdampedRef_right 2 one_ne_zero 0,
    fun t ht ↦ underdampedRef_pos_of_mem_Ioo 2 zero_lt_one
      (by simpa only [zero_add, div_one] using ht), ?_⟩
  simpa only [show (2 : ℝ) ^ 2 / 4 + 1 ^ 2 = 2 by norm_num] using
    isSturmLiouvilleSolOn_underdampedRef 2 1 0 (Icc 0 Real.pi)

/-- **Overdamped exponential equality witness**: for `c = 3`, `m = 2`, `dampedRoot1 3 2 = -1`,
`dampedRoot2 3 2 = -2`, `exp (-t)` solves the ODE strictly positively, and `w ≡ 1` solves the
Riccati equation `w' = 2 - 3 * w + w ^ 2` globally. -/
theorem witness_overdamped_sharp_barrier :
    dampedDiscriminant 3 2 = 1 ∧ dampedRoot1 3 2 = -1 ∧ dampedRoot2 3 2 = -2 ∧
      (∀ t : ℝ, 0 < Real.exp ((-1 : ℝ) * t)) ∧
      IsSturmLiouvilleSolOn (fun t ↦ Real.exp (3 * t)) (fun t ↦ Real.exp (3 * t) * 2)
        (fun t ↦ Real.exp ((-1 : ℝ) * t))
        (fun t ↦ Real.exp (3 * t) * ((-1 : ℝ) * Real.exp ((-1 : ℝ) * t))) univ ∧
      IsRiccatiSolOn (fun _ ↦ (2 : ℝ)) (fun _ ↦ -3) 1 (fun _ ↦ 1) univ := by
  refine ⟨by norm_num, by simp only [dampedRoot1_apply]; norm_num,
    by simp only [dampedRoot2_apply]; norm_num, fun _ ↦ Real.exp_pos _,
    isSturmLiouvilleSolOn_overdampedExp (by norm_num) univ, ?_⟩
  rw [isRiccatiSolOn_iff]
  exact fun t _ ↦ (hasDerivWithinAt_const t univ (1 : ℝ)).congr_deriv
    (by simp only [Pi.one_apply]; norm_num)

/-- **Sharpness witness for `c ^ 2 < 4 * m` on `[1, ∞)`**: at critical damping `c = 2`, `m = 1`,
`criticalDampedRef 2 t = t * exp (-t)` solves `u'' + 2 * u' + u = 0`, vanishes at `0`, and stays
strictly positive on `[1, ∞)`. -/
theorem witness_critical_damping_no_oscillation :
    dampedDiscriminant 2 1 = 0 ∧ criticalDampedRef 2 0 = 0 ∧
      (∀ t ∈ Ici (1 : ℝ), 0 < criticalDampedRef 2 t) ∧
      IsSturmLiouvilleSolOn (fun t ↦ Real.exp (2 * t)) (fun t ↦ Real.exp (2 * t) * 1)
        (criticalDampedRef 2)
        (fun t ↦ Real.exp (2 * t) * ((1 - 2 * t / 2) * Real.exp (-2 * t / 2))) (Ici 1) := by
  refine ⟨by norm_num, by simp [criticalDampedRef_apply],
    fun t ht ↦ mul_pos (lt_of_lt_of_le zero_lt_one ht) (Real.exp_pos _), ?_⟩
  simpa only [show (2 : ℝ) ^ 2 / 4 = 1 by norm_num] using
    isSturmLiouvilleSolOn_criticalDampedRef 2 (Ici 1)

/-- **Negative Riccati witness in the underdamped regime**: `w' = 2 - 2 * w + w ^ 2` admits no
solution on `[0, π]`. -/
theorem not_exists_isRiccatiSolOn_underdamped_witness :
    ¬ ∃ w : ℝ → ℝ, IsRiccatiSolOn (fun _ ↦ (2 : ℝ)) (fun _ ↦ -2) 1 w (Icc 0 Real.pi) := by
  apply not_exists_isRiccatiSolOn_of_underdamped (c := 2) (m := 2) (by norm_num)
  · have hsqrt : Real.sqrt (4 * (2 : ℝ) - 2 ^ 2) / 2 = 1 := by
      rw [show (4 : ℝ) * 2 - 2 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
    rw [hsqrt, div_one, sub_zero]
  · intro _ _; exact le_rfl

end Witnesses

end ODE

end
