/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fourth-Order Navier Boundary Value Problems on the Unit Interval

Green's functions, exact $L^1$ norms, composite-trapezoidal concavity bounds, arbitrary-order
$C^n \to C^{n+4}$ regularity lifting, boundary-value equivalence, and piecewise-$C^2$ quadrature
error bounds on `[0, 1]` for $u^{(4)} = \varphi$, $u(0) = u(1) = u''(0) = u''(1) = 0$.

## Main declarations

* `ODE.navierGreen0`, `ODE.navierGreen1`, `ODE.navierGreen0_symm`, `ODE.navierGreen0_one_sub`,
  `ODE.navierGreen1_one_sub`, `ODE.continuous_navierGreen0`, `ODE.continuous_navierGreen1`,
  `ODE.navierGreen0_nonneg`, `ODE.navierGreen0_pos`, `ODE.abs_navierGreen1_le_zero`,
  `ODE.abs_navierGreen1_le_one`, `ODE.navierGreen0_le_inv24`, `ODE.abs_navierGreen1_le_inv12`.
* `ODE.integral_navierGreen0_eq`, `ODE.integral_abs_navierGreen0_le`,
  `ODE.integral_abs_navierGreen0_half`, `ODE.integral_navierGreen0_lt`,
  `ODE.integral_abs_navierGreen1_zero`, `ODE.integral_abs_navierGreen1_one`,
  `ODE.integral_abs_navierGreen1_le`, `ODE.compositeTrapezoidal_le_integral_of_deriv_two_nonpos`,
  `ODE.compositeTrapezoidal_abs_navierGreen0_le`, `ODE.compositeTrapezoidal_abs_navierGreen1_le`.
* `ODE.navierGreenOp`, `ODE.navierGreenDerivOp`, `ODE.abs_navierGreenOp_le`,
  `ODE.abs_navierGreenOp_lt_of_ne_half`, `ODE.abs_navierGreenDerivOp_le`,
  `ODE.navierGreenOp_pos`, `ODE.unitDirichletOp`, `ODE.unitDirichletDerivOp`,
  `ODE.contDiffOn_unitDirichletOp`, `ODE.eqOn_navierGreenOp_of_contDiffOn`,
  `ODE.eqOn_navierGreenDerivOp_of_contDiffOn`, `ODE.contDiffOn_navierGreenOp`,
  `ODE.contDiffOn_four_navierGreenOp`, `ODE.derivWithin_navierGreenOp`,
  `ODE.contDiffOn_navierGreenDerivOp`, `ODE.iteratedDerivWithin_two_navierGreenOp_zero`,
  `ODE.iteratedDerivWithin_two_navierGreenOp_one`, `ODE.iteratedDerivWithin_four_navierGreenOp`,
  `ODE.iteratedDeriv_four_navierGreenOp`, `ODE.IsNavierBVPSol`,
  `ODE.isNavierBVPSol_iff_eqOn_navierGreenOp`, `ODE.isNavierBVPSol_iff_iteratedDeriv`.
* `ODE.abs_integral_sub_compositeTrapezoidal_le_of_split`,
  `ODE.abs_integral_sub_compositeTrapezoidal_navierGreen0_le_of_bounds`,
  `ODE.abs_integral_sub_compositeTrapezoidal_navierGreen1_le_of_bounds`,
  `ODE.abs_integral_sub_compositeTrapezoidal_navierGreen0_le`,
  `ODE.abs_integral_sub_compositeTrapezoidal_navierGreen1_le`, `ODE.navierGreenOp_const_one`,
  `ODE.navierGreenOp_sin_pi`, `ODE.navierBVP_quad_boundary_necessity`.

## References

* Dang Quang A, Dang Quang Long, *Existence results and iterative method for solving a fourth
  order nonlinear integro-differential equation*, arXiv:2012.11351 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace ODE

private lemma hasDerivAt_poly4 {f : ℝ → ℝ} {f' : ℝ} (a₀ a₁ a₂ a₃ a₄ s : ℝ)
    (hf : ∀ t, f t = a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4)
    (hf' : f' = a₁ + 2 * a₂ * s + 3 * a₃ * s ^ 2 + 4 * a₄ * s ^ 3) : HasDerivAt f f' s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a₁ * t) a₁ s :=
    ((hasDerivAt_const s a₁).fun_mul (hasDerivAt_id s)).congr_deriv (by ring)
  have h2 := (hasDerivAt_const s a₂).fun_mul (hasDerivAt_pow 2 s)
  have h3 := (hasDerivAt_const s a₃).fun_mul (hasDerivAt_pow 3 s)
  have h4 := (hasDerivAt_const s a₄).fun_mul (hasDerivAt_pow 4 s)
  convert ((((hasDerivAt_const s a₀).fun_add h1).fun_add h2).fun_add h3).fun_add h4 using 1
  · exact funext hf
  · rw [hf']; ring

/-! ### 1. Navier Green's Functions and Pointwise Bounds -/

section GreenFunctions

/-- Fourth-order Navier Green's function `G₀(x, s)` on `[0, 1]`. -/
noncomputable def navierGreen0 (x s : ℝ) : ℝ :=
  (1 / 6 : ℝ) * if s ≤ x then s * (x - 1) * (x ^ 2 - 2 * x + s ^ 2)
    else x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2)
/-- Definitional formula for `ODE.navierGreen0`. -/
theorem navierGreen0_def (x s : ℝ) : navierGreen0 x s = (1 / 6 : ℝ) *
    if s ≤ x then s * (x - 1) * (x ^ 2 - 2 * x + s ^ 2)
    else x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2) := rfl
/-- Evaluation of `ODE.navierGreen0 x s` for `s ≤ x`. -/
theorem navierGreen0_of_le {x s : ℝ} (h : s ≤ x) :
    navierGreen0 x s = (1 / 6 : ℝ) * (s * (x - 1) * (x ^ 2 - 2 * x + s ^ 2)) := by
  simp [navierGreen0, h]
/-- Evaluation of `ODE.navierGreen0 x s` for `x ≤ s`. -/
theorem navierGreen0_of_ge {x s : ℝ} (h : x ≤ s) :
    navierGreen0 x s = (1 / 6 : ℝ) * (x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2)) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp [navierGreen0]
  · simp [navierGreen0, not_le.mpr hlt]

/-- First-derivative kernel `G₁(x, s) = ∂ₓ G₀(x, s)` on `[0, 1]`. -/
noncomputable def navierGreen1 (x s : ℝ) : ℝ :=
  (1 / 6 : ℝ) * if s ≤ x then s * (3 * x ^ 2 - 6 * x + s ^ 2 + 2)
    else (s - 1) * (3 * x ^ 2 - 2 * s + s ^ 2)
/-- Definitional formula for `ODE.navierGreen1`. -/
theorem navierGreen1_def (x s : ℝ) : navierGreen1 x s = (1 / 6 : ℝ) *
    if s ≤ x then s * (3 * x ^ 2 - 6 * x + s ^ 2 + 2)
    else (s - 1) * (3 * x ^ 2 - 2 * s + s ^ 2) := rfl
/-- Evaluation of `ODE.navierGreen1 x s` for `s ≤ x`. -/
theorem navierGreen1_of_le {x s : ℝ} (h : s ≤ x) :
    navierGreen1 x s = (1 / 6 : ℝ) * (s * (3 * x ^ 2 - 6 * x + s ^ 2 + 2)) := by
  simp [navierGreen1, h]
/-- Evaluation of `ODE.navierGreen1 x s` for `x ≤ s`. -/
theorem navierGreen1_of_ge {x s : ℝ} (h : x ≤ s) :
    navierGreen1 x s = (1 / 6 : ℝ) * ((s - 1) * (3 * x ^ 2 - 2 * s + s ^ 2)) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp only [navierGreen1, le_refl, ↓reduceIte]; ring
  · simp [navierGreen1, not_le.mpr hlt]

/-- Symmetry `navierGreen0 x s = navierGreen0 s x`. -/
theorem navierGreen0_symm (x s : ℝ) : navierGreen0 x s = navierGreen0 s x := by
  rcases le_total s x with h | h
  · rw [navierGreen0_of_le h, navierGreen0_of_ge h]
  · rw [navierGreen0_of_ge h, navierGreen0_of_le h]
/-- Reflection symmetry `navierGreen0 (1 - x) (1 - s) = navierGreen0 x s`. -/
theorem navierGreen0_one_sub (x s : ℝ) : navierGreen0 (1 - x) (1 - s) = navierGreen0 x s := by
  rcases le_total s x with h | h
  · rw [navierGreen0_of_ge (by linarith : 1 - x ≤ 1 - s), navierGreen0_of_le h]; ring
  · rw [navierGreen0_of_le (by linarith : 1 - s ≤ 1 - x), navierGreen0_of_ge h]; ring
/-- Reflection antisymmetry `navierGreen1 (1 - x) (1 - s) = -navierGreen1 x s`. -/
theorem navierGreen1_one_sub (x s : ℝ) : navierGreen1 (1 - x) (1 - s) = -navierGreen1 x s := by
  rcases le_total s x with h | h
  · rw [navierGreen1_of_ge (by linarith : 1 - x ≤ 1 - s), navierGreen1_of_le h]; ring
  · rw [navierGreen1_of_le (by linarith : 1 - s ≤ 1 - x), navierGreen1_of_ge h]; ring

@[simp] theorem navierGreen0_zero_left {s : ℝ} (hs : 0 ≤ s) : navierGreen0 0 s = 0 := by
  rw [navierGreen0_of_ge hs]; ring
@[simp] theorem navierGreen0_one_left {s : ℝ} (hs : s ≤ 1) : navierGreen0 1 s = 0 := by
  rw [navierGreen0_of_le hs]; ring
@[simp] theorem navierGreen0_zero_right {x : ℝ} (hx : 0 ≤ x) : navierGreen0 x 0 = 0 := by
  rw [navierGreen0_symm, navierGreen0_zero_left hx]
@[simp] theorem navierGreen0_one_right {x : ℝ} (hx : x ≤ 1) : navierGreen0 x 1 = 0 := by
  rw [navierGreen0_symm, navierGreen0_one_left hx]
@[simp] theorem navierGreen1_zero_right {x : ℝ} (hx : 0 ≤ x) : navierGreen1 x 0 = 0 := by
  rw [navierGreen1_of_le hx]; ring
@[simp] theorem navierGreen1_one_right {x : ℝ} (hx : x ≤ 1) : navierGreen1 x 1 = 0 := by
  rw [navierGreen1_of_ge hx]; ring
/-- Closed form of `ODE.navierGreen1 0 s` for `0 ≤ s`. -/
theorem navierGreen1_zero_left {s : ℝ} (hs : 0 ≤ s) :
    navierGreen1 0 s = (1 / 6 : ℝ) * s * (1 - s) * (2 - s) := by rw [navierGreen1_of_ge hs]; ring
/-- Closed form of `ODE.navierGreen1 1 s` for `s ≤ 1`. -/
theorem navierGreen1_one_left {s : ℝ} (hs : s ≤ 1) :
    navierGreen1 1 s = -(1 / 6 : ℝ) * s * (1 - s ^ 2) := by rw [navierGreen1_of_le hs]; ring
/-- Diagonal evaluation of `ODE.navierGreen0`. -/
theorem navierGreen0_self (x : ℝ) : navierGreen0 x x = x ^ 2 * (x - 1) ^ 2 / 3 := by
  rw [navierGreen0_of_le le_rfl]; ring
/-- Diagonal evaluation of `ODE.navierGreen1`. -/
theorem navierGreen1_self (x : ℝ) : navierGreen1 x x = x * (x - 1) * (2 * x - 1) / 3 := by
  rw [navierGreen1_of_le le_rfl]; ring
/-- Joint continuity of `ODE.navierGreen0` on `ℝ × ℝ`. -/
theorem continuous_navierGreen0 : Continuous (Function.uncurry navierGreen0) := by
  change Continuous fun p : ℝ × ℝ ↦ (1 / 6 : ℝ) *
    if p.2 ≤ p.1 then p.2 * (p.1 - 1) * (p.1 ^ 2 - 2 * p.1 + p.2 ^ 2)
    else p.1 * (p.2 - 1) * (p.2 ^ 2 - 2 * p.2 + p.1 ^ 2)
  exact continuous_const.mul (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_snd continuous_fst fun p hp ↦ by simp only [hp])
/-- Joint continuity of `ODE.navierGreen1` on `ℝ × ℝ`. -/
theorem continuous_navierGreen1 : Continuous (Function.uncurry navierGreen1) := by
  change Continuous fun p : ℝ × ℝ ↦ (1 / 6 : ℝ) *
    if p.2 ≤ p.1 then p.2 * (3 * p.1 ^ 2 - 6 * p.1 + p.2 ^ 2 + 2)
    else (p.2 - 1) * (3 * p.1 ^ 2 - 2 * p.2 + p.2 ^ 2)
  exact continuous_const.mul (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_snd continuous_fst fun p hp ↦ by simp only [hp]; ring)
/-- Continuity of `s ↦ ODE.navierGreen0 x s` for fixed `x : ℝ`. -/
theorem continuous_navierGreen0_right (x : ℝ) : Continuous (navierGreen0 x) :=
  continuous_navierGreen0.comp (continuous_const.prodMk continuous_id)
/-- Continuity of `s ↦ ODE.navierGreen1 x s` for fixed `x : ℝ`. -/
theorem continuous_navierGreen1_right (x : ℝ) : Continuous (navierGreen1 x) :=
  continuous_navierGreen1.comp (continuous_const.prodMk continuous_id)

/-- Nonnegativity of `ODE.navierGreen0` on `[0, 1] × [0, 1]`. -/
theorem navierGreen0_nonneg {x s : ℝ} (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    0 ≤ navierGreen0 x s := by
  suffices h : ∀ {a b : ℝ}, a ∈ Icc 0 1 → b ∈ Icc 0 1 → b ≤ a → 0 ≤ navierGreen0 a b by
    rcases le_total s x with hle | hle
    · exact h hx hs hle
    · exact navierGreen0_symm x s ▸ h hs hx hle
  intro a b ha hb hba; rw [navierGreen0_of_le hba]
  exact mul_nonneg (by norm_num) (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hb.1 (sub_nonpos.mpr ha.2))
    (by nlinarith [ha.1, ha.2, hb.1, hba]))

/-- Strict interior positivity of `ODE.navierGreen0` on `(0, 1) × (0, 1)`. -/
theorem navierGreen0_pos {x s : ℝ} (hx : x ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    0 < navierGreen0 x s := by
  suffices h : ∀ {a b : ℝ}, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 → b ≤ a → 0 < navierGreen0 a b by
    rcases le_total s x with hle | hle
    · exact h hx hs hle
    · exact navierGreen0_symm x s ▸ h hs hx hle
  intro a b ha hb hba; rw [navierGreen0_of_le hba]
  exact mul_pos (by norm_num) (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg hb.1 (sub_neg.mpr ha.2)) (by nlinarith [ha.1, ha.2, hb.1, hba]))

/-- Pointwise dominance `|ODE.navierGreen1 x s| ≤ ODE.navierGreen1 0 s` for `x ∈ [0, 1/2]`
and `s ∈ [0, 1]`. -/
theorem abs_navierGreen1_le_zero {x s : ℝ} (hx : x ∈ Icc 0 (1 / 2)) (hs : s ∈ Icc 0 1) :
    |navierGreen1 x s| ≤ navierGreen1 0 s := by
  rw [navierGreen1_zero_left hs.1, abs_le]
  rcases le_total s x with hle | hle
  · rw [navierGreen1_of_le hle]
    have h1 : 0 ≤ (1 / 2 : ℝ) * s * (x * (1 - x) + (x - s)) := mul_nonneg (by linarith [hs.1])
      (add_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) (by linarith))
    have h2 : 0 ≤ (1 / 6 : ℝ) * s *
        (3 * (x - 1 / 2) ^ 2 + 3 * (1 / 2 - x) + 2 * (s - 3 / 4) ^ 2 + 5 / 8) :=
      mul_nonneg (by linarith [hs.1])
        (by nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (s - 3 / 4), hx.2])
    constructor <;> linarith
  · rw [navierGreen1_of_ge hle]
    have h1 : 0 ≤ (1 / 2 : ℝ) * (1 - s) * x ^ 2 := mul_nonneg (by linarith [hs.2]) (sq_nonneg x)
    have h2 : 0 ≤ (1 / 6 : ℝ) * (1 - s) * (2 * (s - x) * (2 - s - x) + x * (4 - 5 * x)) :=
      mul_nonneg (by linarith [hs.2]) (by nlinarith [hle, hs.2, hx.1, hx.2])
    constructor <;> linarith

/-- Pointwise dominance `|ODE.navierGreen1 x s| ≤ -ODE.navierGreen1 1 s` for `x ∈ [1/2, 1]`
and `s ∈ [0, 1]`. -/
theorem abs_navierGreen1_le_one {x s : ℝ} (hx : x ∈ Icc (1 / 2) 1) (hs : s ∈ Icc 0 1) :
    |navierGreen1 x s| ≤ -navierGreen1 1 s := by
  have h := abs_navierGreen1_le_zero (x := 1 - x) (s := 1 - s)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2 : navierGreen1 0 (1 - s) = -navierGreen1 1 s := by
    rw [show (0 : ℝ) = 1 - 1 by norm_num, navierGreen1_one_sub]
  rwa [navierGreen1_one_sub x s, h2, abs_neg] at h

/-- Uniform upper bound `ODE.navierGreen0 x s ≤ 1 / 24` on `[0, 1] × [0, 1]`. -/
theorem navierGreen0_le_inv24 {x s : ℝ} (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    navierGreen0 x s ≤ 1 / 24 := by
  suffices h : ∀ {a b : ℝ}, a ∈ Icc 0 1 → b ∈ Icc 0 1 → b ≤ a → navierGreen0 a b ≤ 1 / 24 by
    rcases le_total s x with hle | hle
    · exact h hx hs hle
    · exact navierGreen0_symm x s ▸ h hs hx hle
  intro a b ha hb hba; rw [navierGreen0_of_le hba]
  have h1 : b * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2), hb.1, ha.2, hba]
  have h2 : 0 ≤ 2 * a - a ^ 2 - b ^ 2 := by nlinarith [hb.1, ha.2, hba]
  have h3 : 2 * a - a ^ 2 - b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr ha.2)]

/-- Uniform pointwise bound `|ODE.navierGreen1 x s| ≤ 1 / 12` on `[0, 1] × [0, 1]`. -/
theorem abs_navierGreen1_le_inv12 {x s : ℝ} (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    |navierGreen1 x s| ≤ 1 / 12 := by
  rcases le_total x (1 / 2) with hx_le | hx_ge
  · refine (abs_navierGreen1_le_zero ⟨hx.1, hx_le⟩ hs).trans ?_
    rw [navierGreen1_zero_left hs.1]
    have h1 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2), hs.1]
  · refine (abs_navierGreen1_le_one ⟨hx_ge, hx.2⟩ hs).trans ?_
    rw [navierGreen1_one_left hs.2]
    have h1 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have h2 : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2), hs.2]

end GreenFunctions

/-! ### 2. Exact $L^1$ Norms and Composite Trapezoidal Kernel Bounds -/

section L1AndTrapezoidal

private noncomputable def g0L (x s : ℝ) : ℝ := (1 / 6 : ℝ) * (s * (x - 1) * (x ^ 2 - 2 * x + s ^ 2))
private noncomputable def g0L' (x s : ℝ) : ℝ := (1 / 6 : ℝ) * (x - 1) * (x ^ 2 - 2 * x + 3 * s ^ 2)
private noncomputable def g0L'' (x s : ℝ) : ℝ := (x - 1) * s
private noncomputable def g0R (x s : ℝ) : ℝ := (1 / 6 : ℝ) * (x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2))
private noncomputable def g0R' (x s : ℝ) : ℝ := (1 / 6 : ℝ) * x * (3 * s ^ 2 - 6 * s + 2 + x ^ 2)
private noncomputable def g0R'' (x s : ℝ) : ℝ := x * (s - 1)
private noncomputable def g1L (x s : ℝ) : ℝ := (1 / 6 : ℝ) * (s * (3 * x ^ 2 - 6 * x + s ^ 2 + 2))
private noncomputable def g1L' (x s : ℝ) : ℝ := (1 / 6 : ℝ) * (3 * x ^ 2 - 6 * x + 2 + 3 * s ^ 2)
private noncomputable def g1R (x s : ℝ) : ℝ := (1 / 6 : ℝ) * ((s - 1) * (3 * x ^ 2 - 2 * s + s ^ 2))
private noncomputable def g1R' (x s : ℝ) : ℝ := (1 / 6 : ℝ) * (3 * s ^ 2 - 6 * s + 2 + 3 * x ^ 2)

private lemma g0L_deriv (x s : ℝ) : HasDerivAt (g0L x) (g0L' x s) s ∧
    HasDerivAt (g0L' x) (g0L'' x s) s ∧ HasDerivAt (g0L'' x) (x - 1) s :=
  ⟨hasDerivAt_poly4 0 ((x - 1) * (x ^ 2 - 2 * x) / 6) 0 ((x - 1) / 6) 0 s
    (fun _ ↦ by dsimp only [g0L]; ring) (by dsimp only [g0L']; ring),
   hasDerivAt_poly4 ((x - 1) * (x ^ 2 - 2 * x) / 6) 0 ((x - 1) / 2) 0 0 s
    (fun _ ↦ by dsimp only [g0L']; ring) (by dsimp only [g0L'']; ring),
   hasDerivAt_poly4 0 (x - 1) 0 0 0 s (fun _ ↦ by dsimp only [g0L'']; ring) (by ring)⟩
private lemma g0R_deriv (x s : ℝ) : HasDerivAt (g0R x) (g0R' x s) s ∧
    HasDerivAt (g0R' x) (g0R'' x s) s ∧ HasDerivAt (g0R'' x) x s :=
  ⟨hasDerivAt_poly4 (-(x ^ 3 / 6)) (x * (2 + x ^ 2) / 6) (-(x / 2)) (x / 6) 0 s
    (fun _ ↦ by dsimp only [g0R]; ring) (by dsimp only [g0R']; ring),
   hasDerivAt_poly4 (x * (2 + x ^ 2) / 6) (-x) (x / 2) 0 0 s
    (fun _ ↦ by dsimp only [g0R']; ring) (by dsimp only [g0R'']; ring),
   hasDerivAt_poly4 (-x) x 0 0 0 s (fun _ ↦ by dsimp only [g0R'']; ring) (by ring)⟩
private lemma g1L_deriv (x s : ℝ) : HasDerivAt (g1L x) (g1L' x s) s ∧ HasDerivAt (g1L' x) s s :=
  ⟨hasDerivAt_poly4 0 ((3 * x ^ 2 - 6 * x + 2) / 6) 0 (1 / 6) 0 s
    (fun _ ↦ by dsimp only [g1L]; ring) (by dsimp only [g1L']; ring),
   hasDerivAt_poly4 ((3 * x ^ 2 - 6 * x + 2) / 6) 0 (1 / 2) 0 0 s
    (fun _ ↦ by dsimp only [g1L']; ring) (by ring)⟩
private lemma g1R_deriv (x s : ℝ) :
    HasDerivAt (g1R x) (g1R' x s) s ∧ HasDerivAt (g1R' x) (s - 1) s :=
  ⟨hasDerivAt_poly4 (-(x ^ 2 / 2)) ((2 + 3 * x ^ 2) / 6) (-(1 / 2)) (1 / 6) 0 s
    (fun _ ↦ by dsimp only [g1R]; ring) (by dsimp only [g1R']; ring),
   hasDerivAt_poly4 ((2 + 3 * x ^ 2) / 6) (-1) (1 / 2) 0 0 s
    (fun _ ↦ by dsimp only [g1R']; ring) (by ring)⟩

private lemma intervalIntegrable_navierGreen0 (x a b : ℝ) :
    IntervalIntegrable (navierGreen0 x) volume a b :=
  (continuous_navierGreen0_right x).intervalIntegrable a b
private lemma intervalIntegrable_navierGreen1 (x a b : ℝ) :
    IntervalIntegrable (navierGreen1 x) volume a b :=
  (continuous_navierGreen1_right x).intervalIntegrable a b

/-- Exact integral of `ODE.navierGreen0 x s` over `s ∈ [0, 1]` for `x ∈ [0, 1]`. -/
theorem integral_navierGreen0_eq {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, navierGreen0 x s = (x ^ 4 - 2 * x ^ 3 + x) / 24 := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_navierGreen0 x 0 x) (intervalIntegrable_navierGreen0 x x 1)).symm
  have hL : ∫ s in (0 : ℝ)..x, navierGreen0 x s =
      (1 / 24 : ℝ) * (x - 1) * (3 * x ^ 4 - 4 * x ^ 3) := by
    have hc : ∫ s in (0 : ℝ)..x, navierGreen0 x s = ∫ s in (0 : ℝ)..x, g0L x s :=
      intervalIntegral.integral_congr fun _ hs ↦ navierGreen0_of_le (uIcc_of_le hx.1 ▸ hs).2
    have hd : ∀ s ∈ [[(0 : ℝ), x]], HasDerivAt
        (fun t : ℝ ↦ (1 / 6 : ℝ) * (x - 1) * ((x ^ 2 - 2 * x) * (t ^ 2 / 2) + t ^ 4 / 4))
        (g0L x s) s := fun s _ ↦
      hasDerivAt_poly4 0 0 ((1 / 12 : ℝ) * (x - 1) * (x ^ 2 - 2 * x)) 0 ((1 / 24 : ℝ) * (x - 1)) s
        (fun _ ↦ by ring) (by dsimp only [g0L]; ring)
    have hint := (continuous_iff_continuousAt.mpr
      fun s ↦ (g0L_deriv x s).1.continuousAt).intervalIntegrable (μ := volume) 0 x
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring
  have hR : ∫ s in x..1, navierGreen0 x s =
      (1 / 24 : ℝ) * x * (1 - 6 * x ^ 2 + 8 * x ^ 3 - 3 * x ^ 4) := by
    have hc : ∫ s in x..1, navierGreen0 x s = ∫ s in x..1, g0R x s :=
      intervalIntegral.integral_congr fun _ hs ↦ navierGreen0_of_ge (uIcc_of_le hx.2 ▸ hs).1
    have hd : ∀ s ∈ [[x, (1 : ℝ)]], HasDerivAt
        (fun t : ℝ ↦ (1 / 6 : ℝ) * x * (t ^ 4 / 4 - t ^ 3 + (1 + x ^ 2 / 2) * t ^ 2 - x ^ 2 * t))
        (g0R x s) s := fun s _ ↦
      hasDerivAt_poly4 0 (-(1 / 6 : ℝ) * x ^ 3) ((1 / 6 : ℝ) * x * (1 + x ^ 2 / 2))
        (-(1 / 6 : ℝ) * x) ((1 / 24 : ℝ) * x) s (fun _ ↦ by ring) (by dsimp only [g0R]; ring)
    have hint := (continuous_iff_continuousAt.mpr
      fun s ↦ (g0R_deriv x s).1.continuousAt).intervalIntegrable (μ := volume) x 1
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring
  rw [hsplit, hL, hR]; ring

private lemma integral_abs_navierGreen0_eq {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, |navierGreen0 x s| = (x ^ 4 - 2 * x ^ 3 + x) / 24 := by
  rw [← integral_navierGreen0_eq hx]
  exact intervalIntegral.integral_congr fun _ hs ↦
    abs_of_nonneg (navierGreen0_nonneg hx (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))

/-- Sharp $L^1$ bound `∫ s in 0..1, |navierGreen0 x s| ≤ 5 / 384` for `x ∈ [0, 1]`. -/
theorem integral_abs_navierGreen0_le {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, |navierGreen0 x s| ≤ 5 / 384 := by
  rw [integral_abs_navierGreen0_eq hx]
  have hdiff : (5 / 16 : ℝ) - (x ^ 4 - 2 * x ^ 3 + x) =
      (x - 1 / 2) ^ 2 * (5 / 4 + x * (1 - x)) := by ring
  have hnn : 0 ≤ (x - 1 / 2) ^ 2 * (5 / 4 + x * (1 - x)) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
  linarith
/-- Attainment of the sharp $L^1$ norm `5 / 384` for `ODE.navierGreen0` at `x = 1 / 2`. -/
theorem integral_abs_navierGreen0_half : ∫ s in (0 : ℝ)..1, |navierGreen0 (1 / 2) s| = 5 / 384 := by
  rw [integral_abs_navierGreen0_eq ⟨by norm_num, by norm_num⟩]; norm_num
/-- Strict $L^1$ bound `∫ s in 0..1, navierGreen0 x s < 5 / 384` for `x ∈ [0, 1]`, `x ≠ 1 / 2`. -/
theorem integral_navierGreen0_lt {x : ℝ} (hx : x ∈ Icc 0 1) (hne : x ≠ 1 / 2) :
    ∫ s in (0 : ℝ)..1, navierGreen0 x s < 5 / 384 := by
  rw [integral_navierGreen0_eq hx]
  have hdiff : (5 / 16 : ℝ) - (x ^ 4 - 2 * x ^ 3 + x) =
      (x - 1 / 2) ^ 2 * (5 / 4 + x * (1 - x)) := by ring
  have hpos : 0 < (x - 1 / 2) ^ 2 * (5 / 4 + x * (1 - x)) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      (by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
  linarith

private lemma navierGreen1_zero_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ navierGreen1 0 s := by
  rw [navierGreen1_zero_left hs.1]
  have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2); nlinarith [hs.2]
private lemma navierGreen1_one_nonpos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : navierGreen1 1 s ≤ 0 := by
  rw [navierGreen1_one_left hs.2]
  have h1 : 0 ≤ s * (1 - s ^ 2) := by
    have : s * (1 - s ^ 2) = s * (1 - s) * (1 + s) := by ring
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2), hs.1]
  linarith

/-- Exact $L^1$ norm of `ODE.navierGreen1 0` on `[0, 1]`. -/
theorem integral_abs_navierGreen1_zero : ∫ s in (0 : ℝ)..1, |navierGreen1 0 s| = 1 / 24 := by
  have hc : ∫ s in (0 : ℝ)..1, |navierGreen1 0 s| = ∫ s in (0 : ℝ)..1, g1R 0 s :=
    intervalIntegral.integral_congr fun _ hs ↦ by
      have hs' := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs
      rw [abs_of_nonneg (navierGreen1_zero_nonneg hs'), navierGreen1_zero_left hs'.1]
      dsimp only [g1R]; ring
  have hd : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt
      (fun t : ℝ ↦ (1 / 6 : ℝ) * (t ^ 4 / 4 - t ^ 3 + t ^ 2)) (g1R 0 s) s := fun s _ ↦
    hasDerivAt_poly4 0 0 (1 / 6) (-(1 / 6)) (1 / 24) s (fun _ ↦ by ring) (by dsimp only [g1R]; ring)
  have hint := (continuous_iff_continuousAt.mpr
    fun s ↦ (g1R_deriv 0 s).1.continuousAt).intervalIntegrable (μ := volume) 0 1
  rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; norm_num
/-- Exact $L^1$ norm of `ODE.navierGreen1 1` on `[0, 1]`. -/
theorem integral_abs_navierGreen1_one : ∫ s in (0 : ℝ)..1, |navierGreen1 1 s| = 1 / 24 := by
  have hc : ∫ s in (0 : ℝ)..1, |navierGreen1 1 s| = ∫ s in (0 : ℝ)..1, -g1L 1 s :=
    intervalIntegral.integral_congr fun _ hs ↦ by
      have hs' := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs
      rw [abs_of_nonpos (navierGreen1_one_nonpos hs'), navierGreen1_one_left hs'.2]
      dsimp only [g1L]; ring
  have hd : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt
      (fun t : ℝ ↦ (1 / 6 : ℝ) * (t ^ 2 / 2 - t ^ 4 / 4)) (-g1L 1 s) s := fun s _ ↦
    hasDerivAt_poly4 0 0 (1 / 12) 0 (-(1 / 24)) s (fun _ ↦ by ring) (by dsimp only [g1L]; ring)
  have hint := (continuous_iff_continuousAt.mpr
    fun s ↦ (g1L_deriv 1 s).1.neg.continuousAt).intervalIntegrable (μ := volume) 0 1
  rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; norm_num

/-- Sharp $L^1$ bound `∫ s in 0..1, |navierGreen1 x s| ≤ 1 / 24` for `x ∈ [0, 1]`. -/
theorem integral_abs_navierGreen1_le {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, |navierGreen1 x s| ≤ 1 / 24 := by
  rcases le_total x (1 / 2) with hx_le | hx_ge
  · refine (intervalIntegral.integral_mono_on (zero_le_one (α := ℝ))
      ((continuous_navierGreen1_right x).abs.intervalIntegrable 0 1)
      (intervalIntegrable_navierGreen1 0 0 1) fun _ hs ↦
        abs_navierGreen1_le_zero ⟨hx.1, hx_le⟩ hs).trans_eq ?_
    rw [← integral_abs_navierGreen1_zero]
    exact intervalIntegral.integral_congr fun _ hs ↦
      (abs_of_nonneg (navierGreen1_zero_nonneg (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))).symm
  · refine (intervalIntegral.integral_mono_on (zero_le_one (α := ℝ))
      ((continuous_navierGreen1_right x).abs.intervalIntegrable 0 1)
      (intervalIntegrable_navierGreen1 1 0 1).neg fun _ hs ↦
        abs_navierGreen1_le_one ⟨hx_ge, hx.2⟩ hs).trans_eq ?_
    rw [← integral_abs_navierGreen1_one]
    exact intervalIntegral.integral_congr fun _ hs ↦
      (abs_of_nonpos (navierGreen1_one_nonpos (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))).symm

private lemma trapezoidalRule_le_integral_of_deriv_two_nonpos {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x) (hf'' : IntervalIntegrable f'' volume a b)
    (hconc : ∀ x ∈ Icc a b, f'' x ≤ 0) :
    intervalIntegral.trapezoidalRule f a b ≤ ∫ x in a..b, f x := by
  have hpeano := intervalIntegral.integral_sub_trapezoidalRule_eq_peano
    (uIcc_of_le hab ▸ hf) (uIcc_of_le hab ▸ hf') hf''
  have hker : 0 ≤ ∫ x in a..b, (x - a) * (x - b) * f'' x :=
    intervalIntegral.integral_nonneg hab fun x hx ↦ mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2)) (hconc x hx)
  linarith

/-- Concave composite trapezoidal bound: if `f'' ≤ 0` on `[a, b]` with `a ≤ b` and `0 < N`, then
`intervalIntegral.compositeTrapezoidal f a b N ≤ ∫ x in a..b, f x`. -/
theorem compositeTrapezoidal_le_integral_of_deriv_two_nonpos {f f' f'' : ℝ → ℝ} {a b : ℝ}
    {N : ℕ} (hab : a ≤ b) (hN : 0 < N) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x) (hf'' : IntervalIntegrable f'' volume a b)
    (hconc : ∀ x ∈ Icc a b, f'' x ≤ 0) :
    intervalIntegral.compositeTrapezoidal f a b N ≤ ∫ x in a..b, f x := by
  have hf_cont : ContinuousOn f (Icc a b) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hsub_Icc : ∀ k < N, Icc (intervalIntegral.trapezoidalNode a b N k)
      (intervalIntegral.trapezoidalNode a b N (k + 1)) ⊆ Icc a b := fun k hk ↦
    Icc_subset_Icc (intervalIntegral.trapezoidalNode_mem_Icc hab hN.ne' hk.le).1
      (intervalIntegral.trapezoidalNode_mem_Icc hab hN.ne' hk).2
  have hsplit : ∫ x in a..b, f x = ∑ k ∈ Finset.range N,
      ∫ x in intervalIntegral.trapezoidalNode a b N k..
        intervalIntegral.trapezoidalNode a b N (k + 1), f x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := intervalIntegral.trapezoidalNode a b N) (n := N) (f := f) fun k hk ↦
        (hf_cont.mono (hsub_Icc k hk)).intervalIntegrable_of_Icc (μ := volume)
          (intervalIntegral.trapezoidalNode_mono hab N (Nat.le_succ k))
    rwa [intervalIntegral.trapezoidalNode_zero,
      intervalIntegral.trapezoidalNode_self a b hN.ne', eq_comm] at h
  rw [intervalIntegral.compositeTrapezoidal_def, hsplit]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hsub := hsub_Icc k (Finset.mem_range.mp hk)
  have hle := intervalIntegral.trapezoidalNode_mono hab N (Nat.le_succ k)
  exact trapezoidalRule_le_integral_of_deriv_two_nonpos hle
    (fun x hx ↦ hf x (hsub hx)) (fun x hx ↦ hf' x (hsub hx))
    (hf''.mono_set (by rw [uIcc_of_le hle, uIcc_of_le hab]; exact hsub))
    (fun x hx ↦ hconc x (hsub hx))

/-- Grid-sum $L^1$ bound for `ODE.navierGreen0`: for `0 < N` and `i ≤ N`,
`compositeTrapezoidal (fun s ↦ |navierGreen0 (trapezoidalNode 0 1 N i) s|) 0 1 N ≤ 5 / 384`. -/
theorem compositeTrapezoidal_abs_navierGreen0_le {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    intervalIntegral.compositeTrapezoidal
      (fun s ↦ |navierGreen0 (intervalIntegral.trapezoidalNode 0 1 N i) s|) 0 1 N ≤ 5 / 384 := by
  let x : ℝ := intervalIntegral.trapezoidalNode 0 1 N i
  have hx := intervalIntegral.trapezoidalNode_mem_Icc (zero_le_one (α := ℝ)) hN.ne' hi
  have hpanel : ∀ {t₀ t₁ : ℝ} {g g' g'' : ℝ → ℝ}, t₀ ≤ t₁ →
      (∀ s ∈ Icc t₀ t₁, |navierGreen0 x s| = g s) → (∀ s ∈ Icc t₀ t₁, navierGreen0 x s = g s) →
      (∀ s, HasDerivAt g (g' s) s) → (∀ s, HasDerivAt g' (g'' s) s) →
      IntervalIntegrable g'' volume t₀ t₁ → (∀ s ∈ Icc t₀ t₁, g'' s ≤ 0) →
      intervalIntegral.trapezoidalRule (fun s ↦ |navierGreen0 x s|) t₀ t₁ ≤
        ∫ s in t₀..t₁, navierGreen0 x s := fun {t₀ t₁ g _ _} hle heq heqi hg hg' hg'' hconc ↦ by
    rw [show intervalIntegral.trapezoidalRule (fun s ↦ |navierGreen0 x s|) t₀ t₁ =
        intervalIntegral.trapezoidalRule g t₀ t₁ by simp only [intervalIntegral.trapezoidalRule_def,
          heq t₀ (left_mem_Icc.mpr hle), heq t₁ (right_mem_Icc.mpr hle)],
      intervalIntegral.integral_congr fun _ hs ↦ heqi _ (uIcc_of_le hle ▸ hs)]
    exact trapezoidalRule_le_integral_of_deriv_two_nonpos hle
      (fun s _ ↦ hg s) (fun s _ ↦ hg' s) hg'' hconc
  have hconc_panel : ∀ k ∈ Finset.range N,
      intervalIntegral.trapezoidalRule (fun s ↦ |navierGreen0 x s|)
          (intervalIntegral.trapezoidalNode 0 1 N k)
          (intervalIntegral.trapezoidalNode 0 1 N (k + 1)) ≤
        ∫ s in intervalIntegral.trapezoidalNode 0 1 N k..
          intervalIntegral.trapezoidalNode 0 1 N (k + 1), navierGreen0 x s := fun k hk ↦ by
    have hk_lt := Finset.mem_range.mp hk
    let t₀ := intervalIntegral.trapezoidalNode 0 1 N k
    let t₁ := intervalIntegral.trapezoidalNode 0 1 N (k + 1)
    have ht_le := intervalIntegral.trapezoidalNode_mono (zero_le_one (α := ℝ)) N (Nat.le_succ k)
    have ht_Icc : Icc t₀ t₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc
      (intervalIntegral.trapezoidalNode_mem_Icc (zero_le_one (α := ℝ)) hN.ne' hk_lt.le).1
      (intervalIntegral.trapezoidalNode_mem_Icc (zero_le_one (α := ℝ)) hN.ne' hk_lt).2
    rcases lt_or_ge k i with hki | hik
    · have hle_x := intervalIntegral.trapezoidalNode_mono (zero_le_one (α := ℝ)) N hki
      exact hpanel ht_le
        (fun s hs ↦ by
          rw [abs_of_nonneg (navierGreen0_nonneg hx (ht_Icc hs)),
            navierGreen0_of_le (hs.2.trans hle_x)])
        (fun s hs ↦ navierGreen0_of_le (hs.2.trans hle_x))
        (fun s ↦ (g0L_deriv x s).1) (fun s ↦ (g0L_deriv x s).2.1)
        ((continuous_const.mul continuous_id).intervalIntegrable t₀ t₁)
        (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (ht_Icc hs).1)
    · have hx_le := intervalIntegral.trapezoidalNode_mono (zero_le_one (α := ℝ)) N hik
      exact hpanel ht_le
        (fun s hs ↦ by
          rw [abs_of_nonneg (navierGreen0_nonneg hx (ht_Icc hs)),
            navierGreen0_of_ge (hx_le.trans hs.1)])
        (fun s hs ↦ navierGreen0_of_ge (hx_le.trans hs.1))
        (fun s ↦ (g0R_deriv x s).1) (fun s ↦ (g0R_deriv x s).2.1)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable t₀ t₁)
        (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.mpr (ht_Icc hs).2))
  have hsplit : ∫ s in (0 : ℝ)..1, navierGreen0 x s = ∑ k ∈ Finset.range N,
      ∫ s in intervalIntegral.trapezoidalNode 0 1 N k..
        intervalIntegral.trapezoidalNode 0 1 N (k + 1), navierGreen0 x s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := intervalIntegral.trapezoidalNode 0 1 N) (n := N) (f := navierGreen0 x)
      fun k _ ↦ intervalIntegrable_navierGreen0 x _ _
    rwa [intervalIntegral.trapezoidalNode_zero,
      intervalIntegral.trapezoidalNode_self 0 1 hN.ne', eq_comm] at h
  calc intervalIntegral.compositeTrapezoidal (fun s ↦ |navierGreen0 x s|) 0 1 N
      ≤ ∑ k ∈ Finset.range N, ∫ s in intervalIntegral.trapezoidalNode 0 1 N k..
          intervalIntegral.trapezoidalNode 0 1 N (k + 1), navierGreen0 x s :=
        Finset.sum_le_sum hconc_panel
    _ = ∫ s in (0 : ℝ)..1, |navierGreen0 x s| := by
        rw [← hsplit]; exact intervalIntegral.integral_congr fun _ hs ↦
          (abs_of_nonneg (navierGreen0_nonneg hx (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))).symm
    _ ≤ 5 / 384 := integral_abs_navierGreen0_le hx

/-- Grid-sum $L^1$ bound for `ODE.navierGreen1`: for `0 < N` and `x ∈ [0, 1]`,
`compositeTrapezoidal (fun s ↦ |navierGreen1 x s|) 0 1 N ≤ 1 / 24`. -/
theorem compositeTrapezoidal_abs_navierGreen1_le {N : ℕ} {x : ℝ} (hN : 0 < N)
    (hx : x ∈ Icc 0 1) :
    intervalIntegral.compositeTrapezoidal (fun s ↦ |navierGreen1 x s|) 0 1 N ≤ 1 / 24 := by
  have hbound : ∀ {g g' g'' : ℝ → ℝ}, (∀ s ∈ Icc (0 : ℝ) 1, |navierGreen1 x s| ≤ g s) →
      (∀ s, HasDerivAt g (g' s) s) → (∀ s, HasDerivAt g' (g'' s) s) →
      IntervalIntegrable g'' volume 0 1 → (∀ s ∈ Icc (0 : ℝ) 1, g'' s ≤ 0) →
      ∫ s in (0 : ℝ)..1, g s = 1 / 24 →
      intervalIntegral.compositeTrapezoidal (fun s ↦ |navierGreen1 x s|) 0 1 N ≤ 1 / 24 := by
    intro g g' g'' hle hg hg' hg'' hconc hint
    exact (intervalIntegral.compositeTrapezoidal_mono (zero_le_one (α := ℝ)) hN.ne' hle).trans
      ((compositeTrapezoidal_le_integral_of_deriv_two_nonpos (zero_le_one (α := ℝ)) hN
        (fun s _ ↦ hg s) (fun s _ ↦ hg' s) hg'' hconc).trans_eq hint)
  rcases le_total x (1 / 2) with hx_le | hx_ge
  · refine hbound (g := g1R 0) (fun s hs ↦ (abs_navierGreen1_le_zero ⟨hx.1, hx_le⟩ hs).trans_eq
        (by rw [navierGreen1_zero_left hs.1]; dsimp only [g1R]; ring))
      (fun s ↦ (g1R_deriv 0 s).1) (fun s ↦ (g1R_deriv 0 s).2)
      ((continuous_id.sub continuous_const).intervalIntegrable 0 1) (fun _ hs ↦ sub_nonpos.mpr hs.2)
      (by
        rw [← integral_abs_navierGreen1_zero]
        refine intervalIntegral.integral_congr fun _ hs ↦ ?_
        have hs' := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs
        rw [abs_of_nonneg (navierGreen1_zero_nonneg hs'), navierGreen1_zero_left hs'.1]
        dsimp only [g1R]; ring)
  · refine hbound (g := fun s ↦ -g1L 1 s)
      (fun s hs ↦ (abs_navierGreen1_le_one ⟨hx_ge, hx.2⟩ hs).trans_eq
        (by rw [navierGreen1_one_left hs.2]; dsimp only [g1L]; ring))
      (fun s ↦ (g1L_deriv 1 s).1.neg) (fun s ↦ (g1L_deriv 1 s).2.neg)
      (continuous_id.neg.intervalIntegrable 0 1) (fun _ hs ↦ neg_nonpos.mpr hs.1)
      (by
        rw [← integral_abs_navierGreen1_one]
        refine intervalIntegral.integral_congr fun _ hs ↦ ?_
        have hs' := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs
        rw [abs_of_nonpos (navierGreen1_one_nonpos hs'), navierGreen1_one_left hs'.2]
        dsimp only [g1L]; ring)

end L1AndTrapezoidal

/-! ### 3. Navier Integral Operators, Regularity Lift, and Boundary Value Equivalence -/

section NavierOperators

/-- Fourth-order Navier Green integral operator on `[0, 1]`. -/
noncomputable def navierGreenOp (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, navierGreen0 x s * φ s
/-- Definitional formula for `ODE.navierGreenOp`. -/
theorem navierGreenOp_def (φ : ℝ → ℝ) :
    navierGreenOp φ = fun x ↦ ∫ s in (0 : ℝ)..1, navierGreen0 x s * φ s := rfl
/-- Pointwise formula for `ODE.navierGreenOp`. -/
theorem navierGreenOp_apply (φ : ℝ → ℝ) (x : ℝ) :
    navierGreenOp φ x = ∫ s in (0 : ℝ)..1, navierGreen0 x s * φ s := rfl
/-- Derivative integral operator associated with `ODE.navierGreenOp`. -/
noncomputable def navierGreenDerivOp (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, navierGreen1 x s * φ s
/-- Definitional formula for `ODE.navierGreenDerivOp`. -/
theorem navierGreenDerivOp_def (φ : ℝ → ℝ) :
    navierGreenDerivOp φ = fun x ↦ ∫ s in (0 : ℝ)..1, navierGreen1 x s * φ s := rfl
/-- Pointwise formula for `ODE.navierGreenDerivOp`. -/
theorem navierGreenDerivOp_apply (φ : ℝ → ℝ) (x : ℝ) :
    navierGreenDerivOp φ x = ∫ s in (0 : ℝ)..1, navierGreen1 x s * φ s := rfl
@[simp, grind =] theorem navierGreenOp_zero (x : ℝ) : navierGreenOp 0 x = 0 := by
  simp [navierGreenOp]
@[simp, grind =] theorem navierGreenDerivOp_zero (x : ℝ) : navierGreenDerivOp 0 x = 0 := by
  simp [navierGreenDerivOp]
@[simp] theorem navierGreenOp_smul (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    navierGreenOp (fun s ↦ c * φ s) x = c * navierGreenOp φ x := by
  simp only [navierGreenOp_apply, ← intervalIntegral.integral_const_mul]; congr 1 with s; ring
@[simp] theorem navierGreenDerivOp_smul (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    navierGreenDerivOp (fun s ↦ c * φ s) x = c * navierGreenDerivOp φ x := by
  simp only [navierGreenDerivOp_apply, ← intervalIntegral.integral_const_mul]; congr 1 with s; ring

private lemma integral_mul_add_sub {K φ₁ φ₂ : ℝ → ℝ} (hK : Continuous K)
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) :
    (∫ s in (0 : ℝ)..1, K s * (φ₁ s + φ₂ s)) =
      (∫ s in (0 : ℝ)..1, K s * φ₁ s) + ∫ s in (0 : ℝ)..1, K s * φ₂ s ∧
    (∫ s in (0 : ℝ)..1, K s * (φ₁ s - φ₂ s)) =
      (∫ s in (0 : ℝ)..1, K s * φ₁ s) - ∫ s in (0 : ℝ)..1, K s * φ₂ s := by
  have hi₁ := h₁.continuousOn_mul hK.continuousOn; have hi₂ := h₂.continuousOn_mul hK.continuousOn
  exact ⟨by simpa only [mul_add] using intervalIntegral.integral_add hi₁ hi₂,
    by simpa only [mul_sub] using intervalIntegral.integral_sub hi₁ hi₂⟩

/-- Additivity of `ODE.navierGreenOp` on interval-integrable functions over `[0, 1]`. -/
theorem navierGreenOp_add {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (x : ℝ) :
    navierGreenOp (fun s ↦ φ₁ s + φ₂ s) x = navierGreenOp φ₁ x + navierGreenOp φ₂ x :=
  (integral_mul_add_sub (continuous_navierGreen0_right x) h₁ h₂).1
/-- Subtractivity of `ODE.navierGreenOp` on interval-integrable functions over `[0, 1]`. -/
theorem navierGreenOp_sub {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (x : ℝ) :
    navierGreenOp (fun s ↦ φ₁ s - φ₂ s) x = navierGreenOp φ₁ x - navierGreenOp φ₂ x :=
  (integral_mul_add_sub (continuous_navierGreen0_right x) h₁ h₂).2
/-- Additivity of `ODE.navierGreenDerivOp` on interval-integrable functions over `[0, 1]`. -/
theorem navierGreenDerivOp_add {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (x : ℝ) :
    navierGreenDerivOp (fun s ↦ φ₁ s + φ₂ s) x =
      navierGreenDerivOp φ₁ x + navierGreenDerivOp φ₂ x :=
  (integral_mul_add_sub (continuous_navierGreen1_right x) h₁ h₂).1
/-- Subtractivity of `ODE.navierGreenDerivOp` on interval-integrable functions over `[0, 1]`. -/
theorem navierGreenDerivOp_sub {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable φ₁ volume 0 1) (h₂ : IntervalIntegrable φ₂ volume 0 1) (x : ℝ) :
    navierGreenDerivOp (fun s ↦ φ₁ s - φ₂ s) x =
      navierGreenDerivOp φ₁ x - navierGreenDerivOp φ₂ x :=
  (integral_mul_add_sub (continuous_navierGreen1_right x) h₁ h₂).2

@[simp, grind =] theorem navierGreenOp_zero_left (φ : ℝ → ℝ) : navierGreenOp φ 0 = 0 := by
  rw [navierGreenOp_apply]; convert intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1) using 1
  exact intervalIntegral.integral_congr fun _ hs ↦ by
    rw [navierGreen0_zero_left (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs).1, zero_mul]
@[simp, grind =] theorem navierGreenOp_one_left (φ : ℝ → ℝ) : navierGreenOp φ 1 = 0 := by
  rw [navierGreenOp_apply]; convert intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1) using 1
  exact intervalIntegral.integral_congr fun _ hs ↦ by
    rw [navierGreen0_one_left (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs).2, zero_mul]
/-- Congruence of `ODE.navierGreenOp` on `[0, 1]`. -/
theorem navierGreenOp_congr_Icc {φ₁ φ₂ : ℝ → ℝ} (hEq : EqOn φ₁ φ₂ (Icc 0 1)) (x : ℝ) :
    navierGreenOp φ₁ x = navierGreenOp φ₂ x :=
  intervalIntegral.integral_congr fun _ hs ↦ by rw [hEq (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs)]
/-- Congruence of `ODE.navierGreenDerivOp` on `[0, 1]`. -/
theorem navierGreenDerivOp_congr_Icc {φ₁ φ₂ : ℝ → ℝ} (hEq : EqOn φ₁ φ₂ (Icc 0 1)) (x : ℝ) :
    navierGreenDerivOp φ₁ x = navierGreenDerivOp φ₂ x :=
  intervalIntegral.integral_congr fun _ hs ↦ by rw [hEq (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs)]

private lemma abs_integral_mul_le_mul_integral_abs {K φ : ℝ → ℝ} {M : ℝ}
    (hK : Continuous K) (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc 0 1, |φ s| ≤ M) :
    |∫ s in (0 : ℝ)..1, K s * φ s| ≤ M * ∫ s in (0 : ℝ)..1, |K s| := by
  have h1 := (hK.continuousOn.mul hφ).intervalIntegrable_of_Icc (μ := volume) (zero_le_one (α := ℝ))
  have h2 := (hK.abs.intervalIntegrable (μ := volume) 0 1).const_mul M
  calc |∫ s in (0 : ℝ)..1, K s * φ s|
      ≤ ∫ s in (0 : ℝ)..1, |K s * φ s| :=
        intervalIntegral.abs_integral_le_integral_abs (zero_le_one (α := ℝ))
    _ ≤ ∫ s in (0 : ℝ)..1, M * |K s| :=
        intervalIntegral.integral_mono_on (zero_le_one (α := ℝ)) h1.abs h2 fun s hs ↦ by
          rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM s hs) (abs_nonneg _)
    _ = M * ∫ s in (0 : ℝ)..1, |K s| := intervalIntegral.integral_const_mul M _

/-- Sharp $L^\infty$ operator bound `|ODE.navierGreenOp φ x| ≤ (5 / 384) * M` on `[0, 1]`. -/
theorem abs_navierGreenOp_le {φ : ℝ → ℝ} {M x : ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc 0 1, |φ s| ≤ M) (hx : x ∈ Icc 0 1) :
    |navierGreenOp φ x| ≤ (5 / 384 : ℝ) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 (left_mem_Icc.mpr (zero_le_one (α := ℝ))))
  exact (abs_integral_mul_le_mul_integral_abs (continuous_navierGreen0_right x) hφ hM).trans
    ((mul_le_mul_of_nonneg_left (integral_abs_navierGreen0_le hx) hM_nn).trans_eq (mul_comm M _))

/-- Strict $L^\infty$ operator bound `|ODE.navierGreenOp φ x| < (5 / 384) * M` for `x ≠ 1 / 2`
and `0 < M`. -/
theorem abs_navierGreenOp_lt_of_ne_half {φ : ℝ → ℝ} {M x : ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc 0 1, |φ s| ≤ M) (hM_pos : 0 < M)
    (hx : x ∈ Icc 0 1) (hne : x ≠ 1 / 2) : |navierGreenOp φ x| < (5 / 384 : ℝ) * M := by
  have hlt : ∫ s in (0 : ℝ)..1, |navierGreen0 x s| < 5 / 384 := by
    have hc : ∫ s in (0 : ℝ)..1, |navierGreen0 x s| = ∫ s in (0 : ℝ)..1, navierGreen0 x s :=
      intervalIntegral.integral_congr fun _ hs ↦
        abs_of_nonneg (navierGreen0_nonneg hx (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))
    rw [hc]; exact integral_navierGreen0_lt hx hne
  exact (abs_integral_mul_le_mul_integral_abs (continuous_navierGreen0_right x) hφ hM).trans_lt
    ((mul_lt_mul_of_pos_left hlt hM_pos).trans_eq (mul_comm M _))

/-- Sharp $L^\infty$ bound `|ODE.navierGreenDerivOp φ x| ≤ (1 / 24) * M` on `[0, 1]`. -/
theorem abs_navierGreenDerivOp_le {φ : ℝ → ℝ} {M x : ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc 0 1, |φ s| ≤ M) (hx : x ∈ Icc 0 1) :
    |navierGreenDerivOp φ x| ≤ (1 / 24 : ℝ) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 (left_mem_Icc.mpr (zero_le_one (α := ℝ))))
  exact (abs_integral_mul_le_mul_integral_abs (continuous_navierGreen1_right x) hφ hM).trans
    ((mul_le_mul_of_nonneg_left (integral_abs_navierGreen1_le hx) hM_nn).trans_eq (mul_comm M _))

/-- Strict interior positivity of `ODE.navierGreenOp` on `(0, 1)`. -/
theorem navierGreenOp_pos {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hnn : ∀ s ∈ Icc 0 1, 0 ≤ φ s) (hpos : ∃ s₀ ∈ Icc 0 1, 0 < φ s₀)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < navierGreenOp φ x := by
  obtain ⟨s₀, hs₀, hφ₀⟩ := hpos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hφ s₀ hs₀) (φ s₀ / 2) (by linarith)
  let t : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  let s₁ : ℝ := (1 - t) * s₀ + t * (1 / 2)
  have hs₁_Ioo : s₁ ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [s₁]
    exact ⟨by nlinarith [hs₀.1, ht_pos, ht_le], by nlinarith [hs₀.2, ht_pos, ht_le]⟩
  have hs₁_dist : dist s₁ s₀ < δ := by
    rw [Real.dist_eq, show s₁ - s₀ = t * (1 / 2 - s₀) by dsimp only [s₁]; ring,
      abs_mul, abs_of_pos ht_pos]
    have hhalf : |1 / 2 - s₀| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩
    exact (mul_le_mul (min_le_right _ _) hhalf (abs_nonneg _) (by positivity)).trans_lt
      (by linarith)
  have hlt := hδ (Ioo_subset_Icc_self hs₁_Ioo) hs₁_dist
  rw [Real.dist_eq] at hlt
  exact intervalIntegral.integral_pos zero_lt_one
    ((continuous_navierGreen0_right x).continuousOn.mul hφ)
    (fun s hs ↦ mul_nonneg (navierGreen0_nonneg (Ioo_subset_Icc_self hx) (Ioc_subset_Icc_self hs))
      (hnn s (Ioc_subset_Icc_self hs)))
    ⟨s₁, Ioo_subset_Icc_self hs₁_Ioo,
      mul_pos (navierGreen0_pos hx hs₁_Ioo) (by linarith [(abs_lt.mp hlt).1])⟩

/-- Second-order Dirichlet Green's operator on `[0, 1]`. -/
noncomputable def unitDirichletOp (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x - 1) * (∫ s in (0 : ℝ)..x, s * ψ s) + x * (∫ s in x..1, (s - 1) * ψ s)
/-- Definitional formula for `ODE.unitDirichletOp`. -/
theorem unitDirichletOp_def (ψ : ℝ → ℝ) : unitDirichletOp ψ = fun x ↦
    (x - 1) * (∫ s in (0 : ℝ)..x, s * ψ s) + x * (∫ s in x..1, (s - 1) * ψ s) := rfl
/-- Pointwise formula for `ODE.unitDirichletOp`. -/
theorem unitDirichletOp_apply (ψ : ℝ → ℝ) (x : ℝ) : unitDirichletOp ψ x =
    (x - 1) * (∫ s in (0 : ℝ)..x, s * ψ s) + x * (∫ s in x..1, (s - 1) * ψ s) := rfl
@[simp, grind =] theorem unitDirichletOp_zero_left (ψ : ℝ → ℝ) : unitDirichletOp ψ 0 = 0 := by
  simp [unitDirichletOp]
@[simp, grind =] theorem unitDirichletOp_one_left (ψ : ℝ → ℝ) : unitDirichletOp ψ 1 = 0 := by
  simp [unitDirichletOp]
/-- First-derivative integral operator for `ODE.unitDirichletOp`. -/
noncomputable def unitDirichletDerivOp (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..x, s * ψ s) + ∫ s in x..1, (s - 1) * ψ s
/-- Definitional formula for `ODE.unitDirichletDerivOp`. -/
theorem unitDirichletDerivOp_def (ψ : ℝ → ℝ) : unitDirichletDerivOp ψ = fun x ↦
    (∫ s in (0 : ℝ)..x, s * ψ s) + ∫ s in x..1, (s - 1) * ψ s := rfl
/-- Pointwise formula for `ODE.unitDirichletDerivOp`. -/
theorem unitDirichletDerivOp_apply (ψ : ℝ → ℝ) (x : ℝ) :
    unitDirichletDerivOp ψ x = (∫ s in (0 : ℝ)..x, s * ψ s) + ∫ s in x..1, (s - 1) * ψ s := rfl

private lemma unitDirichlet_hasDerivWithinAt_integrals {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, s * ψ s) (x * ψ x) (Icc 0 1) x ∧
      HasDerivWithinAt (fun t ↦ ∫ s in t..1, (s - 1) * ψ s) (-((x - 1) * ψ x)) (Icc 0 1) x := by
  have hfact : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  have hf₁ : ContinuousOn (fun s ↦ s * ψ s) (Icc 0 1) := continuousOn_id.mul hψ
  have hf₂ : ContinuousOn (fun s ↦ (s - 1) * ψ s) (Icc 0 1) :=
    (continuousOn_id.sub continuousOn_const).mul hψ
  exact ⟨intervalIntegral.integral_hasDerivWithinAt_right
      ((hf₁.mono (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable)
      (hf₁.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf₁ x hx),
    intervalIntegral.integral_hasDerivWithinAt_left
      ((hf₂.mono (uIcc_of_le hx.2 ▸ Icc_subset_Icc_left hx.1)).intervalIntegrable)
      (hf₂.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf₂ x hx)⟩

/-- First derivative within `[0, 1]` of `ODE.unitDirichletOp ψ`. -/
theorem hasDerivWithinAt_unitDirichletOp {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (unitDirichletOp ψ) (unitDirichletDerivOp ψ x) (Icc 0 1) x := by
  obtain ⟨hI₁, hI₂⟩ := unitDirichlet_hasDerivWithinAt_integrals hψ hx
  convert (((hasDerivWithinAt_id x (Icc 0 1)).sub_const 1).mul hI₁).add
    ((hasDerivWithinAt_id x (Icc 0 1)).mul hI₂) using 1
  · funext t; simp only [unitDirichletOp_apply, Pi.add_apply, Pi.mul_apply, id_eq]
  · simp only [unitDirichletDerivOp_apply, id_eq]; ring

/-- Second derivative within `[0, 1]` of `ODE.unitDirichletOp ψ` via `ODE.unitDirichletDerivOp`. -/
theorem hasDerivWithinAt_unitDirichletDerivOp {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (unitDirichletDerivOp ψ) (ψ x) (Icc 0 1) x := by
  obtain ⟨hI₁, hI₂⟩ := unitDirichlet_hasDerivWithinAt_integrals hψ hx
  convert hI₁.add hI₂ using 1; · funext _; rfl
  · ring

/-- Arbitrary-order regularity lift for `ODE.unitDirichletOp`: `C^n → C^(n + 2)` on `[0, 1]`. -/
theorem contDiffOn_unitDirichletOp (n : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ n ψ (Icc 0 1)) :
    ContDiffOn ℝ (n + 2 : ℕ) (unitDirichletOp ψ) (Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hcd1 : ContDiffOn ℝ (n + 1 : ℕ) (unitDirichletDerivOp ψ) (Icc 0 1) := by
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from by norm_cast,
      contDiffOn_succ_iff_derivWithin hud]
    exact ⟨fun _ hx ↦
      (hasDerivWithinAt_unitDirichletDerivOp hψ.continuousOn hx).differentiableWithinAt,
      fun htop ↦ by simp at htop, hψ.congr fun x hx ↦
        (hasDerivWithinAt_unitDirichletDerivOp hψ.continuousOn hx).derivWithin (hud x hx)⟩
  rw [show ((n + 2 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 from by norm_cast,
    contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ hx ↦ (hasDerivWithinAt_unitDirichletOp hψ.continuousOn hx).differentiableWithinAt,
    fun htop ↦ by simp at htop, hcd1.congr fun x hx ↦
      (hasDerivWithinAt_unitDirichletOp hψ.continuousOn hx).derivWithin (hud x hx)⟩

/-- Second iterated derivative within `[0, 1]` of `ODE.unitDirichletOp ψ` equals `ψ`. -/
theorem iteratedDerivWithin_two_unitDirichletOp {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    iteratedDerivWithin 2 (unitDirichletOp ψ) (Icc 0 1) x = ψ x := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hd1 : EqOn (derivWithin (unitDirichletOp ψ) (Icc 0 1)) (unitDirichletDerivOp ψ)
      (Icc 0 1) := fun y hy ↦ (hasDerivWithinAt_unitDirichletOp hψ hy).derivWithin (hud y hy)
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd1 (hd1 hx)]
  exact (hasDerivWithinAt_unitDirichletDerivOp hψ hx).derivWithin (hud x hx)

private lemma integral_poly_mul_iteratedDerivWithin_four {u p₀ p₁ p₂ p₃ : ℝ → ℝ} {a b : ℝ}
    (hu : ContDiffOn ℝ 4 u (Icc 0 1)) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) (hp₀ : ∀ s, HasDerivAt p₀ (p₁ s) s) (hp₁ : ∀ s, HasDerivAt p₁ (p₂ s) s)
    (hp₂ : ∀ s, HasDerivAt p₂ (p₃ s) s) (hp₃ : ∀ s, HasDerivAt p₃ 0 s) :
    ∫ s in a..b, p₀ s * iteratedDerivWithin 4 u (Icc 0 1) s =
      (p₀ b * iteratedDerivWithin 3 u (Icc 0 1) b - p₁ b * iteratedDerivWithin 2 u (Icc 0 1) b +
          p₂ b * derivWithin u (Icc 0 1) b - p₃ b * u b) -
        (p₀ a * iteratedDerivWithin 3 u (Icc 0 1) a - p₁ a * iteratedDerivWithin 2 u (Icc 0 1) a +
          p₂ a * derivWithin u (Icc 0 1) a - p₃ a * u a) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hsub : [[a, b]] ⊆ Icc (0 : ℝ) 1 := by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2
  have hibp : ∀ (k : ℕ), k < 4 → ∀ {q q' : ℝ → ℝ}, (∀ s, HasDerivAt q (q' s) s) →
      IntervalIntegrable q' volume a b →
      ∫ s in a..b, q s * iteratedDerivWithin (k + 1) u (Icc 0 1) s =
        q b * iteratedDerivWithin k u (Icc 0 1) b - q a * iteratedDerivWithin k u (Icc 0 1) a -
          ∫ s in a..b, q' s * iteratedDerivWithin k u (Icc 0 1) s := fun k hk _ _ hq hq' ↦
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun s _ ↦ (hq s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hdw := ((hu.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hud s
          (hsub hs)).hasDerivWithinAt).mono hsub
        rwa [← iteratedDerivWithin_succ] at hdw)
      hq' (((hu.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.succ_le_of_lt hk)
        hud).mono hsub).intervalIntegrable)
  have hp_int : ∀ {q q' : ℝ → ℝ}, (∀ s, HasDerivAt q (q' s) s) → IntervalIntegrable q volume a b :=
    fun hq ↦ (continuous_iff_continuousAt.mpr fun s ↦ (hq s).continuousAt).intervalIntegrable a b
  have h1 := hibp 3 (by norm_num) hp₀ (hp_int hp₁)
  have h2 := hibp 2 (by norm_num) hp₁ (hp_int hp₂)
  have h3 := hibp 1 (by norm_num) hp₂ (hp_int hp₃)
  have h4 := hibp 0 (by norm_num) hp₃ intervalIntegrable_const
  norm_num only at h1 h2 h3 h4
  simp only [zero_mul, intervalIntegral.integral_zero, sub_zero,
    iteratedDerivWithin_zero, iteratedDerivWithin_one] at h1 h2 h3 h4
  linarith

private lemma integral_split_kernel_ibp {u K p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffOn ℝ 4 u (Icc 0 1)) (hx : x ∈ Icc (0 : ℝ) 1) (hK : Continuous K)
    (hKL : ∀ s ∈ Icc (0 : ℝ) x, K s = p₀ s) (hKR : ∀ s ∈ Icc x (1 : ℝ), K s = q₀ s)
    (hp₀ : ∀ s, HasDerivAt p₀ (p₁ s) s) (hp₁ : ∀ s, HasDerivAt p₁ (p₂ s) s)
    (hp₂ : ∀ s, HasDerivAt p₂ (p₃ s) s) (hp₃ : ∀ s, HasDerivAt p₃ 0 s)
    (hq₀ : ∀ s, HasDerivAt q₀ (q₁ s) s) (hq₁ : ∀ s, HasDerivAt q₁ (q₂ s) s)
    (hq₂ : ∀ s, HasDerivAt q₂ (q₃ s) s) (hq₃ : ∀ s, HasDerivAt q₃ 0 s) :
    ∫ s in (0 : ℝ)..1, K s * iteratedDerivWithin 4 u (Icc 0 1) s =
      ((p₀ x - q₀ x) * iteratedDerivWithin 3 u (Icc 0 1) x -
          (p₁ x - q₁ x) * iteratedDerivWithin 2 u (Icc 0 1) x +
          (p₂ x - q₂ x) * derivWithin u (Icc 0 1) x - (p₃ x - q₃ x) * u x) -
        (p₀ 0 * iteratedDerivWithin 3 u (Icc 0 1) 0 - p₁ 0 * iteratedDerivWithin 2 u (Icc 0 1) 0 +
          p₂ 0 * derivWithin u (Icc 0 1) 0 - p₃ 0 * u 0) +
        (q₀ 1 * iteratedDerivWithin 3 u (Icc 0 1) 1 - q₁ 1 * iteratedDerivWithin 2 u (Icc 0 1) 1 +
          q₂ 1 * derivWithin u (Icc 0 1) 1 - q₃ 1 * u 1) := by
  have hu4 := hu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)
  have hsplit : ∫ s in (0 : ℝ)..1, K s * iteratedDerivWithin 4 u (Icc 0 1) s =
      (∫ s in (0 : ℝ)..x, K s * iteratedDerivWithin 4 u (Icc 0 1) s) +
        ∫ s in x..1, K s * iteratedDerivWithin 4 u (Icc 0 1) s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((hK.continuousOn.mul hu4).mono
        (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable)
      (((hK.continuousOn.mul hu4).mono
        (uIcc_of_le hx.2 ▸ Icc_subset_Icc_left hx.1)).intervalIntegrable)).symm
  rw [hsplit,
    intervalIntegral.integral_congr (f := fun s ↦ K s * iteratedDerivWithin 4 u (Icc 0 1) s)
      (g := fun s ↦ p₀ s * iteratedDerivWithin 4 u (Icc 0 1) s)
      (fun s hs ↦ by dsimp only; rw [hKL s (uIcc_of_le hx.1 ▸ hs)]),
    intervalIntegral.integral_congr (f := fun s ↦ K s * iteratedDerivWithin 4 u (Icc 0 1) s)
      (g := fun s ↦ q₀ s * iteratedDerivWithin 4 u (Icc 0 1) s)
      (fun s hs ↦ by dsimp only; rw [hKR s (uIcc_of_le hx.2 ▸ hs)]),
    integral_poly_mul_iteratedDerivWithin_four hu (left_mem_Icc.mpr (zero_le_one (α := ℝ))) hx
      hx.1 hp₀ hp₁ hp₂ hp₃,
    integral_poly_mul_iteratedDerivWithin_four hu hx (right_mem_Icc.mpr (zero_le_one (α := ℝ)))
      hx.2 hq₀ hq₁ hq₂ hq₃]
  ring

/-- Four-fold integration by parts representation for `u` on `[0, 1]`. -/
theorem eqOn_navierGreenOp_of_contDiffOn {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u (Icc 0 1))
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (hu20 : iteratedDerivWithin 2 u (Icc 0 1) 0 = 0)
    (hu21 : iteratedDerivWithin 2 u (Icc 0 1) 1 = 0) :
    EqOn u (navierGreenOp (iteratedDerivWithin 4 u (Icc 0 1))) (Icc 0 1) := fun x hx ↦ by
  have hibp := integral_split_kernel_ibp hu hx (continuous_navierGreen0_right x)
    (fun _ hs ↦ navierGreen0_of_le hs.2) (fun _ hs ↦ navierGreen0_of_ge hs.1)
    (fun s ↦ (g0L_deriv x s).1) (fun s ↦ (g0L_deriv x s).2.1) (fun s ↦ (g0L_deriv x s).2.2)
    (fun s ↦ hasDerivAt_const s (x - 1)) (fun s ↦ (g0R_deriv x s).1) (fun s ↦ (g0R_deriv x s).2.1)
    (fun s ↦ (g0R_deriv x s).2.2) (fun s ↦ hasDerivAt_const s x)
  rw [navierGreenOp_apply, hibp]
  dsimp only [g0L, g0L', g0L'', g0R, g0R', g0R'']; rw [hu0, hu1, hu20, hu21]; ring

/-- Four-fold integration by parts representation for `derivWithin u (Icc 0 1)` on `[0, 1]`. -/
theorem eqOn_navierGreenDerivOp_of_contDiffOn {u : ℝ → ℝ} (hu : ContDiffOn ℝ 4 u (Icc 0 1))
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (hu20 : iteratedDerivWithin 2 u (Icc 0 1) 0 = 0)
    (hu21 : iteratedDerivWithin 2 u (Icc 0 1) 1 = 0) :
    EqOn (derivWithin u (Icc 0 1))
      (navierGreenDerivOp (iteratedDerivWithin 4 u (Icc 0 1))) (Icc 0 1) := fun x hx ↦ by
  have hibp := integral_split_kernel_ibp hu hx (continuous_navierGreen1_right x)
    (fun _ hs ↦ navierGreen1_of_le hs.2) (fun _ hs ↦ navierGreen1_of_ge hs.1)
    (fun s ↦ (g1L_deriv x s).1) (fun s ↦ (g1L_deriv x s).2) (fun s ↦ hasDerivAt_id s)
    (fun s ↦ hasDerivAt_const s 1) (fun s ↦ (g1R_deriv x s).1) (fun s ↦ (g1R_deriv x s).2)
    (fun s ↦ (hasDerivAt_id s).sub_const 1) (fun s ↦ hasDerivAt_const s 1)
  rw [navierGreenDerivOp_apply, hibp]
  dsimp only [g1L, g1L', g1R, g1R']; rw [hu0, hu1, hu20, hu21]; ring

private lemma iterated_unitDirichletOp_props {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ContDiffOn ℝ 4 (unitDirichletOp (unitDirichletOp φ)) (Icc 0 1) ∧
      unitDirichletOp (unitDirichletOp φ) 0 = 0 ∧
      unitDirichletOp (unitDirichletOp φ) 1 = 0 ∧
      iteratedDerivWithin 2 (unitDirichletOp (unitDirichletOp φ)) (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin 2 (unitDirichletOp (unitDirichletOp φ)) (Icc 0 1) 1 = 0 ∧
      EqOn (iteratedDerivWithin 4 (unitDirichletOp (unitDirichletOp φ)) (Icc 0 1)) φ (Icc 0 1) := by
  let v := unitDirichletOp φ; let u := unitDirichletOp v
  have hv_cd : ContDiffOn ℝ 2 v (Icc 0 1) := contDiffOn_unitDirichletOp 0 (contDiffOn_zero.mpr hφ)
  have hu_cd : ContDiffOn ℝ 4 u (Icc 0 1) := contDiffOn_unitDirichletOp 2 hv_cd
  have hu2_eq : EqOn (iteratedDerivWithin 2 u (Icc 0 1)) v (Icc 0 1) :=
    fun _ hx ↦ iteratedDerivWithin_two_unitDirichletOp hv_cd.continuousOn hx
  have hu4_eq : EqOn (iteratedDerivWithin 4 u (Icc 0 1)) φ (Icc 0 1) := fun x hx ↦ by
    have hcomp : iteratedDerivWithin 4 u (Icc 0 1) x =
        iteratedDerivWithin 2 (iteratedDerivWithin 2 u (Icc 0 1)) (Icc 0 1) x := by
      rw [iteratedDerivWithin_eq_iterate (n := 4), show (4 : ℕ) = 2 + 2 from rfl,
        Function.iterate_add_apply, ← iteratedDerivWithin_eq_iterate (n := 2)]
      exact iteratedDerivWithin_congr (fun _ _ ↦ iteratedDerivWithin_eq_iterate.symm) hx
    rw [hcomp, iteratedDerivWithin_congr hu2_eq hx]
    exact iteratedDerivWithin_two_unitDirichletOp hφ hx
  refine ⟨hu_cd, unitDirichletOp_zero_left v, unitDirichletOp_one_left v, ?_, ?_, hu4_eq⟩
  · rw [hu2_eq (left_mem_Icc.mpr (zero_le_one (α := ℝ)))]; exact unitDirichletOp_zero_left φ
  · rw [hu2_eq (right_mem_Icc.mpr (zero_le_one (α := ℝ)))]; exact unitDirichletOp_one_left φ

/-- Factorization identity on `[0, 1]`: `ODE.navierGreenOp φ = unitDirichletOp (unitDirichletOp φ)`.
-/
theorem navierGreenOp_eqOn_unitDirichletOp {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    EqOn (navierGreenOp φ) (unitDirichletOp (unitDirichletOp φ)) (Icc 0 1) := fun x hx ↦ by
  obtain ⟨hcd, h0, h1, h20, h21, h4⟩ := iterated_unitDirichletOp_props hφ
  have eq1 := eqOn_navierGreenOp_of_contDiffOn hcd h0 h1 h20 h21 hx
  rw [navierGreenOp_congr_Icc h4 x] at eq1; exact eq1.symm

/-- Derivative factorization identity on `[0, 1]` for `ODE.navierGreenDerivOp φ`. -/
theorem navierGreenDerivOp_eqOn_unitDirichletOp_deriv {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    EqOn (navierGreenDerivOp φ)
      (derivWithin (unitDirichletOp (unitDirichletOp φ)) (Icc 0 1)) (Icc 0 1) := fun x hx ↦ by
  obtain ⟨hcd, h0, h1, h20, h21, h4⟩ := iterated_unitDirichletOp_props hφ
  have eq1 := eqOn_navierGreenDerivOp_of_contDiffOn hcd h0 h1 h20 h21 hx
  rw [navierGreenDerivOp_congr_Icc h4 x] at eq1; exact eq1.symm

/-- Arbitrary-order regularity lift for `ODE.navierGreenOp`: `C^n → C^(n + 4)` on `[0, 1]`. -/
theorem contDiffOn_navierGreenOp (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ (Icc 0 1)) :
    ContDiffOn ℝ (n + 4 : ℕ) (navierGreenOp φ) (Icc 0 1) :=
  (contDiffOn_unitDirichletOp (n + 2) (contDiffOn_unitDirichletOp n hφ)).congr
    (navierGreenOp_eqOn_unitDirichletOp hφ.continuousOn)

/-- Fourth-order regularity of `ODE.navierGreenOp φ` for any continuous `φ` on `[0, 1]`. -/
theorem contDiffOn_four_navierGreenOp {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ContDiffOn ℝ 4 (navierGreenOp φ) (Icc 0 1) :=
  contDiffOn_navierGreenOp 0 (contDiffOn_zero.mpr hφ)

/-- Exact first derivative within `[0, 1]` of `ODE.navierGreenOp φ` is `ODE.navierGreenDerivOp φ`.
-/
theorem derivWithin_navierGreenOp {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    EqOn (derivWithin (navierGreenOp φ) (Icc 0 1)) (navierGreenDerivOp φ) (Icc 0 1) := fun x hx ↦ by
  rw [derivWithin_congr (navierGreenOp_eqOn_unitDirichletOp hφ)
    (navierGreenOp_eqOn_unitDirichletOp hφ hx)]
  exact (navierGreenDerivOp_eqOn_unitDirichletOp_deriv hφ hx).symm

/-- Arbitrary-order regularity lift for `ODE.navierGreenDerivOp`: `C^n → C^(n + 3)` on `[0, 1]`. -/
theorem contDiffOn_navierGreenDerivOp (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ (Icc 0 1)) :
    ContDiffOn ℝ (n + 3 : ℕ) (navierGreenDerivOp φ) (Icc 0 1) :=
  ((contDiffOn_unitDirichletOp (n + 2) (contDiffOn_unitDirichletOp n hφ)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one) (by norm_cast)).congr
    (navierGreenDerivOp_eqOn_unitDirichletOp_deriv hφ.continuousOn)

/-- Vanishing of `u''(0)` for `ODE.navierGreenOp φ`. -/
theorem iteratedDerivWithin_two_navierGreenOp_zero {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    iteratedDerivWithin 2 (navierGreenOp φ) (Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_congr (navierGreenOp_eqOn_unitDirichletOp hφ)
    (left_mem_Icc.mpr (zero_le_one (α := ℝ)))]
  exact (iterated_unitDirichletOp_props hφ).2.2.2.1
/-- Vanishing of `u''(1)` for `ODE.navierGreenOp φ`. -/
theorem iteratedDerivWithin_two_navierGreenOp_one {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    iteratedDerivWithin 2 (navierGreenOp φ) (Icc 0 1) 1 = 0 := by
  rw [iteratedDerivWithin_congr (navierGreenOp_eqOn_unitDirichletOp hφ)
    (right_mem_Icc.mpr (zero_le_one (α := ℝ)))]
  exact (iterated_unitDirichletOp_props hφ).2.2.2.2.1
/-- Exact fourth derivative within `[0, 1]` of `ODE.navierGreenOp φ` equals `φ` on `[0, 1]`. -/
theorem iteratedDerivWithin_four_navierGreenOp {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) : iteratedDerivWithin 4 (navierGreenOp φ) (Icc 0 1) x = φ x := by
  rw [iteratedDerivWithin_congr (navierGreenOp_eqOn_unitDirichletOp hφ) hx]
  exact (iterated_unitDirichletOp_props hφ).2.2.2.2.2 hx
/-- Exact interior fourth derivative `iteratedDeriv 4 (ODE.navierGreenOp φ) x = φ x` on `(0, 1)`.
-/
theorem iteratedDeriv_four_navierGreenOp {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Ioo 0 1) : iteratedDeriv 4 (navierGreenOp φ) x = φ x := by
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    ((contDiffOn_four_navierGreenOp hφ).contDiffAt (Icc_mem_nhds hx.1 hx.2))
    (Ioo_subset_Icc_self hx)]
  exact iteratedDerivWithin_four_navierGreenOp hφ (Ioo_subset_Icc_self hx)

/-- Classical solution predicate for the fourth-order Navier BVP on `[0, 1]`. -/
def IsNavierBVPSol (φ u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
    iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧ iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
    EqOn (iteratedDerivWithin 4 u (Icc 0 1)) φ (Icc 0 1)
/-- Definitional formula for `ODE.IsNavierBVPSol`. -/
theorem isNavierBVPSol_def (φ u : ℝ → ℝ) : IsNavierBVPSol φ u =
    (ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
      iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧ iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
      EqOn (iteratedDerivWithin 4 u (Icc 0 1)) φ (Icc 0 1)) := rfl
@[simp, grind =] theorem isNavierBVPSol_iff (φ u : ℝ → ℝ) : IsNavierBVPSol φ u ↔
    ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
      iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧ iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
      EqOn (iteratedDerivWithin 4 u (Icc 0 1)) φ (Icc 0 1) := Iff.rfl
/-- `ODE.navierGreenOp φ` solves the fourth-order Navier BVP for every continuous `φ` on `[0, 1]`.
-/
theorem isNavierBVPSol_navierGreenOp {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    IsNavierBVPSol φ (navierGreenOp φ) :=
  ⟨contDiffOn_four_navierGreenOp hφ, navierGreenOp_zero_left φ, navierGreenOp_one_left φ,
    iteratedDerivWithin_two_navierGreenOp_zero hφ, iteratedDerivWithin_two_navierGreenOp_one hφ,
    fun _ hx ↦ iteratedDerivWithin_four_navierGreenOp hφ hx⟩

/-- Complete existence and uniqueness characterization for `ODE.IsNavierBVPSol` on `[0, 1]`. -/
theorem isNavierBVPSol_iff_eqOn_navierGreenOp {φ u : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    IsNavierBVPSol φ u ↔ EqOn u (navierGreenOp φ) (Icc 0 1) := by
  constructor
  · rintro ⟨hu_cd, hu0, hu1, hu20, hu21, hu4⟩ x hx
    rw [eqOn_navierGreenOp_of_contDiffOn hu_cd hu0 hu1 hu20 hu21 hx, navierGreenOp_congr_Icc hu4 x]
  · intro hEq; have hg := isNavierBVPSol_navierGreenOp hφ
    refine ⟨hg.1.congr hEq, hEq (left_mem_Icc.mpr (zero_le_one (α := ℝ))) ▸ hg.2.1,
      hEq (right_mem_Icc.mpr (zero_le_one (α := ℝ))) ▸ hg.2.2.1, ?_, ?_, fun x hx ↦ ?_⟩
    · rw [iteratedDerivWithin_congr hEq (left_mem_Icc.mpr (zero_le_one (α := ℝ)))]; exact hg.2.2.2.1
    · rw [iteratedDerivWithin_congr hEq (right_mem_Icc.mpr (zero_le_one (α := ℝ)))]
      exact hg.2.2.2.2.1
    · rw [iteratedDerivWithin_congr hEq hx]; exact hg.2.2.2.2.2 hx

/-- Equivalence between `ODE.IsNavierBVPSol φ u` and the interior ordinary-derivative equation
`∀ x ∈ Ioo 0 1, iteratedDeriv 4 u x = φ x` for continuous `φ` on `[0, 1]`. -/
theorem isNavierBVPSol_iff_iteratedDeriv {φ u : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    IsNavierBVPSol φ u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
        iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧ iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
        ∀ x ∈ Ioo 0 1, iteratedDeriv 4 u x = φ x := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  refine ⟨fun ⟨hu_cd, hu0, hu1, hu20, hu21, hu4⟩ ↦ ⟨hu_cd, hu0, hu1, hu20, hu21, fun x hx ↦ ?_⟩,
    fun ⟨hu_cd, hu0, hu1, hu20, hu21, hu4⟩ ↦ ⟨hu_cd, hu0, hu1, hu20, hu21, ?_⟩⟩
  · rw [← iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd.contDiffAt (Icc_mem_nhds hx.1 hx.2))
      (Ioo_subset_Icc_self hx)]; exact hu4 (Ioo_subset_Icc_self hx)
  · have hIoo : EqOn (iteratedDerivWithin 4 u (Icc 0 1)) φ (Ioo 0 1) := fun x hx ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd.contDiffAt (Icc_mem_nhds hx.1 hx.2))
        (Ioo_subset_Icc_self hx)]; exact hu4 x hx
    exact hIoo.of_subset_closure (hu_cd.continuousOn_iteratedDerivWithin le_rfl hud) hφ
      Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])

end NavierOperators

/-! ### 4. Piecewise-$C^2$ Composite Trapezoidal Quadrature Error Estimates -/

section QuadratureBounds

/-- **Piecewise-$C^2$ composite trapezoidal error bound**: splitting at grid node `tᵢ` across
`C²` pieces `fL` on `[a, tᵢ]` and `fR` on `[tᵢ, b]` with second-derivative bound `M`. -/
theorem abs_integral_sub_compositeTrapezoidal_le_of_split
    {f fL fL' fL'' fR fR' fR'' : ℝ → ℝ} {a b M : ℝ} {N i : ℕ}
    (hab : a ≤ b) (hN : 0 < N) (hi : i ≤ N)
    (hEqL : EqOn f fL (Icc a (intervalIntegral.trapezoidalNode a b N i)))
    (hfL : ∀ s ∈ Icc a (intervalIntegral.trapezoidalNode a b N i), HasDerivAt fL (fL' s) s)
    (hfL' : ∀ s ∈ Icc a (intervalIntegral.trapezoidalNode a b N i), HasDerivAt fL' (fL'' s) s)
    (hfL'' : IntervalIntegrable fL'' volume a (intervalIntegral.trapezoidalNode a b N i))
    (hML : ∀ s ∈ Icc a (intervalIntegral.trapezoidalNode a b N i), |fL'' s| ≤ M)
    (hEqR : EqOn f fR (Icc (intervalIntegral.trapezoidalNode a b N i) b))
    (hfR : ∀ s ∈ Icc (intervalIntegral.trapezoidalNode a b N i) b, HasDerivAt fR (fR' s) s)
    (hfR' : ∀ s ∈ Icc (intervalIntegral.trapezoidalNode a b N i) b, HasDerivAt fR' (fR'' s) s)
    (hfR'' : IntervalIntegrable fR'' volume (intervalIntegral.trapezoidalNode a b N i) b)
    (hMR : ∀ s ∈ Icc (intervalIntegral.trapezoidalNode a b N i) b, |fR'' s| ≤ M) :
    |(∫ s in a..b, f s) - intervalIntegral.compositeTrapezoidal f a b N| ≤
      M * (b - a) ^ 3 / (12 * (N : ℝ) ^ 2) := by
  have hn0 := hN.ne'; let t := intervalIntegral.trapezoidalNode a b N
  have hpanel : ∀ k < N, IntervalIntegrable f volume (t k) (t (k + 1)) ∧
      |(∫ s in t k..t (k + 1), f s) - intervalIntegral.trapezoidalRule f (t k) (t (k + 1))| ≤
        M * intervalIntegral.trapezoidalStep a b N ^ 3 / 12 := fun k hk ↦ by
    have hle := intervalIntegral.trapezoidalNode_mono hab N (Nat.le_succ k)
    have ht0 := intervalIntegral.trapezoidalNode_mem_Icc hab hn0 hk.le
    have ht1 := intervalIntegral.trapezoidalNode_mem_Icc hab hn0 hk
    have hsub_piece : ∀ {u v : ℝ} {g g' g'' : ℝ → ℝ}, u ≤ v → Icc (t k) (t (k + 1)) ⊆ Icc u v →
        EqOn f g (Icc u v) → (∀ s ∈ Icc u v, HasDerivAt g (g' s) s) →
        (∀ s ∈ Icc u v, HasDerivAt g' (g'' s) s) → IntervalIntegrable g'' volume u v →
        (∀ s ∈ Icc u v, |g'' s| ≤ M) → IntervalIntegrable f volume (t k) (t (k + 1)) ∧
        |(∫ s in t k..t (k + 1), f s) - intervalIntegral.trapezoidalRule f (t k) (t (k + 1))| ≤
          M * intervalIntegral.trapezoidalStep a b N ^ 3 / 12 := by
      intro u v g g' g'' huv hsub hEq hg hg' hg'' hM
      have hg_cont : ContinuousOn g (Icc u v) :=
        fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt
      have hint_f := ((hg_cont.mono hsub).congr fun s hs ↦ hEq (hsub hs)).intervalIntegrable_of_Icc
        (μ := volume) hle
      have hint_eq := intervalIntegral.integral_congr (a := t k) (b := t (k + 1)) (μ := volume)
        fun s hs ↦ hEq (hsub (uIcc_of_le hle ▸ hs))
      have htrap_eq : intervalIntegral.trapezoidalRule f (t k) (t (k + 1)) =
          intervalIntegral.trapezoidalRule g (t k) (t (k + 1)) := by
        simp only [intervalIntegral.trapezoidalRule_def,
          hEq (hsub (left_mem_Icc.mpr hle)), hEq (hsub (right_mem_Icc.mpr hle)) ]
      refine ⟨hint_f, ?_⟩
      rw [hint_eq, htrap_eq, ← intervalIntegral.trapezoidalNode_succ_sub a b N k]
      exact intervalIntegral.abs_integral_sub_trapezoidalRule_le hle (fun s hs ↦ hg s (hsub hs))
        (fun s hs ↦ hg' s (hsub hs))
        (hg''.mono_set (by rw [uIcc_of_le hle, uIcc_of_le huv]; exact hsub))
        (fun s hs ↦ hM s (hsub hs))
    rcases lt_or_ge k i with hki | hik
    · exact hsub_piece (intervalIntegral.trapezoidalNode_mem_Icc hab hn0 hi).1
        (Icc_subset_Icc ht0.1 (intervalIntegral.trapezoidalNode_mono hab N hki))
        hEqL hfL hfL' hfL'' hML
    · exact hsub_piece (intervalIntegral.trapezoidalNode_mem_Icc hab hn0 hi).2
        (Icc_subset_Icc (intervalIntegral.trapezoidalNode_mono hab N hik) ht1.2)
        hEqR hfR hfR' hfR'' hMR
  have hsplit : ∫ s in a..b, f s = ∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), f s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ (hpanel k hk).1
    dsimp only [t] at h
    rwa [intervalIntegral.trapezoidalNode_zero,
      intervalIntegral.trapezoidalNode_self a b hn0, eq_comm] at h
  rw [hsplit, intervalIntegral.compositeTrapezoidal_def, ← Finset.sum_sub_distrib]
  have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc |∑ k ∈ Finset.range N, ((∫ s in t k..t (k + 1), f s) -
          intervalIntegral.trapezoidalRule f (t k) (t (k + 1)))|
      ≤ ∑ k ∈ Finset.range N, |(∫ s in t k..t (k + 1), f s) -
          intervalIntegral.trapezoidalRule f (t k) (t (k + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (M * intervalIntegral.trapezoidalStep a b N ^ 3 / 12) :=
        Finset.sum_le_sum fun k hk ↦ (hpanel k (Finset.mem_range.mp hk)).2
    _ = M * (b - a) ^ 3 / (12 * (N : ℝ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          intervalIntegral.trapezoidalStep_def]
        field_simp

private lemma hasDerivAt_paste_Icc {g g' p₀ p₀' p₁ p₁' : ℝ → ℝ}
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc 0 1) s)
    (hp₀ : ∀ s, HasDerivAt p₀ (p₀' s) s) (hp₁ : ∀ s, HasDerivAt p₁ (p₁' s) s)
    (h0 : p₀ 0 = g 0) (h0' : p₀' 0 = g' 0) (h1 : p₁ 1 = g 1) (h1' : p₁' 1 = g' 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ if t < 0 then p₀ t else if t ≤ 1 then g t else p₁ t) (g' s) s := by
  let G : ℝ → ℝ := fun t ↦ if t < 0 then p₀ t else if t ≤ 1 then g t else p₁ t
  have hM : EqOn G g (Icc 0 1) := fun t ht ↦ by
    simp only [G, ite_eq_right (not_lt.mpr ht.1), ite_eq_left ht.2]
  have hL : EqOn G p₀ (Iic 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp only [G, lt_self_iff_false, ↓reduceIte, zero_le_one, h0]
    · simp only [G, ite_eq_left hlt]
  have hR : EqOn G p₁ (Ici 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp only [G, show ¬(1 : ℝ) < 0 by norm_num, ↓reduceIte, le_refl, h1]
    · simp only [G, show ¬t < 0 by linarith, ↓reduceIte, ite_eq_right (not_le.mpr hlt)]
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · have hIic1 : (Iic (0 : ℝ) ∪ Icc 0 1) = Iic 1 := by
      ext t; simp only [mem_union, mem_Iic, mem_Icc]
      exact ⟨by rintro (h | ⟨_, h⟩) <;> linarith,
        fun h ↦ by rcases le_total t 0 with h0 | h0; exacts [Or.inl h0, Or.inr ⟨h0, h⟩]⟩
    have hU := (h0' ▸ (hp₀ 0).hasDerivWithinAt.congr_of_mem hL self_mem_Iic).union
      ((hg 0 (left_mem_Icc.mpr (zero_le_one (α := ℝ)))).congr_of_mem hM
        (left_mem_Icc.mpr (zero_le_one (α := ℝ))))
    rw [hIic1] at hU; exact hU.hasDerivAt (Iic_mem_nhds zero_lt_one)
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · have hIci0 : (Icc (0 : ℝ) 1 ∪ Ici 1) = Ici 0 := by
        ext t; simp only [mem_union, mem_Icc, mem_Ici]
        exact ⟨by rintro (⟨h, _⟩ | h) <;> linarith,
          fun h ↦ by rcases le_total t 1 with h1 | h1; exacts [Or.inl ⟨h, h1⟩, Or.inr h1]⟩
      have hU := ((hg 1 (right_mem_Icc.mpr (zero_le_one (α := ℝ)))).congr_of_mem hM
        (right_mem_Icc.mpr (zero_le_one (α := ℝ)))).union
        (h1' ▸ (hp₁ 1).hasDerivWithinAt.congr_of_mem hR self_mem_Ici)
      rw [hIci0] at hU; exact hU.hasDerivAt (Ici_mem_nhds zero_lt_one)
    · exact ((hg s hs).congr_of_mem hM hs).hasDerivAt (Icc_mem_nhds hs0 hs1)

private lemma exists_c2_extend_Icc_zero_one {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) :
    ∃ φe φe' φe'' : ℝ → ℝ, EqOn φe φ (Icc 0 1) ∧ EqOn φe' (derivWithin φ (Icc 0 1)) (Icc 0 1) ∧
      EqOn φe'' (iteratedDerivWithin 2 φ (Icc 0 1)) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φe (φe' s) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φe' (φe'' s) s) ∧ ContinuousOn φe'' (Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  let d₁ := derivWithin φ (Icc 0 1); let d₂ := iteratedDerivWithin 2 φ (Icc 0 1)
  let p₀ : ℝ → ℝ := fun t ↦ φ 0 + d₁ 0 * t + d₂ 0 / 2 * t ^ 2
  let p₀' : ℝ → ℝ := fun t ↦ d₁ 0 + d₂ 0 * t
  let p₁ : ℝ → ℝ := fun t ↦ φ 1 + d₁ 1 * (t - 1) + d₂ 1 / 2 * (t - 1) ^ 2
  let p₁' : ℝ → ℝ := fun t ↦ d₁ 1 + d₂ 1 * (t - 1)
  let φe : ℝ → ℝ := fun t ↦ if t < 0 then p₀ t else if t ≤ 1 then φ t else p₁ t
  let φe' : ℝ → ℝ := fun t ↦ if t < 0 then p₀' t else if t ≤ 1 then d₁ t else p₁' t
  let φe'' : ℝ → ℝ := fun t ↦ if t < 0 then d₂ 0 else if t ≤ 1 then d₂ t else d₂ 1
  have he0 : EqOn φe φ (Icc 0 1) := fun s hs ↦ by
    simp only [φe, ite_eq_right (not_lt.mpr hs.1), ite_eq_left hs.2]
  have he1 : EqOn φe' d₁ (Icc 0 1) := fun s hs ↦ by
    simp only [φe', ite_eq_right (not_lt.mpr hs.1), ite_eq_left hs.2]
  have he2 : EqOn φe'' d₂ (Icc 0 1) := fun s hs ↦ by
    simp only [φe'', ite_eq_right (not_lt.mpr hs.1), ite_eq_left hs.2]
  refine ⟨φe, φe', φe'', he0, he1, he2, fun s hs ↦ ?_, fun s hs ↦ ?_,
    (hφ.continuousOn_iteratedDerivWithin le_rfl hud).congr he2⟩
  · rw [he1 hs]
    exact hasDerivAt_paste_Icc (p₀ := p₀) (p₀' := p₀') (p₁ := p₁) (p₁' := p₁')
      (fun t ht ↦ (hφ.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
      (fun t ↦ hasDerivAt_poly4 (φ 0) (d₁ 0) (d₂ 0 / 2) 0 0 t
        (fun u ↦ by dsimp only [p₀]; ring) (by dsimp only [p₀']; ring))
      (fun t ↦ hasDerivAt_poly4 (φ 1 - d₁ 1 + d₂ 1 / 2) (d₁ 1 - d₂ 1) (d₂ 1 / 2) 0 0 t
        (fun u ↦ by dsimp only [p₁]; ring) (by dsimp only [p₁']; ring))
      (by simp [p₀]) (by dsimp only [p₀', d₁]; ring) (by simp [p₁])
      (by dsimp only [p₁', d₁]; ring) hs
  · rw [he2 hs]
    exact hasDerivAt_paste_Icc (p₀ := p₀') (p₀' := fun _ ↦ d₂ 0) (p₁ := p₁') (p₁' := fun _ ↦ d₂ 1)
      (fun t ht ↦ by
        have hd2 : derivWithin d₁ (Icc 0 1) t = d₂ t := by
          dsimp only [d₁, d₂]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
        rw [← hd2]
        exact ((hφ.derivWithin hud (by norm_num)).differentiableOn
          one_ne_zero t ht).hasDerivWithinAt)
      (fun t ↦ hasDerivAt_poly4 (d₁ 0) (d₂ 0) 0 0 0 t (fun u ↦ by dsimp only [p₀']; ring) (by ring))
      (fun t ↦ hasDerivAt_poly4 (d₁ 1 - d₂ 1) (d₂ 1) 0 0 0 t
        (fun u ↦ by dsimp only [p₁']; ring) (by ring))
      (by dsimp only [p₀', d₁]; ring) rfl (by dsimp only [p₁', d₁]; ring) rfl hs

private lemma abs_integral_sub_compositeTrapezoidal_kernel_le
    {K p₀ p₁ p₂ q₀ q₁ q₂ : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {A₀ A₁ A₂ M₀ M₁ M₂ : ℝ} {N i : ℕ}
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (hN : 0 < N) (hi : i ≤ N)
    (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂)
    (hp : ∀ x s, HasDerivAt (p₀ x) (p₁ x s) s ∧ HasDerivAt (p₁ x) (p₂ x s) s)
    (hq : ∀ x s, HasDerivAt (q₀ x) (q₁ x s) s ∧ HasDerivAt (q₁ x) (q₂ x s) s)
    (hp_cont : ∀ x, Continuous (p₂ x)) (hq_cont : ∀ x, Continuous (q₂ x))
    (hKL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, s ≤ x →
      K x s = p₀ x s ∧ |p₀ x s| ≤ A₀ ∧ |p₁ x s| ≤ A₁ ∧ |p₂ x s| ≤ A₂)
    (hKR : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, x ≤ s →
      K x s = q₀ x s ∧ |q₀ x s| ≤ A₀ ∧ |q₁ x s| ≤ A₁ ∧ |q₂ x s| ≤ A₂) :
    |(∫ s in (0 : ℝ)..1, K (intervalIntegral.trapezoidalNode 0 1 N i) s * φ s) -
        intervalIntegral.compositeTrapezoidal
          (fun s ↦ K (intervalIntegral.trapezoidalNode 0 1 N i) s * φ s) 0 1 N| ≤
      (A₂ * M₀ + 2 * A₁ * M₁ + A₀ * M₂) / (12 * (N : ℝ) ^ 2) := by
  obtain ⟨φe, φe', φe'', he0, he1, he2, hde, hde', hce''⟩ := exists_c2_extend_Icc_zero_one hφ
  let x : ℝ := intervalIntegral.trapezoidalNode 0 1 N i
  have hx := intervalIntegral.trapezoidalNode_mem_Icc (zero_le_one (α := ℝ)) hN.ne' hi
  have hsubL : Icc (0 : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  have hsubR : Icc x (1 : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc_left hx.1
  have hprod_le : ∀ {k₀ k₁ k₂ s : ℝ}, |k₀| ≤ A₀ → |k₁| ≤ A₁ → |k₂| ≤ A₂ → s ∈ Icc (0 : ℝ) 1 →
      |k₂ * φe s + 2 * k₁ * φe' s + k₀ * φe'' s| ≤ A₂ * M₀ + 2 * A₁ * M₁ + A₀ * M₂ := by
    intro k₀ k₁ k₂ s hk₀ hk₁ hk₂ hs
    have ha : |k₂ * φe s| ≤ A₂ * M₀ := by
      rw [abs_mul, he0 hs]; exact mul_le_mul hk₂ (hM₀ s hs) (abs_nonneg _) hA₂
    have hb : |2 * k₁ * φe' s| ≤ 2 * A₁ * M₁ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he1 hs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hk₁ (by norm_num)) (hM₁ s hs)
        (abs_nonneg _) (by positivity)
    have hc : |k₀ * φe'' s| ≤ A₀ * M₂ := by
      rw [abs_mul, he2 hs]; exact mul_le_mul hk₀ (hM₂ s hs) (abs_nonneg _) hA₀
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)
  have hf_cont : ∀ {g g' : ℝ → ℝ}, (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s) →
      ContinuousOn g (Icc 0 1) := fun hg s hs ↦ (hg s hs).continuousAt.continuousWithinAt
  have hside_int : ∀ {u v : ℝ} {k₀ k₁ k₂ : ℝ → ℝ}, u ≤ v → Icc u v ⊆ Icc 0 1 →
      (∀ s, HasDerivAt k₀ (k₁ s) s ∧ HasDerivAt k₁ (k₂ s) s) → Continuous k₂ →
      IntervalIntegrable (fun s ↦ k₂ s * φe s + 2 * k₁ s * φe' s + k₀ s * φe'' s) volume u v :=
    fun huv hsub hk hkc ↦
      ((((((hkc.continuousOn.mono hsub).mul ((hf_cont hde).mono hsub)).add
        (((continuous_const.mul (continuous_iff_continuousAt.mpr fun s ↦
          (hk s).2.continuousAt)).continuousOn.mono hsub).mul ((hf_cont hde').mono hsub))).add
        (((continuous_iff_continuousAt.mpr fun s ↦ (hk s).1.continuousAt).continuousOn.mono
          hsub).mul (hce''.mono hsub))).intervalIntegrable_of_Icc huv))
  have hmain := abs_integral_sub_compositeTrapezoidal_le_of_split (f := fun s ↦ K x s * φ s)
    (fL := fun s ↦ p₀ x s * φe s) (fL' := fun s ↦ p₁ x s * φe s + p₀ x s * φe' s)
    (fL'' := fun s ↦ p₂ x s * φe s + 2 * p₁ x s * φe' s + p₀ x s * φe'' s)
    (fR := fun s ↦ q₀ x s * φe s) (fR' := fun s ↦ q₁ x s * φe s + q₀ x s * φe' s)
    (fR'' := fun s ↦ q₂ x s * φe s + 2 * q₁ x s * φe' s + q₀ x s * φe'' s)
    (a := 0) (b := 1) (M := A₂ * M₀ + 2 * A₁ * M₁ + A₀ * M₂) (zero_le_one (α := ℝ)) hN hi
    (fun s hs ↦ by dsimp only; rw [(hKL x hx s (hsubL hs) hs.2).1, he0 (hsubL hs)])
    (fun s hs ↦ (hp x s).1.mul (hde s (hsubL hs)))
    (fun s hs ↦ by
      convert ((hp x s).2.mul (hde s (hsubL hs))).add ((hp x s).1.mul (hde' s (hsubL hs)))
        using 1; ring)
    (hside_int hx.1 hsubL (hp x) (hp_cont x))
    (fun s hs ↦ by
      obtain ⟨_, b0, b1, b2⟩ := hKL x hx s (hsubL hs) hs.2; exact hprod_le b0 b1 b2 (hsubL hs))
    (fun s hs ↦ by dsimp only; rw [(hKR x hx s (hsubR hs) hs.1).1, he0 (hsubR hs)])
    (fun s hs ↦ (hq x s).1.mul (hde s (hsubR hs)))
    (fun s hs ↦ by
      convert ((hq x s).2.mul (hde s (hsubR hs))).add ((hq x s).1.mul (hde' s (hsubR hs)))
        using 1; ring)
    (hside_int hx.2 hsubR (hq x) (hq_cont x))
    (fun s hs ↦ by
      obtain ⟨_, b0, b1, b2⟩ := hKR x hx s (hsubR hs) hs.1; exact hprod_le b0 b1 b2 (hsubR hs))
  simpa only [sub_zero, one_pow, mul_one] using hmain

/-- Explicit-constant composite trapezoidal quadrature error bound for `ODE.navierGreenOp φ`. -/
theorem abs_integral_sub_compositeTrapezoidal_navierGreen0_le_of_bounds
    {φ : ℝ → ℝ} {M₀ M₁ M₂ : ℝ} {N i : ℕ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (hN : 0 < N) (hi : i ≤ N)
    (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂) :
    |navierGreenOp φ (intervalIntegral.trapezoidalNode 0 1 N i) -
        intervalIntegral.compositeTrapezoidal
          (fun s ↦ navierGreen0 (intervalIntegral.trapezoidalNode 0 1 N i) s * φ s) 0 1 N| ≤
      (M₀ / 4 + M₁ + M₂ / 24) / (12 * (N : ℝ) ^ 2) := by
  have h := abs_integral_sub_compositeTrapezoidal_kernel_le (K := navierGreen0)
    (p₀ := g0L) (p₁ := g0L') (p₂ := g0L'') (q₀ := g0R) (q₁ := g0R') (q₂ := g0R'')
    (A₀ := 1 / 24) (A₁ := 1 / 2) (A₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    hφ hN hi hM₀ hM₁ hM₂ (fun x s ↦ ⟨(g0L_deriv x s).1, (g0L_deriv x s).2.1⟩)
    (fun x s ↦ ⟨(g0R_deriv x s).1, (g0R_deriv x s).2.1⟩)
    (fun _ ↦ continuous_const.mul continuous_id)
    (fun _ ↦ continuous_const.mul (continuous_id.sub continuous_const))
    (fun x hx s hs hle ↦ by
      have h0 := navierGreen0_le_inv24 hx hs; have hnn := navierGreen0_nonneg hx hs
      rw [navierGreen0_of_le hle] at h0 hnn
      refine ⟨navierGreen0_of_le hle, by dsimp only [g0L]; rwa [abs_of_nonneg hnn], ?_, ?_⟩
      · dsimp only [g0L']; rw [abs_le]
        have h1 : -1 ≤ x ^ 2 - 2 * x + 3 * s ^ 2 := by nlinarith [sq_nonneg (x - 1), sq_nonneg s]
        have h2 : x ^ 2 - 2 * x + 3 * s ^ 2 ≤ 2 := by nlinarith [hx.1, hx.2, hs.1, hle]
        constructor <;> nlinarith [hx.1, hx.2]
      · dsimp only [g0L'']; rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonneg hs.1]
        nlinarith [sq_nonneg (x - 1 / 2), hs.1, hx.2, hle])
    (fun x hx s hs hge ↦ by
      have h0 := navierGreen0_le_inv24 hx hs; have hnn := navierGreen0_nonneg hx hs
      rw [navierGreen0_of_ge hge] at h0 hnn
      refine ⟨navierGreen0_of_ge hge, by dsimp only [g0R]; rwa [abs_of_nonneg hnn], ?_, ?_⟩
      · dsimp only [g0R']; rw [abs_le]
        have h1 : -1 ≤ 3 * s ^ 2 - 6 * s + 2 + x ^ 2 := by
          nlinarith [sq_nonneg (s - 1), sq_nonneg x]
        have h2 : 3 * s ^ 2 - 6 * s + 2 + x ^ 2 ≤ 3 := by
          nlinarith [sq_nonneg (s - 1), hs.1, hs.2, hx.1, hx.2]
        constructor <;> nlinarith [hx.1, hx.2]
      · dsimp only [g0R'']; rw [abs_mul, abs_of_nonneg hx.1, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        nlinarith [sq_nonneg (s - 1 / 2), hx.1, hs.2, hge])
  rw [navierGreenOp_apply]; exact h.trans_eq (by ring)

/-- Explicit-constant composite trapezoidal quadrature error bound for `ODE.navierGreenDerivOp φ`.
-/
theorem abs_integral_sub_compositeTrapezoidal_navierGreen1_le_of_bounds
    {φ : ℝ → ℝ} {M₀ M₁ M₂ : ℝ} {N i : ℕ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (hN : 0 < N) (hi : i ≤ N)
    (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂) :
    |navierGreenDerivOp φ (intervalIntegral.trapezoidalNode 0 1 N i) -
        intervalIntegral.compositeTrapezoidal
          (fun s ↦ navierGreen1 (intervalIntegral.trapezoidalNode 0 1 N i) s * φ s) 0 1 N| ≤
      (M₀ + 5 / 3 * M₁ + M₂ / 12) / (12 * (N : ℝ) ^ 2) := by
  have h := abs_integral_sub_compositeTrapezoidal_kernel_le (K := navierGreen1)
    (p₀ := g1L) (p₁ := g1L') (p₂ := fun _ s ↦ s) (q₀ := g1R) (q₁ := g1R') (q₂ := fun _ s ↦ s - 1)
    (A₀ := 1 / 12) (A₁ := 5 / 6) (A₂ := 1) (by norm_num) (by norm_num) (zero_le_one (α := ℝ))
    hφ hN hi hM₀ hM₁ hM₂ g1L_deriv g1R_deriv
    (fun _ ↦ continuous_id) (fun _ ↦ continuous_id.sub continuous_const)
    (fun x hx s hs hle ↦ by
      have h0 := abs_navierGreen1_le_inv12 hx hs; rw [navierGreen1_of_le hle] at h0
      refine ⟨navierGreen1_of_le hle, h0, ?_, abs_le.mpr ⟨by linarith [hs.1], hs.2⟩⟩
      dsimp only [g1L']; rw [abs_le]
      have h1 : -1 ≤ 3 * x ^ 2 - 6 * x + 2 + 3 * s ^ 2 := by
        nlinarith [sq_nonneg (x - 1), sq_nonneg s]
      have h2 : 3 * x ^ 2 - 6 * x + 2 + 3 * s ^ 2 ≤ 5 := by
        nlinarith [sq_nonneg (x - 1), hx.1, hx.2, hs.1, hs.2]
      constructor <;> linarith)
    (fun x hx s hs hge ↦ by
      have h0 := abs_navierGreen1_le_inv12 hx hs; rw [navierGreen1_of_ge hge] at h0
      refine ⟨navierGreen1_of_ge hge, h0, ?_, abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
      dsimp only [g1R']; rw [abs_le]
      have h1 : -1 ≤ 3 * s ^ 2 - 6 * s + 2 + 3 * x ^ 2 := by
        nlinarith [sq_nonneg (s - 1), sq_nonneg x]
      have h2 : 3 * s ^ 2 - 6 * s + 2 + 3 * x ^ 2 ≤ 5 := by
        nlinarith [sq_nonneg (s - 1), hs.1, hs.2, hx.1, hx.2]
      constructor <;> linarith)
  rw [navierGreenDerivOp_apply]; exact h.trans_eq (by ring)

private lemma exists_c2_bounds_on_Icc {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) :
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ (∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr (zero_le_one (α := ℝ))⟩
  obtain ⟨s₀, _, hM₀⟩ := isCompact_Icc.exists_isMaxOn hne hφ.continuousOn.abs
  obtain ⟨s₁, _, hM₁⟩ := isCompact_Icc.exists_isMaxOn hne
    (hφ.continuousOn_derivWithin hud (by norm_num)).abs
  obtain ⟨s₂, _, hM₂⟩ := isCompact_Icc.exists_isMaxOn hne
    (hφ.continuousOn_iteratedDerivWithin le_rfl hud).abs
  exact ⟨|φ s₀|, |derivWithin φ (Icc 0 1) s₁|, |iteratedDerivWithin 2 φ (Icc 0 1) s₂|,
    abs_nonneg _, abs_nonneg _, abs_nonneg _,
    fun _ hs ↦ hM₀ hs, fun _ hs ↦ hM₁ hs, fun _ hs ↦ hM₂ hs⟩

/-- Uniform $O(N^{-2})$ composite trapezoidal quadrature error bound for `ODE.navierGreenOp φ`. -/
theorem abs_integral_sub_compositeTrapezoidal_navierGreen0_le {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) : ∃ C ≥ 0, ∀ {N i : ℕ}, 0 < N → i ≤ N →
      |navierGreenOp φ (intervalIntegral.trapezoidalNode 0 1 N i) -
        intervalIntegral.compositeTrapezoidal
          (fun s ↦ navierGreen0 (intervalIntegral.trapezoidalNode 0 1 N i) s * φ s) 0 1 N| ≤
        C / (N : ℝ) ^ 2 := by
  obtain ⟨M₀, M₁, M₂, _, _, _, hm0, hm1, hm2⟩ := exists_c2_bounds_on_Icc hφ
  exact ⟨(M₀ / 4 + M₁ + M₂ / 24) / 12, by positivity, fun hN hi ↦
    (abs_integral_sub_compositeTrapezoidal_navierGreen0_le_of_bounds
      hφ hN hi hm0 hm1 hm2).trans_eq (by ring)⟩

/-- Uniform $O(N^{-2})$ composite trapezoidal quadrature error bound for `ODE.navierGreenDerivOp φ`.
-/
theorem abs_integral_sub_compositeTrapezoidal_navierGreen1_le {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) : ∃ C ≥ 0, ∀ {N i : ℕ}, 0 < N → i ≤ N →
      |navierGreenDerivOp φ (intervalIntegral.trapezoidalNode 0 1 N i) -
        intervalIntegral.compositeTrapezoidal
          (fun s ↦ navierGreen1 (intervalIntegral.trapezoidalNode 0 1 N i) s * φ s) 0 1 N| ≤
        C / (N : ℝ) ^ 2 := by
  obtain ⟨M₀, M₁, M₂, _, _, _, hm0, hm1, hm2⟩ := exists_c2_bounds_on_Icc hφ
  exact ⟨(M₀ + 5 / 3 * M₁ + M₂ / 12) / 12, by positivity, fun hN hi ↦
    (abs_integral_sub_compositeTrapezoidal_navierGreen1_le_of_bounds
      hφ hN hi hm0 hm1 hm2).trans_eq (by ring)⟩

end QuadratureBounds

/-! ### 5. Active and Boundary-Necessity Witnesses -/

section Witnesses

private lemma hasDerivAt_sin_pi_mul (t : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (Real.pi * x)) (Real.pi * Real.cos (Real.pi * t)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi t :=
    hasDerivAt_poly4 0 Real.pi 0 0 0 t (fun _ ↦ by ring) (by ring)
  simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (Real.pi * t)).comp t hlin

private lemma hasDerivAt_cos_pi_mul (t : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (Real.pi * x)) (-(Real.pi * Real.sin (Real.pi * t))) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi t :=
    hasDerivAt_poly4 0 Real.pi 0 0 0 t (fun _ ↦ by ring) (by ring)
  simpa only [Function.comp_def, mul_comm, mul_neg] using
    (Real.hasDerivAt_cos (Real.pi * t)).comp t hlin

/-- Active polynomial witness: `navierGreenOp 1 x = (x^4 - 2*x^3 + x) / 24` on `[0, 1]`. -/
theorem navierGreenOp_const_one {x : ℝ} (hx : x ∈ Icc 0 1) :
    navierGreenOp (fun _ ↦ 1) x = (x ^ 4 - 2 * x ^ 3 + x) / 24 := by
  simpa only [navierGreenOp_apply, mul_one] using integral_navierGreen0_eq hx

/-- Active sinusoidal witness: `navierGreenOp (sin (π ·)) x = sin (π x) / π⁴` on `[0, 1]`. -/
theorem navierGreenOp_sin_pi {x : ℝ} (hx : x ∈ Icc 0 1) :
    navierGreenOp (fun s ↦ Real.sin (Real.pi * s)) x = Real.sin (Real.pi * x) / Real.pi ^ 4 := by
  let u : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * t) / Real.pi ^ 4
  have hu_cd : ContDiff ℝ 4 u := by fun_prop
  have hpi := Real.pi_ne_zero
  have hu1 : ∀ t, deriv u t = Real.cos (Real.pi * t) / Real.pi ^ 3 := fun t ↦
    ((hasDerivAt_sin_pi_mul t).div_const (Real.pi ^ 4) |>.congr_deriv (by field_simp)).deriv
  have hu2 : ∀ t, iteratedDeriv 2 u t = -(Real.sin (Real.pi * t) / Real.pi ^ 2) := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hu1]
    exact ((hasDerivAt_cos_pi_mul t).div_const (Real.pi ^ 3) |>.congr_deriv (by field_simp)).deriv
  have hu3 : ∀ t, iteratedDeriv 3 u t = -(Real.cos (Real.pi * t) / Real.pi) := fun t ↦ by
    rw [iteratedDeriv_succ, funext hu2]
    exact (((hasDerivAt_sin_pi_mul t).div_const (Real.pi ^ 2)).neg |>.congr_deriv
      (by field_simp)).deriv
  have hu4 : ∀ t, iteratedDeriv 4 u t = Real.sin (Real.pi * t) := fun t ↦ by
    rw [iteratedDeriv_succ, funext hu3]
    exact (((hasDerivAt_cos_pi_mul t).div_const Real.pi).neg |>.congr_deriv (by field_simp)).deriv
  have hud := uniqueDiffOn_Icc zero_lt_one
  have h2_eq : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 u (Icc 0 1) t =
      -(Real.sin (Real.pi * t) / Real.pi ^ 2) := fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd.contDiffAt.of_le (by norm_num)) ht, hu2 t]
  have hsol : IsNavierBVPSol (fun s ↦ Real.sin (Real.pi * s)) u :=
    ⟨hu_cd.contDiffOn, by simp [u], by simp [u],
      by simp [h2_eq 0 (left_mem_Icc.mpr (zero_le_one (α := ℝ)))],
      by simp [h2_eq 1 (right_mem_Icc.mpr (zero_le_one (α := ℝ)))],
      fun t ht ↦ by rw [iteratedDerivWithin_eq_iteratedDeriv hud hu_cd.contDiffAt ht, hu4 t]⟩
  exact ((isNavierBVPSol_iff_eqOn_navierGreenOp (by fun_prop)).mp hsol hx).symm

/-- Negative boundary-condition witness: `u(x) = x * (1 - x)` satisfies `u ∈ C⁴([0, 1])`,
`u⁽⁴⁾ = 0` on `[0, 1]`, and `u(0) = u(1) = 0`, yet `u(1 / 2) ≠ 0` because
`u''(0) = u''(1) = -2 ≠ 0`. -/
theorem navierBVP_quad_boundary_necessity :
    let u : ℝ → ℝ := fun x ↦ x * (1 - x)
    ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
      EqOn (iteratedDerivWithin 4 u (Icc 0 1)) 0 (Icc 0 1) ∧
      iteratedDerivWithin 2 u (Icc 0 1) 0 = -2 ∧
      iteratedDerivWithin 2 u (Icc 0 1) 1 = -2 ∧
      u (1 / 2) ≠ navierGreenOp 0 (1 / 2) ∧ ¬ IsNavierBVPSol 0 u := by
  let u : ℝ → ℝ := fun x ↦ x * (1 - x)
  have hu_cd : ContDiff ℝ 4 u := by fun_prop
  have hu1 : ∀ t, deriv u t = 1 - 2 * t := fun t ↦
    (hasDerivAt_poly4 0 1 (-1) 0 0 t (fun _ ↦ by dsimp only [u]; ring) (by ring)).deriv
  have hu2 : ∀ t, iteratedDeriv 2 u t = -2 := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hu1]
    exact (hasDerivAt_poly4 1 (-2) 0 0 0 t (fun _ ↦ by ring) (by ring)).deriv
  have hu4 : ∀ t, iteratedDeriv 4 u t = 0 := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext hu2,
      show (deriv fun _ : ℝ ↦ (-2 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
      deriv_const]
  have hud := uniqueDiffOn_Icc zero_lt_one
  have h2_eq : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 u (Icc 0 1) t = -2 := fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd.contDiffAt.of_le (by norm_num)) ht, hu2 t]
  refine ⟨hu_cd.contDiffOn, by norm_num [u], by norm_num [u],
    fun t ht ↦ by rw [iteratedDerivWithin_eq_iteratedDeriv hud hu_cd.contDiffAt ht, hu4 t]; rfl,
    h2_eq 0 (left_mem_Icc.mpr (zero_le_one (α := ℝ))),
    h2_eq 1 (right_mem_Icc.mpr (zero_le_one (α := ℝ))), by norm_num [u], fun hsol ↦ ?_⟩
  have h20 := (isNavierBVPSol_iff 0 u).mp hsol |>.2.2.2.1
  linarith [h2_eq 0 (left_mem_Icc.mpr (zero_le_one (α := ℝ)))]

end Witnesses

end ODE
