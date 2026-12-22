/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Clamped-Beam Fourth-Order Green's Functions and Exact $L^1$ Bounds

Green's functions $G_0, G_1, G_2, G_3, G_3^*$ for the clamped-beam fourth-order boundary value
problem $u^{(4)} = \varphi$ on $[0, 1]$ with $u(0) = u(1) = u'(0) = u'(1) = 0$, together with
symmetry and reflection identities, boundary vanishing, joint continuity, interval integrability,
positivity, uniform pointwise bounds, and sharp $L^1$ estimates with attainment witnesses.

## Main declarations

* Kernels and branching API: `ODE.clampedBeamGreen0`, `ODE.clampedBeamGreen1`,
  `ODE.clampedBeamGreen2`, `ODE.clampedBeamGreen3`, `ODE.clampedBeamGreen3Star`,
  `ODE.clampedBeamGreen3_eq_star_of_ne`.
* Symmetries, reflections, and boundary evaluations: `ODE.clampedBeamGreen0_symm`,
  `ODE.clampedBeamGreen0_one_sub`, `ODE.clampedBeamGreen1_one_sub`,
  `ODE.clampedBeamGreen2_one_sub`, `ODE.clampedBeamGreen3_one_sub`,
  `ODE.clampedBeamGreen3Star_one_sub`, boundary vanishing lemmas.
* Continuity, integrability, positivity, and pointwise bounds:
  `ODE.continuous_clampedBeamGreen0`, `ODE.continuous_clampedBeamGreen1`,
  `ODE.continuous_clampedBeamGreen2`, `ODE.intervalIntegrable_clampedBeamGreen3`,
  `ODE.intervalIntegrable_clampedBeamGreen3Star`, `ODE.clampedBeamGreen0_nonneg`,
  `ODE.clampedBeamGreen0_pos`, `ODE.clampedBeamGreen0_le_inv192`,
  `ODE.abs_clampedBeamGreen1_le`, `ODE.abs_clampedBeamGreen2_le`,
  `ODE.abs_clampedBeamGreen3_le`, `ODE.abs_clampedBeamGreen3Star_le`.
* Exact $L^1$ bounds and sharpness witnesses: `ODE.integral_clampedBeamGreen0_eq`,
  `ODE.integral_abs_clampedBeamGreen0_le`, `ODE.integral_abs_clampedBeamGreen0_half`,
  `ODE.integral_abs_clampedBeamGreen1_le`, `ODE.integral_abs_clampedBeamGreen1_sharp`,
  `ODE.integral_abs_clampedBeamGreen2_le`, `ODE.integral_abs_clampedBeamGreen2_zero`,
  `ODE.integral_abs_clampedBeamGreen2_one`, `ODE.integral_abs_clampedBeamGreen3_le`,
  `ODE.integral_abs_clampedBeamGreen3_zero`, `ODE.integral_abs_clampedBeamGreen3_one`.

## References

* Dang Quang A, Nguyen Thanh Huong, Dang Quang Long, *Existence results and numerical solution
  of fully fourth order nonlinear functional differential equations*, arXiv:2208.05685 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace ODE

/-! ### 1. Clamped-Beam Green's Functions and Basic Identities -/

section GreenFunctions

/-- Fourth-order clamped-beam Green's function `G₀(t, s)` on `[0, 1]`. -/
noncomputable def clampedBeamGreen0 (t s : ℝ) : ℝ :=
  (1 / 6 : ℝ) * if s ≤ t then s ^ 2 * (1 - t) ^ 2 * (3 * t - s - 2 * t * s)
    else t ^ 2 * (1 - s) ^ 2 * (3 * s - t - 2 * t * s)

/-- Definitional formula for `ODE.clampedBeamGreen0`. -/
theorem clampedBeamGreen0_def (t s : ℝ) : clampedBeamGreen0 t s = (1 / 6 : ℝ) *
    if s ≤ t then s ^ 2 * (1 - t) ^ 2 * (3 * t - s - 2 * t * s)
    else t ^ 2 * (1 - s) ^ 2 * (3 * s - t - 2 * t * s) := rfl

/-- Evaluation of `ODE.clampedBeamGreen0 t s` for `s ≤ t`. -/
theorem clampedBeamGreen0_of_le {t s : ℝ} (h : s ≤ t) :
    clampedBeamGreen0 t s = (1 / 6 : ℝ) * (s ^ 2 * (1 - t) ^ 2 * (3 * t - s - 2 * t * s)) := by
  simp [clampedBeamGreen0, h]

/-- Evaluation of `ODE.clampedBeamGreen0 t s` for `t ≤ s`. -/
theorem clampedBeamGreen0_of_ge {t s : ℝ} (h : t ≤ s) :
    clampedBeamGreen0 t s = (1 / 6 : ℝ) * (t ^ 2 * (1 - s) ^ 2 * (3 * s - t - 2 * t * s)) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp [clampedBeamGreen0]
  · simp [clampedBeamGreen0, not_le.mpr hlt]

/-- First-derivative kernel `G₁(t, s) = ∂ₜ G₀(t, s)` on `[0, 1]`. -/
noncomputable def clampedBeamGreen1 (t s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * if s ≤ t then s ^ 2 * (1 - t) * (1 - 3 * t + 2 * t * s)
    else t * (1 - s) ^ 2 * (2 * s - t - 2 * t * s)

/-- Definitional formula for `ODE.clampedBeamGreen1`. -/
theorem clampedBeamGreen1_def (t s : ℝ) : clampedBeamGreen1 t s = (1 / 2 : ℝ) *
    if s ≤ t then s ^ 2 * (1 - t) * (1 - 3 * t + 2 * t * s)
    else t * (1 - s) ^ 2 * (2 * s - t - 2 * t * s) := rfl

/-- Evaluation of `ODE.clampedBeamGreen1 t s` for `s ≤ t`. -/
theorem clampedBeamGreen1_of_le {t s : ℝ} (h : s ≤ t) :
    clampedBeamGreen1 t s = (1 / 2 : ℝ) * (s ^ 2 * (1 - t) * (1 - 3 * t + 2 * t * s)) := by
  simp [clampedBeamGreen1, h]

/-- Evaluation of `ODE.clampedBeamGreen1 t s` for `t ≤ s`. -/
theorem clampedBeamGreen1_of_ge {t s : ℝ} (h : t ≤ s) :
    clampedBeamGreen1 t s = (1 / 2 : ℝ) * (t * (1 - s) ^ 2 * (2 * s - t - 2 * t * s)) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp only [clampedBeamGreen1, le_refl, ↓reduceIte]; ring
  · simp [clampedBeamGreen1, not_le.mpr hlt]

/-- Second-derivative kernel `G₂(t, s) = ∂ₜ² G₀(t, s)` on `[0, 1]`. -/
noncomputable def clampedBeamGreen2 (t s : ℝ) : ℝ :=
  if s ≤ t then s ^ 2 * (3 * t - 2 + s * (1 - 2 * t))
    else (1 - s) ^ 2 * (s - t * (2 * s + 1))

/-- Definitional formula for `ODE.clampedBeamGreen2`. -/
theorem clampedBeamGreen2_def (t s : ℝ) : clampedBeamGreen2 t s =
    if s ≤ t then s ^ 2 * (3 * t - 2 + s * (1 - 2 * t))
    else (1 - s) ^ 2 * (s - t * (2 * s + 1)) := rfl

/-- Evaluation of `ODE.clampedBeamGreen2 t s` for `s ≤ t`. -/
theorem clampedBeamGreen2_of_le {t s : ℝ} (h : s ≤ t) :
    clampedBeamGreen2 t s = s ^ 2 * (3 * t - 2 + s * (1 - 2 * t)) := by
  simp [clampedBeamGreen2, h]

/-- Evaluation of `ODE.clampedBeamGreen2 t s` for `t ≤ s`. -/
theorem clampedBeamGreen2_of_ge {t s : ℝ} (h : t ≤ s) :
    clampedBeamGreen2 t s = (1 - s) ^ 2 * (s - t * (2 * s + 1)) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp only [clampedBeamGreen2, le_refl, ↓reduceIte]; ring
  · simp [clampedBeamGreen2, not_le.mpr hlt]

/-- Third-derivative kernel `G₃(t, s)` on `[0, 1]`. -/
noncomputable def clampedBeamGreen3 (t s : ℝ) : ℝ :=
  if s < t then s ^ 2 * (3 - 2 * s) else s ^ 2 * (3 - 2 * s) - 1

/-- Definitional formula for `ODE.clampedBeamGreen3`. -/
theorem clampedBeamGreen3_def (t s : ℝ) : clampedBeamGreen3 t s =
    if s < t then s ^ 2 * (3 - 2 * s) else s ^ 2 * (3 - 2 * s) - 1 := rfl

/-- Evaluation of `ODE.clampedBeamGreen3 t s` for `s < t`. -/
theorem clampedBeamGreen3_of_lt {t s : ℝ} (h : s < t) :
    clampedBeamGreen3 t s = s ^ 2 * (3 - 2 * s) := by
  simp [clampedBeamGreen3, h]

/-- Evaluation of `ODE.clampedBeamGreen3 t s` for `t ≤ s`. -/
theorem clampedBeamGreen3_of_ge {t s : ℝ} (h : t ≤ s) :
    clampedBeamGreen3 t s = s ^ 2 * (3 - 2 * s) - 1 := by
  simp [clampedBeamGreen3, not_lt.mpr h]

/-- Symmetric-jump third-derivative kernel `G₃*(t, s)` on `[0, 1]`. -/
noncomputable def clampedBeamGreen3Star (t s : ℝ) : ℝ :=
  if s < t then s ^ 2 * (3 - 2 * s)
    else if s = t then t ^ 2 * (3 - 2 * t) - 1 / 2 else s ^ 2 * (3 - 2 * s) - 1

/-- Definitional formula for `ODE.clampedBeamGreen3Star`. -/
theorem clampedBeamGreen3Star_def (t s : ℝ) : clampedBeamGreen3Star t s =
    if s < t then s ^ 2 * (3 - 2 * s)
      else if s = t then t ^ 2 * (3 - 2 * t) - 1 / 2 else s ^ 2 * (3 - 2 * s) - 1 := rfl

/-- Evaluation of `ODE.clampedBeamGreen3Star t s` for `s < t`. -/
theorem clampedBeamGreen3Star_of_lt {t s : ℝ} (h : s < t) :
    clampedBeamGreen3Star t s = s ^ 2 * (3 - 2 * s) := by
  simp [clampedBeamGreen3Star, h]

/-- Diagonal evaluation of `ODE.clampedBeamGreen3Star`. -/
theorem clampedBeamGreen3Star_self (t : ℝ) :
    clampedBeamGreen3Star t t = t ^ 2 * (3 - 2 * t) - 1 / 2 := by
  simp [clampedBeamGreen3Star]

/-- Evaluation of `ODE.clampedBeamGreen3Star t s` for `t < s`. -/
theorem clampedBeamGreen3Star_of_gt {t s : ℝ} (h : t < s) :
    clampedBeamGreen3Star t s = s ^ 2 * (3 - 2 * s) - 1 := by
  simp [clampedBeamGreen3Star, not_lt.mpr h.le, h.ne']

/-- Off-diagonal coincidence `ODE.clampedBeamGreen3 t s = ODE.clampedBeamGreen3Star t s`. -/
theorem clampedBeamGreen3_eq_star_of_ne {t s : ℝ} (h : s ≠ t) :
    clampedBeamGreen3 t s = clampedBeamGreen3Star t s := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [clampedBeamGreen3_of_lt hlt, clampedBeamGreen3Star_of_lt hlt]
  · rw [clampedBeamGreen3_of_ge hgt.le, clampedBeamGreen3Star_of_gt hgt]

/-- Symmetry `clampedBeamGreen0 t s = clampedBeamGreen0 s t`. -/
theorem clampedBeamGreen0_symm (t s : ℝ) : clampedBeamGreen0 t s = clampedBeamGreen0 s t := by
  rcases le_total s t with h | h
  · rw [clampedBeamGreen0_of_le h, clampedBeamGreen0_of_ge h]; ring
  · rw [clampedBeamGreen0_of_ge h, clampedBeamGreen0_of_le h]; ring

/-- Reflection symmetry `clampedBeamGreen0 (1 - t) (1 - s) = clampedBeamGreen0 t s`. -/
theorem clampedBeamGreen0_one_sub (t s : ℝ) :
    clampedBeamGreen0 (1 - t) (1 - s) = clampedBeamGreen0 t s := by
  rcases le_total s t with h | h
  · rw [clampedBeamGreen0_of_ge (by linarith : 1 - t ≤ 1 - s), clampedBeamGreen0_of_le h]; ring
  · rw [clampedBeamGreen0_of_le (by linarith : 1 - s ≤ 1 - t), clampedBeamGreen0_of_ge h]; ring

/-- Reflection antisymmetry `clampedBeamGreen1 (1 - t) (1 - s) = -clampedBeamGreen1 t s`. -/
theorem clampedBeamGreen1_one_sub (t s : ℝ) :
    clampedBeamGreen1 (1 - t) (1 - s) = -clampedBeamGreen1 t s := by
  rcases le_total s t with h | h
  · rw [clampedBeamGreen1_of_ge (by linarith : 1 - t ≤ 1 - s), clampedBeamGreen1_of_le h]; ring
  · rw [clampedBeamGreen1_of_le (by linarith : 1 - s ≤ 1 - t), clampedBeamGreen1_of_ge h]; ring

/-- Reflection symmetry `clampedBeamGreen2 (1 - t) (1 - s) = clampedBeamGreen2 t s`. -/
theorem clampedBeamGreen2_one_sub (t s : ℝ) :
    clampedBeamGreen2 (1 - t) (1 - s) = clampedBeamGreen2 t s := by
  rcases le_total s t with h | h
  · rw [clampedBeamGreen2_of_ge (by linarith : 1 - t ≤ 1 - s), clampedBeamGreen2_of_le h]; ring
  · rw [clampedBeamGreen2_of_le (by linarith : 1 - s ≤ 1 - t), clampedBeamGreen2_of_ge h]; ring

/-- Off-diagonal reflection antisymmetry
`clampedBeamGreen3 (1 - t) (1 - s) = -clampedBeamGreen3 t s`. -/
theorem clampedBeamGreen3_one_sub {t s : ℝ} (hst : s ≠ t) :
    clampedBeamGreen3 (1 - t) (1 - s) = -clampedBeamGreen3 t s := by
  rcases lt_or_gt_of_ne hst with h | h
  · rw [clampedBeamGreen3_of_ge (by linarith : 1 - t ≤ 1 - s), clampedBeamGreen3_of_lt h]; ring
  · rw [clampedBeamGreen3_of_lt (by linarith : 1 - s < 1 - t),
      clampedBeamGreen3_of_ge h.le]; ring

/-- Unconditional reflection antisymmetry
`clampedBeamGreen3Star (1 - t) (1 - s) = -clampedBeamGreen3Star t s`. -/
theorem clampedBeamGreen3Star_one_sub (t s : ℝ) :
    clampedBeamGreen3Star (1 - t) (1 - s) = -clampedBeamGreen3Star t s := by
  rcases lt_trichotomy s t with h | rfl | h
  · rw [clampedBeamGreen3Star_of_gt (by linarith : 1 - t < 1 - s),
      clampedBeamGreen3Star_of_lt h]; ring
  · rw [clampedBeamGreen3Star_self, clampedBeamGreen3Star_self]; ring
  · rw [clampedBeamGreen3Star_of_lt (by linarith : 1 - s < 1 - t),
      clampedBeamGreen3Star_of_gt h]; ring

@[simp] theorem clampedBeamGreen0_zero_left {s : ℝ} (hs : 0 ≤ s) : clampedBeamGreen0 0 s = 0 := by
  rw [clampedBeamGreen0_of_ge hs]; ring

@[simp] theorem clampedBeamGreen0_one_left {s : ℝ} (hs : s ≤ 1) : clampedBeamGreen0 1 s = 0 := by
  rw [clampedBeamGreen0_of_le hs]; ring

@[simp] theorem clampedBeamGreen0_zero_right {t : ℝ} (ht : 0 ≤ t) : clampedBeamGreen0 t 0 = 0 := by
  rw [clampedBeamGreen0_symm, clampedBeamGreen0_zero_left ht]

@[simp] theorem clampedBeamGreen0_one_right {t : ℝ} (ht : t ≤ 1) : clampedBeamGreen0 t 1 = 0 := by
  rw [clampedBeamGreen0_symm, clampedBeamGreen0_one_left ht]

@[simp] theorem clampedBeamGreen1_zero_left {s : ℝ} (hs : 0 ≤ s) : clampedBeamGreen1 0 s = 0 := by
  rw [clampedBeamGreen1_of_ge hs]; ring

@[simp] theorem clampedBeamGreen1_one_left {s : ℝ} (hs : s ≤ 1) : clampedBeamGreen1 1 s = 0 := by
  rw [clampedBeamGreen1_of_le hs]; ring

@[simp] theorem clampedBeamGreen1_zero_right {t : ℝ} (ht : 0 ≤ t) : clampedBeamGreen1 t 0 = 0 := by
  rw [clampedBeamGreen1_of_le ht]; ring

@[simp] theorem clampedBeamGreen1_one_right {t : ℝ} (ht : t ≤ 1) : clampedBeamGreen1 t 1 = 0 := by
  rw [clampedBeamGreen1_of_ge ht]; ring

@[simp] theorem clampedBeamGreen2_zero_right {t : ℝ} (ht : 0 ≤ t) : clampedBeamGreen2 t 0 = 0 := by
  rw [clampedBeamGreen2_of_le ht]; ring

@[simp] theorem clampedBeamGreen2_one_right {t : ℝ} (ht : t ≤ 1) : clampedBeamGreen2 t 1 = 0 := by
  rw [clampedBeamGreen2_of_ge ht]; ring

/-- Closed form of `ODE.clampedBeamGreen2 0 s` for `0 ≤ s`. -/
theorem clampedBeamGreen2_zero_left {s : ℝ} (hs : 0 ≤ s) :
    clampedBeamGreen2 0 s = (1 - s) ^ 2 * s := by
  rw [clampedBeamGreen2_of_ge hs]; ring

/-- Closed form of `ODE.clampedBeamGreen2 1 s` for `s ≤ 1`. -/
theorem clampedBeamGreen2_one_left {s : ℝ} (hs : s ≤ 1) :
    clampedBeamGreen2 1 s = s ^ 2 * (1 - s) := by
  rw [clampedBeamGreen2_of_le hs]; ring

@[simp] theorem clampedBeamGreen3_zero_right {t : ℝ} (ht : 0 < t) :
    clampedBeamGreen3 t 0 = 0 := by
  rw [clampedBeamGreen3_of_lt ht]; ring

@[simp] theorem clampedBeamGreen3_one_right {t : ℝ} (ht : t ≤ 1) :
    clampedBeamGreen3 t 1 = 0 := by
  rw [clampedBeamGreen3_of_ge ht]; ring

@[simp] theorem clampedBeamGreen3Star_zero_right {t : ℝ} (ht : 0 < t) :
    clampedBeamGreen3Star t 0 = 0 := by
  rw [clampedBeamGreen3Star_of_lt ht]; ring

@[simp] theorem clampedBeamGreen3Star_one_right {t : ℝ} (ht : t < 1) :
    clampedBeamGreen3Star t 1 = 0 := by
  rw [clampedBeamGreen3Star_of_gt ht]; ring

@[simp] theorem clampedBeamGreen3Star_zero_left_zero :
    clampedBeamGreen3Star 0 0 = -(1 / 2) := by
  rw [clampedBeamGreen3Star_self]; ring

@[simp] theorem clampedBeamGreen3Star_one_left_one :
    clampedBeamGreen3Star 1 1 = 1 / 2 := by
  rw [clampedBeamGreen3Star_self]; ring

/-- Diagonal evaluation of `ODE.clampedBeamGreen0`. -/
theorem clampedBeamGreen0_self (t : ℝ) :
    clampedBeamGreen0 t t = t ^ 3 * (1 - t) ^ 3 / 3 := by
  rw [clampedBeamGreen0_of_le le_rfl]; ring

/-- Diagonal evaluation of `ODE.clampedBeamGreen1`. -/
theorem clampedBeamGreen1_self (t : ℝ) :
    clampedBeamGreen1 t t = t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t) / 2 := by
  rw [clampedBeamGreen1_of_le le_rfl]; ring

/-- Diagonal evaluation of `ODE.clampedBeamGreen2`. -/
theorem clampedBeamGreen2_self (t : ℝ) :
    clampedBeamGreen2 t t = -(2 * t ^ 2 * (1 - t) ^ 2) := by
  rw [clampedBeamGreen2_of_le le_rfl]; ring

/-- Diagonal evaluation of `ODE.clampedBeamGreen3`. -/
theorem clampedBeamGreen3_self (t : ℝ) :
    clampedBeamGreen3 t t = t ^ 2 * (3 - 2 * t) - 1 := by
  rw [clampedBeamGreen3_of_ge le_rfl]

/-- Joint continuity of `ODE.clampedBeamGreen0` on `ℝ × ℝ`. -/
theorem continuous_clampedBeamGreen0 : Continuous (Function.uncurry clampedBeamGreen0) := by
  change Continuous fun p : ℝ × ℝ ↦ (1 / 6 : ℝ) *
    if p.2 ≤ p.1 then p.2 ^ 2 * (1 - p.1) ^ 2 * (3 * p.1 - p.2 - 2 * p.1 * p.2)
    else p.1 ^ 2 * (1 - p.2) ^ 2 * (3 * p.2 - p.1 - 2 * p.1 * p.2)
  exact continuous_const.mul (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_snd continuous_fst fun p hp ↦ by simp only [hp])

/-- Joint continuity of `ODE.clampedBeamGreen1` on `ℝ × ℝ`. -/
theorem continuous_clampedBeamGreen1 : Continuous (Function.uncurry clampedBeamGreen1) := by
  change Continuous fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) *
    if p.2 ≤ p.1 then p.2 ^ 2 * (1 - p.1) * (1 - 3 * p.1 + 2 * p.1 * p.2)
    else p.1 * (1 - p.2) ^ 2 * (2 * p.2 - p.1 - 2 * p.1 * p.2)
  exact continuous_const.mul (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_snd continuous_fst fun p hp ↦ by simp only [hp]; ring)

/-- Joint continuity of `ODE.clampedBeamGreen2` on `ℝ × ℝ`. -/
theorem continuous_clampedBeamGreen2 : Continuous (Function.uncurry clampedBeamGreen2) := by
  change Continuous fun p : ℝ × ℝ ↦
    if p.2 ≤ p.1 then p.2 ^ 2 * (3 * p.1 - 2 + p.2 * (1 - 2 * p.1))
    else (1 - p.2) ^ 2 * (p.2 - p.1 * (2 * p.2 + 1))
  exact Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_snd continuous_fst fun p hp ↦ by simp only [hp]; ring

/-- Continuity of `s ↦ ODE.clampedBeamGreen0 t s` for fixed `t : ℝ`. -/
theorem continuous_clampedBeamGreen0_right (t : ℝ) : Continuous (clampedBeamGreen0 t) :=
  continuous_clampedBeamGreen0.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `t ↦ ODE.clampedBeamGreen0 t s` for fixed `s : ℝ`. -/
theorem continuous_clampedBeamGreen0_left (s : ℝ) : Continuous (fun t ↦ clampedBeamGreen0 t s) :=
  continuous_clampedBeamGreen0.comp (continuous_id.prodMk continuous_const)

/-- Continuity of `s ↦ ODE.clampedBeamGreen1 t s` for fixed `t : ℝ`. -/
theorem continuous_clampedBeamGreen1_right (t : ℝ) : Continuous (clampedBeamGreen1 t) :=
  continuous_clampedBeamGreen1.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `t ↦ ODE.clampedBeamGreen1 t s` for fixed `s : ℝ`. -/
theorem continuous_clampedBeamGreen1_left (s : ℝ) : Continuous (fun t ↦ clampedBeamGreen1 t s) :=
  continuous_clampedBeamGreen1.comp (continuous_id.prodMk continuous_const)

/-- Continuity of `s ↦ ODE.clampedBeamGreen2 t s` for fixed `t : ℝ`. -/
theorem continuous_clampedBeamGreen2_right (t : ℝ) : Continuous (clampedBeamGreen2 t) :=
  continuous_clampedBeamGreen2.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `t ↦ ODE.clampedBeamGreen2 t s` for fixed `s : ℝ`. -/
theorem continuous_clampedBeamGreen2_left (s : ℝ) : Continuous (fun t ↦ clampedBeamGreen2 t s) :=
  continuous_clampedBeamGreen2.comp (continuous_id.prodMk continuous_const)

/-- Interval integrability of `ODE.clampedBeamGreen0 t` on `[a, b]`. -/
theorem intervalIntegrable_clampedBeamGreen0 (t a b : ℝ) :
    IntervalIntegrable (clampedBeamGreen0 t) volume a b :=
  (continuous_clampedBeamGreen0_right t).intervalIntegrable a b

/-- Interval integrability of `ODE.clampedBeamGreen1 t` on `[a, b]`. -/
theorem intervalIntegrable_clampedBeamGreen1 (t a b : ℝ) :
    IntervalIntegrable (clampedBeamGreen1 t) volume a b :=
  (continuous_clampedBeamGreen1_right t).intervalIntegrable a b

/-- Interval integrability of `ODE.clampedBeamGreen2 t` on `[a, b]`. -/
theorem intervalIntegrable_clampedBeamGreen2 (t a b : ℝ) :
    IntervalIntegrable (clampedBeamGreen2 t) volume a b :=
  (continuous_clampedBeamGreen2_right t).intervalIntegrable a b

/-- Interval integrability of `ODE.clampedBeamGreen3 t` on `[a, b]`. -/
theorem intervalIntegrable_clampedBeamGreen3_on (t a b : ℝ) :
    IntervalIntegrable (clampedBeamGreen3 t) volume a b := by
  have hp : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * (3 - 2 * s)) volume a b :=
    (by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 * (3 - 2 * s)).intervalIntegrable a b
  have hind : IntervalIntegrable ((Ici t).indicator fun _ : ℝ ↦ (1 : ℝ)) volume a b :=
    ⟨intervalIntegrable_const.1.indicator measurableSet_Ici,
      intervalIntegrable_const.2.indicator measurableSet_Ici⟩
  refine (hp.sub hind).congr_ae (ae_restrict_of_ae (ae_of_all _ fun s ↦ ?_))
  dsimp only
  rcases lt_or_ge s t with hlt | hge
  · rw [clampedBeamGreen3_of_lt hlt, Set.indicator_of_notMem (not_le.mpr hlt), sub_zero]
  · rw [clampedBeamGreen3_of_ge hge, Set.indicator_of_mem (mem_Ici.mpr hge)]

/-- Interval integrability of `ODE.clampedBeamGreen3 t` on `[0, 1]`. -/
theorem intervalIntegrable_clampedBeamGreen3 (t : ℝ) :
    IntervalIntegrable (clampedBeamGreen3 t) volume 0 1 :=
  intervalIntegrable_clampedBeamGreen3_on t 0 1

/-- Interval integrability of `ODE.clampedBeamGreen3Star t` on `[a, b]`. -/
theorem intervalIntegrable_clampedBeamGreen3Star_on (t a b : ℝ) :
    IntervalIntegrable (clampedBeamGreen3Star t) volume a b := by
  refine (intervalIntegrable_clampedBeamGreen3_on t a b).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume t)] with s hs
  exact clampedBeamGreen3_eq_star_of_ne hs

/-- Interval integrability of `ODE.clampedBeamGreen3Star t` on `[0, 1]`. -/
theorem intervalIntegrable_clampedBeamGreen3Star (t : ℝ) :
    IntervalIntegrable (clampedBeamGreen3Star t) volume 0 1 :=
  intervalIntegrable_clampedBeamGreen3Star_on t 0 1

/-- Nonnegativity of `ODE.clampedBeamGreen0` on `[0, 1] × [0, 1]`. -/
theorem clampedBeamGreen0_nonneg {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    0 ≤ clampedBeamGreen0 t s := by
  suffices h : ∀ {a b : ℝ}, a ∈ Icc 0 1 → b ∈ Icc 0 1 → b ≤ a → 0 ≤ clampedBeamGreen0 a b by
    rcases le_total s t with hle | hle
    · exact h ht hs hle
    · exact clampedBeamGreen0_symm t s ▸ h hs ht hle
  intro a b ha hb hba
  rw [clampedBeamGreen0_of_le hba]
  have hlin : 0 ≤ 3 * a - b - 2 * a * b := by
    have : 3 * a - b - 2 * a * b = 2 * a * (1 - b) + (a - b) := by ring
    nlinarith [ha.1, hb.2]
  exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hlin)

/-- Strict interior positivity of `ODE.clampedBeamGreen0` on `(0, 1) × (0, 1)`. -/
theorem clampedBeamGreen0_pos {t s : ℝ} (ht : t ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    0 < clampedBeamGreen0 t s := by
  suffices h : ∀ {a b : ℝ}, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 → b ≤ a → 0 < clampedBeamGreen0 a b by
    rcases le_total s t with hle | hle
    · exact h ht hs hle
    · exact clampedBeamGreen0_symm t s ▸ h hs ht hle
  intro a b ha hb hba
  rw [clampedBeamGreen0_of_le hba]
  have hlin : 0 < 3 * a - b - 2 * a * b := by
    have : 3 * a - b - 2 * a * b = 2 * a * (1 - b) + (a - b) := by ring
    nlinarith [ha.1, hb.2]
  exact mul_pos (by norm_num) (mul_pos (mul_pos (sq_pos_of_ne_zero hb.1.ne')
    (sq_pos_of_ne_zero (sub_pos.mpr ha.2).ne')) hlin)

/-- Uniform upper bound `ODE.clampedBeamGreen0 t s ≤ 1 / 192` on `[0, 1] × [0, 1]`. -/
theorem clampedBeamGreen0_le_inv192 {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    clampedBeamGreen0 t s ≤ 1 / 192 := by
  suffices h : ∀ {a b : ℝ}, a ∈ Icc 0 1 → b ∈ Icc 0 1 → b ≤ a → clampedBeamGreen0 a b ≤ 1 / 192 by
    rcases le_total s t with hle | hle
    · exact h ht hs hle
    · exact clampedBeamGreen0_symm t s ▸ h hs ht hle
  intro a b ha hb hba
  rw [clampedBeamGreen0_of_le hba]
  let x : ℝ := 1 - a
  let y : ℝ := b
  have hx : 0 ≤ x := sub_nonneg.mpr ha.2
  have hy : 0 ≤ y := hb.1
  have hxy : x + y ≤ 1 := by dsimp [x, y]; linarith
  let r : ℝ := Real.sqrt (x * y)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx hy)
  have h4r2 : 4 * r ^ 2 ≤ (x + y) ^ 2 := by rw [hr2]; nlinarith [sq_nonneg (x - y)]
  have hr_le : r ≤ 1 / 2 := by nlinarith [sq_nonneg (x + y), hxy]
  have h2r_le : 2 * r ≤ x + y := by nlinarith [add_nonneg hx hy, hr_nn]
  have hlin : 3 * a - b - 2 * a * b = 3 * (1 - x - y) + 2 * x * y := by dsimp [x, y]; ring
  have hpoly : x ^ 2 * y ^ 2 * (3 * (1 - x - y) + 2 * x * y) ≤
      r ^ 4 * (3 - 6 * r + 2 * r ^ 2) := by
    have h1 : x ^ 2 * y ^ 2 = r ^ 4 := by rw [show x ^ 2 * y ^ 2 = (x * y) ^ 2 by ring, ← hr2]; ring
    rw [h1, hr2]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr_nn 4)
  have hbound : r ^ 4 * (3 - 6 * r + 2 * r ^ 2) ≤ 1 / 32 := by
    have hdiff : 1 / 32 - r ^ 4 * (3 - 6 * r + 2 * r ^ 2) =
        (1 / 32) * (1 - 2 * r) ^ 2 *
          (1 + 4 * r + 12 * r ^ 2 + 16 * r ^ 3 * (2 - r)) := by ring
    have hnn : 0 ≤ (1 / 32 : ℝ) * (1 - 2 * r) ^ 2 *
        (1 + 4 * r + 12 * r ^ 2 + 16 * r ^ 3 * (2 - r)) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (by nlinarith [pow_nonneg hr_nn 3, sq_nonneg r])
    linarith
  have hmain : b ^ 2 * (1 - a) ^ 2 * (3 * a - b - 2 * a * b) ≤ 1 / 32 := by
    rw [show b ^ 2 * (1 - a) ^ 2 = x ^ 2 * y ^ 2 by dsimp [x, y]; ring, hlin]
    exact hpoly.trans hbound
  linarith

/-- Uniform pointwise bound `|ODE.clampedBeamGreen1 t s| ≤ 1 / 16` on `[0, 1] × [0, 1]`. -/
theorem abs_clampedBeamGreen1_le {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    |clampedBeamGreen1 t s| ≤ 1 / 16 := by
  suffices h : ∀ {a b : ℝ}, a ∈ Icc 0 1 → b ∈ Icc 0 1 → b ≤ a →
      |clampedBeamGreen1 a b| ≤ 1 / 16 by
    rcases le_total s t with hle | hle
    · exact h ht hs hle
    · rw [← abs_neg (clampedBeamGreen1 t s), ← clampedBeamGreen1_one_sub t s]
      exact h ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
        ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩ (by linarith)
  intro a b ha hb hba
  rw [clampedBeamGreen1_of_le hba, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hba_nn : 0 ≤ b ^ 2 * (1 - a) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha.2)
  have hba1 : b * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2), hb.1, ha.2, hba]
  have hup : b ^ 2 * (1 - a) * (1 - 3 * a + 2 * a * b) ≤ 1 / 8 := by
    have hlin : 1 - 3 * a + 2 * a * b ≤ 1 - a := by nlinarith [ha.1, hb.2]
    have h1 : b ^ 2 * (1 - a) * (1 - 3 * a + 2 * a * b) ≤ (b * (1 - a)) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr ha.2)]
    nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr ha.2)]
  have hlo : -(1 / 8 : ℝ) ≤ b ^ 2 * (1 - a) * (1 - 3 * a + 2 * a * b) := by
    have hlin : -(2 * a * (1 - b)) ≤ 1 - 3 * a + 2 * a * b := by linarith [ha.2]
    have h1 : 0 ≤ b * (1 - b) := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
    have h2 : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
    have h3 : 0 ≤ a * (1 - a) := mul_nonneg ha.1 (sub_nonneg.mpr ha.2)
    have h4 : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
    have h5 : 2 * b * (b * (1 - b)) * (a * (1 - a)) ≤ 1 / 8 := by
      nlinarith [mul_nonneg h1 h3, hb.1, hb.2]
    have h6 : -(2 * b * (b * (1 - b)) * (a * (1 - a))) ≤
        b ^ 2 * (1 - a) * (1 - 3 * a + 2 * a * b) := by
      nlinarith [hba_nn, hlin]
    linarith
  have habs : |b ^ 2 * (1 - a) * (1 - 3 * a + 2 * a * b)| ≤ 1 / 8 := abs_le.mpr ⟨hlo, hup⟩
  linarith

/-- Uniform pointwise bound `|ODE.clampedBeamGreen2 t s| ≤ 1 / 4` on `[0, 1] × [0, 1]`. -/
theorem abs_clampedBeamGreen2_le {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    |clampedBeamGreen2 t s| ≤ 1 / 4 := by
  suffices h : ∀ {a b : ℝ}, a ∈ Icc 0 1 → b ∈ Icc 0 1 → b ≤ a →
      |clampedBeamGreen2 a b| ≤ 1 / 4 by
    rcases le_total s t with hle | hle
    · exact h ht hs hle
    · rw [← clampedBeamGreen2_one_sub t s]
      exact h ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
        ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩ (by linarith)
  intro a b ha hb hba
  rw [clampedBeamGreen2_of_le hba, abs_le]
  have h1 : 3 * a - 2 + b * (1 - 2 * a) ≤ 1 - b := by
    have : (1 - b) - (3 * a - 2 + b * (1 - 2 * a)) = (3 - 2 * b) * (1 - a) := by ring
    nlinarith [hb.2, ha.2]
  have h2 : -(2 * (1 - b) ^ 2) ≤ 3 * a - 2 + b * (1 - 2 * a) := by
    have : (3 * a - 2 + b * (1 - 2 * a)) - (-(2 * (1 - b) ^ 2)) =
        (3 - 2 * b) * (a - b) := by ring
    nlinarith [hb.2, hba]
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hup : b ^ 2 * (1 - b) ≤ 1 / 4 := by
    have : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
    nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr hb.2), hb.2]
  have hlo : 2 * b ^ 2 * (1 - b) ^ 2 ≤ 1 / 4 := by
    have : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
    nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]
  constructor <;> nlinarith

/-- Uniform pointwise bound `|ODE.clampedBeamGreen3 t s| ≤ 1` for all `t : ℝ` and `s ∈ [0, 1]`. -/
theorem abs_clampedBeamGreen3_le {t s : ℝ} (hs : s ∈ Icc 0 1) :
    |clampedBeamGreen3 t s| ≤ 1 := by
  have h0 : 0 ≤ s ^ 2 * (3 - 2 * s) := mul_nonneg (sq_nonneg _) (by linarith [hs.2])
  have h1 : s ^ 2 * (3 - 2 * s) ≤ 1 := by
    have : 1 - s ^ 2 * (3 - 2 * s) = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    nlinarith [sq_nonneg (1 - s), hs.1]
  rcases lt_or_ge s t with hlt | hge
  · rw [clampedBeamGreen3_of_lt hlt, abs_of_nonneg h0]; exact h1
  · rw [clampedBeamGreen3_of_ge hge, abs_of_nonpos (sub_nonpos.mpr h1)]; linarith

/-- Uniform pointwise bound `|ODE.clampedBeamGreen3Star t s| ≤ 1` for all `t : ℝ` and
`s ∈ [0, 1]`. -/
theorem abs_clampedBeamGreen3Star_le {t s : ℝ} (hs : s ∈ Icc 0 1) :
    |clampedBeamGreen3Star t s| ≤ 1 := by
  rcases eq_or_ne s t with rfl | hne
  · rw [clampedBeamGreen3Star_self, abs_le]
    have h0 : 0 ≤ s ^ 2 * (3 - 2 * s) := mul_nonneg (sq_nonneg _) (by linarith [hs.2])
    have h1 : s ^ 2 * (3 - 2 * s) ≤ 1 := by
      have : 1 - s ^ 2 * (3 - 2 * s) = (1 - s) ^ 2 * (1 + 2 * s) := by ring
      nlinarith [sq_nonneg (1 - s), hs.1]
    constructor <;> linarith
  · rw [← clampedBeamGreen3_eq_star_of_ne hne]
    exact abs_clampedBeamGreen3_le hs

end GreenFunctions

/-! ### 2. Exact $L^1$ Bounds and Sharpness Witnesses -/

section L1Bounds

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

private lemma integral_split_one {f : ℝ → ℝ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hf : IntervalIntegrable f volume 0 1) :
    ∫ s in (0 : ℝ)..1, f s = (∫ s in (0 : ℝ)..a, f s) + ∫ s in a..1, f s := by
  have hL : IntervalIntegrable f volume 0 a :=
    hf.mono_set (by rw [uIcc_of_le ha0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ha1)
  have hR : IntervalIntegrable f volume a 1 :=
    hf.mono_set (by rw [uIcc_of_le ha1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ha0)
  exact (intervalIntegral.integral_add_adjacent_intervals hL hR).symm

private lemma integral_split_two {f : ℝ → ℝ} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) (hf : IntervalIntegrable f volume 0 1) :
    ∫ s in (0 : ℝ)..1, f s =
      (∫ s in (0 : ℝ)..a, f s) + (∫ s in a..b, f s) + ∫ s in b..1, f s := by
  have h1 := integral_split_one ha0 (hab.trans hb1) hf
  have h0b : IntervalIntegrable f volume 0 b := hf.mono_set
    (by rw [uIcc_of_le (ha0.trans hab), uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hb1)
  have h2 := (intervalIntegral.integral_add_adjacent_intervals
    (h0b.mono_set
      (by rw [uIcc_of_le ha0, uIcc_of_le (ha0.trans hab)]; exact Icc_subset_Icc_right hab))
    (h0b.mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le (ha0.trans hab)]; exact Icc_subset_Icc_left ha0))).symm
  have h3 := integral_split_one (ha0.trans hab) hb1 hf
  linarith

private lemma integral_clampedBeamGreen0_left {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, clampedBeamGreen0 t s =
      (1 / 24 : ℝ) * (1 - t) ^ 2 * t ^ 4 * (3 - 2 * t) := by
  let g : ℝ → ℝ := fun s ↦ (1 / 6 : ℝ) * (s ^ 2 * (1 - t) ^ 2 * (3 * t - s - 2 * t * s))
  have hc : ∫ s in (0 : ℝ)..t, clampedBeamGreen0 t s = ∫ s in (0 : ℝ)..t, g s :=
    intervalIntegral.integral_congr fun _ hs ↦
      clampedBeamGreen0_of_le (uIcc_of_le ht ▸ hs).2
  have hd : ∀ s ∈ [[(0 : ℝ), t]], HasDerivAt
      (fun u : ℝ ↦ (1 - t) ^ 2 * t / 6 * u ^ 3 - (1 - t) ^ 2 * (1 + 2 * t) / 24 * u ^ 4)
      (g s) s := fun s _ ↦
    hasDerivAt_poly4 0 0 0 ((1 - t) ^ 2 * t / 6) (-((1 - t) ^ 2 * (1 + 2 * t) / 24)) s
      (fun _ ↦ by ring) (by dsimp only [g]; ring)
  have hcg : Continuous g := by dsimp only [g]; fun_prop
  rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcg.intervalIntegrable 0 t)]; ring

/-- Exact integral `∫ s in 0..1, clampedBeamGreen0 t s = t ^ 2 * (1 - t) ^ 2 / 24` for
`t ∈ [0, 1]`. -/
theorem integral_clampedBeamGreen0_eq {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, clampedBeamGreen0 t s = t ^ 2 * (1 - t) ^ 2 / 24 := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_clampedBeamGreen0 t 0 t)
    (intervalIntegrable_clampedBeamGreen0 t t 1)).symm
  have hR : ∫ s in t..1, clampedBeamGreen0 t s =
      (1 / 24 : ℝ) * t ^ 2 * (1 - t) ^ 4 * (3 - 2 * (1 - t)) := by
    have h1 : ∫ s in t..1, clampedBeamGreen0 t s =
        ∫ s in t..1, clampedBeamGreen0 (1 - t) (1 - s) :=
      intervalIntegral.integral_congr fun s _ ↦ (clampedBeamGreen0_one_sub t s).symm
    have h2 := intervalIntegral.integral_comp_sub_left (clampedBeamGreen0 (1 - t)) 1
      (a := t) (b := 1)
    simp only [sub_self] at h2
    rw [h1, h2, integral_clampedBeamGreen0_left (sub_nonneg.mpr ht.2)]; ring
  rw [hsplit, integral_clampedBeamGreen0_left ht.1, hR]; ring

/-- Sharp $L^1$ bound `∫ s in 0..1, |clampedBeamGreen0 t s| ≤ 1 / 384` for `t ∈ [0, 1]`. -/
theorem integral_abs_clampedBeamGreen0_le {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen0 t s| ≤ 1 / 384 := by
  have hc : ∫ s in (0 : ℝ)..1, |clampedBeamGreen0 t s| =
      ∫ s in (0 : ℝ)..1, clampedBeamGreen0 t s :=
    intervalIntegral.integral_congr fun _ hs ↦
      abs_of_nonneg (clampedBeamGreen0_nonneg ht (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))
  rw [hc, integral_clampedBeamGreen0_eq ht]
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have h2 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  nlinarith

/-- Attainment of the sharp $L^1$ norm `1 / 384` for `ODE.clampedBeamGreen0` at `t = 1 / 2`. -/
theorem integral_abs_clampedBeamGreen0_half :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen0 (1 / 2) s| = 1 / 384 := by
  have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hc : ∫ s in (0 : ℝ)..1, |clampedBeamGreen0 (1 / 2) s| =
      ∫ s in (0 : ℝ)..1, clampedBeamGreen0 (1 / 2) s :=
    intervalIntegral.integral_congr fun _ hs ↦
      abs_of_nonneg (clampedBeamGreen0_nonneg ht (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))
  rw [hc, integral_clampedBeamGreen0_eq ht]; norm_num

private lemma integral_clampedBeamGreen1_prefix {t a : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) :
    ∫ s in (0 : ℝ)..a, clampedBeamGreen1 t s =
      (1 / 12 : ℝ) * a ^ 3 * (1 - t) * (2 * (1 - 3 * t) + 3 * t * a) := by
  let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (s ^ 2 * (1 - t) * (1 - 3 * t + 2 * t * s))
  have hc : ∫ s in (0 : ℝ)..a, clampedBeamGreen1 t s = ∫ s in (0 : ℝ)..a, g s :=
    intervalIntegral.integral_congr fun _ hs ↦
      clampedBeamGreen1_of_le ((uIcc_of_le ha0 ▸ hs).2.trans hat)
  have hd : ∀ s ∈ [[(0 : ℝ), a]], HasDerivAt
      (fun u : ℝ ↦ (1 - t) * (1 - 3 * t) / 6 * u ^ 3 + (1 - t) * t / 4 * u ^ 4)
      (g s) s := fun s _ ↦
    hasDerivAt_poly4 0 0 0 ((1 - t) * (1 - 3 * t) / 6) ((1 - t) * t / 4) s
      (fun _ ↦ by ring) (by dsimp only [g]; ring)
  have hcg : Continuous g := by dsimp only [g]; fun_prop
  rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcg.intervalIntegrable 0 a)]; ring

private lemma integral_clampedBeamGreen1_eq {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, clampedBeamGreen1 t s = t * (1 - t) * (1 - 2 * t) / 12 := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_clampedBeamGreen1 t 0 t)
    (intervalIntegrable_clampedBeamGreen1 t t 1)).symm
  have hL := integral_clampedBeamGreen1_prefix ht.1 le_rfl
  have hR : ∫ s in t..1, clampedBeamGreen1 t s =
      -((1 / 12 : ℝ) * (1 - t) ^ 3 * t * (2 * (1 - 3 * (1 - t)) + 3 * (1 - t) * (1 - t))) := by
    have h1 : ∫ s in t..1, clampedBeamGreen1 t s =
        -∫ s in t..1, clampedBeamGreen1 (1 - t) (1 - s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [clampedBeamGreen1_one_sub t s, neg_neg]
    have h2 := intervalIntegral.integral_comp_sub_left (clampedBeamGreen1 (1 - t)) 1
      (a := t) (b := 1)
    simp only [sub_self] at h2
    rw [h1, h2, integral_clampedBeamGreen1_prefix (sub_nonneg.mpr ht.2) le_rfl]; ring
  rw [hsplit, hL, hR]; ring

private lemma clampedBeamGreen1_nonneg_of_le_third {t s : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 1 / 3)
    (hs : s ∈ Icc 0 1) : 0 ≤ clampedBeamGreen1 t s := by
  rcases le_total s t with hle | hle
  · rw [clampedBeamGreen1_of_le hle]
    have h1 : 0 ≤ 1 - 3 * t + 2 * t * s := by nlinarith [hs.1, ht0, ht3]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) h1)
  · rw [clampedBeamGreen1_of_ge hle]
    have h1 : 0 ≤ 2 * s - t - 2 * t * s := by
      have : 2 * s - t - 2 * t * s = 2 * (s - t) * (1 - t) + t * (1 - 2 * t) := by ring
      nlinarith [ht0, ht3]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ht0 (sq_nonneg _)) h1)

private lemma integral_abs_clampedBeamGreen1_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen1 t s| ≤ 1 / (72 * Real.sqrt 3) := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases le_total t (1 / 3) with ht3 | ht3
  · have hc : ∫ s in (0 : ℝ)..1, |clampedBeamGreen1 t s| =
        ∫ s in (0 : ℝ)..1, clampedBeamGreen1 t s :=
      intervalIntegral.integral_congr fun _ hs ↦ abs_of_nonneg
        (clampedBeamGreen1_nonneg_of_le_third ht0 ht3 (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))
    rw [hc, integral_clampedBeamGreen1_eq ⟨ht0, by linarith⟩]
    have hval_nn : 0 ≤ t * (1 - t) * (1 - 2 * t) / 12 := by
      nlinarith [mul_nonneg ht0 (by linarith : 0 ≤ 1 - t)]
    let u : ℝ := (1 - 2 * t) ^ 2
    have hu0 : 0 ≤ u := sq_nonneg _
    have hu1 : u ≤ 1 := by nlinarith
    have h4u : 4 - 27 * u * (1 - u) ^ 2 = (1 - 3 * u) ^ 2 * (4 - 3 * u) := by ring
    have h4u_nn : 0 ≤ (1 - 3 * u) ^ 2 * (4 - 3 * u) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have hsq : (t * (1 - t) * (1 - 2 * t) / 12) ^ 2 ≤ (1 / (72 * Real.sqrt 3)) ^ 2 := by
      have hid : (t * (1 - t) * (1 - 2 * t) / 12) ^ 2 = (1 - u) ^ 2 * u / 2304 := by
        dsimp [u]; ring
      have hsq3 : (1 / (72 * Real.sqrt 3)) ^ 2 = 4 / (27 * 2304) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [hid, hsq3]; linarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  · let sStar : ℝ := (3 * t - 1) / (2 * t)
    have ht_pos : 0 < t := by linarith
    have hsStar0 : 0 ≤ sStar := div_nonneg (by linarith) (by positivity)
    have hsStar_t : sStar ≤ t := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (t - 1)]
    have hsStar1 : sStar ≤ 1 := hsStar_t.trans (by linarith)
    have hsplit : ∫ s in (0 : ℝ)..1, |clampedBeamGreen1 t s| =
        (∫ s in (0 : ℝ)..sStar, |clampedBeamGreen1 t s|) +
          (∫ s in sStar..t, |clampedBeamGreen1 t s|) +
          (∫ s in t..1, |clampedBeamGreen1 t s|) :=
      integral_split_two hsStar0 hsStar_t (by linarith)
        ((continuous_clampedBeamGreen1_right t).abs.intervalIntegrable 0 1)
    have hneg_on : ∫ s in (0 : ℝ)..sStar, |clampedBeamGreen1 t s| =
        -∫ s in (0 : ℝ)..sStar, clampedBeamGreen1 t s := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' := uIcc_of_le hsStar0 ▸ hs
      rw [abs_of_nonpos]
      rw [clampedBeamGreen1_of_le (hs'.2.trans hsStar_t)]
      have hlin : 1 - 3 * t + 2 * t * s ≤ 0 := by
        have h2ts : 2 * t * s ≤ 2 * t * sStar := mul_le_mul_of_nonneg_left hs'.2 (by positivity)
        have hmul : 2 * t * sStar = 3 * t - 1 := by dsimp [sStar]; field_simp
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (by linarith)) hlin)
    have hpos1 : ∫ s in sStar..t, |clampedBeamGreen1 t s| =
        ∫ s in sStar..t, clampedBeamGreen1 t s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' := uIcc_of_le hsStar_t ▸ hs
      rw [abs_of_nonneg]
      rw [clampedBeamGreen1_of_le hs'.2]
      have hlin : 0 ≤ 1 - 3 * t + 2 * t * s := by
        have h2ts : 2 * t * sStar ≤ 2 * t * s := mul_le_mul_of_nonneg_left hs'.1 (by positivity)
        have hmul : 2 * t * sStar = 3 * t - 1 := by dsimp [sStar]; field_simp
        linarith
      exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hlin)
    have hpos2 : ∫ s in t..1, |clampedBeamGreen1 t s| =
        ∫ s in t..1, clampedBeamGreen1 t s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' := uIcc_of_le (by linarith : t ≤ 1) ▸ hs
      rw [abs_of_nonneg]
      rw [clampedBeamGreen1_of_ge hs'.1]
      have hlin : 0 ≤ 2 * s - t - 2 * t * s := by
        have : 2 * s - t - 2 * t * s = 2 * (s - t) * (1 - t) + t * (1 - 2 * t) := by ring
        nlinarith [hs'.1]
      exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ht_pos.le (sq_nonneg _)) hlin)
    have hsum1 : (∫ s in (0 : ℝ)..sStar, clampedBeamGreen1 t s) +
        (∫ s in sStar..t, clampedBeamGreen1 t s) +
        (∫ s in t..1, clampedBeamGreen1 t s) = ∫ s in (0 : ℝ)..1, clampedBeamGreen1 t s := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_clampedBeamGreen1 t 0 sStar)
        (intervalIntegrable_clampedBeamGreen1 t sStar t)
      have hb := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_clampedBeamGreen1 t 0 t)
        (intervalIntegrable_clampedBeamGreen1 t t 1)
      linarith
    have hexact : ∫ s in (0 : ℝ)..1, |clampedBeamGreen1 t s| =
        t * (1 - t) * (1 - 2 * t) / 12 + (1 - t) * (3 * t - 1) ^ 4 / (96 * t ^ 3) := by
      have hpref := integral_clampedBeamGreen1_prefix hsStar0 hsStar_t
      have hmul : 2 * t * sStar = 3 * t - 1 := by dsimp [sStar]; field_simp
      have hsimp : -2 * ((1 / 12 : ℝ) * sStar ^ 3 * (1 - t) * (2 * (1 - 3 * t) + 3 * t * sStar)) =
          (1 - t) * (3 * t - 1) ^ 4 / (96 * t ^ 3) := by
        dsimp [sStar]; field_simp; ring
      have heq1 := integral_clampedBeamGreen1_eq ⟨ht0, by linarith⟩
      linarith
    have hpoly1 : t * (1 - t) * (1 - 2 * t) / 12 ≤ (1 - 2 * t) / 48 := by
      have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      nlinarith
    have hpoly2 : (1 - t) * (3 * t - 1) ^ 4 / (96 * t ^ 3) ≤ (3 * t - 1) / 144 := by
      have h31 : 0 ≤ 3 * t - 1 := by linarith
      have h31_t : 3 * t - 1 ≤ t := by linarith
      have hquad : 3 * (1 - t) * (3 * t - 1) ≤ 2 * t := by
        have : 2 * t - 3 * (1 - t) * (3 * t - 1) = (3 * t - 5 / 3) ^ 2 + 2 / 9 := by ring
        nlinarith [sq_nonneg (3 * t - 5 / 3)]
      have hcub : 3 * (1 - t) * (3 * t - 1) ^ 3 ≤ 2 * t ^ 3 := by
        have hsq : (3 * t - 1) ^ 2 ≤ t ^ 2 := by nlinarith
        calc 3 * (1 - t) * (3 * t - 1) ^ 3
            = (3 * (1 - t) * (3 * t - 1)) * (3 * t - 1) ^ 2 := by ring
          _ ≤ (2 * t) * t ^ 2 := mul_le_mul hquad hsq (sq_nonneg _) (by positivity)
          _ = 2 * t ^ 3 := by ring
      have hpow4 : 3 * (1 - t) * (3 * t - 1) ^ 4 ≤ 2 * t ^ 3 * (3 * t - 1) := by
        calc 3 * (1 - t) * (3 * t - 1) ^ 4
            = (3 * (1 - t) * (3 * t - 1) ^ 3) * (3 * t - 1) := by ring
          _ ≤ (2 * t ^ 3) * (3 * t - 1) := mul_le_mul_of_nonneg_right hcub h31
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h144 : (2 - 3 * t) / 144 ≤ 1 / (72 * Real.sqrt 3) := by
      have hsqrt_le : Real.sqrt 3 ≤ 2 := by
        have : (Real.sqrt 3) ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact abs_le_of_sq_le_sq' this (by norm_num) |>.2
      have h1 : (2 - 3 * t) / 144 ≤ 1 / 144 := by linarith
      have h2 : (1 / 144 : ℝ) ≤ 1 / (72 * Real.sqrt 3) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      exact h1.trans h2
    linarith

/-- Sharp $L^1$ bound `∫ s in 0..1, |clampedBeamGreen1 t s| ≤ 1 / (72 * Real.sqrt 3)` for
`t ∈ [0, 1]`. -/
theorem integral_abs_clampedBeamGreen1_le {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen1 t s| ≤ 1 / (72 * Real.sqrt 3) := by
  rcases le_total t (1 / 2) with hle | hge
  · exact integral_abs_clampedBeamGreen1_le_half ht.1 hle
  · have href : ∫ s in (0 : ℝ)..1, |clampedBeamGreen1 t s| =
        ∫ s in (0 : ℝ)..1, |clampedBeamGreen1 (1 - t) s| := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun s ↦ |clampedBeamGreen1 (1 - t) s|) 1 (a := 0) (b := 1)
      simp only [sub_zero, sub_self] at h1
      rw [← h1]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [clampedBeamGreen1_one_sub t s, abs_neg]
    rw [href]
    exact integral_abs_clampedBeamGreen1_le_half (sub_nonneg.mpr ht.2) (by linarith)

/-- Attainment of the sharp $L^1$ norm `1 / (72 * Real.sqrt 3)` for `ODE.clampedBeamGreen1` at
`t = (1 - 1 / Real.sqrt 3) / 2`. -/
theorem integral_abs_clampedBeamGreen1_sharp :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen1 ((1 - 1 / Real.sqrt 3) / 2) s| =
      1 / (72 * Real.sqrt 3) := by
  let t₀ : ℝ := (1 - 1 / Real.sqrt 3) / 2
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1_le : 1 ≤ Real.sqrt 3 := by
    have : (1 : ℝ) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact abs_le_of_sq_le_sq' this hsqrt_pos.le |>.2
  have h_le3 : Real.sqrt 3 ≤ 3 := by
    have : (Real.sqrt 3) ^ 2 ≤ (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact abs_le_of_sq_le_sq' this (by norm_num) |>.2
  have ht0_nn : 0 ≤ t₀ := by
    dsimp [t₀]; have : 1 / Real.sqrt 3 ≤ 1 := (div_le_one hsqrt_pos).mpr h1_le; linarith
  have ht0_third : t₀ ≤ 1 / 3 := by
    dsimp [t₀]; have : 1 / 3 ≤ 1 / Real.sqrt 3 := one_div_le_one_div_of_le hsqrt_pos h_le3; linarith
  have hc : ∫ s in (0 : ℝ)..1, |clampedBeamGreen1 t₀ s| =
      ∫ s in (0 : ℝ)..1, clampedBeamGreen1 t₀ s :=
    intervalIntegral.integral_congr fun _ hs ↦ abs_of_nonneg
      (clampedBeamGreen1_nonneg_of_le_third ht0_nn ht0_third
        (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))
  rw [hc, integral_clampedBeamGreen1_eq ⟨ht0_nn, by linarith⟩]
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp [t₀]
  field_simp
  nlinarith [hsq]

private lemma integral_clampedBeamGreen2_left_prefix {t a : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) :
    ∫ s in (0 : ℝ)..a, clampedBeamGreen2 t s =
      a ^ 3 * (4 * (3 * t - 2) + 3 * a * (1 - 2 * t)) / 12 := by
  let g : ℝ → ℝ := fun s ↦ s ^ 2 * (3 * t - 2 + s * (1 - 2 * t))
  have hc : ∫ s in (0 : ℝ)..a, clampedBeamGreen2 t s = ∫ s in (0 : ℝ)..a, g s :=
    intervalIntegral.integral_congr fun _ hs ↦
      clampedBeamGreen2_of_le ((uIcc_of_le ha0 ▸ hs).2.trans hat)
  have hd : ∀ s ∈ [[(0 : ℝ), a]], HasDerivAt
      (fun u : ℝ ↦ (3 * t - 2) / 3 * u ^ 3 + (1 - 2 * t) / 4 * u ^ 4) (g s) s := fun s _ ↦
    hasDerivAt_poly4 0 0 0 ((3 * t - 2) / 3) ((1 - 2 * t) / 4) s
      (fun _ ↦ by ring) (by dsimp only [g]; ring)
  have hcg : Continuous g := by dsimp only [g]; fun_prop
  rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcg.intervalIntegrable 0 a)]; ring

private lemma integral_clampedBeamGreen2_eq {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, clampedBeamGreen2 t s = (6 * t ^ 2 - 6 * t + 1) / 12 := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_clampedBeamGreen2 t 0 t)
    (intervalIntegrable_clampedBeamGreen2 t t 1)).symm
  have hL := integral_clampedBeamGreen2_left_prefix ht.1 le_rfl
  have hR : ∫ s in t..1, clampedBeamGreen2 t s =
      (1 - t) ^ 3 * (4 * (3 * (1 - t) - 2) + 3 * (1 - t) * (1 - 2 * (1 - t))) / 12 := by
    have h1 : ∫ s in t..1, clampedBeamGreen2 t s =
        ∫ s in t..1, clampedBeamGreen2 (1 - t) (1 - s) :=
      intervalIntegral.integral_congr fun s _ ↦ (clampedBeamGreen2_one_sub t s).symm
    have h2 := intervalIntegral.integral_comp_sub_left (clampedBeamGreen2 (1 - t)) 1
      (a := t) (b := 1)
    simp only [sub_self] at h2
    rw [h1, h2, integral_clampedBeamGreen2_left_prefix (sub_nonneg.mpr ht.2) le_rfl]
  rw [hsplit, hL, hR]; ring

private lemma integral_abs_clampedBeamGreen2_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen2 t s| ≤ 1 / 12 := by
  rcases le_total (1 / 3) t with ht3 | ht3
  · have hnonpos : ∀ s ∈ Icc (0 : ℝ) 1, clampedBeamGreen2 t s ≤ 0 := fun s hs ↦ by
      rcases le_total s t with hle | hge
      · rw [clampedBeamGreen2_of_le hle]
        have hlin : 3 * t - 2 + s * (1 - 2 * t) ≤ 0 := by
          have : 3 * t - 2 + s * (1 - 2 * t) =
              -(2 * (1 - t) ^ 2 + (t - s) * (1 - 2 * t)) := by ring
          nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlin
      · rw [clampedBeamGreen2_of_ge hge]
        have hlin : s - t * (2 * s + 1) ≤ 0 := by
          have : s - t * (2 * s + 1) = (1 - 2 * t) * s - t := by ring
          nlinarith [hs.2]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlin
    have hc : ∫ s in (0 : ℝ)..1, |clampedBeamGreen2 t s| =
        -∫ s in (0 : ℝ)..1, clampedBeamGreen2 t s := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ hs ↦
        abs_of_nonpos (hnonpos _ (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))
    rw [hc, integral_clampedBeamGreen2_eq ⟨ht0, by linarith⟩]
    have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    linarith
  · let sStar : ℝ := t / (1 - 2 * t)
    have h12t : 0 < 1 - 2 * t := by linarith
    have hts : t ≤ sStar := by
      rw [le_div_iff₀ h12t]; nlinarith
    have hsStar1 : sStar ≤ 1 := by
      rw [div_le_one h12t]; linarith
    have hsplit : ∫ s in (0 : ℝ)..1, |clampedBeamGreen2 t s| =
        (∫ s in (0 : ℝ)..t, |clampedBeamGreen2 t s|) +
          (∫ s in t..sStar, |clampedBeamGreen2 t s|) +
          (∫ s in sStar..1, |clampedBeamGreen2 t s|) :=
      integral_split_two ht0 hts hsStar1
        ((continuous_clampedBeamGreen2_right t).abs.intervalIntegrable 0 1)
    have hneg1 : ∫ s in (0 : ℝ)..t, |clampedBeamGreen2 t s| =
        -∫ s in (0 : ℝ)..t, clampedBeamGreen2 t s := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' := uIcc_of_le ht0 ▸ hs
      have hle0 : clampedBeamGreen2 t s ≤ 0 := by
        rw [clampedBeamGreen2_of_le hs'.2]
        have hlin : 3 * t - 2 + s * (1 - 2 * t) ≤ 0 := by
          have : 3 * t - 2 + s * (1 - 2 * t) =
              -(2 * (1 - t) ^ 2 + (t - s) * (1 - 2 * t)) := by ring
          nlinarith [hs'.2]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlin
      exact abs_of_nonpos hle0
    have hneg2 : ∫ s in t..sStar, |clampedBeamGreen2 t s| =
        -∫ s in t..sStar, clampedBeamGreen2 t s := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' := uIcc_of_le hts ▸ hs
      have hle0 : clampedBeamGreen2 t s ≤ 0 := by
        rw [clampedBeamGreen2_of_ge hs'.1]
        have hlin : s - t * (2 * s + 1) ≤ 0 := by
          have h1 : (1 - 2 * t) * s ≤ (1 - 2 * t) * sStar := mul_le_mul_of_nonneg_left hs'.2 h12t.le
          have h2 : (1 - 2 * t) * sStar = t := by dsimp [sStar]; field_simp [h12t.ne']
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlin
      exact abs_of_nonpos hle0
    have hpos : ∫ s in sStar..1, |clampedBeamGreen2 t s| =
        ∫ s in sStar..1, clampedBeamGreen2 t s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' := uIcc_of_le hsStar1 ▸ hs
      have hge0 : 0 ≤ clampedBeamGreen2 t s := by
        rw [clampedBeamGreen2_of_ge (hts.trans hs'.1)]
        have hlin : 0 ≤ s - t * (2 * s + 1) := by
          have h1 : (1 - 2 * t) * sStar ≤ (1 - 2 * t) * s := mul_le_mul_of_nonneg_left hs'.1 h12t.le
          have h2 : (1 - 2 * t) * sStar = t := by dsimp [sStar]; field_simp [h12t.ne']
          linarith
        exact mul_nonneg (sq_nonneg _) hlin
      exact abs_of_nonneg hge0
    have hsum1 : (∫ s in (0 : ℝ)..t, clampedBeamGreen2 t s) +
        (∫ s in t..sStar, clampedBeamGreen2 t s) +
        (∫ s in sStar..1, clampedBeamGreen2 t s) = ∫ s in (0 : ℝ)..1, clampedBeamGreen2 t s := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_clampedBeamGreen2 t 0 t)
        (intervalIntegrable_clampedBeamGreen2 t t sStar)
      have hb := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_clampedBeamGreen2 t 0 sStar)
        (intervalIntegrable_clampedBeamGreen2 t sStar 1)
      linarith
    have htail : ∫ s in sStar..1, clampedBeamGreen2 t s =
        (1 - 3 * t) ^ 4 / (12 * (1 - 2 * t) ^ 3) := by
      have h1 : ∫ s in sStar..1, clampedBeamGreen2 t s =
          ∫ s in sStar..1, clampedBeamGreen2 (1 - t) (1 - s) :=
        intervalIntegral.integral_congr fun s _ ↦ (clampedBeamGreen2_one_sub t s).symm
      have h2 := intervalIntegral.integral_comp_sub_left (clampedBeamGreen2 (1 - t)) 1
        (a := sStar) (b := 1)
      simp only [sub_self] at h2
      rw [h1, h2, integral_clampedBeamGreen2_left_prefix (sub_nonneg.mpr hsStar1) (by linarith)]
      have h1ms : 1 - sStar = (1 - 3 * t) / (1 - 2 * t) := by
        dsimp [sStar]; rw [one_sub_div h12t.ne']; ring
      have hinner : 4 * (3 * (1 - t) - 2) + 3 * (1 - sStar) * (1 - 2 * (1 - t)) =
          1 - 3 * t := by
        rw [h1ms, show 1 - 2 * (1 - t) = -(1 - 2 * t) by ring, mul_neg, mul_div_assoc',
          div_mul_cancel₀ _ h12t.ne']
        ring
      rw [hinner, h1ms, div_pow, div_mul_eq_mul_div, div_div,
        show (1 - 3 * t) ^ 3 * (1 - 3 * t) = (1 - 3 * t) ^ 4 by ring, mul_comm ((1 - 2 * t) ^ 3) 12]
    have hexact : ∫ s in (0 : ℝ)..1, |clampedBeamGreen2 t s| =
        -(6 * t ^ 2 - 6 * t + 1) / 12 + (1 - 3 * t) ^ 4 / (6 * (1 - 2 * t) ^ 3) := by
      have heq := integral_clampedBeamGreen2_eq ⟨ht0, by linarith⟩
      have h2tail : 2 * ∫ s in sStar..1, clampedBeamGreen2 t s =
          (1 - 3 * t) ^ 4 / (6 * (1 - 2 * t) ^ 3) := by
        rw [htail, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring
      linarith
    have hdiff : 1 / 12 - (-(6 * t ^ 2 - 6 * t + 1) / 12 +
        (1 - 3 * t) ^ 4 / (6 * (1 - 2 * t) ^ 3)) =
        t * (3 - 21 * t + 46 * t ^ 2 - 21 * t ^ 3 - 24 * t ^ 4) / (6 * (1 - 2 * t) ^ 3) := by
      have hsub : 1 / 12 - (-(6 * t ^ 2 - 6 * t + 1) / 12 +
          (1 - 3 * t) ^ 4 / (6 * (1 - 2 * t) ^ 3)) =
          (3 * t ^ 2 - 3 * t + 1) / 6 - (1 - 3 * t) ^ 4 / (6 * (1 - 2 * t) ^ 3) := by ring
      rw [hsub, eq_div_iff (by positivity)]
      rw [sub_mul, div_mul_cancel₀ _ (by positivity),
        show (3 * t ^ 2 - 3 * t + 1) / 6 * (6 * (1 - 2 * t) ^ 3) =
          (3 * t ^ 2 - 3 * t + 1) * (1 - 2 * t) ^ 3 by ring]
      ring
    let u : ℝ := 1 - 3 * t
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hpoly : 27 * (3 - 21 * t + 46 * t ^ 2 - 21 * t ^ 3 - 24 * t ^ 4) =
        1 + 8 * u + 27 * u ^ 2 + u ^ 3 * (53 - 8 * u) := by
      dsimp [u]; ring
    have hpoly_nn : 0 ≤ 3 - 21 * t + 46 * t ^ 2 - 21 * t ^ 3 - 24 * t ^ 4 := by
      have h1 : 0 ≤ 1 + 8 * u + 27 * u ^ 2 + u ^ 3 * (53 - 8 * u) := by
        nlinarith [pow_nonneg hu0 3, sq_nonneg u]
      linarith
    have hdiff_nn : 0 ≤ t * (3 - 21 * t + 46 * t ^ 2 - 21 * t ^ 3 - 24 * t ^ 4) /
        (6 * (1 - 2 * t) ^ 3) :=
      div_nonneg (mul_nonneg ht0 hpoly_nn) (by positivity)
    linarith

/-- Sharp $L^1$ bound `∫ s in 0..1, |clampedBeamGreen2 t s| ≤ 1 / 12` for `t ∈ [0, 1]`. -/
theorem integral_abs_clampedBeamGreen2_le {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen2 t s| ≤ 1 / 12 := by
  rcases le_total t (1 / 2) with hle | hge
  · exact integral_abs_clampedBeamGreen2_le_half ht.1 hle
  · have href : ∫ s in (0 : ℝ)..1, |clampedBeamGreen2 t s| =
        ∫ s in (0 : ℝ)..1, |clampedBeamGreen2 (1 - t) s| := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun s ↦ |clampedBeamGreen2 (1 - t) s|) 1 (a := 0) (b := 1)
      simp only [sub_zero, sub_self] at h1
      rw [← h1]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [clampedBeamGreen2_one_sub t s]
    rw [href]
    exact integral_abs_clampedBeamGreen2_le_half (sub_nonneg.mpr ht.2) (by linarith)

/-- Attainment of the sharp $L^1$ norm `1 / 12` for `ODE.clampedBeamGreen2` at `t = 0`. -/
theorem integral_abs_clampedBeamGreen2_zero :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen2 0 s| = 1 / 12 := by
  have hc : ∫ s in (0 : ℝ)..1, |clampedBeamGreen2 0 s| =
      ∫ s in (0 : ℝ)..1, clampedBeamGreen2 0 s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs' := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs
      rw [abs_of_nonneg]
      rw [clampedBeamGreen2_zero_left hs'.1]
      exact mul_nonneg (sq_nonneg _) hs'.1
  rw [hc, integral_clampedBeamGreen2_eq (left_mem_Icc.mpr (zero_le_one (α := ℝ)))]; norm_num

/-- Attainment of the sharp $L^1$ norm `1 / 12` for `ODE.clampedBeamGreen2` at `t = 1`. -/
theorem integral_abs_clampedBeamGreen2_one :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen2 1 s| = 1 / 12 := by
  have hc : ∫ s in (0 : ℝ)..1, |clampedBeamGreen2 1 s| =
      ∫ s in (0 : ℝ)..1, clampedBeamGreen2 1 s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs' := uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs
      rw [abs_of_nonneg]
      rw [clampedBeamGreen2_one_left hs'.2]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs'.2)
  rw [hc, integral_clampedBeamGreen2_eq (right_mem_Icc.mpr (zero_le_one (α := ℝ)))]; norm_num

private lemma integral_clampedBeamGreen3_abs_eq {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen3 t s| = 1 / 2 - t * (1 - t) * (1 + t * (1 - t)) := by
  have hsplit : ∫ s in (0 : ℝ)..1, |clampedBeamGreen3 t s| =
      (∫ s in (0 : ℝ)..t, |clampedBeamGreen3 t s|) +
        ∫ s in t..1, |clampedBeamGreen3 t s| :=
    integral_split_one ht.1 ht.2 (intervalIntegrable_clampedBeamGreen3 t).abs
  have hL : ∫ s in (0 : ℝ)..t, |clampedBeamGreen3 t s| = t ^ 3 - t ^ 4 / 2 := by
    let p : ℝ → ℝ := fun s ↦ s ^ 2 * (3 - 2 * s)
    have hcongr : ∫ s in (0 : ℝ)..t, |clampedBeamGreen3 t s| = ∫ s in (0 : ℝ)..t, p s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume t] with s hne hs
      have hs' := uIoc_of_le ht.1 ▸ hs
      rw [clampedBeamGreen3_of_lt (lt_of_le_of_ne hs'.2 hne), abs_of_nonneg]
      exact mul_nonneg (sq_nonneg _) (by linarith [hs'.2.trans ht.2])
    have hd : ∀ s ∈ [[(0 : ℝ), t]], HasDerivAt (fun u : ℝ ↦ u ^ 3 - u ^ 4 / 2) (p s) s :=
      fun s _ ↦ hasDerivAt_poly4 0 0 0 1 (-(1 / 2)) s (fun _ ↦ by ring) (by dsimp only [p]; ring)
    have hcp : Continuous p := by dsimp only [p]; fun_prop
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcp.intervalIntegrable 0 t)]
    ring
  have hR : ∫ s in t..1, |clampedBeamGreen3 t s| = 1 / 2 - t + t ^ 3 - t ^ 4 / 2 := by
    let q : ℝ → ℝ := fun s ↦ 1 - s ^ 2 * (3 - 2 * s)
    have hcongr : ∫ s in t..1, |clampedBeamGreen3 t s| = ∫ s in t..1, q s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' := uIcc_of_le ht.2 ▸ hs
      rw [clampedBeamGreen3_of_ge hs'.1, abs_of_nonpos]
      · dsimp only [q]; ring
      · have : s ^ 2 * (3 - 2 * s) - 1 = -(1 - s) ^ 2 * (1 + 2 * s) := by ring
        nlinarith [sq_nonneg (1 - s), ht.1.trans hs'.1]
    have hd : ∀ s ∈ [[t, (1 : ℝ)]], HasDerivAt (fun u : ℝ ↦ u - u ^ 3 + u ^ 4 / 2) (q s) s :=
      fun s _ ↦ hasDerivAt_poly4 0 1 0 (-1) (1 / 2) s (fun _ ↦ by ring) (by dsimp only [q]; ring)
    have hcq : Continuous q := by dsimp only [q]; fun_prop
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcq.intervalIntegrable t 1)]
    ring
  rw [hsplit, hL, hR]; ring

/-- Sharp $L^1$ bound `∫ s in 0..1, |clampedBeamGreen3 t s| ≤ 1 / 2` for `t ∈ [0, 1]`. -/
theorem integral_abs_clampedBeamGreen3_le {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen3 t s| ≤ 1 / 2 := by
  rw [integral_clampedBeamGreen3_abs_eq ht]
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  nlinarith

/-- Attainment of the sharp $L^1$ norm `1 / 2` for `ODE.clampedBeamGreen3` at `t = 0`. -/
theorem integral_abs_clampedBeamGreen3_zero :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen3 0 s| = 1 / 2 := by
  rw [integral_clampedBeamGreen3_abs_eq (left_mem_Icc.mpr (zero_le_one (α := ℝ)))]; norm_num

/-- Attainment of the sharp $L^1$ norm `1 / 2` for `ODE.clampedBeamGreen3` at `t = 1`. -/
theorem integral_abs_clampedBeamGreen3_one :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen3 1 s| = 1 / 2 := by
  rw [integral_clampedBeamGreen3_abs_eq (right_mem_Icc.mpr (zero_le_one (α := ℝ)))]; norm_num

/-- Equality of $L^1$ integrals for `ODE.clampedBeamGreen3Star` and `ODE.clampedBeamGreen3`. -/
theorem integral_abs_clampedBeamGreen3Star_eq (t : ℝ) :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen3Star t s| =
      ∫ s in (0 : ℝ)..1, |clampedBeamGreen3 t s| := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume t] with s hne _
  rw [clampedBeamGreen3_eq_star_of_ne hne]

/-- Sharp $L^1$ bound `∫ s in 0..1, |clampedBeamGreen3Star t s| ≤ 1 / 2` for `t ∈ [0, 1]`. -/
theorem integral_abs_clampedBeamGreen3Star_le {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ s in (0 : ℝ)..1, |clampedBeamGreen3Star t s| ≤ 1 / 2 :=
  (integral_abs_clampedBeamGreen3Star_eq t).symm ▸ integral_abs_clampedBeamGreen3_le ht

end L1Bounds

end ODE
