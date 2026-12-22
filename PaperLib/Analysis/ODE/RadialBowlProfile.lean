/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.ODE.GlobalLipschitzODE
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Two-Dimensional Radial Bowl Soliton Profile

This module constructs and analyzes the canonical smooth radial translating soliton profile (the
two-dimensional bowl soliton) solving the regular-singular ordinary differential equation
`w'(r) = (1 + w(r)^2)(1 - w(r)/r)` for `r > 0` with `w(0) = 0`, together with the even height
potential `φ(r) = ∫ s in 0..r, w(s)` solving `φ'' = (1 + (φ')^2)(1 - φ'/r)`:

1. **Real-analytic germ at the origin**: a convergent Taylor expansion `g(s) = ∑' n, cₙ s^n` on
   `(-1 / 32, 1 / 32)` satisfies `2 s g'(s) + 2 g(s) = 1 + s g(s)^2 (1 - g(s))` with `c₀ = 1 / 2`,
   `c₁ = 1 / 32`, and `1 / 2 < g(s) < 1` on `(0, 1 / 40000]`, giving a `C^∞` local slope
   `w_loc(r) = r g(r^2)` around `0`.
2. **Global forward continuation**: in logarithmic coordinates `t = log r`, `q(t) = w(e^t) / e^t`
   solves `q' = 1 - 2 q + e^{2t} q^2 (1 - q)`. Clamping the nonlinearity and applying
   `ODE.timeDependentFlow` yields a unique forward solution satisfying the invariant barrier
   `1 / 2 < q(t) < 1` on `[log (1 / 200), ∞)`.
3. **Global smoothness, even height profile, and uniqueness**: gluing `w_loc` to the forward flow at
   `r = 1 / 200` and extending oddly produces `PaperLib.ODE.radialBowlSlope` (`C^∞` on `ℝ` with
   strictly positive derivative), its even integral `PaperLib.ODE.radialBowlHeight`, the smooth
   square-variable potential `PaperLib.ODE.radialBowlHeightEven`, quadratic growth bounds, the sharp
   logarithmic lower correction `r^2 / 2 - C₀ log (r + 2) - C₁`, and global ODE uniqueness
   `PaperLib.ODE.eq_radialBowlSlope_of_hasDerivAt` under standard Lean axioms.

## Main definitions

* `PaperLib.ODE.radialBowlSlope`: canonical odd `C^∞` radial bowl slope `w : ℝ → ℝ`.
* `PaperLib.ODE.radialBowlHeight`: canonical even `C^∞` height profile `φ(r) = ∫ s in 0..r, w s`.
* `PaperLib.ODE.radialBowlHeightEven`: smooth profile `ψ` on `(-δ, ∞)` with `φ(r) = ψ(r^2)`.

## Main results

* `PaperLib.ODE.contDiff_radialBowlSlope`, `PaperLib.ODE.contDiff_radialBowlHeight`: global `C^∞`
  regularity on `ℝ`.
* `PaperLib.ODE.hasDerivAt_radialBowlSlope_pos`, `PaperLib.ODE.hasDerivAt_radialBowlSlope_zero`,
  `PaperLib.ODE.hasDerivAt_radialBowlHeight`: exact ODE and derivative laws.
* `PaperLib.ODE.exists_pos_contDiffOn_radialBowlHeightEven`: smooth square-variable representation.
* `PaperLib.ODE.radialBowlSlope_gt_half_mul`, `PaperLib.ODE.radialBowlSlope_lt_self`,
  `PaperLib.ODE.deriv_radialBowlSlope_pos`: strict slope bounds and global strict monotonicity.
* `PaperLib.ODE.radialBowlHeight_lower_quad`, `PaperLib.ODE.radialBowlHeight_upper_quad`,
  `PaperLib.ODE.radialBowlHeight_asymptotic_lower`: quadratic bounds and asymptotic expansion.
* `PaperLib.ODE.eq_radialBowlSlope_of_hasDerivAt`: global uniqueness on `[0, ∞)`.

## References

* S. J. Altschuler and L. F. Wu, *Translating surfaces of the non-parametric mean curvature
  flow with prescribed contact angle*, Calc. Var. Partial Differential Equations **2** (1994),
  101–111.
* J. Clutterbuck, O. C. Schnürer, and F. Schulze, *Stability of translating solutions to mean
  curvature flow*, Calc. Var. Partial Differential Equations **29** (2007), 281–293.
* John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo, *Rigidity results for mean curvature flow
  graphical translators moving in non-graphical direction*, arXiv:2210.03707 (2022) (source
  licensed under CC BY 4.0).

## Tags

bowl soliton, mean curvature flow, translating soliton, regular singular ode, power series
-/

public section

namespace PaperLib.ODE

open Filter Metric Set Topology
open scoped NNReal ContDiff ENNReal

/-! ### 1. Local real-analytic power series at `s = 0` -/

section LocalSeries

private noncomputable def bowlCoeffStep (n : ℕ) (f : ∀ m, m < n → ℝ) : ℝ :=
  match n with
  | 0 => 1 / 2
  | m + 1 =>
    let dbl := ∑ p ∈ Finset.antidiagonal m,
      if h : p.1 < m + 1 ∧ p.2 < m + 1 then f p.1 h.1 * f p.2 h.2 else 0
    let trp := ∑ p ∈ Finset.antidiagonal m,
      if hp : p.1 < m + 1 ∧ p.2 < m + 1 then
        (∑ q ∈ Finset.antidiagonal p.1,
          if hq : q.1 < m + 1 ∧ q.2 < m + 1 then f q.1 hq.1 * f q.2 hq.2 else 0) *
          f p.2 hp.2
      else 0
    (dbl - trp) / (2 * (m + 2 : ℝ))

/-- Taylor coefficients `cₙ` of `g(s) = w(r)/r` in `s = r^2`, defined by strong recursion. -/
private noncomputable def bowlCoeff : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf bowlCoeffStep

private noncomputable def bowlCoeffSq (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal n, bowlCoeff p.1 * bowlCoeff p.2

private noncomputable def bowlCoeffCube (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal n, bowlCoeffSq p.1 * bowlCoeff p.2

private lemma bowlCoeff_zero : bowlCoeff 0 = 1 / 2 := by
  rw [bowlCoeff, WellFounded.fix_eq]
  rfl

private lemma bowlCoeff_succ (n : ℕ) :
    bowlCoeff (n + 1) = (bowlCoeffSq n - bowlCoeffCube n) / (2 * (n + 2 : ℝ)) := by
  rw [bowlCoeff, WellFounded.fix_eq]
  change ((∑ p ∈ Finset.antidiagonal n,
    if _ : p.1 < n + 1 ∧ p.2 < n + 1 then bowlCoeff p.1 * bowlCoeff p.2 else 0) -
    ∑ p ∈ Finset.antidiagonal n,
      if _ : p.1 < n + 1 ∧ p.2 < n + 1 then
        (∑ q ∈ Finset.antidiagonal p.1,
          if _ : q.1 < n + 1 ∧ q.2 < n + 1 then bowlCoeff q.1 * bowlCoeff q.2 else 0) *
          bowlCoeff p.2
      else 0) / (2 * (n + 2 : ℝ)) = _
  have hdbl : (∑ p ∈ Finset.antidiagonal n,
      if _ : p.1 < n + 1 ∧ p.2 < n + 1 then bowlCoeff p.1 * bowlCoeff p.2 else 0) =
      bowlCoeffSq n := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    split_ifs with h
    · rfl
    · exfalso; exact h (by omega)
  have htrp : (∑ p ∈ Finset.antidiagonal n,
      if _ : p.1 < n + 1 ∧ p.2 < n + 1 then
        (∑ q ∈ Finset.antidiagonal p.1,
          if _ : q.1 < n + 1 ∧ q.2 < n + 1 then bowlCoeff q.1 * bowlCoeff q.2 else 0) *
          bowlCoeff p.2
      else 0) = bowlCoeffCube n := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    split_ifs with h
    · congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_antidiagonal] at hq
      split_ifs with hq'
      · rfl
      · exfalso; exact hq' (by omega)
    · exfalso; exact h (by omega)
  rw [hdbl, htrp]

private lemma bowlCoeff_one : bowlCoeff 1 = 1 / 32 := by
  rw [bowlCoeff_succ 0]
  simp only [bowlCoeffSq, bowlCoeffCube, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    bowlCoeff_zero]
  norm_num

private lemma sum_inv_sq_le_two_sub (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℝ) ^ 2)⁻¹ ≤ 2 - ((m + 1 : ℝ))⁻¹ := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
    have hstep : ((m + 1 + 1 : ℝ) ^ 2)⁻¹ ≤ ((m + 1 : ℝ))⁻¹ - ((m + 1 + 1 : ℝ))⁻¹ := by
      have hdiff : ((m + 1 : ℝ))⁻¹ - ((m + 2 : ℝ))⁻¹ = ((m + 1 : ℝ) * (m + 2 : ℝ))⁻¹ := by
        field_simp; ring
      have hle : (m + 1 : ℝ) * (m + 2 : ℝ) ≤ (m + 2 : ℝ) ^ 2 := by nlinarith
      calc ((m + 1 + 1 : ℝ) ^ 2)⁻¹ = ((m + 2 : ℝ) ^ 2)⁻¹ := by ring_nf
        _ ≤ ((m + 1 : ℝ) * (m + 2 : ℝ))⁻¹ := inv_anti₀ (by positivity) hle
        _ = ((m + 1 : ℝ))⁻¹ - ((m + 2 : ℝ))⁻¹ := hdiff.symm
        _ = ((m + 1 : ℝ))⁻¹ - ((m + 1 + 1 : ℝ))⁻¹ := by ring_nf
    push_cast at ih ⊢
    linarith

private lemma sum_inv_sq_le_two (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have := sum_inv_sq_le_two_sub m
  have : (0 : ℝ) ≤ ((m + 1 : ℝ))⁻¹ := by positivity
  linarith

private lemma sum_antidiagonal_inv_sq_le (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal m,
      ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ ≤ 16 / ((m + 1 : ℝ) ^ 2) := by
  have hpt : ∀ p ∈ Finset.antidiagonal m,
      ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ ≤
        4 * ((m + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ +
        4 * ((m + 1 : ℝ) ^ 2)⁻¹ * ((p.1 + 1 : ℝ) ^ 2)⁻¹ := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have h1nn : (0 : ℝ) ≤ ((p.1 + 1 : ℝ) ^ 2)⁻¹ := by positivity
    have h2nn : (0 : ℝ) ≤ ((p.2 + 1 : ℝ) ^ 2)⁻¹ := by positivity
    have hMnn : (0 : ℝ) ≤ ((m + 1 : ℝ) ^ 2)⁻¹ := by positivity
    rcases le_or_gt m (2 * p.1) with hle | hgt
    · have hle_real : (m + 1 : ℝ) ≤ 2 * (p.1 + 1 : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ 2 * (p.1 + 1))
      have hsq : ((m + 1 : ℝ) ^ 2) ≤ 4 * (p.1 + 1 : ℝ) ^ 2 := by nlinarith
      have hinv : ((p.1 + 1 : ℝ) ^ 2)⁻¹ ≤ 4 * ((m + 1 : ℝ) ^ 2)⁻¹ := by
        rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have := mul_le_mul_of_nonneg_right hinv h2nn
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hMnn) h1nn]
    · have hle_real : (m + 1 : ℝ) ≤ 2 * (p.2 + 1 : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ 2 * (p.2 + 1))
      have hsq : ((m + 1 : ℝ) ^ 2) ≤ 4 * (p.2 + 1 : ℝ) ^ 2 := by nlinarith
      have hinv : ((p.2 + 1 : ℝ) ^ 2)⁻¹ ≤ 4 * ((m + 1 : ℝ) ^ 2)⁻¹ := by
        rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have := mul_le_mul_of_nonneg_left hinv h1nn
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hMnn) h2nn]
  have hsum1 : (∑ p ∈ Finset.antidiagonal m, ((p.1 + 1 : ℝ) ^ 2)⁻¹) =
      ∑ i ∈ Finset.range (m + 1), ((i + 1 : ℝ) ^ 2)⁻¹ := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ ((i + 1 : ℝ) ^ 2)⁻¹)]
  have hsum2 : (∑ p ∈ Finset.antidiagonal m, ((p.2 + 1 : ℝ) ^ 2)⁻¹) =
      ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℝ) ^ 2)⁻¹ := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ j ↦ ((j + 1 : ℝ) ^ 2)⁻¹),
      ← Finset.sum_range_reflect (fun j ↦ ((j + 1 : ℝ) ^ 2)⁻¹) (m + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show m - i = m + 1 - 1 - i by omega]
  calc ∑ p ∈ Finset.antidiagonal m, ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹
      ≤ ∑ p ∈ Finset.antidiagonal m,
          (4 * ((m + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ +
           4 * ((m + 1 : ℝ) ^ 2)⁻¹ * ((p.1 + 1 : ℝ) ^ 2)⁻¹) := Finset.sum_le_sum hpt
    _ = 4 * ((m + 1 : ℝ) ^ 2)⁻¹ * (∑ p ∈ Finset.antidiagonal m, ((p.2 + 1 : ℝ) ^ 2)⁻¹) +
          4 * ((m + 1 : ℝ) ^ 2)⁻¹ * (∑ p ∈ Finset.antidiagonal m, ((p.1 + 1 : ℝ) ^ 2)⁻¹) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 4 * ((m + 1 : ℝ) ^ 2)⁻¹ * 2 + 4 * ((m + 1 : ℝ) ^ 2)⁻¹ * 2 := by
        rw [hsum1, hsum2]
        have hM : (0 : ℝ) ≤ 4 * ((m + 1 : ℝ) ^ 2)⁻¹ := by positivity
        gcongr <;> exact sum_inv_sq_le_two m
    _ = 16 / ((m + 1 : ℝ) ^ 2) := by ring

private lemma abs_bowlCoeffSq_le {m : ℕ}
    (ih : ∀ k ≤ m, |bowlCoeff k| ≤ (1 / 2 : ℝ) * (32 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2)) :
    |bowlCoeffSq m| ≤ 4 * (32 : ℝ) ^ m / ((m + 1 : ℝ) ^ 2) := by
  calc |bowlCoeffSq m|
      ≤ ∑ p ∈ Finset.antidiagonal m, |bowlCoeff p.1 * bowlCoeff p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ Finset.antidiagonal m, |bowlCoeff p.1| * |bowlCoeff p.2| := by simp only [abs_mul]
    _ ≤ ∑ p ∈ Finset.antidiagonal m,
          ((1 / 2 : ℝ) * (32 : ℝ) ^ p.1 / ((p.1 + 1 : ℝ) ^ 2)) *
            ((1 / 2 : ℝ) * (32 : ℝ) ^ p.2 / ((p.2 + 1 : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        exact mul_le_mul (ih p.1 (by omega)) (ih p.2 (by omega)) (abs_nonneg _) (by positivity)
    _ = (1 / 4 : ℝ) * (32 : ℝ) ^ m *
          ∑ p ∈ Finset.antidiagonal m, ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        have hpow : (32 : ℝ) ^ p.1 * (32 : ℝ) ^ p.2 = (32 : ℝ) ^ m := by rw [← pow_add, hp]
        rw [div_eq_mul_inv, div_eq_mul_inv]
        linear_combination (1 / 4 : ℝ) * ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ * hpow
    _ ≤ (1 / 4 : ℝ) * (32 : ℝ) ^ m * (16 / ((m + 1 : ℝ) ^ 2)) := by
        gcongr; exact sum_antidiagonal_inv_sq_le m
    _ = 4 * (32 : ℝ) ^ m / ((m + 1 : ℝ) ^ 2) := by ring

private lemma abs_bowlCoeffCube_le {m : ℕ}
    (ih : ∀ k ≤ m, |bowlCoeff k| ≤ (1 / 2 : ℝ) * (32 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2)) :
    |bowlCoeffCube m| ≤ 32 * (32 : ℝ) ^ m / ((m + 1 : ℝ) ^ 2) := by
  calc |bowlCoeffCube m|
      ≤ ∑ p ∈ Finset.antidiagonal m, |bowlCoeffSq p.1 * bowlCoeff p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ Finset.antidiagonal m, |bowlCoeffSq p.1| * |bowlCoeff p.2| := by simp only [abs_mul]
    _ ≤ ∑ p ∈ Finset.antidiagonal m,
          (4 * (32 : ℝ) ^ p.1 / ((p.1 + 1 : ℝ) ^ 2)) *
            ((1 / 2 : ℝ) * (32 : ℝ) ^ p.2 / ((p.2 + 1 : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        exact mul_le_mul (abs_bowlCoeffSq_le fun k hk ↦ ih k (by omega)) (ih p.2 (by omega))
          (abs_nonneg _) (by positivity)
    _ = 2 * (32 : ℝ) ^ m *
          ∑ p ∈ Finset.antidiagonal m, ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        have hpow : (32 : ℝ) ^ p.1 * (32 : ℝ) ^ p.2 = (32 : ℝ) ^ m := by rw [← pow_add, hp]
        rw [div_eq_mul_inv, div_eq_mul_inv]
        linear_combination 2 * ((p.1 + 1 : ℝ) ^ 2)⁻¹ * ((p.2 + 1 : ℝ) ^ 2)⁻¹ * hpow
    _ ≤ 2 * (32 : ℝ) ^ m * (16 / ((m + 1 : ℝ) ^ 2)) := by
        gcongr; exact sum_antidiagonal_inv_sq_le m
    _ = 32 * (32 : ℝ) ^ m / ((m + 1 : ℝ) ^ 2) := by ring

private lemma abs_bowlCoeff_le (n : ℕ) :
    |bowlCoeff n| ≤ (1 / 2 : ℝ) * (32 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [bowlCoeff_zero]; norm_num
    · rcases m with _ | m'
      · rw [bowlCoeff_one]; norm_num
      · set m := m' + 1
        have ihm : ∀ k ≤ m, |bowlCoeff k| ≤ (1 / 2 : ℝ) * (32 : ℝ) ^ k / ((k + 1 : ℝ) ^ 2) :=
          fun k hk ↦ ih k (by omega)
        have hsq := abs_bowlCoeffSq_le ihm
        have hcube := abs_bowlCoeffCube_le ihm
        rw [bowlCoeff_succ m]
        have hden : (0 : ℝ) < 2 * (m + 2 : ℝ) := by positivity
        rw [abs_div, abs_of_pos hden]
        have hnum : |bowlCoeffSq m - bowlCoeffCube m| ≤
            36 * (32 : ℝ) ^ m / ((m + 1 : ℝ) ^ 2) := by
          calc |bowlCoeffSq m - bowlCoeffCube m|
              ≤ |bowlCoeffSq m| + |bowlCoeffCube m| := abs_sub _ _
            _ ≤ 4 * (32 : ℝ) ^ m / ((m + 1 : ℝ) ^ 2) +
                  32 * (32 : ℝ) ^ m / ((m + 1 : ℝ) ^ 2) := add_le_add hsq hcube
            _ = 36 * (32 : ℝ) ^ m / ((m + 1 : ℝ) ^ 2) := by ring
        have hdiv : |bowlCoeffSq m - bowlCoeffCube m| / (2 * (m + 2 : ℝ)) ≤
            18 * (32 : ℝ) ^ m / ((m + 1 : ℝ) ^ 2 * (m + 2 : ℝ)) := by
          rw [div_le_div_iff₀ hden (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hnum
            (by positivity : 0 ≤ (m + 1 : ℝ) ^ 2 * (m + 2 : ℝ))
          have hrhs : 36 * (32 : ℝ) ^ m / (m + 1 : ℝ) ^ 2 * ((m + 1 : ℝ) ^ 2 * (m + 2 : ℝ)) =
              18 * (32 : ℝ) ^ m * (2 * (m + 2 : ℝ)) := by
            have hne : (m + 1 : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [hne]; ring
          linarith
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have hpoly : 9 * ((m : ℝ) + 2) ≤ 8 * ((m : ℝ) + 1) ^ 2 := by nlinarith
        have hstep : 18 * (32 : ℝ) ^ m / ((m + 1 : ℝ) ^ 2 * (m + 2 : ℝ)) ≤
            (1 / 2 : ℝ) * (32 : ℝ) ^ (m + 1) / ((m + 2 : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity),
            show (32 : ℝ) ^ (m + 1) = 32 * (32 : ℝ) ^ m by ring]
          have : 18 * (32 : ℝ) ^ m * (m + 2 : ℝ) ^ 2 ≤
              (1 / 2 : ℝ) * (32 * (32 : ℝ) ^ m) * ((m + 1 : ℝ) ^ 2 * (m + 2 : ℝ)) ↔
              (32 : ℝ) ^ m * (m + 2 : ℝ) * (18 * (m + 2 : ℝ)) ≤
                (32 : ℝ) ^ m * (m + 2 : ℝ) * (16 * (m + 1 : ℝ) ^ 2) := by
            constructor <;> intro h <;> linarith
          rw [this]
          exact mul_le_mul_of_nonneg_left (by linarith [hpoly]) (by positivity)
        rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
        exact hdiv.trans hstep

private lemma abs_bowlCoeff_le_pow (n : ℕ) : |bowlCoeff n| ≤ (32 : ℝ) ^ n := by
  have h := abs_bowlCoeff_le n
  have hden : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hpow : (0 : ℝ) ≤ (32 : ℝ) ^ n := by positivity
  calc |bowlCoeff n| ≤ (1 / 2 : ℝ) * (32 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2) := h
    _ ≤ (1 / 2 : ℝ) * (32 : ℝ) ^ n / 1 := by gcongr
    _ ≤ (32 : ℝ) ^ n := by rw [div_one]; linarith

private lemma abs_bowlCoeff_succ_le (n : ℕ) : |bowlCoeff (n + 1)| ≤ 16 * (32 : ℝ) ^ n := by
  have h := abs_bowlCoeff_le (n + 1)
  have hden : (1 : ℝ) ≤ (n + 2 : ℝ) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring] at h
  calc |bowlCoeff (n + 1)| ≤ (1 / 2 : ℝ) * (32 : ℝ) ^ (n + 1) / ((n + 2 : ℝ) ^ 2) := h
    _ ≤ (1 / 2 : ℝ) * (32 : ℝ) ^ (n + 1) / 1 := by gcongr
    _ = 16 * (32 : ℝ) ^ n := by rw [div_one]; ring

private lemma norm_succ_bowlCoeff_mul_pow_le {y R : ℝ} (hy : |y| ≤ R) (n : ℕ) :
    ‖((n + 1 : ℕ) : ℝ) * bowlCoeff (n + 1) * y ^ n‖ ≤ 16 * (32 * R) ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
  have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (n + 2 : ℝ) ^ 2 := by
    rw [Nat.cast_succ]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hcb : |bowlCoeff (n + 1)| ≤ (1 / 2 : ℝ) * (32 : ℝ) ^ (n + 1) / ((n + 2 : ℝ) ^ 2) := by
    have h := abs_bowlCoeff_le (n + 1)
    rwa [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring] at h
  have h1 : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  have hR_nn : 0 ≤ R := (abs_nonneg y).trans hy
  calc |((n + 1 : ℕ) : ℝ)| * |bowlCoeff (n + 1)| * |y| ^ n
      ≤ ((n + 1 : ℕ) : ℝ) *
          ((1 / 2 : ℝ) * (32 : ℝ) ^ (n + 1) / ((n + 2 : ℝ) ^ 2)) * R ^ n := by rw [h1]; gcongr
    _ ≤ (n + 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) * (32 : ℝ) ^ (n + 1) / ((n + 2 : ℝ) ^ 2)) * R ^ n := by
        gcongr
    _ = 16 * (32 * R) ^ n := by
        have hne : (n + 2 : ℝ) ≠ 0 := by positivity
        field_simp [hne]; rw [mul_pow]; ring

/-- Local power series `g(s) = ∑' n, bowlCoeff n * s^n` representing `w(r)/r` in `s = r^2`. -/
private noncomputable def bowlSeries (s : ℝ) : ℝ :=
  ∑' n : ℕ, bowlCoeff n * s ^ n

private lemma summable_norm_bowlSeries {s : ℝ} (hs : |s| < 1 / 32) :
    Summable fun n : ℕ ↦ ‖bowlCoeff n * s ^ n‖ := by
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 32 * |s|) (by linarith)
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |bowlCoeff n| * |s| ^ n ≤ (32 : ℝ) ^ n * |s| ^ n := by gcongr; exact abs_bowlCoeff_le_pow n
    _ = (32 * |s|) ^ n := (mul_pow _ _ _).symm

private lemma summable_norm_bowlSeriesSq {s : ℝ} (hs : |s| < 1 / 32) :
    Summable fun n : ℕ ↦ ‖bowlCoeffSq n * s ^ n‖ := by
  have hgeom := (summable_geometric_of_lt_one (by positivity : 0 ≤
    32 * |s|) (by linarith)).mul_left 4
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hden : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsq : |bowlCoeffSq n| ≤ 4 * (32 : ℝ) ^ n := by
    calc |bowlCoeffSq n|
        ≤ 4 * (32 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2) := abs_bowlCoeffSq_le fun k _ ↦ abs_bowlCoeff_le k
      _ ≤ 4 * (32 : ℝ) ^ n / 1 := by gcongr
      _ = 4 * (32 : ℝ) ^ n := div_one _
  calc |bowlCoeffSq n| * |s| ^ n ≤ (4 * (32 : ℝ) ^ n) * |s| ^ n := by gcongr
    _ = 4 * (32 * |s|) ^ n := by rw [mul_pow]; ring

private noncomputable def bowlFMS : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ bowlCoeff

private lemma le_radius_bowlFMS : ((1 / 32 : ℝ≥0) : ℝ≥0∞) ≤ bowlFMS.radius := by
  refine FormalMultilinearSeries.le_radius_of_bound bowlFMS 1 fun n ↦ ?_
  rw [bowlFMS, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
    show ((1 / 32 : ℝ≥0) : ℝ) = (1 / 32 : ℝ) by norm_num]
  calc |bowlCoeff n| * (1 / 32 : ℝ) ^ n
      ≤ (32 : ℝ) ^ n * (1 / 32 : ℝ) ^ n := by gcongr; exact abs_bowlCoeff_le_pow n
    _ = (32 * (1 / 32 : ℝ)) ^ n := (mul_pow _ _ _).symm
    _ = 1 := by norm_num

private lemma bowlFMS_sum_eq (s : ℝ) : bowlFMS.sum s = bowlSeries s := by
  change FormalMultilinearSeries.ofScalarsSum bowlCoeff s = bowlSeries s
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  exact tsum_congr fun n ↦ by rw [smul_eq_mul, mul_comm]

private lemma contDiffOn_bowlSeries :
    ContDiffOn ℝ ∞ bowlSeries (Ioo (-(1 / 32 : ℝ)) (1 / 32)) := by
  have hpos : (0 : ℝ≥0∞) < ((1 / 32 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (by norm_num : (0 : ℝ≥0) < 1 / 32)
  have hfps : HasFPowerSeriesOnBall bowlSeries bowlFMS 0 ((1 / 32 : ℝ≥0) : ℝ≥0∞) := by
    have h := (bowlFMS.hasFPowerSeriesOnBall (hpos.trans_le le_radius_bowlFMS)).mono
      hpos le_radius_bowlFMS
    simpa [funext bowlFMS_sum_eq] using h
  have hana := hfps.analyticOnNhd
  have hball : Metric.eball (0 : ℝ) ((1 / 32 : ℝ≥0) : ℝ≥0∞) =
      Ioo (-(1 / 32 : ℝ)) (1 / 32) := by
    ext s
    simp only [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, mem_Ioo]
    rw [ENNReal.ofReal_lt_coe_iff (by norm_num), abs_lt]
    norm_num
  rw [hball] at hana
  exact hana.contDiffOn_of_completeSpace

private lemma bowlSeries_eq_half_add {s : ℝ} (hs : |s| < 1 / 32) :
    bowlSeries s = 1 / 2 + ∑' m : ℕ, bowlCoeff (m + 1) * s ^ (m + 1) := by
  rw [bowlSeries, (summable_norm_bowlSeries hs).of_norm.tsum_eq_zero_add,
    bowlCoeff_zero, pow_zero, mul_one]

private lemma summable_deriv_bowlSeries {s : ℝ} (hs : |s| < 1 / 32) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * bowlCoeff (n + 1) * s ^ n := by
  have hgeom := (summable_geometric_of_lt_one (by positivity : 0 ≤
    32 * |s|) (by linarith)).mul_left 16
  exact (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_succ_bowlCoeff_mul_pow_le le_rfl)).of_norm

private lemma summable_bowlSeriesCube {s : ℝ} (hs : |s| < 1 / 32) :
    Summable fun n : ℕ ↦ bowlCoeffCube n * s ^ n := by
  have hgeom := (summable_geometric_of_lt_one (by positivity : 0 ≤
    32 * |s|) (by linarith)).mul_left 32
  have hnorm : Summable fun n : ℕ ↦ ‖bowlCoeffCube n * s ^ n‖ := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hden : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hcb' : |bowlCoeffCube n| ≤ 32 * (32 : ℝ) ^ n := by
      calc |bowlCoeffCube n|
          ≤ 32 * (32 : ℝ) ^ n / ((n + 1 : ℝ) ^ 2) :=
            abs_bowlCoeffCube_le fun k _ ↦ abs_bowlCoeff_le k
        _ ≤ 32 * (32 : ℝ) ^ n / 1 := by gcongr
        _ = 32 * (32 : ℝ) ^ n := div_one _
    calc |bowlCoeffCube n| * |s| ^ n ≤ (32 * (32 : ℝ) ^ n) * |s| ^ n := by gcongr
      _ = 32 * (32 * |s|) ^ n := by rw [mul_pow]; ring
  exact hnorm.of_norm

private lemma bowlSeries_sq_eq {s : ℝ} (hs : |s| < 1 / 32) :
    bowlSeries s ^ 2 = ∑' n : ℕ, bowlCoeffSq n * s ^ n := by
  have hsum_c := summable_norm_bowlSeries hs
  rw [sq, bowlSeries, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_c hsum_c]
  refine tsum_congr fun n ↦ ?_
  rw [bowlCoeffSq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hpow : s ^ p.1 * s ^ p.2 = s ^ n := by rw [← pow_add, hp]
  linear_combination bowlCoeff p.1 * bowlCoeff p.2 * hpow

private lemma bowlSeries_cube_eq {s : ℝ} (hs : |s| < 1 / 32) :
    bowlSeries s ^ 2 * bowlSeries s = ∑' n : ℕ, bowlCoeffCube n * s ^ n := by
  have hsum_c := summable_norm_bowlSeries hs
  have hsum_sq := summable_norm_bowlSeriesSq hs
  rw [bowlSeries_sq_eq hs, bowlSeries,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_sq hsum_c]
  refine tsum_congr fun n ↦ ?_
  rw [bowlCoeffCube, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hpow : s ^ p.1 * s ^ p.2 = s ^ n := by rw [← pow_add, hp]
  linear_combination bowlCoeffSq p.1 * bowlCoeff p.2 * hpow

private lemma hasDerivAt_bowlSeries {s : ℝ} (hs : |s| < 1 / 32) :
    HasDerivAt bowlSeries
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * bowlCoeff (m + 1) * s ^ m) s := by
  let R : ℝ := (|s| + 1 / 32) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [abs_nonneg s]
  have hs_lt_R : |s| < R := by dsimp [R]; linarith
  have hR_lt : R < 1 / 32 := by dsimp [R]; linarith
  have hu := (summable_geometric_of_lt_one (by positivity : 0 ≤ 32 * R) (by linarith)).mul_left 16
  have hderiv : ∀ (m : ℕ) (y : ℝ), y ∈ Ioo (-R) R →
      HasDerivAt (fun z : ℝ ↦ bowlCoeff (m + 1) * z ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * bowlCoeff (m + 1) * y ^ m) y := fun m y _ ↦
    ((hasDerivAt_pow (m + 1) y).const_mul (bowlCoeff (m + 1))).congr_deriv (by push_cast; ring)
  have hbound : ∀ (m : ℕ) (y : ℝ), y ∈ Ioo (-R) R →
      ‖((m + 1 : ℕ) : ℝ) * bowlCoeff (m + 1) * y ^ m‖ ≤ 16 * (32 * R) ^ m :=
    fun m y hy ↦ norm_succ_bowlCoeff_mul_pow_le (abs_lt.mpr hy).le m
  have h0_sum : Summable fun m : ℕ ↦ bowlCoeff (m + 1) * (0 : ℝ) ^ (m + 1) := by
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]; exact summable_zero
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hderiv hbound
    ⟨by linarith, by linarith⟩ h0_sum (abs_lt.mp hs_lt_R)
  have hev : bowlSeries =ᶠ[𝓝 s] fun z : ℝ ↦ 1 / 2 + ∑' m : ℕ, bowlCoeff (m + 1) * z ^ (m + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs)] with z hz
    exact bowlSeries_eq_half_add (abs_lt.mpr hz)
  exact (htsum.const_add (1 / 2 : ℝ)).congr_of_eventuallyEq hev

private lemma bowlSeries_ode {s : ℝ} (hs : |s| < 1 / 32) :
    2 * s * deriv bowlSeries s + 2 * bowlSeries s =
      1 + s * bowlSeries s ^ 2 * (1 - bowlSeries s) := by
  rw [(hasDerivAt_bowlSeries hs).deriv]
  have hsum_sq := (summable_norm_bowlSeriesSq hs).of_norm
  have hsum_d := summable_deriv_bowlSeries hs
  have hsum_cube := summable_bowlSeriesCube hs
  have hcb_succ : Summable fun n : ℕ ↦ 2 * bowlCoeff (n + 1) * s ^ n := by
    have hgeom := (summable_geometric_of_lt_one (by positivity : 0 ≤
      32 * |s|) (by linarith)).mul_left 16
    have hnorm : Summable fun n : ℕ ↦ ‖bowlCoeff (n + 1) * s ^ n‖ := by
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc |bowlCoeff (n + 1)| * |s| ^ n ≤ (16 * (32 : ℝ) ^ n) * |s| ^ n := by
            gcongr; exact abs_bowlCoeff_succ_le n
        _ = 16 * (32 * |s|) ^ n := by rw [mul_pow]; ring
    simpa [mul_assoc] using hnorm.of_norm.mul_left 2
  have hlhs :
      2 * s * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * bowlCoeff (n + 1) * s ^ n) + 2 * bowlSeries s =
        1 + s * ∑' n : ℕ, 2 * ((n + 2 : ℕ) : ℝ) * bowlCoeff (n + 1) * s ^ n := by
    rw [bowlSeries_eq_half_add hs]
    have h1 : 2 * s * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * bowlCoeff (n + 1) * s ^ n) =
        s * ∑' n : ℕ, 2 * ((n + 1 : ℕ) : ℝ) * bowlCoeff (n + 1) * s ^ n := by
      rw [← tsum_mul_left, ← tsum_mul_left]; congr 1; ext n; ring
    have h2 : 2 * (1 / 2 + ∑' n : ℕ, bowlCoeff (n + 1) * s ^ (n + 1)) =
        1 + s * ∑' n : ℕ, 2 * bowlCoeff (n + 1) * s ^ n := by
      rw [mul_add, mul_one_div_cancel (by norm_num), ← tsum_mul_left, ← tsum_mul_left]
      congr 2; ext n; ring
    have ha : Summable fun n : ℕ ↦ 2 * ((n + 1 : ℕ) : ℝ) * bowlCoeff (n + 1) * s ^ n := by
      simpa [mul_assoc] using hsum_d.mul_left 2
    have hc : ∑' n : ℕ, 2 * ((n + 1 : ℕ) : ℝ) * bowlCoeff (n + 1) * s ^ n +
          ∑' n : ℕ, 2 * bowlCoeff (n + 1) * s ^ n =
        ∑' n : ℕ, 2 * ((n + 2 : ℕ) : ℝ) * bowlCoeff (n + 1) * s ^ n := by
      rw [← ha.tsum_add hcb_succ]; exact tsum_congr fun n ↦ by push_cast; ring
    rw [h1, h2]; linear_combination s * hc
  have hrhs :
      1 + s * bowlSeries s ^ 2 * (1 - bowlSeries s) =
        1 + s * ∑' n : ℕ, 2 * ((n + 2 : ℕ) : ℝ) * bowlCoeff (n + 1) * s ^ n := by
    have hmul : bowlSeries s ^ 2 * (1 - bowlSeries s) =
        ∑' n : ℕ, 2 * ((n + 2 : ℕ) : ℝ) * bowlCoeff (n + 1) * s ^ n := by
      rw [mul_one_sub, bowlSeries_cube_eq hs, bowlSeries_sq_eq hs, ← hsum_sq.tsum_sub hsum_cube]
      refine tsum_congr fun n ↦ ?_
      have hne : (2 * ((n + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hrec : 2 * ((n + 2 : ℕ) : ℝ) * bowlCoeff (n + 1) = bowlCoeffSq n - bowlCoeffCube n := by
        rw [bowlCoeff_succ n]; push_cast; field_simp
      rw [← sub_mul, ← hrec]
    rw [mul_assoc, hmul]
  rw [hlhs, hrhs]

private noncomputable def bowlRadius : ℝ := 1 / 200

private lemma bowlRadius_pos : 0 < bowlRadius := by dsimp [bowlRadius]; norm_num

private lemma bowlSeries_zero : bowlSeries 0 = 1 / 2 := by
  rw [bowlSeries_eq_half_add (by norm_num)]; simp

private lemma bowlSeries_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ bowlRadius ^ 2) :
    1 / 2 < bowlSeries s ∧ bowlSeries s < 1 := by
  have hs_le_40k : s ≤ 1 / 40000 := by
    have h : bowlRadius ^ 2 = (1 / 40000 : ℝ) := by dsimp [bowlRadius]; norm_num
    linarith
  have hs_abs : |s| < 1 / 32 := by rw [abs_of_pos hs0]; linarith
  have hsum1 : Summable fun m : ℕ ↦ bowlCoeff (m + 1) * s ^ (m + 1) := by
    have hgeom := (summable_geometric_of_lt_one (by positivity : 0 ≤ 32 * s)
      (by linarith)).mul_left (16 * s)
    have hnorm : Summable fun m : ℕ ↦ ‖bowlCoeff (m + 1) * s ^ (m + 1)‖ := by
      refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ', abs_of_pos hs0]
      calc |bowlCoeff (m + 1)| * (s * s ^ m)
          ≤ (16 * (32 : ℝ) ^ m) * (s * s ^ m) := by gcongr; exact abs_bowlCoeff_succ_le m
        _ = 16 * s * (32 * s) ^ m := by rw [mul_pow]; ring
    exact hnorm.of_norm
  have hsplit : bowlSeries s = 1 / 2 + s / 32 +
      ∑' m : ℕ, bowlCoeff (m + 2) * s ^ (m + 2) := by
    rw [bowlSeries_eq_half_add hs_abs, hsum1.tsum_eq_zero_add, pow_one, bowlCoeff_one]; ring
  have htail_bd : ∀ m : ℕ, ‖bowlCoeff (m + 2) * s ^ (m + 2)‖ ≤
      (512 / 9 : ℝ) * s ^ 2 * (1 / 2 : ℝ) ^ m := fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hs0]
    have hden : (9 : ℝ) ≤ (m + 3 : ℝ) ^ 2 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hcb : |bowlCoeff (m + 2)| ≤ (1 / 2 : ℝ) * (32 : ℝ) ^ (m + 2) / 9 := by
      have h := abs_bowlCoeff_le (m + 2)
      rw [show ((m + 2 : ℕ) : ℝ) + 1 = (m : ℝ) + 3 by push_cast; ring] at h
      exact h.trans (by gcongr)
    have h32s : (32 : ℝ) * s ≤ 1 / 2 := by linarith
    calc |bowlCoeff (m + 2)| * s ^ (m + 2)
        ≤ ((1 / 2 : ℝ) * (32 : ℝ) ^ (m + 2) / 9) * s ^ (m + 2) := by gcongr
      _ = (512 / 9 : ℝ) * s ^ 2 * (32 * s) ^ m := by rw [mul_pow]; ring
      _ ≤ (512 / 9 : ℝ) * s ^ 2 * (1 / 2 : ℝ) ^ m := by gcongr
  have hgeom := (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left ((512 / 9 : ℝ) * s ^ 2)
  have htail_norm := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_bd
  have htail_abs : |∑' m : ℕ, bowlCoeff (m + 2) * s ^ (m + 2)| ≤ s / 64 := by
    have h1 := norm_tsum_le_tsum_norm htail_norm
    have h2 := htail_norm.tsum_le_tsum htail_bd hgeom
    have h3 : ∑' m : ℕ, (512 / 9 : ℝ) * s ^ 2 * (1 / 2 : ℝ) ^ m = (1024 / 9 : ℝ) * s ^ 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring
    rw [Real.norm_eq_abs] at h1
    exact (h1.trans h2).trans (h3.symm ▸ (by nlinarith : (1024 / 9 : ℝ) * s ^ 2 ≤ s / 64))
  rw [hsplit]; have hab := abs_le.mp htail_abs; constructor <;> linarith

private noncomputable def bowlSlopeLoc (r : ℝ) : ℝ := r * bowlSeries (r ^ 2)

private lemma hasDerivAt_bowlSlopeLoc {r : ℝ} (hr : |r| < 1 / 6) :
    HasDerivAt bowlSlopeLoc ((1 + bowlSlopeLoc r ^ 2) * (1 - bowlSeries (r ^ 2))) r := by
  have hs : |r ^ 2| < 1 / 32 := by rw [abs_pow]; nlinarith [abs_nonneg r]
  have hgs : HasDerivAt bowlSeries (deriv bowlSeries (r ^ 2)) (r ^ 2) :=
    (hasDerivAt_bowlSeries hs).deriv ▸ hasDerivAt_bowlSeries hs
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * r) r :=
    (hasDerivAt_pow 2 r).congr_deriv (by norm_num)
  have hcomp : HasDerivAt (fun u : ℝ ↦ bowlSeries (u ^ 2))
      (deriv bowlSeries (r ^ 2) * (2 * r)) r :=
    HasDerivAt.comp (h := fun u : ℝ ↦ u ^ 2) r hgs hsq
  refine ((hasDerivAt_id r).mul hcomp).congr_deriv ?_
  have hode := bowlSeries_ode hs
  dsimp only [bowlSlopeLoc, id_eq]; linarith

private lemma contDiffOn_bowlSlopeLoc :
    ContDiffOn ℝ ∞ bowlSlopeLoc (Ioo (-(1 / 6 : ℝ)) (1 / 6)) := by
  have hmaps : MapsTo (fun r : ℝ ↦ r ^ 2) (Ioo (-(1 / 6 : ℝ)) (1 / 6))
      (Ioo (-(1 / 32 : ℝ)) (1 / 32)) := fun r hr ↦ by
    have ha : |r| < 1 / 6 := abs_lt.mpr hr
    exact ⟨by nlinarith [sq_nonneg r], by nlinarith [abs_nonneg r, sq_abs r]⟩
  exact contDiffOn_id.mul (contDiffOn_bowlSeries.comp (contDiff_id.pow 2).contDiffOn hmaps)

private noncomputable def bowlHeightLoc (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, bowlSeries t / 2

private lemma hasDerivAt_bowlHeightLoc {s : ℝ} (hs : |s| < 1 / 32) :
    HasDerivAt bowlHeightLoc (bowlSeries s / 2) s := by
  have hcont : ContinuousOn (fun t ↦ bowlSeries t / 2) (Ioo (-(1 / 32 : ℝ)) (1 / 32)) :=
    (contDiffOn_bowlSeries.div_const 2).continuousOn
  have hs_mem : s ∈ Ioo (-(1 / 32 : ℝ)) (1 / 32) := abs_lt.mp hs
  have huIcc : uIcc 0 s ⊆ Ioo (-(1 / 32 : ℝ)) (1 / 32) :=
    (convex_Ioo (-(1 / 32 : ℝ)) (1 / 32)).ordConnected.uIcc_subset (by norm_num) hs_mem
  have hnhds : Ioo (-(1 / 32 : ℝ)) (1 / 32) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs_mem
  have hmeas : StronglyMeasurableAtFilter (fun t ↦ bowlSeries t / 2)
      (𝓝 s) MeasureTheory.volume := by
    rw [← nhdsWithin_eq_nhds.mpr hnhds]
    exact hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioo s
  exact intervalIntegral.integral_hasDerivAt_right (hcont.mono huIcc).intervalIntegrable hmeas
    (hcont.continuousAt hnhds)

private lemma contDiffOn_bowlHeightLoc :
    ContDiffOn ℝ ∞ bowlHeightLoc (Ioo (-(1 / 32 : ℝ)) (1 / 32)) := by
  rw [contDiffOn_infty]
  intro n
  have hdiff : DifferentiableOn ℝ bowlHeightLoc (Ioo (-(1 / 32 : ℝ)) (1 / 32)) := fun s hs ↦
    (hasDerivAt_bowlHeightLoc (abs_lt.mpr hs)).differentiableAt.differentiableWithinAt
  rcases n with _ | k
  · exact contDiffOn_zero.mpr hdiff.continuousOn
  · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hdiff, by simp, ?_⟩
    have hderiv_eq : EqOn (deriv bowlHeightLoc) (fun s ↦ bowlSeries s / 2)
        (Ioo (-(1 / 32 : ℝ)) (1 / 32)) :=
      fun _ hs ↦ (hasDerivAt_bowlHeightLoc (abs_lt.mpr hs)).deriv
    exact ((contDiffOn_bowlSeries.div_const 2).of_le (WithTop.coe_le_coe.mpr le_top)).congr
      hderiv_eq

end LocalSeries

/-! ### 2. Global forward continuation in logarithmic coordinates -/

section GlobalContinuation

private lemma left_deriv_nonpos_of_isMinOn {f : ℝ → ℝ} {a b s d : ℝ}
    (hs : s ∈ Ioc a b) (hmin : IsMinOn f (Icc a b) s) (hd : HasDerivAt f d s) : d ≤ 0 := by
  have hmem : Ioo (a - s) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by linarith [hs.1])
  refine le_of_tendsto hd.tendsto_slope_zero_left ?_
  filter_upwards [hmem] with h hh
  have hle : f s ≤ f (s + h) := hmin ⟨by linarith [hh.1], by linarith [hh.2, hs.2]⟩
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh.2.le) (sub_nonneg.mpr hle)

private lemma left_deriv_nonneg_of_isMaxOn {f : ℝ → ℝ} {a b s d : ℝ}
    (hs : s ∈ Ioc a b) (hmax : IsMaxOn f (Icc a b) s) (hd : HasDerivAt f d s) : 0 ≤ d := by
  have hmin : IsMinOn (fun t ↦ -f t) (Icc a b) s := fun t ht ↦ neg_le_neg (hmax ht)
  linarith [left_deriv_nonpos_of_isMinOn hs hmin hd.neg]

private noncomputable def bowlT1 : ℝ := Real.log bowlRadius

private noncomputable def bowlQ1 : ℝ := bowlSeries (bowlRadius ^ 2)

private lemma bowlQ1_bounds : 1 / 2 < bowlQ1 ∧ bowlQ1 < 1 :=
  bowlSeries_bounds (pow_pos bowlRadius_pos 2) le_rfl

private noncomputable def clampUnit (q : ℝ) : ℝ := max 0 (min q 1)

private lemma lipschitzWith_clampUnit : LipschitzWith 1 clampUnit := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, clampUnit]
  have hmin : |min x 1 - min y 1| ≤ |x - y| := by
    rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy] <;>
      rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  rw [max_comm 0 (min x 1), max_comm 0 (min y 1)]
  exact (abs_max_sub_max_le_abs (min x 1) (min y 1) 0).trans hmin

private noncomputable def tauCap (T t : ℝ) : ℝ :=
  min (Real.exp (2 * t)) (Real.exp (2 * T))

private noncomputable def clampedField (T t q : ℝ) : ℝ :=
  1 - 2 * q + tauCap T t * (clampUnit q) ^ 2 * (1 - clampUnit q)

private lemma lipschitzWith_clampedField (T t : ℝ) :
    LipschitzWith (Real.toNNReal (2 + 5 * Real.exp (2 * T))) (clampedField T t) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro q₁ q₂
  let u₁ := clampUnit q₁; let u₂ := clampUnit q₂
  have hu_lip : |u₁ - u₂| ≤ |q₁ - q₂| := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
      (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_clampUnit) q₁ q₂
  have hu₁ : 0 ≤ u₁ ∧ u₁ ≤ 1 := ⟨le_max_left 0 _, max_le (by norm_num) (min_le_right q₁ 1)⟩
  have hu₂ : 0 ≤ u₂ ∧ u₂ ≤ 1 := ⟨le_max_left 0 _, max_le (by norm_num) (min_le_right q₂ 1)⟩
  have hpoly : |u₁ ^ 2 * (1 - u₁) - u₂ ^ 2 * (1 - u₂)| ≤ 5 * |u₁ - u₂| := by
    rw [show u₁ ^ 2 * (1 - u₁) - u₂ ^ 2 * (1 - u₂) =
        (u₁ - u₂) * ((u₁ + u₂) - (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)) by ring, abs_mul]
    have hbd : |(u₁ + u₂) - (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)| ≤ 5 := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith [abs_nonneg (u₁ - u₂)]
  have htau_nn : 0 ≤ tauCap T t := le_min (Real.exp_pos _).le (Real.exp_pos _).le
  have htau_le : tauCap T t ≤ Real.exp (2 * T) := min_le_right _ _
  rw [Real.dist_eq, Real.dist_eq,
    show clampedField T t q₁ - clampedField T t q₂ =
      -2 * (q₁ - q₂) + tauCap T t * (u₁ ^ 2 * (1 - u₁) - u₂ ^ 2 * (1 - u₂)) by
      dsimp [clampedField, u₁, u₂]; ring]
  calc |-2 * (q₁ - q₂) + tauCap T t * (u₁ ^ 2 * (1 - u₁) - u₂ ^ 2 * (1 - u₂))|
      ≤ |-2 * (q₁ - q₂)| + |tauCap T t * (u₁ ^ 2 * (1 - u₁) - u₂ ^ 2 * (1 - u₂))| :=
        abs_add_le _ _
    _ = 2 * |q₁ - q₂| + tauCap T t * |u₁ ^ 2 * (1 - u₁) - u₂ ^ 2 * (1 - u₂)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg htau_nn]; norm_num
    _ ≤ 2 * |q₁ - q₂| + Real.exp (2 * T) * (5 * |q₁ - q₂|) := by
        gcongr; exact hpoly.trans (mul_le_mul_of_nonneg_left hu_lip (by norm_num))
    _ = ((Real.toNNReal (2 + 5 * Real.exp (2 * T)) : ℝ≥0) : ℝ) * |q₁ - q₂| := by
        rw [Real.coe_toNNReal _ (by positivity)]; ring

private lemma continuous_clampedField (T q : ℝ) : Continuous (fun t ↦ clampedField T t q) := by
  dsimp [clampedField, tauCap]; fun_prop

private noncomputable def bowlFlow (T : ℝ) : ℝ → ℝ :=
  fun t ↦ _root_.ODE.timeDependentFlow (clampedField T) bowlT1 t bowlQ1

private lemma bowlFlow_init (T : ℝ) : bowlFlow T bowlT1 = bowlQ1 :=
  _root_.ODE.timeDependentFlow_self (clampedField T) bowlT1 bowlQ1

private lemma hasDerivAt_bowlFlow (T t : ℝ) :
    HasDerivAt (bowlFlow T) (clampedField T t (bowlFlow T t)) t :=
  _root_.ODE.hasDerivAt_timeDependentFlow (lipschitzWith_clampedField T)
    (continuous_clampedField T) bowlT1 bowlQ1 t

private lemma clampedField_pos_of_le_half {T s q : ℝ} (hq : q ≤ 1 / 2) :
    0 < clampedField T s q := by
  dsimp [clampedField, clampUnit]
  have htau : 0 < tauCap T s := lt_min (Real.exp_pos _) (Real.exp_pos _)
  rcases le_or_gt q 0 with hq0 | hq0
  · rw [min_eq_left (by linarith), max_eq_left hq0]; linarith
  · rw [min_eq_left (by linarith), max_eq_right hq0.le]
    rcases eq_or_lt_of_le hq with rfl | _
    · nlinarith
    · have h1q : 0 ≤ 1 - q := by linarith
      have : 0 ≤ q ^ 2 * (1 - q) := by positivity
      nlinarith

private lemma clampedField_neg_of_ge_one {T s q : ℝ} (hq : 1 ≤ q) : clampedField T s q < 0 := by
  dsimp [clampedField, clampUnit]; rw [min_eq_right hq, max_eq_right (by norm_num)]; linarith

private lemma bowlFlow_bounds {T t : ℝ} (ht : t ∈ Icc bowlT1 T) :
    1 / 2 < bowlFlow T t ∧ bowlFlow T t < 1 := by
  have hcont : ContinuousOn (bowlFlow T) (Icc bowlT1 t) :=
    fun s _ ↦ (hasDerivAt_bowlFlow T s).continuousAt.continuousWithinAt
  have hne : (Icc bowlT1 t).Nonempty := ⟨bowlT1, left_mem_Icc.mpr ht.1⟩
  constructor
  · by_contra hle; push Not at hle
    obtain ⟨s, hs_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
    have hs_le : bowlFlow T s ≤ 1 / 2 := (hs_min ⟨ht.1, le_rfl⟩).trans hle
    have hs_ne : s ≠ bowlT1 := by rintro rfl; linarith [bowlFlow_init T, bowlQ1_bounds.1]
    have hd := left_deriv_nonpos_of_isMinOn ⟨lt_of_le_of_ne hs_mem.1 hs_ne.symm, hs_mem.2⟩
      hs_min (hasDerivAt_bowlFlow T s)
    linarith [clampedField_pos_of_le_half (T := T) (s := s) hs_le]
  · by_contra hge; push Not at hge
    obtain ⟨s, hs_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
    have hs_ge : 1 ≤ bowlFlow T s := hge.trans (hs_max ⟨ht.1, le_rfl⟩)
    have hs_ne : s ≠ bowlT1 := by rintro rfl; linarith [bowlFlow_init T, bowlQ1_bounds.2]
    have hd := left_deriv_nonneg_of_isMaxOn ⟨lt_of_le_of_ne hs_mem.1 hs_ne.symm, hs_mem.2⟩
      hs_max (hasDerivAt_bowlFlow T s)
    linarith [clampedField_neg_of_ge_one (T := T) (s := s) hs_ge]

private lemma bowlFlow_agree {T₁ T₂ t : ℝ} (hT : T₁ ≤ T₂) (ht : t ∈ Icc bowlT1 T₁) :
    bowlFlow T₁ t = bowlFlow T₂ t := by
  have hcont₁ : ContinuousOn (bowlFlow T₁) (Icc bowlT1 T₁) :=
    fun s _ ↦ (hasDerivAt_bowlFlow T₁ s).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn (bowlFlow T₂) (Icc bowlT1 T₁) :=
    fun s _ ↦ (hasDerivAt_bowlFlow T₂ s).continuousAt.continuousWithinAt
  have hd₁ : ∀ s ∈ Ico bowlT1 T₁,
      HasDerivWithinAt (bowlFlow T₁) (clampedField T₁ s (bowlFlow T₁ s)) (Ici s) s :=
    fun s _ ↦ (hasDerivAt_bowlFlow T₁ s).hasDerivWithinAt
  have hd₂ : ∀ s ∈ Ico bowlT1 T₁,
      HasDerivWithinAt (bowlFlow T₂) (clampedField T₁ s (bowlFlow T₂ s)) (Ici s) s := by
    intro s hs
    have htau : tauCap T₂ s = tauCap T₁ s := by
      dsimp [tauCap]
      rw [min_eq_left (Real.exp_le_exp.mpr (by linarith [hs.2, hT])),
        min_eq_left (Real.exp_le_exp.mpr (by linarith [hs.2]))]
    rw [show clampedField T₁ s (bowlFlow T₂ s) = clampedField T₂ s (bowlFlow T₂ s) by
      dsimp [clampedField]; rw [htau]]
    exact (hasDerivAt_bowlFlow T₂ s).hasDerivWithinAt
  exact ODE_solution_unique (lipschitzWith_clampedField T₁) hcont₁ hd₁ hcont₂ hd₂
    (by rw [bowlFlow_init, bowlFlow_init]) ht

private noncomputable def bowlGlobalQ (t : ℝ) : ℝ :=
  bowlFlow (max t bowlT1) t

private lemma bowlGlobalQ_init : bowlGlobalQ bowlT1 = bowlQ1 := by
  dsimp [bowlGlobalQ]; rw [max_self, bowlFlow_init]

private lemma bowlGlobalQ_eqOn {T : ℝ} (_hT : bowlT1 ≤ T) :
    EqOn bowlGlobalQ (bowlFlow T) (Icc bowlT1 T) := fun t ht ↦ by
  dsimp [bowlGlobalQ]; rw [max_eq_left ht.1]; exact bowlFlow_agree ht.2 ⟨ht.1, le_rfl⟩

private lemma bowlGlobalQ_bounds {t : ℝ} (ht : bowlT1 ≤ t) :
    1 / 2 < bowlGlobalQ t ∧ bowlGlobalQ t < 1 := by
  simpa [bowlGlobalQ, max_eq_left ht] using bowlFlow_bounds (T := t) ⟨ht, le_rfl⟩

private lemma hasDerivWithinAt_bowlGlobalQ_Ici :
    HasDerivWithinAt bowlGlobalQ
      (1 - 2 * bowlGlobalQ bowlT1 +
        Real.exp (2 * bowlT1) * bowlGlobalQ bowlT1 ^ 2 * (1 - bowlGlobalQ bowlT1))
      (Ici bowlT1) bowlT1 := by
  let T : ℝ := bowlT1 + 1
  have hT : bowlT1 ≤ T := by dsimp [T]; linarith
  have hmem : Icc bowlT1 T ∈ 𝓝[Ici bowlT1] bowlT1 :=
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, show bowlT1 < T by dsimp [T]; linarith,
      fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
  have heq : EqOn bowlGlobalQ (bowlFlow T) (Icc bowlT1 T) := bowlGlobalQ_eqOn hT
  have hd := hasDerivAt_bowlFlow T bowlT1
  have hbd := bowlFlow_bounds (T := T) ⟨le_rfl, hT⟩
  have hcu : clampUnit (bowlFlow T bowlT1) = bowlFlow T bowlT1 := by
    dsimp [clampUnit]; rw [min_eq_left hbd.2.le, max_eq_right (by linarith [hbd.1])]
  have htau : tauCap T bowlT1 = Real.exp (2 * bowlT1) :=
    min_eq_left (Real.exp_le_exp.mpr (by dsimp [T]; linarith))
  have hfield : clampedField T bowlT1 (bowlFlow T bowlT1) =
      1 - 2 * bowlGlobalQ bowlT1 +
        Real.exp (2 * bowlT1) * bowlGlobalQ bowlT1 ^ 2 * (1 - bowlGlobalQ bowlT1) := by
    dsimp [clampedField]; rw [hcu, htau, heq ⟨le_rfl, hT⟩]
  rw [← hfield]
  exact ((hd.hasDerivWithinAt.mono (subset_univ _)).congr heq
    (heq ⟨le_rfl, hT⟩)).mono_of_mem_nhdsWithin hmem

private lemma hasDerivAt_bowlGlobalQ {t : ℝ} (ht : bowlT1 < t) :
    HasDerivAt bowlGlobalQ
      (1 - 2 * bowlGlobalQ t + Real.exp (2 * t) * bowlGlobalQ t ^ 2 * (1 - bowlGlobalQ t)) t := by
  let T : ℝ := t + 1
  have hT : bowlT1 ≤ T := by dsimp [T]; linarith
  have hnhds : Ioo bowlT1 T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht, by dsimp [T]; linarith⟩
  have hev : bowlGlobalQ =ᶠ[𝓝 t] bowlFlow T := by
    filter_upwards [hnhds] with s hs
    exact bowlGlobalQ_eqOn hT ⟨hs.1.le, hs.2.le⟩
  have hd := (hasDerivAt_bowlFlow T t).congr_of_eventuallyEq hev
  have hbd := bowlGlobalQ_bounds ht.le
  have hflow_eq : bowlFlow T t = bowlGlobalQ t :=
    (bowlGlobalQ_eqOn hT ⟨ht.le, by dsimp [T]; linarith⟩).symm
  have hcu : clampUnit (bowlGlobalQ t) = bowlGlobalQ t := by
    dsimp [clampUnit]; rw [min_eq_left hbd.2.le, max_eq_right (by linarith [hbd.1])]
  have htau : tauCap T t = Real.exp (2 * t) :=
    min_eq_left (Real.exp_le_exp.mpr (by dsimp [T]; linarith))
  refine hd.congr_deriv ?_
  dsimp [clampedField]; rw [hflow_eq, hcu, htau]

end GlobalContinuation

/-! ### 3. Global radial bowl slope `w` -/

section Slope

private noncomputable def radialBowlSlopePos (r : ℝ) : ℝ :=
  if r ≤ bowlRadius then bowlSlopeLoc r else r * bowlGlobalQ (Real.log r)

/-- Canonical odd `C^∞` radial bowl soliton slope `w : ℝ → ℝ` solving
`w'(r) = (1 + w(r)^2)(1 - w(r)/r)` for `r > 0` with `w(0) = 0`. -/
noncomputable def radialBowlSlope (r : ℝ) : ℝ :=
  if 0 < r then radialBowlSlopePos r
  else if r < 0 then -radialBowlSlopePos (-r)
  else 0

@[simp]
theorem radialBowlSlope_zero : radialBowlSlope 0 = 0 := by
  simp [radialBowlSlope]

@[simp]
theorem radialBowlSlope_neg (r : ℝ) : radialBowlSlope (-r) = -radialBowlSlope r := by
  dsimp [radialBowlSlope]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp [hr, show 0 < -r by linarith, show ¬ (0 < r) by linarith]
  · simp
  · simp [hr, show ¬ (0 < -r) by linarith, show -r < 0 by linarith]

private lemma radialBowlSlope_eqOn_loc :
    EqOn radialBowlSlope bowlSlopeLoc (Icc (-bowlRadius) bowlRadius) := fun r hr ↦ by
  rcases lt_trichotomy r 0 with h | rfl | h
  · have hle : -r ≤ bowlRadius := by linarith [hr.1]
    simp only [radialBowlSlope, show ¬ (0 < r) by linarith, ↓reduceIte, h, radialBowlSlopePos,
      hle, bowlSlopeLoc]
    ring
  · simp [radialBowlSlope_zero, bowlSlopeLoc]
  · simp only [radialBowlSlope, h, ↓reduceIte, radialBowlSlopePos, hr.2]

private lemma radialBowlSlope_eq_pos {r : ℝ} (hr : bowlRadius ≤ r) :
    radialBowlSlope r = r * bowlGlobalQ (Real.log r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le bowlRadius_pos hr
  dsimp [radialBowlSlope, radialBowlSlopePos]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_pos h]
  split_ifs with hle
  · have heq : r = bowlRadius := le_antisymm hle hr
    subst heq; rw [← bowlT1, bowlGlobalQ_init]; rfl
  · rfl

private lemma hasDerivWithinAt_log_mul_bowlGlobalQ :
    HasDerivWithinAt (fun u : ℝ ↦ u * bowlGlobalQ (Real.log u))
      ((1 + (bowlRadius * bowlGlobalQ bowlT1) ^ 2) * (1 - bowlGlobalQ bowlT1))
      (Ici bowlRadius) bowlRadius := by
  have hmaps : MapsTo Real.log (Ici bowlRadius) (Ici bowlT1) := fun _ hu ↦
    Real.log_le_log bowlRadius_pos hu
  have hcomp : HasDerivWithinAt (fun u : ℝ ↦ bowlGlobalQ (Real.log u))
      ((1 - 2 * bowlGlobalQ bowlT1 +
          Real.exp (2 * bowlT1) * bowlGlobalQ bowlT1 ^ 2 * (1 - bowlGlobalQ bowlT1)) *
        bowlRadius⁻¹) (Ici bowlRadius) bowlRadius :=
    hasDerivWithinAt_bowlGlobalQ_Ici.comp bowlRadius
      (Real.hasDerivAt_log bowlRadius_pos.ne').hasDerivWithinAt hmaps
  have hprod : HasDerivWithinAt (fun u : ℝ ↦ u * bowlGlobalQ (Real.log u))
      (1 * bowlGlobalQ (Real.log bowlRadius) +
        bowlRadius *
          ((1 - 2 * bowlGlobalQ bowlT1 +
              Real.exp (2 * bowlT1) * bowlGlobalQ bowlT1 ^ 2 * (1 - bowlGlobalQ bowlT1)) *
            bowlRadius⁻¹))
      (Ici bowlRadius) bowlRadius :=
    (hasDerivWithinAt_id bowlRadius (Ici bowlRadius)).mul hcomp
  refine hprod.congr_deriv ?_
  have hexp : Real.exp (2 * bowlT1) = bowlRadius ^ 2 := by
    rw [show 2 * bowlT1 = bowlT1 + bowlT1 by ring, Real.exp_add]
    dsimp [bowlT1]
    rw [Real.exp_log bowlRadius_pos]; ring
  have hne : bowlRadius ≠ 0 := bowlRadius_pos.ne'
  rw [← bowlT1, hexp]
  field_simp [hne]; ring

/-- `radialBowlSlope` satisfies the regular-singular bowl soliton ODE for every `r > 0`. -/
theorem hasDerivAt_radialBowlSlope_pos {r : ℝ} (hr : 0 < r) :
    HasDerivAt radialBowlSlope
      ((1 + radialBowlSlope r ^ 2) * (1 - radialBowlSlope r / r)) r := by
  rcases lt_trichotomy r bowlRadius with hlt | rfl | hgt
  · have hnhds : Ioo (-bowlRadius) bowlRadius ∈ 𝓝 r :=
      isOpen_Ioo.mem_nhds ⟨by linarith [bowlRadius_pos], hlt⟩
    have hev : radialBowlSlope =ᶠ[𝓝 r] bowlSlopeLoc := by
      filter_upwards [hnhds] with u hu
      exact radialBowlSlope_eqOn_loc ⟨hu.1.le, hu.2.le⟩
    have hloc_abs : |r| < 1 / 6 := by rw [abs_of_pos hr]; dsimp [bowlRadius] at hlt; linarith
    have hd := (hasDerivAt_bowlSlopeLoc hloc_abs).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    rw [radialBowlSlope_eqOn_loc ⟨by linarith [bowlRadius_pos], hlt.le⟩]
    dsimp [bowlSlopeLoc]; field_simp [hr.ne']
  · have hle_mem : Icc (-bowlRadius) bowlRadius ∈ 𝓝[Iic bowlRadius] bowlRadius :=
      mem_nhdsWithin.mpr ⟨Ioi (-bowlRadius), isOpen_Ioi,
        show -bowlRadius < bowlRadius by linarith [bowlRadius_pos],
        fun _ hu ↦ ⟨hu.1.le, hu.2⟩⟩
    have hloc_abs : |bowlRadius| < 1 / 6 := by
      rw [abs_of_pos bowlRadius_pos]; dsimp [bowlRadius]; norm_num
    have hdL : HasDerivWithinAt radialBowlSlope
        ((1 + bowlSlopeLoc bowlRadius ^ 2) * (1 - bowlSeries (bowlRadius ^ 2)))
        (Iic bowlRadius) bowlRadius :=
      (((hasDerivAt_bowlSlopeLoc hloc_abs).hasDerivWithinAt.mono (subset_univ _)).congr
        radialBowlSlope_eqOn_loc
        (radialBowlSlope_eqOn_loc ⟨by linarith [bowlRadius_pos], le_rfl⟩)).mono_of_mem_nhdsWithin
        hle_mem
    have hdR : HasDerivWithinAt radialBowlSlope
        ((1 + bowlSlopeLoc bowlRadius ^ 2) * (1 - bowlSeries (bowlRadius ^ 2)))
        (Ici bowlRadius) bowlRadius := by
      refine (hasDerivWithinAt_log_mul_bowlGlobalQ.congr
        (fun _ hu ↦ radialBowlSlope_eq_pos hu) (radialBowlSlope_eq_pos le_rfl)).congr_deriv ?_
      rw [bowlGlobalQ_init]; rfl
    have hdU := hdL.union hdR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hdU
    refine hdU.congr_deriv ?_
    rw [radialBowlSlope_eqOn_loc ⟨by linarith [bowlRadius_pos], le_rfl⟩]
    dsimp [bowlSlopeLoc]; field_simp [bowlRadius_pos.ne']
  · have hnhds : Ioi bowlRadius ∈ 𝓝 r := isOpen_Ioi.mem_nhds hgt
    have hev : radialBowlSlope =ᶠ[𝓝 r] (fun u : ℝ ↦ u * bowlGlobalQ (Real.log u)) := by
      filter_upwards [hnhds] with u hu
      exact radialBowlSlope_eq_pos (le_of_lt hu)
    have hcomp := (hasDerivAt_bowlGlobalQ (Real.log_lt_log bowlRadius_pos hgt)).comp r
      (Real.hasDerivAt_log hr.ne')
    have hprod : HasDerivAt (fun u : ℝ ↦ u * bowlGlobalQ (Real.log u))
        (1 * bowlGlobalQ (Real.log r) +
          r * ((1 - 2 * bowlGlobalQ (Real.log r) +
              Real.exp (2 * Real.log r) * bowlGlobalQ (Real.log r) ^ 2 *
                (1 - bowlGlobalQ (Real.log r))) * r⁻¹)) r :=
      (hasDerivAt_id r).mul hcomp
    have hd := hprod.congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    rw [radialBowlSlope_eq_pos hgt.le]
    have hexp : Real.exp (2 * Real.log r) = r ^ 2 := by
      rw [show 2 * Real.log r = Real.log r + Real.log r by ring, Real.exp_add, Real.exp_log hr]
      ring
    rw [hexp]; field_simp [hr.ne']; ring

/-- At the origin, `radialBowlSlope` has derivative `1 / 2`. -/
theorem hasDerivAt_radialBowlSlope_zero : HasDerivAt radialBowlSlope (1 / 2) 0 := by
  have hnhds : Ioo (-bowlRadius) bowlRadius ∈ 𝓝 (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [bowlRadius_pos], bowlRadius_pos⟩
  have hev : radialBowlSlope =ᶠ[𝓝 (0 : ℝ)] bowlSlopeLoc := by
    filter_upwards [hnhds] with u hu
    exact radialBowlSlope_eqOn_loc ⟨hu.1.le, hu.2.le⟩
  have hd := (hasDerivAt_bowlSlopeLoc (by norm_num : |(0 : ℝ)| < 1 / 6)).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  simp only [bowlSlopeLoc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero, bowlSeries_zero, one_mul]
  norm_num

/-- Strict lower linear bound `r / 2 < radialBowlSlope r` for all `r > 0`. -/
theorem radialBowlSlope_gt_half_mul {r : ℝ} (hr : 0 < r) : r / 2 < radialBowlSlope r := by
  rcases le_or_gt r bowlRadius with hle | hgt
  · rw [radialBowlSlope_eqOn_loc ⟨by linarith [bowlRadius_pos], hle⟩]
    have hbd := bowlSeries_bounds (pow_pos hr 2) (by nlinarith)
    dsimp [bowlSlopeLoc]; nlinarith
  · rw [radialBowlSlope_eq_pos hgt.le]
    have hbd := bowlGlobalQ_bounds (Real.log_le_log bowlRadius_pos hgt.le)
    nlinarith

/-- Strict upper linear bound `radialBowlSlope r < r` for all `r > 0`. -/
theorem radialBowlSlope_lt_self {r : ℝ} (hr : 0 < r) : radialBowlSlope r < r := by
  rcases le_or_gt r bowlRadius with hle | hgt
  · rw [radialBowlSlope_eqOn_loc ⟨by linarith [bowlRadius_pos], hle⟩]
    have hbd := bowlSeries_bounds (pow_pos hr 2) (by nlinarith)
    dsimp [bowlSlopeLoc]; nlinarith
  · rw [radialBowlSlope_eq_pos hgt.le]
    have hbd := bowlGlobalQ_bounds (Real.log_le_log bowlRadius_pos hgt.le)
    nlinarith

private lemma contDiffOn_radialBowlSlope_Ioi :
    ContDiffOn ℝ ∞ radialBowlSlope (Ioi (0 : ℝ)) := by
  rw [contDiffOn_infty]
  intro k
  have hdiff : DifferentiableOn ℝ radialBowlSlope (Ioi (0 : ℝ)) := fun r hr ↦
    (hasDerivAt_radialBowlSlope_pos hr).differentiableAt.differentiableWithinAt
  induction k with
  | zero => exact contDiffOn_zero.mpr hdiff.continuousOn
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hdiff, by simp, ?_⟩
    have hderiv_eq : EqOn (deriv radialBowlSlope)
        (fun r : ℝ ↦ (1 + radialBowlSlope r ^ 2) * (1 - radialBowlSlope r / r)) (Ioi 0) :=
      fun _ hr ↦ (hasDerivAt_radialBowlSlope_pos hr).deriv
    have hinv : ContDiffOn ℝ k (fun r : ℝ ↦ radialBowlSlope r / r) (Ioi (0 : ℝ)) :=
      ih.div contDiff_id.contDiffOn fun _ hr ↦ ne_of_gt hr
    exact ((contDiffOn_const.add (ih.pow 2)).mul (contDiffOn_const.sub hinv)).congr hderiv_eq

/-- Global `C^∞` smoothness of `radialBowlSlope` on `ℝ`. -/
theorem contDiff_radialBowlSlope : ContDiff ℝ ∞ radialBowlSlope := by
  rw [← contDiffOn_univ]
  refine contDiffOn_of_locally_contDiffOn fun r _ ↦ ?_
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · refine ⟨Iio 0, isOpen_Iio, hr, ?_⟩
    have heq : EqOn radialBowlSlope (fun u : ℝ ↦ -radialBowlSlope (-u)) (univ ∩ Iio 0) :=
      fun u _ ↦ by rw [← neg_neg u, radialBowlSlope_neg, neg_neg]
    exact ((contDiffOn_radialBowlSlope_Ioi.comp contDiff_neg.contDiffOn
      (fun u hu ↦ by simpa using hu.2)).neg).congr heq
  · refine ⟨Ioo (-bowlRadius) bowlRadius, isOpen_Ioo,
      ⟨by linarith [bowlRadius_pos], bowlRadius_pos⟩, ?_⟩
    have hsub : univ ∩ Ioo (-bowlRadius) bowlRadius ⊆ Ioo (-(1 / 6 : ℝ)) (1 / 6) := by
      intro u hu; dsimp [bowlRadius] at hu; exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
    exact (contDiffOn_bowlSlopeLoc.mono hsub).congr
      (fun _ hu ↦ radialBowlSlope_eqOn_loc ⟨hu.2.1.le, hu.2.2.le⟩)
  · exact ⟨Ioi 0, isOpen_Ioi, hr, contDiffOn_radialBowlSlope_Ioi.mono inter_subset_right⟩

/-- Global strict monotonicity: `0 < deriv radialBowlSlope r` for all `r : ℝ`. -/
theorem deriv_radialBowlSlope_pos (r : ℝ) : 0 < deriv radialBowlSlope r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hneg : 0 < -r := by linarith
    have hcomp := (hasDerivAt_radialBowlSlope_pos hneg).comp r (hasDerivAt_neg r)
    have hfun : HasDerivAt (fun u : ℝ ↦ -radialBowlSlope (-u))
        ((1 + radialBowlSlope (-r) ^ 2) * (1 - radialBowlSlope (-r) / (-r))) r := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -(radialBowlSlope (-u)))
          (-((1 + radialBowlSlope (-r) ^ 2) * (1 - radialBowlSlope (-r) / (-r)) * (-1))) r :=
        hcomp.neg
      exact h1.congr_deriv (by ring)
    have hcongr : HasDerivAt radialBowlSlope
        ((1 + radialBowlSlope (-r) ^ 2) * (1 - radialBowlSlope (-r) / (-r))) r :=
      hfun.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
        rw [← neg_neg u, radialBowlSlope_neg, neg_neg])
    rw [hcongr.deriv]
    have hdiv : radialBowlSlope (-r) / (-r) < 1 :=
      (div_lt_one hneg).mpr (radialBowlSlope_lt_self hneg)
    nlinarith [sq_nonneg (radialBowlSlope (-r))]
  · rw [hasDerivAt_radialBowlSlope_zero.deriv]; norm_num
  · rw [(hasDerivAt_radialBowlSlope_pos hr).deriv]
    have hdiv : radialBowlSlope r / r < 1 := (div_lt_one hr).mpr (radialBowlSlope_lt_self hr)
    nlinarith [sq_nonneg (radialBowlSlope r)]

end Slope

/-! ### 4. Height profile, even potential, quadratic bounds, and asymptotics -/

section Height

/-- Canonical even `C^∞` radial bowl soliton height profile `φ(r) = ∫ s in 0..r, w(s)`. -/
noncomputable def radialBowlHeight (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, radialBowlSlope s

@[simp]
theorem radialBowlHeight_zero : radialBowlHeight 0 = 0 := by
  simp [radialBowlHeight]

/-- Exact derivative `HasDerivAt radialBowlHeight (radialBowlSlope r) r` at every `r : ℝ`. -/
theorem hasDerivAt_radialBowlHeight (r : ℝ) :
    HasDerivAt radialBowlHeight (radialBowlSlope r) r := by
  have hcont : Continuous radialBowlSlope := contDiff_radialBowlSlope.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
    (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 r)) hcont.continuousAt

@[simp]
theorem radialBowlHeight_neg (r : ℝ) : radialBowlHeight (-r) = radialBowlHeight r := by
  let F : ℝ → ℝ := fun u ↦ radialBowlHeight (-u) - radialBowlHeight u
  have hFd : ∀ u : ℝ, HasDerivAt F 0 u := fun u ↦ by
    have hd1 : HasDerivAt (fun t ↦ radialBowlHeight (-t)) (-radialBowlSlope (-u)) u :=
      ((hasDerivAt_radialBowlHeight (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
    refine (hd1.sub (hasDerivAt_radialBowlHeight u)).congr_deriv ?_
    rw [radialBowlSlope_neg]; ring
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hFd u).differentiableAt)
    (fun u ↦ (hFd u).deriv) r 0
  have hF0 : F 0 = 0 := by simp [F]
  linarith [hconst, hF0]

/-- Global `C^∞` smoothness of `radialBowlHeight` on `ℝ`. -/
theorem contDiff_radialBowlHeight : ContDiff ℝ ∞ radialBowlHeight := by
  rw [contDiff_infty]
  intro n
  rcases n with _ | k
  · exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun r ↦
      (hasDerivAt_radialBowlHeight r).continuousAt)
  · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hasDerivAt_radialBowlHeight r).differentiableAt, by simp, ?_⟩
    have hderiv_eq : deriv radialBowlHeight = radialBowlSlope :=
      funext fun r ↦ (hasDerivAt_radialBowlHeight r).deriv
    rw [hderiv_eq]
    exact contDiff_radialBowlSlope.of_le (WithTop.coe_le_coe.mpr le_top)

/-- Even-variable height potential `ψ(s)` satisfying `radialBowlHeight r = ψ(r^2)`. -/
noncomputable def radialBowlHeightEven (s : ℝ) : ℝ :=
  if 0 < s then radialBowlHeight (Real.sqrt s) else bowlHeightLoc s

private lemma radialBowlHeightEven_eqOn_loc :
    EqOn radialBowlHeightEven bowlHeightLoc (Ioo (-(1 / 1200 : ℝ)) (1 / 40000)) := fun s hs ↦ by
  rcases le_or_gt s 0 with hs0 | hs0
  · simp [radialBowlHeightEven, show ¬ (0 < s) by linarith]
  · simp only [radialBowlHeightEven, hs0, ↓reduceIte]
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    have hsqrt_le : Real.sqrt s ≤ bowlRadius := by
      rw [Real.sqrt_le_iff]
      exact ⟨bowlRadius_pos.le, by
        have : bowlRadius ^ 2 = (1 / 40000 : ℝ) := by dsimp [bowlRadius]; norm_num
        linarith [hs.2]⟩
    have hd_comp : ∀ u ∈ uIcc 0 (Real.sqrt s),
        HasDerivAt (fun x : ℝ ↦ bowlHeightLoc (x ^ 2)) (radialBowlSlope u) u := fun u hu ↦ by
      rw [uIcc_of_le hsqrt_pos.le] at hu
      have hu_abs : |u ^ 2| < 1 / 32 := by
        rw [abs_of_nonneg (sq_nonneg u)]
        have : u ^ 2 ≤ s := by nlinarith [hu.1, hu.2, Real.sq_sqrt hs0.le]
        linarith [hs.2]
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
        (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
      have hcomp : HasDerivAt (fun x : ℝ ↦ bowlHeightLoc (x ^ 2))
          (bowlSeries (u ^ 2) / 2 * (2 * u)) u :=
        HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) u (hasDerivAt_bowlHeightLoc hu_abs) hsq
      refine hcomp.congr_deriv ?_
      rw [radialBowlSlope_eqOn_loc ⟨by linarith [hu.1, bowlRadius_pos], hu.2.trans hsqrt_le⟩]
      dsimp [bowlSlopeLoc]; ring
    have hint : radialBowlHeight (Real.sqrt s) =
        bowlHeightLoc ((Real.sqrt s) ^ 2) - bowlHeightLoc (0 ^ 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd_comp
        contDiff_radialBowlSlope.continuous.continuousOn.intervalIntegrable
    rw [hint, Real.sq_sqrt hs0.le]; simp [bowlHeightLoc]

/-- Smooth square-variable representation of `radialBowlHeight` on `(-δ, ∞)` with
`HasDerivAt radialBowlHeightEven (1 / 4) 0`. -/
theorem exists_pos_contDiffOn_radialBowlHeightEven :
    ∃ δ : ℝ, 0 < δ ∧
      ContDiffOn ℝ ∞ radialBowlHeightEven (Ioi (-δ)) ∧
      (∀ r : ℝ, radialBowlHeight r = radialBowlHeightEven (r ^ 2)) ∧
      HasDerivAt radialBowlHeightEven (1 / 4) 0 := by
  refine ⟨1 / 1200, by norm_num, ?_, ?_, ?_⟩
  · have hcd_loc : ContDiffOn ℝ ∞ radialBowlHeightEven (Ioo (-(1 / 1200 : ℝ)) (1 / 40000)) :=
      (contDiffOn_bowlHeightLoc.mono (fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)).congr
        radialBowlHeightEven_eqOn_loc
    have hcd_pos : ContDiffOn ℝ ∞ radialBowlHeightEven (Ioi (0 : ℝ)) := by
      have heq : EqOn radialBowlHeightEven (fun s : ℝ ↦ radialBowlHeight (Real.sqrt s)) (Ioi 0) :=
        fun _ hs ↦ by simp [radialBowlHeightEven, mem_Ioi.mp hs]
      exact (contDiff_radialBowlHeight.comp_contDiffOn
        (contDiffOn_id.sqrt fun _ hs ↦ ne_of_gt hs)).congr heq
    refine contDiffOn_of_locally_contDiffOn fun s hs ↦ ?_
    rcases le_or_gt s 0 with hs0 | hs0
    · exact ⟨Ioo (-(1 / 1200 : ℝ)) (1 / 40000), isOpen_Ioo, ⟨hs, by linarith⟩,
        hcd_loc.mono inter_subset_right⟩
    · exact ⟨Ioi (0 : ℝ), isOpen_Ioi, hs0, hcd_pos.mono inter_subset_right⟩
  · intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [radialBowlHeightEven, bowlHeightLoc]
    · have hsq_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
      simp only [radialBowlHeightEven, hsq_pos, ↓reduceIte, Real.sqrt_sq_eq_abs]
      rcases abs_choice r with h | h <;> simp [h]
  · have hnhds : Ioo (-(1 / 1200 : ℝ)) (1 / 40000) ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds (by norm_num)
    have hev : radialBowlHeightEven =ᶠ[𝓝 (0 : ℝ)] bowlHeightLoc := by
      filter_upwards [hnhds] with s hs; exact radialBowlHeightEven_eqOn_loc hs
    have hd := (hasDerivAt_bowlHeightLoc (by norm_num : |(0 : ℝ)| < 1 / 32)).congr_of_eventuallyEq
      hev
    refine hd.congr_deriv ?_; rw [bowlSeries_zero]; norm_num

/-- Quadratic lower bound `r^2 / 4 ≤ radialBowlHeight r` for all `r ≥ 0`. -/
theorem radialBowlHeight_lower_quad {r : ℝ} (hr : 0 ≤ r) : r ^ 2 / 4 ≤ radialBowlHeight r := by
  have hint : ∫ s in (0 : ℝ)..r, s / 2 = r ^ 2 / 4 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) r, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 4) (s / 2) s := fun s _ ↦
      ((hasDerivAt_pow 2 s).div_const 4).congr_deriv (by norm_num; ring)
    linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.div_const 2).intervalIntegrable 0 r)]
  rw [← hint, radialBowlHeight]
  refine intervalIntegral.integral_mono_on hr ((continuous_id.div_const 2).intervalIntegrable 0 r)
    (contDiff_radialBowlSlope.continuous.intervalIntegrable 0 r) fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp [radialBowlSlope_zero]
  · exact (radialBowlSlope_gt_half_mul hs_pos).le

/-- Quadratic upper bound `radialBowlHeight r ≤ r^2 / 2` for all `r ≥ 0`. -/
theorem radialBowlHeight_upper_quad {r : ℝ} (hr : 0 ≤ r) : radialBowlHeight r ≤ r ^ 2 / 2 := by
  have hint : ∫ s in (0 : ℝ)..r, s = r ^ 2 / 2 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) r, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := fun s _ ↦
      ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by norm_num)
    linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_id.intervalIntegrable 0 r)]
  rw [← hint, radialBowlHeight]
  refine intervalIntegral.integral_mono_on hr
    (contDiff_radialBowlSlope.continuous.intervalIntegrable 0 r)
    (continuous_id.intervalIntegrable 0 r) fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp [radialBowlSlope_zero]
  · exact (radialBowlSlope_lt_self hs_pos).le

private noncomputable def bowlRatio (r : ℝ) : ℝ := radialBowlSlope r / r

private lemma bowlRatio_bounds {r : ℝ} (hr : 0 < r) : 1 / 2 < bowlRatio r ∧ bowlRatio r < 1 := by
  dsimp [bowlRatio]
  exact ⟨(lt_div_iff₀ hr).mpr (by linarith [radialBowlSlope_gt_half_mul hr]),
    (div_lt_one hr).mpr (radialBowlSlope_lt_self hr)⟩

private lemma hasDerivAt_bowlRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt bowlRatio
      ((1 - 2 * bowlRatio r + r ^ 2 * bowlRatio r ^ 2 * (1 - bowlRatio r)) / r) r := by
  refine ((hasDerivAt_radialBowlSlope_pos hr).div (hasDerivAt_id r) hr.ne').congr_deriv ?_
  dsimp [bowlRatio]; field_simp [hr.ne']; ring

private lemma bowlRatio_deriv_gt {r : ℝ} (hr4 : 4 ≤ r) (hq : bowlRatio r ≤ 1 - 12 / r ^ 2) :
    2 / r < (1 - 2 * bowlRatio r + r ^ 2 * bowlRatio r ^ 2 * (1 - bowlRatio r)) / r := by
  have hr : 0 < r := by linarith
  have hbd := bowlRatio_bounds hr
  have hq2 : 1 / 4 < bowlRatio r ^ 2 := by nlinarith [hbd.1]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
  have hterm : 3 < r ^ 2 * bowlRatio r ^ 2 * (1 - bowlRatio r) := by
    have h_mul : 1 / 4 * (12 / r ^ 2) < bowlRatio r ^ 2 * (1 - bowlRatio r) := by
      have : 0 < 12 / r ^ 2 := by positivity
      nlinarith
    calc 3 = r ^ 2 * (1 / 4 * (12 / r ^ 2)) := by field_simp [hr2_pos.ne']; ring
      _ < r ^ 2 * (bowlRatio r ^ 2 * (1 - bowlRatio r)) := mul_lt_mul_of_pos_left h_mul hr2_pos
      _ = r ^ 2 * bowlRatio r ^ 2 * (1 - bowlRatio r) := by ring
  exact div_lt_div_of_pos_right (by linarith [hbd.2]) hr

private lemma exists_bowlAsymptotic_R0 :
    ∃ R₀ : ℝ, 4 ≤ R₀ ∧ 1 - 12 / R₀ ^ 2 ≤ bowlRatio R₀ := by
  by_contra hno; push Not at hno
  let R : ℝ := 4 * Real.exp 1
  have h4R : 4 ≤ R := by dsimp [R]; linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
  have hq_cont : ContinuousOn bowlRatio (Icc 4 R) := fun s hs ↦
    (hasDerivAt_bowlRatio (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hq_int : IntervalIntegrable
      (fun s ↦ (1 - 2 * bowlRatio s + s ^ 2 * bowlRatio s ^ 2 * (1 - bowlRatio s)) / s)
      MeasureTheory.volume 4 R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h4R]
    refine ContinuousOn.div ?_ continuousOn_id (fun s hs ↦ by linarith [hs.1])
    exact (continuousOn_const.sub (continuousOn_const.mul hq_cont)).add
      (((continuousOn_id.pow 2).mul (hq_cont.pow 2)).mul (continuousOn_const.sub hq_cont))
  have hlog_int : IntervalIntegrable (fun s : ℝ ↦ 2 / s) MeasureTheory.volume 4 R := by
    rw [← uIcc_of_le h4R] at *; refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h4R]; exact continuousOn_const.div continuousOn_id fun s hs ↦ by linarith [hs.1]
  have hftc_q := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_bowlRatio (by rw [uIcc_of_le h4R] at hs; linarith [hs.1])) hq_int
  have hftc_log : ∫ s in (4 : ℝ)..R, (2 / s) = 2 * Real.log R - 2 * Real.log 4 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
      rw [uIcc_of_le h4R] at hs
      exact ((Real.hasDerivAt_log (by linarith [hs.1])).const_mul 2).congr_deriv (by ring)) hlog_int
  have hmono := intervalIntegral.integral_mono_on h4R hlog_int hq_int
    fun s hs ↦ (bowlRatio_deriv_gt (r := s) hs.1 (hno s hs.1).le).le
  have hlog_val : 2 * Real.log R - 2 * Real.log 4 = 2 := by
    dsimp [R]; rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]; ring
  linarith [(bowlRatio_bounds (by norm_num : (0 : ℝ) < 4)).1,
    (bowlRatio_bounds (by linarith : 0 < R)).2]

/-- Asymptotic quadratic expansion with logarithmic correction:
`r^2 / 2 - C₀ log(r + 2) - C₁ ≤ radialBowlHeight r` for all `r ≥ 0`. -/
theorem radialBowlHeight_asymptotic_lower :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ ∀ {r : ℝ}, 0 ≤ r →
      r ^ 2 / 2 - C₀ * Real.log (r + 2) - C₁ ≤ radialBowlHeight r := by
  obtain ⟨R₀, hR₀_ge, hqR₀⟩ := exists_bowlAsymptotic_R0
  have hq_ge : ∀ {r : ℝ}, R₀ ≤ r → 1 - 12 / r ^ 2 ≤ bowlRatio r := by
    intro r hr
    let h : ℝ → ℝ := fun s ↦ bowlRatio s - (1 - 12 / s ^ 2)
    have hh_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt h
        ((1 - 2 * bowlRatio s + s ^ 2 * bowlRatio s ^ 2 * (1 - bowlRatio s)) / s - 24 / s ^ 3)
        s := fun {s} hs ↦ by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s :=
        (hasDerivAt_pow 2 s).congr_deriv (by norm_num)
      have hinv : HasDerivAt (fun u : ℝ ↦ 12 * (u ^ 2)⁻¹) (-24 / s ^ 3) s :=
        ((hsq.inv (pow_ne_zero 2 hs.ne')).const_mul 12).congr_deriv (by field_simp [hs.ne']; ring)
      have h2 : HasDerivAt (fun u : ℝ ↦ 1 - 12 / u ^ 2) (24 / s ^ 3) s := by
        simpa [div_eq_mul_inv] using (hinv.const_sub 1).congr_deriv (by ring)
      exact (hasDerivAt_bowlRatio hs).sub h2
    have hh_cont : ContinuousOn h (Icc R₀ r) := fun s hs ↦
      (hh_deriv (by linarith [hs.1, hR₀_ge])).continuousAt.continuousWithinAt
    by_contra hlt; push Not at hlt
    obtain ⟨s, hs_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn ⟨R₀, left_mem_Icc.mpr hr⟩ hh_cont
    have hs_neg : h s < 0 := (hs_min ⟨hr, le_rfl⟩).trans_lt (sub_neg.mpr hlt)
    have hs_ne : s ≠ R₀ := fun hsr ↦ by
      have : 0 ≤ h R₀ := sub_nonneg.mpr hqR₀
      rw [hsr] at hs_neg; linarith
    have hs_pos : 0 < s := by linarith [hs_mem.1, hR₀_ge]
    have hd_nonpos := left_deriv_nonpos_of_isMinOn
      ⟨lt_of_le_of_ne hs_mem.1 hs_ne.symm, hs_mem.2⟩ hs_min (hh_deriv hs_pos)
    have h2s := bowlRatio_deriv_gt (r := s) (by linarith [hs_mem.1, hR₀_ge])
      (by dsimp [h] at hs_neg; linarith)
    have h24 : 24 / s ^ 3 ≤ 2 / s := by
      rw [div_le_div_iff₀ (by positivity) hs_pos]; nlinarith [hs_mem.1, hR₀_ge]
    linarith
  refine ⟨12, max (R₀ ^ 2 / 2) (R₀ ^ 2 / 2 - 12 * Real.log R₀), by norm_num, fun {r} hr ↦ ?_⟩
  rcases le_or_gt r R₀ with hr_le | hr_gt
  · have hlog_nn : 0 ≤ Real.log (r + 2) := Real.log_nonneg (by linarith)
    have hquad := le_trans (by positivity) (radialBowlHeight_lower_quad hr)
    have hC1 : R₀ ^ 2 / 2 ≤ max (R₀ ^ 2 / 2) (R₀ ^ 2 / 2 - 12 * Real.log R₀) := le_max_left _ _
    nlinarith [show r ^ 2 / 2 ≤ R₀ ^ 2 / 2 by nlinarith]
  · have hslope_ge : ∀ s ∈ Icc R₀ r, s - 12 / s ≤ radialBowlSlope s := fun s hs ↦ by
      have hs_pos : 0 < s := by linarith [hs.1, hR₀_ge]
      have hq_s := (le_div_iff₀ hs_pos).mp (hq_ge hs.1)
      calc s - 12 / s = s * (1 - 12 / s ^ 2) := by field_simp [hs_pos.ne']
        _ ≤ radialBowlSlope s := by linarith
    have hlin_int : IntervalIntegrable (fun s : ℝ ↦ s - 12 / s) MeasureTheory.volume R₀ r := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hr_gt.le]
      exact continuousOn_id.sub (continuousOn_const.div continuousOn_id
        fun s hs ↦ by linarith [hs.1, hR₀_ge])
    have hw_int : IntervalIntegrable radialBowlSlope MeasureTheory.volume R₀ r :=
      contDiff_radialBowlSlope.continuous.intervalIntegrable R₀ r
    have hmono := intervalIntegral.integral_mono_on hr_gt.le hlin_int hw_int hslope_ge
    have hftc_lin : ∫ s in R₀..r, (s - 12 / s) =
        (r ^ 2 / 2 - 12 * Real.log r) - (R₀ ^ 2 / 2 - 12 * Real.log R₀) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
        rw [uIcc_of_le hr_gt.le] at hs
        have hs_pos : 0 < s := by linarith [hs.1, hR₀_ge]
        exact (((hasDerivAt_pow 2 s).div_const 2).sub
          ((Real.hasDerivAt_log hs_pos.ne').const_mul 12)).congr_deriv (by norm_num; ring)) hlin_int
    have hftc_w := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_radialBowlHeight s) hw_int
    have hR₀_nn := le_trans (by positivity) (radialBowlHeight_lower_quad (by linarith))
    have hlog_le := Real.log_le_log (by linarith : 0 < r) (by linarith : r ≤ r + 2)
    have hC1 : R₀ ^ 2 / 2 - 12 * Real.log R₀ ≤
        max (R₀ ^ 2 / 2) (R₀ ^ 2 / 2 - 12 * Real.log R₀) := le_max_right _ _
    linarith

end Height

/-! ### 5. Global uniqueness on `[0, ∞)` and non-vacuity examples -/

section Uniqueness

/-- **Global uniqueness**: any `w : ℝ → ℝ` continuous on `[0, ∞)` with `w 0 = 0` solving
`w'(r) = (1 + w(r)^2)(1 - w(r)/r)` for all `r > 0` equals `radialBowlSlope` on `[0, ∞)`. -/
theorem eq_radialBowlSlope_of_hasDerivAt {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : w 0 = 0)
    (hw_ode : ∀ {r : ℝ}, 0 < r → HasDerivAt w ((1 + w r ^ 2) * (1 - w r / r)) r)
    {r : ℝ} (hr : 0 ≤ r) : w r = radialBowlSlope r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact hw0.trans radialBowlSlope_zero.symm
  · let g : ℝ → ℝ := fun s ↦ |w s + radialBowlSlope s|
    have hg_cont : ContinuousOn g (Icc 0 r) :=
      ((hw_cont.mono Icc_subset_Ici_self).add contDiff_radialBowlSlope.continuous.continuousOn).abs
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hr⟩ hg_cont
    let M : ℝ := g s₀
    have hM : ∀ s ∈ Icc 0 r, |w s + radialBowlSlope s| ≤ M := fun s hs ↦ hs₀ hs
    let d : ℝ → ℝ := fun s ↦ w s - radialBowlSlope s
    let Φ : ℝ → ℝ := fun s ↦ Real.exp (-2 * M * s) * d s ^ 2
    have hΦ_cont : ContinuousOn Φ (Icc 0 r) :=
      (Continuous.continuousOn (by fun_prop)).mul
        (((hw_cont.mono Icc_subset_Ici_self).sub
          contDiff_radialBowlSlope.continuous.continuousOn).pow 2)
    have hΦ_deriv : ∀ s ∈ Ioo 0 r, HasDerivAt Φ (Real.exp (-2 * M * s) * (2 * d s *
        ((1 + w s ^ 2) * (1 - w s / s) -
          (1 + radialBowlSlope s ^ 2) * (1 - radialBowlSlope s / s)) - 2 * M * d s ^ 2)) s :=
      fun s hs ↦ by
        have hd_s : HasDerivAt d ((1 + w s ^ 2) * (1 - w s / s) -
            (1 + radialBowlSlope s ^ 2) * (1 - radialBowlSlope s / s)) s :=
          (hw_ode hs.1).sub (hasDerivAt_radialBowlSlope_pos hs.1)
        have hsq : HasDerivAt (fun t ↦ d t ^ 2) (2 * d s * ((1 + w s ^ 2) * (1 - w s / s) -
            (1 + radialBowlSlope s ^ 2) * (1 - radialBowlSlope s / s))) s :=
          (hd_s.pow 2).congr_deriv (by norm_num)
        have hexp : HasDerivAt (fun t ↦ Real.exp (-2 * M * t))
            (-2 * M * Real.exp (-2 * M * s)) s :=
          ((hasDerivAt_id s).const_mul (-2 * M)).exp.congr_deriv (by dsimp [id]; ring)
        exact (hexp.mul hsq).congr_deriv (by ring)
    have hΦ_diff : DifferentiableOn ℝ Φ (interior (Icc 0 r)) := by
      rw [interior_Icc]; exact fun s hs ↦ (hΦ_deriv s hs).differentiableAt.differentiableWithinAt
    have hΦ_nonpos : ∀ s ∈ interior (Icc 0 r), deriv Φ s ≤ 0 := by
      rw [interior_Icc]; intro s hs; rw [(hΦ_deriv s hs).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hbd : w s + radialBowlSlope s ≤ M :=
        (le_abs_self _).trans (hM s (Ioo_subset_Icc_self hs))
      have halg : (1 + w s ^ 2) * (1 - w s / s) -
          (1 + radialBowlSlope s ^ 2) * (1 - radialBowlSlope s / s) =
          d s * (w s + radialBowlSlope s) -
            d s * (1 + w s ^ 2 + w s * radialBowlSlope s + radialBowlSlope s ^ 2) / s := by
        dsimp [d]; field_simp [hs.1.ne']; ring
      have hquad_pos : 0 ≤ 1 + w s ^ 2 + w s * radialBowlSlope s + radialBowlSlope s ^ 2 := by
        nlinarith [sq_nonneg (w s + radialBowlSlope s), sq_nonneg (w s),
          sq_nonneg (radialBowlSlope s)]
      have hnn : 0 ≤ 2 * d s ^ 2 := by positivity
      have hterm1 : 2 * d s ^ 2 * (w s + radialBowlSlope s) ≤ 2 * M * d s ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hbd hnn]
      have hterm2 : 0 ≤ 2 * d s ^ 2 *
          (1 + w s ^ 2 + w s * radialBowlSlope s + radialBowlSlope s ^ 2) / s :=
        div_nonneg (mul_nonneg hnn hquad_pos) hs.1.le
      have hdecomp : 2 * d s * ((1 + w s ^ 2) * (1 - w s / s) -
            (1 + radialBowlSlope s ^ 2) * (1 - radialBowlSlope s / s)) - 2 * M * d s ^ 2 =
          (2 * d s ^ 2 * (w s + radialBowlSlope s) - 2 * M * d s ^ 2) - 2 * d s ^ 2 *
            (1 + w s ^ 2 + w s * radialBowlSlope s + radialBowlSlope s ^ 2) / s := by
        rw [halg]; ring
      rw [hdecomp]; linarith
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hΦ_cont hΦ_diff hΦ_nonpos
    have hΦ_le := hanti (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
    have hΦ0 : Φ 0 = 0 := by simp [Φ, d, hw0, radialBowlSlope_zero]
    have hΦr : Φ r = 0 :=
      le_antisymm (hΦ_le.trans hΦ0.le) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hdr : d r ^ 2 = 0 := (mul_eq_zero.mp hΦr).resolve_left (Real.exp_pos _).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdr)

-- Non-vacuity witness: `radialBowlSlope` satisfies all hypotheses of
-- `eq_radialBowlSlope_of_hasDerivAt`, and at `r = 1` satisfies `1 / 2 < radialBowlSlope 1 < 1`
-- while `1 / 4 ≤ radialBowlHeight 1 ≤ 1 / 2`.
example :
    ContinuousOn radialBowlSlope (Ici 0) ∧ radialBowlSlope 0 = 0 ∧
      (∀ {r : ℝ}, 0 < r →
        HasDerivAt radialBowlSlope
          ((1 + radialBowlSlope r ^ 2) * (1 - radialBowlSlope r / r)) r) ∧
      1 / 2 < radialBowlSlope 1 ∧ radialBowlSlope 1 < 1 ∧
      1 / 4 ≤ radialBowlHeight 1 ∧ radialBowlHeight 1 ≤ 1 / 2 :=
  ⟨contDiff_radialBowlSlope.continuous.continuousOn, radialBowlSlope_zero,
    fun hr ↦ hasDerivAt_radialBowlSlope_pos hr,
    by simpa using radialBowlSlope_gt_half_mul (r := 1) zero_lt_one,
    radialBowlSlope_lt_self (r := 1) zero_lt_one,
    by simpa using radialBowlHeight_lower_quad (r := 1) zero_le_one,
    by simpa using radialBowlHeight_upper_quad (r := 1) zero_le_one⟩

end Uniqueness

end PaperLib.ODE
