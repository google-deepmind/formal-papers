/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.ZeroFreePoly.Neighborhood
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Explicit Conformal Polynomial Maps into Unit-Interval Neighborhoods

Given `δ > 0`, this module constructs an explicit rational univariate polynomial
`Complex.intervalConformalPoly δ : ℚ[X]`, a rational target parameter
`Complex.intervalConformalTarget δ : ℚ` inside `(0, 1)`, a degree parameter
`Complex.intervalConformalDeg δ : ℕ`, and a radial scale parameter
`Complex.intervalConformalScale δ : ℕ` (`2 * (N - 1)^2`), proving:

* `(Complex.intervalConformalPoly δ).eval 0 = 0` (`Complex.intervalConformalPoly_eval_zero`);
* `(Complex.intervalConformalPoly δ).eval (Complex.intervalConformalTarget δ) = 1`
  (`Complex.intervalConformalPoly_eval_target`);
* for every `w : ℂ` with `‖w‖ ≤ 1`,
  `((Complex.intervalConformalPoly δ).map (algebraMap ℚ ℂ)).eval w ∈ Complex.unitIntervalNbhd δ`
  (`Complex.intervalConformalPoly_mapsTo`);
* `1 - Complex.intervalConformalTarget δ ≥ (Complex.intervalConformalScale δ : ℝ)⁻¹`
  (`Complex.one_sub_intervalConformalTarget_ge`);
* quantitative exponential-in-`1/δ` bounds on `intervalConformalDeg` and
  `intervalConformalScale`.

## Main declarations

* `Complex.intervalConformalPoly`, `Complex.intervalConformalTarget`,
  `Complex.intervalConformalDeg`, `Complex.intervalConformalScale`.
* `Complex.intervalConformalPoly_coeff_zero`, `Complex.intervalConformalPoly_eval_zero`,
  `Complex.intervalConformalTarget_pos`, `Complex.intervalConformalTarget_lt_one`,
  `Complex.one_sub_intervalConformalTarget_ge`, `Complex.intervalConformalPoly_eval_target`,
  `Complex.intervalConformalPoly_natDegree_le`, `Complex.intervalConformalDeg_pos`,
  `Complex.intervalConformalScale_pos`, `Complex.intervalConformalDeg_le`,
  `Complex.intervalConformalScale_le`, `Complex.intervalConformalScale_ge`,
  `Complex.intervalConformalPoly_mapsTo`.

## References

* Alexander Barvinok, *Computing the probability of intersection*, arXiv:2507.10329 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Metric Polynomial Set

namespace Complex

private lemma norm_ratCast_of_nonneg {q : ℚ} (hq : 0 ≤ (q : ℝ)) : ‖(q : ℂ)‖ = (q : ℝ) := by
  rw [Complex.norm_ratCast, abs_of_nonneg hq]

private noncomputable def effDelta (δ : ℝ) : ℝ := min δ (1 / 2)

private lemma effDelta_pos {δ : ℝ} (hδ : 0 < δ) : 0 < effDelta δ :=
  lt_min hδ (by norm_num)

private lemma effDelta_le_self (δ : ℝ) : effDelta δ ≤ δ := min_le_left _ _

private lemma effDelta_le_half (δ : ℝ) : effDelta δ ≤ 1 / 2 := min_le_right _ _

private noncomputable def approxN (δ : ℝ) : ℕ := Nat.ceil (Real.exp (6 / effDelta δ)) + 8

private lemma exp_six_div_effDelta_gt {δ : ℝ} (hδ : 0 < δ) :
    4096 < Real.exp (6 / effDelta δ) := by
  have h12 : (12 : ℝ) ≤ 6 / effDelta δ := by
    rw [le_div_iff₀ (effDelta_pos hδ)]
    linarith [effDelta_le_half δ]
  have hpow : (4096 : ℝ) < Real.exp 1 ^ 12 := by
    calc
      (4096 : ℝ) = 2 ^ 12 := by norm_num
      _ < Real.exp 1 ^ 12 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
  rw [← Real.exp_natCast_mul, mul_one] at hpow
  exact lt_of_lt_of_le hpow (Real.exp_le_exp.mpr h12)

private lemma approxN_ge {δ : ℝ} (hδ : 0 < δ) : 4105 ≤ approxN δ := by
  have hexp := exp_six_div_effDelta_gt hδ
  have hceil : 4097 ≤ Nat.ceil (Real.exp (6 / effDelta δ)) := by
    exact_mod_cast (show (4096 : ℝ) < Nat.ceil (Real.exp (6 / effDelta δ)) from
      hexp.trans_le (Nat.le_ceil _))
  dsimp only [approxN]
  omega

private lemma approxN_sub_one_gt_exp (δ : ℝ) :
    Real.exp (6 / effDelta δ) < (approxN δ : ℝ) - 1 := by
  have hle : Real.exp (6 / effDelta δ) ≤ Nat.ceil (Real.exp (6 / effDelta δ)) := Nat.le_ceil _
  have : (approxN δ : ℝ) = (Nat.ceil (Real.exp (6 / effDelta δ)) : ℝ) + 8 := by
    simp only [approxN, Nat.cast_add, Nat.cast_ofNat]
  linarith

private lemma approxN_cast_le {δ : ℝ} (hδ : 0 < δ) :
    (approxN δ : ℝ) ≤ 2 * Real.exp (6 / effDelta δ) := by
  have hceil : (Nat.ceil (Real.exp (6 / effDelta δ)) : ℝ) < Real.exp (6 / effDelta δ) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_nonneg _)
  have hexp := exp_six_div_effDelta_gt hδ
  have hN : (approxN δ : ℝ) = (Nat.ceil (Real.exp (6 / effDelta δ)) : ℝ) + 8 := by
    simp only [approxN, Nat.cast_add, Nat.cast_ofNat]
  linarith

private lemma approxN_two_sq_le {δ : ℝ} (hδ : 0 < δ) :
    2 * ((approxN δ : ℝ) - 1) ^ 2 ≤ 8 * Real.exp (12 / effDelta δ) := by
  have h1 : (approxN δ : ℝ) - 1 ≤ 2 * Real.exp (6 / effDelta δ) := by
    linarith [approxN_cast_le hδ]
  have hpos : 0 ≤ (approxN δ : ℝ) - 1 := by
    have : (4105 : ℝ) ≤ approxN δ := by exact_mod_cast approxN_ge hδ
    linarith
  calc
    2 * ((approxN δ : ℝ) - 1) ^ 2 ≤ 2 * (2 * Real.exp (6 / effDelta δ)) ^ 2 := by gcongr
    _ = 8 * (Real.exp (6 / effDelta δ)) ^ 2 := by ring
    _ = 8 * Real.exp (12 / effDelta δ) := by
      rw [← Real.exp_natCast_mul]
      ring_nf

private def approxC1 (N : ℕ) : ℚ := 1 / (2 * ((N : ℚ) - 1))

private def approxC2 (N : ℕ) : ℚ := 1 - 1 / (2 * ((N : ℚ) - 1) ^ 2)

private def approxA (N : ℕ) : ℚ := ((N : ℚ) - 2) / ((N : ℚ) - 1)

private def approxW0 (N : ℕ) : ℚ := 2 * approxA N / (1 + approxA N ^ 2)

private lemma approxC1_pos {N : ℕ} (hN : 9 ≤ N) : 0 < (approxC1 N : ℝ) := by
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  rw [approxC1]
  push_cast
  positivity

private lemma approxC2_pos {N : ℕ} (hN : 9 ≤ N) : 0 < (approxC2 N : ℝ) := by
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  rw [approxC2]
  push_cast
  have : (64 : ℝ) ≤ 2 * ((N : ℝ) - 1) ^ 2 := by nlinarith
  have : 1 / (2 * ((N : ℝ) - 1) ^ 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

private lemma approxC2_lt_one {N : ℕ} (hN : 9 ≤ N) : (approxC2 N : ℝ) < 1 := by
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  rw [approxC2]
  push_cast
  have : (0 : ℝ) < 1 / (2 * ((N : ℝ) - 1) ^ 2) := by positivity
  linarith

private lemma approxC1_le_approxC2 {N : ℕ} (hN : 9 ≤ N) : (approxC1 N : ℝ) ≤ approxC2 N := by
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  rw [approxC1, approxC2]
  push_cast
  have hc1 : 1 / (2 * ((N : ℝ) - 1)) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hc2 : 1 / (2 * ((N : ℝ) - 1) ^ 2) ≤ 1 / 128 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

private lemma approxC1_lt_one {N : ℕ} (hN : 9 ≤ N) : (approxC1 N : ℝ) < 1 :=
  (approxC1_le_approxC2 hN).trans_lt (approxC2_lt_one hN)

private lemma one_sub_approxC2 (N : ℕ) :
    1 - (approxC2 N : ℝ) = (2 * ((N : ℝ) - 1) ^ 2)⁻¹ := by
  rw [approxC2]
  push_cast
  ring

private lemma approxW0_pos {N : ℕ} (hN : 9 ≤ N) : 0 < (approxW0 N : ℝ) := by
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  rw [approxW0, approxA]
  push_cast
  positivity

private lemma one_sub_approxW0_ge {N : ℕ} (hN : 9 ≤ N) :
    (2 * ((N : ℝ) - 1) ^ 2)⁻¹ ≤ 1 - (approxW0 N : ℝ) := by
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by linarith
  have hpos : 0 < 1 + ((approxA N : ℝ)) ^ 2 := by positivity
  have ha1 : (approxA N : ℝ) ^ 2 ≤ 1 := by
    rw [approxA]
    push_cast
    rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith
  have hdiff : 1 - (approxW0 N : ℝ) = (1 - (approxA N : ℝ)) ^ 2 / (1 + (approxA N : ℝ) ^ 2) := by
    rw [approxW0]
    push_cast
    field_simp
    ring
  have h1a : 1 - (approxA N : ℝ) = ((N : ℝ) - 1)⁻¹ := by
    rw [approxA]
    push_cast
    field_simp
    ring
  rw [hdiff, h1a, inv_pow, div_eq_mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have : ((N : ℝ) - 1) ^ 2 * (1 + (approxA N : ℝ) ^ 2) ≤ ((N : ℝ) - 1) ^ 2 * 2 := by
    gcongr
    linarith
  linarith

private lemma approxW0_lt_one {N : ℕ} (hN : 9 ≤ N) : (approxW0 N : ℝ) < 1 := by
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hpos : 0 < (2 * ((N : ℝ) - 1) ^ 2)⁻¹ := by positivity
  linarith [one_sub_approxW0_ge hN]

private noncomputable def approxL (N : ℕ) : ℝ := 2 * Real.log ((N : ℝ) - 1)

private lemma approxL_gt (δ : ℝ) : 12 / effDelta δ < approxL (approxN δ) := by
  have hlog : 6 / effDelta δ < Real.log ((approxN δ : ℝ) - 1) := by
    rw [← Real.log_exp (6 / effDelta δ)]
    exact Real.log_lt_log (Real.exp_pos _) (approxN_sub_one_gt_exp δ)
  have h12 : 12 / effDelta δ = 2 * (6 / effDelta δ) := by ring
  dsimp only [approxL]
  linarith

private lemma approxL_gt_24 {δ : ℝ} (hδ : 0 < δ) : 24 < approxL (approxN δ) := by
  have h12 : (12 : ℝ) ≤ 6 / effDelta δ := by
    rw [le_div_iff₀ (effDelta_pos hδ)]
    linarith [effDelta_le_half δ]
  have h24 : (24 : ℝ) ≤ 12 / effDelta δ := by
    have hdiv : 12 / effDelta δ = 2 * (6 / effDelta δ) := by ring
    linarith
  exact h24.trans_lt (approxL_gt δ)

private noncomputable def mobiusZ (N : ℕ) (w : ℂ) : ℂ :=
  ((N - 1 : ℂ) / N) * ((w - (N - 2 : ℂ) / (N - 1)) / (1 - ((N - 2 : ℂ) / (N - 1)) * w))

private lemma norm_mobius_le_one {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖w - (a : ℂ)‖ ≤ ‖1 - (a : ℂ) * w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdiff : ‖1 - (a : ℂ) * w‖ ^ 2 - ‖w - (a : ℂ)‖ ^ 2 =
      (1 - a ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im,
      Complex.one_im, Complex.mul_im, add_zero, zero_sub]
    ring
  have hnonneg : 0 ≤ (1 - a ^ 2) * (1 - ‖w‖ ^ 2) := by
    refine mul_nonneg (by nlinarith) ?_
    have : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    linarith
  linarith

private lemma norm_mobiusZ_le {N : ℕ} (hN : 9 ≤ N) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖mobiusZ N w‖ ≤ ((N : ℝ) - 1) / N := by
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by linarith
  have ha₀ : 0 ≤ ((N : ℝ) - 2) / ((N : ℝ) - 1) := by positivity
  have ha₁ : ((N : ℝ) - 2) / ((N : ℝ) - 1) < 1 := by rw [div_lt_one hN1]; linarith
  have hden : 1 - (((N - 2 : ℂ) / (N - 1))) * w ≠ 0 := by
    intro heq
    have hnorm : ‖(((N - 2 : ℂ) / (N - 1))) * w‖ < 1 := by
      rw [norm_mul]
      have hdiv : ‖((N - 2 : ℂ) / (N - 1))‖ = ((N : ℝ) - 2) / ((N : ℝ) - 1) := by
        rw [show ((N - 2 : ℂ) / (N - 1)) = ((((N : ℝ) - 2) / ((N : ℝ) - 1) : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg ha₀]
      rw [hdiv]
      exact (mul_le_of_le_one_right ha₀ hw).trans_lt ha₁
    have h1 : (((N - 2 : ℂ) / (N - 1))) * w = 1 := (sub_eq_zero.mp heq).symm
    rw [h1, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  have hfrac : ‖(w - (N - 2 : ℂ) / (N - 1)) / (1 - ((N - 2 : ℂ) / (N - 1)) * w)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
    have hcast : ((N - 2 : ℂ) / (N - 1)) = ((((N : ℝ) - 2) / ((N : ℝ) - 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast]
    exact norm_mobius_le_one ha₀ ha₁ hw
  rw [mobiusZ, norm_mul]
  have hrnorm : ‖(N - 1 : ℂ) / N‖ = ((N : ℝ) - 1) / N := by
    rw [show (N - 1 : ℂ) / N = ((((N : ℝ) - 1) / N : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hrnorm]
  exact mul_le_of_le_one_right (by positivity) hfrac

private noncomputable def approxS (N : ℕ) (w : ℂ) : ℂ :=
  Complex.log (1 + (approxC1 N : ℂ) * w) - Complex.log (1 - (approxC2 N : ℂ) * w)

private lemma approxS_eval_w0 {N : ℕ} (hN : 9 ≤ N) :
    approxS N (approxW0 N : ℂ) = (approxL N : ℂ) := by
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hc1_pos := approxC1_pos hN
  have hw0_pos := approxW0_pos hN
  have hc2_lt := approxC2_lt_one hN
  have hw0_lt := approxW0_lt_one hN
  have hpos1 : (0 : ℝ) < 1 + (approxC1 N : ℝ) * (approxW0 N : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < 1 - (approxC2 N : ℝ) * (approxW0 N : ℝ) := by
    have hmul : (approxC2 N : ℝ) * (approxW0 N : ℝ) < 1 :=
      calc
        (approxC2 N : ℝ) * (approxW0 N : ℝ) ≤ (approxC2 N : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hw0_lt.le (approxC2_pos hN).le
        _ < 1 := by linarith
    linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hquad_pos : 0 < 2 * (N : ℝ) ^ 2 - 6 * N + 5 := by nlinarith
  have hw0_mul : (approxW0 N : ℝ) * (2 * (N : ℝ) ^ 2 - 6 * N + 5) =
      2 * ((N : ℝ) - 2) * ((N : ℝ) - 1) := by
    rw [approxW0, approxA]
    push_cast
    field_simp
    ring
  have h1p : (1 + (approxC1 N : ℝ) * (approxW0 N : ℝ)) * (2 * (N : ℝ) ^ 2 - 6 * N + 5) =
      (2 * (N : ℝ) - 3) * ((N : ℝ) - 1) := by
    rw [approxC1]
    push_cast
    calc
      (1 + 1 / (2 * ((N : ℝ) - 1)) * (approxW0 N : ℝ)) * (2 * (N : ℝ) ^ 2 - 6 * N + 5)
        = (2 * (N : ℝ) ^ 2 - 6 * N + 5) +
            ((approxW0 N : ℝ) * (2 * (N : ℝ) ^ 2 - 6 * N + 5)) / (2 * ((N : ℝ) - 1)) := by ring
      _ = (2 * (N : ℝ) ^ 2 - 6 * N + 5) +
            (2 * ((N : ℝ) - 2) * ((N : ℝ) - 1)) / (2 * ((N : ℝ) - 1)) := by rw [hw0_mul]
      _ = (2 * (N : ℝ) - 3) * ((N : ℝ) - 1) := by field_simp; ring
  have h1m : (1 - (approxC2 N : ℝ) * (approxW0 N : ℝ)) *
        (((N : ℝ) - 1) * (2 * (N : ℝ) ^ 2 - 6 * N + 5)) = 2 * (N : ℝ) - 3 := by
    rw [approxC2]
    push_cast
    calc
      (1 - (1 - 1 / (2 * ((N : ℝ) - 1) ^ 2)) * (approxW0 N : ℝ)) *
            (((N : ℝ) - 1) * (2 * (N : ℝ) ^ 2 - 6 * N + 5))
        = ((N : ℝ) - 1) * (2 * (N : ℝ) ^ 2 - 6 * N + 5) -
            (2 * ((N : ℝ) - 1) ^ 2 - 1) *
              ((approxW0 N : ℝ) * (2 * (N : ℝ) ^ 2 - 6 * N + 5)) / (2 * ((N : ℝ) - 1)) := by
          field_simp
      _ = ((N : ℝ) - 1) * (2 * (N : ℝ) ^ 2 - 6 * N + 5) -
            (2 * ((N : ℝ) - 1) ^ 2 - 1) *
              (2 * ((N : ℝ) - 2) * ((N : ℝ) - 1)) / (2 * ((N : ℝ) - 1)) := by rw [hw0_mul]
      _ = 2 * (N : ℝ) - 3 := by field_simp; ring
  have halg : (1 + (approxC1 N : ℝ) * (approxW0 N : ℝ)) /
      (1 - (approxC2 N : ℝ) * (approxW0 N : ℝ)) = ((N : ℝ) - 1) ^ 2 := by
    rw [div_eq_iff hpos2.ne']
    refine mul_right_cancel₀ (mul_pos hN1_pos hquad_pos).ne' ?_
    calc
      (1 + (approxC1 N : ℝ) * (approxW0 N : ℝ)) * (((N : ℝ) - 1) * (2 * (N : ℝ) ^ 2 - 6 * N + 5))
        = ((1 + (approxC1 N : ℝ) * (approxW0 N : ℝ)) * (2 * (N : ℝ) ^ 2 - 6 * N + 5)) *
            ((N : ℝ) - 1) := by ring
      _ = ((2 * (N : ℝ) - 3) * ((N : ℝ) - 1)) * ((N : ℝ) - 1) := by rw [h1p]
      _ = ((N : ℝ) - 1) ^ 2 * (2 * (N : ℝ) - 3) := by ring
      _ = ((N : ℝ) - 1) ^ 2 * ((1 - (approxC2 N : ℝ) * (approxW0 N : ℝ)) *
            (((N : ℝ) - 1) * (2 * (N : ℝ) ^ 2 - 6 * N + 5))) := by rw [h1m]
      _ = (((N : ℝ) - 1) ^ 2 * (1 - (approxC2 N : ℝ) * (approxW0 N : ℝ))) *
            (((N : ℝ) - 1) * (2 * (N : ℝ) ^ 2 - 6 * N + 5)) := by ring
  rw [approxS, show (1 : ℂ) + (approxC1 N : ℂ) * (approxW0 N : ℂ) =
      ((1 + (approxC1 N : ℝ) * (approxW0 N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) - (approxC2 N : ℂ) * (approxW0 N : ℂ) =
      ((1 - (approxC2 N : ℝ) * (approxW0 N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hpos1.le, ← Complex.ofReal_log hpos2.le, ← Complex.ofReal_sub,
    ← Real.log_div hpos1.ne' hpos2.ne', halg, Real.log_pow, Nat.cast_ofNat, approxL]

private lemma mobius_log_identity {N : ℕ} (hN : 9 ≤ N) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1 + (approxC1 N : ℂ) * w) / (1 - (approxC2 N : ℂ) * w) =
      (N - 1 : ℂ) * ((1 + mobiusZ N w) / (1 - mobiusZ N w)) := by
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN2_pos : (0 : ℝ) ≤ (N : ℝ) - 2 := by linarith
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN1 : (N - 1 : ℂ) ≠ 0 := by
    intro heq
    have : ((N : ℝ) - 1 : ℝ) = 0 := by
      have := congrArg Complex.re heq
      simpa using this
    linarith
  have ha_den : 1 - ((N - 2 : ℂ) / (N - 1)) * w ≠ 0 := by
    intro heq
    have hnorm : ‖((N - 2 : ℂ) / (N - 1)) * w‖ < 1 := by
      rw [norm_mul]
      have hdiv : ‖(N - 2 : ℂ) / (N - 1)‖ = ((N : ℝ) - 2) / ((N : ℝ) - 1) := by
        rw [show (N - 2 : ℂ) / (N - 1) = ((((N : ℝ) - 2) / ((N : ℝ) - 1) : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hdiv]
      exact (mul_le_of_le_one_right (by positivity) hw).trans_lt
        (by rw [div_lt_one hN1_pos]; linarith)
    have : ((N - 2 : ℂ) / (N - 1)) * w = 1 := (sub_eq_zero.mp heq).symm
    rw [this, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  have hsub_den : (N - 1 : ℂ) - (N - 2 : ℂ) * w ≠ 0 := by
    intro heq
    apply ha_den
    calc
      1 - ((N - 2 : ℂ) / (N - 1)) * w = ((N - 1 : ℂ) - (N - 2 : ℂ) * w) / (N - 1 : ℂ) := by
        field_simp [hN1]
      _ = 0 := by rw [heq, zero_div]
  have hzc2 : 1 - (approxC2 N : ℂ) * w ≠ 0 := by
    intro heq
    have hnorm : ‖(approxC2 N : ℂ) * w‖ < 1 := by
      rw [norm_mul, norm_ratCast_of_nonneg (approxC2_pos hN).le]
      exact (mul_le_of_le_one_right (approxC2_pos hN).le hw).trans_lt (approxC2_lt_one hN)
    have : (approxC2 N : ℂ) * w = 1 := (sub_eq_zero.mp heq).symm
    rw [this, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  have hzm : 1 - mobiusZ N w ≠ 0 := by
    intro heq
    have hnorm := norm_mobiusZ_le hN hw
    have : mobiusZ N w = 1 := (sub_eq_zero.mp heq).symm
    rw [this, norm_one] at hnorm
    have : (N : ℝ) ≤ (N : ℝ) - 1 := (one_le_div hN0_pos).mp hnorm
    linarith
  have hmob : mobiusZ N w =
      ((N - 1 : ℂ) ^ 2 * w - (N - 1 : ℂ) * (N - 2 : ℂ)) /
        ((N : ℂ) * ((N - 1 : ℂ) - (N - 2 : ℂ) * w)) := by
    rw [mobiusZ]
    field_simp [hN0, hN1, ha_den, hsub_den]
  have h2c : (2 * (N - 1 : ℂ) ^ 2 - (2 * (N - 1 : ℂ) ^ 2 - 1) * w) ≠ 0 := by
    intro heq
    apply hzc2
    rw [approxC2]
    push_cast
    calc
      1 - (1 - 1 / (2 * (↑N - 1) ^ 2)) * w =
          (2 * (N - 1 : ℂ) ^ 2 - (2 * (N - 1 : ℂ) ^ 2 - 1) * w) / (2 * (N - 1 : ℂ) ^ 2) := by
        field_simp [hN1]
      _ = 0 := by rw [heq, zero_div]
  have hden_mob :
      (N : ℂ) * ((N - 1 : ℂ) - (N - 2 : ℂ) * w) -
          ((N - 1 : ℂ) ^ 2 * w - (N - 1 : ℂ) * (N - 2 : ℂ)) =
        2 * (N - 1 : ℂ) ^ 2 - (2 * (N - 1 : ℂ) ^ 2 - 1) * w := by ring
  have hnum_mob :
      (N : ℂ) * ((N - 1 : ℂ) - (N - 2 : ℂ) * w) +
          ((N - 1 : ℂ) ^ 2 * w - (N - 1 : ℂ) * (N - 2 : ℂ)) =
        2 * (N - 1 : ℂ) + w := by ring
  have hrhs : (1 + mobiusZ N w) / (1 - mobiusZ N w) =
      (2 * (N - 1 : ℂ) + w) / (2 * (N - 1 : ℂ) ^ 2 - (2 * (N - 1 : ℂ) ^ 2 - 1) * w) := by
    have hnd : (N : ℂ) * ((N - 1 : ℂ) - (N - 2 : ℂ) * w) ≠ 0 := mul_ne_zero hN0 hsub_den
    rw [hmob]
    rw [show 1 + ((N - 1 : ℂ) ^ 2 * w - (N - 1 : ℂ) * (N - 2 : ℂ)) /
          ((N : ℂ) * ((N - 1 : ℂ) - (N - 2 : ℂ) * w)) =
        (2 * (N - 1 : ℂ) + w) / ((N : ℂ) * ((N - 1 : ℂ) - (N - 2 : ℂ) * w)) by
      rw [one_add_div hnd, hnum_mob]]
    rw [show 1 - ((N - 1 : ℂ) ^ 2 * w - (N - 1 : ℂ) * (N - 2 : ℂ)) /
          ((N : ℂ) * ((N - 1 : ℂ) - (N - 2 : ℂ) * w)) =
        (2 * (N - 1 : ℂ) ^ 2 - (2 * (N - 1 : ℂ) ^ 2 - 1) * w) /
          ((N : ℂ) * ((N - 1 : ℂ) - (N - 2 : ℂ) * w)) by
      rw [one_sub_div hnd, hden_mob]]
    exact div_div_div_cancel_right₀ hnd _ _
  rw [hrhs, approxC1, approxC2]
  push_cast
  field_simp [hN1, h2c]

private lemma approxS_re_bounds {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    -Real.log 3 ≤ (approxS (approxN δ) w).re ∧
      (approxS (approxN δ) w).re ≤ approxL (approxN δ) + Real.log 3 := by
  set N := approxN δ
  have hN : 9 ≤ N := by have := approxN_ge hδ; omega
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h2N1_pos : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
  have hc1_lt := approxC1_lt_one hN
  have hc2_lt := approxC2_lt_one hN
  have hz1 : 1 + (approxC1 N : ℂ) * w ≠ 0 := by
    intro heq
    have : ‖(approxC1 N : ℂ) * w‖ < 1 := by
      rw [norm_mul, norm_ratCast_of_nonneg (approxC1_pos hN).le]
      exact (mul_le_of_le_one_right (approxC1_pos hN).le hw).trans_lt hc1_lt
    have h1 : (approxC1 N : ℂ) * w = -1 := eq_neg_of_add_eq_zero_right heq
    rw [h1, norm_neg, norm_one] at this
    exact lt_irrefl _ this
  have hz2 : 1 - (approxC2 N : ℂ) * w ≠ 0 := by
    intro heq
    have : ‖(approxC2 N : ℂ) * w‖ < 1 := by
      rw [norm_mul, norm_ratCast_of_nonneg (approxC2_pos hN).le]
      exact (mul_le_of_le_one_right (approxC2_pos hN).le hw).trans_lt hc2_lt
    have h1 : (approxC2 N : ℂ) * w = 1 := (sub_eq_zero.mp heq).symm
    rw [h1, norm_one] at this
    exact lt_irrefl _ this
  have hre : (approxS N w).re =
      Real.log (‖1 + (approxC1 N : ℂ) * w‖ / ‖1 - (approxC2 N : ℂ) * w‖) := by
    rw [approxS, Complex.sub_re, Complex.log_re, Complex.log_re,
      ← Real.log_div (norm_pos_iff.mpr hz1).ne' (norm_pos_iff.mpr hz2).ne']
  have hmod : ‖(1 + (approxC1 N : ℂ) * w) / (1 - (approxC2 N : ℂ) * w)‖ =
      ((N : ℝ) - 1) * (‖1 + mobiusZ N w‖ / ‖1 - mobiusZ N w‖) := by
    rw [mobius_log_identity hN hw, norm_mul, norm_div]
    have hN1 : ‖(N - 1 : ℂ)‖ = (N : ℝ) - 1 := by
      rw [show (N - 1 : ℂ) = (((N : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hN1_pos.le]
    rw [hN1]
  have hm := norm_mobiusZ_le hN hw
  have hplus_lb : 1 / (N : ℝ) ≤ ‖1 + mobiusZ N w‖ := by
    have : 1 - ‖mobiusZ N w‖ ≤ ‖1 + mobiusZ N w‖ := by
      simpa using norm_sub_norm_le 1 (-(mobiusZ N w))
    have : 1 - ((N : ℝ) - 1) / N = 1 / N := by field_simp; ring
    linarith
  have hplus_ub : ‖1 + mobiusZ N w‖ ≤ (2 * (N : ℝ) - 1) / N := by
    have h1 : ‖1 + mobiusZ N w‖ ≤ 1 + ‖mobiusZ N w‖ := by
      simpa using norm_add_le (1 : ℂ) (mobiusZ N w)
    have : 1 + ((N : ℝ) - 1) / N = (2 * (N : ℝ) - 1) / N := by field_simp; ring
    linarith
  have hminus_lb : 1 / (N : ℝ) ≤ ‖1 - mobiusZ N w‖ := by
    have : 1 - ‖mobiusZ N w‖ ≤ ‖1 - mobiusZ N w‖ := by
      simpa using norm_sub_norm_le 1 (mobiusZ N w)
    have : 1 - ((N : ℝ) - 1) / N = 1 / N := by field_simp; ring
    linarith
  have hminus_ub : ‖1 - mobiusZ N w‖ ≤ (2 * (N : ℝ) - 1) / N := by
    have h1 : ‖1 - mobiusZ N w‖ ≤ 1 + ‖mobiusZ N w‖ := by
      simpa using norm_sub_le (1 : ℂ) (mobiusZ N w)
    have : 1 + ((N : ℝ) - 1) / N = (2 * (N : ℝ) - 1) / N := by field_simp; ring
    linarith
  have hdiv_lb : (3 : ℝ)⁻¹ ≤ ((N : ℝ) - 1) * (‖1 + mobiusZ N w‖ / ‖1 - mobiusZ N w‖) := by
    have h1 : (1 / (N : ℝ)) / ((2 * (N : ℝ) - 1) / N) ≤
        ‖1 + mobiusZ N w‖ / ‖1 - mobiusZ N w‖ :=
      div_le_div₀ (by positivity) hplus_lb ((by positivity : (0 : ℝ) < 1 / N).trans_le hminus_lb)
        hminus_ub
    have h2 : (1 / (N : ℝ)) / ((2 * (N : ℝ) - 1) / N) = (2 * (N : ℝ) - 1)⁻¹ := by
      field_simp
    have h3 : (3 : ℝ)⁻¹ ≤ ((N : ℝ) - 1) * (2 * (N : ℝ) - 1)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by norm_num) h2N1_pos]
      linarith
    calc
      (3 : ℝ)⁻¹ ≤ ((N : ℝ) - 1) * (2 * (N : ℝ) - 1)⁻¹ := h3
      _ ≤ ((N : ℝ) - 1) * (‖1 + mobiusZ N w‖ / ‖1 - mobiusZ N w‖) :=
        mul_le_mul_of_nonneg_left (h2 ▸ h1) hN1_pos.le
  have hdiv_ub : ((N : ℝ) - 1) * (‖1 + mobiusZ N w‖ / ‖1 - mobiusZ N w‖) ≤
      3 * ((N : ℝ) - 1) ^ 2 := by
    have h1 : ‖1 + mobiusZ N w‖ / ‖1 - mobiusZ N w‖ ≤
        ((2 * (N : ℝ) - 1) / N) / (1 / N) :=
      div_le_div₀ (by positivity) hplus_ub (by positivity) hminus_lb
    have h2 : ((2 * (N : ℝ) - 1) / (N : ℝ)) / (1 / N) = 2 * (N : ℝ) - 1 := by field_simp
    have h3 : 2 * (N : ℝ) - 1 ≤ 3 * ((N : ℝ) - 1) := by linarith
    calc
      ((N : ℝ) - 1) * (‖1 + mobiusZ N w‖ / ‖1 - mobiusZ N w‖)
        ≤ ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (h2 ▸ h1) hN1_pos.le
      _ ≤ ((N : ℝ) - 1) * (3 * ((N : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left h3 hN1_pos.le
      _ = 3 * ((N : ℝ) - 1) ^ 2 := by ring
  rw [norm_div] at hmod
  rw [hre, hmod]
  constructor
  · rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) hdiv_lb
  · have h3 : 0 < ((N : ℝ) - 1) * (‖1 + mobiusZ N w‖ / ‖1 - mobiusZ N w‖) :=
      lt_of_lt_of_le (by norm_num) hdiv_lb
    calc
      Real.log (((N : ℝ) - 1) * (‖1 + mobiusZ N w‖ / ‖1 - mobiusZ N w‖))
        ≤ Real.log (3 * ((N : ℝ) - 1) ^ 2) := Real.log_le_log h3 hdiv_ub
      _ = Real.log 3 + Real.log (((N : ℝ) - 1) ^ 2) :=
        Real.log_mul (by norm_num) (pow_ne_zero 2 hN1_pos.ne')
      _ = approxL N + Real.log 3 := by
        rw [Real.log_pow, Nat.cast_ofNat, approxL]
        ring

private lemma approxS_im_lt {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    |(approxS (approxN δ) w).im| < Real.pi := by
  set N := approxN δ
  have hN : 9 ≤ N := by have := approxN_ge hδ; omega
  have hc1_lt := approxC1_lt_one hN
  have hc2_lt := approxC2_lt_one hN
  have hre1 : 0 < (1 + (approxC1 N : ℂ) * w).re := by
    have hnorm : |((approxC1 N : ℂ) * w).re| ≤ (approxC1 N : ℝ) := by
      calc
        |((approxC1 N : ℂ) * w).re| ≤ ‖(approxC1 N : ℂ) * w‖ := Complex.abs_re_le_norm _
        _ = (approxC1 N : ℝ) * ‖w‖ := by
          rw [norm_mul, norm_ratCast_of_nonneg (approxC1_pos hN).le]
        _ ≤ (approxC1 N : ℝ) := mul_le_of_le_one_right (approxC1_pos hN).le hw
    rw [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp hnorm).1]
  have hre2 : 0 < (1 - (approxC2 N : ℂ) * w).re := by
    have hnorm : |((approxC2 N : ℂ) * w).re| ≤ (approxC2 N : ℝ) := by
      calc
        |((approxC2 N : ℂ) * w).re| ≤ ‖(approxC2 N : ℂ) * w‖ := Complex.abs_re_le_norm _
        _ = (approxC2 N : ℝ) * ‖w‖ := by
          rw [norm_mul, norm_ratCast_of_nonneg (approxC2_pos hN).le]
        _ ≤ (approxC2 N : ℝ) := mul_le_of_le_one_right (approxC2_pos hN).le hw
    rw [Complex.sub_re, Complex.one_re]
    linarith [(abs_le.mp hnorm).2]
  have harg1 : |(1 + (approxC1 N : ℂ) * w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1)
  have harg2 : |(1 - (approxC2 N : ℂ) * w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre2)
  rw [approxS, Complex.sub_im, Complex.log_im, Complex.log_im]
  calc
    |(1 + (approxC1 N : ℂ) * w).arg - (1 - (approxC2 N : ℂ) * w).arg|
      ≤ |(1 + (approxC1 N : ℂ) * w).arg| + |(1 - (approxC2 N : ℂ) * w).arg| := abs_sub _ _
    _ < Real.pi / 2 + Real.pi / 2 := add_lt_add harg1 harg2
    _ = Real.pi := add_halves Real.pi

private lemma approxS_div_infDist_lt {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    infDist (approxS (approxN δ) w / (approxL (approxN δ) : ℂ)) unitInterval < effDelta δ / 2 ∧
      ‖approxS (approxN δ) w / (approxL (approxN δ) : ℂ)‖ < 2 := by
  set N := approxN δ
  set L := approxL N
  have hL : 12 / effDelta δ < L := approxL_gt δ
  have hL24 : 24 < L := approxL_gt_24 hδ
  have hLpos : 0 < L := by linarith
  have hre := approxS_re_bounds hδ hw
  have him := approxS_im_lt hδ hw
  have hlog3 : Real.log 3 < 2 := Real.log_three_lt_d9.trans (by norm_num)
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have heL : 12 < effDelta δ * L := by
    have h := (div_lt_iff₀ (effDelta_pos hδ)).mp hL
    linarith
  have hdiv_re : (approxS N w / (L : ℂ)).re = (approxS N w).re / L :=
    Complex.div_ofReal_re _ _
  have hdiv_im : (approxS N w / (L : ℂ)).im = (approxS N w).im / L :=
    Complex.div_ofReal_im _ _
  have hre_lb : -(effDelta δ / 6) < (approxS N w).re / L := by
    have h1 : -(2 : ℝ) < (approxS N w).re := by linarith [hre.1]
    have h2 : -2 / L < (approxS N w).re / L := div_lt_div_of_pos_right h1 hLpos
    have h3 : -(effDelta δ / 6) < -2 / L := by
      rw [neg_div, neg_lt_neg_iff, div_lt_div_iff₀ hLpos (by norm_num)]
      linarith
    exact h3.trans h2
  have hre_ub : (approxS N w).re / L < 1 + effDelta δ / 6 := by
    have h1 : (approxS N w).re < L + 2 := by linarith [hre.2]
    have h2 : (approxS N w).re / L < 1 + 2 / L := by
      calc
        (approxS N w).re / L < (L + 2) / L := div_lt_div_of_pos_right h1 hLpos
        _ = 1 + 2 / L := by field_simp
    have h3 : 2 / L < effDelta δ / 6 := by
      rw [div_lt_div_iff₀ hLpos (by norm_num)]
      linarith
    linarith
  have him_ub : |(approxS N w).im / L| < effDelta δ / 3 := by
    rw [abs_div, abs_of_pos hLpos]
    have h1 : |(approxS N w).im| / L < 4 / L := div_lt_div_of_pos_right (him.trans hpi4) hLpos
    have h2 : 4 / L < effDelta δ / 3 := by
      rw [div_lt_div_iff₀ hLpos (by norm_num)]
      linarith
    exact h1.trans h2
  let t₀ : ℝ := min (max ((approxS N w / (L : ℂ)).re) 0) 1
  have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hre_diff : |(approxS N w / (L : ℂ)).re - t₀| < effDelta δ / 6 := by
    dsimp only [t₀]
    rw [hdiv_re]
    rcases le_total ((approxS N w).re / L) 0 with h0 | h0
    · rw [max_eq_right h0, min_eq_left zero_le_one, sub_zero, abs_of_nonpos h0]
      linarith
    · rcases le_total ((approxS N w).re / L) 1 with h1 | h1
      · rw [max_eq_left h0, min_eq_left h1, sub_self, abs_zero]
        exact div_pos (effDelta_pos hδ) (by norm_num)
      · rw [max_eq_left h0, min_eq_right h1, abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
  have hdist : infDist (approxS N w / (L : ℂ)) unitInterval < effDelta δ / 2 := by
    refine lt_of_le_of_lt (infDist_le_dist_of_mem (ofReal_mem_unitInterval ht₀)) ?_
    rw [Complex.dist_eq]
    have hle := Complex.norm_le_abs_re_add_abs_im (approxS N w / (L : ℂ) - (t₀ : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      at hle
    rw [hdiv_im] at hle
    linarith
  have hnorm : ‖approxS N w / (L : ℂ)‖ < 2 := by
    have hle := Complex.norm_le_abs_re_add_abs_im (approxS N w / (L : ℂ))
    rw [hdiv_re, hdiv_im] at hle
    have heff := effDelta_le_half δ
    have hre_abs : |(approxS N w).re / L| < 1 + effDelta δ / 6 := by
      rw [abs_lt]
      exact ⟨by linarith [effDelta_pos hδ], hre_ub⟩
    linarith
  exact ⟨hdist, hnorm⟩

private noncomputable def approxDegD (δ : ℝ) : ℕ :=
  let N := approxN δ
  Nat.ceil (2 * ((N : ℝ) - 1) ^ 2 * Real.log (16 * ((N : ℝ) - 1) ^ 2 / effDelta δ)) + 1

private lemma approxDegD_ge_two {δ : ℝ} (hδ : 0 < δ) : 2 ≤ approxDegD δ := by
  have hN : 4105 ≤ approxN δ := approxN_ge hδ
  have hNr : (4105 : ℝ) ≤ (approxN δ : ℝ) := by exact_mod_cast hN
  have hN1_ge : (1 : ℝ) ≤ (approxN δ : ℝ) - 1 := by linarith
  have hN1_sq : (1 : ℝ) ≤ ((approxN δ : ℝ) - 1) ^ 2 := one_le_pow₀ hN1_ge
  have hpos := effDelta_pos hδ
  have hle := effDelta_le_half δ
  have harg : 1 < 16 * ((approxN δ : ℝ) - 1) ^ 2 / effDelta δ := by
    rw [one_lt_div hpos]
    linarith
  have hlog : 0 < Real.log (16 * ((approxN δ : ℝ) - 1) ^ 2 / effDelta δ) := Real.log_pos harg
  have hmul :
      0 < 2 * ((approxN δ : ℝ) - 1) ^ 2 * Real.log (16 * ((approxN δ : ℝ) - 1) ^ 2 / effDelta δ) :=
    mul_pos (by linarith) hlog
  have hceil : 1 ≤ Nat.ceil
      (2 * ((approxN δ : ℝ) - 1) ^ 2 * Real.log (16 * ((approxN δ : ℝ) - 1) ^ 2 / effDelta δ)) :=
    Nat.ceil_pos.mpr hmul
  exact Nat.add_le_add_right hceil 1

private lemma approxDegD_le {δ : ℝ} (hδ : 0 < δ) :
    (approxDegD δ : ℝ) ≤ Real.exp (16 / effDelta δ) := by
  set d := effDelta δ
  set N := approxN δ
  have hd_pos : 0 < d := effDelta_pos hδ
  have hd_le : d ≤ 1 / 2 := effDelta_le_half δ
  have h1d : 2 ≤ 1 / d := by rw [le_div_iff₀ hd_pos]; linarith
  have hN : 4105 ≤ N := approxN_ge hδ
  have hNr : (4105 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_ge : (1 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hN1_sq : (1 : ℝ) ≤ ((N : ℝ) - 1) ^ 2 := one_le_pow₀ hN1_ge
  have h2N : 2 * ((N : ℝ) - 1) ^ 2 ≤ 8 * Real.exp (12 / d) := approxN_two_sq_le hδ
  have h1d_exp : 1 / d ≤ Real.exp (1 / d) := by
    have := Real.add_one_le_exp (1 / d)
    linarith
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h130 : (130 : ℝ) < Real.exp 5 := by
    have : (130 : ℝ) < 2.7 ^ 5 := by norm_num
    have hpow : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    rw [← Real.exp_natCast_mul, mul_one] at hpow
    exact this.trans hpow
  have h5_le : (5 : ℝ) ≤ 3 / d := by rw [le_div_iff₀ hd_pos]; linarith
  have h130_exp : (130 : ℝ) ≤ Real.exp (3 / d) := h130.le.trans (Real.exp_le_exp.mpr h5_le)
  have harg_pos : 0 < 16 * ((N : ℝ) - 1) ^ 2 / d := by positivity
  have harg_le : 16 * ((N : ℝ) - 1) ^ 2 / d ≤ Real.exp (16 / d) := by
    calc
      16 * ((N : ℝ) - 1) ^ 2 / d = 8 * (2 * ((N : ℝ) - 1) ^ 2) * (1 / d) := by ring
      _ ≤ 8 * (8 * Real.exp (12 / d)) * Real.exp (1 / d) := by gcongr
      _ = 64 * (Real.exp (12 / d) * Real.exp (1 / d)) := by ring
      _ = 64 * Real.exp (13 / d) := by
        rw [← Real.exp_add, show 12 / d + 1 / d = 13 / d by ring]
      _ ≤ 130 * Real.exp (13 / d) := by gcongr; norm_num
      _ ≤ Real.exp (3 / d) * Real.exp (13 / d) := by gcongr
      _ = Real.exp (16 / d) := by rw [← Real.exp_add]; congr 1; ring
  have hlog_le : Real.log (16 * ((N : ℝ) - 1) ^ 2 / d) ≤ 16 / d := by
    rw [← Real.log_exp (16 / d)]
    exact Real.log_le_log harg_pos harg_le
  have harg_ge1 : 1 ≤ 16 * ((N : ℝ) - 1) ^ 2 / d := by rw [le_div_iff₀ hd_pos]; linarith
  have hlog_nn : 0 ≤ Real.log (16 * ((N : ℝ) - 1) ^ 2 / d) := Real.log_nonneg harg_ge1
  have hD_ceil : (approxDegD δ : ℝ) ≤
      2 * ((N : ℝ) - 1) ^ 2 * Real.log (16 * ((N : ℝ) - 1) ^ 2 / d) + 2 := by
    have hlt : ((Nat.ceil (2 * ((N : ℝ) - 1) ^ 2 *
        Real.log (16 * ((N : ℝ) - 1) ^ 2 / d)) : ℕ) : ℝ) <
        2 * ((N : ℝ) - 1) ^ 2 * Real.log (16 * ((N : ℝ) - 1) ^ 2 / d) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by positivity) hlog_nn)
    dsimp only [approxDegD]
    push_cast
    linarith
  calc
    (approxDegD δ : ℝ) ≤ (8 * Real.exp (12 / d)) * (16 / d) + 2 := by
      refine hD_ceil.trans ?_
      have := mul_le_mul h2N hlog_le hlog_nn (by positivity)
      linarith
    _ = 128 * Real.exp (12 / d) * (1 / d) + 2 := by ring
    _ ≤ 128 * Real.exp (12 / d) * Real.exp (1 / d) + 2 := by gcongr
    _ = 128 * Real.exp (13 / d) + 2 := by
      rw [mul_assoc, ← Real.exp_add, show 12 / d + 1 / d = 13 / d by ring]
    _ ≤ 130 * Real.exp (13 / d) := by
      have : (1 : ℝ) ≤ Real.exp (13 / d) := Real.one_le_exp (by positivity)
      linarith
    _ ≤ Real.exp (3 / d) * Real.exp (13 / d) := by gcongr
    _ = Real.exp (16 / d) := by rw [← Real.exp_add]; congr 1; ring

private noncomputable def rawConformalPoly (N D : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.Icc 1 D,
    Polynomial.C (((-1 : ℚ) ^ (j + 1) * (approxC1 N) ^ j + (approxC2 N) ^ j) / j) *
      Polynomial.X ^ j

private lemma rawConformalPoly_coeff_zero (N D : ℕ) :
    (rawConformalPoly N D).coeff 0 = 0 := by
  simp only [rawConformalPoly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · omega
  · rfl

private lemma rawConformalPoly_eval_eq_logTaylor (N D : ℕ) (w : ℂ) :
    ((rawConformalPoly N D).map (algebraMap ℚ ℂ)).eval w =
      Complex.logTaylor (D + 1) ((approxC1 N : ℂ) * w) -
        Complex.logTaylor (D + 1) (-(approxC2 N : ℂ) * w) := by
  have hlogT (z : ℂ) : Complex.logTaylor (D + 1) z =
      ∑ j ∈ Finset.Icc 1 D, (-1 : ℂ) ^ (j + 1) * z ^ j / j := by
    rw [Complex.logTaylor, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ D)]
    simp only [pow_zero, CharP.cast_eq_zero, div_zero, zero_add]
    have hIco : Finset.Ico 1 (D + 1) = Finset.Icc 1 D := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
  rw [hlogT, hlogT, ← Finset.sum_sub_distrib]
  simp only [rawConformalPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [eq_ratCast]
  push_cast
  have hneg : (-((approxC2 N : ℂ) * w)) ^ j = (-1 : ℂ) ^ j * ((approxC2 N : ℂ) * w) ^ j := by
    rw [← neg_one_mul, mul_pow]
  rw [show (-(approxC2 N : ℂ) * w) = -((approxC2 N : ℂ) * w) by ring, hneg]
  have hsign : (-1 : ℂ) ^ (j + 1) * ((-1 : ℂ) ^ j * ((approxC2 N : ℂ) * w) ^ j) =
      -((approxC2 N : ℂ) * w) ^ j := by
    rw [← mul_assoc, ← pow_add, show j + 1 + j = 2 * j + 1 by ring, pow_add, pow_mul]
    simp
  rw [hsign, mul_pow, mul_pow]
  ring

private lemma approxS_sub_rawConformalPoly_norm_le {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖approxS (approxN δ) w - ((rawConformalPoly (approxN δ) (approxDegD δ)).map
      (algebraMap ℚ ℂ)).eval w‖ ≤ effDelta δ / 4 := by
  set N := approxN δ
  set D := approxDegD δ
  set d := effDelta δ
  have hN : 9 ≤ N := by have := approxN_ge hδ; omega
  have hNr : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hd_pos : 0 < d := effDelta_pos hδ
  have hc1_lt := approxC1_lt_one hN
  have hc2_lt := approxC2_lt_one hN
  have hc1_le := approxC1_le_approxC2 hN
  have hc1_w : ‖(approxC1 N : ℂ) * w‖ < 1 := by
    rw [norm_mul, norm_ratCast_of_nonneg (approxC1_pos hN).le]
    exact (mul_le_of_le_one_right (approxC1_pos hN).le hw).trans_lt hc1_lt
  have hc2_w : ‖-(approxC2 N : ℂ) * w‖ < 1 := by
    rw [norm_mul, norm_neg, norm_ratCast_of_nonneg (approxC2_pos hN).le]
    exact (mul_le_of_le_one_right (approxC2_pos hN).le hw).trans_lt hc2_lt
  have ht1 := Complex.norm_log_sub_logTaylor_le D hc1_w
  have ht2 := Complex.norm_log_sub_logTaylor_le D hc2_w
  have hsub12 : approxS N w - ((rawConformalPoly N D).map (algebraMap ℚ ℂ)).eval w =
      (Complex.log (1 + (approxC1 N : ℂ) * w) - Complex.logTaylor (D + 1) ((approxC1 N : ℂ) * w)) -
      (Complex.log (1 + -(approxC2 N : ℂ) * w) -
        Complex.logTaylor (D + 1) (-(approxC2 N : ℂ) * w)) := by
    rw [rawConformalPoly_eval_eq_logTaylor, approxS,
      show (1 : ℂ) - (approxC2 N : ℂ) * w = 1 + -(approxC2 N : ℂ) * w by ring]
    ring
  have h1c2 : (1 - (approxC2 N : ℝ))⁻¹ = 2 * ((N : ℝ) - 1) ^ 2 := by
    rw [one_sub_approxC2, inv_inv]
  have hb1 : ‖(approxC1 N : ℂ) * w‖ ^ (D + 1) * (1 - ‖(approxC1 N : ℂ) * w‖)⁻¹ / (D + 1) ≤
      (approxC2 N : ℝ) ^ D * (2 * ((N : ℝ) - 1) ^ 2) := by
    have hnorm1 : ‖(approxC1 N : ℂ) * w‖ ≤ (approxC2 N : ℝ) := by
      rw [norm_mul, norm_ratCast_of_nonneg (approxC1_pos hN).le]
      exact (mul_le_of_le_one_right (approxC1_pos hN).le hw).trans hc1_le
    have hc2_pow_nn : 0 ≤ (approxC2 N : ℝ) ^ D := pow_nonneg (approxC2_pos hN).le D
    have hpow : ‖(approxC1 N : ℂ) * w‖ ^ (D + 1) ≤ (approxC2 N : ℝ) ^ D := by
      calc
        ‖(approxC1 N : ℂ) * w‖ ^ (D + 1) ≤ (approxC2 N : ℝ) ^ (D + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm1 _
        _ = (approxC2 N : ℝ) ^ D * (approxC2 N : ℝ) := pow_succ _ _
        _ ≤ (approxC2 N : ℝ) ^ D * 1 := mul_le_mul_of_nonneg_left hc2_lt.le hc2_pow_nn
        _ = (approxC2 N : ℝ) ^ D := mul_one _
    have hinv : (1 - ‖(approxC1 N : ℂ) * w‖)⁻¹ ≤ 2 * ((N : ℝ) - 1) ^ 2 := by
      rw [← h1c2]
      exact inv_anti₀ (by linarith [hc2_lt]) (by linarith)
    have hD1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ D from Nat.cast_nonneg D]
    calc
      ‖(approxC1 N : ℂ) * w‖ ^ (D + 1) * (1 - ‖(approxC1 N : ℂ) * w‖)⁻¹ / (D + 1)
        ≤ ‖(approxC1 N : ℂ) * w‖ ^ (D + 1) * (1 - ‖(approxC1 N : ℂ) * w‖)⁻¹ :=
          div_le_self (mul_nonneg (pow_nonneg (norm_nonneg _) _) (inv_nonneg.mpr (by linarith))) hD1
      _ ≤ (approxC2 N : ℝ) ^ D * (2 * ((N : ℝ) - 1) ^ 2) :=
          mul_le_mul hpow hinv (inv_nonneg.mpr (by linarith)) hc2_pow_nn
  have hb2 : ‖-(approxC2 N : ℂ) * w‖ ^ (D + 1) * (1 - ‖-(approxC2 N : ℂ) * w‖)⁻¹ / (D + 1) ≤
      (approxC2 N : ℝ) ^ D * (2 * ((N : ℝ) - 1) ^ 2) := by
    have hnorm2 : ‖-(approxC2 N : ℂ) * w‖ ≤ (approxC2 N : ℝ) := by
      rw [norm_mul, norm_neg, norm_ratCast_of_nonneg (approxC2_pos hN).le]
      exact mul_le_of_le_one_right (approxC2_pos hN).le hw
    have hc2_pow_nn : 0 ≤ (approxC2 N : ℝ) ^ D := pow_nonneg (approxC2_pos hN).le D
    have hpow : ‖-(approxC2 N : ℂ) * w‖ ^ (D + 1) ≤ (approxC2 N : ℝ) ^ D := by
      calc
        ‖-(approxC2 N : ℂ) * w‖ ^ (D + 1) ≤ (approxC2 N : ℝ) ^ (D + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm2 _
        _ = (approxC2 N : ℝ) ^ D * (approxC2 N : ℝ) := pow_succ _ _
        _ ≤ (approxC2 N : ℝ) ^ D * 1 := mul_le_mul_of_nonneg_left hc2_lt.le hc2_pow_nn
        _ = (approxC2 N : ℝ) ^ D := mul_one _
    have hinv : (1 - ‖-(approxC2 N : ℂ) * w‖)⁻¹ ≤ 2 * ((N : ℝ) - 1) ^ 2 := by
      rw [← h1c2]
      exact inv_anti₀ (by linarith [hc2_lt]) (by linarith)
    have hD1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ D from Nat.cast_nonneg D]
    calc
      ‖-(approxC2 N : ℂ) * w‖ ^ (D + 1) * (1 - ‖-(approxC2 N : ℂ) * w‖)⁻¹ / (D + 1)
        ≤ ‖-(approxC2 N : ℂ) * w‖ ^ (D + 1) * (1 - ‖-(approxC2 N : ℂ) * w‖)⁻¹ :=
          div_le_self (mul_nonneg (pow_nonneg (norm_nonneg _) _) (inv_nonneg.mpr (by linarith))) hD1
      _ ≤ (approxC2 N : ℝ) ^ D * (2 * ((N : ℝ) - 1) ^ 2) :=
          mul_le_mul hpow hinv (inv_nonneg.mpr (by linarith)) hc2_pow_nn
  have hc2_pow : (approxC2 N : ℝ) ^ D ≤ d / (16 * ((N : ℝ) - 1) ^ 2) := by
    have hce : (approxC2 N : ℝ) ≤ Real.exp (-(1 - (approxC2 N : ℝ))) := by
      have := Real.add_one_le_exp (-(1 - (approxC2 N : ℝ)))
      linarith
    have hD_ge : Real.log (16 * ((N : ℝ) - 1) ^ 2 / d) ≤
        (D : ℝ) * (1 - (approxC2 N : ℝ)) := by
      have hceil : 2 * ((N : ℝ) - 1) ^ 2 * Real.log (16 * ((N : ℝ) - 1) ^ 2 / d) ≤ D :=
        (Nat.le_ceil _).trans (by dsimp [D, approxDegD]; exact_mod_cast Nat.le_succ _)
      have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      rw [one_sub_approxC2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have harg_pos : 0 < 16 * ((N : ℝ) - 1) ^ 2 / d := by positivity
    calc
      (approxC2 N : ℝ) ^ D ≤ (Real.exp (-(1 - (approxC2 N : ℝ)))) ^ D :=
        pow_le_pow_left₀ (approxC2_pos hN).le hce _
      _ = Real.exp (-((D : ℝ) * (1 - (approxC2 N : ℝ)))) := by
        rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-Real.log (16 * ((N : ℝ) - 1) ^ 2 / d)) :=
        Real.exp_le_exp.mpr (neg_le_neg hD_ge)
      _ = d / (16 * ((N : ℝ) - 1) ^ 2) := by
        rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
  rw [hsub12]
  calc
    ‖(Complex.log (1 + (approxC1 N : ℂ) * w) -
          Complex.logTaylor (D + 1) ((approxC1 N : ℂ) * w)) -
        (Complex.log (1 + -(approxC2 N : ℂ) * w) -
          Complex.logTaylor (D + 1) (-(approxC2 N : ℂ) * w))‖
      ≤ ‖Complex.log (1 + (approxC1 N : ℂ) * w) -
            Complex.logTaylor (D + 1) ((approxC1 N : ℂ) * w)‖ +
          ‖Complex.log (1 + -(approxC2 N : ℂ) * w) -
            Complex.logTaylor (D + 1) (-(approxC2 N : ℂ) * w)‖ := norm_sub_le _ _
    _ ≤ 2 * ((approxC2 N : ℝ) ^ D * (2 * ((N : ℝ) - 1) ^ 2)) := by
        linarith [ht1.trans hb1, ht2.trans hb2]
    _ ≤ 2 * ((d / (16 * ((N : ℝ) - 1) ^ 2)) * (2 * ((N : ℝ) - 1) ^ 2)) := by gcongr
    _ = d / 4 := by
      have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring

private noncomputable def approxScale (δ : ℝ) : ℚ :=
  (rawConformalPoly (approxN δ) (approxDegD δ)).eval (approxW0 (approxN δ))

private lemma approxScale_bounds {δ : ℝ} (hδ : 0 < δ) :
    |(approxScale δ : ℝ) - approxL (approxN δ)| ≤ effDelta δ / 4 ∧ 23 < (approxScale δ : ℝ) := by
  set N := approxN δ
  set D := approxDegD δ
  have hN : 9 ≤ N := by have := approxN_ge hδ; omega
  have hw0 : ‖(approxW0 N : ℂ)‖ ≤ 1 := by
    rw [norm_ratCast_of_nonneg (approxW0_pos hN).le]
    exact (approxW0_lt_one hN).le
  have hsub := approxS_sub_rawConformalPoly_norm_le hδ hw0
  rw [approxS_eval_w0 hN] at hsub
  have hev : ((rawConformalPoly N D).map (algebraMap ℚ ℂ)).eval (approxW0 N : ℂ) =
      ((approxScale δ : ℝ) : ℂ) := by
    rw [approxScale, show (approxW0 N : ℂ) = (algebraMap ℚ ℂ) (approxW0 N) by simp,
      Polynomial.eval_map_apply, eq_ratCast]
    push_cast
    rfl
  rw [hev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hsub
  have hL := approxL_gt_24 hδ
  have hd := effDelta_le_half δ
  have h23 : 23 < (approxScale δ : ℝ) := by linarith [(abs_le.mp hsub).1]
  exact ⟨hsub, h23⟩

/-- Rational conformal polynomial `φ_δ : ℚ[X]` mapping `0 ↦ 0`, `intervalConformalTarget δ ↦ 1`,
and the closed unit disc `{w : ℂ | ‖w‖ ≤ 1}` into `Complex.unitIntervalNbhd δ`. -/
noncomputable def intervalConformalPoly (δ : ℝ) : ℚ[X] :=
  Polynomial.C (approxScale δ)⁻¹ * rawConformalPoly (approxN δ) (approxDegD δ)

/-- Rational evaluation point `w₀ ∈ (0, 1)` at which `intervalConformalPoly δ` takes value `1`. -/
noncomputable def intervalConformalTarget (δ : ℝ) : ℚ := approxW0 (approxN δ)

/-- Degree bound `D(δ)` of the conformal polynomial `intervalConformalPoly δ`. -/
noncomputable def intervalConformalDeg (δ : ℝ) : ℕ := approxDegD δ

/-- Scale parameter `S(δ) = 2 (N(δ) - 1)²` controlling `(1 - intervalConformalTarget δ)⁻¹`. -/
noncomputable def intervalConformalScale (δ : ℝ) : ℕ := 2 * (approxN δ - 1) ^ 2

private lemma intervalConformalPoly_eq (δ : ℝ) :
    intervalConformalPoly δ =
      Polynomial.C (approxScale δ)⁻¹ * rawConformalPoly (approxN δ) (approxDegD δ) := rfl

private lemma intervalConformalTarget_eq (δ : ℝ) :
    intervalConformalTarget δ = approxW0 (approxN δ) := rfl

private lemma intervalConformalDeg_eq (δ : ℝ) :
    intervalConformalDeg δ = approxDegD δ := rfl

private lemma intervalConformalScale_eq (δ : ℝ) :
    intervalConformalScale δ = 2 * (approxN δ - 1) ^ 2 := rfl

/-- The constant coefficient of `intervalConformalPoly δ` vanishes. -/
@[simp]
theorem intervalConformalPoly_coeff_zero (δ : ℝ) : (intervalConformalPoly δ).coeff 0 = 0 := by
  simp [intervalConformalPoly_eq, rawConformalPoly_coeff_zero]

/-- `intervalConformalPoly δ` evaluates to `0` at `0`. -/
@[simp]
theorem intervalConformalPoly_eval_zero (δ : ℝ) : (intervalConformalPoly δ).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, intervalConformalPoly_coeff_zero]

/-- For `δ > 0`, `intervalConformalTarget δ` is positive. -/
theorem intervalConformalTarget_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < (intervalConformalTarget δ : ℝ) :=
  approxW0_pos (by have := approxN_ge hδ; omega)

/-- For `δ > 0`, `intervalConformalTarget δ` is strictly less than `1`. -/
theorem intervalConformalTarget_lt_one {δ : ℝ} (hδ : 0 < δ) :
    (intervalConformalTarget δ : ℝ) < 1 :=
  approxW0_lt_one (by have := approxN_ge hδ; omega)

/-- For `δ > 0`, `intervalConformalDeg δ ≥ 2` (in particular positive). -/
theorem intervalConformalDeg_pos {δ : ℝ} (hδ : 0 < δ) : 0 < intervalConformalDeg δ :=
  lt_of_lt_of_le (by norm_num) (approxDegD_ge_two hδ)

/-- For `δ > 0`, `intervalConformalScale δ` is positive. -/
theorem intervalConformalScale_pos {δ : ℝ} (hδ : 0 < δ) : 0 < intervalConformalScale δ := by
  have h1 : 1 < approxN δ := by have := approxN_ge hδ; omega
  have hpos : 0 < approxN δ - 1 := Nat.sub_pos_of_lt h1
  rw [intervalConformalScale_eq]
  positivity

/-- Lower bound on `1 - intervalConformalTarget δ` in terms of `intervalConformalScale δ`. -/
theorem one_sub_intervalConformalTarget_ge {δ : ℝ} (hδ : 0 < δ) :
    ((intervalConformalScale δ : ℝ))⁻¹ ≤ 1 - (intervalConformalTarget δ : ℝ) := by
  have hN : 9 ≤ approxN δ := by have := approxN_ge hδ; omega
  have h1 : 1 ≤ approxN δ := by omega
  rw [intervalConformalScale_eq, intervalConformalTarget_eq]
  push_cast [Nat.cast_sub h1]
  exact one_sub_approxW0_ge hN

/-- `intervalConformalPoly δ` maps `intervalConformalTarget δ` to `1`. -/
theorem intervalConformalPoly_eval_target {δ : ℝ} (hδ : 0 < δ) :
    (intervalConformalPoly δ).eval (intervalConformalTarget δ) = 1 := by
  have hpos : (approxScale δ : ℝ) ≠ 0 := by linarith [(approxScale_bounds hδ).2]
  have hq : approxScale δ ≠ 0 := by exact_mod_cast hpos
  rw [intervalConformalPoly_eq, intervalConformalTarget_eq, Polynomial.eval_mul,
    Polynomial.eval_C]
  exact inv_mul_cancel₀ hq

/-- The degree of `intervalConformalPoly δ` is at most `intervalConformalDeg δ`. -/
theorem intervalConformalPoly_natDegree_le (δ : ℝ) :
    (intervalConformalPoly δ).natDegree ≤ intervalConformalDeg δ := by
  rw [intervalConformalPoly_eq, intervalConformalDeg_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le j).trans hj.2)

/-- Exponential bound on `intervalConformalDeg δ`. -/
theorem intervalConformalDeg_le {δ : ℝ} (hδ : 0 < δ) :
    (intervalConformalDeg δ : ℝ) ≤ Real.exp (16 / min δ (1 / 2)) :=
  approxDegD_le hδ

/-- Exponential bound on `intervalConformalScale δ`. -/
theorem intervalConformalScale_le {δ : ℝ} (hδ : 0 < δ) :
    (intervalConformalScale δ : ℝ) ≤ 8 * Real.exp (12 / min δ (1 / 2)) := by
  have h1 : 1 ≤ approxN δ := by have := approxN_ge hδ; omega
  rw [intervalConformalScale_eq]
  push_cast [Nat.cast_sub h1]
  exact approxN_two_sq_le hδ

/-- Lower bound `intervalConformalScale δ ≥ 2 * 4096^2` for `δ > 0`. -/
theorem intervalConformalScale_ge {δ : ℝ} (hδ : 0 < δ) :
    2 * 4096 ^ 2 ≤ intervalConformalScale δ := by
  have hN1 : 4096 ≤ approxN δ - 1 := by have := approxN_ge hδ; omega
  rw [intervalConformalScale_eq]
  gcongr

/-- Conformal mapping property: `intervalConformalPoly δ` maps the closed unit disc `{w | ‖w‖ ≤ 1}`
into `Complex.unitIntervalNbhd δ`. -/
theorem intervalConformalPoly_mapsTo {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ((intervalConformalPoly δ).map (algebraMap ℚ ℂ)).eval w ∈ unitIntervalNbhd δ := by
  set N := approxN δ
  set D := approxDegD δ
  set L := approxL N
  set d := effDelta δ
  have hd_pos : 0 < d := effDelta_pos hδ
  obtain ⟨hscale_diff, hscale_gt⟩ := approxScale_bounds hδ
  obtain ⟨hS_dist, hS_norm⟩ := approxS_div_infDist_lt hδ hw
  have hS_err := approxS_sub_rawConformalPoly_norm_le hδ hw
  have hLpos : 0 < L := by linarith [approxL_gt_24 hδ]
  have hα_pos : 0 < (approxScale δ : ℝ) := by linarith
  have hdiff : ((intervalConformalPoly δ).map (algebraMap ℚ ℂ)).eval w - approxS N w / (L : ℂ) =
      (((rawConformalPoly N D).map (algebraMap ℚ ℂ)).eval w - approxS N w) /
        ((approxScale δ : ℝ) : ℂ) +
      (approxS N w / (L : ℂ)) * (((L : ℝ) - (approxScale δ : ℝ) : ℝ) : ℂ) /
        ((approxScale δ : ℝ) : ℂ) := by
    rw [intervalConformalPoly_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_C, show ((algebraMap ℚ ℂ) (approxScale δ)⁻¹) =
        (((approxScale δ : ℝ) : ℂ))⁻¹ by rw [eq_ratCast, Rat.cast_inv]; push_cast; rfl]
    have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLpos.ne'
    have hα0 : ((approxScale δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    field_simp
    push_cast
    ring
  have hdiff_norm :
      ‖((intervalConformalPoly δ).map (algebraMap ℚ ℂ)).eval w - approxS N w / (L : ℂ)‖ <
        d / 4 := by
    rw [hdiff]
    have h1 : ‖(((rawConformalPoly N D).map (algebraMap ℚ ℂ)).eval w - approxS N w) /
        ((approxScale δ : ℝ) : ℂ)‖ ≤ (d / 4) / 23 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, norm_sub_rev]
      exact div_le_div₀ (by positivity) hS_err (by norm_num) hscale_gt.le
    have h2 : ‖(approxS N w / (L : ℂ)) * (((L : ℝ) - (approxScale δ : ℝ) : ℝ) : ℂ) /
        ((approxScale δ : ℝ) : ℂ)‖ ≤ 2 * (d / 4) / 23 := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hα_pos.le, Real.norm_eq_abs, abs_sub_comm]
      exact div_le_div₀ (by positivity) (mul_le_mul hS_norm.le hscale_diff (abs_nonneg _)
        (by norm_num)) (by norm_num) hscale_gt.le
    refine (norm_add_le _ _).trans_lt ?_
    linarith
  have hinf :
      infDist (((intervalConformalPoly δ).map (algebraMap ℚ ℂ)).eval w) unitInterval < d := by
    calc
      infDist (((intervalConformalPoly δ).map (algebraMap ℚ ℂ)).eval w) unitInterval
        ≤ infDist (approxS N w / (L : ℂ)) unitInterval +
            dist (((intervalConformalPoly δ).map (algebraMap ℚ ℂ)).eval w)
              (approxS N w / (L : ℂ)) := infDist_le_infDist_add_dist
      _ = infDist (approxS N w / (L : ℂ)) unitInterval +
            ‖((intervalConformalPoly δ).map (algebraMap ℚ ℂ)).eval w -
              approxS N w / (L : ℂ)‖ := by rw [Complex.dist_eq]
      _ < d / 2 + d / 4 := add_lt_add hS_dist hdiff_norm
      _ < d := by linarith
  exact unitIntervalNbhd_mono (effDelta_le_self δ) hinf

end Complex
