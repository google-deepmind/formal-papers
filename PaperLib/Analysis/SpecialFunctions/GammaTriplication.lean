/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.Polygamma

import TauCeti.Analysis.SpecialFunctions.Gamma.Multiplication

/-!
# Gauss Triplication Formula for Gamma and Polygamma

This module specializes `TauCeti.Analysis.SpecialFunctions.Gamma.Multiplication`'s Gauss
multiplication formula to the triplication formula for `Real.Gamma` on `(0, ∞)` and derives the
corresponding triplication formulas for `Real.digamma` and `Real.polygamma` of order `m ≥ 1`.

## Main declarations

* `Real.Gamma_mul_Gamma_add_one_third_mul_add_two_thirds_of_pos`: Gauss triplication formula
  `Γ(x) * Γ(x + 1 / 3) * Γ(x + 2 / 3) = 2 * π * 3 ^ (1 / 2 - 3 * x) * Γ(3 * x)` for `0 < x`.
* `Real.digamma_three_mul_of_pos`: Gauss triplication formula for `Real.digamma` on `(0, ∞)`.
* `Real.three_pow_mul_polygamma_three_mul_of_pos`: Gauss triplication formula
  `3 ^ (m + 1) * ψ^(m)(3 * x) = ψ^(m)(x) + ψ^(m)(x + 1 / 3) + ψ^(m)(x + 2 / 3)` for `m ≥ 1`
  and `0 < x`.

## References

* Vincent Nguyen, *On Some Series Involving Harmonic and Skew-Harmonic Numbers*,
  arXiv:2304.11614 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-- **Gauss triplication formula for `Real.Gamma`** on `(0, ∞)`:
`Γ(x) * Γ(x + 1 / 3) * Γ(x + 2 / 3) = 2 * π * 3 ^ (1 / 2 - 3 * x) * Γ(3 * x)`. -/
theorem Gamma_mul_Gamma_add_one_third_mul_add_two_thirds_of_pos {x : ℝ} (_hx : 0 < x) :
    Gamma x * Gamma (x + 1 / 3) * Gamma (x + 2 / 3) =
      2 * Real.pi * (3 : ℝ) ^ (1 / 2 - 3 * x) * Gamma (3 * x) := by
  have h := Real.prod_Gamma_add_div (by norm_num : 0 < 3) x
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero,
    zero_div, add_zero, Nat.cast_one, Nat.cast_ofNat] at h
  rw [h]
  norm_num

private lemma nonpole_of_pos {y : ℝ} (hy : 0 < y) (k : ℕ) : y ≠ -(k : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma hasDerivAt_log_Gamma_add_const {x c : ℝ} (hxc : 0 < x + c) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Gamma (t + c))) (digamma (x + c)) x := by
  simpa [Function.comp_def] using
    (hasDerivAt_log_Gamma (nonpole_of_pos hxc)).comp x ((hasDerivAt_id x).add_const c)

/-- **Gauss triplication formula for `Real.digamma`** on `(0, ∞)`:
`3 * ψ(3 * x) = ψ(x) + ψ(x + 1 / 3) + ψ(x + 2 / 3) + 3 * log 3`. -/
theorem digamma_three_mul_of_pos {x : ℝ} (hx : 0 < x) :
    3 * digamma (3 * x) =
      digamma x + digamma (x + 1 / 3) + digamma (x + 2 / 3) + 3 * Real.log 3 := by
  let L : ℝ → ℝ := fun t ↦
    Real.log (Gamma t) + Real.log (Gamma (t + 1 / 3)) + Real.log (Gamma (t + 2 / 3))
  let R : ℝ → ℝ := fun t ↦
    Real.log (2 * Real.pi) + (1 / 2 - 3 * t) * Real.log 3 + Real.log (Gamma (3 * t))
  have hev : L =ᶠ[𝓝 x] R := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    have htri := congrArg Real.log (Gamma_mul_Gamma_add_one_third_mul_add_two_thirds_of_pos ht)
    have h1 : Gamma t ≠ 0 := (Gamma_pos_of_pos ht).ne'
    have h2 : Gamma (t + 1 / 3) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have h3 : Gamma (t + 2 / 3) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have h3t : Gamma (3 * t) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    have hpow : (3 : ℝ) ^ (1 / 2 - 3 * t) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    dsimp only [L, R]
    rw [Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2,
      Real.log_mul (mul_ne_zero h2pi hpow) h3t, Real.log_mul h2pi hpow,
      Real.log_rpow (by norm_num)] at htri
    exact htri
  have hdL : HasDerivAt L (digamma x + digamma (x + 1 / 3) + digamma (x + 2 / 3)) x := by
    have h0 := hasDerivAt_log_Gamma (nonpole_of_pos hx)
    have h1 := hasDerivAt_log_Gamma_add_const (c := 1 / 3) (by positivity)
    have h2 := hasDerivAt_log_Gamma_add_const (c := 2 / 3) (by positivity)
    exact (h0.add h1).add h2
  have hdR : HasDerivAt R (-3 * Real.log 3 + 3 * digamma (3 * x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.log (2 * Real.pi) + (1 / 2 - 3 * t) * Real.log 3)
        (-3 * Real.log 3) x := by
      have hd := ((hasDerivAt_id x).const_mul (3 : ℝ)).const_sub (1 / 2 : ℝ)
      exact ((hd.mul_const (Real.log 3)).const_add (Real.log (2 * Real.pi))).congr_deriv (by ring)
    have hgam : HasDerivAt (fun t : ℝ ↦ Real.log (Gamma (3 * t))) (3 * digamma (3 * x)) x := by
      have hg := (hasDerivAt_log_Gamma (nonpole_of_pos (by positivity : 0 < 3 * x))).comp x
        ((hasDerivAt_id x).const_mul 3)
      simpa [Function.comp_def, mul_comm] using hg
    exact hlin.add hgam
  have heq := (hdL.congr_of_eventuallyEq hev.symm).unique hdR
  linarith

private lemma hasDerivAt_polygamma_of_pos (m : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (polygamma m) (polygamma (m + 1) y) y := by
  have hx : ∀ k : ℕ, y + k ≠ 0 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (differentiableAt_polygamma m hx).hasDerivAt.congr_deriv (polygamma_succ m y).symm

/-- **Gauss triplication formula for `Real.polygamma`** (`m ≥ 1`, `x > 0`):
`3 ^ (m + 1) * ψ^(m)(3 * x) = ψ^(m)(x) + ψ^(m)(x + 1 / 3) + ψ^(m)(x + 2 / 3)`. -/
theorem three_pow_mul_polygamma_three_mul_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    (3 : ℝ) ^ (m + 1) * polygamma m (3 * x) =
      polygamma m x + polygamma m (x + 1 / 3) + polygamma m (x + 2 / 3) := by
  induction m, hm using Nat.le_induction generalizing x with
  | base =>
    have hev : (fun t : ℝ ↦ 3 * polygamma 0 (3 * t)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ polygamma 0 t + polygamma 0 (t + 1 / 3) + polygamma 0 (t + 2 / 3) +
          3 * Real.log 3 := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      simpa only [polygamma_zero] using digamma_three_mul_of_pos ht
    have hdL : HasDerivAt (fun t : ℝ ↦ 3 * polygamma 0 (3 * t))
        ((3 : ℝ) ^ (1 + 1) * polygamma 1 (3 * x)) x := by
      have h0 := (hasDerivAt_polygamma_of_pos 0 (by positivity : 0 < 3 * x)).comp x
        ((hasDerivAt_id x).const_mul 3)
      exact (h0.const_mul 3).congr_deriv (by ring)
    have hdR : HasDerivAt (fun t : ℝ ↦
        polygamma 0 t + polygamma 0 (t + 1 / 3) + polygamma 0 (t + 2 / 3) + 3 * Real.log 3)
        (polygamma 1 x + polygamma 1 (x + 1 / 3) + polygamma 1 (x + 2 / 3)) x := by
      have h0 := hasDerivAt_polygamma_of_pos 0 hx
      have h1 := (hasDerivAt_polygamma_of_pos 0 (by positivity : 0 < x + 1 / 3)).comp x
        ((hasDerivAt_id x).add_const (1 / 3))
      have h2 := (hasDerivAt_polygamma_of_pos 0 (by positivity : 0 < x + 2 / 3)).comp x
        ((hasDerivAt_id x).add_const (2 / 3))
      exact (((h0.add (h1.congr_deriv (by simp))).add (h2.congr_deriv (by simp))).add_const
        (3 * Real.log 3))
    exact (hdL.congr_of_eventuallyEq hev.symm).unique hdR
  | succ m hm ih =>
    have hev : (fun t : ℝ ↦ (3 : ℝ) ^ (m + 1) * polygamma m (3 * t)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ polygamma m t + polygamma m (t + 1 / 3) + polygamma m (t + 2 / 3) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using ih ht
    have hdL : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) ^ (m + 1) * polygamma m (3 * t))
        ((3 : ℝ) ^ (m + 1 + 1) * polygamma (m + 1) (3 * x)) x := by
      have h0 := (hasDerivAt_polygamma_of_pos m (by positivity : 0 < 3 * x)).comp x
        ((hasDerivAt_id x).const_mul 3)
      exact (h0.const_mul ((3 : ℝ) ^ (m + 1))).congr_deriv (by rw [pow_succ]; ring)
    have hdR : HasDerivAt (fun t : ℝ ↦
        polygamma m t + polygamma m (t + 1 / 3) + polygamma m (t + 2 / 3))
        (polygamma (m + 1) x + polygamma (m + 1) (x + 1 / 3) +
          polygamma (m + 1) (x + 2 / 3)) x := by
      have h0 := hasDerivAt_polygamma_of_pos m hx
      have h1 := (hasDerivAt_polygamma_of_pos m (by positivity : 0 < x + 1 / 3)).comp x
        ((hasDerivAt_id x).add_const (1 / 3))
      have h2 := (hasDerivAt_polygamma_of_pos m (by positivity : 0 < x + 2 / 3)).comp x
        ((hasDerivAt_id x).add_const (2 / 3))
      exact (h0.add (h1.congr_deriv (by simp))).add (h2.congr_deriv (by simp))
    exact (hdL.congr_of_eventuallyEq hev.symm).unique hdR

end Real
