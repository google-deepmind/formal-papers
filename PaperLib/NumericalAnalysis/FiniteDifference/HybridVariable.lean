/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hybrid-Variable Discrete Differential Operators, Truncation Error, and Fourier Symbols

This module builds on `PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation` to
construct the optimal hybrid-variable (HV) discrete differential operator (DDO) on continuous
nested integer stencils `(l, r, l', r')` (`l' ≤ l ≤ l' + 1`, `r' ≤ r ≤ r' + 1`), prove its exact
polynomial reproduction up to degree `p = l + r + l' + r'` and quantitative `O(|h|^p)` Taylor
truncation error bound, and establish the Frank–Hermite open-right-half-plane root criterion for
its characteristic Fourier symbols. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `NumericalAnalysis.hvNodeWeight`: optimal HV DDO nodal weights `β_k` on `[-l', r']`.
* `NumericalAnalysis.hvCellDiffNonzero`, `NumericalAnalysis.hvCellDiffWeight`: nonzero-index and
  full zero-sum cell-difference weights `Δα_k` on `[-l, r]`.
* `NumericalAnalysis.hvCellWeight`: optimal HV DDO cell-average weights `α_ν` on `[-l, r)`.
* `NumericalAnalysis.hvDDO`: hybrid-variable discrete differential operator `[D_x u](x, h)`.
* `NumericalAnalysis.hvTruncErrConst`: explicit nonnegative truncation-error constant for `hvDDO`.
* `NumericalAnalysis.hvSymbolH`, `NumericalAnalysis.hvSymbolG`, `NumericalAnalysis.hvSymbolF`:
  nodal, cell-average, and combined cell-flux characteristic Fourier symbols.

## Main results

* `NumericalAnalysis.hvNodeWeight_eq_secondDeriv`,
  `NumericalAnalysis.hvCellDiffWeight_eq_secondDeriv`: identification of the HV weights with
  second derivatives at `0` of the unbalanced Hermite fundamental polynomials.
* `NumericalAnalysis.sum_hvCellDiffWeight_eq_zero`,
  `NumericalAnalysis.hvCellWeight_sub_hvCellWeight`,
  `NumericalAnalysis.hvCellWeight_eq_sum_right`, `NumericalAnalysis.hvCellWeight_neg_eq`,
  `NumericalAnalysis.hvCellWeight_nonneg_eq`: zero-sum, telescoping, right-tail, and explicit
  closed-form identities for `hvCellWeight`.
* `NumericalAnalysis.hvDDO_eq_antideriv_sum`: antiderivative summation-by-parts identity.
* `NumericalAnalysis.hvDDO_polynomial_exact`: exactness of `hvDDO` on all polynomials of degree
  at most `p = l + r + l' + r'`.
* `NumericalAnalysis.hvDDO_taylor_error_bound`: quantitative `O(|h|^p)` Taylor truncation error
  bound for `C^{p+1}` functions.
* `NumericalAnalysis.hvSymbolH_re_eq_cos_sum`: cosine expansion of `Re H(θ)` for `r' ≤ l'`.
* `NumericalAnalysis.quadratic_roots_re_pos_iff`: Frank–Hermite stability criterion for complex
  quadratic polynomials `z^2 - H z - F = 0`.

## References

* X. Zeng, *Linear hybrid-variable methods for advection equations*, Adv. Comput. Math. 45(2),
  929–980 (2019; published online 2018), `doi:10.1007/s10444-018-9647-z`.
* E. Frank, *On the zeros of polynomials with complex coefficients*, Bull. Amer. Math. Soc. 52,
  144–157 (1946), `doi:10.1090/s0002-9904-1946-08526-2`.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM (2007), `doi:10.1137/1.9780898717839`.
* Xianyi Zeng, *On the Stability Barrier of Hermite Type Discretizations of Advection
  Equations*, arXiv:2505.05792 (2025) (source licensed under CC BY 4.0).

## Tags

finite difference, hybrid-variable method, discrete differential operator, truncation error,
Fourier symbol, Frank-Hermite stability
-/

public section

open Polynomial intervalIntegral
open scoped Polynomial Interval

namespace NumericalAnalysis

/-! ### 1. Optimal Hybrid-Variable DDO Weights -/

section HVWeights

/-- Optimal hybrid-variable DDO nodal weight `β_k` on stencil `(l, r, l', r')`: equals
`2 * (stencilHarmonicDiff l r 0 + stencilHarmonicDiff l' r' 0)` at `k = 0`,
`-(2 / k) * stencilBinomRatio l r k * stencilBinomRatio l' r' k` for `-l' ≤ k ≤ r'` (`k ≠ 0`),
and `0` outside `[-l', r']`. -/
@[expose] noncomputable def hvNodeWeight (l r l' r' : ℕ) (k : ℤ) : ℝ :=
  if -(l' : ℤ) ≤ k ∧ k ≤ (r' : ℤ) then
    if k = 0 then 2 * (stencilHarmonicDiff l r 0 + stencilHarmonicDiff l' r' 0)
    else -(2 / (k : ℝ)) * stencilBinomRatio l r k * stencilBinomRatio l' r' k
  else 0

/-- Definitional unfolding of `NumericalAnalysis.hvNodeWeight`. -/
theorem hvNodeWeight_def (l r l' r' : ℕ) (k : ℤ) :
    hvNodeWeight l r l' r' k =
      if -(l' : ℤ) ≤ k ∧ k ≤ (r' : ℤ) then
        if k = 0 then 2 * (stencilHarmonicDiff l r 0 + stencilHarmonicDiff l' r' 0)
        else -(2 / (k : ℝ)) * stencilBinomRatio l r k * stencilBinomRatio l' r' k
      else 0 := rfl

@[simp, grind =]
theorem hvNodeWeight_zero (l r l' r' : ℕ) :
    hvNodeWeight l r l' r' 0 = 2 * (stencilHarmonicDiff l r 0 + stencilHarmonicDiff l' r' 0) := by
  rw [hvNodeWeight_def, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left rfl]

theorem hvNodeWeight_ne {l r l' r' : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(l' : ℤ)) r') (hk0 : k ≠ 0) :
    hvNodeWeight l r l' r' k =
      -(2 / (k : ℝ)) * stencilBinomRatio l r k * stencilBinomRatio l' r' k := by
  rw [hvNodeWeight_def, ite_eq_left (Finset.mem_Icc.mp hk), ite_eq_right hk0]

theorem hvNodeWeight_eq_zero_of_not_mem {l r l' r' : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(l' : ℤ)) r') :
    hvNodeWeight l r l' r' k = 0 := by
  rw [hvNodeWeight_def, ite_eq_right (by simpa [Finset.mem_Icc] using hk)]

/-- Connection between `hvNodeWeight` and the second derivative at `0` of
`unbalancedHermiteSecond Int.cast (Icc (-l) r) (Icc (-l') r') k` for `l' ≤ l`, `r' ≤ r`. -/
theorem hvNodeWeight_eq_secondDeriv {l r l' r' : ℕ} (hl : l' ≤ l) (hr : r' ≤ r)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(l' : ℤ)) r') :
    hvNodeWeight l r l' r' k =
      (unbalancedHermiteSecond Int.cast
        (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l' : ℤ)) r') k).derivative.derivative.eval 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [hvNodeWeight_zero, secondDeriv_eval_zero_unbalancedHermiteSecond_zero]
  · rw [hvNodeWeight_ne hk hk0, secondDeriv_eval_zero_unbalancedHermiteSecond_ne hl hr hk hk0]

/-- Nonzero-index cell-difference weight `Δα_k` (`k ≠ 0`) on stencil `(l, r, l', r')`. -/
@[expose] noncomputable def hvCellDiffNonzero (l r l' r' : ℕ) (k : ℤ) : ℝ :=
  if k = -(l : ℤ) ∧ l = l' + 1 then
    (2 / (l : ℝ) ^ 2) * stencilBinomRatio l r (-(l : ℤ)) * stencilBinomRatio l r' (-(l : ℤ))
  else if k = (r : ℤ) ∧ r = r' + 1 then
    (2 / (r : ℝ) ^ 2) * stencilBinomRatio l r (r : ℤ) * stencilBinomRatio l' r (r : ℤ)
  else if -(l' : ℤ) ≤ k ∧ k ≤ (r' : ℤ) ∧ k ≠ 0 then
    (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
      (k : ℝ) ^ 2) * stencilBinomRatio l r k * stencilBinomRatio l' r' k
  else 0

/-- Definitional unfolding of `NumericalAnalysis.hvCellDiffNonzero`. -/
theorem hvCellDiffNonzero_def (l r l' r' : ℕ) (k : ℤ) :
    hvCellDiffNonzero l r l' r' k =
      if k = -(l : ℤ) ∧ l = l' + 1 then
        (2 / (l : ℝ) ^ 2) * stencilBinomRatio l r (-(l : ℤ)) * stencilBinomRatio l r' (-(l : ℤ))
      else if k = (r : ℤ) ∧ r = r' + 1 then
        (2 / (r : ℝ) ^ 2) * stencilBinomRatio l r (r : ℤ) * stencilBinomRatio l' r (r : ℤ)
      else if -(l' : ℤ) ≤ k ∧ k ≤ (r' : ℤ) ∧ k ≠ 0 then
        (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
          (k : ℝ) ^ 2) * stencilBinomRatio l r k * stencilBinomRatio l' r' k
      else 0 := rfl

/-- Full cell-difference weight `Δα_k = α_{k-1} - α_k` on stencil `(l, r, l', r')`, defined on
`[-l, r]` so that `∑ k ∈ Icc (-l) r, Δα_k = 0`, and `0` outside `[-l, r]`. -/
@[expose] noncomputable def hvCellDiffWeight (l r l' r' : ℕ) (k : ℤ) : ℝ :=
  if -(l : ℤ) ≤ k ∧ k ≤ (r : ℤ) then
    if k = 0 then
      - ∑ j ∈ (Finset.Icc (-(l : ℤ)) r).erase 0, hvCellDiffNonzero l r l' r' j
    else hvCellDiffNonzero l r l' r' k
  else 0

/-- Definitional unfolding of `NumericalAnalysis.hvCellDiffWeight`. -/
theorem hvCellDiffWeight_def (l r l' r' : ℕ) (k : ℤ) :
    hvCellDiffWeight l r l' r' k =
      if -(l : ℤ) ≤ k ∧ k ≤ (r : ℤ) then
        if k = 0 then
          - ∑ j ∈ (Finset.Icc (-(l : ℤ)) r).erase 0, hvCellDiffNonzero l r l' r' j
        else hvCellDiffNonzero l r l' r' k
      else 0 := rfl

theorem hvCellDiffWeight_ne_interior {l r l' r' : ℕ} (hl : l' ≤ l) (hr : r' ≤ r)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(l' : ℤ)) r') (hk0 : k ≠ 0) :
    hvCellDiffWeight l r l' r' k =
      (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
        (k : ℝ) ^ 2) * stencilBinomRatio l r k * stencilBinomRatio l' r' k := by
  have hk' := Finset.mem_Icc.mp hk
  rw [hvCellDiffWeight_def, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right hk0,
    hvCellDiffNonzero_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨hk'.1, hk'.2, hk0⟩]

theorem hvCellDiffWeight_neg_left {l r l' r' : ℕ} (hl_succ : l = l' + 1) :
    hvCellDiffWeight l r l' r' (-(l : ℤ)) =
      (2 / (l : ℝ) ^ 2) * stencilBinomRatio l r (-(l : ℤ)) *
        stencilBinomRatio l r' (-(l : ℤ)) := by
  rw [hvCellDiffWeight_def, ite_eq_left ⟨le_rfl, by omega⟩, ite_eq_right (by omega),
    hvCellDiffNonzero_def, ite_eq_left ⟨rfl, hl_succ⟩]

theorem hvCellDiffWeight_right {l r l' r' : ℕ} (hr_succ : r = r' + 1) :
    hvCellDiffWeight l r l' r' (r : ℤ) =
      (2 / (r : ℝ) ^ 2) * stencilBinomRatio l r (r : ℤ) *
        stencilBinomRatio l' r (r : ℤ) := by
  rw [hvCellDiffWeight_def, ite_eq_left ⟨by omega, le_rfl⟩, ite_eq_right (by omega),
    hvCellDiffNonzero_def, ite_eq_right (by omega), ite_eq_left ⟨rfl, hr_succ⟩]

/-- The cell-difference weights `Δα_k` sum to `0` across `[-l, r]`. -/
theorem sum_hvCellDiffWeight_eq_zero (l r l' r' : ℕ) :
    ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hvCellDiffWeight l r l' r' k = 0 := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(l : ℤ)) r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase (Finset.Icc (-(l : ℤ)) r) _ h0_mem]
  have h0_val : hvCellDiffWeight l r l' r' 0 =
      - ∑ j ∈ (Finset.Icc (-(l : ℤ)) r).erase 0, hvCellDiffNonzero l r l' r' j := by
    rw [hvCellDiffWeight_def, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left rfl]
  have hrest : ∑ k ∈ (Finset.Icc (-(l : ℤ)) r).erase 0, hvCellDiffWeight l r l' r' k =
      ∑ k ∈ (Finset.Icc (-(l : ℤ)) r).erase 0, hvCellDiffNonzero l r l' r' k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_erase.mp hk
    rw [hvCellDiffWeight_def, ite_eq_left (Finset.mem_Icc.mp hk'.2), ite_eq_right hk'.1]
  rw [h0_val, hrest, neg_add_cancel]

private theorem sum_secondDeriv_unbalancedHermiteFirst_eq_zero (l r l' r' : ℕ)
    (hl : l' ≤ l) (hr : r' ≤ r) :
    ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
      (unbalancedHermiteFirst Int.cast
        (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l' : ℤ)) r') k).derivative.derivative.eval 0 =
      0 := by
  have hsub : Finset.Icc (-(l' : ℤ)) r' ⊆ Finset.Icc (-(l : ℤ)) r := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hne : (Finset.Icc (-(l : ℤ)) r).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have h1 := sum_unbalancedHermiteFirst_eq_one Int.cast_injective hsub hne
  have h2 := congrArg (fun p : Polynomial ℝ ↦ p.derivative.derivative.eval 0) h1
  simpa [derivative_sum, eval_finsetSum] using h2

/-- Connection between `hvCellDiffWeight` and the second derivative at `0` of
`unbalancedHermiteFirst Int.cast (Icc (-l) r) (Icc (-l') r') k` for continuous nested stencils
`l' ≤ l ≤ l' + 1`, `r' ≤ r ≤ r' + 1`. -/
theorem hvCellDiffWeight_eq_secondDeriv {l r l' r' : ℕ}
    (hl : l' ≤ l) (hl1 : l ≤ l' + 1) (hr : r' ≤ r) (hr1 : r ≤ r' + 1)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(l : ℤ)) r) :
    hvCellDiffWeight l r l' r' k =
      (unbalancedHermiteFirst Int.cast
        (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l' : ℤ)) r') k).derivative.derivative.eval 0 := by
  -- Step 1: match all nonzero stencil indices `j ∈ [-l, r] \ {0}` by interior/boundary cases.
  have hne0_eq : ∀ j ∈ (Finset.Icc (-(l : ℤ)) r).erase 0,
      hvCellDiffWeight l r l' r' j =
        (unbalancedHermiteFirst Int.cast
          (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l' : ℤ)) r')
          j).derivative.derivative.eval 0 := by
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    have hj_icc := Finset.mem_Icc.mp hj'.2
    by_cases hj2 : j ∈ Finset.Icc (-(l' : ℤ)) r'
    · rw [hvCellDiffWeight_ne_interior hl hr hj2 hj'.1,
        secondDeriv_eval_zero_unbalancedHermiteFirst_ne hl hr hj2 hj'.1]
    · rw [Finset.mem_Icc] at hj2
      rcases not_and_or.mp hj2 with hj_left | hj_right
      · have hl_succ : l = l' + 1 := by omega
        have hj_eq : j = -(l : ℤ) := by omega
        subst hj_eq
        rw [hvCellDiffWeight_neg_left hl_succ,
          secondDeriv_eval_zero_unbalancedHermiteFirst_neg_left hl_succ]
      · have hr_succ : r = r' + 1 := by omega
        have hj_eq : j = (r : ℤ) := by omega
        subst hj_eq
        rw [hvCellDiffWeight_right hr_succ,
          secondDeriv_eval_zero_unbalancedHermiteFirst_right hr_succ]
  -- Step 2: deduce `k = 0` from the two zero-sum identities across `[-l, r]`.
  by_cases hk0 : k = 0
  · subst hk0
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(l : ℤ)) r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum1 := sum_hvCellDiffWeight_eq_zero l r l' r'
    have hsum2 := sum_secondDeriv_unbalancedHermiteFirst_eq_zero l r l' r' hl hr
    rw [← Finset.add_sum_erase (Finset.Icc (-(l : ℤ)) r) _ h0_mem] at hsum1 hsum2
    rw [Finset.sum_congr rfl hne0_eq] at hsum1
    linarith
  · exact hne0_eq k (Finset.mem_erase.mpr ⟨hk0, hk⟩)

/-- Optimal hybrid-variable DDO cell-average weight `α_ν` for `-l ≤ ν < r`: equals
`- ∑ k ∈ Icc (-l) ν, Δα_k` on `[-l, r)`, and `0` outside `[-l, r)`. -/
@[expose] noncomputable def hvCellWeight (l r l' r' : ℕ) (ν : ℤ) : ℝ :=
  if -(l : ℤ) ≤ ν ∧ ν < (r : ℤ) then
    - ∑ k ∈ Finset.Icc (-(l : ℤ)) ν, hvCellDiffWeight l r l' r' k
  else 0

/-- Definitional unfolding of `NumericalAnalysis.hvCellWeight`. -/
theorem hvCellWeight_def (l r l' r' : ℕ) (ν : ℤ) :
    hvCellWeight l r l' r' ν =
      if -(l : ℤ) ≤ ν ∧ ν < (r : ℤ) then
        - ∑ k ∈ Finset.Icc (-(l : ℤ)) ν, hvCellDiffWeight l r l' r' k
      else 0 := rfl

theorem hvCellWeight_eq_zero_of_lt {l r l' r' : ℕ} {ν : ℤ} (hν : ν < -(l : ℤ)) :
    hvCellWeight l r l' r' ν = 0 := by
  rw [hvCellWeight_def, ite_eq_right (fun h ↦ absurd h.1 (not_le.mpr hν))]

theorem hvCellWeight_eq_zero_of_ge {l r l' r' : ℕ} {ν : ℤ} (hν : (r : ℤ) ≤ ν) :
    hvCellWeight l r l' r' ν = 0 := by
  rw [hvCellWeight_def, ite_eq_right (fun h ↦ absurd h.2 (not_lt.mpr hν))]

/-- Telescoping relation `α_{ν - 1} - α_ν = Δα_ν` for all `ν ∈ [-l, r]`. -/
theorem hvCellWeight_sub_hvCellWeight (l r l' r' : ℕ) {ν : ℤ}
    (hν : ν ∈ Finset.Icc (-(l : ℤ)) r) :
    hvCellWeight l r l' r' (ν - 1) - hvCellWeight l r l' r' ν =
      hvCellDiffWeight l r l' r' ν := by
  have hν' := Finset.mem_Icc.mp hν
  by_cases hν_l : ν = -(l : ℤ)
  · subst hν_l
    rw [hvCellWeight_eq_zero_of_lt (by omega)]
    by_cases hlr : -(l : ℤ) < (r : ℤ)
    · rw [hvCellWeight_def, ite_eq_left ⟨le_rfl, hlr⟩]
      simp
    · have hl0 : l = 0 := by omega
      have hr0 : r = 0 := by omega
      subst hl0 hr0
      rw [hvCellWeight_eq_zero_of_ge (by omega)]
      have hsum0 := sum_hvCellDiffWeight_eq_zero 0 0 l' r'
      simpa using hsum0.symm
  · have hprev : hvCellWeight l r l' r' (ν - 1) =
        - ∑ k ∈ Finset.Icc (-(l : ℤ)) (ν - 1), hvCellDiffWeight l r l' r' k := by
      rw [hvCellWeight_def, ite_eq_left ⟨by omega, by omega⟩]
    have hsplit : Finset.Icc (-(l : ℤ)) ν =
        insert ν (Finset.Icc (-(l : ℤ)) (ν - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : ν ∉ Finset.Icc (-(l : ℤ)) (ν - 1) := by
      simp only [Finset.mem_Icc]
      omega
    by_cases hν_r : ν = (r : ℤ)
    · subst hν_r
      rw [hvCellWeight_eq_zero_of_ge le_rfl, hprev, sub_zero]
      have hsum0 := sum_hvCellDiffWeight_eq_zero l r l' r'
      rw [hsplit, Finset.sum_insert hnot_mem] at hsum0
      linarith
    · have hcurr : hvCellWeight l r l' r' ν =
          - ∑ k ∈ Finset.Icc (-(l : ℤ)) ν, hvCellDiffWeight l r l' r' k := by
        rw [hvCellWeight_def, ite_eq_left ⟨hν'.1, by omega⟩]
      rw [hprev, hcurr, hsplit, Finset.sum_insert hnot_mem]
      ring

/-- Right-tail representation `α_ν = ∑ k ∈ Icc (ν + 1) r, Δα_k` for `-l ≤ ν < r`. -/
theorem hvCellWeight_eq_sum_right {l r l' r' : ℕ} {ν : ℤ}
    (hν1 : -(l : ℤ) ≤ ν) (hν2 : ν < (r : ℤ)) :
    hvCellWeight l r l' r' ν =
      ∑ k ∈ Finset.Icc (ν + 1) (r : ℤ), hvCellDiffWeight l r l' r' k := by
  rw [hvCellWeight_def, ite_eq_left ⟨hν1, hν2⟩]
  have hsplit : Finset.Icc (-(l : ℤ)) r =
      Finset.Icc (-(l : ℤ)) ν ∪ Finset.Icc (ν + 1) (r : ℤ) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (-(l : ℤ)) ν) (Finset.Icc (ν + 1) (r : ℤ)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2
      omega
  have hsum0 := sum_hvCellDiffWeight_eq_zero l r l' r'
  rw [hsplit, Finset.sum_union hdisj] at hsum0
  linarith

/-- Explicit closed-form formula for `hvCellWeight l r l' r' ν` on negative indices `-l ≤ ν < 0`
when `l' ≤ l ≤ l' + 1` and `r' ≤ r`. -/
theorem hvCellWeight_neg_eq {l r l' r' : ℕ}
    (hl : l' ≤ l) (hl1 : l ≤ l' + 1) (hr : r' ≤ r) {ν : ℤ}
    (hν1 : -(l : ℤ) ≤ ν) (hν2 : ν < 0) :
    hvCellWeight l r l' r' ν =
      -(if l = l' then 0
        else (2 / (l : ℝ) ^ 2) * stencilBinomRatio l r (-(l : ℤ)) *
          stencilBinomRatio l r' (-(l : ℤ))) -
      ∑ k ∈ Finset.Icc (-(l' : ℤ)) ν,
        (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
          (k : ℝ) ^ 2) * stencilBinomRatio l r k * stencilBinomRatio l' r' k := by
  rw [hvCellWeight_def, ite_eq_left ⟨hν1, by omega⟩]
  have hterm : ∀ k ∈ Finset.Icc (-(l' : ℤ)) ν,
      hvCellDiffWeight l r l' r' k =
        (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
          (k : ℝ) ^ 2) * stencilBinomRatio l r k * stencilBinomRatio l' r' k := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hk_mem2 : k ∈ Finset.Icc (-(l' : ℤ)) r' := Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩
    exact hvCellDiffWeight_ne_interior hl hr hk_mem2 (by omega)
  by_cases hll : l = l'
  · subst hll
    simp only [ite_true, neg_zero, zero_sub]
    rw [Finset.sum_congr rfl hterm]
  · have hl_succ : l = l' + 1 := by omega
    have hsplit : Finset.Icc (-(l : ℤ)) ν =
        insert (-(l : ℤ)) (Finset.Icc (-(l' : ℤ)) ν) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : -(l : ℤ) ∉ Finset.Icc (-(l' : ℤ)) ν := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot_mem, hvCellDiffWeight_neg_left hl_succ,
      Finset.sum_congr rfl hterm, ite_eq_right hll]
    ring

/-- Explicit closed-form formula for `hvCellWeight l r l' r' ν` on nonnegative indices `0 ≤ ν < r`
when `l' ≤ l` and `r' ≤ r ≤ r' + 1`. -/
theorem hvCellWeight_nonneg_eq {l r l' r' : ℕ}
    (hl : l' ≤ l) (hr : r' ≤ r) (hr1 : r ≤ r' + 1) {ν : ℤ}
    (hν1 : 0 ≤ ν) (hν2 : ν < (r : ℤ)) :
    hvCellWeight l r l' r' ν =
      ∑ k ∈ Finset.Icc (ν + 1) (r' : ℤ),
        (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
          (k : ℝ) ^ 2) * stencilBinomRatio l r k * stencilBinomRatio l' r' k +
      (if r = r' then 0
        else (2 / (r : ℝ) ^ 2) * stencilBinomRatio l r (r : ℤ) *
          stencilBinomRatio l' r (r : ℤ)) := by
  rw [hvCellWeight_eq_sum_right (by omega) hν2]
  have hterm : ∀ k ∈ Finset.Icc (ν + 1) (r' : ℤ),
      hvCellDiffWeight l r l' r' k =
        (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
          (k : ℝ) ^ 2) * stencilBinomRatio l r k * stencilBinomRatio l' r' k := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hk_mem2 : k ∈ Finset.Icc (-(l' : ℤ)) r' := Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩
    exact hvCellDiffWeight_ne_interior hl hr hk_mem2 (by omega)
  by_cases hrr : r = r'
  · subst hrr
    simp only [ite_true, add_zero]
    exact Finset.sum_congr rfl hterm
  · have hr_succ : r = r' + 1 := by omega
    have hsplit : Finset.Icc (ν + 1) (r : ℤ) =
        insert (r : ℤ) (Finset.Icc (ν + 1) (r' : ℤ)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : (r : ℤ) ∉ Finset.Icc (ν + 1) (r' : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot_mem, hvCellDiffWeight_right hr_succ,
      Finset.sum_congr rfl hterm, ite_eq_right hrr]
    ring

end HVWeights

/-! ### 2. Hybrid-Variable DDO, Polynomial Exactness, and Taylor Remainder Bound -/

section TruncationError

/-- Hybrid-variable discrete differential operator `[D_x u](x, h)` on stencil `(l, r, l', r')`:
`(1 / h^2) ∑_{ν = -l}^{r - 1} α_ν ∫_{x + ν h}^{x + (ν + 1) h} u(y) dy +
 (1 / h) ∑_{k = -l'}^{r'} β_k u(x + k h)`. -/
@[expose] noncomputable def hvDDO (l r l' r' : ℕ) (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (1 / h ^ 2) * ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
    hvCellWeight l r l' r' ν *
      (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y) +
  (1 / h) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
    hvNodeWeight l r l' r' k * u (x + (k : ℝ) * h)

/-- Definitional unfolding of `NumericalAnalysis.hvDDO`. -/
theorem hvDDO_def (l r l' r' : ℕ) (u : ℝ → ℝ) (h x : ℝ) :
    hvDDO l r l' r' u h x =
      (1 / h ^ 2) * ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
        hvCellWeight l r l' r' ν *
          (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y) +
      (1 / h) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
        hvNodeWeight l r l' r' k * u (x + (k : ℝ) * h) := rfl

private theorem hvDDO_sub (l r l' r' : ℕ) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (h x : ℝ) :
    hvDDO l r l' r' (fun y ↦ u y - v y) h x =
      hvDDO l r l' r' u h x - hvDDO l r l' r' v h x := by
  simp only [hvDDO_def]
  have hint : ∀ ν ∈ Finset.Ico (-(l : ℤ)) r,
      (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y - v y) =
        (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y) -
        (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), v y) := fun ν _ ↦
    intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  rw [Finset.sum_congr rfl fun ν hν ↦ by rw [hint ν hν, mul_sub], Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun k _ ↦ mul_sub _ _ _, Finset.sum_sub_distrib]
  ring_nf

private theorem sum_hvCellWeight_mul_sub_eq_sum_hvCellDiffWeight (l r l' r' : ℕ) (U : ℤ → ℝ) :
    ∑ ν ∈ Finset.Ico (-(l : ℤ)) r, hvCellWeight l r l' r' ν * (U (ν + 1) - U ν) =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hvCellDiffWeight l r l' r' k * U k := by
  have hsub : ∀ k ∈ Finset.Icc (-(l : ℤ)) r,
      hvCellDiffWeight l r l' r' k * U k =
        hvCellWeight l r l' r' (k - 1) * U k - hvCellWeight l r l' r' k * U k := by
    intro k hk
    rw [← sub_mul, hvCellWeight_sub_hvCellWeight l r l' r' hk]
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
  have hshift :
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hvCellWeight l r l' r' (k - 1) * U k =
        ∑ ν ∈ Finset.Ico (-(l : ℤ)) r, hvCellWeight l r l' r' ν * U (ν + 1) := by
    have hsplit : Finset.Icc (-(l : ℤ)) r =
        insert (-(l : ℤ)) (Finset.Icc ((-(l : ℤ)) + 1) r) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : -(l : ℤ) ∉ Finset.Icc ((-(l : ℤ)) + 1) r := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot_mem, hvCellWeight_eq_zero_of_lt (by omega), zero_mul,
      zero_add]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun k₁ _ k₂ _ hEq ↦ by omega)
      (fun ν hν ↦ by
        rw [Finset.mem_Ico] at hν
        exact ⟨ν + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k _ ↦ by ring_nf)
  have htail :
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hvCellWeight l r l' r' k * U k =
        ∑ ν ∈ Finset.Ico (-(l : ℤ)) r, hvCellWeight l r l' r' ν * U ν := by
    have hsplit : Finset.Icc (-(l : ℤ)) r = insert (r : ℤ) (Finset.Ico (-(l : ℤ)) r) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot_mem : (r : ℤ) ∉ Finset.Ico (-(l : ℤ)) r := by
      simp only [Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert hnot_mem, hvCellWeight_eq_zero_of_ge le_rfl, zero_mul, zero_add]
  rw [hshift, htail, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ by ring

/-- Antiderivative summation-by-parts identity for `hvDDO`: whenever `U : ℝ → ℝ` has derivative
`u` everywhere, `hvDDO l r l' r' u h x` equals
`(1 / h^2) ∑_{k = -l}^r Δα_k U(x + k h) + (1 / h) ∑_{k = -l'}^{r'} β_k u(x + k h)`. -/
theorem hvDDO_eq_antideriv_sum {l r l' r' : ℕ} {u U : ℝ → ℝ}
    (hu : Continuous u) (hU : ∀ y : ℝ, HasDerivAt U (u y) y) (h x : ℝ) :
    hvDDO l r l' r' u h x =
      (1 / h ^ 2) * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        hvCellDiffWeight l r l' r' k * U (x + (k : ℝ) * h) +
      (1 / h) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
        hvNodeWeight l r l' r' k * u (x + (k : ℝ) * h) := by
  rw [hvDDO_def]
  have hint : ∀ ν ∈ Finset.Ico (-(l : ℤ)) r,
      (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y) =
        U (x + ((ν + 1 : ℤ) : ℝ) * h) - U (x + (ν : ℝ) * h) := by
    intro ν _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hU y) (hu.intervalIntegrable _ _)
  have hsum :
      ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
        hvCellWeight l r l' r' ν *
          (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y) =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        hvCellDiffWeight l r l' r' k * U (x + (k : ℝ) * h) := by
    have h1 :
        ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
          hvCellWeight l r l' r' ν *
            (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y) =
        ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
          hvCellWeight l r l' r' ν *
            (U (x + ((ν + 1 : ℤ) : ℝ) * h) - U (x + (ν : ℝ) * h)) :=
      Finset.sum_congr rfl fun ν hν ↦ by rw [hint ν hν]
    rw [h1]
    exact sum_hvCellWeight_mul_sub_eq_sum_hvCellDiffWeight l r l' r'
      (fun k ↦ U (x + (k : ℝ) * h))
  rw [hsum]

private noncomputable def polyAntideriv (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff k / ((k + 1 : ℕ) : ℝ)) * X ^ (k + 1)

private theorem derivative_polyAntideriv (P : Polynomial ℝ) :
    (polyAntideriv P).derivative = P := by
  rw [polyAntideriv, derivative_sum]
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      (C (P.coeff k / ((k + 1 : ℕ) : ℝ)) * X ^ (k + 1)).derivative = C (P.coeff k) * X ^ k := by
    intro k _
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← C_mul,
      div_mul_cancel₀ _ hk1]
  rw [Finset.sum_congr rfl hterm]
  conv_rhs => rw [P.as_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ C_mul_X_pow_eq_monomial

private theorem natDegree_polyAntideriv_le (P : Polynomial ℝ) :
    (polyAntideriv P).natDegree ≤ P.natDegree + 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le (k + 1)).trans (by omega))

private theorem hasDerivAt_polyAntideriv (P : Polynomial ℝ) (y : ℝ) :
    HasDerivAt (fun t ↦ (polyAntideriv P).eval t) (P.eval y) y := by
  have h := (polyAntideriv P).hasDerivAt y
  simpa only [derivative_polyAntideriv] using h

private theorem natDegree_comp_linear_le (Q : Polynomial ℝ) (x h : ℝ) :
    (Q.comp (C x + C h * X)).natDegree ≤ Q.natDegree := by
  refine (natDegree_comp_le).trans ?_
  have hlin : (C x + C h * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left Q.natDegree hlin).trans_eq (mul_one _)

private theorem card_Icc_neg_nat (a b : ℕ) :
    (Finset.Icc (-(a : ℤ)) b).card = a + b + 1 := by
  rw [Int.card_Icc]
  zify
  rw [Int.toNat_of_nonneg (by omega)]
  omega

/-- Optimal order `p = l + r + l' + r'` polynomial exactness of `hvDDO`: for every continuous
nested stencil `l' ≤ l ≤ l' + 1`, `r' ≤ r ≤ r' + 1`, every polynomial `P : Polynomial ℝ` with
`P.natDegree ≤ l + r + l' + r'` (or `P = 0`), every `x : ℝ`, and every `h ≠ 0`,
`hvDDO l r l' r' (fun y ↦ P.eval y) h x = P.derivative.eval x`. -/
theorem hvDDO_polynomial_exact {l r l' r' : ℕ}
    (hl : l' ≤ l) (hl1 : l ≤ l' + 1) (hr : r' ≤ r) (hr1 : r ≤ r' + 1)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ l + r + l' + r' ∨ P = 0)
    {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    hvDDO l r l' r' (fun y ↦ P.eval y) h x = P.derivative.eval x := by
  -- Step 1: rewrite `hvDDO` via summation by parts on the polynomial antiderivative `Q` of `P`.
  rw [hvDDO_eq_antideriv_sum P.continuous (hasDerivAt_polyAntideriv P)]
  let Q : Polynomial ℝ := polyAntideriv P
  let Qs : Polynomial ℝ := Q.comp (C x + C h * X)
  have hQ_deg : Q.natDegree < (Finset.Icc (-(l : ℤ)) r).card +
      (Finset.Icc (-(l' : ℤ)) r').card := by
    rw [card_Icc_neg_nat l r, card_Icc_neg_nat l' r']
    have hq : Q.natDegree ≤ P.natDegree + 1 := natDegree_polyAntideriv_le P
    rcases hP with hdeg | rfl
    · omega
    · simp only [natDegree_zero, zero_add] at hq
      omega
  -- Step 2: apply unbalanced Hermite interpolation to `Qs(t) = Q(x + h t)` and differentiate twice.
  have hQs_deg : Qs.natDegree < (Finset.Icc (-(l : ℤ)) r).card +
      (Finset.Icc (-(l' : ℤ)) r').card ∨ Qs = 0 :=
    Or.inl ((natDegree_comp_linear_le Q x h).trans_lt hQ_deg)
  have hsub : Finset.Icc (-(l' : ℤ)) r' ⊆ Finset.Icc (-(l : ℤ)) r := by
    intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  have hinterp := unbalancedHermite_interp_eq Int.cast_injective hsub hQs_deg
  have h2deriv := congrArg (fun p : Polynomial ℝ ↦ p.derivative.derivative.eval 0) hinterp
  have hQs_d1 : Qs.derivative = C h * (P.comp (C x + C h * X)) := by
    rw [derivative_comp, derivative_add, derivative_C, zero_add, derivative_mul, derivative_C,
      zero_mul, zero_add, derivative_X, mul_one, derivative_polyAntideriv, mul_comm]
  have hQs_d2 : Qs.derivative.derivative = C (h ^ 2) * (P.derivative.comp (C x + C h * X)) := by
    rw [hQs_d1, derivative_C_mul, derivative_comp, derivative_add, derivative_C, zero_add,
      derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one]
    simp only [map_pow]
    ring
  have hLHS : Qs.derivative.derivative.eval 0 = h ^ 2 * P.derivative.eval x := by
    rw [hQs_d2, eval_mul, eval_C, eval_comp, eval_add, eval_C, eval_mul, eval_C, eval_X,
      mul_zero, add_zero]
  have hQs_eval : ∀ k : ℤ, Qs.eval (k : ℝ) = Q.eval (x + (k : ℝ) * h) := by
    intro k
    simp only [Qs, eval_comp, eval_add, eval_C, eval_mul, eval_X]
    ring_nf
  have hQs_deriv_eval : ∀ k : ℤ, Qs.derivative.eval (k : ℝ) = h * P.eval (x + (k : ℝ) * h) := by
    intro k
    rw [hQs_d1, eval_mul, eval_C, eval_comp, eval_add, eval_C, eval_mul, eval_C, eval_X]
    ring_nf
  -- Step 3: match the Hermite second derivatives with `hvCellDiffWeight` and `hvNodeWeight`.
  rw [hLHS] at h2deriv
  simp only [derivative_add, derivative_sum, derivative_C_mul, eval_add, eval_finsetSum,
    eval_mul, eval_C, hQs_eval, hQs_deriv_eval] at h2deriv
  have hsum1 :
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        Q.eval (x + (k : ℝ) * h) *
          (unbalancedHermiteFirst Int.cast
            (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l' : ℤ)) r')
            k).derivative.derivative.eval 0 =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        hvCellDiffWeight l r l' r' k * Q.eval (x + (k : ℝ) * h) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hvCellDiffWeight_eq_secondDeriv hl hl1 hr hr1 hk, mul_comm]
  have hsum2 :
      ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
        h * P.eval (x + (k : ℝ) * h) *
          (unbalancedHermiteSecond Int.cast
            (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l' : ℤ)) r')
            k).derivative.derivative.eval 0 =
      h * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
        hvNodeWeight l r l' r' k * P.eval (x + (k : ℝ) * h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hvNodeWeight_eq_secondDeriv hl hr hk]
    ring
  rw [hsum1, hsum2] at h2deriv
  calc
    (1 / h ^ 2) * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        hvCellDiffWeight l r l' r' k * Q.eval (x + (k : ℝ) * h) +
      (1 / h) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
        hvNodeWeight l r l' r' k * P.eval (x + (k : ℝ) * h)
        = (1 / h ^ 2) * (∑ k ∈ Finset.Icc (-(l : ℤ)) r,
            hvCellDiffWeight l r l' r' k * Q.eval (x + (k : ℝ) * h) +
          h * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
            hvNodeWeight l r l' r' k * P.eval (x + (k : ℝ) * h)) := by
          field_simp [hh]
    _ = (1 / h ^ 2) * (h ^ 2 * P.derivative.eval x) := by rw [← h2deriv]
    _ = P.derivative.eval x := by field_simp [hh]

/-- Explicit nonnegative truncation-error constant for `hvDDO` on stencil `(l, r, l', r')` of
order `p = l + r + l' + r'`. -/
@[expose] noncomputable def hvTruncErrConst (l r l' r' : ℕ) : ℝ :=
  let p := l + r + l' + r'
  (1 / (p.factorial : ℝ)) *
    (∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
      |hvCellWeight l r l' r' ν| * (max ν.natAbs (ν + 1).natAbs : ℝ) ^ (p + 1) +
     ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
      |hvNodeWeight l r l' r' k| * (k.natAbs : ℝ) ^ (p + 1))

/-- Definitional unfolding of `NumericalAnalysis.hvTruncErrConst`. -/
theorem hvTruncErrConst_def (l r l' r' : ℕ) :
    hvTruncErrConst l r l' r' =
      let p := l + r + l' + r'
      (1 / (p.factorial : ℝ)) *
        (∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
          |hvCellWeight l r l' r' ν| * (max ν.natAbs (ν + 1).natAbs : ℝ) ^ (p + 1) +
         ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
          |hvNodeWeight l r l' r' k| * (k.natAbs : ℝ) ^ (p + 1)) := rfl

private theorem norm_sub_taylorPoly_le_of_le {f : ℝ → ℝ} {x y K : ℝ} {n : ℕ}
    (hxy : x ≤ y) (hf : ContDiff ℝ (n + 1) f)
    (hK : ∀ z ∈ Set.Icc x y, ‖iteratedDeriv (n + 1) f z‖ ≤ K) :
    ‖f y - ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * (y - x) ^ k) * iteratedDeriv k f x‖ ≤
      K * (y - x) ^ (n + 1) / (n.factorial : ℝ) := by
  set T : ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.range (n + 1),
    ((k.factorial : ℝ)⁻¹ * (z - x) ^ k) * iteratedDeriv k f x
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x (Set.left_mem_Icc.mpr le_rfl))
    have hsum0 : ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * (x - x) ^ k) * iteratedDeriv k f x = f x := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [zero_pow hk0]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
    rw [hsum0, sub_self, norm_zero, sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div]
  · have hT_eq : taylorWithinEval f n (Set.Icc x y) x y = T y := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp only [smul_eq_mul]
      have hk_le : (k : WithTop ℕ∞) ≤ n + 1 := by exact_mod_cast (by omega : k ≤ n + 1)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt)
        (hf.of_le hk_le).contDiffAt (Set.left_mem_Icc.mpr hxy)]
    have hbound := taylor_mean_remainder_bound hf.contDiffOn (Set.right_mem_Icc.mpr hxy)
      (fun z hz ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt) hf.contDiffAt hz]
        exact hK z hz)
    rwa [hT_eq] at hbound

private theorem norm_sub_taylorPoly_le {f : ℝ → ℝ} {x y K : ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1) f)
    (hK : ∀ z ∈ [[x, y]], ‖iteratedDeriv (n + 1) f z‖ ≤ K) :
    ‖f y - ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * (y - x) ^ k) * iteratedDeriv k f x‖ ≤
      K * |y - x| ^ (n + 1) / (n.factorial : ℝ) := by
  rcases le_total x y with hxy | hyx
  · have hcc : Set.Icc x y = [[x, y]] := (Set.uIcc_of_le hxy).symm
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact norm_sub_taylorPoly_le_of_le hxy hf (fun z hz ↦ hK z (hcc ▸ hz))
  · set g : ℝ → ℝ := fun t ↦ f (2 * x - t)
    have hg : ContDiff ℝ (n + 1) g := hf.comp (contDiff_const.sub contDiff_id)
    set y' : ℝ := 2 * x - y
    have hxy' : x ≤ y' := by linarith
    have hg_deriv : ∀ (m : ℕ) (t : ℝ),
        iteratedDeriv m g t = (-1 : ℝ) ^ m * iteratedDeriv m f (2 * x - t) := by
      intro m t
      have h := congrFun (iteratedDeriv_comp_const_sub m f (2 * x)) t
      simpa only [g, smul_eq_mul] using h
    have hK' : ∀ z ∈ Set.Icc x y', ‖iteratedDeriv (n + 1) g z‖ ≤ K := by
      intro z hz
      rw [hg_deriv (n + 1) z, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hz_mem : 2 * x - z ∈ [[x, y]] := by
        rw [Set.uIcc_of_ge hyx]
        exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
      exact hK (2 * x - z) hz_mem
    have hbound := norm_sub_taylorPoly_le_of_le hxy' hg hK'
    have hgy' : g y' = f y := by simp [g, y']
    have hsum_eq :
        ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℝ)⁻¹ * (y' - x) ^ k) * iteratedDeriv k g x =
        ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℝ)⁻¹ * (y - x) ^ k) * iteratedDeriv k f x := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hg_deriv k x]
      have h2xx : 2 * x - x = x := by ring
      have hyx' : y' - x = -(y - x) := by simp [y']; ring
      have hpow1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      rw [h2xx, hyx', neg_pow]
      linear_combination ((k.factorial : ℝ)⁻¹ * iteratedDeriv k f x * (y - x) ^ k) * hpow1
    have habs : y' - x = |y - x| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
      dsimp only [y']
      ring
    rwa [hgy', hsum_eq, habs] at hbound

private theorem taylorPoly_deriv_at_center {u : ℝ → ℝ} {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    (∑ k ∈ Finset.range (p + 1),
      C ((k.factorial : ℝ)⁻¹ * iteratedDeriv k u x) * (X - C x) ^ k).derivative.eval x =
      deriv u x := by
  have h1_mem : 1 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
  rw [derivative_sum, eval_finsetSum, ← Finset.add_sum_erase (Finset.range (p + 1)) _ h1_mem]
  have hterm1 :
      (C (((1 : ℕ).factorial : ℝ)⁻¹ * iteratedDeriv 1 u x) * (X - C x) ^ 1).derivative.eval x =
        deriv u x := by
    simp
  have hrest :
      ∑ k ∈ (Finset.range (p + 1)).erase 1,
        (C ((k.factorial : ℝ)⁻¹ * iteratedDeriv k u x) * (X - C x) ^ k).derivative.eval x = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
    rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk1
    · simp only [derivative_C_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self]
      rw [zero_pow (by omega), mul_zero, mul_zero]
  rw [hterm1, hrest, add_zero]

private theorem taylorPoly_natDegree_le (u : ℝ → ℝ) (p : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (p + 1),
      C ((k.factorial : ℝ)⁻¹ * iteratedDeriv k u x) * (X - C x) ^ k).natDegree ≤ p := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  refine (natDegree_C_mul_le _ _).trans ?_
  exact (natDegree_pow_le).trans (by simp; omega)

private theorem int_natAbs_cast (m : ℤ) : (m.natAbs : ℝ) = |(m : ℝ)| := by
  rcases m with n | n
  · simp
  · rw [Int.natAbs_negSucc, Int.cast_negSucc, abs_neg]
    exact (abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).symm

private theorem mem_Icc_of_natAbs_le {x h : ℝ} {M : ℕ} {m : ℤ} (hm : m.natAbs ≤ M) :
    x + (m : ℝ) * h ∈ Set.Icc (x - (M : ℝ) * |h|) (x + (M : ℝ) * |h|) := by
  have habs : |(m : ℝ) * h| ≤ (M : ℝ) * |h| := by
    rw [abs_mul, ← int_natAbs_cast]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (abs_nonneg h)
  exact ⟨by linarith [neg_abs_le ((m : ℝ) * h)], by linarith [le_abs_self ((m : ℝ) * h)]⟩

private theorem abs_sub_le_of_mem_uIcc_mul {x y a b h M : ℝ}
    (hy : y ∈ [[x + a * h, x + b * h]]) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |y - x| ≤ M * |h| := by
  have ha' : |a * h| ≤ M * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg h)
  have hb' : |b * h| ≤ M * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg h)
  rcases Set.mem_uIcc.mp hy with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
    exact abs_le.mpr ⟨by linarith [neg_abs_le (a * h), neg_abs_le (b * h)],
      by linarith [le_abs_self (a * h), le_abs_self (b * h)]⟩

private theorem hvDDO_taylor_cell_bound {l r l' r' p : ℕ} {r_fn : ℝ → ℝ} {x h K : ℝ}
    (hK_nonneg : 0 ≤ K)
    (hrem : ∀ y ∈ Set.Icc (x - (max l r : ℝ) * |h|) (x + (max l r : ℝ) * |h|),
      ‖r_fn y‖ ≤ K * |y - x| ^ (p + 1) / (p.factorial : ℝ))
    {ν : ℤ} (hν : ν ∈ Finset.Ico (-(l : ℤ)) r) :
    ‖hvCellWeight l r l' r' ν *
      (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), r_fn y)‖ ≤
    |hvCellWeight l r l' r' ν| *
      (K * ((max ν.natAbs (ν + 1).natAbs : ℝ) * |h|) ^ (p + 1) / (p.factorial : ℝ)) * |h| := by
  rw [Finset.mem_Ico] at hν
  rw [norm_mul, Real.norm_eq_abs]
  set M_nat : ℕ := max ν.natAbs (ν + 1).natAbs
  set M : ℝ := (M_nat : ℝ)
  have hM_eq : M = max (ν.natAbs : ℝ) ((ν + 1).natAbs : ℝ) := by
    simp [M, M_nat, Nat.cast_max]
  have hν_abs : |(ν : ℝ)| ≤ M := by
    rw [← int_natAbs_cast]; exact Nat.cast_le.mpr (le_max_left _ _)
  have hν1_abs : |((ν + 1 : ℤ) : ℝ)| ≤ M := by
    rw [← int_natAbs_cast]; exact Nat.cast_le.mpr (le_max_right _ _)
  have hν_max : ν.natAbs ≤ max l r := by omega
  have hν1_max : (ν + 1).natAbs ≤ max l r := by omega
  have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x + (ν : ℝ) * h) (b := x + ((ν + 1 : ℤ) : ℝ) * h) (f := r_fn)
    (C := K * (M * |h|) ^ (p + 1) / (p.factorial : ℝ))
    fun y hy ↦ by
      have hy_uicc : y ∈ [[x + (ν : ℝ) * h, x + ((ν + 1 : ℤ) : ℝ) * h]] :=
        Set.uIoc_subset_uIcc hy
      have hy_icc : y ∈ Set.Icc (x - (max l r : ℝ) * |h|) (x + (max l r : ℝ) * |h|) :=
        Set.uIcc_subset_Icc
          (by simpa only [Nat.cast_max] using mem_Icc_of_natAbs_le hν_max)
          (by simpa only [Nat.cast_max] using mem_Icc_of_natAbs_le hν1_max)
          hy_uicc
      have hy_dist : |y - x| ≤ M * |h| :=
        abs_sub_le_of_mem_uIcc_mul hy_uicc hν_abs hν1_abs
      refine (hrem y hy_icc).trans ?_
      gcongr
  have hlen : |(x + ((ν + 1 : ℤ) : ℝ) * h) - (x + (ν : ℝ) * h)| = |h| := by
    have hsub : (x + ((ν + 1 : ℤ) : ℝ) * h) - (x + (ν : ℝ) * h) = h := by push_cast; ring
    rw [hsub]
  rw [hlen, hM_eq] at hint_bound
  exact (mul_le_mul_of_nonneg_left hint_bound (abs_nonneg _)).trans_eq (by ring)

private theorem hvDDO_taylor_node_bound {l r l' r' p : ℕ} (hl : l' ≤ l) (hr : r' ≤ r)
    {r_fn : ℝ → ℝ} {x h K : ℝ}
    (hrem : ∀ y ∈ Set.Icc (x - (max l r : ℝ) * |h|) (x + (max l r : ℝ) * |h|),
      ‖r_fn y‖ ≤ K * |y - x| ^ (p + 1) / (p.factorial : ℝ))
    {k : ℤ} (hk : k ∈ Finset.Icc (-(l' : ℤ)) r') :
    ‖hvNodeWeight l r l' r' k * r_fn (x + (k : ℝ) * h)‖ ≤
    |hvNodeWeight l r l' r' k| *
      (K * ((k.natAbs : ℝ) * |h|) ^ (p + 1) / (p.factorial : ℝ)) := by
  rw [Finset.mem_Icc] at hk
  rw [norm_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hk_max : k.natAbs ≤ max l r := by omega
  have hdist : |(x + (k : ℝ) * h) - x| = (k.natAbs : ℝ) * |h| := by
    have hsub : (x + (k : ℝ) * h) - x = (k : ℝ) * h := by ring
    rw [hsub, abs_mul, ← int_natAbs_cast]
  have hk_icc : x + (k : ℝ) * h ∈
      Set.Icc (x - (max l r : ℝ) * |h|) (x + (max l r : ℝ) * |h|) := by
    simpa only [Nat.cast_max] using mem_Icc_of_natAbs_le hk_max
  simpa only [hdist] using hrem (x + (k : ℝ) * h) hk_icc

/-- Quantitative `O(|h|^p)` truncation error bound for `hvDDO` on continuous nested stencils
`l' ≤ l ≤ l' + 1`, `r' ≤ r ≤ r' + 1` with `p = l + r + l' + r' ≥ 1` and `h ≠ 0`. -/
theorem hvDDO_taylor_error_bound {l r l' r' : ℕ}
    (hl : l' ≤ l) (hl1 : l ≤ l' + 1) (hr : r' ≤ r) (hr1 : r ≤ r' + 1)
    (hp : 1 ≤ l + r + l' + r') {u : ℝ → ℝ}
    (hu : ContDiff ℝ (l + r + l' + r' + 1) u)
    {x h K : ℝ} (hh : h ≠ 0)
    (hK : ∀ y ∈ Set.Icc (x - (max l r : ℝ) * |h|) (x + (max l r : ℝ) * |h|),
      ‖iteratedDeriv (l + r + l' + r' + 1) u y‖ ≤ K) :
    ‖hvDDO l r l' r' u h x - deriv u x‖ ≤
      hvTruncErrConst l r l' r' * K * |h| ^ (l + r + l' + r') := by
  -- Step 1: subtract the degree-`p` Taylor polynomial `T` of `u` at `x` using exactness.
  set p : ℕ := l + r + l' + r'
  have hx_mem : x ∈ Set.Icc (x - (max l r : ℝ) * |h|) (x + (max l r : ℝ) * |h|) :=
    ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
  have hK_nonneg : 0 ≤ K := (norm_nonneg _).trans (hK x hx_mem)
  set T : Polynomial ℝ := ∑ k ∈ Finset.range (p + 1),
    C ((k.factorial : ℝ)⁻¹ * iteratedDeriv k u x) * (X - C x) ^ k
  have hT_exact : hvDDO l r l' r' (fun y ↦ T.eval y) h x = deriv u x := by
    rw [hvDDO_polynomial_exact hl hl1 hr hr1 (Or.inl (taylorPoly_natDegree_le u p x)) hh x,
      taylorPoly_deriv_at_center hp x]
  rw [← hT_exact, ← hvDDO_sub l r l' r' hu.continuous T.continuous h x]
  -- Step 2: establish the pointwise Taylor remainder bound on the stencil hull.
  have hrem : ∀ y ∈ Set.Icc (x - (max l r : ℝ) * |h|) (x + (max l r : ℝ) * |h|),
      ‖u y - T.eval y‖ ≤ K * |y - x| ^ (p + 1) / (p.factorial : ℝ) := by
    intro y hy
    have hT_eval : T.eval y = ∑ k ∈ Finset.range (p + 1),
        ((k.factorial : ℝ)⁻¹ * (y - x) ^ k) * iteratedDeriv k u x := by
      simp only [T, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hT_eval]
    exact norm_sub_taylorPoly_le hu fun z hz ↦ hK z (Set.uIcc_subset_Icc hx_mem hy hz)
  have hcell_bound : ∀ ν ∈ Finset.Ico (-(l : ℤ)) r,
      ‖hvCellWeight l r l' r' ν *
        (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y - T.eval y)‖ ≤
      |hvCellWeight l r l' r' ν| *
        (K * ((max ν.natAbs (ν + 1).natAbs : ℝ) * |h|) ^ (p + 1) / (p.factorial : ℝ)) * |h| :=
    fun _ hν ↦ hvDDO_taylor_cell_bound hK_nonneg hrem hν
  have hnode_bound : ∀ k ∈ Finset.Icc (-(l' : ℤ)) r',
      ‖hvNodeWeight l r l' r' k * (u (x + (k : ℝ) * h) - T.eval (x + (k : ℝ) * h))‖ ≤
      |hvNodeWeight l r l' r' k| *
        (K * ((k.natAbs : ℝ) * |h|) ^ (p + 1) / (p.factorial : ℝ)) :=
    fun _ hk ↦ hvDDO_taylor_node_bound hl hr hrem hk
  -- Step 3: aggregate the cell and nodal bounds and factor out `K * |h| ^ p`.
  rw [hvDDO_def]
  calc
    ‖(1 / h ^ 2) * ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
        hvCellWeight l r l' r' ν *
          (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y - T.eval y) +
      (1 / h) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
        hvNodeWeight l r l' r' k * (u (x + (k : ℝ) * h) - T.eval (x + (k : ℝ) * h))‖
        ≤ ‖(1 / h ^ 2) * ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
            hvCellWeight l r l' r' ν *
              (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y - T.eval y)‖ +
          ‖(1 / h) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
            hvNodeWeight l r l' r' k * (u (x + (k : ℝ) * h) - T.eval (x + (k : ℝ) * h))‖ :=
          norm_add_le _ _
    _ ≤ (1 / |h| ^ 2) * ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
          (|hvCellWeight l r l' r' ν| *
            (K * ((max ν.natAbs (ν + 1).natAbs : ℝ) * |h|) ^ (p + 1) / (p.factorial : ℝ)) *
            |h|) +
        (1 / |h|) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
          (|hvNodeWeight l r l' r' k| *
            (K * ((k.natAbs : ℝ) * |h|) ^ (p + 1) / (p.factorial : ℝ))) := by
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_div, abs_one, abs_of_nonneg (sq_nonneg h), ← sq_abs h,
            abs_div, abs_one]
          exact add_le_add
            (mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum hcell_bound))
              (div_nonneg zero_le_one (sq_nonneg _)))
            (mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum hnode_bound))
              (div_nonneg zero_le_one (abs_nonneg _)))
    _ = hvTruncErrConst l r l' r' * K * |h| ^ p := by
          rw [hvTruncErrConst_def]
          have habs_ne : |h| ≠ 0 := abs_ne_zero.mpr hh
          have hsum1 :
              (1 / |h| ^ 2) * ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
                (|hvCellWeight l r l' r' ν| *
                  (K * ((max ν.natAbs (ν + 1).natAbs : ℝ) * |h|) ^ (p + 1) /
                    (p.factorial : ℝ)) * |h|) =
              (1 / (p.factorial : ℝ)) * (∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
                |hvCellWeight l r l' r' ν| *
                  (max ν.natAbs (ν + 1).natAbs : ℝ) ^ (p + 1)) * K * |h| ^ p := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [mul_pow, pow_succ |h| p]
            field_simp [habs_ne]
          have hsum2 :
              (1 / |h|) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
                (|hvNodeWeight l r l' r' k| *
                  (K * ((k.natAbs : ℝ) * |h|) ^ (p + 1) / (p.factorial : ℝ))) =
              (1 / (p.factorial : ℝ)) * (∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
                |hvNodeWeight l r l' r' k| * (k.natAbs : ℝ) ^ (p + 1)) * K * |h| ^ p := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_pow, pow_succ |h| p]
            field_simp [habs_ne]
          rw [hsum1, hsum2]
          ring

end TruncationError

/-! ### 3. Fourier Symbols and Frank–Hermite Stability Criterion -/

section FourierSymbols

/-- Nodal Fourier symbol `H(θ) = ∑_{k = -l'}^{r'} β_k e^{i k θ}` of the hybrid-variable DDO. -/
@[expose] noncomputable def hvSymbolH (l r l' r' : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
    (hvNodeWeight l r l' r' k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ)

/-- Definitional unfolding of `NumericalAnalysis.hvSymbolH`. -/
theorem hvSymbolH_def (l r l' r' : ℕ) (θ : ℝ) :
    hvSymbolH l r l' r' θ =
      ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
        (hvNodeWeight l r l' r' k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ) := rfl

/-- Cell-average Fourier symbol `G(θ) = ∑_{ν = -l}^{r - 1} α_ν e^{i ν θ}` of the
hybrid-variable DDO. -/
@[expose] noncomputable def hvSymbolG (l r l' r' : ℕ) (θ : ℝ) : ℂ :=
  ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
    (hvCellWeight l r l' r' ν : ℂ) * Complex.exp (Complex.I * (ν : ℂ) * θ)

/-- Definitional unfolding of `NumericalAnalysis.hvSymbolG`. -/
theorem hvSymbolG_def (l r l' r' : ℕ) (θ : ℝ) :
    hvSymbolG l r l' r' θ =
      ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
        (hvCellWeight l r l' r' ν : ℂ) * Complex.exp (Complex.I * (ν : ℂ) * θ) := rfl

/-- Combined cell-flux Fourier symbol `F(θ) = (e^{i θ} - 1) G(θ)`. -/
@[expose] noncomputable def hvSymbolF (l r l' r' : ℕ) (θ : ℝ) : ℂ :=
  (Complex.exp (Complex.I * θ) - 1) * hvSymbolG l r l' r' θ

/-- Definitional unfolding of `NumericalAnalysis.hvSymbolF`. -/
theorem hvSymbolF_def (l r l' r' : ℕ) (θ : ℝ) :
    hvSymbolF l r l' r' θ =
      (Complex.exp (Complex.I * θ) - 1) * hvSymbolG l r l' r' θ := rfl

@[simp, grind =]
theorem hvSymbolH_zero (l r l' r' : ℕ) :
    hvSymbolH l r l' r' 0 = ∑ k ∈ Finset.Icc (-(l' : ℤ)) r', (hvNodeWeight l r l' r' k : ℂ) := by
  simp [hvSymbolH_def]

@[simp, grind =]
theorem hvSymbolF_zero (l r l' r' : ℕ) :
    hvSymbolF l r l' r' 0 = 0 := by
  simp [hvSymbolF_def]

private theorem re_ofReal_mul_exp_I_mul_int (c : ℝ) (k : ℤ) (θ : ℝ) :
    ((c : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ)).re = c * Real.cos ((k : ℝ) * θ) := by
  have harg : Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hexp : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      (Real.cos ((k : ℝ) * θ) : ℂ) + (Real.sin ((k : ℝ) * θ) : ℂ) * Complex.I := by
    rw [harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp, mul_add, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

/-- Cosine expansion of `(hvSymbolH l r l' r' θ).re` for `r' ≤ l'`:
`β_0 + ∑_{k=1}^{r'} (β_k + β_{-k}) cos(k θ) + ∑_{k = r'+1}^{l'} β_{-k} cos(k θ)`. -/
theorem hvSymbolH_re_eq_cos_sum {l r l' r' : ℕ} (hrl : r' ≤ l') (θ : ℝ) :
    (hvSymbolH l r l' r' θ).re =
      hvNodeWeight l r l' r' 0 +
      ∑ k ∈ Finset.Icc 1 r',
        (hvNodeWeight l r l' r' (k : ℤ) + hvNodeWeight l r l' r' (-(k : ℤ))) *
          Real.cos ((k : ℝ) * θ) +
      ∑ k ∈ Finset.Icc (r' + 1) l',
        hvNodeWeight l r l' r' (-(k : ℤ)) * Real.cos ((k : ℝ) * θ) := by
  -- Step 1: evaluate the real part termwise and split out `k = 0`.
  rw [hvSymbolH_def, Complex.re_sum]
  rw [Finset.sum_congr rfl fun k _ ↦ re_ofReal_mul_exp_I_mul_int (hvNodeWeight l r l' r' k) k θ]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(l' : ℤ)) r' := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase (Finset.Icc (-(l' : ℤ)) r') _ h0_mem]
  have h0_cos : hvNodeWeight l r l' r' 0 * Real.cos (((0 : ℤ) : ℝ) * θ) =
      hvNodeWeight l r l' r' 0 := by simp
  rw [h0_cos]
  -- Step 2: split negative and positive indices and reindex both halves to `ℕ`.
  have herase_split : (Finset.Icc (-(l' : ℤ)) r').erase 0 =
      Finset.Icc (-(l' : ℤ)) (-1) ∪ Finset.Icc 1 (r' : ℤ) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    omega
  have herase_disj : Disjoint (Finset.Icc (-(l' : ℤ)) (-1)) (Finset.Icc 1 (r' : ℤ)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2
      omega
  rw [herase_split, Finset.sum_union herase_disj]
  have hneg_bij :
      ∑ k ∈ Finset.Icc (-(l' : ℤ)) (-1),
        hvNodeWeight l r l' r' k * Real.cos ((k : ℝ) * θ) =
      ∑ k ∈ Finset.Icc 1 l',
        hvNodeWeight l r l' r' (-(k : ℤ)) * Real.cos ((k : ℝ) * θ) := by
    refine Finset.sum_bij (fun k _ ↦ (-k).toNat)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact ⟨-(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hk_neg : -(((-k).toNat : ℕ) : ℤ) = k := by omega
        have hcos : Real.cos ((k : ℝ) * θ) = Real.cos ((((-k).toNat : ℕ) : ℝ) * θ) := by
          have hcast : -(k : ℝ) = (((-k).toNat : ℕ) : ℝ) := by
            exact_mod_cast (by omega : -k = (((-k).toNat : ℕ) : ℤ))
          rw [← Real.cos_neg, ← neg_mul, hcast]
        rw [hk_neg, hcos])
  have hpos_bij :
      ∑ k ∈ Finset.Icc 1 (r' : ℤ),
        hvNodeWeight l r l' r' k * Real.cos ((k : ℝ) * θ) =
      ∑ k ∈ Finset.Icc 1 r',
        hvNodeWeight l r l' r' (k : ℤ) * Real.cos ((k : ℝ) * θ) := by
    refine Finset.sum_bij (fun k _ ↦ k.toNat)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
        have hk_real : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
        rw [hk_eq, hk_real])
  -- Step 3: pair `±k` for `1 ≤ k ≤ r'` and isolate the remaining tail `r' + 1 ≤ k ≤ l'`.
  have hnat_split : Finset.Icc 1 l' = Finset.Icc 1 r' ∪ Finset.Icc (r' + 1) l' := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hnat_disj : Disjoint (Finset.Icc 1 r') (Finset.Icc (r' + 1) l') :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2
      omega
  rw [hneg_bij, hpos_bij, hnat_split, Finset.sum_union hnat_disj]
  have hpair :
      ∑ k ∈ Finset.Icc 1 r',
        hvNodeWeight l r l' r' (-(k : ℤ)) * Real.cos ((k : ℝ) * θ) +
      ∑ k ∈ Finset.Icc 1 r',
        hvNodeWeight l r l' r' (k : ℤ) * Real.cos ((k : ℝ) * θ) =
      ∑ k ∈ Finset.Icc 1 r',
        (hvNodeWeight l r l' r' (k : ℤ) + hvNodeWeight l r l' r' (-(k : ℤ))) *
          Real.cos ((k : ℝ) * θ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Frank–Hermite stability criterion: all complex roots `z` of `z^2 - H z - F = 0` satisfy
`0 < z.re` if and only if `0 < H.re` and `H.re * (starRingEnd ℂ H * F).re + F.im ^ 2 < 0`. -/
theorem quadratic_roots_re_pos_iff (H F : ℂ) :
    (∀ z : ℂ, z ^ 2 - H * z - F = 0 → 0 < z.re) ↔
      0 < H.re ∧ H.re * (starRingEnd ℂ H * F).re + F.im ^ 2 < 0 := by
  -- Step 1: factor `z^2 - H z - F = (z - z₁)(z - z₂)` over `ℂ` and compute the Frank identity.
  have hdeg : (X ^ 2 - C H * X - C F : Polynomial ℂ).degree ≠ 0 := by
    intro h0
    have hnat : (X ^ 2 - C H * X - C F : Polynomial ℂ).natDegree = 2 := by
      compute_degree!
    rw [natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)] at hnat
    omega
  obtain ⟨z₁, hz₁_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C H * X - C F) hdeg
  have hz₁ : z₁ ^ 2 - H * z₁ - F = 0 := by
    simpa [eval_sub, eval_pow, eval_X, eval_mul, eval_C] using hz₁_root
  set z₂ : ℂ := H - z₁
  have hH : H = z₁ + z₂ := by simp [z₂]
  have hF : F = -(z₁ * z₂) := by
    simp only [z₂]
    linear_combination -hz₁
  have hfac : ∀ z : ℂ, z ^ 2 - H * z - F = (z - z₁) * (z - z₂) := by
    intro z
    rw [hH, hF]
    ring
  have hre_id : H.re = z₁.re + z₂.re := by rw [hH, Complex.add_re]
  have hfrank_id :
      H.re * (starRingEnd ℂ H * F).re + F.im ^ 2 =
        -z₁.re * z₂.re * ((z₁.re + z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2) := by
    rw [hH, hF]
    simp only [map_add, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
    ring
  -- Step 2: deduce equivalence between `0 < z₁.re ∧ 0 < z₂.re` and the two real inequalities.
  constructor
  · intro hpos
    have hz₁_pos : 0 < z₁.re := hpos z₁ hz₁
    have hz₂_pos : 0 < z₂.re := hpos z₂ (by rw [hfac z₂, sub_self, mul_zero])
    refine ⟨by linarith, ?_⟩
    rw [hfrank_id]
    have hsq_pos : 0 < (z₁.re + z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by positivity
    have hprod_pos : 0 < z₁.re * z₂.re * ((z₁.re + z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2) :=
      mul_pos (mul_pos hz₁_pos hz₂_pos) hsq_pos
    linarith
  · rintro ⟨hH_pos, hF_neg⟩ z hz
    rw [hre_id] at hH_pos
    rw [hfrank_id] at hF_neg
    have hsq_nonneg : 0 ≤ (z₁.re + z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by positivity
    have hprod_pos : 0 < z₁.re * z₂.re := by
      by_contra hle
      push Not at hle
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg hle hsq_nonneg
      linarith
    have hz₁_pos : 0 < z₁.re := by
      by_contra hle
      push Not at hle
      have hz₂_pos : 0 < z₂.re := by linarith
      have hnonpos : z₁.re * z₂.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hz₂_pos.le
      linarith
    have hz₂_pos : 0 < z₂.re := by
      by_contra hle
      push Not at hle
      have hnonpos : z₁.re * z₂.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz₁_pos.le hle
      linarith
    rw [hfac z, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl
    · exact hz₁_pos
    · exact hz₂_pos

end FourierSymbols

end NumericalAnalysis
