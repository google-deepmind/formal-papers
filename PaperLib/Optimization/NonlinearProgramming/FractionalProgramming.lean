/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Fractional Programming

This module develops the algebraic and analytic foundations of the complex quadratic transform
and Lagrangian dual transform for sum-of-logarithms-of-ratios fractional programming. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Complex quadratic transform (`Optimization.complexQuadTransformTerm`,
   `Optimization.optQuadWeight`)**: decouples complex ratios `(1 + ρ) * ‖a‖ ^ 2 / (‖a‖ ^ 2 + b)`
   via the concave quadratic surrogate
   `2 * √(1 + ρ) * Re(star ϖ * a) - ‖ϖ‖ ^ 2 * (‖a‖ ^ 2 + b)`, establishing the exact
   completing-the-square identity, closed-form optimal auxiliary weight, global upper bound, and
   unique maximizer characterization.
2. **Scalar logarithmic–square-root dual auxiliary optimization (`Optimization.optDualAuxVar`)**:
   closed-form maximizer `(ξ ^ 2 + ξ * √(ξ ^ 2 + 4)) / 2` of
   `log (1 + ρ) - ρ + 2 * √(1 + ρ) * ξ` over `ρ > -1`, with domain positivity, nonnegativity,
   perfect-square identity, global optimality, and uniqueness.
3. **Lagrangian dual and quadratic surrogate (`Optimization.dualLogSumSurrogate`)**: global
   minorization bound and exact attainment for `∑ k ∈ s, Real.log (1 + ‖a k‖ ^ 2 / b k)` and its
   base-2 logarithm counterpart.
4. **Non-degenerate complex witnesses**: concrete two-channel attainment and strict
   weight-suboptimality witnesses.

## Main definitions

* `Optimization.complexQuadTransformTerm`: complex quadratic transform surrogate term.
* `Optimization.optQuadWeight`: closed-form optimal complex auxiliary weight.
* `Optimization.optDualAuxVar`: closed-form optimal scalar dual auxiliary variable.
* `Optimization.dualLogSumSurrogate`: joint Lagrangian dual and quadratic transform surrogate for
  finite sums of logarithmic ratios.

## Main results

* `Optimization.complexQuadTransformTerm_eq_sub_sq`,
  `Optimization.complexQuadTransformTerm_optQuadWeight`,
  `Optimization.complexQuadTransformTerm_le`,
  `Optimization.complexQuadTransformTerm_eq_opt_iff`: completing-the-square decomposition, exact
  attainment, global upper bound, and uniqueness of the optimal complex weight.
* `Optimization.one_add_optDualAuxVar_eq_sq`, `Optimization.optDualAuxVar_gt_neg_one`,
  `Optimization.optDualAuxVar_nonneg_of_nonneg`, `Optimization.log_sub_add_two_sqrt_le`,
  `Optimization.log_sub_add_two_sqrt_eq_iff`: algebraic identities, domain bounds, global
  optimality, and uniqueness for `Optimization.optDualAuxVar`.
* `Optimization.dualLogSumSurrogate_le`, `Optimization.dualLogSumSurrogate_opt`,
  `Optimization.dualLogSumSurrogate_logb_two_le`,
  `Optimization.dualLogSumSurrogate_logb_two_opt`: natural- and base-2 logarithm global upper
  bounds and exact attainment for `Optimization.dualLogSumSurrogate`.
* `Optimization.exists_dualLogSumSurrogate_fin2_witness`,
  `Optimization.exists_complexQuadTransformTerm_strict_subopt_witness`: concrete non-degenerate
  two-channel attainment and strict weight-suboptimality witnesses.

## References

* K. Shen and W. Yu, *Fractional Programming for Communication Systems—Part I: Power Control and
  Beamforming*, IEEE Trans. Signal Process. 66 (2018), no. 10, 2616–2630,
  `doi:10.1109/tsp.2018.2812733`.
* K. Shen and W. Yu, *Fractional Programming for Communication Systems—Part II: Uplink Scheduling
  via Matching*, IEEE Trans. Signal Process. 66 (2018), no. 10, 2631–2644,
  `doi:10.1109/tsp.2018.2812748`.
* I. M. Stancu-Minasian, *Fractional Programming: Theory, Methods and Applications*, Springer,
  1997, `doi:10.1007/978-94-009-0035-6`.
* Zijian Zhang, Linglong Dai, Xibi Chen, Changhao Liu, Fan Yang, et al., *Active RISs: Signal
  Modeling, Asymptotic Analysis, and Beamforming Design*, arXiv:2301.00161 (2022) (source
  licensed under CC0 1.0).

## Tags

fractional programming, quadratic transform, Lagrangian dual transform, concave surrogate,
sum-rate maximization
-/

public section

namespace Optimization

/-! ### Complex Quadratic Transform -/

section QuadraticTransform

/-- Complex quadratic transform surrogate term
`2 * √(1 + ρ) * Re(star ϖ * a) - ‖ϖ‖ ^ 2 * (‖a‖ ^ 2 + b)` for decoupling a ratio with complex
numerator `a`, real denominator offset `b`, dual parameter `ρ > -1`, and auxiliary weight `ϖ`. -/
@[expose] noncomputable def complexQuadTransformTerm (a : ℂ) (b ρ : ℝ) (ϖ : ℂ) : ℝ :=
  2 * Real.sqrt (1 + ρ) * (star ϖ * a).re - ‖ϖ‖ ^ 2 * (‖a‖ ^ 2 + b)

/-- Definitional equality for `Optimization.complexQuadTransformTerm`. -/
lemma complexQuadTransformTerm_def (a : ℂ) (b ρ : ℝ) (ϖ : ℂ) :
    complexQuadTransformTerm a b ρ ϖ =
      2 * Real.sqrt (1 + ρ) * (star ϖ * a).re - ‖ϖ‖ ^ 2 * (‖a‖ ^ 2 + b) := rfl

/-- Evaluation of `Optimization.complexQuadTransformTerm` when the complex numerator `a`
vanishes. -/
@[simp, grind =]
lemma complexQuadTransformTerm_zero_num (b ρ : ℝ) (ϖ : ℂ) :
    complexQuadTransformTerm 0 b ρ ϖ = -(‖ϖ‖ ^ 2 * b) := by
  simp [complexQuadTransformTerm_def]

/-- Evaluation of `Optimization.complexQuadTransformTerm` when the auxiliary weight `ϖ`
vanishes. -/
@[simp, grind =]
lemma complexQuadTransformTerm_zero_weight (a : ℂ) (b ρ : ℝ) :
    complexQuadTransformTerm a b ρ 0 = 0 := by
  simp [complexQuadTransformTerm_def]

/-- Closed-form optimal complex auxiliary weight `√(1 + ρ) * a / (‖a‖ ^ 2 + b)` maximizing
`Optimization.complexQuadTransformTerm a b ρ ϖ` over `ϖ : ℂ`. -/
@[expose] noncomputable def optQuadWeight (a : ℂ) (b ρ : ℝ) : ℂ :=
  ((Real.sqrt (1 + ρ) : ℝ) : ℂ) * a / ((‖a‖ ^ 2 + b : ℝ) : ℂ)

/-- Definitional equality for `Optimization.optQuadWeight`. -/
lemma optQuadWeight_def (a : ℂ) (b ρ : ℝ) :
    optQuadWeight a b ρ =
      ((Real.sqrt (1 + ρ) : ℝ) : ℂ) * a / ((‖a‖ ^ 2 + b : ℝ) : ℂ) := rfl

/-- When the complex numerator `a` vanishes, `Optimization.optQuadWeight` vanishes. -/
@[simp, grind =]
lemma optQuadWeight_zero (b ρ : ℝ) :
    optQuadWeight 0 b ρ = 0 := by
  simp [optQuadWeight_def]

/-- Completing-the-square identity for `Optimization.complexQuadTransformTerm` around
`Optimization.optQuadWeight` when `0 < b` and `-1 < ρ`. -/
theorem complexQuadTransformTerm_eq_sub_sq {a : ℂ} {b ρ : ℝ} {ϖ : ℂ} (hb : 0 < b) (hρ : -1 < ρ) :
    complexQuadTransformTerm a b ρ ϖ =
      (1 + ρ) * ‖a‖ ^ 2 / (‖a‖ ^ 2 + b) - (‖a‖ ^ 2 + b) * ‖ϖ - optQuadWeight a b ρ‖ ^ 2 := by
  have hd : 0 < ‖a‖ ^ 2 + b := by positivity
  have h1ρ : 0 ≤ 1 + ρ := by linarith
  have hsqrt : Real.sqrt (1 + ρ) ^ 2 = 1 + ρ := Real.sq_sqrt h1ρ
  rw [complexQuadTransformTerm_def, optQuadWeight_def]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    at hd ⊢
  set s := Real.sqrt (1 + ρ)
  rw [← sub_eq_zero]
  field_simp [hd.ne']
  ring_nf
  rw [hsqrt]
  ring

/-- Exact attainment of the ratio `(1 + ρ) * ‖a‖ ^ 2 / (‖a‖ ^ 2 + b)` by
`Optimization.complexQuadTransformTerm` at `Optimization.optQuadWeight` for `0 < b` and
`-1 < ρ`. -/
@[simp]
theorem complexQuadTransformTerm_optQuadWeight {a : ℂ} {b ρ : ℝ} (hb : 0 < b) (hρ : -1 < ρ) :
    complexQuadTransformTerm a b ρ (optQuadWeight a b ρ) = (1 + ρ) * ‖a‖ ^ 2 / (‖a‖ ^ 2 + b) := by
  simp [complexQuadTransformTerm_eq_sub_sq hb hρ]

/-- Global upper bound on `Optimization.complexQuadTransformTerm` over `ϖ : ℂ` for `0 < b` and
`-1 < ρ`. -/
theorem complexQuadTransformTerm_le {a : ℂ} {b ρ : ℝ} {ϖ : ℂ} (hb : 0 < b) (hρ : -1 < ρ) :
    complexQuadTransformTerm a b ρ ϖ ≤ complexQuadTransformTerm a b ρ (optQuadWeight a b ρ) := by
  rw [complexQuadTransformTerm_eq_sub_sq hb hρ, complexQuadTransformTerm_optQuadWeight hb hρ]
  have hnonneg : 0 ≤ (‖a‖ ^ 2 + b) * ‖ϖ - optQuadWeight a b ρ‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the global maximizer `Optimization.optQuadWeight` of
`Optimization.complexQuadTransformTerm` for `0 < b` and `-1 < ρ`. -/
theorem complexQuadTransformTerm_eq_opt_iff {a : ℂ} {b ρ : ℝ} {ϖ : ℂ} (hb : 0 < b) (hρ : -1 < ρ) :
    complexQuadTransformTerm a b ρ ϖ = complexQuadTransformTerm a b ρ (optQuadWeight a b ρ) ↔
      ϖ = optQuadWeight a b ρ := by
  rw [complexQuadTransformTerm_eq_sub_sq hb hρ, complexQuadTransformTerm_optQuadWeight hb hρ]
  have hd : 0 < ‖a‖ ^ 2 + b := by positivity
  constructor
  · intro h
    have hmul : (‖a‖ ^ 2 + b) * ‖ϖ - optQuadWeight a b ρ‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | hsq
    · exact absurd h0 hd.ne'
    · rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
      exact hsq
  · rintro rfl
    simp

end QuadraticTransform

/-! ### Scalar Logarithmic–Square-Root Dual Auxiliary Optimization -/

section DualAuxVar

/-- Closed-form optimal scalar dual variable `(ξ ^ 2 + ξ * √(ξ ^ 2 + 4)) / 2` maximizing
`log (1 + ρ) - ρ + 2 * √(1 + ρ) * ξ` over `ρ > -1`. -/
@[expose] noncomputable def optDualAuxVar (ξ : ℝ) : ℝ :=
  (ξ ^ 2 + ξ * Real.sqrt (ξ ^ 2 + 4)) / 2

/-- Definitional equality for `Optimization.optDualAuxVar`. -/
lemma optDualAuxVar_def (ξ : ℝ) :
    optDualAuxVar ξ = (ξ ^ 2 + ξ * Real.sqrt (ξ ^ 2 + 4)) / 2 := rfl

private lemma half_add_sqrt_pos (ξ : ℝ) : 0 < (ξ + Real.sqrt (ξ ^ 2 + 4)) / 2 := by
  have habs : |ξ| < Real.sqrt (ξ ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg ξ) (by linarith)
  linarith [neg_le_abs ξ]

/-- Exact perfect-square identity `1 + optDualAuxVar ξ = ((ξ + √(ξ ^ 2 + 4)) / 2) ^ 2`. -/
theorem one_add_optDualAuxVar_eq_sq (ξ : ℝ) :
    1 + optDualAuxVar ξ = ((ξ + Real.sqrt (ξ ^ 2 + 4)) / 2) ^ 2 := by
  have hsq : Real.sqrt (ξ ^ 2 + 4) ^ 2 = ξ ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rw [optDualAuxVar_def]
  calc 1 + (ξ ^ 2 + ξ * Real.sqrt (ξ ^ 2 + 4)) / 2
      = (ξ ^ 2 + 2 * ξ * Real.sqrt (ξ ^ 2 + 4) + (ξ ^ 2 + 4)) / 4 := by ring
    _ = (ξ ^ 2 + 2 * ξ * Real.sqrt (ξ ^ 2 + 4) + Real.sqrt (ξ ^ 2 + 4) ^ 2) / 4 := by rw [hsq]
    _ = ((ξ + Real.sqrt (ξ ^ 2 + 4)) / 2) ^ 2 := by ring

/-- Strict lower bound `-1 < optDualAuxVar ξ` ensuring `1 + optDualAuxVar ξ > 0` for all
`ξ : ℝ`. -/
theorem optDualAuxVar_gt_neg_one (ξ : ℝ) : -1 < optDualAuxVar ξ := by
  have hpos : 0 < ((ξ + Real.sqrt (ξ ^ 2 + 4)) / 2) ^ 2 := sq_pos_of_pos (half_add_sqrt_pos ξ)
  linarith [one_add_optDualAuxVar_eq_sq ξ]

/-- Nonnegativity of `Optimization.optDualAuxVar ξ` when `0 ≤ ξ`. -/
theorem optDualAuxVar_nonneg_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) : 0 ≤ optDualAuxVar ξ := by
  rw [optDualAuxVar_def]
  positivity

private lemma log_sub_add_two_sqrt_diff (ξ : ℝ) {ρ : ℝ} (hρ : -1 < ρ) :
    let t := Real.sqrt (1 + ρ)
    let ts := (ξ + Real.sqrt (ξ ^ 2 + 4)) / 2
    (Real.log (1 + optDualAuxVar ξ) - optDualAuxVar ξ + 2 * Real.sqrt (1 + optDualAuxVar ξ) * ξ) -
      (Real.log (1 + ρ) - ρ + 2 * Real.sqrt (1 + ρ) * ξ) =
      2 * (t / ts - 1 - Real.log (t / ts)) + (ts - t) ^ 2 := by
  intro t ts
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have hts_pos : 0 < ts := half_add_sqrt_pos ξ
  have h1ρ : 1 + ρ = t ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have h1opt : 1 + optDualAuxVar ξ = ts ^ 2 := one_add_optDualAuxVar_eq_sq ξ
  have hsqrt_opt : Real.sqrt (1 + optDualAuxVar ξ) = ts := by
    rw [h1opt, Real.sqrt_sq hts_pos.le]
  have hsqrt_ρ : Real.sqrt (1 + ρ) = t := rfl
  have hlog_opt : Real.log (1 + optDualAuxVar ξ) = 2 * Real.log ts := by
    rw [h1opt, Real.log_pow]
    norm_num
  have hlog_ρ : Real.log (1 + ρ) = 2 * Real.log t := by
    rw [h1ρ, Real.log_pow]
    norm_num
  have hlog_div : Real.log (t / ts) = Real.log t - Real.log ts :=
    Real.log_div ht_pos.ne' hts_pos.ne'
  have hopt_eq : optDualAuxVar ξ = ξ * ts := by
    rw [optDualAuxVar_def]
    dsimp only [ts]
    ring
  have hξ_ts : ξ * ts = ts ^ 2 - 1 := by linarith
  have hξ_eq : ξ = (ts ^ 2 - 1) / ts := eq_div_of_mul_eq hts_pos.ne' hξ_ts
  have hρ_eq : ρ = t ^ 2 - 1 := by linarith
  rw [hlog_opt, hlog_ρ, hlog_div, hsqrt_opt, hsqrt_ρ, hopt_eq]
  conv_lhs => rw [hρ_eq, hξ_eq]
  field_simp [hts_pos.ne']
  ring

/-- Global upper bound showing `Optimization.optDualAuxVar ξ` maximizes
`ρ ↦ log (1 + ρ) - ρ + 2 * √(1 + ρ) * ξ` over all `ρ > -1`. -/
theorem log_sub_add_two_sqrt_le (ξ : ℝ) {ρ : ℝ} (hρ : -1 < ρ) :
    Real.log (1 + ρ) - ρ + 2 * Real.sqrt (1 + ρ) * ξ ≤
      Real.log (1 + optDualAuxVar ξ) - optDualAuxVar ξ +
        2 * Real.sqrt (1 + optDualAuxVar ξ) * ξ := by
  have ht_pos : 0 < Real.sqrt (1 + ρ) := Real.sqrt_pos.mpr (by linarith)
  have hts_pos : 0 < (ξ + Real.sqrt (ξ ^ 2 + 4)) / 2 := half_add_sqrt_pos ξ
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht_pos hts_pos)
  have hsq : 0 ≤ ((ξ + Real.sqrt (ξ ^ 2 + 4)) / 2 - Real.sqrt (1 + ρ)) ^ 2 := sq_nonneg _
  linarith [log_sub_add_two_sqrt_diff ξ hρ]

/-- Uniqueness of the global maximizer `Optimization.optDualAuxVar ξ` of
`ρ ↦ log (1 + ρ) - ρ + 2 * √(1 + ρ) * ξ` over `ρ > -1`. -/
theorem log_sub_add_two_sqrt_eq_iff (ξ : ℝ) {ρ : ℝ} (hρ : -1 < ρ) :
    Real.log (1 + ρ) - ρ + 2 * Real.sqrt (1 + ρ) * ξ =
      Real.log (1 + optDualAuxVar ξ) - optDualAuxVar ξ +
        2 * Real.sqrt (1 + optDualAuxVar ξ) * ξ ↔
      ρ = optDualAuxVar ξ := by
  constructor
  · intro heq
    have ht_pos : 0 < Real.sqrt (1 + ρ) := Real.sqrt_pos.mpr (by linarith)
    have hts_pos : 0 < (ξ + Real.sqrt (ξ ^ 2 + 4)) / 2 := half_add_sqrt_pos ξ
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht_pos hts_pos)
    have hsq_nonneg : 0 ≤ ((ξ + Real.sqrt (ξ ^ 2 + 4)) / 2 - Real.sqrt (1 + ρ)) ^ 2 :=
      sq_nonneg _
    have hdiff := log_sub_add_two_sqrt_diff ξ hρ
    have hsq_zero : ((ξ + Real.sqrt (ξ ^ 2 + 4)) / 2 - Real.sqrt (1 + ρ)) ^ 2 = 0 := by
      linarith
    have ht_eq : Real.sqrt (1 + ρ) = (ξ + Real.sqrt (ξ ^ 2 + 4)) / 2 := by
      linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)]
    have h1ρ : 1 + ρ = Real.sqrt (1 + ρ) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    rw [ht_eq, ← one_add_optDualAuxVar_eq_sq] at h1ρ
    linarith
  · rintro rfl
    rfl

end DualAuxVar

/-! ### Lagrangian Dual and Quadratic Surrogate for Sums of Logarithms of Ratios -/

section DualLogSum

/-- Joint Lagrangian dual and quadratic transform surrogate
`∑ k ∈ s, (log (1 + ρ k) - ρ k + complexQuadTransformTerm (a k) (b k) (ρ k) (ϖ k))`
for a finite sum of logarithmic ratio objectives `∑ k ∈ s, log (1 + ‖a k‖ ^ 2 / b k)`. -/
@[expose] noncomputable def dualLogSumSurrogate {ι : Type*} (a : ι → ℂ) (b : ι → ℝ) (s : Finset ι)
    (ρ : ι → ℝ) (ϖ : ι → ℂ) : ℝ :=
  ∑ k ∈ s, (Real.log (1 + ρ k) - ρ k + complexQuadTransformTerm (a k) (b k) (ρ k) (ϖ k))

/-- Definitional equality for `Optimization.dualLogSumSurrogate`. -/
lemma dualLogSumSurrogate_def {ι : Type*} (a : ι → ℂ) (b : ι → ℝ) (s : Finset ι)
    (ρ : ι → ℝ) (ϖ : ι → ℂ) :
    dualLogSumSurrogate a b s ρ ϖ =
      ∑ k ∈ s, (Real.log (1 + ρ k) - ρ k + complexQuadTransformTerm (a k) (b k) (ρ k) (ϖ k)) := rfl

private lemma dualLogSum_term_le {a : ℂ} {b ρ : ℝ} {ϖ : ℂ} (hb : 0 < b) (hρ : -1 < ρ) :
    Real.log (1 + ρ) - ρ + complexQuadTransformTerm a b ρ ϖ ≤ Real.log (1 + ‖a‖ ^ 2 / b) := by
  have hq := complexQuadTransformTerm_le (a := a) (ϖ := ϖ) hb hρ
  rw [complexQuadTransformTerm_optQuadWeight hb hρ] at hq
  have h1ρ : 0 < 1 + ρ := by linarith
  have hden : 0 < ‖a‖ ^ 2 + b := by positivity
  have harg : 0 < 1 + ‖a‖ ^ 2 / b := by positivity
  have hu : 0 < (1 + ρ) * b / (‖a‖ ^ 2 + b) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hu
  have hdiv_eq : (1 + ρ) / (1 + ‖a‖ ^ 2 / b) = (1 + ρ) * b / (‖a‖ ^ 2 + b) := by
    field_simp [hb.ne', hden.ne']
    ring
  rw [← hdiv_eq, Real.log_div h1ρ.ne' harg.ne'] at hlog
  have halg : (1 + ρ) * b / (‖a‖ ^ 2 + b) - 1 = ρ - (1 + ρ) * ‖a‖ ^ 2 / (‖a‖ ^ 2 + b) := by
    field_simp [hden.ne']
    ring
  linarith

/-- Global upper bound showing `Optimization.dualLogSumSurrogate` minorizes
`∑ k ∈ s, Real.log (1 + ‖a k‖ ^ 2 / b k)` whenever `0 < b k` and `-1 < ρ k` for all `k ∈ s`. -/
theorem dualLogSumSurrogate_le {ι : Type*} (a : ι → ℂ) (b : ι → ℝ) (s : Finset ι)
    (ρ : ι → ℝ) (ϖ : ι → ℂ) (hb : ∀ k ∈ s, 0 < b k) (hρ : ∀ k ∈ s, -1 < ρ k) :
    dualLogSumSurrogate a b s ρ ϖ ≤ ∑ k ∈ s, Real.log (1 + ‖a k‖ ^ 2 / b k) := by
  rw [dualLogSumSurrogate_def]
  exact Finset.sum_le_sum fun k hk ↦ dualLogSum_term_le (hb k hk) (hρ k hk)

/-- Exact attainment of `∑ k ∈ s, Real.log (1 + ‖a k‖ ^ 2 / b k)` by
`Optimization.dualLogSumSurrogate` at `ρ k = ‖a k‖ ^ 2 / b k` and
`ϖ k = optQuadWeight (a k) (b k) (‖a k‖ ^ 2 / b k)` when `0 < b k` for all `k ∈ s`. -/
theorem dualLogSumSurrogate_opt {ι : Type*} (a : ι → ℂ) (b : ι → ℝ) (s : Finset ι)
    (hb : ∀ k ∈ s, 0 < b k) :
    dualLogSumSurrogate a b s (fun k ↦ ‖a k‖ ^ 2 / b k)
        (fun k ↦ optQuadWeight (a k) (b k) (‖a k‖ ^ 2 / b k)) =
      ∑ k ∈ s, Real.log (1 + ‖a k‖ ^ 2 / b k) := by
  rw [dualLogSumSurrogate_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hbk : 0 < b k := hb k hk
  have hρk : -1 < ‖a k‖ ^ 2 / b k := by
    have hnn : 0 ≤ ‖a k‖ ^ 2 / b k := by positivity
    linarith
  rw [complexQuadTransformTerm_optQuadWeight hbk hρk]
  have hden : ‖a k‖ ^ 2 + b k ≠ 0 := by positivity
  have halg : (1 + ‖a k‖ ^ 2 / b k) * ‖a k‖ ^ 2 / (‖a k‖ ^ 2 + b k) = ‖a k‖ ^ 2 / b k := by
    field_simp [hbk.ne', hden]
    ring
  rw [halg, sub_add_cancel]

private lemma log_two_mul_sum_logb_two {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.log 2 * ∑ k ∈ s, Real.logb 2 (f k) = ∑ k ∈ s, Real.log (f k) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']

/-- Base-2 logarithm global upper bound for `Optimization.dualLogSumSurrogate` with exact
`Real.log 2` scale factor. -/
theorem dualLogSumSurrogate_logb_two_le {ι : Type*} (a : ι → ℂ) (b : ι → ℝ) (s : Finset ι)
    (ρ : ι → ℝ) (ϖ : ι → ℂ) (hb : ∀ k ∈ s, 0 < b k) (hρ : ∀ k ∈ s, -1 < ρ k) :
    dualLogSumSurrogate a b s ρ ϖ ≤ Real.log 2 * ∑ k ∈ s, Real.logb 2 (1 + ‖a k‖ ^ 2 / b k) := by
  rw [log_two_mul_sum_logb_two]
  exact dualLogSumSurrogate_le a b s ρ ϖ hb hρ

/-- Base-2 logarithm exact attainment for `Optimization.dualLogSumSurrogate` with exact
`Real.log 2` scale factor. -/
theorem dualLogSumSurrogate_logb_two_opt {ι : Type*} (a : ι → ℂ) (b : ι → ℝ) (s : Finset ι)
    (hb : ∀ k ∈ s, 0 < b k) :
    dualLogSumSurrogate a b s (fun k ↦ ‖a k‖ ^ 2 / b k)
        (fun k ↦ optQuadWeight (a k) (b k) (‖a k‖ ^ 2 / b k)) =
      Real.log 2 * ∑ k ∈ s, Real.logb 2 (1 + ‖a k‖ ^ 2 / b k) := by
  rw [log_two_mul_sum_logb_two]
  exact dualLogSumSurrogate_opt a b s hb

end DualLogSum

/-! ### Non-Degenerate Complex Witnesses and Strict Suboptimality -/

section Witnesses

/-- Concrete non-degenerate `Fin 2` witness for `Optimization.dualLogSumSurrogate` with complex
numerators `a = ![2 + 2 * I, 1 + 2 * I]` and positive denominators `b = ![1, 4]`, showing exact
attainment at the closed-form optimal auxiliary pair `(ρStar, ϖStar)` and strict improvement over
the zero pair `(0, 0)`. -/
theorem exists_dualLogSumSurrogate_fin2_witness :
    ∃ (a : Fin 2 → ℂ) (b : Fin 2 → ℝ) (ρStar ρSub : Fin 2 → ℝ) (ϖStar ϖSub : Fin 2 → ℂ),
      (∀ k : Fin 2, 0 < b k) ∧
      (∀ k : Fin 2, -1 < ρStar k) ∧
      (∀ k : Fin 2, -1 < ρSub k) ∧
      (∀ k : Fin 2, ρStar k = ‖a k‖ ^ 2 / b k) ∧
      (∀ k : Fin 2, ϖStar k = optQuadWeight (a k) (b k) (ρStar k)) ∧
      dualLogSumSurrogate a b Finset.univ ρStar ϖStar =
        ∑ k : Fin 2, Real.log (1 + ‖a k‖ ^ 2 / b k) ∧
      dualLogSumSurrogate a b Finset.univ ρSub ϖSub <
        dualLogSumSurrogate a b Finset.univ ρStar ϖStar := by
  let a : Fin 2 → ℂ := ![2 + 2 * Complex.I, 1 + 2 * Complex.I]
  let b : Fin 2 → ℝ := ![1, 4]
  let ρStar : Fin 2 → ℝ := fun k ↦ ‖a k‖ ^ 2 / b k
  let ϖStar : Fin 2 → ℂ := fun k ↦ optQuadWeight (a k) (b k) (ρStar k)
  let ρSub : Fin 2 → ℝ := ![0, 0]
  let ϖSub : Fin 2 → ℂ := ![0, 0]
  have hb : ∀ k : Fin 2, 0 < b k := fun k ↦ by fin_cases k <;> norm_num [b]
  have hρStar : ∀ k : Fin 2, -1 < ρStar k := fun k ↦ by
    have hnn : 0 ≤ ‖a k‖ ^ 2 / b k := div_nonneg (sq_nonneg _) (hb k).le
    linarith
  have hρSub : ∀ k : Fin 2, -1 < ρSub k := fun k ↦ by fin_cases k <;> norm_num [ρSub]
  have hopt := dualLogSumSurrogate_opt a b Finset.univ (fun k _ ↦ hb k)
  have hsub : dualLogSumSurrogate a b Finset.univ ρSub ϖSub = 0 := by
    rw [dualLogSumSurrogate_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    fin_cases k <;> simp [ρSub, ϖSub]
  have ha0 : ‖a 0‖ ^ 2 = 8 := by
    rw [← Complex.normSq_eq_norm_sq]
    norm_num [a, Complex.normSq_apply]
  have ha1 : ‖a 1‖ ^ 2 = 5 := by
    rw [← Complex.normSq_eq_norm_sq]
    norm_num [a, Complex.normSq_apply]
  have hpos : 0 < ∑ k : Fin 2, Real.log (1 + ‖a k‖ ^ 2 / b k) := by
    rw [Fin.sum_univ_two, ha0, ha1]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact add_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  refine ⟨a, b, ρStar, ρSub, ϖStar, ϖSub, hb, hρStar, hρSub, fun _ ↦ rfl, fun _ ↦ rfl,
    hopt, ?_⟩
  linarith

/-- Concrete strict suboptimality witness for `Optimization.complexQuadTransformTerm` with nonzero
complex numerator `a = 2 + 2 * I`, `b = 1`, `ρ = 8`, and suboptimal nonzero weight `ϖSub = 1`,
where `complexQuadTransformTerm a b ρ ϖSub = 3 < 8 =
complexQuadTransformTerm a b ρ (optQuadWeight a b ρ)`. -/
theorem exists_complexQuadTransformTerm_strict_subopt_witness :
    ∃ (a : ℂ) (b ρ : ℝ) (ϖSub : ℂ),
      0 < b ∧ -1 < ρ ∧ a ≠ 0 ∧ ϖSub ≠ optQuadWeight a b ρ ∧
      complexQuadTransformTerm a b ρ ϖSub <
        complexQuadTransformTerm a b ρ (optQuadWeight a b ρ) := by
  let a : ℂ := 2 + 2 * Complex.I
  have ha_ne : a ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [a] at hre
  have ha_sq : ‖a‖ ^ 2 = 8 := by
    rw [← Complex.normSq_eq_norm_sq]
    norm_num [a, Complex.normSq_apply]
  have hopt_val : complexQuadTransformTerm a 1 8 (optQuadWeight a 1 8) = 8 := by
    rw [complexQuadTransformTerm_optQuadWeight one_pos (by norm_num), ha_sq]
    norm_num
  have hare : a.re = 2 := by simp [a]
  have hsub_val : complexQuadTransformTerm a 1 8 1 = 3 := by
    rw [complexQuadTransformTerm_def, ha_sq, star_one, one_mul, norm_one, one_pow, hare]
    rw [show (1 + 8 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hne : (1 : ℂ) ≠ optQuadWeight a 1 8 := by
    intro heq
    rw [heq, hopt_val] at hsub_val
    norm_num at hsub_val
  exact ⟨a, 1, 8, 1, one_pos, by norm_num, ha_ne, hne, by linarith⟩

end Witnesses

end Optimization
