/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Huber Loss Differential Calculus, Bregman Bounds, and Semialgebraic KL Regularity

This module extends `VariationalAnalysis.huberLoss`
(`PaperLib.Optimization.VariationalAnalysis.InfimalConvolution`) and
`VariationalAnalysis.IsSemialgebraicEReal`
(`PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL`) with first- and second-order
differential calculus, convexity, Bregman lower bounds, and semialgebraic Kurdyka--Łojasiewicz
regularity:

1. **First-order $C^{1,1}$ calculus**: exact clamped derivative `VariationalAnalysis.huberDeriv`,
   everywhere differentiability `VariationalAnalysis.hasDerivAt_huberLoss` (including the knots
   $|x| = \gamma$), `VariationalAnalysis.contDiff_one_huberLoss`, monotonicity, Lipschitz derivative
   bounds ($\gamma^{-1}$), and convexity `VariationalAnalysis.convexOn_huberLoss`.
2. **Second-order piecewise smoothness and Huber Bregman bounds**: piecewise $C^\infty$ regularity
   off $\{-\gamma, \gamma\}$ (`VariationalAnalysis.contDiffAt_huberLoss_of_abs_ne`), radial bounds,
   `1`-Lipschitz property `VariationalAnalysis.lipschitzWith_huberLoss`, and the Huber Bregman
   lower bound `VariationalAnalysis.bregman_huberLoss_ge` on $|x| \le c < \gamma$.
3. **Semialgebraic extended-real calculus**: quantifier-free semialgebraicity of
   `VariationalAnalysis.huberLoss` (`VariationalAnalysis.isSemialgebraicEReal_huberLoss`), of the
   $\ell_{1/2}$ summand `u ↦ Real.sqrt |u|` (`VariationalAnalysis.isSemialgebraicEReal_sqrt_abs`),
   of polynomial pullbacks (`VariationalAnalysis.isSemialgebraicEReal_comp_mvPolynomial`), real
   scalar multiples (`VariationalAnalysis.isSemialgebraicEReal_const_mul`), and finite sums
   (`VariationalAnalysis.isSemialgebraicEReal_sum`).
4. **Non-vacuity and sharpness witnesses**: $C^1$ regularity of `huberLoss 1` and
   non-differentiability of `huberDeriv 1` at the knot `1`.

## Main declarations

* `VariationalAnalysis.huberDeriv`, `VariationalAnalysis.huberDeriv_def`
* `VariationalAnalysis.hasDerivAt_huberLoss`, `VariationalAnalysis.deriv_huberLoss`,
  `VariationalAnalysis.contDiff_one_huberLoss`, `VariationalAnalysis.convexOn_huberLoss`
* `VariationalAnalysis.abs_huberDeriv_le_one`, `VariationalAnalysis.abs_huberDeriv_sub_le`,
  `VariationalAnalysis.abs_mul_huberDeriv_sub_le`, `VariationalAnalysis.monotone_huberDeriv`
* `VariationalAnalysis.huberLoss_nonneg`, `VariationalAnalysis.huberLoss_le_half_sq_div`,
  `VariationalAnalysis.abs_huberLoss_sub_le`, `VariationalAnalysis.lipschitzWith_huberLoss`,
  `VariationalAnalysis.bregman_huberLoss_nonneg`, `VariationalAnalysis.bregman_huberLoss_ge`
* `VariationalAnalysis.hasDerivAt_huberDeriv_of_abs_lt`,
  `VariationalAnalysis.hasDerivAt_huberDeriv_of_lt_abs`,
  `VariationalAnalysis.contDiffAt_huberLoss_of_abs_ne`
* `VariationalAnalysis.isSemialgebraicEReal_huberLoss`,
  `VariationalAnalysis.isSemialgebraicEReal_sqrt_abs`,
  `VariationalAnalysis.isSemialgebraicEReal_comp_mvPolynomial`,
  `VariationalAnalysis.isSemialgebraicEReal_const_mul`,
  `VariationalAnalysis.isSemialgebraicEReal_sum`
* `VariationalAnalysis.exists_nontrivial_huberLoss_contDiff_one`,
  `VariationalAnalysis.not_differentiableAt_huberDeriv_one`

## References

* Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan Liu, *Robust sparse phase retrieval: statistical
  guarantee, optimality theory and convergent algorithm*, arXiv:2505.23273 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MvPolynomial Set
open scoped Topology

namespace VariationalAnalysis

section DerivCalculus

/-- Derivative of `VariationalAnalysis.huberLoss γ`: equal to `x / γ` for `|x| ≤ γ`, `1` for
`γ < x`, and `-1` for `x < -γ` (when `0 < γ`). -/
noncomputable def huberDeriv (γ x : ℝ) : ℝ :=
  if |x| ≤ γ then x / γ else if 0 ≤ x then 1 else -1

/-- Definitional unfolding of `VariationalAnalysis.huberDeriv`. -/
theorem huberDeriv_def (γ x : ℝ) :
    huberDeriv γ x = if |x| ≤ γ then x / γ else if 0 ≤ x then 1 else -1 := rfl

/-- Quadratic-regime formula for `huberDeriv` when `|x| ≤ γ`. -/
@[simp, grind =]
theorem huberDeriv_of_abs_le {γ x : ℝ} (h : |x| ≤ γ) : huberDeriv γ x = x / γ := by
  simp [huberDeriv, h]

/-- Upper linear-regime formula for `huberDeriv` when `γ < |x|` and `0 ≤ x`. -/
theorem huberDeriv_of_lt_abs_of_nonneg {γ x : ℝ} (h : γ < |x|) (hx : 0 ≤ x) :
    huberDeriv γ x = 1 := by
  simp [huberDeriv, not_le.2 h, hx]

/-- Lower linear-regime formula for `huberDeriv` when `γ < |x|` and `x < 0`. -/
theorem huberDeriv_of_lt_abs_of_neg {γ x : ℝ} (h : γ < |x|) (hx : x < 0) :
    huberDeriv γ x = -1 := by
  simp [huberDeriv, not_le.2 h, not_le.2 hx]

/-- Oddness of `huberDeriv`: `huberDeriv γ (-x) = -huberDeriv γ x` away from `(γ < 0, x = 0)`. -/
theorem huberDeriv_neg_of_ne {γ x : ℝ} (hx : x ≠ 0 ∨ 0 ≤ γ) :
    huberDeriv γ (-x) = -huberDeriv γ x := by
  by_cases h : |x| ≤ γ
  · rw [huberDeriv_of_abs_le (by simpa [abs_neg] using h), huberDeriv_of_abs_le h, neg_div]
  · have hlt : γ < |x| := lt_of_not_ge h
    by_cases hx0 : x = 0
    · subst hx0
      rcases hx with hne | hγ
      · exact absurd rfl hne
      · exact absurd (by simpa using hγ) h
    · rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
      · rw [huberDeriv_of_lt_abs_of_nonneg (by simpa [abs_neg] using hlt) (neg_pos.2 hxneg).le,
          huberDeriv_of_lt_abs_of_neg hlt hxneg, neg_neg]
      · rw [huberDeriv_of_lt_abs_of_neg (by simpa [abs_neg] using hlt) (neg_lt_zero.2 hxpos),
          huberDeriv_of_lt_abs_of_nonneg hlt hxpos.le]

/-- Oddness of `huberDeriv γ` for `0 ≤ γ`. -/
theorem huberDeriv_neg {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) :
    huberDeriv γ (-x) = -huberDeriv γ x :=
  huberDeriv_neg_of_ne (Or.inr hγ)

/-- Evaluation of `huberDeriv` at `0` for `0 ≤ γ`. -/
theorem huberDeriv_zero {γ : ℝ} (hγ : 0 ≤ γ) : huberDeriv γ 0 = 0 := by
  rw [huberDeriv_of_abs_le (by simpa using hγ), zero_div]

/-- Uniform bound `|huberDeriv γ x| ≤ 1` for `0 ≤ γ`. -/
theorem abs_huberDeriv_le_one {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : |huberDeriv γ x| ≤ 1 := by
  by_cases h : |x| ≤ γ
  · rw [huberDeriv_of_abs_le h]
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · simp
    · rw [abs_div, abs_of_pos hγ_pos, div_le_one hγ_pos]
      exact h
  · rcases le_or_gt 0 x with hx | hx
    · rw [huberDeriv_of_lt_abs_of_nonneg (lt_of_not_ge h) hx]; simp
    · rw [huberDeriv_of_lt_abs_of_neg (lt_of_not_ge h) hx]; simp

/-- Clamped form of `huberDeriv` for `0 < γ`: `huberDeriv γ x = max (-1) (min 1 (x / γ))`. -/
theorem huberDeriv_eq_max_min {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    huberDeriv γ x = max (-1) (min 1 (x / γ)) := by
  by_cases h : |x| ≤ γ
  · rw [huberDeriv_of_abs_le h]
    have hbd : -1 ≤ x / γ ∧ x / γ ≤ 1 := by
      rw [← abs_le, abs_div, abs_of_pos hγ, div_le_one hγ]
      exact h
    rw [min_eq_right hbd.2, max_eq_right hbd.1]
  · have hlt : γ < |x| := lt_of_not_ge h
    rcases le_or_gt 0 x with hx | hx
    · rw [huberDeriv_of_lt_abs_of_nonneg hlt hx]
      have hxγ : γ < x := by rwa [abs_of_nonneg hx] at hlt
      have h1 : 1 ≤ x / γ := (le_div_iff₀ hγ).2 (by linarith)
      rw [min_eq_left h1, max_eq_right (by norm_num)]
    · rw [huberDeriv_of_lt_abs_of_neg hlt hx]
      have hxγ : x < -γ := by
        rw [abs_of_neg hx] at hlt; linarith
      have h1 : x / γ ≤ -1 := (div_le_iff₀ hγ).2 (by linarith)
      rw [min_eq_right (by linarith), max_eq_left h1]

/-- Continuity of `huberDeriv γ` for `0 < γ`. -/
theorem continuous_huberDeriv {γ : ℝ} (hγ : 0 < γ) : Continuous (huberDeriv γ) := by
  rw [show huberDeriv γ = fun x ↦ max (-1) (min 1 (x / γ)) from
    funext (huberDeriv_eq_max_min hγ)]
  fun_prop

/-- Monotonicity of `huberDeriv γ` for `0 < γ`. -/
theorem monotone_huberDeriv {γ : ℝ} (hγ : 0 < γ) : Monotone (huberDeriv γ) := by
  intro x y hxy
  rw [huberDeriv_eq_max_min hγ, huberDeriv_eq_max_min hγ]
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right hxy hγ.le))

/-- Lipschitz bound on `huberDeriv γ` for `0 < γ`:
`|huberDeriv γ x - huberDeriv γ y| ≤ γ⁻¹ * |x - y|`. -/
theorem abs_huberDeriv_sub_le {γ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    |huberDeriv γ x - huberDeriv γ y| ≤ γ⁻¹ * |x - y| := by
  rw [huberDeriv_eq_max_min hγ, huberDeriv_eq_max_min hγ]
  have h1 : |max (-1 : ℝ) (min 1 (x / γ)) - max (-1 : ℝ) (min 1 (y / γ))| ≤
      |min (1 : ℝ) (x / γ) - min (1 : ℝ) (y / γ)| := by
    simpa using abs_max_sub_max_le_max (-1 : ℝ) (min 1 (x / γ)) (-1 : ℝ) (min 1 (y / γ))
  have h2 : |min (1 : ℝ) (x / γ) - min (1 : ℝ) (y / γ)| ≤ |x / γ - y / γ| := by
    simpa using abs_min_sub_min_le_max (1 : ℝ) (x / γ) (1 : ℝ) (y / γ)
  have h3 : |x / γ - y / γ| = γ⁻¹ * |x - y| := by
    rw [← sub_div, abs_div, abs_of_pos hγ, div_eq_inv_mul]
  exact (h1.trans h2).trans_eq h3

/-- Scaled Lipschitz bound on `γ * huberDeriv γ` for `0 ≤ γ`:
`|γ * huberDeriv γ x - γ * huberDeriv γ y| ≤ |x - y|`. -/
theorem abs_mul_huberDeriv_sub_le {γ : ℝ} (hγ : 0 ≤ γ) (x y : ℝ) :
    |γ * huberDeriv γ x - γ * huberDeriv γ y| ≤ |x - y| := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp [abs_nonneg]
  · calc |γ * huberDeriv γ x - γ * huberDeriv γ y|
        = γ * |huberDeriv γ x - huberDeriv γ y| := by rw [← mul_sub, abs_mul, abs_of_pos hγ_pos]
      _ ≤ γ * (γ⁻¹ * |x - y|) := mul_le_mul_of_nonneg_left (abs_huberDeriv_sub_le hγ_pos x y) hγ
      _ = |x - y| := by field_simp [hγ_pos.ne']

private lemma hasDerivAt_huberLoss_pos_knot {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (huberLoss γ) 1 γ := by
  have hd_quad : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * γ)) 1 γ := by
    refine ((hasDerivAt_pow 2 γ).div_const (2 * γ)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hγ.ne']
  have hd_left : HasDerivWithinAt (huberLoss γ) 1 (Set.Iic γ) γ := by
    refine hd_quad.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_Iic.2 le_rfl)
    filter_upwards [Ioc_mem_nhdsLE (by linarith : -γ < γ)] with t ht
    exact huberLoss_of_abs_le (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ t - γ / 2) 1 γ := by
    simpa using (hasDerivAt_id γ).sub_const (γ / 2)
  have hd_right : HasDerivWithinAt (huberLoss γ) 1 (Set.Ici γ) γ := by
    refine hd_lin.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.2 le_rfl)
    filter_upwards [self_mem_nhdsWithin] with t (ht : γ ≤ t)
    rcases eq_or_lt_of_le ht with rfl | hgt
    · rw [huberLoss_of_abs_le (by simp [abs_of_pos hγ])]
      field_simp [hγ.ne']
      ring
    · have htpos : 0 < t := hγ.trans hgt
      rw [huberLoss_of_lt_abs (by rwa [abs_of_pos htpos]), abs_of_pos htpos]
  simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hd_left.union hd_right

/-- **Exact everywhere differentiability of `VariationalAnalysis.huberLoss`** for `0 < γ`,
including at the transition knots `±γ`. -/
theorem hasDerivAt_huberLoss {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    HasDerivAt (huberLoss γ) (huberDeriv γ x) x := by
  by_cases hlt : |x| < γ
  · have hnhds : huberLoss γ =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ 2 / (2 * γ) :=
      Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt)
        fun t (ht : |t| < γ) ↦ huberLoss_of_abs_le ht.le
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * γ)) (x / γ) x := by
      refine ((hasDerivAt_pow 2 x).div_const (2 * γ)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hγ.ne']
    rw [huberDeriv_of_abs_le hlt.le]
    exact hd.congr_of_eventuallyEq hnhds
  · by_cases hgt : γ < |x|
    · rcases lt_or_gt_of_ne (fun hx0 : x = 0 ↦ by rw [hx0, abs_zero] at hgt; linarith) with
          hxneg | hxpos
      · have hneg_lt : x < -γ := by
          rw [abs_of_neg hxneg] at hgt; linarith
        have hnhds : huberLoss γ =ᶠ[𝓝 x] fun t : ℝ ↦ -t - γ / 2 :=
          Filter.mem_of_superset (Iio_mem_nhds hneg_lt) fun t (ht : t < -γ) ↦ by
            have htneg : t < 0 := ht.trans (neg_lt_zero.2 hγ)
            change huberLoss γ t = -t - γ / 2
            rw [huberLoss_of_lt_abs (by rw [abs_of_neg htneg]; linarith), abs_of_neg htneg]
        have hd : HasDerivAt (fun t : ℝ ↦ -t - γ / 2) (-1) x := by
          simpa using (hasDerivAt_id x).neg.sub_const (γ / 2)
        rw [huberDeriv_of_lt_abs_of_neg hgt hxneg]
        exact hd.congr_of_eventuallyEq hnhds
      · have hpos_lt : γ < x := by rwa [abs_of_pos hxpos] at hgt
        have hnhds : huberLoss γ =ᶠ[𝓝 x] fun t : ℝ ↦ t - γ / 2 :=
          Filter.mem_of_superset (Ioi_mem_nhds hpos_lt) fun t (ht : γ < t) ↦ by
            have htpos : 0 < t := hγ.trans ht
            change huberLoss γ t = t - γ / 2
            rw [huberLoss_of_lt_abs (by rw [abs_of_pos htpos]; exact ht), abs_of_pos htpos]
        have hd : HasDerivAt (fun t : ℝ ↦ t - γ / 2) 1 x := by
          simpa using (hasDerivAt_id x).sub_const (γ / 2)
        rw [huberDeriv_of_lt_abs_of_nonneg hgt hxpos.le]
        exact hd.congr_of_eventuallyEq hnhds
    · have habs : |x| = γ := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
      · rw [huberDeriv_of_abs_le (by simp [abs_of_pos hγ]), div_self hγ.ne']
        exact hasDerivAt_huberLoss_pos_knot hγ
      · rw [huberDeriv_of_abs_le (by simp [abs_of_pos hγ]), neg_div, div_self hγ.ne']
        have hcomp := (hasDerivAt_huberLoss_pos_knot hγ).comp_of_eq (-γ)
          (hasDerivAt_neg (-γ)) (neg_neg γ).symm
        have hfn : huberLoss γ ∘ Neg.neg = huberLoss γ := funext (huberLoss_neg γ)
        rw [hfn, one_mul] at hcomp
        exact hcomp

/-- Exact `deriv (huberLoss γ)` formula for `0 < γ`. -/
@[simp]
theorem deriv_huberLoss {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    deriv (huberLoss γ) x = huberDeriv γ x :=
  (hasDerivAt_huberLoss hγ x).deriv

/-- `VariationalAnalysis.huberLoss γ` is $C^1$ on `ℝ` for every `0 < γ`. -/
theorem contDiff_one_huberLoss {γ : ℝ} (hγ : 0 < γ) : ContDiff ℝ 1 (huberLoss γ) := by
  refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_huberLoss hγ x).differentiableAt, ?_⟩
  rw [show deriv (huberLoss γ) = huberDeriv γ from funext (deriv_huberLoss hγ)]
  exact continuous_huberDeriv hγ

/-- Global convexity of `VariationalAnalysis.huberLoss γ` for `0 < γ`. -/
theorem convexOn_huberLoss {γ : ℝ} (hγ : 0 < γ) : ConvexOn ℝ Set.univ (huberLoss γ) :=
  Monotone.convexOn_univ_of_deriv (fun x ↦ (hasDerivAt_huberLoss hγ x).differentiableAt) <| by
    rw [show deriv (huberLoss γ) = huberDeriv γ from funext (deriv_huberLoss hγ)]
    exact monotone_huberDeriv hγ

end DerivCalculus

section InequalitiesAndSecondOrder

/-- Nonnegativity of `huberLoss γ x` for `0 ≤ γ`. -/
theorem huberLoss_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : 0 ≤ huberLoss γ x := by
  by_cases h : |x| ≤ γ
  · rw [huberLoss_of_abs_le h]
    positivity
  · have hlt : γ < |x| := lt_of_not_ge h
    rw [huberLoss_of_lt_abs hlt]
    linarith [hγ]

/-- Value of `huberLoss γ` at `0` for `0 ≤ γ`. -/
theorem huberLoss_zero {γ : ℝ} (hγ : 0 ≤ γ) : huberLoss γ 0 = 0 := by
  rw [huberLoss_of_abs_le (by simpa using hγ), sq, zero_mul, zero_div]

/-- Global quadratic upper bound `huberLoss γ x ≤ x ^ 2 / (2 * γ)` for `0 < γ`. -/
theorem huberLoss_le_half_sq_div {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    huberLoss γ x ≤ x ^ 2 / (2 * γ) := by
  by_cases h : |x| ≤ γ
  · rw [huberLoss_of_abs_le h]
  · have hlt : γ < |x| := lt_of_not_ge h
    rw [huberLoss_of_lt_abs hlt]
    have hdiff : x ^ 2 / (2 * γ) - (|x| - γ / 2) = (|x| - γ) ^ 2 / (2 * γ) := by
      rw [← sq_abs x]; field_simp [hγ.ne']; ring
    linarith [div_nonneg (sq_nonneg (|x| - γ)) (by positivity : (0 : ℝ) ≤ 2 * γ)]

/-- Scaled quadratic upper bound `γ * huberLoss γ x ≤ x ^ 2 / 2` for `0 ≤ γ`. -/
theorem mul_huberLoss_le_sq_div_two {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) :
    γ * huberLoss γ x ≤ x ^ 2 / 2 := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [zero_mul]; exact div_nonneg (sq_nonneg x) zero_le_two
  · calc γ * huberLoss γ x ≤ γ * (x ^ 2 / (2 * γ)) :=
          mul_le_mul_of_nonneg_left (huberLoss_le_half_sq_div hγ_pos x) hγ
      _ = x ^ 2 / 2 := by field_simp [hγ_pos.ne']

/-- Global `1`-Lipschitz property of `huberLoss γ` for `0 < γ`. -/
theorem lipschitzWith_huberLoss {γ : ℝ} (hγ : 0 < γ) : LipschitzWith 1 (huberLoss γ) :=
  lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hasDerivAt_huberLoss hγ z).differentiableAt) fun z ↦ by
    rw [deriv_huberLoss hγ z, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    exact abs_huberDeriv_le_one hγ.le z

/-- Global `1`-Lipschitz inequality `|huberLoss γ x - huberLoss γ y| ≤ |x - y|` for `0 < γ`. -/
theorem abs_huberLoss_sub_le {γ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    |huberLoss γ x - huberLoss γ y| ≤ |x - y| := by
  simpa [Real.dist_eq] using (lipschitzWith_huberLoss hγ).dist_le_mul x y

/-- Nonnegativity of the Huber Bregman divergence for `0 < γ`:
`huberDeriv γ x * (y - x) ≤ huberLoss γ y - huberLoss γ x`. -/
theorem bregman_huberLoss_nonneg {γ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    0 ≤ huberLoss γ y - huberLoss γ x - huberDeriv γ x * (y - x) := by
  by_cases hx : |x| ≤ γ
  · rw [huberLoss_of_abs_le hx, huberDeriv_of_abs_le hx]
    by_cases hy : |y| ≤ γ
    · rw [huberLoss_of_abs_le hy]
      have hid : y ^ 2 / (2 * γ) - x ^ 2 / (2 * γ) - x / γ * (y - x) =
          (y - x) ^ 2 / (2 * γ) := by
        field_simp [hγ.ne']; ring
      rw [hid]
      positivity
    · have hy_gt : γ < |y| := lt_of_not_ge hy
      rw [huberLoss_of_lt_abs hy_gt]
      have hx_le := abs_le.1 hx
      rcases lt_or_gt_of_ne (fun hy0 : y = 0 ↦ by rw [hy0, abs_zero] at hy_gt; linarith) with
          hyneg | hypos
      · have hyγ : y < -γ := by rw [abs_of_neg hyneg] at hy_gt; linarith
        rw [abs_of_neg hyneg]
        have hid : -y - γ / 2 - x ^ 2 / (2 * γ) - x / γ * (y - x) =
            ((γ + x) * ((x - y) + (-γ - y))) / (2 * γ) := by
          field_simp [hγ.ne']; ring
        rw [hid]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      · have hyγ : γ < y := by rwa [abs_of_pos hypos] at hy_gt
        rw [abs_of_pos hypos]
        have hid : y - γ / 2 - x ^ 2 / (2 * γ) - x / γ * (y - x) =
            ((γ - x) * ((y - x) + (y - γ))) / (2 * γ) := by
          field_simp [hγ.ne']; ring
        rw [hid]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · have hx_gt : γ < |x| := lt_of_not_ge hx
    rcases lt_or_gt_of_ne (fun hx0 : x = 0 ↦ by rw [hx0, abs_zero] at hx_gt; linarith) with
        hxneg | hxpos
    · rw [huberLoss_of_lt_abs hx_gt, abs_of_neg hxneg,
        huberDeriv_of_lt_abs_of_neg hx_gt hxneg]
      have hge : -y - γ / 2 ≤ huberLoss γ y := by
        calc -y - γ / 2 ≤ |y| - γ / 2 := sub_le_sub_right (neg_le_abs y) _
          _ ≤ huberLoss γ y := by
            by_cases hy : |y| ≤ γ
            · rw [huberLoss_of_abs_le hy]
              have hdiff : y ^ 2 / (2 * γ) - (|y| - γ / 2) = (|y| - γ) ^ 2 / (2 * γ) := by
                rw [← sq_abs y]; field_simp [hγ.ne']; ring
              linarith [div_nonneg (sq_nonneg (|y| - γ)) (by positivity : (0 : ℝ) ≤ 2 * γ)]
            · rw [huberLoss_of_lt_abs (lt_of_not_ge hy)]
      linarith
    · rw [huberLoss_of_lt_abs hx_gt, abs_of_pos hxpos,
        huberDeriv_of_lt_abs_of_nonneg hx_gt hxpos.le]
      have hge : y - γ / 2 ≤ huberLoss γ y := by
        by_cases hy : |y| ≤ γ
        · rw [huberLoss_of_abs_le hy]
          have hdiff : y ^ 2 / (2 * γ) - (y - γ / 2) = (y - γ) ^ 2 / (2 * γ) := by
            field_simp [hγ.ne']; ring
          linarith [div_nonneg (sq_nonneg (y - γ)) (by positivity : (0 : ℝ) ≤ 2 * γ)]
        · rw [huberLoss_of_lt_abs (lt_of_not_ge hy)]
          linarith [le_abs_self y]
      linarith

/-- **Huber Bregman lower bound** on the interior quadratic regime `|x| ≤ c < γ`:
for every `y : ℝ`, the Bregman divergence `huberLoss γ y - huberLoss γ x - huberDeriv γ x * (y - x)`
is at least `min ((y - x) ^ 2 / (2 * γ)) (((γ - c) / (2 * γ)) * |y - x|)`. -/
theorem bregman_huberLoss_ge {γ c x : ℝ} (hγ : 0 < γ) (hc : c < γ) (hx : |x| ≤ c) (y : ℝ) :
    min ((y - x) ^ 2 / (2 * γ)) (((γ - c) / (2 * γ)) * |y - x|) ≤
      huberLoss γ y - huberLoss γ x - huberDeriv γ x * (y - x) := by
  have hxγ : |x| ≤ γ := hx.trans hc.le
  have hx_bounds := abs_le.1 hx
  rw [huberLoss_of_abs_le hxγ, huberDeriv_of_abs_le hxγ]
  by_cases hy : |y| ≤ γ
  · rw [huberLoss_of_abs_le hy]
    have hid : y ^ 2 / (2 * γ) - x ^ 2 / (2 * γ) - x / γ * (y - x) =
        (y - x) ^ 2 / (2 * γ) := by
      field_simp [hγ.ne']; ring
    rw [hid]
    exact min_le_left _ _
  · have hy_gt : γ < |y| := lt_of_not_ge hy
    rw [huberLoss_of_lt_abs hy_gt]
    refine (min_le_right _ _).trans ?_
    rcases lt_or_gt_of_ne (fun hy0 : y = 0 ↦ by rw [hy0, abs_zero] at hy_gt; linarith) with
        hyneg | hypos
    · have hyγ : y < -γ := by rw [abs_of_neg hyneg] at hy_gt; linarith
      rw [abs_of_neg hyneg, abs_of_neg (by linarith : y - x < 0)]
      have hid : -y - γ / 2 - x ^ 2 / (2 * γ) - x / γ * (y - x) =
          ((γ + x) * ((x - y) + (-γ - y))) / (2 * γ) := by
        field_simp [hγ.ne']; ring
      rw [hid]
      have hsub : (γ - c) * -(y - x) ≤ (γ + x) * ((x - y) + (-γ - y)) := by
        nlinarith [hx_bounds.1, hx_bounds.2, hyγ, hc]
      calc (γ - c) / (2 * γ) * -(y - x) = ((γ - c) * -(y - x)) / (2 * γ) := by ring
        _ ≤ ((γ + x) * ((x - y) + (-γ - y))) / (2 * γ) :=
            div_le_div_of_nonneg_right hsub (by positivity)
    · have hyγ : γ < y := by rwa [abs_of_pos hypos] at hy_gt
      rw [abs_of_pos hypos, abs_of_pos (by linarith : 0 < y - x)]
      have hid : y - γ / 2 - x ^ 2 / (2 * γ) - x / γ * (y - x) =
          ((γ - x) * ((y - x) + (y - γ))) / (2 * γ) := by
        field_simp [hγ.ne']; ring
      rw [hid]
      have hsub : (γ - c) * (y - x) ≤ (γ - x) * ((y - x) + (y - γ)) := by
        nlinarith [hx_bounds.1, hx_bounds.2, hyγ, hc]
      calc (γ - c) / (2 * γ) * (y - x) = ((γ - c) * (y - x)) / (2 * γ) := by ring
        _ ≤ ((γ - x) * ((y - x) + (y - γ))) / (2 * γ) :=
            div_le_div_of_nonneg_right hsub (by positivity)

/-- Second derivative of `huberLoss γ` in the interior quadratic region `|x| < γ`:
`huberDeriv γ` has derivative `γ⁻¹` at `x`. -/
theorem hasDerivAt_huberDeriv_of_abs_lt {γ x : ℝ} (hx : |x| < γ) :
    HasDerivAt (huberDeriv γ) γ⁻¹ x := by
  have hnhds : huberDeriv γ =ᶠ[𝓝 x] fun t : ℝ ↦ t / γ :=
    Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds hx)
      fun t (ht : |t| < γ) ↦ huberDeriv_of_abs_le ht.le
  exact (((hasDerivAt_id x).div_const γ).congr_deriv (one_div γ)).congr_of_eventuallyEq hnhds

/-- Second derivative of `huberLoss γ` in the linear region `γ < |x|`:
`huberDeriv γ` has derivative `0` at `x`. -/
theorem hasDerivAt_huberDeriv_of_lt_abs {γ x : ℝ} (hγ : 0 ≤ γ) (hx : γ < |x|) :
    HasDerivAt (huberDeriv γ) 0 x := by
  rcases lt_or_gt_of_ne (fun hx0 : x = 0 ↦ by rw [hx0, abs_zero] at hx; linarith) with
      hxneg | hxpos
  · have hlt : x < -γ := by rw [abs_of_neg hxneg] at hx; linarith
    have hnhds : huberDeriv γ =ᶠ[𝓝 x] fun _ : ℝ ↦ (-1 : ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds hlt) fun t (ht : t < -γ) ↦ by
        have htneg : t < 0 := ht.trans_le (neg_nonpos.2 hγ)
        exact huberDeriv_of_lt_abs_of_neg (by rw [abs_of_neg htneg]; linarith) htneg
    exact (hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq hnhds
  · have hgt : γ < x := by rwa [abs_of_pos hxpos] at hx
    have hnhds : huberDeriv γ =ᶠ[𝓝 x] fun _ : ℝ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (Ioi_mem_nhds hgt) fun t (ht : γ < t) ↦
        huberDeriv_of_lt_abs_of_nonneg (by rw [abs_of_pos (hγ.trans_lt ht)]; exact ht)
          (hγ.trans_lt ht).le
    exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hnhds

/-- Away from the transition points `{±γ}`, `huberLoss γ` is $C^\infty$ of every order `n`. -/
theorem contDiffAt_huberLoss_of_abs_ne {γ x : ℝ} (hγ : 0 < γ) (hx : |x| ≠ γ)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (huberLoss γ) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hnhds : huberLoss γ =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ 2 / (2 * γ) :=
      Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt)
        fun t (ht : |t| < γ) ↦ huberLoss_of_abs_le ht.le
    exact ((contDiff_id.pow 2).div_const (2 * γ)).contDiffAt.congr_of_eventuallyEq hnhds
  · rcases lt_or_gt_of_ne (fun hx0 : x = 0 ↦ by rw [hx0, abs_zero] at hgt; linarith) with
        hxneg | hxpos
    · have hlt : x < -γ := by rw [abs_of_neg hxneg] at hgt; linarith
      have hnhds : huberLoss γ =ᶠ[𝓝 x] fun t : ℝ ↦ -t - γ / 2 :=
        Filter.mem_of_superset (Iio_mem_nhds hlt) fun t (ht : t < -γ) ↦ by
          have htneg : t < 0 := ht.trans (neg_lt_zero.2 hγ)
          change huberLoss γ t = -t - γ / 2
          rw [huberLoss_of_lt_abs (by rw [abs_of_neg htneg]; linarith), abs_of_neg htneg]
      exact (contDiff_id.neg.sub contDiff_const).contDiffAt.congr_of_eventuallyEq hnhds
    · have hlt : γ < x := by rwa [abs_of_pos hxpos] at hgt
      have hnhds : huberLoss γ =ᶠ[𝓝 x] fun t : ℝ ↦ t - γ / 2 :=
        Filter.mem_of_superset (Ioi_mem_nhds hlt) fun t (ht : γ < t) ↦ by
          have htpos : 0 < t := hγ.trans ht
          change huberLoss γ t = t - γ / 2
          rw [huberLoss_of_lt_abs (by rw [abs_of_pos htpos]; exact ht), abs_of_pos htpos]
      exact (contDiff_id.sub contDiff_const).contDiffAt.congr_of_eventuallyEq hnhds

end InequalitiesAndSecondOrder

section SemialgebraicCalculus

/-- The scalar Huber loss `(fun x : Fin 1 → ℝ ↦ (huberLoss γ (x 0) : EReal))` is
semialgebraic for every `γ : ℝ`. -/
theorem isSemialgebraicEReal_huberLoss (γ : ℝ) :
    IsSemialgebraicEReal (fun x : Fin 1 → ℝ ↦ (huberLoss γ (x 0) : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  let x₀ : MvPolynomial (Fin 2) ℝ := X 0
  let y : MvPolynomial (Fin 2) ℝ := X 1
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · convert
      ((TauCeti.isSemialgebraic_eval_le 0 x₀).inter
          (TauCeti.isSemialgebraic_eval_eq y (x₀ - C (γ / 2)))).union
        ((TauCeti.isSemialgebraic_eval_lt x₀ 0).inter
          (TauCeti.isSemialgebraic_eval_eq y (-x₀ - C (γ / 2)))) using 1
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, map_zero, map_sub, map_neg, eval_C, eval_X,
      x₀, y]
    have hlt : γ < |z 0| := hγ.trans_le (abs_nonneg _)
    have hinit : Fin.init z 0 = z 0 := rfl
    have hlast : z (Fin.last 1) = z 1 := rfl
    rw [hinit, hlast, huberLoss_of_lt_abs hlt, EReal.coe_eq_coe_iff]
    by_cases hz : 0 ≤ z 0
    · simp [hz, abs_of_nonneg hz, eq_comm]
    · simp [hz, not_le.1 hz, abs_of_neg (not_le.1 hz), eq_comm]
  · convert
      ((TauCeti.isSemialgebraic_eval_le 0 x₀).inter (TauCeti.isSemialgebraic_eval_eq y x₀)).union
        ((TauCeti.isSemialgebraic_eval_lt x₀ 0).inter (TauCeti.isSemialgebraic_eval_eq y (-x₀)))
      using 1
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, map_zero, map_neg, eval_X, x₀, y]
    have hinit : Fin.init z 0 = z 0 := rfl
    have hlast : z (Fin.last 1) = z 1 := rfl
    rw [hinit, hlast, EReal.coe_eq_coe_iff]
    have hub0 : huberLoss 0 (z 0) = |z 0| := by
      by_cases hz : |z 0| ≤ 0
      · have hz0 : z 0 = 0 := abs_nonpos_iff.1 hz
        rw [huberLoss_def]
        simp [hz0]
      · rw [huberLoss_of_lt_abs (lt_of_not_ge hz), zero_div, sub_zero]
    rw [hub0]
    by_cases hz : 0 ≤ z 0
    · simp [hz, abs_of_nonneg hz, eq_comm]
    · simp [hz, not_le.1 hz, abs_of_neg (not_le.1 hz), eq_comm]
  · convert
      ((((TauCeti.isSemialgebraic_eval_le (-C γ) x₀).inter
          (TauCeti.isSemialgebraic_eval_le x₀ (C γ))).inter
        (TauCeti.isSemialgebraic_eval_eq (C (2 * γ) * y) (x₀ ^ 2))).union
        ((TauCeti.isSemialgebraic_eval_lt (C γ) x₀).inter
          (TauCeti.isSemialgebraic_eval_eq y (x₀ - C (γ / 2))))).union
        ((TauCeti.isSemialgebraic_eval_lt x₀ (-C γ)).inter
          (TauCeti.isSemialgebraic_eval_eq y (-x₀ - C (γ / 2)))) using 1
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, map_neg, map_mul, map_pow, map_sub,
      eval_C, eval_X, x₀, y]
    have hinit : Fin.init z 0 = z 0 := rfl
    have hlast : z (Fin.last 1) = z 1 := rfl
    rw [hinit, hlast, EReal.coe_eq_coe_iff]
    have h2γ : (2 * γ) ≠ 0 := by positivity
    by_cases hle : |z 0| ≤ γ
    · rw [huberLoss_of_abs_le hle]
      obtain ⟨hl, hr⟩ := abs_le.1 hle
      have hfalse1 : ¬ γ < z 0 := not_lt.2 hr
      have hfalse2 : ¬ z 0 < -γ := not_lt.2 hl
      simp only [hl, hr, true_and, hfalse1, hfalse2, false_and, or_false]
      constructor
      · intro h
        rw [← h]
        field_simp [h2γ]
      · intro h
        calc z 0 ^ 2 / (2 * γ) = (2 * γ * z 1) / (2 * γ) := by rw [← h]
          _ = z 1 := by field_simp [h2γ]
    · have hlt : γ < |z 0| := lt_of_not_ge hle
      rw [huberLoss_of_lt_abs hlt]
      rcases lt_or_gt_of_ne (fun h0 : z 0 = 0 ↦ by rw [h0, abs_zero] at hlt; linarith) with
          hneg | hpos
      · have hzlt : z 0 < -γ := by rw [abs_of_neg hneg] at hlt; linarith
        have hfalse1 : ¬ -γ ≤ z 0 := not_le.2 hzlt
        have hfalse2 : ¬ γ < z 0 := by linarith
        rw [abs_of_neg hneg]
        simp [hfalse1, hfalse2, hzlt, eq_comm]
      · have hzgt : γ < z 0 := by rwa [abs_of_pos hpos] at hlt
        have hfalse1 : ¬ z 0 ≤ γ := not_le.2 hzgt
        have hfalse2 : ¬ z 0 < -γ := by linarith
        rw [abs_of_pos hpos]
        simp [hfalse1, hfalse2, hzgt, eq_comm]

/-- The scalar half-norm summand `(fun x : Fin 1 → ℝ ↦ (Real.sqrt |x 0| : EReal))` is
semialgebraic. -/
theorem isSemialgebraicEReal_sqrt_abs :
    IsSemialgebraicEReal (fun x : Fin 1 → ℝ ↦ (Real.sqrt |x 0| : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  let x₀ : MvPolynomial (Fin 2) ℝ := X 0
  let y : MvPolynomial (Fin 2) ℝ := X 1
  convert
    (TauCeti.isSemialgebraic_eval_le 0 y).inter
      (((TauCeti.isSemialgebraic_eval_le 0 x₀).inter
          (TauCeti.isSemialgebraic_eval_eq (y ^ 2) x₀)).union
        ((TauCeti.isSemialgebraic_eval_lt x₀ 0).inter
          (TauCeti.isSemialgebraic_eval_eq (y ^ 2) (-x₀)))) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, map_zero, map_pow, map_neg, eval_X, x₀, y]
  have hinit : Fin.init z 0 = z 0 := rfl
  have hlast : z (Fin.last 1) = z 1 := rfl
  rw [hinit, hlast, EReal.coe_eq_coe_iff]
  constructor
  · intro h
    have hy0 : 0 ≤ z 1 := h ▸ Real.sqrt_nonneg _
    have hsq : z 1 ^ 2 = |z 0| := by rw [← h, Real.sq_sqrt (abs_nonneg _)]
    refine ⟨hy0, ?_⟩
    by_cases hx : 0 ≤ z 0
    · left; refine ⟨hx, by rwa [abs_of_nonneg hx] at hsq⟩
    · right; have hneg := not_le.1 hx
      refine ⟨hneg, by rwa [abs_of_neg hneg] at hsq⟩
  · rintro ⟨hy0, ⟨hx, hsq⟩ | ⟨hx, hsq⟩⟩
    · rw [abs_of_nonneg hx, ← hsq, Real.sqrt_sq hy0]
    · rw [abs_of_neg hx, ← hsq, Real.sqrt_sq hy0]

/-- Pullback of an `IsSemialgebraicEReal` function along a finite family of multivariate
polynomials is `IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_comp_mvPolynomial {m n : ℕ} {φ : (Fin m → ℝ) → EReal}
    (hφ : IsSemialgebraicEReal φ) (p : Fin m → MvPolynomial (Fin n) ℝ) :
    IsSemialgebraicEReal (fun x : Fin n → ℝ ↦ φ fun i ↦ MvPolynomial.eval x (p i)) := by
  refine ⟨fun x ↦ hφ.1 _, ?_⟩
  let q : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
    Fin.lastCases (X (Fin.last n)) fun i ↦ MvPolynomial.rename Fin.castSucc (p i)
  convert hφ.2.preimage_eval q using 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq]
  have hinit : Fin.init (fun k ↦ MvPolynomial.eval z (q k)) =
      fun i ↦ MvPolynomial.eval (Fin.init z) (p i) := by
    ext i
    simp only [Fin.init, q, Fin.lastCases_castSucc, eval_rename]
    rfl
  have hlast : MvPolynomial.eval z (q (Fin.last m)) = z (Fin.last n) := by simp [q]
  rw [hinit, hlast]

/-- Constant real scalar multiples preserve `IsSemialgebraicEReal` on real-valued functions. -/
theorem isSemialgebraicEReal_const_mul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : IsSemialgebraicEReal (fun x ↦ (f x : EReal))) :
    IsSemialgebraicEReal (fun x ↦ (c * f x : EReal)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using isSemialgebraicEReal_const (n := n) 0
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  let q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
    Fin.lastCases (C c⁻¹ * X (Fin.last n)) fun i ↦ X i.castSucc
  convert hf.2.preimage_eval q using 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq]
  have hinit : Fin.init (fun k ↦ MvPolynomial.eval z (q k)) = Fin.init z := by
    ext i
    simp [Fin.init, q]
  have hlast : MvPolynomial.eval z (q (Fin.last n)) = c⁻¹ * z (Fin.last n) := by
    simp [q]
  rw [hinit, hlast, ← EReal.coe_mul, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
  constructor
  · intro h
    calc f (Fin.init z) = c⁻¹ * (c * f (Fin.init z)) := by field_simp [hc]
      _ = c⁻¹ * z (Fin.last n) := by rw [h]
  · intro h
    calc c * f (Fin.init z) = c * (c⁻¹ * z (Fin.last n)) := by rw [h]
      _ = z (Fin.last n) := by field_simp [hc]

/-- Finite sums preserve `IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    {φ : ι → (Fin n → ℝ) → EReal} (hφ : ∀ i ∈ s, IsSemialgebraicEReal (φ i)) :
    IsSemialgebraicEReal (fun x ↦ ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSemialgebraicEReal_const (n := n) 0
  | @insert a t ha ih =>
    have ha' : IsSemialgebraicEReal (φ a) := hφ a (Finset.mem_insert_self a t)
    have ht' : IsSemialgebraicEReal (fun x ↦ ∑ i ∈ t, φ i x) :=
      ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using isSemialgebraicEReal_add ha' ht'

end SemialgebraicCalculus

section Witnesses

/-- `[Nontrivial]` positive witness: for `γ = 1`, `huberLoss 1` is `C¹` on `ℝ` with derivative
`1` at the transition knot `x = 1`. -/
theorem exists_nontrivial_huberLoss_contDiff_one :
    ∃ γ : ℝ, 0 < γ ∧ ContDiff ℝ 1 (huberLoss γ) ∧ deriv (huberLoss γ) γ = 1 :=
  ⟨1, zero_lt_one, contDiff_one_huberLoss zero_lt_one, by simp⟩

/-- `[Nontrivial]` sharpness witness: although `huberLoss 1` is everywhere differentiable (`C¹`),
its derivative `huberDeriv 1` fails to be differentiable at the knot `x = 1`. -/
theorem not_differentiableAt_huberDeriv_one : ¬ DifferentiableAt ℝ (huberDeriv 1) 1 := by
  intro h
  have hd_left : HasDerivWithinAt (huberDeriv 1) 1 (Set.Iic 1) 1 := by
    refine (((hasDerivAt_id (1 : ℝ)).div_const 1).congr_deriv
      (div_one 1)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_Iic.2 le_rfl)
    filter_upwards [Ioc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1)] with t ht
    change huberDeriv 1 t = t / 1
    rw [huberDeriv_of_abs_le (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)]
  have hd_right : HasDerivWithinAt (huberDeriv 1) 0 (Set.Ici 1) 1 := by
    refine (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      ?_ (mem_Ici.2 le_rfl)
    filter_upwards [self_mem_nhdsWithin] with t (ht : (1 : ℝ) ≤ t)
    rcases eq_or_lt_of_le ht with rfl | hgt
    · rw [huberDeriv_of_abs_le (by norm_num), div_one]
    · exact huberDeriv_of_lt_abs_of_nonneg (by rw [abs_of_pos (by linarith)]; exact hgt)
        (by linarith)
  have h1 : deriv (huberDeriv 1) 1 = 1 :=
    (uniqueDiffWithinAt_Iic 1).eq_deriv (Set.Iic 1) h.hasDerivAt.hasDerivWithinAt hd_left
  have h0 : deriv (huberDeriv 1) 1 = 0 :=
    (uniqueDiffWithinAt_Ici 1).eq_deriv (Set.Ici 1) h.hasDerivAt.hasDerivWithinAt hd_right
  linarith

end Witnesses

end VariationalAnalysis

