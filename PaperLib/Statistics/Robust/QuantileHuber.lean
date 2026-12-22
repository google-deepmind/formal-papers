/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Estimation.QuantileLoss
public import PaperLib.Statistics.Robust.HuberLoss
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Quantile.Finite

/-!
# Asymmetric Huber Quantile Regression, Quantile Optimality, and Wasserstein Projection

This module develops the analytical, convex-optimization, and measure-theoretic foundations of
quantile regression, asymmetric Huber smoothing, and uniform mid-quantile $1$-Wasserstein
approximation in `ProbabilityTheory` on top of `PaperLib.Statistics.quantileLoss` and the canonical
Huber carrier `ProbabilityTheory.AdaptiveHuber.huberLoss` / `huberDeriv` from
`PaperLib.Statistics.Robust.HuberLoss` (built on `Optimization.huber` / `Optimization.huberDeriv`):

1. **Loss functions and discrete quantile carriers**: symmetric Huber loss (`huberLoss`, directly
   wrapping `AdaptiveHuber.huberLoss`), clipped linear Huber score (`huberDeriv`, wrapping
   `AdaptiveHuber.huberDeriv` on `0 ≤ κ`), asymmetric quantile weight (`quantileWeight`),
   asymmetric quantile Huber loss (`quantileHuberLoss`), bridge identities for
   `PaperLib.Statistics.quantileLoss`, mid-quantile grid levels (`midQuantileLevel`), and uniform
   discrete quantile mixtures (`uniformQuantilePMF`), together with symmetry, nonnegativity,
   envelope, scaling, and expectation identities (`integral_uniformQuantilePMF_id`).
2. **Everywhere differentiability, convexity, and small-threshold convergence**: global derivatives
   `hasDerivAt_huberLoss` and `hasDerivAt_quantileHuberLoss` (including across the weight jump at
   `ν = 0` via `huberDeriv κ 0 = 0`), non-differentiability of `PaperLib.Statistics.quantileLoss`
   at `0`, convexity (`convexOn_huberLoss`, `convexOn_quantileLoss`, `convexOn_quantileHuberLoss`),
   global `κ`-Lipschitz continuity, uniform `κ / 2` approximation bounds, and small-threshold
   convergence `tendsto_quantileHuberLoss_div`.
3. **Population quantile and $1$-Wasserstein optimality**: characterization of expected quantile
   risk minimizers via one-sided cumulative probabilities (`isMinOn_integral_quantileLoss_iff`)
   with attainment at `MeasureTheory.Measure.quantile`, differentiation under the integral sign
   and score-equation optimality for expected quantile Huber risk
   (`hasDerivAt_integral_quantileHuberLoss`, `isMinOn_integral_quantileHuberLoss_iff`), and global
   optimality of `μ.quantile (midQuantileLevel N i)` for piecewise-constant $L^1(0, 1)$ quantile
   approximation (`integral_Ioo_abs_quantile_sub_piecewise_ge`).
4. **Concrete benchmarks and smoothness contrast**: explicit non-degenerate asymmetric two-atom
   distribution on `Fin 2` (`asymmetricTwoPointPMF`, `asymmetricTwoPointLaw`) computing exact
   `midQuantileLevel 2` minimizers, uniform mixture mean vs. true mean separation, exact Huber
   M-estimator location strictly between mean and median, and non-differentiability of
   `PaperLib.Statistics.quantileLoss (1 / 2)` at `0` vs. global differentiability of
   `quantileHuberLoss (1 / 2) 1`.

## Main declarations

* `ProbabilityTheory.huberLoss`, `ProbabilityTheory.huberLoss_eq_adaptiveHuber`,
  `ProbabilityTheory.huberDeriv`, `ProbabilityTheory.huberDeriv_eq_adaptiveHuber`,
  `ProbabilityTheory.quantileWeight`, `ProbabilityTheory.quantileHuberLoss`,
  `ProbabilityTheory.quantileLoss_eq_quantileWeight_mul_abs`, `ProbabilityTheory.midQuantileLevel`,
  `ProbabilityTheory.uniformQuantilePMF`, `ProbabilityTheory.integral_uniformQuantilePMF_id`.
* `ProbabilityTheory.continuous_huberDeriv`, `ProbabilityTheory.hasDerivAt_huberLoss`,
  `ProbabilityTheory.hasDerivAt_quantileHuberLoss`, `ProbabilityTheory.convexOn_huberLoss`,
  `ProbabilityTheory.convexOn_quantileLoss`, `ProbabilityTheory.convexOn_quantileHuberLoss`,
  `ProbabilityTheory.tendsto_quantileHuberLoss_div`.
* `ProbabilityTheory.isMinOn_integral_quantileLoss_iff`,
  `ProbabilityTheory.isMinOn_integral_quantileLoss_quantile`,
  `ProbabilityTheory.hasDerivAt_integral_quantileHuberLoss`,
  `ProbabilityTheory.isMinOn_integral_quantileHuberLoss_iff`,
  `ProbabilityTheory.integral_Ioo_abs_quantile_sub_piecewise_ge`.
* `ProbabilityTheory.asymmetricTwoPointPMF`, `ProbabilityTheory.asymmetricTwoPointLaw`,
  `ProbabilityTheory.asymmetricTwoPointLaw_quantile_midQuantileLevel_zero`,
  `ProbabilityTheory.asymmetricTwoPointLaw_quantile_midQuantileLevel_one`,
  `ProbabilityTheory.isMinOn_integral_quantileLoss_asymmetricTwoPointLaw`,
  `ProbabilityTheory.isMinOn_integral_quantileHuberLoss_asymmetricTwoPointLaw`,
  `ProbabilityTheory.not_differentiableAt_quantileLoss_one_half_zero`,
  `ProbabilityTheory.differentiable_quantileHuberLoss_one_half_one`.

## References

* P. J. Huber, *Robust Estimation of a Location Parameter*,
  Ann. Math. Statist. 35 (1964), 73–101, doi:10.1214/aoms/1177703732.
* R. Koenker and G. Bassett, *Regression Quantiles*,
  Econometrica 46 (1978), 33–50, doi:10.2307/1913643.
* R. Koenker, *Quantile Regression*,
  Cambridge University Press, 2005, doi:10.1017/cbo9780511754098.
* P. J. Huber and E. M. Ronchetti, *Robust Statistics*, 2nd ed.,
  John Wiley & Sons, 2009, doi:10.1002/9780470434697.
* Paulo da Costa, Peter Verleijsdonk, Simon Voorberg, Alp Akcay, Stella Kapodistria, et al.,
  *Policies for the Dynamic Traveling Maintainer Problem with Alerts*, arXiv:2105.15119 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set PaperLib.Statistics
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Definitions, Symmetry, Positivity, and Scaling APIs -/

section LossDefs

/-- Symmetric Huber loss with quadratic-to-linear threshold `κ` at residual `ν`:
`(1 / 2) * ν ^ 2` when `|ν| ≤ κ` and `κ * (|ν| - (1 / 2) * κ)` when `κ < |ν|`, defined directly
as `ProbabilityTheory.AdaptiveHuber.huberLoss` (i.e. `Optimization.huber`). -/
@[expose]
def huberLoss (κ ν : ℝ) : ℝ :=
  AdaptiveHuber.huberLoss κ ν

/-- Bridge identifying `ProbabilityTheory.huberLoss` with
`ProbabilityTheory.AdaptiveHuber.huberLoss`. -/
theorem huberLoss_eq_adaptiveHuber (κ ν : ℝ) :
    huberLoss κ ν = AdaptiveHuber.huberLoss κ ν := rfl

/-- Definitional unfolding of `ProbabilityTheory.huberLoss`. -/
theorem huberLoss_def (κ ν : ℝ) :
    huberLoss κ ν = if |ν| ≤ κ then (1 / 2) * ν ^ 2 else κ * (|ν| - (1 / 2) * κ) := by
  dsimp only [huberLoss]
  rw [AdaptiveHuber.huberLoss_def]
  split_ifs <;> ring

@[simp, grind =] theorem huberLoss_of_abs_le {κ ν : ℝ} (h : |ν| ≤ κ) :
    huberLoss κ ν = (1 / 2) * ν ^ 2 := by
  dsimp only [huberLoss]
  rw [AdaptiveHuber.huberLoss_of_abs_le h]; ring

@[grind =] theorem huberLoss_of_lt_abs {κ ν : ℝ} (h : κ < |ν|) :
    huberLoss κ ν = κ * (|ν| - (1 / 2) * κ) := by
  dsimp only [huberLoss]
  rw [AdaptiveHuber.huberLoss_of_lt_abs h]; ring

@[simp] theorem huberLoss_zero_left (ν : ℝ) : huberLoss 0 ν = 0 :=
  AdaptiveHuber.huberLoss_zero_left ν

/-- At residual `0`, `huberLoss κ 0 = 0` whenever `0 ≤ κ`. -/
theorem huberLoss_zero_right {κ : ℝ} (hκ : 0 ≤ κ) : huberLoss κ 0 = 0 :=
  AdaptiveHuber.huberLoss_zero hκ

@[simp] theorem huberLoss_neg (κ ν : ℝ) : huberLoss κ (-ν) = huberLoss κ ν :=
  AdaptiveHuber.huberLoss_neg κ ν

@[simp] theorem huberLoss_abs (κ ν : ℝ) : huberLoss κ |ν| = huberLoss κ ν :=
  AdaptiveHuber.huberLoss_abs κ ν

/-- For `0 ≤ κ`, `huberLoss κ ν` is nonnegative for all `ν`. -/
theorem huberLoss_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (ν : ℝ) : 0 ≤ huberLoss κ ν :=
  AdaptiveHuber.huberLoss_nonneg hκ ν

/-- `huberLoss κ ν` is bounded above by the pure quadratic loss `(1 / 2) * ν ^ 2`. -/
theorem huberLoss_le_half_sq (κ ν : ℝ) : huberLoss κ ν ≤ (1 / 2) * ν ^ 2 := by
  dsimp only [huberLoss]
  linarith [AdaptiveHuber.huberLoss_le_sq_div_two κ ν]

/-- For `0 ≤ κ`, `huberLoss κ ν` has linear envelope `huberLoss κ ν ≤ κ * |ν|`. -/
theorem huberLoss_le_mul_abs {κ : ℝ} (hκ : 0 ≤ κ) (ν : ℝ) : huberLoss κ ν ≤ κ * |ν| :=
  AdaptiveHuber.huberLoss_le_mul_abs hκ ν

/-- For `0 < κ`, `huberLoss κ ν` vanishes if and only if `ν = 0`. -/
theorem huberLoss_eq_zero_iff {κ : ℝ} (hκ : 0 < κ) {ν : ℝ} : huberLoss κ ν = 0 ↔ ν = 0 :=
  AdaptiveHuber.huberLoss_eq_zero_iff hκ

/-- Quadratic homogeneity of `huberLoss` under nonnegative joint rescaling of `(κ, ν)`. -/
theorem huberLoss_mul {c : ℝ} (hc : 0 ≤ c) (κ ν : ℝ) :
    huberLoss (c * κ) (c * ν) = c ^ 2 * huberLoss κ ν :=
  AdaptiveHuber.huberLoss_mul hc κ ν

/-- Clipped linear Huber derivative `min κ (max (-κ) ν)`, delegating to
`ProbabilityTheory.AdaptiveHuber.huberDeriv` on the nonnegative threshold domain `0 ≤ κ`. -/
@[expose]
def huberDeriv (κ ν : ℝ) : ℝ :=
  if 0 ≤ κ then AdaptiveHuber.huberDeriv κ ν else κ

/-- Bridge identifying `ProbabilityTheory.huberDeriv` with
`ProbabilityTheory.AdaptiveHuber.huberDeriv` for all `0 ≤ κ`. -/
theorem huberDeriv_eq_adaptiveHuber {κ : ℝ} (hκ : 0 ≤ κ) (ν : ℝ) :
    huberDeriv κ ν = AdaptiveHuber.huberDeriv κ ν :=
  ite_eq_left hκ

/-- Definitional unfolding of `ProbabilityTheory.huberDeriv`. -/
theorem huberDeriv_def (κ ν : ℝ) : huberDeriv κ ν = min κ (max (-κ) ν) := by
  by_cases hκ : 0 ≤ κ
  · rw [huberDeriv_eq_adaptiveHuber hκ, AdaptiveHuber.huberDeriv_def, max_min_distrib_left,
      max_eq_right (by linarith : -κ ≤ κ)]
  · rw [huberDeriv, ite_eq_right hκ]
    have hlt : κ < 0 := lt_of_not_ge hκ
    exact (min_eq_left (le_max_of_le_left (by linarith))).symm

@[simp] theorem huberDeriv_zero_left (ν : ℝ) : huberDeriv 0 ν = 0 := by
  rw [huberDeriv_eq_adaptiveHuber le_rfl]
  exact AdaptiveHuber.huberDeriv_zero_left ν

/-- At residual `0`, `huberDeriv κ 0 = 0` whenever `0 ≤ κ`. -/
theorem huberDeriv_zero_right {κ : ℝ} (hκ : 0 ≤ κ) : huberDeriv κ 0 = 0 := by
  rw [huberDeriv_eq_adaptiveHuber hκ]
  exact AdaptiveHuber.huberDeriv_zero hκ

@[simp, grind =] theorem huberDeriv_of_abs_le {κ ν : ℝ} (h : |ν| ≤ κ) : huberDeriv κ ν = ν := by
  rw [huberDeriv_eq_adaptiveHuber ((abs_nonneg ν).trans h)]
  exact AdaptiveHuber.huberDeriv_of_abs_le h

theorem huberDeriv_of_le_neg {κ ν : ℝ} (hκ : 0 ≤ κ) (h : ν ≤ -κ) : huberDeriv κ ν = -κ := by
  rw [huberDeriv_eq_adaptiveHuber hκ]
  exact AdaptiveHuber.huberDeriv_of_le_neg hκ h

theorem huberDeriv_of_le {κ ν : ℝ} (hκ : 0 ≤ κ) (h : κ ≤ ν) : huberDeriv κ ν = κ := by
  rw [huberDeriv_eq_adaptiveHuber hκ]
  exact AdaptiveHuber.huberDeriv_of_le hκ h

/-- Odd symmetry of `huberDeriv κ` for `0 ≤ κ`. -/
theorem huberDeriv_neg {κ : ℝ} (hκ : 0 ≤ κ) (ν : ℝ) :
    huberDeriv κ (-ν) = -huberDeriv κ ν := by
  simp only [huberDeriv_eq_adaptiveHuber hκ]
  exact AdaptiveHuber.huberDeriv_neg hκ ν

/-- Magnitude bound `|huberDeriv κ ν| ≤ κ` for `0 ≤ κ`. -/
theorem abs_huberDeriv_le {κ : ℝ} (hκ : 0 ≤ κ) (ν : ℝ) : |huberDeriv κ ν| ≤ κ := by
  rw [huberDeriv_eq_adaptiveHuber hκ]
  exact AdaptiveHuber.abs_huberDeriv_le hκ ν

/-- Positive homogeneity of `huberDeriv` for `0 ≤ c`. -/
theorem huberDeriv_mul {c : ℝ} (hc : 0 ≤ c) (κ ν : ℝ) :
    huberDeriv (c * κ) (c * ν) = c * huberDeriv κ ν := by
  by_cases hκ : 0 ≤ κ
  · rw [huberDeriv_eq_adaptiveHuber (mul_nonneg hc hκ), huberDeriv_eq_adaptiveHuber hκ]
    exact AdaptiveHuber.huberDeriv_mul hc κ ν
  · rcases hc.eq_or_lt with rfl | hc_pos
    · simp
    · have hneg : ¬ (0 ≤ c * κ) := not_le.mpr (mul_neg_of_pos_of_neg hc_pos (lt_of_not_ge hκ))
      simp [huberDeriv, hκ, hneg]

/-- `huberDeriv κ` is monotone nondecreasing on `ℝ` for every `κ : ℝ`. -/
theorem monotone_huberDeriv (κ : ℝ) : Monotone (huberDeriv κ) := by
  by_cases hκ : 0 ≤ κ
  · intro x y hxy
    simp only [huberDeriv_eq_adaptiveHuber hκ]
    exact AdaptiveHuber.monotone_huberDeriv κ hxy
  · intro x y _
    simp only [huberDeriv, hκ, ↓reduceIte, le_rfl]

/-- Asymmetric quantile step weight `|τ - 1_{ν < 0}|`. -/
@[expose]
def quantileWeight (τ ν : ℝ) : ℝ := |τ - if ν < 0 then (1 : ℝ) else 0|

/-- Definitional unfolding of `ProbabilityTheory.quantileWeight`. -/
theorem quantileWeight_def (τ ν : ℝ) :
    quantileWeight τ ν = |τ - if ν < 0 then (1 : ℝ) else 0| := (rfl)

@[grind =] theorem quantileWeight_of_neg {τ ν : ℝ} (h : ν < 0) : quantileWeight τ ν = |τ - 1| := by
  simp only [quantileWeight_def, h, ↓reduceIte]

@[grind =] theorem quantileWeight_of_nonneg {τ ν : ℝ} (h : 0 ≤ ν) : quantileWeight τ ν = |τ| := by
  simp only [quantileWeight_def, not_lt.mpr h, ↓reduceIte, sub_zero]

theorem quantileWeight_of_neg_of_le_one {τ ν : ℝ} (hτ : τ ≤ 1) (h : ν < 0) :
    quantileWeight τ ν = 1 - τ := by
  rw [quantileWeight_of_neg h, abs_of_nonpos (by linarith), neg_sub]

theorem quantileWeight_of_nonneg_of_nonneg {τ ν : ℝ} (hτ : 0 ≤ τ) (h : 0 ≤ ν) :
    quantileWeight τ ν = τ := by
  rw [quantileWeight_of_nonneg h, abs_of_nonneg hτ]

theorem quantileWeight_one_half (ν : ℝ) : quantileWeight (1 / 2) ν = 1 / 2 := by
  rcases lt_or_ge ν 0 with h | h
  · rw [quantileWeight_of_neg_of_le_one (by norm_num) h]; norm_num
  · rw [quantileWeight_of_nonneg_of_nonneg (by norm_num) h]

/-- `quantileWeight τ ν` is nonnegative everywhere. -/
theorem quantileWeight_nonneg (τ ν : ℝ) : 0 ≤ quantileWeight τ ν := abs_nonneg _

/-- For `τ ∈ [0, 1]`, `quantileWeight τ ν ≤ 1`. -/
theorem quantileWeight_le_one {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (ν : ℝ) :
    quantileWeight τ ν ≤ 1 := by
  rcases lt_or_ge ν 0 with h | h
  · rw [quantileWeight_of_neg_of_le_one hτ₁ h]; linarith
  · rw [quantileWeight_of_nonneg_of_nonneg hτ₀ h]; exact hτ₁

/-- For `τ ∈ (0, 1)`, `quantileWeight τ ν` is strictly positive for all `ν`. -/
theorem quantileWeight_pos {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (ν : ℝ) :
    0 < quantileWeight τ ν := by
  rcases lt_or_ge ν 0 with h | h
  · rw [quantileWeight_of_neg_of_le_one hτ.2.le h]; linarith [hτ.2]
  · rw [quantileWeight_of_nonneg_of_nonneg hτ.1.le h]; exact hτ.1

theorem quantileWeight_one_sub_neg {τ ν : ℝ} (hν : ν ≠ 0) :
    quantileWeight (1 - τ) (-ν) = quantileWeight τ ν := by
  rcases lt_or_gt_of_ne hν with h | h
  · rw [quantileWeight_of_nonneg (by linarith), quantileWeight_of_neg h, abs_sub_comm]
  · rw [quantileWeight_of_neg (by linarith), quantileWeight_of_nonneg h.le]; simp

theorem quantileWeight_mul_pos {c : ℝ} (hc : 0 < c) (τ ν : ℝ) :
    quantileWeight τ (c * ν) = quantileWeight τ ν := by
  rcases lt_or_ge ν 0 with h | h
  · rw [quantileWeight_of_neg (mul_neg_of_pos_of_neg hc h), quantileWeight_of_neg h]
  · rw [quantileWeight_of_nonneg (mul_nonneg hc.le h), quantileWeight_of_nonneg h]

/-- Asymmetric quantile Huber loss `quantileWeight τ ν * huberLoss κ ν`. -/
@[expose]
def quantileHuberLoss (τ κ ν : ℝ) : ℝ := quantileWeight τ ν * huberLoss κ ν

/-- Definitional unfolding of `ProbabilityTheory.quantileHuberLoss`. -/
theorem quantileHuberLoss_def (τ κ ν : ℝ) :
    quantileHuberLoss τ κ ν = quantileWeight τ ν * huberLoss κ ν := (rfl)

@[simp]
theorem quantileHuberLoss_zero_kappa (τ ν : ℝ) : quantileHuberLoss τ 0 ν = 0 := by
  simp [quantileHuberLoss_def]

theorem quantileHuberLoss_zero_right {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) :
    quantileHuberLoss τ κ 0 = 0 := by
  rw [quantileHuberLoss_def, huberLoss_zero_right hκ, mul_zero]

theorem quantileHuberLoss_one_half (κ ν : ℝ) :
    quantileHuberLoss (1 / 2) κ ν = (1 / 2) * huberLoss κ ν := by
  rw [quantileHuberLoss_def, quantileWeight_one_half]

theorem quantileHuberLoss_of_neg {τ : ℝ} (hτ : τ ≤ 1) (κ : ℝ) {ν : ℝ} (hν : ν < 0) :
    quantileHuberLoss τ κ ν = (1 - τ) * huberLoss κ ν := by
  rw [quantileHuberLoss_def, quantileWeight_of_neg_of_le_one hτ hν]

theorem quantileHuberLoss_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (κ : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    quantileHuberLoss τ κ ν = τ * huberLoss κ ν := by
  rw [quantileHuberLoss_def, quantileWeight_of_nonneg_of_nonneg hτ hν]

/-- Reflection symmetry `quantileHuberLoss (1 - τ) κ (-ν) = quantileHuberLoss τ κ ν` for `0 ≤ κ`. -/
theorem quantileHuberLoss_one_sub_neg {κ : ℝ} (hκ : 0 ≤ κ) (τ ν : ℝ) :
    quantileHuberLoss (1 - τ) κ (-ν) = quantileHuberLoss τ κ ν := by
  by_cases hν : ν = 0
  · subst hν; rw [neg_zero, quantileHuberLoss_zero_right hκ, quantileHuberLoss_zero_right hκ]
  · rw [quantileHuberLoss_def, quantileHuberLoss_def, quantileWeight_one_sub_neg hν, huberLoss_neg]

/-- Nonnegativity of `quantileHuberLoss τ κ ν` for `0 ≤ κ`. -/
theorem quantileHuberLoss_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (τ ν : ℝ) : 0 ≤ quantileHuberLoss τ κ ν :=
  mul_nonneg (quantileWeight_nonneg τ ν) (huberLoss_nonneg hκ ν)

/-- Linear growth bound `quantileHuberLoss τ κ ν ≤ κ * |ν|` for `0 ≤ κ` and `τ ∈ [0, 1]`. -/
theorem quantileHuberLoss_le_mul_abs {τ κ : ℝ} (hκ : 0 ≤ κ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (ν : ℝ) : quantileHuberLoss τ κ ν ≤ κ * |ν| := by
  rw [quantileHuberLoss_def]
  exact (mul_le_mul (quantileWeight_le_one hτ₀ hτ₁ ν) (huberLoss_le_mul_abs hκ ν)
    (huberLoss_nonneg hκ ν) zero_le_one).trans_eq (one_mul _)

/-- For `0 < κ` and `τ ∈ (0, 1)`, `quantileHuberLoss τ κ ν = 0 ↔ ν = 0`. -/
theorem quantileHuberLoss_eq_zero_iff {τ κ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hκ : 0 < κ) {ν : ℝ} :
    quantileHuberLoss τ κ ν = 0 ↔ ν = 0 := by
  rw [quantileHuberLoss_def, mul_eq_zero, or_iff_right (quantileWeight_pos hτ ν).ne',
    huberLoss_eq_zero_iff hκ]

/-- Quadratic homogeneity of `quantileHuberLoss` under nonnegative joint rescaling. -/
theorem quantileHuberLoss_mul {c : ℝ} (hc : 0 ≤ c) (τ κ ν : ℝ) :
    quantileHuberLoss τ (c * κ) (c * ν) = c ^ 2 * quantileHuberLoss τ κ ν := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rw [quantileHuberLoss_def, quantileHuberLoss_def, quantileWeight_mul_pos hc_pos,
      huberLoss_mul hc_pos.le, mul_left_comm]

/-- For `τ ∈ [0, 1]`, `PaperLib.Statistics.quantileLoss τ ν = quantileWeight τ ν * |ν|`. -/
theorem quantileLoss_eq_quantileWeight_mul_abs {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (ν : ℝ) :
    quantileLoss τ ν = quantileWeight τ ν * |ν| := by
  rcases lt_trichotomy ν 0 with h | rfl | h
  · rw [quantileLoss_of_nonpos τ h.le, quantileWeight_of_neg_of_le_one hτ₁ h, abs_of_neg h]
    ring
  · simp
  · rw [quantileLoss_of_pos τ h, quantileWeight_of_nonneg_of_nonneg hτ₀ h.le, abs_of_pos h]

/-- Reflection symmetry
`PaperLib.Statistics.quantileLoss (1 - τ) (-ν) = PaperLib.Statistics.quantileLoss τ ν`. -/
theorem quantileLoss_one_sub_neg (τ ν : ℝ) : quantileLoss (1 - τ) (-ν) = quantileLoss τ ν := by
  rcases lt_trichotomy ν 0 with h | rfl | h
  · rw [quantileLoss_of_pos (1 - τ) (by linarith), quantileLoss_of_nonpos τ h.le]; ring
  · simp
  · rw [quantileLoss_of_nonpos (1 - τ) (by linarith), quantileLoss_of_pos τ h]; ring

/-- Upper bound `PaperLib.Statistics.quantileLoss τ ν ≤ |ν|` for `τ ∈ [0, 1]`. -/
theorem quantileLoss_le_abs {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (ν : ℝ) :
    quantileLoss τ ν ≤ |ν| := by
  rw [quantileLoss_eq_quantileWeight_mul_abs hτ₀ hτ₁]
  exact (mul_le_mul_of_nonneg_right (quantileWeight_le_one hτ₀ hτ₁ ν) (abs_nonneg ν)).trans_eq
    (one_mul _)

end LossDefs

section DiscreteQuantileDefs

/-- Mid-quantile grid level `(2 * i + 1) / (2 * N)` at bin `i : Fin N`. -/
@[expose]
def midQuantileLevel (N : ℕ) (i : Fin N) : ℝ := (2 * (i : ℝ) + 1) / (2 * (N : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.midQuantileLevel`. -/
theorem midQuantileLevel_def (N : ℕ) (i : Fin N) :
    midQuantileLevel N i = (2 * (i : ℝ) + 1) / (2 * (N : ℝ)) := (rfl)

/-- `midQuantileLevel N i` equals the arithmetic midpoint of `[i / N, (i + 1) / N]`. -/
theorem midQuantileLevel_eq_avg (N : ℕ) (i : Fin N) :
    midQuantileLevel N i = ((i : ℝ) / (N : ℝ) + ((i : ℝ) + 1) / (N : ℝ)) / 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [midQuantileLevel_def]; field_simp; ring

/-- `midQuantileLevel N i` lies strictly above the left bin endpoint `i / N`. -/
theorem div_lt_midQuantileLevel (N : ℕ) (i : Fin N) :
    (i : ℝ) / (N : ℝ) < midQuantileLevel N i := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [midQuantileLevel_def, div_lt_div_iff₀ hN (by positivity)]; linarith

/-- `midQuantileLevel N i` lies strictly below the right bin endpoint `(i + 1) / N`. -/
theorem midQuantileLevel_lt_succ_div (N : ℕ) (i : Fin N) :
    midQuantileLevel N i < ((i : ℝ) + 1) / (N : ℝ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [midQuantileLevel_def, div_lt_div_iff₀ (by positivity) hN]; linarith

/-- Every `midQuantileLevel N i` lies strictly inside `(0, 1)`. -/
theorem midQuantileLevel_mem_Ioo (N : ℕ) (i : Fin N) : midQuantileLevel N i ∈ Ioo (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi1 : ((i : ℝ) + 1) / (N : ℝ) ≤ 1 :=
    (div_le_one hN).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
  exact ⟨(div_nonneg (Nat.cast_nonneg i) hN.le).trans_lt (div_lt_midQuantileLevel N i),
    (midQuantileLevel_lt_succ_div N i).trans_le hi1⟩

/-- Order-reversal symmetry `midQuantileLevel N i.rev = 1 - midQuantileLevel N i`. -/
@[simp]
theorem midQuantileLevel_rev (N : ℕ) (i : Fin N) :
    midQuantileLevel N i.rev = 1 - midQuantileLevel N i := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hrev : ((i.rev : ℕ) : ℝ) = (N : ℝ) - 1 - (i : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt i.isLt)]; push_cast; ring
  rw [midQuantileLevel_def, midQuantileLevel_def, hrev]; field_simp; ring

/-- `midQuantileLevel N` is strictly increasing on `Fin N`. -/
theorem strictMono_midQuantileLevel (N : ℕ) : StrictMono (midQuantileLevel N) := by
  intro i j hij
  have hN : (0 : ℝ) < 2 * (N : ℝ) := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
    positivity
  rw [midQuantileLevel_def, midQuantileLevel_def, div_lt_div_iff_of_pos_right hN]
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- Uniform discrete quantile probability mass function pushing the uniform distribution on
`Fin N` forward along the quantile support vector `ψ : Fin N → ℝ`. -/
@[expose]
def uniformQuantilePMF {N : ℕ} [NeZero N] (ψ : Fin N → ℝ) : PMF ℝ :=
  (PMF.ofFintype (fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))
      (ENNReal.natCast_ne_top N)])).map ψ

/-- Definitional unfolding of `ProbabilityTheory.uniformQuantilePMF`. -/
theorem uniformQuantilePMF_def {N : ℕ} [NeZero N] (ψ : Fin N → ℝ) :
    uniformQuantilePMF ψ =
      (PMF.ofFintype (fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹)
        (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))
          (ENNReal.natCast_ne_top N)])).map ψ := (rfl)

/-- The Borel probability measure associated to `uniformQuantilePMF ψ` is the uniform empirical
mixture `∑ i : Fin N, (N : ℝ≥0∞)⁻¹ • Measure.dirac (ψ i)`. -/
theorem toMeasure_uniformQuantilePMF {N : ℕ} [NeZero N] (ψ : Fin N → ℝ) :
    (uniformQuantilePMF ψ).toMeasure = ∑ i : Fin N, (N : ℝ≥0∞)⁻¹ • Measure.dirac (ψ i) := by
  ext s hs
  have hsum : (∑ i : Fin N, (N : ℝ≥0∞)⁻¹ • Measure.dirac (ψ i)) s =
      ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹ • Measure.dirac (ψ i)) s := by simp
  rw [uniformQuantilePMF_def, PMF.toMeasure_map_apply _ _ _ (measurable_of_finite ψ) hs,
    PMF.toMeasure_ofFintype_apply _ _ (measurableSet_preimage (measurable_of_finite ψ) hs),
    tsum_fintype, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : ψ i ∈ s <;> simp [Set.indicator, hi, hs]

/-- Expectation of any function `f : ℝ → ℝ` against `(uniformQuantilePMF ψ).toMeasure` equals the
arithmetic average `(N : ℝ)⁻¹ * ∑ i, f (ψ i)`. -/
theorem integral_uniformQuantilePMF {N : ℕ} [NeZero N] (ψ : Fin N → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(uniformQuantilePMF ψ).toMeasure = (N : ℝ)⁻¹ * ∑ i : Fin N, f (ψ i) := by
  have hne : (N : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [toMeasure_uniformQuantilePMF,
    integral_finsetSum_measure (fun _ _ ↦ (integrable_dirac eNorm_lt_top).smul_measure hne)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum]

/-- Expectation of the identity under `(uniformQuantilePMF ψ).toMeasure` equals the sample mean
`(N : ℝ)⁻¹ * ∑ i, ψ i`. -/
@[simp]
theorem integral_uniformQuantilePMF_id {N : ℕ} [NeZero N] (ψ : Fin N → ℝ) :
    ∫ x, x ∂(uniformQuantilePMF ψ).toMeasure = (N : ℝ)⁻¹ * ∑ i : Fin N, ψ i :=
  integral_uniformQuantilePMF ψ id

end DiscreteQuantileDefs

/-! ### 2. Analytic, Smoothness, Convexity, and Small-Threshold Convergence Properties -/

section AnalyticAndConvexity

/-- `huberDeriv κ` is continuous on `ℝ` for every `κ : ℝ`. -/
@[fun_prop]
theorem continuous_huberDeriv (κ : ℝ) : Continuous (huberDeriv κ) := by
  by_cases hκ : 0 ≤ κ
  · simpa only [show huberDeriv κ = AdaptiveHuber.huberDeriv κ from
        funext (huberDeriv_eq_adaptiveHuber hκ)] using AdaptiveHuber.continuous_huberDeriv κ
  · simpa only [show huberDeriv κ = fun _ ↦ κ from
        funext fun _ ↦ ite_eq_right hκ] using continuous_const

/-- For `0 ≤ κ`, `huberLoss κ` has derivative `huberDeriv κ ν` at every `ν : ℝ`. -/
theorem hasDerivAt_huberLoss {κ : ℝ} (hκ : 0 ≤ κ) (ν : ℝ) :
    HasDerivAt (huberLoss κ) (huberDeriv κ ν) ν := by
  rw [huberDeriv_eq_adaptiveHuber hκ]
  exact AdaptiveHuber.hasDerivAt_huberLoss hκ ν

/-- `huberLoss κ` is everywhere differentiable on `ℝ` for `0 ≤ κ`. -/
theorem differentiable_huberLoss {κ : ℝ} (hκ : 0 ≤ κ) : Differentiable ℝ (huberLoss κ) :=
  AdaptiveHuber.differentiable_huberLoss hκ

@[simp]
theorem deriv_huberLoss {κ : ℝ} (hκ : 0 ≤ κ) (ν : ℝ) :
    deriv (huberLoss κ) ν = huberDeriv κ ν := by
  rw [huberDeriv_eq_adaptiveHuber hκ]
  exact AdaptiveHuber.deriv_huberLoss hκ ν

/-- Continuity of `ν ↦ quantileWeight τ ν * huberDeriv κ ν` on `ℝ` for `0 ≤ κ` and `τ ∈ [0, 1]`. -/
theorem continuous_quantileWeight_mul_huberDeriv {τ κ : ℝ} (hκ : 0 ≤ κ) (hτ₀ : 0 ≤ τ)
    (hτ₁ : τ ≤ 1) : Continuous (fun ν ↦ quantileWeight τ ν * huberDeriv κ ν) := by
  have hleft : ContinuousOn (fun ν ↦ quantileWeight τ ν * huberDeriv κ ν) (Iic 0) := by
    refine ((continuous_const (y := 1 - τ)).mul (continuous_huberDeriv κ)).continuousOn.congr
      fun x (hx : x ≤ 0) ↦ ?_
    rcases hx.eq_or_lt with rfl | hlt
    · simp [huberDeriv_zero_right hκ]
    · simp [quantileWeight_of_neg_of_le_one hτ₁ hlt]
  have hright : ContinuousOn (fun ν ↦ quantileWeight τ ν * huberDeriv κ ν) (Ici 0) := by
    refine ((continuous_const (y := τ)).mul (continuous_huberDeriv κ)).continuousOn.congr
      fun x (hx : 0 ≤ x) ↦ ?_
    simp [quantileWeight_of_nonneg_of_nonneg hτ₀ hx]
  rw [← continuousOn_univ, ← Iic_union_Ici]
  exact hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici

/-- Monotonicity of `ν ↦ quantileWeight τ ν * huberDeriv κ ν` for `0 ≤ κ` and `τ ∈ [0, 1]`. -/
theorem monotone_quantileWeight_mul_huberDeriv {τ κ : ℝ} (hκ : 0 ≤ κ) (hτ₀ : 0 ≤ τ)
    (hτ₁ : τ ≤ 1) : Monotone (fun ν ↦ quantileWeight τ ν * huberDeriv κ ν) := by
  intro x y hxy
  dsimp only
  have hmono := monotone_huberDeriv κ
  have h0 : huberDeriv κ 0 = 0 := huberDeriv_zero_right hκ
  rcases lt_or_ge x 0 with hx | hx
  · rcases lt_or_ge y 0 with hy | hy
    · rw [quantileWeight_of_neg_of_le_one hτ₁ hx, quantileWeight_of_neg_of_le_one hτ₁ hy]
      exact mul_le_mul_of_nonneg_left (hmono hxy) (by linarith)
    · exact (mul_nonpos_of_nonneg_of_nonpos (quantileWeight_nonneg τ x) (h0 ▸ hmono hx.le)).trans
        (mul_nonneg (quantileWeight_nonneg τ y) (h0 ▸ hmono hy))
  · rw [quantileWeight_of_nonneg_of_nonneg hτ₀ hx,
      quantileWeight_of_nonneg_of_nonneg hτ₀ (hx.trans hxy)]
    exact mul_le_mul_of_nonneg_left (hmono hxy) hτ₀

/-- Global derivative of `quantileHuberLoss τ κ` on `ℝ` (including at `ν = 0`) for `0 ≤ κ` and
`τ ∈ [0, 1]`. -/
theorem hasDerivAt_quantileHuberLoss {τ κ : ℝ} (hκ : 0 ≤ κ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (ν : ℝ) : HasDerivAt (quantileHuberLoss τ κ) (quantileWeight τ ν * huberDeriv κ ν) ν := by
  rcases lt_trichotomy ν 0 with hneg | rfl | hpos
  · rw [quantileWeight_of_neg_of_le_one hτ₁ hneg]
    refine ((hasDerivAt_huberLoss hκ ν).const_mul (1 - τ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with x hx
    exact quantileHuberLoss_of_neg hτ₁ κ hx
  · rw [huberDeriv_zero_right hκ, mul_zero]
    have hleft : HasDerivWithinAt (quantileHuberLoss τ κ) 0 (Iic 0) 0 := by
      have hd : HasDerivWithinAt (fun x ↦ (1 - τ) * huberLoss κ x) 0 (Iic 0) 0 := by
        simpa [huberDeriv_zero_right hκ] using
          ((hasDerivAt_huberLoss hκ 0).const_mul (1 - τ)).hasDerivWithinAt
      refine hd.congr (fun x (hx : x ≤ 0) ↦ ?_)
        (by simp [quantileHuberLoss_zero_right hκ, huberLoss_zero_right hκ])
      rcases hx.eq_or_lt with rfl | hlt
      · simp [quantileHuberLoss_zero_right hκ, huberLoss_zero_right hκ]
      · exact quantileHuberLoss_of_neg hτ₁ κ hlt
    have hright : HasDerivWithinAt (quantileHuberLoss τ κ) 0 (Ici 0) 0 := by
      have hd : HasDerivWithinAt (fun x ↦ τ * huberLoss κ x) 0 (Ici 0) 0 := by
        simpa [huberDeriv_zero_right hκ] using
          ((hasDerivAt_huberLoss hκ 0).const_mul τ).hasDerivWithinAt
      exact hd.congr (fun x hx ↦ quantileHuberLoss_of_nonneg hτ₀ κ hx)
        (quantileHuberLoss_of_nonneg hτ₀ κ le_rfl)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
    exact hleft.union hright
  · rw [quantileWeight_of_nonneg_of_nonneg hτ₀ hpos.le]
    refine ((hasDerivAt_huberLoss hκ ν).const_mul τ).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with x (hx : 0 < x)
    exact quantileHuberLoss_of_nonneg hτ₀ κ hx.le

/-- `quantileHuberLoss τ κ` is everywhere differentiable on `ℝ` for `0 ≤ κ` and `τ ∈ [0, 1]`. -/
theorem differentiable_quantileHuberLoss {τ κ : ℝ} (hκ : 0 ≤ κ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    Differentiable ℝ (quantileHuberLoss τ κ) :=
  fun ν ↦ (hasDerivAt_quantileHuberLoss hκ hτ₀ hτ₁ ν).differentiableAt

@[simp]
theorem deriv_quantileHuberLoss {τ κ : ℝ} (hκ : 0 ≤ κ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (ν : ℝ) :
    deriv (quantileHuberLoss τ κ) ν = quantileWeight τ ν * huberDeriv κ ν :=
  (hasDerivAt_quantileHuberLoss hκ hτ₀ hτ₁ ν).deriv

/-- For every `τ : ℝ`, `PaperLib.Statistics.quantileLoss τ` is not differentiable at `0`. -/
theorem not_differentiableAt_quantileLoss_zero (τ : ℝ) :
    ¬ DifferentiableAt ℝ (quantileLoss τ) 0 := by
  intro hd
  have hright : HasDerivWithinAt (quantileLoss τ) τ (Ioi 0) 0 := by
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ τ * x) τ (Ioi 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul τ).hasDerivWithinAt
    exact hlin.congr (fun x (hx : 0 < x) ↦ quantileLoss_of_pos τ hx) (by simp)
  have hleft : HasDerivWithinAt (quantileLoss τ) (τ - 1) (Iio 0) 0 := by
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ (τ - 1) * x) (τ - 1) (Iio 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (τ - 1)).hasDerivWithinAt
    exact hlin.congr (fun x (hx : x < 0) ↦ quantileLoss_of_nonpos τ hx.le) (by simp)
  have hr : deriv (quantileLoss τ) 0 = τ := by
    simpa using DFunLike.congr_fun
      ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hd.hasDerivAt.hasDerivWithinAt hright) 1
  have hl : deriv (quantileLoss τ) 0 = τ - 1 := by
    simpa using DFunLike.congr_fun
      ((uniqueDiffWithinAt_Iio (0 : ℝ)).eq hd.hasDerivAt.hasDerivWithinAt hleft) 1
  linarith

/-- For `0 ≤ κ`, `huberLoss κ` is convex on `ℝ`. -/
theorem convexOn_huberLoss {κ : ℝ} (hκ : 0 ≤ κ) : ConvexOn ℝ univ (huberLoss κ) :=
  AdaptiveHuber.convexOn_huberLoss hκ

/-- `PaperLib.Statistics.quantileLoss τ` is convex on `ℝ` for every `τ : ℝ`. -/
theorem convexOn_quantileLoss (τ : ℝ) : ConvexOn ℝ univ (quantileLoss τ) := by
  have h : quantileLoss τ = ⇑(τ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ⊔
      ⇑((τ - 1) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    ext x; simp [quantileLoss_eq_max]
  rw [h]
  exact ((τ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).convexOn convex_univ).sup
    (((τ - 1) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).convexOn convex_univ)

/-- For `0 ≤ κ` and `τ ∈ [0, 1]`, `quantileHuberLoss τ κ` is convex on `ℝ`. -/
theorem convexOn_quantileHuberLoss {τ κ : ℝ} (hκ : 0 ≤ κ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    ConvexOn ℝ univ (quantileHuberLoss τ κ) := by
  refine Monotone.convexOn_univ_of_deriv (differentiable_quantileHuberLoss hκ hτ₀ hτ₁) ?_
  rw [funext (deriv_quantileHuberLoss hκ hτ₀ hτ₁)]
  exact monotone_quantileWeight_mul_huberDeriv hκ hτ₀ hτ₁

/-- Global `κ`-Lipschitz bound for `quantileHuberLoss τ κ` when `0 ≤ κ` and `τ ∈ [0, 1]`. -/
theorem abs_quantileHuberLoss_sub_le {τ κ : ℝ} (hκ : 0 ≤ κ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (x y : ℝ) : |quantileHuberLoss τ κ x - quantileHuberLoss τ κ y| ≤ κ * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ν _ ↦ (hasDerivAt_quantileHuberLoss hκ hτ₀ hτ₁ ν).hasDerivWithinAt)
      (fun ν _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quantileWeight_nonneg τ ν)]
        exact (mul_le_mul (quantileWeight_le_one hτ₀ hτ₁ ν) (abs_huberDeriv_le hκ ν)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul κ))
      (mem_univ y) (mem_univ x)

/-- For `0 < κ` and `τ ∈ [0, 1]`, the rescaled quantile Huber loss lies below `quantileLoss τ`. -/
theorem quantileHuberLoss_div_le_quantileLoss {τ κ : ℝ} (hκ : 0 < κ) (hτ₀ : 0 ≤ τ)
    (hτ₁ : τ ≤ 1) (ν : ℝ) : quantileHuberLoss τ κ ν / κ ≤ quantileLoss τ ν := by
  rw [quantileHuberLoss_def, mul_div_assoc, quantileLoss_eq_quantileWeight_mul_abs hτ₀ hτ₁]
  refine mul_le_mul_of_nonneg_left ?_ (quantileWeight_nonneg τ ν)
  rw [div_le_iff₀ hκ, mul_comm]
  exact huberLoss_le_mul_abs hκ.le ν

/-- Uniform `κ / 2` approximation bound between `quantileLoss τ` and `quantileHuberLoss τ κ · / κ`
for `0 < κ` and `τ ∈ [0, 1]`. -/
theorem quantileLoss_sub_quantileHuberLoss_div_le {τ κ : ℝ} (hκ : 0 < κ) (hτ₀ : 0 ≤ τ)
    (hτ₁ : τ ≤ 1) (ν : ℝ) : quantileLoss τ ν - quantileHuberLoss τ κ ν / κ ≤ (1 / 2) * κ := by
  have hdiff : quantileLoss τ ν - quantileHuberLoss τ κ ν / κ =
      quantileWeight τ ν * (|ν| - huberLoss κ ν / κ) := by
    rw [quantileLoss_eq_quantileWeight_mul_abs hτ₀ hτ₁, quantileHuberLoss_def]; ring
  rw [hdiff]
  have hcore_nonneg : 0 ≤ |ν| - huberLoss κ ν / κ := by
    rw [sub_nonneg, div_le_iff₀ hκ, mul_comm]; exact huberLoss_le_mul_abs hκ.le ν
  have hcore_le : |ν| - huberLoss κ ν / κ ≤ (1 / 2) * κ := by
    rcases le_or_gt |ν| κ with h | h
    · rw [huberLoss_of_abs_le h, ← sq_abs, sub_le_iff_le_add, ← sub_nonneg]
      have hsq : (1 / 2) * κ + (1 / 2) * |ν| ^ 2 / κ - |ν| = (|ν| - κ) ^ 2 / (2 * κ) := by
        field_simp; ring
      rw [hsq]; positivity
    · rw [huberLoss_of_lt_abs h, mul_div_cancel_left₀ _ hκ.ne']; linarith
  exact (mul_le_mul (quantileWeight_le_one hτ₀ hτ₁ ν) hcore_le hcore_nonneg zero_le_one).trans_eq
    (one_mul _)

/-- As `κ → 0⁺`, `quantileHuberLoss τ κ ν / κ` converges to `quantileLoss τ ν` for `τ ∈ [0, 1]`. -/
theorem tendsto_quantileHuberLoss_div {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (ν : ℝ) :
    Tendsto (fun κ ↦ quantileHuberLoss τ κ ν / κ) (𝓝[>] 0) (𝓝 (quantileLoss τ ν)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun κ : ℝ ↦ quantileLoss τ ν - (1 / 2) * κ)
    (h := fun _ : ℝ ↦ quantileLoss τ ν) ?_ tendsto_const_nhds ?_ ?_
  · have h0 : Tendsto (fun κ : ℝ ↦ quantileLoss τ ν - (1 / 2) * κ) (𝓝 0)
        (𝓝 (quantileLoss τ ν - (1 / 2) * 0)) :=
      tendsto_const_nhds.sub (tendsto_id.const_mul (1 / 2))
    simpa using h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
    linarith [quantileLoss_sub_quantileHuberLoss_div_le hκ hτ₀ hτ₁ ν]
  · filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
    exact quantileHuberLoss_div_le_quantileLoss hκ hτ₀ hτ₁ ν

end AnalyticAndConvexity

/-! ### 3. Population Quantile, Huber M-Estimation, and 1-Wasserstein Optimality -/

section Optimality

private lemma quantileLoss_sub_left_of_lt {τ θ' θ : ℝ} (hlt : θ' < θ) (z : ℝ) :
    quantileLoss τ (z - θ') - quantileLoss τ (z - θ) =
      (θ - θ') * (τ - (Iio θ).indicator (fun _ ↦ (1 : ℝ)) z) +
        (Ico θ' θ).indicator (fun y ↦ y - θ') z := by
  rcases lt_or_ge z θ with hzθ | hzθ
  · rw [indicator_of_mem (hzθ : z ∈ Iio θ), quantileLoss_of_nonpos τ (x := z - θ) (by linarith)]
    rcases lt_or_ge z θ' with hzθ' | hzθ'
    · rw [indicator_of_notMem (fun h : z ∈ Ico θ' θ ↦ hzθ'.not_ge h.1),
        quantileLoss_of_nonpos τ (x := z - θ') (by linarith)]
      ring
    · rw [indicator_of_mem (⟨hzθ', hzθ⟩ : z ∈ Ico θ' θ)]
      rcases hzθ'.eq_or_lt with rfl | hgt'
      · simp; ring
      · rw [quantileLoss_of_pos τ (x := z - θ') (by linarith)]; ring
  · rw [indicator_of_notMem (not_lt.mpr hzθ : z ∉ Iio θ),
      indicator_of_notMem (fun h : z ∈ Ico θ' θ ↦ h.2.not_ge hzθ)]
    rcases hzθ.eq_or_lt with rfl | hgt
    · rw [sub_self, quantileLoss_zero, quantileLoss_of_pos τ (x := θ - θ') (by linarith)]; ring
    · rw [quantileLoss_of_pos τ (x := z - θ') (by linarith),
        quantileLoss_of_pos τ (x := z - θ) (by linarith)]; ring

private lemma integrable_indicator_Ioc_sub (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a ≤ b) : Integrable ((Ioc a b).indicator (fun y ↦ b - y)) μ := by
  have hm : Measurable ((Ioc a b).indicator (fun y : ℝ ↦ b - y)) :=
    (continuous_const.sub continuous_id).measurable.indicator measurableSet_Ioc
  refine (integrable_const (b - a)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ Ioc a b
  · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (by linarith [hz.2])]; linarith [hz.1]
  · rw [indicator_of_notMem hz, norm_zero]; linarith

private lemma integrable_indicator_Ico_sub (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a ≤ b) : Integrable ((Ico a b).indicator (fun y ↦ y - a)) μ := by
  have hm : Measurable ((Ico a b).indicator (fun y : ℝ ↦ y - a)) :=
    (continuous_id.sub continuous_const).measurable.indicator measurableSet_Ico
  refine (integrable_const (b - a)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ Ico a b
  · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (by linarith [hz.1])]; linarith [hz.2]
  · rw [indicator_of_notMem hz, norm_zero]; linarith

private lemma tendsto_measureReal_Ioo_right_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (θ : ℝ) :
    Tendsto (fun n : ℕ ↦ μ.real (Ioo θ (θ + 1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
  let A : ℕ → Set ℝ := fun n ↦ Ioo θ (θ + 1 / ((n : ℝ) + 1))
  have hanti : Antitone A := fun _ _ hmn ↦ Ioo_subset_Ioo_right (by gcongr)
  have hempty : ⋂ n, A n = ∅ := by
    ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false]; intro hx
    have hpos : 0 < x - θ := sub_pos.mpr (hx 0).1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - θ))
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos] at hn
    linarith [(hx n).2, (div_lt_iff₀ hn_pos).mpr (by nlinarith : 1 < (x - θ) * ((n : ℝ) + 1))]
  have ht := tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_Ioo : MeasurableSet (A n)).nullMeasurableSet)
    hanti ⟨0, measure_ne_top μ (A 0)⟩
  rw [hempty, measure_empty] at ht
  simpa [Measure.real, Function.comp_def, A] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

private lemma tendsto_measureReal_Ioo_left_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (θ : ℝ) :
    Tendsto (fun n : ℕ ↦ μ.real (Ioo (θ - 1 / ((n : ℝ) + 1)) θ)) atTop (𝓝 0) := by
  let B : ℕ → Set ℝ := fun n ↦ Ioo (θ - 1 / ((n : ℝ) + 1)) θ
  have hanti : Antitone B := fun _ _ hmn ↦ Ioo_subset_Ioo_left (by gcongr)
  have hempty : ⋂ n, B n = ∅ := by
    ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false]; intro hx
    have hpos : 0 < θ - x := sub_pos.mpr (hx 0).2
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (θ - x))
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos] at hn
    linarith [(hx n).1, (div_lt_iff₀ hn_pos).mpr (by nlinarith : 1 < (θ - x) * ((n : ℝ) + 1))]
  have ht := tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_Ioo : MeasurableSet (B n)).nullMeasurableSet)
    hanti ⟨0, measure_ne_top μ (B 0)⟩
  rw [hempty, measure_empty] at ht
  simpa [Measure.real, Function.comp_def, B] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

/-- **Population quantile risk optimality.** For a probability measure `μ` on `ℝ` with finite first
moment and any level `τ : ℝ`, a scalar `θ` minimizes `θ ↦ ∫ z, quantileLoss τ (z - θ) ∂μ` over
`ℝ` if and only if `μ.real (Iio θ) ≤ τ ∧ τ ≤ μ.real (Iic θ)`. -/
theorem isMinOn_integral_quantileLoss_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ θ : ℝ) :
    IsMinOn (fun t ↦ ∫ z, quantileLoss τ (z - t) ∂μ) univ θ ↔
      μ.real (Iio θ) ≤ τ ∧ τ ≤ μ.real (Iic θ) := by
  have hint_pin (t : ℝ) : Integrable (fun z ↦ quantileLoss τ (z - t)) μ :=
    PaperLib.Statistics.integrable_quantileLoss_sub hint τ t
  have h_right_diff (θ' : ℝ) (hlt : θ < θ') :
      (∫ z, quantileLoss τ (z - θ') ∂μ) - ∫ z, quantileLoss τ (z - θ) ∂μ =
        (θ' - θ) * (μ.real (Iic θ) - τ) +
          ∫ z, (Ioc θ θ').indicator (fun y ↦ θ' - y) z ∂μ := by
    have hknight :=
      PaperLib.Statistics.integral_quantileLoss_sub_sub_quantileLoss_sub hint τ θ θ'
    simp only [id_eq] at hknight
    rw [← integral_sub (hint_pin θ') (hint_pin θ), hknight,
      Set.Ioc_eq_empty (not_lt.mpr hlt.le), Set.indicator_empty, integral_zero, add_zero]
    rfl
  have h_left_diff (θ' : ℝ) (hlt : θ' < θ) :
      (∫ z, quantileLoss τ (z - θ') ∂μ) - ∫ z, quantileLoss τ (z - θ) ∂μ =
        (θ - θ') * (τ - μ.real (Iio θ)) +
          ∫ z, (Ico θ' θ).indicator (fun y ↦ y - θ') z ∂μ := by
    have hind1 : Integrable ((Iio θ).indicator (fun _ : ℝ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iio
    have hlin : Integrable (fun z ↦ (θ - θ') * (τ - (Iio θ).indicator (fun _ ↦ (1 : ℝ)) z)) μ :=
      ((integrable_const τ).sub hind1).const_mul (θ - θ')
    rw [← integral_sub (hint_pin θ') (hint_pin θ), funext (quantileLoss_sub_left_of_lt hlt),
      integral_add hlin (integrable_indicator_Ico_sub μ hlt.le), integral_const_mul,
      integral_sub (integrable_const τ) hind1, integral_indicator_const _ measurableSet_Iio,
      integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul]
  constructor
  · intro hmin
    refine ⟨?_, ?_⟩
    · have hle_n (n : ℕ) : μ.real (Iio θ) - τ ≤ μ.real (Ioo (θ - 1 / ((n : ℝ) + 1)) θ) := by
        set δ : ℝ := 1 / ((n : ℝ) + 1)
        have hδ : 0 < δ := by positivity
        have hlt : θ - δ < θ := sub_lt_self θ hδ
        have hdiff_nonneg : 0 ≤ (∫ z, quantileLoss τ (z - (θ - δ)) ∂μ) -
            ∫ z, quantileLoss τ (z - θ) ∂μ := sub_nonneg.mpr (hmin (mem_univ (θ - δ)))
        rw [h_left_diff (θ - δ) hlt, sub_sub_cancel] at hdiff_nonneg
        have hrem_le : ∫ z, (Ico (θ - δ) θ).indicator (fun y ↦ y - (θ - δ)) z ∂μ ≤
            δ * μ.real (Ioo (θ - δ) θ) := by
          calc
            ∫ z, (Ico (θ - δ) θ).indicator (fun y ↦ y - (θ - δ)) z ∂μ ≤
                ∫ z, (Ioo (θ - δ) θ).indicator (fun _ ↦ δ) z ∂μ := by
              refine integral_mono (integrable_indicator_Ico_sub μ hlt.le)
                ((integrable_const δ).indicator measurableSet_Ioo) fun z ↦ ?_
              by_cases hz : z ∈ Ico (θ - δ) θ
              · rcases hz.1.eq_or_lt with rfl | hstrict
                · simp [indicator]
                · rw [indicator_of_mem hz, indicator_of_mem (⟨hstrict, hz.2⟩ : z ∈ Ioo (θ - δ) θ)]
                  linarith [hz.2]
              · rw [indicator_of_notMem hz,
                  indicator_of_notMem (fun h : z ∈ Ioo (θ - δ) θ ↦ hz ⟨h.1.le, h.2⟩)]
            _ = δ * μ.real (Ioo (θ - δ) θ) := by
              rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, mul_comm]
        nlinarith
      linarith [ge_of_tendsto (tendsto_measureReal_Ioo_left_zero μ θ) (Eventually.of_forall hle_n)]
    · have hle_n (n : ℕ) : τ - μ.real (Iic θ) ≤ μ.real (Ioo θ (θ + 1 / ((n : ℝ) + 1))) := by
        set δ : ℝ := 1 / ((n : ℝ) + 1)
        have hδ : 0 < δ := by positivity
        have hlt : θ < θ + δ := lt_add_of_pos_right θ hδ
        have hdiff_nonneg : 0 ≤ (∫ z, quantileLoss τ (z - (θ + δ)) ∂μ) -
            ∫ z, quantileLoss τ (z - θ) ∂μ := sub_nonneg.mpr (hmin (mem_univ (θ + δ)))
        rw [h_right_diff (θ + δ) hlt, add_sub_cancel_left] at hdiff_nonneg
        have hrem_le : ∫ z, (Ioc θ (θ + δ)).indicator (fun y ↦ θ + δ - y) z ∂μ ≤
            δ * μ.real (Ioo θ (θ + δ)) := by
          calc
            ∫ z, (Ioc θ (θ + δ)).indicator (fun y ↦ θ + δ - y) z ∂μ ≤
                ∫ z, (Ioo θ (θ + δ)).indicator (fun _ ↦ δ) z ∂μ := by
              refine integral_mono (integrable_indicator_Ioc_sub μ hlt.le)
                ((integrable_const δ).indicator measurableSet_Ioo) fun z ↦ ?_
              by_cases hz : z ∈ Ioc θ (θ + δ)
              · rcases hz.2.eq_or_lt with rfl | hstrict
                · simp [indicator]
                · rw [indicator_of_mem hz, indicator_of_mem (⟨hz.1, hstrict⟩ : z ∈ Ioo θ (θ + δ))]
                  linarith [hz.1]
              · rw [indicator_of_notMem hz,
                  indicator_of_notMem (fun h : z ∈ Ioo θ (θ + δ) ↦ hz ⟨h.1, h.2.le⟩)]
            _ = δ * μ.real (Ioo θ (θ + δ)) := by
              rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, mul_comm]
        nlinarith
      linarith [ge_of_tendsto (tendsto_measureReal_Ioo_right_zero μ θ)
        (Eventually.of_forall hle_n)]
  · rintro ⟨hleft, hright⟩ θ' _
    rw [Set.mem_ofPred_eq]
    have hmin := PaperLib.Statistics.integral_quantileLoss_sub_le hint hleft hright θ'
    simpa only [id_eq] using hmin

/-- `μ.quantile τ` minimizes expected `quantileLoss τ` for every `τ ∈ (0, 1)`. -/
theorem isMinOn_integral_quantileLoss_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    IsMinOn (fun θ ↦ ∫ z, quantileLoss τ (z - θ) ∂μ) univ (μ.quantile τ) := by
  intro ϑ _
  rw [Set.mem_ofPred_eq]
  have hmin := PaperLib.Statistics.integral_quantileLoss_sub_quantile_le hint hτ.1 hτ.2 ϑ
  simpa only [Measure.map_id, id_eq] using hmin

/-- Integrability of `z ↦ quantileHuberLoss τ κ (z - θ)` under a probability measure with finite
first moment when `0 ≤ κ` and `τ ∈ [0, 1]`. -/
theorem integrable_quantileHuberLoss_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ κ : ℝ} (hκ : 0 ≤ κ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (θ : ℝ) :
    Integrable (fun z ↦ quantileHuberLoss τ κ (z - θ)) μ := by
  have hcont : Continuous (quantileHuberLoss τ κ) :=
    (differentiable_quantileHuberLoss hκ hτ₀ hτ₁).continuous
  have hmeas : AEStronglyMeasurable (fun z ↦ quantileHuberLoss τ κ (z - θ)) μ :=
    (hcont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  refine ((hint.norm.add (integrable_const |θ|)).const_mul κ).mono' hmeas
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (quantileHuberLoss_nonneg hκ τ (z - θ))]
  exact (quantileHuberLoss_le_mul_abs hκ hτ₀ hτ₁ (z - θ)).trans
    (mul_le_mul_of_nonneg_left ((abs_sub z θ).trans_eq (by simp)) hκ)

/-- Integrability of the score `z ↦ quantileWeight τ (z - θ) * huberDeriv κ (z - θ)` on any
probability space for `0 ≤ κ` and `τ ∈ [0, 1]`. -/
theorem integrable_quantileWeight_mul_huberDeriv_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {τ κ : ℝ} (hκ : 0 ≤ κ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (θ : ℝ) :
    Integrable (fun z ↦ quantileWeight τ (z - θ) * huberDeriv κ (z - θ)) μ := by
  have hmeas : AEStronglyMeasurable
      (fun z ↦ quantileWeight τ (z - θ) * huberDeriv κ (z - θ)) μ :=
    ((continuous_quantileWeight_mul_huberDeriv hκ hτ₀ hτ₁).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  refine (integrable_const κ).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quantileWeight_nonneg τ (z - θ))]
  exact (mul_le_mul (quantileWeight_le_one hτ₀ hτ₁ (z - θ)) (abs_huberDeriv_le hκ (z - θ))
    (abs_nonneg _) zero_le_one).trans_eq (one_mul κ)

/-- **Differentiation under the integral sign for expected quantile Huber risk.** For `0 < κ` and
`τ ∈ [0, 1]`, `θ ↦ ∫ z, quantileHuberLoss τ κ (z - θ) ∂μ` has derivative
`-∫ z, quantileWeight τ (z - θ) * huberDeriv κ (z - θ) ∂μ` at every `θ : ℝ`. -/
theorem hasDerivAt_integral_quantileHuberLoss {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ κ : ℝ} (hκ : 0 < κ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (θ : ℝ) :
    HasDerivAt (fun t ↦ ∫ z, quantileHuberLoss τ κ (z - t) ∂μ)
      (-∫ z, quantileWeight τ (z - θ) * huberDeriv κ (z - θ) ∂μ) θ := by
  let F : ℝ → ℝ → ℝ := fun t z ↦ quantileHuberLoss τ κ (z - t)
  let F' : ℝ → ℝ → ℝ := fun t z ↦ -(quantileWeight τ (z - t) * huberDeriv κ (z - t))
  have hcont : Continuous (quantileHuberLoss τ κ) :=
    (differentiable_quantileHuberLoss hκ.le hτ₀ hτ₁).continuous
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (F := F) (F' := F')
    (s := univ) (bound := fun _ ↦ κ) univ_mem
    (Eventually.of_forall fun t ↦
      (hcont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (integrable_quantileHuberLoss_sub hint hκ.le hτ₀ hτ₁ θ)
    (((continuous_quantileWeight_mul_huberDeriv hκ.le hτ₀ hτ₁).comp
      (continuous_id.sub continuous_const)).neg.aestronglyMeasurable)
    (Eventually.of_forall fun z t _ ↦ by
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (quantileWeight_nonneg τ (z - t))]
      exact (mul_le_mul (quantileWeight_le_one hτ₀ hτ₁ (z - t)) (abs_huberDeriv_le hκ.le (z - t))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul κ))
    (integrable_const κ)
    (Eventually.of_forall fun z t _ ↦ by
      have hd := (hasDerivAt_quantileHuberLoss hκ.le hτ₀ hτ₁ (z - t)).comp t
        ((hasDerivAt_const t z).sub (hasDerivAt_id t))
      dsimp only [F, F']
      convert hd using 2 <;> [rfl; ring])
  simpa only [F, F', integral_neg] using hres.2

/-- Convexity of expected quantile Huber risk `θ ↦ ∫ z, quantileHuberLoss τ κ (z - θ) ∂μ` on `ℝ`. -/
theorem convexOn_integral_quantileHuberLoss {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ κ : ℝ} (hκ : 0 < κ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    ConvexOn ℝ univ (fun θ ↦ ∫ z, quantileHuberLoss τ κ (z - θ) ∂μ) := by
  have hdiff : Differentiable ℝ (fun θ ↦ ∫ z, quantileHuberLoss τ κ (z - θ) ∂μ) :=
    fun θ ↦ (hasDerivAt_integral_quantileHuberLoss hint hκ hτ₀ hτ₁ θ).differentiableAt
  refine Monotone.convexOn_univ_of_deriv hdiff fun t₁ t₂ ht ↦ ?_
  rw [(hasDerivAt_integral_quantileHuberLoss hint hκ hτ₀ hτ₁ t₁).deriv,
    (hasDerivAt_integral_quantileHuberLoss hint hκ hτ₀ hτ₁ t₂).deriv, neg_le_neg_iff]
  exact integral_mono (integrable_quantileWeight_mul_huberDeriv_sub μ hκ.le hτ₀ hτ₁ t₂)
    (integrable_quantileWeight_mul_huberDeriv_sub μ hκ.le hτ₀ hτ₁ t₁)
    fun z ↦ monotone_quantileWeight_mul_huberDeriv hκ.le hτ₀ hτ₁ (by linarith)

/-- **Population quantile Huber M-estimation optimality.** For `0 < κ`, `τ ∈ [0, 1]`, and a
probability measure `μ` with finite first moment, `θ` globally minimizes
`t ↦ ∫ z, quantileHuberLoss τ κ (z - t) ∂μ` if and only if
`∫ z, quantileWeight τ (z - θ) * huberDeriv κ (z - θ) ∂μ = 0`. -/
theorem isMinOn_integral_quantileHuberLoss_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ κ : ℝ} (hκ : 0 < κ) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (θ : ℝ) :
    IsMinOn (fun t ↦ ∫ z, quantileHuberLoss τ κ (z - t) ∂μ) univ θ ↔
      ∫ z, quantileWeight τ (z - θ) * huberDeriv κ (z - θ) ∂μ = 0 := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ z, quantileHuberLoss τ κ (z - t) ∂μ
  have hd := hasDerivAt_integral_quantileHuberLoss hint hκ hτ₀ hτ₁ θ
  constructor
  · intro hmin
    linarith [(hmin.isLocalMin univ_mem).hasDerivAt_eq_zero hd]
  · intro hzero y _
    change Φ θ ≤ Φ y
    have hd0 : HasDerivAt Φ 0 θ := by simpa [Φ, hzero] using hd
    have hconv : ConvexOn ℝ univ Φ := convexOn_integral_quantileHuberLoss hint hκ hτ₀ hτ₁
    rcases lt_trichotomy θ y with hlt | rfl | hgt
    · have hslope := hconv.le_slope_of_hasDerivAt (mem_univ θ) (mem_univ y) hlt hd0
      rw [slope_def_field, div_nonneg_iff] at hslope
      rcases hslope with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    · exact le_rfl
    · have hslope := hconv.slope_le_of_hasDerivAt (mem_univ y) (mem_univ θ) hgt hd0
      rw [slope_def_field, div_nonpos_iff] at hslope
      rcases hslope with ⟨_, hden⟩ | ⟨hnum, _⟩ <;> linarith

private lemma setIntegral_Ioo_abs_monotone_sub_midpoint_le {q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmono : MonotoneOn q (Ioo a b)) (hq : IntegrableOn q (Ioo a b)) (c : ℝ) :
    (∫ u in Ioo a b, |q u - q ((a + b) / 2)|) ≤ ∫ u in Ioo a b, |q u - c| := by
  set m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hm_mem : m ∈ Ioo a b := ⟨ham, hmb⟩
  have hint_abs (r : ℝ) : IntegrableOn (fun u ↦ |q u - r|) (Ioo a b) :=
    (hq.sub (integrableOn_const (hs := by simp [Real.volume_Ioo]))).norm
  rw [← sub_nonpos, ← integral_sub (hint_abs (q m)) (hint_abs c)]
  have hunion : Ioo a m ∪ Ioo m b =ᵐ[volume] Ioo a b := by
    have hsub : Ioo a b \ {m} = Ioo a m ∪ Ioo m b := by
      ext u; simp only [Set.mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
      exact ⟨fun ⟨⟨hau, hub⟩, hum⟩ ↦ (lt_or_gt_of_ne hum).imp (⟨hau, ·⟩) (⟨·, hub⟩),
        fun h ↦ h.elim (fun ⟨hau, hum⟩ ↦ ⟨⟨hau, hum.trans hmb⟩, hum.ne⟩)
          (fun ⟨hmu, hub⟩ ↦ ⟨⟨ham.trans hmu, hub⟩, hmu.ne'⟩)⟩
    rw [← hsub]; exact sdiff_null_ae_eq_self (measure_singleton m)
  have hdisj : Disjoint (Ioo a m) (Ioo m b) :=
    disjoint_left.mpr fun _ hu1 hu2 ↦ (hu1.2.trans hu2.1).false
  have hint_diff : IntegrableOn (fun u ↦ |q u - q m| - |q u - c|) (Ioo a b) :=
    (hint_abs (q m)).sub (hint_abs c)
  have hlen1 : volume.real (Ioo a m) = m - a := by
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr ham.le)]
  have hlen2 : volume.real (Ioo m b) = b - m := by
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hmb.le)]
  rw [← setIntegral_congr_set hunion,
    setIntegral_union hdisj measurableSet_Ioo
      (hint_diff.mono_set (Ioo_subset_Ioo_right hmb.le))
      (hint_diff.mono_set (Ioo_subset_Ioo_left ham.le))]
  rcases le_total (q m) c with hqc | hcq
  · have h1 : ∫ u in Ioo a m, (|q u - q m| - |q u - c|) ≤ ∫ _u in Ioo a m, -(c - q m) := by
      refine setIntegral_mono_on (hint_diff.mono_set (Ioo_subset_Ioo_right hmb.le))
        (integrableOn_const (hs := by simp [Real.volume_Ioo])) measurableSet_Ioo fun u hu ↦ ?_
      have hqu : q u ≤ q m := hmono ⟨hu.1, hu.2.trans hmb⟩ hm_mem hu.2.le
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have h2 : ∫ u in Ioo m b, (|q u - q m| - |q u - c|) ≤ ∫ _u in Ioo m b, (c - q m) := by
      refine setIntegral_mono_on (hint_diff.mono_set (Ioo_subset_Ioo_left ham.le))
        (integrableOn_const (hs := by simp [Real.volume_Ioo])) measurableSet_Ioo fun u _ ↦ ?_
      have htri : |q u - q m| - |q u - c| ≤ |c - q m| := by
        simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using
          abs_sub_abs_le_abs_sub (q u - q m) (q u - c)
      exact htri.trans_eq (abs_of_nonneg (by linarith))
    calc
      (∫ u in Ioo a m, (|q u - q m| - |q u - c|)) + ∫ u in Ioo m b, (|q u - q m| - |q u - c|)
        ≤ (∫ _u in Ioo a m, -(c - q m)) + ∫ _u in Ioo m b, (c - q m) := add_le_add h1 h2
      _ = (m - a) * -(c - q m) + (b - m) * (c - q m) := by
        rw [setIntegral_const, setIntegral_const, hlen1, hlen2, smul_eq_mul, smul_eq_mul]
      _ = 0 := by dsimp [m]; ring
  · have h1 : ∫ u in Ioo a m, (|q u - q m| - |q u - c|) ≤ ∫ _u in Ioo a m, (q m - c) := by
      refine setIntegral_mono_on (hint_diff.mono_set (Ioo_subset_Ioo_right hmb.le))
        (integrableOn_const (hs := by simp [Real.volume_Ioo])) measurableSet_Ioo fun u _ ↦ ?_
      have htri : |q u - q m| - |q u - c| ≤ |q m - c| := by
        simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using
          abs_sub_abs_le_abs_sub (q u - q m) (q u - c)
      exact htri.trans_eq (abs_of_nonneg (by linarith))
    have h2 : ∫ u in Ioo m b, (|q u - q m| - |q u - c|) ≤ ∫ _u in Ioo m b, -(q m - c) := by
      refine setIntegral_mono_on (hint_diff.mono_set (Ioo_subset_Ioo_left ham.le))
        (integrableOn_const (hs := by simp [Real.volume_Ioo])) measurableSet_Ioo fun u hu ↦ ?_
      have hqu : q m ≤ q u := hmono hm_mem ⟨ham.trans hu.1, hu.2⟩ hu.1.le
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    calc
      (∫ u in Ioo a m, (|q u - q m| - |q u - c|)) + ∫ u in Ioo m b, (|q u - q m| - |q u - c|)
        ≤ (∫ _u in Ioo a m, (q m - c)) + ∫ _u in Ioo m b, -(q m - c) := add_le_add h1 h2
      _ = (m - a) * (q m - c) + (b - m) * -(q m - c) := by
        rw [setIntegral_const, setIntegral_const, hlen1, hlen2, smul_eq_mul, smul_eq_mul]
      _ = 0 := by dsimp [m]; ring

private lemma iUnion_Ioc_bins_eq {N : ℕ} [NeZero N] :
    (⋃ i : Fin N, Ioc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ))) = Ioc (0 : ℝ) 1 := by
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  ext u; simp only [mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨i, hu1, hu2⟩
    have h0 : (0 : ℝ) ≤ (i : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg i) hN_real.le
    have h1 : ((i : ℝ) + 1) / (N : ℝ) ≤ 1 :=
      (div_le_one hN_real).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact ⟨h0.trans_lt hu1, hu2.trans h1⟩
  · rintro ⟨hu0, hu1⟩
    have hceil_pos : 1 ≤ ⌈u * (N : ℝ)⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hu0 hN_real)).ne'
    have hceil_le : ⌈u * (N : ℝ)⌉₊ ≤ N := Nat.ceil_le.mpr (by nlinarith)
    let k : ℕ := ⌈u * (N : ℝ)⌉₊ - 1
    have hk_lt : k < N := by omega
    have hk_ceil : k < ⌈u * (N : ℝ)⌉₊ := by omega
    refine ⟨⟨k, hk_lt⟩, (div_lt_iff₀ hN_real).mpr (Nat.lt_ceil.mp hk_ceil), ?_⟩
    rw [le_div_iff₀ hN_real]
    have hk1 : ((k : ℝ) + 1) = (⌈u * (N : ℝ)⌉₊ : ℝ) := by
      exact_mod_cast (by omega : k + 1 = ⌈u * (N : ℝ)⌉₊)
    rw [hk1]; exact Nat.le_ceil _

private lemma pairwise_disjoint_Ioc_bins (N : ℕ) [NeZero N] :
    Pairwise (Function.onFun Disjoint fun i : Fin N ↦
      Ioc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ))) := by
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  intro i j hij
  refine disjoint_left.mpr fun u hui huj ↦ ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : ((i : ℝ) + 1) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) :=
      (div_le_div_iff_of_pos_right hN_real).mpr (by exact_mod_cast Nat.succ_le_of_lt hlt)
    linarith [hui.2, huj.1]
  · have hle : ((j : ℝ) + 1) / (N : ℝ) ≤ (i : ℝ) / (N : ℝ) :=
      (div_le_div_iff_of_pos_right hN_real).mpr (by exact_mod_cast Nat.succ_le_of_lt hgt)
    linarith [huj.2, hui.1]

private lemma setIntegral_Ioo_abs_quantile_sub_piecewise_eq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) {N : ℕ} [NeZero N] (ψ : Fin N → ℝ) :
    ∫ u in Ioo (0 : ℝ) 1,
      |μ.quantile u -
        ∑ i : Fin N, if (i : ℝ) / (N : ℝ) < u ∧ u ≤ ((i : ℝ) + 1) / (N : ℝ) then ψ i else 0| =
      ∑ i : Fin N, ∫ u in Ioo ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)),
        |μ.quantile u - ψ i| := by
  let B : Fin N → Set ℝ := fun i ↦ Ioc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ))
  let step : ℝ → ℝ := fun u ↦
    ∑ i : Fin N, if (i : ℝ) / (N : ℝ) < u ∧ u ≤ ((i : ℝ) + 1) / (N : ℝ) then ψ i else 0
  have hstep_eq : step = fun u ↦ ∑ i : Fin N, (B i).indicator (fun _ ↦ ψ i) u := by
    ext u; simp only [step, B, mem_Ioc, indicator]
  have hq_ioc : IntegrableOn μ.quantile (Ioc (0 : ℝ) 1) :=
    ((μ.integrableOn_quantile_iff).mpr hint).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hstep_ioc : IntegrableOn step (Ioc (0 : ℝ) 1) := by
    rw [hstep_eq]
    have hsum : (fun u ↦ ∑ i : Fin N, (B i).indicator (fun _ ↦ ψ i) u) =
        ∑ i : Fin N, (B i).indicator (fun _ ↦ ψ i) := by
      ext u; exact (Finset.sum_apply u Finset.univ _).symm
    rw [hsum]
    exact Finset.sum_induction _ (fun g ↦ Integrable g (volume.restrict (Ioc (0 : ℝ) 1)))
      (fun _ _ ↦ Integrable.add) (integrable_zero _ _ _) fun i _ ↦
        (integrableOn_const (hs := by simp [Real.volume_Ioc])).indicator measurableSet_Ioc
  have hint_total : IntegrableOn (fun u ↦ |μ.quantile u - step u|) (Ioc (0 : ℝ) 1) :=
    (hq_ioc.sub hstep_ioc).norm
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← iUnion_Ioc_bins_eq (N := N),
    integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_bins N)
      (fun i ↦ hint_total.mono_set (by
        rw [← iUnion_Ioc_bins_eq (N := N)]; exact subset_iUnion B i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstep_on_bin : ∀ u ∈ B i, step u = ψ i := by
    intro u (hu : (i : ℝ) / (N : ℝ) < u ∧ u ≤ ((i : ℝ) + 1) / (N : ℝ))
    simp only [step]
    rw [Finset.sum_eq_single i]
    · simp only [hu, and_self, ↓reduceIte]
    · intro j _ hji
      have hnot : ¬ ((j : ℝ) / (N : ℝ) < u ∧ u ≤ ((j : ℝ) + 1) / (N : ℝ)) := fun hj ↦
        disjoint_left.mp (pairwise_disjoint_Ioc_bins N hji.symm) hu hj
      simp only [hnot, ↓reduceIte]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [setIntegral_congr_fun measurableSet_Ioc (fun u hu ↦ by rw [hstep_on_bin u hu]),
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

/-- **$1$-Wasserstein mid-quantile step optimality.** For any probability measure `μ` on `ℝ` with
finite first moment, `N ≥ 1`, and support vector `ψ : Fin N → ℝ`, the $L^1(0, 1)$ quantile
approximation error `∫ u in Ioo 0 1, |μ.quantile u - stepFun u|` of the uniform step function on
`((i : ℝ) / N, ((i : ℝ) + 1) / N]` is minimized at `ψ_i = μ.quantile (midQuantileLevel N i)`. -/
theorem integral_Ioo_abs_quantile_sub_piecewise_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {N : ℕ} [NeZero N] (ψ : Fin N → ℝ) :
    let optStep (u : ℝ) : ℝ :=
      ∑ i : Fin N,
        if (i : ℝ) / (N : ℝ) < u ∧ u ≤ ((i : ℝ) + 1) / (N : ℝ) then
          μ.quantile (midQuantileLevel N i)
        else 0
    let stepFun (u : ℝ) : ℝ :=
      ∑ i : Fin N, if (i : ℝ) / (N : ℝ) < u ∧ u ≤ ((i : ℝ) + 1) / (N : ℝ) then ψ i else 0
    (∫ u in Ioo (0 : ℝ) 1, |μ.quantile u - optStep u|) ≤
      ∫ u in Ioo (0 : ℝ) 1, |μ.quantile u - stepFun u| := by
  dsimp only
  rw [setIntegral_Ioo_abs_quantile_sub_piecewise_eq hint
      (fun i ↦ μ.quantile (midQuantileLevel N i)),
    setIntegral_Ioo_abs_quantile_sub_piecewise_eq hint ψ]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hab : (i : ℝ) / (N : ℝ) < ((i : ℝ) + 1) / (N : ℝ) := by
    rw [div_lt_div_iff_of_pos_right hN_real]; linarith
  have hsub : Ioo ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) ⊆ Ioo (0 : ℝ) 1 := by
    intro u hu
    have h0 : (0 : ℝ) ≤ (i : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg i) hN_real.le
    have h1 : ((i : ℝ) + 1) / (N : ℝ) ≤ 1 :=
      (div_le_one hN_real).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact ⟨h0.trans_lt hu.1, hu.2.trans_le h1⟩
  rw [midQuantileLevel_eq_avg]
  exact setIntegral_Ioo_abs_monotone_sub_midpoint_le hab
    ((μ.monotoneOn_quantile).mono hsub) (((μ.integrableOn_quantile_iff).mpr hint).mono_set hsub)
    (ψ i)

end Optimality

/-! ### 4. Concrete Asymmetric `Fin 2` Benchmark and Smoothness Contrast Witnesses -/

section ConcreteWitnesses

/-- Non-differentiability of `quantileLoss (1 / 2)` at `0`. -/
theorem not_differentiableAt_quantileLoss_one_half_zero :
    ¬ DifferentiableAt ℝ (quantileLoss (1 / 2)) 0 :=
  not_differentiableAt_quantileLoss_zero (1 / 2)

/-- Everywhere differentiability of `quantileHuberLoss (1 / 2) 1` on `ℝ`. -/
theorem differentiable_quantileHuberLoss_one_half_one :
    Differentiable ℝ (quantileHuberLoss (1 / 2) 1) :=
  differentiable_quantileHuberLoss zero_le_one (by norm_num) (by norm_num)

/-- Smoothness contrast between `quantileLoss (1 / 2)` (non-differentiable at `0`) and
`quantileHuberLoss (1 / 2) 1` (differentiable everywhere on `ℝ`). -/
theorem not_differentiableAt_quantileLoss_and_differentiable_quantileHuberLoss :
    ¬ DifferentiableAt ℝ (quantileLoss (1 / 2)) 0 ∧
      Differentiable ℝ (quantileHuberLoss (1 / 2) 1) :=
  ⟨not_differentiableAt_quantileLoss_one_half_zero, differentiable_quantileHuberLoss_one_half_one⟩

/-- Non-degenerate asymmetric probability mass function on `Fin 2` assigning weight `1 / 3` to `0`
and weight `2 / 3` to `1`. -/
@[expose]
def asymmetricTwoPointPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then (1 / 3 : ℝ≥0∞) else 2 / 3) (by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h12 : (1 : ℝ≥0∞) + 2 = 3 := by exact_mod_cast (rfl : 1 + 2 = 3)
    have h30 : (3 : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : 3 ≠ 0)
    have h3t : (3 : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top 3
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte, h10]
    rw [ENNReal.div_add_div_same, h12]
    exact ENNReal.div_self h30 h3t)

/-- Definitional unfolding of `ProbabilityTheory.asymmetricTwoPointPMF`. -/
theorem asymmetricTwoPointPMF_def :
    asymmetricTwoPointPMF =
      PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then (1 / 3 : ℝ≥0∞) else 2 / 3) (by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h12 : (1 : ℝ≥0∞) + 2 = 3 := by exact_mod_cast (rfl : 1 + 2 = 3)
        have h30 : (3 : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : 3 ≠ 0)
        have h3t : (3 : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top 3
        rw [Fin.sum_univ_two]
        simp only [↓reduceIte, h10]
        rw [ENNReal.div_add_div_same, h12]
        exact ENNReal.div_self h30 h3t) := (rfl)

/-- Concrete asymmetric two-atom real probability law `(1 / 3) • δ_0 + (2 / 3) • δ_3`. -/
@[expose]
def asymmetricTwoPointLaw : Measure ℝ :=
  (asymmetricTwoPointPMF.map (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 3)).toMeasure

/-- Definitional unfolding of `ProbabilityTheory.asymmetricTwoPointLaw`. -/
theorem asymmetricTwoPointLaw_def :
    asymmetricTwoPointLaw =
      (asymmetricTwoPointPMF.map (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 3)).toMeasure := (rfl)

instance instIsProbabilityMeasureAsymmetricTwoPointLaw :
    IsProbabilityMeasure asymmetricTwoPointLaw := by
  rw [asymmetricTwoPointLaw_def]; infer_instance

/-- Explicit Dirac decomposition `asymmetricTwoPointLaw = (1 / 3) • δ_0 + (2 / 3) • δ_3`. -/
theorem asymmetricTwoPointLaw_eq_add_dirac :
    asymmetricTwoPointLaw =
      (1 / 3 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2 / 3 : ℝ≥0∞) • Measure.dirac (3 : ℝ) := by
  ext s hs
  rw [asymmetricTwoPointLaw_def, asymmetricTwoPointPMF_def,
    PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) hs,
    PMF.toMeasure_ofFintype_apply _ _ (measurableSet_preimage (measurable_of_finite _) hs),
    tsum_fintype, Fin.sum_univ_two]
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h3 : (3 : ℝ) ∈ s <;>
    simp [Set.indicator, h0, h3, hs]

private lemma one_third_ne_top : (1 / 3 : ℝ≥0∞) ≠ ∞ :=
  ENNReal.div_ne_top (by norm_num) (by norm_num)

private lemma two_thirds_ne_top : (2 / 3 : ℝ≥0∞) ≠ ∞ :=
  ENNReal.div_ne_top (by norm_num) (by norm_num)

/-- `asymmetricTwoPointLaw` has finite first moment (`Integrable id asymmetricTwoPointLaw`). -/
theorem integrable_id_asymmetricTwoPointLaw : Integrable id asymmetricTwoPointLaw := by
  rw [asymmetricTwoPointLaw_eq_add_dirac]
  exact Integrable.add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure one_third_ne_top)
    ((integrable_dirac eNorm_lt_top).smul_measure two_thirds_ne_top)

private lemma toReal_one_third : (1 / 3 : ℝ≥0∞).toReal = 1 / 3 := by
  rw [ENNReal.toReal_div]; norm_num

private lemma toReal_two_thirds : (2 / 3 : ℝ≥0∞).toReal = 2 / 3 := by
  rw [ENNReal.toReal_div]; norm_num

/-- The expectation of `asymmetricTwoPointLaw` is `2`. -/
theorem integral_asymmetricTwoPointLaw_id : ∫ z, z ∂asymmetricTwoPointLaw = 2 := by
  rw [asymmetricTwoPointLaw_eq_add_dirac,
    integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure one_third_ne_top)
      ((integrable_dirac eNorm_lt_top).smul_measure two_thirds_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, toReal_one_third, toReal_two_thirds]
  norm_num

private lemma asymmetricTwoPointPMF_real_zero :
    asymmetricTwoPointPMF.toMeasure.real {(0 : Fin 2)} = 1 / 3 := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    asymmetricTwoPointPMF_def, PMF.ofFintype_apply]
  simp only [↓reduceIte, toReal_one_third]

/-- At the first `Fin 2` mid-quantile `midQuantileLevel 2 0 = 1 / 4`, the quantile of
`asymmetricTwoPointLaw` equals `0`. -/
theorem asymmetricTwoPointLaw_quantile_midQuantileLevel_zero :
    asymmetricTwoPointLaw.quantile (midQuantileLevel 2 0) = 0 := by
  let label : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 3
  have hmap : asymmetricTwoPointLaw = asymmetricTwoPointPMF.toMeasure.map label := by
    rw [asymmetricTwoPointLaw_def,
      PMF.toMeasure_map label asymmetricTwoPointPMF (measurable_of_finite label)]
  have hmid : midQuantileLevel 2 0 = 1 / 4 := by rw [midQuantileLevel_def]; norm_num
  have hu : (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) 1 := by constructor <;> norm_num
  rw [hmap, hmid, Measure.quantile_map_finite_eq_iff asymmetricTwoPointPMF.toMeasure label hu]
  have hpre_lt : label ⁻¹' Iio (0 : ℝ) = ∅ := by ext i; fin_cases i <;> simp [label]
  have hpre_le : label ⁻¹' Iic (0 : ℝ) = {(0 : Fin 2)} := by ext i; fin_cases i <;> simp [label]
  rw [hpre_lt, measureReal_empty, hpre_le, asymmetricTwoPointPMF_real_zero]
  constructor <;> norm_num

/-- At the second `Fin 2` mid-quantile `midQuantileLevel 2 1 = 3 / 4`, the quantile of
`asymmetricTwoPointLaw` equals `3`. -/
theorem asymmetricTwoPointLaw_quantile_midQuantileLevel_one :
    asymmetricTwoPointLaw.quantile (midQuantileLevel 2 1) = 3 := by
  let label : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 3
  have hmap : asymmetricTwoPointLaw = asymmetricTwoPointPMF.toMeasure.map label := by
    rw [asymmetricTwoPointLaw_def,
      PMF.toMeasure_map label asymmetricTwoPointPMF (measurable_of_finite label)]
  have hmid : midQuantileLevel 2 1 = 3 / 4 := by rw [midQuantileLevel_def]; norm_num
  have hu : (3 / 4 : ℝ) ∈ Ioc (0 : ℝ) 1 := by constructor <;> norm_num
  rw [hmap, hmid, Measure.quantile_map_finite_eq_iff asymmetricTwoPointPMF.toMeasure label hu]
  have hpre_lt : label ⁻¹' Iio (3 : ℝ) = {(0 : Fin 2)} := by ext i; fin_cases i <;> simp [label]
  have hpre_le : label ⁻¹' Iic (3 : ℝ) = univ := by ext i; fin_cases i <;> simp [label]
  rw [hpre_lt, asymmetricTwoPointPMF_real_zero, hpre_le, probReal_univ]
  constructor <;> norm_num

/-- `0` minimizes expected `quantileLoss (midQuantileLevel 2 0)` under `asymmetricTwoPointLaw`
and `3` minimizes expected `quantileLoss (midQuantileLevel 2 1)`. -/
theorem isMinOn_integral_quantileLoss_asymmetricTwoPointLaw :
    IsMinOn (fun θ ↦ ∫ z, quantileLoss (midQuantileLevel 2 0) (z - θ) ∂asymmetricTwoPointLaw)
      univ 0 ∧
    IsMinOn (fun θ ↦ ∫ z, quantileLoss (midQuantileLevel 2 1) (z - θ) ∂asymmetricTwoPointLaw)
      univ 3 := by
  refine ⟨?_, ?_⟩
  · rw [← asymmetricTwoPointLaw_quantile_midQuantileLevel_zero]
    exact isMinOn_integral_quantileLoss_quantile integrable_id_asymmetricTwoPointLaw
      (midQuantileLevel_mem_Ioo 2 0)
  · rw [← asymmetricTwoPointLaw_quantile_midQuantileLevel_one]
    exact isMinOn_integral_quantileLoss_quantile integrable_id_asymmetricTwoPointLaw
      (midQuantileLevel_mem_Ioo 2 1)

/-- The optimal `Fin 2` uniform mid-quantile mixture of `asymmetricTwoPointLaw` has mean `3 / 2`,
strictly separated from the true mean `2` of `asymmetricTwoPointLaw`. -/
theorem integral_uniformQuantilePMF_asymmetricTwoPointLaw_ne_mean :
    ∫ x, x ∂(uniformQuantilePMF
        (fun i : Fin 2 ↦ asymmetricTwoPointLaw.quantile (midQuantileLevel 2 i))).toMeasure =
      3 / 2 ∧
    ∫ x, x ∂(uniformQuantilePMF
        (fun i : Fin 2 ↦ asymmetricTwoPointLaw.quantile (midQuantileLevel 2 i))).toMeasure ≠
      ∫ z, z ∂asymmetricTwoPointLaw := by
  have hmean :
      ∫ x, x ∂(uniformQuantilePMF
          (fun i : Fin 2 ↦ asymmetricTwoPointLaw.quantile (midQuantileLevel 2 i))).toMeasure =
        3 / 2 := by
    rw [integral_uniformQuantilePMF_id, Fin.sum_univ_two,
      asymmetricTwoPointLaw_quantile_midQuantileLevel_zero,
      asymmetricTwoPointLaw_quantile_midQuantileLevel_one]
    norm_num
  exact ⟨hmean, by rw [hmean, integral_asymmetricTwoPointLaw_id]; norm_num⟩

/-- On `asymmetricTwoPointLaw`, `θ = 5 / 2` (strictly between the mean `2` and median `3`) globally
minimizes `θ ↦ ∫ z, quantileHuberLoss (1 / 2) 1 (z - θ) ∂asymmetricTwoPointLaw`. -/
theorem isMinOn_integral_quantileHuberLoss_asymmetricTwoPointLaw :
    IsMinOn (fun θ ↦ ∫ z, quantileHuberLoss (1 / 2) 1 (z - θ) ∂asymmetricTwoPointLaw)
      univ (5 / 2) := by
  have hf_int (a : ℝ) (c : ℝ≥0∞) (hc : c ≠ ∞) :
      Integrable (fun z ↦ quantileWeight (1 / 2) (z - 5 / 2) * huberDeriv 1 (z - 5 / 2))
        (c • Measure.dirac a) :=
    (integrable_dirac eNorm_lt_top).smul_measure hc
  rw [isMinOn_integral_quantileHuberLoss_iff integrable_id_asymmetricTwoPointLaw
    zero_lt_one (by norm_num) (by norm_num), asymmetricTwoPointLaw_eq_add_dirac,
    integral_add_measure (hf_int 0 _ one_third_ne_top) (hf_int 3 _ two_thirds_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, toReal_one_third, toReal_two_thirds,
    quantileWeight_one_half, quantileWeight_one_half,
    huberDeriv_of_le_neg zero_le_one (by norm_num : (0 : ℝ) - 5 / 2 ≤ -1),
    huberDeriv_of_abs_le (by norm_num : |(3 : ℝ) - 5 / 2| ≤ 1)]
  norm_num

end ConcreteWitnesses

end ProbabilityTheory
