/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module


public import TauCeti.Probability.Distributions.Gaussian.Sum.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Linear Combinations, Maxima, and Tail Monotonicity of Independent Gaussians

Distributional calculus for linear combinations, pairwise extrema, and positivity tail
probabilities of independent real Gaussian random variables `gaussianReal m v`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For independent real Gaussian variables `X ~ gaussianReal m₁ v₁` and `Y ~ gaussianReal m₂ v₂`,
binary and finite weighted linear combinations remain Gaussian with linearly combined means and
square-weighted variances (`IndepFun.hasLaw_sub_gaussianReal`,
`IndepFun.hasLaw_add_mul_gaussianReal`, and upstream
`ProbabilityTheory.iIndepFun.hasLaw_sum_mul_gaussianReal`). Combining the pointwise identity
`max x y = (x + y + |x - y|) / 2` with the half-normal first moment
`TauCeti.Probability.integral_abs_gaussianReal` yields exact expectations of `max X Y` and
`min X Y`, specializing to `m + √((v₁ + v₂) / (2 * π))` and `m - √((v₁ + v₂) / (2 * π))` when
`m₁ = m₂ = m`, to `m + √(v / π)` when `v₁ = v₂ = v`, and to `1 / √π` in the standard Gaussian
case.

For non-degenerate linear combinations, `P.real {ω | 0 < a * X ω + b * Y ω}` equals the standard
normal cumulative distribution function `cdf (gaussianReal 0 1)` evaluated at the signal-to-noise
ratio `(a * m₁ + b * m₂) / √(a ^ 2 * v₁ + b ^ 2 * v₂)`. When `X, Y ~ gaussianReal m v` with
`0 < m` and `0 < v`, the ratio `c * (1 + t) / √(1 + t ^ 2)` (with `c = m / √v > 0`) increases
strictly on `Set.Icc 0 1` and decreases strictly on `Set.Ici 1`, so
`t ↦ P.real {ω | 0 < X ω + t * Y ω}` is strictly monotone on `Set.Icc 0 1` and strictly antitone
on `Set.Ici 1`.

## Main results

* `ProbabilityTheory.IndepFun.hasLaw_sub_gaussianReal`,
  `ProbabilityTheory.IndepFun.hasLaw_add_mul_gaussianReal`: laws of independent differences and
  binary linear combinations of real Gaussian random variables.
* `ProbabilityTheory.HasLaw.integrable_max_gaussianReal`,
  `ProbabilityTheory.HasLaw.integrable_min_gaussianReal`: Bochner integrability of pairwise
  maxima and minima of real Gaussian random variables.
* `ProbabilityTheory.IndepFun.integral_max_gaussianReal_eq_half_add_integral_abs`,
  `ProbabilityTheory.IndepFun.integral_max_gaussianReal_of_mean_eq`,
  `ProbabilityTheory.IndepFun.integral_max_gaussianReal_same`,
  `ProbabilityTheory.IndepFun.integral_max_stdGaussian`,
  `ProbabilityTheory.IndepFun.integral_min_gaussianReal_of_mean_eq`: exact expectations of
  `max X Y` and `min X Y` for independent real Gaussians.
* `ProbabilityTheory.IndepFun.measureReal_pos_add_mul_gaussianReal`: standard Gaussian CDF formula
  for `P.real {ω | 0 < a * X ω + b * Y ω}`.
* `ProbabilityTheory.strictMonoOn_cdf_one_add_div_sqrt_one_add_sq`,
  `ProbabilityTheory.strictAntiOn_cdf_one_add_div_sqrt_one_add_sq`: strict monotonicity on
  `Set.Icc 0 1` and strict antitonicity on `Set.Ici 1` of
  `t ↦ cdf (gaussianReal 0 1) (c * (1 + t) / √(1 + t ^ 2))` for `0 < c`.
* `ProbabilityTheory.IndepFun.strictMonoOn_measureReal_pos_add_smul_gaussianReal`,
  `ProbabilityTheory.IndepFun.strictAntiOn_measureReal_pos_add_smul_gaussianReal_Ici`: strict
  monotonicity on `Set.Icc 0 1` and strict antitonicity on `Set.Ici 1` of
  `t ↦ P.real {ω | 0 < X ω + t * Y ω}` when `0 < m` and `0 < v`.
* `ProbabilityTheory.exists_indepFun_integral_max_stdGaussian`,
  `ProbabilityTheory.integral_max_pi_stdGaussian`,
  `ProbabilityTheory.strictMonoOn_measureReal_pos_add_smul_pi_gaussianReal`,
  `ProbabilityTheory.integral_max_diag_pi_stdGaussian_ne`,
  `ProbabilityTheory.measureReal_pos_add_two_lt_one_pi_gaussianReal`,
  `ProbabilityTheory.measureReal_pos_add_smul_pi_gaussianReal`: positive non-vacuity and negative
  sharpness witnesses on `Fin 2 → ℝ` with `Measure.pi`.

## References

* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), 3rd ed., Probability
  Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 3 & Ch. 5,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* N. L. Johnson, S. Kotz, and N. Balakrishnan, *Continuous Univariate Distributions, Vol. 1*,
  2nd ed., John Wiley & Sons, Inc., New York, 1994, Ch. 13, ISBN 0-471-58495-9.
* Zeming Wei, Yiwen Guo, Yisen Wang, *Identifying and Understanding Cross-Class Features in
  Adversarial Training*, arXiv:2506.05032 (2025) (source licensed under CC BY 4.0).

## Tags

Gaussian distribution, normal distribution, linear combinations, order statistics,
expected maximum, tail probability
-/

public section

open MeasureTheory Real
open scoped BigOperators NNReal

namespace ProbabilityTheory

/-! ### Linear combinations of independent real Gaussians -/

section LinearCombinations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {m₁ m₂ : ℝ}
  {v₁ v₂ : ℝ≥0}

/-- The difference `X - Y` of two independent real Gaussian random variables with laws
`gaussianReal m₁ v₁` and `gaussianReal m₂ v₂` has law `gaussianReal (m₁ - m₂) (v₁ + v₂)`. -/
theorem IndepFun.hasLaw_sub_gaussianReal
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P) :
    HasLaw (X - Y) (gaussianReal (m₁ - m₂) (v₁ + v₂)) P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hnegY : HasLaw (-Y) (gaussianReal (-m₂) v₂) P := gaussianReal_neg hY
  have hadd : HasLaw (X + (-Y)) (gaussianReal (m₁ + (-m₂)) (v₁ + v₂)) P := by
    rw [← gaussianReal_conv_gaussianReal]
    exact hXY.neg_right.hasLaw_add hX hnegY
  simpa only [sub_eq_add_neg] using hadd

/-- A binary linear combination `ω ↦ a * X ω + b * Y ω` of two independent real Gaussian random
variables with laws `gaussianReal m₁ v₁` and `gaussianReal m₂ v₂` has law
`gaussianReal (a * m₁ + b * m₂) (⟨a ^ 2, sq_nonneg a⟩ * v₁ + ⟨b ^ 2, sq_nonneg b⟩ * v₂)`. -/
theorem IndepFun.hasLaw_add_mul_gaussianReal
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P)
    (a b : ℝ) :
    HasLaw (fun ω ↦ a * X ω + b * Y ω)
      (gaussianReal (a * m₁ + b * m₂) (⟨a ^ 2, sq_nonneg a⟩ * v₁ + ⟨b ^ 2, sq_nonneg b⟩ * v₂))
      P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hXa : HasLaw (fun ω ↦ a * X ω) (gaussianReal (a * m₁) (⟨a ^ 2, sq_nonneg a⟩ * v₁)) P :=
    gaussianReal_const_mul hX a
  have hYb : HasLaw (fun ω ↦ b * Y ω) (gaussianReal (b * m₂) (⟨b ^ 2, sq_nonneg b⟩ * v₂)) P :=
    gaussianReal_const_mul hY b
  have hind : IndepFun (fun ω ↦ a * X ω) (fun ω ↦ b * Y ω) P :=
    hXY.comp (measurable_const_mul a) (measurable_const_mul b)
  rw [← gaussianReal_conv_gaussianReal]
  exact hind.hasLaw_add hXa hYb

end LinearCombinations

/-! ### Integrability and expectations of pairwise Gaussian extrema -/

section ExtremaExpectations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {m m₁ m₂ : ℝ}
  {v v₁ v₂ : ℝ≥0}

private lemma hasLaw_integrable_gaussianReal
    (hX : HasLaw X (gaussianReal m v) P) : Integrable X P :=
  hX.integrable ((memLp_id_gaussianReal' (μ := m) (v := v) 1 (by simp)).integrable le_rfl)

/-- The pointwise maximum `ω ↦ max (X ω) (Y ω)` of two real Gaussian random variables is Bochner
integrable (without assuming independence). -/
theorem HasLaw.integrable_max_gaussianReal
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P) :
    Integrable (fun ω ↦ max (X ω) (Y ω)) P :=
  (hasLaw_integrable_gaussianReal hX).sup (hasLaw_integrable_gaussianReal hY)

/-- The pointwise minimum `ω ↦ min (X ω) (Y ω)` of two real Gaussian random variables is Bochner
integrable (without assuming independence). -/
theorem HasLaw.integrable_min_gaussianReal
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P) :
    Integrable (fun ω ↦ min (X ω) (Y ω)) P :=
  (hasLaw_integrable_gaussianReal hX).inf (hasLaw_integrable_gaussianReal hY)

private lemma max_eq_half_add_abs (x y : ℝ) : max x y = (x + y + |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Expectation of the maximum of two independent real Gaussian random variables `X` and `Y` in
terms of the first absolute moment of `X - Y ~ gaussianReal (m₁ - m₂) (v₁ + v₂)`:
`∫ ω, max (X ω) (Y ω) ∂P = (m₁ + m₂ + ∫ z, |z| ∂gaussianReal (m₁ - m₂) (v₁ + v₂)) / 2`. -/
theorem IndepFun.integral_max_gaussianReal_eq_half_add_integral_abs
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P) :
    ∫ ω, max (X ω) (Y ω) ∂P =
      (m₁ + m₂ + ∫ z, |z| ∂gaussianReal (m₁ - m₂) (v₁ + v₂)) / 2 := by
  have hXi : Integrable X P := hasLaw_integrable_gaussianReal hX
  have hYi : Integrable Y P := hasLaw_integrable_gaussianReal hY
  have hadd_int : Integrable (fun ω ↦ X ω + Y ω) P := hXi.add hYi
  have habs_int : Integrable (fun ω ↦ |X ω - Y ω|) P := (hXi.sub hYi).abs
  have hsub : HasLaw (X - Y) (gaussianReal (m₁ - m₂) (v₁ + v₂)) P :=
    hXY.hasLaw_sub_gaussianReal hX hY
  have hpoint : (fun ω ↦ max (X ω) (Y ω)) = fun ω ↦ (X ω + Y ω + |X ω - Y ω|) / 2 :=
    funext fun ω ↦ max_eq_half_add_abs (X ω) (Y ω)
  have habs : ∫ ω, |X ω - Y ω| ∂P = ∫ z, |z| ∂gaussianReal (m₁ - m₂) (v₁ + v₂) := by
    simpa only [Function.comp_apply, Pi.sub_apply] using
      hsub.integral_comp continuous_abs.aestronglyMeasurable
  rw [hpoint, integral_div, integral_add hadd_int habs_int, integral_add hXi hYi,
    hX.integral_eq, hY.integral_eq, integral_id_gaussianReal, integral_id_gaussianReal, habs]

/-- Expectation of the maximum of two independent real Gaussian random variables with equal mean
`m`: `∫ ω, max (X ω) (Y ω) ∂P = m + √(((v₁ : ℝ) + v₂) / (2 * π))`. -/
theorem IndepFun.integral_max_gaussianReal_of_mean_eq
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m v₁) P) (hY : HasLaw Y (gaussianReal m v₂) P) :
    ∫ ω, max (X ω) (Y ω) ∂P = m + √(((v₁ : ℝ) + v₂) / (2 * π)) := by
  rw [hXY.integral_max_gaussianReal_eq_half_add_integral_abs hX hY, sub_self,
    TauCeti.Probability.integral_abs_gaussianReal (v₁ + v₂)]
  have hsqrt : √(2 * ((v₁ + v₂ : ℝ≥0) : ℝ) / π) / 2 = √(((v₁ : ℝ) + v₂) / (2 * π)) := by
    rw [show (2 : ℝ) * ((v₁ + v₂ : ℝ≥0) : ℝ) / π = 2 ^ 2 * (((v₁ : ℝ) + v₂) / (2 * π)) by
      simp only [NNReal.coe_add]; ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  rw [add_div, hsqrt]
  ring

/-- Expectation of the maximum of two independent identically distributed real Gaussian random
variables with common mean `m` and variance `v`: `∫ ω, max (X ω) (Y ω) ∂P = m + √((v : ℝ) / π)`.
-/
theorem IndepFun.integral_max_gaussianReal_same
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m v) P) (hY : HasLaw Y (gaussianReal m v) P) :
    ∫ ω, max (X ω) (Y ω) ∂P = m + √((v : ℝ) / π) := by
  rw [hXY.integral_max_gaussianReal_of_mean_eq hX hY]
  congr 2
  ring

/-- Expectation of the maximum of two independent standard Gaussian random variables is `1 / √π`.
-/
theorem IndepFun.integral_max_stdGaussian
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    ∫ ω, max (X ω) (Y ω) ∂P = 1 / √π := by
  rw [hXY.integral_max_gaussianReal_same hX hY, NNReal.coe_one, zero_add,
    Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Expectation of the minimum of two independent real Gaussian random variables with equal mean
`m`: `∫ ω, min (X ω) (Y ω) ∂P = m - √(((v₁ : ℝ) + v₂) / (2 * π))`. -/
theorem IndepFun.integral_min_gaussianReal_of_mean_eq
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m v₁) P) (hY : HasLaw Y (gaussianReal m v₂) P) :
    ∫ ω, min (X ω) (Y ω) ∂P = m - √(((v₁ : ℝ) + v₂) / (2 * π)) := by
  have hXi : Integrable X P := hasLaw_integrable_gaussianReal hX
  have hYi : Integrable Y P := hasLaw_integrable_gaussianReal hY
  have hadd_int : Integrable (fun ω ↦ X ω + Y ω) P := hXi.add hYi
  have hmax : Integrable (fun ω ↦ max (X ω) (Y ω)) P := hX.integrable_max_gaussianReal hY
  have hpoint : (fun ω ↦ min (X ω) (Y ω)) = fun ω ↦ X ω + Y ω - max (X ω) (Y ω) :=
    funext fun ω ↦ eq_sub_of_add_eq' (max_add_min (X ω) (Y ω))
  rw [hpoint, integral_sub hadd_int hmax, integral_add hXi hYi, hX.integral_eq,
    hY.integral_eq, integral_id_gaussianReal, integral_id_gaussianReal,
    hXY.integral_max_gaussianReal_of_mean_eq hX hY]
  ring

end ExtremaExpectations

/-! ### Positivity tail probabilities and ratio monotonicity -/

section TailMonotonicity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {m₁ m₂ : ℝ}
  {v₁ v₂ : ℝ≥0}

/-- For independent real Gaussian random variables `X ~ gaussianReal m₁ v₁` and
`Y ~ gaussianReal m₂ v₂`, if the combined variance `⟨a ^ 2, _⟩ * v₁ + ⟨b ^ 2, _⟩ * v₂` is
nonzero, then `P.real {ω | 0 < a * X ω + b * Y ω}` equals the standard normal CDF at
`(a * m₁ + b * m₂) / √(a ^ 2 * (v₁ : ℝ) + b ^ 2 * (v₂ : ℝ))`. -/
theorem IndepFun.measureReal_pos_add_mul_gaussianReal
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P)
    (a b : ℝ)
    (hv : NNReal.mk (a ^ 2) (sq_nonneg a) * v₁ + NNReal.mk (b ^ 2) (sq_nonneg b) * v₂ ≠ 0) :
    P.real {ω | 0 < a * X ω + b * Y ω} =
      cdf (gaussianReal 0 1) ((a * m₁ + b * m₂) / √(a ^ 2 * (v₁ : ℝ) + b ^ 2 * (v₂ : ℝ))) := by
  have hZ : HasLaw (fun ω ↦ a * X ω + b * Y ω)
      (gaussianReal (a * m₁ + b * m₂)
        (NNReal.mk (a ^ 2) (sq_nonneg a) * v₁ + NNReal.mk (b ^ 2) (sq_nonneg b) * v₂))
      P :=
    hXY.hasLaw_add_mul_gaussianReal hX hY a b
  rw [hZ.measureReal_eq (p := fun z : ℝ ↦ 0 < z) measurableSet_Ioi,
    show {z : ℝ | 0 < z} = Set.Ioi 0 from rfl,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hv 0, sub_zero]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]

private lemma ratio_sq_sub_ratio_sq (s t : ℝ) :
    (1 + t) ^ 2 * (1 + s ^ 2) - (1 + s) ^ 2 * (1 + t ^ 2) = 2 * (t - s) * (1 - s * t) := by
  ring

private lemma ratio_lt_ratio_iff {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (1 + s) / √(1 + s ^ 2) < (1 + t) / √(1 + t ^ 2) ↔ 0 < 2 * (t - s) * (1 - s * t) := by
  have hs1 : 0 ≤ (1 + s) / √(1 + s ^ 2) := by positivity
  have ht1 : 0 ≤ (1 + t) / √(1 + t ^ 2) := by positivity
  have hs2 : 0 < 1 + s ^ 2 := by positivity
  have ht2 : 0 < 1 + t ^ 2 := by positivity
  rw [← sq_lt_sq₀ hs1 ht1, div_pow, div_pow, Real.sq_sqrt hs2.le, Real.sq_sqrt ht2.le,
    div_lt_div_iff₀ hs2 ht2, ← sub_pos, ratio_sq_sub_ratio_sq]

/-- For `0 < c`, the map `t ↦ cdf (gaussianReal 0 1) (c * (1 + t) / √(1 + t ^ 2))` is strictly
increasing on `Set.Icc 0 1`. -/
theorem strictMonoOn_cdf_one_add_div_sqrt_one_add_sq {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun t : ℝ ↦ cdf (gaussianReal 0 1) (c * (1 + t) / √(1 + t ^ 2)))
      (Set.Icc 0 1) := by
  intro s hs t ht hst
  have hcdf : StrictMono (cdf (gaussianReal 0 1)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  refine hcdf ?_
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_lt_mul_of_pos_left ?_ hc
  rw [ratio_lt_ratio_iff hs.1 ht.1]
  have hst_prod : s * t < 1 := by
    have hs_lt : s < 1 := hst.trans_le ht.2
    exact (mul_le_of_le_one_right hs.1 ht.2).trans_lt hs_lt
  exact mul_pos (mul_pos two_pos (sub_pos.mpr hst)) (sub_pos.mpr hst_prod)

/-- For `0 < c`, the map `t ↦ cdf (gaussianReal 0 1) (c * (1 + t) / √(1 + t ^ 2))` is strictly
decreasing on `Set.Ici 1`. -/
theorem strictAntiOn_cdf_one_add_div_sqrt_one_add_sq {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (fun t : ℝ ↦ cdf (gaussianReal 0 1) (c * (1 + t) / √(1 + t ^ 2)))
      (Set.Ici 1) := by
  intro s hs t ht hst
  have hcdf : StrictMono (cdf (gaussianReal 0 1)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  refine hcdf ?_
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_lt_mul_of_pos_left ?_ hc
  rw [ratio_lt_ratio_iff (zero_le_one.trans ht) (zero_le_one.trans hs)]
  have hs_le : 1 ≤ s := Set.mem_Ici.mp hs
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_le
  have h1 : 1 * s < t * s := mul_lt_mul_of_pos_right (hs_le.trans_lt hst) hs_pos
  have hts_prod : 1 < t * s := by linarith
  have hneg : 2 * (s - t) < 0 := by linarith
  have hprod_neg : 1 - t * s < 0 := by linarith
  exact mul_pos_of_neg_of_neg hneg hprod_neg

private lemma indepFun_measureReal_pos_add_smul_eq
    (hXY : IndepFun X Y P) {m : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hX : HasLaw X (gaussianReal m v) P) (hY : HasLaw Y (gaussianReal m v) P) (t : ℝ) :
    P.real {ω | 0 < X ω + t * Y ω} =
      cdf (gaussianReal 0 1) ((m / √(v : ℝ)) * (1 + t) / √(1 + t ^ 2)) := by
  have hv_ne :
      NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) * v + NNReal.mk (t ^ 2) (sq_nonneg t) * v ≠ 0 := by
    have h1v : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) * v = v := by ext; simp
    intro heq
    have hle : v ≤ 0 := by
      calc
        v = NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) * v := h1v.symm
        _ ≤ NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) * v + NNReal.mk (t ^ 2) (sq_nonneg t) * v :=
          le_self_add
        _ = 0 := heq
    exact hv.not_ge hle
  have hmeas := hXY.measureReal_pos_add_mul_gaussianReal hX hY 1 t hv_ne
  simp only [one_mul, one_pow] at hmeas
  rw [hmeas]
  congr 1
  have hv_nonneg : (0 : ℝ) ≤ v := v.val_nonneg
  rw [show (v : ℝ) + t ^ 2 * (v : ℝ) = (v : ℝ) * (1 + t ^ 2) by ring,
    Real.sqrt_mul hv_nonneg]
  ring

/-- For independent identically distributed real Gaussian random variables `X, Y ~ gaussianReal m v`
with positive mean `0 < m` and positive variance `0 < v`, the positivity probability
`t ↦ P.real {ω | 0 < X ω + t * Y ω}` is strictly increasing on `Set.Icc 0 1`. -/
theorem IndepFun.strictMonoOn_measureReal_pos_add_smul_gaussianReal
    (hXY : IndepFun X Y P) {m : ℝ} {v : ℝ≥0} (hm : 0 < m) (hv : 0 < v)
    (hX : HasLaw X (gaussianReal m v) P) (hY : HasLaw Y (gaussianReal m v) P) :
    StrictMonoOn (fun t : ℝ ↦ P.real {ω | 0 < X ω + t * Y ω}) (Set.Icc 0 1) := by
  have hfun : (fun t : ℝ ↦ P.real {ω | 0 < X ω + t * Y ω}) =
      fun t : ℝ ↦ cdf (gaussianReal 0 1) ((m / √(v : ℝ)) * (1 + t) / √(1 + t ^ 2)) :=
    funext (indepFun_measureReal_pos_add_smul_eq hXY hv hX hY)
  rw [hfun]
  have hc : 0 < m / √(v : ℝ) := div_pos hm (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv))
  exact strictMonoOn_cdf_one_add_div_sqrt_one_add_sq hc

/-- For independent identically distributed real Gaussian random variables `X, Y ~ gaussianReal m v`
with positive mean `0 < m` and positive variance `0 < v`, the positivity probability
`t ↦ P.real {ω | 0 < X ω + t * Y ω}` is strictly decreasing on `Set.Ici 1`. -/
theorem IndepFun.strictAntiOn_measureReal_pos_add_smul_gaussianReal_Ici
    (hXY : IndepFun X Y P) {m : ℝ} {v : ℝ≥0} (hm : 0 < m) (hv : 0 < v)
    (hX : HasLaw X (gaussianReal m v) P) (hY : HasLaw Y (gaussianReal m v) P) :
    StrictAntiOn (fun t : ℝ ↦ P.real {ω | 0 < X ω + t * Y ω}) (Set.Ici 1) := by
  have hfun : (fun t : ℝ ↦ P.real {ω | 0 < X ω + t * Y ω}) =
      fun t : ℝ ↦ cdf (gaussianReal 0 1) ((m / √(v : ℝ)) * (1 + t) / √(1 + t ^ 2)) :=
    funext (indepFun_measureReal_pos_add_smul_eq hXY hv hX hY)
  rw [hfun]
  have hc : 0 < m / √(v : ℝ) := div_pos hm (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv))
  exact strictAntiOn_cdf_one_add_div_sqrt_one_add_sq hc

end TailMonotonicity

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma pi_gaussianReal_coord_indepFun (m : ℝ) (v : ℝ≥0) :
    IndepFun (fun ω : Fin 2 → ℝ ↦ ω 0) (fun ω : Fin 2 → ℝ ↦ ω 1)
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal m v) := by
  have hind : iIndepFun (fun i (ω : Fin 2 → ℝ) ↦ ω i)
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal m v) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  exact hind.indepFun (by decide : (0 : Fin 2) ≠ 1)

private lemma pi_gaussianReal_coord_hasLaw (m : ℝ) (v : ℝ≥0) (i : Fin 2) :
    HasLaw (fun ω : Fin 2 → ℝ ↦ ω i) (gaussianReal m v)
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal m v) :=
  (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal m v) i).hasLaw

/-- Positive non-vacuity witness on `Fin 2 → ℝ` with `Measure.pi`: the coordinate projections
under `Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1` satisfy `IndepFun`, have standard Gaussian
laws, and have expected maximum `1 / √π`. -/
theorem integral_max_pi_stdGaussian :
    ∫ ω : Fin 2 → ℝ, max (ω 0) (ω 1) ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
      1 / √π :=
  (pi_gaussianReal_coord_indepFun 0 1).integral_max_stdGaussian
    (pi_gaussianReal_coord_hasLaw 0 1 0) (pi_gaussianReal_coord_hasLaw 0 1 1)

/-- Existential non-vacuity witness for `IndepFun.integral_max_stdGaussian` realized on
`Fin 2 → ℝ` with `Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1`. -/
theorem exists_indepFun_integral_max_stdGaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
      IsProbabilityMeasure P ∧ IndepFun X Y P ∧
      HasLaw X (gaussianReal 0 1) P ∧ HasLaw Y (gaussianReal 0 1) P ∧
      ∫ ω, max (X ω) (Y ω) ∂P = 1 / √π :=
  ⟨Fin 2 → ℝ, inferInstance, Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1,
    fun ω ↦ ω 0, fun ω ↦ ω 1, inferInstance, pi_gaussianReal_coord_indepFun 0 1,
    pi_gaussianReal_coord_hasLaw 0 1 0, pi_gaussianReal_coord_hasLaw 0 1 1,
    integral_max_pi_stdGaussian⟩

/-- Positive non-vacuity witness on `Fin 2 → ℝ` with `Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1`:
`t ↦ P.real {ω | 0 < ω 0 + t * ω 1}` is strictly increasing on `Set.Icc 0 1` and strictly
decreasing on `Set.Ici 1`. -/
theorem strictMonoOn_measureReal_pos_add_smul_pi_gaussianReal :
    StrictMonoOn
      (fun t : ℝ ↦
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1).real {ω | 0 < ω 0 + t * ω 1})
      (Set.Icc 0 1) ∧
    StrictAntiOn
      (fun t : ℝ ↦
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1).real {ω | 0 < ω 0 + t * ω 1})
      (Set.Ici 1) :=
  ⟨(pi_gaussianReal_coord_indepFun 1 1).strictMonoOn_measureReal_pos_add_smul_gaussianReal
    one_pos one_pos (pi_gaussianReal_coord_hasLaw 1 1 0) (pi_gaussianReal_coord_hasLaw 1 1 1),
   (pi_gaussianReal_coord_indepFun 1 1).strictAntiOn_measureReal_pos_add_smul_gaussianReal_Ici
    one_pos one_pos (pi_gaussianReal_coord_hasLaw 1 1 0) (pi_gaussianReal_coord_hasLaw 1 1 1)⟩

/-- Dependent counterexample on `Fin 2 → ℝ` with `Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1`:
taking identical standard Gaussian coordinates `X = Y = fun ω ↦ ω 0` yields
`∫ ω, max (X ω) (X ω) ∂P = 0 ≠ 1 / √π` and refutes independence. -/
theorem integral_max_diag_pi_stdGaussian_ne :
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let X : (Fin 2 → ℝ) → ℝ := fun ω ↦ ω 0
    HasLaw X (gaussianReal 0 1) P ∧
    ∫ ω, max (X ω) (X ω) ∂P = 0 ∧
    ∫ ω, max (X ω) (X ω) ∂P ≠ 1 / √π ∧
    ¬ IndepFun X X P := by
  intro P X
  have hX : HasLaw X (gaussianReal 0 1) P := pi_gaussianReal_coord_hasLaw 0 1 0
  have hint0 : ∫ ω, max (X ω) (X ω) ∂P = 0 := by
    simp only [max_self]
    exact hX.integral_eq.trans integral_id_gaussianReal
  have hne : (0 : ℝ) ≠ 1 / √π := by
    have hpos : 0 < 1 / √π := one_div_pos.mpr (Real.sqrt_pos.mpr pi_pos)
    exact hpos.ne
  refine ⟨hX, hint0, ?_, ?_⟩
  · rwa [hint0]
  · intro hind
    have hint1 := hind.integral_max_stdGaussian hX hX
    exact hne (hint0.symm.trans hint1)

/-- Sharpness witness for `t > 1` on `Fin 2 → ℝ` with `Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1`:
at `t = 2` the positivity probability is strictly smaller than at `t = 1`, refuting monotonicity on
`Set.Ici 0`. -/
theorem measureReal_pos_add_two_lt_one_pi_gaussianReal :
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1
    P.real {ω | 0 < ω 0 + 2 * ω 1} < P.real {ω | 0 < ω 0 + 1 * ω 1} ∧
    ¬ MonotoneOn (fun t : ℝ ↦ P.real {ω | 0 < ω 0 + t * ω 1}) (Set.Ici 0) := by
  intro P
  have hanti := strictMonoOn_measureReal_pos_add_smul_pi_gaussianReal.2
  have hlt : P.real {ω | 0 < ω 0 + 2 * ω 1} < P.real {ω | 0 < ω 0 + 1 * ω 1} :=
    hanti (Set.mem_Ici.mpr le_rfl) (show (2 : ℝ) ∈ Set.Ici 1 by norm_num) one_lt_two
  refine ⟨hlt, fun hmono ↦ ?_⟩
  have hle : P.real {ω | 0 < ω 0 + 1 * ω 1} ≤ P.real {ω | 0 < ω 0 + 2 * ω 1} :=
    hmono (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (show (2 : ℝ) ∈ Set.Ici 0 by norm_num)
      one_le_two
  exact hlt.not_ge hle

/-- Sharpness witness for `m = 0` on `Fin 2 → ℝ` with `Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1`:
for all `t ≥ 0` (indeed for all `t : ℝ`), `P.real {ω | 0 < ω 0 + t * ω 1} = 1 / 2`, refuting both
strict monotonicity on `Set.Icc 0 1` and strict antitonicity on `Set.Ici 1`. -/
theorem measureReal_pos_add_smul_pi_stdGaussian :
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    (∀ t : ℝ, 0 ≤ t → P.real {ω | 0 < ω 0 + t * ω 1} = 1 / 2) ∧
    ¬ StrictMonoOn (fun t : ℝ ↦ P.real {ω | 0 < ω 0 + t * ω 1}) (Set.Icc 0 1) ∧
    ¬ StrictAntiOn (fun t : ℝ ↦ P.real {ω | 0 < ω 0 + t * ω 1}) (Set.Ici 1) := by
  intro P
  have hconst : ∀ t : ℝ, 0 ≤ t → P.real {ω | 0 < ω 0 + t * ω 1} = 1 / 2 := by
    intro t _
    rw [indepFun_measureReal_pos_add_smul_eq (pi_gaussianReal_coord_indepFun 0 1) one_pos
      (pi_gaussianReal_coord_hasLaw 0 1 0) (pi_gaussianReal_coord_hasLaw 0 1 1) t]
    simp only [zero_div, zero_mul, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  refine ⟨hconst, ?_, ?_⟩
  · intro hmono
    have hlt := hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) zero_lt_one
    dsimp only at hlt
    rw [hconst 0 le_rfl, hconst 1 zero_le_one] at hlt
    exact lt_irrefl _ hlt
  · intro hanti
    have hlt := hanti (show (1 : ℝ) ∈ Set.Ici 1 by norm_num)
      (show (2 : ℝ) ∈ Set.Ici 1 by norm_num) one_lt_two
    dsimp only at hlt
    rw [hconst 1 zero_le_one, hconst 2 (by norm_num)] at hlt
    exact lt_irrefl _ hlt

end Witnesses

end ProbabilityTheory
