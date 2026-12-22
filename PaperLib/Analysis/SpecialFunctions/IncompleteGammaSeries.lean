module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Alternating Power Series and Small-Argument Bounds for Lower Incomplete Gamma

This module establishes the classical alternating power series representation for the lower
incomplete Gamma function `TauCeti.lowerIncompleteGamma` ($\gamma(\alpha, x)$) and the regularized
lower incomplete Gamma function `TauCeti.regularizedGamma` ($P(\alpha, x) = \gamma(\alpha, x) /
\Gamma(\alpha)$) for shape parameter $\alpha > 0$ and argument $x \ge 0$, together with
non-asymptotic two-sided polynomial bounds, the leading-term remainder estimate, the small-argument
asymptotic ratio limit for $P(\alpha, x)$ as $x \to 0^+$, and concrete strictness witnesses.

## Main declarations

* `Real.hasSum_lowerIncompleteGamma`: Alternating power series expansion
  $\gamma(\alpha, x) = \sum_{j=0}^{\infty} \frac{(-1)^j}{j!(\alpha + j)} x^{\alpha + j}$ for
  $\alpha > 0$ and $x \ge 0$ (Gradshteyn and Ryzhik, Eq. 8.351.1).
* `Real.hasSum_regularizedGamma`, `Real.regularizedGamma_eq_tsum`: Alternating power series
  expansion of $P(\alpha, x) = \gamma(\alpha, x) / \Gamma(\alpha)$ for $\alpha > 0$ and $x \ge 0$.
* `Real.lowerIncompleteGamma_le_rpow_div`,
  `Real.rpow_div_sub_rpow_add_one_div_le_lowerIncompleteGamma`: Non-asymptotic two-sided bounds
  $\frac{x^\alpha}{\alpha} - \frac{x^{\alpha + 1}}{\alpha + 1} \le \gamma(\alpha, x) \le
  \frac{x^\alpha}{\alpha}$ for $\alpha > 0$ and $x \ge 0$.
* `Real.regularizedGamma_le_rpow_div_Gamma_add_one`,
  `Real.rpow_div_Gamma_add_one_sub_regularizedGamma_nonneg`,
  `Real.rpow_div_Gamma_add_one_sub_regularizedGamma_le`: Leading-term upper bound and remainder
  bounds $0 \le \frac{x^\alpha}{\Gamma(\alpha + 1)} - P(\alpha, x) \le
  \frac{x^{\alpha + 1}}{\Gamma(\alpha + 1)}$ for $\alpha > 0$ and $x \ge 0$.
* `Real.tendsto_regularizedGamma_div_rpow_nhdsGT_zero`: Small-argument limit
  $\lim_{x \to 0^+} P(\alpha, x) / (x^\alpha / \Gamma(\alpha + 1)) = 1$ for $\alpha > 0$.
* `Real.lowerIncompleteGamma_one_one_lt_one`, `Real.one_div_two_lt_lowerIncompleteGamma_one_one`:
  Concrete strictness witnesses at $(\alpha, x) = (1, 1)$ demonstrating non-degeneracy of the
  two-sided bounds.

## References

* Qi Cao, Huan Zhang, Zheng Shi, Hong Wang, Yaru Fu, et al., *Outage Performance Analysis of
  HARQ-Aided Multi-RIS Systems*, arXiv:2209.11501 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Real

/-! ### Alternating Power Series for Lower and Regularized Incomplete Gamma -/

/-- Alternating power-series expansion of the lower incomplete Gamma function
$\gamma(\alpha, x) = \sum_{j=0}^\infty \frac{(-1)^j}{j!(\alpha + j)} x^{\alpha + j}$ for
$\alpha > 0$ and $x \ge 0$ (Gradshteyn and Ryzhik, *Table of Integrals, Series, and Products*,
Eq. 8.351.1). -/
theorem hasSum_lowerIncompleteGamma {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℝ) ^ j / ((j.factorial : ℝ) * (α + (j : ℝ))) * x ^ (α + (j : ℝ)))
      (TauCeti.lowerIncompleteGamma α x) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right α le_rfl]
    have hzero :
        (fun j : ℕ ↦
          (-1 : ℝ) ^ j / ((j.factorial : ℝ) * (α + (j : ℝ))) * (0 : ℝ) ^ (α + (j : ℝ))) =
          fun _ ↦ 0 := by
      ext j
      rw [Real.zero_rpow (by positivity : α + (j : ℝ) ≠ 0), mul_zero]
    rw [hzero]
    exact hasSum_zero
  · rw [TauCeti.lowerIncompleteGamma_eq_integral hx_pos.le]
    have hterm :
        ∀ j : ℕ,
          ∫ t in (0 : ℝ)..x, t ^ (α - 1) * ((-t) ^ j / (j.factorial : ℝ)) =
            (-1 : ℝ) ^ j / ((j.factorial : ℝ) * (α + (j : ℝ))) * x ^ (α + (j : ℝ)) := by
      intro j
      have hcongr :
          ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) x →
            t ^ (α - 1) * ((-t) ^ j / (j.factorial : ℝ)) =
              ((-1 : ℝ) ^ j / (j.factorial : ℝ)) * t ^ (α - 1 + (j : ℝ)) :=
        Eventually.of_forall fun t ht ↦ by
          rw [uIoc_of_le hx_pos.le] at ht
          rw [neg_eq_neg_one_mul t, mul_pow, ← Real.rpow_natCast t j,
            mul_div_assoc', mul_left_comm (t ^ (α - 1)), ← Real.rpow_add ht.1]
          ring
      have hre : -1 < α - 1 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hαj : α + (j : ℝ) ≠ 0 := by positivity
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl hre), show α - 1 + (j : ℝ) + 1 = α + (j : ℝ) by ring,
        Real.zero_rpow hαj, sub_zero, div_mul_div_comm, mul_div_right_comm]
    have hbound :
        ∀ j : ℕ, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) x →
          ‖t ^ (α - 1) * ((-t) ^ j / (j.factorial : ℝ))‖ ≤
            t ^ (α - 1) * (x ^ j / (j.factorial : ℝ)) :=
      fun j ↦ Eventually.of_forall fun t ht ↦ by
        rw [uIoc_of_le hx_pos.le] at ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _), abs_div,
          abs_pow, abs_neg, abs_of_nonneg ht.1.le, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 j) (Nat.cast_nonneg _))
          (Real.rpow_nonneg ht.1.le _)
    have hmeas :
        ∀ j : ℕ,
          AEStronglyMeasurable (fun t : ℝ ↦ t ^ (α - 1) * ((-t) ^ j / (j.factorial : ℝ)))
            (volume.restrict (Ι (0 : ℝ) x)) := fun j ↦
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < α - 1)).aestronglyMeasurable.mul
        ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_uIoc)
    have hsum_bound :
        ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) x →
          Summable (fun j : ℕ ↦ t ^ (α - 1) * (x ^ j / (j.factorial : ℝ))) :=
      Eventually.of_forall fun t _ ↦ (Real.summable_pow_div_factorial x).mul_left (t ^ (α - 1))
    have hint_bound :
        IntervalIntegrable (fun t : ℝ ↦ ∑' j : ℕ, t ^ (α - 1) * (x ^ j / (j.factorial : ℝ)))
          volume (0 : ℝ) x := by
      simp_rw [tsum_mul_left]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).mul_const _
    have hhasSum :
        ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) x →
          HasSum (fun j : ℕ ↦ t ^ (α - 1) * ((-t) ^ j / (j.factorial : ℝ)))
            (t ^ (α - 1) * Real.exp (-t)) :=
      Eventually.of_forall fun t _ ↦ by
        have hexp : HasSum (fun j : ℕ ↦ (-t) ^ j / (j.factorial : ℝ)) (Real.exp (-t)) := by
          rw [Real.exp_eq_exp_ℝ]
          exact NormedSpace.expSeries_div_hasSum_exp (-t)
        exact hexp.mul_left (t ^ (α - 1))
    exact (intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun (j : ℕ) (t : ℝ) ↦ t ^ (α - 1) * (x ^ j / (j.factorial : ℝ))) hmeas hbound hsum_bound
      hint_bound hhasSum).congr_fun fun j ↦ (hterm j).symm

/-- Alternating power-series expansion of the regularized lower incomplete Gamma function
$P(\alpha, x) = \sum_{j=0}^\infty \frac{(-1)^j}{j!(\alpha + j)\Gamma(\alpha)} x^{\alpha + j}$
for $\alpha > 0$ and $x \ge 0$. -/
theorem hasSum_regularizedGamma {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    HasSum
      (fun j : ℕ ↦
        (-1 : ℝ) ^ j / ((j.factorial : ℝ) * (α + (j : ℝ)) * Real.Gamma α) * x ^ (α + (j : ℝ)))
      (TauCeti.regularizedGamma α x) := by
  rw [TauCeti.regularizedGamma_eq_div]
  refine ((hasSum_lowerIncompleteGamma hα hx).div_const (Real.Gamma α)).congr_fun fun j ↦ ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- `tsum` formula for the alternating power series of `TauCeti.regularizedGamma α x` when
$\alpha > 0$ and $x \ge 0$. -/
theorem regularizedGamma_eq_tsum {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    TauCeti.regularizedGamma α x =
      ∑' j : ℕ,
        (-1 : ℝ) ^ j / ((j.factorial : ℝ) * (α + (j : ℝ)) * Real.Gamma α) * x ^ (α + (j : ℝ)) :=
  (hasSum_regularizedGamma hα hx).tsum_eq.symm

/-! ### Non-Asymptotic Two-Sided Bounds and Small-Argument Ratio Limit -/

/-- Upper bound $\gamma(\alpha, x) \le x^\alpha / \alpha$ for $\alpha > 0$ and $x \ge 0$, obtained
from $e^{-t} \le 1$ on $[0, x]$. -/
theorem lowerIncompleteGamma_le_rpow_div {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    TauCeti.lowerIncompleteGamma α x ≤ x ^ α / α := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hint : ∫ t in (0 : ℝ)..x, t ^ (α - 1) = x ^ α / α := by
    rw [integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel,
      Real.zero_rpow hα.ne', sub_zero]
  rw [← hint]
  refine intervalIntegral.integral_mono_on hx
    (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < α - 1) 0 x)
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)) fun t ht ↦ ?_
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
    (Real.exp_le_one_iff.mpr (by linarith [ht.1]))

/-- Lower bound $x^\alpha / \alpha - x^{\alpha + 1} / (\alpha + 1) \le \gamma(\alpha, x)$ for
$\alpha > 0$ and $x \ge 0$, obtained from $1 - t \le e^{-t}$ on $[0, x]$. -/
theorem rpow_div_sub_rpow_add_one_div_le_lowerIncompleteGamma {α x : ℝ} (hα : 0 < α)
    (hx : 0 ≤ x) :
    x ^ α / α - x ^ (α + 1) / (α + 1) ≤ TauCeti.lowerIncompleteGamma α x := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ α) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α)
  have hint : ∫ t in (0 : ℝ)..x, (t ^ (α - 1) - t ^ α) = x ^ α / α - x ^ (α + 1) / (α + 1) := by
    rw [intervalIntegral.integral_sub hint1 hint2,
      integral_rpow (Or.inl (by linarith : -1 < α - 1)),
      integral_rpow (Or.inl (by linarith : -1 < α)), sub_add_cancel,
      Real.zero_rpow hα.ne', Real.zero_rpow (by positivity : α + 1 ≠ 0), sub_zero, sub_zero]
  rw [← hint]
  refine intervalIntegral.integral_mono_on hx (hint1.sub hint2)
    (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < α - 1) 0 x) fun t ht ↦ ?_
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : t ^ (α - 1) * (1 - t) = t ^ (α - 1) - t ^ α := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [Real.zero_rpow hα.ne']
    · rw [mul_sub, mul_one, ← Real.rpow_add_one ht_pos.ne' (α - 1), sub_add_cancel]
  rw [← h2]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.1 _)

/-- Upper bound $P(\alpha, x) \le x^\alpha / \Gamma(\alpha + 1)$ on the regularized lower
incomplete Gamma function for $\alpha > 0$ and $x \ge 0$. -/
theorem regularizedGamma_le_rpow_div_Gamma_add_one {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    TauCeti.regularizedGamma α x ≤ x ^ α / Real.Gamma (α + 1) := by
  rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_add_one hα.ne', ← div_div]
  exact div_le_div_of_nonneg_right (lowerIncompleteGamma_le_rpow_div hα hx)
    (Real.Gamma_pos_of_pos hα).le

/-- Nonnegativity of the leading-term remainder $x^\alpha / \Gamma(\alpha + 1) - P(\alpha, x)$ for
$\alpha > 0$ and $x \ge 0$. -/
theorem rpow_div_Gamma_add_one_sub_regularizedGamma_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    0 ≤ x ^ α / Real.Gamma (α + 1) - TauCeti.regularizedGamma α x :=
  sub_nonneg.mpr (regularizedGamma_le_rpow_div_Gamma_add_one hα hx)

/-- Upper bound $x^\alpha / \Gamma(\alpha + 1) - P(\alpha, x) \le x^{\alpha + 1} /
\Gamma(\alpha + 1)$ on the leading-term remainder of the regularized lower incomplete Gamma function
for $\alpha > 0$ and $x \ge 0$. -/
theorem rpow_div_Gamma_add_one_sub_regularizedGamma_le {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    x ^ α / Real.Gamma (α + 1) - TauCeti.regularizedGamma α x ≤
      x ^ (α + 1) / Real.Gamma (α + 1) := by
  have hlow := rpow_div_sub_rpow_add_one_div_le_lowerIncompleteGamma hα hx
  have hsub : x ^ α / α - TauCeti.lowerIncompleteGamma α x ≤ x ^ (α + 1) / α := by
    have hdiv : x ^ (α + 1) / (α + 1) ≤ x ^ (α + 1) / α :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hx _) hα (by linarith)
    linarith
  rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_add_one hα.ne', ← div_div, ← div_div, ← sub_div]
  exact div_le_div_of_nonneg_right hsub (Real.Gamma_pos_of_pos hα).le

/-- Small-argument asymptotic equivalence for the regularized lower incomplete Gamma function:
for every $\alpha > 0$, $\lim_{x \to 0^+} P(\alpha, x) / (x^\alpha / \Gamma(\alpha + 1)) = 1$. -/
theorem tendsto_regularizedGamma_div_rpow_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ TauCeti.regularizedGamma α x / (x ^ α / Real.Gamma (α + 1)))
      (𝓝[>] 0) (𝓝 1) := by
  have hlo : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous fun x : ℝ ↦ (1 : ℝ) - x := continuous_const.sub continuous_id
    simpa only [sub_zero] using (hcont.continuousAt (x := (0 : ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hhi : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
    have hden : 0 < x ^ α / Real.Gamma (α + 1) := div_pos hxα hG
    have hrem := rpow_div_Gamma_add_one_sub_regularizedGamma_le hα hx.le
    have hdiv := div_le_div_of_nonneg_right hrem hden.le
    have hpow : x ^ (α + 1) = x ^ α * x := Real.rpow_add_one hx.ne' α
    have hratio : (x ^ (α + 1) / Real.Gamma (α + 1)) / (x ^ α / Real.Gamma (α + 1)) = x := by
      rw [hpow, div_div_div_cancel_right₀ hG.ne', mul_div_cancel_left₀ _ hxα.ne']
    rw [sub_div, div_self hden.ne', hratio] at hdiv
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hden : 0 < x ^ α / Real.Gamma (α + 1) := div_pos (Real.rpow_pos_of_pos hx α) hG
    exact (div_le_one hden).mpr (regularizedGamma_le_rpow_div_Gamma_add_one hα hx.le)

/-! ### Concrete Non-Degeneracy and Strictness Witnesses -/

/-- Strict upper-bound witness at $(\alpha, x) = (1, 1)$:
$\gamma(1, 1) = 1 - e^{-1} < 1 = 1^1 / 1$. -/
theorem lowerIncompleteGamma_one_one_lt_one :
    TauCeti.lowerIncompleteGamma 1 1 < (1 : ℝ) ^ (1 : ℝ) / 1 := by
  rw [TauCeti.lowerIncompleteGamma_one zero_le_one, Real.rpow_one, div_one]
  linarith [Real.exp_pos (-1 : ℝ)]

/-- Strict lower-bound witness at $(\alpha, x) = (1, 1)$:
$1^1 / 1 - 1^2 / 2 = 1 / 2 < 1 - e^{-1} = \gamma(1, 1)$. -/
theorem one_div_two_lt_lowerIncompleteGamma_one_one :
    (1 : ℝ) ^ (1 : ℝ) / 1 - (1 : ℝ) ^ ((1 : ℝ) + 1) / ((1 : ℝ) + 1) <
      TauCeti.lowerIncompleteGamma 1 1 := by
  rw [TauCeti.lowerIncompleteGamma_one zero_le_one]
  norm_num
  have hexp : Real.exp (-1 : ℝ) < (2⁻¹ : ℝ) := by linarith [Real.exp_neg_one_lt_d9]
  linarith

end Real

end
