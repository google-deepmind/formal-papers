/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Beta.Basic

import PaperLib.Probability.Distributions.FourParamBeta
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Moments.Basic

/-!
# The Log-Beta Distribution, Polygamma Bounds, and Heterogeneous Subexponential Concentration

Exponential-moment, cumulant, and concentration infrastructure for `Real.log X` under
`X ~ betaMeasure α β` (`0 < α`, `0 < β`): exact MGF/CGF/cumulants, non-asymptotic polygamma
difference bounds, cubic Lyapunov inequality, local quadratic subexponential CGF bound,
heterogeneous Chernoff–Bernstein tail bounds, a general layer-cake $L^p$ inequality for
two-regime subexponential tails, negative fractional Beta moments, a fourth central moment bound
for `betaMeasure α β`, and concrete `Beta(1, 1)` sharpness witnesses.

## Main declarations

- **Polygamma bounds (`Real`)**: `Real.polygamma_sub_polygamma_eq_integral`,
  `Real.div_le_polygamma_one_sub`, `Real.polygamma_one_sub_pos`, `Real.polygamma_one_sub_le`,
  `Real.polygamma_one_sub_le_five_mul`, `Real.polygamma_three_sub_le`,
  `Real.polygamma_three_sub_le_sq`, `Real.polygamma_two_sub_neg`,
  `Real.strictAntiOn_polygamma_one_sub`, `Real.polygamma_one_sub_shift_le`.
- **Log-Beta MGF, CGF & cumulants (`ProbabilityTheory`)**:
  `integrableExpSet_log_betaMeasure`, `zero_mem_interior_integrableExpSet_log_betaMeasure`,
  `mgf_log_betaMeasure_eq_beta`, `mgf_log_betaMeasure`, `cgf_log_betaMeasure`,
  `iteratedDeriv_cgf_log_betaMeasure`, `integral_log_betaMeasure`, `variance_log_betaMeasure`,
  `variance_log_betaMeasure_pos`, `cumulant_log_betaMeasure`.
- **Lyapunov & subexponential CGF (`ProbabilityTheory`)**: `cumulant_log_four_betaMeasure_le`,
  `centralMoment_log_four_betaMeasure_le`, `integral_abs_sub_cube_le_of_centralMoment_four_le`,
  `integral_abs_sub_cube_log_betaMeasure_le`, `integrable_exp_mul_sub_integral_log_betaMeasure`,
  `cgf_sub_integral_log_betaMeasure_le`, `mgf_sub_integral_log_betaMeasure_le`.
- **Heterogeneous Chernoff & layer-cake $L^p$ (`ProbabilityTheory`)**:
  `iIndepFun.measureReal_sum_ge_le_of_localQuadraticMGF`,
  `iIndepFun.measureReal_abs_sum_ge_le_of_localQuadraticMGF`,
  `iIndepFun.measureReal_abs_sum_sub_integral_ge_le_of_localQuadraticMGF`,
  `iIndepFun.measureReal_abs_sum_sub_of_hasLaw_map_log_betaMeasure_ge_le`,
  `iIndepFun.measureReal_abs_sum_sub_log_betaMeasure_ge_le`, `memLp_of_two_regime_tail`,
  `rpow_integral_abs_rpow_le_of_two_regime_tail`,
  `iIndepFun.rpow_integral_abs_rpow_sum_sub_log_betaMeasure_le`.
- **Negative & fourth Beta moments and witnesses (`ProbabilityTheory`)**:
  `integrable_rpow_betaMeasure_iff`, `integral_rpow_neg_quarter_betaMeasure`,
  `integral_rpow_neg_quarter_betaMeasure_le`, `integral_rpow_neg_quarter_betaMeasure_half_succ_le`,
  `centralMoment_id_four_betaMeasure_le`, `integral_sub_pow_four_betaMeasure_le`,
  `integral_log_betaMeasure_one_one`, `variance_log_betaMeasure_one_one`,
  `cumulant_log_betaMeasure_one_one`, `mgf_log_betaMeasure_one_one`,
  `not_mem_integrableExpSet_log_betaMeasure_one_one`,
  `rpow_integral_abs_rpow_log_add_one_betaMeasure_one_one_le`,
  `le_rpow_integral_abs_rpow_log_add_one_betaMeasure_one_one`.

## References

* Dong Qichao, *Lyapunov exponents for products of truncated orthogonal matrices*,
  arXiv:2505.04928 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

/-! ### Section 1: Polygamma Difference Integrals and Bounds -/

namespace Real

section PolygammaBounds

private lemma kernel_bounds {t : ℝ} (ht : 0 < t) :
    1 ≤ t / (1 - exp (-t)) ∧ t / (1 - exp (-t)) ≤ 1 + t := by
  have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  refine ⟨(one_le_div hden).mpr (by linarith [add_one_le_exp (-t)]),
    (div_le_iff₀ hden).mpr ?_⟩
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos (-t)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  linarith

private lemma integrableOn_pow_mul_exp_sub_exp_Ioi (k : ℕ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * (exp (-α * t) - exp (-(α + β) * t))) (Ioi 0) := by
  have h (r : ℝ) (hr : 0 < r) : IntegrableOn (fun t : ℝ ↦ t ^ k * exp (-r * t)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hr).congr_fun
      (fun t _ ↦ by dsimp only; rw [add_sub_cancel_right, rpow_natCast, neg_mul]) measurableSet_Ioi
  exact ((h α hα).sub (h (α + β) (add_pos hα hβ))).congr_fun
    (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi

private lemma integral_pow_mul_exp_sub_exp_Ioi (k : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ t in Ioi (0 : ℝ), t ^ k * (exp (-α * t) - exp (-(α + β) * t)) =
      (k.factorial : ℝ) / α ^ (k + 1) - (k.factorial : ℝ) / (α + β) ^ (k + 1) := by
  have hi (r : ℝ) (hr : 0 < r) : IntegrableOn (fun t : ℝ ↦ t ^ k * exp (-r * t)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hr).congr_fun
      (fun t _ ↦ by dsimp only; rw [add_sub_cancel_right, rpow_natCast, neg_mul]) measurableSet_Ioi
  have hv (r : ℝ) (hr : 0 < r) :
      ∫ t in Ioi (0 : ℝ), t ^ k * exp (-r * t) = (k.factorial : ℝ) / r ^ (k + 1) := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hr
    rw [add_sub_cancel_right, Gamma_nat_eq_factorial, one_div, inv_rpow hr.le,
      show r ^ ((k : ℝ) + 1) = r ^ (k + 1) by exact_mod_cast rpow_natCast r (k + 1)] at h
    have hc : ∫ t in Ioi (0 : ℝ), t ^ k * exp (-r * t) =
        ∫ t in Ioi (0 : ℝ), t ^ (k : ℝ) * exp (-(r * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [rpow_natCast, neg_mul]
    rw [hc, h, div_eq_inv_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t _ ↦ show t ^ k * (exp (-α * t) - exp (-(α + β) * t)) =
        t ^ k * exp (-α * t) - t ^ k * exp (-(α + β) * t) by ring),
    integral_sub (hi α hα) (hi (α + β) (add_pos hα hβ)), hv α hα, hv (α + β) (add_pos hα hβ)]

private lemma integrableOn_polygamma_sub_kernel {m : ℕ} (hm : 1 ≤ m) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * (exp (-α * t) - exp (-(α + β) * t)) / (1 - exp (-t)))
      (Ioi 0) :=
  ((integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hm hα).sub
    (integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hm (add_pos hα hβ))).congr_fun
    (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi

/-- Laplace integral representation of a polygamma difference
`(-1) ^ (m + 1) * (polygamma m α - polygamma m (α + β))` for `m ≥ 1`, `α > 0`, `β > 0`. -/
theorem polygamma_sub_polygamma_eq_integral {m : ℕ} (hm : 1 ≤ m) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    (-1 : ℝ) ^ (m + 1) * (polygamma m α - polygamma m (α + β)) =
      ∫ t in Set.Ioi 0, t ^ m * (exp (-α * t) - exp (-(α + β) * t)) / (1 - exp (-t)) := by
  have h1 := integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hm hα
  have h2 := integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hm (add_pos hα hβ)
  rw [mul_sub, neg_one_pow_mul_polygamma_eq_integral hm hα,
    neg_one_pow_mul_polygamma_eq_integral hm (add_pos hα hβ), ← integral_sub h1 h2]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Lower bound on the trigamma difference for `α > 0` and `β > 0`:
`β / (α * (α + β)) ≤ polygamma 1 α - polygamma 1 (α + β)`. -/
theorem div_le_polygamma_one_sub {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    β / (α * (α + β)) ≤ polygamma 1 α - polygamma 1 (α + β) := by
  have heq := polygamma_sub_polygamma_eq_integral le_rfl hα hβ
  rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul] at heq
  have hint0 := integrableOn_pow_mul_exp_sub_exp_Ioi 0 hα hβ
  have hint1 := integrableOn_polygamma_sub_kernel le_rfl hα hβ
  have hval : ∫ t in Ioi (0 : ℝ), t ^ 0 * (exp (-α * t) - exp (-(α + β) * t)) =
      β / (α * (α + β)) := by
    rw [integral_pow_mul_exp_sub_exp_Ioi 0 hα hβ]
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    field_simp [hα.ne', (add_pos hα hβ).ne']; ring
  rw [heq, ← hval]
  refine setIntegral_mono_on hint0 hint1 measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hdiff : 0 ≤ exp (-α * t) - exp (-(α + β) * t) :=
    sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
  calc t ^ 0 * (exp (-α * t) - exp (-(α + β) * t))
      = 1 * (exp (-α * t) - exp (-(α + β) * t)) := by simp
    _ ≤ (t / (1 - exp (-t))) * (exp (-α * t) - exp (-(α + β) * t)) :=
        mul_le_mul_of_nonneg_right (kernel_bounds ht).1 hdiff
    _ = t ^ 1 * (exp (-α * t) - exp (-(α + β) * t)) / (1 - exp (-t)) := by ring

/-- Strict positivity of the trigamma difference `polygamma 1 α - polygamma 1 (α + β)` for `α > 0`
and `β > 0`. -/
theorem polygamma_one_sub_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < polygamma 1 α - polygamma 1 (α + β) :=
  lt_of_lt_of_le (by positivity) (div_le_polygamma_one_sub hα hβ)

/-- Upper bound on the trigamma difference for `α > 0` and `β > 0`:
`polygamma 1 α - polygamma 1 (α + β) ≤ (1 + 2 / α) * (β / (α * (α + β)))`. -/
theorem polygamma_one_sub_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    polygamma 1 α - polygamma 1 (α + β) ≤ (1 + 2 / α) * (β / (α * (α + β))) := by
  have heq := polygamma_sub_polygamma_eq_integral le_rfl hα hβ
  rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul] at heq
  have hint0 := integrableOn_pow_mul_exp_sub_exp_Ioi 0 hα hβ
  have hint1 := integrableOn_pow_mul_exp_sub_exp_Ioi 1 hα hβ
  have hmono : polygamma 1 α - polygamma 1 (α + β) ≤
      (1 / α - 1 / (α + β)) + (1 / α ^ 2 - 1 / (α + β) ^ 2) := by
    rw [heq]
    refine (setIntegral_mono_on (integrableOn_polygamma_sub_kernel le_rfl hα hβ)
      (hint0.add hint1) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans_eq ?_
    · have hdiff : 0 ≤ exp (-α * t) - exp (-(α + β) * t) :=
        sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
      calc t ^ 1 * (exp (-α * t) - exp (-(α + β) * t)) / (1 - exp (-t))
          = (t / (1 - exp (-t))) * (exp (-α * t) - exp (-(α + β) * t)) := by ring
        _ ≤ (1 + t) * (exp (-α * t) - exp (-(α + β) * t)) :=
            mul_le_mul_of_nonneg_right (kernel_bounds ht).2 hdiff
        _ = t ^ 0 * (exp (-α * t) - exp (-(α + β) * t)) +
              t ^ 1 * (exp (-α * t) - exp (-(α + β) * t)) := by
            simp only [pow_zero, one_mul, pow_one]; ring
    · change ∫ t in Ioi (0 : ℝ), (t ^ 0 * (exp (-α * t) - exp (-(α + β) * t)) +
          t ^ 1 * (exp (-α * t) - exp (-(α + β) * t))) = _
      rw [integral_add hint0 hint1, integral_pow_mul_exp_sub_exp_Ioi 0 hα hβ,
        integral_pow_mul_exp_sub_exp_Ioi 1 hα hβ]; simp
  refine hmono.trans ?_
  rw [← sub_nonneg]
  have hd : (1 + 2 / α) * (β / (α * (α + β))) -
      ((1 / α - 1 / (α + β)) + (1 / α ^ 2 - 1 / (α + β) ^ 2)) =
      β ^ 2 / (α ^ 2 * (α + β) ^ 2) := by
    field_simp [hα.ne', (add_pos hα hβ).ne']; ring
  rw [hd]; positivity

/-- For `1 / 2 ≤ α` and `0 < β`, `polygamma 1 α - polygamma 1 (α + β) ≤ 5 * (β / (α * (α + β)))`.
-/
theorem polygamma_one_sub_le_five_mul {α β : ℝ} (hα : 1 / 2 ≤ α) (hβ : 0 < β) :
    polygamma 1 α - polygamma 1 (α + β) ≤ 5 * (β / (α * (α + β))) := by
  have hα0 : 0 < α := by linarith
  have h4 : 2 / α ≤ 4 := (div_le_iff₀ hα0).mpr (by linarith)
  exact (polygamma_one_sub_le hα0 hβ).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Fourth-order polygamma difference bound (`α > 0`, `β > 0`):
`polygamma 3 α - polygamma 3 (α + β) ≤ 6 * β / (α ^ 3 * (α + β)) + 24 * β / (α ^ 4 * (α + β))`.
-/
theorem polygamma_three_sub_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    polygamma 3 α - polygamma 3 (α + β) ≤
      6 * β / (α ^ 3 * (α + β)) + 24 * β / (α ^ 4 * (α + β)) := by
  have heq := polygamma_sub_polygamma_eq_integral (by decide : 1 ≤ 3) hα hβ
  rw [show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num, one_mul] at heq
  have hint2 := integrableOn_pow_mul_exp_sub_exp_Ioi 2 hα hβ
  have hint3 := integrableOn_pow_mul_exp_sub_exp_Ioi 3 hα hβ
  have hmono : polygamma 3 α - polygamma 3 (α + β) ≤
      (2 / α ^ 3 - 2 / (α + β) ^ 3) + (6 / α ^ 4 - 6 / (α + β) ^ 4) := by
    rw [heq]
    refine (setIntegral_mono_on (integrableOn_polygamma_sub_kernel (by decide) hα hβ)
      (hint2.add hint3) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans_eq ?_
    · have hdiff : 0 ≤ exp (-α * t) - exp (-(α + β) * t) :=
        sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
      calc t ^ 3 * (exp (-α * t) - exp (-(α + β) * t)) / (1 - exp (-t))
          = t ^ 2 * (t / (1 - exp (-t))) * (exp (-α * t) - exp (-(α + β) * t)) := by ring
        _ ≤ t ^ 2 * (1 + t) * (exp (-α * t) - exp (-(α + β) * t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (kernel_bounds ht).2
              (sq_nonneg t)) hdiff
        _ = t ^ 2 * (exp (-α * t) - exp (-(α + β) * t)) +
              t ^ 3 * (exp (-α * t) - exp (-(α + β) * t)) := by ring
    · change ∫ t in Ioi (0 : ℝ), (t ^ 2 * (exp (-α * t) - exp (-(α + β) * t)) +
          t ^ 3 * (exp (-α * t) - exp (-(α + β) * t))) = _
      rw [integral_add hint2 hint3, integral_pow_mul_exp_sub_exp_Ioi 2 hα hβ,
        integral_pow_mul_exp_sub_exp_Ioi 3 hα hβ]; norm_num [Nat.factorial]
  have hαβ : 0 < α + β := add_pos hα hβ
  have hb1 : 2 / α ^ 3 - 2 / (α + β) ^ 3 ≤ 6 * β / (α ^ 3 * (α + β)) := by
    rw [← sub_nonneg]
    have hd : 6 * β / (α ^ 3 * (α + β)) - (2 / α ^ 3 - 2 / (α + β) ^ 3) =
        (6 * α * β ^ 2 + 4 * β ^ 3) / (α ^ 3 * (α + β) ^ 3) := by
      field_simp [hα.ne', hαβ.ne']; ring
    rw [hd]; positivity
  have hb2 : 6 / α ^ 4 - 6 / (α + β) ^ 4 ≤ 24 * β / (α ^ 4 * (α + β)) := by
    rw [← sub_nonneg]
    have hd : 24 * β / (α ^ 4 * (α + β)) - (6 / α ^ 4 - 6 / (α + β) ^ 4) =
        (36 * α ^ 2 * β ^ 2 + 48 * α * β ^ 3 + 18 * β ^ 4) / (α ^ 4 * (α + β) ^ 4) := by
      field_simp [hα.ne', hαβ.ne']; ring
    rw [hd]; positivity
  exact hmono.trans (add_le_add hb1 hb2)

/-- Quadratic comparison between fourth-order and second-order polygamma differences for
`1 / 2 ≤ α` and `1 / 2 ≤ β`:
`polygamma 3 α - polygamma 3 (α + β) ≤ 216 * (polygamma 1 α - polygamma 1 (α + β)) ^ 2`. -/
theorem polygamma_three_sub_le_sq {α β : ℝ} (hα : 1 / 2 ≤ α) (hβ : 1 / 2 ≤ β) :
    polygamma 3 α - polygamma 3 (α + β) ≤ 216 * (polygamma 1 α - polygamma 1 (α + β)) ^ 2 := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hαβ : 0 < α + β := add_pos hα0 hβ0
  set r : ℝ := β / (α * (α + β))
  have hr_le : r ≤ polygamma 1 α - polygamma 1 (α + β) := div_le_polygamma_one_sub hα0 hβ0
  have h1α : 1 / α ≤ 2 := by rw [div_le_iff₀ hα0]; linarith
  have h1β : 1 / β ≤ 2 := by rw [div_le_iff₀ hβ0]; linarith
  have h1α2 : 1 / α ^ 2 ≤ 4 := by rw [div_le_iff₀ (sq_pos_of_pos hα0)]; nlinarith
  have h1αβ : 1 / (α * β) ≤ 4 := by rw [div_le_iff₀ (mul_pos hα0 hβ0)]; nlinarith
  have h6 : 6 * β / (α ^ 3 * (α + β)) ≤ 24 * r ^ 2 := by
    calc 6 * β / (α ^ 3 * (α + β))
        = 6 * (1 / β + 1 / α) * r ^ 2 := by dsimp [r]; field_simp [hα0.ne', hβ0.ne', hαβ.ne']
      _ ≤ 6 * (2 + 2) * r ^ 2 := by gcongr
      _ = 24 * r ^ 2 := by ring
  have h24 : 24 * β / (α ^ 4 * (α + β)) ≤ 192 * r ^ 2 := by
    calc 24 * β / (α ^ 4 * (α + β))
        = 24 * (1 / (α * β) + 1 / α ^ 2) * r ^ 2 := by
          dsimp [r]; field_simp [hα0.ne', hβ0.ne', hαβ.ne']
      _ ≤ 24 * (4 + 4) * r ^ 2 := by gcongr
      _ = 192 * r ^ 2 := by ring
  have hr_nn : 0 ≤ r := by positivity
  have hsq : r ^ 2 ≤ (polygamma 1 α - polygamma 1 (α + β)) ^ 2 :=
    sq_le_sq' (by linarith [polygamma_one_sub_pos hα0 hβ0]) hr_le
  calc polygamma 3 α - polygamma 3 (α + β)
      ≤ 6 * β / (α ^ 3 * (α + β)) + 24 * β / (α ^ 4 * (α + β)) :=
        polygamma_three_sub_le hα0 hβ0
    _ ≤ 24 * r ^ 2 + 192 * r ^ 2 := add_le_add h6 h24
    _ = 216 * r ^ 2 := by ring
    _ ≤ 216 * (polygamma 1 α - polygamma 1 (α + β)) ^ 2 := by gcongr

/-- For `α > 0` and `β > 0`, `polygamma 2 α - polygamma 2 (α + β) < 0`. -/
theorem polygamma_two_sub_neg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    polygamma 2 α - polygamma 2 (α + β) < 0 := by
  have heq := polygamma_sub_polygamma_eq_integral (by decide : 1 ≤ 2) hα hβ
  rw [show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num, neg_one_mul] at heq
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), t ^ 2 * (exp (-α * t) - exp (-(α + β) * t)) /
      (1 - exp (-t)) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (integrableOn_polygamma_sub_kernel (by decide) hα hβ)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
      have hdiff : 0 ≤ exp (-α * t) - exp (-(α + β) * t) :=
        sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
      positivity
    · have hsupp : Function.support
          (fun t : ℝ ↦ t ^ 2 * (exp (-α * t) - exp (-(α + β) * t)) / (1 - exp (-t))) ∩
            Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext t
        refine ⟨fun h ↦ h.2, fun (ht : 0 < t) ↦ ⟨?_, ht⟩⟩
        have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
        have hdiff : 0 < exp (-α * t) - exp (-(α + β) * t) :=
          sub_pos.mpr (exp_lt_exp.mpr (by nlinarith))
        exact ne_of_gt (by positivity)
      rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  linarith

/-- For `α : ℝ` and `β > 0`, `s ↦ polygamma 1 (α + s) - polygamma 1 (α + β + s)` is strictly
decreasing on `(-α, ∞)`. -/
theorem strictAntiOn_polygamma_one_sub {α β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (fun s : ℝ ↦ polygamma 1 (α + s) - polygamma 1 (α + β + s)) (Set.Ioi (-α)) := by
  have hd_shift (c s : ℝ) (hcs : 0 < c + s) :
      HasDerivAt (fun u : ℝ ↦ polygamma 1 (c + u)) (polygamma 2 (c + s)) s := by
    have hd : HasDerivAt (polygamma 1) (polygamma 2 (c + s)) (c + s) := by
      rw [polygamma_succ]
      exact (differentiableAt_polygamma 1
        (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])).hasDerivAt
    exact (hd.comp s ((hasDerivAt_id' s).const_add c)).congr_deriv (by simp)
  have hderiv : ∀ s ∈ Set.Ioi (-α), HasDerivAt
      (fun u : ℝ ↦ polygamma 1 (α + u) - polygamma 1 (α + β + u))
      (polygamma 2 (α + s) - polygamma 2 (α + β + s)) s := fun s hs ↦
    (hd_shift α s (by linarith [Set.mem_Ioi.mp hs])).sub
      (hd_shift (α + β) s (by linarith [Set.mem_Ioi.mp hs]))
  refine strictAntiOn_of_deriv_neg (convex_Ioi (-α))
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Ioi] at hs
  rw [(hderiv s hs).deriv, show α + β + s = (α + s) + β by ring]
  exact polygamma_two_sub_neg (by linarith [Set.mem_Ioi.mp hs]) hβ

/-- Shifted trigamma difference bound: for `1 / 2 ≤ α`, `0 < β`, and `-α / 2 ≤ s`,
`polygamma 1 (α + s) - polygamma 1 (α + β + s) ≤ 36 * (polygamma 1 α - polygamma 1 (α + β))`. -/
theorem polygamma_one_sub_shift_le {α β s : ℝ} (hα : 1 / 2 ≤ α) (hβ : 0 < β)
    (hs : -(α / 2) ≤ s) :
    polygamma 1 (α + s) - polygamma 1 (α + β + s) ≤ 36 * (polygamma 1 α - polygamma 1 (α + β)) := by
  have hα0 : 0 < α := by linarith
  have hanti : polygamma 1 (α + s) - polygamma 1 (α + β + s) ≤
      polygamma 1 (α / 2) - polygamma 1 (α / 2 + β) := by
    have h := (strictAntiOn_polygamma_one_sub hβ).antitoneOn
      (by simp only [Set.mem_Ioi]; linarith : -(α / 2) ∈ Set.Ioi (-α))
      (by simp only [Set.mem_Ioi]; linarith : s ∈ Set.Ioi (-α)) hs
    simpa only [show α + -(α / 2) = α / 2 by ring,
      show α + β + -(α / 2) = α / 2 + β by ring] using h
  have hα2 : 0 < α / 2 := half_pos hα0
  have h9 : 1 + 2 / (α / 2) ≤ 9 := by
    have h4 : 2 / (α / 2) ≤ 8 := by rw [div_le_iff₀ hα2]; linarith
    linarith
  have hratio : β / ((α / 2) * (α / 2 + β)) ≤ 4 * (β / (α * (α + β))) := by
    have hden : (1 / 4 : ℝ) * (α * (α + β)) ≤ (α / 2) * (α / 2 + β) := by nlinarith
    calc β / ((α / 2) * (α / 2 + β))
        ≤ β / ((1 / 4 : ℝ) * (α * (α + β))) := by gcongr
      _ = 4 * (β / (α * (α + β))) := by field_simp
  calc polygamma 1 (α + s) - polygamma 1 (α + β + s)
      ≤ polygamma 1 (α / 2) - polygamma 1 (α / 2 + β) := hanti
    _ ≤ (1 + 2 / (α / 2)) * (β / ((α / 2) * (α / 2 + β))) := polygamma_one_sub_le hα2 hβ
    _ ≤ 9 * (4 * (β / (α * (α + β)))) := by gcongr
    _ = 36 * (β / (α * (α + β))) := by ring
    _ ≤ 36 * (polygamma 1 α - polygamma 1 (α + β)) := by
        gcongr; exact div_le_polygamma_one_sub hα0 hβ

end PolygammaBounds

end Real

/-! ### Section 2: Exact Log-Beta MGF, CGF, Integrability Domain, and Cumulants -/

namespace ProbabilityTheory

section LogBetaCGF

private lemma exp_mul_log_ae_eq_rpow {α β : ℝ} (t : ℝ) :
    (fun x : ℝ ↦ Real.exp (t * Real.log x)) =ᵐ[betaMeasure α β]
      fun x : ℝ ↦ x ^ t * (1 - x) ^ (0 : ℝ) := by
  filter_upwards [ae_mem_Ioo_betaMeasure α β] with x hx
  rw [Real.rpow_def_of_pos hx.1, Real.rpow_zero, mul_one, mul_comm]

/-- The exponential-integrability domain of `Real.log` under `betaMeasure α β` (`0 < α`, `0 < β`)
is precisely `(-α, ∞)`. -/
@[simp]
theorem integrableExpSet_log_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    integrableExpSet Real.log (betaMeasure α β) = Set.Ioi (-α) := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_Ioi]
  rw [integrable_congr (exp_mul_log_ae_eq_rpow (α := α) (β := β) t),
    integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hα hβ]
  exact ⟨fun ⟨ht, _⟩ ↦ by linarith, fun ht ↦ ⟨by linarith, by linarith⟩⟩

/-- For `0 < α` and `0 < β`, `0` lies in the interior of
`integrableExpSet Real.log (betaMeasure α β)`. -/
theorem zero_mem_interior_integrableExpSet_log_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (0 : ℝ) ∈ interior (integrableExpSet Real.log (betaMeasure α β)) := by
  rw [integrableExpSet_log_betaMeasure hα hβ, interior_Ioi, Set.mem_Ioi]; linarith

/-- Moment-generating function of `Real.log` under `betaMeasure α β` in `beta`-quotient form,
for `-α < t`. -/
theorem mgf_log_betaMeasure_eq_beta {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : -α < t) :
    mgf Real.log (betaMeasure α β) t = beta (α + t) β / beta α β := by
  rw [mgf, integral_congr_ae (exp_mul_log_ae_eq_rpow (α := α) (β := β) t)]
  simpa using integral_rpow_mul_one_sub_rpow_betaMeasure (q := t) (s := 0) hα hβ (by linarith)
    (by simpa using hβ)

/-- Moment-generating function of `Real.log` under `betaMeasure α β` in Gamma-ratio form,
for `-α < t`. -/
theorem mgf_log_betaMeasure {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : -α < t) :
    mgf Real.log (betaMeasure α β) t =
      Real.Gamma (α + t) * Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma (α + β + t)) := by
  rw [mgf_log_betaMeasure_eq_beta hα hβ ht, beta, beta, show α + t + β = α + β + t by ring]
  have h1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have h2 : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have h3 : Real.Gamma (α + t) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h4 : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have h5 : Real.Gamma (α + β + t) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [h1, h2, h3, h4, h5]

/-- Cumulant-generating function of `Real.log` under `betaMeasure α β` for `-α < t`. -/
theorem cgf_log_betaMeasure {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : -α < t) :
    cgf Real.log (betaMeasure α β) t =
      Real.log (Real.Gamma (α + t)) - Real.log (Real.Gamma (α + β + t)) -
        (Real.log (Real.Gamma α) - Real.log (Real.Gamma (α + β))) := by
  rw [cgf, mgf_log_betaMeasure hα hβ ht]
  have h1 := Real.Gamma_pos_of_pos hα
  have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < α + t)
  have h3 := Real.Gamma_pos_of_pos (add_pos hα hβ)
  have h4 := Real.Gamma_pos_of_pos (by linarith : 0 < α + β + t)
  rw [Real.log_div (mul_pos h2 h3).ne' (mul_pos h1 h4).ne',
    Real.log_mul h2.ne' h3.ne', Real.log_mul h1.ne' h4.ne']; ring

/-- Higher derivatives of the log-Beta CGF (`m ≥ 1`, `-α < t`):
`iteratedDeriv m (cgf Real.log (betaMeasure α β)) t =`
`Real.polygamma (m - 1) (α + t) - Real.polygamma (m - 1) (α + β + t)`. -/
theorem iteratedDeriv_cgf_log_betaMeasure {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {m : ℕ} (hm : 1 ≤ m) (ht : -α < t) :
    iteratedDeriv m (cgf Real.log (betaMeasure α β)) t =
      Real.polygamma (m - 1) (α + t) - Real.polygamma (m - 1) (α + β + t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  rw [show k + 1 - 1 = k by omega]
  induction k generalizing t with
  | zero =>
    rw [zero_add, iteratedDeriv_one]
    have hd_log (c : ℝ) (hc : 0 < c + t) :
        HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma (c + s))) (Real.digamma (c + t)) t :=
      ((Real.hasDerivAt_log_Gamma fun n hn ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) n]).comp t
        ((hasDerivAt_id' t).const_add c)).congr_deriv (by simp)
    have hdg : HasDerivAt (fun s : ℝ ↦
        Real.log (Real.Gamma (α + s)) - Real.log (Real.Gamma (α + β + s)) -
          (Real.log (Real.Gamma α) - Real.log (Real.Gamma (α + β))))
        (Real.digamma (α + t) - Real.digamma (α + β + t)) t :=
      ((hd_log α (by linarith)).sub (hd_log (α + β) (by linarith))).sub_const _
    have hev : cgf Real.log (betaMeasure α β) =ᶠ[𝓝 t] fun s : ℝ ↦
        Real.log (Real.Gamma (α + s)) - Real.log (Real.Gamma (α + β + s)) -
          (Real.log (Real.Gamma α) - Real.log (Real.Gamma (α + β))) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using cgf_log_betaMeasure hα hβ hs
    rw [hev.deriv_eq, hdg.deriv, Real.polygamma_zero, Real.polygamma_zero]
  | succ k ih =>
    have hev : iteratedDeriv (k + 1) (cgf Real.log (betaMeasure α β)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Real.polygamma k (α + s) - Real.polygamma k (α + β + s) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using ih hs
    have hd_poly (c : ℝ) (hc : 0 < c + t) :
        HasDerivAt (fun s : ℝ ↦ Real.polygamma k (c + s))
          (Real.polygamma (k + 1) (c + t)) t := by
      have hd : HasDerivAt (Real.polygamma k) (Real.polygamma (k + 1) (c + t)) (c + t) := by
        rw [Real.polygamma_succ]
        exact (Real.differentiableAt_polygamma k
          (fun n hn ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])).hasDerivAt
      exact (hd.comp t ((hasDerivAt_id' t).const_add c)).congr_deriv (by simp)
    have hdp : HasDerivAt (fun s : ℝ ↦ Real.polygamma k (α + s) - Real.polygamma k (α + β + s))
        (Real.polygamma (k + 1) (α + t) - Real.polygamma (k + 1) (α + β + t)) t :=
      (hd_poly α (by linarith)).sub (hd_poly (α + β) (by linarith))
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, iteratedDeriv_succ, hev.deriv_eq, hdp.deriv]

/-- Exact mean of `Real.log` under `betaMeasure α β`: `E[log X] = ψ(α) - ψ(α + β)`. -/
@[simp]
theorem integral_log_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, Real.log x ∂betaMeasure α β = Real.digamma α - Real.digamma (α + β) := by
  have hprob := isProbabilityMeasureBeta hα hβ
  rw [← cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_log_betaMeasure hα hβ),
    cumulant_def, iteratedDeriv_cgf_log_betaMeasure hα hβ le_rfl (by linarith)]
  simp

/-- Exact variance of `Real.log` under `betaMeasure α β`:
`Var(log X) = ψ^{(1)}(α) - ψ^{(1)}(α + β)`. -/
@[simp]
theorem variance_log_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance Real.log (betaMeasure α β) = Real.polygamma 1 α - Real.polygamma 1 (α + β) := by
  have hprob := isProbabilityMeasureBeta hα hβ
  rw [← cumulant_two_eq_variance (zero_mem_interior_integrableExpSet_log_betaMeasure hα hβ),
    cumulant_def, iteratedDeriv_cgf_log_betaMeasure hα hβ (by decide) (by linarith)]
  simp

/-- Strict positivity of `variance Real.log (betaMeasure α β)` for `0 < α` and `0 < β`. -/
theorem variance_log_betaMeasure_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < variance Real.log (betaMeasure α β) := by
  rw [variance_log_betaMeasure hα hβ]
  exact Real.polygamma_one_sub_pos hα hβ

/-- Exact `m`-th cumulant (`m ≥ 1`) of `Real.log` under `betaMeasure α β`. -/
theorem cumulant_log_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) :
    cumulant Real.log m (betaMeasure α β) =
      Real.polygamma (m - 1) α - Real.polygamma (m - 1) (α + β) := by
  rw [cumulant_def, iteratedDeriv_cgf_log_betaMeasure hα hβ hm (by linarith), add_zero, add_zero]

end LogBetaCGF

/-! ### Section 3: Centered Log-Beta Moment and Lyapunov Inequalities -/

section LyapunovBounds

/-- Fourth cumulant bound for `Real.log` under `betaMeasure α β` (`1 / 2 ≤ α`, `1 / 2 ≤ β`):
`cumulant Real.log 4 (betaMeasure α β) ≤ 216 * variance Real.log (betaMeasure α β) ^ 2`. -/
theorem cumulant_log_four_betaMeasure_le {α β : ℝ} (hα : 1 / 2 ≤ α) (hβ : 1 / 2 ≤ β) :
    cumulant Real.log 4 (betaMeasure α β) ≤ 216 * variance Real.log (betaMeasure α β) ^ 2 := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  rw [cumulant_log_betaMeasure hα0 hβ0 (by decide), variance_log_betaMeasure hα0 hβ0]
  exact Real.polygamma_three_sub_le_sq hα hβ

/-- Fourth central moment bound for `Real.log` under `betaMeasure α β` (`1 / 2 ≤ α`, `1 / 2 ≤ β`):
`centralMoment Real.log 4 (betaMeasure α β) ≤ 219 * variance Real.log (betaMeasure α β) ^ 2`. -/
theorem centralMoment_log_four_betaMeasure_le {α β : ℝ} (hα : 1 / 2 ≤ α) (hβ : 1 / 2 ≤ β) :
    centralMoment Real.log 4 (betaMeasure α β) ≤
      219 * variance Real.log (betaMeasure α β) ^ 2 := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hprob := isProbabilityMeasureBeta hα0 hβ0
  have h0 := zero_mem_interior_integrableExpSet_log_betaMeasure hα0 hβ0
  have h4 := cumulant_four_eq_centralMoment h0
  have h2 := cumulant_two_eq_centralMoment h0
  have hv := cumulant_two_eq_variance h0
  rw [← h2, hv] at h4
  linarith [cumulant_log_four_betaMeasure_le hα hβ]

/-- Elementary cubic Lyapunov inequality on a probability space: if `X ∈ L⁴(μ)` satisfies
`centralMoment X 4 μ ≤ 219 * variance X μ ^ 2`, then
`∫ ω, |X ω - ∫ y, X y ∂μ| ^ 3 ∂μ ≤ 15 * variance X μ ^ (3 / 2 : ℝ)`. -/
theorem integral_abs_sub_cube_le_of_centralMoment_four_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ)
    (h4 : centralMoment X 4 μ ≤ 219 * variance X μ ^ 2) :
    ∫ ω, |X ω - ∫ y, X y ∂μ| ^ 3 ∂μ ≤ 15 * variance X μ ^ (3 / 2 : ℝ) := by
  set m : ℝ := ∫ y, X y ∂μ
  set v : ℝ := variance X μ
  set σ : ℝ := Real.sqrt v
  have hv_nonneg : 0 ≤ v := variance_nonneg X μ
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg v
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv_nonneg
  have hv_rpow : v ^ (3 / 2 : ℝ) = σ ^ 3 := by
    rw [← hσ_sq, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ_nonneg]
    norm_num
  have hY : MemLp (fun ω ↦ X ω - m) 4 μ := hX.sub (memLp_const m)
  have hY2 : Integrable (fun ω ↦ (X ω - m) ^ 2) μ := (hY.mono_exponent (by norm_num)).integrable_sq
  have hY4 : Integrable (fun ω ↦ (X ω - m) ^ 4) μ :=
    (hY.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).mono'
      ((continuous_pow 4).comp_aestronglyMeasurable hY.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
  have hY3 : Integrable (fun ω ↦ |X ω - m| ^ 3) μ := by
    simpa [Real.norm_eq_abs] using
      (hY.mono_exponent (by norm_num)).integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have h4_le : ∫ ω, (X ω - m) ^ 4 ∂μ ≤ 0 := by simpa [v, ← hv0, centralMoment, m] using h4
    have h4_eq : ∫ ω, (X ω - m) ^ 4 ∂μ = 0 :=
      le_antisymm h4_le (integral_nonneg fun ω ↦ by positivity)
    have hae3 : ∀ᵐ ω ∂μ, |X ω - m| ^ 3 = 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ by positivity) hY4).1 h4_eq] with ω hω
      have h0 : (X ω - m) ^ 4 = 0 := hω
      simp [(pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp h0]
    rw [integral_congr_ae hae3, integral_zero]; positivity
  · have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
    have hpt : ∀ ω : Ω,
        2 * σ * |X ω - m| ^ 3 ≤ 15 * σ ^ 2 * (X ω - m) ^ 2 + (X ω - m) ^ 4 / 15 := fun ω ↦ by
      have hsq : 0 ≤ (15 * σ * |X ω - m| - |X ω - m| ^ 2) ^ 2 := sq_nonneg _
      have hu2 : |X ω - m| ^ 2 = (X ω - m) ^ 2 := sq_abs _
      have hu4 : |X ω - m| ^ 4 = (X ω - m) ^ 4 := by
        calc |X ω - m| ^ 4 = (|X ω - m| ^ 2) ^ 2 := by ring
          _ = (X ω - m) ^ 4 := by rw [hu2]; ring
      nlinarith
    have hv_eq : ∫ ω, (X ω - m) ^ 2 ∂μ = v :=
      (variance_eq_integral hX.aestronglyMeasurable.aemeasurable).symm
    have h4_eq : centralMoment X 4 μ = ∫ ω, (X ω - m) ^ 4 ∂μ := rfl
    have hint_mono :
        2 * σ * ∫ ω, |X ω - m| ^ 3 ∂μ ≤
          15 * σ ^ 2 * v + centralMoment X 4 μ / 15 := by
      rw [← hv_eq, h4_eq, ← integral_const_mul, ← integral_const_mul, ← integral_div,
        ← integral_add (hY2.const_mul _) (hY4.div_const _)]
      exact integral_mono (hY3.const_mul _) ((hY2.const_mul _).add (hY4.div_const _)) hpt
    have hbound : 2 * σ * ∫ ω, |X ω - m| ^ 3 ∂μ ≤ 30 * σ * v ^ (3 / 2 : ℝ) := by
      rw [hσ_sq] at hint_mono
      calc 2 * σ * ∫ ω, |X ω - m| ^ 3 ∂μ ≤ 15 * v ^ 2 + centralMoment X 4 μ / 15 := by
            linarith [hint_mono]
        _ ≤ 15 * v ^ 2 + (219 * v ^ 2) / 15 := by nlinarith [h4]
        _ ≤ 30 * v ^ 2 := by nlinarith [sq_nonneg v]
        _ = 30 * σ * v ^ (3 / 2 : ℝ) := by rw [hv_rpow, ← hσ_sq]; ring
    nlinarith

/-- Cubic Lyapunov bound for `Real.log` under `betaMeasure α β` (`1 / 2 ≤ α`, `1 / 2 ≤ β`):
`∫ x, |Real.log x - ∫ y, Real.log y ∂betaMeasure α β| ^ 3 ∂betaMeasure α β ≤`
`15 * variance Real.log (betaMeasure α β) ^ (3 / 2 : ℝ)`. -/
theorem integral_abs_sub_cube_log_betaMeasure_le {α β : ℝ} (hα : 1 / 2 ≤ α) (hβ : 1 / 2 ≤ β) :
    ∫ x, |Real.log x - ∫ y, Real.log y ∂betaMeasure α β| ^ 3 ∂betaMeasure α β ≤
      15 * variance Real.log (betaMeasure α β) ^ (3 / 2 : ℝ) := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hprob := isProbabilityMeasureBeta hα0 hβ0
  exact integral_abs_sub_cube_le_of_centralMoment_four_le
    (memLp_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_log_betaMeasure hα0 hβ0) 4)
    (centralMoment_log_four_betaMeasure_le hα hβ)

end LyapunovBounds

/-! ### Section 4: Log-Beta Subexponential CGF and MGF Bounds -/

section SubexponentialCGF

/-- Exponential integrability of the centered log-Beta variable for all `t > -α`. -/
theorem integrable_exp_mul_sub_integral_log_betaMeasure {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : -α < t) :
    Integrable (fun x : ℝ ↦
      Real.exp (t * (Real.log x - (Real.digamma α - Real.digamma (α + β)))))
        (betaMeasure α β) := by
  have ht_mem : Integrable (fun x : ℝ ↦ Real.exp (t * Real.log x)) (betaMeasure α β) := by
    change t ∈ integrableExpSet Real.log (betaMeasure α β)
    rw [integrableExpSet_log_betaMeasure hα hβ]; exact ht
  rw [show (fun x : ℝ ↦ Real.exp (t * (Real.log x - (Real.digamma α - Real.digamma (α + β))))) =
      fun x : ℝ ↦ Real.exp (t * Real.log x) *
        Real.exp (-(t * (Real.digamma α - Real.digamma (α + β)))) by
    ext x; rw [← Real.exp_add]; ring_nf]
  exact ht_mem.mul_const _

/-- Subexponential quadratic upper bound on the centered log-Beta CGF for `1 / 2 ≤ α`, `0 < β`,
and `|t| ≤ α / 2`. -/
theorem cgf_sub_integral_log_betaMeasure_le {α β t : ℝ} (hα : 1 / 2 ≤ α) (hβ : 0 < β)
    (ht : |t| ≤ α / 2) :
    cgf (fun x : ℝ ↦ Real.log x - (Real.digamma α - Real.digamma (α + β))) (betaMeasure α β) t ≤
      18 * (Real.polygamma 1 α - Real.polygamma 1 (α + β)) * t ^ 2 := by
  have hα0 : 0 < α := by linarith
  have hprob := isProbabilityMeasureBeta hα0 hβ
  set c : ℝ := Real.digamma α - Real.digamma (α + β)
  set X : ℝ → ℝ := fun x ↦ Real.log x - c
  have hX_int : (betaMeasure α β)[X] = 0 := by
    have hint := integrable_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_log_betaMeasure hα0 hβ)
    dsimp [X]
    rw [integral_sub hint (integrable_const c), integral_log_betaMeasure hα0 hβ,
      integral_const, probReal_univ, one_smul]; ring
  have hdom_X : integrableExpSet X (betaMeasure α β) = Set.Ioi (-α) := by
    simpa only [X, sub_eq_add_neg, integrableExpSet_add_const] using
      integrableExpSet_log_betaMeasure hα0 hβ
  have hderiv2_X : ∀ s ∈ Set.Ioi (-α),
      iteratedDeriv 2 (cgf X (betaMeasure α β)) s =
        Real.polygamma 1 (α + s) - Real.polygamma 1 (α + β + s) := by
    intro s (hs : -α < s)
    have hev : cgf X (betaMeasure α β) =ᶠ[𝓝 s]
        fun u : ℝ ↦ cgf Real.log (betaMeasure α β) u - c * u := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with u (hu : -α < u)
      have hu_mem : u ∈ integrableExpSet Real.log (betaMeasure α β) := by
        rw [integrableExpSet_log_betaMeasure hα0 hβ]; exact hu
      rw [cgf, show X = fun x ↦ Real.log x + (-c) by ext; simp [X, sub_eq_add_neg],
        mgf_add_const, Real.log_mul (mgf_pos hu_mem).ne' (Real.exp_pos _).ne',
        Real.log_exp, cgf]; ring
    have hc1 : ContDiffAt ℝ 2 (cgf Real.log (betaMeasure α β)) s :=
      contDiffAt_cgf_of_mem_interior (by
        rw [integrableExpSet_log_betaMeasure hα0 hβ, interior_Ioi]; exact hs)
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_fun_sub hc1 (by fun_prop),
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_id, ite_eq_right (by decide : (2 : ℕ) ≠ 1),
      ite_eq_right (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero,
      iteratedDeriv_cgf_log_betaMeasure hα0 hβ (by decide) hs]
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hnt_le : -t ≤ α / 2 := by rwa [abs_of_neg ht_neg] at ht
    have hdom_neg : integrableExpSet (-X) (betaMeasure α β) = Set.Iio α := by
      ext s
      simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_Iio, Pi.neg_apply, mul_neg,
        ← neg_mul]
      change -s ∈ integrableExpSet X (betaMeasure α β) ↔ s < α
      rw [hdom_X, Set.mem_Ioi]; constructor <;> intro <;> linarith
    have hIcc : Set.Icc 0 (-t) ⊆ interior (integrableExpSet (-X) (betaMeasure α β)) := by
      rw [hdom_neg, interior_Iio]; intro s hs; exact Set.mem_Iio.mpr (by linarith [hs.1, hs.2])
    obtain ⟨u, hu_mem, hcgf_u⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul
      (neg_pos.mpr ht_neg) (by simp [integral_neg, hX_int]) hIcc
    have hnu_gt : -α < -u := by linarith [hu_mem.1, hu_mem.2]
    have hshift := Real.polygamma_one_sub_shift_le hα hβ (by linarith [hu_mem.2] : -(α / 2) ≤ -u)
    have hneg_cgf : cgf X (betaMeasure α β) t = cgf (-X) (betaMeasure α β) (-t) := by
      rw [cgf_neg, neg_neg]
    rw [hneg_cgf, hcgf_u,
      show cgf (-X) (betaMeasure α β) = fun s ↦ cgf X (betaMeasure α β) (-s) from
        funext fun _ ↦ cgf_neg,
      iteratedDeriv_comp_neg 2 (cgf X (betaMeasure α β)) u,
      show (-1 : ℝ) ^ 2 • iteratedDeriv 2 (cgf X (betaMeasure α β)) (-u) =
        iteratedDeriv 2 (cgf X (betaMeasure α β)) (-u) by simp,
      hderiv2_X (-u) (Set.mem_Ioi.mpr hnu_gt), neg_sq]
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    calc (Real.polygamma 1 (α + -u) - Real.polygamma 1 (α + β + -u)) * t ^ 2 / 2
        ≤ (36 * (Real.polygamma 1 α - Real.polygamma 1 (α + β))) * t ^ 2 / 2 := by gcongr
      _ = 18 * (Real.polygamma 1 α - Real.polygamma 1 (α + β)) * t ^ 2 := by ring
  · simp
  · have ht_le : t ≤ α / 2 := by rwa [abs_of_pos ht_pos] at ht
    have hIcc : Set.Icc 0 t ⊆ interior (integrableExpSet X (betaMeasure α β)) := by
      rw [hdom_X, interior_Ioi]; intro s hs; exact Set.mem_Ioi.mpr (by linarith [hs.1])
    obtain ⟨u, hu_mem, hcgf_u⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul ht_pos hX_int hIcc
    have hshift := Real.polygamma_one_sub_shift_le hα hβ (by linarith [hu_mem.1] : -(α / 2) ≤ u)
    rw [hcgf_u, hderiv2_X u (Set.mem_Ioi.mpr (by linarith [hu_mem.1]))]
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    calc (Real.polygamma 1 (α + u) - Real.polygamma 1 (α + β + u)) * t ^ 2 / 2
        ≤ (36 * (Real.polygamma 1 α - Real.polygamma 1 (α + β))) * t ^ 2 / 2 := by gcongr
      _ = 18 * (Real.polygamma 1 α - Real.polygamma 1 (α + β)) * t ^ 2 := by ring

/-- Subexponential quadratic upper bound on the centered log-Beta MGF for `1 / 2 ≤ α`, `0 < β`,
and `|t| ≤ α / 2`. -/
theorem mgf_sub_integral_log_betaMeasure_le {α β t : ℝ} (hα : 1 / 2 ≤ α) (hβ : 0 < β)
    (ht : |t| ≤ α / 2) :
    mgf (fun x : ℝ ↦ Real.log x - (Real.digamma α - Real.digamma (α + β))) (betaMeasure α β) t ≤
      Real.exp (18 * (Real.polygamma 1 α - Real.polygamma 1 (α + β)) * t ^ 2) := by
  have hα0 : 0 < α := by linarith
  have hprob := isProbabilityMeasureBeta hα0 hβ
  have ht_gt : -α < t := by linarith [(abs_le.mp ht).1]
  have hint := integrable_exp_mul_sub_integral_log_betaMeasure hα0 hβ ht_gt
  rw [← exp_cgf hint]
  exact Real.exp_le_exp.mpr (cgf_sub_integral_log_betaMeasure_le hα hβ ht)

end SubexponentialCGF

/-! ### Section 5: Heterogeneous Chernoff Bound and Layer-Cake $L^p$ Inequality -/

section HeterogeneousConcentration

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma aemeasurable_of_local_exp_integrable {X : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, |t| ≤ a / 2 → Integrable (fun ω ↦ Real.exp (t * X ω)) P) :
    AEMeasurable X P := by
  have hsub : Set.Ioo (-(a / 2)) (a / 2) ⊆ integrableExpSet X P := fun t ht ↦
    h t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X P) :=
    interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
  exact aemeasurable_of_mem_interior_integrableExpSet h0

/-- **One-sided heterogeneous subexponential Chernoff–Bernstein bound** for a finite independent
sum whose summands satisfy `mgf (X i) P t ≤ exp (C₀ * v i * t ^ 2)` for `|t| ≤ a / 2`. -/
theorem iIndepFun.measureReal_sum_ge_le_of_localQuadraticMGF {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) {s : Finset ι} {v : ι → ℝ} {a C₀ u : ℝ}
    (ha : 0 < a) (hC₀ : 0 < C₀) (hV : 0 < ∑ i ∈ s, v i)
    (hmgf : ∀ i ∈ s, ∀ t : ℝ, |t| ≤ a / 2 →
      Integrable (fun ω ↦ Real.exp (t * X i ω)) P ∧
        mgf (X i) P t ≤ Real.exp (C₀ * v i * t ^ 2))
    (hu : 0 ≤ u) :
    P.real {ω | u ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-min (u ^ 2 / (4 * C₀ * ∑ i ∈ s, v i)) (a * u / 4)) := by
  have hprob := h_indep.isProbabilityMeasure
  set V : ℝ := ∑ i ∈ s, v i
  set t : ℝ := min (u / (2 * C₀ * V)) (a / 2)
  have ht_nn : 0 ≤ t := le_min (by positivity) (by linarith)
  have ht_abs : |t| ≤ a / 2 := (abs_of_nonneg ht_nn).symm ▸ min_le_right _ _
  have hmeas : ∀ i ∈ s, AEMeasurable (X i) P := fun i hi ↦
    aemeasurable_of_local_exp_integrable ha fun r hr ↦ (hmgf i hi r hr).1
  have hS_int := h_indep.integrable_exp_mul_fun_sum fun i hi ↦
    (hmgf i hi t ht_abs).1
  have hS_mgf : mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ Real.exp (C₀ * V * t ^ 2) := by
    rw [h_indep.mgf_sum_of_aemeasurable hmeas]
    calc ∏ i ∈ s, mgf (X i) P t
        ≤ ∏ i ∈ s, Real.exp (C₀ * v i * t ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦ (hmgf i hi t ht_abs).2
      _ = Real.exp (∑ i ∈ s, C₀ * v i * t ^ 2) := by rw [Real.exp_sum]
      _ = Real.exp (C₀ * V * t ^ 2) := by
          congr 1; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; dsimp [V]
  have hexp : -t * u + C₀ * V * t ^ 2 ≤ -min (u ^ 2 / (4 * C₀ * V)) (a * u / 4) := by
    have hCVt : C₀ * V * t ≤ u / 2 := by
      have hden : C₀ * V ≠ 0 := (mul_pos hC₀ hV).ne'
      calc C₀ * V * t ≤ C₀ * V * (u / (2 * C₀ * V)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = u / 2 := by field_simp [hden]
    have hquad : -t * u + C₀ * V * t ^ 2 ≤ -(t * u / 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hCVt ht_nn]
    have hmin : t * u / 2 = min (u ^ 2 / (4 * C₀ * V)) (a * u / 4) := by
      rw [show t * u / 2 = t * (u / 2) by ring,
        min_mul_of_nonneg _ _ (by positivity : 0 ≤ u / 2)]
      congr 1 <;> ring
    linarith
  calc P.real {ω | u ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * u) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t :=
        measure_ge_le_exp_mul_mgf u ht_nn hS_int
    _ ≤ Real.exp (-t * u) * Real.exp (C₀ * V * t ^ 2) := by gcongr
    _ = Real.exp (-t * u + C₀ * V * t ^ 2) := by rw [← Real.exp_add]
    _ ≤ Real.exp (-min (u ^ 2 / (4 * C₀ * V)) (a * u / 4)) := Real.exp_le_exp.mpr hexp

/-- **Two-sided heterogeneous subexponential Chernoff–Bernstein bound** for a finite independent
sum whose summands satisfy `mgf (X i) P t ≤ exp (C₀ * v i * t ^ 2)` for `|t| ≤ a / 2`. -/
theorem iIndepFun.measureReal_abs_sum_ge_le_of_localQuadraticMGF {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) {s : Finset ι} {v : ι → ℝ} {a C₀ u : ℝ}
    (ha : 0 < a) (hC₀ : 0 < C₀) (hV : 0 < ∑ i ∈ s, v i)
    (hmgf : ∀ i ∈ s, ∀ t : ℝ, |t| ≤ a / 2 →
      Integrable (fun ω ↦ Real.exp (t * X i ω)) P ∧
        mgf (X i) P t ≤ Real.exp (C₀ * v i * t ^ 2))
    (hu : 0 ≤ u) :
    P.real {ω | u ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-min (u ^ 2 / (4 * C₀ * ∑ i ∈ s, v i)) (a * u / 4)) := by
  have hup := h_indep.measureReal_sum_ge_le_of_localQuadraticMGF ha hC₀ hV hmgf hu
  have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) P :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hneg_mgf : ∀ i ∈ s, ∀ t : ℝ, |t| ≤ a / 2 →
      Integrable (fun ω ↦ Real.exp (t * -X i ω)) P ∧
        mgf (fun ω ↦ -X i ω) P t ≤ Real.exp (C₀ * v i * t ^ 2) := fun i hi t ht ↦ by
    have h := hmgf i hi (-t) (by simpa using ht)
    exact ⟨by simpa [mul_neg, neg_mul] using h.1,
      by simpa [show (fun ω ↦ -X i ω) = -X i from rfl, mgf_neg, neg_sq] using h.2⟩
  have hlow : P.real {ω | u ≤ -∑ i ∈ s, X i ω} ≤
      Real.exp (-min (u ^ 2 / (4 * C₀ * ∑ i ∈ s, v i)) (a * u / 4)) := by
    rw [show {ω | u ≤ -∑ i ∈ s, X i ω} = {ω | u ≤ ∑ i ∈ s, -X i ω} by
      ext ω; simp [Finset.sum_neg_distrib]]
    exact hneg_indep.measureReal_sum_ge_le_of_localQuadraticMGF ha hC₀ hV hneg_mgf hu
  exact (TauCeti.measureReal_le_abs_le_add).trans (by linarith)

/-- **Centered two-sided heterogeneous subexponential Chernoff–Bernstein bound** for sums
`∑ i ∈ s, (X i - P[X i])` under local quadratic MGF bounds on `X i - P[X i]`. -/
theorem iIndepFun.measureReal_abs_sum_sub_integral_ge_le_of_localQuadraticMGF {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) {s : Finset ι} {v : ι → ℝ} {a C₀ u : ℝ}
    (ha : 0 < a) (hC₀ : 0 < C₀) (hV : 0 < ∑ i ∈ s, v i)
    (hmgf : ∀ i ∈ s, ∀ t : ℝ, |t| ≤ a / 2 →
      Integrable (fun ω ↦ Real.exp (t * (X i ω - P[X i]))) P ∧
        mgf (fun ω ↦ X i ω - P[X i]) P t ≤ Real.exp (C₀ * v i * t ^ 2))
    (hu : 0 ≤ u) :
    P.real {ω | u ≤ |∑ i ∈ s, (X i ω - P[X i])|} ≤
      2 * Real.exp (-min (u ^ 2 / (4 * C₀ * ∑ i ∈ s, v i)) (a * u / 4)) := by
  let g : ι → ℝ → ℝ := fun i x ↦ x - P[X i]
  have hc_indep : iIndepFun (fun i ω ↦ g i (X i ω)) P :=
    h_indep.comp g fun _ ↦ measurable_id.sub measurable_const
  exact hc_indep.measureReal_abs_sum_ge_le_of_localQuadraticMGF ha hC₀ hV hmgf hu

/-- **Heterogeneous log-Beta Chernoff–Bernstein tail bound** for independent random variables
`T i` distributed as `(betaMeasure (α i) (β i)).map Real.log`. -/
theorem iIndepFun.measureReal_abs_sum_sub_of_hasLaw_map_log_betaMeasure_ge_le {T : ι → Ω → ℝ}
    (h_indep : iIndepFun T P) {s : Finset ι} (hs : s.Nonempty) {α β : ι → ℝ} {a u : ℝ}
    (ha : 0 < a) (hαa : ∀ i ∈ s, a ≤ α i) (hα : ∀ i ∈ s, 1 / 2 ≤ α i) (hβ : ∀ i ∈ s, 0 < β i)
    (hT : ∀ i ∈ s, HasLaw (T i) ((betaMeasure (α i) (β i)).map Real.log) P) (hu : 0 ≤ u) :
    P.real {ω | u ≤ |∑ i ∈ s, (T i ω - (Real.digamma (α i) - Real.digamma (α i + β i)))|} ≤
      2 * Real.exp (-min (u ^ 2 / (72 * ∑ i ∈ s,
        (Real.polygamma 1 (α i) - Real.polygamma 1 (α i + β i)))) (a * u / 4)) := by
  set v : ι → ℝ := fun i ↦ Real.polygamma 1 (α i) - Real.polygamma 1 (α i + β i)
  have hV : 0 < ∑ i ∈ s, v i :=
    Finset.sum_pos (fun i hi ↦ Real.polygamma_one_sub_pos (by linarith [hα i hi]) (hβ i hi)) hs
  have hsub_indep : iIndepFun (fun i ω ↦ T i ω -
      (Real.digamma (α i) - Real.digamma (α i + β i))) P :=
    h_indep.comp (fun i x ↦ x - (Real.digamma (α i) - Real.digamma (α i + β i)))
      fun _ ↦ measurable_id.sub measurable_const
  have hmgf : ∀ i ∈ s, ∀ t : ℝ, |t| ≤ a / 2 →
      Integrable (fun ω ↦ Real.exp (t * (T i ω -
        (Real.digamma (α i) - Real.digamma (α i + β i))))) P ∧
        mgf (fun ω ↦ T i ω - (Real.digamma (α i) - Real.digamma (α i + β i))) P t ≤
          Real.exp (18 * v i * t ^ 2) := by
    intro i hi t ht
    have hα0 : 0 < α i := by linarith [hα i hi]
    have ht_i : |t| ≤ α i / 2 := ht.trans (by linarith [hαa i hi])
    set c : ℝ := Real.digamma (α i) - Real.digamma (α i + β i)
    set f : ℝ → ℝ := fun y ↦ Real.exp (t * (y - c))
    have hf_meas : Measurable f := by dsimp [f]; fun_prop
    have hint_beta : Integrable (f ∘ Real.log) (betaMeasure (α i) (β i)) :=
      integrable_exp_mul_sub_integral_log_betaMeasure hα0 (hβ i hi)
        (by linarith [(abs_le.mp ht_i).1])
    have hint_map : Integrable f ((betaMeasure (α i) (β i)).map Real.log) :=
      (integrable_map_measure hf_meas.aestronglyMeasurable
        Real.measurable_log.aemeasurable).mpr hint_beta
    have hmgf_eq : mgf (fun ω ↦ T i ω - c) P t =
        mgf (fun x ↦ Real.log x - c) (betaMeasure (α i) (β i)) t := by
      rw [mgf, ← Function.comp_def f (T i), (hT i hi).integral_comp hf_meas.aestronglyMeasurable,
        integral_map Real.measurable_log.aemeasurable hf_meas.aestronglyMeasurable]; rfl
    refine ⟨(hT i hi).integrable_fun_comp hint_map, ?_⟩
    rw [hmgf_eq]
    exact mgf_sub_integral_log_betaMeasure_le (hα i hi) (hβ i hi) ht_i
  simpa only [show (4 : ℝ) * 18 = 72 by norm_num] using
    hsub_indep.measureReal_abs_sum_ge_le_of_localQuadraticMGF (C₀ := 18) ha (by norm_num)
      hV hmgf hu

/-- **Heterogeneous log-Beta Chernoff–Bernstein tail bound** for independent Beta random variables
`X i ~ betaMeasure (α i) (β i)` (`i ∈ s`, `s.Nonempty`). -/
theorem iIndepFun.measureReal_abs_sum_sub_log_betaMeasure_ge_le {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) {s : Finset ι} (hs : s.Nonempty) {α β : ι → ℝ} {a u : ℝ}
    (ha : 0 < a) (hαa : ∀ i ∈ s, a ≤ α i) (hα : ∀ i ∈ s, 1 / 2 ≤ α i) (hβ : ∀ i ∈ s, 0 < β i)
    (hX : ∀ i ∈ s, HasLaw (X i) (betaMeasure (α i) (β i)) P) (hu : 0 ≤ u) :
    P.real {ω | u ≤ |∑ i ∈ s, (Real.log (X i ω) - (Real.digamma (α i) -
        Real.digamma (α i + β i)))|} ≤
      2 * Real.exp (-min (u ^ 2 / (72 * ∑ i ∈ s,
        (Real.polygamma 1 (α i) - Real.polygamma 1 (α i + β i)))) (a * u / 4)) := by
  have hlog_indep : iIndepFun (fun i ω ↦ Real.log (X i ω)) P :=
    h_indep.comp (fun _ ↦ Real.log) fun _ ↦ Real.measurable_log
  exact hlog_indep.measureReal_abs_sum_sub_of_hasLaw_map_log_betaMeasure_ge_le hs ha hαa hα hβ
    (fun i hi ↦ (hasLaw_map (P := betaMeasure (α i) (β i))
      Real.measurable_log.aemeasurable).fun_comp (hX i hi)) hu

private lemma ceil_half_le_self {p : ℝ} (hp : 1 ≤ p) : (⌈p / 2⌉₊ : ℝ) ≤ p := by
  set m : ℕ := ⌈p / 2⌉₊
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have hm1 : m = 1 := by have := Nat.ceil_pos.mpr (by linarith : 0 < p / 2); omega
    rw [hm1]; simpa using hp
  · have hm_lt : ((m - 1 : ℕ) : ℝ) < p / 2 := by
      by_contra hle; push Not at hle; exact absurd (Nat.ceil_le.mpr hle) (by omega)
    have hm_le_two : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m ≤ 2 * (m - 1))
    linarith

private lemma lintegral_abs_rpow_even_le_of_two_regime_tail {S : Ω → ℝ} {A B : ℝ}
    [IsProbabilityMeasure P] (hS : AEMeasurable S P) (hA : 0 < A) (hB : 0 < B)
    (htail : ∀ u ≥ 0, P.real {ω | u ≤ |S ω|} ≤ 2 * Real.exp (-min (u ^ 2 / A) (B * u)))
    {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ ω, ENNReal.ofReal (|S ω| ^ ((2 * m : ℕ) : ℝ)) ∂P ≤
      ENNReal.ofReal
        (2 * (m.factorial : ℝ) * A ^ m + 2 * ((2 * m).factorial : ℝ) / B ^ (2 * m)) := by
  set q : ℝ := ((2 * m : ℕ) : ℝ)
  have hq_pos : 0 < q := by positivity
  rw [lintegral_rpow_eq_lintegral_meas_le_mul P (ae_of_all _ fun _ ↦ abs_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hS.norm) hq_pos]
  have hmono : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ |S ω|} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (ENNReal.ofReal (2 * Real.exp (-t ^ 2 / A) * t ^ (q - 1)) +
          ENNReal.ofReal (2 * Real.exp (-B * t) * t ^ (q - 1))) := by
    refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t (ht : 0 < t) ↦ ?_)
    have hsplit : Real.exp (-min (t ^ 2 / A) (B * t)) ≤
        Real.exp (-t ^ 2 / A) + Real.exp (-B * t) := by
      rw [← max_neg_neg]
      rcases le_total (-(t ^ 2 / A)) (-(B * t)) with h | h
      · rw [max_eq_right h, neg_mul]; linarith [Real.exp_pos (-t ^ 2 / A)]
      · rw [max_eq_left h, neg_div]; linarith [Real.exp_pos (-B * t)]
    have hP : P {ω | t ≤ |S ω|} = ENNReal.ofReal (P.real {ω | t ≤ |S ω|}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    calc P {ω | t ≤ |S ω|} * ENNReal.ofReal (t ^ (q - 1))
        ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / A) + 2 * Real.exp (-B * t)) *
            ENNReal.ofReal (t ^ (q - 1)) := by
          rw [hP]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          exact (htail t ht.le).trans (by linarith [hsplit])
      _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / A) * t ^ (q - 1)) +
            ENNReal.ofReal (2 * Real.exp (-B * t) * t ^ (q - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          ring_nf
  have hI1 : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-t ^ 2 / A) * t ^ (q - 1)) =
      ENNReal.ofReal (A ^ m * ((m - 1).factorial : ℝ)) := by
    have harg2 (t : ℝ) : -A⁻¹ * t ^ 2 = -t ^ 2 / A := by ring
    have hint : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-t ^ 2 / A) * t ^ (q - 1)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := q - 1) (by linarith) two_pos
          (inv_pos.mpr hA)).const_mul 2)
        (fun t _ ↦ by rw [Real.rpow_two, harg2 t]; ring) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by positivity)]
    congr 1
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), 2 * Real.exp (-t ^ 2 / A) * t ^ (q - 1) =
        2 * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-A⁻¹ * t ^ 2) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [← harg2 t]; ring
    have hval := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q - 1) (b := A⁻¹)
      two_pos (by linarith) (inv_pos.mpr hA)
    have hval' : ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-A⁻¹ * t ^ 2) =
        (A⁻¹) ^ (-(q - 1 + 1) / 2) * (1 / 2) * Real.Gamma ((q - 1 + 1) / 2) := by
      simpa only [neg_mul, Real.rpow_two] using hval
    have hG : Real.Gamma ((q - 1 + 1) / 2) = ((m - 1).factorial : ℝ) := by
      have hm_eq : (q - 1 + 1) / 2 = ((m - 1 : ℕ) : ℝ) + 1 := by
        dsimp [q]; rw [show (2 * m : ℕ) = 2 * ((m - 1) + 1) by omega]; push_cast; ring
      rw [hm_eq, Real.Gamma_nat_eq_factorial]
    have hAp : (A⁻¹) ^ (-(q - 1 + 1) / 2) = A ^ m := by
      rw [show -(q - 1 + 1) / 2 = -((m : ℝ)) by dsimp [q]; push_cast; ring,
        Real.inv_rpow hA.le, Real.rpow_neg hA.le, inv_inv, Real.rpow_natCast]
    rw [hcongr, hval', hG, hAp]; ring
  have hI2 : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-B * t) * t ^ (q - 1)) =
      ENNReal.ofReal (2 * (((2 * m - 1).factorial : ℝ) / B ^ (2 * m))) := by
    have hint : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-B * t) * t ^ (q - 1)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hq_pos hB).const_mul 2)
        (fun t _ ↦ by rw [neg_mul]; ring) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by positivity)]
    congr 1
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), 2 * Real.exp (-B * t) * t ^ (q - 1) =
        2 * ∫ t in Set.Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-(B * t)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [neg_mul]; ring
    have hG : Real.Gamma q = ((2 * m - 1).factorial : ℝ) := by
      have hq_eq : q = ((2 * m - 1 : ℕ) : ℝ) + 1 := by
        dsimp [q]; rw [show (2 * m : ℕ) = (2 * m - 1) + 1 by omega]; push_cast; ring
      rw [hq_eq, Real.Gamma_nat_eq_factorial]
    have hBp : (1 / B) ^ q = (B ^ (2 * m))⁻¹ := by
      rw [one_div, Real.inv_rpow hB.le]
      dsimp [q]
      rw [Real.rpow_natCast]
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hq_pos hB, hG, hBp]; ring
  have hfac1 : (m : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
    simpa [Nat.cast_mul] using
      congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : m ≠ 0))
  have hfac2 : (2 * m : ℝ) * ((2 * m - 1).factorial : ℝ) = ((2 * m).factorial : ℝ) := by
    simpa [Nat.cast_mul] using
      congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred (by omega : 2 * m ≠ 0))
  have hsum_lint := hmono.trans_eq (by rw [lintegral_add_left (by fun_prop), hI1, hI2])
  refine (mul_le_mul_right hsum_lint _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hq_pos.le]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  calc q * (A ^ m * ((m - 1).factorial : ℝ) + 2 * (((2 * m - 1).factorial : ℝ) / B ^ (2 * m)))
      = 2 * ((m : ℝ) * ((m - 1).factorial : ℝ)) * A ^ m +
          2 * ((2 * m : ℝ) * ((2 * m - 1).factorial : ℝ)) / B ^ (2 * m) := by
        dsimp [q]; push_cast; ring
    _ = 2 * (m.factorial : ℝ) * A ^ m + 2 * ((2 * m).factorial : ℝ) / B ^ (2 * m) := by
        rw [hfac1, hfac2]

/-- Any random variable with a two-regime subexponential tail belongs to `L^p(P)` for every
real `1 ≤ p`. -/
theorem memLp_of_two_regime_tail [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : AEMeasurable S P)
    {A B p : ℝ} (hA : 0 < A) (hB : 0 < B)
    (htail : ∀ u ≥ 0, P.real {ω | u ≤ |S ω|} ≤ 2 * Real.exp (-min (u ^ 2 / A) (B * u)))
    (hp : 1 ≤ p) :
    MemLp S (ENNReal.ofReal p) P := by
  set m : ℕ := ⌈p / 2⌉₊
  have hm : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
  set q : ℝ := ((2 * m : ℕ) : ℝ)
  have hq_pos : 0 < q := by positivity
  have hpq : p ≤ q := by
    have hceil := Nat.le_ceil (p / 2)
    have hq_eq : q = 2 * (m : ℝ) := by dsimp [q]; push_cast; ring
    linarith
  have hlint := lintegral_abs_rpow_even_le_of_two_regime_tail hS hA hB htail hm
  have heLp_q : eLpNorm S (ENNReal.ofReal q) P < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hq_pos]) ENNReal.ofReal_ne_top
      hS.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le]
    have hcongr : ∫⁻ ω, ‖S ω‖ₑ ^ q ∂P = ∫⁻ ω, ENNReal.ofReal (|S ω| ^ q) ∂P :=
      lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
    rw [hcongr]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hlint.trans_lt ENNReal.ofReal_lt_top).ne
  have hmem_q : MemLp S (ENNReal.ofReal q) P := memLp_iff_eLpNorm_of_isFiniteMeasure.mpr heLp_q
  exact hmem_q.mono_exponent (ENNReal.ofReal_le_ofReal hpq)

/-- **Layer-cake $L^p$ moment bound from a two-regime subexponential tail**: if
`P.real {ω | u ≤ |S ω|} ≤ 2 * exp (-min (u ^ 2 / A) (B * u))` for all `u ≥ 0` (`0 < A`, `0 < B`),
then for all `1 ≤ p`, `(∫ ω, |S ω| ^ p ∂P) ^ (1 / p) ≤ 6 * (√(p * A) + p / B)`. -/
theorem rpow_integral_abs_rpow_le_of_two_regime_tail [IsProbabilityMeasure P] {S : Ω → ℝ}
    (hS : AEMeasurable S P) {A B p : ℝ} (hA : 0 < A) (hB : 0 < B)
    (htail : ∀ u ≥ 0, P.real {ω | u ≤ |S ω|} ≤ 2 * Real.exp (-min (u ^ 2 / A) (B * u)))
    (hp : 1 ≤ p) :
    (∫ ω, |S ω| ^ p ∂P) ^ (1 / p) ≤ 6 * (Real.sqrt (p * A) + p / B) := by
  set m : ℕ := ⌈p / 2⌉₊
  have hm : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
  have hm_le_p : (m : ℝ) ≤ p := ceil_half_le_self hp
  set q : ℝ := ((2 * m : ℕ) : ℝ)
  have hq_pos : 0 < q := by positivity
  have h2_le_q : 2 ≤ q := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [q]; push_cast; linarith
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpq : p ≤ q := by
    have hceil := Nat.le_ceil (p / 2)
    have hq_eq : q = 2 * (m : ℝ) := by dsimp [q]; push_cast; ring
    linarith
  have hmem_q := memLp_of_two_regime_tail hS hA hB htail (hp.trans hpq)
  have hLp_mono : (∫ ω, |S ω| ^ p ∂P) ^ (1 / p) ≤ (∫ ω, |S ω| ^ q ∂P) ^ (1 / q) := by
    have hto := ENNReal.toReal_mono hmem_q.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq))
    rw [toReal_eLpNorm, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by simp [hp_pos]) ENNReal.ofReal_ne_top
        hS.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (by simp [hq_pos]) ENNReal.ofReal_ne_top
        hS.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq_pos.le] at hto
    simpa only [Real.norm_eq_abs, one_div] using hto
  have hint_q : Integrable (fun ω ↦ |S ω| ^ q) P := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using
      hmem_q.integrable_norm_rpow (by simp [hq_pos]) ENNReal.ofReal_ne_top
  have hbound_q : ∫ ω, |S ω| ^ q ∂P ≤
      2 * (m.factorial : ℝ) * A ^ m + 2 * ((2 * m).factorial : ℝ) / B ^ (2 * m) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
      hint_q.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (lintegral_abs_rpow_even_le_of_two_regime_tail hS hA hB htail hm)
  have hfac1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hfac2 : ((2 * m).factorial : ℝ) ≤ (2 * m : ℝ) ^ (2 * m) := by
    exact_mod_cast Nat.factorial_le_pow (2 * m)
  have hbound_pow : ∫ ω, |S ω| ^ q ∂P ≤
      4 * max ((m * A) ^ m) ((2 * (m : ℝ) / B) ^ (2 * m)) := by
    have ht1 : 2 * (m.factorial : ℝ) * A ^ m ≤ 2 * (m * A) ^ m := by
      calc 2 * (m.factorial : ℝ) * A ^ m ≤ 2 * (m : ℝ) ^ m * A ^ m := by gcongr
        _ = 2 * (m * A) ^ m := by rw [mul_pow]; ring
    have ht2 : 2 * ((2 * m).factorial : ℝ) / B ^ (2 * m) ≤ 2 * (2 * (m : ℝ) / B) ^ (2 * m) := by
      calc 2 * ((2 * m).factorial : ℝ) / B ^ (2 * m)
          ≤ 2 * (2 * m : ℝ) ^ (2 * m) / B ^ (2 * m) := by gcongr
        _ = 2 * (2 * (m : ℝ) / B) ^ (2 * m) := by rw [div_pow]; ring
    calc ∫ ω, |S ω| ^ q ∂P
        ≤ 2 * (m * A) ^ m + 2 * (2 * (m : ℝ) / B) ^ (2 * m) := hbound_q.trans (add_le_add ht1 ht2)
      _ ≤ 2 * max ((m * A) ^ m) ((2 * (m : ℝ) / B) ^ (2 * m)) +
            2 * max ((m * A) ^ m) ((2 * (m : ℝ) / B) ^ (2 * m)) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = 4 * max ((m * A) ^ m) ((2 * (m : ℝ) / B) ^ (2 * m)) := by ring
  have hr1 : ((m * A) ^ m) ^ (1 / q) = Real.sqrt (m * A) := by
    rw [← Real.rpow_natCast (m * A) m, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    congr 1; dsimp [q]; push_cast
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp [hm_ne]
  have hr2 : ((2 * (m : ℝ) / B) ^ (2 * m)) ^ (1 / q) = 2 * (m : ℝ) / B := by
    rw [← Real.rpow_natCast (2 * (m : ℝ) / B) (2 * m), ← Real.rpow_mul (by positivity)]
    rw [show (((2 * m : ℕ) : ℝ) * (1 / q)) = 1 by dsimp [q]; field_simp [hq_pos.ne'],
      Real.rpow_one]
  have hmax_pow : (max ((m * A) ^ m) ((2 * (m : ℝ) / B) ^ (2 * m))) ^ (1 / q) =
      max (Real.sqrt (m * A)) (2 * (m : ℝ) / B) := by
    rcases le_total ((m * A) ^ m) ((2 * (m : ℝ) / B) ^ (2 * m)) with h | h
    · have hpow := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1 / q)
      rw [hr1, hr2] at hpow
      rw [max_eq_right h, hr2, max_eq_right hpow]
    · have hpow := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1 / q)
      rw [hr1, hr2] at hpow
      rw [max_eq_left h, hr1, max_eq_left hpow]
  have h4_pow : (4 : ℝ) ^ (1 / q) ≤ 2 := by
    calc (4 : ℝ) ^ (1 / q) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            ((one_div_le_one_div hq_pos two_pos).mpr h2_le_q)
      _ = 2 := by norm_num
  have hroot : (∫ ω, |S ω| ^ q ∂P) ^ (1 / q) ≤
      2 * (Real.sqrt (m * A) + 2 * (m : ℝ) / B) := by
    calc (∫ ω, |S ω| ^ q ∂P) ^ (1 / q)
        ≤ (4 * max ((m * A) ^ m) ((2 * (m : ℝ) / B) ^ (2 * m))) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
            hbound_pow (by positivity)
      _ = (4 : ℝ) ^ (1 / q) * max (Real.sqrt (m * A)) (2 * (m : ℝ) / B) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), hmax_pow]
      _ ≤ 2 * max (Real.sqrt (m * A)) (2 * (m : ℝ) / B) :=
          mul_le_mul_of_nonneg_right h4_pow (by positivity)
      _ ≤ 2 * (Real.sqrt (m * A) + 2 * (m : ℝ) / B) := by
          gcongr
          exact max_le (le_add_of_nonneg_right (by positivity))
            (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hm_bound : 2 * (Real.sqrt (m * A) + 2 * (m : ℝ) / B) ≤
      6 * (Real.sqrt (p * A) + p / B) := by
    have hsq_le : Real.sqrt (m * A) ≤ Real.sqrt (p * A) := by gcongr
    have hdiv_le : 2 * (m : ℝ) / B ≤ 2 * (p / B) := by rw [mul_div_assoc]; gcongr
    linarith [Real.sqrt_nonneg (p * A), div_nonneg hp_pos.le hB.le]
  exact hLp_mono.trans (hroot.trans hm_bound)

/-- **Heterogeneous log-Beta $L^p$ moment bound** (`1 ≤ p`) for independent Beta random variables
`X i ~ betaMeasure (α i) (β i)` (`i ∈ s`, `s.Nonempty`). -/
theorem iIndepFun.rpow_integral_abs_rpow_sum_sub_log_betaMeasure_le {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) {s : Finset ι} (hs : s.Nonempty) {α β : ι → ℝ} {a p : ℝ}
    (ha : 0 < a) (hαa : ∀ i ∈ s, a ≤ α i) (hα : ∀ i ∈ s, 1 / 2 ≤ α i) (hβ : ∀ i ∈ s, 0 < β i)
    (hX : ∀ i ∈ s, HasLaw (X i) (betaMeasure (α i) (β i)) P) (hp : 1 ≤ p) :
    (∫ ω, |∑ i ∈ s, (Real.log (X i ω) - (Real.digamma (α i) -
        Real.digamma (α i + β i)))| ^ p ∂P) ^ (1 / p) ≤
      6 * (Real.sqrt (p * (72 * ∑ i ∈ s,
        (Real.polygamma 1 (α i) - Real.polygamma 1 (α i + β i)))) + 4 * p / a) := by
  have hprob := h_indep.isProbabilityMeasure
  set A : ℝ := 72 * ∑ i ∈ s, (Real.polygamma 1 (α i) - Real.polygamma 1 (α i + β i))
  set B : ℝ := a / 4
  have hA : 0 < A := mul_pos (by norm_num)
    (Finset.sum_pos (fun i hi ↦ Real.polygamma_one_sub_pos (by linarith [hα i hi]) (hβ i hi)) hs)
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, (Real.log (X i ω) -
      (Real.digamma (α i) - Real.digamma (α i + β i)))) P :=
    Finset.aemeasurable_fun_sum s fun i hi ↦
      (Real.measurable_log.sub measurable_const).comp_aemeasurable (hX i hi).aemeasurable
  have htail : ∀ u ≥ 0, P.real {ω | u ≤ |∑ i ∈ s, (Real.log (X i ω) -
      (Real.digamma (α i) - Real.digamma (α i + β i)))|} ≤
        2 * Real.exp (-min (u ^ 2 / A) (B * u)) := fun u hu ↦ by
    simpa only [B, show a / 4 * u = a * u / 4 by ring] using
      h_indep.measureReal_abs_sum_sub_log_betaMeasure_ge_le hs ha hαa hα hβ hX hu
  simpa only [show p / B = 4 * p / a by dsimp [B]; ring] using
    rpow_integral_abs_rpow_le_of_two_regime_tail hS_meas hA (by positivity : 0 < B) htail hp

end HeterogeneousConcentration

/-! ### Section 6: Negative Fractional Moments and Central Fourth Moment of Beta -/

section BetaMoments

/-- Exact integrability criterion for real powers `x ^ q` under `betaMeasure α β` (`0 < α`,
`0 < β`): integrable iff `0 < α + q`. -/
theorem integrable_rpow_betaMeasure_iff {α β q : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ x ^ q) (betaMeasure α β) ↔ 0 < α + q := by
  simpa [Real.rpow_zero, mul_one, add_zero, hβ] using
    integrable_rpow_mul_one_sub_rpow_betaMeasure_iff (q := q) (s := 0) hα hβ

/-- Exact `-(1 / 4)` moment of `betaMeasure α β` for `1 / 4 < α` and `0 < β`. -/
theorem integral_rpow_neg_quarter_betaMeasure {α β : ℝ} (hα : 1 / 4 < α) (hβ : 0 < β) :
    ∫ x, x ^ (-(1 / 4 : ℝ)) ∂betaMeasure α β =
      (Real.Gamma (α - 1 / 4) / Real.Gamma α) *
        (Real.Gamma (α + β) / Real.Gamma (α + β - 1 / 4)) := by
  have hα0 : 0 < α := by linarith
  have h := integral_rpow_mul_one_sub_rpow_betaMeasure (q := -(1 / 4 : ℝ)) (s := 0)
    hα0 hβ (by linarith) (by linarith)
  simp only [Real.rpow_zero, mul_one, add_zero] at h
  rw [h, beta, beta, show α + -(1 / 4 : ℝ) = α - 1 / 4 by ring,
    show α - 1 / 4 + β = α + β - 1 / 4 by ring]
  have h1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have h2 : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have h3 : Real.Gamma (α - 1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h4 : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα0 hβ)).ne'
  have h5 : Real.Gamma (α + β - 1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [h1, h2, h3, h4, h5]

/-- Wendel upper bound on the `-(1 / 4)` moment of `betaMeasure α β` for `1 / 2 ≤ α` and `0 < β`:
`∫ x, x ^ (-(1 / 4 : ℝ)) ∂betaMeasure α β ≤ 2 * ((α + β) / α) ^ (1 / 4 : ℝ)`. -/
theorem integral_rpow_neg_quarter_betaMeasure_le {α β : ℝ} (hα : 1 / 2 ≤ α) (hβ : 0 < β) :
    ∫ x, x ^ (-(1 / 4 : ℝ)) ∂betaMeasure α β ≤ 2 * ((α + β) / α) ^ (1 / 4 : ℝ) := by
  have hα0 : 0 < α := by linarith
  have hx : 0 < α - 1 / 4 := by linarith
  have hy : 0 < α + β - 1 / 4 := by linarith
  have hs : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hw1 := Real.mul_rpow_le_Gamma_add_div_Gamma hx hs
  rw [show α - 1 / 4 + 1 / 4 = α by ring] at hw1
  have hf1 : Real.Gamma (α - 1 / 4) / Real.Gamma α ≤ 2 * α ^ (-(1 / 4 : ℝ)) := by
    calc Real.Gamma (α - 1 / 4) / Real.Gamma α
        = (Real.Gamma α / Real.Gamma (α - 1 / 4))⁻¹ := by rw [inv_div]
      _ ≤ ((α - 1 / 4) * α ^ ((1 / 4 : ℝ) - 1))⁻¹ := inv_anti₀ (by positivity) hw1
      _ = (α / (α - 1 / 4)) * α ^ (-(1 / 4 : ℝ)) := by
          have hpow : α ^ (-((1 / 4 : ℝ) - 1)) = α * α ^ (-(1 / 4 : ℝ)) := by
            calc α ^ (-((1 / 4 : ℝ) - 1))
                = α ^ ((1 : ℝ) + -(1 / 4 : ℝ)) := by congr 1; ring
              _ = α ^ (1 : ℝ) * α ^ (-(1 / 4 : ℝ)) := Real.rpow_add hα0 _ _
              _ = α * α ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_one]
          rw [mul_inv, ← Real.rpow_neg hα0.le, hpow]; ring
      _ ≤ 2 * α ^ (-(1 / 4 : ℝ)) := by gcongr; rw [div_le_iff₀ hx]; linarith
  have hw2 := Real.Gamma_add_div_Gamma_le_rpow hy hs
  rw [show α + β - 1 / 4 + 1 / 4 = α + β by ring] at hw2
  have hf2 : Real.Gamma (α + β) / Real.Gamma (α + β - 1 / 4) ≤ (α + β) ^ (1 / 4 : ℝ) :=
    hw2.trans (Real.rpow_le_rpow hy.le (by linarith) (by norm_num))
  rw [integral_rpow_neg_quarter_betaMeasure (by linarith) hβ]
  calc (Real.Gamma (α - 1 / 4) / Real.Gamma α) *
        (Real.Gamma (α + β) / Real.Gamma (α + β - 1 / 4))
      ≤ (2 * α ^ (-(1 / 4 : ℝ))) * (α + β) ^ (1 / 4 : ℝ) :=
        mul_le_mul hf1 hf2 (div_pos (Real.Gamma_pos_of_pos (add_pos hα0 hβ))
          (Real.Gamma_pos_of_pos hy)).le (by positivity)
    _ = 2 * ((α + β) / α) ^ (1 / 4 : ℝ) := by
        rw [Real.div_rpow (add_pos hα0 hβ).le hα0.le, Real.rpow_neg hα0.le, div_eq_mul_inv]; ring

/-- Half-integer specialization of `integral_rpow_neg_quarter_betaMeasure_le` at `α = (j + 1) / 2`
(`j : ℕ`, `0 < β`). -/
theorem integral_rpow_neg_quarter_betaMeasure_half_succ_le (j : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∫ x, x ^ (-(1 / 4 : ℝ)) ∂betaMeasure (((j : ℝ) + 1) / 2) β ≤
      4 * ((((j : ℝ) + 1) / 2 + β) / (((j : ℝ) + 1) / 2)) ^ (1 / 4 : ℝ) := by
  have hj : (1 / 2 : ℝ) ≤ ((j : ℝ) + 1) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := integral_rpow_neg_quarter_betaMeasure_le hj hβ
  have hpos : 0 ≤ ((((j : ℝ) + 1) / 2 + β) / (((j : ℝ) + 1) / 2)) ^ (1 / 4 : ℝ) := by positivity
  linarith

/-- Sharp upper bound on the fourth central moment of `betaMeasure α β` (`0 < α`, `0 < β`):
`centralMoment id 4 (betaMeasure α β) ≤ 1 / (4 * (α + β) ^ 2)`. -/
theorem centralMoment_id_four_betaMeasure_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    centralMoment id 4 (betaMeasure α β) ≤ 1 / (4 * (α + β) ^ 2) := by
  rw [centralMoment_id_four_betaMeasure hα hβ]
  set S : ℝ := α + β
  have hS : 0 < S := add_pos hα hβ
  set p : ℝ := α * β
  have hp_le : p ≤ S ^ 2 / 4 := by dsimp [p, S]; linarith [sq_nonneg (α - β)]
  have hinner_nn : 0 ≤ p * (S - 6) + 2 * S ^ 2 := by nlinarith [mul_pos hα hβ]
  have hinner_le : p * (S - 6) + 2 * S ^ 2 ≤ (S ^ 2 / 4) * S + 2 * S ^ 2 := by
    nlinarith [mul_pos hα hβ]
  have hnum_le : 3 * p * (p * (S - 6) + 2 * S ^ 2) ≤ (3 * S ^ 5 + 24 * S ^ 4) / 16 := by
    calc 3 * p * (p * (S - 6) + 2 * S ^ 2)
        ≤ 3 * (S ^ 2 / 4) * ((S ^ 2 / 4) * S + 2 * S ^ 2) :=
          mul_le_mul (by linarith) hinner_le hinner_nn (by positivity)
      _ = (3 * S ^ 5 + 24 * S ^ 4) / 16 := by ring
  rw [div_le_div_iff₀ (by positivity : 0 < S ^ 4 * (S + 1) * (S + 2) * (S + 3)) (by positivity)]
  have hpoly : 4 * (S ^ 4 * (S + 1) * (S + 2) * (S + 3)) - (3 * S ^ 5 + 24 * S ^ 4) * S ^ 2 =
      S ^ 4 * (S ^ 3 + 44 * S + 24) := by ring
  have hstep : 3 * p * (p * (S - 6) + 2 * S ^ 2) * (4 * S ^ 2) ≤
      ((3 * S ^ 5 + 24 * S ^ 4) * S ^ 2) / 4 := by
    calc 3 * p * (p * (S - 6) + 2 * S ^ 2) * (4 * S ^ 2)
        ≤ ((3 * S ^ 5 + 24 * S ^ 4) / 16) * (4 * S ^ 2) :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = ((3 * S ^ 5 + 24 * S ^ 4) * S ^ 2) / 4 := by ring
  have hnonneg : 0 ≤ S ^ 4 * (S ^ 3 + 44 * S + 24) := by positivity
  linarith

/-- Fourth central moment bound `∫ x, (x - α / (α + β)) ^ 4 ∂betaMeasure α β ≤ 2 / (α + β) ^ 2`
for all `α > 0` and `β > 0`. -/
theorem integral_sub_pow_four_betaMeasure_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, (x - α / (α + β)) ^ 4 ∂betaMeasure α β ≤ 2 / (α + β) ^ 2 := by
  have hcm : ∫ x, (x - α / (α + β)) ^ 4 ∂betaMeasure α β =
      centralMoment id 4 (betaMeasure α β) := by
    simp [centralMoment, integral_id_betaMeasure hα hβ]
  rw [hcm]
  calc centralMoment id 4 (betaMeasure α β)
      ≤ 1 / (4 * (α + β) ^ 2) := centralMoment_id_four_betaMeasure_le hα hβ
    _ ≤ 2 / (α + β) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (α + β)]

end BetaMoments

/-! ### Section 7: Concrete `Beta(1, 1)` Witnesses and Subexponential Sharpness -/

section ConcreteWitnesses

/-- Exact log-mean of `Beta(1, 1)`: `∫ x, Real.log x ∂betaMeasure 1 1 = -1`. -/
theorem integral_log_betaMeasure_one_one :
    ∫ x, Real.log x ∂betaMeasure 1 1 = -1 := by
  rw [integral_log_betaMeasure one_pos one_pos,
    Real.digamma_apply_add_one fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]]; ring

/-- Exact log-variance of `Beta(1, 1)`: `variance Real.log (betaMeasure 1 1) = 1`. -/
theorem variance_log_betaMeasure_one_one :
    variance Real.log (betaMeasure 1 1) = 1 := by
  rw [variance_log_betaMeasure one_pos one_pos, Real.polygamma_add_one_of_pos le_rfl one_pos]
  norm_num [Nat.factorial]

/-- Exact higher log-cumulants (`2 ≤ m`) of `Beta(1, 1)`:
`cumulant Real.log m (betaMeasure 1 1) = (-1 : ℝ) ^ m * ((m - 1).factorial : ℝ)`. -/
theorem cumulant_log_betaMeasure_one_one {m : ℕ} (hm : 2 ≤ m) :
    cumulant Real.log m (betaMeasure 1 1) = (-1 : ℝ) ^ m * ((m - 1).factorial : ℝ) := by
  rw [cumulant_log_betaMeasure one_pos one_pos (by omega),
    Real.polygamma_add_one_of_pos (by omega) one_pos, one_pow, div_one]
  have hpow : -((-1 : ℝ) ^ (m - 1)) = (-1 : ℝ) ^ m := by
    rw [← neg_one_mul, ← pow_succ', show m - 1 + 1 = m by omega]
  rw [sub_add_cancel_left, ← neg_mul, hpow]

/-- Exact log-MGF of `Beta(1, 1)` for `-1 < t`: `mgf Real.log (betaMeasure 1 1) t = (1 + t)⁻¹`. -/
theorem mgf_log_betaMeasure_one_one {t : ℝ} (ht : -1 < t) :
    mgf Real.log (betaMeasure 1 1) t = (1 + t)⁻¹ := by
  rw [mgf_log_betaMeasure one_pos one_pos ht, show (1 : ℝ) + 1 + t = (1 + t) + 1 by ring,
    Real.Gamma_add_one (by linarith : (1 + t) ≠ 0), Real.Gamma_one,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
  have hΓ : Real.Gamma (1 + t) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hΓ, (by linarith : 1 + t ≠ 0)]

/-- Sharpness of the `Ioi (-α)` integrability threshold at `α = β = 1`:
`-1 ∉ integrableExpSet Real.log (betaMeasure 1 1)`. -/
theorem not_mem_integrableExpSet_log_betaMeasure_one_one :
    (-1 : ℝ) ∉ integrableExpSet Real.log (betaMeasure 1 1) := by
  rw [integrableExpSet_log_betaMeasure one_pos one_pos]; simp

/-- Layer-cake $L^p$ upper bound for centered `Real.log` under `Beta(1, 1)` (`1 ≤ p`):
`(∫ x, |Real.log x + 1| ^ p ∂betaMeasure 1 1) ^ (1 / p) ≤ 6 * (Real.sqrt (p * 72) + 4 * p)`. -/
theorem rpow_integral_abs_rpow_log_add_one_betaMeasure_one_one_le {p : ℝ} (hp : 1 ≤ p) :
    (∫ x, |Real.log x + 1| ^ p ∂betaMeasure 1 1) ^ (1 / p) ≤
      6 * (Real.sqrt (p * 72) + 4 * p) := by
  have hprob : IsProbabilityMeasure (betaMeasure 1 1) := isProbabilityMeasureBeta one_pos one_pos
  have htail : ∀ u ≥ 0, (betaMeasure 1 1).real {x | u ≤ |Real.log x + 1|} ≤
      2 * Real.exp (-min (u ^ 2 / 72) ((1 / 4 : ℝ) * u)) := fun u hu ↦ by
    let X : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    have hindep : iIndepFun X (betaMeasure 1 1) := by
      rw [iIndepFun_iff]
      intro s f' _
      rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j _ ↦ Subsingleton.elim j i⟩]
        simp
    have hbd := hindep.measureReal_abs_sum_sub_log_betaMeasure_ge_le
      (s := Finset.univ) Finset.univ_nonempty (α := fun _ ↦ 1) (β := fun _ ↦ 1) (a := 1)
      (u := u) one_pos (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ one_pos)
      (fun _ _ ↦ HasLaw.id) hu
    have hvar : Real.polygamma 1 1 - Real.polygamma 1 (1 + 1) = 1 := by
      rw [Real.polygamma_add_one_of_pos le_rfl one_pos]; norm_num [Nat.factorial]
    have hmean1 : Real.digamma 1 - Real.digamma (1 + 1) = -1 := by
      rw [Real.digamma_apply_add_one fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]]; ring
    simp only [Finset.univ_unique, Finset.sum_singleton, X, hmean1, hvar, sub_neg_eq_add,
      one_mul] at hbd
    simpa only [mul_one, show u / 4 = (1 / 4 : ℝ) * u by ring] using hbd
  simpa only [show p / (1 / 4 : ℝ) = 4 * p by ring] using
    rpow_integral_abs_rpow_le_of_two_regime_tail (S := fun x ↦ Real.log x + 1)
      (A := 72) (B := 1 / 4) (Real.measurable_log.add measurable_const).aemeasurable
      (by norm_num) (by norm_num) htail hp

/-- Linear-in-`p` lower bound witness showing `‖Real.log X + 1‖_p` under `Beta(1, 1)` grows at
least linearly in `p` (`1 ≤ p`):
`Real.exp (-2) * p ≤ (∫ x, |Real.log x + 1| ^ p ∂betaMeasure 1 1) ^ (1 / p)`. -/
theorem le_rpow_integral_abs_rpow_log_add_one_betaMeasure_one_one {p : ℝ} (hp : 1 ≤ p) :
    Real.exp (-2) * p ≤ (∫ x, |Real.log x + 1| ^ p ∂betaMeasure 1 1) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hprob := isProbabilityMeasureBeta one_pos one_pos
  have hint : Integrable (fun x : ℝ ↦ |Real.log x + 1| ^ p) (betaMeasure 1 1) := by
    have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun x ↦ Real.log x + 1) (betaMeasure 1 1)) := by
      simpa only [integrableExpSet_add_const] using
        zero_mem_interior_integrableExpSet_log_betaMeasure one_pos one_pos
    have hle : ENNReal.ofReal p ≤ ((⌈p⌉₊ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_natCast, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil p)
    have hmem := (memLp_of_mem_interior_integrableExpSet h0 ⌈p⌉₊).mono_exponent hle
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
      hmem.integrable_norm_rpow (by simp [hp_pos]) ENNReal.ofReal_ne_top
  set u : ℝ := Real.exp (-(p + 1))
  have hu_pos : 0 < u := Real.exp_pos _
  have hsub : Set.Ioo 0 u ⊆ {x : ℝ | p ≤ |Real.log x + 1|} := fun x ⟨hx0, hxu⟩ ↦ by
    have hlog := Real.log_le_log hx0 hxu.le
    rw [Real.log_exp] at hlog
    exact (le_neg.mpr (by linarith : Real.log x + 1 ≤ -p)).trans (neg_le_abs _)
  have hmeas_Ioo : (betaMeasure 1 1).real (Set.Ioo 0 u) = u := by
    have hsdiff : Set.Iio u \ Set.Iic 0 = Set.Ioo 0 u := by ext x; simp
    have hsub0 : Set.Iic (0 : ℝ) ⊆ Set.Iio u := fun x hx ↦ lt_of_le_of_lt hx hu_pos
    have hIic0 : (uniformMeasure 0 1) (Set.Iic 0) = 0 := by
      rw [uniformMeasure_apply]
      have hemp : Set.Iic (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2; linarith
      simp [hemp]
    rw [betaMeasure_one_one, Measure.real, ← hsdiff,
      measure_sdiff hsub0 measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
      uniformMeasure_Iio zero_lt_one (Real.exp_le_one_iff.mpr (by linarith)), hIic0,
      tsub_zero, show (u - 0) / (1 - 0) = u by ring, ENNReal.toReal_ofReal hu_pos.le]
  have hmarkov : p ^ p * (betaMeasure 1 1).real {x | p ≤ |Real.log x + 1|} ≤
      ∫ x, |Real.log x + 1| ^ p ∂betaMeasure 1 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx ↦ ?_)
      (Real.rpow_nonneg hp_pos.le p)) (mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hint (p ^ p))
    exact Real.rpow_le_rpow hp_pos.le hx hp_pos.le
  have hpow_ge : p ^ p * u ≤ ∫ x, |Real.log x + 1| ^ p ∂betaMeasure 1 1 := by
    calc p ^ p * u = p ^ p * (betaMeasure 1 1).real (Set.Ioo 0 u) := by rw [hmeas_Ioo]
      _ ≤ p ^ p * (betaMeasure 1 1).real {x | p ≤ |Real.log x + 1|} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.rpow_nonneg hp_pos.le p)
      _ ≤ ∫ x, |Real.log x + 1| ^ p ∂betaMeasure 1 1 := hmarkov
  have hroot := Real.rpow_le_rpow (by positivity) hpow_ge (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (Real.rpow_nonneg hp_pos.le p) hu_pos.le,
    ← Real.rpow_mul hp_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hroot
  have hexp_ge : Real.exp (-2) ≤ u ^ (1 / p) := by
    rw [show u ^ (1 / p) = Real.exp (-1 - 1 / p) by
      dsimp [u]; rw [← Real.exp_mul]; congr 1; field_simp [hp_pos.ne']; ring, Real.exp_le_exp]
    linarith [div_le_one_of_le₀ hp (by positivity : 0 ≤ p)]
  calc Real.exp (-2) * p = p * Real.exp (-2) := by ring
    _ ≤ p * u ^ (1 / p) := mul_le_mul_of_nonneg_left hexp_ge hp_pos.le
    _ ≤ (∫ x, |Real.log x + 1| ^ p ∂betaMeasure 1 1) ^ (1 / p) := hroot

end ConcreteWitnesses

end ProbabilityTheory
