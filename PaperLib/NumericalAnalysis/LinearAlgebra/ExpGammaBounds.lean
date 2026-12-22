module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Elementary Exponential and Incomplete-Gamma Inequalities

This module collects self-contained scalar exponential inequalities and regularized
incomplete-Gamma monotonicity bounds used in the analysis of weighted exponential small-ball
probabilities:

1. **Scalar exponential inequalities (`Real`)**:
   - `Real.exp_neg_ge_one_sub_add_half_sq`: two-sided quadratic Taylor remainder bounds
     `1 - x ≤ exp (-x) ≤ 1 - x + x ^ 2 / 2`.
   - `Real.pow_five_alpha_exp_le_one_sub_exp`: `(α * exp (1 - α)) ^ 5 ≤ 1 - exp (-α)` on
     `(0, 1 / 2]`.
   - `Real.exp_neg_half_mul_add_div_exp_le_one`: `exp (-z / 2) + z / exp 1 ≤ 1` on `[0, 1]`.
   - `Real.div_sub_exp_div_le_one_sub_exp_div`: `(1 - exp (-α * r)) / r ≤ 1 - exp (-α / r)` for
     `0 < r < 1` and `0 < α ≤ 1 / 2`.
2. **Erlang / regularized incomplete-Gamma bounds (`ProbabilityTheory`)**:
   - `ProbabilityTheory.regularizedGamma_natCast_self_add_one_lt`: strict decrease of
     `regularizedGamma m m` with `m ≥ 1`, giving
     `ProbabilityTheory.exp_neg_one_le_one_sub_regularizedGamma_natCast`.
   - `ProbabilityTheory.regularizedGamma_natCast_mul_le`:
     `regularizedGamma m (m * y) ≤ 1 - exp (-y)` for all `m ≥ 2` and `y ∈ [0, 1]`.

## Main declarations

- `Real.exp_neg_ge_one_sub_add_half_sq`, `Real.pow_five_alpha_exp_le_one_sub_exp`,
  `Real.exp_neg_half_mul_add_div_exp_le_one`, `Real.div_sub_exp_div_le_one_sub_exp_div`.
- `ProbabilityTheory.regularizedGamma_natCast_self_add_one_lt`,
  `ProbabilityTheory.exp_neg_one_le_one_sub_regularizedGamma_natCast`,
  `ProbabilityTheory.regularizedGamma_natCast_mul_le`.

## References

* Noah Amsel, Pratyush Avi, Tyler Chen, Feyza Duman Keles, Chinmay Hegde, et al., *Query
  Efficient Structured Matrix Learning*, arXiv:2507.19290 (2026) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Real

/-- Two-sided Taylor bounds `1 - x ≤ Real.exp (-x) ≤ 1 - x + x ^ 2 / 2` for `0 ≤ x`. -/
theorem exp_neg_ge_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    1 - x ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-x)], ?_⟩
  let g : ℝ → ℝ := fun t ↦ (1 - t + t ^ 2 / 2) - Real.exp (-t)
  have hg_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (t - 1 + Real.exp (-t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
        (((hasDerivAt_id' t).pow 2).div_const 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ ↦ by linarith [Real.add_one_le_exp (-t)])
  have h0 : g 0 ≤ g x := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [g, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- Sharp degree-5 exponential bound `(α * Real.exp (1 - α)) ^ 5 ≤ 1 - Real.exp (-α)` on
`(0, 1 / 2]`. -/
theorem pow_five_alpha_exp_le_one_sub_exp {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    (α * Real.exp (1 - α)) ^ 5 ≤ 1 - Real.exp (-α) := by
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  rcases le_or_gt α (1 / 4) with hq | hq
  · have hpow : (α * Real.exp (1 - α)) ^ 5 ≤ (Real.exp 1 * α) ^ 5 := by
      have h1 : α * Real.exp (1 - α) ≤ Real.exp 1 * α := by
        rw [mul_comm (Real.exp 1) α]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hα0.le
      exact pow_le_pow_left₀ (by positivity) h1 5
    have hle1 : (Real.exp 1 * α) ^ 5 ≤ 149 * α ^ 5 := by
      rw [mul_pow]
      have h1 : Real.exp 1 ^ 5 ≤ 149 := by
        have h2 : Real.exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (Real.exp_pos _).le he_lt.le 5
        linarith [show (2.7182818286 : ℝ) ^ 5 ≤ 149 by norm_num]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hle2 : 149 * α ^ 5 ≤ (7 / 8 : ℝ) * α := by
      have ha4 : α ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hα0.le hq 4
      calc 149 * α ^ 5 = (149 * α ^ 4) * α := by ring
        _ ≤ (149 * (1 / 4 : ℝ) ^ 4) * α :=
            mul_le_mul_of_nonneg_right (by linarith) hα0.le
        _ ≤ (7 / 8 : ℝ) * α := by
            have hc : (149 : ℝ) * (1 / 4 : ℝ) ^ 4 ≤ 7 / 8 := by norm_num
            exact mul_le_mul_of_nonneg_right hc hα0.le
    have hle3 : (7 / 8 : ℝ) * α ≤ α - α ^ 2 / 2 := by
      have hsq : α ^ 2 ≤ (1 / 4 : ℝ) * α := by nlinarith
      linarith
    have hexp := (exp_neg_ge_one_sub_add_half_sq hα0.le).2
    linarith [hpow, hle1, hle2, hle3]
  · rcases le_or_gt α (5 / 16) with hs | hs
    · have hL : (α * Real.exp (1 - α)) ^ 5 ≤ ((5 / 16 : ℝ) * Real.exp (3 / 4)) ^ 5 := by
        refine pow_le_pow_left₀ (by positivity) (mul_le_mul hs ?_ (Real.exp_pos _).le
          (by norm_num)) 5
        exact Real.exp_le_exp.mpr (by linarith)
      have hexp34 : Real.exp (3 / 4 : ℝ) < 2.12 := by
        have h1 : Real.exp (3 / 4 : ℝ) ^ 4 = Real.exp 1 ^ 3 := by
          rw [← exp_natCast_mul, ← exp_natCast_mul, show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) =
            ((3 : ℕ) : ℝ) * 1 by norm_num]
        have h2 : Real.exp (3 / 4 : ℝ) ^ 4 < (2.12 : ℝ) ^ 4 := by
          rw [h1]
          have h3 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ he_lt (Real.exp_pos _).le (by decide)
          linarith [show (2.7182818286 : ℝ) ^ 3 < (2.12 : ℝ) ^ 4 by norm_num]
        exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) h2
      have hLnum : ((5 / 16 : ℝ) * Real.exp (3 / 4)) ^ 5 < (0.13 : ℝ) := by
        have h1 : (5 / 16 : ℝ) * Real.exp (3 / 4) < (5 / 16 : ℝ) * 2.12 := by gcongr
        have h2 : ((5 / 16 : ℝ) * Real.exp (3 / 4)) ^ 5 < ((5 / 16 : ℝ) * 2.12) ^ 5 :=
          pow_lt_pow_left₀ h1 (by positivity) (by decide)
        linarith [show ((5 / 16 : ℝ) * (2.12 : ℝ)) ^ 5 < 0.13 by norm_num]
      have hR : (0.21 : ℝ) < 1 - Real.exp (-α) := by
        have h1 : Real.exp (-α) ≤ Real.exp (-(1 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        have hexp_inv : (1.28 : ℝ) < Real.exp (1 / 4 : ℝ) := by
          have hnum : (1.28 : ℝ) ^ 4 < 2.7182818283 := by norm_num
          have h4 : (1.28 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 := by
            rw [← exp_natCast_mul, show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num]
            exact hnum.trans he_gt
          exact lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le h4
        rw [Real.exp_neg, Real.exp_neg] at h1
        have hinv : (Real.exp (1 / 4 : ℝ))⁻¹ < (1.28 : ℝ)⁻¹ :=
          inv_strictAnti₀ (by norm_num) hexp_inv
        rw [Real.exp_neg]
        linarith [show (1.28 : ℝ)⁻¹ ≤ 0.79 by norm_num]
      linarith
    · rcases le_or_gt α (3 / 8) with hr | hr
      · have hL : (α * Real.exp (1 - α)) ^ 5 ≤ ((3 / 8 : ℝ) * Real.exp (11 / 16)) ^ 5 := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul hr ?_ (Real.exp_pos _).le
            (by norm_num)) 5
          exact Real.exp_le_exp.mpr (by linarith)
        have hexp11 : Real.exp (11 / 16 : ℝ) < 1.99 := by
          have h1 : Real.exp (11 / 16 : ℝ) ^ 16 = Real.exp 1 ^ 11 := by
            rw [← exp_natCast_mul, ← exp_natCast_mul,
              show ((16 : ℕ) : ℝ) * (11 / 16 : ℝ) = ((11 : ℕ) : ℝ) * 1 by norm_num]
          have h2 : Real.exp (11 / 16 : ℝ) ^ 16 < (1.99 : ℝ) ^ 16 := by
            rw [h1]
            have h3 : Real.exp 1 ^ 11 < (2.7182818286 : ℝ) ^ 11 :=
              pow_lt_pow_left₀ he_lt (Real.exp_pos _).le (by decide)
            linarith [show (2.7182818286 : ℝ) ^ 11 < (1.99 : ℝ) ^ 16 by norm_num]
          exact lt_of_pow_lt_pow_left₀ 16 (by norm_num) h2
        have hLnum : ((3 / 8 : ℝ) * Real.exp (11 / 16)) ^ 5 < (0.24 : ℝ) := by
          have h1 : (3 / 8 : ℝ) * Real.exp (11 / 16) < (3 / 8 : ℝ) * 1.99 := by gcongr
          have h2 : ((3 / 8 : ℝ) * Real.exp (11 / 16)) ^ 5 < ((3 / 8 : ℝ) * 1.99) ^ 5 :=
            pow_lt_pow_left₀ h1 (by positivity) (by decide)
          linarith [show ((3 / 8 : ℝ) * (1.99 : ℝ)) ^ 5 < 0.24 by norm_num]
        have hR : (0.26 : ℝ) < 1 - Real.exp (-α) := by
          have h1 : Real.exp (-α) ≤ Real.exp (-(5 / 16 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          have hexp_inv : (1.366 : ℝ) < Real.exp (5 / 16 : ℝ) := by
            have hnum : (1.366 : ℝ) ^ 16 < 2.7182818283 ^ 5 := by norm_num
            have h4 : (1.366 : ℝ) ^ 16 < Real.exp (5 / 16 : ℝ) ^ 16 := by
              rw [← exp_natCast_mul, show ((16 : ℕ) : ℝ) * (5 / 16 : ℝ) = ((5 : ℕ) : ℝ) * 1
                by norm_num, exp_natCast_mul]
              exact hnum.trans (pow_lt_pow_left₀ he_gt (by norm_num) (by decide))
            exact lt_of_pow_lt_pow_left₀ 16 (Real.exp_pos _).le h4
          rw [Real.exp_neg, Real.exp_neg] at h1
          have hinv : (Real.exp (5 / 16 : ℝ))⁻¹ < (1.366 : ℝ)⁻¹ :=
            inv_strictAnti₀ (by norm_num) hexp_inv
          rw [Real.exp_neg]
          linarith [show (1.366 : ℝ)⁻¹ ≤ 0.74 by norm_num]
        linarith
      · let f : ℝ → ℝ := fun x ↦ (x * Real.exp (1 - x)) ^ 5 + Real.exp (-x)
        let m : ℝ → ℝ := fun x ↦ 5 * x ^ 4 * (1 - x) * Real.exp (5 - 4 * x)
        have hm_deriv : ∀ x : ℝ,
            HasDerivAt m (x ^ 3 * Real.exp (5 - 4 * x) * (5 * (4 - 9 * x + 4 * x ^ 2))) x :=
          fun x ↦ by
            have h1 : HasDerivAt (fun t : ℝ ↦ 5 * t ^ 4 * (1 - t))
                (5 * (4 * x ^ 3 - 5 * x ^ 4)) x := by
              have ha := ((hasDerivAt_pow 4 x).const_mul (5 : ℝ)).fun_mul
                ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x))
              exact ha.congr_deriv (by ring)
            have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (5 - 4 * t))
                (-4 * Real.exp (5 - 4 * x)) x := by
              have ha :=
                ((hasDerivAt_const x (5 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 4)).exp
              exact ha.congr_deriv (by ring)
            exact (h1.fun_mul h2).congr_deriv (by ring)
        have hm_mono : MonotoneOn m (Icc (3 / 8 : ℝ) (1 / 2)) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            (fun x _ ↦ (hm_deriv x).continuousAt.continuousWithinAt)
            (fun x _ ↦ (hm_deriv x).hasDerivWithinAt) ?_
          intro x hx
          have hx' : x ∈ Ioo (3 / 8 : ℝ) (1 / 2) := by simpa only [interior_Icc] using hx
          have hpoly : 0 ≤ 4 - 9 * x + 4 * x ^ 2 := by nlinarith [hx'.1, hx'.2]
          have hx0 : 0 ≤ x := by linarith [hx'.1]
          positivity
        have hm_ge : (1 : ℝ) ≤ m (3 / 8) := by
          have hexp72 : (32 : ℝ) < Real.exp (7 / 2 : ℝ) := by
            have h1 : Real.exp (7 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 7 := by
              rw [← exp_natCast_mul, ← exp_natCast_mul,
                show ((2 : ℕ) : ℝ) * (7 / 2 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num]
            have h2 : (32 : ℝ) ^ 2 < Real.exp (7 / 2 : ℝ) ^ 2 := by
              rw [h1]
              have h3 : (2.7182818283 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
                pow_lt_pow_left₀ he_gt (by norm_num) (by decide)
              linarith [show (32 : ℝ) ^ 2 < (2.7182818283 : ℝ) ^ 7 by norm_num]
            exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le h2
          dsimp [m]
          have hcoeff : (1 : ℝ) ≤ 5 * (3 / 8 : ℝ) ^ 4 * (1 - 3 / 8) * 32 := by norm_num
          have hmul : (5 : ℝ) * (3 / 8 : ℝ) ^ 4 * (1 - 3 / 8) * 32 ≤
              5 * (3 / 8 : ℝ) ^ 4 * (1 - 3 / 8) * Real.exp (5 - 4 * (3 / 8)) := by
            have hex : (32 : ℝ) ≤ Real.exp (5 - 4 * (3 / 8 : ℝ)) := by
              rw [show (5 - 4 * (3 / 8 : ℝ)) = 7 / 2 by norm_num]; exact hexp72.le
            exact mul_le_mul_of_nonneg_left hex (by norm_num)
          linarith
        have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.exp (-x) * (m x - 1)) x := fun x ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (1 - t))
              ((1 - x) * Real.exp (1 - x)) x := by
            have h := (hasDerivAt_id' x).fun_mul
              ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).exp
            exact h.congr_deriv (by ring)
          have h2 : HasDerivAt (fun t : ℝ ↦ (t * Real.exp (1 - t)) ^ 5)
              (5 * (x * Real.exp (1 - x)) ^ 4 * ((1 - x) * Real.exp (1 - x))) x :=
            (hasDerivAt_pow 5 _).comp x h1
          have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
            simpa using (hasDerivAt_neg x).exp
          refine (h2.fun_add h3).congr_deriv ?_
          dsimp [m]
          have hexp_eq : Real.exp (1 - x) ^ 5 = Real.exp (-x) * Real.exp (5 - 4 * x) := by
            rw [← exp_natCast_mul, ← Real.exp_add]
            congr 1; ring
          calc 5 * (x * Real.exp (1 - x)) ^ 4 * ((1 - x) * Real.exp (1 - x)) + -Real.exp (-x)
              = 5 * x ^ 4 * (1 - x) * Real.exp (1 - x) ^ 5 - Real.exp (-x) := by ring
            _ = 5 * x ^ 4 * (1 - x) * (Real.exp (-x) * Real.exp (5 - 4 * x)) -
                  Real.exp (-x) := by rw [hexp_eq]
            _ = Real.exp (-x) * (5 * x ^ 4 * (1 - x) * Real.exp (5 - 4 * x) - 1) := by ring
        have hf_mono : MonotoneOn f (Icc (3 / 8 : ℝ) (1 / 2)) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
            (fun x _ ↦ (hf_deriv x).hasDerivWithinAt) ?_
          intro x hx
          have hx' : x ∈ Icc (3 / 8 : ℝ) (1 / 2) := interior_subset hx
          have hm1 : 1 ≤ m x := hm_ge.trans (hm_mono ⟨le_rfl, by norm_num⟩ hx' hx'.1)
          exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hm1)
        have hf_le : f α ≤ f (1 / 2) := hf_mono ⟨hr.le, hα1⟩ ⟨by norm_num, le_rfl⟩ hα1
        have hhalf : f (1 / 2) ≤ 1 := by
          have hsqrt_gt : (1.6487 : ℝ) < Real.sqrt (Real.exp 1) := by
            rw [Real.lt_sqrt (by norm_num)]
            linarith [show (1.6487 : ℝ) ^ 2 < 2.7182818283 by norm_num]
          have hexp_half : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
            rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
          have hexp_neghalf : Real.exp (-(1 / 2 : ℝ)) = (Real.sqrt (Real.exp 1))⁻¹ := by
            rw [Real.exp_neg, hexp_half]
          have hsqrt_lt : Real.sqrt (Real.exp 1) < (1.6488 : ℝ) := by
            rw [Real.sqrt_lt' (by norm_num)]
            linarith [show (2.7182818286 : ℝ) < (1.6488 : ℝ) ^ 2 by norm_num]
          have h1 : ((1 / 2 : ℝ) * Real.exp (1 - 1 / 2)) ^ 5 < (0.382 : ℝ) := by
            rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, hexp_half]
            have ha : (1 / 2 : ℝ) * Real.sqrt (Real.exp 1) < (1 / 2 : ℝ) * 1.6488 := by gcongr
            have hb : ((1 / 2 : ℝ) * Real.sqrt (Real.exp 1)) ^ 5 <
                ((1 / 2 : ℝ) * 1.6488) ^ 5 := pow_lt_pow_left₀ ha (by positivity) (by decide)
            linarith [show ((1 / 2 : ℝ) * (1.6488 : ℝ)) ^ 5 < 0.382 by norm_num]
          have h2 : Real.exp (-(1 / 2 : ℝ)) < (0.607 : ℝ) := by
            rw [hexp_neghalf]
            have ha : (Real.sqrt (Real.exp 1))⁻¹ < (1.6487 : ℝ)⁻¹ :=
              inv_strictAnti₀ (by norm_num) hsqrt_gt
            linarith [show (1.6487 : ℝ)⁻¹ < 0.607 by norm_num]
          change ((1 / 2 : ℝ) * Real.exp (1 - 1 / 2)) ^ 5 + Real.exp (-(1 / 2)) ≤ 1
          linarith
        change (α * Real.exp (1 - α)) ^ 5 + Real.exp (-α) ≤ f (1 / 2) at hf_le
        linarith

/-- Convex-combination bound `Real.exp (-z / 2) + z / Real.exp 1 ≤ 1` on `[0, 1]`. -/
theorem exp_neg_half_mul_add_div_exp_le_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp (-z / 2) + z / Real.exp 1 ≤ 1 := by
  have he_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hconv : Real.exp (-z / 2) ≤ 1 - z + z * Real.exp (-(1 / 2 : ℝ)) := by
    have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-(1 / 2 : ℝ)))
      (sub_nonneg.mpr hz1) hz0 (by ring)
    simpa [smul_eq_mul, neg_div, div_eq_mul_inv,
      show (1 - z) * 0 + z * -(1 / 2 : ℝ) = -z / 2 by ring] using h
  have hsum : Real.exp (-(1 / 2 : ℝ)) + (Real.exp 1)⁻¹ ≤ 1 := by
    have hsqrt_gt : (1.6487 : ℝ) < Real.sqrt (Real.exp 1) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith [show (1.6487 : ℝ) ^ 2 < 2.7182818283 by norm_num]
    have hexp_neghalf : Real.exp (-(1 / 2 : ℝ)) = (Real.sqrt (Real.exp 1))⁻¹ := by
      rw [Real.exp_neg, Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
    have h1 : Real.exp (-(1 / 2 : ℝ)) < 0.607 := by
      rw [hexp_neghalf]
      have ha : (Real.sqrt (Real.exp 1))⁻¹ < (1.6487 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) hsqrt_gt
      linarith [show (1.6487 : ℝ)⁻¹ < 0.607 by norm_num]
    have h2 : (Real.exp 1)⁻¹ < 0.368 := by
      have ha : (Real.exp 1)⁻¹ < (2.7182818283 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he_gt
      linarith [show (2.7182818283 : ℝ)⁻¹ < 0.368 by norm_num]
    linarith
  have hmul : z * (Real.exp (-(1 / 2 : ℝ)) + (Real.exp 1)⁻¹ - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hz0 (by linarith)
  rw [div_eq_mul_inv z (Real.exp 1)]
  linarith

/-- Two-weight exponential ratio inequality `(1 - Real.exp (-α * r)) / r ≤ 1 - Real.exp (-α / r)`
for `0 < r < 1` and `0 < α ≤ 1 / 2`. -/
theorem div_sub_exp_div_le_one_sub_exp_div {r α : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    (1 - Real.exp (-α * r)) / r ≤ 1 - Real.exp (-α / r) := by
  rw [div_le_iff₀ hr0]
  have hhalf_ge : 0 ≤ r * (1 - Real.exp (-(1 / (2 * r)))) - (1 - Real.exp (-r / 2)) := by
    let g : ℝ → ℝ := fun x ↦ x * (1 - Real.exp (-(1 / (2 * x)))) - (1 - Real.exp (-x / 2))
    have hg_small : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → 0 ≤ g x := fun x hx0 hx1 ↦ by
      have hexp1 : Real.exp (-(1 / (2 * x))) ≤ Real.exp (-1) := by
        apply Real.exp_le_exp.mpr
        have h2x : 2 * x ≤ 1 := by linarith
        have hle : 1 ≤ 1 / (2 * x) := (one_le_div (by positivity)).mpr h2x
        linarith
      have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hexp_inv : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg]
        calc (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he_gt
          _ = 1 / 2 := by norm_num
      have hg1 : x / 2 ≤ x * (1 - Real.exp (-(1 / (2 * x)))) := by nlinarith
      have hg2 : 1 - Real.exp (-x / 2) ≤ x / 2 := by
        linarith [Real.add_one_le_exp (-x / 2)]
      dsimp [g]
      linarith
    rcases le_or_gt r (1 / 2) with hr_le | hr_gt
    · exact hg_small r hr0 hr_le
    · let g' : ℝ → ℝ := fun x ↦
        1 - (1 + 1 / (2 * x)) * Real.exp (-(1 / (2 * x))) - (1 / 2) * Real.exp (-x / 2)
      let g'' : ℝ → ℝ := fun x ↦
        (1 / 4 : ℝ) * (Real.exp (-x / 2) - x⁻¹ ^ 3 * Real.exp (-(1 / (2 * x))))
      have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x := fun x hx ↦ by
        have hw : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * t))) (1 / (2 * x ^ 2)) x := by
          have ha := (hasDerivAt_inv hx.ne').const_mul (-(1 / 2 : ℝ))
          have hfn : (fun t : ℝ ↦ -(1 / (2 * t))) = fun t : ℝ ↦ -(1 / 2 : ℝ) * t⁻¹ := by
            ext t; ring
          rw [hfn]
          exact ha.congr_deriv (by ring)
        have hA : HasDerivAt (fun t : ℝ ↦ t * (1 - Real.exp (-(1 / (2 * t)))))
            (1 - (1 + 1 / (2 * x)) * Real.exp (-(1 / (2 * x)))) x := by
          have hb := (hasDerivAt_const x (1 : ℝ)).fun_sub hw.exp
          refine ((hasDerivAt_id' x).fun_mul hb).congr_deriv ?_
          field_simp [hx.ne']; ring
        have hB : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t / 2))
            ((1 / 2 : ℝ) * Real.exp (-x / 2)) x := by
          have hc := ((hasDerivAt_neg x).div_const 2).exp
          exact ((hasDerivAt_const x (1 : ℝ)).fun_sub hc).congr_deriv (by ring)
        exact hA.fun_sub hB
      have hg'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g' (g'' x) x := fun x hx ↦ by
        have hw : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * t))) (1 / (2 * x ^ 2)) x := by
          have ha := (hasDerivAt_inv hx.ne').const_mul (-(1 / 2 : ℝ))
          have hfn : (fun t : ℝ ↦ -(1 / (2 * t))) = fun t : ℝ ↦ -(1 / 2 : ℝ) * t⁻¹ := by
            ext t; ring
          rw [hfn]
          exact ha.congr_deriv (by ring)
        have hf1 : HasDerivAt (fun t : ℝ ↦ (1 + 1 / (2 * t))) (-(1 / (2 * x ^ 2))) x := by
          have ha := (hasDerivAt_inv hx.ne').const_mul (1 / 2 : ℝ)
          have hfn : (fun t : ℝ ↦ 1 + 1 / (2 * t)) = fun t : ℝ ↦ 1 + (1 / 2 : ℝ) * t⁻¹ := by
            ext t; ring
          rw [hfn]
          exact ((hasDerivAt_const x (1 : ℝ)).fun_add ha).congr_deriv (by ring)
        have hA : HasDerivAt (fun t : ℝ ↦ (1 + 1 / (2 * t)) * Real.exp (-(1 / (2 * t))))
            (x⁻¹ ^ 3 / 4 * Real.exp (-(1 / (2 * x)))) x := by
          refine (hf1.fun_mul hw.exp).congr_deriv ?_
          field_simp [hx.ne']; ring
        have hB : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t / 2))
            (-(1 / 4 : ℝ) * Real.exp (-x / 2)) x := by
          have hc := (((hasDerivAt_neg x).div_const 2).exp).const_mul (1 / 2 : ℝ)
          exact hc.congr_deriv (by ring)
        exact (((hasDerivAt_const x (1 : ℝ)).fun_sub hA).fun_sub hB).congr_deriv
          (by dsimp [g'']; ring)
      have hu_nonpos : ∀ x ∈ Icc (1 / 2 : ℝ) 1,
          3 * Real.log x + 1 / (2 * x) - x / 2 ≤ 0 := by
        let u : ℝ → ℝ := fun x ↦ 3 * Real.log x + 1 / (2 * x) - x / 2
        have hu_deriv : ∀ x ∈ Icc (1 / 2 : ℝ) 1,
            HasDerivAt u ((6 * x - 1 - x ^ 2) / (2 * x ^ 2)) x := fun x hx ↦ by
          have hx0 : x ≠ 0 := by linarith [hx.1]
          have h1 := (Real.hasDerivAt_log hx0).const_mul 3
          have h2 := (hasDerivAt_inv hx0).const_mul (1 / 2 : ℝ)
          have h3 := (hasDerivAt_id' x).div_const 2
          have hfn : u = fun y : ℝ ↦ 3 * Real.log y + (1 / 2 : ℝ) * y⁻¹ - y / 2 := by
            ext y; dsimp [u]; ring
          rw [hfn]
          refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
          have hx2 : (2 * x ^ 2) ≠ 0 := by positivity
          rw [eq_div_iff hx2]
          calc (3 * x⁻¹ + (1 / 2 : ℝ) * -(x ^ 2)⁻¹ - 1 / 2) * (2 * x ^ 2)
              = 6 * (x ^ 2 * x⁻¹) - (x ^ 2 * (x ^ 2)⁻¹) - x ^ 2 := by ring
            _ = 6 * x - 1 - x ^ 2 := by
                rw [sq, mul_assoc, mul_inv_cancel₀ hx0, mul_one, ← sq,
                  mul_inv_cancel₀ (pow_ne_zero 2 hx0)]
        have hu_mono : MonotoneOn u (Icc (1 / 2 : ℝ) 1) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            (fun x hx ↦ (hu_deriv x hx).continuousAt.continuousWithinAt)
            (fun x hx ↦ (hu_deriv x (interior_subset hx)).hasDerivWithinAt) ?_
          intro x hx
          have hx' : x ∈ Ioo (1 / 2 : ℝ) 1 := by simpa only [interior_Icc] using hx
          have hnum : 0 ≤ 6 * x - 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
          positivity
        intro x hx
        have hle := hu_mono hx ⟨by norm_num, le_rfl⟩ hx.2
        have hu1 : u 1 = 0 := by simp [u]
        dsimp [u] at hle hu1
        linarith
      have hconc : ConcaveOn ℝ (Icc (1 / 2 : ℝ) 1) g := by
        refine concaveOn_of_deriv2_nonpos (convex_Icc _ _) ?_ ?_ ?_ ?_
        · intro x hx
          exact (hg_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx
          have hx' : x ∈ Ioo (1 / 2 : ℝ) 1 := by simpa only [interior_Icc] using hx
          exact (hg_deriv x (by linarith [hx'.1])).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Ioo (1 / 2 : ℝ) 1 := by simpa only [interior_Icc] using hx
          have heq : EqOn (deriv g) g' (Ioo (1 / 2 : ℝ) 1) := fun y hy ↦
            (hg_deriv y (by linarith [hy.1])).deriv
          exact ((hg'_deriv x (by linarith [hx'.1])).differentiableAt.congr_of_eventuallyEq
            (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx'))).differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Ioo (1 / 2 : ℝ) 1 := by simpa only [interior_Icc] using hx
          have hx0 : 0 < x := by linarith [hx'.1]
          have heq : EqOn (deriv g) g' (Ioo (1 / 2 : ℝ) 1) := fun y hy ↦
            (hg_deriv y (by linarith [hy.1])).deriv
          have hd2 : deriv^[2] g x = g'' x := by
            change deriv (deriv g) x = g'' x
            rw [Filter.EventuallyEq.deriv_eq (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx'))]
            exact (hg'_deriv x hx0).deriv
          rw [hd2]
          dsimp [g'']
          have hu := hu_nonpos x (interior_subset hx)
          have hexp_le : Real.exp (3 * Real.log x + 1 / (2 * x) - x / 2) ≤ 1 := by
            simpa using Real.exp_le_one_iff.mpr hu
          have hexp_eq : Real.exp (3 * Real.log x + 1 / (2 * x) - x / 2) =
              x ^ 3 * Real.exp (1 / (2 * x)) * Real.exp (-x / 2) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_add,
              show (3 : ℝ) * Real.log x = Real.log (x ^ 3) by
                rw [Real.log_pow]; ring,
              Real.exp_log (by positivity), neg_div]
          rw [hexp_eq] at hexp_le
          have hineq : Real.exp (-x / 2) ≤ x⁻¹ ^ 3 * Real.exp (-(1 / (2 * x))) := by
            have hinv : 0 < x ^ 3 * Real.exp (1 / (2 * x)) := by positivity
            have hmul := mul_le_mul_of_nonneg_right hexp_le (inv_nonneg.mpr hinv.le)
            calc Real.exp (-x / 2)
                = (x ^ 3 * Real.exp (1 / (2 * x)) * Real.exp (-x / 2)) *
                    (x ^ 3 * Real.exp (1 / (2 * x)))⁻¹ := by field_simp
              _ ≤ 1 * (x ^ 3 * Real.exp (1 / (2 * x)))⁻¹ := hmul
              _ = x⁻¹ ^ 3 * Real.exp (-(1 / (2 * x))) := by
                  rw [one_mul, mul_inv, ← Real.exp_neg, inv_pow]
          linarith
      have hr_mem : r ∈ Icc (1 / 2 : ℝ) 1 := ⟨hr_gt.le, hr1.le⟩
      have hw0 : 0 ≤ 2 * (1 - r) := by linarith
      have hw1 : 0 ≤ 2 * r - 1 := by linarith
      have hw_sum : 2 * (1 - r) + (2 * r - 1) = 1 := by ring
      have hr_comb : 2 * (1 - r) * (1 / 2 : ℝ) + (2 * r - 1) * 1 = r := by ring
      have hconc_r := hconc.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hw0 hw1 hw_sum
      simp only [smul_eq_mul, hr_comb] at hconc_r
      have hg_half : 0 ≤ g (1 / 2) := hg_small (1 / 2) (by norm_num) le_rfl
      have hg_one : g 1 = 0 := by dsimp [g]; norm_num
      nlinarith
  let h : ℝ → ℝ := fun x ↦ r * (1 - Real.exp (-x / r)) - (1 - Real.exp (-x * r))
  let h' : ℝ → ℝ := fun x ↦ Real.exp (-x / r) - r * Real.exp (-x * r)
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ r * (1 - Real.exp (-t / r))) (Real.exp (-x / r)) x := by
      have ha := ((hasDerivAt_neg x).div_const r).exp
      refine ((hasDerivAt_const x (1 : ℝ)).fun_sub ha).const_mul r |>.congr_deriv ?_
      field_simp [hr0.ne']; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t * r)) (r * Real.exp (-x * r)) x := by
      have ha := ((hasDerivAt_neg x).mul_const r).exp
      exact ((hasDerivAt_const x (1 : ℝ)).fun_sub ha).congr_deriv (by ring)
    exact h1.fun_sub h2
  by_contra hlt
  push Not at hlt
  have hh0 : h 0 = 0 := by simp [h]
  have hh_half : 0 ≤ h (1 / 2) := by
    have hexp1 : -(1 / 2 : ℝ) / r = -(1 / (2 * r)) := by ring
    have hexp2 : -(1 / 2 : ℝ) * r = -r / 2 := by ring
    change 0 ≤ r * (1 - Real.exp (-(1 / 2 : ℝ) / r)) - (1 - Real.exp (-(1 / 2 : ℝ) * r))
    rw [hexp1, hexp2]
    exact hhalf_ge
  have hα_lt : α < 1 / 2 := by
    rcases hα1.eq_or_lt with rfl | hlt'
    · dsimp [h] at hh_half; linarith
    · exact hlt'
  have hlt_h : h α < 0 := by dsimp [h]; linarith
  obtain ⟨c₁, hc₁, hdc₁⟩ := exists_hasDerivAt_eq_slope h h' hα0
    (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hh_deriv x)
  obtain ⟨c₂, hc₂, hdc₂⟩ := exists_hasDerivAt_eq_slope h h' hα_lt
    (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hh_deriv x)
  have hdc₁_neg : h' c₁ < 0 := by
    rw [hdc₁, hh0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hlt_h hα0
  have hdc₂_pos : 0 < h' c₂ := by
    rw [hdc₂]
    exact div_pos (by linarith) (sub_pos.mpr hα_lt)
  have hc_lt : c₁ < c₂ := hc₁.2.trans hc₂.1
  have h1r : 0 < 1 / r - r := by
    rw [sub_pos, lt_div_iff₀ hr0]
    nlinarith
  have hle1 : Real.exp (-c₁ / r) < r * Real.exp (-c₁ * r) := by
    dsimp [h'] at hdc₁_neg; linarith
  have hfactor1 : Real.exp (-c₁ * (1 / r - r)) < r := by
    have hmul := mul_lt_mul_of_pos_right hle1 (Real.exp_pos (c₁ * r))
    have he1 : -c₁ / r + c₁ * r = -c₁ * (1 / r - r) := by ring
    have he2 : -c₁ * r + c₁ * r = 0 := by ring
    rw [← Real.exp_add, mul_assoc, ← Real.exp_add, he1, he2, Real.exp_zero, mul_one] at hmul
    exact hmul
  have hfactor2 : Real.exp (-c₂ * (1 / r - r)) ≤ Real.exp (-c₁ * (1 / r - r)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hle2 : Real.exp (-c₂ / r) < r * Real.exp (-c₂ * r) := by
    have hlt2 : Real.exp (-c₂ * (1 / r - r)) < r := hfactor2.trans_lt hfactor1
    have hmul := mul_lt_mul_of_pos_right hlt2 (Real.exp_pos (-c₂ * r))
    have he1 : -c₂ * (1 / r - r) + -c₂ * r = -c₂ / r := by ring
    rw [← Real.exp_add, he1] at hmul
    exact hmul
  dsimp [h'] at hdc₂_pos
  linarith

end Real

namespace ProbabilityTheory

/-- Strict monotonicity of the diagonal Erlang CDF: `P(m + 1, m + 1) < P(m, m)` for `m ≥ 1`. -/
theorem regularizedGamma_natCast_self_add_one_lt {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.regularizedGamma (m + 1 : ℕ) (m + 1 : ℕ) < TauCeti.regularizedGamma m m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hrec : TauCeti.regularizedGamma m m - TauCeti.regularizedGamma (m + 1 : ℕ) m =
      (m : ℝ) ^ m * Real.exp (-m) / Real.Gamma (m + 1 : ℕ) := by
    have h := TauCeti.regularizedGamma_add_one (s := (m : ℝ)) (x := (m : ℝ)) hm0 hm0.le
    push_cast at h ⊢
    rw [Real.rpow_natCast] at h
    linarith
  have hint_eq : TauCeti.regularizedGamma (m + 1 : ℕ) (m + 1 : ℕ) -
      TauCeti.regularizedGamma (m + 1 : ℕ) m =
      (∫ t in (0 : ℝ)..1, (m + t) ^ m * Real.exp (-(m + t))) / Real.Gamma (m + 1 : ℕ) := by
    rw [TauCeti.regularizedGamma_eq_div, TauCeti.regularizedGamma_eq_div, ← sub_div]
    congr 1
    have hm1 : (0 : ℝ) ≤ (m + 1 : ℕ) := by positivity
    rw [TauCeti.lowerIncompleteGamma_eq_integral hm1,
      TauCeti.lowerIncompleteGamma_eq_integral hm0.le]
    have hp : (-1 : ℝ) < ((m + 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_add, Nat.cast_one]; linarith
    have hsub := intervalIntegral.integral_interval_sub_left (a := (0 : ℝ)) (b := (m + 1 : ℕ))
      (c := m) (f := fun t : ℝ ↦ t ^ (((m + 1 : ℕ) : ℝ) - 1) * Real.exp (-t))
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg hp 0 (m + 1 : ℕ))
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg hp 0 m)
    push_cast at hsub ⊢
    have hcongr : ∫ t in (m : ℝ)..m + 1, t ^ ((m : ℝ) + 1 - 1) * Real.exp (-t) =
        ∫ t in (m : ℝ)..m + 1, t ^ m * Real.exp (-t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show (m : ℝ) + 1 - 1 = (m : ℝ) by ring, Real.rpow_natCast]
    rw [hsub, hcongr]
    simpa [zero_add] using
      (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 1) (d := (m : ℝ))
        (fun t : ℝ ↦ t ^ m * Real.exp (-t))).symm
  have hI_lt : ∫ t in (0 : ℝ)..1, (m + t) ^ m * Real.exp (-(m + t)) <
      (m : ℝ) ^ m * Real.exp (-m) := by
    let g : ℝ → ℝ := fun t ↦ (m : ℝ) ^ m * Real.exp (-m) - (m + t) ^ m * Real.exp (-(m + t))
    have hg_cont : Continuous g := by fun_prop
    have hg_pos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < g t := fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      have hadd : 1 + t / m < Real.exp (t / m) := by
        simpa [add_comm] using Real.add_one_lt_exp (div_pos ht0 hm0).ne'
      have hpow : (1 + t / m) ^ m < Real.exp t := by
        have h1 : (1 + t / m) ^ m < Real.exp (t / m) ^ m :=
          pow_lt_pow_left₀ hadd (by positivity) (by omega)
        rwa [← exp_natCast_mul, mul_div_cancel₀ _ hm0.ne'] at h1
      have hprod : (m + t) ^ m * Real.exp (-(m + t)) < (m : ℝ) ^ m * Real.exp (-m) := by
        have hm_eq : (m + t : ℝ) = m * (1 + t / m) := by field_simp [hm0.ne']
        have hexp_eq : Real.exp (-(m + t)) = Real.exp (-m) * (Real.exp t)⁻¹ := by
          rw [show -(m + t : ℝ) = -m + -t by ring, Real.exp_add, Real.exp_neg t]
        rw [hexp_eq, hm_eq, mul_pow]
        have hlt1 : (1 + t / m) ^ m * (Real.exp t)⁻¹ < 1 := by
          calc (1 + t / m) ^ m * (Real.exp t)⁻¹
              < Real.exp t * (Real.exp t)⁻¹ :=
                mul_lt_mul_of_pos_right hpow (inv_pos.mpr (Real.exp_pos t))
            _ = 1 := mul_inv_cancel₀ (Real.exp_pos t).ne'
        have hmul : (m : ℝ) ^ m * (1 + t / m) ^ m * (Real.exp (-m) * (Real.exp t)⁻¹) =
            ((m : ℝ) ^ m * Real.exp (-m)) * ((1 + t / m) ^ m * (Real.exp t)⁻¹) := by ring
        rw [hmul]
        exact mul_lt_of_lt_one_right (by positivity) hlt1
      dsimp [g]; linarith
    have hpos_int : 0 < ∫ t in (0 : ℝ)..1, g t := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ (hg_pos t ht).le)
        hg_cont.integrableOn_Ioc).mpr (by
        have hsub : Ioc (0 : ℝ) 1 ⊆ Function.support g ∩ Ioc 0 1 := fun t ht ↦
          ⟨Function.mem_support.mpr (hg_pos t ht).ne', ht⟩
        exact lt_of_lt_of_le (by simp) (measure_mono hsub))
    have hsub_int : ∫ t in (0 : ℝ)..1, g t =
        (m : ℝ) ^ m * Real.exp (-m) -
          ∫ t in (0 : ℝ)..1, (m + t) ^ m * Real.exp (-(m + t)) := by
      have h1 := intervalIntegral.integral_sub
        (intervalIntegrable_const (μ := volume) (a := 0) (b := 1)
          (c := (m : ℝ) ^ m * Real.exp (-m)))
        ((by fun_prop : Continuous fun t : ℝ ↦ (m + t) ^ m * Real.exp (-(m + t)))
          |>.intervalIntegrable 0 1)
      simpa [g] using h1
    linarith
  have hGamma_pos : 0 < Real.Gamma ((m + 1 : ℕ) : ℝ) :=
    Real.Gamma_pos_of_pos (by exact_mod_cast Nat.succ_pos m)
  have hdiff_lt : TauCeti.regularizedGamma (m + 1 : ℕ) (m + 1 : ℕ) -
      TauCeti.regularizedGamma (m + 1 : ℕ) m <
      TauCeti.regularizedGamma m m - TauCeti.regularizedGamma (m + 1 : ℕ) m := by
    rw [hint_eq, hrec]
    exact div_lt_div_of_pos_right hI_lt hGamma_pos
  linarith

/-- Lower tail bound `Real.exp (-1) ≤ 1 - TauCeti.regularizedGamma m m` for `m ≥ 1`. -/
theorem exp_neg_one_le_one_sub_regularizedGamma_natCast {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-1) ≤ 1 - TauCeti.regularizedGamma m m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, TauCeti.regularizedGamma_one zero_le_one]
    linarith
  | succ k hk ih =>
    have hlt := regularizedGamma_natCast_self_add_one_lt hk
    linarith

/-- **Erlang unit-interval domination**: for `m ≥ 2` and `y ∈ [0, 1]`,
`TauCeti.regularizedGamma m (m * y) ≤ 1 - Real.exp (-y)`. -/
theorem regularizedGamma_natCast_mul_le {m : ℕ} (hm : 2 ≤ m) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    TauCeti.regularizedGamma m (m * y) ≤ 1 - Real.exp (-y) := by
  rcases hy0.eq_or_lt with rfl | hy_pos
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let F : ℝ → ℝ := fun x ↦ TauCeti.regularizedGamma m (m * x)
  let D : ℝ → ℝ := fun x ↦ (m : ℝ) ^ m * x ^ (m - 1) * Real.exp (-(m * x)) /
    ((m - 1).factorial : ℝ)
  let Q : ℝ → ℝ := fun x ↦ Real.exp x * (1 - F x)
  have hF_deriv : ∀ x : ℝ, 0 < x → HasDerivAt F (D x) x := fun x hx ↦ by
    have hgamma := TauCeti.hasDerivAt_regularizedGamma (s := (m : ℝ)) (x := m * x) hm0
      (mul_pos hm0 hx)
    have hcomp := hgamma.comp x ((hasDerivAt_id' x).const_mul (m : ℝ))
    refine hcomp.congr_deriv ?_
    dsimp [D]
    have hrpow : (m * x : ℝ) ^ ((m : ℝ) - 1) = (m : ℝ) ^ (m - 1) * x ^ (m - 1) := by
      have hm1 : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hm1, Real.rpow_natCast, mul_pow]
    have hGamma : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
      rw [show (m : ℝ) = ((m - 1 + 1 : ℕ) : ℝ) by congr 1; omega,
        Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
    have hmpow : (m : ℝ) * (m : ℝ) ^ (m - 1) = (m : ℝ) ^ m := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    rw [hrpow, hGamma]
    calc (m : ℝ) ^ (m - 1) * x ^ (m - 1) * Real.exp (-(m * x)) /
          ((m - 1).factorial : ℝ) * (m * 1)
        = ((m : ℝ) * (m : ℝ) ^ (m - 1)) * x ^ (m - 1) * Real.exp (-(m * x)) /
            ((m - 1).factorial : ℝ) := by ring
      _ = (m : ℝ) ^ m * x ^ (m - 1) * Real.exp (-(m * x)) / ((m - 1).factorial : ℝ) := by
            rw [hmpow]
  have hQ_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt Q (Real.exp x * (1 - F x - D x)) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t ↦ 1 - F t) (-D x) x := (hF_deriv x hx).const_sub 1
    exact ((Real.hasDerivAt_exp x).fun_mul h1).congr_deriv (by ring)
  have hQ_cont : Continuous Q :=
    Real.continuous_exp.mul (continuous_const.sub
      ((TauCeti.continuous_regularizedGamma m).comp (continuous_const.mul continuous_id)))
  have hQ0 : Q 0 = 1 := by simp [Q, F]
  have hQ1 : 1 ≤ Q 1 := by
    have hge := exp_neg_one_le_one_sub_regularizedGamma_natCast (by omega : 1 ≤ m)
    have h1 := mul_le_mul_of_nonneg_left hge (Real.exp_pos 1).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    simpa [Q, F] using h1
  have hQ_ge : 1 ≤ Q y := by
    by_contra hlt
    push Not at hlt
    have hy_lt : y < 1 := by
      rcases hy1.eq_or_lt with rfl | hlt'
      · linarith
      · exact hlt'
    obtain ⟨c₁, hc₁, hdc₁⟩ := exists_hasDerivAt_eq_slope Q
      (fun x ↦ Real.exp x * (1 - F x - D x)) hy_pos hQ_cont.continuousOn
      (fun x hx ↦ hQ_deriv x hx.1)
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_hasDerivAt_eq_slope Q
      (fun x ↦ Real.exp x * (1 - F x - D x)) hy_lt hQ_cont.continuousOn
      (fun x hx ↦ hQ_deriv x (hy_pos.trans hx.1))
    have hc₁_pos : 0 < c₁ := hc₁.1
    have hc₂_pos : 0 < c₂ := hy_pos.trans hc₂.1
    have hD1_pos : 0 < D c₁ := by dsimp [D]; positivity
    have hD2_pos : 0 < D c₂ := by dsimp [D]; positivity
    have hneg : 1 - F c₁ - D c₁ < 0 := by
      have hslope : Real.exp c₁ * (1 - F c₁ - D c₁) < 0 := by
        rw [hdc₁, hQ0, sub_zero]; exact div_neg_of_neg_of_pos (by linarith) hy_pos
      by_contra h
      push Not at h
      have := mul_nonneg (Real.exp_pos c₁).le h
      linarith
    have hpos : 0 < 1 - F c₂ - D c₂ := by
      have hslope : 0 < Real.exp c₂ * (1 - F c₂ - D c₂) := by
        rw [hdc₂]; exact div_pos (by linarith) (sub_pos.mpr hy_lt)
      exact (pos_iff_pos_of_mul_pos hslope).mp (Real.exp_pos c₂)
    let R : ℝ → ℝ := fun x ↦
      ((m - 1).factorial : ℝ) / (m : ℝ) ^ m *
        ∑ k ∈ Finset.range m, ((m : ℝ) ^ k / (k.factorial : ℝ)) * (x⁻¹) ^ (m - 1 - k)
    have hR_eq : ∀ x : ℝ, 0 < x → (1 - F x) / D x = R x := fun x hx ↦ by
      have hmx : 0 ≤ (m : ℝ) * x := (mul_pos hm0 hx).le
      dsimp [F]
      rw [TauCeti.regularizedGamma_natCast (by omega) hmx, sub_sub_cancel]
      dsimp [D, R]
      have hexp_ne : Real.exp (-(m * x)) ≠ 0 := (Real.exp_pos _).ne'
      have hx_ne : x ≠ 0 := hx.ne'
      have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
      have hfac_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hpow_split : x ^ (m - 1) = x ^ k * x ^ (m - 1 - k) := by
        rw [← pow_add, add_tsub_cancel_of_le (by omega)]
      rw [mul_pow, hpow_split, inv_pow]
      field_simp [hexp_ne, hx_ne, hm_ne, hfac_ne]
    have hR_anti : R c₂ < R c₁ := by
      have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
      have hinv_lt : c₂⁻¹ < c₁⁻¹ := inv_strictAnti₀ hc₁_pos hc₁₂
      dsimp [R]
      refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum ?_ ?_) (by positivity)
      · intro k _
        refine mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hinv_lt.le _) (by positivity)
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        refine mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hinv_lt (by positivity) (by omega))
          (by positivity)
    have hR1 : R c₁ < 1 := by
      rw [← hR_eq c₁ hc₁_pos]
      exact (div_lt_one hD1_pos).mpr (by linarith)
    have hR2 : 1 < R c₂ := by
      rw [← hR_eq c₂ hc₂_pos]
      exact (one_lt_div hD2_pos).mpr (by linarith)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hQ_ge (Real.exp_pos (-y)).le
  rw [mul_one] at h1
  dsimp [Q, F] at h1
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
  linarith

end ProbabilityTheory
