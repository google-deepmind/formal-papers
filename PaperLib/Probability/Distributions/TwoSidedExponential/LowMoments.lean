/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.TwoSidedExponential.HalfLine
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Sided Exponential Family: Low-Order `L_p` Moment Monotonicity and Unimodality

Closed-form second, third, and fourth absolute moments of `twoSidedExpMeasure 1 t` and
monotonicity / unimodality of `t ↦ ‖bar E_t‖_p` on `[0, 1]` for `p = 2, 3, 4`.

## Main declarations

- `ProbabilityTheory.integral_abs_sq_twoSidedExpMeasure_one`,
  `ProbabilityTheory.integral_abs_cube_twoSidedExpMeasure_one`,
  `ProbabilityTheory.integral_abs_four_twoSidedExpMeasure_one`: closed-form second, third, and
  fourth absolute moments of `twoSidedExpMeasure 1 t`.
- `ProbabilityTheory.strictMonoOn_measureLpNorm_two`: `t ↦ ‖bar E_t‖_2` is strictly increasing on
  `[0, 1]`.
- `ProbabilityTheory.unimodal_measureLpNorm_three`: `t ↦ ‖bar E_t‖_3` is unimodal on `[0, 1]`.
- `ProbabilityTheory.measureLpNorm_three_lt_one`,
  `ProbabilityTheory.measureLpNorm_three_le_one`: `‖bar E_t‖_3 ≤ ‖bar E_1‖_3` for `t ∈ [1 / 5, 1]`,
  with strict inequality on `[1 / 5, 1)`.
- `ProbabilityTheory.strictAntiOn_measureLpNorm_four`: `t ↦ ‖bar E_t‖_4` is strictly decreasing on
  `[0, 1]`.

## References

* James Melbourne, Michael Roysdon, Colin Tang, Tomasz Tkocz, *From simplex slicing to sharp
  reverse Hölder inequalities*, arXiv:2505.00944 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma integral_pow_expMeasure_one (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂expMeasure 1 = (k.factorial : ℝ) := by
  have h := integral_rpow_expMeasure (r := 1) (q := (k : ℝ)) one_pos (by linarith)
  have hgam : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := by
    rw [Real.Gamma_nat_eq_factorial]
  simp_rw [← Real.rpow_natCast]
  rw [h, add_comm 1 (k : ℝ), hgam]
  simp

private lemma integrable_pow_expMeasure_one (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (expMeasure 1) := by
  have hfn : (fun x : ℝ ↦ x ^ k) = fun x : ℝ ↦ x ^ (k : ℝ) :=
    funext fun x ↦ (Real.rpow_natCast x k).symm
  rw [hfn, integrable_rpow_expMeasure_iff one_pos]
  linarith

private lemma integral_poly4_expMeasure_one (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    ∫ x : ℝ, (a₀ + (a₁ * x + (a₂ * x ^ 2 + (a₃ * x ^ 3 + a₄ * x ^ 4)))) ∂expMeasure 1 =
      a₀ + a₁ * 1 + a₂ * 2 + a₃ * 6 + a₄ * 24 := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have h0 : Integrable (fun _ : ℝ ↦ a₀) (expMeasure 1) := integrable_const _
  have h1 : Integrable (fun x : ℝ ↦ a₁ * x) (expMeasure 1) := by
    simpa using (integrable_pow_expMeasure_one 1).const_mul a₁
  have h2 : Integrable (fun x : ℝ ↦ a₂ * x ^ 2) (expMeasure 1) :=
    (integrable_pow_expMeasure_one 2).const_mul _
  have h3 : Integrable (fun x : ℝ ↦ a₃ * x ^ 3) (expMeasure 1) :=
    (integrable_pow_expMeasure_one 3).const_mul _
  have h4 : Integrable (fun x : ℝ ↦ a₄ * x ^ 4) (expMeasure 1) :=
    (integrable_pow_expMeasure_one 4).const_mul _
  have hi1 : ∫ x : ℝ, x ∂expMeasure 1 = 1 := by
    convert integral_pow_expMeasure_one 1 <;> norm_num [Nat.factorial_one]
  have h34 : Integrable (fun x : ℝ ↦ a₃ * x ^ 3 + a₄ * x ^ 4) (expMeasure 1) := h3.add h4
  have h234 : Integrable (fun x : ℝ ↦ a₂ * x ^ 2 + (a₃ * x ^ 3 + a₄ * x ^ 4)) (expMeasure 1) :=
    h2.add h34
  have h1234 : Integrable
      (fun x : ℝ ↦ a₁ * x + (a₂ * x ^ 2 + (a₃ * x ^ 3 + a₄ * x ^ 4))) (expMeasure 1) :=
    h1.add h234
  rw [integral_add h0 h1234, integral_add h1 h234, integral_add h2 h34, integral_add h3 h4,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, hi1, integral_pow_expMeasure_one 2,
    integral_pow_expMeasure_one 3, integral_pow_expMeasure_one 4]
  norm_num
  ring

private lemma integral_sq_mul_exp_zero_left (b : ℝ) :
    ∫ x in (0 : ℝ)..b, x ^ (2 : ℝ) * Real.exp x =
      (b ^ 2 - 2 * b + 2) * Real.exp b - 2 := by
  let F : ℝ → ℝ := fun x ↦ (x ^ 2 - 2 * x + 2) * Real.exp x
  have hF : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt F (x ^ (2 : ℝ) * Real.exp x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 2 * y + 2) (2 * x - 2) x :=
      ((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)).add_const 2
        |>.congr_deriv (by ring)
    refine (HasDerivAt.fun_mul h1 (Real.hasDerivAt_exp x)).congr_deriv ?_
    rw [Real.rpow_two]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 : ℝ) * Real.exp x) volume 0 b := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b)
      (by norm_num : (-1 : ℝ) < 2)).mul_continuousOn Real.continuous_exp.continuousOn
    simpa using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F]

private lemma integral_cube_mul_exp_zero_left (b : ℝ) :
    ∫ x in (0 : ℝ)..b, x ^ (3 : ℝ) * Real.exp x =
      (b ^ 3 - 3 * b ^ 2 + 6 * b - 6) * Real.exp b + 6 := by
  let F : ℝ → ℝ := fun x ↦ (x ^ 3 - 3 * x ^ 2 + 6 * x - 6) * Real.exp x
  have hF : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt F (x ^ (3 : ℝ) * Real.exp x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 3 - 3 * y ^ 2 + 6 * y - 6)
        (3 * x ^ 2 - 6 * x + 6) x :=
      (((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul 3)).add
        ((hasDerivAt_id' x).const_mul 6)).sub_const 6 |>.congr_deriv (by ring)
    refine (HasDerivAt.fun_mul h1 (Real.hasDerivAt_exp x)).congr_deriv ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (3 : ℝ) * Real.exp x) volume 0 b := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b)
      (by norm_num : (-1 : ℝ) < 3)).mul_continuousOn Real.continuous_exp.continuousOn
    simpa using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F]

private lemma integral_four_mul_exp_zero_left (b : ℝ) :
    ∫ x in (0 : ℝ)..b, x ^ (4 : ℝ) * Real.exp x =
      (b ^ 4 - 4 * b ^ 3 + 12 * b ^ 2 - 24 * b + 24) * Real.exp b - 24 := by
  let F : ℝ → ℝ := fun x ↦ (x ^ 4 - 4 * x ^ 3 + 12 * x ^ 2 - 24 * x + 24) * Real.exp x
  have hF : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt F (x ^ (4 : ℝ) * Real.exp x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 4 - 4 * y ^ 3 + 12 * y ^ 2 - 24 * y + 24)
        (4 * x ^ 3 - 12 * x ^ 2 + 24 * x - 24) x :=
      ((((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 4)).add
        ((hasDerivAt_pow 2 x).const_mul 12)).sub ((hasDerivAt_id' x).const_mul 24)).add_const 24
        |>.congr_deriv (by ring)
    refine (HasDerivAt.fun_mul h1 (Real.hasDerivAt_exp x)).congr_deriv ?_
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (4 : ℝ) * Real.exp x) volume 0 b := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b)
      (by norm_num : (-1 : ℝ) < 4)).mul_continuousOn Real.continuous_exp.continuousOn
    simpa using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F]

private lemma exp_one_sub_eq_inv (t : ℝ) :
    Real.exp (1 - t) = (Real.exp (t - 1))⁻¹ := by
  rw [← Real.exp_neg]
  congr 1
  ring

/-- Closed-form second moment `E|X_{1,t}|^2 = 1 + t ^ 2` for `t ∈ [0, 1]`. -/
theorem integral_abs_sq_twoSidedExpMeasure_one {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ x, |x| ^ (2 : ℝ) ∂twoSidedExpMeasure 1 t = 1 + t ^ 2 := by
  rw [integral_abs_rpow_twoSidedExpMeasure_one ht (by norm_num), integral_sq_mul_exp_zero_left]
  have hgam : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hfn : (fun x : ℝ ↦ (t * x + (1 - t)) ^ (2 : ℝ)) =
      fun x : ℝ ↦ (1 - t) ^ 2 +
        (2 * t * (1 - t) * x + (t ^ 2 * x ^ 2 + (0 * x ^ 3 + 0 * x ^ 4))) := by
    ext x
    rw [Real.rpow_two]
    ring
  rw [hgam, hfn, integral_poly4_expMeasure_one, exp_one_sub_eq_inv]
  have hE0 : Real.exp (t - 1) ≠ 0 := Real.exp_ne_zero _
  have h1t : 1 + t ≠ 0 := by linarith [ht.1]
  field_simp
  ring

/-- Closed-form third moment `E|X_{1,t}|^3 = 2 (6 exp (t - 1) / (1 + t) + t ^ 3 - 1)` for
`t ∈ [0, 1]`. -/
theorem integral_abs_cube_twoSidedExpMeasure_one {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ x, |x| ^ (3 : ℝ) ∂twoSidedExpMeasure 1 t =
      2 * (6 * Real.exp (t - 1) / (1 + t) + t ^ 3 - 1) := by
  rw [integral_abs_rpow_twoSidedExpMeasure_one ht (by norm_num), integral_cube_mul_exp_zero_left]
  have hgam : Real.Gamma ((3 : ℝ) + 1) = 6 := by
    rw [show (3 : ℝ) + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hfn : (fun x : ℝ ↦ (t * x + (1 - t)) ^ (3 : ℝ)) =
      fun x : ℝ ↦ (1 - t) ^ 3 +
        (3 * t * (1 - t) ^ 2 * x +
          (3 * t ^ 2 * (1 - t) * x ^ 2 + (t ^ 3 * x ^ 3 + 0 * x ^ 4))) := by
    ext x
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hgam, hfn, integral_poly4_expMeasure_one, exp_one_sub_eq_inv]
  have hE0 : Real.exp (t - 1) ≠ 0 := Real.exp_ne_zero _
  have h1t : 1 + t ≠ 0 := by linarith [ht.1]
  field_simp
  ring

/-- Closed-form fourth moment `E|X_{1,t}|^4 = 9 t ^ 4 + 6 t ^ 2 + 9` for `t ∈ [0, 1]`. -/
theorem integral_abs_four_twoSidedExpMeasure_one {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫ x, |x| ^ (4 : ℝ) ∂twoSidedExpMeasure 1 t = 9 * t ^ 4 + 6 * t ^ 2 + 9 := by
  rw [integral_abs_rpow_twoSidedExpMeasure_one ht (by norm_num), integral_four_mul_exp_zero_left]
  have hgam : Real.Gamma ((4 : ℝ) + 1) = 24 := by
    rw [show (4 : ℝ) + 1 = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hfn : (fun x : ℝ ↦ (t * x + (1 - t)) ^ (4 : ℝ)) =
      fun x : ℝ ↦ (1 - t) ^ 4 +
        (4 * t * (1 - t) ^ 3 * x +
          (6 * t ^ 2 * (1 - t) ^ 2 * x ^ 2 + (4 * t ^ 3 * (1 - t) * x ^ 3 + t ^ 4 * x ^ 4))) := by
    ext x
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hgam, hfn, integral_poly4_expMeasure_one, exp_one_sub_eq_inv]
  have hE0 : Real.exp (t - 1) ≠ 0 := Real.exp_ne_zero _
  have h1t : 1 + t ≠ 0 := by linarith [ht.1]
  field_simp
  ring

private lemma normFactor_neg_nat_eq {t : ℝ} (ht : -1 < t) (n : ℕ) :
    (twoSidedExpNormFactor t) ^ (-(n : ℝ)) =
      (1 / 2 : ℝ) ^ n * Real.exp ((n : ℝ) * (1 - t)) * (1 + t) ^ n := by
  rw [Real.rpow_neg (twoSidedExpNormFactor_pos ht).le, Real.rpow_natCast, twoSidedExpNormFactor_def,
    ← inv_pow, inv_div, div_pow, mul_pow, ← Real.exp_natCast_mul]
  have hexp_inv : (Real.exp ((n : ℝ) * (t - 1)))⁻¹ = Real.exp ((n : ℝ) * (1 - t)) := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [div_eq_mul_inv, mul_inv, ← inv_pow, hexp_inv]
  ring

private lemma strictMonoOn_rpow_pos_of_strictMonoOn {f : ℝ → ℝ} {s : Set ℝ} {p : ℝ} (hp : 0 < p)
    (hf_nonneg : ∀ x ∈ s, 0 ≤ f x) (hf : StrictMonoOn f s) :
    StrictMonoOn (fun x ↦ (f x) ^ p) s := fun x hx _y hy hxy ↦
  Real.rpow_lt_rpow (hf_nonneg x hx) (hf hx hy hxy) hp

private lemma strictAntiOn_rpow_pos_of_strictAntiOn {f : ℝ → ℝ} {s : Set ℝ} {p : ℝ} (hp : 0 < p)
    (hf_nonneg : ∀ x ∈ s, 0 ≤ f x) (hf : StrictAntiOn f s) :
    StrictAntiOn (fun x ↦ (f x) ^ p) s := fun _x hx y hy hxy ↦
  Real.rpow_lt_rpow (hf_nonneg y hy) (hf hx hy hxy) hp

/-- `t ↦ ‖bar E_t‖_2` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_measureLpNorm_two :
    StrictMonoOn (fun t : ℝ ↦ measureLpNorm (normTwoSidedExpMeasure t) 2) (Icc 0 1) := by
  have heq : EqOn (fun t : ℝ ↦ measureLpNorm (normTwoSidedExpMeasure t) 2)
      (fun t : ℝ ↦ (∫ x, |x| ^ (2 : ℝ) ∂normTwoSidedExpMeasure t) ^ (1 / 2 : ℝ)) (Icc 0 1) :=
    fun t _ ↦ measureLpNorm_of_ne_zero _ (by norm_num)
  refine StrictMonoOn.congr ?_ (fun t ht ↦ (heq ht).symm)
  refine strictMonoOn_rpow_pos_of_strictMonoOn (by norm_num)
    (fun t _ ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) ?_
  let G₂ : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * Real.exp (2 * (1 - t)) * ((1 + t ^ 2) * (1 + t) ^ 2)
  have hG₂ : EqOn (fun t : ℝ ↦ ∫ x, |x| ^ (2 : ℝ) ∂normTwoSidedExpMeasure t) G₂ (Icc 0 1) := by
    intro t ht
    dsimp only
    rw [integral_abs_rpow_normTwoSidedExpMeasure ht, integral_abs_sq_twoSidedExpMeasure_one ht,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, normFactor_neg_nat_eq (by linarith [ht.1]) 2]
    norm_num [G₂]
    ring
  refine StrictMonoOn.congr ?_ (fun t ht ↦ (hG₂ ht).symm)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hd : HasDerivAt G₂ ((1 / 2 : ℝ) * Real.exp (2 * (1 - t)) * t ^ 2 * (1 - t ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.exp (2 * (1 - s)))
        (-(1 / 2 : ℝ) * Real.exp (2 * (1 - t))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) t :=
        ((hasDerivAt_id' t).const_sub 1).const_mul 2 |>.congr_deriv (by ring)
      exact (hlin.exp.const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) * (1 + s) ^ 2)
        (2 * t * (1 + t) ^ 2 + (1 + t ^ 2) * (2 * (1 + t))) t := by
      have h2a : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + s ^ 2) (2 * t) t :=
        (hasDerivAt_pow 2 t).const_add 1 |>.congr_deriv (by ring)
      have h2b : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t)) t :=
        ((hasDerivAt_id' t).const_add 1).pow 2 |>.congr_deriv (by ring)
      exact HasDerivAt.fun_mul h2a h2b
    refine (HasDerivAt.fun_mul h1 h2).congr_deriv ?_
    ring
  rw [hd.deriv]
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have ht0 : 0 < t := ht.1
  positivity

/-- `t ↦ ‖bar E_t‖_4` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_measureLpNorm_four :
    StrictAntiOn (fun t : ℝ ↦ measureLpNorm (normTwoSidedExpMeasure t) 4) (Icc 0 1) := by
  have heq : EqOn (fun t : ℝ ↦ measureLpNorm (normTwoSidedExpMeasure t) 4)
      (fun t : ℝ ↦ (∫ x, |x| ^ (4 : ℝ) ∂normTwoSidedExpMeasure t) ^ (1 / 4 : ℝ)) (Icc 0 1) :=
    fun t _ ↦ measureLpNorm_of_ne_zero _ (by norm_num)
  refine StrictAntiOn.congr ?_ (fun t ht ↦ (heq ht).symm)
  refine strictAntiOn_rpow_pos_of_strictAntiOn (by norm_num)
    (fun t _ ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) ?_
  let G₄ : ℝ → ℝ := fun t ↦
    (1 / 16 : ℝ) * Real.exp (4 * (1 - t)) * ((1 + t) ^ 4 * (9 * t ^ 4 + 6 * t ^ 2 + 9))
  have hG₄ : EqOn (fun t : ℝ ↦ ∫ x, |x| ^ (4 : ℝ) ∂normTwoSidedExpMeasure t) G₄ (Icc 0 1) := by
    intro t ht
    dsimp only
    rw [integral_abs_rpow_normTwoSidedExpMeasure ht, integral_abs_four_twoSidedExpMeasure_one ht,
      show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, normFactor_neg_nat_eq (by linarith [ht.1]) 4]
    norm_num [G₄]
    ring
  refine StrictAntiOn.congr ?_ (fun t ht ↦ (hG₄ ht).symm)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (by fun_prop) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hd : HasDerivAt G₄
      (-(3 / 4 : ℝ) * Real.exp (4 * (1 - t)) * t * (1 - t) ^ 2 * (1 + t) ^ 3 *
        (3 * t ^ 2 + 3 * t + 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 16 : ℝ) * Real.exp (4 * (1 - s)))
        (-(1 / 4 : ℝ) * Real.exp (4 * (1 - t))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 4 * (1 - s)) (-4) t :=
        ((hasDerivAt_id' t).const_sub 1).const_mul 4 |>.congr_deriv (by ring)
      exact (hlin.exp.const_mul (1 / 16 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 4 * (9 * s ^ 4 + 6 * s ^ 2 + 9))
        (4 * (1 + t) ^ 3 * (9 * t ^ 4 + 6 * t ^ 2 + 9) +
          (1 + t) ^ 4 * (36 * t ^ 3 + 12 * t)) t := by
      have h2a : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 4) (4 * (1 + t) ^ 3) t :=
        ((hasDerivAt_id' t).const_add 1).pow 4 |>.congr_deriv (by ring)
      have h2b : HasDerivAt (fun s : ℝ ↦ 9 * s ^ 4 + 6 * s ^ 2 + 9) (36 * t ^ 3 + 12 * t) t :=
        (((hasDerivAt_pow 4 t).const_mul 9).add
          ((hasDerivAt_pow 2 t).const_mul 6)).add_const 9 |>.congr_deriv (by ring)
      exact HasDerivAt.fun_mul h2a h2b
    refine (HasDerivAt.fun_mul h1 h2).congr_deriv ?_
    ring
  rw [hd.deriv]
  have hpos : 0 < (3 / 4 : ℝ) * Real.exp (4 * (1 - t)) * t * (1 - t) ^ 2 * (1 + t) ^ 3 *
      (3 * t ^ 2 + 3 * t + 2) := by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1tp : 0 < 1 + t := by linarith [ht.1]
    have ht0 : 0 < t := ht.1
    positivity
  linarith

/-- `t ↦ ‖bar E_t‖_3` is unimodal on `[0, 1]`: there exists `t₀ ∈ (0, 1)` such that it is
strictly decreasing on `[0, t₀]` and strictly increasing on `[t₀, 1]`. -/
theorem unimodal_measureLpNorm_three :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      StrictAntiOn (fun t : ℝ ↦ measureLpNorm (normTwoSidedExpMeasure t) 3) (Icc 0 t₀) ∧
      StrictMonoOn (fun t : ℝ ↦ measureLpNorm (normTwoSidedExpMeasure t) 3) (Icc t₀ 1) := by
  let G₃ : ℝ → ℝ := fun t ↦
    (3 / 2 : ℝ) * Real.exp (2 * (1 - t)) * (1 + t) ^ 2 +
      (1 / 4 : ℝ) * Real.exp (3 * (1 - t)) * ((1 + t) ^ 3 * (t ^ 3 - 1))
  have hG₃ : EqOn (fun t : ℝ ↦ ∫ x, |x| ^ (3 : ℝ) ∂normTwoSidedExpMeasure t) G₃ (Icc 0 1) := by
    intro t ht
    dsimp only
    rw [integral_abs_rpow_normTwoSidedExpMeasure ht, integral_abs_cube_twoSidedExpMeasure_one ht,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, normFactor_neg_nat_eq (by linarith [ht.1]) 3]
    have hEinv : Real.exp (t - 1) = (Real.exp (1 - t))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have hE2 : Real.exp (2 * (1 - t)) = (Real.exp (1 - t)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have hE3 : Real.exp ((3 : ℝ) * (1 - t)) = (Real.exp (1 - t)) ^ 3 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have hE3' : Real.exp (((3 : ℕ) : ℝ) * (1 - t)) = (Real.exp (1 - t)) ^ 3 := by
      rw [← Real.exp_natCast_mul]
    have hE0 : Real.exp (1 - t) ≠ 0 := Real.exp_ne_zero _
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    dsimp only [G₃]
    rw [hEinv, hE2, hE3, hE3']
    field_simp
    ring
  let h : ℝ → ℝ := fun t ↦ 2 * t ^ 2 + 2 * t + 1 - t ^ 4 - 4 * Real.exp (t - 1)
  let h₁ : ℝ → ℝ := fun t ↦ 4 * t + 2 - 4 * t ^ 3 - 4 * Real.exp (t - 1)
  let h₂ : ℝ → ℝ := fun t ↦ 4 - 12 * t ^ 2 - 4 * Real.exp (t - 1)
  have hh₂_anti : StrictAntiOn h₂ (Icc 0 1) := by
    intro x hx y hy hxy
    dsimp only [h₂]
    have hsq : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [hx.1, hy.1]) hxy
    have hexp : Real.exp (x - 1) < Real.exp (y - 1) := Real.exp_strictMono (by linarith)
    linarith
  have hh₂_0 : 0 < h₂ 0 := by
    dsimp only [h₂]
    norm_num
  have hh₂_1 : h₂ 1 < 0 := by
    dsimp only [h₂]
    norm_num
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    (by fun_prop : ContinuousOn h₂ (Icc 0 1)) ⟨hh₂_1.le, hh₂_0.le⟩
  have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1 (fun h0 ↦ by rw [← h0] at hc_eq; linarith)
  have hc_lt : c < 1 := lt_of_le_of_ne hc_mem.2 (fun h1 ↦ by rw [h1] at hc_eq; linarith)
  have hh₁_mono : StrictMonoOn h₁ (Icc 0 c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 c) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt h₁ (h₂ t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id' t).sub_const 1
      refine ((((hasDerivAt_id' t).const_mul 4).add_const 2).sub
        ((hasDerivAt_pow 3 t).const_mul 4)).sub ((hlin.exp).const_mul 4) |>.congr_deriv ?_
      dsimp only [h₂]
      ring
    rw [hd.deriv, ← hc_eq]
    exact hh₂_anti ⟨ht.1.le, ht.2.le.trans hc_mem.2⟩ hc_mem ht.2
  have hh₁_anti : StrictAntiOn h₁ (Icc c 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc c 1) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt h₁ (h₂ t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id' t).sub_const 1
      refine ((((hasDerivAt_id' t).const_mul 4).add_const 2).sub
        ((hasDerivAt_pow 3 t).const_mul 4)).sub ((hlin.exp).const_mul 4) |>.congr_deriv ?_
      dsimp only [h₂]
      ring
    rw [hd.deriv, ← hc_eq]
    exact hh₂_anti hc_mem ⟨hc_mem.1.trans ht.1.le, ht.2.le⟩ ht.1
  have hh₁_0 : 0 < h₁ 0 := by
    dsimp only [h₁]
    norm_num
    linarith [Real.exp_neg_one_lt_half]
  have hh₁_1 : h₁ 1 < 0 := by
    dsimp only [h₁]
    norm_num
  have hh₁_c : 0 < h₁ c := lt_trans hh₁_0 (hh₁_mono (left_mem_Icc.mpr hc_pos.le)
    (right_mem_Icc.mpr hc_pos.le) hc_pos)
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc' hc_lt.le
    (by fun_prop : ContinuousOn h₁ (Icc c 1)) ⟨hh₁_1.le, hh₁_c.le⟩
  have ht₁_gt_c : c < t₁ := lt_of_le_of_ne ht₁_mem.1 (fun heq ↦ by rw [← heq] at ht₁_eq; linarith)
  have ht₁_lt_1 : t₁ < 1 := lt_of_le_of_ne ht₁_mem.2 (fun heq ↦ by rw [heq] at ht₁_eq; linarith)
  have hh₁_pos_on : ∀ t ∈ Ico 0 t₁, 0 < h₁ t := by
    intro t ht
    rcases le_total t c with htc | hct
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact hh₁_0
      · exact lt_trans hh₁_0 (hh₁_mono (left_mem_Icc.mpr hc_pos.le) ⟨ht.1, htc⟩ ht0)
    · exact ht₁_eq ▸ hh₁_anti ⟨hct, ht.2.le.trans ht₁_mem.2⟩ ht₁_mem ht.2
  have hh₁_neg_on : ∀ t ∈ Ioc t₁ 1, h₁ t < 0 := by
    intro t ht
    exact ht₁_eq ▸ hh₁_anti ht₁_mem ⟨ht₁_mem.1.trans ht.1.le, ht.2⟩ ht.1
  have hh_mono : StrictMonoOn h (Icc 0 t₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t₁) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt h (h₁ t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id' t).sub_const 1
      refine (((((hasDerivAt_pow 2 t).const_mul 2).add ((hasDerivAt_id' t).const_mul 2)).add_const
        1).sub (hasDerivAt_pow 4 t)).sub ((hlin.exp).const_mul 4) |>.congr_deriv ?_
      dsimp only [h₁]
      ring
    rw [hd.deriv]
    exact hh₁_pos_on t ⟨ht.1.le, ht.2⟩
  have hh_anti : StrictAntiOn h (Icc t₁ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t₁ 1) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt h (h₁ t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id' t).sub_const 1
      refine (((((hasDerivAt_pow 2 t).const_mul 2).add ((hasDerivAt_id' t).const_mul 2)).add_const
        1).sub (hasDerivAt_pow 4 t)).sub ((hlin.exp).const_mul 4) |>.congr_deriv ?_
      dsimp only [h₁]
      ring
    rw [hd.deriv]
    exact hh₁_neg_on t ⟨ht.1, ht.2.le⟩
  have hh_0 : h 0 < 0 := by
    dsimp only [h]
    norm_num
    linarith [Real.exp_neg_one_gt_d9]
  have hh_1 : h 1 = 0 := by
    dsimp only [h]
    norm_num
  have hh_t₁ : 0 < h t₁ :=
    hh_1 ▸ hh_anti (left_mem_Icc.mpr ht₁_lt_1.le) (right_mem_Icc.mpr ht₁_lt_1.le) ht₁_lt_1
  have ht₁_pos : 0 < t₁ := lt_trans hc_pos ht₁_gt_c
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc ht₁_pos.le
    (by fun_prop : ContinuousOn h (Icc 0 t₁)) ⟨hh_0.le, hh_t₁.le⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (fun heq ↦ by rw [← heq] at ht₀_eq; linarith)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.2 (fun heq ↦ by rw [heq] at ht₀_eq; linarith)
  have ht₀_lt_1 : t₀ < 1 := lt_trans ht₀_lt_t₁ ht₁_lt_1
  have hh_neg_on : ∀ t ∈ Ioo 0 t₀, h t < 0 := fun t ht ↦
    ht₀_eq ▸ hh_mono ⟨ht.1.le, ht.2.le.trans ht₀_mem.2⟩ ht₀_mem ht.2
  have hh_pos_on : ∀ t ∈ Ioo t₀ 1, 0 < h t := by
    intro t ht
    rcases le_total t t₁ with htt₁ | ht₁t
    · exact ht₀_eq ▸ hh_mono ht₀_mem ⟨ht₀_mem.1.trans ht.1.le, htt₁⟩ ht.1
    · rcases eq_or_lt_of_le ht₁t with rfl | hlt
      · exact hh_t₁
      · exact hh_1 ▸ hh_anti ⟨ht₁t, ht.2.le⟩ (right_mem_Icc.mpr ht₁_lt_1.le) ht.2
  have hG₃_deriv : ∀ t : ℝ,
      HasDerivAt G₃ ((3 / 4 : ℝ) * Real.exp (3 * (1 - t)) * t * (1 + t) * h t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * Real.exp (2 * (1 - s)) * (1 + s) ^ 2)
        (-3 * Real.exp (2 * (1 - t)) * t * (1 + t)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * Real.exp (2 * (1 - s)))
          (-3 * Real.exp (2 * (1 - t))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) t :=
          ((hasDerivAt_id' t).const_sub 1).const_mul 2 |>.congr_deriv (by ring)
        exact (hlin.exp.const_mul (3 / 2 : ℝ)).congr_deriv (by ring)
      have hb : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t)) t :=
        ((hasDerivAt_id' t).const_add 1).pow 2 |>.congr_deriv (by ring)
      exact (HasDerivAt.fun_mul ha hb).congr_deriv (by ring)
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.exp (3 * (1 - s)) * ((1 + s) ^ 3 * (s ^ 3 - 1)))
        ((3 / 4 : ℝ) * Real.exp (3 * (1 - t)) * t * (1 + t) ^ 2 * (-t ^ 3 + t ^ 2 + t + 1)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.exp (3 * (1 - s)))
          (-(3 / 4 : ℝ) * Real.exp (3 * (1 - t))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 3 * (1 - s)) (-3) t :=
          ((hasDerivAt_id' t).const_sub 1).const_mul 3 |>.congr_deriv (by ring)
        exact (hlin.exp.const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
      have hb : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 3 * (s ^ 3 - 1))
          (3 * (1 + t) ^ 2 * (t ^ 3 - 1) + (1 + t) ^ 3 * (3 * t ^ 2)) t := by
        have hb1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 3) (3 * (1 + t) ^ 2) t :=
          ((hasDerivAt_id' t).const_add 1).pow 3 |>.congr_deriv (by ring)
        have hb2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 - 1) (3 * t ^ 2) t :=
          (hasDerivAt_pow 3 t).sub_const 1 |>.congr_deriv (by ring)
        exact HasDerivAt.fun_mul hb1 hb2
      refine (HasDerivAt.fun_mul ha hb).congr_deriv ?_
      ring
    have hexp_eq : Real.exp (3 * (1 - t)) * Real.exp (t - 1) = Real.exp (2 * (1 - t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    refine (HasDerivAt.fun_add hd1 hd2).congr_deriv ?_
    dsimp only [h]
    calc -3 * Real.exp (2 * (1 - t)) * t * (1 + t) +
          3 / 4 * Real.exp (3 * (1 - t)) * t * (1 + t) ^ 2 * (-t ^ 3 + t ^ 2 + t + 1)
        = -3 * (Real.exp (3 * (1 - t)) * Real.exp (t - 1)) * t * (1 + t) +
          3 / 4 * Real.exp (3 * (1 - t)) * t * (1 + t) ^ 2 * (-t ^ 3 + t ^ 2 + t + 1) := by
          rw [hexp_eq]
      _ = 3 / 4 * Real.exp (3 * (1 - t)) * t * (1 + t) *
          (2 * t ^ 2 + 2 * t + 1 - t ^ 4 - 4 * Real.exp (t - 1)) := by ring
  have hG₃_anti : StrictAntiOn G₃ (Icc 0 t₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t₀) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hG₃_deriv t).deriv]
    have hht : 0 < -h t := neg_pos.mpr (hh_neg_on t ht)
    have htpos : 0 < t := ht.1
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hpos : 0 < (3 / 4 : ℝ) * Real.exp (3 * (1 - t)) * t * (1 + t) * (-h t) := by positivity
    linarith
  have hG₃_mono : StrictMonoOn G₃ (Icc t₀ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₀ 1) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hG₃_deriv t).deriv]
    have hht : 0 < h t := hh_pos_on t ht
    have htpos : 0 < t := lt_trans ht₀_pos ht.1
    have h1t : 0 < 1 + t := by linarith
    positivity
  have heq3 : EqOn (fun t : ℝ ↦ measureLpNorm (normTwoSidedExpMeasure t) 3)
      (fun t : ℝ ↦ (G₃ t) ^ (1 / 3 : ℝ)) (Icc 0 1) := by
    intro t ht
    dsimp only
    rw [measureLpNorm_of_ne_zero _ (by norm_num)]
    exact congrArg (· ^ (1 / 3 : ℝ)) (hG₃ ht)
  have hG₃_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G₃ t := fun t ht ↦
    hG₃ ht ▸ integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _
  refine ⟨t₀, ⟨ht₀_pos, ht₀_lt_1⟩, ?_, ?_⟩
  · refine StrictAntiOn.congr ?_ (fun t ht ↦ (heq3 ⟨ht.1, ht.2.trans ht₀_lt_1.le⟩).symm)
    exact strictAntiOn_rpow_pos_of_strictAntiOn (by norm_num)
      (fun t ht ↦ hG₃_nonneg t ⟨ht.1, ht.2.trans ht₀_lt_1.le⟩) hG₃_anti
  · refine StrictMonoOn.congr ?_ (fun t ht ↦ (heq3 ⟨ht₀_pos.le.trans ht.1, ht.2⟩).symm)
    exact strictMonoOn_rpow_pos_of_strictMonoOn (by norm_num)
      (fun t ht ↦ hG₃_nonneg t ⟨ht₀_pos.le.trans ht.1, ht.2⟩) hG₃_mono

/-- For all `t ∈ [1 / 5, 1)`, `‖bar E_t‖_3 < ‖bar E_1‖_3`. -/
theorem measureLpNorm_three_lt_one {t : ℝ} (ht : t ∈ Ico (1 / 5 : ℝ) 1) :
    measureLpNorm (normTwoSidedExpMeasure t) 3 <
      measureLpNorm (normTwoSidedExpMeasure 1) 3 := by
  obtain ⟨t₀, ht₀_mem, hanti, hmono⟩ := unimodal_measureLpNorm_three
  rcases le_total t t₀ with htt₀ | ht₀t
  · have hle : measureLpNorm (normTwoSidedExpMeasure t) 3 ≤
        measureLpNorm (normTwoSidedExpMeasure (1 / 5)) 3 := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact le_rfl
      · exact (hanti ⟨by norm_num, by linarith⟩ ⟨by linarith [ht.1], htt₀⟩ hlt).le
    have h15 : measureLpNorm (normTwoSidedExpMeasure (1 / 5)) 3 <
        measureLpNorm (normTwoSidedExpMeasure 1) 3 := by
      rw [measureLpNorm_normTwoSidedExpMeasure_one_three, measureLpNorm_of_ne_zero _ (by norm_num),
        integral_abs_rpow_normTwoSidedExpMeasure (by norm_num)]
      have hnn : 0 ≤ (2 : ℝ) * (6 * Real.exp (1 / 5 - 1) / (1 + 1 / 5) + (1 / 5) ^ 3 - 1) := by
        rw [← integral_abs_cube_twoSidedExpMeasure_one (by norm_num)]
        exact integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _
      rw [integral_abs_cube_twoSidedExpMeasure_one (by norm_num),
        show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, normFactor_neg_nat_eq (by norm_num) 3]
      refine Real.rpow_lt_rpow (mul_nonneg (by positivity) hnn) ?_ (by norm_num)
      have hub : Real.exp (2 / 5) ≤ 745913 / 500000 := by
        have h := Real.exp_bound' (x := 2 / 5) (by norm_num) (by norm_num) (by norm_num : 0 < 6)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
        linarith
      have hlb : (745909 / 500000 : ℝ) ≤ Real.exp (2 / 5) := by
        have h := Real.sum_le_exp_of_nonneg (x := 2 / 5) (by norm_num) 6
        norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
        linarith
      rw [show ((3 : ℕ) : ℝ) * (1 - 1 / 5) = 12 / 5 by norm_num,
        show (1 / 5 : ℝ) - 1 = -(4 / 5) by norm_num]
      have hexp8 : Real.exp (12 / 5) * Real.exp (-(4 / 5)) = (Real.exp (2 / 5)) ^ 4 := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]
        congr 1
        ring
      have hexp12 : Real.exp (12 / 5) = (Real.exp (2 / 5)) ^ 6 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      have hpow4 : (Real.exp (2 / 5)) ^ 4 ≤ (745913 / 500000 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hub 4
      have hpow6 : (745909 / 500000 : ℝ) ^ 6 ≤ (Real.exp (2 / 5)) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) hlb 6
      have hsplit : (1 / 2 : ℝ) ^ 3 * Real.exp (12 / 5) * (1 + 1 / 5) ^ 3 *
          (2 * (6 * Real.exp (-(4 / 5)) / (1 + 1 / 5) + (1 / 5) ^ 3 - 1)) =
          (54 / 25 : ℝ) * (Real.exp (12 / 5) * Real.exp (-(4 / 5))) -
          (6696 / 15625 : ℝ) * Real.exp (12 / 5) := by
        ring
      rw [hsplit, hexp8, hexp12]
      norm_num at hpow4 hpow6 ⊢
      linarith
    exact lt_of_le_of_lt hle h15
  · exact hmono ⟨ht₀t, ht.2.le⟩ (right_mem_Icc.mpr ht₀_mem.2.le) ht.2

/-- For all `t ∈ [1 / 5, 1]`, `‖bar E_t‖_3 ≤ ‖bar E_1‖_3`. -/
theorem measureLpNorm_three_le_one {t : ℝ} (ht : t ∈ Icc (1 / 5 : ℝ) 1) :
    measureLpNorm (normTwoSidedExpMeasure t) 3 ≤
      measureLpNorm (normTwoSidedExpMeasure 1) 3 := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact le_rfl
  · exact (measureLpNorm_three_lt_one ⟨ht.1, hlt⟩).le

end ProbabilityTheory

end
