module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Barnes/Zamolodchikov Double Gamma Function: Integral Representation

This module develops the foundational Zamolodchikov integral representation for the logarithm
`log Γ_b(z)` of the Barnes/Zamolodchikov double gamma function on the open right half-plane
`{z : ℂ | 0 < z.re}` for parameter `b > 0`.

## Main declarations

* `Real.doubleGammaQ`, `Complex.doubleGammaQ`: background charge `Q = b + b⁻¹`, duality
  `Q(b⁻¹) = Q(b)`, and lower bound `2 ≤ Q`.
* `Real.doubleGammaIntegrand`, `Complex.doubleGammaIntegrand`: Zamolodchikov integrand on
  `(0, ∞)`, duality, vanishing at `Q / 2`, and real-complex compatibility.
* `Complex.integrableOn_doubleGammaIntegrand`, `Real.integrableOn_doubleGammaIntegrand`:
  integrability on `(0, ∞)` for `0 < b` and `0 < z.re` (resp. `0 < x`).
* `Real.doubleGammaLog`, `Complex.doubleGammaLog`: Zamolodchikov logarithm `log Γ_b`, duality
  `b ↔ b⁻¹`, normalization at `Q / 2`, holomorphy (`Complex.differentiableOn_doubleGammaLog`),
  and analyticity (`Complex.analyticOnNhd_doubleGammaLog`) on `{z : ℂ | 0 < z.re}`.
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped Topology

/-! ### Background charge and Zamolodchikov integrand -/

namespace Real

/-- Background charge `Q(b) = b + b⁻¹` for the Barnes/Zamolodchikov double gamma function. -/
noncomputable def doubleGammaQ (b : ℝ) : ℝ := b + b⁻¹

/-- Definitional unfolding of `Real.doubleGammaQ`. -/
theorem doubleGammaQ_def (b : ℝ) : doubleGammaQ b = b + b⁻¹ := by rfl

@[simp, grind =]
theorem doubleGammaQ_inv (b : ℝ) : doubleGammaQ b⁻¹ = doubleGammaQ b := by
  simp [doubleGammaQ_def, add_comm]

@[simp, grind =]
theorem doubleGammaQ_one : doubleGammaQ 1 = 2 := by norm_num [doubleGammaQ_def]

/-- Lower bound `2 ≤ doubleGammaQ b` for `0 < b`. -/
theorem two_le_doubleGammaQ {b : ℝ} (hb : 0 < b) : 2 ≤ doubleGammaQ b := by
  rw [doubleGammaQ_def]
  have hsq : 0 ≤ (b - 1) ^ 2 := sq_nonneg (b - 1)
  have hmul : b * 2 ≤ b * (b + b⁻¹) := by rw [mul_add, mul_inv_cancel₀ hb.ne']; nlinarith
  exact le_of_mul_le_mul_left hmul hb

/-- Strict positivity `0 < doubleGammaQ b` for `0 < b`. -/
theorem doubleGammaQ_pos {b : ℝ} (hb : 0 < b) : 0 < doubleGammaQ b :=
  lt_of_lt_of_le zero_lt_two (two_le_doubleGammaQ hb)

/-- Real Zamolodchikov integrand on `(0, ∞)` for `log Γ_b(x)`. -/
noncomputable def doubleGammaIntegrand (b x t : ℝ) : ℝ :=
  t⁻¹ * ((exp (-x * t) - exp (-(doubleGammaQ b / 2) * t)) /
      ((1 - exp (-b * t)) * (1 - exp (-b⁻¹ * t))) -
    (doubleGammaQ b / 2 - x) ^ 2 / 2 * exp (-t) + (x - doubleGammaQ b / 2) / t)

/-- Definitional unfolding of `Real.doubleGammaIntegrand`. -/
theorem doubleGammaIntegrand_def (b x t : ℝ) :
    doubleGammaIntegrand b x t =
      t⁻¹ * ((exp (-x * t) - exp (-(doubleGammaQ b / 2) * t)) /
          ((1 - exp (-b * t)) * (1 - exp (-b⁻¹ * t))) -
        (doubleGammaQ b / 2 - x) ^ 2 / 2 * exp (-t) + (x - doubleGammaQ b / 2) / t) := by
  rfl

end Real

namespace Complex

/-- Complex background charge `Q(b) = (b + b⁻¹ : ℝ)` cast to `ℂ`. -/
noncomputable def doubleGammaQ (b : ℝ) : ℂ := (Real.doubleGammaQ b : ℂ)

/-- Definitional unfolding of `Complex.doubleGammaQ`. -/
theorem doubleGammaQ_def (b : ℝ) : doubleGammaQ b = ((b + b⁻¹ : ℝ) : ℂ) := by rfl

/-- Compatibility between `Real.doubleGammaQ` and `Complex.doubleGammaQ`. -/
theorem doubleGammaQ_ofReal (b : ℝ) : (Real.doubleGammaQ b : ℂ) = doubleGammaQ b := by rfl

@[simp, grind =]
theorem doubleGammaQ_inv (b : ℝ) : doubleGammaQ b⁻¹ = doubleGammaQ b := by
  simp [doubleGammaQ, Real.doubleGammaQ_inv]

@[simp, grind =]
theorem doubleGammaQ_one : doubleGammaQ 1 = 2 := by simp [doubleGammaQ, Real.doubleGammaQ_one]

/-- Complex Zamolodchikov integrand on `(0, ∞)` for `log Γ_b(z)`. -/
noncomputable def doubleGammaIntegrand (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ)⁻¹ * ((Complex.exp (-z * (t : ℂ)) - Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))) /
      ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) -
    (doubleGammaQ b / 2 - z) ^ 2 / 2 * Complex.exp (-(t : ℂ)) + (z - doubleGammaQ b / 2) / (t : ℂ))

/-- Definitional unfolding of `Complex.doubleGammaIntegrand`. -/
theorem doubleGammaIntegrand_def (b : ℝ) (z : ℂ) (t : ℝ) :
    doubleGammaIntegrand b z t =
      (t : ℂ)⁻¹ * ((Complex.exp (-z * (t : ℂ)) -
          Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))) /
          ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) *
            (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) -
        (doubleGammaQ b / 2 - z) ^ 2 / 2 * Complex.exp (-(t : ℂ)) +
        (z - doubleGammaQ b / 2) / (t : ℂ)) := by
  rfl

@[simp, grind =]
theorem doubleGammaIntegrand_inv (b : ℝ) (z : ℂ) (t : ℝ) :
    doubleGammaIntegrand b⁻¹ z t = doubleGammaIntegrand b z t := by
  simp only [doubleGammaIntegrand_def, doubleGammaQ_inv, Complex.ofReal_inv, inv_inv]
  ring_nf

@[simp, grind =]
theorem doubleGammaIntegrand_half_Q (b : ℝ) (t : ℝ) :
    doubleGammaIntegrand b (doubleGammaQ b / 2) t = 0 := by
  simp [doubleGammaIntegrand_def]

/-- Coercion compatibility between `Real.doubleGammaIntegrand` and
`Complex.doubleGammaIntegrand`. -/
theorem doubleGammaIntegrand_ofReal (b x t : ℝ) :
    doubleGammaIntegrand b (x : ℂ) t = (Real.doubleGammaIntegrand b x t : ℂ) := by
  simp only [doubleGammaIntegrand_def, Real.doubleGammaIntegrand_def, doubleGammaQ]
  push_cast; ring_nf

/-! ### Elementary kernel bounds and integrability on `(0, ∞)` -/

private noncomputable def sinhDouble (u : ℝ) : ℝ := Real.exp (u / 2) - Real.exp (-u / 2)

private theorem le_sinhDouble {u : ℝ} (hu : 0 ≤ u) : u ≤ sinhDouble u := by
  let f : ℝ → ℝ := fun s ↦ sinhDouble s - s
  have hderiv (s : ℝ) :
      HasDerivAt f (1 / 2 * (Real.exp (s / 2) + Real.exp (-s / 2)) - 1) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2)) (Real.exp (s / 2) * (1 / 2)) s := by
      simpa using ((hasDerivAt_id s).div_const 2).exp
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r / 2)) (Real.exp (-s / 2) * (-1 / 2)) s := by
      simpa using (((hasDerivAt_id s).neg).div_const 2).exp
    exact ((h1.sub h2).sub (hasDerivAt_id s)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s _ ↦ ?_
    · exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
        (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).sub continuous_id
        |>.continuousOn
    · rw [(hderiv s).deriv]
      have hsq : 0 ≤ 1 / 2 * (Real.exp (s / 4) - Real.exp (-s / 4)) ^ 2 := by positivity
      have h1 : Real.exp (s / 2) = Real.exp (s / 4) ^ 2 := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      have h2 : Real.exp (-s / 2) = Real.exp (-s / 4) ^ 2 := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      have h3 : Real.exp (s / 4) * Real.exp (-s / 4) = 1 := by
        rw [← Real.exp_add, show s / 4 + -s / 4 = 0 by ring, Real.exp_zero]
      have heq : 1 / 2 * (Real.exp (s / 2) + Real.exp (-s / 2)) - 1 =
          1 / 2 * (Real.exp (s / 4) - Real.exp (-s / 4)) ^ 2 := by
        rw [h1, h2]; linear_combination h3
      linarith
  have h0 : f 0 = 0 := by simp [f, sinhDouble]
  have := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  rw [h0] at this; exact sub_nonneg.mp this

private theorem norm_cexp_sub_one_le (x : ℂ) :
    ‖Complex.exp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * x)) (x * Complex.exp ((s : ℂ) * x)) s :=
    fun s _ ↦ by simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const x).cexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖x‖ * Real.exp ‖x‖)
    fun s hs ↦ ?_).trans (by norm_num)
  rw [uIoc_of_le zero_le_one] at hs
  rw [norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg x)
  calc s * x.re ≤ s * ‖x‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm x) hs.1.le
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg x)
    _ = ‖x‖ := one_mul _

private theorem norm_cexp_sub_one_sub_le (x : ℂ) :
    ‖Complex.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * x) - 1 - (r : ℂ) * x)
        (x * (Complex.exp ((s : ℂ) * x) - 1)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * x) x s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const x
    exact ((h1.cexp.sub_const 1).sub h1).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    sub_self, sub_zero] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖x‖ ^ 2 * Real.exp ‖x‖)
    fun s hs ↦ ?_).trans (by norm_num)
  rw [uIoc_of_le zero_le_one] at hs
  have hsx : ‖(s : ℂ) * x‖ ≤ ‖x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    exact mul_le_of_le_one_left (norm_nonneg x) hs.2
  rw [norm_mul]
  calc ‖x‖ * ‖Complex.exp ((s : ℂ) * x) - 1‖
      ≤ ‖x‖ * (‖(s : ℂ) * x‖ * Real.exp ‖(s : ℂ) * x‖) :=
        mul_le_mul_of_nonneg_left (norm_cexp_sub_one_le ((s : ℂ) * x)) (norm_nonneg x)
    _ ≤ ‖x‖ * (‖x‖ * Real.exp ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsx (Real.exp_le_exp.mpr hsx) (Real.exp_nonneg _) (norm_nonneg x))
          (norm_nonneg x)
    _ = ‖x‖ ^ 2 * Real.exp ‖x‖ := by ring

private theorem norm_cexp_sub_quadratic_le (x : ℂ) :
    ‖Complex.exp x - 1 - x - x ^ 2 / 2‖ ≤ ‖x‖ ^ 3 * Real.exp ‖x‖ := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * x) - 1 - (r : ℂ) * x - ((r : ℂ) * x) ^ 2 / 2)
        (x * (Complex.exp ((s : ℂ) * x) - 1 - (s : ℂ) * x)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * x) x s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const x
    exact (((h1.cexp.sub_const 1).sub h1).sub ((h1.pow 2).div_const 2)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖x‖ ^ 3 * Real.exp ‖x‖)
    fun s hs ↦ ?_).trans (by norm_num)
  rw [uIoc_of_le zero_le_one] at hs
  have hsx : ‖(s : ℂ) * x‖ ≤ ‖x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    exact mul_le_of_le_one_left (norm_nonneg x) hs.2
  rw [norm_mul]
  calc ‖x‖ * ‖Complex.exp ((s : ℂ) * x) - 1 - (s : ℂ) * x‖
      ≤ ‖x‖ * (‖(s : ℂ) * x‖ ^ 2 * Real.exp ‖(s : ℂ) * x‖) :=
        mul_le_mul_of_nonneg_left (norm_cexp_sub_one_sub_le ((s : ℂ) * x)) (norm_nonneg x)
    _ ≤ ‖x‖ * (‖x‖ ^ 2 * Real.exp ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsx 2)
          (Real.exp_le_exp.mpr hsx) (Real.exp_nonneg _) (sq_nonneg _)) (norm_nonneg x)
    _ = ‖x‖ ^ 3 * Real.exp ‖x‖ := by ring

private theorem sinhDouble_sub_le {M u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    sinhDouble u - u ≤ Real.exp (M / 2) / 4 * u ^ 3 := by
  have hbound (y : ℝ) (hy : |y| = u / 2) :
      |Real.exp y - 1 - y - y ^ 2 / 2| ≤ (u / 2) ^ 3 * Real.exp (M / 2) := by
    have h := norm_cexp_sub_quadratic_le (y : ℂ)
    have hcast : Complex.exp (y : ℂ) - 1 - (y : ℂ) - (y : ℂ) ^ 2 / 2 =
        ((Real.exp y - 1 - y - y ^ 2 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, hy] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  have h1 := hbound (u / 2) (abs_of_nonneg (by linarith))
  have h2 := hbound (-u / 2) (by rw [abs_of_nonpos (by linarith)]; ring)
  have hdiff : sinhDouble u - u = (Real.exp (u / 2) - 1 - u / 2 - (u / 2) ^ 2 / 2) -
      (Real.exp (-u / 2) - 1 - (-u / 2) - (-u / 2) ^ 2 / 2) := by dsimp only [sinhDouble]; ring
  rw [hdiff]
  have halg : 2 * ((u / 2) ^ 3 * Real.exp (M / 2)) = Real.exp (M / 2) / 4 * u ^ 3 := by ring
  linarith [abs_le.mp h1, abs_le.mp h2]

private theorem one_sub_exp_mul_one_sub_exp_eq_complex {b t : ℝ} :
    (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))) =
      Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) *
        ((sinhDouble (b * t) * sinhDouble (b⁻¹ * t) : ℝ) : ℂ) := by
  have h1 (u : ℝ) : 1 - Real.exp (-u) = Real.exp (-(u / 2)) * sinhDouble u := by
    dsimp only [sinhDouble]
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      show -(u / 2) + -u / 2 = -u by ring]
  have hr : (1 - Real.exp (-b * t)) * (1 - Real.exp (-b⁻¹ * t)) =
      Real.exp (-(Real.doubleGammaQ b / 2) * t) * (sinhDouble (b * t) * sinhDouble (b⁻¹ * t)) := by
    rw [show -b * t = -(b * t) by ring, show -b⁻¹ * t = -(b⁻¹ * t) by ring, h1, h1,
      Real.doubleGammaQ_def]
    have heq : Real.exp (-(b * t / 2)) * Real.exp (-(b⁻¹ * t / 2)) =
        Real.exp (-((b + b⁻¹) / 2) * t) := by rw [← Real.exp_add]; congr 1; ring
    calc _ = (Real.exp (-(b * t / 2)) * Real.exp (-(b⁻¹ * t / 2))) *
          (sinhDouble (b * t) * sinhDouble (b⁻¹ * t)) := by ring
      _ = _ := by rw [heq]
  have h := congrArg ((↑) : ℝ → ℂ) hr
  push_cast at h
  simpa only [doubleGammaQ, Complex.ofReal_mul] using h

private theorem sinhDouble_prod_bounds {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      t ^ 2 ≤ sinhDouble (b * t) * sinhDouble (b⁻¹ * t) ∧
        1 - t ^ 2 / (sinhDouble (b * t) * sinhDouble (b⁻¹ * t)) ≤ K * t ^ 2 := by
  let C₁ : ℝ := Real.exp (b / 2) / 4 * b ^ 3
  let C₂ : ℝ := Real.exp (b⁻¹ / 2) / 4 * b⁻¹ ^ 3
  let K : ℝ := C₁ * (b⁻¹ + C₂) + b * C₂
  refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  have ht0 := ht.1; have ht1 := ht.2
  have hbt := le_sinhDouble (mul_nonneg hb.le ht0.le)
  have hbit := le_sinhDouble (mul_nonneg (inv_pos.mpr hb).le ht0.le)
  have hsq : t ^ 2 ≤ sinhDouble (b * t) * sinhDouble (b⁻¹ * t) := by
    calc t ^ 2 = (b * t) * (b⁻¹ * t) := by
          rw [mul_mul_mul_comm, mul_inv_cancel₀ hb.ne', one_mul, sq]
      _ ≤ sinhDouble (b * t) * sinhDouble (b⁻¹ * t) :=
          mul_le_mul hbt hbit (mul_nonneg (inv_pos.mpr hb).le ht0.le)
            ((mul_nonneg hb.le ht0.le).trans hbt)
  refine ⟨hsq, ?_⟩
  have hS_pos : 0 < sinhDouble (b * t) * sinhDouble (b⁻¹ * t) :=
    lt_of_lt_of_le (sq_pos_of_pos ht0) hsq
  have hd1 : sinhDouble (b * t) - b * t ≤ C₁ * t ^ 3 := by
    have h := sinhDouble_sub_le (mul_nonneg hb.le ht0.le) (mul_le_of_le_one_right hb.le ht1)
    dsimp only [C₁]; linarith [show Real.exp (b / 2) / 4 * (b * t) ^ 3 =
      Real.exp (b / 2) / 4 * b ^ 3 * t ^ 3 by ring]
  have hd2 : sinhDouble (b⁻¹ * t) - b⁻¹ * t ≤ C₂ * t ^ 3 := by
    have h := sinhDouble_sub_le (mul_nonneg (inv_pos.mpr hb).le ht0.le)
      (mul_le_of_le_one_right (inv_pos.mpr hb).le ht1)
    dsimp only [C₂]; linarith [show Real.exp (b⁻¹ / 2) / 4 * (b⁻¹ * t) ^ 3 =
      Real.exp (b⁻¹ / 2) / 4 * b⁻¹ ^ 3 * t ^ 3 by ring]
  have hle_bit : sinhDouble (b⁻¹ * t) ≤ (b⁻¹ + C₂) * t := by
    have ht3 : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
    linarith [mul_le_mul_of_nonneg_left ht3 (show 0 ≤ C₂ by positivity)]
  have hgap : sinhDouble (b * t) * sinhDouble (b⁻¹ * t) - t ^ 2 ≤ K * t ^ 4 := by
    have hid : sinhDouble (b * t) * sinhDouble (b⁻¹ * t) - t ^ 2 =
        (sinhDouble (b * t) - b * t) * sinhDouble (b⁻¹ * t) +
          (b * t) * (sinhDouble (b⁻¹ * t) - b⁻¹ * t) := by
      have : t ^ 2 = (b * t) * (b⁻¹ * t) := by
        rw [mul_mul_mul_comm, mul_inv_cancel₀ hb.ne', one_mul, sq]
      rw [this]; ring
    rw [hid]
    have h1 := mul_le_mul hd1 hle_bit ((mul_nonneg (inv_pos.mpr hb).le ht0.le).trans hbit)
      (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ b * t)
    dsimp only [K]; linarith [show (C₁ * t ^ 3) * ((b⁻¹ + C₂) * t) = C₁ * (b⁻¹ + C₂) * t ^ 4 by
      ring, show (b * t) * (C₂ * t ^ 3) = b * C₂ * t ^ 4 by ring]
  rw [one_sub_div hS_pos.ne', div_le_iff₀ hS_pos]
  calc sinhDouble (b * t) * sinhDouble (b⁻¹ * t) - t ^ 2 ≤ K * t ^ 4 := hgap
    _ = K * t ^ 2 * t ^ 2 := by ring
    _ ≤ K * t ^ 2 * (sinhDouble (b * t) * sinhDouble (b⁻¹ * t)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

private theorem norm_one_sub_exp_neg_ofReal_le {t : ℝ} (ht : 0 ≤ t) :
    ‖1 - Complex.exp (-(t : ℂ))‖ ≤ t := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  linarith [Real.add_one_le_exp (-t)]

private theorem den_norm_ge_on_Ioi {b : ℝ} (hb : 0 < b) :
    let den0 := (1 - Real.exp (-b)) * (1 - Real.exp (-b⁻¹))
    0 < den0 ∧ ∀ t : ℝ, 1 < t →
      den0 ≤ ‖(1 - Complex.exp (-(b : ℂ) * (t : ℂ))) *
        (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))‖ := by
  intro den0
  have hdb : 0 < 1 - Real.exp (-b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  have hdbi : 0 < 1 - Real.exp (-b⁻¹) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hb)))
  refine ⟨mul_pos hdb hdbi, fun t ht ↦ ?_⟩
  have h1 : 1 - Real.exp (-b) ≤ 1 - Real.exp (-b * t) := by
    linarith [Real.exp_le_exp.mpr (show -b * t ≤ -b by nlinarith)]
  have h2 : 1 - Real.exp (-b⁻¹) ≤ 1 - Real.exp (-b⁻¹ * t) := by
    have hmul : -b⁻¹ * t ≤ -b⁻¹ * 1 :=
      mul_le_mul_of_nonpos_left ht.le (neg_nonpos.mpr (inv_pos.mpr hb).le)
    linarith [Real.exp_le_exp.mpr (by linarith : -b⁻¹ * t ≤ -b⁻¹)]
  have hge := mul_le_mul h1 h2 hdbi.le (hdb.le.trans h1)
  have hcast : (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) *
      (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))) =
      (((1 - Real.exp (-b * t)) * (1 - Real.exp (-b⁻¹ * t)) : ℝ) : ℂ) := by
    push_cast; ring_nf
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg ((mul_pos hdb hdbi).le.trans hge)]
  exact hge

private theorem norm_doubleGammaIntegrand_le_on_Ioc {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : ℂ}, ‖z - doubleGammaQ b / 2‖ ≤ R →
      ∀ t ∈ Ioc (0 : ℝ) 1, ‖doubleGammaIntegrand b z t‖ ≤ C := by
  obtain ⟨K, hK0, hK⟩ := sinhDouble_prod_bounds hb
  let C : ℝ := R ^ 3 * Real.exp R + R ^ 2 / 2 * (K + 1) + R * K
  refine ⟨C, by positivity, fun {z} hz t ht ↦ ?_⟩
  have ht0 := ht.1; have ht1 := ht.2
  have hS_ge := (hK t ht).1; have hS_gap := (hK t ht).2
  have hS_pos : 0 < sinhDouble (b * t) * sinhDouble (b⁻¹ * t) :=
    lt_of_lt_of_le (sq_pos_of_pos ht0) hS_ge
  have hratio_nn : 0 ≤ 1 - t ^ 2 / (sinhDouble (b * t) * sinhDouble (b⁻¹ * t)) :=
    sub_nonneg.mpr ((div_le_one hS_pos).mpr hS_ge)
  set w : ℂ := z - doubleGammaQ b / 2
  set S : ℝ := sinhDouble (b * t) * sinhDouble (b⁻¹ * t)
  have hSC : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hQne : Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hsplit : doubleGammaIntegrand b z t =
      (t : ℂ)⁻¹ * ((Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ) - (-w * (t : ℂ)) ^ 2 / 2) /
          (S : ℂ) +
        w ^ 2 / 2 * (((t : ℂ) ^ 2 / (S : ℂ) - 1) + (1 - Complex.exp (-(t : ℂ)))) +
        (w / (t : ℂ)) * (1 - (t : ℂ) ^ 2 / (S : ℂ))) := by
    have hexp : Complex.exp (-z * (t : ℂ)) - Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) =
        Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) * (Complex.exp (-w * (t : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add,
        show -(doubleGammaQ b / 2) * (t : ℂ) + -w * (t : ℂ) = -z * (t : ℂ) by dsimp only [w]; ring]
    rw [doubleGammaIntegrand_def, one_sub_exp_mul_one_sub_exp_eq_complex, hexp,
      show doubleGammaQ b / 2 - z = -w by dsimp only [w]; ring]
    change (t : ℂ)⁻¹ * (_ / (_ * (S : ℂ)) - _ + _) = _
    field_simp [htC, hSC, hQne]; dsimp only [w]; ring
  have hw_t : ‖-w * (t : ℂ)‖ ≤ R := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht1).trans hz
  have hexp3 : ‖Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ) - (-w * (t : ℂ)) ^ 2 / 2‖ ≤
      R ^ 3 * Real.exp R * t ^ 3 := by
    have h := norm_cexp_sub_quadratic_le (-w * (t : ℂ))
    rw [show Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ) - (-w * (t : ℂ)) ^ 2 / 2 =
        Complex.exp (-w * (t : ℂ)) - 1 - (-w * (t : ℂ)) - (-w * (t : ℂ)) ^ 2 / 2 by ring]
    have hnorm : ‖-w * (t : ℂ)‖ ^ 3 = ‖w‖ ^ 3 * t ^ 3 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le, mul_pow]
    calc _ ≤ ‖-w * (t : ℂ)‖ ^ 3 * Real.exp ‖-w * (t : ℂ)‖ := h
      _ ≤ (R ^ 3 * t ^ 3) * Real.exp R := by
          rw [hnorm]; exact mul_le_mul (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hz 3) (by positivity))
            (Real.exp_le_exp.mpr hw_t) (Real.exp_nonneg _) (by positivity)
      _ = R ^ 3 * Real.exp R * t ^ 3 := by ring
  have hgap2 : ‖1 - (t : ℂ) ^ 2 / (S : ℂ)‖ ≤ K * t ^ 2 := by
    rw [show 1 - (t : ℂ) ^ 2 / (S : ℂ) = ((1 - t ^ 2 / S : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hratio_nn]
    exact hS_gap
  have hgap1 : ‖(t : ℂ) ^ 2 / (S : ℂ) - 1‖ ≤ K * t := by
    rw [norm_sub_rev]
    exact hgap2.trans (mul_le_mul_of_nonneg_left (by nlinarith) hK0)
  have ht1' : ‖(Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ) - (-w * (t : ℂ)) ^ 2 / 2) /
      (S : ℂ)‖ ≤ R ^ 3 * Real.exp R * t := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
    calc _ ≤ (R ^ 3 * Real.exp R * t ^ 3) / S := div_le_div_of_nonneg_right hexp3 hS_pos.le
      _ ≤ (R ^ 3 * Real.exp R * t ^ 3) / t ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht0) hS_ge
      _ = R ^ 3 * Real.exp R * t := by field_simp [ht0.ne']
  have ht2' : ‖w ^ 2 / 2 * (((t : ℂ) ^ 2 / (S : ℂ) - 1) + (1 - Complex.exp (-(t : ℂ))))‖ ≤
      R ^ 2 / 2 * (K + 1) * t := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_ofNat]
    have hsum := (norm_add_le _ _).trans (add_le_add hgap1 (norm_one_sub_exp_neg_ofReal_le ht0.le))
    calc ‖w‖ ^ 2 / 2 * ‖_‖ ≤ (R ^ 2 / 2) * ((K + 1) * t) :=
          mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) two_pos.le)
            (by linarith) (norm_nonneg _) (by positivity)
      _ = R ^ 2 / 2 * (K + 1) * t := by ring
  have ht3' : ‖(w / (t : ℂ)) * (1 - (t : ℂ) ^ 2 / (S : ℂ))‖ ≤ R * K * t := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    calc ‖w‖ / t * ‖_‖ ≤ (R / t) * (K * t ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right hz ht0.le) hgap2 (norm_nonneg _) (by positivity)
      _ = R * K * t := by field_simp [ht0.ne']
  rw [hsplit, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hsum :
      ‖(Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ) - (-w * (t : ℂ)) ^ 2 / 2) / (S : ℂ) +
        w ^ 2 / 2 * (((t : ℂ) ^ 2 / (S : ℂ) - 1) + (1 - Complex.exp (-(t : ℂ)))) +
        (w / (t : ℂ)) * (1 - (t : ℂ) ^ 2 / (S : ℂ))‖ ≤ C * t := by
    have htri := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1' ht2')) ht3')
    dsimp only [C]; linarith
  calc t⁻¹ * ‖_‖ ≤ t⁻¹ * (C * t) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr ht0.le)
    _ = C := by field_simp [ht0.ne']

private theorem norm_doubleGammaIntegrand_le_on_Ioi {b a R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ ∀ {z : ℂ}, a ≤ z.re → ‖z - doubleGammaQ b / 2‖ ≤ R →
      ∀ t ∈ Ioi (1 : ℝ), ‖doubleGammaIntegrand b z t‖ ≤
        D₁ * (Real.exp (-a * t) + Real.exp (-t)) + D₂ * t ^ (-2 : ℝ) := by
  obtain ⟨hden0, hden_norm⟩ := den_norm_ge_on_Ioi hb
  let den0 : ℝ := (1 - Real.exp (-b)) * (1 - Real.exp (-b⁻¹))
  let D₁ : ℝ := 2 / den0 + R ^ 2 / 2
  refine ⟨D₁, R, by positivity, hR, fun {z} hza hzR t (ht : 1 < t) ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hnum_norm : ‖Complex.exp (-z * (t : ℂ)) -
      Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))‖ ≤ 2 * Real.exp (-(min a 1) * t) := by
    have he1 : ‖Complex.exp (-z * (t : ℂ))‖ ≤ Real.exp (-(min a 1) * t) := by
      rw [Complex.norm_exp, mul_re, neg_re, ofReal_re, neg_im, ofReal_im, mul_zero, sub_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [min_le_left a 1])
    have he2 : ‖Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))‖ ≤ Real.exp (-(min a 1) * t) := by
      have hQ1 : 1 ≤ Real.doubleGammaQ b / 2 := by linarith [Real.two_le_doubleGammaQ hb]
      rw [Complex.norm_exp, mul_re, neg_re, doubleGammaQ, div_ofNat_re, Complex.ofReal_re,
        ofReal_re, neg_im, div_ofNat_im, Complex.ofReal_im, ofReal_im, mul_zero, sub_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [min_le_right a 1])
    exact (norm_sub_le _ _).trans (by linarith)
  have hexp_min : Real.exp (-(min a 1) * t) ≤ Real.exp (-a * t) + Real.exp (-t) := by
    rcases le_total a 1 with ha1 | ha1
    · rw [min_eq_left ha1]; linarith [Real.exp_pos (-t)]
    · rw [min_eq_right ha1, neg_one_mul]; linarith [Real.exp_pos (-a * t)]
  rw [doubleGammaIntegrand_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have h1 : ‖(Complex.exp (-z * (t : ℂ)) - Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))) /
      ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))))‖ ≤
      2 / den0 * (Real.exp (-a * t) + Real.exp (-t)) := by
    rw [norm_div]
    calc _ ≤ (2 * Real.exp (-(min a 1) * t)) / den0 :=
          div_le_div₀ (by positivity) hnum_norm hden0 (hden_norm t ht)
      _ = 2 / den0 * Real.exp (-(min a 1) * t) := by ring
      _ ≤ 2 / den0 * (Real.exp (-a * t) + Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left hexp_min (by positivity)
  have h2 : ‖(doubleGammaQ b / 2 - z) ^ 2 / 2 * Complex.exp (-(t : ℂ))‖ ≤
      R ^ 2 / 2 * (Real.exp (-a * t) + Real.exp (-t)) := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_ofNat, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_sub_rev]
    calc _ ≤ R ^ 2 / 2 * Real.exp (-t) := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzR 2) two_pos.le)
          (Real.exp_pos _).le
      _ ≤ R ^ 2 / 2 * (Real.exp (-a * t) + Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-a * t)]) (by positivity)
  have h3 : ‖(z - doubleGammaQ b / 2) / (t : ℂ)‖ ≤ R / t := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact div_le_div_of_nonneg_right hzR ht0.le
  have hsum :
      ‖(Complex.exp (-z * (t : ℂ)) - Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))) /
          ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) *
            (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) -
        (doubleGammaQ b / 2 - z) ^ 2 / 2 * Complex.exp (-(t : ℂ)) +
        (z - doubleGammaQ b / 2) / (t : ℂ)‖ ≤
      D₁ * (Real.exp (-a * t) + Real.exp (-t)) + R / t := by
    have htri := (norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
    dsimp only [D₁]; linarith
  have htp : t⁻¹ * (R / t) = R * t ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]; ring
  have hmul1 := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht.le)
    (show 0 ≤ D₁ * (Real.exp (-a * t) + Real.exp (-t)) by positivity)
  calc t⁻¹ * ‖_‖ ≤ t⁻¹ * (D₁ * (Real.exp (-a * t) + Real.exp (-t)) + R / t) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr ht0.le)
    _ = t⁻¹ * (D₁ * (Real.exp (-a * t) + Real.exp (-t))) + R * t ^ (-2 : ℝ) := by rw [mul_add, htp]
    _ ≤ D₁ * (Real.exp (-a * t) + Real.exp (-t)) + R * t ^ (-2 : ℝ) := by linarith

private theorem integrableOn_doubleGamma_majorant {a D₁ D₂ C : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun t : ℝ ↦ if t ≤ 1 then C else D₁ * (Real.exp (-a * t) + Real.exp (-t)) +
        D₂ * t ^ (-2 : ℝ))
      (Ioi 0) := by
  have hIoc : IntegrableOn (fun _ : ℝ ↦ C) (Ioc 0 1) := by simp [Real.volume_Ioc]
  have hIoi : IntegrableOn (fun t : ℝ ↦ D₁ * (Real.exp (-a * t) + Real.exp (-t)) +
      D₂ * t ^ (-2 : ℝ)) (Ioi 1) := by
    have he1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi 1) := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1
    have he2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) := by
      simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
    exact ((he1.add he2).const_mul D₁).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul D₂)
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  exact ⟨hIoc.congr_fun (fun t ht ↦ by simp [ht.2]) measurableSet_Ioc,
    hIoi.congr_fun (fun t ht ↦ by simp [not_le.mpr ht]) measurableSet_Ioi⟩

/-- Integrability of `Complex.doubleGammaIntegrand b z` on `(0, ∞)` for `0 < b` and
`0 < z.re`. -/
theorem integrableOn_doubleGammaIntegrand {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (doubleGammaIntegrand b z) (Ioi 0) := by
  obtain ⟨C, _, hC⟩ :=
    norm_doubleGammaIntegrand_le_on_Ioc hb (norm_nonneg (z - doubleGammaQ b / 2))
  obtain ⟨D₁, D₂, _, _, hD⟩ := norm_doubleGammaIntegrand_le_on_Ioi hb
    (norm_nonneg (z - doubleGammaQ b / 2))
  have hmeas : Measurable (doubleGammaIntegrand b z) := by
    rw [show doubleGammaIntegrand b z = fun t : ℝ ↦ (t : ℂ)⁻¹ *
        ((Complex.exp (-z * (t : ℂ)) - Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))) /
            ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) -
          (doubleGammaQ b / 2 - z) ^ 2 / 2 * Complex.exp (-(t : ℂ)) +
          (z - doubleGammaQ b / 2) / (t : ℂ)) from funext (doubleGammaIntegrand_def b z)]
    fun_prop
  refine (integrableOn_doubleGamma_majorant (C := C) (D₁ := D₁) (D₂ := D₂) hz).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  by_cases ht1 : t ≤ 1
  · simp only [ht1, ↓reduceIte]; exact hC le_rfl t ⟨ht, ht1⟩
  · simp only [ht1, ↓reduceIte]; exact hD le_rfl le_rfl t (not_le.mp ht1)

end Complex

namespace Real

/-- Integrability of `Real.doubleGammaIntegrand b x` on `(0, ∞)` for `0 < b` and `0 < x`. -/
theorem integrableOn_doubleGammaIntegrand {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    IntegrableOn (doubleGammaIntegrand b x) (Ioi 0) := by
  have hz : 0 < (x : ℂ).re := by simpa using hx
  have hre : IntegrableOn (fun t ↦ (Complex.doubleGammaIntegrand b (x : ℂ) t).re) (Ioi 0) :=
    Complex.reCLM.integrable_comp (Complex.integrableOn_doubleGammaIntegrand hb hz)
  exact hre.congr_fun (fun t _ ↦ by simp [Complex.doubleGammaIntegrand_ofReal]) measurableSet_Ioi

/-- Real Zamolodchikov logarithm `log Γ_b(x)` on `(0, ∞)` (totalized to `0` outside
`0 < b ∧ 0 < x`). -/
noncomputable def doubleGammaLog (b x : ℝ) : ℝ :=
  if 0 < b ∧ 0 < x then ∫ t in Ioi (0 : ℝ), doubleGammaIntegrand b x t else 0

/-- Definitional unfolding of `Real.doubleGammaLog`. -/
theorem doubleGammaLog_def (b x : ℝ) :
    doubleGammaLog b x =
      if 0 < b ∧ 0 < x then ∫ t in Ioi (0 : ℝ), doubleGammaIntegrand b x t else 0 := by
  rfl

@[simp, grind =]
theorem doubleGammaLog_inv (b x : ℝ) : doubleGammaLog b⁻¹ x = doubleGammaLog b x := by
  simp only [doubleGammaLog_def, inv_pos]
  split_ifs
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ Complex.ofReal_injective ?_
    simpa [Complex.doubleGammaIntegrand_ofReal] using Complex.doubleGammaIntegrand_inv b (x : ℂ) t
  · rfl

@[simp, grind =]
theorem doubleGammaLog_half_Q (b : ℝ) : doubleGammaLog b (doubleGammaQ b / 2) = 0 := by
  rw [doubleGammaLog_def]; split_ifs <;> simp [doubleGammaIntegrand_def]

end Real

namespace Complex

/-- Complex Zamolodchikov logarithm `log Γ_b(z)` on `0 < z.re` (totalized to `0` outside
`0 < b ∧ 0 < z.re`). -/
noncomputable def doubleGammaLog (b : ℝ) (z : ℂ) : ℂ :=
  if 0 < b ∧ 0 < z.re then ∫ t in Ioi (0 : ℝ), doubleGammaIntegrand b z t else 0

/-- Definitional unfolding of `Complex.doubleGammaLog`. -/
theorem doubleGammaLog_def (b : ℝ) (z : ℂ) :
    doubleGammaLog b z =
      if 0 < b ∧ 0 < z.re then ∫ t in Ioi (0 : ℝ), doubleGammaIntegrand b z t else 0 := by
  rfl

@[simp, grind =]
theorem doubleGammaLog_inv (b : ℝ) (z : ℂ) : doubleGammaLog b⁻¹ z = doubleGammaLog b z := by
  simp only [doubleGammaLog_def, inv_pos]
  split_ifs
  · exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ doubleGammaIntegrand_inv b z t
  · rfl

@[simp, grind =]
theorem doubleGammaLog_half_Q (b : ℝ) :
    doubleGammaLog b (doubleGammaQ b / 2) = 0 := by
  rw [doubleGammaLog_def]
  split_ifs
  · simp
  · rfl

/-- Coercion compatibility between `Real.doubleGammaLog` and `Complex.doubleGammaLog`. -/
theorem doubleGammaLog_ofReal (b x : ℝ) :
    doubleGammaLog b (x : ℂ) = (Real.doubleGammaLog b x : ℂ) := by
  simp only [doubleGammaLog_def, Real.doubleGammaLog_def, Complex.ofReal_re]
  split_ifs with h
  · rw [show (fun t ↦ doubleGammaIntegrand b (x : ℂ) t) =
      fun t ↦ (Real.doubleGammaIntegrand b x t : ℂ) from funext (doubleGammaIntegrand_ofReal b x)]
    exact integral_ofReal
  · simp

private noncomputable def doubleGammaIntegrandDeriv (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  -Complex.exp (-z * (t : ℂ)) /
      ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) +
    (doubleGammaQ b / 2 - z) / (t : ℂ) * Complex.exp (-(t : ℂ)) + 1 / (t : ℂ) ^ 2

private theorem hasDerivAt_doubleGammaIntegrand {b : ℝ} (hb : 0 < b) (z : ℂ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun w : ℂ ↦ doubleGammaIntegrand b w t) (doubleGammaIntegrandDeriv b z t) z := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hden_re (c : ℝ) (hc : 0 < c) : 1 - Complex.exp (-(c : ℂ) * (t : ℂ)) ≠ 0 := by
    rw [show 1 - Complex.exp (-(c : ℂ) * (t : ℂ)) = ((1 - Real.exp (-c * t) : ℝ) : ℂ) by
      push_cast; ring_nf]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  have hden : (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) *
      (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))) ≠ 0 :=
    mul_ne_zero (hden_re b hb) (by simpa [Complex.ofReal_inv] using hden_re b⁻¹ (inv_pos.mpr hb))
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (t : ℂ)))
      (-(t : ℂ) * Complex.exp (-z * (t : ℂ))) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp
  have h2 : HasDerivAt (fun w : ℂ ↦ (doubleGammaQ b / 2 - w) ^ 2 / 2 * Complex.exp (-(t : ℂ)))
      (-(doubleGammaQ b / 2 - z) * Complex.exp (-(t : ℂ))) z :=
    ((((hasDerivAt_id z).const_sub (doubleGammaQ b / 2)).pow 2).div_const 2).mul_const
      (Complex.exp (-(t : ℂ))) |>.congr_deriv (by simp only [id_eq]; ring)
  have h3 : HasDerivAt (fun w : ℂ ↦ (w - doubleGammaQ b / 2) / (t : ℂ)) ((t : ℂ)⁻¹) z := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_id z).sub_const (doubleGammaQ b / 2)).div_const (t : ℂ)
  let c₀ := Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ))
  let d₀ := (1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))
  have hcomb := ((((h1.sub_const c₀).div_const d₀).sub h2).add h3).const_mul ((t : ℂ)⁻¹)
  rw [show (fun w : ℂ ↦ doubleGammaIntegrand b w t) = _ from
    funext (fun w ↦ doubleGammaIntegrand_def b w t)]
  refine hcomb.congr_deriv ?_
  dsimp only [doubleGammaIntegrandDeriv, d₀]; field_simp [htC, hden]; ring

private theorem norm_doubleGammaIntegrandDeriv_le_on_Ioc {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : ℂ}, ‖z - doubleGammaQ b / 2‖ ≤ R →
      ∀ t ∈ Ioc (0 : ℝ) 1, ‖doubleGammaIntegrandDeriv b z t‖ ≤ C := by
  obtain ⟨K, hK0, hK⟩ := sinhDouble_prod_bounds hb
  let C : ℝ := R ^ 2 * Real.exp R + K + R * (K + 1)
  refine ⟨C, by positivity, fun {z} hz t ht ↦ ?_⟩
  have ht0 := ht.1; have ht1 := ht.2
  have hS_ge := (hK t ht).1; have hS_gap := (hK t ht).2
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = sinhDouble (b * t) * sinhDouble (b⁻¹ * t) := ⟨_, rfl⟩
  rw [← hSdef] at hS_ge hS_gap
  have hS_pos : 0 < S := lt_of_lt_of_le (sq_pos_of_pos ht0) hS_ge
  have hratio_nn : 0 ≤ 1 - t ^ 2 / S := sub_nonneg.mpr ((div_le_one hS_pos).mpr hS_ge)
  set w : ℂ := z - doubleGammaQ b / 2
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hSC : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
  have hQne : Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hsplit : doubleGammaIntegrandDeriv b z t =
      -(Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ)) / (S : ℂ) +
        (1 / (t : ℂ) ^ 2) * (1 - (t : ℂ) ^ 2 / (S : ℂ)) +
        (w / (t : ℂ)) * (((t : ℂ) ^ 2 / (S : ℂ) - 1) + (1 - Complex.exp (-(t : ℂ)))) := by
    have hexp : Complex.exp (-z * (t : ℂ)) =
        Complex.exp (-(doubleGammaQ b / 2) * (t : ℂ)) * Complex.exp (-w * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [w]; ring
    rw [doubleGammaIntegrandDeriv, one_sub_exp_mul_one_sub_exp_eq_complex, ← hSdef, hexp,
      show doubleGammaQ b / 2 - z = -w by dsimp only [w]; ring]
    field_simp [htC, hSC, hQne]; dsimp only [w]; ring
  have hw_t : ‖-w * (t : ℂ)‖ ≤ R := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht1).trans hz
  have hexp2 : ‖Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ)‖ ≤ R ^ 2 * Real.exp R * t ^ 2 := by
    have h := norm_cexp_sub_one_sub_le (-w * (t : ℂ))
    rw [show Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ) =
        Complex.exp (-w * (t : ℂ)) - 1 - (-w * (t : ℂ)) by ring]
    have hnorm : ‖-w * (t : ℂ)‖ ^ 2 = ‖w‖ ^ 2 * t ^ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le, mul_pow]
    calc _ ≤ ‖-w * (t : ℂ)‖ ^ 2 * Real.exp ‖-w * (t : ℂ)‖ := h
      _ ≤ (R ^ 2 * t ^ 2) * Real.exp R := by
          rw [hnorm]; exact mul_le_mul (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by positivity))
            (Real.exp_le_exp.mpr hw_t) (Real.exp_nonneg _) (by positivity)
      _ = R ^ 2 * Real.exp R * t ^ 2 := by ring
  have hgap2 : ‖1 - (t : ℂ) ^ 2 / (S : ℂ)‖ ≤ K * t ^ 2 := by
    rw [show 1 - (t : ℂ) ^ 2 / (S : ℂ) = ((1 - t ^ 2 / S : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hratio_nn]
    exact hS_gap
  have hgap1 : ‖(t : ℂ) ^ 2 / (S : ℂ) - 1‖ ≤ K * t := by
    rw [norm_sub_rev]; exact hgap2.trans (mul_le_mul_of_nonneg_left (by nlinarith) hK0)
  have ht1' : ‖-(Complex.exp (-w * (t : ℂ)) - 1 + w * (t : ℂ)) / (S : ℂ)‖ ≤
      R ^ 2 * Real.exp R := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
    calc _ ≤ (R ^ 2 * Real.exp R * t ^ 2) / S := div_le_div_of_nonneg_right hexp2 hS_pos.le
      _ ≤ (R ^ 2 * Real.exp R * t ^ 2) / t ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht0) hS_ge
      _ = R ^ 2 * Real.exp R := by field_simp [ht0.ne']
  have ht2' : ‖(1 / (t : ℂ) ^ 2) * (1 - (t : ℂ) ^ 2 / (S : ℂ))‖ ≤ K := by
    rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    calc 1 / t ^ 2 * ‖_‖ ≤ (1 / t ^ 2) * (K * t ^ 2) :=
          mul_le_mul_of_nonneg_left hgap2 (by positivity)
      _ = K := by field_simp [ht0.ne']
  have ht3' : ‖(w / (t : ℂ)) * (((t : ℂ) ^ 2 / (S : ℂ) - 1) + (1 - Complex.exp (-(t : ℂ))))‖ ≤
      R * (K + 1) := by
    have hsum := (norm_add_le _ _).trans (add_le_add hgap1 (norm_one_sub_exp_neg_ofReal_le ht0.le))
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    calc ‖w‖ / t * ‖_‖ ≤ (R / t) * ((K + 1) * t) :=
          mul_le_mul (div_le_div_of_nonneg_right hz ht0.le) (by linarith)
            (norm_nonneg _) (by positivity)
      _ = R * (K + 1) := by field_simp [ht0.ne']
  rw [hsplit]; grw [norm_add_le, norm_add_le]; dsimp only [C]; linarith

private theorem norm_doubleGammaIntegrandDeriv_le_on_Ioi {b a R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ ∀ {z : ℂ}, a ≤ z.re → ‖z - doubleGammaQ b / 2‖ ≤ R →
      ∀ t ∈ Ioi (1 : ℝ), ‖doubleGammaIntegrandDeriv b z t‖ ≤
        D₁ * (Real.exp (-a * t) + Real.exp (-t)) + D₂ * t ^ (-2 : ℝ) := by
  obtain ⟨hden0, hden_norm⟩ := den_norm_ge_on_Ioi hb
  let den0 : ℝ := (1 - Real.exp (-b)) * (1 - Real.exp (-b⁻¹))
  let D₁ : ℝ := 1 / den0 + R
  refine ⟨D₁, 1, by positivity, zero_le_one, fun {z} hza hzR t (ht : 1 < t) ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans ht
  have h1 : ‖-Complex.exp (-z * (t : ℂ)) /
      ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ))))‖ ≤
      1 / den0 * (Real.exp (-a * t) + Real.exp (-t)) := by
    rw [norm_div, norm_neg, Complex.norm_exp, mul_re, neg_re, ofReal_re, neg_im, ofReal_im,
      mul_zero, sub_zero]
    have hnum : Real.exp (-z.re * t) ≤ Real.exp (-a * t) + Real.exp (-t) := by
      linarith [Real.exp_le_exp.mpr (show -z.re * t ≤ -a * t by nlinarith), Real.exp_pos (-t)]
    calc _ ≤ Real.exp (-z.re * t) / den0 :=
          div_le_div₀ (Real.exp_pos _).le le_rfl hden0 (hden_norm t ht)
      _ = 1 / den0 * Real.exp (-z.re * t) := by ring
      _ ≤ 1 / den0 * (Real.exp (-a * t) + Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
  have h2 : ‖(doubleGammaQ b / 2 - z) / (t : ℂ) * Complex.exp (-(t : ℂ))‖ ≤
      R * (Real.exp (-a * t) + Real.exp (-t)) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, norm_sub_rev,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ R * Real.exp (-t) := mul_le_mul_of_nonneg_right
          ((div_le_self (norm_nonneg _) ht.le).trans hzR) (Real.exp_pos _).le
      _ ≤ R * (Real.exp (-a * t) + Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-a * t)]) hR
  have h3 : ‖(1 : ℂ) / (t : ℂ) ^ 2‖ ≤ 1 * t ^ (-2 : ℝ) := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, one_mul,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast, one_div]
  rw [doubleGammaIntegrandDeriv]; grw [norm_add_le, norm_add_le]; dsimp only [D₁]; linarith

/-- Holomorphy of `Complex.doubleGammaLog b` on the open right half-plane `{z : ℂ | 0 < z.re}`
for `0 < b`. -/
theorem differentiableOn_doubleGammaLog {b : ℝ} (hb : 0 < b) :
    DifferentiableOn ℂ (doubleGammaLog b) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hzre : 0 < z.re := hz
  let r : ℝ := z.re / 2
  have hr : 0 < r := half_pos hzre
  let R : ℝ := ‖z - doubleGammaQ b / 2‖ + r
  obtain ⟨C, _, hC⟩ := norm_doubleGammaIntegrandDeriv_le_on_Ioc hb (by positivity : 0 ≤ R)
  obtain ⟨D₁, D₂, _, _, hD⟩ :=
    norm_doubleGammaIntegrandDeriv_le_on_Ioi hb (by positivity : 0 ≤ R)
  let bound : ℝ → ℝ := fun t ↦
    if t ≤ 1 then C else D₁ * (Real.exp (-r * t) + Real.exp (-t)) + D₂ * t ^ (-2 : ℝ)
  have hball_sub : Metric.ball z r ⊆ {w : ℂ | 0 < w.re} := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hdiff := (Complex.abs_re_le_norm (w - z)).trans_lt hw
    rw [sub_re, abs_lt] at hdiff; dsimp only [r] at hdiff; change 0 < w.re; linarith
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (doubleGammaIntegrand b w) (volume.restrict (Ioi 0)) := by
    filter_upwards with w
    have hmeas : Measurable (doubleGammaIntegrand b w) := by
      rw [show doubleGammaIntegrand b w = _ from funext (doubleGammaIntegrand_def b w)]; fun_prop
    exact hmeas.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (doubleGammaIntegrandDeriv b z)
      (volume.restrict (Ioi 0)) := by
    have hmeas : Measurable (doubleGammaIntegrandDeriv b z) := by
      rw [show doubleGammaIntegrandDeriv b z = fun t : ℝ ↦ -Complex.exp (-z * (t : ℂ)) /
          ((1 - Complex.exp (-(b : ℂ) * (t : ℂ))) * (1 - Complex.exp (-(b⁻¹ : ℂ) * (t : ℂ)))) +
          (doubleGammaQ b / 2 - z) / (t : ℂ) * Complex.exp (-(t : ℂ)) + 1 / (t : ℂ) ^ 2 from rfl]
      fun_prop
    exact hmeas.aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball z r,
      ‖doubleGammaIntegrandDeriv b w t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_re : r ≤ w.re := by
      have h := (Complex.abs_re_le_norm (w - z)).trans_lt hw
      rw [sub_re, abs_lt] at h; dsimp only [r] at h ⊢; linarith
    have hw_R : ‖w - doubleGammaQ b / 2‖ ≤ R := by
      calc ‖w - doubleGammaQ b / 2‖ = ‖(w - z) + (z - doubleGammaQ b / 2)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - doubleGammaQ b / 2‖ := norm_add_le _ _
        _ ≤ r + ‖z - doubleGammaQ b / 2‖ := by linarith
        _ = R := by dsimp only [R]; ring
    by_cases ht1 : t ≤ 1
    · simpa only [bound, ht1, ↓reduceIte] using hC hw_R t ⟨ht, ht1⟩
    · simpa only [bound, ht1, ↓reduceIte] using hD hw_re hw_R t (not_le.mp ht1)
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball z r,
      HasDerivAt (fun u : ℂ ↦ doubleGammaIntegrand b u t) (doubleGammaIntegrandDeriv b w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w _
    exact hasDerivAt_doubleGammaIntegrand hb w ht
  have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z hr) hF_meas (integrableOn_doubleGammaIntegrand hb hzre)
    hF'_meas h_bound (integrableOn_doubleGamma_majorant hr) h_diff
  have h_eq : (fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ), doubleGammaIntegrand b w t) =ᶠ[𝓝 z]
      doubleGammaLog b := by
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    have hwre : 0 < w.re := hball_sub hw
    simp only [doubleGammaLog_def, hb, hwre, and_self, ↓reduceIte]
  exact ((hint_deriv.2.congr_of_eventuallyEq h_eq.symm).differentiableAt).differentiableWithinAt

/-- Analyticity of `Complex.doubleGammaLog b` on `{z : ℂ | 0 < z.re}` for `0 < b`. -/
theorem analyticOnNhd_doubleGammaLog {b : ℝ} (hb : 0 < b) :
    AnalyticOnNhd ℂ (doubleGammaLog b) {z : ℂ | 0 < z.re} :=
  (differentiableOn_doubleGammaLog hb).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

end Complex
