module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Laplace Transforms of Damped Trigonometric Functions

This module establishes exact closed-form Laplace transforms on `(0, ∞)` for exponentially
damped trigonometric functions `r ↦ exp (-a * r) * r ^ m * sin (k * r)` and
`r ↦ exp (-a * r) * r ^ m * cos (k * r)` (`m = 0, 1, 2`, `0 < a`), their Abel / infrared-cutoff
limits as `a = L⁻¹ → 0⁺` (`L → +∞`), and the two-sided exponential-cosine Fourier integral
yielding the Lorentzian profile.

## Main declarations

- `Real.integral_Ioi_exp_neg_mul_sin` and `Real.integral_Ioi_exp_neg_mul_cos`
- `Real.integral_Ioi_exp_neg_mul_self_mul_sin` and `Real.integral_Ioi_exp_neg_mul_self_mul_cos`
- `Real.integral_Ioi_exp_neg_mul_sq_mul_sin` and `Real.integral_Ioi_exp_neg_mul_sq_mul_cos`
- `Real.tendsto_integral_Ioi_exp_neg_inv_mul_sin`,
  `Real.tendsto_integral_Ioi_exp_neg_inv_mul_self_mul_cos`, and
  `Real.tendsto_integral_Ioi_exp_neg_inv_mul_sq_mul_sin`
- `Real.integral_exp_neg_abs_mul_cos`

## References

* Gregory Eyink, Amir Jafari, *The Kraichnan Model and Non-Equilibrium Statistical Physics of
  Diffusive Mixing*, arXiv:2210.08671 (2022) (source licensed under CC BY 4.0).
-/

public section
open scoped Pointwise

open Filter MeasureTheory Set Topology

namespace Real

private noncomputable def dampedSinAntideriv0 (a k r : ℝ) : ℝ :=
  -(rexp (-a * r) * (a * sin (k * r) + k * cos (k * r))) / (a ^ 2 + k ^ 2)

private noncomputable def dampedCosAntideriv0 (a k r : ℝ) : ℝ :=
  rexp (-a * r) * (k * sin (k * r) - a * cos (k * r)) / (a ^ 2 + k ^ 2)

private noncomputable def dampedSinAntideriv1 (a k r : ℝ) : ℝ :=
  r * dampedSinAntideriv0 a k r +
    a / (a ^ 2 + k ^ 2) * dampedSinAntideriv0 a k r +
    k / (a ^ 2 + k ^ 2) * dampedCosAntideriv0 a k r

private noncomputable def dampedCosAntideriv1 (a k r : ℝ) : ℝ :=
  r * dampedCosAntideriv0 a k r +
    a / (a ^ 2 + k ^ 2) * dampedCosAntideriv0 a k r -
    k / (a ^ 2 + k ^ 2) * dampedSinAntideriv0 a k r

private noncomputable def dampedSinAntideriv2 (a k r : ℝ) : ℝ :=
  r ^ 2 * dampedSinAntideriv0 a k r +
    2 * a / (a ^ 2 + k ^ 2) * dampedSinAntideriv1 a k r +
    2 * k / (a ^ 2 + k ^ 2) * dampedCosAntideriv1 a k r

private noncomputable def dampedCosAntideriv2 (a k r : ℝ) : ℝ :=
  r ^ 2 * dampedCosAntideriv0 a k r +
    2 * a / (a ^ 2 + k ^ 2) * dampedCosAntideriv1 a k r -
    2 * k / (a ^ 2 + k ^ 2) * dampedSinAntideriv1 a k r

private lemma add_sq_ne_zero {a k : ℝ} (ha : 0 < a) : a ^ 2 + k ^ 2 ≠ 0 := by
  positivity

private lemma hasDerivAt_dampedSinAntideriv0 {a k : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (dampedSinAntideriv0 a k) (rexp (-a * r) * sin (k * r)) r := by
  have hden : a ^ 2 + k ^ 2 ≠ 0 := add_sq_ne_zero ha
  have hexp : HasDerivAt (fun x ↦ rexp (-a * x)) (-a * rexp (-a * r)) r :=
    (((hasDerivAt_id r).const_mul (-a)).exp).congr_deriv (by simp [id_eq]; ring)
  have hsin : HasDerivAt (fun x ↦ sin (k * x)) (cos (k * r) * k) r := by
    simpa using ((hasDerivAt_id r).const_mul k).sin
  have hcos : HasDerivAt (fun x ↦ cos (k * x)) (-sin (k * r) * k) r := by
    simpa using ((hasDerivAt_id r).const_mul k).cos
  have hlin : HasDerivAt (fun x ↦ a * sin (k * x) + k * cos (k * x))
      (a * (cos (k * r) * k) + k * (-sin (k * r) * k)) r :=
    (hsin.const_mul a).add (hcos.const_mul k)
  have hprod := (hexp.mul hlin).neg.div_const (a ^ 2 + k ^ 2)
  refine hprod.congr_deriv ?_
  field_simp [hden]
  ring

private lemma hasDerivAt_dampedCosAntideriv0 {a k : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (dampedCosAntideriv0 a k) (rexp (-a * r) * cos (k * r)) r := by
  have hden : a ^ 2 + k ^ 2 ≠ 0 := add_sq_ne_zero ha
  have hexp : HasDerivAt (fun x ↦ rexp (-a * x)) (-a * rexp (-a * r)) r :=
    (((hasDerivAt_id r).const_mul (-a)).exp).congr_deriv (by simp [id_eq]; ring)
  have hsin : HasDerivAt (fun x ↦ sin (k * x)) (cos (k * r) * k) r := by
    simpa using ((hasDerivAt_id r).const_mul k).sin
  have hcos : HasDerivAt (fun x ↦ cos (k * x)) (-sin (k * r) * k) r := by
    simpa using ((hasDerivAt_id r).const_mul k).cos
  have hlin : HasDerivAt (fun x ↦ k * sin (k * x) - a * cos (k * x))
      (k * (cos (k * r) * k) - a * (-sin (k * r) * k)) r :=
    (hsin.const_mul k).sub (hcos.const_mul a)
  have hprod := (hexp.mul hlin).div_const (a ^ 2 + k ^ 2)
  refine hprod.congr_deriv ?_
  field_simp [hden]
  ring

private lemma hasDerivAt_dampedSinAntideriv1 {a k : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (dampedSinAntideriv1 a k) (rexp (-a * r) * r * sin (k * r)) r := by
  unfold dampedSinAntideriv1
  have hden : a ^ 2 + k ^ 2 ≠ 0 := add_sq_ne_zero ha
  have h0 := hasDerivAt_dampedSinAntideriv0 (k := k) ha r
  have hg0 := hasDerivAt_dampedCosAntideriv0 (k := k) ha r
  have h1 := (((hasDerivAt_id r).mul h0).add (h0.const_mul (a / (a ^ 2 + k ^ 2)))).add
    (hg0.const_mul (k / (a ^ 2 + k ^ 2)))
  refine h1.congr_deriv ?_
  simp only [id_eq, one_mul, dampedSinAntideriv0]
  field_simp [hden]
  ring

private lemma hasDerivAt_dampedCosAntideriv1 {a k : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (dampedCosAntideriv1 a k) (rexp (-a * r) * r * cos (k * r)) r := by
  unfold dampedCosAntideriv1
  have hden : a ^ 2 + k ^ 2 ≠ 0 := add_sq_ne_zero ha
  have h0 := hasDerivAt_dampedSinAntideriv0 (k := k) ha r
  have hg0 := hasDerivAt_dampedCosAntideriv0 (k := k) ha r
  have h1 := (((hasDerivAt_id r).mul hg0).add (hg0.const_mul (a / (a ^ 2 + k ^ 2)))).sub
    (h0.const_mul (k / (a ^ 2 + k ^ 2)))
  refine h1.congr_deriv ?_
  simp only [id_eq, one_mul, dampedCosAntideriv0]
  field_simp [hden]
  ring

private lemma hasDerivAt_dampedSinAntideriv2 {a k : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (dampedSinAntideriv2 a k) (rexp (-a * r) * r ^ 2 * sin (k * r)) r := by
  unfold dampedSinAntideriv2
  have hden : a ^ 2 + k ^ 2 ≠ 0 := add_sq_ne_zero ha
  have h0 := hasDerivAt_dampedSinAntideriv0 (k := k) ha r
  have h1 := hasDerivAt_dampedSinAntideriv1 (k := k) ha r
  have hg1 := hasDerivAt_dampedCosAntideriv1 (k := k) ha r
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r ^ 1) r := hasDerivAt_pow 2 r
  have h2 := ((hsq.mul h0).add (h1.const_mul (2 * a / (a ^ 2 + k ^ 2)))).add
    (hg1.const_mul (2 * k / (a ^ 2 + k ^ 2)))
  refine h2.congr_deriv ?_
  simp only [pow_one, dampedSinAntideriv0]
  field_simp [hden]
  ring

private lemma hasDerivAt_dampedCosAntideriv2 {a k : ℝ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (dampedCosAntideriv2 a k) (rexp (-a * r) * r ^ 2 * cos (k * r)) r := by
  unfold dampedCosAntideriv2
  have hden : a ^ 2 + k ^ 2 ≠ 0 := add_sq_ne_zero ha
  have hg0 := hasDerivAt_dampedCosAntideriv0 (k := k) ha r
  have h1 := hasDerivAt_dampedSinAntideriv1 (k := k) ha r
  have hg1 := hasDerivAt_dampedCosAntideriv1 (k := k) ha r
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r ^ 1) r := hasDerivAt_pow 2 r
  have h2 := ((hsq.mul hg0).add (hg1.const_mul (2 * a / (a ^ 2 + k ^ 2)))).sub
    (h1.const_mul (2 * k / (a ^ 2 + k ^ 2)))
  refine h2.congr_deriv ?_
  simp only [pow_one, dampedCosAntideriv0]
  field_simp [hden]
  ring

private lemma tendsto_rpow_mul_exp_neg_mul_zero {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ n * rexp (-a * r)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ (a * r) ^ n * rexp (-(a * r))) atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun r : ℝ ↦ (1 / a ^ n) * ((a * r) ^ n * rexp (-(a * r)))) atTop (𝓝 0) := by
    simpa using h1.const_mul (1 / a ^ n)
  refine h2.congr fun r ↦ ?_
  have ha0 : a ≠ 0 := ha.ne'
  have hneg : -(a * r) = -a * r := by ring
  rw [hneg, mul_pow]
  field_simp [pow_ne_zero n ha0]

private lemma tendsto_rpow_mul_exp_neg_trig_zero {a : ℝ} (ha : 0 < a) (n : ℕ)
    (g : ℝ → ℝ) (hg : ∀ r, |g r| ≤ 1) :
    Tendsto (fun r : ℝ ↦ r ^ n * rexp (-a * r) * g r) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_exp_neg_mul_zero ha n)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have hrn : 0 ≤ r ^ n := pow_nonneg hr n
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hrn, abs_of_pos (Real.exp_pos _)]
  calc
    r ^ n * rexp (-a * r) * |g r| ≤ r ^ n * rexp (-a * r) * 1 :=
      mul_le_mul_of_nonneg_left (hg r) (by positivity)
    _ = r ^ n * rexp (-a * r) := mul_one _

private lemma tendsto_rpow_mul_dampedSinAntideriv0 {a k : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun r ↦ r ^ n * dampedSinAntideriv0 a k r) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_trig_zero ha n (fun r ↦ sin (k * r))
    (fun r ↦ Real.abs_sin_le_one _)
  have h2 := tendsto_rpow_mul_exp_neg_trig_zero ha n (fun r ↦ cos (k * r))
    (fun r ↦ Real.abs_cos_le_one _)
  have hcomb := ((h1.const_mul (-a / (a ^ 2 + k ^ 2))).add
    (h2.const_mul (-k / (a ^ 2 + k ^ 2))))
  simp only [add_zero, mul_zero] at hcomb
  refine hcomb.congr fun r ↦ ?_
  simp only [dampedSinAntideriv0]
  ring

private lemma tendsto_rpow_mul_dampedCosAntideriv0 {a k : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun r ↦ r ^ n * dampedCosAntideriv0 a k r) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_trig_zero ha n (fun r ↦ sin (k * r))
    (fun r ↦ Real.abs_sin_le_one _)
  have h2 := tendsto_rpow_mul_exp_neg_trig_zero ha n (fun r ↦ cos (k * r))
    (fun r ↦ Real.abs_cos_le_one _)
  have hcomb := ((h1.const_mul (k / (a ^ 2 + k ^ 2))).add
    (h2.const_mul (-a / (a ^ 2 + k ^ 2))))
  simp only [add_zero, mul_zero] at hcomb
  refine hcomb.congr fun r ↦ ?_
  simp only [dampedCosAntideriv0]
  ring

private lemma tendsto_dampedSinAntideriv0 {a k : ℝ} (ha : 0 < a) :
    Tendsto (dampedSinAntideriv0 a k) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_dampedSinAntideriv0 (k := k) ha 0

private lemma tendsto_dampedCosAntideriv0 {a k : ℝ} (ha : 0 < a) :
    Tendsto (dampedCosAntideriv0 a k) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_dampedCosAntideriv0 (k := k) ha 0

private lemma tendsto_dampedSinAntideriv1 {a k : ℝ} (ha : 0 < a) :
    Tendsto (dampedSinAntideriv1 a k) atTop (𝓝 0) := by
  unfold dampedSinAntideriv1
  have h1 : Tendsto (fun r ↦ r * dampedSinAntideriv0 a k r) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_dampedSinAntideriv0 (k := k) ha 1
  have h := (h1.add
    ((tendsto_dampedSinAntideriv0 (k := k) ha).const_mul (a / (a ^ 2 + k ^ 2)))).add
    ((tendsto_dampedCosAntideriv0 (k := k) ha).const_mul (k / (a ^ 2 + k ^ 2)))
  simp only [add_zero, mul_zero] at h
  exact h

private lemma tendsto_dampedCosAntideriv1 {a k : ℝ} (ha : 0 < a) :
    Tendsto (dampedCosAntideriv1 a k) atTop (𝓝 0) := by
  unfold dampedCosAntideriv1
  have h1 : Tendsto (fun r ↦ r * dampedCosAntideriv0 a k r) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_dampedCosAntideriv0 (k := k) ha 1
  have h := (h1.add
    ((tendsto_dampedCosAntideriv0 (k := k) ha).const_mul (a / (a ^ 2 + k ^ 2)))).sub
    ((tendsto_dampedSinAntideriv0 (k := k) ha).const_mul (k / (a ^ 2 + k ^ 2)))
  simp only [add_zero, sub_zero, mul_zero] at h
  exact h

private lemma tendsto_dampedSinAntideriv2 {a k : ℝ} (ha : 0 < a) :
    Tendsto (dampedSinAntideriv2 a k) atTop (𝓝 0) := by
  unfold dampedSinAntideriv2
  have h := ((tendsto_rpow_mul_dampedSinAntideriv0 (k := k) ha 2).add
    ((tendsto_dampedSinAntideriv1 (k := k) ha).const_mul (2 * a / (a ^ 2 + k ^ 2)))).add
    ((tendsto_dampedCosAntideriv1 (k := k) ha).const_mul (2 * k / (a ^ 2 + k ^ 2)))
  simp only [add_zero, mul_zero] at h
  exact h

private lemma tendsto_dampedCosAntideriv2 {a k : ℝ} (ha : 0 < a) :
    Tendsto (dampedCosAntideriv2 a k) atTop (𝓝 0) := by
  unfold dampedCosAntideriv2
  have h := ((tendsto_rpow_mul_dampedCosAntideriv0 (k := k) ha 2).add
    ((tendsto_dampedCosAntideriv1 (k := k) ha).const_mul (2 * a / (a ^ 2 + k ^ 2)))).sub
    ((tendsto_dampedSinAntideriv1 (k := k) ha).const_mul (2 * k / (a ^ 2 + k ^ 2)))
  simp only [add_zero, sub_zero, mul_zero] at h
  exact h

private lemma integrableOn_Ioi_rpow_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ n * rexp (-a * r)) (Ioi 0) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hdom : IntegrableOn
      (fun r : ℝ ↦ ((n.factorial : ℝ) / (a / 2) ^ n) * rexp (-(a / 2) * r)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha2) 0).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := le_of_lt hr
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrn (Real.exp_pos _).le)]
  have hexp_bound := Real.pow_div_factorial_le_exp (a / 2 * r) (by positivity) n
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have ha2_pow : (0 : ℝ) < (a / 2) ^ n := pow_pos ha2 n
  have hr_pow : r ^ n ≤ (n.factorial : ℝ) / (a / 2) ^ n * rexp (a / 2 * r) := by
    rw [div_le_iff₀ hfac_pos] at hexp_bound
    rw [div_mul_eq_mul_div, le_div_iff₀ ha2_pow]
    calc
      r ^ n * (a / 2) ^ n = (a / 2 * r) ^ n := by ring
      _ ≤ rexp (a / 2 * r) * n.factorial := hexp_bound
      _ = (n.factorial : ℝ) * rexp (a / 2 * r) := by ring
  calc
    r ^ n * rexp (-a * r) ≤
        ((n.factorial : ℝ) / (a / 2) ^ n * rexp (a / 2 * r)) * rexp (-a * r) :=
      mul_le_mul_of_nonneg_right hr_pow (Real.exp_pos _).le
    _ = ((n.factorial : ℝ) / (a / 2) ^ n) * (rexp (a / 2 * r) * rexp (-a * r)) := by ring
    _ = ((n.factorial : ℝ) / (a / 2) ^ n) * rexp (-(a / 2) * r) := by
      rw [← Real.exp_add]
      congr 2
      ring

private lemma integrableOn_Ioi_rpow_mul_exp_neg_trig {a : ℝ} (ha : 0 < a) (n : ℕ)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bound : ∀ r, |g r| ≤ 1) :
    IntegrableOn (fun r : ℝ ↦ rexp (-a * r) * r ^ n * g r) (Ioi 0) := by
  refine (integrableOn_Ioi_rpow_mul_exp_neg_mul ha n).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := le_of_lt hr
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hrn]
  calc
    rexp (-a * r) * r ^ n * |g r| ≤ rexp (-a * r) * r ^ n * 1 :=
      mul_le_mul_of_nonneg_left (hg_bound r) (mul_nonneg (Real.exp_pos _).le hrn)
    _ = r ^ n * rexp (-a * r) := by ring

/-- Integrability of `r ↦ exp (-a * r) * sin (k * r)` on `(0, ∞)` for `a > 0`. -/
theorem integrableOn_Ioi_exp_neg_mul_sin {a : ℝ} (ha : 0 < a) (k : ℝ) :
    IntegrableOn (fun r : ℝ ↦ rexp (-a * r) * sin (k * r)) (Ioi 0) := by
  simpa using integrableOn_Ioi_rpow_mul_exp_neg_trig ha 0
    (Continuous.aestronglyMeasurable (by fun_prop)) (fun r ↦ Real.abs_sin_le_one _)

/-- Integrability of `r ↦ exp (-a * r) * cos (k * r)` on `(0, ∞)` for `a > 0`. -/
theorem integrableOn_Ioi_exp_neg_mul_cos {a : ℝ} (ha : 0 < a) (k : ℝ) :
    IntegrableOn (fun r : ℝ ↦ rexp (-a * r) * cos (k * r)) (Ioi 0) := by
  simpa using integrableOn_Ioi_rpow_mul_exp_neg_trig ha 0
    (Continuous.aestronglyMeasurable (by fun_prop)) (fun r ↦ Real.abs_cos_le_one _)

/-- Integrability of `r ↦ exp (-a * r) * r * sin (k * r)` on `(0, ∞)` for `a > 0`. -/
theorem integrableOn_Ioi_exp_neg_mul_self_mul_sin {a : ℝ} (ha : 0 < a) (k : ℝ) :
    IntegrableOn (fun r : ℝ ↦ rexp (-a * r) * r * sin (k * r)) (Ioi 0) := by
  simpa using integrableOn_Ioi_rpow_mul_exp_neg_trig ha 1
    (Continuous.aestronglyMeasurable (by fun_prop)) (fun r ↦ Real.abs_sin_le_one _)

/-- Integrability of `r ↦ exp (-a * r) * r * cos (k * r)` on `(0, ∞)` for `a > 0`. -/
theorem integrableOn_Ioi_exp_neg_mul_self_mul_cos {a : ℝ} (ha : 0 < a) (k : ℝ) :
    IntegrableOn (fun r : ℝ ↦ rexp (-a * r) * r * cos (k * r)) (Ioi 0) := by
  simpa using integrableOn_Ioi_rpow_mul_exp_neg_trig ha 1
    (Continuous.aestronglyMeasurable (by fun_prop)) (fun r ↦ Real.abs_cos_le_one _)

/-- Integrability of `r ↦ exp (-a * r) * r ^ 2 * sin (k * r)` on `(0, ∞)` for `a > 0`. -/
theorem integrableOn_Ioi_exp_neg_mul_sq_mul_sin {a : ℝ} (ha : 0 < a) (k : ℝ) :
    IntegrableOn (fun r : ℝ ↦ rexp (-a * r) * r ^ 2 * sin (k * r)) (Ioi 0) :=
  integrableOn_Ioi_rpow_mul_exp_neg_trig ha 2
    (Continuous.aestronglyMeasurable (by fun_prop)) (fun r ↦ Real.abs_sin_le_one _)

/-- Integrability of `r ↦ exp (-a * r) * r ^ 2 * cos (k * r)` on `(0, ∞)` for `a > 0`. -/
theorem integrableOn_Ioi_exp_neg_mul_sq_mul_cos {a : ℝ} (ha : 0 < a) (k : ℝ) :
    IntegrableOn (fun r : ℝ ↦ rexp (-a * r) * r ^ 2 * cos (k * r)) (Ioi 0) :=
  integrableOn_Ioi_rpow_mul_exp_neg_trig ha 2
    (Continuous.aestronglyMeasurable (by fun_prop)) (fun r ↦ Real.abs_cos_le_one _)

/-- Laplace transform of `sin (k * r)` for `a > 0`:
`∫ r in Ioi 0, exp (-a * r) * sin (k * r) = k / (a ^ 2 + k ^ 2)`. -/
theorem integral_Ioi_exp_neg_mul_sin {a : ℝ} (ha : 0 < a) (k : ℝ) :
    ∫ r in Ioi (0 : ℝ), rexp (-a * r) * sin (k * r) = k / (a ^ 2 + k ^ 2) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ hasDerivAt_dampedSinAntideriv0 ha r)
    (integrableOn_Ioi_exp_neg_mul_sin ha k)
    (tendsto_dampedSinAntideriv0 ha)
  rw [h]
  simp only [dampedSinAntideriv0, zero_sub, mul_zero, Real.exp_zero, Real.sin_zero,
    Real.cos_zero, one_mul, zero_add, mul_one, neg_div, neg_neg]

/-- Laplace transform of `cos (k * r)` for `a > 0`:
`∫ r in Ioi 0, exp (-a * r) * cos (k * r) = a / (a ^ 2 + k ^ 2)`. -/
theorem integral_Ioi_exp_neg_mul_cos {a : ℝ} (ha : 0 < a) (k : ℝ) :
    ∫ r in Ioi (0 : ℝ), rexp (-a * r) * cos (k * r) = a / (a ^ 2 + k ^ 2) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ hasDerivAt_dampedCosAntideriv0 ha r)
    (integrableOn_Ioi_exp_neg_mul_cos ha k)
    (tendsto_dampedCosAntideriv0 ha)
  rw [h]
  simp only [dampedCosAntideriv0, zero_sub, mul_zero, Real.exp_zero, Real.sin_zero,
    Real.cos_zero, one_mul, zero_sub, mul_one, neg_div, neg_neg]

/-- Laplace transform of `r * sin (k * r)` for `a > 0`:
`∫ r in Ioi 0, exp (-a * r) * r * sin (k * r) = 2 * a * k / (a ^ 2 + k ^ 2) ^ 2`. -/
theorem integral_Ioi_exp_neg_mul_self_mul_sin {a : ℝ} (ha : 0 < a) (k : ℝ) :
    ∫ r in Ioi (0 : ℝ), rexp (-a * r) * r * sin (k * r) =
      2 * a * k / (a ^ 2 + k ^ 2) ^ 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ hasDerivAt_dampedSinAntideriv1 ha r)
    (integrableOn_Ioi_exp_neg_mul_self_mul_sin ha k)
    (tendsto_dampedSinAntideriv1 ha)
  rw [h]
  have hden : a ^ 2 + k ^ 2 ≠ 0 := add_sq_ne_zero ha
  simp only [dampedSinAntideriv1, dampedSinAntideriv0, dampedCosAntideriv0, zero_mul,
    mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hden]
  ring

/-- Laplace transform of `r * cos (k * r)` for `a > 0`:
`∫ r in Ioi 0, exp (-a * r) * r * cos (k * r) = (a ^ 2 - k ^ 2) / (a ^ 2 + k ^ 2) ^ 2`. -/
theorem integral_Ioi_exp_neg_mul_self_mul_cos {a : ℝ} (ha : 0 < a) (k : ℝ) :
    ∫ r in Ioi (0 : ℝ), rexp (-a * r) * r * cos (k * r) =
      (a ^ 2 - k ^ 2) / (a ^ 2 + k ^ 2) ^ 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ hasDerivAt_dampedCosAntideriv1 ha r)
    (integrableOn_Ioi_exp_neg_mul_self_mul_cos ha k)
    (tendsto_dampedCosAntideriv1 ha)
  rw [h]
  have hden : a ^ 2 + k ^ 2 ≠ 0 := add_sq_ne_zero ha
  simp only [dampedCosAntideriv1, dampedSinAntideriv0, dampedCosAntideriv0, zero_mul,
    mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hden]
  ring

/-- Laplace transform of `r ^ 2 * sin (k * r)` for `a > 0`:
`∫ r in Ioi 0, exp (-a * r) * r ^ 2 * sin (k * r)` equals
`2 * k * (3 * a ^ 2 - k ^ 2) / (a ^ 2 + k ^ 2) ^ 3`. -/
theorem integral_Ioi_exp_neg_mul_sq_mul_sin {a : ℝ} (ha : 0 < a) (k : ℝ) :
    ∫ r in Ioi (0 : ℝ), rexp (-a * r) * r ^ 2 * sin (k * r) =
      2 * k * (3 * a ^ 2 - k ^ 2) / (a ^ 2 + k ^ 2) ^ 3 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ hasDerivAt_dampedSinAntideriv2 ha r)
    (integrableOn_Ioi_exp_neg_mul_sq_mul_sin ha k)
    (tendsto_dampedSinAntideriv2 ha)
  rw [h]
  have hden : a ^ 2 + k ^ 2 ≠ 0 := add_sq_ne_zero ha
  simp only [dampedSinAntideriv2, dampedSinAntideriv1, dampedCosAntideriv1,
    dampedSinAntideriv0, dampedCosAntideriv0, zero_mul, mul_zero,
    Real.exp_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hden]
  ring

/-- Laplace transform of `r ^ 2 * cos (k * r)` for `a > 0`:
`∫ r in Ioi 0, exp (-a * r) * r ^ 2 * cos (k * r)` equals
`2 * a * (a ^ 2 - 3 * k ^ 2) / (a ^ 2 + k ^ 2) ^ 3`. -/
theorem integral_Ioi_exp_neg_mul_sq_mul_cos {a : ℝ} (ha : 0 < a) (k : ℝ) :
    ∫ r in Ioi (0 : ℝ), rexp (-a * r) * r ^ 2 * cos (k * r) =
      2 * a * (a ^ 2 - 3 * k ^ 2) / (a ^ 2 + k ^ 2) ^ 3 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ hasDerivAt_dampedCosAntideriv2 ha r)
    (integrableOn_Ioi_exp_neg_mul_sq_mul_cos ha k)
    (tendsto_dampedCosAntideriv2 ha)
  rw [h]
  have hden : a ^ 2 + k ^ 2 ≠ 0 := add_sq_ne_zero ha
  simp only [dampedCosAntideriv2, dampedSinAntideriv1, dampedCosAntideriv1,
    dampedSinAntideriv0, dampedCosAntideriv0, zero_mul, mul_zero,
    Real.exp_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hden]
  ring

private lemma tendsto_of_eventually_pos_eq {f : ℝ → ℝ} (g : ℝ → ℝ) {y : ℝ}
    (heq : ∀ L : ℝ, 0 < L → f L = g L) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto f atTop (𝓝 y) := by
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (heq L hL).symm

/-- Abel / infrared-cutoff limit `L → +∞` of
`∫ r in Ioi 0, exp (-r / L) * sin (k * r)` for `k ≠ 0`. -/
theorem tendsto_integral_Ioi_exp_neg_inv_mul_sin {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun L : ℝ ↦ ∫ r in Ioi (0 : ℝ), rexp (-r / L) * sin (k * r))
      atTop (𝓝 (1 / k)) := by
  refine tendsto_of_eventually_pos_eq (fun L : ℝ ↦ k / (L⁻¹ ^ 2 + k ^ 2)) (fun L hL ↦ ?_) ?_
  · have hrew : (fun r : ℝ ↦ rexp (-r / L) * sin (k * r)) =
        (fun r : ℝ ↦ rexp (-L⁻¹ * r) * sin (k * r)) := by
      ext r; ring_nf
    rw [hrew, integral_Ioi_exp_neg_mul_sin (inv_pos.mpr hL) k]
  · have hden : Tendsto (fun L : ℝ ↦ L⁻¹ ^ 2 + k ^ 2) atTop (𝓝 (0 ^ 2 + k ^ 2)) :=
      (tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds
    have hq : Tendsto (fun L : ℝ ↦ k / (L⁻¹ ^ 2 + k ^ 2)) atTop (𝓝 (k / (0 ^ 2 + k ^ 2))) :=
      tendsto_const_nhds.div hden (by positivity)
    have heq : k / (0 ^ 2 + k ^ 2) = 1 / k := by
      field_simp [hk]
      ring
    rwa [heq] at hq

/-- Abel / infrared-cutoff limit `L → +∞` of
`∫ r in Ioi 0, exp (-r / L) * (k * r) * cos (k * r)` for `k ≠ 0`. -/
theorem tendsto_integral_Ioi_exp_neg_inv_mul_self_mul_cos {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun L : ℝ ↦ ∫ r in Ioi (0 : ℝ), rexp (-r / L) * (k * r) * cos (k * r))
      atTop (𝓝 (-1 / k)) := by
  refine tendsto_of_eventually_pos_eq
    (fun L : ℝ ↦ k * ((L⁻¹ ^ 2 - k ^ 2) / (L⁻¹ ^ 2 + k ^ 2) ^ 2)) (fun L hL ↦ ?_) ?_
  · have hrew : (fun r : ℝ ↦ rexp (-r / L) * (k * r) * cos (k * r)) =
        (fun r : ℝ ↦ k * (rexp (-L⁻¹ * r) * r * cos (k * r))) := by
      ext r; ring_nf
    rw [hrew, integral_const_mul, integral_Ioi_exp_neg_mul_self_mul_cos (inv_pos.mpr hL) k]
  · have hnum : Tendsto (fun L : ℝ ↦ L⁻¹ ^ 2 - k ^ 2) atTop (𝓝 (0 ^ 2 - k ^ 2)) :=
      (tendsto_inv_atTop_zero.pow 2).sub tendsto_const_nhds
    have hden : Tendsto (fun L : ℝ ↦ (L⁻¹ ^ 2 + k ^ 2) ^ 2) atTop (𝓝 ((0 ^ 2 + k ^ 2) ^ 2)) :=
      ((tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds).pow 2
    have hq : Tendsto (fun L : ℝ ↦ k * ((L⁻¹ ^ 2 - k ^ 2) / (L⁻¹ ^ 2 + k ^ 2) ^ 2))
        atTop (𝓝 (k * ((0 ^ 2 - k ^ 2) / (0 ^ 2 + k ^ 2) ^ 2))) :=
      (hnum.div hden (by positivity)).const_mul k
    have heq : k * ((0 ^ 2 - k ^ 2) / (0 ^ 2 + k ^ 2) ^ 2) = -1 / k := by
      field_simp [hk]
      ring
    rwa [heq] at hq

/-- Abel / infrared-cutoff limit `L → +∞` of
`∫ r in Ioi 0, exp (-r / L) * (k * r) ^ 2 * sin (k * r)` for `k ≠ 0`. -/
theorem tendsto_integral_Ioi_exp_neg_inv_mul_sq_mul_sin {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun L : ℝ ↦ ∫ r in Ioi (0 : ℝ), rexp (-r / L) * (k * r) ^ 2 * sin (k * r))
      atTop (𝓝 (-2 / k)) := by
  refine tendsto_of_eventually_pos_eq
    (fun L : ℝ ↦ k ^ 2 * (2 * k * (3 * L⁻¹ ^ 2 - k ^ 2) / (L⁻¹ ^ 2 + k ^ 2) ^ 3))
    (fun L hL ↦ ?_) ?_
  · have hrew : (fun r : ℝ ↦ rexp (-r / L) * (k * r) ^ 2 * sin (k * r)) =
        (fun r : ℝ ↦ k ^ 2 * (rexp (-L⁻¹ * r) * r ^ 2 * sin (k * r))) := by
      ext r; ring_nf
    rw [hrew, integral_const_mul, integral_Ioi_exp_neg_mul_sq_mul_sin (inv_pos.mpr hL) k]
  · have hnum : Tendsto (fun L : ℝ ↦ 2 * k * (3 * L⁻¹ ^ 2 - k ^ 2))
        atTop (𝓝 (2 * k * (3 * 0 ^ 2 - k ^ 2))) :=
      (((tendsto_inv_atTop_zero.pow 2).const_mul 3).sub tendsto_const_nhds).const_mul (2 * k)
    have hden : Tendsto (fun L : ℝ ↦ (L⁻¹ ^ 2 + k ^ 2) ^ 3) atTop (𝓝 ((0 ^ 2 + k ^ 2) ^ 3)) :=
      ((tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds).pow 3
    have hq : Tendsto
        (fun L : ℝ ↦ k ^ 2 * (2 * k * (3 * L⁻¹ ^ 2 - k ^ 2) / (L⁻¹ ^ 2 + k ^ 2) ^ 3))
        atTop (𝓝 (k ^ 2 * (2 * k * (3 * 0 ^ 2 - k ^ 2) / (0 ^ 2 + k ^ 2) ^ 3))) :=
      (hnum.div hden (by positivity)).const_mul (k ^ 2)
    have heq : k ^ 2 * (2 * k * (3 * 0 ^ 2 - k ^ 2) / (0 ^ 2 + k ^ 2) ^ 3) = -2 / k := by
      field_simp [hk]
      ring
    rwa [heq] at hq

/-- Two-sided symmetric exponential-cosine Fourier integral yielding the Lorentzian profile:
`∫ τ : ℝ, exp (-γ * |τ|) * cos (ω * τ) = 2 * γ / (ω ^ 2 + γ ^ 2)` for `γ > 0`. -/
theorem integral_exp_neg_abs_mul_cos {γ : ℝ} (hγ : 0 < γ) (ω : ℝ) :
    ∫ τ : ℝ, rexp (-γ * |τ|) * cos (ω * τ) = 2 * γ / (ω ^ 2 + γ ^ 2) := by
  have hpos : IntegrableOn (fun τ : ℝ ↦ rexp (-γ * |τ|) * cos (ω * τ)) (Ioi 0) := by
    refine (integrableOn_Ioi_exp_neg_mul_cos hγ ω).congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hτ]
  have hIio_int : IntegrableOn (fun τ : ℝ ↦ rexp (-γ * |τ|) * cos (ω * τ)) (Iio 0) := by
    have hcomp : IntegrableOn (fun τ : ℝ ↦ rexp (-γ * |-τ|) * cos (ω * -τ)) (Ioi 0) := by
      simpa [abs_neg, mul_neg, cos_neg] using hpos
    have hmap := hcomp.comp_neg
    have hpre : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x
      simp
    rw [hpre] at hmap
    simpa only [neg_neg] using hmap
  have hneg : IntegrableOn (fun τ : ℝ ↦ rexp (-γ * |τ|) * cos (ω * τ)) (Ioi 0)ᶜ := by
    rw [compl_Ioi]
    exact hIio_int.congr_set_ae Iio_ae_eq_Iic.symm
  have hint_all : Integrable (fun τ : ℝ ↦ rexp (-γ * |τ|) * cos (ω * τ)) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ))]
    exact hpos.union hneg
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint_all
  rw [← hsplit, compl_Ioi, MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic.symm]
  have hIoi : ∫ τ in Ioi (0 : ℝ), rexp (-γ * |τ|) * cos (ω * τ) = γ / (γ ^ 2 + ω ^ 2) := by
    have heq : Set.EqOn (fun τ : ℝ ↦ rexp (-γ * |τ|) * cos (ω * τ))
        (fun τ : ℝ ↦ rexp (-γ * τ) * cos (ω * τ)) (Ioi 0) := fun τ hτ ↦ by
      dsimp only
      rw [abs_of_pos hτ]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_exp_neg_mul_cos hγ ω]
  have hIio : ∫ τ in Iio (0 : ℝ), rexp (-γ * |τ|) * cos (ω * τ) = γ / (γ ^ 2 + ω ^ 2) := by
    have hneg_int := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun τ : ℝ ↦ rexp (-γ * |τ|) * cos (ω * τ)) (Ioi 0)
    have hpre : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x
      simp
    simp only [abs_neg, mul_neg, cos_neg] at hneg_int
    change ∫ x in -Ioi (0 : ℝ), rexp (-γ * |x|) * cos (ω * x) =
      ∫ y in Ioi (0 : ℝ), rexp (-γ * |y|) * cos (ω * y) at hneg_int
    rw [hpre, hIoi] at hneg_int
    exact hneg_int
  rw [hIoi, hIio]
  ring

end Real

end
