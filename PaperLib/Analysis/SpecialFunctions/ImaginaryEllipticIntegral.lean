module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ImaginaryModulus
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Imaginary-Modulus Complete Elliptic Integrals and Symmetric Quartic Moments

This module develops the real-analytic theory of the second-kind imaginary-modulus transformation,
the extended parameter-form complete elliptic integrals `ellipticKParam` and `ellipticEParam` on
`(-∞, 1)` (unifying the standard Legendre parameter regime `0 ≤ s < 1` with the imaginary-modulus
regime `s < 0`), and the family of symmetric quartic moment integrals
$$M_m(\gamma) = \int_0^1 \frac{t^m}{\sqrt{1 - t^2 + \frac{\gamma}{2}(1 - t^4)}}\,dt$$
for `m : ℕ` and `-1 < γ`.

## Main declarations

* `TauCeti.Real.intervalIntegrable_one_add_mul_sin_sq_rpow_half`,
  `TauCeti.Real.integral_one_add_mul_sin_sq_rpow_half_eq_mul_legendreEc`: interval integrability
  and the second-kind imaginary-modulus transformation
  `∫ θ in 0..π / 2, (1 + c² sin² θ) ^ (1 / 2) = √(1 + c²) * legendreEc (c / √(1 + c²))`.
* `TauCeti.Real.ellipticKParam`, `TauCeti.Real.ellipticKParam_def`,
  `TauCeti.Real.ellipticEParam`, `TauCeti.Real.ellipticEParam_def`,
  `TauCeti.Real.ellipticKParam_zero`, `TauCeti.Real.ellipticEParam_zero`,
  `TauCeti.Real.ellipticEParam_one`, `TauCeti.Real.ellipticKParam_pos`,
  `TauCeti.Real.ellipticEParam_pos`: extended parameter-form complete elliptic integrals on
  `(-∞, 1)` and their special values and positivity.
* `TauCeti.Real.ellipticKParam_eq_legendreK`, `TauCeti.Real.ellipticEParam_eq_legendreEc`,
  `TauCeti.Real.ellipticKParam_of_nonpos`, `TauCeti.Real.ellipticEParam_of_nonpos`,
  `TauCeti.Real.ellipticKParam_neg_sq`, `TauCeti.Real.ellipticEParam_neg_sq`: bridges between
  `ellipticKParam` / `ellipticEParam` and `legendreK` / `legendreEc` on `[0, 1)` and `(-∞, 0]`.
* `TauCeti.Real.intervalIntegrable_jacobiK_integrand`,
  `TauCeti.Real.intervalIntegrable_jacobiE_integrand`,
  `TauCeti.Real.ellipticKParam_eq_jacobi_integral`,
  `TauCeti.Real.ellipticEParam_eq_jacobi_integral`: improper `0..1` integrability and Jacobi
  algebraic representations for `s < 1` (`ellipticKParam`) and `s ≤ 1` (`ellipticEParam`).
* `TauCeti.Real.strictMonoOn_ellipticKParam`, `TauCeti.Real.strictAntiOn_ellipticEParam`,
  `TauCeti.Real.ellipticKParam_lt_pi_div_two_of_neg`,
  `TauCeti.Real.pi_div_two_lt_ellipticKParam_of_pos`,
  `TauCeti.Real.pi_div_two_lt_ellipticEParam_of_neg`,
  `TauCeti.Real.ellipticEParam_lt_pi_div_two_of_pos`,
  `TauCeti.Real.ellipticKParam_lt_ellipticEParam_of_neg`,
  `TauCeti.Real.ellipticEParam_lt_ellipticKParam_of_pos`: strict monotonicity/antitonicity on
  `(-∞, 1)` and order reversal across `s = 0`.
* `TauCeti.Real.mul_integral_sin_sq_mul_rpow_neg_half`,
  `TauCeti.Real.integral_sin_sq_mul_rpow_neg_half`,
  `TauCeti.Real.three_mul_integral_sin_pow_four_mul_rpow_neg_half`,
  `TauCeti.Real.integral_sin_pow_four_mul_rpow_neg_half`: exact `sin² θ` and `sin⁴ θ`
  trigonometric moment identities on `(-∞, 1)`.
* `TauCeti.Real.hasDerivAt_ellipticKParam_integral`,
  `TauCeti.Real.hasDerivAt_ellipticEParam_integral`,
  `TauCeti.Real.hasDerivAt_ellipticKParam`, `TauCeti.Real.hasDerivAt_ellipticEParam`,
  `TauCeti.Real.hasDerivAt_ellipticKParam_zero`, `TauCeti.Real.hasDerivAt_ellipticEParam_zero`,
  `TauCeti.Real.differentiableOn_ellipticKParam`, `TauCeti.Real.differentiableOn_ellipticEParam`,
  `TauCeti.Real.continuousOn_ellipticKParam`, `TauCeti.Real.continuous_ellipticEParam`,
  `TauCeti.Real.continuousOn_ellipticEParam`: parameter derivatives, differentiability, and
  continuity on `(-∞, 1)`.
* `TauCeti.Real.quarticMoment`, `TauCeti.Real.quarticMoment_def`,
  `TauCeti.Real.neg_div_two_add_lt_one`,
  `TauCeti.Real.intervalIntegrable_quarticMoment_integrand`,
  `TauCeti.Real.quarticMoment_eq_unfactored_trig_integral`,
  `TauCeti.Real.quarticMoment_eq_trig_integral`, `TauCeti.Real.quarticMoment_pos`,
  `TauCeti.Real.continuousOn_quarticMoment`, `TauCeti.Real.strictAntiOn_quarticMoment`,
  `TauCeti.Real.quarticMoment_zero_right`, `TauCeti.Real.quarticMoment_zero_zero`,
  `TauCeti.Real.quarticMoment_one_zero`, `TauCeti.Real.quarticMoment_two_zero`,
  `TauCeti.Real.quarticMoment_four_zero`: symmetric quartic moments on `(-1, ∞)`, integrability,
  trigonometric reductions, positivity, continuity, strict antitonicity, and `γ = 0` values.
* `TauCeti.Real.quarticMoment_zero`, `TauCeti.Real.quarticMoment_zero_of_nonneg`,
  `TauCeti.Real.quarticMoment_zero_of_nonpos`, `TauCeti.Real.mul_quarticMoment_two`,
  `TauCeti.Real.quarticMoment_two`, `TauCeti.Real.three_mul_quarticMoment_four`,
  `TauCeti.Real.quarticMoment_four`: closed-form elliptic evaluations of `quarticMoment 0 γ`,
  `quarticMoment 2 γ`, and `quarticMoment 4 γ` together with the fourth-moment recurrence.
* `TauCeti.Real.not_intervalIntegrable_quarticMoment_integrand_neg_one`,
  `TauCeti.Real.not_intervalIntegrable_quarticMoment_zero_neg_one`: threshold sharpness witnesses
  refuting interval integrability on `0..1` at `γ = -1`.

## References

* NIST *Digital Library of Mathematical Functions*, §19.2, §19.4, §19.7.5,
  <https://dlmf.nist.gov/19>.
* B. C. Carlson, *Special Functions of Applied Mathematics*, Academic Press, 1977, Chapter 9.
* Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang, *A novel and application-oriented inverse
  nodal problem for Sturm-Liouville operators*, arXiv:2505.19129 (2025) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.Real

open _root_.Real Filter MeasureTheory intervalIntegral Set
open scoped Topology

/-! ### Second-kind imaginary-modulus transformation -/

/-- The second-kind elliptic integrand `(1 + c² sin² θ)^(1/2)` at an imaginary modulus is
interval integrable on every bounded real interval. -/
theorem intervalIntegrable_one_add_mul_sin_sq_rpow_half (c a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 + c ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ)) volume a b := by
  have hcont : Continuous fun θ : ℝ ↦ (1 + c ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
  exact hcont.intervalIntegrable a b

/-- **Second-kind imaginary-modulus transformation**: for every real `c`, the complete integral
`∫₀^{π/2} (1 + c² sin² θ)^(1/2) dθ` equals `√(1 + c²) E(c / √(1 + c²))`. -/
theorem integral_one_add_mul_sin_sq_rpow_half_eq_mul_legendreEc (c : ℝ) :
    (∫ θ in (0 : ℝ)..π / 2, (1 + c ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ)) =
      √(1 + c ^ 2) * legendreEc (c / √(1 + c ^ 2)) := by
  have hpos : 0 < 1 + c ^ 2 := by positivity
  have hsq : √(1 + c ^ 2) ^ 2 = 1 + c ^ 2 := sq_sqrt hpos.le
  have hk : (c / √(1 + c ^ 2)) ^ 2 < 1 := by
    rw [div_pow, hsq, div_lt_one hpos]
    linarith
  have hrefl : (∫ θ in (0 : ℝ)..π / 2, (1 + c ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ)) =
      ∫ θ in (0 : ℝ)..π / 2, (1 + c ^ 2 * sin (π / 2 - θ) ^ 2) ^ (1 / 2 : ℝ) := by
    simpa using (integral_comp_sub_left
      (fun θ : ℝ ↦ (1 + c ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ)) (π / 2) (a := 0) (b := π / 2)).symm
  rw [hrefl, legendreEc_def, legendreE_def, ← intervalIntegral.integral_const_mul]
  refine integral_congr fun θ _ ↦ ?_
  have hrad : 0 ≤ 1 - (c / √(1 + c ^ 2)) ^ 2 * sin θ ^ 2 := (one_sub_mul_sin_sq_pos hk θ).le
  have hfac : 1 + c ^ 2 * sin (π / 2 - θ) ^ 2 =
      (1 + c ^ 2) * (1 - (c / √(1 + c ^ 2)) ^ 2 * sin θ ^ 2) := by
    rw [sin_pi_div_two_sub, cos_sq', div_pow, hsq]
    field_simp
    ring
  rw [hfac, mul_rpow hpos.le hrad, ← sqrt_eq_rpow]

/-! ### Extended parameter-form complete elliptic integrals on `(-∞, 1)` -/

/-- **Extended parameter-form complete elliptic integral of the first kind**,
`𝒦(s) = ∫₀^{π/2} (1 - s sin² θ)^(-1/2) dθ`, meaningful for all `s < 1` (covering both the standard
parameter range `0 ≤ s < 1` and the imaginary-modulus range `s < 0`). -/
def ellipticKParam (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π / 2, (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)

/-- **Extended parameter-form complete elliptic integral of the second kind**,
`ℰ(s) = ∫₀^{π/2} (1 - s sin² θ)^(1/2) dθ`, meaningful without clamping for all `s ≤ 1`. -/
def ellipticEParam (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π / 2, (1 - s * sin θ ^ 2) ^ (1 / 2 : ℝ)

/-- Definitional quarter-period integral formula for `ellipticKParam s`. -/
theorem ellipticKParam_def (s : ℝ) :
    ellipticKParam s = ∫ θ in (0 : ℝ)..π / 2, (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ) := (rfl)

/-- Definitional quarter-period integral formula for `ellipticEParam s`. -/
theorem ellipticEParam_def (s : ℝ) :
    ellipticEParam s = ∫ θ in (0 : ℝ)..π / 2, (1 - s * sin θ ^ 2) ^ (1 / 2 : ℝ) := (rfl)

private lemma continuous_one_sub_mul_sin_sq_rpow {s : ℝ} (hs : s < 1) (p : ℝ) :
    Continuous fun θ : ℝ ↦ (1 - s * sin θ ^ 2) ^ p :=
  Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl (one_sub_mul_sin_sq_pos hs θ).ne'

private lemma continuous_ellipticEParam_integrand (s : ℝ) :
    Continuous fun θ : ℝ ↦ (1 - s * sin θ ^ 2) ^ (1 / 2 : ℝ) :=
  Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)

private lemma intervalIntegrable_one_sub_mul_sin_sq_rpow {s : ℝ} (hs : s < 1) (p a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 - s * sin θ ^ 2) ^ p) volume a b :=
  (continuous_one_sub_mul_sin_sq_rpow hs p).intervalIntegrable a b

/-- At zero parameter, `ellipticKParam 0 = π / 2`. -/
@[simp, grind =]
theorem ellipticKParam_zero : ellipticKParam 0 = π / 2 := by
  simp [ellipticKParam_def]

/-- At zero parameter, `ellipticEParam 0 = π / 2`. -/
@[simp, grind =]
theorem ellipticEParam_zero : ellipticEParam 0 = π / 2 := by
  simp [ellipticEParam_def]

/-- For `s < 1`, the parameter-form complete elliptic integral of the first kind is strictly
positive. -/
theorem ellipticKParam_pos {s : ℝ} (hs : s < 1) : 0 < ellipticKParam s := by
  rw [ellipticKParam_def]
  exact intervalIntegral.integral_pos pi_div_two_pos
    (continuous_one_sub_mul_sin_sq_rpow hs _).continuousOn
    (fun θ _ ↦ rpow_nonneg (one_sub_mul_sin_sq_pos hs θ).le _)
    ⟨0, left_mem_Icc.mpr pi_div_two_pos.le, by simp⟩

/-- For `s ≤ 1`, the parameter-form complete elliptic integral of the second kind is strictly
positive. -/
theorem ellipticEParam_pos {s : ℝ} (hs : s ≤ 1) : 0 < ellipticEParam s := by
  rw [ellipticEParam_def]
  refine intervalIntegral.integral_pos pi_div_two_pos
    (continuous_ellipticEParam_integrand s).continuousOn (fun θ _ ↦ ?_)
    ⟨0, left_mem_Icc.mpr pi_div_two_pos.le, by simp⟩
  have hnonneg : 0 ≤ 1 - s * sin θ ^ 2 := by
    nlinarith [sin_sq_le_one θ, mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (sin θ))]
  exact rpow_nonneg hnonneg _

/-! ### Bridges to `legendreK` and `legendreEc` -/

/-- On `[0, ∞)`, `ellipticKParam s` agrees with Legendre's complete elliptic integral `K(√s)`
(convergent for `0 ≤ s < 1`). -/
theorem ellipticKParam_eq_legendreK {s : ℝ} (hs : 0 ≤ s) :
    ellipticKParam s = legendreK √s := by
  simp_rw [ellipticKParam_def, legendreK_def, legendreF_def, sq_sqrt hs]

/-- On `[0, ∞)`, `ellipticEParam s` agrees with Legendre's complete elliptic integral `E(√s)`
(non-clamped for `0 ≤ s ≤ 1`). -/
theorem ellipticEParam_eq_legendreEc {s : ℝ} (hs : 0 ≤ s) :
    ellipticEParam s = legendreEc √s := by
  simp_rw [ellipticEParam_def, legendreEc_def, legendreE_def, sq_sqrt hs]

/-- At unit parameter, `ellipticEParam 1 = 1`. -/
@[simp, grind =]
theorem ellipticEParam_one : ellipticEParam 1 = 1 := by
  rw [ellipticEParam_eq_legendreEc zero_le_one, sqrt_one, legendreEc_one]

/-- On `(-∞, 0]`, `ellipticKParam s` reduces via the imaginary-modulus transformation to
`K(√(-s) / √(1 - s)) / √(1 - s)`. -/
theorem ellipticKParam_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    ellipticKParam s = legendreK (√(-s) / √(1 - s)) / √(1 - s) := by
  have hns : 0 ≤ -s := neg_nonneg.mpr hs
  have hsq : √(-s) ^ 2 = -s := sq_sqrt hns
  have h1s : 1 + √(-s) ^ 2 = 1 - s := by linarith
  have heq : ellipticKParam s =
      ∫ θ in (0 : ℝ)..π / 2, (1 + √(-s) ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [ellipticKParam_def]
    refine integral_congr fun θ _ ↦ ?_
    rw [hsq]
    congr 1
    ring
  rw [heq, integral_one_add_mul_sin_sq_rpow_neg_half_eq_legendreK_div_sqrt, h1s]

/-- On `(-∞, 0]`, `ellipticEParam s` reduces via the second-kind imaginary-modulus transformation
to `√(1 - s) * E(√(-s) / √(1 - s))`. -/
theorem ellipticEParam_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    ellipticEParam s = √(1 - s) * legendreEc (√(-s) / √(1 - s)) := by
  have hns : 0 ≤ -s := neg_nonneg.mpr hs
  have hsq : √(-s) ^ 2 = -s := sq_sqrt hns
  have h1s : 1 + √(-s) ^ 2 = 1 - s := by linarith
  have heq : ellipticEParam s =
      ∫ θ in (0 : ℝ)..π / 2, (1 + √(-s) ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ellipticEParam_def]
    refine integral_congr fun θ _ ↦ ?_
    rw [hsq]
    congr 1
    ring
  rw [heq, integral_one_add_mul_sin_sq_rpow_half_eq_mul_legendreEc, h1s]

/-- Imaginary-modulus specialization of `ellipticKParam` at `-c²`. -/
theorem ellipticKParam_neg_sq (c : ℝ) :
    ellipticKParam (-(c ^ 2)) = legendreK (c / √(1 + c ^ 2)) / √(1 + c ^ 2) := by
  have heq : ellipticKParam (-(c ^ 2)) =
      ∫ θ in (0 : ℝ)..π / 2, (1 + c ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [ellipticKParam_def]
    refine integral_congr fun θ _ ↦ ?_
    congr 1
    ring
  rw [heq, integral_one_add_mul_sin_sq_rpow_neg_half_eq_legendreK_div_sqrt]

/-- Imaginary-modulus specialization of `ellipticEParam` at `-c²`. -/
theorem ellipticEParam_neg_sq (c : ℝ) :
    ellipticEParam (-(c ^ 2)) = √(1 + c ^ 2) * legendreEc (c / √(1 + c ^ 2)) := by
  have heq : ellipticEParam (-(c ^ 2)) =
      ∫ θ in (0 : ℝ)..π / 2, (1 + c ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ellipticEParam_def]
    refine integral_congr fun θ _ ↦ ?_
    congr 1
    ring
  rw [heq, integral_one_add_mul_sin_sq_rpow_half_eq_mul_legendreEc]

/-! ### Jacobi algebraic `[0, 1]` representations -/

private lemma one_sub_mul_sq_pos_of_mem_Icc {s t : ℝ} (hs : s < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - s * t ^ 2 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg t), sq_nonneg t]

/-- For every `s < 1`, the Jacobi algebraic integrand `1 / (√(1 - t²) √(1 - s t²))` of the first
kind is interval integrable on `0..1`. -/
theorem intervalIntegrable_jacobiK_integrand {s : ℝ} (hs : s < 1) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / (√(1 - t ^ 2) * √(1 - s * t ^ 2))) volume 0 1 := by
  have hsin := (intervalIntegrable_comp_sin_iff (E := ℝ) (a := 0) (b := π / 2)
    (by simp [pi_div_two_pos.le]) (abs_of_pos pi_div_two_pos).le
    (fun t : ℝ ↦ (1 - s * t ^ 2) ^ (-1 / 2 : ℝ))).mp
      (intervalIntegrable_one_sub_mul_sin_sq_rpow hs (-1 / 2) 0 (π / 2))
  simp only [sin_zero, sin_pi_div_two, smul_eq_mul] at hsin
  refine hsin.congr fun t ht ↦ ?_
  rw [uIoc_of_le zero_le_one] at ht
  have hpos : 0 < 1 - s * t ^ 2 := one_sub_mul_sq_pos_of_mem_Icc hs (Ioc_subset_Icc_self ht)
  rw [← inv_sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg hpos.le,
    ← sqrt_eq_rpow, ← mul_inv, one_div]

/-- For `s ≤ 1`, the Jacobi algebraic integrand `√(1 - s t²) / √(1 - t²)` of the second kind is
interval integrable on `0..1`. -/
theorem intervalIntegrable_jacobiE_integrand {s : ℝ} (hs : s ≤ 1) :
    IntervalIntegrable (fun t : ℝ ↦ √(1 - s * t ^ 2) / √(1 - t ^ 2)) volume 0 1 := by
  have hsin := (intervalIntegrable_comp_sin_iff (E := ℝ) (a := 0) (b := π / 2)
    (by simp [pi_div_two_pos.le]) (abs_of_pos pi_div_two_pos).le
    (fun t : ℝ ↦ (1 - s * t ^ 2) ^ (1 / 2 : ℝ))).mp
      ((continuous_ellipticEParam_integrand s).intervalIntegrable 0 (π / 2))
  simp only [sin_zero, sin_pi_div_two, smul_eq_mul] at hsin
  refine hsin.congr fun t ht ↦ ?_
  rw [uIoc_of_le (zero_le_one' ℝ)] at ht
  have hrad : 0 ≤ 1 - s * t ^ 2 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg t), sq_nonneg t]
  have hsqrt : (1 - s * t ^ 2) ^ (1 / 2 : ℝ) = √(1 - s * t ^ 2) := by
    have h := rpow_div_two_eq_sqrt 1 hrad
    norm_num at h
    exact h
  rw [← inv_sqrt_eq_rpow, hsqrt, mul_comm, div_eq_mul_inv]

/-- **Jacobi algebraic representation of `ellipticKParam`**: for all `s < 1`,
`ellipticKParam s = ∫₀¹ 1 / (√(1 - t²) √(1 - s t²)) dt`. -/
theorem ellipticKParam_eq_jacobi_integral {s : ℝ} (hs : s < 1) :
    ellipticKParam s = ∫ t in (0 : ℝ)..1, 1 / (√(1 - t ^ 2) * √(1 - s * t ^ 2)) := by
  rw [ellipticKParam_def, integral_comp_sin_eq_integral_rpow (E := ℝ) (a := 0) (b := π / 2)
    (by simp [pi_div_two_pos.le]) (abs_of_pos pi_div_two_pos).le
    (fun t : ℝ ↦ (1 - s * t ^ 2) ^ (-1 / 2 : ℝ)), sin_zero, sin_pi_div_two]
  simp only [smul_eq_mul]
  refine integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hpos : 0 < 1 - s * t ^ 2 := one_sub_mul_sq_pos_of_mem_Icc hs ht
  rw [← inv_sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg hpos.le,
    ← sqrt_eq_rpow, ← mul_inv, one_div]

/-- **Jacobi algebraic representation of `ellipticEParam`**: for all `s ≤ 1`,
`ellipticEParam s = ∫₀¹ √(1 - s t²) / √(1 - t²) dt`. -/
theorem ellipticEParam_eq_jacobi_integral {s : ℝ} (hs : s ≤ 1) :
    ellipticEParam s = ∫ t in (0 : ℝ)..1, √(1 - s * t ^ 2) / √(1 - t ^ 2) := by
  rw [ellipticEParam_def, integral_comp_sin_eq_integral_rpow (E := ℝ) (a := 0) (b := π / 2)
    (by simp [pi_div_two_pos.le]) (abs_of_pos pi_div_two_pos).le
    (fun t : ℝ ↦ (1 - s * t ^ 2) ^ (1 / 2 : ℝ)), sin_zero, sin_pi_div_two]
  simp only [smul_eq_mul]
  refine integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (zero_le_one' ℝ)] at ht
  have hrad : 0 ≤ 1 - s * t ^ 2 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg t), sq_nonneg t]
  have hsqrt : (1 - s * t ^ 2) ^ (1 / 2 : ℝ) = √(1 - s * t ^ 2) := by
    have h := rpow_div_two_eq_sqrt 1 hrad
    norm_num at h
    exact h
  rw [← inv_sqrt_eq_rpow, hsqrt, mul_comm, div_eq_mul_inv]

/-! ### Monotonicity and regime comparison on `(-∞, 1)` -/

/-- `ellipticKParam` is strictly increasing on `(-∞, 1)`. -/
theorem strictMonoOn_ellipticKParam : StrictMonoOn ellipticKParam (Iio 1) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rw [ellipticKParam_def, ellipticKParam_def]
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_div_two_pos
    (continuous_one_sub_mul_sin_sq_rpow hs₁ _).continuousOn
    (continuous_one_sub_mul_sin_sq_rpow hs₂ _).continuousOn ?_ ?_
  · intro θ _
    exact rpow_le_rpow_of_nonpos (one_sub_mul_sin_sq_pos hs₂ θ)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hs₁₂.le (sq_nonneg _)) 1) (by norm_num)
  · have hsin : 0 < sin (π / 4) ^ 2 := sq_pos_of_pos (sin_pi_div_pos (by norm_num))
    refine ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
    exact rpow_lt_rpow_of_neg (one_sub_mul_sin_sq_pos hs₂ (π / 4))
      (sub_lt_sub_left (mul_lt_mul_of_pos_right hs₁₂ hsin) 1) (by norm_num)

/-- `ellipticEParam` is strictly decreasing on `(-∞, 1)`. -/
theorem strictAntiOn_ellipticEParam : StrictAntiOn ellipticEParam (Iio 1) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rw [ellipticEParam_def, ellipticEParam_def]
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_div_two_pos
    (continuous_one_sub_mul_sin_sq_rpow hs₂ _).continuousOn
    (continuous_one_sub_mul_sin_sq_rpow hs₁ _).continuousOn ?_ ?_
  · intro θ _
    exact rpow_le_rpow (one_sub_mul_sin_sq_pos hs₂ θ).le
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hs₁₂.le (sq_nonneg _)) 1) (by norm_num)
  · have hsin : 0 < sin (π / 4) ^ 2 := sq_pos_of_pos (sin_pi_div_pos (by norm_num))
    refine ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
    exact rpow_lt_rpow (one_sub_mul_sin_sq_pos hs₂ (π / 4)).le
      (sub_lt_sub_left (mul_lt_mul_of_pos_right hs₁₂ hsin) 1) (by norm_num)

/-- In the imaginary-modulus regime `s < 0`, `ellipticKParam s < π / 2`. -/
theorem ellipticKParam_lt_pi_div_two_of_neg {s : ℝ} (hs : s < 0) :
    ellipticKParam s < π / 2 := by
  simpa only [ellipticKParam_zero] using
    strictMonoOn_ellipticKParam (hs.trans zero_lt_one) zero_lt_one hs

/-- In the standard positive-parameter regime `0 < s < 1`, `π / 2 < ellipticKParam s`. -/
theorem pi_div_two_lt_ellipticKParam_of_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    π / 2 < ellipticKParam s := by
  simpa only [ellipticKParam_zero] using strictMonoOn_ellipticKParam zero_lt_one hs₁ hs₀

/-- In the imaginary-modulus regime `s < 0`, `π / 2 < ellipticEParam s`. -/
theorem pi_div_two_lt_ellipticEParam_of_neg {s : ℝ} (hs : s < 0) :
    π / 2 < ellipticEParam s := by
  simpa only [ellipticEParam_zero] using
    strictAntiOn_ellipticEParam (hs.trans zero_lt_one) zero_lt_one hs

/-- In the standard positive-parameter regime `0 < s < 1`, `ellipticEParam s < π / 2`. -/
theorem ellipticEParam_lt_pi_div_two_of_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ellipticEParam s < π / 2 := by
  simpa only [ellipticEParam_zero] using strictAntiOn_ellipticEParam zero_lt_one hs₁ hs₀

/-- For `s < 0`, `ellipticKParam s < ellipticEParam s`. -/
theorem ellipticKParam_lt_ellipticEParam_of_neg {s : ℝ} (hs : s < 0) :
    ellipticKParam s < ellipticEParam s :=
  (ellipticKParam_lt_pi_div_two_of_neg hs).trans (pi_div_two_lt_ellipticEParam_of_neg hs)

/-- For `0 < s < 1`, `ellipticEParam s < ellipticKParam s`. -/
theorem ellipticEParam_lt_ellipticKParam_of_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ellipticEParam s < ellipticKParam s :=
  (ellipticEParam_lt_pi_div_two_of_pos hs₀ hs₁).trans (pi_div_two_lt_ellipticKParam_of_pos hs₀ hs₁)

/-! ### Trigonometric `sin² θ` and `sin⁴ θ` moments and parameter derivatives -/

private lemma integral_deriv_sin_mul_cos_mul_rpow_eq_zero {s : ℝ} (hs : s < 1) (p : ℝ) :
    (∫ θ in (0 : ℝ)..π / 2,
      ((cos θ ^ 2 - sin θ ^ 2) * (1 - s * sin θ ^ 2) ^ p -
        2 * p * s * sin θ ^ 2 * cos θ ^ 2 * (1 - s * sin θ ^ 2) ^ (p - 1))) = 0 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun θ ↦ sin θ * cos θ * (1 - s * sin θ ^ 2) ^ p)
        ((cos θ ^ 2 - sin θ ^ 2) * (1 - s * sin θ ^ 2) ^ p -
          2 * p * s * sin θ ^ 2 * cos θ ^ 2 * (1 - s * sin θ ^ 2) ^ (p - 1)) θ := by
    intro θ _
    have hsc : HasDerivAt (fun θ ↦ sin θ * cos θ) (cos θ ^ 2 - sin θ ^ 2) θ := by
      convert (hasDerivAt_sin θ).mul (hasDerivAt_cos θ) using 1
      ring
    have hinner : HasDerivAt (fun θ ↦ 1 - s * sin θ ^ 2) (-(2 * s * sin θ * cos θ)) θ := by
      convert (((hasDerivAt_sin θ).pow 2).const_mul s).const_sub 1 using 1
      push_cast
      ring
    have hrpow : HasDerivAt (fun θ ↦ (1 - s * sin θ ^ 2) ^ p)
        (-(2 * p * s * sin θ * cos θ * (1 - s * sin θ ^ 2) ^ (p - 1))) θ :=
      (hinner.rpow_const (Or.inl (one_sub_mul_sin_sq_pos hs θ).ne')).congr_deriv (by ring)
    exact (hsc.mul hrpow).congr_deriv (by ring)
  have hcont : Continuous fun θ : ℝ ↦
      (cos θ ^ 2 - sin θ ^ 2) * (1 - s * sin θ ^ 2) ^ p -
        2 * p * s * sin θ ^ 2 * cos θ ^ 2 * (1 - s * sin θ ^ 2) ^ (p - 1) :=
    ((by fun_prop : Continuous fun θ : ℝ ↦ cos θ ^ 2 - sin θ ^ 2).mul
      (continuous_one_sub_mul_sin_sq_rpow hs p)).sub
      ((by fun_prop : Continuous fun θ : ℝ ↦ 2 * p * s * sin θ ^ 2 * cos θ ^ 2).mul
        (continuous_one_sub_mul_sin_sq_rpow hs (p - 1)))
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp

/-- **Quadratic trigonometric moment identity** on `(-∞, 1)` (division-free form):
`s * ∫₀^{π/2} sin² θ (1 - s sin² θ)^(-1/2) dθ = ellipticKParam s - ellipticEParam s`. -/
theorem mul_integral_sin_sq_mul_rpow_neg_half {s : ℝ} (hs : s < 1) :
    s * (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) =
      ellipticKParam s - ellipticEParam s := by
  rw [ellipticKParam_def, ellipticEParam_def, ← intervalIntegral.integral_const_mul,
    ← integral_sub (intervalIntegrable_one_sub_mul_sin_sq_rpow hs (-1 / 2) 0 (π / 2))
      (intervalIntegrable_one_sub_mul_sin_sq_rpow hs (1 / 2) 0 (π / 2))]
  refine integral_congr fun θ _ ↦ ?_
  have hΔ := one_sub_mul_sin_sq_pos hs θ
  have hsplit : (1 - s * sin θ ^ 2) ^ (1 / 2 : ℝ) =
      (1 - s * sin θ ^ 2) * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [← rpow_one_add' hΔ.le (by norm_num)]
    norm_num
  rw [hsplit]
  ring

/-- **Quadratic trigonometric moment evaluation** for `s < 1` and `s ≠ 0`:
`∫₀^{π/2} sin² θ (1 - s sin² θ)^(-1/2) dθ = (ellipticKParam s - ellipticEParam s) / s`. -/
theorem integral_sin_sq_mul_rpow_neg_half {s : ℝ} (hs : s < 1) (hs₀ : s ≠ 0) :
    (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) =
      (ellipticKParam s - ellipticEParam s) / s := by
  rw [eq_div_iff hs₀, mul_comm]
  exact mul_integral_sin_sq_mul_rpow_neg_half hs

/-- **Quartic trigonometric moment recurrence** on `(-∞, 1)` (division-free form):
`3 s ∫₀^{π/2} sin⁴ θ (1 - s sin² θ)^(-1/2) dθ =
  (2 + 2 s) ∫₀^{π/2} sin² θ (1 - s sin² θ)^(-1/2) dθ - ellipticKParam s`. -/
theorem three_mul_integral_sin_pow_four_mul_rpow_neg_half {s : ℝ} (hs : s < 1) :
    3 * s * (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 4 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) =
      (2 + 2 * s) * (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) -
        ellipticKParam s := by
  have hzero := integral_deriv_sin_mul_cos_mul_rpow_eq_zero hs (1 / 2)
  have hint0 := intervalIntegrable_one_sub_mul_sin_sq_rpow hs (-1 / 2) 0 (π / 2)
  have hint2 : IntervalIntegrable
      (fun θ : ℝ ↦ sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) volume 0 (π / 2) :=
    ((continuous_sin.pow 2).mul (continuous_one_sub_mul_sin_sq_rpow hs (-1 / 2))).intervalIntegrable
      0 (π / 2)
  have hint4 : IntervalIntegrable
      (fun θ : ℝ ↦ sin θ ^ 4 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) volume 0 (π / 2) :=
    ((continuous_sin.pow 4).mul (continuous_one_sub_mul_sin_sq_rpow hs (-1 / 2))).intervalIntegrable
      0 (π / 2)
  have hcongr : (∫ θ in (0 : ℝ)..π / 2,
      ((cos θ ^ 2 - sin θ ^ 2) * (1 - s * sin θ ^ 2) ^ (1 / 2 : ℝ) -
        2 * (1 / 2 : ℝ) * s * sin θ ^ 2 * cos θ ^ 2 *
          (1 - s * sin θ ^ 2) ^ ((1 / 2 : ℝ) - 1))) =
      ellipticKParam s -
        (2 + 2 * s) * (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) +
        3 * s * (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 4 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) := by
    rw [ellipticKParam_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← integral_sub hint0 (hint2.const_mul _),
      ← integral_add (hint0.sub (hint2.const_mul _)) (hint4.const_mul _)]
    refine integral_congr fun θ _ ↦ ?_
    have hΔ := one_sub_mul_sin_sq_pos hs θ
    have hsplit : (1 - s * sin θ ^ 2) ^ (1 / 2 : ℝ) =
        (1 - s * sin θ ^ 2) * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [← rpow_one_add' hΔ.le (by norm_num)]
      norm_num
    rw [hsplit, show ((1 / 2 : ℝ) - 1) = -1 / 2 by norm_num, cos_sq']
    ring
  linarith

/-- **Quartic trigonometric moment closed form** for `s < 1` and `s ≠ 0`:
`∫₀^{π/2} sin⁴ θ (1 - s sin² θ)^(-1/2) dθ =
  ((2 + s) ellipticKParam s - (2 + 2 s) ellipticEParam s) / (3 s²)`. -/
theorem integral_sin_pow_four_mul_rpow_neg_half {s : ℝ} (hs : s < 1) (hs₀ : s ≠ 0) :
    (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 4 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) =
      ((2 + s) * ellipticKParam s - (2 + 2 * s) * ellipticEParam s) / (3 * s ^ 2) := by
  have h4 := three_mul_integral_sin_pow_four_mul_rpow_neg_half hs
  rw [integral_sin_sq_mul_rpow_neg_half hs hs₀] at h4
  have h3s : 3 * s ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs₀)
  rw [eq_div_iff h3s]
  have h4' : (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 4 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) *
        (3 * s ^ 2) =
      s * ((2 + 2 * s) * ((ellipticKParam s - ellipticEParam s) / s) - ellipticKParam s) := by
    linear_combination s * h4
  rw [h4']
  field_simp
  ring

private lemma isOpen_fst_lt_one : IsOpen {z : ℝ × ℝ | z.1 < 1} :=
  isOpen_lt continuous_fst continuous_const

private lemma hasDerivAt_integral_one_sub_mul_sin_sq_rpow {s : ℝ} (hs : s < 1) (p a b : ℝ) :
    HasDerivAt (fun s ↦ ∫ θ in a..b, (1 - s * sin θ ^ 2) ^ p)
      (∫ θ in a..b, -(p * sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (p - 1))) s := by
  have hG : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ (1 - z.1 * sin z.2 ^ 2) ^ p)
      {z : ℝ × ℝ | z.1 < 1} :=
    (by fun_prop : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ 1 - z.1 * sin z.2 ^ 2).contDiffOn
      |>.rpow_const_of_ne fun z hz ↦ (one_sub_mul_sin_sq_pos hz z.2).ne'
  have hsub : {s} ×ˢ uIcc a b ⊆ {z : ℝ × ℝ | z.1 < 1} := fun z hz ↦ by
    simpa [mem_singleton_iff.mp hz.1] using hs
  obtain ⟨-, h⟩ := hasDerivAt_intervalIntegral_of_contDiffOn isOpen_fst_lt_one hG hsub
  refine h.congr_deriv (integral_congr fun θ _ ↦ ?_)
  have hz : (s, θ) ∈ {z : ℝ × ℝ | z.1 < 1} := hs
  have hGz := ((hG.differentiableOn one_ne_zero _ hz).differentiableAt
    (isOpen_fst_lt_one.mem_nhds hz)).hasFDerivAt
  have hd := hGz.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s θ))
  have hpt : HasDerivAt (fun s ↦ (1 - s * sin θ ^ 2) ^ p)
      (-(p * sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (p - 1))) s :=
    ((((hasDerivAt_id s).mul_const (sin θ ^ 2)).const_sub 1).rpow_const
      (Or.inl (one_sub_mul_sin_sq_pos hs θ).ne')).congr_deriv (by simp only [id_eq]; ring)
  exact hd.unique hpt

/-- Integral form of the derivative of `ellipticKParam` at any `s < 1`:
`𝒦'(s) = (1 / 2) ∫₀^{π/2} sin² θ (1 - s sin² θ)^(-3/2) dθ`. -/
theorem hasDerivAt_ellipticKParam_integral {s : ℝ} (hs : s < 1) :
    HasDerivAt ellipticKParam
      ((1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-3 / 2 : ℝ)) s := by
  rw [funext ellipticKParam_def]
  refine (hasDerivAt_integral_one_sub_mul_sin_sq_rpow hs (-1 / 2) 0 (π / 2)).congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun θ _ ↦ ?_
  rw [show (-1 / 2 - 1 : ℝ) = -3 / 2 by norm_num]
  ring

/-- Integral form of the derivative of `ellipticEParam` at any `s < 1`:
`ℰ'(s) = -(1 / 2) ∫₀^{π/2} sin² θ (1 - s sin² θ)^(-1/2) dθ`. -/
theorem hasDerivAt_ellipticEParam_integral {s : ℝ} (hs : s < 1) :
    HasDerivAt ellipticEParam
      (-(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) s := by
  rw [funext ellipticEParam_def]
  refine (hasDerivAt_integral_one_sub_mul_sin_sq_rpow hs (1 / 2) 0 (π / 2)).congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun θ _ ↦ ?_
  rw [show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num]
  ring

/-- Closed-form derivative of `ellipticKParam` at any nonzero `s < 1`:
`𝒦'(s) = (ellipticEParam s - (1 - s) ellipticKParam s) / (2 s (1 - s))`. -/
theorem hasDerivAt_ellipticKParam {s : ℝ} (hs : s < 1) (hs₀ : s ≠ 0) :
    HasDerivAt ellipticKParam
      ((ellipticEParam s - (1 - s) * ellipticKParam s) / (2 * s * (1 - s))) s := by
  have hzero := integral_deriv_sin_mul_cos_mul_rpow_eq_zero hs (-1 / 2)
  have hintE := intervalIntegrable_one_sub_mul_sin_sq_rpow hs (1 / 2) 0 (π / 2)
  have hintK := intervalIntegrable_one_sub_mul_sin_sq_rpow hs (-1 / 2) 0 (π / 2)
  have hint3 : IntervalIntegrable
      (fun θ : ℝ ↦ sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-3 / 2 : ℝ)) volume 0 (π / 2) :=
    ((continuous_sin.pow 2).mul (continuous_one_sub_mul_sin_sq_rpow hs (-3 / 2))).intervalIntegrable
      0 (π / 2)
  have hrel : s * (1 - s) *
        (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-3 / 2 : ℝ)) =
      ellipticEParam s - (1 - s) * ellipticKParam s := by
    have hmul : s * (∫ θ in (0 : ℝ)..π / 2,
        ((cos θ ^ 2 - sin θ ^ 2) * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ) -
          2 * (-1 / 2 : ℝ) * s * sin θ ^ 2 * cos θ ^ 2 *
            (1 - s * sin θ ^ 2) ^ ((-1 / 2 : ℝ) - 1))) = 0 := by
      rw [hzero, mul_zero]
    have hcongr : s * (∫ θ in (0 : ℝ)..π / 2,
        ((cos θ ^ 2 - sin θ ^ 2) * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ) -
          2 * (-1 / 2 : ℝ) * s * sin θ ^ 2 * cos θ ^ 2 *
            (1 - s * sin θ ^ 2) ^ ((-1 / 2 : ℝ) - 1))) =
        ellipticEParam s - (1 - s) * ellipticKParam s -
          s * (1 - s) *
            (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-3 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul, ellipticEParam_def, ellipticKParam_def,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← integral_sub hintE (hintK.const_mul _),
        ← integral_sub (hintE.sub (hintK.const_mul _)) (hint3.const_mul _)]
      refine integral_congr fun θ _ ↦ ?_
      have hΔ := one_sub_mul_sin_sq_pos hs θ
      have h1 : (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ) =
          (1 - s * sin θ ^ 2) * (1 - s * sin θ ^ 2) ^ (-3 / 2 : ℝ) := by
        rw [← rpow_one_add' hΔ.le (by norm_num)]
        norm_num
      have h2 : (1 - s * sin θ ^ 2) ^ (1 / 2 : ℝ) =
          (1 - s * sin θ ^ 2) * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
        rw [← rpow_one_add' hΔ.le (by norm_num)]
        norm_num
      rw [h2, h1, show ((-1 / 2 : ℝ) - 1) = -3 / 2 by norm_num, cos_sq']
      ring
    linarith
  refine (hasDerivAt_ellipticKParam_integral hs).congr_deriv ?_
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
  have h2s : 2 * s * (1 - s) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hs₀) h1s
  rw [eq_div_iff h2s]
  linear_combination hrel

/-- Closed-form derivative of `ellipticEParam` at any nonzero `s < 1`:
`ℰ'(s) = (ellipticEParam s - ellipticKParam s) / (2 s)`. -/
theorem hasDerivAt_ellipticEParam {s : ℝ} (hs : s < 1) (hs₀ : s ≠ 0) :
    HasDerivAt ellipticEParam ((ellipticEParam s - ellipticKParam s) / (2 * s)) s := by
  refine (hasDerivAt_ellipticEParam_integral hs).congr_deriv ?_
  rw [integral_sin_sq_mul_rpow_neg_half hs hs₀]
  field_simp
  ring

private lemma integral_sin_sq_zero_pi_div_two :
    (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2) = π / 4 := by
  have h := integral_sin_pow_even_eq_ascPochhammer 1
  simp only [mul_one, ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one,
    Nat.factorial_one, Nat.cast_one, Nat.cast_zero, add_zero, div_one] at h
  linarith

/-- At `s = 0`, `ellipticKParam` has derivative `π / 8`. -/
theorem hasDerivAt_ellipticKParam_zero : HasDerivAt ellipticKParam (π / 8) 0 := by
  refine (hasDerivAt_ellipticKParam_integral zero_lt_one).congr_deriv ?_
  simp only [zero_mul, sub_zero, one_rpow, mul_one, integral_sin_sq_zero_pi_div_two]
  ring

/-- At `s = 0`, `ellipticEParam` has derivative `-π / 8`. -/
theorem hasDerivAt_ellipticEParam_zero : HasDerivAt ellipticEParam (-(π / 8)) 0 := by
  refine (hasDerivAt_ellipticEParam_integral zero_lt_one).congr_deriv ?_
  simp only [zero_mul, sub_zero, one_rpow, mul_one, integral_sin_sq_zero_pi_div_two]
  ring

/-- `ellipticKParam` is differentiable on `(-∞, 1)`. -/
theorem differentiableOn_ellipticKParam : DifferentiableOn ℝ ellipticKParam (Iio 1) :=
  fun _ hs ↦ (hasDerivAt_ellipticKParam_integral hs).differentiableAt.differentiableWithinAt

/-- `ellipticEParam` is differentiable on `(-∞, 1)`. -/
theorem differentiableOn_ellipticEParam : DifferentiableOn ℝ ellipticEParam (Iio 1) :=
  fun _ hs ↦ (hasDerivAt_ellipticEParam_integral hs).differentiableAt.differentiableWithinAt

/-- `ellipticKParam` is continuous on `(-∞, 1)`. -/
theorem continuousOn_ellipticKParam : ContinuousOn ellipticKParam (Iio 1) :=
  differentiableOn_ellipticKParam.continuousOn

/-- `ellipticEParam` is continuous on all of `ℝ` (including at the endpoint `s = 1`). -/
theorem continuous_ellipticEParam : Continuous ellipticEParam := by
  rw [funext ellipticEParam_def]
  exact continuous_parametric_intervalIntegral_of_continuous'
    ((by fun_prop : Continuous fun z : ℝ × ℝ ↦ 1 - z.1 * sin z.2 ^ 2).rpow_const
      fun _ ↦ Or.inr (by norm_num)) 0 (π / 2)

/-- `ellipticEParam` is continuous on `(-∞, 1)`. -/
theorem continuousOn_ellipticEParam : ContinuousOn ellipticEParam (Iio 1) :=
  continuous_ellipticEParam.continuousOn

/-! ### Symmetric quartic moment integrals `quarticMoment m γ` (`-1 < γ`) -/

/-- **Symmetric quartic moment integral**:
`quarticMoment m γ = ∫₀¹ t^m / √(1 - t² + (γ / 2)(1 - t⁴)) dt`, convergent for every `m : ℕ` and
`-1 < γ`. -/
def quarticMoment (m : ℕ) (γ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ m / √(1 - t ^ 2 + γ / 2 * (1 - t ^ 4))

/-- Definitional unit-interval integral formula for `quarticMoment m γ`. -/
theorem quarticMoment_def (m : ℕ) (γ : ℝ) :
    quarticMoment m γ = ∫ t in (0 : ℝ)..1, t ^ m / √(1 - t ^ 2 + γ / 2 * (1 - t ^ 4)) := (rfl)

/-- For `-1 < γ`, the transformed elliptic parameter `s = -γ / (2 + γ)` satisfies `s < 1`. -/
theorem neg_div_two_add_lt_one {γ : ℝ} (hγ : -1 < γ) : -γ / (2 + γ) < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

private lemma one_add_half_mul_one_add_sq_pos {γ t : ℝ} (hγ : -1 < γ) (ht2 : t ^ 2 ≤ 1) :
    0 < 1 + γ / 2 * (1 + t ^ 2) := by
  rcases le_or_gt 0 γ with hγ0 | hγ0
  · nlinarith [sq_nonneg t]
  · nlinarith [sq_nonneg t]

private lemma quarticMoment_integrand_eq_rpow_mul (m : ℕ) {γ t : ℝ} (hγ : -1 < γ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    t ^ m / √(1 - t ^ 2 + γ / 2 * (1 - t ^ 4)) =
      (1 - t ^ 2) ^ (-1 / 2 : ℝ) *
        (t ^ m * (1 + γ / 2 * (1 + t ^ 2)) ^ (-1 / 2 : ℝ)) := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have h1t : 0 ≤ 1 - t ^ 2 := by linarith
  have hfac : 1 - t ^ 2 + γ / 2 * (1 - t ^ 4) =
      (1 - t ^ 2) * (1 + γ / 2 * (1 + t ^ 2)) := by ring
  have hQ : 0 < 1 + γ / 2 * (1 + t ^ 2) := one_add_half_mul_one_add_sq_pos hγ ht2
  rw [hfac, sqrt_mul h1t, ← inv_sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    rpow_neg hQ.le, ← sqrt_eq_rpow]
  field_simp

private lemma continuous_quarticMoment_trig_integrand (m : ℕ) {γ : ℝ} (hγ : -1 < γ) :
    Continuous fun θ : ℝ ↦ sin θ ^ m * (1 + γ / 2 * (1 + sin θ ^ 2)) ^ (-1 / 2 : ℝ) :=
  (continuous_sin.pow m).mul <|
    Continuous.rpow_const (by fun_prop) fun θ ↦
      Or.inl (one_add_half_mul_one_add_sq_pos hγ (sin_sq_le_one θ)).ne'

/-- For every `m : ℕ` and `-1 < γ`, the quartic moment integrand
`t ↦ t ^ m / √(1 - t ^ 2 + γ / 2 * (1 - t ^ 4))` is interval integrable on `0..1`. -/
theorem intervalIntegrable_quarticMoment_integrand (m : ℕ) {γ : ℝ} (hγ : -1 < γ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ m / √(1 - t ^ 2 + γ / 2 * (1 - t ^ 4))) volume 0 1 := by
  have hsin := (intervalIntegrable_comp_sin_iff (E := ℝ) (a := 0) (b := π / 2)
    (by simp [pi_div_two_pos.le]) (abs_of_pos pi_div_two_pos).le
    (fun t : ℝ ↦ t ^ m * (1 + γ / 2 * (1 + t ^ 2)) ^ (-1 / 2 : ℝ))).mp
      ((continuous_quarticMoment_trig_integrand m hγ).intervalIntegrable 0 (π / 2))
  simp only [sin_zero, sin_pi_div_two, smul_eq_mul] at hsin
  refine hsin.congr fun t ht ↦ ?_
  rw [uIoc_of_le (zero_le_one' ℝ)] at ht
  exact (quarticMoment_integrand_eq_rpow_mul m hγ (Ioc_subset_Icc_self ht)).symm

/-- Unfactored trigonometric representation of `quarticMoment m γ` on `0..π / 2`: for `-1 < γ`,
`quarticMoment m γ = ∫₀^{π/2} sin^m θ (1 + (γ / 2)(1 + sin² θ))^(-1/2) dθ`. -/
theorem quarticMoment_eq_unfactored_trig_integral (m : ℕ) {γ : ℝ} (hγ : -1 < γ) :
    quarticMoment m γ =
      ∫ θ in (0 : ℝ)..π / 2, sin θ ^ m * (1 + γ / 2 * (1 + sin θ ^ 2)) ^ (-1 / 2 : ℝ) := by
  rw [quarticMoment_def, integral_comp_sin_eq_integral_rpow (E := ℝ) (a := 0) (b := π / 2)
    (by simp [pi_div_two_pos.le]) (abs_of_pos pi_div_two_pos).le
    (fun t : ℝ ↦ t ^ m * (1 + γ / 2 * (1 + t ^ 2)) ^ (-1 / 2 : ℝ)), sin_zero, sin_pi_div_two]
  simp only [smul_eq_mul]
  refine integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (zero_le_one' ℝ)] at ht
  exact quarticMoment_integrand_eq_rpow_mul m hγ ht

/-- **Standard trigonometric representation of `quarticMoment m γ`**: for every `m : ℕ` and
`-1 < γ`,
`quarticMoment m γ = (2 / √(4 + 2 γ)) ∫₀^{π/2} sin^m θ (1 - (-γ / (2 + γ)) sin² θ)^(-1/2) dθ`. -/
theorem quarticMoment_eq_trig_integral (m : ℕ) {γ : ℝ} (hγ : -1 < γ) :
    quarticMoment m γ =
      2 / √(4 + 2 * γ) *
        ∫ θ in (0 : ℝ)..π / 2, sin θ ^ m * (1 - (-γ / (2 + γ)) * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
  have h2γ : 0 < 2 + γ := by linarith
  have h4γ : 0 < 4 + 2 * γ := by linarith
  have hs : -γ / (2 + γ) < 1 := neg_div_two_add_lt_one hγ
  rw [quarticMoment_eq_unfactored_trig_integral m hγ, ← intervalIntegral.integral_const_mul]
  refine integral_congr fun θ _ ↦ ?_
  have hrad : 0 ≤ 1 - (-γ / (2 + γ)) * sin θ ^ 2 := (one_sub_mul_sin_sq_pos hs θ).le
  have hfac : 1 + γ / 2 * (1 + sin θ ^ 2) =
      ((4 + 2 * γ) / 4) * (1 - (-γ / (2 + γ)) * sin θ ^ 2) := by
    field_simp
    ring
  have hscale : ((4 + 2 * γ) / 4) ^ (-1 / 2 : ℝ) = 2 / √(4 + 2 * γ) := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    rw [← inv_sqrt_eq_rpow, sqrt_div h4γ.le, h4, inv_div]
  rw [hfac, mul_rpow (by positivity) hrad, hscale]
  ring

/-- For every `m : ℕ` and `-1 < γ`, `quarticMoment m γ` is strictly positive. -/
theorem quarticMoment_pos (m : ℕ) {γ : ℝ} (hγ : -1 < γ) : 0 < quarticMoment m γ := by
  rw [quarticMoment_eq_unfactored_trig_integral m hγ]
  refine intervalIntegral.integral_pos pi_div_two_pos
    (continuous_quarticMoment_trig_integrand m hγ).continuousOn ?_ ?_
  · intro θ hθ
    have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos])
    exact mul_nonneg (pow_nonneg hsin m)
      (rpow_nonneg (one_add_half_mul_one_add_sq_pos hγ (sin_sq_le_one θ)).le _)
  · refine ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
    exact mul_pos (pow_pos (sin_pi_div_pos (by norm_num)) m)
      (rpow_pos_of_pos (one_add_half_mul_one_add_sq_pos hγ (sin_sq_le_one (π / 4))) _)

/-- For every `m : ℕ`, `quarticMoment m` is continuous on `(-1, ∞)`. -/
theorem continuousOn_quarticMoment (m : ℕ) : ContinuousOn (quarticMoment m) (Ioi (-1)) := by
  intro γ hγ
  have hU : IsOpen {z : ℝ × ℝ | -1 < z.1} := isOpen_lt continuous_const continuous_fst
  have hG : ContDiffOn ℝ 1
      (fun z : ℝ × ℝ ↦ sin z.2 ^ m * (1 + z.1 / 2 * (1 + sin z.2 ^ 2)) ^ (-1 / 2 : ℝ))
      {z : ℝ × ℝ | -1 < z.1} :=
    (by fun_prop : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ sin z.2 ^ m).contDiffOn.mul
      ((by fun_prop : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ 1 + z.1 / 2 * (1 + sin z.2 ^ 2)).contDiffOn
        |>.rpow_const_of_ne fun z hz ↦ (one_add_half_mul_one_add_sq_pos hz (sin_sq_le_one z.2)).ne')
  have hsub : {γ} ×ˢ uIcc (0 : ℝ) (π / 2) ⊆ {z : ℝ × ℝ | -1 < z.1} := fun z hz ↦ by
    simpa [mem_singleton_iff.mp hz.1] using hγ
  have hcont : ContinuousAt
      (fun x : ℝ ↦ ∫ θ in (0 : ℝ)..π / 2,
        sin θ ^ m * (1 + x / 2 * (1 + sin θ ^ 2)) ^ (-1 / 2 : ℝ)) γ :=
    (hasDerivAt_intervalIntegral_of_contDiffOn hU hG hsub).2.continuousAt
  refine (hcont.congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hγ] with x hx
  exact (quarticMoment_eq_unfactored_trig_integral m hx).symm

/-- For every `m : ℕ`, `quarticMoment m` is strictly decreasing on `(-1, ∞)`. -/
theorem strictAntiOn_quarticMoment (m : ℕ) : StrictAntiOn (quarticMoment m) (Ioi (-1)) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hγ₁₂
  rw [quarticMoment_eq_unfactored_trig_integral m hγ₁,
    quarticMoment_eq_unfactored_trig_integral m hγ₂]
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_div_two_pos
    (continuous_quarticMoment_trig_integrand m hγ₂).continuousOn
    (continuous_quarticMoment_trig_integrand m hγ₁).continuousOn ?_ ?_
  · intro θ hθ
    have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos])
    have hQ₁ := one_add_half_mul_one_add_sq_pos hγ₁ (sin_sq_le_one θ)
    have hle : 1 + γ₁ / 2 * (1 + sin θ ^ 2) ≤ 1 + γ₂ / 2 * (1 + sin θ ^ 2) := by
      nlinarith [sq_nonneg (sin θ)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hQ₁ hle (by norm_num))
      (pow_nonneg hsin m)
  · refine ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
    have hsin : 0 < sin (π / 4) ^ m := pow_pos (sin_pi_div_pos (by norm_num)) m
    have hQ₁ := one_add_half_mul_one_add_sq_pos hγ₁ (sin_sq_le_one (π / 4))
    have hlt : 1 + γ₁ / 2 * (1 + sin (π / 4) ^ 2) < 1 + γ₂ / 2 * (1 + sin (π / 4) ^ 2) := by
      nlinarith [sq_nonneg (sin (π / 4))]
    exact mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg hQ₁ hlt (by norm_num)) hsin

/-- At `γ = 0`, `quarticMoment m 0` reduces to the quarter-period sine moment
`∫₀^{π/2} sin^m θ dθ`. -/
theorem quarticMoment_zero_right (m : ℕ) :
    quarticMoment m 0 = ∫ θ in (0 : ℝ)..π / 2, sin θ ^ m := by
  simpa using quarticMoment_eq_unfactored_trig_integral m (by norm_num : (-1 : ℝ) < 0)

/-- Exact evaluation `quarticMoment 0 0 = π / 2`. -/
@[simp, grind =]
theorem quarticMoment_zero_zero : quarticMoment 0 0 = π / 2 := by
  simp [quarticMoment_zero_right]

/-- Exact evaluation `quarticMoment 1 0 = 1`. -/
theorem quarticMoment_one_zero : quarticMoment 1 0 = 1 := by
  simp [quarticMoment_zero_right]

/-- Exact evaluation `quarticMoment 2 0 = π / 4`. -/
@[simp, grind =]
theorem quarticMoment_two_zero : quarticMoment 2 0 = π / 4 := by
  rw [quarticMoment_zero_right, integral_sin_sq_zero_pi_div_two]

/-- Exact evaluation `quarticMoment 4 0 = 3 * π / 16`. -/
@[simp, grind =]
theorem quarticMoment_four_zero : quarticMoment 4 0 = 3 * π / 16 := by
  have h := integral_sin_pow_even_eq_ascPochhammer 2
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial,
    Nat.cast_one, Nat.cast_zero] at h
  rw [quarticMoment_zero_right]
  linarith

/-! ### Closed-form elliptic evaluations and recurrence for `m = 0, 2, 4` -/

/-- **Closed-form evaluation of `quarticMoment 0 γ`** for `-1 < γ`:
`quarticMoment 0 γ = (2 / √(4 + 2 γ)) ellipticKParam (-γ / (2 + γ))`. -/
theorem quarticMoment_zero {γ : ℝ} (hγ : -1 < γ) :
    quarticMoment 0 γ = 2 / √(4 + 2 * γ) * ellipticKParam (-γ / (2 + γ)) := by
  simpa [ellipticKParam_def] using quarticMoment_eq_trig_integral 0 hγ

/-- For `0 ≤ γ` (imaginary-modulus / defocusing regime), `quarticMoment 0 γ` simplifies directly in
terms of Legendre's `K` to `K(√(γ / (2 + 2 γ))) / √(1 + γ)`. -/
theorem quarticMoment_zero_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) :
    quarticMoment 0 γ = legendreK √(γ / (2 + 2 * γ)) / √(1 + γ) := by
  have hγ' : -1 < γ := by linarith
  have h2γ : 0 < 2 + γ := by linarith
  have h1γ : 0 < 1 + γ := by linarith
  have hs : -γ / (2 + γ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2γ.le
  rw [quarticMoment_zero hγ', ellipticKParam_of_nonpos hs]
  have h1s : 1 - -γ / (2 + γ) = 2 * (1 + γ) / (2 + γ) := by
    field_simp
    ring
  have hns : -(-γ / (2 + γ)) = γ / (2 + γ) := by ring
  have hmod : √(-(-γ / (2 + γ))) / √(1 - -γ / (2 + γ)) = √(γ / (2 + 2 * γ)) := by
    rw [hns, h1s, sqrt_div hγ, sqrt_div (by positivity : 0 ≤ 2 * (1 + γ)),
      div_div_div_cancel_right₀ (sqrt_pos.mpr h2γ).ne', ← sqrt_div hγ]
    congr 1
    ring
  rw [hmod]
  have h4 : √(4 + 2 * γ) = √2 * √(2 + γ) := by
    rw [show 4 + 2 * γ = 2 * (2 + γ) by ring, sqrt_mul (by norm_num)]
  have h1s' : √(1 - -γ / (2 + γ)) = √2 * √(1 + γ) / √(2 + γ) := by
    rw [h1s, sqrt_div (by positivity : 0 ≤ 2 * (1 + γ)), sqrt_mul (by norm_num)]
  have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2γ0 : √(2 + γ) ≠ 0 := (sqrt_pos.mpr h2γ).ne'
  have h1γ0 : √(1 + γ) ≠ 0 := (sqrt_pos.mpr h1γ).ne'
  have h20 : √(2 : ℝ) ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  have hpref (x : ℝ) : 2 / √(4 + 2 * γ) * (x / √(1 - -γ / (2 + γ))) = x / √(1 + γ) := by
    rw [h4, h1s']
    field_simp
    rw [hs2]
  exact hpref _

/-- For `-1 < γ ≤ 0` (standard-modulus / focusing regime), `quarticMoment 0 γ` expresses directly in
terms of Legendre's `K` as `(2 / √(4 + 2 γ)) K(√(-γ / (2 + γ)))`. -/
theorem quarticMoment_zero_of_nonpos {γ : ℝ} (hγ : -1 < γ) (hγ₀ : γ ≤ 0) :
    quarticMoment 0 γ = 2 / √(4 + 2 * γ) * legendreK √(-γ / (2 + γ)) := by
  have hs₀ : 0 ≤ -γ / (2 + γ) := div_nonneg (by linarith) (by linarith)
  rw [quarticMoment_zero hγ, ellipticKParam_eq_legendreK hs₀]

/-- **Division-free second quartic moment identity** valid for all `-1 < γ` (including `γ = 0`):
`γ * quarticMoment 2 γ =
  √(4 + 2 γ) * (ellipticEParam (-γ / (2 + γ)) - ellipticKParam (-γ / (2 + γ)))`. -/
theorem mul_quarticMoment_two {γ : ℝ} (hγ : -1 < γ) :
    γ * quarticMoment 2 γ =
      √(4 + 2 * γ) * (ellipticEParam (-γ / (2 + γ)) - ellipticKParam (-γ / (2 + γ))) := by
  have h2γ : (2 + γ) ≠ 0 := by linarith
  have h4γ : 0 < 4 + 2 * γ := by linarith
  have hsq : √(4 + 2 * γ) ^ 2 = 4 + 2 * γ := sq_sqrt h4γ.le
  set s : ℝ := -γ / (2 + γ) with hs_def
  have hs_lt : s < 1 := neg_div_two_add_lt_one hγ
  have hs := mul_integral_sin_sq_mul_rpow_neg_half hs_lt
  rw [quarticMoment_eq_trig_integral 2 hγ, ← hs_def]
  have hγs : γ = -(2 + γ) * s := by
    rw [hs_def]
    field_simp
  calc γ * (2 / √(4 + 2 * γ) *
        ∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ))
      = -(2 * (2 + γ) / √(4 + 2 * γ)) *
          (s * ∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) := by
        linear_combination (2 / √(4 + 2 * γ) *
          ∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) * hγs
    _ = -(2 * (2 + γ) / √(4 + 2 * γ)) * (ellipticKParam s - ellipticEParam s) := by rw [hs]
    _ = √(4 + 2 * γ) * (ellipticEParam s - ellipticKParam s) := by
        have hroot : 2 * (2 + γ) / √(4 + 2 * γ) = √(4 + 2 * γ) := by
          rw [div_eq_iff (sqrt_pos.mpr h4γ).ne']
          linarith
        rw [hroot]
        ring

/-- **Closed-form evaluation of `quarticMoment 2 γ`** for `-1 < γ` and `γ ≠ 0`:
`quarticMoment 2 γ =
  (√(4 + 2 γ) / γ) (ellipticEParam (-γ / (2 + γ)) - ellipticKParam (-γ / (2 + γ)))`. -/
theorem quarticMoment_two {γ : ℝ} (hγ : -1 < γ) (hγ0 : γ ≠ 0) :
    quarticMoment 2 γ =
      √(4 + 2 * γ) / γ * (ellipticEParam (-γ / (2 + γ)) - ellipticKParam (-γ / (2 + γ))) := by
  have h := mul_quarticMoment_two hγ
  rw [div_mul_eq_mul_div, eq_div_iff hγ0, mul_comm]
  exact h

/-- **Fourth quartic moment three-term recurrence** for all `-1 < γ`:
`3 γ quarticMoment 4 γ = (2 + γ) quarticMoment 0 γ - 4 quarticMoment 2 γ`. -/
theorem three_mul_quarticMoment_four {γ : ℝ} (hγ : -1 < γ) :
    3 * γ * quarticMoment 4 γ = (2 + γ) * quarticMoment 0 γ - 4 * quarticMoment 2 γ := by
  have h2γ : 2 + γ ≠ 0 := by linarith
  have hrec := three_mul_integral_sin_pow_four_mul_rpow_neg_half (neg_div_two_add_lt_one hγ)
  rw [quarticMoment_eq_trig_integral 4 hγ, quarticMoment_zero hγ,
    quarticMoment_eq_trig_integral 2 hγ]
  have hscaled : 3 * γ *
        (∫ θ in (0 : ℝ)..π / 2, sin θ ^ 4 * (1 - -γ / (2 + γ) * sin θ ^ 2) ^ (-1 / 2 : ℝ)) =
      (2 + γ) * ellipticKParam (-γ / (2 + γ)) -
        4 * ∫ θ in (0 : ℝ)..π / 2, sin θ ^ 2 * (1 - -γ / (2 + γ) * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    have hcalc (I4 I2 K : ℝ) (hrec' : 3 * (-γ / (2 + γ)) * I4 = (2 + 2 * (-γ / (2 + γ))) * I2 - K) :
        3 * γ * I4 = (2 + γ) * K - 4 * I2 := by
      have h1 : γ = -(2 + γ) * (-γ / (2 + γ)) := by field_simp
      have h2 : (2 + γ) * (2 + 2 * (-γ / (2 + γ))) = 4 := by field_simp; ring
      linear_combination -(2 + γ) * hrec' + 3 * I4 * h1 - I2 * h2
    exact hcalc _ _ _ hrec
  linear_combination (2 / √(4 + 2 * γ)) * hscaled

/-- **Closed-form evaluation of `quarticMoment 4 γ`** for `-1 < γ` and `γ ≠ 0`:
`quarticMoment 4 γ = (√(4 + 2 γ) / (3 γ²)) *
  ((4 + γ) ellipticKParam (-γ / (2 + γ)) - 4 ellipticEParam (-γ / (2 + γ)))`. -/
theorem quarticMoment_four {γ : ℝ} (hγ : -1 < γ) (hγ0 : γ ≠ 0) :
    quarticMoment 4 γ =
      √(4 + 2 * γ) / (3 * γ ^ 2) *
        ((4 + γ) * ellipticKParam (-γ / (2 + γ)) - 4 * ellipticEParam (-γ / (2 + γ))) := by
  have hrec := three_mul_quarticMoment_four hγ
  rw [quarticMoment_zero hγ, quarticMoment_two hγ hγ0] at hrec
  have h4γ : 0 < 4 + 2 * γ := by linarith
  have hroot : (2 + γ) * (2 / √(4 + 2 * γ)) = √(4 + 2 * γ) := by
    rw [mul_div_assoc', div_eq_iff (sqrt_pos.mpr h4γ).ne', ← sq]
    linarith [sq_sqrt h4γ.le]
  have h3γ2 : 3 * γ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hγ0)
  rw [div_mul_eq_mul_div, eq_div_iff h3γ2]
  have hrec' : quarticMoment 4 γ * (3 * γ ^ 2) =
      γ * ((2 + γ) * (2 / √(4 + 2 * γ) * ellipticKParam (-γ / (2 + γ))) -
        4 * (√(4 + 2 * γ) / γ *
          (ellipticEParam (-γ / (2 + γ)) - ellipticKParam (-γ / (2 + γ))))) := by
    linear_combination γ * hrec
  rw [hrec', ← mul_assoc (2 + γ), hroot]
  field_simp
  ring

/-! ### Threshold sharpness: non-integrability at `γ = -1` -/

/-- **Threshold sharpness witness (`γ = -1`, arbitrary `m : ℕ`)**: at the critical parameter
`γ = -1`, where `1 - t² - (1 / 2)(1 - t⁴) = (1 - t²)² / 2`, the integrand
`t ↦ t^m / √(1 - t² + (-1 / 2)(1 - t⁴))` is not interval integrable on `0..1`. -/
theorem not_intervalIntegrable_quarticMoment_integrand_neg_one (m : ℕ) :
    ¬ IntervalIntegrable
      (fun t : ℝ ↦ t ^ m / √(1 - t ^ 2 + (-1 : ℝ) / 2 * (1 - t ^ 4))) volume 0 1 := by
  intro h
  have hsub : IntervalIntegrable
      (fun t : ℝ ↦ t ^ m / √(1 - t ^ 2 + (-1 : ℝ) / 2 * (1 - t ^ 4))) volume (1 / 2) 1 :=
    h.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hsub
  have hdom := hsub.const_mul (2 ^ m * √2)
  have hinv_ioo : IntegrableOn (fun t : ℝ ↦ (t - 1)⁻¹) (Ioo (1 / 2) 1) := by
    refine hdom.mono' ?_ ?_
    · have hcont_inv : ContinuousOn (fun t : ℝ ↦ (t - 1)⁻¹) (Ioo (1 / 2) 1) :=
        (continuousOn_id.sub continuousOn_const).inv₀ fun t ht ↦ sub_ne_zero.mpr ht.2.ne
      exact hcont_inv.aestronglyMeasurable measurableSet_Ioo
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hrad : √(1 - t ^ 2 + (-1 : ℝ) / 2 * (1 - t ^ 4)) = (1 - t ^ 2) / √2 := by
        have hsq : 1 - t ^ 2 + (-1 : ℝ) / 2 * (1 - t ^ 4) = ((1 - t ^ 2) / √2) ^ 2 := by
          rw [div_pow, sq_sqrt two_pos.le]
          ring
        rw [hsq, sqrt_sq (by positivity)]
      have h2t : (1 : ℝ) ≤ (2 * t) ^ m := one_le_pow₀ (by linarith [ht.1])
      have hnorm1 : ‖(t - 1)⁻¹‖ = (1 - t)⁻¹ := by
        rw [Real.norm_eq_abs, abs_inv, abs_sub_comm, abs_of_pos ht1]
      rw [hnorm1, hrad]
      have hs2 : √2 ^ 2 = 2 := sq_sqrt two_pos.le
      have hval : 2 ^ m * √2 * (t ^ m / ((1 - t ^ 2) / √2)) =
          2 * (2 * t) ^ m / (1 - t ^ 2) := by
        have h20 : √(2 : ℝ) ≠ 0 := (sqrt_pos.mpr two_pos).ne'
        rw [mul_pow]
        field_simp
        rw [hs2]
        ring
      rw [hval, inv_eq_one_div, div_le_div_iff₀ ht1 ht2]
      nlinarith [ht.2, h2t]
  have hinv : IntervalIntegrable (fun t : ℝ ↦ (t - 1)⁻¹) volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hinv_ioo
  rw [intervalIntegrable_sub_inv_iff] at hinv
  rcases hinv with heq | hmem
  · norm_num at heq
  · exact hmem right_mem_uIcc

/-- **Threshold sharpness witness (`γ = -1`, `m = 0`)**: the zeroth quartic moment integrand
`t ↦ 1 / √(1 - t² + (-1 / 2)(1 - t⁴))` is not interval integrable on `0..1`. -/
theorem not_intervalIntegrable_quarticMoment_zero_neg_one :
    ¬ IntervalIntegrable
      (fun t : ℝ ↦ 1 / √(1 - t ^ 2 + (-1 : ℝ) / 2 * (1 - t ^ 4))) volume 0 1 := by
  simpa using not_intervalIntegrable_quarticMoment_integrand_neg_one 0

end TauCeti.Real
