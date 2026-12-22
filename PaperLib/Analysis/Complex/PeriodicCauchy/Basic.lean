module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Periodic Cauchy-Type Integrals and Half-Cotangent Kernels

This module develops periodic Cauchy-type integrals of period `2 * π` on the complex plane via
the half-cotangent kernel `Complex.cotHalfKernel τ z = Complex.cot ((τ - z) / 2)`:

1. **The half-cotangent kernel `Complex.cotHalfKernel`**: `2 * π`-periodicity in both variables,
   exponential-ratio and geometric `HasSum` / `tsum` representations on `τ.im < z.im` and
   `z.im < τ.im`, quantitative off-axis bounds, complex differentiation in `z`, and exact period
   integrals `± 2 * π * I`.
2. **The periodic Cauchy transform `Complex.periodicCauchyTransform`**: linearity,
   `2 * π`-periodicity in `z`, complex differentiability and analyticity off `ℝ`, quantitative
   asymptotic limits as `z.im → ±∞`, and Fourier `HasSum` series expansions on `0 < z.im` and
   `z.im < 0`.
3. **Shifted horizontal line and strip-boundary Cauchy integrals**:
   `Complex.periodicLineCauchyTransform`, `Complex.stripBoundaryIntegral`, and
   `Complex.stripBoundaryCauchy`, with holomorphy off `{z | z.im = r ∨ z.im = -r}`,
   `2 * π`-periodicity, and `±∞ i` asymptotic limits.
4. **Concrete positive evaluation witnesses**: explicit closed forms for constant data `1`,
   `t ↦ exp (I * t)`, and `stripBoundaryCauchy r (fun w ↦ exp (I * w))`.

## Main declarations

* `Complex.cotHalfKernel`, `Complex.cotHalfKernel_def`, `Complex.cotHalfKernel_add_two_pi_left`,
  `Complex.cotHalfKernel_add_two_pi_right`, `Complex.hasSum_cotHalfKernel_sub_I_of_im_lt`,
  `Complex.hasSum_cotHalfKernel_add_I_of_lt_im`,
  `Complex.cotHalfKernel_eq_I_mul_one_add_tsum_of_im_lt`,
  `Complex.cotHalfKernel_eq_neg_I_mul_one_add_tsum_of_lt_im`, `Complex.norm_cotHalfKernel_le`,
  `Complex.intervalIntegral_cotHalfKernel_of_im_pos`,
  `Complex.intervalIntegral_cotHalfKernel_of_im_neg`.
* `Complex.periodicCauchyTransform`, `Complex.periodicCauchyTransform_def`,
  `Complex.periodicCauchyTransform_add`, `Complex.periodicCauchyTransform_smul`,
  `Complex.periodicCauchyTransform_const_of_im_pos`,
  `Complex.periodicCauchyTransform_const_of_im_neg`, `Complex.periodicCauchyTransform_add_two_pi`,
  `Complex.hasDerivAt_periodicCauchyTransform`, `Complex.differentiableOn_periodicCauchyTransform`,
  `Complex.analyticOnNhd_periodicCauchyTransform`,
  `Complex.tendsto_periodicCauchyTransform_im_atTop`,
  `Complex.tendsto_periodicCauchyTransform_im_atBot`,
  `Complex.hasSum_periodicCauchyTransform_of_im_pos`,
  `Complex.hasSum_periodicCauchyTransform_of_im_neg`.
* `Complex.periodicLineCauchyTransform`, `Complex.periodicLineCauchyTransform_def`,
  `Complex.periodicLineCauchyTransform_eq_periodicCauchyTransform`,
  `Complex.differentiableOn_periodicLineCauchyTransform`,
  `Complex.stripBoundaryIntegral`, `Complex.stripBoundaryIntegral_def`,
  `Complex.stripBoundaryCauchy`, `Complex.stripBoundaryCauchy_def`,
  `Complex.stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform`,
  `Complex.differentiableOn_stripBoundaryCauchy`, `Complex.tendsto_stripBoundaryCauchy_im_atTop`,
  `Complex.tendsto_stripBoundaryCauchy_im_atBot`.
* `Complex.periodicCauchyTransform_one_of_im_pos`, `Complex.periodicCauchyTransform_one_of_im_neg`,
  `Complex.periodicCauchyTransform_exp_I_mul_of_im_pos`,
  `Complex.periodicCauchyTransform_exp_I_mul_of_im_neg`,
  `Complex.stripBoundaryCauchy_exp_I_mul_of_abs_im_lt`.

## References

* Huili Han, Hua Liu, Yufeng Wang, *The Strong Asymptotic Analysis of the first kind Orthogonal
  Trigonometric Polynomial*, arXiv:2103.03601 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Real Interval

namespace Complex

/-! ### Part 1: The Half-Cotangent Kernel -/

section CotHalfKernel

/-- The `2 * π`-periodic half-cotangent Cauchy kernel `cot ((τ - z) / 2)`. -/
noncomputable def cotHalfKernel (τ z : ℂ) : ℂ := Complex.cot ((τ - z) / 2)

/-- Definitional formula for `Complex.cotHalfKernel`. -/
theorem cotHalfKernel_def (τ z : ℂ) : cotHalfKernel τ z = Complex.cot ((τ - z) / 2) := rfl

private lemma cot_neg (w : ℂ) : Complex.cot (-w) = -Complex.cot w := by
  rw [Complex.cot, Complex.cos_neg, Complex.sin_neg, div_neg, Complex.cot]

private lemma cot_add_pi (w : ℂ) : Complex.cot (w + Real.pi) = Complex.cot w := by
  rw [Complex.cot, Complex.cos_add_pi, Complex.sin_add_pi, neg_div_neg_eq, Complex.cot]

private lemma cot_sub_pi (w : ℂ) : Complex.cot (w - Real.pi) = Complex.cot w := by
  rw [Complex.cot, Complex.cos_sub_pi, Complex.sin_sub_pi, neg_div_neg_eq, Complex.cot]

private lemma cot_pi_sub (w : ℂ) : Complex.cot (Real.pi - w) = -Complex.cot w := by
  rw [Complex.cot, Complex.cos_pi_sub, Complex.sin_pi_sub, neg_div, Complex.cot]

private lemma sin_ne_zero_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) : Complex.sin w ≠ 0 := by
  rw [Complex.sin_ne_zero_iff]; intro k hk; exact hw (by simp [hk])

private lemma hasDerivAt_cot {w : ℂ} (hw : Complex.sin w ≠ 0) :
    HasDerivAt Complex.cot (-(Complex.sin w ^ 2)⁻¹) w := by
  have hdiv : HasDerivAt (fun u : ℂ ↦ Complex.cos u / Complex.sin u)
      ((-Complex.sin w * Complex.sin w - Complex.cos w * Complex.cos w) / Complex.sin w ^ 2) w :=
    (Complex.hasDerivAt_cos w).div (Complex.hasDerivAt_sin w) hw
  change HasDerivAt Complex.cot _ w at hdiv
  refine hdiv.congr_deriv ?_
  have hsq : Complex.sin w ^ 2 + Complex.cos w ^ 2 = 1 := Complex.sin_sq_add_cos_sq w
  linear_combination -hsq / Complex.sin w ^ 2

/-- The half-cotangent kernel vanishes on the diagonal `τ = z`. -/
@[simp, grind =]
theorem cotHalfKernel_self (z : ℂ) : cotHalfKernel z z = 0 := by
  simp [cotHalfKernel_def, Complex.cot]

/-- Swapping arguments negates `Complex.cotHalfKernel`. -/
theorem cotHalfKernel_swap (τ z : ℂ) : cotHalfKernel z τ = -cotHalfKernel τ z := by
  rw [cotHalfKernel_def, cotHalfKernel_def, show (z - τ) / 2 = -((τ - z) / 2) by ring, cot_neg]

/-- Simultaneous negation negates `Complex.cotHalfKernel`. -/
theorem cotHalfKernel_neg (τ z : ℂ) : cotHalfKernel (-τ) (-z) = -cotHalfKernel τ z := by
  rw [cotHalfKernel_def, cotHalfKernel_def, show (-τ - -z) / 2 = -((τ - z) / 2) by ring, cot_neg]

/-- Simultaneous complex translation leaves `Complex.cotHalfKernel` invariant. -/
@[simp, grind =]
theorem cotHalfKernel_add_add (τ z w : ℂ) : cotHalfKernel (τ + w) (z + w) = cotHalfKernel τ z := by
  simp only [cotHalfKernel_def, add_sub_add_right_eq_sub]

/-- Left `2 * π`-periodicity of `Complex.cotHalfKernel`. -/
@[simp, grind =]
theorem cotHalfKernel_add_two_pi_left (τ z : ℂ) :
    cotHalfKernel (τ + 2 * Real.pi) z = cotHalfKernel τ z := by
  rw [cotHalfKernel_def, cotHalfKernel_def,
    show (τ + 2 * (Real.pi : ℂ) - z) / 2 = (τ - z) / 2 + Real.pi by ring, cot_add_pi]

/-- Left `-2 * π`-periodicity of `Complex.cotHalfKernel`. -/
@[simp, grind =]
theorem cotHalfKernel_sub_two_pi_left (τ z : ℂ) :
    cotHalfKernel (τ - 2 * Real.pi) z = cotHalfKernel τ z := by
  rw [cotHalfKernel_def, cotHalfKernel_def,
    show (τ - 2 * (Real.pi : ℂ) - z) / 2 = (τ - z) / 2 - Real.pi by ring, cot_sub_pi]

/-- Right `2 * π`-periodicity of `Complex.cotHalfKernel`. -/
@[simp, grind =]
theorem cotHalfKernel_add_two_pi_right (τ z : ℂ) :
    cotHalfKernel τ (z + 2 * Real.pi) = cotHalfKernel τ z := by
  rw [cotHalfKernel_def, cotHalfKernel_def,
    show (τ - (z + 2 * (Real.pi : ℂ))) / 2 = (τ - z) / 2 - Real.pi by ring, cot_sub_pi]

/-- Right `-2 * π`-periodicity of `Complex.cotHalfKernel`. -/
@[simp, grind =]
theorem cotHalfKernel_sub_two_pi_right (τ z : ℂ) :
    cotHalfKernel τ (z - 2 * Real.pi) = cotHalfKernel τ z := by
  rw [cotHalfKernel_def, cotHalfKernel_def,
    show (τ - (z - 2 * (Real.pi : ℂ))) / 2 = (τ - z) / 2 + Real.pi by ring, cot_add_pi]

/-- `Complex.cotHalfKernel` is `2 * π`-periodic in its real first variable. -/
theorem periodic_cotHalfKernel_left (z : ℂ) :
    Function.Periodic (fun τ : ℝ ↦ cotHalfKernel τ z) (2 * Real.pi) := fun τ ↦ by
  simp [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- `Complex.cotHalfKernel` is `2 * π`-periodic in its second variable. -/
theorem periodic_cotHalfKernel_right (τ : ℂ) :
    Function.Periodic (cotHalfKernel τ) (2 * Real.pi) :=
  fun z ↦ cotHalfKernel_add_two_pi_right τ z

/-- Integer-multiple `2 * π`-periodicity in the first variable of `Complex.cotHalfKernel`. -/
theorem cotHalfKernel_add_int_mul_two_pi_left (τ z : ℂ) (n : ℤ) :
    cotHalfKernel (τ + n * (2 * Real.pi)) z = cotHalfKernel τ z := by
  have hp : Function.Periodic (fun w : ℂ ↦ cotHalfKernel w z) (2 * Real.pi) :=
    fun w ↦ cotHalfKernel_add_two_pi_left w z
  simpa [zsmul_eq_mul] using hp.int_mul n τ

/-- Integer-multiple `2 * π`-periodicity in the second variable of `Complex.cotHalfKernel`. -/
theorem cotHalfKernel_add_int_mul_two_pi_right (τ z : ℂ) (n : ℤ) :
    cotHalfKernel τ (z + n * (2 * Real.pi)) = cotHalfKernel τ z := by
  simpa [zsmul_eq_mul] using (periodic_cotHalfKernel_right τ).int_mul n z

private lemma cot_eq_exp_ratio (w : ℂ) :
    Complex.cot w = (Complex.exp (2 * Complex.I * w) + 1) /
      (Complex.I * (1 - Complex.exp (2 * Complex.I * w))) := by
  rw [Complex.cot, Complex.sin, Complex.cos]
  have h1 : Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I) =
      Complex.exp (-(w * Complex.I)) * (Complex.exp (2 * Complex.I * w) + 1) := by
    rw [mul_add, ← Complex.exp_add]; ring_nf
  have h2 : Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I) =
      Complex.exp (-(w * Complex.I)) * (1 - Complex.exp (2 * Complex.I * w)) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; ring_nf
  rw [h1, h2]
  field_simp [Complex.exp_ne_zero _]

/-- Upper-half exponential-ratio representation of `Complex.cotHalfKernel`. -/
theorem cotHalfKernel_eq_I_mul_div (τ z : ℂ) :
    cotHalfKernel τ z =
      Complex.I * (1 + Complex.exp (Complex.I * (z - τ))) /
        (1 - Complex.exp (Complex.I * (z - τ))) := by
  rw [cotHalfKernel_def, cot_eq_exp_ratio,
    show 2 * Complex.I * ((τ - z) / 2) = Complex.I * (τ - z) by ring,
    ← mul_div_mul_right _ _ (Complex.exp_ne_zero (Complex.I * (z - τ)))]
  have hmul : Complex.exp (Complex.I * (τ - z)) * Complex.exp (Complex.I * (z - τ)) = 1 := by
    rw [← Complex.exp_add]; simp [mul_sub]
  have hden : Complex.I * (1 - Complex.exp (Complex.I * (τ - z))) *
      Complex.exp (Complex.I * (z - τ)) =
      (-Complex.I) * (1 - Complex.exp (Complex.I * (z - τ))) := by
    rw [mul_assoc, sub_mul, one_mul, hmul]; ring
  rw [add_mul, one_mul, hmul, hden, div_mul_eq_div_mul_one_div, div_neg, div_I]
  ring

/-- Lower-half exponential-ratio representation of `Complex.cotHalfKernel`. -/
theorem cotHalfKernel_eq_neg_I_mul_div (τ z : ℂ) :
    cotHalfKernel τ z =
      -Complex.I * (1 + Complex.exp (Complex.I * (τ - z))) /
        (1 - Complex.exp (Complex.I * (τ - z))) := by
  rw [cotHalfKernel_def, cot_eq_exp_ratio,
    show 2 * Complex.I * ((τ - z) / 2) = Complex.I * (τ - z) by ring,
    div_mul_eq_div_mul_one_div, div_I]
  ring

private lemma norm_exp_I_sub_eq {a b : ℂ} :
    ‖Complex.exp (Complex.I * (a - b))‖ = Real.exp (b.im - a.im) := by
  rw [Complex.norm_exp]; simp [Complex.mul_re]

/-- Geometric `HasSum` expansion of `cotHalfKernel τ z - I` when `τ.im < z.im`. -/
theorem hasSum_cotHalfKernel_sub_I_of_im_lt {τ z : ℂ} (h : τ.im < z.im) :
    HasSum
      (fun k : ℕ ↦ 2 * Complex.I *
        (Complex.exp (Complex.I * (k + 1 : ℕ) * z) * Complex.exp (-Complex.I * (k + 1 : ℕ) * τ)))
      (cotHalfKernel τ z - Complex.I) := by
  let q : ℂ := Complex.exp (Complex.I * (z - τ))
  have hq : ‖q‖ < 1 := by rw [norm_exp_I_sub_eq, Real.exp_lt_one_iff]; linarith
  have h1q : 1 - q ≠ 0 := fun h1 ↦ by
    rw [sub_eq_zero] at h1; exact absurd hq (by rw [← h1, norm_one]; exact not_lt.mpr le_rfl)
  have hgeom : HasSum (fun k : ℕ ↦ 2 * Complex.I * (q * q ^ k)) (2 * Complex.I * (q * (1 - q)⁻¹)) :=
    ((hasSum_geometric_of_norm_lt_one hq).mul_left q).mul_left (2 * Complex.I)
  refine hgeom.congr_fun (fun k ↦ ?_) |>.trans_eq ?_
  · rw [← pow_succ', ← exp_natCast_mul, ← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [cotHalfKernel_eq_I_mul_div]
    change 𝓝 (2 * Complex.I * (q * (1 - q)⁻¹)) = 𝓝 (Complex.I * (1 + q) / (1 - q) - Complex.I)
    congr 1; field_simp [h1q]; ring

/-- Full `ℕ`-indexed geometric `HasSum` expansion of `cotHalfKernel τ z` when `τ.im < z.im`. -/
theorem hasSum_cotHalfKernel_of_im_lt {τ z : ℂ} (h : τ.im < z.im) :
    HasSum
      (fun k : ℕ ↦ if k = 0 then Complex.I else 2 * Complex.I *
        (Complex.exp (Complex.I * (k : ℕ) * z) * Complex.exp (-Complex.I * (k : ℕ) * τ)))
      (cotHalfKernel τ z) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.sum_range_one] using hasSum_cotHalfKernel_sub_I_of_im_lt h

/-- Closed-form `tsum` geometric series representation of `cotHalfKernel τ z` for `τ.im < z.im`. -/
theorem cotHalfKernel_eq_I_mul_one_add_tsum_of_im_lt {τ z : ℂ} (h : τ.im < z.im) :
    cotHalfKernel τ z =
      Complex.I * (1 + 2 * ∑' k : ℕ,
        Complex.exp (Complex.I * (k + 1 : ℕ) * z) *
          Complex.exp (-Complex.I * (k + 1 : ℕ) * τ)) := by
  have hts : cotHalfKernel τ z - Complex.I = 2 * Complex.I * ∑' k : ℕ,
      Complex.exp (Complex.I * (k + 1 : ℕ) * z) * Complex.exp (-Complex.I * (k + 1 : ℕ) * τ) :=
    (hasSum_cotHalfKernel_sub_I_of_im_lt h).tsum_eq.symm.trans tsum_mul_left
  linear_combination hts

/-- Geometric `HasSum` expansion of `cotHalfKernel τ z + I` when `z.im < τ.im`. -/
theorem hasSum_cotHalfKernel_add_I_of_lt_im {τ z : ℂ} (h : z.im < τ.im) :
    HasSum
      (fun k : ℕ ↦ -2 * Complex.I *
        (Complex.exp (-Complex.I * (k + 1 : ℕ) * z) * Complex.exp (Complex.I * (k + 1 : ℕ) * τ)))
      (cotHalfKernel τ z + Complex.I) := by
  have hs := (hasSum_cotHalfKernel_sub_I_of_im_lt (τ := z) (z := τ) h).neg
  refine hs.congr_fun (fun k ↦ by ring) |>.trans_eq ?_
  congr 1; rw [cotHalfKernel_swap]; ring

/-- Full `ℕ`-indexed geometric `HasSum` expansion of `cotHalfKernel τ z` when `z.im < τ.im`. -/
theorem hasSum_cotHalfKernel_of_lt_im {τ z : ℂ} (h : z.im < τ.im) :
    HasSum
      (fun k : ℕ ↦ if k = 0 then -Complex.I else -2 * Complex.I *
        (Complex.exp (-Complex.I * (k : ℕ) * z) * Complex.exp (Complex.I * (k : ℕ) * τ)))
      (cotHalfKernel τ z) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.sum_range_one] using hasSum_cotHalfKernel_add_I_of_lt_im h

/-- Closed-form `tsum` geometric series representation of `cotHalfKernel τ z` for `z.im < τ.im`. -/
theorem cotHalfKernel_eq_neg_I_mul_one_add_tsum_of_lt_im {τ z : ℂ} (h : z.im < τ.im) :
    cotHalfKernel τ z =
      -Complex.I * (1 + 2 * ∑' k : ℕ,
        Complex.exp (-Complex.I * (k + 1 : ℕ) * z) *
          Complex.exp (Complex.I * (k + 1 : ℕ) * τ)) := by
  have hts := cotHalfKernel_eq_I_mul_one_add_tsum_of_im_lt (τ := z) (z := τ) h
  rw [cotHalfKernel_swap, tsum_congr (fun k ↦ mul_comm _ _)] at hts
  linear_combination -hts

private lemma norm_one_add_div_one_sub_le {q : ℂ} {r : ℝ} (hq : ‖q‖ ≤ r) (hr : r < 1) :
    ‖(1 + q) / (1 - q)‖ ≤ (1 + r) / (1 - r) := by
  have h1q_lb : 1 - r ≤ ‖1 - q‖ := by
    have htr := norm_sub_norm_le (1 : ℂ) q; rw [norm_one] at htr; linarith
  have h1q_pos : 0 < ‖1 - q‖ := (sub_pos.mpr hr).trans_le h1q_lb
  rw [norm_div]
  calc ‖1 + q‖ / ‖1 - q‖ ≤ (1 + r) / ‖1 - q‖ := by
        gcongr; exact (norm_add_le 1 q).trans (by rw [norm_one]; linarith)
    _ ≤ (1 + r) / (1 - r) := by gcongr; linarith [norm_nonneg q]

/-- Quantitative deviation bound for `cotHalfKernel τ z - I` when `τ.im < z.im`. -/
theorem norm_cotHalfKernel_sub_I_le {τ z : ℂ} (h : τ.im < z.im) :
    ‖cotHalfKernel τ z - Complex.I‖ ≤
      2 * Real.exp (τ.im - z.im) / (1 - Real.exp (τ.im - z.im)) := by
  let q : ℂ := Complex.exp (Complex.I * (z - τ))
  have hqnorm : ‖q‖ = Real.exp (τ.im - z.im) := norm_exp_I_sub_eq
  have hqlt : Real.exp (τ.im - z.im) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 1 - q ≠ 0 := fun h1 ↦ by
    rw [sub_eq_zero] at h1; have hq1 : ‖q‖ = 1 := by rw [← h1, norm_one]
    linarith
  have hid : cotHalfKernel τ z - Complex.I = 2 * Complex.I * q / (1 - q) := by
    rw [cotHalfKernel_eq_I_mul_div]
    change Complex.I * (1 + q) / (1 - q) - Complex.I = 2 * Complex.I * q / (1 - q)
    field_simp [h1q]; ring
  have h1q_lb : 1 - Real.exp (τ.im - z.im) ≤ ‖1 - q‖ := by
    have htr := norm_sub_norm_le (1 : ℂ) q; rw [norm_one, hqnorm] at htr; linarith
  rw [hid, norm_div, Complex.norm_mul, Complex.norm_mul,
    (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_I, mul_one, hqnorm]
  exact div_le_div₀ (by positivity) le_rfl (sub_pos.mpr hqlt) h1q_lb

/-- Quantitative deviation bound for `cotHalfKernel τ z + I` when `z.im < τ.im`. -/
theorem norm_cotHalfKernel_add_I_le {τ z : ℂ} (h : z.im < τ.im) :
    ‖cotHalfKernel τ z + Complex.I‖ ≤
      2 * Real.exp (z.im - τ.im) / (1 - Real.exp (z.im - τ.im)) := by
  have hb := norm_cotHalfKernel_sub_I_le (τ := z) (z := τ) h
  rwa [cotHalfKernel_swap, show -cotHalfKernel τ z - Complex.I = -(cotHalfKernel τ z + Complex.I)
    by ring, norm_neg] at hb

/-- Sharp uniform norm bound on `Complex.cotHalfKernel` away from the horizontal diagonal. -/
theorem norm_cotHalfKernel_le_sharp {τ z : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ |τ.im - z.im|) :
    ‖cotHalfKernel τ z‖ ≤ (1 + Real.exp (-δ)) / (1 - Real.exp (-δ)) := by
  have hlt1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rcases lt_trichotomy τ.im z.im with him | him | him
  · have hle : τ.im - z.im ≤ -δ := by rw [abs_of_neg (sub_neg.mpr him)] at h; linarith
    rw [cotHalfKernel_eq_I_mul_div, mul_div_assoc, Complex.norm_mul, Complex.norm_I, one_mul]
    exact norm_one_add_div_one_sub_le
      (by rw [norm_exp_I_sub_eq]; exact Real.exp_le_exp.mpr hle) hlt1
  · exfalso; rw [him, sub_self, abs_zero] at h; linarith
  · have hle : z.im - τ.im ≤ -δ := by rw [abs_of_pos (sub_pos.mpr him)] at h; linarith
    rw [cotHalfKernel_eq_neg_I_mul_div, mul_div_assoc, Complex.norm_mul, norm_neg, Complex.norm_I,
      one_mul]
    exact norm_one_add_div_one_sub_le
      (by rw [norm_exp_I_sub_eq]; exact Real.exp_le_exp.mpr hle) hlt1

/-- Uniform norm bound `‖cot ((τ - z) / 2)‖ ≤ (1 + exp (-δ / 2)) / (1 - exp (-δ / 2))` when
`0 < δ` and `δ ≤ |τ.im - z.im|`. -/
theorem norm_cotHalfKernel_le {τ z : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ |τ.im - z.im|) :
    ‖cotHalfKernel τ z‖ ≤ (1 + Real.exp (-δ / 2)) / (1 - Real.exp (-δ / 2)) := by
  refine (norm_cotHalfKernel_le_sharp hδ h).trans ?_
  have hexp : Real.exp (-δ) ≤ Real.exp (-δ / 2) := Real.exp_le_exp.mpr (by linarith)
  have hlt : Real.exp (-δ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [div_le_div_iff₀ (sub_pos.mpr (hexp.trans_lt hlt)) (sub_pos.mpr hlt)]
  nlinarith

/-- Continuity of `τ ↦ cotHalfKernel τ z` on `ℝ` when `z.im ≠ 0`. -/
theorem continuous_cotHalfKernel_left {z : ℂ} (hz : z.im ≠ 0) :
    Continuous fun τ : ℝ ↦ cotHalfKernel τ z := by
  simp_rw [cotHalfKernel_def, Complex.cot]
  exact (Complex.continuous_cos.comp (by fun_prop)).div
    (Complex.continuous_sin.comp (by fun_prop)) fun _ ↦ sin_ne_zero_of_im_ne_zero (by simp [hz])

/-- Complex differentiability of `z ↦ cotHalfKernel τ z` at every point with `τ.im ≠ z.im`. -/
theorem hasDerivAt_cotHalfKernel_right {τ z : ℂ} (h : τ.im ≠ z.im) :
    HasDerivAt (cotHalfKernel τ) (2 * Complex.sin ((τ - z) / 2) ^ 2)⁻¹ z := by
  have him : ((τ - z) / 2).im ≠ 0 := by
    simp only [div_ofNat_im, sub_im]
    exact div_ne_zero (sub_ne_zero.mpr h) two_ne_zero
  have hlin : HasDerivAt (fun w : ℂ ↦ (τ - w) / 2) (-1 / 2 : ℂ) z := by
    simpa using ((hasDerivAt_const z τ).sub (hasDerivAt_id z)).div_const (2 : ℂ)
  exact ((hasDerivAt_cot (sin_ne_zero_of_im_ne_zero him)).comp z hlin).congr_deriv (by ring)

/-- Uniform bound on the `z`-derivative of `Complex.cotHalfKernel` away from the real axis. -/
theorem norm_deriv_cotHalfKernel_le {τ z : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ |τ.im - z.im|) :
    ‖(2 * Complex.sin ((τ - z) / 2) ^ 2)⁻¹‖ ≤ (2 * Real.sinh (δ / 2) ^ 2)⁻¹ := by
  set w : ℂ := (τ - z) / 2
  have hwim : δ / 2 ≤ |w.im| := by simpa [w, abs_div] using div_le_div_of_nonneg_right h zero_le_two
  have h2 : 2 * ‖Complex.sin w‖ =
      ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ := by
    have hs : 2 * Complex.sin w =
        (Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I := by
      rw [Complex.sin]; ring
    rw [← (by norm_num : ‖(2 : ℂ)‖ = 2), ← Complex.norm_mul, hs, Complex.norm_mul,
      Complex.norm_I, mul_one]
  have hdiff : |Real.exp w.im - Real.exp (-w.im)| ≤ 2 * ‖Complex.sin w‖ := by
    rw [h2]
    simpa [Complex.norm_exp, Complex.mul_re] using
      abs_norm_sub_norm_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
  have hsinh_le : Real.exp (δ / 2) - Real.exp (-(δ / 2)) ≤ |Real.exp w.im - Real.exp (-w.im)| := by
    rcases le_or_gt 0 w.im with hw | hw
    · rw [abs_of_nonneg hw] at hwim
      have h1 := Real.exp_le_exp.mpr hwim
      have h2' := Real.exp_le_exp.mpr (by linarith : -w.im ≤ -(δ / 2))
      exact le_trans (by linarith) (le_abs_self _)
    · rw [abs_of_neg hw] at hwim
      have h1 := Real.exp_le_exp.mpr hwim
      have h2' := Real.exp_le_exp.mpr (by linarith : w.im ≤ -(δ / 2))
      exact le_trans (by linarith) (neg_le_abs _)
  have hsin_lb : Real.sinh (δ / 2) ≤ ‖Complex.sin w‖ := by rw [Real.sinh_eq]; linarith
  have hsinh_pos : 0 < Real.sinh (δ / 2) := by
    rw [Real.sinh_eq]; exact half_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  rw [norm_inv, Complex.norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2), norm_pow]
  exact inv_anti₀ (by positivity) (by gcongr)

private lemma intervalIntegral_exp_mul_I_int (m : ℤ) (hm : m ≠ 0) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * m * τ) = 0 := by
  rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm))]
  have he : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat,
      show Complex.I * (m : ℂ) * (2 * Real.pi : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [he]; simp

/-- Period integral of `Complex.cotHalfKernel` in the upper half-plane: `2 * π * I`. -/
theorem intervalIntegral_cotHalfKernel_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), cotHalfKernel τ z = 2 * Real.pi * Complex.I := by
  let F : ℕ → ℝ → ℂ := fun k τ ↦
    2 * Complex.I * (Complex.exp (Complex.I * (k + 1 : ℕ) * z) *
      Complex.exp (-Complex.I * (k + 1 : ℕ) * τ))
  let r : ℝ := Real.exp (-z.im)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ 2 * r ^ (k + 1)
  have h_bound : ∀ k, ∀ᵐ τ ∂volume, τ ∈ Ι 0 (2 * Real.pi) → ‖F k τ‖ ≤ bound k τ := fun k ↦
    ae_of_all _ fun τ _ ↦ by
      simp only [F, bound, Complex.norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_I, mul_one]
      have hn1 : ‖Complex.exp (Complex.I * (k + 1 : ℕ) * z)‖ = r ^ (k + 1) := by
        rw [Complex.norm_exp, show (Complex.I * ((k + 1 : ℕ) : ℂ) * z).re =
          ((k + 1 : ℕ) : ℝ) * (-z.im) by simp [Complex.mul_re], Real.exp_natCast_mul]
      have hn2 : ‖Complex.exp (-Complex.I * (k + 1 : ℕ) * (τ : ℂ))‖ = 1 := by
        rw [show -Complex.I * ((k + 1 : ℕ) : ℂ) * (τ : ℂ) =
          Complex.I * (-((k + 1 : ℕ) : ℝ) * τ : ℝ) by push_cast; ring]
        exact Complex.norm_exp_I_mul_ofReal _
      rw [hn1, hn2, mul_one]
  have h_sum_bound : Summable (fun k : ℕ ↦ 2 * r ^ (k + 1)) :=
    (((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left r).congr
      fun k ↦ by rw [← pow_succ']).mul_left 2
  have h_hasSum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := 2 * Real.pi) (f := fun τ : ℝ ↦ cotHalfKernel τ z - Complex.I)
    (F := F) bound (fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable)
    h_bound (ae_of_all _ fun _ _ ↦ h_sum_bound)
    (intervalIntegrable_const (c := ∑' k : ℕ, 2 * r ^ (k + 1)))
    (ae_of_all _ fun τ _ ↦
      hasSum_cotHalfKernel_sub_I_of_im_lt (τ := (τ : ℂ)) (z := z) (by simpa using hz))
  have h_zero : ∀ k : ℕ, ∫ τ in (0 : ℝ)..(2 * Real.pi), F k τ = 0 := fun k ↦ by
    let m : ℤ := -((k + 1 : ℕ) : ℤ)
    have hm : m ≠ 0 := by omega
    have hF_eq : F k = fun τ : ℝ ↦ (2 * Complex.I * Complex.exp (Complex.I * (k + 1 : ℕ) * z)) *
        Complex.exp (Complex.I * (m : ℂ) * τ) := by
      ext τ; simp only [F, m, Int.cast_neg, Int.cast_natCast]; ring_nf
    rw [hF_eq, intervalIntegral.integral_const_mul, intervalIntegral_exp_mul_I_int m hm, mul_zero]
  have h_int_sub : ∫ τ in (0 : ℝ)..(2 * Real.pi), (cotHalfKernel τ z - Complex.I) = 0 :=
    (h_hasSum.congr_fun fun k ↦ (h_zero k).symm).unique hasSum_zero
  have hint_cot : IntervalIntegrable (fun τ : ℝ ↦ cotHalfKernel τ z) volume 0 (2 * Real.pi) :=
    (continuous_cotHalfKernel_left hz.ne').intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint_cot intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat] at h_int_sub
  exact sub_eq_zero.mp h_int_sub

/-- Period integral of `Complex.cotHalfKernel` in the lower half-plane: `-2 * π * I`. -/
theorem intervalIntegral_cotHalfKernel_of_im_neg {z : ℂ} (hz : z.im < 0) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), cotHalfKernel τ z = -(2 * Real.pi * Complex.I) := by
  have hpos : 0 < (-z).im := by simpa using neg_pos.mpr hz
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ ↦ cotHalfKernel τ (-z)) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  rw [sub_zero, sub_self] at hcomp
  have hcongr : (∫ τ in (0 : ℝ)..(2 * Real.pi), cotHalfKernel τ z) =
      ∫ τ in (0 : ℝ)..(2 * Real.pi), -cotHalfKernel (2 * Real.pi - τ : ℝ) (-z) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [cotHalfKernel_def, cotHalfKernel_def,
      show (((2 * Real.pi - τ : ℝ) : ℂ) - -z) / 2 = Real.pi - (τ - z) / 2 by
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring,
      cot_pi_sub, neg_neg]
  rw [hcongr, intervalIntegral.integral_neg, hcomp, intervalIntegral_cotHalfKernel_of_im_pos hpos]

end CotHalfKernel

/-! ### Part 2: The Periodic Cauchy Transform -/

section PeriodicCauchyTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The `2 * π`-periodic Cauchy transform of `g : ℝ → E`:
`(4 * π * I)⁻¹ • ∫ τ in 0..(2 * π), cot ((τ - z) / 2) • g τ`. -/
noncomputable def periodicCauchyTransform (g : ℝ → E) (z : ℂ) : E :=
  (4 * Real.pi * Complex.I)⁻¹ •
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.cot ((τ - z) / 2) • g τ

/-- Definitional formula for `Complex.periodicCauchyTransform`. -/
theorem periodicCauchyTransform_def (g : ℝ → E) (z : ℂ) :
    periodicCauchyTransform g z =
      (4 * Real.pi * Complex.I)⁻¹ •
        ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.cot ((τ - z) / 2) • g τ := rfl

/-- Bridge expression for `Complex.periodicCauchyTransform` in terms of `Complex.cotHalfKernel`. -/
theorem periodicCauchyTransform_eq_cotHalfKernel (g : ℝ → E) (z : ℂ) :
    periodicCauchyTransform g z =
      (4 * Real.pi * Complex.I)⁻¹ •
        ∫ τ in (0 : ℝ)..(2 * Real.pi), cotHalfKernel τ z • g τ := rfl

/-- Product integrability of `cotHalfKernel (·) z • g` on `[0, 2 * π]` when `z.im ≠ 0`. -/
theorem intervalIntegrable_cotHalfKernel_smul {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} (hz : z.im ≠ 0) :
    IntervalIntegrable (fun τ : ℝ ↦ cotHalfKernel τ z • g τ) volume 0 (2 * Real.pi) :=
  hg.continuousOn_smul (continuous_cotHalfKernel_left hz).continuousOn

/-- The periodic Cauchy transform of the zero function vanishes identically. -/
@[simp, grind =]
theorem periodicCauchyTransform_zero (z : ℂ) : periodicCauchyTransform (0 : ℝ → E) z = 0 := by
  simp [periodicCauchyTransform_eq_cotHalfKernel]

/-- Complex scalar homogeneity of `Complex.periodicCauchyTransform`. -/
theorem periodicCauchyTransform_smul (c : ℂ) (g : ℝ → E) (z : ℂ) :
    periodicCauchyTransform (fun τ ↦ c • g τ) z = c • periodicCauchyTransform g z := by
  simp only [periodicCauchyTransform_eq_cotHalfKernel]
  rw [show (fun τ : ℝ ↦ cotHalfKernel τ z • (c • g τ)) =
      fun τ : ℝ ↦ c • (cotHalfKernel τ z • g τ) from
      funext fun τ ↦ smul_comm (cotHalfKernel τ z) c (g τ),
    intervalIntegral.integral_smul, smul_comm]

/-- Negation equivariance of `Complex.periodicCauchyTransform`. -/
theorem periodicCauchyTransform_neg (g : ℝ → E) (z : ℂ) :
    periodicCauchyTransform (fun τ ↦ -g τ) z = -periodicCauchyTransform g z := by
  simpa using periodicCauchyTransform_smul (-1 : ℂ) g z

/-- Additivity of `Complex.periodicCauchyTransform` away from the real axis. -/
theorem periodicCauchyTransform_add {g₁ g₂ : ℝ → E}
    (hg₁ : IntervalIntegrable g₁ volume 0 (2 * Real.pi))
    (hg₂ : IntervalIntegrable g₂ volume 0 (2 * Real.pi)) {z : ℂ} (hz : z.im ≠ 0) :
    periodicCauchyTransform (fun τ ↦ g₁ τ + g₂ τ) z =
      periodicCauchyTransform g₁ z + periodicCauchyTransform g₂ z := by
  simp only [periodicCauchyTransform_eq_cotHalfKernel, smul_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_cotHalfKernel_smul hg₁ hz)
    (intervalIntegrable_cotHalfKernel_smul hg₂ hz), smul_add]

/-- Subtraction compatibility of `Complex.periodicCauchyTransform` away from the real axis. -/
theorem periodicCauchyTransform_sub {g₁ g₂ : ℝ → E}
    (hg₁ : IntervalIntegrable g₁ volume 0 (2 * Real.pi))
    (hg₂ : IntervalIntegrable g₂ volume 0 (2 * Real.pi)) {z : ℂ} (hz : z.im ≠ 0) :
    periodicCauchyTransform (fun τ ↦ g₁ τ - g₂ τ) z =
      periodicCauchyTransform g₁ z - periodicCauchyTransform g₂ z := by
  simp only [periodicCauchyTransform_eq_cotHalfKernel, smul_sub]
  rw [intervalIntegral.integral_sub (intervalIntegrable_cotHalfKernel_smul hg₁ hz)
    (intervalIntegrable_cotHalfKernel_smul hg₂ hz), smul_sub]

/-- Value of `Complex.periodicCauchyTransform` on constant data in the upper half-plane. -/
theorem periodicCauchyTransform_const_of_im_pos [CompleteSpace E] (c : E) {z : ℂ}
    (hz : 0 < z.im) :
    periodicCauchyTransform (fun _ : ℝ ↦ c) z = ((2 : ℂ)⁻¹) • c := by
  rw [periodicCauchyTransform_eq_cotHalfKernel,
    intervalIntegral.integral_smul_const (fun τ ↦ cotHalfKernel (τ : ℂ) z) c,
    intervalIntegral_cotHalfKernel_of_im_pos hz, smul_smul]
  congr 1; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]; ring

/-- Value of `Complex.periodicCauchyTransform` on constant data in the lower half-plane. -/
theorem periodicCauchyTransform_const_of_im_neg [CompleteSpace E] (c : E) {z : ℂ}
    (hz : z.im < 0) :
    periodicCauchyTransform (fun _ : ℝ ↦ c) z = (-(2 : ℂ)⁻¹) • c := by
  rw [periodicCauchyTransform_eq_cotHalfKernel,
    intervalIntegral.integral_smul_const (fun τ ↦ cotHalfKernel (τ : ℂ) z) c,
    intervalIntegral_cotHalfKernel_of_im_neg hz, smul_smul]
  congr 1; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]; ring

/-- `2 * π`-periodicity of `Complex.periodicCauchyTransform` in `z`. -/
@[simp, grind =]
theorem periodicCauchyTransform_add_two_pi (g : ℝ → E) (z : ℂ) :
    periodicCauchyTransform g (z + 2 * Real.pi) = periodicCauchyTransform g z := by
  simp only [periodicCauchyTransform_eq_cotHalfKernel, cotHalfKernel_add_two_pi_right]

/-- `-2 * π`-periodicity of `Complex.periodicCauchyTransform` in `z`. -/
@[simp, grind =]
theorem periodicCauchyTransform_sub_two_pi (g : ℝ → E) (z : ℂ) :
    periodicCauchyTransform g (z - 2 * Real.pi) = periodicCauchyTransform g z := by
  simp only [periodicCauchyTransform_eq_cotHalfKernel, cotHalfKernel_sub_two_pi_right]

/-- Integer-multiple `2 * π`-periodicity of `Complex.periodicCauchyTransform`. -/
theorem periodicCauchyTransform_add_int_mul_two_pi (g : ℝ → E) (z : ℂ) (n : ℤ) :
    periodicCauchyTransform g (z + n * (2 * Real.pi)) = periodicCauchyTransform g z := by
  simp only [periodicCauchyTransform_eq_cotHalfKernel, cotHalfKernel_add_int_mul_two_pi_right]

/-- `Complex.periodicCauchyTransform g` is `2 * π`-periodic on `ℂ`. -/
theorem periodic_periodicCauchyTransform (g : ℝ → E) :
    Function.Periodic (periodicCauchyTransform g) (2 * Real.pi) :=
  fun z ↦ periodicCauchyTransform_add_two_pi g z

private lemma hasDerivAt_periodicCauchyTransform_integral {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) :
    HasDerivAt
      (fun z ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi), cotHalfKernel τ z • g τ)
      (∫ τ in (0 : ℝ)..(2 * Real.pi), (2 * Complex.sin ((τ - z₀) / 2) ^ 2)⁻¹ • g τ) z₀ := by
  let δ : ℝ := |z₀.im| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr hz₀)
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hg_int : Integrable g μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hg
  let F : ℂ → ℝ → E := fun z τ ↦ cotHalfKernel τ z • g τ
  let F' : ℂ → ℝ → E := fun z τ ↦ (2 * Complex.sin ((τ - z) / 2) ^ 2)⁻¹ • g τ
  let bound : ℝ → ℝ := fun τ ↦ (2 * Real.sinh (δ / 2) ^ 2)⁻¹ * ‖g τ‖
  have hball_im : ∀ z ∈ Metric.ball z₀ δ, δ < |z.im| := fun z hz ↦ by
    have him : |z.im - z₀.im| < δ := by
      have h1 := Complex.abs_im_le_norm (z - z₀)
      rw [Complex.sub_im] at h1
      exact h1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have htri := abs_sub_abs_le_abs_sub z₀.im z.im
    rw [abs_sub_comm] at htri
    have h2 : |z₀.im| = 2 * δ := by dsimp [δ]; ring
    linarith
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
    have hzim : z.im ≠ 0 := abs_pos.mp (hδ.trans (hball_im z hz))
    exact (continuous_cotHalfKernel_left hzim).aestronglyMeasurable.smul hg_int.aestronglyMeasurable
  have hF_int : Integrable (F z₀) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (intervalIntegrable_cotHalfKernel_smul hg hz₀)
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have hcont : Continuous fun τ : ℝ ↦ (2 * Complex.sin ((τ - z₀) / 2) ^ 2)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun τ ↦ mul_ne_zero two_ne_zero
        (pow_ne_zero 2 (sin_ne_zero_of_im_ne_zero (by simp [hz₀])))
    exact hcont.aestronglyMeasurable.smul hg_int.aestronglyMeasurable
  have h_bound : ∀ᵐ τ ∂μ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z τ‖ ≤ bound τ :=
    ae_of_all _ fun τ z hz ↦ by
      simp only [F', bound, norm_smul]
      exact mul_le_mul_of_nonneg_right
        (norm_deriv_cotHalfKernel_le hδ (by simpa using (hball_im z hz).le)) (norm_nonneg _)
  have h_diff : ∀ᵐ τ ∂μ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (F · τ) (F' z τ) z :=
    ae_of_all _ fun τ z hz ↦
      (hasDerivAt_cotHalfKernel_right
        (by simp [abs_pos.mp (hδ.trans (hball_im z hz)) |>.symm])).smul_const (g τ)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
    hF_meas hF_int hF'_meas h_bound (hg_int.norm.const_mul _) h_diff).2
  dsimp only [μ, F, F'] at key
  simp_rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le] at key
  exact key

/-- Complex derivative of `Complex.periodicCauchyTransform g` off the real axis. -/
theorem hasDerivAt_periodicCauchyTransform {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (periodicCauchyTransform g)
      ((4 * Real.pi * Complex.I)⁻¹ •
        ∫ τ in (0 : ℝ)..(2 * Real.pi), (2 * Complex.sin ((τ - z) / 2) ^ 2)⁻¹ • g τ) z :=
  (hasDerivAt_periodicCauchyTransform_integral hg hz).const_smul (4 * Real.pi * Complex.I)⁻¹

/-- `Complex.periodicCauchyTransform g` is complex differentiable on `{z : ℂ | z.im ≠ 0}`. -/
theorem differentiableOn_periodicCauchyTransform {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    DifferentiableOn ℂ (periodicCauchyTransform g) {z : ℂ | z.im ≠ 0} :=
  fun _ hz ↦ (hasDerivAt_periodicCauchyTransform hg hz).differentiableAt.differentiableWithinAt

/-- `Complex.periodicCauchyTransform g` is complex analytic on `{z : ℂ | z.im ≠ 0}`. -/
theorem analyticOnNhd_periodicCauchyTransform [CompleteSpace E] {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    AnalyticOnNhd ℂ (periodicCauchyTransform g) {z : ℂ | z.im ≠ 0} :=
  (analyticOnNhd_iff_differentiableOn
    (isOpen_compl_singleton.preimage Complex.continuous_im)).mpr
    (differentiableOn_periodicCauchyTransform hg)

private lemma complex_ofReal_smul_eq (r : ℝ) (v : E) : (r : ℂ) • v = r • v := by
  change algebraMap ℝ ℂ r • v = r • v
  exact algebraMap_smul ℂ r v

private lemma real_inv_four_pi_smul_eq (v : E) :
    (4 * Real.pi : ℂ)⁻¹ • v = (4 * Real.pi)⁻¹ • v := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
  exact complex_ofReal_smul_eq _ v

private lemma norm_periodicCauchyTransform_sub_limit_aux {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hsz : 0 < s * z.im) :
    ‖periodicCauchyTransform g z -
        s • ((4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ)‖ ≤
      (2 * Real.pi)⁻¹ * (Real.exp (-(s * z.im)) / (1 - Real.exp (-(s * z.im)))) *
        ∫ τ in (0 : ℝ)..(2 * Real.pi), ‖g τ‖ := by
  have hz : z.im ≠ 0 := fun h0 ↦ by simp [h0] at hsz
  have hker : ∀ τ : ℝ, ‖cotHalfKernel τ z - (s : ℂ) * Complex.I‖ ≤
      2 * Real.exp (-(s * z.im)) / (1 - Real.exp (-(s * z.im))) := fun τ ↦ by
    rcases hs with rfl | rfl
    · simpa using norm_cotHalfKernel_sub_I_le (τ := (τ : ℂ)) (z := z) (by simpa using hsz)
    · simpa [sub_eq_add_neg] using
        norm_cotHalfKernel_add_I_le (τ := (τ : ℂ)) (z := z) (by simpa using hsz)
  have hint_c : IntervalIntegrable (fun τ : ℝ ↦ cotHalfKernel τ z • g τ) volume 0 (2 * Real.pi) :=
    intervalIntegrable_cotHalfKernel_smul hg hz
  have hint_s : IntervalIntegrable (fun τ : ℝ ↦ ((s : ℂ) * Complex.I) • g τ)
      volume 0 (2 * Real.pi) := hg.continuousOn_smul continuousOn_const
  have hint_diff : IntervalIntegrable (fun τ : ℝ ↦ (cotHalfKernel τ z - (s : ℂ) * Complex.I) • g τ)
      volume 0 (2 * Real.pi) :=
    hg.continuousOn_smul ((continuous_cotHalfKernel_left hz).sub continuous_const).continuousOn
  have hdiff : periodicCauchyTransform g z -
      s • ((4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ) =
      (4 * Real.pi * Complex.I)⁻¹ •
        ∫ τ in (0 : ℝ)..(2 * Real.pi), (cotHalfKernel τ z - (s : ℂ) * Complex.I) • g τ := by
    rw [periodicCauchyTransform_eq_cotHalfKernel, ← real_inv_four_pi_smul_eq,
      ← complex_ofReal_smul_eq s]
    have hcoeff : (s : ℂ) • ((4 * Real.pi : ℂ)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ) =
        (4 * Real.pi * Complex.I)⁻¹ •
          ∫ τ in (0 : ℝ)..(2 * Real.pi), ((s : ℂ) * Complex.I) • g τ := by
      rw [intervalIntegral.integral_smul, smul_smul, smul_smul]
      congr 1; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hcoeff, ← smul_sub, ← intervalIntegral.integral_sub hint_c hint_s]
    congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ (sub_smul _ _ _).symm
  have hnorm_c : ‖(4 * Real.pi * Complex.I : ℂ)⁻¹‖ = (4 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  have hnorm_int :
      ‖∫ τ in (0 : ℝ)..(2 * Real.pi), (cotHalfKernel τ z - (s : ℂ) * Complex.I) • g τ‖ ≤
        (2 * Real.exp (-(s * z.im)) / (1 - Real.exp (-(s * z.im)))) *
          ∫ τ in (0 : ℝ)..(2 * Real.pi), ‖g τ‖ := by
    calc ‖∫ τ in (0 : ℝ)..(2 * Real.pi), (cotHalfKernel τ z - (s : ℂ) * Complex.I) • g τ‖
        ≤ ∫ τ in (0 : ℝ)..(2 * Real.pi), ‖(cotHalfKernel τ z - (s : ℂ) * Complex.I) • g τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      _ ≤ ∫ τ in (0 : ℝ)..(2 * Real.pi),
            (2 * Real.exp (-(s * z.im)) / (1 - Real.exp (-(s * z.im)))) * ‖g τ‖ := by
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
            hint_diff.norm (hg.norm.const_mul _) fun τ _ ↦ ?_
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hker τ) (norm_nonneg _)
      _ = (2 * Real.exp (-(s * z.im)) / (1 - Real.exp (-(s * z.im)))) *
            ∫ τ in (0 : ℝ)..(2 * Real.pi), ‖g τ‖ := intervalIntegral.integral_const_mul _ _
  rw [hdiff, norm_smul, hnorm_c]
  calc (4 * Real.pi)⁻¹ *
        ‖∫ τ in (0 : ℝ)..(2 * Real.pi), (cotHalfKernel τ z - (s : ℂ) * Complex.I) • g τ‖
      ≤ (4 * Real.pi)⁻¹ * ((2 * Real.exp (-(s * z.im)) / (1 - Real.exp (-(s * z.im)))) *
          ∫ τ in (0 : ℝ)..(2 * Real.pi), ‖g τ‖) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = (2 * Real.pi)⁻¹ * (Real.exp (-(s * z.im)) / (1 - Real.exp (-(s * z.im)))) *
          ∫ τ in (0 : ℝ)..(2 * Real.pi), ‖g τ‖ := by ring

/-- Quantitative upper-half-plane decay estimate for `Complex.periodicCauchyTransform g`. -/
theorem norm_periodicCauchyTransform_sub_im_atTop_le {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} (hz : 0 < z.im) :
    ‖periodicCauchyTransform g z - (4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ‖ ≤
      (2 * Real.pi)⁻¹ * (Real.exp (-z.im) / (1 - Real.exp (-z.im))) *
        ∫ τ in (0 : ℝ)..(2 * Real.pi), ‖g τ‖ := by
  simpa using norm_periodicCauchyTransform_sub_limit_aux hg (Or.inl rfl) (by simpa using hz)

/-- Quantitative lower-half-plane decay estimate for `Complex.periodicCauchyTransform g`. -/
theorem norm_periodicCauchyTransform_sub_im_atBot_le {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} (hz : z.im < 0) :
    ‖periodicCauchyTransform g z - (-(4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ)‖ ≤
      (2 * Real.pi)⁻¹ * (Real.exp z.im / (1 - Real.exp z.im)) *
        ∫ τ in (0 : ℝ)..(2 * Real.pi), ‖g τ‖ := by
  simpa using norm_periodicCauchyTransform_sub_limit_aux hg (Or.inr rfl) (by linarith)

/-- Limit of `Complex.periodicCauchyTransform g z` as `z.im → +∞`. -/
theorem tendsto_periodicCauchyTransform_im_atTop {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    Tendsto (periodicCauchyTransform g) (Filter.comap Complex.im Filter.atTop)
      (𝓝 ((4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ)) := by
  let M : ℝ := (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), ‖g τ‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : Tendsto (fun z : ℂ ↦ Real.exp (-z.im)) (Filter.comap Complex.im Filter.atTop)
      (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp tendsto_comap
  have hlim : Tendsto (fun z : ℂ ↦ M * (Real.exp (-z.im) / (1 - Real.exp (-z.im))))
      (Filter.comap Complex.im Filter.atTop) (𝓝 0) := by
    simpa using (hexp.div (tendsto_const_nhds.sub hexp) (by norm_num)).const_mul M
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
  exact le_of_le_of_eq (norm_periodicCauchyTransform_sub_im_atTop_le hg hz) (by dsimp [M]; ring)

/-- Limit of `Complex.periodicCauchyTransform g z` as `z.im → -∞`. -/
theorem tendsto_periodicCauchyTransform_im_atBot {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    Tendsto (periodicCauchyTransform g) (Filter.comap Complex.im Filter.atBot)
      (𝓝 (-(4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ)) := by
  let M : ℝ := (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), ‖g τ‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : Tendsto (fun z : ℂ ↦ Real.exp z.im) (Filter.comap Complex.im Filter.atBot) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_comap
  have hlim : Tendsto (fun z : ℂ ↦ M * (Real.exp z.im / (1 - Real.exp z.im)))
      (Filter.comap Complex.im Filter.atBot) (𝓝 0) := by
    simpa using (hexp.div (tendsto_const_nhds.sub hexp) (by norm_num)).const_mul M
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [preimage_mem_comap (Iio_mem_atBot (0 : ℝ))] with z (hz : z.im < 0)
  exact le_of_le_of_eq (norm_periodicCauchyTransform_sub_im_atBot_le hg hz) (by dsimp [M]; ring)

private lemma hasSum_periodicCauchyTransform_aux {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hsz : 0 < s * z.im) :
    HasSum
      (fun k : ℕ ↦
        (Complex.exp (Complex.I * (s : ℂ) * (k + 1 : ℕ) * z)) •
          (((s : ℂ) * (2 * Real.pi : ℂ)⁻¹) •
            ∫ τ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-Complex.I * (s : ℂ) * (k + 1 : ℕ) * τ) • g τ))
      (periodicCauchyTransform g z -
        s • ((4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ)) := by
  have hz : z.im ≠ 0 := fun h0 ↦ by simp [h0] at hsz
  let F : ℕ → ℝ → E := fun k τ ↦
    ((s : ℂ) * (2 * Real.pi : ℂ)⁻¹) •
      ((Complex.exp (Complex.I * (s : ℂ) * (k + 1 : ℕ) * z) *
        Complex.exp (-Complex.I * (s : ℂ) * (k + 1 : ℕ) * τ)) • g τ)
  let r : ℝ := Real.exp (-(s * z.im))
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hsz)
  let bound : ℕ → ℝ → ℝ := fun k τ ↦ (2 * Real.pi)⁻¹ * r ^ (k + 1) * ‖g τ‖
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ι 0 (2 * Real.pi))) := by
    rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hg).1
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Ι 0 (2 * Real.pi))) := fun k ↦ by
    have hc : Continuous fun τ : ℝ ↦ ((s : ℂ) * (2 * Real.pi : ℂ)⁻¹) *
        (Complex.exp (Complex.I * (s : ℂ) * (k + 1 : ℕ) * z) *
          Complex.exp (-Complex.I * (s : ℂ) * (k + 1 : ℕ) * τ)) := by fun_prop
    have hsm : AEStronglyMeasurable (fun τ : ℝ ↦ (((s : ℂ) * (2 * Real.pi : ℂ)⁻¹) *
        (Complex.exp (Complex.I * (s : ℂ) * (k + 1 : ℕ) * z) *
          Complex.exp (-Complex.I * (s : ℂ) * (k + 1 : ℕ) * τ))) • g τ)
        (volume.restrict (Ι 0 (2 * Real.pi))) :=
      (hc.aestronglyMeasurable (μ := volume.restrict (Ι 0 (2 * Real.pi)))).smul hg_meas
    refine hsm.congr (ae_of_all _ fun τ ↦ ?_)
    dsimp [F]; rw [smul_smul]
  have h_bound : ∀ k, ∀ᵐ τ ∂volume, τ ∈ Ι 0 (2 * Real.pi) → ‖F k τ‖ ≤ bound k τ := fun k ↦
    ae_of_all _ fun τ _ ↦ by
      have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      simp only [F, bound, norm_smul, Complex.norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, hsabs, one_mul, Real.norm_of_nonneg Real.pi_pos.le,
        (by norm_num : ‖(2 : ℂ)‖ = 2)]
      have hn1 : ‖Complex.exp (Complex.I * (s : ℂ) * (k + 1 : ℕ) * z)‖ = r ^ (k + 1) := by
        rw [Complex.norm_exp, show (Complex.I * (s : ℂ) * ((k + 1 : ℕ) : ℂ) * z).re =
          ((k + 1 : ℕ) : ℝ) * (-(s * z.im)) by simp [Complex.mul_re]; ring, Real.exp_natCast_mul]
      have hn2 : ‖Complex.exp (-Complex.I * (s : ℂ) * (k + 1 : ℕ) * (τ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (s : ℂ) * ((k + 1 : ℕ) : ℂ) * (τ : ℂ) =
          Complex.I * (-(s * ((k + 1 : ℕ) : ℝ) * τ) : ℝ) by push_cast; ring]
        exact Complex.norm_exp_I_mul_ofReal _
      rw [hn1, hn2, mul_one, mul_assoc]
  have h_sum_bound : ∀ τ, Summable fun k : ℕ ↦ bound k τ := fun τ ↦
    ((((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left r).congr
      fun k ↦ by rw [← pow_succ']).mul_left (2 * Real.pi)⁻¹).mul_right ‖g τ‖
  have h_bound_int : IntervalIntegrable (fun τ ↦ ∑' k : ℕ, bound k τ) volume 0 (2 * Real.pi) := by
    have hts : (fun τ ↦ ∑' k : ℕ, bound k τ) =
        fun τ ↦ ((2 * Real.pi)⁻¹ * ∑' k : ℕ, r ^ (k + 1)) * ‖g τ‖ := by
      ext τ; simp only [bound, tsum_mul_right, tsum_mul_left]
    rw [hts]; exact hg.norm.const_mul _
  have h_lim : ∀ᵐ τ ∂volume, τ ∈ Ι 0 (2 * Real.pi) →
      HasSum (fun k : ℕ ↦ F k τ)
        ((4 * Real.pi * Complex.I)⁻¹ • (cotHalfKernel τ z • g τ) -
          s • ((4 * Real.pi)⁻¹ • g τ)) := ae_of_all _ fun τ _ ↦ by
    have hker0 : HasSum
        (fun k : ℕ ↦ 2 * (s : ℂ) * Complex.I *
          (Complex.exp (Complex.I * (s : ℂ) * (k + 1 : ℕ) * z) *
            Complex.exp (-Complex.I * (s : ℂ) * (k + 1 : ℕ) * τ)))
        (cotHalfKernel τ z - (s : ℂ) * Complex.I) := by
      rcases hs with rfl | rfl
      · simpa using hasSum_cotHalfKernel_sub_I_of_im_lt (τ := (τ : ℂ)) (z := z)
          (by simpa using hsz)
      · simpa [sub_eq_add_neg] using hasSum_cotHalfKernel_add_I_of_lt_im (τ := (τ : ℂ)) (z := z)
          (by simpa using hsz)
    have hker := (hker0.const_smul (4 * Real.pi * Complex.I)⁻¹).smul_const (g τ)
    refine hker.congr_fun (fun k ↦ ?_) |>.trans_eq ?_
    · simp only [F, smul_eq_mul, smul_smul]; congr 1
      field_simp [Real.pi_ne_zero, Complex.I_ne_zero]; ring
    · congr 1
      rw [← real_inv_four_pi_smul_eq, ← complex_ofReal_smul_eq s, smul_eq_mul, mul_sub, sub_smul,
        smul_smul, smul_smul]
      congr 2; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound (ae_of_all _ fun τ _ ↦ h_sum_bound τ) h_bound_int h_lim
  refine hsum.congr_fun (fun k ↦ ?_) |>.trans_eq ?_
  · have hF_eq : F k = fun τ : ℝ ↦
        (Complex.exp (Complex.I * (s : ℂ) * (k + 1 : ℕ) * z) * ((s : ℂ) * (2 * Real.pi : ℂ)⁻¹)) •
          (Complex.exp (-Complex.I * (s : ℂ) * (k + 1 : ℕ) * τ) • g τ) := by
      ext τ; simp only [F, smul_smul]; ring_nf
    rw [hF_eq, intervalIntegral.integral_smul, smul_smul]
  · have hint_c : IntervalIntegrable (fun τ : ℝ ↦ (4 * Real.pi * Complex.I)⁻¹ •
        (cotHalfKernel τ z • g τ)) volume 0 (2 * Real.pi) :=
      (intervalIntegrable_cotHalfKernel_smul hg hz).smul _
    have hint_s : IntervalIntegrable (fun τ : ℝ ↦ s • ((4 * Real.pi)⁻¹ • g τ))
        volume 0 (2 * Real.pi) := (hg.smul _).smul _
    change 𝓝 (∫ τ in (0 : ℝ)..(2 * Real.pi),
        ((4 * Real.pi * Complex.I)⁻¹ • (cotHalfKernel τ z • g τ) -
          s • ((4 * Real.pi)⁻¹ • g τ))) = _
    rw [intervalIntegral.integral_sub hint_c hint_s, intervalIntegral.integral_smul,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul,
      periodicCauchyTransform_eq_cotHalfKernel]

/-- Upper-half-plane Fourier `HasSum` expansion of
`periodicCauchyTransform g z - (4 * π)⁻¹ • ∫ g`. -/
theorem hasSum_periodicCauchyTransform_sub_of_im_pos {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} (hz : 0 < z.im) :
    HasSum
      (fun k : ℕ ↦ Complex.exp (Complex.I * (k + 1 : ℕ) * z) • ((2 * Real.pi : ℂ)⁻¹ •
        ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k + 1 : ℕ) * τ) • g τ))
      (periodicCauchyTransform g z - (4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ) := by
  simpa using hasSum_periodicCauchyTransform_aux hg (Or.inl rfl) (by simpa using hz)

/-- Full `ℕ`-indexed upper-half-plane Fourier `HasSum` expansion of
`Complex.periodicCauchyTransform`. -/
theorem hasSum_periodicCauchyTransform_of_im_pos {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} (hz : 0 < z.im) :
    HasSum
      (fun k : ℕ ↦
        if k = 0 then (4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ
        else Complex.exp (Complex.I * (k : ℕ) * z) • ((2 * Real.pi : ℂ)⁻¹ •
          ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℕ) * τ) • g τ))
      (periodicCauchyTransform g z) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.sum_range_one] using hasSum_periodicCauchyTransform_sub_of_im_pos hg hz

/-- Closed-form `tsum` upper-half-plane Fourier expansion of `Complex.periodicCauchyTransform`. -/
theorem periodicCauchyTransform_eq_tsum_of_im_pos {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} (hz : 0 < z.im) :
    periodicCauchyTransform g z =
      (4 * Real.pi)⁻¹ • (∫ τ in (0 : ℝ)..(2 * Real.pi), g τ) +
        ∑' k : ℕ, Complex.exp (Complex.I * (k + 1 : ℕ) * z) • ((2 * Real.pi : ℂ)⁻¹ •
          ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k + 1 : ℕ) * τ) • g τ) :=
  eq_add_of_sub_eq' (hasSum_periodicCauchyTransform_sub_of_im_pos hg hz).tsum_eq.symm

/-- Lower-half-plane Fourier `HasSum` expansion of
`periodicCauchyTransform g z + (4 * π)⁻¹ • ∫ g`. -/
theorem hasSum_periodicCauchyTransform_add_of_im_neg {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} (hz : z.im < 0) :
    HasSum
      (fun k : ℕ ↦ -(Complex.exp (-Complex.I * (k + 1 : ℕ) * z) • ((2 * Real.pi : ℂ)⁻¹ •
        ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k + 1 : ℕ) * τ) • g τ)))
      (periodicCauchyTransform g z + (4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ) := by
  simpa [neg_smul, smul_neg, sub_neg_eq_add] using
    hasSum_periodicCauchyTransform_aux hg (Or.inr rfl) (by linarith)

/-- Full `ℕ`-indexed lower-half-plane Fourier `HasSum` expansion of
`Complex.periodicCauchyTransform`. -/
theorem hasSum_periodicCauchyTransform_of_im_neg {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} (hz : z.im < 0) :
    HasSum
      (fun k : ℕ ↦
        if k = 0 then -((4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ)
        else -(Complex.exp (-Complex.I * (k : ℕ) * z) • ((2 * Real.pi : ℂ)⁻¹ •
          ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℕ) * τ) • g τ)))
      (periodicCauchyTransform g z) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.sum_range_one, sub_neg_eq_add] using
    hasSum_periodicCauchyTransform_add_of_im_neg hg hz

/-- Closed-form `tsum` lower-half-plane Fourier expansion of `Complex.periodicCauchyTransform`. -/
theorem periodicCauchyTransform_eq_tsum_of_im_neg {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) {z : ℂ} (hz : z.im < 0) :
    periodicCauchyTransform g z =
      -((4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ) -
        ∑' k : ℕ, Complex.exp (-Complex.I * (k + 1 : ℕ) * z) • ((2 * Real.pi : ℂ)⁻¹ •
          ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k + 1 : ℕ) * τ) • g τ) := by
  have h := (hasSum_periodicCauchyTransform_add_of_im_neg hg hz).tsum_eq
  rw [tsum_neg] at h
  calc periodicCauchyTransform g z
      = (periodicCauchyTransform g z + (4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ) -
          (4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ := by abel
    _ = -∑' k : ℕ, Complex.exp (-Complex.I * (k + 1 : ℕ) * z) • ((2 * Real.pi : ℂ)⁻¹ •
            ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k + 1 : ℕ) * τ) • g τ) -
          (4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ := by rw [← h]
    _ = -((4 * Real.pi)⁻¹ • ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ) -
          ∑' k : ℕ, Complex.exp (-Complex.I * (k + 1 : ℕ) * z) • ((2 * Real.pi : ℂ)⁻¹ •
            ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k + 1 : ℕ) * τ) • g τ) := by
        abel

end PeriodicCauchyTransform

/-! ### Part 3: Horizontal-Line and Strip-Boundary Periodic Cauchy Integrals -/

section StripBoundaryCauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Periodic Cauchy integral along the horizontal line `Im τ = y₀`:
`(4 * π * I)⁻¹ • ∫ x in 0..(2 * π), cot (((x + y₀ * I) - z) / 2) • g x`. -/
noncomputable def periodicLineCauchyTransform (y₀ : ℝ) (g : ℝ → E) (z : ℂ) : E :=
  (4 * Real.pi * Complex.I)⁻¹ •
    ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.cot (((x : ℂ) + (y₀ : ℂ) * Complex.I - z) / 2) • g x

/-- Definitional formula for `Complex.periodicLineCauchyTransform`. -/
theorem periodicLineCauchyTransform_def (y₀ : ℝ) (g : ℝ → E) (z : ℂ) :
    periodicLineCauchyTransform y₀ g z =
      (4 * Real.pi * Complex.I)⁻¹ •
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.cot (((x : ℂ) + (y₀ : ℂ) * Complex.I - z) / 2) • g x := rfl

/-- Reduction of `Complex.periodicLineCauchyTransform` at height `y₀` to a vertical shift of
`Complex.periodicCauchyTransform`. -/
theorem periodicLineCauchyTransform_eq_periodicCauchyTransform (y₀ : ℝ) (g : ℝ → E) (z : ℂ) :
    periodicLineCauchyTransform y₀ g z = periodicCauchyTransform g (z - (y₀ : ℂ) * Complex.I) := by
  rw [periodicLineCauchyTransform_def, periodicCauchyTransform_def]
  refine congr_arg ((4 * Real.pi * Complex.I)⁻¹ • ·) (intervalIntegral.integral_congr fun x _ ↦ ?_)
  rw [show ((x : ℂ) + (y₀ : ℂ) * Complex.I - z) / 2 =
    ((x : ℂ) - (z - (y₀ : ℂ) * Complex.I)) / 2 by ring]

/-- `Complex.periodicLineCauchyTransform` at height `0` equals `Complex.periodicCauchyTransform`. -/
@[simp, grind =]
theorem periodicLineCauchyTransform_zero_height (g : ℝ → E) (z : ℂ) :
    periodicLineCauchyTransform 0 g z = periodicCauchyTransform g z := by
  simp [periodicLineCauchyTransform_eq_periodicCauchyTransform]

/-- The shifted-line periodic Cauchy transform of the zero function vanishes identically. -/
@[simp, grind =]
theorem periodicLineCauchyTransform_zero (y₀ : ℝ) (z : ℂ) :
    periodicLineCauchyTransform y₀ (0 : ℝ → E) z = 0 := by
  simp [periodicLineCauchyTransform_eq_periodicCauchyTransform]

/-- `2 * π`-periodicity of `Complex.periodicLineCauchyTransform`. -/
@[simp, grind =]
theorem periodicLineCauchyTransform_add_two_pi (y₀ : ℝ) (g : ℝ → E) (z : ℂ) :
    periodicLineCauchyTransform y₀ g (z + 2 * Real.pi) = periodicLineCauchyTransform y₀ g z := by
  rw [periodicLineCauchyTransform_eq_periodicCauchyTransform,
    periodicLineCauchyTransform_eq_periodicCauchyTransform,
    show z + 2 * (Real.pi : ℂ) - (y₀ : ℂ) * Complex.I =
      (z - (y₀ : ℂ) * Complex.I) + 2 * Real.pi by ring,
    periodicCauchyTransform_add_two_pi]

/-- `-2 * π`-periodicity of `Complex.periodicLineCauchyTransform`. -/
@[simp, grind =]
theorem periodicLineCauchyTransform_sub_two_pi (y₀ : ℝ) (g : ℝ → E) (z : ℂ) :
    periodicLineCauchyTransform y₀ g (z - 2 * Real.pi) = periodicLineCauchyTransform y₀ g z := by
  rw [periodicLineCauchyTransform_eq_periodicCauchyTransform,
    periodicLineCauchyTransform_eq_periodicCauchyTransform,
    show z - 2 * (Real.pi : ℂ) - (y₀ : ℂ) * Complex.I =
      (z - (y₀ : ℂ) * Complex.I) - 2 * Real.pi by ring,
    periodicCauchyTransform_sub_two_pi]

/-- Complex scalar homogeneity of `Complex.periodicLineCauchyTransform`. -/
theorem periodicLineCauchyTransform_smul (y₀ : ℝ) (c : ℂ) (g : ℝ → E) (z : ℂ) :
    periodicLineCauchyTransform y₀ (fun x ↦ c • g x) z =
      c • periodicLineCauchyTransform y₀ g z := by
  simp only [periodicLineCauchyTransform_eq_periodicCauchyTransform, periodicCauchyTransform_smul]

/-- Complex differentiability of `Complex.periodicLineCauchyTransform y₀ g` off
`{z : ℂ | z.im = y₀}`. -/
theorem differentiableOn_periodicLineCauchyTransform {y₀ : ℝ} {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    DifferentiableOn ℂ (periodicLineCauchyTransform y₀ g) {z : ℂ | z.im ≠ y₀} := by
  rw [show periodicLineCauchyTransform y₀ g =
      fun z ↦ periodicCauchyTransform g (z - (y₀ : ℂ) * Complex.I) from
      funext (periodicLineCauchyTransform_eq_periodicCauchyTransform y₀ g)]
  refine (differentiableOn_periodicCauchyTransform hg).comp
    (differentiable_id.sub (differentiable_const _)).differentiableOn fun z hz ↦ ?_
  simpa [sub_ne_zero] using hz

/-- Limit of `Complex.periodicLineCauchyTransform y₀ g z` as `z.im → +∞`. -/
theorem tendsto_periodicLineCauchyTransform_im_atTop (y₀ : ℝ) {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    Tendsto (periodicLineCauchyTransform y₀ g) (Filter.comap Complex.im Filter.atTop)
      (𝓝 ((4 * Real.pi)⁻¹ • ∫ x in (0 : ℝ)..(2 * Real.pi), g x)) := by
  rw [show periodicLineCauchyTransform y₀ g =
      fun z ↦ periodicCauchyTransform g (z - (y₀ : ℂ) * Complex.I) from
      funext (periodicLineCauchyTransform_eq_periodicCauchyTransform y₀ g)]
  refine (tendsto_periodicCauchyTransform_im_atTop hg).comp ?_
  rw [tendsto_comap_iff]
  simp_rw [Function.comp_def, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ (-y₀) tendsto_comap

/-- Limit of `Complex.periodicLineCauchyTransform y₀ g z` as `z.im → -∞`. -/
theorem tendsto_periodicLineCauchyTransform_im_atBot (y₀ : ℝ) {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    Tendsto (periodicLineCauchyTransform y₀ g) (Filter.comap Complex.im Filter.atBot)
      (𝓝 (-(4 * Real.pi)⁻¹ • ∫ x in (0 : ℝ)..(2 * Real.pi), g x)) := by
  rw [show periodicLineCauchyTransform y₀ g =
      fun z ↦ periodicCauchyTransform g (z - (y₀ : ℂ) * Complex.I) from
      funext (periodicLineCauchyTransform_eq_periodicCauchyTransform y₀ g)]
  refine (tendsto_periodicCauchyTransform_im_atBot hg).comp ?_
  rw [tendsto_comap_iff]
  simp_rw [Function.comp_def, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, sub_eq_add_neg]
  exact tendsto_atBot_add_const_right _ (-y₀) tendsto_comap

/-- Oriented horizontal strip boundary integral over `[0, 2 * π] × {±r}`:
`(∫ x in 0..(2 * π), F (x - r * I)) - (∫ x in 0..(2 * π), F (x + r * I))`. -/
noncomputable def stripBoundaryIntegral (r : ℝ) (F : ℂ → E) : E :=
  (∫ x in (0 : ℝ)..(2 * Real.pi), F (x - r * Complex.I)) -
    (∫ x in (0 : ℝ)..(2 * Real.pi), F (x + r * Complex.I))

/-- Definitional formula for `Complex.stripBoundaryIntegral`. -/
theorem stripBoundaryIntegral_def (r : ℝ) (F : ℂ → E) :
    stripBoundaryIntegral r F =
      (∫ x in (0 : ℝ)..(2 * Real.pi), F (x - r * Complex.I)) -
        (∫ x in (0 : ℝ)..(2 * Real.pi), F (x + r * Complex.I)) := rfl

/-- The strip boundary integral of the zero function vanishes. -/
@[simp, grind =]
theorem stripBoundaryIntegral_zero (r : ℝ) : stripBoundaryIntegral r (0 : ℂ → E) = 0 := by
  simp [stripBoundaryIntegral_def]

/-- The strip boundary integral at height `0` vanishes identically. -/
@[simp, grind =]
theorem stripBoundaryIntegral_zero_height (F : ℂ → E) : stripBoundaryIntegral 0 F = 0 := by
  simp [stripBoundaryIntegral_def]

/-- Reversing the strip half-height negates `Complex.stripBoundaryIntegral`. -/
@[simp, grind =]
theorem stripBoundaryIntegral_neg_height (r : ℝ) (F : ℂ → E) :
    stripBoundaryIntegral (-r) F = -stripBoundaryIntegral r F := by
  simp only [stripBoundaryIntegral_def, Complex.ofReal_neg, neg_mul, sub_neg_eq_add,
    ← sub_eq_add_neg, neg_sub]

/-- Scalar homogeneity of `Complex.stripBoundaryIntegral`. -/
theorem stripBoundaryIntegral_smul (r : ℝ) (c : ℂ) (F : ℂ → E) :
    stripBoundaryIntegral r (fun w ↦ c • F w) = c • stripBoundaryIntegral r F := by
  simp only [stripBoundaryIntegral_def, intervalIntegral.integral_smul, smul_sub]

/-- Negation equivariance of `Complex.stripBoundaryIntegral`. -/
theorem stripBoundaryIntegral_neg (r : ℝ) (F : ℂ → E) :
    stripBoundaryIntegral r (fun w ↦ -F w) = -stripBoundaryIntegral r F := by
  simpa using stripBoundaryIntegral_smul r (-1 : ℂ) F

/-- Additivity of `Complex.stripBoundaryIntegral`. -/
theorem stripBoundaryIntegral_add {r : ℝ} {F₁ F₂ : ℂ → E}
    (hb₁ : IntervalIntegrable (fun x : ℝ ↦ F₁ (x - r * Complex.I)) volume 0 (2 * Real.pi))
    (ht₁ : IntervalIntegrable (fun x : ℝ ↦ F₁ (x + r * Complex.I)) volume 0 (2 * Real.pi))
    (hb₂ : IntervalIntegrable (fun x : ℝ ↦ F₂ (x - r * Complex.I)) volume 0 (2 * Real.pi))
    (ht₂ : IntervalIntegrable (fun x : ℝ ↦ F₂ (x + r * Complex.I)) volume 0 (2 * Real.pi)) :
    stripBoundaryIntegral r (fun w ↦ F₁ w + F₂ w) =
      stripBoundaryIntegral r F₁ + stripBoundaryIntegral r F₂ := by
  simp only [stripBoundaryIntegral_def]
  rw [intervalIntegral.integral_add hb₁ hb₂, intervalIntegral.integral_add ht₁ ht₂]; abel

/-- Periodic strip-boundary Cauchy integral of `F : ℂ → E` at half-height `r`:
`(4 * π * I)⁻¹ • stripBoundaryIntegral r (fun τ ↦ cot ((τ - z) / 2) • F τ)`. -/
noncomputable def stripBoundaryCauchy (r : ℝ) (F : ℂ → E) (z : ℂ) : E :=
  (4 * Real.pi * Complex.I)⁻¹ •
    stripBoundaryIntegral r (fun τ ↦ Complex.cot ((τ - z) / 2) • F τ)

/-- Definitional formula for `Complex.stripBoundaryCauchy`. -/
theorem stripBoundaryCauchy_def (r : ℝ) (F : ℂ → E) (z : ℂ) :
    stripBoundaryCauchy r F z =
      (4 * Real.pi * Complex.I)⁻¹ •
        stripBoundaryIntegral r (fun τ ↦ Complex.cot ((τ - z) / 2) • F τ) := rfl

/-- Decomposition of `Complex.stripBoundaryCauchy` as the difference of lower and upper
horizontal-line periodic Cauchy transforms. -/
theorem stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform (r : ℝ) (F : ℂ → E) (z : ℂ) :
    stripBoundaryCauchy r F z =
      periodicLineCauchyTransform (-r) (fun x : ℝ ↦ F (x - r * Complex.I)) z -
        periodicLineCauchyTransform r (fun x : ℝ ↦ F (x + r * Complex.I)) z := by
  simp only [stripBoundaryCauchy_def, stripBoundaryIntegral_def, periodicLineCauchyTransform_def,
    smul_sub, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]

/-- The strip-boundary Cauchy integral of `0` vanishes identically. -/
@[simp, grind =]
theorem stripBoundaryCauchy_zero (r : ℝ) (z : ℂ) : stripBoundaryCauchy r (0 : ℂ → E) z = 0 := by
  simp [stripBoundaryCauchy_def, stripBoundaryIntegral_def]

/-- The strip-boundary Cauchy integral at height `0` vanishes identically. -/
@[simp, grind =]
theorem stripBoundaryCauchy_zero_height (F : ℂ → E) (z : ℂ) : stripBoundaryCauchy 0 F z = 0 := by
  simp [stripBoundaryCauchy_def]

/-- Reversing the strip half-height negates `Complex.stripBoundaryCauchy`. -/
@[simp, grind =]
theorem stripBoundaryCauchy_neg_height (r : ℝ) (F : ℂ → E) (z : ℂ) :
    stripBoundaryCauchy (-r) F z = -stripBoundaryCauchy r F z := by
  simp only [stripBoundaryCauchy_def, stripBoundaryIntegral_neg_height, smul_neg]

/-- `2 * π`-periodicity of `Complex.stripBoundaryCauchy` in `z`. -/
@[simp, grind =]
theorem stripBoundaryCauchy_add_two_pi (r : ℝ) (F : ℂ → E) (z : ℂ) :
    stripBoundaryCauchy r F (z + 2 * Real.pi) = stripBoundaryCauchy r F z := by
  simp only [stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform,
    periodicLineCauchyTransform_add_two_pi]

/-- `-2 * π`-periodicity of `Complex.stripBoundaryCauchy` in `z`. -/
@[simp, grind =]
theorem stripBoundaryCauchy_sub_two_pi (r : ℝ) (F : ℂ → E) (z : ℂ) :
    stripBoundaryCauchy r F (z - 2 * Real.pi) = stripBoundaryCauchy r F z := by
  simp only [stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform,
    periodicLineCauchyTransform_sub_two_pi]

/-- Complex scalar homogeneity of `Complex.stripBoundaryCauchy`. -/
theorem stripBoundaryCauchy_smul (r : ℝ) (c : ℂ) (F : ℂ → E) (z : ℂ) :
    stripBoundaryCauchy r (fun w ↦ c • F w) z = c • stripBoundaryCauchy r F z := by
  simp only [stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform,
    periodicLineCauchyTransform_smul, smul_sub]

/-- Complex differentiability of `Complex.stripBoundaryCauchy r F` off
`{z : ℂ | z.im = r ∨ z.im = -r}`. -/
theorem differentiableOn_stripBoundaryCauchy {r : ℝ} {F : ℂ → E}
    (hbot : IntervalIntegrable (fun x : ℝ ↦ F (x - r * Complex.I)) volume 0 (2 * Real.pi))
    (htop : IntervalIntegrable (fun x : ℝ ↦ F (x + r * Complex.I)) volume 0 (2 * Real.pi)) :
    DifferentiableOn ℂ (stripBoundaryCauchy r F) {z : ℂ | z.im = r ∨ z.im = -r}ᶜ := by
  rw [show stripBoundaryCauchy r F = fun z ↦
      periodicLineCauchyTransform (-r) (fun x : ℝ ↦ F (x - r * Complex.I)) z -
        periodicLineCauchyTransform r (fun x : ℝ ↦ F (x + r * Complex.I)) z from
      funext (stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform r F)]
  refine ((differentiableOn_periodicLineCauchyTransform hbot).mono ?_).sub
    ((differentiableOn_periodicLineCauchyTransform htop).mono ?_)
  · exact fun z hz hEq ↦ hz (Or.inr hEq)
  · exact fun z hz hEq ↦ hz (Or.inl hEq)

/-- Complex analyticity of `Complex.stripBoundaryCauchy r F` off
`{z : ℂ | z.im = r ∨ z.im = -r}`. -/
theorem analyticOnNhd_stripBoundaryCauchy [CompleteSpace E] {r : ℝ} {F : ℂ → E}
    (hbot : IntervalIntegrable (fun x : ℝ ↦ F (x - r * Complex.I)) volume 0 (2 * Real.pi))
    (htop : IntervalIntegrable (fun x : ℝ ↦ F (x + r * Complex.I)) volume 0 (2 * Real.pi)) :
    AnalyticOnNhd ℂ (stripBoundaryCauchy r F) {z : ℂ | z.im = r ∨ z.im = -r}ᶜ :=
  (analyticOnNhd_iff_differentiableOn
    ((isClosed_singleton.preimage Complex.continuous_im).union
      (isClosed_singleton.preimage Complex.continuous_im)).isOpen_compl).mpr
    (differentiableOn_stripBoundaryCauchy hbot htop)

/-- Limit of `Complex.stripBoundaryCauchy r F z` as `z.im → +∞`. -/
theorem tendsto_stripBoundaryCauchy_im_atTop {r : ℝ} {F : ℂ → E}
    (hbot : IntervalIntegrable (fun x : ℝ ↦ F (x - r * Complex.I)) volume 0 (2 * Real.pi))
    (htop : IntervalIntegrable (fun x : ℝ ↦ F (x + r * Complex.I)) volume 0 (2 * Real.pi)) :
    Tendsto (stripBoundaryCauchy r F) (Filter.comap Complex.im Filter.atTop)
      (𝓝 ((4 * Real.pi)⁻¹ • stripBoundaryIntegral r F)) := by
  rw [show stripBoundaryCauchy r F = fun z ↦
      periodicLineCauchyTransform (-r) (fun x : ℝ ↦ F (x - r * Complex.I)) z -
        periodicLineCauchyTransform r (fun x : ℝ ↦ F (x + r * Complex.I)) z from
      funext (stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform r F),
    stripBoundaryIntegral_def, smul_sub]
  exact (tendsto_periodicLineCauchyTransform_im_atTop (-r) hbot).sub
    (tendsto_periodicLineCauchyTransform_im_atTop r htop)

/-- Limit of `Complex.stripBoundaryCauchy r F z` as `z.im → -∞`. -/
theorem tendsto_stripBoundaryCauchy_im_atBot {r : ℝ} {F : ℂ → E}
    (hbot : IntervalIntegrable (fun x : ℝ ↦ F (x - r * Complex.I)) volume 0 (2 * Real.pi))
    (htop : IntervalIntegrable (fun x : ℝ ↦ F (x + r * Complex.I)) volume 0 (2 * Real.pi)) :
    Tendsto (stripBoundaryCauchy r F) (Filter.comap Complex.im Filter.atBot)
      (𝓝 (-(4 * Real.pi)⁻¹ • stripBoundaryIntegral r F)) := by
  rw [show stripBoundaryCauchy r F = fun z ↦
      periodicLineCauchyTransform (-r) (fun x : ℝ ↦ F (x - r * Complex.I)) z -
        periodicLineCauchyTransform r (fun x : ℝ ↦ F (x + r * Complex.I)) z from
      funext (stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform r F)]
  have hlim := (tendsto_periodicLineCauchyTransform_im_atBot (-r) hbot).sub
    (tendsto_periodicLineCauchyTransform_im_atBot r htop)
  convert hlim using 2
  simp only [stripBoundaryIntegral_def, neg_smul, smul_sub]

end StripBoundaryCauchy

/-! ### Part 4: Concrete Positive Evaluation Witnesses -/

section Witnesses

/-- Evaluation of `Complex.periodicCauchyTransform` on the constant function `1` for `0 < z.im`. -/
theorem periodicCauchyTransform_one_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    periodicCauchyTransform (fun _ : ℝ ↦ (1 : ℂ)) z = 1 / 2 := by
  simpa [smul_eq_mul, one_div] using periodicCauchyTransform_const_of_im_pos (1 : ℂ) hz

/-- Evaluation of `Complex.periodicCauchyTransform` on the constant function `1` for `z.im < 0`. -/
theorem periodicCauchyTransform_one_of_im_neg {z : ℂ} (hz : z.im < 0) :
    periodicCauchyTransform (fun _ : ℝ ↦ (1 : ℂ)) z = -(1 / 2) := by
  simpa [smul_eq_mul, one_div] using periodicCauchyTransform_const_of_im_neg (1 : ℂ) hz

/-- Nonzero evaluation witness at `z = I` for constant data `1`. -/
theorem periodicCauchyTransform_one_I :
    periodicCauchyTransform (fun _ : ℝ ↦ (1 : ℂ)) Complex.I = 1 / 2 :=
  periodicCauchyTransform_one_of_im_pos (by simp)

/-- Evaluation of `Complex.periodicCauchyTransform` on `t ↦ exp (I * t)` for `0 < z.im`:
the single positive-frequency mode `exp (I * z)` is reproduced. -/
theorem periodicCauchyTransform_exp_I_mul_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    periodicCauchyTransform (fun t : ℝ ↦ Complex.exp (Complex.I * t)) z =
      Complex.exp (Complex.I * z) := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
  have hg : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous g).intervalIntegrable _ _
  have hsum := hasSum_periodicCauchyTransform_sub_of_im_pos hg hz
  have h0 : ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ = 0 := by
    simpa [g] using intervalIntegral_exp_mul_I_int 1 one_ne_zero
  have hterm : ∀ k : ℕ,
      Complex.exp (Complex.I * (k + 1 : ℕ) * z) •
        ((2 * Real.pi : ℂ)⁻¹ •
          ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k + 1 : ℕ) * τ) • g τ) =
        if k = 0 then Complex.exp (Complex.I * z) else 0 := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [zero_add, Nat.cast_one, mul_one, ↓reduceIte, smul_eq_mul, g]
      have hid : (fun τ : ℝ ↦ Complex.exp (-Complex.I * τ) * Complex.exp (Complex.I * τ)) =
          fun _ ↦ (1 : ℂ) := funext fun τ ↦ by rw [← Complex.exp_add]; simp
      rw [hid, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Real.pi_ne_zero]
    · simp only [hk, ↓reduceIte, smul_eq_mul, g]
      let m : ℤ := -(k : ℤ)
      have hm : m ≠ 0 := by omega
      have hid : (fun τ : ℝ ↦ Complex.exp (-Complex.I * (k + 1 : ℕ) * τ) *
          Complex.exp (Complex.I * τ)) =
          fun τ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * τ) := funext fun τ ↦ by
        rw [← Complex.exp_add]; congr 1; simp only [m, Int.cast_neg, Int.cast_natCast]
        push_cast; ring
      rw [hid, intervalIntegral_exp_mul_I_int m hm, mul_zero, mul_zero]
  have hsum_single : HasSum (fun k : ℕ ↦ if k = 0 then Complex.exp (Complex.I * z) else 0)
      (periodicCauchyTransform g z) := by
    have h1 := hsum.congr_fun fun k ↦ (hterm k).symm
    rwa [h0, smul_zero, sub_zero] at h1
  exact hsum_single.unique (hasSum_ite_eq 0 (Complex.exp (Complex.I * z)))

/-- Evaluation of `Complex.periodicCauchyTransform` on `t ↦ exp (I * t)` for `z.im < 0`:
every positive-frequency Fourier mode vanishes in the lower half-plane. -/
theorem periodicCauchyTransform_exp_I_mul_of_im_neg {z : ℂ} (hz : z.im < 0) :
    periodicCauchyTransform (fun t : ℝ ↦ Complex.exp (Complex.I * t)) z = 0 := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
  have hg : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous g).intervalIntegrable _ _
  have hsum := hasSum_periodicCauchyTransform_add_of_im_neg hg hz
  have h0 : ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ = 0 := by
    simpa [g] using intervalIntegral_exp_mul_I_int 1 one_ne_zero
  have hterm : ∀ k : ℕ,
      -(Complex.exp (-Complex.I * (k + 1 : ℕ) * z) •
        ((2 * Real.pi : ℂ)⁻¹ •
          ∫ τ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k + 1 : ℕ) * τ) • g τ)) = 0 :=
    fun k ↦ by
    let m : ℤ := ((k + 2 : ℕ) : ℤ)
    have hm : m ≠ 0 := by omega
    have hid : (fun τ : ℝ ↦ Complex.exp (Complex.I * (k + 1 : ℕ) * τ) • g τ) =
        fun τ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * τ) := funext fun τ ↦ by
      simp only [smul_eq_mul, g, ← Complex.exp_add]; congr 1
      simp only [m, Int.cast_natCast]; push_cast; ring
    rw [hid, intervalIntegral_exp_mul_I_int m hm, smul_zero, smul_zero, neg_zero]
  have hsum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) (periodicCauchyTransform g z) := by
    have h1 := hsum.congr_fun fun k ↦ (hterm k).symm
    rwa [h0, smul_zero, add_zero] at h1
  exact hsum_zero.unique hasSum_zero

/-- Nonzero evaluation witness at `z = I` for `t ↦ exp (I * t)`. -/
theorem periodicCauchyTransform_exp_I_mul_I :
    periodicCauchyTransform (fun t : ℝ ↦ Complex.exp (Complex.I * t)) Complex.I =
      (Real.exp (-1) : ℂ) := by
  rw [periodicCauchyTransform_exp_I_mul_of_im_pos (by simp),
    show Complex.I * Complex.I = (-1 : ℝ) by norm_num [Complex.I_sq], Complex.ofReal_exp]

/-- Interior Cauchy reproduction witness for `Complex.stripBoundaryCauchy` on `w ↦ exp (I * w)`
in the strip `|z.im| < r`. -/
theorem stripBoundaryCauchy_exp_I_mul_of_abs_im_lt {r : ℝ} {z : ℂ} (hz : |z.im| < r) :
    stripBoundaryCauchy r (fun w : ℂ ↦ Complex.exp (Complex.I * w)) z =
      Complex.exp (Complex.I * z) := by
  rw [abs_lt] at hz
  rw [stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform,
    periodicLineCauchyTransform_eq_periodicCauchyTransform,
    periodicLineCauchyTransform_eq_periodicCauchyTransform]
  have hbot_eq : (fun x : ℝ ↦ Complex.exp (Complex.I * ((x : ℂ) - r * Complex.I))) =
      fun x : ℝ ↦ Complex.exp (r : ℂ) • Complex.exp (Complex.I * x) := funext fun x ↦ by
    rw [smul_eq_mul, ← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have htop_eq : (fun x : ℝ ↦ Complex.exp (Complex.I * ((x : ℂ) + r * Complex.I))) =
      fun x : ℝ ↦ Complex.exp (-r : ℂ) • Complex.exp (Complex.I * x) := funext fun x ↦ by
    rw [smul_eq_mul, ← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  rw [hbot_eq, htop_eq, periodicCauchyTransform_smul, periodicCauchyTransform_smul]
  have him_bot : 0 < (z - ((-r : ℝ) : ℂ) * Complex.I).im := by simp; linarith [hz.1]
  have him_top : (z - (r : ℂ) * Complex.I).im < 0 := by simp; linarith [hz.2]
  rw [periodicCauchyTransform_exp_I_mul_of_im_pos him_bot,
    periodicCauchyTransform_exp_I_mul_of_im_neg him_top, smul_zero, sub_zero, smul_eq_mul,
    ← Complex.exp_add]
  congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

end Witnesses

end Complex
