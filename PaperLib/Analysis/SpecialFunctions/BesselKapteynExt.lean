module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Arcosh

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Watson's Steepest-Descent Integral and Kapteyn Bounds for Bessel Functions

This module develops Watson's steepest-descent integral representation and Kapteyn's bounds for
integer-order Bessel functions of the first kind `Real.besselJ`:
1. **Watson exponent**: `Real.watsonExponent` and its $\vartheta \to 0^+$ limit
   `Real.watsonExponentZero`, positivity, partial derivatives, strict monotonicity in $\vartheta$,
   and strict antitonicity in $\rho$.
2. **Watson's steepest-descent integral**: the exact positive-integrand representation
   $J_n(n \rho) = \pi^{-1} \int_0^\pi e^{-n \Phi(\vartheta, \rho)}\,d\vartheta$ for $n \ge 1$
   and $\rho \in (0, 1]$, proved via an elementary Fubini contour deformation on
   $[0, 1] \times [-a, a]$.
3. **Kapteyn bounds and order decay**: strict positivity and monotonicity of $J_n(n \rho)$, the
   Kapteyn upper bound $|J_n(x)| \le e^{-|n| \Phi_0(|x|/|n|)}$ for $|x| \le |n|$, the sharp bound
   $J_1(1) < 1/2$, and convergence $J_n(x) \to 0$ as $|n| \to \infty$.

## Main declarations

* `Real.watsonExponent`, `Real.watsonExponent_def`, `Real.watsonExponent_zero_fst`,
  `Real.watsonExponent_pi_fst`, `Real.watsonExponent_eq_arcosh_sub`: Watson's steepest-descent
  exponent $\Phi(\vartheta, \rho)$.
* `Real.watsonExponentZero`, `Real.watsonExponentZero_def`, `Real.watsonExponentZero_eq_log`,
  `Real.watsonExponentZero_one`, `Real.hasDerivAt_watsonExponentZero`,
  `Real.strictAntiOn_watsonExponentZero`, `Real.watsonExponentZero_pos`,
  `Real.watsonExponentZero_nonneg`, `Real.exp_neg_nat_mul_watsonExponentZero`: boundary exponent
  $\Phi_0(\rho) = \mathrm{arcosh}(\rho^{-1}) - \sqrt{1 - \rho^2}$.
* `Real.hasDerivAt_watsonExponent_fst`, `Real.strictMonoOn_watsonExponent_fst`,
  `Real.tendsto_watsonExponent_nhdsGT_zero`, `Real.watsonExponentZero_lt_watsonExponent`,
  `Real.watsonExponent_pos`, `Real.sub_sq_mul_sin_mul_cos_pos`,
  `Real.hasDerivAt_watsonExponent_snd`, `Real.strictAntiOn_watsonExponent_snd`: derivatives and
  monotonicity of $\Phi(\vartheta, \rho)$.
* `Real.besselJ_eq_watson_integral`: Watson's integral representation for $J_n(n \rho)$.
* `Real.besselJ_mul_pos`, `Real.strictMonoOn_besselJ_mul`, `Real.besselJ_mul_lt_besselJ_self`,
  `Real.strictAnti_besselJ_nat_mul`, `Real.besselJ_mul_le_besselJ_one`,
  `Real.besselJ_mul_le_besselJ_one_one`, `Real.besselJ_one_one_lt_half`,
  `Real.besselJ_mul_lt_half`, `Real.besselJ_mul_le_kapteyn`, `Real.besselJ_mul_lt_kapteyn`,
  `Real.abs_besselJ_int_le_kapteyn`, `Real.abs_besselJ_int_le_kapteyn_pow`,
  `Real.tendsto_besselJ_int_order`, `Real.exists_nat_abs_besselJ_int_lt`,
  `Real.tendsto_besselJ_int_cofinite`: positivity, monotonicity, Kapteyn bounds, and order decay.

## References

* Zhipeng Lin, Tiejun Lv, Wei Ni, J. Andrew Zhang, Jie Zeng, et al., *Joint Estimation of
  Multipath Angles and Delays for Millimeter-Wave Cylindrical Arrays with Hybrid Front-ends*,
  arXiv:2102.10746 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### 1. Watson's Steepest-Descent Exponent and Boundary Value -/

/-- Watson's steepest-descent exponent
$\Phi(\vartheta, \rho) = \log\bigl((\vartheta + \sqrt{\vartheta^2 - \rho^2 \sin^2\vartheta}) /
(\rho \sin\vartheta)\bigr) - (\cos\vartheta / \sin\vartheta)\sqrt{\vartheta^2 -
\rho^2 \sin^2\vartheta}$. -/
def watsonExponent (ϑ ρ : ℝ) : ℝ :=
  Real.log ((ϑ + √(ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2)) / (ρ * sin ϑ)) -
    (cos ϑ / sin ϑ) * √(ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2)

/-- Unfolding formula for `Real.watsonExponent`. -/
theorem watsonExponent_def (ϑ ρ : ℝ) :
    watsonExponent ϑ ρ =
      Real.log ((ϑ + √(ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2)) / (ρ * sin ϑ)) -
        (cos ϑ / sin ϑ) * √(ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2) := by
  rw [watsonExponent]

/-- Totalized evaluation at `ϑ = 0`. -/
@[simp, grind =]
theorem watsonExponent_zero_fst (ρ : ℝ) : watsonExponent 0 ρ = 0 := by
  simp [watsonExponent]

/-- Totalized evaluation at `ϑ = π`. -/
@[simp, grind =]
theorem watsonExponent_pi_fst (ρ : ℝ) : watsonExponent π ρ = 0 := by
  simp [watsonExponent]

private lemma radicand_pos_of_mem_Ioo {ϑ ρ : ℝ} (hϑ : ϑ ∈ Ioo 0 π) (hρ : ρ ∈ Ioc 0 1) :
    0 < ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2 := by
  have hsin_pos : 0 < sin ϑ := sin_pos_of_mem_Ioo hϑ
  have hmul : ρ * sin ϑ < ϑ :=
    (mul_le_of_le_one_left hsin_pos.le hρ.2).trans_lt (sin_lt hϑ.1)
  have hsq : (ρ * sin ϑ) ^ 2 < ϑ ^ 2 :=
    pow_lt_pow_left₀ hmul (mul_nonneg hρ.1.le hsin_pos.le) two_ne_zero
  rw [show ρ ^ 2 * sin ϑ ^ 2 = (ρ * sin ϑ) ^ 2 by ring]
  linarith

private lemma one_lt_div_mul_sin_of_mem_Ioo {ϑ ρ : ℝ} (hϑ : ϑ ∈ Ioo 0 π)
    (hρ : ρ ∈ Ioc 0 1) : 1 < ϑ / (ρ * sin ϑ) := by
  have hsin_pos : 0 < sin ϑ := sin_pos_of_mem_Ioo hϑ
  have hden : 0 < ρ * sin ϑ := mul_pos hρ.1 hsin_pos
  rw [one_lt_div hden]
  exact (mul_le_of_le_one_left hsin_pos.le hρ.2).trans_lt (sin_lt hϑ.1)

/-- Expressing `Real.watsonExponent ϑ ρ` in terms of `Real.arcosh` on `(0, π)` for `0 < ρ`. -/
theorem watsonExponent_eq_arcosh_sub {ϑ ρ : ℝ} (hϑ : ϑ ∈ Ioo 0 π) (hρ : 0 < ρ) :
    watsonExponent ϑ ρ =
      Real.arcosh (ϑ / (ρ * sin ϑ)) -
        (cos ϑ / sin ϑ) * √(ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2) := by
  have hsin_pos : 0 < sin ϑ := sin_pos_of_mem_Ioo hϑ
  have hden_pos : 0 < ρ * sin ϑ := mul_pos hρ hsin_pos
  have hsqrt : √((ϑ / (ρ * sin ϑ)) ^ 2 - 1) =
      √(ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2) / (ρ * sin ϑ) := by
    have hsq : (ϑ / (ρ * sin ϑ)) ^ 2 - 1 = (ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2) / (ρ * sin ϑ) ^ 2 := by
      field_simp [hden_pos.ne']
    rw [hsq]
    rcases le_or_gt 0 (ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2) with hrad | hrad
    · rw [sqrt_div hrad, sqrt_sq hden_pos.le]
    · have hrad_div : (ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2) / (ρ * sin ϑ) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hrad.le (sq_nonneg _)
      rw [sqrt_eq_zero_of_nonpos hrad_div, sqrt_eq_zero_of_nonpos hrad.le, zero_div]
  rw [watsonExponent_def, arcosh_def, hsqrt, ← add_div]

/-- Boundary value of Watson's exponent at $\vartheta = 0^+$:
$\Phi_0(\rho) = \mathrm{arcosh}(\rho^{-1}) - \sqrt{1 - \rho^2}$. -/
def watsonExponentZero (ρ : ℝ) : ℝ :=
  Real.arcosh ρ⁻¹ - √(1 - ρ ^ 2)

/-- Unfolding formula for `Real.watsonExponentZero`. -/
theorem watsonExponentZero_def (ρ : ℝ) :
    watsonExponentZero ρ = Real.arcosh ρ⁻¹ - √(1 - ρ ^ 2) := by
  rw [watsonExponentZero]

/-- Logarithmic formula for `Real.watsonExponentZero ρ` when `0 < ρ`. -/
theorem watsonExponentZero_eq_log {ρ : ℝ} (hρ : 0 < ρ) :
    watsonExponentZero ρ = Real.log ((1 + √(1 - ρ ^ 2)) / ρ) - √(1 - ρ ^ 2) := by
  have hsqrt : √((ρ⁻¹) ^ 2 - 1) = √(1 - ρ ^ 2) / ρ := by
    have hsq : (ρ⁻¹) ^ 2 - 1 = (1 - ρ ^ 2) / ρ ^ 2 := by field_simp [hρ.ne']
    rw [hsq]
    rcases le_or_gt 0 (1 - ρ ^ 2) with h1r | h1r
    · rw [sqrt_div h1r, sqrt_sq hρ.le]
    · have hdiv : (1 - ρ ^ 2) / ρ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1r.le (sq_nonneg _)
      rw [sqrt_eq_zero_of_nonpos hdiv, sqrt_eq_zero_of_nonpos h1r.le, zero_div]
  rw [watsonExponentZero_def, arcosh_def, hsqrt, inv_eq_one_div, ← add_div]

/-- Boundary value `watsonExponentZero 1 = 0`. -/
@[simp, grind =]
theorem watsonExponentZero_one : watsonExponentZero 1 = 0 := by
  simp [watsonExponentZero]

/-- Derivative of `Real.watsonExponentZero` on `(0, 1)`. -/
theorem hasDerivAt_watsonExponentZero {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    HasDerivAt watsonExponentZero (-(√(1 - ρ ^ 2) / ρ)) ρ := by
  have h1r : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hsqrt_pos : 0 < √(1 - ρ ^ 2) := sqrt_pos.mpr h1r
  have hd_arc := hasDerivAt_arcosh_inv hρ
  have hd_sq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ρ) ρ :=
    ((hasDerivAt_id' ρ).fun_pow 2).congr_deriv (by norm_num)
  have hd_inner : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * ρ) ρ := by
    convert (hasDerivAt_const ρ (1 : ℝ)).sub hd_sq using 1
    ring
  have hd_sqrt : HasDerivAt (fun r : ℝ ↦ √(1 - r ^ 2)) (-ρ / √(1 - ρ ^ 2)) ρ := by
    refine (HasDerivAt.sqrt hd_inner h1r.ne').congr_deriv ?_
    ring
  have hd_eq : watsonExponentZero = fun r ↦ Real.arcosh r⁻¹ - √(1 - r ^ 2) :=
    funext watsonExponentZero_def
  rw [hd_eq]
  refine (hd_arc.sub hd_sqrt).congr_deriv ?_
  have hsq : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := sq_sqrt h1r.le
  field_simp [hρ.1.ne', hsqrt_pos.ne']
  linarith [hsq]

/-- `Real.watsonExponentZero` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_watsonExponentZero : StrictAntiOn watsonExponentZero (Ioc 0 1) := by
  have hcont : ContinuousOn watsonExponentZero (Ioc 0 1) := by
    have heq : watsonExponentZero = fun r ↦ Real.arcosh r⁻¹ - √(1 - r ^ 2) :=
      funext watsonExponentZero_def
    rw [heq]
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine continuousOn_arcosh.comp (continuousOn_inv₀.mono fun r hr ↦ hr.1.ne') ?_
    intro r hr
    exact mem_Ici.mpr ((one_le_inv₀ hr.1).mpr hr.2)
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hcont fun r hr ↦ ?_
  rw [interior_Ioc] at hr
  rw [(hasDerivAt_watsonExponentZero hr).deriv]
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  exact neg_lt_zero.mpr (div_pos (sqrt_pos.mpr h1r) hr.1)

/-- Strict positivity `0 < watsonExponentZero ρ` for `ρ ∈ (0, 1)`. -/
theorem watsonExponentZero_pos {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) : 0 < watsonExponentZero ρ := by
  rw [← watsonExponentZero_one]
  exact strictAntiOn_watsonExponentZero ⟨hρ.1, hρ.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hρ.2

/-- Nonnegativity `0 ≤ watsonExponentZero ρ` on `(0, 1]`. -/
theorem watsonExponentZero_nonneg {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) : 0 ≤ watsonExponentZero ρ := by
  rcases hρ.2.eq_or_lt with rfl | hlt
  · simp
  · exact (watsonExponentZero_pos ⟨hρ.1, hlt⟩).le

/-- Closed-form Kapteyn factor identity
`exp (-n * watsonExponentZero ρ) = (ρ * exp √(1 - ρ^2) / (1 + √(1 - ρ^2))) ^ n` on `(0, 1]`. -/
theorem exp_neg_nat_mul_watsonExponentZero (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    Real.exp (-(n : ℝ) * watsonExponentZero ρ) =
      (ρ * Real.exp √(1 - ρ ^ 2) / (1 + √(1 - ρ ^ 2))) ^ n := by
  have harg_pos : 0 < (1 + √(1 - ρ ^ 2)) / ρ :=
    div_pos (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)) hρ.1
  have hsingle : Real.exp (-watsonExponentZero ρ) =
      ρ * Real.exp √(1 - ρ ^ 2) / (1 + √(1 - ρ ^ 2)) := by
    rw [watsonExponentZero_eq_log hρ.1, neg_sub, sub_eq_add_neg, exp_add, exp_neg,
      exp_log harg_pos, inv_div]
    ring
  rw [show -(n : ℝ) * watsonExponentZero ρ = (n : ℝ) * (-watsonExponentZero ρ) by ring,
    exp_natCast_mul, hsingle]

/-! ### 2. Partial Derivatives, Monotonicity, and Positivity of `watsonExponent` -/

private lemma watsonExponent_fst_deriv_alg {s c t ρ R : ℝ} (hs : s ≠ 0) (hR : R ≠ 0)
    (htrig : s ^ 2 + c ^ 2 = 1) (hR_sq : R ^ 2 = t ^ 2 - ρ ^ 2 * s ^ 2) :
    (s - t * c) / (s * R) - (-(1 / s ^ 2) * R + (c / s) * ((t - ρ ^ 2 * s * c) / R)) =
      (1 - t * (c / s)) ^ 2 / R + R := by
  field_simp [hs, hR]
  linear_combination (1 - s ^ 2) * hR_sq - (t ^ 2 - ρ ^ 2 * s ^ 2) * htrig

/-- Partial derivative of `Real.watsonExponent t ρ` with respect to `t` on `(0, π) × (0, 1]`. -/
theorem hasDerivAt_watsonExponent_fst {ϑ ρ : ℝ} (hϑ : ϑ ∈ Ioo 0 π) (hρ : ρ ∈ Ioc 0 1) :
    HasDerivAt (fun t ↦ watsonExponent t ρ)
      ((1 - ϑ * (cos ϑ / sin ϑ)) ^ 2 / √(ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2) +
        √(ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2)) ϑ := by
  have hsin_pos : 0 < sin ϑ := sin_pos_of_mem_Ioo hϑ
  have hrad_pos : 0 < ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2 := radicand_pos_of_mem_Ioo hϑ hρ
  set R : ℝ := √(ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2)
  have hR_pos : 0 < R := sqrt_pos.mpr hrad_pos
  have hR_sq : R ^ 2 = ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2 := sq_sqrt hrad_pos.le
  have htrig : sin ϑ ^ 2 + cos ϑ ^ 2 = 1 := sin_sq_add_cos_sq ϑ
  have hd_u : HasDerivAt (fun t : ℝ ↦ t / (ρ * sin t))
      ((sin ϑ - ϑ * cos ϑ) / (ρ * sin ϑ ^ 2)) ϑ := by
    have hd_den : HasDerivAt (fun t : ℝ ↦ ρ * sin t) (ρ * cos ϑ) ϑ :=
      (hasDerivAt_sin ϑ).const_mul ρ
    refine ((hasDerivAt_id' ϑ).div hd_den (mul_pos hρ.1 hsin_pos).ne').congr_deriv ?_
    field_simp [hρ.1.ne', hsin_pos.ne']
  have h_arc_val : √((ϑ / (ρ * sin ϑ)) ^ 2 - 1) = R / (ρ * sin ϑ) := by
    have hsq : (ϑ / (ρ * sin ϑ)) ^ 2 - 1 = (ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2) / (ρ * sin ϑ) ^ 2 := by
      field_simp [hρ.1.ne', hsin_pos.ne']
    rw [hsq, sqrt_div hrad_pos.le, sqrt_sq (mul_pos hρ.1 hsin_pos).le]
  have hd_arc : HasDerivAt (fun t : ℝ ↦ Real.arcosh (t / (ρ * sin t)))
      ((sin ϑ - ϑ * cos ϑ) / (sin ϑ * R)) ϑ := by
    refine (hd_u.arcosh (one_lt_div_mul_sin_of_mem_Ioo hϑ hρ)).congr_deriv ?_
    rw [h_arc_val]
    field_simp [hρ.1.ne', hsin_pos.ne', hR_pos.ne']
  have hd_cot : HasDerivAt (fun t : ℝ ↦ cos t / sin t) (-(1 / sin ϑ ^ 2)) ϑ := by
    refine ((hasDerivAt_cos ϑ).div (hasDerivAt_sin ϑ) hsin_pos.ne').congr_deriv ?_
    field_simp [hsin_pos.ne']
    linear_combination -htrig
  have hd_rad_in : HasDerivAt (fun t : ℝ ↦ t ^ 2 - ρ ^ 2 * sin t ^ 2)
      (2 * (ϑ - ρ ^ 2 * sin ϑ * cos ϑ)) ϑ := by
    have hsq_t : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ϑ) ϑ :=
      ((hasDerivAt_id' ϑ).fun_pow 2).congr_deriv (by norm_num)
    have hsq_s : HasDerivAt (fun t : ℝ ↦ sin t ^ 2) (2 * sin ϑ * cos ϑ) ϑ :=
      ((hasDerivAt_sin ϑ).fun_pow 2).congr_deriv (by norm_num)
    convert hsq_t.sub (hsq_s.const_mul (ρ ^ 2)) using 1
    ring
  have hd_rad : HasDerivAt (fun t : ℝ ↦ √(t ^ 2 - ρ ^ 2 * sin t ^ 2))
      ((ϑ - ρ ^ 2 * sin ϑ * cos ϑ) / R) ϑ := by
    refine (HasDerivAt.sqrt hd_rad_in hrad_pos.ne').congr_deriv ?_
    dsimp only [R]; ring
  have hd_prod := hd_cot.mul hd_rad
  have hev : (fun t ↦ watsonExponent t ρ) =ᶠ[𝓝 ϑ]
      fun t : ℝ ↦ Real.arcosh (t / (ρ * sin t)) -
        (cos t / sin t) * √(t ^ 2 - ρ ^ 2 * sin t ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hϑ] with t ht
    exact watsonExponent_eq_arcosh_sub ht hρ.1
  refine ((hd_arc.sub hd_prod).congr_of_eventuallyEq hev).congr_deriv ?_
  exact watsonExponent_fst_deriv_alg hsin_pos.ne' hR_pos.ne' htrig hR_sq

/-- For fixed `ρ ∈ (0, 1]`, `t ↦ watsonExponent t ρ` is strictly increasing on `(0, π)`. -/
theorem strictMonoOn_watsonExponent_fst {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    StrictMonoOn (fun t ↦ watsonExponent t ρ) (Ioo 0 π) := by
  have hcont : ContinuousOn (fun t ↦ watsonExponent t ρ) (Ioo 0 π) :=
    fun t ht ↦ (hasDerivAt_watsonExponent_fst ht hρ).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 π) hcont fun t ht ↦ ?_
  rw [interior_Ioo] at ht
  rw [(hasDerivAt_watsonExponent_fst ht hρ).deriv]
  have hrad_pos : 0 < t ^ 2 - ρ ^ 2 * sin t ^ 2 := radicand_pos_of_mem_Ioo ht hρ
  have hR_pos : 0 < √(t ^ 2 - ρ ^ 2 * sin t ^ 2) := sqrt_pos.mpr hrad_pos
  exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hR_pos.le) hR_pos

/-- Limit `watsonExponent t ρ → watsonExponentZero ρ` as `t → 0⁺` for `ρ ∈ (0, 1]`. -/
theorem tendsto_watsonExponent_nhdsGT_zero {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    Tendsto (fun t ↦ watsonExponent t ρ) (𝓝[>] 0) (𝓝 (watsonExponentZero ρ)) := by
  have hsinc_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < sinc t := by
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
    exact sinc_pos (abs_lt.mpr ⟨by linarith [ht.1, pi_pos], ht.2⟩)
  have hsinc_lim : Tendsto sinc (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [sinc_zero] using (continuous_sinc.tendsto 0).mono_left nhdsWithin_le_nhds
  have harg_lim : Tendsto (fun t : ℝ ↦ (ρ * sinc t)⁻¹) (𝓝[>] 0) (𝓝[Ici 1] ρ⁻¹) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 := (hsinc_lim.const_mul ρ).inv₀ (by simpa using hρ.1.ne')
      simpa using h1
    · filter_upwards [hsinc_pos] with t ht
      have hle : ρ * sinc t ≤ ρ := mul_le_of_le_one_right hρ.1.le (sinc_le_one t)
      have h1 : 1 ≤ (ρ * sinc t)⁻¹ :=
        (one_le_inv₀ (mul_pos hρ.1 ht)).mpr (hle.trans hρ.2)
      exact mem_Ici.mpr h1
  have harc_lim : Tendsto (fun t : ℝ ↦ Real.arcosh ((ρ * sinc t)⁻¹)) (𝓝[>] 0)
      (𝓝 (Real.arcosh ρ⁻¹)) := by
    have hge : (1 : ℝ) ≤ ρ⁻¹ := (one_le_inv₀ hρ.1).mpr hρ.2
    exact (continuousOn_arcosh.continuousWithinAt (mem_Ici.mpr hge)).tendsto.comp harg_lim
  have hrad_lim : Tendsto (fun t : ℝ ↦ cos t * √((sinc t)⁻¹ ^ 2 - ρ ^ 2)) (𝓝[>] 0)
      (𝓝 √(1 - ρ ^ 2)) := by
    have hcos : Tendsto cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [cos_zero] using (continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsq : Tendsto (fun t : ℝ ↦ √((sinc t)⁻¹ ^ 2 - ρ ^ 2)) (𝓝[>] 0) (𝓝 √(1 - ρ ^ 2)) := by
      have h1 := ((hsinc_lim.inv₀ one_ne_zero).pow 2).sub (tendsto_const_nhds (x := ρ ^ 2))
      simpa using h1.sqrt
    simpa using hcos.mul hsq
  have hlim : Tendsto (fun t : ℝ ↦ Real.arcosh ((ρ * sinc t)⁻¹) -
      cos t * √((sinc t)⁻¹ ^ 2 - ρ ^ 2)) (𝓝[>] 0) (𝓝 (watsonExponentZero ρ)) := by
    simpa [watsonExponentZero_def] using harc_lim.sub hrad_lim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
  have hsin_pos : 0 < sin t := sin_pos_of_mem_Ioo ht
  rw [watsonExponent_eq_arcosh_sub ht hρ.1]
  congr 1
  · congr 1
    rw [sinc_of_ne_zero ht.1.ne']
    field_simp [hρ.1.ne', ht.1.ne', hsin_pos.ne']
  · have hrad_nn : 0 ≤ t ^ 2 - ρ ^ 2 * sin t ^ 2 := (radicand_pos_of_mem_Ioo ht hρ).le
    have hsq : (sinc t)⁻¹ ^ 2 - ρ ^ 2 = (t ^ 2 - ρ ^ 2 * sin t ^ 2) / sin t ^ 2 := by
      rw [sinc_of_ne_zero ht.1.ne', inv_div]
      field_simp [hsin_pos.ne']
    rw [hsq, sqrt_div hrad_nn, sqrt_sq hsin_pos.le]
    ring

/-- Strict lower bound `watsonExponentZero ρ < watsonExponent ϑ ρ` on `(0, π) × (0, 1]`. -/
theorem watsonExponentZero_lt_watsonExponent {ϑ ρ : ℝ} (hϑ : ϑ ∈ Ioo 0 π) (hρ : ρ ∈ Ioc 0 1) :
    watsonExponentZero ρ < watsonExponent ϑ ρ := by
  have hhalf : ϑ / 2 ∈ Ioo 0 π := ⟨half_pos hϑ.1, by linarith [hϑ.2, pi_pos]⟩
  have hle : watsonExponentZero ρ ≤ watsonExponent (ϑ / 2) ρ := by
    refine le_of_tendsto (tendsto_watsonExponent_nhdsGT_zero hρ) ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hϑ.1)] with t ht
    have ht_mem : t ∈ Ioo 0 π := ⟨ht.1, ht.2.trans hhalf.2⟩
    exact (strictMonoOn_watsonExponent_fst hρ).le_iff_le ht_mem hhalf |>.mpr ht.2.le
  exact hle.trans_lt (strictMonoOn_watsonExponent_fst hρ hhalf hϑ (by linarith [hϑ.1]))

/-- Strict positivity `0 < watsonExponent ϑ ρ` for `ϑ ∈ (0, π)` and `ρ ∈ (0, 1]`. -/
theorem watsonExponent_pos {ϑ ρ : ℝ} (hϑ : ϑ ∈ Ioo 0 π) (hρ : ρ ∈ Ioc 0 1) :
    0 < watsonExponent ϑ ρ :=
  (watsonExponentZero_nonneg hρ).trans_lt (watsonExponentZero_lt_watsonExponent hϑ hρ)

/-- Positivity `0 < ϑ - ρ ^ 2 * sin ϑ * cos ϑ` for `ϑ ∈ (0, π)` and `ρ ∈ (0, 1]`. -/
theorem sub_sq_mul_sin_mul_cos_pos {ϑ ρ : ℝ} (hϑ : ϑ ∈ Ioo 0 π) (hρ : ρ ∈ Ioc 0 1) :
    0 < ϑ - ρ ^ 2 * sin ϑ * cos ϑ := by
  have hsin_pos : 0 < sin ϑ := sin_pos_of_mem_Ioo hϑ
  rcases le_or_gt (cos ϑ) 0 with hcos | hcos
  · have hnonpos : ρ ^ 2 * sin ϑ * cos ϑ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg ρ) hsin_pos.le) hcos
    linarith [hϑ.1]
  · have hle1 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
    have hmul : ρ ^ 2 * (sin ϑ * cos ϑ) ≤ 1 * sin ϑ :=
      mul_le_mul hle1 (mul_le_of_le_one_right hsin_pos.le (cos_le_one ϑ))
        (mul_nonneg hsin_pos.le hcos.le) zero_le_one
    linarith [sin_lt hϑ.1, show ρ ^ 2 * sin ϑ * cos ϑ = ρ ^ 2 * (sin ϑ * cos ϑ) by ring]

/-- Partial derivative of `Real.watsonExponent ϑ r` with respect to `r` on `(0, π) × (0, 1]`. -/
theorem hasDerivAt_watsonExponent_snd {ϑ ρ : ℝ} (hϑ : ϑ ∈ Ioo 0 π) (hρ : ρ ∈ Ioc 0 1) :
    HasDerivAt (fun r ↦ watsonExponent ϑ r)
      (-(ϑ - ρ ^ 2 * sin ϑ * cos ϑ) / (ρ * √(ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2))) ρ := by
  have hsin_pos : 0 < sin ϑ := sin_pos_of_mem_Ioo hϑ
  have hrad_pos : 0 < ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2 := radicand_pos_of_mem_Ioo hϑ hρ
  set R : ℝ := √(ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2)
  have hR_pos : 0 < R := sqrt_pos.mpr hrad_pos
  have hd_u : HasDerivAt (fun r : ℝ ↦ (ϑ / sin ϑ) * r⁻¹) (-(ϑ / (ρ ^ 2 * sin ϑ))) ρ := by
    refine ((hasDerivAt_inv hρ.1.ne').const_mul (ϑ / sin ϑ)).congr_deriv ?_
    ring
  have h_arc_val : √(((ϑ / sin ϑ) * ρ⁻¹) ^ 2 - 1) = R / (ρ * sin ϑ) := by
    have hsq : ((ϑ / sin ϑ) * ρ⁻¹) ^ 2 - 1 =
        (ϑ ^ 2 - ρ ^ 2 * sin ϑ ^ 2) / (ρ * sin ϑ) ^ 2 := by
      field_simp [hρ.1.ne', hsin_pos.ne']
    rw [hsq, sqrt_div hrad_pos.le, sqrt_sq (mul_pos hρ.1 hsin_pos).le]
  have hd_arc : HasDerivAt (fun r : ℝ ↦ Real.arcosh ((ϑ / sin ϑ) * r⁻¹))
      (-(ϑ / (ρ * R))) ρ := by
    have hgt : 1 < (ϑ / sin ϑ) * ρ⁻¹ := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        one_lt_div_mul_sin_of_mem_Ioo hϑ hρ
    refine (hd_u.arcosh hgt).congr_deriv ?_
    rw [h_arc_val]
    field_simp [hρ.1.ne', hsin_pos.ne', hR_pos.ne']
  have hd_rad_in : HasDerivAt (fun r : ℝ ↦ ϑ ^ 2 - r ^ 2 * sin ϑ ^ 2)
      (-2 * ρ * sin ϑ ^ 2) ρ := by
    have hd_sq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ρ) ρ :=
      ((hasDerivAt_id' ρ).fun_pow 2).congr_deriv (by norm_num)
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2 * sin ϑ ^ 2) (2 * ρ * sin ϑ ^ 2) ρ :=
      hd_sq.mul_const (sin ϑ ^ 2)
    convert (hasDerivAt_const ρ (ϑ ^ 2)).sub hsq using 1
    ring
  have hd_rad : HasDerivAt (fun r : ℝ ↦ √(ϑ ^ 2 - r ^ 2 * sin ϑ ^ 2))
      (-(ρ * sin ϑ ^ 2) / R) ρ := by
    refine (HasDerivAt.sqrt hd_rad_in hrad_pos.ne').congr_deriv ?_
    dsimp only [R]; ring
  have hd_prod : HasDerivAt (fun r : ℝ ↦ (cos ϑ / sin ϑ) * √(ϑ ^ 2 - r ^ 2 * sin ϑ ^ 2))
      (-(ρ * sin ϑ * cos ϑ) / R) ρ := by
    refine (hd_rad.const_mul (cos ϑ / sin ϑ)).congr_deriv ?_
    field_simp [hsin_pos.ne', hR_pos.ne']
  have hev : (fun r ↦ watsonExponent ϑ r) =ᶠ[𝓝 ρ]
      fun r : ℝ ↦ Real.arcosh ((ϑ / sin ϑ) * r⁻¹) -
        (cos ϑ / sin ϑ) * √(ϑ ^ 2 - r ^ 2 * sin ϑ ^ 2) := by
    filter_upwards [eventually_gt_nhds hρ.1] with r hr
    rw [watsonExponent_eq_arcosh_sub hϑ hr]
    congr 2; ring
  refine ((hd_arc.sub hd_prod).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [R]
  field_simp [hρ.1.ne', hR_pos.ne']
  ring

/-- For fixed `ϑ ∈ (0, π)`, `r ↦ watsonExponent ϑ r` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_watsonExponent_snd {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 π) :
    StrictAntiOn (fun r ↦ watsonExponent ϑ r) (Ioc 0 1) := by
  have hcont : ContinuousOn (fun r ↦ watsonExponent ϑ r) (Ioc 0 1) :=
    fun r hr ↦ (hasDerivAt_watsonExponent_snd hϑ hr).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hcont fun r hr ↦ ?_
  rw [interior_Ioc] at hr
  have hr_ioc : r ∈ Ioc 0 1 := ⟨hr.1, hr.2.le⟩
  rw [(hasDerivAt_watsonExponent_snd hϑ hr_ioc).deriv]
  have hR_pos : 0 < √(ϑ ^ 2 - r ^ 2 * sin ϑ ^ 2) :=
    sqrt_pos.mpr (radicand_pos_of_mem_Ioo hϑ hr_ioc)
  have hnum : 0 < ϑ - r ^ 2 * sin ϑ * cos ϑ := sub_sq_mul_sin_mul_cos_pos hϑ hr_ioc
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (mul_pos hr.1 hR_pos)

/-! ### 3. Watson's Steepest-Descent Integral Representation -/

private lemma contDiff_sinc_local : ContDiff ℝ ⊤ sinc := by
  rw [sinc_eq_dslope]
  exact contDiff_iff_contDiffAt.mpr fun x ↦ (analyticAt_sin.dslope 0).contDiffAt

private noncomputable def watsonContourHeight (ρ u : ℝ) : ℝ :=
  Real.arcosh ((ρ * sinc u)⁻¹)

private noncomputable def watsonContourDeriv (ρ u : ℝ) : ℝ :=
  (√((ρ * sinc u)⁻¹ ^ 2 - 1))⁻¹ * (-(ρ * deriv sinc u) / (ρ * sinc u) ^ 2)

private lemma watsonContourHeight_neg (ρ u : ℝ) :
    watsonContourHeight ρ (-u) = watsonContourHeight ρ u := by
  simp [watsonContourHeight]

private lemma one_lt_inv_mul_sinc {ρ u : ℝ} (hρ : ρ ∈ Ioo 0 1) (hu : u ∈ Ioo (-π) π) :
    1 < (ρ * sinc u)⁻¹ := by
  have hs_pos : 0 < sinc u := sinc_pos (abs_lt.mpr hu)
  have hmul_pos : 0 < ρ * sinc u := mul_pos hρ.1 hs_pos
  have hmul_lt : ρ * sinc u < 1 :=
    (mul_le_of_le_one_right hρ.1.le (sinc_le_one u)).trans_lt hρ.2
  exact (one_lt_inv₀ hmul_pos).mpr hmul_lt

private lemma watsonContourHeight_pos {ρ u : ℝ} (hρ : ρ ∈ Ioo 0 1) (hu : u ∈ Ioo (-π) π) :
    0 < watsonContourHeight ρ u :=
  arcosh_pos (one_lt_inv_mul_sinc hρ hu)

private lemma continuousOn_watsonContourHeight {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    ContinuousOn (watsonContourHeight ρ) (Ioo (-π) π) := by
  refine continuousOn_arcosh.comp ?_ fun u hu ↦ mem_Ici.mpr (one_lt_inv_mul_sinc hρ hu).le
  refine ContinuousOn.inv₀ (continuous_const.mul continuous_sinc).continuousOn fun u hu ↦ ?_
  exact (mul_pos hρ.1 (sinc_pos (abs_lt.mpr hu))).ne'

private lemma hasDerivAt_watsonContourHeight {ρ u : ℝ} (hρ : ρ ∈ Ioo 0 1) (hu : u ∈ Ioo (-π) π) :
    HasDerivAt (watsonContourHeight ρ) (watsonContourDeriv ρ u) u := by
  have hs_pos : 0 < sinc u := sinc_pos (abs_lt.mpr hu)
  have hden_pos : 0 < ρ * sinc u := mul_pos hρ.1 hs_pos
  have hd_sinc : HasDerivAt sinc (deriv sinc u) u :=
    (contDiff_sinc_local.differentiable (by simp) u).hasDerivAt
  have hd_inv : HasDerivAt (fun x : ℝ ↦ (ρ * sinc x)⁻¹)
      (-(ρ * deriv sinc u) / (ρ * sinc u) ^ 2) u := by
    refine ((hd_sinc.const_mul ρ).inv hden_pos.ne').congr_deriv ?_
    ring
  exact (hasDerivAt_arcosh (one_lt_inv_mul_sinc hρ hu)).comp u hd_inv

private lemma continuousOn_watsonContourDeriv {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    ContinuousOn (watsonContourDeriv ρ) (Ioo (-π) π) := by
  have hcont_ds : Continuous (deriv sinc) := contDiff_sinc_local.continuous_deriv (by simp)
  intro u hu
  have h1 : 1 < (ρ * sinc u)⁻¹ := one_lt_inv_mul_sinc hρ hu
  have hrad : (ρ * sinc u)⁻¹ ^ 2 - 1 ≠ 0 := by nlinarith
  have hsq : √((ρ * sinc u)⁻¹ ^ 2 - 1) ≠ 0 := (sqrt_pos.mpr (by nlinarith)).ne'
  have hden : ρ * sinc u ≠ 0 := (mul_pos hρ.1 (sinc_pos (abs_lt.mpr hu))).ne'
  have hc1 : ContinuousAt (fun x ↦ (√((ρ * sinc x)⁻¹ ^ 2 - 1))⁻¹) u :=
    (((((continuous_const.mul continuous_sinc).continuousAt.inv₀ hden).pow 2).sub
      continuousAt_const).sqrt.inv₀ hsq)
  have hc2 : ContinuousAt (fun x ↦ -(ρ * deriv sinc x) / (ρ * sinc x) ^ 2) u :=
    ((continuous_const.mul hcont_ds).continuousAt.neg).div
      (((continuous_const.mul continuous_sinc).continuousAt).pow 2) (pow_ne_zero 2 hden)
  exact (hc1.mul hc2).continuousWithinAt

private lemma mul_sin_mul_cosh_watsonContourHeight {ρ u : ℝ} (hρ : ρ ∈ Ioo 0 1)
    (hu : u ∈ Ioo (-π) π) : ρ * sin u * cosh (watsonContourHeight ρ u) = u := by
  have hgt := one_lt_inv_mul_sinc hρ hu
  rw [watsonContourHeight, cosh_arcosh hgt.le]
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hs_ne : sinc u ≠ 0 := (sinc_pos (abs_lt.mpr hu)).ne'
    have hsin_ne : sin u ≠ 0 := by
      have := sinc_of_ne_zero hu0
      intro h0
      rw [h0, zero_div] at this
      exact hs_ne this
    rw [sinc_of_ne_zero hu0]
    field_simp [hρ.1.ne', hu0, hsin_ne]

private lemma watsonContourHeight_sub_mul_cos_mul_sinh {ρ u : ℝ} (hρ : ρ ∈ Ioo 0 1)
    (hu : u ∈ Ioo (-π) π) (hu0 : u ≠ 0) :
    watsonContourHeight ρ u - ρ * cos u * sinh (watsonContourHeight ρ u) =
      watsonExponent |u| ρ := by
  have hgt := one_lt_inv_mul_sinc hρ hu
  have hpos_abs : |u| ∈ Ioo 0 π := ⟨abs_pos.mpr hu0, abs_lt.mpr hu⟩
  have hsin_pos : 0 < sin |u| := sin_pos_of_mem_Ioo hpos_abs
  have hden_pos : 0 < ρ * sin |u| := mul_pos hρ.1 hsin_pos
  have hrad_pos : 0 < |u| ^ 2 - ρ ^ 2 * sin |u| ^ 2 :=
    radicand_pos_of_mem_Ioo hpos_abs ⟨hρ.1, hρ.2.le⟩
  have hs_abs : sinc u = sin |u| / |u| := by
    rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · rw [abs_of_neg hneg, ← sinc_neg, sinc_of_ne_zero (neg_pos.mpr hneg).ne']
    · rw [abs_of_pos hpos, sinc_of_ne_zero hpos.ne']
  have hcos_abs : cos u = cos |u| := by
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, cos_neg]
  have hinv_eq : (ρ * sinc u)⁻¹ = |u| / (ρ * sin |u|) := by
    rw [hs_abs]; field_simp [hρ.1.ne', hsin_pos.ne', (abs_pos.mpr hu0).ne']
  have hsinh : sinh (watsonContourHeight ρ u) =
      √(|u| ^ 2 - ρ ^ 2 * sin |u| ^ 2) / (ρ * sin |u|) := by
    rw [watsonContourHeight, sinh_arcosh hgt.le, hinv_eq]
    have hsq : (|u| / (ρ * sin |u|)) ^ 2 - 1 =
        (|u| ^ 2 - ρ ^ 2 * sin |u| ^ 2) / (ρ * sin |u|) ^ 2 := by
      field_simp [hρ.1.ne', hsin_pos.ne']
    rw [hsq, sqrt_div hrad_pos.le, sqrt_sq hden_pos.le]
  rw [watsonExponent_eq_arcosh_sub hpos_abs hρ.1, hsinh, watsonContourHeight, hinv_eq, hcos_abs]
  field_simp [hρ.1.ne', hsin_pos.ne']

private noncomputable def watsonIntegrandF (n : ℕ) (ρ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (n : ℂ) * ((ρ : ℂ) * Complex.sin z - z))

private noncomputable def watsonIntegrandF' (n : ℕ) (ρ : ℝ) (z : ℂ) : ℂ :=
  watsonIntegrandF n ρ z * (-Complex.I * (n : ℂ) * ((ρ : ℂ) * Complex.cos z - 1))

private lemma hasDerivAt_watsonIntegrandF (n : ℕ) (ρ : ℝ) (z : ℂ) :
    HasDerivAt (watsonIntegrandF n ρ) (watsonIntegrandF' n ρ z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ (ρ : ℂ) * Complex.sin w - w)
      ((ρ : ℂ) * Complex.cos z - 1) z :=
    ((Complex.hasDerivAt_sin z).const_mul (ρ : ℂ)).sub (hasDerivAt_id' z)
  have h2 : HasDerivAt (fun w : ℂ ↦ -Complex.I * (n : ℂ) * ((ρ : ℂ) * Complex.sin w - w))
      (-Complex.I * (n : ℂ) * ((ρ : ℂ) * Complex.cos z - 1)) z :=
    h1.const_mul (-Complex.I * (n : ℂ))
  exact h2.cexp

private lemma continuous_watsonIntegrandF (n : ℕ) (ρ : ℝ) :
    Continuous (watsonIntegrandF n ρ) := by
  have h : watsonIntegrandF n ρ = fun z : ℂ ↦
      Complex.exp (-Complex.I * (n : ℂ) * ((ρ : ℂ) * Complex.sin z - z)) := rfl
  rw [h]; fun_prop

private lemma continuous_watsonIntegrandF' (n : ℕ) (ρ : ℝ) :
    Continuous (watsonIntegrandF' n ρ) := by
  have h : watsonIntegrandF' n ρ = fun z : ℂ ↦
      watsonIntegrandF n ρ z * (-Complex.I * (n : ℂ) * ((ρ : ℂ) * Complex.cos z - 1)) := rfl
  rw [h]
  exact (continuous_watsonIntegrandF n ρ).mul (by fun_prop)

private lemma watsonIntegrandF_ofReal_re (n : ℕ) (ρ u : ℝ) :
    (watsonIntegrandF n ρ (u : ℂ)).re = cos ((n : ℝ) * ρ * sin u - (n : ℝ) * u) := by
  have harg : -Complex.I * (n : ℂ) * ((ρ : ℂ) * Complex.sin (u : ℂ) - (u : ℂ)) =
      ((-((n : ℝ) * ρ * sin u - (n : ℝ) * u) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_sin]
    push_cast
    ring
  rw [watsonIntegrandF, harg, Complex.exp_ofReal_mul_I_re, cos_neg]

private lemma watsonIntegrandF_contour_eq {n : ℕ} {ρ u : ℝ} (hρ : ρ ∈ Ioo 0 1)
    (hu : u ∈ Ioo (-π) π) (hu0 : u ≠ 0) :
    watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) =
      (Real.exp (-(n : ℝ) * watsonExponent |u| ρ) : ℂ) := by
  set v : ℝ := watsonContourHeight ρ u
  have hsin : Complex.sin ((u : ℂ) + Complex.I * (v : ℂ)) =
      (sin u * cosh v : ℝ) + (cos u * sinh v : ℝ) * Complex.I := by
    rw [show (u : ℂ) + Complex.I * (v : ℂ) = (u : ℂ) + (v : ℂ) * Complex.I by ring,
      Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; rfl
  have hmc : ρ * sin u * cosh v = u := mul_sin_mul_cosh_watsonContourHeight hρ hu
  have harg : -Complex.I * (n : ℂ) * ((ρ : ℂ) * Complex.sin ((u : ℂ) + Complex.I * (v : ℂ)) -
        ((u : ℂ) + Complex.I * (v : ℂ))) =
      ((-(n : ℝ) * watsonExponent |u| ρ : ℝ) : ℂ) := by
    rw [hsin, ← watsonContourHeight_sub_mul_cos_mul_sinh hρ hu hu0]
    have hsub : (ρ : ℂ) * ((sin u * cosh v : ℝ) + (cos u * sinh v : ℝ) * Complex.I) -
        ((u : ℂ) + Complex.I * (v : ℂ)) =
        (((ρ * cos u * sinh v - v : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
        linarith [hmc]
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one,
          zero_add]
        ring
    rw [hsub]
    calc
      -Complex.I * (n : ℂ) * (((ρ * cos u * sinh v - v : ℝ) : ℂ) * Complex.I)
          = (-(Complex.I * Complex.I)) * ((n : ℂ) * ((ρ * cos u * sinh v - v : ℝ) : ℂ)) := by
            ring
      _ = ((n : ℂ) * ((ρ * cos u * sinh v - v : ℝ) : ℂ)) := by
            rw [Complex.I_mul_I, neg_neg, one_mul]
      _ = ((-(n : ℝ) * (v - ρ * cos u * sinh v) : ℝ) : ℂ) := by push_cast; ring
  rw [watsonIntegrandF, harg, ← Complex.ofReal_exp]

private lemma norm_watsonIntegrandF_add_I_mul_le {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {x y : ℝ} (hx : cos x ≤ 0) (hy : 0 ≤ y) :
    ‖watsonIntegrandF n ρ ((x : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.exp (-y) := by
  have hsin : Complex.sin ((x : ℂ) + Complex.I * (y : ℂ)) =
      (sin x * cosh y : ℝ) + (cos x * sinh y : ℝ) * Complex.I := by
    rw [show (x : ℂ) + Complex.I * (y : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I by ring,
      Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; rfl
  have hre : (-Complex.I * (n : ℂ) * ((ρ : ℂ) * Complex.sin ((x : ℂ) + Complex.I * (y : ℂ)) -
      ((x : ℂ) + Complex.I * (y : ℂ)))).re = (n : ℝ) * (ρ * cos x * sinh y - y) := by
    rw [hsin]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, Complex.natCast_re,
      zero_mul, Complex.neg_im, Complex.I_im, Complex.natCast_im, mul_zero, sub_zero,
      Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_im, Complex.ofReal_im,
      Complex.add_im, Complex.sub_im, zero_add]
    ring
  rw [watsonIntegrandF, Complex.norm_exp, hre]
  have hsinh : 0 ≤ sinh y := sinh_nonneg_iff.mpr hy
  have hterm : ρ * cos x * sinh y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hρ hx) hsinh
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) * (ρ * cos x * sinh y - y) ≤ -y := by nlinarith
  exact Real.exp_le_exp.mpr hle

private lemma watsonIntegrandF_pi_eq_neg_pi (n : ℕ) (ρ y : ℝ) :
    watsonIntegrandF n ρ ((π : ℂ) + Complex.I * (y : ℂ)) =
      watsonIntegrandF n ρ ((-π : ℂ) + Complex.I * (y : ℂ)) := by
  have hsin : Complex.sin ((π : ℂ) + Complex.I * (y : ℂ)) =
      Complex.sin ((-π : ℂ) + Complex.I * (y : ℂ)) := by
    rw [show (π : ℂ) + Complex.I * (y : ℂ) = ((-π : ℂ) + Complex.I * (y : ℂ)) + 2 * π by ring,
      Complex.sin_add_two_pi]
  have hdiff : -Complex.I * (n : ℂ) * ((ρ : ℂ) * Complex.sin ((π : ℂ) + Complex.I * (y : ℂ)) -
        ((π : ℂ) + Complex.I * (y : ℂ))) =
      -Complex.I * (n : ℂ) * ((ρ : ℂ) * Complex.sin ((-π : ℂ) + Complex.I * (y : ℂ)) -
        ((-π : ℂ) + Complex.I * (y : ℂ))) + (n : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    rw [hsin]; ring
  rw [watsonIntegrandF, watsonIntegrandF, hdiff, Complex.exp_add, Complex.exp_natCast_mul,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma watson_contour_rect_eq {n : ℕ} {ρ a : ℝ} (hρ : ρ ∈ Ioo 0 1)
    (ha : a ∈ Ioo (π / 2) π) :
    ∫ u in (-a)..a,
        (watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) *
          (1 + Complex.I * (watsonContourDeriv ρ u : ℂ)) - watsonIntegrandF n ρ (u : ℂ)) =
      Complex.I * ∫ y in (0 : ℝ)..watsonContourHeight ρ a,
        (watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (y : ℂ)) -
          watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (y : ℂ))) := by
  set v : ℝ → ℝ := watsonContourHeight ρ
  set v' : ℝ → ℝ := watsonContourDeriv ρ
  let z : ℝ → ℝ → ℂ := fun t u ↦ (u : ℂ) + Complex.I * (t : ℂ) * (v u : ℂ)
  let H : ℝ → ℝ → ℂ := fun t u ↦
    watsonIntegrandF' n ρ (z t u) * (Complex.I * (v u : ℂ)) *
      (1 + Complex.I * (t : ℂ) * (v' u : ℂ)) +
      watsonIntegrandF n ρ (z t u) * (Complex.I * (v' u : ℂ))
  have ha_sub : Icc (-a) a ⊆ Ioo (-π) π := fun u hu ↦
    ⟨by linarith [hu.1, ha.2], by linarith [hu.2, ha.2]⟩
  have hv_cont : ContinuousOn v (Icc (-a) a) :=
    (continuousOn_watsonContourHeight hρ).mono ha_sub
  have hv'_cont : ContinuousOn v' (Icc (-a) a) :=
    (continuousOn_watsonContourDeriv hρ).mono ha_sub
  have hz_cont : ContinuousOn (Function.uncurry z) (Icc (0 : ℝ) 1 ×ˢ Icc (-a) a) := by
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (-a) a) :=
      Complex.continuous_ofReal.comp_continuousOn continuousOn_snd
    have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (-a) a) :=
      Complex.continuous_ofReal.comp_continuousOn continuousOn_fst
    have hpv : ContinuousOn (fun p : ℝ × ℝ ↦ (v p.2 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (-a) a) :=
      Complex.continuous_ofReal.comp_continuousOn (hv_cont.comp continuousOn_snd fun _ h ↦ h.2)
    exact hp1.add ((continuousOn_const.mul hp2).mul hpv)
  have hH_cont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ Icc (-a) a) := by
    have hf : ContinuousOn (fun p : ℝ × ℝ ↦ watsonIntegrandF n ρ (z p.1 p.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-a) a) :=
      (continuous_watsonIntegrandF n ρ).comp_continuousOn hz_cont
    have hf' : ContinuousOn (fun p : ℝ × ℝ ↦ watsonIntegrandF' n ρ (z p.1 p.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-a) a) :=
      (continuous_watsonIntegrandF' n ρ).comp_continuousOn hz_cont
    have hpv : ContinuousOn (fun p : ℝ × ℝ ↦ (v p.2 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (-a) a) :=
      Complex.continuous_ofReal.comp_continuousOn (hv_cont.comp continuousOn_snd fun _ h ↦ h.2)
    have hpv' : ContinuousOn (fun p : ℝ × ℝ ↦ (v' p.2 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (-a) a) :=
      Complex.continuous_ofReal.comp_continuousOn (hv'_cont.comp continuousOn_snd fun _ h ↦ h.2)
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Icc (-a) a) :=
      Complex.continuous_ofReal.comp_continuousOn continuousOn_fst
    exact ((hf'.mul (continuousOn_const.mul hpv)).mul
      (continuousOn_const.add ((continuousOn_const.mul hp1).mul hpv'))).add
      (hf.mul (continuousOn_const.mul hpv'))
  have hint_t (u : ℝ) (hu : u ∈ Icc (-a) a) :
      ∫ t in (0 : ℝ)..1, H t u =
        watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (v u : ℂ)) *
          (1 + Complex.I * (v' u : ℂ)) - watsonIntegrandF n ρ (u : ℂ) := by
    have hcH : Continuous (fun t : ℝ ↦ H t u) := by
      have hc0 : Continuous fun t : ℝ ↦ z t u := by
        dsimp [z]; fun_prop
      dsimp [H]
      exact (((continuous_watsonIntegrandF' n ρ).comp hc0).mul continuous_const |>.mul
        (by fun_prop)).add (((continuous_watsonIntegrandF n ρ).comp hc0).mul continuous_const)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ watsonIntegrandF n ρ (z s u) *
          (1 + Complex.I * (s : ℂ) * (v' u : ℂ))) (H t u) t := by
      intro t _
      have hz_t : HasDerivAt (fun s : ℝ ↦ z s u) (Complex.I * (v u : ℂ)) t := by
        have hid := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
        have hlin : HasDerivAt (fun s : ℝ ↦ (u : ℂ) + (Complex.I * (v u : ℂ)) * (s : ℂ))
            (0 + Complex.I * (v u : ℂ) * 1) t :=
          (hasDerivAt_const t (u : ℂ)).fun_add (hid.const_mul (Complex.I * (v u : ℂ)))
        exact (hlin.congr_deriv (by simp)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by dsimp [z]; ring)
      have hf_t := (hasDerivAt_watsonIntegrandF n ρ (z t u)).scomp t hz_t
      have hw_t : HasDerivAt (fun s : ℝ ↦ 1 + Complex.I * (s : ℂ) * (v' u : ℂ))
          (Complex.I * (v' u : ℂ)) t := by
        have hid := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
        have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + (Complex.I * (v' u : ℂ)) * (s : ℂ))
            (0 + Complex.I * (v' u : ℂ) * 1) t :=
          (hasDerivAt_const t (1 : ℂ)).fun_add (hid.const_mul (Complex.I * (v' u : ℂ)))
        exact (hlin.congr_deriv (by simp)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by ring)
      refine (hf_t.mul hw_t).congr_deriv ?_
      dsimp [H]; ring
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcH.intervalIntegrable 0 1)
    simpa [z] using heval
  have hint_u (t : ℝ) :
      ∫ u in (-a)..a, H t u =
        Complex.I * (v a : ℂ) *
          (watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (t : ℂ) * (v a : ℂ)) -
            watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (t : ℂ) * (v a : ℂ))) := by
    have ha_le : -a ≤ a := by linarith [ha.1, pi_pos]
    have hcH : ContinuousOn (fun u : ℝ ↦ H t u) (Icc (-a) a) := by
      have hz_u_c : ContinuousOn (fun u : ℝ ↦ z t u) (Icc (-a) a) :=
        Complex.continuous_ofReal.continuousOn.add
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hv_cont))
      have hf_u_c := (continuous_watsonIntegrandF n ρ).comp_continuousOn hz_u_c
      have hf'_u_c := (continuous_watsonIntegrandF' n ρ).comp_continuousOn hz_u_c
      have hv_c := Complex.continuous_ofReal.comp_continuousOn hv_cont
      have hv'_c := Complex.continuous_ofReal.comp_continuousOn hv'_cont
      exact ((hf'_u_c.mul (continuousOn_const.mul hv_c)).mul
        (continuousOn_const.add (continuousOn_const.mul hv'_c))).add
        (hf_u_c.mul (continuousOn_const.mul hv'_c))
    have hderiv : ∀ u ∈ uIcc (-a) a,
        HasDerivAt (fun s : ℝ ↦ watsonIntegrandF n ρ (z t s) * (Complex.I * (v s : ℂ)))
          (H t u) u := by
      intro u hu
      rw [uIcc_of_le ha_le] at hu
      have hdv := hasDerivAt_watsonContourHeight hρ (ha_sub hu)
      have hdvc : HasDerivAt (fun s : ℝ ↦ (v s : ℂ)) (v' u : ℂ) u :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hdv
      have hidu : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 u :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_id' u)
      have hz_u : HasDerivAt (fun s : ℝ ↦ z t s) (1 + Complex.I * (t : ℂ) * (v' u : ℂ)) u :=
        (hidu.fun_add (hdvc.const_mul (Complex.I * (t : ℂ)))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hf_u := (hasDerivAt_watsonIntegrandF n ρ (z t u)).scomp u hz_u
      refine (hf_u.mul (hdvc.const_mul Complex.I)).congr_deriv ?_
      dsimp [H]; ring
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcH.intervalIntegrable_of_Icc ha_le)
    rw [heval]
    have hvn : v (-a) = v a := watsonContourHeight_neg ρ a
    have harg_neg : ((-a : ℝ) : ℂ) + Complex.I * (t : ℂ) * (v a : ℂ) =
        -(a : ℂ) + Complex.I * (t : ℂ) * (v a : ℂ) := by
      rw [Complex.ofReal_neg]
    dsimp [z]; rw [hvn, harg_neg]; ring
  have hprod_int : IntegrableOn (Function.uncurry H) (uIoc (0 : ℝ) 1 ×ˢ uIoc (-a) a) := by
    have hcmp : IntegrableOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ Icc (-a) a) :=
      hH_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsub : uIoc (0 : ℝ) 1 ×ˢ uIoc (-a) a ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-a) a := by
      rw [← uIcc_of_le zero_le_one, ← uIcc_of_le (by linarith [ha.1, pi_pos] : -a ≤ a)]
      exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
    exact hcmp.mono_set hsub
  have hswap := (MeasureTheory.intervalIntegral_intervalIntegral_swap hprod_int).symm
  have hLHS : ∫ u in (-a)..a,
      (watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (v u : ℂ)) *
        (1 + Complex.I * (v' u : ℂ)) - watsonIntegrandF n ρ (u : ℂ)) =
      ∫ u in (-a)..a, ∫ t in (0 : ℝ)..1, H t u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by linarith [ha.1, pi_pos])] at hu
    exact (hint_t u hu).symm
  have hRHS : ∫ t in (0 : ℝ)..1, ∫ u in (-a)..a, H t u =
      Complex.I * ∫ y in (0 : ℝ)..v a,
        (watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (y : ℂ)) -
          watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (y : ℂ))) := by
    have hcongr : ∫ t in (0 : ℝ)..1, ∫ u in (-a)..a, H t u =
        Complex.I * ((v a : ℂ) * ∫ t in (0 : ℝ)..1,
          (watsonIntegrandF n ρ ((a : ℂ) + Complex.I * ((t * v a : ℝ) : ℂ)) -
            watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * ((t * v a : ℝ) : ℂ)))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hint_u t]
      simp only [Complex.ofReal_mul, mul_assoc]
    rw [hcongr]
    congr 1
    rw [← Complex.real_smul, intervalIntegral.smul_integral_comp_mul_right
      (fun y : ℝ ↦ watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (y : ℂ)) -
        watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (y : ℂ))) (v a)]
    simp
  exact hLHS.trans (hswap.trans hRHS)

private lemma watson_integral_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    besselJ (n : ℝ) ((n : ℝ) * ρ) =
      π⁻¹ * ∫ ϑ in (0 : ℝ)..π, Real.exp (-(n : ℝ) * watsonExponent ϑ ρ) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(n : ℝ) * watsonExponent |u| ρ)
  have hg_meas : Measurable g := by
    have hw : Measurable fun u : ℝ ↦ watsonExponent |u| ρ := by
      simp_rw [watsonExponent_def]
      measurability
    exact (measurable_const.mul hw).exp
  have hg_bound (u : ℝ) (hu : u ∈ Icc (-π) π) : ‖g u‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hnn : 0 ≤ watsonExponent |u| ρ := by
      rcases eq_or_ne |u| 0 with h0 | h0
      · simp [h0]
      · rcases (abs_le.mpr hu).eq_or_lt with hpi | hpi
        · simp [hpi]
        · exact (watsonExponent_pos ⟨abs_pos.mpr (abs_ne_zero.mp h0), hpi⟩
            ⟨hρ.1, hρ.2.le⟩).le
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hnn
  have hg_int : IntervalIntegrable g volume (-π) π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])]
    exact (Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
      hg_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc hg_bound)).mono_set Ioc_subset_Icc_self
  let cfun : ℝ → ℝ := fun u ↦ cos ((n : ℝ) * ρ * sin u - (n : ℝ) * u)
  have hc_int : ∀ x y : ℝ, IntervalIntegrable cfun volume x y := fun x y ↦
    (by fun_prop : Continuous cfun).intervalIntegrable x y
  have hLHS_lim : Tendsto (fun a : ℝ ↦ (∫ u in (-a)..a,
      (watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) *
        (1 + Complex.I * (watsonContourDeriv ρ u : ℂ)) -
        watsonIntegrandF n ρ (u : ℂ))).re)
      (𝓝[<] π) (𝓝 ((∫ u in (-π)..π, g u) - ∫ u in (-π)..π, cfun u)) := by
    have hev : ∀ᶠ a in 𝓝[<] π,
        (∫ u in (-a)..a,
          (watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) *
            (1 + Complex.I * (watsonContourDeriv ρ u : ℂ)) -
            watsonIntegrandF n ρ (u : ℂ))).re =
          (∫ u in (-a)..a, g u) - ∫ u in (-a)..a, cfun u := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith [pi_pos] : (0 : ℝ) < π)] with a ha
      have ha_sub : Icc (-a) a ⊆ Ioo (-π) π := fun u hu ↦
        ⟨by linarith [hu.1, ha.2], by linarith [hu.2, ha.2]⟩
      have hv_c := (continuousOn_watsonContourHeight hρ).mono ha_sub
      have hv'_c := (continuousOn_watsonContourDeriv hρ).mono ha_sub
      have hz_c : ContinuousOn
          (fun u : ℝ ↦ (u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) (Icc (-a) a) :=
        Complex.continuous_ofReal.continuousOn.add
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hv_c))
      have hF1_c : ContinuousOn (fun u : ℝ ↦
          watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) *
            (1 + Complex.I * (watsonContourDeriv ρ u : ℂ))) (Icc (-a) a) :=
        ((continuous_watsonIntegrandF n ρ).comp_continuousOn hz_c).mul
          (continuousOn_const.add
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hv'_c)))
      have hF_c : ContinuousOn (fun u : ℝ ↦
          watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) *
            (1 + Complex.I * (watsonContourDeriv ρ u : ℂ)) -
            watsonIntegrandF n ρ (u : ℂ)) (Icc (-a) a) :=
        hF1_c.sub ((continuous_watsonIntegrandF n ρ).comp Complex.continuous_ofReal).continuousOn
      have hcont_re : IntervalIntegrable (fun u : ℝ ↦
          watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) *
            (1 + Complex.I * (watsonContourDeriv ρ u : ℂ)) -
            watsonIntegrandF n ρ (u : ℂ)) volume (-a) a :=
        hF_c.intervalIntegrable_of_Icc (by linarith [ha.1])
      rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re hcont_re]
      have hsub_int : (∫ u in (-a)..a,
          RCLike.re (watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) *
            (1 + Complex.I * (watsonContourDeriv ρ u : ℂ)) - watsonIntegrandF n ρ (u : ℂ))) =
          (∫ u in (-a)..a,
            (watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) *
              (1 + Complex.I * (watsonContourDeriv ρ u : ℂ))).re) -
            ∫ u in (-a)..a, cfun u := by
        have h1 : IntervalIntegrable (fun u : ℝ ↦
            (watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) *
              (1 + Complex.I * (watsonContourDeriv ρ u : ℂ))).re) volume (-a) a := by
          have h1c : ContinuousOn (fun u : ℝ ↦
              (watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) *
                (1 + Complex.I * (watsonContourDeriv ρ u : ℂ))).re) (Icc (-a) a) :=
            Complex.continuous_re.comp_continuousOn hF1_c
          exact h1c.intervalIntegrable_of_Icc (by linarith [ha.1])
        rw [← intervalIntegral.integral_sub h1 (hc_int (-a) a)]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        simp [RCLike.re_to_complex, cfun, watsonIntegrandF_ofReal_re]
      rw [hsub_int]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ u : ℝ, u ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hae] with u hu0 hu_mem
      rw [uIoc_of_le (by linarith [ha.1])] at hu_mem
      have hu_oo : u ∈ Ioo (-π) π := ha_sub ⟨hu_mem.1.le, hu_mem.2⟩
      rw [watsonIntegrandF_contour_eq hρ hu_oo hu0]
      simp [-Complex.ofReal_exp, g]
    have hg_prim := intervalIntegral.continuousOn_primitive_interval' hg_int
      (by rw [uIcc_of_le (by linarith [pi_pos])]; constructor <;> linarith [pi_pos] :
        (0 : ℝ) ∈ uIcc (-π) π)
    have huicc : uIcc (-π) π = Icc (-π) π := uIcc_of_le (by linarith [pi_pos])
    have htend_pos : Tendsto (fun a : ℝ ↦ a) (𝓝[<] π) (𝓝[Icc (-π) π] π) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT pi_pos] with a ha
      exact ⟨by linarith [ha.1, pi_pos], ha.2.le⟩
    have htend_neg : Tendsto (fun a : ℝ ↦ -a) (𝓝[<] π) (𝓝[Icc (-π) π] (-π)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_neg.tendsto π).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT pi_pos] with a ha
      exact ⟨by linarith [ha.2], by linarith [ha.1, pi_pos]⟩
    have hg_right : Tendsto (fun a : ℝ ↦ ∫ u in (0 : ℝ)..a, g u) (𝓝[<] π)
        (𝓝 (∫ u in (0 : ℝ)..π, g u)) := by
      have hmem : π ∈ uIcc (-π) π := by rw [huicc]; exact ⟨by linarith [pi_pos], le_rfl⟩
      exact (hg_prim π hmem).tendsto.comp (by simpa [huicc] using htend_pos)
    have hg_left : Tendsto (fun a : ℝ ↦ ∫ u in (0 : ℝ)..(-a), g u) (𝓝[<] π)
        (𝓝 (∫ u in (0 : ℝ)..(-π), g u)) := by
      have hmem : -π ∈ uIcc (-π) π := by rw [huicc]; exact ⟨le_rfl, by linarith [pi_pos]⟩
      exact (hg_prim (-π) hmem).tendsto.comp (by simpa [huicc] using htend_neg)
    have hg_lim : Tendsto (fun a : ℝ ↦ ∫ u in (-a)..a, g u) (𝓝[<] π)
        (𝓝 (∫ u in (-π)..π, g u)) := by
      have heq : ∀ a ∈ Icc (0 : ℝ) π,
          (∫ u in (-a)..a, g u) = (∫ u in (0 : ℝ)..a, g u) - (∫ u in (0 : ℝ)..(-a), g u) := by
        intro a ha
        have h1 : IntervalIntegrable g volume (-a) 0 := hg_int.mono_set
          (uIcc_subset_uIcc
            (by rw [huicc]; exact ⟨by linarith [ha.2], by linarith [ha.1, pi_pos]⟩)
            (by rw [huicc]; constructor <;> linarith [pi_pos]))
        have h2 : IntervalIntegrable g volume 0 a := hg_int.mono_set
          (uIcc_subset_uIcc (by rw [huicc]; constructor <;> linarith [pi_pos])
            (by rw [huicc]; exact ⟨by linarith [ha.1, pi_pos], ha.2⟩))
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
          intervalIntegral.integral_symm (-a) 0]
        ring
      have hev_g : (fun a : ℝ ↦ ∫ u in (-a)..a, g u) =ᶠ[𝓝[<] π]
          fun a : ℝ ↦ (∫ u in (0 : ℝ)..a, g u) - (∫ u in (0 : ℝ)..(-a), g u) := by
        filter_upwards [Ioo_mem_nhdsLT pi_pos] with a ha
        exact heq a ⟨ha.1.le, ha.2.le⟩
      rw [heq π ⟨pi_pos.le, le_rfl⟩]
      exact (hg_right.sub hg_left).congr' hev_g.symm
    have hc_prim := intervalIntegral.continuous_primitive hc_int 0
    have hc_lim : Tendsto (fun a : ℝ ↦ ∫ u in (-a)..a, cfun u) (𝓝[<] π)
        (𝓝 (∫ u in (-π)..π, cfun u)) := by
      have heq_c : ∀ a : ℝ, (∫ u in (-a)..a, cfun u) =
          (∫ u in (0 : ℝ)..a, cfun u) - (∫ u in (0 : ℝ)..(-a), cfun u) := fun a ↦ by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hc_int (-a) 0) (hc_int 0 a),
          intervalIntegral.integral_symm (-a) 0]
        ring
      simp_rw [heq_c]
      exact ((hc_prim.tendsto π).mono_left nhdsWithin_le_nhds).sub
        (((hc_prim.comp continuous_neg).tendsto π).mono_left nhdsWithin_le_nhds)
    exact (hg_lim.sub hc_lim).congr' (hev.mono fun _ h ↦ h.symm)
  have hRHS_lim : Tendsto (fun a : ℝ ↦ (Complex.I * ∫ y in (0 : ℝ)..watsonContourHeight ρ a,
      (watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (y : ℂ)) -
        watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (y : ℂ)))).re) (𝓝[<] π) (𝓝 0) := by
    let G : ℝ → ℝ → ℂ := fun a y ↦
      Set.indicator (Iic (watsonContourHeight ρ a))
        (fun s : ℝ ↦ watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (s : ℂ)) -
          watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (s : ℂ))) y
    have hG_int : Tendsto (fun a : ℝ ↦ ∫ y in Ioi (0 : ℝ), G a y) (𝓝[<] π) (𝓝 0) := by
      have h0 : (0 : ℂ) = ∫ _ in Ioi (0 : ℝ), (0 : ℂ) := by simp
      rw [h0]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun y : ℝ ↦ 2 * Real.exp (-y)) ?_ ?_ ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT (by linarith [pi_pos] : π / 2 < π)] with a _
        have hcont_y : Continuous fun s : ℝ ↦
            watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (s : ℂ)) -
              watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (s : ℂ)) := by
          have hc1 : Continuous fun s : ℝ ↦ (a : ℂ) + Complex.I * (s : ℂ) := by fun_prop
          have hc2 : Continuous fun s : ℝ ↦ (-a : ℂ) + Complex.I * (s : ℂ) := by fun_prop
          exact ((continuous_watsonIntegrandF n ρ).comp hc1).sub
            ((continuous_watsonIntegrandF n ρ).comp hc2)
        exact (hcont_y.measurable.indicator measurableSet_Iic).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT (by linarith [pi_pos] : π / 2 < π)] with a ha
        refine (ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall fun y (hy : 0 < y) ↦ ?_)
        have hcos_le : cos a ≤ 0 :=
          cos_nonpos_of_pi_div_two_le_of_le ha.1.le (by linarith [ha.2, pi_pos])
        have hcos_neg_le : cos (-a) ≤ 0 := by rwa [cos_neg]
        have hb1 := norm_watsonIntegrandF_add_I_mul_le hn hρ.1.le hcos_le hy.le
        have hb2 := norm_watsonIntegrandF_add_I_mul_le hn hρ.1.le hcos_neg_le hy.le
        rw [Complex.ofReal_neg] at hb2
        have hind : ‖G a y‖ ≤ ‖watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (y : ℂ)) -
            watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (y : ℂ))‖ :=
          norm_indicator_le_norm_self _ _
        calc
          ‖G a y‖ ≤ ‖watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (y : ℂ))‖ +
              ‖watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (y : ℂ))‖ :=
            hind.trans (norm_sub_le _ _)
          _ ≤ Real.exp (-y) + Real.exp (-y) := add_le_add hb1 hb2
          _ = 2 * Real.exp (-y) := by ring
      · have hexp := (exp_neg_integrableOn_Ioi (0 : ℝ) zero_lt_one).const_mul 2
        simpa [neg_one_mul] using hexp
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y _ ↦ ?_)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hdiff_lim : Tendsto (fun a : ℝ ↦
            ‖watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (y : ℂ)) -
              watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (y : ℂ))‖) (𝓝[<] π) (𝓝 0) := by
          have hc : Continuous fun a : ℝ ↦
              ‖watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (y : ℂ)) -
                watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (y : ℂ))‖ := by
            have hc1 : Continuous fun a : ℝ ↦ (a : ℂ) + Complex.I * (y : ℂ) := by fun_prop
            have hc2 : Continuous fun a : ℝ ↦ (-a : ℂ) + Complex.I * (y : ℂ) := by fun_prop
            exact (((continuous_watsonIntegrandF n ρ).comp hc1).sub
              ((continuous_watsonIntegrandF n ρ).comp hc2)).norm
          have hpi_zero :
              ‖watsonIntegrandF n ρ ((π : ℂ) + Complex.I * (y : ℂ)) -
                watsonIntegrandF n ρ ((-π : ℂ) + Complex.I * (y : ℂ))‖ = 0 := by
            rw [watsonIntegrandF_pi_eq_neg_pi, sub_self, norm_zero]
          simpa [hpi_zero] using (hc.tendsto π).mono_left nhdsWithin_le_nhds
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
          (fun a ↦ norm_nonneg _) (fun a ↦ norm_indicator_le_norm_self _ _)
    have hev_eq : ∀ᶠ (a : ℝ) in 𝓝[<] π,
        (Complex.I * ∫ y in (0 : ℝ)..watsonContourHeight ρ a,
          (watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (y : ℂ)) -
            watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (y : ℂ)))).re =
          (Complex.I * ∫ y in Ioi (0 : ℝ), G a y).re := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith [pi_pos] : π / 2 < π)] with a ha
      have ha_oo : a ∈ Ioo (-π) π := ⟨by linarith [ha.1, pi_pos], ha.2⟩
      have hv_pos : 0 < watsonContourHeight ρ a := watsonContourHeight_pos hρ ha_oo
      have hint_eq : ∫ y in (0 : ℝ)..watsonContourHeight ρ a,
          (watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (y : ℂ)) -
            watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (y : ℂ))) =
          ∫ y in Ioi (0 : ℝ), G a y := by
        rw [intervalIntegral.integral_of_le hv_pos.le, ← Set.Ioi_inter_Iic,
          ← MeasureTheory.setIntegral_indicator measurableSet_Iic]
      rw [hint_eq]
    have hre_lim : Tendsto (fun a : ℝ ↦ (Complex.I * ∫ y in Ioi (0 : ℝ), G a y).re)
        (𝓝[<] π) (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ ↦ Complex.I * ∫ y in Ioi (0 : ℝ), G a y)
          (𝓝[<] π) (𝓝 0) := by
        simpa using hG_int.const_mul Complex.I
      simpa only [Function.comp_def, Complex.zero_re] using
        (Complex.continuous_re.tendsto 0).comp h1
    exact hre_lim.congr' (hev_eq.mono fun _ h ↦ h.symm)
  have heq_sides : ∀ᶠ a in 𝓝[<] π,
      (∫ u in (-a)..a,
        (watsonIntegrandF n ρ ((u : ℂ) + Complex.I * (watsonContourHeight ρ u : ℂ)) *
          (1 + Complex.I * (watsonContourDeriv ρ u : ℂ)) -
          watsonIntegrandF n ρ (u : ℂ))).re =
      (Complex.I * ∫ y in (0 : ℝ)..watsonContourHeight ρ a,
        (watsonIntegrandF n ρ ((a : ℂ) + Complex.I * (y : ℂ)) -
          watsonIntegrandF n ρ ((-a : ℂ) + Complex.I * (y : ℂ)))).re := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith [pi_pos] : π / 2 < π)] with a ha
    rw [watson_contour_rect_eq hρ ha]
  have hlim_zero : (∫ u in (-π)..π, g u) - ∫ u in (-π)..π, cfun u = 0 :=
    tendsto_nhds_unique (hLHS_lim.congr' heq_sides) hRHS_lim
  have hg_even : ∫ u in (-π)..π, g u = 2 * ∫ ϑ in (0 : ℝ)..π, g ϑ := by
    have h1 : IntervalIntegrable g volume (-π) 0 := hg_int.mono_set
      (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨le_rfl, by linarith [pi_pos]⟩)
        (by rw [uIcc_of_le (by linarith [pi_pos])]; constructor <;> linarith [pi_pos]))
    have h2 : IntervalIntegrable g volume 0 π := hg_int.mono_set
      (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith [pi_pos])]; constructor <;> linarith [pi_pos])
        (by rw [uIcc_of_le (by linarith [pi_pos])]; exact ⟨by linarith [pi_pos], le_rfl⟩))
    have hsym : ∫ u in (-π)..0, g u = ∫ u in (0 : ℝ)..π, g u := by
      simpa [g, abs_neg] using
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π) g).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hsym, two_mul]
  have hc_even : ∫ u in (-π)..π, cfun u = 2 * ∫ ϑ in (0 : ℝ)..π, cfun ϑ := by
    have hsym : ∫ u in (-π)..0, cfun u = ∫ u in (0 : ℝ)..π, cfun u := by
      have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π) cfun).symm
      rw [neg_zero] at h
      rw [h]
      refine intervalIntegral.integral_congr fun ϑ _ ↦ ?_
      dsimp [cfun]
      rw [sin_neg, show (n : ℝ) * ρ * -sin ϑ - (n : ℝ) * -ϑ =
        -((n : ℝ) * ρ * sin ϑ - (n : ℝ) * ϑ) by ring, cos_neg]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc_int (-π) 0) (hc_int 0 π),
      hsym, two_mul]
  have hbess : besselJ (n : ℝ) ((n : ℝ) * ρ) = π⁻¹ * ∫ ϑ in (0 : ℝ)..π, cfun ϑ := by
    have h := besselJ_int_eq_integral (n : ℤ) ((n : ℝ) * ρ)
    simpa [cfun, Int.cast_natCast] using h
  have hg_pos_eq : ∫ ϑ in (0 : ℝ)..π, g ϑ =
      ∫ ϑ in (0 : ℝ)..π, Real.exp (-(n : ℝ) * watsonExponent ϑ ρ) := by
    refine intervalIntegral.integral_congr fun ϑ hϑ ↦ ?_
    rw [uIcc_of_le pi_pos.le] at hϑ
    simp [g, abs_of_nonneg hϑ.1]
  rw [hg_even, hc_even, hg_pos_eq] at hlim_zero
  have hint_eq : ∫ ϑ in (0 : ℝ)..π, cfun ϑ =
      ∫ ϑ in (0 : ℝ)..π, Real.exp (-(n : ℝ) * watsonExponent ϑ ρ) := by
    linarith
  rw [hbess, hint_eq]

/-- **Watson's steepest-descent integral representation**:
for `n : ℕ` with `1 ≤ n` and `ρ ∈ (0, 1]`,
`Real.besselJ (n : ℝ) ((n : ℝ) * ρ) =`
`π⁻¹ * ∫ ϑ in (0 : ℝ)..π, Real.exp (-(n : ℝ) * watsonExponent ϑ ρ)`. -/
theorem besselJ_eq_watson_integral {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    besselJ (n : ℝ) ((n : ℝ) * ρ) =
      π⁻¹ * ∫ ϑ in (0 : ℝ)..π, Real.exp (-(n : ℝ) * watsonExponent ϑ ρ) := by
  rcases hρ.2.eq_or_lt with rfl | hlt
  · have hLHS : Tendsto (fun r : ℝ ↦ besselJ (n : ℝ) ((n : ℝ) * r)) (𝓝[<] 1)
        (𝓝 (besselJ (n : ℝ) ((n : ℝ) * 1))) :=
      ((continuous_besselJ_natCast n).comp (continuous_const.mul continuous_id)).tendsto 1
        |>.mono_left nhdsWithin_le_nhds
    let F : ℝ → ℝ → ℝ := fun r ϑ ↦ Real.exp (-(n : ℝ) * watsonExponent ϑ r)
    have hF_lim : Tendsto (fun r : ℝ ↦ π⁻¹ * ∫ ϑ in (0 : ℝ)..π, F r ϑ) (𝓝[<] 1)
        (𝓝 (π⁻¹ * ∫ ϑ in (0 : ℝ)..π, F 1 ϑ)) := by
      refine Tendsto.const_mul π⁻¹ ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
        have hm : Measurable (F r) := by
          have hw : Measurable fun ϑ : ℝ ↦ watsonExponent ϑ r := by
            simp_rw [watsonExponent_def]
            measurability
          exact (measurable_const.mul hw).exp
        exact hm.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        refine Eventually.of_forall fun ϑ hϑ ↦ ?_
        rw [uIoc_of_le pi_pos.le] at hϑ
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have hnn : 0 ≤ watsonExponent ϑ r := by
          rcases hϑ.2.eq_or_lt with rfl | hlt_pi
          · simp
          · exact (watsonExponent_pos ⟨hϑ.1, hlt_pi⟩ ⟨hr.1, hr.2.le⟩).le
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hnn
      · have hae : ∀ᵐ ϑ : ℝ, ϑ ≠ π := ae_iff.mpr (by simp)
        refine hae.mono fun ϑ hϑ hmem ↦ ?_
        have hϑ_oo : ϑ ∈ Ioo 0 π := by
          rw [uIoc_of_le pi_pos.le] at hmem
          exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hϑ⟩
        have hcont_r : ContinuousAt (fun r : ℝ ↦ F r ϑ) 1 := by
          have hd := (hasDerivAt_watsonExponent_snd hϑ_oo ⟨zero_lt_one, le_rfl⟩).continuousAt
          exact Real.continuous_exp.continuousAt.comp (hd.const_mul (-(n : ℝ)))
        exact hcont_r.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun r : ℝ ↦ besselJ (n : ℝ) ((n : ℝ) * r)) =ᶠ[𝓝[<] 1]
        fun r : ℝ ↦ π⁻¹ * ∫ ϑ in (0 : ℝ)..π, F r ϑ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact watson_integral_of_mem_Ioo hn hr
    exact tendsto_nhds_unique (hLHS.congr' hev) hF_lim
  · exact watson_integral_of_mem_Ioo hn ⟨hρ.1, hlt⟩

/-! ### 4. Kapteyn Positivity, Monotonicity, and Upper Bounds -/

private lemma intervalIntegrable_exp_neg_mul_watsonExponent (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    IntervalIntegrable (fun ϑ : ℝ ↦ Real.exp (-(n : ℝ) * watsonExponent ϑ ρ)) volume 0 π := by
  have hm : Measurable (fun ϑ : ℝ ↦ Real.exp (-(n : ℝ) * watsonExponent ϑ ρ)) := by
    have hw : Measurable fun ϑ : ℝ ↦ watsonExponent ϑ ρ := by
      simp_rw [watsonExponent_def]
      measurability
    exact (measurable_const.mul hw).exp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun ϑ hϑ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have hnn : 0 ≤ watsonExponent ϑ ρ := by
    rcases hϑ.2.eq_or_lt with rfl | hlt
    · simp
    · exact (watsonExponent_pos ⟨hϑ.1, hlt⟩ hρ).le
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hnn

private lemma intervalIntegral_lt_of_lt_on_Ioo {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 π) (hg : IntervalIntegrable g volume 0 π)
    (hlt : ∀ ϑ ∈ Ioo 0 π, f ϑ < g ϑ) :
    ∫ ϑ in (0 : ℝ)..π, f ϑ < ∫ ϑ in (0 : ℝ)..π, g ϑ := by
  have hsub : 0 < ∫ ϑ in (0 : ℝ)..π, (g ϑ - f ϑ) := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' _ (hg.sub hf)]
    · refine ⟨pi_pos, ?_⟩
      have hsub_set : Ioo 0 π ⊆ Function.support (fun ϑ ↦ g ϑ - f ϑ) ∩ Ioc 0 π := fun ϑ hϑ ↦
        ⟨sub_ne_zero.mpr (hlt ϑ hϑ).ne', hϑ.1, hϑ.2.le⟩
      exact lt_of_lt_of_le (by simp [Real.volume_Ioo, pi_pos]) (measure_mono hsub_set)
    · change ∀ᵐ ϑ ∂volume.restrict (uIoc 0 π), 0 ≤ g ϑ - f ϑ
      rw [ae_restrict_iff' measurableSet_uIoc]
      have hae : ∀ᵐ ϑ : ℝ, ϑ ≠ π := ae_iff.mpr (by simp)
      filter_upwards [hae] with ϑ hϑ_ne hϑ_mem
      rw [uIoc_of_le pi_pos.le] at hϑ_mem
      exact sub_nonneg.mpr (hlt ϑ ⟨hϑ_mem.1, lt_of_le_of_ne hϑ_mem.2 hϑ_ne⟩).le
  rwa [intervalIntegral.integral_sub hg hf, sub_pos] at hsub

/-- Strict positivity `0 < besselJ n (n * ρ)` for `1 ≤ n` and `ρ ∈ (0, 1]`. -/
theorem besselJ_mul_pos {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    0 < besselJ (n : ℝ) ((n : ℝ) * ρ) := by
  rw [besselJ_eq_watson_integral hn hρ]
  refine mul_pos (inv_pos.mpr pi_pos) ?_
  simpa using intervalIntegral_lt_of_lt_on_Ioo intervalIntegrable_const
    (intervalIntegrable_exp_neg_mul_watsonExponent n hρ) fun _ _ ↦ Real.exp_pos _

/-- Strict monotonicity of `ρ ↦ besselJ n (n * ρ)` on `(0, 1]` for `1 ≤ n`. -/
theorem strictMonoOn_besselJ_mul {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun ρ ↦ besselJ (n : ℝ) ((n : ℝ) * ρ)) (Ioc 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  dsimp only
  rw [besselJ_eq_watson_integral hn hρ₁, besselJ_eq_watson_integral hn hρ₂]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr pi_pos)
  refine intervalIntegral_lt_of_lt_on_Ioo
    (intervalIntegrable_exp_neg_mul_watsonExponent n hρ₁)
    (intervalIntegrable_exp_neg_mul_watsonExponent n hρ₂) fun ϑ hϑ ↦ ?_
  have hw := strictAntiOn_watsonExponent_snd hϑ hρ₁ hρ₂ hlt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- Strict upper comparison `besselJ n (n * ρ) < besselJ n n` for `1 ≤ n` and `ρ ∈ (0, 1)`. -/
theorem besselJ_mul_lt_besselJ_self {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    besselJ (n : ℝ) ((n : ℝ) * ρ) < besselJ (n : ℝ) (n : ℝ) := by
  simpa using strictMonoOn_besselJ_mul hn ⟨hρ.1, hρ.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hρ.2

/-- Strict antitonicity of `k ↦ besselJ (k + 1) ((k + 1) * ρ)` on `ℕ` for `ρ ∈ (0, 1]`. -/
theorem strictAnti_besselJ_nat_mul {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    StrictAnti (fun k : ℕ ↦ besselJ ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) * ρ)) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [besselJ_eq_watson_integral (by omega : 1 ≤ k + 2) hρ,
    besselJ_eq_watson_integral (by omega : 1 ≤ k + 1) hρ]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr pi_pos)
  refine intervalIntegral_lt_of_lt_on_Ioo
    (intervalIntegrable_exp_neg_mul_watsonExponent (k + 2) hρ)
    (intervalIntegrable_exp_neg_mul_watsonExponent (k + 1) hρ) fun ϑ hϑ ↦ ?_
  have hw := watsonExponent_pos hϑ hρ
  push_cast
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Order comparison `besselJ n (n * ρ) ≤ besselJ 1 ρ` for `1 ≤ n` and `ρ ∈ (0, 1]`. -/
theorem besselJ_mul_le_besselJ_one {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    besselJ (n : ℝ) ((n : ℝ) * ρ) ≤ besselJ 1 ρ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := (strictAnti_besselJ_nat_mul hρ).antitone (Nat.zero_le k)
  simpa using h

/-- Uniform Kapteyn peak bound `besselJ n (n * ρ) ≤ besselJ 1 1` for `1 ≤ n`, `ρ ∈ (0, 1]`. -/
theorem besselJ_mul_le_besselJ_one_one {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    besselJ (n : ℝ) ((n : ℝ) * ρ) ≤ besselJ 1 1 :=
  (besselJ_mul_le_besselJ_one hn hρ).trans
    (by simpa using ((strictMonoOn_besselJ_mul (n := 1) le_rfl).monotoneOn
      hρ ⟨zero_lt_one, le_rfl⟩ hρ.2))

/-- Strict alternating-series bound `besselJ 1 1 < 1 / 2`. -/
theorem besselJ_one_one_lt_half : besselJ 1 1 < 1 / 2 := by
  let c : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (2 * j + 1) / ((j.factorial : ℝ) * (j + 1).factorial)
  have hc_anti (j : ℕ) : c (j + 1) ≤ c j := by
    dsimp only [c]
    have hnum : (1 / 2 : ℝ) ^ (2 * (j + 1) + 1) ≤ (1 / 2 : ℝ) ^ (2 * j + 1) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * j + 1)]
    have hden : (j.factorial : ℝ) * (j + 1).factorial ≤
        ((j + 1).factorial : ℝ) * (j + 1 + 1).factorial :=
      mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ j)))
        (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ (j + 1)))) (by positivity) (by positivity)
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hS : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * c j) (besselJ 1 1) := by
    convert hasSum_besselJ_natCast 1 1 using 1
    · ext j; simp [c]; ring
    · simp
  let s : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * c j
  have hodd_anti : Antitone (fun m : ℕ ↦ s (2 * m + 1)) := antitone_nat_of_succ_le fun m ↦ by
    dsimp only [s]
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Odd.neg_one_pow ⟨m, rfl⟩, Even.neg_one_pow ⟨m + 1, by ring⟩]
    linarith [hc_anti (2 * m + 1)]
  have hodd_lim := hS.tendsto_sum_nat.comp (tendsto_atTop_mono
    (fun m ↦ (Nat.le_mul_of_pos_left m two_pos).trans (Nat.le_succ _)) tendsto_id)
  have hle3 : besselJ 1 1 ≤ s 3 :=
    le_of_tendsto hodd_lim (eventually_atTop.mpr ⟨1, fun m hm ↦ hodd_anti hm⟩)
  have hs3 : s 3 = 169 / 384 := by
    dsimp [s, c]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact (hle3.trans_eq hs3).trans_lt (by norm_num)

/-- Uniform strict bound `besselJ n (n * ρ) < 1 / 2` for `1 ≤ n` and `ρ ∈ (0, 1]`. -/
theorem besselJ_mul_lt_half {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    besselJ (n : ℝ) ((n : ℝ) * ρ) < 1 / 2 :=
  (besselJ_mul_le_besselJ_one_one hn hρ).trans_lt besselJ_one_one_lt_half

/-- Strict Kapteyn exponential bound
`besselJ n (n * ρ) < exp (-n * watsonExponentZero ρ)` for `1 ≤ n` and `ρ ∈ (0, 1]`. -/
theorem besselJ_mul_lt_kapteyn {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    besselJ (n : ℝ) ((n : ℝ) * ρ) < Real.exp (-(n : ℝ) * watsonExponentZero ρ) := by
  rw [besselJ_eq_watson_integral hn hρ]
  have hconst : Real.exp (-(n : ℝ) * watsonExponentZero ρ) =
      π⁻¹ * ∫ _ in (0 : ℝ)..π, Real.exp (-(n : ℝ) * watsonExponentZero ρ) := by
    simp [pi_ne_zero]
  rw [hconst]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr pi_pos)
  refine intervalIntegral_lt_of_lt_on_Ioo
    (intervalIntegrable_exp_neg_mul_watsonExponent n hρ) intervalIntegrable_const
    fun ϑ hϑ ↦ ?_
  have hw := watsonExponentZero_lt_watsonExponent hϑ hρ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- **Kapteyn's exponential upper bound**:
`besselJ n (n * ρ) ≤ exp (-n * watsonExponentZero ρ)` for `1 ≤ n` and `ρ ∈ (0, 1]`. -/
theorem besselJ_mul_le_kapteyn {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    besselJ (n : ℝ) ((n : ℝ) * ρ) ≤ Real.exp (-(n : ℝ) * watsonExponentZero ρ) :=
  (besselJ_mul_lt_kapteyn hn hρ).le

/-- **Kapteyn's inequality for integer-order Bessel functions**:
for `n : ℤ` (`n ≠ 0`) and `|x| ≤ |n|`,
`|besselJ n x| ≤ exp (-|n| * watsonExponentZero (|x| / |n|))`. -/
theorem abs_besselJ_int_le_kapteyn {n : ℤ} {x : ℝ} (hn : n ≠ 0) (hx : |x| ≤ |(n : ℝ)|) :
    |besselJ (n : ℝ) x| ≤ Real.exp (-(|(n : ℝ)|) * watsonExponentZero (|x| / |(n : ℝ)|)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hn, (Real.exp_pos _).le]
  · set m : ℕ := n.natAbs
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
    have hm_cast : (m : ℝ) = |(n : ℝ)| := by simp [m]
    have habs_eq : |besselJ (n : ℝ) x| = |besselJ (m : ℝ) (|x|)| := by
      have h1 : |besselJ (n : ℝ) x| = |besselJ (m : ℝ) x| := by
        obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
        · simp [m]
        · simp only [m, Int.natAbs_neg, Int.natAbs_natCast]
          rw [show ((-(k : ℤ) : ℤ) : ℝ) = ((-k : ℤ) : ℝ) by rfl, besselJ_neg_int, abs_mul,
            abs_zpow, abs_neg, abs_one, one_zpow, one_mul, Int.cast_natCast]
      have h2 : |besselJ (m : ℝ) x| = |besselJ (m : ℝ) (|x|)| := by
        rcases le_total 0 x with hx0' | hx0'
        · rw [abs_of_nonneg hx0']
        · rw [abs_of_nonpos hx0', besselJ_natCast_neg, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul]
      exact h1.trans h2
    set ρ : ℝ := |x| / |(n : ℝ)|
    have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hρ : ρ ∈ Ioc 0 1 := ⟨div_pos (abs_pos.mpr hx0) hn_pos, (div_le_one hn_pos).mpr hx⟩
    have hmul : (m : ℝ) * ρ = |x| := by
      dsimp [ρ]; rw [hm_cast, mul_div_cancel₀ _ hn_pos.ne']
    have hpos := besselJ_mul_pos hm1 hρ
    rw [hmul] at hpos
    rw [habs_eq, abs_of_pos hpos, ← hm_cast, ← hmul]
    exact besselJ_mul_le_kapteyn hm1 hρ

/-- **Kapteyn's algebraic-exponential inequality** for `n ≠ 0` and `|x| ≤ |n|`:
`|besselJ n x| ≤ ((|x| / |n|) * exp √(1 - (|x| / |n|)^2) / (1 + √(1 - (|x| / |n|)^2))) ^ |n|`. -/
theorem abs_besselJ_int_le_kapteyn_pow {n : ℤ} {x : ℝ} (hn : n ≠ 0) (hx : |x| ≤ |(n : ℝ)|) :
    |besselJ (n : ℝ) x| ≤
      ((|x| / |(n : ℝ)|) * Real.exp √(1 - (|x| / |(n : ℝ)|) ^ 2) /
        (1 + √(1 - (|x| / |(n : ℝ)|) ^ 2))) ^ n.natAbs := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have hm0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    have hb : besselJ (n : ℝ) 0 = 0 := by simp [hn]
    simp [hb, zero_pow hm0]
  · have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hρ : |x| / |(n : ℝ)| ∈ Ioc 0 1 :=
      ⟨div_pos (abs_pos.mpr hx0) hn_pos, (div_le_one hn_pos).mpr hx⟩
    have hle := abs_besselJ_int_le_kapteyn hn hx
    have hcast : (n.natAbs : ℝ) = |(n : ℝ)| := by simp
    nth_rw 1 [← hcast] at hle
    rw [exp_neg_nat_mul_watsonExponentZero n.natAbs hρ] at hle
    exact hle

/-- Order decay `|besselJ n x| → 0` as `n → ∞` along `ℕ` for every `x : ℝ`. -/
theorem tendsto_besselJ_int_order (x : ℝ) :
    Tendsto (fun n : ℕ ↦ |besselJ (n : ℝ) x|) atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, 1 ≤ n → |besselJ (n : ℝ) x| ≤ (|x| / 2) ^ n / n.factorial := by
    intro n hn
    rcases eq_or_ne x 0 with rfl | hx0
    · have hb : |besselJ (n : ℝ) 0| = 0 := by
        simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
      rw [hb]
      positivity
    · have habs_eq : |besselJ (n : ℝ) x| = |besselJ (n : ℝ) (|x|)| := by
        rcases le_total 0 x with hx0' | hx0'
        · rw [abs_of_nonneg hx0']
        · rw [abs_of_nonpos hx0', besselJ_natCast_neg, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul]
      have hgam := abs_besselJ_le_div_Gamma (ν := (n : ℝ)) (x := |x|)
        (by linarith [n.cast_nonneg (α := ℝ)]) (abs_pos.mpr hx0)
      rw [← habs_eq, rpow_natCast, show (n : ℝ) + 1 = ((n : ℝ) + 1) by rfl,
        Gamma_nat_eq_factorial] at hgam
      exact hgam
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (FloorSemiring.tendsto_pow_div_factorial_atTop (|x| / 2))
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn

/-- Uniform integer-order threshold: for any `x : ℝ` and `ε > 0`, there exists `N : ℕ` with
`|x| < N` such that `|besselJ n x| < ε` for all `n : ℤ` with `N ≤ |n|`. -/
theorem exists_nat_abs_besselJ_int_lt (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, |x| < N ∧ ∀ n : ℤ, (N : ℤ) ≤ |n| → |besselJ (n : ℝ) x| < ε := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt |x|
  have htend := (Metric.tendsto_atTop.mp (tendsto_besselJ_int_order x)) ε hε
  obtain ⟨N₂, hN₂⟩ := htend
  refine ⟨max N₁ N₂, hN₁.trans_le (Nat.cast_le.mpr (le_max_left N₁ N₂)), fun n hn ↦ ?_⟩
  have hm_ge : N₂ ≤ n.natAbs := by
    have h1 : (n.natAbs : ℤ) = |n| := by simp
    omega
  have habs_n : |besselJ (n : ℝ) x| = |besselJ (n.natAbs : ℝ) x| := by
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp
    · simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [show ((-(k : ℤ) : ℤ) : ℝ) = ((-k : ℤ) : ℝ) by rfl, besselJ_neg_int, abs_mul, abs_zpow,
        abs_neg, abs_one, one_zpow, one_mul, Int.cast_natCast]
  rw [habs_n]
  simpa [Real.dist_eq, abs_abs] using hN₂ n.natAbs hm_ge

/-- Order decay along `cofinite` on `ℤ`: `besselJ n x → 0` as `|n| → ∞`. -/
theorem tendsto_besselJ_int_cofinite (x : ℝ) :
    Tendsto (fun n : ℤ ↦ besselJ (n : ℝ) x) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_cofinite]
  obtain ⟨N, _, hN⟩ := exists_nat_abs_besselJ_int_lt x hε
  have hsub : {n : ℤ | ¬dist (besselJ (n : ℝ) x) 0 < ε} ⊆ Set.Ioo (-(N : ℤ)) (N : ℤ) := by
    intro n hn
    simp only [Set.mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero] at hn
    by_contra hnot
    have hge : (N : ℤ) ≤ |n| := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; omega
      · exact h2.trans (le_abs_self n)
    exact not_lt_of_ge hn (hN n hge)
  exact (Set.finite_Ioo (-(N : ℤ)) (N : ℤ)).subset hsub

end Real

end
