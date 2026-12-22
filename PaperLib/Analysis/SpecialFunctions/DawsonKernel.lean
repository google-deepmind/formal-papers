module

public import PaperLib.Analysis.SpecialFunctions.ComplexErfi
public import TauCeti.Analysis.SpecialFunctions.Dawson

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Complex Dawson Integral and Scaled Real Dawson Kernel

This module bridges the complex Dawson integral `Complex.dawson` (defined via `TauCeti.dawson`,
`exp (-(z ^ 2)) * ∫ t in 0..1, z * exp ((t * z) ^ 2)`) to `Complex.erfi` via
`Complex.dawson z = exp (-(z ^ 2)) * (√π / 2) * Complex.erfi z`, and develops the regular scaled
real Dawson kernel `Real.dawsonKernel z = ∫ u in 0..1, exp (-z * (1 - u ^ 2))`.

On `ℂ`, `Complex.dawson` is an entire odd function satisfying the linear ODE
`F'(z) = 1 - 2 * z * F(z)` with `F(0) = 0`, the segment integral representation
`F(z) = exp (-(z ^ 2)) * ∫ t in 0..1, z * exp ((t * z) ^ 2)`, and real-axis agreement with
`exp (-(x ^ 2)) * ∫ t in 0..x, exp (t ^ 2)`. On `ℝ`, `Real.dawsonKernel` removes the simple zero at
the origin of the Dawson integral via
`Real.dawsonKernel (x ^ 2) = (exp (-(x ^ 2)) * ∫ t in 0..x, exp (t ^ 2)) / x` for `x ≠ 0`, and is a
strictly positive, strictly decreasing `C^∞` function on `ℝ` equal to `1` at `0` and tending to `0`
as `z → +∞`.

## Main declarations

* `Complex.dawson`, `Complex.dawson_def`, `Complex.dawson_eq_integral_segment`,
  `Complex.dawson_zero`, `Complex.dawson_neg`, `Complex.dawson_ofReal_eq_exp_mul_integral`:
  complex Dawson integral, `erfi` formula, segment representation, origin value, oddness, and
  real-axis integral formula.
* `Complex.hasDerivAt_dawson`, `Complex.deriv_dawson`, `Complex.differentiable_dawson`,
  `Complex.analyticAt_dawson`, `Complex.analyticOnNhd_dawson`, `Complex.continuous_dawson`:
  differential equation `F'(z) = 1 - 2 * z * F(z)` and entireness on `ℂ`.
* `Real.dawsonKernel`, `Real.dawsonKernel_def`, `Real.dawsonKernel_zero`, `Real.dawsonKernel_pos`,
  `Real.dawsonKernel_sq_eq_exp_mul_integral_div`, `Real.dawsonKernel_eq_exp_mul_integral_sqrt`,
  `Real.continuous_dawsonKernel`, `Real.hasDerivAt_dawsonKernel`, `Real.contDiff_dawsonKernel`,
  `Real.dawsonKernel_strictAnti`, `Real.tendsto_dawsonKernel_atTop`,
  `Real.dawsonKernel_one_pos`, `Real.dawsonKernel_one_lt_one`:
  regular scaled Dawson kernel, relation to the classical Dawson integral, smoothness, derivative,
  strict antitonicity, limit at `+∞`, and quantitative unit witnesses.

## References

* André M. Sonnet, Epifanio G. Virga, *Model for Photoresponsive Nematic Elastomers*,
  arXiv:2208.13914 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Complex

/-! ### Complex Dawson integral -/

/-- The complex Dawson integral, defined via `TauCeti.dawson`. -/
@[expose]
def dawson (z : ℂ) : ℂ :=
  TauCeti.dawson z

/-- Segment integral representation of `Complex.dawson`:
`dawson z = exp (-(z ^ 2)) * ∫ t in 0..1, z * exp ((t * z) ^ 2)`. -/
theorem dawson_eq_integral_segment (z : ℂ) :
    dawson z =
      Complex.exp (-(z ^ 2)) * ∫ t in (0 : ℝ)..1, z * Complex.exp (((t : ℂ) * z) ^ 2) :=
  TauCeti.dawson_def z

private theorem sqrt_pi_div_two_mul_two_div_sqrt_pi_complex :
    ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * (2 / Real.sqrt Real.pi : ℂ) = 1 := by
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  push_cast
  field_simp [hpi]

/-- Defining formula for `Complex.dawson` in terms of `Complex.erfi`. -/
theorem dawson_def (z : ℂ) :
    dawson z =
      Complex.exp (-(z ^ 2)) * ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.erfi z := by
  rw [dawson_eq_integral_segment z, erfi_eq_integral_segment z, mul_assoc,
    ← mul_assoc ((Real.sqrt Real.pi / 2 : ℝ) : ℂ),
    sqrt_pi_div_two_mul_two_div_sqrt_pi_complex, one_mul]

/-- `Complex.dawson` vanishes at the origin. -/
@[simp, grind =]
theorem dawson_zero : dawson 0 = 0 :=
  TauCeti.dawson_zero

/-- `Complex.dawson` is odd on `ℂ`. -/
@[simp, grind =]
theorem dawson_neg (z : ℂ) : dawson (-z) = -dawson z :=
  TauCeti.dawson_neg z

/-- Complex derivative of `Complex.dawson`: `(d/dz) dawson z = 1 - 2 * z * dawson z`. -/
theorem hasDerivAt_dawson (z : ℂ) : HasDerivAt dawson (1 - 2 * z * dawson z) z :=
  TauCeti.hasDerivAt_dawson z

/-- `deriv` form of the complex derivative of `Complex.dawson`. -/
@[simp]
theorem deriv_dawson : deriv dawson = fun z : ℂ ↦ 1 - 2 * z * dawson z :=
  funext TauCeti.deriv_dawson

/-- `Complex.dawson` is complex differentiable on all of `ℂ`. -/
theorem differentiable_dawson : Differentiable ℂ dawson :=
  TauCeti.differentiable_dawson

/-- `Complex.dawson` is entire (`AnalyticOnNhd ℂ dawson Set.univ`). -/
theorem analyticOnNhd_dawson : AnalyticOnNhd ℂ dawson Set.univ :=
  differentiable_dawson.differentiableOn.analyticOnNhd isOpen_univ

/-- `Complex.dawson` is complex analytic at every point `z : ℂ`. -/
theorem analyticAt_dawson (z : ℂ) : AnalyticAt ℂ dawson z :=
  analyticOnNhd_dawson z (Set.mem_univ z)

/-- `Complex.dawson` is continuous on all of `ℂ`. -/
@[fun_prop]
theorem continuous_dawson : Continuous dawson :=
  differentiable_dawson.continuous

/-- On the real axis, `Complex.dawson` agrees with the classical real Dawson integral
`exp (-(x ^ 2)) * ∫ t in 0..x, exp (t ^ 2)`. -/
theorem dawson_ofReal_eq_exp_mul_integral (x : ℝ) :
    dawson (x : ℂ) = ((Real.exp (-(x ^ 2)) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) : ℝ) : ℂ) := by
  have hint : (∫ t in (0 : ℝ)..1, (x : ℂ) * Complex.exp (((t : ℂ) * x) ^ 2)) =
      ((∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) : ℝ) : ℂ) := by
    have hpt : ∀ t : ℝ, (x : ℂ) * Complex.exp (((t : ℂ) * x) ^ 2) =
        ((x * Real.exp ((t * x) ^ 2) : ℝ) : ℂ) := fun t ↦ by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul]
    simp_rw [hpt, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    congr 1
    simpa only [smul_eq_mul, zero_mul, one_mul] using
      intervalIntegral.smul_integral_comp_mul_right (fun t : ℝ ↦ Real.exp (t ^ 2)) x
        (a := (0 : ℝ)) (b := 1)
  rw [dawson_eq_integral_segment (x : ℂ), hint]
  push_cast
  rfl

end Complex

namespace Real

/-! ### Regular scaled Dawson kernel -/

/-- The regular scaled Dawson kernel,
`dawsonKernel z = ∫ u in 0..1, exp (-z * (1 - u ^ 2))`. -/
def dawsonKernel (z : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.exp (-z * (1 - u ^ 2))

/-- Defining integral formula for `Real.dawsonKernel`. -/
theorem dawsonKernel_def (z : ℝ) :
    dawsonKernel z = ∫ u in (0 : ℝ)..1, Real.exp (-z * (1 - u ^ 2)) := by
  rw [dawsonKernel]

/-- At `z = 0`, `Real.dawsonKernel` equals `1`. -/
@[simp, grind =]
theorem dawsonKernel_zero : dawsonKernel 0 = 1 := by
  simp [dawsonKernel_def]

/-- `Real.dawsonKernel` is strictly positive everywhere on `ℝ`. -/
theorem dawsonKernel_pos (z : ℝ) : 0 < dawsonKernel z := by
  rw [dawsonKernel_def]
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one continuousOn_const
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-z * (1 - u ^ 2))).continuousOn
    (fun u _ ↦ (Real.exp_pos _).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩
  simpa using hlt

/-- For `x ≠ 0`, `Real.dawsonKernel (x ^ 2)` equals the Dawson integral divided by `x`. -/
theorem dawsonKernel_sq_eq_exp_mul_integral_div {x : ℝ} (hx : x ≠ 0) :
    dawsonKernel (x ^ 2) =
      (Real.exp (-(x ^ 2)) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)) / x := by
  have hcomp := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ ↦ Real.exp (t ^ 2)) hx
  simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
  symm
  calc
    (Real.exp (-(x ^ 2)) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)) / x
        = Real.exp (-(x ^ 2)) * (x⁻¹ * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)) := by ring
    _ = Real.exp (-(x ^ 2)) * ∫ u in (0 : ℝ)..1, Real.exp ((u * x) ^ 2) := by
          rw [← hcomp]
    _ = ∫ u in (0 : ℝ)..1, Real.exp (-(x ^ 2)) * Real.exp ((u * x) ^ 2) := by
          rw [← intervalIntegral.integral_const_mul]
    _ = ∫ u in (0 : ℝ)..1, Real.exp (-(x ^ 2) * (1 - u ^ 2)) := by
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [← Real.exp_add]
          congr 1
          ring
    _ = dawsonKernel (x ^ 2) := (dawsonKernel_def (x ^ 2)).symm

/-- For `z > 0`, `Real.dawsonKernel z` equals `(exp (-z) * ∫ t in 0..√z, exp (t ^ 2)) / √z`. -/
theorem dawsonKernel_eq_exp_mul_integral_sqrt {z : ℝ} (hz : 0 < z) :
    dawsonKernel z =
      (Real.exp (-z) * ∫ t in (0 : ℝ)..Real.sqrt z, Real.exp (t ^ 2)) / Real.sqrt z := by
  have hsq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
  have hne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have h := dawsonKernel_sq_eq_exp_mul_integral_div hne
  rwa [hsq] at h

/-- `Real.dawsonKernel` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_dawsonKernel : ContDiff ℝ ∞ dawsonKernel := by
  rw [funext dawsonKernel_def]
  have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (-p.1 * (1 - p.2 ^ 2))) :=
    (contDiff_fst.neg.mul (contDiff_const.sub (contDiff_snd.pow 2))).exp
  exact hcd.parametric_intervalIntegral

/-- `Real.dawsonKernel` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_dawsonKernel : Continuous dawsonKernel :=
  contDiff_dawsonKernel.continuous

/-- Derivative of `Real.dawsonKernel`:
`(d/dz) dawsonKernel z = -∫ u in 0..1, (1 - u ^ 2) * exp (-z * (1 - u ^ 2))`. -/
theorem hasDerivAt_dawsonKernel (z : ℝ) :
    HasDerivAt dawsonKernel
      (-∫ u in (0 : ℝ)..1, (1 - u ^ 2) * Real.exp (-z * (1 - u ^ 2))) z := by
  rw [funext dawsonKernel_def]
  let F : ℝ → ℝ → ℝ := fun w u ↦ Real.exp (-w * (1 - u ^ 2))
  let F' : ℝ → ℝ → ℝ := fun w u ↦ -(1 - u ^ 2) * Real.exp (-w * (1 - u ^ 2))
  let s : Set ℝ := Set.Icc (z - 1) (z + 1)
  let B : ℝ := Real.exp (max (-(z - 1)) 0)
  have hs : s ∈ nhds z := Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ w in nhds z, AEStronglyMeasurable (F w) (volume.restrict (Ι 0 1)) :=
    Filter.Eventually.of_forall fun w ↦
      (by fun_prop : Continuous (F w)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z) volume 0 1 :=
    (by fun_prop : Continuous (F z)).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ι 0 1)) :=
    (by fun_prop : Continuous (F' z)).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → ∀ w ∈ s, ‖F' w u‖ ≤ B := by
    refine Filter.Eventually.of_forall fun u hu w hw ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u ≤ 1 := hu.2
    have h1u_nonneg : 0 ≤ 1 - u ^ 2 := by nlinarith
    have h1u_le : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    have hw_lower : z - 1 ≤ w := hw.1
    have hexp_le : -w * (1 - u ^ 2) ≤ max (-(z - 1)) 0 := by
      have hnw : -w ≤ max (-(z - 1)) 0 := le_trans (neg_le_neg hw_lower) (le_max_left _ _)
      have hmax0 : 0 ≤ max (-(z - 1)) 0 := le_max_right _ _
      calc
        -w * (1 - u ^ 2) ≤ max (-(z - 1)) 0 * (1 - u ^ 2) :=
          mul_le_mul_of_nonneg_right hnw h1u_nonneg
        _ ≤ max (-(z - 1)) 0 * 1 := mul_le_mul_of_nonneg_left h1u_le hmax0
        _ = max (-(z - 1)) 0 := mul_one _
    have hnorm : ‖F' w u‖ = (1 - u ^ 2) * Real.exp (-w * (1 - u ^ 2)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg h1u_nonneg,
        abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    calc
      (1 - u ^ 2) * Real.exp (-w * (1 - u ^ 2))
          ≤ 1 * Real.exp (-w * (1 - u ^ 2)) :=
            mul_le_mul_of_nonneg_right h1u_le (Real.exp_pos _).le
      _ = Real.exp (-w * (1 - u ^ 2)) := one_mul _
      _ ≤ B := Real.exp_le_exp.mpr hexp_le
  have h_diff :
      ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → ∀ w ∈ s, HasDerivAt (fun y ↦ F y u) (F' w u) w := by
    refine Filter.Eventually.of_forall fun u _ w _ ↦ ?_
    have hd := ((hasDerivAt_id w).neg.mul_const (1 - u ^ 2)).exp
    exact hd.congr_deriv (by simp [F']; ring)
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  refine hmain.congr_deriv ?_
  simp_rw [F', neg_mul, intervalIntegral.integral_neg]

/-- `Real.dawsonKernel` is strictly decreasing on `ℝ`. -/
theorem dawsonKernel_strictAnti : StrictAnti dawsonKernel := by
  intro a b hab
  rw [dawsonKernel_def, dawsonKernel_def]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-b * (1 - u ^ 2))).continuousOn
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-a * (1 - u ^ 2))).continuousOn
    (fun u hu ↦ ?_) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  · have h1u : 0 ≤ 1 - u ^ 2 := by
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2
      nlinarith
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab.le) h1u)
  · simp [Real.exp_lt_exp, hab]

/-- `Real.dawsonKernel z → 0` as `z → +∞`. -/
theorem tendsto_dawsonKernel_atTop : Tendsto dawsonKernel atTop (nhds 0) := by
  have heq :
      dawsonKernel = fun z : ℝ ↦ ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-z * (1 - u ^ 2)) := by
    ext z
    rw [dawsonKernel_def, intervalIntegral.integral_of_le zero_le_one]
  rw [heq]
  rw [show (nhds (0 : ℝ)) = nhds (∫ _u in Set.Ioc (0 : ℝ) 1, (0 : ℝ)) by simp]
  refine MeasureTheory.tendsto_integral_filter_of_norm_le_const (l := (atTop : Filter ℝ))
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (F := fun z u : ℝ ↦ Real.exp (-z * (1 - u ^ 2))) (f := fun _ : ℝ ↦ (0 : ℝ)) ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun z ↦
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-z * (1 - u ^ 2))).aestronglyMeasurable
  · refine ⟨1, eventually_ge_atTop (0 : ℝ) |>.mono fun z hz ↦ ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    have h1u : 0 ≤ 1 - u ^ 2 := by
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2
      nlinarith
    have hnonpos : -z * (1 - u ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) h1u
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr hnonpos
  · have hne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp
    have hmem : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), u ∈ Set.Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    have hne1_res : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), u ≠ (1 : ℝ) :=
      ae_restrict_of_ae hne1
    filter_upwards [hmem, hne1_res] with u hu hne
    have hlt1 : u < 1 := lt_of_le_of_ne hu.2 hne
    have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hlt1]
    have hbot : Tendsto (fun z : ℝ ↦ -z * (1 - u ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_mul_const hpos
    exact Real.tendsto_exp_atBot.comp hbot

/-! ### Quantitative non-vacuity witnesses -/

/-- Unit positivity witness: `0 < Real.dawsonKernel 1`. -/
theorem dawsonKernel_one_pos : 0 < dawsonKernel 1 :=
  dawsonKernel_pos 1

/-- Unit upper bound witness: `Real.dawsonKernel 1 < 1`. -/
theorem dawsonKernel_one_lt_one : dawsonKernel 1 < 1 := by
  calc
    dawsonKernel 1 < dawsonKernel 0 := dawsonKernel_strictAnti zero_lt_one
    _ = 1 := dawsonKernel_zero

end Real

end
