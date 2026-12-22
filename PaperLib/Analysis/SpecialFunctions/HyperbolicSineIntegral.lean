module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Analysis.Calculus.HigherDerivPositivity
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real Cardinal Hyperbolic Sine and Hyperbolic Sine Integral

This module develops the real cardinal hyperbolic sine function
$\mathrm{sinhc}(x) = (\sinh x) / x$ (extended by $\mathrm{sinhc}(0) = 1$) and the real
hyperbolic sine integral $\mathrm{Shi}(x) = \int_0^x \mathrm{sinhc}(t)\,dt$.

## Main declarations

* `Real.sinhc`, `Real.sinhc_def`, `Real.sinhc_zero`, `Real.sinhc_of_ne_zero`, `Real.sinhc_neg`,
  `Real.even_sinhc`, `Real.sinhc_pos`, `Real.one_le_sinhc`, `Real.one_lt_sinhc_of_ne_zero`,
  `Real.continuous_sinhc`, `Real.hasDerivAt_sinhc_of_ne_zero`, `Real.hasDerivAt_sinhc_zero`,
  `Real.differentiable_sinhc`, `Real.contDiff_sinhc`, `Real.hasSum_sinhc`: definition, evenness,
  lower bounds, $C^\infty$ smoothness, derivatives, and Maclaurin series of $\mathrm{sinhc}$.
* `Real.hyperbolicSineIntegral`, `Real.hyperbolicSineIntegral_def`,
  `Real.hyperbolicSineIntegral_zero`, `Real.hyperbolicSineIntegral_neg`,
  `Real.odd_hyperbolicSineIntegral`, `Real.hyperbolicSineIntegral_eq_integral_sinh_div`,
  `Real.hyperbolicSineIntegral_eq_integral_unit`,
  `Real.hyperbolicSineIntegral_eq_integral_unit_sinhc`, `Real.hasDerivAt_hyperbolicSineIntegral`,
  `Real.deriv_hyperbolicSineIntegral`, `Real.hasDerivAt_hyperbolicSineIntegral_of_ne_zero`,
  `Real.continuous_hyperbolicSineIntegral`, `Real.differentiable_hyperbolicSineIntegral`,
  `Real.contDiff_hyperbolicSineIntegral`, `Real.strictMono_hyperbolicSineIntegral`,
  `Real.hyperbolicSineIntegral_pos_of_pos`, `Real.hyperbolicSineIntegral_neg_of_neg`,
  `Real.hyperbolicSineIntegral_ne_zero_of_ne_zero`, `Real.hasSum_hyperbolicSineIntegral`:
  definition, odd parity, integral representations, $C^\infty$ smoothness, strict monotonicity,
  sign properties, and Maclaurin series of $\mathrm{Shi}$.
* `Real.iteratedDeriv_hyperbolicSineIntegral_odd`,
  `Real.iteratedDeriv_hyperbolicSineIntegral_succ_even`,
  `Real.iteratedDeriv_hyperbolicSineIntegral_two`,
  `Real.iteratedDeriv_hyperbolicSineIntegral_two_of_ne_zero`,
  `Real.iteratedDeriv_hyperbolicSineIntegral_pos_of_pos`,
  `Real.strictMonoOn_iteratedDeriv_hyperbolicSineIntegral`: closed-form unit-interval formulas,
  strict positivity on $(0, \infty)$, and strict monotonicity on $[0, \infty)$ for all
  positive-order derivatives $\mathrm{Shi}^{(k)}$ ($k \ge 1$).
* `Real.hyperbolicSineIntegral_one_bounds`, `Real.sinhc_one_gt_one`,
  `Real.hyperbolicSineIntegral_one_gt_one`: rational enclosure $1 + 1/18 < \mathrm{Shi}(1) <
  1 + 1/18 + 1/500$ and non-vacuity witnesses at $x = 1$.

## References

* Kwara Nantomah, *Some Analytical Properties of the Hyperbolic Sine Integral*, arXiv:2305.03379
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ContDiff Interval Nat NNReal

namespace Real

/-! ### Real cardinal hyperbolic sine `sinhc` -/

/-- The real cardinal hyperbolic sine function $\mathrm{sinhc}(x) = \sinh x / x$, extended
continuously by $\mathrm{sinhc}(0) = 1$. -/
@[pp_nodot]
noncomputable def sinhc (x : ℝ) : ℝ :=
  if x = 0 then 1 else sinh x / x

/-- Definitional expansion of `Real.sinhc`. -/
theorem sinhc_def (x : ℝ) : sinhc x = if x = 0 then 1 else sinh x / x :=
  rfl

/-- `Real.sinhc` takes the value `1` at `0`. -/
@[simp, grind =]
theorem sinhc_zero : sinhc 0 = 1 := by
  simp [sinhc_def]

/-- Away from `0`, `Real.sinhc x` equals `Real.sinh x / x`. -/
@[grind =]
theorem sinhc_of_ne_zero {x : ℝ} (hx : x ≠ 0) : sinhc x = sinh x / x := by
  simp [sinhc_def, hx]

/-- `Real.sinhc` is an even function: $\mathrm{sinhc}(-x) = \mathrm{sinhc}(x)$. -/
@[simp, grind =]
theorem sinhc_neg (x : ℝ) : sinhc (-x) = sinhc x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [sinhc_of_ne_zero hx, sinhc_of_ne_zero (neg_ne_zero.mpr hx)]

/-- Evenness predicate `Function.Even Real.sinhc`. -/
theorem even_sinhc : Function.Even sinhc :=
  fun x ↦ sinhc_neg x

private lemma sinhc_eq_dslope : sinhc = dslope sinh 0 := by
  ext x
  simp [dslope, Function.update_apply, sinhc_def, slope, div_eq_inv_mul]

/-- For every nonzero `x : ℝ`, `1 < Real.sinhc x`. -/
theorem one_lt_sinhc_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 1 < sinhc x := by
  suffices h : ∀ y : ℝ, 0 < y → 1 < sinhc y by
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · rw [← sinhc_neg]
      exact h (-x) (neg_pos.mpr hx')
    · exact h x hx'
  intro y hy
  rw [sinhc_of_ne_zero hy.ne', one_lt_div hy]
  exact self_lt_sinh_iff.mpr hy

/-- Globally on `ℝ`, `1 ≤ Real.sinhc x`. -/
theorem one_le_sinhc (x : ℝ) : 1 ≤ sinhc x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (one_lt_sinhc_of_ne_zero hx).le

/-- `Real.sinhc` is strictly positive everywhere on `ℝ`. -/
theorem sinhc_pos (x : ℝ) : 0 < sinhc x :=
  zero_lt_one.trans_le (one_le_sinhc x)

/-- `Real.sinhc` is smooth of every order `n : WithTop ℕ∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_sinhc {n : WithTop ℕ∞} : ContDiff ℝ n sinhc := by
  rw [sinhc_eq_dslope]
  exact contDiff_iff_contDiffAt.mpr fun x ↦
    (contDiff_sinh.contDiffAt.analyticAt.dslope 0).contDiffAt.of_le le_top

/-- `Real.sinhc` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_sinhc : Continuous sinhc :=
  (contDiff_sinhc (n := 0)).continuous

/-- `Real.sinhc` is differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_sinhc : Differentiable ℝ sinhc :=
  (contDiff_sinhc (n := 1)).differentiable one_ne_zero

/-- Away from `0`, `Real.sinhc` has derivative $(x \cosh x - \sinh x) / x^2$. -/
theorem hasDerivAt_sinhc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sinhc ((x * cosh x - sinh x) / x ^ 2) x := by
  have heq : sinhc =ᶠ[𝓝 x] fun t ↦ sinh t / t := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact sinhc_of_ne_zero ht
  have hd : HasDerivAt (fun t ↦ sinh t / t) ((x * cosh x - sinh x) / x ^ 2) x := by
    convert (hasDerivAt_sinh x).div (hasDerivAt_id' x) hx using 1
    ring
  exact hd.congr_of_eventuallyEq heq

private lemma sinh_sub_self_nonneg_and_le_cube {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ sinh t - t ∧ sinh t - t ≤ t ^ 3 := by
  have hsinh_le : ∀ s ∈ Icc (0 : ℝ) 1, sinh s ≤ 2 * s := by
    intro s hs
    have hmono : MonotoneOn (fun u : ℝ ↦ 2 * u - sinh u) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
      rw [interior_Icc] at hu
      have hd : HasDerivAt (fun v : ℝ ↦ 2 * v - sinh v) (2 * 1 - cosh u) u :=
        ((hasDerivAt_id u).const_mul 2).fun_sub (hasDerivAt_sinh u)
      rw [hd.deriv, sub_nonneg, cosh_eq]
      have hexp1 : exp u ≤ exp 1 := exp_le_exp.mpr hu.2.le
      have hexp2 : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith [hu.1])
      linarith [exp_one_lt_d9]
    have h0 := hmono (left_mem_Icc.mpr zero_le_one) hs hs.1
    simp only [mul_zero, sinh_zero, sub_self, sub_nonneg] at h0
    exact h0
  have hcosh_le : ∀ s ∈ Icc (0 : ℝ) 1, cosh s - 1 ≤ s ^ 2 := by
    intro s hs
    have hmono : MonotoneOn (fun u : ℝ ↦ u ^ 2 - (cosh u - 1)) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
      rw [interior_Icc] at hu
      have hd : HasDerivAt (fun v : ℝ ↦ v ^ 2 - (cosh v - 1)) (2 * u - sinh u) u := by
        convert (hasDerivAt_pow 2 u).fun_sub ((hasDerivAt_cosh u).sub_const 1) using 1
        ring
      rw [hd.deriv, sub_nonneg]
      exact hsinh_le u (Ioo_subset_Icc_self hu)
    have h0 := hmono (left_mem_Icc.mpr zero_le_one) hs hs.1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, cosh_zero, sub_self,
      sub_nonneg] at h0
    exact h0
  have hmono : MonotoneOn (fun u : ℝ ↦ u ^ 3 - (sinh u - u)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hd : HasDerivAt (fun v : ℝ ↦ v ^ 3 - (sinh v - v)) (3 * u ^ 2 - (cosh u - 1)) u :=
      ((hasDerivAt_pow 3 u).sub ((hasDerivAt_sinh u).sub (hasDerivAt_id u))).congr_deriv
        (by ring)
    rw [hd.deriv, sub_nonneg]
    have hc := hcosh_le u (Ioo_subset_Icc_self hu)
    nlinarith [sq_nonneg u]
  have h0 := hmono (left_mem_Icc.mpr zero_le_one) ⟨ht0, ht1⟩ ht0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sinh_zero, sub_self,
    sub_nonneg] at h0
  refine ⟨?_, h0⟩
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp
  · linarith [self_lt_sinh_iff.mpr hpos]

/-- At the origin, `Real.sinhc` has derivative `0`. -/
theorem hasDerivAt_sinhc_zero : HasDerivAt sinhc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hnorm0 : Tendsto (fun t : ℝ ↦ ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [norm_zero] using (continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hnorm0
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1)), self_mem_nhdsWithin] with t ht_mem ht0
  rw [mem_compl_iff, mem_singleton_iff] at ht0
  rw [zero_add, sinhc_zero, smul_eq_mul, inv_mul_eq_div, sinhc_of_ne_zero ht0, Real.norm_eq_abs]
  have hrew : (sinh t / t - 1) / t = (sinh t - t) / t ^ 2 := by
    field_simp
  rw [hrew, abs_div, abs_of_pos (sq_pos_of_ne_zero ht0), div_le_iff₀ (sq_pos_of_ne_zero ht0)]
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have hbounds :=
      sinh_sub_self_nonneg_and_le_cube (neg_nonneg.mpr hneg.le) (by linarith [ht_mem.1])
    have habs : |sinh t - t| = sinh (-t) - (-t) := by
      rw [sinh_neg, sub_neg_eq_add, show -sinh t + t = -(sinh t - t) by ring]
      have hle : sinh t - t ≤ 0 := by
        have h1 := hbounds.1
        rw [sinh_neg] at h1
        linarith
      exact abs_of_nonpos hle
    rw [habs, ← sq_abs]
    calc sinh (-t) - (-t) ≤ (-t) ^ 3 := hbounds.2
      _ = |t| ^ 3 := by rw [abs_of_neg hneg]
      _ = |t| * |t| ^ 2 := by ring
  · have hbounds := sinh_sub_self_nonneg_and_le_cube hpos.le ht_mem.2.le
    rw [abs_of_nonneg hbounds.1, ← sq_abs, Real.norm_eq_abs, abs_of_pos hpos]
    calc sinh t - t ≤ t ^ 3 := hbounds.2
      _ = t * t ^ 2 := by ring

/-- Everywhere-convergent Maclaurin power series for `Real.sinhc`:
$\mathrm{sinhc}(x) = \sum_{r=0}^\infty \frac{x^{2r}}{(2r+1)!}$. -/
theorem hasSum_sinhc (x : ℝ) :
    HasSum (fun r : ℕ ↦ x ^ (2 * r) / ((2 * r + 1).factorial : ℝ)) (sinhc x) := by
  by_cases hx : x = 0
  · subst hx
    rw [sinhc_zero]
    have h0 : ∀ r : ℕ, r ≠ 0 → (0 : ℝ) ^ (2 * r) / ((2 * r + 1).factorial : ℝ) = 0 :=
      fun r hr ↦ by rw [zero_pow (Nat.mul_ne_zero two_ne_zero hr), zero_div]
    convert hasSum_single (0 : ℕ) h0 using 1
    norm_num
  · rw [sinhc_of_ne_zero hx, div_eq_inv_mul]
    have hs := (hasSum_sinh x).mul_left x⁻¹
    refine hs.congr_fun fun r ↦ ?_
    rw [pow_succ, mul_comm (x ^ (2 * r)) x, mul_div_assoc, ← mul_assoc,
      inv_mul_cancel₀ hx, one_mul]

/-! ### Real hyperbolic sine integral `Shi` -/

/-- The real hyperbolic sine integral $\mathrm{Shi}(x) = \int_0^x \mathrm{sinhc}(t)\,dt$. -/
noncomputable def hyperbolicSineIntegral (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, sinhc t

/-- Definitional expansion of `Real.hyperbolicSineIntegral`. -/
theorem hyperbolicSineIntegral_def (x : ℝ) :
    hyperbolicSineIntegral x = ∫ t in (0 : ℝ)..x, sinhc t :=
  rfl

/-- `Real.hyperbolicSineIntegral` vanishes at `0`. -/
@[simp, grind =]
theorem hyperbolicSineIntegral_zero : hyperbolicSineIntegral 0 = 0 := by
  simp [hyperbolicSineIntegral_def]

/-- `Real.hyperbolicSineIntegral` is an odd function: $\mathrm{Shi}(-x) = -\mathrm{Shi}(x)$. -/
@[simp, grind =]
theorem hyperbolicSineIntegral_neg (x : ℝ) :
    hyperbolicSineIntegral (-x) = -hyperbolicSineIntegral x := by
  rw [hyperbolicSineIntegral_def, hyperbolicSineIntegral_def]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) sinhc
  simp only [sinhc_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm, h]

/-- Oddness predicate `Function.Odd Real.hyperbolicSineIntegral`. -/
theorem odd_hyperbolicSineIntegral : Function.Odd hyperbolicSineIntegral :=
  hyperbolicSineIntegral_neg

/-- Quotient integral representation of the real hyperbolic sine integral:
$\mathrm{Shi}(x) = \int_0^x \frac{\sinh t}{t}\,dt$. -/
theorem hyperbolicSineIntegral_eq_integral_sinh_div (x : ℝ) :
    hyperbolicSineIntegral x = ∫ t in (0 : ℝ)..x, sinh t / t := by
  rw [hyperbolicSineIntegral_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht _
  exact sinhc_of_ne_zero (by simpa using ht)

/-- Unit-interval representation of the real hyperbolic sine integral:
$\mathrm{Shi}(x) = \int_0^1 \frac{\sinh(x t)}{t}\,dt$. -/
theorem hyperbolicSineIntegral_eq_integral_unit (x : ℝ) :
    hyperbolicSineIntegral x = ∫ t in (0 : ℝ)..1, sinh (x * t) / t := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [hyperbolicSineIntegral_eq_integral_sinh_div]
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun v : ℝ ↦ sinh v / v) hx
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    have h' : ∫ v in (0 : ℝ)..x, sinh v / v =
        x * ∫ t in (0 : ℝ)..1, sinh (x * t) / (x * t) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    rw [h', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    by_cases ht : t = 0
    · subst ht; simp
    · field_simp [hx, ht]

/-- Smooth unit-interval representation of the real hyperbolic sine integral:
$\mathrm{Shi}(x) = \int_0^1 x\,\mathrm{sinhc}(x t)\,dt$. -/
theorem hyperbolicSineIntegral_eq_integral_unit_sinhc (x : ℝ) :
    hyperbolicSineIntegral x = ∫ t in (0 : ℝ)..1, x * sinhc (x * t) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [hyperbolicSineIntegral_def, intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) sinhc hx
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

/-- Derivative of `Real.hyperbolicSineIntegral` at every real point:
$\mathrm{Shi}'(x) = \mathrm{sinhc}(x)$. -/
theorem hasDerivAt_hyperbolicSineIntegral (x : ℝ) :
    HasDerivAt hyperbolicSineIntegral (sinhc x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_sinhc.intervalIntegrable 0 x)
    (continuous_sinhc.stronglyMeasurableAtFilter volume (𝓝 x)) continuous_sinhc.continuousAt

/-- Pointwise derivative `deriv Real.hyperbolicSineIntegral x = Real.sinhc x`. -/
theorem deriv_hyperbolicSineIntegral (x : ℝ) :
    deriv hyperbolicSineIntegral x = sinhc x :=
  (hasDerivAt_hyperbolicSineIntegral x).deriv

/-- Derivative of `Real.hyperbolicSineIntegral` away from `0`:
$\mathrm{Shi}'(x) = (\sinh x) / x$ for $x \ne 0$. -/
theorem hasDerivAt_hyperbolicSineIntegral_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt hyperbolicSineIntegral (sinh x / x) x := by
  simpa only [sinhc_of_ne_zero hx] using hasDerivAt_hyperbolicSineIntegral x

/-- `Real.hyperbolicSineIntegral` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_hyperbolicSineIntegral : Continuous hyperbolicSineIntegral :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hyperbolicSineIntegral x).continuousAt

/-- `Real.hyperbolicSineIntegral` is differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_hyperbolicSineIntegral : Differentiable ℝ hyperbolicSineIntegral :=
  fun x ↦ (hasDerivAt_hyperbolicSineIntegral x).differentiableAt

/-- `Real.hyperbolicSineIntegral` is strictly increasing on all of `ℝ`. -/
theorem strictMono_hyperbolicSineIntegral : StrictMono hyperbolicSineIntegral :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [deriv_hyperbolicSineIntegral]
    exact sinhc_pos x

/-- `Real.hyperbolicSineIntegral` is strictly positive on `(0, ∞)`. -/
theorem hyperbolicSineIntegral_pos_of_pos {x : ℝ} (hx : 0 < x) :
    0 < hyperbolicSineIntegral x := by
  simpa only [hyperbolicSineIntegral_zero] using strictMono_hyperbolicSineIntegral hx

/-- `Real.hyperbolicSineIntegral` is strictly negative on `(-∞, 0)`. -/
theorem hyperbolicSineIntegral_neg_of_neg {x : ℝ} (hx : x < 0) :
    hyperbolicSineIntegral x < 0 := by
  simpa only [hyperbolicSineIntegral_zero] using strictMono_hyperbolicSineIntegral hx

/-- `Real.hyperbolicSineIntegral` vanishes only at `0`. -/
theorem hyperbolicSineIntegral_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    hyperbolicSineIntegral x ≠ 0 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact (hyperbolicSineIntegral_neg_of_neg h).ne
  · exact (hyperbolicSineIntegral_pos_of_pos h).ne'

/-- Everywhere-convergent Maclaurin power series for `Real.hyperbolicSineIntegral`:
$\mathrm{Shi}(x) = \sum_{r=0}^\infty \frac{x^{2r+1}}{(2r+1)(2r+1)!}$. -/
theorem hasSum_hyperbolicSineIntegral (x : ℝ) :
    HasSum
      (fun r : ℕ ↦ x ^ (2 * r + 1) / (((2 * r + 1 : ℕ) : ℝ) * ((2 * r + 1).factorial : ℝ)))
      (hyperbolicSineIntegral x) := by
  let F : ℕ → ℝ → ℝ := fun r t ↦ t ^ (2 * r) / ((2 * r + 1).factorial : ℝ)
  let bound : ℕ → ℝ → ℝ := fun r _ ↦ |x| ^ (2 * r) / ((2 * r + 1).factorial : ℝ)
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := x) (f := sinhc) bound
    (fun r ↦ ((continuous_pow (2 * r)).div_const _).aestronglyMeasurable)
    (fun r ↦ Filter.Eventually.of_forall fun t ht ↦ by
      have htab : |t| ≤ |x| := by
        have hmem := Set.uIoc_subset_uIcc ht
        rcases le_total 0 x with hx0 | hx0
        · rw [uIcc_of_le hx0] at hmem
          rw [abs_of_nonneg hmem.1, abs_of_nonneg hx0]
          exact hmem.2
        · rw [uIcc_of_ge hx0] at hmem
          rw [abs_of_nonpos hmem.2, abs_of_nonpos hx0]
          linarith [hmem.1]
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) htab (2 * r))
        (Nat.cast_nonneg _))
    (Filter.Eventually.of_forall fun _ _ ↦ (hasSum_sinhc |x|).summable)
    (intervalIntegrable_const (c := ∑' n : ℕ, bound n 0))
    (Filter.Eventually.of_forall fun t _ ↦ hasSum_sinhc t)
  rw [← hyperbolicSineIntegral_def] at hsum
  have hpow : ∀ r : ℕ, ∫ t in (0 : ℝ)..x, t ^ (2 * r) =
      x ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ) := by
    intro r
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ))
      (f' := fun t : ℝ ↦ t ^ (2 * r))
      (fun t _ ↦ by
        have hd := (hasDerivAt_pow (2 * r + 1) t).div_const ((2 * r + 1 : ℕ) : ℝ)
        simp only [Nat.add_sub_cancel] at hd
        refine hd.congr_deriv ?_
        have hne : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        exact mul_div_cancel_left₀ (t ^ (2 * r)) hne)
      ((continuous_pow (2 * r)).intervalIntegrable 0 x)
    simpa [zero_pow (Nat.succ_ne_zero (2 * r))] using hftc
  refine hsum.congr_fun fun r ↦ ?_
  rw [intervalIntegral.integral_div, hpow r, div_div]

private noncomputable def shiSeriesCoeff (m : ℕ) : ℝ :=
  if Odd m then 1 / ((m : ℝ) * (m.factorial : ℝ)) else 0

/-- `Real.hyperbolicSineIntegral` is smooth of every order `n : WithTop ℕ∞` on `ℝ` (including
real-analytic `ω`). -/
@[fun_prop]
theorem contDiff_hyperbolicSineIntegral {n : WithTop ℕ∞} :
    ContDiff ℝ n hyperbolicSineIntegral := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ shiSeriesCoeff
  have hsum_all : ∀ y : ℝ, HasSum (fun m : ℕ ↦ p m fun _ ↦ y) (hyperbolicSineIntegral y) := by
    intro y
    have hodd : HasSum (fun r : ℕ ↦ p (2 * r + 1) fun _ ↦ y) (hyperbolicSineIntegral y) := by
      refine (hasSum_hyperbolicSineIntegral y).congr_fun fun r ↦ ?_
      have hodd_idx : Odd (2 * r + 1) := ⟨r, rfl⟩
      rw [FormalMultilinearSeries.ofScalars_apply_eq]
      simp only [shiSeriesCoeff, hodd_idx, ↓reduceIte, smul_eq_mul]
      ring
    have heven : HasSum (fun r : ℕ ↦ p (2 * r) fun _ ↦ y) 0 := by
      have hzero : (fun r : ℕ ↦ p (2 * r) fun _ ↦ y) = fun _ ↦ 0 := by
        ext r
        rw [FormalMultilinearSeries.ofScalars_apply_eq]
        simp [shiSeriesCoeff]
      rw [hzero]
      exact hasSum_zero
    have hcomb := heven.even_add_odd (f := fun m : ℕ ↦ p m fun _ ↦ y) hodd
    simpa only [zero_add] using hcomb
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦
      p.le_radius_of_summable (r := r) ?_
    have hcomp : Summable fun m : ℕ ↦ p m fun _ ↦ (r : ℝ) := (hsum_all (r : ℝ)).summable
    refine hcomp.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, Real.norm_eq_abs]
    have hnn : 0 ≤ shiSeriesCoeff m := by dsimp [shiSeriesCoeff]; split_ifs <;> positivity
    rw [abs_of_nonneg hnn]
  have hps : HasFPowerSeriesOnBall hyperbolicSineIntegral p 0 ⊤ :=
    { r_le := hrad.ge
      r_pos := ENNReal.zero_lt_top
      hasSum := fun {y} _ ↦ by simpa only [zero_add] using hsum_all y }
  have hana : AnalyticOnNhd ℝ hyperbolicSineIntegral univ := by
    simpa only [Metric.eball_top] using hps.analyticOnNhd
  exact hana.contDiff

/-! ### Iterated derivatives of `Real.hyperbolicSineIntegral` -/

private lemma iteratedDeriv_cosh_mul_const (n : ℕ) (t x : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ cosh (u * t)) x = t ^ n * iteratedDeriv n cosh (x * t) := by
  have hfun : (fun u : ℝ ↦ cosh (u * t)) = fun u ↦ cosh (t * u) :=
    funext fun u ↦ by rw [mul_comm]
  rw [hfun, iteratedDeriv_comp_const_mul contDiff_cosh, mul_comm x t]

private lemma deriv_hyperbolicSineIntegral_eq_integral_cosh (x : ℝ) :
    deriv hyperbolicSineIntegral x = ∫ t in (0 : ℝ)..1, cosh (x * t) := by
  rw [deriv_hyperbolicSineIntegral]
  by_cases hx : x = 0
  · subst hx; simp
  · rw [sinhc_of_ne_zero hx]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ sinh (x * t) / x)
      (f' := fun t : ℝ ↦ cosh (x * t))
      (fun t _ ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ sinh (x * s) / x) (cosh (x * t) * (x * 1) / x) t :=
          ((hasDerivAt_sinh (x * t)).comp t ((hasDerivAt_id t).const_mul x)).div_const x
        refine hd.congr_deriv ?_
        rw [mul_one, mul_div_cancel_right₀ _ hx])
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    simp only [mul_one, mul_zero, sinh_zero, zero_div, sub_zero] at hftc
    exact hftc.symm

private lemma iteratedDeriv_succ_hyperbolicSineIntegral (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) hyperbolicSineIntegral x =
      ∫ t in (0 : ℝ)..1, t ^ n * iteratedDeriv n cosh (x * t) := by
  have h1 : iteratedDeriv (n + 1) hyperbolicSineIntegral x =
      iteratedDeriv n (deriv hyperbolicSineIntegral) x := by
    rw [iteratedDeriv_succ']
  rw [h1, show deriv hyperbolicSineIntegral = fun u : ℝ ↦ ∫ t in (0 : ℝ)..1, cosh (u * t) from
    funext deriv_hyperbolicSineIntegral_eq_integral_cosh]
  rw [iteratedDeriv_intervalIntegral_of_continuousOn isOpen_univ
    (F := fun u t : ℝ ↦ cosh (u * t))
    (fun t _ ↦ (contDiff_cosh.comp (contDiff_id.mul contDiff_const)).contDiffOn)
    (fun k ↦ by
      have heq : (fun p : [[(0 : ℝ), 1]] × ℝ ↦
          iteratedDeriv k (fun u : ℝ ↦ cosh (u * (p.1 : ℝ))) p.2) =
          fun p ↦ (p.1 : ℝ) ^ k * iteratedDeriv k cosh (p.2 * (p.1 : ℝ)) :=
        funext fun p ↦ iteratedDeriv_cosh_mul_const k p.1 p.2
      rw [heq]
      exact (((continuous_subtypeVal.comp continuous_fst).pow k).mul
        ((contDiff_cosh.continuous_iteratedDeriv k le_top).comp
          (continuous_snd.mul (continuous_subtypeVal.comp continuous_fst)))).continuousOn)
    n (mem_univ x)]
  exact intervalIntegral.integral_congr fun t _ ↦ iteratedDeriv_cosh_mul_const n t x

/-- Closed-form unit-interval representation for odd-order derivatives of
`Real.hyperbolicSineIntegral`:
$\mathrm{Shi}^{(2m+1)}(x) = \int_0^1 t^{2m}\cosh(x t)\,dt$. -/
theorem iteratedDeriv_hyperbolicSineIntegral_odd (m : ℕ) (x : ℝ) :
    iteratedDeriv (2 * m + 1) hyperbolicSineIntegral x =
      ∫ t in (0 : ℝ)..1, t ^ (2 * m) * cosh (x * t) := by
  rw [iteratedDeriv_succ_hyperbolicSineIntegral]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [iteratedDeriv_even_cosh]

/-- Closed-form unit-interval representation for positive even-order derivatives of
`Real.hyperbolicSineIntegral`:
$\mathrm{Shi}^{(2m+2)}(x) = \int_0^1 t^{2m+1}\sinh(x t)\,dt$. -/
theorem iteratedDeriv_hyperbolicSineIntegral_succ_even (m : ℕ) (x : ℝ) :
    iteratedDeriv (2 * m + 2) hyperbolicSineIntegral x =
      ∫ t in (0 : ℝ)..1, t ^ (2 * m + 1) * sinh (x * t) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, iteratedDeriv_succ_hyperbolicSineIntegral]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [iteratedDeriv_odd_cosh]

/-- Second derivative unit-interval representation for `Real.hyperbolicSineIntegral`:
$\mathrm{Shi}''(x) = \int_0^1 t \sinh(x t)\,dt$. -/
theorem iteratedDeriv_hyperbolicSineIntegral_two (x : ℝ) :
    iteratedDeriv 2 hyperbolicSineIntegral x = ∫ t in (0 : ℝ)..1, t * sinh (x * t) := by
  simpa only [mul_zero, zero_add, pow_one] using iteratedDeriv_hyperbolicSineIntegral_succ_even 0 x

/-- Closed-form algebraic expression for $\mathrm{Shi}''(x)$ away from `0`:
$\mathrm{Shi}''(x) = \frac{\cosh x}{x} - \frac{\sinh x}{x^2}$ for $x \ne 0$. -/
theorem iteratedDeriv_hyperbolicSineIntegral_two_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 2 hyperbolicSineIntegral x = cosh x / x - sinh x / x ^ 2 := by
  rw [iteratedDeriv_succ', iteratedDeriv_one,
    show deriv hyperbolicSineIntegral = sinhc from funext deriv_hyperbolicSineIntegral,
    (hasDerivAt_sinhc_of_ne_zero hx).deriv]
  field_simp [hx]

/-- Every positive-order derivative $\mathrm{Shi}^{(k)}$ ($k \ge 1$) is strictly positive on
$(0, \infty)$. -/
theorem iteratedDeriv_hyperbolicSineIntegral_pos_of_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    0 < iteratedDeriv k hyperbolicSineIntegral x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, iteratedDeriv_hyperbolicSineIntegral_odd]
    exact intervalIntegral.integral_pos zero_lt_one (by fun_prop)
      (fun t ht ↦ mul_nonneg (pow_nonneg ht.1.le _) (cosh_pos _).le)
      ⟨1, right_mem_Icc.mpr zero_le_one, by simp [cosh_pos]⟩
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, iteratedDeriv_hyperbolicSineIntegral_succ_even]
    exact intervalIntegral.integral_pos zero_lt_one (by fun_prop)
      (fun t ht ↦ mul_nonneg (pow_nonneg ht.1.le _)
        (sinh_nonneg_iff.mpr (mul_nonneg hx.le ht.1.le)))
      ⟨1, right_mem_Icc.mpr zero_le_one, by simpa using sinh_pos_iff.mpr hx⟩

/-- Every positive-order derivative $\mathrm{Shi}^{(k)}$ ($k \ge 1$) is strictly increasing on
$[0, \infty)$. -/
theorem strictMonoOn_iteratedDeriv_hyperbolicSineIntegral {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (iteratedDeriv k hyperbolicSineIntegral) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (contDiff_hyperbolicSineIntegral.continuous_iteratedDeriv k le_top).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [← iteratedDeriv_succ]
  exact iteratedDeriv_hyperbolicSineIntegral_pos_of_pos (by omega) hx

/-! ### Numerical bounds and non-vacuity witnesses -/

private lemma thirtySix_pow_mul_le_factorial (k : ℕ) :
    120 * 36 ^ k ≤ (2 * k + 5).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 2 * (k + 1) + 5 = (2 * k + 5) + 1 + 1 := by ring
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ]
    have hge : 36 ≤ ((2 * k + 5) + 1 + 1) * ((2 * k + 5) + 1) := by nlinarith
    calc 120 * 36 ^ (k + 1) = (120 * 36 ^ k) * 36 := by ring
      _ ≤ (2 * k + 5).factorial * (((2 * k + 5) + 1 + 1) * ((2 * k + 5) + 1)) :=
          Nat.mul_le_mul ih hge
      _ = ((2 * k + 5) + 1 + 1) * (((2 * k + 5) + 1) * (2 * k + 5).factorial) := by ring

/-- Rational enclosure for $\mathrm{Shi}(1)$:
$1 + \frac{1}{18} < \mathrm{Shi}(1) < 1 + \frac{1}{18} + \frac{1}{500}$. -/
theorem hyperbolicSineIntegral_one_bounds :
    1 + 1 / 18 < hyperbolicSineIntegral 1 ∧
      hyperbolicSineIntegral 1 < 1 + 1 / 18 + 1 / 500 := by
  let a : ℕ → ℝ := fun r ↦
    (1 : ℝ) ^ (2 * r + 1) / (((2 * r + 1 : ℕ) : ℝ) * ((2 * r + 1).factorial : ℝ))
  have ha : HasSum a (hyperbolicSineIntegral 1) := hasSum_hyperbolicSineIntegral 1
  have hshift : HasSum (fun k : ℕ ↦ a (k + 2))
      (hyperbolicSineIntegral 1 - ∑ r ∈ Finset.range 2, a r) :=
    (hasSum_nat_add_iff' 2).mpr ha
  have hhead : ∑ r ∈ Finset.range 2, a r = 1 + 1 / 18 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a]
    norm_num [Nat.factorial]
  have htail_pos : 0 < ∑' k : ℕ, a (k + 2) := by
    refine hshift.summable.tsum_pos (fun k ↦ by dsimp [a]; positivity) 0 ?_
    dsimp [a]
    positivity
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 600 : ℝ) * (1 / 36 : ℝ) ^ k) (3 / 1750) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 36 : ℝ) < 1)).mul_left
      (1 / 600 : ℝ)
    convert hg using 1
    norm_num
  have htail_le : ∑' k : ℕ, a (k + 2) ≤ 3 / 1750 := by
    rw [← hgeom.tsum_eq]
    refine hshift.summable.tsum_le_tsum (fun k ↦ ?_) hgeom.summable
    dsimp [a]
    rw [one_pow, one_div_pow, one_div_mul_one_div,
      one_div_le_one_div (by positivity) (by positivity)]
    have hfac : (120 : ℝ) * (36 : ℝ) ^ k ≤ ((2 * k + 5).factorial : ℝ) := by
      exact_mod_cast thirtySix_pow_mul_le_factorial k
    have hidx : (2 * (k + 2) + 1 : ℕ) = 2 * k + 5 := by ring
    rw [hidx]
    have h5 : (5 : ℝ) ≤ ((2 * k + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 2 * k + 5)
    calc (600 : ℝ) * 36 ^ k = 5 * (120 * 36 ^ k) := by ring
      _ ≤ ((2 * k + 5 : ℕ) : ℝ) * ((2 * k + 5).factorial : ℝ) :=
          mul_le_mul h5 hfac (by positivity) (by positivity)
  rw [hhead] at hshift
  have heq : hyperbolicSineIntegral 1 = 1 + 1 / 18 + ∑' k : ℕ, a (k + 2) := by
    linarith [hshift.tsum_eq]
  constructor <;> linarith

/-- Non-vacuity witness: $1 < \mathrm{sinhc}(1)$. -/
theorem sinhc_one_gt_one : 1 < sinhc 1 :=
  one_lt_sinhc_of_ne_zero one_ne_zero

/-- Non-vacuity witness: $1 < \mathrm{Shi}(1)$. -/
theorem hyperbolicSineIntegral_one_gt_one : 1 < hyperbolicSineIntegral 1 := by
  linarith [hyperbolicSineIntegral_one_bounds.1]

end Real
