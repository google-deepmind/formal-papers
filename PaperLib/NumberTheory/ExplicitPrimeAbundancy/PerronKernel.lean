/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StechkinZeroFree
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import TauCeti.Analysis.Contour.Argument.Principle
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Three-Fold Boxcar Perron Kernel and Mellin Inversion

This module defines the three-fold multiplicative boxcar kernel `boxcarKernel η s` and its
physical-side cubic spline weight `perronWeight3 η y`, proves the single-term Mellin inversion
formula via contour integration, and establishes the vertical-line representation on `Re s = 2`
for the smoothed von Mangoldt sum bounding `Chebyshev.psi x`.

## Main Results

* `Complex.boxcarFactor`, `Complex.boxcarKernel`, `Complex.perronWeight3` — Mellin and physical
  kernels for the three-fold multiplicative boxcar smoothing.
* `Complex.psi_le_tsum_perronWeight3` — `Chebyshev.psi x ≤ ∑' n, Λ(n) * perronWeight3 η (x / n)`.
* `Complex.tsum_perronWeight3_eq_vertical_integral` — exact vertical-line Mellin representation
  on `Re s = 2`.
-/

open Complex ComplexConjugate Filter MeasureTheory Metric Set Topology
open scoped Interval LSeries.notation

namespace Complex

/-! ### 1. Three-Fold Multiplicative Boxcar Kernel and Real Weight -/

@[expose] public section

/-- Single multiplicative boxcar Mellin kernel `(e^{η s} - 1) / (η s)`, extended continuously by
`1` at `s = 0`. -/
noncomputable def boxcarFactor (η : ℝ) (s : ℂ) : ℂ :=
  if s = 0 then 1 else (Complex.exp ((η : ℂ) * s) - 1) / ((η : ℂ) * s)

/-- Three-fold multiplicative boxcar Mellin kernel `((e^{η s} - 1) / (η s)) ^ 3`. -/
noncomputable def boxcarKernel (η : ℝ) (s : ℂ) : ℂ :=
  (boxcarFactor η s) ^ 3

/-- Cubic spline building block `(max u 0) ^ 3 / 6`. -/
noncomputable def perronCubic (u : ℝ) : ℝ :=
  (max u 0) ^ 3 / 6

/-- Three-fold multiplicative boxcar weight on the physical side, equal to `1` for `y ≥ 1`,
`0` for `y ≤ exp (-3 η)`, and nonnegative everywhere. -/
noncomputable def perronWeight3 (η y : ℝ) : ℝ :=
  (perronCubic (Real.log y + 3 * η) - 3 * perronCubic (Real.log y + 2 * η) +
    3 * perronCubic (Real.log y + η) - perronCubic (Real.log y)) / η ^ 3

end

public section

/-- `boxcarFactor η 0 = 1`. -/
@[simp] theorem boxcarFactor_zero (η : ℝ) : boxcarFactor η 0 = 1 := by
  simp [boxcarFactor]

/-- `boxcarKernel η 0 = 1`. -/
@[simp] theorem boxcarKernel_zero (η : ℝ) : boxcarKernel η 0 = 1 := by
  simp [boxcarKernel]

/-- `boxcarKernel η 1 = ((e^η - 1) / η) ^ 3`. -/
theorem boxcarKernel_one {η : ℝ} :
    boxcarKernel η 1 = ((((Real.exp η - 1) / η) ^ 3 : ℝ) : ℂ) := by
  simp [boxcarKernel, boxcarFactor, Complex.ofReal_exp]

/-- Integral representation `boxcarFactor η s = ∫ u in 0..1, exp (u η s)` for `η > 0`. -/
theorem boxcarFactor_eq_integral {η : ℝ} (hη : 0 < η) (s : ℂ) :
    boxcarFactor η s = ∫ u in (0 : ℝ)..1, Complex.exp (((u * η : ℝ) : ℂ) * s) := by
  by_cases hs : s = 0
  · subst hs; simp [boxcarFactor]
  · simp only [boxcarFactor, hs, ↓reduceIte]
    have hηs : ((η : ℂ) * s) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne') hs
    let G : ℝ → ℂ := fun u ↦ Complex.exp (((u * η : ℝ) : ℂ) * s) / ((η : ℂ) * s)
    have hG : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt G (Complex.exp (((u * η : ℝ) : ℂ) * s)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ ↦ ((t * η : ℝ) : ℂ) * s) ((η : ℂ) * s) u := by
        have hlin : HasDerivAt (fun t : ℝ ↦ t * η) η u := by
          simpa using (hasDerivAt_id u).mul_const η
        simpa [mul_assoc] using hlin.ofReal_comp.mul_const s
      have h2 := h1.cexp.div_const ((η : ℂ) * s)
      simpa [G, mul_div_cancel_right₀ _ hηs] using h2
    have hcont : Continuous (fun u : ℝ ↦ Complex.exp (((u * η : ℝ) : ℂ) * s)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 1)]
    simp [G, sub_div]

/-- Uniform exponential norm bound on `boxcarFactor η s`. -/
theorem norm_boxcarFactor_le_exp {η : ℝ} (hη : 0 < η) (s : ℂ) :
    ‖boxcarFactor η s‖ ≤ Real.exp (max 0 (η * s.re)) := by
  rw [boxcarFactor_eq_integral hη s]
  have hbd : ∀ u ∈ uIoc (0 : ℝ) 1,
      ‖Complex.exp (((u * η : ℝ) : ℂ) * s)‖ ≤ Real.exp (max 0 (η * s.re)) := by
    intro u hu
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    rw [Complex.norm_exp]
    have hre : (((u * η : ℝ) : ℂ) * s).re = u * (η * s.re) := by simp; ring
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    rcases le_or_gt (η * s.re) 0 with hle | hpos
    · calc u * (η * s.re) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.1.le hle
        _ ≤ max 0 (η * s.re) := le_max_left _ _
    · calc u * (η * s.re) ≤ 1 * (η * s.re) := mul_le_mul_of_nonneg_right hu.2 hpos.le
        _ = η * s.re := one_mul _
        _ ≤ max 0 (η * s.re) := le_max_right _ _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Decay bound `‖boxcarFactor η s‖ ≤ (e^{η Re s} + 1) / (η ‖s‖)` for `s ≠ 0`. -/
theorem norm_boxcarFactor_le_div {η : ℝ} (hη : 0 < η) {s : ℂ} (hs : s ≠ 0) :
    ‖boxcarFactor η s‖ ≤ (Real.exp (η * s.re) + 1) / (η * ‖s‖) := by
  simp only [boxcarFactor, hs, ↓reduceIte, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hη]
  gcongr
  calc ‖Complex.exp ((η : ℂ) * s) - 1‖
      ≤ ‖Complex.exp ((η : ℂ) * s)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = Real.exp (η * s.re) + 1 := by simp [Complex.norm_exp]

/-- Uniform exponential norm bound on `boxcarKernel η s`. -/
theorem norm_boxcarKernel_le_exp {η : ℝ} (hη : 0 < η) (s : ℂ) :
    ‖boxcarKernel η s‖ ≤ (Real.exp (max 0 (η * s.re))) ^ 3 := by
  rw [boxcarKernel, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_boxcarFactor_le_exp hη s) 3

/-- Decay bound `‖boxcarKernel η s‖ ≤ ((e^{η Re s} + 1) / (η ‖s‖)) ^ 3` for `s ≠ 0`. -/
theorem norm_boxcarKernel_le_div {η : ℝ} (hη : 0 < η) {s : ℂ} (hs : s ≠ 0) :
    ‖boxcarKernel η s‖ ≤ ((Real.exp (η * s.re) + 1) / (η * ‖s‖)) ^ 3 := by
  rw [boxcarKernel, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_boxcarFactor_le_div hη hs) 3

end

/-- The single boxcar Mellin factor `boxcarFactor η` is entire for every `η > 0`. -/
public theorem differentiable_boxcarFactor {η : ℝ} (hη : 0 < η) :
    Differentiable ℂ (boxcarFactor η) := by
  intro s
  by_cases hs : s = 0
  · subst hs
    have hdiff_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (boxcarFactor η) z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hfeq : boxcarFactor η =ᶠ[𝓝 z]
          fun w ↦ (Complex.exp ((η : ℂ) * w) - 1) / ((η : ℂ) * w) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        simp [boxcarFactor, hw]
      have hηz : ((η : ℂ) * z) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne') hz
      exact (((differentiableAt_const (η : ℂ)).mul differentiableAt_id).cexp.sub_const 1 |>.div
        ((differentiableAt_const (η : ℂ)).mul differentiableAt_id) hηz).congr_of_eventuallyEq hfeq
    have hcont0 : ContinuousAt (boxcarFactor η) 0 := by
      have hderiv : HasDerivAt (fun w : ℂ ↦ Complex.exp ((η : ℂ) * w)) (η : ℂ) 0 := by
        have h1 : HasDerivAt (fun w : ℂ ↦ (η : ℂ) * w) (η : ℂ) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (η : ℂ)
        simpa using h1.cexp
      have hslope : Tendsto (fun w : ℂ ↦ (Complex.exp ((η : ℂ) * w) - 1) / w) (𝓝[≠] 0)
          (𝓝 (η : ℂ)) := by
        simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero
      have hdiv : Tendsto (fun w : ℂ ↦ (Complex.exp ((η : ℂ) * w) - 1) / w / (η : ℂ))
          (𝓝[≠] 0) (𝓝 1) := by
        simpa [div_self (Complex.ofReal_ne_zero.mpr hη.ne')] using hslope.div_const (η : ℂ)
      have hlim : Tendsto (boxcarFactor η) (𝓝[≠] 0) (𝓝 1) := by
        refine hdiv.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw0 : w ≠ 0 := hw
        simp only [boxcarFactor, hw0, ↓reduceIte]
        rw [div_div, mul_comm]
      rw [continuousAt_iff_punctured_nhds, boxcarFactor_zero]
      exact hlim
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hdiff_ne hcont0).differentiableAt
  · have hfeq : boxcarFactor η =ᶠ[𝓝 s]
        fun w ↦ (Complex.exp ((η : ℂ) * w) - 1) / ((η : ℂ) * w) := by
      filter_upwards [isOpen_ne.mem_nhds hs] with w hw
      simp [boxcarFactor, hw]
    have hηs : ((η : ℂ) * s) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hη.ne') hs
    exact (((differentiableAt_const (η : ℂ)).mul differentiableAt_id).cexp.sub_const 1 |>.div
      ((differentiableAt_const (η : ℂ)).mul differentiableAt_id) hηs).congr_of_eventuallyEq hfeq

/-- The three-fold boxcar Mellin kernel `boxcarKernel η` is entire for every `η > 0`. -/
public theorem differentiable_boxcarKernel {η : ℝ} (hη : 0 < η) :
    Differentiable ℂ (boxcarKernel η) :=
  (differentiable_boxcarFactor hη).pow 3

private lemma perronWeight3_nonneg {η y : ℝ} (hη : 0 < η) :
    0 ≤ perronWeight3 η y := by
  simp only [perronWeight3, perronCubic]
  refine div_nonneg ?_ (by positivity)
  set u : ℝ := Real.log y
  rcases le_or_gt (u + 3 * η) 0 with h3 | h3
  · rw [max_eq_right h3, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    norm_num
  · rcases le_or_gt (u + 2 * η) 0 with h2 | h2
    · rw [max_eq_left h3.le, max_eq_right h2, max_eq_right (by linarith),
        max_eq_right (by linarith)]
      have : 0 ≤ (u + 3 * η) ^ 3 := by positivity
      linarith
    · rcases le_or_gt (u + η) 0 with h1 | h1
      · rw [max_eq_left h3.le, max_eq_left h2.le, max_eq_right h1, max_eq_right (by linarith)]
        have hid : (u + 3 * η) ^ 3 - 3 * (u + 2 * η) ^ 3 =
            η ^ 3 + 3 * η ^ 2 * (u + 2 * η) + (u + 2 * η) ^ 2 * (3 * η - 2 * (u + 2 * η)) := by
          ring
        have hpos : 0 ≤ (u + 3 * η) ^ 3 - 3 * (u + 2 * η) ^ 3 := by
          rw [hid]
          have h1' : 0 ≤ 3 * η - 2 * (u + 2 * η) := by linarith
          positivity
        linarith
      · rcases le_or_gt u 0 with h0 | h0
        · rw [max_eq_left h3.le, max_eq_left h2.le, max_eq_left h1.le, max_eq_right h0]
          have hid : (u + 3 * η) ^ 3 - 3 * (u + 2 * η) ^ 3 + 3 * (u + η) ^ 3 =
              5 * η ^ 3 + (η + u) * (η ^ 2 - η * u + u ^ 2) := by ring
          have hq : 0 ≤ η ^ 2 - η * u + u ^ 2 := by nlinarith [sq_nonneg (η - u)]
          have hpos : 0 ≤ (u + 3 * η) ^ 3 - 3 * (u + 2 * η) ^ 3 + 3 * (u + η) ^ 3 := by
            rw [hid]
            have h1' : 0 ≤ η + u := by linarith
            positivity
          linarith
        · rw [max_eq_left h3.le, max_eq_left h2.le, max_eq_left h1.le, max_eq_left h0.le]
          have hid : (u + 3 * η) ^ 3 / 6 - 3 * ((u + 2 * η) ^ 3 / 6) +
              3 * ((u + η) ^ 3 / 6) - u ^ 3 / 6 = η ^ 3 := by ring
          rw [hid]; positivity

private lemma perronWeight3_eq_one {η y : ℝ} (hη : 0 < η) (hy : 1 ≤ y) :
    perronWeight3 η y = 1 := by
  simp only [perronWeight3, perronCubic]
  have hu : 0 ≤ Real.log y := Real.log_nonneg hy
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left hu]
  field_simp [hη.ne']
  ring

private lemma perronWeight3_eq_zero {η y : ℝ} (hη : 0 < η) (hy0 : 0 < y)
    (hy : y ≤ Real.exp (-(3 * η))) :
    perronWeight3 η y = 0 := by
  simp only [perronWeight3, perronCubic]
  have hu : Real.log y ≤ -(3 * η) := (Real.log_le_iff_le_exp hy0).mpr hy
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

/-- Chebyshev's `ψ(x)` is majorized by the `perronWeight3`-smoothed von Mangoldt sum. -/
public theorem psi_le_tsum_perronWeight3 {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    Chebyshev.psi x ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * perronWeight3 η (x / (n : ℝ)) := by
  set M : ℕ := ⌊x * Real.exp (3 * η)⌋₊
  have hvan : ∀ n : ℕ, n ∉ Finset.Ioc 0 M →
      ArithmeticFunction.vonMangoldt n * perronWeight3 η (x / (n : ℝ)) = 0 := by
    intro n hn
    simp only [Finset.mem_Ioc, not_and, not_le] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hgt : M < n := hn (Nat.pos_of_ne_zero hn0)
      have hxlt : x * Real.exp (3 * η) < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hgt
      have hpos : 0 < x / (n : ℝ) := by positivity
      have hle : x / (n : ℝ) ≤ Real.exp (-(3 * η)) := by
        rw [div_le_iff₀ (by positivity), Real.exp_neg]
        have h1 : Real.exp (3 * η) * (Real.exp (3 * η))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.exp_pos _).ne'
        nlinarith [inv_pos.mpr (Real.exp_pos (3 * η))]
      rw [perronWeight3_eq_zero hη hpos hle, mul_zero]
  rw [tsum_eq_sum hvan]
  rw [Chebyshev.psi]
  have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 M := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    refine ⟨hn.1, hn.2.trans (Nat.floor_mono ?_)⟩
    have : 1 ≤ Real.exp (3 * η) := Real.one_le_exp (by linarith)
    nlinarith
  calc ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * perronWeight3 η (x / (n : ℝ)) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        simp only [Finset.mem_Ioc] at hn
        have hn_le : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hn.2
        have hge1 : 1 ≤ x / (n : ℝ) :=
          (one_le_div (by exact_mod_cast hn.1 : (0 : ℝ) < (n : ℝ))).mpr hn_le
        rw [perronWeight3_eq_one hη hge1, mul_one]
    _ ≤ ∑ n ∈ Finset.Ioc 0 M,
          ArithmeticFunction.vonMangoldt n * perronWeight3 η (x / (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (perronWeight3_nonneg hη)

/-! ### 2. Single-Term Mellin Transform via Rectangle Residue Shift -/

/-- The norm of a positive real `z` raised to a complex exponent `s` equals `z ^ s.re`. -/
public theorem norm_cpow_ofReal_pos {z : ℝ} (hz : 0 < z) (s : ℂ) :
    ‖(z : ℂ) ^ s‖ = z ^ s.re := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne'),
    ← Complex.ofReal_log hz.le, Complex.norm_exp, mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Real.rpow_def_of_pos hz]

private lemma integrable_cpow_div_pow_four {z : ℝ} (hz : 0 < z) :
    Integrable (fun t : ℝ ↦ (z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) ^ 4) := by
  have hcont : Continuous (fun t : ℝ ↦
      (z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) ^ 4) := by
    have hpow : Continuous (fun t : ℝ ↦ (z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) := by
      have : (fun t : ℝ ↦ (z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ ↦ Complex.exp ((Real.log z : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) := by
        funext t
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne'),
          ← Complex.ofReal_log hz.le]
      rw [this]; fun_prop
    refine hpow.div (by fun_prop) fun t ↦ pow_ne_zero 4 ?_
    intro h; have := congrArg Complex.re h; simp at this
  refine (integrable_inv_one_add_sq.const_mul (z ^ 2)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_div, norm_pow, norm_cpow_ofReal_pos hz]
  have hre : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by simp
  rw [hre, Real.rpow_two]
  have hnsq : ‖(2 : ℂ) + (t : ℂ) * I‖ ^ 2 = 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h4 : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * I‖ ^ 4 := by
    have hpow4 : ‖(2 : ℂ) + (t : ℂ) * I‖ ^ 4 = (4 + t ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hnsq]
    rw [hpow4]; nlinarith [sq_nonneg t]
  rw [div_eq_mul_inv]
  gcongr

private lemma iteratedDeriv_three_exp_mul (c : ℂ) :
    iteratedDeriv 3 (fun s : ℂ ↦ Complex.exp (c * s)) 0 = c ^ 3 := by
  have hd : ∀ (k : ℕ), iteratedDeriv k (fun s : ℂ ↦ Complex.exp (c * s)) =
      fun s : ℂ ↦ c ^ k * Complex.exp (c * s) := by
    intro k
    induction k with
    | zero => funext s; simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      have h1 : HasDerivAt (fun w : ℂ ↦ c ^ k * Complex.exp (c * w))
          (c ^ k * (Complex.exp (c * s) * c)) s := by
        have hlin : HasDerivAt (fun w : ℂ ↦ c * w) c s := by
          simpa using (hasDerivAt_id s).const_mul c
        exact hlin.cexp.const_mul (c ^ k)
      rw [h1.deriv]; ring
  rw [hd 3]; simp

private lemma residue_cpow_div_pow_four {z : ℝ} (hz : 0 < z) :
    TauCeti.Contour.residue (fun s : ℂ ↦ (z : ℂ) ^ s / s ^ 4) 0 =
      ((Real.log z : ℂ) ^ 3) / 6 := by
  have hfeq : (fun s : ℂ ↦ (z : ℂ) ^ s / s ^ 4) =
      fun s : ℂ ↦ Complex.exp ((Real.log z : ℂ) * s) / (s - 0) ^ (3 + 1) := by
    funext s
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne'),
      ← Complex.ofReal_log hz.le, sub_zero]
  rw [hfeq]
  have han : AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp ((Real.log z : ℂ) * s)) 0 := by
    have hd : Differentiable ℂ (fun s : ℂ ↦ Complex.exp ((Real.log z : ℂ) * s)) := by fun_prop
    exact hd.analyticAt 0
  rw [TauCeti.Contour.residue_div_sub_pow_of_analyticAt han 3, iteratedDeriv_three_exp_mul]
  norm_num [Nat.factorial]

private lemma integral_cpow_div_pow_four {z : ℝ} (hz : 0 < z) :
    ∫ t : ℝ, (z : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) ^ 4 =
      (2 * Real.pi : ℂ) * ((perronCubic (Real.log z) : ℝ) : ℂ) := by
  let f : ℂ → ℂ := fun s ↦ (z : ℂ) ^ s / s ^ 4
  have hfeq : ∀ s : ℂ, f s = Complex.exp ((Real.log z : ℂ) * s) / s ^ 4 := by
    intro s
    simp only [f, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne'),
      ← Complex.ofReal_log hz.le]
  have hdiff_ne : ∀ s : ℂ, s ≠ 0 → DifferentiableAt ℂ f s := by
    intro s hs
    have hfun : f = fun w : ℂ ↦ Complex.exp ((Real.log z : ℂ) * w) / w ^ 4 := funext hfeq
    rw [hfun]
    exact (((differentiableAt_const _).mul differentiableAt_id).cexp).div
      (differentiableAt_id.pow 4) (pow_ne_zero 4 hs)
  have hright_lim : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, f (2 + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, f (2 + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (integrable_cpow_div_pow_four hz)
      tendsto_neg_atTop_atBot tendsto_id
  rcases le_or_gt 1 z with hz1 | hz1
  · -- Case `z ≥ 1`: shift to `Re s = -T` on `[-T, 2] × [-T, T]`, picking up the pole at `0`.
    have hlog_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
    have hrect_eq : ∀ T : ℝ, 1 ≤ T →
        (∫ x in (-T)..2, f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in (-T)..2, f ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y in (-T)..T, f ((2 : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (-T)..T, f ((-T : ℂ) + (y : ℂ) * I)) =
        2 * (Real.pi : ℂ) * I * (((Real.log z : ℂ) ^ 3) / 6) := by
      intro T hT
      let a : ℂ := (-T : ℂ) + (-T : ℂ) * I
      let b : ℂ := (2 : ℂ) + (T : ℂ) * I
      have ha_re : a.re = -T := by simp [a]
      have ha_im : a.im = -T := by simp [a]
      have hb_re : b.re = 2 := by simp [b]
      have hb_im : b.im = T := by simp [b]
      have h0_not_fr : (0 : ℂ) ∉ frontier (Rectangle a b) := by
        have hint : (0 : ℂ) ∈ Ioo a.re b.re ×ℂ Ioo a.im b.im := by
          rw [mem_reProdIm, ha_re, hb_re, ha_im, hb_im, zero_re, zero_im]
          exact ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
        rw [← interior_rectangle (by linarith : a.re ≤ b.re) (by linarith : a.im ≤ b.im)] at hint
        exact disjoint_left.1 disjoint_interior_frontier hint
      have hcont_fr : ContinuousOn f (frontier (Rectangle a b)) :=
        fun s hs ↦ (hdiff_ne s (fun h ↦ h0_not_fr (h ▸ hs))).continuousAt.continuousWithinAt
      have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous (f := f) (S := {0})
        (U := Set.univ) isOpen_univ
        (fun s hs ↦ (hdiff_ne s (by simpa using hs.2)).differentiableWithinAt)
        (isPiecewiseC1On_rectBoundary a b).absolutelyContinuousOnInterval (fun _ _ ↦ trivial)
        (by simp)
        (fun t _ ht ↦ h0_not_fr (by
          have ht0 : a.rectBoundary b t = 0 := by simpa using ht
          exact ht0 ▸ rectBoundary_mem_frontier (z := a) (w := b) t))
        (TauCeti.Contour.isNullHomologous_rectBoundary (subset_univ _))
      have hwind : TauCeti.Contour.windingNumber (rectBoundary a b) 0 4 0 = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [mem_reProdIm, ha_re, hb_re, ha_im, hb_im, zero_re, zero_im]
          exact ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by linarith⟩⟩)
      have hsplit := Complex.integral_rectBoundary (z := a) (w := b) hcont_fr
      rw [ha_re, ha_im, hb_re, hb_im] at hsplit
      rw [hsplit, Finset.sum_singleton, hwind, one_smul, residue_cpow_div_pow_four hz] at hres
      simpa using hres
    have hbot : Tendsto (fun T : ℝ ↦ ∫ x in (-T)..2, f ((x : ℂ) + (-T : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ (T + 2) * z ^ 2 / T ^ 4) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hbd : ∀ x ∈ uIoc (-T) 2, ‖f ((x : ℂ) + (-T : ℂ) * I)‖ ≤ z ^ 2 / T ^ 4 := by
          intro x hx
          rw [uIoc_of_le (by linarith)] at hx
          rw [norm_div, norm_pow, norm_cpow_ofReal_pos hz]
          have hre : ((x : ℂ) + (-T : ℂ) * I).re = x := by simp
          rw [hre]
          have hpow : z ^ x ≤ z ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 hx.2
          have hnorm : T ≤ ‖(x : ℂ) + (-T : ℂ) * I‖ := by
            have := Complex.abs_im_le_norm ((x : ℂ) + (-T : ℂ) * I)
            simpa [abs_of_pos (by linarith : 0 < T)] using this
          rw [Real.rpow_two] at hpow
          exact div_le_div₀ (by positivity) hpow (by positivity)
            (pow_le_pow_left₀ (by linarith) hnorm 4)
        calc ‖∫ x in (-T)..2, f ((x : ℂ) + (-T : ℂ) * I)‖
            ≤ (z ^ 2 / T ^ 4) * |2 - (-T)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
          _ = (T + 2) * z ^ 2 / T ^ 4 := by
              rw [abs_of_pos (by linarith)]; ring
      · have h1 : (fun T : ℝ ↦ (T + 2) * z ^ 2 / T ^ 4) =ᶠ[atTop]
            fun T : ℝ ↦ z ^ 2 * (1 / T ^ 3) + 2 * z ^ 2 * (1 / T ^ 4) := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
          field_simp [show T ≠ 0 by linarith]
        refine Tendsto.congr' h1.symm ?_
        have ht3 : Tendsto (fun T : ℝ ↦ 1 / T ^ 3) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
        have ht4 : Tendsto (fun T : ℝ ↦ 1 / T ^ 4) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
        simpa using (ht3.const_mul (z ^ 2)).add (ht4.const_mul (2 * z ^ 2))
    have htop : Tendsto (fun T : ℝ ↦ ∫ x in (-T)..2, f ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ (T + 2) * z ^ 2 / T ^ 4) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hbd : ∀ x ∈ uIoc (-T) 2, ‖f ((x : ℂ) + (T : ℂ) * I)‖ ≤ z ^ 2 / T ^ 4 := by
          intro x hx
          rw [uIoc_of_le (by linarith)] at hx
          rw [norm_div, norm_pow, norm_cpow_ofReal_pos hz]
          have hre : ((x : ℂ) + (T : ℂ) * I).re = x := by simp
          rw [hre]
          have hpow : z ^ x ≤ z ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 hx.2
          have hnorm : T ≤ ‖(x : ℂ) + (T : ℂ) * I‖ := by
            have := Complex.abs_im_le_norm ((x : ℂ) + (T : ℂ) * I)
            simpa [abs_of_pos (by linarith : 0 < T)] using this
          rw [Real.rpow_two] at hpow
          exact div_le_div₀ (by positivity) hpow (by positivity)
            (pow_le_pow_left₀ (by linarith) hnorm 4)
        calc ‖∫ x in (-T)..2, f ((x : ℂ) + (T : ℂ) * I)‖
            ≤ (z ^ 2 / T ^ 4) * |2 - (-T)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
          _ = (T + 2) * z ^ 2 / T ^ 4 := by
              rw [abs_of_pos (by linarith)]; ring
      · have h1 : (fun T : ℝ ↦ (T + 2) * z ^ 2 / T ^ 4) =ᶠ[atTop]
            fun T : ℝ ↦ z ^ 2 * (1 / T ^ 3) + 2 * z ^ 2 * (1 / T ^ 4) := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
          field_simp [show T ≠ 0 by linarith]
        refine Tendsto.congr' h1.symm ?_
        have ht3 : Tendsto (fun T : ℝ ↦ 1 / T ^ 3) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
        have ht4 : Tendsto (fun T : ℝ ↦ 1 / T ^ 4) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
        simpa using (ht3.const_mul (z ^ 2)).add (ht4.const_mul (2 * z ^ 2))
    have hleft : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, f ((-T : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ 2 / T ^ 3) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hbd : ∀ y ∈ uIoc (-T) T, ‖f ((-T : ℂ) + (y : ℂ) * I)‖ ≤ 1 / T ^ 4 := by
          intro y _
          rw [norm_div, norm_pow, norm_cpow_ofReal_pos hz]
          have hre : ((-T : ℂ) + (y : ℂ) * I).re = -T := by simp
          rw [hre]
          have hpow : z ^ (-T) ≤ 1 := by
            calc z ^ (-T) ≤ z ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
              _ = 1 := Real.rpow_zero z
          have hnorm : T ≤ ‖(-T : ℂ) + (y : ℂ) * I‖ := by
            have := Complex.abs_re_le_norm ((-T : ℂ) + (y : ℂ) * I)
            simpa [abs_of_pos (by linarith : 0 < T)] using this
          exact div_le_div₀ (by norm_num) hpow (by positivity)
            (pow_le_pow_left₀ (by linarith) hnorm 4)
        calc ‖∫ y in (-T)..T, f ((-T : ℂ) + (y : ℂ) * I)‖
            ≤ (1 / T ^ 4) * |T - (-T)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
          _ = 2 / T ^ 3 := by
              rw [abs_of_pos (by linarith)]
              field_simp [show T ≠ 0 by linarith]
              ring
      · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    have hlim_lhs : Tendsto (fun T : ℝ ↦
        (∫ x in (-T)..2, f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in (-T)..2, f ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y in (-T)..T, f ((2 : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (-T)..T, f ((-T : ℂ) + (y : ℂ) * I))) atTop
        (𝓝 (I • ∫ y : ℝ, f ((2 : ℂ) + (y : ℂ) * I))) := by
      simpa using ((hbot.sub htop).add (hright_lim.const_smul I)).sub (hleft.const_smul I)
    have hlim_rhs : Tendsto (fun T : ℝ ↦
        (∫ x in (-T)..2, f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in (-T)..2, f ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y in (-T)..T, f ((2 : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (-T)..T, f ((-T : ℂ) + (y : ℂ) * I))) atTop
        (𝓝 (2 * (Real.pi : ℂ) * I * (((Real.log z : ℂ) ^ 3) / 6))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact (hrect_eq T hT).symm
    have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
    simp only [smul_eq_mul] at heq
    have hcancel : ∫ y : ℝ, f ((2 : ℂ) + (y : ℂ) * I) =
        2 * (Real.pi : ℂ) * (((Real.log z : ℂ) ^ 3) / 6) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination heq
    rw [hcancel]
    simp only [perronCubic, max_eq_left hlog_nn, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  · -- Case `0 < z < 1`: shift right to `Re s = 2 + T` on `[2, 2 + T] × [-T, T]`, zero poles.
    have hlog_neg : Real.log z < 0 := Real.log_neg hz hz1
    have hrect_eq : ∀ T : ℝ, 1 ≤ T →
        (∫ x in (2 : ℝ)..(2 + T), f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in (2 : ℝ)..(2 + T), f ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y in (-T)..T, f (((2 + T : ℝ) : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (-T)..T, f ((2 : ℂ) + (y : ℂ) * I)) = 0 := by
      intro T hT
      let a : ℂ := (2 : ℂ) + (-T : ℂ) * I
      let b : ℂ := ((2 + T : ℝ) : ℂ) + (T : ℂ) * I
      have ha_re : a.re = 2 := by simp [a]
      have ha_im : a.im = -T := by simp [a]
      have hb_re : b.re = 2 + T := by simp [b]
      have hb_im : b.im = T := by simp [b]
      have hne0_rect : ∀ s ∈ Rectangle a b, s ≠ 0 := by
        intro s hs h0
        rw [h0, Rectangle, mem_reProdIm, uIcc_of_le (by linarith : a.re ≤ b.re), ha_re] at hs
        have := hs.1.1; simp [zero_re] at this; linarith
      have hcont_fr : ContinuousOn f (frontier (Rectangle a b)) :=
        fun s hs ↦ (hdiff_ne s (hne0_rect s
          ((isClosed_rectangle a b).frontier_subset hs))).continuousAt.continuousWithinAt
      have hU_sub : Rectangle a b ⊆ {s : ℂ | 0 < s.re} := by
        intro s hs
        rw [Rectangle, mem_reProdIm, uIcc_of_le (by linarith : a.re ≤ b.re), ha_re] at hs
        change 0 < s.re
        linarith [hs.1.1]
      have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous (f := f) (S := ∅)
        (U := {s : ℂ | 0 < s.re}) (isOpen_lt continuous_const Complex.continuous_re)
        (fun s hs ↦ (hdiff_ne s
          (fun h ↦ by have := hs.1; rw [h] at this; simp at this)).differentiableWithinAt)
        (isPiecewiseC1On_rectBoundary a b).absolutelyContinuousOnInterval
        (fun t _ ↦ hU_sub (rectBoundary_mem_rectangle t))
        (by simp)
        (fun _ _ ↦ by simp)
        (TauCeti.Contour.isNullHomologous_rectBoundary hU_sub)
      have hsplit := Complex.integral_rectBoundary (z := a) (w := b) hcont_fr
      rw [ha_re, ha_im, hb_re, hb_im] at hsplit
      rw [hsplit, Finset.sum_empty, smul_zero] at hres
      simpa using hres
    have hbot : Tendsto (fun T : ℝ ↦ ∫ x in (2 : ℝ)..(2 + T), f ((x : ℂ) + (-T : ℂ) * I))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ 1 / T ^ 3) ?_
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hbd : ∀ x ∈ uIoc (2 : ℝ) (2 + T), ‖f ((x : ℂ) + (-T : ℂ) * I)‖ ≤ 1 / T ^ 4 := by
        intro x hx
        rw [uIoc_of_le (by linarith)] at hx
        rw [norm_div, norm_pow, norm_cpow_ofReal_pos hz]
        have hre : ((x : ℂ) + (-T : ℂ) * I).re = x := by simp
        rw [hre]
        have hpow : z ^ x ≤ 1 := Real.rpow_le_one hz.le hz1.le (by linarith [hx.1])
        have hnorm : T ≤ ‖(x : ℂ) + (-T : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (-T : ℂ) * I)
          simpa [abs_of_pos (by linarith : 0 < T)] using this
        exact div_le_div₀ (by norm_num) hpow (by positivity)
          (pow_le_pow_left₀ (by linarith) hnorm 4)
      calc ‖∫ x in (2 : ℝ)..(2 + T), f ((x : ℂ) + (-T : ℂ) * I)‖
          ≤ (1 / T ^ 4) * |(2 + T) - 2| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = 1 / T ^ 3 := by
            rw [show (2 + T) - 2 = T by ring, abs_of_pos (by linarith)]
            field_simp [show T ≠ 0 by linarith]
    have htop : Tendsto (fun T : ℝ ↦ ∫ x in (2 : ℝ)..(2 + T), f ((x : ℂ) + (T : ℂ) * I))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ 1 / T ^ 3) ?_
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hbd : ∀ x ∈ uIoc (2 : ℝ) (2 + T), ‖f ((x : ℂ) + (T : ℂ) * I)‖ ≤ 1 / T ^ 4 := by
        intro x hx
        rw [uIoc_of_le (by linarith)] at hx
        rw [norm_div, norm_pow, norm_cpow_ofReal_pos hz]
        have hre : ((x : ℂ) + (T : ℂ) * I).re = x := by simp
        rw [hre]
        have hpow : z ^ x ≤ 1 := Real.rpow_le_one hz.le hz1.le (by linarith [hx.1])
        have hnorm : T ≤ ‖(x : ℂ) + (T : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (T : ℂ) * I)
          simpa [abs_of_pos (by linarith : 0 < T)] using this
        exact div_le_div₀ (by norm_num) hpow (by positivity)
          (pow_le_pow_left₀ (by linarith) hnorm 4)
      calc ‖∫ x in (2 : ℝ)..(2 + T), f ((x : ℂ) + (T : ℂ) * I)‖
          ≤ (1 / T ^ 4) * |(2 + T) - 2| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = 1 / T ^ 3 := by
            rw [show (2 + T) - 2 = T by ring, abs_of_pos (by linarith)]
            field_simp [show T ≠ 0 by linarith]
    have hright : Tendsto (fun T : ℝ ↦ ∫ y in (-T)..T, f (((2 + T : ℝ) : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ 2 / T ^ 3) ?_
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hbd : ∀ y ∈ uIoc (-T) T, ‖f (((2 + T : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 1 / T ^ 4 := by
        intro y _
        rw [norm_div, norm_pow, norm_cpow_ofReal_pos hz]
        have hre : (((2 + T : ℝ) : ℂ) + (y : ℂ) * I).re = 2 + T := by simp
        rw [hre]
        have hpow : z ^ (2 + T) ≤ 1 := Real.rpow_le_one hz.le hz1.le (by linarith)
        have hnorm : T ≤ ‖((2 + T : ℝ) : ℂ) + (y : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm (((2 + T : ℝ) : ℂ) + (y : ℂ) * I)
          rw [hre, abs_of_pos (by linarith)] at this; linarith
        exact div_le_div₀ (by norm_num) hpow (by positivity)
          (pow_le_pow_left₀ (by linarith) hnorm 4)
      calc ‖∫ y in (-T)..T, f (((2 + T : ℝ) : ℂ) + (y : ℂ) * I)‖
          ≤ (1 / T ^ 4) * |T - (-T)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = 2 / T ^ 3 := by
            rw [abs_of_pos (by linarith)]
            field_simp [show T ≠ 0 by linarith]
            ring
    have hlim_lhs : Tendsto (fun T : ℝ ↦
        (∫ x in (2 : ℝ)..(2 + T), f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in (2 : ℝ)..(2 + T), f ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y in (-T)..T, f (((2 + T : ℝ) : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (-T)..T, f ((2 : ℂ) + (y : ℂ) * I))) atTop
        (𝓝 (-(I • ∫ y : ℝ, f ((2 : ℂ) + (y : ℂ) * I)))) := by
      simpa using ((hbot.sub htop).add (hright.const_smul I)).sub (hright_lim.const_smul I)
    have hlim_rhs : Tendsto (fun T : ℝ ↦
        (∫ x in (2 : ℝ)..(2 + T), f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in (2 : ℝ)..(2 + T), f ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y in (-T)..T, f (((2 + T : ℝ) : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (-T)..T, f ((2 : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact (hrect_eq T hT).symm
    have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
    simp only [smul_eq_mul, neg_eq_zero, mul_eq_zero, Complex.I_ne_zero, false_or] at heq
    rw [heq]
    simp [perronCubic, max_eq_right hlog_neg.le]

private lemma integral_cpow_div_mul_boxcarKernel {η y : ℝ} (hη : 0 < η) (hy : 0 < y) :
    ∫ t : ℝ, (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((2 : ℂ) + (t : ℂ) * I) =
      (2 * Real.pi : ℂ) * (perronWeight3 η y : ℂ) := by
  have hy3 : 0 < y * Real.exp (3 * η) := by positivity
  have hy2 : 0 < y * Real.exp (2 * η) := by positivity
  have hy1 : 0 < y * Real.exp η := by positivity
  have hcpow_mul : ∀ (k : ℝ) (s : ℂ),
      ((y * Real.exp (k * η) : ℝ) : ℂ) ^ s = (y : ℂ) ^ s * Complex.exp (((k * η : ℝ) : ℂ) * s) := by
    intro k s
    have hpos : 0 < y * Real.exp (k * η) := by positivity
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hpos.le, ← Complex.ofReal_log hy.le,
      Real.log_mul hy.ne' (Real.exp_pos _).ne', Real.log_exp, Complex.ofReal_add, add_mul,
      Complex.exp_add]
  have hpt : ∀ t : ℝ,
      (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((2 : ℂ) + (t : ℂ) * I) =
      ((η : ℂ) ^ 3)⁻¹ * (
        ((y * Real.exp (3 * η) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) ^ 4 -
        3 * (((y * Real.exp (2 * η) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
          ((2 : ℂ) + (t : ℂ) * I) ^ 4) +
        3 * (((y * Real.exp η : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
          ((2 : ℂ) + (t : ℂ) * I) ^ 4) -
        (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) ^ 4) := by
    intro t
    set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
    have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
    have h3 := hcpow_mul 3 s
    have h2 := hcpow_mul 2 s
    have h1 := hcpow_mul 1 s
    simp only [one_mul] at h1
    have he3 : Complex.exp (((3 * η : ℝ) : ℂ) * s) = (Complex.exp ((η : ℂ) * s)) ^ 3 := by
      rw [← exp_natCast_mul]; congr 1; push_cast; ring
    have he2 : Complex.exp (((2 * η : ℝ) : ℂ) * s) = (Complex.exp ((η : ℂ) * s)) ^ 2 := by
      rw [← exp_natCast_mul]; congr 1; push_cast; ring
    rw [h3, h2, h1, he3, he2]
    simp only [boxcarKernel, boxcarFactor, hs0, ↓reduceIte]
    field_simp [hs0, hη0]
    ring
  simp_rw [hpt]
  have i3 := integrable_cpow_div_pow_four hy3
  have i2 := integrable_cpow_div_pow_four hy2
  have i1 := integrable_cpow_div_pow_four hy1
  have i0 := integrable_cpow_div_pow_four hy
  have i32 : Integrable (fun t : ℝ ↦
      ((y * Real.exp (3 * η) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) ^ 4 -
      3 * (((y * Real.exp (2 * η) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
        ((2 : ℂ) + (t : ℂ) * I) ^ 4)) := i3.sub (i2.const_mul 3)
  have i321 : Integrable (fun t : ℝ ↦
      (((y * Real.exp (3 * η) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) ^ 4 -
      3 * (((y * Real.exp (2 * η) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
        ((2 : ℂ) + (t : ℂ) * I) ^ 4)) +
      3 * (((y * Real.exp η : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
        ((2 : ℂ) + (t : ℂ) * I) ^ 4)) := i32.add (i1.const_mul 3)
  rw [integral_const_mul, integral_sub i321 i0, integral_add i32 (i1.const_mul 3),
    integral_sub i3 (i2.const_mul 3), integral_const_mul, integral_const_mul,
    integral_cpow_div_pow_four hy3, integral_cpow_div_pow_four hy2,
    integral_cpow_div_pow_four hy1, integral_cpow_div_pow_four hy]
  rw [Real.log_mul hy.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hy.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hy.ne' (Real.exp_pos _).ne', Real.log_exp]
  simp only [perronWeight3, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-! ### 3. Fubini Interchange on `Re s = 2` -/

/-- Vertical-line Mellin representation on `Re s = 2` for the `perronWeight3`-smoothed von Mangoldt
sum. -/
public theorem tsum_perronWeight3_eq_vertical_integral {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * perronWeight3 η (x / (n : ℝ)) : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) *
          boxcarKernel η ((2 : ℂ) + (t : ℂ) * I) *
          (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) := by
  have hx0 : 0 < x := by linarith
  let F : ℕ → ℝ → ℂ := fun n t ↦
    if n = 0 then 0
    else (ArithmeticFunction.vonMangoldt n : ℂ) *
      (((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) / ((2 : ℂ) + (t : ℂ) * I) *
      boxcarKernel η ((2 : ℂ) + (t : ℂ) * I)
  set C_ker : ℝ := x ^ 2 * ((Real.exp (2 * η) + 1) / η) ^ 3
  have hnorm_le : ∀ (n : ℕ) (t : ℝ),
      ‖F n t‖ ≤ (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) * C_ker * (1 + t ^ 2)⁻¹ := by
    intro n t
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hxn_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
      set s : ℂ := (2 : ℂ) + (t : ℂ) * I
      have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
      have hs_re : s.re = 2 := by simp [s]
      have hnsq : ‖s‖ ^ 2 = 4 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
      have h4 : 1 + t ^ 2 ≤ ‖s‖ ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hnsq]; nlinarith [sq_nonneg t]
      have hker := norm_boxcarKernel_le_div hη hs0
      rw [hs_re] at hker
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_cpow_ofReal_pos hxn_pos, hs_re,
        Real.rpow_two, div_pow]
      calc ArithmeticFunction.vonMangoldt n * (x ^ 2 / (n : ℝ) ^ 2) / ‖s‖ * ‖boxcarKernel η s‖
          ≤ ArithmeticFunction.vonMangoldt n * (x ^ 2 / (n : ℝ) ^ 2) / ‖s‖ *
              ((Real.exp (η * 2) + 1) / (η * ‖s‖)) ^ 3 := by
            gcongr
        _ = (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) * C_ker * (‖s‖ ^ 4)⁻¹ := by
            simp only [C_ker]; rw [mul_comm η 2]; field_simp [norm_ne_zero_iff.mpr hs0, hn_pos.ne',
              hη.ne']
        _ ≤ (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) * C_ker * (1 + t ^ 2)⁻¹ := by
            gcongr
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have hcont : Continuous (F n) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hxn_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
        have h1 : F n = fun t : ℝ ↦
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              Complex.exp ((Real.log (x / (n : ℝ)) : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) /
              ((2 : ℂ) + (t : ℂ) * I) * boxcarKernel η ((2 : ℂ) + (t : ℂ) * I) := by
          funext t
          simp only [F, hn, ↓reduceIte,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxn_pos.ne'),
            ← Complex.ofReal_log hxn_pos.le]
        rw [h1]
        have hker_cont : Continuous (fun t : ℝ ↦ boxcarKernel η ((2 : ℂ) + (t : ℂ) * I)) :=
          (differentiable_boxcarKernel hη).continuous.comp (by fun_prop)
        refine (((continuous_const.mul (by fun_prop)).div (by fun_prop) fun t ↦ by
          intro h; have := congrArg Complex.re h; simp at this).mul hker_cont)
      exact (integrable_inv_one_add_sq.const_mul
        ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) * C_ker)).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ by
          simpa [mul_assoc] using hnorm_le n t)
  have hΛ_sum : Summable (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
    have hs := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
    refine hs.congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.cpow_ofNat, norm_pow,
        Complex.norm_natCast]
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hΛ_sum.mul_right C_ker).mul_right (∫ t : ℝ, (1 + t ^ 2)⁻¹))
    calc ∫ t : ℝ, ‖F n t‖
        ≤ ∫ t : ℝ, (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) * C_ker * (1 + t ^ 2)⁻¹ :=
          integral_mono (hF_int n).norm
            (integrable_inv_one_add_sq.const_mul _) (hnorm_le n)
      _ = (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) * C_ker *
            ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_const_mul _ _
  have hswap := (hasSum_integral_of_summable_integral_norm hF_int hsum_norm).tsum_eq
  have hpt_tsum : ∀ t : ℝ, (∑' n : ℕ, F n t) =
      (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) *
        boxcarKernel η ((2 : ℂ) + (t : ℂ) * I) *
        (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) := by
    intro t
    set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hs1 : 1 < s.re := by simp [s]
    have hL : -logDeriv riemannZeta s =
        ∑' n : ℕ, LSeries.term (↗ArithmeticFunction.vonMangoldt) s n := by
      rw [← LSeries, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1,
        logDeriv_apply, neg_div]
    rw [hL, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [F, LSeries.term]
    · simp only [F, LSeries.term, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hxn_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
      have hcpow : ((x / (n : ℝ) : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxn_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          ← Complex.ofReal_log hxn_pos.le, ← Complex.ofReal_log hx0.le,
          show Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) by
            rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le],
          Real.log_div hx0.ne' hn_pos.ne', Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      rw [hcpow]
      ring
  have hterm_int : ∀ n : ℕ, ∫ t : ℝ, F n t =
      (2 * (Real.pi : ℂ)) *
        ((ArithmeticFunction.vonMangoldt n * perronWeight3 η (x / (n : ℝ)) : ℝ) : ℂ) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hxn_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
      have hfeq : F n = fun t : ℝ ↦
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            (((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) *
              boxcarKernel η ((2 : ℂ) + (t : ℂ) * I)) := by
        funext t; simp only [F, hn, ↓reduceIte]; ring
      rw [hfeq, integral_const_mul, integral_cpow_div_mul_boxcarKernel hη hxn_pos]
      push_cast; ring
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero]
  simp_rw [hpt_tsum] at hswap
  simp_rw [hterm_int] at hswap
  rw [tsum_mul_left, ← Complex.ofReal_tsum] at hswap
  rw [← hswap, inv_mul_cancel_left₀ h2pi_ne]


/-! ### 4. Bounds on `-logDeriv riemannZeta` on `Re s = -1` and at `s = 0` -/

/-- `Gammaℝ s` is nonzero away from the nonpositive even integers `-(2 * n)`. -/
public theorem Gammaℝ_ne_zero_of_ne_neg_two_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    Gammaℝ s ≠ 0 := by
  rw [Gammaℝ_def]
  refine mul_ne_zero (by simp [Real.pi_ne_zero]) (Gamma_ne_zero fun m hm ↦ hs m ?_)
  linear_combination 2 * hm

/-- `Gammaℝ` is complex differentiable at every `s` away from the nonpositive even integers. -/
public theorem differentiableAt_Gammaℝ_of_ne_neg_two_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    DifferentiableAt ℂ Gammaℝ s := by
  have hh : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m hm ↦ hs m (by linear_combination 2 * hm)
  rw [show Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) from funext Gammaℝ_def]
  have hp := (((hasDerivAt_id' s).neg.div_const 2).const_cpow
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
  exact hp.mul ((differentiableAt_Gamma _ hh).comp s (by fun_prop))

/-- `riemannZeta s ≠ 0` whenever `Re s ≤ 0` and `s` avoids the trivial zeros `-(2 * n)`. -/
public theorem riemannZeta_ne_zero_of_re_le_zero {s : ℂ} (hre : s.re ≤ 0)
    (hnp : ∀ n : ℕ, s ≠ -(2 * n)) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by intro h; rw [h, one_re] at hre; linarith
  have hξ_ne : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
    TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_re_nonpos hre
  intro hζ
  rw [zetaEntireCompletion_eq_mul_riemannZeta hnp hs1, hζ, mul_zero] at hξ_ne
  exact hξ_ne rfl

/-- `riemannZeta s ≠ 0` on the closed vertical strip `-1 ≤ Re s ≤ 0`. -/
public theorem riemannZeta_ne_zero_of_neg_one_le_re_le_zero {s : ℂ}
    (hlo : -1 ≤ s.re) (hhi : s.re ≤ 0) :
    riemannZeta s ≠ 0 := by
  by_cases hs0 : s = 0
  · subst hs0; rw [riemannZeta_zero]; norm_num
  · refine riemannZeta_ne_zero_of_re_le_zero hhi fun n hn ↦ ?_
    cases n with
    | zero => simp only [Nat.cast_zero, mul_zero, neg_zero] at hn; exact hs0 hn
    | succ m =>
      have := congrArg Complex.re hn
      simp at this
      linarith

private lemma neg_logDeriv_riemannZeta_one_sub {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(2 * n)) (h1s : ∀ n : ℕ, 1 - s ≠ -(2 * n))
    (hs1 : s ≠ 1) (hζs : riemannZeta s ≠ 0) (hζ1s : riemannZeta (1 - s) ≠ 0) :
    -logDeriv riemannZeta s =
      logDeriv riemannZeta (1 - s) - (Real.log Real.pi : ℂ) +
        digamma (s / 2) / 2 + digamma ((1 - s) / 2) / 2 := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have h1s1 : 1 - s ≠ 1 := by intro h; exact hs0 (by linear_combination -h)
  have h1s0 : 1 - s ≠ 0 := by intro h; exact hs1 (by linear_combination -h)
  have hlog_sub : logDeriv TauCeti.LFunctions.zetaEntireCompletion (1 - s) =
      -logDeriv TauCeti.LFunctions.zetaEntireCompletion s := by
    have h1w : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1 : ℂ) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
    have hcomp : HasDerivAt (fun w : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (1 - w))
        (deriv TauCeti.LFunctions.zetaEntireCompletion (1 - s) * (-1)) s :=
      (TauCeti.LFunctions.differentiable_zetaEntireCompletion (1 - s)).hasDerivAt.comp s h1w
    have hfun : (fun w : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (1 - w)) =
        TauCeti.LFunctions.zetaEntireCompletion :=
      funext TauCeti.LFunctions.zetaEntireCompletion_one_sub
    rw [hfun] at hcomp
    have hd := hcomp.deriv
    rw [logDeriv_apply, logDeriv_apply, TauCeti.LFunctions.zetaEntireCompletion_one_sub, hd]
    ring
  have hexpand : ∀ z : ℂ, (∀ n : ℕ, z ≠ -(2 * n)) → z ≠ 1 → riemannZeta z ≠ 0 →
      logDeriv TauCeti.LFunctions.zetaEntireCompletion z =
        z⁻¹ + (z - 1)⁻¹ + logDeriv Gammaℝ z + logDeriv riemannZeta z := by
    intro z hz hz1 hζz
    have hz0 : z ≠ 0 := by simpa using hz 0
    have hGz : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_ne_neg_two_mul hz
    have hdiffG : DifferentiableAt ℂ Gammaℝ z := differentiableAt_Gammaℝ_of_ne_neg_two_mul hz
    have hdiffζ : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz1
    have hfeq : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 z]
        fun w : ℂ ↦ w * (w - 1) * Gammaℝ w * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hz0, isOpen_ne.mem_nhds hz1,
        hdiffG.continuousAt.eventually_ne hGz] with w hw0 hw1 hwG
      rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hw0 hw1, riemannZeta_def_of_ne_zero hw0,
        mul_assoc (w * (w - 1)), mul_div_cancel₀ _ hwG]
    rw [(logDeriv_congr_nhds hfeq).eq_of_nhds,
      logDeriv_fun_mul (f := fun w : ℂ ↦ w * (w - 1) * Gammaℝ w) (g := riemannZeta) z
        (mul_ne_zero (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) hGz) hζz
        (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hdiffG)) hdiffζ,
      logDeriv_fun_mul (f := fun w : ℂ ↦ w * (w - 1)) (g := Gammaℝ) z
        (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) hGz
        (differentiableAt_id.mul (differentiableAt_id.sub_const 1)) hdiffG,
      logDeriv_fun_mul (f := fun w : ℂ ↦ w) (g := fun w : ℂ ↦ w - 1) z
        hz0 (sub_ne_zero.mpr hz1) differentiableAt_id (differentiableAt_id.sub_const 1)]
    have hid : logDeriv (fun w : ℂ ↦ w) z = z⁻¹ := by rw [logDeriv_apply, deriv_id'', one_div]
    have hsub : logDeriv (fun w : ℂ ↦ w - 1) z = (z - 1)⁻¹ := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
    rw [hid, hsub]
  rw [hexpand (1 - s) h1s h1s1 hζ1s, hexpand s hs hs1 hζs,
    Complex.logDeriv_Gammaℝ hs, Complex.logDeriv_Gammaℝ h1s] at hlog_sub
  have hc1 : (1 - s)⁻¹ + (s - 1)⁻¹ = 0 := by
    have : (1 - s)⁻¹ = -(s - 1)⁻¹ := by rw [← inv_neg, neg_sub]
    rw [this, neg_add_cancel]
  have hc2 : (1 - s - 1)⁻¹ + s⁻¹ = 0 := by
    have : 1 - s - 1 = -s := by ring
    rw [this, inv_neg, neg_add_cancel]
  linear_combination -hlog_sub + hc1 + hc2

/-- Logarithmic upper bound `‖-ζ'/ζ(-1 + it)‖ ≤ 16 + log (|t| + 2)` on the vertical line
`Re s = -1`. -/
public theorem norm_neg_logDeriv_riemannZeta_neg_one_le (t : ℝ) :
    ‖-logDeriv riemannZeta ((-1 : ℂ) + (t : ℂ) * I)‖ ≤ 16 + Real.log (|t| + 2) := by
  set s : ℂ := (-1 : ℂ) + (t : ℂ) * I
  have hs_re : s.re = -1 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have h1s_re : (1 - s).re = 2 := by simp [s]; norm_num
  have hs_np : ∀ n : ℕ, s ≠ -(2 * n) := by
    intro n hn
    have hre : (-1 : ℝ) = -(2 * (n : ℝ)) := by simpa [hs_re] using congrArg Complex.re hn
    have : 2 * n = 1 := by exact_mod_cast (by linarith : (2 * (n : ℝ) : ℝ) = 1)
    omega
  have h1s_np : ∀ n : ℕ, 1 - s ≠ -(2 * n) := by
    intro n hn
    have hre : (2 : ℝ) = -(2 * (n : ℝ)) := by simpa [h1s_re] using congrArg Complex.re hn
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hs_re, one_re] at this; norm_num at this
  have hζs : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_neg_one_le_re_le_zero (by linarith) (by linarith)
  have hζ1s : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
  rw [neg_logDeriv_riemannZeta_one_sub hs_np h1s_np hs1 hζs hζ1s]
  have h2_bd : ‖logDeriv riemannZeta (1 - s)‖ ≤ 1 := by
    rw [← norm_neg]
    have h1 := norm_neg_logDeriv_riemannZeta_le_of_two_le_re (s := 1 - s) (by linarith)
    have h2 := re_neg_logDeriv_riemannZeta_lt_inv_sub_one (σ := 2) (by norm_num) (by norm_num)
    rw [neg_re] at h1
    norm_num at h2
    linarith
  have hdig1 : ‖digamma ((1 - s) / 2)‖ ≤ 5 + Real.log (|t| + 2) + Real.pi := by
    set w : ℂ := (1 - s) / 2
    have hw_re : w.re = 1 := by simp [w, s]
    have hw_im : w.im = -t / 2 := by simp [w, s]
    have hw_ge1 : 1 ≤ ‖w‖ := by
      have := Complex.abs_re_le_norm w; rw [hw_re, abs_one] at this; exact this
    have hw_le : ‖w‖ ≤ |t| + 2 := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ = 1 + |t| / 2 := by rw [hw_re, hw_im, abs_one, abs_div, abs_neg, abs_two]
        _ ≤ |t| + 2 := by linarith [abs_nonneg t]
    have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Complex.abs_arg_le_pi_div_two_iff]
      linarith
    have hsec := @Complex.norm_digamma_sub_log_le_of_abs_arg_le w (Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos]) harg
    rw [Real.cos_pi_div_two] at hsec
    have hsec' : ‖digamma w - Complex.log w‖ ≤ 5 := by
      refine hsec.trans ?_
      have : (1 + 4 / (1 - (0 : ℝ)) ^ 2) / ‖w‖ = 5 / ‖w‖ := by norm_num
      rw [this, div_le_iff₀ (by linarith)]; linarith
    have hlogw : ‖Complex.log w‖ ≤ Real.log (|t| + 2) + Real.pi := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
      rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hw_ge1)] at h1
      have h2 : Real.log ‖w‖ ≤ Real.log (|t| + 2) := Real.log_le_log (by linarith) hw_le
      linarith [Complex.abs_arg_le_pi w]
    calc ‖digamma w‖ = ‖(digamma w - Complex.log w) + Complex.log w‖ := by ring_nf
      _ ≤ ‖digamma w - Complex.log w‖ + ‖Complex.log w‖ := norm_add_le _ _
      _ ≤ 5 + (Real.log (|t| + 2) + Real.pi) := by linarith
      _ = 5 + Real.log (|t| + 2) + Real.pi := by ring
  have hdig2 : ‖digamma (s / 2)‖ ≤ 12 + Real.log (|t| + 2) + Real.pi := by
    set w : ℂ := s / 2 + 1
    have hw_re : w.re = 1 / 2 := by simp [w, s]; norm_num
    have hw_im : w.im = t / 2 := by simp [w, s]
    have hw_ge : (1 / 2 : ℝ) ≤ ‖w‖ := by
      have := Complex.abs_re_le_norm w; rw [hw_re, abs_of_pos (by norm_num)] at this; exact this
    have hw_le : ‖w‖ ≤ |t| + 2 := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ = 1 / 2 + |t| / 2 := by rw [hw_re, hw_im, abs_of_pos (by norm_num), abs_div, abs_two]
        _ ≤ |t| + 2 := by linarith [abs_nonneg t]
    have hs2_np : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m hm ↦ hs_np m (by linear_combination 2 * hm)
    have hshift : digamma (s / 2) = digamma w - (s / 2)⁻¹ := by
      have h := digamma_apply_add_one (s / 2) hs2_np
      linear_combination -h
    have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Complex.abs_arg_le_pi_div_two_iff]
      linarith
    have hsec := @Complex.norm_digamma_sub_log_le_of_abs_arg_le w (Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos]) harg
    rw [Real.cos_pi_div_two] at hsec
    have hsec' : ‖digamma w - Complex.log w‖ ≤ 10 := by
      refine hsec.trans ?_
      have : (1 + 4 / (1 - (0 : ℝ)) ^ 2) / ‖w‖ = 5 / ‖w‖ := by norm_num
      rw [this, div_le_iff₀ (by linarith)]; linarith
    have hlogw : ‖Complex.log w‖ ≤ Real.log (|t| + 2) + Real.pi := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
      rw [Complex.log_re, Complex.log_im] at h1
      have habs_log : |Real.log ‖w‖| ≤ Real.log (|t| + 2) := by
        rw [abs_le]
        constructor
        · have hlow : Real.log (1 / 2 : ℝ) ≤ Real.log ‖w‖ :=
            Real.log_le_log (by norm_num) hw_ge
          have h2le : Real.log 2 ≤ Real.log (|t| + 2) :=
            Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
          rw [one_div, Real.log_inv] at hlow
          linarith
        · exact Real.log_le_log (by linarith) hw_le
      linarith [Complex.abs_arg_le_pi w]
    have hinv : ‖(s / 2)⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have hs2_ge : (1 / 2 : ℝ) ≤ ‖s / 2‖ := by
        have := Complex.abs_re_le_norm (s / 2)
        have hre2 : (s / 2).re = -(1 / 2) := by simp [s]; norm_num
        rw [hre2, abs_neg, abs_of_pos (by norm_num)] at this; exact this
      rw [norm_div, Complex.norm_two] at hs2_ge ⊢
      exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
    rw [hshift]
    calc ‖digamma w - (s / 2)⁻¹‖
        = ‖(digamma w - Complex.log w) + Complex.log w - (s / 2)⁻¹‖ := by ring_nf
      _ ≤ ‖(digamma w - Complex.log w) + Complex.log w‖ + ‖(s / 2)⁻¹‖ := norm_sub_le _ _
      _ ≤ ‖digamma w - Complex.log w‖ + ‖Complex.log w‖ + ‖(s / 2)⁻¹‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ 10 + (Real.log (|t| + 2) + Real.pi) + 2 := by linarith
      _ = 12 + Real.log (|t| + 2) + Real.pi := by ring
  have hlogpi : ‖(Real.log Real.pi : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    have h1 : Real.pi ≤ Real.exp 2 := by
      have he := Real.exp_one_gt_d9
      have hpi := Real.pi_lt_d20
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.log_le_iff_le_exp Real.pi_pos).mpr h1
  have hpi_lt := Real.pi_lt_d20
  calc ‖logDeriv riemannZeta (1 - s) - (Real.log Real.pi : ℂ) +
          digamma (s / 2) / 2 + digamma ((1 - s) / 2) / 2‖
      ≤ ‖logDeriv riemannZeta (1 - s) - (Real.log Real.pi : ℂ) + digamma (s / 2) / 2‖ +
          ‖digamma ((1 - s) / 2) / 2‖ := norm_add_le _ _
    _ ≤ ‖logDeriv riemannZeta (1 - s) - (Real.log Real.pi : ℂ)‖ + ‖digamma (s / 2) / 2‖ +
          ‖digamma ((1 - s) / 2) / 2‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖logDeriv riemannZeta (1 - s)‖ + ‖(Real.log Real.pi : ℂ)‖ +
          ‖digamma (s / 2)‖ / 2 + ‖digamma ((1 - s) / 2)‖ / 2 := by
        simp only [norm_div, Complex.norm_two]
        gcongr; exact norm_sub_le _ _
    _ ≤ 1 + 2 + (12 + Real.log (|t| + 2) + Real.pi) / 2 +
          (5 + Real.log (|t| + 2) + Real.pi) / 2 := by linarith
    _ ≤ 16 + Real.log (|t| + 2) := by linarith

/-- Explicit bound `‖-ζ'/ζ(0)‖ ≤ 12` at `s = 0`. -/
public theorem norm_neg_logDeriv_riemannZeta_zero_le :
    ‖-logDeriv riemannZeta 0‖ ≤ 12 := by
  let h : ℂ → ℂ := Function.update (fun z ↦ (z - 1) * riemannZeta z) 1 1
  have hh_diff : Differentiable ℂ h := by
    intro z
    rcases ne_or_eq z 1 with hz | rfl
    · have heq : h =ᶠ[𝓝 z] fun w ↦ (w - 1) * riemannZeta w := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        exact Function.update_of_ne hw _ _
      exact ((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq heq
    · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        ?_ ?_).differentiableAt
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have heq : h =ᶠ[𝓝 w] fun u ↦ (u - 1) * riemannZeta u := by
          filter_upwards [isOpen_ne.mem_nhds hw] with u hu
          exact Function.update_of_ne hu _ _
        exact ((differentiableAt_id.sub_const 1).mul
          (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq heq
      · simpa only [h, continuousAt_update_same] using riemannZeta_residue_one
  have hd_ball : DiffContOnCl ℂ h (ball (1 : ℂ) (1 / 2)) :=
    ⟨hh_diff.differentiableOn, hh_diff.continuous.continuousOn⟩
  have hC : ∀ z ∈ sphere (1 : ℂ) (1 / 2), ‖h z‖ ≤ 3 := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have hz1 : z ≠ 1 := by intro h0; subst h0; simp at hz
    have hre : (1 / 2 : ℝ) ≤ z.re := by
      have := (abs_le.mp (Complex.abs_re_le_norm (z - 1))).1
      simp only [sub_re, one_re, hz] at this; linarith
    have hnorm : ‖z‖ ≤ 3 / 2 := by
      have := norm_add_le (z - 1) 1
      simp only [sub_add_cancel, hz, norm_one] at this; linarith
    have hbd := norm_riemannZeta_le_of_re_pos (by linarith) hz1
    rw [show h z = (z - 1) * riemannZeta z from Function.update_of_ne hz1 _ _, norm_mul]
    calc ‖z - 1‖ * ‖riemannZeta z‖
        ≤ ‖z - 1‖ * (‖z‖ / ‖z - 1‖ + ‖z‖ / z.re) :=
          mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
      _ = ‖z‖ + ‖z - 1‖ * ‖z‖ / z.re := by
          have hne : ‖z - 1‖ ≠ 0 := by linarith
          field_simp [hne]
      _ ≤ 3 / 2 + (1 / 2) * (3 / 2) / (1 / 2) := by
          rw [hz]
          have hq : (1 / 2 : ℝ) * ‖z‖ / z.re ≤ (1 / 2) * (3 / 2) / (1 / 2) :=
            div_le_div₀ (by positivity) (by nlinarith) (by norm_num) hre
          linarith
      _ = 3 := by norm_num
  have hdh1 : ‖deriv h 1‖ ≤ 6 := by
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hd_ball hC
    linarith
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 3)⁻¹
  let s : ℕ → ℂ := fun n ↦ -((t n : ℝ) : ℂ)
  have ht_tend : Tendsto t atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hs_tend : Tendsto s atTop (𝓝 (0 : ℂ)) := by
    simpa [s] using (Complex.continuous_ofReal.tendsto 0).comp ht_tend |>.neg
  have heq_seq : ∀ n : ℕ, logDeriv riemannZeta (s n) =
      -logDeriv h (1 - s n) + Complex.log (2 * (Real.pi : ℂ)) -
        digamma (s n + 1) + (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * s n / 2) := by
    intro n
    have ht_pos : 0 < t n := inv_pos.mpr (by positivity)
    have ht_le : t n ≤ 1 / 3 := by
      have : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      simpa [t] using inv_anti₀ (by norm_num) this
    have hnot_int : ∀ k : ℤ, s n ≠ (k : ℂ) := by
      intro k hk
      have hre := congrArg Complex.re hk
      simp only [s, neg_re, ofReal_re, intCast_re] at hre
      have hlt0 : (k : ℝ) < 0 := by linarith
      have hgt1 : (-1 : ℝ) < (k : ℝ) := by linarith
      have hk0 : k < 0 := by exact_mod_cast hlt0
      have hk1 : -1 < k := by exact_mod_cast hgt1
      omega
    have hζs : riemannZeta (s n) ≠ 0 :=
      riemannZeta_ne_zero_of_neg_one_le_re_le_zero (by simp [s]; linarith) (by simp [s]; linarith)
    have hfe := logDeriv_riemannZeta_one_sub hnot_int hζs
    have h1s_re : 1 < (1 - s n).re := by simp [s]; linarith
    have h1s_ne1 : 1 - s n ≠ 1 := by intro h0; rw [h0, one_re] at h1s_re; linarith
    have hζ1s : riemannZeta (1 - s n) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s_re.le
    have hh_ev : h =ᶠ[𝓝 (1 - s n)] fun w ↦ (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds h1s_ne1] with w hw
      exact Function.update_of_ne hw _ _
    have hlogh : logDeriv h (1 - s n) = ((1 - s n) - 1)⁻¹ + logDeriv riemannZeta (1 - s n) := by
      rw [(logDeriv_congr_nhds hh_ev).eq_of_nhds,
        logDeriv_fun_mul (f := fun w ↦ w - 1) (g := riemannZeta) (1 - s n)
          (sub_ne_zero.mpr h1s_ne1) hζ1s
          (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta h1s_ne1)]
      have : logDeriv (fun w : ℂ ↦ w - 1) (1 - s n) = ((1 - s n) - 1)⁻¹ := by
        rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
      rw [this]
    have hdig : digamma (s n + 1) = digamma (s n) + (s n)⁻¹ :=
      digamma_apply_add_one (s n) fun m hm ↦ hnot_int (-m) (by simpa using hm)
    have hinv_cancel : ((1 - s n) - 1)⁻¹ = -(s n)⁻¹ := by
      rw [show (1 - s n) - 1 = -s n by ring, inv_neg]
    rw [hinv_cancel] at hlogh
    linear_combination hfe + hlogh + hdig
  have hζ_an0 : AnalyticAt ℂ riemannZeta 0 := by
    have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
      fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hd.analyticAt (isOpen_ne.mem_nhds zero_ne_one)
  have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hlhs : Tendsto (fun n ↦ logDeriv riemannZeta (s n)) atTop (𝓝 (logDeriv riemannZeta 0)) :=
    (AnalyticAt.logDeriv hζ_an0 hζ0).continuousAt.tendsto.comp hs_tend
  have hh1_ne : h 1 ≠ 0 := by simp [h]
  have hlogh_tend : Tendsto (fun n ↦ logDeriv h (1 - s n)) atTop (𝓝 (deriv h 1)) := by
    have h1 : Tendsto (fun n ↦ 1 - s n) atTop (𝓝 (1 : ℂ)) := by
      simpa using tendsto_const_nhds.sub hs_tend
    have h2 := (AnalyticAt.logDeriv
      (hh_diff.analyticAt 1) hh1_ne).continuousAt.tendsto.comp h1
    have h3 : logDeriv h 1 = deriv h 1 := by simp [logDeriv_apply, h]
    simpa [Function.comp_def, h3] using h2
  have hdig_tend : Tendsto (fun n ↦ digamma (s n + 1)) atTop (𝓝 (digamma 1)) := by
    have h1 : Tendsto (fun n ↦ s n + 1) atTop (𝓝 (1 : ℂ)) := by
      simpa using hs_tend.add tendsto_const_nhds
    have hG_an : AnalyticAt ℂ Gamma 1 := by
      have hd : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := fun z hz ↦
        (differentiableAt_Gamma z fun m hm ↦ by
          have := congrArg Complex.re hm; simp at this
          have hz' : 0 < z.re := hz
          linarith [Nat.cast_nonneg (α := ℝ) m, hz']).differentiableWithinAt
      exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
    have hG1 : Gamma 1 ≠ 0 := by simp
    have hc : ContinuousAt digamma 1 := by
      rw [digamma_def]
      exact (AnalyticAt.logDeriv hG_an hG1).continuousAt
    exact hc.tendsto.comp h1
  have htan_tend : Tendsto (fun n ↦
      (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * s n / 2)) atTop (𝓝 0) := by
    have harg : Tendsto (fun n ↦ (Real.pi : ℂ) * s n / 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hs_tend).div_const 2
    have hct : ContinuousAt Complex.tan 0 :=
      Complex.continuousAt_tan.mpr (by simp [Complex.cos_zero])
    simpa [Complex.tan_zero] using tendsto_const_nhds.mul (hct.tendsto.comp harg)
  have hrhs : Tendsto (fun n ↦ logDeriv riemannZeta (s n)) atTop
      (𝓝 (-deriv h 1 + Complex.log (2 * (Real.pi : ℂ)) - digamma 1)) := by
    have hconst : Tendsto (fun _ : ℕ ↦ Complex.log (2 * (Real.pi : ℂ))) atTop
        (𝓝 (Complex.log (2 * (Real.pi : ℂ)))) := tendsto_const_nhds
    have hlim := (((hlogh_tend.neg.add hconst).sub hdig_tend).add htan_tend)
    simp only [add_zero] at hlim
    exact hlim.congr fun n ↦ (heq_seq n).symm
  have heq0 : logDeriv riemannZeta 0 =
      -deriv h 1 + Complex.log (2 * (Real.pi : ℂ)) - digamma 1 :=
    tendsto_nhds_unique hlhs hrhs
  have hlog2pi : ‖Complex.log (2 * (Real.pi : ℂ))‖ ≤ 2 := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h2pi_pos.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    have hle : 2 * Real.pi ≤ Real.exp 2 := by
      have hpi := Real.pi_lt_d2
      have he := Real.exp_one_gt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.log_le_iff_le_exp h2pi_pos).mpr hle
  have hdig1 : ‖digamma 1‖ ≤ 1 := by
    simpa using Complex.norm_digamma_ofReal_sub_log_le zero_lt_one
  rw [norm_neg, heq0]
  calc ‖-deriv h 1 + Complex.log (2 * (Real.pi : ℂ)) - digamma 1‖
      ≤ ‖-deriv h 1 + Complex.log (2 * (Real.pi : ℂ))‖ + ‖digamma 1‖ := norm_sub_le _ _
    _ ≤ ‖-deriv h 1‖ + ‖Complex.log (2 * (Real.pi : ℂ))‖ + ‖digamma 1‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ 6 + 2 + 1 := by rw [norm_neg]; linarith
    _ ≤ 12 := by norm_num

private lemma deriv_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
  have hs' : conj s ≠ 1 := fun h ↦ hs (by simpa using congrArg (starRingEnd ℂ) h)
  have hd : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs).hasDerivAt
  have hd_conj : HasDerivAt riemannZeta (conj (deriv riemannZeta s)) (conj s) := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
    have hlim : Tendsto (fun t : ℂ ↦ conj ((conj t)⁻¹ * (riemannZeta (s + conj t) - riemannZeta s)))
        (𝓝[≠] 0) (𝓝 (conj (deriv riemannZeta s))) := by
      have hconj_t : Tendsto (fun t : ℂ ↦ conj t) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : ContinuousAt (fun t : ℂ ↦ conj t) 0 := Complex.continuous_conj.continuousAt
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simpa using ht
      have h1 : Tendsto (fun t : ℂ ↦ (conj t)⁻¹ * (riemannZeta (s + conj t) - riemannZeta s))
          (𝓝[≠] 0) (𝓝 (deriv riemannZeta s)) := by
        simpa [Function.comp_def, smul_eq_mul] using hd.comp hconj_t
      exact (Complex.continuous_conj.tendsto _).comp h1
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, RingHomCompTriple.comp_apply,
      RingHom.id_apply, ← riemannZeta_conj, map_add]
  exact hd_conj.deriv

/-- Conjugation symmetry `‖-ζ'/ζ(conj s)‖ = ‖-ζ'/ζ(s)‖` away from `s = 1`. -/
public theorem norm_neg_logDeriv_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    ‖-logDeriv riemannZeta (conj s)‖ = ‖-logDeriv riemannZeta s‖ := by
  rw [norm_neg, norm_neg, logDeriv_apply, logDeriv_apply, deriv_riemannZeta_conj hs,
    riemannZeta_conj, ← map_div₀, Complex.norm_conj]

end Complex
