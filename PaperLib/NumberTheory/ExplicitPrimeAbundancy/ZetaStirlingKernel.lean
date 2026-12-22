module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSmoothedShift

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Stirling Bounds and Log-Gamma Remainder Kernel

This module collects the elementary analytic, integral, summation, and explicit Stirling bounds
used by the first-order smoothed approximate functional equation (`ZetaApproxEq`) and the
horizontal zero-free line verification (`ZetaHorizontalLine`):

1. **Elementary analytic & integral helpers**: `-z.im * z.arg - z.re ≤ -(π / 2) * |z.im|`,
   quadratic remainder bounds for `exp` and `log (1 + u)`, uniform linear lower bound on `sin`,
   exact improper Gamma/tail integrals, and harmonic/power tail summation bounds.
2. **Explicit Stirling bounds**: upper and lower bounds for `‖Γ(1/4 + i y)‖`, together with
   holomorphy, small-`|v|`, large-`|v|`, shifted-line, and strip-growth bounds for the normalized
   log-Gamma remainder `gammaLogRem`, linear phase `linPhase`, and remainder `errKernel`.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ExplicitPrimeAbundancy

public section

/-! ### 1. Elementary analytic, trigonometric, integral, and summation bounds -/

/-- For every `z : ℂ` with `0 < z.re`, `-z.im * z.arg - z.re ≤ -(π / 2) * |z.im|`. -/
theorem neg_im_mul_arg_sub_re_le {z : ℂ} (hz : 0 < z.re) :
    -z.im * z.arg - z.re ≤ -(π / 2) * |z.im| := by
  have haux : ∀ w : ℂ, 0 < w.re → 0 < w.im → -w.im * w.arg - w.re ≤ -(π / 2) * w.im := by
    intro w hre him
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hre
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have harg_le : w.arg ≤ π / 2 := (le_abs_self _).trans
      (Complex.abs_arg_le_pi_div_two_iff.mpr hre.le)
    have harg_nn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr him.le
    set φ : ℝ := π / 2 - w.arg
    have hφ_nn : 0 ≤ φ := sub_nonneg.mpr harg_le
    have hφ_le : φ ≤ π / 2 := by dsimp only [φ]; linarith
    have hf : 0 ≤ Real.sin φ - φ * Real.cos φ := by
      let f : ℝ → ℝ := fun x ↦ Real.sin x - x * Real.cos x
      have hf0 : f 0 = 0 := by simp [f]
      have hmono : MonotoneOn f (Icc 0 (π / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2)) ?_ ?_ ?_
        · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
        · exact fun x _ ↦ ((Real.hasDerivAt_sin x).sub
            ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Ioo 0 (π / 2) := by rwa [interior_Icc] at hx
          have hd : HasDerivAt f (x * Real.sin x) x := by
            have h1 := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
            convert h1 using 1
            · ext t; rfl
            · simp only [id_eq]; ring
          rw [hd.deriv]
          exact mul_nonneg hx'.1.le
            (Real.sin_nonneg_of_nonneg_of_le_pi hx'.1.le (by linarith [hx'.2, Real.pi_pos]))
      have := hmono ⟨le_rfl, (div_pos Real.pi_pos two_pos).le⟩ ⟨hφ_nn, hφ_le⟩ hφ_nn
      linarith [hf0]
    have hsin : Real.sin φ = w.re / ‖w‖ := by
      simp only [φ, Real.sin_pi_div_two_sub, Complex.cos_arg hw0]
    have hcos : Real.cos φ = w.im / ‖w‖ := by
      simp only [φ, Real.cos_pi_div_two_sub, Complex.sin_arg]
    rw [hsin, hcos] at hf
    have hmul := mul_nonneg hf hnorm.le
    have hsimp : (w.re / ‖w‖ - φ * (w.im / ‖w‖)) * ‖w‖ = w.re - (π / 2 - w.arg) * w.im := by
      simp only [φ]; field_simp [hnorm.ne']
    linarith [hsimp]
  rcases lt_trichotomy 0 z.im with him | him | him
  · rw [abs_of_pos him]; exact haux z hz him
  · rw [← him, abs_zero]; linarith
  · have hcz_re : 0 < (conj z).re := by simpa using hz
    have hcz_im : 0 < (conj z).im := by simpa using him
    have hne_pi : z.arg ≠ π := by
      have h1 := (Complex.abs_arg_le_pi_div_two_iff.mpr hz.le)
      linarith [le_abs_self z.arg, Real.pi_pos]
    have hcz_arg : (conj z).arg = -z.arg := by
      rw [Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hne_pi]
    have h := haux (conj z) hcz_re hcz_im
    rw [hcz_arg] at h
    rw [abs_of_neg him]
    simpa using h

/-- Quadratic remainder bound `‖exp z - 1 - z‖ ≤ (1 / 2) * ‖z‖ ^ 2 * exp (max 0 z.re)`. -/
theorem norm_exp_sub_one_sub_le (z : ℂ) :
    ‖Complex.exp z - 1 - z‖ ≤ (1 / 2) * ‖z‖ ^ 2 * Real.exp (max 0 z.re) := by
  let f : ℝ → ℂ := fun τ ↦
    Complex.exp ((τ : ℂ) * z) + (1 - (τ : ℂ)) * z * Complex.exp ((τ : ℂ) * z)
  let f' : ℝ → ℂ := fun τ ↦ (1 - (τ : ℂ)) * z ^ 2 * Complex.exp ((τ : ℂ) * z)
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' τ) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * z) z τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const z
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * z))
        (Complex.exp ((τ : ℂ) * z) * z) τ := h1.cexp
    have h3 : HasDerivAt (fun x : ℝ ↦ (1 - (x : ℂ)) * z) (-z) τ := by
      have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const (1 : ℂ)
      have hsub : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) - (x : ℂ)) (-1) τ := by
        convert (hasDerivAt_const τ (1 : ℂ)).sub h0 using 1
        ring
      simpa using hsub.mul_const z
    have h4 := h2.add (h3.mul h2)
    convert h4 using 1
    simp only [f']
    ring
  have hcont : Continuous f' :=
    ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hftc : ∫ τ : ℝ in (0 : ℝ)..1, f' τ = Complex.exp z - 1 - z := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1)
    simp only [f, Complex.ofReal_one, one_mul, sub_self, zero_mul, add_zero, Complex.ofReal_zero,
      sub_zero, Complex.exp_zero, mul_one] at h
    linear_combination h
  rw [← hftc]
  have hbd : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ‖f' τ‖ ≤ (1 - τ) * (‖z‖ ^ 2 * Real.exp (max 0 z.re)) := fun τ hτ ↦ by
    simp only [f', norm_mul, norm_pow, Complex.norm_exp]
    have h1 : ‖(1 : ℂ) - (τ : ℂ)‖ = 1 - τ := by
      rw [show (1 : ℂ) - (τ : ℂ) = ((1 - τ : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2)]
    have h2 : ((τ : ℂ) * z).re = τ * z.re := by simp
    have h3 : Real.exp (τ * z.re) ≤ Real.exp (max 0 z.re) := by
      refine Real.exp_le_exp.mpr ?_
      rcases le_total 0 z.re with hz | hz
      · rw [max_eq_right hz]; nlinarith [hτ.2]
      · rw [max_eq_left hz]; nlinarith [hτ.1.le]
    rw [h1, h2]
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg (sub_nonneg.mpr hτ.2) (sq_nonneg ‖z‖))]
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ (1 - τ) * (‖z‖ ^ 2 * Real.exp (max 0 z.re))) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbd) hint
  have hval : ∫ τ : ℝ in (0 : ℝ)..1, (1 - τ) * (‖z‖ ^ 2 * Real.exp (max 0 z.re)) =
      (1 / 2) * ‖z‖ ^ 2 * Real.exp (max 0 z.re) := by
    rw [intervalIntegral.integral_mul_const]
    have hlin : ∫ τ : ℝ in (0 : ℝ)..1, (1 - τ) = (1 / 2 : ℝ) := by
      have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - τ) τ :=
        fun τ _ ↦ by
          have h := (hasDerivAt_id τ).sub ((hasDerivAt_pow 2 τ).div_const 2)
          convert h using 1
          · ext x; rfl
          · simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
      norm_num
    rw [hlin]; ring
  exact hle.trans_eq hval

/-- Complex logarithm remainder bound `‖log (1 + u) - u‖ ≤ ‖u‖ ^ 2 / (2 * (1 - ‖u‖))` for
`‖u‖ < 1`. -/
theorem norm_log_one_add_sub_le {u : ℂ} (hu : ‖u‖ < 1) :
    ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 / (2 * (1 - ‖u‖)) := by
  let f : ℝ → ℂ := fun τ ↦ Complex.log (1 + (τ : ℂ) * u) - (τ : ℂ) * u
  let f' : ℝ → ℂ := fun τ ↦ -((τ : ℂ) * u ^ 2) / (1 + (τ : ℂ) * u)
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, (1 + (τ : ℂ) * u) ∈ slitPlane := fun τ hτ ↦ by
    refine Or.inl ?_
    have h1 : ‖(τ : ℂ) * u‖ ≤ ‖u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
      nlinarith [hτ.2, norm_nonneg u]
    have h2 := neg_le_abs ((τ : ℂ) * u).re
    have h3 := Complex.abs_re_le_norm ((τ : ℂ) * u)
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, 1 + (τ : ℂ) * u ≠ 0 :=
    fun τ hτ ↦ Complex.slitPlane_ne_zero (hmem τ hτ)
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' τ) τ := fun τ hτ ↦ by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * u) u τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const u
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * u) u τ := by
      have hd := (hasDerivAt_const τ (1 : ℂ)).add h1
      convert hd using 1; simp
    have h3 : HasDerivAt (fun x : ℝ ↦ Complex.log (1 + (x : ℂ) * u))
        (u / (1 + (τ : ℂ) * u)) τ := by
      have hlog := (Complex.hasDerivAt_log (hmem τ hτ)).comp τ h2
      simpa only [Function.comp_def, div_eq_mul_inv, mul_comm] using hlog
    have h4 := h3.sub h1
    convert h4 using 1
    simp only [f']
    field_simp [hne τ hτ]
    ring
  have hcont : ContinuousOn f' (Icc (0 : ℝ) 1) :=
    ((Complex.continuous_ofReal.mul continuous_const).neg.continuousOn).div
      (continuousOn_const.add (Complex.continuous_ofReal.mul continuous_const).continuousOn)
      (fun τ hτ ↦ hne τ hτ)
  have hftc : ∫ τ : ℝ in (0 : ℝ)..1, f' τ = Complex.log (1 + u) - u := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1))
    simp only [f, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.log_one, sub_zero] at h
    exact h
  rw [← hftc]
  have h1mu : 0 < 1 - ‖u‖ := sub_pos.mpr hu
  have hbd : ∀ τ ∈ Ioc (0 : ℝ) 1, ‖f' τ‖ ≤ τ * (‖u‖ ^ 2 / (1 - ‖u‖)) := fun τ hτ ↦ by
    have hden : 1 - ‖u‖ ≤ ‖1 + (τ : ℂ) * u‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-((τ : ℂ) * u))
      simp only [norm_one, sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hτ.1.le] at htri
      nlinarith [hτ.2, norm_nonneg u]
    simp only [f', norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hτ.1.le]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg ‖u‖) h1mu hden) hτ.1.le
  have hint : IntervalIntegrable (fun τ : ℝ ↦ τ * (‖u‖ ^ 2 / (1 - ‖u‖))) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbd) hint
  have hval : ∫ τ : ℝ in (0 : ℝ)..1, τ * (‖u‖ ^ 2 / (1 - ‖u‖)) = ‖u‖ ^ 2 / (2 * (1 - ‖u‖)) := by
    rw [intervalIntegral.integral_mul_const]
    have hlin : ∫ τ : ℝ in (0 : ℝ)..1, τ = (1 / 2 : ℝ) := by
      have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) τ τ := fun τ _ ↦ by
        have h := (hasDerivAt_pow 2 τ).div_const 2
        convert h using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
      norm_num
    rw [hlin]; field_simp [h1mu.ne']
  exact hle.trans_eq hval

/-- Uniform linear lower bound `2 / π * ‖a + b i‖ ≤ ‖sin (a + b i)‖` for `0 ≤ a ≤ π / 2` and
all `b : ℝ`. -/
theorem two_div_pi_mul_norm_le_norm_sin {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2) (b : ℝ) :
    (2 / π) * ‖(a : ℂ) + (b : ℂ) * I‖ ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ := by
  have hsin_a : (2 / π) * a ≤ Real.sin a := Real.mul_le_sin ha0 ha1
  have hsinh_b : |b| ≤ |Real.sinh b| := by
    rw [abs_sinh_eq_sinh_abs]
    set x : ℝ := |b|
    have hx : 0 ≤ x := abs_nonneg b
    let g : ℝ → ℝ := fun t ↦ Real.sinh t - t
    have hg0 : g 0 = 0 := by simp [g]
    have hmono : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (Real.continuous_sinh.sub continuous_id).continuousOn
      · exact fun t _ ↦ ((Real.hasDerivAt_sinh t).sub
          (hasDerivAt_id t)).differentiableAt.differentiableWithinAt
      · intro t _
        have hd : HasDerivAt g (Real.cosh t - 1) t := (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
        rw [hd.deriv]; linarith [Real.one_le_cosh t]
    have := hmono le_rfl hx hx
    linarith [hg0]
  have h2pi_le1 : 2 / π ≤ 1 := by
    rw [div_le_one Real.pi_pos]; exact Real.two_le_pi
  have h2pi_nn : 0 ≤ 2 / π := by positivity
  have hnorm_sq : ‖(a : ℂ) + (b : ℂ) * I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hsq : ((2 / π) * ‖(a : ℂ) + (b : ℂ) * I‖) ^ 2 ≤
      ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
    rw [mul_pow, hnorm_sq, sq_norm_sin_add_mul_I]
    have h1 : (2 / π) ^ 2 * a ^ 2 ≤ Real.sin a ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hsin_a 2
    have h2 : (2 / π) ^ 2 * b ^ 2 ≤ Real.sinh b ^ 2 := by
      have h21 : (2 / π) ^ 2 ≤ 1 := by nlinarith
      have h22 : b ^ 2 ≤ Real.sinh b ^ 2 := by
        rw [← sq_abs b, ← sq_abs (Real.sinh b)]
        exact pow_le_pow_left₀ (abs_nonneg b) hsinh_b 2
      nlinarith [sq_nonneg b]
    nlinarith
  nlinarith [norm_nonneg (Complex.sin ((a : ℂ) + (b : ℂ) * I)),
    mul_nonneg h2pi_nn (norm_nonneg ((a : ℂ) + (b : ℂ) * I))]

/-- Exact Gamma integral `∫ x in Ioi 0, x ^ k * exp (-c * x) = k! / c ^ (k + 1)` for `0 < c`. -/
theorem integral_pow_mul_exp_neg_Ioi {c : ℝ} (hc : 0 < c) :
    ∀ k : ℕ, ∫ x : ℝ in Ioi (0 : ℝ), x ^ k * Real.exp (-c * x) =
      (Nat.factorial k : ℝ) / c ^ (k + 1) := by
  have hint : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-c * x)) (Ioi 0) volume :=
    fun k ↦ by
      have h1 := (integrable_add_abs_pow_mul_exp_neg hc le_rfl k).integrableOn (s := Ioi 0)
      refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      have hx' : 0 < x := hx
      simp [abs_of_pos hx']
  have htend : ∀ k : ℕ,
      Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-c * x)) atTop (𝓝 0) := fun k ↦ by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop hc)
    have h2 := h1.const_mul (c ^ k)⁻¹
    simp only [mul_zero] at h2
    refine h2.congr fun x ↦ ?_
    simp only [Function.comp_def, id_eq, mul_pow]
    have hck : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
    have hexp : Real.exp (-(c * x)) = Real.exp (-c * x) := by congr 1; ring
    rw [hexp]; field_simp [hck]
  intro k
  induction k with
  | zero =>
    have hd : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-c * t) / c) (x ^ 0 * Real.exp (-c * x)) x :=
      fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
          simpa using (hasDerivAt_id x).const_mul (-c)
        have h2 := (h1.exp.neg).div_const c
        convert h2 using 1
        field_simp [hc.ne']
    have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (-c * t) / c) atTop (𝓝 0) := by
      have h := ((htend 0).neg).div_const c
      simpa using h
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (hint 0) hlim]
    simp; ring
  | succ k ih =>
    have hd : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -t ^ (k + 1) * Real.exp (-c * t) / c)
          (x ^ (k + 1) * Real.exp (-c * x) -
            ((k + 1 : ℕ) : ℝ) / c * (x ^ k * Real.exp (-c * x))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
        simpa using (hasDerivAt_id x).const_mul (-c)
      have h2 := (((hasDerivAt_pow (k + 1) x).neg).mul h1.exp).div_const c
      convert h2 using 1
      simp only [Pi.neg_apply, Nat.add_sub_cancel]
      push_cast; field_simp [hc.ne']; ring
    have hlim : Tendsto (fun t : ℝ ↦ -t ^ (k + 1) * Real.exp (-c * t) / c) atTop (𝓝 0) := by
      have h := ((htend (k + 1)).neg).div_const c
      simpa only [neg_div, neg_mul, neg_zero, zero_div] using h
    have hdiff_int : IntegrableOn (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-c * x) -
        ((k + 1 : ℕ) : ℝ) / c * (x ^ k * Real.exp (-c * x))) (Ioi 0) volume :=
      (hint (k + 1)).sub ((hint k).const_mul _)
    have hzero := integral_Ioi_of_hasDerivAt_of_tendsto' hd hdiff_int hlim
    simp only [zero_pow (Nat.succ_ne_zero k), neg_zero, zero_mul, zero_div, sub_zero] at hzero
    rw [integral_sub (hint (k + 1)) ((hint k).const_mul _), integral_const_mul, ih] at hzero
    have hfac : ((Nat.factorial (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, pow_succ]
    have hck : c ^ (k + 1) ≠ 0 := pow_ne_zero _ hc.ne'
    have hmul : ∫ x : ℝ in Ioi (0 : ℝ), x ^ (k + 1) * Real.exp (-c * x) =
        ((k + 1 : ℕ) : ℝ) / c * ((Nat.factorial k : ℝ) / c ^ (k + 1)) :=
      sub_eq_zero.mp hzero
    rw [hmul]; field_simp [hc.ne', hck]

/-- Tail exponential integral `∫ x in Ioi R, exp (-c * x) = exp (-c * R) / c` for `0 < c`. -/
theorem integral_exp_neg_Ioi_tail {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∫ x : ℝ in Ioi R, Real.exp (-c * x) = Real.exp (-c * R) / c := by
  have hd : ∀ x ∈ Ici R,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-c * t) / c) (Real.exp (-c * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have h2 := (h1.exp.neg).div_const c
    convert h2 using 1; field_simp [hc.ne']
  have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (-c * t) / c) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).neg
    simpa only [Function.comp_def, id_eq, neg_mul, neg_zero, zero_div] using h0.div_const c
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x)) (Ioi R) volume := by
    refine IntegrableOn.mono_set (t := Ioi (min 0 R)) ?_ (Ioi_subset_Ioi (min_le_right 0 R))
    have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x)) (Icc (min 0 R) 0) volume :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc
    have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x)) (Ioi 0) volume := by
      refine (integrable_exp_neg_mul_abs hc).integrableOn.congr_fun (fun x hx ↦ ?_)
        measurableSet_Ioi
      have hx' : 0 < x := hx
      simp [abs_of_pos hx']
    have hsub : Ioi (min 0 R) ⊆ Icc (min 0 R) 0 ∪ Ioi 0 := fun x hx ↦ by
      rcases le_or_gt x 0 with h | h
      · exact Or.inl ⟨hx.out.le, h⟩
      · exact Or.inr h
    exact (h1.union h2).mono_set hsub
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  ring

/-- Tail quadratic exponential integral on `(R, ∞)` for `0 < c`, `0 ≤ R`. -/
theorem integral_sq_mul_exp_neg_Ioi_tail {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    ∫ x : ℝ in Ioi R, x ^ 2 * Real.exp (-c * x) =
      (R ^ 2 / c + 2 * R / c ^ 2 + 2 / c ^ 3) * Real.exp (-c * R) := by
  let F : ℝ → ℝ := fun t ↦ -(t ^ 2 / c + 2 * t / c ^ 2 + 2 / c ^ 3) * Real.exp (-c * t)
  have hd : ∀ x ∈ Ici R, HasDerivAt F (x ^ 2 * Real.exp (-c * x)) x := fun x _ ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / c + 2 * t / c ^ 2 + 2 / c ^ 3))
        (-(2 * x / c + 2 / c ^ 2)) x := by
      have h1 := (((hasDerivAt_pow 2 x).div_const c).add
        (((hasDerivAt_id x).const_mul 2).div_const (c ^ 2))).add (hasDerivAt_const x (2 / c ^ 3))
      convert h1.neg using 1
      · ext t; simp [Pi.neg_apply, Pi.add_apply]
      · simp
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c * Real.exp (-c * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
        simpa using (hasDerivAt_id x).const_mul (-c)
      simpa [mul_comm] using h1.exp
    convert hp.mul he using 1
    field_simp [hc.ne']; ring
  have htend_k : ∀ k : ℕ, Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-c * x)) atTop (𝓝 0) :=
    fun k ↦ by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (tendsto_id.const_mul_atTop hc)
      have h2 := h1.const_mul (c ^ k)⁻¹
      simp only [mul_zero] at h2
      refine h2.congr fun x ↦ ?_
      simp only [Function.comp_def, id_eq, mul_pow]
      have hexp : Real.exp (-(c * x)) = Real.exp (-c * x) := by congr 1; ring
      rw [hexp]; field_simp [pow_ne_zero k hc.ne']
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := ((((htend_k 2).const_mul (-c⁻¹)).add
      ((htend_k 1).const_mul (-(2 / c ^ 2)))).add ((htend_k 0).const_mul (-(2 / c ^ 3))))
    simp only [mul_zero, add_zero] at h
    refine h.congr fun t ↦ ?_
    simp only [F, pow_zero, pow_one]; ring
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * x)) (Ioi R) volume := by
    have h1 := (integrable_add_abs_pow_mul_exp_neg hc le_rfl 2).integrableOn (s := Ioi R)
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx' : 0 ≤ x := le_trans hR hx.out.le
    simp [abs_of_nonneg hx']
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  simp only [F]; ring

/-! ### 2. Explicit Stirling bounds on `Γ(1/4 + i y)` and the log-Gamma remainder -/

private theorem abs_log_norm_Gamma_sub_stirling_le_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |Real.log ‖Complex.Gamma z‖ -
      ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * π) / 2)| ≤
      1 / (6 * ‖z‖) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hz)
  rw [← TauCeti.stirlingRemainder_re (Or.inl hz)]
  exact (Complex.abs_re_le_norm _).trans
    (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hz.le hz0).le

/-- Stirling lower bound `t ^ (-1/4) * exp (-(π / 4) * t) ≤ ‖Γ(1/4 + i t / 2)‖` for `180 ≤ t`. -/
theorem norm_Gamma_quarter_add_im_ge {t : ℝ} (ht : 180 ≤ t) :
    t ^ (-(1 / 4 : ℝ)) * Real.exp (-(π / 4) * t) ≤
      ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ := by
  set z : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hz_re : z.re = 1 / 4 := by simp [z]
  have hz_im : z.im = t / 2 := by simp [z]
  have harg : |z.arg| ≤ π - π / 2 := by
    have h1 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith [hz_re])
    linarith
  have hst := abs_log_norm_Gamma_sub_stirling_le_of_re_pos (z := z) (by linarith [hz_re])
  rw [hz_re, hz_im] at hst
  have hnz_lo : t / 2 ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    rw [hz_im, abs_of_pos (by linarith)] at h; exact h
  have hnz_hi : ‖z‖ ≤ t := by
    have h := norm_add_le (1 / 4 : ℂ) (((t / 2 : ℝ) : ℂ) * I)
    simp only [one_div, norm_inv, Complex.norm_ofNat, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2)] at h
    linarith
  have hlog_nz : Real.log ‖z‖ ≤ Real.log t :=
    Real.log_le_log (by linarith) hnz_hi
  have harg_le : z.arg ≤ π / 2 := (le_abs_self _).trans (by linarith)
  have herr : 1 / (6 * ‖z‖) ≤ 1 / 45 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 45)]; linarith
  have hlog2pi : 1 ≤ Real.log (2 * π) := by
    have he : Real.exp 1 ≤ 2 * π := by linarith [Real.exp_one_lt_d9, Real.two_le_pi]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr he
  have hlog_ge : -(1 / 4 : ℝ) * Real.log t - (π / 4) * t ≤ Real.log ‖Complex.Gamma z‖ := by
    have hlo := (abs_sub_le_iff.mp hst).2
    nlinarith [hlog_nz, harg_le, herr, hlog2pi]
  have hΓ_pos : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith [hz_re]))
  calc t ^ (-(1 / 4 : ℝ)) * Real.exp (-(π / 4) * t)
      = Real.exp (-(1 / 4 : ℝ) * Real.log t + (-(π / 4) * t)) := by
        rw [Real.exp_add, Real.rpow_def_of_pos (by linarith : 0 < t)]; ring_nf
    _ ≤ Real.exp (Real.log ‖Complex.Gamma z‖) := Real.exp_le_exp.mpr (by linarith)
    _ = ‖Complex.Gamma z‖ := Real.exp_log hΓ_pos

/-- Global Stirling upper bound `‖Γ(1/4 + i y)‖ ≤ 150 * exp (-(π / 2) * |y|)` for all `y : ℝ`. -/
theorem norm_Gamma_quarter_add_im_le (y : ℝ) :
    ‖Complex.Gamma ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 150 * Real.exp (-(π / 2) * |y|) := by
  have hlog2pi : Real.log (2 * π) ≤ 2 := by
    refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
    have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.pi_lt_d2, he1, he2]
  have he_half : Real.exp (1 / 2 : ℝ) ≤ 165 / 100 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hlt : Real.exp 1 ≤ (165 / 100 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rcases le_or_gt 2 |y| with hy | hy
  · set z : ℂ := (1 / 4 : ℂ) + (y : ℂ) * I
    have hz_re : z.re = 1 / 4 := by simp [z]
    have hz_im : z.im = y := by simp [z]
    have hst := abs_log_norm_Gamma_sub_stirling_le_of_re_pos (z := z) (by linarith [hz_re])
    have hnz : 2 ≤ ‖z‖ := by
      have h := Complex.abs_im_le_norm z; rw [hz_im] at h; linarith
    have hlog_nn : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (by linarith)
    have herr : 1 / (6 * ‖z‖) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have him := neg_im_mul_arg_sub_re_le (z := z) (by linarith [hz_re])
    rw [hz_re, hz_im] at hst him
    have hlog_le : Real.log ‖Complex.Gamma z‖ ≤ 2 + (-(π / 2) * |y|) := by
      have hhi := (abs_sub_le_iff.mp hst).1
      nlinarith [hlog_nn, herr, him, hlog2pi]
    have hΓ_pos : 0 < ‖Complex.Gamma z‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith [hz_re]))
    have he2 : Real.exp 2 ≤ 150 := by
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    calc ‖Complex.Gamma z‖ = Real.exp (Real.log ‖Complex.Gamma z‖) := (Real.exp_log hΓ_pos).symm
      _ ≤ Real.exp (2 + (-(π / 2) * |y|)) := Real.exp_le_exp.mpr hlog_le
      _ = Real.exp 2 * Real.exp (-(π / 2) * |y|) := Real.exp_add _ _
      _ ≤ 150 * Real.exp (-(π / 2) * |y|) :=
          mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le
  · set z : ℂ := (1 / 4 : ℂ) + (y : ℂ) * I
    set w : ℂ := z + 1
    have hz_re : z.re = 1 / 4 := by simp [z]
    have hw_re : w.re = 5 / 4 := by simp [w, z]; norm_num
    have hw_im : w.im = y := by simp [w, z]
    have hz_ne : z ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [hz_re] at this
    have hnz_lo : 1 / 4 ≤ ‖z‖ := by
      have h := Complex.abs_re_le_norm z; rw [hz_re, abs_of_pos (by norm_num)] at h; exact h
    have hnw_lo : 5 / 4 ≤ ‖w‖ := by
      have h := Complex.abs_re_le_norm w; rw [hw_re, abs_of_pos (by norm_num)] at h; exact h
    have hnw_hi : ‖w‖ ≤ Real.exp 1 := by
      have hsq : ‖w‖ ^ 2 = (5 / 4 : ℝ) ^ 2 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]; ring
      have hy2 : y ^ 2 ≤ 4 := by nlinarith [sq_abs y, abs_nonneg y]
      have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith [norm_nonneg w, hsq, hy2, he1]
    have hlog_w : Real.log ‖w‖ ≤ 1 :=
      (Real.log_le_iff_le_exp (by linarith)).mpr hnw_hi
    have hst := abs_log_norm_Gamma_sub_stirling_le_of_re_pos (z := w) (by linarith [hw_re])
    have herr : 1 / (6 * ‖w‖) ≤ 8 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 5)]; linarith
    have him := neg_im_mul_arg_sub_re_le (z := w) (by linarith [hw_re])
    rw [hw_re, hw_im] at hst him
    have hlog_le : Real.log ‖Complex.Gamma w‖ ≤ 7 / 2 + (-(π / 2) * |y|) := by
      have hhi := (abs_sub_le_iff.mp hst).1
      nlinarith [hlog_w, herr, him, hlog2pi]
    have hΓw_pos : 0 < ‖Complex.Gamma w‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith [hw_re]))
    have hrec : Complex.Gamma z = Complex.Gamma w / z := by
      have h := Complex.Gamma_add_one z hz_ne
      simp only [w]; exact (eq_div_iff hz_ne).mpr (by rw [mul_comm]; exact h.symm)
    have h4e : 4 * Real.exp (7 / 2 : ℝ) ≤ 150 := by
      have hpow : Real.exp (7 / 2 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 7 := by
        rw [← Real.exp_natCast_mul]; congr 1; norm_num
      have h7 : Real.exp (1 / 2 : ℝ) ^ 7 ≤ (165 / 100 : ℝ) ^ 7 :=
        pow_le_pow_left₀ (Real.exp_pos _).le he_half 7
      rw [hpow]; norm_num at h7; linarith
    calc ‖Complex.Gamma z‖ = ‖Complex.Gamma w‖ / ‖z‖ := by rw [hrec, norm_div]
      _ ≤ 4 * ‖Complex.Gamma w‖ := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (Complex.Gamma w)]
      _ = 4 * Real.exp (Real.log ‖Complex.Gamma w‖) := by rw [Real.exp_log hΓw_pos]
      _ ≤ 4 * Real.exp (7 / 2 + (-(π / 2) * |y|)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog_le) (by norm_num)
      _ = (4 * Real.exp (7 / 2 : ℝ)) * Real.exp (-(π / 2) * |y|) := by
          rw [Real.exp_add]; ring
      _ ≤ 150 * Real.exp (-(π / 2) * |y|) :=
          mul_le_mul_of_nonneg_right h4e (Real.exp_pos _).le

/-- Normalized log-Gamma remainder along `s = 1/2 + i t` with `(t / 2)^{w / 2}` and
`e^{i π w / 4}` factored out. -/
noncomputable def gammaLogRem (t : ℝ) (w : ℂ) : ℂ :=
  TauCeti.logGamma ((1 / 4 : ℂ) + w / 2 + ((t / 2 : ℝ) : ℂ) * I) -
    TauCeti.logGamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) -
    (w / 2) * (Real.log (t / 2) : ℂ) - I * ((π / 4 : ℝ) : ℂ) * w

/-- First-order quadratic phase approximation `(i / (4 t)) * (w - w ^ 2)` to `gammaLogRem t w`. -/
noncomputable def linPhase (t : ℝ) (w : ℂ) : ℂ :=
  (I / (4 * (t : ℂ))) * (w - w ^ 2)

/-- Error kernel `exp (gammaLogRem t w) - 1 - linPhase t w` vanishing at `w = 0`. -/
noncomputable def errKernel (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (gammaLogRem t w) - 1 - linPhase t w

theorem linPhase_eq (t : ℝ) (w : ℂ) : linPhase t w = (I / (4 * (t : ℂ))) * (w - w ^ 2) := by
  rw [linPhase]

theorem errKernel_eq (t : ℝ) (w : ℂ) :
    errKernel t w = Complex.exp (gammaLogRem t w) - 1 - linPhase t w := by
  rw [errKernel]

@[simp]
theorem gammaLogRem_zero (t : ℝ) : gammaLogRem t 0 = 0 := by
  simp [gammaLogRem]

@[simp]
theorem linPhase_zero (t : ℝ) : linPhase t 0 = 0 := by
  simp [linPhase]

@[simp]
theorem errKernel_zero (t : ℝ) : errKernel t 0 = 0 := by
  simp [errKernel, gammaLogRem_zero, linPhase_zero]

theorem differentiableOn_gammaLogRem (t : ℝ) :
    DifferentiableOn ℂ (gammaLogRem t) {w : ℂ | -(1 / 2 : ℝ) < w.re} := fun w hw ↦ by
  have hmem : (1 / 4 : ℂ) + w / 2 + ((t / 2 : ℝ) : ℂ) * I ∈ slitPlane := by
    refine Or.inl ?_
    simp only [Complex.add_re, one_div, inv_re, re_ofNat, normSq_ofNat, Complex.div_ofNat_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero]
    have : -(1 / 2 : ℝ) < w.re := hw
    linarith
  have hlin : DifferentiableAt ℂ (fun u : ℂ ↦ (1 / 4 : ℂ) + u / 2 + ((t / 2 : ℝ) : ℂ) * I) w :=
    ((differentiableAt_const _).add (differentiableAt_id.div_const 2)).add
      (differentiableAt_const _)
  have hlg : DifferentiableAt ℂ
      (fun u : ℂ ↦ TauCeti.logGamma ((1 / 4 : ℂ) + u / 2 + ((t / 2 : ℝ) : ℂ) * I)) w :=
    ((TauCeti.differentiableOn_logGamma.differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds hmem)).comp w hlin)
  have hrest : DifferentiableAt ℂ (fun u : ℂ ↦
      TauCeti.logGamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) +
        (u / 2) * (Real.log (t / 2) : ℂ) + I * ((π / 4 : ℝ) : ℂ) * u) w :=
    ((differentiableAt_const _).add ((differentiableAt_id.div_const 2).mul_const _)).add
      ((differentiableAt_const _).mul differentiableAt_id)
  have heq : gammaLogRem t = fun u : ℂ ↦
      TauCeti.logGamma ((1 / 4 : ℂ) + u / 2 + ((t / 2 : ℝ) : ℂ) * I) -
        (TauCeti.logGamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) +
          (u / 2) * (Real.log (t / 2) : ℂ) + I * ((π / 4 : ℝ) : ℂ) * u) := by
    ext u; simp only [gammaLogRem]; ring
  rw [heq]
  exact (hlg.sub hrest).differentiableWithinAt

theorem differentiableOn_errKernel (t : ℝ) :
    DifferentiableOn ℂ (errKernel t) {w : ℂ | -(1 / 2 : ℝ) < w.re} := fun w hw ↦ by
  have h1 := ((differentiableOn_gammaLogRem t w hw).cexp).sub (differentiableWithinAt_const 1)
  have h2 : DifferentiableWithinAt ℂ (linPhase t) {w : ℂ | -(1 / 2 : ℝ) < w.re} w :=
    ((differentiableAt_const _).mul
      (differentiableAt_id.sub (differentiableAt_id.pow 2))).differentiableWithinAt
  exact h1.sub h2

/-- Exponential of `gammaLogRem` recovers the normalized Gamma ratio times `e^{-i π w / 4}`
and `(t / 2)^{-w / 2}`. -/
theorem exp_gammaLogRem_mul_exp_eq {t : ℝ} (ht : 0 < t) {w : ℂ}
    (hw : -(1 / 2 : ℝ) < w.re) (n : ℕ) :
    Complex.exp (gammaLogRem t w) *
        Complex.exp ((Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1)) : ℂ) * w) =
      (Gammaℝ (((1 / 2 : ℂ) + (t : ℂ) * I) + w) / Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        (((n : ℂ) + 1) ^ (-w)) * Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  set z : ℂ := (1 / 4 : ℂ) + w / 2 + ((t / 2 : ℝ) : ℂ) * I
  set z₀ : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hz_mem : z ∈ slitPlane := Or.inl (by simp [z]; linarith)
  have hz0_mem : z₀ ∈ slitPlane := Or.inl (by simp [z₀])
  have hz_eq : (s + w) / 2 = z := by
    apply Complex.ext <;> (simp [s, z]; ring)
  have hz0_eq : s / 2 = z₀ := by
    apply Complex.ext
    · simp [s, z₀]; norm_num
    · simp [s, z₀]
  have hΓ_ratio : Gammaℝ (s + w) / Gammaℝ s =
      Complex.exp (-(w / 2) * (Real.log π : ℂ)) * (Complex.Gamma z / Complex.Gamma z₀) := by
    rw [Gammaℝ_def, Gammaℝ_def, hz_eq, hz0_eq]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hcp : (π : ℂ) ^ (-(s + w) / 2) / (π : ℂ) ^ (-s / 2) =
        Complex.exp (-(w / 2) * (Real.log π : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hπ, Complex.cpow_def_of_ne_zero hπ, ← Complex.exp_sub,
        ← Complex.ofReal_log Real.pi_pos.le]
      congr 1; ring
    have hΓ0 : Complex.Gamma z₀ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [z₀])
    have hpi0 : (π : ℂ) ^ (-s / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)
    calc ((π : ℂ) ^ (-(s + w) / 2) * Complex.Gamma z) /
          ((π : ℂ) ^ (-s / 2) * Complex.Gamma z₀)
        = ((π : ℂ) ^ (-(s + w) / 2) / (π : ℂ) ^ (-s / 2)) *
            (Complex.Gamma z / Complex.Gamma z₀) := by
          field_simp [hpi0, hΓ0]
      _ = Complex.exp (-(w / 2) * (Real.log π : ℂ)) * (Complex.Gamma z / Complex.Gamma z₀) := by
          rw [hcp]
  have hnw : ((n : ℂ) + 1) ^ (-w) = Complex.exp (-w * (Real.log ((n : ℝ) + 1) : ℂ)) := by
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [Complex.cpow_def_of_ne_zero hn,
      show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    congr 1; ring
  have hlog_y : Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1)) =
      (1 / 2 : ℝ) * Real.log (t / 2) - (1 / 2 : ℝ) * Real.log π - Real.log ((n : ℝ) + 1) := by
    rw [Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity),
      Real.log_sqrt (by positivity),
      show t / (2 * π) = (t / 2) / π by ring,
      Real.log_div (by positivity) Real.pi_pos.ne']
    ring
  have hexp_lg : Complex.exp (TauCeti.logGamma z - TauCeti.logGamma z₀) =
      Complex.Gamma z / Complex.Gamma z₀ := by
    rw [Complex.exp_sub, TauCeti.exp_logGamma hz_mem, TauCeti.exp_logGamma hz0_mem]
  rw [hΓ_ratio, hnw, hlog_y]
  have hsplit : gammaLogRem t w =
      (TauCeti.logGamma z - TauCeti.logGamma z₀) +
        (-(w / 2) * (Real.log (t / 2) : ℂ) - I * ((π / 4 : ℝ) : ℂ) * w) := by
    simp only [gammaLogRem, z, z₀]; ring
  rw [hsplit, Complex.exp_add, hexp_lg]
  rw [mul_assoc, ← Complex.exp_add]
  have hcomb : Complex.exp (-(w / 2) * (Real.log π : ℂ)) *
      (Complex.Gamma z / Complex.Gamma z₀) *
      Complex.exp (-w * (Real.log ((n : ℝ) + 1) : ℂ)) *
      Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w) =
      (Complex.Gamma z / Complex.Gamma z₀) *
        Complex.exp (-(w / 2) * (Real.log π : ℂ) + -w * (Real.log ((n : ℝ) + 1) : ℂ) +
          -I * ((π / 4 : ℝ) : ℂ) * w) := by
    rw [Complex.exp_add, Complex.exp_add]; ring
  rw [hcomb]
  congr 1; congr 1
  push_cast; ring

/-- Second-order bound
`‖gammaLogRem t (i v) - linPhase t (i v)‖ ≤ (|v|^3 / 9 + v^2 / 2 + 7 |v|) / t^2`
for `180 ≤ t` and `|v| ≤ t / 5`. -/
theorem norm_gammaLogRem_sub_linPhase_le {t v : ℝ} (ht : 180 ≤ t) (hv : |v| ≤ t / 5) :
    ‖gammaLogRem t ((v : ℂ) * I) - linPhase t ((v : ℂ) * I)‖ ≤
      (|v| ^ 3 / 9 + v ^ 2 / 2 + 7 * |v|) / t ^ 2 := by
  let D : ℝ → ℂ := fun y ↦ gammaLogRem t ((y : ℂ) * I) - linPhase t ((y : ℂ) * I)
  have hD0 : D 0 = 0 := by simp [D, gammaLogRem_zero, linPhase]
  have hderiv : ∀ y ∈ Icc (-|v|) |v|,
      let z : ℂ := (1 / 4 : ℂ) + (((t + y) / 2 : ℝ) : ℂ) * I
      let u : ℂ := ((y : ℂ) - (1 / 2 : ℂ) * I) / (t : ℂ)
      HasDerivAt D
        ((I / 2) * ((Complex.digamma z - Complex.log z + (2 * z)⁻¹) +
          (Complex.log (1 + u) - u) - I * u / ((t : ℂ) * (1 + u)))) y := fun y hy ↦ by
    have hy_abs : |y| ≤ t / 5 := (abs_le.mpr hy).trans hv
    have hty_pos : 0 < t + y := by linarith [(abs_le.mp hy_abs).1]
    set z : ℂ := (1 / 4 : ℂ) + (((t + y) / 2 : ℝ) : ℂ) * I
    set u : ℂ := ((y : ℂ) - (1 / 2 : ℂ) * I) / (t : ℂ)
    have hz_mem : z ∈ slitPlane := Or.inl (by simp [z])
    have hz_eq : (1 / 4 : ℂ) + ((y : ℂ) * I) / 2 + ((t / 2 : ℝ) : ℂ) * I = z := by
      apply Complex.ext <;> simp [z]; ring
    have hu_norm : ‖u‖ < 1 / 2 := by
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
      have hnum : ‖(y : ℂ) - (1 / 2 : ℂ) * I‖ ≤ |y| + 1 / 2 := by
        have h1 := norm_sub_le (y : ℂ) ((1 / 2 : ℂ) * I)
        simpa [Complex.norm_real, Real.norm_eq_abs, norm_mul] using h1
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have h1u_re : 0 < (1 + u).re := by
      have h1 := Complex.abs_re_le_norm u
      have h2 := neg_le_abs u.re
      simp only [Complex.add_re, Complex.one_re]; linarith
    have h1u_ne : 1 + u ≠ 0 := fun h ↦ by
      have h0 := congrArg Complex.re h; rw [Complex.zero_re] at h0; linarith
    have hzt : z = (I * ((t / 2 : ℝ) : ℂ)) * (1 + u) := by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      simp only [z, u]; push_cast; field_simp [ht0]; ring_nf; simp [Complex.I_sq]; ring
    have hlog_z : Complex.log z = ((Real.log (t / 2) : ℂ) + ((π / 2 : ℝ) : ℂ) * I) +
        Complex.log (1 + u) := by
      have ha0 : I * ((t / 2 : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith))
      have harg_a : (I * ((t / 2 : ℝ) : ℂ)).arg = π / 2 := by
        rw [mul_comm, Complex.arg_ofReal_mul (by linarith : (0 : ℝ) < t / 2) I, Complex.arg_I]
      have harg_b : |(1 + u).arg| < π / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1u_re)
      have hsum_mem : (I * ((t / 2 : ℝ) : ℂ)).arg + (1 + u).arg ∈ Ioc (-π) π := by
        rw [harg_a]
        exact ⟨by linarith [(abs_lt.mp harg_b).1, Real.pi_pos],
          by linarith [(abs_lt.mp harg_b).2]⟩
      have hlog_a : Complex.log (I * ((t / 2 : ℝ) : ℂ)) =
          (Real.log (t / 2) : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
        apply Complex.ext
        · simp [Complex.log_re, abs_of_pos (by linarith : (0 : ℝ) < t)]
        · rw [Complex.log_im, harg_a]; simp
      rw [hzt, Complex.log_mul ha0 h1u_ne hsum_mem, hlog_a]
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℂ) + ((x : ℂ) * I) / 2 + ((t / 2 : ℝ) : ℂ) * I)
        (I / 2) y := by
      have ha : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) * I) / 2) (I / 2) y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).div_const 2
      have h1' := ((hasDerivAt_const y (1 / 4 : ℂ)).add ha).add
        (hasDerivAt_const y (((t / 2 : ℝ) : ℂ) * I))
      convert h1' using 1; simp
    have h2 : HasDerivAt (fun x : ℝ ↦
        TauCeti.logGamma ((1 / 4 : ℂ) + ((x : ℂ) * I) / 2 + ((t / 2 : ℝ) : ℂ) * I))
        (Complex.digamma z * (I / 2)) y := by
      have hlg_d : HasDerivAt TauCeti.logGamma (Complex.digamma z) z := by
        rw [← TauCeti.deriv_logGamma hz_mem]
        exact (TauCeti.differentiableOn_logGamma.differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds hz_mem)).hasDerivAt
      have hcomp := (hz_eq.symm ▸ hlg_d : HasDerivAt TauCeti.logGamma (Complex.digamma z)
        ((1 / 4 : ℂ) + ((y : ℂ) * I) / 2 + ((t / 2 : ℝ) : ℂ) * I)).comp y h1
      simpa only [Function.comp_def] using hcomp
    have h3 : HasDerivAt (fun x : ℝ ↦
        gammaLogRem t ((x : ℂ) * I))
        (Complex.digamma z * (I / 2) - (I / 2) * (Real.log (t / 2) : ℂ) -
          I * ((π / 4 : ℝ) : ℂ) * I) y := by
      have ha : HasDerivAt (fun x : ℝ ↦ (((x : ℂ) * I) / 2) * (Real.log (t / 2) : ℂ))
          ((I / 2) * (Real.log (t / 2) : ℂ)) y := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).div_const 2).mul_const _
      have hb : HasDerivAt (fun x : ℝ ↦ I * ((π / 4 : ℝ) : ℂ) * ((x : ℂ) * I))
          (I * ((π / 4 : ℝ) : ℂ) * I) y := by
        have hx := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
        simpa using hx.const_mul (I * ((π / 4 : ℝ) : ℂ))
      have hd := ((h2.sub (hasDerivAt_const y
        (TauCeti.logGamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)))).sub ha).sub hb
      convert hd using 1
      · ext x; simp [gammaLogRem]
      · simp
    have h4 : HasDerivAt (fun x : ℝ ↦ linPhase t ((x : ℂ) * I))
        ((I / (4 * (t : ℂ))) * (I - 2 * ((y : ℂ) * I) * I)) y := by
      have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * I) I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
      have hsq : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) * I) ^ 2) (2 * ((y : ℂ) * I) * I) y := by
        convert hx.pow 2 using 1
        · simp [pow_one]
      have hd := (hx.sub hsq).const_mul (I / (4 * (t : ℂ)))
      convert hd using 1
      ext x; simp [linPhase]
    have hsub := h3.sub h4
    convert hsub using 1
    rw [hlog_z]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have h2z : 2 * z = I * (t : ℂ) * (1 + u) := by
      rw [hzt]; push_cast; ring
    rw [h2z]
    have hu_def : u = ((y : ℂ) - (1 / 2 : ℂ) * I) / (t : ℂ) := rfl
    have hkey : ((I * (t : ℂ) * (1 + u))⁻¹ - u - I * u / ((t : ℂ) * (1 + u))) =
        -((1 / (2 * (t : ℂ))) * (I - 2 * ((y : ℂ) * I) * I)) := by
      have hstep : (I * (t : ℂ) * (1 + u))⁻¹ - I * u / ((t : ℂ) * (1 + u)) = -I / (t : ℂ) := by
        field_simp [ht0, h1u_ne, I_ne_zero]
        ring_nf; simp [Complex.I_sq]
      rw [sub_right_comm, hstep, hu_def]
      field_simp [ht0]
      ring_nf; simp [Complex.I_sq]; ring
    have hpi_eq : (I / 2) * (((π / 2 : ℝ) : ℂ) * I) = I * ((π / 4 : ℝ) : ℂ) * I := by
      push_cast; ring
    linear_combination (I / 2) * hkey - hpi_eq
  have hbd : ∀ y ∈ Icc (-|v|) |v|,
      ‖(I / 2) * ((Complex.digamma ((1 / 4 : ℂ) + (((t + y) / 2 : ℝ) : ℂ) * I) -
          Complex.log ((1 / 4 : ℂ) + (((t + y) / 2 : ℝ) : ℂ) * I) +
          (2 * ((1 / 4 : ℂ) + (((t + y) / 2 : ℝ) : ℂ) * I))⁻¹) +
        (Complex.log (1 + ((y : ℂ) - (1 / 2 : ℂ) * I) / (t : ℂ)) -
          ((y : ℂ) - (1 / 2 : ℂ) * I) / (t : ℂ)) -
        I * (((y : ℂ) - (1 / 2 : ℂ) * I) / (t : ℂ)) /
          ((t : ℂ) * (1 + ((y : ℂ) - (1 / 2 : ℂ) * I) / (t : ℂ))))‖ ≤
      (y ^ 2 / 3 + |y| + 7) / t ^ 2 := fun y hy ↦ by
    have hy_abs : |y| ≤ t / 5 := (abs_le.mpr hy).trans hv
    set z : ℂ := (1 / 4 : ℂ) + (((t + y) / 2 : ℝ) : ℂ) * I
    set u : ℂ := ((y : ℂ) - (1 / 2 : ℂ) * I) / (t : ℂ)
    have hz_re : z.re = 1 / 4 := by simp [z]
    have hz_im : z.im = (t + y) / 2 := by simp [z]
    have hnz : 2 * t / 5 ≤ ‖z‖ := by
      have h := Complex.abs_im_le_norm z
      have hpos : 0 < (t + y) / 2 := by linarith [(abs_le.mp hy_abs).1]
      rw [hz_im, abs_of_pos hpos] at h
      linarith [(abs_le.mp hy_abs).1]
    have harg : |z.arg| ≤ π - π / 2 := by
      have h1 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith [hz_re]); linarith
    have hdig : ‖Complex.digamma z - Complex.log z + (2 * z)⁻¹‖ ≤ 25 / (2 * t ^ 2) := by
      have h1 := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le (s := z)
        (δ := π / 2) (by positivity) harg
      have hsin : (2 : ℝ) ≤ 8 * Real.sin (π / 2 / 2) ^ 3 := by
        rw [show (π / 2 / 2 : ℝ) = π / 4 by ring, Real.sin_pi_div_four, div_pow]
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
          rw [pow_succ, Real.sq_sqrt (by norm_num)]
        rw [hcube]
        linarith
      refine h1.trans ?_
      have hnz_pos : 0 < ‖z‖ := by linarith
      have hsq : (2 * t / 5) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnz 2
      rw [div_le_div_iff₀ (mul_pos (by linarith) (sq_pos_of_pos hnz_pos)) (by positivity)]
      nlinarith [hsq, hsin]
    have hu_sq : ‖u‖ ^ 2 = (y ^ 2 + 1 / 4) / t ^ 2 := by
      simp only [u, norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply,
        Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
      simp; ring
    have hu_le : ‖u‖ ≤ (|y| + 1 / 2) / t := by
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have h1 := norm_sub_le (y : ℂ) ((1 / 2 : ℂ) * I)
      simpa [Complex.norm_real, Real.norm_eq_abs, norm_mul] using h1
    have hu_q : ‖u‖ ≤ 1 / 4 := by
      have h1 : (|y| + 1 / 2) / t ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]; linarith
      exact hu_le.trans h1
    have hlog : ‖Complex.log (1 + u) - u‖ ≤ (2 / 3) * (y ^ 2 + 1 / 4) / t ^ 2 := by
      have h1 := norm_log_one_add_sub_le (u := u) (by linarith)
      rw [hu_sq] at h1
      have hden : 3 / 2 ≤ 2 * (1 - ‖u‖) := by linarith
      calc ‖Complex.log (1 + u) - u‖ ≤ (y ^ 2 + 1 / 4) / t ^ 2 / (2 * (1 - ‖u‖)) := h1
        _ ≤ (y ^ 2 + 1 / 4) / t ^ 2 / (3 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = (2 / 3) * (y ^ 2 + 1 / 4) / t ^ 2 := by ring
    have hrat : ‖I * u / ((t : ℂ) * (1 + u))‖ ≤ (4 / 3) * (|y| + 1 / 2) / t ^ 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
      have h1u : 3 / 4 ≤ ‖1 + u‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-u)
        simp only [norm_one, sub_neg_eq_add, norm_neg] at htri; linarith
      calc ‖u‖ / (t * ‖1 + u‖) ≤ ((|y| + 1 / 2) / t) / (t * (3 / 4)) :=
            div_le_div₀ (by positivity) hu_le (by positivity)
              (mul_le_mul_of_nonneg_left h1u (by linarith))
        _ = (4 / 3) * (|y| + 1 / 2) / t ^ 2 := by ring
    have hI2 : ‖(I : ℂ) / 2‖ = 1 / 2 := by simp
    rw [norm_mul, hI2]
    have htri : ‖(Complex.digamma z - Complex.log z + (2 * z)⁻¹) +
        (Complex.log (1 + u) - u) - I * u / ((t : ℂ) * (1 + u))‖ ≤
        ‖Complex.digamma z - Complex.log z + (2 * z)⁻¹‖ +
          ‖Complex.log (1 + u) - u‖ + ‖I * u / ((t : ℂ) * (1 + u))‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsum : 25 / (2 * t ^ 2) + (2 / 3) * (y ^ 2 + 1 / 4) / t ^ 2 +
        (4 / 3) * (|y| + 1 / 2) / t ^ 2 ≤ 2 * ((y ^ 2 / 3 + |y| + 7) / t ^ 2) := by
      have ht2 : 0 < t ^ 2 := by positivity
      rw [show 25 / (2 * t ^ 2) = (25 / 2) / t ^ 2 by ring, ← add_div, ← add_div,
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [abs_nonneg y]) ht2.le
    nlinarith
  have hcont_D : Continuous (deriv D) := by
    let G : ℂ → ℂ := fun w ↦ gammaLogRem t w - linPhase t w
    have hopen : IsOpen {w : ℂ | -(1 / 2 : ℝ) < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hG_diff : DifferentiableOn ℂ G {w : ℂ | -(1 / 2 : ℝ) < w.re} := fun w hw ↦
      (differentiableOn_gammaLogRem t w hw).sub
        ((differentiableAt_const _).mul
          (differentiableAt_id.sub (differentiableAt_id.pow 2))).differentiableWithinAt
    have hG'_cont : ContinuousOn (deriv G) {w : ℂ | -(1 / 2 : ℝ) < w.re} :=
      (hG_diff.analyticOnNhd hopen).deriv.continuousOn
    have heq : deriv D = fun y : ℝ ↦ deriv G ((y : ℂ) * I) * I := by
      ext y
      have hmem : (y : ℂ) * I ∈ {w : ℂ | -(1 / 2 : ℝ) < w.re} := by
        change -(1 / 2 : ℝ) < ((y : ℂ) * I).re; simp
      have h1 : HasDerivAt G (deriv G ((y : ℂ) * I)) ((y : ℂ) * I) :=
        (hG_diff.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * I) I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
      have h3 : HasDerivAt D (deriv G ((y : ℂ) * I) * I) y := by
        simpa only [D, G, Function.comp_def] using h1.comp y h2
      exact h3.deriv
    rw [heq]
    have hmap : Continuous (fun y : ℝ ↦ (y : ℂ) * I) :=
      Complex.continuous_ofReal.mul continuous_const
    exact (continuousOn_univ.mp
      (hG'_cont.comp hmap.continuousOn fun y _ ↦ by
        change -(1 / 2 : ℝ) < ((y : ℂ) * I).re; simp)).mul continuous_const
  have hpoly_val : ∀ w : ℝ, 0 ≤ w →
      ∫ y : ℝ in (0 : ℝ)..w, (y ^ 2 / 3 + y + 7) / t ^ 2 =
        (w ^ 3 / 9 + w ^ 2 / 2 + 7 * w) / t ^ 2 := fun w _ ↦ by
    have hpoly_int : IntervalIntegrable (fun y : ℝ ↦ (y ^ 2 / 3 + y + 7) / t ^ 2) volume 0 w :=
      ((((continuous_id.pow 2).div_const 3).add continuous_id).add continuous_const).div_const
        (t ^ 2) |>.intervalIntegrable 0 w
    have hd : ∀ y ∈ uIcc (0 : ℝ) w,
        HasDerivAt (fun x : ℝ ↦ (x ^ 3 / 9 + x ^ 2 / 2 + 7 * x) / t ^ 2)
          ((y ^ 2 / 3 + y + 7) / t ^ 2) y := fun y _ ↦ by
      have h := ((((hasDerivAt_pow 3 y).div_const 9).add
        ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_id y).const_mul 7)).div_const (t ^ 2)
      convert h using 1
      · ext x; simp
      · simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hpoly_int]
    ring
  rcases le_total 0 v with hv0 | hv0
  · rw [abs_of_nonneg hv0]
    have hftc : ∫ y : ℝ in (0 : ℝ)..v, deriv D y = D v := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ by
        rw [uIcc_of_le hv0] at hy
        have hy' : y ∈ Icc (-|v|) |v| :=
          ⟨by linarith [hy.1, abs_nonneg v], by rw [abs_of_nonneg hv0]; exact hy.2⟩
        have hd := hderiv y hy'
        simpa only [hd.deriv] using hd) (hcont_D.intervalIntegrable 0 v)
      rw [hD0, sub_zero] at h; exact h
    change ‖D v‖ ≤ _; rw [← hftc]
    have hpoly_int : IntervalIntegrable (fun y : ℝ ↦ (y ^ 2 / 3 + y + 7) / t ^ 2) volume 0 v :=
      ((((continuous_id.pow 2).div_const 3).add continuous_id).add continuous_const).div_const
        (t ^ 2) |>.intervalIntegrable 0 v
    have hle := intervalIntegral.norm_integral_le_of_norm_le (f := deriv D) hv0
      (Eventually.of_forall fun y hy ↦ by
        have hy' : y ∈ Icc (-|v|) |v| :=
          ⟨by linarith [hy.1, abs_nonneg v], by rw [abs_of_nonneg hv0]; exact hy.2⟩
        rw [(hderiv y hy').deriv]
        simpa only [abs_of_nonneg hy.1.le] using hbd y hy') hpoly_int
    exact hle.trans_eq (hpoly_val v hv0)
  · set w : ℝ := -v
    have hw0 : 0 ≤ w := neg_nonneg.mpr hv0
    have habs : |v| = w := abs_of_nonpos hv0
    rw [habs, show v ^ 2 = w ^ 2 by simp [w]]
    have hftc : ∫ y : ℝ in (0 : ℝ)..w, -(deriv D (-y)) = D v := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ D (-x))
        (fun y hy ↦ by
          rw [uIcc_of_le hw0] at hy
          have hmy : -y ∈ Icc (-|v|) |v| :=
            ⟨by linarith [hy.2, habs], by linarith [hy.1, abs_nonneg v]⟩
          have hd := hderiv (-y) hmy
          dsimp only at hd
          have hc := hd.scomp y (hasDerivAt_neg y)
          rw [← hd.deriv] at hc
          simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply] using hc)
        ((hcont_D.comp continuous_neg).neg.intervalIntegrable 0 w)
      simpa [w, hD0] using h
    change ‖D v‖ ≤ _; rw [← hftc]
    have hpoly_int : IntervalIntegrable (fun y : ℝ ↦ (y ^ 2 / 3 + y + 7) / t ^ 2) volume 0 w :=
      ((((continuous_id.pow 2).div_const 3).add continuous_id).add continuous_const).div_const
        (t ^ 2) |>.intervalIntegrable 0 w
    have hle := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun y : ℝ ↦ -(deriv D (-y))) hw0 (Eventually.of_forall fun y hy ↦ by
        have hmy : -y ∈ Icc (-|v|) |v| :=
          ⟨by linarith [hy.2, habs], by linarith [hy.1, abs_nonneg v]⟩
        rw [norm_neg, (hderiv (-y) hmy).deriv]
        simpa only [neg_sq, abs_neg, abs_of_nonneg hy.1.le] using hbd (-y) hmy) hpoly_int
    exact hle.trans_eq (hpoly_val w hw0)

/-- Upper bound `(gammaLogRem t (i v)).re ≤ 1 / 2` for `180 ≤ t` and `|v| ≤ t / 5`. -/
theorem re_gammaLogRem_le {t v : ℝ} (ht : 180 ≤ t) (hv : |v| ≤ t / 5) :
    (gammaLogRem t ((v : ℂ) * I)).re ≤ 1 / 2 := by
  set z : ℂ := (1 / 4 : ℂ) + (((t + v) / 2 : ℝ) : ℂ) * I
  set z₀ : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hz_mem : z ∈ slitPlane := Or.inl (by simp [z])
  have hz0_mem : z₀ ∈ slitPlane := Or.inl (by simp [z₀])
  have hz_eq : (1 / 4 : ℂ) + ((v : ℂ) * I) / 2 + ((t / 2 : ℝ) : ℂ) * I = z := by
    apply Complex.ext
    · simp [z]
    · simp [z]; ring
  have hre : (gammaLogRem t ((v : ℂ) * I)).re =
      Real.log ‖Complex.Gamma z‖ - Real.log ‖Complex.Gamma z₀‖ + (π / 4) * v := by
    simp only [gammaLogRem, hz_eq]
    rw [sub_re, sub_re, sub_re, TauCeti.logGamma_re hz_mem, TauCeti.logGamma_re hz0_mem]
    simp
  rw [hre]
  have hz_re : z.re = 1 / 4 := by simp [z]
  have hz_im : z.im = (t + v) / 2 := by simp [z]
  have hz0_re : z₀.re = 1 / 4 := by simp [z₀]
  have hz0_im : z₀.im = t / 2 := by simp [z₀]
  have hst_z := abs_log_norm_Gamma_sub_stirling_le_of_re_pos (z := z) (by linarith [hz_re])
  have hst_z0 := abs_log_norm_Gamma_sub_stirling_le_of_re_pos (z := z₀) (by linarith [hz0_re])
  have him_z := neg_im_mul_arg_sub_re_le (z := z) (by linarith [hz_re])
  have htv_pos : 0 < (t + v) / 2 := by linarith [(abs_le.mp hv).1]
  rw [hz_re, hz_im, abs_of_pos htv_pos] at him_z
  have harg_z0 : z₀.arg ≤ π / 2 :=
    (le_abs_self _).trans (Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith [hz0_re]))
  have hnz_lo : 2 * t / 5 ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    rw [hz_im, abs_of_pos htv_pos] at h; linarith [(abs_le.mp hv).1]
  have hnz0_lo : t / 2 ≤ ‖z₀‖ := by
    have h := Complex.abs_im_le_norm z₀
    rw [hz0_im, abs_of_pos (by linarith)] at h; exact h
  have hnz0_hi : ‖z₀‖ ≤ t / 2 + 1 / 4 := by
    have h := norm_add_le (1 / 4 : ℂ) (((t / 2 : ℝ) : ℂ) * I)
    simp only [one_div, norm_inv, Complex.norm_ofNat, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2)] at h
    linarith
  have hlog_rat : Real.log ‖z₀‖ - Real.log ‖z‖ ≤ 1 / 2 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    linarith
  have herr_z : 1 / (6 * ‖z‖) ≤ 1 / 36 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 36)]; linarith
  have herr_z0 : 1 / (6 * ‖z₀‖) ≤ 1 / 45 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 45)]; linarith
  rw [hz_re, hz_im] at hst_z
  rw [hz0_re, hz0_im] at hst_z0
  have hhi := (abs_sub_le_iff.mp hst_z).1
  have hlo := (abs_sub_le_iff.mp hst_z0).2
  nlinarith [him_z, harg_z0, hlog_rat, herr_z, herr_z0]

/-- Small-`|v|` bound on `errKernel t (i v)` for `180 ≤ t` and `|v| ≤ t / 5`. -/
theorem norm_errKernel_small_le {t v : ℝ} (ht : 180 ≤ t) (hv : |v| ≤ t / 5) :
    ‖errKernel t ((v : ℂ) * I)‖ ≤
      ((2 / 25 : ℝ) * v ^ 4 + (1 / 3 : ℝ) * |v| ^ 3 + (2 / 3 : ℝ) * v ^ 2 + 7 * |v|) / t ^ 2 := by
  set R₀ : ℂ := gammaLogRem t ((v : ℂ) * I)
  set L : ℂ := linPhase t ((v : ℂ) * I)
  have hD := norm_gammaLogRem_sub_linPhase_le ht hv
  have hre := re_gammaLogRem_le ht hv
  have hL : ‖L‖ ≤ (v ^ 2 + |v|) / (4 * t) := by
    have h1 : L = (I / (4 * (t : ℂ))) * ((v : ℂ) * I + ((v ^ 2 : ℝ) : ℂ)) := by
      simp only [L, linPhase]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [h1, norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
    have h2 : ‖(v : ℂ) * I + ((v ^ 2 : ℝ) : ℂ)‖ ≤ |v| + v ^ 2 := by
      have h := norm_add_le ((v : ℂ) * I) ((v ^ 2 : ℝ) : ℂ)
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg v)] using h
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hR₀ : ‖R₀‖ ≤ ((3 / 10 : ℝ) * v ^ 2 + (2 / 5 : ℝ) * |v|) / t := by
    have htri : ‖R₀‖ ≤ ‖L‖ + ‖R₀ - L‖ := by
      have h := norm_add_le L (R₀ - L); simpa using h
    have hD_lin : (|v| ^ 3 / 9 + v ^ 2 / 2 + 7 * |v|) / t ^ 2 ≤
        ((1 / 20 : ℝ) * v ^ 2 + (3 / 20 : ℝ) * |v|) / t := by
      have ht2 : 0 < t ^ 2 := by positivity
      rw [div_le_div_iff₀ ht2 (by linarith)]
      have h3 : |v| ^ 3 = |v| * v ^ 2 := by rw [pow_succ, sq_abs]; ring
      have hv3 : |v| * v ^ 2 ≤ (t / 5) * v ^ 2 := mul_le_mul_of_nonneg_right hv (sq_nonneg v)
      have hv2 : v ^ 2 ≤ (t / 5) * |v| := by
        rw [← sq_abs v, sq]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg v)
      nlinarith [h3, hv3, hv2, abs_nonneg v, sq_nonneg v]
    have hsum : (v ^ 2 + |v|) / (4 * t) + ((1 / 20 : ℝ) * v ^ 2 + (3 / 20 : ℝ) * |v|) / t =
        ((3 / 10 : ℝ) * v ^ 2 + (2 / 5 : ℝ) * |v|) / t := by ring
    linarith
  have he_half : Real.exp (max 0 R₀.re) ≤ 17 / 10 := by
    have h1 : max 0 R₀.re ≤ 1 / 2 := max_le (by norm_num) hre
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have h3 : Real.exp (1 / 2 : ℝ) ≤ 17 / 10 := by
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.exp_le_exp.mpr h1).trans h3
  have hquad : ‖Complex.exp R₀ - 1 - R₀‖ ≤
      (17 / 20 : ℝ) * (((3 / 10 : ℝ) * v ^ 2 + (2 / 5 : ℝ) * |v|) / t) ^ 2 := by
    have h1 := norm_exp_sub_one_sub_le R₀
    have h2 : ‖R₀‖ ^ 2 ≤ (((3 / 10 : ℝ) * v ^ 2 + (2 / 5 : ℝ) * |v|) / t) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg R₀) hR₀ 2
    calc ‖Complex.exp R₀ - 1 - R₀‖
        ≤ (1 / 2) * ‖R₀‖ ^ 2 * Real.exp (max 0 R₀.re) := h1
      _ ≤ (1 / 2) * (((3 / 10 : ℝ) * v ^ 2 + (2 / 5 : ℝ) * |v|) / t) ^ 2 * (17 / 10) := by
          gcongr
      _ = (17 / 20 : ℝ) * (((3 / 10 : ℝ) * v ^ 2 + (2 / 5 : ℝ) * |v|) / t) ^ 2 := by ring
  have hsplit : errKernel t ((v : ℂ) * I) = (Complex.exp R₀ - 1 - R₀) + (R₀ - L) := by
    simp only [errKernel, R₀, L]; ring
  rw [hsplit]
  have htri := norm_add_le (Complex.exp R₀ - 1 - R₀) (R₀ - L)
  have hfin : (17 / 20 : ℝ) * (((3 / 10 : ℝ) * v ^ 2 + (2 / 5 : ℝ) * |v|) / t) ^ 2 +
      (|v| ^ 3 / 9 + v ^ 2 / 2 + 7 * |v|) / t ^ 2 ≤
      ((2 / 25 : ℝ) * v ^ 4 + (1 / 3 : ℝ) * |v| ^ 3 + (2 / 3 : ℝ) * v ^ 2 + 7 * |v|) / t ^ 2 := by
    have ht2 : 0 < t ^ 2 := by positivity
    rw [div_pow, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ ht2.le
    have h3 : |v| ^ 3 = v ^ 2 * |v| := by rw [pow_succ, sq_abs]
    have h2 : |v| ^ 2 = v ^ 2 := sq_abs v
    nlinarith [h3, h2, sq_nonneg (v ^ 2), abs_nonneg v, sq_nonneg v,
      mul_nonneg (sq_nonneg v) (abs_nonneg v)]
  linarith

/-- Global large-`|v|` bound on `errKernel t (i v)` for `180 ≤ t` and all `v : ℝ`. -/
theorem norm_errKernel_large_le {t : ℝ} (ht : 180 ≤ t) (v : ℝ) :
    ‖errKernel t ((v : ℂ) * I)‖ ≤ 150 * t ^ (1 / 4 : ℝ) + 1 + (v ^ 2 + |v|) / (4 * t) := by
  have hexp : ‖Complex.exp (gammaLogRem t ((v : ℂ) * I))‖ ≤ 150 * t ^ (1 / 4 : ℝ) := by
    set z : ℂ := (1 / 4 : ℂ) + (((t + v) / 2 : ℝ) : ℂ) * I
    set z₀ : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
    have hz_mem : z ∈ slitPlane := Or.inl (by simp [z])
    have hz0_mem : z₀ ∈ slitPlane := Or.inl (by simp [z₀])
    have hz_eq : (1 / 4 : ℂ) + ((v : ℂ) * I) / 2 + ((t / 2 : ℝ) : ℂ) * I = z := by
      apply Complex.ext
      · simp [z]
      · simp [z]; ring
    have hre : (gammaLogRem t ((v : ℂ) * I)).re =
        Real.log ‖Complex.Gamma z‖ - Real.log ‖Complex.Gamma z₀‖ + (π / 4) * v := by
      simp only [gammaLogRem, hz_eq]
      rw [sub_re, sub_re, sub_re, TauCeti.logGamma_re hz_mem, TauCeti.logGamma_re hz0_mem]
      simp
    have hΓz_pos : 0 < ‖Complex.Gamma z‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [z]))
    have hΓ0_pos : 0 < ‖Complex.Gamma z₀‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [z₀]))
    rw [Complex.norm_exp, hre, Real.exp_add, Real.exp_sub, Real.exp_log hΓz_pos,
      Real.exp_log hΓ0_pos]
    have hup := norm_Gamma_quarter_add_im_le ((t + v) / 2)
    have hlo := norm_Gamma_quarter_add_im_ge ht
    have h_abs : -(π / 2) * |(t + v) / 2| + (π / 4) * v ≤ -(π / 4) * t := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      nlinarith [le_abs_self (t + v), Real.pi_pos]
    have ht_inv : (t ^ (-(1 / 4 : ℝ)))⁻¹ = t ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_neg (by linarith), inv_inv]
    calc ‖Complex.Gamma z‖ / ‖Complex.Gamma z₀‖ * Real.exp ((π / 4) * v)
        ≤ (150 * Real.exp (-(π / 2) * |(t + v) / 2|)) /
            (t ^ (-(1 / 4 : ℝ)) * Real.exp (-(π / 4) * t)) * Real.exp ((π / 4) * v) := by
          gcongr
      _ = 150 * (t ^ (-(1 / 4 : ℝ)))⁻¹ *
            Real.exp (-(π / 2) * |(t + v) / 2| + (π / 4) * v - -(π / 4) * t) := by
          rw [Real.exp_sub, Real.exp_add]; ring
      _ ≤ 150 * t ^ (1 / 4 : ℝ) * Real.exp 0 := by
          rw [ht_inv]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = 150 * t ^ (1 / 4 : ℝ) := by simp
  have hL : ‖linPhase t ((v : ℂ) * I)‖ ≤ (v ^ 2 + |v|) / (4 * t) := by
    have h1 : linPhase t ((v : ℂ) * I) =
        (I / (4 * (t : ℂ))) * ((v : ℂ) * I + ((v ^ 2 : ℝ) : ℂ)) := by
      simp only [linPhase]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [h1, norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t), one_div, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h := norm_add_le ((v : ℂ) * I) ((v ^ 2 : ℝ) : ℂ)
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg v)] at h
    linarith
  have htri : ‖errKernel t ((v : ℂ) * I)‖ ≤
      ‖Complex.exp (gammaLogRem t ((v : ℂ) * I))‖ + 1 + ‖linPhase t ((v : ℂ) * I)‖ := by
    have h1 := norm_sub_le (Complex.exp (gammaLogRem t ((v : ℂ) * I)) - 1)
      (linPhase t ((v : ℂ) * I))
    have h2 := norm_sub_le (Complex.exp (gammaLogRem t ((v : ℂ) * I))) (1 : ℂ)
    simp only [norm_one] at h2
    exact h1.trans (add_le_add h2 le_rfl)
  linarith

/-- Shifted-line Stirling bound on `Re w = A - 1`:
`‖exp (gammaLogRem t ((A - 1) + i v))‖ ≤ 4 * exp ((π / (2 * A)) * |v|)`. -/
theorem norm_exp_gammaLogRem_shift_le {t A : ℝ}
    (hA_lo : 6 ≤ A) (hA_hi : A ≤ 16) (htA : 30 * A ≤ t) (v : ℝ) :
    ‖Complex.exp (gammaLogRem t (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I))‖ ≤
      4 * Real.exp ((π / (2 * A)) * |v|) := by
  have ht : 180 ≤ t := by linarith
  set σ : ℝ := A - 1
  set z : ℂ := ((1 / 4 + σ / 2 : ℝ) : ℂ) + (((t + v) / 2 : ℝ) : ℂ) * I
  set z₀ : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hz_re : z.re = 1 / 4 + σ / 2 := by simp [z]
  have hz_im : z.im = (t + v) / 2 := by simp [z]
  have hz0_re : z₀.re = 1 / 4 := by simp [z₀]
  have hz0_im : z₀.im = t / 2 := by simp [z₀]
  have hz_mem : z ∈ slitPlane := Or.inl (by rw [hz_re]; simp only [σ]; linarith)
  have hz0_mem : z₀ ∈ slitPlane := Or.inl (by simp [z₀])
  have hz_eq : (1 / 4 : ℂ) + (((σ : ℂ) + (v : ℂ) * I) / 2) + ((t / 2 : ℝ) : ℂ) * I = z := by
    apply Complex.ext
    · simp [z]
    · simp [z]; ring
  have hre : (gammaLogRem t ((σ : ℂ) + (v : ℂ) * I)).re =
      Real.log ‖Complex.Gamma z‖ - Real.log ‖Complex.Gamma z₀‖ -
        (σ / 2) * Real.log (t / 2) + (π / 4) * v := by
    simp only [gammaLogRem, hz_eq]
    rw [sub_re, sub_re, sub_re, TauCeti.logGamma_re hz_mem, TauCeti.logGamma_re hz0_mem]
    simp
  rw [Complex.norm_exp, hre]
  have hst_z := abs_log_norm_Gamma_sub_stirling_le_of_re_pos (z := z)
    (by rw [hz_re]; simp only [σ]; linarith)
  have hst_z0 := abs_log_norm_Gamma_sub_stirling_le_of_re_pos (z := z₀) (by linarith [hz0_re])
  have him_z := neg_im_mul_arg_sub_re_le (z := z) (by rw [hz_re]; simp only [σ]; linarith)
  rw [hz_re, hz_im] at hst_z him_z
  rw [hz0_re, hz0_im] at hst_z0
  have harg_z0 : z₀.arg ≤ π / 2 :=
    (le_abs_self _).trans (Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith [hz0_re]))
  have hnz_lo : 11 / 4 ≤ ‖z‖ := by
    have h := Complex.abs_re_le_norm z
    rw [hz_re, abs_of_pos (by simp only [σ]; linarith)] at h
    simp only [σ] at h; linarith
  have hnz0_lo : t / 2 ≤ ‖z₀‖ := by
    have h := Complex.abs_im_le_norm z₀; rw [hz0_im, abs_of_pos (by linarith)] at h; exact h
  have hnz_hi : ‖z‖ ≤ (t / 2) * (1 + A / t + |v| / t) := by
    have h1 := norm_add_le (((1 / 4 + σ / 2 : ℝ) : ℂ)) ((((t + v) / 2 : ℝ) : ℂ) * I)
    have hre_nn : (0 : ℝ) ≤ 1 / 4 + σ / 2 := by simp only [σ]; linarith
    simp only [Complex.norm_real, Real.norm_of_nonneg hre_nn,
      norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs] at h1
    have h2 : |(t + v) / 2| ≤ (t + |v|) / 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      exact div_le_div_of_nonneg_right
        ((abs_add_le t v).trans (by rw [abs_of_pos (by linarith)])) two_pos.le
    have h3 : (t / 2) * (1 + A / t + |v| / t) = (t + A + |v|) / 2 := by
      field_simp [(by linarith : t ≠ 0)]
    simp only [σ] at h1; linarith
  have hnz0_hi : ‖z₀‖ ≤ (t / 2) * (1 + 1 / (2 * t)) := by
    have h1 := norm_add_le (1 / 4 : ℂ) (((t / 2 : ℝ) : ℂ) * I)
    simp only [one_div, norm_inv, Complex.norm_ofNat, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2)] at h1
    have h2 : (t / 2) * (1 + 1 / (2 * t)) = t / 2 + 1 / 4 := by
      field_simp [(by linarith : t ≠ 0)]; ring
    linarith
  have hlog_z : Real.log ‖z‖ - Real.log (t / 2) ≤ A / t + |v| / t := by
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith [hnz_hi]
  have hlog_z0 : Real.log ‖z₀‖ - Real.log (t / 2) ≤ 1 / (2 * t) := by
    have hnz0_pos : 0 < ‖z₀‖ := by linarith
    rw [← Real.log_div hnz0_pos.ne' (by linarith)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith only [ht])]
    nlinarith only [hnz0_hi, ht]
  have h_abs : -(π / 2) * |(t + v) / 2| + (π / 4) * t + (π / 4) * v ≤ 0 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    nlinarith only [le_abs_self (t + v), Real.pi_pos]
  have herr_z : 1 / (6 * ‖z‖) ≤ 8 / 11 := by
    rw [div_le_div_iff₀ (by linarith only [hnz_lo]) (by norm_num : (0 : ℝ) < 11)]
    linarith only [hnz_lo]
  have herr_z0 : 1 / (6 * ‖z₀‖) ≤ 1 / 45 := by
    rw [div_le_div_iff₀ (by linarith only [hnz0_lo, ht]) (by norm_num : (0 : ℝ) < 45)]
    linarith only [hnz0_lo, ht]
  have hcoef : (1 / 4 + σ / 2 - 1 / 2) ≤ A / 2 := by simp only [σ]; linarith only []
  have hcoef_nn : 0 ≤ 1 / 4 + σ / 2 - 1 / 2 := by simp only [σ]; linarith only [hA_lo]
  have hA2t : (A / 2) * (A / t) ≤ 4 / 15 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith only [ht]) (by norm_num : (0 : ℝ) < 15)]
    nlinarith only [hA_lo, hA_hi, htA]
  have hv_coef : (A / 2) * (|v| / t) ≤ (π / (2 * A)) * |v| := by
    have h1 : A / (2 * t) ≤ π / (2 * A) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hA_lo, hA_hi, htA, Real.two_le_pi]
    have h2 : (A / 2) * (|v| / t) = (A / (2 * t)) * |v| := by ring
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg v)
  have hhi := (abs_sub_le_iff.mp hst_z).1
  have hlo := (abs_sub_le_iff.mp hst_z0).2
  have hlog_comb : (1 / 4 + σ / 2 - 1 / 2) * Real.log ‖z‖ + (1 / 4) * Real.log ‖z₀‖ -
      (σ / 2) * Real.log (t / 2) ≤ (A / 2) * (A / t) + (A / 2) * (|v| / t) + 1 / (8 * t) := by
    have hsplit : (1 / 4 + σ / 2 - 1 / 2) * Real.log ‖z‖ + (1 / 4) * Real.log ‖z₀‖ -
        (σ / 2) * Real.log (t / 2) =
        (1 / 4 + σ / 2 - 1 / 2) * (Real.log ‖z‖ - Real.log (t / 2)) +
          (1 / 4) * (Real.log ‖z₀‖ - Real.log (t / 2)) := by ring
    rw [hsplit]
    have h1 : (1 / 4 + σ / 2 - 1 / 2) * (Real.log ‖z‖ - Real.log (t / 2)) ≤
        (A / 2) * (A / t + |v| / t) := by
      calc (1 / 4 + σ / 2 - 1 / 2) * (Real.log ‖z‖ - Real.log (t / 2))
          ≤ (1 / 4 + σ / 2 - 1 / 2) * (A / t + |v| / t) :=
            mul_le_mul_of_nonneg_left hlog_z hcoef_nn
        _ ≤ (A / 2) * (A / t + |v| / t) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
    have h1' : (A / 2) * (A / t + |v| / t) = (A / 2) * (A / t) + (A / 2) * (|v| / t) := by ring
    have h2' : (1 / 4 : ℝ) * (1 / (2 * t)) = 1 / (8 * t) := by ring
    linarith only [h1, h1', hlog_z0, h2']
  have hlog4 : (13 / 10 : ℝ) ≤ Real.log 4 := by
    refine (Real.le_log_iff_exp_le (by norm_num)).mpr ?_
    have h1 : Real.exp (13 / 10 : ℝ) ^ 10 = Real.exp 13 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h2 : Real.exp 1 ≤ 272 / 100 := by linarith only [Real.exp_one_lt_d9]
    have h3 : Real.exp 13 = (Real.exp 1 ^ 4) ^ 3 * Real.exp 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    have he4 : Real.exp 1 ^ 4 ≤ 55 := by
      have hsq : Real.exp 1 ^ 2 ≤ 74 / 10 := by nlinarith only [Real.exp_pos 1, h2]
      have h4' : Real.exp 1 ^ 4 = (Real.exp 1 ^ 2) ^ 2 := by ring
      rw [h4']; nlinarith only [hsq, sq_nonneg (Real.exp 1)]
    have h4 : Real.exp 13 ≤ (55 : ℝ) ^ 3 * (272 / 100) := by
      rw [h3]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) he4 3) h2
        (Real.exp_pos 1).le (by positivity)
    have h6 : Real.exp (13 / 10 : ℝ) ^ 10 ≤ (4 : ℝ) ^ 10 := by
      rw [h1]; linarith only [h4, (by norm_num : (55 : ℝ) ^ 3 * (272 / 100) ≤ (4 : ℝ) ^ 10)]
    by_contra hlt
    push Not at hlt
    have hpow : (4 : ℝ) ^ 10 < Real.exp (13 / 10 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith only [h6, hpow]
  have hbound : Real.log ‖Complex.Gamma z‖ - Real.log ‖Complex.Gamma z₀‖ -
      (σ / 2) * Real.log (t / 2) + (π / 4) * v ≤ Real.log 4 + (π / (2 * A)) * |v| := by
    have ht1 : 1 / (8 * t) ≤ 1 / 1440 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 1440)]; linarith only [ht]
    have hz0_arg_mul : (t / 2) * z₀.arg ≤ (π / 4) * t := by nlinarith only [ht, harg_z0]
    have hσ_pos : 0 ≤ σ / 2 := by simp only [σ]; linarith only [hA_lo]
    linarith only [hhi, hlo, him_z, hz0_arg_mul, h_abs, herr_z, herr_z0, hlog_comb, hA2t, hv_coef,
      ht1, hlog4, hσ_pos]
  calc Real.exp (Real.log ‖Complex.Gamma z‖ - Real.log ‖Complex.Gamma z₀‖ -
          (σ / 2) * Real.log (t / 2) + (π / 4) * v)
      ≤ Real.exp (Real.log 4 + (π / (2 * A)) * |v|) := Real.exp_le_exp.mpr hbound
    _ = 4 * Real.exp ((π / (2 * A)) * |v|) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]

/-- Uniform vertical-strip polynomial growth bound for `exp (gammaLogRem t (x + i v))` on
`x ∈ [0, B]`. -/
theorem norm_exp_gammaLogRem_strip_bound {t B : ℝ} (ht : 1 ≤ t) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : ℝ, 0 ≤ x → x ≤ B →
      ‖Complex.exp (gammaLogRem t ((x : ℂ) + (v : ℂ) * I))‖ ≤
        C * (|v| + (t + 2)) ^ (Nat.ceil (B + 2)) := by
  set z₀ : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hz0_pos : 0 < ‖Complex.Gamma z₀‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [z₀]))
  set m : ℕ := Nat.ceil (B + 2)
  set K : Set (ℝ × ℝ) := Icc 0 B ×ˢ Icc (-t - 2) (-t + 2)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ Complex.exp (gammaLogRem t ((p.1 : ℂ) + (p.2 : ℂ) * I))) K := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    refine ((differentiableOn_gammaLogRem t).cexp.continuousOn).comp hmap.continuousOn ?_
    intro p hp
    change -(1 / 2 : ℝ) < ((p.1 : ℂ) + (p.2 : ℂ) * I).re
    simp; linarith [hp.1.1]
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  set C₂ : ℝ := Real.pi ^ ((B + 1) / 2) *
    (Real.exp ((B + 2) ^ 2 + 2 * (B + 2) + 5) * Real.exp ((π / 4) * t)) *
    ‖Complex.Gamma z₀‖⁻¹ * max 1 ((t / 2) ^ (-(B / 2)))
  refine ⟨max (max M₁ 0) C₂, le_trans (le_max_right M₁ 0) (le_max_left _ _), ?_⟩
  intro x v hx0 hxB
  have hpow_ge1 : (1 : ℝ) ≤ (|v| + (t + 2)) ^ m :=
    one_le_pow₀ (by linarith [abs_nonneg v])
  rcases le_or_gt |t + v| 2 with htv | htv
  · have hp : (x, v) ∈ K :=
      ⟨⟨hx0, hxB⟩, by constructor <;> linarith [(abs_le.mp htv).1, (abs_le.mp htv).2]⟩
    have h1 := hM₁ (x, v) hp
    have h2 : M₁ ≤ max (max M₁ 0) C₂ := le_trans (le_max_left M₁ 0) (le_max_left _ _)
    have h3 : 0 ≤ max (max M₁ 0) C₂ := le_trans (le_max_right M₁ 0) (le_max_left _ _)
    calc ‖Complex.exp (gammaLogRem t ((x : ℂ) + (v : ℂ) * I))‖ ≤ M₁ := h1
      _ ≤ max (max M₁ 0) C₂ := h2
      _ ≤ max (max M₁ 0) C₂ * (|v| + (t + 2)) ^ m := le_mul_of_one_le_right h3 hpow_ge1
  · set u : ℂ := ((1 / 2 + x : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I
    have hu_re : u.re = 1 / 2 + x := by simp [u]
    have hu_im : u.im = t + v := by simp [u]
    have hΓℝ := norm_Gammaℝ_strip_le (u := u) (B := B + 2) (by linarith)
      (by linarith [hu_re]) (by linarith [hu_re]) (by rw [hu_im]; linarith)
    have hΓu : ‖Complex.Gamma (u / 2)‖ = Real.pi ^ (u.re / 2) * ‖Gammaℝ u‖ := by
      rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-u / 2).re = -(u.re / 2) := by simp; ring
      rw [hre, Real.rpow_neg Real.pi_pos.le, ← mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos Real.pi_pos _).ne', one_mul]
    have hz_eq : (1 / 4 : ℂ) + ((x : ℂ) + (v : ℂ) * I) / 2 + ((t / 2 : ℝ) : ℂ) * I = u / 2 := by
      apply Complex.ext <;> (simp [u]; ring)
    have hz_mem : u / 2 ∈ slitPlane := Or.inl (by simp [hu_re]; linarith)
    have hz0_mem : z₀ ∈ slitPlane := Or.inl (by simp [z₀])
    have hnorm_exp : ‖Complex.exp (gammaLogRem t ((x : ℂ) + (v : ℂ) * I))‖ =
        ‖Complex.Gamma (u / 2)‖ * ‖Complex.Gamma z₀‖⁻¹ *
          (t / 2) ^ (-(x / 2)) * Real.exp ((π / 4) * v) := by
      have hre : (gammaLogRem t ((x : ℂ) + (v : ℂ) * I)).re =
          Real.log ‖Complex.Gamma (u / 2)‖ - Real.log ‖Complex.Gamma z₀‖ -
            (x / 2) * Real.log (t / 2) + (π / 4) * v := by
        simp only [gammaLogRem, hz_eq]
        rw [sub_re, sub_re, sub_re, TauCeti.logGamma_re hz_mem, TauCeti.logGamma_re hz0_mem]
        simp
      have hΓp : 0 < ‖Complex.Gamma (u / 2)‖ :=
        norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [hu_re]; linarith))
      rw [Complex.norm_exp, hre, Real.exp_add, Real.exp_sub, Real.exp_sub,
        Real.exp_log hΓp, Real.exp_log hz0_pos,
        show Real.exp ((x / 2) * Real.log (t / 2)) = (t / 2) ^ (x / 2) by
          rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring,
        Real.rpow_neg (by linarith)]
      ring
    have hpi_le : Real.pi ^ (u.re / 2) ≤ Real.pi ^ ((B + 1) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by rw [hu_re]; linarith)
    have ht_le : (t / 2) ^ (-(x / 2)) ≤ max 1 ((t / 2) ^ (-(B / 2))) := by
      rcases le_total 1 (t / 2) with ht2 | ht2
      · refine le_trans ?_ (le_max_left _ _)
        rw [← Real.rpow_zero (t / 2)]
        exact Real.rpow_le_rpow_of_exponent_le ht2 (by linarith)
      · refine le_trans ?_ (le_max_right _ _)
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow_of_exponent_ge (by linarith) ht2 (by linarith))
    have hpow_le : (|u.im| + 2) ^ (B + 2) ≤ (|v| + (t + 2)) ^ m := by
      have him_le : |u.im| + 2 ≤ |v| + (t + 2) := by
        rw [hu_im]; linarith [abs_add_le t v, abs_of_pos (by linarith : 0 < t)]
      calc (|u.im| + 2) ^ (B + 2) ≤ (|v| + (t + 2)) ^ (B + 2) :=
            Real.rpow_le_rpow (by positivity) him_le (by linarith)
        _ ≤ (|v| + (t + 2)) ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v]) (Nat.le_ceil _)
        _ = (|v| + (t + 2)) ^ m := Real.rpow_natCast _ _
    have hexp_comb : Real.exp (-(π / 4) * |u.im|) * Real.exp ((π / 4) * v) ≤
        Real.exp ((π / 4) * t) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [hu_im]; nlinarith [le_abs_self (t + v), Real.pi_pos]
    rw [hnorm_exp, hΓu]
    have hstep1 : Real.pi ^ (u.re / 2) * ‖Gammaℝ u‖ * ‖Complex.Gamma z₀‖⁻¹ *
        (t / 2) ^ (-(x / 2)) * Real.exp ((π / 4) * v) ≤
        C₂ * (|v| + (t + 2)) ^ m := by
      have h1 : ‖Gammaℝ u‖ ≤ Real.exp ((B + 2) ^ 2 + 2 * (B + 2) + 5) *
          (|v| + (t + 2)) ^ m * Real.exp (-(π / 4) * |u.im|) :=
        hΓℝ.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le) (Real.exp_pos _).le)
      calc Real.pi ^ (u.re / 2) * ‖Gammaℝ u‖ * ‖Complex.Gamma z₀‖⁻¹ *
              (t / 2) ^ (-(x / 2)) * Real.exp ((π / 4) * v)
          ≤ Real.pi ^ ((B + 1) / 2) *
              (Real.exp ((B + 2) ^ 2 + 2 * (B + 2) + 5) * (|v| + (t + 2)) ^ m *
                Real.exp (-(π / 4) * |u.im|)) * ‖Complex.Gamma z₀‖⁻¹ *
              max 1 ((t / 2) ^ (-(B / 2))) * Real.exp ((π / 4) * v) := by gcongr
        _ = Real.pi ^ ((B + 1) / 2) * Real.exp ((B + 2) ^ 2 + 2 * (B + 2) + 5) *
              (Real.exp (-(π / 4) * |u.im|) * Real.exp ((π / 4) * v)) *
              ‖Complex.Gamma z₀‖⁻¹ * max 1 ((t / 2) ^ (-(B / 2))) * (|v| + (t + 2)) ^ m := by
            ring
        _ ≤ Real.pi ^ ((B + 1) / 2) * Real.exp ((B + 2) ^ 2 + 2 * (B + 2) + 5) *
              Real.exp ((π / 4) * t) *
              ‖Complex.Gamma z₀‖⁻¹ * max 1 ((t / 2) ^ (-(B / 2))) * (|v| + (t + 2)) ^ m := by
            gcongr
        _ = C₂ * (|v| + (t + 2)) ^ m := by simp only [C₂]; ring
    exact hstep1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end

end ExplicitPrimeAbundancy
