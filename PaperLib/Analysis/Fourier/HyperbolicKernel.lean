/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Analysis.Complex.StripResidue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Hyperbolic Poisson kernels and exact Fourier transforms

This module defines the hyperbolic Poisson kernel
`K_y(x) = sin y / (cosh x - cos y)` and its imaginary-shifted companion
`K_y^-(x) = -sin y / (cosh x + cos y)` on `ℝ`, proves their exponential decay and `L¹(ℝ)`
integrability, and evaluates their exact Fourier transforms via strip contour shifting.

## Main declarations

* `Fourier.hyperbolicPoissonKernel`, `Fourier.hyperbolicAltKernel`: hyperbolic kernels on `ℝ`.
* `Fourier.hyperbolicPoissonSymbol`, `Fourier.hyperbolicAltSymbol`: explicit Fourier symbols.
* `Fourier.integral_cexp_mul_hyperbolicPoissonKernel`,
  `Fourier.integral_cexp_mul_hyperbolicAltKernel`: exact Fourier integral evaluations.
* `Fourier.fourier_hyperbolicPoissonKernel`, `Fourier.fourier_hyperbolicAltKernel`: Mathlib
  `𝓕` forms of the Fourier transforms.

## References

* Parameshwar R. Pasnoori, Patrick Azaria, *Interplay between Symmetry Breaking and Interactions
  in a Symmetry Protected Topological Phase*, arXiv:2506.19771 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped FourierTransform

namespace Fourier

/-- Hyperbolic Poisson kernel `sin y / (cosh x - cos y)` on `ℝ`. -/
@[expose] def hyperbolicPoissonKernel (y x : ℝ) : ℝ :=
  Real.sin y / (Real.cosh x - Real.cos y)

/-- Unfolding lemma for `hyperbolicPoissonKernel`. -/
theorem hyperbolicPoissonKernel_def (y x : ℝ) :
    hyperbolicPoissonKernel y x = Real.sin y / (Real.cosh x - Real.cos y) := rfl

/-- Symmetry of `hyperbolicPoissonKernel` in `x`. -/
@[simp]
theorem hyperbolicPoissonKernel_neg (y x : ℝ) :
    hyperbolicPoissonKernel y (-x) = hyperbolicPoissonKernel y x := by
  simp [hyperbolicPoissonKernel_def, Real.cosh_neg]

/-- Vanishing at `y = π`. -/
@[simp]
theorem hyperbolicPoissonKernel_pi (x : ℝ) :
    hyperbolicPoissonKernel Real.pi x = 0 := by
  simp [hyperbolicPoissonKernel_def]

/-- Reflection identity `K_{2π - y}(x) = -K_y(x)`. -/
theorem hyperbolicPoissonKernel_two_pi_sub (y x : ℝ) :
    hyperbolicPoissonKernel (2 * Real.pi - y) x = -hyperbolicPoissonKernel y x := by
  simp only [hyperbolicPoissonKernel_def, Real.sin_two_pi_sub, Real.cos_two_pi_sub]
  ring

/-- Nonnegativity of `hyperbolicPoissonKernel y` for `0 ≤ y ≤ π`. -/
theorem hyperbolicPoissonKernel_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi) (x : ℝ) :
    0 ≤ hyperbolicPoissonKernel y x := by
  rw [hyperbolicPoissonKernel_def]
  have hsin : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 hyπ
  have hden : 0 ≤ Real.cosh x - Real.cos y := by
    linarith [Real.one_le_cosh x, Real.cos_le_one y]
  exact div_nonneg hsin hden

/-- Strict positivity of `hyperbolicPoissonKernel y` for `0 < y < π`. -/
theorem hyperbolicPoissonKernel_pos {y : ℝ} (hy0 : 0 < y) (hyπ : y < Real.pi) (x : ℝ) :
    0 < hyperbolicPoissonKernel y x := by
  rw [hyperbolicPoissonKernel_def]
  have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 hyπ
  have hcos : Real.cos y < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hy0.le, hyπ.le⟩ hy0
  have hden : 0 < Real.cosh x - Real.cos y := by linarith [Real.one_le_cosh x]
  exact div_pos hsin hden

/-- Imaginary-shifted hyperbolic kernel `-sin y / (cosh x + cos y)`. -/
@[expose] def hyperbolicAltKernel (y x : ℝ) : ℝ :=
  -(Real.sin y / (Real.cosh x + Real.cos y))

/-- Unfolding lemma for `hyperbolicAltKernel`. -/
theorem hyperbolicAltKernel_def (y x : ℝ) :
    hyperbolicAltKernel y x = -(Real.sin y / (Real.cosh x + Real.cos y)) := rfl

/-- Reduction `hyperbolicAltKernel y x = -hyperbolicPoissonKernel (π - y) x`. -/
theorem hyperbolicAltKernel_eq_neg_hyperbolicPoissonKernel (y x : ℝ) :
    hyperbolicAltKernel y x = -hyperbolicPoissonKernel (Real.pi - y) x := by
  simp only [hyperbolicAltKernel_def, hyperbolicPoissonKernel_def,
    Real.sin_pi_sub, Real.cos_pi_sub]
  ring

/-- Symmetry of `hyperbolicAltKernel` in `x`. -/
@[simp]
theorem hyperbolicAltKernel_neg (y x : ℝ) :
    hyperbolicAltKernel y (-x) = hyperbolicAltKernel y x := by
  simp [hyperbolicAltKernel_def, Real.cosh_neg]

/-- Oddness of `hyperbolicAltKernel` in `y`. -/
@[simp]
theorem hyperbolicAltKernel_neg_first (y x : ℝ) :
    hyperbolicAltKernel (-y) x = -hyperbolicAltKernel y x := by
  simp only [hyperbolicAltKernel_def, Real.sin_neg, Real.cos_neg]
  ring

/-- Vanishing at `y = 0`. -/
@[simp]
theorem hyperbolicAltKernel_zero (x : ℝ) :
    hyperbolicAltKernel 0 x = 0 := by
  simp [hyperbolicAltKernel_def]

/-- Lower bound `(1 - cos y) / 2 * cosh x ≤ cosh x - cos y` when `cos y < 1`. -/
private lemma half_one_sub_cos_mul_cosh_le {y : ℝ} (hy : Real.cos y < 1) (x : ℝ) :
    ((1 - Real.cos y) / 2) * Real.cosh x ≤ Real.cosh x - Real.cos y := by
  have h1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hc1 : -1 ≤ Real.cos y := Real.neg_one_le_cos y
  rcases le_total (Real.cos y) 0 with hc0 | hc0
  · have hpos : 0 ≤ ((1 + Real.cos y) / 2) * Real.cosh x :=
      mul_nonneg (div_nonneg (by linarith) two_pos.le) (Real.cosh_pos x).le
    linarith
  · have hmul : (1 + Real.cos y) / 2 ≤ ((1 + Real.cos y) / 2) * Real.cosh x :=
      le_mul_of_one_le_right (div_nonneg (by linarith) two_pos.le) h1
    linarith

/-- For `0 < y < 2π`, `cos y < 1`. -/
theorem cos_lt_one_of_mem_Ioo {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2 * Real.pi) :
    Real.cos y < 1 := by
  rcases le_total y Real.pi with hyπ | hπy
  · simpa [Real.cos_zero] using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hy0.le, hyπ⟩ hy0
  · have h2 : 0 < 2 * Real.pi - y := by linarith
    have h2π : 2 * Real.pi - y ≤ Real.pi := by linarith
    have hlt : Real.cos (2 * Real.pi - y) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h2.le, h2π⟩ h2
    simpa [Real.cos_two_pi_sub, Real.cos_zero] using hlt

/-- Continuity of `hyperbolicPoissonKernel y` when `cos y < 1`. -/
theorem continuous_hyperbolicPoissonKernel {y : ℝ} (hy : Real.cos y < 1) :
    Continuous (hyperbolicPoissonKernel y) := by
  refine continuous_const.div (Real.continuous_cosh.sub continuous_const) fun x ↦ ?_
  have h : 0 < Real.cosh x - Real.cos y := by linarith [Real.one_le_cosh x]
  exact h.ne'

/-- Continuity of `hyperbolicAltKernel y` when `-1 < cos y`. -/
theorem continuous_hyperbolicAltKernel {y : ℝ} (hy : -1 < Real.cos y) :
    Continuous (hyperbolicAltKernel y) := by
  refine (continuous_const.div (Real.continuous_cosh.add continuous_const) fun x ↦ ?_).neg
  have h : 0 < Real.cosh x + Real.cos y := by linarith [Real.one_le_cosh x]
  exact h.ne'

/-- Uniform bound on `|hyperbolicPoissonKernel y x|`. -/
theorem abs_hyperbolicPoissonKernel_le {y : ℝ} (hy : Real.cos y < 1) (x : ℝ) :
    |hyperbolicPoissonKernel y x| ≤ |Real.sin y| / (1 - Real.cos y) := by
  rw [hyperbolicPoissonKernel_def, abs_div]
  have hden : 0 < 1 - Real.cos y := sub_pos.mpr hy
  have hden_x : 1 - Real.cos y ≤ Real.cosh x - Real.cos y := by linarith [Real.one_le_cosh x]
  rw [abs_of_pos (lt_of_lt_of_le hden hden_x)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hden hden_x

/-- Exponential decay `|K_y(x)| ≤ (4 |sin y| / (1 - cos y)) * exp (-|x|)`. -/
theorem abs_hyperbolicPoissonKernel_le_exp {y : ℝ} (hy : Real.cos y < 1) (x : ℝ) :
    |hyperbolicPoissonKernel y x| ≤ (4 * |Real.sin y| / (1 - Real.cos y)) * Real.exp (-|x|) := by
  rw [hyperbolicPoissonKernel_def, abs_div]
  have h1 : 0 < 1 - Real.cos y := sub_pos.mpr hy
  have hlow : ((1 - Real.cos y) / 2) * Real.cosh x ≤ Real.cosh x - Real.cos y :=
    half_one_sub_cos_mul_cosh_le hy x
  have hcosh_exp : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]
      linarith [Real.exp_pos x]
  have hexp_low : ((1 - Real.cos y) / 4) * Real.exp |x| ≤ Real.cosh x - Real.cos y := by
    calc ((1 - Real.cos y) / 4) * Real.exp |x|
        = ((1 - Real.cos y) / 2) * (Real.exp |x| / 2) := by ring
      _ ≤ ((1 - Real.cos y) / 2) * Real.cosh x :=
          mul_le_mul_of_nonneg_left hcosh_exp (by positivity)
      _ ≤ Real.cosh x - Real.cos y := hlow
  have hpos_low : 0 < ((1 - Real.cos y) / 4) * Real.exp |x| := by positivity
  have habs_den : ((1 - Real.cos y) / 4) * Real.exp |x| ≤ |Real.cosh x - Real.cos y| :=
    le_trans hexp_low (le_abs_self _)
  calc |Real.sin y| / |Real.cosh x - Real.cos y|
      ≤ |Real.sin y| / (((1 - Real.cos y) / 4) * Real.exp |x|) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hpos_low habs_den
    _ = (4 * |Real.sin y| / (1 - Real.cos y)) * Real.exp (-|x|) := by
        rw [Real.exp_neg]
        field_simp [h1.ne']

/-- Integrability of `hyperbolicPoissonKernel y` when `cos y < 1`. -/
theorem integrable_hyperbolicPoissonKernel {y : ℝ} (hy : Real.cos y < 1) :
    Integrable (hyperbolicPoissonKernel y) := by
  have hint : Integrable (fun x : ℝ ↦
      (4 * |Real.sin y| / (1 - Real.cos y)) * Real.exp (-(1 * |x|))) :=
    (TauCeti.integrable_exp_neg_mul_abs (a := 1) one_pos).const_mul _
  refine hint.mono (continuous_hyperbolicPoissonKernel hy).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, one_mul, Real.norm_of_nonneg (mul_nonneg (by
    have h1 : 0 < 1 - Real.cos y := sub_pos.mpr hy
    positivity) (Real.exp_pos _).le)]
  exact abs_hyperbolicPoissonKernel_le_exp hy x

/-- Integrability of `hyperbolicAltKernel y` when `-1 < cos y`. -/
theorem integrable_hyperbolicAltKernel {y : ℝ} (hy : -1 < Real.cos y) :
    Integrable (hyperbolicAltKernel y) := by
  have hcos : Real.cos (Real.pi - y) < 1 := by
    rw [Real.cos_pi_sub]
    linarith
  have h := (integrable_hyperbolicPoissonKernel hcos).neg
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (hyperbolicAltKernel_eq_neg_hyperbolicPoissonKernel y x).symm

/-- Explicit Fourier symbol `2π * sinh((π - y) * ω) / sinh(π * ω)` (with value `2(π - y)` at
`ω = 0`). -/
@[expose] def hyperbolicPoissonSymbol (y ω : ℝ) : ℝ :=
  if ω = 0 then 2 * (Real.pi - y)
  else 2 * Real.pi * Real.sinh ((Real.pi - y) * ω) / Real.sinh (Real.pi * ω)

/-- Unfolding lemma for `hyperbolicPoissonSymbol`. -/
theorem hyperbolicPoissonSymbol_def (y ω : ℝ) :
    hyperbolicPoissonSymbol y ω =
      if ω = 0 then 2 * (Real.pi - y)
      else 2 * Real.pi * Real.sinh ((Real.pi - y) * ω) / Real.sinh (Real.pi * ω) := rfl

/-- Value of `hyperbolicPoissonSymbol` at `ω = 0`. -/
@[simp]
theorem hyperbolicPoissonSymbol_zero (y : ℝ) :
    hyperbolicPoissonSymbol y 0 = 2 * (Real.pi - y) := by
  simp [hyperbolicPoissonSymbol_def]

/-- Value of `hyperbolicPoissonSymbol` away from `ω = 0`. -/
theorem hyperbolicPoissonSymbol_of_ne {y ω : ℝ} (hω : ω ≠ 0) :
    hyperbolicPoissonSymbol y ω =
      2 * Real.pi * Real.sinh ((Real.pi - y) * ω) / Real.sinh (Real.pi * ω) := by
  simp [hyperbolicPoissonSymbol_def, hω]

/-- Evenness of `hyperbolicPoissonSymbol` in `ω`. -/
@[simp]
theorem hyperbolicPoissonSymbol_neg (y ω : ℝ) :
    hyperbolicPoissonSymbol y (-ω) = hyperbolicPoissonSymbol y ω := by
  by_cases hω : ω = 0
  · subst hω
    simp
  · rw [hyperbolicPoissonSymbol_of_ne (neg_ne_zero.mpr hω),
      hyperbolicPoissonSymbol_of_ne hω]
    simp only [mul_neg, Real.sinh_neg]
    ring

/-- Reflection identity `hyperbolicPoissonSymbol (2π - y) ω = -hyperbolicPoissonSymbol y ω`. -/
theorem hyperbolicPoissonSymbol_two_pi_sub (y ω : ℝ) :
    hyperbolicPoissonSymbol (2 * Real.pi - y) ω = -hyperbolicPoissonSymbol y ω := by
  by_cases hω : ω = 0
  · subst hω
    simp
    ring
  · rw [hyperbolicPoissonSymbol_of_ne hω, hyperbolicPoissonSymbol_of_ne hω]
    have harg : (Real.pi - (2 * Real.pi - y)) * ω = -((Real.pi - y) * ω) := by ring
    rw [harg, Real.sinh_neg]
    ring

/-- Fourier symbol `-2π * sinh(y * ω) / sinh(π * ω)` for `hyperbolicAltKernel y`. -/
@[expose] def hyperbolicAltSymbol (y ω : ℝ) : ℝ :=
  if ω = 0 then -(2 * y)
  else -(2 * Real.pi * Real.sinh (y * ω) / Real.sinh (Real.pi * ω))

/-- Unfolding lemma for `hyperbolicAltSymbol`. -/
theorem hyperbolicAltSymbol_def (y ω : ℝ) :
    hyperbolicAltSymbol y ω =
      if ω = 0 then -(2 * y)
      else -(2 * Real.pi * Real.sinh (y * ω) / Real.sinh (Real.pi * ω)) := rfl

/-- Reduction `hyperbolicAltSymbol y ω = -hyperbolicPoissonSymbol (π - y) ω`. -/
theorem hyperbolicAltSymbol_eq_neg_hyperbolicPoissonSymbol (y ω : ℝ) :
    hyperbolicAltSymbol y ω = -hyperbolicPoissonSymbol (Real.pi - y) ω := by
  by_cases hω : ω = 0
  · subst hω
    simp [hyperbolicAltSymbol_def]
  · simp [hyperbolicAltSymbol_def, hyperbolicPoissonSymbol_of_ne hω, hω]

/-- Value of `hyperbolicAltSymbol` at `ω = 0`. -/
@[simp]
theorem hyperbolicAltSymbol_zero (y : ℝ) :
    hyperbolicAltSymbol y 0 = -(2 * y) := by
  simp [hyperbolicAltSymbol_def]

/-- Evenness of `hyperbolicAltSymbol` in `ω`. -/
@[simp]
theorem hyperbolicAltSymbol_neg (y ω : ℝ) :
    hyperbolicAltSymbol y (-ω) = hyperbolicAltSymbol y ω := by
  simp [hyperbolicAltSymbol_eq_neg_hyperbolicPoissonSymbol]

private lemma normSq_cosh_eq (a b : ℝ) :
    ‖Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh a ^ 2 + Real.cos b ^ 2 := by
  have hcosh : Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.cosh a * Real.cos b : ℝ) : ℂ) + ((Real.sinh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hcosh, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have h1 : Real.cosh a ^ 2 = Real.sinh a ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq a]
  have h2 : Real.sin b ^ 2 + Real.cos b ^ 2 = 1 := Real.sin_sq_add_cos_sq b
  nlinarith

private lemma abs_sinh_le_norm_cosh (z : ℂ) :
    |Real.sinh z.re| ≤ ‖Complex.cosh z‖ := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hsq : Real.sinh z.re ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
    conv_rhs => rw [hz, normSq_cosh_eq]
    linarith [sq_nonneg (Real.cos z.im)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma tendsto_sinh_atTop' : Tendsto Real.sinh atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨r, hr⟩ := (tendsto_atTop_atTop.mp Real.tendsto_exp_atTop) (2 * max b 0 + 1)
  refine ⟨max r 0, fun x hx ↦ ?_⟩
  have hxr : r ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have hexp : 2 * max b 0 + 1 ≤ Real.exp x := hr x hxr
  have hneg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]
  linarith [le_max_left b 0]

private lemma cosh_eq_cos_of_strip {y : ℝ} (hy0 : 0 < y) (hyπ : y < Real.pi)
    {z : ℂ} (hlo : -(y / 2) < z.im) (hhi : z.im < 2 * Real.pi + y / 2)
    (heq : Complex.cosh z = (Real.cos y : ℂ)) :
    z = (y : ℂ) * Complex.I ∨ z = ((2 * Real.pi - y : ℝ) : ℂ) * Complex.I := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hcosh : Complex.cosh z =
      ((Real.cosh z.re * Real.cos z.im : ℝ) : ℂ) +
        ((Real.sinh z.re * Real.sin z.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [hz]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hcosh] at heq
  have him : Real.sinh z.re * Real.sin z.im = 0 := by
    have h := congrArg Complex.im heq
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im] at h
    linarith
  have hre : Real.cosh z.re * Real.cos z.im = Real.cos y := by
    have h := congrArg Complex.re heq
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re] at h
    linarith
  have hcos_y_gt : -1 < Real.cos y := by
    simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hy0.le, hyπ.le⟩
      (Set.right_mem_Icc.mpr Real.pi_pos.le) hyπ
  have hcos_y_lt : Real.cos y < 1 := cos_lt_one_of_mem_Ioo hy0 (by linarith [Real.pi_pos])
  rcases mul_eq_zero.mp him with hsinh | hsin
  · have hx : z.re = 0 := by
      have h0 : Real.sinh z.re = Real.sinh 0 := by simpa using hsinh
      exact Real.sinh_strictMono.injective h0
    have hcos_eq : Real.cos z.im = Real.cos y := by
      simpa [hx] using hre
    have him_eq : z.im = y ∨ z.im = 2 * Real.pi - y := by
      rcases lt_or_ge z.im 0 with hneg | hnn
      · exfalso
        have hpos : 0 < -z.im := by linarith
        have hle : -z.im ≤ Real.pi := by linarith
        have hlt : -z.im < y := by linarith
        have := Real.strictAntiOn_cos ⟨hpos.le, hle⟩ ⟨hy0.le, hyπ.le⟩ hlt
        rw [Real.cos_neg] at this
        linarith
      · rcases le_or_gt z.im Real.pi with hle | hgt
        · left
          exact Real.strictAntiOn_cos.injOn ⟨hnn, hle⟩ ⟨hy0.le, hyπ.le⟩ hcos_eq
        · rcases le_or_gt z.im (2 * Real.pi) with h2le | h2gt
          · right
            have hmem : 2 * Real.pi - z.im ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
            have hce : Real.cos (2 * Real.pi - z.im) = Real.cos y := by
              simpa [Real.cos_two_pi_sub] using hcos_eq
            have heq' := Real.strictAntiOn_cos.injOn hmem ⟨hy0.le, hyπ.le⟩ hce
            linarith
          · exfalso
            have hpos : 0 < z.im - 2 * Real.pi := by linarith
            have hle' : z.im - 2 * Real.pi ≤ Real.pi := by linarith
            have hlt : z.im - 2 * Real.pi < y := by linarith
            have := Real.strictAntiOn_cos ⟨hpos.le, hle'⟩ ⟨hy0.le, hyπ.le⟩ hlt
            have hce : Real.cos (z.im - 2 * Real.pi) = Real.cos y := by
              rw [show z.im - 2 * Real.pi = -(2 * Real.pi - z.im) by ring,
                Real.cos_neg, Real.cos_two_pi_sub, hcos_eq]
            linarith
    rcases him_eq with h1 | h2
    · left
      rw [hz, hx, h1]
      simp
    · right
      rw [hz, hx, h2]
      simp
  · exfalso
    have hcos_sq : Real.cos z.im ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq z.im, show Real.sin z.im ^ 2 = 0 by simp [hsin]]
    rcases sq_eq_one_iff.mp hcos_sq with h1 | hm1
    · have hc : Real.cosh z.re = Real.cos y := by simpa [h1] using hre
      linarith [Real.one_le_cosh z.re]
    · have hc : -Real.cosh z.re = Real.cos y := by simpa [hm1] using hre
      linarith [Real.one_le_cosh z.re]

private lemma cexp_mul_hyperbolicPoisson_ne_zero {y ω : ℝ} (hy0 : 0 < y) (hyπ : y < Real.pi)
    (hω : ω ≠ 0) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (hyperbolicPoissonKernel y x : ℂ) =
      (hyperbolicPoissonSymbol y ω : ℂ) := by
  let U : Set ℂ := {z : ℂ | -(y / 2) < z.im ∧ z.im < 2 * Real.pi + y / 2}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have hstrip : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 2 * Real.pi → z ∈ U := fun z h1 h2 ↦
    ⟨by linarith, by linarith⟩
  let z₁ : ℂ := (y : ℂ) * Complex.I
  let z₂ : ℂ := ((2 * Real.pi - y : ℝ) : ℂ) * Complex.I
  let S : Finset ℂ := {z₁, z₂}
  have hz12 : z₁ ≠ z₂ := by
    intro h
    have := congrArg Complex.im h
    simp only [z₁, z₂, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at this
    linarith
  have hS : ∀ s ∈ S, 0 < s.im ∧ s.im < 2 * Real.pi := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp only [z₁, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      exact ⟨hy0, by linarith [Real.pi_pos]⟩
    · simp only [z₂, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      exact ⟨by linarith, by linarith⟩
  let g : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (ω : ℂ) * z) * (Real.sin y : ℂ)
  let h : ℂ → ℂ := fun z ↦ Complex.cosh z - (Real.cos y : ℂ)
  let f : ℂ → ℂ := fun z ↦ g z / h z
  have hg_an : ∀ z : ℂ, AnalyticAt ℂ g z := fun z ↦
    ((analyticAt_const.mul analyticAt_id).cexp).mul analyticAt_const
  have hh_an : ∀ z : ℂ, AnalyticAt ℂ h z := fun z ↦
    (Complex.analyticAt_cosh).sub analyticAt_const
  have hden_ne : ∀ z ∈ U \ (S : Set ℂ), h z ≠ 0 := by
    intro z hz heq
    have heq' : Complex.cosh z = (Real.cos y : ℂ) := sub_eq_zero.mp heq
    rcases cosh_eq_cos_of_strip hy0 hyπ hz.1.1 hz.1.2 heq' with rfl | rfl
    · exact hz.2 (by simp [S, z₁])
    · exact hz.2 (by simp [S, z₂])
  have hf_diff : DifferentiableOn ℂ f (U \ (S : Set ℂ)) := fun z hz ↦
    ((hg_an z).differentiableAt.div
      (hh_an z).differentiableAt (hden_ne z hz)).differentiableWithinAt
  have hf_mero : ∀ s ∈ S, MeromorphicAt f s := fun s _ ↦
    Complex.meromorphicAt_div_of_analyticAt (hg_an s) (hh_an s)
  have hcos_lt : Real.cos y < 1 := cos_lt_one_of_mem_Ioo hy0 (by linarith [Real.pi_pos])
  have hf_real_eq : ∀ x : ℝ, f (x : ℂ) =
      Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (hyperbolicPoissonKernel y x : ℂ) := by
    intro x
    simp only [f, g, h, hyperbolicPoissonKernel_def, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sub]
    rw [mul_div_assoc, ← Complex.ofReal_div]
    ring_nf
  have hf_bot : Integrable (fun x : ℝ ↦ f (x : ℂ)) := by
    have hint : Integrable (fun x : ℝ ↦ (hyperbolicPoissonKernel y x : ℂ)) :=
      (integrable_hyperbolicPoissonKernel hcos_lt).ofReal
    have hint2 : Integrable (fun x : ℝ ↦
        Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (hyperbolicPoissonKernel y x : ℂ)) := by
      refine hint.bdd_mul (c := (1 : ℝ)) ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
      · exact ((continuous_const.mul Complex.continuous_ofReal |>.mul
          continuous_const).cexp).aestronglyMeasurable
      · have hre : (Complex.I * (x : ℂ) * (ω : ℂ)).re = 0 := by simp
        rw [Complex.norm_exp, hre, Real.exp_zero]
    exact hint2.congr (Filter.Eventually.of_forall fun x ↦ (hf_real_eq x).symm)
  have hf_shift : ∀ x : ℝ, f ((x : ℂ) + (2 * Real.pi : ℝ) * Complex.I) =
      Complex.exp (-(2 * Real.pi * ω : ℝ) : ℂ) * f (x : ℂ) := by
    intro x
    have hcosh_per :
        Complex.cosh ((x : ℂ) + (2 * Real.pi : ℝ) * Complex.I) = Complex.cosh (x : ℂ) := by
      rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_pi, Real.sin_two_pi]
      simp
    simp only [f, g, h, hcosh_per]
    have hexp : Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) + (2 * Real.pi : ℝ) * Complex.I)) =
        Complex.exp (-(2 * Real.pi * ω : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hexp]
    ring
  have hf_top : Integrable (fun x : ℝ ↦ f ((x : ℂ) + (2 * Real.pi : ℝ) * Complex.I)) :=
    (hf_bot.const_mul _).congr (Filter.Eventually.of_forall fun x ↦ (hf_shift x).symm)
  let C : ℝ := Real.exp (2 * Real.pi * |ω|) * |Real.sin y|
  let M : ℝ → ℝ := fun R ↦ C / (Real.sinh R - 1)
  have hM : Tendsto M atTop (𝓝 0) := by
    have hden : Tendsto (fun R : ℝ ↦ Real.sinh R - 1) atTop atTop :=
      tendsto_atTop_mono (fun R ↦ le_refl _) (tendsto_sinh_atTop'.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop hden
  have hbound_pos : ∀ᶠ (R : ℝ) in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖f ((R : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M R := by
    rw [eventually_atTop]
    obtain ⟨R₀, hR₀⟩ := (tendsto_atTop_atTop.mp tendsto_sinh_atTop') 2
    refine ⟨max R₀ 0, fun R hR t ht ↦ ?_⟩
    have hR2 : 2 ≤ Real.sinh R := hR₀ R (le_trans (le_max_left _ _) hR)
    have hsinh_pos : 0 < Real.sinh R - 1 := by linarith
    have hnum : ‖g ((R : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
      simp only [g, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (Complex.I * (ω : ℂ) * ((R : ℂ) + (t : ℂ) * Complex.I)).re = -(ω * t) := by
        simp [Complex.mul_re]
      rw [hre]
      have hle : -(ω * t) ≤ 2 * Real.pi * |ω| := by
        calc -(ω * t) ≤ |-(ω * t)| := le_abs_self _
          _ = |ω| * |t| := by rw [abs_neg, abs_mul]
          _ = |ω| * t := by rw [abs_of_nonneg ht.1]
          _ ≤ |ω| * (2 * Real.pi) := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
          _ = 2 * Real.pi * |ω| := by ring
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (abs_nonneg _)
    have hden_ge : Real.sinh R - 1 ≤ ‖h ((R : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have hc : Real.sinh R ≤ ‖Complex.cosh ((R : ℂ) + (t : ℂ) * Complex.I)‖ := by
        have h1 := abs_sinh_le_norm_cosh ((R : ℂ) + (t : ℂ) * Complex.I)
        have hre : ((R : ℂ) + (t : ℂ) * Complex.I).re = R := by simp
        rw [hre, abs_of_nonneg (by linarith)] at h1
        exact h1
      have hcos : ‖(Real.cos y : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one y
      have htri : ‖Complex.cosh ((R : ℂ) + (t : ℂ) * Complex.I)‖ - ‖(Real.cos y : ℂ)‖ ≤
          ‖Complex.cosh ((R : ℂ) + (t : ℂ) * Complex.I) - (Real.cos y : ℂ)‖ :=
        norm_sub_norm_le _ _
      exact le_trans (by linarith) htri
    rw [show ‖f ((R : ℂ) + (t : ℂ) * Complex.I)‖ =
        ‖g ((R : ℂ) + (t : ℂ) * Complex.I)‖ / ‖h ((R : ℂ) + (t : ℂ) * Complex.I)‖ by simp [f]]
    exact div_le_div₀ (by positivity) hnum hsinh_pos hden_ge
  let fLeft : ℂ → ℂ := fun z ↦ f (((-z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)
  have hbound_neg : ∀ᶠ (R : ℝ) in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖fLeft ((R : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M R := by
    rw [eventually_atTop]
    obtain ⟨R₀, hR₀⟩ := (tendsto_atTop_atTop.mp tendsto_sinh_atTop') 2
    refine ⟨max R₀ 0, fun R hR t ht ↦ ?_⟩
    have hR2 : 2 ≤ Real.sinh R := hR₀ R (le_trans (le_max_left _ _) hR)
    have hsinh_pos : 0 < Real.sinh R - 1 := by linarith
    have hre_z : ((R : ℂ) + (t : ℂ) * Complex.I).re = R := by simp
    have him_z : ((R : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    simp only [fLeft, hre_z, him_z]
    have hnum : ‖g ((-R : ℝ) + (t : ℂ) * Complex.I)‖ ≤ C := by
      simp only [g, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (Complex.I * (ω : ℂ) * ((-R : ℝ) + (t : ℂ) * Complex.I)).re = -(ω * t) := by
        simp [Complex.mul_re]
      rw [hre]
      have hle : -(ω * t) ≤ 2 * Real.pi * |ω| := by
        calc -(ω * t) ≤ |-(ω * t)| := le_abs_self _
          _ = |ω| * |t| := by rw [abs_neg, abs_mul]
          _ = |ω| * t := by rw [abs_of_nonneg ht.1]
          _ ≤ |ω| * (2 * Real.pi) := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
          _ = 2 * Real.pi * |ω| := by ring
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (abs_nonneg _)
    have hden_ge : Real.sinh R - 1 ≤ ‖h ((-R : ℝ) + (t : ℂ) * Complex.I)‖ := by
      have hc : Real.sinh R ≤ ‖Complex.cosh ((-R : ℝ) + (t : ℂ) * Complex.I)‖ := by
        have h1 := abs_sinh_le_norm_cosh ((-R : ℝ) + (t : ℂ) * Complex.I)
        have hre : ((-R : ℝ) + (t : ℂ) * Complex.I).re = -R := by simp
        rw [hre, Real.sinh_neg, abs_neg, abs_of_nonneg (by linarith)] at h1
        exact h1
      have hcos : ‖(Real.cos y : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one y
      have htri : ‖Complex.cosh ((-R : ℝ) + (t : ℂ) * Complex.I)‖ - ‖(Real.cos y : ℂ)‖ ≤
          ‖Complex.cosh ((-R : ℝ) + (t : ℂ) * Complex.I) - (Real.cos y : ℂ)‖ :=
        norm_sub_norm_le _ _
      exact le_trans (by linarith) htri
    rw [show ‖f ((-R : ℝ) + (t : ℂ) * Complex.I)‖ =
        ‖g ((-R : ℝ) + (t : ℂ) * Complex.I)‖ / ‖h ((-R : ℝ) + (t : ℂ) * Complex.I)‖ by simp [f]]
    exact div_le_div₀ (by positivity) hnum hsinh_pos hden_ge
  have hf_right := Complex.tendsto_vertical_integral_of_norm_le (by positivity) hM hbound_pos
  have hf_left_aux := Complex.tendsto_vertical_integral_of_norm_le (by positivity) hM hbound_neg
  have hf_left : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi),
      f ((-R : ℝ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine hf_left_aux.congr fun R ↦ ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [fLeft]
  have hcontour := Complex.strip_contour_shift_residue (by positivity : 0 < 2 * Real.pi)
    hU hstrip hS hf_diff hf_mero hf_bot hf_top hf_right hf_left
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 hyπ
  have hderiv_h : ∀ z : ℂ, deriv h z = Complex.sinh z := fun z ↦
    ((Complex.hasDerivAt_cosh z).sub_const _).deriv
  have hres1 : TauCeti.Contour.residue f z₁ =
      -Complex.I * Complex.exp (-(y * ω : ℝ) : ℂ) := by
    have hh0 : h z₁ = 0 := by
      simp only [h, z₁, Complex.cosh_mul_I, ← Complex.ofReal_cos, sub_self]
    have hhd : deriv h z₁ ≠ 0 := by
      rw [hderiv_h, Complex.sinh_mul_I, ← Complex.ofReal_sin]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsin_pos.ne') Complex.I_ne_zero
    rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (hg_an z₁) (hh_an z₁) hh0 hhd,
      hderiv_h, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    have hg1 : g z₁ = Complex.exp (-(y * ω : ℝ) : ℂ) * (Real.sin y : ℂ) := by
      simp only [g, z₁]
      congr 1
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring_nf
    rw [hg1]
    have hsinC : (Real.sin y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    field_simp [hsinC, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  have hres2 : TauCeti.Contour.residue f z₂ =
      Complex.I * Complex.exp (-((2 * Real.pi - y) * ω : ℝ) : ℂ) := by
    have hh0 : h z₂ = 0 := by
      simp only [h, z₂, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_two_pi_sub, sub_self]
    have hhd : deriv h z₂ ≠ 0 := by
      rw [hderiv_h, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_two_pi_sub,
        Complex.ofReal_neg, neg_mul]
      exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
        Complex.I_ne_zero)
    rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (hg_an z₂) (hh_an z₂) hh0 hhd,
      hderiv_h, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_two_pi_sub, Complex.ofReal_neg]
    have hg2 : g z₂ = Complex.exp (-((2 * Real.pi - y) * ω : ℝ) : ℂ) * (Real.sin y : ℂ) := by
      simp only [g, z₂]
      congr 1
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring_nf
    rw [hg2]
    have hsinC : (Real.sin y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    calc Complex.exp (-((2 * Real.pi - y) * ω : ℝ) : ℂ) * (Real.sin y : ℂ) /
          (-(Real.sin y : ℂ) * Complex.I)
        = ((Real.sin y : ℂ) / (-(Real.sin y : ℂ))) * (Complex.I⁻¹) *
            Complex.exp (-((2 * Real.pi - y) * ω : ℝ) : ℂ) := by ring
      _ = Complex.I * Complex.exp (-((2 * Real.pi - y) * ω : ℝ) : ℂ) := by
            rw [div_neg, div_self hsinC, Complex.inv_I]
            ring
  have hsum : ∑ s ∈ S, TauCeti.Contour.residue f s =
      -Complex.I * Complex.exp (-(y * ω : ℝ) : ℂ) +
        Complex.I * Complex.exp (-((2 * Real.pi - y) * ω : ℝ) : ℂ) := by
    rw [Finset.sum_pair hz12, hres1, hres2]
  have htop_eq : (∫ x : ℝ, f ((x : ℂ) + (2 * Real.pi : ℝ) * Complex.I)) =
      Complex.exp (-(2 * Real.pi * ω : ℝ) : ℂ) * (∫ x : ℝ, f (x : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hf_shift x)
  rw [htop_eq, hsum] at hcontour
  have hlhs : (∫ x : ℝ, f (x : ℂ)) -
        Complex.exp (-(2 * Real.pi * ω : ℝ) : ℂ) * (∫ x : ℝ, f (x : ℂ)) =
      (1 - Complex.exp (-(2 * Real.pi * ω : ℝ) : ℂ)) * (∫ x : ℝ, f (x : ℂ)) := by ring
  have hrhs : 2 * (Real.pi : ℂ) * Complex.I *
      (-Complex.I * Complex.exp (-(y * ω : ℝ) : ℂ) +
        Complex.I * Complex.exp (-((2 * Real.pi - y) * ω : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) *
        (Complex.exp (-(y * ω : ℝ) : ℂ) - Complex.exp (-((2 * Real.pi - y) * ω : ℝ) : ℂ)) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hlhs, hrhs] at hcontour
  have hfactor_ne : 1 - Complex.exp (-(2 * Real.pi * ω : ℝ) : ℂ) ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    have hexp_re : Complex.exp (-(2 * Real.pi * ω : ℝ) : ℂ) =
        (Real.exp (-(2 * Real.pi * ω)) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_exp]
    rw [hexp_re, Complex.ofReal_re] at hre
    have hexp_eq : Real.exp (-(2 * Real.pi * ω)) = 1 := by linarith
    have harg0 : -(2 * Real.pi * ω) = 0 := by
      have hlog := congrArg Real.log hexp_eq
      simpa using hlog
    have : ω = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp harg0) with h2pi | hω0
      · exfalso; linarith [Real.pi_pos]
      · exact hω0
    exact hω this
  have hmul : (1 - Complex.exp (-(2 * Real.pi * ω : ℝ) : ℂ)) * (hyperbolicPoissonSymbol y ω : ℂ) =
      2 * (Real.pi : ℂ) *
        (Complex.exp (-(y * ω : ℝ) : ℂ) - Complex.exp (-((2 * Real.pi - y) * ω : ℝ) : ℂ)) := by
    rw [hyperbolicPoissonSymbol_of_ne hω]
    have hsinh_ne : Real.sinh (Real.pi * ω) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hω)
    have hcsinh : ∀ w : ℂ, Complex.sinh w = (Complex.exp w - Complex.exp (-w)) / 2 := fun w ↦
      (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr (by rw [mul_comm, Complex.two_sinh])
    let A : ℂ := Complex.exp ((Real.pi : ℂ) * (ω : ℂ))
    let B : ℂ := Complex.exp (((Real.pi : ℂ) - (y : ℂ)) * (ω : ℂ))
    have hA_ne : A ≠ 0 := Complex.exp_ne_zero _
    have hB_ne : B ≠ 0 := Complex.exp_ne_zero _
    have hsub_ne : A - A⁻¹ ≠ 0 := by
      have hs0 : (Real.sinh (Real.pi * ω) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinh_ne
      rw [Complex.ofReal_sinh, hcsinh, Complex.ofReal_mul, Complex.exp_neg] at hs0
      intro h0
      apply hs0
      change (A - A⁻¹) / 2 = 0
      rw [h0, zero_div]
    have hA2 : -1 + A ^ 2 ≠ 0 := by
      have hm : A * (A - A⁻¹) = -1 + A ^ 2 := by field_simp [hA_ne]; ring
      rw [← hm]
      exact mul_ne_zero hA_ne hsub_ne
    have hexp1 : Complex.exp (-(2 * (Real.pi : ℂ) * (ω : ℂ))) = A⁻¹ * A⁻¹ := by
      dsimp [A]
      rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1; ring
    have hexp2 : Complex.exp (-((y : ℂ) * (ω : ℂ))) = A⁻¹ * B := by
      dsimp [A, B]
      rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1; ring
    have hexp3 : Complex.exp (-((2 * (Real.pi : ℂ) - (y : ℂ)) * (ω : ℂ))) = A⁻¹ * B⁻¹ := by
      dsimp [A, B]
      rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; ring
    push_cast
    rw [hcsinh (((Real.pi : ℂ) - (y : ℂ)) * (ω : ℂ)), hcsinh ((Real.pi : ℂ) * (ω : ℂ)),
      hexp1, hexp2, hexp3, Complex.exp_neg, Complex.exp_neg]
    change (1 - A⁻¹ * A⁻¹) * (2 * (Real.pi : ℂ) * ((B - B⁻¹) / 2) / ((A - A⁻¹) / 2)) =
      2 * (Real.pi : ℂ) * (A⁻¹ * B - A⁻¹ * B⁻¹)
    field_simp [hA_ne, hB_ne, hsub_ne]
    trans (-1 + B ^ 2) * ((-1 + A ^ 2) * (-1 + A ^ 2)⁻¹)
    · ring
    · rw [mul_inv_cancel₀ hA2, mul_one]; ring
  have heq_f := mul_left_cancel₀ hfactor_ne (hcontour.trans hmul.symm)
  calc (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (hyperbolicPoissonKernel y x : ℂ))
      = ∫ x : ℝ, f (x : ℂ) := MeasureTheory.integral_congr_ae
          (Filter.Eventually.of_forall fun x ↦ (hf_real_eq x).symm)
    _ = (hyperbolicPoissonSymbol y ω : ℂ) := heq_f

private lemma continuous_cexp_mul_hyperbolicPoisson {y : ℝ} (hy : Real.cos y < 1) :
    Continuous (fun ω : ℝ ↦ ∫ x : ℝ,
      Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (hyperbolicPoissonKernel y x : ℂ)) := by
  refine MeasureTheory.continuous_of_dominated
    (bound := fun x : ℝ ↦ |hyperbolicPoissonKernel y x|) ?_ (fun ω ↦ ?_)
    ((integrable_hyperbolicPoissonKernel hy).abs) ?_
  · intro ω
    have hcont : Continuous (fun x : ℝ ↦
        Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (hyperbolicPoissonKernel y x : ℂ)) :=
      ((continuous_const.mul Complex.continuous_ofReal |>.mul continuous_const).cexp).mul
        (Complex.continuous_ofReal.comp (continuous_hyperbolicPoissonKernel hy))
    exact hcont.aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (Complex.I * (x : ℂ) * (ω : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
  · filter_upwards with x
    exact ((continuous_const.mul Complex.continuous_ofReal).cexp).mul continuous_const

/-- Exact Fourier transform `∫ x, exp (I * x * ω) * K_y(x) = 2π * sinh((π - y) * ω) / sinh(π * ω)`
for `0 < y < 2π` and all `ω : ℝ` (taking the smooth limit `2(π - y)` at `ω = 0`). -/
theorem integral_cexp_mul_hyperbolicPoissonKernel {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2 * Real.pi)
    (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (hyperbolicPoissonKernel y x : ℂ) =
      (hyperbolicPoissonSymbol y ω : ℂ) := by
  have hcos_lt : Real.cos y < 1 := cos_lt_one_of_mem_Ioo hy0 hy2
  have hne : ∀ ω' : ℝ, ω' ≠ 0 →
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω' : ℂ)) * (hyperbolicPoissonKernel y x : ℂ) =
        (hyperbolicPoissonSymbol y ω' : ℂ) := by
    intro ω' hω'
    rcases lt_trichotomy y Real.pi with hyπ | rfl | hπy
    · exact cexp_mul_hyperbolicPoisson_ne_zero hy0 hyπ hω'
    · simp [hyperbolicPoissonSymbol_of_ne hω']
    · have hy'0 : 0 < 2 * Real.pi - y := by linarith
      have hy'π : 2 * Real.pi - y < Real.pi := by linarith
      have hsub := cexp_mul_hyperbolicPoisson_ne_zero hy'0 hy'π hω'
      have hfun : (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ω' : ℂ)) *
            (hyperbolicPoissonKernel y x : ℂ)) =
          fun x : ℝ ↦ -(Complex.exp (Complex.I * (x : ℂ) * (ω' : ℂ)) *
            (hyperbolicPoissonKernel (2 * Real.pi - y) x : ℂ)) := by
        ext x
        rw [hyperbolicPoissonKernel_two_pi_sub]
        push_cast
        ring
      rw [hfun, MeasureTheory.integral_neg, hsub, ← Complex.ofReal_neg,
        ← hyperbolicPoissonSymbol_two_pi_sub]
      congr 2
      ring
  by_cases hω : ω = 0
  · subst hω
    have hcont : Tendsto (fun ω' : ℝ ↦ ∫ x : ℝ,
        Complex.exp (Complex.I * (x : ℂ) * (ω' : ℂ)) * (hyperbolicPoissonKernel y x : ℂ))
        (𝓝[≠] 0) (𝓝 (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (0 : ℂ)) *
          (hyperbolicPoissonKernel y x : ℂ))) :=
      (continuous_cexp_mul_hyperbolicPoisson hcos_lt).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim_sym : Tendsto (fun ω' : ℝ ↦ (hyperbolicPoissonSymbol y ω' : ℂ))
        (𝓝[≠] 0) (𝓝 ((2 * (Real.pi - y) : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hderiv : ∀ c : ℝ, Tendsto (fun t : ℝ ↦ Real.sinh (c * t) / t) (𝓝[≠] 0) (𝓝 c) := by
        intro c
        have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh (c * t)) c 0 := by
          have hd' : HasDerivAt (fun t : ℝ ↦ Real.sinh (c * t))
              (Real.cosh (c * 0) * (c * 1)) 0 :=
            (Real.hasDerivAt_sinh (c * 0)).comp 0 ((hasDerivAt_id 0).const_mul c)
          simpa using hd'
        have hsl := hasDerivAt_iff_tendsto_slope.mp hd
        refine hsl.congr fun t ↦ ?_
        simp [slope_def_field]
      have hquot : Tendsto (fun t : ℝ ↦
          2 * Real.pi * (Real.sinh ((Real.pi - y) * t) / t) / (Real.sinh (Real.pi * t) / t))
          (𝓝[≠] 0) (𝓝 (2 * Real.pi * (Real.pi - y) / Real.pi)) :=
        ((tendsto_const_nhds.mul (hderiv (Real.pi - y))).div (hderiv Real.pi) Real.pi_ne_zero)
      have heq_val : 2 * Real.pi * (Real.pi - y) / Real.pi = 2 * (Real.pi - y) := by
        field_simp [Real.pi_ne_zero]
      rw [heq_val] at hquot
      refine hquot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne_t : t ≠ 0 := ht
      have hsinh_t : Real.sinh (Real.pi * t) ≠ 0 :=
        Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hne_t)
      rw [hyperbolicPoissonSymbol_of_ne hne_t]
      field_simp [hne_t, hsinh_t]
    have hcong : Tendsto (fun ω' : ℝ ↦ (hyperbolicPoissonSymbol y ω' : ℂ)) (𝓝[≠] 0)
        (𝓝 (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (0 : ℂ)) *
          (hyperbolicPoissonKernel y x : ℂ))) := by
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ω' hω'
      exact hne ω' hω'
    simpa [hyperbolicPoissonSymbol_zero] using (tendsto_nhds_unique hcong hlim_sym)
  · exact hne ω hω

/-- Real-valued integral `∫ x, K_y(x) = 2 * (π - y)` for `0 < y < 2π`. -/
theorem integral_hyperbolicPoissonKernel {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2 * Real.pi) :
    ∫ x : ℝ, hyperbolicPoissonKernel y x = 2 * (Real.pi - y) := by
  have h := integral_cexp_mul_hyperbolicPoissonKernel hy0 hy2 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    hyperbolicPoissonSymbol_zero] at h
  have hcos_lt : Real.cos y < 1 := cos_lt_one_of_mem_Ioo hy0 hy2
  have hre := congrArg Complex.re h
  have hc := Complex.reCLM.integral_comp_comm ((integrable_hyperbolicPoissonKernel hcos_lt).ofReal)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hc hre
  exact hc.trans hre

/-- Mathlib `𝓕` form of the Fourier transform of `hyperbolicPoissonKernel y`. -/
theorem fourier_hyperbolicPoissonKernel {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2 * Real.pi)
    (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (hyperbolicPoissonKernel y x : ℂ)) ξ =
      (hyperbolicPoissonSymbol y (-2 * Real.pi * ξ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
        (hyperbolicPoissonKernel y v : ℂ)) =
      fun v : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) * ((-2 * Real.pi * ξ : ℝ) : ℂ)) *
        (hyperbolicPoissonKernel y v : ℂ) := by
    ext v
    rw [smul_eq_mul]
    congr 1
    push_cast
    ring_nf
  rw [heq]
  exact integral_cexp_mul_hyperbolicPoissonKernel hy0 hy2 (-2 * Real.pi * ξ)

/-- Exact Fourier transform of `hyperbolicAltKernel y` for `-π < y < π`. -/
theorem integral_cexp_mul_hyperbolicAltKernel {y : ℝ} (hlo : -Real.pi < y) (hhi : y < Real.pi)
    (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (hyperbolicAltKernel y x : ℂ) =
      (hyperbolicAltSymbol y ω : ℂ) := by
  have hy0 : 0 < Real.pi - y := by linarith
  have hy2 : Real.pi - y < 2 * Real.pi := by linarith
  have h := integral_cexp_mul_hyperbolicPoissonKernel hy0 hy2 ω
  have hfun : (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
        (hyperbolicAltKernel y x : ℂ)) =
      fun x : ℝ ↦ -(Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
        (hyperbolicPoissonKernel (Real.pi - y) x : ℂ)) := by
    ext x
    rw [hyperbolicAltKernel_eq_neg_hyperbolicPoissonKernel]
    push_cast
    ring
  rw [hfun, MeasureTheory.integral_neg, h, ← Complex.ofReal_neg,
    ← hyperbolicAltSymbol_eq_neg_hyperbolicPoissonSymbol]

/-- Mathlib `𝓕` form of the Fourier transform of `hyperbolicAltKernel y` for `-π < y < π`. -/
theorem fourier_hyperbolicAltKernel {y : ℝ} (hlo : -Real.pi < y) (hhi : y < Real.pi) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (hyperbolicAltKernel y x : ℂ)) ξ =
      (hyperbolicAltSymbol y (-2 * Real.pi * ξ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
        (hyperbolicAltKernel y v : ℂ)) =
      fun v : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) * ((-2 * Real.pi * ξ : ℝ) : ℂ)) *
        (hyperbolicAltKernel y v : ℂ) := by
    ext v
    rw [smul_eq_mul]
    congr 1
    push_cast
    ring_nf
  rw [heq]
  exact integral_cexp_mul_hyperbolicAltKernel hlo hhi (-2 * Real.pi * ξ)

/-- Real-valued integral `∫ x, K_y^-(x) = -2 * y` for `-π < y < π`. -/
theorem integral_hyperbolicAltKernel {y : ℝ} (hlo : -Real.pi < y) (hhi : y < Real.pi) :
    ∫ x : ℝ, hyperbolicAltKernel y x = -(2 * y) := by
  have h := integral_cexp_mul_hyperbolicAltKernel hlo hhi 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    hyperbolicAltSymbol_zero] at h
  have hcos_gt : -1 < Real.cos y := by
    have hcos_sub : Real.cos (Real.pi - y) < 1 :=
      cos_lt_one_of_mem_Ioo (by linarith) (by linarith)
    rw [Real.cos_pi_sub] at hcos_sub
    linarith
  have hre := congrArg Complex.re h
  have hc := Complex.reCLM.integral_comp_comm ((integrable_hyperbolicAltKernel hcos_gt).ofReal)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hc hre
  exact hc.trans hre

end Fourier

end
