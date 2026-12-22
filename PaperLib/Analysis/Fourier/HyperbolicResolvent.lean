/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.HyperbolicKernel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Analysis.Complex.StripResidue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Fredholm resolvent for the hyperbolic Poisson convolution equation

This module constructs the integrable Fredholm resolvent `Φ_u ∈ L¹(ℝ)` for the convolution
equation `4π ρ + 2 (K_{2u} ⋆ ρ) = F` with parameter `0 < u < π`, proves its positivity symbol,
exponential decay via strip contour shifting, exact resolvent identity, and global existence and
uniqueness on `L¹(ℝ)`.

## Main declarations

* `Fourier.hyperbolicFredholmDenom`: positive symbol `4π + 2 K̂_{2u}(ω)`.
* `Fourier.hyperbolicResolventSymbol`: smooth exponentially decaying resolvent symbol `Φ̃_u`.
* `Fourier.hyperbolicResolventKernel`: `L¹(ℝ)` resolvent kernel `Φ_u = 𝓕⁻(ξ ↦ Φ̃_u(2π ξ))`.
* `Fourier.hyperbolicFredholm_resolvent_identity`: pointwise identity
  `(2π)⁻¹ K_{2u} + 2 (K_{2u} ⋆ Φ_u) + 4π Φ_u = 0`.
* `Fourier.hyperbolicFredholm_exists`, `Fourier.hyperbolicFredholm_unique`,
  `Fourier.hyperbolicFredholm_unique_ae`: global `L¹(ℝ)` existence and uniqueness.

## References

* Parameshwar R. Pasnoori, Patrick Azaria, *Interplay between Symmetry Breaking and Interactions
  in a Symmetry Protected Topological Phase*, arXiv:2506.19771 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped Convolution FourierTransform

namespace Fourier

private lemma abs_sinh_eq_sinh_abs (a : ℝ) : |Real.sinh a| = Real.sinh |a| := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, abs_of_nonneg (Real.sinh_nonneg_iff.mpr ha)]
  · rw [abs_of_nonpos ha, abs_of_nonpos (Real.sinh_nonpos_iff.mpr ha), Real.sinh_neg]

private lemma complex_sinh_eq (w : ℂ) :
    Complex.sinh w = (Complex.exp w - Complex.exp (-w)) / 2 :=
  (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr (by rw [mul_comm, Complex.two_sinh])

private lemma complex_cosh_eq (w : ℂ) :
    Complex.cosh w = (Complex.exp w + Complex.exp (-w)) / 2 :=
  (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr (by rw [mul_comm, Complex.two_cosh])

private lemma normSq_cosh_eq_res (a b : ℝ) :
    ‖Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh a ^ 2 + Real.cos b ^ 2 := by
  have hcosh : Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.cosh a * Real.cos b : ℝ) : ℂ) + ((Real.sinh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hcosh, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.sin_sq_add_cos_sq b]

private lemma abs_sinh_le_norm_cosh_res (z : ℂ) : |Real.sinh z.re| ≤ ‖Complex.cosh z‖ := by
  have hsq : Real.sinh z.re ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
    conv_rhs => rw [← Complex.re_add_im z, normSq_cosh_eq_res]
    linarith [sq_nonneg (Real.cos z.im)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma normSq_sinh_eq_res (a b : ℝ) :
    ‖Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh a ^ 2 + Real.sin b ^ 2 := by
  have hsinh : Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.sinh a * Real.cos b : ℝ) : ℂ) + ((Real.cosh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hsinh, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.sin_sq_add_cos_sq b]

private lemma abs_sinh_le_norm_sinh_res (z : ℂ) : |Real.sinh z.re| ≤ ‖Complex.sinh z‖ := by
  have hsq : Real.sinh z.re ^ 2 ≤ ‖Complex.sinh z‖ ^ 2 := by
    conv_rhs => rw [← Complex.re_add_im z, normSq_sinh_eq_res]
    linarith [sq_nonneg (Real.sin z.im)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- Fredholm symbol `4π + 2 K̂_{2u}(ω)` on `ℝ`. -/
@[expose] def hyperbolicFredholmDenom (u ω : ℝ) : ℝ :=
  4 * Real.pi + 2 * hyperbolicPoissonSymbol (2 * u) ω

/-- Unfolding lemma for `hyperbolicFredholmDenom`. -/
theorem hyperbolicFredholmDenom_def (u ω : ℝ) :
    hyperbolicFredholmDenom u ω = 4 * Real.pi + 2 * hyperbolicPoissonSymbol (2 * u) ω := rfl

/-- Value of `hyperbolicFredholmDenom` at `ω = 0`. -/
@[simp]
theorem hyperbolicFredholmDenom_zero (u : ℝ) :
    hyperbolicFredholmDenom u 0 = 8 * (Real.pi - u) := by
  simp [hyperbolicFredholmDenom_def]
  ring

/-- Value of `hyperbolicFredholmDenom` away from `ω = 0`. -/
theorem hyperbolicFredholmDenom_of_ne (u : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    hyperbolicFredholmDenom u ω =
      4 * Real.pi * (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) /
        Real.sinh (Real.pi * ω) := by
  rw [hyperbolicFredholmDenom_def, hyperbolicPoissonSymbol_of_ne hω]
  have hsinh : Real.sinh (Real.pi * ω) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hω)
  field_simp [hsinh]
  ring

private lemma sinh_pi_add_sinh_sub_eq (u ω : ℝ) :
    Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω) =
      2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω) := by
  rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.pi * ω = (Real.pi - u) * ω + u * ω := by ring
  have h2 : (Real.pi - 2 * u) * ω = (Real.pi - u) * ω - u * ω := by ring
  rw [h1, h2, Real.exp_add, Real.exp_sub, neg_add, neg_sub,
    Real.exp_add, Real.exp_sub, Real.exp_neg, Real.exp_neg]
  field_simp [(Real.exp_pos ((Real.pi - u) * ω)).ne', (Real.exp_pos (u * ω)).ne']
  ring

/-- Strict positivity of `hyperbolicFredholmDenom u ω` for `u < π`. -/
theorem hyperbolicFredholmDenom_pos {u : ℝ} (hupi : u < Real.pi) (ω : ℝ) :
    0 < hyperbolicFredholmDenom u ω := by
  by_cases hω : ω = 0
  · subst hω
    rw [hyperbolicFredholmDenom_zero]
    linarith
  · rw [hyperbolicFredholmDenom_of_ne u hω, sinh_pi_add_sinh_sub_eq]
    have hcosh : 0 < Real.cosh (u * ω) := Real.cosh_pos _
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · have hs1 : Real.sinh (Real.pi * ω) < 0 :=
        Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg Real.pi_pos hneg)
      have hs2 : Real.sinh ((Real.pi - u) * ω) < 0 :=
        Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hupi) hneg)
      have hnum :
          4 * Real.pi * (2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity)
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hs2) hcosh)
      exact div_pos_of_neg_of_neg hnum hs1
    · have hs1 : 0 < Real.sinh (Real.pi * ω) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hpos)
      have hs2 : 0 < Real.sinh ((Real.pi - u) * ω) :=
        Real.sinh_pos_iff.mpr (mul_pos (sub_pos.mpr hupi) hpos)
      have hnum : 0 < 4 * Real.pi * (2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) := by
        positivity
      exact div_pos hnum hs1

/-- Fourier symbol `-(sinh((π - 2u) ω)) / (4π (sinh(π ω) + sinh((π - 2u) ω)))` of the
Fredholm resolvent `Φ_u`. -/
@[expose] def hyperbolicResolventSymbol (u ω : ℝ) : ℝ :=
  if ω = 0 then -(Real.pi - 2 * u) / (8 * Real.pi * (Real.pi - u))
  else -(Real.sinh ((Real.pi - 2 * u) * ω) /
    (4 * Real.pi * (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω))))

/-- Unfolding lemma for `hyperbolicResolventSymbol`. -/
theorem hyperbolicResolventSymbol_def (u ω : ℝ) :
    hyperbolicResolventSymbol u ω =
      if ω = 0 then -(Real.pi - 2 * u) / (8 * Real.pi * (Real.pi - u))
      else -(Real.sinh ((Real.pi - 2 * u) * ω) /
        (4 * Real.pi * (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)))) := rfl

/-- Value of `hyperbolicResolventSymbol` at `ω = 0`. -/
@[simp]
theorem hyperbolicResolventSymbol_zero (u : ℝ) :
    hyperbolicResolventSymbol u 0 = -(Real.pi - 2 * u) / (8 * Real.pi * (Real.pi - u)) := by
  simp [hyperbolicResolventSymbol_def]

/-- Evenness of `hyperbolicResolventSymbol` in `ω`. -/
@[simp]
theorem hyperbolicResolventSymbol_neg (u ω : ℝ) :
    hyperbolicResolventSymbol u (-ω) = hyperbolicResolventSymbol u ω := by
  by_cases hω : ω = 0
  · subst hω
    simp
  · simp only [hyperbolicResolventSymbol_def, neg_eq_zero, hω, ↓reduceIte, mul_neg, Real.sinh_neg]
    rw [show 4 * Real.pi * (-Real.sinh (Real.pi * ω) + -Real.sinh ((Real.pi - 2 * u) * ω)) =
      -(4 * Real.pi * (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω))) by ring,
      neg_div_neg_eq]

/-- Resolvent symbol identity `(4π + 2 K̂_{2u}(ω))⁻¹ = (4π)⁻¹ + Φ̃_u(ω)`. -/
theorem inv_hyperbolicFredholmDenom_eq {u : ℝ} (hupi : u < Real.pi) (ω : ℝ) :
    (hyperbolicFredholmDenom u ω)⁻¹ =
      (4 * Real.pi)⁻¹ + hyperbolicResolventSymbol u ω := by
  by_cases hω : ω = 0
  · subst hω
    rw [hyperbolicFredholmDenom_zero, hyperbolicResolventSymbol_zero]
    have h1 : Real.pi - u ≠ 0 := sub_ne_zero.mpr hupi.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [h1, hpi]
    ring
  · rw [hyperbolicFredholmDenom_of_ne u hω]
    simp only [hyperbolicResolventSymbol_def, hω, ↓reduceIte]
    set S1 : ℝ := Real.sinh (Real.pi * ω)
    set S2 : ℝ := Real.sinh ((Real.pi - 2 * u) * ω)
    have hsum_ne : S1 + S2 ≠ 0 := by
      dsimp [S1, S2]
      rw [sinh_pi_add_sinh_sub_eq]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Real.cosh_pos _).ne'
      exact Real.sinh_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hupi.ne') hω)
    have hsinh_pi : S1 ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hω)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hsum_ne, hsinh_pi, hpi]
    ring

private def resolventComplexHat (u : ℝ) (z : ℂ) : ℂ :=
  -(1 / (8 * (Real.pi : ℂ))) *
    (dslope (fun w : ℂ ↦ Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * w)) 0 z /
      (dslope (fun w : ℂ ↦ Complex.sinh (((Real.pi - u : ℝ) : ℂ) * w)) 0 z *
        Complex.cosh ((u : ℂ) * z)))

private lemma deriv_sinh_const_mul (c : ℝ) :
    deriv (fun w : ℂ ↦ Complex.sinh ((c : ℂ) * w)) 0 = (c : ℂ) := by
  have hd1 : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w) (c : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (c : ℂ)
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.sinh ((c : ℂ) * w))
      (Complex.cosh ((c : ℂ) * 0) * (c : ℂ)) 0 :=
    (Complex.hasDerivAt_sinh ((c : ℂ) * 0)).comp 0 hd1
  simpa using hd.deriv

private lemma resolventComplexHat_ofReal {u : ℝ} (hupi : u < Real.pi) (ω : ℝ) :
    resolventComplexHat u (ω : ℂ) = (hyperbolicResolventSymbol u ω : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hω : ω = 0
  · subst hω
    simp only [resolventComplexHat, Complex.ofReal_zero, mul_zero, Complex.cosh_zero, mul_one,
      dslope_same, hyperbolicResolventSymbol_zero]
    rw [deriv_sinh_const_mul, deriv_sinh_const_mul]
    have h1 : (Real.pi : ℂ) - (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hupi.ne')
    push_cast
    field_simp [h1, hpi]
  · have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    simp only [resolventComplexHat, dslope_of_ne _ hωc, slope_def_field, sub_zero, mul_zero,
      Complex.sinh_zero, hyperbolicResolventSymbol_def, hω, ↓reduceIte]
    have h1 : (Real.pi - u : ℝ) ≠ 0 := sub_ne_zero.mpr hupi.ne'
    have hsinh1 : Real.sinh ((Real.pi - u) * ω) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_ne_zero h1 hω)
    have hsinh1c : Complex.sinh (((Real.pi - u : ℝ) : ℂ) * (ω : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
      exact Complex.ofReal_ne_zero.mpr hsinh1
    have hcoshc : Complex.cosh ((u : ℂ) * (ω : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    rw [sinh_pi_add_sinh_sub_eq]
    push_cast
    push_cast at hsinh1c
    field_simp [hωc, hsinh1c, hcoshc, hpi]
    ring

private lemma resolventComplexHat_analyticAt {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {z : ℂ} (him : |z.im| < min (Real.pi / (2 * u)) (Real.pi / (2 * (Real.pi - u)))) :
    AnalyticAt ℂ (resolventComplexHat u) z := by
  have hu_pos : 0 < u := hu0
  have hpiu_pos : 0 < Real.pi - u := sub_pos.mpr hupi
  have h1_im : |u * z.im| < Real.pi / 2 := by
    have hlt : |z.im| < Real.pi / (2 * u) := lt_of_lt_of_le him (min_le_left _ _)
    rw [abs_mul, abs_of_pos hu_pos]
    calc u * |z.im| < u * (Real.pi / (2 * u)) := mul_lt_mul_of_pos_left hlt hu_pos
      _ = Real.pi / 2 := by field_simp [hu_pos.ne']
  have h2_im : |(Real.pi - u) * z.im| < Real.pi / 2 := by
    have hlt : |z.im| < Real.pi / (2 * (Real.pi - u)) := lt_of_lt_of_le him (min_le_right _ _)
    rw [abs_mul, abs_of_pos hpiu_pos]
    calc (Real.pi - u) * |z.im| < (Real.pi - u) * (Real.pi / (2 * (Real.pi - u))) :=
          mul_lt_mul_of_pos_left hlt hpiu_pos
      _ = Real.pi / 2 := by field_simp [hpiu_pos.ne']
  have hnum_an : AnalyticAt ℂ
      (dslope (fun w : ℂ ↦ Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * w)) 0) z :=
    (Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id)).dslope 0
  have hden1_an : AnalyticAt ℂ
      (dslope (fun w : ℂ ↦ Complex.sinh (((Real.pi - u : ℝ) : ℂ) * w)) 0) z :=
    (Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id)).dslope 0
  have hcosh_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.cosh ((u : ℂ) * w)) z :=
    Complex.analyticAt_cosh.comp (analyticAt_const.mul analyticAt_id)
  have hden1_ne : dslope (fun w : ℂ ↦ Complex.sinh (((Real.pi - u : ℝ) : ℂ) * w)) 0 z ≠ 0 := by
    by_cases hz : z = 0
    · subst hz
      rw [dslope_same, deriv_sinh_const_mul]
      exact Complex.ofReal_ne_zero.mpr hpiu_pos.ne'
    · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, mul_zero, Complex.sinh_zero, sub_zero]
      intro hdiv
      have hsin0 : Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) = 0 :=
        (div_eq_zero_iff.mp hdiv).resolve_right hz
      have hsin_eq : Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) =
          ((Real.sinh ((Real.pi - u) * z.re) * Real.cos ((Real.pi - u) * z.im) : ℝ) : ℂ) +
          ((Real.cosh ((Real.pi - u) * z.re) * Real.sin ((Real.pi - u) * z.im) : ℝ) : ℂ) *
            Complex.I := by
        have hz' : ((Real.pi - u : ℝ) : ℂ) * z =
            (((Real.pi - u) * z.re : ℝ) : ℂ) + (((Real.pi - u) * z.im : ℝ) : ℂ) * Complex.I := by
          conv_lhs => rw [← Complex.re_add_im z]
          push_cast; ring
        rw [hz', Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
          ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      rw [hsin_eq] at hsin0
      have hre : Real.sinh ((Real.pi - u) * z.re) * Real.cos ((Real.pi - u) * z.im) = 0 := by
        have h := congrArg Complex.re hsin0
        rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_re] at h
        linarith
      have him_eq : Real.cosh ((Real.pi - u) * z.re) * Real.sin ((Real.pi - u) * z.im) = 0 := by
        have h := congrArg Complex.im hsin0
        rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_im] at h
        linarith
      have hcos_pos : 0 < Real.cos ((Real.pi - u) * z.im) :=
        Real.cos_pos_of_mem_Ioo (abs_lt.mp h2_im)
      have hsh0 : Real.sinh ((Real.pi - u) * z.re) = 0 :=
        (mul_eq_zero.mp hre).resolve_right hcos_pos.ne'
      have hre0 : z.re = 0 := by
        have : (Real.pi - u) * z.re = 0 := Real.sinh_eq_zero.mp hsh0
        exact (mul_eq_zero.mp this).resolve_left hpiu_pos.ne'
      have hsin_im0 : Real.sin ((Real.pi - u) * z.im) = 0 :=
        (mul_eq_zero.mp him_eq).resolve_left (Real.cosh_pos _).ne'
      have h_abs_im : |(Real.pi - u) * z.im| < Real.pi :=
        lt_trans h2_im (by linarith [Real.pi_pos])
      have him_mul0 : (Real.pi - u) * z.im = 0 := by
        rcases le_or_gt 0 ((Real.pi - u) * z.im) with hnn | hneg
        · by_contra hne
          have hpos := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hnn (Ne.symm hne))
            (abs_lt.mp h_abs_im).2
          linarith
        · by_contra _
          have hneg_sin : Real.sin (-((Real.pi - u) * z.im)) > 0 :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.mp h_abs_im).1])
          rw [Real.sin_neg] at hneg_sin
          linarith
      have him0 : z.im = 0 := (mul_eq_zero.mp him_mul0).resolve_left hpiu_pos.ne'
      exact hz (Complex.ext hre0 him0)
  have hcosh_ne : Complex.cosh ((u : ℂ) * z) ≠ 0 := by
    intro hc0
    have hc_eq : Complex.cosh ((u : ℂ) * z) =
        ((Real.cosh (u * z.re) * Real.cos (u * z.im) : ℝ) : ℂ) +
        ((Real.sinh (u * z.re) * Real.sin (u * z.im) : ℝ) : ℂ) * Complex.I := by
      have hz' : (u : ℂ) * z =
          ((u * z.re : ℝ) : ℂ) + ((u * z.im : ℝ) : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im z]
        push_cast; ring
      rw [hz', Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
        ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hc_eq] at hc0
    have hre : Real.cosh (u * z.re) * Real.cos (u * z.im) = 0 := by
      have h := congrArg Complex.re hc0
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.zero_re] at h
      linarith
    have hcos_pos : 0 < Real.cos (u * z.im) := Real.cos_pos_of_mem_Ioo (abs_lt.mp h1_im)
    exact (mul_ne_zero (Real.cosh_pos _).ne' hcos_pos.ne') hre
  exact (analyticAt_const.mul (hnum_an.div (hden1_an.mul hcosh_an)
    (mul_ne_zero hden1_ne hcosh_ne)))

private lemma sinh_mul_abs_lower {a x : ℝ} (hx : 1 ≤ |x|) (ha : 0 ≤ a) :
    ((1 - Real.exp (-(2 * a))) / 2) * Real.exp (a * |x|) ≤ Real.sinh (a * |x|) := by
  have hexp : Real.exp (-(2 * (a * |x|))) ≤ Real.exp (-(2 * a)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.sinh_eq]
  have he : Real.exp (-(a * |x|)) = Real.exp (-(2 * (a * |x|))) * Real.exp (a * |x|) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  have hpos : 0 < Real.exp (a * |x|) := Real.exp_pos _
  nlinarith

private lemma norm_resolventComplexHat_le_exp {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    ∃ C > 0, ∀ (x y : ℝ), |y| ≤ min (Real.pi / (4 * u)) (Real.pi / (4 * (Real.pi - u))) →
      ‖resolventComplexHat u ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * Real.exp (-((Real.pi - |Real.pi - 2 * u|) * |x|)) := by
  let δ : ℝ := min (Real.pi / (4 * u)) (Real.pi / (4 * (Real.pi - u)))
  have hpiu : 0 < Real.pi - u := sub_pos.mpr hupi
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos Real.pi_pos (by positivity))
  have hδ_lt : δ < min (Real.pi / (2 * u)) (Real.pi / (2 * (Real.pi - u))) := by
    refine lt_min ?_ ?_
    · calc δ ≤ Real.pi / (4 * u) := min_le_left _ _
        _ < Real.pi / (2 * u) :=
          div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
    · calc δ ≤ Real.pi / (4 * (Real.pi - u)) := min_le_right _ _
        _ < Real.pi / (2 * (Real.pi - u)) :=
          div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  let c : ℝ := Real.pi - |Real.pi - 2 * u|
  have hc_pos : 0 < c := by
    have habs : |Real.pi - 2 * u| < Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ ‖resolventComplexHat u ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-δ) δ) := by
    intro p hp
    have him : |((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im| <
        min (Real.pi / (2 * u)) (Real.pi / (2 * (Real.pi - u))) := by
      have hp2 : |p.2| ≤ δ := abs_le.mpr hp.2
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact lt_of_le_of_lt hp2 hδ_lt
    have han := (resolventComplexHat_analyticAt hu0 hupi him).continuousAt
    have hcomp : Continuous (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact (ContinuousAt.norm (han.comp (x := p) hcomp.continuousAt)).continuousWithinAt
  have hcomp_set : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-δ) δ) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp_set.bddAbove_image hcont
  let a₁ : ℝ := Real.pi - u
  have ha₁_pos : 0 < a₁ := hpiu
  have htail : ∃ C₁ > 0, ∀ (x y : ℝ), 1 ≤ |x| → |y| ≤ δ →
      ‖resolventComplexHat u ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C₁ * Real.exp (-(c * |x|)) := by
    have hlow1 : 0 < (1 - Real.exp (-(2 * a₁))) / 2 := by
      have : Real.exp (-(2 * a₁)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hlow2 : 0 < (1 - Real.exp (-(2 * u))) / 2 := by
      have : Real.exp (-(2 * u)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    let d₁ : ℝ := (1 - Real.exp (-(2 * a₁))) / 2
    let d₂ : ℝ := (1 - Real.exp (-(2 * u))) / 2
    let C₁ : ℝ := 1 / (8 * Real.pi * d₁ * d₂) + 1
    refine ⟨C₁, by positivity, fun x y hx _ ↦ ?_⟩
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := by
      intro h0
      have hre : x = 0 := by
        have h := congrArg Complex.re h0
        rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re] at h
        linarith
      rw [hre, abs_zero] at hx
      linarith
    have hform : resolventComplexHat u z = -(1 / (8 * (Real.pi : ℂ))) *
        (Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z) /
          (Complex.sinh ((a₁ : ℂ) * z) * Complex.cosh ((u : ℂ) * z))) := by
      simp only [resolventComplexHat, dslope_of_ne _ hz_ne, slope_def_field, sub_zero, mul_zero,
        Complex.sinh_zero, a₁]
      field_simp [hz_ne]
    have hnum : ‖Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z)‖ ≤
        Real.exp (|Real.pi - 2 * u| * |x|) := by
      rw [complex_sinh_eq]
      have hre1 : (((Real.pi - 2 * u : ℝ) : ℂ) * z).re = (Real.pi - 2 * u) * x := by
        simp [z, Complex.mul_re]
      have h1 : ‖Complex.exp (((Real.pi - 2 * u : ℝ) : ℂ) * z)‖ ≤
          Real.exp (|Real.pi - 2 * u| * |x|) := by
        rw [Complex.norm_exp, hre1]
        exact Real.exp_le_exp.mpr (by rw [← abs_mul]; exact le_abs_self _)
      have h2 : ‖Complex.exp (-(((Real.pi - 2 * u : ℝ) : ℂ) * z))‖ ≤
          Real.exp (|Real.pi - 2 * u| * |x|) := by
        rw [Complex.norm_exp, Complex.neg_re, hre1]
        exact Real.exp_le_exp.mpr (by rw [← abs_mul]; exact neg_le_abs _)
      calc ‖(Complex.exp (((Real.pi - 2 * u : ℝ) : ℂ) * z) -
              Complex.exp (-(((Real.pi - 2 * u : ℝ) : ℂ) * z))) / 2‖
          ≤ (‖Complex.exp (((Real.pi - 2 * u : ℝ) : ℂ) * z)‖ +
              ‖Complex.exp (-(((Real.pi - 2 * u : ℝ) : ℂ) * z))‖) / 2 := by
            rw [norm_div, Complex.norm_ofNat]
            exact div_le_div_of_nonneg_right (norm_sub_le _ _) two_pos.le
        _ ≤ Real.exp (|Real.pi - 2 * u| * |x|) := by linarith
    have hden1 : d₁ * Real.exp (a₁ * |x|) ≤ ‖Complex.sinh ((a₁ : ℂ) * z)‖ := by
      have h1 := abs_sinh_le_norm_sinh_res ((a₁ : ℂ) * z)
      have hre : ((a₁ : ℂ) * z).re = a₁ * x := by simp [z, Complex.mul_re]
      rw [hre, abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos ha₁_pos] at h1
      exact le_trans (sinh_mul_abs_lower hx ha₁_pos.le) h1
    have hden2 : d₂ * Real.exp (u * |x|) ≤ ‖Complex.cosh ((u : ℂ) * z)‖ := by
      have h1 := abs_sinh_le_norm_cosh_res ((u : ℂ) * z)
      have hre : ((u : ℂ) * z).re = u * x := by simp [z, Complex.mul_re]
      rw [hre, abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos hu0] at h1
      exact le_trans (sinh_mul_abs_lower hx hu0.le) h1
    have hden_pos : 0 < d₁ * Real.exp (a₁ * |x|) * (d₂ * Real.exp (u * |x|)) := by positivity
    rw [hform, norm_mul, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_div, norm_mul]
    have hquot : ‖Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z)‖ /
        (‖Complex.sinh ((a₁ : ℂ) * z)‖ * ‖Complex.cosh ((u : ℂ) * z)‖) ≤
        Real.exp (|Real.pi - 2 * u| * |x|) /
          (d₁ * Real.exp (a₁ * |x|) * (d₂ * Real.exp (u * |x|))) :=
      div_le_div₀ (by positivity) hnum hden_pos
        (mul_le_mul hden1 hden2 (by positivity) (by positivity))
    have hcomb : (1 / (8 * Real.pi)) *
        (Real.exp (|Real.pi - 2 * u| * |x|) /
          (d₁ * Real.exp (a₁ * |x|) * (d₂ * Real.exp (u * |x|)))) =
        (1 / (8 * Real.pi * d₁ * d₂)) * Real.exp (-(c * |x|)) := by
      have hexp_prod : Real.exp (a₁ * |x|) * Real.exp (u * |x|) = Real.exp (Real.pi * |x|) := by
        rw [← Real.exp_add]; congr 1; simp [a₁]; ring
      have hexp_div : Real.exp (|Real.pi - 2 * u| * |x|) / Real.exp (Real.pi * |x|) =
          Real.exp (-(c * |x|)) := by
        rw [← Real.exp_sub]; congr 1; simp [c]; ring
      calc (1 / (8 * Real.pi)) * (Real.exp (|Real.pi - 2 * u| * |x|) /
            (d₁ * Real.exp (a₁ * |x|) * (d₂ * Real.exp (u * |x|))))
          = (1 / (8 * Real.pi * d₁ * d₂)) *
              (Real.exp (|Real.pi - 2 * u| * |x|) /
                (Real.exp (a₁ * |x|) * Real.exp (u * |x|))) := by
            ring_nf
        _ = (1 / (8 * Real.pi * d₁ * d₂)) * Real.exp (-(c * |x|)) := by
            rw [hexp_prod, hexp_div]
    calc (1 / (8 * Real.pi)) * (‖Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z)‖ /
          (‖Complex.sinh ((a₁ : ℂ) * z)‖ * ‖Complex.cosh ((u : ℂ) * z)‖))
        ≤ (1 / (8 * Real.pi * d₁ * d₂)) * Real.exp (-(c * |x|)) :=
          le_trans (mul_le_mul_of_nonneg_left hquot (by positivity)) hcomb.le
      _ ≤ C₁ * Real.exp (-(c * |x|)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) (Real.exp_pos _).le
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := htail
  let C : ℝ := max C₁ (max M₀ 0 * Real.exp c) + 1
  refine ⟨C, by positivity, fun x y hy ↦ ?_⟩
  rcases le_or_gt 1 |x| with hx1 | hx1
  · exact le_trans (hC₁ x y hx1 hy)
      (mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith [le_max_left C₁ (max M₀ 0 * Real.exp c)])
        (Real.exp_pos _).le)
  · have hmem : (x, y) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-δ) δ :=
      ⟨abs_le.mp hx1.le, abs_le.mp hy⟩
    have hbd : ‖resolventComplexHat u ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M₀ :=
      hM₀ ⟨(x, y), hmem, rfl⟩
    have hexp_ge : Real.exp (-c) ≤ Real.exp (-(c * |x|)) :=
      Real.exp_le_exp.mpr (by nlinarith [hc_pos])
    calc ‖resolventComplexHat u ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ max M₀ 0 := le_trans hbd (le_max_left _ _)
      _ = (max M₀ 0 * Real.exp c) * Real.exp (-c) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (max M₀ 0 * Real.exp c) * Real.exp (-(c * |x|)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ ≤ C * Real.exp (-(c * |x|)) :=
          mul_le_mul_of_nonneg_right
            (by dsimp [C]; linarith [le_max_right C₁ (max M₀ 0 * Real.exp c)])
            (Real.exp_pos _).le

/-- Continuity of `hyperbolicResolventSymbol u` for `0 < u < π`. -/
theorem continuous_hyperbolicResolventSymbol {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    Continuous (hyperbolicResolventSymbol u) := by
  have hcomp : (fun ω : ℝ ↦ (hyperbolicResolventSymbol u ω : ℂ)) =
      fun ω : ℝ ↦ resolventComplexHat u (ω : ℂ) := by
    ext ω
    exact (resolventComplexHat_ofReal hupi ω).symm
  have hc_c : Continuous (fun ω : ℝ ↦ (hyperbolicResolventSymbol u ω : ℂ)) := by
    rw [hcomp]
    refine continuous_iff_continuousAt.mpr fun ω ↦ ?_
    have him : |((ω : ℂ)).im| < min (Real.pi / (2 * u)) (Real.pi / (2 * (Real.pi - u))) := by
      simp only [Complex.ofReal_im, abs_zero]
      exact lt_min (by positivity) (div_pos Real.pi_pos (by linarith))
    exact (resolventComplexHat_analyticAt hu0 hupi him).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  exact Complex.continuous_re.comp hc_c

/-- Integrability of `hyperbolicResolventSymbol u` for `0 < u < π`. -/
theorem integrable_hyperbolicResolventSymbol {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    Integrable (hyperbolicResolventSymbol u) := by
  obtain ⟨C, hC_pos, hC⟩ := norm_resolventComplexHat_le_exp hu0 hupi
  have hc_pos : 0 < Real.pi - |Real.pi - 2 * u| := by
    have : |Real.pi - 2 * u| < Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hint : Integrable (fun ω : ℝ ↦ C * Real.exp (-((Real.pi - |Real.pi - 2 * u|) * |ω|))) :=
    (TauCeti.integrable_exp_neg_mul_abs hc_pos).const_mul C
  refine hint.mono (continuous_hyperbolicResolventSymbol hu0 hupi).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  have h0 : |(0 : ℝ)| ≤ min (Real.pi / (4 * u)) (Real.pi / (4 * (Real.pi - u))) := by
    rw [abs_zero]
    exact le_min (by positivity) (div_nonneg Real.pi_pos.le (by linarith))
  have hbd := hC ω 0 h0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, resolventComplexHat_ofReal hupi ω,
    Complex.norm_real, Real.norm_eq_abs] at hbd
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hC_pos.le (Real.exp_pos _).le)]

/-- The `L¹` Fredholm resolvent kernel `Φ_u(x) = 𝓕⁻(ω ↦ Φ̃_u(2π ω))(x)`. -/
@[expose] def hyperbolicResolventKernel (u x : ℝ) : ℝ :=
  (𝓕⁻ (fun ξ : ℝ ↦ (hyperbolicResolventSymbol u (2 * Real.pi * ξ) : ℂ)) x).re

/-- Unfolding lemma for `hyperbolicResolventKernel`. -/
theorem hyperbolicResolventKernel_def (u x : ℝ) :
    hyperbolicResolventKernel u x =
      (𝓕⁻ (fun ξ : ℝ ↦ (hyperbolicResolventSymbol u (2 * Real.pi * ξ) : ℂ)) x).re := rfl

/-- The inverse Fourier integral of `ξ ↦ Φ̃_u(2π ξ)` is real-valued and equals `Φ_u(x)`. -/
theorem ofReal_hyperbolicResolventKernel (u x : ℝ) :
    (hyperbolicResolventKernel u x : ℂ) =
      𝓕⁻ (fun ξ : ℝ ↦ (hyperbolicResolventSymbol u (2 * Real.pi * ξ) : ℂ)) x := by
  rw [hyperbolicResolventKernel_def]
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    have him : (starRingEnd ℂ)
        (𝓕⁻ (fun ξ : ℝ ↦ (hyperbolicResolventSymbol u (2 * Real.pi * ξ) : ℂ)) x) =
        𝓕⁻ (fun ξ : ℝ ↦ (hyperbolicResolventSymbol u (2 * Real.pi * ξ) : ℂ)) x := by
      rw [Real.fourierInv_eq_fourier_comp_neg,
        Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
      have hconj : (fun v : ℝ ↦ (starRingEnd ℂ)
          (Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) •
            (hyperbolicResolventSymbol u (2 * Real.pi * (-v)) : ℂ))) =
          fun v : ℝ ↦
            Complex.exp (↑(-2 * Real.pi * (-v) * x) * Complex.I) •
              (hyperbolicResolventSymbol u (2 * Real.pi * (-(-v))) : ℂ) := by
        ext v
        rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg,
          show (2 * Real.pi * (-v) : ℝ) = -(2 * Real.pi * v) by ring,
          hyperbolicResolventSymbol_neg]
        congr 2
        push_cast
        ring
      rw [hconj]
      exact integral_neg_eq_self (fun v : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) •
          (hyperbolicResolventSymbol u (2 * Real.pi * (-v)) : ℂ)) volume
    have him0 := congrArg Complex.im him
    simp only [Complex.conj_im] at him0
    linarith

/-- Evenness of `hyperbolicResolventKernel` in `x`. -/
@[simp]
theorem hyperbolicResolventKernel_neg (u x : ℝ) :
    hyperbolicResolventKernel u (-x) = hyperbolicResolventKernel u x := by
  apply Complex.ofReal_injective
  simp only [ofReal_hyperbolicResolventKernel, Real.fourierInv_eq_fourier_comp_neg,
    Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * (-x)) * Complex.I) •
        (hyperbolicResolventSymbol u (2 * Real.pi * (-v)) : ℂ)) =
      fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (-v) * x) * Complex.I) •
        (hyperbolicResolventSymbol u (2 * Real.pi * (-(-v))) : ℂ) := by
    ext v
    simp only [smul_eq_mul, neg_neg]
    congr 1
    · congr 1; push_cast; ring
    · simp only [show (2 * Real.pi * (-v) : ℝ) = -(2 * Real.pi * v) by ring,
        hyperbolicResolventSymbol_neg]
  rw [heq]
  exact integral_neg_eq_self (fun v : ℝ ↦
    Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) •
      (hyperbolicResolventSymbol u (2 * Real.pi * (-v)) : ℂ)) volume

/-- Rescaled integral formula `2π * Φ_u(x) = ∫ ω, exp (I * x * ω) * Φ̃_u(ω)`. -/
theorem two_pi_mul_hyperbolicResolventKernel_eq (u x : ℝ) :
    ((2 * Real.pi * hyperbolicResolventKernel u x : ℝ) : ℂ) =
      ∫ ω : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
        (hyperbolicResolventSymbol u ω : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ofReal_hyperbolicResolventKernel, Real.fourierInv_eq_fourier_comp_neg,
    Real.fourier_real_eq_integral_exp_smul]
  have h1 : (2 * (Real.pi : ℂ)) * ∫ v : ℝ,
        Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) •
          (hyperbolicResolventSymbol u (2 * Real.pi * (-v)) : ℂ) =
      |(2 * Real.pi : ℝ)| • ∫ v : ℝ,
        Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * v : ℝ) : ℂ)) *
          (hyperbolicResolventSymbol u (2 * Real.pi * v) : ℂ) := by
    rw [abs_of_pos (by positivity), Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    have heq : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (-v) * x) * Complex.I) •
          (hyperbolicResolventSymbol u (2 * Real.pi * (-(-v))) : ℂ)) =
        fun v : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * v : ℝ) : ℂ)) *
          (hyperbolicResolventSymbol u (2 * Real.pi * v) : ℂ) := by
      ext v
      rw [smul_eq_mul, neg_neg]
      congr 1
      push_cast; ring_nf
    rw [← heq]
    exact (integral_neg_eq_self (fun v : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) •
        (hyperbolicResolventSymbol u (2 * Real.pi * (-v)) : ℂ)) volume).symm
  rw [h1]
  have hsub := MeasureTheory.Measure.integral_comp_mul_left (fun ω : ℝ ↦
      Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (hyperbolicResolventSymbol u ω : ℂ))
    (2 * Real.pi)
  have hsub' : (2 * Real.pi)⁻¹ • ∫ ω : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
        (hyperbolicResolventSymbol u ω : ℂ) =
      ∫ v : ℝ, Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * v : ℝ) : ℂ)) *
        (hyperbolicResolventSymbol u (2 * Real.pi * v) : ℂ) := by
    simpa [abs_of_pos Real.two_pi_pos] using hsub.symm
  rw [← hsub', abs_of_pos Real.two_pi_pos, smul_smul,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]

/-- Exponential decay `|Φ_u(x)| ≤ M * exp (-δ * |x|)` via strip contour shifting. -/
theorem abs_hyperbolicResolventKernel_le_exp {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    ∃ (M δ : ℝ), 0 < M ∧ 0 < δ ∧
      ∀ x : ℝ, |hyperbolicResolventKernel u x| ≤ M * Real.exp (-(δ * |x|)) := by
  let δ : ℝ := min (Real.pi / (4 * u)) (Real.pi / (4 * (Real.pi - u)))
  have hpiu : 0 < Real.pi - u := sub_pos.mpr hupi
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos Real.pi_pos (by positivity))
  have hδ_lt : 2 * δ ≤ min (Real.pi / (2 * u)) (Real.pi / (2 * (Real.pi - u))) := by
    refine le_min ?_ ?_
    · calc 2 * δ ≤ 2 * (Real.pi / (4 * u)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) two_pos.le
        _ = Real.pi / (2 * u) := by field_simp; ring
    · calc 2 * δ ≤ 2 * (Real.pi / (4 * (Real.pi - u))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) two_pos.le
        _ = Real.pi / (2 * (Real.pi - u)) := by field_simp; ring
  obtain ⟨C, hC_pos, hC⟩ := norm_resolventComplexHat_le_exp hu0 hupi
  have hc_pos : 0 < Real.pi - |Real.pi - 2 * u| := by
    have : |Real.pi - 2 * u| < Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  let c : ℝ := Real.pi - |Real.pi - 2 * u|
  have hint_bound : Integrable (fun ω : ℝ ↦ C * Real.exp (-(c * |ω|))) :=
    (TauCeti.integrable_exp_neg_mul_abs hc_pos).const_mul C
  let M₀ : ℝ := ∫ ω : ℝ, C * Real.exp (-(c * |ω|))
  let M : ℝ := (M₀ + 1) / (2 * Real.pi)
  have hM₀_nonneg : 0 ≤ M₀ := MeasureTheory.integral_nonneg fun ω ↦ by positivity
  refine ⟨M, δ, by positivity, hδ_pos, fun x ↦ ?_⟩
  suffices hpos_x : ∀ y : ℝ, 0 ≤ y → |hyperbolicResolventKernel u y| ≤ M * Real.exp (-(δ * y)) by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact hpos_x x hx
    · rw [abs_of_nonpos hx, ← hyperbolicResolventKernel_neg]
      exact hpos_x (-x) (neg_nonneg.mpr hx)
  intro y hy0
  let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (y : ℂ) * z) * resolventComplexHat u z
  let U' : Set ℂ := {z : ℂ | -(δ / 2) < z.im ∧ z.im < 3 * δ / 2}
  have hU' : IsOpen U' := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have hstrip' : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ δ → z ∈ U' := fun z h1 h2 ↦
    ⟨by linarith, by linarith⟩
  have h32_lt : 3 * δ / 2 < min (Real.pi / (2 * u)) (Real.pi / (2 * (Real.pi - u))) := by
    have : 3 * δ / 2 < 2 * δ := by linarith
    exact lt_of_lt_of_le this hδ_lt
  have hf_diff : DifferentiableOn ℂ f (U' \ ((∅ : Finset ℂ) : Set ℂ)) := by
    intro z hz
    have him : |z.im| < min (Real.pi / (2 * u)) (Real.pi / (2 * (Real.pi - u))) := by
      have him1 : |z.im| < 3 * δ / 2 := abs_lt.mpr ⟨by linarith [hz.1.1], hz.1.2⟩
      exact lt_trans him1 h32_lt
    have hf1 : DifferentiableAt ℂ (fun w ↦ Complex.exp (Complex.I * (y : ℂ) * w)) z :=
      ((differentiableAt_const _).mul differentiableAt_id).cexp
    have hf2 : DifferentiableAt ℂ (resolventComplexHat u) z :=
      (resolventComplexHat_analyticAt hu0 hupi him).differentiableAt
    exact (hf1.mul hf2).differentiableWithinAt
  have hf_mero : ∀ s ∈ (∅ : Finset ℂ), MeromorphicAt f s := fun _ hs ↦ by simp at hs
  have hf_line_int :
      ∀ t : ℝ, |t| ≤ δ → Integrable (fun ω : ℝ ↦ f ((ω : ℂ) + (t : ℂ) * Complex.I)) := by
    intro t ht
    have hcont : Continuous (fun ω : ℝ ↦ f ((ω : ℂ) + (t : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr fun ω ↦ ?_
      have him : |((ω : ℂ) + (t : ℂ) * Complex.I).im| <
          min (Real.pi / (2 * u)) (Real.pi / (2 * (Real.pi - u))) := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        exact lt_of_le_of_lt ht (lt_of_lt_of_le (by linarith) hδ_lt)
      have han := (resolventComplexHat_analyticAt hu0 hupi him).continuousAt
      have hc1 : Continuous (fun ω' : ℝ ↦
          Complex.exp (Complex.I * (y : ℂ) * ((ω' : ℂ) + (t : ℂ) * Complex.I))) :=
        ((continuous_const.mul (Complex.continuous_ofReal.add continuous_const)).cexp)
      have harg : Continuous (fun ω' : ℝ ↦ (ω' : ℂ) + (t : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      exact hc1.continuousAt.mul
        (han.comp (g := resolventComplexHat u)
          (f := fun ω' : ℝ ↦ (ω' : ℂ) + (t : ℂ) * Complex.I) harg.continuousAt)
    have hmult : Integrable (fun ω : ℝ ↦ Real.exp (-(y * t)) * (C * Real.exp (-(c * |ω|)))) :=
      hint_bound.const_mul _
    refine hmult.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (y : ℂ) * ((ω : ℂ) + (t : ℂ) * Complex.I)).re = -(y * t) := by
      simp [Complex.mul_re]
    rw [hre]
    have hbd := hC ω t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))]
    exact mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
  have hf_bot : Integrable (fun ω : ℝ ↦ f (ω : ℂ)) := by
    simpa using hf_line_int 0 (by simpa using hδ_pos.le)
  have hf_top : Integrable (fun ω : ℝ ↦ f ((ω : ℂ) + (δ : ℂ) * Complex.I)) :=
    hf_line_int δ (by rw [abs_of_pos hδ_pos])
  let V : ℝ → ℝ := fun R ↦ Real.exp (|y| * δ) * C * Real.exp (-(c * R))
  have hV : Tendsto V atTop (𝓝 0) := by
    have hneg : Tendsto (fun R : ℝ ↦ -(c * R)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc_pos tendsto_id)
    simpa [V, mul_zero] using (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg))
  have hstrip_bd : ∀ (R s : ℝ), |s| = R → ∀ t ∈ Set.Icc (0 : ℝ) δ,
      ‖f ((s : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V R := by
    intro R s hs t ht
    have hre : (Complex.I * (y : ℂ) * ((s : ℂ) + (t : ℂ) * Complex.I)).re = -(y * t) := by
      simp [Complex.mul_re]
    have hexp_le : Real.exp (-(y * t)) ≤ Real.exp (|y| * δ) := by
      refine Real.exp_le_exp.mpr ?_
      calc -(y * t) ≤ |-(y * t)| := le_abs_self _
        _ = |y| * t := by rw [abs_neg, abs_mul, abs_of_nonneg ht.1]
        _ ≤ |y| * δ := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
    have hhat := hC s t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    rw [hs] at hhat
    calc ‖f ((s : ℂ) + (t : ℂ) * Complex.I)‖
        = Real.exp (-(y * t)) * ‖resolventComplexHat u ((s : ℂ) + (t : ℂ) * Complex.I)‖ := by
          rw [norm_mul, Complex.norm_exp, hre]
      _ ≤ Real.exp (|y| * δ) * (C * Real.exp (-(c * R))) :=
          mul_le_mul hexp_le hhat (norm_nonneg _) (Real.exp_pos _).le
      _ = V R := by ring
  have hbound_pos : ∀ᶠ (R : ℝ) in atTop, ∀ t ∈ Set.Icc (0 : ℝ) δ,
      ‖f ((R : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V R :=
    eventually_atTop.mpr ⟨0, fun R hR t ht ↦ hstrip_bd R R (abs_of_nonneg hR) t ht⟩
  let fLeft : ℂ → ℂ := fun z ↦ f (((-z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)
  have hbound_neg : ∀ᶠ (R : ℝ) in atTop, ∀ t ∈ Set.Icc (0 : ℝ) δ,
      ‖fLeft ((R : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V R := by
    refine eventually_atTop.mpr ⟨0, fun R hR t ht ↦ ?_⟩
    have hre_z : ((R : ℂ) + (t : ℂ) * Complex.I).re = R := by simp
    have him_z : ((R : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    simp only [fLeft, hre_z, him_z]
    exact hstrip_bd R (-R) (by rw [abs_neg, abs_of_nonneg hR]) t ht
  have hf_right := Complex.tendsto_vertical_integral_of_norm_le hδ_pos.le hV hbound_pos
  have hf_left_aux := Complex.tendsto_vertical_integral_of_norm_le hδ_pos.le hV hbound_neg
  have hf_left : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..δ, f ((-R : ℝ) + (t : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine hf_left_aux.congr fun R ↦ ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [fLeft]
  have hcontour := Complex.strip_contour_shift_residue hδ_pos hU' hstrip'
    (fun _ hs ↦ by simp at hs) hf_diff hf_mero hf_bot hf_top hf_right hf_left
  simp only [Finset.sum_empty, mul_zero, sub_eq_zero] at hcontour
  have hbot_eq :
      (∫ ω : ℝ, f (ω : ℂ)) = ((2 * Real.pi * hyperbolicResolventKernel u y : ℝ) : ℂ) := by
    rw [two_pi_mul_hyperbolicResolventKernel_eq u y]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [f, resolventComplexHat_ofReal hupi ω]
  rw [hbot_eq] at hcontour
  have hnorm_top : ‖∫ ω : ℝ, f ((ω : ℂ) + (δ : ℂ) * Complex.I)‖ ≤
      M₀ * Real.exp (-(δ * y)) := by
    calc ‖∫ ω : ℝ, f ((ω : ℂ) + (δ : ℂ) * Complex.I)‖
        ≤ ∫ ω : ℝ, ‖f ((ω : ℂ) + (δ : ℂ) * Complex.I)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ ω : ℝ, Real.exp (-(δ * y)) * (C * Real.exp (-(c * |ω|))) := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hint_bound.const_mul _) (Filter.Eventually.of_forall fun ω ↦ ?_)
          have hre : (Complex.I * (y : ℂ) * ((ω : ℂ) + (δ : ℂ) * Complex.I)).re = -(δ * y) := by
            simp [Complex.mul_re]; ring
          dsimp only [f]
          rw [norm_mul, Complex.norm_exp, hre]
          exact mul_le_mul_of_nonneg_left (hC ω δ (by rw [abs_of_pos hδ_pos])) (Real.exp_pos _).le
      _ = Real.exp (-(δ * y)) * M₀ := by rw [MeasureTheory.integral_const_mul]
      _ = M₀ * Real.exp (-(δ * y)) := by ring
  rw [← hcontour] at hnorm_top
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at hnorm_top
  calc |hyperbolicResolventKernel u y|
      = (2 * Real.pi)⁻¹ * (2 * Real.pi * |hyperbolicResolventKernel u y|) := by
        field_simp [Real.two_pi_pos.ne']
    _ ≤ (2 * Real.pi)⁻¹ * (M₀ * Real.exp (-(δ * y))) :=
        mul_le_mul_of_nonneg_left hnorm_top (by positivity)
    _ ≤ M * Real.exp (-(δ * y)) := by
        rw [show M = (2 * Real.pi)⁻¹ * (M₀ + 1) by dsimp [M]; ring, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (by positivity)

/-- Continuity of `hyperbolicResolventKernel u` for `0 < u < π`. -/
theorem continuous_hyperbolicResolventKernel {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    Continuous (hyperbolicResolventKernel u) := by
  let g : ℝ → ℂ := fun ω ↦ (hyperbolicResolventSymbol u ω : ℂ)
  have hcont : Continuous (fun x : ℝ ↦
      ∫ ω : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * g ω) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun ω : ℝ ↦ |hyperbolicResolventSymbol u ω|) ?_ (fun x ↦ ?_)
      (integrable_hyperbolicResolventSymbol hu0 hupi).abs ?_
    · intro x
      have hc : Continuous (fun ω : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * g ω) :=
        ((continuous_const.mul Complex.continuous_ofReal).cexp).mul
          (Complex.continuous_ofReal.comp (continuous_hyperbolicResolventSymbol hu0 hupi))
      exact hc.aestronglyMeasurable
    · filter_upwards with ω
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (Complex.I * (x : ℂ) * (ω : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
    · filter_upwards with ω
      exact ((continuous_const.mul Complex.continuous_ofReal |>.mul continuous_const).cexp).mul
        continuous_const
  have hfun : hyperbolicResolventKernel u = fun x : ℝ ↦
      (1 / (2 * Real.pi)) * (∫ ω : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * g ω).re := by
    ext x
    have := congrArg Complex.re (two_pi_mul_hyperbolicResolventKernel_eq u x)
    simp only [Complex.ofReal_re] at this
    rw [← this]
    field_simp [Real.two_pi_pos.ne']
  rw [hfun]
  exact continuous_const.mul (Complex.continuous_re.comp hcont)

/-- Integrability of `hyperbolicResolventKernel u` for `0 < u < π`. -/
theorem integrable_hyperbolicResolventKernel {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    Integrable (hyperbolicResolventKernel u) := by
  obtain ⟨M, δ, hM, hδ, hle⟩ := abs_hyperbolicResolventKernel_le_exp hu0 hupi
  have hint : Integrable (fun x : ℝ ↦ M * Real.exp (-(δ * |x|))) :=
    (TauCeti.integrable_exp_neg_mul_abs hδ).const_mul M
  refine hint.mono (continuous_hyperbolicResolventKernel hu0 hupi).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hM.le (Real.exp_pos _).le)]
  exact hle x

/-- Exact Fourier transform of `hyperbolicResolventKernel u` for `0 < u < π`. -/
theorem fourier_hyperbolicResolventKernel {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (hyperbolicResolventKernel u x : ℂ)) ξ =
      (hyperbolicResolventSymbol u (-2 * Real.pi * ξ) : ℂ) := by
  let g : ℝ → ℂ := fun ζ ↦ (hyperbolicResolventSymbol u (2 * Real.pi * ζ) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp
      ((continuous_hyperbolicResolventSymbol hu0 hupi).comp (continuous_const.mul continuous_id))
  have hg_int : Integrable g :=
    (MeasureTheory.integrable_comp_mul_left_iff
      (fun ω : ℝ ↦ (hyperbolicResolventSymbol u ω : ℂ)) Real.two_pi_pos.ne').mpr
        (integrable_hyperbolicResolventSymbol hu0 hupi).ofReal
  have hfourier_inv_eq : 𝓕⁻ g = fun x : ℝ ↦ (hyperbolicResolventKernel u x : ℂ) := by
    ext x
    exact (ofReal_hyperbolicResolventKernel u x).symm
  have hfourier_eq : 𝓕 g = fun x : ℝ ↦ (hyperbolicResolventKernel u (-x) : ℂ) := by
    ext x
    rw [Real.fourier_real_eq_integral_exp_smul, ← congrFun hfourier_inv_eq (-x),
      Real.fourierInv_eq_fourier_comp_neg, Real.fourier_real_eq_integral_exp_smul]
    conv_rhs => rw [← integral_neg_eq_self _ volume]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    simp only [g, smul_eq_mul, neg_neg]
    congr 1
    push_cast; ring_nf
  have hfg_int : Integrable (𝓕 g) := by
    have h1 : Integrable (fun x : ℝ ↦ (hyperbolicResolventKernel u (-x) : ℂ)) := by
      simp only [hyperbolicResolventKernel_neg]
      exact (integrable_hyperbolicResolventKernel hu0 hupi).ofReal
    rwa [← hfourier_eq] at h1
  have hinv := congrFun (Continuous.fourier_fourierInv_eq hg_cont hg_int hfg_int) ξ
  rw [hfourier_inv_eq] at hinv
  rw [hinv]
  simp only [g, show (2 * Real.pi * ξ : ℝ) = -(-2 * Real.pi * ξ) by ring,
    hyperbolicResolventSymbol_neg]

/-- Physicist Fourier integral of `hyperbolicResolventKernel u` for `0 < u < π`. -/
theorem integral_cexp_mul_hyperbolicResolventKernel {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (hyperbolicResolventKernel u x : ℂ) =
      (hyperbolicResolventSymbol u ω : ℂ) := by
  have h := fourier_hyperbolicResolventKernel hu0 hupi (-ω / (2 * Real.pi))
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  have heq : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * (-ω / (2 * Real.pi))) * Complex.I) •
        (hyperbolicResolventKernel u v : ℂ)) =
      fun v : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) * (ω : ℂ)) *
        (hyperbolicResolventKernel u v : ℂ) := by
    ext v
    rw [smul_eq_mul]
    congr 2
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    field_simp [hpi]
  rw [heq] at h
  have harg : -2 * Real.pi * (-ω / (2 * Real.pi)) = ω := by
    field_simp [Real.two_pi_pos.ne']
  rwa [harg] at h

/-- Total integral of `hyperbolicResolventKernel u` for `0 < u < π`. -/
theorem integral_hyperbolicResolventKernel {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    ∫ x : ℝ, hyperbolicResolventKernel u x =
      -(Real.pi - 2 * u) / (8 * Real.pi * (Real.pi - u)) := by
  have h := integral_cexp_mul_hyperbolicResolventKernel hu0 hupi 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    hyperbolicResolventSymbol_zero] at h
  have hcomm := Complex.ofRealCLM.integral_comp_comm (integrable_hyperbolicResolventKernel hu0 hupi)
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [hcomm] at h
  exact Complex.ofReal_injective h

/-! ### Global Fredholm convolution existence and uniqueness on `L¹(ℝ)` -/

private lemma fourier_real_convolution_mul {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ((f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x : ℂ)) ξ =
      𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ * 𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ := by
  have hc : (fun x : ℝ ↦ ((f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x : ℂ)) =
      (fun x : ℝ ↦ (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x : ℝ ↦ (g x : ℂ)) := by
    ext x
    simp only [MeasureTheory.convolution_mul]
    by_cases h : Integrable (fun t : ℝ ↦ f t * g (x - t))
    · have hcomm := Complex.ofRealCLM.integral_comp_comm h
      simpa [Complex.ofRealCLM_apply] using hcomm.symm
    · have hc_not : ¬ Integrable (fun t : ℝ ↦ (f t : ℂ) * (g (x - t) : ℂ)) := by
        intro hc_int
        have hre := Complex.reCLM.integrable_comp hc_int
        exact h (by simpa [Complex.reCLM_apply] using hre)
      rw [MeasureTheory.integral_undef h, MeasureTheory.integral_undef hc_not, Complex.ofReal_zero]
  rw [hc]
  exact Real.fourier_mul_convolution_eq hf.ofReal hg.ofReal ξ

private lemma convolutionExistsAt_of_bounded {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hf_bd : ∀ t : ℝ, ‖f t‖ ≤ C)
    (hg : Integrable g) (x : ℝ) :
    ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℝ ℝ) volume := by
  have hg_sub : Integrable (fun t : ℝ ↦ g (x - t)) := hg.comp_sub_left x
  refine (hg_sub.bdd_mul (c := C) hf_meas (Filter.Eventually.of_forall hf_bd)).congr
    (Filter.Eventually.of_forall fun t ↦ rfl)

private lemma hyperbolicPoissonKernel_two_mul_props {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    let K : ℝ → ℝ := hyperbolicPoissonKernel (2 * u)
    0 < 2 * u ∧ 2 * u < 2 * Real.pi ∧ Real.cos (2 * u) < 1 ∧
      Continuous K ∧ Integrable K ∧
        (∀ t : ℝ, ‖K t‖ ≤ |Real.sin (2 * u)| / (1 - Real.cos (2 * u))) ∧
          BddAbove (Set.range fun y ↦ ‖K y‖) := by
  have h2u0 : 0 < 2 * u := by linarith
  have h2u2 : 2 * u < 2 * Real.pi := by linarith
  have hcos : Real.cos (2 * u) < 1 := cos_lt_one_of_mem_Ioo h2u0 h2u2
  refine ⟨h2u0, h2u2, hcos, continuous_hyperbolicPoissonKernel hcos,
    integrable_hyperbolicPoissonKernel hcos, fun t ↦ abs_hyperbolicPoissonKernel_le hcos t, ?_⟩
  refine ⟨|Real.sin (2 * u)| / (1 - Real.cos (2 * u)), ?_⟩
  rintro _ ⟨y, rfl⟩
  exact abs_hyperbolicPoissonKernel_le hcos y

private lemma integrable_fourier_integrand {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Integrable (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v) := by
  have hc : Continuous (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I)) :=
    ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul
      continuous_const)).mul continuous_const).cexp
  refine hf.mono (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hre : (↑(-2 * Real.pi * v * ξ) * Complex.I).re = 0 := by simp
  rw [smul_eq_mul, norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]

private lemma real_fourier_linear2 {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (a b : ℂ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ a * (f x : ℂ) + b * (g x : ℂ)) ξ =
      a * 𝓕 (fun x ↦ (f x : ℂ)) ξ + b * 𝓕 (fun x ↦ (g x : ℂ)) ξ := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  have hf' := (integrable_fourier_integrand hf.ofReal ξ).const_mul a
  have hg' := (integrable_fourier_integrand hg.ofReal ξ).const_mul b
  simp only [smul_eq_mul] at hf' hg'
  have h1 : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) *
      (a * (f v : ℂ) + b * (g v : ℂ))) =
      fun v ↦ a * (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * (f v : ℂ)) +
        b * (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * (g v : ℂ)) := by ext v; ring
  rw [h1]
  refine (MeasureTheory.integral_add hf' hg').trans ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rfl

private lemma real_fourier_linear3 {f g h : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) (a b c : ℂ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ a * (f x : ℂ) + b * (g x : ℂ) + c * (h x : ℂ)) ξ =
      a * 𝓕 (fun x ↦ (f x : ℂ)) ξ + b * 𝓕 (fun x ↦ (g x : ℂ)) ξ +
        c * 𝓕 (fun x ↦ (h x : ℂ)) ξ := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  have hf' := (integrable_fourier_integrand hf.ofReal ξ).const_mul a
  have hg' := (integrable_fourier_integrand hg.ofReal ξ).const_mul b
  have hh' := (integrable_fourier_integrand hh.ofReal ξ).const_mul c
  simp only [smul_eq_mul] at hf' hg' hh'
  have hfg' : Integrable (fun v : ℝ ↦
      a * (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * (f v : ℂ)) +
      b * (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * (g v : ℂ))) := hf'.add hg'
  have h1 : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) *
      (a * (f v : ℂ) + b * (g v : ℂ) + c * (h v : ℂ))) = fun v ↦
      (a * (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * (f v : ℂ)) +
        b * (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * (g v : ℂ))) +
      c * (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * (h v : ℂ)) := by ext v; ring
  rw [h1]
  refine (MeasureTheory.integral_add hfg' hh').trans ?_
  refine (congrArg₂ (· + ·) (MeasureTheory.integral_add hf' hg') rfl).trans ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  rfl

/-- Exact pointwise resolvent identity
`(2π)⁻¹ K_{2u}(x) + 2 (K_{2u} ⋆ Φ_u)(x) + 4π Φ_u(x) = 0` for `0 < u < π`. -/
theorem hyperbolicFredholm_resolvent_identity {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (x : ℝ) :
    (1 / (2 * Real.pi)) * hyperbolicPoissonKernel (2 * u) x +
      2 * (hyperbolicPoissonKernel (2 * u) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        hyperbolicResolventKernel u) x +
      4 * Real.pi * hyperbolicResolventKernel u x = 0 := by
  let K : ℝ → ℝ := hyperbolicPoissonKernel (2 * u)
  let Φ : ℝ → ℝ := hyperbolicResolventKernel u
  obtain ⟨h2u0, h2u2, _, hK_cont, hK_int, _, hK_bdd⟩ :=
    hyperbolicPoissonKernel_two_mul_props hu0 hupi
  have hΦ_cont : Continuous Φ := continuous_hyperbolicResolventKernel hu0 hupi
  have hΦ_int : Integrable Φ := integrable_hyperbolicResolventKernel hu0 hupi
  have hKΦ_cont : Continuous (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) :=
    BddAbove.continuous_convolution_left_of_integrable
      (ContinuousLinearMap.mul ℝ ℝ) hK_bdd hK_cont hΦ_int
  have hKΦ_int : Integrable (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) :=
    hK_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hΦ_int
  let H : ℝ → ℂ := fun y ↦ (((1 / (2 * Real.pi)) * K y +
    2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) y + 4 * Real.pi * Φ y : ℝ) : ℂ)
  have hH_cont : Continuous H :=
    Complex.continuous_ofReal.comp
      (((continuous_const.mul hK_cont).add (continuous_const.mul hKΦ_cont)).add
        (continuous_const.mul hΦ_cont))
  have hH_int : Integrable H :=
    (((hK_int.const_mul _).add (hKΦ_int.const_mul _)).add (hΦ_int.const_mul _)).ofReal
  have hH_fourier : 𝓕 H = 0 := by
    ext ξ
    have hH_split : H = fun y ↦ (1 / (2 * Real.pi) : ℂ) * (K y : ℂ) +
        (2 : ℂ) * ((K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) y : ℂ) +
        (4 * Real.pi : ℂ) * (Φ y : ℂ) := by ext y; simp [H]
    simp only [Pi.zero_apply]
    rw [hH_split, real_fourier_linear3 hK_int hKΦ_int hΦ_int
      (1 / (2 * Real.pi) : ℂ) 2 (4 * Real.pi : ℂ) ξ]
    dsimp only [K, Φ]
    rw [fourier_hyperbolicPoissonKernel h2u0 h2u2 ξ,
      fourier_real_convolution_mul hK_int hΦ_int ξ,
      fourier_hyperbolicPoissonKernel h2u0 h2u2 ξ,
      fourier_hyperbolicResolventKernel hu0 hupi ξ]
    have hid := congrArg Complex.ofReal (inv_hyperbolicFredholmDenom_eq hupi (-2 * Real.pi * ξ))
    have hden_ne : (hyperbolicFredholmDenom u (-2 * Real.pi * ξ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hyperbolicFredholmDenom_pos hupi (-2 * Real.pi * ξ)).ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdef : (hyperbolicFredholmDenom u (-2 * Real.pi * ξ) : ℂ) =
        4 * (Real.pi : ℂ) + 2 * (hyperbolicPoissonSymbol (2 * u) (-2 * Real.pi * ξ) : ℂ) := by
      simp [hyperbolicFredholmDenom_def]
    simp only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at hid
    have hΦ_eq : (hyperbolicResolventSymbol u (-2 * Real.pi * ξ) : ℂ) =
        (hyperbolicFredholmDenom u (-2 * Real.pi * ξ) : ℂ)⁻¹ - (4 * (Real.pi : ℂ))⁻¹ := by
      linear_combination -hid
    have hdef_ne : (4 * (Real.pi : ℂ) +
        2 * (hyperbolicPoissonSymbol (2 * u) (-2 * Real.pi * ξ) : ℂ)) ≠ 0 := hdef ▸ hden_ne
    rw [hΦ_eq, hdef]
    have hhalf : (1 / (2 * (Real.pi : ℂ))) = 2 * (4 * (Real.pi : ℂ))⁻¹ := by
      field_simp [hpi]; ring
    have h4 : (4 * (Real.pi : ℂ)) * (4 * (Real.pi : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ (mul_ne_zero (by norm_num) hpi)
    have hD : (4 * (Real.pi : ℂ) + 2 * (hyperbolicPoissonSymbol (2 * u) (-2 * Real.pi * ξ) : ℂ)) *
        (4 * (Real.pi : ℂ) + 2 * (hyperbolicPoissonSymbol (2 * u) (-2 * Real.pi * ξ) : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ hdef_ne
    rw [hhalf]
    linear_combination hD - h4
  have hH0 := Continuous.eq_zero_of_fourier_eq_zero hH_cont hH_int hH_fourier
  exact Complex.ofReal_injective (by simpa [H] using congrFun hH0 x)

/-- Shifted Dirac-source resolvent identity:
`4π Φ_u(x - a) + 2 (K_{2u} ⋆ Φ_u(· - a))(x) + (2π)⁻¹ K_{2u}(x - a) = 0`. -/
theorem hyperbolicFredholm_dirac_kernel {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (a x : ℝ) :
    4 * Real.pi * hyperbolicResolventKernel u (x - a) +
      2 * (hyperbolicPoissonKernel (2 * u) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        fun y ↦ hyperbolicResolventKernel u (y - a)) x +
      (2 * Real.pi)⁻¹ * hyperbolicPoissonKernel (2 * u) (x - a) = 0 := by
  have hconv : (hyperbolicPoissonKernel (2 * u) ⋆[ContinuousLinearMap.mul ℝ ℝ]
      fun y ↦ hyperbolicResolventKernel u (y - a)) x =
      (hyperbolicPoissonKernel (2 * u) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        hyperbolicResolventKernel u) (x - a) := by
    simp only [MeasureTheory.convolution_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    ring_nf
  rw [hconv]
  have hid := hyperbolicFredholm_resolvent_identity hu0 hupi (x - a)
  rw [one_div] at hid
  linarith

/-- Existence and explicit formula for the unique `L¹(ℝ)` solution of
`4π ρ + 2 (K_{2u} ⋆ ρ) = F` for `0 < u < π` and `F ∈ L¹(ℝ)`. -/
theorem hyperbolicFredholm_exists {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F : ℝ → ℝ} (hF : Integrable F) :
    let ρ : ℝ → ℝ := fun x ↦
      (4 * Real.pi)⁻¹ * F x + (hyperbolicResolventKernel u ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x
    Integrable ρ ∧
      (∀ x : ℝ, 4 * Real.pi * ρ x +
        2 * (hyperbolicPoissonKernel (2 * u) ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ) x = F x) ∧
      (∀ ω : ℝ, ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (ρ x : ℂ) =
        ((hyperbolicFredholmDenom u ω)⁻¹ : ℂ) *
          ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (F x : ℂ)) := by
  intro ρ
  let K : ℝ → ℝ := hyperbolicPoissonKernel (2 * u)
  let Φ : ℝ → ℝ := hyperbolicResolventKernel u
  obtain ⟨_, _, _, hK_cont, hK_int, hK_bd, hK_bdd⟩ :=
    hyperbolicPoissonKernel_two_mul_props hu0 hupi
  let C_K : ℝ := |Real.sin (2 * u)| / (1 - Real.cos (2 * u))
  have hΦ_cont : Continuous Φ := continuous_hyperbolicResolventKernel hu0 hupi
  have hΦ_int : Integrable Φ := integrable_hyperbolicResolventKernel hu0 hupi
  have hΦF_int : Integrable (Φ ⋆[ContinuousLinearMap.mul ℝ ℝ] F) :=
    hΦ_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hF
  have hρ_int : Integrable ρ := (hF.const_mul _).add hΦF_int
  refine ⟨hρ_int, ?_, ?_⟩
  · intro x
    obtain ⟨M, δ, hM, hδ, hΦ_exp⟩ := abs_hyperbolicResolventKernel_le_exp hu0 hupi
    have hΦ_bd : ∀ t : ℝ, ‖Φ t‖ ≤ M := fun t ↦ by
      rw [Real.norm_eq_abs]
      calc |Φ t| ≤ M * Real.exp (-(δ * |t|)) := hΦ_exp t
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ.le (abs_nonneg t)))) hM.le
        _ = M := mul_one _
    have hKΦ_ae : ∀ᵐ y ∂volume,
        ConvolutionExistsAt K Φ y (ContinuousLinearMap.mul ℝ ℝ) volume :=
      Filter.Eventually.of_forall
        (convolutionExistsAt_of_bounded hK_cont.aestronglyMeasurable hK_bd hΦ_int)
    have hΦF_norm : ∀ᵐ y ∂volume,
        ConvolutionExistsAt (fun t ↦ ‖Φ t‖) (fun t ↦ ‖F t‖) y
          (ContinuousLinearMap.mul ℝ ℝ) volume :=
      Filter.Eventually.of_forall (convolutionExistsAt_of_bounded
        hΦ_cont.norm.aestronglyMeasurable (fun t ↦ by simpa using hΦ_bd t) hF.norm)
    have hKΦF_norm :
        ConvolutionExistsAt (fun t ↦ ‖K t‖)
          ((fun t ↦ ‖Φ t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] fun t ↦ ‖F t‖) x
          (ContinuousLinearMap.mul ℝ ℝ) volume :=
      convolutionExistsAt_of_bounded hK_cont.norm.aestronglyMeasurable
        (fun t ↦ by simpa using hK_bd t)
        (hΦ_int.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hF.norm) x
    have hassoc : (K ⋆[ContinuousLinearMap.mul ℝ ℝ] (Φ ⋆[ContinuousLinearMap.mul ℝ ℝ] F)) x =
        ((K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x :=
      (MeasureTheory.convolution_assoc (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) (fun a b c ↦ mul_assoc a b c)
        hK_cont.aestronglyMeasurable hΦ_cont.aestronglyMeasurable hF.aestronglyMeasurable
        hKΦ_ae hΦF_norm hKΦF_norm).symm
    have hKF_ex : ConvolutionExistsAt K ((4 * Real.pi)⁻¹ • F) x
        (ContinuousLinearMap.mul ℝ ℝ) volume :=
      convolutionExistsAt_of_bounded hK_cont.aestronglyMeasurable hK_bd (hF.const_mul _) x
    have hKΦF_ex : ConvolutionExistsAt K (Φ ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x
        (ContinuousLinearMap.mul ℝ ℝ) volume :=
      convolutionExistsAt_of_bounded hK_cont.aestronglyMeasurable hK_bd hΦF_int x
    have hK_split : (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ) x =
        (4 * Real.pi)⁻¹ * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x +
          ((K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x := by
      have h1 : (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ) x =
          (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ((4 * Real.pi)⁻¹ • F)) x +
            (K ⋆[ContinuousLinearMap.mul ℝ ℝ] (Φ ⋆[ContinuousLinearMap.mul ℝ ℝ] F)) x := by
        rw [MeasureTheory.convolution_mul, MeasureTheory.convolution_mul,
          MeasureTheory.convolution_mul]
        have hKF_int : Integrable (fun t : ℝ ↦ K t * ((4 * Real.pi)⁻¹ • F) (x - t)) := by
          simpa [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using hKF_ex
        have hKΦF_int : Integrable (fun t : ℝ ↦
            K t * (Φ ⋆[ContinuousLinearMap.mul ℝ ℝ] F) (x - t)) := by
          simpa [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using hKΦF_ex
        rw [← MeasureTheory.integral_add hKF_int hKΦF_int]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp [ρ]; ring
      have h2 : (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ((4 * Real.pi)⁻¹ • F)) x =
          (4 * Real.pi)⁻¹ * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x := by
        simp only [MeasureTheory.convolution_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
          ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        ring
      rw [h1, h2, hassoc]
    have hΦF_ex : Integrable (fun t : ℝ ↦ Φ t * F (x - t)) :=
      convolutionExistsAt_of_bounded hΦ_cont.aestronglyMeasurable hΦ_bd hF x
    have hKF_ex2 : Integrable (fun t : ℝ ↦ K t * F (x - t)) :=
      convolutionExistsAt_of_bounded hK_cont.aestronglyMeasurable hK_bd hF x
    have hKΦ_bd : ∃ C2 : ℝ, ∀ t : ℝ, ‖(K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) t‖ ≤ C2 := by
      refine ⟨C_K * ∫ s : ℝ, ‖Φ s‖, fun t ↦ ?_⟩
      simp only [MeasureTheory.convolution_mul, Real.norm_eq_abs]
      calc |∫ s : ℝ, K s * Φ (t - s)|
          ≤ ∫ s : ℝ, |K s * Φ (t - s)| := MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ s : ℝ, C_K * |Φ (t - s)| := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (hΦ_int.abs.comp_sub_left t |>.const_mul C_K) (Filter.Eventually.of_forall fun s ↦ ?_)
            dsimp only
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hK_bd s) (abs_nonneg _)
        _ = C_K * ∫ s : ℝ, |Φ (t - s)| := MeasureTheory.integral_const_mul _ _
        _ = C_K * ∫ s : ℝ, ‖Φ s‖ := by
            congr 1
            simpa [Real.norm_eq_abs] using
              MeasureTheory.integral_sub_left_eq_self (fun s ↦ |Φ s|) volume t
    obtain ⟨C2, hC2⟩ := hKΦ_bd
    have hKΦ_cont : Continuous (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) :=
      BddAbove.continuous_convolution_left_of_integrable
        (ContinuousLinearMap.mul ℝ ℝ) hK_bdd hK_cont hΦ_int
    have hKΦ_F_ex : Integrable (fun t : ℝ ↦ (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) t * F (x - t)) :=
      convolutionExistsAt_of_bounded hKΦ_cont.aestronglyMeasurable hC2 hF x
    have hcomb : 4 * Real.pi * (Φ ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x +
        2 * ((4 * Real.pi)⁻¹ * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x +
          ((K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x) =
        ∫ t : ℝ, (4 * Real.pi * Φ t + 2 * (4 * Real.pi)⁻¹ * K t +
          2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) t) * F (x - t) := by
      conv_lhs =>
        rw [MeasureTheory.convolution_mul, MeasureTheory.convolution_mul,
          MeasureTheory.convolution_mul]
      have ha1 : Integrable (fun t : ℝ ↦ (4 * Real.pi) * (Φ t * F (x - t))) :=
        hΦF_ex.const_mul (4 * Real.pi)
      have ha2 : Integrable (fun t : ℝ ↦ (2 * (4 * Real.pi)⁻¹) * (K t * F (x - t))) :=
        hKF_ex2.const_mul (2 * (4 * Real.pi)⁻¹)
      have ha3 : Integrable
          (fun t : ℝ ↦ (2 : ℝ) * ((K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) t * F (x - t))) :=
        hKΦ_F_ex.const_mul 2
      have ha23 : Integrable (fun t : ℝ ↦ (2 * (4 * Real.pi)⁻¹) * (K t * F (x - t)) +
          (2 : ℝ) * ((K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) t * F (x - t))) := ha2.add ha3
      rw [mul_add, ← mul_assoc, ← MeasureTheory.integral_const_mul (4 * Real.pi),
        ← MeasureTheory.integral_const_mul (2 * (4 * Real.pi)⁻¹),
        ← MeasureTheory.integral_const_mul 2, ← MeasureTheory.integral_add ha2 ha3,
        ← MeasureTheory.integral_add ha1 ha23]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only; ring
    have hzero : ∫ t : ℝ, (4 * Real.pi * Φ t + 2 * (4 * Real.pi)⁻¹ * K t +
        2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) t) * F (x - t) = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      have h := hyperbolicFredholm_resolvent_identity hu0 hupi t
      have h2 : 2 * (4 * Real.pi)⁻¹ = 1 / (2 * Real.pi) := by field_simp [Real.pi_ne_zero]; ring
      have heq : 4 * Real.pi * Φ t + 2 * (4 * Real.pi)⁻¹ * K t +
          2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) t = 0 := by rw [h2]; linarith
      dsimp only; rw [heq, zero_mul]; rfl
    rw [hK_split]; dsimp [ρ]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc 4 * Real.pi * ((4 * Real.pi)⁻¹ * F x + (Φ ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x) +
          2 * ((4 * Real.pi)⁻¹ * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x +
            ((K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x)
        = F x + (4 * Real.pi * (Φ ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x +
            2 * ((4 * Real.pi)⁻¹ * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x +
              ((K ⋆[ContinuousLinearMap.mul ℝ ℝ] Φ) ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x)) := by
          field_simp [hpi]; ring
      _ = F x + 0 := by rw [hcomb, hzero]
      _ = F x := add_zero _
  · intro ω
    have hρ_split : (fun x : ℝ ↦ (ρ x : ℂ)) = fun x ↦ (4 * Real.pi : ℂ)⁻¹ * (F x : ℂ) +
        (1 : ℂ) * ((Φ ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x : ℂ) := by ext x; simp [ρ, Φ]
    have hF_eval : ∀ g : ℝ → ℝ, Integrable g →
        ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (g x : ℂ) =
          𝓕 (fun x : ℝ ↦ (g x : ℂ)) (-ω / (2 * Real.pi)) := by
      intro g _
      rw [Real.fourier_real_eq_integral_exp_smul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only; rw [smul_eq_mul]; congr 2
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast; field_simp [hpi]
    rw [hF_eval ρ hρ_int, hρ_split,
      real_fourier_linear2 hF hΦF_int ((4 * Real.pi : ℂ)⁻¹) 1 (-ω / (2 * Real.pi)), one_mul]
    dsimp only [Φ]
    rw [fourier_real_convolution_mul hΦ_int hF (-ω / (2 * Real.pi)),
      fourier_hyperbolicResolventKernel hu0 hupi (-ω / (2 * Real.pi))]
    have harg : -2 * Real.pi * (-ω / (2 * Real.pi)) = ω := by
      field_simp [Real.two_pi_pos.ne']
    have hid := congrArg Complex.ofReal (inv_hyperbolicFredholmDenom_eq hupi ω)
    simp only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at hid
    rw [harg, ← hF_eval F hF, ← add_mul, ← hid]

/-- Even-kernel existence for `4π ρ(x) + ∫ γ, (K_{2u}(x - γ) + K_{2u}(x + γ)) ρ γ = F(x)` when
`F ∈ L¹(ℝ)` is even (`∀ x, F (-x) = F x`). -/
theorem hyperbolicFredholm_even_exists {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F : ℝ → ℝ} (hF : Integrable F) (hFeven : ∀ x : ℝ, F (-x) = F x) :
    let ρ : ℝ → ℝ := fun x ↦
      (4 * Real.pi)⁻¹ * F x + (hyperbolicResolventKernel u ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x
    Integrable ρ ∧ (∀ x : ℝ, ρ (-x) = ρ x) ∧ (∀ x : ℝ, 4 * Real.pi * ρ x +
        ∫ γ : ℝ, (hyperbolicPoissonKernel (2 * u) (x - γ) +
          hyperbolicPoissonKernel (2 * u) (x + γ)) * ρ γ = F x) ∧
      (∀ ω : ℝ, ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (ρ x : ℂ) =
        ((hyperbolicFredholmDenom u ω)⁻¹ : ℂ) *
          ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (F x : ℂ)) := by
  intro ρ
  obtain ⟨hρ_int, hρ_eq, hρ_ft⟩ := hyperbolicFredholm_exists hu0 hupi hF
  have hρ_even : ∀ x : ℝ, ρ (-x) = ρ x := by
    intro x; dsimp [ρ]; rw [hFeven x]; congr 1
    simp only [MeasureTheory.convolution_mul]
    rw [← integral_neg_eq_self (fun t : ℝ ↦ hyperbolicResolventKernel u t * F (-x - t)) volume]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [hyperbolicResolventKernel_neg, show -x - (-t) = -(x - t) by ring, hFeven]
  refine ⟨hρ_int, hρ_even, ?_, hρ_ft⟩
  intro x
  let K : ℝ → ℝ := hyperbolicPoissonKernel (2 * u)
  let C_K : ℝ := |Real.sin (2 * u)| / (1 - Real.cos (2 * u))
  obtain ⟨_, _, _, hK_cont, _, hK_bd, _⟩ := hyperbolicPoissonKernel_two_mul_props hu0 hupi
  have hint_sub : Integrable (fun γ : ℝ ↦ K (x - γ) * ρ γ) := hρ_int.bdd_mul (c := C_K)
    (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun γ ↦ hK_bd (x - γ))
  have hint_add : Integrable (fun γ : ℝ ↦ K (x + γ) * ρ γ) := hρ_int.bdd_mul (c := C_K)
    (hK_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun γ ↦ hK_bd (x + γ))
  have h1 : (∫ γ : ℝ, K (x - γ) * ρ γ) = (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ) x := by
    simp only [MeasureTheory.convolution_mul]
    rw [← MeasureTheory.integral_sub_left_eq_self (fun t : ℝ ↦ K t * ρ (x - t)) volume x]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_); ring_nf
  have h2 : (∫ γ : ℝ, K (x + γ) * ρ γ) = (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ) x := by
    rw [← integral_neg_eq_self (fun γ : ℝ ↦ K (x + γ) * ρ γ) volume, ← h1]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
    dsimp only; rw [hρ_even γ]; ring_nf
  have hsplit : ∫ γ : ℝ, (K (x - γ) + K (x + γ)) * ρ γ =
      2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ) x := by
    have hfun : (fun γ : ℝ ↦ (K (x - γ) + K (x + γ)) * ρ γ) =
        fun γ : ℝ ↦ K (x - γ) * ρ γ + K (x + γ) * ρ γ := by ext γ; ring
    rw [hfun, MeasureTheory.integral_add hint_sub hint_add, h1, h2]; ring
  rw [hsplit]; exact hρ_eq x

/-- Uniqueness almost everywhere of `L¹(ℝ)` solutions to `4π ρ + 2 (K_{2u} ⋆ ρ) = F` a.e. -/
theorem hyperbolicFredholm_unique_ae {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : Integrable ρ₁) (hρ₂ : Integrable ρ₂)
    (heq₁ : ∀ᵐ x ∂volume, 4 * Real.pi * ρ₁ x +
      2 * (hyperbolicPoissonKernel (2 * u) ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₁) x = F x)
    (heq₂ : ∀ᵐ x ∂volume, 4 * Real.pi * ρ₂ x +
      2 * (hyperbolicPoissonKernel (2 * u) ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₂) x = F x) :
    ρ₁ =ᵐ[volume] ρ₂ := by
  let K : ℝ → ℝ := hyperbolicPoissonKernel (2 * u)
  let Δ : ℝ → ℝ := fun x ↦ ρ₁ x - ρ₂ x
  obtain ⟨h2u0, h2u2, _, hK_cont, hK_int, hK_bd, hK_bdd⟩ :=
    hyperbolicPoissonKernel_two_mul_props hu0 hupi
  have hΔ_int : Integrable Δ := hρ₁.sub hρ₂
  have hΔ_eq : ∀ᵐ x ∂volume, 4 * Real.pi * Δ x +
      2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Δ) x = 0 := by
    filter_upwards [heq₁, heq₂] with x hx₁ hx₂
    have hconv1 : ConvolutionExistsAt K ρ₁ x (ContinuousLinearMap.mul ℝ ℝ) volume :=
      convolutionExistsAt_of_bounded hK_cont.aestronglyMeasurable hK_bd hρ₁ x
    have hconv2 : ConvolutionExistsAt K ρ₂ x (ContinuousLinearMap.mul ℝ ℝ) volume :=
      convolutionExistsAt_of_bounded hK_cont.aestronglyMeasurable hK_bd hρ₂ x
    have hsub : (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Δ) x =
        (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₁) x - (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₂) x := by
      simp only [MeasureTheory.convolution_mul, Δ]
      have hconv1' : Integrable (fun t : ℝ ↦ K t * ρ₁ (x - t)) := by
        simpa [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using hconv1
      have hconv2' : Integrable (fun t : ℝ ↦ K t * ρ₂ (x - t)) := by
        simpa [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using hconv2
      rw [← MeasureTheory.integral_sub hconv1' hconv2']
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      ring
    rw [hsub]
    dsimp [Δ]
    linarith
  let Δtilde : ℝ → ℝ := fun x ↦ -(2 * Real.pi)⁻¹ * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Δ) x
  have hΔ_ae : Δ =ᵐ[volume] Δtilde := by
    filter_upwards [hΔ_eq] with x hx
    dsimp [Δtilde]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    linarith
  have hΔ_fourier : 𝓕 (fun x : ℝ ↦ (Δtilde x : ℂ)) = 0 := by
    ext ξ
    have hfa : 𝓕 (fun x : ℝ ↦ (Δtilde x : ℂ)) ξ = 𝓕 (fun x : ℝ ↦ (Δ x : ℂ)) ξ := by
      simp only [Real.fourier_real_eq_integral_exp_smul]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hΔ_ae] with v hv
      rw [hv]
    have hzero : 𝓕 (fun x : ℝ ↦ ((4 * Real.pi * Δ x +
        2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Δ) x : ℝ) : ℂ)) ξ = 0 := by
      simp only [Real.fourier_real_eq_integral_exp_smul]
      calc ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
              ((4 * Real.pi * Δ v + 2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Δ) v : ℝ) : ℂ)
          = ∫ _ : ℝ, (0 : ℂ) :=
            MeasureTheory.integral_congr_ae (hΔ_eq.mono fun v hv ↦ by simp [hv])
        _ = 0 := by simp
    have hKΔ_int : Integrable (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Δ) :=
      hK_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hΔ_int
    have hsplit : (fun x : ℝ ↦ ((4 * Real.pi * Δ x +
        2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] Δ) x : ℝ) : ℂ)) =
        fun x ↦ (4 * Real.pi : ℂ) * (Δ x : ℂ) +
          (2 : ℂ) * ((K ⋆[ContinuousLinearMap.mul ℝ ℝ] Δ) x : ℂ) := by
      ext x; simp
    rw [hsplit, real_fourier_linear2 hΔ_int hKΔ_int (4 * Real.pi : ℂ) 2 ξ] at hzero
    dsimp only [K] at hzero
    rw [fourier_real_convolution_mul hK_int hΔ_int ξ,
      fourier_hyperbolicPoissonKernel h2u0 h2u2 ξ] at hzero
    have hfac : ((4 * (Real.pi : ℂ) +
        2 * (hyperbolicPoissonSymbol (2 * u) (-2 * Real.pi * ξ) : ℂ)) *
        𝓕 (fun x : ℝ ↦ (Δ x : ℂ)) ξ) = 0 := by
      linear_combination hzero
    have hden_ne : (4 * (Real.pi : ℂ) +
        2 * (hyperbolicPoissonSymbol (2 * u) (-2 * Real.pi * ξ) : ℂ)) ≠ 0 := by
      have hp := Complex.ofReal_ne_zero.mpr
        (hyperbolicFredholmDenom_pos hupi (-2 * Real.pi * ξ)).ne'
      simpa [hyperbolicFredholmDenom_def] using hp
    rw [hfa]
    exact (mul_eq_zero.mp hfac).resolve_left hden_ne
  have hΔtilde_cont : Continuous Δtilde :=
    continuous_const.mul (BddAbove.continuous_convolution_left_of_integrable
      (ContinuousLinearMap.mul ℝ ℝ) hK_bdd hK_cont hΔ_int)
  have hΔtilde_int : Integrable Δtilde :=
    (hK_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hΔ_int).const_mul _
  have h0 := Continuous.eq_zero_of_fourier_eq_zero (Complex.continuous_ofReal.comp hΔtilde_cont)
    hΔtilde_int.ofReal hΔ_fourier
  filter_upwards [hΔ_ae] with x hx
  have hx0 : Δtilde x = 0 := Complex.ofReal_injective (by simpa using congrFun h0 x)
  exact sub_eq_zero.mp (hx.trans hx0)

/-- Pointwise uniqueness of `L¹(ℝ)` solutions solving `4π ρ + 2 (K_{2u} ⋆ ρ) = F` everywhere. -/
theorem hyperbolicFredholm_unique {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : Integrable ρ₁) (hρ₂ : Integrable ρ₂)
    (heq₁ : ∀ x : ℝ, 4 * Real.pi * ρ₁ x +
      2 * (hyperbolicPoissonKernel (2 * u) ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₁) x = F x)
    (heq₂ : ∀ x : ℝ, 4 * Real.pi * ρ₂ x +
      2 * (hyperbolicPoissonKernel (2 * u) ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₂) x = F x) :
    ∀ x : ℝ, ρ₁ x = ρ₂ x := by
  have hae := hyperbolicFredholm_unique_ae hu0 hupi hρ₁ hρ₂
    (Filter.Eventually.of_forall heq₁) (Filter.Eventually.of_forall heq₂)
  intro x
  let K : ℝ → ℝ := hyperbolicPoissonKernel (2 * u)
  have hconv :
      (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₁) x = (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₂) x := by
    simp only [MeasureTheory.convolution_mul]
    refine MeasureTheory.integral_congr_ae ?_
    have hae_sub : (fun t ↦ ρ₁ (x - t)) =ᵐ[volume] (fun t ↦ ρ₂ (x - t)) := by
      have hm : MeasurePreserving (fun t : ℝ ↦ x - t) volume volume :=
        Measure.measurePreserving_sub_left volume x
      exact hm.quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [hae_sub] with t ht
    rw [ht]
  have hdiff : 4 * Real.pi * ρ₁ x + 2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₁) x =
      4 * Real.pi * ρ₂ x + 2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ₂) x :=
    (heq₁ x).trans (heq₂ x).symm
  rw [hconv] at hdiff
  have hpi4 : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  exact mul_left_cancel₀ hpi4 (by linarith)

end Fourier

end
