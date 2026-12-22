/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeZetaEm
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSmoothedShift
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaStirlingKernel
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Stirling and Gamma-Ratio Kernel Bounds on Horizontal Lines

This module establishes uniform explicit Stirling, Gamma-ratio, polar-term, and Mellin
contour-integral bounds along horizontal lines `z = x + i * t` (`t > 0`, `x ∈ [1 - B, B]`)
for the rational-weight smoothed approximate functional equation of the Riemann zeta function,
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.RiemannZeta.horizGammaRatio`: normalized completed-Gamma ratio kernel
  `(Gammaℝ (z + w) / Gammaℝ z) * exp (-i * (π / 4) * w) * (sqrt (t / (2 * π))) ^ (-w)`.
* `PaperLib.NumberTheory.RiemannZeta.horizGammaLogRem`: normalized log-Gamma remainder
  `logGamma ((z + w) / 2) - logGamma (z / 2) - (w / 2) * log (i * t / 2)`.
* `PaperLib.NumberTheory.RiemannZeta.horizMainErrBound`: explicit main-line contour-integral
  error bound `M(t, A, B, a1, a0)`.
* `PaperLib.NumberTheory.RiemannZeta.horizTailConst`: explicit tail-line contour-integral
  bound `C_tail(t, A, B)` on `Re w = A - 1`.

## Main results

* `PaperLib.NumberTheory.RiemannZeta.horizGammaRatio_eq_exp`: exponential identity relating
  `horizGammaRatio` and `horizGammaLogRem` on the slit plane.
* `PaperLib.NumberTheory.RiemannZeta.norm_ratKernel_strip_le`: uniform strip and exponential-tail
  bounds for `ExplicitPrimeAbundancy.ratKernel`.
* `PaperLib.NumberTheory.RiemannZeta.norm_Gammaℝ_horiz_ge`: uniform lower bound for `‖Gammaℝ z‖`
  along horizontal lines `z = x + i * t`.
* `PaperLib.NumberTheory.RiemannZeta.norm_horizGammaRatio_global_le` and
  `PaperLib.NumberTheory.RiemannZeta.exists_norm_horizGammaRatio_poly_le`: global exponential and
  vertical-strip polynomial growth bounds for `horizGammaRatio`.
* `PaperLib.NumberTheory.RiemannZeta.norm_horizGammaLogRem_le`: quadratic log-remainder bound
  for `|v| ≤ t / 5`.
* `PaperLib.NumberTheory.RiemannZeta.norm_horiz_main_err_le` and
  `PaperLib.NumberTheory.RiemannZeta.norm_horiz_tail_le`: explicit contour-integral bounds for
  the main-line remainder and `Re w = A - 1` tail-line integrals.
* `PaperLib.NumberTheory.RiemannZeta.norm_chi_sub_main_le` and
  `PaperLib.NumberTheory.RiemannZeta.norm_horiz_polar_le`: explicit Stirling prefactor
  approximation and polar-term bound.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford Univ. Press, 1986.
* A. F. Lavrik, *Approximate functional equations for Dirichlet functions*,
  Math. USSR-Izv. 2 (1968), 129-179.
* G. Harcos, *Uniform approximate functional equation for principal L-functions*,
  Internat. Math. Res. Notices (2002), 923-932.
* T. S. Trudgian, *An improved upper bound for the argument of the Riemann zeta-function on the
  critical line II*, J. Number Theory 134 (2014), 280-292 (online 2013).
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace PaperLib.NumberTheory.RiemannZeta

public section

/-! ### 1. Normalized Gamma ratio and log-Gamma remainder -/

/-- Normalized completed-Gamma ratio kernel
`H_t(z, w) = (Gammaℝ (z + w) / Gammaℝ z) * exp (-i * (π / 4) * w) * X(t) ^ (-w)`
with `X(t) = sqrt (t / (2 * π))`. -/
noncomputable def horizGammaRatio (t : ℝ) (z w : ℂ) : ℂ :=
  Gammaℝ (z + w) / Gammaℝ z * Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w) *
    ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) ^ (-w)

/-- Defining formula for `horizGammaRatio`. -/
theorem horizGammaRatio_eq (t : ℝ) (z w : ℂ) :
    horizGammaRatio t z w =
      Gammaℝ (z + w) / Gammaℝ z * Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w) *
        ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) ^ (-w) := by rw [horizGammaRatio]

/-- Normalized log-Gamma remainder
`R_t(z, w) = logGamma ((z + w) / 2) - logGamma (z / 2) - (w / 2) * log ((t / 2) * i)`. -/
noncomputable def horizGammaLogRem (t : ℝ) (z w : ℂ) : ℂ :=
  TauCeti.logGamma ((z + w) / 2) - TauCeti.logGamma (z / 2) -
    (w / 2) * Complex.log (((t / 2 : ℝ) : ℂ) * I)

/-- Defining formula for `horizGammaLogRem`. -/
theorem horizGammaLogRem_eq (t : ℝ) (z w : ℂ) :
    horizGammaLogRem t z w =
      TauCeti.logGamma ((z + w) / 2) - TauCeti.logGamma (z / 2) -
        (w / 2) * Complex.log (((t / 2 : ℝ) : ℂ) * I) := by rw [horizGammaLogRem]

/-- Normalization at `w = 0`: `horizGammaLogRem t z 0 = 0`. -/
@[simp]
theorem horizGammaLogRem_zero (t : ℝ) (z : ℂ) : horizGammaLogRem t z 0 = 0 := by
  simp [horizGammaLogRem]

private lemma log_ofReal_mul_I {r : ℝ} (hr : 0 < r) :
    Complex.log ((r : ℂ) * I) = (Real.log r : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
  apply Complex.ext
  · simp [Complex.log_re, abs_of_pos hr]
  · rw [Complex.log_im, Complex.arg_ofReal_mul hr I, Complex.arg_I]; simp

/-- Exponential identity `horizGammaRatio t z w = exp (horizGammaLogRem t z w)` for `0 < t`
when `(z + w) / 2` and `z / 2` lie in `Complex.slitPlane`. -/
theorem horizGammaRatio_eq_exp {t : ℝ} (ht : 0 < t) {z w : ℂ}
    (hzw : (z + w) / 2 ∈ Complex.slitPlane) (hz : z / 2 ∈ Complex.slitPlane) :
    horizGammaRatio t z w = Complex.exp (horizGammaLogRem t z w) := by
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpi_neg : Gammaℝ (z + w) / Gammaℝ z =
      Complex.exp (-(w / 2) * (Real.log π : ℂ)) *
        (Complex.Gamma ((z + w) / 2) / Complex.Gamma (z / 2)) := by
    rw [Gammaℝ_def, Gammaℝ_def]; have hcp : (π : ℂ) ^ (-(z + w) / 2) / (π : ℂ) ^ (-z / 2) =
        Complex.exp (-(w / 2) * (Real.log π : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hpi_ne, Complex.cpow_def_of_ne_zero hpi_ne,
        ← Complex.exp_sub, ← Complex.ofReal_log Real.pi_pos.le]; congr 1; ring
    have hpi0 : (π : ℂ) ^ (-z / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi_ne)
    have hΓ0 : Complex.Gamma (z / 2) ≠ 0 := by
      rw [← TauCeti.exp_logGamma hz]; exact Complex.exp_ne_zero _
    calc _ = ((π : ℂ) ^ (-(z + w) / 2) / (π : ℂ) ^ (-z / 2)) *
            (Complex.Gamma ((z + w) / 2) / Complex.Gamma (z / 2)) := by field_simp [hpi0, hΓ0]
      _ = _ := by rw [hcp]
  have hx_pos : 0 < Real.sqrt (t / (2 * π)) := Real.sqrt_pos.mpr (by positivity)
  have hx_pow : ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) ^ (-w) =
      Complex.exp (-w * (((1 / 2 : ℝ) * (Real.log (t / 2) - Real.log π) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_log hx_pos.le, Real.log_sqrt (by positivity),
      show t / (2 * π) = (t / 2) / π by ring, Real.log_div (by positivity) Real.pi_pos.ne']
    congr 1; push_cast; ring
  have hexp_lg : Complex.Gamma ((z + w) / 2) / Complex.Gamma (z / 2) =
      Complex.exp (TauCeti.logGamma ((z + w) / 2) - TauCeti.logGamma (z / 2)) := by
    rw [Complex.exp_sub, TauCeti.exp_logGamma hzw, TauCeti.exp_logGamma hz]
  rw [horizGammaRatio, hpi_neg, hexp_lg, hx_pow, horizGammaLogRem,
    log_ofReal_mul_I (half_pos ht), mul_assoc,
    mul_comm (Complex.exp (-(w / 2) * (Real.log π : ℂ))),
    mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-! ### 2. Rational Mellin kernel and horizontal Gammaℝ lower bound -/

/-- Uniform strip bound `‖ratKernel A (a + i * v)‖ ≤ 12 / 5` for `6 ≤ A`, `1 / 2 ≤ a ≤ A - 1 / 2`,
and exponential tail decay `‖ratKernel A (a + i * v)‖ ≤ 3 * (π / A) * exp (-(π / A) * |v|)` when
`A / π ≤ |v|`. -/
theorem norm_ratKernel_strip_le {A a v : ℝ} (hA : 6 ≤ A) (ha_lo : 1 / 2 ≤ a)
    (ha_hi : a ≤ A - 1 / 2) :
    ‖ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)‖ ≤ 12 / 5 ∧
      (A / π ≤ |v| →
        ‖ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)‖ ≤
          3 * (π / A) * Real.exp (-(π / A) * |v|)) := by
  set c : ℝ := π / A; have hc_pos : 0 < c := div_pos Real.pi_pos (by linarith)
  have harg : (((π / A : ℝ) : ℂ) * ((a : ℂ) + (v : ℂ) * I)) =
      ((c * a : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I := by simp only [c]; push_cast; ring
  have hnorm_eq : ‖ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)‖ =
      c / ‖Complex.sin (((c * a : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I)‖ := by
    rw [ExplicitPrimeAbundancy.ratKernel_eq, harg, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
  constructor
  · set u : ℝ := π / (2 * A); have hu_pos : 0 < u := div_pos Real.pi_pos (by linarith)
    have hu_le : u ≤ 1 / 3 := by
      simp only [u]; rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]
      nlinarith [Real.pi_lt_four]
    have hu_pi2 : u ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hsin_u : (5 / 12 : ℝ) * c ≤ Real.sin u := by
      have h1 := Real.sin_gt_sub_cube hu_pos; have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have h2 : u ^ 3 / 6 ≤ u / 6 := by nlinarith [hu_pos]
      have h3 : (5 / 6 : ℝ) * u = (5 / 12 : ℝ) * c := by simp only [u, c]; ring
      linarith
    have hca_lo : u ≤ c * a :=
      (show u = c * (1 / 2) by simp only [u, c]; ring) ▸ mul_le_mul_of_nonneg_left ha_lo hc_pos.le
    have hca_hi : c * a ≤ π - u :=
      (show π - u = c * (A - 1 / 2) by simp only [u, c]; field_simp [(by linarith : A ≠ 0)]) ▸
        mul_le_mul_of_nonneg_left ha_hi hc_pos.le
    have hsin_ca : Real.sin u ≤ |Real.sin (c * a)| := by
      rcases le_or_gt (c * a) (π / 2) with hca | hca
      · exact (Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hu_pi2⟩
          ⟨by linarith [Real.pi_pos], hca⟩ hca_lo).trans (le_abs_self _)
      · have hmon := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hu_pi2⟩
          (⟨by linarith, by linarith⟩ : π - c * a ∈ Icc (-(π / 2)) (π / 2)) (by linarith)
        rw [Real.sin_pi_sub] at hmon; exact hmon.trans (le_abs_self _)
    have hsin_norm := hsin_u.trans (hsin_ca.trans
      (ExplicitPrimeAbundancy.abs_sin_le_norm_sin_add_mul_I (c * a) (c * v)))
    rw [hnorm_eq, div_le_iff₀ (by linarith [hc_pos])]; linarith
  · intro hv
    have hcv1 : 1 ≤ c * |v| := (show c * (A / π) = 1 by
      simp only [c]; field_simp [(by linarith : A ≠ 0), Real.pi_pos.ne']) ▸
      mul_le_mul_of_nonneg_left hv hc_pos.le
    have hnorm_lo : Real.sinh (c * |v|) ≤
        ‖Complex.sin (((c * a : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I)‖ := by
      rw [← show |c * v| = c * |v| by rw [abs_mul, abs_of_pos hc_pos],
        ← ExplicitPrimeAbundancy.abs_sinh_eq_sinh_abs]
      exact ExplicitPrimeAbundancy.abs_sinh_le_norm_sin_add_mul_I _ _
    have hinv := (inv_anti₀ (Real.sinh_pos_iff.mpr (by linarith)) hnorm_lo).trans
      (ExplicitPrimeAbundancy.inv_sinh_le_three_exp_neg hcv1)
    rw [hnorm_eq, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hinv hc_pos.le).trans_eq
      (by rw [neg_mul]; simp only [c]; ring1)

private lemma sector_arg_le_two_pi_div_three {x t B : ℝ}
    (hx_lo : -B ≤ x) (htB : 4 * B ≤ t) (ht_pos : 0 < t) :
    let u : ℂ := ((x / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I
    |u.arg| ≤ π - π / 3 ∧ (t / 2) * u.arg ≤ (π / 4) * t + (π / 4) * max 0 (-x) := by
  intro u; have hu_re : u.re = x / 2 := by simp [u]
  have hu_im : u.im = t / 2 := by simp [u]
  have hu_im_pos : 0 < u.im := by rw [hu_im]; positivity
  have hu_ne : u ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp [hu_im_pos.ne'] at this
  have harg_pos : 0 < u.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hu_im_pos.le)
    (fun h ↦ hu_im_pos.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
  have harg_lt : u.arg < π := Complex.arg_lt_pi_iff.mpr (Or.inr hu_im_pos.ne')
  have hnorm_ge : t / 2 ≤ ‖u‖ := by
    have h := Complex.abs_im_le_norm u; rwa [hu_im, abs_of_pos (half_pos ht_pos)] at h
  have hcos_ge : Real.cos (2 * π / 3) ≤ Real.cos u.arg := by
    rw [Complex.cos_arg hu_ne, hu_re, show Real.cos (2 * π / 3) = -(1 / 2 : ℝ) by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]]
    rcases le_total 0 x with hx0 | hx0
    · linarith [div_nonneg (by linarith : 0 ≤ x / 2) (norm_nonneg u)]
    · rw [le_div_iff₀ (by positivity)]; nlinarith [hx_lo, htB, hnorm_ge]
  have harg_le : u.arg ≤ 2 * π / 3 := by
    by_contra hlt; push Not at hlt
    linarith [Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨harg_pos.le, harg_lt.le⟩ hlt]
  refine ⟨by rw [abs_of_pos harg_pos]; linarith, ?_⟩; rcases le_or_gt 0 x with hx0 | hx0
  · have harg_pi2 : u.arg ≤ π / 2 :=
      (le_abs_self _).trans (Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [hu_re]; linarith))
    rw [max_eq_left (by linarith), mul_zero, add_zero]; nlinarith [ht_pos]
  · rw [max_eq_right (by linarith)]
    have harg_gt : π / 2 < u.arg := by
      have hcos_neg : Real.cos u.arg < 0 := by
        rw [Complex.cos_arg hu_ne, hu_re]
        exact div_neg_of_neg_of_pos (by linarith) (norm_pos_iff.mpr hu_ne)
      by_contra hle; push Not at hle; linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩]
    set θ : ℝ := u.arg - π / 2; have hsin_θ : Real.sin θ ≤ (-x) / t := by
      rw [show Real.sin θ = -Real.cos u.arg by simp only [θ, Real.sin_sub_pi_div_two],
        Complex.cos_arg hu_ne, hu_re, show -(x / 2 / ‖u‖) = (-x) / (2 * ‖u‖) by ring]
      exact div_le_div_of_nonneg_left (by linarith) ht_pos (by linarith)
    have hθ_bd : θ ≤ (π / 2) * ((-x) / t) := by
      have h2 := (Real.mul_le_sin (by simp only [θ]; linarith)
        (by simp only [θ]; linarith)).trans hsin_θ
      calc θ = (π / 2) * ((2 / π) * θ) := by field_simp [Real.pi_pos.ne']
        _ ≤ (π / 2) * ((-x) / t) := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc (t / 2) * u.arg ≤ (t / 2) * (π / 2 + (π / 2) * ((-x) / t)) :=
          mul_le_mul_of_nonneg_left (by simp only [θ] at hθ_bd; linarith) (by positivity)
      _ = (π / 4) * t + (π / 4) * (-x) := by field_simp [ht_pos.ne']; ring

private lemma stirling_pi_div_three_err {r : ℝ} (hr : 0 < r) :
    (1 : ℝ) / (12 * Real.sin ((π / 3) / 2) ^ 2 * r) ≤ 16 / r := by
  rw [show (π / 3) / 2 = π / 6 by ring, Real.sin_pi_div_six,
    div_le_div_iff₀ (by positivity) hr]
  linarith

private lemma stirling_pi_div_two_err {r : ℝ} (hr : 0 < r) :
    (1 : ℝ) / (12 * Real.sin ((π / 2) / 2) ^ 2 * r) ≤ 2 / r := by
  rw [show (π / 2) / 2 = π / 4 by ring, Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two,
    div_le_div_iff₀ (by positivity) hr]
  linarith

/-- Uniform lower bound on `‖Gammaℝ (x + i * t)‖` along horizontal lines `t ≥ max (4 * B) 32`
for `B ≥ 1` and `-B ≤ x ≤ B`. -/
theorem norm_Gammaℝ_horiz_ge {B x t : ℝ} (hB : 1 ≤ B) (hx_lo : -B ≤ x) (hx_hi : x ≤ B)
    (htB : 4 * B ≤ t) (ht32 : 32 ≤ t) :
    π ^ (-B / 2) * Real.exp (-(2 * B + 1)) * t ^ (-(B + 1) / 2) * Real.exp (-(π / 4) * t) ≤
      ‖Gammaℝ ((x : ℂ) + (t : ℂ) * I)‖ := by
  have ht_pos : 0 < t := by linarith
  set z : ℂ := (x : ℂ) + (t : ℂ) * I; set u : ℂ := z / 2
  have hu_eq : u = ((x / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [u, z]
  have hu_re : u.re = x / 2 := by rw [hu_eq]; simp
  have hu_im : u.im = t / 2 := by rw [hu_eq]; simp
  have hu_ne : u ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp [hu_im, ht_pos.ne'] at this
  have ⟨harg, harg_mul⟩ := sector_arg_le_two_pi_div_three hx_lo htB ht_pos
  rw [← hu_eq] at harg harg_mul
  have hst := (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (s := u) (δ := π / 3)
    (by positivity) harg hu_ne).le.trans (stirling_pi_div_three_err (norm_pos_iff.mpr hu_ne))
  have hu_lo : t / 2 ≤ ‖u‖ := by
    have h := Complex.abs_im_le_norm u; rwa [hu_im, abs_of_pos (half_pos ht_pos)] at h
  have hu_hi : ‖u‖ ≤ t := by
    have h := norm_add_le ((x / 2 : ℝ) : ℂ) (((t / 2 : ℝ) : ℂ) * I)
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos ht_pos)] at h
    have : |x / 2| ≤ B / 2 := abs_le.mpr ⟨by linarith, by linarith⟩; rw [hu_eq]; linarith
  have hterm1 : -(B + 1) / 2 * Real.log t ≤ (u.re - 1 / 2) * Real.log ‖u‖ := by
    have hlog_u_le : Real.log ‖u‖ ≤ Real.log t := Real.log_le_log (by linarith) hu_hi
    calc -(B + 1) / 2 * Real.log t = -((B + 1) / 2) * Real.log t := by ring
      _ ≤ -((B + 1) / 2) * Real.log ‖u‖ := by nlinarith [hlog_u_le, hB]
      _ ≤ (u.re - 1 / 2) * Real.log ‖u‖ :=
          mul_le_mul_of_nonneg_right (by rw [hu_re]; linarith) (Real.log_nonneg (by linarith))
  have herr : 16 / ‖u‖ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hlog2pi : 0 ≤ Real.log (2 * π) / 2 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) (by norm_num)
  have hpi4_B : (π / 4) * max 0 (-x) ≤ B :=
    (mul_le_mul (by linarith [Real.pi_lt_four]) (max_le (by linarith) (by linarith))
      (le_max_left _ _) zero_le_one).trans_eq (one_mul B)
  have hst_lo := (abs_sub_le_iff.mp hst).2
  have hlog_Γ_ge : -(2 * B + 1) + -(B + 1) / 2 * Real.log t - (π / 4) * t ≤
      Real.log ‖Complex.Gamma u‖ := by
    rw [hu_im] at hst_lo; have hre_le : u.re ≤ B / 2 := by rw [hu_re]; linarith
    nlinarith only [hst_lo, hterm1, harg_mul, hpi4_B, herr, hlog2pi, hre_le, hB]
  have hΓ_pos : 0 < ‖Complex.Gamma u‖ := by
    rw [← TauCeti.exp_logGamma (Or.inr (by rw [hu_im]; positivity) : u ∈ Complex.slitPlane)]
    exact norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hΓ_ge : Real.exp (-(2 * B + 1)) * t ^ (-(B + 1) / 2) * Real.exp (-(π / 4) * t) ≤
      ‖Complex.Gamma u‖ := by
    calc _ = Real.exp (-(2 * B + 1) + -(B + 1) / 2 * Real.log t + (-(π / 4) * t)) := by
          rw [Real.rpow_def_of_pos ht_pos, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Real.log ‖Complex.Gamma u‖) := Real.exp_le_exp.mpr (by linarith)
      _ = ‖Complex.Gamma u‖ := Real.exp_log hΓ_pos
  have hpi_ge : π ^ (-B / 2) ≤ ‖(π : ℂ) ^ (-z / 2)‖ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, show (-z / 2).re = -x / 2 by simp [z]]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
  rw [Gammaℝ_def, norm_mul, show π ^ (-B / 2) * Real.exp (-(2 * B + 1)) * t ^ (-(B + 1) / 2) *
      Real.exp (-(π / 4) * t) = π ^ (-B / 2) * (Real.exp (-(2 * B + 1)) * t ^ (-(B + 1) / 2) *
      Real.exp (-(π / 4) * t)) by ring]
  exact mul_le_mul hpi_ge hΓ_ge (by positivity) (norm_nonneg _)

/-! ### 3. Global exponential, polynomial, and quadratic remainder bounds -/

private lemma log_norm_sub_log_le {t r : ℝ} {u : ℂ} (ht : 0 < t) (hu_lo : 0 < ‖u‖)
    (hu_hi : ‖u‖ ≤ t / 2 + r / 2) : Real.log ‖u‖ - Real.log (t / 2) ≤ r / t := by
  rw [← Real.log_div hu_lo.ne' (half_pos ht).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hu_lo (half_pos ht))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (half_pos ht)]; field_simp [ht.ne']; linarith

/-- Global exponential bound and mid-range (`|v| ≤ t / 2`) refinement for `horizGammaRatio`. -/
theorem norm_horizGammaRatio_global_le {t A B x a v : ℝ}
    (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A) (ht : 8 * A ^ 2 ≤ t)
    (hx_lo : 1 - B ≤ x) (hx_hi : x ≤ B) (_ha_nn : 0 ≤ a)
    (hxa_lo : 1 ≤ x + a) (hxa_hi : x + a ≤ A + B - 1) :
    ‖horizGammaRatio t ((x : ℂ) + (t : ℂ) * I) ((a : ℂ) + (v : ℂ) * I)‖ ≤
      Real.exp (B / 2 + 5) * Real.exp ((π / (4 * A)) * |v|) ∧
      (|v| ≤ t / 2 →
        ‖horizGammaRatio t ((x : ℂ) + (t : ℂ) * I) ((a : ℂ) + (v : ℂ) * I)‖ ≤
          Real.exp (B / 2 + 1) * Real.exp ((π / (4 * A)) * |v|)) := by
  have ht_pos : 0 < t := by nlinarith only [hA, ht]
  have htB : 4 * B ≤ t := by nlinarith only [hA, hBA, ht]
  set z : ℂ := (x : ℂ) + (t : ℂ) * I; set w : ℂ := (a : ℂ) + (v : ℂ) * I
  set u₁ : ℂ := (z + w) / 2; set u₂ : ℂ := z / 2
  have hu₁_eq : u₁ = (((x + a) / 2 : ℝ) : ℂ) + (((t + v) / 2 : ℝ) : ℂ) * I := by
    simp only [u₁, z, w]; push_cast; ring
  have hu₂_eq : u₂ = ((x / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
    simp only [u₂, z]; push_cast; ring
  have hu₁_re : u₁.re = (x + a) / 2 := by rw [hu₁_eq]; simp
  have hu₁_im : u₁.im = (t + v) / 2 := by rw [hu₁_eq]; simp
  have hu₂_re : u₂.re = x / 2 := by rw [hu₂_eq]; simp
  have hu₂_im : u₂.im = t / 2 := by rw [hu₂_eq]; simp
  have hu₁_mem : u₁ ∈ Complex.slitPlane := Or.inl (by rw [hu₁_re]; linarith)
  have hu₂_mem : u₂ ∈ Complex.slitPlane := Or.inr (by rw [hu₂_im]; positivity)
  have hnorm_exp : ‖horizGammaRatio t z w‖ =
      Real.exp (Real.log ‖Complex.Gamma u₁‖ - Real.log ‖Complex.Gamma u₂‖ -
        (a / 2) * Real.log (t / 2) + (π / 4) * v) := by
    rw [horizGammaRatio_eq_exp ht_pos hu₁_mem hu₂_mem, Complex.norm_exp]; congr 1
    rw [horizGammaLogRem, sub_re, sub_re, TauCeti.logGamma_re hu₁_mem,
      TauCeti.logGamma_re hu₂_mem, log_ofReal_mul_I (half_pos ht_pos)]; simp [w]; ring
  have hst₁ := (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (s := u₁) (δ := π / 2) (by positivity)
    (by linarith [(Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [hu₁_re]; linarith) :
      |u₁.arg| ≤ π / 2)]) (Complex.slitPlane_ne_zero hu₁_mem)).le.trans
    (stirling_pi_div_two_err (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hu₁_mem)))
  have ⟨harg₂, harg₂_mul⟩ := sector_arg_le_two_pi_div_three (by linarith : -B ≤ x) htB ht_pos
  rw [← hu₂_eq] at harg₂ harg₂_mul
  have hst₂ := (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (s := u₂) (δ := π / 3) (by positivity)
    harg₂ (Complex.slitPlane_ne_zero hu₂_mem)).le.trans
    (stirling_pi_div_three_err (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hu₂_mem)))
  have h_ang1 : -u₁.im * u₁.arg - u₁.re ≤ -(π / 4) * |t + v| := by
    have h1 := ExplicitPrimeAbundancy.neg_im_mul_arg_sub_re_le (by rw [hu₁_re]; linarith)
    rw [hu₁_im] at h1 ⊢; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at h1; linarith only [h1]
  have h_abs : -(π / 4) * |t + v| + (π / 4) * t + (π / 4) * v ≤ 0 := by
    nlinarith only [le_abs_self (t + v), Real.pi_pos]
  have h_x_part : u₂.re + (π / 4) * max 0 (-x) ≤ B / 2 := by
    rw [hu₂_re]; rcases le_or_gt 0 x with hx0 | hx0
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; nlinarith only [Real.pi_lt_four, hx_lo, hx0]
  have hu₁_norm_lo : 1 / 2 ≤ ‖u₁‖ := by
    have h := Complex.abs_re_le_norm u₁; rw [hu₁_re, abs_of_pos (by linarith)] at h; linarith
  have hlog_u₁ : Real.log ‖u₁‖ - Real.log (t / 2) ≤ (A + B - 1 + |v|) / t := by
    have h1 := norm_add_le (((x + a) / 2 : ℝ) : ℂ) ((((t + v) / 2 : ℝ) : ℂ) * I)
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (x + a) / 2)] at h1
    have h2 : |(t + v) / 2| ≤ (t + |v|) / 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      exact div_le_div_of_nonneg_right ((abs_add_le t v).trans (by rw [abs_of_pos ht_pos]))
        two_pos.le
    rw [← hu₁_eq] at h1; exact log_norm_sub_log_le ht_pos (by linarith) (by linarith)
  have hu₂_norm_lo : t / 2 ≤ ‖u₂‖ := by
    have h := Complex.abs_im_le_norm u₂; rwa [hu₂_im, abs_of_pos (half_pos ht_pos)] at h
  have hlog_u₂_nn : 0 ≤ Real.log ‖u₂‖ - Real.log (t / 2) :=
    sub_nonneg.mpr (Real.log_le_log (half_pos ht_pos) hu₂_norm_lo)
  have hlog_u₂_le : Real.log ‖u₂‖ - Real.log (t / 2) ≤ B / t := by
    have h1 := norm_add_le ((x / 2 : ℝ) : ℂ) (((t / 2 : ℝ) : ℂ) * I)
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos ht_pos)] at h1
    have habs_x : |x / 2| ≤ B / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← hu₂_eq] at h1; exact log_norm_sub_log_le ht_pos (by linarith) (by linarith)
  have hterm₁ : (u₁.re - 1 / 2) * (Real.log ‖u₁‖ - Real.log (t / 2)) ≤
      ((A + B - 2) / 2) * ((A + B - 1 + |v|) / t) :=
    (mul_le_mul_of_nonneg_left hlog_u₁ (by rw [hu₁_re]; linarith)).trans
      (mul_le_mul_of_nonneg_right (by rw [hu₁_re]; linarith)
        (div_nonneg (add_nonneg (by linarith) (abs_nonneg v)) ht_pos.le))
  have hterm₂ : -(u₂.re - 1 / 2) * (Real.log ‖u₂‖ - Real.log (t / 2)) ≤ B ^ 2 / (2 * t) := by
    rcases le_or_gt 1 x with hx1 | hx1
    · exact (mul_nonpos_of_nonpos_of_nonneg (by rw [hu₂_re]; linarith) hlog_u₂_nn).trans
        (by positivity)
    · calc _ ≤ (B / 2) * (B / t) :=
            mul_le_mul (by rw [hu₂_re]; linarith) hlog_u₂_le hlog_u₂_nn (by positivity)
        _ = B ^ 2 / (2 * t) := by ring
  have hlog_comb : (u₁.re - 1 / 2) * Real.log ‖u₁‖ - (u₂.re - 1 / 2) * Real.log ‖u₂‖ -
      (a / 2) * Real.log (t / 2) ≤
      ((A + B - 2) / 2) * ((A + B - 1) / t) + ((A + B - 2) / 2) * (|v| / t) + B ^ 2 / (2 * t) := by
    have hsplit : (u₁.re - 1 / 2) * Real.log ‖u₁‖ - (u₂.re - 1 / 2) * Real.log ‖u₂‖ -
        (a / 2) * Real.log (t / 2) = (u₁.re - 1 / 2) * (Real.log ‖u₁‖ - Real.log (t / 2)) +
          -(u₂.re - 1 / 2) * (Real.log ‖u₂‖ - Real.log (t / 2)) := by rw [hu₁_re, hu₂_re]; ring
    linarith only [hsplit, hterm₁, hterm₂, show ((A + B - 2) / 2) * ((A + B - 1 + |v|) / t) =
      ((A + B - 2) / 2) * ((A + B - 1) / t) + ((A + B - 2) / 2) * (|v| / t) by ring]
  have hv_coef : ((A + B - 2) / 2) * (|v| / t) ≤ (π / (4 * A)) * |v| := by
    have h1 : (A + B - 2) / (2 * t) ≤ π / (4 * A) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (A + B - 2) * (4 * A) ≤ (2 * A) * (4 * A) :=
            mul_le_mul_of_nonneg_right (by linarith only [hBA]) (by positivity)
        _ ≤ t := by linarith only [ht]
        _ ≤ π * (2 * t) := by nlinarith only [Real.two_le_pi, ht_pos]
    exact (show ((A + B - 2) / 2) * (|v| / t) = ((A + B - 2) / (2 * t)) * |v| by ring) ▸
      mul_le_mul_of_nonneg_right h1 (abs_nonneg v)
  have hrem_div : ((A + B - 2) / 2) * ((A + B - 1) / t) + B ^ 2 / (2 * t) + 40 / t ≤ 1 := by
    have h1 : (A + B - 2) * (A + B - 1) ≤ (2 * A - 4) * (2 * A - 3) := by
      nlinarith only [hBA, hB, hA]
    have h2 : B ^ 2 ≤ A ^ 2 := by nlinarith only [hB, hBA]
    have h3 : (2 * A - 4) * (2 * A - 3) + A ^ 2 + 80 ≤ 16 * A ^ 2 := by nlinarith only [hA]
    rw [show ((A + B - 2) / 2) * ((A + B - 1) / t) + B ^ 2 / (2 * t) + 40 / t =
        ((A + B - 2) * (A + B - 1) + B ^ 2 + 80) / (2 * t) by ring, div_le_one (by positivity)]
    linarith only [h1, h2, h3, ht]
  have herr₂ : 16 / ‖u₂‖ ≤ 32 / t := by
    rw [div_le_div_iff₀ (by linarith) ht_pos]; linarith only [hu₂_norm_lo]
  have hst₁_hi := (abs_sub_le_iff.mp hst₁).1
  have hst₂_lo := (abs_sub_le_iff.mp hst₂).2; rw [hu₂_im] at hst₂_lo
  have hmain_log : Real.log ‖Complex.Gamma u₁‖ - Real.log ‖Complex.Gamma u₂‖ -
      (a / 2) * Real.log (t / 2) + (π / 4) * v ≤ B / 2 + 2 / ‖u₁‖ + 32 / t +
        ((A + B - 2) / 2) * ((A + B - 1) / t) + B ^ 2 / (2 * t) + (π / (4 * A)) * |v| := by
    have h1 : Real.log ‖Complex.Gamma u₁‖ - Real.log ‖Complex.Gamma u₂‖ -
        (a / 2) * Real.log (t / 2) + (π / 4) * v ≤
        (u₁.re - 1 / 2) * Real.log ‖u₁‖ - (u₂.re - 1 / 2) * Real.log ‖u₂‖ -
          (a / 2) * Real.log (t / 2) + (-u₁.im * u₁.arg - u₁.re + (π / 4) * t + (π / 4) * v) +
        (u₂.re + (π / 4) * max 0 (-x)) + 2 / ‖u₁‖ + 16 / ‖u₂‖ := by
      linarith only [hst₁_hi, hst₂_lo, harg₂_mul]
    linarith only [h1, h_ang1, h_abs, hlog_comb, hv_coef, h_x_part, herr₂]
  constructor
  · have herr₁ : 2 / ‖u₁‖ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith only [hu₁_norm_lo]
    have h32 : 32 / t ≤ 40 / t := div_le_div_of_nonneg_right (by norm_num) ht_pos.le
    rw [hnorm_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hmain_log, herr₁, h32, hrem_div])
  · intro hv
    have hu₁_norm_mid : t / 4 ≤ ‖u₁‖ := by
      have h := Complex.abs_im_le_norm u₁; have htv : t / 2 ≤ |t + v| := by
        rw [abs_of_nonneg (by linarith [(abs_le.mp hv).1])]; linarith [(abs_le.mp hv).1]
      rw [hu₁_im, abs_div, show |(2 : ℝ)| = 2 by norm_num] at h; linarith
    have herr₁ : 2 / ‖u₁‖ ≤ 8 / t := by
      rw [div_le_div_iff₀ (by linarith) ht_pos]; linarith only [hu₁_norm_mid]
    rw [hnorm_exp, ← Real.exp_add]; have h40 : 8 / t + 32 / t = 40 / t := by ring
    exact Real.exp_le_exp.mpr (by linarith only [hmain_log, herr₁, h40, hrem_div])

/-- Uniform polynomial growth bound on vertical strips `a₀ ≤ u ≤ b₀` for `horizGammaRatio`. -/
theorem exists_norm_horizGammaRatio_poly_le {t A B x a₀ b₀ : ℝ}
    (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A) (ht : 8 * A ^ 2 ≤ t)
    (hx_lo : 1 - B ≤ x) (hx_hi : x ≤ B) (ha₀ : 0 ≤ a₀) (_hab : a₀ ≤ b₀)
    (hxa_lo : 1 ≤ x + a₀) (hxa_hi : x + b₀ ≤ A + B - 1) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
      ∀ u v : ℝ, a₀ ≤ u → u ≤ b₀ →
        ‖horizGammaRatio t ((x : ℂ) + (t : ℂ) * I) ((u : ℂ) + (v : ℂ) * I)‖ ≤
          C * (|v| + (t + 2)) ^ m := by
  have ht_pos : 0 < t := by nlinarith [hA]
  set B' : ℝ := A + B; have hB' : 1 ≤ B' := by simp only [B']; linarith
  set m : ℕ := Nat.ceil B'; set z : ℂ := (x : ℂ) + (t : ℂ) * I
  have hΓ_lo := norm_Gammaℝ_horiz_ge (t := t) hB (by linarith : -B ≤ x) hx_hi
    (by nlinarith [hA, hBA]) (by nlinarith [hA])
  set LΓ : ℝ :=
    π ^ (-B / 2) * Real.exp (-(2 * B + 1)) * t ^ (-(B + 1) / 2) * Real.exp (-(π / 4) * t)
  have hLΓ_pos : 0 < LΓ := by positivity
  set X : ℝ := Real.sqrt (t / (2 * π)); have hX_pos : 0 < X := Real.sqrt_pos.mpr (by positivity)
  set C₁ : ℝ := Real.exp (B / 2 + 5) * Real.exp ((π / (4 * A)) * (t + 2))
  set C₂ : ℝ := Real.exp (B' ^ 2 + 2 * B' + 5) * LΓ⁻¹ * max (X ^ (-a₀)) (X ^ (-b₀))
  refine ⟨max C₁ C₂, m, le_trans (by positivity) (le_max_left C₁ C₂), fun u v hu_lo hu_hi ↦ ?_⟩
  have hpow_ge1 : (1 : ℝ) ≤ (|v| + (t + 2)) ^ m := one_le_pow₀ (by linarith [abs_nonneg v])
  rcases le_or_gt |t + v| 2 with htv | htv
  · have hv_le : |v| ≤ t + 2 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp htv).1], by linarith [(abs_le.mp htv).2]⟩
    have hg := (norm_horizGammaRatio_global_le hB hA hBA ht hx_lo hx_hi
      (by linarith : 0 ≤ u) (by linarith : 1 ≤ x + u)
      (by linarith : x + u ≤ A + B - 1) (v := v)).1
    have hexp_le := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hv_le (by positivity : 0 ≤ π / (4 * A)))
    exact (hg.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans
      ((le_max_left C₁ C₂).trans (le_mul_of_one_le_right (by positivity) hpow_ge1))
  · set w : ℂ := (u : ℂ) + (v : ℂ) * I; set zw : ℂ := z + w
    have hzw_re : zw.re = x + u := by simp [zw, z, w]
    have hzw_im : zw.im = t + v := by simp [zw, z, w]
    have hstrip := ExplicitPrimeAbundancy.norm_Gammaℝ_strip_le (u := zw) (B := B') hB'
      (by rw [hzw_re]; linarith) (by rw [hzw_re]; simp only [B']; linarith)
      (by rw [hzw_im]; linarith)
    have hX_le : X ^ (-u) ≤ max (X ^ (-a₀)) (X ^ (-b₀)) := by
      rcases le_total 1 X with hX1 | hX1
      · exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _); rw [Real.rpow_neg hX_pos.le, Real.rpow_neg hX_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hX_pos _)
          (Real.rpow_le_rpow_of_exponent_ge hX_pos hX1 (by linarith))
    have hpow_le : (|zw.im| + 2) ^ B' ≤ (|v| + (t + 2)) ^ m :=
      (Real.rpow_le_rpow (by positivity)
        (by rw [hzw_im]; linarith [abs_add_le t v, abs_of_pos ht_pos]) (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v]) (Nat.le_ceil _)).trans_eq
          (Real.rpow_natCast _ _))
    have hexp_comb : Real.exp (-(π / 4) * |zw.im|) * Real.exp ((π / 4) * v) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff, hzw_im]; nlinarith [le_abs_self (t + v), Real.pi_pos]
    rw [show ‖horizGammaRatio t z w‖ =
        ‖Gammaℝ zw‖ * ‖Gammaℝ z‖⁻¹ * Real.exp ((π / 4) * v) * X ^ (-u) by
      rw [horizGammaRatio, norm_mul, norm_mul, norm_div, div_eq_mul_inv, Complex.norm_exp,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, show (-w).re = -u by simp [w],
        show z + w = zw from rfl]; congr 1; simp [w]]
    have hinv_Γ : ‖Gammaℝ z‖⁻¹ ≤ LΓ⁻¹ := inv_anti₀ hLΓ_pos hΓ_lo
    have h1 : ‖Gammaℝ zw‖ ≤ Real.exp (B' ^ 2 + 2 * B' + 5) * (|v| + (t + 2)) ^ m *
        Real.exp (-(π / 4) * |zw.im|) :=
      hstrip.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity))
    calc _ ≤ (Real.exp (B' ^ 2 + 2 * B' + 5) * (|v| + (t + 2)) ^ m *
            Real.exp (-(π / 4) * |zw.im|)) * LΓ⁻¹ * Real.exp ((π / 4) * v) *
            max (X ^ (-a₀)) (X ^ (-b₀)) := by gcongr
      _ = C₂ * (Real.exp (-(π / 4) * |zw.im|) * Real.exp ((π / 4) * v)) * (|v| + (t + 2)) ^ m := by
          simp only [C₂]; ring
      _ ≤ max C₁ C₂ * (|v| + (t + 2)) ^ m := by
          have h2 : C₂ * (Real.exp (-(π / 4) * |zw.im|) * Real.exp ((π / 4) * v)) ≤ max C₁ C₂ :=
            (mul_le_of_le_one_right (by positivity) hexp_comb).trans (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)

private noncomputable def stirlingMain (u : ℂ) : ℂ :=
  (u - 1 / 2) * Complex.log u - u + ((Real.log (2 * π) / 2 : ℝ) : ℂ)

private lemma norm_stirling_half_plane_le {u : ℂ} (hre : 0 ≤ u.re) (hne : u ≠ 0) :
    ‖TauCeti.logGamma u - stirlingMain u‖ ≤ 2 / ‖u‖ := by
  have h1 := (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hre hne).le
  rw [TauCeti.stirlingRemainder_def] at h1
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (norm_pos_iff.mpr hne)]
  linarith [norm_pos_iff.mpr hne]

private lemma norm_stirling_sector_le {u : ℂ} (harg : |u.arg| ≤ π - π / 3) (hne : u ≠ 0) :
    ‖TauCeti.logGamma u - stirlingMain u‖ ≤ 16 / ‖u‖ := by
  have h1 := (TauCeti.norm_stirlingRemainder_lt_of_abs_arg_le (δ := π / 3)
    (by positivity) harg hne).le.trans (stirling_pi_div_three_err (norm_pos_iff.mpr hne))
  rwa [TauCeti.stirlingRemainder_def] at h1

private lemma norm_stirlingMain_shift_diff_le {t : ℝ} (ht : 0 < t) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ (1 / 4 : ℝ) * (t / 2)) :
    let u₀ : ℂ := ((t / 2 : ℝ) : ℂ) * I
    ‖stirlingMain (u₀ + ζ) - stirlingMain u₀ - ζ * Complex.log u₀‖ ≤
      ((11 / 6 : ℝ) * ‖ζ‖ ^ 2 + (7 / 12 : ℝ) * ‖ζ‖) / (t / 2) := by
  intro u₀; have hu₀_norm : ‖u₀‖ = t / 2 := by simp [u₀, abs_of_pos ht]
  have hu₀_ne : u₀ ≠ 0 := by rw [← norm_pos_iff, hu₀_norm]; exact half_pos ht
  set r : ℂ := ζ / u₀; have hr_norm : ‖r‖ = ‖ζ‖ / (t / 2) := by rw [norm_div, hu₀_norm]
  have hr_le : ‖r‖ ≤ 1 / 4 := by rw [hr_norm, div_le_iff₀ (half_pos ht)]; linarith
  have h1r_re : 0 < (1 + r).re := by
    have := Complex.abs_re_le_norm r; have := neg_le_abs r.re
    simp only [Complex.add_re, Complex.one_re]; linarith
  have h1r_ne : 1 + r ≠ 0 := fun h ↦ by
    have h0 := congrArg Complex.re h; rw [Complex.zero_re] at h0; linarith
  have hlog_add : Complex.log (u₀ + ζ) = Complex.log u₀ + Complex.log (1 + r) := by
    have harg_u₀ : u₀.arg = π / 2 := by
      simp only [u₀, Complex.arg_ofReal_mul (half_pos ht), Complex.arg_I]
    have harg_1r := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1r_re)
    have hmem : u₀.arg + (1 + r).arg ∈ Ioc (-π) π := by
      rw [harg_u₀]; exact ⟨by linarith [(abs_lt.mp harg_1r).1, Real.pi_pos],
        by linarith [(abs_lt.mp harg_1r).2]⟩
    rw [show u₀ + ζ = u₀ * (1 + r) by simp only [r]; field_simp [hu₀_ne],
      Complex.log_mul hu₀_ne h1r_ne hmem]
  have hid : stirlingMain (u₀ + ζ) - stirlingMain u₀ - ζ * Complex.log u₀ =
      u₀ * (Complex.log (1 + r) - r) + (ζ - 1 / 2) * Complex.log (1 + r) := by
    have hζr : ζ = u₀ * r := by simp only [r]; field_simp [hu₀_ne]
    simp only [stirlingMain, hlog_add]
    calc _ = u₀ * Complex.log (1 + r) - ζ + (ζ - 1 / 2) * Complex.log (1 + r) := by ring
      _ = u₀ * (Complex.log (1 + r) - r) + (ζ - 1 / 2) * Complex.log (1 + r) := by rw [hζr]; ring
  have hlog_sub : ‖Complex.log (1 + r) - r‖ ≤ (2 / 3 : ℝ) * ‖r‖ ^ 2 :=
    (ExplicitPrimeAbundancy.norm_log_one_add_sub_le (u := r) (by linarith)).trans
      ((div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num : (0 : ℝ) < 3 / 2)
        (by linarith)).trans_eq (by ring))
  have hlog_bd : ‖Complex.log (1 + r)‖ ≤ (7 / 6 : ℝ) * ‖r‖ := by
    have htri : ‖Complex.log (1 + r)‖ ≤ ‖r‖ + ‖Complex.log (1 + r) - r‖ := by
      have h := norm_add_le r (Complex.log (1 + r) - r); simpa using h
    have hr2 : ‖r‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖r‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)
    linarith
  have hζ_half : ‖ζ - 1 / 2‖ ≤ ‖ζ‖ + 1 / 2 := by
    have h := norm_sub_le ζ (1 / 2 : ℂ); simpa [one_div] using h
  rw [hid]
  have htri := norm_add_le (u₀ * (Complex.log (1 + r) - r)) ((ζ - 1 / 2) * Complex.log (1 + r))
  rw [norm_mul (a := u₀), norm_mul (a := ζ - 1 / 2), hu₀_norm] at htri
  have hterm1 : (t / 2) * ‖Complex.log (1 + r) - r‖ ≤ (2 / 3 : ℝ) * ‖ζ‖ ^ 2 / (t / 2) :=
    (mul_le_mul_of_nonneg_left hlog_sub (half_pos ht).le).trans_eq
      (by rw [hr_norm, div_pow]; field_simp [(half_pos ht).ne'])
  have hterm2 : ‖ζ - 1 / 2‖ * ‖Complex.log (1 + r)‖ ≤
      ((7 / 6 : ℝ) * ‖ζ‖ ^ 2 + (7 / 12 : ℝ) * ‖ζ‖) / (t / 2) :=
    (mul_le_mul hζ_half hlog_bd (norm_nonneg _) (by positivity)).trans_eq
      (by rw [hr_norm]; field_simp [(half_pos ht).ne']; ring)
  have hsum : (2 / 3 : ℝ) * ‖ζ‖ ^ 2 / (t / 2) +
      ((7 / 6 : ℝ) * ‖ζ‖ ^ 2 + (7 / 12 : ℝ) * ‖ζ‖) / (t / 2) =
      ((11 / 6 : ℝ) * ‖ζ‖ ^ 2 + (7 / 12 : ℝ) * ‖ζ‖) / (t / 2) := by ring
  linarith only [htri, hterm1, hterm2, hsum]

/-- Quadratic remainder bound for `horizGammaLogRem` on `|v| ≤ t / 5`. -/
theorem norm_horizGammaLogRem_le {t A B x a v C0 : ℝ}
    (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A) (ht : 8 * A ^ 2 ≤ t)
    (hx_lo : 1 - B ≤ x) (hx_hi : x ≤ B) (hxa_lo : 1 ≤ x + a)
    (hxa_hi : x + a ≤ A + B - 1) (hv : |v| ≤ t / 5)
    (hC0 : (0 ≤ x ∧ C0 = 2) ∨ C0 = 16) :
    ‖horizGammaLogRem t ((x : ℂ) + (t : ℂ) * I) ((a : ℂ) + (v : ℂ) * I)‖ ≤
      ((11 / 6 : ℝ) * ((x + a) / 2 + |v| / 2) ^ 2 +
        (7 / 12 : ℝ) * ((x + a) / 2 + |v| / 2) +
        (11 / 6 : ℝ) * (B / 2) ^ 2 + (7 / 12 : ℝ) * (B / 2) + 5 / 2 + C0) / (t / 2) := by
  have ht_pos : 0 < t := by nlinarith [hA]
  have htB : 4 * B ≤ t := by nlinarith [hA, hBA]
  set z : ℂ := (x : ℂ) + (t : ℂ) * I; set w : ℂ := (a : ℂ) + (v : ℂ) * I
  set u₀ : ℂ := ((t / 2 : ℝ) : ℂ) * I; set u₁ : ℂ := (z + w) / 2; set u₂ : ℂ := z / 2
  set p : ℂ := u₁ - u₀; set q : ℂ := u₂ - u₀
  have hp_eq : p = (((x + a) / 2 : ℝ) : ℂ) + ((v / 2 : ℝ) : ℂ) * I := by
    simp only [p, u₁, u₀, z, w]; push_cast; ring
  have hq_eq : q = ((x / 2 : ℝ) : ℂ) := by simp only [q, u₂, u₀, z]; push_cast; ring
  have hp_norm : ‖p‖ ≤ (x + a) / 2 + |v| / 2 := by
    rw [hp_eq]; have h1 := norm_add_le (((x + a) / 2 : ℝ) : ℂ) (((v / 2 : ℝ) : ℂ) * I)
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (x + a) / 2), abs_div,
      show |(2 : ℝ)| = 2 by norm_num] at h1; exact h1
  have hq_norm : ‖q‖ ≤ B / 2 := by
    rw [hq_eq, Complex.norm_real, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) two_pos.le
  have hp_le_t8 : ‖p‖ ≤ (1 / 4 : ℝ) * (t / 2) := by
    have h1 : x + a ≤ 2 * A := by linarith
    have h2 : 40 * A ≤ t := by nlinarith [hA, ht]
    linarith [hp_norm, hv, h1, h2]
  have hid : horizGammaLogRem t z w = (TauCeti.logGamma u₁ - stirlingMain u₁) -
      (TauCeti.logGamma u₂ - stirlingMain u₂) +
      (stirlingMain (u₀ + p) - stirlingMain u₀ - p * Complex.log u₀) -
      (stirlingMain (u₀ + q) - stirlingMain u₀ - q * Complex.log u₀) := by
    have hpq : w / 2 = p - q := by simp [p, q, u₁, u₂]; ring
    rw [horizGammaLogRem]
    change TauCeti.logGamma u₁ - TauCeti.logGamma u₂ - (w / 2) * Complex.log u₀ = _
    rw [hpq, show u₁ = u₀ + p by simp [p], show u₂ = u₀ + q by simp [q]]; ring
  have hu₁_eq' : u₁ = (((x + a) / 2 : ℝ) : ℂ) + (((t + v) / 2 : ℝ) : ℂ) * I := by
    simp only [u₁, z, w]; push_cast; ring
  have hu₁_re : u₁.re = (x + a) / 2 := by rw [hu₁_eq']; simp
  have hu₁_im : u₁.im = (t + v) / 2 := by rw [hu₁_eq']; simp
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [hu₁_re] at hre; linarith
  have hst₁ : ‖TauCeti.logGamma u₁ - stirlingMain u₁‖ ≤ (5 / 2 : ℝ) / (t / 2) := by
    have hu₁_norm : 2 * t / 5 ≤ ‖u₁‖ := by
      have h := Complex.abs_im_le_norm u₁
      rw [hu₁_im, abs_of_pos (by linarith [(abs_le.mp hv).1])] at h; linarith [(abs_le.mp hv).1]
    refine (norm_stirling_half_plane_le (by rw [hu₁_re]; linarith) hu₁_ne).trans ?_
    rw [div_le_div_iff₀ (by linarith) (half_pos ht_pos)]; linarith
  have hu₂_eq' : u₂ = ((x / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [u₂, z]
  have hu₂_im : u₂.im = t / 2 := by rw [hu₂_eq']; simp
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [hu₂_im, ht_pos.ne'] at this
  have hu₂_norm : t / 2 ≤ ‖u₂‖ := by
    have h := Complex.abs_im_le_norm u₂; rwa [hu₂_im, abs_of_pos (half_pos ht_pos)] at h
  have hst₂ : ‖TauCeti.logGamma u₂ - stirlingMain u₂‖ ≤ C0 / (t / 2) := by
    rcases hC0 with ⟨hx0, rfl⟩ | rfl
    · exact (norm_stirling_half_plane_le (by rw [hu₂_eq']; simp; linarith) hu₂_ne).trans
        (div_le_div_of_nonneg_left (by norm_num) (half_pos ht_pos) hu₂_norm)
    · have ⟨harg₂, _⟩ := sector_arg_le_two_pi_div_three (by linarith : -B ≤ x) htB ht_pos
      rw [← hu₂_eq'] at harg₂; exact (norm_stirling_sector_le harg₂ hu₂_ne).trans
        (div_le_div_of_nonneg_left (by norm_num) (half_pos ht_pos) hu₂_norm)
  have hshift_p : ‖stirlingMain (u₀ + p) - stirlingMain u₀ - p * Complex.log u₀‖ ≤
      ((11 / 6 : ℝ) * ((x + a) / 2 + |v| / 2) ^ 2 +
        (7 / 12 : ℝ) * ((x + a) / 2 + |v| / 2)) / (t / 2) := by
    refine (norm_stirlingMain_shift_diff_le ht_pos hp_le_t8).trans
      (div_le_div_of_nonneg_right ?_ (half_pos ht_pos).le)
    have hsq := pow_le_pow_left₀ (norm_nonneg p) hp_norm 2; linarith only [hp_norm, hsq]
  have hshift_q : ‖stirlingMain (u₀ + q) - stirlingMain u₀ - q * Complex.log u₀‖ ≤
      ((11 / 6 : ℝ) * (B / 2) ^ 2 + (7 / 12 : ℝ) * (B / 2)) / (t / 2) := by
    refine (norm_stirlingMain_shift_diff_le ht_pos (by linarith [hq_norm, htB])).trans
      (div_le_div_of_nonneg_right ?_ (half_pos ht_pos).le)
    have hsq := pow_le_pow_left₀ (norm_nonneg q) hq_norm 2; linarith only [hq_norm, hsq]
  have htri : ‖horizGammaLogRem t z w‖ ≤ ‖TauCeti.logGamma u₁ - stirlingMain u₁‖ +
      ‖TauCeti.logGamma u₂ - stirlingMain u₂‖ +
      ‖stirlingMain (u₀ + p) - stirlingMain u₀ - p * Complex.log u₀‖ +
      ‖stirlingMain (u₀ + q) - stirlingMain u₀ - q * Complex.log u₀‖ := by
    rw [hid]
    have h1 := norm_sub_le ((TauCeti.logGamma u₁ - stirlingMain u₁) -
      (TauCeti.logGamma u₂ - stirlingMain u₂) +
      (stirlingMain (u₀ + p) - stirlingMain u₀ - p * Complex.log u₀))
      (stirlingMain (u₀ + q) - stirlingMain u₀ - q * Complex.log u₀)
    have h2 := norm_add_le ((TauCeti.logGamma u₁ - stirlingMain u₁) -
      (TauCeti.logGamma u₂ - stirlingMain u₂))
      (stirlingMain (u₀ + p) - stirlingMain u₀ - p * Complex.log u₀)
    have h3 := norm_sub_le (TauCeti.logGamma u₁ - stirlingMain u₁)
      (TauCeti.logGamma u₂ - stirlingMain u₂)
    linarith only [h1, h2, h3]
  rw [show ((11 / 6 : ℝ) * ((x + a) / 2 + |v| / 2) ^ 2 +
      (7 / 12 : ℝ) * ((x + a) / 2 + |v| / 2) +
      (11 / 6 : ℝ) * (B / 2) ^ 2 + (7 / 12 : ℝ) * (B / 2) + 5 / 2 + C0) / (t / 2) =
      (5 / 2 : ℝ) / (t / 2) + C0 / (t / 2) +
      ((11 / 6 : ℝ) * ((x + a) / 2 + |v| / 2) ^ 2 + (7 / 12 : ℝ) * ((x + a) / 2 + |v| / 2)) /
        (t / 2) + ((11 / 6 : ℝ) * (B / 2) ^ 2 + (7 / 12 : ℝ) * (B / 2)) / (t / 2) by ring]
  linarith only [htri, hst₁, hst₂, hshift_p, hshift_q]

/-! ### 4. Main-line and tail-line contour integral bounds -/

/-- Explicit error envelope `M(t, A, B, a1, a0)` for the main-line remainder integral along
`Re w = a`. -/
noncomputable def horizMainErrBound (t A B a1 a0 : ℝ) : ℝ :=
  let c := π / A; let R := Real.sqrt t / 3
  let qmax := ((1 / 2 : ℝ) * R ^ 2 + a1 * R + a0) / (t / 2)
  (1 + (3 / 2 : ℝ) * qmax) / (π * (t / 2)) *
    ((12 / 5 : ℝ) * ((1 / 2 : ℝ) / (3 * c ^ 3) + a1 / (2 * c ^ 2) + a0 / c) +
      (111 / 100 : ℝ) * (5 * (1 / 2 : ℝ) / c ^ 2 + 2 * a1 / c + a0)) +
    (4 / π) * (Real.exp (B / 2 + 1) + 1) * Real.exp (-(3 / 4 : ℝ) * c * R) +
    (4 / π) * (Real.exp (B / 2 + 5) + 1) * Real.exp (-(3 / 4 : ℝ) * c * (t / 2))

/-- Defining formula for `horizMainErrBound`. -/
theorem horizMainErrBound_eq (t A B a1 a0 : ℝ) :
    horizMainErrBound t A B a1 a0 =
      let c := π / A; let R := Real.sqrt t / 3
      let qmax := ((1 / 2 : ℝ) * R ^ 2 + a1 * R + a0) / (t / 2)
      (1 + (3 / 2 : ℝ) * qmax) / (π * (t / 2)) *
        ((12 / 5 : ℝ) * ((1 / 2 : ℝ) / (3 * c ^ 3) + a1 / (2 * c ^ 2) + a0 / c) +
          (111 / 100 : ℝ) * (5 * (1 / 2 : ℝ) / c ^ 2 + 2 * a1 / c + a0)) +
        (4 / π) * (Real.exp (B / 2 + 1) + 1) * Real.exp (-(3 / 4 : ℝ) * c * R) +
        (4 / π) * (Real.exp (B / 2 + 5) + 1) * Real.exp (-(3 / 4 : ℝ) * c * (t / 2)) := by
  rw [horizMainErrBound]

private lemma integrableOn_pow_mul_exp_neg_Ioi {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-c * r)) (Ioi R) volume :=
  ((ExplicitPrimeAbundancy.integrable_add_abs_pow_mul_exp_neg hc le_rfl k).integrableOn
    (s := Ioi R)).congr_fun
    (fun r hr ↦ by dsimp only; rw [add_zero, abs_of_nonneg (hR.trans hr.out.le)]) measurableSet_Ioi

private lemma integral_mul_exp_neg_Ioi_tail {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    ∫ x : ℝ in Ioi R, x * Real.exp (-c * x) = (R / c + 1 / c ^ 2) * Real.exp (-c * R) := by
  let F : ℝ → ℝ := fun t ↦ -(t / c + 1 / c ^ 2) * Real.exp (-c * t)
  have hd : ∀ x ∈ Ici R, HasDerivAt F (x * Real.exp (-c * x)) x := fun x _ ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ -(t / c + 1 / c ^ 2)) (-c⁻¹) x := by
      convert (((hasDerivAt_id x).div_const c).add (hasDerivAt_const x (1 / c ^ 2))).neg using 1
      · ext t; simp [Pi.neg_apply, Pi.add_apply]
      · simp
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c * Real.exp (-c * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-c)).exp
    convert hp.mul he using 1; field_simp [hc.ne']; ring
  have htend_k : ∀ k : ℕ, Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-c * x)) atTop (𝓝 0) :=
    fun k ↦ by
      have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (tendsto_id.const_mul_atTop hc)).const_mul (c ^ k)⁻¹
      simp only [mul_zero] at h2; refine h2.congr fun x ↦ ?_
      simp only [Function.comp_def, id_eq, mul_pow,
        show Real.exp (-(c * x)) = Real.exp (-c * x) by congr 1; ring]
      field_simp [pow_ne_zero k hc.ne']
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := ((htend_k 1).const_mul (-c⁻¹)).add ((htend_k 0).const_mul (-(1 / c ^ 2)))
    simp only [mul_zero, add_zero] at h
    exact h.congr fun t ↦ by simp only [F, pow_zero, pow_one]; ring
  have hint : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-c * x)) (Ioi R) volume :=
    (integrableOn_pow_mul_exp_neg_Ioi hc hR 1).congr_fun
      (fun x _ ↦ by simp only [pow_one]) measurableSet_Ioi
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]; simp only [F]; ring

private lemma continuous_horizGammaRatio_pos {t x a : ℝ} (ht : 0 < t) (hxa : 0 < x + a) :
    Continuous (fun v : ℝ ↦ horizGammaRatio t ((x : ℂ) + (t : ℂ) * I) ((a : ℂ) + (v : ℂ) * I)) := by
  have hmap : Continuous (fun v : ℝ ↦ (((x + a : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I) / 2) :=
    by fun_prop
  have hΓ_on : ContinuousOn Complex.Gamma {w : ℂ | 0 < w.re} := fun w hw ↦
    (Complex.differentiableAt_Gamma w fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      change 0 < w.re at hw; linarith).continuousAt.continuousWithinAt
  have hΓ : Continuous (fun v : ℝ ↦
      Complex.Gamma ((((x + a : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I) / 2)) :=
    hΓ_on.comp_continuous hmap fun v ↦ by
      change 0 < ((((x + a : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I) / 2).re; simp; linarith
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hcpow1 : Continuous (fun v : ℝ ↦
      (π : ℂ) ^ (-(((x + a : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I) / 2)) :=
    (by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (Complex.log (π : ℂ) *
      (-(((x + a : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I) / 2))).congr fun v ↦
      (Complex.cpow_def_of_ne_zero hπ _).symm
  have hΓℝ : Continuous (fun v : ℝ ↦
      Gammaℝ (((x : ℂ) + (t : ℂ) * I) + ((a : ℂ) + (v : ℂ) * I))) :=
    (hcpow1.mul hΓ).congr fun v ↦ by
      simp only [Pi.mul_apply]; rw [Gammaℝ_def, show ((x : ℂ) + (t : ℂ) * I) +
        ((a : ℂ) + (v : ℂ) * I) = ((x + a : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I by push_cast; ring]
  have hx_ne : ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpowX : Continuous (fun v : ℝ ↦
      ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) ^ (-((a : ℂ) + (v : ℂ) * I))) :=
    (by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (Complex.log
      ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) * (-((a : ℂ) + (v : ℂ) * I)))).congr fun v ↦
      (Complex.cpow_def_of_ne_zero hx_ne _).symm
  exact ((hΓℝ.div_const _).mul (by fun_prop : Continuous fun v : ℝ ↦ Complex.exp
    (-I * ((π / 4 : ℝ) : ℂ) * ((a : ℂ) + (v : ℂ) * I)))).mul hpowX

private lemma continuous_ratKernel_line {A a : ℝ} (hA : 0 < A) (ha0 : 0 < a) (haA : a < A) :
    Continuous (fun v : ℝ ↦ ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)) := by
  have hsin : Continuous (fun v : ℝ ↦ Complex.sin (((π / A : ℝ) : ℂ) * ((a : ℂ) + (v : ℂ) * I))) :=
    by fun_prop
  refine Continuous.congr (continuous_const.div hsin fun v ↦
    ExplicitPrimeAbundancy.ratKernel_sin_ne_zero hA
      (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; exact ha0)
      (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; exact haA))
    fun v ↦ (ExplicitPrimeAbundancy.ratKernel_eq A _).symm

private lemma geom_ineq_line {t A : ℝ} (hA : 6 ≤ A) (ht : 8 * A ^ 2 ≤ t) :
    A / π < Real.sqrt t / 3 ∧ Real.sqrt t / 3 ≤ t / 5 := by
  have ht288 : 288 ≤ t := by nlinarith [hA, ht]
  refine ⟨?_, ?_⟩
  · have hA_pi : A / π < A / 3 :=
      div_lt_div_of_pos_left (by linarith) (by norm_num) Real.pi_gt_three
    have hsq1 := sq_lt_sq' (by linarith [div_pos (by linarith : 0 < A) Real.pi_pos]) hA_pi
    have hsq2 : (A / 3) ^ 2 < (Real.sqrt t / 3) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by linarith)]
      exact div_lt_div_of_pos_right (by nlinarith [hA]) (by norm_num)
    nlinarith [div_pos (by linarith : 0 < A) Real.pi_pos, Real.sqrt_nonneg t, hsq1.trans hsq2]
  · have hsq : (Real.sqrt t / 3) ^ 2 ≤ (t / 5) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by linarith), div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith [ht288]
    nlinarith [Real.sqrt_nonneg t, (by linarith : 0 ≤ t / 5)]

private lemma exp_sub_one_le_of_norm_le_one {w : ℂ} {q : ℝ} (hw : ‖w‖ ≤ q) (hq : q ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ (1 + (3 / 2 : ℝ) * q) * ‖w‖ := by
  have htri : ‖Complex.exp w - 1‖ ≤ ‖w‖ + ‖Complex.exp w - 1 - w‖ := by
    have h := norm_add_le w (Complex.exp w - 1 - w); simpa using h
  have hexp : Real.exp (max 0 w.re) ≤ 3 :=
    (Real.exp_le_exp.mpr (max_le zero_le_one ((Complex.re_le_norm w).trans (hw.trans hq)))).trans
      (by linarith [Real.exp_one_lt_d9])
  have hsq : ‖w‖ ^ 2 ≤ q * ‖w‖ := by rw [sq]; exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  have hq_nn : 0 ≤ q := (norm_nonneg w).trans hw
  have hquad : ‖Complex.exp w - 1 - w‖ ≤ (3 / 2 : ℝ) * q * ‖w‖ :=
    (ExplicitPrimeAbundancy.norm_exp_sub_one_sub_le w).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hexp
        (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
  linarith

private lemma integral_exp_tail_scaled {c K R : ℝ} (hc : 0 < c) :
    ∫ r : ℝ in Ioi R, K * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * r)) =
      4 * K * Real.exp (-(3 / 4 : ℝ) * c * R) := by
  have heq : (fun r : ℝ ↦ K * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * r))) =
      fun r : ℝ ↦ (K * 3 * c) * Real.exp (-((3 / 4 : ℝ) * c) * r) := by ext r; ring_nf
  rw [heq, integral_const_mul,
    ExplicitPrimeAbundancy.integral_exp_neg_Ioi_tail (by positivity : 0 < (3 / 4 : ℝ) * c) R]
  field_simp [hc.ne']

private lemma integral_Ioc_exp_tail_le {c K a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hK : 0 ≤ K) :
    ∫ r : ℝ in Ioc a b, K * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * r)) ≤
      4 * K * Real.exp (-(3 / 4 : ℝ) * c * a) := by
  have hc34 : 0 < (3 / 4 : ℝ) * c := by positivity
  have hint : IntegrableOn (fun r : ℝ ↦ K * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * r)))
      (Ioi a) volume :=
    ((ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs hc34).const_mul (K * 3 * c)).integrableOn
      |>.congr_fun (fun r hr ↦ by
        dsimp only; rw [abs_of_nonneg (ha.trans hr.out.le)]; ring_nf) measurableSet_Ioi
  exact (setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ by positivity)
    (Filter.Eventually.of_forall fun x (hx : x ∈ Ioc a b) ↦
      (Ioc_subset_Ioi_self hx : x ∈ Ioi a))).trans_eq (integral_exp_tail_scaled hc)

private lemma integrable_even_of_integrableOn_Ioi {M : ℝ → ℝ}
    (hIoi : IntegrableOn M (Ioi 0) volume) : Integrable (fun v : ℝ ↦ M |v|) volume := by
  have h1 : IntegrableOn (fun v : ℝ ↦ M |v|) (Ioi 0) volume :=
    hIoi.congr_fun (fun v hv ↦ by rw [abs_of_pos hv]) measurableSet_Ioi
  have h2 : IntegrableOn (fun v : ℝ ↦ M |v|) (Iic 0) volume := by
    have hcomp := ((integrable_indicator_iff measurableSet_Ioi).mpr h1).comp_neg
    have hIio : IntegrableOn (fun v : ℝ ↦ M |v|) (Iio 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Iio]
      refine hcomp.congr (Eventually.of_forall fun v ↦ ?_); by_cases hv : v < 0
      · simp [Set.indicator_of_mem, hv, abs_neg]
      · simp [Set.indicator_of_notMem, hv, show ¬ 0 < -v by linarith]
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact h2.union h1

private lemma integral_Ioc_quad_exp_tail_le {c a1 a0 R : ℝ} (hc : 0 < c)
    (ha1 : 0 ≤ a1) (ha0 : 0 ≤ a0) :
    ∫ r : ℝ in Ioc (1 / c) R, ((1 / 2 : ℝ) * r ^ 2 + a1 * r + a0) * (3 * c * Real.exp (-c * r)) ≤
      (111 / 100 : ℝ) * (5 * (1 / 2 : ℝ) / c ^ 2 + 2 * a1 / c + a0) := by
  have h1c_nn : (0 : ℝ) ≤ 1 / c := by positivity
  have hi2 := (integrableOn_pow_mul_exp_neg_Ioi hc h1c_nn 2).const_mul (3 * c / 2); have hi1 :
      IntegrableOn (fun r : ℝ ↦ (3 * c * a1) * (r * Real.exp (-c * r))) (Ioi (1 / c)) volume :=
    ((integrableOn_pow_mul_exp_neg_Ioi hc h1c_nn 1).congr_fun
      (fun r _ ↦ by simp only [pow_one]) measurableSet_Ioi).const_mul (3 * c * a1)
  have hi0 : IntegrableOn (fun r : ℝ ↦ (3 * c * a0) * Real.exp (-c * r)) (Ioi (1 / c)) volume :=
    ((integrableOn_pow_mul_exp_neg_Ioi hc h1c_nn 0).congr_fun
      (fun r _ ↦ by simp only [pow_zero, one_mul]) measurableSet_Ioi).const_mul (3 * c * a0)
  have heq : (fun r : ℝ ↦ ((1 / 2 : ℝ) * r ^ 2 + a1 * r + a0) * (3 * c * Real.exp (-c * r))) =
      fun r : ℝ ↦ (3 * c / 2) * (r ^ 2 * Real.exp (-c * r)) +
        (3 * c * a1) * (r * Real.exp (-c * r)) + (3 * c * a0) * Real.exp (-c * r) := by ext r; ring
  have hsum : IntegrableOn (fun r : ℝ ↦ (3 * c / 2) * (r ^ 2 * Real.exp (-c * r)) +
      (3 * c * a1) * (r * Real.exp (-c * r)) + (3 * c * a0) * Real.exp (-c * r))
      (Ioi (1 / c)) volume := (hi2.add hi1).add hi0
  have hint := hsum.congr_fun (fun r _ ↦ (congrFun heq r).symm) measurableSet_Ioi
  have hmono := setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
    have : 0 ≤ r := h1c_nn.trans hr.out.le; positivity)
    (Filter.Eventually.of_forall fun x (hx : x ∈ Ioc (1 / c) R) ↦
      (Ioc_subset_Ioi_self hx : x ∈ Ioi (1 / c)))
  refine hmono.trans ?_
  rw [heq, integral_add (f := fun r : ℝ ↦ (3 * c / 2) * (r ^ 2 * Real.exp (-c * r)) +
        (3 * c * a1) * (r * Real.exp (-c * r)))
      (g := fun r : ℝ ↦ (3 * c * a0) * Real.exp (-c * r)) (hi2.add hi1) hi0,
    integral_add (f := fun r : ℝ ↦ (3 * c / 2) * (r ^ 2 * Real.exp (-c * r)))
      (g := fun r : ℝ ↦ (3 * c * a1) * (r * Real.exp (-c * r))) hi2 hi1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    ExplicitPrimeAbundancy.integral_sq_mul_exp_neg_Ioi_tail hc h1c_nn,
    integral_mul_exp_neg_Ioi_tail hc h1c_nn,
    ExplicitPrimeAbundancy.integral_exp_neg_Ioi_tail hc (1 / c),
    show Real.exp (-c * (1 / c)) = Real.exp (-1) by congr 1; field_simp [hc.ne'],
    show (3 * c / 2) * (((1 / c) ^ 2 / c + 2 * (1 / c) / c ^ 2 + 2 / c ^ 3) * Real.exp (-1)) +
      (3 * c * a1) * (((1 / c) / c + 1 / c ^ 2) * Real.exp (-1)) +
      (3 * c * a0) * (Real.exp (-1) / c) =
      (3 * Real.exp (-1)) * (5 * (1 / 2 : ℝ) / c ^ 2 + 2 * a1 / c + a0) by
      field_simp [hc.ne']; ring]
  have h3e : (3 : ℝ) * Real.exp (-1) ≤ 111 / 100 := by
    have he1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)]; nlinarith
  exact mul_le_mul_of_nonneg_right h3e (by positivity)

private lemma horiz_split_integral_le {A t y a K₃ K₄ : ℝ} {H : ℂ → ℂ} {g₁ g₂ : ℝ → ℝ}
    (hA : 6 ≤ A) (ht : 8 * A ^ 2 ≤ t) (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ A - 1 / 2)
    (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄)
    (hH_cont : Continuous (fun v : ℝ ↦ H ((a : ℂ) + (v : ℂ) * I)))
    (hg₁_cont : ContinuousOn g₁ (Icc 0 (A / π)))
    (hg₂_cont : ContinuousOn g₂ (Icc (A / π) (Real.sqrt t / 3)))
    (hbd1 : ∀ v : ℝ, |v| ≤ A / π → ‖H ((a : ℂ) + (v : ℂ) * I)‖ * (12 / 5 : ℝ) ≤ g₁ |v|)
    (hbd2 : ∀ v : ℝ, A / π < |v| → |v| ≤ Real.sqrt t / 3 →
      ‖H ((a : ℂ) + (v : ℂ) * I)‖ * (3 * (π / A) * Real.exp (-(π / A) * |v|)) ≤ g₂ |v|)
    (hbd3 : ∀ v : ℝ, Real.sqrt t / 3 < |v| → |v| ≤ t / 2 →
      ‖H ((a : ℂ) + (v : ℂ) * I)‖ ≤ K₃ * Real.exp ((π / (4 * A)) * |v|))
    (hbd4 : ∀ v : ℝ, t / 2 < |v| →
      ‖H ((a : ℂ) + (v : ℂ) * I)‖ ≤ K₄ * Real.exp ((π / (4 * A)) * |v|)) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, H ((a : ℂ) + (v : ℂ) * I) * Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)‖ ≤
      ((1 / π) * ((∫ r : ℝ in Ioc 0 (A / π), g₁ r) +
        (∫ r : ℝ in Ioc (A / π) (Real.sqrt t / 3), g₂ r) +
        4 * K₃ * Real.exp (-(3 / 4 : ℝ) * (π / A) * (Real.sqrt t / 3)) +
        4 * K₄ * Real.exp (-(3 / 4 : ℝ) * (π / A) * (t / 2)))) * Real.exp (y * a) := by
  have ht_pos : 0 < t := by nlinarith [hA]
  set c : ℝ := π / A; have hc_pos : 0 < c := div_pos Real.pi_pos (by linarith)
  set R : ℝ := Real.sqrt t / 3
  have hR_pos : 0 < R := div_pos (Real.sqrt_pos.mpr ht_pos) (by norm_num)
  have ⟨h1c_lt_R, hR_le_t5⟩ := geom_ineq_line hA ht; have h1c_pos : 0 < A / π := by positivity
  have hR_lt_t2 : R < t / 2 := by have hR' : R ≤ t / 5 := hR_le_t5; linarith
  let M : ℝ → ℝ := fun r ↦ if r ≤ A / π then g₁ r else if r ≤ R then g₂ r
    else if r ≤ t / 2 then K₃ * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * r))
    else K₄ * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * r))
  have hM_Ioc1 : IntegrableOn M (Ioc 0 (A / π)) volume :=
    (hg₁_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun r hr ↦ by simp only [M, hr.2, ↓reduceIte]) measurableSet_Ioc
  have hM_Ioc2 : IntegrableOn M (Ioc (A / π) R) volume :=
    (hg₂_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun r hr ↦ by simp only [M, not_le.mpr hr.1, ↓reduceIte, hr.2]) measurableSet_Ioc
  have hM_Ioc3 : IntegrableOn M (Ioc R (t / 2)) volume := by
    have hc_cont : Continuous (fun r : ℝ ↦ K₃ * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * r))) := by
      fun_prop
    exact (hc_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun r hr ↦ by simp only [M, not_le.mpr (h1c_lt_R.trans hr.1), not_le.mpr hr.1,
        ↓reduceIte, hr.2]) measurableSet_Ioc
  have hM_Ioi4 : IntegrableOn M (Ioi (t / 2)) volume :=
    ((ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs (c := (3 / 4 : ℝ) * c)
      (by positivity)).const_mul (K₄ * 3 * c)).integrableOn.congr_fun (fun r (hr : t / 2 < r) ↦ by
        dsimp only; rw [abs_of_nonneg (by linarith)]
        simp only [M, not_le.mpr (by linarith : A / π < r), not_le.mpr (by linarith : R < r),
          not_le.mpr hr, ↓reduceIte]; ring_nf) measurableSet_Ioi
  have hM_Ioi_R : IntegrableOn M (Ioi R) volume :=
    (Ioc_union_Ioi_eq_Ioi hR_lt_t2.le) ▸ hM_Ioc3.union hM_Ioi4
  have hM_Ioi_1c : IntegrableOn M (Ioi (A / π)) volume :=
    (Ioc_union_Ioi_eq_Ioi h1c_lt_R.le) ▸ hM_Ioc2.union hM_Ioi_R
  have hM_Ioi : IntegrableOn M (Ioi 0) volume :=
    (Ioc_union_Ioi_eq_Ioi h1c_pos.le) ▸ hM_Ioc1.union hM_Ioi_1c
  have hM_int : Integrable (fun v : ℝ ↦ M |v|) volume := integrable_even_of_integrableOn_Ioi hM_Ioi
  have hpt : ∀ v : ℝ,
      ‖H ((a : ℂ) + (v : ℂ) * I) * Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
        ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)‖ ≤ M |v| * Real.exp (y * a) := by
    intro v
    rw [norm_mul, norm_mul, show ‖Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I))‖ =
      Real.exp (y * a) by rw [Complex.norm_exp]; congr 1; simp]
    have hK := norm_ratKernel_strip_le hA ha_lo ha_hi (v := v)
    have hHK : ‖H ((a : ℂ) + (v : ℂ) * I)‖ *
        ‖ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)‖ ≤ M |v| := by
      simp only [M]; split_ifs with hv1 hv2 hv3
      · exact (mul_le_mul_of_nonneg_left hK.1 (norm_nonneg _)).trans (hbd1 v hv1)
      · exact (mul_le_mul_of_nonneg_left (hK.2 (le_of_lt (not_le.mp hv1)))
          (norm_nonneg _)).trans (hbd2 v (not_le.mp hv1) hv2)
      · calc _ ≤ (K₃ * Real.exp ((π / (4 * A)) * |v|)) * (3 * c * Real.exp (-c * |v|)) :=
              mul_le_mul (hbd3 v (not_le.mp hv2) hv3)
                (hK.2 (by linarith [not_le.mp hv2, h1c_lt_R])) (norm_nonneg _) (by positivity)
          _ = K₃ * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * |v|)) := by
              rw [mul_assoc K₃, mul_left_comm (Real.exp ((π / (4 * A)) * |v|)), ← Real.exp_add,
                ← mul_assoc K₃, mul_assoc K₃ (3 * c)]
              congr 3; simp only [c]; ring
      · calc _ ≤ (K₄ * Real.exp ((π / (4 * A)) * |v|)) * (3 * c * Real.exp (-c * |v|)) :=
              mul_le_mul (hbd4 v (not_le.mp hv3))
                (hK.2 (by linarith [not_le.mp hv3, h1c_lt_R, hR_lt_t2])) (norm_nonneg _)
                (by positivity)
          _ = K₄ * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * |v|)) := by
              rw [mul_assoc K₄, mul_left_comm (Real.exp ((π / (4 * A)) * |v|)), ← Real.exp_add,
                ← mul_assoc K₄, mul_assoc K₄ (3 * c)]
              congr 3; simp only [c]; ring
    calc _ = (‖H ((a : ℂ) + (v : ℂ) * I)‖ *
            ‖ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)‖) * Real.exp (y * a) := by
          ring
      _ ≤ M |v| * Real.exp (y * a) := mul_le_mul_of_nonneg_right hHK (Real.exp_pos _).le
  have hf_cont : Continuous (fun v : ℝ ↦ H ((a : ℂ) + (v : ℂ) * I) *
      Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
      ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)) :=
    (hH_cont.mul (Complex.continuous_exp.comp (continuous_const.mul
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))).mul
      (continuous_ratKernel_line (by linarith) (by linarith) (by linarith))
  have hf_int : Integrable _ volume := (hM_int.mul_const (Real.exp (y * a))).mono'
    hf_cont.aestronglyMeasurable (Eventually.of_forall hpt)
  have hnorm_le : ‖∫ v : ℝ, H ((a : ℂ) + (v : ℂ) * I) *
        Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
        ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)‖ ≤
      (2 * ∫ r : ℝ in Ioi 0, M r) * Real.exp (y * a) := by
    have h1 := (norm_integral_le_integral_norm _).trans
      (integral_mono hf_int.norm (hM_int.mul_const _) hpt)
    rw [MeasureTheory.integral_mul_const] at h1
    have hpos : ∫ v : ℝ in Ioi 0, M |v| = ∫ r : ℝ in Ioi 0, M r :=
      setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by rw [abs_of_pos hv]
    have hneg : ∫ v : ℝ in Iic 0, M |v| = ∫ r : ℝ in Ioi 0, M r := by
      have hc := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun v ↦ M |v|)
      simp only [neg_zero, abs_neg] at hc; rw [← hc, hpos]
    rwa [← intervalIntegral.integral_Iic_add_Ioi hM_int.integrableOn hM_int.integrableOn,
      hneg, hpos, ← two_mul] at h1
  have hsplit : ∫ r : ℝ in Ioi 0, M r = (∫ r : ℝ in Ioc 0 (A / π), M r) +
      (∫ r : ℝ in Ioc (A / π) R, M r) + (∫ r : ℝ in Ioc R (t / 2), M r) +
      (∫ r : ℝ in Ioi (t / 2), M r) := by
    rw [← Ioc_union_Ioi_eq_Ioi h1c_pos.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi hM_Ioc1 hM_Ioi_1c, ← Ioc_union_Ioi_eq_Ioi h1c_lt_R.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hM_Ioc2 hM_Ioi_R,
      ← Ioc_union_Ioi_eq_Ioi hR_lt_t2.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi hM_Ioc3 hM_Ioi4]; ring
  have hp1 : ∫ r : ℝ in Ioc 0 (A / π), M r = ∫ r : ℝ in Ioc 0 (A / π), g₁ r :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by simp only [M, hr.2, ↓reduceIte]
  have hp2 : ∫ r : ℝ in Ioc (A / π) R, M r = ∫ r : ℝ in Ioc (A / π) R, g₂ r :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      simp only [M, not_le.mpr hr.1, ↓reduceIte, hr.2]
  have hp3 : ∫ r : ℝ in Ioc R (t / 2), M r ≤ 4 * K₃ * Real.exp (-(3 / 4 : ℝ) * c * R) := by
    have hcongr : ∫ r : ℝ in Ioc R (t / 2), M r =
        ∫ r : ℝ in Ioc R (t / 2), K₃ * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * r)) :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        simp only [M, not_le.mpr (h1c_lt_R.trans hr.1), not_le.mpr hr.1, ↓reduceIte, hr.2]
    rw [hcongr]; exact integral_Ioc_exp_tail_le hc_pos hR_pos.le hK₃
  have hp4 : ∫ r : ℝ in Ioi (t / 2), M r = 4 * K₄ * Real.exp (-(3 / 4 : ℝ) * c * (t / 2)) := by
    have hcongr : ∫ r : ℝ in Ioi (t / 2), M r =
        ∫ r : ℝ in Ioi (t / 2), K₄ * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * r)) :=
      setIntegral_congr_fun measurableSet_Ioi fun r (hr : t / 2 < r) ↦ by
        simp only [M, not_le.mpr (by linarith : A / π < r), not_le.mpr (by linarith : R < r),
          not_le.mpr hr, ↓reduceIte]
    rw [hcongr, integral_exp_tail_scaled hc_pos]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π)]
  calc _ ≤ (2 * π)⁻¹ * ((2 * ∫ r : ℝ in Ioi 0, M r) * Real.exp (y * a)) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = (1 / π) * (∫ r : ℝ in Ioi 0, M r) * Real.exp (y * a) := by field_simp [Real.pi_pos.ne']
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (Real.exp_pos _).le
        rw [hsplit]; linarith only [hp1, hp2, hp3, hp4]

private lemma horizGammaRatio_eq_exp_line {t x a v : ℝ} (ht : 0 < t) (hxa : 0 < x + a) :
    horizGammaRatio t ((x : ℂ) + (t : ℂ) * I) ((a : ℂ) + (v : ℂ) * I) =
      Complex.exp (horizGammaLogRem t ((x : ℂ) + (t : ℂ) * I) ((a : ℂ) + (v : ℂ) * I)) :=
  horizGammaRatio_eq_exp ht
    (Or.inl (by
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linarith))
    (Or.inr (by
      simp only [Complex.div_ofNat_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
        ne_eq, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
      positivity))

/-- Main-line remainder contour-integral bound along `Re w = a`. -/
theorem norm_horiz_main_err_le {t A B x a a1 a0 y : ℝ}
    (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A) (ht : 8 * A ^ 2 ≤ t)
    (hx_lo : 1 - B ≤ x) (hx_hi : x ≤ B) (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ B)
    (hxa_lo : 1 ≤ x + a) (_hxa_hi : x + a ≤ B + 1 / 2) (ha1 : 0 ≤ a1) (ha0 : 0 ≤ a0)
    (hq : ((1 / 2 : ℝ) * (Real.sqrt t / 3) ^ 2 + a1 * (Real.sqrt t / 3) + a0) / (t / 2) ≤ 1)
    (hR : ∀ v : ℝ, |v| ≤ Real.sqrt t / 3 →
      ‖horizGammaLogRem t ((x : ℂ) + (t : ℂ) * I) ((a : ℂ) + (v : ℂ) * I)‖ ≤
        ((1 / 2 : ℝ) * |v| ^ 2 + a1 * |v| + a0) / (t / 2)) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, (horizGammaRatio t ((x : ℂ) + (t : ℂ) * I) ((a : ℂ) + (v : ℂ) * I) - 1) *
          Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)‖ ≤
      horizMainErrBound t A B a1 a0 * Real.exp (y * a) := by
  have ht_pos : 0 < t := by nlinarith [hA]
  set c : ℝ := π / A; have hc_pos : 0 < c := div_pos Real.pi_pos (by linarith)
  set R : ℝ := Real.sqrt t / 3; set qmax : ℝ := ((1 / 2 : ℝ) * R ^ 2 + a1 * R + a0) / (t / 2)
  set q0 : ℝ := (1 + (3 / 2 : ℝ) * qmax) / (t / 2)
  have hq0_nn : 0 ≤ q0 := by simp only [q0, qmax]; positivity
  set z : ℂ := (x : ℂ) + (t : ℂ) * I
  let g₁ : ℝ → ℝ := fun r ↦ q0 * ((1 / 2 : ℝ) * r ^ 2 + a1 * r + a0) * (12 / 5)
  let g₂ : ℝ → ℝ := fun r ↦ q0 * ((1 / 2 : ℝ) * r ^ 2 + a1 * r + a0) * (3 * c * Real.exp (-c * r))
  have hsmall : ∀ v : ℝ, |v| ≤ R → ‖horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I) - 1‖ ≤
      q0 * ((1 / 2 : ℝ) * |v| ^ 2 + a1 * |v| + a0) := fun v hvR ↦ by
    dsimp only [z]; rw [horizGammaRatio_eq_exp_line ht_pos (by linarith)]
    have hRv := hR v hvR
    have hRv_le : ((1 / 2 : ℝ) * |v| ^ 2 + a1 * |v| + a0) / (t / 2) ≤ qmax := by
      refine div_le_div_of_nonneg_right ?_ (half_pos ht_pos).le
      have := pow_le_pow_left₀ (abs_nonneg v) hvR 2; nlinarith [ha1]
    calc _ ≤ (1 + (3 / 2 : ℝ) * qmax) * ‖horizGammaLogRem t z ((a : ℂ) + (v : ℂ) * I)‖ :=
          exp_sub_one_le_of_norm_le_one (hRv.trans hRv_le) hq
      _ ≤ (1 + (3 / 2 : ℝ) * qmax) * (((1 / 2 : ℝ) * |v| ^ 2 + a1 * |v| + a0) / (t / 2)) :=
          mul_le_mul_of_nonneg_left hRv (by simp only [qmax]; positivity)
      _ = q0 * ((1 / 2 : ℝ) * |v| ^ 2 + a1 * |v| + a0) := by simp only [q0]; ring
  have hG := fun v ↦ norm_horizGammaRatio_global_le hB hA hBA ht hx_lo hx_hi (by linarith) hxa_lo
    (by linarith : x + a ≤ A + B - 1) (v := v)
  have hsplit := horiz_split_integral_le (a := a) (y := y) (K₃ := Real.exp (B / 2 + 1) + 1)
    (K₄ := Real.exp (B / 2 + 5) + 1) (H := fun w ↦ horizGammaRatio t z w - 1)
    (g₁ := g₁) (g₂ := g₂) hA ht ha_lo (by linarith) (by positivity) (by positivity)
    ((continuous_horizGammaRatio_pos ht_pos (by linarith)).sub continuous_const)
    (by fun_prop : ContinuousOn g₁ (Icc 0 (A / π)))
    (by fun_prop : ContinuousOn g₂ (Icc (A / π) R))
    (fun v hv ↦ mul_le_mul_of_nonneg_right
      (hsmall v (hv.trans (geom_ineq_line hA ht).1.le)) (by norm_num))
    (fun v _ hvR ↦ mul_le_mul_of_nonneg_right (hsmall v hvR) (by positivity))
    (fun v _ hv3 ↦ by
      have h1 := (norm_sub_le _ _).trans (add_le_add ((hG v).2 hv3) norm_one.le)
      linarith [Real.one_le_exp (by positivity : 0 ≤ (π / (4 * A)) * |v|)])
    (fun v _ ↦ by
      have h1 := (norm_sub_le _ _).trans (add_le_add (hG v).1 norm_one.le)
      linarith [Real.one_le_exp (by positivity : 0 ≤ (π / (4 * A)) * |v|)])
  have hp1 : ∫ r : ℝ in Ioc 0 (A / π), g₁ r =
      q0 * (12 / 5 : ℝ) * ((1 / 2 : ℝ) / (3 * c ^ 3) + a1 / (2 * c ^ 2) + a0 / c) := by
    rw [show ∫ r : ℝ in Ioc 0 (A / π), g₁ r = (q0 * (12 / 5 : ℝ)) *
        ∫ r : ℝ in Ioc 0 (A / π), ((1 / 2 : ℝ) * r ^ 2 + a1 * r + a0) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by simp only [g₁]; ring,
      ← intervalIntegral.integral_of_le (by positivity : 0 ≤ A / π)]
    have hd : ∀ r ∈ uIcc (0 : ℝ) (A / π),
        HasDerivAt (fun x : ℝ ↦ (1 / 6 : ℝ) * x ^ 3 + (a1 / 2) * x ^ 2 + a0 * x)
          ((1 / 2 : ℝ) * r ^ 2 + a1 * r + a0) r := fun r _ ↦ by
      convert (((hasDerivAt_pow 3 r).const_mul (1 / 6 : ℝ)).add
        ((hasDerivAt_pow 2 r).const_mul (a1 / 2))).add ((hasDerivAt_id r).const_mul a0) using 1
      · ext x; simp
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((((continuous_const.mul (continuous_pow 2)).add
        (continuous_const.mul continuous_id)).add continuous_const).intervalIntegrable 0 (A / π))]
    simp only [c]; field_simp [(by linarith : A ≠ 0), Real.pi_pos.ne']; ring
  have hp2 : ∫ r : ℝ in Ioc (A / π) R, g₂ r ≤
      q0 * (111 / 100 : ℝ) * (5 * (1 / 2 : ℝ) / c ^ 2 + 2 * a1 / c + a0) := by
    rw [show A / π = 1 / c by simp only [c, one_div, inv_div],
      show ∫ r : ℝ in Ioc (1 / c) R, g₂ r = q0 * ∫ r : ℝ in Ioc (1 / c) R,
        ((1 / 2 : ℝ) * r ^ 2 + a1 * r + a0) * (3 * c * Real.exp (-c * r)) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
          simp only [g₂]; ring]
    exact (mul_le_mul_of_nonneg_left (integral_Ioc_quad_exp_tail_le hc_pos ha1 ha0) hq0_nn).trans_eq
      (by ring)
  refine hsplit.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have hcomb : (1 / π) * ((∫ r : ℝ in Ioc 0 (A / π), g₁ r) + (∫ r : ℝ in Ioc (A / π) R, g₂ r) +
      4 * (Real.exp (B / 2 + 1) + 1) * Real.exp (-(3 / 4 : ℝ) * c * R) +
      4 * (Real.exp (B / 2 + 5) + 1) * Real.exp (-(3 / 4 : ℝ) * c * (t / 2))) ≤
      (1 / π) * (q0 * (12 / 5 : ℝ) * ((1 / 2 : ℝ) / (3 * c ^ 3) + a1 / (2 * c ^ 2) + a0 / c) +
        q0 * (111 / 100 : ℝ) * (5 * (1 / 2 : ℝ) / c ^ 2 + 2 * a1 / c + a0) +
        4 * (Real.exp (B / 2 + 1) + 1) * Real.exp (-(3 / 4 : ℝ) * c * R) +
        4 * (Real.exp (B / 2 + 5) + 1) * Real.exp (-(3 / 4 : ℝ) * c * (t / 2))) :=
    mul_le_mul_of_nonneg_left (by linarith only [hp1, hp2]) (by positivity)
  exact hcomb.trans_eq (by rw [horizMainErrBound]; simp only [q0, qmax, c, R]; ring)

/-- Explicit tail-line contour-integral bound `C_tail(t, A, B)` on `Re w = A - 1`. -/
noncomputable def horizTailConst (t A B : ℝ) : ℝ :=
  let c := π / A; let R := Real.sqrt t / 3
  let δ0 := ((A + B) ^ 2 + B ^ 2 + 37) / t; let δ1 := ((A / 3) ^ 2 + 2 * (A + B) * (A / 3)) / t + δ0
  (12 / 5 : ℝ) * (A / π ^ 2) * Real.exp δ1 + (4 / π) * Real.exp (δ0 - 3 / 4) +
    (4 / π) * Real.exp (B / 2 + 1) * Real.exp (-(3 / 4 : ℝ) * c * R) +
    (4 / π) * Real.exp (B / 2 + 5) * Real.exp (-(3 / 4 : ℝ) * c * (t / 2))

/-- Defining formula for `horizTailConst`. -/
theorem horizTailConst_eq (t A B : ℝ) :
    horizTailConst t A B =
      let c := π / A; let R := Real.sqrt t / 3; let δ0 := ((A + B) ^ 2 + B ^ 2 + 37) / t
      let δ1 := ((A / 3) ^ 2 + 2 * (A + B) * (A / 3)) / t + δ0
      (12 / 5 : ℝ) * (A / π ^ 2) * Real.exp δ1 + (4 / π) * Real.exp (δ0 - 3 / 4) +
        (4 / π) * Real.exp (B / 2 + 1) * Real.exp (-(3 / 4 : ℝ) * c * R) +
        (4 / π) * Real.exp (B / 2 + 5) * Real.exp (-(3 / 4 : ℝ) * c * (t / 2)) := by
  rw [horizTailConst]

/-- Tail-line contour-integral bound along `Re w = A - 1`. -/
theorem norm_horiz_tail_le {t A B x y : ℝ}
    (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A) (ht : 8 * A ^ 2 ≤ t)
    (hx_lo : 1 - B ≤ x) (hx_hi : x ≤ B) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, horizGammaRatio t ((x : ℂ) + (t : ℂ) * I) (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I) *
          Complex.exp ((y : ℂ) * (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
      horizTailConst t A B * Real.exp ((A - 1) * y) := by
  have ht_pos : 0 < t := by nlinarith [hA]
  set c : ℝ := π / A; have hc_pos : 0 < c := div_pos Real.pi_pos (by linarith)
  set R : ℝ := Real.sqrt t / 3; set δ0 : ℝ := ((A + B) ^ 2 + B ^ 2 + 37) / t
  set δ1 : ℝ := ((A / 3) ^ 2 + 2 * (A + B) * (A / 3)) / t + δ0
  have hR_pos : 0 < R := div_pos (Real.sqrt_pos.mpr ht_pos) (by norm_num)
  have ⟨h1c_lt_R, hR_le_t5⟩ := geom_ineq_line hA ht
  set z : ℂ := (x : ℂ) + (t : ℂ) * I; set a : ℝ := A - 1
  have hR_log_bd : ∀ v : ℝ, |v| ≤ R →
      ‖horizGammaLogRem t z ((a : ℂ) + (v : ℂ) * I)‖ ≤
        ((1 / 2 : ℝ) * |v| ^ 2 + (A + B) * |v|) / (t / 2) + δ0 := fun v hvR ↦ by
    refine (norm_horizGammaLogRem_le hB hA hBA ht hx_lo hx_hi (by linarith) (by linarith)
      (hvR.trans hR_le_t5) (Or.inr rfl)).trans ?_
    set α : ℝ := (x + a) / 2; have hα_hi : α ≤ (A + B - 1) / 2 := by simp only [α, a]; linarith
    rw [show ((1 / 2 : ℝ) * |v| ^ 2 + (A + B) * |v|) / (t / 2) + δ0 =
      ((1 / 2 : ℝ) * |v| ^ 2 + (A + B) * |v| +
        ((1 / 2 : ℝ) * (A + B) ^ 2 + (1 / 2 : ℝ) * B ^ 2 + 37 / 2)) / (t / 2) by
      simp only [δ0]; ring]
    refine div_le_div_of_nonneg_right ?_ (half_pos ht_pos).le
    have hα_sq := pow_le_pow_left₀ (by simp only [α, a]; linarith : 0 ≤ α) hα_hi 2
    have h_v1 : ((11 / 6 : ℝ) * α + 7 / 24) * |v| ≤ (A + B) * |v| :=
      mul_le_mul_of_nonneg_right (by nlinarith [hα_hi, hA, hB]) (abs_nonneg v)
    nlinarith [sq_nonneg |v|, h_v1, hα_sq, hA, hB]
  have hR_c4 : (R + 2 * (A + B)) / t ≤ c / 4 := by
    rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 4)]
    have h4AR : 4 * A * R ≤ (1 / 2 : ℝ) * t := by
      have hsq : (4 * A * R) ^ 2 ≤ ((1 / 2 : ℝ) * t) ^ 2 := by
        have hR2 : R ^ 2 = t / 9 := by simp only [R, div_pow, Real.sq_sqrt ht_pos.le]; norm_num
        nlinarith [hR2, ht, sq_nonneg t]
      nlinarith [hA, hR_pos, ht_pos]
    have h8AB : 8 * A * (A + B) ≤ 2 * t := by nlinarith [hBA, hA, ht]
    have hπt : (5 / 2 : ℝ) * t ≤ π * t := by nlinarith [Real.pi_gt_three, ht_pos]
    rw [show c * t = (π * t) / A by simp only [c]; ring,
      show (R + 2 * (A + B)) * 4 = (4 * A * R + 8 * A * (A + B)) / A by
        field_simp [(by linarith : A ≠ 0)]; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hexp_R : ∀ v : ℝ, ‖horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I)‖ =
      Real.exp (horizGammaLogRem t z ((a : ℂ) + (v : ℂ) * I)).re := fun v ↦ by
    dsimp only [z]; rw [horizGammaRatio_eq_exp_line ht_pos (by linarith), Complex.norm_exp]
  let g₁ : ℝ → ℝ := fun _ ↦ Real.exp δ1 * (12 / 5)
  let g₂ : ℝ → ℝ := fun r ↦ Real.exp δ0 * (3 * c * Real.exp (-(3 / 4 : ℝ) * c * r))
  have hG := fun v ↦ norm_horizGammaRatio_global_le hB hA hBA ht hx_lo hx_hi (a := a)
    (by linarith) (by linarith) (by linarith) (v := v)
  have hsplit := horiz_split_integral_le (a := a) (y := y) (K₃ := Real.exp (B / 2 + 1))
    (K₄ := Real.exp (B / 2 + 5)) (H := fun w ↦ horizGammaRatio t z w) (g₁ := g₁) (g₂ := g₂)
    hA ht (by linarith) (by linarith) (by positivity) (by positivity)
    (continuous_horizGammaRatio_pos ht_pos (by linarith)) continuousOn_const
    (continuous_const.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
    (fun v hv ↦ by
      have hv_A3 : |v| ≤ A / 3 :=
        hv.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) Real.pi_gt_three.le)
      have hnorm_le : ((1 / 2 : ℝ) * |v| ^ 2 + (A + B) * |v|) / (t / 2) + δ0 ≤ δ1 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg v) hv_A3 2
        have hlin := mul_le_mul_of_nonneg_left hv_A3 (by positivity : 0 ≤ A + B)
        rw [show ((1 / 2 : ℝ) * |v| ^ 2 + (A + B) * |v|) / (t / 2) =
          (|v| ^ 2 + 2 * (A + B) * |v|) / t by ring]
        change (|v| ^ 2 + 2 * (A + B) * |v|) / t + δ0 ≤
          ((A / 3) ^ 2 + 2 * (A + B) * (A / 3)) / t + δ0; gcongr
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      rw [hexp_R]; exact Real.exp_le_exp.mpr
        ((Complex.re_le_norm _).trans ((hR_log_bd v (hv.trans h1c_lt_R.le)).trans hnorm_le)))
    (fun v _ hvR ↦ by
      have hH : ‖horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I)‖ ≤
          Real.exp (δ0 + (1 / 4 : ℝ) * c * |v|) := by
        rw [hexp_R]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
          ((hR_log_bd v hvR).trans ?_))
        rw [show ((1 / 2 : ℝ) * |v| ^ 2 + (A + B) * |v|) / (t / 2) =
          ((|v| + 2 * (A + B)) / t) * |v| by ring]
        have h2 : (|v| + 2 * (A + B)) / t ≤ c / 4 :=
          (div_le_div_of_nonneg_right (by linarith [show R = Real.sqrt t / 3 from rfl])
            ht_pos.le).trans hR_c4
        nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg v)]
      exact (mul_le_mul_of_nonneg_right hH (by positivity)).trans_eq (by
        simp only [g₂, Real.exp_add]
        rw [mul_assoc, mul_left_comm (Real.exp ((1 / 4 : ℝ) * c * |v|)), ← Real.exp_add]
        congr 3; ring))
    (fun v _ hv3 ↦ (hG v).2 hv3) (fun v _ ↦ (hG v).1)
  have hp1 : ∫ r : ℝ in Ioc 0 (A / π), g₁ r = (12 / 5 : ℝ) * (A / π) * Real.exp δ1 := by
    simp only [g₁, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by positivity : (0 : ℝ) ≤ A / π), sub_zero]; ring
  have hp2 : ∫ r : ℝ in Ioc (A / π) R, g₂ r ≤ 4 * Real.exp (δ0 - 3 / 4) :=
    (integral_Ioc_exp_tail_le hc_pos (by positivity : (0 : ℝ) ≤ A / π)
      (by positivity)).trans_eq (by
      rw [show -(3 / 4 : ℝ) * c * (A / π) = -(3 / 4 : ℝ) by
        simp only [c]; field_simp [(by linarith : A ≠ 0), Real.pi_pos.ne'], mul_assoc,
        ← Real.exp_add, sub_eq_add_neg])
  refine hsplit.trans ?_; rw [mul_comm y a]
  have hcomb : (1 / π) * ((∫ r : ℝ in Ioc 0 (A / π), g₁ r) + (∫ r : ℝ in Ioc (A / π) R, g₂ r) +
      4 * Real.exp (B / 2 + 1) * Real.exp (-(3 / 4 : ℝ) * c * R) +
      4 * Real.exp (B / 2 + 5) * Real.exp (-(3 / 4 : ℝ) * c * (t / 2))) ≤
      (1 / π) * ((12 / 5 : ℝ) * (A / π) * Real.exp δ1 + 4 * Real.exp (δ0 - 3 / 4) +
        4 * Real.exp (B / 2 + 1) * Real.exp (-(3 / 4 : ℝ) * c * R) +
        4 * Real.exp (B / 2 + 5) * Real.exp (-(3 / 4 : ℝ) * c * (t / 2))) :=
    mul_le_mul_of_nonneg_left (by linarith only [hp1, hp2]) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (hcomb.trans_eq (by rw [horizTailConst]; simp only [c, R, δ0, δ1]; ring)) (Real.exp_pos _).le

/-! ### 5. Functional-equation prefactor approximation and polar-term bound -/

/-- Explicit Stirling approximation for the functional-equation prefactor
`conj (Gammaℝ (1 - conj s)) / Gammaℝ s` on `0 ≤ σ ≤ B` and `t ≥ max (4 * B) C_χ(B)`. -/
theorem norm_chi_sub_main_le {B σ t : ℝ} (hB : 1 ≤ B) (hσ_lo : 0 ≤ σ) (hσ_hi : σ ≤ B)
    (htB : 4 * B ≤ t) (htC : 36 + (5 / 2 : ℝ) * B ^ 2 + (3 / 2 : ℝ) * B ≤ t) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * I; let X : ℝ := Real.sqrt (t / (2 * π))
    let C : ℝ := 36 + (5 / 2 : ℝ) * B ^ 2 + (3 / 2 : ℝ) * B
    ‖starRingEnd ℂ (Gammaℝ (1 - starRingEnd ℂ s)) / Gammaℝ s -
      ((X ^ (1 - 2 * σ) : ℝ) : ℂ) *
        Complex.exp (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ))‖ ≤
      (C / t + (3 / 2 : ℝ) * (C / t) ^ 2) * X ^ (1 - 2 * σ) := by
  intro s X C; have ht_pos : 0 < t := by nlinarith [hB, htB]
  have hX_pos : 0 < X := Real.sqrt_pos.mpr (by positivity)
  set u₀ : ℂ := ((t / 2 : ℝ) : ℂ) * I; set p₁ : ℂ := (((1 - σ) / 2 : ℝ) : ℂ)
  set p₂ : ℂ := ((σ / 2 : ℝ) : ℂ); set u₁ : ℂ := (1 - starRingEnd ℂ s) / 2; set u₂ : ℂ := s / 2
  have hu₁_eq : u₁ = p₁ + u₀ := by apply Complex.ext <;> simp [u₁, u₀, p₁, s]
  have hu₂_eq : u₂ = p₂ + u₀ := by apply Complex.ext <;> simp [u₂, u₀, p₂, s]
  have hu₁_mem : u₁ ∈ Complex.slitPlane := Or.inr (by rw [hu₁_eq]; simp [p₁, u₀]; linarith)
  have hu₂_mem : u₂ ∈ Complex.slitPlane := Or.inr (by rw [hu₂_eq]; simp [p₂, u₀]; linarith)
  have hπ_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hΓ_exp : ∀ z u : ℂ, u = z / 2 → u ∈ Complex.slitPlane →
      Gammaℝ z = Complex.exp (-u * (Real.log π : ℂ) + TauCeti.logGamma u) := fun z u hu hm ↦ by
    rw [Gammaℝ_def, show -z / 2 = -u by rw [hu]; ring, Complex.cpow_def_of_ne_zero hπ_ne,
      ← Complex.ofReal_log Real.pi_pos.le, ← hu, ← TauCeti.exp_logGamma hm, ← Complex.exp_add]
    congr 1; ring
  set E₁ : ℂ := TauCeti.logGamma u₁ - stirlingMain u₁
  set E₂ : ℂ := TauCeti.logGamma u₂ - stirlingMain u₂
  set D₁ : ℂ := stirlingMain (u₀ + p₁) - stirlingMain u₀ - p₁ * Complex.log u₀
  set D₂ : ℂ := stirlingMain (u₀ + p₂) - stirlingMain u₀ - p₂ * Complex.log u₀
  set E : ℂ := starRingEnd ℂ E₁ - E₂ + starRingEnd ℂ D₁ - D₂
  have hexp_ratio : starRingEnd ℂ (Gammaℝ (1 - starRingEnd ℂ s)) / Gammaℝ s =
      ((X ^ (1 - 2 * σ) : ℝ) : ℂ) *
        Complex.exp (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ)) * Complex.exp E := by
    rw [hΓ_exp (1 - starRingEnd ℂ s) u₁ rfl hu₁_mem, hΓ_exp s u₂ rfl hu₂_mem, ← Complex.exp_conj,
      ← Complex.exp_sub, show ((X ^ (1 - 2 * σ) : ℝ) : ℂ) =
        Complex.exp (((1 - 2 * σ) * Real.log X : ℝ) : ℂ) by
          rw [Real.rpow_def_of_pos hX_pos]; push_cast; congr 1; ring,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; have hlog_X : Real.log X = (1 / 2 : ℝ) * (Real.log (t / 2) - Real.log π) := by
      rw [show X = Real.sqrt ((t / 2) / π) by simp only [X]; ring_nf,
        Real.log_sqrt (by positivity), Real.log_div (half_pos ht_pos).ne' Real.pi_pos.ne']; ring
    have htheta : ExplicitPrimeAbundancy.thetaMain t =
        (t / 2) * (Real.log (t / 2) - Real.log π) - t / 2 - π / 8 := by
      rw [ExplicitPrimeAbundancy.thetaMain_eq, show t / (2 * π) = (t / 2) / π by ring,
        Real.log_div (half_pos ht_pos).ne' Real.pi_pos.ne']
    rw [show TauCeti.logGamma u₁ = E₁ + D₁ + stirlingMain u₀ + p₁ * Complex.log u₀ by
          simp only [E₁, D₁, show u₁ = u₀ + p₁ by rw [hu₁_eq]; ring]; ring,
      show TauCeti.logGamma u₂ = E₂ + D₂ + stirlingMain u₀ + p₂ * Complex.log u₀ by
        simp only [E₂, D₂, show u₂ = u₀ + p₂ by rw [hu₂_eq]; ring]; ring]
    have hsub_main :
        starRingEnd ℂ (-u₁ * (Real.log π : ℂ) + stirlingMain u₀ + p₁ * Complex.log u₀) -
          (-u₂ * (Real.log π : ℂ) + (stirlingMain u₀ + p₂ * Complex.log u₀)) =
        (((1 - 2 * σ) * Real.log X : ℝ) : ℂ) +
          (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ)) := by
      rw [hu₁_eq, hu₂_eq, stirlingMain, log_ofReal_mul_I (half_pos ht_pos), hlog_X, htheta]
      simp only [u₀, p₁, p₂, map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I]
      apply Complex.ext <;> simp <;> ring
    rw [← hsub_main]; simp only [map_add, E]; ring
  have hD_bd : ∀ p : ℂ, ‖p‖ ≤ B / 2 →
      ‖stirlingMain (u₀ + p) - stirlingMain u₀ - p * Complex.log u₀‖ ≤
        ((11 / 6 : ℝ) * (B / 2) ^ 2 + (7 / 12 : ℝ) * (B / 2)) / (t / 2) := fun p hp ↦ by
    refine (norm_stirlingMain_shift_diff_le ht_pos (by linarith [hp, htB])).trans
      (div_le_div_of_nonneg_right ?_ (half_pos ht_pos).le)
    have hsq := pow_le_pow_left₀ (norm_nonneg p) hp 2; linarith only [hp, hsq]
  have hD₁ := hD_bd p₁ (by
    simp only [p₁, Complex.norm_real, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) two_pos.le)
  have hD₂ := hD_bd p₂ (by
    simp only [p₂, Complex.norm_real, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) two_pos.le)
  have hE₁ : ‖E₁‖ ≤ 32 / t := by
    have ⟨harg₁, _⟩ := sector_arg_le_two_pi_div_three (by linarith : -B ≤ 1 - σ) htB ht_pos
    rw [show (((1 - σ) / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I = u₁ by rw [hu₁_eq]] at harg₁
    have hu₁_norm : t / 2 ≤ ‖u₁‖ := by
      have h := Complex.abs_im_le_norm u₁
      rwa [show u₁.im = t / 2 by rw [hu₁_eq]; simp [p₁, u₀], abs_of_pos (half_pos ht_pos)] at h
    refine (norm_stirling_sector_le harg₁ (Complex.slitPlane_ne_zero hu₁_mem)).trans ?_
    rw [div_le_div_iff₀ (by linarith) ht_pos]; linarith
  have hE₂ : ‖E₂‖ ≤ 4 / t := by
    have hu₂_norm : t / 2 ≤ ‖u₂‖ := by
      have h := Complex.abs_im_le_norm u₂
      rwa [show u₂.im = t / 2 by rw [hu₂_eq]; simp [p₂, u₀], abs_of_pos (half_pos ht_pos)] at h
    refine (norm_stirling_half_plane_le (by rw [hu₂_eq]; simp [p₂, u₀]; linarith)
      (Complex.slitPlane_ne_zero hu₂_mem)).trans ?_
    rw [div_le_div_iff₀ (by linarith) ht_pos]; linarith
  have hE_norm : ‖E‖ ≤ C / t := by
    have htri : ‖E‖ ≤ ‖E₁‖ + ‖E₂‖ + ‖D₁‖ + ‖D₂‖ := by
      simp only [E]; have h1 := norm_sub_le (starRingEnd ℂ E₁ - E₂ + starRingEnd ℂ D₁) D₂
      have h2 := norm_add_le (starRingEnd ℂ E₁ - E₂) (starRingEnd ℂ D₁)
      have h3 := norm_sub_le (starRingEnd ℂ E₁) E₂; rw [Complex.norm_conj] at h2 h3
      linarith only [h1, h2, h3]
    have hC_ge : 32 / t + 4 / t + ((11 / 6 : ℝ) * (B / 2) ^ 2 + (7 / 12 : ℝ) * (B / 2)) / (t / 2) +
        ((11 / 6 : ℝ) * (B / 2) ^ 2 + (7 / 12 : ℝ) * (B / 2)) / (t / 2) ≤ C / t := by
      rw [add_assoc (32 / t + 4 / t),
        show ((11 / 6 : ℝ) * (B / 2) ^ 2 + (7 / 12 : ℝ) * (B / 2)) / (t / 2) +
          ((11 / 6 : ℝ) * (B / 2) ^ 2 + (7 / 12 : ℝ) * (B / 2)) / (t / 2) =
          ((11 / 6 : ℝ) * B ^ 2 + (7 / 6 : ℝ) * B) / t by ring, ← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ ht_pos.le; simp only [C]; nlinarith [sq_nonneg B, hB]
    linarith only [htri, hE₁, hE₂, hD₁, hD₂, hC_ge]
  have hE_exp : ‖Complex.exp E - 1‖ ≤ C / t + (3 / 2 : ℝ) * (C / t) ^ 2 := by
    have htri : ‖Complex.exp E - 1‖ ≤ ‖E‖ + ‖Complex.exp E - 1 - E‖ := by
      have h := norm_add_le E (Complex.exp E - 1 - E); simpa using h
    have hexp : Real.exp (max 0 E.re) ≤ 3 :=
      (Real.exp_le_exp.mpr (max_le zero_le_one ((Complex.re_le_norm E).trans
        (hE_norm.trans ((div_le_one ht_pos).mpr htC))))).trans (by linarith [Real.exp_one_lt_d9])
    have hquad : ‖Complex.exp E - 1 - E‖ ≤ (3 / 2 : ℝ) * (C / t) ^ 2 :=
      (ExplicitPrimeAbundancy.norm_exp_sub_one_sub_le E).trans (by
        have hsq := pow_le_pow_left₀ (norm_nonneg E) hE_norm 2
        calc _ ≤ (1 / 2) * (C / t) ^ 2 * 3 := by gcongr
          _ = (3 / 2 : ℝ) * (C / t) ^ 2 := by ring)
    linarith only [htri, hE_norm, hquad]
  rw [hexp_ratio, show ((X ^ (1 - 2 * σ) : ℝ) : ℂ) *
      Complex.exp (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ)) * Complex.exp E -
    ((X ^ (1 - 2 * σ) : ℝ) : ℂ) *
      Complex.exp (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ)) =
    ((X ^ (1 - 2 * σ) : ℝ) : ℂ) *
      Complex.exp (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ)) *
      (Complex.exp E - 1) by ring, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hX_pos _).le,
    show ‖Complex.exp (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ))‖ = 1 by
      rw [Complex.norm_exp]; simp, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right hE_exp (Real.rpow_pos_of_pos hX_pos _).le

/-- Polar-term bound `‖(expRatKernel A (-s) - expRatKernel A (1 - s)) / Gammaℝ s‖` along
horizontal lines `t ≥ max (4 * B) (max 32 (A / π))`. -/
theorem norm_horiz_polar_le {B A σ t : ℝ} (hB : 1 ≤ B) (hA : 1 ≤ A)
    (hσ_lo : -B ≤ σ) (hσ_hi : σ ≤ B) (htB : 4 * B ≤ t) (ht32 : 32 ≤ t) (htA : A / π ≤ t) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * I
    ‖(ExplicitPrimeAbundancy.expRatKernel A (-s) -
        ExplicitPrimeAbundancy.expRatKernel A (1 - s)) / Gammaℝ s‖ ≤
      (6 * π / A) * π ^ (B / 2) * Real.exp (2 * B + 1) * t ^ ((B + 1) / 2) *
        Real.exp (-(π / A) * t) := by
  intro s; have hc_pos : 0 < π / A := div_pos Real.pi_pos (by linarith)
  have hct1 : 1 ≤ (π / A) * t :=
    (show (π / A) * (A / π) = 1 by field_simp [(by linarith : A ≠ 0), Real.pi_pos.ne']) ▸
      mul_le_mul_of_nonneg_left htA hc_pos.le
  have hbound_w : ∀ x : ℝ, ‖ExplicitPrimeAbundancy.expRatKernel A ((x : ℂ) - (t : ℂ) * I)‖ ≤
        3 * (π / A) * Real.exp (-(π / 4) * t) * Real.exp (-(π / A) * t) := fun x ↦ by
    rw [ExplicitPrimeAbundancy.expRatKernel_eq, norm_mul, ExplicitPrimeAbundancy.ratKernel_eq,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      show ‖Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * ((x : ℂ) - (t : ℂ) * I))‖ =
          Real.exp (-(π / 4) * t) by
        rw [Complex.norm_exp]; congr 1
        simp only [neg_mul, mul_sub, sub_re, mul_re, I_re, zero_mul, ofReal_re, I_im,
          ofReal_im, mul_zero, sub_self, one_mul, zero_sub, neg_neg, mul_im, zero_add, neg_re]
        ring]
    have hsin_lo : Real.sinh ((π / A) * t) ≤
        ‖Complex.sin (((π / A : ℝ) : ℂ) * ((x : ℂ) - (t : ℂ) * I))‖ := by
      rw [show (((π / A : ℝ) : ℂ) * ((x : ℂ) - (t : ℂ) * I)) =
          (((π / A) * x : ℝ) : ℂ) + ((-(π / A) * t : ℝ) : ℂ) * I by push_cast; ring,
        ← show |-(π / A) * t| = (π / A) * t by
          rw [abs_of_nonpos (by nlinarith [hc_pos, hct1])]; ring,
        ← ExplicitPrimeAbundancy.abs_sinh_eq_sinh_abs]
      exact ExplicitPrimeAbundancy.abs_sinh_le_norm_sin_add_mul_I _ _
    have hinv : ‖Complex.sin (((π / A : ℝ) : ℂ) * ((x : ℂ) - (t : ℂ) * I))‖⁻¹ ≤
        3 * Real.exp (-(π / A) * t) :=
      (inv_anti₀ (Real.sinh_pos_iff.mpr (by linarith)) hsin_lo).trans
        ((ExplicitPrimeAbundancy.inv_sinh_le_three_exp_neg hct1).trans_eq (by ring_nf))
    rw [div_eq_mul_inv (π / A)]
    calc _ ≤ (π / A) * (3 * Real.exp (-(π / A) * t)) * Real.exp (-(π / 4) * t) := by gcongr
      _ = 3 * (π / A) * Real.exp (-(π / 4) * t) * Real.exp (-(π / A) * t) := by ring
  have hnum : ‖ExplicitPrimeAbundancy.expRatKernel A (-s) -
      ExplicitPrimeAbundancy.expRatKernel A (1 - s)‖ ≤
      (6 * π / A) * Real.exp (-(π / 4) * t) * Real.exp (-(π / A) * t) := by
    rw [show -s = ((-σ : ℝ) : ℂ) - (t : ℂ) * I by simp [s]; ring,
      show 1 - s = (((1 - σ : ℝ) : ℂ) - (t : ℂ) * I) by simp [s]; ring]
    exact (norm_sub_le _ _).trans
      ((add_le_add (hbound_w (-σ)) (hbound_w (1 - σ))).trans_eq (by ring))
  rw [norm_div, div_eq_mul_inv]
  refine (mul_le_mul hnum
    (inv_anti₀ (by positivity) (norm_Gammaℝ_horiz_ge hB hσ_lo hσ_hi htB ht32))
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_inv, mul_inv, mul_inv,
    show (π ^ (-B / 2))⁻¹ = π ^ (B / 2) by rw [neg_div, Real.rpow_neg Real.pi_pos.le, inv_inv],
    show (t ^ (-(B + 1) / 2))⁻¹ = t ^ ((B + 1) / 2) by
      rw [neg_div, Real.rpow_neg (by linarith : 0 ≤ t), inv_inv],
    show (Real.exp (-(2 * B + 1)))⁻¹ = Real.exp (2 * B + 1) by rw [Real.exp_neg, inv_inv]]
  field_simp [(Real.exp_pos (-(π / 4) * t)).ne']

end
end PaperLib.NumberTheory.RiemannZeta
