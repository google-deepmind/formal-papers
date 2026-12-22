/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.EulerMaclaurinZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.MellinCosh
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.GammaRatioAfe

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Mellin–Barnes Contour Shift for Hardy's $Z$-Function

This module performs the vertical contour shift from $\mathrm{Re}\,w = 0$ to
$\mathrm{Re}\,w = \pm 1$ for the Mellin–Barnes integrand
$$H(w) = \Lambda(s + w)\,e^{-i\pi w / 4}\,\frac{\pi / 4}{\sin(\pi w / 4)},
  \qquad s = \tfrac{1}{2} + it,$$
bounding the polar contributions at $w \in \{1 - s, -s\}$ for $t \ge 1$ and the horizontal
edges on $[-1, 1] \times \{\pm R\}$ as $R \to \infty$, establishing the shifted line-integral
formula for all $t \in \mathbb{R}$, and expanding it term-by-term into a Mellin–Dirichlet series
for $t > 0$ (all under standard Lean axioms).

## Main results

- `PaperLib.NumberTheory.ApproxFunctionalEq.afeKernel` and
  `PaperLib.NumberTheory.ApproxFunctionalEq.afeKernel_def`: the contour kernel
  $K(w) = e^{-i\pi w / 4}\,\mathrm{mellinKernel4}(w)$.
- `PaperLib.NumberTheory.ApproxFunctionalEq.afeKernel_neg_conj`: conjugate anti-symmetry
  $K(-\overline{w}) = -\overline{K(w)}$ for all $w \in \mathbb{C}$.
- `PaperLib.NumberTheory.ApproxFunctionalEq.sin_pi_div_four_ne_zero_of_abs_re_lt_two`:
  nonvanishing of $\sin(\pi w / 4)$ on $|\mathrm{Re}\,w| < 2$ away from $w = 0$.
- `PaperLib.NumberTheory.ApproxFunctionalEq.norm_pole_term_le`: explicit exponential decay bound
  $|2\,\mathrm{Re}\,K(1 - s)| / \|\Gamma_{\mathbb{R}}(s)\| \le 2\pi t\,e^{-\pi t / 4}$ for
  $t \ge 1$.
- `PaperLib.NumberTheory.ApproxFunctionalEq.hardyZ_add_pole_eq_integral`: shifted vertical-line
  integral representation of $Z(t) + 2\,\mathrm{Re}\,K(1 - s) / \|\Gamma_{\mathbb{R}}(s)\|$ for
  every $t \in \mathbb{R}$.
- `PaperLib.NumberTheory.ApproxFunctionalEq.hardyZ_add_pole_eq_tsum`: exact term-by-term
  Mellin–Dirichlet expansion of $Z(t) + 2\,\mathrm{Re}\,K(1 - s) / \|\Gamma_{\mathbb{R}}(s)\|$
  for every $t > 0$.

## References

- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Cambridge Univ. Press,
  2006, DOI: `10.1017/cbo9780511618314`.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Amer. Math. Soc.,
  2015, DOI: `10.1090/gsm/163`.
- A. M. Odlyzko and A. Schönhage, *Fast Algorithms for Multiple Evaluations of the Riemann Zeta
  Function*, Trans. Amer. Math. Soc. (1988), DOI: `10.1090/s0002-9947-1988-0961614-2`.
- A. M. Turing, *Some Calculations of the Riemann Zeta-Function*, Proc. London Math. Soc. (1953),
  DOI: `10.1112/plms/s3-3.1.99`.
-/

public section

open Complex Real Filter Topology MeasureTheory Nat.ExplicitPrimeAbundancy
open scoped ComplexConjugate

namespace PaperLib.NumberTheory.ApproxFunctionalEq

/-! ### Contour Kernel, Pole Bounds, and Strip Estimates -/

/-- Mellin–Barnes contour kernel $K(w) = e^{-i\pi w / 4}\,\mathrm{mellinKernel4}(w)$. -/
@[expose] noncomputable def afeKernel (w : ℂ) : ℂ :=
  Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ) * w) * mellinKernel4 w

/-- Definitional equation for `afeKernel`. -/
theorem afeKernel_def (w : ℂ) :
    afeKernel w = Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ) * w) * mellinKernel4 w := rfl

/-- Conjugate anti-symmetry $K(-\bar w) = -\overline{K(w)}$. -/
theorem afeKernel_neg_conj (w : ℂ) :
    afeKernel (-conj w) = -conj (afeKernel w) := by
  simp only [afeKernel_def, mellinKernel4_def, map_mul, map_div₀, Complex.conj_ofReal,
    ← Complex.exp_conj, ← Complex.sin_conj, map_neg, Complex.conj_I]
  have h1 : -I * ((Real.pi / 4 : ℝ) : ℂ) * -conj w =
      -(-I) * ((Real.pi / 4 : ℝ) : ℂ) * conj w := by ring
  have h2 : ((Real.pi / 4 : ℝ) : ℂ) * -conj w = -(((Real.pi / 4 : ℝ) : ℂ) * conj w) := by ring
  rw [h1, h2, Complex.sin_neg]
  ring

/-- Nonvanishing of $\sin(\pi w / 4)$ on $|\mathrm{Re}\,w| < 2$ away from $w = 0$. -/
theorem sin_pi_div_four_ne_zero_of_abs_re_lt_two {w : ℂ} (hre : |w.re| < 2) (hw : w ≠ 0) :
    Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * w) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
  have hre_eq := congrArg Complex.re hk
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero] at hre_eq
  have hk4 : (k : ℝ) * 4 = w.re := by nlinarith [Real.pi_pos]
  have hk_abs : |(k : ℝ)| < 1 := by
    have h1 : |(k : ℝ) * 4| = |(k : ℝ)| * 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [hk4 ▸ hre]
  have hk_lt := abs_lt.mp hk_abs
  have hk_gt : (-1 : ℤ) < k := by exact_mod_cast hk_lt.1
  have hk_le : k < (1 : ℤ) := by exact_mod_cast hk_lt.2
  have hk0 : k = 0 := by omega
  have hw0 : ((Real.pi / 4 : ℝ) : ℂ) * w = 0 := by simpa [hk0] using hk.symm
  have hne : ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact hw ((_root_.mul_eq_zero.mp hw0).resolve_left hne)

private lemma exp_div_four_le_sinh {u : ℝ} (hu : 1 / 2 ≤ u) :
    Real.exp u / 4 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  have h2u : 2 ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hneg : Real.exp (-u) ≤ Real.exp u / 2 := by
    rw [Real.exp_neg, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), inv_mul_eq_div,
      div_le_iff₀ (Real.exp_pos u), ← Real.exp_add]
    have : u + u = 2 * u := by ring
    rw [this]; linarith
  linarith

private lemma norm_afeKernel_le_pi_of_im_ge_two {x y : ℝ} (hy : 2 ≤ |y|) :
    ‖afeKernel ((x : ℂ) + (y : ℂ) * I)‖ ≤ Real.pi := by
  rw [afeKernel_def, mellinKernel4_def, norm_mul, norm_div, Complex.norm_exp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
  have hre : (-I * ((Real.pi / 4 : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re = (Real.pi / 4) * y := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have hu : 1 / 2 ≤ Real.pi / 4 * |y| := by nlinarith [Real.pi_gt_three]
  have hsin_eq : ((Real.pi / 4 : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) =
      ((Real.pi / 4 * x : ℝ) : ℂ) + ((Real.pi / 4 * y : ℝ) : ℂ) * I := by
    push_cast; ring
  have hsin_ge : Real.exp (Real.pi / 4 * |y|) / 4 ≤
      ‖Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ := by
    rw [hsin_eq]
    calc Real.exp (Real.pi / 4 * |y|) / 4
        ≤ Real.sinh (Real.pi / 4 * |y|) := exp_div_four_le_sinh hu
      _ = |Real.sinh (Real.pi / 4 * y)| := by
          rw [Real.abs_sinh, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
      _ ≤ ‖Complex.sin (((Real.pi / 4 * x : ℝ) : ℂ) + ((Real.pi / 4 * y : ℝ) : ℂ) * I)‖ :=
          abs_sinh_le_norm_sin _ _
  have hexp_le : Real.exp (Real.pi / 4 * y) ≤ Real.exp (Real.pi / 4 * |y|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self y) (by positivity))
  calc Real.exp (Real.pi / 4 * y) *
          (Real.pi / 4 / ‖Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖)
      ≤ Real.exp (Real.pi / 4 * |y|) *
          (Real.pi / 4 / (Real.exp (Real.pi / 4 * |y|) / 4)) := by
        exact mul_le_mul hexp_le
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hsin_ge)
          (by positivity) (Real.exp_pos _).le
    _ = Real.pi := by field_simp [(Real.exp_pos _).ne']

/-- Explicit exponential bound on the polar contribution at $w \in \{1 - s, -s\}$ for
$t \ge 1$. -/
theorem norm_pole_term_le {t : ℝ} (ht : 1 ≤ t) :
    |2 * (afeKernel (1 - ((1 / 2 : ℂ) + (t : ℂ) * I))).re| /
        ‖Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      2 * Real.pi * t * Real.exp (-(Real.pi / 4) * t) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hw_eq : 1 - s = ((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
    dsimp [s]; push_cast; ring
  have hK_le : ‖afeKernel (1 - s)‖ ≤ Real.pi * Real.exp (-(Real.pi / 2) * t) := by
    rw [hw_eq, afeKernel_def, mellinKernel4_def, norm_mul, norm_div, Complex.norm_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
    have hre : (-I * ((Real.pi / 4 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)).re =
        -(Real.pi / 4) * t := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have hu : 1 / 2 ≤ Real.pi / 4 * t := by nlinarith [Real.pi_gt_three]
    have hsin_eq : ((Real.pi / 4 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) =
        ((Real.pi / 8 : ℝ) : ℂ) + ((-(Real.pi / 4 * t) : ℝ) : ℂ) * I := by
      push_cast; ring
    have hsin_ge : Real.exp (Real.pi / 4 * t) / 4 ≤
        ‖Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I))‖ := by
      rw [hsin_eq]
      calc Real.exp (Real.pi / 4 * t) / 4
          ≤ Real.sinh (Real.pi / 4 * t) := exp_div_four_le_sinh hu
        _ = |Real.sinh (-(Real.pi / 4 * t))| := by
            rw [Real.sinh_neg, abs_neg,
              abs_of_pos (Real.sinh_pos_iff.mpr (by positivity))]
        _ ≤ _ := abs_sinh_le_norm_sin _ _
    calc Real.exp (-(Real.pi / 4) * t) * (Real.pi / 4 / ‖Complex.sin _‖)
        ≤ Real.exp (-(Real.pi / 4) * t) * (Real.pi / 4 / (Real.exp (Real.pi / 4 * t) / 4)) := by
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hsin_ge)
            (Real.exp_pos _).le
      _ = Real.pi * Real.exp (-(Real.pi / 2) * t) := by
          rw [show -(Real.pi / 2) * t = -(Real.pi / 4) * t - Real.pi / 4 * t by ring,
            Real.exp_sub]
          field_simp [(Real.exp_pos _).ne']
  have hGR_ge : t⁻¹ * Real.exp (-(Real.pi / 4) * t) ≤ ‖Complex.Gammaℝ s‖ := by
    set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℝ) * I
    have hz_eq : s / 2 = z := by simp only [s, z, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
    have hz_re : z.re = 1 / 4 := by simp [z]
    have hz_im : z.im = t / 2 := by simp [z]
    have hz_pos : 0 < z.re := by linarith
    have hz_slit : z ∈ Complex.slitPlane := Or.inl hz_pos
    have hGR_norm : ‖Complex.Gammaℝ s‖ =
        Real.exp ((TauCeti.logGamma z).re - (1 / 4 : ℝ) * Real.log Real.pi) := by
      rw [Complex.Gammaℝ_def, hz_eq, ← TauCeti.exp_logGamma hz_slit,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
        ← Complex.ofReal_log Real.pi_pos.le, ← Complex.exp_add, Complex.norm_exp]
      congr 1
      have : -s / 2 = -z := by rw [neg_div, hz_eq]
      rw [this]
      simp [z, Complex.mul_re]; ring
    have hst := norm_logGamma_sub_asymp_le_of_re_pos hz_pos
    have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm _).trans hst)).1
    have hre_asymp :
        ((z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * z)⁻¹).re =
          -(1 / 4 : ℝ) * Real.log ‖z‖ - (t / 2) * Complex.arg z - 1 / 4 +
            Real.log (2 * Real.pi) / 2 + ((12 * z)⁻¹).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.div_ofNat_re, Complex.one_re, Complex.log_re, Complex.log_im, Complex.sub_im,
        Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero, hz_re, hz_im]
      ring
    simp only [Complex.sub_re] at hre_diff
    rw [hre_asymp] at hre_diff
    have harg_lt : Complex.arg z < Real.pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)
    have h12_nn : 0 ≤ ((12 * z)⁻¹).re := by
      rw [Complex.inv_re]
      have hre12 : (12 * z).re = 3 := by simp [z]; norm_num
      rw [hre12]
      exact div_nonneg (by norm_num) (Complex.normSq_nonneg _)
    have hz_sq : ‖z‖ ^ 2 = (1 / 4 : ℝ) ^ 2 + (t / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
    have hsq_lo : 5 / 16 ≤ ‖z‖ ^ 2 := by nlinarith only [hz_sq, ht]
    have hnorm_le : ‖z‖ ≤ t := by nlinarith only [hz_sq, ht, norm_nonneg z]
    have hz_ne0 : z ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [z] at this
    have hlog_z : Real.log ‖z‖ ≤ Real.log t :=
      Real.log_le_log (norm_pos_iff.mpr hz_ne0) hnorm_le
    have hlog_t_nn : 0 ≤ Real.log t := Real.log_nonneg ht
    have h25 : 1 / (25 * ‖z‖ ^ 2) ≤ 16 / 125 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hsq_lo]
    have hlog_4pi : (1 / 2 : ℝ) ≤
        Real.log (2 * Real.pi) / 2 - (1 / 4 : ℝ) * Real.log Real.pi := by
      have h1 : Real.log (2 * Real.pi) / 2 - (1 / 4 : ℝ) * Real.log Real.pi =
          (1 / 4 : ℝ) * Real.log (4 * Real.pi) := by
        rw [Real.log_mul (by norm_num) Real.pi_pos.ne',
          Real.log_mul (by norm_num) Real.pi_pos.ne',
          show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      rw [h1]
      have h2 : (2 : ℝ) ≤ Real.log (4 * Real.pi) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have he := Real.exp_one_lt_d9
        have hexp2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [hexp2]; nlinarith [Real.pi_gt_three, Real.exp_pos 1]
      linarith
    have harg_mul : (t / 2) * Complex.arg z ≤ (Real.pi / 4) * t := by nlinarith only [ht, harg_lt]
    have hre_ge : -Real.log t - (Real.pi / 4) * t ≤
        (TauCeti.logGamma z).re - (1 / 4 : ℝ) * Real.log Real.pi := by
      linarith only [hre_diff, harg_mul, h12_nn, hlog_z, hlog_t_nn, h25, hlog_4pi]
    rw [hGR_norm, show t⁻¹ * Real.exp (-(Real.pi / 4) * t) =
        Real.exp (-Real.log t - (Real.pi / 4) * t) by
      rw [show -Real.log t - (Real.pi / 4) * t = -Real.log t + -(Real.pi / 4) * t by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log (by linarith)]]
    exact Real.exp_le_exp.mpr hre_ge
  have hnum : |2 * (afeKernel (1 - s)).re| ≤ 2 * Real.pi * Real.exp (-(Real.pi / 2) * t) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ((mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hK_le)
      (by norm_num))).trans_eq (by ring)
  calc |2 * (afeKernel (1 - s)).re| / ‖Complex.Gammaℝ s‖
      ≤ (2 * Real.pi * Real.exp (-(Real.pi / 2) * t)) /
          (t⁻¹ * Real.exp (-(Real.pi / 4) * t)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hGR_ge
    _ = 2 * Real.pi * t * Real.exp (-(Real.pi / 4) * t) := by
        rw [show -(Real.pi / 2) * t = -(Real.pi / 4) * t + -(Real.pi / 4) * t by ring,
          Real.exp_add]
        field_simp [(Real.exp_pos _).ne', (by linarith : t ≠ 0)]

private lemma norm_riemannZeta_strip_le {z : ℂ} (hlo : (1 / 2 : ℝ) ≤ z.re)
    (hhi : z.re ≤ 3 / 2) (him : 2 ≤ |z.im|) :
    ‖riemannZeta z‖ ≤ 2 * (|z.im| + 7) ^ 5 := by
  have hz_pos : 0 < z.re := by linarith
  have hz_ne1 : z ≠ 1 := fun h0 ↦ by
    have : z.im = 0 := by rw [h0]; simp
    rw [this, abs_zero] at him; linarith
  have hnorm_z : ‖z‖ ≤ |z.im| + 2 := by
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |z.im| + 2 := by rw [abs_of_pos hz_pos]; linarith
  have hsub_ge : (2 : ℝ) ≤ ‖z - 1‖ := by
    have h1 := Complex.abs_im_le_norm (z - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    exact him.trans h1
  set M : ℝ := |z.im| + 7
  have hM_ge9 : (9 : ℝ) ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hzk : ∀ k : ℕ, k ≤ 4 → ‖z + (k : ℂ)‖ ≤ M := by
    intro k hk
    calc ‖z + (k : ℂ)‖ ≤ ‖z‖ + ‖(k : ℂ)‖ := norm_add_le _ _
      _ ≤ (|z.im| + 2) + (k : ℝ) := by simp; linarith
      _ ≤ M := by
        have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
        dsimp [M]; linarith
  have hrem := norm_riemannZeta_sub_zetaEM3_le (N := 1) le_rfl hz_pos hz_ne1
  have hrem_le : ‖riemannZeta z - zetaEM3 1 z‖ ≤ M ^ 5 := by
    refine hrem.trans ?_
    rw [Nat.cast_one, Real.one_rpow, mul_one]
    have hnum : ‖z‖ * ‖z + 1‖ * ‖z + 2‖ * ‖z + 3‖ * ‖z + 4‖ ≤ M ^ 5 := by
      have h0 : ‖z‖ ≤ M := by dsimp [M]; linarith
      have h1 : ‖z + 1‖ ≤ M := by simpa using hzk 1 (by omega)
      have h2 : ‖z + 2‖ ≤ M := by simpa using hzk 2 (by omega)
      have h3 : ‖z + 3‖ ≤ M := by simpa using hzk 3 (by omega)
      have h4 : ‖z + 4‖ ≤ M := by simpa using hzk 4 (by omega)
      calc ‖z‖ * ‖z + 1‖ * ‖z + 2‖ * ‖z + 3‖ * ‖z + 4‖
          ≤ M * M * M * M * M := by
            exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h0 h1 (norm_nonneg _) hM_pos.le)
              h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity))
              h4 (norm_nonneg _) (by positivity)
        _ = M ^ 5 := by ring
    calc ‖z‖ * ‖z + 1‖ * ‖z + 2‖ * ‖z + 3‖ * ‖z + 4‖ / (4000 * (z.re + 4))
        ≤ ‖z‖ * ‖z + 1‖ * ‖z + 2‖ * ‖z + 3‖ * ‖z + 4‖ :=
          _root_.div_le_self (by positivity) (by linarith)
      _ ≤ M ^ 5 := hnum
  have hmain_le : ‖zetaEM3 1 z‖ ≤ M ^ 5 := by
    rw [zetaEM3_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow, one_div,
      mul_one]
    have h1 : ‖(1 : ℂ) + (z - 1)⁻¹ - (1 / 2 : ℂ)‖ ≤ 1 := by
      have heq : (1 : ℂ) + (z - 1)⁻¹ - (1 / 2 : ℂ) = (1 / 2 : ℂ) + (z - 1)⁻¹ := by ring
      rw [heq]
      calc ‖(1 / 2 : ℂ) + (z - 1)⁻¹‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(z - 1)⁻¹‖ := norm_add_le _ _
        _ = 1 / 2 + ‖z - 1‖⁻¹ := by rw [norm_inv]; norm_num
        _ ≤ 1 / 2 + 1 / 2 := by
            have := inv_anti₀ (by positivity : (0 : ℝ) < 2) hsub_ge
            linarith
        _ = 1 := by norm_num
    have h2 : ‖z / 12‖ ≤ M := by
      rw [norm_div, Complex.norm_ofNat]
      have : ‖z‖ ≤ M := by dsimp [M]; linarith
      linarith
    have h3 : ‖z * (z + 1) * (z + 2) / 720‖ ≤ M ^ 3 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
      have h0 : ‖z‖ ≤ M := by dsimp [M]; linarith
      have ha : ‖z + 1‖ ≤ M := by simpa using hzk 1 (by omega)
      have hb : ‖z + 2‖ ≤ M := by simpa using hzk 2 (by omega)
      have hprod : ‖z‖ * ‖z + 1‖ * ‖z + 2‖ ≤ M ^ 3 := by
        calc ‖z‖ * ‖z + 1‖ * ‖z + 2‖
            ≤ M * M * M := mul_le_mul (mul_le_mul h0 ha (norm_nonneg _) hM_pos.le)
              hb (norm_nonneg _) (by positivity)
          _ = M ^ 3 := by ring
      calc ‖z‖ * ‖z + 1‖ * ‖z + 2‖ / 720
          ≤ ‖z‖ * ‖z + 1‖ * ‖z + 2‖ := _root_.div_le_self (by positivity) (by norm_num)
        _ ≤ M ^ 3 := hprod
    have htri : ‖(1 : ℂ) + (z - 1)⁻¹ - 1 / 2 + z / 12 - z * (z + 1) * (z + 2) / 720‖ ≤
        ‖(1 : ℂ) + (z - 1)⁻¹ - 1 / 2‖ + ‖z / 12‖ + ‖z * (z + 1) * (z + 2) / 720‖ := by
      have hA := norm_sub_le ((1 : ℂ) + (z - 1)⁻¹ - 1 / 2 + z / 12) (z * (z + 1) * (z + 2) / 720)
      have hB := norm_add_le ((1 : ℂ) + (z - 1)⁻¹ - 1 / 2) (z / 12)
      linarith only [hA, hB]
    have hM3 : 1 + M + M ^ 3 ≤ M ^ 5 := by
      have hM2 : M ^ 2 ≥ 81 := by nlinarith only [hM_ge9]
      nlinarith only [hM_ge9, hM2, pow_nonneg hM_pos.le 3]
    linarith only [htri, h1, h2, h3, hM3]
  have hsplit : riemannZeta z = (riemannZeta z - zetaEM3 1 z) + zetaEM3 1 z := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith only [hrem_le, hmain_le])

private lemma norm_completedRiemannZeta_strip_le {z : ℂ} (hlo : (1 / 2 : ℝ) ≤ z.re)
    (hhi : z.re ≤ 3 / 2) (him : 2 ≤ |z.im|) :
    ‖completedRiemannZeta z‖ ≤
      40 * (|z.im| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * |z.im|) := by
  have hz_ne0 : z ≠ 0 := fun h0 ↦ by
    have : z.im = 0 := by rw [h0]; simp
    rw [this, abs_zero] at him; linarith
  have hzeta_eq : completedRiemannZeta z = riemannZeta z * Complex.Gammaℝ z := by
    rw [riemannZeta_def_of_ne_zero hz_ne0,
      div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))]
  rw [hzeta_eq, norm_mul]
  have hζ := norm_riemannZeta_strip_le hlo hhi him
  have hGR : ‖Complex.Gammaℝ z‖ ≤ 20 * (|z.im| + 7) * Real.exp (-(Real.pi / 4) * |z.im|) := by
    have hz2_re : (z / 2).re = z.re / 2 := by simp
    have hz2_im : (z / 2).im = z.im / 2 := by simp
    have hz2_pos : 0 < (z / 2).re := by rw [hz2_re]; linarith
    have hz2_slit : z / 2 ∈ Complex.slitPlane := Or.inl hz2_pos
    have hnorm_eq : ‖Complex.Gammaℝ z‖ =
        Real.exp ((TauCeti.logGamma (z / 2)).re - (z.re / 2) * Real.log Real.pi) := by
      rw [Complex.Gammaℝ_def, ← TauCeti.exp_logGamma hz2_slit,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
        ← Complex.ofReal_log Real.pi_pos.le, ← Complex.exp_add, Complex.norm_exp]
      congr 1
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.div_ofNat_re, Complex.neg_re]
      ring
    have hup := re_logGamma_le_of_re_pos hz2_pos
    rw [hz2_re, hz2_im] at hup
    have hnorm_ge1 : (1 : ℝ) ≤ ‖z / 2‖ := by
      have := Complex.abs_im_le_norm (z / 2)
      rw [hz2_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith
    have hnorm_le : ‖z / 2‖ ≤ |z.im| + 7 := by
      calc ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
        _ ≤ (|z.re| + |z.im|) / 2 := by
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * I‖ := by rw [Complex.re_add_im]
              _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
              _ = |z.re| + |z.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |z.im| + 7 := by rw [abs_of_pos (by linarith)]; linarith
    have hlog_nn : 0 ≤ Real.log ‖z / 2‖ := Real.log_nonneg hnorm_ge1
    have hterm1 : (z.re / 2 - 1 / 2) * Real.log ‖z / 2‖ ≤ Real.log (|z.im| + 7) := by
      calc (z.re / 2 - 1 / 2) * Real.log ‖z / 2‖ ≤ 1 * Real.log ‖z / 2‖ :=
            mul_le_mul_of_nonneg_right (by linarith) hlog_nn
        _ = Real.log ‖z / 2‖ := one_mul _
        _ ≤ Real.log (|z.im| + 7) := Real.log_le_log (by linarith) hnorm_le
    have hpi_nn : 0 ≤ (z.re / 2) * Real.log Real.pi :=
      mul_nonneg (by linarith) (Real.log_nonneg (by linarith [Real.pi_gt_three]))
    have h12 : 1 / (12 * (z.re / 2)) ≤ 1 / 3 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have h25 : 1 / (25 * (z.re / 2) ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith) (by positivity)
    have habs_div : |z.im / 2| = |z.im| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs_div] at hup
    have hlog2pi : Real.log (2 * Real.pi) / 2 ≤ 1 := by
      have h1 : Real.log (2 * Real.pi) ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have he := Real.exp_one_gt_d9
        have hexp2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [hexp2]; nlinarith [Real.pi_lt_d4]
      linarith
    have hexp_le : (TauCeti.logGamma (z / 2)).re - (z.re / 2) * Real.log Real.pi ≤
        Real.log (|z.im| + 7) - (Real.pi / 4) * |z.im| + 7 / 3 := by
      linarith only [hup, hterm1, hpi_nn, h12, h25, hlog2pi]
    have hexp73 : Real.exp (7 / 3 : ℝ) ≤ 20 := by
      have he := Real.exp_one_lt_d9
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq' : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hexp25 : Real.exp (5 / 2 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have hle25 : Real.exp (7 / 3 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      rw [hexp25] at hle25
      nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2 : ℝ)]
    rw [hnorm_eq]
    calc Real.exp ((TauCeti.logGamma (z / 2)).re - (z.re / 2) * Real.log Real.pi)
        ≤ Real.exp (Real.log (|z.im| + 7) - (Real.pi / 4) * |z.im| + 7 / 3) :=
          Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (7 / 3 : ℝ) * (|z.im| + 7) * Real.exp (-(Real.pi / 4) * |z.im|) := by
          rw [show Real.log (|z.im| + 7) - (Real.pi / 4) * |z.im| + 7 / 3 =
              (7 / 3 : ℝ) + Real.log (|z.im| + 7) + -(Real.pi / 4) * |z.im| by ring,
            Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ 20 * (|z.im| + 7) * Real.exp (-(Real.pi / 4) * |z.im|) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hexp73 (by linarith)) (Real.exp_pos _).le
  calc ‖riemannZeta z‖ * ‖Complex.Gammaℝ z‖
      ≤ (2 * (|z.im| + 7) ^ 5) * (20 * (|z.im| + 7) * Real.exp (-(Real.pi / 4) * |z.im|)) :=
        mul_le_mul hζ hGR (norm_nonneg _) (by positivity)
    _ = 40 * (|z.im| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * |z.im|) := by ring

private lemma tendsto_afeIntegrand_horiz (t : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-1 : ℝ)..1,
        completedRiemannZeta (((1 / 2 : ℂ) + (t : ℂ) * I) + ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I)) *
          afeKernel ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  set C : ℝ := 80 * Real.pi * Real.exp ((Real.pi / 4) * |t|)
  have htend_bound : Tendsto
      (fun R : ℝ ↦ C * (R + |t| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * R)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun R : ℝ ↦ (Real.pi / 4) * (R + |t| + 7)) atTop atTop :=
      ((tendsto_id.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds).const_mul_atTop
        (by positivity)
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp hshift
    have h1 := h0.const_mul (C * Real.exp ((Real.pi / 4) * (|t| + 7)) / (Real.pi / 4) ^ 6)
    rw [mul_zero] at h1
    refine h1.congr fun R ↦ ?_
    simp only [Function.comp_def]
    have hexp : Real.exp (-((Real.pi / 4) * (R + |t| + 7))) =
        Real.exp (-(Real.pi / 4) * R) * Real.exp (-((Real.pi / 4) * (|t| + 7))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_pow, hexp]
    have hpi : (Real.pi / 4) ^ 6 ≠ 0 := pow_ne_zero 6 (by positivity)
    have hecancel : Real.exp ((Real.pi / 4) * (|t| + 7)) *
        Real.exp (-((Real.pi / 4) * (|t| + 7))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc C * Real.exp (Real.pi / 4 * (|t| + 7)) / (Real.pi / 4) ^ 6 *
          ((Real.pi / 4) ^ 6 * (R + |t| + 7) ^ 6 *
            (Real.exp (-(Real.pi / 4) * R) * Real.exp (-(Real.pi / 4 * (|t| + 7)))))
        = C * (Real.exp (Real.pi / 4 * (|t| + 7)) * Real.exp (-(Real.pi / 4 * (|t| + 7)))) *
            ((Real.pi / 4) ^ 6 / (Real.pi / 4) ^ 6) *
            ((R + |t| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * R)) := by ring
      _ = C * 1 * 1 * ((R + |t| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * R)) := by
          rw [hecancel, div_self hpi]
      _ = C * (R + |t| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * R) := by ring
  refine squeeze_zero_norm' ?_ htend_bound
  filter_upwards [Filter.eventually_ge_atTop (|t| + 2)] with R hR
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hR_pos : 0 ≤ R := by linarith [abs_nonneg t]
  have hσR_abs : |σ * R| = R := by rw [abs_mul, hσ_abs, one_mul, abs_of_nonneg hR_pos]
  have hpt : ∀ x ∈ Set.uIoc (-1 : ℝ) 1,
      ‖completedRiemannZeta (s + ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I)) *
          afeKernel ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I)‖ ≤
        (C / 2) * (R + |t| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * R) := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    set u : ℂ := s + ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I)
    have hu_re : u.re = 1 / 2 + x := by simp [u, s]
    have hu_im : u.im = t + σ * R := by simp [u, s]
    have hu_im_ge : R - |t| ≤ |u.im| := by
      rw [hu_im]
      have h1 := abs_sub_abs_le_abs_sub (σ * R) (-t)
      rw [sub_neg_eq_add, add_comm, abs_neg, hσR_abs] at h1
      exact h1
    have hu_im_le : |u.im| ≤ R + |t| := by
      rw [hu_im]
      exact (abs_add_le t (σ * R)).trans (by rw [hσR_abs]; linarith)
    set z : ℂ := if (1 / 2 : ℝ) ≤ u.re then u else 1 - u
    have hz_eq : completedRiemannZeta u = completedRiemannZeta z := by
      dsimp only [z]; split_ifs
      · rfl
      · exact (completedRiemannZeta_one_sub u).symm
    have hz_lo : (1 / 2 : ℝ) ≤ z.re := by
      dsimp only [z]; split_ifs with h
      · exact h
      · simp; linarith
    have hz_hi : z.re ≤ 3 / 2 := by
      dsimp only [z]; split_ifs with h
      · linarith [hx.2]
      · simp; linarith [hx.1]
    have hz_im_abs : |z.im| = |u.im| := by
      dsimp only [z]; split_ifs
      · rfl
      · simp [abs_neg]
    have hz_im_ge2 : 2 ≤ |z.im| := by rw [hz_im_abs]; linarith
    have hΛ := norm_completedRiemannZeta_strip_le hz_lo hz_hi hz_im_ge2
    rw [← hz_eq, hz_im_abs] at hΛ
    have hK := norm_afeKernel_le_pi_of_im_ge_two (x := x) (y := σ * R) (by rw [hσR_abs]; linarith)
    rw [norm_mul]
    have hpow_le : (|u.im| + 7) ^ 6 ≤ (R + |t| + 7) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    have hexp_le : Real.exp (-(Real.pi / 4) * |u.im|) ≤
        Real.exp ((Real.pi / 4) * |t|) * Real.exp (-(Real.pi / 4) * R) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc ‖completedRiemannZeta u‖ * ‖afeKernel ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I)‖
        ≤ (40 * (|u.im| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * |u.im|)) * Real.pi :=
          mul_le_mul hΛ hK (norm_nonneg _) (by positivity)
      _ ≤ (40 * (R + |t| + 7) ^ 6 *
            (Real.exp ((Real.pi / 4) * |t|) * Real.exp (-(Real.pi / 4) * R))) * Real.pi := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
              hexp_le (Real.exp_pos _).le (by positivity)) Real.pi_pos.le
      _ = (C / 2) * (R + |t| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * R) := by dsimp [C]; ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  calc ‖∫ x in (-1 : ℝ)..1, _‖
      ≤ (C / 2) * (R + |t| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * R) * |(1 : ℝ) - (-1)| := hnorm
    _ = C * (R + |t| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * R) := by norm_num; ring

/-! ### Contour Shift and Mellin–Dirichlet Expansion -/

private lemma analyticAt_afeKernel {w₀ : ℂ} (hre : |w₀.re| < 2) (hw₀ : w₀ ≠ 0) :
    AnalyticAt ℂ afeKernel w₀ := by
  have hfun : afeKernel = fun w ↦
      (Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ) * w) * ((Real.pi / 4 : ℝ) : ℂ)) /
        Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * w) := by
    funext w; rw [afeKernel_def, mellinKernel4_def]; ring
  rw [hfun]
  have hsin_an : AnalyticAt ℂ (fun w ↦ Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * w)) w₀ :=
    (Complex.differentiable_sin.comp ((differentiable_const _).mul differentiable_id)
      |>.differentiableOn).analyticAt (isOpen_univ.mem_nhds trivial)
  exact ((analyticAt_const.mul analyticAt_id).cexp.mul analyticAt_const).div hsin_an
    (sin_pi_div_four_ne_zero_of_abs_re_lt_two hre hw₀)

private lemma meromorphicAt_completedZeta_add (s w₀ : ℂ) :
    MeromorphicAt (fun w ↦ completedRiemannZeta (s + w)) w₀ := by
  have heq : (fun w ↦ completedRiemannZeta (s + w)) =
      fun w ↦ completedRiemannZeta₀ (s + w) - 1 / (s + w) - 1 / (1 - (s + w)) := by
    funext w; exact completedRiemannZeta_eq (s + w)
  rw [heq]
  have h0 : AnalyticAt ℂ (fun w ↦ completedRiemannZeta₀ (s + w)) w₀ :=
    (differentiable_completedZeta₀.comp ((differentiable_const s).add differentiable_id)
      |>.differentiableOn).analyticAt (isOpen_univ.mem_nhds trivial)
  exact (h0.meromorphicAt.sub (analyticAt_const.meromorphicAt.div
    (analyticAt_const.add analyticAt_id).meromorphicAt)).sub
    (analyticAt_const.meromorphicAt.div
      (analyticAt_const.sub (analyticAt_const.add analyticAt_id)).meromorphicAt)

private lemma norm_afeKernel_one_add_le (v : ℝ) :
    ‖afeKernel (1 + (v : ℂ) * I)‖ ≤ Real.pi * Real.sqrt 2 / 2 := by
  rw [afeKernel_def, norm_mul, Complex.norm_exp]
  have hre : (-I * ((Real.pi / 4 : ℝ) : ℂ) * (1 + (v : ℂ) * I)).re = (Real.pi / 4) * v := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have hmk := norm_mellinKernel4_le v
  calc Real.exp ((Real.pi / 4) * v) * ‖mellinKernel4 (1 + (v : ℂ) * I)‖
      ≤ Real.exp ((Real.pi / 4) * v) *
          ((Real.pi * Real.sqrt 2 / 2) * Real.exp (-(Real.pi * |v| / 4))) :=
        mul_le_mul_of_nonneg_left hmk (Real.exp_pos _).le
    _ = (Real.pi * Real.sqrt 2 / 2) * Real.exp ((Real.pi / 4) * (v - |v|)) := by
        rw [show (Real.pi / 4) * (v - |v|) = (Real.pi / 4) * v + -(Real.pi * |v| / 4) by ring,
          Real.exp_add]
        ring
    _ ≤ (Real.pi * Real.sqrt 2 / 2) * 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) (by positivity)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_abs_self v))
    _ = Real.pi * Real.sqrt 2 / 2 := mul_one _

/-- Shifted vertical-line integral representation for Hardy's $Z$-function plus the polar term at
$w \in \{1 - s, -s\}$ for every $t \in \mathbb{R}$. -/
theorem hardyZ_add_pole_eq_integral (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    hardyZ t + 2 * (afeKernel (1 - s)).re / ‖Complex.Gammaℝ s‖ =
      2 * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, completedRiemannZeta (s + (1 + (v : ℂ) * I)) /
          (‖Complex.Gammaℝ s‖ : ℝ) * afeKernel (1 + (v : ℂ) * I)).re := by
  intro s
  set H : ℂ → ℂ := fun w ↦ completedRiemannZeta (s + w) * afeKernel w
  have hs_ne0 : s ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [s] at this
  have hs_ne1 : s ≠ 1 := fun h0 ↦ by have := congrArg Complex.re h0; simp [s] at this
  have hGR_ne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s])
  have hH_symm : ∀ w : ℂ, H (-conj w) = -conj (H w) := by
    intro w
    dsimp only [H]
    have harg : s + (-conj w) = 1 - conj (s + w) := by
      simp only [s, map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    rw [harg, completedRiemannZeta_one_sub, completedRiemannZeta_conj, afeKernel_neg_conj,
      map_mul]
    ring
  have hpole_symm : afeKernel (1 - s) - afeKernel (-s) =
      ((2 * (afeKernel (1 - s)).re : ℝ) : ℂ) := by
    have h1s : -conj (1 - s) = -s := by
      simp only [s, map_sub, map_one, map_add, map_div₀, map_ofNat, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    rw [← h1s, afeKernel_neg_conj, sub_neg_eq_add, Complex.add_conj]
  have hH_line_int : Integrable (fun v : ℝ ↦ H (1 + (v : ℂ) * I)) volume := by
    have hcont : Continuous (fun v : ℝ ↦ H (1 + (v : ℂ) * I)) := by
      refine Continuous.mul ?_ ?_
      · refine continuous_iff_continuousAt.mpr fun v ↦ ?_
        have hre : (s + (1 + (v : ℂ) * I)).re = 3 / 2 := by simp [s]; norm_num
        have hne0 : s + (1 + (v : ℂ) * I) ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.re h0; rw [hre] at this; norm_num at this
        have hne1 : s + (1 + (v : ℂ) * I) ≠ 1 := fun h0 ↦ by
          have := congrArg Complex.re h0; rw [hre] at this; norm_num at this
        have hg : Continuous (fun x : ℝ ↦ s + (1 + (x : ℂ) * I)) := by fun_prop
        exact ContinuousAt.comp (g := completedRiemannZeta) (f := fun x : ℝ ↦ s + (1 + (x : ℂ) * I))
          (differentiableAt_completedZeta hne0 hne1).continuousAt hg.continuousAt
      · refine continuous_iff_continuousAt.mpr fun v ↦ ?_
        have h1 : AnalyticAt ℂ afeKernel (1 + (v : ℂ) * I) :=
          analyticAt_afeKernel (by simp) (fun h0 ↦ by
            have := congrArg Complex.re h0; simp at this)
        exact ContinuousAt.comp (g := afeKernel) (f := fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) * I)
          h1.continuousAt (by fun_prop : Continuous fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) * I).continuousAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont.continuousOn (s := Set.Icc (-(|t| + 2)) (|t| + 2)))
    set C₀ : ℝ := max M 0 * Real.exp ((Real.pi / 4) * (|t| + 2))
    set C₁ : ℝ := 40 * (9 : ℝ) ^ 6 * Real.exp ((Real.pi / 4) * |t|) * (Real.pi * Real.sqrt 2 / 2)
    set C : ℝ := max C₀ C₁
    have hdom_const : ∀ v : ℝ,
        ‖H (1 + (v : ℂ) * I)‖ ≤ C * ((1 + |v| ^ 6) * Real.exp (-(Real.pi / 4) * |v|)) := by
      intro v
      by_cases hv : |v| ≤ |t| + 2
      · have hmem : v ∈ Set.Icc (-(|t| + 2)) (|t| + 2) := abs_le.mp hv
        have hHv : ‖H (1 + (v : ℂ) * I)‖ ≤ max M 0 := (hM v hmem).trans (le_max_left _ _)
        have hexp :
            1 ≤ Real.exp ((Real.pi / 4) * (|t| + 2)) * Real.exp (-(Real.pi / 4) * |v|) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith [Real.pi_pos, hv]
        have hpow : 1 ≤ 1 + |v| ^ 6 := by linarith [pow_nonneg (abs_nonneg v) 6]
        calc ‖H (1 + (v : ℂ) * I)‖
            ≤ max M 0 * 1 := by linarith
          _ ≤ max M 0 *
                (Real.exp ((Real.pi / 4) * (|t| + 2)) * Real.exp (-(Real.pi / 4) * |v|)) :=
              mul_le_mul_of_nonneg_left hexp (le_max_right _ _)
          _ = C₀ * Real.exp (-(Real.pi / 4) * |v|) := by dsimp [C₀]; ring
          _ ≤ C * (1 * Real.exp (-(Real.pi / 4) * |v|)) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
          _ ≤ C * ((1 + |v| ^ 6) * Real.exp (-(Real.pi / 4) * |v|)) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) ?_
              exact le_trans (by positivity : (0 : ℝ) ≤ C₁) (le_max_right _ _)
      · have hv_ge : |t| + 2 ≤ |v| := le_of_not_ge hv
        set z : ℂ := s + (1 + (v : ℂ) * I)
        have hz_re : z.re = 3 / 2 := by simp [z, s]; norm_num
        have hz_im : z.im = t + v := by simp [z, s]
        have hz_im_ge : |v| - |t| ≤ |t + v| := by
          have h1 := abs_add_le (t + v) (-t)
          simp only [add_neg_cancel_comm, abs_neg] at h1
          linarith
        have hz_im_ge2 : 2 ≤ |z.im| := by rw [hz_im]; linarith
        have hΛ := norm_completedRiemannZeta_strip_le (by linarith) (by linarith) hz_im_ge2
        rw [hz_im] at hΛ
        have hK := norm_afeKernel_one_add_le v
        have htabs : |t| ≤ |v| := by linarith
        have hv1 : 1 ≤ |v| := by linarith [abs_nonneg t]
        have hsum_le : |t + v| + 7 ≤ 9 * |v| := by
          have hadd : |t + v| ≤ |t| + |v| := abs_add_le t v
          linarith
        have hpow_le : (|t + v| + 7) ^ 6 ≤ (9 : ℝ) ^ 6 * (1 + |v| ^ 6) := by
          calc (|t + v| + 7) ^ 6 ≤ (9 * |v|) ^ 6 := pow_le_pow_left₀ (by positivity) hsum_le 6
            _ = (9 : ℝ) ^ 6 * |v| ^ 6 := by ring
            _ ≤ (9 : ℝ) ^ 6 * (1 + |v| ^ 6) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                linarith
        have hexp_le : Real.exp (-(Real.pi / 4) * |t + v|) ≤
            Real.exp ((Real.pi / 4) * |t|) * Real.exp (-(Real.pi / 4) * |v|) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hz_im_ge])
        calc ‖H (1 + (v : ℂ) * I)‖
            = ‖completedRiemannZeta z‖ * ‖afeKernel (1 + (v : ℂ) * I)‖ := by
              dsimp only [H, z]; exact norm_mul _ _
          _ ≤ (40 * (|t + v| + 7) ^ 6 * Real.exp (-(Real.pi / 4) * |t + v|)) *
                (Real.pi * Real.sqrt 2 / 2) :=
              mul_le_mul hΛ hK (norm_nonneg _) (by positivity)
          _ ≤ (40 * ((9 : ℝ) ^ 6 * (1 + |v| ^ 6)) *
                (Real.exp ((Real.pi / 4) * |t|) * Real.exp (-(Real.pi / 4) * |v|))) *
                (Real.pi * Real.sqrt 2 / 2) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul
                (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
                hexp_le (Real.exp_pos _).le (by positivity)) (by positivity)
          _ = C₁ * ((1 + |v| ^ 6) * Real.exp (-(Real.pi / 4) * |v|)) := by dsimp [C₁]; ring
          _ ≤ C * ((1 + |v| ^ 6) * Real.exp (-(Real.pi / 4) * |v|)) := by
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hdom_int : Integrable (fun v : ℝ ↦
        C * ((1 + |v| ^ 6) * Real.exp (-(Real.pi / 4) * |v|))) volume := by
      have h0 := integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) 0
      have h6 := integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) 6
      refine ((h0.add h6).const_mul C).congr (Filter.Eventually.of_forall fun v ↦ ?_)
      simp only [Pi.add_apply, pow_zero, one_mul]; ring
    exact hdom_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hdom_const)
  have hres0 : TauCeti.Contour.residue H 0 = completedRiemannZeta s := by
    have hH_div : H = fun w ↦ (completedRiemannZeta (s + w) *
        Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ) * w) * ((Real.pi / 4 : ℝ) : ℂ)) /
        Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * w) := by
      funext w; dsimp only [H]; rw [afeKernel_def, mellinKernel4_def]; ring
    rw [hH_div]
    have hg_an : AnalyticAt ℂ (fun w ↦ completedRiemannZeta (s + w) *
        Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ) * w) * ((Real.pi / 4 : ℝ) : ℂ)) 0 := by
      have hΛ_an : AnalyticAt ℂ (fun w ↦ completedRiemannZeta (s + w)) 0 := by
        have hopen : IsOpen {w : ℂ | s + w ≠ 0 ∧ s + w ≠ 1} :=
          (isOpen_ne.preimage (continuous_const.add continuous_id)).inter
            (isOpen_ne.preimage (continuous_const.add continuous_id))
        have hdiff : DifferentiableOn ℂ (fun w ↦ completedRiemannZeta (s + w))
            {w : ℂ | s + w ≠ 0 ∧ s + w ≠ 1} := fun w hw ↦
          ((differentiableAt_completedZeta hw.1 hw.2).comp w
            ((differentiableAt_const s).add differentiableAt_id)).differentiableWithinAt
        exact hdiff.analyticAt (hopen.mem_nhds ⟨by simpa, by simpa⟩)
      exact (hΛ_an.mul (analyticAt_const.mul analyticAt_id).cexp).mul analyticAt_const
    have hh_an : AnalyticAt ℂ (fun w ↦ Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * w)) 0 :=
      (Complex.differentiable_sin.comp ((differentiable_const _).mul differentiable_id)
        |>.differentiableOn).analyticAt (isOpen_univ.mem_nhds trivial)
    have hh0 : Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * 0) = 0 := by simp
    have hh_deriv : HasDerivAt (fun w ↦ Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * w))
        ((Real.pi / 4 : ℝ) : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((Real.pi / 4 : ℝ) : ℂ)).csin
    rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg_an hh_an hh0
      (by rw [hh_deriv.deriv]; exact Complex.ofReal_ne_zero.mpr (by positivity)), hh_deriv.deriv]
    simp only [add_zero, mul_zero, Complex.exp_zero, mul_one]
    exact mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr (by positivity : (Real.pi / 4 : ℝ) ≠ 0))
  have hres1 : TauCeti.Contour.residue H (1 - s) = afeKernel (1 - s) := by
    have hne : 1 - s ≠ 0 := fun h0 ↦ hs_ne1 (sub_eq_zero.mp h0).symm
    have hKa := analyticAt_afeKernel (w₀ := 1 - s) (by simp [s]; norm_num) hne
    have hH_mero : MeromorphicAt H (1 - s) :=
      (meromorphicAt_completedZeta_add s (1 - s)).mul hKa.meromorphicAt
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hH_mero ?_
    have hlim_Λ : Tendsto (fun w ↦ (w - (1 - s)) * completedRiemannZeta (s + w))
        (𝓝[≠] (1 - s)) (𝓝 1) := by
      have hshift : Tendsto (fun w : ℂ ↦ s + w) (𝓝[≠] (1 - s)) (𝓝[≠] 1) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun w : ℂ ↦ s + w) (1 - s) :=
            continuousAt_const.add continuousAt_id
          simpa [add_sub_cancel] using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          have hne_w : w ≠ 1 - s := Set.mem_compl_singleton_iff.mp hw
          intro h1
          have h1' : s + w = 1 := Set.mem_singleton_iff.mp h1
          exact hne_w (by linear_combination h1')
      exact (completedRiemannZeta_residue_one.comp hshift).congr fun w ↦ by
        simp only [Function.comp_def]; ring_nf
    have hlim_K : Tendsto afeKernel (𝓝[≠] (1 - s)) (𝓝 (afeKernel (1 - s))) :=
      hKa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [H, mul_assoc] using hlim_Λ.mul hlim_K
  have hres2 : TauCeti.Contour.residue H (-s) = -afeKernel (-s) := by
    have hne : -s ≠ 0 := neg_ne_zero.mpr hs_ne0
    have hKa := analyticAt_afeKernel (w₀ := -s) (by simp [s]; norm_num) hne
    have hH_mero : MeromorphicAt H (-s) :=
      (meromorphicAt_completedZeta_add s (-s)).mul hKa.meromorphicAt
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hH_mero ?_
    have hlim_Λ : Tendsto (fun w ↦ (w - (-s)) * completedRiemannZeta (s + w))
        (𝓝[≠] (-s)) (𝓝 (-1)) := by
      have heq : ∀ᶠ w in 𝓝[≠] (-s), (w - (-s)) * completedRiemannZeta (s + w) =
          (s + w) * completedRiemannZeta₀ (s + w) - 1 - (s + w) / (1 - (s + w)) := by
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hne_w : w ≠ -s := Set.mem_compl_singleton_iff.mp hw
        have hsw : s + w ≠ 0 := fun h0 ↦ hne_w (by linear_combination h0)
        rw [completedRiemannZeta_eq (s + w)]
        have : w - -s = s + w := by ring
        rw [this, mul_sub, mul_sub, mul_one_div_cancel hsw, mul_one_div]
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      have hsw0 : Tendsto (fun w : ℂ ↦ s + w) (𝓝[≠] (-s)) (𝓝 0) := by
        have hc : ContinuousAt (fun w : ℂ ↦ s + w) (-s) :=
          continuousAt_const.add continuousAt_id
        simpa [add_neg_cancel] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : Tendsto (fun w ↦ (s + w) * completedRiemannZeta₀ (s + w)) (𝓝[≠] (-s)) (𝓝 0) := by
        have hc :=
          (differentiable_completedZeta₀.continuous.continuousAt (x := 0)).tendsto.comp hsw0
        simpa using hsw0.mul hc
      have h2 : Tendsto (fun w ↦ (s + w) / (1 - (s + w))) (𝓝[≠] (-s)) (𝓝 0) := by
        have hden : Tendsto (fun w ↦ 1 - (s + w)) (𝓝[≠] (-s)) (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hsw0
        have h2' : Tendsto (fun w ↦ (s + w) / (1 - (s + w))) (𝓝[≠] (-s)) (𝓝 (0 / 1)) :=
          hsw0.div hden one_ne_zero
        simpa using h2'
      simpa using (h0.sub tendsto_const_nhds).sub h2
    have hlim_K : Tendsto afeKernel (𝓝[≠] (-s)) (𝓝 (afeKernel (-s))) :=
      hKa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [H, mul_assoc] using hlim_Λ.mul hlim_K
  have hrect_eq : ∀ R : ℝ, |t| + 1 < R →
      2 * (Real.pi : ℂ) * I * (completedRiemannZeta s + afeKernel (1 - s) - afeKernel (-s)) =
        (∫ x in (-1 : ℝ)..1, H ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x in (-1 : ℝ)..1, H ((x : ℂ) + (R : ℂ) * I)) +
          I * ((2 : ℂ) * ((∫ v in (-R : ℝ)..R, (H (1 + (v : ℂ) * I)).re : ℝ) : ℂ)) := by
    intro R hR
    set z₀ : ℂ := (-1 : ℂ) + ((-R : ℝ) : ℂ) * I
    set w₀ : ℂ := (1 : ℂ) + (R : ℂ) * I
    set S : Finset ℂ := {0, 1 - s, -s}
    set U : Set ℂ := {w : ℂ | |w.re| < 2}
    have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
    have hrect_U : Complex.Rectangle z₀ w₀ ⊆ U := by
      intro w hw
      have hre := hw.1
      simp only [z₀, w₀, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        Set.mem_preimage, Set.mem_Icc] at hre
      change |w.re| < 2
      exact abs_lt.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have hH_diff : DifferentiableOn ℂ H (U \ (↑S : Set ℂ)) := by
      intro w hw
      have hre : |w.re| < 2 := hw.1
      have hw0 : w ≠ 0 := fun h0 ↦ hw.2 (by simp [S, h0])
      have hw1 : w ≠ 1 - s := fun h0 ↦ hw.2 (by simp [S, h0])
      have hw2 : w ≠ -s := fun h0 ↦ hw.2 (by simp [S, h0])
      have hsw0 : s + w ≠ 0 := fun h0 ↦ hw2 (by linear_combination h0)
      have hsw1 : s + w ≠ 1 := fun h0 ↦ hw1 (by linear_combination h0)
      have hΛd : DifferentiableAt ℂ (fun x ↦ completedRiemannZeta (s + x)) w :=
        (differentiableAt_completedZeta hsw0 hsw1).comp w
          ((differentiableAt_const s).add differentiableAt_id)
      exact (hΛd.mul (analyticAt_afeKernel hre hw0).differentiableAt).differentiableWithinAt
    have hmem_int : ∀ p ∈ S, p ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im := by
      intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      have hzre : z₀.re = -1 := by simp [z₀]
      have hwre : w₀.re = 1 := by simp [w₀]
      have hzim : z₀.im = -R := by simp [z₀]
      have hwim : w₀.im = R := by simp [w₀]
      rw [Complex.mem_reProdIm, hzre, hwre, hzim, hwim]
      have htabs : -|t| ≤ t ∧ t ≤ |t| := abs_le.mp le_rfl
      rcases hp with rfl | rfl | rfl
      · exact ⟨⟨by norm_num, by norm_num⟩,
          ⟨by simp; linarith [abs_nonneg t], by simp; linarith [abs_nonneg t]⟩⟩
      · exact ⟨⟨by simp [s]; norm_num, by simp [s]⟩,
          ⟨by simp [s]; linarith [htabs.2], by simp [s]; linarith [htabs.1]⟩⟩
      · exact ⟨⟨by simp [s]; norm_num, by simp [s]; norm_num⟩,
          ⟨by simp [s]; linarith [htabs.2], by simp [s]; linarith [htabs.1]⟩⟩
    have hoff : ∀ p ∈ S, p ∉ frontier (Complex.Rectangle z₀ w₀) := by
      intro p hp
      have hint := hmem_int p hp
      rw [← Complex.interior_rectangle (by simp [z₀, w₀] : z₀.re ≤ w₀.re)
        (by simp [z₀, w₀]; linarith [abs_nonneg t] : z₀.im ≤ w₀.im)] at hint
      exact Set.disjoint_left.mp disjoint_interior_frontier hint
    have hfr_sub : frontier (Complex.Rectangle z₀ w₀) ⊆ U \ (↑S : Set ℂ) := by
      intro w hw
      refine ⟨hrect_U ((Complex.isClosed_rectangle z₀ w₀).closure_eq ▸ frontier_subset_closure hw),
        fun hS ↦ hoff w hS hw⟩
    have hcont_fr : ContinuousOn H (frontier (Complex.Rectangle z₀ w₀)) :=
      hH_diff.continuousOn.mono hfr_sub
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU hH_diff
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀).absolutelyContinuousOnInterval
      (fun u _ ↦ hrect_U (Complex.rectBoundary_mem_rectangle u))
      (by simp)
      (fun u _ hS ↦ hoff _ hS (Complex.rectBoundary_mem_frontier u))
      (TauCeti.Contour.isNullHomologous_rectBoundary hrect_U)
    rw [Complex.integral_rectBoundary hcont_fr] at hres_thm
    have hwind : ∀ p ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 p = 1 :=
      fun p hp ↦ TauCeti.Contour.windingNumber_rectBoundary_eq_one (hmem_int p hp)
    have hne01 : (0 : ℂ) ≠ 1 - s := fun h0 ↦ hs_ne1 (sub_eq_zero.mp h0.symm).symm
    have hne02 : (0 : ℂ) ≠ -s := fun h0 ↦ hs_ne0 (neg_eq_zero.mp h0.symm)
    have hne12 : 1 - s ≠ -s := fun h0 ↦ one_ne_zero (by linear_combination h0 : (1 : ℂ) = 0)
    have hsum_res : ∑ p ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 p •
        TauCeti.Contour.residue H p =
        completedRiemannZeta s + afeKernel (1 - s) - afeKernel (-s) := by
      rw [Finset.sum_congr rfl (fun p hp ↦ by rw [hwind p hp, one_smul])]
      dsimp only [S]
      rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
        Finset.sum_singleton, hres0, hres1, hres2]
      ring
    rw [hsum_res] at hres_thm
    have hz_re : z₀.re = -1 := by simp [z₀]
    have hw_re : w₀.re = 1 := by simp [w₀]
    have hz_im : z₀.im = -R := by simp [z₀]
    have hw_im : w₀.im = R := by simp [w₀]
    rw [hz_re, hw_re, hz_im, hw_im] at hres_thm
    have hleft : (∫ v in (-R : ℝ)..R, H ((-1 : ℂ) + (v : ℂ) * I)) =
        -(∫ v in (-R : ℝ)..R, conj (H ((1 : ℂ) + (v : ℂ) * I))) := by
      have hfun : (fun v : ℝ ↦ H ((-1 : ℂ) + (v : ℂ) * I)) =
          fun v : ℝ ↦ -conj (H ((1 : ℂ) + (v : ℂ) * I)) := by
        funext v
        have hneg_conj : -conj ((1 : ℂ) + (v : ℂ) * I) = (-1 : ℂ) + (v : ℂ) * I := by
          simp only [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
          ring
        rw [← hneg_conj, hH_symm]
      rw [hfun, intervalIntegral.integral_neg]
    have hadd_vert :
        (∫ v in (-R : ℝ)..R, H ((1 : ℂ) + (v : ℂ) * I)) -
          (∫ v in (-R : ℝ)..R, H ((-1 : ℂ) + (v : ℂ) * I)) =
        (2 : ℂ) * ((∫ v in (-R : ℝ)..R, (H (1 + (v : ℂ) * I)).re : ℝ) : ℂ) := by
      rw [hleft, sub_neg_eq_add]
      have h1_int : IntervalIntegrable (fun v : ℝ ↦ H ((1 : ℂ) + (v : ℂ) * I)) volume (-R) R :=
        hH_line_int.intervalIntegrable
      have h2_int : IntervalIntegrable (fun v : ℝ ↦ conj (H ((1 : ℂ) + (v : ℂ) * I)))
          volume (-R) R :=
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp hH_line_int).intervalIntegrable
      rw [← intervalIntegral.integral_add h1_int h2_int]
      have hre_fun : (fun v : ℝ ↦ H ((1 : ℂ) + (v : ℂ) * I) + conj (H ((1 : ℂ) + (v : ℂ) * I))) =
          fun v : ℝ ↦ (((2 : ℝ) * (H (1 + (v : ℂ) * I)).re : ℝ) : ℂ) := by
        funext v; rw [Complex.add_conj]
      rw [hre_fun, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
      push_cast; ring
    simp only [smul_eq_mul] at hres_thm
    rw [← hres_thm]
    simp only [Complex.ofReal_neg, Complex.ofReal_one]
    have hre_cast : ∀ x : ℝ, (x : ℂ) + -(R : ℂ) * I = (x : ℂ) + ((-R : ℝ) : ℂ) * I := fun x ↦ by
      push_cast; ring
    simp_rw [hre_cast]
    linear_combination I * hadd_vert
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      (∫ x in (-1 : ℝ)..1, H ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ x in (-1 : ℝ)..1, H ((x : ℂ) + (R : ℂ) * I)) +
        I * ((2 : ℂ) * ((∫ v in (-R : ℝ)..R, (H (1 + (v : ℂ) * I)).re : ℝ) : ℂ)))
      atTop (𝓝 (I * ((2 : ℂ) * ((∫ v : ℝ, (H (1 + (v : ℂ) * I)).re : ℝ) : ℂ)))) := by
    have hbot : Tendsto (fun R : ℝ ↦ ∫ x in (-1 : ℝ)..1, H ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
      have h0 := tendsto_afeIntegrand_horiz t (-1) (Or.inr rfl)
      refine h0.congr fun R ↦ ?_
      simp [H, s]
    have htop : Tendsto (fun R : ℝ ↦ ∫ x in (-1 : ℝ)..1, H ((x : ℂ) + (R : ℂ) * I))
        atTop (𝓝 0) := by
      have h0 := tendsto_afeIntegrand_horiz t 1 (Or.inl rfl)
      refine h0.congr fun R ↦ ?_
      simp [H, s]
    have hre_int : Integrable (fun v : ℝ ↦ (H (1 + (v : ℂ) * I)).re) volume :=
      Complex.reCLM.integrable_comp hH_line_int
    have hvert := intervalIntegral_tendsto_integral hre_int tendsto_neg_atTop_atBot tendsto_id
    have hvertC : Tendsto (fun R : ℝ ↦
        I * ((2 : ℂ) * ((∫ v in (-R : ℝ)..R, (H (1 + (v : ℂ) * I)).re : ℝ) : ℂ)))
        atTop (𝓝 (I * ((2 : ℂ) * ((∫ v : ℝ, (H (1 + (v : ℂ) * I)).re : ℝ) : ℂ)))) :=
      ((Complex.continuous_ofReal.tendsto _).comp hvert).const_mul _ |>.const_mul _
    simpa using (hbot.sub htop).add hvertC
  have hlim_const : Tendsto (fun _ : ℝ ↦
      2 * (Real.pi : ℂ) * I * (completedRiemannZeta s + afeKernel (1 - s) - afeKernel (-s)))
      atTop (𝓝 (2 * (Real.pi : ℂ) * I *
        (completedRiemannZeta s + afeKernel (1 - s) - afeKernel (-s)))) := tendsto_const_nhds
  have hlim_eq := tendsto_nhds_unique
    (hlim_const.congr' (by
      filter_upwards [Filter.eventually_gt_atTop (|t| + 1)] with R hR using hrect_eq R hR))
    hlim_rhs
  have hdiv_2piI : completedRiemannZeta s + afeKernel (1 - s) - afeKernel (-s) =
      (((Real.pi : ℝ)⁻¹ * ∫ v : ℝ, (H (1 + (v : ℂ) * I)).re : ℝ) : ℂ) := by
    have h2piI : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    apply mul_left_cancel₀ h2piI
    rw [hlim_eq]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']
  rw [add_sub_assoc, hpole_symm] at hdiv_2piI
  have hre_eq := congrArg Complex.re hdiv_2piI
  simp only [Complex.add_re, Complex.ofReal_re] at hre_eq
  have hre_pull : (∫ v : ℝ, (H (1 + (v : ℂ) * I)).re) = (∫ v : ℝ, H (1 + (v : ℂ) * I)).re := by
    change (∫ v : ℝ, Complex.reCLM (H (1 + (v : ℂ) * I))) =
      Complex.reCLM (∫ v : ℝ, H (1 + (v : ℂ) * I))
    exact ContinuousLinearMap.integral_comp_comm Complex.reCLM hH_line_int
  rw [hre_pull] at hre_eq
  have hre_div : (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, completedRiemannZeta (s + (1 + (v : ℂ) * I)) /
        (‖Complex.Gammaℝ s‖ : ℝ) * afeKernel (1 + (v : ℂ) * I)).re =
      (2 * Real.pi)⁻¹ * ((∫ v : ℝ, H (1 + (v : ℂ) * I)).re / ‖Complex.Gammaℝ s‖) := by
    have hfactor : (fun v : ℝ ↦ completedRiemannZeta (s + (1 + (v : ℂ) * I)) /
          (‖Complex.Gammaℝ s‖ : ℝ) * afeKernel (1 + (v : ℂ) * I)) =
        fun v : ℝ ↦ ((‖Complex.Gammaℝ s‖ : ℝ) : ℂ)⁻¹ * H (1 + (v : ℂ) * I) := by
      funext v; dsimp only [H]; ring
    rw [hfactor, integral_const_mul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [hre_div, hardyZ, ← add_div, hre_eq]
  ring

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((a / b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w / (b : ℂ) ^ w := by
  have hab : (0 : ℝ) < a / b := _root_.div_pos ha hb
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hab.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    ← Complex.ofReal_log hab.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le,
    Real.log_div ha.ne' hb.ne', Complex.ofReal_sub, sub_mul, Complex.exp_sub]

private lemma gammaRatio4_eq_exp (t : ℝ) (w : ℂ) :
    gammaRatio4 t w =
      Complex.exp (TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * I + w / 2) -
        TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * I) -
        (w / 2) * ((Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)) :=
  rfl

private lemma gammaℝ_ratio_mul_exp_eq_of_pos {t : ℝ} (ht : 0 < t) (v : ℝ) :
    Complex.Gammaℝ (((1 / 2 : ℂ) + (t : ℂ) * I) + (1 + (v : ℂ) * I)) /
        Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) *
        Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ) * (1 + (v : ℂ) * I)) =
      ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
        gammaRatio4 t (1 + (v : ℂ) * I) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  set w : ℂ := 1 + (v : ℂ) * I
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℝ) * I
  have hz_eq : s / 2 = z := by simp only [s, z, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hz2_eq : (s + w) / 2 = z + w / 2 := by rw [add_div, hz_eq]
  have hGR : ∀ u : ℂ, 0 < u.re →
      Complex.Gammaℝ u =
        Complex.exp (TauCeti.logGamma (u / 2) - (u / 2) * (Real.log Real.pi : ℂ)) := by
    intro u hu
    have hu_slit : u / 2 ∈ Complex.slitPlane := Or.inl (by simp [hu])
    rw [Complex.Gammaℝ_def, Complex.exp_sub, TauCeti.exp_logGamma hu_slit,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
      ← Complex.ofReal_log Real.pi_pos.le, eq_div_iff (Complex.exp_ne_zero _),
      mul_right_comm, ← Complex.exp_add]
    have h0 : (Real.log Real.pi : ℂ) * (-u / 2) + u / 2 * (Real.log Real.pi : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [hGR (s + w) (by simp [s, w]; norm_num), hGR s (by simp [s]), hz2_eq, hz_eq,
    ← Complex.exp_sub, ← Complex.exp_add]
  have hsqrt_pos : 0 < Real.sqrt (t / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'),
    ← Complex.ofReal_log hsqrt_pos.le, Real.log_sqrt (by positivity),
    Real.log_div ht.ne' (by positivity),
    Real.log_mul (by norm_num) Real.pi_pos.ne']
  rw [gammaRatio4_eq_exp, ← Complex.exp_add]
  congr 1
  rw [Real.log_div ht.ne' (by norm_num)]
  dsimp [z]
  push_cast
  ring

private lemma exists_norm_gammaRatio4_le_of_pos {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, ‖gammaRatio4 t (1 + (v : ℂ) * I)‖ ≤ C * (1 + |v|) := by
  set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℝ) * I
  set A : ℝ := -(TauCeti.logGamma z).re - (1 / 2 : ℝ) * Real.log (t / 2) +
    Real.log (2 * Real.pi) / 2 + 1 / (12 * (3 / 4 : ℝ)) + 1 / (25 * (3 / 4 : ℝ) ^ 2)
  refine ⟨Real.exp A * (1 + t / 2), by positivity, fun v ↦ ?_⟩
  set w : ℂ := 1 + (v : ℂ) * I
  set z₂ : ℂ := z + w / 2
  have hz₂_re : z₂.re = 3 / 4 := by simp [z₂, z, w]; norm_num
  have hz₂_im : z₂.im = (t + v) / 2 := by simp [z₂, z, w]; ring
  have hz₂_pos : 0 < z₂.re := by linarith
  have hup := re_logGamma_le_of_re_pos hz₂_pos
  rw [hz₂_re, hz₂_im] at hup
  have hre_sub :
      ((w / 2) * ((Real.log (t / 2) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)).re =
        (1 / 2 : ℝ) * Real.log (t / 2) - (Real.pi / 4) * v := by
    simp only [w, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring
  rw [gammaRatio4_eq_exp, Complex.norm_exp, Complex.sub_re, Complex.sub_re, hre_sub]
  have habs_div : |(t + v) / 2| = |t + v| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs_div] at hup
  have hpi_neg : (Real.pi / 4) * (v - |t + v|) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    linarith [le_abs_self (t + v)]
  have hexp_le :
      (TauCeti.logGamma z₂).re - (TauCeti.logGamma z).re -
          ((1 / 2 : ℝ) * Real.log (t / 2) - (Real.pi / 4) * v) ≤
        (1 / 4 : ℝ) * Real.log ‖z₂‖ + A := by
    dsimp only [A]
    linarith only [hup, hpi_neg]
  have hz₂_eq : z₂ = ((3 / 4 : ℝ) : ℂ) + (((t + v) / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [hz₂_re]
    · simp [hz₂_im]
  have hz₂_norm_le : ‖z₂‖ ≤ (1 + t / 2) * (1 + |v|) := by
    have htri : ‖z₂‖ ≤ ‖((3 / 4 : ℝ) : ℂ)‖ + ‖(((t + v) / 2 : ℝ) : ℂ) * I‖ := by
      rw [hz₂_eq]; exact norm_add_le _ _
    have h1 : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have h2 : ‖(((t + v) / 2 : ℝ) : ℂ) * I‖ = |t + v| / 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, habs_div]
    have htv : |t + v| ≤ t + |v| := (abs_add_le t v).trans (by rw [abs_of_pos ht])
    nlinarith only [htri, h1, h2, htv, ht, abs_nonneg v]
  have hz₂_pos_norm : 0 < ‖z₂‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := congrArg Complex.re h0; rw [hz₂_re] at this; norm_num at this
  have hrhs_ge1 : 1 ≤ (1 + t / 2) * (1 + |v|) := by nlinarith only [ht, abs_nonneg v]
  calc Real.exp ((TauCeti.logGamma z₂).re - (TauCeti.logGamma z).re -
          ((1 / 2 : ℝ) * Real.log (t / 2) - (Real.pi / 4) * v))
      ≤ Real.exp ((1 / 4 : ℝ) * Real.log ‖z₂‖ + A) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp A * ‖z₂‖ ^ (1 / 4 : ℝ) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hz₂_pos_norm, mul_comm (1 / 4 : ℝ)]
        ring
    _ ≤ Real.exp A * ((1 + t / 2) * (1 + |v|)) ^ (1 / 4 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hz₂_norm_le (by norm_num)) (Real.exp_pos _).le
    _ ≤ Real.exp A * ((1 + t / 2) * (1 + |v|)) ^ (1 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hrhs_ge1 (by norm_num)) (Real.exp_pos _).le
    _ = Real.exp A * (1 + t / 2) * (1 + |v|) := by rw [Real.rpow_one, mul_assoc]

/-- Term-by-term Mellin–Dirichlet expansion of Hardy's $Z$-function plus the polar term at
$w \in \{1 - s, -s\}$ for $t > 0$. -/
theorem hardyZ_add_pole_eq_tsum {t : ℝ} (ht : 0 < t) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    hardyZ t + 2 * (afeKernel (1 - s)).re / ‖Complex.Gammaℝ s‖ =
      2 * (∑' n : ℕ, if n = 0 then (0 : ℝ) else
        (Complex.exp ((RiemannSiegel.theta t : ℂ) * I) * (n : ℂ) ^ (-s) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ v : ℝ, ((Real.sqrt (t / (2 * Real.pi)) / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
              gammaRatio4 t (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I))).re) := by
  intro s
  rw [hardyZ_add_pole_eq_integral t]
  congr 1
  set F : ℕ → ℝ → ℂ := fun n v ↦
    if n = 0 then 0 else
      Complex.exp ((RiemannSiegel.theta t : ℂ) * I) * (n : ℂ) ^ (-s) *
        (((Real.sqrt (t / (2 * Real.pi)) / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
          gammaRatio4 t (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I))
  have hX_pos : 0 < Real.sqrt (t / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
  have hGR_ne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s])
  have hpt_tsum : ∀ v : ℝ,
      completedRiemannZeta (s + (1 + (v : ℂ) * I)) / (‖Complex.Gammaℝ s‖ : ℝ) *
        afeKernel (1 + (v : ℂ) * I) = ∑' n : ℕ, F n v := by
    intro v
    set w : ℂ := 1 + (v : ℂ) * I
    have hre : 1 < (s + w).re := by simp [s, w]
    have hsw_ne0 : s + w ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp [s, w] at this; linarith
    have hΛ := completedZeta_eq_tsum_of_one_lt_re hre
    rw [← Complex.Gammaℝ_def] at hΛ
    have hfactor : completedRiemannZeta (s + w) / (‖Complex.Gammaℝ s‖ : ℝ) * afeKernel w =
        (Complex.exp ((RiemannSiegel.theta t : ℂ) * I) *
          ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) ^ w *
          gammaRatio4 t w * mellinKernel4 w) * ∑' n : ℕ, 1 / (n : ℂ) ^ (s + w) := by
      have hexp_th : Complex.exp ((RiemannSiegel.theta t : ℂ) * I) =
          Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℂ) := by
        set z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℂ) * I
        have hs2 : s / 2 = z := by dsimp [s, z]; ring
        have hz_slit : z ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [z]))
        set u : ℂ := (Real.log Real.pi : ℂ) * (-s / 2) + TauCeti.logGamma z
        have hGR : Complex.Gammaℝ s = Complex.exp u := by
          rw [Complex.Gammaℝ_def,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
            ← Complex.ofReal_log Real.pi_pos.le, hs2, ← TauCeti.exp_logGamma hz_slit,
            ← Complex.exp_add]
        have hu_im : u.im = RiemannSiegel.theta t := by
          rw [RiemannSiegel.theta_def]
          simp [u, s, z]; ring
        rw [hGR, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
        congr 1; apply Complex.ext <;> simp [hu_im]
      rw [hΛ, afeKernel_def, hexp_th]
      have hGR_rat := gammaℝ_ratio_mul_exp_eq_of_pos ht v
      have h1 : Complex.Gammaℝ (s + w) / (‖Complex.Gammaℝ s‖ : ℝ) *
          Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ) * w) =
          (Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℝ)) *
            (Complex.Gammaℝ (s + w) / Complex.Gammaℝ s *
              Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ) * w)) := by
        field_simp [hGR_ne]
      calc Complex.Gammaℝ (s + w) * (∑' n : ℕ, 1 / (n : ℂ) ^ (s + w)) / (‖Complex.Gammaℝ s‖ : ℝ) *
              (Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ) * w) * mellinKernel4 w)
          = (Complex.Gammaℝ (s + w) / (‖Complex.Gammaℝ s‖ : ℝ) *
              Complex.exp (-I * ((Real.pi / 4 : ℝ) : ℂ) * w)) * mellinKernel4 w *
              ∑' n : ℕ, 1 / (n : ℂ) ^ (s + w) := by ring
        _ = (Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℝ)) *
              (((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) ^ w * gammaRatio4 t w) *
              mellinKernel4 w * ∑' n : ℕ, 1 / (n : ℂ) ^ (s + w) := by rw [h1, hGR_rat]
        _ = _ := by ring
    rw [hfactor, ← tsum_mul_left]
    congr 1; funext n
    dsimp only [F]
    by_cases hn : n = 0
    · simp [hn, Complex.zero_cpow hsw_ne0]
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hcpow_div : ((Real.sqrt (t / (2 * Real.pi)) / (n : ℝ) : ℝ) : ℂ) ^ w =
          ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) ^ w / (n : ℂ) ^ w := by
        simpa [Complex.ofReal_natCast] using ofReal_div_cpow hX_pos hn_pos w
      have hcpow_add : (n : ℂ) ^ (s + w) = (n : ℂ) ^ s * (n : ℂ) ^ w :=
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)
      have hcpow_neg : (n : ℂ) ^ (-s) = 1 / (n : ℂ) ^ s := by
        rw [Complex.cpow_neg, one_div]
      rw [hcpow_div, hcpow_add, hcpow_neg]
      ring
  obtain ⟨C, hC_nn, hR⟩ := exists_norm_gammaRatio4_le_of_pos ht
  set K₀ : ℝ := Real.sqrt (t / (2 * Real.pi)) * (Real.pi * Real.sqrt 2 / 2 * C)
  have hF_norm_le : ∀ n : ℕ, ∀ v : ℝ,
      ‖F n v‖ ≤ (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ))) *
        (K₀ * ((1 + |v|) * Real.exp (-(Real.pi / 4) * |v|))) := by
    intro n v
    dsimp only [F]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hu_pos : 0 < Real.sqrt (t / (2 * Real.pi)) / (n : ℝ) := by positivity
      rw [norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre_w : (1 + (v : ℂ) * I).re = 1 := by simp
      have hre_neg : (-s).re = -(1 / 2 : ℝ) := by simp [s]
      rw [hre_w, Real.rpow_one, hre_neg]
      have hn_pow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (t / (2 * Real.pi)) / (n : ℝ)) =
          (n : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt (t / (2 * Real.pi)) := by
        rw [mul_div_assoc', show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) - 1 by norm_num,
          Real.rpow_sub hn_pos, Real.rpow_one]
        ring
      have hRv := hR v
      have hmk := norm_mellinKernel4_le v
      rw [show -(Real.pi * |v| / 4) = -(Real.pi / 4) * |v| by ring] at hmk
      rw [← mul_assoc, ← mul_assoc]
      calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (t / (2 * Real.pi)) / (n : ℝ)) *
              ‖gammaRatio4 t (1 + (v : ℂ) * I)‖ * ‖mellinKernel4 (1 + (v : ℂ) * I)‖
          = (n : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt (t / (2 * Real.pi)) *
              ‖gammaRatio4 t (1 + (v : ℂ) * I)‖ * ‖mellinKernel4 (1 + (v : ℂ) * I)‖ := by
            rw [hn_pow]
        _ ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt (t / (2 * Real.pi)) * (C * (1 + |v|)) *
              ((Real.pi * Real.sqrt 2 / 2) * Real.exp (-(Real.pi / 4) * |v|)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hRv (by positivity))
              hmk (norm_nonneg _) (by positivity)
        _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) *
              (K₀ * ((1 + |v|) * Real.exp (-(Real.pi / 4) * |v|))) := by
            dsimp only [K₀]; ring
  have hbase_int : Integrable (fun v : ℝ ↦
      K₀ * ((1 + |v|) * Real.exp (-(Real.pi / 4) * |v|))) volume := by
    have h0 := integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) 0
    have h1 := integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) 1
    refine ((h0.add h1).const_mul K₀).congr (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [Pi.add_apply, pow_zero, pow_one, one_mul]; ring
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := by
    intro n
    by_cases hn : n = 0
    · have : F n = fun _ ↦ 0 := by funext v; simp [F, hn]
      rw [this]; exact integrable_zero _ _ _
    · have hcont : Continuous (F n) := by
        dsimp only [F]; simp only [hn, ↓reduceIte]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have h1 : Continuous (fun v : ℝ ↦
            ((Real.sqrt (t / (2 * Real.pi)) / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I)) :=
          Continuous.const_cpow (by fun_prop)
            (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
        have h2 : Continuous (fun v : ℝ ↦ gammaRatio4 t (1 + (v : ℂ) * I)) :=
          continuous_gammaRatio4_line t
        have h3 : Continuous (fun v : ℝ ↦ mellinKernel4 (1 + (v : ℂ) * I)) := by
          refine continuous_iff_continuousAt.mpr fun v ↦ ?_
          have hne := sin_pi_div_four_ne_zero_of_abs_re_lt_two (w := 1 + (v : ℂ) * I)
            (by simp) (fun h0 ↦ by have := congrArg Complex.re h0; simp at this)
          have hfun : (fun x : ℝ ↦ mellinKernel4 (1 + (x : ℂ) * I)) =
              fun x : ℝ ↦ ((Real.pi / 4 : ℝ) : ℂ) /
                Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * (1 + (x : ℂ) * I)) := by
            funext x; exact mellinKernel4_def _
          rw [hfun]
          exact ContinuousAt.div continuousAt_const
            (Complex.continuous_sin.comp (by fun_prop : Continuous fun x : ℝ ↦
              ((Real.pi / 4 : ℝ) : ℂ) * (1 + (x : ℂ) * I))).continuousAt hne
        exact continuous_const.mul ((h1.mul h2).mul h3)
      exact (hbase_int.const_mul _).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall (hF_norm_le n))
  have hF_sum : Summable (fun n : ℕ ↦ ∫ v : ℝ, ‖F n v‖) := by
    have hdom_sum : Summable (fun n : ℕ ↦
        (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ))) *
          ∫ v : ℝ, K₀ * ((1 + |v|) * Real.exp (-(Real.pi / 4) * |v|))) := by
      refine Summable.mul_right _ ?_
      refine (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).congr_cofinite ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [Filter.eventually_ne_atTop 0] with n hn using by simp [hn]
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun v ↦ norm_nonneg _)
      (fun n ↦ ?_) hdom_sum
    calc ∫ v : ℝ, ‖F n v‖
        ≤ ∫ v : ℝ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ))) *
            (K₀ * ((1 + |v|) * Real.exp (-(Real.pi / 4) * |v|))) :=
          integral_mono (hF_int n).norm (hbase_int.const_mul _) (hF_norm_le n)
      _ = _ := integral_const_mul _ _
  have hswap := (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have hpt_fun : (fun v : ℝ ↦
      completedRiemannZeta (((1 / 2 : ℂ) + (t : ℂ) * I) + (1 + (v : ℂ) * I)) /
        (‖Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ : ℝ) *
        afeKernel (1 + (v : ℂ) * I)) = fun v : ℝ ↦ ∑' n : ℕ, F n v :=
    funext hpt_tsum
  rw [hpt_fun, hswap, ← tsum_mul_left]
  have hsumm_term : Summable (fun n : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, F n v) := by
    refine Summable.of_norm ?_
    have h1 : Summable (fun n : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ v : ℝ, ‖F n v‖) :=
      hF_sum.mul_left _
    refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  rw [Complex.re_tsum hsumm_term]
  congr 1; funext n
  by_cases hn : n = 0
  · simp [F, hn]
  · simp only [hn, ↓reduceIte, F]
    rw [integral_const_mul]
    congr 1
    ring

end PaperLib.NumberTheory.ApproxFunctionalEq
