module

public import PaperLib.NumericalAnalysis.Approximation.SincStrip
public import PaperLib.Analysis.SpecialFunctions.SineIntegral

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strip Error Bounds for Indefinite Sinc Quadrature

This module establishes the exponentially decaying $L^1$-boundary discretization error bound for
infinite indefinite Sinc quadrature
$\sum_{k \in \mathbb{Z}} F(k h)\,h\,\left(\frac{1}{2} +
\frac{1}{\pi}\mathrm{Si}\!\left(\frac{\pi(\xi - k h)}{h}\right)\right)
\approx \int_{-\infty}^{\xi} F(x)\,dx$
for functions $F$ analytic on a horizontal strip
$\{\zeta \in \mathbb{C} : |\mathrm{Im}\,\zeta| < d\}$
satisfying grid norm summability, horizontal strip boundedness, and horizontal $L^1$ integrability
along $\mathrm{Im}\,\zeta = \pm b$ for $b \in (0, d)$.

## Main declarations

* `Approximation.sincIndefInf`, `Approximation.sincIndefInf_def`: infinite indefinite Sinc
  quadrature series and its defining formula.
* `Approximation.abs_one_half_add_sineIntegral_div_pi_le`: uniform bound
  $|1/2 + \mathrm{Si}(u)/\pi| \le 1 + 2/\pi$.
* `Approximation.summable_sincIndefInf_of_summable_norm`: unconditional summability of the
  indefinite Sinc series from grid norm summability.
* `Approximation.tendsto_intervalIntegral_normSinc`: improper integral limit
  $\lim_{A \to -\infty} \int_A^\xi \mathrm{sinc}((x - k h)/h)\,dx =
  h\,(1/2 + \mathrm{Si}(\pi(\xi - k h)/h)/\pi)$.
* `Approximation.norm_intervalIntegral_sub_deSincInf_le`: uniform strip $L^1$ bound for the
  integrated discretization error $\int_A^\xi (F(x) - (\mathcal{S}_h F)(x))\,dx$.
* `Approximation.norm_integral_Iic_sub_sincIndefInf_le`: strip $L^1$ error bound for indefinite
  Sinc quadrature on $(-\infty, \xi]$.
* `Approximation.norm_integral_Iic_sub_sincIndefInf_exp_neg_sq_le`: explicit Gaussian bound.

## Source correspondence

Follows classical Sinc indefinite quadrature theory (F. Stenger, *Numerical Methods Based on Sinc
and Analytic Functions*, Springer, 1993, Ch. 3; J. Lund and K. L. Bowers, *Sinc Methods for
Quadrature and Differential Equations*, SIAM, 1992, Ch. 2).

## References

* Tomoaki Okayama, Ryota Hara, Shun'ichi Goto, *Error analyses of Sinc-collocation methods for
  exponential decay initial value problems*, arXiv:2306.15175 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open Complex Real Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Approximation

/-! ### 1. Indefinite Sinc Series and Basis Integrals -/

/-- Infinite indefinite Sinc quadrature series
$\sum_{k \in \mathbb{Z}} F(k h)\,h\,\left(\frac{1}{2} +
\frac{1}{\pi}\mathrm{Si}\!\left(\frac{\pi(\xi - k h)}{h}\right)\right)$. -/
noncomputable def sincIndefInf (F : ℂ → ℂ) (h ξ : ℝ) : ℂ :=
  ∑' k : ℤ, F ((k * h : ℝ) : ℂ) *
    ((h * (1 / 2 + Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) / Real.pi) : ℝ) : ℂ)

/-- Defining formula for `Approximation.sincIndefInf`. -/
theorem sincIndefInf_def (F : ℂ → ℂ) (h ξ : ℝ) :
    sincIndefInf F h ξ =
      ∑' k : ℤ, F ((k * h : ℝ) : ℂ) *
        ((h * (1 / 2 + Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) / Real.pi) :
          ℝ) : ℂ) := by rfl

/-- Uniform bound on the indefinite Sinc quadrature weights:
$|1/2 + \mathrm{Si}(u)/\pi| \le 1 + 2/\pi$ for every $u \in \mathbb{R}$. -/
theorem abs_one_half_add_sineIntegral_div_pi_le (u : ℝ) :
    |1 / 2 + Real.sineIntegral u / Real.pi| ≤ 1 + 2 / Real.pi := by
  have hsi : |Real.sineIntegral u| ≤ Real.pi / 2 + 2 := Real.abs_sineIntegral_le u
  have hdiv : |Real.sineIntegral u / Real.pi| ≤ 1 / 2 + 2 / Real.pi := by
    rw [abs_div, abs_of_pos Real.pi_pos]
    calc |Real.sineIntegral u| / Real.pi
        ≤ (Real.pi / 2 + 2) / Real.pi := div_le_div_of_nonneg_right hsi Real.pi_pos.le
      _ = 1 / 2 + 2 / Real.pi := by field_simp [Real.pi_ne_zero]
  calc |1 / 2 + Real.sineIntegral u / Real.pi|
      ≤ |(1 / 2 : ℝ)| + |Real.sineIntegral u / Real.pi| := abs_add_le _ _
    _ = 1 / 2 + |Real.sineIntegral u / Real.pi| := by norm_num
    _ ≤ 1 / 2 + (1 / 2 + 2 / Real.pi) := by linarith
    _ = 1 + 2 / Real.pi := by ring

/-- Unconditional summability of the infinite indefinite Sinc quadrature series assuming grid
norm summability $\sum_{k \in \mathbb{Z}} \|F(k h)\| < \infty$. -/
theorem summable_sincIndefInf_of_summable_norm {F : ℂ → ℂ} {h : ℝ}
    (hsum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖)) (ξ : ℝ) :
    Summable (fun k : ℤ ↦ F ((k * h : ℝ) : ℂ) *
      ((h * (1 / 2 + Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) / Real.pi) :
        ℝ) : ℂ)) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hsum.mul_left (|h| * (1 + 2 / Real.pi))))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hw := abs_one_half_add_sineIntegral_div_pi_le (Real.pi * (ξ - (k : ℝ) * h) / h)
  calc ‖F ((k * h : ℝ) : ℂ)‖ *
        (|h| * |1 / 2 + Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) / Real.pi|)
      ≤ ‖F ((k * h : ℝ) : ℂ)‖ * (|h| * (1 + 2 / Real.pi)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (abs_nonneg h)) (norm_nonneg _)
    _ = |h| * (1 + 2 / Real.pi) * ‖F ((k * h : ℝ) : ℂ)‖ := by ring

private lemma intervalIntegral_normSinc_eq {h : ℝ} (hh : 0 < h) (k : ℤ) (A ξ : ℝ) :
    ∫ x in A..ξ, normSinc ((x - (k : ℝ) * h) / h) =
      (h / Real.pi) * Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) -
        (h / Real.pi) * Real.sineIntegral (Real.pi * (A - (k : ℝ) * h) / h) := by
  let g : ℝ → ℝ := fun x ↦ (h / Real.pi) * Real.sineIntegral (Real.pi * (x - (k : ℝ) * h) / h)
  have hg_deriv : ∀ x ∈ [[A, ξ]], HasDerivAt g (normSinc ((x - (k : ℝ) * h) / h)) x := by
    intro x _
    have hu : HasDerivAt (fun y : ℝ ↦ Real.pi * (y - (k : ℝ) * h) / h) (Real.pi / h) x := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id x).sub_const ((k : ℝ) * h)).const_mul Real.pi).div_const h
    have hcomp := (Real.hasDerivAt_sineIntegral (Real.pi * (x - (k : ℝ) * h) / h)).comp x hu
    have hscale := hcomp.const_mul (h / Real.pi)
    refine hscale.congr_deriv ?_
    rw [normSinc_def]
    have harg : Real.pi * (x - (k : ℝ) * h) / h = Real.pi * ((x - (k : ℝ) * h) / h) := by ring
    rw [harg]
    field_simp [Real.pi_ne_zero, hh.ne']
  have hint : IntervalIntegrable (fun x : ℝ ↦ normSinc ((x - (k : ℝ) * h) / h)) volume A ξ :=
    (continuous_normSinc.comp ((continuous_id.sub continuous_const).div_const h)).intervalIntegrable
      A ξ
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint

private lemma abs_intervalIntegral_normSinc_le {h : ℝ} (hh : 0 < h) (k : ℤ) (A ξ : ℝ) :
    |∫ x in A..ξ, normSinc ((x - (k : ℝ) * h) / h)| ≤ h * (1 + 4 / Real.pi) := by
  rw [intervalIntegral_normSinc_eq hh k A ξ, ← mul_sub, abs_mul,
    abs_of_pos (div_pos hh Real.pi_pos)]
  have hdiff : |Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) -
      Real.sineIntegral (Real.pi * (A - (k : ℝ) * h) / h)| ≤ Real.pi + 4 := by
    have h1 := Real.abs_sineIntegral_le (Real.pi * (ξ - (k : ℝ) * h) / h)
    have h2 := Real.abs_sineIntegral_le (Real.pi * (A - (k : ℝ) * h) / h)
    exact (abs_sub _ _).trans (by linarith)
  calc (h / Real.pi) * |Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) -
        Real.sineIntegral (Real.pi * (A - (k : ℝ) * h) / h)|
      ≤ (h / Real.pi) * (Real.pi + 4) :=
        mul_le_mul_of_nonneg_left hdiff (div_pos hh Real.pi_pos).le
    _ = h * (1 + 4 / Real.pi) := by field_simp [Real.pi_ne_zero]

/-- Improper integral limit of the normalized Sinc basis function over $(-\infty, \xi]$:
$\lim_{A \to -\infty} \int_A^\xi \mathrm{sinc}\!\left(\frac{x - k h}{h}\right)\,dx =
h\left(\frac{1}{2} + \frac{1}{\pi}\mathrm{Si}\!\left(\frac{\pi(\xi - k h)}{h}\right)\right)$. -/
theorem tendsto_intervalIntegral_normSinc {h : ℝ} (hh : 0 < h) (k : ℤ) (ξ : ℝ) :
    Filter.Tendsto (fun A : ℝ ↦ ∫ x in A..ξ, normSinc ((x - (k : ℝ) * h) / h))
      Filter.atBot
      (nhds (h * (1 / 2 + Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) / Real.pi))) := by
  have harg : Tendsto (fun A : ℝ ↦ Real.pi * (A - (k : ℝ) * h) / h) atBot atBot := by
    have heq : (fun A : ℝ ↦ Real.pi * (A - (k : ℝ) * h) / h) =
        fun A : ℝ ↦ (Real.pi / h) * (A + (-((k : ℝ) * h))) := by
      ext A; ring
    rw [heq]
    exact (tendsto_id.atBot_add tendsto_const_nhds).const_mul_atBot (div_pos Real.pi_pos hh)
  have hsi : Tendsto (fun A : ℝ ↦ Real.sineIntegral (Real.pi * (A - (k : ℝ) * h) / h))
      atBot (𝓝 (-(Real.pi / 2))) :=
    Real.tendsto_sineIntegral_atBot.comp harg
  have hlim : Tendsto (fun A : ℝ ↦
      (h / Real.pi) * Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) -
        (h / Real.pi) * Real.sineIntegral (Real.pi * (A - (k : ℝ) * h) / h))
      atBot
      (𝓝 ((h / Real.pi) * Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) -
        (h / Real.pi) * (-(Real.pi / 2)))) :=
    tendsto_const_nhds.sub (hsi.const_mul (h / Real.pi))
  have hval : (h / Real.pi) * Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) -
      (h / Real.pi) * (-(Real.pi / 2)) =
      h * (1 / 2 + Real.sineIntegral (Real.pi * (ξ - (k : ℝ) * h) / h) / Real.pi) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hval] at hlim
  exact hlim.congr fun A ↦ (intervalIntegral_normSinc_eq hh k A ξ).symm

/-! ### 2. Integration-by-Parts Kernel Bound on Finite Intervals -/

private lemma re_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private lemma im_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private lemma abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hsin : Complex.sin z =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by
    have hz := Complex.sin_add_mul_I (z.re : ℂ) (z.im : ℂ)
    rw [Complex.re_add_im] at hz
    rw [hz, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
    push_cast; ring
  rw [sq_abs, Complex.sq_norm, hsin, Complex.normSq_apply, re_ofReal_add_mul_I,
    im_ofReal_add_mul_I]
  have h1 : Real.cos z.re ^ 2 + Real.sin z.re ^ 2 = 1 := Real.cos_sq_add_sin_sq z.re
  have h2 : Real.cosh z.im ^ 2 = 1 + Real.sinh z.im ^ 2 := Real.cosh_sq' z.im
  nlinarith [sq_nonneg (Real.sin z.re)]

private lemma sinh_pi_div_le_norm_sin (t y h : ℝ) (hh : 0 < h) :
    Real.sinh (Real.pi * |y| / h) ≤
      ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ))‖ := by
  have him := abs_sinh_im_le_norm_sin
    ((Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ))
  have him_eq : ((Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ)).im =
      Real.pi * y / h := by
    rw [show (Real.pi : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ) =
      ((Real.pi * t / h : ℝ) : ℂ) + ((Real.pi * y / h : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact im_ofReal_add_mul_I _ _
  have hsinh_eq : Real.sinh (Real.pi * |y| / h) = |Real.sinh (Real.pi * y / h)| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
    · have hnp : Real.pi * y / h ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hy) hh.le
      rw [abs_of_nonpos hy, mul_neg, neg_div, Real.sinh_neg,
        abs_of_nonpos (Real.sinh_nonpos_iff.mpr hnp)]
  rwa [him_eq, ← hsinh_eq] at him

private lemma inv_two_sinh_eq (u : ℝ) :
    (2 * Real.sinh u)⁻¹ = Real.exp (-u) / (1 - Real.exp (-2 * u)) := by
  have hsinh_exp : 2 * Real.sinh u = Real.exp u * (1 - Real.exp (-2 * u)) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show 2 * ((Real.exp u - Real.exp (-u)) / 2) = Real.exp u - Real.exp (-u) by ring,
      mul_sub, mul_one, h1]
  rw [hsinh_exp, Real.exp_neg, div_eq_mul_inv, mul_inv, mul_comm (Real.exp u)⁻¹]

private lemma norm_cos_ofReal_pi_mul_div_le_one (x h : ℝ) :
    ‖Complex.cos ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ))‖ ≤ 1 := by
  rw [show (Real.pi : ℂ) * (x : ℂ) / (h : ℂ) = ((Real.pi * x / h : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private lemma norm_sub_ofReal_horiz_ge {t x b sgn : ℝ} (hb0 : 0 < b) (hsgn : |sgn| = 1) :
    b ≤ ‖((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ)‖ := by
  have hsb_abs : |sgn * b| = b := by rw [abs_mul, hsgn, one_mul, abs_of_pos hb0]
  simpa [hsb_abs] using
    Complex.abs_im_le_norm (((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ))

private lemma sq_norm_sub_ofReal_horiz {t x b sgn : ℝ} (hsgn : |sgn| = 1) :
    ‖((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ)‖ ^ 2 =
      (t - x) ^ 2 + b ^ 2 := by
  have hsb_sq : (sgn * b) ^ 2 = b ^ 2 := by
    have hsgn2 : sgn ^ 2 = 1 := by
      have h := sq_abs sgn
      rw [hsgn, one_pow] at h
      exact h.symm
    calc (sgn * b) ^ 2 = sgn ^ 2 * b ^ 2 := by ring
      _ = 1 * b ^ 2 := by rw [hsgn2]
      _ = b ^ 2 := one_mul _
  have hsub : ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ) =
      ((t - x : ℝ) : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsub, Complex.sq_norm, Complex.normSq_apply, re_ofReal_add_mul_I, im_ofReal_add_mul_I,
    ← sq, ← sq, hsb_sq]

private lemma integral_inv_add_sq_le {t b A ξ : ℝ} (hb0 : 0 < b) :
    ∫ x in A..ξ, ((t - x) ^ 2 + b ^ 2)⁻¹ ≤ Real.pi / b := by
  let φ : ℝ → ℝ := fun x ↦ (1 / b) * Real.arctan ((x - t) / b)
  have hderiv : ∀ x ∈ [[A, ξ]], HasDerivAt φ (((t - x) ^ 2 + b ^ 2)⁻¹) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ (y - t) / b) (1 / b) x := by
      have hid := ((hasDerivAt_id x).sub_const t).div_const b
      simpa only [id_eq, one_div] using hid
    have hcomp := ((Real.hasDerivAt_arctan ((x - t) / b)).comp x hlin).const_mul (1 / b)
    refine hcomp.congr_deriv ?_
    have hpos : 0 < (t - x) ^ 2 + b ^ 2 := by positivity
    have hden : 1 + ((x - t) / b) ^ 2 ≠ 0 := by positivity
    field_simp [hb0.ne', hden, hpos.ne']
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ ((t - x) ^ 2 + b ^ 2)⁻¹) volume A ξ := by
    refine Continuous.intervalIntegrable ?_ A ξ
    refine Continuous.inv₀ (by fun_prop) fun x ↦ by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Real.arctan ((ξ - t) / b) ≤ Real.pi / 2 :=
    (Real.arctan_lt_pi_div_two _).le
  have h2 : -(Real.pi / 2) ≤ Real.arctan ((A - t) / b) :=
    (Real.neg_pi_div_two_lt_arctan _).le
  dsimp [φ]
  rw [← mul_sub]
  calc (1 / b) * (Real.arctan ((ξ - t) / b) - Real.arctan ((A - t) / b))
      ≤ (1 / b) * (Real.pi / 2 - -(Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = Real.pi / b := by ring

private lemma norm_intervalIntegral_sin_div_sub_le {h b sgn t A ξ : ℝ}
    (hh : 0 < h) (hb0 : 0 < b) (hsgn : |sgn| = 1) (hA : A ≤ ξ) :
    ‖∫ x in A..ξ,
        Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) /
          (((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ))‖ ≤
      (h / b) * (1 + 2 / Real.pi) := by
  let w : ℂ := (t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I
  let u : ℝ → ℂ := fun x ↦ (w - (x : ℂ))⁻¹
  let u' : ℝ → ℂ := fun x ↦ ((w - (x : ℂ)) ^ 2)⁻¹
  let v : ℝ → ℂ := fun x ↦
    -((h / Real.pi : ℝ) : ℂ) * Complex.cos ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ))
  let v' : ℝ → ℂ := fun x ↦ Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ))
  have hw_ne : ∀ x : ℝ, w - (x : ℂ) ≠ 0 := fun x h0 ↦ by
    have hge : b ≤ ‖w - (x : ℂ)‖ := norm_sub_ofReal_horiz_ge hb0 hsgn
    rw [h0, norm_zero] at hge
    linarith
  have hu_deriv : ∀ x ∈ [[A, ξ]], HasDerivAt u (u' x) x := by
    intro x _
    have hsub : HasDerivAt (fun z : ℂ ↦ w - z) (-1) (x : ℂ) := by
      simpa only [id_eq] using (hasDerivAt_id (x : ℂ)).const_sub w
    have hinv := (hsub.inv (hw_ne x)).comp_ofReal
    refine hinv.congr_deriv ?_
    dsimp [u']
    ring
  have hv_deriv : ∀ x ∈ [[A, ξ]], HasDerivAt v (v' x) x := by
    intro x _
    have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z / (h : ℂ))
        ((Real.pi : ℂ) / (h : ℂ)) (x : ℂ) := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (x : ℂ)).const_mul (Real.pi : ℂ)).div_const (h : ℂ)
    have hcos := ((Complex.hasDerivAt_cos _).comp (x : ℂ) hlin).const_mul
      (-((h / Real.pi : ℝ) : ℂ))
    have hreal := hcos.comp_ofReal
    refine hreal.congr_deriv ?_
    dsimp [v']
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    push_cast
    field_simp [hpi, hh']
  have hu'_int : IntervalIntegrable u' volume A ξ := by
    refine Continuous.intervalIntegrable ?_ A ξ
    exact Continuous.inv₀ (Continuous.pow (by fun_prop) 2)
      (fun x ↦ pow_ne_zero 2 (hw_ne x))
  have hv'_int : IntervalIntegrable v' volume A ξ := by
    refine Continuous.intervalIntegrable ?_ A ξ
    exact Complex.continuous_sin.comp (by fun_prop)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have heq : ∫ x in A..ξ, v' x / (w - (x : ℂ)) = ∫ x in A..ξ, u x * v' x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [u]; ring
  rw [heq, hibp]
  have hv_bound : ∀ x : ℝ, ‖v x‖ ≤ h / Real.pi := fun x ↦ by
    dsimp [v]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (div_pos hh Real.pi_pos).le]
    exact mul_le_of_le_one_right (div_pos hh Real.pi_pos).le
      (norm_cos_ofReal_pi_mul_div_le_one x h)
  have huv_bound : ∀ x : ℝ, ‖u x * v x‖ ≤ h / (Real.pi * b) := fun x ↦ by
    dsimp [u]
    rw [norm_mul, norm_inv]
    have hu_le : ‖w - (x : ℂ)‖⁻¹ ≤ b⁻¹ :=
      inv_anti₀ hb0 (norm_sub_ofReal_horiz_ge hb0 hsgn)
    calc ‖w - (x : ℂ)‖⁻¹ * ‖v x‖
        ≤ b⁻¹ * (h / Real.pi) :=
          mul_le_mul hu_le (hv_bound x) (norm_nonneg _) (by positivity)
      _ = h / (Real.pi * b) := by ring
  have hbdry : ‖u ξ * v ξ - u A * v A‖ ≤ 2 * h / (Real.pi * b) := by
    calc ‖u ξ * v ξ - u A * v A‖
        ≤ ‖u ξ * v ξ‖ + ‖u A * v A‖ := norm_sub_le _ _
      _ ≤ h / (Real.pi * b) + h / (Real.pi * b) := add_le_add (huv_bound ξ) (huv_bound A)
      _ = 2 * h / (Real.pi * b) := by ring
  have hint_prod : IntervalIntegrable (fun x : ℝ ↦ ‖u' x * v x‖) volume A ξ := by
    refine Continuous.intervalIntegrable ?_ A ξ
    exact Continuous.norm ((Continuous.inv₀ (Continuous.pow (by fun_prop) 2)
      (fun x ↦ pow_ne_zero 2 (hw_ne x))).mul (Continuous.const_mul
        (Complex.continuous_cos.comp (by fun_prop)) _))
  have hint_maj : IntervalIntegrable (fun x : ℝ ↦ (h / Real.pi) * ((t - x) ^ 2 + b ^ 2)⁻¹)
      volume A ξ := by
    refine Continuous.intervalIntegrable ?_ A ξ
    exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x ↦ by positivity)
  have hpt : ∀ x : ℝ, ‖u' x * v x‖ ≤ (h / Real.pi) * ((t - x) ^ 2 + b ^ 2)⁻¹ := fun x ↦ by
    dsimp [u']
    rw [norm_mul, norm_inv, norm_pow, sq_norm_sub_ofReal_horiz hsgn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hv_bound x) (by positivity)
  have hint_bound : ‖∫ x in A..ξ, u' x * v x‖ ≤ h / b := by
    calc ‖∫ x in A..ξ, u' x * v x‖
        ≤ ∫ x in A..ξ, ‖u' x * v x‖ :=
          intervalIntegral.norm_integral_le_integral_norm hA
      _ ≤ ∫ x in A..ξ, (h / Real.pi) * ((t - x) ^ 2 + b ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on hA hint_prod hint_maj fun x _ ↦ hpt x
      _ = (h / Real.pi) * ∫ x in A..ξ, ((t - x) ^ 2 + b ^ 2)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (h / Real.pi) * (Real.pi / b) :=
          mul_le_mul_of_nonneg_left (integral_inv_add_sq_le hb0) (by positivity)
      _ = h / b := by field_simp [Real.pi_ne_zero]
  calc ‖u ξ * v ξ - u A * v A - ∫ x in A..ξ, u' x * v x‖
      ≤ ‖u ξ * v ξ - u A * v A‖ + ‖∫ x in A..ξ, u' x * v x‖ := norm_sub_le _ _
    _ ≤ 2 * h / (Real.pi * b) + h / b := add_le_add hbdry hint_bound
    _ = (h / b) * (1 + 2 / Real.pi) := by field_simp [Real.pi_ne_zero, hb0.ne']; ring

private lemma integrable_sincKer_prod {F : ℂ → ℂ} {d h b sgn A ξ : ℝ}
    (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d) (hsgn : |sgn| = 1)
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d})
    (hF_int : Integrable (fun t : ℝ ↦ F ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I))) :
    Integrable (Function.uncurry
      (fun x t : ℝ ↦ sincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)))
      ((volume.restrict (Set.uIoc A ξ)).prod volume) := by
  have hb0 : 0 < b := hb.1
  have hsb_abs : |sgn * b| = b := by rw [abs_mul, hsgn, one_mul, abs_of_pos hb0]
  have hsb_lt : |sgn * b| < d := hsb_abs.symm ▸ hb.2
  have hsinh_pos : 0 < Real.sinh (Real.pi * b / h) := Real.sinh_pos_iff.mpr (by positivity)
  have hcont : Continuous (Function.uncurry
      (fun x t : ℝ ↦ sincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I))) := by
    change Continuous (fun p : ℝ × ℝ ↦
      sincKer F h p.1 ((p.2 : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I))
    simp_rw [sincKer_def]
    refine Continuous.div (Continuous.mul
        (hF_diff.continuousOn.comp_continuous (by fun_prop) fun p ↦ by simpa using hsb_lt)
        (Complex.continuous_sin.comp (by fun_prop)))
      (Continuous.mul (by fun_prop) (Complex.continuous_sin.comp (by fun_prop))) fun p ↦ ?_
    have hne1 : ((p.2 : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (p.1 : ℂ) ≠ 0 := by
      intro h0
      have hge := norm_sub_ofReal_horiz_ge (t := p.2) (x := p.1) hb0 hsgn
      rw [h0, norm_zero] at hge
      linarith
    have hne2 : Complex.sin ((Real.pi : ℂ) * ((p.2 : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) /
        (h : ℂ)) ≠ 0 := by
      intro h0
      have hlb := sinh_pi_div_le_norm_sin p.2 (sgn * b) h hh
      rw [h0, norm_zero, hsb_abs] at hlb
      linarith
    exact mul_ne_zero hne1 hne2
  have _ : IsFiniteMeasure (volume.restrict (Set.uIoc A ξ)) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hmaj : Integrable (fun p : ℝ × ℝ ↦
      (b * Real.sinh (Real.pi * b / h))⁻¹ *
        ‖F ((p.2 : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖)
      ((volume.restrict (Set.uIoc A ξ)).prod volume) :=
    (hF_int.norm.const_mul (b * Real.sinh (Real.pi * b / h))⁻¹).comp_snd
      (volume.restrict (Set.uIoc A ξ))
  refine hmaj.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  simpa [Function.uncurry] using norm_sincKer_horiz_le (F := F) (x := p.1) hh hb0 hsgn p.2

private lemma norm_integral_intervalIntegral_sincKer_le {F : ℂ → ℂ} {d h b sgn A ξ : ℝ}
    (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d) (hsgn : |sgn| = 1) (hA : A ≤ ξ)
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d})
    (hF_int : Integrable (fun t : ℝ ↦ F ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I))) :
    IntervalIntegrable
        (fun x : ℝ ↦ ∫ t : ℝ, sincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I))
        volume A ξ ∧
      ‖∫ x in A..ξ, ∫ t : ℝ, sincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ ≤
        (h * (1 + 2 / Real.pi) / (b * Real.sinh (Real.pi * b / h))) *
          ∫ t : ℝ, ‖F ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ := by
  have hb0 : 0 < b := hb.1
  have hsb_abs : |sgn * b| = b := by rw [abs_mul, hsgn, one_mul, abs_of_pos hb0]
  have hsinh_pos : 0 < Real.sinh (Real.pi * b / h) := Real.sinh_pos_iff.mpr (by positivity)
  have hprod := integrable_sincKer_prod (A := A) (ξ := ξ) hh hb hsgn hF_diff hF_int
  have hx_int : IntervalIntegrable
      (fun x : ℝ ↦ ∫ t : ℝ, sincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I))
      volume A ξ := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hA).mpr ?_
    have hl := hprod.integral_prod_left
    rwa [Set.uIoc_of_le hA] at hl
  have ht_int : Integrable
      (fun t : ℝ ↦ ∫ x in A..ξ, sincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)) := by
    have hr := hprod.integral_prod_right
    refine hr.congr (ae_of_all _ fun t ↦ ?_)
    dsimp [Function.uncurry]
    rw [intervalIntegral.integral_of_le hA, Set.uIoc_of_le hA]
  have hswap := MeasureTheory.intervalIntegral_integral_swap hprod
  have hpt : ∀ t : ℝ,
      ‖∫ x in A..ξ, sincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ ≤
        (h * (1 + 2 / Real.pi) / (b * Real.sinh (Real.pi * b / h))) *
          ‖F ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ := fun t ↦ by
    let w : ℂ := (t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I
    have hfactor :
        ∫ x in A..ξ, sincKer F h x w =
          (F w / Complex.sin ((Real.pi : ℂ) * w / (h : ℂ))) *
            ∫ x in A..ξ, Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) / (w - (x : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [sincKer_def, div_eq_mul_inv, mul_inv_rev]
      simp only [div_eq_mul_inv]
      ring
    have hsin_ge : Real.sinh (Real.pi * b / h) ≤
        ‖Complex.sin ((Real.pi : ℂ) * w / (h : ℂ))‖ := by
      simpa [w, hsb_abs] using sinh_pi_div_le_norm_sin t (sgn * b) h hh
    have hpref : ‖F w / Complex.sin ((Real.pi : ℂ) * w / (h : ℂ))‖ ≤
        (Real.sinh (Real.pi * b / h))⁻¹ * ‖F w‖ := by
      rw [norm_div]
      calc ‖F w‖ / ‖Complex.sin ((Real.pi : ℂ) * w / (h : ℂ))‖
          ≤ ‖F w‖ / Real.sinh (Real.pi * b / h) :=
            div_le_div_of_nonneg_left (norm_nonneg _) hsinh_pos hsin_ge
        _ = (Real.sinh (Real.pi * b / h))⁻¹ * ‖F w‖ := by ring
    have hint_sin := norm_intervalIntegral_sin_div_sub_le (t := t) hh hb0 hsgn hA
    rw [hfactor, norm_mul]
    calc ‖F w / Complex.sin ((Real.pi : ℂ) * w / (h : ℂ))‖ *
          ‖∫ x in A..ξ, Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) / (w - (x : ℂ))‖
        ≤ ((Real.sinh (Real.pi * b / h))⁻¹ * ‖F w‖) * ((h / b) * (1 + 2 / Real.pi)) :=
          mul_le_mul hpref hint_sin (norm_nonneg _) (by positivity)
      _ = (h * (1 + 2 / Real.pi) / (b * Real.sinh (Real.pi * b / h))) * ‖F w‖ := by ring
  refine ⟨hx_int, ?_⟩
  rw [hswap]
  have hm := integral_mono ht_int.norm
    (hF_int.norm.const_mul (h * (1 + 2 / Real.pi) / (b * Real.sinh (Real.pi * b / h)))) hpt
  rw [MeasureTheory.integral_const_mul] at hm
  exact (MeasureTheory.norm_integral_le_integral_norm _).trans hm

/-- Uniform strip $L^1$ bound for the integrated infinite Sinc discretization error on a finite
interval $[A, \xi]$:
$\left\|\int_A^\xi \left(F(x) - (\mathcal{S}_h F)(x)\right)\,dx\right\| \le
\frac{h(1 + 2/\pi)\,e^{-\pi b/h}}{\pi b\,(1 - e^{-2\pi b/h})}
\left(\int_{\mathbb{R}} \|F(t - b i)\|\,dt + \int_{\mathbb{R}} \|F(t + b i)\|\,dt\right)$. -/
theorem norm_intervalIntegral_sub_deSincInf_le {F : ℂ → ℂ} {d h b A ξ : ℝ}
    (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d)
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d})
    (hF_sum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖))
    (hF_bdd : ∃ M : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ b → ‖F ζ‖ ≤ M)
    (hF_bot : Integrable (fun t : ℝ ↦ F ((t : ℂ) - (b : ℂ) * Complex.I)))
    (hF_top : Integrable (fun t : ℝ ↦ F ((t : ℂ) + (b : ℂ) * Complex.I)))
    (hA : A ≤ ξ) :
    ‖∫ x in A..ξ, (F (x : ℂ) - deSincInf F h x)‖ ≤
      (h * (1 + 2 / Real.pi) /
          (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
        Real.exp (-Real.pi * b / h) *
        ((∫ t : ℝ, ‖F ((t : ℂ) - (b : ℂ) * Complex.I)‖) +
          ∫ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖) := by
  have hb0 : 0 < b := hb.1
  have hexp_pos : 0 < 1 - Real.exp (-2 * Real.pi * b / h) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by
      rw [show -2 * Real.pi * b / h = -(2 * Real.pi * b / h) by ring]
      exact neg_lt_zero.mpr (by positivity)))
  have hF_bot' :
      Integrable (fun t : ℝ ↦ F ((t : ℂ) + (((-1 : ℝ) * b : ℝ) : ℂ) * Complex.I)) := by
    refine hF_bot.congr (ae_of_all _ fun t ↦ ?_)
    exact congrArg F (by push_cast; ring)
  have hF_top' :
      Integrable (fun t : ℝ ↦ F ((t : ℂ) + (((1 : ℝ) * b : ℝ) : ℂ) * Complex.I)) := by
    simpa using hF_top
  obtain ⟨hint_bot, hle_bot⟩ :=
    norm_integral_intervalIntegral_sincKer_le (A := A) (ξ := ξ) (sgn := -1)
      hh hb (by norm_num) hA hF_diff hF_bot'
  obtain ⟨hint_top, hle_top⟩ :=
    norm_integral_intervalIntegral_sincKer_le (A := A) (ξ := ξ) (sgn := 1)
      hh hb (by norm_num) hA hF_diff hF_top'
  have hbot_congr :
      (fun x : ℝ ↦ ∫ t : ℝ, sincKer F h x ((t : ℂ) + (((-1 : ℝ) * b : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ ↦ ∫ t : ℝ, sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I) := by
    ext x; congr 1 with t; exact congrArg (sincKer F h x) (by push_cast; ring)
  have htop_congr :
      (fun x : ℝ ↦ ∫ t : ℝ, sincKer F h x ((t : ℂ) + (((1 : ℝ) * b : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ ↦ ∫ t : ℝ, sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I) := by
    ext x; congr 1 with t; exact congrArg (sincKer F h x) (by push_cast; ring)
  have hF_bot_norm :
      (∫ t : ℝ, ‖F ((t : ℂ) + (((-1 : ℝ) * b : ℝ) : ℂ) * Complex.I)‖) =
        ∫ t : ℝ, ‖F ((t : ℂ) - (b : ℂ) * Complex.I)‖ := by
    congr 1 with t; exact congrArg (fun z ↦ ‖F z‖) (by push_cast; ring)
  have hF_top_norm :
      (∫ t : ℝ, ‖F ((t : ℂ) + (((1 : ℝ) * b : ℝ) : ℂ) * Complex.I)‖) =
        ∫ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖ := by
    congr 1 with t; exact congrArg (fun z ↦ ‖F z‖) (by push_cast; ring)
  rw [hbot_congr] at hint_bot hle_bot
  rw [htop_congr] at hint_top hle_top
  rw [hF_bot_norm] at hle_bot
  rw [hF_top_norm] at hle_top
  have hae := ae_sub_deSincInf_eq_contour hh hb hF_diff hF_sum hF_bdd hF_bot hF_top
  have hcongr :
      ∫ x in A..ξ, (F (x : ℂ) - deSincInf F h x) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ x in A..ξ, ∫ t : ℝ, sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)) -
            ∫ x in A..ξ, ∫ t : ℝ, sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.mono hae fun x hx _ ↦ hx),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_bot hint_top]
  have hnorm_2piI : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hkey := inv_two_sinh_eq (Real.pi * b / h)
  rw [show -(Real.pi * b / h) = -Real.pi * b / h by ring,
    show -2 * (Real.pi * b / h) = -2 * Real.pi * b / h by ring] at hkey
  set c : ℝ := h * (1 + 2 / Real.pi) / (b * Real.sinh (Real.pi * b / h))
  set Lbot : ℝ := ∫ t : ℝ, ‖F ((t : ℂ) - (b : ℂ) * Complex.I)‖
  set Ltop : ℝ := ∫ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖
  rw [hcongr, norm_mul, norm_inv, hnorm_2piI]
  calc (2 * Real.pi)⁻¹ *
        ‖(∫ x in A..ξ, ∫ t : ℝ, sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)) -
          ∫ x in A..ξ, ∫ t : ℝ, sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * (c * Lbot + c * Ltop) :=
        mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add hle_bot hle_top)) (by positivity)
    _ = ((h * (1 + 2 / Real.pi) / (Real.pi * b)) * (2 * Real.sinh (Real.pi * b / h))⁻¹) *
          (Lbot + Ltop) := by dsimp [c]; ring
    _ = (h * (1 + 2 / Real.pi) / (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
          Real.exp (-Real.pi * b / h) * (Lbot + Ltop) := by
        rw [hkey]
        field_simp [Real.pi_ne_zero, hb0.ne', hexp_pos.ne']

/-! ### 3. Indefinite Sinc Strip Error Bound and Gaussian Example -/

private lemma intervalIntegral_deSincInf_eq_tsum {F : ℂ → ℂ} {h A ξ : ℝ}
    (hsum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖)) (hA : A ≤ ξ) :
    ∫ x in A..ξ, deSincInf F h x =
      ∑' k : ℤ, F ((k * h : ℝ) : ℂ) *
        ((∫ x in A..ξ, normSinc ((x - (k : ℝ) * h) / h) : ℝ) : ℂ) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc A ξ)
  let G : ℤ → ℝ → ℂ := fun k x ↦
    F ((k * h : ℝ) : ℂ) * (normSinc ((x - (k : ℝ) * h) / h) : ℂ)
  have hG_int : ∀ k : ℤ, Integrable (G k) μ := fun k ↦ by
    have hc : Continuous (G k) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_normSinc.comp ((continuous_id.sub continuous_const).div_const h)))
    exact (hc.intervalIntegrable A ξ).1
  have hG_sum : Summable (fun k : ℤ ↦ ∫ x, ‖G k x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (hsum.mul_left (ξ - A))
    have hpt : ∀ x : ℝ, ‖G k x‖ ≤ ‖F ((k * h : ℝ) : ℂ)‖ := fun x ↦ by
      dsimp [G]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_normSinc_le_one _)
    have hmono := integral_mono (hG_int k).norm (integrable_const ‖F ((k * h : ℝ) : ℂ)‖) hpt
    have hconst : ∫ _ : ℝ, ‖F ((k * h : ℝ) : ℂ)‖ ∂μ = (ξ - A) * ‖F ((k * h : ℝ) : ℂ)‖ := by
      simp [μ, Real.volume_real_Ioc_of_le hA, smul_eq_mul]
    exact hmono.trans_eq hconst
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
  have hterm : ∀ k : ℤ, ∫ x, G k x ∂μ =
      F ((k * h : ℝ) : ℂ) * ((∫ x in A..ξ, normSinc ((x - (k : ℝ) * h) / h) : ℝ) : ℂ) :=
    fun k ↦ by
      dsimp [G, μ]
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hA,
        intervalIntegral.integral_ofReal]
  have hsum_fn : (fun x : ℝ ↦ ∑' k : ℤ, G k x) = fun x : ℝ ↦ deSincInf F h x := by
    ext x; exact (deSincInf_def F h x).symm
  rw [intervalIntegral.integral_of_le hA]
  change ∫ x, deSincInf F h x ∂μ = _
  rw [← hsum_fn, ← htsum]
  exact tsum_congr hterm

/-- Strip $L^1$ error bound for infinite indefinite Sinc quadrature on $(-\infty, \xi]$:
under holomorphy on $|\mathrm{Im}\,\zeta| < d$, grid norm summability, horizontal strip
boundedness on $|\mathrm{Im}\,\zeta| \le b$, horizontal $L^1$ integrability along
$\mathrm{Im}\,\zeta = \pm b$ with $b \in (0, d)$ and $h > 0$, and $L^1$ integrability of
$F$ on $(-\infty, \xi]$,
$\left\|\int_{-\infty}^\xi F(x)\,dx - \sum_{k \in \mathbb{Z}} F(k h)\,h\,\left(\frac{1}{2} +
\frac{1}{\pi}\mathrm{Si}\!\left(\frac{\pi(\xi - k h)}{h}\right)\right)\right\| \le
\frac{h(1 + 2/\pi)\,e^{-\pi b/h}}{\pi b\,(1 - e^{-2\pi b/h})}
\left(\int_{\mathbb{R}} \|F(t - b i)\|\,dt + \int_{\mathbb{R}} \|F(t + b i)\|\,dt\right)$. -/
theorem norm_integral_Iic_sub_sincIndefInf_le {F : ℂ → ℂ} {d h b ξ : ℝ}
    (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d)
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d})
    (hF_sum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖))
    (hF_bdd : ∃ M : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ b → ‖F ζ‖ ≤ M)
    (hF_bot : Integrable (fun t : ℝ ↦ F ((t : ℂ) - (b : ℂ) * Complex.I)))
    (hF_top : Integrable (fun t : ℝ ↦ F ((t : ℂ) + (b : ℂ) * Complex.I)))
    (hF_Iic : IntegrableOn (fun x : ℝ ↦ F (x : ℂ)) (Set.Iic ξ)) :
    ‖(∫ x in Set.Iic ξ, F (x : ℂ)) - sincIndefInf F h ξ‖ ≤
      (h * (1 + 2 / Real.pi) /
          (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
        Real.exp (-Real.pi * b / h) *
        ((∫ t : ℝ, ‖F ((t : ℂ) - (b : ℂ) * Complex.I)‖) +
          ∫ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖) := by
  have hlim_F : Tendsto (fun A : ℝ ↦ ∫ x in A..ξ, F (x : ℂ)) atBot
      (𝓝 (∫ x in Set.Iic ξ, F (x : ℂ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Iic ξ hF_Iic tendsto_id
  have hlim_tsum : Tendsto
      (fun A : ℝ ↦ ∑' k : ℤ, F ((k * h : ℝ) : ℂ) *
        ((∫ x in A..ξ, normSinc ((x - (k : ℝ) * h) / h) : ℝ) : ℂ))
      atBot (𝓝 (sincIndefInf F h ξ)) := by
    rw [sincIndefInf_def]
    refine tendsto_tsum_of_dominated_convergence
      (hF_sum.mul_left (h * (1 + 4 / Real.pi))) (fun k ↦ ?_)
      (Filter.Eventually.of_forall fun A k ↦ ?_)
    · exact tendsto_const_nhds.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_intervalIntegral_normSinc hh k ξ))
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖F ((k * h : ℝ) : ℂ)‖ * |∫ x in A..ξ, normSinc ((x - (k : ℝ) * h) / h)|
          ≤ ‖F ((k * h : ℝ) : ℂ)‖ * (h * (1 + 4 / Real.pi)) :=
            mul_le_mul_of_nonneg_left (abs_intervalIntegral_normSinc_le hh k A ξ)
              (norm_nonneg _)
        _ = h * (1 + 4 / Real.pi) * ‖F ((k * h : ℝ) : ℂ)‖ := by ring
  have hlim_de : Tendsto (fun A : ℝ ↦ ∫ x in A..ξ, deSincInf F h x) atBot
      (𝓝 (sincIndefInf F h ξ)) := by
    refine hlim_tsum.congr' ?_
    filter_upwards [eventually_le_atBot ξ] with A hA
    exact (intervalIntegral_deSincInf_eq_tsum hF_sum hA).symm
  have hd0 : 0 < d := hb.1.trans hb.2
  have hF_cont : Continuous (fun x : ℝ ↦ F (x : ℂ)) :=
    hF_diff.continuousOn.comp_continuous Complex.continuous_ofReal fun x ↦ by simpa using hd0
  have hde_cont : Continuous (fun x : ℝ ↦ deSincInf F h x) :=
    continuous_deSincInf_of_summable_norm hh.ne' hF_sum
  have hlim_sub : Tendsto (fun A : ℝ ↦ ‖∫ x in A..ξ, (F (x : ℂ) - deSincInf F h x)‖) atBot
      (𝓝 ‖(∫ x in Set.Iic ξ, F (x : ℂ)) - sincIndefInf F h ξ‖) := by
    have hdiff := (hlim_F.sub hlim_de).norm
    refine hdiff.congr fun A ↦ ?_
    rw [intervalIntegral.integral_sub (hF_cont.intervalIntegrable A ξ)
      (hde_cont.intervalIntegrable A ξ)]
  refine le_of_tendsto hlim_sub ?_
  filter_upwards [eventually_le_atBot ξ] with A hA
  exact norm_intervalIntegral_sub_deSincInf_le hh hb hF_diff hF_sum hF_bdd hF_bot hF_top hA

private lemma integrable_exp_neg_abs : Integrable (fun t : ℝ ↦ Real.exp (-|t|)) := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-t)) t :=
    fun t _ ↦ by simpa using ((hasDerivAt_id t).neg.exp).fun_neg
  have hint_Ioi := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ (Real.exp_pos _).le)
    (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg)
  let H : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-t))
  have hH : Integrable H := (integrable_indicator_iff measurableSet_Ici).mpr
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi)
  refine (hH.add hH.comp_neg).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (-|t|) ≤ H t + H (-t)
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, show H t = Real.exp (-t) from Set.indicator_of_mem ht _]
    linarith [Set.indicator_nonneg (s := Set.Ici (0 : ℝ))
      (fun s _ ↦ (Real.exp_pos (-s)).le) (-t)]
  · rw [abs_of_nonpos ht, show H (-t) = Real.exp (-(-t)) from
      Set.indicator_of_mem (neg_nonneg.mpr ht) _]
    linarith [Set.indicator_nonneg (s := Set.Ici (0 : ℝ))
      (fun s _ ↦ (Real.exp_pos (-s)).le) t]

private lemma norm_exp_neg_sq (ζ : ℂ) :
    ‖Complex.exp (-(ζ ^ 2))‖ = Real.exp (ζ.im ^ 2 - ζ.re ^ 2) := by
  rw [Complex.norm_exp, Complex.neg_re, sq, Complex.mul_re, ← sq, ← sq]
  ring_nf

private lemma norm_exp_neg_sq_ofReal (r : ℝ) :
    ‖Complex.exp (-((r : ℂ) ^ 2))‖ = Real.exp (-(r ^ 2)) := by
  rw [norm_exp_neg_sq, Complex.ofReal_im, Complex.ofReal_re, zero_pow (by norm_num), zero_sub]

private lemma summable_exp_neg_nat : Summable (fun n : ℕ ↦ Real.exp (-(n : ℝ))) :=
  (summable_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))).congr fun n ↦ by
      rw [← Real.exp_natCast_mul]; congr 1; ring

private lemma integrable_exp_neg_sq_horiz (y : ℝ) :
    Integrable (fun t : ℝ ↦ Complex.exp (-(((t : ℂ) + (y : ℂ) * Complex.I) ^ 2))) := by
  refine (integrable_exp_neg_abs.const_mul (Real.exp (y ^ 2 + 1 / 4))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t ↦ ?_)
  rw [norm_exp_neg_sq, re_ofReal_add_mul_I, im_ofReal_add_mul_I, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (|t| - 1 / 2) ^ 2 := sq_nonneg _
  linarith [sq_abs t]

/-- Application of `Approximation.norm_integral_Iic_sub_sincIndefInf_le` to the entire Gaussian
$F(\zeta) = e^{-\zeta^2}$ with $d = 1$, $b = 1/2$, and $h = 1$. -/
theorem norm_integral_Iic_sub_sincIndefInf_exp_neg_sq_le (ξ : ℝ) :
    ‖(∫ x in Set.Iic ξ, Complex.exp (-((x : ℂ) ^ 2))) -
        sincIndefInf (fun ζ : ℂ ↦ Complex.exp (-(ζ ^ 2))) 1 ξ‖ ≤
      (1 * (1 + 2 / Real.pi) /
          (Real.pi * (1 / 2) * (1 - Real.exp (-2 * Real.pi * (1 / 2) / 1)))) *
        Real.exp (-Real.pi * (1 / 2) / 1) *
        ((∫ t : ℝ, ‖Complex.exp (-(((t : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) ^ 2))‖) +
          ∫ t : ℝ, ‖Complex.exp (-(((t : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) ^ 2))‖) := by
  let F : ℂ → ℂ := fun ζ ↦ Complex.exp (-(ζ ^ 2))
  have hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < 1} :=
    (Complex.differentiable_exp.comp (differentiable_id.pow 2).neg).differentiableOn
  have hF_sum : Summable (fun k : ℤ ↦ ‖F ((k * (1 : ℝ) : ℝ) : ℂ)‖) := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) summable_exp_neg_nat
      rw [show (((n : ℤ) : ℝ) * (1 : ℝ)) = (n : ℝ) by push_cast; ring, norm_exp_neg_sq_ofReal]
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) n
      exact Real.exp_le_exp.mpr (by linarith)
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) summable_exp_neg_nat
      rw [show (((-((n : ℤ) + 1) : ℤ) : ℝ) * (1 : ℝ)) = -((n : ℝ) + 1) by push_cast; ring,
        norm_exp_neg_sq_ofReal]
      exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hF_bdd : ∃ M : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ 1 / 2 → ‖F ζ‖ ≤ M := by
    refine ⟨Real.exp (1 / 4), fun ζ hζ ↦ ?_⟩
    rw [norm_exp_neg_sq]
    have him : ζ.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (abs_le.mp hζ).1 (abs_le.mp hζ).2
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg ζ.re])
  have hF_bot : Integrable (fun t : ℝ ↦ F ((t : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I)) := by
    have hbot_eq : (fun t : ℝ ↦ F ((t : ℂ) + (((-1 / 2 : ℝ) : ℂ) * Complex.I))) =
        fun t : ℝ ↦ F ((t : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) := by
      ext t; exact congrArg F (by push_cast; ring)
    rw [← hbot_eq]
    exact integrable_exp_neg_sq_horiz (-1 / 2)
  have hF_top : Integrable (fun t : ℝ ↦ F ((t : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) :=
    integrable_exp_neg_sq_horiz (1 / 2)
  have hF_Iic : IntegrableOn (fun x : ℝ ↦ F (x : ℂ)) (Set.Iic ξ) := by
    have h0 : Integrable (fun x : ℝ ↦ F (x : ℂ)) := by
      simpa [F] using integrable_exp_neg_sq_horiz 0
    exact h0.integrableOn
  exact norm_integral_Iic_sub_sincIndefInf_le (F := F) (d := 1) (h := 1) (b := 1 / 2)
    one_pos (by constructor <;> norm_num) hF_diff hF_sum hF_bdd hF_bot hF_top hF_Iic

end Approximation

end
