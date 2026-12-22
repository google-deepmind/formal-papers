module

public import PaperLib.NumericalAnalysis.Approximation.DeSinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Infinite Sinc Discretization Error Bounds on Analytic Strips

This module establishes the general contour-integral representation and $L^1$-boundary
discretization error bound for the infinite Whittaker cardinal (Sinc) series
$\sum_{k \in \mathbb{Z}} F(k h)\,\mathrm{sinc}((x - k h)/h)$ when $F$ is holomorphic on an open
horizontal strip $\{\zeta \in \mathbb{C} : |\mathrm{Im}\,\zeta| < d\}$ and satisfies grid
norm summability, horizontal strip boundedness, and horizontal $L^1$ integrability on
$\mathrm{Im}\,\zeta = \pm b$ for $0 < b < d$.

## Main declarations

* `Approximation.sincKer`, `Approximation.sincKer_def`: Cauchy--Sinc contour kernel
  $\frac{F(\zeta)\sin(\pi x / h)}{(\zeta - x)\sin(\pi \zeta / h)}$.
* `Approximation.summable_deSincInf_of_summable_norm`,
  `Approximation.continuous_deSincInf_of_summable_norm`: grid summability and continuity of
  `Approximation.deSincInf` from grid norm summability.
* `Approximation.norm_sincKer_horiz_le`, `Approximation.integrable_sincKer_horiz`: horizontal line
  pointwise bound and Bochner integrability of the Sinc contour kernel.
* `Approximation.sub_deSincInf_eq_contour`, `Approximation.ae_sub_deSincInf_eq_contour`: exact
  horizontal-contour integral representation of $F(x) - \sum_{k \in \mathbb{Z}} F(k h)
  \mathrm{sinc}((x - k h)/h)$ away from grid points and almost everywhere on $\mathbb{R}$.
* `Approximation.norm_sub_deSincInf_le_of_strip`: strip $L^1$ discretization error bound.
* `Approximation.norm_sub_deSincInf_exp_neg_sq_le`,
  `Approximation.not_summable_deSincInf_const_one`:
  Gaussian positive witness and constant-function negative witness.

## Source correspondence

Follows classical Sinc approximation theory (F. Stenger, *Numerical Methods Based on Sinc and
Analytic Functions*, Springer, 1993, Ch. 3; J. Lund and K. L. Bowers, *Sinc Methods for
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

/-! ### 1. Sinc Contour Kernel and Series Convergence -/

/-- Cauchy--Sinc contour kernel
$\frac{F(\zeta)\,\sin(\pi x / h)}{(\zeta - x)\,\sin(\pi \zeta / h)}$ associated with a function
`F`, step size `h`, and evaluation point `x`. -/
noncomputable def sincKer (F : ℂ → ℂ) (h x ζ : ℂ) : ℂ :=
  (F ζ * Complex.sin ((Real.pi : ℂ) * x / h)) /
    ((ζ - x) * Complex.sin ((Real.pi : ℂ) * ζ / h))

/-- Defining formula for `Approximation.sincKer`. -/
theorem sincKer_def (F : ℂ → ℂ) (h x ζ : ℂ) :
    sincKer F h x ζ =
      (F ζ * Complex.sin ((Real.pi : ℂ) * x / h)) /
        ((ζ - x) * Complex.sin ((Real.pi : ℂ) * ζ / h)) := by rfl

/-- Summability of the infinite Sinc series terms
$k \mapsto F(k h)\,\mathrm{sinc}((x - k h)/h)$ assuming grid norm summability
$\sum_{k \in \mathbb{Z}} \|F(k h)\| < \infty$. -/
theorem summable_deSincInf_of_summable_norm {F : ℂ → ℂ} {h : ℝ}
    (hsum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖)) (x : ℝ) :
    Summable (fun k : ℤ ↦ F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ)) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_normSinc_le_one _)

/-- Continuity of the infinite Sinc series $x \mapsto \sum_{k \in \mathbb{Z}} F(k h)\,
\mathrm{sinc}((x - k h)/h)$ on $\mathbb{R}$ assuming `h ≠ 0` and grid norm summability. -/
theorem continuous_deSincInf_of_summable_norm {F : ℂ → ℂ} {h : ℝ}
    (hh : h ≠ 0) (hsum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖)) :
    Continuous (fun x : ℝ ↦ deSincInf F h x) := by
  simp_rw [deSincInf_def]
  refine continuous_tsum (fun k ↦ ?_) hsum (fun k x ↦ ?_)
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_normSinc.comp ((continuous_id.sub continuous_const).div continuous_const
        fun _ ↦ hh)))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_normSinc_le_one _)

/-! ### 2. Trigonometric Lower Bounds and Horizontal Kernel Estimates -/

private lemma re_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private lemma im_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private lemma sq_norm_complex_sin (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hsin : Complex.sin z =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by
    have hz := Complex.sin_add_mul_I (z.re : ℂ) (z.im : ℂ)
    rw [Complex.re_add_im] at hz
    rw [hz, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
    push_cast; ring
  rw [Complex.sq_norm, hsin, Complex.normSq_apply, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
  have h1 : Real.cos z.re ^ 2 + Real.sin z.re ^ 2 = 1 := Real.cos_sq_add_sin_sq z.re
  have h2 : Real.cosh z.im ^ 2 = 1 + Real.sinh z.im ^ 2 := Real.cosh_sq' z.im
  nlinarith

private lemma abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs, sq_norm_complex_sin]
  linarith [sq_nonneg (Real.sin z.re)]

private lemma one_le_norm_sin_of_abs_sin_re_eq_one {z : ℂ} (h : |Real.sin z.re| = 1) :
    1 ≤ ‖Complex.sin z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [one_pow, sq_norm_complex_sin, ← sq_abs (Real.sin z.re), h, one_pow]
  linarith [sq_nonneg (Real.sinh z.im)]

private lemma norm_sin_ofReal_pi_mul_div_le_one (x h : ℝ) :
    ‖Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ))‖ ≤ 1 := by
  rw [show (Real.pi : ℂ) * (x : ℂ) / (h : ℂ) = ((Real.pi * x / h : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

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

/-- Pointwise upper bound on the Sinc contour kernel along horizontal lines $\zeta = t + (\pm b) i$
with $b > 0$ and $h > 0$:
$\|\mathrm{sincKer}(F, h, x, t + \mathrm{sgn}\,b\,i)\| \le
(b\,\sinh(\pi b / h))^{-1}\,\|F(t + \mathrm{sgn}\,b\,i)\|$. -/
theorem norm_sincKer_horiz_le {F : ℂ → ℂ} {h x b sgn : ℝ}
    (hh : 0 < h) (hb0 : 0 < b) (hsgn : |sgn| = 1) (t : ℝ) :
    ‖sincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ ≤
      (b * Real.sinh (Real.pi * b / h))⁻¹ *
        ‖F ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)‖ := by
  have hsb_abs : |sgn * b| = b := by rw [abs_mul, hsgn, one_mul, abs_of_pos hb0]
  have hsinh_pos : 0 < Real.sinh (Real.pi * b / h) := Real.sinh_pos_iff.mpr (by positivity)
  rw [sincKer_def, norm_div, norm_mul, norm_mul]
  have hsub_ge : b ≤ ‖((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ)‖ := by
    simpa [hsb_abs] using
      Complex.abs_im_le_norm (((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ))
  have hsin_ge : Real.sinh (Real.pi * b / h) ≤
      ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) /
        (h : ℂ))‖ := by
    simpa [hsb_abs] using sinh_pi_div_le_norm_sin t (sgn * b) h hh
  have hnum_le := mul_le_of_le_one_right
    (norm_nonneg (F ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)))
    (norm_sin_ofReal_pi_mul_div_le_one x h)
  have hden_ge := mul_le_mul hsub_ge hsin_ge hsinh_pos.le (norm_nonneg _)
  exact (div_le_div₀ (norm_nonneg _) hnum_le (mul_pos hb0 hsinh_pos) hden_ge).trans_eq
    (div_eq_inv_mul _ _)

/-- Bochner integrability of the Sinc contour kernel along horizontal lines
$\zeta = t + \mathrm{sgn}\,b\,i$ with $b \in (0, d)$ and $|\mathrm{sgn}| = 1$, assuming $F$ is
holomorphic on the strip $|\mathrm{Im}\,\zeta| < d$ and integrable along the same horizontal
line. -/
theorem integrable_sincKer_horiz {F : ℂ → ℂ} {d h x b sgn : ℝ}
    (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d) (hsgn : |sgn| = 1)
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d})
    (hF_int : Integrable (fun t : ℝ ↦ F ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I))) :
    Integrable (fun t : ℝ ↦ sincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)) := by
  have hb0 : 0 < b := hb.1
  have hsb_abs : |sgn * b| = b := by rw [abs_mul, hsgn, one_mul, abs_of_pos hb0]
  have hsb_lt : |sgn * b| < d := hsb_abs.symm ▸ hb.2
  have hsinh_pos : 0 < Real.sinh (Real.pi * b / h) := Real.sinh_pos_iff.mpr (by positivity)
  have hcont : Continuous
      (fun t : ℝ ↦ sincKer F h x ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I)) := by
    simp_rw [sincKer_def]
    refine Continuous.div (Continuous.mul
        (hF_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by simpa using hsb_lt)
        continuous_const)
      (Continuous.mul (by fun_prop) (Complex.continuous_sin.comp (by fun_prop))) fun t ↦ ?_
    have hne1 : ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) - (x : ℂ) ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, sub_zero] at him
      rcases mul_eq_zero.mp him with hs0 | hb0
      · simp [hs0] at hsgn
      · exact hb.1.ne' hb0
    have hne2 : Complex.sin ((Real.pi : ℂ) * ((t : ℂ) + ((sgn * b : ℝ) : ℂ) * Complex.I) /
        (h : ℂ)) ≠ 0 := by
      intro h0
      have hlb := sinh_pi_div_le_norm_sin t (sgn * b) h hh
      rw [h0, norm_zero, hsb_abs] at hlb
      linarith
    exact mul_ne_zero hne1 hne2
  exact (hF_int.norm.const_mul (b * Real.sinh (Real.pi * b / h))⁻¹).mono'
    hcont.aestronglyMeasurable
    (ae_of_all _ fun t ↦ norm_sincKer_horiz_le hh hb.1 hsgn t)

/-! ### 3. Residue Computation on Expanding Rectangles -/

private lemma tendsto_sum_symmetricIcc {α : Type*} [NormedAddCommGroup α] {a : ℤ → α}
    (ha : Summable a) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), a k) atTop (𝓝 (∑' k : ℤ, a k)) := by
  have hIcc : Tendsto (fun K : ℕ ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun K hK k hk ↦ Finset.mem_Icc.mpr ?_⟩
    have hnat : k.natAbs ≤ K := (Finset.le_sup hk).trans hK
    omega
  exact ha.hasSum.comp hIcc

private lemma analyticAt_of_im_lt {F : ℂ → ℂ} {d : ℝ}
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d}) {ζ : ℂ} (hζ : |ζ.im| < d) :
    AnalyticAt ℂ F ζ :=
  hF_diff.analyticAt
    ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hζ)

private lemma analyticAt_sin_pi_mul_div (h : ℝ) (hh : 0 < h) (ζ : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w / (h : ℂ))) ζ :=
  Complex.analyticAt_sin.comp
    ((analyticAt_const.mul analyticAt_id).div analyticAt_const (Complex.ofReal_ne_zero.mpr hh.ne'))

private lemma sincKer_residue_at_x {F : ℂ → ℂ} {d h x : ℝ}
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d}) (hd0 : 0 < d) (hh : 0 < h)
    (hsin_x_ne : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) ≠ 0) :
    MeromorphicAt (sincKer F h x) (x : ℂ) ∧
      TauCeti.Contour.residue (sincKer F h x) (x : ℂ) = F (x : ℂ) := by
  have hG_eq : sincKer F h x = fun ζ ↦
      (F ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) /
        Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ))) / (ζ - (x : ℂ)) := by
    ext ζ; rw [sincKer_def, div_div, mul_comm (ζ - (x : ℂ))]
  have hg_ana : AnalyticAt ℂ
      (fun ζ ↦ F ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) /
        Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ))) (x : ℂ) :=
    ((analyticAt_of_im_lt hF_diff (by simpa using hd0)).mul analyticAt_const).div
      (analyticAt_sin_pi_mul_div h hh (x : ℂ)) hsin_x_ne
  have hh_ana : AnalyticAt ℂ (fun ζ : ℂ ↦ ζ - (x : ℂ)) (x : ℂ) :=
    analyticAt_id.sub analyticAt_const
  have hder : deriv (fun ζ : ℂ ↦ ζ - (x : ℂ)) (x : ℂ) = 1 :=
    ((hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)).deriv
  rw [hG_eq]
  refine ⟨hg_ana.meromorphicAt.fun_div hh_ana.meromorphicAt, ?_⟩
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg_ana hh_ana (sub_self _)
    (by rw [hder]; exact one_ne_zero), hder, div_one]
  field_simp [hsin_x_ne]

private lemma sincKer_residue_at_grid {F : ℂ → ℂ} {d h x : ℝ}
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d}) (hd0 : 0 < d) (hh : 0 < h)
    (hx : ∀ k : ℤ, x ≠ k * h) (k : ℤ) :
    MeromorphicAt (sincKer F h x) ((k * h : ℝ) : ℂ) ∧
      TauCeti.Contour.residue (sincKer F h x) ((k * h : ℝ) : ℂ) =
        -(F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ)) := by
  have hG_eq : sincKer F h x = fun ζ ↦
      (F ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) / (ζ - (x : ℂ))) /
        Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)) := by
    ext ζ; rw [sincKer_def, div_div]
  have hsx : ((k * h : ℝ) : ℂ) - (x : ℂ) ≠ 0 :=
    fun h0 ↦ hx k (Complex.ofReal_inj.mp (sub_eq_zero.mp h0)).symm
  have hg_ana : AnalyticAt ℂ
      (fun ζ ↦ F ζ * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) / (ζ - (x : ℂ)))
      ((k * h : ℝ) : ℂ) :=
    ((analyticAt_of_im_lt hF_diff (by simpa using hd0)).mul analyticAt_const).div
      (analyticAt_id.sub analyticAt_const) hsx
  have hh_ana := analyticAt_sin_pi_mul_div h hh ((k * h : ℝ) : ℂ)
  rw [hG_eq]
  refine ⟨hg_ana.meromorphicAt.fun_div hh_ana.meromorphicAt, ?_⟩
  have harg_k : (Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ) = (k : ℂ) * (Real.pi : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
  have hh0 : Complex.sin ((Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ)) = 0 := by
    rw [harg_k]; exact_mod_cast Real.sin_int_mul_pi k
  have hlin : HasDerivAt (fun ζ : ℂ ↦ (Real.pi : ℂ) * ζ / (h : ℂ))
      ((Real.pi : ℂ) / (h : ℂ)) ((k * h : ℝ) : ℂ) := by
    convert (hasDerivAt_id ((k * h : ℝ) : ℂ)).const_mul ((Real.pi : ℂ) / (h : ℂ)) using 1
    · ext ζ; dsimp; ring
    · ring
  have hhd : HasDerivAt (fun ζ : ℂ ↦ Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)))
      (Complex.cos ((Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ)) * ((Real.pi : ℂ) / (h : ℂ)))
      ((k * h : ℝ) : ℂ) := (Complex.hasDerivAt_sin _).comp _ hlin
  set c : ℂ := Complex.cos ((Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ))
  have hcos_ne : c ≠ 0 := by
    dsimp [c]
    rw [harg_k, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
    intro h0; have hc0 := Complex.ofReal_eq_zero.mp h0
    have h1 := Real.abs_cos_int_mul_pi k; rw [hc0, abs_zero] at h1; norm_num at h1
  have hder_ne : deriv (fun ζ : ℂ ↦ Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)))
      ((k * h : ℝ) : ℂ) ≠ 0 := by
    rw [hhd.deriv]
    exact mul_ne_zero hcos_ne (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (Complex.ofReal_ne_zero.mpr hh.ne'))
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg_ana hh_ana hh0 hder_ne, hhd.deriv]
  have hsin_shift : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) =
      Complex.sin ((Real.pi * ((x - k * h) / h) : ℝ) : ℂ) * c := by
    have hsplit : (Real.pi : ℂ) * (x : ℂ) / (h : ℂ) =
        ((Real.pi * ((x - k * h) / h) : ℝ) : ℂ) +
          (Real.pi : ℂ) * ((k * h : ℝ) : ℂ) / (h : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']; ring
    rw [hsplit, Complex.sin_add, hh0, mul_zero, add_zero]
  rw [normSinc_of_ne_zero (div_ne_zero (sub_ne_zero.mpr (hx k)) hh.ne'), Complex.ofReal_div,
    Complex.ofReal_sin, hsin_shift]
  set Sx : ℂ := Complex.sin ((Real.pi * ((x - k * h) / h) : ℝ) : ℂ)
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hxkh_c : (x : ℂ) - (k : ℂ) * (h : ℂ) ≠ 0 :=
    fun h0 ↦ hx k (Complex.ofReal_inj.mp (by push_cast; linear_combination h0))
  have hden_c : ((Real.pi * ((x - k * h) / h) : ℝ) : ℂ) =
      (Real.pi : ℂ) * (((x : ℂ) - (k : ℂ) * (h : ℂ)) / (h : ℂ)) := by push_cast; rfl
  rw [hden_c, show ((k * h : ℝ) : ℂ) - (x : ℂ) = -((x : ℂ) - (k : ℂ) * (h : ℂ)) by push_cast; ring,
    show ((k * h : ℝ) : ℂ) = (k : ℂ) * (h : ℂ) by push_cast; rfl]
  field_simp [hcos_ne, hpi_c, hh_c, hxkh_c]

private lemma sincKer_rect_eq {F : ℂ → ℂ} {d h x b : ℝ}
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d}) (hh : 0 < h)
    (hx : ∀ k : ℤ, x ≠ k * h) (hb : b ∈ Set.Ioo 0 d)
    (hsin_x_ne : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) ≠ 0)
    {K : ℕ} (hXK : |x| < ((K : ℝ) + 1 / 2) * h) :
    let X := ((K : ℝ) + 1 / 2) * h
    F (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ t in (-X)..X, sincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
          (∫ t in (-X)..X, sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-b)..b, sincKer F h x ((X : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-b)..b,
            sincKer F h x (((-X : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
  intro X
  have hX_pos : 0 < X := by dsimp [X]; positivity
  let zK : ℂ := -(X : ℂ) - (b : ℂ) * Complex.I
  let wK : ℂ := (X : ℂ) + (b : ℂ) * Complex.I
  let U : Set ℂ := {ζ : ℂ | |ζ.re| < ((K : ℝ) + 3 / 4) * h ∧ |ζ.im| < d}
  let S : Finset ℂ :=
    insert (x : ℂ) ((Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)))
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hRect_sub : Complex.Rectangle zK wK ⊆ U := fun ζ hζ ↦
    ⟨(abs_le.mpr (by simpa [zK, wK, Set.uIcc_of_le (by linarith : -X ≤ X)] using hζ.1)).trans_lt
        (by dsimp [X]; linarith),
      (abs_le.mpr (by
        simpa [zK, wK, Set.uIcc_of_le (by linarith [hb.1] : -b ≤ b)] using hζ.2)).trans_lt hb.2⟩
  have hsin_zero_mem : ∀ {ζ : ℂ}, ζ ∈ U → Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)) = 0 →
      ζ ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)) := by
    intro ζ hζU hsin0; rw [Complex.sin_eq_zero_iff] at hsin0; obtain ⟨k, hk⟩ := hsin0
    have hζ_eq : ζ = ((k * h : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      push_cast; field_simp [hpi, hh'] at hk ⊢; rw [hk]
    have hre_lt : |(k : ℝ)| * h < ((K : ℝ) + 3 / 4) * h := by
      simpa [hζ_eq, abs_mul, abs_of_pos hh] using hζU.1
    have hk_abs : |(k : ℝ)| < (K : ℝ) + 3 / 4 := by
      simpa [mul_div_cancel_right₀ _ hh.ne'] using (lt_div_iff₀ hh).mpr hre_lt
    have hnat : k.natAbs < K + 1 := by
      have hreal : (k.natAbs : ℝ) < (K : ℝ) + 1 := by
        have hcast : |(k : ℝ)| = (k.natAbs : ℝ) := by simp [← Int.cast_abs]
        linarith
      exact_mod_cast hreal
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr (by omega), hζ_eq.symm⟩
  have hG_diff : DifferentiableOn ℂ (sincKer F h x) (U \ (S : Set ℂ)) := fun ζ hζ ↦ by
    have hζ_ne_x : ζ - (x : ℂ) ≠ 0 := sub_ne_zero.mpr fun heq ↦ hζ.2 (by simp [S, heq])
    have hζ_sin_ne : Complex.sin ((Real.pi : ℂ) * ζ / (h : ℂ)) ≠ 0 :=
      fun h0 ↦ hζ.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hsin_zero_mem hζ.1 h0)))
    have hF_at := hF_diff.differentiableAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hζ.1.2)
    rw [show sincKer F (h : ℂ) (x : ℂ) = fun w : ℂ ↦
        (F w * Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ))) /
          ((w - (x : ℂ)) * Complex.sin ((Real.pi : ℂ) * w / (h : ℂ))) from
      funext (sincKer_def F (h : ℂ) (x : ℂ))]
    exact ((hF_at.mul (differentiableAt_const _)).div
      ((differentiableAt_id.sub (differentiableAt_const _)).mul
        (analyticAt_sin_pi_mul_div h hh ζ).differentiableAt)
      (mul_ne_zero hζ_ne_x hζ_sin_ne)).differentiableWithinAt
  have hS_interior : ∀ s ∈ S, s ∈ Set.Ioo zK.re wK.re ×ℂ Set.Ioo zK.im wK.im := fun s hs ↦ by
    have hzre : zK.re = -X := by simp [zK]
    have hwre : wK.re = X := by simp [wK]
    have hzim : zK.im = -b := by simp [zK]
    have hwim : wK.im = b := by simp [wK]
    rw [Complex.mem_reProdIm, hzre, hwre, hzim, hwim]
    dsimp [X] at *
    rcases Finset.mem_insert.mp hs with rfl | hs_img
    · exact ⟨⟨by simpa using (abs_lt.mp hXK).1, by simpa using (abs_lt.mp hXK).2⟩,
        ⟨by simpa using neg_lt_zero.mpr hb.1, by simpa using hb.1⟩⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs_img
      have hk_nat : (k.natAbs : ℝ) ≤ K := by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; exact_mod_cast (by omega : k.natAbs ≤ K)
      have hkh_abs : |(k : ℝ) * h| < ((K : ℝ) + 1 / 2) * h := by
        rw [abs_mul, abs_of_pos hh]
        have hkab : |(k : ℝ)| ≤ K := by simpa [← Int.cast_abs] using hk_nat
        nlinarith
      exact ⟨⟨by simpa using (abs_lt.mp hkh_abs).1, by simpa using (abs_lt.mp hkh_abs).2⟩,
        ⟨by simpa using neg_lt_zero.mpr hb.1, by simpa using hb.1⟩⟩
  have hoff :
      ∀ t ∈ Set.uIcc (0 : ℝ) 4, Complex.rectBoundary zK wK t ∉ (S : Set ℂ) := fun t _ hmem ↦ by
    have hint : Complex.rectBoundary zK wK t ∈ interior (Complex.Rectangle zK wK) := by
      rw [Complex.interior_rectangle (by simp [zK, wK]; linarith)
        (by simp [zK, wK]; linarith [hb.1])]
      exact hS_interior _ hmem
    exact disjoint_left.1 disjoint_interior_frontier hint (Complex.rectBoundary_mem_frontier t)
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hG_diff
    (Complex.isPiecewiseC1On_rectBoundary zK wK).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp) hoff
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hx_not_img : (x : ℂ) ∉
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)) := by
    intro hmem; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact hx k (Complex.ofReal_inj.mp hk).symm
  have hinj : Function.Injective (fun k : ℤ ↦ ((k * h : ℝ) : ℂ)) := fun _ _ heq ↦ by
    exact_mod_cast mul_right_cancel₀ hh.ne' (Complex.ofReal_inj.mp heq)
  have hsum_eval :
      (∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary zK wK) 0 4 s *
          TauCeti.Contour.residue (sincKer F h x) s) =
        F (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ) := by
    have hwn : ∀ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary zK wK) 0 4 s *
        TauCeti.Contour.residue (sincKer F h x) s =
        TauCeti.Contour.residue (sincKer F h x) s := fun s hs ↦ by
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (hS_interior s hs), one_mul]
    rw [Finset.sum_congr rfl hwn, Finset.sum_insert hx_not_img,
      Finset.sum_image (fun _ _ _ _ heq ↦ hinj heq),
      (sincKer_residue_at_x hF_diff (hb.1.trans hb.2) hh hsin_x_ne).2]
    simp_rw [(sincKer_residue_at_grid hF_diff (hb.1.trans hb.2) hh hx _).2,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hrect_split := Complex.integral_rectBoundary (z := zK) (w := wK)
    (f := sincKer F h x) (hG_diff.continuousOn.mono fun ζ hζ ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle _ _).frontier_subset hζ), fun hS ↦ by
        have := hS_interior ζ (Finset.mem_coe.mp hS)
        rw [← Complex.interior_rectangle (by simp [zK, wK]; linarith)
          (by simp [zK, wK]; linarith [hb.1])] at this
        exact disjoint_left.1 disjoint_interior_frontier this hζ⟩)
  have hzre : zK.re = -X := by simp [zK]
  have hwre : wK.re = X := by simp [wK]
  have hzim : zK.im = -b := by simp [zK]
  have hwim : wK.im = b := by simp [wK]
  rw [hres_thm] at hrect_split
  simp only [smul_eq_mul] at hrect_split
  rw [hsum_eval, hzre, hwre, hzim, hwim] at hrect_split
  have hrect_clean :
      (2 * (Real.pi : ℂ) * Complex.I) *
          (F (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ)) =
        (∫ t in (-X)..X, sincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
          (∫ t in (-X)..X, sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-b)..b, sincKer F h x ((X : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-b)..b,
            sincKer F h x (((-X : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    simpa [sub_eq_add_neg, neg_mul, Complex.ofReal_mul] using hrect_split
  rw [← hrect_clean, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

private lemma sincKer_vert_tendsto_zero {F : ℂ → ℂ} {h x b M : ℝ}
    (hh : 0 < h) (hb0 : 0 < b) (hM : ∀ ζ : ℂ, |ζ.im| ≤ b → ‖F ζ‖ ≤ M)
    {sgn : ℝ} (hsgn : |sgn| = 1) :
    Tendsto (fun K : ℕ ↦
        ∫ y in (-b)..b, sincKer F h x (((sgn * (((K : ℝ) + 1 / 2) * h) : ℝ) : ℂ) +
          (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  let X : ℕ → ℝ := fun K ↦ ((K : ℝ) + 1 / 2) * h
  have hM_nn : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0 (by simp [hb0.le]))
  have hX_top : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hh
  have hlim_bound : Tendsto (fun K : ℕ ↦ (2 * b * M) / (X K - |x|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (by simpa [sub_eq_add_neg] using hX_top.atTop_add (tendsto_const_nhds (x := -|x|)))
  refine squeeze_zero_norm' ?_ hlim_bound
  filter_upwards [hX_top (Filter.Ioi_mem_atTop |x|)] with K (hXK : |x| < X K)
  have hside : ∀ y ∈ Set.uIoc (-b) b,
      ‖sincKer F h x (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M / (X K - |x|) := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hF_le := hM (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      (by simpa [im_ofReal_add_mul_I] using abs_le.mpr ⟨hy.1.le, hy.2⟩)
    have hsub_ge : X K - |x| ≤ ‖((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I - (x : ℂ)‖ := by
      have hre := Complex.abs_re_le_norm (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I - (x : ℂ))
      rw [show (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I - (x : ℂ)).re = sgn * X K - x by
        simp] at hre
      have htri := abs_sub_abs_le_abs_sub (sgn * X K) x
      rw [abs_mul, hsgn, one_mul, abs_of_pos (by dsimp [X]; positivity)] at htri
      exact htri.trans hre
    have hsin_ge : 1 ≤ ‖Complex.sin ((Real.pi : ℂ) *
        (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ))‖ := by
      refine one_le_norm_sin_of_abs_sin_re_eq_one ?_
      have hre_eq : ((Real.pi : ℂ) * (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ)).re =
          sgn * (Real.pi * ((K : ℝ) + 1 / 2)) := by
        have hce : (Real.pi : ℂ) * (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (h : ℂ) =
            ((sgn * (Real.pi * ((K : ℝ) + 1 / 2)) : ℝ) : ℂ) +
              ((Real.pi * y / h : ℝ) : ℂ) * Complex.I := by
          dsimp [X]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
        rw [hce]; exact re_ofReal_add_mul_I _ _
      have hsin_sgn : |Real.sin (sgn * (Real.pi * ((K : ℝ) + 1 / 2)))| =
          |Real.sin (Real.pi * ((K : ℝ) + 1 / 2))| := by
        rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl <;> simp
      rw [hre_eq, hsin_sgn, mul_add, mul_one_div, mul_comm Real.pi (K : ℝ),
        Real.sin_add_pi_div_two]
      simpa using Real.abs_cos_int_mul_pi K
    rw [sincKer_def, norm_div, norm_mul, norm_mul]
    exact div_le_div₀ hM_nn ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_sin_ofReal_pi_mul_div_le_one x h)).trans hF_le) (sub_pos.mpr hXK)
      ((le_mul_of_one_le_right (sub_pos.mpr hXK).le hsin_ge).trans
        (mul_le_mul_of_nonneg_right hsub_ge (norm_nonneg _)))
  change ‖∫ y in (-b)..b, sincKer F h x (((sgn * X K : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hside).trans_eq ?_
  rw [show |b - -b| = 2 * b by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring]; ring

private lemma inv_two_sinh_eq (u : ℝ) :
    (2 * Real.sinh u)⁻¹ = Real.exp (-u) / (1 - Real.exp (-2 * u)) := by
  have hsinh_exp : 2 * Real.sinh u = Real.exp u * (1 - Real.exp (-2 * u)) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show 2 * ((Real.exp u - Real.exp (-u)) / 2) = Real.exp u - Real.exp (-u) by ring,
      mul_sub, mul_one, h1]
  rw [hsinh_exp, Real.exp_neg, div_eq_mul_inv, mul_inv, mul_comm (Real.exp u)⁻¹]

/-! ### 4. Contour Identity and Strip Discretization Error Bound -/

/-- Horizontal contour representation of the infinite Sinc discretization error away from the
interpolation grid: if $F$ is holomorphic on $|\mathrm{Im}\,\zeta| < d$, grid-norm summable,
bounded on $|\mathrm{Im}\,\zeta| \le b$, and $L^1$-integrable along $\mathrm{Im}\,\zeta = \pm b$
for $b \in (0, d)$, then for any $x \in \mathbb{R} \setminus h\mathbb{Z}$,
$F(x) - \sum_{k \in \mathbb{Z}} F(k h)\,\mathrm{sinc}((x - k h)/h) =
\frac{1}{2\pi i}\left(\int_{\mathbb{R}} \mathrm{sincKer}(F, h, x, t - b i)\,dt -
\int_{\mathbb{R}} \mathrm{sincKer}(F, h, x, t + b i)\,dt\right)$. -/
theorem sub_deSincInf_eq_contour {F : ℂ → ℂ} {d h x b : ℝ}
    (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d)
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d})
    (hF_sum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖))
    (hF_bdd : ∃ M : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ b → ‖F ζ‖ ≤ M)
    (hF_bot : Integrable (fun t : ℝ ↦ F ((t : ℂ) - (b : ℂ) * Complex.I)))
    (hF_top : Integrable (fun t : ℝ ↦ F ((t : ℂ) + (b : ℂ) * Complex.I)))
    (hx : ∀ k : ℤ, x ≠ k * h) :
    F (x : ℂ) - deSincInf F h x =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ t : ℝ, sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)) -
          ∫ t : ℝ, sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) := by
  obtain ⟨M, hM⟩ := hF_bdd
  have hsin_x_ne : Complex.sin ((Real.pi : ℂ) * (x : ℂ) / (h : ℂ)) ≠ 0 := by
    intro h0; rw [Complex.sin_eq_zero_iff] at h0; obtain ⟨k, hk⟩ := h0
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hceq : (x : ℂ) = ((k * h : ℝ) : ℂ) := by
      push_cast; field_simp [hpi, hh'] at hk ⊢; rw [hk]
    exact hx k (Complex.ofReal_inj.mp hceq)
  have hF_bot' :
      Integrable (fun t : ℝ ↦ F ((t : ℂ) + (((-1 : ℝ) * b : ℝ) : ℂ) * Complex.I)) := by
    refine hF_bot.congr (ae_of_all _ fun t ↦ ?_)
    exact congrArg F (by push_cast; ring)
  have hF_top' :
      Integrable (fun t : ℝ ↦ F ((t : ℂ) + (((1 : ℝ) * b : ℝ) : ℂ) * Complex.I)) := by
    simpa using hF_top
  have hint_bot : Integrable (fun t : ℝ ↦ sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)) := by
    have hbot := integrable_sincKer_horiz (x := x) hh hb (sgn := -1) (by norm_num) hF_diff hF_bot'
    refine hbot.congr (ae_of_all _ fun t ↦ ?_)
    exact congrArg (sincKer F h x) (by push_cast; ring)
  have hint_top : Integrable (fun t : ℝ ↦ sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) := by
    simpa using integrable_sincKer_horiz (x := x) hh hb (sgn := 1) (by norm_num) hF_diff hF_top'
  let X : ℕ → ℝ := fun K ↦ ((K : ℝ) + 1 / 2) * h
  have hX_top : Tendsto X atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hh
  have hrect_id : ∀ᶠ K : ℕ in atTop,
      F (x : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          F ((k * h : ℝ) : ℂ) * (normSinc ((x - k * h) / h) : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ t in (-X K)..(X K), sincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
            (∫ t in (-X K)..(X K), sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (-b)..b, sincKer F h x ((X K : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-b)..b,
              sincKer F h x (((-X K : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
    filter_upwards [hX_top (Filter.Ioi_mem_atTop |x|)] with K hXK
    exact sincKer_rect_eq hF_diff hh hx hb hsin_x_ne hXK
  have hvert_p := sincKer_vert_tendsto_zero (x := x) hh hb.1 hM (sgn := 1) (by norm_num)
  have hvert_m := sincKer_vert_tendsto_zero (x := x) hh hb.1 hM (sgn := -1) (by norm_num)
  have hlim_rhs :
      Tendsto (fun K : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ t in (-X K)..(X K), sincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) -
            (∫ t in (-X K)..(X K), sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (-b)..b, sincKer F h x ((X K : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-b)..b,
              sincKer F h x (((-X K : ℝ) : ℂ) + (y : ℂ) * Complex.I))))
        atTop (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ t : ℝ, sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)) -
            ∫ t : ℝ, sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)))) := by
    have hbot_eq : (fun t : ℝ ↦ sincKer F h x ((t : ℂ) + (-(b : ℂ) * Complex.I))) =
        fun t : ℝ ↦ sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I) := by
      ext t; ring_nf
    rw [hbot_eq]
    have h3 : Tendsto (fun K : ℕ ↦ Complex.I * ∫ y in (-b)..b,
        sincKer F h x ((X K : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa [X, mul_zero] using (tendsto_const_nhds (x := Complex.I)).mul hvert_p
    have h4 : Tendsto (fun K : ℕ ↦ Complex.I * ∫ y in (-b)..b,
        sincKer F h x (((-X K : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa [X, mul_zero] using (tendsto_const_nhds (x := Complex.I)).mul hvert_m
    simpa [add_zero, sub_zero] using (((intervalIntegral_tendsto_integral hint_bot
        (tendsto_neg_atTop_atBot.comp hX_top) hX_top).sub
      (intervalIntegral_tendsto_integral hint_top
        (tendsto_neg_atTop_atBot.comp hX_top) hX_top)).add h3 |>.sub h4).const_mul
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  rw [deSincInf_def]
  exact tendsto_nhds_unique ((tendsto_const_nhds.sub (tendsto_sum_symmetricIcc
    (summable_deSincInf_of_summable_norm hF_sum x))).congr' hrect_id) hlim_rhs

/-- Almost-everywhere horizontal contour representation of the infinite Sinc discretization error
on $\mathbb{R}$ under the hypotheses of `Approximation.sub_deSincInf_eq_contour`. -/
theorem ae_sub_deSincInf_eq_contour {F : ℂ → ℂ} {d h b : ℝ}
    (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d)
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d})
    (hF_sum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖))
    (hF_bdd : ∃ M : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ b → ‖F ζ‖ ≤ M)
    (hF_bot : Integrable (fun t : ℝ ↦ F ((t : ℂ) - (b : ℂ) * Complex.I)))
    (hF_top : Integrable (fun t : ℝ ↦ F ((t : ℂ) + (b : ℂ) * Complex.I))) :
    ∀ᵐ x : ℝ, F (x : ℂ) - deSincInf F h x =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ t : ℝ, sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)) -
          ∫ t : ℝ, sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) := by
  have hnull : (Set.range (fun k : ℤ ↦ (k : ℝ) * h))ᶜ ∈ MeasureTheory.ae (volume : Measure ℝ) :=
    MeasureTheory.compl_mem_ae_iff.mpr
      ((Set.countable_range (fun k : ℤ ↦ (k : ℝ) * h)).measure_zero _)
  refine Filter.eventually_of_mem hnull fun x hx ↦ ?_
  have hx' : ∀ k : ℤ, x ≠ (k : ℝ) * h := fun k heq ↦ hx ⟨k, heq.symm⟩
  exact sub_deSincInf_eq_contour hh hb hF_diff hF_sum hF_bdd hF_bot hF_top hx'

/-- General strip $L^1$ error bound for the infinite Sinc series: under holomorphy on
$|\mathrm{Im}\,\zeta| < d$, grid norm summability, horizontal strip boundedness on
$|\mathrm{Im}\,\zeta| \le b$, and horizontal $L^1$ integrability along $\mathrm{Im}\,\zeta = \pm b$
with $b \in (0, d)$ and $h > 0$,
$\left\|F(x) - \sum_{k \in \mathbb{Z}} F(k h)\,\mathrm{sinc}\!\left(\frac{x - k h}{h}\right)
\right\| \le \frac{e^{-\pi b / h}}{\pi b (1 - e^{-2\pi b / h})}
\left(\int_{\mathbb{R}} \|F(t - b i)\|\,dt + \int_{\mathbb{R}} \|F(t + b i)\|\,dt\right)$
for every $x \in \mathbb{R}$. -/
theorem norm_sub_deSincInf_le_of_strip {F : ℂ → ℂ} {d h b : ℝ}
    (hh : 0 < h) (hb : b ∈ Set.Ioo 0 d)
    (hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d})
    (hF_sum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖))
    (hF_bdd : ∃ M : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ b → ‖F ζ‖ ≤ M)
    (hF_bot : Integrable (fun t : ℝ ↦ F ((t : ℂ) - (b : ℂ) * Complex.I)))
    (hF_top : Integrable (fun t : ℝ ↦ F ((t : ℂ) + (b : ℂ) * Complex.I)))
    (x : ℝ) :
    ‖F (x : ℂ) - deSincInf F h x‖ ≤
      (Real.exp (-Real.pi * b / h) / (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
        ((∫ t : ℝ, ‖F ((t : ℂ) - (b : ℂ) * Complex.I)‖) +
          ∫ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖) := by
  have hb0 : 0 < b := hb.1
  have hexp_pos : 0 < 1 - Real.exp (-2 * Real.pi * b / h) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by
      rw [show -2 * Real.pi * b / h = -(2 * Real.pi * b / h) by ring]
      exact neg_lt_zero.mpr (by positivity)))
  by_cases hx : ∃ k : ℤ, x = k * h
  · obtain ⟨k, rfl⟩ := hx
    rw [deSincInf_mul_intCast F hh.ne' k, sub_self, norm_zero]
    have h1 : 0 ≤ ∫ t : ℝ, ‖F ((t : ℂ) - (b : ℂ) * Complex.I)‖ :=
      MeasureTheory.integral_nonneg (fun _ ↦ norm_nonneg _)
    have h2 : 0 ≤ ∫ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖ :=
      MeasureTheory.integral_nonneg (fun _ ↦ norm_nonneg _)
    positivity
  · push Not at hx
    have hF_bot' :
        Integrable (fun t : ℝ ↦ F ((t : ℂ) + (((-1 : ℝ) * b : ℝ) : ℂ) * Complex.I)) := by
      refine hF_bot.congr (ae_of_all _ fun t ↦ ?_)
      exact congrArg F (by push_cast; ring)
    have hF_top' :
        Integrable (fun t : ℝ ↦ F ((t : ℂ) + (((1 : ℝ) * b : ℝ) : ℂ) * Complex.I)) := by
      simpa using hF_top
    have hint_bot : Integrable (fun t : ℝ ↦ sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)) := by
      have hbot := integrable_sincKer_horiz (x := x) hh hb (sgn := -1) (by norm_num) hF_diff hF_bot'
      refine hbot.congr (ae_of_all _ fun t ↦ ?_)
      exact congrArg (sincKer F h x) (by push_cast; ring)
    have hint_top : Integrable (fun t : ℝ ↦ sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)) := by
      simpa using integrable_sincKer_horiz (x := x) hh hb (sgn := 1) (by norm_num) hF_diff hF_top'
    have hpt_bot : ∀ t : ℝ,
        ‖sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)‖ ≤
          (b * Real.sinh (Real.pi * b / h))⁻¹ * ‖F ((t : ℂ) - (b : ℂ) * Complex.I)‖ := by
      intro t
      have hle := norm_sincKer_horiz_le (F := F) (x := x) hh hb0 (sgn := -1) (by norm_num) t
      rwa [show ((t : ℂ) + (((-1 : ℝ) * b : ℝ) : ℂ) * Complex.I) =
        (t : ℂ) - (b : ℂ) * Complex.I by push_cast; ring] at hle
    have hpt_top : ∀ t : ℝ,
        ‖sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)‖ ≤
          (b * Real.sinh (Real.pi * b / h))⁻¹ * ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖ := by
      intro t
      simpa using norm_sincKer_horiz_le (F := F) (x := x) hh hb0 (sgn := 1) (by norm_num) t
    have hL1_bot : ∫ t : ℝ, ‖sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)‖ ≤
        (b * Real.sinh (Real.pi * b / h))⁻¹ *
          ∫ t : ℝ, ‖F ((t : ℂ) - (b : ℂ) * Complex.I)‖ := by
      have hm := integral_mono hint_bot.norm
        (hF_bot.norm.const_mul (b * Real.sinh (Real.pi * b / h))⁻¹) hpt_bot
      rwa [MeasureTheory.integral_const_mul] at hm
    have hL1_top : ∫ t : ℝ, ‖sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        (b * Real.sinh (Real.pi * b / h))⁻¹ *
          ∫ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖ := by
      have hm := integral_mono hint_top.norm
        (hF_top.norm.const_mul (b * Real.sinh (Real.pi * b / h))⁻¹) hpt_top
      rwa [MeasureTheory.integral_const_mul] at hm
    have heq := sub_deSincInf_eq_contour hh hb hF_diff hF_sum hF_bdd hF_bot hF_top hx
    have hnorm_2piI : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hnorm_diff :
        ‖(∫ t : ℝ, sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)) -
            ∫ t : ℝ, sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)‖ ≤
          (∫ t : ℝ, ‖sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)‖) +
            ∫ t : ℝ, ‖sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_integral_le_integral_norm _)
        (norm_integral_le_integral_norm _))
    have hsinh_pos : 0 < Real.sinh (Real.pi * b / h) := Real.sinh_pos_iff.mpr (by positivity)
    have hkey := inv_two_sinh_eq (Real.pi * b / h)
    rw [show -(Real.pi * b / h) = -Real.pi * b / h by ring,
      show -2 * (Real.pi * b / h) = -2 * Real.pi * b / h by ring] at hkey
    set c : ℝ := (b * Real.sinh (Real.pi * b / h))⁻¹
    set Lbot : ℝ := ∫ t : ℝ, ‖F ((t : ℂ) - (b : ℂ) * Complex.I)‖
    set Ltop : ℝ := ∫ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖
    rw [heq, norm_mul, norm_inv, hnorm_2piI]
    calc (2 * Real.pi)⁻¹ *
          ‖(∫ t : ℝ, sincKer F h x ((t : ℂ) - (b : ℂ) * Complex.I)) -
            ∫ t : ℝ, sincKer F h x ((t : ℂ) + (b : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ * (c * Lbot + c * Ltop) :=
          mul_le_mul_of_nonneg_left (hnorm_diff.trans (add_le_add hL1_bot hL1_top)) (by positivity)
      _ = ((Real.pi * b)⁻¹ * (2 * Real.sinh (Real.pi * b / h))⁻¹) * (Lbot + Ltop) := by
          dsimp [c]; ring
      _ = (Real.exp (-Real.pi * b / h) / (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
            (Lbot + Ltop) := by
          rw [hkey]
          field_simp [Real.pi_ne_zero, hb0.ne', hexp_pos.ne']

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

private lemma integrable_exp_neg_abs : Integrable (fun t : ℝ ↦ Real.exp (-|t|)) := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-t)) t :=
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
    linarith [Set.indicator_nonneg (s := Set.Ici (0 : ℝ)) (fun s _ ↦ (Real.exp_pos (-s)).le) (-t)]
  · rw [abs_of_nonpos ht, show H (-t) = Real.exp (-(-t)) from
      Set.indicator_of_mem (neg_nonneg.mpr ht) _]
    linarith [Set.indicator_nonneg (s := Set.Ici (0 : ℝ)) (fun s _ ↦ (Real.exp_pos (-s)).le) t]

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

/-- Positive `[Nontrivial]` witness: the Gaussian $F(\zeta) = e^{-\zeta^2}$ satisfies all strip
hypotheses of `Approximation.norm_sub_deSincInf_le_of_strip` on $d = 1$, $b = 1/2$, and $h = 1$,
yielding the explicit strip $L^1$ discretization bound. -/
theorem norm_sub_deSincInf_exp_neg_sq_le (x : ℝ) :
    ‖Complex.exp (-((x : ℂ) ^ 2)) - deSincInf (fun ζ : ℂ ↦ Complex.exp (-(ζ ^ 2))) 1 x‖ ≤
      (Real.exp (-Real.pi * (1 / 2) / 1) /
        (Real.pi * (1 / 2) * (1 - Real.exp (-2 * Real.pi * (1 / 2) / 1)))) *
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
  exact norm_sub_deSincInf_le_of_strip (F := F) (d := 1) (h := 1) (b := 1 / 2)
    one_pos (by constructor <;> norm_num) hF_diff hF_sum hF_bdd hF_bot hF_top x

/-- Negative `[Nontrivial]` witness: the constant function `1` fails grid norm summability for
every `h : ℝ` as well as Sinc series summability at `x = 1 / 2`, `h = 1`. -/
theorem not_summable_deSincInf_const_one :
    (∀ h : ℝ, ¬ Summable (fun k : ℤ ↦ ‖(fun _ : ℂ ↦ (1 : ℂ)) ((k * h : ℝ) : ℂ)‖)) ∧
      ¬ Summable (fun k : ℤ ↦
        (fun _ : ℂ ↦ (1 : ℂ)) ((k * (1 : ℝ) : ℝ) : ℂ) *
          (normSinc (((1 / 2 : ℝ) - k * 1) / 1) : ℂ)) := by
  refine ⟨fun h hsum ↦ ?_, fun hsum ↦ ?_⟩
  · have ht := hsum.tendsto_cofinite_zero
    simp only [norm_one] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  · have hre : Summable (fun k : ℤ ↦ normSinc ((1 / 2 : ℝ) - (k : ℝ))) := by
      simpa using Complex.reCLM.summable hsum
    have habs := hre.abs.comp_injective Int.ofNat_injective
    have hge : ∀ n : ℕ, 1 / (Real.pi * ((n : ℝ) + 1)) ≤
        |normSinc ((1 / 2 : ℝ) - ((n : ℕ) : ℝ))| := fun n ↦ by
      have hne : (1 / 2 : ℝ) - (n : ℝ) ≠ 0 := by
        intro h0
        have h2 : (1 : ℝ) = 2 * (n : ℝ) := by linarith
        have hnat : 1 = 2 * n := by exact_mod_cast h2
        omega
      have hcos : |Real.cos ((n : ℝ) * Real.pi)| = 1 := by
        simpa using Real.abs_cos_int_mul_pi n
      rw [normSinc_of_ne_zero hne, abs_div, mul_sub, mul_one_div, mul_comm Real.pi (n : ℝ),
        Real.sin_pi_div_two_sub, hcos, one_div, one_div]
      have hpos : 0 < |Real.pi / 2 - (n : ℝ) * Real.pi| := by
        rw [show Real.pi / 2 - (n : ℝ) * Real.pi = Real.pi * ((1 / 2 : ℝ) - n) by ring]
        exact abs_pos.mpr (mul_ne_zero Real.pi_ne_zero hne)
      refine inv_anti₀ hpos ?_
      rw [show Real.pi / 2 - (n : ℝ) * Real.pi = Real.pi * ((1 / 2 : ℝ) - n) by ring,
        abs_mul, abs_of_pos Real.pi_pos]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    have hhar : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
      have hscaled := (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hge habs).mul_left Real.pi
      refine hscaled.congr fun n ↦ ?_
      field_simp [Real.pi_ne_zero]
    have hhar' : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      hhar.congr fun n ↦ by push_cast; rfl
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hhar')

end Approximation

end
