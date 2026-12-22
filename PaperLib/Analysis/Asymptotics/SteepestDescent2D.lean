module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Two-Dimensional Complex Gaussian Integrals, Planar Cauchy Contour Shifts, and Steepest Descent

Reusable analytic infrastructure on $\mathbb{R} \times \mathbb{R}$ (with product Lebesgue measure)
for two-dimensional saddle-point asymptotics: exact 2D complex Gaussian integrals and odd-symmetry
cancellation (`schur2D`, `det2D`, `integral_cexp_neg_half_quad2D`,
`setIntegral_ball_odd_mul_even_eq_zero`), 1D and 2D Cauchy contour shifts along imaginary
translations (`integral_shift_imag_1D`, `integral_shift_imag_2D`), and a quantitative 2D
steepest-descent theorem with $O(\lambda^{-2} \mathrm{e}^{\lambda M})$ error
(`saddleContrib2D`, `isBigO_integral_cexp_sub_sum_saddleContrib2D`).

## Main declarations

- `Asymptotics.schur2D`, `Asymptotics.det2D`, `Asymptotics.schur2D_re_pos`,
  `Asymptotics.eq_cpow_half_of_sq_eq_of_re_pos`, `Asymptotics.complex_sqrt_mul_schur2D`,
  `Asymptotics.integrable_cexp_neg_half_quad2D`, `Asymptotics.integral_cexp_neg_half_quad2D`,
  `Asymptotics.integral_cexp_neg_half_mul_quad2D`,
  `Asymptotics.setIntegral_ball_odd_mul_even_eq_zero`.
- `Asymptotics.integral_shift_imag_1D`, `Asymptotics.integral_shift_imag_2D`.
- `Asymptotics.saddleContrib2D`, `Asymptotics.norm_cexp_sub_one_sub_le`,
  `Asymptotics.isBigO_integral_cexp_sub_sum_saddleContrib2D`.
- `Asymptotics.integral_cexp_neg_half_quad2D_identity`, `Asymptotics.not_schur2D_re_pos_indefinite`.

## References

* Inês Aniceto, Job Feldbrugge, Christopher J. Howls, *Which Saddles Contribute? The South-East
  Rule for Multidimensional Integrals*, arXiv:2606.28271 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set Complex
open scoped Topology BigOperators

namespace Asymptotics

/-! ### 1. Exact 2D Complex Gaussian Integrals -/

section ComplexGaussian2D

/-- The Schur complement $c - b^2 / a$ of a complex symmetric $2 \times 2$ matrix
$\begin{pmatrix} a & b \\ b & c \end{pmatrix}$. -/
@[expose] noncomputable def schur2D (a b c : ℂ) : ℂ := c - b ^ 2 / a

theorem schur2D_def (a b c : ℂ) : schur2D a b c = c - b ^ 2 / a := rfl

@[simp, grind =] theorem schur2D_zero_mid (a c : ℂ) : schur2D a 0 c = c := by simp [schur2D_def]

/-- The Schur complement of $\begin{pmatrix} 1 & 0 \\ 0 & c \end{pmatrix}$ equals $c$. -/
theorem schur2D_one_zero (c : ℂ) : schur2D 1 0 c = c := by simp [schur2D_def]

/-- The determinant $ac - b^2$ of a complex symmetric $2 \times 2$ matrix
$\begin{pmatrix} a & b \\ b & c \end{pmatrix}$. -/
@[expose] def det2D (a b c : ℂ) : ℂ := a * c - b ^ 2

theorem det2D_def (a b c : ℂ) : det2D a b c = a * c - b ^ 2 := rfl

@[simp, grind =] theorem det2D_zero_mid (a c : ℂ) : det2D a 0 c = a * c := by simp [det2D_def]

/-- Determinant of the $2 \times 2$ identity matrix
$\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$. -/
theorem det2D_one_zero_one : det2D 1 0 1 = 1 := by simp [det2D_def]

/-- Product identity $a (c - b^2 / a) = ac - b^2$ relating `schur2D` and `det2D` for $a \neq 0$. -/
theorem mul_schur2D_eq_det2D {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    a * schur2D a b c = det2D a b c := by
  rw [schur2D_def, det2D_def, mul_sub, mul_div_cancel₀ _ ha]

/-- If $\mathrm{Re}\,a > 0$ and $\mathrm{Re}\,a \cdot \mathrm{Re}\,c - (\mathrm{Re}\,b)^2 > 0$,
then the Schur complement $c - b^2 / a$ has strictly positive real part. -/
theorem schur2D_re_pos {a b c : ℂ} (ha : 0 < a.re) (hdet : 0 < a.re * c.re - b.re ^ 2) :
    0 < (schur2D a b c).re := by
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, zero_re] at ha; exact lt_irrefl 0 ha
  have hns_pos : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha_ne
  suffices hmul : 0 < (schur2D a b c).re * Complex.normSq a from
    pos_of_mul_pos_left hmul hns_pos.le
  have hc_pos : 0 < c.re := pos_of_mul_pos_right (by nlinarith [sq_nonneg b.re]) ha.le
  have hident : (schur2D a b c).re * Complex.normSq a = a.re * (a.re * c.re - b.re ^ 2) +
      (c.re * a.im ^ 2 - 2 * b.re * b.im * a.im + a.re * b.im ^ 2) := by
    rw [schur2D_def, sub_re, div_re, Complex.normSq_apply]
    have hns_ne : a.re * a.re + a.im * a.im ≠ 0 := by
      simpa [Complex.normSq_apply] using hns_pos.ne'
    simp only [sq, mul_re, mul_im]; field_simp [hns_ne]; ring
  rw [hident]
  have hquad : 0 ≤ c.re * a.im ^ 2 - 2 * b.re * b.im * a.im + a.re * b.im ^ 2 := by
    nlinarith [sq_nonneg (c.re * a.im - b.re * b.im), mul_nonneg hdet.le (sq_nonneg b.im)]
  linarith [mul_pos ha hdet]

/-- If $w \in \mathbb{C}$ satisfies $w^2 = z$ and $\mathrm{Re}\,w > 0$, then $w = z^{1/2}$. -/
theorem eq_cpow_half_of_sq_eq_of_re_pos {w z : ℂ} (hsq : w ^ 2 = z) (hw : 0 < w.re) :
    w = z ^ (1 / 2 : ℂ) := by
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw; exact lt_irrefl 0 hw
  have harg_lt : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have harg_mul : (w ^ 2).arg = 2 * w.arg := by
    rw [sq, Complex.arg_mul hw_ne hw_ne]; · ring
    · constructor <;> linarith [abs_lt.mp harg_lt]
  have hz_ne : z ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hw_ne
  rw [Complex.cpow_def_of_ne_zero hz_ne]
  have hlog : Complex.log z = 2 * Complex.log w := by
    apply Complex.ext
    · rw [Complex.log_re, show (2 : ℂ) = ↑(2 : ℝ) by norm_num, re_ofReal_mul, Complex.log_re,
        ← hsq, norm_pow]; simp [Real.log_pow]
    · rw [Complex.log_im, show (2 : ℂ) = ↑(2 : ℝ) by norm_num, im_ofReal_mul, Complex.log_im,
        ← hsq, harg_mul]
  rw [hlog, show (2 * Complex.log w) * (1 / 2 : ℂ) = Complex.log w by ring, Complex.exp_log hw_ne]

private lemma cpow_half_props_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    0 < (z ^ (1 / 2 : ℂ)).re ∧ |(z ^ (1 / 2 : ℂ)).arg| < Real.pi / 4 ∧
      (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hlog_im : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) by norm_num, mul_comm, im_ofReal_mul, Complex.log_im]; ring
  have hsq : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, sq, ← Complex.exp_add,
      show Complex.log z * (1 / 2 : ℂ) + Complex.log z * (1 / 2 : ℂ) = Complex.log z by ring,
      Complex.exp_log hz_ne]
  have harg_half : (z ^ (1 / 2 : ℂ)).arg = z.arg / 2 := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.arg_exp, hlog_im]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [abs_lt.mp harg, Real.pi_pos], by linarith [abs_lt.mp harg, Real.pi_pos]⟩
  have habs_half : |(z ^ (1 / 2 : ℂ)).arg| < Real.pi / 4 := by
    rw [harg_half, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hne : z ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz_ne)
  exact ⟨(Complex.abs_arg_lt_pi_div_two_iff.mp
    (habs_half.trans (by linarith [Real.pi_pos]))).resolve_right hne, habs_half, hsq⟩

/-- For $\begin{pmatrix} a & b \\ b & c \end{pmatrix}$ with positive-definite real part,
$w = a^{1/2} (c - b^2/a)^{1/2}$ satisfies $\mathrm{Re}\,w > 0$, $w \ne 0$, $w^2 = ac - b^2$, and
$w = (ac - b^2)^{1/2}$. -/
theorem complex_sqrt_mul_schur2D {a b c : ℂ} (ha : 0 < a.re)
    (hdet : 0 < a.re * c.re - b.re ^ 2) :
    let w : ℂ := a ^ (1 / 2 : ℂ) * (schur2D a b c) ^ (1 / 2 : ℂ)
    0 < w.re ∧ w ≠ 0 ∧ w ^ 2 = det2D a b c ∧ w = (det2D a b c) ^ (1 / 2 : ℂ) := by
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, zero_re] at ha; exact lt_irrefl 0 ha
  have hs_pos : 0 < (schur2D a b c).re := schur2D_re_pos ha hdet
  have hs_ne : schur2D a b c ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_pos; exact lt_irrefl 0 hs_pos
  obtain ⟨_, harg_a, hsq_a⟩ := cpow_half_props_of_re_pos ha
  obtain ⟨_, harg_s, hsq_s⟩ := cpow_half_props_of_re_pos hs_pos
  have ha12_ne : a ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ha_ne)
  have hs12_ne : (schur2D a b c) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hs_ne)
  set w : ℂ := a ^ (1 / 2 : ℂ) * (schur2D a b c) ^ (1 / 2 : ℂ)
  have hw_ne : w ≠ 0 := mul_ne_zero ha12_ne hs12_ne
  have hw_arg : |w.arg| < Real.pi / 2 := by
    rw [Complex.arg_mul ha12_ne hs12_ne
      ⟨by linarith [abs_lt.mp harg_a, abs_lt.mp harg_s, Real.pi_pos],
       by linarith [abs_lt.mp harg_a, abs_lt.mp harg_s, Real.pi_pos]⟩]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hw_re : 0 < w.re := (Complex.abs_arg_lt_pi_div_two_iff.mp hw_arg).resolve_right hw_ne
  have hw_sq : w ^ 2 = det2D a b c := by
    dsimp only [w]; rw [mul_pow, hsq_a, hsq_s, mul_schur2D_eq_det2D ha_ne]
  exact ⟨hw_re, hw_ne, hw_sq, eq_cpow_half_of_sq_eq_of_re_pos hw_sq hw_re⟩

private lemma quad2D_re_lower_bound {a b c : ℂ} (ha : 0 < a.re)
    (hdet : 0 < a.re * c.re - b.re ^ 2) :
    ∃ γ > 0, ∀ u : ℝ × ℝ,
      γ * (u.1 ^ 2 + u.2 ^ 2) ≤ a.re * u.1 ^ 2 + 2 * b.re * u.1 * u.2 + c.re * u.2 ^ 2 := by
  have hc : 0 < c.re := pos_of_mul_pos_right (by nlinarith [sq_nonneg b.re]) ha.le
  refine ⟨(a.re * c.re - b.re ^ 2) / (a.re + c.re), div_pos hdet (add_pos ha hc), fun u ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos ha hc)]
  nlinarith [sq_nonneg (a.re * u.1 + b.re * u.2), sq_nonneg (b.re * u.1 + c.re * u.2)]

private lemma norm_cexp_neg_half_mul_quad2D (lam : ℝ) (a b c : ℂ) (u : ℝ × ℝ) :
    ‖Complex.exp (-(lam : ℂ) / 2 *
        (a * (u.1 : ℂ) ^ 2 + 2 * b * (u.1 : ℂ) * (u.2 : ℂ) + c * (u.2 : ℂ) ^ 2))‖ =
      Real.exp (-(lam / 2) * (a.re * u.1 ^ 2 + 2 * b.re * u.1 * u.2 + c.re * u.2 ^ 2)) := by
  rw [Complex.norm_exp]; congr 1
  simp only [sq, div_ofNat_re, div_ofNat_im, neg_re, neg_im, mul_re, mul_im, add_re, add_im,
    ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero, sub_zero, zero_mul, add_zero, neg_zero]
  ring

private lemma integrable_exp_neg_mul_sum_sq {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun u : ℝ × ℝ ↦ Real.exp (-γ * (u.1 ^ 2 + u.2 ^ 2))) :=
  ((integrable_exp_neg_mul_sq hγ).mul_prod (integrable_exp_neg_mul_sq hγ)).congr
    (ae_of_all _ fun u ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)

/-- The 2D complex Gaussian integrand is integrable whenever the real part of the quadratic form
is positive definite. -/
theorem integrable_cexp_neg_half_quad2D {a b c : ℂ} (ha : 0 < a.re)
    (hdet : 0 < a.re * c.re - b.re ^ 2) :
    Integrable (fun u : ℝ × ℝ ↦ Complex.exp (-(1 / 2 : ℂ) *
      (a * (u.1 : ℂ) ^ 2 + 2 * b * (u.1 : ℂ) * (u.2 : ℂ) + c * (u.2 : ℂ) ^ 2))) := by
  obtain ⟨γ, hγ, hbound⟩ := quad2D_re_lower_bound ha hdet
  refine (integrable_exp_neg_mul_sum_sq (half_pos hγ)).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  have h := norm_cexp_neg_half_mul_quad2D 1 a b c u
  simp only [ofReal_one, neg_div] at h
  rw [h]; exact Real.exp_le_exp.mpr (by linarith [hbound u])

/-- Exact 2D complex Gaussian integral: for $\begin{pmatrix} a & b \\ b & c \end{pmatrix}$ with
positive-definite real part,
$\iint_{\mathbb{R}^2} \exp\bigl(-\tfrac{1}{2}(a u_1^2 + 2 b u_1 u_2 + c u_2^2)\bigr)\,
\mathrm{d}u_1\,\mathrm{d}u_2 = 2\pi / (ac - b^2)^{1/2}$. -/
theorem integral_cexp_neg_half_quad2D {a b c : ℂ} (ha : 0 < a.re)
    (hdet : 0 < a.re * c.re - b.re ^ 2) :
    ∫ u : ℝ × ℝ, Complex.exp (-(1 / 2 : ℂ) *
        (a * (u.1 : ℂ) ^ 2 + 2 * b * (u.1 : ℂ) * (u.2 : ℂ) + c * (u.2 : ℂ) ^ 2)) =
      (2 * ↑Real.pi : ℂ) / (det2D a b c) ^ (1 / 2 : ℂ) := by
  have hint := integrable_cexp_neg_half_quad2D ha hdet
  rw [Measure.volume_eq_prod] at hint ⊢; rw [MeasureTheory.integral_prod_symm _ hint]
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, zero_re] at ha; exact lt_irrefl 0 ha
  have hs_pos : 0 < (schur2D a b c).re := schur2D_re_pos ha hdet
  have ha_neg : (-(a / 2)).re < 0 := by simp [ha]
  have hinner : ∀ y : ℝ, ∫ x : ℝ, Complex.exp (-(1 / 2 : ℂ) *
      (a * (x : ℂ) ^ 2 + 2 * b * (x : ℂ) * (y : ℂ) + c * (y : ℂ) ^ 2)) =
      (↑Real.pi / (a / 2)) ^ (1 / 2 : ℂ) * Complex.exp (-(schur2D a b c / 2) * (y : ℂ) ^ 2) :=
    fun y ↦ by
      simp_rw [show ∀ x : ℝ,
          -(1 / 2 : ℂ) * (a * (x : ℂ) ^ 2 + 2 * b * (x : ℂ) * (y : ℂ) + c * (y : ℂ) ^ 2) =
            (-(a / 2)) * (x : ℂ) ^ 2 + (-(b * (y : ℂ))) * (x : ℂ) + (-(c / 2) * (y : ℂ) ^ 2) by
        intro x; ring]
      rw [integral_cexp_quadratic ha_neg, neg_neg]; congr 2
      rw [schur2D_def]; field_simp [ha_ne]; ring
  simp_rw [hinner]; rw [MeasureTheory.integral_const_mul]
  have hs_neg : (-(schur2D a b c / 2)).re < 0 := by simp [hs_pos]
  have houter : ∫ y : ℝ, Complex.exp (-(schur2D a b c / 2) * (y : ℂ) ^ 2) =
      (↑Real.pi / (schur2D a b c / 2)) ^ (1 / 2 : ℂ) := by
    simpa only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div, sub_zero, Complex.exp_zero,
      mul_one, neg_neg] using integral_cexp_quadratic hs_neg 0 0
  have hsplit : ∀ {z : ℂ}, 0 < z.re → (↑Real.pi / (z / 2)) ^ (1 / 2 : ℂ) =
      (↑(Real.sqrt (2 * Real.pi)) : ℂ) / (z ^ (1 / 2 : ℂ)) := fun {z} hz ↦ by
    obtain ⟨hz12_re, _, hz12_sq⟩ := cpow_half_props_of_re_pos hz
    symm; apply eq_cpow_half_of_sq_eq_of_re_pos
    · rw [div_pow, hz12_sq, ← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
    · rw [div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
      exact div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hz12_re) (Complex.normSq_pos.mpr
        (fun h ↦ by rw [h, zero_re] at hz12_re; exact lt_irrefl 0 hz12_re))
  rw [houter, hsplit ha, hsplit hs_pos, div_mul_div_comm, ← ofReal_mul,
    Real.mul_self_sqrt (by positivity), (complex_sqrt_mul_schur2D ha hdet).2.2.2]
  push_cast; rfl

/-- $\lambda$-scaled 2D complex Gaussian integral for $\lambda > 0$. -/
theorem integral_cexp_neg_half_mul_quad2D {a b c : ℂ} (ha : 0 < a.re)
    (hdet : 0 < a.re * c.re - b.re ^ 2) {lam : ℝ} (hlam : 0 < lam) :
    ∫ u : ℝ × ℝ, Complex.exp (-(lam : ℂ) / 2 *
        (a * (u.1 : ℂ) ^ 2 + 2 * b * (u.1 : ℂ) * (u.2 : ℂ) + c * (u.2 : ℂ) ^ 2)) =
      (2 * ↑Real.pi / (lam : ℂ)) * ((det2D a b c) ^ (1 / 2 : ℂ))⁻¹ := by
  have ha' : 0 < ((lam : ℂ) * a).re := by rw [re_ofReal_mul]; exact mul_pos hlam ha
  have hdet' : 0 < ((lam : ℂ) * a).re * ((lam : ℂ) * c).re - ((lam : ℂ) * b).re ^ 2 := by
    simp only [re_ofReal_mul]; nlinarith [mul_pos (sq_pos_of_pos hlam) hdet]
  simp_rw [show ∀ u : ℝ × ℝ,
      -(lam : ℂ) / 2 * (a * (u.1 : ℂ) ^ 2 + 2 * b * (u.1 : ℂ) * (u.2 : ℂ) + c * (u.2 : ℂ) ^ 2) =
        -(1 / 2 : ℂ) * (((lam : ℂ) * a) * (u.1 : ℂ) ^ 2 +
          2 * ((lam : ℂ) * b) * (u.1 : ℂ) * (u.2 : ℂ) + ((lam : ℂ) * c) * (u.2 : ℂ) ^ 2) by
    intro u; ring]
  rw [integral_cexp_neg_half_quad2D ha' hdet',
    show det2D ((lam : ℂ) * a) ((lam : ℂ) * b) ((lam : ℂ) * c) =
      (lam : ℂ) ^ 2 * det2D a b c by simp only [det2D_def]; ring]
  obtain ⟨hw_re, _, hw_sq, hw_eq⟩ := complex_sqrt_mul_schur2D ha hdet
  have hsc : ((lam : ℂ) ^ 2 * det2D a b c) ^ (1 / 2 : ℂ) =
      (lam : ℂ) * (det2D a b c) ^ (1 / 2 : ℂ) :=
    (eq_cpow_half_of_sq_eq_of_re_pos (by rw [mul_pow, ← hw_eq, hw_sq])
      (by rw [re_ofReal_mul, ← hw_eq]; exact mul_pos hlam hw_re)).symm
  rw [hsc]; ring_nf

private lemma measurePreserving_neg_prod :
    MeasurePreserving (MeasurableEquiv.neg (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)

private lemma measurePreserving_add_left_prod (p : ℝ × ℝ) :
    MeasurePreserving (MeasurableEquiv.addLeft p) (volume : Measure (ℝ × ℝ)) volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasureTheory.measurePreserving_add_left volume p.1).prod
    (MeasureTheory.measurePreserving_add_left volume p.2)

/-- Odd-symmetry vanishing on centered balls in $\mathbb{R} \times \mathbb{R}$: if $P(-u) = -P(u)$
and $E(-u) = E(u)$ for all $u$, then $\int_{B(0, r)} P(u) E(u)\,\mathrm{d}u = 0$. -/
theorem setIntegral_ball_odd_mul_even_eq_zero (r : ℝ) {P E : ℝ × ℝ → ℂ}
    (hP : ∀ u, P (-u) = -P u) (hE : ∀ u, E (-u) = E u) :
    ∫ u in Metric.ball (0 : ℝ × ℝ) r, P u * E u = 0 := by
  have hneg : ∫ u in Metric.ball (0 : ℝ × ℝ) r, P u * E u =
      -(∫ u in Metric.ball (0 : ℝ × ℝ) r, P u * E u) := by
    have hball : (MeasurableEquiv.neg (ℝ × ℝ)) ⁻¹' Metric.ball (0 : ℝ × ℝ) r =
        Metric.ball (0 : ℝ × ℝ) r := by ext u; simp [Metric.mem_ball, dist_zero_right]
    calc ∫ u in Metric.ball (0 : ℝ × ℝ) r, P u * E u
        = ∫ u in Metric.ball (0 : ℝ × ℝ) r, P (-u) * E (-u) := by
          conv_lhs => rw [← measurePreserving_neg_prod.map_eq]
          rw [(MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding.setIntegral_map, hball]; rfl
      _ = -(∫ u in Metric.ball (0 : ℝ × ℝ) r, P u * E u) := by
          simp_rw [hP, hE, neg_mul, MeasureTheory.integral_neg]
  exact (mul_eq_zero.mp (show (2 : ℂ) * (∫ u in Metric.ball (0 : ℝ × ℝ) r, P u * E u) = 0 by
    linear_combination hneg)).resolve_left two_ne_zero

end ComplexGaussian2D

/-! ### 2. Planar Cauchy Contour Shifts -/

section CauchyContourShift

/-- One-dimensional Cauchy contour shift $\mathbb{R} \to \mathbb{R} + \mathrm{i}\eta_0$ for an
entire function uniformly dominated on the strip by an integrable function vanishing at
$\pm\infty$. -/
theorem integral_shift_imag_1D {f : ℂ → ℂ} (hf : Differentiable ℂ f) (η₀ : ℝ)
    (hdom : ∃ g : ℝ → ℝ, Integrable g ∧ Tendsto g (cocompact ℝ) (𝓝 0) ∧
      ∀ x : ℝ, ∀ y ∈ Set.uIcc 0 η₀, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ g x) :
    ∫ x : ℝ, f (x : ℂ) = ∫ x : ℝ, f ((x : ℂ) + (η₀ : ℂ) * I) := by
  obtain ⟨g, hg_int, hg_lim, hbound⟩ := hdom
  have hint0 : Integrable (fun x : ℝ ↦ f (x : ℂ)) :=
    hg_int.mono' (hf.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa using hbound x 0 Set.left_mem_uIcc)
  have hintη : Integrable (fun x : ℝ ↦ f ((x : ℂ) + (η₀ : ℂ) * I)) :=
    hg_int.mono' (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hbound x η₀ Set.right_mem_uIcc)
  have hv : ∀ {u : ℝ → ℝ}, Tendsto u atTop (cocompact ℝ) →
      Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..η₀, f ((u R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) :=
    fun {u} hu ↦ tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun R ↦ intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
          hbound (u R) y (Set.uIoc_subset_uIcc hy))
        (by simpa using (hg_lim.comp hu).mul_const |η₀ - 0|)
  have hrect : ∀ R : ℝ,
      (∫ x in -R..R, f (x : ℂ)) - (∫ x in -R..R, f ((x : ℂ) + (η₀ : ℂ) * I)) =
        I * (∫ y in (0 : ℝ)..η₀, f (((-R : ℝ) : ℂ) + (y : ℂ) * I)) -
          I * (∫ y in (0 : ℝ)..η₀, f ((R : ℂ) + (y : ℂ) * I)) := fun R ↦ by
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (-(R : ℂ))
      ((R : ℂ) + (η₀ : ℂ) * I) hf.differentiableOn
    simp only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, ofReal_zero, zero_mul, add_zero,
      add_re, mul_re, I_re, mul_zero, I_im, sub_zero, add_im, mul_im, mul_one, zero_add,
      smul_eq_mul, ofReal_neg] at h0
    simp only [ofReal_neg]; linear_combination h0
  have hdiff_lim : Tendsto (fun R : ℝ ↦ (∫ x in -R..R, f (x : ℂ)) -
      (∫ x in -R..R, f ((x : ℂ) + (η₀ : ℂ) * I))) atTop (𝓝 0) := by
    simp_rw [hrect]
    simpa using ((hv (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)).const_mul I).sub
      ((hv (tendsto_id.mono_right atTop_le_cocompact)).const_mul I)
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral hint0 tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hintη tendsto_neg_atTop_atBot tendsto_id)) hdiff_lim)

/-- Two-dimensional Cauchy contour shift $\mathbb{R}^2 \to \mathbb{R}^2 + \mathrm{i}\eta$ for a
separately entire function with uniform Gaussian decay on the product strip. -/
theorem integral_shift_imag_2D {F : ℂ × ℂ → ℂ} (η₁ η₂ : ℝ)
    (hF₁ : ∀ z₂ : ℂ, Differentiable ℂ (fun z₁ ↦ F (z₁, z₂)))
    (hF₂ : ∀ z₁ : ℂ, Differentiable ℂ (fun z₂ ↦ F (z₁, z₂)))
    (hdom : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ x₁ x₂ : ℝ, ∀ y₁ ∈ Set.uIcc 0 η₁, ∀ y₂ ∈ Set.uIcc 0 η₂,
        ‖F ((x₁ : ℂ) + (y₁ : ℂ) * I, (x₂ : ℂ) + (y₂ : ℂ) * I)‖ ≤
          C * Real.exp (-c * (x₁ ^ 2 + x₂ ^ 2))) :
    ∫ ξ : ℝ × ℝ, F (ξ.1, ξ.2) =
      ∫ ξ : ℝ × ℝ, F ((ξ.1 : ℂ) + (η₁ : ℂ) * I, (ξ.2 : ℂ) + (η₂ : ℂ) * I) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := hdom
  have hint_shift : ∀ y₁ ∈ Set.uIcc 0 η₁, ∀ y₂ ∈ Set.uIcc 0 η₂,
      Integrable (fun ξ : ℝ × ℝ ↦ F ((ξ.1 : ℂ) + (y₁ : ℂ) * I, (ξ.2 : ℂ) + (y₂ : ℂ) * I)) :=
    fun y₁ hy₁ y₂ hy₂ ↦ ((integrable_exp_neg_mul_sum_sq hc).const_mul C).mono'
      (measurable_uncurry_of_continuous_of_measurable
        (u := fun x₁ x₂ : ℝ ↦ F ((x₁ : ℂ) + (y₁ : ℂ) * I, (x₂ : ℂ) + (y₂ : ℂ) * I))
        (fun x₂ ↦ (hF₁ ((x₂ : ℂ) + (y₂ : ℂ) * I)).continuous.comp
          (Complex.continuous_ofReal.add continuous_const))
        (fun x₁ ↦ ((hF₂ ((x₁ : ℂ) + (y₁ : ℂ) * I)).continuous.comp
          (Complex.continuous_ofReal.add continuous_const)).measurable)).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ hbound ξ.1 ξ.2 y₁ hy₁ y₂ hy₂)
  have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]
    refine tendsto_sup.mpr ⟨Real.tendsto_exp_atBot.comp ?_, Real.tendsto_exp_atBot.comp ?_⟩
    · exact (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hc).mpr
        (((tendsto_pow_atTop two_ne_zero).comp tendsto_abs_atBot_atTop).congr sq_abs))).congr
        (fun x ↦ by dsimp only [Function.comp_apply]; ring)
    · exact (tendsto_neg_atTop_atBot.comp
        ((tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_pow_atTop two_ne_zero))).congr
        (fun x ↦ by dsimp only [Function.comp_apply]; ring)
  have hint00 : Integrable (fun ξ : ℝ × ℝ ↦ F (ξ.1, ξ.2)) := by
    simpa using hint_shift 0 Set.left_mem_uIcc 0 Set.left_mem_uIcc
  have hint10 : Integrable (fun ξ : ℝ × ℝ ↦ F ((ξ.1 : ℂ) + (η₁ : ℂ) * I, (ξ.2 : ℂ))) := by
    simpa using hint_shift η₁ Set.right_mem_uIcc 0 Set.left_mem_uIcc
  have hint11 := hint_shift η₁ Set.right_mem_uIcc η₂ Set.right_mem_uIcc
  rw [Measure.volume_eq_prod] at hint00 hint10 hint11 ⊢
  calc ∫ ξ : ℝ × ℝ, F (ξ.1, ξ.2) ∂volume.prod volume
      = ∫ ξ : ℝ × ℝ, F ((ξ.1 : ℂ) + (η₁ : ℂ) * I, (ξ.2 : ℂ)) ∂volume.prod volume := by
        rw [MeasureTheory.integral_prod_symm _ hint00, MeasureTheory.integral_prod_symm _ hint10]
        congr 1; ext x₂
        refine integral_shift_imag_1D (hF₁ (x₂ : ℂ)) η₁
          ⟨fun x₁ ↦ (C * Real.exp (-c * x₂ ^ 2)) * Real.exp (-c * x₁ ^ 2),
            (integrable_exp_neg_mul_sq hc).const_mul _,
            by simpa only [mul_zero] using hexp_lim.const_mul (C * Real.exp (-c * x₂ ^ 2)),
            fun x₁ y₁ hy₁ ↦ ?_⟩
        have hb := hbound x₁ x₂ y₁ hy₁ 0 Set.left_mem_uIcc
        simp only [ofReal_zero, zero_mul, add_zero] at hb
        refine hb.trans_eq ?_; dsimp only; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = ∫ ξ : ℝ × ℝ, F ((ξ.1 : ℂ) + (η₁ : ℂ) * I, (ξ.2 : ℂ) + (η₂ : ℂ) * I)
          ∂volume.prod volume := by
        rw [MeasureTheory.integral_prod _ hint10, MeasureTheory.integral_prod _ hint11]
        congr 1; ext x₁
        refine integral_shift_imag_1D (hF₂ ((x₁ : ℂ) + (η₁ : ℂ) * I)) η₂
          ⟨fun x₂ ↦ (C * Real.exp (-c * x₁ ^ 2)) * Real.exp (-c * x₂ ^ 2),
            (integrable_exp_neg_mul_sq hc).const_mul _,
            by simpa only [mul_zero] using hexp_lim.const_mul (C * Real.exp (-c * x₁ ^ 2)),
            fun x₂ y₂ hy₂ ↦ ?_⟩
        refine (hbound x₁ x₂ η₁ Set.right_mem_uIcc y₂ hy₂).trans_eq ?_
        dsimp only; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end CauchyContourShift

/-! ### 3. Quantitative 2D Steepest Descent Theorem -/

section SteepestDescent2D

/-- The leading saddle-point contribution at a nondegenerate complex maximum with phase value
$\phi_0$ and negative Hessian $\begin{pmatrix} a & b \\ b & c \end{pmatrix}$:
$\frac{2\pi}{\lambda} (ac - b^2)^{-1/2} \mathrm{e}^{\lambda \phi_0}$. -/
@[expose] noncomputable def saddleContrib2D (ϕ₀ a b c : ℂ) (lam : ℝ) : ℂ :=
  (2 * ↑Real.pi / (lam : ℂ)) * ((det2D a b c) ^ (1 / 2 : ℂ))⁻¹ * Complex.exp ((lam : ℂ) * ϕ₀)

theorem saddleContrib2D_def (ϕ₀ a b c : ℂ) (lam : ℝ) :
    saddleContrib2D ϕ₀ a b c lam =
      (2 * ↑Real.pi / (lam : ℂ)) * ((det2D a b c) ^ (1 / 2 : ℂ))⁻¹ *
        Complex.exp ((lam : ℂ) * ϕ₀) := rfl

@[simp, grind =]
theorem saddleContrib2D_zero_phase (a b c : ℂ) (lam : ℝ) :
    saddleContrib2D 0 a b c lam = (2 * ↑Real.pi / (lam : ℂ)) * ((det2D a b c) ^ (1 / 2 : ℂ))⁻¹ := by
  simp [saddleContrib2D_def]

/-- Second-order Taylor remainder bound for the complex exponential:
$\|\mathrm{e}^w - (1 + w)\| \le \tfrac{1}{2} \|w\|^2 \exp(\max(0, \mathrm{Re}\,w))$. -/
theorem norm_cexp_sub_one_sub_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 * Real.exp (max 0 w.re) := by
  have hftc : Complex.exp w - 1 - w =
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * w ^ 2 * Complex.exp ((t : ℂ) * w) := by
    let F : ℝ → ℂ := fun t ↦
      Complex.exp ((t : ℂ) * w) + (1 - (t : ℂ)) * w * Complex.exp ((t : ℂ) * w)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((1 - (t : ℂ)) * w ^ 2 * Complex.exp ((t : ℂ) * w)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hexp := (by simpa using h1.mul_const w : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t).cexp
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) * w) (-w) t := by
        simpa using ((hasDerivAt_const t (1 : ℂ)).sub h1).mul_const w
      convert hexp.add (hlin.mul hexp) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    simp only [F, ofReal_one, sub_self, zero_mul, add_zero, one_mul, ofReal_zero, sub_zero,
      Complex.exp_zero, mul_one]; ring
  rw [hftc]
  have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - (t : ℂ)) * w ^ 2 * Complex.exp ((t : ℂ) * w)‖ ≤
        (1 - t) * (‖w‖ ^ 2 * Real.exp (max 0 w.re)) := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, re_ofReal_mul,
      show ‖(1 : ℂ) - (t : ℂ)‖ = 1 - t by
        rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg h1t]]
    have hexp_le : Real.exp (t * w.re) ≤ Real.exp (max 0 w.re) := Real.exp_le_exp.mpr <| by
      by_cases hw : 0 ≤ w.re
      · exact (mul_le_mul_of_nonneg_right ht.2 hw).trans (by rw [one_mul]; exact le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos ht.1.le (le_of_not_ge hw)).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg h1t (sq_nonneg _))).trans_eq (by ring)
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ hle) ((by fun_prop : Continuous _).intervalIntegrable 0 1)).trans_eq ?_
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num; ring

private lemma norm_sq_le_sum_sq (u : ℝ × ℝ) : ‖u‖ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |u.1| |u.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg u.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg u.2]

private lemma integrable_norm_pow_mul_exp_neg_sq {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    Integrable (fun u : ℝ × ℝ ↦ ‖u‖ ^ k * Real.exp (-γ * (u.1 ^ 2 + u.2 ^ 2))) := by
  have h1d : Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-γ * x ^ 2)) :=
    (integrable_rpow_mul_exp_neg_mul_sq hγ (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).norm.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          Real.rpow_natCast, abs_pow])
  refine ((h1d.mul_prod (integrable_exp_neg_mul_sq hγ)).add
    ((integrable_exp_neg_mul_sq hγ).mul_prod h1d)).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hnorm_le : ‖u‖ ^ k ≤ |u.1| ^ k + |u.2| ^ k := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |u.1| |u.2| with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg u.1) k]
    · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg u.2) k]
  rw [show Real.exp (-γ * (u.1 ^ 2 + u.2 ^ 2)) =
    Real.exp (-γ * u.1 ^ 2) * Real.exp (-γ * u.2 ^ 2) by rw [← Real.exp_add]; congr 1; ring]
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_right hnorm_le
    (show 0 ≤ Real.exp (-γ * u.1 ^ 2) * Real.exp (-γ * u.2 ^ 2) by positivity)]

private lemma integral_norm_pow_mul_exp_neg_lam_sq {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ u : ℝ × ℝ, ‖u‖ ^ k * Real.exp (-(lam * γ) * (u.1 ^ 2 + u.2 ^ 2)) =
      lam ^ (-((k : ℝ) / 2 + 1)) *
        ∫ v : ℝ × ℝ, ‖v‖ ^ k * Real.exp (-γ * (v.1 ^ 2 + v.2 ^ 2)) := by
  let s : ℝ := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  have hs2 : s ^ 2 = lam := Real.sq_sqrt hlam.le
  let f : ℝ × ℝ → ℝ := fun v ↦ ‖v‖ ^ k * Real.exp (-γ * (v.1 ^ 2 + v.2 ^ 2))
  have hsub : ∫ u : ℝ × ℝ, ‖u‖ ^ k * Real.exp (-(lam * γ) * (u.1 ^ 2 + u.2 ^ 2)) =
      s⁻¹ ^ k * ∫ u : ℝ × ℝ, f (s • u) := by
    rw [← MeasureTheory.integral_const_mul]; congr 1; ext u; dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hs.ne', one_pow, one_mul]
    congr 2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; rw [mul_pow, mul_pow, hs2]; ring
  have hscale_2d : ∫ u : ℝ × ℝ, f (s • u) = (s ^ 2)⁻¹ * ∫ v : ℝ × ℝ, f v := by
    have hint_v : Integrable f := integrable_norm_pow_mul_exp_neg_sq hγ k
    have hint_u : Integrable (fun u : ℝ × ℝ ↦ f (s • u)) :=
      ((integrable_norm_pow_mul_exp_neg_sq (mul_pos hlam hγ) k).const_mul (s ^ k)).congr
        (ae_of_all _ fun u ↦ by
          dsimp only [f]; rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, mul_assoc]
          congr 3; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [mul_pow, mul_pow, hs2]; ring)
    rw [Measure.volume_eq_prod] at hint_u hint_v ⊢
    rw [MeasureTheory.integral_prod _ hint_u, MeasureTheory.integral_prod _ hint_v]
    simp_rw [show ∀ x : ℝ, ∫ y : ℝ, f (s • (x, y)) = s⁻¹ * ∫ y : ℝ, f (s * x, y) from fun x ↦ by
      have h1 := Measure.integral_comp_mul_left (fun y : ℝ ↦ f (s * x, y)) s
      rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at h1
      simpa only [Prod.smul_mk, smul_eq_mul] using h1]
    rw [MeasureTheory.integral_const_mul]
    have houter := Measure.integral_comp_mul_left (fun x : ℝ ↦ ∫ y : ℝ, f (x, y)) s
    rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at houter
    rw [houter, ← mul_assoc, ← mul_inv, sq]
  rw [hsub, hscale_2d, ← mul_assoc, mul_comm (s⁻¹ ^ k) (s ^ 2)⁻¹, hs2]; congr 1
  rw [show s⁻¹ ^ k = lam ^ (-((k : ℝ) / 2)) by
      dsimp only [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
      congr 1; ring,
    (Real.rpow_neg_one lam).symm, ← Real.rpow_add hlam]; congr 1; ring

private lemma exists_exp_decay_div_sq {a b : ℝ} (ha : 0 < a) (lam₁ : ℝ) (hlam₁ : 0 < lam₁) :
    ∃ C ≥ 0, ∀ lam ≥ lam₁, Real.exp (-(lam - b) * a) ≤ C / lam ^ 2 := by
  have hlim : Tendsto (fun lam : ℝ ↦ lam ^ 2 * Real.exp (-(lam - b) * a)) atTop (𝓝 0) := by
    rw [show (fun lam : ℝ ↦ lam ^ 2 * Real.exp (-(lam - b) * a)) =
        fun lam ↦ Real.exp (b * a) * ((a ^ 2)⁻¹ * ((a * lam) ^ 2 * Real.exp (-(a * lam)))) by
      ext lam; rw [mul_pow, ← mul_assoc (a ^ 2)⁻¹, inv_mul_cancel_left₀ (pow_ne_zero 2 ha.ne'),
        mul_left_comm, ← Real.exp_add]; congr 2; ring]
    simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      ((tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id)).const_mul (a ^ 2)⁻¹).const_mul
      (Real.exp (b * a))
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := lam₁) (b := max lam₁ M₀)).exists_bound_of_continuousOn
    (f := fun lam : ℝ ↦ lam ^ 2 * Real.exp (-(lam - b) * a))
    (by fun_prop : Continuous _).continuousOn
  refine ⟨max (max C₀ 1) 0, le_max_right _ _, fun lam hlam ↦ ?_⟩
  rw [le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le hlam₁ hlam)), mul_comm]
  by_cases hle : lam ≤ max lam₁ M₀
  · have h := hC₀ lam ⟨hlam, hle⟩; rw [Real.norm_of_nonneg (by positivity)] at h
    exact h.trans ((le_max_left C₀ 1).trans (le_max_left _ 0))
  · have h := hM₀ lam ((le_max_right lam₁ M₀).trans (le_of_not_ge hle))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le.trans ((le_max_right C₀ 1).trans (le_max_left _ 0))

private lemma setIntegral_compl_ball_exp_neg_lam_sq_le {γ : ℝ} (hγ : 0 < γ) {r : ℝ} (hr : 0 < r)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    ∫ u in (Metric.ball (0 : ℝ × ℝ) r)ᶜ, Real.exp (-(lam * γ) * (u.1 ^ 2 + u.2 ^ 2)) ≤
      Real.exp (-(lam - 1) * (γ * r ^ 2)) *
        ∫ v : ℝ × ℝ, Real.exp (-γ * (v.1 ^ 2 + v.2 ^ 2)) := by
  refine (setIntegral_mono_on
    (integrable_exp_neg_mul_sum_sq (mul_pos (by linarith) hγ)).integrableOn
    ((integrable_exp_neg_mul_sum_sq hγ).const_mul
      (Real.exp (-(lam - 1) * (γ * r ^ 2)))).integrableOn
    Metric.isOpen_ball.measurableSet.compl fun u hu ↦ ?_).trans ?_
  · rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hu
    have hsq_ge : r ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 :=
      (pow_le_pow_left₀ hr.le hu 2).trans (norm_sq_le_sum_sq u)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hlam) hγ.le])
  · rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_exp_neg_mul_sum_sq hγ)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)) (Real.exp_nonneg _)

private lemma local_saddle_ball_decomp {ϕ : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {a b c : ℂ}
    {P₃ R : ℝ × ℝ → ℂ} {δ r lam : ℝ}
    (hϕ_cont : Continuous ϕ) (ha : 0 < a.re) (hdet : 0 < a.re * c.re - b.re ^ 2)
    (hr_lt : r < δ) (hlam : 0 < lam)
    (hP₃_odd : ∀ u, P₃ (-u) = -P₃ u) (hP₃_cont : Continuous P₃)
    (htaylor : ∀ u ∈ Metric.ball (0 : ℝ × ℝ) δ,
      ϕ (p + u) = ϕ p - (1 / 2 : ℂ) *
        (a * (u.1 : ℂ) ^ 2 + 2 * b * (u.1 : ℂ) * (u.2 : ℂ) + c * (u.2 : ℂ) ^ 2) +
        P₃ u + R u) :
    let G : ℝ × ℝ → ℂ := fun u ↦
      Complex.exp (-(lam : ℂ) / 2 *
        (a * (u.1 : ℂ) ^ 2 + 2 * b * (u.1 : ℂ) * (u.2 : ℂ) + c * (u.2 : ℂ) ^ 2))
    (∫ ξ in Metric.ball p r, Complex.exp ((lam : ℂ) * ϕ ξ)) -
        saddleContrib2D (ϕ p) a b c lam =
      Complex.exp ((lam : ℂ) * ϕ p) *
        ((∫ u in Metric.ball (0 : ℝ × ℝ) r,
            G u * (Complex.exp ((lam : ℂ) * (P₃ u + R u)) - 1 - (lam : ℂ) * P₃ u)) -
          ∫ u in (Metric.ball (0 : ℝ × ℝ) r)ᶜ, G u) := by
  intro G
  obtain ⟨γ, hγ, hquad_lb⟩ := quad2D_re_lower_bound ha hdet
  have hshift : ∫ ξ in Metric.ball p r, Complex.exp ((lam : ℂ) * ϕ ξ) =
      ∫ u in Metric.ball (0 : ℝ × ℝ) r, Complex.exp ((lam : ℂ) * ϕ (p + u)) := by
    have hpre : (MeasurableEquiv.addLeft p) ⁻¹' Metric.ball p r = Metric.ball (0 : ℝ × ℝ) r := by
      ext u; simp [Metric.mem_ball, dist_eq_norm]
    conv_lhs => rw [← (measurePreserving_add_left_prod p).map_eq]
    rw [(MeasurableEquiv.addLeft p).measurableEmbedding.setIntegral_map, hpre]; rfl
  have hG_int : Integrable G :=
    (integrable_exp_neg_mul_sum_sq (mul_pos hlam (half_pos hγ))).mono'
      (by fun_prop : Continuous G).aestronglyMeasurable (ae_of_all _ fun u ↦ by
        rw [norm_cexp_neg_half_mul_quad2D]; exact Real.exp_le_exp.mpr (by nlinarith [hquad_lb u]))
  have hG_full :
      Complex.exp ((lam : ℂ) * ϕ p) * ∫ u : ℝ × ℝ, G u = saddleContrib2D (ϕ p) a b c lam := by
    rw [integral_cexp_neg_half_mul_quad2D ha hdet hlam, saddleContrib2D_def]; ring
  have hodd : ∫ u in Metric.ball (0 : ℝ × ℝ) r, G u * ((lam : ℂ) * P₃ u) = 0 := by
    rw [show (fun u ↦ G u * ((lam : ℂ) * P₃ u)) = fun u ↦ ((lam : ℂ) * P₃ u) * G u by ext u; ring]
    exact setIntegral_ball_odd_mul_even_eq_zero r (fun u ↦ by rw [hP₃_odd, mul_neg])
      (fun u ↦ by simp only [G, Prod.fst_neg, Prod.snd_neg, ofReal_neg]; congr 1; ring)
  have hball_eq : ∫ u in Metric.ball (0 : ℝ × ℝ) r, Complex.exp ((lam : ℂ) * ϕ (p + u)) =
      Complex.exp ((lam : ℂ) * ϕ p) *
        ∫ u in Metric.ball (0 : ℝ × ℝ) r, G u * Complex.exp ((lam : ℂ) * (P₃ u + R u)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu ↦ ?_
    rw [htaylor u (Metric.ball_subset_ball hr_lt.le hu), ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hint_lhs : IntegrableOn (fun u ↦ G u * Complex.exp ((lam : ℂ) * (P₃ u + R u)))
        (Metric.ball (0 : ℝ × ℝ) r) :=
    ((((by fun_prop : Continuous (fun u ↦ Complex.exp ((lam : ℂ) * ϕ (p + u)))).continuousOn
      |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall)
      |>.const_mul (Complex.exp (-((lam : ℂ) * ϕ p)))).congr <|
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (ae_of_all _ fun u hu ↦ by
        dsimp only; rw [htaylor u (Metric.ball_subset_ball hr_lt.le hu), ← Complex.exp_add,
          ← Complex.exp_add]; congr 1; ring)
  have hint_odd : IntegrableOn (fun u ↦ G u * ((lam : ℂ) * P₃ u)) (Metric.ball (0 : ℝ × ℝ) r) :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have hsub_int :
      ∫ u in Metric.ball (0 : ℝ × ℝ) r,
          G u * (Complex.exp ((lam : ℂ) * (P₃ u + R u)) - 1 - (lam : ℂ) * P₃ u) =
        (∫ u in Metric.ball (0 : ℝ × ℝ) r, G u * Complex.exp ((lam : ℂ) * (P₃ u + R u))) -
          (∫ u in Metric.ball (0 : ℝ × ℝ) r, G u) -
          (∫ u in Metric.ball (0 : ℝ × ℝ) r, G u * ((lam : ℂ) * P₃ u)) := by
    have hint_sub : IntegrableOn (fun u ↦ G u * Complex.exp ((lam : ℂ) * (P₃ u + R u)) - G u)
          (Metric.ball (0 : ℝ × ℝ) r) := hint_lhs.sub hG_int.integrableOn
    rw [show (fun u ↦ G u * (Complex.exp ((lam : ℂ) * (P₃ u + R u)) - 1 - (lam : ℂ) * P₃ u)) =
      fun u ↦ (G u * Complex.exp ((lam : ℂ) * (P₃ u + R u)) - G u) - G u * ((lam : ℂ) * P₃ u) by
        ext u; ring, integral_sub hint_sub hint_odd, integral_sub hint_lhs hG_int.integrableOn]
  rw [hshift, ← hG_full, hball_eq,
    (MeasureTheory.integral_add_compl (s := Metric.ball (0 : ℝ × ℝ) r)
      Metric.isOpen_ball.measurableSet hG_int).symm, hsub_int, hodd, sub_zero]; ring

private lemma local_saddle_ptwise_bound {γ r K₃ K₄ lam : ℝ} {G_u P₃_u R_u : ℂ} {u : ℝ × ℝ}
    (hγ : 0 < γ) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hlam : 0 < lam)
    (hr_small : K₃ * r + K₄ * r ^ 2 ≤ γ / 4) (hu : u ∈ Metric.ball (0 : ℝ × ℝ) r)
    (hG : ‖G_u‖ ≤ Real.exp (-(lam * (γ / 2)) * (u.1 ^ 2 + u.2 ^ 2)))
    (hP₃ : ‖P₃_u‖ ≤ K₃ * ‖u‖ ^ 3) (hR : ‖R_u‖ ≤ K₄ * ‖u‖ ^ 4) :
    ‖G_u * (Complex.exp ((lam : ℂ) * (P₃_u + R_u)) - 1 - (lam : ℂ) * P₃_u)‖ ≤
      (lam * K₄ * ‖u‖ ^ 4 + lam ^ 2 * K₃ ^ 2 * ‖u‖ ^ 6 + lam ^ 2 * K₄ ^ 2 * ‖u‖ ^ 8) *
        Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2)) := by
  have hu_lt : ‖u‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hu
  let w : ℂ := (lam : ℂ) * (P₃_u + R_u)
  have hw_norm : ‖w‖ ≤ lam * (K₃ * ‖u‖ ^ 3 + K₄ * ‖u‖ ^ 4) := by
    dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hP₃ hR)) hlam.le
  have hw_re : max 0 w.re ≤ lam * (γ / 4) * (u.1 ^ 2 + u.2 ^ 2) := by
    have hstep : K₃ * ‖u‖ ^ 3 + K₄ * ‖u‖ ^ 4 ≤ (γ / 4) * ‖u‖ ^ 2 := by
      have h1 : K₃ * ‖u‖ + K₄ * ‖u‖ ^ 2 ≤ K₃ * r + K₄ * r ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hu_lt.le hK₃)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu_lt.le 2) hK₄)
      nlinarith [sq_nonneg ‖u‖]
    exact max_le (by positivity) <| (Complex.re_le_norm w).trans <| hw_norm.trans <|
      (mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq u)
        (by positivity))) hlam.le).trans_eq (by ring)
  have hw_sq : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤
      lam ^ 2 * K₃ ^ 2 * ‖u‖ ^ 6 + lam ^ 2 * K₄ ^ 2 * ‖u‖ ^ 8 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
    nlinarith [sq_nonneg (K₃ * ‖u‖ ^ 3 - K₄ * ‖u‖ ^ 4), sq_nonneg lam]
  have hexp_mul : Real.exp (-(lam * (γ / 2)) * (u.1 ^ 2 + u.2 ^ 2)) * Real.exp (max 0 w.re) ≤
      Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hG_le4 : Real.exp (-(lam * (γ / 2)) * (u.1 ^ 2 + u.2 ^ 2)) ≤
      Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hlam.le hγ.le, sq_nonneg u.1, sq_nonneg u.2])
  rw [norm_mul, show Complex.exp ((lam : ℂ) * (P₃_u + R_u)) - 1 - (lam : ℂ) * P₃_u =
    (Complex.exp w - 1 - w) + (lam : ℂ) * R_u by dsimp only [w]; ring]
  have htri : ‖Complex.exp w - 1 - w + (lam : ℂ) * R_u‖ ≤
      (1 / 2 : ℝ) * ‖w‖ ^ 2 * Real.exp (max 0 w.re) + lam * K₄ * ‖u‖ ^ 4 := by
    refine (norm_add_le _ _).trans (add_le_add (norm_cexp_sub_one_sub_le w) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left hR hlam.le
  refine ((mul_le_mul hG htri (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)).trans <|
    (add_le_add (mul_le_mul hw_sq hexp_mul (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left hG_le4 (show 0 ≤ lam * K₄ * ‖u‖ ^ 4 by positivity))).trans_eq
      (by ring)

private lemma integral_saddle_moments_le {γ K₃ K₄ lam : ℝ} (hγ : 0 < γ) (hlam : 1 ≤ lam) :
    ∫ u : ℝ × ℝ,
      (lam * K₄ * ‖u‖ ^ 4 + lam ^ 2 * K₃ ^ 2 * ‖u‖ ^ 6 + lam ^ 2 * K₄ ^ 2 * ‖u‖ ^ 8) *
        Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2)) ≤
      (K₄ * (∫ v : ℝ × ℝ, ‖v‖ ^ 4 * Real.exp (-(γ / 4) * (v.1 ^ 2 + v.2 ^ 2))) +
        K₃ ^ 2 * (∫ v : ℝ × ℝ, ‖v‖ ^ 6 * Real.exp (-(γ / 4) * (v.1 ^ 2 + v.2 ^ 2))) +
        K₄ ^ 2 * (∫ v : ℝ × ℝ, ‖v‖ ^ 8 * Real.exp (-(γ / 4) * (v.1 ^ 2 + v.2 ^ 2)))) / lam ^ 2 := by
  have hlam_pos : 0 < lam := by linarith
  have hγ4 : 0 < γ / 4 := by positivity
  have hi := fun k ↦ integrable_norm_pow_mul_exp_neg_sq (mul_pos hlam_pos hγ4) k
  have h46 : Integrable (fun u : ℝ × ℝ ↦
      lam * K₄ * (‖u‖ ^ 4 * Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2))) +
        lam ^ 2 * K₃ ^ 2 * (‖u‖ ^ 6 * Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2)))) :=
    ((hi 4).const_mul _).add ((hi 6).const_mul _)
  rw [show (fun u : ℝ × ℝ ↦
        (lam * K₄ * ‖u‖ ^ 4 + lam ^ 2 * K₃ ^ 2 * ‖u‖ ^ 6 + lam ^ 2 * K₄ ^ 2 * ‖u‖ ^ 8) *
          Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2))) =
      fun u ↦ (lam * K₄ * (‖u‖ ^ 4 * Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2))) +
        lam ^ 2 * K₃ ^ 2 * (‖u‖ ^ 6 * Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2)))) +
        lam ^ 2 * K₄ ^ 2 * (‖u‖ ^ 8 * Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2))) by
    ext u; ring,
    integral_add h46 ((hi 8).const_mul _), integral_add ((hi 4).const_mul _) ((hi 6).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_norm_pow_mul_exp_neg_lam_sq hγ4 4 hlam_pos,
    integral_norm_pow_mul_exp_neg_lam_sq hγ4 6 hlam_pos,
    integral_norm_pow_mul_exp_neg_lam_sq hγ4 8 hlam_pos]
  norm_num only [Nat.cast_ofNat]
  rw [show lam ^ (-3 : ℝ) = (lam ^ 3)⁻¹ by rw [Real.rpow_neg hlam_pos.le]; norm_cast,
    show lam ^ (-4 : ℝ) = (lam ^ 4)⁻¹ by rw [Real.rpow_neg hlam_pos.le]; norm_cast,
    show lam ^ (-5 : ℝ) = (lam ^ 5)⁻¹ by rw [Real.rpow_neg hlam_pos.le]; norm_cast]
  set I₄ := ∫ v : ℝ × ℝ, ‖v‖ ^ 4 * Real.exp (-(γ / 4) * (v.1 ^ 2 + v.2 ^ 2))
  set I₆ := ∫ v : ℝ × ℝ, ‖v‖ ^ 6 * Real.exp (-(γ / 4) * (v.1 ^ 2 + v.2 ^ 2))
  set I₈ := ∫ v : ℝ × ℝ, ‖v‖ ^ 8 * Real.exp (-(γ / 4) * (v.1 ^ 2 + v.2 ^ 2))
  have hI8_nn : 0 ≤ I₈ := integral_nonneg fun _ ↦ by positivity
  rw [show lam * K₄ * ((lam ^ 3)⁻¹ * I₄) + lam ^ 2 * K₃ ^ 2 * ((lam ^ 4)⁻¹ * I₆) +
      lam ^ 2 * K₄ ^ 2 * ((lam ^ 5)⁻¹ * I₈) =
    (K₄ * I₄ + K₃ ^ 2 * I₆ + K₄ ^ 2 * I₈ / lam) / lam ^ 2 by field_simp [hlam_pos.ne']]
  exact div_le_div_of_nonneg_right
    (by linarith [div_le_self (mul_nonneg (sq_nonneg K₄) hI8_nn) hlam]) (sq_nonneg lam)

private lemma local_saddle_ball_bound {ϕ : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {M : ℝ} {a b c : ℂ}
    {P₃ R : ℝ × ℝ → ℂ} {δ K₃ K₄ : ℝ} (hϕ_cont : Continuous ϕ) (hre : (ϕ p).re = M)
    (ha : 0 < a.re) (hdet : 0 < a.re * c.re - b.re ^ 2) (hδ : 0 < δ) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄)
    (hP₃_odd : ∀ u, P₃ (-u) = -P₃ u) (hP₃_cont : Continuous P₃)
    (htaylor : ∀ u ∈ Metric.ball (0 : ℝ × ℝ) δ,
      ϕ (p + u) = ϕ p - (1 / 2 : ℂ) *
        (a * (u.1 : ℂ) ^ 2 + 2 * b * (u.1 : ℂ) * (u.2 : ℂ) + c * (u.2 : ℂ) ^ 2) + P₃ u + R u)
    (hP₃_le : ∀ u ∈ Metric.ball (0 : ℝ × ℝ) δ, ‖P₃ u‖ ≤ K₃ * ‖u‖ ^ 3)
    (hR_le : ∀ u ∈ Metric.ball (0 : ℝ × ℝ) δ, ‖R u‖ ≤ K₄ * ‖u‖ ^ 4) :
    ∃ r ∈ Set.Ioo (0 : ℝ) δ, ∃ C ≥ 0, ∀ lam : ℝ, 1 ≤ lam →
      ‖(∫ ξ in Metric.ball p r, Complex.exp ((lam : ℂ) * ϕ ξ)) -
          saddleContrib2D (ϕ p) a b c lam‖ ≤ C * (Real.exp (lam * M) / lam ^ 2) := by
  obtain ⟨γ, hγ, hquad_lb⟩ := quad2D_re_lower_bound ha hdet
  let r : ℝ := min (δ / 2) (min 1 (γ / (4 * (K₃ + K₄ + 1))))
  have hr_pos : 0 < r := lt_min (half_pos hδ) (lt_min zero_lt_one (by positivity))
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_le_one : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_small : K₃ * r + K₄ * r ^ 2 ≤ γ / 4 := by
    have hmul : r * (4 * (K₃ + K₄ + 1)) ≤ γ :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    have hr2 : r ^ 2 ≤ r := by nlinarith
    nlinarith
  have hγ4 : 0 < γ / 4 := by positivity
  let I := fun k : ℕ ↦ ∫ v : ℝ × ℝ, ‖v‖ ^ k * Real.exp (-(γ / 4) * (v.1 ^ 2 + v.2 ^ 2))
  let I₀ := ∫ v : ℝ × ℝ, Real.exp (-(γ / 2) * (v.1 ^ 2 + v.2 ^ 2))
  have hI : ∀ k, 0 ≤ I k := fun _ ↦ integral_nonneg fun _ ↦ by positivity
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ Real.exp_nonneg _
  obtain ⟨Ctail, hCtail, htail_le⟩ :=
    exists_exp_decay_div_sq (a := (γ / 2) * r ^ 2) (b := 1) (by positivity) 1 zero_lt_one
  refine ⟨r, ⟨hr_pos, hr_lt_δ⟩, K₄ * I 4 + K₃ ^ 2 * I 6 + K₄ ^ 2 * I 8 + Ctail * I₀,
    by have := hI 4; have := hI 6; have := hI 8; positivity, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := by linarith
  let G : ℝ × ℝ → ℂ := fun u ↦ Complex.exp (-(lam : ℂ) / 2 *
    (a * (u.1 : ℂ) ^ 2 + 2 * b * (u.1 : ℂ) * (u.2 : ℂ) + c * (u.2 : ℂ) ^ 2))
  have hG_norm : ∀ u : ℝ × ℝ, ‖G u‖ ≤ Real.exp (-(lam * (γ / 2)) * (u.1 ^ 2 + u.2 ^ 2)) :=
    fun u ↦ by
      rw [norm_cexp_neg_half_mul_quad2D]; exact Real.exp_le_exp.mpr (by nlinarith [hquad_lb u])
  have hG_int : Integrable G :=
    (integrable_exp_neg_mul_sum_sq (mul_pos hlam_pos (half_pos hγ))).mono'
      (by fun_prop : Continuous G).aestronglyMeasurable (ae_of_all _ hG_norm)
  rw [local_saddle_ball_decomp hϕ_cont ha hdet hr_lt_δ hlam_pos hP₃_odd hP₃_cont htaylor,
    norm_mul, Complex.norm_exp, re_ofReal_mul, hre]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_nonneg _)).trans ?_
  have hball_err : ‖∫ u in Metric.ball (0 : ℝ × ℝ) r,
      G u * (Complex.exp ((lam : ℂ) * (P₃ u + R u)) - 1 - (lam : ℂ) * P₃ u)‖ ≤
      (K₄ * I 4 + K₃ ^ 2 * I 6 + K₄ ^ 2 * I 8) / lam ^ 2 := by
    have hpt : ∀ u ∈ Metric.ball (0 : ℝ × ℝ) r,
        ‖G u * (Complex.exp ((lam : ℂ) * (P₃ u + R u)) - 1 - (lam : ℂ) * P₃ u)‖ ≤
          (lam * K₄ * ‖u‖ ^ 4 + lam ^ 2 * K₃ ^ 2 * ‖u‖ ^ 6 + lam ^ 2 * K₄ ^ 2 * ‖u‖ ^ 8) *
            Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2)) := fun u hu ↦
      local_saddle_ptwise_bound hγ hK₃ hK₄ hlam_pos hr_small hu (hG_norm u)
        (hP₃_le u (Metric.ball_subset_ball hr_lt_δ.le hu))
        (hR_le u (Metric.ball_subset_ball hr_lt_δ.le hu))
    have hi := fun k ↦ integrable_norm_pow_mul_exp_neg_sq (mul_pos hlam_pos hγ4) k
    have hint_dom : Integrable (fun u : ℝ × ℝ ↦
        (lam * K₄ * ‖u‖ ^ 4 + lam ^ 2 * K₃ ^ 2 * ‖u‖ ^ 6 + lam ^ 2 * K₄ ^ 2 * ‖u‖ ^ 8) *
          Real.exp (-(lam * (γ / 4)) * (u.1 ^ 2 + u.2 ^ 2))) :=
      ((((hi 4).const_mul (lam * K₄)).add ((hi 6).const_mul (lam ^ 2 * K₃ ^ 2))).add
        ((hi 8).const_mul (lam ^ 2 * K₄ ^ 2))).congr
        (ae_of_all _ fun u ↦ by simp only [Pi.add_apply]; ring)
    have hmeas_ball : IntegrableOn
        (fun u ↦ ‖G u * (Complex.exp ((lam : ℂ) * (P₃ u + R u)) - 1 - (lam : ℂ) * P₃ u)‖)
        (Metric.ball (0 : ℝ × ℝ) r) :=
      (hint_dom.integrableOn.mono'
        (((by fun_prop : Continuous (fun u ↦ Complex.exp (-((lam : ℂ) * ϕ p)) *
          Complex.exp ((lam : ℂ) * ϕ (p + u)) - G u - G u * ((lam : ℂ) * P₃ u)))
          |>.aestronglyMeasurable.restrict).congr
          ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (ae_of_all _ fun u hu ↦ by
            have hprod : Complex.exp (-((lam : ℂ) * ϕ p)) * Complex.exp ((lam : ℂ) * ϕ (p + u)) =
                G u * Complex.exp ((lam : ℂ) * (P₃ u + R u)) := by
              rw [htaylor u (Metric.ball_subset_ball hr_lt_δ.le hu), ← Complex.exp_add,
                ← Complex.exp_add]; congr 1; ring
            dsimp only; rw [hprod]; ring)))
        ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (ae_of_all _ hpt))).norm
    exact (((norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hmeas_ball hint_dom.integrableOn Metric.isOpen_ball.measurableSet hpt))
      |>.trans (setIntegral_le_integral (s := Metric.ball (0 : ℝ × ℝ) r) hint_dom
        (ae_of_all _ fun _ ↦ by positivity))).trans (integral_saddle_moments_le hγ hlam)
  have htail_err : ‖∫ u in (Metric.ball (0 : ℝ × ℝ) r)ᶜ, G u‖ ≤ (Ctail * I₀) / lam ^ 2 := by
    have h1 : ‖∫ u in (Metric.ball (0 : ℝ × ℝ) r)ᶜ, G u‖ ≤
        ∫ u in (Metric.ball (0 : ℝ × ℝ) r)ᶜ, Real.exp (-(lam * (γ / 2)) * (u.1 ^ 2 + u.2 ^ 2)) :=
      (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on hG_int.norm.integrableOn
        (integrable_exp_neg_mul_sum_sq (mul_pos hlam_pos (half_pos hγ))).integrableOn
        Metric.isOpen_ball.measurableSet.compl (fun u _ ↦ hG_norm u)
    exact ((h1.trans (setIntegral_compl_ball_exp_neg_lam_sq_le (half_pos hγ) hr_pos hlam)).trans
      (mul_le_mul_of_nonneg_right (htail_le lam hlam) hI₀)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (add_le_add hball_err htail_err) (Real.exp_nonneg _)).trans_eq
    (by ring)

/-- Quantitative 2D steepest-descent theorem with $O(\lambda^{-1})$ relative error:
for a continuous phase $\phi : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ with
$\mathrm{Re}\,\phi \le M$ attaining $M$ on a finite set $S$ of isolated nondegenerate quadratic
maxima and dropping uniformly below $M$ away from $S$,
$\iint_{\mathbb{R}^2} \mathrm{e}^{\lambda \phi(\xi)}\,\mathrm{d}\xi$ equals the sum of the
saddle contributions over $S$ up to $O(\lambda^{-2} \mathrm{e}^{\lambda M})$. -/
theorem isBigO_integral_cexp_sub_sum_saddleContrib2D
    {ϕ : ℝ × ℝ → ℂ} (hϕ : Continuous ϕ) {M : ℝ} (S : Finset (ℝ × ℝ))
    (a b c : (ℝ × ℝ) → ℂ) (P₃ R : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (h_int : ∃ lam₀ > 0, Integrable (fun ξ : ℝ × ℝ ↦ Real.exp (lam₀ * (ϕ ξ).re)))
    (h_max : ∀ ξ : ℝ × ℝ, (ϕ ξ).re ≤ M) (h_re_eq : ∀ p ∈ S, (ϕ p).re = M)
    (h_pos : ∀ p ∈ S, 0 < (a p).re ∧ 0 < (a p).re * (c p).re - (b p).re ^ 2)
    (h_taylor : ∃ δ > 0,
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (Metric.ball p δ) (Metric.ball q δ)) ∧
      (∀ p ∈ S, ∃ K₃ ≥ 0, ∃ K₄ ≥ 0,
        (∀ u, P₃ p (-u) = -P₃ p u) ∧ Continuous (P₃ p) ∧
        (∀ u ∈ Metric.ball (0 : ℝ × ℝ) δ,
          ϕ (p + u) = ϕ p - (1 / 2 : ℂ) *
            (a p * (u.1 : ℂ) ^ 2 + 2 * b p * (u.1 : ℂ) * (u.2 : ℂ) + c p * (u.2 : ℂ) ^ 2) +
            P₃ p u + R p u) ∧
        (∀ u ∈ Metric.ball (0 : ℝ × ℝ) δ, ‖P₃ p u‖ ≤ K₃ * ‖u‖ ^ 3) ∧
        (∀ u ∈ Metric.ball (0 : ℝ × ℝ) δ, ‖R p u‖ ≤ K₄ * ‖u‖ ^ 4)))
    (h_gap : ∀ r > 0, ∃ ε > 0, ∀ ξ : ℝ × ℝ, (∀ p ∈ S, r ≤ dist ξ p) → (ϕ ξ).re ≤ M - ε) :
    (fun lam : ℝ ↦ (∫ ξ : ℝ × ℝ, Complex.exp ((lam : ℂ) * ϕ ξ)) -
        ∑ p ∈ S, saddleContrib2D (ϕ p) (a p) (b p) (c p) lam) =O[atTop]
      (fun lam : ℝ ↦ Real.exp (lam * M) / lam ^ 2) := by
  classical
  obtain ⟨lam₀, hlam₀, hint₀⟩ := h_int; obtain ⟨δ, hδ, hdisj_δ, hloc⟩ := h_taylor
  have hlocal : ∀ p : ℝ × ℝ, p ∈ S →
      ∃ r ∈ Set.Ioo (0 : ℝ) δ, ∃ C ≥ 0, ∀ lam : ℝ, 1 ≤ lam →
        ‖(∫ ξ in Metric.ball p r, Complex.exp ((lam : ℂ) * ϕ ξ)) -
            saddleContrib2D (ϕ p) (a p) (b p) (c p) lam‖ ≤
          C * (Real.exp (lam * M) / lam ^ 2) := fun p hp ↦ by
    obtain ⟨K₃, hK₃, K₄, hK₄, hodd, hP₃c, htay, hP₃b, hRb⟩ := hloc p hp
    exact local_saddle_ball_bound hϕ (h_re_eq p hp) (h_pos p hp).1 (h_pos p hp).2
      hδ hK₃ hK₄ hodd hP₃c htay hP₃b hRb
  choose rp hrp Cp hCp hbound_p using hlocal
  let r : ℝ := if hS : S.Nonempty then
    min (δ / 2) (S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) fun q ↦
      rp q.val q.property) else δ / 2
  have hr_pos : 0 < r := by
    dsimp only [r]; split_ifs with hS
    · exact lt_min (half_pos hδ) ((Finset.lt_inf'_iff _).mpr fun q _ ↦ (hrp q.val q.property).1)
    · exact half_pos hδ
  have hr_lt_δ : r < δ := by
    dsimp only [r]; split_ifs <;>
      [exact (min_le_left _ _).trans_lt (half_lt_self hδ); exact half_lt_self hδ]
  have hr_le_rp : ∀ p (hp : p ∈ S), r ≤ rp p hp := fun p hp ↦ by
    have hS : S.Nonempty := ⟨p, hp⟩
    dsimp only [r]; simp only [hS, ↓reduceDIte]
    exact (min_le_right _ _).trans
      (Finset.inf'_le (f :=
        fun q : {x // x ∈ S} ↦ rp q.val q.property) (Finset.mem_attach S ⟨p, hp⟩))
  obtain ⟨ε, hε, hgap_r⟩ := h_gap r hr_pos
  have hAnn_gap : ∀ p (hp : p ∈ S), ∀ ξ ∈ Metric.ball p (rp p hp) \ Metric.ball p r,
      (ϕ ξ).re ≤ M - ε := fun p hp ξ hξ ↦ hgap_r ξ fun q hq ↦ by
    by_cases hpq : p = q
    · subst hpq; simpa [Metric.mem_ball, not_lt] using hξ.2
    · have hnotq : ξ ∉ Metric.ball q δ := Set.disjoint_left.mp (hdisj_δ p hp q hq hpq)
        (Metric.ball_subset_ball (hrp p hp).2.le hξ.1)
      rw [Metric.mem_ball, not_lt] at hnotq; exact hr_lt_δ.le.trans hnotq
  obtain ⟨Cexp, hCexp, hCexp_le⟩ := exists_exp_decay_div_sq hε (max 1 lam₀)
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 lam₀)) (b := lam₀)
  let J₀ : ℝ := ∫ ξ : ℝ × ℝ, Real.exp (lam₀ * (ϕ ξ).re)
  have hJ₀_nn : 0 ≤ J₀ := integral_nonneg fun _ ↦ Real.exp_nonneg _
  let U : Set (ℝ × ℝ) := ⋃ p ∈ S, Metric.ball p r
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion S fun _ _ ↦ Metric.isOpen_ball.measurableSet
  rw [Asymptotics.isBigO_iff]
  refine ⟨(∑ q ∈ S.attach, Cp q.val q.property) + ((S.card : ℝ) +
    1) * (Cexp * Real.exp (-lam₀ * M) * J₀),
    (eventually_ge_atTop (max 1 lam₀)).mono fun lam hlam ↦ ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_left 1 lam₀).trans hlam
  have hlam_ge0 : lam₀ ≤ lam := (le_max_right 1 lam₀).trans hlam
  have hint : Integrable (fun ξ : ℝ × ℝ ↦ Complex.exp ((lam : ℂ) * ϕ ξ)) :=
    (hint₀.const_mul (Real.exp ((lam - lam₀) * M))).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun ξ ↦ by
        rw [Complex.norm_exp, re_ofReal_mul, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [h_max ξ]))
  have hU_sum : ∫ ξ in U, Complex.exp ((lam : ℂ) * ϕ ξ) =
      ∑ p ∈ S, ∫ ξ in Metric.ball p r, Complex.exp ((lam : ℂ) * ϕ ξ) :=
    MeasureTheory.integral_biUnion_finset S (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
      (fun p hp q hq hpq ↦ (hdisj_δ p hp q hq hpq).mono
        (Metric.ball_subset_ball hr_lt_δ.le) (Metric.ball_subset_ball hr_lt_δ.le))
      (fun _ _ ↦ hint.integrableOn)
  rw [(MeasureTheory.integral_add_compl hU_meas hint).symm, hU_sum, add_sub_right_comm,
    ← Finset.sum_sub_distrib, ← Finset.sum_attach S]
  have hgap_set : ∀ A : Set (ℝ × ℝ), MeasurableSet A → (∀ ξ ∈ A, (ϕ ξ).re ≤ M - ε) →
      ‖∫ ξ in A, Complex.exp ((lam : ℂ) * ϕ ξ)‖ ≤
        (Cexp * Real.exp (-lam₀ * M) * J₀) * (Real.exp (lam * M) / lam ^ 2) := fun A hA hA_le ↦ by
    have h1 : ‖∫ ξ in A, Complex.exp ((lam : ℂ) * ϕ ξ)‖ ≤ Real.exp ((lam - lam₀) * (M - ε)) * J₀ :=
      ((norm_integral_le_integral_norm _).trans <| setIntegral_mono_on hint.norm.integrableOn
        (hint₀.const_mul (Real.exp ((lam - lam₀) * (M - ε)))).integrableOn hA fun ξ hξ ↦ by
          rw [Complex.norm_exp, re_ofReal_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hA_le ξ hξ])).trans <| by
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hint₀
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)) (Real.exp_nonneg _)
    refine h1.trans ?_
    rw [show Real.exp ((lam - lam₀) * (M - ε)) =
      Real.exp (-(lam - lam₀) * ε) * Real.exp (-lam₀ * M) * Real.exp (lam * M) by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
    have hce := hCexp_le lam hlam
    exact (show Real.exp (-(lam - lam₀) * ε) * Real.exp (-lam₀ * M) * Real.exp (lam * M) * J₀ ≤
      (Cexp / lam ^ 2) * Real.exp (-lam₀ * M) * Real.exp (lam * M) * J₀ by gcongr).trans_eq
      (by ring)
  have hterm : ∀ q ∈ S.attach,
      ‖(∫ ξ in Metric.ball q.val r, Complex.exp ((lam : ℂ) * ϕ ξ)) -
          saddleContrib2D (ϕ q.val) (a q.val) (b q.val) (c q.val) lam‖ ≤
        (Cp q.val q.property +
          Cexp * Real.exp (-lam₀ * M) * J₀) * (Real.exp (lam * M) / lam ^ 2) := by
    intro q _
    have hBsplit : ∫ ξ in Metric.ball q.val (rp q.val q.property), Complex.exp ((lam : ℂ) * ϕ ξ) =
        (∫ ξ in Metric.ball q.val r, Complex.exp ((lam : ℂ) * ϕ ξ)) +
          ∫ ξ in Metric.ball q.val (rp q.val q.property) \ Metric.ball q.val r,
            Complex.exp ((lam : ℂ) * ϕ ξ) := by
      conv_lhs =>
        rw [← Set.union_sdiff_cancel (Metric.ball_subset_ball (x :=
          q.val) (hr_le_rp q.val q.property))]
      exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
        (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
        hint.integrableOn hint.integrableOn
    rw [show (∫ ξ in Metric.ball q.val r, Complex.exp ((lam : ℂ) * ϕ ξ)) -
        saddleContrib2D (ϕ q.val) (a q.val) (b q.val) (c q.val) lam =
      ((∫ ξ in Metric.ball q.val (rp q.val q.property), Complex.exp ((lam : ℂ) * ϕ ξ)) -
          saddleContrib2D (ϕ q.val) (a q.val) (b q.val) (c q.val) lam) -
        ∫ ξ in Metric.ball q.val (rp q.val q.property) \ Metric.ball q.val r,
          Complex.exp ((lam : ℂ) * ϕ ξ) by rw [hBsplit]; ring]
    exact (norm_sub_le _ _).trans <| by
      linarith [hbound_p q.val q.property lam hlam1,
        hgap_set (Metric.ball q.val (rp q.val q.property) \ Metric.ball q.val r)
          (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
          (hAnn_gap q.val q.property)]
  have hU_compl := hgap_set Uᶜ hU_meas.compl fun ξ hξ ↦ hgap_r ξ fun p hp ↦ by
    simpa [Metric.mem_ball, not_lt] using fun hmem ↦ hξ (Set.mem_biUnion hp hmem)
  rw [Real.norm_of_nonneg (show 0 ≤ Real.exp (lam * M) / lam ^ 2 by positivity)]
  refine (norm_add_le _ _).trans <|
    (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) hU_compl).trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  ring

end SteepestDescent2D

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Positive witness: for $a = 1, b = 0, c = 1$, the 2D complex Gaussian integral equals $2\pi$. -/
theorem integral_cexp_neg_half_quad2D_identity :
    ∫ u : ℝ × ℝ, Complex.exp (-(1 / 2 : ℂ) *
      ((1 : ℂ) * (u.1 : ℂ) ^ 2 + 2 * (0 : ℂ) * (u.1 : ℂ) * (u.2 : ℂ) + (1 : ℂ) * (u.2 : ℂ) ^ 2)) =
      (2 * ↑Real.pi : ℂ) := by
  simpa [det2D_one_zero_one] using
    integral_cexp_neg_half_quad2D (a := 1) (b := 0) (c := 1) (by norm_num) (by norm_num)

/-- Negative witness: at $a = 1, b = 0, c = -1$, $\mathrm{Re}\,a > 0$ yet
$\mathrm{Re}(\mathrm{schur2D}(1, 0, -1)) = -1 \le 0$. -/
theorem not_schur2D_re_pos_indefinite : 0 < (1 : ℂ).re ∧ ¬ 0 < (schur2D 1 0 (-1)).re := by
  norm_num [schur2D_def]

end Witnesses

end Asymptotics
