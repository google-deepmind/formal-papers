module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.HomologyCauchy
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Hyperbolic-Trigonometric Antiderivatives and Fourier Transforms

This module establishes exact primitives, $L^1(\mathbb{R})$ and $L^2(\mathbb{R})$ membership,
definite integrals, cosine/sine Fourier transforms, and unitary angular-frequency Bochner–Fourier
transforms (`MeasureTheory.bochnerFourier`) for three classical hyperbolic-kernel families on
$\mathbb{R}$:

1. **Hyperbolic secant** $x \mapsto \mathrm{sech}(a x) = (\cosh(a x))^{-1}$ for $a > 0$,
   with definite integral $\pi / a$ and Fourier cosine transform
   $\pi / (a \cosh(\pi \omega / (2a)))$.
2. **Hyperbolic-cosine Poisson kernel**
   $x \mapsto 2 \sin\alpha / (\cosh(2 x) + \cos\alpha)$ for $\alpha \in (-\pi, \pi)$,
   with explicit primitive $2 \arctan(\tanh x \tan(\alpha / 2))$, definite integral $2\alpha$,
   and Fourier cosine transform $2\pi \sinh(\alpha \omega / 2) / \sinh(\pi \omega / 2)$
   for $\omega \ne 0$.
3. **Shifted hyperbolic-cosine kernel**
   $x \mapsto 2 \sin(2 y) / (\cosh(2 x) - \cos(2 y))$ for $y \in (0, \pi)$,
   with explicit primitive $2 \arctan(\tanh x \cot y)$, definite integral $2(\pi - 2 y)$,
   and Fourier cosine transform $2\pi \sinh((\pi / 2 - y)\omega) / \sinh(\pi \omega / 2)$
   for $\omega \ne 0$.

## Main declarations

* `Real.cosh_two_mul_add_cos_pos`, `Real.cosh_two_mul_sub_cos_pos`: strict positivity of
  $\cosh(2 x) + \cos\alpha$ on $(-\pi, \pi)$ and $\cosh(2 x) - \cos(2 y)$ on $(0, \pi)$.
* `Real.hasDerivAt_two_mul_arctan_tanh_mul_tan`,
  `Real.hasDerivAt_two_mul_arctan_tanh_mul_cot`,
  `Real.hasDerivAt_two_mul_arctan_tanh_div_tan`: exact antiderivatives.
* `Real.integrable_inv_cosh_mul`, `Real.memLp_two_inv_cosh_mul`, `Real.integral_inv_cosh_mul`,
  `Real.integrable_cos_mul_inv_cosh`, `Real.integral_cos_mul_inv_cosh`,
  `Real.integral_sin_mul_inv_cosh`, `Real.integral_exp_mul_I_div_cosh`,
  `Real.bochnerFourier_inv_cosh`: $L^1/L^2$ properties and Fourier transforms of
  $\mathrm{sech}(a x)$.
* `Real.integrable_sin_div_cosh_add_cos`, `Real.memLp_two_sin_div_cosh_add_cos`,
  `Real.integral_sin_div_cosh_add_cos`, `Real.integrable_cos_mul_sin_div_cosh_add_cos`,
  `Real.integral_cos_mul_sin_div_cosh_add_cos`, `Real.integral_sin_mul_sin_div_cosh_add_cos`,
  `Real.integral_exp_mul_I_mul_sin_div_cosh_add_cos`,
  `Real.bochnerFourier_sin_div_cosh_add_cos`,
  `Real.bochnerFourier_sin_div_cosh_add_cos_zero`: properties and Fourier transforms of
  $2\sin\alpha / (\cosh(2 x) + \cos\alpha)$.
* `Real.integrable_sin_div_cosh_sub_cos`, `Real.memLp_two_sin_div_cosh_sub_cos`,
  `Real.integral_sin_div_cosh_sub_cos`, `Real.integrable_cos_mul_sin_div_cosh_sub_cos`,
  `Real.integral_cos_mul_sin_div_cosh_sub_cos`, `Real.integral_sin_mul_sin_div_cosh_sub_cos`,
  `Real.bochnerFourier_sin_div_cosh_sub_cos`,
  `Real.bochnerFourier_sin_div_cosh_sub_cos_zero`: properties and Fourier transforms of
  $2\sin(2 y) / (\cosh(2 x) - \cos(2 y))$.

## References

* Holger Frahm, Sascha Gehrmann, Rafael I. Nepomechie, Ana L. Retore, *The $D^{(2)}_{3}$ spin
  chain and its finite-size spectrum*, arXiv:2307.11511 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Real

/-! ### Positivity and antiderivatives for hyperbolic-trigonometric kernels -/

private lemma neg_one_lt_cos_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (-π) π) : -1 < cos α := by
  have hlt : |α| < π := abs_lt.mpr hα
  have hcos : cos π < cos |α| :=
    strictAntiOn_cos ⟨abs_nonneg α, hlt.le⟩ ⟨pi_pos.le, le_rfl⟩ hlt
  rwa [cos_pi, cos_abs] at hcos

/-- For `α ∈ (-π, π)` and `x : ℝ`, `cosh (2 * x) + cos α` is strictly positive. -/
theorem cosh_two_mul_add_cos_pos {α : ℝ} (hα : α ∈ Ioo (-π) π) (x : ℝ) :
    0 < cosh (2 * x) + cos α := by
  linarith [one_le_cosh (2 * x), neg_one_lt_cos_of_mem_Ioo hα]

private lemma sin_pi_sub_two_mul_div (y x : ℝ) :
    2 * sin (π - 2 * y) / (cosh (2 * x) + cos (π - 2 * y)) =
      2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y)) := by
  rw [sin_pi_sub, cos_pi_sub, ← sub_eq_add_neg]

/-- For `y ∈ (0, π)` and `x : ℝ`, `cosh (2 * x) - cos (2 * y)` is strictly positive. -/
theorem cosh_two_mul_sub_cos_pos {y : ℝ} (hy : y ∈ Ioo 0 π) (x : ℝ) :
    0 < cosh (2 * x) - cos (2 * y) := by
  have hα : π - 2 * y ∈ Ioo (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := cosh_two_mul_add_cos_pos hα x
  rwa [cos_pi_sub, ← sub_eq_add_neg] at h

/-- Derivative of `t ↦ 2 * arctan (tanh t * tan (α / 2))` for `α ∈ (-π, π)`. -/
theorem hasDerivAt_two_mul_arctan_tanh_mul_tan {α : ℝ} (hα : α ∈ Ioo (-π) π) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * arctan (tanh t * tan (α / 2)))
      (2 * sin α / (cosh (2 * x) + cos α)) x := by
  have htan : HasDerivAt (fun t : ℝ ↦ tanh t * tan (α / 2))
      (1 / cosh x ^ 2 * tan (α / 2)) x :=
    (hasDerivAt_tanh x).mul_const (tan (α / 2))
  convert htan.arctan.const_mul 2 using 1
  have hcos_half : 0 < cos (α / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hcosh_x : 0 < cosh x := cosh_pos x
  have hden_pos : 0 < cosh (2 * x) + cos α := cosh_two_mul_add_cos_pos hα x
  have hsin_α : sin α = 2 * sin (α / 2) * cos (α / 2) := by
    have := sin_two_mul (α / 2)
    rwa [show 2 * (α / 2) = α by ring] at this
  have hcos_α : cos α = cos (α / 2) ^ 2 - sin (α / 2) ^ 2 := by
    have := cos_two_mul' (α / 2)
    rwa [show 2 * (α / 2) = α by ring] at this
  have hcosh_2x : cosh (2 * x) = cosh x ^ 2 + sinh x ^ 2 := cosh_two_mul x
  have hcomb : 2 * (cosh x ^ 2 * cos (α / 2) ^ 2 + sinh x ^ 2 * sin (α / 2) ^ 2) =
      cosh (2 * x) + cos α := by
    rw [hcosh_2x, hcos_α]
    nlinarith [cosh_sq_sub_sinh_sq x, cos_sq_add_sin_sq (α / 2)]
  rw [tanh_eq_sinh_div_cosh, tan_eq_sin_div_cos]
  have hsum_ne : cosh x ^ 2 * cos (α / 2) ^ 2 + sinh x ^ 2 * sin (α / 2) ^ 2 ≠ 0 := by linarith
  field_simp [hcos_half.ne', hcosh_x.ne', hden_pos.ne', hsum_ne]
  rw [hsin_α, ← hcomb]
  ring

/-- Derivative of `t ↦ 2 * arctan (tanh t * cot y)` for `y ∈ (0, π)`. -/
theorem hasDerivAt_two_mul_arctan_tanh_mul_cot {y : ℝ} (hy : y ∈ Ioo 0 π) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * arctan (tanh t * cot y))
      (2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))) x := by
  have hα : π - 2 * y ∈ Ioo (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := hasDerivAt_two_mul_arctan_tanh_mul_tan hα x
  have htan_eq : tan ((π - 2 * y) / 2) = cot y := by
    rw [show (π - 2 * y) / 2 = π / 2 - y by ring, tan_pi_div_two_sub, ← cot_inv_eq_tan, inv_inv]
  rwa [htan_eq, sin_pi_sub_two_mul_div] at h

/-- Derivative of `t ↦ 2 * arctan (tanh t / tan y)` for `y ∈ (0, π / 2)`. -/
theorem hasDerivAt_two_mul_arctan_tanh_div_tan {y : ℝ} (hy : y ∈ Ioo 0 (π / 2)) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * arctan (tanh t / tan y))
      (2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))) x := by
  have hy' : y ∈ Ioo 0 π := ⟨hy.1, hy.2.trans (by linarith [pi_pos])⟩
  simpa [div_eq_mul_inv, cot_inv_eq_tan] using hasDerivAt_two_mul_arctan_tanh_mul_cot hy' x

/-! ### Complex contour residue and hyperbolic bounds (internal helpers) -/

private lemma abs_sinh_le_norm_cosh_add_mul_I (a b : ℝ) :
    |sinh a| ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ := by
  have hsplit : Complex.cosh ((a : ℂ) + (b : ℂ) * I) =
      ((cosh a * cos b : ℝ) : ℂ) + ((sinh a * sin b : ℝ) : ℂ) * I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hsq : ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = sinh a ^ 2 + cos b ^ 2 := by
    rw [hsplit, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have hch : cosh a ^ 2 = 1 + sinh a ^ 2 := by linarith [cosh_sq_sub_sinh_sq a]
    nlinarith [hch, cos_sq_add_sin_sq b]
  have hle : sinh a ^ 2 ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
    rw [hsq]
    linarith [sq_nonneg (cos b)]
  calc
    |sinh a| = √(sinh a ^ 2) := (sqrt_sq_eq_abs _).symm
    _ ≤ √(‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ ^ 2) := sqrt_le_sqrt hle
    _ = ‖Complex.cosh ((a : ℂ) + (b : ℂ) * I)‖ := sqrt_sq (norm_nonneg _)

private lemma rectBoundary_integral_div_eq_of_simple_pole {num den : ℂ → ℂ} {U : Set ℂ}
    {z w p : ℂ} (hU : IsOpen U) (hRect : Rectangle z w ⊆ U)
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hnum : DifferentiableOn ℂ num U) (hden : DifferentiableOn ℂ den U)
    (hden_p : den p = 0) (hden_ne : ∀ u ∈ U, u ≠ p → den u ≠ 0)
    (hderiv_p : deriv den p ≠ 0) :
    (∫ x : ℝ in z.re..w.re, num ((x : ℂ) + (z.im : ℂ) * I) / den ((x : ℂ) + (z.im : ℂ) * I)) -
      (∫ x : ℝ in z.re..w.re, num ((x : ℂ) + (w.im : ℂ) * I) / den ((x : ℂ) + (w.im : ℂ) * I)) +
      I * (∫ y : ℝ in z.im..w.im,
        num ((w.re : ℂ) + (y : ℂ) * I) / den ((w.re : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in z.im..w.im,
        num ((z.re : ℂ) + (y : ℂ) * I) / den ((z.re : ℂ) + (y : ℂ) * I)) =
      2 * (π : ℂ) * I * (num p / deriv den p) := by
  have hp_int : p ∈ interior (Rectangle z w) := by
    rw [interior_rectangle (hp.1.1.trans hp.1.2).le (hp.2.1.trans hp.2.2).le]
    exact hp
  have hpU : U ∈ 𝓝 p := hU.mem_nhds (hRect (interior_subset hp_int))
  have hp_not_fr : p ∉ frontier (Rectangle z w) :=
    disjoint_left.1 disjoint_interior_frontier hp_int
  have hhoff : ∀ t : ℝ, rectBoundary z w t ≠ p := fun t ht ↦
    hp_not_fr (ht ▸ rectBoundary_mem_frontier t)
  have hdslope_diff : DifferentiableOn ℂ (dslope den p) U :=
    (Complex.differentiableOn_dslope hpU).mpr hden
  have hdslope_ne : ∀ u ∈ U, dslope den p u ≠ 0 := fun u hu ↦ by
    rcases eq_or_ne u p with rfl | hup
    · rwa [dslope_same]
    · intro h0
      have hmul := sub_smul_dslope den p u
      rw [hden_p, sub_zero, smul_eq_mul, h0, mul_zero] at hmul
      exact hden_ne u hu hup hmul.symm
  set q : ℂ → ℂ := fun u ↦ num u / dslope den p u
  have hcif := TauCeti.Contour.cauchyIntegralFormula_nullHomologous hU
    (hnum.div hdslope_diff hdslope_ne)
    (isPiecewiseC1On_rectBoundary z w).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect (rectBoundary_mem_rectangle t))
    (by rw [rectBoundary_zero, rectBoundary_four])
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect) (fun t _ ↦ hhoff t)
  rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hp, mul_one] at hcif
  change ∫ t in (0 : ℝ)..4, deriv (rectBoundary z w) t • (q (rectBoundary z w t) /
      (rectBoundary z w t - p)) = 2 * (π : ℂ) * I * q p at hcif
  have hcongr : ∫ t in (0 : ℝ)..4, deriv (rectBoundary z w) t • (q (rectBoundary z w t) /
      (rectBoundary z w t - p)) =
      ∫ t in (0 : ℝ)..4, deriv (rectBoundary z w) t •
        (num (rectBoundary z w t) / den (rectBoundary z w t)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hne : rectBoundary z w t - p ≠ 0 := sub_ne_zero.mpr (hhoff t)
    have hdu : den (rectBoundary z w t) = (rectBoundary z w t - p) * dslope den p
        (rectBoundary z w t) := by
      have hmul := sub_smul_dslope den p (rectBoundary z w t)
      rw [hden_p, sub_zero, smul_eq_mul] at hmul
      exact hmul.symm
    simp only [q, hdu]
    congr 1
    field_simp [hne]
  have hcont_fr : ContinuousOn (fun u : ℂ ↦ num u / den u) (frontier (Rectangle z w)) := by
    have hfr_U : frontier (Rectangle z w) ⊆ U :=
      (isClosed_rectangle z w).frontier_subset.trans hRect
    exact (hnum.continuousOn.mono hfr_U).div (hden.continuousOn.mono hfr_U) fun u hu ↦
      hden_ne u (hfr_U hu) (fun hup ↦ hp_not_fr (hup ▸ hu))
  have hrect := integral_rectBoundary (z := z) (w := w) hcont_fr
  rw [← hcongr, hcif, show q p = num p / deriv den p by simp [q, dslope_same]] at hrect
  simpa [smul_eq_mul] using hrect.symm

private lemma tendsto_sinh_atTop' : Tendsto sinh atTop atTop := by
  have h : sinh = fun x : ℝ ↦ (exp x + -exp (-x)) / 2 :=
    funext fun x ↦ by rw [sinh_eq, sub_eq_add_neg]
  rw [h]
  exact (tendsto_exp_atTop.atTop_add
    (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg).atTop_div_const
      (by norm_num : (0 : ℝ) < 2)

private lemma vertical_rect_div_cosh_tendsto_zero {d : ℝ} (hd : 0 < d) (c : ℂ) (ω : ℝ)
    {a b : ℝ} (hab : a ≤ b) {σ : ℝ} (hσ : |σ| = 1) :
    Tendsto (fun R : ℝ ↦ ∫ y : ℝ in a..b,
        Complex.exp (I * (ω : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I)) /
          (Complex.cosh ((d : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I)) + c))
      atTop (𝓝 0) := by
  have hsinh_lim : Tendsto (fun R : ℝ ↦
      (b - a) * exp (max (-ω * a) (-ω * b)) / (sinh (d * R) - ‖c‖)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_sinh_atTop'.comp (tendsto_id.const_mul_atTop hd)).atTop_add tendsto_const_nhds)
  refine squeeze_zero_norm' ?_ hsinh_lim
  have hge : ∀ᶠ R in atTop, ‖c‖ + 1 ≤ sinh (d * R) :=
    (tendsto_sinh_atTop'.comp (tendsto_id.const_mul_atTop hd)).eventually_ge_atTop (‖c‖ + 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hge] with R hR hsinh
  have hbd : ∀ y ∈ uIoc a b,
      ‖Complex.exp (I * (ω : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I)) /
        (Complex.cosh ((d : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I)) + c)‖ ≤
      exp (max (-ω * a) (-ω * b)) / (sinh (d * R) - ‖c‖) := by
    intro y hy
    rw [uIoc_of_le hab] at hy
    rw [norm_div]
    have hnum_bd : ‖Complex.exp (I * (ω : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
        exp (max (-ω * a) (-ω * b)) := by
      rw [Complex.norm_exp, show (I * (ω : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I)).re =
        -ω * y by simp]
      refine exp_le_exp.mpr ?_
      rcases le_or_gt 0 ω with hω0 | hω0
      · exact le_trans (by nlinarith [hy.1]) (le_max_left _ _)
      · exact le_trans (by nlinarith [hy.2]) (le_max_right _ _)
    have hden_bd : sinh (d * R) - ‖c‖ ≤
        ‖Complex.cosh ((d : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I)) + c‖ := by
      have hsplit : (d : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I) =
          ((d * (σ * R) : ℝ) : ℂ) + ((d * y : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      have hcosh_le : sinh (d * R) ≤
          ‖Complex.cosh ((d : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
        rw [hsplit]
        have h1 := abs_sinh_le_norm_cosh_add_mul_I (d * (σ * R)) (d * y)
        have h2 : |sinh (d * (σ * R))| = sinh (d * R) := by
          rw [abs_sinh, abs_mul, abs_mul, abs_of_pos hd, hσ, one_mul,
            abs_of_pos (by linarith : (0 : ℝ) < R)]
        rwa [h2] at h1
      have htri := norm_sub_le (Complex.cosh ((d : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * I)) + c) c
      simp only [add_sub_cancel_right] at htri
      linarith
    exact div_le_div₀ (exp_pos _).le hnum_bd (by linarith) hden_bd
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm, mul_div_assoc] using hnorm

private lemma integrable_of_bound_inv_cosh_mul {E : Type*} [NormedAddCommGroup E] {a C : ℝ}
    (ha : 0 < a) {f : ℝ → E} (hcont : Continuous f) (hbnd : ∀ x : ℝ, ‖f x‖ ≤ C * (cosh (a * x))⁻¹) :
    Integrable f := by
  have hexp : Integrable (fun x : ℝ ↦ (2 * max C 0) * exp (-(a * |x|))) :=
    (TauCeti.integrable_exp_neg_mul_abs ha).const_mul _
  refine hexp.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hch : exp (a * |x|) / 2 ≤ cosh (a * x) := by
    calc exp (a * |x|) / 2 = exp |a * x| / 2 := by rw [abs_mul, abs_of_pos ha]
      _ ≤ (exp |a * x| + exp (-|a * x|)) / 2 := by linarith [exp_pos (-|a * x|)]
      _ = cosh |a * x| := (cosh_eq _).symm
      _ = cosh (a * x) := cosh_abs _
  have hinv : (cosh (a * x))⁻¹ ≤ 2 * exp (-(a * |x|)) := by
    have hexp_pos : 0 < exp (a * |x|) := exp_pos _
    rw [← one_div, div_le_iff₀ (cosh_pos _), exp_neg]
    have h1 : exp (a * |x|) * (exp (a * |x|))⁻¹ = 1 := mul_inv_cancel₀ hexp_pos.ne'
    nlinarith [hch, h1, inv_pos.mpr hexp_pos]
  calc
    ‖f x‖ ≤ C * (cosh (a * x))⁻¹ := hbnd x
    _ ≤ max C 0 * (cosh (a * x))⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (inv_nonneg.mpr (cosh_pos _).le)
    _ ≤ max C 0 * (2 * exp (-(a * |x|))) :=
      mul_le_mul_of_nonneg_left hinv (le_max_right C 0)
    _ = 2 * max C 0 * exp (-(a * |x|)) := by ring

private lemma memLp_two_of_integrable_and_bound {f : ℝ → ℝ} (hf : Integrable f)
    {C : ℝ} (hbnd : ∀ x : ℝ, |f x| ≤ C) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine (hf.norm.const_mul (max C 0)).mono'
    (hf.aestronglyMeasurable.pow 2) (.of_forall fun x ↦ ?_)
  rw [norm_eq_abs, abs_pow, sq, norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hbnd x).trans (le_max_left C 0)) (abs_nonneg _)

private lemma two_pi_rpow_neg_half_mul_pi :
    (2 * π) ^ (-((1 : ℕ) : ℝ) / 2) * π = √(π / 2) := by
  rw [Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    rpow_neg (by positivity), ← sqrt_eq_rpow]
  have hsq : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  rw [inv_mul_eq_div, div_eq_iff hsq.ne', ← sqrt_mul (by positivity),
    show π / 2 * (2 * π) = π ^ 2 by ring, sqrt_sq pi_pos.le]

private lemma two_pi_rpow_neg_half_mul_two_pi :
    (2 * π) ^ (-((1 : ℕ) : ℝ) / 2) * (2 * π) = √(2 * π) := by
  rw [Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    rpow_neg (by positivity), ← sqrt_eq_rpow]
  have hsq : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  rw [inv_mul_eq_div, div_eq_iff hsq.ne', ← sqrt_mul (by positivity), ← sq, sqrt_sq (by positivity)]

/-! ### Hyperbolic secant integrability, $L^2$, and Fourier transform -/

/-- For `a > 0`, `x ↦ (cosh (a * x))⁻¹` is integrable on `ℝ`. -/
theorem integrable_inv_cosh_mul {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ (cosh (a * x))⁻¹) := by
  have hcont : Continuous (fun x : ℝ ↦ (cosh (a * x))⁻¹) :=
    (continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀ fun x ↦ (cosh_pos _).ne'
  exact integrable_of_bound_inv_cosh_mul (C := 1) ha hcont fun x ↦ by
    rw [one_mul, norm_of_nonneg (inv_nonneg.mpr (cosh_pos _).le)]

/-- For `a > 0`, `x ↦ (cosh (a * x))⁻¹` belongs to `L²(ℝ)`. -/
theorem memLp_two_inv_cosh_mul {a : ℝ} (ha : 0 < a) :
    MemLp (fun x : ℝ ↦ (cosh (a * x))⁻¹) 2 volume :=
  memLp_two_of_integrable_and_bound (integrable_inv_cosh_mul ha) fun x ↦ by
    rw [abs_of_pos (inv_pos.mpr (cosh_pos _))]
    exact inv_le_one_of_one_le₀ (one_le_cosh _)

/-- For `a > 0` and `ω : ℝ`, `x ↦ cos (ω * x) / cosh (a * x)` is integrable on `ℝ`. -/
theorem integrable_cos_mul_inv_cosh {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ cos (ω * x) / cosh (a * x)) := by
  have hcont : Continuous (fun x : ℝ ↦ cos (ω * x) / cosh (a * x)) :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).div
      (continuous_cosh.comp (continuous_const.mul continuous_id)) fun x ↦ (cosh_pos _).ne'
  refine (integrable_inv_cosh_mul ha).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [norm_div, norm_eq_abs, norm_of_nonneg (cosh_pos _).le, div_eq_mul_inv]
  simpa using mul_le_mul_of_nonneg_right (abs_cos_le_one (ω * x))
    (inv_nonneg.mpr (cosh_pos (a * x)).le)

/-- For `a > 0` and `ω : ℝ`, `x ↦ exp (I * ω * x) / cosh (a * x)` is integrable on `ℝ`. -/
theorem integrable_exp_mul_I_div_cosh {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (I * (ω : ℂ) * (x : ℂ)) /
      Complex.cosh ((a : ℂ) * (x : ℂ))) := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (I * (ω : ℂ) * (x : ℂ)) /
      Complex.cosh ((a : ℂ) * (x : ℂ))) := by
    refine (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div
      (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal)) fun x ↦ ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.ofReal_ne_zero]
    exact (cosh_pos _).ne'
  refine integrable_of_bound_inv_cosh_mul (C := 1) ha hcont fun x ↦ ?_
  rw [norm_div, Complex.norm_exp, show (I * (ω : ℂ) * (x : ℂ)).re = 0 by simp, exp_zero,
    ← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real,
    norm_of_nonneg (cosh_pos _).le, one_mul, one_div]

private lemma cosh_pi_mul_ne_zero_strip {u : ℂ} (hu : u.im ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4))
    (hup : u ≠ (1 / 2 : ℂ) * I) : Complex.cosh ((π : ℂ) * u) ≠ 0 := by
  intro h0
  have hcos0 : Complex.cos ((π : ℂ) * u * I) = 0 := by simpa [Complex.cos_mul_I] using h0
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos0
  have hk2 : 2 * ((π : ℂ) * u * I) = (2 * (k : ℂ) + 1) * (π : ℂ) := by rw [hk]; ring
  rw [Complex.ext_iff] at hk2
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_im, add_zero, zero_mul,
    I_re, I_im, mul_one, re_ofNat, im_ofNat, add_re, intCast_re, one_re, add_im, intCast_im,
    one_im] at hk2
  have hre0 : u.re = 0 := by
    have : π * u.re = 0 := by linarith [hk2.2]
    exact (mul_eq_zero.mp this).resolve_left pi_pos.ne'
  have him : 2 * u.im = -(2 * (k : ℝ) + 1) := by
    have : -(2 * u.im * π) = (2 * (k : ℝ) + 1) * π := by linarith [hk2.1]
    exact mul_right_cancel₀ pi_pos.ne' (by linarith)
  have hk_eq : k = -1 := by
    have h1 : (-(1 / 4 : ℝ)) < -(2 * (k : ℝ) + 1) / 2 := by linarith [hu.1, him]
    have h2 : -(2 * (k : ℝ) + 1) / 2 < 5 / 4 := by linarith [hu.2, him]
    have hk1 : (-2 : ℤ) < k := by exact_mod_cast (by linarith : (-2 : ℝ) < (k : ℝ))
    have hk2' : k < (0 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (0 : ℝ))
    omega
  apply hup
  apply Complex.ext <;> simp [hre0]
  have hk' : (k : ℝ) = -1 := by exact_mod_cast hk_eq
  linarith

private lemma integral_exp_mul_I_div_cosh_pi (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (I * (ω : ℂ) * (x : ℂ)) / Complex.cosh ((π : ℂ) * (x : ℂ)) =
      ((1 / cosh (ω / 2) : ℝ) : ℂ) := by
  set num : ℂ → ℂ := fun u ↦ Complex.exp (I * (ω : ℂ) * u)
  set den : ℂ → ℂ := fun u ↦ Complex.cosh ((π : ℂ) * u)
  set f : ℂ → ℂ := fun u ↦ num u / den u
  set p : ℂ := (1 / 2 : ℂ) * I
  set U : Set ℂ := {u : ℂ | u.im ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4)}
  have hU : IsOpen U := isOpen_Ioo.preimage Complex.continuous_im
  have hden_ne : ∀ u ∈ U, u ≠ p → den u ≠ 0 := fun _ hu hup ↦ cosh_pi_mul_ne_zero_strip hu hup
  have hden_p : den p = 0 := by
    have hp' : (π : ℂ) * p = ((π / 2 : ℝ) : ℂ) * I := by simp [p]; ring
    rw [show den p = Complex.cosh ((π : ℂ) * p) from rfl, hp', Complex.cosh_mul_I,
      ← Complex.ofReal_cos, cos_pi_div_two, Complex.ofReal_zero]
  have hderiv_p : deriv den p = (π : ℂ) * I := by
    have h1 : HasDerivAt den (Complex.sinh ((π : ℂ) * p) * ((π : ℂ) * 1)) p :=
      (Complex.hasDerivAt_cosh ((π : ℂ) * p)).comp p ((hasDerivAt_id p).const_mul (π : ℂ))
    have hval : Complex.sinh ((π : ℂ) * p) = I := by
      have hp' : (π : ℂ) * p = ((π / 2 : ℝ) : ℂ) * I := by simp [p]; ring
      rw [hp', Complex.sinh_mul_I, ← Complex.ofReal_sin, sin_pi_div_two]
      simp
    rw [hval, mul_one, mul_comm] at h1
    exact h1.deriv
  have hnum_diff : DifferentiableOn ℂ num U := fun u _ ↦
    ((differentiableAt_const (I * (ω : ℂ))).mul differentiableAt_id).cexp.differentiableWithinAt
  have hden_diff : DifferentiableOn ℂ den U := fun u _ ↦
    (Complex.differentiableAt_cosh.comp u
      ((differentiableAt_const (π : ℂ)).mul differentiableAt_id)).differentiableWithinAt
  have hderiv_ne : deriv den p ≠ 0 := by
    rw [hderiv_p]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne') I_ne_zero
  have hrect : ∀ R : ℝ, 1 ≤ R →
      ((1 : ℂ) + Complex.exp (-(ω : ℂ))) * (∫ x : ℝ in (-R)..R, f (x : ℂ)) +
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I)) =
        2 * (π : ℂ) * I * (num p / deriv den p) := by
    intro R hR
    set z : ℂ := (-R : ℂ) + (0 : ℂ) * I
    set w : ℂ := (R : ℂ) + (1 : ℂ) * I
    have hRect : Rectangle z w ⊆ U := fun u hu ↦ by
      have him : u.im ∈ Icc (0 : ℝ) 1 := by
        simpa [z, w, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu.2
      exact ⟨by linarith [him.1], by linarith [him.2]⟩
    have hp_in : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z, w, p] <;> linarith
    have hres := rectBoundary_integral_div_eq_of_simple_pole hU hRect hp_in hnum_diff hden_diff
      hden_p hden_ne hderiv_ne
    have hzre : z.re = -R := by simp [z]
    have hzim : z.im = 0 := by simp [z]
    have hwre : w.re = R := by simp [w]
    have hwim : w.im = 1 := by simp [w]
    rw [hzre, hzim, hwre, hwim] at hres
    simp only [Complex.ofReal_zero, Complex.ofReal_one] at hres
    have hbot : (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (0 : ℂ) * I)) =
        ∫ x : ℝ in (-R)..R, f (x : ℂ) := by congr 1; ext x; simp
    have htop : (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (1 : ℂ) * I)) =
        -Complex.exp (-(ω : ℂ)) * (∫ x : ℝ in (-R)..R, f (x : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x
      simp only [f, num, den]
      have h1 : Complex.exp (I * (ω : ℂ) * ((x : ℂ) + (1 : ℂ) * I)) =
          Complex.exp (-(ω : ℂ)) * Complex.exp (I * (ω : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring_nf; simp [Complex.I_sq]; ring
      have h2 : Complex.cosh ((π : ℂ) * ((x : ℂ) + (1 : ℂ) * I)) =
          -Complex.cosh ((π : ℂ) * (x : ℂ)) := by
        have heq : (π : ℂ) * ((x : ℂ) + (1 : ℂ) * I) = (π : ℂ) * (x : ℂ) + (π : ℂ) * I := by ring
        rw [heq, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_pi, sin_pi]
        simp
      rw [h1, h2]; ring
    rw [hbot, htop] at hres
    simpa [sub_neg_eq_add, add_mul, one_mul] using hres
  have hf_int : Integrable (fun x : ℝ ↦ f (x : ℂ)) := integrable_exp_mul_I_div_cosh pi_pos ω
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      ((1 : ℂ) + Complex.exp (-(ω : ℂ))) * (∫ x : ℝ in (-R)..R, f (x : ℂ)) +
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 (((1 : ℂ) + Complex.exp (-(ω : ℂ))) * (∫ x : ℝ, f (x : ℂ)))) := by
    have hmain := intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
    have hr1 : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
      simpa [f, num, den] using vertical_rect_div_cosh_tendsto_zero pi_pos 0 ω
        (by norm_num : (0 : ℝ) ≤ 1) (σ := 1) (by norm_num)
    have hr2 : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
      simpa [f, num, den] using vertical_rect_div_cosh_tendsto_zero pi_pos 0 ω
        (by norm_num : (0 : ℝ) ≤ 1) (σ := -1) (by norm_num)
    simpa using ((hmain.const_mul _).add (hr1.const_mul I)).sub (hr2.const_mul I)
  have hlim_const : Tendsto (fun R : ℝ ↦
      ((1 : ℂ) + Complex.exp (-(ω : ℂ))) * (∫ x : ℝ in (-R)..R, f (x : ℂ)) +
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 (2 * (π : ℂ) * I * (num p / deriv den p))) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ (hrect R hR).symm)
  have heq := tendsto_nhds_unique hlim_rhs hlim_const
  have hrhs_val : 2 * (π : ℂ) * I * (num p / deriv den p) =
      2 * ((exp (-(ω / 2)) : ℝ) : ℂ) := by
    have hnum_p : num p = ((exp (-(ω / 2)) : ℝ) : ℂ) := by
      simp only [num, p]
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hnum_p, hderiv_p]
    have hpi_ne : (π : ℂ) * I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne') I_ne_zero
    field_simp [hpi_ne]
  have h1e_ne : (1 : ℂ) + Complex.exp (-(ω : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_ne_zero]
    linarith [exp_pos (-ω)]
  rw [hrhs_val] at heq
  apply mul_left_cancel₀ h1e_ne
  rw [heq, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
  congr 1
  rw [cosh_eq]
  have he1 : exp (ω / 2) * exp (-(ω / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have he2 : exp (-(ω / 2)) * exp (-(ω / 2)) = exp (-ω) := by
    rw [← exp_add]; congr 1; ring
  have hpos : 0 < (exp (ω / 2) + exp (-(ω / 2))) / 2 := by positivity
  field_simp [hpos.ne']
  nlinarith [he1, he2]

/-- Complex Fourier integral of `x ↦ (cosh (a * x))⁻¹` for `a > 0`. -/
theorem integral_exp_mul_I_div_cosh {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (I * (ω : ℂ) * (x : ℂ)) / Complex.cosh ((a : ℂ) * (x : ℂ)) =
      ((π / (a * cosh (π * ω / (2 * a))) : ℝ) : ℂ) := by
  have hsub := Measure.integral_comp_mul_left
    (fun v : ℝ ↦ Complex.exp (I * ((π * ω / a : ℝ) : ℂ) * (v : ℂ)) /
      Complex.cosh ((π : ℂ) * (v : ℂ))) (a / π)
  have hrew : (fun x : ℝ ↦ Complex.exp (I * ((π * ω / a : ℝ) : ℂ) * ((a / π * x : ℝ) : ℂ)) /
      Complex.cosh ((π : ℂ) * ((a / π * x : ℝ) : ℂ))) =
      fun x : ℝ ↦ Complex.exp (I * (ω : ℂ) * (x : ℂ)) / Complex.cosh ((a : ℂ) * (x : ℂ)) := by
    ext x
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    congr 2
    · push_cast; field_simp [hpi, ha']
    · push_cast; field_simp [hpi]
  rw [hrew] at hsub
  rw [hsub, integral_exp_mul_I_div_cosh_pi (π * ω / a)]
  have hpos : 0 < a / π := div_pos ha pi_pos
  rw [abs_of_pos (inv_pos.mpr hpos), real_smul, ← Complex.ofReal_mul]
  congr 1
  rw [show π * ω / a / 2 = π * ω / (2 * a) by ring, inv_div]
  field_simp [ha.ne', (cosh_pos _).ne']

private lemma cexp_I_mul_ofReal_re (θ : ℝ) : (Complex.exp (I * (θ : ℂ))).re = cos θ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

private lemma cexp_I_mul_ofReal_im (θ : ℝ) : (Complex.exp (I * (θ : ℂ))).im = sin θ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

/-- Fourier cosine integral of `x ↦ (cosh (a * x))⁻¹` for `a > 0`. -/
theorem integral_cos_mul_inv_cosh {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ x : ℝ, cos (ω * x) / cosh (a * x) = π / (a * cosh (π * ω / (2 * a))) := by
  have hint := integrable_exp_mul_I_div_cosh ha ω
  have hre := (integral_re hint).trans (congrArg RCLike.re (integral_exp_mul_I_div_cosh ha ω))
  have hrew : (fun x : ℝ ↦ RCLike.re (Complex.exp (I * (ω : ℂ) * (x : ℂ)) /
      Complex.cosh ((a : ℂ) * (x : ℂ)))) = fun x : ℝ ↦ cos (ω * x) / cosh (a * x) := by
    ext x
    rw [RCLike.re_to_complex, ← Complex.ofReal_mul a x, ← Complex.ofReal_cosh,
      Complex.div_ofReal_re, mul_assoc, ← Complex.ofReal_mul ω x, cexp_I_mul_ofReal_re]
  rwa [hrew] at hre

/-- Odd Fourier sine integral of `x ↦ (cosh (a * x))⁻¹` vanishes for `a > 0`. -/
theorem integral_sin_mul_inv_cosh {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ x : ℝ, sin (ω * x) / cosh (a * x) = 0 := by
  have hint := integrable_exp_mul_I_div_cosh ha ω
  have him := (integral_im hint).trans (congrArg RCLike.im (integral_exp_mul_I_div_cosh ha ω))
  have hrew : (fun x : ℝ ↦ RCLike.im (Complex.exp (I * (ω : ℂ) * (x : ℂ)) /
      Complex.cosh ((a : ℂ) * (x : ℂ)))) = fun x : ℝ ↦ sin (ω * x) / cosh (a * x) := by
    ext x
    rw [RCLike.im_to_complex, ← Complex.ofReal_mul a x, ← Complex.ofReal_cosh,
      Complex.div_ofReal_im, mul_assoc, ← Complex.ofReal_mul ω x, cexp_I_mul_ofReal_im]
  rwa [hrew] at him

/-- Definite integral `∫ x, (cosh (a * x))⁻¹ = π / a` for `a > 0`. -/
theorem integral_inv_cosh_mul {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, (cosh (a * x))⁻¹ = π / a := by
  simpa [one_div] using integral_cos_mul_inv_cosh ha 0

/-- Unitary angular-frequency Bochner–Fourier transform of `x ↦ (cosh (a * x))⁻¹` for `a > 0`. -/
theorem bochnerFourier_inv_cosh {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    bochnerFourier (fun x : ℝ ↦ ((cosh (a * x))⁻¹ : ℂ)) ξ =
      ((√(π / 2) / (a * cosh (π * ξ / (2 * a))) : ℝ) : ℂ) := by
  rw [bochnerFourier_def, Module.finrank_self]
  have hscalar : ∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * I) • ((cosh (a * x))⁻¹ : ℂ) =
      ∫ x : ℝ, Complex.exp (I * ((-ξ : ℝ) : ℂ) * (x : ℂ)) / Complex.cosh ((a : ℂ) * (x : ℂ)) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hinner : ⟪x, ξ⟫_ℝ = x * ξ := by simp [mul_comm]
    rw [hinner, smul_eq_mul, div_eq_mul_inv, ← Complex.ofReal_mul, ← Complex.ofReal_cosh]
    congr 2
    push_cast
    ring
  rw [hscalar, integral_exp_mul_I_div_cosh ha (-ξ), real_smul, ← Complex.ofReal_mul]
  congr 1
  rw [show π * (-ξ) / (2 * a) = -(π * ξ / (2 * a)) by ring, cosh_neg]
  calc
    (2 * π) ^ (-((1 : ℕ) : ℝ) / 2) * (π / (a * cosh (π * ξ / (2 * a))))
        = ((2 * π) ^ (-((1 : ℕ) : ℝ) / 2) * π) / (a * cosh (π * ξ / (2 * a))) := by ring
    _ = √(π / 2) / (a * cosh (π * ξ / (2 * a))) := by rw [two_pi_rpow_neg_half_mul_pi]

/-! ### Poisson-type hyperbolic kernel `2 * sin α / (cosh (2 * x) + cos α)` -/

private lemma cosh_two_mul_add_cos_inv_le {α : ℝ} (hα : α ∈ Ioo (-π) π) (x : ℝ) :
    (cosh (2 * x) + cos α)⁻¹ ≤ 2 / (1 + cos α) * (cosh (2 * x))⁻¹ := by
  have hc1 : 0 < 1 + cos α := by simpa using cosh_two_mul_add_cos_pos hα 0
  have hden_pos : 0 < cosh (2 * x) + cos α := cosh_two_mul_add_cos_pos hα x
  have hch_pos : 0 < cosh (2 * x) := cosh_pos _
  have hlower : (1 + cos α) / 2 * cosh (2 * x) ≤ cosh (2 * x) + cos α := by
    nlinarith [sub_nonneg.mpr (cos_le_one α), one_le_cosh (2 * x)]
  rw [← one_div, div_le_iff₀ hden_pos]
  calc
    (1 : ℝ) = ((1 + cos α) / 2 * cosh (2 * x)) * (2 / (1 + cos α) * (cosh (2 * x))⁻¹) := by
      field_simp [hc1.ne', hch_pos.ne']
    _ ≤ (cosh (2 * x) + cos α) * (2 / (1 + cos α) * (cosh (2 * x))⁻¹) :=
      mul_le_mul_of_nonneg_right hlower (by positivity)
    _ = 2 / (1 + cos α) * (cosh (2 * x))⁻¹ * (cosh (2 * x) + cos α) := by ring

/-- For `α ∈ (-π, π)`, `x ↦ 2 * sin α / (cosh (2 * x) + cos α)` is integrable on `ℝ`. -/
theorem integrable_sin_div_cosh_add_cos {α : ℝ} (hα : α ∈ Ioo (-π) π) :
    Integrable (fun x : ℝ ↦ 2 * sin α / (cosh (2 * x) + cos α)) := by
  have hcont : Continuous (fun x : ℝ ↦ 2 * sin α / (cosh (2 * x) + cos α)) :=
    continuous_const.div
      ((continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const)
      fun x ↦ (cosh_two_mul_add_cos_pos hα x).ne'
  refine integrable_of_bound_inv_cosh_mul (C := 4 * |sin α| / (1 + cos α)) two_pos hcont fun x ↦ ?_
  have hden_pos : 0 < cosh (2 * x) + cos α := cosh_two_mul_add_cos_pos hα x
  rw [norm_div, norm_mul, norm_of_nonneg (by norm_num), norm_eq_abs,
    norm_of_nonneg hden_pos.le, div_eq_mul_inv]
  calc
    2 * |sin α| * (cosh (2 * x) + cos α)⁻¹
        ≤ 2 * |sin α| * (2 / (1 + cos α) * (cosh (2 * x))⁻¹) :=
      mul_le_mul_of_nonneg_left (cosh_two_mul_add_cos_inv_le hα x) (by positivity)
    _ = 4 * |sin α| / (1 + cos α) * (cosh (2 * x))⁻¹ := by ring

/-- For `α ∈ (-π, π)`, `x ↦ 2 * sin α / (cosh (2 * x) + cos α)` belongs to `L²(ℝ)`. -/
theorem memLp_two_sin_div_cosh_add_cos {α : ℝ} (hα : α ∈ Ioo (-π) π) :
    MemLp (fun x : ℝ ↦ 2 * sin α / (cosh (2 * x) + cos α)) 2 volume := by
  have hc1 : 0 < 1 + cos α := by simpa using cosh_two_mul_add_cos_pos hα 0
  refine memLp_two_of_integrable_and_bound (C := 2 * |sin α| / (1 + cos α))
    (integrable_sin_div_cosh_add_cos hα) fun x ↦ ?_
  have hden_ge : 1 + cos α ≤ cosh (2 * x) + cos α := by linarith [one_le_cosh (2 * x)]
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (cosh_two_mul_add_cos_pos hα x)]
  exact div_le_div_of_nonneg_left (by positivity) hc1 hden_ge

/-- Definite integral `∫ x, 2 * sin α / (cosh (2 * x) + cos α) = 2 * α` for `α ∈ (-π, π)`. -/
theorem integral_sin_div_cosh_add_cos {α : ℝ} (hα : α ∈ Ioo (-π) π) :
    ∫ x : ℝ, 2 * sin α / (cosh (2 * x) + cos α) = 2 * α := by
  have harctan : arctan (tan (α / 2)) = α / 2 :=
    arctan_tan (by linarith [hα.1]) (by linarith [hα.2])
  have htop : Tendsto (fun t : ℝ ↦ 2 * arctan (tanh t * tan (α / 2))) atTop (𝓝 α) := by
    have ht := (continuous_arctan.continuousAt.tendsto.comp
      (tendsto_tanh_atTop.mul_const (tan (α / 2)))).const_mul 2
    simpa [one_mul, harctan, show 2 * (α / 2) = α by ring] using ht
  have hbot : Tendsto (fun t : ℝ ↦ 2 * arctan (tanh t * tan (α / 2))) atBot (𝓝 (-α)) := by
    have ht := (continuous_arctan.continuousAt.tendsto.comp
      (tendsto_tanh_atBot.mul_const (tan (α / 2)))).const_mul 2
    simpa [neg_one_mul, arctan_neg, harctan, show -(2 * (α / 2)) = -α by ring] using ht
  have hint := integral_of_hasDerivAt_of_tendsto (hasDerivAt_two_mul_arctan_tanh_mul_tan hα)
    (integrable_sin_div_cosh_add_cos hα) hbot htop
  linarith

/-- For `α ∈ (-π, π)` and `ω : ℝ`,
`x ↦ cos (ω * x) * (2 * sin α / (cosh (2 * x) + cos α))` is integrable on `ℝ`. -/
theorem integrable_cos_mul_sin_div_cosh_add_cos {α : ℝ} (hα : α ∈ Ioo (-π) π) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ cos (ω * x) * (2 * sin α / (cosh (2 * x) + cos α))) := by
  have hcont : Continuous (fun x : ℝ ↦ cos (ω * x) * (2 * sin α / (cosh (2 * x) + cos α))) :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.div
        ((continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const)
        fun x ↦ (cosh_two_mul_add_cos_pos hα x).ne')
  refine (integrable_sin_div_cosh_add_cos hα).norm.mono' hcont.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_eq_abs, norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

private lemma cosh_two_mul_add_cos_eq_zero_iff {α : ℝ} (u : ℂ) :
    Complex.cosh (2 * u) + (cos α : ℂ) = 0 ↔
      u.re = 0 ∧ ∃ k : ℤ, 2 * u.im = 2 * k * π - (π - α) ∨
        2 * u.im = (π - α) - 2 * k * π := by
  have h0 : Complex.cosh (2 * u) + (cos α : ℂ) = 0 ↔
      Complex.cos (2 * u * I) = Complex.cos ((π - α : ℝ) : ℂ) := by
    rw [Complex.cos_mul_I, ← Complex.ofReal_cos, cos_pi_sub, Complex.ofReal_neg,
      add_eq_zero_iff_eq_neg]
  rw [h0, Complex.cos_eq_cos_iff]
  constructor
  · rintro ⟨k, hk | hk⟩
    · rw [Complex.ext_iff] at hk
      simp only [ofReal_re, add_re, mul_re, re_ofNat, intCast_re, im_ofNat, intCast_im,
        mul_zero, sub_zero, ofReal_im, zero_mul, I_re, add_im, mul_im, I_im, mul_one,
        zero_add] at hk
      refine ⟨by linarith [hk.2], k, Or.inl (by linarith [hk.1])⟩
    · rw [Complex.ext_iff] at hk
      simp only [ofReal_re, sub_re, mul_re, re_ofNat, intCast_re, im_ofNat, intCast_im,
        mul_zero, sub_zero, ofReal_im, zero_mul, I_re, sub_im, mul_im, I_im, mul_one,
        zero_sub] at hk
      refine ⟨by linarith [hk.2], k, Or.inr (by linarith [hk.1])⟩
  · rintro ⟨hre0, k, hk | hk⟩
    · exact ⟨k, Or.inl (by apply Complex.ext <;> simp [hre0]; linarith)⟩
    · exact ⟨k, Or.inr (by apply Complex.ext <;> simp [hre0]; linarith)⟩

private lemma cosh_two_mul_add_cos_ne_zero_strip₁ {α : ℝ} (hα : α ∈ Ioo 0 π) {u : ℂ}
    (hu : u.im ∈ Ioo (-((π - α) / 2)) ((π + α) / 2))
    (hup : u ≠ (((π - α) / 2 : ℝ) : ℂ) * I) :
    Complex.cosh (2 * u) + (cos α : ℂ) ≠ 0 := by
  intro h0
  obtain ⟨hre0, k, hk | hk⟩ := (cosh_two_mul_add_cos_eq_zero_iff (α := α) u).mp h0
  · have hk1 : (0 : ℝ) < k * π := by linarith [hu.1]
    have hk2 : (k : ℝ) * π < π := by linarith [hu.2]
    have hz1 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [pi_pos] : (0 : ℝ) < k)
    have hz2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [pi_pos] : (k : ℝ) < 1)
    omega
  · have hk1 : -π < (k : ℝ) * π := by linarith [hu.2, hα.2]
    have hk2 : (k : ℝ) * π < π := by linarith [hu.1, hα.1]
    have hz1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [pi_pos] : (-1 : ℝ) < k)
    have hz2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [pi_pos] : (k : ℝ) < 1)
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, mul_zero, zero_mul, sub_zero] at hk
    apply hup
    apply Complex.ext <;> simp [hre0]
    linarith

private lemma cosh_two_mul_add_cos_ne_zero_strip₂ {α : ℝ} (hα : α ∈ Ioo 0 π) {u : ℂ}
    (hu : u.im ∈ Ioo ((π - α) / 2) ((3 * π - α) / 2))
    (hup : u ≠ (((π + α) / 2 : ℝ) : ℂ) * I) :
    Complex.cosh (2 * u) + (cos α : ℂ) ≠ 0 := by
  intro h0
  obtain ⟨hre0, k, hk | hk⟩ := (cosh_two_mul_add_cos_eq_zero_iff (α := α) u).mp h0
  · have hk1 : (0 : ℝ) < (k : ℝ) * π := by linarith [hu.1, hα.2]
    have hk2 : (k : ℝ) * π < 2 * π := by linarith [hu.2, hα.1]
    have hz1 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [pi_pos] : (0 : ℝ) < k)
    have hz2 : k < (2 : ℤ) := by exact_mod_cast (by nlinarith [pi_pos] : (k : ℝ) < 2)
    have hk1' : k = 1 := by omega
    rw [hk1', Int.cast_one, mul_one] at hk
    apply hup
    apply Complex.ext <;> simp [hre0]
    linarith
  · have hk1 : -(π : ℝ) < (k : ℝ) * π := by linarith [hu.2]
    have hk2 : (k : ℝ) * π < 0 := by linarith [hu.1]
    have hz1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [pi_pos] : (-1 : ℝ) < k)
    have hz2 : k < (0 : ℤ) := by exact_mod_cast (by nlinarith [pi_pos] : (k : ℝ) < 0)
    omega

private lemma rect_sum_exp_div_cosh_add_cos {α ω R : ℝ} (hα : α ∈ Ioo 0 π) (hR : 1 ≤ R) :
    ((1 : ℂ) - Complex.exp (-(π * ω : ℝ))) *
        (∫ x : ℝ in (-R)..R, Complex.exp (I * (ω : ℂ) * (x : ℂ)) /
          (Complex.cosh (2 * (x : ℂ)) + (cos α : ℂ))) +
      I * (∫ y : ℝ in (0 : ℝ)..(π / 2),
        Complex.exp (I * (ω : ℂ) * ((R : ℂ) + (y : ℂ) * I)) /
          (Complex.cosh (2 * ((R : ℂ) + (y : ℂ) * I)) + (cos α : ℂ))) -
      I * (∫ y : ℝ in (0 : ℝ)..(π / 2),
        Complex.exp (I * (ω : ℂ) * ((-R : ℂ) + (y : ℂ) * I)) /
          (Complex.cosh (2 * ((-R : ℂ) + (y : ℂ) * I)) + (cos α : ℂ))) +
      (I * (∫ y : ℝ in (π / 2)..π,
        Complex.exp (I * (ω : ℂ) * ((R : ℂ) + (y : ℂ) * I)) /
          (Complex.cosh (2 * ((R : ℂ) + (y : ℂ) * I)) + (cos α : ℂ))) -
      I * (∫ y : ℝ in (π / 2)..π,
        Complex.exp (I * (ω : ℂ) * ((-R : ℂ) + (y : ℂ) * I)) /
          (Complex.cosh (2 * ((-R : ℂ) + (y : ℂ) * I)) + (cos α : ℂ)))) =
      ((π / sin α * (exp (-((π - α) / 2 * ω)) - exp (-((π + α) / 2 * ω))) : ℝ) : ℂ) := by
  set num : ℂ → ℂ := fun u ↦ Complex.exp (I * (ω : ℂ) * u)
  set den : ℂ → ℂ := fun u ↦ Complex.cosh (2 * u) + (cos α : ℂ)
  set f : ℂ → ℂ := fun u ↦ num u / den u
  set p₁ : ℂ := (((π - α) / 2 : ℝ) : ℂ) * I
  set p₂ : ℂ := (((π + α) / 2 : ℝ) : ℂ) * I
  set U₁ : Set ℂ := {u : ℂ | u.im ∈ Ioo (-((π - α) / 2)) ((π + α) / 2)}
  set U₂ : Set ℂ := {u : ℂ | u.im ∈ Ioo ((π - α) / 2) ((3 * π - α) / 2)}
  have hU₁ : IsOpen U₁ := isOpen_Ioo.preimage Complex.continuous_im
  have hU₂ : IsOpen U₂ := isOpen_Ioo.preimage Complex.continuous_im
  have hsin_pos : 0 < sin α := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hden_p₁ : den p₁ = 0 :=
    (cosh_two_mul_add_cos_eq_zero_iff (α := α) p₁).mpr
      ⟨by simp [p₁], 0, Or.inr (by simp [p₁]; ring)⟩
  have hden_p₂ : den p₂ = 0 :=
    (cosh_two_mul_add_cos_eq_zero_iff (α := α) p₂).mpr
      ⟨by simp [p₂], 1, Or.inl (by simp [p₂]; ring)⟩
  have hderiv_at : ∀ p : ℂ, HasDerivAt den (2 * Complex.sinh (2 * p)) p := fun p ↦ by
    have h1 := ((Complex.hasDerivAt_cosh (2 * p)).comp p
      ((hasDerivAt_id p).const_mul (2 : ℂ))).add_const (cos α : ℂ)
    simpa [den, mul_comm] using h1
  have hderiv_p₁ : deriv den p₁ = 2 * I * (sin α : ℂ) := by
    rw [(hderiv_at p₁).deriv]
    have hp' : 2 * p₁ = ((π - α : ℝ) : ℂ) * I := by simp [p₁]; ring
    rw [hp', Complex.sinh_mul_I, ← Complex.ofReal_sin, sin_pi_sub]
    ring
  have hderiv_p₂ : deriv den p₂ = -2 * I * (sin α : ℂ) := by
    rw [(hderiv_at p₂).deriv]
    have hp' : 2 * p₂ = ((π + α : ℝ) : ℂ) * I := by simp [p₂]; ring
    rw [hp', Complex.sinh_mul_I, ← Complex.ofReal_sin, add_comm π α, sin_add_pi,
      Complex.ofReal_neg]
    ring
  have hderiv_ne₁ : deriv den p₁ ≠ 0 := by
    rw [hderiv_p₁]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
  have hderiv_ne₂ : deriv den p₂ ≠ 0 := by
    rw [hderiv_p₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
  have hnum_diff : ∀ U : Set ℂ, DifferentiableOn ℂ num U := fun U u _ ↦
    ((differentiableAt_const (I * (ω : ℂ))).mul differentiableAt_id).cexp.differentiableWithinAt
  have hden_diff : ∀ U : Set ℂ, DifferentiableOn ℂ den U := fun U u _ ↦
    ((Complex.differentiableAt_cosh.comp u
      ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id)).add_const
      _).differentiableWithinAt
  set z₁ : ℂ := (-R : ℂ) + (0 : ℂ) * I
  set w₁ : ℂ := (R : ℂ) + ((π / 2 : ℝ) : ℂ) * I
  set z₂ : ℂ := (-R : ℂ) + ((π / 2 : ℝ) : ℂ) * I
  set w₂ : ℂ := (R : ℂ) + (π : ℂ) * I
  have hRect₁ : Rectangle z₁ w₁ ⊆ U₁ := fun u hu ↦ by
    have him : u.im ∈ Icc (0 : ℝ) (π / 2) := by
      simpa [z₁, w₁, uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] using hu.2
    exact ⟨by linarith [him.1, hα.2], by linarith [him.2, hα.1]⟩
  have hRect₂ : Rectangle z₂ w₂ ⊆ U₂ := fun u hu ↦ by
    have him : u.im ∈ Icc (π / 2) π := by
      simpa [z₂, w₂, uIcc_of_le (by linarith [pi_pos] : π / 2 ≤ π)] using hu.2
    exact ⟨by linarith [him.1, hα.1], by linarith [him.2, hα.2]⟩
  have hp₁_in : p₁ ∈ Ioo z₁.re w₁.re ×ℂ Ioo z₁.im w₁.im := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z₁, w₁, p₁] <;> linarith [hα.1, hα.2]
  have hp₂_in : p₂ ∈ Ioo z₂.re w₂.re ×ℂ Ioo z₂.im w₂.im := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z₂, w₂, p₂] <;> linarith [hα.1, hα.2]
  have hres₁ := rectBoundary_integral_div_eq_of_simple_pole hU₁ hRect₁ hp₁_in
    (hnum_diff U₁) (hden_diff U₁) hden_p₁
    (fun _ hu hup ↦ cosh_two_mul_add_cos_ne_zero_strip₁ hα hu hup) hderiv_ne₁
  have hres₂ := rectBoundary_integral_div_eq_of_simple_pole hU₂ hRect₂ hp₂_in
    (hnum_diff U₂) (hden_diff U₂) hden_p₂
    (fun _ hu hup ↦ cosh_two_mul_add_cos_ne_zero_strip₂ hα hu hup) hderiv_ne₂
  rw [show z₁.re = -R by simp [z₁], show z₁.im = 0 by simp [z₁],
    show w₁.re = R by simp [w₁], show w₁.im = π / 2 by simp [w₁]] at hres₁
  rw [show z₂.re = -R by simp [z₂], show z₂.im = π / 2 by simp [z₂],
    show w₂.re = R by simp [w₂], show w₂.im = π by simp [w₂]] at hres₂
  simp only [Complex.ofReal_zero] at hres₁
  have hbot : (∫ x : ℝ in (-R)..R, num ((x : ℂ) + (0 : ℂ) * I) / den ((x : ℂ) + (0 : ℂ) * I)) =
      ∫ x : ℝ in (-R)..R, f (x : ℂ) := by congr 1; ext x; simp [f]
  have htop : (∫ x : ℝ in (-R)..R, num ((x : ℂ) + (π : ℂ) * I) / den ((x : ℂ) + (π : ℂ) * I)) =
      Complex.exp (-(π * ω : ℝ)) * (∫ x : ℝ in (-R)..R, f (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x
    simp only [f, num, den]
    have h1 : Complex.exp (I * (ω : ℂ) * ((x : ℂ) + (π : ℂ) * I)) =
        Complex.exp (-(π * ω : ℝ)) * Complex.exp (I * (ω : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
    have h2 : Complex.cosh (2 * ((x : ℂ) + (π : ℂ) * I)) = Complex.cosh (2 * (x : ℂ)) := by
      have heq : 2 * ((x : ℂ) + (π : ℂ) * I) = 2 * (x : ℂ) + (2 * π : ℂ) * I := by ring
      rw [heq, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
        show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_two_pi, sin_two_pi]
      simp
    rw [h1, h2]; ring
  rw [hbot] at hres₁
  rw [htop] at hres₂
  dsimp only [f] at hres₁ hres₂
  simp only [Complex.ofReal_neg] at hres₁ hres₂
  have hsum := congrArg₂ (· + ·) hres₁ hres₂
  have hlhs :
      ((1 : ℂ) - Complex.exp (-(π * ω : ℝ))) * (∫ x : ℝ in (-R)..R, f (x : ℂ)) +
        I * (∫ y : ℝ in (0 : ℝ)..(π / 2), f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..(π / 2), f ((-R : ℂ) + (y : ℂ) * I)) +
        (I * (∫ y : ℝ in (π / 2)..π, f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (π / 2)..π, f ((-R : ℂ) + (y : ℂ) * I))) =
      (((∫ x : ℝ in (-R)..R, num (x : ℂ) / den (x : ℂ)) -
        (∫ x : ℝ in (-R)..R, num ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * I) /
          den ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * I))) +
        I * (∫ y : ℝ in (0 : ℝ)..(π / 2),
          num ((R : ℂ) + (y : ℂ) * I) / den ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..(π / 2),
          num ((-R : ℂ) + (y : ℂ) * I) / den ((-R : ℂ) + (y : ℂ) * I))) +
      (((∫ x : ℝ in (-R)..R, num ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * I) /
          den ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * I)) -
        Complex.exp (-(π * ω : ℝ)) * (∫ x : ℝ in (-R)..R, num (x : ℂ) / den (x : ℂ))) +
        I * (∫ y : ℝ in (π / 2)..π,
          num ((R : ℂ) + (y : ℂ) * I) / den ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (π / 2)..π,
          num ((-R : ℂ) + (y : ℂ) * I) / den ((-R : ℂ) + (y : ℂ) * I))) := by
    dsimp only [f]
    ring
  have hp₁_val : num p₁ = ((exp (-((π - α) / 2 * ω)) : ℝ) : ℂ) := by
    simp only [num, p₁]; rw [Complex.ofReal_exp]
    congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hp₂_val : num p₂ = ((exp (-((π + α) / 2 * ω)) : ℝ) : ℂ) := by
    simp only [num, p₂]; rw [Complex.ofReal_exp]
    congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hrhs_real :
      2 * (π : ℂ) * I * (num p₁ / deriv den p₁) + 2 * (π : ℂ) * I * (num p₂ / deriv den p₂) =
        ((π / sin α * (exp (-((π - α) / 2 * ω)) - exp (-((π + α) / 2 * ω))) : ℝ) : ℂ) := by
    rw [hp₁_val, hp₂_val, hderiv_p₁, hderiv_p₂]
    push_cast
    have hsin_c : (sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    field_simp [I_ne_zero, hsin_c]
    ring
  exact hlhs.trans (hsum.trans hrhs_real)

private lemma integral_exp_mul_I_div_cosh_add_cos_pos {α : ℝ} (hα : α ∈ Ioo 0 π)
    {ω : ℝ} (hω : ω ≠ 0) :
    ∫ x : ℝ, Complex.exp (I * (ω : ℂ) * (x : ℂ)) /
        (Complex.cosh (2 * (x : ℂ)) + (cos α : ℂ)) =
      ((π / sin α * sinh (α * ω / 2) / sinh (π * ω / 2) : ℝ) : ℂ) := by
  set f : ℂ → ℂ := fun u ↦ Complex.exp (I * (ω : ℂ) * u) / (Complex.cosh (2 * u) + (cos α : ℂ))
  have hsin_pos : 0 < sin α := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hf_int : Integrable (fun x : ℝ ↦ f (x : ℂ)) := by
    have hα' : α ∈ Ioo (-π) π := ⟨by linarith [pi_pos, hα.1], hα.2⟩
    have hcont : Continuous (fun x : ℝ ↦ f (x : ℂ)) := by
      refine (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div
        ((Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal)).add
          continuous_const) fun x ↦ ?_
      rw [show (2 * (x : ℂ)) = ((2 * x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cosh,
        ← Complex.ofReal_add, Complex.ofReal_ne_zero]
      exact (cosh_two_mul_add_cos_pos hα' x).ne'
    refine integrable_of_bound_inv_cosh_mul (C := 2 / (1 + cos α)) two_pos hcont fun x ↦ ?_
    have hden_pos : 0 < cosh (2 * x) + cos α := cosh_two_mul_add_cos_pos hα' x
    dsimp only [f]
    rw [norm_div, Complex.norm_exp, show (I * (ω : ℂ) * (x : ℂ)).re = 0 by simp, exp_zero,
      show (2 * (x : ℂ)) = ((2 * x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cosh,
      ← Complex.ofReal_add, Complex.norm_real, norm_of_nonneg hden_pos.le, one_div]
    exact cosh_two_mul_add_cos_inv_le hα' x
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      ((1 : ℂ) - Complex.exp (-(π * ω : ℝ))) * (∫ x : ℝ in (-R)..R, f (x : ℂ)) +
        I * (∫ y : ℝ in (0 : ℝ)..(π / 2), f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..(π / 2), f ((-R : ℂ) + (y : ℂ) * I)) +
        (I * (∫ y : ℝ in (π / 2)..π, f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (π / 2)..π, f ((-R : ℂ) + (y : ℂ) * I))))
      atTop (𝓝 (((1 : ℂ) - Complex.exp (-(π * ω : ℝ))) * (∫ x : ℝ, f (x : ℂ)))) := by
    have hmain := intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
    have hr1 := vertical_rect_div_cosh_tendsto_zero two_pos (cos α : ℂ) ω
      (by positivity : (0 : ℝ) ≤ π / 2) (σ := 1) (by norm_num)
    have hr2 := vertical_rect_div_cosh_tendsto_zero two_pos (cos α : ℂ) ω
      (by positivity : (0 : ℝ) ≤ π / 2) (σ := -1) (by norm_num)
    have hr3 := vertical_rect_div_cosh_tendsto_zero two_pos (cos α : ℂ) ω
      (by linarith [pi_pos] : π / 2 ≤ π) (σ := 1) (by norm_num)
    have hr4 := vertical_rect_div_cosh_tendsto_zero two_pos (cos α : ℂ) ω
      (by linarith [pi_pos] : π / 2 ≤ π) (σ := -1) (by norm_num)
    simpa [f] using
      (((hmain.const_mul _).add (hr1.const_mul I)).sub (hr2.const_mul I)).add
        ((hr3.const_mul I).sub (hr4.const_mul I))
  have hlim_const : Tendsto (fun R : ℝ ↦
      ((1 : ℂ) - Complex.exp (-(π * ω : ℝ))) * (∫ x : ℝ in (-R)..R, f (x : ℂ)) +
        I * (∫ y : ℝ in (0 : ℝ)..(π / 2), f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..(π / 2), f ((-R : ℂ) + (y : ℂ) * I)) +
        (I * (∫ y : ℝ in (π / 2)..π, f ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (π / 2)..π, f ((-R : ℂ) + (y : ℂ) * I))))
      atTop (𝓝 ((π / sin α * (exp (-((π - α) / 2 * ω)) - exp (-((π + α) / 2 * ω))) : ℝ) : ℂ)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦
      (rect_sum_exp_div_cosh_add_cos hα hR).symm)
  have heq := tendsto_nhds_unique hlim_rhs hlim_const
  have h1e_ne : (1 : ℂ) - Complex.exp (-(π * ω : ℝ)) ≠ 0 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.ofReal_ne_zero, sub_ne_zero]
    intro h1
    have harg : ω = 0 := by simpa using h1.symm
    exact hω harg
  apply mul_left_cancel₀ h1e_ne
  rw [heq, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul]
  congr 1
  have hsh_pi : sinh (π * ω / 2) ≠ 0 :=
    sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero pi_pos.ne' hω) two_ne_zero)
  have hfactor : 1 - exp (-(π * ω)) = 2 * exp (-(π * ω / 2)) * sinh (π * ω / 2) := by
    rw [sinh_eq]
    have h1 : exp (-(π * ω / 2)) * exp (π * ω / 2) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have h2 : exp (-(π * ω / 2)) * exp (-(π * ω / 2)) = exp (-(π * ω)) := by
      rw [← exp_add]; congr 1; ring
    nlinarith
  have hdiff : exp (-((π - α) / 2 * ω)) - exp (-((π + α) / 2 * ω)) =
      2 * exp (-(π * ω / 2)) * sinh (α * ω / 2) := by
    rw [sinh_eq]
    have h1 : exp (-(π * ω / 2)) * exp (α * ω / 2) = exp (-((π - α) / 2 * ω)) := by
      rw [← exp_add]; congr 1; ring
    have h2 : exp (-(π * ω / 2)) * exp (-(α * ω / 2)) = exp (-((π + α) / 2 * ω)) := by
      rw [← exp_add]; congr 1; ring
    nlinarith
  rw [hfactor, hdiff]
  field_simp [hsin_pos.ne', hsh_pi]

/-- Complex Fourier integral of `x ↦ 2 * sin α / (cosh (2 * x) + cos α)` for `α ∈ (-π, π)`
and `ω ≠ 0`. -/
theorem integral_exp_mul_I_mul_sin_div_cosh_add_cos {α : ℝ} (hα : α ∈ Ioo (-π) π)
    {ω : ℝ} (hω : ω ≠ 0) :
    ∫ x : ℝ, Complex.exp (I * (ω : ℂ) * (x : ℂ)) *
        ((2 * sin α / (cosh (2 * x) + cos α) : ℝ) : ℂ) =
      ((2 * π * sinh (α * ω / 2) / sinh (π * ω / 2) : ℝ) : ℂ) := by
  have hpos_case : ∀ {β : ℝ}, β ∈ Ioo 0 π →
      ∫ x : ℝ, Complex.exp (I * (ω : ℂ) * (x : ℂ)) *
          ((2 * sin β / (cosh (2 * x) + cos β) : ℝ) : ℂ) =
        ((2 * π * sinh (β * ω / 2) / sinh (π * ω / 2) : ℝ) : ℂ) := by
    intro β hβ
    have h0 := integral_exp_mul_I_div_cosh_add_cos_pos hβ hω
    have hmul := congrArg (fun z : ℂ ↦ ((2 * sin β : ℝ) : ℂ) * z) h0
    rw [← integral_const_mul] at hmul
    have hrew : (fun x : ℝ ↦ ((2 * sin β : ℝ) : ℂ) *
        (Complex.exp (I * (ω : ℂ) * (x : ℂ)) / (Complex.cosh (2 * (x : ℂ)) + (cos β : ℂ)))) =
        fun x : ℝ ↦ Complex.exp (I * (ω : ℂ) * (x : ℂ)) *
          ((2 * sin β / (cosh (2 * x) + cos β) : ℝ) : ℂ) := by
      ext x
      rw [show (2 * (x : ℂ)) = ((2 * x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cosh,
        ← Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [hrew] at hmul
    rw [hmul, ← Complex.ofReal_mul]
    congr 1
    have hsin_ne : sin β ≠ 0 := (sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).ne'
    field_simp [hsin_ne]
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · have hβ : -α ∈ Ioo 0 π := ⟨neg_pos.mpr hneg, by linarith [hα.1]⟩
    have h := hpos_case hβ
    have hneg_eq : (fun x : ℝ ↦ Complex.exp (I * (ω : ℂ) * (x : ℂ)) *
        ((2 * sin α / (cosh (2 * x) + cos α) : ℝ) : ℂ)) =
        fun x : ℝ ↦ -(Complex.exp (I * (ω : ℂ) * (x : ℂ)) *
          ((2 * sin (-α) / (cosh (2 * x) + cos (-α)) : ℝ) : ℂ)) := by
      ext x; simp [sin_neg, cos_neg, neg_div]
    rw [hneg_eq, integral_neg, h, ← Complex.ofReal_neg]
    congr 1
    rw [show -α * ω / 2 = -(α * ω / 2) by ring, sinh_neg]
    ring
  · simp
  · exact hpos_case ⟨hpos, hα.2⟩

private lemma integrable_exp_mul_I_mul_sin_div_cosh_add_cos {α : ℝ} (hα : α ∈ Ioo (-π) π)
    (ω : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (I * (ω : ℂ) * (x : ℂ)) *
      ((2 * sin α / (cosh (2 * x) + cos α) : ℝ) : ℂ)) := by
  refine (integrable_sin_div_cosh_add_cos hα).norm.mono' ?_ (.of_forall fun x ↦ ?_)
  · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (continuous_const.div
        ((continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const)
        fun x ↦ (cosh_two_mul_add_cos_pos hα x).ne'))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp, show (I * (ω : ℂ) * (x : ℂ)).re = 0 by simp, exp_zero,
      one_mul, Complex.norm_real, norm_eq_abs]

/-- Fourier cosine integral of `x ↦ 2 * sin α / (cosh (2 * x) + cos α)` for `α ∈ (-π, π)`
and `ω ≠ 0`. -/
theorem integral_cos_mul_sin_div_cosh_add_cos {α : ℝ} (hα : α ∈ Ioo (-π) π)
    {ω : ℝ} (hω : ω ≠ 0) :
    ∫ x : ℝ, cos (ω * x) * (2 * sin α / (cosh (2 * x) + cos α)) =
      2 * π * sinh (α * ω / 2) / sinh (π * ω / 2) := by
  have hint := integrable_exp_mul_I_mul_sin_div_cosh_add_cos hα ω
  have hre := (integral_re hint).trans
    (congrArg RCLike.re (integral_exp_mul_I_mul_sin_div_cosh_add_cos hα hω))
  have hrew : (fun x : ℝ ↦ RCLike.re (Complex.exp (I * (ω : ℂ) * (x : ℂ)) *
      ((2 * sin α / (cosh (2 * x) + cos α) : ℝ) : ℂ))) =
      fun x : ℝ ↦ cos (ω * x) * (2 * sin α / (cosh (2 * x) + cos α)) := by
    ext x
    rw [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, mul_assoc, ← Complex.ofReal_mul ω x, cexp_I_mul_ofReal_re]
  rwa [hrew] at hre

/-- Odd Fourier sine integral of `x ↦ 2 * sin α / (cosh (2 * x) + cos α)` vanishes. -/
theorem integral_sin_mul_sin_div_cosh_add_cos {α : ℝ} (hα : α ∈ Ioo (-π) π) (ω : ℝ) :
    ∫ x : ℝ, sin (ω * x) * (2 * sin α / (cosh (2 * x) + cos α)) = 0 := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · have hint := integrable_exp_mul_I_mul_sin_div_cosh_add_cos hα ω
    have him := (integral_im hint).trans
      (congrArg RCLike.im (integral_exp_mul_I_mul_sin_div_cosh_add_cos hα hω))
    have hrew : (fun x : ℝ ↦ RCLike.im (Complex.exp (I * (ω : ℂ) * (x : ℂ)) *
        ((2 * sin α / (cosh (2 * x) + cos α) : ℝ) : ℂ))) =
        fun x : ℝ ↦ sin (ω * x) * (2 * sin α / (cosh (2 * x) + cos α)) := by
      ext x
      rw [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, mul_assoc, ← Complex.ofReal_mul ω x, cexp_I_mul_ofReal_im]
    rwa [hrew] at him

/-- Unitary angular-frequency Bochner–Fourier transform of
`x ↦ 2 * sin α / (cosh (2 * x) + cos α)` at nonzero frequency `ξ ≠ 0`. -/
theorem bochnerFourier_sin_div_cosh_add_cos {α : ℝ} (hα : α ∈ Ioo (-π) π)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    bochnerFourier (fun x : ℝ ↦ ((2 * sin α / (cosh (2 * x) + cos α) : ℝ) : ℂ)) ξ =
      ((√(2 * π) * sinh (α * ξ / 2) / sinh (π * ξ / 2) : ℝ) : ℂ) := by
  rw [bochnerFourier_def, Module.finrank_self]
  have hscalar : ∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * I) •
      ((2 * sin α / (cosh (2 * x) + cos α) : ℝ) : ℂ) =
      ∫ x : ℝ, Complex.exp (I * ((-ξ : ℝ) : ℂ) * (x : ℂ)) *
        ((2 * sin α / (cosh (2 * x) + cos α) : ℝ) : ℂ) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hinner : ⟪x, ξ⟫_ℝ = x * ξ := by simp [mul_comm]
    rw [hinner, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [hscalar, integral_exp_mul_I_mul_sin_div_cosh_add_cos hα (neg_ne_zero.mpr hξ),
    real_smul, ← Complex.ofReal_mul]
  congr 1
  rw [show α * (-ξ) / 2 = -(α * ξ / 2) by ring, show π * (-ξ) / 2 = -(π * ξ / 2) by ring,
    sinh_neg, sinh_neg, mul_neg, neg_div_neg_eq]
  calc
    (2 * π) ^ (-((1 : ℕ) : ℝ) / 2) * (2 * π * sinh (α * ξ / 2) / sinh (π * ξ / 2))
        = ((2 * π) ^ (-((1 : ℕ) : ℝ) / 2) * (2 * π)) * sinh (α * ξ / 2) / sinh (π * ξ / 2) := by
      ring
    _ = √(2 * π) * sinh (α * ξ / 2) / sinh (π * ξ / 2) := by
      rw [two_pi_rpow_neg_half_mul_two_pi]

/-- Unitary angular-frequency Bochner–Fourier transform of
`x ↦ 2 * sin α / (cosh (2 * x) + cos α)` at zero frequency. -/
theorem bochnerFourier_sin_div_cosh_add_cos_zero {α : ℝ} (hα : α ∈ Ioo (-π) π) :
    bochnerFourier (fun x : ℝ ↦ ((2 * sin α / (cosh (2 * x) + cos α) : ℝ) : ℂ)) 0 =
      ((2 * α / √(2 * π) : ℝ) : ℂ) := by
  rw [bochnerFourier_def, Module.finrank_self]
  have hscalar : ∫ x : ℝ, Complex.exp (-(⟪x, (0 : ℝ)⟫_ℝ : ℂ) * I) •
      ((2 * sin α / (cosh (2 * x) + cos α) : ℝ) : ℂ) =
      ((∫ x : ℝ, 2 * sin α / (cosh (2 * x) + cos α) : ℝ) : ℂ) := by
    simp only [inner_zero_right, ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_smul]
    exact integral_ofReal
  rw [hscalar, integral_sin_div_cosh_add_cos hα, real_smul, ← Complex.ofReal_mul]
  congr 1
  rw [Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    rpow_neg (by positivity), ← sqrt_eq_rpow, inv_mul_eq_div]

/-! ### Shifted hyperbolic kernel `2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))` -/

/-- For `y ∈ (0, π)`, `x ↦ 2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))` is integrable on `ℝ`. -/
theorem integrable_sin_div_cosh_sub_cos {y : ℝ} (hy : y ∈ Ioo 0 π) :
    Integrable (fun x : ℝ ↦ 2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))) := by
  have hα : π - 2 * y ∈ Ioo (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa only [← sin_pi_sub_two_mul_div] using integrable_sin_div_cosh_add_cos hα

/-- For `y ∈ (0, π)`, `x ↦ 2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))` belongs to `L²(ℝ)`. -/
theorem memLp_two_sin_div_cosh_sub_cos {y : ℝ} (hy : y ∈ Ioo 0 π) :
    MemLp (fun x : ℝ ↦ 2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))) 2 volume := by
  have hα : π - 2 * y ∈ Ioo (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa only [← sin_pi_sub_two_mul_div] using memLp_two_sin_div_cosh_add_cos hα

/-- Definite integral `∫ x, 2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y)) = 2 * (π - 2 * y)`
for `y ∈ (0, π)`. -/
theorem integral_sin_div_cosh_sub_cos {y : ℝ} (hy : y ∈ Ioo 0 π) :
    ∫ x : ℝ, 2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y)) = 2 * (π - 2 * y) := by
  have hα : π - 2 * y ∈ Ioo (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa only [← sin_pi_sub_two_mul_div] using integral_sin_div_cosh_add_cos hα

/-- For `y ∈ (0, π)` and `ω : ℝ`,
`x ↦ cos (ω * x) * (2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y)))` is integrable on `ℝ`. -/
theorem integrable_cos_mul_sin_div_cosh_sub_cos {y : ℝ} (hy : y ∈ Ioo 0 π) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ cos (ω * x) * (2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y)))) := by
  have hα : π - 2 * y ∈ Ioo (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa only [← sin_pi_sub_two_mul_div] using integrable_cos_mul_sin_div_cosh_add_cos hα ω

/-- Fourier cosine integral of `x ↦ 2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))` for
`y ∈ (0, π)` and `ω ≠ 0`. -/
theorem integral_cos_mul_sin_div_cosh_sub_cos {y : ℝ} (hy : y ∈ Ioo 0 π)
    {ω : ℝ} (hω : ω ≠ 0) :
    ∫ x : ℝ, cos (ω * x) * (2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))) =
      2 * π * sinh ((π / 2 - y) * ω) / sinh (π * ω / 2) := by
  have hα : π - 2 * y ∈ Ioo (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := integral_cos_mul_sin_div_cosh_add_cos hα hω
  simp only [sin_pi_sub_two_mul_div] at h
  rwa [show (π - 2 * y) * ω / 2 = (π / 2 - y) * ω by ring] at h

/-- Odd Fourier sine integral of `x ↦ 2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))` vanishes. -/
theorem integral_sin_mul_sin_div_cosh_sub_cos {y : ℝ} (hy : y ∈ Ioo 0 π) (ω : ℝ) :
    ∫ x : ℝ, sin (ω * x) * (2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))) = 0 := by
  have hα : π - 2 * y ∈ Ioo (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa only [← sin_pi_sub_two_mul_div] using integral_sin_mul_sin_div_cosh_add_cos hα ω

/-- Unitary angular-frequency Bochner–Fourier transform of
`x ↦ 2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))` at nonzero frequency `ξ ≠ 0`. -/
theorem bochnerFourier_sin_div_cosh_sub_cos {y : ℝ} (hy : y ∈ Ioo 0 π)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    bochnerFourier (fun x : ℝ ↦ ((2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y)) : ℝ) : ℂ)) ξ =
      ((√(2 * π) * sinh ((π / 2 - y) * ξ) / sinh (π * ξ / 2) : ℝ) : ℂ) := by
  have hα : π - 2 * y ∈ Ioo (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := bochnerFourier_sin_div_cosh_add_cos hα hξ
  simp only [sin_pi_sub_two_mul_div] at h
  rwa [show (π - 2 * y) * ξ / 2 = (π / 2 - y) * ξ by ring] at h

/-- Unitary angular-frequency Bochner–Fourier transform of
`x ↦ 2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y))` at zero frequency. -/
theorem bochnerFourier_sin_div_cosh_sub_cos_zero {y : ℝ} (hy : y ∈ Ioo 0 π) :
    bochnerFourier (fun x : ℝ ↦ ((2 * sin (2 * y) / (cosh (2 * x) - cos (2 * y)) : ℝ) : ℂ)) 0 =
      ((2 * (π - 2 * y) / √(2 * π) : ℝ) : ℂ) := by
  have hα : π - 2 * y ∈ Ioo (-π) π := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa only [← sin_pi_sub_two_mul_div] using bochnerFourier_sin_div_cosh_add_cos_zero hα

end Real
