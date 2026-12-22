/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.RealLineHelmholtz.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exponential and Hyperbolic Virial Weights on `ℝ` and Asymptotic Scales

This file provides canonical one-dimensional spatial virial weights paired with the Helmholtz
resolvent `helmholtzConv1D` (`G = (1/2) exp (-|·|)`), together with expanding time scales and
`Filter.liminf` vanishing criteria:

1. The `C¹` exponential-abs signed weight `expAbsSigned x = sign(x) * (1 - exp (-|x|))` and its
   integrable exponential density `expAbsWeight x = exp (-|x|)` (`= 2 G(x)`), including the
   exact Helmholtz resolvent formula
   `G [expAbsWeight (· / λ)](x) = (λ² / (λ² - 1)) exp (-|x| / λ) - (λ / (λ² - 1)) exp (-|x|)`
   for `1 < λ`, product rescaling, and uniform two-sided equivalence.
2. Hyperbolic weights `tanhWeight x = tanh x`, `tanhStepWeight x = (1/2)(tanh x + 1)`, and
   `sechSqWeight x = cosh(x)⁻¹ ^ 2`, derivative bounds `|ψ'| ≤ 2 ψ`, `|ψ''| ≤ 4 ψ`, and exact
   two-sided convolution bounds
   `(L / (L + 2)) ψ((x - a)/L) ≤ G[ψ((· - a)/L)](x) ≤ (L / (L - 2)) ψ((x - a)/L)`.
3. Expanding intervals `expandingInterval c t = (-|t|ᶜ / log |t|, |t|ᶜ / log |t|)`, scale
   derivatives for `scaleLambda c t = tᶜ / log t` and `scaleMu c t = t^{1-c} log² t`,
   `log t / tᵖ` integrability (`1 < p`), `(t log t)⁻¹`, `1 / scaleLambda c t` (`c ≤ 1`), and
   `log² t / t` non-integrability, and `Filter.liminf` vanishing criteria.

## Main declarations

* `RealLineHelmholtz.expAbsSigned`, `RealLineHelmholtz.expAbsWeight`,
  `RealLineHelmholtz.expAbsWeightDeriv`
* `RealLineHelmholtz.helmholtzConv1D_expAbsWeight`,
  `RealLineHelmholtz.helmholtzConv1D_expAbsWeight_ge`,
  `RealLineHelmholtz.helmholtzConv1D_expAbsWeight_le`,
  `RealLineHelmholtz.expAbsWeight_mul_expAbsWeight`
* `RealLineHelmholtz.tanhWeight`, `RealLineHelmholtz.tanhStepWeight`,
  `RealLineHelmholtz.sechSqWeight`, `RealLineHelmholtz.sechSqWeightDeriv`,
  `RealLineHelmholtz.sechSqWeightSecondDeriv`
* `RealLineHelmholtz.sechSqWeight_le_helmholtzConv1D`,
  `RealLineHelmholtz.helmholtzConv1D_sechSqWeight_le`
* `RealLineHelmholtz.scaleLambda`, `RealLineHelmholtz.scaleMu`,
  `RealLineHelmholtz.expandingInterval`
* `RealLineHelmholtz.integrableOn_log_div_rpow_Ioi`,
  `RealLineHelmholtz.not_integrableOn_inv_mul_log_Ioi`,
  `RealLineHelmholtz.not_integrableOn_inv_scaleLambda_Ioi`,
  `RealLineHelmholtz.not_integrableOn_log_sq_div_id_Ioi`
* `RealLineHelmholtz.liminf_eq_zero_of_not_integrableOn`,
  `RealLineHelmholtz.liminf_eq_zero_of_frequently_lt`

## References

* Christian Hong, *On local energy decay for solutions to the b-family of peakon equations*,
  arXiv:2408.07043 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti Topology
open scoped NNReal

namespace RealLineHelmholtz

/-! ### Exponential-abs weight `φ(x) = sign(x) (1 - exp (-|x|))` and `Lemma \ref{exp-est}` -/

/-- The bounded `C¹` signed exponential weight `φ(x) = sign(x) * (1 - exp (-|x|))`. -/
def expAbsSigned (x : ℝ) : ℝ := (SignType.sign x : ℝ) * (1 - Real.exp (-|x|))

/-- Definitional formula for `RealLineHelmholtz.expAbsSigned`. -/
theorem expAbsSigned_def (x : ℝ) :
    expAbsSigned x = (SignType.sign x : ℝ) * (1 - Real.exp (-|x|)) := by
  unfold expAbsSigned; rfl

/-- The positive exponential density `φ'(x) = exp (-|x|) = 2 G(x)`. -/
def expAbsWeight (x : ℝ) : ℝ := Real.exp (-|x|)

/-- Definitional formula for `RealLineHelmholtz.expAbsWeight`. -/
theorem expAbsWeight_def (x : ℝ) : expAbsWeight x = Real.exp (-|x|) := by
  unfold expAbsWeight; rfl

/-- Pointwise derivative of `expAbsWeight` away from `0`: `φ''(x) = -sign(x) exp (-|x|)`. -/
def expAbsWeightDeriv (x : ℝ) : ℝ := -(SignType.sign x : ℝ) * Real.exp (-|x|)

/-- Definitional formula for `RealLineHelmholtz.expAbsWeightDeriv`. -/
theorem expAbsWeightDeriv_def (x : ℝ) :
    expAbsWeightDeriv x = -(SignType.sign x : ℝ) * Real.exp (-|x|) := by
  unfold expAbsWeightDeriv; rfl

@[simp, grind =] theorem expAbsSigned_zero : expAbsSigned 0 = 0 := by
  simp [expAbsSigned_def]

theorem expAbsSigned_neg (x : ℝ) : expAbsSigned (-x) = -expAbsSigned x := by
  simp [expAbsSigned_def, Left.sign_neg]

theorem expAbsSigned_of_nonpos {x : ℝ} (hx : x ≤ 0) : expAbsSigned x = Real.exp x - 1 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · rw [expAbsSigned_def, sign_neg hlt, SignType.coe_neg_one, abs_of_neg hlt, neg_neg]
    ring

theorem expAbsSigned_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    expAbsSigned x = 1 - Real.exp (-x) := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp
  · rw [expAbsSigned_def, sign_pos hgt, SignType.coe_one, abs_of_pos hgt, one_mul]

private lemma abs_coe_sign_le_one (x : ℝ) : |(SignType.sign x : ℝ)| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

theorem abs_expAbsSigned_le_one (x : ℝ) : |expAbsSigned x| ≤ 1 := by
  rw [expAbsSigned_def, abs_mul]
  have hs := abs_coe_sign_le_one x
  have hb : |1 - Real.exp (-|x|)| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (by simp : -|x| ≤ 0)])]
    linarith [Real.exp_pos (-|x|)]
  nlinarith [abs_nonneg (SignType.sign x : ℝ), abs_nonneg (1 - Real.exp (-|x|))]

@[simp, grind =] theorem expAbsWeight_zero : expAbsWeight 0 = 1 := by
  simp [expAbsWeight_def]

@[simp, grind =] theorem expAbsWeight_neg (x : ℝ) : expAbsWeight (-x) = expAbsWeight x := by
  simp [expAbsWeight_def]

theorem expAbsWeight_pos (x : ℝ) : 0 < expAbsWeight x :=
  Real.exp_pos _

theorem expAbsWeight_nonneg (x : ℝ) : 0 ≤ expAbsWeight x :=
  (expAbsWeight_pos x).le

theorem expAbsWeight_le_one (x : ℝ) : expAbsWeight x ≤ 1 :=
  Real.exp_le_one_iff.mpr (by simp)

theorem expAbsWeight_mul_expAbsWeight {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂)
    (x : ℝ) :
    expAbsWeight (x / lam₁) * expAbsWeight (x / lam₂) =
      expAbsWeight (x / ((lam₁ * lam₂) / (lam₁ + lam₂))) := by
  have h12 : 0 < lam₁ + lam₂ := add_pos h1 h2
  have hmu : 0 < (lam₁ * lam₂) / (lam₁ + lam₂) := div_pos (mul_pos h1 h2) h12
  rw [expAbsWeight_def, expAbsWeight_def, expAbsWeight_def, ← Real.exp_add,
    abs_div, abs_div, abs_div, abs_of_pos h1, abs_of_pos h2, abs_of_pos hmu]
  congr 1
  field_simp [h1.ne', h2.ne', h12.ne']
  ring

theorem continuous_expAbsWeight : Continuous expAbsWeight := by
  unfold expAbsWeight; fun_prop

theorem expAbsWeight_eq_two_mul_helmholtzKernel1D (x : ℝ) :
    expAbsWeight x = 2 * helmholtzKernel1D x := by
  rw [expAbsWeight_def, helmholtzKernel1D_def]; ring

theorem expAbsWeightDeriv_eq_two_mul_helmholtzDerivKernel1D (x : ℝ) :
    expAbsWeightDeriv x = 2 * helmholtzDerivKernel1D x := by
  rw [expAbsWeightDeriv_def, helmholtzDerivKernel1D_def]; ring

theorem measurable_expAbsWeightDeriv : Measurable expAbsWeightDeriv := by
  have h : expAbsWeightDeriv = fun x ↦ 2 * helmholtzDerivKernel1D x :=
    funext expAbsWeightDeriv_eq_two_mul_helmholtzDerivKernel1D
  rw [h]
  exact measurable_helmholtzDerivKernel1D.const_mul 2

theorem abs_expAbsWeightDeriv_le (x : ℝ) : |expAbsWeightDeriv x| ≤ expAbsWeight x := by
  rw [expAbsWeightDeriv_def, expAbsWeight_def, abs_mul, abs_neg,
    abs_of_nonneg (Real.exp_pos _).le]
  have hs := abs_coe_sign_le_one x
  nlinarith [Real.exp_pos (-|x|)]

theorem integrable_expAbsWeight : Integrable expAbsWeight volume := by
  have hfn : expAbsWeight = fun x : ℝ ↦ Real.exp (-(1 * |x|)) :=
    funext fun x ↦ by rw [expAbsWeight_def, one_mul]
  rw [hfn]
  exact TauCeti.integrable_exp_neg_mul_abs one_pos

theorem integral_expAbsWeight : ∫ x : ℝ, expAbsWeight x = 2 := by
  have hfn : expAbsWeight = fun x : ℝ ↦ Real.exp (-(1 * |x|)) :=
    funext fun x ↦ by rw [expAbsWeight_def, one_mul]
  rw [hfn]
  simpa using TauCeti.integral_exp_neg_mul_abs one_pos

theorem integrable_sq_mul_expAbsWeight :
    Integrable (fun x : ℝ ↦ x ^ 2 * expAbsWeight x) volume := by
  have h1 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-x)) (Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2 one_pos
  have heven : IntegrableOn (fun x : ℝ ↦ x ^ 2 * expAbsWeight x) (Ioi 0) :=
    h1.congr_fun (fun x hx ↦ by
      rw [expAbsWeight_def, abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ x ^ 2 * expAbsWeight x) (Iio 0) := by
    have hcomp := heven.comp_neg
    rw [Set.neg_Ioi, neg_zero] at hcomp
    exact hcomp.congr_fun (fun x _ ↦ by dsimp only; rw [neg_sq, expAbsWeight_neg])
      measurableSet_Iio
  rw [← integrableOn_univ]
  have hsplit : (univ : Set ℝ) = Iio 0 ∪ {0} ∪ Ioi 0 := by
    ext x; rcases lt_trichotomy x 0 with h | rfl | h <;> simp [*]
  rw [hsplit]
  exact (hneg.union (integrableOn_singleton (hx := by simp))).union heven

theorem hasDerivAt_expAbsSigned (x : ℝ) : HasDerivAt expAbsSigned (expAbsWeight x) x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hev : ∀ᶠ y in 𝓝 x, expAbsSigned y = Real.exp y - 1 := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      exact expAbsSigned_of_nonpos hy.le
    refine ((Real.hasDerivAt_exp x).sub_const 1).congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [expAbsWeight_def, abs_of_neg hlt, neg_neg]
  · have hleft : HasDerivWithinAt expAbsSigned (expAbsWeight 0) (Iic 0) 0 := by
      have hev : expAbsSigned =ᶠ[𝓝[≤] 0] fun y ↦ Real.exp y - 1 :=
        eventually_of_mem self_mem_nhdsWithin fun y hy ↦ expAbsSigned_of_nonpos hy
      exact (((Real.hasDerivAt_exp 0).sub_const 1).hasDerivWithinAt.congr_of_eventuallyEq
        hev (by simp)).congr_deriv (by simp)
    have hright : HasDerivWithinAt expAbsSigned (expAbsWeight 0) (Ici 0) 0 := by
      have hev : expAbsSigned =ᶠ[𝓝[≥] 0] fun y ↦ 1 - Real.exp (-y) :=
        eventually_of_mem self_mem_nhdsWithin fun y hy ↦ expAbsSigned_of_nonneg hy
      have hd := (hasDerivAt_const (0 : ℝ) 1).sub ((hasDerivAt_id 0).neg.exp)
      refine (hd.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp)).congr_deriv ?_
      dsimp; simp
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · have hev : ∀ᶠ y in 𝓝 x, expAbsSigned y = 1 - Real.exp (-y) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      exact expAbsSigned_of_nonneg hy.le
    have hd := (hasDerivAt_const x 1).sub ((hasDerivAt_id x).neg.exp)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp; rw [expAbsWeight_def, abs_of_pos hgt]; ring

theorem continuous_expAbsSigned : Continuous expAbsSigned :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_expAbsSigned x).continuousAt

theorem hasDerivAt_expAbsWeight_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt expAbsWeight (expAbsWeightDeriv x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : ∀ᶠ y in 𝓝 x, expAbsWeight y = Real.exp y := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      rw [expAbsWeight_def, abs_of_neg hy, neg_neg]
    refine ((Real.hasDerivAt_exp x).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [expAbsWeightDeriv_def, sign_neg hlt, SignType.coe_neg_one, abs_of_neg hlt, neg_neg]
    simp
  · have hev : ∀ᶠ y in 𝓝 x, expAbsWeight y = Real.exp (-y) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      rw [expAbsWeight_def, abs_of_pos hy]
    refine (((hasDerivAt_id x).neg.exp).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp; rw [expAbsWeightDeriv_def, sign_pos hgt, SignType.coe_one, abs_of_pos hgt]; ring

/-- Exact Helmholtz resolvent evaluation on scaled exponential weights:
for `1 < λ` and `x: ℝ`,
`G[exp(-|·|/λ)](x) = (λ²/(λ²-1)) exp(-|x|/λ) - (λ/(λ²-1)) exp(-|x|)`. -/
theorem helmholtzConv1D_expAbsWeight {lam : ℝ} (hlam : 1 < lam) (x : ℝ) :
    helmholtzConv1D (fun y ↦ expAbsWeight (y / lam)) x =
      (lam ^ 2 / (lam ^ 2 - 1)) * expAbsWeight (x / lam) -
        (lam / (lam ^ 2 - 1)) * expAbsWeight x := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hlam2_ne : lam ^ 2 - 1 ≠ 0 := by nlinarith
  have even_reduce : ∀ t : ℝ, t ≤ 0 →
      helmholtzConv1D (fun y ↦ expAbsWeight (y / lam)) t =
        (lam ^ 2 / (lam ^ 2 - 1)) * expAbsWeight (t / lam) -
          (lam / (lam ^ 2 - 1)) * expAbsWeight t := by
    intro t ht
    rw [helmholtzConv1D_def]
    simp_rw [helmholtzKernel1D_def, expAbsWeight_def]
    have hmul : ∫ y : ℝ, (1 / 2 : ℝ) * Real.exp (-|t - y|) * Real.exp (-|y / lam|) =
        (1 / 2 : ℝ) * ∫ y : ℝ, Real.exp (-|t - y| - |y / lam|) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    rw [hmul]
    have hint_all : Integrable (fun y : ℝ ↦ Real.exp (-|t - y| - |y / lam|)) volume := by
      refine (TauCeti.integrable_exp_neg_mul_abs (inv_pos.mpr hlam0)).mono'
        (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-|t - y| - |y / lam|)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_div, abs_of_pos hlam0, ← div_eq_inv_mul]
      exact Real.exp_le_exp.mpr (by linarith [abs_nonneg (t - y)])
    have hIic : ∫ y in Iic t, Real.exp (-|t - y| - |y / lam|) =
        Real.exp (-t) * ∫ y in Iic t, Real.exp ((1 + lam⁻¹) * y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Iic (.of_forall fun y hy ↦ ?_)
      have hy0 : y ≤ 0 := hy.trans ht
      have hty : 0 ≤ t - y := sub_nonneg.mpr hy
      rw [abs_of_nonneg hty, abs_div, abs_of_pos hlam0, abs_of_nonpos hy0, ← Real.exp_add]
      congr 1; ring
    have hIoc_t0 : ∫ y in Ioc t 0, Real.exp (-|t - y| - |y / lam|) =
        Real.exp t * ∫ y in t..0, Real.exp ((lam⁻¹ - 1) * y) := by
      rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioc (.of_forall fun y hy ↦ ?_)
      have hy0 : y ≤ 0 := hy.2
      have hty : t - y ≤ 0 := sub_nonpos.mpr hy.1.le
      rw [abs_of_nonpos hty, abs_div, abs_of_pos hlam0, abs_of_nonpos hy0, ← Real.exp_add]
      congr 1; ring
    have hIoi0 : ∫ y in Ioi (0 : ℝ), Real.exp (-|t - y| - |y / lam|) =
        Real.exp t * ∫ y in Ioi (0 : ℝ), Real.exp (-(1 + lam⁻¹) * y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioi (.of_forall fun y hy ↦ ?_)
      have hy0 : 0 < y := hy
      have hty : t - y ≤ 0 := by linarith
      rw [abs_of_nonpos hty, abs_div, abs_of_pos hlam0, abs_of_pos hy0, ← Real.exp_add]
      congr 1; ring
    have hsplit1 : ∫ y : ℝ, Real.exp (-|t - y| - |y / lam|) =
        (∫ y in Iic (0 : ℝ), Real.exp (-|t - y| - |y / lam|)) +
          (∫ y in Ioi (0 : ℝ), Real.exp (-|t - y| - |y / lam|)) := by
      rw [← integral_add_compl measurableSet_Iic hint_all, compl_Iic]
    have hsplit2 : ∫ y in Iic (0 : ℝ), Real.exp (-|t - y| - |y / lam|) =
        (∫ y in Iic t, Real.exp (-|t - y| - |y / lam|)) +
          (∫ y in Ioc t 0, Real.exp (-|t - y| - |y / lam|)) := by
      have hdisj : Disjoint (Iic t) (Ioc t 0) := by
        rw [disjoint_left]; intro y hy1 hy2; linarith [hy1.out, hy2.1]
      have hunion : Iic (0 : ℝ) = Iic t ∪ Ioc t 0 := (Iic_union_Ioc_eq_Iic ht).symm
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn]
    have h1 : ∫ y in Iic t, Real.exp ((1 + lam⁻¹) * y) =
        Real.exp ((1 + lam⁻¹) * t) / (1 + lam⁻¹) :=
      integral_exp_mul_Iic (by positivity) t
    have h_a_ne : lam⁻¹ - 1 ≠ 0 := by
      have hinv : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
      linarith
    have h2 : ∫ y in t..0, Real.exp ((lam⁻¹ - 1) * y) =
        (1 - Real.exp ((lam⁻¹ - 1) * t)) / (lam⁻¹ - 1) := by
      rw [intervalIntegral.integral_of_le ht]
      have hd : ∀ y ∈ uIcc t 0, HasDerivAt (fun y ↦ Real.exp ((lam⁻¹ - 1) * y) / (lam⁻¹ - 1))
          (Real.exp ((lam⁻¹ - 1) * y)) y := fun y _ ↦ by
        have hid : HasDerivAt (fun y : ℝ ↦ (lam⁻¹ - 1) * y) (lam⁻¹ - 1) y := by
          simpa only [mul_one] using (hasDerivAt_id' y).const_mul (lam⁻¹ - 1)
        have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp ((lam⁻¹ - 1) * y))
            (Real.exp ((lam⁻¹ - 1) * y) * (lam⁻¹ - 1)) y := hid.exp
        simpa only [mul_div_cancel_right₀ _ h_a_ne] using hexp.div_const (lam⁻¹ - 1)
      have hcont : IntervalIntegrable (fun y ↦ Real.exp ((lam⁻¹ - 1) * y)) volume t 0 :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable t 0
      rw [← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont]
      simp [sub_div]
    have h3 : ∫ y in Ioi (0 : ℝ), Real.exp (-(1 + lam⁻¹) * y) = 1 / (1 + lam⁻¹) := by
      rw [integral_exp_mul_Ioi (a := -(1 + lam⁻¹)) (by linarith [inv_pos.mpr hlam0]) 0,
        mul_zero, Real.exp_zero, neg_div_neg_eq]
    have h1_sub : 1 - lam ≠ 0 := by linarith
    have h1_add : 1 + lam ≠ 0 := by linarith
    have hcomb : (1 / 2 : ℝ) * (Real.exp (-t) * (Real.exp ((1 + lam⁻¹) * t) / (1 + lam⁻¹)) +
        Real.exp t * ((1 - Real.exp ((lam⁻¹ - 1) * t)) / (lam⁻¹ - 1)) +
        Real.exp t * (1 / (1 + lam⁻¹))) =
        (lam ^ 2 / (lam ^ 2 - 1)) * Real.exp (t / lam) -
          (lam / (lam ^ 2 - 1)) * Real.exp t := by
      have e1 : Real.exp (-t) * Real.exp ((1 + lam⁻¹) * t) = Real.exp (t / lam) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp t * Real.exp ((lam⁻¹ - 1) * t) = Real.exp (t / lam) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpa : 1 + lam⁻¹ = (lam + 1) / lam := by field_simp [hlam0.ne']
      have hma : lam⁻¹ - 1 = (1 - lam) / lam := by field_simp [hlam0.ne']
      calc (1 / 2 : ℝ) * (Real.exp (-t) * (Real.exp ((1 + lam⁻¹) * t) / (1 + lam⁻¹)) +
            Real.exp t * ((1 - Real.exp ((lam⁻¹ - 1) * t)) / (lam⁻¹ - 1)) +
            Real.exp t * (1 / (1 + lam⁻¹)))
          = (1 / 2 : ℝ) * ((Real.exp (-t) * Real.exp ((1 + lam⁻¹) * t)) / (1 + lam⁻¹) +
              (Real.exp t - Real.exp t * Real.exp ((lam⁻¹ - 1) * t)) / (lam⁻¹ - 1) +
              Real.exp t / (1 + lam⁻¹)) := by ring
        _ = (1 / 2 : ℝ) * (Real.exp (t / lam) / ((lam + 1) / lam) +
              (Real.exp t - Real.exp (t / lam)) / ((1 - lam) / lam) +
              Real.exp t / ((lam + 1) / lam)) := by
            rw [e1, e2, hpa, hma]
        _ = (lam ^ 2 / (lam ^ 2 - 1)) * Real.exp (t / lam) -
              (lam / (lam ^ 2 - 1)) * Real.exp t := by
            field_simp [hlam0.ne', hlam2_ne, h1_sub, h1_add]; ring
    rw [hsplit1, hsplit2, hIic, hIoc_t0, hIoi0, h1, h2, h3, hcomb]
    rw [abs_div, abs_of_pos hlam0, abs_of_nonpos ht]
    simp only [neg_div, neg_neg]
  rcases le_total x 0 with hx | hx
  · exact even_reduce x hx
  · have hev : helmholtzConv1D (fun y ↦ expAbsWeight (y / lam)) x =
        helmholtzConv1D (fun y ↦ expAbsWeight (y / lam)) (-x) := by
      simp_rw [helmholtzConv1D_def]
      rw [← integral_neg_eq_self _ volume]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [← helmholtzKernel1D_neg (x - -y), show -(x - -y) = -x - y by ring,
        neg_div, expAbsWeight_neg]
    rw [hev, even_reduce (-x) (neg_nonpos.mpr hx)]
    simp [neg_div, expAbsWeight_neg]

/-- Uniform lower bound for `G[exp(-|·|/λ)]` when `1 < λ`:
`(λ / (λ + 1)) * exp(-|x|/λ) ≤ G[exp(-|·|/λ)](x)`. -/
theorem helmholtzConv1D_expAbsWeight_ge {lam : ℝ} (hlam : 1 < lam) (x : ℝ) :
    (lam / (lam + 1)) * expAbsWeight (x / lam) ≤
      helmholtzConv1D (fun y ↦ expAbsWeight (y / lam)) x := by
  rw [helmholtzConv1D_expAbsWeight hlam x]
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hden : 0 < lam ^ 2 - 1 := by nlinarith
  have hcomp : expAbsWeight x ≤ expAbsWeight (x / lam) := by
    rw [expAbsWeight_def, expAbsWeight_def, abs_div, abs_of_pos hlam0]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_self (abs_nonneg x) hlam.le))
  calc (lam / (lam + 1)) * expAbsWeight (x / lam)
      = ((lam ^ 2 - lam) / (lam ^ 2 - 1)) * expAbsWeight (x / lam) := by
        congr 1; field_simp [show lam + 1 ≠ 0 by linarith, hden.ne']; ring
    _ = (lam ^ 2 / (lam ^ 2 - 1)) * expAbsWeight (x / lam) -
          (lam / (lam ^ 2 - 1)) * expAbsWeight (x / lam) := by ring
    _ ≤ (lam ^ 2 / (lam ^ 2 - 1)) * expAbsWeight (x / lam) -
          (lam / (lam ^ 2 - 1)) * expAbsWeight x := by gcongr

/-- Uniform upper bound for `G[exp(-|·|/λ)]` when `1 < λ`. -/
theorem helmholtzConv1D_expAbsWeight_le {lam : ℝ} (hlam : 1 < lam) (x : ℝ) :
    helmholtzConv1D (fun y ↦ expAbsWeight (y / lam)) x ≤
      (lam ^ 2 / (lam ^ 2 - 1)) * expAbsWeight (x / lam) := by
  rw [helmholtzConv1D_expAbsWeight hlam x]
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hden : 0 < lam ^ 2 - 1 := by nlinarith
  have hnonneg : 0 ≤ (lam / (lam ^ 2 - 1)) * expAbsWeight x :=
    mul_nonneg (div_nonneg hlam0.le hden.le) (expAbsWeight_nonneg x)
  linarith

/-- Lower bound for `G` applied to the product `exp(-|·|/λ₁) * exp(-|·|/λ₂)` when
`1 < (λ₁ * λ₂) / (λ₁ + λ₂)`. -/
theorem helmholtzConv1D_expAbsWeight_mul_ge {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂)
    (hmu : 1 < (lam₁ * lam₂) / (lam₁ + lam₂)) (x : ℝ) :
    (((lam₁ * lam₂) / (lam₁ + lam₂)) / ((lam₁ * lam₂) / (lam₁ + lam₂) + 1)) *
        (expAbsWeight (x / lam₁) * expAbsWeight (x / lam₂)) ≤
      helmholtzConv1D (fun y ↦ expAbsWeight (y / lam₁) * expAbsWeight (y / lam₂)) x := by
  simp_rw [expAbsWeight_mul_expAbsWeight h1 h2]
  exact helmholtzConv1D_expAbsWeight_ge hmu x

/-! ### Hyperbolic weights `tanh x`, `(1/2)(tanh x + 1)`, and `sech² x` -/

/-- The smooth bounded odd step weight `tanhWeight x = tanh x`. -/
def tanhWeight (x : ℝ) : ℝ := Real.tanh x

/-- Definitional formula for `RealLineHelmholtz.tanhWeight`. -/
theorem tanhWeight_def (x : ℝ) : tanhWeight x = Real.tanh x := by
  unfold tanhWeight; rfl

/-- The smooth nonnegative step weight `tanhStepWeight x = (1 / 2) * (tanh x + 1)` bridging
`0` (at `-∞`) and `1` (at `+∞`). -/
def tanhStepWeight (x : ℝ) : ℝ := (1 / 2 : ℝ) * (Real.tanh x + 1)

/-- Definitional formula for `RealLineHelmholtz.tanhStepWeight`. -/
theorem tanhStepWeight_def (x : ℝ) :
    tanhStepWeight x = (1 / 2 : ℝ) * (Real.tanh x + 1) := by
  unfold tanhStepWeight; rfl

/-- The positive hyperbolic secant-squared density `sechSqWeight x = (cosh x)⁻¹ ^ 2`. -/
def sechSqWeight (x : ℝ) : ℝ := (Real.cosh x)⁻¹ ^ 2

/-- Definitional formula for `RealLineHelmholtz.sechSqWeight`. -/
theorem sechSqWeight_def (x : ℝ) : sechSqWeight x = (Real.cosh x)⁻¹ ^ 2 := by
  unfold sechSqWeight; rfl

/-- First derivative of `sechSqWeight`: `-2 * tanh x * (cosh x)⁻¹ ^ 2`. -/
def sechSqWeightDeriv (x : ℝ) : ℝ := -2 * Real.tanh x * sechSqWeight x

/-- Definitional formula for `RealLineHelmholtz.sechSqWeightDeriv`. -/
theorem sechSqWeightDeriv_def (x : ℝ) :
    sechSqWeightDeriv x = -2 * Real.tanh x * sechSqWeight x := by
  unfold sechSqWeightDeriv; rfl

/-- Second derivative of `sechSqWeight`: `(4 tanh² x - 2 sech² x) * sech² x`. -/
def sechSqWeightSecondDeriv (x : ℝ) : ℝ :=
  (4 * Real.tanh x ^ 2 - 2 * sechSqWeight x) * sechSqWeight x

/-- Definitional formula for `RealLineHelmholtz.sechSqWeightSecondDeriv`. -/
theorem sechSqWeightSecondDeriv_def (x : ℝ) :
    sechSqWeightSecondDeriv x = (4 * Real.tanh x ^ 2 - 2 * sechSqWeight x) * sechSqWeight x := by
  unfold sechSqWeightSecondDeriv; rfl

theorem tanhStepWeight_nonneg (x : ℝ) : 0 ≤ tanhStepWeight x := by
  rw [tanhStepWeight_def]
  linarith [Real.neg_one_lt_tanh x]

theorem tanhStepWeight_le_one (x : ℝ) : tanhStepWeight x ≤ 1 := by
  rw [tanhStepWeight_def]
  linarith [Real.tanh_lt_one x]

theorem half_le_tanhStepWeight {x : ℝ} (hx : 0 ≤ x) : 1 / 2 ≤ tanhStepWeight x := by
  rw [tanhStepWeight_def]
  linarith [Real.tanh_nonneg_iff.mpr hx]

theorem tanhStepWeight_le_exp (x : ℝ) : tanhStepWeight x ≤ Real.exp (2 * x) := by
  rw [tanhStepWeight_def]
  linarith [Real.one_add_tanh_le x]

theorem continuous_tanhStepWeight : Continuous tanhStepWeight := by
  unfold tanhStepWeight; fun_prop

@[simp, grind =] theorem sechSqWeight_zero : sechSqWeight 0 = 1 := by
  simp [sechSqWeight_def]

@[simp, grind =] theorem sechSqWeight_neg (x : ℝ) : sechSqWeight (-x) = sechSqWeight x := by
  simp [sechSqWeight_def]

theorem sechSqWeight_pos (x : ℝ) : 0 < sechSqWeight x := by
  rw [sechSqWeight_def]; exact sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos x))

theorem sechSqWeight_le_one (x : ℝ) : sechSqWeight x ≤ 1 := by
  rw [sechSqWeight_def]
  have hc : 1 ≤ Real.cosh x := Real.one_le_cosh x
  nlinarith [inv_pos.mpr (Real.cosh_pos x), inv_le_one_of_one_le₀ hc]

theorem abs_tanhWeight_le_one (x : ℝ) : |tanhWeight x| ≤ 1 := by
  rw [tanhWeight_def, abs_le]
  exact ⟨(Real.neg_one_lt_tanh x).le, (Real.tanh_lt_one x).le⟩

theorem continuous_sechSqWeight : Continuous sechSqWeight := by
  unfold sechSqWeight
  exact (Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow 2

theorem hasDerivAt_tanhWeight (x : ℝ) : HasDerivAt tanhWeight (sechSqWeight x) x := by
  unfold tanhWeight sechSqWeight
  convert Real.hasDerivAt_tanh x using 1
  rw [one_div, inv_pow]

theorem hasDerivAt_tanhStepWeight (x : ℝ) :
    HasDerivAt tanhStepWeight ((1 / 2 : ℝ) * sechSqWeight x) x := by
  have hfn : tanhStepWeight = fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.tanh y + 1) :=
    funext tanhStepWeight_def
  have hd : HasDerivAt (fun y : ℝ ↦ Real.tanh y + 1) (sechSqWeight x) x := by
    convert (Real.hasDerivAt_tanh x).add_const 1 using 1
    rw [sechSqWeight_def, one_div, inv_pow]
  rw [hfn]
  exact hd.const_mul (1 / 2 : ℝ)

theorem hasDerivAt_sechSqWeight (x : ℝ) :
    HasDerivAt sechSqWeight (sechSqWeightDeriv x) x := by
  have hc : HasDerivAt (fun y ↦ (Real.cosh y)⁻¹) (-Real.tanh x * (Real.cosh x)⁻¹) x :=
    Real.hasDerivAt_inv_cosh x
  refine (hc.pow 2).congr_deriv ?_
  rw [sechSqWeightDeriv_def, sechSqWeight_def]; ring

theorem hasDerivAt_sechSqWeightDeriv (x : ℝ) :
    HasDerivAt sechSqWeightDeriv (sechSqWeightSecondDeriv x) x := by
  have ht := Real.hasDerivAt_tanh x
  have hs := hasDerivAt_sechSqWeight x
  have hprod : HasDerivAt (fun y ↦ -2 * Real.tanh y * sechSqWeight y)
      ((-2 * (1 / Real.cosh x ^ 2)) * sechSqWeight x +
        (-2 * Real.tanh x) * sechSqWeightDeriv x) x :=
    (ht.const_mul (-2 : ℝ)).mul hs
  refine hprod.congr_deriv ?_
  rw [sechSqWeightSecondDeriv_def, sechSqWeightDeriv_def, sechSqWeight_def, one_div, inv_pow]
  ring

theorem abs_sechSqWeightDeriv_le (x : ℝ) :
    |sechSqWeightDeriv x| ≤ 2 * sechSqWeight x := by
  have htb := abs_tanhWeight_le_one x
  rw [tanhWeight_def] at htb
  rw [sechSqWeightDeriv_def, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
    abs_of_pos (sechSqWeight_pos x)]
  nlinarith [sechSqWeight_pos x]

theorem abs_sechSqWeightSecondDeriv_le (x : ℝ) :
    |sechSqWeightSecondDeriv x| ≤ 4 * sechSqWeight x := by
  rw [sechSqWeightSecondDeriv_def, abs_mul, abs_of_pos (sechSqWeight_pos x)]
  have ht2 : Real.tanh x ^ 2 = 1 - sechSqWeight x := by
    rw [sechSqWeight_def, inv_pow, ← one_div, ← Real.one_sub_tanh_sq x]
    ring
  have hbd : |4 * Real.tanh x ^ 2 - 2 * sechSqWeight x| ≤ 4 := by
    rw [ht2, abs_le]
    constructor <;> nlinarith [sechSqWeight_pos x, sechSqWeight_le_one x]
  nlinarith [sechSqWeight_pos x]

theorem integrable_sechSqWeight : Integrable sechSqWeight volume := by
  have hfn : sechSqWeight = fun x : ℝ ↦ 1 / Real.cosh x ^ 2 :=
    funext fun x ↦ by rw [sechSqWeight_def, inv_pow, ← one_div]
  rw [hfn]
  exact TauCeti.integrable_one_div_cosh_sq

theorem integral_sechSqWeight : ∫ x : ℝ, sechSqWeight x = 2 := by
  have hfn : sechSqWeight = fun x : ℝ ↦ 1 / Real.cosh x ^ 2 :=
    funext fun x ↦ by rw [sechSqWeight_def, inv_pow, ← one_div]
  rw [hfn]
  exact TauCeti.integral_one_div_cosh_sq

theorem integrable_sq_mul_sechSqWeight :
    Integrable (fun x : ℝ ↦ x ^ 2 * sechSqWeight x) volume := by
  refine (integrable_sq_mul_expAbsWeight.const_mul 4).mono'
    ((continuous_pow 2).mul continuous_sechSqWeight).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (sechSqWeight_pos x).le)]
  have hcosh : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|x|)]
  have hsec : sechSqWeight x ≤ 4 * Real.exp (-(2 * |x|)) := by
    rw [sechSqWeight_def]
    calc (Real.cosh x)⁻¹ ^ 2
        ≤ (Real.exp |x| / 2)⁻¹ ^ 2 := by gcongr
      _ = 4 * Real.exp (-(2 * |x|)) := by
          rw [show -(2 * |x|) = -(|x| + |x|) by ring, Real.exp_neg, Real.exp_add]
          field_simp; ring
  have hexp2 : Real.exp (-(2 * |x|)) ≤ Real.exp (-|x|) :=
    Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  have h4 : sechSqWeight x ≤ 4 * expAbsWeight x := by
    rw [expAbsWeight_def]; exact hsec.trans (mul_le_mul_of_nonneg_left hexp2 (by positivity))
  calc x ^ 2 * sechSqWeight x ≤ x ^ 2 * (4 * expAbsWeight x) := by gcongr
    _ = 4 * (x ^ 2 * expAbsWeight x) := by ring

private lemma cosh_add_le_exp_abs_mul_cosh (u v : ℝ) :
    Real.cosh (u + v) ≤ Real.exp |v| * Real.cosh u := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (u + v) ≤ Real.exp |v| * Real.exp u := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self v])
  have h2 : Real.exp (-(u + v)) ≤ Real.exp |v| * Real.exp (-u) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [neg_le_abs v])
  nlinarith

private lemma exp_neg_two_abs_mul_sechSqWeight_le (u v : ℝ) :
    Real.exp (-(2 * |v|)) * sechSqWeight u ≤ sechSqWeight (u + v) := by
  rw [sechSqWeight_def, sechSqWeight_def]
  have hc : 0 < Real.cosh (u + v) := Real.cosh_pos _
  have hinv : Real.exp (-|v|) * (Real.cosh u)⁻¹ ≤ (Real.cosh (u + v))⁻¹ := by
    rw [Real.exp_neg, ← mul_inv,
      inv_le_inv₀ (mul_pos (Real.exp_pos _) (Real.cosh_pos _)) hc]
    exact cosh_add_le_exp_abs_mul_cosh u v
  calc Real.exp (-(2 * |v|)) * (Real.cosh u)⁻¹ ^ 2
      = (Real.exp (-|v|) * (Real.cosh u)⁻¹) ^ 2 := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 1; ring_nf
    _ ≤ (Real.cosh (u + v))⁻¹ ^ 2 := by gcongr

private lemma sechSqWeight_add_le_exp_two_abs_mul (u v : ℝ) :
    sechSqWeight (u + v) ≤ Real.exp (2 * |v|) * sechSqWeight u := by
  have h := exp_neg_two_abs_mul_sechSqWeight_le (u + v) (-v)
  rw [add_neg_cancel_right, abs_neg] at h
  calc sechSqWeight (u + v)
      = Real.exp (2 * |v|) * (Real.exp (-(2 * |v|)) * sechSqWeight (u + v)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (2 * |v|) * sechSqWeight u := by
        gcongr

private lemma helmholtzConv1D_shift_eq (f : ℝ → ℝ) (x : ℝ) :
    helmholtzConv1D f x = ∫ z : ℝ, helmholtzKernel1D z * f (x - z) := by
  rw [helmholtzConv1D_def]
  rw [← integral_sub_left_eq_self (μ := volume) (fun y ↦ helmholtzKernel1D y * f (x - y)) x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [sub_sub_cancel]

/-- Uniform lower bound for `G` on shifted/scaled `sech²` weights
:
`(L / (L + 2)) * sech²((x - a) / L) ≤ G[sech²((· - a) / L)](x)` for every `0 < L`. -/
theorem sechSqWeight_le_helmholtzConv1D {L : ℝ} (hL : 0 < L) (a x : ℝ) :
    (L / (L + 2)) * sechSqWeight ((x - a) / L) ≤
      helmholtzConv1D (fun y ↦ sechSqWeight ((y - a) / L)) x := by
  rw [helmholtzConv1D_shift_eq]
  have hrate : 0 < 1 + 2 / L := by positivity
  have hint_rhs : Integrable (fun z : ℝ ↦ helmholtzKernel1D z * sechSqWeight ((x - z - a) / L))
      volume :=
    (integrable_helmholtzKernel1D.bdd_mul
      (continuous_sechSqWeight.comp
        (by fun_prop : Continuous fun z : ℝ ↦ (x - z - a) / L)).aestronglyMeasurable
      (.of_forall fun z ↦ by
        dsimp only [Function.comp_def]
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)).congr
      (.of_forall fun z ↦ mul_comm _ _)
  have hint_lhs : Integrable (fun z : ℝ ↦
      sechSqWeight ((x - a) / L) * ((1 / 2 : ℝ) * Real.exp (-((1 + 2 / L) * |z|)))) volume :=
    ((TauCeti.integrable_exp_neg_mul_abs hrate).const_mul (1 / 2 : ℝ)).const_mul _
  calc (L / (L + 2)) * sechSqWeight ((x - a) / L)
      = sechSqWeight ((x - a) / L) *
          ∫ z : ℝ, (1 / 2 : ℝ) * Real.exp (-((1 + 2 / L) * |z|)) := by
        rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs hrate]
        field_simp [hL.ne', show L + 2 ≠ 0 by linarith]
    _ = ∫ z : ℝ, sechSqWeight ((x - a) / L) *
          ((1 / 2 : ℝ) * Real.exp (-((1 + 2 / L) * |z|))) := (integral_const_mul _ _).symm
    _ ≤ ∫ z : ℝ, helmholtzKernel1D z * sechSqWeight ((x - z - a) / L) := by
        refine integral_mono hint_lhs hint_rhs fun z ↦ ?_
        have hstep := exp_neg_two_abs_mul_sechSqWeight_le ((x - a) / L) (-z / L)
        have hsum : (x - a) / L + -z / L = (x - z - a) / L := by ring
        rw [hsum, abs_div, abs_neg, abs_of_pos hL] at hstep
        have hexp : Real.exp (-((1 + 2 / L) * |z|)) =
            Real.exp (-|z|) * Real.exp (-(2 * (|z| / L))) := by
          rw [← Real.exp_add]; congr 1; ring
        have heq : sechSqWeight ((x - a) / L) *
              ((1 / 2 : ℝ) * Real.exp (-((1 + 2 / L) * |z|))) =
            ((1 / 2 : ℝ) * Real.exp (-|z|)) *
              (Real.exp (-(2 * (|z| / L))) * sechSqWeight ((x - a) / L)) := by
          rw [hexp]; ring
        dsimp only
        rw [heq, helmholtzKernel1D_def]
        exact mul_le_mul_of_nonneg_left hstep (by positivity)

/-- Uniform upper bound for `G` on shifted/scaled `sech²` weights
:
`G[sech²((· - a) / L)](x) ≤ (L / (L - 2)) * sech²((x - a) / L)` for every `2 < L`. -/
theorem helmholtzConv1D_sechSqWeight_le {L : ℝ} (hL : 2 < L) (a x : ℝ) :
    helmholtzConv1D (fun y ↦ sechSqWeight ((y - a) / L)) x ≤
      (L / (L - 2)) * sechSqWeight ((x - a) / L) := by
  rw [helmholtzConv1D_shift_eq]
  have hL0 : 0 < L := by linarith
  have hrate : 0 < 1 - 2 / L := by
    rw [sub_pos, div_lt_one hL0]; exact hL
  have hint_lhs : Integrable (fun z : ℝ ↦ helmholtzKernel1D z * sechSqWeight ((x - z - a) / L))
      volume :=
    (integrable_helmholtzKernel1D.bdd_mul
      (continuous_sechSqWeight.comp
        (by fun_prop : Continuous fun z : ℝ ↦ (x - z - a) / L)).aestronglyMeasurable
      (.of_forall fun z ↦ by
        dsimp only [Function.comp_def]
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)).congr
      (.of_forall fun z ↦ mul_comm _ _)
  have hint_rhs : Integrable (fun z : ℝ ↦
      sechSqWeight ((x - a) / L) * ((1 / 2 : ℝ) * Real.exp (-((1 - 2 / L) * |z|)))) volume :=
    ((TauCeti.integrable_exp_neg_mul_abs hrate).const_mul (1 / 2 : ℝ)).const_mul _
  calc ∫ z : ℝ, helmholtzKernel1D z * sechSqWeight ((x - z - a) / L)
      ≤ ∫ z : ℝ, sechSqWeight ((x - a) / L) *
          ((1 / 2 : ℝ) * Real.exp (-((1 - 2 / L) * |z|))) := by
        refine integral_mono hint_lhs hint_rhs fun z ↦ ?_
        have hstep := sechSqWeight_add_le_exp_two_abs_mul ((x - a) / L) (-z / L)
        have hsum : (x - a) / L + -z / L = (x - z - a) / L := by ring
        rw [hsum, abs_div, abs_neg, abs_of_pos hL0] at hstep
        have hexp : Real.exp (-((1 - 2 / L) * |z|)) =
            Real.exp (-|z|) * Real.exp (2 * (|z| / L)) := by
          rw [← Real.exp_add]; congr 1; ring
        have heq : sechSqWeight ((x - a) / L) *
              ((1 / 2 : ℝ) * Real.exp (-((1 - 2 / L) * |z|))) =
            ((1 / 2 : ℝ) * Real.exp (-|z|)) *
              (Real.exp (2 * (|z| / L)) * sechSqWeight ((x - a) / L)) := by
          rw [hexp]; ring
        dsimp only
        rw [heq, helmholtzKernel1D_def]
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = sechSqWeight ((x - a) / L) *
          ∫ z : ℝ, (1 / 2 : ℝ) * Real.exp (-((1 - 2 / L) * |z|)) := integral_const_mul _ _
    _ = (L / (L - 2)) * sechSqWeight ((x - a) / L) := by
        rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs hrate]
        field_simp [hL0.ne', show L - 2 ≠ 0 by linarith]

/-! ### Asymptotic scales `λ_c(t)`, `μ_c(t)`, `Λ_c(t)` and `Filter.liminf` criteria -/

/-- The logarithmic polynomial spatial expansion scale `λ_c(t) = t^c / log t`. -/
def scaleLambda (c t : ℝ) : ℝ := t ^ c / Real.log t

/-- Definitional formula for `RealLineHelmholtz.scaleLambda`. -/
theorem scaleLambda_def (c t : ℝ) : scaleLambda c t = t ^ c / Real.log t := by
  unfold scaleLambda; rfl

/-- The companion temporal denominator scale `μ_c(t) = t^(1 - c) * (log t)²`. -/
def scaleMu (c t : ℝ) : ℝ := t ^ (1 - c) * (Real.log t) ^ 2

/-- Definitional formula for `RealLineHelmholtz.scaleMu`. -/
theorem scaleMu_def (c t : ℝ) : scaleMu c t = t ^ (1 - c) * (Real.log t) ^ 2 := by
  unfold scaleMu; rfl

/-- The symmetric expanding interval `Λ_c(t) = (-|t|^c / log |t|, |t|^c / log |t|)`
from `\eqref{Ib}`. -/
def expandingInterval (c t : ℝ) : Set ℝ :=
  Ioo (-(|t| ^ c / Real.log |t|)) (|t| ^ c / Real.log |t|)

/-- Definitional formula for `RealLineHelmholtz.expandingInterval`. -/
theorem expandingInterval_def (c t : ℝ) :
    expandingInterval c t = Ioo (-(|t| ^ c / Real.log |t|)) (|t| ^ c / Real.log |t|) := by
  unfold expandingInterval; rfl

theorem expandingInterval_eq_Ioo_scaleLambda {c t : ℝ} (ht : 0 ≤ t) :
    expandingInterval c t = Ioo (-(scaleLambda c t)) (scaleLambda c t) := by
  rw [expandingInterval_def, scaleLambda_def, abs_of_nonneg ht]

theorem scaleLambda_pos (c : ℝ) {t : ℝ} (ht : 1 < t) : 0 < scaleLambda c t := by
  rw [scaleLambda_def]
  exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) c) (Real.log_pos ht)

theorem scaleMu_pos (c : ℝ) {t : ℝ} (ht : 1 < t) : 0 < scaleMu c t := by
  rw [scaleMu_def]
  exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) (1 - c))
    (sq_pos_of_pos (Real.log_pos ht))

theorem scaleLambda_mul_scaleMu (c : ℝ) {t : ℝ} (ht : 1 < t) :
    scaleLambda c t * scaleMu c t = t * Real.log t := by
  rw [scaleLambda_def, scaleMu_def]
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  calc (t ^ c / Real.log t) * (t ^ (1 - c) * (Real.log t) ^ 2)
      = (t ^ c * t ^ (1 - c)) * ((Real.log t) ^ 2 / Real.log t) := by ring
    _ = t ^ (c + (1 - c)) * Real.log t := by
        rw [← Real.rpow_add ht0, pow_two, mul_div_cancel_right₀ _ hlog]
    _ = t * Real.log t := by simp

theorem tendsto_scaleLambda_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (scaleLambda c) atTop atTop := by
  have hsub : ∀ᶠ t in atTop, (t ^ (c / 2) ≤ scaleLambda c t) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop (show 0 < c / 4 by linarith)).eventually_ge_atTop (4 / c)] with
      t ht1 hpow
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have h1 : Real.log t ≤ t ^ (c / 4) / (c / 4) := Real.log_le_rpow_div ht0.le (by linarith)
    have hlog_le : Real.log t ≤ t ^ (c / 2) := calc
      Real.log t ≤ t ^ (c / 4) / (c / 4) := h1
      _ = (4 / c) * t ^ (c / 4) := by ring
      _ ≤ t ^ (c / 4) * t ^ (c / 4) := by gcongr
      _ = t ^ (c / 2) := by rw [← Real.rpow_add ht0]; ring_nf
    rw [scaleLambda_def, le_div_iff₀ hlog_pos]
    calc t ^ (c / 2) * Real.log t
        ≤ t ^ (c / 2) * t ^ (c / 2) := by gcongr
      _ = t ^ c := by
          rw [← Real.rpow_add ht0]; ring_nf
  exact tendsto_atTop_mono' atTop hsub (tendsto_rpow_atTop (half_pos hc))

theorem hasDerivAt_scaleLambda (c : ℝ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (scaleLambda c) ((t ^ (c - 1) / Real.log t) * (c - 1 / Real.log t)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hp := Real.hasDerivAt_rpow_const (p := c) (Or.inl ht0.ne')
  have hl := Real.hasDerivAt_log ht0.ne'
  have hd := hp.div hl hlog
  refine hd.congr_deriv ?_
  have hpow : t ^ (c - 1) * t = t ^ c := by
    simpa [sub_add_cancel] using (Real.rpow_add_one ht0.ne' (c - 1)).symm
  calc (c * t ^ (c - 1) * Real.log t - t ^ c * t⁻¹) / (Real.log t) ^ 2
      = (c * t ^ (c - 1) * Real.log t - (t ^ (c - 1) * t) * t⁻¹) / (Real.log t) ^ 2 := by
        rw [hpow]
    _ = (t ^ (c - 1) / Real.log t) * (c - 1 / Real.log t) := by
        field_simp [ht0.ne', hlog]

theorem hasDerivAt_scaleMu (c : ℝ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (scaleMu c)
      (t ^ (-c) * Real.log t * ((1 - c) * Real.log t + 2)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hp := Real.hasDerivAt_rpow_const (p := 1 - c) (Or.inl ht0.ne')
  have hl := ((Real.hasDerivAt_log ht0.ne').pow 2)
  have hd := hp.mul hl
  refine hd.congr_deriv ?_
  have hpow1 : t ^ (1 - c - 1) = t ^ (-c) := by congr 1; ring
  have hpow2 : t ^ (1 - c) * t⁻¹ = t ^ (-c) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]
    congr 1; ring
  calc (1 - c) * t ^ (1 - c - 1) * (Real.log t) ^ 2 +
        t ^ (1 - c) * (2 * (Real.log t) ^ 1 * t⁻¹)
      = (1 - c) * t ^ (-c) * (Real.log t) ^ 2 +
          2 * Real.log t * (t ^ (1 - c) * t⁻¹) := by
        rw [hpow1, pow_one]; ring
    _ = t ^ (-c) * Real.log t * ((1 - c) * Real.log t + 2) := by
        rw [hpow2]; ring

/-- Integrability of `log t / t ^ p` on `(a, ∞)` for every `1 < p` and `0 < a`. -/
theorem integrableOn_log_div_rpow_Ioi {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.log t / t ^ p) (Ioi a) volume := by
  have hint_tail : ∀ {b : ℝ}, 1 ≤ b →
      IntegrableOn (fun t : ℝ ↦ Real.log t / t ^ p) (Ioi b) volume := by
    intro b hb
    have hb0 : 0 < b := zero_lt_one.trans_le hb
    let eps : ℝ := (p - 1) / 2
    have heps : 0 < eps := by dsimp [eps]; linarith
    have hexp : -(p + 1) / 2 < -1 := by linarith
    have hpow_int : IntegrableOn (fun t : ℝ ↦ (1 / eps) * t ^ (-(p + 1) / 2)) (Ioi b) volume :=
      (integrableOn_Ioi_rpow_of_lt hexp hb0).const_mul (1 / eps)
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.log t / t ^ p)
        (volume.restrict (Ioi b)) :=
      ((Real.continuousOn_log.mono fun x (hx : x ∈ Ioi b) ↦ (hb0.trans hx).ne').div
        (ContinuousOn.rpow_const continuousOn_id fun x (hx : x ∈ Ioi b) ↦
          Or.inl (hb0.trans hx).ne')
        fun x (hx : x ∈ Ioi b) ↦ (Real.rpow_pos_of_pos (hb0.trans hx) p).ne').aestronglyMeasurable
        measurableSet_Ioi
    refine hpow_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1t : 1 ≤ t := hb.trans (mem_Ioi.mp ht).le
    have ht0 : 0 < t := zero_lt_one.trans_le h1t
    have hpos : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, abs_of_nonneg (Real.log_nonneg h1t)]
    have hbd : Real.log t ≤ t ^ eps / eps := Real.log_le_rpow_div ht0.le heps
    calc Real.log t / t ^ p
        ≤ (t ^ eps / eps) / t ^ p := div_le_div_of_nonneg_right hbd hpos.le
      _ = (1 / eps) * (t ^ eps * t ^ (-p)) := by rw [Real.rpow_neg ht0.le]; ring
      _ = (1 / eps) * t ^ (-(p + 1) / 2) := by
          rw [← Real.rpow_add ht0]; congr 2; simp [eps]; ring
  rcases le_or_gt 1 a with ha1 | ha1
  · exact hint_tail ha1
  · have hcont : ContinuousOn (fun t : ℝ ↦ Real.log t / t ^ p) (uIcc a 1) := by
      rw [Set.uIcc_of_le ha1.le]
      refine (Real.continuousOn_log.mono fun x (hx : x ∈ Icc a 1) ↦ (ha.trans_le hx.1).ne').div
        (ContinuousOn.rpow_const continuousOn_id fun x (hx : x ∈ Icc a 1) ↦
          Or.inl (ha.trans_le hx.1).ne')
        fun x (hx : x ∈ Icc a 1) ↦ (Real.rpow_pos_of_pos (ha.trans_le hx.1) p).ne'
    have hhead : IntegrableOn (fun t : ℝ ↦ Real.log t / t ^ p) (Ioc a 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1.le).mp
        (hcont.intervalIntegrable (a := a) (b := 1))
    rw [show Ioi a = Ioc a 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi ha1.le).symm]
    exact hhead.union (hint_tail le_rfl)

/-- Non-integrability of `1 / (t * log t)` on `(a, ∞)` for `1 < a` (via `log (log t)`). -/
theorem not_integrableOn_inv_mul_log_Ioi {a : ℝ} (ha : 1 < a) :
    ¬ IntegrableOn (fun t : ℝ ↦ 1 / (t * Real.log t)) (Ioi a) volume := by
  intro hint
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  have hval_tend : Tendsto (fun b : ℝ ↦ Real.log (Real.log b) - Real.log (Real.log a))
      atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).atTop_add tendsto_const_nhds
  obtain ⟨b, hb_gt, hb_big⟩ :=
    ((eventually_gt_atTop a).and (hval_tend.eventually_gt_atTop
      (∫ t in Ioi a, 1 / (t * Real.log t)))).exists
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x ↦ Real.log (Real.log x)) (1 / (t * Real.log t)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hb_gt.le, mem_Icc] at ht
    have ht1 : 1 < t := ha.trans_le ht.1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    simpa [mul_comm, div_eq_mul_inv] using (Real.hasDerivAt_log ht0.ne').log hlogt
  have hii : IntervalIntegrable (fun t : ℝ ↦ 1 / (t * Real.log t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_gt.le).mpr
      (hint.mono_set Ioc_subset_Ioi_self)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii
  have hle : ∫ t in a..b, 1 / (t * Real.log t) ≤ ∫ t in Ioi a, 1 / (t * Real.log t) := by
    rw [intervalIntegral.integral_of_le hb_gt.le]
    refine setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
      Ioc_subset_Ioi_self.eventuallySubset
    have ht1 : 1 < t := ha.trans ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    exact div_nonneg zero_le_one (mul_pos ht0 hlogt).le
  linarith

/-- Non-integrability of `1 / scaleLambda c t = log t / t ^ c` on `(a, ∞)` for any `c ≤ 1`
and `a : ℝ`. -/
theorem not_integrableOn_inv_scaleLambda_Ioi {c : ℝ} (hc : c ≤ 1) (a : ℝ) :
    ¬ IntegrableOn (fun t : ℝ ↦ 1 / scaleLambda c t) (Ioi a) volume := by
  intro hint
  set b : ℝ := max a (Real.exp 1)
  have hsub : IntegrableOn (fun t : ℝ ↦ 1 / scaleLambda c t) (Ioi b) volume :=
    hint.mono_set (Ioi_subset_Ioi (le_max_left a _))
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi b) volume := by
    refine hsub.mono' (measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hbt : b < t := mem_Ioi.mp ht
    have hexp : Real.exp 1 < t := (le_max_right a _).trans_lt hbt
    have ht1 : 1 < t :=
      (by linarith [Real.add_one_lt_exp (one_ne_zero)] : (1 : ℝ) < Real.exp 1).trans hexp
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog1 : 1 ≤ Real.log t := by
      have := Real.log_lt_log (Real.exp_pos 1) hexp
      rw [Real.log_exp] at this; exact this.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), scaleLambda_def, one_div_div,
      Real.rpow_neg_one]
    have hpc : t ^ c ≤ t := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1.le hc
    calc t⁻¹ = 1 / t := (one_div t).symm
      _ ≤ Real.log t / t ^ c := div_le_div₀ (by positivity) hlog1 (Real.rpow_pos_of_pos ht0 c) hpc
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := b) (le_refl (-1)) hpow

/-- Non-integrability of `(log t)² / t` on `(a, ∞)` for any `a : ℝ`. -/
theorem not_integrableOn_log_sq_div_id_Ioi (a : ℝ) :
    ¬ IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ 2 / t) (Ioi a) volume := by
  intro hint
  set b : ℝ := max a (Real.exp 1)
  have hsub : IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ 2 / t) (Ioi b) volume :=
    hint.mono_set (Ioi_subset_Ioi (le_max_left a _))
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi b) volume := by
    refine hsub.mono' (measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hexp : Real.exp 1 < t := (le_max_right a _).trans_lt (mem_Ioi.mp ht)
    have ht0 : 0 < t := (Real.exp_pos 1).trans hexp
    have hlog1 : 1 ≤ Real.log t := by
      have := Real.log_lt_log (Real.exp_pos 1) hexp
      rw [Real.log_exp] at this; exact this.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_neg_one]
    calc t⁻¹ = 1 / t := (one_div t).symm
      _ ≤ (Real.log t) ^ 2 / t := by
          gcongr; nlinarith
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := b) (le_refl (-1)) hpow

/-- `Filter.liminf` vanishing criterion from weighted tail non-integrability:
if `f ≥ 0` eventually, `w ≥ 0` is `AEStronglyMeasurable` on `(a, ∞)`, `w` is non-integrable
on every tail `(b, ∞)` (`a ≤ b`), and `∫_{Ioi a} w * f < ∞`, then `f` is cobounded under `(· ≥ ·)`
along `atTop` (excluding `Real.sSup_univ = 0` blow-up to `+∞`) and `liminf_{t → ∞} f t = 0`. -/
theorem liminf_eq_zero_of_not_integrableOn {f w : ℝ → ℝ} {a : ℝ}
    (hf_nonneg : ∀ᶠ t in atTop, 0 ≤ f t)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi a)))
    (hw_nonneg : ∀ t ∈ Ioi a, 0 ≤ w t)
    (hw_not : ∀ b, a ≤ b → ¬ IntegrableOn w (Ioi b) volume)
    (hwf_int : IntegrableOn (fun t ↦ w t * f t) (Ioi a) volume) :
    IsCoboundedUnder (· ≥ ·) atTop f ∧ liminf f atTop = 0 := by
  have hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ t in atTop, f t ≤ ε := by
    intro ε hε
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    obtain ⟨M, hM⟩ := eventually_atTop.mp hnot
    set b : ℝ := max a M
    have hwf_b : IntegrableOn (fun t ↦ w t * f t) (Ioi b) volume :=
      hwf_int.mono_set (Ioi_subset_Ioi (le_max_left a M))
    have hw_meas_b : AEStronglyMeasurable w (volume.restrict (Ioi b)) :=
      hw_meas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (le_max_left a M)) le_rfl)
    refine hw_not b (le_max_left a M) ((hwf_b.const_mul ε⁻¹).mono' hw_meas_b ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hbt : b < t := mem_Ioi.mp ht
    have hft : ε < f t := not_le.mp (hM t ((le_max_right a M).trans hbt.le))
    have hwt : 0 ≤ w t := hw_nonneg t ((le_max_left a M).trans_lt hbt)
    rw [Real.norm_of_nonneg hwt]
    calc w t = ε⁻¹ * (w t * ε) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * (w t * f t) := by gcongr
  have hcob : IsCoboundedUnder (· ≥ ·) atTop f :=
    IsCoboundedUnder.of_frequently_le (hfreq 1 one_pos)
  have hbd : IsBoundedUnder (· ≥ ·) atTop f := ⟨0, eventually_map.mpr hf_nonneg⟩
  have hge : 0 ≤ liminf f atTop := le_liminf_of_le hcob hf_nonneg
  refine ⟨hcob, le_antisymm ?_ hge⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  exact liminf_le_of_frequently_le (hfreq ε hε) hbd

/-- `Filter.liminf` vanishing criterion from frequent smallness (useful whenever a tail criterion
yields arbitrarily small values along a sequence `t_k → ∞`), including `IsCoboundedUnder (· ≥ ·)`
along `atTop` so `liminf f atTop = 0` never holds via `Real.sSup_univ = 0` blow-up. -/
theorem liminf_eq_zero_of_frequently_lt {f : ℝ → ℝ}
    (hf_nonneg : ∀ᶠ t in atTop, 0 ≤ f t)
    (hfreq : ∀ ε > 0, ∃ᶠ t in atTop, f t ≤ ε) :
    IsCoboundedUnder (· ≥ ·) atTop f ∧ liminf f atTop = 0 := by
  have hcob : IsCoboundedUnder (· ≥ ·) atTop f :=
    IsCoboundedUnder.of_frequently_le (hfreq 1 one_pos)
  have hge : 0 ≤ liminf f atTop := le_liminf_of_le hcob hf_nonneg
  refine ⟨hcob, le_antisymm ?_ hge⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  exact liminf_le_of_frequently_le (hfreq ε hε) ⟨0, eventually_map.mpr hf_nonneg⟩

/-! ### Benchmark evaluations and sharpness witnesses -/

/-- Exact evaluation of `helmholtzConv1D (expAbsWeight (· / 2)) 0 = 2 / 3`. -/
theorem helmholtzConv1D_expAbsWeight_two_zero :
    helmholtzConv1D (fun y ↦ expAbsWeight (y / 2)) 0 = 2 / 3 := by
  rw [helmholtzConv1D_expAbsWeight (by norm_num : (1 : ℝ) < 2)]
  simp only [zero_div, expAbsWeight_zero]
  norm_num

/-- Sharpness of `2 < L` in `helmholtzConv1D_sechSqWeight_le`: at `L = 1`, the bound with constant
`L / (L - 2) = -1` fails at `x = 0, a = 0`. -/
theorem not_helmholtzConv1D_sechSqWeight_le_one :
    ¬ (helmholtzConv1D (fun y ↦ sechSqWeight ((y - 0) / 1)) 0 ≤
      (1 / (1 - 2 : ℝ)) * sechSqWeight ((0 - 0) / 1)) := by
  have hpos : (1 / (1 + 2 : ℝ)) * sechSqWeight ((0 - 0) / 1) ≤
      helmholtzConv1D (fun y ↦ sechSqWeight ((y - 0) / 1)) 0 :=
    sechSqWeight_le_helmholtzConv1D one_pos 0 0
  simp only [sub_zero, zero_div, sechSqWeight_zero, mul_one] at hpos ⊢
  linarith

end RealLineHelmholtz
