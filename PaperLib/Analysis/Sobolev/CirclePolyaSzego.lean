/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.CircleRieszRearrangement
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Fractional Pólya–Szegő Inequality on the Circle

Combines the Baernstein–Taylor Riesz rearrangement inequality on $[-\pi, \pi]$ with the explicit
Fourier expansion of the periodic Helmholtz resolvent kernel and Balakrishnan subordination to
prove the fractional Pólya–Szegő inequality on the circle for all $0 < \alpha \le 2$, together
with a bundled symmetric decreasing rearrangement operator on
`TauCeti.CircleSobolev (α / 2) ℂ` for $1 < \alpha \le 2$. All results are proved unconditionally
under standard Lean axioms.

## Main declarations

* `MeasureTheory.periodicLiftComplex`, `MeasureTheory.periodicLiftComplex_coe`: lifts a continuous
  $2\pi$-periodic real function to `C(AddCircle (2 * π), ℂ)`.
* `MeasureTheory.fractionalPolyaSzego_circle_ennreal`: extended-real fractional Pólya–Szegő
  inequality $\sum_{n \in \mathbb{Z}} |n|^\alpha \|\widehat{f^\ast}_n\|^2 \le
  \sum_{n \in \mathbb{Z}} |n|^\alpha \|\hat{f}_n\|^2$ in `ℝ≥0∞` for $0 < \alpha \le 2$.
* `MeasureTheory.fractionalPolyaSzego_circle_tsum`: summability preservation and real-valued
  Fourier seminorm inequality for $0 < \alpha \le 2$.
* `MeasureTheory.symmRearrCircleSobolev`,
  `MeasureTheory.toContinuousMap_symmRearrCircleSobolev`,
  `MeasureTheory.tsum_norm_sq_coeff_symmRearrCircleSobolev`,
  `MeasureTheory.fractionalPolyaSzego_circleSobolev_le`: Sobolev-space wrapper on
  `TauCeti.CircleSobolev (α / 2) ℂ` for $1 < \alpha \le 2$.

## References

* Uyen Le, Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the
  periodic domain via Mittag-Leffler's function*, arXiv:2101.02269 (2021) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Real Set Topology
open scoped ENNReal

local instance instFactTwoPiPosPolyaSzegoLeaf : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

private theorem volume_Icc_neg_pi_pi :
    volume (Set.Icc (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
  rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul]

/-! ### Resolvent Subordination and Fractional Pólya–Szegő Inequality on the Circle -/

section FractionalPolyaSzego

/-- Lifts a continuous `2π`-periodic real-valued function on `ℝ` to a continuous complex-valued
function on `AddCircle (2 * π)`. -/
def periodicLiftComplex {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun z ↦ ((Function.Periodic.lift hper z : ℝ) : ℂ),
    Complex.continuous_ofReal.comp
      ((QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff).mpr hg)⟩

/-- Pointwise evaluation of `periodicLiftComplex` on a real representative. -/
@[simp]
theorem periodicLiftComplex_coe {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) (x : ℝ) :
    periodicLiftComplex hg hper (x : AddCircle (2 * Real.pi)) = (g x : ℂ) :=
  (rfl)

private theorem fourier_two_pi_coe_apply (n : ℤ) (x : ℝ) :
    @AddCircle.fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private theorem fourierCoeff_periodicLiftComplex {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) (n : ℤ) :
    AddCircle.fourierCoeff (periodicLiftComplex hg hper) n =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((∫ x in Set.Icc (-Real.pi) Real.pi, g x * Real.cos ((n : ℝ) * x) : ℝ) -
          Complex.I * (∫ x in Set.Icc (-Real.pi) Real.pi, g x * Real.sin ((n : ℝ) * x) : ℝ)) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral (periodicLiftComplex hg hper) n (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_eq : (∫ x in (-Real.pi)..Real.pi,
      @AddCircle.fourier (2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
        periodicLiftComplex hg hper (x : AddCircle (2 * Real.pi))) =
      ∫ x in Set.Icc (-Real.pi) Real.pi,
        (((g x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
          Complex.I * ((g x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [periodicLiftComplex_coe, fourier_two_pi_coe_apply (-n) x, smul_eq_mul]
    have hexp : Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ)) =
        (Real.cos ((n : ℝ) * x) : ℂ) - Complex.I * (Real.sin ((n : ℝ) * x) : ℂ) := by
      have harg : Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) =
          -(((((n : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_mul_I]
      have hinv : ((Real.cos ((n : ℝ) * x) : ℂ) +
          (Real.sin ((n : ℝ) * x) : ℂ) * Complex.I)⁻¹ =
          (Real.cos ((n : ℝ) * x) : ℂ) - Complex.I * (Real.sin ((n : ℝ) * x) : ℂ) := by
        apply inv_eq_of_mul_eq_one_right
        have hsc : (Real.cos ((n : ℝ) * x) : ℂ) ^ 2 + (Real.sin ((n : ℝ) * x) : ℂ) ^ 2 = 1 := by
          norm_cast; exact Real.cos_sq_add_sin_sq _
        linear_combination hsc - (Real.sin ((n : ℝ) * x) : ℂ) ^ 2 * Complex.I_sq
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hinv]
    rw [hexp]; push_cast; ring
  rw [hint_eq]
  have hc_int : IntegrableOn (fun x : ℝ ↦ ((g x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ))
      (Set.Icc (-Real.pi) Real.pi) :=
    (Complex.continuous_ofReal.comp (hg.mul (by fun_prop))).continuousOn.integrableOn_Icc
  have hs_int : IntegrableOn (fun x : ℝ ↦ Complex.I * ((g x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ))
      (Set.Icc (-Real.pi) Real.pi) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (hg.mul (by fun_prop))))
      |>.continuousOn.integrableOn_Icc
  rw [integral_sub hc_int hs_int, integral_const_mul, Complex.real_smul]
  have hc_eq : (∫ x in Set.Icc (-Real.pi) Real.pi,
      ((g x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ)) =
      ((∫ x in Set.Icc (-Real.pi) Real.pi, g x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) :=
    integral_ofReal
  have hs_eq : (∫ x in Set.Icc (-Real.pi) Real.pi,
      ((g x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) =
      ((∫ x in Set.Icc (-Real.pi) Real.pi, g x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hc_eq, hs_eq]

private theorem norm_sq_fourierCoeff_periodicLiftComplex {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) (n : ℤ) :
    (2 * Real.pi) ^ 2 * ‖AddCircle.fourierCoeff (periodicLiftComplex hg hper) n‖ ^ 2 =
      (∫ x in Set.Icc (-Real.pi) Real.pi, g x * Real.cos ((n : ℝ) * x)) ^ 2 +
        (∫ x in Set.Icc (-Real.pi) Real.pi, g x * Real.sin ((n : ℝ) * x)) ^ 2 := by
  rw [fourierCoeff_periodicLiftComplex hg hper n, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi)),
    mul_pow (1 / (2 * Real.pi))]
  set A : ℝ := ∫ x in Set.Icc (-Real.pi) Real.pi, g x * Real.cos ((n : ℝ) * x)
  set B : ℝ := ∫ x in Set.Icc (-Real.pi) Real.pi, g x * Real.sin ((n : ℝ) * x)
  have hnorm : ‖(A : ℂ) - Complex.I * (B : ℂ)‖ ^ 2 = A ^ 2 + B ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
      Complex.mul_im, one_mul, zero_sub]
    ring
  rw [hnorm]
  field_simp [Real.pi_ne_zero]

private theorem hasSum_sq_fourierCoeff_periodicLiftComplex {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    HasSum (fun n : ℤ ↦ ‖AddCircle.fourierCoeff (periodicLiftComplex hg hper) n‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ x in Set.Icc (-Real.pi) Real.pi, (g x) ^ 2) := by
  set G := periodicLiftComplex hg hper
  have hL2 := AddCircle.hasSum_sq_fourierCoeff
    (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G)
  simp_rw [AddCircle.fourierCoeff_toLp] at hL2
  convert hL2 using 1
  have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun z : AddCircle (2 * Real.pi) ↦ ‖G z‖ ^ 2)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, AddCircle.volume_eq_smul_haarAddCircle,
    integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul] at hpre
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint : (∫ x in (-Real.pi)..Real.pi, ‖G (x : AddCircle (2 * Real.pi))‖ ^ 2) =
      ∫ x in Set.Icc (-Real.pi) Real.pi, (g x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [periodicLiftComplex_coe, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hint, hpre]
  have hae : (∫ x : AddCircle (2 * Real.pi), ‖G x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ t : AddCircle (2 * Real.pi),
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G) t‖ ^ 2
        ∂AddCircle.haarAddCircle :=
    (integral_congr_ae
      ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle G).fun_comp
        (fun w : ℂ ↦ ‖w‖ ^ 2))).symm
  rw [← hae]
  field_simp [Real.pi_ne_zero]

private def resolventKernel (c x : ℝ) : ℝ :=
  Real.cosh (Real.sqrt c * (Real.pi - Real.arccos (Real.cos x))) /
    (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))

private theorem resolventKernel_continuous (c : ℝ) : Continuous (resolventKernel c) := by
  unfold resolventKernel
  fun_prop

private theorem resolventKernel_periodic (c : ℝ) :
    Function.Periodic (resolventKernel c) (2 * Real.pi) := by
  intro x
  simp only [resolventKernel, Real.cos_add_two_pi]

private theorem resolventKernel_even (c x : ℝ) :
    resolventKernel c (-x) = resolventKernel c x := by
  simp only [resolventKernel, Real.cos_neg]

private theorem cosh_le_cosh_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.cosh u ≤ Real.cosh v := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hdiff : Real.exp v + Real.exp (-v) - (Real.exp u + Real.exp (-u)) =
      (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) := by
    have h1 : Real.exp v * Real.exp (-(u + v)) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp u * Real.exp (-(u + v)) = Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have he1 : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr huv
  have he2 : Real.exp (-(u + v)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod : 0 ≤ (Real.exp v - Real.exp u) * (1 - Real.exp (-(u + v))) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private theorem resolventKernel_antitoneOn {c : ℝ} (hc : 0 < c) :
    AntitoneOn (resolventKernel c) (Set.Icc 0 Real.pi) := by
  intro x hx y hy hxy
  unfold resolventKernel
  rw [Real.arccos_cos hx.1 hx.2, Real.arccos_cos hy.1 hy.2]
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hden : 0 < 2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi) :=
    mul_pos (by positivity) (Real.sinh_pos_iff.mpr (mul_pos hsc Real.pi_pos))
  refine div_le_div_of_nonneg_right ?_ hden.le
  exact cosh_le_cosh_of_nonneg (mul_nonneg hsc.le (by linarith [hy.2]))
    (mul_le_mul_of_nonneg_left (by linarith) hsc.le)

private theorem integral_cosh_pi_sub_mul_cos {ω : ℝ} (hω : 0 < ω) (n : ℤ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cosh (ω * (Real.pi - x)) * Real.cos ((n : ℝ) * x)) =
      ω * Real.sinh (ω * Real.pi) / (ω ^ 2 + (n : ℝ) ^ 2) := by
  have hden : ω ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦
    (-ω * Real.sinh (ω * (Real.pi - x)) * Real.cos ((n : ℝ) * x) +
      (n : ℝ) * Real.cosh (ω * (Real.pi - x)) * Real.sin ((n : ℝ) * x)) /
      (ω ^ 2 + (n : ℝ) ^ 2)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (Real.cosh (ω * (Real.pi - x)) * Real.cos ((n : ℝ) * x)) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ ω * (Real.pi - t)) (-ω) x := by
      simpa using ((hasDerivAt_const x Real.pi).sub (hasDerivAt_id x)).const_mul ω
    have hd2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    have hnum := (((hd1.sinh.const_mul (-ω)).mul hd2.cos).add
      ((hd1.cosh.const_mul (n : ℝ)).mul hd2.sin)).div_const (ω ^ 2 + (n : ℝ) ^ 2)
    refine hnum.congr_deriv ?_
    field_simp [hden]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
  dsimp only [F]
  rw [sub_self, mul_zero, Real.sinh_zero, Real.cosh_zero, mul_zero, zero_mul,
    Real.sin_int_mul_pi n, mul_zero, add_zero, sub_zero, mul_zero, Real.cos_zero, Real.sin_zero]
  ring

private theorem fourierCoeff_resolventKernel {c : ℝ} (hc : 0 < c) (n : ℤ) :
    AddCircle.fourierCoeff (periodicLiftComplex (resolventKernel_continuous c)
      (resolventKernel_periodic c)) n =
      (((2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ : ℝ) : ℂ) := by
  rw [fourierCoeff_periodicLiftComplex (resolventKernel_continuous c)
    (resolventKernel_periodic c) n]
  have hsin_zero : ∫ x in Set.Icc (-Real.pi) Real.pi,
      resolventKernel c x * Real.sin ((n : ℝ) * x) = 0 := by
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hodd : ∀ x : ℝ,
        resolventKernel c (-x) * Real.sin ((n : ℝ) * (-x)) =
          -(resolventKernel c x * Real.sin ((n : ℝ) * x)) := by
      intro x
      rw [resolventKernel_even, mul_neg, Real.sin_neg, mul_neg]
    have h1 := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ resolventKernel c x * Real.sin ((n : ℝ) * x)) (a := -Real.pi) (b := Real.pi)
    rw [neg_neg] at h1
    have h2 : (∫ x in (-Real.pi)..Real.pi,
        resolventKernel c (-x) * Real.sin ((n : ℝ) * (-x))) =
        -(∫ x in (-Real.pi)..Real.pi, resolventKernel c x * Real.sin ((n : ℝ) * x)) := by
      simp_rw [hodd]; exact intervalIntegral.integral_neg
    linarith
  have hcos_val : ∫ x in Set.Icc (-Real.pi) Real.pi,
      resolventKernel c x * Real.cos ((n : ℝ) * x) = (c + (n : ℝ) ^ 2)⁻¹ := by
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hcont_rc : Continuous fun x : ℝ ↦ resolventKernel c x * Real.cos ((n : ℝ) * x) :=
      (resolventKernel_continuous c).mul (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        (hcont_rc.intervalIntegrable (-Real.pi) 0)
        (hcont_rc.intervalIntegrable 0 Real.pi)]
    have hleft : (∫ x in (-Real.pi)..0, resolventKernel c x * Real.cos ((n : ℝ) * x)) =
        ∫ x in (0 : ℝ)..Real.pi, resolventKernel c x * Real.cos ((n : ℝ) * x) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun x : ℝ ↦ resolventKernel c x * Real.cos ((n : ℝ) * x)) (a := 0) (b := Real.pi)
      rw [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [resolventKernel_even, mul_neg, Real.cos_neg]
    rw [hleft, ← two_mul]
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hsh : Real.sinh (Real.sqrt c * Real.pi) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos hsc Real.pi_pos)).ne'
    have hcongr : (∫ x in (0 : ℝ)..Real.pi, resolventKernel c x * Real.cos ((n : ℝ) * x)) =
        (2 * Real.sqrt c * Real.sinh (Real.sqrt c * Real.pi))⁻¹ *
          ∫ x in (0 : ℝ)..Real.pi,
            Real.cosh (Real.sqrt c * (Real.pi - x)) * Real.cos ((n : ℝ) * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      unfold resolventKernel
      rw [Real.arccos_cos hx.1 hx.2]
      ring
    rw [hcongr, integral_cosh_pi_sub_mul_cos hsc n, Real.sq_sqrt hc.le]
    have hc_den : c + (n : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hsc.ne', hsh, hc_den]
  rw [hsin_zero, hcos_val]
  push_cast
  simp only [mul_zero, sub_zero]
  field_simp [Real.pi_ne_zero]

private theorem summable_inv_two_pi_add_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ ↦ (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ := by
  have h1 : Summable fun n : ℕ ↦ (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ := by
    rw [← summable_nat_add_iff 1]
    have hp : Summable fun n : ℕ ↦ (2 * Real.pi)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left
        (2 * Real.pi)⁻¹
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    calc (2 * Real.pi * (c + ((n + 1 : ℕ) : ℝ) ^ 2))⁻¹
        ≤ (2 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
      _ = (2 * Real.pi)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := mul_inv _ _
  refine Summable.of_nat_of_neg h1 ?_
  refine h1.congr fun n ↦ ?_
  simp

private theorem hasSum_resolventKernel {c : ℝ} (hc : 0 < c) (z : ℝ) :
    HasSum (fun n : ℤ ↦ (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * Real.cos ((n : ℝ) * z))
      (resolventKernel c z) := by
  set K := periodicLiftComplex (resolventKernel_continuous c) (resolventKernel_periodic c)
  have hsum_coeff : Summable (AddCircle.fourierCoeff K) := by
    refine Summable.of_norm ?_
    refine (summable_inv_two_pi_add_sq hc).congr fun n ↦ ?_
    rw [fourierCoeff_resolventKernel hc n, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hpt := AddCircle.hasSum_fourier_series_apply_of_summable hsum_coeff
    (z : AddCircle (2 * Real.pi))
  have hre := Complex.reCLM.hasSum hpt
  have hterm_eq : (fun n : ℤ ↦
      Complex.reCLM (AddCircle.fourierCoeff K n • @AddCircle.fourier (2 * Real.pi) n
          (z : AddCircle (2 * Real.pi)))) =
      fun n : ℤ ↦ (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * Real.cos ((n : ℝ) * z) := by
    ext n
    simp only [Complex.reCLM_apply, smul_eq_mul]
    rw [fourierCoeff_resolventKernel hc n, fourier_two_pi_coe_apply n z]
    have hexp_re : (Complex.exp (Complex.I * (n : ℂ) * (z : ℂ))).re = Real.cos ((n : ℝ) * z) := by
      have harg : Complex.I * (n : ℂ) * (z : ℂ) = ((((n : ℝ) * z : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hexp_re]
  rw [hterm_eq] at hre
  simpa [K] using hre

private theorem double_integral_resolventKernel {c : ℝ} (hc : 0 < c)
    {g : ℝ → ℝ} (hg : Continuous g) (hper : Function.Periodic g (2 * Real.pi)) :
    (∫ x in Set.Icc (-Real.pi) Real.pi, ∫ y in Set.Icc (-Real.pi) Real.pi,
      g x * g y * resolventKernel c (x - y)) =
      2 * Real.pi * ∑' n : ℤ,
        ‖AddCircle.fourierCoeff (periodicLiftComplex hg hper) n‖ ^ 2 / (c + (n : ℝ) ^ 2) := by
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi) |>.image
    (continuous_abs.comp hg)).bddAbove
  set B := max 1 Mg
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_le : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, |g x| ≤ B := fun x hx ↦
    (hMg ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  let μ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have hinner : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      (∫ y in Set.Icc (-Real.pi) Real.pi, g x * g y * resolventKernel c (x - y)) =
        ∑' n : ℤ, (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ *
          (g x * Real.cos ((n : ℝ) * x) *
              (∫ y in Set.Icc (-Real.pi) Real.pi, g y * Real.cos ((n : ℝ) * y)) +
            g x * Real.sin ((n : ℝ) * x) *
              (∫ y in Set.Icc (-Real.pi) Real.pi, g y * Real.sin ((n : ℝ) * y))) := by
    intro x hx
    let Fn : ℤ → ℝ → ℝ := fun n y ↦
      (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * (g x * g y * Real.cos ((n : ℝ) * (x - y)))
    have hFn_int : ∀ n : ℤ, Integrable (Fn n) μ := fun n ↦
      (by dsimp only [Fn]; fun_prop : Continuous (Fn n)).continuousOn.integrableOn_Icc
    have hFn_norm : Summable fun n : ℤ ↦ ∫ y, ‖Fn n y‖ ∂μ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) ((summable_inv_two_pi_add_sq hc).mul_right (B ^ 2 * (2 * Real.pi)))
      have hbd : ∀ y ∈ Set.Icc (-Real.pi) Real.pi,
          ‖Fn n y‖ ≤ (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * B ^ 2 := by
        intro y hy
        dsimp only [Fn]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), abs_mul, abs_mul]
        calc (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ *
              (|g x| * |g y| * |Real.cos ((n : ℝ) * (x - y))|)
            ≤ (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * (B * B * 1) := by
              gcongr
              · exact hg_le x hx
              · exact hg_le y hy
              · exact Real.abs_cos_le_one _
          _ = (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * B ^ 2 := by ring
      have hbd_norm : ∀ y ∈ Set.Icc (-Real.pi) Real.pi,
          ‖‖Fn n y‖‖ ≤ (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * B ^ 2 :=
        fun y hy ↦ by rw [norm_norm]; exact hbd y hy
      have hn := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (s := Set.Icc (-Real.pi) Real.pi)
        (C := (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * B ^ 2)
        (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_lt_top) hbd_norm
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        MeasureTheory.measureReal_def, volume_Icc_neg_pi_pi,
        ENNReal.toReal_ofReal Real.two_pi_pos.le] at hn
      dsimp only [μ]
      linarith
    have hsum_int := (hasSum_integral_of_summable_integral_norm hFn_int hFn_norm).tsum_eq
    have hpt_sum : ∀ y : ℝ, (∑' n : ℤ, Fn n y) = g x * g y * resolventKernel c (x - y) := by
      intro y
      have h1 := (hasSum_resolventKernel hc (x - y)).mul_left (g x * g y)
      refine (h1.congr_fun fun n ↦ ?_).tsum_eq
      dsimp only [Fn]; ring
    simp_rw [hpt_sum] at hsum_int
    rw [← hsum_int]
    congr 1; ext n
    have hrew : Fn n = fun y ↦ (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ *
        ((g x * Real.cos ((n : ℝ) * x)) * (g y * Real.cos ((n : ℝ) * y)) +
          (g x * Real.sin ((n : ℝ) * x)) * (g y * Real.sin ((n : ℝ) * y))) := by
      ext y; dsimp only [Fn]
      rw [show (n : ℝ) * (x - y) = (n : ℝ) * x - (n : ℝ) * y by ring, Real.cos_sub]
      ring
    rw [hrew, integral_const_mul]
    congr 1
    have hc1 : Integrable (fun y : ℝ ↦ (g x * Real.cos ((n : ℝ) * x)) *
        (g y * Real.cos ((n : ℝ) * y))) μ :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_Icc
    have hs1 : Integrable (fun y : ℝ ↦ (g x * Real.sin ((n : ℝ) * x)) *
        (g y * Real.sin ((n : ℝ) * y))) μ :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_Icc
    rw [integral_add hc1 hs1, integral_const_mul, integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Icc hinner]
  let Gn : ℤ → ℝ → ℝ := fun n x ↦
    (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ *
      (g x * Real.cos ((n : ℝ) * x) *
          (∫ y in Set.Icc (-Real.pi) Real.pi, g y * Real.cos ((n : ℝ) * y)) +
        g x * Real.sin ((n : ℝ) * x) *
          (∫ y in Set.Icc (-Real.pi) Real.pi, g y * Real.sin ((n : ℝ) * y)))
  have hGn_int : ∀ n : ℤ, Integrable (Gn n) μ := fun n ↦
    (by dsimp only [Gn]; fun_prop : Continuous (Gn n)).continuousOn.integrableOn_Icc
  have hGn_norm : Summable fun n : ℤ ↦ ∫ x, ‖Gn n x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_)
      ((summable_inv_two_pi_add_sq hc).mul_right (2 * B ^ 2 * (2 * Real.pi) ^ 2))
    have hcos_le : |∫ y in Set.Icc (-Real.pi) Real.pi, g y * Real.cos ((n : ℝ) * y)| ≤
        B * (2 * Real.pi) := by
      have h := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (s := Set.Icc (-Real.pi) Real.pi) (C := B)
        (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_lt_top)
        (fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |g y| * |Real.cos ((n : ℝ) * y)| ≤ B * 1 :=
                mul_le_mul (hg_le y hy) (Real.abs_cos_le_one _) (abs_nonneg _) hB_pos.le
            _ = B := mul_one B)
      rwa [Real.norm_eq_abs, MeasureTheory.measureReal_def, volume_Icc_neg_pi_pi,
        ENNReal.toReal_ofReal Real.two_pi_pos.le] at h
    have hsin_le : |∫ y in Set.Icc (-Real.pi) Real.pi, g y * Real.sin ((n : ℝ) * y)| ≤
        B * (2 * Real.pi) := by
      have h := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (s := Set.Icc (-Real.pi) Real.pi) (C := B)
        (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_lt_top)
        (fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |g y| * |Real.sin ((n : ℝ) * y)| ≤ B * 1 :=
                mul_le_mul (hg_le y hy) (Real.abs_sin_le_one _) (abs_nonneg _) hB_pos.le
            _ = B := mul_one B)
      rwa [Real.norm_eq_abs, MeasureTheory.measureReal_def, volume_Icc_neg_pi_pi,
        ENNReal.toReal_ofReal Real.two_pi_pos.le] at h
    have hpt_bd : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
        ‖Gn n x‖ ≤ (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * (2 * B ^ 2 * (2 * Real.pi)) := by
      intro x hx
      dsimp only [Gn]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h1 : |g x| * |Real.cos ((n : ℝ) * x)| ≤ B := by
        calc |g x| * |Real.cos ((n : ℝ) * x)| ≤ B * 1 :=
              mul_le_mul (hg_le x hx) (Real.abs_cos_le_one _) (abs_nonneg _) hB_pos.le
          _ = B := mul_one B
      have h2 : |g x| * |Real.sin ((n : ℝ) * x)| ≤ B := by
        calc |g x| * |Real.sin ((n : ℝ) * x)| ≤ B * 1 :=
              mul_le_mul (hg_le x hx) (Real.abs_sin_le_one _) (abs_nonneg _) hB_pos.le
          _ = B := mul_one B
      nlinarith [abs_nonneg (∫ y in Set.Icc (-Real.pi) Real.pi, g y * Real.cos ((n : ℝ) * y)),
        abs_nonneg (∫ y in Set.Icc (-Real.pi) Real.pi, g y * Real.sin ((n : ℝ) * y))]
    have hpt_bd_norm : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
        ‖‖Gn n x‖‖ ≤ (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * (2 * B ^ 2 * (2 * Real.pi)) :=
      fun x hx ↦ by rw [norm_norm]; exact hpt_bd x hx
    have hn := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (s := Set.Icc (-Real.pi) Real.pi)
      (C := (2 * Real.pi * (c + (n : ℝ) ^ 2))⁻¹ * (2 * B ^ 2 * (2 * Real.pi)))
      (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_lt_top) hpt_bd_norm
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      MeasureTheory.measureReal_def, volume_Icc_neg_pi_pi,
      ENNReal.toReal_ofReal Real.two_pi_pos.le] at hn
    dsimp only [μ]
    linarith
  rw [← (hasSum_integral_of_summable_integral_norm hGn_int hGn_norm).tsum_eq, ← tsum_mul_left]
  congr 1; ext n
  dsimp only [Gn]
  rw [integral_const_mul]
  have hc2 : Integrable (fun x : ℝ ↦ g x * Real.cos ((n : ℝ) * x) *
      (∫ y in Set.Icc (-Real.pi) Real.pi, g y * Real.cos ((n : ℝ) * y))) μ :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_Icc
  have hs2 : Integrable (fun x : ℝ ↦ g x * Real.sin ((n : ℝ) * x) *
      (∫ y in Set.Icc (-Real.pi) Real.pi, g y * Real.sin ((n : ℝ) * y))) μ :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_Icc
  rw [integral_add hc2 hs2, integral_mul_const, integral_mul_const]
  have hsq := norm_sq_fourierCoeff_periodicLiftComplex hg hper n
  have hc_den : c + (n : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hc_den] at hsq ⊢
  linarith

private theorem tsum_resolvent_deficit_le {c : ℝ} (hc : 0 < c)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f (2 * Real.pi)) :
    (∑' n : ℤ, ENNReal.ofReal ((c * (n : ℝ) ^ 2 / (c + (n : ℝ) ^ 2)) *
      ‖AddCircle.fourierCoeff (periodicLiftComplex (periodicSymmRearr_continuous hf)
        (periodicSymmRearr_periodic f)) n‖ ^ 2)) ≤
      ∑' n : ℤ, ENNReal.ofReal ((c * (n : ℝ) ^ 2 / (c + (n : ℝ) ^ 2)) *
        ‖AddCircle.fourierCoeff (periodicLiftComplex hf hper) n‖ ^ 2) := by
  set F := periodicLiftComplex hf hper
  set Fs := periodicLiftComplex (periodicSymmRearr_continuous hf) (periodicSymmRearr_periodic f)
  have hriesz := integral_riesz_periodicSymmRearr_le hf hper
    (resolventKernel_continuous c) (resolventKernel_periodic c)
    (resolventKernel_even c) (resolventKernel_antitoneOn hc)
  rw [double_integral_resolventKernel hc hf hper,
    double_integral_resolventKernel hc (periodicSymmRearr_continuous hf)
      (periodicSymmRearr_periodic f)] at hriesz
  have hriesz' : (∑' n : ℤ, ‖AddCircle.fourierCoeff F n‖ ^ 2 / (c + (n : ℝ) ^ 2)) ≤
      ∑' n : ℤ, ‖AddCircle.fourierCoeff Fs n‖ ^ 2 / (c + (n : ℝ) ^ 2) :=
    le_of_mul_le_mul_left hriesz Real.two_pi_pos
  have hp_F := hasSum_sq_fourierCoeff_periodicLiftComplex hf hper
  have hp_Fs := hasSum_sq_fourierCoeff_periodicLiftComplex
    (periodicSymmRearr_continuous hf) (periodicSymmRearr_periodic f)
  have hL2_eq : (∑' n : ℤ, ‖AddCircle.fourierCoeff Fs n‖ ^ 2) =
      ∑' n : ℤ, ‖AddCircle.fourierCoeff F n‖ ^ 2 := by
    rw [hp_Fs.tsum_eq, hp_F.tsum_eq, integral_sq_periodicSymmRearr hf]
  have hsum_div : ∀ (H : C(AddCircle (2 * Real.pi), ℂ)),
      Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff H n‖ ^ 2) →
      Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff H n‖ ^ 2 / (c + (n : ℝ) ^ 2)) := by
    intro H hH
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hH.mul_right c⁻¹)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hc (by linarith [sq_nonneg (n : ℝ)])) (sq_nonneg _)
  have hident : ∀ (H : C(AddCircle (2 * Real.pi), ℂ)),
      Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff H n‖ ^ 2) →
      (∑' n : ℤ, (c * (n : ℝ) ^ 2 / (c + (n : ℝ) ^ 2)) * ‖AddCircle.fourierCoeff H n‖ ^ 2) =
        c * (∑' n : ℤ, ‖AddCircle.fourierCoeff H n‖ ^ 2) -
          c ^ 2 * (∑' n : ℤ, ‖AddCircle.fourierCoeff H n‖ ^ 2 / (c + (n : ℝ) ^ 2)) := by
    intro H hH
    have hs1 : Summable (fun n : ℤ ↦ c * ‖AddCircle.fourierCoeff H n‖ ^ 2) := hH.mul_left c
    have hs2 : Summable (fun n : ℤ ↦ c ^ 2 * (‖AddCircle.fourierCoeff H n‖ ^ 2 / (c +
        (n : ℝ) ^ 2))) :=
      (hsum_div H hH).mul_left (c ^ 2)
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_sub hs2]
    congr 1; ext n
    have hc_den : c + (n : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hc_den]; ring
  have hsum_def : ∀ (H : C(AddCircle (2 * Real.pi), ℂ)),
      Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff H n‖ ^ 2) →
      Summable (fun n : ℤ ↦ (c * (n : ℝ) ^ 2 / (c +
          (n : ℝ) ^ 2)) * ‖AddCircle.fourierCoeff H n‖ ^ 2) := by
    intro H hH
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hH.mul_left c)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hc.le]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_def Fs hp_Fs.summable),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_def F hp_F.summable)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hident Fs hp_Fs.summable, hident F hp_F.summable, hL2_eq]
  nlinarith [sq_pos_of_pos hc]

private theorem balakrishnan_const_pos_and_integrable {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IntegrableOn (fun u : ℝ ↦ u ^ (θ - 1) / (u + 1)) (Set.Ioi 0) ∧
      0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) / (u + 1) := by
  have hint1 : IntegrableOn (fun u : ℝ ↦ u ^ (θ - 1) / (u + 1)) (Set.Ioc 0 1) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (θ - 1)) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
    refine hdom.mono' (ContinuousOn.aestronglyMeasurable
      (ContinuousOn.div (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl hu.1.ne')
        (by fun_prop) fun u hu ↦ by linarith [hu.1]) measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_pos_of_pos hu.1 _).le (by linarith [hu.1]))]
    exact div_le_self (Real.rpow_pos_of_pos hu.1 _).le (by linarith [hu.1])
  have hint2 : IntegrableOn (fun u : ℝ ↦ u ^ (θ - 1) / (u + 1)) (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ (θ - 2)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' (ContinuousOn.aestronglyMeasurable
      (ContinuousOn.div (ContinuousOn.rpow_const continuousOn_id
        fun u hu ↦ Or.inl (by linarith [mem_Ioi.mp hu]))
        (by fun_prop) fun u hu ↦ by linarith [mem_Ioi.mp hu]) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := mem_Ioi.mp hu
    have hu0 : 0 < u := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_pos_of_pos hu0 _).le (by linarith))]
    calc u ^ (θ - 1) / (u + 1) ≤ u ^ (θ - 1) / u :=
          div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hu0 _).le hu0 (by linarith)
      _ = u ^ (θ - 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hu0]
          congr 1; ring
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (θ - 1) / (u + 1)) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint1.union hint2
  refine ⟨hint, ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      div_nonneg (Real.rpow_pos_of_pos (mem_Ioi.mp hu) _).le (by linarith [mem_Ioi.mp hu])) hint]
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆
      Function.support (fun u : ℝ ↦ u ^ (θ - 1) / (u + 1)) ∩ Set.Ioi 0 := by
    intro u hu
    refine ⟨?_, Set.mem_Ioi.mpr (by linarith [hu.1])⟩
    rw [Function.mem_support]
    exact div_ne_zero (Real.rpow_pos_of_pos (by linarith [hu.1]) _).ne' (by linarith [hu.1])
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

private theorem lintegral_resolvent_eq_rpow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (n : ℤ)
    (w : ℝ) (hw : 0 ≤ w) :
    (∫⁻ c in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (c ^ (θ - 2) * ((c * (n : ℝ) ^ 2 / (c + (n : ℝ) ^ 2)) * w))) =
      ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) / (u + 1)) *
        ENNReal.ofReal (|(n : ℝ)| ^ (2 * θ) * w) := by
  by_cases hn : n = 0
  · subst hn
    simp [Real.zero_rpow (mul_pos two_pos hθ0).ne']
  · obtain ⟨hint_u, hpos_u⟩ := balakrishnan_const_pos_and_integrable hθ0 hθ1
    set m : ℝ := (n : ℝ) ^ 2
    have hm_pos : 0 < m := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
    have hfun_eq : ∀ c ∈ Set.Ioi (0 : ℝ),
        c ^ (θ - 2) * ((c * m / (c + m)) * w) =
          (m ^ (θ - 1) * w) * ((c / m) ^ (θ - 1) / (c / m + 1)) := by
      intro c hc
      have hc0 : 0 < c := mem_Ioi.mp hc
      rw [Real.div_rpow hc0.le hm_pos.le]
      have hpow : c ^ (θ - 2) * c = c ^ (θ - 1) := by
        calc c ^ (θ - 2) * c = c ^ (θ - 2) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = c ^ (θ - 1) := by rw [← Real.rpow_add hc0]; congr 1; ring
      have hm_div : m ^ (θ - 1) / m ^ (θ - 1) = 1 :=
        div_self (Real.rpow_pos_of_pos hm_pos _).ne'
      have hc_add : c / m + 1 = (c + m) / m := by field_simp [hm_pos.ne']
      rw [hc_add]
      calc c ^ (θ - 2) * (c * m / (c + m) * w)
          = (c ^ (θ - 2) * c) * m * w / (c + m) := by ring
        _ = c ^ (θ - 1) * m * w / (c + m) := by rw [hpow]
        _ = (m ^ (θ - 1) * w) * (c ^ (θ - 1) / m ^ (θ - 1) / ((c + m) / m)) := by
            field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hm_pos (θ - 1)).ne',
              (by positivity : c + m ≠ 0)]
    have hsc_int : IntegrableOn
        (fun c : ℝ ↦ (c / m) ^ (θ - 1) / (c / m + 1)) (Set.Ioi 0) := by
      have := (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ u ^ (θ - 1) / (u + 1)) 0 (inv_pos.mpr hm_pos)).mpr (by simpa using hint_u)
      refine this.congr_fun (fun c _ ↦ ?_) measurableSet_Ioi
      simp [div_eq_inv_mul]
    have hint_c : IntegrableOn
        (fun c : ℝ ↦ c ^ (θ - 2) * ((c * m / (c + m)) * w)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hsc_int.const_mul (m ^ (θ - 1) * w))
        (fun c hc ↦ (hfun_eq c hc).symm) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint_c
      (ae_restrict_of_forall_mem measurableSet_Ioi fun c hc ↦ by
        have hc0 : 0 < c := mem_Ioi.mp hc
        positivity)]
    have hval : (∫ c in Set.Ioi (0 : ℝ), c ^ (θ - 2) * ((c * m / (c + m)) * w)) =
        (∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) / (u + 1)) * (|(n : ℝ)| ^ (2 * θ) * w) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hfun_eq, integral_const_mul]
      have hsub : (∫ c in Set.Ioi (0 : ℝ), (c / m) ^ (θ - 1) / (c / m + 1)) =
          m * ∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) / (u + 1) := by
        have hcomp := integral_comp_mul_left_Ioi
          (fun u : ℝ ↦ u ^ (θ - 1) / (u + 1)) 0 (inv_pos.mpr hm_pos)
        simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
        refine Eq.trans ?_ hcomp
        refine setIntegral_congr_fun measurableSet_Ioi fun c _ ↦ ?_
        simp [div_eq_inv_mul]
      rw [hsub]
      have hm_pow : m ^ (θ - 1) * m = |(n : ℝ)| ^ (2 * θ) := by
        have h1 : m ^ (θ - 1) * m = m ^ θ := by
          calc m ^ (θ - 1) * m = m ^ (θ - 1) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = m ^ θ := by rw [← Real.rpow_add hm_pos]; congr 1; ring
        rw [h1]
        dsimp only [m]
        rw [← sq_abs (n : ℝ), ← Real.rpow_natCast |(n : ℝ)| 2,
          ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
      calc m ^ (θ - 1) * w * (m * ∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) / (u + 1))
          = (∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) / (u + 1)) * ((m ^ (θ - 1) * m) * w) := by ring
        _ = _ := by rw [hm_pow]
    rw [hval, ENNReal.ofReal_mul hpos_u.le]

/-- **Extended-real fractional Pólya–Szegő inequality on the circle**: for $0 < \alpha \le 2$ and
any continuous $2\pi$-periodic real-valued function $f$, periodic symmetric decreasing
rearrangement does not increase the fractional Dirichlet energy
$\sum_{n \in \mathbb{Z}} |n|^\alpha \|\hat{f}_n\|^2$ in `ℝ≥0∞`. -/
theorem fractionalPolyaSzego_circle_ennreal {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f (2 * Real.pi)) :
    (∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ α *
      ‖AddCircle.fourierCoeff (periodicLiftComplex (periodicSymmRearr_continuous hf)
        (periodicSymmRearr_periodic f)) n‖ ^ 2)) ≤
      ∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ α *
        ‖AddCircle.fourierCoeff (periodicLiftComplex hf hper) n‖ ^ 2) := by
  set F := periodicLiftComplex hf hper
  set Fs := periodicLiftComplex (periodicSymmRearr_continuous hf) (periodicSymmRearr_periodic f)
  rcases lt_or_eq_of_le hα2 with hα_lt | rfl
  · let θ := α / 2
    have hθ_def : θ = α / 2 := rfl
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ < 1 := by linarith [hθ_def]
    have h2θ : 2 * θ = α := by linarith [hθ_def]
    obtain ⟨_, hC_pos⟩ := balakrishnan_const_pos_and_integrable hθ0 hθ1
    set C := ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), u ^ (θ - 1) / (u + 1))
    have hC_ne0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
    have hC_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmeas : ∀ (w : ℤ → ℝ) (n : ℤ),
        AEMeasurable (fun c : ℝ ↦ ENNReal.ofReal
          (c ^ (θ - 2) * ((c * (n : ℝ) ^ 2 / (c + (n : ℝ) ^ 2)) * w n)))
          (volume.restrict (Set.Ioi 0)) := by
      intro w n
      refine ContinuousOn.aemeasurable ?_ measurableSet_Ioi
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine (ContinuousOn.rpow_const continuousOn_id
        fun c hc ↦ Or.inl (mem_Ioi.mp hc).ne').mul ?_
      exact ((ContinuousOn.div (by fun_prop) (by fun_prop)
        fun c hc ↦ by positivity [mem_Ioi.mp hc, sq_nonneg (n : ℝ)]).mul continuousOn_const)
    have hident : ∀ (H : C(AddCircle (2 * Real.pi), ℂ)),
        C * (∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ α * ‖AddCircle.fourierCoeff H n‖ ^ 2)) =
          ∫⁻ c in Set.Ioi (0 : ℝ), ENNReal.ofReal (c ^ (θ - 2)) *
            ∑' n : ℤ, ENNReal.ofReal
              ((c * (n : ℝ) ^ 2 / (c + (n : ℝ) ^ 2)) * ‖AddCircle.fourierCoeff H n‖ ^ 2) := by
      intro H
      have hpull : ∀ c ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (c ^ (θ - 2)) *
            (∑' n : ℤ, ENNReal.ofReal
              ((c * (n : ℝ) ^ 2 / (c + (n : ℝ) ^ 2)) * ‖AddCircle.fourierCoeff H n‖ ^ 2)) =
            ∑' n : ℤ, ENNReal.ofReal
              (c ^ (θ - 2) * ((c * (n : ℝ) ^ 2 / (c +
                  (n : ℝ) ^ 2)) * ‖AddCircle.fourierCoeff H n‖ ^ 2)) := by
        intro c hc
        rw [← ENNReal.tsum_mul_left]
        congr 1; ext n
        exact (ENNReal.ofReal_mul (Real.rpow_pos_of_pos (mem_Ioi.mp hc) _).le).symm
      rw [setLIntegral_congr_fun measurableSet_Ioi hpull,
        lintegral_tsum (fun n ↦ hmeas
            (fun m ↦ ‖AddCircle.fourierCoeff H m‖ ^ 2) n), ← ENNReal.tsum_mul_left]
      congr 1; ext n
      rw [← h2θ, ← lintegral_resolvent_eq_rpow hθ0 hθ1 n _ (sq_nonneg _)]
    have hle_C : C * (∑' n : ℤ, ENNReal.ofReal
        (|(n : ℝ)| ^ α * ‖AddCircle.fourierCoeff Fs n‖ ^ 2)) ≤
        C * (∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ α * ‖AddCircle.fourierCoeff F n‖ ^ 2)) := by
      rw [hident Fs, hident F]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
      exact mul_le_mul_of_nonneg_left
        (tsum_resolvent_deficit_le (mem_Ioi.mp hc) hf hper) zero_le
    exact (ENNReal.mul_le_mul_iff_right hC_ne0 hC_top).mp hle_C
  · -- Endpoint α = 2 by monotone supremum over c = k + 1 → ∞
    have hsup_eq : ∀ (H : C(AddCircle (2 * Real.pi), ℂ)),
        (∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ (2 : ℝ) * ‖AddCircle.fourierCoeff H n‖ ^ 2)) =
          ⨆ k : ℕ, ∑' n : ℤ, ENNReal.ofReal
            ((((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2)) *
              ‖AddCircle.fourierCoeff H n‖ ^ 2) := by
      intro H
      have hmono : ∀ n : ℤ, Monotone fun k : ℕ ↦ ENNReal.ofReal
          ((((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2)) *
            ‖AddCircle.fourierCoeff H n‖ ^ 2) := by
        intro n i j hij
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        have hi : (0 : ℝ) < (i + 1 : ℕ) := by positivity
        have hj : (0 : ℝ) < (j + 1 : ℕ) := by positivity
        have hij' : ((i + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right hij 1
        set m : ℝ := (n : ℝ) ^ 2
        have hdiff : 0 ≤ (((j + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) * m ^ 2 :=
          mul_nonneg (sub_nonneg.mpr hij') (sq_nonneg m)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hterm_sup : ∀ n : ℤ,
          ENNReal.ofReal (|(n : ℝ)| ^ (2 : ℝ) * ‖AddCircle.fourierCoeff H n‖ ^ 2) =
            ⨆ k : ℕ, ENNReal.ofReal
              ((((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2)) *
                ‖AddCircle.fourierCoeff H n‖ ^ 2) := by
        intro n
        have hlim : Tendsto (fun k : ℕ ↦
            (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2)) *
              ‖AddCircle.fourierCoeff H n‖ ^ 2) atTop
            (𝓝 ((n : ℝ) ^ 2 * ‖AddCircle.fourierCoeff H n‖ ^ 2)) := by
          have hrew : (fun k : ℕ ↦
              (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2)) *
                ‖AddCircle.fourierCoeff H n‖ ^ 2) =
              fun k : ℕ ↦ ((n : ℝ) ^ 2 - (n : ℝ) ^ 4 / (((k + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2)) *
                ‖AddCircle.fourierCoeff H n‖ ^ 2 := by
            ext k
            have hden : ((k + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [hden]; ring
          rw [hrew]
          have h0 : Tendsto (fun k : ℕ ↦ (n : ℝ) ^ 4 / (((k + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2))
              atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add
                tendsto_const_nhds)
          simpa using (tendsto_const_nhds.sub h0).mul tendsto_const_nhds
        have hen_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
            ((((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) + (n : ℝ) ^ 2)) *
              ‖AddCircle.fourierCoeff H n‖ ^ 2)) atTop
            (𝓝 (ENNReal.ofReal (|(n : ℝ)| ^ (2 : ℝ) * ‖AddCircle.fourierCoeff H n‖ ^ 2))) := by
          rw [Real.rpow_two, sq_abs]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
        exact (tendsto_nhds_unique hen_lim (tendsto_atTop_ciSup (hmono n) ⟨⊤, fun _ _ ↦ le_top⟩))
      simp_rw [hterm_sup]
      simp_rw [← MeasureTheory.lintegral_count]
      exact MeasureTheory.lintegral_iSup (fun k ↦ measurable_of_countable _)
        (fun i j hij n ↦ hmono n hij)
    rw [hsup_eq Fs, hsup_eq F]
    exact iSup_mono fun k ↦ tsum_resolvent_deficit_le (by positivity) hf hper

/-- **Fractional Pólya–Szegő inequality on the circle (`tsum` form)**: for $0 < \alpha \le 2$ and
any continuous $2\pi$-periodic real-valued function $f$ whose Fourier seminorm series
$\sum_{n \in \mathbb{Z}} |n|^\alpha \|\hat{f}_n\|^2$ is summable, the Fourier seminorm series of
`periodicSymmRearr f` is also summable and does not exceed that of $f$. -/
theorem fractionalPolyaSzego_circle_tsum {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f (2 * Real.pi))
    (hsum : Summable fun n : ℤ ↦
      |(n : ℝ)| ^ α * ‖AddCircle.fourierCoeff (periodicLiftComplex hf hper) n‖ ^ 2) :
    Summable (fun n : ℤ ↦ |(n : ℝ)| ^ α *
      ‖AddCircle.fourierCoeff (periodicLiftComplex (periodicSymmRearr_continuous hf)
        (periodicSymmRearr_periodic f)) n‖ ^ 2) ∧
    (∑' n : ℤ, |(n : ℝ)| ^ α *
      ‖AddCircle.fourierCoeff (periodicLiftComplex (periodicSymmRearr_continuous hf)
        (periodicSymmRearr_periodic f)) n‖ ^ 2) ≤
      ∑' n : ℤ, |(n : ℝ)| ^ α *
        ‖AddCircle.fourierCoeff (periodicLiftComplex hf hper) n‖ ^ 2 := by
  have hen := fractionalPolyaSzego_circle_ennreal hα0 hα2 hf hper
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum] at hen
  have hlt_top : (∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ α *
      ‖AddCircle.fourierCoeff (periodicLiftComplex (periodicSymmRearr_continuous hf)
        (periodicSymmRearr_periodic f)) n‖ ^ 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hen
  have hsum_s : Summable (fun n : ℤ ↦ |(n : ℝ)| ^ α *
      ‖AddCircle.fourierCoeff (periodicLiftComplex (periodicSymmRearr_continuous hf)
        (periodicSymmRearr_periodic f)) n‖ ^ 2) := by
    have hnn : ∀ n : ℤ, 0 ≤ |(n : ℝ)| ^ α *
        ‖AddCircle.fourierCoeff (periodicLiftComplex (periodicSymmRearr_continuous hf)
          (periodicSymmRearr_periodic f)) n‖ ^ 2 := fun _ ↦ by positivity
    let B : ℝ := (∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ α *
      ‖AddCircle.fourierCoeff (periodicLiftComplex (periodicSymmRearr_continuous hf)
        (periodicSymmRearr_periodic f)) n‖ ^ 2)).toReal
    refine summable_of_sum_le (c := B) hnn fun s ↦ ?_
    have hle_s : ENNReal.ofReal (∑ n ∈ s, |(n : ℝ)| ^ α *
        ‖AddCircle.fourierCoeff (periodicLiftComplex (periodicSymmRearr_continuous hf)
          (periodicSymmRearr_periodic f)) n‖ ^ 2) ≤
        ∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ α *
          ‖AddCircle.fourierCoeff (periodicLiftComplex (periodicSymmRearr_continuous hf)
            (periodicSymmRearr_periodic f)) n‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn n]
      exact sum_le_tsum s
    have htr := ENNReal.toReal_mono hlt_top hle_s
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hnn n)] at htr
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_s] at hen
  refine ⟨hsum_s, ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ by positivity)).mp hen

/-! ### Sobolev-Space Wrapper on `TauCeti.CircleSobolev (α / 2) ℂ` for `1 < α ≤ 2` -/

private theorem realPart_periodic {α : ℝ} (hα1 : 1 < α)
    (u : TauCeti.CircleSobolev (α / 2) ℂ) :
    Continuous (fun x : ℝ ↦
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
        (x : AddCircle (2 * Real.pi))).re) ∧
    Function.Periodic (fun x : ℝ ↦
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
        (x : AddCircle (2 * Real.pi))).re) (2 * Real.pi) := by
  refine ⟨Complex.continuous_re.comp
    ((TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u).continuous.comp
      QuotientAddGroup.continuous_mk), ?_⟩
  intro x
  dsimp only
  rw [AddCircle.coe_add_period]

private theorem norm_fourierCoeff_realPart_le {α : ℝ} (hα1 : 1 < α)
    (u : TauCeti.CircleSobolev (α / 2) ℂ) (n : ℤ) :
    ‖AddCircle.fourierCoeff (periodicLiftComplex (realPart_periodic hα1 u).1
      (realPart_periodic hα1 u).2) n‖ ^ 2 ≤
      (‖u.coeff n‖ ^ 2 + ‖u.coeff (-n)‖ ^ 2) / 2 := by
  set U := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
  set Ur := periodicLiftComplex (realPart_periodic hα1 u).1 (realPart_periodic hα1 u).2
  have hUr_eq : ∀ z : AddCircle (2 * Real.pi), Ur z = (U z + starRingEnd ℂ (U z)) / 2 := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [periodicLiftComplex_coe]
    apply Complex.ext
    · simp only [Complex.ofReal_re, Complex.div_ofNat_re, Complex.add_re, Complex.conj_re]
      ring
    · simp [div_eq_mul_inv]
  have hfc : AddCircle.fourierCoeff Ur n =
      (AddCircle.fourierCoeff U n + starRingEnd ℂ (AddCircle.fourierCoeff U (-n))) / 2 := by
    rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, AddCircle.fourierCoeff]
    have hint1 : Integrable (fun z ↦ AddCircle.fourier (-n) z • U z) AddCircle.haarAddCircle :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun z ↦ AddCircle.fourier (-n) z • starRingEnd ℂ (U z))
        AddCircle.haarAddCircle :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : (fun z ↦ AddCircle.fourier (-n) z • Ur z) =
        fun z ↦ ((1 / 2 : ℂ) • (AddCircle.fourier (-n) z • U z +
          AddCircle.fourier (-n) z • starRingEnd ℂ (U z))) := by
      ext z; rw [hUr_eq z]; simp only [smul_eq_mul]; ring
    rw [hpt, integral_smul, integral_add hint1 hint2]
    have hconj : (∫ z : AddCircle (2 * Real.pi),
        AddCircle.fourier (-n) z • starRingEnd ℂ (U z) ∂AddCircle.haarAddCircle) =
        starRingEnd ℂ (∫ z : AddCircle (2 * Real.pi),
          AddCircle.fourier (- -n) z • U z ∂AddCircle.haarAddCircle) := by
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [smul_eq_mul, map_mul, neg_neg]
      rw [← AddCircle.fourier_neg]
    rw [hconj, neg_neg]
    simp only [smul_eq_mul]; ring
  rw [hfc, TauCeti.CircleSobolev.fourierCoeff_toContinuousMap (2 * Real.pi) (by linarith) u n,
    TauCeti.CircleSobolev.fourierCoeff_toContinuousMap (2 * Real.pi) (by linarith) u (-n)]
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_pow]
  have htri : ‖u.coeff n + starRingEnd ℂ (u.coeff (-n))‖ ≤
      ‖u.coeff n‖ + ‖u.coeff (-n)‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [RingHomIsometric.norm_map]
  have hsq1 : ‖u.coeff n + starRingEnd ℂ (u.coeff (-n))‖ ^ 2 ≤
      (‖u.coeff n‖ + ‖u.coeff (-n)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : 0 ≤ (‖u.coeff n‖ - ‖u.coeff (-n)‖) ^ 2 := sq_nonneg _
  linarith

private theorem summable_rpow_norm_sq_coeff {α : ℝ} (hα0 : 0 < α)
    (u : TauCeti.CircleSobolev (α / 2) ℂ) :
    Summable fun n : ℤ ↦ |(n : ℝ)| ^ α * ‖u.coeff n‖ ^ 2 := by
  have hw := (TauCeti.CircleSobolev.memℓp_weight_smul_iff u.coeff).mp u.memℓp_weight_smul_coeff
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hw
  rw [mul_pow, TauCeti.CircleSobolev.weight_def,
    ← Real.rpow_natCast ((1 + |(n : ℝ)|) ^ (α / 2)) 2,
    ← Real.rpow_mul (by positivity : 0 ≤ 1 + |(n : ℝ)|),
    show α / 2 * (2 : ℕ) = α by push_cast; ring]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hα0.le) (sq_nonneg _)

/-- Symmetric decreasing rearrangement on `TauCeti.CircleSobolev (α / 2) ℂ` for $1 < \alpha \le 2$,
acting via the periodic symmetric decreasing rearrangement of the real part of the continuous
representative. -/
def symmRearrCircleSobolev {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (u : TauCeti.CircleSobolev (α / 2) ℂ) : TauCeti.CircleSobolev (α / 2) ℂ where
  coeff := AddCircle.fourierCoeff (periodicLiftComplex
    (periodicSymmRearr_continuous (realPart_periodic hα1 u).1)
    (periodicSymmRearr_periodic _))
  memℓp_weight_smul_coeff := by
    have hα0 : 0 < α := by linarith
    rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
    set f := fun x : ℝ ↦ (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi)
      (by linarith) u (x : AddCircle (2 * Real.pi))).re
    have hf : Continuous f := (realPart_periodic hα1 u).1
    have hper : Function.Periodic f (2 * Real.pi) := (realPart_periodic hα1 u).2
    have hsum_u := summable_rpow_norm_sq_coeff hα0 u
    have hsum_neg : Summable fun n : ℤ ↦ |(n : ℝ)| ^ α * ‖u.coeff (-n)‖ ^ 2 := by
      have := (Equiv.neg ℤ).summable_iff.mpr hsum_u
      refine this.congr fun n ↦ ?_
      simp [abs_neg]
    have hsum_f : Summable fun n : ℤ ↦
        |(n : ℝ)| ^ α * ‖AddCircle.fourierCoeff (periodicLiftComplex hf hper) n‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((hsum_u.add hsum_neg).mul_right (1 / 2))
      have hbd := norm_fourierCoeff_realPart_le hα1 u n
      have := mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg (abs_nonneg (n : ℝ)) α)
      linarith
    obtain ⟨hsum_fs, _⟩ := fractionalPolyaSzego_circle_tsum hα0 hα2 hf hper hsum_f
    have hsum_L2 := (hasSum_sq_fourierCoeff_periodicLiftComplex
      (periodicSymmRearr_continuous hf) (periodicSymmRearr_periodic f)).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((hsum_L2.add hsum_fs).mul_left ((2 : ℝ) ^ α))
    rw [mul_pow, TauCeti.CircleSobolev.weight_def,
      ← Real.rpow_natCast ((1 + |(n : ℝ)|) ^ (α / 2)) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + |(n : ℝ)|),
      show α / 2 * (2 : ℕ) = α by push_cast; ring]
    have h1n : (1 + |(n : ℝ)|) ^ α ≤ (2 : ℝ) ^ α * (1 + |(n : ℝ)| ^ α) := by
      by_cases h1 : |(n : ℝ)| ≤ 1
      · calc (1 + |(n : ℝ)|) ^ α ≤ (2 : ℝ) ^ α :=
              Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
          _ ≤ (2 : ℝ) ^ α * (1 + |(n : ℝ)| ^ α) := by
              nlinarith [Real.rpow_pos_of_pos (two_pos) α,
                Real.rpow_nonneg (abs_nonneg (n : ℝ)) α]
      · push Not at h1
        calc (1 + |(n : ℝ)|) ^ α ≤ (2 * |(n : ℝ)|) ^ α :=
              Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
          _ = (2 : ℝ) ^ α * |(n : ℝ)| ^ α := Real.mul_rpow two_pos.le (abs_nonneg _)
          _ ≤ (2 : ℝ) ^ α * (1 + |(n : ℝ)| ^ α) := by
              nlinarith [Real.rpow_pos_of_pos two_pos α]
    calc (1 + |(n : ℝ)|) ^ α * ‖AddCircle.fourierCoeff _ n‖ ^ 2
        ≤ ((2 : ℝ) ^ α * (1 + |(n : ℝ)| ^ α)) * ‖AddCircle.fourierCoeff _ n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1n (sq_nonneg _)
      _ = (2 : ℝ) ^ α * (‖AddCircle.fourierCoeff _ n‖ ^ 2 + |(n : ℝ)| ^ α *
          ‖AddCircle.fourierCoeff _ n‖ ^ 2) := by
          ring

/-- The continuous representative of `symmRearrCircleSobolev hα1 hα2 u` equals the periodic
symmetric decreasing rearrangement of the real part of `u`'s continuous representative. -/
theorem toContinuousMap_symmRearrCircleSobolev {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (u : TauCeti.CircleSobolev (α / 2) ℂ) (x : ℝ) :
    TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith)
      (symmRearrCircleSobolev hα1 hα2 u) (x : AddCircle (2 * Real.pi)) =
      (periodicSymmRearr
        (fun y ↦ (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
          (y : AddCircle (2 * Real.pi))).re) x : ℂ) := by
  set v := symmRearrCircleSobolev hα1 hα2 u
  set Fs := periodicLiftComplex
    (periodicSymmRearr_continuous (realPart_periodic hα1 u).1)
    (periodicSymmRearr_periodic _)
  have hfc : AddCircle.fourierCoeff (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi)
      (by linarith) v) =
      AddCircle.fourierCoeff Fs := by
    ext n
    exact TauCeti.CircleSobolev.fourierCoeff_toContinuousMap (2 * Real.pi) (by linarith) v n
  have hsum_v : Summable (AddCircle.fourierCoeff Fs) := by
    rw [← hfc]
    have h := TauCeti.CircleSobolev.hasSum_toContinuousMap (2 * Real.pi) (by linarith) v
    have hpt := h.mapL (ContinuousMap.evalCLM ℂ (0 : AddCircle (2 * Real.pi)))
    refine Summable.of_norm ?_
    have hnorm := hpt.summable.norm
    refine hnorm.congr fun n ↦ ?_
    simp
  have h1 := AddCircle.hasSum_fourier_series_of_summable (f := Fs) hsum_v
  have h2 := AddCircle.hasSum_fourier_series_of_summable
    (f := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) v)
    (by rwa [hfc])
  simp_rw [hfc] at h2
  have heq : TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) v = Fs :=
    h2.unique h1
  rw [heq, periodicLiftComplex_coe]

/-- For a real-valued `u : TauCeti.CircleSobolev (α / 2) ℂ` ($1 < \alpha \le 2$),
`symmRearrCircleSobolev` preserves the $\ell^2$ Fourier coefficient norm. -/
theorem tsum_norm_sq_coeff_symmRearrCircleSobolev {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (u : TauCeti.CircleSobolev (α / 2) ℂ)
    (hreal : ∀ x : AddCircle (2 * Real.pi),
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u x).im = 0) :
    (∑' n : ℤ, ‖(symmRearrCircleSobolev hα1 hα2 u).coeff n‖ ^ 2) =
      ∑' n : ℤ, ‖u.coeff n‖ ^ 2 := by
  set U := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
  set f := fun y : ℝ ↦ (U (y : AddCircle (2 * Real.pi))).re
  have hf : Continuous f := (realPart_periodic hα1 u).1
  have hper : Function.Periodic f (2 * Real.pi) := (realPart_periodic hα1 u).2
  have hU_eq : periodicLiftComplex hf hper = U := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    apply Complex.ext
    · rfl
    · simp [hreal (x : AddCircle (2 * Real.pi))]
  have hfc_u : ∀ n : ℤ, AddCircle.fourierCoeff (periodicLiftComplex hf hper) n = u.coeff n := by
    intro n
    rw [hU_eq]
    exact TauCeti.CircleSobolev.fourierCoeff_toContinuousMap (2 * Real.pi) (by linarith) u n
  have hp1 := hasSum_sq_fourierCoeff_periodicLiftComplex hf hper
  have hp2 := hasSum_sq_fourierCoeff_periodicLiftComplex
    (periodicSymmRearr_continuous hf) (periodicSymmRearr_periodic f)
  simp_rw [hfc_u] at hp1
  change (∑' n : ℤ,
    ‖AddCircle.fourierCoeff (periodicLiftComplex (periodicSymmRearr_continuous hf)
      (periodicSymmRearr_periodic f)) n‖ ^ 2) = _
  rw [hp2.tsum_eq, hp1.tsum_eq, integral_sq_periodicSymmRearr hf]

/-- **Fractional Pólya–Szegő inequality on `TauCeti.CircleSobolev (α / 2) ℂ`** ($1 < \alpha \le 2$):
for any real-valued `u ∈ H^{\alpha/2}(\mathbb{T})`, symmetric decreasing rearrangement does not
increase the fractional Sobolev seminorm $\sum_{n \in \mathbb{Z}} |n|^\alpha \|u_n\|^2$. -/
theorem fractionalPolyaSzego_circleSobolev_le {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (u : TauCeti.CircleSobolev (α / 2) ℂ)
    (hreal : ∀ x : AddCircle (2 * Real.pi),
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u x).im = 0) :
    (∑' n : ℤ, |(n : ℝ)| ^ α * ‖(symmRearrCircleSobolev hα1 hα2 u).coeff n‖ ^ 2) ≤
      ∑' n : ℤ, |(n : ℝ)| ^ α * ‖u.coeff n‖ ^ 2 := by
  have hα0 : 0 < α := by linarith
  set U := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
  set f := fun y : ℝ ↦ (U (y : AddCircle (2 * Real.pi))).re
  have hf : Continuous f := (realPart_periodic hα1 u).1
  have hper : Function.Periodic f (2 * Real.pi) := (realPart_periodic hα1 u).2
  have hU_eq : periodicLiftComplex hf hper = U := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    apply Complex.ext
    · rfl
    · simp [hreal (x : AddCircle (2 * Real.pi))]
  have hfc_u : ∀ n : ℤ, AddCircle.fourierCoeff (periodicLiftComplex hf hper) n = u.coeff n := by
    intro n
    rw [hU_eq]
    exact TauCeti.CircleSobolev.fourierCoeff_toContinuousMap (2 * Real.pi) (by linarith) u n
  have hsum := summable_rpow_norm_sq_coeff hα0 u
  simp_rw [← hfc_u] at hsum ⊢
  exact (fractionalPolyaSzego_circle_tsum hα0 hα2 hf hper hsum).2

end FractionalPolyaSzego

end MeasureTheory
