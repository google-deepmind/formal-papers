/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Stability
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Contour.Winding.Number.AbsolutelyContinuous

/-!
# Hopf's Umlaufsatz and Homotopy Invariance of Turning Integrals

This module proves Hopf's 1935 *Umlaufsatz* (turning-tangent theorem) for `T`-periodic `C²`
regular simple closed planar curves `γ : ℝ → ℂ`, together with the orientation-sign match
against `TauCeti.Contour.jordanSign`:

* `TauCeti.angleDeriv`: instantaneous angular velocity `Im(conj(w t) * deriv w t) / ‖w t‖²`.
* `TauCeti.turningIntegral`: total turning angle `∫ t in a..b, angleDeriv (deriv γ) t`.
* `TauCeti.integral_angleDeriv_homotopy`: homotopy invariance of `∫ a..b, angleDeriv (W λ)` for
  a continuous 1-parameter family of closed nonvanishing `C¹` loops.
* `TauCeti.turningIntegral_eq_two_pi_mul_jordanSign`: for any `T`-periodic `C²` regular simple
  closed curve `γ`, `turningIntegral γ 0 T = 2 * π * (Contour.jordanSign γ 0 T : ℝ)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology

namespace TauCeti

/-! ### Part 1: Angular velocity, exponential lift, and homotopy invariance -/

/-- Instantaneous angular velocity `Im(conj(w t) * w'(t)) / ‖w t‖²` of a planar curve `w`. -/
def angleDeriv (w : ℝ → ℂ) (t : ℝ) : ℝ :=
  ((starRingEnd ℂ (w t)) * deriv w t).im / ‖w t‖ ^ 2

theorem angleDeriv_apply (w : ℝ → ℂ) (t : ℝ) :
    angleDeriv w t = ((starRingEnd ℂ (w t)) * deriv w t).im / ‖w t‖ ^ 2 := by rfl

/-- Total turning angle `∫_a^b angleDeriv (deriv γ) t dt` of a planar curve `γ`. -/
def turningIntegral (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, angleDeriv (deriv γ) t

theorem turningIntegral_def (γ : ℝ → ℂ) (a b : ℝ) :
    turningIntegral γ a b = ∫ t in a..b, angleDeriv (deriv γ) t := by rfl

private theorem contDiff_one_ac {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContDiff ℝ 1 γ) :
    AbsolutelyContinuousOnInterval γ a b := by
  have hd_cont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hd_cont.continuousOn
  set K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K γ (uIcc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ hγ.differentiable one_ne_zero x)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC x hx).trans (le_max_left _ _))
      (convex_uIcc a b)
  exact hlip.absolutelyContinuousOnInterval

private theorem deriv_comp_add {f : ℝ → ℂ} (hf : Differentiable ℝ f) (s t : ℝ) :
    deriv (fun x ↦ f (x + s)) t = deriv f (t + s) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x + s) 1 t := (hasDerivAt_id' t).add_const s
  have h := (hf (t + s)).hasDerivAt.scomp t hlin
  rw [one_smul] at h
  exact h.deriv

private theorem deriv_comp_sub {f : ℝ → ℂ} (hf : Differentiable ℝ f) (T t : ℝ) :
    deriv (fun x ↦ f (T - x)) t = -deriv f (T - t) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ T - x) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub T
  have h := (hf (T - t)).hasDerivAt.scomp t hlin
  rw [neg_one_smul] at h
  exact h.deriv

private theorem periodic_deriv {f : ℝ → ℂ} {T : ℝ} (hf : Differentiable ℝ f)
    (hper : Function.Periodic f T) : Function.Periodic (deriv f) T := fun t ↦ by
  rw [← deriv_comp_add hf T t]
  exact congrArg (fun g ↦ deriv g t) (funext hper)

/-- Derivative of the unit direction `t ↦ (‖w t‖⁻¹ : ℝ) • w t` equals
`I * (angleDeriv w t : ℂ) * ((‖w t‖⁻¹ : ℝ) • w t)`. -/
private theorem hasDerivAt_unitDir {w : ℝ → ℂ} {t : ℝ} (hw : DifferentiableAt ℝ w t)
    (hne : w t ≠ 0) :
    HasDerivAt (fun s ↦ (‖w s‖⁻¹ : ℝ) • w s)
      ((Complex.I * (angleDeriv w t : ℂ)) * ((‖w t‖⁻¹ : ℝ) • w t)) t := by
  have hnorm_pos : 0 < ‖w t‖ := norm_pos_iff.mpr hne
  have hsq_pos : 0 < (w t).re ^ 2 + (w t).im ^ 2 := by
    have hns : ‖w t‖ ^ 2 = (w t).re ^ 2 + (w t).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    linarith [sq_pos_of_pos hnorm_pos]
  have hre : HasDerivAt (fun s ↦ (w s).re) (deriv w t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw.hasDerivAt
  have him : HasDerivAt (fun s ↦ (w s).im) (deriv w t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw.hasDerivAt
  have hnormSq : HasDerivAt (fun s ↦ (w s).re ^ 2 + (w s).im ^ 2)
      (2 * ((w t).re * (deriv w t).re + (w t).im * (deriv w t).im)) t := by
    have h1 := hre.pow 2
    have h2 := him.pow 2
    convert h1.add h2 using 1; ring
  have hnorm : HasDerivAt (fun s ↦ ‖w s‖)
      (((w t).re * (deriv w t).re + (w t).im * (deriv w t).im) / ‖w t‖) t := by
    have hsqrt := hnormSq.sqrt hsq_pos.ne'
    have hsqrt_eq : ∀ s, √((w s).re ^ 2 + (w s).im ^ 2) = ‖w s‖ := fun s ↦ by
      rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    have heq : (fun s ↦ √((w s).re ^ 2 + (w s).im ^ 2)) = fun s ↦ ‖w s‖ := funext hsqrt_eq
    rw [heq, hsqrt_eq t] at hsqrt
    exact hsqrt.congr_deriv (by field_simp [hnorm_pos.ne'])
  have hinv : HasDerivAt (fun s ↦ ‖w s‖⁻¹)
      (-(((w t).re * (deriv w t).re + (w t).im * (deriv w t).im) / ‖w t‖) / ‖w t‖ ^ 2) t :=
    hnorm.inv hnorm_pos.ne'
  have hsmul := hinv.smul hw.hasDerivAt
  refine hsmul.congr_deriv ?_
  have hns : ‖w t‖ ^ 2 = (w t).re ^ 2 + (w t).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [angleDeriv_apply]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.real_smul, Complex.conj_re, Complex.conj_im,
      zero_mul, one_mul, zero_sub, zero_add] <;>
    field_simp [hnorm_pos.ne'] <;>
    (simp only [mul_zero, zero_mul, sub_zero, add_zero, hns]; ring)

/-- For a `C¹` nonvanishing curve `w` on `[a, b]`,
`exp (I * ∫_a^b angleDeriv w) * (w a / ‖w a‖) = w b / ‖w b‖`. -/
theorem exp_I_mul_integral_angleDeriv {w : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hw_diff : ∀ t ∈ Icc a b, DifferentiableAt ℝ w t)
    (hw_cont : ContinuousOn (deriv w) (Icc a b))
    (hne : ∀ t ∈ Icc a b, w t ≠ 0) :
    Complex.exp (Complex.I * ((∫ t in a..b, angleDeriv w t : ℝ) : ℂ)) *
        ((‖w a‖⁻¹ : ℝ) • w a) = (‖w b‖⁻¹ : ℝ) • w b := by
  have hw_c : ContinuousOn w (Icc a b) :=
    fun t ht ↦ (hw_diff t ht).continuousAt.continuousWithinAt
  have hang_cont : ContinuousOn (angleDeriv w) (Icc a b) := by
    have heq : angleDeriv w = fun t ↦
        ((starRingEnd ℂ (w t)) * deriv w t).im / ‖w t‖ ^ 2 := funext (angleDeriv_apply w)
    rw [heq]
    refine (Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hw_c).mul hw_cont)).div
      (hw_c.norm.pow 2) fun t ht ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne t ht))
  have hang_int : ∀ x ∈ Icc a b, IntervalIntegrable (angleDeriv w) volume a x := fun x hx ↦
    (hang_cont.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable
  let θ : ℝ → ℝ := fun x ↦ ∫ t in a..x, angleDeriv w t
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (-Complex.I * (θ x : ℂ)) * ((‖w x‖⁻¹ : ℝ) • w x)
  have hg_cont : ContinuousOn g (Icc a b) := by
    have hθc : ContinuousOn θ (Icc a b) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hang_cont.intervalIntegrable_of_Icc hab) (left_mem_uIcc (a := a) (b := b))
      rwa [uIcc_of_le hab] at h1
    refine (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hθc))).mul ?_
    exact ((hw_c.norm.inv₀ fun t ht ↦ norm_ne_zero_iff.mpr (hne t ht)).smul hw_c)
  have hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g 0 x := by
    intro x hx
    have hx_icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hsm : StronglyMeasurableAtFilter (angleDeriv w) (𝓝 x) volume := by
      have h1 := hang_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc x
      rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hx.1 hx.2)] at h1
    have hθ_d : HasDerivAt θ (angleDeriv w x) x :=
      intervalIntegral.integral_hasDerivAt_right (hang_int x hx_icc) hsm
        (hang_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have hexp_d : HasDerivAt (fun s ↦ Complex.exp (-Complex.I * (θ s : ℂ)))
        (Complex.exp (-Complex.I * (θ x : ℂ)) * (-Complex.I * (angleDeriv w x : ℂ))) x := by
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hθ_d).const_mul (-Complex.I)
      simpa [mul_comm] using hc.cexp
    have hu_d := hasDerivAt_unitDir (hw_diff x hx_icc) (hne x hx_icc)
    refine (hexp_d.mul hu_d).congr_deriv ?_
    ring
  have hconst : g b = g a := by
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    · have hre : (g b).re = (g a).re := by
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ (g x).re)
          (fun _ ↦ (0 : ℝ)) hlt (Complex.continuous_re.comp_continuousOn hg_cont)
          (fun x hx ↦ by
            have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hg_deriv x hx)
            rw [map_zero] at h
            exact h)
        rw [eq_comm, div_eq_zero_iff] at hslope
        linarith [hslope.resolve_right (sub_ne_zero.mpr hlt.ne')]
      have him : (g b).im = (g a).im := by
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ (g x).im)
          (fun _ ↦ (0 : ℝ)) hlt (Complex.continuous_im.comp_continuousOn hg_cont)
          (fun x hx ↦ by
            have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hg_deriv x hx)
            rw [map_zero] at h
            exact h)
        rw [eq_comm, div_eq_zero_iff] at hslope
        linarith [hslope.resolve_right (sub_ne_zero.mpr hlt.ne')]
      exact Complex.ext hre him
  have hga : g a = (‖w a‖⁻¹ : ℝ) • w a := by simp [g, θ]
  rw [hga] at hconst
  dsimp only [g, θ] at hconst
  have hmul := congrArg
    (Complex.exp (Complex.I * ((∫ t in a..b, angleDeriv w t : ℝ) : ℂ)) * ·) hconst
  simp only [← mul_assoc, ← Complex.exp_add] at hmul
  have hcancel : Complex.I * ((∫ t in a..b, angleDeriv w t : ℝ) : ℂ) +
      -Complex.I * ((∫ t in a..b, angleDeriv w t : ℝ) : ℂ) = 0 := by ring
  rw [hcancel, Complex.exp_zero, one_mul] at hmul
  exact hmul.symm

/-- If a continuous real function `f` on `[a, b]` satisfies `exp (I * f t) = 1` on `[a, b]`,
then `f b = f a`. -/
private theorem eq_of_continuousOn_exp_I_mul_eq_one {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (h1 : ∀ t ∈ Icc a b, Complex.exp (Complex.I * (f t : ℂ)) = 1) :
    f b = f a := by
  let g : ℝ → ℝ := fun t ↦ (f t - f a) / (2 * Real.pi)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (hf.sub continuousOn_const).div_const (2 * Real.pi)
  have hg_int : ∀ t ∈ Icc a b, ∃ n : ℤ, g t = n := by
    intro t ht
    have hdiff : Complex.exp ((Complex.I * (f t : ℂ)) - (Complex.I * (f a : ℂ))) = 1 := by
      rw [Complex.exp_sub, h1 t ht, h1 a (left_mem_Icc.mpr hab), div_one]
    rw [Complex.exp_eq_one_iff] at hdiff
    obtain ⟨n, hn⟩ := hdiff
    refine ⟨n, ?_⟩
    have him := congrArg Complex.im hn
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, one_mul, add_zero, zero_add,
      sub_zero] at him
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    dsimp only [g]
    rw [div_eq_iff h2pi]; linarith
  have hgb0 : g b = 0 := by
    by_contra hne
    have hlt_or_gt : g b < 0 ∨ 0 < g b := lt_or_gt_of_ne hne
    have hga : g a = 0 := by simp [g]
    rcases hlt_or_gt with hlt | hgt
    · have hhalf : -1 / 2 ∈ Icc (g b) (g a) := by
        obtain ⟨n, hn⟩ := hg_int b (right_mem_Icc.mpr hab)
        have hn_r : (n : ℝ) < ((0 : ℤ) : ℝ) := by rw [← hn]; simpa using hlt
        have hn_lt : n < 0 := Int.cast_lt.mp hn_r
        have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        exact ⟨by linarith, by linarith⟩
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hab hg_cont hhalf
      obtain ⟨k, hk⟩ := hg_int c hc
      have h2k : (2 * k : ℤ) = -1 := by
        have : (2 * (k : ℝ)) = -1 := by linarith
        exact_mod_cast this
      omega
    · have hhalf : 1 / 2 ∈ Icc (g a) (g b) := by
        obtain ⟨n, hn⟩ := hg_int b (right_mem_Icc.mpr hab)
        have hn_r : ((0 : ℤ) : ℝ) < (n : ℝ) := by rw [← hn]; simpa using hgt
        have hn_gt : 0 < n := Int.cast_lt.mp hn_r
        have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        exact ⟨by linarith, by linarith⟩
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hab hg_cont hhalf
      obtain ⟨k, hk⟩ := hg_int c hc
      have h2k : (2 * k : ℤ) = 1 := by
        have : (2 * (k : ℝ)) = 1 := by linarith
        exact_mod_cast this
      omega
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  dsimp only [g] at hgb0
  have hsub := (div_eq_zero_iff.mp hgb0).resolve_right h2pi
  linarith

/-- If a `C¹` nonvanishing curve `w` on `[a, b]` admits a continuous angle lift `θ` satisfying
`(‖w t‖⁻¹ : ℝ) • w t = exp (I * θ t)`, then `∫_a^b angleDeriv w = θ b - θ a`. -/
theorem integral_angleDeriv_eq_sub_of_exp_lift {w : ℝ → ℂ} {θ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw_diff : ∀ t ∈ Icc a b, DifferentiableAt ℝ w t)
    (hw_cont : ContinuousOn (deriv w) (Icc a b))
    (hne : ∀ t ∈ Icc a b, w t ≠ 0)
    (hθ_cont : ContinuousOn θ (Icc a b))
    (hθ_exp : ∀ t ∈ Icc a b,
      (‖w t‖⁻¹ : ℝ) • w t = Complex.exp (Complex.I * (θ t : ℂ))) :
    (∫ t in a..b, angleDeriv w t) = θ b - θ a := by
  have hw_c : ContinuousOn w (Icc a b) :=
    fun t ht ↦ (hw_diff t ht).continuousAt.continuousWithinAt
  have hang_cont : ContinuousOn (angleDeriv w) (Icc a b) := by
    have heq : angleDeriv w = fun t ↦
        ((starRingEnd ℂ (w t)) * deriv w t).im / ‖w t‖ ^ 2 := funext (angleDeriv_apply w)
    rw [heq]
    refine (Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hw_c).mul hw_cont)).div
      (hw_c.norm.pow 2) fun t ht ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne t ht))
  let f : ℝ → ℝ := fun x ↦ (∫ t in a..x, angleDeriv w t) - (θ x - θ a)
  have hf_cont : ContinuousOn f (Icc a b) := by
    have h1 : ContinuousOn (fun x ↦ ∫ t in a..x, angleDeriv w t) (Icc a b) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hang_cont.intervalIntegrable_of_Icc hab) (left_mem_uIcc (a := a) (b := b))
      rwa [uIcc_of_le hab] at hprim
    exact h1.sub (hθ_cont.sub continuousOn_const)
  have hf1 : ∀ x ∈ Icc a b, Complex.exp (Complex.I * (f x : ℂ)) = 1 := by
    intro x hx
    have hax := exp_I_mul_integral_angleDeriv hx.1
      (fun t ht ↦ hw_diff t ⟨ht.1, ht.2.trans hx.2⟩)
      (hw_cont.mono (Icc_subset_Icc le_rfl hx.2))
      (fun t ht ↦ hne t ⟨ht.1, ht.2.trans hx.2⟩)
    rw [hθ_exp a (left_mem_Icc.mpr hab), hθ_exp x hx] at hax
    have hmul := congrArg (· * Complex.exp (-Complex.I * (θ x : ℂ))) hax
    simp only [← Complex.exp_add] at hmul
    have h1 : Complex.I * ((∫ t in a..x, angleDeriv w t : ℝ) : ℂ) +
        Complex.I * (θ a : ℂ) + -Complex.I * (θ x : ℂ) = Complex.I * (f x : ℂ) := by
      dsimp only [f]; push_cast; ring
    have h2 : Complex.I * (θ x : ℂ) + -Complex.I * (θ x : ℂ) = 0 := by ring
    rw [h1, h2, Complex.exp_zero] at hmul
    exact hmul
  have heq := eq_of_continuousOn_exp_I_mul_eq_one hab hf_cont hf1
  dsimp only [f] at heq
  simp only [intervalIntegral.integral_same, sub_self] at heq
  linarith

/-- **Homotopy invariance of turning integrals**: if `W : ℝ → ℝ → ℂ` is a continuous homotopy on
`[0, 1] × [a, b]` of nonvanishing `C¹` loops with continuous `t`-derivative `W_t` and matching
endpoint unit directions, then `∫_a^b angleDeriv (W 0) = ∫_a^b angleDeriv (W 1)`. -/
theorem integral_angleDeriv_homotopy {W W_t : ℝ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc 0 1 ×ˢ Icc a b))
    (hWt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W_t p.1 p.2) (Icc 0 1 ×ˢ Icc a b))
    (hW_ne : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, W lam t ≠ 0)
    (hW_deriv : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, HasDerivAt (W lam) (W_t lam t) t)
    (hW_closed : ∀ lam ∈ Icc (0 : ℝ) 1,
      (‖W lam a‖⁻¹ : ℝ) • W lam a = (‖W lam b‖⁻¹ : ℝ) • W lam b) :
    (∫ t in a..b, angleDeriv (W 0) t) = ∫ t in a..b, angleDeriv (W 1) t := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc a b := fun t ↦
    ⟨le_max_left a _, max_le hab (min_le_left b t)⟩
  have hclamp_eq : ∀ t ∈ Icc a b, clamp t = t := fun t ht ↦ by
    dsimp only [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  let F : ↥(Icc (0 : ℝ) 1) → ℝ → ℝ := fun p t ↦
    ((starRingEnd ℂ (W p.val (clamp t))) * W_t p.val (clamp t)).im / ‖W p.val (clamp t)‖ ^ 2
  have hF_cont : Continuous F.uncurry := by
    have hmap : Continuous (fun q : ↥(Icc (0 : ℝ) 1) × ℝ ↦ (q.1.val, clamp q.2)) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk (hclamp_cont.comp continuous_snd)
    have hmem :
        ∀ q : ↥(Icc (0 : ℝ) 1) × ℝ, (q.1.val, clamp q.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b :=
      fun q ↦ ⟨q.1.property, hclamp_mem q.2⟩
    have hWc : Continuous (fun q : ↥(Icc (0 : ℝ) 1) × ℝ ↦ W q.1.val (clamp q.2)) :=
      hW_cont.comp_continuous hmap hmem
    have hWtc : Continuous (fun q : ↥(Icc (0 : ℝ) 1) × ℝ ↦ W_t q.1.val (clamp q.2)) :=
      hWt_cont.comp_continuous hmap hmem
    exact (Complex.continuous_im.comp ((Complex.continuous_conj.comp hWc).mul hWtc)).div
      (hWc.norm.pow 2) fun q ↦
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (hW_ne q.1.val q.1.property _ (hclamp_mem q.2)))
  have hI_cont_sub : Continuous (fun p : ↥(Icc (0 : ℝ) 1) ↦ ∫ t in a..b, F p t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont a b
  let I_fun : ℝ → ℝ := fun lam ↦ ∫ t in a..b, angleDeriv (W lam) t
  have hI_eq : ∀ p : ↥(Icc (0 : ℝ) 1), I_fun p.val = ∫ t in a..b, F p t := fun p ↦ by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    dsimp only [F]
    rw [angleDeriv_apply, hclamp_eq t ht, (hW_deriv p.val p.property t ht).deriv]
  have hI_cont : ContinuousOn I_fun (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hI_cont_sub.congr fun p ↦ (hI_eq p).symm
  have hI_exp : ∀ lam ∈ Icc (0 : ℝ) 1, Complex.exp (Complex.I * (I_fun lam : ℂ)) = 1 := by
    intro lam hlam
    have hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (W lam) t :=
      fun t ht ↦ (hW_deriv lam hlam t ht).differentiableAt
    have hderiv_cont : ContinuousOn (deriv (W lam)) (Icc a b) := by
      have hsub_c : ContinuousOn (W_t lam) (Icc a b) :=
        hWt_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hlam, ht⟩
      exact hsub_c.congr fun t ht ↦ (hW_deriv lam hlam t ht).deriv
    have hexp := exp_I_mul_integral_angleDeriv hab hdiff hderiv_cont (hW_ne lam hlam)
    rw [hW_closed lam hlam] at hexp
    have hne_b : ((‖W lam b‖⁻¹ : ℝ) • W lam b) ≠ 0 := by
      intro h0
      have := smul_eq_zero.mp h0
      rcases this with hinv | hW0
      · exact (inv_ne_zero (norm_ne_zero_iff.mpr (hW_ne lam hlam b (right_mem_Icc.mpr hab)))) hinv
      · exact hW_ne lam hlam b (right_mem_Icc.mpr hab) hW0
    exact mul_right_cancel₀ hne_b (by simpa [I_fun] using hexp)
  exact (eq_of_continuousOn_exp_I_mul_eq_one zero_le_one hI_cont hI_exp).symm

/-! ### Part 2: Closed-form continuous angle lift on the Hopf triangle -/

/-- Closed-form continuous angle lift on the triangle `Δ = {(s, t) | 0 ≤ s ≤ t ≤ T}` for a
continuous `S¹`-valued map `g` with `g (0, 0) = 1`. -/
private theorem exists_angleLift_triangle {T : ℝ} (hT : 0 < T) {g : ℝ × ℝ → ℂ}
    (hg_cont : ContinuousOn g {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T})
    (hg_unit : ∀ p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}, ‖g p‖ = 1)
    (hg0 : g (0, 0) = 1) :
    ∃ α : ℝ × ℝ → ℝ,
      ContinuousOn α {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T} ∧
      α (0, 0) = 0 ∧
      ∀ p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T},
        Complex.exp (Complex.I * (α p : ℂ)) = g p := by
  set Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
  have hΔ_closed : IsClosed Δ :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hΔ_sub : Δ ⊆ Icc 0 T ×ˢ Icc 0 T := fun p hp ↦
    ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  have hΔ_compact : IsCompact Δ :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hg_uc : UniformContinuousOn g Δ := hΔ_compact.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at hg_uc
  obtain ⟨δ, hδ, hδ_uc⟩ := hg_uc 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    have : 0 < T / δ := div_pos hT hδ
    linarith
  have hTN_lt : T / (N : ℝ) < δ := by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hNr]; rw [div_lt_iff₀ hδ] at hN; linarith
  let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun k p ↦
    (((k : ℝ) / (N : ℝ)) * p.1, ((k : ℝ) / (N : ℝ)) * p.2)
  have hstep_mem : ∀ k ≤ N, ∀ p ∈ Δ, step k p ∈ Δ := by
    intro k hk p hp
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hNr.le
    have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one hNr).mpr (by exact_mod_cast hk)
    refine ⟨mul_nonneg hk0 hp.1, mul_le_mul_of_nonneg_left hp.2.1 hk0, ?_⟩
    calc ((k : ℝ) / N) * p.2 ≤ 1 * p.2 := mul_le_mul_of_nonneg_right hk1 (hp.1.trans hp.2.1)
      _ = p.2 := one_mul _
      _ ≤ T := hp.2.2
  let ratio : ℕ → ℝ × ℝ → ℂ := fun k p ↦
    starRingEnd ℂ (g (step k p)) * g (step (k + 1) p)
  have hratio_slit : ∀ k < N, ∀ p ∈ Δ, ratio k p ∈ Complex.slitPlane := by
    intro k hk p hp
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hdist : dist (step (k + 1) p) (step k p) < δ := by
      have h1 : |((k + 1 : ℕ) : ℝ) / N * p.1 - (k : ℝ) / N * p.1| ≤ T / N := by
        have heq : ((k + 1 : ℕ) : ℝ) / N * p.1 - (k : ℝ) / N * p.1 = p.1 / N := by
          push_cast; field_simp [hNr.ne']; ring
        rw [heq, abs_of_nonneg (div_nonneg hp.1 hNr.le)]
        exact div_le_div_of_nonneg_right (hp.2.1.trans hp.2.2) hNr.le
      have h2 : |((k + 1 : ℕ) : ℝ) / N * p.2 - (k : ℝ) / N * p.2| ≤ T / N := by
        have heq : ((k + 1 : ℕ) : ℝ) / N * p.2 - (k : ℝ) / N * p.2 = p.2 / N := by
          push_cast; field_simp [hNr.ne']; ring
        rw [heq, abs_of_nonneg (div_nonneg (hp.1.trans hp.2.1) hNr.le)]
        exact div_le_div_of_nonneg_right hp.2.2 hNr.le
      have hmax : dist (step (k + 1) p) (step k p) ≤ T / N := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_le h1 h2
      exact hmax.trans_lt hTN_lt
    have hgn : ‖g (step (k + 1) p) - g (step k p)‖ < 1 := by
      rw [← dist_eq_norm]
      exact hδ_uc _ (hstep_mem (k + 1) hk p hp) _ (hstep_mem k hk.le p hp) hdist
    have hnorm_sub : ‖ratio k p - 1‖ < 1 := by
      have hunit : ‖g (step k p)‖ = 1 := hg_unit _ (hstep_mem k hk.le p hp)
      have hconj_mul : starRingEnd ℂ (g (step k p)) * g (step k p) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]; norm_num
      have hfac : ratio k p - 1 =
          starRingEnd ℂ (g (step k p)) * (g (step (k + 1) p) - g (step k p)) := by
        dsimp only [ratio]; rw [mul_sub, hconj_mul]
      rw [hfac, norm_mul, RCLike.norm_conj, hunit, one_mul]
      exact hgn
    have hre_pos : 0 < (ratio k p).re := by
      have h1 : |(ratio k p - 1).re| ≤ ‖ratio k p - 1‖ := Complex.abs_re_le_norm _
      have h2 : (ratio k p - 1).re = (ratio k p).re - 1 := by simp
      rw [h2] at h1
      linarith [(abs_lt.mp (h1.trans_lt hnorm_sub)).1]
    exact Or.inl hre_pos
  let α : ℝ × ℝ → ℝ := fun p ↦ ∑ k ∈ Finset.range N, Complex.arg (ratio k p)
  refine ⟨α, ?_, ?_, ?_⟩
  · have hterm : ∀ k < N, ContinuousOn (fun p ↦ Complex.arg (ratio k p)) Δ := fun k hkN ↦ by
      have hstep_c1 : Continuous (step k) :=
        (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
      have hstep_c2 : Continuous (step (k + 1)) :=
        (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
      have hratio_c : ContinuousOn (ratio k) Δ :=
        (Complex.continuous_conj.comp_continuousOn
          (hg_cont.comp hstep_c1.continuousOn fun p hp ↦ hstep_mem k hkN.le p hp)).mul
          (hg_cont.comp hstep_c2.continuousOn fun p hp ↦ hstep_mem (k + 1) hkN p hp)
      intro p hp
      exact (Complex.continuousAt_arg (hratio_slit k hkN p hp)).comp_continuousWithinAt
        (hratio_c p hp)
    have hsum : ∀ m ≤ N,
        ContinuousOn (fun p ↦ ∑ k ∈ Finset.range m, Complex.arg (ratio k p)) Δ := by
      intro m hm
      induction m with
      | zero => simpa using continuousOn_const (c := (0 : ℝ)) (s := Δ)
      | succ m ih =>
        have heq : (fun p ↦ ∑ k ∈ Finset.range (m + 1), Complex.arg (ratio k p)) =
            fun p ↦ (∑ k ∈ Finset.range m, Complex.arg (ratio k p)) +
              Complex.arg (ratio m p) := funext fun p ↦ Finset.sum_range_succ _ m
        rw [heq]
        exact (ih (Nat.le_of_succ_le hm)).add (hterm m hm)
    exact hsum N le_rfl
  · dsimp only [α]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hs1 : step k (0, 0) = (0, 0) := by simp [step]
    have hs2 : step (k + 1) (0, 0) = (0, 0) := by simp [step]
    simp [ratio, hs1, hs2, hg0]
  · intro p hp
    have hratio_unit : ∀ k < N, ‖ratio k p‖ = 1 := fun k hk ↦ by
      dsimp only [ratio]
      rw [norm_mul, RCLike.norm_conj, hg_unit _ (hstep_mem k hk.le p hp),
        hg_unit _ (hstep_mem (k + 1) hk p hp), mul_one]
    have hexp_ratio : ∀ k < N,
        Complex.exp (Complex.I * (Complex.arg (ratio k p) : ℂ)) = ratio k p := fun k hk ↦ by
      have h := Complex.norm_mul_exp_arg_mul_I (ratio k p)
      rw [hratio_unit k hk, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h
    have hprod : Complex.exp (Complex.I * (α p : ℂ)) =
        ∏ k ∈ Finset.range N, ratio k p := by
      dsimp only [α]
      push_cast
      rw [Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun k hk ↦ hexp_ratio k (Finset.mem_range.mp hk)
    rw [hprod]
    have htel : ∀ m ≤ N, (∏ k ∈ Finset.range m, ratio k p) =
        starRingEnd ℂ (g (0, 0)) * g (step m p) := by
      intro m hm
      induction m with
      | zero =>
        have hs0 : step 0 p = (0, 0) := by simp [step]
        rw [Finset.prod_range_zero, hs0, hg0, map_one, mul_one]
      | succ m ih =>
        rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hm)]
        dsimp only [ratio]
        have hunit : ‖g (step m p)‖ = 1 := hg_unit _ (hstep_mem m (Nat.le_of_succ_le hm) p hp)
        have hcm : g (step m p) * starRingEnd ℂ (g (step m p)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]; norm_num
        calc starRingEnd ℂ (g (0, 0)) * g (step m p) *
              (starRingEnd ℂ (g (step m p)) * g (step (m + 1) p))
            = starRingEnd ℂ (g (0, 0)) * (g (step m p) * starRingEnd ℂ (g (step m p))) *
                g (step (m + 1) p) := by ring
          _ = starRingEnd ℂ (g (0, 0)) * g (step (m + 1) p) := by rw [hcm, mul_one]
    have hNstep : step N p = p := by
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      ext <;> simp [step, div_self hNr]
    rw [htel N le_rfl, hNstep, hg0, map_one, one_mul]

/-- A continuous real function `f` on `[0, T]` with `f 0 = 0` and `sin (f t) ≥ 0` everywhere on
`[0, T]` stays in `[0, π]`. -/
private theorem mem_Icc_zero_pi_of_sin_nonneg {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf0 : f 0 = 0)
    (hsin : ∀ t ∈ Icc 0 T, 0 ≤ Real.sin (f t)) :
    ∀ t ∈ Icc 0 T, f t ∈ Icc 0 Real.pi := by
  intro t ht
  constructor
  · by_contra hlt
    push Not at hlt
    set y := max (f t) (-Real.pi / 2)
    have hy_neg : y < 0 := max_lt hlt (by linarith [Real.pi_pos])
    have hy_ge : -Real.pi / 2 ≤ y := le_max_right _ _
    have hy_mem : y ∈ Icc (f t) (f 0) := ⟨le_max_left _ _, by linarith⟩
    obtain ⟨c, hc, hfc⟩ :=
      intermediate_value_Icc' ht.1 (hf.mono (Icc_subset_Icc le_rfl ht.2)) hy_mem
    have hsin_neg : Real.sin (f c) < 0 := by
      rw [hfc]
      have hneg : 0 < Real.sin (-y) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at hneg; linarith
    linarith [hsin c ⟨hc.1, hc.2.trans ht.2⟩]
  · by_contra hgt
    push Not at hgt
    set y := min (f t) (3 * Real.pi / 2)
    have hy_gt : Real.pi < y := lt_min hgt (by linarith [Real.pi_pos])
    have hy_le : y ≤ 3 * Real.pi / 2 := min_le_right _ _
    have hy_mem : y ∈ Icc (f 0) (f t) := ⟨by linarith [Real.pi_pos], min_le_left _ _⟩
    obtain ⟨c, hc, hfc⟩ :=
      intermediate_value_Icc ht.1 (hf.mono (Icc_subset_Icc le_rfl ht.2)) hy_mem
    have hsin_neg : Real.sin (f c) < 0 := by
      rw [hfc]
      have hshift : Real.sin y = -Real.sin (y - Real.pi) := by
        rw [← Real.sin_add_pi (y - Real.pi), sub_add_cancel]
      have hpos : 0 < Real.sin (y - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      linarith
    linarith [hsin c ⟨hc.1, hc.2.trans ht.2⟩]

/-! ### Part 3: Hopf's 1935 Umlaufsatz and sign match with `jordanSign` -/

/-- Base case of Hopf's Umlaufsatz: if `γ` is a `T`-periodic `C²` simple closed regular curve
minimizing `Im (γ t)` at `t = 0` with `γ'(0) ∈ (0, ∞)`, then `turningIntegral γ 0 T = 2π`. -/
private theorem turningIntegral_eq_two_pi_of_isMin_im {γ : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ T)
    (hreg : ∀ t, deriv γ t ≠ 0) (hinj : InjOn γ (Ico 0 T))
    (hmin : ∀ t, (γ 0).im ≤ (γ t).im) (hd0_re : 0 < (deriv γ 0).re)
    (hd0_im : (deriv γ 0).im = 0) :
    turningIntegral γ 0 T = 2 * Real.pi := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hdγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
  have hd_cont : Continuous (deriv γ) := hγ1.continuous_deriv le_rfl
  have hd_per : Function.Periodic (deriv γ) T :=
    periodic_deriv (hγ1.differentiable one_ne_zero) hper
  have he0 : (‖deriv γ 0‖⁻¹ : ℝ) • deriv γ 0 = 1 := by
    have hnorm : ‖deriv γ 0‖ = (deriv γ 0).re := by
      rw [Complex.norm_def, Complex.normSq_apply, hd0_im, mul_zero, add_zero,
        ← sq, Real.sqrt_sq hd0_re.le]
    apply Complex.ext
    · simp [Complex.real_smul, hnorm, inv_mul_cancel₀ hd0_re.ne']
    · simp [Complex.real_smul, hd0_im]
  -- Integral difference quotient `q (s, t) = ∫_0^1 γ'(s + τ (t - s)) dτ`.
  let q : ℝ × ℝ → ℂ := fun p ↦ ∫ τ in (0 : ℝ)..1, deriv γ (p.1 + τ * (p.2 - p.1))
  have hq_cont : Continuous q := by
    have hcomp :
        Continuous (fun r : (ℝ × ℝ) × ℝ ↦ deriv γ (r.1.1 + r.2 * (r.1.2 - r.1.1))) :=
      hd_cont.comp ((continuous_fst.comp continuous_fst).add
        (continuous_snd.mul ((continuous_snd.comp continuous_fst).sub
          (continuous_fst.comp continuous_fst))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp 0 1
  have hq_eq : ∀ s t : ℝ, γ t - γ s = ((t - s : ℝ) : ℂ) * q (s, t) := by
    intro s t
    have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ γ (s + x * (t - s)))
          (((t - s : ℝ) : ℂ) * deriv γ (s + τ * (t - s))) τ := fun τ _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ s + x * (t - s)) (t - s) τ := by
        simpa using ((hasDerivAt_id' τ).mul_const (t - s)).const_add s
      have hcomp := (hγ1.differentiable one_ne_zero (s + τ * (t - s))).hasDerivAt.scomp τ hlin
      rw [Complex.real_smul] at hcomp
      exact hcomp
    have hint :
        IntervalIntegrable (fun τ : ℝ ↦ ((t - s : ℝ) : ℂ) * deriv γ (s + τ * (t - s)))
          volume 0 1 :=
      (continuous_const.mul (hd_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const)))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [intervalIntegral.integral_const_mul] at hftc
    simpa [q] using hftc.symm
  have hq_diag : ∀ s : ℝ, q (s, s) = deriv γ s := fun s ↦ by simp [q]
  -- Hopf's secant map on `Δ = {(s, t) | 0 ≤ s ≤ t ≤ T}`.
  set Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
  let g : ℝ × ℝ → ℂ := fun p ↦
    if p.1 = p.2 then (‖deriv γ p.1‖⁻¹ : ℝ) • deriv γ p.1
    else if p.1 = 0 ∧ p.2 = T then -((‖deriv γ 0‖⁻¹ : ℝ) • deriv γ 0)
    else (‖γ p.2 - γ p.1‖⁻¹ : ℝ) • (γ p.2 - γ p.1)
  have hsec_ne :
      ∀ p ∈ Δ, p.1 ≠ p.2 → ¬(p.1 = 0 ∧ p.2 = T) → γ p.2 - γ p.1 ≠ 0 := by
    intro p hp hne hnot h0
    have heq : γ p.2 = γ p.1 := sub_eq_zero.mp h0
    rcases hp.2.2.eq_or_lt with h2T | h2lt
    · have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp.1 fun h ↦ hnot ⟨h.symm, h2T⟩
      have hp1_lt : p.1 < T := lt_of_le_of_ne (h2T ▸ hp.2.1) (h2T ▸ hne)
      rw [h2T, show γ T = γ 0 by simpa using hper 0] at heq
      exact hp1_pos.ne (hinj ⟨le_rfl, hT⟩ ⟨hp1_pos.le, hp1_lt⟩ heq)
    · exact hne (hinj ⟨hp.1, hp.2.1.trans_lt h2lt⟩ ⟨hp.1.trans hp.2.1, h2lt⟩ heq.symm)
  have hg_unit : ∀ p ∈ Δ, ‖g p‖ = 1 := by
    intro p hp
    dsimp only [g]
    split_ifs with h1 h2
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hreg p.1))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hreg p.1))]
    · rw [norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hreg 0))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hreg 0))]
    · have hne := hsec_ne p hp h1 h2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hg_cont : ContinuousOn g Δ := by
    intro p₀ hp₀
    by_cases h1 : p₀.1 = p₀.2
    · -- Diagonal case: locally equals `q p / ‖q p‖`.
      have hq0 : q p₀ ≠ 0 := by
        have hp_eq : p₀ = (p₀.1, p₀.1) := Prod.ext rfl h1.symm
        rw [hp_eq, hq_diag]; exact hreg p₀.1
      have hU : {p : ℝ × ℝ | p.2 - p.1 < T} ∈ 𝓝 p₀ :=
        (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const).mem_nhds
          (show p₀.2 - p₀.1 < T by linarith)
      have hcont_q : ContinuousAt (fun p : ℝ × ℝ ↦ (‖q p‖⁻¹ : ℝ) • q p) p₀ :=
        (hq_cont.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hq0)).smul hq_cont.continuousAt
      refine hcont_q.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with p hpU hpΔ
        dsimp only [g]
        by_cases heq : p.1 = p.2
        · simp only [heq, ↓reduceIte]
          have : p = (p.1, p.1) := Prod.ext rfl heq.symm
          rw [this, hq_diag]
        · have hnot : ¬(p.1 = 0 ∧ p.2 = T) := fun ⟨ha, hb⟩ ↦ by
            have : p.2 - p.1 < T := hpU
            linarith
          simp only [heq, hnot, ↓reduceIte, hq_eq p.1 p.2]
          have hpos : 0 < p.2 - p.1 := sub_pos.mpr (lt_of_le_of_ne hpΔ.2.1 heq)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv,
            Complex.real_smul, Complex.ofReal_mul]
          have hc : (((p.2 - p.1)⁻¹ : ℝ) : ℂ) * ((p.2 - p.1 : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
          calc (((p.2 - p.1)⁻¹ : ℝ) : ℂ) * ((‖q (p.1, p.2)‖⁻¹ : ℝ) : ℂ) *
                (((p.2 - p.1 : ℝ) : ℂ) * q (p.1, p.2))
              = (((p.2 - p.1)⁻¹ : ℝ) : ℂ) * ((p.2 - p.1 : ℝ) : ℂ) *
                  (((‖q (p.1, p.2)‖⁻¹ : ℝ) : ℂ) * q (p.1, p.2)) := by ring
            _ = (‖q p‖⁻¹ : ℝ) • q p := by
                rw [hc, one_mul]; rfl
      · dsimp only [g]; simp only [h1, ↓reduceIte]
        have : p₀ = (p₀.1, p₀.1) := Prod.ext rfl h1.symm
        rw [this, hq_diag]
    · by_cases h2 : p₀.1 = 0 ∧ p₀.2 = T
      · -- Corner `(0, T)`: locally equals `-q (p.1, p.2 - T) / ‖q (p.1, p.2 - T)‖`.
        let q' : ℝ × ℝ → ℂ := fun p ↦ q (p.1, p.2 - T)
        have hq'c : Continuous q' :=
          hq_cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
        have hq'0 : q' p₀ ≠ 0 := by
          have : (p₀.1, p₀.2 - T) = (0, 0) := Prod.ext h2.1 (by linarith [h2.2])
          dsimp only [q']; rw [this, hq_diag]; exact hreg 0
        have hU : {p : ℝ × ℝ | p.1 < p.2} ∈ 𝓝 p₀ :=
          (isOpen_lt continuous_fst continuous_snd).mem_nhds
            (show p₀.1 < p₀.2 by linarith [h2.1, h2.2])
        have hcont_q' :
            ContinuousAt (fun p : ℝ × ℝ ↦ -((‖q' p‖⁻¹ : ℝ) • q' p)) p₀ :=
          ((hq'c.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hq'0)).smul hq'c.continuousAt).neg
        refine hcont_q'.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with p hpU hpΔ
          dsimp only [g]
          simp only [ne_of_lt hpU, ↓reduceIte]
          by_cases hcor : p.1 = 0 ∧ p.2 = T
          · simp only [hcor, and_self, ↓reduceIte]
            have : (p.1, p.2 - T) = (0, 0) := Prod.ext hcor.1 (by linarith [hcor.2])
            dsimp only [q']; rw [this, hq_diag]
          · simp only [hcor, ↓reduceIte]
            have hper_eq : γ p.2 = γ (p.2 - T) := by
              simpa [sub_add_cancel] using hper (p.2 - T)
            rw [hper_eq, hq_eq p.1 (p.2 - T)]
            have hneg_t : p.2 - T - p.1 < 0 := by
              have hle : p.2 - T - p.1 ≤ 0 := by linarith [hpΔ.1, hpΔ.2.2]
              refine lt_of_le_of_ne hle fun h0 ↦ hcor ⟨?_, ?_⟩
              · linarith [hpΔ.1, hpΔ.2.2]
              · linarith [hpΔ.1, hpΔ.2.2]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonpos hneg_t.le, mul_inv,
              Complex.real_smul, Complex.ofReal_mul]
            have hc : (((-(p.2 - T - p.1))⁻¹ : ℝ) : ℂ) * ((p.2 - T - p.1 : ℝ) : ℂ) = -1 := by
              rw [← Complex.ofReal_mul, inv_neg, neg_mul, inv_mul_cancel₀ hneg_t.ne,
                Complex.ofReal_neg, Complex.ofReal_one]
            calc (((-(p.2 - T - p.1))⁻¹ : ℝ) : ℂ) * ((‖q' p‖⁻¹ : ℝ) : ℂ) *
                  (((p.2 - T - p.1 : ℝ) : ℂ) * q' p)
                = (((-(p.2 - T - p.1))⁻¹ : ℝ) : ℂ) * ((p.2 - T - p.1 : ℝ) : ℂ) *
                    (((‖q' p‖⁻¹ : ℝ) : ℂ) * q' p) := by ring
              _ = -((‖q' p‖⁻¹ : ℝ) • q' p) := by
                  rw [hc]; simp [Complex.real_smul]
        · dsimp only [g]; simp only [h2, hT.ne, and_self, ↓reduceIte]
          have : (p₀.1, p₀.2 - T) = (0, 0) := Prod.ext h2.1 (by linarith [h2.2])
          dsimp only [q']; rw [this, hq_diag]
      · -- Generic interior/edge point: `γ p.2 - γ p.1 ≠ 0` on a neighborhood.
        have hne0 := hsec_ne p₀ hp₀ h1 h2
        have hU : {p : ℝ × ℝ | p.1 ≠ p.2 ∧ ¬(p.1 = 0 ∧ p.2 = T)} ∈ 𝓝 p₀ := by
          have hO1 : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} :=
            isOpen_ne_fun continuous_fst continuous_snd
          have hO2 : IsOpen {p : ℝ × ℝ | ¬(p.1 = 0 ∧ p.2 = T)} := by
            have heq :
                {p : ℝ × ℝ | ¬(p.1 = 0 ∧ p.2 = T)} = ({(0, T)} : Set (ℝ × ℝ))ᶜ := by
              ext p; simp [Prod.ext_iff]
            rw [heq]; exact isClosed_singleton.isOpen_compl
          exact (hO1.inter hO2).mem_nhds ⟨h1, h2⟩
        have hsub_c : ContinuousAt (fun p : ℝ × ℝ ↦ γ p.2 - γ p.1) p₀ :=
          (hγ1.continuous.comp continuous_snd).continuousAt.sub
            (hγ1.continuous.comp continuous_fst).continuousAt
        have hcont_sec : ContinuousAt (fun p : ℝ × ℝ ↦
            (‖γ p.2 - γ p.1‖⁻¹ : ℝ) • (γ p.2 - γ p.1)) p₀ :=
          (hsub_c.norm.inv₀ (norm_ne_zero_iff.mpr hne0)).smul hsub_c
        refine hcont_sec.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds hU] with p hpU
          dsimp only [g]; simp only [hpU.1, hpU.2, ↓reduceIte]
        · dsimp only [g]; simp only [h1, h2, ↓reduceIte]
  have hg0 : g (0, 0) = 1 := by dsimp only [g]; simp only [↓reduceIte, he0]
  obtain ⟨α, hα_cont, hα0, hα_exp⟩ := exists_angleLift_triangle hT hg_cont hg_unit hg0
  have hexp_im : ∀ x : ℝ, (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := fun x ↦ by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have hexp_re : ∀ x : ℝ, (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := fun x ↦ by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  -- Along the left edge `(0, t)`: `sin (α (0, t)) ≥ 0`, hence `α (0, T) = π`.
  have hα_left : ∀ t ∈ Icc 0 T, α (0, t) ∈ Icc 0 Real.pi := by
    refine mem_Icc_zero_pi_of_sin_nonneg
      (hα_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨le_rfl, ht.1, ht.2⟩)
      hα0 fun t ht ↦ ?_
    have him := congrArg Complex.im (hα_exp (0, t) ⟨le_rfl, ht.1, ht.2⟩)
    rw [hexp_im] at him
    rw [him]
    dsimp only [g]
    split_ifs with h1 h2
    · rw [he0]; simp
    · rw [he0]; simp
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.sub_im]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sub_nonneg.mpr (hmin t))
  have hα_0T : α (0, T) = Real.pi := by
    have hmem := hα_left T (right_mem_Icc.mpr hT.le)
    have hexp := hα_exp (0, T) ⟨le_rfl, hT.le, le_rfl⟩
    have hg0T : g (0, T) = -1 := by
      dsimp only [g]; simp only [hT.ne, ↓reduceIte, and_self, he0]
    rw [hg0T] at hexp
    have hre := congrArg Complex.re hexp
    rw [hexp_re] at hre
    exact Real.injOn_cos hmem ⟨Real.pi_pos.le, le_rfl⟩ (by simpa [Real.cos_pi] using hre)
  -- Along the top edge `(s, T)`: `sin (α (s, T) - π) ≥ 0`, hence `α (T, T) = 2 * π`.
  have hα_top : ∀ s ∈ Icc 0 T, α (s, T) - Real.pi ∈ Icc 0 Real.pi := by
    refine mem_Icc_zero_pi_of_sin_nonneg
      ((hα_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (s : ℝ) (hs : s ∈ Icc 0 T) ↦ ⟨hs.1, hs.2, le_rfl⟩).sub continuousOn_const)
      (by simp [hα_0T]) fun s hs ↦ ?_
    have him := congrArg Complex.im (hα_exp (s, T) ⟨hs.1, hs.2, le_rfl⟩)
    rw [hexp_im] at him
    rw [Real.sin_sub_pi, him]
    have hle0 : (g (s, T)).im ≤ 0 := by
      dsimp only [g]
      split_ifs with h1 h2
      · have hT0 : deriv γ T = deriv γ 0 := by simpa using hd_per 0
        rw [h1, hT0, he0]; simp
      · rw [he0]; simp
      · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.sub_im]
        have hγT : γ T = γ 0 := by simpa using hper 0
        rw [hγT]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
          (sub_nonpos.mpr (hmin s))
    linarith
  have hα_TT : α (T, T) = 2 * Real.pi := by
    have hmem := hα_top T (right_mem_Icc.mpr hT.le)
    have hexp := hα_exp (T, T) ⟨hT.le, le_rfl, le_rfl⟩
    have hgTT : g (T, T) = 1 := by
      have hT0 : deriv γ T = deriv γ 0 := by simpa using hd_per 0
      dsimp only [g]; simp only [↓reduceIte, hT0, he0]
    rw [hgTT] at hexp
    have hre := congrArg Complex.re hexp
    rw [hexp_re] at hre
    simp only [Complex.one_re] at hre
    have hcos_sub : Real.cos (α (T, T) - Real.pi) = -1 := by
      rw [Real.cos_sub_pi]; linarith
    have heq : α (T, T) - Real.pi = Real.pi :=
      Real.injOn_cos hmem ⟨Real.pi_pos.le, le_rfl⟩ (by simpa [Real.cos_pi] using hcos_sub)
    linarith
  -- Restrict `α` to the diagonal `(t, t)` and apply `integral_angleDeriv_eq_sub_of_exp_lift`.
  have hdiag := integral_angleDeriv_eq_sub_of_exp_lift (w := deriv γ) (θ := fun t ↦ α (t, t))
    hT.le
    (fun t _ ↦ hdγ1.differentiable one_ne_zero t)
    (hdγ1.continuous_deriv le_rfl).continuousOn
    (fun t _ ↦ hreg t)
    (hα_cont.comp (continuousOn_id.prodMk continuousOn_id) fun t ht ↦ ⟨ht.1, le_rfl, ht.2⟩)
    (fun t ht ↦ by simpa [g] using (hα_exp (t, t) ⟨ht.1, le_rfl, ht.2⟩).symm)
  rw [turningIntegral_def, hdiag, hα_TT, hα0, sub_zero]

/-- Shifting a `T`-periodic `C²` curve preserves its turning integral on `[0, T]`. -/
private theorem turningIntegral_comp_add {γ : ℝ → ℂ} {T : ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ T) (s : ℝ) :
    turningIntegral (fun t ↦ γ (t + s)) 0 T = turningIntegral γ 0 T := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hdγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
  have hd_shift : deriv (fun t ↦ γ (t + s)) = fun t ↦ deriv γ (t + s) :=
    funext (deriv_comp_add (hγ1.differentiable one_ne_zero) s)
  have hdd_shift : deriv (deriv (fun t ↦ γ (t + s))) = fun t ↦ deriv (deriv γ) (t + s) := by
    rw [hd_shift]
    exact funext (deriv_comp_add (hdγ1.differentiable one_ne_zero) s)
  have hd_per : Function.Periodic (deriv γ) T :=
    periodic_deriv (hγ1.differentiable one_ne_zero) hper
  have hdd_per : Function.Periodic (deriv (deriv γ)) T :=
    periodic_deriv (hdγ1.differentiable one_ne_zero) hd_per
  have hang_per : Function.Periodic (angleDeriv (deriv γ)) T := fun t ↦ by
    simp only [angleDeriv_apply, hd_per t, hdd_per t]
  rw [turningIntegral_def, turningIntegral_def]
  have heq : (fun t ↦ angleDeriv (deriv (fun x ↦ γ (x + s))) t) =
      fun t ↦ angleDeriv (deriv γ) (t + s) := funext fun t ↦ by
    rw [angleDeriv_apply, angleDeriv_apply, hdd_shift, hd_shift]
  rw [heq, intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hang_per.intervalIntegral_add_eq s 0

/-- Reversing `t ↦ γ (T - t)` negates the turning integral on `[0, T]`. -/
private theorem turningIntegral_comp_sub {γ : ℝ → ℂ} {T : ℝ} (hγ : ContDiff ℝ 2 γ) :
    turningIntegral (fun t ↦ γ (T - t)) 0 T = -turningIntegral γ 0 T := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hdγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
  have hd_rev : deriv (fun t ↦ γ (T - t)) = fun t ↦ -deriv γ (T - t) :=
    funext (deriv_comp_sub (hγ1.differentiable one_ne_zero) T)
  have hdd_rev : deriv (deriv (fun t ↦ γ (T - t))) = fun t ↦ deriv (deriv γ) (T - t) := by
    rw [hd_rev]
    refine funext fun t ↦ ?_
    have hlin : HasDerivAt (fun x : ℝ ↦ T - x) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub T
    have h := ((hdγ1.differentiable one_ne_zero (T - t)).hasDerivAt.scomp t hlin).neg
    rw [neg_one_smul, neg_neg] at h
    exact h.deriv
  rw [turningIntegral_def, turningIntegral_def]
  have heq : (fun t ↦ angleDeriv (deriv (fun x ↦ γ (T - x))) t) =
      fun t ↦ -angleDeriv (deriv γ) (T - t) := funext fun t ↦ by
    rw [angleDeriv_apply, angleDeriv_apply, hdd_rev, hd_rev]
    simp only [map_neg, neg_mul, Complex.neg_im, norm_neg, neg_div]
  rw [heq, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left]
  simp

private theorem periodic_sub_floor_mem {T : ℝ} (hT : 0 < T) (x : ℝ) :
    x - (⌊x / T⌋ : ℝ) * T ∈ Ico 0 T := by
  have h1 : (⌊x / T⌋ : ℝ) ≤ x / T := Int.floor_le (x / T)
  have h2 : x / T < (⌊x / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / T)
  rw [le_div_iff₀ hT] at h1
  rw [div_lt_iff₀ hT] at h2
  exact ⟨by linarith, by linarith⟩

private theorem periodic_sub_int_mul {γ : ℝ → ℂ} {T : ℝ} (hper : Function.Periodic γ T)
    (x : ℝ) (k : ℤ) : γ (x - (k : ℝ) * T) = γ x := by
  have hsub : x = (x - (k : ℝ) * T) + (k : ℝ) * T := by ring
  conv_rhs => rw [hsub]
  exact (hper.int_mul k (x - (k : ℝ) * T)).symm

private theorem injOn_comp_add {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hinj : InjOn γ (Ico 0 T)) (s : ℝ) :
    InjOn (fun t ↦ γ (t + s)) (Ico 0 T) := by
  intro x hx y hy hxy
  let kx : ℤ := ⌊(x + s) / T⌋
  let ky : ℤ := ⌊(y + s) / T⌋
  have hux := periodic_sub_floor_mem hT (x + s)
  have huy := periodic_sub_floor_mem hT (y + s)
  have heqx := periodic_sub_int_mul hper (x + s) kx
  have heqy := periodic_sub_int_mul hper (y + s) ky
  have hdiff_eq := hinj hux huy (by rw [heqx, heqy]; exact hxy)
  have hkd : ((kx - ky : ℤ) : ℝ) * T = x - y := by push_cast; linarith
  have hk0 : kx - ky = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |((kx - ky : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (Int.one_le_abs hne)
    have hTle : T ≤ |x - y| := by
      have h := congrArg abs hkd
      rw [abs_mul, abs_of_pos hT] at h
      nlinarith
    have hlt : |x - y| < T := abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    linarith
  have hk0r : ((kx - ky : ℤ) : ℝ) = 0 := by exact_mod_cast hk0
  rw [hk0r, zero_mul] at hkd
  linarith

private theorem image_comp_add_uIcc {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (s : ℝ) :
    (fun t ↦ γ (t + s)) '' uIcc 0 T = γ '' uIcc 0 T := by
  rw [uIcc_of_le hT.le]
  ext w
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨(t + s) - (⌊(t + s) / T⌋ : ℝ) * T,
      Ico_subset_Icc_self (periodic_sub_floor_mem hT (t + s)),
      periodic_sub_int_mul hper (t + s) ⌊(t + s) / T⌋⟩
  · rintro ⟨t, _, rfl⟩
    refine ⟨(t - s) - (⌊(t - s) / T⌋ : ℝ) * T,
      Ico_subset_Icc_self (periodic_sub_floor_mem hT (t - s)), ?_⟩
    dsimp only
    have heq :
        (t - s) - (⌊(t - s) / T⌋ : ℝ) * T + s = t - (⌊(t - s) / T⌋ : ℝ) * T := by ring
    rw [heq]
    exact periodic_sub_int_mul hper t ⌊(t - s) / T⌋

/-- Period-shifting a `T`-periodic `C¹` closed curve preserves its winding number off the trace. -/
theorem windingNumber_comp_add {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ T) (s : ℝ)
    {z : ℂ} (hz : z ∉ γ '' uIcc 0 T) :
    Contour.windingNumber (fun t ↦ γ (t + s)) 0 T z = Contour.windingNumber γ 0 T z := by
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 T := contDiff_one_ac hγ
  have hγs_cd : ContDiff ℝ 1 (fun t ↦ γ (t + s)) :=
    hγ.comp (contDiff_id.add contDiff_const)
  have hγs_ac : AbsolutelyContinuousOnInterval (fun t ↦ γ (t + s)) 0 T :=
    contDiff_one_ac hγs_cd
  have hzs : z ∉ (fun t ↦ γ (t + s)) '' uIcc 0 T := by rwa [image_comp_add_uIcc hT hper s]
  have hd_shift : ∀ t : ℝ, deriv (fun x ↦ γ (x + s)) t = deriv γ (t + s) :=
    deriv_comp_add (hγ.differentiable one_ne_zero) s
  have hd_per : Function.Periodic (deriv γ) T :=
    periodic_deriv (hγ.differentiable one_ne_zero) hper
  rw [hγs_ac.windingNumber_eq_integral hzs, hγ_ac.windingNumber_eq_integral hz]
  congr 1
  have hfun : (fun t ↦ (γ (t + s) - z)⁻¹ * deriv (fun x ↦ γ (x + s)) t) =
      fun t ↦ (γ (t + s) - z)⁻¹ * deriv γ (t + s) := funext fun t ↦ by rw [hd_shift]
  rw [hfun]
  have hcomp :=
    intervalIntegral.integral_comp_add_right (f := fun t ↦ (γ t - z)⁻¹ * deriv γ t) (a := 0)
      (b := T) s
  rw [hcomp]
  have hf_per : Function.Periodic (fun t ↦ (γ t - z)⁻¹ * deriv γ t) T := fun t ↦ by
    simp only [hper t, hd_per t]
  simpa [add_comm] using hf_per.intervalIntegral_add_eq s 0

/-- Shifting a `T`-periodic `C¹` curve preserves `Contour.jordanSign`. -/
private theorem jordanSign_comp_add {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ T) (s : ℝ) :
    Contour.jordanSign (fun t ↦ γ (t + s)) 0 T = Contour.jordanSign γ 0 T := by
  have himg := image_comp_add_uIcc hT hper s
  have hP : ∀ c : ℂ,
      ((filledHull ((fun t ↦ γ (t + s)) '' uIcc 0 T) \
            ((fun t ↦ γ (t + s)) '' uIcc 0 T)).Nonempty ∧
        ∀ z ∈ filledHull ((fun t ↦ γ (t + s)) '' uIcc 0 T) \
            ((fun t ↦ γ (t + s)) '' uIcc 0 T),
          Contour.windingNumber (fun t ↦ γ (t + s)) 0 T z = c) ↔
      ((filledHull (γ '' uIcc 0 T) \ (γ '' uIcc 0 T)).Nonempty ∧
        ∀ z ∈ filledHull (γ '' uIcc 0 T) \ (γ '' uIcc 0 T),
          Contour.windingNumber γ 0 T z = c) := fun c ↦ by
    rw [himg]
    refine and_congr Iff.rfl (forall₂_congr fun z hz ↦ ?_)
    rw [windingNumber_comp_add hT hγ hper s hz.2]
  have hite : ∀ {p q : Prop} {dp : Decidable p} {dq : Decidable q} {a b c d : ℤ},
      (p ↔ q) → a = c → b = d → @ite ℤ p dp a b = @ite ℤ q dq c d := by
    intro p q dp dq a b c d hpq hac hbd
    cases dp <;> cases dq <;> simp_all
  rw [Contour.jordanSign_def, Contour.jordanSign_def]
  exact hite (hP 1) rfl (hite (hP (-1)) rfl rfl)

/-- **Hopf's Umlaufsatz with exact Jordan orientation sign**: for any `T`-periodic (`T > 0`) `C²`
regular simple closed curve `γ : ℝ → ℂ`,
`turningIntegral γ 0 T = 2 * π * (Contour.jordanSign γ 0 T : ℝ)`. -/
theorem turningIntegral_eq_two_pi_mul_jordanSign {γ : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ T)
    (hreg : ∀ t, deriv γ t ≠ 0) (hinj : InjOn γ (Ico 0 T)) :
    turningIntegral γ 0 T = 2 * Real.pi * (Contour.jordanSign γ 0 T : ℝ) := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  -- Pick `t₀ ∈ [0, T]` minimizing `Im (γ t)`.
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr hT.le⟩ (Complex.continuous_im.comp hγ1.continuous).continuousOn
  have hmin_all : ∀ t : ℝ, (γ t₀).im ≤ (γ t).im := fun t ↦ by
    rw [← periodic_sub_int_mul hper t ⌊t / T⌋]
    exact ht₀_min (Ico_subset_Icc_self (periodic_sub_floor_mem hT t))
  have hd_im0 : (deriv γ t₀).im = 0 := by
    have hloc : IsLocalMin (fun t ↦ (γ t).im) t₀ := Filter.Eventually.of_forall hmin_all
    have h0 : deriv (fun t ↦ (γ t).im) t₀ = 0 := hloc.deriv_eq_zero
    have hd := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀
      (hγ1.differentiable one_ne_zero t₀).hasDerivAt).deriv
    change deriv (fun t ↦ (γ t).im) t₀ = (deriv γ t₀).im at hd
    linarith
  have hd_re_ne : (deriv γ t₀).re ≠ 0 := fun hre ↦
    hreg t₀ (Complex.ext hre hd_im0)
  -- Helper proving the positive-derivative case (`0 < (deriv γ t₀).re`).
  have hpos_case : ∀ {η : ℝ → ℂ} {s₀ : ℝ},
      ContDiff ℝ 2 η → Function.Periodic η T → (∀ t, deriv η t ≠ 0) →
      InjOn η (Ico 0 T) → (∀ t, (η s₀).im ≤ (η t).im) →
      0 < (deriv η s₀).re → (deriv η s₀).im = 0 →
      turningIntegral η 0 T = 2 * Real.pi * (Contour.jordanSign η 0 T : ℝ) := by
    intro η s₀ hη hηper hηreg hηinj hηmin hηre hηim
    have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
    -- Shift by `s₀` to apply Hopf's Umlaufsatz.
    let η₁ : ℝ → ℂ := fun t ↦ η (t + s₀)
    have hη₁_inj : InjOn η₁ (Ico 0 T) := injOn_comp_add hT hηper hηinj s₀
    have hη₁_d : ∀ t, deriv η₁ t = deriv η (t + s₀) :=
      deriv_comp_add (hη1.differentiable one_ne_zero) s₀
    have hturn : turningIntegral η 0 T = 2 * Real.pi := by
      rw [← turningIntegral_comp_add hη hηper s₀]
      exact turningIntegral_eq_two_pi_of_isMin_im hT
        (hη.comp (contDiff_id.add contDiff_const))
        (fun t ↦ by show η (t + T + s₀) = η (t + s₀); rw [show t + T + s₀ = t + s₀ + T by ring,
          hηper])
        (fun t ↦ by rw [hη₁_d]; exact hηreg _)
        hη₁_inj (fun t ↦ by simpa [η₁] using hηmin (t + s₀))
        (by rw [hη₁_d, zero_add]; exact hηre) (by rw [hη₁_d, zero_add]; exact hηim)
    -- Shift by `s₀ - T / 2` so the minimum lies at the interior point `T / 2 ∈ (0, T)`.
    let η₂ : ℝ → ℂ := fun t ↦ η (t + (s₀ - T / 2))
    have hη₂_cd : ContDiff ℝ 1 η₂ := hη1.comp (contDiff_id.add contDiff_const)
    have hη₂_ac : AbsolutelyContinuousOnInterval η₂ 0 T := contDiff_one_ac hη₂_cd
    have hη₂_cl : η₂ 0 = η₂ T := by
      dsimp only [η₂]
      rw [show T + (s₀ - T / 2) = (0 + (s₀ - T / 2)) + T by ring, hηper]
    have hη₂_inj : InjOn η₂ (Ico 0 T) := injOn_comp_add hT hηper hηinj (s₀ - T / 2)
    have hη₂_dmid : HasDerivAt η₂ (deriv η s₀) (T / 2) := by
      have hlin : HasDerivAt (fun x : ℝ ↦ x + (s₀ - T / 2)) 1 (T / 2) :=
        (hasDerivAt_id' (T / 2)).add_const (s₀ - T / 2)
      have hmid_pt : T / 2 + (s₀ - T / 2) = s₀ := by ring
      have h :=
        (hη1.differentiable one_ne_zero (T / 2 + (s₀ - T / 2))).hasDerivAt.scomp (T / 2) hlin
      rw [one_smul, hmid_pt] at h
      exact h
    have hjs2 : Contour.jordanSign η₂ 0 T = 1 := by
      rcases hη₂_ac.jordanSign_eq_one_or_neg_one hT hη₂_cl hη₂_inj with h1 | hn1
      · exact h1
      · exfalso
        have hev := hη₂_ac.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt hη₂_cl
          hη₂_inj ⟨by linarith, by linarith⟩ hη₂_dmid (hηreg s₀)
        rw [hn1] at hev
        obtain ⟨h, hh_mem, hh_pos⟩ := (hev.and self_mem_nhdsWithin).exists
        have hfill_sub : filledHull (η₂ '' uIcc 0 T) ⊆ {w : ℂ | (η s₀).im ≤ w.im} := by
          have hne_img : (η₂ '' uIcc 0 T).Nonempty := ⟨η₂ 0, 0, left_mem_uIcc, rfl⟩
          refine (filledHull_subset_closedConvexHull hne_img).trans ?_
          refine closedConvexHull_min ?_ ?_ (isClosed_le continuous_const Complex.continuous_im)
          · rintro _ ⟨t, _, rfl⟩; exact hηmin _
          · intro x hx y hy a b ha hb hab
            have hx' : (η s₀).im ≤ x.im := hx
            have hy' : (η s₀).im ≤ y.im := hy
            change (η s₀).im ≤ (a • x + b • y).im
            simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            calc (η s₀).im = (a + b) * (η s₀).im := by rw [hab, one_mul]
              _ = a * (η s₀).im + b * (η s₀).im := by ring
              _ ≤ a * x.im + b * y.im :=
                add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
        have hmem_im := hfill_sub hh_mem.1.1
        change (η s₀).im ≤ _ at hmem_im
        have hmid : η₂ (T / 2) = η s₀ := by dsimp only [η₂]; congr 1; ring
        rw [hmid] at hmem_im
        simp only [Int.cast_neg, Int.cast_one, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          add_zero, zero_add] at hmem_im
        nlinarith [hh_pos, hηre]
    have hjs : Contour.jordanSign η 0 T = 1 := by
      rw [← jordanSign_comp_add hT hη1 hηper (s₀ - T / 2)]; exact hjs2
    rw [hturn, hjs]; simp
  rcases lt_or_gt_of_ne hd_re_ne with hneg | hpos
  · -- Negative case: apply `hpos_case` to the reversed curve `t ↦ γ (T - t)`.
    let η : ℝ → ℂ := fun t ↦ γ (T - t)
    have hη_cd : ContDiff ℝ 2 η := hγ.comp (contDiff_const.sub contDiff_id)
    have hη_per : Function.Periodic η T := fun t ↦ by
      dsimp only [η]
      have h : T - t = (T - (t + T)) + T := by ring
      conv_rhs => rw [h]
      exact (hper _).symm
    have hη_d : ∀ t, deriv η t = -deriv γ (T - t) :=
      deriv_comp_sub (hγ1.differentiable one_ne_zero) T
    have hη_reg : ∀ t, deriv η t ≠ 0 :=
      fun t ↦ by rw [hη_d]; exact neg_ne_zero.mpr (hreg _)
    have hη_inj : InjOn η (Ico 0 T) := by
      intro x hx y hy hxy
      rcases hx.1.eq_or_lt with hx0 | hxpos
      · rcases hy.1.eq_or_lt with hy0 | hypos
        · linarith
        · exfalso
          have h0 : γ 0 = γ (T - y) := by
            have hT0 : γ T = γ 0 := by simpa using hper 0
            dsimp only [η] at hxy
            rwa [← hx0, sub_zero, hT0] at hxy
          have := hinj ⟨le_rfl, hT⟩ ⟨by linarith [hy.2], by linarith⟩ h0
          linarith [hy.2]
      · rcases hy.1.eq_or_lt with hy0 | hypos
        · exfalso
          have h0 : γ (T - x) = γ 0 := by
            have hT0 : γ T = γ 0 := by simpa using hper 0
            dsimp only [η] at hxy
            rwa [← hy0, sub_zero, hT0] at hxy
          have := hinj ⟨by linarith [hx.2], by linarith⟩ ⟨le_rfl, hT⟩ h0
          linarith [hx.2]
        · have := hinj ⟨by linarith [hx.2], by linarith⟩
            ⟨by linarith [hy.2], by linarith⟩ hxy
          linarith
    have hpos_η := hpos_case hη_cd hη_per hη_reg hη_inj
      (s₀ := T - t₀) (fun t ↦ by simpa [η] using hmin_all (T - t))
      (by rw [hη_d, sub_sub_cancel]; simp [hneg])
      (by rw [hη_d, sub_sub_cancel]; simp [hd_im0])
    have hturn_rev : turningIntegral η 0 T = -turningIntegral γ 0 T :=
      turningIntegral_comp_sub hγ
    have hγ_ac : AbsolutelyContinuousOnInterval γ 0 T := contDiff_one_ac hγ1
    have hjs_rev : Contour.jordanSign η 0 T = -Contour.jordanSign γ 0 T := by
      simpa [η, zero_add] using hγ_ac.jordanSign_comp_sub
    rw [hturn_rev, hjs_rev, Int.cast_neg] at hpos_η
    linarith
  · exact hpos_case hγ hper hreg hinj hmin_all hpos hd_im0

end TauCeti
