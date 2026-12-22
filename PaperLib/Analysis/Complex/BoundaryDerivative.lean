/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Walsh–Sewell / Tamrazov Boundary Derivative Theorem on the Unit Disk

Elementary proof of the Walsh–Sewell / Tamrazov boundary derivative theorem on the unit disk
`Metric.ball (0 : ℂ) 1`: if `σ : ℂ → ℂ` is continuous on `Metric.closedBall (0 : ℂ) 1`,
holomorphic on `Metric.ball (0 : ℂ) 1`, and differentiable along the unit circle
`Metric.sphere (0 : ℂ) 1` on a relatively open neighborhood `U` of `Z₀` with continuous boundary
derivative `g` on `U`, then `deriv σ` converges to `g Z₀` as the interior point approaches `Z₀`
through `Metric.ball (0 : ℂ) 1`. Consequently, `derivExt σ g` is continuous on `ball 0 1 ∪ U`,
`σ` satisfies the solid complex derivative `HasDerivWithinAt σ (g Z₀) (closedBall 0 1) Z₀`, and
the chord-difference quotient `chordQuotient σ g` is jointly continuous on
`(ball 0 1 ∪ U) ×ˢ (ball 0 1 ∪ U)`.

## Main declarations

* `Complex.derivExt`, `Complex.derivExt_def`, `Complex.derivExt_of_mem_ball`,
  `Complex.derivExt_of_notMem_ball`, `Complex.derivExt_of_mem_compl_ball`,
  `Complex.derivExt_of_mem_sphere`: piecewise extension of `deriv σ` on `Metric.ball (0 : ℂ) 1`
  by `g` on its complement.
* `Complex.chordQuotient`, `Complex.chordQuotient_def`, `Complex.chordQuotient_self`,
  `Complex.chordQuotient_of_eq`, `Complex.chordQuotient_of_ne`, `Complex.chordQuotient_symm`:
  extended difference quotient `(σ S - σ Z) / (S - Z)` with diagonal value `derivExt σ g S`.
* `Complex.tendsto_deriv_nhdsWithin_ball_of_hasDerivWithinAt_sphere`: Walsh–Sewell / Tamrazov
  boundary convergence `Tendsto (deriv σ) (𝓝[Metric.ball (0 : ℂ) 1] Z₀) (𝓝 (g Z₀))`.
* `Complex.continuousOn_derivExt_ball_union`, `Complex.continuousOn_derivExt_ball_union_of_isOpen`,
  `Complex.continuousOn_derivExt_closedBall`: continuity of `derivExt σ g` on `ball 0 1 ∪ U`.
* `Complex.sub_eq_mul_integral_derivExt_of_continuousOn`,
  `Complex.sub_eq_mul_integral_derivExt_closedBall`, `Complex.chordQuotient_eq_integral_derivExt`:
  segment-integral representation along `t ↦ (1 - t) • Z + t • S` via strict convexity of the
  closed unit disk.
* `Complex.hasDerivWithinAt_closedBall_of_hasDerivWithinAt_sphere`,
  `Complex.hasDerivWithinAt_closedBall_of_sphere`: solid complex derivative on `closedBall 0 1`.
* `Complex.continuousOn_chordQuotient_of_continuousOn_derivExt`,
  `Complex.continuousOn_chordQuotient_ball_union`,
  `Complex.continuousOn_chordQuotient_ball_union_of_isOpen`,
  `Complex.continuousOn_chordQuotient_closedBall`: joint continuity of `chordQuotient σ g`.
* Positive witness (`Complex.walshSewell_polynomial_witness`) and sharpness counterexamples
  (`Complex.not_tendsto_deriv_of_not_continuousOn_closedBall`,
  `Complex.not_tendsto_deriv_of_not_continuousOn_circleDeriv`).

## References

* S. V. Gryshchuk, S. A. Plaksa, *A hypercomplex method for solving piecewise continuous
  biharmonic problem in domains with corner points*, arXiv:2504.17351 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval Real

namespace Complex

/-! ### Section 1: Derivative Extension and Chord-Quotient Definitions -/

section Definitions

/-- Extension of `deriv σ` on the open unit disk `Metric.ball (0 : ℂ) 1` by `g` outside it. -/
def derivExt (σ g : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical exact if z ∈ Metric.ball (0 : ℂ) 1 then deriv σ z else g z

/-- Definitional unfolding for `Complex.derivExt`. -/
theorem derivExt_def (σ g : ℂ → ℂ) (z : ℂ) :
    derivExt σ g z = by
      classical exact if z ∈ Metric.ball (0 : ℂ) 1 then deriv σ z else g z := rfl

@[simp, grind =]
theorem derivExt_of_mem_ball {σ g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    derivExt σ g z = deriv σ z := by
  classical simp [derivExt_def, hz]

@[simp, grind =]
theorem derivExt_of_notMem_ball {σ g : ℂ → ℂ} {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    derivExt σ g z = g z := by
  classical simp [derivExt_def, hz]

/-- Evaluation of `Complex.derivExt` on the complement `(Metric.ball (0 : ℂ) 1)ᶜ`. -/
theorem derivExt_of_mem_compl_ball {σ g : ℂ → ℂ} {z : ℂ} (hz : z ∈ (Metric.ball (0 : ℂ) 1)ᶜ) :
    derivExt σ g z = g z :=
  derivExt_of_notMem_ball hz

/-- Evaluation of `Complex.derivExt` on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem derivExt_of_mem_sphere {σ g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    derivExt σ g z = g z :=
  derivExt_of_notMem_ball (Set.disjoint_left.mp sphere_disjoint_ball hz)

/-- Difference quotient `(σ S - σ Z) / (S - Z)` extended to the diagonal `S = Z` via
`Complex.derivExt σ g S`. -/
def chordQuotient (σ g : ℂ → ℂ) (S Z : ℂ) : ℂ :=
  if S = Z then derivExt σ g S else (σ S - σ Z) / (S - Z)

/-- Definitional unfolding for `Complex.chordQuotient`. -/
theorem chordQuotient_def (σ g : ℂ → ℂ) (S Z : ℂ) :
    chordQuotient σ g S Z = if S = Z then derivExt σ g S else (σ S - σ Z) / (S - Z) := rfl

@[simp, grind =]
theorem chordQuotient_self (σ g : ℂ → ℂ) (S : ℂ) :
    chordQuotient σ g S S = derivExt σ g S :=
  ite_eq_left rfl

/-- Evaluation of `Complex.chordQuotient` when `S = Z`. -/
theorem chordQuotient_of_eq {σ g : ℂ → ℂ} {S Z : ℂ} (h : S = Z) :
    chordQuotient σ g S Z = derivExt σ g S :=
  ite_eq_left h

@[simp, grind =]
theorem chordQuotient_of_ne {σ g : ℂ → ℂ} {S Z : ℂ} (h : S ≠ Z) :
    chordQuotient σ g S Z = (σ S - σ Z) / (S - Z) :=
  ite_eq_right h

/-- Symmetry of `Complex.chordQuotient` in its two arguments. -/
theorem chordQuotient_symm (σ g : ℂ → ℂ) (S Z : ℂ) :
    chordQuotient σ g S Z = chordQuotient σ g Z S := by
  by_cases h : S = Z
  · subst h; rfl
  · rw [chordQuotient_of_ne h, chordQuotient_of_ne (Ne.symm h)]
    have h1 : S - Z ≠ 0 := sub_ne_zero.mpr h
    have h2 : Z - S ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1, h2]; ring

end Definitions

/-! ### Section 2: Circle Estimates, Conjugate Integral Identity, and Poisson Derivative -/

section Helpers

private def poissonCircleDeriv (w : ℂ) (θ : ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ poissonKernel 0 w (circleMap 0 1 t)) θ

private lemma norm_circleMap_sub_one (t : ℝ) :
    ‖circleMap 0 1 t - 1‖ = 2 * |Real.sin (t / 2)| := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.norm_eq_sqrt_sq_add_sq]
  have hre : (Complex.exp (t * Complex.I) - 1).re = Real.cos t - 1 := by
    rw [sub_re, Complex.exp_ofReal_mul_I_re, one_re]
  have him : (Complex.exp (t * Complex.I) - 1).im = Real.sin t := by
    rw [sub_im, Complex.exp_ofReal_mul_I_im, one_im, sub_zero]
  rw [hre, him]
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith [Real.cos_sq_add_sin_sq (t / 2)]
  have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h2 := Real.sin_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    exact h2
  have hsq : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [hcos, hsin]; simp only [mul_pow, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq (t / 2)]
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma two_div_pi_mul_abs_le_norm_circleMap_sub_one {t : ℝ} (ht : |t| ≤ Real.pi) :
    (2 / Real.pi) * |t| ≤ ‖circleMap 0 1 t - 1‖ := by
  rw [norm_circleMap_sub_one]
  have hhalf : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hsin : (2 / Real.pi) * |t / 2| ≤ |Real.sin (t / 2)| := by
    rcases le_total 0 (t / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by rw [abs_of_nonneg h] at hhalf; linarith [Real.pi_pos]))]
      exact Real.mul_le_sin h (by rwa [abs_of_nonneg h] at hhalf)
    · have hn : 0 ≤ -(t / 2) := neg_nonneg.mpr h
      have hle : -(t / 2) ≤ Real.pi / 2 := by rwa [abs_of_nonpos h] at hhalf
      rw [abs_of_nonpos h, ← abs_neg, ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith [Real.pi_pos]))]
      exact Real.mul_le_sin hn hle
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin; linarith

private lemma two_div_pi_mul_abs_le_norm_circleMap_sub {θ φ : ℝ} (h : |θ - φ| ≤ Real.pi) :
    (2 / Real.pi) * |θ - φ| ≤ ‖circleMap 0 1 θ - circleMap 0 1 φ‖ := by
  have hfac : circleMap 0 1 θ - circleMap 0 1 φ =
      circleMap 0 1 φ * (circleMap 0 1 (θ - φ) - 1) := by
    simp only [circleMap_zero, ofReal_one, one_mul, ofReal_sub, sub_mul, mul_sub, mul_one,
      ← Complex.exp_add]
    ring_nf
  rw [hfac, norm_mul, norm_circleMap_zero, abs_one, one_mul]
  exact two_div_pi_mul_abs_le_norm_circleMap_sub_one h

private lemma norm_circleMap_sub_le (θ φ : ℝ) :
    ‖circleMap 0 1 θ - circleMap 0 1 φ‖ ≤ |θ - φ| := by
  have hlip : LipschitzWith 1 (circleMap 0 1) := by simpa using lipschitzWith_circleMap 0 1
  simpa [dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul θ φ

private lemma conj_mul_div_sub_sq_eq {ζ w : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ζ * starRingEnd ℂ w / (1 - starRingEnd ℂ w * ζ) ^ 2 =
      starRingEnd ℂ (w * ζ / (ζ - w) ^ 2) := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ_norm]; exact one_pos)
  have hζ_conj : starRingEnd ℂ ζ = ζ⁻¹ := by
    have hmul : ζ * starRingEnd ℂ ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm, one_pow, Complex.ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hden : 1 - starRingEnd ℂ w * ζ ≠ 0 := by
    intro h0
    have h1 : 1 = starRingEnd ℂ w * ζ := sub_eq_zero.mp h0
    have hnorm : ‖starRingEnd ℂ w * ζ‖ = 1 := by rw [← h1, norm_one]
    rw [norm_mul, Complex.norm_conj, hζ_norm, mul_one] at hnorm
    exact (mem_ball_zero_iff.mp hw).ne hnorm
  have hsub_eq : starRingEnd ℂ ζ - starRingEnd ℂ w = (1 - starRingEnd ℂ w * ζ) / ζ := by
    rw [hζ_conj]; field_simp [hζ_ne]
  rw [map_div₀, map_mul, map_pow, map_sub, hsub_eq, hζ_conj]
  field_simp [hζ_ne, hden]

private lemma hasDerivAt_poissonKernel_circleMap {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ poissonKernel 0 w (circleMap 0 1 t))
      (2 * (w * circleMap 0 1 θ / (circleMap 0 1 θ - w) ^ 2).im) θ := by
  let h : ℂ → ℂ := fun z ↦ (z + w) / (z - w)
  have hne : circleMap 0 1 θ - w ≠ 0 := sub_ne_zero.mpr (circleMap_ne_mem_ball hw θ)
  have hh : HasDerivAt h (-2 * w / (circleMap 0 1 θ - w) ^ 2) (circleMap 0 1 θ) := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z + w) 1 (circleMap 0 1 θ) :=
      (hasDerivAt_id (circleMap 0 1 θ)).add_const w
    have h2 : HasDerivAt (fun z : ℂ ↦ z - w) 1 (circleMap 0 1 θ) :=
      (hasDerivAt_id (circleMap 0 1 θ)).sub_const w
    refine (h1.div h2 hne).congr_deriv ?_
    field_simp [hne]; ring
  have hcomp : HasDerivAt (fun t : ℝ ↦ h (circleMap 0 1 t))
      ((circleMap 0 1 θ * Complex.I) * (-2 * w / (circleMap 0 1 θ - w) ^ 2)) θ :=
    hh.scomp θ (hasDerivAt_circleMap 0 1 θ)
  have hre : HasDerivAt (fun t : ℝ ↦ (h (circleMap 0 1 t)).re)
      (((circleMap 0 1 θ * Complex.I) * (-2 * w / (circleMap 0 1 θ - w) ^ 2)).re) θ := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hcomp
  have hfun : (fun t : ℝ ↦ poissonKernel 0 w (circleMap 0 1 t)) =
      fun t : ℝ ↦ (h (circleMap 0 1 t)).re := by
    ext t; rw [poissonKernel_eq_re_herglotzRieszKernel]; simp [h, herglotzRieszKernel_def]
  have hval : ((circleMap 0 1 θ * Complex.I) * (-2 * w / (circleMap 0 1 θ - w) ^ 2)).re =
      2 * (w * circleMap 0 1 θ / (circleMap 0 1 θ - w) ^ 2).im := by
    have hmul : (circleMap 0 1 θ * Complex.I) * (-2 * w / (circleMap 0 1 θ - w) ^ 2) =
        (-2 * Complex.I) * (w * circleMap 0 1 θ / (circleMap 0 1 θ - w) ^ 2) := by ring
    rw [hmul, mul_re]; simp
  rw [hfun, ← hval]; exact hre

private lemma hasDerivAt_poissonKernel_circleMap_explicit {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ poissonKernel 0 w (circleMap 0 1 t))
      (-(1 - ‖w‖ ^ 2) * (2 * (w.re * Real.sin θ - w.im * Real.cos θ)) /
        ‖circleMap 0 1 θ - w‖ ^ 4) θ := by
  let D : ℝ → ℝ := fun t ↦ (Real.cos t - w.re) ^ 2 + (Real.sin t - w.im) ^ 2
  have hD_eq : ∀ t : ℝ, D t = ‖circleMap 0 1 t - w‖ ^ 2 := fun t ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [D, circleMap_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  have hD_pos : 0 < D θ := by
    rw [hD_eq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (circleMap_ne_mem_ball hw θ)))
  have hD_deriv : HasDerivAt D (2 * (w.re * Real.sin θ - w.im * Real.cos θ)) θ := by
    have hc := (Real.hasDerivAt_cos θ).sub_const w.re
    have hs := (Real.hasDerivAt_sin θ).sub_const w.im
    refine ((hc.pow 2).add (hs.pow 2)).congr_deriv ?_; ring
  have hinv : HasDerivAt (fun t : ℝ ↦ (1 - ‖w‖ ^ 2) * (D t)⁻¹)
      ((1 - ‖w‖ ^ 2) * (-(2 * (w.re * Real.sin θ - w.im * Real.cos θ)) / (D θ) ^ 2)) θ :=
    (hD_deriv.inv hD_pos.ne').const_mul (1 - ‖w‖ ^ 2)
  have hfun : (fun t : ℝ ↦ poissonKernel 0 w (circleMap 0 1 t)) =
      fun t : ℝ ↦ (1 - ‖w‖ ^ 2) * (D t)⁻¹ := by
    ext t
    rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_one, one_pow, hD_eq,
      div_eq_mul_inv]
  rw [hfun]; refine hinv.congr_deriv ?_; rw [hD_eq]; ring

private lemma abs_poissonCircleDeriv_le {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (θ : ℝ) :
    |poissonCircleDeriv w θ| ≤ 2 * (1 - ‖w‖ ^ 2) / ‖circleMap 0 1 θ - w‖ ^ 4 := by
  rw [poissonCircleDeriv, (hasDerivAt_poissonKernel_circleMap_explicit hw θ).deriv]
  have hnorm_w : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hden_pos : 0 < ‖circleMap 0 1 θ - w‖ ^ 4 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (circleMap_ne_mem_ball hw θ))) 4
  have htrig : |w.re * Real.sin θ - w.im * Real.cos θ| ≤ 1 := by
    have hsq : (w.re * Real.sin θ - w.im * Real.cos θ) ^ 2 ≤ 1 ^ 2 := by
      have hid : (w.re * Real.sin θ - w.im * Real.cos θ) ^ 2 +
          (w.re * Real.cos θ + w.im * Real.sin θ) ^ 2 =
          (w.re ^ 2 + w.im ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hw_sq, Real.sin_sq_add_cos_sq, mul_one] at hid
      nlinarith [sq_nonneg (w.re * Real.cos θ + w.im * Real.sin θ), norm_nonneg w]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
  rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_neg, abs_of_pos h1w, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  calc (1 - ‖w‖ ^ 2) * (2 * |w.re * Real.sin θ - w.im * Real.cos θ|)
      ≤ (1 - ‖w‖ ^ 2) * (2 * 1) := by gcongr
    _ = 2 * (1 - ‖w‖ ^ 2) := by ring

private lemma periodic_poissonCircleDeriv (w : ℂ) :
    Function.Periodic (poissonCircleDeriv w) (2 * Real.pi) := fun θ ↦ by
  have hfun : (fun t : ℝ ↦ poissonKernel 0 w (circleMap 0 1 (t + 2 * Real.pi))) =
      fun t : ℝ ↦ poissonKernel 0 w (circleMap 0 1 t) := by
    ext t; rw [periodic_circleMap 0 1 t]
  have h := deriv_comp_add_const (fun t : ℝ ↦ poissonKernel 0 w (circleMap 0 1 t))
    (2 * Real.pi) θ
  rw [hfun] at h; exact h.symm

private lemma continuous_poissonCircleDeriv {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous (poissonCircleDeriv w) := by
  have heq : poissonCircleDeriv w =
      fun t : ℝ ↦ 2 * (w * circleMap 0 1 t / (circleMap 0 1 t - w) ^ 2).im := by
    ext t; exact (hasDerivAt_poissonKernel_circleMap hw t).deriv
  rw [heq]
  refine continuous_const.mul (Complex.continuous_im.comp ?_)
  exact Continuous.div (continuous_const.mul (continuous_circleMap 0 1))
    (((continuous_circleMap 0 1).sub continuous_const).pow 2)
    fun t ↦ pow_ne_zero 2 (sub_ne_zero.mpr (circleMap_ne_mem_ball hw t))

private lemma diffContOnCl_conj_cauchy_kernel {σ : ℂ → ℂ}
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    DiffContOnCl ℂ (fun ζ ↦ σ ζ * starRingEnd ℂ w / (1 - starRingEnd ℂ w * ζ) ^ 2)
      (Metric.ball (0 : ℂ) 1) := by
  have hden : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ w * ζ ≠ 0 := by
    intro ζ hζ h0
    have h1 : 1 = starRingEnd ℂ w * ζ := sub_eq_zero.mp h0
    have hnorm : ‖starRingEnd ℂ w * ζ‖ = 1 := by rw [← h1, norm_one]
    rw [norm_mul, Complex.norm_conj] at hnorm
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hζ_le : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
    nlinarith [norm_nonneg w, norm_nonneg ζ]
  have hdiff_ker : DifferentiableOn ℂ (fun ζ ↦ starRingEnd ℂ w / (1 - starRingEnd ℂ w * ζ) ^ 2)
      (Metric.closedBall (0 : ℂ) 1) :=
    (differentiableOn_const (starRingEnd ℂ w)).div
      (((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const (starRingEnd ℂ w)).mul differentiableOn_id)).pow 2)
      fun ζ hζ ↦ pow_ne_zero 2 (hden ζ hζ)
  have hfun : (fun ζ ↦ σ ζ * starRingEnd ℂ w / (1 - starRingEnd ℂ w * ζ) ^ 2) =
      fun ζ ↦ σ ζ * (starRingEnd ℂ w / (1 - starRingEnd ℂ w * ζ) ^ 2) := by
    ext ζ; ring
  rw [hfun]
  refine ⟨hσd.mul (hdiff_ker.mono ball_subset_closedBall), ?_⟩
  rw [closure_ball 0 one_ne_zero]
  exact hσc.mul hdiff_ker.continuousOn

private lemma mul_deriv_eq_integral_poissonCircleDeriv {σ : ℂ → ℂ}
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (θ₀ : ℝ) :
    w * deriv σ w = (Complex.I / (2 * Real.pi)) *
      ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        σ (circleMap 0 1 θ) * (poissonCircleDeriv w θ : ℂ) := by
  have hcl : DiffContOnCl ℂ σ (Metric.ball (0 : ℂ) 1) :=
    ⟨hσd, by rwa [closure_ball 0 one_ne_zero]⟩
  have hpos := hcl.circleIntegral_one_div_sub_pow_smul 1 hw
  simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, smul_eq_mul] at hpos
  have hconj := (diffContOnCl_conj_cauchy_kernel hσc hσd hw).circleIntegral_eq_zero zero_le_one
  have hpos' : 2 * Real.pi * Complex.I * (w * deriv σ w) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.I * ((w * circleMap 0 1 θ / (circleMap 0 1 θ - w) ^ 2) *
          σ (circleMap 0 1 θ)) := by
    have hw_mul : 2 * Real.pi * Complex.I * (w * deriv σ w) =
        w * (2 * Real.pi * Complex.I * deriv σ w) := by ring
    rw [hw_mul, ← hpos, circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [deriv_circleMap, smul_eq_mul]; ring
  have hconj' : (0 : ℂ) = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.I * (starRingEnd ℂ (w * circleMap 0 1 θ / (circleMap 0 1 θ - w) ^ 2) *
        σ (circleMap 0 1 θ)) := by
    conv_lhs => rw [← hconj]
    rw [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [deriv_circleMap, smul_eq_mul]
    rw [← conj_mul_div_sub_sq_eq (circleMap_mem_sphere 0 zero_le_one θ) hw]; ring
  have hσ_circ : Continuous fun θ : ℝ ↦ σ (circleMap 0 1 θ) :=
    (hσc.mono sphere_subset_closedBall).comp_continuous (continuous_circleMap 0 1)
      (circleMap_mem_sphere 0 zero_le_one)
  have hK_cont : Continuous fun θ : ℝ ↦ w * circleMap 0 1 θ / (circleMap 0 1 θ - w) ^ 2 :=
    Continuous.div (continuous_const.mul (continuous_circleMap 0 1))
      (((continuous_circleMap 0 1).sub continuous_const).pow 2)
      fun θ ↦ pow_ne_zero 2 (sub_ne_zero.mpr (circleMap_ne_mem_ball hw θ))
  have hint₁ : IntervalIntegrable (fun θ : ℝ ↦
      Complex.I * ((w * circleMap 0 1 θ / (circleMap 0 1 θ - w) ^ 2) * σ (circleMap 0 1 θ)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hK_cont.mul hσ_circ)).intervalIntegrable 0 (2 * Real.pi)
  have hint₂ : IntervalIntegrable (fun θ : ℝ ↦
      Complex.I * (starRingEnd ℂ (w * circleMap 0 1 θ / (circleMap 0 1 θ - w) ^ 2) *
        σ (circleMap 0 1 θ))) volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((Complex.continuous_conj.comp hK_cont).mul hσ_circ)).intervalIntegrable
      0 (2 * Real.pi)
  have hsub : 2 * Real.pi * Complex.I * (w * deriv σ w) =
      - ∫ θ in (0 : ℝ)..(2 * Real.pi), σ (circleMap 0 1 θ) * (poissonCircleDeriv w θ : ℂ) := by
    have hdiff := congrArg₂ (· - ·) hpos' hconj'
    rw [sub_zero, ← intervalIntegral.integral_sub hint₁ hint₂] at hdiff
    rw [hdiff, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set K : ℂ := w * circleMap 0 1 θ / (circleMap 0 1 θ - w) ^ 2
    have hsub_conj : Complex.I * (K - starRingEnd ℂ K) = -((2 * K.im : ℝ) : ℂ) := by
      rw [Complex.sub_conj]; push_cast
      calc Complex.I * (2 * (K.im : ℂ) * Complex.I)
          = 2 * (K.im : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -(2 * (K.im : ℂ)) := by rw [Complex.I_mul_I]; ring
    have hdP : poissonCircleDeriv w θ = 2 * K.im := (hasDerivAt_poissonKernel_circleMap hw θ).deriv
    rw [hdP]
    calc Complex.I * (K * σ (circleMap 0 1 θ)) -
            Complex.I * (starRingEnd ℂ K * σ (circleMap 0 1 θ))
        = (Complex.I * (K - starRingEnd ℂ K)) * σ (circleMap 0 1 θ) := by ring
      _ = -(σ (circleMap 0 1 θ) * ((2 * K.im : ℝ) : ℂ)) := by rw [hsub_conj]; ring
  have hper : Function.Periodic (fun θ : ℝ ↦
      σ (circleMap 0 1 θ) * (poissonCircleDeriv w θ : ℂ)) (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [periodic_circleMap 0 1 θ, periodic_poissonCircleDeriv w θ]
  have hshift := hper.intervalIntegral_add_eq 0 (θ₀ - Real.pi)
  rw [zero_add, show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] at hshift
  rw [hshift] at hsub
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hc : (2 * Real.pi * Complex.I : ℂ)⁻¹ * (-1 : ℂ) = Complex.I / (2 * Real.pi) := by
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]; simp
  calc w * deriv σ w
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ * (2 * Real.pi * Complex.I * (w * deriv σ w)) := by
          field_simp [hpi]
    _ = ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (-1 : ℂ)) * ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
          σ (circleMap 0 1 θ) * (poissonCircleDeriv w θ : ℂ) := by rw [hsub]; ring
    _ = (Complex.I / (2 * Real.pi)) * ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
          σ (circleMap 0 1 θ) * (poissonCircleDeriv w θ : ℂ) := by rw [hc]

private lemma bump_circle_hasDerivAt_and_continuous {σ g : ℂ → ℂ} {U : Set ℂ} {Z₀ : ℂ}
    {θ₀ η δ : ℝ} (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hZ₀_eq : circleMap 0 1 θ₀ = Z₀) (hδ_lt_η : δ < η)
    (hU_ball : Metric.ball Z₀ η ∩ Metric.sphere (0 : ℂ) 1 ⊆ U)
    (hg_deriv : ∀ T ∈ U, HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T)
    (hg_cont : ContinuousOn g U) (ψ : ContDiffBump θ₀) (hψ_rOut : ψ.rOut = δ) :
    let F : ℝ → ℂ := fun θ ↦ (ψ θ : ℂ) * σ (circleMap 0 1 θ)
    let F' : ℝ → ℂ := fun θ ↦ Complex.ofReal (deriv (⇑ψ) θ) * σ (circleMap 0 1 θ) +
      (ψ θ : ℂ) * (circleMap 0 1 θ * Complex.I * g (circleMap 0 1 θ))
    (∀ θ : ℝ, HasDerivAt F (F' θ) θ) ∧ Continuous F' := by
  intro F F'
  have hmap_U : ∀ θ : ℝ, |θ - θ₀| < η → circleMap 0 1 θ ∈ U := fun θ hθ ↦ by
    apply hU_ball
    refine ⟨?_, circleMap_mem_sphere 0 zero_le_one θ⟩
    rw [mem_ball_iff_norm, ← hZ₀_eq]
    exact (norm_circleMap_sub_le θ θ₀).trans_lt hθ
  have hψ_far : ∀ θ : ℝ, δ < |θ - θ₀| → (⇑ψ) =ᶠ[𝓝 θ] 0 := fun θ hθ ↦ by
    have hopen : IsOpen {t : ℝ | δ < |t - θ₀|} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
    exact Filter.eventually_of_mem (hopen.mem_nhds hθ) fun t ht ↦
      ψ.zero_of_le_dist (by rw [hψ_rOut, Real.dist_eq]; exact ht.le)
  refine ⟨fun θ ↦ ?_, continuous_iff_continuousAt.mpr fun θ ↦ ?_⟩
  · rcases lt_or_ge δ |θ - θ₀| with hfar | hnear
    · have hzero := hψ_far θ hfar
      have hdψ : deriv (⇑ψ) θ = 0 := by simpa using hzero.deriv_eq
      have hF0 : F =ᶠ[𝓝 θ] 0 := hzero.mono fun t ht ↦ by simp [F, ht]
      have hF'0 : F' θ = 0 := by simp [F', hdψ, hzero.eq_of_nhds]
      rw [hF'0]; exact (hasDerivAt_const θ (0 : ℂ)).congr_of_eventuallyEq hF0
    · have hσ_circ : HasDerivAt (fun t : ℝ ↦ σ (circleMap 0 1 t))
          (circleMap 0 1 θ * Complex.I * g (circleMap 0 1 θ)) θ := by
        have hg_at := hg_deriv (circleMap 0 1 θ) (hmap_U θ (hnear.trans_lt hδ_lt_η))
        simpa [Function.comp_def, smul_eq_mul] using
          hg_at.scomp_hasDerivAt θ (hasDerivAt_circleMap 0 1 θ) (circleMap_mem_sphere 0 zero_le_one)
      have hψ_at : HasDerivAt (fun t : ℝ ↦ (ψ t : ℂ)) (Complex.ofReal (deriv (⇑ψ) θ)) θ := by
        have hψ_diff : DifferentiableAt ℝ (⇑ψ) θ := (ψ.contDiff (n := 1)).differentiable (by simp) θ
        simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
          hψ_diff.hasDerivAt
      exact hψ_at.mul hσ_circ
  · rcases lt_or_ge δ |θ - θ₀| with hfar | hnear
    · have hzero := hψ_far θ hfar
      have hopen : IsOpen {t : ℝ | δ < |t - θ₀|} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
      have hdψ_zero : deriv (⇑ψ) =ᶠ[𝓝 θ] 0 :=
        Filter.eventually_of_mem (hopen.mem_nhds hfar) fun t ht ↦ by
          simpa using (hψ_far t ht).deriv_eq
      have hF'0 : F' =ᶠ[𝓝 θ] 0 :=
        (hzero.and hdψ_zero).mono fun _ ⟨h1, h2⟩ ↦ by simp [F', h1, h2]
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) θ).congr hF'0.symm
    · have hθ_lt : |θ - θ₀| < η := hnear.trans_lt hδ_lt_η
      have hopen : IsOpen {t : ℝ | |t - θ₀| < η} :=
        isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
      have hψ_cont : ContinuousAt (fun t : ℝ ↦ (ψ t : ℂ)) θ :=
        (Complex.continuous_ofReal.comp ψ.continuous).continuousAt
      have hdψ_cont : ContinuousAt (fun t : ℝ ↦ Complex.ofReal (deriv (⇑ψ) t)) θ :=
        (Complex.continuous_ofReal.comp
          ((ψ.contDiff (n := 1)).continuous_deriv le_rfl)).continuousAt
      have hσ_cont : ContinuousAt (fun t : ℝ ↦ σ (circleMap 0 1 t)) θ :=
        ((hσc.mono sphere_subset_closedBall).comp_continuous (continuous_circleMap 0 1)
          (circleMap_mem_sphere 0 zero_le_one)).continuousAt
      have hg_cont_at : ContinuousAt (fun t : ℝ ↦ g (circleMap 0 1 t)) θ :=
        ((hg_cont (circleMap 0 1 θ) (hmap_U θ hθ_lt)).comp
          (s := {t : ℝ | |t - θ₀| < η})
          (continuous_circleMap 0 1).continuousWithinAt
          (fun t ht ↦ hmap_U t ht)).continuousAt (hopen.mem_nhds hθ_lt)
      exact (hdψ_cont.mul hσ_cont).add (hψ_cont.mul
        (((continuous_circleMap 0 1).continuousAt.mul continuousAt_const).mul hg_cont_at))

private lemma bump_circle_lift_props {Z₀ : ℂ} {θ₀ δ : ℝ} (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1)
    (hZ₀_eq : circleMap 0 1 θ₀ = Z₀) (hδ_le_pi : δ ≤ Real.pi / 2)
    (F' : ℝ → ℂ) (hF'_cont : Continuous F') (hF'_far : ∀ θ : ℝ, δ < |θ - θ₀| → F' θ = 0) :
    let Φ : ℂ → ℂ := fun ζ ↦ F' (θ₀ + (ζ / Z₀).arg)
    ContinuousOn Φ (Metric.sphere (0 : ℂ) 1) ∧
      (∀ θ ∈ Set.Icc (θ₀ - Real.pi) (θ₀ + Real.pi), Φ (circleMap 0 1 θ) = F' θ) := by
  intro Φ
  have hZ₀_norm : ‖Z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hZ₀
  have hZ₀_ne : Z₀ ≠ 0 := norm_pos_iff.mp (by rw [hZ₀_norm]; exact one_pos)
  have hΦ_far : ∀ ξ ∈ Metric.ball (-Z₀) 1, Φ ξ = 0 := fun ξ hξ ↦ by
    have hnorm : ‖ξ / Z₀ + 1‖ < 1 := by
      rw [show ξ / Z₀ + 1 = (ξ - (-Z₀)) / Z₀ by field_simp [hZ₀_ne]; ring, norm_div,
        hZ₀_norm, div_one]
      exact mem_ball_iff_norm.mp hξ
    have hre_neg : (ξ / Z₀).re < 0 := by
      have h1 : (ξ / Z₀).re + 1 ≤ ‖ξ / Z₀ + 1‖ := by simpa using Complex.re_le_norm (ξ / Z₀ + 1)
      linarith
    have harg_gt : Real.pi / 2 < |(ξ / Z₀).arg| := by
      by_contra hle
      push Not at hle
      linarith [Complex.abs_arg_le_pi_div_two_iff.mp hle]
    exact hF'_far _ (by rw [add_sub_cancel_left]; exact hδ_le_pi.trans_lt harg_gt)
  refine ⟨fun ζ hζ ↦ ?_, fun θ hθ ↦ ?_⟩
  · rcases eq_or_ne ζ (-Z₀) with rfl | hne
    · have hev : Φ =ᶠ[𝓝 (-Z₀)] 0 :=
        Filter.eventually_of_mem (ball_mem_nhds (-Z₀) one_pos) fun ξ hξ ↦ hΦ_far ξ hξ
      exact ((continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) (-Z₀)).congr
        hev.symm).continuousWithinAt
    · have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hdiv_norm : ‖ζ / Z₀‖ = 1 := by rw [norm_div, hζ_norm, hZ₀_norm, div_one]
      have hslit : ζ / Z₀ ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_contra hnot
        push Not at hnot
        have hsq : (ζ / Z₀).re ^ 2 = 1 := by
          have := Complex.normSq_eq_norm_sq (ζ / Z₀)
          rw [Complex.normSq_apply, hnot.2, mul_zero, add_zero, hdiv_norm, one_pow] at this
          nlinarith
        have hre1 : (ζ / Z₀).re = -1 := by nlinarith [hnot.1]
        have hdiv1 : ζ / Z₀ = -1 := Complex.ext (by simpa using hre1) (by simpa using hnot.2)
        apply hne
        rw [div_eq_iff hZ₀_ne] at hdiv1
        simp [hdiv1]
      have hdiv_cont : ContinuousAt (fun x : ℂ ↦ x / Z₀) ζ :=
        (continuous_id.div_const Z₀).continuousAt
      have harg_cont : ContinuousAt (fun x : ℂ ↦ (x / Z₀).arg) ζ :=
        ContinuousAt.comp (g := Complex.arg) (f := fun x : ℂ ↦ x / Z₀)
          (Complex.continuousAt_arg hslit) hdiv_cont
      exact (hF'_cont.continuousAt.comp (continuousAt_const.add harg_cont)).continuousWithinAt
  · rcases eq_or_lt_of_le hθ.1 with h1 | h1
    · have hcm : circleMap 0 1 θ = -Z₀ := by
        rw [← h1, ← hZ₀_eq, circleMap_zero, circleMap_zero, ofReal_one, one_mul, one_mul,
          ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      have hfar : δ < |θ - θ₀| := by
        rw [← h1, sub_sub_cancel_left, abs_neg, abs_of_pos Real.pi_pos]
        linarith [Real.pi_pos]
      rw [hcm, hΦ_far (-Z₀) (mem_ball_self one_pos), hF'_far θ hfar]
    · rcases eq_or_lt_of_le hθ.2 with h2 | h2
      · have hcm : circleMap 0 1 θ = -Z₀ := by
          rw [h2, ← hZ₀_eq, circleMap_zero, circleMap_zero, ofReal_one, one_mul, one_mul,
            ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
        have hfar : δ < |θ - θ₀| := by
          rw [h2, add_sub_cancel_left, abs_of_pos Real.pi_pos]
          linarith [Real.pi_pos]
        rw [hcm, hΦ_far (-Z₀) (mem_ball_self one_pos), hF'_far θ hfar]
      · have hdiv : circleMap 0 1 θ / Z₀ = Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I) := by
          rw [← hZ₀_eq, circleMap_zero, circleMap_zero, ofReal_one, one_mul, one_mul,
            ← Complex.exp_sub, ofReal_sub]
          ring_nf
        have hmod : toIocMod Real.two_pi_pos (-Real.pi) (θ - θ₀) = θ - θ₀ :=
          (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith⟩
        rw [show Φ (circleMap 0 1 θ) = F' (θ₀ + (circleMap 0 1 θ / Z₀).arg) from rfl,
          hdiv, Complex.arg_exp_mul_I, hmod]
        ring_nf

private lemma tendsto_bump_part {σ g : ℂ → ℂ} {U : Set ℂ} {Z₀ : ℂ} {θ₀ η δ : ℝ}
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1)
    (hZ₀_eq : circleMap 0 1 θ₀ = Z₀) (hδ_pos : 0 < δ) (hδ_lt_η : δ < η)
    (hδ_le_pi : δ ≤ Real.pi / 2) (hU_ball : Metric.ball Z₀ η ∩ Metric.sphere (0 : ℂ) 1 ⊆ U)
    (hg_deriv : ∀ T ∈ U, HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T)
    (hg_cont : ContinuousOn g U) (ψ : ContDiffBump θ₀)
    (hψ_rIn : ψ.rIn = δ / 2) (hψ_rOut : ψ.rOut = δ) :
    Tendsto (fun w : ℂ ↦ (Complex.I / (2 * Real.pi)) *
      ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        ((ψ θ : ℂ) * σ (circleMap 0 1 θ)) * (poissonCircleDeriv w θ : ℂ))
      (𝓝[Metric.ball (0 : ℂ) 1] Z₀) (𝓝 (Z₀ * g Z₀)) := by
  let F : ℝ → ℂ := fun θ ↦ (ψ θ : ℂ) * σ (circleMap 0 1 θ)
  let F' : ℝ → ℂ := fun θ ↦ Complex.ofReal (deriv (⇑ψ) θ) * σ (circleMap 0 1 θ) +
    (ψ θ : ℂ) * (circleMap 0 1 θ * Complex.I * g (circleMap 0 1 θ))
  obtain ⟨hF_deriv, hF'_cont⟩ := bump_circle_hasDerivAt_and_continuous hσc hZ₀_eq hδ_lt_η
    hU_ball hg_deriv hg_cont ψ hψ_rOut
  have hF'_far : ∀ θ : ℝ, δ < |θ - θ₀| → F' θ = 0 := fun θ hθ ↦ by
    have hopen : IsOpen {t : ℝ | δ < |t - θ₀|} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
    have hzero : (⇑ψ) =ᶠ[𝓝 θ] 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hθ) fun t ht ↦
        ψ.zero_of_le_dist (by rw [hψ_rOut, Real.dist_eq]; exact ht.le)
    have hdψ : deriv (⇑ψ) θ = 0 := by simpa using hzero.deriv_eq
    simp [F', hdψ, hzero.eq_of_nhds]
  let Φ : ℂ → ℂ := fun ζ ↦ F' (θ₀ + (ζ / Z₀).arg)
  obtain ⟨hΦ_cont, hΦ_eq_on⟩ := bump_circle_lift_props hZ₀ hZ₀_eq hδ_le_pi F' hF'_cont hF'_far
  have hΦ_Z₀ : Φ Z₀ = Complex.I * Z₀ * g Z₀ := by
    have hZ₀_ne : Z₀ ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hZ₀]; exact one_pos)
    have hψ_one : (⇑ψ) =ᶠ[𝓝 θ₀] 1 :=
      ψ.eventuallyEq_one_of_mem_ball (by rw [hψ_rIn]; exact mem_ball_self (half_pos hδ_pos))
    have hdψ0 : deriv (⇑ψ) θ₀ = 0 := by simpa using hψ_one.deriv_eq
    simp only [Φ, div_self hZ₀_ne, Complex.arg_one, add_zero, F', hdψ0, hψ_one.eq_of_nhds,
      Pi.one_apply, hZ₀_eq, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
    ring
  have heq_poisson : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (Complex.I / (2 * Real.pi)) * ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        ((ψ θ : ℂ) * σ (circleMap 0 1 θ)) * (poissonCircleDeriv w θ : ℂ) =
      (-Complex.I) * (↑(TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).re) 0 1 w) +
        ↑(TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).im) 0 1 w) * Complex.I) := by
    intro w hw
    have hv : ∀ θ ∈ Set.uIcc (θ₀ - Real.pi) (θ₀ + Real.pi),
        HasDerivAt (fun t : ℝ ↦ (poissonKernel 0 w (circleMap 0 1 t) : ℂ))
          (poissonCircleDeriv w θ : ℂ) θ := fun θ _ ↦ by
      have hp := (hasDerivAt_poissonKernel_circleMap hw θ).deriv
      have hd : HasDerivAt (fun t : ℝ ↦ poissonKernel 0 w (circleMap 0 1 t))
          (poissonCircleDeriv w θ) θ := by
        rw [poissonCircleDeriv, hp]; exact hasDerivAt_poissonKernel_circleMap hw θ
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hd
    have hPv' : IntervalIntegrable (fun t : ℝ ↦ (poissonCircleDeriv w t : ℂ))
        volume (θ₀ - Real.pi) (θ₀ + Real.pi) :=
      (Complex.continuous_ofReal.comp (continuous_poissonCircleDeriv hw)).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun θ _ ↦ hF_deriv θ) hv
      (hF'_cont.intervalIntegrable _ _) hPv'
    have hF_end1 : F (θ₀ + Real.pi) = 0 := by
      have hψ0 : ψ (θ₀ + Real.pi) = 0 := ψ.zero_of_le_dist (by
        rw [hψ_rOut, Real.dist_eq, add_sub_cancel_left, abs_of_pos Real.pi_pos]
        linarith [Real.pi_pos])
      simp [F, hψ0]
    have hF_end0 : F (θ₀ - Real.pi) = 0 := by
      have hψ0 : ψ (θ₀ - Real.pi) = 0 := ψ.zero_of_le_dist (by
        rw [hψ_rOut, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos Real.pi_pos]
        linarith [Real.pi_pos])
      simp [F, hψ0]
    dsimp only [F] at hF_end1 hF_end0
    rw [hF_end1, hF_end0, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    have hcongr : ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        F' θ * (poissonKernel 0 w (circleMap 0 1 θ) : ℂ) =
      ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        Φ (circleMap 0 1 θ) * (poissonKernel 0 w (circleMap 0 1 θ) : ℂ) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      dsimp only [Φ] at *
      rw [hΦ_eq_on θ hθ]
    have hper : Function.Periodic (fun θ : ℝ ↦
        Φ (circleMap 0 1 θ) * (poissonKernel 0 w (circleMap 0 1 θ) : ℂ)) (2 * Real.pi) :=
      fun θ ↦ by dsimp only; rw [periodic_circleMap 0 1 θ]
    have hshift := (hper.intervalIntegral_add_eq (θ₀ - Real.pi) 0).symm
    rw [zero_add, show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] at hshift
    have hK_cont : ContinuousOn (poissonKernel 0 w) (Metric.sphere (0 : ℂ) 1) :=
      TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp sphere_disjoint_ball hw)
    have hint_prod : IntervalIntegrable (fun θ : ℝ ↦
        Φ (circleMap 0 1 θ) * (poissonKernel 0 w (circleMap 0 1 θ) : ℂ)) volume 0 (2 * Real.pi) :=
      ((hΦ_cont.mul (Complex.continuous_ofReal.comp_continuousOn hK_cont)).comp_continuous
        (continuous_circleMap 0 1) (circleMap_mem_sphere 0 zero_le_one)).intervalIntegrable _ _
    have hre_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Φ (circleMap 0 1 θ) * (poissonKernel 0 w (circleMap 0 1 θ) : ℂ)).re =
        2 * Real.pi * TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).re) 0 1 w := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_prod,
        TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [mul_comm, smul_eq_mul]
    have him_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Φ (circleMap 0 1 θ) * (poissonKernel 0 w (circleMap 0 1 θ) : ℂ)).im =
        2 * Real.pi * TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).im) 0 1 w := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_prod,
        TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [mul_comm, smul_eq_mul]
    have hJ : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Φ (circleMap 0 1 θ) * (poissonKernel 0 w (circleMap 0 1 θ) : ℂ) =
      (2 * Real.pi : ℂ) * (↑(TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).re) 0 1 w) +
        ↑(TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).im) 0 1 w) * Complex.I) := by
      apply Complex.ext <;> simp [hre_int, him_int]
    rw [hibp, hcongr, ← hshift, hJ]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [hpi]
  have hΦ_re : ContinuousOn (fun ζ ↦ (Φ ζ).re) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    simpa [abs_one, Function.comp_def] using Complex.continuous_re.comp_continuousOn hΦ_cont
  have hΦ_im : ContinuousOn (fun ζ ↦ (Φ ζ).im) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    simpa [abs_one, Function.comp_def] using Complex.continuous_im.comp_continuousOn hΦ_cont
  have hZ₀' : Z₀ ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by simpa [abs_one] using hZ₀
  have hlim_re : Tendsto (fun w ↦ TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).re) 0 1 w)
      (𝓝[Metric.ball (0 : ℂ) 1] Z₀) (𝓝 (Φ Z₀).re) := by
    simpa [abs_one] using TauCeti.tendsto_planarPoissonIntegral hΦ_re hZ₀'
  have hlim_im : Tendsto (fun w ↦ TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).im) 0 1 w)
      (𝓝[Metric.ball (0 : ℂ) 1] Z₀) (𝓝 (Φ Z₀).im) := by
    simpa [abs_one] using TauCeti.tendsto_planarPoissonIntegral hΦ_im hZ₀'
  have hlim_C : Tendsto (fun w : ℂ ↦
      (-Complex.I) * (↑(TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).re) 0 1 w) +
        ↑(TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).im) 0 1 w) * Complex.I))
      (𝓝[Metric.ball (0 : ℂ) 1] Z₀) (𝓝 (Z₀ * g Z₀)) := by
    have hcomb : Tendsto (fun w : ℂ ↦
        (-Complex.I) * (↑(TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).re) 0 1 w) +
          ↑(TauCeti.planarPoissonIntegral (fun ζ ↦ (Φ ζ).im) 0 1 w) * Complex.I))
        (𝓝[Metric.ball (0 : ℂ) 1] Z₀)
        (𝓝 ((-Complex.I) * (((Φ Z₀).re : ℂ) + ((Φ Z₀).im : ℂ) * Complex.I))) := by
      simpa [Function.comp_def] using (tendsto_const_nhds (x := -Complex.I)).mul
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_re).add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_im).mul
            (tendsto_const_nhds (x := Complex.I))))
    have htarget : (-Complex.I) * (((Φ Z₀).re : ℂ) + ((Φ Z₀).im : ℂ) * Complex.I) = Z₀ * g Z₀ := by
      rw [hΦ_Z₀, Complex.re_add_im]; ring_nf; rw [Complex.I_sq]; ring
    rwa [htarget] at hcomb
  exact hlim_C.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ (heq_poisson w hw).symm)

private lemma tendsto_tail_part {σ : ℂ → ℂ} {Z₀ : ℂ} {θ₀ δ : ℝ}
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1) (hZ₀_eq : circleMap 0 1 θ₀ = Z₀) (hδ_pos : 0 < δ)
    (ψ : ContDiffBump θ₀) (hψ_rIn : ψ.rIn = δ / 2) :
    Tendsto (fun w : ℂ ↦ (Complex.I / (2 * Real.pi)) *
      ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        (((1 - ψ θ : ℝ) : ℂ) * σ (circleMap 0 1 θ)) * (poissonCircleDeriv w θ : ℂ))
      (𝓝[Metric.ball (0 : ℂ) 1] Z₀) (𝓝 0) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hσc
  let c₀ : ℝ := δ / Real.pi
  have hc₀_pos : 0 < c₀ := by positivity
  let Kconst : ℝ := 2 * max M 0 / (c₀ / 2) ^ 4
  have hKconst_nonneg : 0 ≤ Kconst := by positivity
  have hbound_nhds : ∀ᶠ w in 𝓝[Metric.ball (0 : ℂ) 1] Z₀, dist w Z₀ ≤ c₀ / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds Z₀ (half_pos hc₀_pos))
  have hnorm_bound : ∀ᶠ w in 𝓝[Metric.ball (0 : ℂ) 1] Z₀,
      ‖(Complex.I / (2 * Real.pi)) * ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        (((1 - ψ θ : ℝ) : ℂ) * σ (circleMap 0 1 θ)) * (poissonCircleDeriv w θ : ℂ)‖ ≤
      (1 - ‖w‖ ^ 2) * Kconst := by
    filter_upwards [self_mem_nhdsWithin, hbound_nhds] with w hw hw_dist
    have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by
      have := (mem_ball_zero_iff.mp hw).le; nlinarith [norm_nonneg w]
    have hint_bound : ∀ θ ∈ Set.uIoc (θ₀ - Real.pi) (θ₀ + Real.pi),
        ‖(((1 - ψ θ : ℝ) : ℂ) * σ (circleMap 0 1 θ)) * (poissonCircleDeriv w θ : ℂ)‖ ≤
          (1 - ‖w‖ ^ 2) * Kconst := fun θ hθ ↦ by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      replace hθ := Ioc_subset_Icc_self hθ
      by_cases hnear : |θ - θ₀| ≤ δ / 2
      · have hψ1 : ψ θ = 1 :=
          ψ.one_of_mem_closedBall (by rw [hψ_rIn, mem_closedBall, Real.dist_eq]; exact hnear)
        simp only [hψ1, sub_self, ofReal_zero, zero_mul, norm_zero]
        exact mul_nonneg h1w hKconst_nonneg
      · have hfar : δ / 2 < |θ - θ₀| := lt_of_not_ge hnear
        have hpi : |θ - θ₀| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have hc_dist : c₀ ≤ ‖circleMap 0 1 θ - Z₀‖ := by
          have hjord := two_div_pi_mul_abs_le_norm_circleMap_sub hpi
          rw [hZ₀_eq] at hjord
          calc c₀ = (2 / Real.pi) * (δ / 2) := by dsimp [c₀]; ring
            _ ≤ (2 / Real.pi) * |θ - θ₀| := by gcongr
            _ ≤ ‖circleMap 0 1 θ - Z₀‖ := hjord
        have hw_dist' : ‖circleMap 0 1 θ - w‖ ≥ c₀ / 2 := by
          have htri := dist_triangle (circleMap 0 1 θ) w Z₀
          rw [dist_eq_norm, dist_eq_norm] at htri; linarith [dist_comm w Z₀]
        have hP'_bound : |poissonCircleDeriv w θ| ≤ 2 * (1 - ‖w‖ ^ 2) / (c₀ / 2) ^ 4 :=
          (abs_poissonCircleDeriv_le hw θ).trans (by gcongr)
        have hψ_bdd : |1 - ψ θ| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr ψ.le_one)]; linarith [ψ.nonneg (x := θ)]
        have hσ_bdd : ‖σ (circleMap 0 1 θ)‖ ≤ max M 0 :=
          (hM (circleMap 0 1 θ) (circleMap_mem_closedBall 0 zero_le_one θ)).trans (le_max_left _ _)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs]
        calc |1 - ψ θ| * ‖σ (circleMap 0 1 θ)‖ * |poissonCircleDeriv w θ|
            ≤ 1 * max M 0 * (2 * (1 - ‖w‖ ^ 2) / (c₀ / 2) ^ 4) := by gcongr
          _ = (1 - ‖w‖ ^ 2) * Kconst := by simp [Kconst]; ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
    have hlen : |(θ₀ + Real.pi) - (θ₀ - Real.pi)| = 2 * Real.pi := by
      rw [show (θ₀ + Real.pi) - (θ₀ - Real.pi) = 2 * Real.pi by ring,
        abs_of_pos Real.two_pi_pos]
    rw [hlen] at hint_le
    have hpre : ‖Complex.I / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, one_div]
    rw [norm_mul, hpre]
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), _‖
        ≤ (2 * Real.pi)⁻¹ * ((1 - ‖w‖ ^ 2) * Kconst * (2 * Real.pi)) := by gcongr
      _ = (1 - ‖w‖ ^ 2) * Kconst := by field_simp [Real.two_pi_pos.ne']
  have hlim_rhs : Tendsto (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) * Kconst)
      (𝓝[Metric.ball (0 : ℂ) 1] Z₀) (𝓝 0) := by
    have hZ₀_norm : ‖Z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hZ₀
    have hcont : Continuous (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) * Kconst) :=
      (continuous_const.sub (continuous_norm.pow 2)).mul continuous_const
    have hz : (1 - ‖Z₀‖ ^ 2) * Kconst = 0 := by simp [hZ₀_norm]
    simpa [hz] using (hcont.tendsto Z₀).mono_left nhdsWithin_le_nhds
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_bound)

end Helpers

/-! ### Section 3: Walsh–Sewell / Tamrazov Boundary Derivative and Chord Quotients -/

section MainTheorems

/-- **Walsh–Sewell / Tamrazov boundary derivative theorem**: if `σ` is continuous on the closed
unit disk `Metric.closedBall (0 : ℂ) 1`, holomorphic on `Metric.ball (0 : ℂ) 1`, and
differentiable along the unit circle `Metric.sphere (0 : ℂ) 1` on a relatively open circle
neighborhood `U` of `Z₀` with continuous boundary derivative `g` on `U`, then `deriv σ`
converges to `g Z₀` along `𝓝[Metric.ball (0 : ℂ) 1] Z₀`. -/
theorem tendsto_deriv_nhdsWithin_ball_of_hasDerivWithinAt_sphere
    {σ g : ℂ → ℂ} {U : Set ℂ} {Z₀ : ℂ}
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1)
    (hU : U ∈ 𝓝[Metric.sphere (0 : ℂ) 1] Z₀)
    (hg_deriv : ∀ T ∈ U, HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T)
    (hg_cont : ContinuousOn g U) :
    Tendsto (deriv σ) (𝓝[Metric.ball (0 : ℂ) 1] Z₀) (𝓝 (g Z₀)) := by
  obtain ⟨η, hη_pos, hU_ball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  let δ : ℝ := min (Real.pi / 2) (η / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos Real.pi_pos) (half_pos hη_pos)
  have hδ_lt_η : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη_pos)
  have hδ_le_pi : δ ≤ Real.pi / 2 := min_le_left _ _
  let θ₀ : ℝ := Z₀.arg
  have hZ₀_eq : circleMap 0 1 θ₀ = Z₀ := by
    have hnorm := mem_sphere_zero_iff_norm.mp hZ₀
    simpa [circleMap_zero, θ₀, hnorm] using Complex.norm_mul_exp_arg_mul_I Z₀
  let ψ : ContDiffBump θ₀ := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  have h_bump := tendsto_bump_part hσc hZ₀ hZ₀_eq hδ_pos hδ_lt_η hδ_le_pi hU_ball
    hg_deriv hg_cont ψ rfl rfl
  have h_tail := tendsto_tail_part hσc hZ₀ hZ₀_eq hδ_pos ψ rfl
  have h_prod : Tendsto (fun w : ℂ ↦ w * deriv σ w)
      (𝓝[Metric.ball (0 : ℂ) 1] Z₀) (𝓝 (Z₀ * g Z₀)) := by
    have hsum := h_bump.add h_tail
    rw [add_zero] at hsum
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ ?_)
    dsimp only
    rw [mul_deriv_eq_integral_poissonCircleDeriv hσc hσd hw θ₀, ← mul_add]
    have hσ_cont : Continuous fun θ : ℝ ↦ σ (circleMap 0 1 θ) :=
      (hσc.mono sphere_subset_closedBall).comp_continuous (continuous_circleMap 0 1)
        (circleMap_mem_sphere 0 zero_le_one)
    have hP'_cont : Continuous fun θ : ℝ ↦ (poissonCircleDeriv w θ : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_poissonCircleDeriv hw)
    have hψ_cont : Continuous fun θ : ℝ ↦ (ψ θ : ℂ) :=
      Complex.continuous_ofReal.comp ψ.continuous
    have hint1 : IntervalIntegrable (fun θ : ℝ ↦
        ((ψ θ : ℂ) * σ (circleMap 0 1 θ)) * (poissonCircleDeriv w θ : ℂ))
        volume (θ₀ - Real.pi) (θ₀ + Real.pi) :=
      ((hψ_cont.mul hσ_cont).mul hP'_cont).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦
        (((1 - ψ θ : ℝ) : ℂ) * σ (circleMap 0 1 θ)) * (poissonCircleDeriv w θ : ℂ))
        volume (θ₀ - Real.pi) (θ₀ + Real.pi) :=
      (((Complex.continuous_ofReal.comp (continuous_const.sub ψ.continuous)).mul hσ_cont).mul
        hP'_cont).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hint1 hint2]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_; push_cast; ring
  have hZ₀_ne : Z₀ ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hZ₀]; exact one_pos)
  have hdiv := (h_prod.div continuousAt_id.continuousWithinAt hZ₀_ne).congr'
    ((eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hZ₀_ne)).mono
      fun _ hw0 ↦ mul_div_cancel_left₀ _ hw0)
  rw [id_eq, mul_div_cancel_left₀ _ hZ₀_ne] at hdiv
  exact hdiv

/-- Continuity of `Complex.derivExt σ g` on `Metric.ball (0 : ℂ) 1 ∪ U` when `U` is a
relatively open subset of `Metric.sphere (0 : ℂ) 1` on which `σ` has a continuous circle
derivative `g`. -/
theorem continuousOn_derivExt_ball_union {σ g : ℂ → ℂ} {U : Set ℂ}
    (hU_sub : U ⊆ Metric.sphere (0 : ℂ) 1)
    (hU_open : ∀ T ∈ U, U ∈ 𝓝[Metric.sphere (0 : ℂ) 1] T)
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hg_deriv : ∀ T ∈ U, HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T)
    (hg_cont : ContinuousOn g U) :
    ContinuousOn (derivExt σ g) (Metric.ball (0 : ℂ) 1 ∪ U) := by
  intro z hz
  rcases hz with hz_ball | hz_U
  · have hwithin : ContinuousWithinAt (derivExt σ g) (Metric.ball (0 : ℂ) 1) z :=
      ((hσd.deriv isOpen_ball).continuousOn z hz_ball).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ hw ↦ derivExt_of_mem_ball hw)
        (derivExt_of_mem_ball hz_ball)
    exact (continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz_ball))).mp
      (hwithin.mono inter_subset_right)
  · have hZ₀ : z ∈ Metric.sphere (0 : ℂ) 1 := hU_sub hz_U
    have hval : derivExt σ g z = g z := derivExt_of_mem_sphere hZ₀
    have hlim_ball : Tendsto (derivExt σ g) (𝓝[Metric.ball (0 : ℂ) 1] z)
        (𝓝 (derivExt σ g z)) := by
      rw [hval]
      exact (tendsto_deriv_nhdsWithin_ball_of_hasDerivWithinAt_sphere hσc hσd hZ₀
        (hU_open z hz_U) hg_deriv hg_cont).congr'
        (eventually_nhdsWithin_of_forall fun _ hw ↦ (derivExt_of_mem_ball hw).symm)
    have hlim_U : Tendsto (derivExt σ g) (𝓝[U] z) (𝓝 (derivExt σ g z)) := by
      rw [hval]
      exact (hg_cont z hz_U).tendsto.congr'
        (eventually_nhdsWithin_of_forall fun _ hw ↦ (derivExt_of_mem_sphere (hU_sub hw)).symm)
    rw [ContinuousWithinAt, nhdsWithin_union]; exact hlim_ball.sup hlim_U

/-- Continuity of `Complex.derivExt σ g` on `Metric.ball (0 : ℂ) 1 ∪ (V ∩ Metric.sphere 0 1)`
for an open set `V ⊆ ℂ`. -/
theorem continuousOn_derivExt_ball_union_of_isOpen {σ g : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V)
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hg_deriv : ∀ T ∈ V ∩ Metric.sphere (0 : ℂ) 1,
      HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T)
    (hg_cont : ContinuousOn g (V ∩ Metric.sphere (0 : ℂ) 1)) :
    ContinuousOn (derivExt σ g) (Metric.ball (0 : ℂ) 1 ∪ (V ∩ Metric.sphere (0 : ℂ) 1)) :=
  continuousOn_derivExt_ball_union inter_subset_right
    (fun _ hT ↦ Filter.inter_mem (nhdsWithin_le_nhds (hV.mem_nhds hT.1)) self_mem_nhdsWithin)
    hσc hσd hg_deriv hg_cont

/-- Global unit-circle specialization of `Complex.continuousOn_derivExt_ball_union`. -/
theorem continuousOn_derivExt_closedBall {σ g : ℂ → ℂ}
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hg_deriv : ∀ T ∈ Metric.sphere (0 : ℂ) 1,
      HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T)
    (hg_cont : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    ContinuousOn (derivExt σ g) (Metric.closedBall (0 : ℂ) 1) := by
  rw [← (ball_union_sphere : Metric.ball (0 : ℂ) 1 ∪ Metric.sphere (0 : ℂ) 1 = _)]
  exact continuousOn_derivExt_ball_union Subset.rfl (fun _ _ ↦ self_mem_nhdsWithin)
    hσc hσd hg_deriv hg_cont

/-- Strict convexity norm identity on `ℂ`:
`‖(1 - t) • Z + t • S‖ ^ 2 = (1 - t) * ‖Z‖ ^ 2 + t * ‖S‖ ^ 2 - t * (1 - t) * ‖S - Z‖ ^ 2`. -/
theorem norm_sq_convex_combo (S Z : ℂ) (t : ℝ) :
    ‖(1 - t) • Z + t • S‖ ^ 2 =
      (1 - t) * ‖Z‖ ^ 2 + t * ‖S‖ ^ 2 - t * (1 - t) * ‖S - Z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.real_smul,
    add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
    sub_re, sub_im]
  ring

private lemma convex_combo_mem_ball {S Z : ℂ} (hS : S ∈ Metric.closedBall (0 : ℂ) 1)
    (hZ : Z ∈ Metric.closedBall (0 : ℂ) 1) (hSZ : S ≠ Z) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • Z + t • S ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have hS1 : ‖S‖ ≤ 1 := mem_closedBall_zero_iff.mp hS
  have hZ1 : ‖Z‖ ≤ 1 := mem_closedBall_zero_iff.mp hZ
  have hSZ_pos : 0 < ‖S - Z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ))
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hsq : ‖(1 - t) • Z + t • S‖ ^ 2 < 1 ^ 2 := by
    rw [norm_sq_convex_combo]
    have hZsq : ‖Z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Z]
    have hSsq : ‖S‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg S]
    have hlin : (1 - t) * ‖Z‖ ^ 2 + t * ‖S‖ ^ 2 ≤ 1 := by nlinarith
    have hterm : 0 < t * (1 - t) * ‖S - Z‖ ^ 2 := mul_pos (mul_pos ht0 h1t) hSZ_pos
    linarith
  nlinarith [norm_nonneg ((1 - t) • Z + t • S)]

private lemma convex_combo_mem_ball_union {U : Set ℂ} (hU_sub : U ⊆ Metric.sphere (0 : ℂ) 1)
    {S Z : ℂ} (hS : S ∈ Metric.ball (0 : ℂ) 1 ∪ U) (hZ : Z ∈ Metric.ball (0 : ℂ) 1 ∪ U)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • Z + t • S ∈ Metric.ball (0 : ℂ) 1 ∪ U := by
  have hsub : Metric.ball (0 : ℂ) 1 ∪ U ⊆ Metric.closedBall (0 : ℂ) 1 :=
    union_subset ball_subset_closedBall (hU_sub.trans sphere_subset_closedBall)
  rcases eq_or_ne S Z with rfl | hSZ
  · have hconst : (1 - t) • S + t • S = S := by rw [← add_smul, sub_add_cancel, one_smul]
    rwa [hconst]
  · rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simpa using hZ
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · simpa using hS
      · exact Or.inl (convex_combo_mem_ball (hsub hS) (hsub hZ) hSZ ht0' ht1')

/-- Segment-integral formula for `σ S - σ Z` whenever `Complex.derivExt σ g` is continuous on
`Metric.ball (0 : ℂ) 1 ∪ U`. -/
theorem sub_eq_mul_integral_derivExt_of_continuousOn {σ g : ℂ → ℂ} {U : Set ℂ}
    (hU_sub : U ⊆ Metric.sphere (0 : ℂ) 1)
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hcont : ContinuousOn (derivExt σ g) (Metric.ball (0 : ℂ) 1 ∪ U))
    {S Z : ℂ} (hS : S ∈ Metric.ball (0 : ℂ) 1 ∪ U) (hZ : Z ∈ Metric.ball (0 : ℂ) 1 ∪ U) :
    σ S - σ Z = (S - Z) * ∫ t in (0 : ℝ)..1, derivExt σ g ((1 - t) • Z + t • S) := by
  rcases eq_or_ne S Z with rfl | hSZ
  · simp
  · have hsub : Metric.ball (0 : ℂ) 1 ∪ U ⊆ Metric.closedBall (0 : ℂ) 1 :=
      union_subset ball_subset_closedBall (hU_sub.trans sphere_subset_closedBall)
    let γ : ℝ → ℂ := fun t ↦ (1 - t) • Z + t • S
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (S - Z) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • Z) ((-1 : ℝ) • Z) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const Z
      have h2 : HasDerivAt (fun s : ℝ ↦ s • S) ((1 : ℝ) • S) t :=
        (hasDerivAt_id t).smul_const S
      refine (h1.add h2).congr_deriv ?_
      simp [neg_smul, one_smul]; ring
    have hφ_cont : ContinuousOn (fun t : ℝ ↦ σ (γ t)) (Set.Icc 0 1) :=
      hσc.comp hγ_cont.continuousOn fun t ht ↦
        hsub (convex_combo_mem_ball_union hU_sub hS hZ ht.1 ht.2)
    have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ σ (γ s)) ((S - Z) * derivExt σ g (γ t)) t := fun t ht ↦ by
      have hmem : γ t ∈ Metric.ball (0 : ℂ) 1 :=
        convex_combo_mem_ball (hsub hS) (hsub hZ) hSZ ht.1 ht.2
      have hσ_at : HasDerivAt σ (derivExt σ g (γ t)) (γ t) := by
        rw [derivExt_of_mem_ball hmem]
        exact (hσd.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
      simpa [Function.comp_def, smul_eq_mul] using hσ_at.scomp t (hγ_deriv t)
    have hderiv_cont : ContinuousOn (fun t : ℝ ↦ derivExt σ g (γ t)) (Set.Icc 0 1) :=
      hcont.comp hγ_cont.continuousOn fun t ht ↦
        convex_combo_mem_ball_union hU_sub hS hZ ht.1 ht.2
    have hint : IntervalIntegrable (fun t : ℝ ↦ (S - Z) * derivExt σ g (γ t)) volume 0 1 :=
      (continuousOn_const.mul hderiv_cont).intervalIntegrable_of_Icc zero_le_one
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont hφ_deriv hint
    have hγ0 : γ 0 = Z := by simp [γ]
    have hγ1 : γ 1 = S := by simp [γ]
    rw [hγ0, hγ1, intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm

/-- Segment-integral representation
`σ S - σ Z = (S - Z) * ∫_0^1 derivExt σ g ((1 - t) • Z + t • S)` on `Metric.closedBall (0 : ℂ) 1`
whenever `Complex.derivExt σ g` is continuous on `Metric.closedBall (0 : ℂ) 1`. -/
theorem sub_eq_mul_integral_derivExt_closedBall {σ g : ℂ → ℂ}
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hcont : ContinuousOn (derivExt σ g) (Metric.closedBall (0 : ℂ) 1))
    {S Z : ℂ} (hS : S ∈ Metric.closedBall (0 : ℂ) 1)
    (hZ : Z ∈ Metric.closedBall (0 : ℂ) 1) :
    σ S - σ Z = (S - Z) * ∫ t in (0 : ℝ)..1, derivExt σ g ((1 - t) • Z + t • S) :=
  sub_eq_mul_integral_derivExt_of_continuousOn Subset.rfl hσc hσd
    ((ball_union_sphere (x := (0 : ℂ)) (ε := 1)) ▸ hcont)
    ((ball_union_sphere (x := (0 : ℂ)) (ε := 1)) ▸ hS)
    ((ball_union_sphere (x := (0 : ℂ)) (ε := 1)) ▸ hZ)

/-- Expression of `Complex.chordQuotient σ g S Z` as the segment integral of `Complex.derivExt σ g`
when `Complex.derivExt σ g` is continuous on `Metric.ball (0 : ℂ) 1 ∪ U`. -/
theorem chordQuotient_eq_integral_derivExt {σ g : ℂ → ℂ} {U : Set ℂ}
    (hU_sub : U ⊆ Metric.sphere (0 : ℂ) 1)
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hcont : ContinuousOn (derivExt σ g) (Metric.ball (0 : ℂ) 1 ∪ U))
    {S Z : ℂ} (hS : S ∈ Metric.ball (0 : ℂ) 1 ∪ U) (hZ : Z ∈ Metric.ball (0 : ℂ) 1 ∪ U) :
    chordQuotient σ g S Z = ∫ t in (0 : ℝ)..1, derivExt σ g ((1 - t) • Z + t • S) := by
  by_cases hSZ : S = Z
  · subst hSZ
    rw [chordQuotient_self]
    have hconst : (fun t : ℝ ↦ derivExt σ g ((1 - t) • S + t • S)) = fun _ ↦ derivExt σ g S := by
      ext t; rw [← add_smul, sub_add_cancel, one_smul]
    rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]
  · rw [chordQuotient_of_ne hSZ,
      sub_eq_mul_integral_derivExt_of_continuousOn hU_sub hσc hσd hcont hS hZ]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hSZ)

/-- Joint continuity of `Complex.chordQuotient σ g` on
`(Metric.ball (0 : ℂ) 1 ∪ U) ×ˢ (Metric.ball (0 : ℂ) 1 ∪ U)` whenever `Complex.derivExt σ g` is
continuous on `Metric.ball (0 : ℂ) 1 ∪ U`. -/
theorem continuousOn_chordQuotient_of_continuousOn_derivExt {σ g : ℂ → ℂ} {U : Set ℂ}
    (hU_sub : U ⊆ Metric.sphere (0 : ℂ) 1)
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hcont : ContinuousOn (derivExt σ g) (Metric.ball (0 : ℂ) 1 ∪ U)) :
    ContinuousOn (fun p : ℂ × ℂ ↦ chordQuotient σ g p.1 p.2)
      ((Metric.ball (0 : ℂ) 1 ∪ U) ×ˢ (Metric.ball (0 : ℂ) 1 ∪ U)) := by
  let W : Set ℂ := Metric.ball (0 : ℂ) 1 ∪ U
  have hsub : W ⊆ Metric.closedBall (0 : ℂ) 1 :=
    union_subset ball_subset_closedBall (hU_sub.trans sphere_subset_closedBall)
  rintro ⟨S₀, Z₀⟩ ⟨hS₀, hZ₀⟩
  by_cases hne : S₀ ≠ Z₀
  · have hopen : IsOpen ((diagonal ℂ)ᶜ) := isClosed_diagonal.isOpen_compl
    have hev : (fun p : ℂ × ℂ ↦ chordQuotient σ g p.1 p.2) =ᶠ[𝓝[W ×ˢ W] (S₀, Z₀)]
        fun p : ℂ × ℂ ↦ (σ p.1 - σ p.2) / (p.1 - p.2) :=
      Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hne))
        fun _ hp ↦ chordQuotient_of_ne hp
    have h1 : ContinuousWithinAt (fun p : ℂ × ℂ ↦ σ p.1) (W ×ˢ W) (S₀, Z₀) :=
      (hσc.mono hsub S₀ hS₀).comp continuousAt_fst.continuousWithinAt fun _ hp ↦ hp.1
    have h2 : ContinuousWithinAt (fun p : ℂ × ℂ ↦ σ p.2) (W ×ˢ W) (S₀, Z₀) :=
      (hσc.mono hsub Z₀ hZ₀).comp continuousAt_snd.continuousWithinAt fun _ hp ↦ hp.2
    exact ((h1.sub h2).div (continuousAt_fst.sub continuousAt_snd).continuousWithinAt
      (sub_ne_zero.mpr hne)).congr_of_eventuallyEq hev (chordQuotient_of_ne hne)
  · rw [not_ne_iff] at hne; subst hne
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont S₀ hS₀) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun ⟨S, Z⟩ ⟨hS, hZ⟩ hp_dist ↦ ?_⟩
    have hS_dist : dist S S₀ < δ := (le_max_left _ _).trans_lt hp_dist
    have hZ_dist : dist Z S₀ < δ := (le_max_right _ _).trans_lt hp_dist
    have hγ_cont : Continuous fun t : ℝ ↦ (1 - t) • Z + t • S :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hcomp_cont : ContinuousOn (fun t : ℝ ↦ derivExt σ g ((1 - t) • Z + t • S))
        (Set.Icc 0 1) :=
      hcont.comp hγ_cont.continuousOn fun _ ht ↦ convex_combo_mem_ball_union hU_sub hS hZ ht.1 ht.2
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ derivExt σ g ((1 - t) • Z + t • S)) volume 0 1 :=
      hcomp_cont.intervalIntegrable_of_Icc zero_le_one
    have hsub_int : chordQuotient σ g S Z - chordQuotient σ g S₀ S₀ =
        ∫ t in (0 : ℝ)..1, (derivExt σ g ((1 - t) • Z + t • S) - derivExt σ g S₀) := by
      rw [chordQuotient_eq_integral_derivExt hU_sub hσc hσd hcont hS hZ,
        chordQuotient_self, intervalIntegral.integral_sub hint1 intervalIntegrable_const]
      simp
    have hpt_bound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖derivExt σ g ((1 - t) • Z + t • S) - derivExt σ g S₀‖ ≤ ε / 2 := fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht; replace ht := Ioc_subset_Icc_self ht
      have hdist_pt : dist ((1 - t) • Z + t • S) S₀ < δ := by
        rw [dist_eq_norm] at hS_dist hZ_dist ⊢
        have hid : ((1 - t) • Z + t • S) - S₀ = (1 - t) • (Z - S₀) + t • (S - S₀) := by
          simp only [Complex.real_smul]; push_cast; ring
        have htri : ‖(1 - t) • (Z - S₀) + t • (S - S₀)‖ ≤
            (1 - t) * ‖Z - S₀‖ + t * ‖S - S₀‖ :=
          (norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1])
        have h1 : (1 - t) * ‖Z - S₀‖ ≤ (1 - t) * max ‖Z - S₀‖ ‖S - S₀‖ :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2)
        have h2 : t * ‖S - S₀‖ ≤ t * max ‖Z - S₀‖ ‖S - S₀‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1
        rw [hid]; exact htri.trans_lt (by linarith [max_lt hZ_dist hS_dist])
      exact (by simpa [dist_eq_norm] using (hδ (convex_combo_mem_ball_union hU_sub hS hZ ht.1 ht.2)
        hdist_pt).le)
    rw [dist_eq_norm, hsub_int]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bound
    rw [sub_zero, abs_one, mul_one] at hle; exact hle.trans_lt (half_lt_self hε)

/-- Joint continuity of `Complex.chordQuotient σ g` on
`(Metric.ball (0 : ℂ) 1 ∪ U) ×ˢ (Metric.ball (0 : ℂ) 1 ∪ U)` when `U` is a relatively open
subset of `Metric.sphere (0 : ℂ) 1` on which `σ` has a continuous circle derivative `g`. -/
theorem continuousOn_chordQuotient_ball_union {σ g : ℂ → ℂ} {U : Set ℂ}
    (hU_sub : U ⊆ Metric.sphere (0 : ℂ) 1)
    (hU_open : ∀ T ∈ U, U ∈ 𝓝[Metric.sphere (0 : ℂ) 1] T)
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hg_deriv : ∀ T ∈ U, HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T)
    (hg_cont : ContinuousOn g U) :
    ContinuousOn (fun p : ℂ × ℂ ↦ chordQuotient σ g p.1 p.2)
      ((Metric.ball (0 : ℂ) 1 ∪ U) ×ˢ (Metric.ball (0 : ℂ) 1 ∪ U)) :=
  continuousOn_chordQuotient_of_continuousOn_derivExt hU_sub hσc hσd
    (continuousOn_derivExt_ball_union hU_sub hU_open hσc hσd hg_deriv hg_cont)

/-- Joint continuity of `Complex.chordQuotient σ g` for `U = V ∩ Metric.sphere (0 : ℂ) 1` with
`V` open. -/
theorem continuousOn_chordQuotient_ball_union_of_isOpen {σ g : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V)
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hg_deriv : ∀ T ∈ V ∩ Metric.sphere (0 : ℂ) 1,
      HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T)
    (hg_cont : ContinuousOn g (V ∩ Metric.sphere (0 : ℂ) 1)) :
    ContinuousOn (fun p : ℂ × ℂ ↦ chordQuotient σ g p.1 p.2)
      ((Metric.ball (0 : ℂ) 1 ∪ (V ∩ Metric.sphere (0 : ℂ) 1)) ×ˢ
        (Metric.ball (0 : ℂ) 1 ∪ (V ∩ Metric.sphere (0 : ℂ) 1))) :=
  continuousOn_chordQuotient_ball_union inter_subset_right
    (fun _ hT ↦ Filter.inter_mem (nhdsWithin_le_nhds (hV.mem_nhds hT.1)) self_mem_nhdsWithin)
    hσc hσd hg_deriv hg_cont

/-- Global unit-circle specialization of `Complex.continuousOn_chordQuotient_ball_union`. -/
theorem continuousOn_chordQuotient_closedBall {σ g : ℂ → ℂ}
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hg_deriv : ∀ T ∈ Metric.sphere (0 : ℂ) 1,
      HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T)
    (hg_cont : ContinuousOn g (Metric.sphere (0 : ℂ) 1)) :
    ContinuousOn (fun p : ℂ × ℂ ↦ chordQuotient σ g p.1 p.2)
      (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) := by
  rw [← (ball_union_sphere : Metric.ball (0 : ℂ) 1 ∪ Metric.sphere (0 : ℂ) 1 = _)]
  exact continuousOn_chordQuotient_ball_union Subset.rfl (fun _ _ ↦ self_mem_nhdsWithin)
    hσc hσd hg_deriv hg_cont

/-- **Solid disk derivative theorem** (Walsh–Sewell / Tamrazov): under the boundary circle
differentiability hypotheses near `Z₀ ∈ Metric.sphere (0 : ℂ) 1`, `σ` has solid complex
derivative `g Z₀` within `Metric.closedBall (0 : ℂ) 1` at `Z₀`. -/
theorem hasDerivWithinAt_closedBall_of_hasDerivWithinAt_sphere
    {σ g : ℂ → ℂ} {U : Set ℂ} {Z₀ : ℂ}
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1)
    (hU : U ∈ 𝓝[Metric.sphere (0 : ℂ) 1] Z₀)
    (hg_deriv : ∀ T ∈ U, HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T)
    (hg_cont : ContinuousOn g U) :
    HasDerivWithinAt σ (g Z₀) (Metric.closedBall (0 : ℂ) 1) Z₀ := by
  obtain ⟨δ, hδ_pos, hU_ball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  let U' : Set ℂ := Metric.ball Z₀ δ ∩ Metric.sphere (0 : ℂ) 1
  have hU'_open : ∀ T ∈ U', U' ∈ 𝓝[Metric.sphere (0 : ℂ) 1] T := fun _ hT ↦
    Filter.inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hT.1)) self_mem_nhdsWithin
  have hZ₀_U' : Z₀ ∈ U' := ⟨mem_ball_self hδ_pos, hZ₀⟩
  have hq_cont := continuousOn_chordQuotient_ball_union inter_subset_right hU'_open hσc hσd
    (fun T hT ↦ hg_deriv T (hU_ball hT)) (hg_cont.mono hU_ball)
  let W : Set ℂ := Metric.ball (0 : ℂ) 1 ∪ U'
  have hq_Z₀ : ContinuousWithinAt (fun S : ℂ ↦ chordQuotient σ g S Z₀) W Z₀ := by
    have hc : ContinuousAt (fun S : ℂ ↦ (S, Z₀)) Z₀ :=
      (continuousAt_id : ContinuousAt (fun S : ℂ ↦ S) Z₀).prodMk continuousAt_const
    exact ContinuousWithinAt.comp (g := fun p : ℂ × ℂ ↦ chordQuotient σ g p.1 p.2)
      (f := fun S : ℂ ↦ (S, Z₀))
      (hq_cont (Z₀, Z₀) ⟨Or.inr hZ₀_U', Or.inr hZ₀_U'⟩) hc.continuousWithinAt
      fun S hS ↦ ⟨hS, Or.inr hZ₀_U'⟩
  have hW_mem : W ∈ 𝓝[Metric.closedBall (0 : ℂ) 1] Z₀ := by
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨δ, hδ_pos, fun S hS ↦ ?_⟩
    have hunion : Metric.ball (0 : ℂ) 1 ∪ Metric.sphere (0 : ℂ) 1 = Metric.closedBall (0 : ℂ) 1 :=
      ball_union_sphere
    rcases hunion.symm ▸ hS.2 with hball | hsphere
    · exact Or.inl hball
    · exact Or.inr ⟨hS.1, hsphere⟩
  have hlim : Tendsto (fun S : ℂ ↦ chordQuotient σ g S Z₀)
      (𝓝[Metric.closedBall (0 : ℂ) 1] Z₀) (𝓝 (g Z₀)) := by
    have hval : chordQuotient σ g Z₀ Z₀ = g Z₀ := by
      rw [chordQuotient_self, derivExt_of_mem_sphere hZ₀]
    rw [← hval]
    have hnhd_eq : 𝓝[W] Z₀ = 𝓝[Metric.closedBall (0 : ℂ) 1] Z₀ :=
      le_antisymm (nhdsWithin_mono Z₀ (union_subset ball_subset_closedBall
        (inter_subset_right.trans sphere_subset_closedBall))) (nhdsWithin_le_iff.mpr hW_mem)
    exact hnhd_eq ▸ hq_Z₀.tendsto
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : slope σ Z₀ =ᶠ[𝓝[Metric.closedBall (0 : ℂ) 1 \ {Z₀}] Z₀]
      fun S : ℂ ↦ chordQuotient σ g S Z₀ := by
    filter_upwards [self_mem_nhdsWithin] with S hS
    rw [slope_def_field, chordQuotient_of_ne (fun h ↦ hS.2 (mem_singleton_iff.mpr h))]
  exact (hlim.mono_left (nhdsWithin_mono Z₀ sdiff_subset)).congr' hslope_eq.symm

/-- Global unit-circle specialization of
`Complex.hasDerivWithinAt_closedBall_of_hasDerivWithinAt_sphere`. -/
theorem hasDerivWithinAt_closedBall_of_sphere {σ g : ℂ → ℂ}
    (hσc : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1))
    (hσd : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1))
    (hg_deriv : ∀ T ∈ Metric.sphere (0 : ℂ) 1,
      HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T)
    (hg_cont : ContinuousOn g (Metric.sphere (0 : ℂ) 1))
    {Z₀ : ℂ} (hZ₀ : Z₀ ∈ Metric.sphere (0 : ℂ) 1) :
    HasDerivWithinAt σ (g Z₀) (Metric.closedBall (0 : ℂ) 1) Z₀ :=
  hasDerivWithinAt_closedBall_of_hasDerivWithinAt_sphere hσc hσd hZ₀ self_mem_nhdsWithin
    hg_deriv hg_cont

end MainTheorems

/-! ### Section 4: Positive Benchmark Witness and Sharpness Counterexamples -/

section Witnesses

/-- Positive benchmark witness on the full unit circle: for `σ z = z + (1 / 2) * z ^ 2` and
`g z = 1 + z`, all hypotheses of the Walsh–Sewell / Tamrazov theorems hold globally on
`Metric.sphere (0 : ℂ) 1`, yielding solid derivatives on `Metric.closedBall (0 : ℂ) 1` and joint
continuity of `Complex.chordQuotient σ g` on `closedBall 0 1 ×ˢ closedBall 0 1`. -/
theorem walshSewell_polynomial_witness :
    let σ : ℂ → ℂ := fun z ↦ z + (1 / 2 : ℂ) * z ^ 2
    let g : ℂ → ℂ := fun z ↦ 1 + z
    ContinuousOn (derivExt σ g) (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ Z₀ ∈ Metric.sphere (0 : ℂ) 1,
        HasDerivWithinAt σ (g Z₀) (Metric.closedBall (0 : ℂ) 1) Z₀) ∧
      ContinuousOn (fun p : ℂ × ℂ ↦ chordQuotient σ g p.1 p.2)
        (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) := by
  intro σ g
  have hσ_diff : Differentiable ℂ σ := fun z ↦
    differentiableAt_id.add ((differentiableAt_const _).mul (differentiableAt_id.pow 2))
  have hσ_deriv : ∀ z : ℂ, HasDerivAt σ (g z) z := fun z ↦ by
    have h2 : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * w ^ 2) ((1 / 2 : ℂ) * (2 * z ^ 1)) z :=
      (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℂ)
    refine ((hasDerivAt_id z).add h2).congr_deriv ?_
    simp [g]
  have hg_cont : ContinuousOn g (Metric.sphere (0 : ℂ) 1) :=
    (continuous_const.add continuous_id).continuousOn
  have hg_deriv : ∀ T ∈ Metric.sphere (0 : ℂ) 1,
      HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T := fun T _ ↦
    (hσ_deriv T).hasDerivWithinAt
  exact ⟨continuousOn_derivExt_closedBall hσ_diff.continuous.continuousOn
      hσ_diff.differentiableOn hg_deriv hg_cont,
    fun _ hZ₀ ↦ hasDerivWithinAt_closedBall_of_sphere hσ_diff.continuous.continuousOn
      hσ_diff.differentiableOn hg_deriv hg_cont hZ₀,
    continuousOn_chordQuotient_closedBall hσ_diff.continuous.continuousOn
      hσ_diff.differentiableOn hg_deriv hg_cont⟩

/-- **Sharpness counterexample (boundary continuity of `σ` required)**:
`Set.indicator (Metric.ball (0 : ℂ) 1) id` is holomorphic on `ball 0 1`, continuous on
`sphere 0 1`, and differentiable along `sphere 0 1` with `g ≡ 0`, yet `deriv σ` tends to `1 ≠ 0`
along `𝓝[ball 0 1] 1` and `σ` fails `HasDerivWithinAt σ (g 1) (closedBall 0 1) 1`. -/
theorem not_tendsto_deriv_of_not_continuousOn_closedBall :
    let σ : ℂ → ℂ := Set.indicator (Metric.ball (0 : ℂ) 1) id
    let g : ℂ → ℂ := fun _ ↦ 0
    DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1) ∧
      ContinuousOn σ (Metric.sphere (0 : ℂ) 1) ∧
      (∀ T ∈ Metric.sphere (0 : ℂ) 1, HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T) ∧
      ContinuousOn g (Metric.sphere (0 : ℂ) 1) ∧
      ¬ Tendsto (deriv σ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 (g 1)) ∧
      ¬ HasDerivWithinAt σ (g 1) (Metric.closedBall (0 : ℂ) 1) 1 := by
  intro σ g
  have hσ_diff : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_id.congr fun _ hz ↦ Set.indicator_of_mem hz id
  have hσ_sph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, σ z = 0 := fun z hz ↦
    Set.indicator_of_notMem (Set.disjoint_left.mp sphere_disjoint_ball hz) id
  have hg_deriv : ∀ T ∈ Metric.sphere (0 : ℂ) 1,
      HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T := fun T hT ↦
    (hasDerivWithinAt_const T (Metric.sphere (0 : ℂ) 1) (0 : ℂ)).congr
      (fun z hz ↦ hσ_sph z hz) (hσ_sph T hT)
  have hnot_lim : ¬ Tendsto (deriv σ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 (g 1)) := by
    intro hlim
    have hev : deriv σ =ᶠ[𝓝[Metric.ball (0 : ℂ) 1] 1] fun _ : ℂ ↦ (1 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have heq : σ =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ Set.indicator_of_mem hw id
      simpa using heq.deriv_eq
    have hne_bot : (𝓝[Metric.ball (0 : ℂ) 1] (1 : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball 0 one_ne_zero]; simp
    have heq := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
    norm_num [g] at heq
  have hnot_solid : ¬ HasDerivWithinAt σ (g 1) (Metric.closedBall (0 : ℂ) 1) 1 := by
    intro hd
    let seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hseq_lim : Tendsto seq atTop (𝓝 1) := by
      simpa [seq] using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hseq_C : Tendsto (fun n : ℕ ↦ (seq n : ℂ)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hseq_lim
    have hmem_ball : ∀ n : ℕ, (seq n : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      constructor <;> dsimp [seq] <;> linarith
    have hrad : Tendsto (fun n : ℕ ↦ (seq n : ℂ)) atTop (𝓝[Metric.closedBall (0 : ℂ) 1] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_C
        (Eventually.of_forall fun n ↦ ball_subset_closedBall (hmem_ball n))
    have heq := tendsto_nhds_unique
      (hseq_C.congr fun n ↦ (Set.indicator_of_mem (hmem_ball n) id).symm)
      (hd.continuousWithinAt.tendsto.comp hrad)
    rw [hσ_sph 1 (by simp)] at heq; norm_num at heq
  exact ⟨hσ_diff, continuousOn_const.congr fun z hz ↦ hσ_sph z hz, hg_deriv, continuousOn_const,
    hnot_lim, hnot_solid⟩

/-- **Sharpness counterexample (continuity of `g` on the circle neighborhood required)**:
the disk-algebra function `σ z = (1 - z) ^ 2 * Complex.exp (-1 / (1 - z))` (which vanishes at `1`)
is continuous on `closedBall 0 1`, holomorphic on `ball 0 1`, and differentiable at every single
point of `sphere 0 1` with circle derivative `g T`, yet `g` is discontinuous at `1` and `deriv σ`
fails to converge to `g 1 = 0` along `𝓝[ball 0 1] 1`. -/
theorem not_tendsto_deriv_of_not_continuousOn_circleDeriv :
    let σ : ℂ → ℂ := fun z ↦ (1 - z) ^ 2 * Complex.exp (-1 / (1 - z))
    let g : ℂ → ℂ := fun T ↦ if T = 1 then 0 else (2 * (T - 1) - 1) * Complex.exp (-1 / (1 - T))
    ContinuousOn σ (Metric.closedBall (0 : ℂ) 1) ∧
      DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1) ∧
      (∀ T ∈ Metric.sphere (0 : ℂ) 1, HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T) ∧
      ¬ Tendsto (deriv σ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 (g 1)) := by
  intro σ g
  have hre_pos : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 1 → 0 < (1 - z).re := by
    intro z hz hne
    have hnorm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    rcases lt_or_eq_of_le ((Complex.re_le_norm z).trans hnorm) with hlt | heq
    · simp [sub_re, hlt]
    · exfalso
      have hsq : z.re * z.re + z.im * z.im ≤ 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
      exact hne (Complex.ext (by simpa using heq) (by simp; nlinarith))
  have hexp_le : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 1 →
      ‖Complex.exp (-1 / (1 - z))‖ ≤ 1 := fun z hz hne ↦ by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hdiv_re : (-1 / (1 - z)).re = -((1 - z).re / ‖1 - z‖ ^ 2) := by
      rw [neg_div, neg_re, Complex.div_re]; simp [Complex.normSq_eq_norm_sq]
    rw [hdiv_re]
    exact neg_nonpos.mpr (div_nonneg (hre_pos z hz hne).le (sq_nonneg _))
  have hσ_norm_le : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖σ z‖ ≤ ‖1 - z‖ ^ 2 := fun z hz ↦ by
    by_cases h1 : z = 1
    · simp [σ, h1]
    · simp only [σ, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (hexp_le z hz h1)
  have hderiv_ne : ∀ z : ℂ, z ≠ 1 → HasDerivAt σ (g z) z := fun z hz ↦ by
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hid : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
    have hd1 : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (2 * (z - 1)) z :=
      ((hid.const_sub 1).pow 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun w : ℂ ↦ -1 / (1 - w)) (-(1 - z) ^ (-2 : ℤ)) z := by
      have hfun : (fun w : ℂ ↦ -1 / (1 - w)) = fun w : ℂ ↦ -((1 - w)⁻¹) := by ext w; ring
      rw [hfun]
      refine ((hid.const_sub 1).inv h1z).neg.congr_deriv ?_
      rw [zpow_neg, zpow_two]; field_simp [h1z]
    refine (hd1.mul hd2.cexp).congr_deriv ?_
    simp only [g, ite_eq_right hz]
    rw [zpow_neg, zpow_two]; field_simp [h1z]; ring
  have hσ_cont : ContinuousOn σ (Metric.closedBall (0 : ℂ) 1) := fun z hz ↦ by
    by_cases h1 : z = 1
    · subst h1
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨min 1 (Real.sqrt ε), lt_min one_pos (Real.sqrt_pos.mpr hε), fun w hw hw_dist ↦ ?_⟩
      simp only [show σ 1 = 0 by simp [σ], dist_zero_right]
      have hlt : ‖1 - w‖ < Real.sqrt ε := by
        rw [norm_sub_rev, ← dist_eq_norm]; exact hw_dist.trans_le (min_le_right _ _)
      have hsq : ‖1 - w‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (1 - w)]) hlt
      rw [Real.sq_sqrt hε.le] at hsq
      exact (hσ_norm_le w hw).trans_lt hsq
    · exact (hderiv_ne z h1).continuousAt.continuousWithinAt
  have hσ_diff : DifferentiableOn ℂ σ (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hne : z ≠ 1 := by rintro rfl; rw [mem_ball_zero_iff] at hz; norm_num at hz
    exact (hderiv_ne z hne).differentiableAt.differentiableWithinAt
  have hg_deriv : ∀ T ∈ Metric.sphere (0 : ℂ) 1,
      HasDerivWithinAt σ (g T) (Metric.sphere (0 : ℂ) 1) T := fun T _ ↦ by
    by_cases h1 : T = 1
    · subst h1
      simp only [g, ite_true]
      rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
      intro ε hε
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨ε, hε, fun z hz_dist hz_in ↦ ?_⟩
      have hzne : z ≠ 1 := fun h ↦ hz_in.2 (mem_singleton_iff.mpr h)
      have hnz : ‖1 - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hzne))
      rw [slope_def_field, show σ 1 = 0 by simp [σ], sub_zero, dist_zero_right]
      have hnorm : ‖σ z / (z - 1)‖ ≤ ‖1 - z‖ := by
        calc ‖σ z / (z - 1)‖
            = ‖1 - z‖ * ‖Complex.exp (-1 / (1 - z))‖ := by
                simp only [σ]
                rw [norm_div, norm_mul, norm_pow, norm_sub_rev z 1, sq]
                field_simp [hnz]
          _ ≤ ‖1 - z‖ * 1 := mul_le_mul_of_nonneg_left
                (hexp_le z (sphere_subset_closedBall hz_in.1) hzne) (norm_nonneg _)
          _ = ‖1 - z‖ := mul_one _
      rw [norm_sub_rev, ← dist_eq_norm] at hnorm
      exact hnorm.trans_lt hz_dist
    · exact (hderiv_ne T h1).hasDerivWithinAt
  have hnot_lim : ¬ Tendsto (deriv σ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 (g 1)) := by
    intro hlim
    let z : ℕ → ℂ := fun n ↦ (Complex.I * ((n : ℂ) + 1)) / (1 + Complex.I * ((n : ℂ) + 1))
    have hden_ne : ∀ n : ℕ, 1 + Complex.I * ((n : ℂ) + 1) ≠ 0 := fun n h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
    have hz_ball : ∀ n : ℕ, z n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ by
      rw [mem_ball_zero_iff]
      have hden : ‖1 + Complex.I * ((n : ℂ) + 1)‖ ^ 2 = 1 + ((n : ℝ) + 1) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      have hnum : ‖Complex.I * ((n : ℂ) + 1)‖ ^ 2 = ((n : ℝ) + 1) ^ 2 := by
        rw [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
          ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hsq : ‖z n‖ ^ 2 < 1 ^ 2 := by
        rw [norm_div, div_pow, hnum, hden, one_pow,
          div_lt_one (by positivity : (0 : ℝ) < 1 + ((n : ℝ) + 1) ^ 2)]
        linarith
      nlinarith [norm_nonneg (z n)]
    have hz_tendsto : Tendsto z atTop (𝓝[Metric.ball (0 : ℂ) 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hz_ball)
      have heq : ∀ n : ℕ, z n = 1 - 1 / (1 + Complex.I * ((n : ℂ) + 1)) := fun n ↦ by
        dsimp [z]; field_simp [hden_ne n]; ring
      have hden_tendsto : Tendsto (fun n : ℕ ↦ ‖1 + Complex.I * ((n : ℂ) + 1)‖) atTop atTop := by
        have hge : ∀ n : ℕ, (n : ℝ) + 1 ≤ ‖1 + Complex.I * ((n : ℂ) + 1)‖ := fun n ↦ by
          have him : ((1 + Complex.I * ((n : ℂ) + 1)).im) = (n : ℝ) + 1 := by simp
          simpa [him] using Complex.im_le_norm (1 + Complex.I * ((n : ℂ) + 1))
        exact tendsto_atTop_mono hge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hinv0 : Tendsto (fun n : ℕ ↦ (1 : ℂ) / (1 + Complex.I * ((n : ℂ) + 1))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [norm_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden_tendsto
      simpa [sub_zero] using ((tendsto_const_nhds (x := (1 : ℂ))).sub hinv0).congr fun n ↦
        (heq n).symm
    have hlim_seq : Tendsto (fun n : ℕ ↦ ‖deriv σ (z n)‖) atTop (𝓝 ‖g 1‖) :=
      (continuous_norm.continuousAt.tendsto.comp hlim).comp hz_tendsto
    have hnorm_seq : ∀ n : ℕ, ‖deriv σ (z n)‖ = ‖2 * (z n - 1) - 1‖ * Real.exp (-1) := fun n ↦ by
      have hz1 : z n ≠ 1 := by
        rintro h; have hb := hz_ball n; rw [h, mem_ball_zero_iff] at hb; norm_num at hb
      rw [(hderiv_ne (z n) hz1).deriv]
      simp only [g, ite_eq_right hz1]
      have hexp_eq : -1 / (1 - z n) = (-1 : ℂ) - Complex.I * ((n : ℂ) + 1) := by
        dsimp [z]; field_simp [hden_ne n]; ring
      rw [hexp_eq, norm_mul, Complex.norm_exp]; simp
    have hlim_exp : Tendsto (fun n : ℕ ↦ ‖2 * (z n - 1) - 1‖ * Real.exp (-1))
        atTop (𝓝 (1 * Real.exp (-1))) := by
      have hlin : Tendsto (fun n : ℕ ↦ ‖2 * (z n - 1) - 1‖) atTop (𝓝 ‖2 * ((1 : ℂ) - 1) - 1‖) :=
        continuous_norm.continuousAt.tendsto.comp ((tendsto_const_nhds.mul
          ((hz_tendsto.mono_right nhdsWithin_le_nhds).sub tendsto_const_nhds)).sub
            tendsto_const_nhds)
      simpa using hlin.mul tendsto_const_nhds
    have heq := tendsto_nhds_unique hlim_exp (hlim_seq.congr fun n ↦ hnorm_seq n)
    have hg1 : g 1 = 0 := by simp [g]
    rw [hg1, norm_zero, one_mul] at heq; exact (Real.exp_pos (-1)).ne' heq
  exact ⟨hσ_cont, hσ_diff, hg_deriv, hnot_lim⟩

end Witnesses

end Complex

end
