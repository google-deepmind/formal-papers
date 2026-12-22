/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedBanach.Basic
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Complex.TaylorSeries
public import TauCeti.Analysis.Complex.IteratedDeriv

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Möbius Involutions, Kernel Powers, and Taylor Estimates on $\mathbb{D}$

This module develops the complex-analytic Möbius and power-series machinery on the open unit disc
`Metric.ball (0 : ℂ) 1` used in weighted differentiation composition operator theory:

1. **Involutive disc Möbius automorphisms**: `Complex.diskMoebius a z = -Complex.blaschkeFactor a z
   = (a - z) / (1 - star a * z)`, its involutive identity, pseudohyperbolic modulus identity,
   holomorphicity, and derivatives.
2. **Reproducing kernel test powers**: `Complex.diskKernelPower γ a z`
   ($(1 - |a|^2)^\gamma / (1 - \bar{a}z)^{2\gamma}$), `Complex.diskKernelMoebiusPow γ k a z`
   ($f_a(z) \sigma_a(z)^k$), joint continuity on $\mathbb{D} \times \mathbb{D}$, exact iterated
   derivatives at $z = a$ (vanishing for orders `< k` and equal to
   $(-1)^k k! (1 - |a|^2)^{-(k+\gamma)}$ at order `k`), and unit-ball membership in
   `Complex.DiskHInftySpace` and `Complex.DiskGrowthSpace α`.
3. **Rising-factorial series and negative-binomial estimates**:
   `Complex.risingCoeff`, negative-binomial Taylor expansions, and elementary exponential/power
   bounds on rising-factorial ratios.

## Main declarations

* `Complex.diskMoebius`, `Complex.diskMoebius_invol`, `Complex.one_sub_norm_diskMoebius_sq`,
  `Complex.mapsTo_ball_diskMoebius`, `Complex.bijOn_ball_diskMoebius`,
  `Complex.differentiableOn_diskMoebius`, `Complex.hasDerivAt_diskMoebius`.
* `Complex.diskKernelPower`, `Complex.diskKernelPower_eq_ofReal_mul_cpow`,
  `Complex.norm_diskKernelPower`, `Complex.differentiableOn_diskKernelPower`.
* `Complex.diskKernelMoebiusPow`, `Complex.differentiableOn_diskKernelMoebiusPow`,
  `Complex.continuousOn_diskKernelMoebiusPow_prod`,
  `Complex.iteratedDeriv_diskKernelMoebiusPow_self_of_lt`,
  `Complex.iteratedDeriv_diskKernelMoebiusPow_self`,
  `Complex.norm_iteratedDeriv_diskKernelMoebiusPow_self`.
* `Complex.DiskHInftySpace.kernelMoebiusPow`, `Complex.DiskHInftySpace.kernelComplement`,
  `Complex.DiskGrowthSpace.kernelMoebiusPow`.
* `Complex.risingCoeff`, `Complex.hasSum_one_sub_mul_cpow`,
  `Complex.hasSum_one_sub_mul_rpow_real`, `Complex.risingCoeff_ratio_le`.

## References

* K. Zhu, *Operator Theory in Function Spaces*, AMS (2007).
* J. Arazy, S. D. Fisher, J. Peetre, *Hankel Operators on Weighted Bergman Spaces*, Amer. J. Math.
  110(6) (1988), 989–1053.
* Ž. Čučković, R. Zhao, *Weighted composition operators between different weighted Bergman spaces
  and different Hardy spaces*, Illinois J. Math. 51(2) (2007), 479–498.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### Section 1: Involutive Disc Möbius Automorphisms -/

section DiskMoebius

private lemma one_sub_norm_sq_pos' {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- For `a, z ∈ Metric.ball (0 : ℂ) 1`, `1 - star a * z` lies in `Complex.slitPlane`. -/
theorem one_sub_star_mul_mem_slitPlane {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    1 - star a * z ∈ slitPlane := by
  simpa [Complex.star_def] using
    one_sub_conj_mul_mem_slitPlane (mem_ball_zero_iff.mp ha) (ball_subset_closedBall hz)

/-- For `a, z ∈ Metric.ball (0 : ℂ) 1`, `1 - star a * z ≠ 0`. -/
theorem one_sub_star_mul_ne_zero_of_mem_ball {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    1 - star a * z ≠ 0 :=
  slitPlane_ne_zero (one_sub_star_mul_mem_slitPlane ha hz)

/-- The involutive unit-disc Möbius automorphism $\sigma_a(z) = \frac{a - z}{1 - \bar{a} z}
= -b_a(z)$ exchanging `a` and `0`. -/
@[expose] def diskMoebius (a z : ℂ) : ℂ :=
  -blaschkeFactor a z

/-- Definitional formula for `Complex.diskMoebius`. -/
theorem diskMoebius_def (a z : ℂ) :
    diskMoebius a z = (a - z) / (1 - star a * z) := by
  rw [diskMoebius, blaschkeFactor_def, ← neg_div, neg_sub, Complex.star_def]

@[simp, grind =]
theorem diskMoebius_self (a : ℂ) : diskMoebius a a = 0 := by
  simp [diskMoebius]

@[simp, grind =]
theorem diskMoebius_zero (z : ℂ) : diskMoebius 0 z = -z := by
  simp [diskMoebius]

@[simp, grind =]
theorem diskMoebius_apply_zero (a : ℂ) : diskMoebius a 0 = a := by
  simp [diskMoebius, blaschkeFactor_def]

/-- Algebraic factorization `diskMoebius a z = (z - a) * (-(1 - star a * z)⁻¹)`. -/
theorem diskMoebius_eq_sub_mul (a z : ℂ) :
    diskMoebius a z = (z - a) * (-(1 - star a * z)⁻¹) := by
  rw [diskMoebius_def]
  ring

/-- Involution property `diskMoebius a (diskMoebius a z) = z` on `Metric.ball (0 : ℂ) 1`. -/
theorem diskMoebius_invol {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    diskMoebius a (diskMoebius a z) = z := by
  simpa [diskMoebius] using
    neg_blaschkeFactor_neg_blaschkeFactor (mem_ball_zero_iff.mp ha) (ball_subset_closedBall hz)

/-- Pseudohyperbolic identity
`1 - ‖diskMoebius a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star a * z‖ ^ 2`. -/
theorem one_sub_norm_diskMoebius_sq {a z : ℂ} (hden : 1 - star a * z ≠ 0) :
    1 - ‖diskMoebius a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
  have h1 := one_sub_norm_blaschkeFactor_sq (a := a) (z := z)
    (by simpa [Complex.star_def] using hden)
  simpa [diskMoebius, Complex.star_def] using h1

/-- For `a ∈ Metric.ball (0 : ℂ) 1`, `diskMoebius a` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_ball_diskMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MapsTo (diskMoebius a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff, diskMoebius, norm_neg]
  exact norm_blaschkeFactor_lt_one (mem_ball_zero_iff.mp ha) hz

/-- For `a ∈ Metric.ball (0 : ℂ) 1`, `diskMoebius a` is a bijection on `Metric.ball (0 : ℂ) 1`. -/
theorem bijOn_ball_diskMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    BijOn (diskMoebius a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  refine ⟨mapsTo_ball_diskMoebius ha, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · simpa [diskMoebius_invol ha hx, diskMoebius_invol ha hy] using congrArg (diskMoebius a) hxy
  · exact ⟨diskMoebius a y, mapsTo_ball_diskMoebius ha hy, diskMoebius_invol ha hy⟩

/-- Holomorphicity of `diskMoebius a` on `Metric.ball (0 : ℂ) 1` for `a ∈ Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_diskMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (diskMoebius a) (ball (0 : ℂ) 1) :=
  (differentiableOn_blaschkeFactor_ball (mem_ball_zero_iff.mp ha)).neg

/-- Complex derivative of `diskMoebius a` at any `z` with `1 - star a * z ≠ 0`. -/
theorem hasDerivAt_diskMoebius {a z : ℂ} (hden : 1 - star a * z ≠ 0) :
    HasDerivAt (diskMoebius a) (-((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z) ^ 2) z := by
  exact (hasDerivAt_blaschkeFactor_of_ne_zero
    (by simpa [Complex.star_def] using hden)).neg.congr_deriv
    (by rw [neg_div, Complex.star_def])

end DiskMoebius

/-! ### Section 2: Reproducing Kernel Test Powers and Iterated Derivatives -/

section KernelMoebiusPow

/-- The reproducing-kernel test power
`f_a(z) = ((1 - ‖a‖ ^ 2) / (1 - star a * z) ^ 2) ^ γ`. -/
@[expose] def diskKernelPower (γ : ℝ) (a z : ℂ) : ℂ :=
  (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z) ^ 2) ^ (γ : ℂ)

/-- Definitional formula for `Complex.diskKernelPower`. -/
theorem diskKernelPower_def (γ : ℝ) (a z : ℂ) :
    diskKernelPower γ a z = (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z) ^ 2) ^ (γ : ℂ) := rfl

@[simp, grind =]
theorem diskKernelPower_zero (a z : ℂ) : diskKernelPower 0 a z = 1 := by
  simp [diskKernelPower]

private lemma log_div_sq_of_re_pos {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : 0 < w.re) :
    Complex.log ((r : ℂ) / w ^ 2) = (Real.log r : ℂ) - 2 * Complex.log w := by
  have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have habs : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have harg_w : -Real.pi < w.arg ∧ w.arg ≤ Real.pi :=
    ⟨by linarith [abs_lt.mp habs], by linarith [abs_lt.mp habs]⟩
  have harg_inv : -Real.pi < -(2 * w.arg) ∧ -(2 * w.arg) ≤ Real.pi :=
    ⟨by linarith [abs_lt.mp habs], by linarith [abs_lt.mp habs]⟩
  have hw_exp : Complex.exp ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) = w := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hw0)]
    exact Complex.norm_mul_exp_arg_mul_I w
  have hlog_w : Complex.log w = (Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I := by
    nth_rw 1 [← hw_exp]
    rw [Complex.log_exp]
    · simp [harg_w.1]
    · simp [harg_w.2]
  have hr_exp : (r : ℂ) = Complex.exp (Real.log r : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hr]
  have hw2_exp : w ^ 2 = Complex.exp (2 * ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I)) := by
    nth_rw 1 [← hw_exp]
    rw [← exp_natCast_mul]
    norm_num
  have hdiv_exp : (r : ℂ) / w ^ 2 =
      Complex.exp (((Real.log r - 2 * Real.log ‖w‖ : ℝ) : ℂ) +
        ((-(2 * w.arg) : ℝ) : ℂ) * Complex.I) := by
    rw [hr_exp, hw2_exp, ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have hlog_div : Complex.log ((r : ℂ) / w ^ 2) =
      ((Real.log r - 2 * Real.log ‖w‖ : ℝ) : ℂ) + ((-(2 * w.arg) : ℝ) : ℂ) * Complex.I := by
    rw [hdiv_exp, Complex.log_exp]
    · simp [harg_inv.1]
    · simp [harg_inv.2]
  rw [hlog_div, hlog_w]
  push_cast
  ring

/-- Product splitting
`diskKernelPower γ a z = ((1 - ‖a‖ ^ 2) ^ γ : ℂ) * (1 - star a * z) ^ (-2 * γ : ℂ)`
on `Metric.ball (0 : ℂ) 1` without branch-cut ambiguity. -/
theorem diskKernelPower_eq_ofReal_mul_cpow (γ : ℝ) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    diskKernelPower γ a z =
      (((1 - ‖a‖ ^ 2 : ℝ) ^ γ : ℝ) : ℂ) * (1 - star a * z) ^ ((-2 * γ : ℝ) : ℂ) := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
  have hw : 0 < (1 - star a * z).re := by
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hmul : ‖star a * z‖ < 1 := by
      rw [norm_mul, norm_star]
      nlinarith [norm_nonneg a, norm_nonneg z]
    have hre_le := Complex.re_le_norm (star a * z)
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hw0 : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball ha hz
  have hdiv0 : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z) ^ 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr h1a.ne') (pow_ne_zero 2 hw0)
  rw [diskKernelPower_def, Complex.cpow_def_of_ne_zero hdiv0,
    Complex.cpow_def_of_ne_zero hw0, Real.rpow_def_of_pos h1a, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  rw [log_div_sq_of_re_pos h1a hw]
  push_cast
  ring

/-- Modulus identity `‖diskKernelPower γ a z‖ = ((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ γ`
for `a, z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_diskKernelPower (γ : ℝ) {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖diskKernelPower γ a z‖ = ((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ γ := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
  have hden0 : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball ha hz
  have hden_pos : 0 < ‖1 - star a * z‖ := norm_pos_iff.mpr hden0
  have hcpow_norm :
      ‖(1 - star a * z) ^ ((-2 * γ : ℝ) : ℂ)‖ = ‖1 - star a * z‖ ^ (-2 * γ) := by
    rw [Complex.cpow_def_of_ne_zero hden0, Complex.norm_exp,
      Real.rpow_def_of_pos hden_pos]
    congr 1
    simp [Complex.log_re]
  rw [diskKernelPower_eq_ofReal_mul_cpow γ ha hz, norm_mul,
    Complex.norm_of_nonneg (Real.rpow_nonneg h1a.le γ), hcpow_norm,
    Real.div_rpow h1a.le (sq_nonneg _), div_eq_mul_inv,
    ← Real.rpow_natCast ‖1 - star a * z‖ 2, ← Real.rpow_mul hden_pos.le,
    ← Real.rpow_neg hden_pos.le]
  congr 2
  ring

/-- Holomorphicity of `z ↦ diskKernelPower γ a z` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_diskKernelPower (γ : ℝ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (diskKernelPower γ a) (ball (0 : ℂ) 1) := by
  refine DifferentiableOn.congr (fun z hz ↦ ?_)
    (fun z hz ↦ diskKernelPower_eq_ofReal_mul_cpow γ ha hz)
  refine DifferentiableWithinAt.const_mul ?_ _
  exact (((differentiableAt_const (1 : ℂ)).sub
    ((differentiableAt_const (star a)).mul differentiableAt_id)).cpow_const
    (one_sub_star_mul_mem_slitPlane ha hz)).differentiableWithinAt

/-- Value of `diskKernelPower γ a` at the center `a`:
`diskKernelPower γ a a = (((1 - ‖a‖ ^ 2) ^ (-γ) : ℝ) : ℂ)`. -/
theorem diskKernelPower_self (γ : ℝ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    diskKernelPower γ a a = (((1 - ‖a‖ ^ 2 : ℝ) ^ (-γ) : ℝ) : ℂ) := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
  have hcaa : 1 - star a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  rw [diskKernelPower_eq_ofReal_mul_cpow γ ha ha, hcaa,
    ← Complex.ofReal_cpow h1a.le, ← Complex.ofReal_mul,
    ← Real.rpow_add h1a]
  congr 2
  ring

/-- The weighted Möbius test product
`diskKernelMoebiusPow γ k a z = diskKernelPower γ a z * diskMoebius a z ^ k`. -/
@[expose] def diskKernelMoebiusPow (γ : ℝ) (k : ℕ) (a z : ℂ) : ℂ :=
  diskKernelPower γ a z * diskMoebius a z ^ k

/-- Definitional formula for `Complex.diskKernelMoebiusPow`. -/
theorem diskKernelMoebiusPow_def (γ : ℝ) (k : ℕ) (a z : ℂ) :
    diskKernelMoebiusPow γ k a z = diskKernelPower γ a z * diskMoebius a z ^ k := rfl

/-- Holomorphicity of `z ↦ diskKernelMoebiusPow γ k a z` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_diskKernelMoebiusPow (γ : ℝ) (k : ℕ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (diskKernelMoebiusPow γ k a) (ball (0 : ℂ) 1) :=
  (differentiableOn_diskKernelPower γ ha).mul ((differentiableOn_diskMoebius ha).pow k)

/-- Joint continuity of `(a, z) ↦ diskKernelMoebiusPow γ k a z` on
`Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn_diskKernelMoebiusPow_prod (γ : ℝ) (k : ℕ) :
    ContinuousOn (fun p : ℂ × ℂ ↦ diskKernelMoebiusPow γ k p.1 p.2)
      (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := by
  have hden_slit : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
      1 - star p.1 * p.2 ∈ slitPlane := fun p hp ↦
    one_sub_star_mul_mem_slitPlane hp.1 hp.2
  have hden_ne : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
      1 - star p.1 * p.2 ≠ 0 := fun p hp ↦
    one_sub_star_mul_ne_zero_of_mem_ball hp.1 hp.2
  have hden_cont : ContinuousOn (fun p : ℂ × ℂ ↦ 1 - star p.1 * p.2)
      (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :=
    (continuous_const.sub ((continuous_star.comp continuous_fst).mul continuous_snd)).continuousOn
  have h1 : ContinuousOn (fun p : ℂ × ℂ ↦
      (((1 - ‖p.1‖ ^ 2 : ℝ) ^ γ : ℝ) : ℂ) * (1 - star p.1 * p.2) ^ ((-2 * γ : ℝ) : ℂ) *
        ((p.1 - p.2) / (1 - star p.1 * p.2)) ^ k)
      (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := by
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact (continuous_const.sub
        ((continuous_norm.comp continuous_fst).pow 2)).continuousOn.rpow_const
        fun p hp ↦ Or.inl (one_sub_norm_sq_pos' hp.1).ne'
    · exact ContinuousOn.cpow_const hden_cont hden_slit
    · exact ((continuous_fst.sub continuous_snd).continuousOn.div hden_cont hden_ne).pow k
  refine h1.congr fun p hp ↦ ?_
  rw [diskKernelMoebiusPow_def, diskKernelPower_eq_ofReal_mul_cpow γ hp.1 hp.2, diskMoebius_def]

private lemma iteratedDeriv_sub_pow (a : ℂ) (k i : ℕ) :
    iteratedDeriv i (fun z : ℂ ↦ (z - a) ^ k) a =
      if i = k then (k.factorial : ℂ) else 0 := by
  induction i generalizing k with
  | zero =>
    cases k <;> simp
  | succ i ih =>
    rw [iteratedDeriv_succ']
    cases k with
    | zero =>
      simp
    | succ m =>
      have hderiv : deriv (fun z : ℂ ↦ (z - a) ^ (m + 1)) =
          fun z : ℂ ↦ ((m + 1 : ℕ) : ℂ) * (z - a) ^ m := by
        ext z
        simp
      rw [hderiv, iteratedDeriv_const_mul_field, ih m]
      simp only [Nat.add_right_cancel_iff]
      split_ifs with him
      · subst him
        simp [Nat.factorial_succ]
      · simp

private lemma differentiableOn_diskKernelPower_mul_inv_pow (γ : ℝ) (k : ℕ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ diskKernelPower γ a z * (-(1 - star a * z)⁻¹) ^ k)
      (ball (0 : ℂ) 1) := by
  refine (differentiableOn_diskKernelPower γ ha).mul (DifferentiableOn.pow (fun z hz ↦ ?_) k)
  exact (((differentiableWithinAt_const 1).sub
    ((differentiableWithinAt_const (star a)).mul differentiableWithinAt_id)).inv
    (one_sub_star_mul_ne_zero_of_mem_ball ha hz)).neg

/-- For `j < k`, the `j`-th complex derivative of `diskKernelMoebiusPow γ k a` at `a` vanishes. -/
theorem iteratedDeriv_diskKernelMoebiusPow_self_of_lt (γ : ℝ) {k j : ℕ} (hjk : j < k)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    iteratedDeriv j (diskKernelMoebiusPow γ k a) a = 0 := by
  let g : ℂ → ℂ := fun z ↦ diskKernelPower γ a z * (-(1 - star a * z)⁻¹) ^ k
  have hg_cd : ContDiffAt ℂ j g a :=
    ((differentiableOn_diskKernelPower_mul_inv_pow γ k ha).analyticOnNhd
      isOpen_ball a ha).contDiffAt.of_le le_top
  have hp_cd : ContDiffAt ℂ j (fun z : ℂ ↦ (z - a) ^ k) a :=
    (differentiable_id.sub_const a).pow k |>.contDiff.contDiffAt.of_le le_top
  have heq : diskKernelMoebiusPow γ k a = fun z : ℂ ↦ (z - a) ^ k * g z := by
    ext z
    rw [diskKernelMoebiusPow_def, diskMoebius_eq_sub_mul, mul_pow]
    dsimp only [g]
    ring
  rw [heq]
  change iteratedDeriv j ((fun z : ℂ ↦ (z - a) ^ k) * g) a = 0
  rw [iteratedDeriv_mul hp_cd hg_cd]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hij : i < k := (Finset.mem_range.mp hi).trans_le (Nat.le_of_lt_succ (Nat.succ_lt_succ hjk))
  simp [iteratedDeriv_sub_pow a k i, hij.ne]

/-- Exact `k`-th complex derivative of `diskKernelMoebiusPow γ k a` at `a`:
`iteratedDeriv k (diskKernelMoebiusPow γ k a) a =
  (-1) ^ k * (k.factorial : ℂ) * (((1 - ‖a‖ ^ 2) ^ (-((k : ℝ) + γ)) : ℝ) : ℂ)`. -/
theorem iteratedDeriv_diskKernelMoebiusPow_self (γ : ℝ) (k : ℕ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (diskKernelMoebiusPow γ k a) a =
      (-1) ^ k * (k.factorial : ℂ) * (((1 - ‖a‖ ^ 2 : ℝ) ^ (-((k : ℝ) + γ)) : ℝ) : ℂ) := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
  let g : ℂ → ℂ := fun z ↦ diskKernelPower γ a z * (-(1 - star a * z)⁻¹) ^ k
  have hg_cd : ContDiffAt ℂ k g a :=
    ((differentiableOn_diskKernelPower_mul_inv_pow γ k ha).analyticOnNhd
      isOpen_ball a ha).contDiffAt.of_le le_top
  have hp_cd : ContDiffAt ℂ k (fun z : ℂ ↦ (z - a) ^ k) a :=
    (differentiable_id.sub_const a).pow k |>.contDiff.contDiffAt.of_le le_top
  have heq : diskKernelMoebiusPow γ k a = fun z : ℂ ↦ (z - a) ^ k * g z := by
    ext z
    rw [diskKernelMoebiusPow_def, diskMoebius_eq_sub_mul, mul_pow]
    dsimp only [g]
    ring
  rw [heq]
  change iteratedDeriv k ((fun z : ℂ ↦ (z - a) ^ k) * g) a = _
  rw [iteratedDeriv_mul hp_cd hg_cd,
    Finset.sum_eq_single k
      (fun i _ hik ↦ by simp [iteratedDeriv_sub_pow a k i, hik])
      (fun hk ↦ False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))))]
  simp only [iteratedDeriv_sub_pow a k k, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_self, iteratedDeriv_zero]
  have hga : g a = (-1) ^ k * (((1 - ‖a‖ ^ 2 : ℝ) ^ (-((k : ℝ) + γ)) : ℝ) : ℂ) := by
    dsimp only [g]
    have hcaa : 1 - star a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
    have hinv_k : (-(((1 - ‖a‖ ^ 2 : ℝ) : ℂ)⁻¹)) ^ k =
        (-1 : ℂ) ^ k * (((1 - ‖a‖ ^ 2 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) := by
      rw [neg_eq_neg_one_mul, mul_pow, inv_pow, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
        ← Real.rpow_natCast (1 - ‖a‖ ^ 2) k, ← Real.rpow_neg h1a.le]
    rw [diskKernelPower_self γ ha, hcaa, hinv_k,
      mul_comm (((1 - ‖a‖ ^ 2 : ℝ) ^ (-γ) : ℝ) : ℂ), mul_assoc,
      ← Complex.ofReal_mul, ← Real.rpow_add h1a,
      show -(k : ℝ) + -γ = -((k : ℝ) + γ) by ring]
  rw [hga]
  ring

/-- Modulus of the `k`-th derivative of `diskKernelMoebiusPow γ k a` at `a`:
`‖iteratedDeriv k (diskKernelMoebiusPow γ k a) a‖ =
  (k.factorial : ℝ) * (1 - ‖a‖ ^ 2) ^ (-((k : ℝ) + γ))`. -/
theorem norm_iteratedDeriv_diskKernelMoebiusPow_self (γ : ℝ) (k : ℕ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv k (diskKernelMoebiusPow γ k a) a‖ =
      (k.factorial : ℝ) * (1 - ‖a‖ ^ 2) ^ (-((k : ℝ) + γ)) := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
  rw [iteratedDeriv_diskKernelMoebiusPow_self γ k ha, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, Complex.norm_natCast,
    Complex.norm_of_nonneg (Real.rpow_nonneg h1a.le _)]

end KernelMoebiusPow

/-! ### Section 3: Unit-Ball Test Elements in $H^\infty(\mathbb{D})$ and
$A^{-\alpha}(\mathbb{D})$ -/

section WeightedBanachTestFunctions

/-- In `DiskHInftySpace`, the Möbius test power `z ↦ diskKernelMoebiusPow 0 k a z = σ_a(z) ^ k`. -/
def DiskHInftySpace.kernelMoebiusPow (k : ℕ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DiskHInftySpace :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn (fun _ ↦ 1) (diskKernelMoebiusPow 0 k a)
    (differentiableOn_diskKernelMoebiusPow 0 k ha) (C := 1) fun z hz ↦ by
      rw [one_mul, diskKernelMoebiusPow_def, diskKernelPower_zero, one_mul, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (mapsTo_ball_diskMoebius ha hz)).le

@[simp, grind =]
theorem DiskHInftySpace.kernelMoebiusPow_apply_of_mem (k : ℕ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DiskHInftySpace.kernelMoebiusPow k ha z = diskKernelMoebiusPow 0 k a z :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

/-- Unit-ball bound `‖DiskHInftySpace.kernelMoebiusPow k ha‖ ≤ 1`. -/
theorem DiskHInftySpace.norm_kernelMoebiusPow_le (k : ℕ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    ‖DiskHInftySpace.kernelMoebiusPow k ha‖ ≤ 1 :=
  DiskWeightedBanachSpace.norm_le_of_forall_mem_ball _ fun z hz ↦ by
    rw [one_mul, DiskHInftySpace.kernelMoebiusPow_apply_of_mem k ha hz,
      diskKernelMoebiusPow_def, diskKernelPower_zero, one_mul, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (mapsTo_ball_diskMoebius ha hz)).le

/-- In `DiskHInftySpace`, the complementary test function
`z ↦ 1 - star a * diskMoebius a z = (1 - ‖a‖ ^ 2) / (1 - star a * z)` for `k = 0`. -/
def DiskHInftySpace.kernelComplement {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DiskHInftySpace :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn (fun _ ↦ 1)
    (fun z ↦ 1 - star a * diskMoebius a z)
    ((differentiableOn_const 1).sub ((differentiableOn_const (star a)).mul
      (differentiableOn_diskMoebius ha)))
    (C := 2) fun z hz ↦ by
      rw [one_mul]
      have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
      have hmoeb : ‖diskMoebius a z‖ < 1 := mem_ball_zero_iff.mp (mapsTo_ball_diskMoebius ha hz)
      calc ‖1 - star a * diskMoebius a z‖
          ≤ ‖(1 : ℂ)‖ + ‖star a * diskMoebius a z‖ := norm_sub_le _ _
        _ = 1 + ‖a‖ * ‖diskMoebius a z‖ := by rw [norm_one, norm_mul, norm_star]
        _ ≤ 1 + 1 * 1 := by gcongr
        _ = 2 := by norm_num

@[simp, grind =]
theorem DiskHInftySpace.kernelComplement_apply_of_mem {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DiskHInftySpace.kernelComplement ha z = 1 - star a * diskMoebius a z :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

/-- Algebraic series identity `1 - star a * diskMoebius a z = (1 - ‖a‖ ^ 2) / (1 - star a * z)`. -/
theorem one_sub_star_mul_diskMoebius {a z : ℂ} (hden : 1 - star a * z ≠ 0) :
    1 - star a * diskMoebius a z = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z) := by
  have ha2 : star a * a = (‖a‖ : ℂ) ^ 2 := by
    rw [Complex.star_def]
    exact Complex.conj_mul' a
  rw [diskMoebius_def, mul_div_assoc', sub_div' hden, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, ← ha2]
  congr 1
  ring

/-- Norm bound `‖DiskHInftySpace.kernelComplement ha‖ ≤ 2`. -/
theorem DiskHInftySpace.norm_kernelComplement_le {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖DiskHInftySpace.kernelComplement ha‖ ≤ 2 :=
  DiskWeightedBanachSpace.norm_le_of_forall_mem_ball _ fun z hz ↦ by
    rw [one_mul, DiskHInftySpace.kernelComplement_apply_of_mem ha hz]
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hmoeb : ‖diskMoebius a z‖ < 1 := mem_ball_zero_iff.mp (mapsTo_ball_diskMoebius ha hz)
    calc ‖1 - star a * diskMoebius a z‖
        ≤ ‖(1 : ℂ)‖ + ‖star a * diskMoebius a z‖ := norm_sub_le _ _
      _ = 1 + ‖a‖ * ‖diskMoebius a z‖ := by rw [norm_one, norm_mul, norm_star]
      _ ≤ 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num

/-- At `z = a`, `DiskHInftySpace.kernelComplement ha a = 1`. -/
theorem DiskHInftySpace.kernelComplement_self {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DiskHInftySpace.kernelComplement ha a = 1 := by
  rw [DiskHInftySpace.kernelComplement_apply_of_mem ha ha, diskMoebius_self, mul_zero, sub_zero]

/-- Pointwise growth-weight bound `(1 - ‖z‖ ^ 2) ^ α * ‖diskKernelMoebiusPow α k a z‖ ≤ 1`
for `0 ≤ α` and `a, z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_diskKernelMoebiusPow_le {α : ℝ} (hα : 0 ≤ α) (k : ℕ) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ α * ‖diskKernelMoebiusPow α k a z‖ ≤ 1 := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
  have h1z : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos' hz
  have hden : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball ha hz
  have h1m : 0 < 1 - ‖diskMoebius a z‖ ^ 2 :=
    one_sub_norm_sq_pos' (mapsTo_ball_diskMoebius ha hz)
  have h1m_le : 1 - ‖diskMoebius a z‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖diskMoebius a z‖]
  have hmoeb_le : ‖diskMoebius a z‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (mapsTo_ball_diskMoebius ha hz)).le
  rw [diskKernelMoebiusPow_def, norm_mul, norm_pow, norm_diskKernelPower α ha hz,
    ← mul_assoc, ← Real.mul_rpow h1z.le (by positivity),
    show (1 - ‖z‖ ^ 2) * ((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) =
      1 - ‖diskMoebius a z‖ ^ 2 by rw [one_sub_norm_diskMoebius_sq hden]; ring]
  calc (1 - ‖diskMoebius a z‖ ^ 2) ^ α * ‖diskMoebius a z‖ ^ k
      ≤ (1 - ‖diskMoebius a z‖ ^ 2) ^ α * 1 :=
        mul_le_mul_of_nonneg_left hmoeb_le (Real.rpow_nonneg h1m.le _)
    _ = (1 - ‖diskMoebius a z‖ ^ 2) ^ α := mul_one _
    _ ≤ 1 := Real.rpow_le_one h1m.le h1m_le hα

/-- In `DiskGrowthSpace α` (`0 ≤ α`), the Möbius test power
`z ↦ diskKernelMoebiusPow α k a z = f_a(z) σ_a(z) ^ k`. -/
def DiskGrowthSpace.kernelMoebiusPow {α : ℝ} (hα : 0 ≤ α) (k : ℕ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) : DiskGrowthSpace α :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α)
    (diskKernelMoebiusPow α k a) (differentiableOn_diskKernelMoebiusPow α k ha) (C := 1)
    fun _ hz ↦ norm_diskKernelMoebiusPow_le hα k ha hz

@[simp, grind =]
theorem DiskGrowthSpace.kernelMoebiusPow_apply_of_mem {α : ℝ} (hα : 0 ≤ α) (k : ℕ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DiskGrowthSpace.kernelMoebiusPow hα k ha z = diskKernelMoebiusPow α k a z :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

/-- Unit-ball bound `‖DiskGrowthSpace.kernelMoebiusPow hα k ha‖ ≤ 1`. -/
theorem DiskGrowthSpace.norm_kernelMoebiusPow_le {α : ℝ} (hα : 0 ≤ α) (k : ℕ)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖DiskGrowthSpace.kernelMoebiusPow hα k ha‖ ≤ 1 :=
  DiskWeightedBanachSpace.norm_le_of_forall_mem_ball _ fun z hz ↦ by
    rw [DiskGrowthSpace.kernelMoebiusPow_apply_of_mem hα k ha hz]
    exact norm_diskKernelMoebiusPow_le hα k ha hz

end WeightedBanachTestFunctions

/-! ### Section 4: Rising-Factorial Series and Negative-Binomial Estimates -/

section LocallyUniformAndSeries

/-- The rising-factorial (negative-binomial) coefficient
`risingCoeff s m = (∏ i ∈ Finset.range m, (s + i)) / m.factorial`. -/
@[expose] def risingCoeff (s : ℝ) (m : ℕ) : ℝ :=
  (∏ i ∈ Finset.range m, (s + (i : ℝ))) / (m.factorial : ℝ)

/-- Definitional formula for `Complex.risingCoeff`. -/
theorem risingCoeff_def (s : ℝ) (m : ℕ) :
    risingCoeff s m = (∏ i ∈ Finset.range m, (s + (i : ℝ))) / (m.factorial : ℝ) := rfl

@[simp]
theorem risingCoeff_zero (s : ℝ) : risingCoeff s 0 = 1 := by
  simp [risingCoeff]

/-- Nonnegativity of `risingCoeff s m` for `0 ≤ s`. -/
theorem risingCoeff_nonneg {s : ℝ} (hs : 0 ≤ s) (m : ℕ) : 0 ≤ risingCoeff s m := by
  rw [risingCoeff_def]
  exact div_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity) (Nat.cast_nonneg _)

/-- Recurrence `risingCoeff s (m + 1) = risingCoeff s m * (s + m) / (m + 1)`. -/
theorem risingCoeff_succ (s : ℝ) (m : ℕ) :
    risingCoeff s (m + 1) = risingCoeff s m * (s + (m : ℝ)) / ((m : ℝ) + 1) := by
  rw [risingCoeff_def, risingCoeff_def, Finset.prod_range_succ, Nat.factorial_succ]
  have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [Nat.cast_mul, hm1]
  field_simp [Nat.factorial_ne_zero m]

private lemma iteratedDeriv_one_sub_mul_cpow (c : ℂ) (s : ℝ) (m : ℕ) :
    ∀ z : ℂ, 1 - c * z ∈ slitPlane →
      iteratedDeriv m (fun w : ℂ ↦ (1 - c * w) ^ ((-s : ℝ) : ℂ)) z =
        (∏ i ∈ Finset.range m, ((s + (i : ℝ) : ℝ) : ℂ)) * c ^ m *
          (1 - c * z) ^ ((-(s + (m : ℝ)) : ℝ) : ℂ) := by
  induction m with
  | zero =>
    intro z _
    simp
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | 1 - c * w ∈ slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hev : (fun w : ℂ ↦ iteratedDeriv m (fun u : ℂ ↦ (1 - c * u) ^ ((-s : ℝ) : ℂ)) w) =ᶠ[𝓝 z]
        (fun w : ℂ ↦ (∏ i ∈ Finset.range m, ((s + (i : ℝ) : ℝ) : ℂ)) * c ^ m *
          (1 - c * w) ^ ((-(s + (m : ℝ)) : ℝ) : ℂ)) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hinner : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id z).const_mul c).const_sub 1
    have hcpow : HasDerivAt (fun w : ℂ ↦ (1 - c * w) ^ ((-(s + (m : ℝ)) : ℝ) : ℂ))
        (((-(s + (m : ℝ)) : ℝ) : ℂ) * (1 - c * z) ^ (((-(s + (m : ℝ)) : ℝ) : ℂ) - 1) * (-c))
        z :=
      hinner.cpow_const hz
    rw [(hcpow.const_mul _).deriv, Finset.prod_range_succ]
    have hexp : (((-(s + (m : ℝ)) : ℝ) : ℂ) - 1) = ((-(s + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp]
    push_cast
    ring

/-- Negative-binomial Taylor expansion
`HasSum (fun m : ℕ ↦ (risingCoeff s m : ℂ) * c ^ m * z ^ m) ((1 - c * z) ^ (-s : ℂ))`
for `‖c‖ < 1`, `‖z‖ ≤ 1`, and `s : ℝ`. -/
theorem hasSum_one_sub_mul_cpow {c z : ℂ} (hc : ‖c‖ < 1) (hz : ‖z‖ ≤ 1) (s : ℝ) :
    HasSum (fun m : ℕ ↦ (risingCoeff s m : ℂ) * c ^ m * z ^ m)
      ((1 - c * z) ^ ((-s : ℝ) : ℂ)) := by
  by_cases hc0 : c = 0
  · subst hc0
    have h1 : HasSum (fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
    have hcongr : (fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0) =
        (fun m : ℕ ↦ (risingCoeff s m : ℂ) * (0 : ℂ) ^ m * z ^ m) := by
      ext m
      cases m <;> simp
    simpa [← hcongr] using h1
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    set R : ℝ := ‖c‖⁻¹
    have hR1 : 1 < R := (one_lt_inv₀ hc_pos).mpr hc
    have hmem_ball : z ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      exact hz.trans_lt hR1
    have hslit : ∀ w ∈ ball (0 : ℂ) R, 1 - c * w ∈ slitPlane := fun w hw ↦ by
      refine Or.inl ?_
      have hcw : ‖c * w‖ < 1 := by
        rw [norm_mul]
        calc ‖c‖ * ‖w‖ < ‖c‖ * R := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hc_pos
          _ = 1 := mul_inv_cancel₀ hc_pos.ne'
      have hre := Complex.re_le_norm (c * w)
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ (1 - c * w) ^ ((-s : ℝ) : ℂ))
        (ball (0 : ℂ) R) := fun w hw ↦
      (((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const c).mul differentiableAt_id)).cpow_const
        (hslit w hw)).differentiableWithinAt
    have htaylor := Complex.hasSum_taylorSeries_on_ball hdiff hmem_ball
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (zero_lt_one.trans hR1)
    refine htaylor.congr_fun fun m ↦ ?_
    rw [sub_zero, smul_eq_mul, smul_eq_mul,
      iteratedDeriv_one_sub_mul_cpow c s m 0 (hslit 0 h0_mem)]
    simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one, risingCoeff_def]
    push_cast
    ring

/-- Real negative-binomial series
`HasSum (fun m : ℕ ↦ risingCoeff s m * r ^ m) ((1 - r) ^ (-s))`
for `0 ≤ r < 1` and `s : ℝ`. -/
theorem hasSum_one_sub_mul_rpow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (s : ℝ) :
    HasSum (fun m : ℕ ↦ risingCoeff s m * r ^ m) ((1 - r) ^ (-s)) := by
  have hc : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hr0]; exact hr1
  have h := hasSum_one_sub_mul_cpow hc (z := 1) (by simp) s
  have hre := Complex.reCLM.hasSum h
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrhs : Complex.reCLM ((1 - (r : ℂ) * 1) ^ ((-s : ℝ) : ℂ)) = (1 - r) ^ (-s) := by
    rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow h1r.le]
    rfl
  rw [hrhs] at hre
  refine hre.congr_fun fun m ↦ ?_
  rw [one_pow, mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rfl

private lemma harmonic_sum_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log m := by
  induction m with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hm)
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ k =>
      set m : ℕ := k + 1
      have hm1 : 1 ≤ m := Nat.succ_pos k
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlog : ((m : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) - Real.log m := by
        have hx : (0 : ℝ) < ((m : ℝ) + 1) / m := div_pos hm1_pos hm_pos
        have h1 := Real.one_sub_inv_le_log_of_pos hx
        rw [inv_div, Real.log_div hm1_pos.ne' hm_pos.ne'] at h1
        have hsub : 1 - (m : ℝ) / ((m : ℝ) + 1) = ((m : ℝ) + 1)⁻¹ := by
          field_simp [hm1_pos.ne']
          ring
        linarith
      rw [Finset.sum_range_succ]
      push_cast
      linarith [ih hm1]

/-- Exponential-power bound on rising-factorial ratios: for `0 < γ`, `k : ℕ`, and `1 ≤ m`,
`risingCoeff (2 * γ + k) m ≤ 2 * Real.exp γ * (m : ℝ) ^ γ * risingCoeff (γ + k) m`. -/
theorem risingCoeff_ratio_le {γ : ℝ} (hγ : 0 < γ) (k m : ℕ) (hm : 1 ≤ m) :
    risingCoeff (2 * γ + k) m ≤ 2 * Real.exp γ * (m : ℝ) ^ γ * risingCoeff (γ + k) m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  set m : ℕ := j + 1
  have hden_pos : ∀ i ∈ Finset.range m, (0 : ℝ) < γ + (k : ℝ) + (i : ℝ) := fun i _ ↦ by
    positivity
  have hprod_pos : 0 < ∏ i ∈ Finset.range m, (γ + (k : ℝ) + (i : ℝ)) :=
    Finset.prod_pos hden_pos
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have h0_le : (2 * γ + (k : ℝ) + ((0 : ℕ) : ℝ)) / (γ + (k : ℝ) + ((0 : ℕ) : ℝ)) ≤ 2 := by
    have hd0 : 0 < γ + (k : ℝ) := by positivity
    rw [Nat.cast_zero, add_zero, add_zero, div_le_iff₀ hd0]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hterm : ∀ i ∈ Finset.range j,
      (2 * γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ)) / (γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤
        Real.exp (γ * ((i : ℝ) + 1)⁻¹) := fun i _ ↦ by
    have hd : 0 < γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ) := by positivity
    have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hdiv_eq :
        (2 * γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ)) / (γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ)) =
          γ / (γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ)) + 1 := by
      field_simp [hd.ne']
      ring
    have hexp1 : γ / (γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ)) + 1 ≤
        Real.exp (γ / (γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ))) :=
      Real.add_one_le_exp _
    have harg_le : γ / (γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤ γ * ((i : ℝ) + 1)⁻¹ := by
      rw [div_eq_mul_inv]
      have hle_den : (i : ℝ) + 1 ≤ γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hi1 hle_den) hγ.le
    exact (hdiv_eq ▸ hexp1).trans (Real.exp_le_exp.mpr harg_le)
  have hsum_le : ∑ i ∈ Finset.range j, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log (m : ℝ) := by
    cases j with
    | zero =>
      simp [m]
    | succ j' =>
      have hj1 : 1 ≤ j' + 1 := Nat.succ_pos j'
      have h1 := harmonic_sum_le_one_add_log (j' + 1) hj1
      have hlog_le : Real.log ((j' + 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hj1) (by exact_mod_cast Nat.le_succ (j' + 1))
      linarith
  have htail_le :
      (∏ i ∈ Finset.range j,
        (2 * γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ)) / (γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ))) ≤
        Real.exp γ * (m : ℝ) ^ γ := by
    calc (∏ i ∈ Finset.range j,
          (2 * γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ)) / (γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ)))
        ≤ ∏ i ∈ Finset.range j, Real.exp (γ * ((i : ℝ) + 1)⁻¹) := by
          gcongr with i hi
          exact hterm i hi
      _ = Real.exp (∑ i ∈ Finset.range j, γ * ((i : ℝ) + 1)⁻¹) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (γ * ∑ i ∈ Finset.range j, ((i : ℝ) + 1)⁻¹) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (γ * (1 + Real.log (m : ℝ))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le hγ.le)
      _ = Real.exp γ * (m : ℝ) ^ γ := by
          rw [mul_add, mul_one, Real.exp_add, Real.rpow_def_of_pos hm_pos, mul_comm (Real.log m)]
  have hprod_le :
      (∏ i ∈ Finset.range m, (2 * γ + (k : ℝ) + (i : ℝ))) /
        (∏ i ∈ Finset.range m, (γ + (k : ℝ) + (i : ℝ))) ≤
      2 * Real.exp γ * (m : ℝ) ^ γ := by
    rw [← Finset.prod_div_distrib, Finset.prod_range_succ']
    calc (∏ i ∈ Finset.range j,
          (2 * γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ)) / (γ + (k : ℝ) + ((i + 1 : ℕ) : ℝ))) *
          ((2 * γ + (k : ℝ) + ((0 : ℕ) : ℝ)) / (γ + (k : ℝ) + ((0 : ℕ) : ℝ)))
        ≤ (Real.exp γ * (m : ℝ) ^ γ) * 2 :=
          mul_le_mul htail_le h0_le (by positivity) (by positivity)
      _ = 2 * Real.exp γ * (m : ℝ) ^ γ := by ring
  rw [risingCoeff_def, risingCoeff_def]
  have hle_num := (div_le_iff₀ hprod_pos).mp hprod_le
  calc (∏ i ∈ Finset.range m, (2 * γ + (k : ℝ) + (i : ℝ))) / (m.factorial : ℝ)
      ≤ ((2 * Real.exp γ * (m : ℝ) ^ γ) *
          (∏ i ∈ Finset.range m, (γ + (k : ℝ) + (i : ℝ)))) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right hle_num hfac_pos.le
    _ = 2 * Real.exp γ * (m : ℝ) ^ γ *
          ((∏ i ∈ Finset.range m, (γ + (k : ℝ) + (i : ℝ))) / (m.factorial : ℝ)) := by
        ring

end LocallyUniformAndSeries

end Complex
