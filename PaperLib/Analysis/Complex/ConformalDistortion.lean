/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Conformal Distortion on the Unit Disk and Upper Half-Plane

This module develops conformal distortion bounds for univalent holomorphic maps on the open unit
disk `Metric.ball (0 : ℂ) 1` and on the open upper half-plane `{z : ℂ | 0 < z.im}`:
hyperbolic coordinates and boundary distance bounds (Schwarz and Koebe 1/4), logarithmic
quotient distortion on the unit disk, hyperbolic growth lower bounds on the upper half-plane,
and continuous argument branch distortion for conformal difference quotients.

## Main declarations

* `Complex.uhpAffine`, `Complex.uhpAffineInv`, `Complex.cayleyDiskToUHP`,
  `Complex.cayleyUHPToDisk`, `Complex.uhpHyperbolicDist`, `Complex.diskPullback`,
  `Complex.conformalBoundaryDist`: hyperbolic coordinates, pullbacks, and boundary distance.
* `Complex.uhpHyperbolicDist_eq_upperHalfPlane_dist`, `Complex.uhpHyperbolicDist_eq_log_cayley`:
  curvature `-1` hyperbolic distance identities.
* `Complex.conformalBoundaryDist_le_norm_deriv_disk`,
  `Complex.one_fourth_norm_deriv_le_conformalBoundaryDist_disk`,
  `Complex.conformalBoundaryDist_uhp_le`: Koebe 1/4 and Schwarz bounds on boundary distance.
* `Complex.existsUnique_log_quotient_of_univalent_disk`,
  `Complex.norm_log_quotient_le_four_mul_diskHyperbolicDist`: logarithmic quotient distortion on
  the unit disk.
* `Complex.one_fourth_tanh_mul_conformalBoundaryDist_le_norm_sub`: hyperbolic growth bound on the
  upper half-plane.
* `Complex.conformalDiffQuot`, `Complex.IsContinuousArgBranch`,
  `Complex.IsContinuousArgBranch.exists_eq_add_int_mul_two_pi`,
  `Complex.abs_argBranch_sub_diag_le`: difference quotients, continuous argument branches, and
  argument distortion on the upper half-plane.
-/

public section
noncomputable section

open Filter Metric Set Topology
open scoped Real UpperHalfPlane

namespace Complex

/-! ### Hyperbolic coordinates on the upper half-plane and unit disk -/

/-- Affine normalization `T_a(w) = (w - Re a) / Im a` mapping `a ∈ ℍ` to `I`. -/
def uhpAffine (a w : ℂ) : ℂ := (w - (a.re : ℂ)) / (a.im : ℂ)

/-- Inverse affine normalization `T_a⁻¹(w) = Re a + Im a * w` mapping `I` to `a`. -/
def uhpAffineInv (a w : ℂ) : ℂ := (a.re : ℂ) + (a.im : ℂ) * w

/-- Cayley map `κ(ξ) = I * ((1 + ξ) / (1 - ξ))` from the open unit disk onto the upper
half-plane. -/
def cayleyDiskToUHP (ξ : ℂ) : ℂ := I * ((1 + ξ) / (1 - ξ))

/-- Inverse Cayley map `κ⁻¹(w) = (w - I) / (w + I)` from the upper half-plane onto the open
unit disk. -/
def cayleyUHPToDisk (w : ℂ) : ℂ := (w - I) / (w + I)

/-- Curvature `-1` hyperbolic distance on the upper half-plane:
`d_ℍ(z, w) = arcosh (1 + ‖z - w‖ ^ 2 / (2 * Im z * Im w))`. -/
def uhpHyperbolicDist (z w : ℂ) : ℝ :=
  Real.arcosh (1 + ‖z - w‖ ^ 2 / (2 * z.im * w.im))

/-- Pullback of a map `F : ℂ → ℂ` to the open unit disk centered at `a ∈ ℍ`:
`Θ_a(ξ) = F (T_a⁻¹ (κ(ξ)))`. -/
def diskPullback (F : ℂ → ℂ) (a ξ : ℂ) : ℂ := F (uhpAffineInv a (cayleyDiskToUHP ξ))

/-- Euclidean boundary distance `d_F(z) = infDist (F z) (F '' S)ᶜ`. -/
def conformalBoundaryDist (F : ℂ → ℂ) (S : Set ℂ) (z : ℂ) : ℝ :=
  Metric.infDist (F z) (F '' S)ᶜ

/-- Definitional formula for `Complex.uhpAffine`. -/
theorem uhpAffine_def (a w : ℂ) : uhpAffine a w = (w - (a.re : ℂ)) / (a.im : ℂ) := by rfl

/-- Definitional formula for `Complex.uhpAffineInv`. -/
theorem uhpAffineInv_def (a w : ℂ) : uhpAffineInv a w = (a.re : ℂ) + (a.im : ℂ) * w := by rfl

/-- Definitional formula for `Complex.cayleyDiskToUHP`. -/
theorem cayleyDiskToUHP_def (ξ : ℂ) : cayleyDiskToUHP ξ = I * ((1 + ξ) / (1 - ξ)) := by rfl

/-- Definitional formula for `Complex.cayleyUHPToDisk`. -/
theorem cayleyUHPToDisk_def (w : ℂ) : cayleyUHPToDisk w = (w - I) / (w + I) := by rfl

/-- Definitional formula for `Complex.uhpHyperbolicDist`. -/
theorem uhpHyperbolicDist_def (z w : ℂ) :
    uhpHyperbolicDist z w = Real.arcosh (1 + ‖z - w‖ ^ 2 / (2 * z.im * w.im)) := by rfl

/-- Definitional formula for `Complex.diskPullback`. -/
theorem diskPullback_def (F : ℂ → ℂ) (a ξ : ℂ) :
    diskPullback F a ξ = F (uhpAffineInv a (cayleyDiskToUHP ξ)) := by rfl

/-- Definitional formula for `Complex.conformalBoundaryDist`. -/
theorem conformalBoundaryDist_def (F : ℂ → ℂ) (S : Set ℂ) (z : ℂ) :
    conformalBoundaryDist F S z = Metric.infDist (F z) (F '' S)ᶜ := by rfl

/-- `uhpAffine a` sends `a` to `I` whenever `a.im ≠ 0`. -/
@[simp]
theorem uhpAffine_self {a : ℂ} (ha : a.im ≠ 0) : uhpAffine a a = I := by
  rw [uhpAffine_def, div_eq_iff (ofReal_ne_zero.mpr ha)]
  apply Complex.ext <;> simp

/-- `uhpAffineInv a` sends `I` to `a`. -/
@[simp]
theorem uhpAffineInv_I (a : ℂ) : uhpAffineInv a I = a := by
  apply Complex.ext <;> simp [uhpAffineInv_def]

/-- `uhpAffineInv a` is a left inverse of `uhpAffine a` when `a.im ≠ 0`. -/
theorem uhpAffineInv_uhpAffine {a : ℂ} (ha : a.im ≠ 0) (w : ℂ) :
    uhpAffineInv a (uhpAffine a w) = w := by
  rw [uhpAffineInv_def, uhpAffine_def, mul_div_cancel₀ _ (ofReal_ne_zero.mpr ha), add_sub_cancel]

/-- `uhpAffine a` is a left inverse of `uhpAffineInv a` when `a.im ≠ 0`. -/
theorem uhpAffine_uhpAffineInv {a : ℂ} (ha : a.im ≠ 0) (w : ℂ) :
    uhpAffine a (uhpAffineInv a w) = w := by
  rw [uhpAffine_def, uhpAffineInv_def, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr ha)]

/-- Imaginary part under `uhpAffine`. -/
@[simp]
theorem im_uhpAffine (a w : ℂ) : (uhpAffine a w).im = w.im / a.im := by
  rw [uhpAffine_def, div_ofReal_im, sub_im, ofReal_im, sub_zero]

/-- Imaginary part under `uhpAffineInv`. -/
@[simp]
theorem im_uhpAffineInv (a w : ℂ) : (uhpAffineInv a w).im = a.im * w.im := by
  simp [uhpAffineInv_def]

/-- For `0 < a.im`, `uhpAffine a` maps `{z | 0 < z.im}` bijectively onto itself. -/
theorem bijOn_uhpAffine {a : ℂ} (ha : 0 < a.im) :
    BijOn (uhpAffine a) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := by
  refine ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ h ↦ ?_, fun w hw ↦ ?_⟩
  · simpa [Set.mem_ofPred_eq, im_uhpAffine] using div_pos hw ha
  · have h1 := congrArg (uhpAffineInv a) h
    rwa [uhpAffineInv_uhpAffine ha.ne', uhpAffineInv_uhpAffine ha.ne'] at h1
  · refine ⟨uhpAffineInv a w, ?_, uhpAffine_uhpAffineInv ha.ne' w⟩
    simpa [Set.mem_ofPred_eq, im_uhpAffineInv] using mul_pos ha hw

/-- For `0 < a.im`, `uhpAffineInv a` maps `{z | 0 < z.im}` bijectively onto itself. -/
theorem bijOn_uhpAffineInv {a : ℂ} (ha : 0 < a.im) :
    BijOn (uhpAffineInv a) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} :=
  (bijOn_uhpAffine ha).symm ⟨fun w _ ↦ uhpAffine_uhpAffineInv ha.ne' w,
    fun w _ ↦ uhpAffineInv_uhpAffine ha.ne' w⟩

/-- Derivative of `uhpAffineInv a` at any `w : ℂ`. -/
theorem hasDerivAt_uhpAffineInv (a w : ℂ) : HasDerivAt (uhpAffineInv a) (a.im : ℂ) w := by
  rw [show uhpAffineInv a = fun z : ℂ ↦ (a.re : ℂ) + (a.im : ℂ) * z from
    funext (uhpAffineInv_def a)]
  simpa using ((hasDerivAt_id w).const_mul (a.im : ℂ)).const_add (a.re : ℂ)

/-- `uhpAffineInv a` is entire. -/
theorem differentiable_uhpAffineInv (a : ℂ) : Differentiable ℂ (uhpAffineInv a) :=
  fun w ↦ (hasDerivAt_uhpAffineInv a w).differentiableAt

/-- `uhpAffine a` is entire. -/
theorem differentiable_uhpAffine (a : ℂ) : Differentiable ℂ (uhpAffine a) := by
  rw [show uhpAffine a = fun w ↦ (w - (a.re : ℂ)) / (a.im : ℂ) from funext (uhpAffine_def a)]
  fun_prop

/-- `cayleyDiskToUHP` sends `0` to `I`. -/
@[simp]
theorem cayleyDiskToUHP_zero : cayleyDiskToUHP 0 = I := by simp [cayleyDiskToUHP_def]

/-- `cayleyUHPToDisk` sends `I` to `0`. -/
@[simp]
theorem cayleyUHPToDisk_I : cayleyUHPToDisk I = 0 := by simp [cayleyUHPToDisk_def]

/-- Derivative of `cayleyDiskToUHP` away from `1`. -/
theorem hasDerivAt_cayleyDiskToUHP {ξ : ℂ} (hξ : ξ ≠ 1) :
    HasDerivAt cayleyDiskToUHP (2 * I / (1 - ξ) ^ 2) ξ := by
  rw [show cayleyDiskToUHP = fun u : ℂ ↦ I * (1 + u) / (1 - u) from
    funext fun u ↦ by rw [cayleyDiskToUHP_def, mul_div_assoc]]
  exact TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hξ

/-- The derivative of `cayleyDiskToUHP` at `0` is `2 * I`. -/
@[simp]
theorem deriv_cayleyDiskToUHP_zero : deriv cayleyDiskToUHP 0 = 2 * I := by
  simpa using (hasDerivAt_cayleyDiskToUHP (ξ := (0 : ℂ)) zero_ne_one).deriv

/-- `cayleyDiskToUHP` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_cayleyDiskToUHP :
    DifferentiableOn ℂ cayleyDiskToUHP (Metric.ball 0 1) := fun ξ hξ ↦
  (hasDerivAt_cayleyDiskToUHP (by rintro rfl; simp at hξ)).differentiableAt.differentiableWithinAt

/-- `cayleyUHPToDisk` is holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_cayleyUHPToDisk :
    DifferentiableOn ℂ cayleyUHPToDisk {z : ℂ | 0 < z.im} := by
  rw [show cayleyUHPToDisk = fun z : ℂ ↦ (z - I) / (z + I) from funext cayleyUHPToDisk_def]
  exact TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hz : 0 < _) ↦ hz.le

/-- `cayleyDiskToUHP` is a bijection from `Metric.ball (0 : ℂ) 1` onto `{z : ℂ | 0 < z.im}`. -/
theorem bijOn_cayleyDiskToUHP :
    BijOn cayleyDiskToUHP (Metric.ball 0 1) {z : ℂ | 0 < z.im} := by
  rw [show cayleyDiskToUHP = fun u : ℂ ↦ I * (1 + u) / (1 - u) from
    funext fun u ↦ by rw [cayleyDiskToUHP_def, mul_div_assoc]]
  exact TauCeti.bijOn_I_mul_one_add_div_one_sub_ball

/-- `cayleyUHPToDisk` is a bijection from `{z : ℂ | 0 < z.im}` onto `Metric.ball (0 : ℂ) 1`. -/
theorem bijOn_cayleyUHPToDisk :
    BijOn cayleyUHPToDisk {z : ℂ | 0 < z.im} (Metric.ball 0 1) := by
  rw [show cayleyUHPToDisk = fun z : ℂ ↦ (z - I) / (z + I) from funext cayleyUHPToDisk_def]
  exact TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet

/-- `cayleyDiskToUHP` inverts `cayleyUHPToDisk` whenever `w + I ≠ 0`. -/
theorem cayleyDiskToUHP_cayleyUHPToDisk {w : ℂ} (hw : w + I ≠ 0) :
    cayleyDiskToUHP (cayleyUHPToDisk w) = w := by
  rw [cayleyDiskToUHP_def, cayleyUHPToDisk_def, ← mul_div_assoc]
  exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hw

/-- `cayleyUHPToDisk` inverts `cayleyDiskToUHP` whenever `ξ ≠ 1`. -/
theorem cayleyUHPToDisk_cayleyDiskToUHP {ξ : ℂ} (hξ : ξ ≠ 1) :
    cayleyUHPToDisk (cayleyDiskToUHP ξ) = ξ := by
  have h1 : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ.symm
  rw [cayleyUHPToDisk_def, cayleyDiskToUHP_def,
    show I * ((1 + ξ) / (1 - ξ)) + I = 2 * I / (1 - ξ) by field_simp [h1]; ring,
    show I * ((1 + ξ) / (1 - ξ)) - I = 2 * I * ξ / (1 - ξ) by field_simp [h1]; ring]
  field_simp [h1, I_ne_zero]

/-- `uhpHyperbolicDist` agrees with Mathlib's `dist` on `UpperHalfPlane`. -/
theorem uhpHyperbolicDist_eq_upperHalfPlane_dist {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    uhpHyperbolicDist z w = dist (⟨z, hz⟩ : ℍ) ⟨w, hw⟩ := by
  rw [uhpHyperbolicDist_def]
  have hcosh := UpperHalfPlane.cosh_dist (⟨z, hz⟩ : ℍ) ⟨w, hw⟩
  simp only [UpperHalfPlane.mk_im, Complex.dist_eq] at hcosh
  rw [← hcosh, Real.arcosh_cosh dist_nonneg]

/-- Symmetry of `uhpHyperbolicDist`. -/
theorem uhpHyperbolicDist_comm (z w : ℂ) :
    uhpHyperbolicDist z w = uhpHyperbolicDist w z := by
  rw [uhpHyperbolicDist_def, uhpHyperbolicDist_def, norm_sub_rev]; ring_nf

/-- Nonnegativity of `uhpHyperbolicDist` on the upper half-plane. -/
theorem uhpHyperbolicDist_nonneg {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    0 ≤ uhpHyperbolicDist z w := by
  rw [uhpHyperbolicDist_eq_upperHalfPlane_dist hz hw]; exact dist_nonneg

/-- `uhpHyperbolicDist` vanishes on the diagonal of the upper half-plane. -/
@[simp]
theorem uhpHyperbolicDist_self {z : ℂ} (hz : 0 < z.im) : uhpHyperbolicDist z z = 0 := by
  rw [uhpHyperbolicDist_eq_upperHalfPlane_dist hz hz, dist_self]

private lemma cosh_log_one_add_div_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.cosh (Real.log ((1 + r) / (1 - r))) = (1 + r ^ 2) / (1 - r ^ 2) := by
  have h1mr : 1 - r ≠ 0 := by linarith
  have h1pr : 1 + r ≠ 0 := by linarith
  have h1mr2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  rw [Real.cosh_log (div_pos (by linarith) (by linarith)), inv_div]
  field_simp [h1mr, h1pr, h1mr2]; ring

private lemma tanh_log_one_add_div_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.tanh (Real.log ((1 + r) / (1 - r))) = 2 * r / (1 + r ^ 2) := by
  have hpos : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
  have h1mr : 1 - r ≠ 0 := by linarith
  have h1pr : 1 + r ≠ 0 := by linarith
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_log hpos, Real.cosh_log hpos, inv_div]
  field_simp [h1mr, h1pr, hden]; ring

/-- The Cayley coordinate `ξ = cayleyUHPToDisk (uhpAffine a w)` lies in `Metric.ball 0 1`
and satisfies `uhpHyperbolicDist a w = Real.log ((1 + ‖ξ‖) / (1 - ‖ξ‖))` and
`Real.tanh (uhpHyperbolicDist a w) = 2 * ‖ξ‖ / (1 + ‖ξ‖ ^ 2)`. -/
theorem uhpHyperbolicDist_eq_log_cayley {a w : ℂ} (ha : 0 < a.im) (hw : 0 < w.im) :
    let ξ := cayleyUHPToDisk (uhpAffine a w)
    ‖ξ‖ < 1 ∧
      uhpHyperbolicDist a w = Real.log ((1 + ‖ξ‖) / (1 - ‖ξ‖)) ∧
      Real.tanh (uhpHyperbolicDist a w) = 2 * ‖ξ‖ / (1 + ‖ξ‖ ^ 2) := by
  intro ξ
  have hξ_lt : ‖ξ‖ < 1 :=
    mem_ball_zero_iff.mp (bijOn_cayleyUHPToDisk.mapsTo (bijOn_uhpAffine ha |>.mapsTo hw))
  have hξ_nn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hlog_nn : 0 ≤ Real.log ((1 + ‖ξ‖) / (1 - ‖ξ‖)) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have hT_add : uhpAffine a w + I ≠ 0 :=
    TauCeti.add_I_ne_zero_of_im_nonneg (bijOn_uhpAffine ha |>.mapsTo hw).le
  have hnorm_sub : ‖uhpAffine a w - I‖ = ‖w - a‖ / a.im := by
    have hEq : uhpAffine a w - I = (w - a) / (a.im : ℂ) := by
      rw [uhpAffine_def, div_sub' (ofReal_ne_zero.mpr ha.ne')]
      congr 1; apply Complex.ext <;> simp
    rw [hEq, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hnorm_add_sq : ‖uhpAffine a w + I‖ ^ 2 = ‖uhpAffine a w - I‖ ^ 2 + 4 * (w.im / a.im) := by
    rw [← im_uhpAffine]
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]; ring
  have hden_pos : 0 < ‖uhpAffine a w + I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hT_add)
  have hξ_sq : ‖ξ‖ ^ 2 = ‖uhpAffine a w - I‖ ^ 2 / ‖uhpAffine a w + I‖ ^ 2 := by
    dsimp [ξ]; rw [cayleyUHPToDisk_def, norm_div, div_pow]
  have harg_eq : 1 + ‖a - w‖ ^ 2 / (2 * a.im * w.im) = (1 + ‖ξ‖ ^ 2) / (1 - ‖ξ‖ ^ 2) := by
    rw [norm_sub_rev, hξ_sq,
      show 1 - ‖uhpAffine a w - I‖ ^ 2 / ‖uhpAffine a w + I‖ ^ 2 =
        4 * (w.im / a.im) / ‖uhpAffine a w + I‖ ^ 2 by
        rw [one_sub_div hden_pos.ne', hnorm_add_sq]; ring,
      show 1 + ‖uhpAffine a w - I‖ ^ 2 / ‖uhpAffine a w + I‖ ^ 2 =
        (2 * ‖uhpAffine a w - I‖ ^ 2 + 4 * (w.im / a.im)) / ‖uhpAffine a w + I‖ ^ 2 by
        rw [one_add_div hden_pos.ne', hnorm_add_sq]; ring,
      div_div_div_cancel_right₀ hden_pos.ne', hnorm_sub, div_pow]
    have ha_ne : a.im ≠ 0 := ha.ne'
    have hw_ne : w.im ≠ 0 := hw.ne'
    field_simp [ha_ne, hw_ne]; ring
  have hdist_eq : uhpHyperbolicDist a w = Real.log ((1 + ‖ξ‖) / (1 - ‖ξ‖)) := by
    rw [uhpHyperbolicDist_def, harg_eq, ← cosh_log_one_add_div_one_sub hξ_nn hξ_lt,
      Real.arcosh_cosh hlog_nn]
  exact ⟨hξ_lt, hdist_eq, hdist_eq ▸ tanh_log_one_add_div_one_sub hξ_nn hξ_lt⟩

/-! ### Disk pullback and boundary distance bounds -/

/-- The disk pullback `diskPullback F a` evaluates to `F a` at `0`. -/
@[simp]
theorem diskPullback_zero (F : ℂ → ℂ) (a : ℂ) : diskPullback F a 0 = F a := by
  rw [diskPullback_def, cayleyDiskToUHP_zero, uhpAffineInv_I]

/-- For `0 < a.im` and `F` holomorphic and injective on `{z | 0 < z.im}`, the disk pullback
`diskPullback F a` is holomorphic and injective on `Metric.ball 0 1`, maps `Metric.ball 0 1`
onto `F '' {z | 0 < z.im}`, and has derivative `2 * I * a.im * deriv F a` at `0`. -/
theorem diskPullback_properties {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hFinj : InjOn F {z : ℂ | 0 < z.im}) {a : ℂ} (ha : 0 < a.im) :
    DifferentiableOn ℂ (diskPullback F a) (Metric.ball 0 1) ∧
      InjOn (diskPullback F a) (Metric.ball 0 1) ∧
      deriv (diskPullback F a) 0 = 2 * I * (a.im : ℂ) * deriv F a ∧
      diskPullback F a '' Metric.ball 0 1 = F '' {z : ℂ | 0 < z.im} := by
  have hcomp_bij : BijOn (uhpAffineInv a ∘ cayleyDiskToUHP) (Metric.ball 0 1) {z : ℂ | 0 < z.im} :=
    (bijOn_uhpAffineInv ha).comp bijOn_cayleyDiskToUHP
  have hdiff_inner : DifferentiableOn ℂ (uhpAffineInv a ∘ cayleyDiskToUHP) (Metric.ball 0 1) :=
    (differentiable_uhpAffineInv a).comp_differentiableOn differentiableOn_cayleyDiskToUHP
  have hderiv : deriv (diskPullback F a) 0 = 2 * I * (a.im : ℂ) * deriv F a := by
    have hU_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hFa : HasDerivAt F (deriv F a) ((uhpAffineInv a ∘ cayleyDiskToUHP) 0) := by
      simpa using (hF.differentiableAt (hU_open.mem_nhds ha)).hasDerivAt
    have hK : HasDerivAt cayleyDiskToUHP (2 * I) 0 := by
      simpa using hasDerivAt_cayleyDiskToUHP (ξ := (0 : ℂ)) zero_ne_one
    have htot : HasDerivAt (diskPullback F a) (deriv F a * ((a.im : ℂ) * (2 * I))) 0 :=
      hFa.comp 0 ((hasDerivAt_uhpAffineInv a (cayleyDiskToUHP 0)).comp 0 hK)
    rw [htot.deriv]; ring
  have himg : diskPullback F a '' Metric.ball 0 1 = F '' {z : ℂ | 0 < z.im} := by
    change (F ∘ (uhpAffineInv a ∘ cayleyDiskToUHP)) '' Metric.ball 0 1 = _
    rw [Set.image_comp, hcomp_bij.image_eq]
  exact ⟨hF.comp hdiff_inner hcomp_bij.mapsTo, hFinj.comp hcomp_bij.injOn hcomp_bij.mapsTo,
    hderiv, himg⟩

private lemma isSchlicht_renorm {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hginj : InjOn g (Metric.ball 0 1)) :
    IsSchlicht (fun z ↦ (g z - g 0) / deriv g 0) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv g 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hg isOpen_ball hginj h0
  refine isSchlicht_iff.mpr ⟨(hg.sub_const _).div_const _, fun z₁ hz₁ z₂ hz₂ heq ↦
    hginj hz₁ hz₂ (sub_left_inj.mp ((div_left_inj₀ hd0).mp heq)), by simp, ?_⟩
  have hdg := (hg.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  rw [((hdg.sub_const (g 0)).div_const (deriv g 0)).deriv, div_self hd0]

/-- **Schwarz upper bound on boundary distance:** if `g` is holomorphic and injective on
`Metric.ball (0 : ℂ) 1`, then `Metric.infDist (g 0) (g '' Metric.ball 0 1)ᶜ ≤ ‖deriv g 0‖`. -/
theorem conformalBoundaryDist_le_norm_deriv_disk {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hginj : InjOn g (Metric.ball 0 1)) :
    conformalBoundaryDist g (Metric.ball 0 1) 0 ≤ ‖deriv g 0‖ := by
  rw [conformalBoundaryDist_def]
  set r : ℝ := Metric.infDist (g 0) (g '' Metric.ball 0 1)ᶜ
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := g 0) (s := (g '' Metric.ball 0 1)ᶜ)) with
    hr0 | hr_pos
  · exact hr0.symm.le.trans (norm_nonneg _)
  have hball_sub : Metric.ball (g 0) r ⊆ g '' Metric.ball 0 1 := fun w hw ↦ by
    by_contra hnot
    have hle : r ≤ dist (g 0) w := Metric.infDist_le_dist_of_mem hnot
    rw [Metric.mem_ball, dist_comm] at hw; linarith
  let h : ℂ → ℂ := Function.invFunOn g (Metric.ball 0 1)
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hh_zero : h (g 0) = 0 := hginj.leftInvOn_invFunOn h0_mem
  have hh_maps : MapsTo h (Metric.ball (g 0) r) (Metric.closedBall (h (g 0)) 1) := fun w hw ↦ by
    rw [hh_zero, mem_closedBall_zero_iff]
    obtain ⟨z, hz, rfl⟩ := hball_sub hw
    rw [show h (g z) = z from hginj.leftInvOn_invFunOn hz]
    exact (mem_ball_zero_iff.mp hz).le
  have hschwarz : ‖deriv h (g 0)‖ ≤ 1 / r := Complex.norm_deriv_le_div_of_mapsTo_ball
    ((DifferentiableOn.invFunOn hg isOpen_ball hginj).mono hball_sub) hh_maps hr_pos
  rw [(TauCeti.hasDerivAt_invFunOn hg isOpen_ball hginj h0_mem).deriv, norm_inv] at hschwarz
  have hdg_pos : 0 < ‖deriv g 0‖ :=
    norm_pos_iff.mpr (TauCeti.deriv_ne_zero_of_injOn hg isOpen_ball hginj h0_mem)
  rwa [inv_eq_one_div, one_div_le_one_div hdg_pos hr_pos] at hschwarz

/-- **Koebe 1/4 lower bound on boundary distance:** if `g` is holomorphic and injective on
`Metric.ball (0 : ℂ) 1`, then `(1 / 4) * ‖deriv g 0‖ ≤ conformalBoundaryDist g (Metric.ball 0 1) 0`.
The image of the unit disk under a univalent map automatically has nonempty complement by
Liouville's theorem. -/
theorem one_fourth_norm_deriv_le_conformalBoundaryDist_disk {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hginj : InjOn g (Metric.ball 0 1)) :
    (1 / 4 : ℝ) * ‖deriv g 0‖ ≤ conformalBoundaryDist g (Metric.ball 0 1) 0 := by
  have hd0 : deriv g 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hg isOpen_ball hginj (mem_ball_self one_pos)
  have hsch := isSchlicht_renorm hg hginj
  have hcompl_ne : (g '' Metric.ball 0 1)ᶜ.Nonempty := by
    obtain ⟨w, hw⟩ := nonempty_compl_image_ball_of_isSchlicht hsch
    refine ⟨g 0 + w * deriv g 0, fun ⟨z, hz, hz_eq⟩ ↦ hw ⟨z, hz, ?_⟩⟩
    dsimp only; rw [hz_eq, add_sub_cancel_left, mul_div_cancel_right₀ _ hd0]
  rw [conformalBoundaryDist_def, Metric.le_infDist hcompl_ne]
  intro w hw
  have hw_not : (w - g 0) / deriv g 0 ∉ (fun z ↦ (g z - g 0) / deriv g 0) '' Metric.ball 0 1 := by
    rintro ⟨z, hz, heq⟩; exact hw ⟨z, hz, sub_left_inj.mp ((div_left_inj₀ hd0).mp heq)⟩
  have hk := one_fourth_le_norm_of_notMem_image_of_isSchlicht hsch hw_not
  rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hd0)] at hk
  simpa [dist_eq_norm, norm_sub_rev] using hk

/-- Upper bound on upper half-plane conformal boundary distance via the disk pullback derivative:
`conformalBoundaryDist F {z | 0 < z.im} a ≤ ‖deriv (diskPullback F a) 0‖`. -/
theorem conformalBoundaryDist_uhp_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hFinj : InjOn F {z : ℂ | 0 < z.im}) {a : ℂ} (ha : 0 < a.im) :
    conformalBoundaryDist F {z : ℂ | 0 < z.im} a ≤ ‖deriv (diskPullback F a) 0‖ := by
  obtain ⟨hdiff, hinj, -, himg⟩ := diskPullback_properties hF hFinj ha
  have h := conformalBoundaryDist_le_norm_deriv_disk hdiff hinj
  rw [conformalBoundaryDist_def, diskPullback_zero, himg] at h
  rwa [conformalBoundaryDist_def]

/-! ### Logarithmic quotient distortion on the unit disk -/

private def univalentQuot (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 1 else (F z - F 0) / (z * deriv F 0)

private lemma univalentQuot_eq_dslope_div {F : ℂ → ℂ} (hF0 : deriv F 0 ≠ 0) (z : ℂ) :
    univalentQuot F z = dslope F 0 z / deriv F 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [univalentQuot, dslope_same, div_self hF0]
  · simp only [univalentQuot, hz0, ↓reduceIte, dslope_of_ne _ hz0, slope_def_field, sub_zero,
      div_div]

private lemma differentiableOn_univalentQuot {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFinj : InjOn F (Metric.ball 0 1)) :
    DifferentiableOn ℂ (univalentQuot F) (Metric.ball 0 1) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv F 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hF isOpen_ball hFinj h0
  rw [show univalentQuot F = fun z ↦ dslope F 0 z / deriv F 0 from
    funext (univalentQuot_eq_dslope_div hd0)]
  exact ((differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hF).div_const _

private lemma univalentQuot_ne_zero {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFinj : InjOn F (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    univalentQuot F z ≠ 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv F 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hF isOpen_ball hFinj h0
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [univalentQuot]
  · simp only [univalentQuot, hz0, ↓reduceIte]
    exact div_ne_zero (sub_ne_zero.mpr fun h ↦ hz0 (hFinj hz h0 h)) (mul_ne_zero hz0 hd0)

/-- Existence and uniqueness of the holomorphic logarithm `Q` of `(F z - F 0) / (z * F'(0))`
on `Metric.ball (0 : ℂ) 1` vanishing at `0`. -/
theorem existsUnique_log_quotient_of_univalent_disk {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFinj : InjOn F (Metric.ball 0 1)) :
    (∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (Metric.ball 0 1) ∧ Q 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.exp (Q z) = if z = 0 then 1 else (F z - F 0) / (z * deriv F 0)) ∧
    (∀ Q₁ Q₂ : ℂ → ℂ,
      DifferentiableOn ℂ Q₁ (Metric.ball 0 1) → Q₁ 0 = 0 →
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.exp (Q₁ z) = if z = 0 then 1 else (F z - F 0) / (z * deriv F 0)) →
      DifferentiableOn ℂ Q₂ (Metric.ball 0 1) → Q₂ 0 = 0 →
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.exp (Q₂ z) = if z = 0 then 1 else (F z - F 0) / (z * deriv F 0)) →
      EqOn Q₁ Q₂ (Metric.ball 0 1)) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, h0⟩
    exact SimplyConnectedSpace.ofContractible _
  have hq_ne : (0 : ℂ) ∉ univalentQuot F '' Metric.ball 0 1 := by
    rintro ⟨z, hz, hz0⟩; exact univalentQuot_ne_zero hF hFinj hz hz0
  constructor
  · obtain ⟨L, hLdiff, hLexp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
      (differentiableOn_univalentQuot hF hFinj) hq_ne
    refine ⟨fun z ↦ L z - L 0, hLdiff.sub_const _, sub_self _, fun z hz ↦ ?_⟩
    rw [Complex.exp_sub, show Complex.exp (L 0) = 1 by simpa [univalentQuot] using hLexp h0,
      div_one]
    exact hLexp hz
  · intro Q₁ Q₂ hQ₁d hQ₁0 hQ₁e hQ₂d hQ₂0 hQ₂e
    exact hQ₁d.continuousOn.eqOn_of_eqOn_exp_comp hQ₂d.continuousOn
      (convex_ball (0 : ℂ) 1).isPreconnected (fun z hz ↦ (hQ₁e z hz).trans (hQ₂e z hz).symm)
      h0 (hQ₁0.trans hQ₂0.symm)

private lemma hasDerivAt_four_log_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ ↦ 4 * Real.log ((1 + x) / (1 - x))) (8 / (1 - t ^ 2)) t := by
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add 1).log h1pt.ne'
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).log h1mt.ne'
  have hd_sub : HasDerivAt (fun x : ℝ ↦ 4 * (Real.log (1 + x) - Real.log (1 - x)))
      (8 / (1 - t ^ 2)) t :=
    ((hd1.sub hd2).const_mul 4).congr_deriv (by field_simp [h1mt.ne', h1pt.ne', h1mt2]; ring)
  refine hd_sub.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : -1 < t) ht1] with x hx
  rw [Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]

private lemma norm_ratio_sub_one_le {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFinj : InjOn F (Metric.ball 0 1))
    {R : ℝ} (hR1 : R < 1) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) R) :
    ‖deriv F ζ / dslope F 0 ζ - 1‖ ≤ 2 / (1 - R) := by
  have hd0 : deriv F 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hF isOpen_ball hFinj (mem_ball_self one_pos)
  have h1mR : 0 < 1 - R := by linarith
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · rw [dslope_same, div_self hd0, sub_self, norm_zero]; positivity
  have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1.le hζ
  have hζ_lt : ‖ζ‖ < R := mem_ball_zero_iff.mp hζ
  have hratio := (norm_mul_deriv_div_bounds_of_isSchlicht (isSchlicht_renorm hF hFinj)
    hζ_ball hζ0).2
  have hsch_d : deriv (fun u ↦ (F u - F 0) / deriv F 0) ζ = deriv F ζ / deriv F 0 :=
    (((hF.differentiableAt (isOpen_ball.mem_nhds hζ_ball)).hasDerivAt.sub_const (F 0)).div_const
      (deriv F 0)).deriv
  have hΦ_eq : deriv F ζ / dslope F 0 ζ =
      ζ * (deriv F ζ / deriv F 0) / ((F ζ - F 0) / deriv F 0) := by
    simp only [dslope_of_ne _ hζ0, slope_def_field, sub_zero, div_div_eq_mul_div]; field_simp [hd0]
  rw [hsch_d, ← hΦ_eq] at hratio
  have hle : ‖deriv F ζ / dslope F 0 ζ‖ ≤ (1 + R) / (1 - R) :=
    hratio.trans (by rw [div_le_div_iff₀ (by linarith) h1mR]; nlinarith)
  refine (norm_sub_le _ 1).trans ?_
  rw [norm_one]
  have : (1 + R) / (1 - R) + 1 = 2 / (1 - R) := by field_simp [h1mR.ne']; ring
  linarith

/-- **Logarithmic quotient distortion on the unit disk:** let `F : ℂ → ℂ` be holomorphic and
injective on `Metric.ball (0 : ℂ) 1`. If `Q : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) 1`
with `Q 0 = 0` and `Complex.exp (Q z) = (F z - F 0) / (z * deriv F 0)` for nonzero
`z ∈ Metric.ball 0 1` (and `1` at `0`), then for every `z ∈ Metric.ball 0 1`,
`‖Q z‖ ≤ 4 * Real.log ((1 + ‖z‖) / (1 - ‖z‖))`. -/
theorem norm_log_quotient_le_four_mul_diskHyperbolicDist {F Q : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFinj : InjOn F (Metric.ball 0 1))
    (hQ : DifferentiableOn ℂ Q (Metric.ball 0 1)) (hQ0 : Q 0 = 0)
    (hQexp : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.exp (Q z) = if z = 0 then 1 else (F z - F 0) / (z * deriv F 0))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖Q z‖ ≤ 4 * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv F 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hF isOpen_ball hFinj h0
  let Φ : ℂ → ℂ := fun ζ ↦ deriv F ζ / dslope F 0 ζ
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 1) := by
    have hF'_diff : DifferentiableOn ℂ (deriv F) (Metric.ball 0 1) :=
      fun ζ hζ ↦ ((hF.analyticOnNhd isOpen_ball) ζ hζ).deriv.differentiableAt.differentiableWithinAt
    refine hF'_diff.div ((differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hF) fun ζ hζ ↦ ?_
    have hq_ne := univalentQuot_ne_zero hF hFinj hζ
    rw [univalentQuot_eq_dslope_div hd0] at hq_ne
    exact (div_ne_zero_iff.mp hq_ne).1
  have hΦ0 : Φ 0 = 1 := by simp [Φ, dslope_same, div_self hd0]
  have hQ'_eq : ∀ {ζ : ℂ}, ζ ∈ Metric.ball (0 : ℂ) 1 → ζ ≠ 0 → deriv Q ζ = (Φ ζ - 1) / ζ := by
    intro ζ hζ hζ0
    have hQlog := TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hQ hQexp hζ
    have hq_ev : (fun w ↦ if w = 0 then (1 : ℂ) else (F w - F 0) / (w * deriv F 0)) =ᶠ[𝓝 ζ]
        fun w ↦ (F w - F 0) / (w * deriv F 0) := by
      filter_upwards [isOpen_ne.mem_nhds hζ0] with w hw; simp [hw]
    have hFζ := (hF.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hFsub_ne : F ζ - F 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ hζ0 (hFinj hζ h0 h)
    have hdiv : HasDerivAt (fun w ↦ (F w - F 0) / (w * deriv F 0))
        ((deriv F ζ * (ζ * deriv F 0) - (F ζ - F 0) * deriv F 0) / (ζ * deriv F 0) ^ 2) ζ :=
      (hFζ.sub_const (F 0)).div (by simpa using (hasDerivAt_id ζ).mul_const (deriv F 0))
        (mul_ne_zero hζ0 hd0)
    have hΦζ : Φ ζ = ζ * deriv F ζ / (F ζ - F 0) := by
      simp only [Φ, dslope_of_ne _ hζ0, slope_def_field, sub_zero, div_div_eq_mul_div, mul_comm]
    rw [hQlog, (logDeriv_congr_nhds hq_ev).eq_of_nhds, logDeriv_apply, hdiv.deriv, hΦζ]
    field_simp [hζ0, hd0, hFsub_ne]
  have hQ'_bound : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → ‖deriv Q w‖ ≤ 8 / (1 - ‖w‖ ^ 2) := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1mw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    set R : ℝ := (1 + ‖w‖) / 2
    have hR_lt_one : R < 1 := by dsimp [R]; linarith
    have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg w]
    have h1mR_pos : 0 < 1 - R := by linarith
    let Ψ : ℂ → ℂ := fun ζ ↦ (((1 - R) / 2 : ℝ) : ℂ) * (Φ ζ - 1)
    have hΨ_diff : DifferentiableOn ℂ Ψ (Metric.ball 0 R) :=
      ((hΦ_diff.mono (Metric.ball_subset_ball hR_lt_one.le)).sub_const 1).const_mul _
    have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hΦ0]
    have hΨ_maps : MapsTo Ψ (Metric.ball 0 R) (Metric.closedBall (Ψ 0) 1) := fun ζ hζ ↦ by
      rw [hΨ0, mem_closedBall_zero_iff]
      dsimp [Ψ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (1 - R) / 2 * ‖Φ ζ - 1‖ ≤ (1 - R) / 2 * (2 / (1 - R)) :=
            mul_le_mul_of_nonneg_left (norm_ratio_sub_one_le hF hFinj hR_lt_one hζ) (by positivity)
        _ = 1 := by field_simp [h1mR_pos.ne']
    rcases eq_or_ne w 0 with rfl | hw0
    · have hschwarz := Complex.norm_deriv_le_div_of_mapsTo_ball hΨ_diff hΨ_maps hR_pos
      have hdΨ : deriv Ψ 0 = (((1 - R) / 2 : ℝ) : ℂ) * deriv Φ 0 :=
        (((hΦ_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.sub_const 1).const_mul
          _).deriv
      rw [hdΨ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hschwarz
      have hQ'0_eq : deriv Q 0 = deriv Φ 0 := by
        have hQ'_cont := ((hQ.analyticOnNhd isOpen_ball) 0 h0).deriv.continuousAt
        have hΦ_dslope : ContinuousAt (dslope Φ 0) 0 :=
          continuousAt_dslope_same.mpr (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds h0))
        have hev : deriv Q =ᶠ[𝓝[≠] 0] dslope Φ 0 := by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0)] with ζ hζ0 hζ
          rw [hQ'_eq hζ hζ0, dslope_of_ne _ hζ0, slope_def_field, hΦ0, sub_zero]
        have hlim2 : Tendsto (dslope Φ 0) (𝓝[≠] 0) (𝓝 (deriv Φ 0)) := by
          simpa [dslope_same] using hΦ_dslope.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique (hQ'_cont.tendsto.mono_left nhdsWithin_le_nhds)
          (hlim2.congr' hev.symm)
      rw [hQ'0_eq, norm_zero, zero_pow two_ne_zero, sub_zero, div_one]
      rw [show R = 1 / 2 by dsimp [R]; simp] at hschwarz; linarith
    · have hw_memR : w ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
      have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hΨ_diff hΨ_maps hw_memR
      rw [hΨ0, dist_zero_right, dist_zero_right] at hschwarz
      dsimp [Ψ] at hschwarz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hschwarz
      rw [hQ'_eq hw hw0, norm_div]
      have hstep : ‖Φ w - 1‖ / ‖w‖ ≤ 2 / (R * (1 - R)) := by
        rw [div_le_div_iff₀ (norm_pos_iff.mpr hw0) (mul_pos hR_pos h1mR_pos)]
        have hmul := mul_le_mul_of_nonneg_left hschwarz (by positivity : (0 : ℝ) ≤ 2 * R)
        have h1 : 2 * R * ((1 - R) / 2 * ‖Φ w - 1‖) = ‖Φ w - 1‖ * (R * (1 - R)) := by ring
        have h2 : 2 * R * (1 / R * ‖w‖) = 2 * ‖w‖ := by field_simp [hR_pos.ne']
        linarith
      refine hstep.trans_eq ?_
      rw [show R * (1 - R) = (1 - ‖w‖ ^ 2) / 4 by dsimp [R]; ring]
      field_simp [h1mw2.ne']; ring
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hQ0]
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  let u : ℂ := z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  have hru : (r : ℂ) * u = z := by dsimp [u]; field_simp [ofReal_ne_zero.mpr hr_pos.ne']
  have hmem : ∀ t ∈ Icc (0 : ℝ) r, (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
    exact ht.2.trans_lt hr_lt
  let γ : ℝ → ℂ := fun t ↦ Q ((t : ℂ) * u)
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt γ (u • deriv Q ((t : ℂ) * u)) t := fun t ht ↦
    ((hQ.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt).scomp t
      ((((hasDerivAt_id t).ofReal_comp).mul_const u).congr_deriv (one_mul u))
  let B : ℝ → ℝ := fun t ↦ 4 * Real.log ((1 + t) / (1 - t))
  have hB_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt B (8 / (1 - t ^ 2)) t := fun t ht ↦
    hasDerivAt_four_log_ratio ht.1 (ht.2.trans_lt hr_lt)
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hγ_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [γ, hQ0, B])
    (fun t ht ↦ (hB_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [norm_smul, hu_norm, one_mul]
      have h := hQ'_bound (hmem t ⟨ht.1, ht.2.le⟩)
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one] at h)
    ⟨hr_pos.le, le_rfl⟩
  simpa [γ, hru, B, r] using hbound

/-! ### Lower growth bound on the upper half-plane -/

/-- **Hyperbolic growth bound on the upper half-plane:** if `F : ℂ → ℂ` is holomorphic and
injective on `{u : ℂ | 0 < u.im}`, then for all `z w : ℂ` with `0 < z.im` and `0 < w.im`,
`(1 / 4) * Real.tanh (uhpHyperbolicDist z w) * conformalBoundaryDist F {u | 0 < u.im} z`
is at most `‖F w - F z‖`. -/
theorem one_fourth_tanh_mul_conformalBoundaryDist_le_norm_sub {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {u : ℂ | 0 < u.im}) (hFinj : InjOn F {u : ℂ | 0 < u.im})
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    (1 / 4 : ℝ) * Real.tanh (uhpHyperbolicDist z w) *
      conformalBoundaryDist F {u : ℂ | 0 < u.im} z ≤ ‖F w - F z‖ := by
  set ξ : ℂ := cayleyUHPToDisk (uhpAffine z w)
  obtain ⟨hξ_lt, -, htanh⟩ := uhpHyperbolicDist_eq_log_cayley hz hw
  obtain ⟨hdiff, hinj, -, -⟩ := diskPullback_properties hF hFinj hz
  have hξ_mem : ξ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hξ_lt
  have hd0 : deriv (diskPullback F z) 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hdiff isOpen_ball hinj (mem_ball_self one_pos)
  have hΘξ : diskPullback F z ξ = F w := by
    rw [diskPullback_def, cayleyDiskToUHP_cayleyUHPToDisk
      (TauCeti.add_I_ne_zero_of_im_nonneg (bijOn_uhpAffine hz |>.mapsTo hw).le),
      uhpAffineInv_uhpAffine hz.ne']
  have hgrowth := (norm_bounds_of_isSchlicht (isSchlicht_renorm hdiff hinj) hξ_mem).1
  rw [norm_div, diskPullback_zero, hΘξ, div_le_div_iff₀ (by positivity) (norm_pos_iff.mpr hd0)]
    at hgrowth
  have hgrowth' : ‖deriv (diskPullback F z) 0‖ * (‖ξ‖ / (1 + ‖ξ‖) ^ 2) ≤ ‖F w - F z‖ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have halg : (1 / 4 : ℝ) * (2 * ‖ξ‖ / (1 + ‖ξ‖ ^ 2)) ≤ ‖ξ‖ / (1 + ‖ξ‖) ^ 2 := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (1 - ‖ξ‖), norm_nonneg ξ]
  have htanh_nn : 0 ≤ Real.tanh (uhpHyperbolicDist z w) := by rw [htanh]; positivity
  calc
    (1 / 4 : ℝ) * Real.tanh (uhpHyperbolicDist z w) *
        conformalBoundaryDist F {u : ℂ | 0 < u.im} z
      ≤ (1 / 4 : ℝ) * Real.tanh (uhpHyperbolicDist z w) * ‖deriv (diskPullback F z) 0‖ :=
        mul_le_mul_of_nonneg_left (conformalBoundaryDist_uhp_le hF hFinj hz) (by positivity)
    _ = ‖deriv (diskPullback F z) 0‖ * ((1 / 4 : ℝ) * (2 * ‖ξ‖ / (1 + ‖ξ‖ ^ 2))) := by
        rw [htanh]; ring
    _ ≤ ‖deriv (diskPullback F z) 0‖ * (‖ξ‖ / (1 + ‖ξ‖) ^ 2) :=
        mul_le_mul_of_nonneg_left halg (norm_nonneg _)
    _ ≤ ‖F w - F z‖ := hgrowth'

/-! ### Difference quotients, continuous argument branches, and argument distortion -/

/-- Difference quotient of `F : ℂ → ℂ`, extended to `deriv F z` on the diagonal `z = ζ`. -/
def conformalDiffQuot (F : ℂ → ℂ) (z ζ : ℂ) : ℂ :=
  if z = ζ then deriv F z else (F z - F ζ) / (z - ζ)

/-- Definitional formula for `Complex.conformalDiffQuot`. -/
theorem conformalDiffQuot_def (F : ℂ → ℂ) (z ζ : ℂ) :
    conformalDiffQuot F z ζ = if z = ζ then deriv F z else (F z - F ζ) / (z - ζ) := by rfl

/-- Evaluation of `conformalDiffQuot` on the diagonal. -/
@[simp, grind =]
theorem conformalDiffQuot_self (F : ℂ → ℂ) (z : ℂ) : conformalDiffQuot F z z = deriv F z := by
  simp [conformalDiffQuot_def]

/-- Evaluation of `conformalDiffQuot` off the diagonal. -/
theorem conformalDiffQuot_of_ne (F : ℂ → ℂ) {z ζ : ℂ} (h : z ≠ ζ) :
    conformalDiffQuot F z ζ = (F z - F ζ) / (z - ζ) := by
  simp [conformalDiffQuot_def, h]

/-- Symmetry of `conformalDiffQuot`. -/
theorem conformalDiffQuot_comm (F : ℂ → ℂ) (z ζ : ℂ) :
    conformalDiffQuot F z ζ = conformalDiffQuot F ζ z := by
  rcases eq_or_ne z ζ with rfl | h
  · rfl
  · rw [conformalDiffQuot_of_ne F h, conformalDiffQuot_of_ne F h.symm, ← neg_div_neg_eq,
      neg_sub, neg_sub]

/-- A real-valued function `θ : X → ℝ` is a continuous branch of `arg g` on `S ⊆ X` if `θ` is
continuous on `S` and `g x ≠ 0` with `g x = ‖g x‖ * exp (θ x * I)` for all `x ∈ S`. -/
def IsContinuousArgBranch {X : Type*} [TopologicalSpace X] (g : X → ℂ) (S : Set X)
    (θ : X → ℝ) : Prop :=
  ContinuousOn θ S ∧ ∀ x ∈ S, g x ≠ 0 ∧ g x = (‖g x‖ : ℂ) * Complex.exp ((θ x : ℂ) * I)

/-- Definitional characterization of `Complex.IsContinuousArgBranch`. -/
@[simp, grind =]
theorem isContinuousArgBranch_iff {X : Type*} [TopologicalSpace X] {g : X → ℂ} {S : Set X}
    {θ : X → ℝ} :
    IsContinuousArgBranch g S θ ↔
      ContinuousOn θ S ∧ ∀ x ∈ S, g x ≠ 0 ∧ g x = (‖g x‖ : ℂ) * Complex.exp ((θ x : ℂ) * I) := by
  rfl

/-- `IsContinuousArgBranch` is preserved under subset restriction. -/
theorem IsContinuousArgBranch.mono {X : Type*} [TopologicalSpace X] {g : X → ℂ} {S T : Set X}
    {θ : X → ℝ} (h : IsContinuousArgBranch g S θ) (hTS : T ⊆ S) :
    IsContinuousArgBranch g T θ :=
  ⟨h.1.mono hTS, fun x hx ↦ h.2 x (hTS hx)⟩

/-- `IsContinuousArgBranch` is preserved under replacing `g` by an agreeing function on `S`. -/
theorem IsContinuousArgBranch.congr_fun {X : Type*} [TopologicalSpace X] {g₁ g₂ : X → ℂ}
    {S : Set X} {θ : X → ℝ} (h : IsContinuousArgBranch g₁ S θ) (hEq : EqOn g₁ g₂ S) :
    IsContinuousArgBranch g₂ S θ :=
  ⟨h.1, fun x hx ↦ by rw [← hEq hx]; exact h.2 x hx⟩

/-- Adding a constant integer multiple of `2 * π` preserves `IsContinuousArgBranch`. -/
theorem IsContinuousArgBranch.add_int_mul_two_pi {X : Type*} [TopologicalSpace X] {g : X → ℂ}
    {S : Set X} {θ : X → ℝ} (h : IsContinuousArgBranch g S θ) (k : ℤ) :
    IsContinuousArgBranch g S (fun x ↦ θ x + (k : ℝ) * (2 * Real.pi)) := by
  refine ⟨h.1.add continuousOn_const, fun x hx ↦ ?_⟩
  obtain ⟨hne, heq⟩ := h.2 x hx
  refine ⟨hne, ?_⟩
  dsimp only
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact heq

/-- Shifting an argument branch by its value at `x₀ ∈ S` gives a branch of `x ↦ g x / g x₀`. -/
theorem IsContinuousArgBranch.sub_const_div {X : Type*} [TopologicalSpace X] {g : X → ℂ}
    {S : Set X} {θ : X → ℝ} (h : IsContinuousArgBranch g S θ) {x₀ : X} (hx₀ : x₀ ∈ S) :
    IsContinuousArgBranch (fun x ↦ g x / g x₀) S (fun x ↦ θ x - θ x₀) := by
  refine ⟨h.1.sub continuousOn_const, fun x hx ↦ ?_⟩
  obtain ⟨hne, heq⟩ := h.2 x hx
  obtain ⟨hne₀, heq₀⟩ := h.2 x₀ hx₀
  refine ⟨div_ne_zero hne hne₀, ?_⟩
  dsimp only
  rw [norm_div, ofReal_div]
  conv_lhs => rw [heq, heq₀]
  rw [mul_div_mul_comm, ← Complex.exp_sub]
  push_cast; rw [sub_mul]

/-- Uniqueness of continuous argument branches on a preconnected set: any two continuous branches
of `arg g` on a preconnected set `S` differ by a constant integer multiple of `2 * π`. -/
theorem IsContinuousArgBranch.exists_eq_add_int_mul_two_pi {X : Type*} [TopologicalSpace X]
    {g : X → ℂ} {S : Set X} {θ₁ θ₂ : X → ℝ} (hS : IsPreconnected S)
    (h₁ : IsContinuousArgBranch g S θ₁) (h₂ : IsContinuousArgBranch g S θ₂) :
    ∃ k : ℤ, ∀ x ∈ S, θ₁ x = θ₂ x + (k : ℝ) * (2 * Real.pi) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun _ hx ↦ hx.elim⟩
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hratio : ∀ x ∈ S, ∃ k : ℤ, (θ₁ x - θ₂ x) / (2 * Real.pi) = (k : ℝ) := fun x hx ↦ by
    obtain ⟨hne, heq₁⟩ := h₁.2 x hx
    obtain ⟨-, heq₂⟩ := h₂.2 x hx
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (mul_left_cancel₀ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)) (heq₁.symm.trans heq₂))
    have him := congrArg Complex.im hk
    simp only [ofReal_re, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, mul_re,
      ofReal_im, sub_zero, I_im, I_re, mul_one, mul_zero, re_ofNat, im_ofNat] at him
    exact ⟨k, (div_eq_iff h2pi).mpr (by linarith)⟩
  let ψ : X → ℝ := fun x ↦ (θ₁ x - θ₂ x) / (2 * Real.pi)
  obtain ⟨k₀, hk₀⟩ := hratio x₀ hx₀
  have hψx₀ : ψ x₀ = (k₀ : ℝ) := hk₀
  refine ⟨k₀, fun x hx ↦ ?_⟩
  have himg_conn : IsPreconnected (ψ '' S) := hS.image ψ ((h₁.1.sub h₂.1).div_const _)
  have hψx_eq : ψ x = ψ x₀ := by
    by_contra hne
    let U : Set ℝ := Set.Ioo ((k₀ : ℝ) - 1 / 2) ((k₀ : ℝ) + 1 / 2)
    let V : Set ℝ := Set.Iio ((k₀ : ℝ) - 1 / 2) ∪ Set.Ioi ((k₀ : ℝ) + 1 / 2)
    have hmem_V : ∀ k : ℤ, k ≠ k₀ → (k : ℝ) ∈ V := fun k hkk₀ ↦ by
      rcases lt_or_gt_of_ne hkk₀ with hlt | hgt
      · left; have : (k : ℝ) ≤ (k₀ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        change (k : ℝ) < (k₀ : ℝ) - 1 / 2; linarith
      · right; have : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        change (k₀ : ℝ) + 1 / 2 < (k : ℝ); linarith
    have hsubUV : ψ '' S ⊆ U ∪ V := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := hratio y hy
      rw [show ψ y = (k : ℝ) from hk]
      rcases eq_or_ne k k₀ with rfl | hkk₀
      · left; exact ⟨by linarith, by linarith⟩
      · right; exact hmem_V k hkk₀
    have hU_ne : (ψ '' S ∩ U).Nonempty :=
      ⟨ψ x₀, mem_image_of_mem ψ hx₀, by rw [hψx₀]; exact ⟨by linarith, by linarith⟩⟩
    have hV_ne : (ψ '' S ∩ V).Nonempty := by
      obtain ⟨k, hk⟩ := hratio x hx
      have hψx : ψ x = (k : ℝ) := hk
      exact ⟨ψ x, mem_image_of_mem ψ hx,
        hψx ▸ hmem_V k fun h ↦ hne (hψx.trans (by rw [h, hψx₀]))⟩
    obtain ⟨y, -, hyU, hyV⟩ :=
      himg_conn U V isOpen_Ioo (isOpen_Iio.union isOpen_Ioi) hsubUV hU_ne hV_ne
    rcases hyV with hyV | hyV
    · exact not_lt.mpr hyU.1.le hyV
    · exact not_lt.mpr hyU.2.le hyV
  have hdiv : (θ₁ x - θ₂ x) / (2 * Real.pi) = (k₀ : ℝ) := hψx_eq.trans hψx₀
  rw [div_eq_iff h2pi] at hdiv; linarith

/-- If two continuous argument branches on a preconnected set agree at one point, they agree
everywhere on the set. -/
theorem IsContinuousArgBranch.eqOn_of_eq {X : Type*} [TopologicalSpace X]
    {g : X → ℂ} {S : Set X} {θ₁ θ₂ : X → ℝ} (hS : IsPreconnected S)
    (h₁ : IsContinuousArgBranch g S θ₁) (h₂ : IsContinuousArgBranch g S θ₂)
    {x₀ : X} (hx₀ : x₀ ∈ S) (heq : θ₁ x₀ = θ₂ x₀) :
    EqOn θ₁ θ₂ S := by
  obtain ⟨k, hk⟩ := h₁.exists_eq_add_int_mul_two_pi hS h₂
  have hk0 : (k : ℝ) * (2 * Real.pi) = 0 := by linarith [hk x₀ hx₀, heq]
  intro x hx; linarith [hk x hx, hk0]

/-- Imaginary part of a continuous logarithm `L` (satisfying `exp ∘ L = g`) is a continuous
argument branch of `g`. -/
theorem isContinuousArgBranch_im_of_eqOn_exp_comp {X : Type*} [TopologicalSpace X]
    {g L : X → ℂ} {S : Set X} (hL : ContinuousOn L S)
    (hEq : EqOn (Complex.exp ∘ L) g S) :
    IsContinuousArgBranch g S (fun x ↦ (L x).im) := by
  refine ⟨Complex.continuous_im.comp_continuousOn hL, fun x hx ↦ ?_⟩
  have hgx : g x = Complex.exp (L x) := (hEq hx).symm
  refine ⟨hgx ▸ Complex.exp_ne_zero _, ?_⟩
  dsimp only
  rw [hgx, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; exact (Complex.re_add_im (L x)).symm

/-- **Argument distortion on the upper half-plane:** let `F : ℂ → ℂ` be holomorphic and injective
on `{z : ℂ | 0 < z.im}`, and let `φ : ℂ × ℂ → ℝ` be a continuous branch of
`arg (conformalDiffQuot F)` on `{z | 0 < z.im} ×ˢ {z | 0 < z.im}`. Then for all `a, w` with
`0 < a.im` and `0 < w.im`, `|φ (w, a) - φ (a, a)| ≤ 4 * uhpHyperbolicDist w a + Real.pi / 2`. -/
theorem abs_argBranch_sub_diag_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hFinj : InjOn F {z : ℂ | 0 < z.im}) {φ : ℂ × ℂ → ℝ}
    (hφ : IsContinuousArgBranch (fun p : ℂ × ℂ ↦ conformalDiffQuot F p.1 p.2)
      ({z : ℂ | 0 < z.im} ×ˢ {z : ℂ | 0 < z.im}) φ)
    {a w : ℂ} (ha : 0 < a.im) (hw : 0 < w.im) :
    |φ (w, a) - φ (a, a)| ≤ 4 * uhpHyperbolicDist w a + Real.pi / 2 := by
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_conn : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have haU : a ∈ U := ha
  have hwU : w ∈ U := hw
  have hslice_branch : IsContinuousArgBranch (fun u ↦ conformalDiffQuot F u a) U
      (fun u ↦ φ (u, a)) :=
    ⟨hφ.1.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, haU⟩,
      fun u hu ↦ hφ.2 (u, a) ⟨hu, haU⟩⟩
  have hq_branch₁ := hslice_branch.sub_const_div haU
  obtain ⟨hΘd, hΘinj, hΘderiv, -⟩ := diskPullback_properties hF hFinj ha
  obtain ⟨⟨Q, hQd, hQ0, hQexp⟩, -⟩ := existsUnique_log_quotient_of_univalent_disk hΘd hΘinj
  let ξmap : ℂ → ℂ := fun u ↦ cayleyUHPToDisk (uhpAffine a u)
  have hξ_maps : MapsTo ξmap U (Metric.ball 0 1) := fun u hu ↦
    bijOn_cayleyUHPToDisk.mapsTo (bijOn_uhpAffine ha |>.mapsTo hu)
  have hξ_cont : ContinuousOn ξmap U :=
    differentiableOn_cayleyUHPToDisk.continuousOn.comp
      (differentiable_uhpAffine a).continuous.continuousOn (bijOn_uhpAffine ha).mapsTo
  have hξa : ξmap a = 0 := by dsimp [ξmap]; rw [uhpAffine_self ha.ne', cayleyUHPToDisk_I]
  have hdisk_id : ∀ u ∈ U,
      conformalDiffQuot F u a / conformalDiffQuot F a a =
        (1 - ξmap u) *
          (if ξmap u = 0 then 1
           else (diskPullback F a (ξmap u) - diskPullback F a 0) /
             (ξmap u * deriv (diskPullback F a) 0)) := fun u hu ↦ by
    have hTu_add : uhpAffine a u + I ≠ 0 :=
      TauCeti.add_I_ne_zero_of_im_nonneg (bijOn_uhpAffine ha |>.mapsTo hu).le
    have hξu_lt : ‖ξmap u‖ < 1 := mem_ball_zero_iff.mp (hξ_maps hu)
    have h1mξ : 1 - ξmap u ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hξu_lt; exact lt_irrefl _ hξu_lt
    have hdFa : deriv F a ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hF (isOpen_lt continuous_const Complex.continuous_im) hFinj haU
    have hΘu : diskPullback F a (ξmap u) = F u := by
      rw [diskPullback_def, cayleyDiskToUHP_cayleyUHPToDisk hTu_add, uhpAffineInv_uhpAffine ha.ne']
    rcases eq_or_ne u a with rfl | hua
    · simp [hξa, conformalDiffQuot_self, div_self hdFa]
    · have hξu_ne : ξmap u ≠ 0 := fun h0 ↦ hua <| by
        have hu' : uhpAffineInv a (cayleyDiskToUHP (ξmap u)) = a := by
          rw [h0, cayleyDiskToUHP_zero, uhpAffineInv_I]
        rwa [cayleyDiskToUHP_cayleyUHPToDisk hTu_add, uhpAffineInv_uhpAffine ha.ne'] at hu'
      rw [conformalDiffQuot_of_ne F hua, conformalDiffQuot_self,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hξu_ne), hΘu, diskPullback_zero, hΘderiv]
      have ha_ne : (a.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
      have hu_sub_a : u - a = (a.im : ℂ) * (2 * I * ξmap u / (1 - ξmap u)) := by
        have hsub_I : cayleyDiskToUHP (ξmap u) - I = 2 * I * ξmap u / (1 - ξmap u) := by
          rw [cayleyDiskToUHP_def]; field_simp [h1mξ]; ring
        rw [← hsub_I, cayleyDiskToUHP_cayleyUHPToDisk hTu_add, uhpAffine_def]
        field_simp [ha_ne]; apply Complex.ext <;> simp
      rw [hu_sub_a]; field_simp [h1mξ, hξu_ne, hdFa, ha_ne, I_ne_zero]
  let L : ℂ → ℂ := fun u ↦ Q (ξmap u) + Complex.log (1 - ξmap u)
  have h1mξ_re : ∀ u ∈ U, 0 < (1 - ξmap u).re := fun u hu ↦ by
    have hlt : ‖ξmap u‖ < 1 := mem_ball_zero_iff.mp (hξ_maps hu)
    have hre : (ξmap u).re ≤ ‖ξmap u‖ := Complex.re_le_norm _
    simp only [sub_re, one_re]; linarith
  have hL_cont : ContinuousOn L U :=
    (hQd.continuousOn.comp hξ_cont hξ_maps).add <|
      (show ContinuousOn Complex.log Complex.slitPlane from
        fun z hz ↦ (Complex.differentiableAt_log hz).continuousAt.continuousWithinAt).comp
        (continuousOn_const.sub hξ_cont) fun u hu ↦ Or.inl (h1mξ_re u hu)
  have hL_exp : EqOn (Complex.exp ∘ L) (fun u ↦ conformalDiffQuot F u a / conformalDiffQuot F a a)
      U := fun u hu ↦ by
    simp only [Function.comp_apply, L, Complex.exp_add]
    have h1mξ_ne : 1 - ξmap u ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by simpa [h0] using h1mξ_re u hu)
    rw [Complex.exp_log h1mξ_ne, hQexp (ξmap u) (hξ_maps hu), mul_comm, hdisk_id u hu]
  have hq_branch₂ := isContinuousArgBranch_im_of_eqOn_exp_comp hL_cont hL_exp
  have hagree : φ (w, a) - φ (a, a) = (L w).im :=
    hq_branch₁.eqOn_of_eq hU_conn hq_branch₂ haU (by simp [L, hξa, hQ0]) hwU
  have hQw_bound := norm_log_quotient_le_four_mul_diskHyperbolicDist hΘd hΘinj hQd hQ0 hQexp
    (hξ_maps hwU)
  have harg_lt : |(Complex.log (1 - ξmap w)).im| < Real.pi / 2 := by
    rw [Complex.log_im, Complex.abs_arg_lt_pi_div_two_iff]; exact Or.inl (h1mξ_re w hwU)
  obtain ⟨-, hdist_eq, -⟩ := uhpHyperbolicDist_eq_log_cayley ha hw
  rw [hagree, show (L w).im = (Q (ξmap w)).im + (Complex.log (1 - ξmap w)).im by simp [L],
    uhpHyperbolicDist_comm w a, hdist_eq]
  exact (abs_add_le _ _).trans
    (by linarith [(Complex.abs_im_le_norm _).trans hQw_bound, harg_lt])

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Non-vacuity witness: the constant function `0` is a continuous argument branch of the constant
function `1` on `Set.univ`. -/
theorem exists_isContinuousArgBranch :
    ∃ (g : ℂ → ℂ) (θ : ℂ → ℝ), IsContinuousArgBranch g Set.univ θ :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, isContinuousArgBranch_iff.mpr
    ⟨continuousOn_const, fun _ _ ↦ ⟨one_ne_zero, by simp⟩⟩⟩

/-- Non-tautology witness: the zero function admits no continuous argument branch on `Set.univ`. -/
theorem exists_not_isContinuousArgBranch :
    ∃ (g : ℂ → ℂ) (θ : ℂ → ℝ), ¬ IsContinuousArgBranch g Set.univ θ :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun h ↦ (h.2 0 (mem_univ 0)).1 rfl⟩

/-- Non-vacuity witness for the upper half-plane distortion bounds: the identity map on
`{z : ℂ | 0 < z.im}` has boundary distance `z.im` at every `z` with `0 < z.im`. -/
theorem conformalBoundaryDist_id_uhp {z : ℂ} (hz : 0 < z.im) :
    conformalBoundaryDist id {u : ℂ | 0 < u.im} z = z.im := by
  rw [conformalBoundaryDist_def, Set.image_id, id_eq]
  have hcompl_ne : ({u : ℂ | 0 < u.im}ᶜ : Set ℂ).Nonempty := ⟨0, by simp⟩
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem (y := (z.re : ℂ)) (by simp)).trans_eq ?_
    rw [dist_eq_norm, show z - (z.re : ℂ) = (z.im : ℂ) * I by apply Complex.ext <;> simp,
      norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hz.le]
  · rw [Metric.le_infDist hcompl_ne]
    intro w hw
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hw
    exact (show z.im ≤ (z - w).im by simp only [sub_im]; linarith).trans
      ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq (dist_eq_norm z w).symm))

end Complex
end
