/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert
public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Cayley Transform and Compatibility Carrier for $H^2(\mathbb{C}_+)$

This module constructs the Cayley boundary change of variables, the unitary isomorphism
`Hardy.cayleyL2Equiv : L^2(\mathbb{T}, m) \simeq_{\ell_i} L^2(\mathbb{R}, \mathrm{d}y)`, and
the compatibility carrier `Hardy.HalfPlaneHardy` ($\subseteq L^2(\mathbb{R}, \mathrm{d}y)$)
factored via `Hardy.halfPlaneHardyEquiv` onto the canonical half-plane Hardy Hilbert space
`Complex.HalfPlaneHardySpace` (defined in
`PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert`).

**Deprecation notice:** `Hardy.halfPlaneHardySubmodule`, `Hardy.HalfPlaneHardy`, and
`Hardy.cayleyHardyEquiv` are compatibility wrappers onto `Complex.HalfPlaneHardySpace` and
`Complex.HalfPlaneHardySpace.cayleyEquiv`. New developments should use `Complex.HalfPlaneHardySpace`
directly.

## Main declarations

- Cayley maps and boundary change of variables:
  `Hardy.cayleyDiskToHalfPlane`, `Hardy.cayleyHalfPlaneToDisk`,
  `Hardy.cayleyRealToCircle`, `Hardy.cayleyBoundaryToReal`,
  `Hardy.ae_ne_half_haarAddCircle`,
  `Hardy.measurableEmbedding_cayleyRealToCircle`,
  `Hardy.lintegral_haarAddCircle_eq_lintegral_cayleyRealToCircle`,
  `Hardy.ae_comp_cayleyRealToCircle_iff`, `Hardy.ae_comp_cayleyBoundaryToReal_iff`.
- Unitary $L^2$ isomorphism:
  `Hardy.cayleyL2Equiv`, `Hardy.cayleyL2Equiv_ae`, `Hardy.cayleyL2Equiv_symm_ae`.
- Half-plane Hardy compatibility carrier & analytic extension:
  `Hardy.halfPlaneHardySubmodule`, `Hardy.HalfPlaneHardy`, `Hardy.halfPlaneHardyEquiv`,
  `Hardy.isClosed_halfPlaneHardySubmodule`, `Hardy.cayleyHardyEquiv`,
  `Hardy.HalfPlaneHardy.halfPlaneFunction`,
  `Hardy.HalfPlaneHardy.halfPlaneFunction_eq_halfPlaneHardySpace`,
  `Hardy.HalfPlaneHardy.analyticOnNhd_halfPlaneFunction`,
  `Hardy.HalfPlaneHardy.differentiableOn_halfPlaneFunction`,
  `Hardy.HalfPlaneHardy.eqOn_halfPlaneFunction_zero_iff`,
  `Hardy.HalfPlaneHardy.norm_halfPlaneFunction_le`,
  `Hardy.HalfPlaneHardy.ae_eq_of_tendsto_halfPlaneFunction`.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace Real

open TauCeti

namespace Hardy

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma cont_toC : Continuous toC :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

/-! ### Cayley Transform Maps and Domain Geometry -/

section CayleyMaps

/-- The involutive Cayley map $z \mapsto (1 - z) / (1 + z)$ from the open unit disc
$\mathbb{D}$ onto the open right half-plane $\mathbb{C}_+$. -/
def cayleyDiskToHalfPlane (z : ℂ) : ℂ := (1 - z) / (1 + z)

/-- The involutive Cayley map $s \mapsto (1 - s) / (1 + s)$ from the open right half-plane
$\mathbb{C}_+$ onto the open unit disc $\mathbb{D}$. -/
def cayleyHalfPlaneToDisk (s : ℂ) : ℂ := (1 - s) / (1 + s)

/-- Explicit formula for `Hardy.cayleyDiskToHalfPlane`. -/
theorem cayleyDiskToHalfPlane_def (z : ℂ) : cayleyDiskToHalfPlane z = (1 - z) / (1 + z) := by rfl

/-- Explicit formula for `Hardy.cayleyHalfPlaneToDisk`. -/
theorem cayleyHalfPlaneToDisk_def (s : ℂ) : cayleyHalfPlaneToDisk s = (1 - s) / (1 + s) := by rfl

/-- Every point of the open unit disc satisfies $1 + z \ne 0$. -/
theorem one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := fun h ↦ by
  have hz' : z = -1 := eq_neg_of_add_eq_zero_right h
  rw [hz', norm_neg, norm_one] at hz; exact lt_irrefl 1 hz

/-- Every point of the closed right half-plane satisfies $1 + s \ne 0$. -/
theorem one_add_ne_zero_of_re_nonneg {s : ℂ} (hs : 0 ≤ s.re) : 1 + s ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre; linarith

/-- On the open right half-plane, $1 + s \ne 0$. -/
theorem one_add_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : 1 + s ≠ 0 :=
  one_add_ne_zero_of_re_nonneg hs.le

/-- On the imaginary axis, $1 + i y \ne 0$ for every $y \in \mathbb{R}$. -/
theorem one_add_I_mul_ne_zero (y : ℝ) : (1 : ℂ) + Complex.I * (y : ℂ) ≠ 0 :=
  one_add_ne_zero_of_re_nonneg (by simp)

/-- Adding $1$ to `cayleyDiskToHalfPlane z` simplifies to $2 / (1 + z)$. -/
theorem one_add_cayleyDiskToHalfPlane {z : ℂ} (hz : 1 + z ≠ 0) :
    1 + cayleyDiskToHalfPlane z = 2 / (1 + z) := by
  rw [cayleyDiskToHalfPlane_def]; field_simp [hz]; ring

/-- Adding $1$ to `cayleyHalfPlaneToDisk s` simplifies to $2 / (1 + s)$. -/
theorem one_add_cayleyHalfPlaneToDisk {s : ℂ} (hs : 1 + s ≠ 0) :
    1 + cayleyHalfPlaneToDisk s = 2 / (1 + s) := by
  rw [cayleyHalfPlaneToDisk_def]; field_simp [hs]; ring

/-- The Cayley transform is left-involutive wherever $1 + z \ne 0$. -/
@[simp] theorem cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane {z : ℂ} (hz : 1 + z ≠ 0) :
    cayleyHalfPlaneToDisk (cayleyDiskToHalfPlane z) = z := by
  rw [cayleyHalfPlaneToDisk_def, cayleyDiskToHalfPlane_def]; field_simp [hz]; ring

/-- The Cayley transform is right-involutive wherever $1 + s \ne 0$. -/
@[simp] theorem cayleyDiskToHalfPlane_cayleyHalfPlaneToDisk {s : ℂ} (hs : 1 + s ≠ 0) :
    cayleyDiskToHalfPlane (cayleyHalfPlaneToDisk s) = s :=
  cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane hs

/-- Complex conjugation commutes with `cayleyDiskToHalfPlane`. -/
@[simp] theorem cayleyDiskToHalfPlane_conj (z : ℂ) :
    cayleyDiskToHalfPlane (starRingEnd ℂ z) = starRingEnd ℂ (cayleyDiskToHalfPlane z) := by
  simp [cayleyDiskToHalfPlane_def]

/-- Complex conjugation commutes with `cayleyHalfPlaneToDisk`. -/
@[simp] theorem cayleyHalfPlaneToDisk_conj (s : ℂ) :
    cayleyHalfPlaneToDisk (starRingEnd ℂ s) = starRingEnd ℂ (cayleyHalfPlaneToDisk s) := by
  simp [cayleyHalfPlaneToDisk_def]

/-- Real part formula for `cayleyDiskToHalfPlane z`. -/
theorem re_cayleyDiskToHalfPlane (z : ℂ) :
    (cayleyDiskToHalfPlane z).re = (1 - ‖z‖ ^ 2) / Complex.normSq (1 + z) := by
  rw [cayleyDiskToHalfPlane_def, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re,
    div_eq_mul_inv,
    show ((1 - z) * starRingEnd ℂ (1 + z)).re = 1 - ‖z‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]; ring]
  simp

/-- `cayleyDiskToHalfPlane` maps the open unit disc into the open right half-plane. -/
theorem cayleyDiskToHalfPlane_mem_openRightHalfPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cayleyDiskToHalfPlane z ∈ Complex.openRightHalfPlane := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hne : 1 + z ≠ 0 := one_add_ne_zero_of_norm_lt_one hz1
  rw [Complex.mem_openRightHalfPlane_iff, re_cayleyDiskToHalfPlane]
  exact div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.mpr hne)

/-- Disc defect identity $1 - \|(1 - s)/(1 + s)\|^2 = 4 \mathrm{Re}\,s / \|1 + s\|^2$. -/
theorem one_sub_norm_sq_cayleyHalfPlaneToDisk {s : ℂ} (hs : 1 + s ≠ 0) :
    1 - ‖cayleyHalfPlaneToDisk s‖ ^ 2 = 4 * s.re / ‖1 + s‖ ^ 2 := by
  rw [cayleyHalfPlaneToDisk_def, norm_div, div_pow]
  have hpos : ‖1 + s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)
  have hdiff : ‖1 + s‖ ^ 2 - ‖1 - s‖ ^ 2 = 4 * s.re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  field_simp [hpos]; linarith

/-- `cayleyHalfPlaneToDisk` maps the open right half-plane into the open unit disc. -/
theorem cayleyHalfPlaneToDisk_mem_ball {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    cayleyHalfPlaneToDisk s ∈ Metric.ball (0 : ℂ) 1 := by
  have hs' : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
  have hne : 1 + s ≠ 0 := one_add_ne_zero_of_re_pos hs'
  have hdef : 0 < 1 - ‖cayleyHalfPlaneToDisk s‖ ^ 2 := by
    rw [one_sub_norm_sq_cayleyHalfPlaneToDisk hne]
    exact div_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  rw [mem_ball_zero_iff]; nlinarith [norm_nonneg (cayleyHalfPlaneToDisk s)]

/-- On the open right half-plane, `cayleyHalfPlaneToDisk` has norm strictly less than $1$. -/
theorem norm_cayleyHalfPlaneToDisk_lt_one {s : ℂ} (hs : 0 < s.re) :
    ‖cayleyHalfPlaneToDisk s‖ < 1 :=
  mem_ball_zero_iff.mp (cayleyHalfPlaneToDisk_mem_ball (Complex.mem_openRightHalfPlane_iff.mpr hs))

/-- On the imaginary axis, `cayleyHalfPlaneToDisk (i * y)` has modulus $1$. -/
theorem norm_cayleyHalfPlaneToDisk_I_mul (y : ℝ) :
    ‖cayleyHalfPlaneToDisk (Complex.I * (y : ℂ))‖ = 1 := by
  have hsq : 1 - ‖cayleyHalfPlaneToDisk (Complex.I * (y : ℂ))‖ ^ 2 = 0 := by
    rw [one_sub_norm_sq_cayleyHalfPlaneToDisk (one_add_I_mul_ne_zero y)]; simp
  nlinarith [norm_nonneg (cayleyHalfPlaneToDisk (Complex.I * (y : ℂ)))]

/-- `cayleyDiskToHalfPlane` is a bijection from `Metric.ball 0 1` onto
`Complex.openRightHalfPlane`. -/
theorem bijOn_cayleyDiskToHalfPlane :
    Set.BijOn cayleyDiskToHalfPlane (Metric.ball (0 : ℂ) 1) Complex.openRightHalfPlane := by
  refine ⟨fun _ hz ↦ cayleyDiskToHalfPlane_mem_openRightHalfPlane hz,
    fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun s hs ↦ ?_⟩
  · rw [← cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane
      (one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz₁)),
      ← cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane
      (one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz₂)), heq]
  · exact ⟨cayleyHalfPlaneToDisk s, cayleyHalfPlaneToDisk_mem_ball hs,
      cayleyDiskToHalfPlane_cayleyHalfPlaneToDisk
        (one_add_ne_zero_of_re_pos (Complex.mem_openRightHalfPlane_iff.mp hs))⟩

/-- `cayleyHalfPlaneToDisk` is a bijection from `Complex.openRightHalfPlane` onto
`Metric.ball 0 1`. -/
theorem bijOn_cayleyHalfPlaneToDisk :
    Set.BijOn cayleyHalfPlaneToDisk Complex.openRightHalfPlane (Metric.ball (0 : ℂ) 1) := by
  refine ⟨fun _ hs ↦ cayleyHalfPlaneToDisk_mem_ball hs,
    fun s₁ hs₁ s₂ hs₂ heq ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← cayleyDiskToHalfPlane_cayleyHalfPlaneToDisk
      (one_add_ne_zero_of_re_pos (Complex.mem_openRightHalfPlane_iff.mp hs₁)),
      ← cayleyDiskToHalfPlane_cayleyHalfPlaneToDisk
      (one_add_ne_zero_of_re_pos (Complex.mem_openRightHalfPlane_iff.mp hs₂)), heq]
  · exact ⟨cayleyDiskToHalfPlane z, cayleyDiskToHalfPlane_mem_openRightHalfPlane hz,
      cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane
        (one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz))⟩

/-- `cayleyDiskToHalfPlane` is holomorphic on the open unit disc. -/
theorem differentiableOn_cayleyDiskToHalfPlane :
    DifferentiableOn ℂ cayleyDiskToHalfPlane (Metric.ball (0 : ℂ) 1) :=
  ((differentiableOn_const 1).sub differentiableOn_id).div
    ((differentiableOn_const 1).add differentiableOn_id) fun _ hz ↦
      one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz)

/-- `cayleyHalfPlaneToDisk` is holomorphic on the open right half-plane. -/
theorem differentiableOn_cayleyHalfPlaneToDisk :
    DifferentiableOn ℂ cayleyHalfPlaneToDisk Complex.openRightHalfPlane :=
  ((differentiableOn_const 1).sub differentiableOn_id).div
    ((differentiableOn_const 1).add differentiableOn_id) fun _ hs ↦
      one_add_ne_zero_of_re_pos (Complex.mem_openRightHalfPlane_iff.mp hs)

/-- `cayleyHalfPlaneToDisk` is analytic on the open right half-plane. -/
theorem analyticOnNhd_cayleyHalfPlaneToDisk :
    AnalyticOnNhd ℂ cayleyHalfPlaneToDisk Complex.openRightHalfPlane :=
  differentiableOn_cayleyHalfPlaneToDisk.analyticOnNhd Complex.isOpen_openRightHalfPlane

end CayleyMaps

/-! ### Boundary Cayley Maps and Measure Change of Variables -/

section BoundaryMaps

/-- The Cayley boundary map $\mathbb{R} \to \mathbb{T}$ sending $y \in \mathbb{R}$ to
$-\arctan(y)/\pi \pmod 1$, so that $e^{2\pi i \psi(y)} = (1 - i y)/(1 + i y)$. -/
def cayleyRealToCircle (y : ℝ) : UnitAddCircle :=
  ((-(Real.arctan y / Real.pi) : ℝ) : UnitAddCircle)

/-- The inverse Cayley boundary map $\mathbb{T} \to \mathbb{R}$ sending $t \in (-1/2, 1/2]$ to
$-\tan(\pi t)$, so that $(1 - e^{2\pi i t})/(1 + e^{2\pi i t}) = i y$ for $t \ne 1/2$. -/
def cayleyBoundaryToReal (t : UnitAddCircle) : ℝ :=
  -Real.tan (Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) t : ℝ))

/-- Explicit formula for `Hardy.cayleyRealToCircle`. -/
theorem cayleyRealToCircle_def (y : ℝ) :
    cayleyRealToCircle y = ((-(Real.arctan y / Real.pi) : ℝ) : UnitAddCircle) := by rfl

/-- Explicit formula for `Hardy.cayleyBoundaryToReal`. -/
theorem cayleyBoundaryToReal_def (t : UnitAddCircle) :
    cayleyBoundaryToReal t = -Real.tan (Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) t : ℝ)) :=
  by rfl

private lemma neg_arctan_div_pi_mem_Ioo (y : ℝ) :
    -(Real.arctan y / Real.pi) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan y
  have h2 := Real.arctan_lt_pi_div_two y
  exact ⟨by have : Real.arctan y / Real.pi < 1 / 2 := (div_lt_iff₀ hpi).mpr (by linarith)
            linarith,
         by have : -(1 / 2 : ℝ) < Real.arctan y / Real.pi := (lt_div_iff₀ hpi).mpr (by linarith)
            linarith⟩

private lemma neg_arctan_div_pi_mem_Ioc (y : ℝ) :
    -(Real.arctan y / Real.pi) ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
  let h := neg_arctan_div_pi_mem_Ioo y; ⟨h.1, by linarith [h.2]⟩

/-- `cayleyRealToCircle` is continuous. -/
theorem continuous_cayleyRealToCircle : Continuous cayleyRealToCircle :=
  Continuous.comp continuous_quotient_mk'
    (continuous_neg.comp (Real.continuous_arctan.div_const Real.pi))

/-- `cayleyRealToCircle` is measurable. -/
theorem measurable_cayleyRealToCircle : Measurable cayleyRealToCircle :=
  continuous_cayleyRealToCircle.measurable

/-- `cayleyBoundaryToReal` is measurable. -/
theorem measurable_cayleyBoundaryToReal : Measurable cayleyBoundaryToReal := by
  have htan : Measurable Real.tan := by
    rw [show Real.tan = fun x ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  exact (htan.comp (measurable_const.mul (measurable_subtypeVal.comp
    (AddCircle.measurableEquivIoc (T := 1) (-1 / 2)).measurable))).neg

/-- `cayleyBoundaryToReal` is a left inverse to `cayleyRealToCircle` on all of $\mathbb{R}$. -/
@[simp]
theorem cayleyBoundaryToReal_cayleyRealToCircle (y : ℝ) :
    cayleyBoundaryToReal (cayleyRealToCircle y) = y := by
  rw [cayleyBoundaryToReal_def, cayleyRealToCircle_def,
    AddCircle.equivIoc_coe_eq (neg_arctan_div_pi_mem_Ioc y)]
  simp only [mul_neg, mul_div_cancel₀ _ Real.pi_ne_zero, Real.tan_neg, neg_neg, Real.tan_arctan]

/-- `cayleyRealToCircle` is injective. -/
theorem injective_cayleyRealToCircle : Function.Injective cayleyRealToCircle :=
  Function.LeftInverse.injective cayleyBoundaryToReal_cayleyRealToCircle

/-- `cayleyRealToCircle` is a left inverse to `cayleyBoundaryToReal` away from $t = 1/2$. -/
theorem cayleyRealToCircle_cayleyBoundaryToReal {t : UnitAddCircle}
    (ht : t ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    cayleyRealToCircle (cayleyBoundaryToReal t) = t := by
  set x := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) t : ℝ)
  have hx : x ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) t).property
  have hx_coe : (x : UnitAddCircle) = t := AddCircle.coe_equivIoc
  have hx_lt : x < 1 / 2 := by
    by_contra hge
    exact ht (hx_coe.symm.trans (congrArg ((↑) : ℝ → UnitAddCircle) (by linarith [hx.2])))
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [cayleyRealToCircle_def, cayleyBoundaryToReal_def]
  change ((-(Real.arctan (-Real.tan (Real.pi * x)) / Real.pi) : ℝ) : UnitAddCircle) = t
  rw [Real.arctan_neg, neg_div, neg_neg,
    Real.arctan_tan (by nlinarith [hx.1]) (by nlinarith),
    mul_div_cancel_left₀ _ Real.pi_ne_zero, hx_coe]

/-- On the circle, `toCircle (cayleyRealToCircle y) = (1 - i y) / (1 + i y)`. -/
theorem toCircle_cayleyRealToCircle (y : ℝ) :
    (AddCircle.toCircle (cayleyRealToCircle y) : ℂ) =
      cayleyHalfPlaneToDisk (Complex.I * (y : ℂ)) := by
  set θ : ℝ := -Real.arctan y
  have hcos_pos : 0 < Real.cos θ := by
    rw [Real.cos_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hsin : (Real.sin θ : ℂ) = -(y : ℂ) * (Real.cos θ : ℂ) := by
    have htan : Real.sin θ / Real.cos θ = -y := by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_neg, Real.tan_arctan]
    exact_mod_cast (div_eq_iff hcos_pos.ne').mp htan
  have hexp : Complex.exp ((2 * Real.pi * (-(Real.arctan y / Real.pi)) : ℝ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1
    rw [show (2 * Real.pi * (-(Real.arctan y / Real.pi)) : ℝ) = θ + θ by
      dsimp only [θ]; field_simp [Real.pi_ne_zero]; ring, Complex.ofReal_add, add_mul]
  have hdenom : Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I ≠ 0 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin,
      show (Real.cos θ : ℂ) - (-(y : ℂ) * (Real.cos θ : ℂ)) * Complex.I =
        (Real.cos θ : ℂ) * (1 + Complex.I * (y : ℂ)) by ring]
    exact mul_ne_zero hcos_ne (one_add_I_mul_ne_zero y)
  rw [cayleyRealToCircle_def, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    div_one, hexp, Complex.exp_mul_I, cayleyHalfPlaneToDisk_def]
  have hsq : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) *
      (Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I) = 1 := by
    calc _ = Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 := by
            ring_nf; rw [Complex.I_sq]; ring
      _ = 1 := Complex.cos_sq_add_sin_sq (θ : ℂ)
  rw [show (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) *
      (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) =
      (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) /
      (Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I) from by
        rw [eq_div_iff hdenom, mul_assoc, hsq, mul_one]]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin] at hdenom ⊢
  rw [div_eq_div_iff hdenom (one_add_I_mul_ne_zero y)]
  ring

/-- Applying `cayleyDiskToHalfPlane` to `toCircle (cayleyRealToCircle y)` recovers `I * y`. -/
@[simp]
theorem cayleyDiskToHalfPlane_toCircle_cayleyRealToCircle (y : ℝ) :
    cayleyDiskToHalfPlane (AddCircle.toCircle (cayleyRealToCircle y) : ℂ) =
      Complex.I * (y : ℂ) := by
  rw [toCircle_cayleyRealToCircle,
    cayleyDiskToHalfPlane_cayleyHalfPlaneToDisk (one_add_I_mul_ne_zero y)]

/-- `toCircle t = -1` holds if and only if $t = 1/2$ in `UnitAddCircle`. -/
theorem toCircle_eq_neg_one_iff (t : UnitAddCircle) :
    (AddCircle.toCircle t : ℂ) = -1 ↔ t = ((1 / 2 : ℝ) : UnitAddCircle) := by
  have hhalf : (AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) = -1 := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
      show (2 * Real.pi / 1 * (1 / 2 : ℝ) : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]
  exact ⟨fun ht ↦ (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
    (Circle.ext (by simpa [AddCircle.homeomorphCircle_apply] using ht.trans hhalf.symm)),
    fun h ↦ h ▸ hhalf⟩

/-- `cayleyRealToCircle y` never hits the point $1/2 \in \mathbb{T}$. -/
theorem cayleyRealToCircle_ne_half (y : ℝ) :
    cayleyRealToCircle y ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun h ↦ by
  have h1 := congrArg (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) h
  rw [toCircle_cayleyRealToCircle, (toCircle_eq_neg_one_iff _).mpr rfl] at h1
  have hadd := one_add_cayleyHalfPlaneToDisk (one_add_I_mul_ne_zero y)
  rw [h1, add_neg_cancel] at hadd
  exact div_ne_zero two_ne_zero (one_add_I_mul_ne_zero y) hadd.symm

/-- On the circle away from $t = 1/2$, `1 + toCircle t ≠ 0`. -/
theorem one_add_toCircle_ne_zero {t : UnitAddCircle} (ht : t ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    1 + (AddCircle.toCircle t : ℂ) ≠ 0 := fun h ↦
  ht ((toCircle_eq_neg_one_iff t).mp (eq_neg_of_add_eq_zero_right h))

/-- Away from $t = 1/2$, `cayleyDiskToHalfPlane (toCircle t) = I * cayleyBoundaryToReal t`. -/
theorem cayleyDiskToHalfPlane_toCircle {t : UnitAddCircle}
    (ht : t ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    cayleyDiskToHalfPlane (AddCircle.toCircle t : ℂ) =
      Complex.I * (cayleyBoundaryToReal t : ℂ) := by
  conv_lhs => rw [← cayleyRealToCircle_cayleyBoundaryToReal ht]
  exact cayleyDiskToHalfPlane_toCircle_cayleyRealToCircle (cayleyBoundaryToReal t)

/-- `cayleyRealToCircle` is a measurable embedding of $\mathbb{R}$ into `UnitAddCircle`. -/
theorem measurableEmbedding_cayleyRealToCircle : MeasurableEmbedding cayleyRealToCircle := by
  refine ⟨injective_cayleyRealToCircle, measurable_cayleyRealToCircle, fun s hs ↦ ?_⟩
  have himg : cayleyRealToCircle '' s =
      ({((1 / 2 : ℝ) : UnitAddCircle)} : Set UnitAddCircle)ᶜ ∩ cayleyBoundaryToReal ⁻¹' s := by
    ext t
    simp only [mem_image, mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_preimage]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ⟨cayleyRealToCircle_ne_half y,
        by rwa [cayleyBoundaryToReal_cayleyRealToCircle]⟩,
      fun ⟨ht, hmem⟩ ↦ ⟨cayleyBoundaryToReal t, hmem, cayleyRealToCircle_cayleyBoundaryToReal ht⟩⟩
  rw [himg]
  exact (measurableSet_singleton _).compl.inter (measurable_cayleyBoundaryToReal hs)

/-- The singleton $\{1/2\} \subseteq \mathbb{T}$ has Haar measure zero. -/
theorem haarAddCircle_singleton_half :
    AddCircle.haarAddCircle ({((1 / 2 : ℝ) : UnitAddCircle)} : Set UnitAddCircle) = 0 := by
  change μT _ = 0
  rw [← haar_vol, ← AddCircle.volume_preimage_coe_eq_zero_iff]
  have hpre : (((↑) : ℝ → UnitAddCircle) ⁻¹' {((1 / 2 : ℝ) : UnitAddCircle)}) =
      Set.range (fun n : ℤ ↦ (1 / 2 : ℝ) + (n : ℝ)) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_range, QuotientAddGroup.eq,
      AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩,
      fun ⟨n, h⟩ ↦ ⟨-n, by push_cast; linarith⟩⟩
  rw [hpre]
  exact (Set.countable_range _).measure_zero volume

/-- Almost every point $t \in \mathbb{T}$ satisfies $t \ne 1/2$. -/
theorem ae_ne_half_haarAddCircle :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle, t ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [ae_iff]; simp

/-- **Cayley change-of-variables formula for Lebesgue integrals.** Integrating any nonnegative
extended-real function over `UnitAddCircle` against normalized Haar measure equals integrating its
pullback along `cayleyRealToCircle` against $(\pi(1 + y^2))^{-1}\,\mathrm{d}y$. -/
theorem lintegral_haarAddCircle_eq_lintegral_cayleyRealToCircle (H : UnitAddCircle → ℝ≥0∞) :
    ∫⁻ t : UnitAddCircle, H t ∂AddCircle.haarAddCircle =
      ∫⁻ y : ℝ, ENNReal.ofReal ((Real.pi * (1 + y ^ 2))⁻¹) * H (cayleyRealToCircle y) := by
  let φ : ℝ → ℝ := fun y ↦ -(Real.arctan y / Real.pi)
  have hφ_image : φ '' Set.univ = Ioo (-1 / 2 : ℝ) (1 / 2) := by
    ext x; simp only [mem_image, mem_univ, true_and, mem_Ioo]
    refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ neg_arctan_div_pi_mem_Ioo y, fun ⟨h1, h2⟩ ↦
      ⟨-Real.tan (Real.pi * x), ?_⟩⟩
    dsimp only [φ]; have hpi := Real.pi_pos
    rw [Real.arctan_neg, neg_div, neg_neg,
      Real.arctan_tan (by nlinarith) (by nlinarith), mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have hφ_inj : InjOn φ Set.univ := fun y₁ _ y₂ _ h ↦
    Real.arctan_strictMono.injective ((div_left_inj₀ Real.pi_ne_zero).mp (neg_inj.mp h))
  have hφ_deriv : ∀ y ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt φ (-(Real.pi * (1 + y ^ 2))⁻¹) Set.univ y := fun y _ ↦ by
    have h1 := ((Real.hasDerivAt_arctan y).div_const Real.pi).neg
    rw [show -((1 / (1 + y ^ 2)) / Real.pi) = -(Real.pi * (1 + y ^ 2))⁻¹ by
      field_simp [Real.pi_ne_zero]] at h1
    exact h1.hasDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    MeasurableSet.univ hφ_deriv hφ_inj (fun x : ℝ ↦ H (x : UnitAddCircle))
  rw [hφ_image, Measure.restrict_univ] at hcov
  have hIoc : Ioo (-1 / 2 : ℝ) (1 / 2) =ᵐ[volume] Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num]; exact Ioo_ae_eq_Ioc
  change ∫⁻ t : UnitAddCircle, H t ∂μT = _
  rw [← haar_vol, ← UnitAddCircle.lintegral_preimage (-1 / 2) H,
    ← MeasureTheory.setLIntegral_congr hIoc, hcov]
  refine lintegral_congr fun y ↦ ?_
  rw [abs_neg, abs_of_pos (inv_pos.mpr (by positivity))]; rfl

private theorem map_withDensity_cayleyRealToCircle :
    (volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal ((Real.pi * (1 + y ^ 2))⁻¹))).map
      cayleyRealToCircle = μT := by
  ext A hA
  rw [Measure.map_apply measurable_cayleyRealToCircle hA,
    withDensity_apply _ (measurable_cayleyRealToCircle hA),
    ← lintegral_indicator (measurable_cayleyRealToCircle hA),
    ← lintegral_indicator_one hA,
    lintegral_haarAddCircle_eq_lintegral_cayleyRealToCircle (A.indicator 1)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : cayleyRealToCircle y ∈ A <;> simp [hy]

/-- A property holds almost everywhere on $\mathbb{R}$ after pulling back along
`cayleyRealToCircle` if and only if it holds almost everywhere on `UnitAddCircle`. -/
theorem ae_comp_cayleyRealToCircle_iff {P : UnitAddCircle → Prop} :
    (∀ᵐ y : ℝ ∂volume, P (cayleyRealToCircle y)) ↔
      ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle, P t := by
  let w : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((Real.pi * (1 + y ^ 2))⁻¹)
  have hw_meas : Measurable w :=
    ENNReal.continuous_ofReal.measurable.comp
      ((measurable_const.mul (measurable_const.add (measurable_id.pow_const 2))).inv)
  have hw_ne : ∀ y : ℝ, w y ≠ 0 := fun y ↦
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))).ne'
  constructor
  · intro h
    set M := toMeasurable (volume : Measure ℝ) {y : ℝ | ¬ P (cayleyRealToCircle y)}
    have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
    have hM_null : volume M = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
    have hsub : {t : UnitAddCircle | ¬ P t} ⊆
        cayleyRealToCircle '' M ∪ {((1 / 2 : ℝ) : UnitAddCircle)} := fun t ht ↦ by
      by_cases hhalf : t = ((1 / 2 : ℝ) : UnitAddCircle)
      · exact Or.inr hhalf
      · exact Or.inl ⟨cayleyBoundaryToReal t, subset_toMeasurable _ _
          (by simpa [cayleyRealToCircle_cayleyBoundaryToReal hhalf] using ht),
          cayleyRealToCircle_cayleyBoundaryToReal hhalf⟩
    rw [ae_iff]
    refine measure_mono_null hsub (measure_union_null ?_ haarAddCircle_singleton_half)
    change μT (cayleyRealToCircle '' M) = 0
    rw [← map_withDensity_cayleyRealToCircle,
      Measure.map_apply measurable_cayleyRealToCircle
        (measurableEmbedding_cayleyRealToCircle.measurableSet_image.mpr hM_meas),
      preimage_image_eq M injective_cayleyRealToCircle,
      withDensity_apply _ hM_meas, setLIntegral_measure_zero M w hM_null]
  · intro h
    set N := toMeasurable μT {t : UnitAddCircle | ¬ P t}
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN_null : μT N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
    have hw_null : (volume.withDensity w) (cayleyRealToCircle ⁻¹' N) = 0 := by
      rw [← Measure.map_apply measurable_cayleyRealToCircle hN_meas,
        map_withDensity_cayleyRealToCircle, hN_null]
    have hw_ae : ∀ᵐ y ∂(volume.withDensity w), y ∉ cayleyRealToCircle ⁻¹' N := by
      rw [ae_iff]; simp only [not_not]; exact hw_null
    rw [ae_withDensity_iff hw_meas] at hw_ae
    filter_upwards [hw_ae] with y hy
    by_contra hnp
    exact hy (hw_ne y) (subset_toMeasurable μT {t | ¬ P t} hnp)

/-- A property holds almost everywhere on `UnitAddCircle` after pulling back along
`cayleyBoundaryToReal` if and only if it holds almost everywhere on $\mathbb{R}$. -/
theorem ae_comp_cayleyBoundaryToReal_iff {Q : ℝ → Prop} :
    (∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle, Q (cayleyBoundaryToReal t)) ↔
      ∀ᵐ y : ℝ ∂volume, Q y := by
  rw [← ae_comp_cayleyRealToCircle_iff]
  simp only [cayleyBoundaryToReal_cayleyRealToCircle]

end BoundaryMaps

/-! ### Unitary $L^2$ Cayley Isomorphism -/

section CayleyL2

private def cayleyL2FwdFn (h : UnitAddCircle → ℂ) (y : ℝ) : ℂ :=
  (1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))) * h (cayleyRealToCircle y)

private def cayleyL2InvFn (g : ℝ → ℂ) (t : UnitAddCircle) : ℂ :=
  ((2 * (Real.sqrt Real.pi : ℂ)) / (1 + toC t)) * g (cayleyBoundaryToReal t)

private lemma norm_sq_cayleyWeight (y : ℝ) :
    ‖(1 : ℂ) / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))‖ ^ 2 =
      (Real.pi * (1 + y ^ 2))⁻¹ := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, one_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, one_div]
  have hnorm : ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = 1 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hnorm]

private lemma aestronglyMeasurable_comp_cayleyRealToCircle {h : UnitAddCircle → ℂ}
    (hh : AEStronglyMeasurable h μT) :
    AEStronglyMeasurable (fun y : ℝ ↦ h (cayleyRealToCircle y)) (volume : Measure ℝ) :=
  let ⟨h₀, hh₀, hheq⟩ := hh
  ⟨fun y ↦ h₀ (cayleyRealToCircle y),
    hh₀.comp_measurable measurable_cayleyRealToCircle,
    ae_comp_cayleyRealToCircle_iff.mpr hheq⟩

private lemma aestronglyMeasurable_comp_cayleyBoundaryToReal {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume : Measure ℝ)) :
    AEStronglyMeasurable (fun t : UnitAddCircle ↦ g (cayleyBoundaryToReal t)) μT :=
  let ⟨g₀, hg₀, hgeq⟩ := hg
  ⟨fun t ↦ g₀ (cayleyBoundaryToReal t),
    hg₀.comp_measurable measurable_cayleyBoundaryToReal,
    ae_comp_cayleyBoundaryToReal_iff.mpr hgeq⟩

private lemma aestronglyMeasurable_cayleyL2FwdFn {h : UnitAddCircle → ℂ}
    (hh : AEStronglyMeasurable h μT) :
    AEStronglyMeasurable (cayleyL2FwdFn h) (volume : Measure ℝ) := by
  have hwt : Continuous fun y : ℝ ↦
      (1 : ℂ) / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ))) :=
    continuous_const.div
      (continuous_const.mul (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
      fun y ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
        (one_add_I_mul_ne_zero y)
  exact hwt.aestronglyMeasurable.mul (aestronglyMeasurable_comp_cayleyRealToCircle hh)

private lemma eLpNorm_cayleyL2FwdFn {h : UnitAddCircle → ℂ} (hh : AEStronglyMeasurable h μT) :
    eLpNorm (cayleyL2FwdFn h) 2 (volume : Measure ℝ) = eLpNorm h 2 μT := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (aestronglyMeasurable_cayleyL2FwdFn hh),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh]
  congr 1
  rw [lintegral_haarAddCircle_eq_lintegral_cayleyRealToCircle]
  refine lintegral_congr fun y ↦ ?_
  simp only [cayleyL2FwdFn, ENNReal.toReal_ofNat, eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  congr 1
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_cayleyWeight]

private lemma memLp_cayleyL2FwdFn (h : L2T) :
    MemLp (cayleyL2FwdFn h) 2 (volume : Measure ℝ) := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_cayleyL2FwdFn (Lp.aestronglyMeasurable h)]
  exact Lp.eLpNorm_lt_top h

private lemma cayleyL2FwdFn_cayleyL2InvFn (g : ℝ → ℂ) (y : ℝ) :
    cayleyL2FwdFn (cayleyL2InvFn g) y = g y := by
  dsimp only [cayleyL2FwdFn, cayleyL2InvFn, toC]
  rw [cayleyBoundaryToReal_cayleyRealToCircle, toCircle_cayleyRealToCircle,
    one_add_cayleyHalfPlaneToDisk (one_add_I_mul_ne_zero y)]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hiy := one_add_I_mul_ne_zero y
  field_simp [hpi, hiy]

private lemma cayleyL2InvFn_cayleyL2FwdFn (h : UnitAddCircle → ℂ) {t : UnitAddCircle}
    (ht : t ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    cayleyL2InvFn (cayleyL2FwdFn h) t = h t := by
  dsimp only [cayleyL2InvFn, cayleyL2FwdFn, toC]
  rw [cayleyRealToCircle_cayleyBoundaryToReal ht]
  have hto : (AddCircle.toCircle t : ℂ) =
      cayleyHalfPlaneToDisk (Complex.I * (cayleyBoundaryToReal t : ℂ)) := by
    conv_lhs => rw [← cayleyRealToCircle_cayleyBoundaryToReal ht]
    exact toCircle_cayleyRealToCircle (cayleyBoundaryToReal t)
  rw [hto, one_add_cayleyHalfPlaneToDisk (one_add_I_mul_ne_zero _)]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hiy := one_add_I_mul_ne_zero (cayleyBoundaryToReal t)
  field_simp [hpi, hiy]

private lemma memLp_cayleyL2InvFn (g : L2R) : MemLp (cayleyL2InvFn g) 2 μT := by
  have hwt : Measurable fun t : UnitAddCircle ↦ (2 * (Real.sqrt Real.pi : ℂ)) / (1 + toC t) :=
    measurable_const.div (measurable_const.add cont_toC.measurable)
  have hmeas : AEStronglyMeasurable (cayleyL2InvFn g) μT :=
    hwt.aestronglyMeasurable.mul
      (aestronglyMeasurable_comp_cayleyBoundaryToReal (Lp.aestronglyMeasurable g))
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, ← eLpNorm_cayleyL2FwdFn hmeas,
    show cayleyL2FwdFn (cayleyL2InvFn g) = (g : ℝ → ℂ) from funext (cayleyL2FwdFn_cayleyL2InvFn g)]
  exact Lp.eLpNorm_lt_top g

private def cayleyL2Fwd (h : L2T) : L2R := (memLp_cayleyL2FwdFn h).toLp (cayleyL2FwdFn h)

private def cayleyL2Inv (g : L2R) : L2T := (memLp_cayleyL2InvFn g).toLp (cayleyL2InvFn g)

private lemma cayleyL2Fwd_ae (h : L2T) : (cayleyL2Fwd h : ℝ → ℂ) =ᵐ[volume] cayleyL2FwdFn h :=
  (memLp_cayleyL2FwdFn h).coeFn_toLp

private lemma cayleyL2Inv_ae (g : L2R) :
    (cayleyL2Inv g : UnitAddCircle → ℂ) =ᵐ[μT] cayleyL2InvFn g :=
  (memLp_cayleyL2InvFn g).coeFn_toLp

/-- The explicit unitary Cayley isomorphism
$V : L^2(\mathbb{T}, m) \simeq_{\ell_i} L^2(\mathbb{R}, \mathrm{d}y)$ given almost everywhere by
$(V h)(y) = \frac{1}{\sqrt{\pi}(1 + i y)} h\left(\frac{1 - i y}{1 + i y}\right)$ and inverse
$(V^{-1} g)(e^{2\pi i t}) = \frac{2\sqrt{\pi}}{1 + e^{2\pi i t}} g(-\tan(\pi t))$. -/
def cayleyL2Equiv :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun := cayleyL2Fwd
  invFun := cayleyL2Inv
  map_add' h₁ h₂ := by
    apply Lp.ext
    filter_upwards [cayleyL2Fwd_ae (h₁ + h₂), Lp.coeFn_add (cayleyL2Fwd h₁) (cayleyL2Fwd h₂),
      cayleyL2Fwd_ae h₁, cayleyL2Fwd_ae h₂,
      ae_comp_cayleyRealToCircle_iff.mpr (Lp.coeFn_add h₁ h₂)] with y h12 hadd h1 h2 hc
    simp only [h12, hadd, Pi.add_apply, h1, h2, cayleyL2FwdFn, hc, mul_add]
  map_smul' c h := by
    apply Lp.ext
    filter_upwards [cayleyL2Fwd_ae (c • h), Lp.coeFn_smul c (cayleyL2Fwd h), cayleyL2Fwd_ae h,
      ae_comp_cayleyRealToCircle_iff.mpr (Lp.coeFn_smul c h)] with y hch hsm hh hc
    simp only [hch, hsm, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hh, cayleyL2FwdFn, hc]; ring
  left_inv h := by
    apply Lp.ext
    filter_upwards [cayleyL2Inv_ae (cayleyL2Fwd h),
      ae_comp_cayleyBoundaryToReal_iff.mpr (cayleyL2Fwd_ae h),
      ae_ne_half_haarAddCircle] with t ht hfwd hne
    rw [ht, cayleyL2InvFn, hfwd]; exact cayleyL2InvFn_cayleyL2FwdFn h hne
  right_inv g := by
    apply Lp.ext
    filter_upwards [cayleyL2Fwd_ae (cayleyL2Inv g),
      ae_comp_cayleyRealToCircle_iff.mpr (cayleyL2Inv_ae g)] with y hy hinv
    rw [hy, cayleyL2FwdFn, hinv]; exact cayleyL2FwdFn_cayleyL2InvFn g y
  norm_map' h := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    exact (eLpNorm_congr_ae (cayleyL2Fwd_ae h)).trans
      (eLpNorm_cayleyL2FwdFn (Lp.aestronglyMeasurable h))

/-- Almost-everywhere boundary formula for the forward Cayley unitary `Hardy.cayleyL2Equiv`. -/
theorem cayleyL2Equiv_ae (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (cayleyL2Equiv h : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦
      (1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))) * h (cayleyRealToCircle y) :=
  cayleyL2Fwd_ae h

/-- Almost-everywhere boundary formula for the inverse Cayley unitary
`Hardy.cayleyL2Equiv.symm`. -/
theorem cayleyL2Equiv_symm_ae (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (cayleyL2Equiv.symm g : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] fun t : UnitAddCircle ↦
      ((2 * (Real.sqrt Real.pi : ℂ)) / (1 + (AddCircle.toCircle t : ℂ))) *
        g (cayleyBoundaryToReal t) :=
  cayleyL2Inv_ae g

end CayleyL2

/-! ### Compatibility Carrier Factored onto `Complex.HalfPlaneHardySpace` -/

section HalfPlaneHardySpace

private abbrev L2Im := Lp ℂ 2 Complex.imagAxisMeasure

private lemma integral_norm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫ t : α, ‖f t‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K, show (fun t : α ↦ ⟪f t, f t⟫_ℂ) =
      fun t : α ↦ ((‖f t‖ ^ 2 : ℝ) : ℂ) by ext t; simp [inner_self_eq_norm_sq_to_K],
    integral_complex_ofReal] at h
  simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm

private lemma integral_norm_sq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : ∫ t : α, ‖f t‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  rw [← integral_norm_sq_Lp (hf.toLp f)]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])

private def imagAxisToRealFn (f : ℂ → ℂ) (y : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * f (Complex.I * (y : ℂ))

private def realToImagAxisFn (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ) * g s.im

private lemma aestronglyMeasurable_imagAxisParam {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f Complex.imagAxisMeasure) :
    AEStronglyMeasurable (fun y : ℝ ↦ f (Complex.I * (y : ℂ))) volume := by
  have hc₀ : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
  have hac : Measure.map Complex.imagAxisParam volume ≪ Complex.imagAxisMeasure := by
    rw [Complex.imagAxisMeasure_def]
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    change ENNReal.ofReal (2 * Real.pi)⁻¹ * (Measure.map Complex.imagAxisParam volume) s = 0 at hs
    exact (mul_eq_zero.mp hs).resolve_left hc₀
  rw [show (fun y : ℝ ↦ f (Complex.I * (y : ℂ))) = f ∘ Complex.imagAxisParam from
    funext fun y ↦ by rw [Function.comp_apply, Complex.imagAxisParam_def]]
  exact Complex.measurableEmbedding_imagAxisParam.aestronglyMeasurable_map_iff.mp (hf.mono_ac hac)

private lemma memLp_imagAxisToRealFn (f : L2Im) : MemLp (imagAxisToRealFn f) 2 volume := by
  have hae : AEStronglyMeasurable (imagAxisToRealFn f) volume :=
    (aestronglyMeasurable_imagAxisParam (Lp.aestronglyMeasurable f)).const_mul _
  have hint_f : Integrable (fun y : ℝ ↦ ‖f (Complex.I * (y : ℂ))‖ ^ 2) volume :=
    Complex.integrable_imagAxisMeasure_iff.mp
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
  refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
  have heq : (fun y : ℝ ↦ ‖imagAxisToRealFn f y‖ ^ 2) =
      fun y : ℝ ↦ (2 * Real.pi)⁻¹ * ‖f (Complex.I * (y : ℂ))‖ ^ 2 := funext fun y ↦ by
    rw [imagAxisToRealFn, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt Real.two_pi_pos.le]
  rw [heq]; exact hint_f.const_mul _

private lemma memLp_realToImagAxisFn (g : L2R) :
    MemLp (realToImagAxisFn g) 2 Complex.imagAxisMeasure := by
  have hcomp : (realToImagAxisFn g) ∘ Complex.imagAxisParam =
      fun y : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * g y := by
    ext y; simp [realToImagAxisFn, Complex.imagAxisParam_def]
  have haes_map : AEStronglyMeasurable (realToImagAxisFn g)
      (Measure.map Complex.imagAxisParam volume) :=
    Complex.measurableEmbedding_imagAxisParam.aestronglyMeasurable_map_iff.mpr
      (hcomp ▸ (Lp.aestronglyMeasurable g).const_mul _)
  have haes : AEStronglyMeasurable (realToImagAxisFn g) Complex.imagAxisMeasure := by
    rw [Complex.imagAxisMeasure_def]; exact haes_map.smul_measure _
  refine (memLp_two_iff_integrable_sq_norm haes).mpr (Complex.integrable_imagAxisMeasure_iff.mpr ?_)
  have hint_g : Integrable (fun y : ℝ ↦ ‖g y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have heq : (fun y : ℝ ↦ ‖realToImagAxisFn g (Complex.I * (y : ℂ))‖ ^ 2) =
      fun y : ℝ ↦ (2 * Real.pi) * ‖g y‖ ^ 2 := funext fun y ↦ by
    rw [realToImagAxisFn, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt Real.two_pi_pos.le]
    simp
  rw [heq]; exact hint_g.const_mul _

private def imagAxisToRealL2Equiv : L2Im ≃ₗᵢ[ℂ] L2R where
  toFun f := (memLp_imagAxisToRealFn f).toLp (imagAxisToRealFn f)
  invFun g := (memLp_realToImagAxisFn g).toLp (realToImagAxisFn g)
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [(memLp_imagAxisToRealFn (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_imagAxisToRealFn f₁).toLp _) ((memLp_imagAxisToRealFn f₂).toLp _),
      (memLp_imagAxisToRealFn f₁).coeFn_toLp, (memLp_imagAxisToRealFn f₂).coeFn_toLp,
      Complex.ae_imagAxisMeasure_iff.mp (Lp.coeFn_add f₁ f₂)] with y h12 hadd h1 h2 hc
    simp only [h12, hadd, Pi.add_apply, h1, h2, imagAxisToRealFn, hc, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_imagAxisToRealFn (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_imagAxisToRealFn f).toLp _), (memLp_imagAxisToRealFn f).coeFn_toLp,
      Complex.ae_imagAxisMeasure_iff.mp (Lp.coeFn_smul c f)] with y hcf hsm hf hc
    simp only [hcf, hsm, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hf, imagAxisToRealFn, hc]
    ring
  left_inv f := by
    apply Lp.ext; rw [Complex.ae_imagAxisMeasure_iff]
    have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    filter_upwards [Complex.ae_imagAxisMeasure_iff.mp
        (memLp_realToImagAxisFn ((memLp_imagAxisToRealFn f).toLp _)).coeFn_toLp,
      (memLp_imagAxisToRealFn f).coeFn_toLp] with y hy1 hy2
    rw [hy1]; dsimp only [realToImagAxisFn]
    simp only [Complex.mul_im, Complex.I_im, Complex.ofReal_re, one_mul, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_add]
    rw [hy2, imagAxisToRealFn]; field_simp [hsqrt]
  right_inv g := by
    apply Lp.ext
    have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    filter_upwards [(memLp_imagAxisToRealFn ((memLp_realToImagAxisFn g).toLp _)).coeFn_toLp,
      Complex.ae_imagAxisMeasure_iff.mp (memLp_realToImagAxisFn g).coeFn_toLp] with y hy1 hy2
    rw [hy1, imagAxisToRealFn, hy2, realToImagAxisFn]
    simp only [Complex.mul_im, Complex.I_im, Complex.ofReal_re, one_mul, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_add]
    field_simp [hsqrt]
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(memLp_imagAxisToRealFn f).toLp (imagAxisToRealFn f)‖ ^ 2 = ‖f‖ ^ 2
    rw [← integral_norm_sq_toLp (memLp_imagAxisToRealFn f), ← integral_norm_sq_Lp f,
      Complex.integral_imagAxisMeasure_eq, smul_eq_mul]
    have heq : (fun y : ℝ ↦ ‖imagAxisToRealFn f y‖ ^ 2) =
        fun y : ℝ ↦ (2 * Real.pi)⁻¹ * ‖f (Complex.I * (y : ℂ))‖ ^ 2 := funext fun y ↦ by
      rw [imagAxisToRealFn, norm_mul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt Real.two_pi_pos.le]
    rw [heq, integral_const_mul]

private lemma imagAxisToRealL2Equiv_ae (f : L2Im) :
    (imagAxisToRealL2Equiv f : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * f (Complex.I * (y : ℂ)) :=
  (memLp_imagAxisToRealFn f).coeFn_toLp

private lemma coe_reproducingKernel_ae (a : Metric.ball (0 : ℂ) 1) :
    ((HardySpace.reproducingKernel a : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t : UnitAddCircle ↦ (1 - star (a : ℂ) * toC t)⁻¹ := by
  let k := HardySpace.reproducingKernel a
  let ρ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hρ_pos (n : ℕ) : 0 < ρ n := by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [ρ]; linarith
  have hρ_lt (n : ℕ) : ρ n < 1 := sub_lt_self 1 (by positivity)
  have hρ_lim : Tendsto ρ atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1)
      (Eventually.of_forall hρ_lt)
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
      (k.tendsto_eLpNorm_diskFunction_sub.comp hρ_lim)).exists_seq_tendsto_ae
  have hns_lim : Tendsto (ρ ∘ ns) atTop (𝓝 1) :=
    (tendsto_nhdsWithin_iff.mp hρ_lim).1.comp hns_mono.tendsto_atTop
  refine hns_ae.mono fun t ht ↦ ?_
  have hrew (n : ℕ) : k.diskFunction ((ρ (ns n) : ℂ) * toC t) =
      (1 - star (a : ℂ) * ((ρ (ns n) : ℂ) * toC t))⁻¹ := by
    have hlt : ‖(ρ (ns n) : ℂ) * toC t‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg (hρ_pos _).le, Circle.norm_coe, mul_one]
      exact hρ_lt _
    exact HardySpace.diskFunction_reproducingKernel a hlt
  have ha_lt : ‖(a : ℂ)‖ < 1 := mem_ball_zero_iff.mp a.property
  have hne : 1 - star (a : ℂ) * toC t ≠ 0 := fun h0 ↦ by
    have h1 : star (a : ℂ) * toC t = 1 := (sub_eq_zero.mp h0).symm
    have h2 : ‖star (a : ℂ) * toC t‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, norm_star, Circle.norm_coe, mul_one] at h2; linarith
  have hlim2 : Tendsto (fun n : ℕ ↦ k.diskFunction ((ρ (ns n) : ℂ) * toC t)) atTop
      (𝓝 (1 - star (a : ℂ) * toC t)⁻¹) := by
    simp_rw [hrew]
    refine (tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (by simpa using ((Complex.continuous_ofReal.tendsto 1).comp hns_lim).mul_const (toC t)))).inv₀
      hne
  exact tendsto_nhds_unique ht hlim2

private def cayleyKer (u : Complex.openRightHalfPlane) : HardySpace :=
  ((Real.sqrt 2 : ℂ) / (1 + star (u : ℂ))) •
    HardySpace.reproducingKernel ⟨cayleyHalfPlaneToDisk u, cayleyHalfPlaneToDisk_mem_ball
        u.property⟩

private lemma topologicalClosure_span_cayleyKer :
    (Submodule.span ℂ (Set.range cayleyKer)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf; refine (HardySpace.eqOn_diskFunction_zero_iff f).mp fun z hz ↦ ?_
  let u : Complex.openRightHalfPlane :=
    ⟨cayleyDiskToHalfPlane z, cayleyDiskToHalfPlane_mem_openRightHalfPlane hz⟩
  have horth : ⟪cayleyKer u, f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf (cayleyKer u) (Submodule.subset_span ⟨u, rfl⟩)
  have hu_ne : 1 + (u : ℂ) ≠ 0 :=
    one_add_ne_zero_of_re_pos (Complex.mem_openRightHalfPlane_iff.mp u.property)
  have hne : star ((Real.sqrt 2 : ℂ) / (1 + star (u : ℂ))) ≠ 0 := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, map_add, map_one, Complex.conj_conj]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne') hu_ne
  dsimp only [cayleyKer] at horth
  rw [inner_smul_left, HardySpace.inner_reproducingKernel] at horth
  have hpt : f.diskFunction (cayleyHalfPlaneToDisk u) = 0 := (mul_eq_zero.mp horth).resolve_left hne
  rwa [show cayleyHalfPlaneToDisk (u : ℂ) = z from
    cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane
      (one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz))] at hpt

private lemma cayleyEquiv_cayleyKer (u : Complex.openRightHalfPlane) :
    Complex.HalfPlaneHardySpace.cayleyEquiv (cayleyKer u) =
      Complex.HalfPlaneHardySpace.reproducingKernel u := by
  rw [Complex.HalfPlaneHardySpace.eq_reproducingKernel_iff]
  intro f
  rw [← Complex.HalfPlaneHardySpace.cayleyEquiv.apply_symm_apply f,
    Complex.HalfPlaneHardySpace.cayleyEquiv.inner_map_map,
    Complex.HalfPlaneHardySpace.halfPlaneFunction_cayleyEquiv _ u.property]
  dsimp only [cayleyKer]
  rw [inner_smul_left, HardySpace.inner_reproducingKernel, ← cayleyHalfPlaneToDisk_def]
  simp

private lemma imagAxisToRealL2Equiv_cayleyEquiv (h : HardySpace) :
    imagAxisToRealL2Equiv
        ((Complex.HalfPlaneHardySpace.cayleyEquiv h : Complex.HalfPlaneHardySpace) : L2Im) =
      cayleyL2Equiv (h : L2T) := by
  let T₁ : HardySpace →L[ℂ] L2R :=
    (imagAxisToRealL2Equiv.toLinearIsometry.toContinuousLinearMap.comp
      Complex.halfPlaneHardySubmodule.subtypeL).comp
      Complex.HalfPlaneHardySpace.cayleyEquiv.toLinearIsometry.toContinuousLinearMap
  let T₂ : HardySpace →L[ℂ] L2R :=
    cayleyL2Equiv.toLinearIsometry.toContinuousLinearMap.comp hardySubmodule.subtypeL
  change T₁ h = T₂ h
  suffices hker : ∀ u : Complex.openRightHalfPlane, T₁ (cayleyKer u) = T₂ (cayleyKer u) by
    have hle : (Submodule.span ℂ (Set.range cayleyKer)).topologicalClosure ≤
        LinearMap.ker ((T₁ - T₂ : HardySpace →L[ℂ] L2R) : HardySpace →ₗ[ℂ] L2R) :=
      Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr (by rintro _ ⟨u, rfl⟩; simp [hker u]))
        (isClosed_singleton.preimage (T₁ - T₂).continuous)
    have hmem : h ∈ LinearMap.ker ((T₁ - T₂ : HardySpace →L[ℂ] L2R) : HardySpace →ₗ[ℂ] L2R) := by
      rw [topologicalClosure_span_cayleyKer] at hle; exact hle trivial
    exact sub_eq_zero.mp hmem
  intro u
  apply Lp.ext
  have hLHS : (T₁ (cayleyKer u) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (Complex.I * (y : ℂ) + star (u : ℂ))⁻¹ := by
    let r := Complex.HalfPlaneHardySpace.reproducingKernel u
    obtain ⟨v, hv_pos, hv_lim, hv_ae⟩ :=
      Complex.HalfPlaneHardySpace.exists_seq_tendsto_halfPlaneFunction_canonicalExt_ae r
    have hker_eq : Complex.HalfPlaneHardySpace.cayleyEquiv (cayleyKer u) = r :=
      cayleyEquiv_cayleyKer u
    filter_upwards [imagAxisToRealL2Equiv_ae
        ((Complex.HalfPlaneHardySpace.cayleyEquiv (cayleyKer u) :
          Complex.HalfPlaneHardySpace) : L2Im),
      Complex.HalfPlaneHardySpace.canonicalExt_imagAxisParam_ae r, hv_ae] with y h1 h2 h3
    change (imagAxisToRealL2Equiv ((Complex.HalfPlaneHardySpace.cayleyEquiv (cayleyKer u) :
      Complex.HalfPlaneHardySpace) : L2Im) : ℝ → ℂ) y = _
    have hy_ne : Complex.I * (y : ℂ) + star (u : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.star_def, Complex.conj_re,
        zero_add, Complex.zero_re] at hre
      linarith [Complex.mem_openRightHalfPlane_iff.mp u.property]
    have htend : Tendsto (fun k : ℕ ↦ r.halfPlaneFunction ((v k : ℂ) + Complex.I * (y : ℂ)))
        atTop (𝓝 ((Complex.I * (y : ℂ) + star (u : ℂ))⁻¹)) := by
      have hcongr : (fun k : ℕ ↦ r.halfPlaneFunction ((v k : ℂ) + Complex.I * (y : ℂ))) =
          fun k : ℕ ↦ (((v k : ℂ) + Complex.I * (y : ℂ)) + star (u : ℂ))⁻¹ := funext fun k ↦
        Complex.HalfPlaneHardySpace.halfPlaneFunction_reproducingKernel u
          (Complex.mem_openRightHalfPlane_iff.mpr (by simpa using hv_pos k))
      rw [hcongr]
      have hlim_v : Tendsto (fun k : ℕ ↦ (v k : ℂ) + Complex.I * (y : ℂ) + star (u : ℂ))
          atTop (𝓝 (0 + Complex.I * (y : ℂ) + star (u : ℂ))) :=
        (((Complex.continuous_ofReal.tendsto 0).comp hv_lim).add tendsto_const_nhds).add
          tendsto_const_nhds
      rw [zero_add] at hlim_v
      exact hlim_v.inv₀ hy_ne
    have hcan : Complex.HalfPlaneHardySpace.canonicalExt r (Complex.I * (y : ℂ)) =
        (Complex.I * (y : ℂ) + star (u : ℂ))⁻¹ := tendsto_nhds_unique h3 htend
    rw [h1, hker_eq, ← h2, hcan]
  have hRHS : (T₂ (cayleyKer u) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (Complex.I * (y : ℂ) + star (u : ℂ))⁻¹ := by
    let a : Metric.ball (0 : ℂ) 1 :=
      ⟨cayleyHalfPlaneToDisk u, cayleyHalfPlaneToDisk_mem_ball u.property⟩
    have ha_ae : ((cayleyKer u : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] fun t : UnitAddCircle ↦
        ((Real.sqrt 2 : ℂ) / (1 + star (u : ℂ))) * (1 - star (a : ℂ) * toC t)⁻¹ := by
      change (((((Real.sqrt 2 : ℂ) / (1 + star (u : ℂ))) •
        HardySpace.reproducingKernel a : HardySpace) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] _
      filter_upwards [Lp.coeFn_smul ((Real.sqrt 2 : ℂ) / (1 + star (u : ℂ)))
        (HardySpace.reproducingKernel a : L2T), coe_reproducingKernel_ae a] with t h1 h2
      rw [Submodule.coe_smul, h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [cayleyL2Equiv_ae (cayleyKer u : L2T),
      ae_comp_cayleyRealToCircle_iff.mpr ha_ae] with y h1 h2
    change (cayleyL2Equiv (cayleyKer u : L2T) : ℝ → ℂ) y = _
    rw [h1, h2]
    dsimp only [toC, a]
    rw [toCircle_cayleyRealToCircle, Complex.star_def, ← cayleyHalfPlaneToDisk_conj,
      ← Complex.star_def, cayleyHalfPlaneToDisk_def, cayleyHalfPlaneToDisk_def]
    have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h2pi : (Real.sqrt (2 * Real.pi) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
      exact_mod_cast Real.sqrt_mul zero_le_two Real.pi
    have h2sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    have hy_ne : (1 : ℂ) + Complex.I * (y : ℂ) ≠ 0 := one_add_I_mul_ne_zero y
    have hu_ne : (1 : ℂ) + star (u : ℂ) ≠ 0 :=
      one_add_ne_zero_of_re_pos (by simpa using Complex.mem_openRightHalfPlane_iff.mp u.property)
    have hsum_ne : Complex.I * (y : ℂ) + star (u : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp only [Complex.add_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.star_def, Complex.conj_re, zero_add, Complex.zero_re] at hre
      linarith [Complex.mem_openRightHalfPlane_iff.mp u.property]
    have hnum : 1 - (1 - star (u : ℂ)) / (1 + star (u : ℂ)) *
        ((1 - Complex.I * (y : ℂ)) / (1 + Complex.I * (y : ℂ))) =
        2 * (Complex.I * (y : ℂ) + star (u : ℂ)) /
          ((1 + star (u : ℂ)) * (1 + Complex.I * (y : ℂ))) := by
      field_simp [hu_ne, hy_ne]; ring
    rw [hnum, inv_div, h2pi]
    have hfac : ((Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) ≠ 0 := mul_ne_zero h2 hpi
    field_simp [hpi, h2, hy_ne, hu_ne, hsum_ne, hfac]
    rw [sq, h2sq]
  exact hLHS.trans hRHS.symm

/-- Deprecated compatibility submodule for `H²(ℂ_+)` in `Lp ℂ 2 (volume : Measure ℝ)`, factored
as the image of `Complex.halfPlaneHardySubmodule` under the canonical axis normalization
`L²(imagAxisMeasure) ≃ₗᵢ[ℂ] L²(ℝ)`. New code should use `Complex.halfPlaneHardySubmodule`. -/
def halfPlaneHardySubmodule : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  Submodule.map imagAxisToRealL2Equiv.toLinearMap Complex.halfPlaneHardySubmodule

/-- Deprecated compatibility alias for `Complex.HalfPlaneHardySpace` inside
`Lp ℂ 2 (volume : Measure ℝ)`. New code should use `Complex.HalfPlaneHardySpace`. -/
abbrev HalfPlaneHardy := ↥halfPlaneHardySubmodule

/-- Canonical unitary equivalence `Complex.HalfPlaneHardySpace ≃ₗᵢ[ℂ] Hardy.HalfPlaneHardy`
bridging the compatibility carrier back to `Complex.HalfPlaneHardySpace`. -/
def halfPlaneHardyEquiv : Complex.HalfPlaneHardySpace ≃ₗᵢ[ℂ] HalfPlaneHardy where
  __ := LinearEquiv.ofBijective
    (imagAxisToRealL2Equiv.toLinearMap.comp Complex.halfPlaneHardySubmodule.subtype |>.codRestrict
      halfPlaneHardySubmodule fun f ↦ ⟨(f : L2Im), f.property, rfl⟩)
    ⟨fun _ _ h ↦ Subtype.ext (imagAxisToRealL2Equiv.injective (congrArg Subtype.val h)),
      fun ⟨_, f, hf, hfg⟩ ↦ ⟨⟨f, hf⟩, Subtype.ext hfg⟩⟩
  norm_map' f := imagAxisToRealL2Equiv.norm_map (f : L2Im)

/-- Almost-everywhere boundary formula for `Hardy.halfPlaneHardyEquiv`. -/
theorem coe_halfPlaneHardyEquiv_ae (f : Complex.HalfPlaneHardySpace) :
    (((halfPlaneHardyEquiv f : HalfPlaneHardy) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          (f : Lp ℂ 2 Complex.imagAxisMeasure) (Complex.I * (y : ℂ)) := by
  change (imagAxisToRealL2Equiv (f : L2Im) : ℝ → ℂ) =ᵐ[volume] _
  simpa only [Complex.ofReal_inv] using imagAxisToRealL2Equiv_ae (f : L2Im)

/-- Explicit characterization identifying `Hardy.halfPlaneHardySubmodule` with the image of
`TauCeti.hardySubmodule` under `Hardy.cayleyL2Equiv`. -/
theorem halfPlaneHardySubmodule_def :
    halfPlaneHardySubmodule = Submodule.map cayleyL2Equiv.toLinearMap hardySubmodule := by
  ext g
  simp only [halfPlaneHardySubmodule, Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, hfg⟩
    let h := Complex.HalfPlaneHardySpace.cayleyEquiv.symm ⟨f, hf⟩
    refine ⟨(h : L2T), h.property, ?_⟩
    have hmap := imagAxisToRealL2Equiv_cayleyEquiv h
    rw [LinearIsometryEquiv.apply_symm_apply] at hmap
    exact hmap.symm.trans hfg
  · rintro ⟨h, hh, rfl⟩
    refine ⟨(Complex.HalfPlaneHardySpace.cayleyEquiv ⟨h, hh⟩ : L2Im),
      (Complex.HalfPlaneHardySpace.cayleyEquiv ⟨h, hh⟩).property, ?_⟩
    exact imagAxisToRealL2Equiv_cayleyEquiv ⟨h, hh⟩

/-- Membership in `Hardy.halfPlaneHardySubmodule` is equivalent to membership of the Cayley
pullback in `TauCeti.hardySubmodule`. -/
@[simp, grind =]
theorem mem_halfPlaneHardySubmodule_iff (g : Lp ℂ 2 (volume : Measure ℝ)) :
    g ∈ halfPlaneHardySubmodule ↔ cayleyL2Equiv.symm g ∈ hardySubmodule := by
  rw [halfPlaneHardySubmodule_def, Submodule.mem_map]
  exact ⟨fun ⟨h, hh, heq⟩ ↦ by rw [← heq]; simpa using hh,
    fun hg ↦ ⟨cayleyL2Equiv.symm g, hg, cayleyL2Equiv.apply_symm_apply g⟩⟩

/-- The image of a circle $L^2$ function lies in `Hardy.halfPlaneHardySubmodule` if and only if
the function lies in `TauCeti.hardySubmodule`. -/
theorem cayleyL2Equiv_mem_halfPlaneHardySubmodule_iff
    (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    cayleyL2Equiv h ∈ halfPlaneHardySubmodule ↔ h ∈ hardySubmodule := by
  rw [mem_halfPlaneHardySubmodule_iff, LinearIsometryEquiv.symm_apply_apply]

/-- `Hardy.halfPlaneHardySubmodule` is a closed subspace of `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem isClosed_halfPlaneHardySubmodule :
    IsClosed (halfPlaneHardySubmodule : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  have hpre : (halfPlaneHardySubmodule : Set (Lp ℂ 2 (volume : Measure ℝ))) =
      imagAxisToRealL2Equiv.symm ⁻¹' (Complex.halfPlaneHardySubmodule : Set L2Im) := by
    ext g
    refine ⟨fun ⟨f, hf, hfg⟩ ↦ ?_, fun hg ↦ ⟨imagAxisToRealL2Equiv.symm g, hg, by simp⟩⟩
    rw [← hfg]; simpa using hf
  rw [hpre]
  exact Complex.isClosed_halfPlaneHardySubmodule.preimage imagAxisToRealL2Equiv.symm.continuous

/-- The half-plane Hardy space `Hardy.HalfPlaneHardy` is a complete Hilbert space. -/
instance instCompleteSpaceHalfPlaneHardy : CompleteSpace HalfPlaneHardy :=
  isClosed_halfPlaneHardySubmodule.completeSpace_coe

/-- Deprecated compatibility isomorphism `TauCeti.HardySpace ≃ₗᵢ[ℂ] Hardy.HalfPlaneHardy`
factored as `Complex.HalfPlaneHardySpace.cayleyEquiv.trans Hardy.halfPlaneHardyEquiv`. -/
def cayleyHardyEquiv : HardySpace ≃ₗᵢ[ℂ] HalfPlaneHardy :=
  Complex.HalfPlaneHardySpace.cayleyEquiv.trans halfPlaneHardyEquiv

/-- Coercing `cayleyHardyEquiv h` to `Lp ℂ 2 volume` equals applying `cayleyL2Equiv`. -/
@[simp, grind =] theorem coe_cayleyHardyEquiv (h : HardySpace) :
    ((cayleyHardyEquiv h : HalfPlaneHardy) : Lp ℂ 2 (volume : Measure ℝ)) =
      cayleyL2Equiv (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  change imagAxisToRealL2Equiv
      ((Complex.HalfPlaneHardySpace.cayleyEquiv h : Complex.HalfPlaneHardySpace) : L2Im) =
    cayleyL2Equiv (h : L2T)
  exact imagAxisToRealL2Equiv_cayleyEquiv h

/-- Coercing `cayleyHardyEquiv.symm g` to circle `L²` equals applying `cayleyL2Equiv.symm`. -/
@[simp, grind =] theorem coe_cayleyHardyEquiv_symm (g : HalfPlaneHardy) :
    ((cayleyHardyEquiv.symm g : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      cayleyL2Equiv.symm (g : Lp ℂ 2 (volume : Measure ℝ)) := by
  symm; rw [LinearIsometryEquiv.symm_apply_eq, ← coe_cayleyHardyEquiv,
    LinearIsometryEquiv.apply_symm_apply]

/-- Almost-everywhere boundary formula for `cayleyHardyEquiv`. -/
theorem cayleyHardyEquiv_ae (h : HardySpace) :
    (((cayleyHardyEquiv h : HalfPlaneHardy) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦
        (1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))) *
          (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (cayleyRealToCircle y) := by
  rw [coe_cayleyHardyEquiv]; exact cayleyL2Equiv_ae h

/-- Almost-everywhere boundary formula for `cayleyHardyEquiv.symm`. -/
theorem cayleyHardyEquiv_symm_ae (g : HalfPlaneHardy) :
    (((cayleyHardyEquiv.symm g : HardySpace) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦
        ((2 * (Real.sqrt Real.pi : ℂ)) / (1 + (AddCircle.toCircle t : ℂ))) *
          (g : Lp ℂ 2 (volume : Measure ℝ)) (cayleyBoundaryToReal t) := by
  rw [coe_cayleyHardyEquiv_symm]; exact cayleyL2Equiv_symm_ae g

/-- `cayleyL2Equiv` intertwines the orthogonal projections onto `hardySubmodule` and
`halfPlaneHardySubmodule`. -/
theorem orthogonalProjectionOnto_halfPlaneHardySubmodule_cayleyL2Equiv
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    halfPlaneHardySubmodule.orthogonalProjectionOnto (cayleyL2Equiv f) =
      cayleyHardyEquiv (hardySubmodule.orthogonalProjectionOnto f) := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← cayleyHardyEquiv.apply_symm_apply g, cayleyHardyEquiv.inner_map_map,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, coe_cayleyHardyEquiv,
    cayleyL2Equiv.inner_map_map]

namespace HalfPlaneHardy

variable (g g₁ g₂ : HalfPlaneHardy)

/-- The holomorphic extension of $g \in H^2(\mathbb{C}_+)$ to the open right half-plane
$\mathbb{C}_+$, defined via the Cayley transform by
$g(s) = \frac{1}{\sqrt{\pi}(1 + s)} (V^{-1} g)_{\mathbb{D}}\left(\frac{1 - s}{1 + s}\right)$. -/
def halfPlaneFunction (s : ℂ) : ℂ :=
  (1 / ((Real.sqrt Real.pi : ℂ) * (1 + s))) *
    (cayleyHardyEquiv.symm g).diskFunction (cayleyHalfPlaneToDisk s)

/-- Explicit definitional formula for `Hardy.HalfPlaneHardy.halfPlaneFunction`. -/
theorem halfPlaneFunction_def (s : ℂ) :
    g.halfPlaneFunction s =
      (1 / ((Real.sqrt Real.pi : ℂ) * (1 + s))) *
        (cayleyHardyEquiv.symm g).diskFunction (cayleyHalfPlaneToDisk s) := by rfl

/-- Identification of `Hardy.HalfPlaneHardy.halfPlaneFunction` with
`Complex.HalfPlaneHardySpace.halfPlaneFunction` on `Complex.openRightHalfPlane` via
`Hardy.halfPlaneHardyEquiv`. -/
theorem halfPlaneFunction_eq_halfPlaneHardySpace {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    g.halfPlaneFunction s =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        (halfPlaneHardyEquiv.symm g).halfPlaneFunction s := by
  have hsymm : cayleyHardyEquiv.symm g =
      Complex.HalfPlaneHardySpace.cayleyEquiv.symm (halfPlaneHardyEquiv.symm g) := rfl
  rw [halfPlaneFunction_def, hsymm]
  have heq := Complex.HalfPlaneHardySpace.halfPlaneFunction_cayleyEquiv
    (Complex.HalfPlaneHardySpace.cayleyEquiv.symm (halfPlaneHardyEquiv.symm g)) hs
  rw [LinearIsometryEquiv.apply_symm_apply] at heq
  rw [heq, ← cayleyHalfPlaneToDisk_def]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h2pi : (Real.sqrt (2 * Real.pi) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    exact_mod_cast Real.sqrt_mul zero_le_two Real.pi
  have hs1 : 1 + s ≠ 0 := one_add_ne_zero_of_re_pos (Complex.mem_openRightHalfPlane_iff.mp hs)
  rw [Complex.ofReal_inv, h2pi]; field_simp [hpi, h2, hs1]

/-- Evaluating `halfPlaneFunction` on `cayleyHardyEquiv h` directly in terms of `h.diskFunction`. -/
@[simp] theorem halfPlaneFunction_cayleyHardyEquiv (h : HardySpace) (s : ℂ) :
    (cayleyHardyEquiv h).halfPlaneFunction s =
      (1 / ((Real.sqrt Real.pi : ℂ) * (1 + s))) * h.diskFunction (cayleyHalfPlaneToDisk s) := by
  rw [halfPlaneFunction_def, LinearIsometryEquiv.symm_apply_apply]

/-- Expressing the disc function of `cayleyHardyEquiv.symm g` in terms of `g.halfPlaneFunction`. -/
theorem diskFunction_cayleyHardyEquiv_symm {z : ℂ} (hz : 1 + z ≠ 0) :
    (cayleyHardyEquiv.symm g).diskFunction z =
      ((2 * (Real.sqrt Real.pi : ℂ)) / (1 + z)) *
        g.halfPlaneFunction (cayleyDiskToHalfPlane z) := by
  rw [halfPlaneFunction_def, cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane hz,
    one_add_cayleyDiskToHalfPlane hz]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi, hz]

/-- The half-plane function of `g` is analytic on `Complex.openRightHalfPlane`. -/
theorem analyticOnNhd_halfPlaneFunction :
    AnalyticOnNhd ℂ g.halfPlaneFunction Complex.openRightHalfPlane := by
  have han : AnalyticOnNhd ℂ
      (fun s : ℂ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        (halfPlaneHardyEquiv.symm g).halfPlaneFunction s)
      Complex.openRightHalfPlane :=
    analyticOnNhd_const.mul (halfPlaneHardyEquiv.symm g).analyticOnNhd_halfPlaneFunction
  exact han.congr Complex.isOpen_openRightHalfPlane
    (fun _ hs ↦ (g.halfPlaneFunction_eq_halfPlaneHardySpace hs).symm)

/-- The half-plane function of `g` is holomorphic on `Complex.openRightHalfPlane`. -/
theorem differentiableOn_halfPlaneFunction :
    DifferentiableOn ℂ g.halfPlaneFunction Complex.openRightHalfPlane :=
  g.analyticOnNhd_halfPlaneFunction.differentiableOn

/-- The half-plane function of $0 \in H^2(\mathbb{C}_+)$ vanishes identically. -/
@[simp] theorem halfPlaneFunction_zero (s : ℂ) : (0 : HalfPlaneHardy).halfPlaneFunction s = 0 := by
  simp [halfPlaneFunction_def]

/-- Scalar multiplication pulls out of `halfPlaneFunction` at every $s \in \mathbb{C}$. -/
@[simp] theorem halfPlaneFunction_smul (c : ℂ) (s : ℂ) :
    (c • g).halfPlaneFunction s = c * g.halfPlaneFunction s := by
  rw [halfPlaneFunction_def, map_smul, HardySpace.diskFunction_smul, halfPlaneFunction_def]; ring

/-- `halfPlaneFunction` is additive on the open right half-plane. -/
theorem halfPlaneFunction_add {s : ℂ} (hs : 0 < s.re) :
    (g₁ + g₂).halfPlaneFunction s = g₁.halfPlaneFunction s + g₂.halfPlaneFunction s := by
  have hs' : s ∈ Complex.openRightHalfPlane := Complex.mem_openRightHalfPlane_iff.mpr hs
  simp only [halfPlaneFunction_eq_halfPlaneHardySpace _ hs', map_add,
    Complex.HalfPlaneHardySpace.halfPlaneFunction_add, mul_add]

/-- `halfPlaneFunction` preserves subtraction on the open right half-plane. -/
theorem halfPlaneFunction_sub {s : ℂ} (hs : 0 < s.re) :
    (g₁ - g₂).halfPlaneFunction s = g₁.halfPlaneFunction s - g₂.halfPlaneFunction s := by
  have hs' : s ∈ Complex.openRightHalfPlane := Complex.mem_openRightHalfPlane_iff.mpr hs
  simp only [halfPlaneFunction_eq_halfPlaneHardySpace _ hs', map_sub,
    Complex.HalfPlaneHardySpace.halfPlaneFunction_sub, mul_sub]

/-- A half-plane Hardy function is uniquely determined by its holomorphic extension on
$\mathbb{C}_+$: it vanishes on `Complex.openRightHalfPlane` if and only if $g = 0$. -/
theorem eqOn_halfPlaneFunction_zero_iff :
    Set.EqOn g.halfPlaneFunction 0 Complex.openRightHalfPlane ↔ g = 0 := by
  have hsqrt : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
  refine ⟨fun h ↦ halfPlaneHardyEquiv.symm.injective ?_, fun h _ _ ↦ h ▸ halfPlaneFunction_zero _⟩
  rw [map_zero, Complex.HalfPlaneHardySpace.eq_zero_iff_forall_halfPlaneFunction_eq_zero]
  intro s hs
  have h0 := h hs
  rw [g.halfPlaneFunction_eq_halfPlaneHardySpace hs, Pi.zero_apply] at h0
  exact (mul_eq_zero.mp h0).resolve_left hsqrt

/-- Two elements of $H^2(\mathbb{C}_+)$ with equal half-plane functions on $\mathbb{C}_+$ are
equal. -/
theorem eq_of_eqOn_halfPlaneFunction {g₁ g₂ : HalfPlaneHardy}
    (h : Set.EqOn g₁.halfPlaneFunction g₂.halfPlaneFunction Complex.openRightHalfPlane) :
    g₁ = g₂ := by
  rw [← sub_eq_zero, ← eqOn_halfPlaneFunction_zero_iff]
  intro s hs
  rw [halfPlaneFunction_sub _ _ (Complex.mem_openRightHalfPlane_iff.mp hs), h hs, sub_self,
    Pi.zero_apply]

/-- Sharp pointwise bound $\|g(s)\| \le \|g\| / (2 \sqrt{\pi\,\mathrm{Re}\,s})$ for every
$s \in \mathbb{C}_+$. -/
theorem norm_halfPlaneFunction_le {s : ℂ} (hs : 0 < s.re) :
    ‖g.halfPlaneFunction s‖ ≤ ‖g‖ / (2 * Real.sqrt (Real.pi * s.re)) := by
  have hs' : s ∈ Complex.openRightHalfPlane := Complex.mem_openRightHalfPlane_iff.mpr hs
  have hmain := (halfPlaneHardyEquiv.symm g).norm_halfPlaneFunction_le hs'
  rw [halfPlaneHardyEquiv.symm.norm_map] at hmain
  rw [g.halfPlaneFunction_eq_halfPlaneHardySpace hs', norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * ‖(halfPlaneHardyEquiv.symm g).halfPlaneFunction s‖
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (‖g‖ / Real.sqrt (2 * s.re)) := by gcongr
    _ = ‖g‖ / (2 * Real.sqrt (Real.pi * s.re)) := by
        have h1 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * s.re) =
            2 * Real.sqrt (Real.pi * s.re) := by
          rw [← Real.sqrt_mul (by positivity),
            show 2 * Real.pi * (2 * s.re) = 2 ^ 2 * (Real.pi * s.re) by ring,
            Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
        rw [← h1, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm (Real.sqrt (2 * Real.pi))⁻¹]
        ring

/-- **Boundary-limit identification.** If `g.halfPlaneFunction s` converges along $\mathbb{C}_+$
to $b(y)$ as $s \to i y$ for almost every $y \in \mathbb{R}$, then $b$ is an almost-everywhere
boundary representative of `g` in `Lp ℂ 2 volume`. -/
theorem ae_eq_of_tendsto_halfPlaneFunction {b : ℝ → ℂ}
    (hb : ∀ᵐ y : ℝ ∂volume,
      Tendsto g.halfPlaneFunction (𝓝[Complex.openRightHalfPlane] (Complex.I * (y : ℂ)))
        (𝓝 (b y))) :
    ((g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] b := by
  let f := halfPlaneHardyEquiv.symm g
  obtain ⟨u, hu_pos, hu_lim, hu_ae⟩ :=
    Complex.HalfPlaneHardySpace.exists_seq_tendsto_halfPlaneFunction_canonicalExt_ae f
  have hcan := Complex.HalfPlaneHardySpace.canonicalExt_imagAxisParam_ae f
  have hcoe : ((g : L2R) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        (f : L2Im) (Complex.I * (y : ℂ)) := by
    have h1 := coe_halfPlaneHardyEquiv_ae f
    rwa [LinearIsometryEquiv.apply_symm_apply] at h1
  filter_upwards [hb, hu_ae, hcan, hcoe] with y hyb hyu hyc hyg
  let s : ℕ → ℂ := fun k ↦ (u k : ℂ) + Complex.I * (y : ℂ)
  have hs_mem (k : ℕ) : s k ∈ Complex.openRightHalfPlane := by
    rw [Complex.mem_openRightHalfPlane_iff]; dsimp only [s]; simp [hu_pos k]
  have hs_lim : Tendsto s atTop (𝓝[Complex.openRightHalfPlane] (Complex.I * (y : ℂ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((Complex.continuous_ofReal.tendsto 0).comp hu_lim).add tendsto_const_nhds)
      (Eventually.of_forall hs_mem)
  have hlim1 : Tendsto (fun k ↦ g.halfPlaneFunction (s k)) atTop (𝓝 (b y)) := hyb.comp hs_lim
  have hlim2 : Tendsto (fun k ↦ g.halfPlaneFunction (s k)) atTop (𝓝 ((g : L2R) y)) := by
    rw [hyg, ← hyc]
    have heq : (fun k ↦ g.halfPlaneFunction (s k)) =
        fun k ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * f.halfPlaneFunction (s k) :=
      funext fun k ↦ g.halfPlaneFunction_eq_halfPlaneHardySpace (hs_mem k)
    rw [heq]
    exact tendsto_const_nhds.mul hyu
  exact tendsto_nhds_unique hlim2 hlim1

/-- **Boundary evaluation for continuous extensions.** If $F : \mathbb{C} \to \mathbb{C}$ agrees
with `g.halfPlaneFunction` on $\mathbb{C}_+$ and is continuous at $i y$ for almost every
$y \in \mathbb{R}$, then `g` is represented almost everywhere by $y \mapsto F(i y)$. -/
theorem ae_eq_of_continuousAt_halfPlaneFunction {F : ℂ → ℂ}
    (hF : Set.EqOn g.halfPlaneFunction F Complex.openRightHalfPlane)
    (hcont : ∀ᵐ y : ℝ ∂volume, ContinuousAt F (Complex.I * (y : ℂ))) :
    ((g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ F (Complex.I * (y : ℂ)) :=
  g.ae_eq_of_tendsto_halfPlaneFunction <| hcont.mono fun _ hy ↦
    (hy.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun _ hs ↦ (hF hs).symm)

end HalfPlaneHardy

end HalfPlaneHardySpace

end Hardy
