/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneSpace.Bloch
public import PaperLib.Analysis.Complex.HalfPlaneSpace.Hardy
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Contour.Primitive

/-!
# Volterra-Type Integral Operators $J_g$ and $I_g$ from $H^2(\Pi_+)$ to $B_\infty(\Pi_+)$

Develops `Complex.uhpVolterraJ` ($J_g$), `Complex.uhpVolterraI` ($I_g$), and `Complex.uhpMult`
($M_g$) on $\Pi_+ = \{z \in \mathbb{C} : 0 < \mathrm{Im}\, z\}$
(`UpperHalfPlane.upperHalfPlaneSet`), holomorphy and integration by parts
$J_g f + I_g f = M_g f - f(z_0) g(z_0)$, the Montel sequential compactness criterion, sharp
boundedness and compactness criteria, and explicit examples `exp (I * z)` and `(z + I)⁻¹`.

## Main declarations

* `Complex.uhpVolterraJ`, `Complex.uhpVolterraI`, `Complex.uhpMult`,
  `Complex.hasDerivAt_uhpSegmentIntegral`, `Complex.hasDerivAt_uhpVolterraJ`,
  `Complex.hasDerivAt_uhpVolterraI`, `Complex.uhpVolterraJ_add_uhpVolterraI`.
* `Complex.IsBoundedHardyToBloch`, `Complex.IsCompactHardyToBloch`,
  `Complex.isBoundedHardyToBloch_iff_exists_clm`,
  `Complex.isCompactOperator_iff_tendsto_zero_of_weak_continuous`,
  `Complex.isCompactHardyToBloch_uhpVolterraJ_iff_tendsto_zero`,
  `Complex.isCompactHardyToBloch_uhpVolterraI_iff_tendsto_zero`.
* `Complex.uhpVolterraJWeightNorm`, `Complex.uhpVolterraIWeightNorm`,
  `Complex.isBoundedHardyToBloch_uhpVolterraJ_iff`, `Complex.uhpVolterraJ_opNorm_bounds`,
  `Complex.isBoundedHardyToBloch_uhpVolterraI_tfae`, `Complex.uhpVolterraJSmallImSup`,
  `Complex.uhpVolterraJLargeNormSup`, `Complex.uhpVolterraISmallImSup`,
  `Complex.isCompactHardyToBloch_uhpVolterraJ_iff`,
  `Complex.isCompactHardyToBloch_uhpVolterraI_tfae`,
  `Complex.not_isCompactHardyToBloch_uhpVolterraJ_exp_I_mul`,
  `Complex.isCompactHardyToBloch_uhpVolterraJ_inv_add_I`.

## References

* Ning Xu, *Integral-type operators from Hardy space to Bloch space on the upper half-plane*,
  arXiv:1212.1526 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

private lemma uhp_convex : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := by
  intro x hx y hy a b ha hb _; change 0 < (a • x + b • y).im
  change 0 < x.im at hx; change 0 < y.im at hy
  simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | _
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  · nlinarith
private lemma segment_im_ge_min (z₀ z : ℂ) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    min z₀.im z.im ≤ ((1 - t) • z₀ + t • z).im := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  have him : ((1 - t) • z₀ + t • z).im = (1 - t) * z₀.im + t * z.im := by
    simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  rw [him]; linarith [mul_le_mul_of_nonneg_left (min_le_left z₀.im z.im) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (min_le_right z₀.im z.im) ht.1]
private lemma segment_mem_uhp {z₀ z : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    (1 - t) • z₀ + t • z ∈ UpperHalfPlane.upperHalfPlaneSet :=
  (lt_min hz₀ hz).trans_le (segment_im_ge_min z₀ z ht)
private lemma isCompact_segment_uhp {z₀ z : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    IsCompact ((fun t : ℝ ↦ (1 - t) • z₀ + t • z) '' Set.Icc (0 : ℝ) 1) ∧
      (fun t : ℝ ↦ (1 - t) • z₀ + t • z) '' Set.Icc (0 : ℝ) 1 ⊆
        UpperHalfPlane.upperHalfPlaneSet :=
  ⟨isCompact_Icc.image (by fun_prop), by
    rintro _ ⟨t, ht, rfl⟩; exact segment_mem_uhp hz₀ hz (by rwa [Set.uIcc_of_le zero_le_one])⟩
private lemma deriv_eq_of_eqOn_uhp {f₁ f₂ : ℂ → ℂ}
    (h : Set.EqOn f₁ f₂ UpperHalfPlane.upperHalfPlaneSet) {w : ℂ}
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) : deriv f₁ w = deriv f₂ w :=
  (Filter.eventuallyEq_iff_exists_mem.mpr ⟨UpperHalfPlane.upperHalfPlaneSet,
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw, h⟩).deriv_eq
private lemma tendsto_ennreal_zero_iff {ι : Type*} {l : Filter ι} {F : ι → ℝ≥0∞} :
    Tendsto F l (𝓝 0) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, F x < ENNReal.ofReal ε := by
  rw [ENNReal.nhds_zero_basis.tendsto_right_iff]
  refine ⟨fun h ε hε ↦ h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε), fun h a ha ↦ ?_⟩
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · filter_upwards [h 1 zero_lt_one] with x hx; exact hx.trans ENNReal.ofReal_lt_top
  · have hpos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top
    filter_upwards [h (a.toReal / 2) (half_pos hpos)] with x hx
    exact hx.trans (((ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)).trans_eq
      (ENNReal.ofReal_toReal ha_top))
/-! ### Section 1: Volterra-Type Integral Operators and Integration by Parts -/
section OperatorsAndIBP
/-- Volterra-type integral operator
$(J_g f)(z) = \int_0^1 f((1 - t) z_0 + t z) g'((1 - t) z_0 + t z)(z - z_0)\,\mathrm{d}t$. -/
noncomputable def uhpVolterraJ (z₀ : ℂ) (g f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f ((1 - t) • z₀ + t • z) * deriv g ((1 - t) • z₀ + t • z) * (z - z₀)
/-- Companion Volterra-type integral operator
$(I_g f)(z) = \int_0^1 f'((1 - t) z_0 + t z) g((1 - t) z_0 + t z)(z - z_0)\,\mathrm{d}t$. -/
noncomputable def uhpVolterraI (z₀ : ℂ) (g f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, deriv f ((1 - t) • z₀ + t • z) * g ((1 - t) • z₀ + t • z) * (z - z₀)
/-- Pointwise multiplication operator $(M_g f)(z) = g(z) f(z)$. -/
def uhpMult (g f : ℂ → ℂ) (z : ℂ) : ℂ := g z * f z

theorem uhpVolterraJ_def (z₀ : ℂ) (g f : ℂ → ℂ) : uhpVolterraJ z₀ g f = fun z ↦
    ∫ t in (0 : ℝ)..1, f ((1 - t) • z₀ + t • z) * deriv g ((1 - t) • z₀ + t • z) * (z - z₀) := rfl
theorem uhpVolterraJ_apply (z₀ : ℂ) (g f : ℂ → ℂ) (z : ℂ) : uhpVolterraJ z₀ g f z =
    ∫ t in (0 : ℝ)..1, f ((1 - t) • z₀ + t • z) * deriv g ((1 - t) • z₀ + t • z) * (z - z₀) := rfl
theorem uhpVolterraI_def (z₀ : ℂ) (g f : ℂ → ℂ) : uhpVolterraI z₀ g f = fun z ↦
    ∫ t in (0 : ℝ)..1, deriv f ((1 - t) • z₀ + t • z) * g ((1 - t) • z₀ + t • z) * (z - z₀) := rfl
theorem uhpVolterraI_apply (z₀ : ℂ) (g f : ℂ → ℂ) (z : ℂ) : uhpVolterraI z₀ g f z =
    ∫ t in (0 : ℝ)..1, deriv f ((1 - t) • z₀ + t • z) * g ((1 - t) • z₀ + t • z) * (z - z₀) := rfl
theorem uhpMult_def (g f : ℂ → ℂ) : uhpMult g f = fun z ↦ g z * f z := rfl
@[simp, grind =] theorem uhpMult_apply (g f : ℂ → ℂ) (z : ℂ) : uhpMult g f z = g z * f z := rfl
@[simp, grind =] theorem uhpVolterraJ_self (z₀ : ℂ) (g f : ℂ → ℂ) :
    uhpVolterraJ z₀ g f z₀ = 0 := by simp [uhpVolterraJ_apply]
@[simp, grind =] theorem uhpVolterraI_self (z₀ : ℂ) (g f : ℂ → ℂ) :
    uhpVolterraI z₀ g f z₀ = 0 := by simp [uhpVolterraI_apply]
@[simp] theorem uhpVolterraJ_zero (z₀ : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    uhpVolterraJ z₀ g 0 z = 0 := by simp [uhpVolterraJ_apply]
@[simp] theorem uhpVolterraI_zero (z₀ : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    uhpVolterraI z₀ g 0 z = 0 := by simp [uhpVolterraI_apply]
theorem uhpMult_zero (g : ℂ → ℂ) (z : ℂ) : uhpMult g 0 z = 0 := by simp
@[simp] theorem uhpVolterraJ_neg (z₀ : ℂ) (g f : ℂ → ℂ) (z : ℂ) :
    uhpVolterraJ z₀ g (-f) z = -uhpVolterraJ z₀ g f z := by
  simp only [uhpVolterraJ_apply, Pi.neg_apply, neg_mul, intervalIntegral.integral_neg]
@[simp] theorem uhpVolterraI_neg (z₀ : ℂ) (g f : ℂ → ℂ) (z : ℂ) :
    uhpVolterraI z₀ g (-f) z = -uhpVolterraI z₀ g f z := by
  simp only [uhpVolterraI_apply, show (-f : ℂ → ℂ) = fun w ↦ -f w from rfl, deriv.fun_neg,
    neg_mul, intervalIntegral.integral_neg]
theorem uhpMult_neg (g f : ℂ → ℂ) (z : ℂ) :
    uhpMult g (-f) z = -uhpMult g f z := by simp [mul_neg]
@[simp] theorem uhpVolterraJ_smul (z₀ : ℂ) (g : ℂ → ℂ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    uhpVolterraJ z₀ g (c • f) z = c * uhpVolterraJ z₀ g f z := by
  simp only [uhpVolterraJ_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact intervalIntegral.integral_smul c _
@[simp] theorem uhpVolterraI_smul (z₀ : ℂ) (g : ℂ → ℂ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    uhpVolterraI z₀ g (c • f) z = c * uhpVolterraI z₀ g f z := by
  simp only [uhpVolterraI_apply, show (c • f : ℂ → ℂ) = fun w ↦ c * f w from rfl,
    deriv_const_mul_field, mul_assoc]; exact intervalIntegral.integral_smul c _
theorem uhpMult_smul (g : ℂ → ℂ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    uhpMult g (c • f) z = c * uhpMult g f z := by
  simp only [uhpMult_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem uhpMult_add (g f₁ f₂ : ℂ → ℂ) (z : ℂ) :
    uhpMult g (f₁ + f₂) z = uhpMult g f₁ z + uhpMult g f₂ z := by simp [mul_add]
theorem uhpMult_sub (g f₁ f₂ : ℂ → ℂ) (z : ℂ) :
    uhpMult g (f₁ - f₂) z = uhpMult g f₁ z - uhpMult g f₂ z := by simp [mul_sub]
theorem uhpVolterraJ_congr_uhp {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g₁ g₂ f₁ f₂ : ℂ → ℂ} (hg : Set.EqOn g₁ g₂ UpperHalfPlane.upperHalfPlaneSet)
    (hf : Set.EqOn f₁ f₂ UpperHalfPlane.upperHalfPlaneSet) :
    Set.EqOn (uhpVolterraJ z₀ g₁ f₁) (uhpVolterraJ z₀ g₂ f₂) UpperHalfPlane.upperHalfPlaneSet :=
  fun z hz ↦ intervalIntegral.integral_congr fun t ht ↦ by
    have hmem := segment_mem_uhp hz₀ hz ht; rw [hf hmem, deriv_eq_of_eqOn_uhp hg hmem]
theorem uhpVolterraI_congr_uhp {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {g₁ g₂ f₁ f₂ : ℂ → ℂ} (hg : Set.EqOn g₁ g₂ UpperHalfPlane.upperHalfPlaneSet)
    (hf : Set.EqOn f₁ f₂ UpperHalfPlane.upperHalfPlaneSet) :
    Set.EqOn (uhpVolterraI z₀ g₁ f₁) (uhpVolterraI z₀ g₂ f₂) UpperHalfPlane.upperHalfPlaneSet :=
  fun z hz ↦ intervalIntegral.integral_congr fun t ht ↦ by
    have hmem := segment_mem_uhp hz₀ hz ht; rw [hg hmem, deriv_eq_of_eqOn_uhp hf hmem]
theorem uhpMult_congr_uhp {g₁ g₂ f₁ f₂ : ℂ → ℂ}
    (hg : Set.EqOn g₁ g₂ UpperHalfPlane.upperHalfPlaneSet)
    (hf : Set.EqOn f₁ f₂ UpperHalfPlane.upperHalfPlaneSet) :
    Set.EqOn (uhpMult g₁ f₁) (uhpMult g₂ f₂) UpperHalfPlane.upperHalfPlaneSet :=
  fun z hz ↦ by simp only [uhpMult_apply, hg hz, hf hz]
private lemma intervalIntegrable_segment_mul {z₀ z : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    {h : ℂ → ℂ} (hh : ContinuousOn h UpperHalfPlane.upperHalfPlaneSet) :
    IntervalIntegrable (fun t : ℝ ↦ h ((1 - t) • z₀ + t • z) * (z - z₀)) volume 0 1 :=
  ((hh.comp (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) • z₀ + t • z).continuousOn fun _ ht ↦
    segment_mem_uhp hz₀ hz (by rwa [Set.uIcc_of_le zero_le_one])).mul
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
section UHPFixedBase
variable {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
include hz₀
theorem uhpVolterraJ_add {g f₁ f₂ : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf₁ : DifferentiableOn ℂ f₁ UpperHalfPlane.upperHalfPlaneSet)
    (hf₂ : DifferentiableOn ℂ f₂ UpperHalfPlane.upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    uhpVolterraJ z₀ g (f₁ + f₂) z = uhpVolterraJ z₀ g f₁ z + uhpVolterraJ z₀ g f₂ z := by
  have hdg := (hg.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn
  simp only [uhpVolterraJ_apply, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add (intervalIntegrable_segment_mul hz₀ hz
    (hf₁.continuousOn.mul hdg)) (intervalIntegrable_segment_mul hz₀ hz (hf₂.continuousOn.mul hdg))
theorem uhpVolterraJ_sub {g f₁ f₂ : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf₁ : DifferentiableOn ℂ f₁ UpperHalfPlane.upperHalfPlaneSet)
    (hf₂ : DifferentiableOn ℂ f₂ UpperHalfPlane.upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    uhpVolterraJ z₀ g (f₁ - f₂) z = uhpVolterraJ z₀ g f₁ z - uhpVolterraJ z₀ g f₂ z := by
  rw [sub_eq_add_neg, uhpVolterraJ_add hz₀ hg hf₁ hf₂.neg hz, uhpVolterraJ_neg, ← sub_eq_add_neg]
theorem uhpVolterraI_add {g f₁ f₂ : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf₁ : DifferentiableOn ℂ f₁ UpperHalfPlane.upperHalfPlaneSet)
    (hf₂ : DifferentiableOn ℂ f₂ UpperHalfPlane.upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    uhpVolterraI z₀ g (f₁ + f₂) z = uhpVolterraI z₀ g f₁ z + uhpVolterraI z₀ g f₂ z := by
  rw [show uhpVolterraI z₀ g (f₁ + f₂) z = ∫ t in (0 : ℝ)..1,
      (deriv f₁ ((1 - t) • z₀ + t • z) * g ((1 - t) • z₀ + t • z) * (z - z₀) +
        deriv f₂ ((1 - t) • z₀ + t • z) * g ((1 - t) • z₀ + t • z) * (z - z₀)) from
    intervalIntegral.integral_congr fun t ht ↦ by
      have hmem := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (segment_mem_uhp hz₀ hz ht)
      rw [show (f₁ + f₂ : ℂ → ℂ) = fun w ↦ f₁ w + f₂ w from rfl,
        deriv_fun_add (hf₁.differentiableAt hmem) (hf₂.differentiableAt hmem)]; ring]
  exact intervalIntegral.integral_add
    (intervalIntegrable_segment_mul hz₀ hz
      ((hf₁.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn.mul hg.continuousOn))
    (intervalIntegrable_segment_mul hz₀ hz
      ((hf₂.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn.mul hg.continuousOn))
theorem uhpVolterraI_sub {g f₁ f₂ : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf₁ : DifferentiableOn ℂ f₁ UpperHalfPlane.upperHalfPlaneSet)
    (hf₂ : DifferentiableOn ℂ f₂ UpperHalfPlane.upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    uhpVolterraI z₀ g (f₁ - f₂) z = uhpVolterraI z₀ g f₁ z - uhpVolterraI z₀ g f₂ z := by
  rw [sub_eq_add_neg, uhpVolterraI_add hz₀ hg hf₁ hf₂.neg hz, uhpVolterraI_neg, ← sub_eq_add_neg]
/-- Complex differentiability of the segment primitive via existence of a holomorphic
primitive on the convex upper half-plane and the fundamental theorem of calculus. -/
theorem hasDerivAt_uhpSegmentIntegral {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h UpperHalfPlane.upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1, h ((1 - t) • z₀ + t • w) * (w - z₀)) (h z) z := by
  obtain ⟨H, hH⟩ := TauCeti.Contour.isExactOn_of_starConvex
    UpperHalfPlane.isOpen_upperHalfPlaneSet (uhp_convex.starConvex hz₀) hh
  refine ((hH z hz).sub_const (H z₀)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz) fun w hw ↦ ?_)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ H ((1 - s) • z₀ + s • w))
      (h ((1 - t) • z₀ + t • w) * (w - z₀)) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℂ ↦ (1 - s) * z₀ + s * w) (w - z₀) (t : ℂ) :=
      ((((hasDerivAt_const (t : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id' (t : ℂ))).mul_const
        z₀).fun_add ((hasDerivAt_id' (t : ℂ)).mul_const w)).congr_deriv (by ring)
    have hpt : (1 - (t : ℂ)) * z₀ + (t : ℂ) * w = (1 - t) • z₀ + t • w := by
      simp [Complex.real_smul]
    simpa only [Function.comp_def, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      using ((hH _ (hpt ▸ segment_mem_uhp hz₀ hw ht)).comp (t : ℂ) hline).comp_ofReal
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_segment_mul hz₀ hw hh.continuousOn)
theorem differentiableOn_uhpSegmentIntegral {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h UpperHalfPlane.upperHalfPlaneSet) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1, h ((1 - t) • z₀ + t • w) * (w - z₀))
      UpperHalfPlane.upperHalfPlaneSet :=
  fun _ hz ↦ (hasDerivAt_uhpSegmentIntegral hz₀ hh hz).differentiableAt.differentiableWithinAt
theorem hasDerivAt_uhpVolterraJ {g f : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasDerivAt (uhpVolterraJ z₀ g f) (f z * deriv g z) z :=
  hasDerivAt_uhpSegmentIntegral hz₀ (hf.mul (hg.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet)) hz
theorem differentiableOn_uhpVolterraJ {g f : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) :
    DifferentiableOn ℂ (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet :=
  fun _ hz ↦ (hasDerivAt_uhpVolterraJ hz₀ hg hf hz).differentiableAt.differentiableWithinAt
theorem deriv_uhpVolterraJ {g f : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    deriv (uhpVolterraJ z₀ g f) z = f z * deriv g z := (hasDerivAt_uhpVolterraJ hz₀ hg hf hz).deriv
theorem hasDerivAt_uhpVolterraI {g f : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasDerivAt (uhpVolterraI z₀ g f) (deriv f z * g z) z :=
  hasDerivAt_uhpSegmentIntegral hz₀ ((hf.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).mul hg) hz
theorem differentiableOn_uhpVolterraI {g f : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) :
    DifferentiableOn ℂ (uhpVolterraI z₀ g f) UpperHalfPlane.upperHalfPlaneSet :=
  fun _ hz ↦ (hasDerivAt_uhpVolterraI hz₀ hg hf hz).differentiableAt.differentiableWithinAt
theorem deriv_uhpVolterraI {g f : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    deriv (uhpVolterraI z₀ g f) z = deriv f z * g z := (hasDerivAt_uhpVolterraI hz₀ hg hf hz).deriv

/-- **Integration-by-parts identity** on `UpperHalfPlane.upperHalfPlaneSet`:
$J_g f + I_g f = M_g f - f(z_0) g(z_0)$. -/
theorem uhpVolterraJ_add_uhpVolterraI {g f : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) :
    Set.EqOn (fun z ↦ uhpVolterraJ z₀ g f z + uhpVolterraI z₀ g f z)
      (fun z ↦ uhpMult g f z - f z₀ * g z₀) UpperHalfPlane.upperHalfPlaneSet := by
  let φ : ℂ → ℂ := fun z ↦
    uhpVolterraJ z₀ g f z + uhpVolterraI z₀ g f z - (uhpMult g f z - f z₀ * g z₀)
  have hφ_deriv : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, HasDerivAt φ 0 z := fun z hz ↦ by
    have hmem := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz
    have hmult : HasDerivAt (uhpMult g f) (deriv g z * f z + g z * deriv f z) z := by
      simpa only [uhpMult_def] using
        (hg.differentiableAt hmem).hasDerivAt.fun_mul (hf.differentiableAt hmem).hasDerivAt
    exact (((hasDerivAt_uhpVolterraJ hz₀ hg hf hz).add
      (hasDerivAt_uhpVolterraI hz₀ hg hf hz)).sub
        (hmult.sub_const (f z₀ * g z₀))).congr_deriv (by ring)
  intro z hz
  exact sub_eq_zero.mp ((UpperHalfPlane.isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    uhp_convex.isPreconnected (fun w hw ↦ (hφ_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hφ_deriv w hw).deriv) hz hz₀).trans (by simp [φ, mul_comm]))
end UHPFixedBase
end OperatorsAndIBP

/-! ### Section 2: Boundedness, Compactness, and Sequential Compactness Criterion -/

section BoundednessAndCompactnessCriteria

/-- Predicate asserting `T : HalfPlaneHardyTwoSpace → ℂ → ℂ` maps `H^2(Π_+)` boundedly into
`B_∞(Π_+)`. -/
def IsBoundedHardyToBloch (T : HalfPlaneHardyTwoSpace → ℂ → ℂ) : Prop :=
  (∀ f : HalfPlaneHardyTwoSpace, IsBlochUHP (T f)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ f : HalfPlaneHardyTwoSpace,
      halfPlaneBlochENorm (T f) ≤ ENNReal.ofReal (C * ‖f‖)
theorem isBoundedHardyToBloch_def (T : HalfPlaneHardyTwoSpace → ℂ → ℂ) :
    IsBoundedHardyToBloch T = ((∀ f : HalfPlaneHardyTwoSpace, IsBlochUHP (T f)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f : HalfPlaneHardyTwoSpace,
        halfPlaneBlochENorm (T f) ≤ ENNReal.ofReal (C * ‖f‖)) := rfl
theorem isBoundedHardyToBloch_iff {T : HalfPlaneHardyTwoSpace → ℂ → ℂ} :
    IsBoundedHardyToBloch T ↔ (∀ f : HalfPlaneHardyTwoSpace, IsBlochUHP (T f)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f : HalfPlaneHardyTwoSpace,
        halfPlaneBlochENorm (T f) ≤ ENNReal.ofReal (C * ‖f‖) := Iff.rfl
private lemma isBoundedHardyToBloch_of_exists_clm {T : HalfPlaneHardyTwoSpace → ℂ → ℂ}
    (hL : ∃ L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace,
      ∀ f : HalfPlaneHardyTwoSpace, Set.EqOn (L f) (T f) UpperHalfPlane.upperHalfPlaneSet) :
    IsBoundedHardyToBloch T := by
  obtain ⟨L, hLT⟩ := hL
  refine ⟨fun f ↦ (L f).isBlochUHP.congr (hLT f), ‖L‖ + 1, by positivity, fun f ↦ ?_⟩
  rw [← halfPlaneBlochENorm_congr_on_uhp (hLT f),
    ← HalfPlaneBlochSpace.coe_norm_eq_halfPlaneBlochENorm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((L.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)))
/-- Equivalence between `IsBoundedHardyToBloch T` and existence of a continuous linear map
`L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace` representing `T` on `Π_+`. -/
theorem isBoundedHardyToBloch_iff_exists_clm {T : HalfPlaneHardyTwoSpace → ℂ → ℂ}
    (hadd : ∀ f₁ f₂ : HalfPlaneHardyTwoSpace,
      Set.EqOn (T (f₁ + f₂)) (fun z ↦ T f₁ z + T f₂ z) UpperHalfPlane.upperHalfPlaneSet)
    (hsmul : ∀ (c : ℂ) (f : HalfPlaneHardyTwoSpace),
      Set.EqOn (T (c • f)) (fun z ↦ c * T f z) UpperHalfPlane.upperHalfPlaneSet) :
    IsBoundedHardyToBloch T ↔
      ∃ L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace,
        ∀ f : HalfPlaneHardyTwoSpace, Set.EqOn (L f) (T f) UpperHalfPlane.upperHalfPlaneSet := by
  refine ⟨fun ⟨hbloch, C, hC, hbound⟩ ↦ ?_, isBoundedHardyToBloch_of_exists_clm⟩
  let L₀ : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace :=
    { toFun := fun f ↦ HalfPlaneBlochSpace.mkOfIsBlochUHP (T f) (hbloch f)
      map_add' := fun f₁ f₂ ↦ HalfPlaneBlochSpace.ext_on_uhp fun z hz ↦ by
        simp only [HalfPlaneBlochSpace.add_apply, HalfPlaneBlochSpace.mkOfIsBlochUHP_of_mem _ _ hz]
        exact hadd f₁ f₂ hz
      map_smul' := fun c f ↦ HalfPlaneBlochSpace.ext_on_uhp fun z hz ↦ by
        dsimp; simp only [HalfPlaneBlochSpace.mkOfIsBlochUHP_of_mem _ _ hz]; exact hsmul c f hz }
  refine ⟨L₀.mkContinuous C fun f ↦ (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC.le (norm_nonneg f))).mp ?_, fun f z hz ↦
      HalfPlaneBlochSpace.mkOfIsBlochUHP_of_mem (T f) (hbloch f) hz⟩
  rw [ofReal_norm, HalfPlaneBlochSpace.coe_norm_eq_halfPlaneBlochENorm,
    halfPlaneBlochENorm_congr_on_uhp fun z hz ↦ by
      change (HalfPlaneBlochSpace.mkOfIsBlochUHP (T f) (hbloch f)) z = T f z
      exact HalfPlaneBlochSpace.mkOfIsBlochUHP_of_mem (T f) (hbloch f) hz]
  exact hbound f
/-- Predicate asserting `T : HalfPlaneHardyTwoSpace → ℂ → ℂ` acts as a compact linear operator
from `H^2(Π_+)` into `B_∞(Π_+)`. -/
def IsCompactHardyToBloch (T : HalfPlaneHardyTwoSpace → ℂ → ℂ) : Prop :=
  ∃ L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace,
    (∀ f : HalfPlaneHardyTwoSpace, Set.EqOn (L f) (T f) UpperHalfPlane.upperHalfPlaneSet) ∧
      IsCompactOperator L
theorem isCompactHardyToBloch_def (T : HalfPlaneHardyTwoSpace → ℂ → ℂ) :
    IsCompactHardyToBloch T = (∃ L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace,
      (∀ f : HalfPlaneHardyTwoSpace, Set.EqOn (L f) (T f) UpperHalfPlane.upperHalfPlaneSet) ∧
        IsCompactOperator L) := rfl
theorem isCompactHardyToBloch_iff {T : HalfPlaneHardyTwoSpace → ℂ → ℂ} :
    IsCompactHardyToBloch T ↔ ∃ L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace,
      (∀ f : HalfPlaneHardyTwoSpace, Set.EqOn (L f) (T f) UpperHalfPlane.upperHalfPlaneSet) ∧
        IsCompactOperator L := Iff.rfl
theorem IsCompactHardyToBloch.isBoundedHardyToBloch {T : HalfPlaneHardyTwoSpace → ℂ → ℂ}
    (hT : IsCompactHardyToBloch T) : IsBoundedHardyToBloch T :=
  let ⟨L, hL, _⟩ := hT; isBoundedHardyToBloch_of_exists_clm ⟨L, hL⟩
theorem isCompactHardyToBloch_iff_exists_clm_isCompact_closure_image_ball
    {T : HalfPlaneHardyTwoSpace → ℂ → ℂ} {r : ℝ} (hr : 0 < r) :
    IsCompactHardyToBloch T ↔ ∃ L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace,
      (∀ f : HalfPlaneHardyTwoSpace, Set.EqOn (L f) (T f) UpperHalfPlane.upperHalfPlaneSet) ∧
        IsCompact (closure (L '' Metric.ball 0 r)) :=
  exists_congr fun L ↦ and_congr_right fun _ ↦ isCompactOperator_iff_isCompact_closure_image_ball
    (L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace) hr
private lemma isLocallyBoundedOn_of_bounded_hardy {u : ℕ → HalfPlaneHardyTwoSpace} {M : ℝ}
    (hM : ∀ n : ℕ, ‖u n‖ ≤ M) :
    TauCeti.IsLocallyBoundedOn (fun n z ↦ u n z) UpperHalfPlane.upperHalfPlaneSet := by
  rw [TauCeti.isLocallyBoundedOn_def]; intro K hK_sub hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ hz ↦ False.elim hz⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne Complex.continuous_im.continuousOn
  have hy₀ : 0 < z₀.im := hK_sub hz₀
  refine ⟨(2 / Real.sqrt Real.pi) * max M 0 / z₀.im ^ (1 / 2 : ℝ), fun n z hz ↦ ?_⟩
  exact ((u n).norm_apply_le (hK_sub hz)).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((hM n).trans (le_max_left M 0))
      (by positivity)) (Real.rpow_pos_of_pos (hK_sub hz) _).le).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hy₀ _)
        (Real.rpow_le_rpow hy₀.le (hmin hz) (by norm_num : (0 : ℝ) ≤ 1 / 2))))
private lemma hardy_limit_of_montel {u : ℕ → HalfPlaneHardyTwoSpace} {M : ℝ}
    (hM : ∀ n : ℕ, ‖u n‖ ≤ M) {f₀ : ℂ → ℂ} {φ : ℕ → ℕ}
    (hconv : TendstoLocallyUniformlyOn (fun n z ↦ u (φ n) z) f₀ atTop
      UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneHardyTwoENormSq f₀ ≤ ENNReal.ofReal (M ^ 2) := by
  rw [halfPlaneHardyTwoENormSq_le_iff]; intro y hy
  rw [lintegral_congr fun x : ℝ ↦ (ENNReal.Tendsto.pow (n := 2)
    ((continuous_eNorm.tendsto _).comp (hconv.tendsto_at
      (show 0 < ((x : ℂ) + (y : ℂ) * I).im by simpa using hy)))).liminf_eq.symm]
  exact le_trans (lintegral_liminf_le fun k ↦ ((((u (φ k)).continuousOn.comp_continuous
    (continuous_ofReal.add continuous_const) fun x ↦ by
      change 0 < ((x : ℂ) + (y : ℂ) * I).im; simpa using hy).measurable).eNorm).pow_const 2)
    (liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ by
      refine (lintegral_slice_le_halfPlaneHardyTwoENormSq (u (φ k)) hy).trans ?_
      rw [← HalfPlaneHardyTwoSpace.ofReal_norm_sq]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM (φ k)) 2)).frequently)

/-- **Sequential compactness criterion for continuous linear operators**
`L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace`. -/
theorem isCompactOperator_iff_tendsto_zero_of_weak_continuous
    (L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace)
    (hL : ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
      TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet →
      Tendsto (fun n ↦ L (f n) Complex.I) atTop (𝓝 0) ∧
        ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
          Tendsto (fun n ↦ deriv (L (f n)) z) atTop (𝓝 0)) :
    IsCompactOperator L ↔
      ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
        TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet →
        Tendsto (fun n ↦ ‖L (f n)‖) atTop (𝓝 0) := by
  constructor
  · intro hcomp f hbdd hloc; by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot; obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop
      (Filter.frequently_atTop.mpr fun N ↦ let ⟨n, hn, hd⟩ := hfreq N; ⟨n, hn, by
        simpa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] using hd⟩)
    obtain ⟨ψ, -, θ, hθ_mono, hθ_conv⟩ :=
      (isCompact_iff_isSeqCompact.mp (hcomp.isCompact_closure_image_of_bounded hbdd))
        (fun k ↦ subset_closure ⟨f (φ k), ⟨φ k, rfl⟩, rfl⟩)
    obtain ⟨hI_lim, hderiv_lim⟩ := hL f hbdd hloc
    have hI_ψ : ψ Complex.I = 0 := tendsto_nhds_unique
      (((HalfPlaneBlochSpace.evalCLM (by simp : (0 : ℝ) < Complex.I.im)).continuous.tendsto
        ψ).comp hθ_conv) (hI_lim.comp (hφ_mono.tendsto_atTop.comp hθ_mono.tendsto_atTop))
    have hsem_ψ : ψ.seminorm = 0 := le_antisymm ((ψ.seminorm_le_iff (C := 0)).mpr fun z hz ↦ by
      have hdz : deriv ψ z = 0 := tendsto_nhds_unique
        (((HalfPlaneBlochSpace.derivEvalCLM hz).continuous.tendsto ψ).comp hθ_conv)
        ((hderiv_lim z hz).comp (hφ_mono.tendsto_atTop.comp hθ_mono.tendsto_atTop))
      simp [hdz]) ψ.seminorm_nonneg
    have hψ_norm : ‖ψ‖ = 0 := by rw [HalfPlaneBlochSpace.norm_def, hI_ψ, hsem_ψ]; simp
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (by simpa [hψ_norm] using hθ_conv.norm) ε hε
    linarith [hφ_ge (θ m), show ‖L (f (φ (θ m)))‖ < ε by
      simpa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] using hm m le_rfl]
  · intro hseq_lim
    change IsCompactOperator (L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace)
    rw [isCompactOperator_iff_isCompact_closure_image_ball
      (L : HalfPlaneHardyTwoSpace →ₗ[ℂ] HalfPlaneBlochSpace) zero_lt_one,
      isCompact_iff_isSeqCompact]
    intro v hv
    have hu_ex : ∀ n : ℕ, ∃ u ∈ Metric.ball (0 : HalfPlaneHardyTwoSpace) 1,
        dist (v n) (L u) < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨_, ⟨u, hu, rfl⟩, hd⟩ :=
        Metric.mem_closure_iff.mp (hv n) (1 / ((n : ℝ) + 1)) (by positivity); exact ⟨u, hu, hd⟩
    choose u hu_ball hu_dist using hu_ex
    have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ 1 := fun n ↦
      (by simpa [dist_zero_right] using hu_ball n : ‖u n‖ < 1).le
    obtain ⟨φ, f₀, hφ_mono, hf₀_diff, hconv⟩ := TauCeti.montel
      UpperHalfPlane.isOpen_upperHalfPlaneSet (fun n ↦ (u n).differentiableOn)
      (isLocallyBoundedOn_of_bounded_hardy hu_norm)
    let f := HalfPlaneHardyTwoSpace.mkOfDifferentiableOn f₀ hf₀_diff
      ((hardy_limit_of_montel hu_norm hconv).trans_lt ENNReal.ofReal_lt_top)
    have hLu_conv : Tendsto (fun k ↦ L (u (φ k))) atTop (𝓝 (L f)) := by
      have hLh : Tendsto (fun k ↦ L (u (φ k)) - L f) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine (hseq_lim (fun k ↦ u (φ k) - f) ((Metric.isBounded_iff_subset_closedBall _).mpr
          ⟨1 + ‖f‖, by
            rintro _ ⟨k, rfl⟩; rw [mem_closedBall, dist_zero_right]
            exact (norm_sub_le (u (φ k)) f).trans (add_le_add (hu_norm (φ k)) le_rfl)⟩)
          ?_).congr fun k ↦ by simp
        rw [tendstoLocallyUniformlyOn_iff_forall_isCompact UpperHalfPlane.isOpen_upperHalfPlaneSet]
          at hconv ⊢
        intro K hKsub hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
        filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hconv K hKsub hK)) ε hε] with k hk z hz
        rw [Pi.zero_apply, dist_zero_left, HalfPlaneHardyTwoSpace.sub_apply,
          HalfPlaneHardyTwoSpace.mkOfDifferentiableOn_apply_of_mem f₀ hf₀_diff _
            (hKsub hz), ← dist_eq_norm, dist_comm]; exact hk z hz
      simpa only [sub_add_cancel, zero_add] using hLh.add (tendsto_const_nhds (x := L f))
    have hv_conv : Tendsto (fun k ↦ v (φ k)) atTop (𝓝 (L f)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hLu_conv (ε / 2) (half_pos hε)
      obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
        hφ_mono.tendsto_atTop) (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)))
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have hk2 := hK₂ k ((le_max_right K₁ K₂).trans hk); dsimp only [Function.comp_apply] at hk2
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)] at hk2
      exact (dist_triangle _ _ _).trans_lt (by
        linarith [hu_dist (φ k), hk2, hK₁ k ((le_max_left K₁ K₂).trans hk)])
    exact ⟨L f, mem_closure_of_tendsto hLu_conv
      (Eventually.of_forall fun k ↦ ⟨u (φ k), hu_ball (φ k), rfl⟩), φ, hφ_mono, hv_conv⟩
private lemma norm_segment_integral_I_le {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet)
    {u : ℂ → ℂ} {A : ℝ} (hu_c : ContinuousOn u UpperHalfPlane.upperHalfPlaneSet)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u ((1 - t) • z₀ + t • Complex.I)‖ ≤ A) :
    ‖∫ t in (0 : ℝ)..1, u ((1 - t) • z₀ + t • Complex.I) * (Complex.I - z₀)‖ ≤
      A * ‖Complex.I - z₀‖ := by
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖u ((1 - t) • z₀ + t • Complex.I) * (Complex.I - z₀)‖)
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ((hu_c.comp (by fun_prop : Continuous fun t : ℝ ↦
      (1 - t) • z₀ + t • Complex.I).continuousOn fun _ ht ↦
      segment_mem_uhp hz₀ hI (by rwa [Set.uIcc_of_le zero_le_one])).mul continuousOn_const).norm
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one hcont.intervalIntegrable
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ A * ‖Complex.I - z₀‖)
        volume 0 1) fun t ht ↦ ?_).trans_eq (by simp))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hu t ht) (norm_nonneg _)
private lemma tendsto_segment_integral_I_zero {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {F : ℕ → ℂ → ℂ} {v : ℂ → ℂ}
    (hF_c : ∀ n : ℕ, ContinuousOn (F n) UpperHalfPlane.upperHalfPlaneSet)
    (hv_c : ContinuousOn v UpperHalfPlane.upperHalfPlaneSet)
    (hloc : TendstoLocallyUniformlyOn (fun n z ↦ F n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet) :
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1,
      F n ((1 - t) • z₀ + t • Complex.I) * v ((1 - t) • z₀ + t • Complex.I) * (Complex.I - z₀))
      atTop (𝓝 0) := by
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
  obtain ⟨hS_comp, hS_sub⟩ := isCompact_segment_uhp hz₀ hI
  obtain ⟨G, hG⟩ := (hS_comp.image_of_continuousOn (hv_c.mono hS_sub).norm).bddAbove
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact UpperHalfPlane.isOpen_upperHalfPlaneSet).mp
      hloc _ hS_sub hS_comp) (ε / (‖Complex.I - z₀‖ * max G 0 + 1)) (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle := norm_segment_integral_I_le hz₀ (u := fun ζ ↦ F n ζ * v ζ)
    (A := (ε / (‖Complex.I - z₀‖ * max G 0 + 1)) * max G 0) ((hF_c n).mul hv_c) fun t ht ↦ by
      rw [norm_mul]; exact mul_le_mul (by simpa [dist_zero_left] using (hN n hn _ ⟨t, ht, rfl⟩).le)
        ((hG ⟨_, ⟨t, ht, rfl⟩, rfl⟩).trans (le_max_left G 0)) (norm_nonneg _) (by positivity)
  have hden : 0 < ‖Complex.I - z₀‖ * max G 0 + 1 := by positivity
  have hlt : (ε / (‖Complex.I - z₀‖ * max G 0 + 1)) * max G 0 * ‖Complex.I - z₀‖ < ε := by
    rw [show (ε / (‖Complex.I - z₀‖ * max G 0 + 1)) * max G 0 * ‖Complex.I - z₀‖ =
      ε * (‖Complex.I - z₀‖ * max G 0 / (‖Complex.I - z₀‖ * max G 0 + 1)) by ring]
    exact (mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) hε).trans_eq (mul_one ε)
  simpa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _), mul_assoc] using hle.trans_lt hlt
private lemma tendsto_uhpVolterraJ_weak_of_loc {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet) {f : ℕ → HalfPlaneHardyTwoSpace}
    (hloc : TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet) :
    Tendsto (fun n ↦ uhpVolterraJ z₀ g (f n) Complex.I) atTop (𝓝 0) ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        Tendsto (fun n ↦ deriv (uhpVolterraJ z₀ g (f n)) z) atTop (𝓝 0) :=
  ⟨tendsto_segment_integral_I_zero hz₀ (fun n ↦ (f n).continuousOn)
      (hg.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn hloc, fun z hz ↦ by
    simp_rw [deriv_uhpVolterraJ hz₀ hg (f _).differentiableOn hz]
    simpa using (hloc.tendsto_at hz).mul_const (deriv g z)⟩
private lemma tendsto_uhpVolterraI_weak_of_loc {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet) {f : ℕ → HalfPlaneHardyTwoSpace}
    (hloc : TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet) :
    Tendsto (fun n ↦ uhpVolterraI z₀ g (f n) Complex.I) atTop (𝓝 0) ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        Tendsto (fun n ↦ deriv (uhpVolterraI z₀ g (f n)) z) atTop (𝓝 0) := by
  have hdloc : TendstoLocallyUniformlyOn (fun n z ↦ deriv (f n) z) 0 atTop
      UpperHalfPlane.upperHalfPlaneSet := by
    have h := hloc.deriv (Eventually.of_forall fun n ↦ (f n).differentiableOn)
      UpperHalfPlane.isOpen_upperHalfPlaneSet
    change TendstoLocallyUniformlyOn (fun n z ↦ deriv (f n) z)
      (deriv (fun _ : ℂ ↦ (0 : ℂ))) atTop UpperHalfPlane.upperHalfPlaneSet at h
    rwa [deriv_const'] at h
  exact ⟨tendsto_segment_integral_I_zero hz₀
      (fun n ↦ ((f n).differentiableOn.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn)
      hg.continuousOn hdloc, fun z hz ↦ by
    simp_rw [deriv_uhpVolterraI hz₀ hg (f _).differentiableOn hz]
    simpa using (hdloc.tendsto_at hz).mul_const (g z)⟩
private lemma tendstoLocallyUniformlyOn_of_norm_tendsto_zero {u : ℕ → HalfPlaneHardyTwoSpace}
    (hu : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n z ↦ u n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact UpperHalfPlane.isOpen_upperHalfPlaneSet]
  intro K hK_sub hK; rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne Complex.continuous_im.continuousOn
  have hy₀ : 0 < z₀.im := hK_sub hz₀
  set C : ℝ := (2 / Real.sqrt Real.pi) / z₀.im ^ (1 / 2 : ℝ); have hC : 0 < C := by positivity
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (ε / C) (div_pos hε hC)
  filter_upwards [eventually_ge_atTop N] with n hn z hz
  have hnorm : ‖u n‖ < ε / C := by
    simpa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] using hN n hn
  rw [Pi.zero_apply, dist_zero_left]
  calc ‖u n z‖ ≤ (2 / Real.sqrt Real.pi) * (‖u n‖ / z.im ^ (1 / 2 : ℝ)) := by
        simpa only [mul_div_assoc] using (u n).norm_apply_le (hK_sub hz)
    _ ≤ C * ‖u n‖ := by
        have hp := Real.rpow_le_rpow hy₀.le (hmin hz) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _)
          (Real.rpow_pos_of_pos hy₀ _) hp) (by positivity)).trans_eq (by dsimp [C]; ring)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hnorm hC
    _ = ε := mul_div_cancel₀ ε hC.ne'
private lemma isBoundedHardyToBloch_of_tendsto_zero {T : HalfPlaneHardyTwoSpace → ℂ → ℂ}
    (hdiff : ∀ f : HalfPlaneHardyTwoSpace,
      DifferentiableOn ℂ (T f) UpperHalfPlane.upperHalfPlaneSet)
    (hzero : Set.EqOn (T 0) 0 UpperHalfPlane.upperHalfPlaneSet)
    (hsmul : ∀ (c : ℂ) (f : HalfPlaneHardyTwoSpace),
      Set.EqOn (T (c • f)) (fun z ↦ c * T f z) UpperHalfPlane.upperHalfPlaneSet)
    (hseq : ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
      TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet →
      Tendsto (fun n ↦ halfPlaneBlochENorm (T (f n))) atTop (𝓝 0)) :
    IsBoundedHardyToBloch T := by
  have hb_closed : ∀ (u : ℕ → HalfPlaneHardyTwoSpace) (M : ℝ), (∀ n, ‖u n‖ ≤ M) →
      Bornology.IsBounded (Set.range u) := fun u M hM ↦
    (Metric.isBounded_iff_subset_closedBall (0 : HalfPlaneHardyTwoSpace)).mpr ⟨M, by
      rintro _ ⟨n, rfl⟩; simpa [mem_closedBall, dist_zero_right] using hM n⟩
  have hsmul_enorm : ∀ (r : ℝ) (f : HalfPlaneHardyTwoSpace), 0 ≤ r →
      halfPlaneBlochENorm (T ((r : ℂ) • f)) = ENNReal.ofReal r * halfPlaneBlochENorm (T f) :=
    fun r f hr ↦ by
      rw [halfPlaneBlochENorm_congr_on_uhp (hsmul (r : ℂ) f),
        show (fun z ↦ (r : ℂ) * T f z) = (r : ℂ) • T f from rfl,
        halfPlaneBlochENorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]
  have hfin : ∀ f : HalfPlaneHardyTwoSpace, halfPlaneBlochENorm (T f) < ⊤ := fun f ↦ by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    let u : ℕ → HalfPlaneHardyTwoSpace := fun n ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • f
    have hu_n : ∀ n : ℕ, ‖u n‖ = (1 / ((n : ℝ) + 1)) * ‖f‖ := fun n ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hlim := hseq u (hb_closed u ‖f‖ fun n ↦ by
      rw [hu_n]; exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by positivity))
        (norm_nonneg _)).trans_eq (one_mul _))
      (tendstoLocallyUniformlyOn_of_norm_tendsto_zero (by
        simp_rw [hu_n]; simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖f‖))
    simp_rw [show ∀ n : ℕ, halfPlaneBlochENorm (T (u n)) = ⊤ from fun n ↦ by
      rw [hsmul_enorm _ f (by positivity), htop,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']] at hlim
    exact ENNReal.zero_ne_top (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  refine ⟨fun f ↦ isBlochUHP_iff_halfPlaneBlochESeminorm_lt_top.mpr ⟨hdiff f,
      lt_of_le_of_lt (by rw [halfPlaneBlochENorm_def]; exact le_add_self) (hfin f)⟩, ?_⟩
  by_contra hnot; push Not at hnot
  choose g hg_gt using fun n : ℕ ↦ hnot ((n : ℝ) + 1) (by positivity)
  have hg_pos : ∀ n : ℕ, 0 < ‖g n‖ := fun n ↦ by
    by_contra hle
    have h0 : g n = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
    have hlt := hg_gt n; rw [h0, halfPlaneBlochENorm_congr_on_uhp hzero,
      halfPlaneBlochENorm_zero] at hlt; exact not_lt_zero hlt
  let u : ℕ → HalfPlaneHardyTwoSpace := fun n ↦ (((((n : ℝ) + 1) * ‖g n‖)⁻¹ : ℝ) : ℂ) • g n
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos : 0 < ((n : ℝ) + 1) * ‖g n‖ := mul_pos (by positivity) (hg_pos n)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    field_simp [hpos.ne', (hg_pos n).ne']
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (hseq u (hb_closed u 1 fun n ↦ by
    rw [hu_norm]; exact div_le_one_of_le₀ (by linarith) (by positivity))
    (tendstoLocallyUniformlyOn_of_norm_tendsto_zero (by
      simp_rw [hu_norm]; exact tendsto_one_div_add_atTop_nhds_zero_nat)) (Iio_mem_nhds zero_lt_one))
  have hpos : 0 < ((n : ℝ) + 1) * ‖g n‖ := mul_pos (by positivity) (hg_pos n)
  have hge_one : 1 ≤ halfPlaneBlochENorm (T (u n)) := by
    rw [hsmul_enorm _ (g n) (inv_nonneg.mpr hpos.le), show (1 : ℝ≥0∞) =
      ENNReal.ofReal (((n : ℝ) + 1) * ‖g n‖)⁻¹ * ENNReal.ofReal (((n : ℝ) + 1) * ‖g n‖) by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
          ENNReal.ofReal_one]]
    exact mul_le_mul_of_nonneg_left (hg_gt n).le bot_le
  exact not_le.mpr (hn n le_rfl) hge_one
private lemma isCompactOperator_clm_iff_of_weak {T : HalfPlaneHardyTwoSpace → ℂ → ℂ}
    (hweak : ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
      TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet →
      Tendsto (fun n ↦ T (f n) Complex.I) atTop (𝓝 0) ∧
        ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
          Tendsto (fun n ↦ deriv (T (f n)) z) atTop (𝓝 0))
    (L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace)
    (hL : ∀ f : HalfPlaneHardyTwoSpace,
      Set.EqOn (L f) (T f) UpperHalfPlane.upperHalfPlaneSet) :
    IsCompactOperator L ↔ ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
      TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet →
      Tendsto (fun n ↦ ‖L (f n)‖) atTop (𝓝 0) :=
  isCompactOperator_iff_tendsto_zero_of_weak_continuous L fun _ hbdd hloc ↦ by
    have hw := hweak _ hbdd hloc
    have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
    exact ⟨by simpa only [hL _ hI] using hw.1, fun z hz ↦ by
      simpa only [deriv_eq_of_eqOn_uhp (hL _) hz] using hw.2 z hz⟩
private lemma isCompactHardyToBloch_iff_tendsto_zero_aux {T : HalfPlaneHardyTwoSpace → ℂ → ℂ}
    (hdiff : ∀ f : HalfPlaneHardyTwoSpace,
      DifferentiableOn ℂ (T f) UpperHalfPlane.upperHalfPlaneSet)
    (hzero : Set.EqOn (T 0) 0 UpperHalfPlane.upperHalfPlaneSet)
    (hadd : ∀ f₁ f₂ : HalfPlaneHardyTwoSpace,
      Set.EqOn (T (f₁ + f₂)) (fun z ↦ T f₁ z + T f₂ z) UpperHalfPlane.upperHalfPlaneSet)
    (hsmul : ∀ (c : ℂ) (f : HalfPlaneHardyTwoSpace),
      Set.EqOn (T (c • f)) (fun z ↦ c * T f z) UpperHalfPlane.upperHalfPlaneSet)
    (hweak : ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
      TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet →
      Tendsto (fun n ↦ T (f n) Complex.I) atTop (𝓝 0) ∧
        ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
          Tendsto (fun n ↦ deriv (T (f n)) z) atTop (𝓝 0)) :
    IsCompactHardyToBloch T ↔
      ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
        TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet →
        Tendsto (fun n ↦ halfPlaneBlochENorm (T (f n))) atTop (𝓝 0) := by
  constructor
  · rintro ⟨L, hL, hcomp⟩ f hbdd hloc
    simp_rw [show ∀ n, halfPlaneBlochENorm (T (f n)) = ENNReal.ofReal ‖L (f n)‖ from fun n ↦ by
      rw [← halfPlaneBlochENorm_congr_on_uhp (hL (f n)),
        ← HalfPlaneBlochSpace.coe_norm_eq_halfPlaneBlochENorm, ofReal_norm]]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((isCompactOperator_clm_iff_of_weak hweak L hL).mp hcomp f hbdd hloc)).trans_eq (by simp)
  · intro hseq
    obtain ⟨L, hL⟩ := (isBoundedHardyToBloch_iff_exists_clm hadd hsmul).mp
      (isBoundedHardyToBloch_of_tendsto_zero hdiff hzero hsmul hseq)
    refine ⟨L, hL, (isCompactOperator_clm_iff_of_weak hweak L hL).mpr fun f hbdd hloc ↦ ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_ennreal_zero_iff.mp (hseq f hbdd hloc)) ε hε)
    refine ⟨N, fun n hn ↦ ?_⟩; have hlt := hN n hn
    rw [← halfPlaneBlochENorm_congr_on_uhp (hL (f n)),
      ← HalfPlaneBlochSpace.coe_norm_eq_halfPlaneBlochENorm, ← ofReal_norm] at hlt
    simpa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt

section VolterraCriteria

variable {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
  (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
include hz₀ hg

theorem isBoundedHardyToBloch_uhpVolterraJ_iff_exists_clm :
    IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) ↔
      ∃ L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace, ∀ f : HalfPlaneHardyTwoSpace,
        Set.EqOn (L f) (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet :=
  isBoundedHardyToBloch_iff_exists_clm
    (fun f₁ f₂ _ hz ↦ uhpVolterraJ_add hz₀ hg f₁.differentiableOn f₂.differentiableOn hz)
    (fun c f z _ ↦ uhpVolterraJ_smul z₀ g c f z)
theorem isBoundedHardyToBloch_uhpVolterraI_iff_exists_clm :
    IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) ↔
      ∃ L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace, ∀ f : HalfPlaneHardyTwoSpace,
        Set.EqOn (L f) (uhpVolterraI z₀ g f) UpperHalfPlane.upperHalfPlaneSet :=
  isBoundedHardyToBloch_iff_exists_clm
    (fun f₁ f₂ _ hz ↦ uhpVolterraI_add hz₀ hg f₁.differentiableOn f₂.differentiableOn hz)
    (fun c f z _ ↦ uhpVolterraI_smul z₀ g c f z)
theorem isCompactOperator_uhpVolterraJ_clm_iff_tendsto_zero
    (L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace) (hL : ∀ f : HalfPlaneHardyTwoSpace,
      Set.EqOn (L f) (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet) :
    IsCompactOperator L ↔
      ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
        TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet →
        Tendsto (fun n ↦ ‖L (f n)‖) atTop (𝓝 0) :=
  isCompactOperator_clm_iff_of_weak (fun _ _ hloc ↦ tendsto_uhpVolterraJ_weak_of_loc hz₀ hg hloc)
    L hL
theorem isCompactOperator_uhpVolterraI_clm_iff_tendsto_zero
    (L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace) (hL : ∀ f : HalfPlaneHardyTwoSpace,
      Set.EqOn (L f) (uhpVolterraI z₀ g f) UpperHalfPlane.upperHalfPlaneSet) :
    IsCompactOperator L ↔
      ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
        TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet →
        Tendsto (fun n ↦ ‖L (f n)‖) atTop (𝓝 0) :=
  isCompactOperator_clm_iff_of_weak (fun _ _ hloc ↦ tendsto_uhpVolterraI_weak_of_loc hz₀ hg hloc)
    L hL
/-- **Sequential compactness criterion for `uhpVolterraJ`** (without a `MapsInto` hypothesis). -/
theorem isCompactHardyToBloch_uhpVolterraJ_iff_tendsto_zero :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) ↔
      ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
        TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet →
        Tendsto (fun n ↦ halfPlaneBlochENorm (uhpVolterraJ z₀ g (f n))) atTop (𝓝 0) :=
  isCompactHardyToBloch_iff_tendsto_zero_aux
    (fun f ↦ differentiableOn_uhpVolterraJ hz₀ hg f.differentiableOn)
    (fun z _ ↦ uhpVolterraJ_zero z₀ g z)
    (fun f₁ f₂ _ hz ↦ uhpVolterraJ_add hz₀ hg f₁.differentiableOn f₂.differentiableOn hz)
    (fun c f z _ ↦ uhpVolterraJ_smul z₀ g c f z)
    (fun _ _ hloc ↦ tendsto_uhpVolterraJ_weak_of_loc hz₀ hg hloc)
/-- **Sequential compactness criterion for `uhpVolterraI`** (without a `MapsInto` hypothesis). -/
theorem isCompactHardyToBloch_uhpVolterraI_iff_tendsto_zero :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) ↔
      ∀ f : ℕ → HalfPlaneHardyTwoSpace, Bornology.IsBounded (Set.range f) →
        TendstoLocallyUniformlyOn (fun n z ↦ f n z) 0 atTop UpperHalfPlane.upperHalfPlaneSet →
        Tendsto (fun n ↦ halfPlaneBlochENorm (uhpVolterraI z₀ g (f n))) atTop (𝓝 0) :=
  isCompactHardyToBloch_iff_tendsto_zero_aux
    (fun f ↦ differentiableOn_uhpVolterraI hz₀ hg f.differentiableOn)
    (fun z _ ↦ uhpVolterraI_zero z₀ g z)
    (fun f₁ f₂ _ hz ↦ uhpVolterraI_add hz₀ hg f₁.differentiableOn f₂.differentiableOn hz)
    (fun c f z _ ↦ uhpVolterraI_smul z₀ g c f z)
    (fun _ _ hloc ↦ tendsto_uhpVolterraI_weak_of_loc hz₀ hg hloc)

end VolterraCriteria

end BoundednessAndCompactnessCriteria

/-! ### Section 3: Extended Weighted Quantities and Boundedness Theorem -/

section BoundednessTheorem

/-- Extended weighted derivative norm
$M_1(g) = \sup_{z \in \Pi_+} (\mathrm{Im}\, z)^{1/2} \|g'(z)\| \in [0, \infty]$. -/
noncomputable def uhpVolterraJWeightNorm (g : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (z : ℂ) (_ : 0 < z.im), ENNReal.ofReal (z.im ^ (1 / 2 : ℝ)) * ‖deriv g z‖ₑ

theorem uhpVolterraJWeightNorm_def (g : ℂ → ℂ) : uhpVolterraJWeightNorm g =
    ⨆ (z : ℂ) (_ : 0 < z.im), ENNReal.ofReal (z.im ^ (1 / 2 : ℝ)) * ‖deriv g z‖ₑ := rfl

private lemma enorm_rpow_half_mul_deriv_eq {g : ℂ → ℂ} {z : ℂ} (hz : 0 < z.im) :
    ENNReal.ofReal (z.im ^ (1 / 2 : ℝ)) * ‖deriv g z‖ₑ =
      ENNReal.ofReal (z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _)]

theorem uhpVolterraJWeightNorm_le_iff {g : ℂ → ℂ} {M : ℝ≥0∞} : uhpVolterraJWeightNorm g ≤ M ↔
    ∀ z : ℂ, 0 < z.im → ENNReal.ofReal (z.im ^ (1 / 2 : ℝ)) * ‖deriv g z‖ₑ ≤ M := by
  rw [uhpVolterraJWeightNorm_def]; simp only [iSup_le_iff]

theorem uhpVolterraJWeightNorm_lt_top_iff {g : ℂ → ℂ} : uhpVolterraJWeightNorm g < ⊤ ↔
    ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖ ≤ M := by
  refine ⟨fun hlt ↦ ⟨(uhpVolterraJWeightNorm g).toReal, fun z hz ↦
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_⟩, fun ⟨M, hM⟩ ↦
    (uhpVolterraJWeightNorm_le_iff (M := ENNReal.ofReal (max M 0)).mpr fun z hz ↦ by
      rw [enorm_rpow_half_mul_deriv_eq hz]
      exact ENNReal.ofReal_le_ofReal ((hM z hz).trans (le_max_left M 0))).trans_lt
      ENNReal.ofReal_lt_top⟩
  rw [← enorm_rpow_half_mul_deriv_eq hz, ENNReal.ofReal_toReal hlt.ne]
  exact le_iSup₂ (f := fun w (_ : 0 < w.im) ↦
    ENNReal.ofReal (w.im ^ (1 / 2 : ℝ)) * ‖deriv g w‖ₑ) z hz
@[simp] theorem uhpVolterraJWeightNorm_zero : uhpVolterraJWeightNorm (0 : ℂ → ℂ) = 0 := by
  simp [uhpVolterraJWeightNorm_def]
theorem uhpVolterraJWeightNorm_congr_on_uhp {g₁ g₂ : ℂ → ℂ}
    (h : Set.EqOn g₁ g₂ UpperHalfPlane.upperHalfPlaneSet) :
    uhpVolterraJWeightNorm g₁ = uhpVolterraJWeightNorm g₂ :=
  iSup_congr fun z ↦ iSup_congr fun hz ↦ by rw [deriv_eq_of_eqOn_uhp h hz]
/-- Extended weighted symbol norm
$M_2(g) = \sup_{z \in \Pi_+} \|g(z)\| / (\mathrm{Im}\, z)^{1/2} \in [0, \infty]$. -/
noncomputable def uhpVolterraIWeightNorm (g : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (z : ℂ) (_ : 0 < z.im), ENNReal.ofReal (‖g z‖ / z.im ^ (1 / 2 : ℝ))
theorem uhpVolterraIWeightNorm_def (g : ℂ → ℂ) : uhpVolterraIWeightNorm g =
    ⨆ (z : ℂ) (_ : 0 < z.im), ENNReal.ofReal (‖g z‖ / z.im ^ (1 / 2 : ℝ)) := rfl
theorem uhpVolterraIWeightNorm_le_iff {g : ℂ → ℂ} {M : ℝ≥0∞} : uhpVolterraIWeightNorm g ≤ M ↔
    ∀ z : ℂ, 0 < z.im → ENNReal.ofReal (‖g z‖ / z.im ^ (1 / 2 : ℝ)) ≤ M := by
  rw [uhpVolterraIWeightNorm_def]; simp only [iSup_le_iff]
theorem uhpVolterraIWeightNorm_lt_top_iff {g : ℂ → ℂ} : uhpVolterraIWeightNorm g < ⊤ ↔
    ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → ‖g z‖ / z.im ^ (1 / 2 : ℝ) ≤ M := by
  refine ⟨fun hlt ↦ ⟨(uhpVolterraIWeightNorm g).toReal, fun z hz ↦
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_⟩, fun ⟨M, hM⟩ ↦
    (uhpVolterraIWeightNorm_le_iff (M := ENNReal.ofReal (max M 0)).mpr fun z hz ↦
      ENNReal.ofReal_le_ofReal ((hM z hz).trans (le_max_left M 0))).trans_lt
      ENNReal.ofReal_lt_top⟩
  rw [ENNReal.ofReal_toReal hlt.ne]
  exact le_iSup₂ (f := fun w (_ : 0 < w.im) ↦ ENNReal.ofReal (‖g w‖ / w.im ^ (1 / 2 : ℝ))) z hz
@[simp] theorem uhpVolterraIWeightNorm_zero : uhpVolterraIWeightNorm (0 : ℂ → ℂ) = 0 := by
  simp [uhpVolterraIWeightNorm_def]
theorem uhpVolterraIWeightNorm_congr_on_uhp {g₁ g₂ : ℂ → ℂ}
    (h : Set.EqOn g₁ g₂ UpperHalfPlane.upperHalfPlaneSet) :
    uhpVolterraIWeightNorm g₁ = uhpVolterraIWeightNorm g₂ :=
  iSup_congr fun z ↦ iSup_congr fun hz ↦ by rw [h hz]
private lemma rpow_half_mul_self {y : ℝ} (hy : 0 < y) : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
  rw [← Real.rpow_add hy, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
private lemma rpow_three_halves_eq {y : ℝ} (hy : 0 < y) :
    y ^ (3 / 2 : ℝ) = y * y ^ (1 / 2 : ℝ) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one]
private lemma ofReal_im_mul_deriv_uhpVolterraJ_le {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet) (f : HalfPlaneHardyTwoSpace)
    {w : ℂ} (hw : 0 < w.im) :
    ENNReal.ofReal (w.im * ‖f w * deriv g w‖) ≤ halfPlaneBlochENorm (uhpVolterraJ z₀ g f) := by
  rw [← deriv_uhpVolterraJ hz₀ hg f.differentiableOn hw, ENNReal.ofReal_mul hw.le,
    ← Real.eNorm_eq_ofReal hw.le, ofReal_norm, halfPlaneBlochENorm_def]
  exact (mul_enorm_deriv_le_halfPlaneBlochESeminorm _ hw).trans le_add_self
/-- Finiteness of `uhpVolterraIWeightNorm g` forces `g ≡ 0` on `Π_+` via boundary rigidity. -/
theorem uhpVolterraIWeightNorm_lt_top_iff_eqOn_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet) :
    uhpVolterraIWeightNorm g < ⊤ ↔ Set.EqOn g 0 UpperHalfPlane.upperHalfPlaneSet := by
  constructor
  · intro hlt; obtain ⟨M, hM⟩ := uhpVolterraIWeightNorm_lt_top_iff.mp hlt
    refine eqOn_zero_of_norm_le_mul_sqrt_im (M := M) hg fun z hz ↦ ?_
    rw [Real.sqrt_eq_rpow]; exact (div_le_iff₀ (Real.rpow_pos_of_pos hz _)).mp (hM z hz)
  · intro h0; rw [uhpVolterraIWeightNorm_congr_on_uhp h0, uhpVolterraIWeightNorm_zero]
    exact ENNReal.zero_lt_top
section VolterraBoundedness
variable {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
  (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
include hz₀ hg
private lemma uhpVolterraJ_upper_estimates (hg_wt : uhpVolterraJWeightNorm g < ⊤)
    (f : HalfPlaneHardyTwoSpace) :
    halfPlaneBlochESeminorm (uhpVolterraJ z₀ g f) ≤
        ENNReal.ofReal ((2 / Real.sqrt Real.pi) * (uhpVolterraJWeightNorm g).toReal * ‖f‖) ∧
      ‖uhpVolterraJ z₀ g f Complex.I‖ ≤
        (‖Complex.I - z₀‖ / min 1 z₀.im) * (2 / Real.sqrt Real.pi) *
          (uhpVolterraJWeightNorm g).toReal * ‖f‖ := by
  set M₁ : ℝ := (uhpVolterraJWeightNorm g).toReal
  have hM₁_pt : ∀ z : ℂ, 0 < z.im → z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖ ≤ M₁ := fun z hz ↦
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by
      rw [← enorm_rpow_half_mul_deriv_eq hz, ENNReal.ofReal_toReal hg_wt.ne]
      exact le_iSup₂ (f := fun w (_ : 0 < w.im) ↦
        ENNReal.ofReal (w.im ^ (1 / 2 : ℝ)) * ‖deriv g w‖ₑ) z hz)
  have hpt : ∀ z : ℂ, 0 < z.im →
      z.im * ‖f z * deriv g z‖ ≤ (2 / Real.sqrt Real.pi) * M₁ * ‖f‖ := fun z hz ↦ by
    rw [norm_mul]
    calc z.im * (‖f z‖ * ‖deriv g z‖)
        = (‖f z‖ * z.im ^ (1 / 2 : ℝ)) * (z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖) := by
          nth_rw 1 [← rpow_half_mul_self hz]; ring
      _ ≤ ((2 / Real.sqrt Real.pi) * ‖f‖) * M₁ := mul_le_mul
          ((le_div_iff₀ (Real.rpow_pos_of_pos hz _)).mp (f.norm_apply_le hz)) (hM₁_pt z hz)
          (by positivity) (by positivity)
      _ = (2 / Real.sqrt Real.pi) * M₁ * ‖f‖ := by ring
  refine ⟨halfPlaneBlochESeminorm_le_iff.mpr fun z hz ↦ ?_, ?_⟩
  · rw [Real.eNorm_eq_ofReal hz.le, ← ofReal_norm, ← ENNReal.ofReal_mul hz.le,
      deriv_uhpVolterraJ hz₀ hg f.differentiableOn hz]
    exact ENNReal.ofReal_le_ofReal (hpt z hz)
  · have hmin : 0 < min 1 z₀.im := lt_min zero_lt_one hz₀; rw [uhpVolterraJ_apply]
    refine (norm_segment_integral_I_le hz₀ (u := fun ζ ↦ f ζ * deriv g ζ)
      (A := (2 / Real.sqrt Real.pi) * M₁ * ‖f‖ / min 1 z₀.im)
      (f.continuousOn.mul (hg.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn)
      fun t ht ↦ by
        rw [← Set.uIcc_of_le zero_le_one] at ht
        have him : min 1 z₀.im ≤ ((1 - t) • z₀ + t • Complex.I).im := by
          simpa [min_comm] using segment_im_ge_min z₀ Complex.I ht
        rw [le_div_iff₀ hmin]
        exact (mul_le_mul_of_nonneg_left him (norm_nonneg _)).trans
          (by rw [mul_comm]; exact hpt _ (hmin.trans_le him))).trans_eq (by ring)
/-- Explicit `halfPlaneBlochENorm` upper bound for `uhpVolterraJ z₀ g f`. -/
theorem halfPlaneBlochENorm_uhpVolterraJ_le (hg_wt : uhpVolterraJWeightNorm g < ⊤)
    (f : HalfPlaneHardyTwoSpace) :
    halfPlaneBlochENorm (uhpVolterraJ z₀ g f) ≤
      ENNReal.ofReal ((2 / Real.sqrt Real.pi) * (1 + ‖Complex.I - z₀‖ / min 1 z₀.im) *
        (uhpVolterraJWeightNorm g).toReal * ‖f‖) := by
  obtain ⟨hsem, hI⟩ := uhpVolterraJ_upper_estimates hz₀ hg hg_wt f
  have hmin : 0 < min 1 z₀.im := lt_min zero_lt_one hz₀
  rw [halfPlaneBlochENorm_def, ← ofReal_norm]
  refine (add_le_add (ENNReal.ofReal_le_ofReal hI) hsem).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
private lemma uhpVolterraJ_testFun_lower_bound (w : UpperHalfPlane) :
    ENNReal.ofReal (w.im ^ (1 / 2 : ℝ) * ‖deriv g (w : ℂ)‖) ≤
      ENNReal.ofReal (4 * Real.sqrt Real.pi) *
        halfPlaneBlochENorm (uhpVolterraJ z₀ g (halfPlaneTestFun w)) := by
  have hw_pos : 0 < w.im := w.im_pos
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hderiv_le := ofReal_im_mul_deriv_uhpVolterraJ_le hz₀ hg (halfPlaneTestFun w) hw_pos
  rw [show (w : ℂ).im * ‖halfPlaneTestFun w (w : ℂ) * deriv g (w : ℂ)‖ =
      (w.im ^ (1 / 2 : ℝ) * ‖deriv g (w : ℂ)‖) / (4 * Real.sqrt Real.pi) by
    rw [norm_mul, halfPlaneTestFun_self_norm w, UpperHalfPlane.coe_im]
    nth_rw 1 [(rpow_half_mul_self hw_pos).symm]
    field_simp [hpi.ne', (Real.rpow_pos_of_pos hw_pos _).ne']] at hderiv_le
  have hmul := mul_le_mul_of_nonneg_left hderiv_le
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * Real.sqrt Real.pi))
  rwa [← ENNReal.ofReal_mul (by positivity),
    mul_div_cancel₀ _ (by positivity : 4 * Real.sqrt Real.pi ≠ 0)] at hmul
theorem uhpVolterraJWeightNorm_le_of_enorm_bound {C : ℝ}
    (hbound : ∀ f : HalfPlaneHardyTwoSpace,
      halfPlaneBlochENorm (uhpVolterraJ z₀ g f) ≤ ENNReal.ofReal (C * ‖f‖)) :
    uhpVolterraJWeightNorm g ≤ ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * C) := by
  rw [uhpVolterraJWeightNorm_le_iff]; intro w hw; rw [enorm_rpow_half_mul_deriv_eq hw]
  let W : UpperHalfPlane := ⟨w, hw⟩
  have htop := hbound (halfPlaneTestFun W); rw [norm_halfPlaneTestFun W] at htop
  refine (uhpVolterraJ_testFun_lower_bound hz₀ hg W).trans
    ((mul_le_mul_of_nonneg_left htop (bot_le : (0 : ℝ≥0∞) ≤ _)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul (by norm_num) Real.pi]
  congr 1; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
/-- **Boundedness characterization for `uhpVolterraJ`** ( (i)). -/
theorem isBoundedHardyToBloch_uhpVolterraJ_iff :
    IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) ↔
      uhpVolterraJWeightNorm g < ⊤ := by
  constructor
  · rintro ⟨_, C, _, hbound⟩
    exact (uhpVolterraJWeightNorm_le_of_enorm_bound hz₀ hg hbound).trans_lt ENNReal.ofReal_lt_top
  · intro hg_wt; have hmin : 0 < min 1 z₀.im := lt_min zero_lt_one hz₀
    refine ⟨fun f ↦ isBlochUHP_iff_halfPlaneBlochESeminorm_lt_top.mpr
      ⟨differentiableOn_uhpVolterraJ hz₀ hg f.differentiableOn,
        (uhpVolterraJ_upper_estimates hz₀ hg hg_wt f).1.trans_lt ENNReal.ofReal_lt_top⟩,
      (2 / Real.sqrt Real.pi) * (1 + ‖Complex.I - z₀‖ / min 1 z₀.im) *
        (uhpVolterraJWeightNorm g).toReal + 1, by positivity, fun f ↦
      (halfPlaneBlochENorm_uhpVolterraJ_le hz₀ hg hg_wt f).trans
        (ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg f]))⟩

theorem norm_uhpVolterraJ_clm_le (hg_wt : uhpVolterraJWeightNorm g < ⊤)
    (L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace) (hL : ∀ f : HalfPlaneHardyTwoSpace,
      Set.EqOn (L f) (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet) :
    ‖L‖ ≤ (2 / Real.sqrt Real.pi) * (1 + ‖Complex.I - z₀‖ / min 1 z₀.im) *
      (uhpVolterraJWeightNorm g).toReal := by
  have hmin : 0 < min 1 z₀.im := lt_min zero_lt_one hz₀
  refine L.opNorm_le_bound (by positivity) fun f ↦ (ENNReal.ofReal_le_ofReal_iff
    (by positivity)).mp ?_
  rw [ofReal_norm, HalfPlaneBlochSpace.coe_norm_eq_halfPlaneBlochENorm,
    halfPlaneBlochENorm_congr_on_uhp (hL f)]
  exact halfPlaneBlochENorm_uhpVolterraJ_le hz₀ hg hg_wt f

theorem le_norm_uhpVolterraJ_clm (L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace)
    (hL : ∀ f : HalfPlaneHardyTwoSpace,
      Set.EqOn (L f) (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet) :
    (1 / (2 * Real.sqrt (2 * Real.pi))) * (uhpVolterraJWeightNorm g).toReal ≤ ‖L‖ := by
  have hwt := uhpVolterraJWeightNorm_le_of_enorm_bound hz₀ hg fun f ↦ by
    rw [← halfPlaneBlochENorm_congr_on_uhp (hL f),
      ← HalfPlaneBlochSpace.coe_norm_eq_halfPlaneBlochENorm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (L.le_opNorm f)
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hwt
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
/-- Quantitative two-sided operator norm bounds for `uhpVolterraJ z₀ g`. -/
theorem uhpVolterraJ_opNorm_bounds (hg_wt : uhpVolterraJWeightNorm g < ⊤)
    (L : HalfPlaneHardyTwoSpace →L[ℂ] HalfPlaneBlochSpace) (hL : ∀ f : HalfPlaneHardyTwoSpace,
      Set.EqOn (L f) (uhpVolterraJ z₀ g f) UpperHalfPlane.upperHalfPlaneSet) :
    (1 / (2 * Real.sqrt (2 * Real.pi))) * (uhpVolterraJWeightNorm g).toReal ≤ ‖L‖ ∧
      ‖L‖ ≤ (2 / Real.sqrt Real.pi) * (1 + ‖Complex.I - z₀‖ / min 1 z₀.im) *
        (uhpVolterraJWeightNorm g).toReal :=
  ⟨le_norm_uhpVolterraJ_clm hz₀ hg L hL, norm_uhpVolterraJ_clm_le hz₀ hg hg_wt L hL⟩
/-- Four-way equivalence for boundedness of `uhpVolterraI` ( (ii)). -/
theorem isBoundedHardyToBloch_uhpVolterraI_tfae :
    List.TFAE
      [IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f),
       uhpVolterraIWeightNorm g < ⊤, Set.EqOn g 0 UpperHalfPlane.upperHalfPlaneSet,
       ∀ f : HalfPlaneHardyTwoSpace,
         Set.EqOn (uhpVolterraI z₀ g f) 0 UpperHalfPlane.upperHalfPlaneSet] := by
  tfae_have 1 → 2 := by
    rintro ⟨_, C, _, hbound⟩
    refine (uhpVolterraIWeightNorm_le_iff
      (M := ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * C)).mpr fun w hw ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top
    let W : UpperHalfPlane := ⟨w, hw⟩
    have hsem : ENNReal.ofReal (w.im * ‖deriv (uhpVolterraI z₀ g (halfPlaneTestFun W)) w‖) ≤
        halfPlaneBlochENorm (uhpVolterraI z₀ g (halfPlaneTestFun W)) := by
      rw [ENNReal.ofReal_mul hw.le, ← Real.eNorm_eq_ofReal hw.le, ofReal_norm,
        halfPlaneBlochENorm_def]
      exact (mul_enorm_deriv_le_halfPlaneBlochESeminorm _ hw).trans le_add_self
    have htop := hbound (halfPlaneTestFun W); rw [norm_halfPlaneTestFun W] at htop
    have hreal : w.im * (1 / (4 * Real.sqrt Real.pi * w.im ^ (3 / 2 : ℝ)) * ‖g w‖) ≤
        C * (1 / Real.sqrt 2) := by
      have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hsem.trans htop)
      rw [deriv_uhpVolterraI hz₀ hg (halfPlaneTestFun W).differentiableOn hw, norm_mul,
        deriv_halfPlaneTestFun_self_norm W] at h1; exact h1
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h4 : 4 * Real.sqrt Real.pi / Real.sqrt 2 = 2 * Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_mul (by norm_num) Real.pi,
        div_eq_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      calc 4 * Real.sqrt Real.pi = (2 * (Real.sqrt 2 * Real.sqrt 2)) * Real.sqrt Real.pi := by
            rw [Real.mul_self_sqrt (by norm_num)]; norm_num
        _ = 2 * (Real.sqrt 2 * Real.sqrt Real.pi) * Real.sqrt 2 := by ring
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖g w‖ / w.im ^ (1 / 2 : ℝ) = (4 * Real.sqrt Real.pi) *
          (w.im * (1 / (4 * Real.sqrt Real.pi * w.im ^ (3 / 2 : ℝ)) * ‖g w‖)) := by
          rw [rpow_three_halves_eq hw]
          field_simp [hw.ne', hpi.ne', (Real.rpow_pos_of_pos hw _).ne']
      _ ≤ (4 * Real.sqrt Real.pi) * (C * (1 / Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = 2 * Real.sqrt (2 * Real.pi) * C := by rw [← h4]; ring
  tfae_have 2 → 3 := (uhpVolterraIWeightNorm_lt_top_iff_eqOn_zero hg).mp
  tfae_have 3 → 4 := fun h0 f z hz ↦ by
    rw [uhpVolterraI_congr_uhp hz₀ h0 (fun _ _ ↦ rfl) hz, Pi.zero_apply]; simp [uhpVolterraI_apply]
  tfae_have 4 → 1 := fun h0 ↦
    ⟨fun f ↦ isBlochUHP_zero.congr (h0 f).symm, 1, zero_lt_one, fun f ↦ by
      rw [halfPlaneBlochENorm_congr_on_uhp (h0 f), halfPlaneBlochENorm_zero]; exact bot_le⟩
  tfae_finish
theorem isBoundedHardyToBloch_uhpVolterraI_iff :
    IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) ↔
      Set.EqOn g 0 UpperHalfPlane.upperHalfPlaneSet :=
  (isBoundedHardyToBloch_uhpVolterraI_tfae hz₀ hg).out 1 3
theorem isBoundedHardyToBloch_uhpVolterraI_iff_weightNorm :
    IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) ↔
      uhpVolterraIWeightNorm g < ⊤ :=
  (isBoundedHardyToBloch_uhpVolterraI_tfae hz₀ hg).out 1 2
end VolterraBoundedness
end BoundednessTheorem
/-! ### Section 4: Compactness Characterizations, Counterexample, and Nontrivial Witness -/
section CompactnessTheorem
/-- Small-imaginary-part supremum
$\sup_{z \in \Pi_+,\, \mathrm{Im}\, z < r} (\mathrm{Im}\, z)^{1/2} \|g'(z)\| \in [0, \infty]$. -/
noncomputable def uhpVolterraJSmallImSup (g : ℂ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (z : ℂ) (_ : 0 < z.im ∧ z.im < r), ENNReal.ofReal (z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖)
/-- Large-modulus supremum
$\sup_{z \in \Pi_+,\, \|z\| > R} (\mathrm{Im}\, z)^{1/2} \|g'(z)\| \in [0, \infty]$. -/
noncomputable def uhpVolterraJLargeNormSup (g : ℂ → ℂ) (R : ℝ) : ℝ≥0∞ :=
  ⨆ (z : ℂ) (_ : 0 < z.im ∧ R < ‖z‖), ENNReal.ofReal (z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖)
/-- Small-imaginary-part supremum for $I_g$:
$\sup_{z \in \Pi_+,\, \mathrm{Im}\, z < r} \|g(z)\| / (\mathrm{Im}\, z)^{1/2} \in [0, \infty]$. -/
noncomputable def uhpVolterraISmallImSup (g : ℂ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (z : ℂ) (_ : 0 < z.im ∧ z.im < r), ENNReal.ofReal (‖g z‖ / z.im ^ (1 / 2 : ℝ))
theorem uhpVolterraJSmallImSup_def (g : ℂ → ℂ) (r : ℝ) : uhpVolterraJSmallImSup g r =
    ⨆ (z : ℂ) (_ : 0 < z.im ∧ z.im < r), ENNReal.ofReal (z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖) := rfl
theorem uhpVolterraJLargeNormSup_def (g : ℂ → ℂ) (R : ℝ) : uhpVolterraJLargeNormSup g R =
    ⨆ (z : ℂ) (_ : 0 < z.im ∧ R < ‖z‖), ENNReal.ofReal (z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖) := rfl
theorem uhpVolterraISmallImSup_def (g : ℂ → ℂ) (r : ℝ) : uhpVolterraISmallImSup g r =
    ⨆ (z : ℂ) (_ : 0 < z.im ∧ z.im < r), ENNReal.ofReal (‖g z‖ / z.im ^ (1 / 2 : ℝ)) := rfl
theorem uhpVolterraJSmallImSup_le_iff {g : ℂ → ℂ} {r : ℝ} {M : ℝ≥0∞} :
    uhpVolterraJSmallImSup g r ≤ M ↔
      ∀ z : ℂ, 0 < z.im → z.im < r → ENNReal.ofReal (z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖) ≤ M := by
  rw [uhpVolterraJSmallImSup_def]; simp only [iSup_le_iff, and_imp]
theorem uhpVolterraJLargeNormSup_le_iff {g : ℂ → ℂ} {R : ℝ} {M : ℝ≥0∞} :
    uhpVolterraJLargeNormSup g R ≤ M ↔
      ∀ z : ℂ, 0 < z.im → R < ‖z‖ → ENNReal.ofReal (z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖) ≤ M := by
  rw [uhpVolterraJLargeNormSup_def]; simp only [iSup_le_iff, and_imp]
theorem uhpVolterraISmallImSup_le_iff {g : ℂ → ℂ} {r : ℝ} {M : ℝ≥0∞} :
    uhpVolterraISmallImSup g r ≤ M ↔
      ∀ z : ℂ, 0 < z.im → z.im < r → ENNReal.ofReal (‖g z‖ / z.im ^ (1 / 2 : ℝ)) ≤ M := by
  rw [uhpVolterraISmallImSup_def]; simp only [iSup_le_iff, and_imp]
private lemma uhpVolterraJSmallImSup_eq_zero_of_nonpos (g : ℂ → ℂ) {r : ℝ} (hr : r ≤ 0) :
    uhpVolterraJSmallImSup g r = 0 :=
  le_antisymm (uhpVolterraJSmallImSup_le_iff.mpr fun _ h1 h2 ↦ False.elim (by linarith)) bot_le
/-- Equivalence between `𝓝 0` and `𝓝[>] 0` vanishing of `uhpVolterraJSmallImSup g`. -/
theorem tendsto_uhpVolterraJSmallImSup_nhds_zero_iff (g : ℂ → ℂ) :
    Tendsto (uhpVolterraJSmallImSup g) (𝓝 0) (𝓝 0) ↔
      Tendsto (uhpVolterraJSmallImSup g) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun h ↦ h.mono_left nhdsWithin_le_nhds, fun h ↦ ?_⟩
  rw [tendsto_ennreal_zero_iff] at h ⊢; intro ε hε
  obtain ⟨δ, hδ, hIoo⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).mp (h ε hε)
  filter_upwards [Iio_mem_nhds hδ] with r hr
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [uhpVolterraJSmallImSup_eq_zero_of_nonpos g hr0]; exact ENNReal.ofReal_pos.mpr hε
  · exact hIoo ⟨hr0, hr⟩
private lemma exists_uhp_of_ofReal_lt_iSup₂ (g : ℂ → ℂ) {P : ℂ → Prop} {δ : ℝ}
    (h : ENNReal.ofReal (δ / 2) <
      ⨆ (z : ℂ) (_ : 0 < z.im ∧ P z), ENNReal.ofReal (z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖)) :
    ∃ w : UpperHalfPlane, P (w : ℂ) ∧ δ / 2 ≤ w.im ^ (1 / 2 : ℝ) * ‖deriv g (w : ℂ)‖ := by
  rw [lt_iSup_iff] at h; obtain ⟨z, h'⟩ := h
  rw [lt_iSup_iff] at h'; obtain ⟨⟨hz_pos, hPz⟩, hval⟩ := h'
  refine ⟨⟨z, hz_pos⟩, hPz, ?_⟩
  by_contra hcon; push Not at hcon; exact hval.not_ge (ENNReal.ofReal_le_ofReal hcon.le)
section VolterraCompactness
variable {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) {g : ℂ → ℂ}
  (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
include hz₀ hg
private lemma uhpVolterraJ_compact_contradiction
    (hcomp : IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f))
    {w : ℕ → UpperHalfPlane} {δ : ℝ} (hδ : 0 < δ)
    (hloc : TendstoLocallyUniformlyOn (fun n z ↦ halfPlaneTestFun (w n) z) 0 atTop
      UpperHalfPlane.upperHalfPlaneSet)
    (hwt : ∀ n : ℕ, δ ≤ (w n).im ^ (1 / 2 : ℝ) * ‖deriv g (w n : ℂ)‖) : False := by
  have hseq := (isCompactHardyToBloch_uhpVolterraJ_iff_tendsto_zero hz₀ hg).mp hcomp
    (fun n ↦ halfPlaneTestFun (w n)) ((Metric.isBounded_iff_subset_closedBall
      (0 : HalfPlaneHardyTwoSpace)).mpr ⟨1 / Real.sqrt 2, by
      rintro _ ⟨n, rfl⟩; rw [mem_closedBall, dist_zero_right, norm_halfPlaneTestFun]⟩) hloc
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((tendsto_ennreal_zero_iff.mp hseq) (δ / (4 * Real.sqrt Real.pi)) (by positivity))
  have hpos : 0 < 4 * Real.sqrt Real.pi := by positivity
  have hlow : ENNReal.ofReal (δ / (4 * Real.sqrt Real.pi)) ≤
      halfPlaneBlochENorm (uhpVolterraJ z₀ g (halfPlaneTestFun (w n))) := by
    have hmul := mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal (hwt n)).trans
      (uhpVolterraJ_testFun_lower_bound hz₀ hg (w n)))
      (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * Real.sqrt Real.pi)⁻¹)
    rwa [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_eq_div, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one,
      one_mul] at hmul
  exact not_le.mpr (hn n le_rfl) hlow
/-- Necessary boundary vanishing of `uhpVolterraJSmallImSup g` along `𝓝[>] 0`. -/
theorem tendsto_uhpVolterraJSmallImSup_nhdsWithin_of_isCompact
    (hcomp : IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f)) :
    Tendsto (uhpVolterraJSmallImSup g) (𝓝[>] 0) (𝓝 0) := by
  by_contra hnot; rw [tendsto_ennreal_zero_iff] at hnot
  rcases not_forall.mp hnot with ⟨δ, hnot'⟩; rcases not_imp.mp hnot' with ⟨hδ, hfreq⟩
  have hex : ∀ n : ℕ, ∃ w : UpperHalfPlane,
      w.im < 1 / ((n : ℝ) + 1) ∧ δ / 2 ≤ w.im ^ (1 / 2 : ℝ) * ‖deriv g (w : ℂ)‖ := fun n ↦ by
    obtain ⟨r, hr_mem, hr_ge⟩ : ∃ r ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
        ENNReal.ofReal δ ≤ uhpVolterraJSmallImSup g r := by
      by_contra hcon; refine hfreq (Filter.mem_of_superset (Ioo_mem_nhdsGT (by positivity :
        (0 : ℝ) < 1 / ((n : ℝ) + 1))) fun r hr ↦ by
          by_contra hle; exact hcon ⟨r, hr, not_lt.mp hle⟩)
    obtain ⟨w, hw_im, hw_wt⟩ := exists_uhp_of_ofReal_lt_iSup₂ g
      (((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ)).trans_le hr_ge)
    exact ⟨w, hw_im.trans hr_mem.2, hw_wt⟩
  choose w hw_im hw_wt using hex
  exact uhpVolterraJ_compact_contradiction hz₀ hg hcomp (half_pos hδ)
    (tendstoLocallyUniformlyOn_halfPlaneTestFun_zero_of_im (squeeze_zero (fun n ↦ (w n).im_pos.le)
      (fun n ↦ (hw_im n).le) tendsto_one_div_add_atTop_nhds_zero_nat)) hw_wt
/-- Necessary boundary vanishing of `uhpVolterraJSmallImSup g` along `𝓝 0`. -/
theorem tendsto_uhpVolterraJSmallImSup_of_isCompact
    (hcomp : IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f)) :
    Tendsto (uhpVolterraJSmallImSup g) (𝓝 0) (𝓝 0) :=
  (tendsto_uhpVolterraJSmallImSup_nhds_zero_iff g).mpr
    (tendsto_uhpVolterraJSmallImSup_nhdsWithin_of_isCompact hz₀ hg hcomp)
/-- Necessary vanishing at infinity of `uhpVolterraJLargeNormSup g`. -/
theorem tendsto_uhpVolterraJLargeNormSup_of_isCompact
    (hcomp : IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f)) :
    Tendsto (uhpVolterraJLargeNormSup g) atTop (𝓝 0) := by
  by_contra hnot; rw [tendsto_ennreal_zero_iff] at hnot
  rcases not_forall.mp hnot with ⟨δ, hnot'⟩; rcases not_imp.mp hnot' with ⟨hδ, hfreq⟩
  have hex : ∀ n : ℕ, ∃ w : UpperHalfPlane,
      (n : ℝ) < ‖(w : ℂ)‖ ∧ δ / 2 ≤ w.im ^ (1 / 2 : ℝ) * ‖deriv g (w : ℂ)‖ := fun n ↦ by
    obtain ⟨R, hR_ge, hR_ge_val⟩ : ∃ R ≥ (n : ℝ),
        ENNReal.ofReal δ ≤ uhpVolterraJLargeNormSup g R := by
      by_contra hcon; refine hfreq (Filter.mem_of_superset (Ici_mem_atTop (n : ℝ)) fun R hR ↦ by
        by_contra hle; exact hcon ⟨R, hR, not_lt.mp hle⟩)
    obtain ⟨w, hw_gt, hw_wt⟩ := exists_uhp_of_ofReal_lt_iSup₂ g
      (((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ)).trans_le hR_ge_val)
    exact ⟨w, hR_ge.trans_lt hw_gt, hw_wt⟩
  choose w hw_norm hw_wt using hex
  exact uhpVolterraJ_compact_contradiction hz₀ hg hcomp (half_pos hδ)
    (tendstoLocallyUniformlyOn_halfPlaneTestFun_zero_of_norm
      (tendsto_atTop_mono (fun n ↦ (hw_norm n).le) tendsto_natCast_atTop_atTop)) hw_wt
private lemma isCompactHardyToBloch_uhpVolterraJ_of_vanishing
    (hsmall : Tendsto (uhpVolterraJSmallImSup g) (𝓝[>] 0) (𝓝 0))
    (hlarge : Tendsto (uhpVolterraJLargeNormSup g) atTop (𝓝 0)) :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) := by
  rw [isCompactHardyToBloch_uhpVolterraJ_iff_tendsto_zero hz₀ hg]; intro f hbdd hloc
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : HalfPlaneHardyTwoSpace)).mp hbdd
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans
    (by simpa [mem_closedBall, dist_zero_right] using hM (mem_range_self 0))
  have hf_norm : ∀ n : ℕ, ‖f n‖ ≤ M := fun n ↦ by
    simpa [mem_closedBall, dist_zero_right] using hM (mem_range_self n)
  rw [tendsto_ennreal_zero_iff]; intro ε hε
  set δ : ℝ := ε / 3 with hδ_def; set C₀ : ℝ := 2 / Real.sqrt Real.pi
  have hδ : 0 < δ := by positivity
  have hC₀ : 0 < C₀ := by positivity
  have hthr : 0 < δ / (C₀ * (M + 1)) := by positivity
  obtain ⟨r₀, hr₀, hr₀_bound⟩ : ∃ r₀ > 0,
      uhpVolterraJSmallImSup g r₀ < ENNReal.ofReal (δ / (C₀ * (M + 1))) :=
    let ⟨d, hd, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).mp
      ((tendsto_ennreal_zero_iff.mp hsmall) _ hthr)
    ⟨d / 2, half_pos hd, hs ⟨half_pos hd, half_lt_self hd⟩⟩
  obtain ⟨R₀, hR₀_bound⟩ := Filter.eventually_atTop.mp ((tendsto_ennreal_zero_iff.mp hlarge) _ hthr)
  let K : Set ℂ := closedBall 0 R₀ ∩ (Complex.im ⁻¹' Set.Ici r₀)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R₀).inter_right (isClosed_Ici.preimage Complex.continuous_im)
  have hK_sub : K ⊆ UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦ hr₀.trans_le hz.2
  obtain ⟨B, hB⟩ := (hK_comp.image_of_continuousOn ((Complex.continuous_im.continuousOn).mul
    ((hg.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn.mono hK_sub).norm)).bddAbove
  set B_K : ℝ := max B 0
  have hloc_I := Metric.tendsto_atTop.mp (tendsto_uhpVolterraJ_weak_of_loc hz₀ hg hloc).1 δ hδ
  have hloc_K := Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformlyOn_iff_forall_isCompact
    UpperHalfPlane.isOpen_upperHalfPlaneSet).mp hloc K hK_sub hK_comp)
    (δ / (B_K + 1)) (by positivity)
  filter_upwards [Filter.eventually_atTop.mpr hloc_I, hloc_K] with n hnI hnK
  have hsem_bound : halfPlaneBlochESeminorm (uhpVolterraJ z₀ g (f n)) ≤ ENNReal.ofReal δ := by
    rw [halfPlaneBlochESeminorm_le_iff]; intro z hz
    rw [Real.eNorm_eq_ofReal hz.le, ← ofReal_norm, ← ENNReal.ofReal_mul hz.le,
      deriv_uhpVolterraJ hz₀ hg (f n).differentiableOn hz, norm_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have htail : z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖ ≤ δ / (C₀ * (M + 1)) →
        z.im * (‖f n z‖ * ‖deriv g z‖) ≤ δ := fun hwt ↦ by
      calc z.im * (‖f n z‖ * ‖deriv g z‖)
          = (‖f n z‖ * z.im ^ (1 / 2 : ℝ)) * (z.im ^ (1 / 2 : ℝ) * ‖deriv g z‖) := by
            nth_rw 1 [← rpow_half_mul_self hz]; ring
        _ ≤ (C₀ * M) * (δ / (C₀ * (M + 1))) := mul_le_mul
            (((le_div_iff₀ (Real.rpow_pos_of_pos hz _)).mp ((f n).norm_apply_le hz)).trans
              (mul_le_mul_of_nonneg_left (hf_norm n) hC₀.le)) hwt (by positivity) (by positivity)
        _ = δ * (C₀ * M / (C₀ * (M + 1))) := by ring
        _ ≤ δ := (mul_le_mul_of_nonneg_left ((div_le_one (by positivity :
            0 < C₀ * (M + 1))).mpr (by nlinarith)) hδ.le).trans_eq (mul_one δ)
    by_cases hz_im : z.im < r₀
    · exact htail ((ENNReal.ofReal_le_ofReal_iff hthr.le).mp ((le_iSup₂ (f := fun w
        (_ : 0 < w.im ∧ w.im < r₀) ↦ ENNReal.ofReal (w.im ^ (1 / 2 : ℝ) * ‖deriv g w‖)) z
          ⟨hz, hz_im⟩).trans hr₀_bound.le))
    · by_cases hz_norm : R₀ < ‖z‖
      · exact htail ((ENNReal.ofReal_le_ofReal_iff hthr.le).mp ((le_iSup₂ (f := fun w
          (_ : 0 < w.im ∧ R₀ < ‖w‖) ↦ ENNReal.ofReal (w.im ^ (1 / 2 : ℝ) * ‖deriv g w‖)) z
            ⟨hz, hz_norm⟩).trans (hR₀_bound R₀ le_rfl).le))
      · have hzK : z ∈ K := ⟨by simpa [mem_closedBall, dist_zero_right] using not_lt.mp hz_norm,
          not_lt.mp hz_im⟩
        have hfn_lt : ‖f n z‖ < δ / (B_K + 1) := by simpa [dist_zero_left] using hnK z hzK
        calc z.im * (‖f n z‖ * ‖deriv g z‖) = ‖f n z‖ * (z.im * ‖deriv g z‖) := by ring
          _ ≤ (δ / (B_K + 1)) * B_K := mul_le_mul hfn_lt.le
              ((hB ⟨z, hzK, rfl⟩).trans (le_max_left _ _)) (by positivity) (by positivity)
          _ = δ * (B_K / (B_K + 1)) := by ring
          _ ≤ δ := (mul_le_mul_of_nonneg_left ((div_le_one (by positivity :
              0 < B_K + 1)).mpr (by linarith)) hδ.le).trans_eq (mul_one δ)
  rw [halfPlaneBlochENorm_def, ← ofReal_norm]
  refine (add_le_add (ENNReal.ofReal_le_ofReal (by simpa [Real.dist_0_eq_abs] using hnI.le))
    hsem_bound).trans_lt ?_
  rw [← ENNReal.ofReal_add hδ.le hδ.le]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by rw [hδ_def]; linarith)
/-- **Compactness characterization for `uhpVolterraJ`** ( (ii), `𝓝 0`
form). -/
theorem isCompactHardyToBloch_uhpVolterraJ_iff :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) ↔
      Tendsto (uhpVolterraJSmallImSup g) (𝓝 0) (𝓝 0) ∧
        Tendsto (uhpVolterraJLargeNormSup g) atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨tendsto_uhpVolterraJSmallImSup_of_isCompact hz₀ hg h,
      tendsto_uhpVolterraJLargeNormSup_of_isCompact hz₀ hg h⟩,
    fun ⟨h1, h2⟩ ↦ isCompactHardyToBloch_uhpVolterraJ_of_vanishing hz₀ hg
      ((tendsto_uhpVolterraJSmallImSup_nhds_zero_iff g).mp h1) h2⟩
theorem isCompactHardyToBloch_uhpVolterraJ_iff_nhdsWithin :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ g f) ↔
      Tendsto (uhpVolterraJSmallImSup g) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (uhpVolterraJLargeNormSup g) atTop (𝓝 0) := by
  rw [isCompactHardyToBloch_uhpVolterraJ_iff hz₀ hg, tendsto_uhpVolterraJSmallImSup_nhds_zero_iff]
/-- Four-way compactness equivalence for `uhpVolterraI` ( (iv)). -/
theorem isCompactHardyToBloch_uhpVolterraI_tfae :
    List.TFAE
      [IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f),
       IsBoundedHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f),
       Tendsto (uhpVolterraISmallImSup g) (𝓝[>] 0) (𝓝 0),
       Set.EqOn g 0 UpperHalfPlane.upperHalfPlaneSet] := by
  tfae_have 1 → 2 := IsCompactHardyToBloch.isBoundedHardyToBloch
  tfae_have 2 → 4 := (isBoundedHardyToBloch_uhpVolterraI_iff hz₀ hg).mp
  tfae_have 4 → 1 := fun h0 ↦ ⟨0, fun f z hz ↦ by
    simp [HalfPlaneBlochSpace.zero_apply, uhpVolterraI_congr_uhp hz₀ h0 (fun _ _ ↦ rfl) hz,
      uhpVolterraI_apply], isCompactOperator_zero⟩
  tfae_have 4 → 3 := fun h0 ↦ by
    have hfun : uhpVolterraISmallImSup g = fun _ ↦ 0 := funext fun r ↦
      le_antisymm (uhpVolterraISmallImSup_le_iff.mpr fun z hz _ ↦ by
        rw [h0 hz, Pi.zero_apply, norm_zero, zero_div, ENNReal.ofReal_zero]) bot_le
    rw [hfun]; exact tendsto_const_nhds
  tfae_have 3 → 4 := fun hlim ↦ by
    obtain ⟨d, hd, hd_sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).mp
      ((tendsto_ennreal_zero_iff.mp hlim) 1 zero_lt_one)
    refine eqOn_zero_of_norm_le_mul_sqrt_im_of_im_lt (M := 1) (half_pos hd) hg fun z hz1 hz2 ↦ ?_
    have hreal : ‖g z‖ / z.im ^ (1 / 2 : ℝ) ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
      ((le_iSup₂ (f := fun w (_ : 0 < w.im ∧ w.im < d / 2) ↦
        ENNReal.ofReal (‖g w‖ / w.im ^ (1 / 2 : ℝ))) z ⟨hz1, hz2⟩).trans
        (hd_sub ⟨half_pos hd, half_lt_self hd⟩).le)
    rw [Real.sqrt_eq_rpow, one_mul]; exact (div_le_one (Real.rpow_pos_of_pos hz1 _)).mp hreal
  tfae_finish
theorem isCompactHardyToBloch_uhpVolterraI_iff :
    IsCompactHardyToBloch (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraI z₀ g f) ↔
      Set.EqOn g 0 UpperHalfPlane.upperHalfPlaneSet :=
  (isCompactHardyToBloch_uhpVolterraI_tfae hz₀ hg).out 1 4
end VolterraCompactness
/-! #### Non-Compact Counterexample $z \mapsto \exp(i z)$ and Compact Witness
$z \mapsto (z + i)^{-1}$ -/
private lemma norm_deriv_exp_I_mul (z : ℂ) :
    ‖deriv (fun w : ℂ ↦ exp (I * w)) z‖ = Real.exp (-z.im) := by
  have hd : deriv (fun w : ℂ ↦ exp (I * w)) z = I * exp (I * z) := by simp [mul_comm]
  rw [hd, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, show (I * z).re = -z.im by simp]
private lemma tendsto_uhpVolterraJSmallImSup_of_norm_deriv_le_one {g : ℂ → ℂ}
    (hg : ∀ z : ℂ, 0 < z.im → ‖deriv g z‖ ≤ 1) :
    Tendsto (uhpVolterraJSmallImSup g) (𝓝 0) (𝓝 0) := by
  rw [tendsto_uhpVolterraJSmallImSup_nhds_zero_iff, tendsto_ennreal_zero_iff]; intro ε hε
  obtain ⟨r, hr, hr_sub⟩ : ∃ r > 0, r ^ (1 / 2 : ℝ) < ε := ⟨min (ε ^ 2 / 2) 1, by positivity, by
    calc (min (ε ^ 2 / 2) 1) ^ (1 / 2 : ℝ) ≤ (ε ^ 2 / 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (min_le_left _ _) (by positivity)
      _ < (ε ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) (half_lt_self (sq_pos_of_pos hε)) (by positivity)
      _ = ε := by rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with d hd
  refine (uhpVolterraJSmallImSup_le_iff.mpr fun z hz1 hz2 ↦ ENNReal.ofReal_le_ofReal <|
    (mul_le_mul_of_nonneg_left (hg z hz1) (Real.rpow_nonneg hz1.le _)).trans <|
      (mul_one _).trans_le (Real.rpow_le_rpow hz1.le (hz2.le.trans hd.2.le)
        (by positivity))).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hr_sub)
theorem uhpVolterraJWeightNorm_exp_I_mul_lt_top :
    uhpVolterraJWeightNorm (fun z : ℂ ↦ exp (I * z)) < ⊤ := by
  rw [uhpVolterraJWeightNorm_lt_top_iff]; refine ⟨1, fun z hz ↦ ?_⟩; rw [norm_deriv_exp_I_mul]
  rcases le_total z.im 1 with hle | hge
  · exact (mul_le_mul (Real.rpow_le_rpow hz.le hle (by positivity))
      (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le (by norm_num)).trans_eq
      (by norm_num)
  · have hpow : z.im ^ (1 / 2 : ℝ) ≤ z.im := by
      simpa using Real.rpow_le_rpow_of_exponent_le hge (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hexp : z.im ≤ Real.exp (z.im - 1) := by linarith [Real.add_one_le_exp (z.im - 1)]
    exact (mul_le_mul_of_nonneg_right (hpow.trans hexp) (Real.exp_pos _).le).trans (by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_le_one_iff.mpr (by norm_num))
theorem isBoundedHardyToBloch_uhpVolterraJ_exp_I_mul {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    IsBoundedHardyToBloch
      (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ (fun z : ℂ ↦ exp (I * z)) f) :=
  (isBoundedHardyToBloch_uhpVolterraJ_iff hz₀
    isBoundedHolomorphicOn_exp_I_mul.differentiableOn).mpr uhpVolterraJWeightNorm_exp_I_mul_lt_top
theorem tendsto_uhpVolterraJSmallImSup_exp_I_mul :
    Tendsto (uhpVolterraJSmallImSup (fun z : ℂ ↦ exp (I * z))) (𝓝 0) (𝓝 0) :=
  tendsto_uhpVolterraJSmallImSup_of_norm_deriv_le_one fun z hz ↦ by
    rw [norm_deriv_exp_I_mul]; exact Real.exp_le_one_iff.mpr (by linarith)
theorem not_tendsto_uhpVolterraJLargeNormSup_exp_I_mul :
    ¬ Tendsto (uhpVolterraJLargeNormSup (fun z : ℂ ↦ exp (I * z))) atTop (𝓝 0) := by
  intro hlim
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    ((tendsto_ennreal_zero_iff.mp hlim) (Real.exp (-1)) (Real.exp_pos (-1)))
  set z : ℂ := ((|R| + 1 : ℝ) : ℂ) + I
  have hz_norm : R < ‖z‖ := (lt_of_le_of_lt (le_abs_self R) (lt_add_one _)).trans_le
    ((by simp [z, abs_of_pos (by positivity : 0 < |R| + 1)] : |R| + 1 ≤ |z.re|).trans
      (abs_re_le_norm z))
  have hle := (le_iSup₂ (f := fun w (_ : 0 < w.im ∧ R < ‖w‖) ↦
    ENNReal.ofReal (w.im ^ (1 / 2 : ℝ) * ‖deriv (fun u : ℂ ↦ exp (I * u)) w‖))
    z ⟨by simp [z], hz_norm⟩).trans_lt (hR R le_rfl)
  rw [norm_deriv_exp_I_mul] at hle
  simp only [z, add_im, ofReal_im, I_im, zero_add, Real.one_rpow, one_mul] at hle
  exact (lt_self_iff_false _).mp hle
theorem le_halfPlaneBlochENorm_uhpVolterraJ_exp_I_mul_shiftFun {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) (n : ℕ) :
    ENNReal.ofReal (1 / (2 * Real.exp 1)) ≤ halfPlaneBlochENorm
      (uhpVolterraJ z₀ (fun z : ℂ ↦ exp (I * z)) (halfPlaneShiftFun n)) := by
  let w : ℂ := (n : ℂ) + I
  have hw : w ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < w.im; simp [w]
  have hle := ofReal_im_mul_deriv_uhpVolterraJ_le hz₀
    isBoundedHolomorphicOn_exp_I_mul.differentiableOn (halfPlaneShiftFun n) hw
  rwa [show w.im * ‖halfPlaneShiftFun n w * deriv (fun z : ℂ ↦ exp (I * z)) w‖ =
      1 / (2 * Real.exp 1) by
    rw [halfPlaneShiftFun_apply_self n, show w.im = 1 by simp [w], one_mul, norm_mul,
      norm_deriv_exp_I_mul, show w.im = 1 by simp [w], Real.exp_neg, norm_inv, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one]; ring] at hle
/-- Non-compactness of `uhpVolterraJ z₀ (fun z ↦ exp (I * z))` ( (iii)).
-/
theorem not_isCompactHardyToBloch_uhpVolterraJ_exp_I_mul {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ¬ IsCompactHardyToBloch
      (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ (fun z : ℂ ↦ exp (I * z)) f) :=
  fun hcomp ↦ not_tendsto_uhpVolterraJLargeNormSup_exp_I_mul
    (tendsto_uhpVolterraJLargeNormSup_of_isCompact hz₀
      isBoundedHolomorphicOn_exp_I_mul.differentiableOn hcomp)
private lemma add_I_ne_zero {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : z + I ≠ 0 := by
  intro h0; have him := congrArg Complex.im h0; simp only [add_im, I_im, zero_im] at him
  have hz_pos : 0 < z.im := hz; linarith
private lemma deriv_inv_add_I {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    deriv (fun w : ℂ ↦ (w + I)⁻¹) z = -((z + I) ^ 2)⁻¹ := by
  have hd : HasDerivAt (fun w : ℂ ↦ (w + I)⁻¹) (-1 / (z + I) ^ 2) z := by
    simpa using ((hasDerivAt_id z).add_const I).fun_inv (add_I_ne_zero hz)
  rw [hd.deriv]; ring
/-- Bounded holomorphicity of `z ↦ (z + I)⁻¹` on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem isBoundedHolomorphicOn_inv_add_I :
    IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (fun z : ℂ ↦ (z + I)⁻¹) := by
  refine isBoundedHolomorphicOn_iff.mpr ⟨fun z hz ↦
    (((differentiableAt_id).add_const I).inv (add_I_ne_zero hz)).differentiableWithinAt,
    1, zero_le_one, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z.im := hz; rw [norm_inv]
  exact inv_le_one_of_one_le₀ ((by simp; linarith : (1 : ℝ) ≤ (z + I).im).trans
    ((le_abs_self _).trans (abs_im_le_norm _)))
theorem tendsto_uhpVolterraJSmallImSup_inv_add_I :
    Tendsto (uhpVolterraJSmallImSup (fun z : ℂ ↦ (z + I)⁻¹)) (𝓝 0) (𝓝 0) :=
  tendsto_uhpVolterraJSmallImSup_of_norm_deriv_le_one fun z hz ↦ by
    rw [deriv_inv_add_I hz, norm_neg, norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ ((by simp; linarith : (1 : ℝ) ≤ (z + I).im).trans
      ((le_abs_self _).trans (abs_im_le_norm _))))
theorem tendsto_uhpVolterraJLargeNormSup_inv_add_I :
    Tendsto (uhpVolterraJLargeNormSup (fun z : ℂ ↦ (z + I)⁻¹)) atTop (𝓝 0) := by
  rw [tendsto_ennreal_zero_iff]; intro ε hε
  have hlim : Tendsto (fun R : ℝ ↦ 4 * R ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (4 : ℝ)
  filter_upwards [Ici_mem_atTop (2 : ℝ), hlim (Iio_mem_nhds hε)] with R hR2 hR_lt
  rw [mem_Ici] at hR2
  refine (uhpVolterraJLargeNormSup_le_iff.mpr fun z hz1 hz2 ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hR_lt)
  have hz_pos : 0 < ‖z‖ := by linarith
  have htri : ‖z‖ / 2 ≤ ‖z + I‖ := by
    have h := norm_sub_norm_le z (-I); rw [sub_neg_eq_add, norm_neg, Complex.norm_I] at h; linarith
  rw [deriv_inv_add_I hz1, norm_neg, norm_inv, norm_pow]
  calc z.im ^ (1 / 2 : ℝ) * (‖z + I‖ ^ 2)⁻¹
      ≤ ‖z‖ ^ (1 / 2 : ℝ) * ((‖z‖ / 2) ^ 2)⁻¹ := mul_le_mul
        (Real.rpow_le_rpow hz1.le ((le_abs_self _).trans (abs_im_le_norm _)) (by positivity))
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) htri 2))
        (by positivity) (by positivity)
    _ = 4 * (‖z‖ ^ (1 / 2 : ℝ) / ‖z‖ ^ 2) := by ring
    _ = 4 * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg hz_pos.le, rpow_three_halves_eq hz_pos,
          show ‖z‖ ^ (2 : ℕ) = ‖z‖ * (‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 2 : ℝ)) by
            rw [rpow_half_mul_self hz_pos, sq]]
        field_simp [(Real.rpow_pos_of_pos hz_pos _).ne', hz_pos.ne']
    _ ≤ 4 * R ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left (by
        rw [Real.rpow_neg hz_pos.le, Real.rpow_neg (by linarith)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) hz2.le (by positivity)))
        (by norm_num)
/-- Compactness of `uhpVolterraJ z₀ (fun z ↦ (z + I)⁻¹)`. -/
theorem isCompactHardyToBloch_uhpVolterraJ_inv_add_I {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    IsCompactHardyToBloch
      (fun f : HalfPlaneHardyTwoSpace ↦ uhpVolterraJ z₀ (fun z : ℂ ↦ (z + I)⁻¹) f) :=
  (isCompactHardyToBloch_uhpVolterraJ_iff hz₀
    isBoundedHolomorphicOn_inv_add_I.differentiableOn).mpr
    ⟨tendsto_uhpVolterraJSmallImSup_inv_add_I, tendsto_uhpVolterraJLargeNormSup_inv_add_I⟩
/-- Nontriviality witness for `uhpVolterraJ z₀ (fun z ↦ (z + I)⁻¹)`. -/
theorem halfPlaneBlochENorm_uhpVolterraJ_inv_add_I_shiftFun_ne_zero {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneBlochENorm
      (uhpVolterraJ z₀ (fun z : ℂ ↦ (z + I)⁻¹) (halfPlaneShiftFun 0)) ≠ 0 := by
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
  have hlow := ofReal_im_mul_deriv_uhpVolterraJ_le hz₀
    isBoundedHolomorphicOn_inv_add_I.differentiableOn (halfPlaneShiftFun 0) hI
  rw [show Complex.I.im * ‖halfPlaneShiftFun 0 Complex.I * deriv (fun z : ℂ ↦ (z + I)⁻¹)
      Complex.I‖ = 1 / 8 by
    rw [show Complex.I = ((0 : ℕ) : ℂ) + I by simp, halfPlaneShiftFun_apply_self 0,
      show ((0 : ℕ) : ℂ) + I = Complex.I by simp, deriv_inv_add_I hI,
      show Complex.I.im = 1 by simp, one_mul, show Complex.I + Complex.I = 2 * Complex.I by ring]
    simp only [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_ofNat, Complex.norm_I, mul_one]
    norm_num] at hlow
  intro h0; rw [h0] at hlow; exact not_lt_of_ge hlow (ENNReal.ofReal_pos.mpr (by norm_num))
theorem not_eqOn_zero_uhpVolterraJ_inv_add_I_shiftFun {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ¬ Set.EqOn (uhpVolterraJ z₀ (fun z : ℂ ↦ (z + I)⁻¹) (halfPlaneShiftFun 0)) 0
      UpperHalfPlane.upperHalfPlaneSet := fun h0 ↦
  halfPlaneBlochENorm_uhpVolterraJ_inv_add_I_shiftFun_ne_zero hz₀
    (by rw [halfPlaneBlochENorm_congr_on_uhp h0, halfPlaneBlochENorm_zero])
end CompactnessTheorem
end Complex
