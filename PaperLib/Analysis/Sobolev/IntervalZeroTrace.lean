/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import PaperLib.Analysis.Sobolev.IntervalEmbedding
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# One-Dimensional `W^{1,2}_0(a, b)` Poincaré, Interior Trace, and Piecewise-Affine Hat Pairings

Reusable one-dimensional zero-boundary Sobolev infrastructure on bounded open intervals
`(a, b) ⊂ ℝ` (`a < b`), built directly on `TauCeti.W1p` and `TauCeti.w1p0Submodule`:

1. **Primitive formulas and interior pointwise bounds (`TauCeti.W1p`)**:
   for any `u ∈ W^{1,2}_0(a, b)` and `y ∈ [a, b]`, the continuous representative satisfies
   `ũ(y) = ∫ s in a..y, u'(s) = -∫ s in y..b, u'(s)`, yielding the one-sided trace bounds
   `ũ(y)^2 ≤ (y - a) ∫_a^y (u')^2` and `ũ(y)^2 ≤ (b - y) ∫_y^b (u')^2` as well as the global
   bound `ũ(y)^2 ≤ (b - a) ∫_a^b (u')^2`.
2. **Sharp 1D Poincaré inequality on `W^{1,2}_0(a, b)`**:
   `∫_a^b u(y)^2 dy ≤ ((b - a)^2 / 2) ∫_a^b u'(y)^2 dy` and the corresponding `L²` norm bound.
3. **Piecewise-affine two-point interface hat functions (`intervalHat`, `intervalHatW1p0`)**:
   for any interior node `h ∈ (a, b)`, the hat function `Λ_{a,b,h}` equal to `(y - a)/(h - a)` on
   `[a, h]` and `(b - y)/(b - h)` on `[h, b]` belongs to `W^{1,2}_0(a, b)` with `L²` norm squared
   `(b - a) / 3`, Dirichlet energy `(h - a)⁻¹ + (b - h)⁻¹`, exact weak-gradient pairing
   `∫_a^b u'(y) Λ'_{a,b,h}(y) dy = ũ(h)/(h - a) + ũ(h)/(b - h)`, and convective integration by
   parts `-(1/2) ∫_a^b u(y)^2 Λ'_{a,b,h}(y) dy = ∫_a^b u(y) u'(y) Λ_{a,b,h}(y) dy`.
4. **Positive and sharpness witnesses** on `(-1, 1)` at `h = 0` for `y ↦ 1 - y^2`.

## Main declarations

* `TauCeti.W1p.intervalRepresentativeL_eq_intervalIntegral_left`,
  `TauCeti.W1p.intervalRepresentativeL_eq_neg_intervalIntegral_right`
* `TauCeti.W1p.intervalRepresentativeL_sq_le_sub_mul_integral_gradient_sq_left`,
  `TauCeti.W1p.intervalRepresentativeL_sq_le_sub_mul_integral_gradient_sq_right`,
  `TauCeti.W1p.intervalRepresentativeL_sq_le_length_mul_integral_gradient_sq`
* `TauCeti.W1p.integral_value_sq_le_poincare_Ioo`,
  `TauCeti.W1p.norm_value_sq_le_poincare_Ioo`
* `TauCeti.W1p.intervalHat`, `TauCeti.W1p.intervalHatDeriv`,
  `TauCeti.W1p.continuous_intervalHat`, `TauCeti.W1p.integral_intervalHat_sq`,
  `TauCeti.W1p.intervalHatW1p0`, `TauCeti.W1p.intervalHatW1p0_mem`,
  `TauCeti.W1p.intervalRepresentativeL_intervalHatW1p0`,
  `TauCeti.W1p.gradient_intervalHatW1p0_ae`, `TauCeti.W1p.integral_gradient_intervalHatW1p0_sq`
* `TauCeti.W1p.integral_gradient_mul_gradient_intervalHatW1p0`,
  `TauCeti.W1p.integral_value_sq_mul_gradient_intervalHatW1p0`
* `TauCeti.W1p.integral_intervalHat_sq_unit`,
  `TauCeti.W1p.exists_w1p0_quadratic_pairing_unit`

## References

* Marius Tucsnak, Zhuo Xu, *Global Exponential Stabilization for a Simplified Fluid-Particle
  Interaction System*, arXiv:2501.11446 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace TauCeti.W1p

/-! ### 1. Cauchy–Schwarz Helper and `W^{1,2}_0(a, b)` Primitive / Trace Bounds -/

section ZeroTraceBounds

private lemma sq_integral_le_sub_mul_integral_sq {c d : ℝ} (hcd : c ≤ d) {f : ℝ → ℝ}
    (hf1 : IntervalIntegrable f volume c d)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume c d) :
    (∫ x in c..d, f x) ^ 2 ≤ (d - c) * ∫ x in c..d, f x ^ 2 := by
  rcases hcd.eq_or_lt with rfl | hlt
  · simp
  have hdc : 0 < d - c := sub_pos.mpr hlt
  set I : ℝ := ∫ x in c..d, f x
  set m : ℝ := I / (d - c)
  have hvar_int : IntervalIntegrable (fun x ↦ (f x - m) ^ 2) volume c d := by
    have heq : (fun x ↦ (f x - m) ^ 2) = fun x ↦ f x ^ 2 - 2 * m * f x + m ^ 2 := by
      ext x; ring
    rw [heq]
    exact (hf2.sub (hf1.const_mul (2 * m))).add intervalIntegrable_const
  have hvar_nn : 0 ≤ ∫ x in c..d, (f x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _
  have hvar_eq : ∫ x in c..d, (f x - m) ^ 2 =
      (∫ x in c..d, f x ^ 2) - 2 * m * I + (d - c) * m ^ 2 := by
    have heq : (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - 2 * m * f x) + m ^ 2 := by
      ext x; ring
    rw [heq, intervalIntegral.integral_add (hf2.sub (hf1.const_mul (2 * m)))
      intervalIntegrable_const, intervalIntegral.integral_sub hf2 (hf1.const_mul (2 * m)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hid : (d - c) * (-2 * m * I + (d - c) * m ^ 2) = -(I ^ 2) := by
    dsimp only [m]
    field_simp
    ring
  have hmul : 0 ≤ (d - c) * ((∫ x in c..d, f x ^ 2) - 2 * m * I + (d - c) * m ^ 2) :=
    mul_nonneg hdc.le (hvar_eq ▸ hvar_nn)
  nlinarith

local instance instIsFiniteMeasureIoo {a b : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma intervalIntegrable_gradient_sq {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    IntervalIntegrable (fun s ↦ gradient u s ^ 2) volume a b := by
  have hg : IntegrableOn (fun s ↦ gradient u s ^ 2) (Ioo a b) volume := by
    change Integrable (fun s ↦ gradient u s ^ 2) (volume.restrict (Ioo a b))
    simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (gradient u)).norm.integrable_sq
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hg

private lemma intervalIntegrable_gradient' {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    IntervalIntegrable (gradient u) volume a b := by
  have hg : IntegrableOn (gradient u) (Ioo a b) volume :=
    (Lp.memLp (gradient u)).integrable (by norm_num)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hg

/-- Left-endpoint trace vanishes for `u ∈ W^{1,2}_0(a, b)`. -/
theorem intervalRepresentativeL_eq_zero_left {a b : ℝ} (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    intervalRepresentativeL hab u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 := by
  have htr := intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hu
  rw [intervalTraceL_apply] at htr
  exact congrArg Prod.fst htr

/-- Right-endpoint trace vanishes for `u ∈ W^{1,2}_0(a, b)`. -/
theorem intervalRepresentativeL_eq_zero_right {a b : ℝ} (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    intervalRepresentativeL hab u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 := by
  have htr := intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hu
  rw [intervalTraceL_apply] at htr
  exact congrArg Prod.snd htr

/-- **Left primitive formula**: for `u ∈ W^{1,2}_0(a, b)` and `y ∈ [a, b]`,
`ũ(y) = ∫ s in a..y, u'(s)`. -/
theorem intervalRepresentativeL_eq_intervalIntegral_left {a b : ℝ} (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (y : Icc a b) :
    intervalRepresentativeL hab u y = ∫ s in a..y.val, gradient u s := by
  have hftc := integral_gradient_eq_intervalRepresentativeL_sub hab u
    ⟨a, left_mem_Icc.mpr hab.le⟩ y
  rw [intervalRepresentativeL_eq_zero_left hab hu, sub_zero] at hftc
  exact hftc.symm

/-- **Right primitive formula**: for `u ∈ W^{1,2}_0(a, b)` and `y ∈ [a, b]`,
`ũ(y) = -∫ s in y..b, u'(s)`. -/
theorem intervalRepresentativeL_eq_neg_intervalIntegral_right {a b : ℝ} (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (y : Icc a b) :
    intervalRepresentativeL hab u y = -(∫ s in y.val..b, gradient u s) := by
  have hftc := integral_gradient_eq_intervalRepresentativeL_sub hab u
    y ⟨b, right_mem_Icc.mpr hab.le⟩
  rw [intervalRepresentativeL_eq_zero_right hab hu, zero_sub] at hftc
  linarith

/-- **Left interior trace bound**: for `u ∈ W^{1,2}_0(a, b)` and `y ∈ [a, b]`,
`ũ(y)^2 ≤ (y - a) * ∫ s in a..y, u'(s)^2`. -/
theorem intervalRepresentativeL_sq_le_sub_mul_integral_gradient_sq_left {a b : ℝ} (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (y : Icc a b) :
    intervalRepresentativeL hab u y ^ 2 ≤ (y.val - a) * ∫ s in a..y.val, gradient u s ^ 2 := by
  rw [intervalRepresentativeL_eq_intervalIntegral_left hab hu y]
  have hsub : uIcc a y.val ⊆ uIcc a b := by
    rw [uIcc_of_le y.property.1, uIcc_of_le hab.le]
    exact Icc_subset_Icc_right y.property.2
  exact sq_integral_le_sub_mul_integral_sq y.property.1
    ((intervalIntegrable_gradient' hab u).mono_set hsub)
    ((intervalIntegrable_gradient_sq hab u).mono_set hsub)

/-- **Right interior trace bound**: for `u ∈ W^{1,2}_0(a, b)` and `y ∈ [a, b]`,
`ũ(y)^2 ≤ (b - y) * ∫ s in y..b, u'(s)^2`. -/
theorem intervalRepresentativeL_sq_le_sub_mul_integral_gradient_sq_right {a b : ℝ} (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (y : Icc a b) :
    intervalRepresentativeL hab u y ^ 2 ≤ (b - y.val) * ∫ s in y.val..b, gradient u s ^ 2 := by
  rw [intervalRepresentativeL_eq_neg_intervalIntegral_right hab hu y, neg_sq]
  have hsub : uIcc y.val b ⊆ uIcc a b := by
    rw [uIcc_of_le y.property.2, uIcc_of_le hab.le]
    exact Icc_subset_Icc_left y.property.1
  exact sq_integral_le_sub_mul_integral_sq y.property.2
    ((intervalIntegrable_gradient' hab u).mono_set hsub)
    ((intervalIntegrable_gradient_sq hab u).mono_set hsub)

/-- **Global interior trace bound**: for `u ∈ W^{1,2}_0(a, b)` and `y ∈ [a, b]`,
`ũ(y)^2 ≤ (b - a) * ∫ s in a..b, u'(s)^2`. -/
theorem intervalRepresentativeL_sq_le_length_mul_integral_gradient_sq {a b : ℝ} (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (y : Icc a b) :
    intervalRepresentativeL hab u y ^ 2 ≤ (b - a) * ∫ s in a..b, gradient u s ^ 2 := by
  have hleft := intervalRepresentativeL_sq_le_sub_mul_integral_gradient_sq_left hab hu y
  have hint_le : ∫ s in a..y.val, gradient u s ^ 2 ≤ ∫ s in a..b, gradient u s ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_gradient_sq hab u).mono_set
        (by rw [uIcc_of_le y.property.1, uIcc_of_le hab.le]
            exact Icc_subset_Icc_right y.property.2))
      ((intervalIntegrable_gradient_sq hab u).mono_set
        (by rw [uIcc_of_le y.property.2, uIcc_of_le hab.le]
            exact Icc_subset_Icc_left y.property.1))
    have hnn : 0 ≤ ∫ s in y.val..b, gradient u s ^ 2 :=
      intervalIntegral.integral_nonneg y.property.2 fun _ _ ↦ sq_nonneg _
    linarith
  have hnn_int : 0 ≤ ∫ s in a..y.val, gradient u s ^ 2 :=
    intervalIntegral.integral_nonneg y.property.1 fun _ _ ↦ sq_nonneg _
  calc intervalRepresentativeL hab u y ^ 2
      ≤ (y.val - a) * ∫ s in a..y.val, gradient u s ^ 2 := hleft
    _ ≤ (b - a) * ∫ s in a..y.val, gradient u s ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [y.property.2]) hnn_int
    _ ≤ (b - a) * ∫ s in a..b, gradient u s ^ 2 :=
        mul_le_mul_of_nonneg_left hint_le (sub_nonneg.mpr hab.le)

/-- **Sharp 1D Poincaré inequality on `W^{1,2}_0(a, b)`** (integral form):
`∫ y in a..b, u(y)^2 ≤ ((b - a)^2 / 2) * ∫ y in a..b, u'(y)^2`. -/
theorem integral_value_sq_le_poincare_Ioo {a b : ℝ} (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ y in a..b, value u y ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ y in a..b, gradient u y ^ 2 := by
  set G : ℝ := ∫ y in a..b, gradient u y ^ 2
  have hG_nn : 0 ≤ G := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hrep_eq : ∫ y in a..b, value u y ^ 2 =
      ∫ y in a..b, intervalRepresentativeL hab u (projIcc a b hab.le y) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_intervalRepresentativeL hab u] with y hy
    rw [hy]
  have hpt : ∀ y ∈ Ioc a b,
      intervalRepresentativeL hab u (projIcc a b hab.le y) ^ 2 ≤ (y - a) * G := by
    intro y hy
    have hyIcc : y ∈ Icc a b := Ioc_subset_Icc_self hy
    rw [projIcc_of_mem hab.le hyIcc]
    have hleft := intervalRepresentativeL_sq_le_sub_mul_integral_gradient_sq_left hab hu ⟨y, hyIcc⟩
    have hint_le : ∫ s in a..y, gradient u s ^ 2 ≤ G := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_gradient_sq hab u).mono_set
          (by rw [uIcc_of_le hyIcc.1, uIcc_of_le hab.le]
              exact Icc_subset_Icc_right hyIcc.2))
        ((intervalIntegrable_gradient_sq hab u).mono_set
          (by rw [uIcc_of_le hyIcc.2, uIcc_of_le hab.le]
              exact Icc_subset_Icc_left hyIcc.1))
      have hnn : 0 ≤ ∫ s in y..b, gradient u s ^ 2 :=
        intervalIntegral.integral_nonneg hyIcc.2 fun _ _ ↦ sq_nonneg _
      linarith
    exact hleft.trans (mul_le_mul_of_nonneg_left hint_le (sub_nonneg.mpr hyIcc.1))
  have hcont_rep : IntervalIntegrable
      (fun y ↦ intervalRepresentativeL hab u (projIcc a b hab.le y) ^ 2) volume a b :=
    (((intervalRepresentativeL hab u).continuous.comp continuous_projIcc).pow 2).intervalIntegrable
      a b
  have hcont_rhs : IntervalIntegrable (fun y ↦ (y - a) * G) volume a b :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable a b
  have hmono : ∫ y in a..b, intervalRepresentativeL hab u (projIcc a b hab.le y) ^ 2 ≤
      ∫ y in a..b, (y - a) * G := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
    exact setIntegral_mono_on hcont_rep.1 hcont_rhs.1 measurableSet_Ioc hpt
  have hrhs_eq : ∫ y in a..b, (y - a) * G = ((b - a) ^ 2 / 2) * G := by
    have hderiv : ∀ y ∈ uIcc a b, HasDerivAt (fun x ↦ ((x - a) ^ 2 / 2) * G) ((y - a) * G) y :=
      fun y _ ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2 / 2) (y - a) y := by
          have h1 : HasDerivAt (fun x : ℝ ↦ x - a) 1 y := (hasDerivAt_id y).sub_const a
          simpa using ((h1.pow 2).div_const (2 : ℝ)).congr_deriv (by ring)
        exact (hd.mul_const G)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_rhs]
    ring
  rw [hrep_eq]
  exact hmono.trans_eq hrhs_eq

/-- **Sharp 1D Poincaré inequality on `W^{1,2}_0(a, b)`** (`L²` norm form):
`‖value u‖ ^ 2 ≤ ((b - a) ^ 2 / 2) * ‖gradient u‖ ^ 2`. -/
theorem norm_value_sq_le_poincare_Ioo {a b : ℝ} (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖value u‖ ^ 2 ≤ ((b - a) ^ 2 / 2) * ‖gradient u‖ ^ 2 := by
  have hv_int : ∫ y in a..b, value u y ^ 2 = ‖value u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      ← integral_value_sq_eq_norm_value_sq]
    rfl
  have hg_int : ∫ y in a..b, gradient u y ^ 2 = ‖gradient u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      ← integral_norm_gradient_sq_eq_norm_gradient_sq]
    simp [Opens.coe_mk, Real.norm_eq_abs, sq_abs]
  rw [← hv_int, ← hg_int]
  exact integral_value_sq_le_poincare_Ioo hab hu

end ZeroTraceBounds

/-! ### 2. Piecewise-Affine Two-Point Interface Hat Functions -/

section IntervalHat

/-- Piecewise-affine two-point interface hat function on `[a, b]` peaking at `h ∈ (a, b)`:
`Λ(y) = (y - a) / (h - a)` for `y ≤ h` and `(b - y) / (b - h)` for `h < y`. -/
def intervalHat (a b h y : ℝ) : ℝ :=
  if y ≤ h then (y - a) / (h - a) else (b - y) / (b - h)

/-- Unfolding identity for `TauCeti.W1p.intervalHat`. -/
theorem intervalHat_def (a b h y : ℝ) :
    intervalHat a b h y = if y ≤ h then (y - a) / (h - a) else (b - y) / (b - h) := rfl

/-- Left-branch formula for `TauCeti.W1p.intervalHat` when `y ≤ h`. -/
theorem intervalHat_of_le {a b h y : ℝ} (hy : y ≤ h) :
    intervalHat a b h y = (y - a) / (h - a) := by
  simp [intervalHat, hy]

/-- Right-branch formula for `TauCeti.W1p.intervalHat` when `h ≤ y` and `a < h < b`. -/
theorem intervalHat_of_ge {a b h y : ℝ} (ha : a < h) (hb : h < b) (hy : h ≤ y) :
    intervalHat a b h y = (b - y) / (b - h) := by
  rcases hy.eq_or_lt with rfl | hgt
  · rw [intervalHat_of_le le_rfl, div_self (sub_ne_zero.mpr ha.ne'),
      div_self (sub_ne_zero.mpr hb.ne')]
  · simp [intervalHat, not_le.mpr hgt]

@[simp]
theorem intervalHat_left {a b h : ℝ} (ha : a < h) : intervalHat a b h a = 0 := by
  rw [intervalHat_of_le ha.le, sub_self, zero_div]

@[simp]
theorem intervalHat_right {a b h : ℝ} (ha : a < h) (hb : h < b) : intervalHat a b h b = 0 := by
  rw [intervalHat_of_ge ha hb hb.le, sub_self, zero_div]

@[simp]
theorem intervalHat_node {a b h : ℝ} (ha : a < h) : intervalHat a b h h = 1 := by
  rw [intervalHat_of_le le_rfl, div_self (sub_ne_zero.mpr ha.ne')]

/-- Continuity of `TauCeti.W1p.intervalHat` on `ℝ` for `a < h < b`. -/
theorem continuous_intervalHat {a b h : ℝ} (ha : a < h) (hb : h < b) :
    Continuous (intervalHat a b h) := by
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
  · exact (continuous_id.sub continuous_const).div_const _
  · exact (continuous_const.sub continuous_id).div_const _
  · intro y hy
    rw [hy, div_self (sub_ne_zero.mpr ha.ne'), div_self (sub_ne_zero.mpr hb.ne')]

/-- Nonnegativity of `TauCeti.W1p.intervalHat` on `[a, b]` for `a < h < b`. -/
theorem intervalHat_nonneg {a b h y : ℝ} (ha : a < h) (hb : h < b) (hy : y ∈ Icc a b) :
    0 ≤ intervalHat a b h y := by
  by_cases hle : y ≤ h
  · rw [intervalHat_of_le hle]
    exact div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr ha).le
  · rw [intervalHat_of_ge ha hb (le_of_not_ge hle)]
    exact div_nonneg (sub_nonneg.mpr hy.2) (sub_pos.mpr hb).le

/-- Upper bound `intervalHat a b h y ≤ 1` for `a < h < b`. -/
theorem intervalHat_le_one {a b h y : ℝ} (ha : a < h) (hb : h < b) :
    intervalHat a b h y ≤ 1 := by
  by_cases hle : y ≤ h
  · rw [intervalHat_of_le hle]
    exact (div_le_one (sub_pos.mpr ha)).mpr (by linarith)
  · rw [intervalHat_of_ge ha hb (le_of_not_ge hle)]
    exact (div_le_one (sub_pos.mpr hb)).mpr (by linarith [not_le.mp hle])

/-- Exact `L²(a, b)` squared norm of `TauCeti.W1p.intervalHat`:
`∫ y in a..b, intervalHat a b h y ^ 2 = (b - a) / 3`. -/
theorem integral_intervalHat_sq {a b h : ℝ} (ha : a < h) (hb : h < b) :
    ∫ y in a..b, intervalHat a b h y ^ 2 = (b - a) / 3 := by
  have hc : Continuous (fun y ↦ intervalHat a b h y ^ 2) := (continuous_intervalHat ha hb).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a h) (hc.intervalIntegrable h b)]
  have hL : ∫ y in a..h, intervalHat a b h y ^ 2 = (h - a) / 3 := by
    have hcongr : ∫ y in a..h, intervalHat a b h y ^ 2 =
        ∫ y in a..h, ((y - a) / (h - a)) ^ 2 := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le ha.le] at hy
      rw [intervalHat_of_le hy.2]
    have hder : ∀ y ∈ uIcc a h,
        HasDerivAt (fun x ↦ (x - a) ^ 3 / (3 * (h - a) ^ 2)) (((y - a) / (h - a)) ^ 2) y :=
      fun y _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ x - a) 1 y := (hasDerivAt_id y).sub_const a
        have h3 := (h1.pow 3).div_const (3 * (h - a) ^ 2)
        refine h3.congr_deriv ?_
        have hne : h - a ≠ 0 := sub_ne_zero.mpr ha.ne'
        field_simp
        ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((((continuous_id.sub continuous_const).div_const _).pow 2).intervalIntegrable a h)]
    have hne : h - a ≠ 0 := sub_ne_zero.mpr ha.ne'
    field_simp
    ring
  have hR : ∫ y in h..b, intervalHat a b h y ^ 2 = (b - h) / 3 := by
    have hcongr : ∫ y in h..b, intervalHat a b h y ^ 2 =
        ∫ y in h..b, ((b - y) / (b - h)) ^ 2 := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hb.le] at hy
      rw [intervalHat_of_ge ha hb hy.1]
    have hder : ∀ y ∈ uIcc h b,
        HasDerivAt (fun x ↦ -(b - x) ^ 3 / (3 * (b - h) ^ 2)) (((b - y) / (b - h)) ^ 2) y :=
      fun y _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ b - x) (-1) y := by
          simpa using (hasDerivAt_id' y).const_sub b
        have h3 := (h1.pow 3).neg.div_const (3 * (b - h) ^ 2)
        refine h3.congr_deriv ?_
        have hne : b - h ≠ 0 := sub_ne_zero.mpr hb.ne'
        field_simp
        ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((((continuous_const.sub continuous_id).div_const _).pow 2).intervalIntegrable h b)]
    have hne : b - h ≠ 0 := sub_ne_zero.mpr hb.ne'
    field_simp
    ring
  rw [hL, hR]
  ring

/-- Piecewise-constant derivative `(h - a)⁻¹` (for `y ≤ h`) and `-(b - h)⁻¹` (for `y > h`)
of `TauCeti.W1p.intervalHat`. -/
def intervalHatDeriv (a b h y : ℝ) : ℝ :=
  if y ≤ h then (h - a)⁻¹ else -(b - h)⁻¹

/-- Unfolding identity for `TauCeti.W1p.intervalHatDeriv`. -/
theorem intervalHatDeriv_def (a b h y : ℝ) :
    intervalHatDeriv a b h y = if y ≤ h then (h - a)⁻¹ else -(b - h)⁻¹ := rfl

/-- Left-branch value of `TauCeti.W1p.intervalHatDeriv`. -/
theorem intervalHatDeriv_of_le {a b h y : ℝ} (hy : y ≤ h) :
    intervalHatDeriv a b h y = (h - a)⁻¹ := by
  simp [intervalHatDeriv, hy]

/-- Right-branch value of `TauCeti.W1p.intervalHatDeriv`. -/
theorem intervalHatDeriv_of_gt {a b h y : ℝ} (hy : h < y) :
    intervalHatDeriv a b h y = -(b - h)⁻¹ := by
  simp [intervalHatDeriv, not_le.mpr hy]

private lemma intervalIntegrable_intervalHatDeriv (a b h c d : ℝ) :
    IntervalIntegrable (intervalHatDeriv a b h) volume c d := by
  have hm : Measurable (intervalHatDeriv a b h) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  let M : ℝ := max |(h - a)⁻¹| |(b - h)⁻¹|
  have hbound : ∀ x, ‖intervalHatDeriv a b h x‖ ≤ ‖M‖ := fun x ↦ by
    have h1 : ‖intervalHatDeriv a b h x‖ ≤ M := by
      dsimp only [intervalHatDeriv, M]
      split_ifs <;> simp [Real.norm_eq_abs]
    exact h1.trans (le_abs_self M)
  exact (intervalIntegrable_const (c := M)).mono_fun hm.aestronglyMeasurable
    (Eventually.of_forall hbound)

private lemma intervalIntegral_intervalHatDeriv_eq {a b h y : ℝ} (ha : a < h) (hb : h < b)
    (hy : y ∈ Icc a b) :
    ∫ s in a..y, intervalHatDeriv a b h s = intervalHat a b h y := by
  by_cases hle : y ≤ h
  · rw [intervalHat_of_le hle]
    have hcongr : ∫ s in a..y, intervalHatDeriv a b h s = ∫ _s in a..y, (h - a)⁻¹ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hy.1] at hs
      exact intervalHatDeriv_of_le (hs.2.trans hle)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
  · have hgt : h < y := lt_of_not_ge hle
    rw [intervalHat_of_ge ha hb hgt.le]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_intervalHatDeriv a b h a h)
      (intervalIntegrable_intervalHatDeriv a b h h y)
    have hL : ∫ s in a..h, intervalHatDeriv a b h s = 1 := by
      have hcongr : ∫ s in a..h, intervalHatDeriv a b h s = ∫ _s in a..h, (h - a)⁻¹ := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ha.le] at hs
        exact intervalHatDeriv_of_le hs.2
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul,
        mul_inv_cancel₀ (sub_ne_zero.mpr ha.ne')]
    have hR : ∫ s in h..y, intervalHatDeriv a b h s = -(y - h) / (b - h) := by
      have hcongr : ∫ s in h..y, intervalHatDeriv a b h s = ∫ _s in h..y, -(b - h)⁻¹ := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [uIoc_of_le hgt.le] at hs
        exact intervalHatDeriv_of_gt hs.1
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hsplit, hL, hR]
    have hne : b - h ≠ 0 := sub_ne_zero.mpr hb.ne'
    field_simp
    ring

local instance instIsFiniteMeasureIooHat {a b : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Existence and explicit value/gradient characterization of the `W^{1,2}_0(a, b)` hat
function for `a < h < b`. -/
theorem exists_w1p0_intervalHat {a b h : ℝ} (ha : a < h) (hb : h < b) :
    ∃ φ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      φ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ∧
      intervalRepresentativeL (ha.trans hb) φ =
        ⟨fun y : Icc a b ↦ intervalHat a b h y.val,
          (continuous_intervalHat ha hb).continuousOn.domRestrict⟩ ∧
      gradient φ =ᵐ[volume.restrict (Ioo a b)] intervalHatDeriv a b h := by
  have hab : a < b := ha.trans hb
  have hd_int : IntegrableOn (intervalHatDeriv a b h) (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (intervalIntegrable_intervalHatDeriv a b h a b)
  have hd_memLp : MemLp (intervalHatDeriv a b h) 2 (volume.restrict (Ioo a b)) := by
    have hm : Measurable (intervalHatDeriv a b h) :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    let M : ℝ := max |(h - a)⁻¹| |(b - h)⁻¹|
    exact MemLp.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun x ↦ by
      dsimp only [intervalHatDeriv, M]
      split_ifs <;> simp [Real.norm_eq_abs])
  have hv_memLp : MemLp (intervalHat a b h) 2 (volume.restrict (Ioo a b)) :=
    (continuous_intervalHat ha hb).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hline_prim : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun y ↦ ∫ s in a..y, intervalHatDeriv a b h s) (intervalHatDeriv a b h) 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hd_int
  have hline : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (intervalHat a b h) (intervalHatDeriv a b h) 1 := by
    refine hline_prim.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact intervalIntegral_intervalHatDeriv_eq ha hb (Ioo_subset_Icc_self hy)
  have hfderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (intervalHat a b h) (fun y ↦ innerSL ℝ (intervalHatDeriv a b h y)) := by
    apply TauCeti.hasWeakFDerivOn_iff.2
    intro v
    simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline.smul_direction v
  let φ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    W1p.mk (hv_memLp.toLp (intervalHat a b h)) (hd_memLp.toLp (intervalHatDeriv a b h))
      ((hfderiv.congr_ae hv_memLp.coeFn_toLp.symm).congr_ae_deriv
        (by filter_upwards [hd_memLp.coeFn_toLp] with t ht; rw [ht]))
  have hval : value φ =ᵐ[volume.restrict (Ioo a b)] intervalHat a b h := by
    rw [value_mk]
    exact hv_memLp.coeFn_toLp
  have hgrad : gradient φ =ᵐ[volume.restrict (Ioo a b)] intervalHatDeriv a b h := by
    rw [gradient_mk]
    exact hd_memLp.coeFn_toLp
  let wMap : C(Icc a b, ℝ) :=
    ⟨fun y : Icc a b ↦ intervalHat a b h y.val,
      (continuous_intervalHat ha hb).continuousOn.domRestrict⟩
  have hrep : intervalRepresentativeL hab φ = wMap := by
    refine (intervalRepresentativeL_eq_iff hab φ wMap).mpr ?_
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with y hy hmem
    dsimp only [wMap, ContinuousMap.coe_mk]
    rwa [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
  have hmem0 : φ ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
    rw [mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp) hab, intervalTraceL_apply, hrep]
    exact Prod.ext (intervalHat_left ha) (intervalHat_right ha hb)
  exact ⟨φ, hmem0, hrep, hgrad⟩

/-- The piecewise-affine interface hat function `intervalHat a b h` realized in
`W^{1,2}(a, b)` (and lying in `W^{1,2}_0(a, b)`) for `a < h < b`. -/
def intervalHatW1p0 {a b h : ℝ} (ha : a < h) (hb : h < b) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  (exists_w1p0_intervalHat ha hb).choose

/-- `TauCeti.W1p.intervalHatW1p0` belongs to `W^{1,2}_0(a, b)`. -/
theorem intervalHatW1p0_mem {a b h : ℝ} (ha : a < h) (hb : h < b) :
    intervalHatW1p0 ha hb ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  (exists_w1p0_intervalHat ha hb).choose_spec.1

/-- Pointwise evaluation of the continuous representative of `TauCeti.W1p.intervalHatW1p0` on
`[a, b]`. -/
theorem intervalRepresentativeL_intervalHatW1p0 {a b h : ℝ} (ha : a < h) (hb : h < b)
    (y : Icc a b) :
    intervalRepresentativeL (ha.trans hb) (intervalHatW1p0 ha hb) y = intervalHat a b h y.val := by
  have hrep := (exists_w1p0_intervalHat ha hb).choose_spec.2.1
  exact congrArg (fun f : C(Icc a b, ℝ) ↦ f y) hrep

/-- Almost-everywhere identification of the value of `TauCeti.W1p.intervalHatW1p0` with
`TauCeti.W1p.intervalHat`. -/
theorem value_intervalHatW1p0_ae {a b h : ℝ} (ha : a < h) (hb : h < b) :
    value (intervalHatW1p0 ha hb) =ᵐ[volume.restrict (Ioo a b)] intervalHat a b h := by
  filter_upwards [value_ae_eq_intervalRepresentativeL (ha.trans hb) (intervalHatW1p0 ha hb),
    ae_restrict_mem measurableSet_Ioo] with y hy hmem
  rw [hy, intervalRepresentativeL_intervalHatW1p0,
    projIcc_of_mem (ha.trans hb).le (Ioo_subset_Icc_self hmem)]

/-- Almost-everywhere identification of the weak gradient of `TauCeti.W1p.intervalHatW1p0` with
`TauCeti.W1p.intervalHatDeriv`. -/
theorem gradient_intervalHatW1p0_ae {a b h : ℝ} (ha : a < h) (hb : h < b) :
    gradient (intervalHatW1p0 ha hb) =ᵐ[volume.restrict (Ioo a b)] intervalHatDeriv a b h :=
  (exists_w1p0_intervalHat ha hb).choose_spec.2.2

/-- Exact Dirichlet energy of `TauCeti.W1p.intervalHatW1p0`:
`∫ y in a..b, gradient (intervalHatW1p0 ha hb) y ^ 2 = (h - a)⁻¹ + (b - h)⁻¹`. -/
theorem integral_gradient_intervalHatW1p0_sq {a b h : ℝ} (ha : a < h) (hb : h < b) :
    ∫ y in a..b, gradient (intervalHatW1p0 ha hb) y ^ 2 = (h - a)⁻¹ + (b - h)⁻¹ := by
  have hab : a < b := ha.trans hb
  have hcongr : ∫ y in a..b, gradient (intervalHatW1p0 ha hb) y ^ 2 =
      ∫ y in a..b, intervalHatDeriv a b h y ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [gradient_intervalHatW1p0_ae ha hb] with y hy
    rw [hy]
  have hc_int : IntervalIntegrable (fun y ↦ intervalHatDeriv a b h y ^ 2) volume a b := by
    have hm : Measurable (fun y ↦ intervalHatDeriv a b h y ^ 2) :=
      (Measurable.ite measurableSet_Iic measurable_const measurable_const).pow_const 2
    let M : ℝ := max ((h - a)⁻¹ ^ 2) ((b - h)⁻¹ ^ 2)
    refine (intervalIntegrable_const (c := M)).mono_fun hm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have h1 : ‖intervalHatDeriv a b h x ^ 2‖ ≤ M := by
      dsimp only [intervalHatDeriv, M]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      split_ifs
      · exact le_max_left ((h - a)⁻¹ ^ 2) ((b - h)⁻¹ ^ 2)
      · rw [neg_sq]
        exact le_max_right ((h - a)⁻¹ ^ 2) ((b - h)⁻¹ ^ 2)
    exact h1.trans (le_abs_self M)
  rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals
    (hc_int.mono_set
      (by rw [uIcc_of_le ha.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hb.le))
    (hc_int.mono_set
      (by rw [uIcc_of_le hb.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_left ha.le))]
  have hL : ∫ y in a..h, intervalHatDeriv a b h y ^ 2 = (h - a)⁻¹ := by
    have h1 : ∫ y in a..h, intervalHatDeriv a b h y ^ 2 = ∫ _y in a..h, (h - a)⁻¹ ^ 2 := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le ha.le] at hy
      rw [intervalHatDeriv_of_le hy.2]
    rw [h1, intervalIntegral.integral_const, smul_eq_mul, sq, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr ha.ne'), one_mul]
  have hR : ∫ y in h..b, intervalHatDeriv a b h y ^ 2 = (b - h)⁻¹ := by
    have h1 : ∫ y in h..b, intervalHatDeriv a b h y ^ 2 = ∫ _y in h..b, (b - h)⁻¹ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [uIoc_of_le hb.le] at hy
      rw [intervalHatDeriv_of_gt hy.1, neg_sq]
    rw [h1, intervalIntegral.integral_const, smul_eq_mul, sq, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hb.ne'), one_mul]
  rw [hL, hR]

end IntervalHat

/-! ### 3. Interface Integration-by-Parts and Convective Pairings -/

section Pairings

local instance instIsFiniteMeasureIooPair {a b : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- **Exact weak-derivative interface pairing**: for `a < h < b` and `u ∈ W^{1,2}_0(a, b)`,
`∫ y in a..b, u'(y) * Λ'_{a,b,h}(y) = ũ(h) / (h - a) + ũ(h) / (b - h)`. -/
theorem integral_gradient_mul_gradient_intervalHatW1p0 {a b h : ℝ} (ha : a < h) (hb : h < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ y in a..b, gradient u y * gradient (intervalHatW1p0 ha hb) y =
      intervalRepresentativeL (ha.trans hb) u ⟨h, ⟨ha.le, hb.le⟩⟩ / (h - a) +
        intervalRepresentativeL (ha.trans hb) u ⟨h, ⟨ha.le, hb.le⟩⟩ / (b - h) := by
  have hab : a < b := ha.trans hb
  have hcongr : ∫ y in a..b, gradient u y * gradient (intervalHatW1p0 ha hb) y =
      ∫ y in a..b, gradient u y * intervalHatDeriv a b h y := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [gradient_intervalHatW1p0_ae ha hb] with y hy
    rw [hy]
  have hint_prod : IntervalIntegrable (fun y ↦ gradient u y * intervalHatDeriv a b h y)
      volume a b := by
    have hm : Measurable (intervalHatDeriv a b h) :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    let M : ℝ := max |(h - a)⁻¹| |(b - h)⁻¹|
    have hint_u : IntegrableOn (gradient u) (Ioo a b) volume :=
      (Lp.memLp (gradient u)).integrable (by norm_num)
    have hprod_Ioo : IntegrableOn (fun y ↦ gradient u y * intervalHatDeriv a b h y)
        (Ioo a b) volume := by
      refine (hint_u.norm.const_mul M).mono
        ((Lp.memLp (gradient u)).aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
      filter_upwards with y
      have hbnd : |intervalHatDeriv a b h y| ≤ M := by
        dsimp only [intervalHatDeriv, M]; split_ifs <;> simp
      calc ‖gradient u y * intervalHatDeriv a b h y‖
          = |intervalHatDeriv a b h y| * ‖gradient u y‖ := by
            rw [norm_mul, Real.norm_eq_abs (intervalHatDeriv a b h y), mul_comm]
        _ ≤ M * ‖gradient u y‖ := mul_le_mul_of_nonneg_right hbnd (norm_nonneg _)
        _ = ‖M * ‖gradient u y‖‖ := by
            rw [Real.norm_of_nonneg (mul_nonneg (le_max_of_le_left (abs_nonneg _)) (norm_nonneg _))]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hprod_Ioo
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_prod.mono_set
      (by rw [uIcc_of_le ha.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hb.le))
    (hint_prod.mono_set
      (by rw [uIcc_of_le hb.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_left ha.le))
  have hL : ∫ y in a..h, gradient u y * intervalHatDeriv a b h y =
      intervalRepresentativeL hab u ⟨h, ⟨ha.le, hb.le⟩⟩ / (h - a) := by
    have h1 : ∫ y in a..h, gradient u y * intervalHatDeriv a b h y =
        ∫ y in a..h, gradient u y * (h - a)⁻¹ := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le ha.le] at hy
      rw [intervalHatDeriv_of_le hy.2]
    rw [h1, intervalIntegral.integral_mul_const,
      ← intervalRepresentativeL_eq_intervalIntegral_left hab hu ⟨h, ⟨ha.le, hb.le⟩⟩,
      div_eq_mul_inv]
  have hR : ∫ y in h..b, gradient u y * intervalHatDeriv a b h y =
      intervalRepresentativeL hab u ⟨h, ⟨ha.le, hb.le⟩⟩ / (b - h) := by
    have h1 : ∫ y in h..b, gradient u y * intervalHatDeriv a b h y =
        ∫ y in h..b, gradient u y * (-(b - h)⁻¹) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [uIoc_of_le hb.le] at hy
      rw [intervalHatDeriv_of_gt hy.1]
    rw [h1, intervalIntegral.integral_mul_const,
      show intervalRepresentativeL hab u ⟨h, ⟨ha.le, hb.le⟩⟩ =
        -(∫ s in h..b, gradient u s) from
        intervalRepresentativeL_eq_neg_intervalIntegral_right hab hu ⟨h, ⟨ha.le, hb.le⟩⟩,
      div_eq_mul_inv]
    ring
  rw [hcongr, ← hsplit, hL, hR]

/-- **Convective integration by parts against `intervalHat`**: for `a < h < b` and
`u ∈ W^{1,2}_0(a, b)`,
`-(1/2) * ∫ y in a..b, u(y)^2 * Λ'_{a,b,h}(y) = ∫ y in a..b, u(y) * u'(y) * Λ_{a,b,h}(y)`. -/
theorem integral_value_sq_mul_gradient_intervalHatW1p0 {a b h : ℝ} (ha : a < h) (hb : h < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    -(1 / 2 : ℝ) * ∫ y in a..b, value u y ^ 2 * gradient (intervalHatW1p0 ha hb) y =
      ∫ y in a..b, value u y * gradient u y * intervalHat a b h y := by
  have hab : a < b := ha.trans hb
  let w : ℝ → ℝ := fun y ↦ intervalRepresentativeL hab u (projIcc a b hab.le y)
  let φ : ℝ → ℝ :=
    fun y ↦ intervalRepresentativeL hab (intervalHatW1p0 ha hb) (projIcc a b hab.le y)
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    absolutelyContinuousOnInterval_intervalRepresentativeL hab u
  have hφ_ac : AbsolutelyContinuousOnInterval φ a b :=
    absolutelyContinuousOnInterval_intervalRepresentativeL hab (intervalHatW1p0 ha hb)
  have hw_sq_ac : AbsolutelyContinuousOnInterval (fun y ↦ w y ^ 2) a b := by
    rw [show (fun y ↦ w y ^ 2) = w * w from funext fun y ↦ sq (w y)]
    exact hw_ac.mul hw_ac
  have hw_sq_der : ∀ᵐ y, y ∈ uIoc a b →
      HasDerivAt (fun x ↦ w x ^ 2) (2 * w y * gradient u y) y := by
    filter_upwards [ae_hasDerivAt_intervalRepresentativeL hab u] with y hy hmem
    exact ((hy hmem).pow 2).congr_deriv (by ring)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hw_sq_ac hφ_ac hw_sq_der (ae_hasDerivAt_intervalRepresentativeL hab (intervalHatW1p0 ha hb))
  have hwa : w a = 0 := by
    simpa only [w, projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)] using
      intervalRepresentativeL_eq_zero_left hab hu
  have hwb : w b = 0 := by
    simpa only [w, projIcc_of_mem hab.le (right_mem_Icc.mpr hab.le)] using
      intervalRepresentativeL_eq_zero_right hab hu
  rw [hwa, hwb] at hibp
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_self] at hibp
  have hLHS : ∫ y in a..b, value u y ^ 2 * gradient (intervalHatW1p0 ha hb) y =
      ∫ y in a..b, w y ^ 2 * gradient (intervalHatW1p0 ha hb) y := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_intervalRepresentativeL hab u] with y hy
    rw [hy]
  have hRHS : ∫ y in a..b, value u y * gradient u y * intervalHat a b h y =
      ∫ y in a..b, w y * gradient u y * φ y := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_intervalRepresentativeL hab u,
      ae_restrict_mem measurableSet_Ioo] with y hy hmem
    have hyIcc : y ∈ Icc a b := Ioo_subset_Icc_self hmem
    rw [hy]
    dsimp only [w, φ]
    rw [intervalRepresentativeL_intervalHatW1p0, projIcc_of_mem hab.le hyIcc]
  have h2 : ∫ y in a..b, (2 * w y * gradient u y) * φ y =
      2 * ∫ y in a..b, w y * gradient u y * φ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hLHS, hibp, h2, hRHS]
  ring

end Pairings

/-! ### 4. Positive and Sharpness Witnesses on `(-1, 1)` -/

section Witnesses

local instance instIsFiniteMeasureIooUnit : IsFiniteMeasure (volume.restrict
    ((⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Exact `L²(-1, 1)` squared norm `2 / 3` of the centered interface hat function at `h = 0`. -/
theorem integral_intervalHat_sq_unit :
    ∫ y in (-1 : ℝ)..1, intervalHat (-1) 1 0 y ^ 2 = 2 / 3 := by
  have h := integral_intervalHat_sq (a := (-1 : ℝ)) (b := 1) (h := 0) (by norm_num) (by norm_num)
  linarith

/-- Non-vacuity witness: the smooth quadratic profile `y ↦ 1 - y^2` belongs to `W^{1,2}_0(-1, 1)`
and pairs against the centered hat function `intervalHatW1p0` at `h = 0` with exact value `2`. -/
theorem exists_w1p0_quadratic_pairing_unit :
    ∃ u : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2,
      u ∈ w1p0Submodule volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 ∧
      intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) u ⟨0, by norm_num⟩ = 1 ∧
      ∫ y in (-1 : ℝ)..1,
        gradient u y * gradient (intervalHatW1p0 (a := (-1 : ℝ)) (b := 1) (h := 0)
          (by norm_num) (by norm_num)) y = 2 := by
  let f : ℝ → ℝ := fun y ↦ 1 - y ^ 2
  have hf_cd : ContDiff ℝ 1 f := contDiff_const.sub (contDiff_id.pow 2)
  have hf_der : ∀ y, deriv f y = -2 * y := fun y ↦ by
    have hd : HasDerivAt f (-2 * y) y :=
      (((hasDerivAt_id' y).pow 2).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact hd.deriv
  have hdf_mem : MemLp (deriv f) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have hc : ContinuousOn (fun y : ℝ ↦ -2 * y) (Icc (-1 : ℝ) 1) :=
      (continuous_const.mul continuous_id).continuousOn
    exact (hc.congr fun y _ ↦ hf_der y).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨u, hu_val, _⟩ :=
    hf_cd.contDiffOn.absolutelyContinuousOnInterval.exists_w1p_value_gradient_ae_eq hdf_mem
  have hab : (-1 : ℝ) < 1 := by norm_num
  let fMap : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun y : Icc (-1 : ℝ) 1 ↦ f y.val,
    hf_cd.continuous.continuousOn.domRestrict⟩
  have hrep : intervalRepresentativeL hab u = fMap := by
    refine (intervalRepresentativeL_eq_iff hab u fMap).mpr ?_
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with y hy hmem
    dsimp only [fMap, ContinuousMap.coe_mk]
    rwa [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
  have hu0 : u ∈ w1p0Submodule volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    rw [mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp) hab, intervalTraceL_apply, hrep]
    exact Prod.ext (by change f (-1) = 0; norm_num [f]) (by change f 1 = 0; norm_num [f])
  have hval0 : intervalRepresentativeL hab u ⟨0, by norm_num⟩ = 1 := by
    rw [hrep]
    change f 0 = 1
    norm_num [f]
  have hpair := integral_gradient_mul_gradient_intervalHatW1p0
    (a := (-1 : ℝ)) (b := 1) (h := 0) (by norm_num) (by norm_num) hu0
  rw [hval0] at hpair
  refine ⟨u, hu0, hval0, ?_⟩
  linarith

end Witnesses

end TauCeti.W1p
