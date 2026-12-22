/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Midpoint.Continuity

/-!
# Integral and Functional Convexity Inequalities

This module formalizes classical integral and discrete functional inequalities for real-valued
convex functions on intervals, cones, and Euclidean spaces:

1. **Hermite–Hadamard defect functionals and double inequality**: lower midpoint defect
   `TauCeti.hermiteHadamardLowerDefect` and upper trapezoid defect
   `TauCeti.hermiteHadamardUpperDefect`, their linearity and affine invariance, and the scaled,
   normalized, and strict Hermite–Hadamard inequalities on `[a, b]`.
2. **Bullen's midpoint–trapezoid refinement**: `hermiteHadamardLowerDefect f a b ≤
   hermiteHadamardUpperDefect f a b` and Bullen's scaled and normalized bounds.
3. **Popoviciu's three-point inequality and continuous converse**: `TauCeti.popoviciuDefect`,
   its nonnegativity for convex functions, and exact equivalence with convexity for continuous
   functions on convex `I ⊆ ℝ` via `TauCeti.convexOn_of_midpoint`.
4. **Petrović's inequality on `[0, +∞)` and pointed cones**: finite-sum zero-anchored bounds,
   superadditivity when `f 0 ≤ 0`, and ray extensions on `PointedCone ℝ E` and cone-closed sets.
5. **Higher-dimensional counterexample and witnesses**: `g(x₁, x₂) = (x₁ - x₂)²` on
   `EuclideanSpace ℝ (Fin 2)` (and `ℝ × ℝ`) failing Petrović superadditivity off a single ray in
   the nonnegative quadrant, plus positive and negative defect witnesses.

## Main declarations

* `TauCeti.hermiteHadamardLowerDefect`, `TauCeti.hermiteHadamardUpperDefect`
* `TauCeti.hermiteHadamardLowerDefect_nonneg`, `TauCeti.hermiteHadamardUpperDefect_nonneg`,
  `TauCeti.hermiteHadamard_scaled_bounds`, `TauCeti.hermiteHadamard_bounds`
* `TauCeti.hermiteHadamardLowerDefect_pos`, `TauCeti.hermiteHadamardUpperDefect_pos`,
  `TauCeti.hermiteHadamard_strict_bounds`
* `TauCeti.hermiteHadamardLowerDefect_le_upperDefect`, `TauCeti.bullen_scaled_le`,
  `TauCeti.bullen_le`, `TauCeti.bullen_defect_bounds`
* `TauCeti.popoviciuDefect`, `TauCeti.popoviciuDefect_nonneg`, `TauCeti.popoviciu_le`,
  `TauCeti.convexOn_of_popoviciuDefect_nonneg`, `TauCeti.convexOn_iff_popoviciuDefect_nonneg`
* `TauCeti.petrovic_sum_le`, `TauCeti.petrovic_superadditive`, `TauCeti.petrovic_add_le`,
  `TauCeti.petrovic_ray_sum_le`, `TauCeti.petrovic_pointedCone_ray_sum_le`
* `TauCeti.euclideanCoordDiffSq`, `TauCeti.convexOn_univ_euclideanCoordDiffSq`,
  `TauCeti.euclideanCoordDiffSq_petrovic_counterexample`,
  `TauCeti.exists_petrovic_quadrant_counterexample`
-/

public section

open MeasureTheory Set

namespace TauCeti

section PrivateHelpers

private lemma integral_affine_eq_midpoint (c d a b : ℝ) :
    ∫ x in a..b, (c * x + d) = (b - a) * (c * ((a + b) / 2) + d) := by
  have hcx : IntervalIntegrable (fun x : ℝ ↦ c * x) volume a b :=
    (continuous_const.mul continuous_id').intervalIntegrable a b
  rw [intervalIntegral.integral_add hcx intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma mapsTo_affine_unit_left {a b : ℝ} (hab : a ≤ b) :
    MapsTo (fun t : ℝ ↦ (1 - t) * a + t * b) (Icc 0 1) (Icc a b) := fun _ ht ↦
  ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma mapsTo_affine_unit_right {a b : ℝ} (hab : a ≤ b) :
    MapsTo (fun t : ℝ ↦ t * a + (1 - t) * b) (Icc 0 1) (Icc a b) := fun _ ht ↦
  ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma intervalIntegrable_affine_unit {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfi : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ f ((1 - t) * a + t * b)) volume 0 1 ∧
      IntervalIntegrable (fun t : ℝ ↦ f (t * a + (1 - t) * b)) volume 0 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlin (t : ℝ) : (1 - t) * a + t * b = (b - a) * t + a := by ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ f ((1 - t) * a + t * b)) volume 0 1 := by
    simp_rw [hlin]
    simpa [hne] using (hfi.comp_add_right a).comp_mul_left (c := b - a)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ f (t * a + (1 - t) * b)) volume 0 1 := by
    have hswap : (fun t : ℝ ↦ f (t * a + (1 - t) * b)) =
        fun t ↦ f ((1 - (1 - t)) * a + (1 - t) * b) := by ext t; ring_nf
    rw [hswap]; simpa using (hint1.comp_sub_left 1).symm
  exact ⟨hint1, hint2⟩

private lemma inv_sub_mul_integral_eq_symm_unit {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfi : IntervalIntegrable f volume a b) :
    (b - a)⁻¹ * ∫ x in a..b, f x =
      ∫ t in (0 : ℝ)..1, (f ((1 - t) * a + t * b) + f (t * a + (1 - t) * b)) / 2 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlin (t : ℝ) : (1 - t) * a + t * b = (b - a) * t + a := by ring
  obtain ⟨hint1, hint2⟩ := intervalIntegrable_affine_unit hab hfi
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hint1 hint2]
  have hi1 : ∫ t in (0 : ℝ)..1, f ((1 - t) * a + t * b) = (b - a)⁻¹ * ∫ x in a..b, f x := by
    simp_rw [hlin]; rw [intervalIntegral.integral_comp_mul_add f hne a]; simp [smul_eq_mul]
  have hi2 : ∫ t in (0 : ℝ)..1, f (t * a + (1 - t) * b) = (b - a)⁻¹ * ∫ x in a..b, f x := by
    have hswap : (fun t : ℝ ↦ f (t * a + (1 - t) * b)) =
        fun t ↦ f ((1 - (1 - t)) * a + (1 - t) * b) := by ext t; ring_nf
    rw [hswap, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ f ((1 - u) * a + u * b)) 1]
    simpa using hi1
  rw [hi1, hi2]; ring

private lemma convex_symm_pointwise_bounds {f : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((a + b) / 2) ≤ (f ((1 - t) * a + t * b) + f (t * a + (1 - t) * b)) / 2 ∧
      (f ((1 - t) * a + t * b) + f (t * a + (1 - t) * b)) / 2 ≤ (f a + f b) / 2 := by
  have hp1 := mapsTo_affine_unit_left hab ht; have hp2 := mapsTo_affine_unit_right hab ht
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩; have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hmid_eq : (2⁻¹ : ℝ) • ((1 - t) * a + t * b) + (2⁻¹ : ℝ) • (t * a + (1 - t) * b) =
      (a + b) / 2 := by simp only [smul_eq_mul]; ring
  have hlow := @hf.2 _ hp1 _ hp2 2⁻¹ 2⁻¹ (by positivity) (by positivity) (by ring)
  rw [hmid_eq, smul_eq_mul, smul_eq_mul] at hlow
  have hup1 := @hf.2 _ ha_mem _ hb_mem (1 - t) t (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hup2 := @hf.2 _ ha_mem _ hb_mem t (1 - t) ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul] at hup1 hup2
  exact ⟨by linarith, by linarith⟩

end PrivateHelpers

section HermiteHadamardDefects

/-- The scaled lower Hermite–Hadamard (midpoint quadrature) defect of `f` on `[a, b]`,
`(∫ x in a..b, f x) - (b - a) * f ((a + b) / 2)`. -/
noncomputable def hermiteHadamardLowerDefect (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ x in a..b, f x) - (b - a) * f ((a + b) / 2)

/-- Defining formula for `hermiteHadamardLowerDefect`. -/
theorem hermiteHadamardLowerDefect_def (f : ℝ → ℝ) (a b : ℝ) :
    hermiteHadamardLowerDefect f a b = (∫ x in a..b, f x) - (b - a) * f ((a + b) / 2) := by rfl

/-- The scaled upper Hermite–Hadamard (trapezoidal quadrature) defect of `f` on `[a, b]`,
`(b - a) * ((f a + f b) / 2) - ∫ x in a..b, f x`. -/
noncomputable def hermiteHadamardUpperDefect (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a) * ((f a + f b) / 2) - ∫ x in a..b, f x

/-- Defining formula for `hermiteHadamardUpperDefect`. -/
theorem hermiteHadamardUpperDefect_def (f : ℝ → ℝ) (a b : ℝ) :
    hermiteHadamardUpperDefect f a b = (b - a) * ((f a + f b) / 2) - ∫ x in a..b, f x := by rfl

/-- The lower Hermite–Hadamard defect vanishes on a degenerate interval `[a, a]`. -/
@[simp, grind =] theorem hermiteHadamardLowerDefect_self (f : ℝ → ℝ) (a : ℝ) :
    hermiteHadamardLowerDefect f a a = 0 := by simp [hermiteHadamardLowerDefect]

/-- The upper Hermite–Hadamard defect vanishes on a degenerate interval `[a, a]`. -/
@[simp, grind =] theorem hermiteHadamardUpperDefect_self (f : ℝ → ℝ) (a : ℝ) :
    hermiteHadamardUpperDefect f a a = 0 := by simp [hermiteHadamardUpperDefect]

/-- The lower Hermite–Hadamard defect of a constant function vanishes. -/
@[simp] theorem hermiteHadamardLowerDefect_const (c a b : ℝ) :
    hermiteHadamardLowerDefect (fun _ ↦ c) a b = 0 := by
  simp [hermiteHadamardLowerDefect, smul_eq_mul]

/-- The upper Hermite–Hadamard defect of a constant function vanishes. -/
@[simp] theorem hermiteHadamardUpperDefect_const (c a b : ℝ) :
    hermiteHadamardUpperDefect (fun _ ↦ c) a b = 0 := by
  simp only [hermiteHadamardUpperDefect, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- The lower Hermite–Hadamard defect of an affine function `x ↦ c * x + d` vanishes. -/
@[simp] theorem hermiteHadamardLowerDefect_affine (c d a b : ℝ) :
    hermiteHadamardLowerDefect (fun x ↦ c * x + d) a b = 0 := by
  rw [hermiteHadamardLowerDefect_def, integral_affine_eq_midpoint]; ring

/-- The upper Hermite–Hadamard defect of an affine function `x ↦ c * x + d` vanishes. -/
@[simp] theorem hermiteHadamardUpperDefect_affine (c d a b : ℝ) :
    hermiteHadamardUpperDefect (fun x ↦ c * x + d) a b = 0 := by
  rw [hermiteHadamardUpperDefect_def, integral_affine_eq_midpoint]; ring

/-- Swapping the endpoints `a` and `b` negates `hermiteHadamardLowerDefect`. -/
theorem hermiteHadamardLowerDefect_symm (f : ℝ → ℝ) (a b : ℝ) :
    hermiteHadamardLowerDefect f b a = -hermiteHadamardLowerDefect f a b := by
  rw [hermiteHadamardLowerDefect_def, hermiteHadamardLowerDefect_def,
    intervalIntegral.integral_symm, add_comm b a]; ring

/-- Swapping the endpoints `a` and `b` negates `hermiteHadamardUpperDefect`. -/
theorem hermiteHadamardUpperDefect_symm (f : ℝ → ℝ) (a b : ℝ) :
    hermiteHadamardUpperDefect f b a = -hermiteHadamardUpperDefect f a b := by
  rw [hermiteHadamardUpperDefect_def, hermiteHadamardUpperDefect_def,
    intervalIntegral.integral_symm, add_comm (f b) (f a)]; ring

/-- Negating `f` negates `hermiteHadamardLowerDefect`. -/
@[simp] theorem hermiteHadamardLowerDefect_neg (f : ℝ → ℝ) (a b : ℝ) :
    hermiteHadamardLowerDefect (fun x ↦ -f x) a b = -hermiteHadamardLowerDefect f a b := by
  rw [hermiteHadamardLowerDefect_def, hermiteHadamardLowerDefect_def,
    intervalIntegral.integral_neg]; ring

/-- Negating `f` negates `hermiteHadamardUpperDefect`. -/
@[simp] theorem hermiteHadamardUpperDefect_neg (f : ℝ → ℝ) (a b : ℝ) :
    hermiteHadamardUpperDefect (fun x ↦ -f x) a b = -hermiteHadamardUpperDefect f a b := by
  rw [hermiteHadamardUpperDefect_def, hermiteHadamardUpperDefect_def,
    intervalIntegral.integral_neg]; ring

/-- Scaling `f` by a constant `r : ℝ` scales `hermiteHadamardLowerDefect` by `r`. -/
@[simp] theorem hermiteHadamardLowerDefect_const_mul (r : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    hermiteHadamardLowerDefect (fun x ↦ r * f x) a b =
      r * hermiteHadamardLowerDefect f a b := by
  rw [hermiteHadamardLowerDefect_def, hermiteHadamardLowerDefect_def,
    intervalIntegral.integral_const_mul]; ring

/-- Scaling `f` by a constant `r : ℝ` scales `hermiteHadamardUpperDefect` by `r`. -/
@[simp] theorem hermiteHadamardUpperDefect_const_mul (r : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    hermiteHadamardUpperDefect (fun x ↦ r * f x) a b =
      r * hermiteHadamardUpperDefect f a b := by
  rw [hermiteHadamardUpperDefect_def, hermiteHadamardUpperDefect_def,
    intervalIntegral.integral_const_mul]; ring

/-- Additivity of `hermiteHadamardLowerDefect` for interval-integrable functions on `a..b`. -/
theorem hermiteHadamardLowerDefect_add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    hermiteHadamardLowerDefect (fun x ↦ f x + g x) a b =
      hermiteHadamardLowerDefect f a b + hermiteHadamardLowerDefect g a b := by
  rw [hermiteHadamardLowerDefect_def, hermiteHadamardLowerDefect_def,
    hermiteHadamardLowerDefect_def, intervalIntegral.integral_add hf hg]; ring

/-- Additivity of `hermiteHadamardUpperDefect` for interval-integrable functions on `a..b`. -/
theorem hermiteHadamardUpperDefect_add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    hermiteHadamardUpperDefect (fun x ↦ f x + g x) a b =
      hermiteHadamardUpperDefect f a b + hermiteHadamardUpperDefect g a b := by
  rw [hermiteHadamardUpperDefect_def, hermiteHadamardUpperDefect_def,
    hermiteHadamardUpperDefect_def, intervalIntegral.integral_add hf hg]; ring

/-- Adding an affine function `x ↦ c * x + d` preserves `hermiteHadamardLowerDefect` for
interval-integrable `f`. -/
theorem hermiteHadamardLowerDefect_add_affine {f : ℝ → ℝ} {a b : ℝ} (c d : ℝ)
    (hf : IntervalIntegrable f volume a b) :
    hermiteHadamardLowerDefect (fun x ↦ f x + (c * x + d)) a b =
      hermiteHadamardLowerDefect f a b := by
  have haff : IntervalIntegrable (fun x : ℝ ↦ c * x + d) volume a b :=
    ((continuous_const.mul continuous_id').add continuous_const).intervalIntegrable a b
  rw [hermiteHadamardLowerDefect_add hf haff, hermiteHadamardLowerDefect_affine, add_zero]

/-- Adding an affine function `x ↦ c * x + d` preserves `hermiteHadamardUpperDefect` for
interval-integrable `f`. -/
theorem hermiteHadamardUpperDefect_add_affine {f : ℝ → ℝ} {a b : ℝ} (c d : ℝ)
    (hf : IntervalIntegrable f volume a b) :
    hermiteHadamardUpperDefect (fun x ↦ f x + (c * x + d)) a b =
      hermiteHadamardUpperDefect f a b := by
  have haff : IntervalIntegrable (fun x : ℝ ↦ c * x + d) volume a b :=
    ((continuous_const.mul continuous_id').add continuous_const).intervalIntegrable a b
  rw [hermiteHadamardUpperDefect_add hf haff, hermiteHadamardUpperDefect_affine, add_zero]

/-- Sum identity for the lower and upper Hermite–Hadamard defects on `[a, b]`. -/
theorem hermiteHadamardLowerDefect_add_upperDefect (f : ℝ → ℝ) (a b : ℝ) :
    hermiteHadamardLowerDefect f a b + hermiteHadamardUpperDefect f a b =
      (b - a) * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  rw [hermiteHadamardLowerDefect_def, hermiteHadamardUpperDefect_def]; ring

end HermiteHadamardDefects

section HermiteHadamardInequalities

/-- Normalized Hermite–Hadamard double inequality under `IntervalIntegrable`: for `a < b` and `f`
convex on `[a, b]` and interval integrable on `a..b`, the integral mean over `[a, b]` lies between
`f ((a + b) / 2)` and `(f a + f b) / 2`. -/
theorem hermiteHadamard_bounds_of_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    f ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) / 2 := by
  obtain ⟨hint1, hint2⟩ := intervalIntegrable_affine_unit hab hfi
  have hsymm_int : IntervalIntegrable
      (fun t : ℝ ↦ (f ((1 - t) * a + t * b) + f (t * a + (1 - t) * b)) / 2) volume 0 1 := by
    simpa only [div_eq_mul_inv] using (hint1.add hint2).mul_const (2⁻¹ : ℝ)
  rw [inv_sub_mul_integral_eq_symm_unit hab hfi]
  refine ⟨?_, ?_⟩
  · simpa using intervalIntegral.integral_mono_on zero_le_one
      intervalIntegrable_const hsymm_int fun t ht ↦
        (convex_symm_pointwise_bounds hab.le hf ht).1
  · simpa using intervalIntegral.integral_mono_on zero_le_one
      hsymm_int intervalIntegrable_const fun t ht ↦
        (convex_symm_pointwise_bounds hab.le hf ht).2

/-- Normalized Hermite–Hadamard double inequality on `[a, b]` (`a < b`) for convex `f`. -/
theorem hermiteHadamard_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntegrableOn f (Icc a b) volume) :
    f ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) / 2 :=
  hermiteHadamard_bounds_of_intervalIntegrable hab hf
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hfi)

/-- Normalized Hermite–Hadamard double inequality on `[a, b]` (`a < b`) for continuous `f`. -/
theorem hermiteHadamard_bounds_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfc : ContinuousOn f (Icc a b)) :
    f ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) / 2 :=
  hermiteHadamard_bounds_of_intervalIntegrable hab hf (hfc.intervalIntegrable_of_Icc hab.le)

/-- Nonnegativity of the lower Hermite–Hadamard defect under `IntervalIntegrable`. -/
theorem hermiteHadamardLowerDefect_nonneg_of_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    0 ≤ hermiteHadamardLowerDefect f a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    have hmul := mul_le_mul_of_nonneg_left
      (hermiteHadamard_bounds_of_intervalIntegrable hlt hf hfi).1 hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    rw [hermiteHadamardLowerDefect_def]; linarith

/-- Nonnegativity of the upper Hermite–Hadamard defect under `IntervalIntegrable`. -/
theorem hermiteHadamardUpperDefect_nonneg_of_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    0 ≤ hermiteHadamardUpperDefect f a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    have hmul := mul_le_mul_of_nonneg_left
      (hermiteHadamard_bounds_of_intervalIntegrable hlt hf hfi).2 hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    rw [hermiteHadamardUpperDefect_def]; linarith

/-- Nonnegativity of `hermiteHadamardLowerDefect` for convex integrable `f` on `[a, b]`. -/
theorem hermiteHadamardLowerDefect_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntegrableOn f (Icc a b) volume) :
    0 ≤ hermiteHadamardLowerDefect f a b :=
  hermiteHadamardLowerDefect_nonneg_of_intervalIntegrable hab hf
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi)

/-- Nonnegativity of `hermiteHadamardUpperDefect` for convex integrable `f` on `[a, b]`. -/
theorem hermiteHadamardUpperDefect_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntegrableOn f (Icc a b) volume) :
    0 ≤ hermiteHadamardUpperDefect f a b :=
  hermiteHadamardUpperDefect_nonneg_of_intervalIntegrable hab hf
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi)

/-- Scaled Hermite–Hadamard double inequality on `[a, b]` (`a ≤ b`) for convex Lebesgue-integrable
functions: `(b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x ≤ (b - a) * ((f a + f b) / 2)`. -/
theorem hermiteHadamard_scaled_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntegrableOn f (Icc a b) volume) :
    (b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x ∧
      ∫ x in a..b, f x ≤ (b - a) * ((f a + f b) / 2) := by
  have hlow := hermiteHadamardLowerDefect_nonneg hab hf hfi
  have hupp := hermiteHadamardUpperDefect_nonneg hab hf hfi
  rw [hermiteHadamardLowerDefect_def] at hlow; rw [hermiteHadamardUpperDefect_def] at hupp
  exact ⟨by linarith, by linarith⟩

/-- Scaled Hermite–Hadamard double inequality on `[a, b]` (`a ≤ b`) under `IntervalIntegrable`. -/
theorem hermiteHadamard_scaled_bounds_of_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    (b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x ∧
      ∫ x in a..b, f x ≤ (b - a) * ((f a + f b) / 2) :=
  hermiteHadamard_scaled_bounds hab hf
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hfi)

/-- Scaled Hermite–Hadamard double inequality on `[a, b]` (`a ≤ b`) for continuous `f`. -/
theorem hermiteHadamard_scaled_bounds_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfc : ContinuousOn f (Icc a b)) :
    (b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x ∧
      ∫ x in a..b, f x ≤ (b - a) * ((f a + f b) / 2) :=
  hermiteHadamard_scaled_bounds_of_intervalIntegrable hab hf (hfc.intervalIntegrable_of_Icc hab)

/-- Strict normalized Hermite–Hadamard double inequality: if `a < b` and `f` is continuous and
strictly convex on `[a, b]`, then both Hermite–Hadamard bounds hold strictly. -/
theorem hermiteHadamard_strict_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfs : StrictConvexOn ℝ (Icc a b) f) :
    f ((a + b) / 2) < (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x < (f a + f b) / 2 := by
  have hmaps1 := mapsTo_affine_unit_left hab.le; have hmaps2 := mapsTo_affine_unit_right hab.le
  set g : ℝ → ℝ := fun t ↦ (f ((1 - t) * a + t * b) + f (t * a + (1 - t) * b)) / 2 with hg_def
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((hfc.comp (Continuous.continuousOn (by fun_prop)) hmaps1).add
      (hfc.comp (Continuous.continuousOn (by fun_prop)) hmaps2)).div_const 2
  have hquarter : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlow_le : ∀ t ∈ Ioc (0 : ℝ) 1, f ((a + b) / 2) ≤ g t := fun t ht ↦
    (convex_symm_pointwise_bounds hab.le hfs.convexOn (Ioc_subset_Icc_self ht)).1
  have hupp_le : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≤ (f a + f b) / 2 := fun t ht ↦
    (convex_symm_pointwise_bounds hab.le hfs.convexOn (Ioc_subset_Icc_self ht)).2
  have hlow_lt : f ((a + b) / 2) < g (1 / 4) := by
    have hp1 := hmaps1 hquarter; have hp2 := hmaps2 hquarter
    have hp_ne : (1 - (1 / 4 : ℝ)) * a + (1 / 4 : ℝ) * b ≠
        (1 / 4 : ℝ) * a + (1 - (1 / 4 : ℝ)) * b := fun heq ↦ by linarith
    have hmid_eq : (2⁻¹ : ℝ) • ((1 - (1 / 4 : ℝ)) * a + (1 / 4 : ℝ) * b) +
        (2⁻¹ : ℝ) • ((1 / 4 : ℝ) * a + (1 - (1 / 4 : ℝ)) * b) = (a + b) / 2 := by
      simp only [smul_eq_mul]; ring
    have h := @hfs.2 _ hp1 _ hp2 hp_ne 2⁻¹ 2⁻¹ (by positivity) (by positivity) (by ring)
    rw [hmid_eq, smul_eq_mul, smul_eq_mul] at h
    simp only [hg_def]; linarith
  have hupp_lt : g (1 / 4) < (f a + f b) / 2 := by
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩; have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have h1 := @hfs.2 _ ha_mem _ hb_mem hab.ne (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ)
      (by norm_num) (by norm_num) (by ring)
    have h2 := @hfs.2 _ ha_mem _ hb_mem hab.ne (1 / 4 : ℝ) (1 - (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by ring)
    simp only [smul_eq_mul, hg_def] at h1 h2 ⊢; linarith
  have hmean : (b - a)⁻¹ * ∫ x in a..b, f x = ∫ t in (0 : ℝ)..1, g t :=
    inv_sub_mul_integral_eq_symm_unit hab (hfc.intervalIntegrable_of_Icc hab.le)
  rw [hmean]
  refine ⟨?_, ?_⟩
  · simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const hg_cont hlow_le ⟨1 / 4, hquarter, hlow_lt⟩
  · simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hg_cont continuousOn_const hupp_le ⟨1 / 4, hquarter, hupp_lt⟩

/-- Strict positivity of `hermiteHadamardLowerDefect` for continuous strictly convex `f`. -/
theorem hermiteHadamardLowerDefect_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfs : StrictConvexOn ℝ (Icc a b) f) :
    0 < hermiteHadamardLowerDefect f a b := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hmul := mul_lt_mul_of_pos_left (hermiteHadamard_strict_bounds hab hfc hfs).1 hpos
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  rw [hermiteHadamardLowerDefect_def]; linarith

/-- Strict positivity of `hermiteHadamardUpperDefect` for continuous strictly convex `f`. -/
theorem hermiteHadamardUpperDefect_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfs : StrictConvexOn ℝ (Icc a b) f) :
    0 < hermiteHadamardUpperDefect f a b := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hmul := mul_lt_mul_of_pos_left (hermiteHadamard_strict_bounds hab hfc hfs).2 hpos
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  rw [hermiteHadamardUpperDefect_def]; linarith

/-- **Bullen's scaled inequality** (`IntervalIntegrable` form): for `a ≤ b` and `f` convex on
`[a, b]`, `∫ x in a..b, f x ≤ ((b - a) / 2) * (f ((a + b) / 2) + (f a + f b) / 2)`. -/
theorem bullen_scaled_le_of_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x ≤ ((b - a) / 2) * (f ((a + b) / 2) + (f a + f b) / 2) := by
  set m := (a + b) / 2 with hm_def
  have ham : a ≤ m := by linarith
  have hmb : m ≤ b := by linarith
  have hf_int_Icc : IntegrableOn f (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hfi
  have hfi_am : IntegrableOn f (Icc a m) volume := hf_int_Icc.mono_set (Icc_subset_Icc_right hmb)
  have hfi_mb : IntegrableOn f (Icc m b) volume := hf_int_Icc.mono_set (Icc_subset_Icc_left ham)
  have hint_am : IntervalIntegrable f volume a m :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ham).mpr hfi_am
  have hint_mb : IntervalIntegrable f volume m b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hmb).mpr hfi_mb
  have h1 := (hermiteHadamard_scaled_bounds ham
    (hf.subset (Icc_subset_Icc_right hmb) (convex_Icc a m)) hfi_am).2
  have h2 := (hermiteHadamard_scaled_bounds hmb
    (hf.subset (Icc_subset_Icc_left ham) (convex_Icc m b)) hfi_mb).2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_am hint_mb]
  rw [show m - a = (b - a) / 2 by rw [hm_def]; ring] at h1
  rw [show b - m = (b - a) / 2 by rw [hm_def]; ring] at h2
  linarith

/-- **Bullen's scaled inequality** for convex integrable functions on `[a, b]` (`a ≤ b`). -/
theorem bullen_scaled_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntegrableOn f (Icc a b) volume) :
    ∫ x in a..b, f x ≤ ((b - a) / 2) * (f ((a + b) / 2) + (f a + f b) / 2) :=
  bullen_scaled_le_of_intervalIntegrable hab hf
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi)

/-- **Bullen's defect comparison**: for `a ≤ b` and convex Lebesgue-integrable `f` on `[a, b]`,
`hermiteHadamardLowerDefect f a b ≤ hermiteHadamardUpperDefect f a b`. -/
theorem hermiteHadamardLowerDefect_le_upperDefect {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntegrableOn f (Icc a b) volume) :
    hermiteHadamardLowerDefect f a b ≤ hermiteHadamardUpperDefect f a b := by
  have hbullen := bullen_scaled_le hab hf hfi
  rw [hermiteHadamardLowerDefect_def, hermiteHadamardUpperDefect_def]; linarith

/-- **Bullen's defect comparison** under `IntervalIntegrable`. -/
theorem hermiteHadamardLowerDefect_le_upperDefect_of_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntervalIntegrable f volume a b) :
    hermiteHadamardLowerDefect f a b ≤ hermiteHadamardUpperDefect f a b :=
  hermiteHadamardLowerDefect_le_upperDefect hab hf
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hfi)

/-- **Bullen's normalized midpoint–trapezoid inequality**: when `a < b`, the integral mean of a
convex integrable function on `[a, b]` is at most the average of its midpoint value and endpoint
average. -/
theorem bullen_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntegrableOn f (Icc a b) volume) :
    (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f ((a + b) / 2) + (f a + f b) / 2) / 2 := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hmul := mul_le_mul_of_nonneg_left (bullen_scaled_le hab.le hf hfi) (inv_nonneg.mpr hpos.le)
  have hrhs : (b - a)⁻¹ * (((b - a) / 2) * (f ((a + b) / 2) + (f a + f b) / 2)) =
      (f ((a + b) / 2) + (f a + f b) / 2) / 2 := by field_simp [hpos.ne']
  rwa [hrhs] at hmul

/-- **Bullen's normalized defect chain**: when `a < b`, the normalized midpoint error is
nonnegative and bounded above by the normalized trapezoidal error. -/
theorem bullen_defect_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfi : IntegrableOn f (Icc a b) volume) :
    0 ≤ (b - a)⁻¹ * (∫ x in a..b, f x) - f ((a + b) / 2) ∧
      (b - a)⁻¹ * (∫ x in a..b, f x) - f ((a + b) / 2) ≤
        (f a + f b) / 2 - (b - a)⁻¹ * ∫ x in a..b, f x := by
  exact ⟨by linarith [(hermiteHadamard_bounds hab hf hfi).1], by linarith [bullen_le hab hf hfi]⟩

/-- **Bullen's normalized inequality** for continuous convex functions on `[a, b]` (`a < b`). -/
theorem bullen_le_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (hfc : ContinuousOn f (Icc a b)) :
    (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f ((a + b) / 2) + (f a + f b) / 2) / 2 :=
  bullen_le hab hf hfc.integrableOn_Icc

end HermiteHadamardInequalities

section Popoviciu

/-- Popoviciu's symmetric three-point convexity defect of `f : ℝ → ℝ` at `x, y, z : ℝ`, equal to
`f x + f y + f z + 3 * f ((x + y + z) / 3)` minus
`2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2))`. -/
noncomputable def popoviciuDefect (f : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  f x + f y + f z + 3 * f ((x + y + z) / 3) -
    2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2))

/-- Defining formula for `popoviciuDefect`. -/
theorem popoviciuDefect_def (f : ℝ → ℝ) (x y z : ℝ) :
    popoviciuDefect f x y z =
      f x + f y + f z + 3 * f ((x + y + z) / 3) -
        2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) := by rfl

/-- The Popoviciu defect vanishes when all three arguments coincide. -/
@[simp, grind =] theorem popoviciuDefect_self (f : ℝ → ℝ) (x : ℝ) :
    popoviciuDefect f x x x = 0 := by
  simp only [popoviciuDefect]
  rw [show (x + x + x) / 3 = x by ring, show (x + x) / 2 = x by ring]; ring

/-- The Popoviciu defect of a constant function vanishes. -/
@[simp] theorem popoviciuDefect_const (c x y z : ℝ) :
    popoviciuDefect (fun _ ↦ c) x y z = 0 := by simp only [popoviciuDefect]; ring

/-- The Popoviciu defect of an affine function `t ↦ c * t + d` vanishes. -/
@[simp] theorem popoviciuDefect_affine (c d x y z : ℝ) :
    popoviciuDefect (fun t ↦ c * t + d) x y z = 0 := by simp only [popoviciuDefect]; ring

/-- Negating `f` negates `popoviciuDefect`. -/
@[simp] theorem popoviciuDefect_neg (f : ℝ → ℝ) (x y z : ℝ) :
    popoviciuDefect (fun t ↦ -f t) x y z = -popoviciuDefect f x y z := by
  simp only [popoviciuDefect]; ring

/-- Scaling `f` by a constant `r : ℝ` scales `popoviciuDefect` by `r`. -/
@[simp] theorem popoviciuDefect_const_mul (r : ℝ) (f : ℝ → ℝ) (x y z : ℝ) :
    popoviciuDefect (fun t ↦ r * f t) x y z = r * popoviciuDefect f x y z := by
  simp only [popoviciuDefect]; ring

/-- Additivity of `popoviciuDefect` in the function argument. -/
theorem popoviciuDefect_add (f g : ℝ → ℝ) (x y z : ℝ) :
    popoviciuDefect (fun t ↦ f t + g t) x y z =
      popoviciuDefect f x y z + popoviciuDefect g x y z := by simp only [popoviciuDefect]; ring

/-- Adding an affine function `t ↦ c * t + d` preserves `popoviciuDefect`. -/
theorem popoviciuDefect_add_affine (f : ℝ → ℝ) (c d x y z : ℝ) :
    popoviciuDefect (fun t ↦ f t + (c * t + d)) x y z = popoviciuDefect f x y z := by
  rw [popoviciuDefect_add, popoviciuDefect_affine, add_zero]

/-- Symmetry of `popoviciuDefect` under swapping the first two points `x` and `y`. -/
theorem popoviciuDefect_swap_xy (f : ℝ → ℝ) (x y z : ℝ) :
    popoviciuDefect f y x z = popoviciuDefect f x y z := by
  simp only [popoviciuDefect]
  rw [show (y + x + z) / 3 = (x + y + z) / 3 by ring,
    add_comm y x, add_comm z x, add_comm y z]; ring

/-- Symmetry of `popoviciuDefect` under swapping the last two points `y` and `z`. -/
theorem popoviciuDefect_swap_yz (f : ℝ → ℝ) (x y z : ℝ) :
    popoviciuDefect f x z y = popoviciuDefect f x y z := by
  simp only [popoviciuDefect]
  rw [show (x + z + y) / 3 = (x + y + z) / 3 by ring,
    add_comm z y, add_comm x z, add_comm y x]; ring

/-- Symmetry of `popoviciuDefect` under swapping the first and third points `x` and `z`. -/
theorem popoviciuDefect_swap_xz (f : ℝ → ℝ) (x y z : ℝ) :
    popoviciuDefect f z y x = popoviciuDefect f x y z := by
  rw [popoviciuDefect_swap_xy, popoviciuDefect_swap_yz, popoviciuDefect_swap_xy]

/-- Cyclic symmetry `popoviciuDefect f y z x = popoviciuDefect f x y z`. -/
theorem popoviciuDefect_cycle (f : ℝ → ℝ) (x y z : ℝ) :
    popoviciuDefect f y z x = popoviciuDefect f x y z := by
  rw [popoviciuDefect_swap_yz, popoviciuDefect_swap_xy]

/-- Reflection invariance of `popoviciuDefect` under `t ↦ -t`. -/
theorem popoviciuDefect_comp_neg (f : ℝ → ℝ) (x y z : ℝ) :
    popoviciuDefect (fun t ↦ f (-t)) (-z) (-y) (-x) = popoviciuDefect f x y z := by
  simp only [popoviciuDefect]
  rw [neg_neg, neg_neg, neg_neg,
    show -((-z + -y + -x) / 3) = (x + y + z) / 3 by ring,
    show -((-z + -y) / 2) = (y + z) / 2 by ring,
    show -((-y + -x) / 2) = (x + y) / 2 by ring,
    show -((-x + -z) / 2) = (z + x) / 2 by ring]; ring

/-- Specialization of `popoviciuDefect` when the last two points coincide:
`popoviciuDefect f x y y = f x + 3 * f ((x + 2 * y) / 3) - 4 * f ((x + y) / 2)`. -/
theorem popoviciuDefect_two_right (f : ℝ → ℝ) (x y : ℝ) :
    popoviciuDefect f x y y = f x + 3 * f ((x + 2 * y) / 3) - 4 * f ((x + y) / 2) := by
  simp only [popoviciuDefect]
  rw [show (x + y + y) / 3 = (x + 2 * y) / 3 by ring,
    show (y + y) / 2 = y by ring, show (y + x) / 2 = (x + y) / 2 by ring]; ring

private lemma popoviciuDefect_nonneg_of_ordered_le_mean {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hxy : x ≤ y) (hyz : y ≤ z) (hys : y ≤ (x + y + z) / 3) :
    0 ≤ popoviciuDefect f x y z := by
  set s := (x + y + z) / 3 with hs_def
  have hxs : x ≤ s := hxy.trans hys; have hsz : s ≤ z := by linarith
  have hs_mem : s ∈ I := by
    have hcomb : (3⁻¹ : ℝ) • x + (2 / 3 : ℝ) • ((y + z) / 2) = s := by
      simp only [smul_eq_mul, hs_def]; ring
    have hyz_mem : (y + z) / 2 ∈ I := by
      have hm : (2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • z = (y + z) / 2 := by simp only [smul_eq_mul]; ring
      exact hm ▸ hf.1 hy hz (by positivity) (by positivity) (by ring)
    exact hcomb ▸ hf.1 hx hyz_mem (by positivity) (by positivity) (by ring)
  rcases hsz.eq_or_lt with hsz_eq | hsz_lt
  · rw [show x = z by linarith, show y = z by linarith, popoviciuDefect_self]
  · set α := (s - x) / (z - s)
    set β := (s - y) / (z - s)
    have hzs_pos : 0 < z - s := sub_pos.mpr hsz_lt
    have hα0 := div_nonneg (sub_nonneg.mpr hxs) hzs_pos.le
    have hβ0 := div_nonneg (sub_nonneg.mpr hys) hzs_pos.le
    have hαβ : α + β = 1 := by
      dsimp only [α, β]; rw [← add_div, div_eq_one_iff_eq hzs_pos.ne']; linarith
    have hxz_comb : (1 - β / 2) • s + (β / 2) • z = (x + z) / 2 := by
      simp only [smul_eq_mul]; dsimp only [β]; field_simp [hzs_pos.ne']; rw [hs_def]; ring
    have hyz_comb : (1 - α / 2) • s + (α / 2) • z = (y + z) / 2 := by
      simp only [smul_eq_mul]; dsimp only [α]; field_simp [hzs_pos.ne']; rw [hs_def]; ring
    have hxy_comb : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y = (x + y) / 2 := by
      simp only [smul_eq_mul]; ring
    have h1 : f ((x + z) / 2) ≤ (1 - β / 2) * f s + (β / 2) * f z := by
      have h := @hf.2 _ hs_mem _ hz (1 - β / 2) (β / 2) (by linarith) (by linarith) (by ring)
      rwa [hxz_comb, smul_eq_mul, smul_eq_mul] at h
    have h2 : f ((y + z) / 2) ≤ (1 - α / 2) * f s + (α / 2) * f z := by
      have h := @hf.2 _ hs_mem _ hz (1 - α / 2) (α / 2) (by linarith) (by linarith) (by ring)
      rwa [hyz_comb, smul_eq_mul, smul_eq_mul] at h
    have h3 : f ((x + y) / 2) ≤ 2⁻¹ * f x + 2⁻¹ * f y := by
      have h := @hf.2 _ hx _ hy 2⁻¹ 2⁻¹ (by positivity) (by positivity) (by ring)
      rwa [hxy_comb, smul_eq_mul, smul_eq_mul] at h
    have hsum12 : f ((x + z) / 2) + f ((y + z) / 2) ≤ (3 / 2 : ℝ) * f s + 2⁻¹ * f z := by
      calc f ((x + z) / 2) + f ((y + z) / 2)
          ≤ ((1 - β / 2) * f s + (β / 2) * f z) + ((1 - α / 2) * f s + (α / 2) * f z) :=
            add_le_add h1 h2
        _ = (2 - (α + β) / 2) * f s + ((α + β) / 2) * f z := by ring
        _ = (3 / 2 : ℝ) * f s + 2⁻¹ * f z := by rw [hαβ]; ring
    simp only [popoviciuDefect, ← hs_def, add_comm z x]; linarith

private lemma popoviciuDefect_nonneg_of_ordered {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    0 ≤ popoviciuDefect f x y z := by
  rcases le_total y ((x + y + z) / 3) with hys | hsy
  · exact popoviciuDefect_nonneg_of_ordered_le_mean hf hx hy hz hxy hyz hys
  · let negMap : ℝ →ₗ[ℝ] ℝ := -LinearMap.id
    have hf_neg : ConvexOn ℝ (negMap ⁻¹' I) (fun t ↦ f (-t)) := hf.comp_linearMap negMap
    have href := popoviciuDefect_nonneg_of_ordered_le_mean hf_neg
      (by simpa [negMap] using hz) (by simpa [negMap] using hy) (by simpa [negMap] using hx)
      (neg_le_neg hyz) (neg_le_neg hxy) (by linarith)
    rwa [popoviciuDefect_comp_neg] at href

/-- **Popoviciu's three-point inequality** (defect form): for any convex function `f : ℝ → ℝ` on a
convex set `I ⊆ ℝ` and any `x, y, z ∈ I`, `0 ≤ popoviciuDefect f x y z`. -/
theorem popoviciuDefect_nonneg {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    0 ≤ popoviciuDefect f x y z := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact popoviciuDefect_nonneg_of_ordered hf hx hy hz hxy hyz
    · rcases le_total x z with hxz | hzx
      · rw [← popoviciuDefect_swap_yz]; exact popoviciuDefect_nonneg_of_ordered hf hx hz hy hxz hzy
      · rw [← popoviciuDefect_cycle, ← popoviciuDefect_cycle]
        exact popoviciuDefect_nonneg_of_ordered hf hz hx hy hzx hxy
  · rcases le_total x z with hxz | hzx
    · rw [← popoviciuDefect_swap_xy]; exact popoviciuDefect_nonneg_of_ordered hf hy hx hz hyx hxz
    · rcases le_total y z with hyz | hzy
      · rw [← popoviciuDefect_cycle]; exact popoviciuDefect_nonneg_of_ordered hf hy hz hx hyz hzx
      · rw [← popoviciuDefect_swap_xz]; exact popoviciuDefect_nonneg_of_ordered hf hz hy hx hzy hyx

/-- **Popoviciu's three-point inequality**: if `f : ℝ → ℝ` is convex on `I`, then for all
`x, y, z ∈ I`, `2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2))` is at most
`f x + f y + f z + 3 * f ((x + y + z) / 3)`. -/
theorem popoviciu_le {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
      f x + f y + f z + 3 * f ((x + y + z) / 3) := by
  have h := popoviciuDefect_nonneg hf hx hy hz
  rw [popoviciuDefect_def] at h; linarith

/-- **Continuous converse of Popoviciu's inequality**: if `I ⊆ ℝ` is convex, `f : ℝ → ℝ` is
continuous on `I`, and `0 ≤ popoviciuDefect f x y z` for all `x, y, z ∈ I`, then `f` is convex on
`I`. -/
theorem convexOn_of_popoviciuDefect_nonneg {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I)
    (hfc : ContinuousOn f I)
    (hpop : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, 0 ≤ popoviciuDefect f x y z) :
    ConvexOn ℝ I f := by
  have hmid : ∀ a ∈ I, ∀ b ∈ I, a < b → f ((a + b) / 2) ≤ (f a + f b) / 2 := by
    intro a ha b hb hab
    by_contra! hgt
    have hsub : Icc a b ⊆ I := by rw [← segment_eq_Icc hab.le]; exact hI.segment_subset ha hb
    set c : ℝ → ℝ := fun t ↦ f t - (f a + (f b - f a) / (b - a) * (t - a)) with hc_def
    have hc_cont : ContinuousOn c (Icc a b) :=
      (hfc.mono hsub).sub (Continuous.continuousOn (by fun_prop))
    have hab_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hca : c a = 0 := by simp [hc_def]
    have hcb : c b = 0 := by simp [hc_def]; field_simp [hab_ne]; ring
    have hcmid : 0 < c ((a + b) / 2) := by
      simp only [hc_def]
      have hlin : f a + (f b - f a) / (b - a) * ((a + b) / 2 - a) = (f a + f b) / 2 := by
        field_simp [hab_ne]; ring
      linarith
    have hc_pop : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        4 * c ((x + y) / 2) ≤ c x + 3 * c ((x + 2 * y) / 3) := by
      intro x hx y hy
      have hp := hpop x (hsub hx) y (hsub hy) y (hsub hy)
      rw [popoviciuDefect_two_right] at hp; simp only [hc_def]; linarith
    have hmid_mem : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
    obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(a + b) / 2, hmid_mem⟩ hc_cont
    rw [isMaxOn_iff] at hmax
    have hcv_pos : 0 < c v := hcmid.trans_le (hmax _ hmid_mem)
    have hK : IsCompact (Icc a b ∩ c ⁻¹' Ici (c v)) :=
      hc_cont.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc (c v)
    obtain ⟨t₀, ⟨ht₀, ht₀v : c v ≤ c t₀⟩, hgreat⟩ := hK.exists_isGreatest ⟨v, hv, le_rfl⟩
    have hct₀ : c t₀ = c v := le_antisymm (hmax t₀ ht₀) ht₀v
    have ht₀a : a < t₀ := ht₀.1.lt_of_ne fun heq ↦ by linarith [heq ▸ hct₀, hca]
    have ht₀b : t₀ < b := ht₀.2.lt_of_ne fun heq ↦ by linarith [heq ▸ hct₀, hcb]
    set δ := min (t₀ - a) (b - t₀)
    have hδ : 0 < δ := lt_min (sub_pos.mpr ht₀a) (sub_pos.mpr ht₀b)
    have hδl : δ ≤ t₀ - a := min_le_left _ _; have hδr : δ ≤ b - t₀ := min_le_right _ _
    have hx_mem : t₀ - δ ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hy_mem : t₀ + δ ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hz_mem : (t₀ - δ + 2 * (t₀ + δ)) / 3 ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hz_gt : t₀ < (t₀ - δ + 2 * (t₀ + δ)) / 3 := by linarith
    have hz_lt : c ((t₀ - δ + 2 * (t₀ + δ)) / 3) < c v :=
      lt_of_not_ge fun hge ↦ hz_gt.not_ge (hgreat ⟨hz_mem, hge⟩)
    have hstep := hc_pop (t₀ - δ) hx_mem (t₀ + δ) hy_mem
    rw [show (t₀ - δ + (t₀ + δ)) / 2 = t₀ by ring, hct₀] at hstep
    linarith [hmax (t₀ - δ) hx_mem]
  refine convexOn_of_midpoint hI hfc.upperSemicontinuousOn fun a ha b hb ↦ ?_
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul, ← div_eq_inv_mul]
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hmid a ha b hb hab
  · rw [show (a + a) / 2 = a by ring]; linarith
  · simpa [add_comm] using hmid b hb a ha hba

/-- **Popoviciu's characterization of continuous convex functions**: on any convex subset
`I ⊆ ℝ`, a continuous function `f : ℝ → ℝ` is convex on `I` if and only if
`0 ≤ popoviciuDefect f x y z` for all `x, y, z ∈ I`. -/
theorem convexOn_iff_popoviciuDefect_nonneg {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I)
    (hfc : ContinuousOn f I) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, 0 ≤ popoviciuDefect f x y z :=
  ⟨fun hf _ hx _ hy _ hz ↦ popoviciuDefect_nonneg hf hx hy hz,
    convexOn_of_popoviciuDefect_nonneg hI hfc⟩

/-- **Popoviciu's characterization of continuous convex functions** (expanded inequality form). -/
theorem convexOn_iff_popoviciu_le {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I)
    (hfc : ContinuousOn f I) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I,
      2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
        f x + f y + f z + 3 * f ((x + y + z) / 3) := by
  rw [convexOn_iff_popoviciuDefect_nonneg hI hfc]
  refine ⟨fun h x hx y hy z hz ↦ ?_, fun h x hx y hy z hz ↦ ?_⟩
  · have h0 := h x hx y hy z hz; rw [popoviciuDefect_def] at h0; linarith
  · have h0 := h x hx y hy z hz; rw [popoviciuDefect_def]; linarith

end Popoviciu

section Petrovic

/-- **Petrović's inequality on `[0, +∞)`**: for any convex function `f : ℝ → ℝ` on `Ici 0`, any
nonempty finite index set `J`, and any nonnegative family `x : ι → ℝ` on `J`,
`∑ i ∈ J, f (x i) ≤ f (∑ i ∈ J, x i) + ((J.card : ℝ) - 1) * f 0`. -/
theorem petrovic_sum_le {ι : Type*} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici (0 : ℝ)) f)
    {J : Finset ι} (hJ : J.Nonempty) {x : ι → ℝ} (hx : ∀ i ∈ J, 0 ≤ x i) :
    ∑ i ∈ J, f (x i) ≤ f (∑ i ∈ J, x i) + ((J.card : ℝ) - 1) * f 0 := by
  set S := ∑ i ∈ J, x i with hS_def
  have hS0 : 0 ≤ S := Finset.sum_nonneg hx
  rcases hS0.eq_or_lt with hS_eq | hS_pos
  · have hx0 : ∀ i ∈ J, x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hx).mp hS_eq.symm
    have hsumf : ∑ i ∈ J, f (x i) = (J.card : ℝ) * f 0 := by
      calc ∑ i ∈ J, f (x i) = ∑ _i ∈ J, f 0 := Finset.sum_congr rfl fun i hi ↦ by rw [hx0 i hi]
        _ = (J.card : ℝ) * f 0 := by simp
    rw [hsumf, ← hS_eq]; linarith
  · have hterm : ∀ i ∈ J, f (x i) ≤ (x i / S) * f S + (1 - x i / S) * f 0 := by
      intro i hi
      have ha : 0 ≤ x i / S := div_nonneg (hx i hi) hS_pos.le
      have hb : 0 ≤ 1 - x i / S :=
        sub_nonneg.mpr ((div_le_one hS_pos).mpr (Finset.single_le_sum hx hi))
      have hcomb : (x i / S) • S + (1 - x i / S) • (0 : ℝ) = x i := by
        simp only [smul_eq_mul, mul_zero, add_zero]; exact div_mul_cancel₀ (x i) hS_pos.ne'
      have h := @hf.2 _ (mem_Ici.mpr hS_pos.le) _ (mem_Ici.mpr le_rfl)
        (x i / S) (1 - x i / S) ha hb (by ring)
      rwa [hcomb, smul_eq_mul, smul_eq_mul] at h
    have hsum_le := Finset.sum_le_sum hterm
    have hweights : ∑ i ∈ J, (x i / S) = 1 := by
      rw [← Finset.sum_div, ← hS_def, div_self hS_pos.ne']
    have hrhs : ∑ i ∈ J, ((x i / S) * f S + (1 - x i / S) * f 0) =
        f S + ((J.card : ℝ) - 1) * f 0 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hweights]; ring
    have hcard : 0 < J.card := hJ.card_pos
    linarith

/-- Two-point Petrović inequality `f x + f y ≤ f (x + y) + f 0` on `[0, +∞)`. -/
theorem petrovic_add_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici (0 : ℝ)) f)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f x + f y ≤ f (x + y) + f 0 := by
  let u : Fin 2 → ℝ := ![x, y]
  have hu : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ u i := fun i _ ↦ by
    fin_cases i <;> assumption
  have h := petrovic_sum_le hf Finset.univ_nonempty hu
  simp only [u, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith

/-- **Petrović superadditivity**: if `f` is convex on `[0, +∞)` and `f 0 ≤ 0`, then
`f x + f y ≤ f (x + y)` for all `0 ≤ x` and `0 ≤ y`. -/
theorem petrovic_superadditive {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici (0 : ℝ)) f)
    (hf0 : f 0 ≤ 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f x + f y ≤ f (x + y) := by linarith [petrovic_add_le hf hx hy]

/-- Finite-sum superadditivity for convex `f` on `[0, +∞)` with `f 0 ≤ 0`. -/
theorem petrovic_sum_superadditive {ι : Type*} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici (0 : ℝ)) f)
    (hf0 : f 0 ≤ 0) {J : Finset ι} (hJ : J.Nonempty) {x : ι → ℝ} (hx : ∀ i ∈ J, 0 ≤ x i) :
    ∑ i ∈ J, f (x i) ≤ f (∑ i ∈ J, x i) := by
  have hcard : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hmul : ((J.card : ℝ) - 1) * f 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcard) hf0
  linarith [petrovic_sum_le hf hJ hx]

/-- **Petrović's inequality along a ray in a cone-closed convex set**: if `K ⊆ E` contains `0` and
is closed under nonnegative scalar multiplication, and `g : E → ℝ` is convex on `K`, then for every
`v ∈ K` and nonempty finite nonnegative family `t : ι → ℝ`,
`∑ i ∈ J, g (t i • v) ≤ g ((∑ i ∈ J, t i) • v) + ((J.card : ℝ) - 1) * g 0`. -/
theorem petrovic_ray_sum_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (h0 : (0 : E) ∈ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ w ∈ K, c • w ∈ K)
    {g : E → ℝ} (hg : ConvexOn ℝ K g) {v : E} (hv : v ∈ K)
    {J : Finset ι} (hJ : J.Nonempty) {t : ι → ℝ} (ht : ∀ i ∈ J, 0 ≤ t i) :
    ∑ i ∈ J, g (t i • v) ≤ g ((∑ i ∈ J, t i) • v) + ((J.card : ℝ) - 1) * g 0 := by
  let rayMap : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E v
  have hsub : Ici (0 : ℝ) ⊆ rayMap ⁻¹' K := fun c hc ↦ by
    rcases (mem_Ici.mp hc).eq_or_lt with rfl | hpos
    · simpa [rayMap] using h0
    · exact hcone c hpos.le v hv
  have hscalar : ConvexOn ℝ (Ici (0 : ℝ)) (fun c : ℝ ↦ g (c • v)) :=
    (hg.comp_linearMap rayMap).subset hsub (convex_Ici 0)
  simpa [zero_smul] using petrovic_sum_le hscalar hJ ht

/-- **Petrović's inequality along a ray in a `PointedCone`**. -/
theorem petrovic_pointedCone_ray_sum_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {K : PointedCone ℝ E} {g : E → ℝ} (hg : ConvexOn ℝ (K : Set E) g) {v : E} (hv : v ∈ K)
    {J : Finset ι} (hJ : J.Nonempty) {t : ι → ℝ} (ht : ∀ i ∈ J, 0 ≤ t i) :
    ∑ i ∈ J, g (t i • v) ≤ g ((∑ i ∈ J, t i) • v) + ((J.card : ℝ) - 1) * g 0 :=
  petrovic_ray_sum_le K.zero_mem (fun _ hc _ hw ↦ K.smul_mem hc hw) hg hv hJ ht

/-- Ray superadditivity in a `PointedCone`: if `g` is convex on `K : PointedCone ℝ E` with
`g 0 ≤ 0`, then `g (s • v) + g (t • v) ≤ g ((s + t) • v)` for `v ∈ K` and `0 ≤ s, t`. -/
theorem petrovic_pointedCone_ray_superadditive {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : PointedCone ℝ E} {g : E → ℝ} (hg : ConvexOn ℝ (K : Set E) g) (hg0 : g 0 ≤ 0)
    {v : E} (hv : v ∈ K) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    g (s • v) + g (t • v) ≤ g ((s + t) • v) := by
  let rayMap : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E v
  have hsub : Ici (0 : ℝ) ⊆ rayMap ⁻¹' (K : Set E) := fun c hc ↦ K.smul_mem (mem_Ici.mp hc) hv
  have hscalar : ConvexOn ℝ (Ici (0 : ℝ)) (fun c : ℝ ↦ g (c • v)) :=
    (hg.comp_linearMap rayMap).subset hsub (convex_Ici 0)
  exact petrovic_superadditive hscalar (by simpa [zero_smul] using hg0) hs ht

end Petrovic

section CounterexamplesAndWitnesses

/-- The convex quadratic form `g(x) = (x 0 - x 1) ^ 2` on `EuclideanSpace ℝ (Fin 2)` witnessing the
failure of Petrović's superadditivity off a single ray in the nonnegative quadrant. -/
noncomputable def euclideanCoordDiffSq (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 - x 1) ^ 2

/-- Evaluation formula for `euclideanCoordDiffSq`. -/
@[simp, grind =] theorem euclideanCoordDiffSq_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanCoordDiffSq x = (x 0 - x 1) ^ 2 := by rfl

/-- `euclideanCoordDiffSq` vanishes at the origin. -/
@[grind =] theorem euclideanCoordDiffSq_zero :
    euclideanCoordDiffSq 0 = 0 := by simp [euclideanCoordDiffSq]

/-- `euclideanCoordDiffSq` is everywhere nonnegative on `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanCoordDiffSq_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ euclideanCoordDiffSq x := sq_nonneg _

/-- `euclideanCoordDiffSq` is convex on the entire space `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_univ_euclideanCoordDiffSq :
    ConvexOn ℝ univ euclideanCoordDiffSq := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [euclideanCoordDiffSq_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlin : a * x 0 + b * y 0 - (a * x 1 + b * y 1) = a * (x 0 - x 1) + b * (y 0 - y 1) := by
    ring
  rw [hlin]
  exact @(even_two.strictConvexOn_pow two_ne_zero).convexOn.2 _ trivial _ trivial a b ha hb hab

/-- The nonnegative quadrant `{x | ∀ i, 0 ≤ x i}` of `EuclideanSpace ℝ (Fin 2)` as a cone. -/
noncomputable def euclideanQuadrantCone : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  PointedCone.ofConeComb {x | ∀ i, 0 ≤ x i} ⟨0, fun _ ↦ le_rfl⟩
    fun _ hx _ hy _ ha _ hb i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Defining `PointedCone.ofConeComb` formula for `euclideanQuadrantCone`. -/
theorem euclideanQuadrantCone_def :
    euclideanQuadrantCone =
      PointedCone.ofConeComb {x | ∀ i, 0 ≤ x i} ⟨0, fun _ ↦ le_rfl⟩
        (fun _ hx _ hy _ ha _ hb i ↦
          add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))) := by rfl

/-- Membership in `euclideanQuadrantCone` is coordinatewise nonnegativity. -/
@[simp, grind =] theorem mem_euclideanQuadrantCone_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ euclideanQuadrantCone ↔ ∀ i, 0 ≤ x i := by rfl

/-- `euclideanCoordDiffSq` is convex on the nonnegative quadrant cone `euclideanQuadrantCone`. -/
theorem convexOn_euclideanQuadrantCone_euclideanCoordDiffSq :
    ConvexOn ℝ (euclideanQuadrantCone : Set (EuclideanSpace ℝ (Fin 2))) euclideanCoordDiffSq :=
  convexOn_univ_euclideanCoordDiffSq.subset (subset_univ _) euclideanQuadrantCone.convex

/-- **Failure of higher-dimensional Petrović superadditivity off a single ray** on
`EuclideanSpace ℝ (Fin 2)`: `g(x₁, x₂) = (x₁ - x₂) ^ 2` is convex on `EuclideanSpace ℝ (Fin 2)`
with `g 0 = 0`, yet on `u = (1, 0)` and `w = (0, 1)` in the nonnegative quadrant one has
`g u + g w = 2 > 0 = g (u + w) + g 0`. -/
theorem euclideanCoordDiffSq_petrovic_counterexample :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ConvexOn ℝ univ euclideanCoordDiffSq ∧
      u ∈ euclideanQuadrantCone ∧ w ∈ euclideanQuadrantCone ∧
      euclideanCoordDiffSq 0 = 0 ∧
      euclideanCoordDiffSq u + euclideanCoordDiffSq w = 2 ∧
      euclideanCoordDiffSq (u + w) + euclideanCoordDiffSq 0 = 0 ∧
      euclideanCoordDiffSq (u + w) + euclideanCoordDiffSq 0 <
        euclideanCoordDiffSq u + euclideanCoordDiffSq w := by
  refine ⟨convexOn_univ_euclideanCoordDiffSq, ?_, ?_, euclideanCoordDiffSq_zero, ?_, ?_, ?_⟩
  · rw [mem_euclideanQuadrantCone_iff]; intro i; fin_cases i <;> simp
  · rw [mem_euclideanQuadrantCone_iff]; intro i; fin_cases i <;> simp
  · simp only [euclideanCoordDiffSq_apply]; norm_num
  · simp [euclideanCoordDiffSq_apply]
  · simp only [euclideanCoordDiffSq_apply]; norm_num

/-- Existential witness that Petrović's inequality fails off a single ray in `ℝ²`. -/
theorem exists_petrovic_quadrant_counterexample :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (u w : EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ univ g ∧ g 0 = 0 ∧
        u ∈ euclideanQuadrantCone ∧ w ∈ euclideanQuadrantCone ∧
        g (u + w) + g 0 < g u + g w := by
  obtain ⟨hconv, hu, hw, h0, _, _, hlt⟩ := euclideanCoordDiffSq_petrovic_counterexample
  exact ⟨euclideanCoordDiffSq, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    hconv, h0, hu, hw, hlt⟩

/-- Ordered-pair (`ℝ × ℝ`) formulation of the two-dimensional Petrović counterexample. -/
theorem prod_petrovic_quadrant_counterexample :
    let g : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) ^ 2
    let u : ℝ × ℝ := (1, 0)
    let w : ℝ × ℝ := (0, 1)
    ConvexOn ℝ univ g ∧ g 0 = 0 ∧
      0 ≤ u.1 ∧ 0 ≤ u.2 ∧ 0 ≤ w.1 ∧ 0 ≤ w.2 ∧
      g u + g w = 2 ∧ g (u + w) + g 0 = 0 ∧
      g (u + w) + g 0 < g u + g w := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, by norm_num, zero_le_one, le_rfl,
    le_rfl, zero_le_one, by norm_num, by norm_num, by norm_num⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show a * x.1 + b * y.1 - (a * x.2 + b * y.2) = a * (x.1 - x.2) + b * (y.1 - y.2) by ring]
  exact @(even_two.strictConvexOn_pow two_ne_zero).convexOn.2 _ trivial _ trivial a b ha hb hab

/-- Evaluation of `popoviciuDefect (fun t ↦ t ^ 2)` in terms of squared pairwise differences. -/
theorem popoviciuDefect_sq (x y z : ℝ) :
    popoviciuDefect (fun t ↦ t ^ 2) x y z =
      ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6 := by
  rw [popoviciuDefect_def]; ring

/-- Non-vacuity witness for `popoviciuDefect`: `t ↦ t ^ 2` has strictly positive Popoviciu defect
at `(0, 1, 2)`, whereas `t ↦ -t ^ 2` has strictly negative Popoviciu defect at `(0, 1, 2)`. -/
theorem exists_pos_and_neg_popoviciuDefect :
    (∃ f : ℝ → ℝ, 0 < popoviciuDefect f 0 1 2) ∧
      (∃ g : ℝ → ℝ, popoviciuDefect g 0 1 2 < 0) := by
  refine ⟨⟨fun t ↦ t ^ 2, ?_⟩, ⟨fun t ↦ -(t ^ 2), ?_⟩⟩
  · rw [popoviciuDefect_sq]; norm_num
  · rw [popoviciuDefect_neg, popoviciuDefect_sq]; norm_num

/-- Non-vacuity witness for `hermiteHadamardLowerDefect` and `hermiteHadamardUpperDefect`: on
`[0, 1]`, `t ↦ t ^ 2` has strictly positive defects, whereas `t ↦ -t ^ 2` has strictly negative
defects. -/
theorem exists_pos_and_neg_hermiteHadamardDefects :
    (∃ f : ℝ → ℝ, 0 < hermiteHadamardLowerDefect f 0 1 ∧
        0 < hermiteHadamardUpperDefect f 0 1) ∧
      (∃ g : ℝ → ℝ, hermiteHadamardLowerDefect g 0 1 < 0 ∧
        hermiteHadamardUpperDefect g 0 1 < 0) := by
  have hsq_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Icc 0 1) := (continuous_pow 2).continuousOn
  have hsq_strict : StrictConvexOn ℝ (Icc 0 1) (fun t : ℝ ↦ t ^ 2) :=
    (even_two.strictConvexOn_pow two_ne_zero).subset (subset_univ _) (convex_Icc 0 1)
  have hlow := hermiteHadamardLowerDefect_pos zero_lt_one hsq_cont hsq_strict
  have hupp := hermiteHadamardUpperDefect_pos zero_lt_one hsq_cont hsq_strict
  refine ⟨⟨fun t ↦ t ^ 2, hlow, hupp⟩, ⟨fun t ↦ -(t ^ 2), ?_, ?_⟩⟩
  · rw [hermiteHadamardLowerDefect_neg]; linarith
  · rw [hermiteHadamardUpperDefect_neg]; linarith

/-- Cubic witness `t ↦ t ^ 3` whose Popoviciu defect takes both positive and negative signs. -/
theorem exists_indefinite_sign_popoviciuDefect :
    ∃ f : ℝ → ℝ, (∃ x y z : ℝ, 0 < popoviciuDefect f x y z) ∧
      (∃ x y z : ℝ, popoviciuDefect f x y z < 0) := by
  refine ⟨fun t ↦ t ^ 3, ⟨0, 1, 2, ?_⟩, ⟨-2, -1, 0, ?_⟩⟩ <;>
    · rw [popoviciuDefect_def]; norm_num

end CounterexamplesAndWitnesses

end TauCeti
