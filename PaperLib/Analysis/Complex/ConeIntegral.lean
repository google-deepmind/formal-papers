/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Conical Integral Lower Bounds and Perturbation Angle Bounds

This module develops quantitative angular geometry in inner product spaces and complex Bochner
integration:

1. **Perturbation angle bound** (`InnerProductGeometry.add_ne_zero_of_norm_le_sin_mul`,
   `InnerProductGeometry.angle_add_le_of_norm_le`): if `v ≠ 0` in a real inner product space,
   `0 ≤ θ < π / 2`, and `‖u‖ ≤ Real.sin θ * ‖v‖`, then `v + u ≠ 0` and
   `InnerProductGeometry.angle v (v + u) ≤ θ`. Sharpness is witnessed both at the tangent equality
   case `InnerProductGeometry.exists_eq_angle_add_tangent` and at `θ = π / 2` via
   `InnerProductGeometry.exists_not_add_ne_zero_at_pi_div_two`.
2. **Bisector of a narrow complex cone** (`Complex.exists_unit_bisector_angle_le`): any nonempty
   set `s ⊆ ℂ \ {0}` whose elements pairwise subtend angle at most `θ < 2π / 3` admits a unit
   vector `u` forming angle at most `θ / 2` with every element of `s`.
3. **Conical integral lower bound** (`Complex.mul_integral_norm_le_norm_integral_of_angle_le`,
   `Complex.norm_integral_pos_of_angle_le`, `Complex.integral_univ_ne_zero_of_angle_le`): if
   `f : Ω → ℂ` is integrable on `s`, nowhere zero on `s`, and pairwise subtends angles `≤ θ` with
   `0 ≤ θ < 2π / 3`, then `Real.cos (θ / 2) * ∫ ω in s, ‖f ω‖ ∂μ ≤ ‖∫ ω in s, f ω ∂μ‖`, and the
   integral is nonzero whenever `0 < μ s`. Sharpness at `θ = 2π / 3` is witnessed on the uniform
   `3`-point probability space by
   `Complex.exists_not_mul_integral_norm_le_of_angle_eq_two_pi_div_three`.

## References

* Alexander Barvinok, *Computing the probability of intersection*, arXiv:2507.10329 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open InnerProductGeometry MeasureTheory Set
open scoped RealInnerProductSpace

namespace InnerProductGeometry

section PerturbationAngle

/-- If `v ≠ 0`, `0 ≤ θ < π / 2`, and `‖u‖ ≤ Real.sin θ * ‖v‖` in a normed additive group, then
`v + u ≠ 0`. -/
theorem add_ne_zero_of_norm_le_sin_mul {V : Type*} [NormedAddCommGroup V] {v u : V} (hv : v ≠ 0)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < Real.pi / 2) (hu : ‖u‖ ≤ Real.sin θ * ‖v‖) :
    v + u ≠ 0 := by
  have hsin_lt : Real.sin θ < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hθ₁
  have hnorm_lt : ‖u‖ < ‖v‖ := by
    calc
      ‖u‖ ≤ Real.sin θ * ‖v‖ := hu
      _ < 1 * ‖v‖ := mul_lt_mul_of_pos_right hsin_lt (norm_pos_iff.mpr hv)
      _ = ‖v‖ := one_mul _
  intro hsum
  have hu_eq : u = -v := eq_neg_of_add_eq_zero_right hsum
  rw [hu_eq, norm_neg] at hnorm_lt
  exact hnorm_lt.false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Perturbation angle bound**: if `v ≠ 0`, `0 ≤ θ < π / 2`, and `‖u‖ ≤ Real.sin θ * ‖v‖`,
then the unoriented angle between `v` and `v + u` is at most `θ`. -/
theorem angle_add_le_of_norm_le {v u : V} (hv : v ≠ 0) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ < Real.pi / 2) (hu : ‖u‖ ≤ Real.sin θ * ‖v‖) : angle v (v + u) ≤ θ := by
  have hvu : v + u ≠ 0 := add_ne_zero_of_norm_le_sin_mul hv hθ₀ hθ₁ hu
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvu_pos : 0 < ‖v + u‖ := norm_pos_iff.mpr hvu
  have hsin_lt : Real.sin θ < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hθ₁
  have hcs : |⟪v, u⟫| ≤ ‖v‖ * ‖u‖ := abs_real_inner_le_norm v u
  have hinner_pos : 0 < ⟪v, v + u⟫ := by
    have hvu_eq : ⟪v, v + u⟫ = ‖v‖ ^ 2 + ⟪v, u⟫ := by
      rw [inner_add_right, real_inner_self_eq_norm_sq]
    have hle : -⟪v, u⟫ ≤ Real.sin θ * ‖v‖ ^ 2 := by
      calc
        -⟪v, u⟫ ≤ |⟪v, u⟫| := neg_le_abs _
        _ ≤ ‖v‖ * ‖u‖ := hcs
        _ ≤ ‖v‖ * (Real.sin θ * ‖v‖) := mul_le_mul_of_nonneg_left hu hv_pos.le
        _ = Real.sin θ * ‖v‖ ^ 2 := by ring
    have hlt_sq : Real.sin θ * ‖v‖ ^ 2 < ‖v‖ ^ 2 := by
      have : Real.sin θ * ‖v‖ ^ 2 < 1 * ‖v‖ ^ 2 :=
        mul_lt_mul_of_pos_right hsin_lt (sq_pos_of_pos hv_pos)
      linarith
    linarith
  have hnorm_sq : ‖v + u‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, u⟫ + ‖u‖ ^ 2 := norm_add_pow_two_real v u
  have hu_sq : ‖u‖ ^ 2 ≤ Real.sin θ ^ 2 * ‖v‖ ^ 2 := by
    calc
      ‖u‖ ^ 2 ≤ (Real.sin θ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
      _ = Real.sin θ ^ 2 * ‖v‖ ^ 2 := by ring
  have hinner_eq : ⟪v, v + u⟫ = ‖v‖ ^ 2 + ⟪v, u⟫ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq]
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hdiff : (Real.cos θ * (‖v‖ * ‖v + u‖)) ^ 2 ≤ ⟪v, v + u⟫ ^ 2 := by
    have hcos_norm : (Real.cos θ * (‖v‖ * ‖v + u‖)) ^ 2 =
        Real.cos θ ^ 2 * ‖v‖ ^ 2 * (‖v‖ ^ 2 + 2 * ⟪v, u⟫ + ‖u‖ ^ 2) := by
      rw [mul_pow, mul_pow, hnorm_sq]
      ring
    have hrem : 0 ≤ (⟪v, u⟫ + Real.sin θ ^ 2 * ‖v‖ ^ 2) ^ 2 +
        Real.cos θ ^ 2 * ‖v‖ ^ 2 * (Real.sin θ ^ 2 * ‖v‖ ^ 2 - ‖u‖ ^ 2) :=
      add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr hu_sq))
    have hid : ⟪v, v + u⟫ ^ 2 - Real.cos θ ^ 2 * ‖v‖ ^ 2 * (‖v‖ ^ 2 + 2 * ⟪v, u⟫ + ‖u‖ ^ 2) =
        (⟪v, u⟫ + Real.sin θ ^ 2 * ‖v‖ ^ 2) ^ 2 +
        Real.cos θ ^ 2 * ‖v‖ ^ 2 * (Real.sin θ ^ 2 * ‖v‖ ^ 2 - ‖u‖ ^ 2) := by
      rw [hinner_eq, hcos_sq]
      ring
    linarith
  have hle_prod : Real.cos θ * (‖v‖ * ‖v + u‖) ≤ ⟪v, v + u⟫ := by
    have h1 : 0 ≤ Real.cos θ * (‖v‖ * ‖v + u‖) := by positivity
    nlinarith [sq_abs (Real.cos θ * (‖v‖ * ‖v + u‖)), sq_abs ⟪v, v + u⟫]
  have hcos_le : Real.cos θ ≤ Real.cos (angle v (v + u)) := by
    rw [cos_angle]
    exact (le_div_iff₀ (mul_pos hv_pos hvu_pos)).mpr hle_prod
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨hθ₀, by linarith [Real.pi_pos]⟩
    ⟨angle_nonneg v (v + u), angle_le_pi v (v + u)⟩).mp hcos_le

/-- Sharpness at `θ = π / 2`: `‖u‖ ≤ Real.sin (π / 2) * ‖v‖` does not prevent `v + u = 0`. -/
theorem exists_not_add_ne_zero_at_pi_div_two :
    ∃ v u : ℂ, v ≠ 0 ∧ ‖u‖ ≤ Real.sin (Real.pi / 2) * ‖v‖ ∧ v + u = 0 := by
  refine ⟨1, -1, one_ne_zero, ?_, add_neg_cancel 1⟩
  simp [Real.sin_pi_div_two]

/-- Sharpness for `0 ≤ θ < π / 2`: the tangent perturbation realizes exact equality
`angle v (v + u) = θ` with `‖u‖ = Real.sin θ * ‖v‖`. -/
theorem exists_eq_angle_add_tangent {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < Real.pi / 2) :
    ∃ v u : ℂ, v ≠ 0 ∧ ‖u‖ = Real.sin θ * ‖v‖ ∧ v + u ≠ 0 ∧ angle v (v + u) = θ := by
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  let v : ℂ := 1
  let u : ℂ := ((-Real.sin θ ^ 2 : ℝ) : ℂ) + ((Real.sin θ * Real.cos θ : ℝ) : ℂ) * Complex.I
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsum : v + u = (Real.cos θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    have hcos_sq : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hexp]
    apply Complex.ext
    · simp only [v, u, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linarith
    · simp only [v, u, Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add,
        Complex.add_re]
      ring
  refine ⟨v, u, one_ne_zero, ?_, ?_, ?_⟩
  · have hnormsq : Complex.normSq u = Real.sin θ ^ 2 := by
      have hu_re : u.re = -Real.sin θ ^ 2 := by
        simp only [u, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      have hu_im : u.im = Real.sin θ * Real.cos θ := by
        simp only [u, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
          Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add]
      rw [Complex.normSq_apply, hu_re, hu_im]
      calc
        (-Real.sin θ ^ 2) * (-Real.sin θ ^ 2) +
            (Real.sin θ * Real.cos θ) * (Real.sin θ * Real.cos θ)
            = Real.sin θ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = Real.sin θ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    rw [Complex.norm_def, hnormsq, Real.sqrt_sq hsin_nonneg]
    simp [v]
  · rw [hsum]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hcos_pos.ne') (Complex.exp_ne_zero _)
  · rw [hsum, show v = (1 : ℂ) from rfl, ← Complex.real_smul, angle_smul_right_of_pos _ _ hcos_pos,
      angle_comm, Complex.angle_exp_one]
    have hmem : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      constructor <;> linarith [Real.pi_pos]
    rw [(toIocMod_eq_self Real.two_pi_pos).mpr hmem, abs_of_nonneg hθ₀]

end PerturbationAngle

end InnerProductGeometry

namespace Complex

section ConeBisector

private lemma angle_div_one_eq {z z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    angle (z / z₀) 1 = angle z z₀ := by
  calc
    angle (z / z₀) 1 = angle ((z / z₀) * z₀) (1 * z₀) := (Complex.angle_mul_right hz₀ _ _).symm
    _ = angle z z₀ := by rw [div_mul_cancel₀ _ hz₀, one_mul]

private lemma arg_div_sub_arg_div_abs_le {z₀ z₁ z₂ : ℂ} (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) {θ : ℝ} (hθ₁ : θ < 2 * Real.pi / 3)
    (h₁₀ : angle z₁ z₀ ≤ θ) (h₂₀ : angle z₂ z₀ ≤ θ) (h₁₂ : angle z₁ z₂ ≤ θ) :
    |(z₁ / z₀).arg - (z₂ / z₀).arg| ≤ θ := by
  wlog hle : (z₂ / z₀).arg ≤ (z₁ / z₀).arg generalizing z₁ z₂ with H
  · rw [abs_sub_comm]
    exact H hz₂ hz₁ h₂₀ h₁₀ (by rwa [angle_comm]) (le_of_not_ge hle)
  have h1z : z₁ / z₀ ≠ 0 := div_ne_zero hz₁ hz₀
  have h2z : z₂ / z₀ ≠ 0 := div_ne_zero hz₂ hz₀
  set φ₁ : ℝ := (z₁ / z₀).arg
  set φ₂ : ℝ := (z₂ / z₀).arg
  have hφ₁ : |φ₁| ≤ θ := by
    rwa [← Complex.angle_one_right h1z, angle_div_one_eq hz₀]
  have hφ₂ : |φ₂| ≤ θ := by
    rwa [← Complex.angle_one_right h2z, angle_div_one_eq hz₀]
  set d : ℝ := φ₁ - φ₂
  have hd₀ : 0 ≤ d := sub_nonneg.mpr hle
  have hd_le : d ≤ 2 * θ := by
    have h1 := (abs_le.mp hφ₁).2
    have h2 := (abs_le.mp hφ₂).1
    linarith
  have hangle_exp : angle (Complex.exp ((d : ℂ) * Complex.I)) 1 = angle z₁ z₂ := by
    have hratio₁ : z₁ / z₀ = ‖z₁ / z₀‖ • Complex.exp ((φ₁ : ℂ) * Complex.I) := by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    have hratio₂ : z₂ / z₀ = ‖z₂ / z₀‖ • Complex.exp ((φ₂ : ℂ) * Complex.I) := by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    have hexp_eq : Complex.exp ((φ₁ : ℂ) * Complex.I) =
        Complex.exp ((d : ℂ) * Complex.I) * Complex.exp ((φ₂ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [d]
      push_cast
      ring
    calc
      angle (Complex.exp ((d : ℂ) * Complex.I)) 1
          = angle (Complex.exp ((d : ℂ) * Complex.I) * Complex.exp ((φ₂ : ℂ) * Complex.I))
              (1 * Complex.exp ((φ₂ : ℂ) * Complex.I)) :=
            (Complex.angle_mul_right (Complex.exp_ne_zero _) _ _).symm
      _ = angle (Complex.exp ((φ₁ : ℂ) * Complex.I)) (Complex.exp ((φ₂ : ℂ) * Complex.I)) := by
            rw [← hexp_eq, one_mul]
      _ = angle (‖z₁ / z₀‖ • Complex.exp ((φ₁ : ℂ) * Complex.I))
            (Complex.exp ((φ₂ : ℂ) * Complex.I)) :=
            (angle_smul_left_of_pos _ _ (norm_pos_iff.mpr h1z)).symm
      _ = angle (‖z₁ / z₀‖ • Complex.exp ((φ₁ : ℂ) * Complex.I))
            (‖z₂ / z₀‖ • Complex.exp ((φ₂ : ℂ) * Complex.I)) :=
            (angle_smul_right_of_pos _ _ (norm_pos_iff.mpr h2z)).symm
      _ = angle (z₁ / z₀) (z₂ / z₀) := by rw [← hratio₁, ← hratio₂]
      _ = angle ((z₁ / z₀) * z₀) ((z₂ / z₀) * z₀) :=
            (Complex.angle_mul_right hz₀ _ _).symm
      _ = angle z₁ z₂ := by rw [div_mul_cancel₀ _ hz₀, div_mul_cancel₀ _ hz₀]
  rw [abs_of_nonneg hd₀]
  rcases le_or_gt d Real.pi with hdpi | hdpi
  · have hmem : d ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      constructor <;> linarith [Real.pi_pos]
    have hval : angle (Complex.exp ((d : ℂ) * Complex.I)) 1 = d := by
      rw [Complex.angle_exp_one, (toIocMod_eq_self Real.two_pi_pos).mpr hmem, abs_of_nonneg hd₀]
    linarith [hangle_exp]
  · have hexp_per : Complex.exp ((d : ℂ) * Complex.I) =
        Complex.exp (((d - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hadd : (d : ℂ) * Complex.I = ((d - 2 * Real.pi : ℝ) : ℂ) * Complex.I +
          2 * (Real.pi : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hmem : d - 2 * Real.pi ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      constructor <;> linarith
    have hval : angle (Complex.exp ((d : ℂ) * Complex.I)) 1 = 2 * Real.pi - d := by
      rw [hexp_per, Complex.angle_exp_one, (toIocMod_eq_self Real.two_pi_pos).mpr hmem,
        abs_of_nonpos (by linarith)]
      ring
    exfalso
    linarith [hangle_exp]

/-- **Bisector of a narrow cone**: any nonempty subset `s ⊆ ℂ \ {0}` whose pairwise angles are at
most `θ < 2π / 3` has a unit vector `u` forming angle at most `θ / 2` with every `z ∈ s`. -/
theorem exists_unit_bisector_angle_le {s : Set ℂ} (hs : s.Nonempty) (hzero : ∀ z ∈ s, z ≠ 0)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 2 * Real.pi / 3)
    (hangle : ∀ z₁ ∈ s, ∀ z₂ ∈ s, angle z₁ z₂ ≤ θ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ s, angle u z ≤ θ / 2 := by
  obtain ⟨z₀, hz₀_mem⟩ := hs
  have hz₀ : z₀ ≠ 0 := hzero z₀ hz₀_mem
  let φ : ℂ → ℝ := fun z ↦ (z / z₀).arg
  let S : Set ℝ := φ '' s
  have hS_ne : S.Nonempty := ⟨φ z₀, z₀, hz₀_mem, rfl⟩
  have hpair : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ θ := by
    rintro x ⟨z₁, hz₁, rfl⟩ y ⟨z₂, hz₂, rfl⟩
    exact arg_div_sub_arg_div_abs_le hz₀ (hzero z₁ hz₁) (hzero z₂ hz₂) hθ₁
      (hangle z₁ hz₁ z₀ hz₀_mem) (hangle z₂ hz₂ z₀ hz₀_mem) (hangle z₁ hz₁ z₂ hz₂)
  have hbound : ∀ x ∈ S, |x| ≤ θ := by
    rintro x ⟨z, hz, rfl⟩
    have hz_ne : z ≠ 0 := hzero z hz
    have hdz : z / z₀ ≠ 0 := div_ne_zero hz_ne hz₀
    calc
      |(z / z₀).arg| = angle (z / z₀) 1 := (Complex.angle_one_right hdz).symm
      _ = angle z z₀ := angle_div_one_eq hz₀
      _ ≤ θ := hangle z hz z₀ hz₀_mem
  have hS_bddBelow : BddBelow S := ⟨-θ, fun x hx ↦ (abs_le.mp (hbound x hx)).1⟩
  have hS_bddAbove : BddAbove S := ⟨θ, fun x hx ↦ (abs_le.mp (hbound x hx)).2⟩
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  let m : ℝ := (a + b) / 2
  have hdiam : b - a ≤ θ := by
    have hupper : ∀ y ∈ S, y - θ ≤ a := fun y hy ↦
      le_csInf hS_ne fun x hx ↦ by linarith [(abs_le.mp (hpair y hy x hx)).2]
    have hb_le : b ≤ a + θ :=
      csSup_le hS_ne fun y hy ↦ by linarith [hupper y hy]
    linarith
  let u : ℂ := (z₀ / (‖z₀‖ : ℂ)) * Complex.exp ((m : ℂ) * Complex.I)
  refine ⟨u, ?_, fun z hz ↦ ?_⟩
  · have hnorm_z₀ : ‖z₀ / (‖z₀‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z₀),
        div_self (norm_ne_zero_iff.mpr hz₀)]
    rw [norm_mul, hnorm_z₀, one_mul, Complex.norm_exp_ofReal_mul_I]
  · have hmemS : φ z ∈ S := ⟨z, hz, rfl⟩
    have ha_le : a ≤ φ z := csInf_le hS_bddBelow hmemS
    have hle_b : φ z ≤ b := le_csSup hS_bddAbove hmemS
    have hm_abs : |m - φ z| ≤ θ / 2 := by
      rw [abs_le]
      constructor <;> dsimp [m] <;> linarith
    have hz_ne : z ≠ 0 := hzero z hz
    have hdz : z / z₀ ≠ 0 := div_ne_zero hz_ne hz₀
    have hu_smul : u = (‖z₀‖⁻¹ : ℝ) • (z₀ * Complex.exp ((m : ℂ) * Complex.I)) := by
      rw [Complex.real_smul]
      dsimp [u]
      push_cast
      ring
    have hratio : z / z₀ = ‖z / z₀‖ • Complex.exp ((φ z : ℂ) * Complex.I) := by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    have hangle_eq : angle u z = angle (Complex.exp ((m : ℂ) * Complex.I))
        (Complex.exp ((φ z : ℂ) * Complex.I)) := by
      calc
        angle u z
            = angle (z₀ * Complex.exp ((m : ℂ) * Complex.I)) z := by
              rw [hu_smul, angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hz₀))]
        _ = angle (z₀ * Complex.exp ((m : ℂ) * Complex.I)) (z₀ * (z / z₀)) := by
              rw [mul_div_cancel₀ _ hz₀]
        _ = angle (Complex.exp ((m : ℂ) * Complex.I)) (z / z₀) :=
              Complex.angle_mul_left hz₀ _ _
        _ = angle (Complex.exp ((m : ℂ) * Complex.I)) (Complex.exp ((φ z : ℂ) * Complex.I)) := by
              rw [hratio, angle_smul_right_of_pos _ _ (norm_pos_iff.mpr hdz)]
    have hmem_Ioc : m - φ z ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      have hleft : -(θ / 2) ≤ m - φ z := (abs_le.mp hm_abs).1
      have hright : m - φ z ≤ θ / 2 := (abs_le.mp hm_abs).2
      constructor <;> linarith [Real.pi_pos]
    rw [hangle_eq, Complex.angle_exp_exp, (toIocMod_eq_self Real.two_pi_pos).mpr hmem_Ioc]
    exact hm_abs

end ConeBisector

section ConeIntegral

private noncomputable def realInnerCLM (u : ℂ) : ℂ →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun w ↦ ⟪u, w⟫
      map_add' := fun w₁ w₂ ↦ inner_add_right u w₁ w₂
      map_smul' := fun r w ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, real_inner_smul_right] }
  cont := continuous_const.inner continuous_id

private lemma integral_in_cone_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set Ω} {f : Ω → ℂ} (hf : IntegrableOn f s μ) {u : ℂ} (hu : ‖u‖ = 1) {θ : ℝ}
    (hθ₁ : θ < 2 * Real.pi / 3) (hang : ∀ ω ∈ s, angle u (f ω) ≤ θ / 2) :
    ∀ᵐ ω ∂(μ.restrict s), Real.cos (θ / 2) * ‖f ω‖ ≤ ⟪u, f ω⟫ := by
  let K : Set ℂ := {w : ℂ | Real.cos (θ / 2) * ‖w‖ ≤ ⟪u, w⟫}
  have hK_closed : IsClosed K :=
    isClosed_le (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id)
  have hmem_s : ∀ ω ∈ s, f ω ∈ K := by
    intro ω hω
    have hle_pi : θ / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    have hcos : Real.cos (θ / 2) ≤ Real.cos (angle u (f ω)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg u (f ω)) hle_pi (hang ω hω)
    have hinner : Real.cos (angle u (f ω)) * ‖f ω‖ = ⟪u, f ω⟫ := by
      have hca := cos_angle_mul_norm_mul_norm u (f ω)
      simpa [hu, one_mul] using hca
    calc
      Real.cos (θ / 2) * ‖f ω‖ ≤ Real.cos (angle u (f ω)) * ‖f ω‖ :=
        mul_le_mul_of_nonneg_right hcos (norm_nonneg _)
      _ = ⟪u, f ω⟫ := hinner
  let g : Ω → ℂ := hf.aestronglyMeasurable.mk f
  have hg_meas : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ.restrict s] g := hf.aestronglyMeasurable.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg)
  have hg_bad_meas : MeasurableSet {ω | g ω ∉ K} :=
    hg_meas.measurable (hK_closed.isOpen_compl.measurableSet)
  let E : Set Ω := {ω | g ω ∉ K} \ N
  have hE_meas : MeasurableSet E := hg_bad_meas.diff hN_meas
  have hE_disj : E ∩ s = ∅ := by
    ext ω
    simp only [E, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hmem hsω
    have heq : f ω = g ω := by
      by_contra hne_fg
      exact hmem.2 (hN_sub hne_fg)
    exact hmem.1 (heq ▸ hmem_s ω hsω)
  have hE_null : (μ.restrict s) E = 0 := by
    rw [Measure.restrict_apply hE_meas, hE_disj, measure_empty]
  have hsub : {ω | ¬ (Real.cos (θ / 2) * ‖f ω‖ ≤ ⟪u, f ω⟫)} ⊆ E ∪ N := by
    intro ω hω
    by_cases hωN : ω ∈ N
    · exact Or.inr hωN
    · have heq : f ω = g ω := by
        by_contra hne_fg
        exact hωN (hN_sub hne_fg)
      refine Or.inl ⟨?_, hωN⟩
      simpa [K, heq] using hω
  rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
  exact measure_mono_null hsub (measure_union_null hE_null hN_null)

/-- **Conical integral lower bound**: if `f : Ω → ℂ` is integrable on `s`, nonzero everywhere on
`s`, and any two values on `s` form angle at most `θ < 2π / 3`, then
`Real.cos (θ / 2) * ∫ ω in s, ‖f ω‖ ∂μ ≤ ‖∫ ω in s, f ω ∂μ‖`. -/
theorem mul_integral_norm_le_norm_integral_of_angle_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Set Ω} {f : Ω → ℂ} (hf : IntegrableOn f s μ)
    (hne : ∀ ω ∈ s, f ω ≠ 0) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 2 * Real.pi / 3)
    (hangle : ∀ ω₁ ∈ s, ∀ ω₂ ∈ s, angle (f ω₁) (f ω₂) ≤ θ) :
    Real.cos (θ / 2) * ∫ ω in s, ‖f ω‖ ∂μ ≤ ‖∫ ω in s, f ω ∂μ‖ := by
  by_cases hs : s.Nonempty
  · obtain ⟨u, hu_norm, hu_ang⟩ :=
      exists_unit_bisector_angle_le (s := f '' s)
        (hs.image f) (by rintro z ⟨ω, hω, rfl⟩; exact hne ω hω) hθ₀ hθ₁
        (by rintro _ ⟨ω₁, hω₁, rfl⟩ _ ⟨ω₂, hω₂, rfl⟩; exact hangle ω₁ hω₁ ω₂ hω₂)
    have hae : (fun ω ↦ Real.cos (θ / 2) * ‖f ω‖) ≤ᵐ[μ.restrict s]
        (fun ω ↦ ⟪u, f ω⟫) :=
      integral_in_cone_ae_le hf hu_norm hθ₁ fun ω hω ↦ hu_ang (f ω) ⟨ω, hω, rfl⟩
    let L : ℂ →L[ℝ] ℝ := realInnerCLM u
    have hleft_int : Integrable (fun ω ↦ Real.cos (θ / 2) * ‖f ω‖) (μ.restrict s) :=
      hf.norm.const_mul (Real.cos (θ / 2))
    have hright_int : Integrable (fun ω ↦ ⟪u, f ω⟫) (μ.restrict s) :=
      L.integrable_comp hf
    have hmono : ∫ ω in s, Real.cos (θ / 2) * ‖f ω‖ ∂μ ≤ ∫ ω in s, ⟪u, f ω⟫ ∂μ :=
      integral_mono_ae hleft_int hright_int hae
    have hcomm : ∫ ω in s, ⟪u, f ω⟫ ∂μ = ⟪u, ∫ ω in s, f ω ∂μ⟫ :=
      L.integral_comp_comm hf
    have hinner_le : ⟪u, ∫ ω in s, f ω ∂μ⟫ ≤ ‖∫ ω in s, f ω ∂μ‖ := by
      simpa [hu_norm, one_mul] using real_inner_le_norm u (∫ ω in s, f ω ∂μ)
    calc
      Real.cos (θ / 2) * ∫ ω in s, ‖f ω‖ ∂μ
          = ∫ ω in s, Real.cos (θ / 2) * ‖f ω‖ ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ ω in s, ⟪u, f ω⟫ ∂μ := hmono
      _ = ⟪u, ∫ ω in s, f ω ∂μ⟫ := hcomm
      _ ≤ ‖∫ ω in s, f ω ∂μ‖ := hinner_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- Whole-space conical integral lower bound on a measure space `(Ω, μ)`. -/
theorem mul_integral_norm_le_norm_integral_univ_of_angle_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} (hf : Integrable f μ) (hne : ∀ ω, f ω ≠ 0) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 2 * Real.pi / 3)
    (hangle : ∀ ω₁ ω₂, angle (f ω₁) (f ω₂) ≤ θ) :
    Real.cos (θ / 2) * ∫ ω, ‖f ω‖ ∂μ ≤ ‖∫ ω, f ω ∂μ‖ := by
  simpa using mul_integral_norm_le_norm_integral_of_angle_le (s := Set.univ) hf.integrableOn
    (fun ω _ ↦ hne ω) hθ₀ hθ₁ (fun ω₁ _ ω₂ _ ↦ hangle ω₁ ω₂)

/-- Positivity of the integral norm under the conical angle condition whenever `0 < μ s`. -/
theorem norm_integral_pos_of_angle_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set Ω} {f : Ω → ℂ} (hs_pos : 0 < μ s) (hf : IntegrableOn f s μ)
    (hne : ∀ ω ∈ s, f ω ≠ 0) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 2 * Real.pi / 3)
    (hangle : ∀ ω₁ ∈ s, ∀ ω₂ ∈ s, angle (f ω₁) (f ω₂) ≤ θ) :
    0 < ‖∫ ω in s, f ω ∂μ‖ := by
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnorm_nonneg : 0 ≤ ∫ ω in s, ‖f ω‖ ∂μ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hnorm_pos : 0 < ∫ ω in s, ‖f ω‖ ∂μ := by
    refine lt_of_le_of_ne hnorm_nonneg (fun hzero ↦ ?_)
    have hae : (fun ω ↦ ‖f ω‖) =ᵐ[μ.restrict s] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        hf.norm).mp hzero.symm
    have hnull : (μ.restrict s) {ω | f ω ≠ 0} = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae
      simpa [norm_eq_zero] using hae
    have hsub : s ⊆ {ω | f ω ≠ 0} := fun ω hω ↦ hne ω hω
    have hs0 : μ s = 0 := by
      have hle := measure_mono hsub (μ := μ.restrict s)
      rw [Measure.restrict_apply_self, hnull] at hle
      exact le_antisymm hle bot_le
    exact hs_pos.ne' hs0
  have hbound := mul_integral_norm_le_norm_integral_of_angle_le hf hne hθ₀ hθ₁ hangle
  exact lt_of_lt_of_le (mul_pos hcos_pos hnorm_pos) hbound

/-- On a probability space, an integrable nonzero function with pairwise angles at most
`θ < 2π / 3` has nonzero expectation. -/
theorem integral_univ_ne_zero_of_angle_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : Integrable f μ) (hne : ∀ ω, f ω ≠ 0) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 2 * Real.pi / 3)
    (hangle : ∀ ω₁ ω₂, angle (f ω₁) (f ω₂) ≤ θ) :
    ∫ ω, f ω ∂μ ≠ 0 := by
  have hpos : 0 < ‖∫ ω, f ω ∂μ‖ := by
    simpa using norm_integral_pos_of_angle_le (s := Set.univ) (μ := μ)
      (by simp [measure_univ]) hf.integrableOn (fun ω _ ↦ hne ω) hθ₀ hθ₁
      (fun ω₁ _ ω₂ _ ↦ hangle ω₁ ω₂)
  exact norm_pos_iff.mp hpos

end ConeIntegral

section Sharpness

/-- **Sharpness at `θ = 2π / 3`**: on the uniform `3`-point probability space, the cube roots of
unity pairwise subtend angles at most `2π / 3`, yet their integral vanishes while
`cos ((2π / 3) / 2) * ∫ ‖f‖ = 1 / 2 > 0`. -/
theorem exists_not_mul_integral_norm_le_of_angle_eq_two_pi_div_three :
    ∃ (μ : Measure (Fin 3)) (f : Fin 3 → ℂ),
      IsProbabilityMeasure μ ∧ Integrable f μ ∧ (∀ k, f k ≠ 0) ∧
      (∀ k₁ k₂, angle (f k₁) (f k₂) ≤ 2 * Real.pi / 3) ∧
      ‖∫ k, f k ∂μ‖ < Real.cos ((2 * Real.pi / 3) / 2) * ∫ k, ‖f k‖ ∂μ := by
  let μ : Measure (Fin 3) := (3 : ENNReal)⁻¹ • Measure.count
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_natCard,
      Nat.card_fin]
    norm_num [ENNReal.inv_mul_cancel]⟩
  let φ : Fin 3 → ℝ := ![0, 2 * Real.pi / 3, -(2 * Real.pi / 3)]
  let f : Fin 3 → ℂ := fun k ↦ Complex.exp ((φ k : ℂ) * Complex.I)
  have hang_pos : angle (Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) 1 ≤
      2 * Real.pi / 3 := by
    rw [Complex.angle_exp_one, (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, abs_of_pos (by positivity)]
  have hang_neg : angle (Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I)) 1 ≤
      2 * Real.pi / 3 := by
    rw [Complex.angle_exp_one, (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, abs_neg, abs_of_pos (by positivity)]
  have hang_cross : angle (Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I)) ≤ 2 * Real.pi / 3 := by
    have hexp : Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      have hper : Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
        have hadd : ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I =
            ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
        rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hper, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp]
    have hrot : angle (Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) * 1)
        (Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) =
        angle 1 (Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) :=
      Complex.angle_mul_left (Complex.exp_ne_zero _) 1 _
    rw [mul_one, angle_comm] at hrot
    rw [angle_comm, hrot]
    simpa [angle_comm] using hang_pos
  refine ⟨μ, f, hμ_prob, Integrable.of_finite, fun k ↦ Complex.exp_ne_zero _, ?_, ?_⟩
  · intro k₁ k₂
    fin_cases k₁ <;> fin_cases k₂
    · rw [angle_self (Complex.exp_ne_zero _)]; positivity
    · simpa [f, φ, angle_comm] using hang_pos
    · simpa [f, φ, angle_comm] using hang_neg
    · simpa [f, φ] using hang_pos
    · rw [angle_self (Complex.exp_ne_zero _)]; positivity
    · simpa [f, φ] using hang_cross
    · simpa [f, φ] using hang_neg
    · simpa [f, φ, angle_comm] using hang_cross
    · rw [angle_self (Complex.exp_ne_zero _)]; positivity
  · have hsum_f : ∑ k : Fin 3, f k = 0 := by
      rw [Fin.sum_univ_three]
      have h0 : f 0 = 1 := by simp [f, φ]
      have hcos : Real.cos (2 * Real.pi / 3) = -((1 : ℝ) / 2) := by
        have := Real.cos_pi_sub (Real.pi / 3)
        rw [show Real.pi - Real.pi / 3 = 2 * Real.pi / 3 by ring, Real.cos_pi_div_three] at this
        linarith
      have hexp_pos : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
          (Real.cos (2 * Real.pi / 3) : ℂ) + (Real.sin (2 * Real.pi / 3) : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hexp_neg : Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
          (Real.cos (2 * Real.pi / 3) : ℂ) - (Real.sin (2 * Real.pi / 3) : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have h1 : f 1 = (Real.cos (2 * Real.pi / 3) : ℂ) +
          (Real.sin (2 * Real.pi / 3) : ℂ) * Complex.I := by
        simpa [f, φ] using hexp_pos
      have h2 : f 2 = (Real.cos (2 * Real.pi / 3) : ℂ) -
          (Real.sin (2 * Real.pi / 3) : ℂ) * Complex.I := by
        simpa [f, φ] using hexp_neg
      rw [h0, h1, h2, hcos]
      push_cast
      ring
    have hint_f : ∫ k, f k ∂μ = 0 := by
      simp [μ, integral_smul_measure, integral_count, hsum_f]
    have hint_norm : ∫ k, ‖f k‖ ∂μ = 1 := by
      have hn : ∀ k : Fin 3, ‖f k‖ = 1 := fun k ↦ Complex.norm_exp_ofReal_mul_I (φ k)
      simp [hn]
    have hcos_val : Real.cos ((2 * Real.pi / 3) / 2) = (1 : ℝ) / 2 := by
      rw [show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    rw [hint_f, norm_zero, hint_norm, hcos_val, mul_one]
    norm_num

end Sharpness

end Complex
