module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cotangent Kernel Identities, Jordan Bound, and Desingularized Mode Integral

This module establishes the trigonometric expansion of `sin(n y) cot(y / 2)`, Jordan's cotangent
bound `|cot(y / 2)| ≤ π / |y|` on `0 < |y| ≤ π`, the uniform bound
`‖(exp(-i n y) - 1) / tan(y / 2)‖ ≤ π |n|`, interval integrability on `[-π, π]`, and the exact
desingularized mode integral `(1 / (2π)) ∫_{-π}^π (exp(-i n y) - 1) / tan(y / 2) dy = -i sgn(n)`.

## Main declarations

* `Real.sin_mul_cot_half_eq_sum_cos`: trigonometric expansion
  `sin(n y) cot(y / 2) = 1 + 2 ∑_{k=1}^{n-1} cos(k y) + cos(n y)`.
* `Real.abs_cot_half_le`, `Real.norm_inv_tan_half_le`: Jordan cotangent bound
  `|cot(y / 2)| = |(tan(y / 2))⁻¹| ≤ π / |y|` for `0 < |y| ≤ π`.
* `CircleHilbert.norm_exp_neg_mul_sub_one_div_tan_half_le`,
  `CircleHilbert.intervalIntegrable_exp_neg_mul_sub_one_div_tan_half`,
  `CircleHilbert.intervalIntegral_exp_neg_mul_sub_one_div_tan_half`: uniform bound, integrability,
  and evaluation of the desingularized Fourier mode integral.

## References

* Yong Zhang, Fei Xu, Fengquan Li, *The singularities for a periodic transport equation*,
  arXiv:2108.11741 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology

namespace Real

private lemma inv_tan_eq_cot (y : ℝ) : (Real.tan y)⁻¹ = Real.cot y := by
  rw [Real.tan_eq_sin_div_cos, inv_div, Real.cot_eq_cos_div_sin]

/-- Trigonometric expansion of `sin(n y) cot(y / 2)` for `1 ≤ n` and `sin(y / 2) ≠ 0`:
`sin(n y) cot(y / 2) = 1 + 2 ∑_{k=1}^{n-1} cos(k y) + cos(n y)`. -/
theorem sin_mul_cot_half_eq_sum_cos {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : Real.sin (y / 2) ≠ 0) :
    Real.sin (n * y) * Real.cot (y / 2) =
      1 + 2 * (∑ k ∈ Finset.Ico 1 n, Real.cos (k * y)) + Real.cos (n * y) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hs : Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) := by
      simpa [mul_div_cancel₀ y (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (y / 2)
    have hc : Real.cos y = 2 * Real.cos (y / 2) ^ 2 - 1 := by
      simpa [mul_div_cancel₀ y (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (y / 2)
    rw [Nat.cast_one, one_mul, Finset.Ico_self, Finset.sum_empty, Real.cot_eq_cos_div_sin, hs, hc]
    field_simp [hy]
    ring
  | succ k hk ih =>
    have hstep : (Real.sin (((k + 1 : ℕ) : ℝ) * y) - Real.sin ((k : ℝ) * y)) * Real.cot (y / 2) =
        Real.cos ((k : ℝ) * y) + Real.cos (((k + 1 : ℕ) : ℝ) * y) := by
      set a : ℝ := ((k : ℝ) + 1 / 2) * y
      rw [show ((k + 1 : ℕ) : ℝ) * y = a + y / 2 by push_cast; simp only [a]; ring,
        show (k : ℝ) * y = a - y / 2 by simp only [a]; ring,
        Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.cot_eq_cos_div_sin]
      field_simp [hy]
      ring
    have hsum : ∑ m ∈ Finset.Ico 1 (k + 1), Real.cos ((m : ℝ) * y) =
        (∑ m ∈ Finset.Ico 1 k, Real.cos ((m : ℝ) * y)) + Real.cos ((k : ℝ) * y) :=
      Finset.sum_Ico_succ_top hk _
    have hadd : Real.sin (((k + 1 : ℕ) : ℝ) * y) * Real.cot (y / 2) =
        Real.sin ((k : ℝ) * y) * Real.cot (y / 2) +
          (Real.sin (((k + 1 : ℕ) : ℝ) * y) - Real.sin ((k : ℝ) * y)) * Real.cot (y / 2) := by
      ring
    rw [hadd, ih, hstep, hsum]
    ring

private lemma abs_sin_half_ge_div_pi {y : ℝ} (hy : |y| ≤ Real.pi) :
    |y| / Real.pi ≤ |Real.sin (y / 2)| := by
  have hnn (t : ℝ) (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) : t / Real.pi ≤ |Real.sin (t / 2)| := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    have h := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
    rwa [show 2 / Real.pi * (t / 2) = t / Real.pi by field_simp [Real.pi_pos.ne']] at h
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy ⊢
    exact hnn y hy0 hy
  · rw [abs_of_nonpos hy0] at hy ⊢
    simpa [neg_div, Real.sin_neg, abs_neg] using hnn (-y) (neg_nonneg.mpr hy0) hy

/-- Jordan cotangent bound: for `0 < |y| ≤ π`, `|cot(y / 2)| ≤ π / |y|`. -/
theorem abs_cot_half_le {y : ℝ} (hy0 : 0 < |y|) (hypi : |y| ≤ Real.pi) :
    |Real.cot (y / 2)| ≤ Real.pi / |y| := by
  rw [Real.cot_eq_cos_div_sin, abs_div]
  refine (div_le_div₀ zero_le_one (Real.abs_cos_le_one _)
    (div_pos hy0 Real.pi_pos) (abs_sin_half_ge_div_pi hypi)).trans_eq ?_
  field_simp [Real.pi_pos.ne', hy0.ne']

/-- Jordan bound for `(tan(y / 2))⁻¹`: for `0 < |y| ≤ π`, `|(tan(y / 2))⁻¹| ≤ π / |y|`. -/
theorem norm_inv_tan_half_le {y : ℝ} (hy0 : 0 < |y|) (hypi : |y| ≤ Real.pi) :
    |(Real.tan (y / 2))⁻¹| ≤ Real.pi / |y| := by
  rw [inv_tan_eq_cot]
  exact abs_cot_half_le hy0 hypi

end Real

namespace CircleHilbert

private lemma inv_tan_eq_cot (y : ℝ) : (Real.tan y)⁻¹ = Real.cot y := by
  rw [Real.tan_eq_sin_div_cos, inv_div, Real.cot_eq_cos_div_sin]

private lemma measurable_tan : Measurable Real.tan := by
  have h : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
  rw [h]
  exact Real.measurable_sin.div Real.measurable_cos

private lemma ae_ne_zero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 :=
  ae_iff.2 (by simp)

/-- Uniform bound on the desingularized mode kernel:
`‖(exp(-i n y) - 1) / tan(y / 2)‖ ≤ π |n|` for `0 < |y| ≤ π`. -/
theorem norm_exp_neg_mul_sub_one_div_tan_half_le (n : ℤ) {y : ℝ} (hy0 : 0 < |y|)
    (hypi : |y| ≤ Real.pi) :
    ‖(Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2)‖ ≤ Real.pi * |(n : ℝ)| := by
  have hexp : ‖Complex.exp (-Complex.I * n * y) - 1‖ ≤ |(n : ℝ)| * |y| := by
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(n : ℝ) * y)
    have harg : Complex.I * ((-(n : ℝ) * y : ℝ) : ℂ) = -Complex.I * n * y := by
      push_cast
      ring
    rw [harg] at h1
    simpa [Real.norm_eq_abs, abs_mul, abs_neg] using h1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, ← abs_inv]
  calc ‖Complex.exp (-Complex.I * n * y) - 1‖ * |(Real.tan (y / 2))⁻¹|
      ≤ (|(n : ℝ)| * |y|) * (Real.pi / |y|) :=
        mul_le_mul hexp (Real.norm_inv_tan_half_le hy0 hypi) (abs_nonneg _) (by positivity)
    _ = Real.pi * |(n : ℝ)| := by
        field_simp [hy0.ne']

/-- The desingularized Fourier mode kernel `y ↦ (exp(-i n y) - 1) / tan(y / 2)` is
interval-integrable on `[-π, π]` for every `n : ℤ`. -/
theorem intervalIntegrable_exp_neg_mul_sub_one_div_tan_half (n : ℤ) :
    IntervalIntegrable
      (fun y : ℝ ↦ (Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2))
      volume (-Real.pi) Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
  refine (integrableOn_const (C := Real.pi * |(n : ℝ)|)
    (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
  · have hmeas : Measurable
        (fun y : ℝ ↦ (Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2)) :=
      ((Complex.measurable_exp.comp ((measurable_const.mul measurable_id).comp
        Complex.continuous_ofReal.measurable)).sub measurable_const).div
        (Complex.continuous_ofReal.measurable.comp
          (measurable_tan.comp (measurable_id.div_const 2)))
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ae_ne_zero] with y hy hy0
    have hyabs : 0 < |y| := abs_pos.2 hy0
    have hypi : |y| ≤ Real.pi := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
    simpa [Real.norm_eq_abs] using norm_exp_neg_mul_sub_one_div_tan_half_le n hyabs hypi

private lemma integral_cos_nat_mul_neg_pi_pi {k : ℕ} (hk : 1 ≤ k) :
    ∫ y in -Real.pi..Real.pi, Real.cos (k * y) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [intervalIntegral.integral_comp_mul_left Real.cos hk0, integral_cos]
  simp [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi]

private lemma abs_sin_half_ge_div_pi {y : ℝ} (hy : |y| ≤ Real.pi) :
    |y| / Real.pi ≤ |Real.sin (y / 2)| := by
  have hnn (t : ℝ) (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) : t / Real.pi ≤ |Real.sin (t / 2)| := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    have h := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
    rwa [show 2 / Real.pi * (t / 2) = t / Real.pi by field_simp [Real.pi_pos.ne']] at h
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy ⊢
    exact hnn y hy0 hy
  · rw [abs_of_nonpos hy0] at hy ⊢
    simpa [neg_div, Real.sin_neg, abs_neg] using hnn (-y) (neg_nonneg.mpr hy0) hy

private lemma integral_sin_mul_cot_half_eq_two_pi {m : ℕ} (hm : 1 ≤ m) :
    ∫ y in -Real.pi..Real.pi, Real.sin (m * y) * Real.cot (y / 2) = 2 * Real.pi := by
  have hcongr : (fun y : ℝ ↦ Real.sin (m * y) * Real.cot (y / 2)) =ᵐ[volume.restrict
      (Set.uIoc (-Real.pi) Real.pi)]
      fun y : ℝ ↦ 1 + 2 * (∑ k ∈ Finset.Ico 1 m, Real.cos (k * y)) + Real.cos (m * y) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae ae_ne_zero] with y hy hy0
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hy
    have hyabs : 0 < |y| := abs_pos.2 hy0
    have hypi : |y| ≤ Real.pi := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
    have hsin : Real.sin (y / 2) ≠ 0 :=
      abs_pos.1 ((div_pos hyabs Real.pi_pos).trans_le (abs_sin_half_ge_div_pi hypi))
    exact Real.sin_mul_cot_half_eq_sum_cos hm hsin
  have hcos_int (k : ℕ) :
      IntervalIntegrable (fun y : ℝ ↦ Real.cos ((k : ℝ) * y)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun y : ℝ ↦ Real.cos ((k : ℝ) * y)).intervalIntegrable _ _
  have hsum_int : IntervalIntegrable
      (fun y : ℝ ↦ ∑ k ∈ Finset.Ico 1 m, Real.cos ((k : ℝ) * y)) volume (-Real.pi) Real.pi := by
    convert IntervalIntegrable.sum (Finset.Ico 1 m) fun k _ ↦ hcos_int k using 1
    ext y
    simp
  have hcos_m : IntervalIntegrable (fun y : ℝ ↦ Real.cos (m * y)) volume (-Real.pi) Real.pi :=
    hcos_int m
  rw [intervalIntegral.integral_congr_ae_restrict hcongr,
    intervalIntegral.integral_add (intervalIntegrable_const.add (hsum_int.const_mul 2)) hcos_m,
    intervalIntegral.integral_add intervalIntegrable_const (hsum_int.const_mul 2),
    intervalIntegral.integral_const, smul_eq_mul, mul_one,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ ↦ hcos_int k)]
  have hsum_zero : ∑ k ∈ Finset.Ico 1 m, ∫ y in -Real.pi..Real.pi, Real.cos (k * y) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ integral_cos_nat_mul_neg_pi_pi (Finset.mem_Ico.1 hk).1
  rw [hsum_zero, mul_zero, add_zero, integral_cos_nat_mul_neg_pi_pi hm, add_zero]
  ring

private lemma intervalIntegral_exp_neg_mul_sub_one_div_tan_half_nat {m : ℕ} (hm : 1 ≤ m) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ y in -Real.pi..Real.pi,
          (Complex.exp (-Complex.I * (m : ℤ) * y) - 1) / Real.tan (y / 2)) =
      -Complex.I := by
  let h : ℝ → ℂ := fun y ↦ (Complex.exp (-Complex.I * (m : ℤ) * y) - 1) / Real.tan (y / 2)
  have hint : IntervalIntegrable h volume (-Real.pi) Real.pi :=
    intervalIntegrable_exp_neg_mul_sub_one_div_tan_half (m : ℤ)
  have hexp (y : ℝ) : Complex.exp (-Complex.I * (m : ℤ) * y) - 1 =
      ((Real.cos (m * y) - 1 : ℝ) : ℂ) - Complex.I * (Real.sin (m * y) : ℂ) := by
    rw [show -Complex.I * ((m : ℤ) : ℂ) * (y : ℂ) = ((-(m * y : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg]
    ring
  have hre_eq (y : ℝ) :
      (h y).re = (Real.cos (m * y) - 1) * Real.cot (y / 2) := by
    simp only [h, hexp, div_eq_mul_inv, ← Complex.ofReal_inv, inv_tan_eq_cot, sub_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him_eq (y : ℝ) :
      (h y).im = -(Real.sin (m * y) * Real.cot (y / 2)) := by
    simp only [h, hexp, div_eq_mul_inv, ← Complex.ofReal_inv, inv_tan_eq_cot, sub_mul,
      Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hf1_zero : ∫ y in -Real.pi..Real.pi, (Real.cos (m * y) - 1) * Real.cot (y / 2) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (fun y : ℝ ↦ (Real.cos (m * y) - 1) * Real.cot (y / 2))
    simp only [neg_neg, mul_neg, Real.cos_neg, neg_div, Real.cot_eq_cos_div_sin, Real.sin_neg,
      div_neg, intervalIntegral.integral_neg] at hcomp
    simp_rw [Real.cot_eq_cos_div_sin]
    linarith
  have hInt_re : (∫ y in -Real.pi..Real.pi, h y).re = 0 := by
    have h1 := (intervalIntegral.intervalIntegral_re hint).symm
    simp only [RCLike.re_to_complex] at h1
    rw [h1, intervalIntegral.integral_congr fun y _ ↦ hre_eq y, hf1_zero]
  have hInt_im : (∫ y in -Real.pi..Real.pi, h y).im = -(2 * Real.pi) := by
    have h1 := (intervalIntegral.intervalIntegral_im hint).symm
    simp only [RCLike.im_to_complex] at h1
    rw [h1, intervalIntegral.integral_congr fun y _ ↦ him_eq y, intervalIntegral.integral_neg,
      integral_sin_mul_cot_half_eq_two_pi hm]
  have hInt : ∫ y in -Real.pi..Real.pi, h y = -Complex.I * (2 * Real.pi) :=
    Complex.ext (by simp [hInt_re]) (by simp [hInt_im])
  change (1 / (2 * Real.pi) : ℂ) * (∫ y in -Real.pi..Real.pi, h y) = -Complex.I
  rw [hInt]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp [h2pi]

/-- Exact desingularized mode integral on `[-π, π]`:
`(1 / (2π)) ∫_{-π}^π (exp(-i n y) - 1) / tan(y / 2) dy = -i sgn(n)` for every `n : ℤ`. -/
theorem intervalIntegral_exp_neg_mul_sub_one_div_tan_half (n : ℤ) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ y in -Real.pi..Real.pi,
          (Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2)) =
      -Complex.I * n.sign := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · lift -n to ℕ using (by omega) with m hm
    have hm1 : 1 ≤ m := by omega
    have hnm : n = -(m : ℤ) := by omega
    have hconj :
        (fun y : ℝ ↦ (Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2)) =
          fun y : ℝ ↦ starRingEnd ℂ
            ((Complex.exp (-Complex.I * (m : ℤ) * y) - 1) / Real.tan (y / 2)) := by
      ext y
      rw [hnm]
      simp only [map_div₀, map_sub, map_one, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        map_neg, Complex.conj_I, map_intCast, neg_neg, Int.cast_neg]
      congr 3
      ring
    have hint_conj :
        ∫ y in -Real.pi..Real.pi,
            (Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2) =
          starRingEnd ℂ (∫ y in -Real.pi..Real.pi,
            (Complex.exp (-Complex.I * (m : ℤ) * y) - 1) / Real.tan (y / 2)) := by
      rw [hconj]
      exact intervalIntegral.intervalIntegral_conj
    have hpos := congrArg (starRingEnd ℂ)
      (intervalIntegral_exp_neg_mul_sub_one_div_tan_half_nat hm1)
    rw [map_mul, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal, ← hint_conj,
      map_neg, Complex.conj_I] at hpos
    rw [hpos, Int.sign_eq_neg_one_of_neg hn]
    simp
  · simp
  · lift n to ℕ using hn.le with m hm
    have hm1 : 1 ≤ m := by omega
    rw [Int.sign_eq_one_of_pos hn]
    simpa using intervalIntegral_exp_neg_mul_sub_one_div_tan_half_nat hm1

end CircleHilbert
