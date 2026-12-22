module

public import PaperLib.Analysis.SpecialFunctions.FresnelTransition
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Normalized Fresnel Asymptotics, Cornu Non-Vanishing, and Chirped Sine Transforms

This module extends `PaperLib.Analysis.SpecialFunctions.FresnelTransition` with three families
of reusable results on the normalized Euler–Fresnel integrals `Real.fresnelC` and `Real.fresnelS`:

1. Explicit `O(z⁻³)` asymptotic remainder bounds for `Real.fresnelC` and `Real.fresnelS` on
   `(0, ∞)` and on `ℝ \ {0}` (via `Real.sign`), together with uniform `O(a⁻¹)` first-order tail
   estimates.
2. Strict non-vanishing of the Cornu spiral `(fresnelC z, fresnelS z)` relative to both asymptotic
   foci `(1 / 2, 1 / 2)` and `(-1 / 2, -1 / 2)` for every `z : ℝ` (including strict positivity of
   `Real.fresnelTransition` on `(0, ∞)`), plus local positivity and global sign-change witnesses
   for `1 + fresnelC z + fresnelS z`.
3. Oberhettinger's improper chirped Fourier-sine–Fresnel integrals evaluating
   `lim_{R → +∞} ∫ k in 0..R, sin (α * k ^ 2) * sin (β * k) / k` (for all `α, β : ℝ`) and
   `lim_{R → +∞} ∫ k in 0..R, cos (α * k ^ 2) * sin (β * k) / k` (for all `α ≠ 0` and `β : ℝ`)
   in closed form.

## Main declarations

* `Real.norm_intervalIntegral_exp_I_sq_le`, `Real.norm_fresnelCosTail_add_im_fresnelSinTail_le`,
  `Real.sqrt_sub_fresnelC_sq_add_sub_fresnelS_sq_le`:
  uniform `1 / a` and `2 / (π * z)` first-order Fresnel tail bounds.
* `Real.abs_fresnelC_sub_asymptotic_le`, `Real.abs_fresnelS_sub_asymptotic_le`,
  `Real.abs_fresnelC_sub_sign_asymptotic_le`, `Real.abs_fresnelS_sub_sign_asymptotic_le`:
  explicit `2 / (π ^ 2 * |z| ^ 3)` remainder bounds for normalized Fresnel asymptotics.
* `Real.im_exp_neg_I_sq_mul_fresnelTail_pos`,
  `Real.fresnelCosTail_sq_add_fresnelSinTail_sq_pos`, `Real.fresnelTransition_pos`,
  `Real.fresnelC_add_half_pos_of_nonneg`, `Real.fresnelS_add_half_pos_of_nonneg`,
  `Real.fresnelC_lt_half_of_nonpos`, `Real.fresnelS_lt_half_of_nonpos`,
  `Real.fresnelC_add_half_sq_add_fresnelS_add_half_sq_pos`,
  `Real.fresnelC_sub_half_sq_add_fresnelS_sub_half_sq_pos`:
  Cornu spiral non-vanishing relative to `(±1 / 2, ±1 / 2)` across all of `ℝ`.
* `Real.quarter_le_one_add_fresnelC_add_fresnelS`,
  `Real.one_add_fresnelC_add_fresnelS_neg_one_lt_zero`:
  local positivity of `1 + fresnelC z + fresnelS z` on `|z| ≤ 1 / 2` and sharpness at `z = -1`.
* `Real.fresnelCosTail_add_neg`, `Real.fresnelSinTail_add_neg`,
  `Real.tendsto_intervalIntegral_sin_sq_mul_sin_div_atTop`,
  `Real.tendsto_intervalIntegral_cos_sq_mul_sin_div_atTop`,
  `Real.not_tendsto_intervalIntegral_cos_zero_mul_sin_div_zero`:
  Oberhettinger's chirped Fourier-sine–Fresnel improper integrals and hypothesis sharpness.

## References

* Ken Yamamoto, *Exact solution of the propagation of ON-OFF signals by dispersive waves*,
  arXiv:2405.00271 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### First-Order Tail Bounds and Normalized Fresnel Asymptotics -/

private lemma hasDerivAt_exp_I_sq_div_two_I {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) ^ 2) / (2 * Complex.I * (t : ℂ)))
      (Complex.exp (Complex.I * (y : ℂ) ^ 2) -
        Complex.exp (Complex.I * (y : ℂ) ^ 2) / (2 * Complex.I * (y : ℂ) ^ 2)) y := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt (x := y)
  have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) ^ 2) (2 * Complex.I * (y : ℂ)) y := by
    refine ((hofReal.pow 2).const_mul Complex.I).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) ^ 2))
      (2 * Complex.I * (y : ℂ) * Complex.exp (Complex.I * (y : ℂ) ^ 2)) y :=
    harg.cexp.congr_deriv (by ring)
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * Complex.I * (t : ℂ)) (2 * Complex.I) y := by
    simpa using hofReal.const_mul (2 * Complex.I)
  refine (hexp.div hd (by simp [hyc, Complex.I_ne_zero])).congr_deriv ?_
  field_simp [hyc, Complex.I_ne_zero]

private lemma intervalIntegral_exp_I_sq_ibp₁ {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2) =
      Complex.exp (Complex.I * (b : ℂ) ^ 2) / (2 * Complex.I * (b : ℂ)) -
        Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ)) +
        ∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2) / (2 * Complex.I * (y : ℂ) ^ 2) := by
  have hpos : ∀ y ∈ uIcc a b, 0 < y := fun y hy ↦ by
    rw [uIcc_of_le hab] at hy; exact lt_of_lt_of_le ha hy.1
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2))
      volume a b := (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (Complex.I * (y : ℂ) ^ 2)).intervalIntegrable a b
  have hcont2 : ContinuousOn
      (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2) / (2 * Complex.I * (y : ℂ) ^ 2))
      (uIcc a b) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hpos y hy).ne'))
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2) / (2 * Complex.I * (y : ℂ) ^ 2))
      volume a b := hcont2.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy ↦ hasDerivAt_exp_I_sq_div_two_I (hpos y hy).ne') (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  linear_combination hftc

private lemma intervalIntegral_one_div_two_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in a..b, (1 / (2 * y ^ 2) : ℝ) = 1 / (2 * a) - 1 / (2 * b) := by
  have hpos : ∀ y ∈ uIcc a b, 0 < y := fun y hy ↦ by
    rw [uIcc_of_le hab] at hy; exact lt_of_lt_of_le ha hy.1
  have hcont : ContinuousOn (fun y : ℝ ↦ (1 / (2 * y ^ 2) : ℝ)) (uIcc a b) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun y hy ↦ by
      positivity [hpos y hy]
  have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ -(2 * t)⁻¹) (1 / (2 * y ^ 2)) y := by
    intro y hy
    have hy_ne : y ≠ 0 := (hpos y hy).ne'
    have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    refine ((hmul.inv (by positivity [hpos y hy])).neg).congr_deriv ?_
    field_simp [hy_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  ring

/-- Uniform first-order oscillatory bound: for all `0 < a ≤ b`,
`‖∫ y in a..b, exp (I * y ^ 2)‖ ≤ 1 / a`. -/
theorem norm_intervalIntegral_exp_I_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2)‖ ≤ 1 / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) ^ 2)‖ = 1 := fun t ↦ by
    rw [show Complex.I * (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hpos : ∀ y ∈ uIcc a b, 0 < y := fun y hy ↦ by
    rw [uIcc_of_le hab] at hy; exact lt_of_lt_of_le ha hy.1
  have hmaj_cont : ContinuousOn (fun y : ℝ ↦ (1 / (2 * y ^ 2) : ℝ)) (uIcc a b) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun y hy ↦ by positivity [hpos y hy]
  have hrem_le : ‖∫ y in a..b,
      Complex.exp (Complex.I * (y : ℂ) ^ 2) / (2 * Complex.I * (y : ℂ) ^ 2)‖ ≤
        1 / (2 * a) - 1 / (2 * b) := by
    rw [← intervalIntegral_one_div_two_sq ha hab]
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall fun y hy ↦ ?_) hmaj_cont.intervalIntegrable
    have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1.le
    rw [norm_div, hnorm_exp, norm_mul, norm_mul, norm_pow,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
      Complex.norm_I, mul_one, Complex.norm_of_nonneg hy_pos.le]
  have hnorm_pt : ∀ t : ℝ, 0 < t →
      ‖Complex.exp (Complex.I * (t : ℂ) ^ 2) / (2 * Complex.I * (t : ℂ))‖ = 1 / (2 * t) := by
    intro t ht
    rw [norm_div, hnorm_exp, norm_mul, norm_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
      Complex.norm_I, mul_one, Complex.norm_of_nonneg ht.le]
  rw [intervalIntegral_exp_I_sq_ibp₁ ha hab]
  calc
    ‖Complex.exp (Complex.I * (b : ℂ) ^ 2) / (2 * Complex.I * (b : ℂ)) -
        Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ)) +
        ∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2) / (2 * Complex.I * (y : ℂ) ^ 2)‖
        ≤ ‖Complex.exp (Complex.I * (b : ℂ) ^ 2) / (2 * Complex.I * (b : ℂ))‖ +
            ‖Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ))‖ +
            ‖∫ y in a..b,
              Complex.exp (Complex.I * (y : ℂ) ^ 2) / (2 * Complex.I * (y : ℂ) ^ 2)‖ := by
      refine (norm_add_le _ _).trans ?_
      gcongr
      exact norm_sub_le _ _
    _ ≤ 1 / (2 * b) + 1 / (2 * a) + (1 / (2 * a) - 1 / (2 * b)) := by
      rw [hnorm_pt b hb, hnorm_pt a ha]; gcongr
    _ = 1 / a := by ring

/-- First-order complex Fresnel tail bound: for every `0 < a`,
`‖fresnelCosTail a + I * fresnelSinTail a‖ ≤ 1 / a`. -/
theorem norm_fresnelCosTail_add_im_fresnelSinTail_le {a : ℝ} (ha : 0 < a) :
    ‖(fresnelCosTail a : ℂ) + Complex.I * (fresnelSinTail a : ℂ)‖ ≤ 1 / a :=
  le_of_tendsto (tendsto_intervalIntegral_exp_I_sq_atTop a).norm
    (eventually_ge_atTop a |>.mono fun _ hb ↦ norm_intervalIntegral_exp_I_sq_le ha hb)

/-- First-order normalized Fresnel tail bound: for every `0 < z`,
`√((1 / 2 - fresnelC z) ^ 2 + (1 / 2 - fresnelS z) ^ 2) ≤ 2 / (π * z)`. -/
theorem sqrt_sub_fresnelC_sq_add_sub_fresnelS_sq_le {z : ℝ} (hz : 0 < z) :
    √((1 / 2 - fresnelC z) ^ 2 + (1 / 2 - fresnelS z) ^ 2) ≤ 2 / (π * z) := by
  set a : ℝ := z * √(π / 2)
  have hpi2 : 0 < √(π / 2) := sqrt_pos.mpr (by positivity)
  have ha : 0 < a := mul_pos hz hpi2
  have haz : a * √(2 / π) = z := by
    dsimp only [a]
    rw [mul_assoc, ← sqrt_mul (by positivity),
      show π / 2 * (2 / π) = 1 by field_simp [pi_ne_zero], sqrt_one, mul_one]
  have hnorm : ‖(fresnelCosTail a : ℂ) + Complex.I * (fresnelSinTail a : ℂ)‖ =
      √(π / 2) * √((1 / 2 - fresnelC z) ^ 2 + (1 / 2 - fresnelS z) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [fresnelCosTail_def, fresnelSinTail_def, haz,
      show √(π / 2) * (1 / 2 - fresnelC z) * (√(π / 2) * (1 / 2 - fresnelC z)) +
          √(π / 2) * (1 / 2 - fresnelS z) * (√(π / 2) * (1 / 2 - fresnelS z)) =
        (√(π / 2)) ^ 2 * ((1 / 2 - fresnelC z) ^ 2 + (1 / 2 - fresnelS z) ^ 2) by ring,
      sqrt_mul (by positivity), sqrt_sq hpi2.le]
  have hle := norm_fresnelCosTail_add_im_fresnelSinTail_le ha
  rw [hnorm] at hle
  rw [le_div_iff₀ (by positivity)]
  have hsq : √(π / 2) * √(π / 2) = π / 2 := mul_self_sqrt (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * a)
  have hrhs : 1 / a * (2 * a) = 2 := by field_simp [ha.ne']
  rw [hrhs] at hmul
  have hlhs : √(π / 2) * √((1 / 2 - fresnelC z) ^ 2 + (1 / 2 - fresnelS z) ^ 2) * (2 * a) =
      √((1 / 2 - fresnelC z) ^ 2 + (1 / 2 - fresnelS z) ^ 2) * (π * z) := by
    dsimp only [a]
    calc
      √(π / 2) * √((1 / 2 - fresnelC z) ^ 2 + (1 / 2 - fresnelS z) ^ 2) * (2 * (z * √(π / 2)))
          = √((1 / 2 - fresnelC z) ^ 2 + (1 / 2 - fresnelS z) ^ 2) *
              (2 * z * (√(π / 2) * √(π / 2))) := by ring
      _ = √((1 / 2 - fresnelC z) ^ 2 + (1 / 2 - fresnelS z) ^ 2) * (π * z) := by
          rw [hsq]; ring
  rwa [hlhs] at hmul

private lemma fresnel_norm_asymptotic_aux {z : ℝ} (hz : 0 < z) :
    (|fresnelC z - (1 / 2 + sin (π / 2 * z ^ 2) / (π * z))| ≤ 2 / (π ^ 2 * z ^ 3)) ∧
      (|fresnelS z - (1 / 2 - cos (π / 2 * z ^ 2) / (π * z))| ≤ 2 / (π ^ 2 * z ^ 3)) := by
  set a : ℝ := z * √(π / 2)
  have hpi2 : 0 < √(π / 2) := sqrt_pos.mpr (by positivity)
  have ha : 0 < a := mul_pos hz hpi2
  have hsq_s : √(π / 2) * √(π / 2) = π / 2 := mul_self_sqrt (by positivity)
  have haz : a * √(2 / π) = z := by
    dsimp only [a]
    rw [mul_assoc, ← sqrt_mul (by positivity),
      show π / 2 * (2 / π) = 1 by field_simp [pi_ne_zero], sqrt_one, mul_one]
  have ha_sq : a ^ 2 = π / 2 * z ^ 2 := by
    dsimp only [a]; rw [mul_pow, sq_sqrt (by positivity)]; ring
  have h2a_s : 2 * a * √(π / 2) = π * z := by
    dsimp only [a]
    calc 2 * (z * √(π / 2)) * √(π / 2) = 2 * z * (√(π / 2) * √(π / 2)) := by ring
      _ = π * z := by rw [hsq_s]; ring
  have h2a3_s : 2 * a ^ 3 * √(π / 2) = π ^ 2 / 2 * z ^ 3 := by
    dsimp only [a]
    calc 2 * (z * √(π / 2)) ^ 3 * √(π / 2)
        = 2 * z ^ 3 * ((√(π / 2) * √(π / 2)) * (√(π / 2) * √(π / 2))) := by ring
      _ = π ^ 2 / 2 * z ^ 3 := by rw [hsq_s]; ring
  have hexp_split : -Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ)) =
      ((-sin (π / 2 * z ^ 2) / (2 * a) : ℝ) : ℂ) +
        Complex.I * ((cos (π / 2 * z ^ 2) / (2 * a) : ℝ) : ℂ) := by
    have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [show Complex.I * (a : ℂ) ^ 2 = ((π / 2 * z ^ 2 : ℝ) : ℂ) * Complex.I by
      rw [← ha_sq]; push_cast; ring, Complex.exp_mul_I]
    push_cast
    field_simp [hac, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    ring
  set diff : ℂ := ((fresnelCosTail a : ℂ) + Complex.I * (fresnelSinTail a : ℂ)) -
    (-Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ)))
  have hdiff_le : ‖diff‖ ≤ 1 / (2 * a ^ 3) :=
    norm_fresnelCosTail_add_im_fresnelSinTail_sub_le ha
  have hre : diff.re = √(π / 2) * (1 / 2 - fresnelC z) + sin (π / 2 * z ^ 2) / (2 * a) := by
    dsimp only [diff]
    rw [hexp_split, fresnelCosTail_def, fresnelSinTail_def, haz]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero]
    ring
  have him : diff.im = √(π / 2) * (1 / 2 - fresnelS z) - cos (π / 2 * z ^ 2) / (2 * a) := by
    dsimp only [diff]
    rw [hexp_split, fresnelCosTail_def, fresnelSinTail_def, haz]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      zero_mul, Complex.I_im, one_mul, Complex.ofReal_re, zero_add]
  have hre_le : |diff.re| ≤ 1 / (2 * a ^ 3) := (Complex.abs_re_le_norm diff).trans hdiff_le
  have him_le : |diff.im| ≤ 1 / (2 * a ^ 3) := (Complex.abs_im_le_norm diff).trans hdiff_le
  refine ⟨?_, ?_⟩
  · have hid : √(π / 2) * (fresnelC z - (1 / 2 + sin (π / 2 * z ^ 2) / (π * z))) = -diff.re := by
      rw [hre, ← h2a_s,
        show √(π / 2) * (fresnelC z - (1 / 2 + sin (π / 2 * z ^ 2) / (2 * a * √(π / 2)))) =
          √(π / 2) * (fresnelC z - 1 / 2) -
            (√(π / 2) / √(π / 2)) * (sin (π / 2 * z ^ 2) / (2 * a)) by ring,
        div_self hpi2.ne', one_mul]
      ring
    have habs : √(π / 2) * |fresnelC z - (1 / 2 + sin (π / 2 * z ^ 2) / (π * z))| ≤
        1 / (2 * a ^ 3) := by
      rw [← abs_of_pos hpi2, ← abs_mul, hid, abs_neg]
      exact hre_le
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right habs (by positivity : 0 ≤ 2 * a ^ 3 * (2 * √(π / 2)))
    have hr : 1 / (2 * a ^ 3) * (2 * a ^ 3 * (2 * √(π / 2))) = 2 * √(π / 2) := by
      field_simp [ha.ne']
    rw [hr] at hm
    have hl : √(π / 2) * |fresnelC z - (1 / 2 + sin (π / 2 * z ^ 2) / (π * z))| *
          (2 * a ^ 3 * (2 * √(π / 2))) =
        √(π / 2) * (|fresnelC z - (1 / 2 + sin (π / 2 * z ^ 2) / (π * z))| *
          (π ^ 2 * z ^ 3)) := by
      calc
        √(π / 2) * |fresnelC z - (1 / 2 + sin (π / 2 * z ^ 2) / (π * z))| *
            (2 * a ^ 3 * (2 * √(π / 2)))
            = √(π / 2) * (|fresnelC z - (1 / 2 + sin (π / 2 * z ^ 2) / (π * z))| *
                (2 * (2 * a ^ 3 * √(π / 2)))) := by ring
        _ = √(π / 2) * (|fresnelC z - (1 / 2 + sin (π / 2 * z ^ 2) / (π * z))| *
              (π ^ 2 * z ^ 3)) := by rw [h2a3_s]; ring
    rw [hl, mul_comm (2 : ℝ) (√(π / 2))] at hm
    exact le_of_mul_le_mul_left hm hpi2
  · have hid : √(π / 2) * (fresnelS z - (1 / 2 - cos (π / 2 * z ^ 2) / (π * z))) = -diff.im := by
      rw [him, ← h2a_s,
        show √(π / 2) * (fresnelS z - (1 / 2 - cos (π / 2 * z ^ 2) / (2 * a * √(π / 2)))) =
          √(π / 2) * (fresnelS z - 1 / 2) +
            (√(π / 2) / √(π / 2)) * (cos (π / 2 * z ^ 2) / (2 * a)) by ring,
        div_self hpi2.ne', one_mul]
      ring
    have habs : √(π / 2) * |fresnelS z - (1 / 2 - cos (π / 2 * z ^ 2) / (π * z))| ≤
        1 / (2 * a ^ 3) := by
      rw [← abs_of_pos hpi2, ← abs_mul, hid, abs_neg]
      exact him_le
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right habs (by positivity : 0 ≤ 2 * a ^ 3 * (2 * √(π / 2)))
    have hr : 1 / (2 * a ^ 3) * (2 * a ^ 3 * (2 * √(π / 2))) = 2 * √(π / 2) := by
      field_simp [ha.ne']
    rw [hr] at hm
    have hl : √(π / 2) * |fresnelS z - (1 / 2 - cos (π / 2 * z ^ 2) / (π * z))| *
          (2 * a ^ 3 * (2 * √(π / 2))) =
        √(π / 2) * (|fresnelS z - (1 / 2 - cos (π / 2 * z ^ 2) / (π * z))| *
          (π ^ 2 * z ^ 3)) := by
      calc
        √(π / 2) * |fresnelS z - (1 / 2 - cos (π / 2 * z ^ 2) / (π * z))| *
            (2 * a ^ 3 * (2 * √(π / 2)))
            = √(π / 2) * (|fresnelS z - (1 / 2 - cos (π / 2 * z ^ 2) / (π * z))| *
                (2 * (2 * a ^ 3 * √(π / 2)))) := by ring
        _ = √(π / 2) * (|fresnelS z - (1 / 2 - cos (π / 2 * z ^ 2) / (π * z))| *
              (π ^ 2 * z ^ 3)) := by rw [h2a3_s]; ring
    rw [hl, mul_comm (2 : ℝ) (√(π / 2))] at hm
    exact le_of_mul_le_mul_left hm hpi2

/-- **Normalized Fresnel cosine asymptotic remainder bound**: for every `0 < z`,
`|fresnelC z - (1 / 2 + sin (π / 2 * z ^ 2) / (π * z))| ≤ 2 / (π ^ 2 * z ^ 3)`. -/
theorem abs_fresnelC_sub_asymptotic_le {z : ℝ} (hz : 0 < z) :
    |fresnelC z - (1 / 2 + sin (π / 2 * z ^ 2) / (π * z))| ≤ 2 / (π ^ 2 * z ^ 3) :=
  (fresnel_norm_asymptotic_aux hz).1

/-- **Normalized Fresnel sine asymptotic remainder bound**: for every `0 < z`,
`|fresnelS z - (1 / 2 - cos (π / 2 * z ^ 2) / (π * z))| ≤ 2 / (π ^ 2 * z ^ 3)`. -/
theorem abs_fresnelS_sub_asymptotic_le {z : ℝ} (hz : 0 < z) :
    |fresnelS z - (1 / 2 - cos (π / 2 * z ^ 2) / (π * z))| ≤ 2 / (π ^ 2 * z ^ 3) :=
  (fresnel_norm_asymptotic_aux hz).2

/-- Two-sided normalized Fresnel cosine asymptotic bound on `ℝ \ {0}`:
`|fresnelC z - (sign z / 2 + sin (π / 2 * z ^ 2) / (π * z))| ≤ 2 / (π ^ 2 * |z| ^ 3)`. -/
theorem abs_fresnelC_sub_sign_asymptotic_le {z : ℝ} (hz : z ≠ 0) :
    |fresnelC z - (Real.sign z / 2 + sin (π / 2 * z ^ 2) / (π * z))| ≤
      2 / (π ^ 2 * |z| ^ 3) := by
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · have hw : 0 < -z := neg_pos.mpr hz_neg
    have h := abs_fresnelC_sub_asymptotic_le hw
    rw [fresnelC_neg, neg_sq, mul_neg, div_neg] at h
    rw [abs_of_neg hz_neg, Real.sign_of_neg hz_neg]
    convert h using 1
    rw [← abs_neg]; congr 1; ring
  · rw [Real.sign_of_pos hz_pos, abs_of_pos hz_pos]
    exact abs_fresnelC_sub_asymptotic_le hz_pos

/-- Two-sided normalized Fresnel sine asymptotic bound on `ℝ \ {0}`:
`|fresnelS z - (sign z / 2 - cos (π / 2 * z ^ 2) / (π * z))| ≤ 2 / (π ^ 2 * |z| ^ 3)`. -/
theorem abs_fresnelS_sub_sign_asymptotic_le {z : ℝ} (hz : z ≠ 0) :
    |fresnelS z - (Real.sign z / 2 - cos (π / 2 * z ^ 2) / (π * z))| ≤
      2 / (π ^ 2 * |z| ^ 3) := by
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · have hw : 0 < -z := neg_pos.mpr hz_neg
    have h := abs_fresnelS_sub_asymptotic_le hw
    rw [fresnelS_neg, neg_sq, mul_neg, div_neg] at h
    rw [abs_of_neg hz_neg, Real.sign_of_neg hz_neg]
    convert h using 1
    rw [← abs_neg]; congr 1; ring
  · rw [Real.sign_of_pos hz_pos, abs_of_pos hz_pos]
    exact abs_fresnelS_sub_asymptotic_le hz_pos

/-! ### Cornu Spiral Non-Vanishing and Phase Denominator Bounds -/

private lemma im_exp_neg_I_sq_mul_div_two_I {a y : ℝ} (hy : y ≠ 0) (k : ℕ) :
    (Complex.exp (-Complex.I * (a : ℂ) ^ 2) *
      (Complex.exp (Complex.I * (y : ℂ) ^ 2) / (2 * Complex.I * (y : ℂ) ^ k))).im =
      -cos (y ^ 2 - a ^ 2) / (2 * y ^ k) := by
  have hyc : (y : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hy)
  have hexp : Complex.exp (-Complex.I * (a : ℂ) ^ 2) * Complex.exp (Complex.I * (y : ℂ) ^ 2) =
      ((cos (y ^ 2 - a ^ 2) : ℝ) : ℂ) + ((sin (y ^ 2 - a ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.exp_add,
      show -Complex.I * (a : ℂ) ^ 2 + Complex.I * (y : ℂ) ^ 2 =
        ((y ^ 2 - a ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hrew : Complex.exp (-Complex.I * (a : ℂ) ^ 2) *
        (Complex.exp (Complex.I * (y : ℂ) ^ 2) / (2 * Complex.I * (y : ℂ) ^ k)) =
      (((sin (y ^ 2 - a ^ 2) / (2 * y ^ k) : ℝ) : ℂ) +
        Complex.I * ((-cos (y ^ 2 - a ^ 2) / (2 * y ^ k) : ℝ) : ℂ)) := by
    rw [← mul_div_assoc, hexp, Complex.ofReal_div, Complex.ofReal_div]
    push_cast
    field_simp [hyc, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hrew]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_re, zero_add]

/-- Strict radial-normal positivity of the complex Fresnel tail for every `0 < a`:
`Im (exp (-I * a ^ 2) * (fresnelCosTail a + I * fresnelSinTail a)) > 0`. -/
theorem im_exp_neg_I_sq_mul_fresnelTail_pos {a : ℝ} (ha : 0 < a) :
    0 < (Complex.exp (-Complex.I * (a : ℂ) ^ 2) *
      ((fresnelCosTail a : ℂ) + Complex.I * (fresnelSinTail a : ℂ))).im := by
  set y₁ : ℝ := √(a ^ 2 + π / 3)
  set y₂ : ℝ := √(a ^ 2 + 2 * π / 3)
  have hy₁_sq : y₁ ^ 2 = a ^ 2 + π / 3 := sq_sqrt (by positivity)
  have hy₂_sq : y₂ ^ 2 = a ^ 2 + 2 * π / 3 := sq_sqrt (by positivity)
  have ha_lt_y₁ : a < y₁ := by
    rw [← sqrt_sq ha.le]; exact sqrt_lt_sqrt (sq_nonneg a) (by linarith [pi_pos])
  have hy₁_lt_y₂ : y₁ < y₂ := sqrt_lt_sqrt (by positivity) (by linarith [pi_pos])
  have hy₂_pos : 0 < y₂ := ha.trans (ha_lt_y₁.trans hy₁_lt_y₂)
  set c₀ : ℝ := (y₂ - y₁) / (4 * y₂ ^ 2)
  have hc₀_pos : 0 < c₀ := div_pos (sub_pos.mpr hy₁_lt_y₂) (by positivity)
  have hfinite : ∀ b : ℝ, y₂ ≤ b →
      c₀ ≤ (Complex.exp (-Complex.I * (a : ℂ) ^ 2) *
        (∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2))).im := by
    intro b hb
    have hab : a ≤ b := (ha_lt_y₁.trans hy₁_lt_y₂).le.trans hb
    have hb_pos : 0 < b := lt_of_lt_of_le hy₂_pos hb
    have hpos_ab : ∀ y ∈ uIcc a b, 0 < y := fun y hy ↦ by
      rw [uIcc_of_le hab] at hy; exact lt_of_lt_of_le ha hy.1
    rw [intervalIntegral_exp_I_sq_ibp₁ ha hab, mul_add, mul_sub,
      ← intervalIntegral.integral_const_mul]
    have hcont_c : ContinuousOn (fun y : ℝ ↦
        Complex.exp (-Complex.I * (a : ℂ) ^ 2) *
          (Complex.exp (Complex.I * (y : ℂ) ^ 2) / (2 * Complex.I * (y : ℂ) ^ 2))) (uIcc a b) :=
      ContinuousOn.mul continuousOn_const
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦
          mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
            (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hpos_ab y hy).ne')))
    have him_int : (∫ y in a..b, Complex.exp (-Complex.I * (a : ℂ) ^ 2) *
          (Complex.exp (Complex.I * (y : ℂ) ^ 2) / (2 * Complex.I * (y : ℂ) ^ 2))).im =
        ∫ y in a..b, -cos (y ^ 2 - a ^ 2) / (2 * y ^ 2) := by
      have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM
        (hcont_c.intervalIntegrable (μ := volume))
      simp only [Complex.imCLM_apply] at hcomm
      rw [← hcomm]
      exact intervalIntegral.integral_congr fun y hy ↦
        im_exp_neg_I_sq_mul_div_two_I (hpos_ab y hy).ne' 2
    simp only [Complex.add_im, Complex.sub_im]
    have him_b := im_exp_neg_I_sq_mul_div_two_I (a := a) hb_pos.ne' 1
    have him_a := im_exp_neg_I_sq_mul_div_two_I (a := a) ha.ne' 1
    simp only [pow_one, sub_self, cos_zero] at him_b him_a
    rw [him_b, him_a, him_int]
    have hcont_1 : ContinuousOn (fun y : ℝ ↦ (1 / (2 * y ^ 2) : ℝ)) (uIcc a b) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun y hy ↦ by positivity [hpos_ab y hy]
    have hcont_cos : ContinuousOn (fun y : ℝ ↦ -cos (y ^ 2 - a ^ 2) / (2 * y ^ 2)) (uIcc a b) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by positivity [hpos_ab y hy]
    have hcomb : -cos (b ^ 2 - a ^ 2) / (2 * b) - -1 / (2 * a) +
          (∫ y in a..b, -cos (y ^ 2 - a ^ 2) / (2 * y ^ 2)) =
        (1 - cos (b ^ 2 - a ^ 2)) / (2 * b) +
          ∫ y in a..b, (1 - cos (y ^ 2 - a ^ 2)) / (2 * y ^ 2) := by
      have h1 := intervalIntegral_one_div_two_sq ha hab
      have hadd := (intervalIntegral.integral_add (hcont_1.intervalIntegrable (μ := volume))
        (hcont_cos.intervalIntegrable (μ := volume))).symm
      have hfn : (fun y : ℝ ↦ 1 / (2 * y ^ 2) + -cos (y ^ 2 - a ^ 2) / (2 * y ^ 2)) =
          fun y : ℝ ↦ (1 - cos (y ^ 2 - a ^ 2)) / (2 * y ^ 2) := by
        funext y; ring
      rw [hfn] at hadd
      linear_combination -h1 + hadd
    rw [hcomb]
    set g : ℝ → ℝ := fun y ↦ (1 - cos (y ^ 2 - a ^ 2)) / (2 * y ^ 2)
    have hg_nonneg : ∀ y : ℝ, 0 ≤ g y := fun y ↦
      div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)
    have hg_cont : ∀ u v : ℝ, 0 < u → u ≤ v → ContinuousOn g (uIcc u v) := by
      intro u v hu huv
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_
      rw [uIcc_of_le huv] at hy
      have : 0 < y := lt_of_lt_of_le hu hy.1
      positivity
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont a y₁ ha ha_lt_y₁.le).intervalIntegrable (μ := volume))
      ((hg_cont y₁ b (ha.trans ha_lt_y₁) (hy₁_lt_y₂.le.trans hb)).intervalIntegrable
        (μ := volume))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont y₁ y₂ (ha.trans ha_lt_y₁) hy₁_lt_y₂.le).intervalIntegrable (μ := volume))
      ((hg_cont y₂ b hy₂_pos hb).intervalIntegrable (μ := volume))).symm
    have hnn1 : 0 ≤ ∫ y in a..y₁, g y :=
      intervalIntegral.integral_nonneg ha_lt_y₁.le fun y _ ↦ hg_nonneg y
    have hnn3 : 0 ≤ ∫ y in y₂..b, g y :=
      intervalIntegral.integral_nonneg hb fun y _ ↦ hg_nonneg y
    have hmid : c₀ ≤ ∫ y in y₁..y₂, g y := by
      have hlow : ∀ y ∈ Icc y₁ y₂, 1 / (4 * y₂ ^ 2) ≤ g y := by
        intro y hy
        have hy_pos : 0 < y := lt_of_lt_of_le (ha.trans ha_lt_y₁) hy.1
        have hsq1 : y₁ ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) hy.1
        have hsq2 : y ^ 2 ≤ y₂ ^ 2 := sq_le_sq' (by linarith) hy.2
        have hcos : cos (y ^ 2 - a ^ 2) ≤ 1 / 2 := by
          rw [← cos_pi_div_three]
          exact strictAntiOn_cos.antitoneOn
            ⟨by positivity, by linarith [pi_pos]⟩
            ⟨by linarith [hy₁_sq, pi_pos], by linarith [hy₂_sq, pi_pos]⟩
            (by linarith [hy₁_sq])
        calc
          1 / (4 * y₂ ^ 2) = (1 - 1 / 2) / (2 * y₂ ^ 2) := by ring
          _ ≤ (1 - cos (y ^ 2 - a ^ 2)) / (2 * y₂ ^ 2) := by gcongr
          _ ≤ (1 - cos (y ^ 2 - a ^ 2)) / (2 * y ^ 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
      calc
        c₀ = ∫ _ in y₁..y₂, (1 / (4 * y₂ ^ 2) : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [c₀]; ring
        _ ≤ ∫ y in y₁..y₂, g y :=
          intervalIntegral.integral_mono_on hy₁_lt_y₂.le intervalIntegrable_const
            (hg_cont y₁ y₂ (ha.trans ha_lt_y₁) hy₁_lt_y₂.le).intervalIntegrable hlow
    have hb_term : 0 ≤ (1 - cos (b ^ 2 - a ^ 2)) / (2 * b) :=
      div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)
    linarith [hsplit1, hsplit2]
  have hlim : Tendsto (fun b : ℝ ↦ (Complex.exp (-Complex.I * (a : ℂ) ^ 2) *
      (∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2))).im) atTop
      (𝓝 (Complex.exp (-Complex.I * (a : ℂ) ^ 2) *
        ((fresnelCosTail a : ℂ) + Complex.I * (fresnelSinTail a : ℂ))).im) :=
    (Complex.continuous_im.tendsto _).comp
      (tendsto_const_nhds.mul (tendsto_intervalIntegral_exp_I_sq_atTop a))
  exact hc₀_pos.trans_le (ge_of_tendsto hlim (eventually_ge_atTop y₂ |>.mono hfinite))

/-- The unnormalized Fresnel tail modulus `fresnelCosTail a ^ 2 + fresnelSinTail a ^ 2` is strictly
positive for every `0 < a`. -/
theorem fresnelCosTail_sq_add_fresnelSinTail_sq_pos {a : ℝ} (ha : 0 < a) :
    0 < fresnelCosTail a ^ 2 + fresnelSinTail a ^ 2 := by
  by_contra hle
  push Not at hle
  have hc2 : fresnelCosTail a ^ 2 = 0 := by
    linarith [sq_nonneg (fresnelCosTail a), sq_nonneg (fresnelSinTail a)]
  have hs2 : fresnelSinTail a ^ 2 = 0 := by
    linarith [sq_nonneg (fresnelCosTail a), sq_nonneg (fresnelSinTail a)]
  have hc0 : fresnelCosTail a = 0 := sq_eq_zero_iff.mp hc2
  have hs0 : fresnelSinTail a = 0 := sq_eq_zero_iff.mp hs2
  have hpos := im_exp_neg_I_sq_mul_fresnelTail_pos ha
  simp [hc0, hs0] at hpos

/-- The Kouyoumjian–Pathak Fresnel transition function is strictly positive on `(0, ∞)`. -/
theorem fresnelTransition_pos {x : ℝ} (hx : 0 < x) : 0 < fresnelTransition x := by
  rw [fresnelTransition_def]
  have hsx : 0 < √x := sqrt_pos.mpr hx
  exact mul_pos (mul_pos (by norm_num) hsx)
    (sqrt_pos.mpr (fresnelCosTail_sq_add_fresnelSinTail_sq_pos hsx))

/-- For every `0 ≤ z`, `0 < fresnelC z + 1 / 2`. -/
theorem fresnelC_add_half_pos_of_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 < fresnelC z + 1 / 2 := by
  rcases le_or_gt z 1 with hz1 | hz1
  · have hnn : 0 ≤ fresnelC z := by
      rw [fresnelC_def]
      refine intervalIntegral.integral_nonneg hz fun t ht ↦ cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have h0 : 0 ≤ π / 2 * t ^ 2 := by positivity
        linarith [pi_pos]
      · have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [pi_pos]
    linarith
  · have hbound := sqrt_sub_fresnelC_sq_add_sub_fresnelS_sq_le (zero_lt_one.trans hz1)
    have hsub : 1 / 2 - fresnelC z ≤ √((1 / 2 - fresnelC z) ^ 2 + (1 / 2 - fresnelS z) ^ 2) :=
      (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm ▸
        sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    have h2pi : 2 / (π * z) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [pi_gt_three]
    linarith

/-- For every `0 ≤ z`, `0 < fresnelS z + 1 / 2`. -/
theorem fresnelS_add_half_pos_of_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 < fresnelS z + 1 / 2 := by
  rcases le_or_gt z 1 with hz1 | hz1
  · have hnn : 0 ≤ fresnelS z := by
      rw [fresnelS_def]
      refine intervalIntegral.integral_nonneg hz fun t ht ↦ sin_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · positivity
      · have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [pi_pos]
    linarith
  · have hbound := sqrt_sub_fresnelC_sq_add_sub_fresnelS_sq_le (zero_lt_one.trans hz1)
    have hsub : 1 / 2 - fresnelS z ≤ √((1 / 2 - fresnelC z) ^ 2 + (1 / 2 - fresnelS z) ^ 2) :=
      (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm ▸
        sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
    have h2pi : 2 / (π * z) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [pi_gt_three]
    linarith

/-- For every `z ≤ 0`, `fresnelC z < 1 / 2`. -/
theorem fresnelC_lt_half_of_nonpos {z : ℝ} (hz : z ≤ 0) : fresnelC z < 1 / 2 := by
  have h := fresnelC_add_half_pos_of_nonneg (neg_nonneg.mpr hz)
  rw [fresnelC_neg] at h
  linarith

/-- For every `z ≤ 0`, `fresnelS z < 1 / 2`. -/
theorem fresnelS_lt_half_of_nonpos {z : ℝ} (hz : z ≤ 0) : fresnelS z < 1 / 2 := by
  have h := fresnelS_add_half_pos_of_nonneg (neg_nonneg.mpr hz)
  rw [fresnelS_neg] at h
  linarith

/-- The Cornu spiral never meets the upper-right focus `(1 / 2, 1 / 2)`:
`0 < (fresnelC z - 1 / 2) ^ 2 + (fresnelS z - 1 / 2) ^ 2` for every `z : ℝ`. -/
theorem fresnelC_sub_half_sq_add_fresnelS_sub_half_sq_pos (z : ℝ) :
    0 < (fresnelC z - 1 / 2) ^ 2 + (fresnelS z - 1 / 2) ^ 2 := by
  rcases le_or_gt z 0 with hz | hz
  · have hlt := fresnelC_lt_half_of_nonpos hz
    have hsq : 0 < (fresnelC z - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
    linarith [sq_nonneg (fresnelS z - 1 / 2)]
  · set a : ℝ := z * √(π / 2)
    have hpi2 : 0 < √(π / 2) := sqrt_pos.mpr (by positivity)
    have ha : 0 < a := mul_pos hz hpi2
    have haz : a * √(2 / π) = z := by
      dsimp only [a]
      rw [mul_assoc, ← sqrt_mul (by positivity),
        show π / 2 * (2 / π) = 1 by field_simp [pi_ne_zero], sqrt_one, mul_one]
    have hpos := fresnelCosTail_sq_add_fresnelSinTail_sq_pos ha
    rw [fresnelCosTail_def, fresnelSinTail_def, haz,
      show (√(π / 2) * (1 / 2 - fresnelC z)) ^ 2 + (√(π / 2) * (1 / 2 - fresnelS z)) ^ 2 =
        π / 2 * ((fresnelC z - 1 / 2) ^ 2 + (fresnelS z - 1 / 2) ^ 2) by
        rw [mul_pow, mul_pow, sq_sqrt (by positivity)]; ring] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)

/-- The Cornu spiral never meets the lower-left focus `(-1 / 2, -1 / 2)`:
`0 < (fresnelC z + 1 / 2) ^ 2 + (fresnelS z + 1 / 2) ^ 2` for every `z : ℝ`. -/
theorem fresnelC_add_half_sq_add_fresnelS_add_half_sq_pos (z : ℝ) :
    0 < (fresnelC z + 1 / 2) ^ 2 + (fresnelS z + 1 / 2) ^ 2 := by
  have h := fresnelC_sub_half_sq_add_fresnelS_sub_half_sq_pos (-z)
  rw [fresnelC_neg, fresnelS_neg] at h
  convert h using 1
  ring

/-- Near the group-velocity front (`|z| ≤ 1 / 2`), the phase denominator
`1 + fresnelC z + fresnelS z` is bounded below by `1 / 4 > 0`. -/
theorem quarter_le_one_add_fresnelC_add_fresnelS {z : ℝ} (hz : |z| ≤ 1 / 2) :
    1 / 4 ≤ 1 + fresnelC z + fresnelS z := by
  have hw_nn : 0 ≤ |z| := abs_nonneg z
  have hC_abs : |fresnelC z| ≤ 1 / 2 := by
    have hC_eq : |fresnelC z| = |fresnelC (|z|)| := by
      rcases le_total 0 z with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, fresnelC_neg, abs_neg]
    rw [hC_eq, fresnelC_def]
    calc
      |∫ t in (0 : ℝ)..|z|, cos (π / 2 * t ^ 2)|
          ≤ ∫ _ in (0 : ℝ)..|z|, (1 : ℝ) :=
        intervalIntegral.abs_integral_le_integral_abs hw_nn |>.trans
          (intervalIntegral.integral_mono_on hw_nn
            ((by fun_prop : Continuous fun t : ℝ ↦ |cos (π / 2 * t ^ 2)|).intervalIntegrable _ _)
            intervalIntegrable_const fun t _ ↦ abs_cos_le_one _)
      _ = |z| := by simp
      _ ≤ 1 / 2 := hz
  have hS_abs : |fresnelS z| ≤ 1 / 4 := by
    have hS_eq : |fresnelS z| = |fresnelS (|z|)| := by
      rcases le_total 0 z with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, fresnelS_neg, abs_neg]
    rw [hS_eq, fresnelS_def]
    calc
      |∫ t in (0 : ℝ)..|z|, sin (π / 2 * t ^ 2)|
          ≤ ∫ _ in (0 : ℝ)..|z|, (1 / 2 : ℝ) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hw_nn).trans
          (intervalIntegral.integral_mono_on hw_nn
            ((by fun_prop : Continuous fun t : ℝ ↦ |sin (π / 2 * t ^ 2)|).intervalIntegrable _ _)
            intervalIntegrable_const fun t ht ↦ ?_)
        have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2, hz]
        refine abs_sin_le_abs.trans ?_
        rw [abs_of_nonneg (by positivity)]
        nlinarith [pi_lt_four]
      _ = |z| / 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 1 / 4 := by linarith
  linarith [(abs_le.mp hC_abs).1, (abs_le.mp hS_abs).1]

/-- Sharpness of the local restriction on `1 + fresnelC z + fresnelS z`: at `z = -1`,
`1 + fresnelC (-1) + fresnelS (-1) < 0`. -/
theorem one_add_fresnelC_add_fresnelS_neg_one_lt_zero :
    1 + fresnelC (-1) + fresnelS (-1) < 0 := by
  rw [fresnelC_neg, fresnelS_neg]
  have hcos_lower : ∀ θ : ℝ, 1 - θ ^ 2 / 2 ≤ cos θ := by
    intro θ
    rw [show cos θ = 1 - 2 * sin (θ / 2) ^ 2 by
      have hc := cos_two_mul (θ / 2)
      have hs := sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc
      linarith]
    have hs : |sin (θ / 2)| ≤ |θ / 2| := abs_sin_le_abs
    have hsq : sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := sq_le_sq.mpr hs
    linarith
  have hsin_lower : ∀ θ : ℝ, 0 ≤ θ → θ - θ ^ 3 / 6 ≤ sin θ := by
    intro θ hθ
    let f : ℝ → ℝ := fun u ↦ sin u - (u - u ^ 3 / 6)
    have hf0 : f 0 = 0 := by simp [f]
    have hfd : ∀ u : ℝ, HasDerivAt f (cos u - (1 - u ^ 2 / 2)) u := fun u ↦ by
      dsimp only [f]
      refine (hasDerivAt_sin u).sub ?_
      refine ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv ?_
      ring
    have hmono : Monotone f := monotone_of_deriv_nonneg
      (fun u ↦ (hfd u).differentiableAt) fun u ↦ by
        rw [(hfd u).deriv]; linarith [hcos_lower u]
    have := hmono hθ
    rw [hf0] at this
    dsimp only [f] at this
    linarith
  have hC1 : 1 - π ^ 2 / 40 ≤ fresnelC 1 := by
    rw [fresnelC_def]
    have hp : ∫ t in (0 : ℝ)..1, (1 - π ^ 2 / 8 * t ^ 4) = 1 - π ^ 2 / 40 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s - π ^ 2 / 40 * s ^ 5) (1 - π ^ 2 / 8 * t ^ 4) t := by
        intro t _
        refine ((hasDerivAt_id t).sub
          (((hasDerivAt_pow 5 t).const_mul (π ^ 2 / 40)))).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      ring
    rw [← hp]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ ↦ ?_
    have hc := hcos_lower (π / 2 * t ^ 2)
    linarith [show (π / 2 * t ^ 2) ^ 2 / 2 = π ^ 2 / 8 * t ^ 4 by ring]
  have hS1 : π / 6 - π ^ 3 / 336 ≤ fresnelS 1 := by
    rw [fresnelS_def]
    have hp : ∫ t in (0 : ℝ)..1, (π / 2 * t ^ 2 - π ^ 3 / 48 * t ^ 6) =
        π / 6 - π ^ 3 / 336 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ π / 6 * s ^ 3 - π ^ 3 / 336 * s ^ 7)
            (π / 2 * t ^ 2 - π ^ 3 / 48 * t ^ 6) t := by
        intro t _
        refine (((hasDerivAt_pow 3 t).const_mul (π / 6)).sub
          (((hasDerivAt_pow 7 t).const_mul (π ^ 3 / 336)))).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      ring
    rw [← hp]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ ↦ ?_
    have hs := hsin_lower (π / 2 * t ^ 2) (by positivity)
    linarith [show (π / 2 * t ^ 2) ^ 3 / 6 = π ^ 3 / 48 * t ^ 6 by ring]
  have hpi_lo : (3.14 : ℝ) < π := pi_gt_d2
  have hpi_hi : π < (3.15 : ℝ) := pi_lt_d2
  have hpi2 : π ^ 2 < 3.15 ^ 2 := sq_lt_sq' (by linarith) hpi_hi
  have hpi3 : π ^ 3 < 3.15 ^ 3 := pow_lt_pow_left₀ hpi_hi pi_pos.le (by norm_num)
  linarith

/-! ### Oberhettinger's Chirped Fourier-Sine–Fresnel Integrals -/

/-- Symmetric Fresnel cosine tail sum: `fresnelCosTail a + fresnelCosTail (-a) = √(π / 2)`. -/
@[simp, grind =]
theorem fresnelCosTail_add_neg (a : ℝ) :
    fresnelCosTail a + fresnelCosTail (-a) = √(π / 2) := by
  rw [fresnelCosTail_def, fresnelCosTail_def, neg_mul, fresnelC_neg]
  ring

/-- Symmetric Fresnel sine tail sum: `fresnelSinTail a + fresnelSinTail (-a) = √(π / 2)`. -/
@[simp, grind =]
theorem fresnelSinTail_add_neg (a : ℝ) :
    fresnelSinTail a + fresnelSinTail (-a) = √(π / 2) := by
  rw [fresnelSinTail_def, fresnelSinTail_def, neg_mul, fresnelS_neg]
  ring

private lemma intervalIntegral_exp_I_sq_eq_tail_sub (a B : ℝ) :
    ∫ s in a..B, Complex.exp (Complex.I * (s : ℂ) ^ 2) =
      ((fresnelCosTail a : ℂ) + Complex.I * (fresnelSinTail a : ℂ)) -
        ((fresnelCosTail B : ℂ) + Complex.I * (fresnelSinTail B : ℂ)) := by
  have hpt : ∀ s : ℝ, Complex.exp (Complex.I * (s : ℂ) ^ 2) =
      ((cos (s ^ 2) : ℝ) : ℂ) + Complex.I * ((sin (s ^ 2) : ℝ) : ℂ) := fun s ↦ by
    rw [show Complex.I * (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s : ℝ ↦ ((cos (s ^ 2) : ℝ) : ℂ)).intervalIntegrable a B)
      ((by fun_prop : Continuous fun s : ℝ ↦
        Complex.I * ((sin (s ^ 2) : ℝ) : ℂ)).intervalIntegrable a B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral_cos_sq_eq, intervalIntegral_sin_sq_eq,
    fresnelCosTail_def, fresnelCosTail_def, fresnelSinTail_def, fresnelSinTail_def]
  push_cast
  ring

private lemma inner_chirp_cos_integral {α : ℝ} (hα : 0 < α) (R y : ℝ) :
    ∫ k in (0 : ℝ)..R, Complex.exp (Complex.I * ((α * k ^ 2 : ℝ) : ℂ)) * ((cos (k * y) : ℝ) : ℂ) =
      Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)) / (2 * (√α : ℂ)) *
        (((√(π / 2) : ℝ) : ℂ) * (1 + Complex.I) -
          (((fresnelCosTail (√α * R + y / (2 * √α)) : ℂ) +
              Complex.I * (fresnelSinTail (√α * R + y / (2 * √α)) : ℂ)) +
            ((fresnelCosTail (√α * R - y / (2 * √α)) : ℂ) +
              Complex.I * (fresnelSinTail (√α * R - y / (2 * √α)) : ℂ)))) := by
  have hsα : 0 < √α := sqrt_pos.mpr hα
  have hsα_ne : √α ≠ 0 := hsα.ne'
  have hsα_sq : √α ^ 2 = α := sq_sqrt hα.le
  set a : ℝ := y / (2 * √α)
  have hshift : ∀ c : ℝ,
      ∫ k in (0 : ℝ)..R, Complex.exp (Complex.I * (((√α * k + c) ^ 2 : ℝ) : ℂ)) =
        (1 / (√α : ℂ)) *
          ∫ s in c..(√α * R + c), Complex.exp (Complex.I * (s : ℂ) ^ 2) := by
    intro c
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) ^ 2)) hsα_ne c (a := 0) (b := R)
    simp only [mul_zero, zero_add, Complex.real_smul, Complex.ofReal_inv] at hcomp
    rw [one_div, ← hcomp]
    refine intervalIntegral.integral_congr fun k _ ↦ ?_
    push_cast; rfl
  have hpt : ∀ k : ℝ,
      Complex.exp (Complex.I * ((α * k ^ 2 : ℝ) : ℂ)) * ((cos (k * y) : ℝ) : ℂ) =
        Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)) / 2 *
          (Complex.exp (Complex.I * (((√α * k + a) ^ 2 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * (((√α * k + (-a)) ^ 2 : ℝ) : ℂ))) := by
    intro k
    have hcos : ((cos (k * y) : ℝ) : ℂ) =
        (Complex.exp (Complex.I * ((k * y : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((k * y : ℝ) : ℂ))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos,
        show ((k * y : ℝ) : ℂ) * Complex.I = Complex.I * ((k * y : ℝ) : ℂ) by ring,
        show -((k * y : ℝ) : ℂ) * Complex.I = -Complex.I * ((k * y : ℝ) : ℂ) by ring]
    have hsq1 : (√α * k + a) ^ 2 - y ^ 2 / (4 * α) = α * k ^ 2 + k * y := by
      dsimp only [a]
      rw [add_sq, mul_pow, div_pow, mul_pow, hsα_sq,
        show 2 ^ 2 * α = 4 * α by ring]
      field_simp [hsα_ne, hα.ne']
      ring
    have hsq2 : (√α * k + (-a)) ^ 2 - y ^ 2 / (4 * α) = α * k ^ 2 - k * y := by
      dsimp only [a]
      rw [show √α * k + -(y / (2 * √α)) = √α * k - y / (2 * √α) by ring,
        sub_sq, mul_pow, div_pow, mul_pow, hsα_sq,
        show 2 ^ 2 * α = 4 * α by ring]
      field_simp [hsα_ne, hα.ne']
      ring
    have he1 : -Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ) +
        Complex.I * (((√α * k + a) ^ 2 : ℝ) : ℂ) =
        Complex.I * ((α * k ^ 2 : ℝ) : ℂ) + Complex.I * ((k * y : ℝ) : ℂ) := by
      rw [show -Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ) +
            Complex.I * (((√α * k + a) ^ 2 : ℝ) : ℂ) =
          Complex.I * ((((√α * k + a) ^ 2 - y ^ 2 / (4 * α) : ℝ)) : ℂ) by push_cast; ring, hsq1]
      push_cast; ring
    have he2 : -Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ) +
        Complex.I * (((√α * k + (-a)) ^ 2 : ℝ) : ℂ) =
        Complex.I * ((α * k ^ 2 : ℝ) : ℂ) + -Complex.I * ((k * y : ℝ) : ℂ) := by
      rw [show -Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ) +
            Complex.I * (((√α * k + (-a)) ^ 2 : ℝ) : ℂ) =
          Complex.I * ((((√α * k + (-a)) ^ 2 - y ^ 2 / (4 * α) : ℝ)) : ℂ) by push_cast; ring, hsq2]
      push_cast; ring
    calc
      Complex.exp (Complex.I * ((α * k ^ 2 : ℝ) : ℂ)) * ((cos (k * y) : ℝ) : ℂ)
          = (Complex.exp (Complex.I * ((α * k ^ 2 : ℝ) : ℂ) + Complex.I * ((k * y : ℝ) : ℂ)) +
              Complex.exp (Complex.I * ((α * k ^ 2 : ℝ) : ℂ) +
                -Complex.I * ((k * y : ℝ) : ℂ))) / 2 := by
            rw [hcos, mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
      _ = (Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ) +
              Complex.I * (((√α * k + a) ^ 2 : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ) +
              Complex.I * (((√α * k + (-a)) ^ 2 : ℝ) : ℂ))) / 2 := by
            rw [he1, he2]
      _ = Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)) / 2 *
            (Complex.exp (Complex.I * (((√α * k + a) ^ 2 : ℝ) : ℂ)) +
              Complex.exp (Complex.I * (((√α * k + (-a)) ^ 2 : ℝ) : ℂ))) := by
            rw [Complex.exp_add, Complex.exp_add]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun k : ℝ ↦
        Complex.exp (Complex.I * (((√α * k + a) ^ 2 : ℝ) : ℂ))).intervalIntegrable 0 R)
      ((by fun_prop : Continuous fun k : ℝ ↦
        Complex.exp (Complex.I * (((√α * k + (-a)) ^ 2 : ℝ) : ℂ))).intervalIntegrable 0 R),
    hshift a, hshift (-a), intervalIntegral_exp_I_sq_eq_tail_sub,
    intervalIntegral_exp_I_sq_eq_tail_sub]
  have hsymC : (fresnelCosTail a : ℂ) + (fresnelCosTail (-a) : ℂ) = ((√(π / 2) : ℝ) : ℂ) := by
    exact_mod_cast fresnelCosTail_add_neg a
  have hsymS : (fresnelSinTail a : ℂ) + (fresnelSinTail (-a) : ℂ) = ((√(π / 2) : ℝ) : ℂ) := by
    exact_mod_cast fresnelSinTail_add_neg a
  rw [show √α * R + -a = √α * R - a by ring]
  have hsα_c : (√α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsα_ne
  field_simp [hsα_c]
  linear_combination hsymC + Complex.I * hsymS

private lemma intervalIntegrable_exp_I_sq_mul_sin_div (c β a b : ℝ) :
    IntervalIntegrable
      (fun k : ℝ ↦ Complex.exp (Complex.I * ((c * k ^ 2 : ℝ) : ℂ)) * ((sin (β * k) / k : ℝ) : ℂ))
      volume a b := by
  have hm : Measurable fun k : ℝ ↦
      Complex.exp (Complex.I * ((c * k ^ 2 : ℝ) : ℂ)) * ((sin (β * k) / k : ℝ) : ℂ) := by
    fun_prop
  refine (intervalIntegrable_const (c := |β|)).mono_fun hm.aestronglyMeasurable
    (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [norm_mul, show Complex.I * ((c * k ^ 2 : ℝ) : ℂ) =
    ((c * k ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_abs]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr hk)]
    exact abs_sin_le_abs.trans_eq (abs_mul β k)

private lemma tendsto_oberhettinger_complex {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Tendsto
      (fun R : ℝ ↦ ∫ k in (0 : ℝ)..R,
        Complex.exp (Complex.I * ((α * k ^ 2 : ℝ) : ℂ)) * ((sin (β * k) / k : ℝ) : ℂ))
      atTop
      (𝓝 (((π / 2 * (fresnelC (β / √(2 * π * α)) + fresnelS (β / √(2 * π * α))) : ℝ) : ℂ) +
        Complex.I *
          ((π / 2 * (fresnelC (β / √(2 * π * α)) - fresnelS (β / √(2 * π * α))) : ℝ) : ℂ))) := by
  have hsα : 0 < √α := sqrt_pos.mpr hα
  set z : ℝ := β / √(2 * π * α)
  set L : ℂ := ((π / 2 * (fresnelC z + fresnelS z) : ℝ) : ℂ) +
    Complex.I * ((π / 2 * (fresnelC z - fresnelS z) : ℝ) : ℂ)
  set T : ℝ → ℂ := fun u ↦ (fresnelCosTail u : ℂ) + Complex.I * (fresnelSinTail u : ℂ)
  -- Step 1: evaluate the target finite integral over `y ∈ 0..β`
  have htarget : (((√(π / 2) : ℝ) : ℂ) * (1 + Complex.I) / (2 * (√α : ℂ))) *
      (∫ y in (0 : ℝ)..β, Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ))) = L := by
    have hscale_pos : 0 < √(2 * π * α) := sqrt_pos.mpr (by positivity)
    have hzh : z * √(2 * π * α) = β := div_mul_cancel₀ β hscale_pos.ne'
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun y : ℝ ↦ Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)))
      hscale_pos.ne' (a := 0) (b := z)
    simp only [zero_mul, hzh, Complex.real_smul, Complex.ofReal_inv] at hcomp
    have hscale_c : ((√(2 * π * α) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale_pos.ne'
    have hy_eq : ∫ y in (0 : ℝ)..β, Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)) =
        ((√(2 * π * α) : ℝ) : ℂ) * ∫ t in (0 : ℝ)..z,
          Complex.exp (-Complex.I * (((t * √(2 * π * α)) ^ 2 / (4 * α) : ℝ) : ℂ)) := by
      linear_combination -((√(2 * π * α) : ℝ) : ℂ) * hcomp +
        (∫ y in (0 : ℝ)..β, Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ))) *
          (inv_mul_cancel₀ hscale_c).symm
    have harg : ∀ t : ℝ, (t * √(2 * π * α)) ^ 2 / (4 * α) = π / 2 * t ^ 2 := fun t ↦ by
      rw [mul_pow, sq_sqrt (by positivity)]; field_simp [hα.ne']; ring
    have hint_t : ∫ t in (0 : ℝ)..z,
        Complex.exp (-Complex.I * (((t * √(2 * π * α)) ^ 2 / (4 * α) : ℝ) : ℂ)) =
        (fresnelC z : ℂ) - Complex.I * (fresnelS z : ℂ) := by
      have hpt : ∀ t : ℝ,
          Complex.exp (-Complex.I * (((t * √(2 * π * α)) ^ 2 / (4 * α) : ℝ) : ℂ)) =
            ((cos (π / 2 * t ^ 2) : ℝ) : ℂ) -
              Complex.I * ((sin (π / 2 * t ^ 2) : ℝ) : ℂ) := fun t ↦ by
        rw [harg t, show -Complex.I * ((π / 2 * t ^ 2 : ℝ) : ℂ) =
          ((-(π / 2 * t ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg,
          Complex.ofReal_neg]
        ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun t : ℝ ↦
            ((cos (π / 2 * t ^ 2) : ℝ) : ℂ)).intervalIntegrable 0 z)
          ((by fun_prop : Continuous fun t : ℝ ↦
            Complex.I * ((sin (π / 2 * t ^ 2) : ℝ) : ℂ)).intervalIntegrable 0 z),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_ofReal, ← fresnelC_def, ← fresnelS_def]
    have hprod : √(π / 2) * √(2 * π * α) / (2 * √α) = π / 2 := by
      rw [← sqrt_mul (by positivity),
        show π / 2 * (2 * π * α) = π ^ 2 * α by field_simp [pi_ne_zero],
        sqrt_mul (by positivity), sqrt_sq pi_pos.le]
      field_simp [hsα.ne']
    rw [hy_eq, hint_t]
    dsimp only [L]
    have hcoeff2 : (((√(π / 2) : ℝ) : ℂ) * (1 + Complex.I) / (2 * (√α : ℂ))) *
        ((√(2 * π * α) : ℝ) : ℂ) = ((π / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
      have hp_c : ((√(π / 2) : ℝ) : ℂ) * ((√(2 * π * α) : ℝ) : ℂ) / (2 * (√α : ℂ)) =
          ((π / 2 : ℝ) : ℂ) := by
        exact_mod_cast hprod
      calc
        (((√(π / 2) : ℝ) : ℂ) * (1 + Complex.I) / (2 * (√α : ℂ))) * ((√(2 * π * α) : ℝ) : ℂ)
            = (((√(π / 2) : ℝ) : ℂ) * ((√(2 * π * α) : ℝ) : ℂ) / (2 * (√α : ℂ))) *
                (1 + Complex.I) := by ring
        _ = ((π / 2 : ℝ) : ℂ) * (1 + Complex.I) := by rw [hp_c]
    rw [← mul_assoc, hcoeff2]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  -- Step 2: rewrite each truncated integral `I(R)` via Fubini + `inner_chirp_cos_integral`
  have hIR : ∀ R : ℝ,
      (∫ k in (0 : ℝ)..R,
        Complex.exp (Complex.I * ((α * k ^ 2 : ℝ) : ℂ)) * ((sin (β * k) / k : ℝ) : ℂ)) - L =
        -(1 / (2 * (√α : ℂ))) * ∫ y in (0 : ℝ)..β,
          Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)) *
            (T (√α * R + y / (2 * √α)) + T (√α * R - y / (2 * √α))) := by
    intro R
    have hae : ∀ᵐ k ∂volume, k ∈ uIoc (0 : ℝ) R →
        Complex.exp (Complex.I * ((α * k ^ 2 : ℝ) : ℂ)) * ((sin (β * k) / k : ℝ) : ℂ) =
          ∫ y in (0 : ℝ)..β,
            Complex.exp (Complex.I * ((α * k ^ 2 : ℝ) : ℂ)) * ((cos (k * y) : ℝ) : ℂ) := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with k hk _
      have hk0 : k ≠ 0 := by simpa using hk
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      have hd : ∀ y ∈ uIcc (0 : ℝ) β,
          HasDerivAt (fun u : ℝ ↦ sin (k * u) / k) (cos (k * y)) y := fun y _ ↦ by
        refine (((hasDerivAt_id y).const_mul k).sin.div_const k).congr_deriv ?_
        simp only [id_eq]
        field_simp [hk0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun y : ℝ ↦ cos (k * y)).intervalIntegrable 0 β)]
      simp [mul_comm k β]
    let F : ℝ → ℝ → ℂ := fun k y ↦
      Complex.exp (Complex.I * ((α * k ^ 2 : ℝ) : ℂ)) * ((cos (k * y) : ℝ) : ℂ)
    have hF_int : IntegrableOn F.uncurry (uIoc (0 : ℝ) R ×ˢ uIoc (0 : ℝ) β) :=
      ((by fun_prop : Continuous F.uncurry).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    rw [intervalIntegral.integral_congr_ae hae,
      MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int]
    simp_rw [show ∀ y : ℝ, (∫ k in (0 : ℝ)..R, F k y) =
        Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)) / (2 * (√α : ℂ)) *
          (((√(π / 2) : ℝ) : ℂ) * (1 + Complex.I) -
            (T (√α * R + y / (2 * √α)) + T (√α * R - y / (2 * √α)))) from
        fun y ↦ inner_chirp_cos_integral hα R y]
    have hsplit_y : ∀ y : ℝ,
        Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)) / (2 * (√α : ℂ)) *
          (((√(π / 2) : ℝ) : ℂ) * (1 + Complex.I) -
            (T (√α * R + y / (2 * √α)) + T (√α * R - y / (2 * √α)))) =
          (((√(π / 2) : ℝ) : ℂ) * (1 + Complex.I) / (2 * (√α : ℂ))) *
            Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)) -
            (1 / (2 * (√α : ℂ))) *
              (Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)) *
                (T (√α * R + y / (2 * √α)) + T (√α * R - y / (2 * √α)))) := fun y ↦ by ring
    dsimp only [T] at hsplit_y ⊢
    simp_rw [hsplit_y]
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y : ℝ ↦
          (((√(π / 2) : ℝ) : ℂ) * (1 + Complex.I) / (2 * (√α : ℂ))) *
            Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ))).intervalIntegrable 0 β)
        ((by fun_prop : Continuous _).intervalIntegrable 0 β),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, htarget]
    ring
  -- Step 3: uniform `O(R⁻¹)` bound on the remainder integral
  rw [← tendsto_sub_nhds_zero_iff]
  set R₀ : ℝ := |β| / (2 * α) + 1 / √α
  have hmaj_zero : Tendsto
      (fun R : ℝ ↦ |β| / (√α * (√α * R - |β| / (2 * √α)))) atTop (𝓝 0) := by
    rcases eq_or_ne β 0 with rfl | hβ
    · simp
    · have hinner : Tendsto (fun R : ℝ ↦ √α * (√α * R - |β| / (2 * √α))) atTop atTop :=
        ((tendsto_id.const_mul_atTop hsα).atTop_add tendsto_const_nhds).const_mul_atTop hsα
      exact tendsto_const_nhds.div_atTop hinner
  refine squeeze_zero_norm' ?_ hmaj_zero
  filter_upwards [eventually_ge_atTop R₀] with R hR
  have hden_pos : 0 < √α * R - |β| / (2 * √α) := by
    have hmul := mul_le_mul_of_nonneg_left hR hsα.le
    dsimp only [R₀] at hmul
    have hrw : √α * (|β| / (2 * α) + 1 / √α) = |β| / (2 * √α) + 1 := by
      field_simp [hsα.ne', hα.ne']
      linear_combination |β| * sq_sqrt hα.le
    linarith
  rw [hIR R, norm_mul, norm_neg, norm_div, norm_one, norm_mul,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
    Complex.norm_of_nonneg hsα.le]
  have hpt_le : ∀ y ∈ uIoc (0 : ℝ) β,
      ‖Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)) *
          (T (√α * R + y / (2 * √α)) + T (√α * R - y / (2 * √α)))‖ ≤
        2 / (√α * R - |β| / (2 * √α)) := by
    intro y hy
    have hy_abs : |y| ≤ |β| := by
      rcases le_total 0 β with hβ0 | hβ0
      · rw [uIoc_of_le hβ0] at hy
        rw [abs_of_pos hy.1, abs_of_nonneg hβ0]; exact hy.2
      · rw [uIoc_of_ge hβ0] at hy
        rw [abs_of_nonpos hy.2, abs_of_nonpos hβ0]; linarith [hy.1]
    have h2sα_pos : 0 < 2 * √α := by positivity
    have ha_abs : |y / (2 * √α)| ≤ |β| / (2 * √α) := by
      rw [abs_div, abs_of_pos h2sα_pos]
      exact div_le_div_of_nonneg_right hy_abs h2sα_pos.le
    have hB1 : √α * R - |β| / (2 * √α) ≤ √α * R + y / (2 * √α) := by
      linarith [(abs_le.mp ha_abs).1]
    have hB2 : √α * R - |β| / (2 * √α) ≤ √α * R - y / (2 * √α) := by
      linarith [(abs_le.mp ha_abs).2]
    have hexp1 : ‖Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ) =
        ((-(y ^ 2 / (4 * α)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp1, one_mul]
    calc
      ‖T (√α * R + y / (2 * √α)) + T (√α * R - y / (2 * √α))‖
          ≤ ‖T (√α * R + y / (2 * √α))‖ + ‖T (√α * R - y / (2 * √α))‖ := norm_add_le _ _
      _ ≤ 1 / (√α * R + y / (2 * √α)) + 1 / (√α * R - y / (2 * √α)) :=
          add_le_add (norm_fresnelCosTail_add_im_fresnelSinTail_le (hden_pos.trans_le hB1))
            (norm_fresnelCosTail_add_im_fresnelSinTail_le (hden_pos.trans_le hB2))
      _ ≤ 1 / (√α * R - |β| / (2 * √α)) + 1 / (√α * R - |β| / (2 * √α)) :=
          add_le_add (one_div_le_one_div_of_le hden_pos hB1)
            (one_div_le_one_div_of_le hden_pos hB2)
      _ = 2 / (√α * R - |β| / (2 * √α)) := by ring
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
  rw [sub_zero] at hint_norm
  calc
    1 / (2 * √α) * ‖∫ y in (0 : ℝ)..β,
        Complex.exp (-Complex.I * ((y ^ 2 / (4 * α) : ℝ) : ℂ)) *
          (T (√α * R + y / (2 * √α)) + T (√α * R - y / (2 * √α)))‖
        ≤ 1 / (2 * √α) * (2 / (√α * R - |β| / (2 * √α)) * |β|) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = |β| / (√α * (√α * R - |β| / (2 * √α))) := by field_simp [hsα.ne', hden_pos.ne']

private lemma exp_I_mul_ofReal_im (x y : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ)) * (y : ℂ)).im = sin x * y := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]

private lemma exp_I_mul_ofReal_re (x y : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ)) * (y : ℂ)).re = cos x * y := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]

/-- **Oberhettinger's chirped sine-sine integral** (for all `α, β : ℝ`):
`lim_{R → +∞} ∫ k in 0..R, sin (α * k ^ 2) * sin (β * k) / k =
  π / 2 * sign α * (fresnelC (β / √(2 * π * |α|)) - fresnelS (β / √(2 * π * |α|)))`. -/
theorem tendsto_intervalIntegral_sin_sq_mul_sin_div_atTop (α β : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ k in (0 : ℝ)..R, sin (α * k ^ 2) * sin (β * k) / k) atTop
      (𝓝 (π / 2 * Real.sign α *
        (fresnelC (β / √(2 * π * |α|)) - fresnelS (β / √(2 * π * |α|))))) := by
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · have hpos : 0 < -α := neg_pos.mpr hα_neg
    have him := (Complex.continuous_im.tendsto _).comp (tendsto_oberhettinger_complex hpos β)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_re, zero_add] at him
    have hneg := him.neg
    rw [Real.sign_of_neg hα_neg, abs_of_neg hα_neg,
      show π / 2 * -1 * (fresnelC (β / √(2 * π * -α)) - fresnelS (β / √(2 * π * -α))) =
        -(π / 2 * (fresnelC (β / √(2 * π * -α)) - fresnelS (β / √(2 * π * -α)))) by ring]
    refine hneg.congr fun R ↦ ?_
    dsimp only [Function.comp_apply]
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM
      (intervalIntegrable_exp_I_sq_mul_sin_div (-α) β 0 R)
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun k _ ↦ ?_
    rw [exp_I_mul_ofReal_im, neg_mul, sin_neg]
    ring
  · simp [Real.sign_zero]
  · have him := (Complex.continuous_im.tendsto _).comp (tendsto_oberhettinger_complex hα_pos β)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_re, zero_add] at him
    rw [Real.sign_of_pos hα_pos, abs_of_pos hα_pos, mul_one]
    refine him.congr fun R ↦ ?_
    dsimp only [Function.comp_apply]
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM
      (intervalIntegrable_exp_I_sq_mul_sin_div α β 0 R)
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun k _ ↦ ?_
    rw [exp_I_mul_ofReal_im]
    ring

/-- **Oberhettinger's chirped cosine-sine integral** (for `α ≠ 0`, `β : ℝ`):
`lim_{R → +∞} ∫ k in 0..R, cos (α * k ^ 2) * sin (β * k) / k =
  π / 2 * (fresnelC (β / √(2 * π * |α|)) + fresnelS (β / √(2 * π * |α|)))`. -/
theorem tendsto_intervalIntegral_cos_sq_mul_sin_div_atTop {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ k in (0 : ℝ)..R, cos (α * k ^ 2) * sin (β * k) / k) atTop
      (𝓝 (π / 2 * (fresnelC (β / √(2 * π * |α|)) + fresnelS (β / √(2 * π * |α|))))) := by
  have habs_pos : 0 < |α| := abs_pos.mpr hα
  have hre := (Complex.continuous_re.tendsto _).comp (tendsto_oberhettinger_complex habs_pos β)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero] at hre
  refine hre.congr fun R ↦ ?_
  dsimp only [Function.comp_apply]
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
    (intervalIntegrable_exp_I_sq_mul_sin_div (|α|) β 0 R)
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun k _ ↦ ?_
  have hcos_abs : cos (|α| * k ^ 2) = cos (α * k ^ 2) := by
    rcases le_total 0 α with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, neg_mul, cos_neg]
  rw [exp_I_mul_ofReal_re, hcos_abs]
  ring

/-- Sharpness of `α ≠ 0` in `tendsto_intervalIntegral_cos_sq_mul_sin_div_atTop`: at `α = 0, β = 1`,
the integral converges to `π / 2 ≠ 0`, whereas the right-hand side evaluates to `0` under `/ 0 = 0`.
-/
theorem not_tendsto_intervalIntegral_cos_zero_mul_sin_div_zero :
    ¬ Tendsto (fun R : ℝ ↦ ∫ k in (0 : ℝ)..R, cos ((0 : ℝ) * k ^ 2) * sin ((1 : ℝ) * k) / k) atTop
      (𝓝 (π / 2 * (fresnelC ((1 : ℝ) / √(2 * π * |(0 : ℝ)|)) +
        fresnelS ((1 : ℝ) / √(2 * π * |(0 : ℝ)|))))) := by
  simp only [zero_mul, cos_zero, one_mul, abs_zero, mul_zero, sqrt_zero, div_zero, fresnelC_zero,
    fresnelS_zero, add_zero]
  intro h0
  have hpi := tendsto_nhds_unique h0 TauCeti.Contour.tendsto_integral_sin_div_atTop
  linarith [pi_pos]

end Real
