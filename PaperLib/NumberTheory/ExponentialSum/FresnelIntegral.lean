module

public import PaperLib.Analysis.SpecialFunctions.FresnelTransition
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Fresnel Integrals and Asymptotic Error Bounds

This module evaluates and bounds finite-interval quadratic oscillatory integrals
`∫ u in a..b, Complex.exp (±Complex.I * Real.pi * u ^ 2)` in terms of `CircleMethod.stdExp (±1 / 8)`
and the unnormalized Fresnel tail functions `Real.fresnelCosTail` and `Real.fresnelSinTail` from
`PaperLib.Analysis.SpecialFunctions.FresnelTransition`.

## Main declarations

* `CircleMethod.stdExp_eighth`, `CircleMethod.stdExp_neg_eighth`,
  `CircleMethod.stdExp_half_sq`, `CircleMethod.stdExp_neg_half_sq`:
  explicit evaluations of `stdExp (±1 / 8)` and quadratic phase identities.
* `CircleMethod.intervalIntegral_cexp_pi_sq_eq`,
  `CircleMethod.intervalIntegral_cexp_neg_pi_sq_eq`,
  `CircleMethod.star_intervalIntegral_cexp_pi_sq`:
  change-of-variables formulas relating quadratic Fresnel integrals to `Real.fresnelCosTail` and
  `Real.fresnelSinTail`, plus complex conjugation symmetry.
* `CircleMethod.norm_integral_cexp_pi_sq_symm_sub_stdExp_le_of_pos`,
  `CircleMethod.norm_integral_cexp_pi_sq_symm_sub_stdExp_le`,
  `CircleMethod.norm_integral_cexp_neg_pi_sq_symm_sub_stdExp_le_of_pos`,
  `CircleMethod.norm_integral_cexp_neg_pi_sq_symm_sub_stdExp_le`:
  symmetric-interval asymptotic bounds `1 / (π * R) + 1 / (π ^ 2 * R ^ 3)` for `0 < R` and
  `2 / (π * R)` for `1 ≤ R`.
* `CircleMethod.norm_integral_cexp_pi_sq_Icc_sub_stdExp_le`,
  `CircleMethod.norm_integral_cexp_neg_pi_sq_Icc_sub_stdExp_le`:
  asymmetric-interval bounds around `0` in terms of `min (-a) b`.
* `CircleMethod.norm_integral_cexp_pi_sq_of_pos_le`,
  `CircleMethod.norm_integral_cexp_pi_sq_of_le_neg`,
  `CircleMethod.norm_integral_cexp_neg_pi_sq_of_pos_le`,
  `CircleMethod.norm_integral_cexp_neg_pi_sq_of_le_neg`,
  `CircleMethod.norm_integral_cexp_pi_sq_le`,
  `CircleMethod.norm_integral_cexp_neg_pi_sq_le`:
  off-zero tail bounds via integration by parts and uniform interval bounds.
* `CircleMethod.tendsto_integral_cexp_pi_sq_symm`,
  `CircleMethod.tendsto_integral_cexp_neg_pi_sq_symm`:
  improper-integral limits `stdExp (±1 / 8)`.

## References

* Joshua Stucky, *Certain floor function sums over powers*, arXiv:2208.05589 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace CircleMethod

/-! ### Explicit values of `stdExp (±1 / 8)` and quadratic-phase bridges -/

/-- Evaluation `stdExp (1 / 8) = √2 / 2 * (1 + I)`. -/
theorem stdExp_eighth :
    stdExp (1 / 8) = ((√2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  rw [stdExp_def]
  have harg : (2 * Real.pi * Complex.I * ((1 / 8 : ℝ) : ℂ)) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

/-- Evaluation `stdExp (-1 / 8) = √2 / 2 * (1 - I)`. -/
theorem stdExp_neg_eighth :
    stdExp (-1 / 8) = ((√2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
  have hneg : (-1 / 8 : ℝ) = -(1 / 8) := by ring
  rw [hneg, ← star_stdExp, stdExp_eighth]
  simp [mul_sub]
  ring

/-- Algebraic identity `(√(π / 2) / 2) * (1 + I) * (2 / √π) = stdExp (1 / 8)`. -/
theorem sqrt_pi_div_two_half_mul_one_add_I_mul_two_div_sqrt_pi :
    ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + Complex.I) *
        ((2 / Real.sqrt Real.pi : ℝ) : ℂ) =
      stdExp (1 / 8) := by
  rw [stdExp_eighth]
  have hreal : Real.sqrt (Real.pi / 2) / 2 * (2 / Real.sqrt Real.pi) = √2 / 2 := by
    have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h1 : Real.sqrt (Real.pi / 2) * Real.sqrt 2 = Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have h2 : Real.sqrt (Real.pi / 2) / Real.sqrt Real.pi = √2 / 2 := by
      field_simp [hsqrt_pi]
      calc 2 * Real.sqrt (Real.pi / 2)
          = Real.sqrt (Real.pi / 2) * (Real.sqrt 2 * Real.sqrt 2) := by
              rw [Real.mul_self_sqrt (by positivity)]; ring
        _ = Real.sqrt Real.pi * Real.sqrt 2 := by rw [← mul_assoc, h1]
    calc Real.sqrt (Real.pi / 2) / 2 * (2 / Real.sqrt Real.pi)
        = Real.sqrt (Real.pi / 2) / Real.sqrt Real.pi := by field_simp [hsqrt_pi]
      _ = √2 / 2 := h2
  calc ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + Complex.I) *
        ((2 / Real.sqrt Real.pi : ℝ) : ℂ)
      = ((Real.sqrt (Real.pi / 2) / 2 * (2 / Real.sqrt Real.pi) : ℝ) : ℂ) *
          (1 + Complex.I) := by
          push_cast; ring
    _ = ((√2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by rw [hreal]

/-- Algebraic identity `(√(π / 2) / 2) * (1 - I) * (2 / √π) = stdExp (-1 / 8)`. -/
theorem sqrt_pi_div_two_half_mul_one_sub_I_mul_two_div_sqrt_pi :
    ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 - Complex.I) *
        ((2 / Real.sqrt Real.pi : ℝ) : ℂ) =
      stdExp (-1 / 8) := by
  have h := congrArg star sqrt_pi_div_two_half_mul_one_add_I_mul_two_div_sqrt_pi
  have hneg : (-1 / 8 : ℝ) = -(1 / 8) := by ring
  rw [star_stdExp, ← hneg] at h
  simpa [Complex.star_def, sub_eq_add_neg] using h

/-- Value of `stdExp (1 / 8)` expressed via `Real.fresnelCosTail 0` and
`Real.fresnelSinTail 0`. -/
theorem stdExp_eighth_eq_fresnelTail_zero :
    stdExp (1 / 8) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) *
      ((Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ)) := by
  rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero,
    ← sqrt_pi_div_two_half_mul_one_add_I_mul_two_div_sqrt_pi]
  push_cast; ring

/-- Value of `stdExp (-1 / 8)` expressed via `Real.fresnelCosTail 0` and
`Real.fresnelSinTail 0`. -/
theorem stdExp_neg_eighth_eq_fresnelTail_zero :
    stdExp (-1 / 8) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) *
      ((Real.fresnelCosTail 0 : ℂ) - Complex.I * (Real.fresnelSinTail 0 : ℂ)) := by
  rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero,
    ← sqrt_pi_div_two_half_mul_one_sub_I_mul_two_div_sqrt_pi]
  push_cast; ring

/-- Bridge `stdExp (u ^ 2 / 2) = Complex.exp (Complex.I * Real.pi * u ^ 2)`. -/
theorem stdExp_half_sq (u : ℝ) :
    stdExp (u ^ 2 / 2) = Complex.exp (Complex.I * Real.pi * u ^ 2) := by
  rw [stdExp_def]; congr 1; push_cast; ring

/-- Bridge `stdExp (-(u ^ 2 / 2)) = Complex.exp (-Complex.I * Real.pi * u ^ 2)`. -/
theorem stdExp_neg_half_sq (u : ℝ) :
    stdExp (-(u ^ 2 / 2)) = Complex.exp (-Complex.I * Real.pi * u ^ 2) := by
  rw [stdExp_def]; congr 1; push_cast; ring

/-! ### Change-of-variables evaluation and conjugation symmetry -/

private lemma hasDerivAt_fresnelTail_scaled (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        -((Real.sqrt Real.pi : ℂ)⁻¹ *
          ((Real.fresnelCosTail (Real.sqrt Real.pi * t) : ℂ) +
            Complex.I * (Real.fresnelSinTail (Real.sqrt Real.pi * t) : ℂ))))
      (Complex.exp (Complex.I * Real.pi * u ^ 2)) u := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt Real.pi * t) (Real.sqrt Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (Real.sqrt Real.pi)
  have hc : HasDerivAt (fun t : ℝ ↦ Real.fresnelCosTail (Real.sqrt Real.pi * t))
      (-Real.cos ((Real.sqrt Real.pi * u) ^ 2) * Real.sqrt Real.pi) u :=
    (Real.hasDerivAt_fresnelCosTail _).comp u hlin
  have hs : HasDerivAt (fun t : ℝ ↦ Real.fresnelSinTail (Real.sqrt Real.pi * t))
      (-Real.sin ((Real.sqrt Real.pi * u) ^ 2) * Real.sqrt Real.pi) u :=
    (Real.hasDerivAt_fresnelSinTail _).comp u hlin
  have hcomb : HasDerivAt
      (fun t : ℝ ↦
        (Real.fresnelCosTail (Real.sqrt Real.pi * t) : ℂ) +
          Complex.I * (Real.fresnelSinTail (Real.sqrt Real.pi * t) : ℂ))
      (((-Real.cos ((Real.sqrt Real.pi * u) ^ 2) * Real.sqrt Real.pi : ℝ) : ℂ) +
        Complex.I * ((-Real.sin ((Real.sqrt Real.pi * u) ^ 2) * Real.sqrt Real.pi : ℝ) : ℂ))
      u :=
    hc.ofReal_comp.add (hs.ofReal_comp.const_mul Complex.I)
  refine ((hcomb.const_mul (Real.sqrt Real.pi : ℂ)⁻¹).neg).congr_deriv ?_
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : (Real.sqrt Real.pi * u) ^ 2 = Real.pi * u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ) * (u : ℂ) ^ 2) =
      (Real.cos (Real.pi * u ^ 2) : ℂ) + Complex.I * (Real.sin (Real.pi * u ^ 2) : ℂ) := by
    rw [show Complex.I * (Real.pi : ℂ) * (u : ℂ) ^ 2 =
        ((Real.pi * u ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [hsq, hexp]
  push_cast
  field_simp [hpi_ne]
  ring

/-- Change-of-variables identity `y = √π * u` relating `∫ u in a..b, exp (I * π * u ^ 2)`
to the unnormalized Fresnel tail integrals `Real.fresnelCosTail` and `Real.fresnelSinTail`. -/
theorem intervalIntegral_cexp_pi_sq_eq (a b : ℝ) :
    ∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2) =
      (Real.sqrt Real.pi : ℂ)⁻¹ *
        (((Real.fresnelCosTail (Real.sqrt Real.pi * a) : ℂ) +
            Complex.I * (Real.fresnelSinTail (Real.sqrt Real.pi * a) : ℂ)) -
          ((Real.fresnelCosTail (Real.sqrt Real.pi * b) : ℂ) +
            Complex.I * (Real.fresnelSinTail (Real.sqrt Real.pi * b) : ℂ))) := by
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) := by fun_prop
  have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
      volume a b := hcont.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_fresnelTail_scaled u) hint]
  ring

/-- Explicit change-of-variables formula `y = √π * u` for `∫ u in a..b, exp (I * π * u ^ 2)`. -/
theorem intervalIntegral_cexp_pi_sq_eq_changeVar (a b : ℝ) :
    ∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2) =
      (Real.sqrt Real.pi : ℂ)⁻¹ *
        ∫ y in (Real.sqrt Real.pi * a)..(Real.sqrt Real.pi * b),
          Complex.exp (Complex.I * (y : ℂ) ^ 2) := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2)) (a := a) (b := b)
    (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Complex.real_smul, Complex.ofReal_inv] at hsub
  rw [← hsub]
  congr 1; ext u; congr 1
  push_cast
  rw [mul_pow, show ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le]
  ring

/-- Complex conjugation symmetry for the quadratic Fresnel integral. -/
theorem star_intervalIntegral_cexp_pi_sq (a b : ℝ) :
    star (∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) =
      ∫ u in a..b, Complex.exp (-Complex.I * Real.pi * u ^ 2) := by
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) := by fun_prop
  have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
      volume a b := hcont.intervalIntegrable a b
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.conjCLE.toContinuousLinearMap
    hint
  change Complex.conjCLE.toContinuousLinearMap
    (∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) = _
  rw [← hcomm]
  congr 1; ext u
  change star (Complex.exp (Complex.I * Real.pi * u ^ 2)) =
    Complex.exp (-Complex.I * Real.pi * u ^ 2)
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]

/-- Change-of-variables evaluation of the conjugate quadratic Fresnel integral
`∫ u in a..b, exp (-I * π * u ^ 2)` via `Real.fresnelCosTail` and `Real.fresnelSinTail`. -/
theorem intervalIntegral_cexp_neg_pi_sq_eq (a b : ℝ) :
    ∫ u in a..b, Complex.exp (-Complex.I * Real.pi * u ^ 2) =
      (Real.sqrt Real.pi : ℂ)⁻¹ *
        (((Real.fresnelCosTail (Real.sqrt Real.pi * a) : ℂ) -
            Complex.I * (Real.fresnelSinTail (Real.sqrt Real.pi * a) : ℂ)) -
          ((Real.fresnelCosTail (Real.sqrt Real.pi * b) : ℂ) -
            Complex.I * (Real.fresnelSinTail (Real.sqrt Real.pi * b) : ℂ))) := by
  rw [← star_intervalIntegral_cexp_pi_sq, intervalIntegral_cexp_pi_sq_eq]
  simp only [Complex.star_def, map_mul, map_sub, map_add, map_inv₀, Complex.conj_ofReal,
    Complex.conj_I]
  ring

/-! ### Evenness decompositions and symmetric-interval asymptotic error bounds -/

/-- Evenness reduction `∫ u in (-R)..R, exp (I * π * u ^ 2) = 2 * ∫ u in 0..R, ...`. -/
theorem intervalIntegral_cexp_pi_sq_symm_eq_two_mul (R : ℝ) :
    ∫ u in (-R)..R, Complex.exp (Complex.I * Real.pi * u ^ 2) =
      2 * ∫ u in (0 : ℝ)..R, Complex.exp (Complex.I * Real.pi * u ^ 2) := by
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) := by fun_prop
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
      volume (-R) 0 := hcont.intervalIntegrable (-R) 0
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
      volume 0 R := hcont.intervalIntegrable 0 R
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hneg : ∫ u in (-R)..0, Complex.exp (Complex.I * Real.pi * u ^ 2) =
      ∫ u in (0 : ℝ)..R, Complex.exp (Complex.I * Real.pi * u ^ 2) := by
    have h := intervalIntegral.integral_comp_neg
      (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) (a := -R) (b := 0)
    simp only [neg_zero, neg_neg, Complex.ofReal_neg, neg_sq] at h
    exact h
  rw [hneg]; ring

/-- Exact symmetric-interval error formula relating `∫ u in (-R)..R, exp (I * π * u ^ 2) - e(1/8)`
to `Real.fresnelCosTail (√π * R)` and `Real.fresnelSinTail (√π * R)`. -/
theorem intervalIntegral_cexp_pi_sq_symm_sub_stdExp (R : ℝ) :
    (∫ u in (-R)..R, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8) =
      -((2 / Real.sqrt Real.pi : ℂ) *
        ((Real.fresnelCosTail (Real.sqrt Real.pi * R) : ℂ) +
          Complex.I * (Real.fresnelSinTail (Real.sqrt Real.pi * R) : ℂ))) := by
  rw [intervalIntegral_cexp_pi_sq_symm_eq_two_mul, intervalIntegral_cexp_pi_sq_eq 0 R,
    mul_zero, stdExp_eighth_eq_fresnelTail_zero]
  push_cast; ring

/-- Sharp symmetric-interval Fresnel bound for all `0 < R`:
`‖(∫ u in (-R)..R, exp (I * π * u ^ 2)) - stdExp (1 / 8)‖ ≤ 1 / (π * R) + 1 / (π ^ 2 * R ^ 3)`. -/
theorem norm_integral_cexp_pi_sq_symm_sub_stdExp_le_of_pos {R : ℝ} (hR : 0 < R) :
    ‖(∫ u in (-R)..R, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)‖ ≤
      1 / (Real.pi * R) + 1 / (Real.pi ^ 2 * R ^ 3) := by
  set a : ℝ := Real.sqrt Real.pi * R
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have ha : 0 < a := mul_pos hsqrt_pos hR
  let z : ℂ := (Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)
  let w : ℂ := -Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ))
  have hw_norm : ‖w‖ = 1 / (2 * a) := by
    dsimp only [w]
    rw [norm_div, norm_neg,
      show Complex.I * (a : ℂ) ^ 2 = ((a ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
      Complex.norm_I, mul_one, Complex.norm_of_nonneg ha.le]
  have hz_le : ‖z‖ ≤ 1 / (2 * a) + 1 / (2 * a ^ 3) := by
    calc ‖z‖
        = ‖(z - w) + w‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 1 / (2 * a ^ 3) + 1 / (2 * a) := by
          gcongr
          · exact Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le ha
          · exact hw_norm.le
      _ = 1 / (2 * a) + 1 / (2 * a ^ 3) := add_comm _ _
  rw [intervalIntegral_cexp_pi_sq_symm_sub_stdExp, norm_neg, norm_mul,
    show (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  calc 2 / Real.sqrt Real.pi * ‖z‖
      ≤ 2 / Real.sqrt Real.pi * (1 / (2 * a) + 1 / (2 * a ^ 3)) :=
        mul_le_mul_of_nonneg_left hz_le (by positivity)
    _ = 1 / (Real.sqrt Real.pi * a) + 1 / (Real.sqrt Real.pi * a ^ 3) := by
        field_simp [hsqrt_pos.ne', ha.ne']
    _ = 1 / (Real.sqrt Real.pi ^ 2 * R) + 1 / ((Real.sqrt Real.pi ^ 2) ^ 2 * R ^ 3) := by
        dsimp only [a]; rw [mul_pow]; ring
    _ = 1 / (Real.pi * R) + 1 / (Real.pi ^ 2 * R ^ 3) := by rw [hsq]

/-- Symmetric-interval Fresnel bound for `1 ≤ R`:
`‖(∫ u in (-R)..R, exp (I * π * u ^ 2)) - stdExp (1 / 8)‖ ≤ 2 / (π * R)`. -/
theorem norm_integral_cexp_pi_sq_symm_sub_stdExp_le {R : ℝ} (hR : 1 ≤ R) :
    ‖(∫ u in (-R)..R, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)‖ ≤
      2 / (Real.pi * R) := by
  have hR_pos : 0 < R := by linarith
  have hsharp := norm_integral_cexp_pi_sq_symm_sub_stdExp_le_of_pos hR_pos
  have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have htail : 1 / (Real.pi ^ 2 * R ^ 3) ≤ 1 / (Real.pi * R) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hpow : 1 ≤ Real.pi * R ^ 2 := by nlinarith
    calc Real.pi * R = (Real.pi * R) * 1 := by ring
      _ ≤ (Real.pi * R) * (Real.pi * R ^ 2) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Real.pi ^ 2 * R ^ 3 := by ring
  calc ‖(∫ u in (-R)..R, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)‖
      ≤ 1 / (Real.pi * R) + 1 / (Real.pi ^ 2 * R ^ 3) := hsharp
    _ ≤ 1 / (Real.pi * R) + 1 / (Real.pi * R) := by gcongr
    _ = 2 / (Real.pi * R) := by ring

/-- Sharp conjugate symmetric-interval Fresnel bound for all `0 < R`:
`‖(∫ u in (-R)..R, exp (-I * π * u ^ 2)) - stdExp (-1 / 8)‖ ≤ 1 / (π * R) + 1 / (π ^ 2 * R ^ 3)`. -/
theorem norm_integral_cexp_neg_pi_sq_symm_sub_stdExp_le_of_pos {R : ℝ} (hR : 0 < R) :
    ‖(∫ u in (-R)..R, Complex.exp (-Complex.I * Real.pi * u ^ 2)) - stdExp (-1 / 8)‖ ≤
      1 / (Real.pi * R) + 1 / (Real.pi ^ 2 * R ^ 3) := by
  have hneg : (-1 / 8 : ℝ) = -(1 / 8) := by ring
  rw [← star_intervalIntegral_cexp_pi_sq, hneg, ← star_stdExp, ← star_sub, norm_star]
  exact norm_integral_cexp_pi_sq_symm_sub_stdExp_le_of_pos hR

/-- Conjugate symmetric-interval Fresnel bound for `1 ≤ R`:
`‖(∫ u in (-R)..R, exp (-I * π * u ^ 2)) - stdExp (-1 / 8)‖ ≤ 2 / (π * R)`. -/
theorem norm_integral_cexp_neg_pi_sq_symm_sub_stdExp_le {R : ℝ} (hR : 1 ≤ R) :
    ‖(∫ u in (-R)..R, Complex.exp (-Complex.I * Real.pi * u ^ 2)) - stdExp (-1 / 8)‖ ≤
      2 / (Real.pi * R) := by
  have hneg : (-1 / 8 : ℝ) = -(1 / 8) := by ring
  rw [← star_intervalIntegral_cexp_pi_sq, hneg, ← star_stdExp, ← star_sub, norm_star]
  exact norm_integral_cexp_pi_sq_symm_sub_stdExp_le hR

/-! ### Asymmetric-interval bounds around `0` and endpoint-critical bounds -/

/-- Decomposition of any interval Fresnel integral around `0` as the average of symmetric integrals:
`∫ u in a..b, exp (I * π * u ^ 2) = 1 / 2 * ∫ u in a..(-a), ... + 1 / 2 * ∫ u in (-b)..b, ...`. -/
theorem intervalIntegral_cexp_pi_sq_eq_half_symm_add (a b : ℝ) :
    ∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2) =
      (1 / 2 : ℂ) * (∫ u in a..(-a), Complex.exp (Complex.I * Real.pi * u ^ 2)) +
        (1 / 2 : ℂ) * (∫ u in (-b)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) := by
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) := by fun_prop
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
      volume a 0 := hcont.intervalIntegrable a 0
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
      volume 0 b := hcont.intervalIntegrable 0 b
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ u in a..0, Complex.exp (Complex.I * Real.pi * u ^ 2) =
      (1 / 2 : ℂ) * (∫ u in a..(-a), Complex.exp (Complex.I * Real.pi * u ^ 2)) := by
    have ha := intervalIntegral_cexp_pi_sq_symm_eq_two_mul (-a)
    rw [neg_neg] at ha
    have hcomp := intervalIntegral.integral_comp_neg
      (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) (a := a) (b := 0)
    simp only [neg_zero, Complex.ofReal_neg, neg_sq] at hcomp
    rw [hcomp, ha]
    ring
  have hright : ∫ u in (0 : ℝ)..b, Complex.exp (Complex.I * Real.pi * u ^ 2) =
      (1 / 2 : ℂ) * (∫ u in (-b)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) := by
    rw [intervalIntegral_cexp_pi_sq_symm_eq_two_mul b]
    ring
  rw [hleft, hright]

/-- Sharp asymmetric-interval Fresnel bound for `a < 0 < b`, with `R = min (-a) b`:
`‖(∫ u in a..b, exp (I * π * u ^ 2)) - stdExp (1 / 8)‖ ≤ 1 / (π * R) + 1 / (π ^ 2 * R ^ 3)`. -/
theorem norm_integral_cexp_pi_sq_sub_stdExp_le_of_neg_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ‖(∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)‖ ≤
      1 / (Real.pi * min (-a) b) + 1 / (Real.pi ^ 2 * min (-a) b ^ 3) := by
  set R : ℝ := min (-a) b
  have hR_pos : 0 < R := lt_min (neg_pos.mpr ha) hb
  have hRa : R ≤ -a := min_le_left (-a) b
  have hRb : R ≤ b := min_le_right (-a) b
  have hsplit : (∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8) =
      (1 / 2 : ℂ) *
          ((∫ u in (-(-a))..(-a), Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)) +
        (1 / 2 : ℂ) *
          ((∫ u in (-b)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)) := by
    rw [intervalIntegral_cexp_pi_sq_eq_half_symm_add a b, neg_neg]
    ring
  have hbound : ∀ {r : ℝ}, R ≤ r →
      1 / (Real.pi * r) + 1 / (Real.pi ^ 2 * r ^ 3) ≤
        1 / (Real.pi * R) + 1 / (Real.pi ^ 2 * R ^ 3) := fun {r} hRr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hRr
    gcongr
  have h1 : ‖(∫ u in (-(-a))..(-a), Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)‖ ≤
      1 / (Real.pi * R) + 1 / (Real.pi ^ 2 * R ^ 3) :=
    (norm_integral_cexp_pi_sq_symm_sub_stdExp_le_of_pos (neg_pos.mpr ha)).trans (hbound hRa)
  have h2 : ‖(∫ u in (-b)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)‖ ≤
      1 / (Real.pi * R) + 1 / (Real.pi ^ 2 * R ^ 3) :=
    (norm_integral_cexp_pi_sq_symm_sub_stdExp_le_of_pos hb).trans (hbound hRb)
  rw [hsplit]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num)]
  calc ‖(1 / 2 : ℂ) *
          ((∫ u in (-(-a))..(-a), Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)) +
        (1 / 2 : ℂ) *
          ((∫ u in (-b)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8))‖
      ≤ ‖(1 / 2 : ℂ) *
          ((∫ u in (-(-a))..(-a), Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8))‖ +
        ‖(1 / 2 : ℂ) *
          ((∫ u in (-b)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8))‖ :=
        norm_add_le _ _
    _ = 1 / 2 *
          ‖(∫ u in (-(-a))..(-a), Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)‖ +
        1 / 2 *
          ‖(∫ u in (-b)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)‖ := by
        rw [norm_mul, norm_mul, hhalf]
    _ ≤ 1 / 2 * (1 / (Real.pi * R) + 1 / (Real.pi ^ 2 * R ^ 3)) +
        1 / 2 * (1 / (Real.pi * R) + 1 / (Real.pi ^ 2 * R ^ 3)) := by gcongr
    _ = 1 / (Real.pi * R) + 1 / (Real.pi ^ 2 * R ^ 3) := by ring

/-- Asymmetric-interval Fresnel bound for `1 ≤ -a` and `1 ≤ b`, with `R = min (-a) b`:
`‖(∫ u in a..b, exp (I * π * u ^ 2)) - stdExp (1 / 8)‖ ≤ 2 / (π * min (-a) b)`. -/
theorem norm_integral_cexp_pi_sq_Icc_sub_stdExp_le {a b : ℝ} (ha : 1 ≤ -a) (hb : 1 ≤ b) :
    ‖(∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)‖ ≤
      2 / (Real.pi * min (-a) b) := by
  have ha0 : a < 0 := by linarith
  have hb0 : 0 < b := by linarith
  have hR1 : 1 ≤ min (-a) b := le_min ha hb
  have hR_pos : 0 < min (-a) b := by linarith
  have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have hsharp := norm_integral_cexp_pi_sq_sub_stdExp_le_of_neg_pos ha0 hb0
  have htail : 1 / (Real.pi ^ 2 * min (-a) b ^ 3) ≤ 1 / (Real.pi * min (-a) b) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hpow : 1 ≤ Real.pi * min (-a) b ^ 2 := by nlinarith
    calc Real.pi * min (-a) b = (Real.pi * min (-a) b) * 1 := by ring
      _ ≤ (Real.pi * min (-a) b) * (Real.pi * min (-a) b ^ 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Real.pi ^ 2 * min (-a) b ^ 3 := by ring
  calc ‖(∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)‖
      ≤ 1 / (Real.pi * min (-a) b) + 1 / (Real.pi ^ 2 * min (-a) b ^ 3) := hsharp
    _ ≤ 1 / (Real.pi * min (-a) b) + 1 / (Real.pi * min (-a) b) := by gcongr
    _ = 2 / (Real.pi * min (-a) b) := by ring

/-- Sharp conjugate asymmetric-interval Fresnel bound for `a < 0 < b`, with `R = min (-a) b`. -/
theorem norm_integral_cexp_neg_pi_sq_sub_stdExp_le_of_neg_pos {a b : ℝ} (ha : a < 0)
    (hb : 0 < b) :
    ‖(∫ u in a..b, Complex.exp (-Complex.I * Real.pi * u ^ 2)) - stdExp (-1 / 8)‖ ≤
      1 / (Real.pi * min (-a) b) + 1 / (Real.pi ^ 2 * min (-a) b ^ 3) := by
  have hneg : (-1 / 8 : ℝ) = -(1 / 8) := by ring
  rw [← star_intervalIntegral_cexp_pi_sq, hneg, ← star_stdExp, ← star_sub, norm_star]
  exact norm_integral_cexp_pi_sq_sub_stdExp_le_of_neg_pos ha hb

/-- Conjugate asymmetric-interval Fresnel bound for `1 ≤ -a` and `1 ≤ b`, with
`R = min (-a) b`. -/
theorem norm_integral_cexp_neg_pi_sq_Icc_sub_stdExp_le {a b : ℝ} (ha : 1 ≤ -a) (hb : 1 ≤ b) :
    ‖(∫ u in a..b, Complex.exp (-Complex.I * Real.pi * u ^ 2)) - stdExp (-1 / 8)‖ ≤
      2 / (Real.pi * min (-a) b) := by
  have hneg : (-1 / 8 : ℝ) = -(1 / 8) := by ring
  rw [← star_intervalIntegral_cexp_pi_sq, hneg, ← star_stdExp, ← star_sub, norm_star]
  exact norm_integral_cexp_pi_sq_Icc_sub_stdExp_le ha hb

/-- Half-line endpoint Fresnel bound on `[0, b]` for `0 < b`. -/
theorem norm_integral_cexp_pi_sq_zero_right_sub_le {b : ℝ} (hb : 0 < b) :
    ‖(∫ u in (0 : ℝ)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8) / 2‖ ≤
      1 / (2 * Real.pi * b) + 1 / (2 * Real.pi ^ 2 * b ^ 3) := by
  have h := norm_integral_cexp_pi_sq_symm_sub_stdExp_le_of_pos hb
  rw [intervalIntegral_cexp_pi_sq_symm_eq_two_mul] at h
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num)]
  have hid : (∫ u in (0 : ℝ)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8) / 2 =
      (1 / 2 : ℂ) *
        ((2 * ∫ u in (0 : ℝ)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)) := by
    ring
  rw [hid, norm_mul, hhalf]
  calc 1 / 2 *
        ‖(2 * ∫ u in (0 : ℝ)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8)‖
      ≤ 1 / 2 * (1 / (Real.pi * b) + 1 / (Real.pi ^ 2 * b ^ 3)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 1 / (2 * Real.pi * b) + 1 / (2 * Real.pi ^ 2 * b ^ 3) := by ring

/-- Conjugate half-line endpoint Fresnel bound on `[0, b]` for `0 < b`. -/
theorem norm_integral_cexp_neg_pi_sq_zero_right_sub_le {b : ℝ} (hb : 0 < b) :
    ‖(∫ u in (0 : ℝ)..b, Complex.exp (-Complex.I * Real.pi * u ^ 2)) - stdExp (-1 / 8) / 2‖ ≤
      1 / (2 * Real.pi * b) + 1 / (2 * Real.pi ^ 2 * b ^ 3) := by
  have hneg : (-1 / 8 : ℝ) = -(1 / 8) := by ring
  rw [← star_intervalIntegral_cexp_pi_sq, hneg, ← star_stdExp]
  have hhalf : star (stdExp (1 / 8)) / 2 = star (stdExp (1 / 8) / 2) := by
    simp
  rw [hhalf, ← star_sub, norm_star]
  exact norm_integral_cexp_pi_sq_zero_right_sub_le hb

/-- Half-line endpoint Fresnel bound on `[a, 0]` for `a < 0`. -/
theorem norm_integral_cexp_pi_sq_left_zero_sub_le {a : ℝ} (ha : a < 0) :
    ‖(∫ u in a..0, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8) / 2‖ ≤
      1 / (2 * Real.pi * (-a)) + 1 / (2 * Real.pi ^ 2 * (-a) ^ 3) := by
  have hcomp := intervalIntegral.integral_comp_neg
    (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) (a := a) (b := 0)
  simp only [neg_zero, Complex.ofReal_neg, neg_sq] at hcomp
  rw [hcomp]
  exact norm_integral_cexp_pi_sq_zero_right_sub_le (neg_pos.mpr ha)

/-- Conjugate half-line endpoint Fresnel bound on `[a, 0]` for `a < 0`. -/
theorem norm_integral_cexp_neg_pi_sq_left_zero_sub_le {a : ℝ} (ha : a < 0) :
    ‖(∫ u in a..0, Complex.exp (-Complex.I * Real.pi * u ^ 2)) - stdExp (-1 / 8) / 2‖ ≤
      1 / (2 * Real.pi * (-a)) + 1 / (2 * Real.pi ^ 2 * (-a) ^ 3) := by
  have hneg : (-1 / 8 : ℝ) = -(1 / 8) := by ring
  rw [← star_intervalIntegral_cexp_pi_sq, hneg, ← star_stdExp]
  have hhalf : star (stdExp (1 / 8)) / 2 = star (stdExp (1 / 8) / 2) := by simp
  rw [hhalf, ← star_sub, norm_star]
  exact norm_integral_cexp_pi_sq_left_zero_sub_le ha

/-! ### Off-zero tail bounds via integration by parts and uniform bounds -/

private lemma hasDerivAt_cexp_pi_sq_ibp {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦
        Complex.exp (Complex.I * Real.pi * t ^ 2) / (2 * Real.pi * Complex.I * t))
      (Complex.exp (Complex.I * Real.pi * u ^ 2) -
        Complex.exp (Complex.I * Real.pi * u ^ 2) / (2 * Real.pi * Complex.I * u ^ 2)) u := by
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt (x := u)
  have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * (Real.pi : ℂ) * (t : ℂ) ^ 2)
      (2 * Real.pi * Complex.I * u) u := by
    refine ((hofReal.pow 2).const_mul (Complex.I * Real.pi)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * Real.pi * t ^ 2))
      (2 * Real.pi * Complex.I * u * Complex.exp (Complex.I * Real.pi * u ^ 2)) u :=
    (harg.cexp).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * t)
      (2 * Real.pi * Complex.I) u := by
    simpa using hofReal.const_mul (2 * (Real.pi : ℂ) * Complex.I)
  have hden_ne : (2 * (Real.pi : ℂ) * Complex.I * u) ≠ 0 := by
    simp [hpi, Complex.I_ne_zero, huc]
  refine (hexp.div hden hden_ne).congr_deriv ?_
  field_simp [hpi, Complex.I_ne_zero, huc]

private lemma norm_cexp_pi_sq (t : ℝ) :
    ‖Complex.exp (Complex.I * Real.pi * t ^ 2)‖ = 1 := by
  rw [show Complex.I * (Real.pi : ℂ) * (t : ℂ) ^ 2 =
      ((Real.pi * t ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Off-zero tail bound for `0 < a ≤ b`:
`‖∫ u in a..b, exp (I * π * u ^ 2)‖ ≤ 1 / (π * a)`. -/
theorem norm_integral_cexp_pi_sq_of_pos_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ ≤ 1 / (Real.pi * a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpos_uIcc : ∀ u ∈ uIcc a b, 0 < u := fun u hu ↦ by
    rw [uIcc_of_le hab] at hu; exact lt_of_lt_of_le ha hu.1
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * Real.pi * t ^ 2) / (2 * Real.pi * Complex.I * t)
  let rem : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * Real.pi * t ^ 2) / (2 * Real.pi * Complex.I * t ^ 2)
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) := by fun_prop
  have hint_exp : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
      volume a b := hcont.intervalIntegrable a b
  have hcont_rem : ContinuousOn rem (uIcc a b) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos_uIcc u hu).ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [hpi, Complex.I_ne_zero, huc]
  have hint_rem : IntervalIntegrable rem volume a b := hcont_rem.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hasDerivAt_cexp_pi_sq_ibp (hpos_uIcc u hu).ne') (hint_exp.sub hint_rem)
  rw [intervalIntegral.integral_sub hint_exp hint_rem] at hftc
  have hid : ∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2) =
      g b - g a + ∫ u in a..b, rem u := by
    linear_combination hftc
  have hrem_bound : ∀ u ∈ Ioc a b, ‖rem u‖ ≤ 1 / (2 * Real.pi * u ^ 2) := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1.le
    dsimp only [rem]
    rw [norm_div, norm_cexp_pi_sq]
    have hden_norm : ‖(2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) ^ 2)‖ =
        2 * Real.pi * u ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
        Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        norm_pow, Complex.norm_of_nonneg hu_pos.le]
    rw [hden_norm]
  have hmaj_cont : ContinuousOn (fun u : ℝ ↦ 1 / (2 * Real.pi * u ^ 2)) (uIcc a b) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦
      mul_ne_zero (by positivity) (pow_ne_zero 2 (hpos_uIcc u hu).ne')
  have hmaj_eval : ∫ u in a..b, 1 / (2 * Real.pi * u ^ 2) =
      1 / (2 * Real.pi * a) - 1 / (2 * Real.pi * b) := by
    have hd : ∀ u ∈ uIcc a b,
        HasDerivAt (fun t : ℝ ↦ -(2 * Real.pi * t)⁻¹) (1 / (2 * Real.pi * u ^ 2)) u := by
      intro u hu
      have hu_pos : 0 < u := hpos_uIcc u hu
      refine ((((hasDerivAt_id u).const_mul (2 * Real.pi)).inv
        (mul_ne_zero (by positivity) hu_pos.ne')).neg).congr_deriv ?_
      simp only [id_eq, mul_one]
      field_simp [Real.pi_ne_zero, hu_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hmaj_cont.intervalIntegrable]
    ring
  have hnorm_rem : ‖∫ u in a..b, rem u‖ ≤ 1 / (2 * Real.pi * a) - 1 / (2 * Real.pi * b) := by
    calc ‖∫ u in a..b, rem u‖
        ≤ ∫ u in a..b, 1 / (2 * Real.pi * u ^ 2) :=
          intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hrem_bound)
            hmaj_cont.intervalIntegrable
      _ = 1 / (2 * Real.pi * a) - 1 / (2 * Real.pi * b) := hmaj_eval
  have hg_norm : ∀ {t : ℝ}, 0 < t → ‖g t‖ = 1 / (2 * Real.pi * t) := fun {t} ht ↦ by
    dsimp only [g]
    rw [norm_div, norm_cexp_pi_sq, norm_mul, norm_mul, norm_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg ht.le]
  rw [hid]
  calc ‖g b - g a + ∫ u in a..b, rem u‖
      ≤ ‖g b‖ + ‖g a‖ + ‖∫ u in a..b, rem u‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ 1 / (2 * Real.pi * b) + 1 / (2 * Real.pi * a) +
        (1 / (2 * Real.pi * a) - 1 / (2 * Real.pi * b)) := by
        rw [hg_norm hb, hg_norm ha]; gcongr
    _ = 1 / (Real.pi * a) := by ring

/-- Off-zero tail bound for `a ≤ b < 0`:
`‖∫ u in a..b, exp (I * π * u ^ 2)‖ ≤ 1 / (π * (-b))`. -/
theorem norm_integral_cexp_pi_sq_of_le_neg {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    ‖∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ ≤ 1 / (Real.pi * (-b)) := by
  have hcomp := intervalIntegral.integral_comp_neg
    (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) (a := a) (b := b)
  simp only [Complex.ofReal_neg, neg_sq] at hcomp
  rw [hcomp]
  exact norm_integral_cexp_pi_sq_of_pos_le (neg_pos.mpr hb) (neg_le_neg hab)

/-- Off-zero conjugate tail bound for `0 < a ≤ b`:
`‖∫ u in a..b, exp (-I * π * u ^ 2)‖ ≤ 1 / (π * a)`. -/
theorem norm_integral_cexp_neg_pi_sq_of_pos_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ u in a..b, Complex.exp (-Complex.I * Real.pi * u ^ 2)‖ ≤ 1 / (Real.pi * a) := by
  rw [← star_intervalIntegral_cexp_pi_sq, norm_star]
  exact norm_integral_cexp_pi_sq_of_pos_le ha hab

/-- Off-zero conjugate tail bound for `a ≤ b < 0`:
`‖∫ u in a..b, exp (-I * π * u ^ 2)‖ ≤ 1 / (π * (-b))`. -/
theorem norm_integral_cexp_neg_pi_sq_of_le_neg {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    ‖∫ u in a..b, Complex.exp (-Complex.I * Real.pi * u ^ 2)‖ ≤ 1 / (Real.pi * (-b)) := by
  rw [← star_intervalIntegral_cexp_pi_sq, norm_star]
  exact norm_integral_cexp_pi_sq_of_le_neg hab hb

/-- Uniform quadratic Fresnel integral bound on `[a, b] ⊆ [0, ∞)`. -/
theorem norm_integral_cexp_pi_sq_of_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ ≤ 1 + 1 / Real.pi := by
  by_cases hb1 : b ≤ 1
  · have hlen : ‖∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ ≤ b - a := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := (1 : ℝ))
        (f := fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
        fun u _ ↦ (norm_cexp_pi_sq u).le
      simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h
    linarith [show (0 : ℝ) ≤ 1 / Real.pi by positivity]
  · push Not at hb1
    rcases le_or_gt 1 a with ha1 | ha1
    · have htail := norm_integral_cexp_pi_sq_of_pos_le (by linarith) hab
      have hinv : 1 / (Real.pi * a) ≤ 1 / Real.pi :=
        one_div_le_one_div_of_le Real.pi_pos (le_mul_of_one_le_right Real.pi_pos.le ha1)
      linarith
    · have hcont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) := by
        fun_prop
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
          volume a 1 := hcont.intervalIntegrable a 1
      have hint2 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
          volume 1 b := hcont.intervalIntegrable 1 b
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hpart1 : ‖∫ u in a..1, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ ≤ 1 - a := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := 1)
          (C := (1 : ℝ)) (f := fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
          fun u _ ↦ (norm_cexp_pi_sq u).le
        simpa [abs_of_nonneg (sub_nonneg.mpr ha1.le)] using h
      have hpart2 : ‖∫ u in (1 : ℝ)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ ≤
          1 / Real.pi := by
        simpa using norm_integral_cexp_pi_sq_of_pos_le one_pos hb1.le
      calc ‖(∫ u in a..1, Complex.exp (Complex.I * Real.pi * u ^ 2)) +
            ∫ u in (1 : ℝ)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖
          ≤ ‖∫ u in a..1, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ +
            ‖∫ u in (1 : ℝ)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ := norm_add_le _ _
        _ ≤ (1 - a) + 1 / Real.pi := add_le_add hpart1 hpart2
        _ ≤ 1 + 1 / Real.pi := by linarith

private lemma norm_integral_cexp_pi_sq_le_of_le {a b : ℝ} (hab : a ≤ b) :
    ‖∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ ≤ 2 + 2 / Real.pi := by
  have hnonneg : (0 : ℝ) ≤ 1 + 1 / Real.pi := by positivity
  have hsum : (1 + 1 / Real.pi) + (1 + 1 / Real.pi) = 2 + 2 / Real.pi := by ring
  rcases le_or_gt 0 a with ha0 | ha0
  · linarith [norm_integral_cexp_pi_sq_of_nonneg_le ha0 hab]
  · rcases le_or_gt b 0 with hb0 | hb0
    · have hcomp := intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) (a := a) (b := b)
      simp only [Complex.ofReal_neg, neg_sq] at hcomp
      rw [hcomp]
      linarith [norm_integral_cexp_pi_sq_of_nonneg_le (neg_nonneg.mpr hb0) (neg_le_neg hab)]
    · have hcont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) := by
        fun_prop
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
          volume a 0 := hcont.intervalIntegrable a 0
      have hint2 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2))
          volume 0 b := hcont.intervalIntegrable 0 b
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hleft : ‖∫ u in a..0, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ ≤ 1 + 1 / Real.pi := by
        have hcomp := intervalIntegral.integral_comp_neg
          (fun u : ℝ ↦ Complex.exp (Complex.I * Real.pi * u ^ 2)) (a := a) (b := 0)
        simp only [neg_zero, Complex.ofReal_neg, neg_sq] at hcomp
        rw [hcomp]
        exact norm_integral_cexp_pi_sq_of_nonneg_le le_rfl (neg_pos.mpr ha0).le
      have hright : ‖∫ u in (0 : ℝ)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ ≤
          1 + 1 / Real.pi :=
        norm_integral_cexp_pi_sq_of_nonneg_le le_rfl hb0.le
      calc ‖(∫ u in a..0, Complex.exp (Complex.I * Real.pi * u ^ 2)) +
            ∫ u in (0 : ℝ)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖
          ≤ ‖∫ u in a..0, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ +
            ‖∫ u in (0 : ℝ)..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ := norm_add_le _ _
        _ ≤ (1 + 1 / Real.pi) + (1 + 1 / Real.pi) := add_le_add hleft hright
        _ = 2 + 2 / Real.pi := hsum

/-- Global uniform bound for all `a b : ℝ`:
`‖∫ u in a..b, exp (I * π * u ^ 2)‖ ≤ 3`. -/
theorem norm_integral_cexp_pi_sq_le (a b : ℝ) :
    ‖∫ u in a..b, Complex.exp (Complex.I * Real.pi * u ^ 2)‖ ≤ 3 := by
  have hpi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
  rcases le_total a b with hab | hba
  · exact (norm_integral_cexp_pi_sq_le_of_le hab).trans (by linarith)
  · rw [intervalIntegral.integral_symm, norm_neg]
    exact (norm_integral_cexp_pi_sq_le_of_le hba).trans (by linarith)

/-- Global uniform bound for the conjugate quadratic Fresnel integral for all `a b : ℝ`:
`‖∫ u in a..b, exp (-I * π * u ^ 2)‖ ≤ 3`. -/
theorem norm_integral_cexp_neg_pi_sq_le (a b : ℝ) :
    ‖∫ u in a..b, Complex.exp (-Complex.I * Real.pi * u ^ 2)‖ ≤ 3 := by
  rw [← star_intervalIntegral_cexp_pi_sq, norm_star]
  exact norm_integral_cexp_pi_sq_le a b

/-! ### Improper-integral convergence theorems -/

/-- Symmetric improper Fresnel integral limit:
`∫ u in (-R)..R, exp (I * π * u ^ 2) → stdExp (1 / 8)` as `R → +∞`. -/
theorem tendsto_integral_cexp_pi_sq_symm :
    Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, Complex.exp (Complex.I * Real.pi * u ^ 2))
      atTop (𝓝 (stdExp (1 / 8))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hmaj : Tendsto (fun R : ℝ ↦ 2 / (Real.pi * R)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_id.const_mul_atTop Real.pi_pos)
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact norm_integral_cexp_pi_sq_symm_sub_stdExp_le hR

/-- Conjugate symmetric improper Fresnel integral limit:
`∫ u in (-R)..R, exp (-I * π * u ^ 2) → stdExp (-1 / 8)` as `R → +∞`. -/
theorem tendsto_integral_cexp_neg_pi_sq_symm :
    Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, Complex.exp (-Complex.I * Real.pi * u ^ 2))
      atTop (𝓝 (stdExp (-1 / 8))) := by
  have hneg : (-1 / 8 : ℝ) = -(1 / 8) := by ring
  have h := (Complex.continuous_conj.tendsto (stdExp (1 / 8))).comp tendsto_integral_cexp_pi_sq_symm
  rw [show starRingEnd ℂ (stdExp (1 / 8)) = stdExp (-1 / 8) by
    rw [← Complex.star_def, star_stdExp, hneg]] at h
  refine h.congr fun R ↦ ?_
  change star (∫ u in (-R)..R, Complex.exp (Complex.I * Real.pi * u ^ 2)) = _
  exact star_intervalIntegral_cexp_pi_sq (-R) R

/-- Half-line improper Fresnel integral limit on `[0, R]` as `R → +∞`. -/
theorem tendsto_integral_cexp_pi_sq_zero_atTop :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, Complex.exp (Complex.I * Real.pi * u ^ 2))
      atTop (𝓝 (stdExp (1 / 8) / 2)) := by
  have h := tendsto_integral_cexp_pi_sq_symm.const_mul (1 / 2 : ℂ)
  rw [show (1 / 2 : ℂ) * stdExp (1 / 8) = stdExp (1 / 8) / 2 by ring] at h
  refine h.congr fun R ↦ ?_
  rw [intervalIntegral_cexp_pi_sq_symm_eq_two_mul]
  ring

/-- Conjugate half-line improper Fresnel integral limit on `[0, R]` as `R → +∞`. -/
theorem tendsto_integral_cexp_neg_pi_sq_zero_atTop :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, Complex.exp (-Complex.I * Real.pi * u ^ 2))
      atTop (𝓝 (stdExp (-1 / 8) / 2)) := by
  have h := tendsto_integral_cexp_neg_pi_sq_symm.const_mul (1 / 2 : ℂ)
  rw [show (1 / 2 : ℂ) * stdExp (-1 / 8) = stdExp (-1 / 8) / 2 by ring] at h
  refine h.congr fun R ↦ ?_
  rw [← star_intervalIntegral_cexp_pi_sq, intervalIntegral_cexp_pi_sq_symm_eq_two_mul,
    ← star_intervalIntegral_cexp_pi_sq]
  simp

/-- Joint improper Fresnel integral convergence as `a → -∞` and `b → +∞`. -/
theorem tendsto_integral_cexp_pi_sq_atBot_atTop :
    Tendsto
      (fun p : ℝ × ℝ ↦ ∫ u in p.1..p.2, Complex.exp (Complex.I * Real.pi * u ^ 2))
      (atBot ×ˢ atTop) (𝓝 (stdExp (1 / 8))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ 2 / (Real.pi * M) < ε := by
    refine ⟨max 1 (2 / (Real.pi * ε) + 1), le_max_left _ _, ?_⟩
    have hM_gt : 2 / (Real.pi * ε) < max 1 (2 / (Real.pi * ε) + 1) :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    rw [div_lt_iff₀ (by positivity)] at hM_gt ⊢
    nlinarith [Real.pi_pos]
  filter_upwards [Filter.mem_prod_iff.mpr ⟨Iic (-M), eventually_le_atBot (-M),
    Ici M, eventually_ge_atTop M, fun _ h ↦ h⟩] with p hp
  simp only [Set.mem_prod, Set.mem_Iic, Set.mem_Ici] at hp
  have ha : 1 ≤ -p.1 := by linarith [hp.1, hM.1]
  have hb : 1 ≤ p.2 := by linarith [hp.2, hM.1]
  have hmin : M ≤ min (-p.1) p.2 := le_min (by linarith [hp.1]) hp.2
  have hdist := norm_integral_cexp_pi_sq_Icc_sub_stdExp_le ha hb
  have hmono : 2 / (Real.pi * min (-p.1) p.2) ≤ 2 / (Real.pi * M) := by
    gcongr
    have hM_pos : 0 < M := by linarith [hM.1]
    positivity
  rw [dist_eq_norm]
  exact hdist.trans_lt (hmono.trans_lt hM.2)

/-- Joint conjugate improper Fresnel integral convergence as `a → -∞` and `b → +∞`. -/
theorem tendsto_integral_cexp_neg_pi_sq_atBot_atTop :
    Tendsto
      (fun p : ℝ × ℝ ↦ ∫ u in p.1..p.2, Complex.exp (-Complex.I * Real.pi * u ^ 2))
      (atBot ×ˢ atTop) (𝓝 (stdExp (-1 / 8))) := by
  have hneg : (-1 / 8 : ℝ) = -(1 / 8) := by ring
  have h := (Complex.continuous_conj.tendsto (stdExp (1 / 8))).comp
    tendsto_integral_cexp_pi_sq_atBot_atTop
  rw [show starRingEnd ℂ (stdExp (1 / 8)) = stdExp (-1 / 8) by
    rw [← Complex.star_def, star_stdExp, hneg]] at h
  refine h.congr fun p ↦ ?_
  change star (∫ u in p.1..p.2, Complex.exp (Complex.I * Real.pi * u ^ 2)) = _
  exact star_intervalIntegral_cexp_pi_sq p.1 p.2

end CircleMethod
