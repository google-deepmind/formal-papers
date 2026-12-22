module

public import PaperLib.Probability.StochasticWishart.NarayanaWeight
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Semicircle Parameterization and Fourier–Narayana Harmonics

This module develops the upper semicircle parameterization `semicircleParam` and the semicircle
sine harmonic identity `I_p(m; μ, ν) = (√(μ ν))^{m - 1} W_{p, m}(μ, ν)` in terms of Narayana
walk weights `ProbabilityTheory.narayanaWalkWeight`, together with full-circle polynomial
evaluations used for double semicircle contour kernels.

## Main declarations

* `ProbabilityTheory.semicircleParam`, `ProbabilityTheory.semicircleParamDeriv`: upper semicircle
  parameterization `ζ(r, φ) = r * exp (φ * I)` and its derivative `ζ'(r, φ) = r * I * exp (φ * I)`,
  together with `circleMap` bridges and contour-weight simplification identities.
* `ProbabilityTheory.semicircleHarmonic`,
  `ProbabilityTheory.semicircleHarmonic_eq_mul_narayanaWalkWeight`,
  `ProbabilityTheory.semicircleHarmonic_eq_zero_of_lt`,
  `ProbabilityTheory.circleIntegral_add_two_re_pow_mul_pow`: semicircle sine harmonics
  `I_p(m; μ, ν) = r^{m - 1} W_{p, m}(μ, ν)` and full-circle polynomial evaluations.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex MeasureTheory Real
open scoped Interval

namespace ProbabilityTheory

section SemicircleParam

/-- Upper semicircle parameterization `ζ(r, φ) = r * exp (φ * I)` for radius `r : ℝ` and
angle `φ : ℝ`. -/
@[expose] noncomputable def semicircleParam (r φ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

/-- Derivative of the upper semicircle parameterization `ζ'(r, φ) = r * I * exp (φ * I)`. -/
@[expose] noncomputable def semicircleParamDeriv (r φ : ℝ) : ℂ :=
  (r : ℂ) * Complex.I * Complex.exp ((φ : ℂ) * Complex.I)

/-- Definitional expansion of `ProbabilityTheory.semicircleParam`. -/
theorem semicircleParam_def (r φ : ℝ) :
    semicircleParam r φ = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := rfl

/-- Definitional expansion of `ProbabilityTheory.semicircleParamDeriv`. -/
theorem semicircleParamDeriv_def (r φ : ℝ) :
    semicircleParamDeriv r φ = (r : ℂ) * Complex.I * Complex.exp ((φ : ℂ) * Complex.I) := rfl

/-- `semicircleParam r φ` coincides with Mathlib's `circleMap 0 r φ`. -/
theorem semicircleParam_eq_circleMap (r φ : ℝ) : semicircleParam r φ = circleMap 0 r φ := by
  simp [semicircleParam_def, circleMap]

/-- `semicircleParamDeriv r φ` coincides with `deriv (circleMap 0 r) φ`. -/
theorem semicircleParamDeriv_eq_deriv_circleMap (r φ : ℝ) :
    semicircleParamDeriv r φ = deriv (circleMap 0 r) φ := by
  simp [semicircleParamDeriv_def, circleMap, mul_comm Complex.I, mul_assoc]

/-- The derivative of `semicircleParam r` with respect to the angle is `semicircleParamDeriv r`. -/
theorem hasDerivAt_semicircleParam (r φ : ℝ) :
    HasDerivAt (semicircleParam r) (semicircleParamDeriv r φ) φ := by
  have h : semicircleParam r = circleMap 0 r := funext (semicircleParam_eq_circleMap r)
  rw [h, semicircleParamDeriv_eq_deriv_circleMap, deriv_circleMap]
  exact hasDerivAt_circleMap 0 r φ

@[simp]
theorem deriv_semicircleParam (r φ : ℝ) :
    deriv (semicircleParam r) φ = semicircleParamDeriv r φ :=
  (hasDerivAt_semicircleParam r φ).deriv

@[continuity, fun_prop]
theorem continuous_semicircleParam (r : ℝ) : Continuous (semicircleParam r) := by
  simpa only [funext (semicircleParam_eq_circleMap r)] using continuous_circleMap 0 r

/-- Expression of `semicircleParamDeriv r φ` as `Complex.I * semicircleParam r φ`. -/
theorem semicircleParamDeriv_eq_I_mul (r φ : ℝ) :
    semicircleParamDeriv r φ = Complex.I * semicircleParam r φ := by
  simp [semicircleParamDeriv_def, semicircleParam_def]; ring

@[continuity, fun_prop]
theorem continuous_semicircleParamDeriv (r : ℝ) : Continuous (semicircleParamDeriv r) := by
  have h : semicircleParamDeriv r = fun φ ↦ Complex.I * semicircleParam r φ :=
    funext (semicircleParamDeriv_eq_I_mul r)
  rw [h]
  exact continuous_const.mul (continuous_semicircleParam r)

@[simp, grind =]
theorem semicircleParam_zero_radius (φ : ℝ) : semicircleParam 0 φ = 0 := by
  simp [semicircleParam_def]

@[simp, grind =]
theorem semicircleParam_zero_angle (r : ℝ) : semicircleParam r 0 = r := by
  simp [semicircleParam_def]

@[simp]
theorem semicircleParam_pi (r : ℝ) : semicircleParam r Real.pi = -r := by
  simp [semicircleParam_def]

@[simp, grind =]
theorem semicircleParamDeriv_zero_radius (φ : ℝ) : semicircleParamDeriv 0 φ = 0 := by
  rw [semicircleParamDeriv_def]; simp

@[simp, grind =]
theorem semicircleParam_re (r φ : ℝ) : (semicircleParam r φ).re = r * Real.cos φ := by
  simp [semicircleParam_eq_circleMap, circleMap_zero_re]

@[simp, grind =]
theorem semicircleParam_im (r φ : ℝ) : (semicircleParam r φ).im = r * Real.sin φ := by
  simp [semicircleParam_eq_circleMap, circleMap_zero_im]

@[simp]
theorem norm_semicircleParam (r φ : ℝ) : ‖semicircleParam r φ‖ = |r| := by
  simp [semicircleParam_eq_circleMap]

@[simp]
theorem starRingEnd_semicircleParam (r φ : ℝ) :
    starRingEnd ℂ (semicircleParam r φ) = semicircleParam r (-φ) := by
  simp [semicircleParam_eq_circleMap, conj_circleMap_zero]

@[simp]
theorem semicircleParam_mul (r₁ r₂ φ₁ φ₂ : ℝ) :
    semicircleParam r₁ φ₁ * semicircleParam r₂ φ₂ = semicircleParam (r₁ * r₂) (φ₁ + φ₂) := by
  simp [semicircleParam_eq_circleMap, circleMap_zero_mul]

/-- Product with the complex conjugate along the semicircle. -/
theorem semicircleParam_mul_conj (r₁ r₂ φ₁ φ₂ : ℝ) :
    semicircleParam r₁ φ₁ * starRingEnd ℂ (semicircleParam r₂ φ₂) =
      semicircleParam (r₁ * r₂) (φ₁ - φ₂) := by
  rw [starRingEnd_semicircleParam, semicircleParam_mul, sub_eq_add_neg]

@[simp]
theorem semicircleParam_eq_zero_iff (r φ : ℝ) : semicircleParam r φ = 0 ↔ r = 0 := by
  simp [semicircleParam_def, Complex.exp_ne_zero]

/-- Nonvanishing criterion for `semicircleParam r φ`. -/
theorem semicircleParam_ne_zero_iff (r φ : ℝ) : semicircleParam r φ ≠ 0 ↔ r ≠ 0 :=
  (semicircleParam_eq_zero_iff r φ).not

/-- Contour-weight simplification `((Im ζ) / ζ) * ζ' = i r sin φ`. -/
theorem im_div_semicircleParam_mul_deriv (r φ : ℝ) :
    (((semicircleParam r φ).im : ℂ) / semicircleParam r φ) * semicircleParamDeriv r φ =
      Complex.I * ((r * Real.sin φ : ℝ) : ℂ) := by
  by_cases hr : r = 0
  · simp [hr]
  · have hne : semicircleParam r φ ≠ 0 := (semicircleParam_ne_zero_iff r φ).mpr hr
    rw [semicircleParamDeriv_eq_I_mul, semicircleParam_im]
    field_simp [hne]

/-- Contour-weight simplification `((Im ζ)² / ζ) * ζ' = i (r sin φ)²`. -/
theorem im_sq_div_semicircleParam_mul_deriv (r φ : ℝ) :
    (((semicircleParam r φ).im : ℂ) ^ 2 / semicircleParam r φ) * semicircleParamDeriv r φ =
      Complex.I * (((r * Real.sin φ) ^ 2 : ℝ) : ℂ) := by
  by_cases hr : r = 0
  · simp [hr]
  · have hne : semicircleParam r φ ≠ 0 := (semicircleParam_ne_zero_iff r φ).mpr hr
    rw [semicircleParamDeriv_eq_I_mul, semicircleParam_im]
    push_cast
    field_simp [hne]

end SemicircleParam

section SemicircleHarmonic

/-- The semicircle sine harmonic
`I_p(m; μ, ν) = (2 / π) ∫_0^π (μ + ν + 2 √(μν) cos θ)^{p - 1} sin θ sin (m θ) dθ`
for `1 ≤ p` and `1 ≤ m`, and `0` otherwise. -/
@[expose] noncomputable def semicircleHarmonic (p m : ℕ) (μ ν : ℝ) : ℝ :=
  if 1 ≤ p ∧ 1 ≤ m then
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      (μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ (p - 1) * Real.sin θ *
        Real.sin ((m : ℝ) * θ)
  else 0

/-- Definitional expansion of `ProbabilityTheory.semicircleHarmonic`. -/
theorem semicircleHarmonic_def (p m : ℕ) (μ ν : ℝ) :
    semicircleHarmonic p m μ ν =
      if 1 ≤ p ∧ 1 ≤ m then
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          (μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ (p - 1) * Real.sin θ *
            Real.sin ((m : ℝ) * θ)
      else 0 := rfl

/-- Unconditional expansion of `semicircleHarmonic` for `1 ≤ p` and `1 ≤ m`. -/
theorem semicircleHarmonic_of_le {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (μ ν : ℝ) :
    semicircleHarmonic p m μ ν =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        (μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ (p - 1) * Real.sin θ *
          Real.sin ((m : ℝ) * θ) := by
  rw [semicircleHarmonic_def, ite_eq_left ⟨hp, hm⟩]

@[simp, grind =]
theorem semicircleHarmonic_zero_left (m : ℕ) (μ ν : ℝ) : semicircleHarmonic 0 m μ ν = 0 := by
  simp [semicircleHarmonic_def]

@[simp, grind =]
theorem semicircleHarmonic_zero_right (p : ℕ) (μ ν : ℝ) : semicircleHarmonic p 0 μ ν = 0 := by
  simp [semicircleHarmonic_def]

/-- Symmetry of `semicircleHarmonic` in `(μ, ν)`. -/
theorem semicircleHarmonic_symm (p m : ℕ) (μ ν : ℝ) :
    semicircleHarmonic p m μ ν = semicircleHarmonic p m ν μ := by
  simp only [semicircleHarmonic_def, add_comm μ ν, mul_comm μ ν]

private lemma integral_neg_pi_pi_exp_int_mul_I (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [sub_neg_eq_add, two_mul]
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hcongr : (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring_nf
    rw [hcongr, integral_exp_mul_complex hc]
    have hexp : Complex.exp (((k : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((k : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ)) := by
      symm; rw [← Complex.exp_periodic.int_mul k]; congr 1; push_cast; ring
    rw [hexp, sub_self, zero_div]

private lemma integral_cos_mul_nat_eq_half_integral_exp (p k : ℕ) (a b : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi,
        ((a + b * Real.cos θ) ^ p : ℂ) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
      ((2 * ∫ θ in (0 : ℝ)..Real.pi,
        (a + b * Real.cos θ) ^ p * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
  have hcos : ∫ θ in (-Real.pi)..Real.pi, (a + b * Real.cos θ) ^ p * Real.cos ((k : ℝ) * θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, (a + b * Real.cos θ) ^ p * Real.cos ((k : ℝ) * θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hsub := intervalIntegral.integral_comp_neg
      (fun θ ↦ (a + b * Real.cos θ) ^ p * Real.cos ((k : ℝ) * θ)) (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at hsub
    have hleft : ∫ θ in (-Real.pi)..0, (a + b * Real.cos θ) ^ p * Real.cos ((k : ℝ) * θ) =
        ∫ θ in (0 : ℝ)..Real.pi, (a + b * Real.cos θ) ^ p * Real.cos ((k : ℝ) * θ) := by
      rw [← hsub]; exact intervalIntegral.integral_congr fun θ _ ↦ by simp [Real.cos_neg]
    rw [hleft, two_mul]
  have hsin : ∫ θ in (-Real.pi)..Real.pi, (a + b * Real.cos θ) ^ p * Real.sin ((k : ℝ) * θ) =
      0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hsub := intervalIntegral.integral_comp_neg
      (fun θ ↦ (a + b * Real.cos θ) ^ p * Real.sin ((k : ℝ) * θ)) (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at hsub
    have hleft : ∫ θ in (-Real.pi)..0, (a + b * Real.cos θ) ^ p * Real.sin ((k : ℝ) * θ) =
        -∫ θ in (0 : ℝ)..Real.pi, (a + b * Real.cos θ) ^ p * Real.sin ((k : ℝ) * θ) := by
      rw [← hsub, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun θ _ ↦ by simp [Real.cos_neg, Real.sin_neg]
    rw [hleft, neg_add_cancel]
  have hsplit : (fun θ : ℝ ↦
      ((a + b * Real.cos θ) ^ p : ℂ) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
      (fun θ : ℝ ↦ (((a + b * Real.cos θ) ^ p * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) +
        Complex.I * (((a + b * Real.cos θ) ^ p * Real.sin ((k : ℝ) * θ) : ℝ) : ℂ)) := by
    ext θ
    rw [show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    push_cast; ring
  rw [hsplit, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hcos, hsin]
  simp

private lemma add_add_two_sqrt_mul_cos_eq (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (θ : ℝ) :
    ((μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ : ℝ) : ℂ) =
      ((Real.sqrt μ : ℂ) + (Real.sqrt ν : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      ((Real.sqrt μ : ℂ) + (Real.sqrt ν : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) := by
  have hsum : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      (2 * Real.cos θ : ℝ) := by
    rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hmul : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have hsqμ : (Real.sqrt μ : ℂ) * (Real.sqrt μ : ℂ) = (μ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hμ
  have hsqν : (Real.sqrt ν : ℂ) * (Real.sqrt ν : ℂ) = (ν : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hν
  have hsqμν : (Real.sqrt μ : ℂ) * (Real.sqrt ν : ℂ) = (Real.sqrt (μ * ν) : ℂ) := by
    exact_mod_cast (Real.sqrt_mul hμ ν).symm
  calc
    ((μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ : ℝ) : ℂ)
        = (Real.sqrt μ : ℂ) * (Real.sqrt μ : ℂ) +
          (Real.sqrt ν : ℂ) * (Real.sqrt ν : ℂ) *
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) +
          (Real.sqrt μ : ℂ) * (Real.sqrt ν : ℂ) *
            (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) := by
          rw [hsqμ, hsqν, hmul, mul_one, hsqμν, hsum]; push_cast; ring
    _ = _ := by ring

private lemma integral_neg_pi_pi_add_two_sqrt_cos_pow_mul_exp
    (p m : ℕ) {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    (∫ θ in (-Real.pi)..Real.pi,
        ((μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ p : ℂ) *
          Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1),
        if (a : ℤ) + m = b then
          ((p.choose a : ℂ) * (p.choose b : ℂ) *
            (Real.sqrt μ : ℂ) ^ (p - a + (p - b)) * (Real.sqrt ν : ℂ) ^ (a + b))
        else 0 := by
  let S₁ : ℝ → ℂ := fun θ ↦ ∑ a ∈ Finset.range (p + 1),
    (p.choose a : ℂ) * (Real.sqrt μ : ℂ) ^ (p - a) *
      ((Real.sqrt ν : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a
  let S₂ : ℝ → ℂ := fun θ ↦ ∑ b ∈ Finset.range (p + 1),
    (p.choose b : ℂ) * (Real.sqrt μ : ℂ) ^ (p - b) *
      ((Real.sqrt ν : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) ^ b
  have hexpand : ∀ θ : ℝ,
      ((μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ p : ℂ) *
        Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1),
        ((p.choose a : ℂ) * (p.choose b : ℂ) *
          (Real.sqrt μ : ℂ) ^ (p - a + (p - b)) * (Real.sqrt ν : ℂ) ^ (a + b)) *
          Complex.exp (((a : ℤ) + m - b : ℤ) * (θ : ℂ) * Complex.I) := by
    intro θ
    have hpow : ((μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ p : ℂ) = S₁ θ * S₂ θ := by
      have h1 : (((Real.sqrt μ : ℂ) +
          (Real.sqrt ν : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ p) = S₁ θ := by
        rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
      have h2 : (((Real.sqrt μ : ℂ) +
          (Real.sqrt ν : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) ^ p) = S₂ θ := by
        rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
      rw [show ((μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ p : ℂ) =
          (((μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ : ℝ) : ℂ) ^ p) by push_cast; rfl,
        add_add_two_sqrt_mul_cos_eq μ ν hμ hν θ, mul_pow, h1, h2]
    rw [hpow, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hexp1 : (Complex.exp ((θ : ℂ) * Complex.I)) ^ a =
        Complex.exp ((a : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_natCast_mul]; congr 1; ring
    have hexp2 : (Complex.exp (-(θ : ℂ) * Complex.I)) ^ b =
        Complex.exp (-(b : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_natCast_mul]; congr 1; ring
    have hexp3 : Complex.exp ((a : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp (-(b : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp ((((a : ℤ) + m - b : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, hexp1, hexp2, pow_add, pow_add, ← hexp3]; ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum fun a _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun b _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_neg_pi_pi_exp_int_mul_I ((a : ℤ) + m - b)]
  rcases eq_or_ne ((a : ℤ) + m) b with h | h
  · have hsub : (a : ℤ) + m - b = 0 := sub_eq_zero.mpr h
    rw [ite_eq_left hsub, ite_eq_left h]; ring
  · have hsub : (a : ℤ) + m - b ≠ 0 := sub_ne_zero.mpr h
    rw [ite_eq_right hsub, ite_eq_right h]; simp

private lemma sum_ite_add_eq_narayana (p m : ℕ) (hm : 1 ≤ m) {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1),
        if (a : ℤ) + m = b then
          ((p.choose a : ℝ) * (p.choose b : ℝ) *
            Real.sqrt μ ^ (p - a + (p - b)) * Real.sqrt ν ^ (a + b))
        else 0) =
      (Real.sqrt (μ * ν)) ^ m * ∑ a ∈ Finset.range (p + 1 - m),
        (p.choose a : ℝ) * (p.choose (p - m - a) : ℝ) * ν ^ a * μ ^ (p - m - a) := by
  have hinner : ∀ a ∈ Finset.range (p + 1),
      (∑ b ∈ Finset.range (p + 1),
        if (a : ℤ) + m = b then
          ((p.choose a : ℝ) * (p.choose b : ℝ) *
            Real.sqrt μ ^ (p - a + (p - b)) * Real.sqrt ν ^ (a + b))
        else 0) =
      if a + m ≤ p then
        (p.choose a : ℝ) * (p.choose (a + m) : ℝ) *
          Real.sqrt μ ^ (p - a + (p - (a + m))) * Real.sqrt ν ^ (a + (a + m))
      else 0 := by
    intro a _
    by_cases ham : a + m ≤ p
    · rw [ite_eq_left ham, Finset.sum_eq_single (a + m)]
      · simp
      · intro b _ hb; rw [ite_eq_right (by omega)]
      · intro habs; exact False.elim (habs (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right ham, Finset.sum_eq_zero]
      intro b hb; have := Finset.mem_range.mp hb; rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hinner]
  by_cases hmp : m ≤ p
  · rw [Finset.range_eq_Ico,
      ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (p + 1 - m)) (by omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        simp only [Finset.mem_Ico] at hx₁ hx₂; omega),
      ← Finset.range_eq_Ico]
    have hzero : ∑ a ∈ Finset.Ico (p + 1 - m) (p + 1),
        (if a + m ≤ p then
          (p.choose a : ℝ) * (p.choose (a + m) : ℝ) *
            Real.sqrt μ ^ (p - a + (p - (a + m))) * Real.sqrt ν ^ (a + (a + m))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Finset.mem_Ico] at ha; rw [ite_eq_right (by omega)]
    rw [hzero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : a + m ≤ p := by have := Finset.mem_range.mp ha; omega
    rw [ite_eq_left ha']
    have hchoose : p.choose (a + m) = p.choose (p - m - a) := by
      rw [← Nat.choose_symm ha']; congr 1; omega
    have hpowμ : Real.sqrt μ ^ (p - a + (p - (a + m))) =
        Real.sqrt μ ^ m * μ ^ (p - m - a) := by
      rw [show p - a + (p - (a + m)) = m + 2 * (p - m - a) by omega, pow_add, pow_mul,
        Real.sq_sqrt hμ]
    have hpowν : Real.sqrt ν ^ (a + (a + m)) = Real.sqrt ν ^ m * ν ^ a := by
      rw [show a + (a + m) = m + 2 * a by omega, pow_add, pow_mul, Real.sq_sqrt hν]
    rw [hchoose, hpowμ, hpowν, Real.sqrt_mul hμ, mul_pow]; ring
  · rw [show p + 1 - m = 0 by omega, Finset.range_zero, Finset.sum_empty, mul_zero]
    exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right (by omega)

private lemma integral_add_two_sqrt_cos_pow_mul_cos
    {p m : ℕ} (hm : 1 ≤ m) {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    (∫ θ in (0 : ℝ)..Real.pi,
        (μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ p * Real.cos ((m : ℝ) * θ)) =
      Real.pi * (Real.sqrt (μ * ν)) ^ m * ∑ a ∈ Finset.range (p + 1 - m),
        (p.choose a : ℝ) * (p.choose (p - m - a) : ℝ) * ν ^ a * μ ^ (p - m - a) := by
  have h1 := integral_cos_mul_nat_eq_half_integral_exp p m (μ + ν) (2 * Real.sqrt (μ * ν))
  have h2 := integral_neg_pi_pi_add_two_sqrt_cos_pow_mul_exp p m hμ hν
  have h1' : (∫ θ in (-Real.pi)..Real.pi,
        ((μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ p : ℂ) *
          Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
      ((2 * ∫ θ in (0 : ℝ)..Real.pi,
        (μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ p * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) := by
    rw [← h1]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_; push_cast; ring
  have h4 := congrArg Complex.re (h1'.symm.trans h2)
  simp only [Complex.ofReal_re] at h4
  have hcast : ((2 * Real.pi : ℂ) * ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1),
      if (a : ℤ) + m = b then
        ((p.choose a : ℂ) * (p.choose b : ℂ) *
          (Real.sqrt μ : ℂ) ^ (p - a + (p - b)) * (Real.sqrt ν : ℂ) ^ (a + b))
      else 0) =
      (((2 * Real.pi) * ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1),
        if (a : ℤ) + m = b then
          ((p.choose a : ℝ) * (p.choose b : ℝ) *
            Real.sqrt μ ^ (p - a + (p - b)) * Real.sqrt ν ^ (a + b))
        else 0 : ℝ) : ℂ) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  rw [hcast, Complex.ofReal_re, sum_ite_add_eq_narayana p m hm hμ hν] at h4
  linarith

/-- **Semicircle Sine Harmonics**:
For `μ, ν ≥ 0` and `p, m ≥ 1`,
`I_p(m; μ, ν) = (√(μ ν))^(m - 1) * W_{p, m}(μ, ν)`. -/
theorem semicircleHarmonic_eq_mul_narayanaWalkWeight {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    semicircleHarmonic p m μ ν =
      (Real.sqrt (μ * ν)) ^ (m - 1) * narayanaWalkWeight p m μ ν := by
  rw [semicircleHarmonic_of_le hp hm]
  by_cases hmul : μ * ν = 0
  · have hsqrt0 : Real.sqrt (μ * ν) = 0 := by simp [hmul]
    rw [hsqrt0]
    simp only [mul_zero, zero_mul, add_zero]
    have hconst : (∫ θ in (0 : ℝ)..Real.pi,
        (μ + ν) ^ (p - 1) * Real.sin θ * Real.sin ((m : ℝ) * θ)) =
        (μ + ν) ^ (p - 1) * ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin (((0 : ℕ) + 1 : ℝ) * θ) * Real.sin ((((m - 1 : ℕ) : ℝ) + 1) * θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hm1 : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
        rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
      rw [hm1]
      simp [mul_assoc]
    rw [hconst, TauCeti.integral_sin_succ_mul_sin_succ 0 (m - 1)]
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · simp only [Nat.sub_self, ↓reduceIte, pow_zero, one_mul]
      have hpi : 2 / Real.pi * ((μ + ν) ^ (p - 1) * (Real.pi / 2)) = (μ + ν) ^ (p - 1) := by
        field_simp [Real.pi_ne_zero]
      rw [hpi]
      rcases mul_eq_zero.mp hmul with rfl | rfl
      · rw [zero_add, narayanaWalkWeight_one_zero_left hp ν]
      · rw [add_zero, narayanaWalkWeight_one_zero_right hp μ]
    · simp [show ¬(0 = m - 1) by omega, zero_pow (show m - 1 ≠ 0 by omega)]
  · have hrpos : 0 < Real.sqrt (μ * ν) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (mul_nonneg hμ hν) (Ne.symm hmul))
    let r := Real.sqrt (μ * ν)
    have hr0 : r ≠ 0 := hrpos.ne'
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hu : ∀ θ ∈ [[(0 : ℝ), Real.pi]],
        HasDerivAt (fun x ↦ Real.sin ((m : ℝ) * x)) ((m : ℝ) * Real.cos ((m : ℝ) * θ)) θ := by
      intro θ _
      rw [mul_comm (m : ℝ)]
      exact (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ
        (by simpa using (hasDerivAt_id θ).const_mul (m : ℝ))
    have hv : ∀ θ ∈ [[(0 : ℝ), Real.pi]],
        HasDerivAt (fun x ↦ -(μ + ν + 2 * r * Real.cos x) ^ p / (2 * (p : ℝ) * r))
          ((μ + ν + 2 * r * Real.cos θ) ^ (p - 1) * Real.sin θ) θ := by
      intro θ _
      have hcos : HasDerivAt (fun x ↦ μ + ν + 2 * r * Real.cos x) (-2 * r * Real.sin θ) θ := by
        simpa [mul_neg, neg_mul] using
          ((Real.hasDerivAt_cos θ).const_mul (2 * r)).const_add (μ + ν)
      convert (hcos.pow p).neg.div_const (2 * (p : ℝ) * r) using 1
      field_simp [hp0, hr0]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
        (μ + ν + 2 * r * Real.cos θ) ^ (p - 1) * Real.sin θ * Real.sin ((m : ℝ) * θ)) =
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin ((m : ℝ) * θ) * ((μ + ν + 2 * r * Real.cos θ) ^ (p - 1) * Real.sin θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring
    have hbdry : Real.sin ((m : ℝ) * Real.pi) *
        (-(μ + ν + 2 * r * Real.cos Real.pi) ^ p / (2 * (p : ℝ) * r)) -
        Real.sin ((m : ℝ) * 0) *
        (-(μ + ν + 2 * r * Real.cos 0) ^ p / (2 * (p : ℝ) * r)) = 0 := by
      simp [Real.sin_nat_mul_pi]
    have hrhs : -∫ θ in (0 : ℝ)..Real.pi, ((m : ℝ) * Real.cos ((m : ℝ) * θ)) *
          (-(μ + ν + 2 * r * Real.cos θ) ^ p / (2 * (p : ℝ) * r)) =
        ((m : ℝ) / (2 * (p : ℝ) * r)) * ∫ θ in (0 : ℝ)..Real.pi,
          (μ + ν + 2 * r * Real.cos θ) ^ p * Real.cos ((m : ℝ) * θ) := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hcongr, hibp, hbdry, zero_sub, hrhs, integral_add_two_sqrt_cos_pow_mul_cos hm hμ hν]
    by_cases hmp : m ≤ p
    · rw [narayanaWalkWeight_of_le hm hmp, show p + 1 - m = p - m + 1 by omega]
      have hpowr : r ^ m = r ^ (m - 1) * r := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add, pow_one]
      change (2 / Real.pi) * (((m : ℝ) / (2 * (p : ℝ) * r)) * (Real.pi * r ^ m * _)) =
        r ^ (m - 1) * (((m : ℝ) / (p : ℝ)) * _)
      rw [hpowr]; field_simp [Real.pi_ne_zero, hp0, hr0]
    · rw [show p + 1 - m = 0 by omega, Finset.range_zero, Finset.sum_empty,
        narayanaWalkWeight_eq_zero_of_lt (Nat.lt_of_not_ge hmp)]
      ring

/-- Vanishing of `semicircleHarmonic p m μ ν` for `p < m`. -/
theorem semicircleHarmonic_eq_zero_of_lt {p m : ℕ} (hp : 1 ≤ p) (hpm : p < m)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    semicircleHarmonic p m μ ν = 0 := by
  rw [semicircleHarmonic_eq_mul_narayanaWalkWeight hp (by omega) hμ hν,
    narayanaWalkWeight_eq_zero_of_lt hpm, mul_zero]

/-- Full-circle polynomial evaluation:
`∮_{|z| = r} (μ + ν + 2 Re z)^p z^m dz = 2 π i p r^{m + 2} / (m + 1) * I_p(m + 1; μ, ν)`
for `r = √(μ ν)` and `p ≥ 1`. -/
theorem circleIntegral_add_two_re_pow_mul_pow {p : ℕ} (hp : 1 ≤ p) (m : ℕ)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    (∮ z in C(0, Real.sqrt (μ * ν)),
        ((μ + ν + 2 * z.re : ℝ) : ℂ) ^ p * z ^ m) =
      Complex.I * ((2 * Real.pi * (p : ℝ) * (Real.sqrt (μ * ν)) ^ (m + 2) / ((m : ℝ) + 1) *
        semicircleHarmonic p (m + 1) μ ν : ℝ) : ℂ) := by
  let r := Real.sqrt (μ * ν)
  have hcirc : (∮ z in C(0, r), ((μ + ν + 2 * z.re : ℝ) : ℂ) ^ p * z ^ m) =
      Complex.I * (r : ℂ) ^ (m + 1) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((μ + ν + 2 * r * Real.cos θ) ^ p : ℂ) *
          Complex.exp (((m + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_circleMap, circleMap_zero_re, circleMap_zero, smul_eq_mul]
    have hexp : (Complex.exp ((θ : ℂ) * Complex.I)) ^ m * Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((m + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← pow_succ, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    calc
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
          (((μ + ν + 2 * (r * Real.cos θ) : ℝ) : ℂ) ^ p *
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m)
          = Complex.I * (r : ℂ) ^ (m + 1) *
              (((μ + ν + 2 * r * Real.cos θ) ^ p : ℂ) *
                (Complex.exp ((θ : ℂ) * Complex.I) ^ m *
                  Complex.exp ((θ : ℂ) * Complex.I))) := by
            rw [mul_pow, pow_succ']; push_cast; ring
      _ = _ := by rw [hexp]
  have hper : Function.Periodic
      (fun θ : ℝ ↦ ((μ + ν + 2 * r * Real.cos θ) ^ p : ℂ) *
        Complex.exp (((m + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) (2 * Real.pi) := by
    intro θ; dsimp only
    rw [Real.cos_add_two_pi, show ((m + 1 : ℕ) : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        ((m + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I + ((m + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)
        by push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hshift : (∫ θ in (0 : ℝ)..2 * Real.pi,
        ((μ + ν + 2 * r * Real.cos θ) ^ p : ℂ) *
          Complex.exp (((m + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) =
      ∫ θ in (-Real.pi)..Real.pi,
        ((μ + ν + 2 * r * Real.cos θ) ^ p : ℂ) *
          Complex.exp (((m + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
  have hhalf := integral_cos_mul_nat_eq_half_integral_exp p (m + 1) (μ + ν) (2 * r)
  have hhalf' : (∫ θ in (-Real.pi)..Real.pi,
        ((μ + ν + 2 * r * Real.cos θ) ^ p : ℂ) *
          Complex.exp (((m + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) =
      ((2 * ∫ θ in (0 : ℝ)..Real.pi,
        (μ + ν + 2 * Real.sqrt (μ * ν) * Real.cos θ) ^ p *
          Real.cos (((m + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
    have hhalf_c := hhalf
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at hhalf_c
    rw [hhalf_c]
    push_cast
    rfl
  rw [hcirc, hshift, hhalf',
    integral_add_two_sqrt_cos_pow_mul_cos (Nat.succ_pos m) hμ hν,
    semicircleHarmonic_eq_mul_narayanaWalkWeight hp (Nat.succ_pos m) hμ hν]
  by_cases hm1p : m + 1 ≤ p
  · rw [narayanaWalkWeight_of_le (Nat.succ_pos m) hm1p,
      show p + 1 - (m + 1) = p - (m + 1) + 1 by omega]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm10 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos m).ne'
    have hpowc : (r : ℂ) ^ (m + 1) * (r : ℂ) ^ (m + 1) =
        (Real.sqrt (μ * ν) : ℂ) ^ (m + 2) * (Real.sqrt (μ * ν) : ℂ) ^ (m + 1 - 1) := by
      exact_mod_cast (show r ^ (m + 1) * r ^ (m + 1) = r ^ (m + 2) * r ^ (m + 1 - 1) by
        rw [← pow_add, ← pow_add]; congr 1; omega)
    calc
      Complex.I * (r : ℂ) ^ (m + 1) *
          (((2 : ℝ) * (Real.pi * (Real.sqrt (μ * ν)) ^ (m + 1) *
            ∑ a ∈ Finset.range (p - (m + 1) + 1),
              (p.choose a : ℝ) * (p.choose (p - (m + 1) - a) : ℝ) *
                ν ^ a * μ ^ (p - (m + 1) - a)) : ℝ) : ℂ)
          = Complex.I * ((2 : ℂ) * Real.pi * (p : ℂ) *
              ((r : ℂ) ^ (m + 1) * (r : ℂ) ^ (m + 1)) *
              (((m + 1 : ℕ) : ℂ) / (p : ℂ)) / ((m : ℂ) + 1) *
              ((∑ a ∈ Finset.range (p - (m + 1) + 1),
                (p.choose a : ℝ) * (p.choose (p - (m + 1) - a) : ℝ) *
                  ν ^ a * μ ^ (p - (m + 1) - a) : ℝ) : ℂ)) := by
            push_cast [r]; field_simp [hp0, hm10]
      _ = _ := by rw [hpowc]; push_cast; ring
  · rw [show p + 1 - (m + 1) = 0 by omega, Finset.range_zero, Finset.sum_empty,
      narayanaWalkWeight_eq_zero_of_lt (Nat.lt_of_not_ge hm1p)]
    simp

end SemicircleHarmonic

end ProbabilityTheory
