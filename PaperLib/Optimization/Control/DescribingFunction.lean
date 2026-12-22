module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Sinusoidal-Input Describing Functions and Hysteresis Relay Harmonic Linearization

This module formalizes the sinusoidal-input describing function (harmonic linearization) functional
for periodic real-valued angular waveforms, exact Lebesgue-integral describing functions for
symmetric two-state hysteresis relays, and the general complex harmonic-balance characterization
for inverse-amplitude-homogeneous nonlinearities (Krylov and Bogoliubov, 1947; Kochenburger, 1950;
Gelb and Vander Velde, 1968; Atherton, 1975; Boiko, 2009).

## Main declarations

* **Sinusoidal-input describing function functional**:
  - `Optimization.Control.describingFunction`: fundamental complex harmonic gain
    $\frac{1}{\pi A} \int_0^{2\pi} \psi(\theta)(\sin\theta + i\cos\theta)\,d\theta$.
  - `Optimization.Control.describingFunction_zero`,
    `Optimization.Control.describingFunction_zero_right`,
    `Optimization.Control.describingFunction_neg`,
    `Optimization.Control.describingFunction_const_mul`,
    `Optimization.Control.describingFunction_smul`,
    `Optimization.Control.describingFunction_add`,
    `Optimization.Control.describingFunction_sub`,
    `Optimization.Control.describingFunction_linear_combination`,
    `Optimization.Control.describingFunction_const`,
    `Optimization.Control.describingFunction_add_const`: real linearity and vanishing on constant
    offsets.
  - `Optimization.Control.re_describingFunction`,
    `Optimization.Control.im_describingFunction`,
    `Optimization.Control.im_describingFunction_eq_zero_of_reflect_pi`: fundamental Fourier sine
    (in-phase) and cosine (quadrature) decompositions and half-wave symmetry.
* **Symmetric two-state hysteresis relay**:
  - `Optimization.Control.hysteresisRelayWave`, `Optimization.Control.hysteresisRelayDF`: angular
    relay waveform $M\,\mathrm{sgn}(\sin(\theta + \arcsin\beta))$ and closed-form describing
    function $\frac{4M}{\pi A}(\sqrt{1 - \beta^2} + i\beta)$.
  - `Optimization.Control.periodic_hysteresisRelayWave`,
    `Optimization.Control.abs_hysteresisRelayWave_le`,
    `Optimization.Control.intervalIntegrable_hysteresisRelayWave`,
    `Optimization.Control.hysteresisRelayWave_eq_pos`,
    `Optimization.Control.hysteresisRelayWave_eq_neg`: $2\pi$-periodicity, uniform bound, interval
    integrability, and constant-sign plateaus.
  - `Optimization.Control.describingFunction_hysteresisRelayWave`: exact Lebesgue-integral
    evaluation of the two-state hysteresis relay describing function on $\beta \in [-1, 1]$.
  - `Optimization.Control.hysteresisRelayDF_ne_zero`,
    `Optimization.Control.neg_inv_hysteresisRelayDF`,
    `Optimization.Control.arctan_neg_div_sqrt_eq_neg_arcsin`: negative reciprocal Nyquist ray
    and clockwise phase-angle identity.
* **Complex harmonic balance**:
  - `Optimization.Control.IsHarmonicBalanceSol`,
    `Optimization.Control.isHarmonicBalanceSol_div_iff`,
    `Optimization.Control.eq_neg_re_of_isHarmonicBalanceSol_div`: harmonic balance predicate
    $N(A) G(\omega) + 1 = 0$ and Cartesian--modulus characterization for
    inverse-amplitude-homogeneous describing functions $N(A) = C / A$.

## References

* Michael Ruderman, Alessandro Pisano, Elio Usai, *Energy-saving sub-optimal sliding mode
  control with bounded actuation*, arXiv:2305.07891 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization.Control

open MeasureTheory Set

/-! ### The sinusoidal-input describing function functional -/

section DescribingFunctionFunctional

private noncomputable def harmonicKernel (θ : ℝ) : ℂ :=
  (Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)

private lemma continuous_harmonicKernel : Continuous harmonicKernel := by
  unfold harmonicKernel
  fun_prop

private lemma periodic_harmonicKernel : Function.Periodic harmonicKernel (2 * Real.pi) := by
  intro θ
  simp [harmonicKernel, Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma intervalIntegrable_ofReal {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IntervalIntegrable ψ volume a b) :
    IntervalIntegrable (fun θ ↦ (ψ θ : ℂ)) volume a b := by
  simpa using hψ.smul_continuousOn (g := fun _ : ℝ ↦ (1 : ℂ)) continuousOn_const

private lemma intervalIntegrable_mul_harmonicKernel {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : IntervalIntegrable ψ volume a b) :
    IntervalIntegrable (fun θ ↦ (ψ θ : ℂ) * harmonicKernel θ) volume a b :=
  (intervalIntegrable_ofReal hψ).mul_continuousOn continuous_harmonicKernel.continuousOn

/-- The sinusoidal-input describing function (fundamental complex harmonic gain) of a real angular
response waveform `ψ` at input amplitude `A`:
$$N_\psi(A) = \frac{1}{\pi A} \int_0^{2\pi} \psi(\theta)(\sin\theta + i\cos\theta)\,d\theta.$$ -/
noncomputable def describingFunction (ψ : ℝ → ℝ) (A : ℝ) : ℂ :=
  ((1 / (Real.pi * A) : ℝ) : ℂ) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ψ θ : ℂ) * ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ))

/-- Definitional unfolding of `Optimization.Control.describingFunction`. -/
theorem describingFunction_def (ψ : ℝ → ℝ) (A : ℝ) :
    describingFunction ψ A =
      ((1 / (Real.pi * A) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (ψ θ : ℂ) * ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) := by
  rfl

private lemma describingFunction_eq_kernel (ψ : ℝ → ℝ) (A : ℝ) :
    describingFunction ψ A =
      ((1 / (Real.pi * A) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (ψ θ : ℂ) * harmonicKernel θ :=
  rfl

@[simp, grind =]
theorem describingFunction_zero (A : ℝ) :
    describingFunction 0 A = 0 := by
  simp [describingFunction]

@[simp, grind =]
theorem describingFunction_zero_right (ψ : ℝ → ℝ) :
    describingFunction ψ 0 = 0 := by
  simp [describingFunction]

/-- Negating the angular response waveform negates its describing function. -/
theorem describingFunction_neg (ψ : ℝ → ℝ) (A : ℝ) :
    describingFunction (-ψ) A = -describingFunction ψ A := by
  simp only [describingFunction_eq_kernel, Pi.neg_apply, Complex.ofReal_neg, neg_mul,
    intervalIntegral.integral_neg, mul_neg]

/-- Pointwise real scalar multiplication scales `Optimization.Control.describingFunction`
homogeneously. -/
theorem describingFunction_const_mul (c : ℝ) (ψ : ℝ → ℝ) (A : ℝ) :
    describingFunction (fun θ ↦ c * ψ θ) A = (c : ℂ) * describingFunction ψ A := by
  simp only [describingFunction_eq_kernel, Complex.ofReal_mul, mul_assoc,
    intervalIntegral.integral_const_mul]
  ring

/-- Scalar multiplication by `c : ℝ` scales `Optimization.Control.describingFunction` homogeneously.
-/
theorem describingFunction_smul (c : ℝ) (ψ : ℝ → ℝ) (A : ℝ) :
    describingFunction (c • ψ) A = (c : ℂ) * describingFunction ψ A :=
  describingFunction_const_mul c ψ A

/-- Additivity of `Optimization.Control.describingFunction` on Lebesgue-integrable waveforms over
`[0, 2π]`. -/
theorem describingFunction_add {ψ₁ ψ₂ : ℝ → ℝ} (A : ℝ)
    (hψ₁ : IntervalIntegrable ψ₁ volume 0 (2 * Real.pi))
    (hψ₂ : IntervalIntegrable ψ₂ volume 0 (2 * Real.pi)) :
    describingFunction (ψ₁ + ψ₂) A = describingFunction ψ₁ A + describingFunction ψ₂ A := by
  rw [describingFunction_eq_kernel, describingFunction_eq_kernel, describingFunction_eq_kernel]
  have hcongr :
      (fun θ ↦ (((ψ₁ + ψ₂) θ : ℝ) : ℂ) * harmonicKernel θ) =
        fun θ ↦ (ψ₁ θ : ℂ) * harmonicKernel θ + (ψ₂ θ : ℂ) * harmonicKernel θ := by
    ext θ
    simp [Pi.add_apply, add_mul]
  rw [hcongr, intervalIntegral.integral_add (intervalIntegrable_mul_harmonicKernel hψ₁)
    (intervalIntegrable_mul_harmonicKernel hψ₂), mul_add]

/-- Subtractivity of `Optimization.Control.describingFunction` on Lebesgue-integrable waveforms over
`[0, 2π]`. -/
theorem describingFunction_sub {ψ₁ ψ₂ : ℝ → ℝ} (A : ℝ)
    (hψ₁ : IntervalIntegrable ψ₁ volume 0 (2 * Real.pi))
    (hψ₂ : IntervalIntegrable ψ₂ volume 0 (2 * Real.pi)) :
    describingFunction (ψ₁ - ψ₂) A = describingFunction ψ₁ A - describingFunction ψ₂ A := by
  rw [sub_eq_add_neg, describingFunction_add A hψ₁ hψ₂.neg, describingFunction_neg,
    sub_eq_add_neg]

/-- Real linear superposition of `Optimization.Control.describingFunction` for linear combinations
`c₁ • ψ₁ + c₂ • ψ₂` of integrable waveforms on `[0, 2π]`. -/
theorem describingFunction_linear_combination {ψ₁ ψ₂ : ℝ → ℝ} (c₁ c₂ A : ℝ)
    (hψ₁ : IntervalIntegrable ψ₁ volume 0 (2 * Real.pi))
    (hψ₂ : IntervalIntegrable ψ₂ volume 0 (2 * Real.pi)) :
    describingFunction (fun θ ↦ c₁ * ψ₁ θ + c₂ * ψ₂ θ) A =
      (c₁ : ℂ) * describingFunction ψ₁ A + (c₂ : ℂ) * describingFunction ψ₂ A := by
  change describingFunction ((fun θ ↦ c₁ * ψ₁ θ) + fun θ ↦ c₂ * ψ₂ θ) A = _
  rw [describingFunction_add A (hψ₁.const_mul c₁) (hψ₂.const_mul c₂),
    describingFunction_const_mul, describingFunction_const_mul]

/-- Any constant angular waveform `θ ↦ c` has zero describing function at every amplitude `A`. -/
@[simp]
theorem describingFunction_const (c A : ℝ) :
    describingFunction (fun _ ↦ c) A = 0 := by
  rw [describingFunction]
  have hsin : IntervalIntegrable (fun θ : ℝ ↦ (Real.sin θ : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).intervalIntegrable _ _
  have hcos :
      IntervalIntegrable (fun θ : ℝ ↦ Complex.I * (Real.cos θ : ℂ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul
      (Complex.continuous_ofReal.comp Real.continuous_cos)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hsin hcos,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_sin, integral_cos]
  simp

/-- Adding a constant bias `c` to an integrable waveform leaves its describing function
unchanged. -/
theorem describingFunction_add_const {ψ : ℝ → ℝ} (c A : ℝ)
    (hψ : IntervalIntegrable ψ volume 0 (2 * Real.pi)) :
    describingFunction (fun θ ↦ ψ θ + c) A = describingFunction ψ A := by
  change describingFunction (ψ + fun _ ↦ c) A = describingFunction ψ A
  rw [describingFunction_add A hψ intervalIntegrable_const, describingFunction_const, add_zero]

/-- The real part of `Optimization.Control.describingFunction ψ A` is the normalized fundamental
Fourier sine (in-phase) integral $\frac{1}{\pi A} \int_0^{2\pi} \psi(\theta)\sin\theta\,d\theta$.
-/
theorem re_describingFunction {ψ : ℝ → ℝ} (A : ℝ)
    (hψ : IntervalIntegrable ψ volume 0 (2 * Real.pi)) :
    (describingFunction ψ A).re =
      (1 / (Real.pi * A)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ * Real.sin θ := by
  rw [describingFunction_eq_kernel, Complex.re_ofReal_mul]
  congr 1
  have hint := intervalIntegrable_mul_harmonicKernel hψ
  have hre := (intervalIntegral.intervalIntegral_re hint).symm
  change RCLike.re (∫ θ in (0 : ℝ)..(2 * Real.pi), (ψ θ : ℂ) * harmonicKernel θ) = _
  rw [hre]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  change ((ψ θ : ℂ) * harmonicKernel θ).re = ψ θ * Real.sin θ
  rw [harmonicKernel, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im]
  ring

/-- The imaginary part of `Optimization.Control.describingFunction ψ A` is the normalized
fundamental Fourier cosine (quadrature) integral
$\frac{1}{\pi A} \int_0^{2\pi} \psi(\theta)\cos\theta\,d\theta$. -/
theorem im_describingFunction {ψ : ℝ → ℝ} (A : ℝ)
    (hψ : IntervalIntegrable ψ volume 0 (2 * Real.pi)) :
    (describingFunction ψ A).im =
      (1 / (Real.pi * A)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ * Real.cos θ := by
  rw [describingFunction_eq_kernel, Complex.im_ofReal_mul]
  congr 1
  have hint := intervalIntegrable_mul_harmonicKernel hψ
  have him := (intervalIntegral.intervalIntegral_im hint).symm
  change RCLike.im (∫ θ in (0 : ℝ)..(2 * Real.pi), (ψ θ : ℂ) * harmonicKernel θ) = _
  rw [him]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  change ((ψ θ : ℂ) * harmonicKernel θ).im = ψ θ * Real.cos θ
  rw [harmonicKernel, Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re]
  ring

/-- Half-wave reflection symmetry `ψ (π - θ) = ψ θ` combined with `2π`-periodicity annihilates the
quadrature component `(describingFunction ψ A).im = 0`. In particular, this holds for any static
memoryless nonlinearity `θ ↦ Φ (A * Real.sin θ)`, regardless of whether `Φ` is odd. -/
theorem im_describingFunction_eq_zero_of_reflect_pi {ψ : ℝ → ℝ} (A : ℝ)
    (hψ : IntervalIntegrable ψ volume 0 (2 * Real.pi))
    (hper : Function.Periodic ψ (2 * Real.pi))
    (hrefl : ∀ θ : ℝ, ψ (Real.pi - θ) = ψ θ) :
    (describingFunction ψ A).im = 0 := by
  rw [im_describingFunction A hψ]
  have hsub :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ψ (Real.pi - θ) * Real.cos (Real.pi - θ)) =
        ∫ u in (-Real.pi)..Real.pi, ψ u * Real.cos u := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ ψ u * Real.cos u) Real.pi (a := (0 : ℝ)) (b := 2 * Real.pi)
    have h1 : Real.pi - 2 * Real.pi = -Real.pi := by ring
    have h2 : Real.pi - (0 : ℝ) = Real.pi := by ring
    rw [hcomp, h1, h2]
  have hper_prod : Function.Periodic (fun u ↦ ψ u * Real.cos u) (2 * Real.pi) := by
    intro u
    simp [hper u, Real.cos_add_two_pi]
  have hshift :
      (∫ u in (-Real.pi)..Real.pi, ψ u * Real.cos u) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ * Real.cos θ := by
    have h := hper_prod.intervalIntegral_add_eq (-Real.pi) 0
    have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [h1, h2] at h
    exact h
  have hneg :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ψ (Real.pi - θ) * Real.cos (Real.pi - θ)) =
        -∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ * Real.cos θ := by
    have hcongr :
        (fun θ ↦ ψ (Real.pi - θ) * Real.cos (Real.pi - θ)) =
          fun θ ↦ -(ψ θ * Real.cos θ) := by
      ext θ
      rw [hrefl θ, Real.cos_pi_sub, mul_neg]
    rw [hcongr, intervalIntegral.integral_neg]
  have hint_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ * Real.cos θ) = 0 := by
    linarith [hsub.symm.trans hneg, hshift]
  rw [hint_zero, mul_zero]

end DescribingFunctionFunctional

/-! ### Symmetric two-state hysteresis relay -/

section HysteresisRelays

/-- Angular response waveform of a symmetric two-state hysteresis relay with output magnitude `M`
and normalized threshold parameter `β`:
$$\psi_{M,\beta}(\theta) = M\,\mathrm{sgn}\bigl(\sin(\theta + \arcsin\beta)\bigr).$$
Here `β > 0` corresponds to phase lead (negative hysteresis), whereas `β < 0` corresponds to
standard phase-lag hysteresis. -/
noncomputable def hysteresisRelayWave (M β θ : ℝ) : ℝ :=
  M * Real.sign (Real.sin (θ + Real.arcsin β))

/-- Definitional unfolding of `Optimization.Control.hysteresisRelayWave`. -/
theorem hysteresisRelayWave_def (M β θ : ℝ) :
    hysteresisRelayWave M β θ = M * Real.sign (Real.sin (θ + Real.arcsin β)) := by
  rfl

/-- Closed-form sinusoidal-input describing function of a symmetric two-state hysteresis relay with
output magnitude `M`, normalized threshold `β`, and input amplitude `A`:
$$N_{\mathrm{hyst}}(M, \beta, A) = \frac{4M}{\pi A}\Bigl(\sqrt{1 - \beta^2} + i\beta\Bigr).$$
Here `β > 0` corresponds to phase lead (negative hysteresis), whereas `β < 0` corresponds to
standard phase-lag hysteresis. -/
noncomputable def hysteresisRelayDF (M β A : ℝ) : ℂ :=
  ((4 * M / (Real.pi * A) : ℝ) : ℂ) * ((Real.sqrt (1 - β ^ 2) : ℂ) + Complex.I * (β : ℂ))

/-- Definitional unfolding of `Optimization.Control.hysteresisRelayDF`. -/
theorem hysteresisRelayDF_def (M β A : ℝ) :
    hysteresisRelayDF M β A =
      ((4 * M / (Real.pi * A) : ℝ) : ℂ) *
        ((Real.sqrt (1 - β ^ 2) : ℂ) + Complex.I * (β : ℂ)) := by
  rfl

/-- `Optimization.Control.hysteresisRelayWave M β` is periodic with period `2π`. -/
theorem periodic_hysteresisRelayWave (M β : ℝ) :
    Function.Periodic (hysteresisRelayWave M β) (2 * Real.pi) := by
  intro θ
  have hshift : θ + 2 * Real.pi + Real.arcsin β = (θ + Real.arcsin β) + 2 * Real.pi := by ring
  rw [hysteresisRelayWave, hysteresisRelayWave, hshift, Real.sin_add_two_pi]

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

/-- Pointwise amplitude bound `|hysteresisRelayWave M β θ| ≤ |M|`. -/
theorem abs_hysteresisRelayWave_le (M β θ : ℝ) :
    |hysteresisRelayWave M β θ| ≤ |M| := by
  rw [hysteresisRelayWave, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg M) (abs_real_sign_le_one _)

private lemma measurable_real_sign : Measurable Real.sign := by
  intro s _
  have hpart : Real.sign ⁻¹' s =
      (Real.sign ⁻¹' s ∩ Iio 0) ∪ (Real.sign ⁻¹' s ∩ {0}) ∪ (Real.sign ⁻¹' s ∩ Ioi 0) := by
    ext r
    simp only [mem_union, mem_inter_iff, mem_Iio, mem_singleton_iff, mem_Ioi]
    constructor
    · intro hr
      rcases lt_trichotomy r 0 with h | rfl | h
      · exact Or.inl (Or.inl ⟨hr, h⟩)
      · exact Or.inl (Or.inr ⟨hr, rfl⟩)
      · exact Or.inr ⟨hr, h⟩
    · rintro ((⟨hr, _⟩ | ⟨hr, _⟩) | ⟨hr, _⟩) <;> exact hr
  rw [hpart]
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
  · by_cases h : (-1 : ℝ) ∈ s
    · have heq : Real.sign ⁻¹' s ∩ Iio 0 = Iio 0 := by
        ext r
        simp only [mem_inter_iff, mem_preimage, mem_Iio, and_iff_right_iff_imp]
        intro hr
        rw [Real.sign_of_neg hr]
        exact h
      rw [heq]
      exact measurableSet_Iio
    · have heq : Real.sign ⁻¹' s ∩ Iio 0 = ∅ := by
        ext r
        simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_and]
        intro hr hlt
        rw [Real.sign_of_neg hlt] at hr
        exact h hr
      rw [heq]
      exact MeasurableSet.empty
  · by_cases h : (0 : ℝ) ∈ s
    · have heq : Real.sign ⁻¹' s ∩ {0} = {0} := by
        ext r
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_iff_right_iff_imp]
        rintro rfl
        rw [Real.sign_zero]
        exact h
      rw [heq]
      exact measurableSet_singleton 0
    · have heq : Real.sign ⁻¹' s ∩ {0} = ∅ := by
        ext r
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
          not_and]
        intro hr h0
        subst h0
        rw [Real.sign_zero] at hr
        exact h hr
      rw [heq]
      exact MeasurableSet.empty
  · by_cases h : (1 : ℝ) ∈ s
    · have heq : Real.sign ⁻¹' s ∩ Ioi 0 = Ioi 0 := by
        ext r
        simp only [mem_inter_iff, mem_preimage, mem_Ioi, and_iff_right_iff_imp]
        intro hr
        rw [Real.sign_of_pos hr]
        exact h
      rw [heq]
      exact measurableSet_Ioi
    · have heq : Real.sign ⁻¹' s ∩ Ioi 0 = ∅ := by
        ext r
        simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
        intro hr hgt
        rw [Real.sign_of_pos hgt] at hr
        exact h hr
      rw [heq]
      exact MeasurableSet.empty

/-- `Optimization.Control.hysteresisRelayWave M β` is Lebesgue integrable over every compact
interval `[a, b]`. -/
theorem intervalIntegrable_hysteresisRelayWave (M β a b : ℝ) :
    IntervalIntegrable (hysteresisRelayWave M β) volume a b := by
  have hmeas : Measurable (hysteresisRelayWave M β) := by
    unfold hysteresisRelayWave
    exact measurable_const.mul
      (measurable_real_sign.comp (Real.continuous_sin.measurable.comp
        (measurable_id.add measurable_const)))
  have hbound : ∀ᵐ θ ∂volume.restrict (uIoc a b), ‖hysteresisRelayWave M β θ‖ ≤ |M| :=
    Filter.Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_hysteresisRelayWave_le M β θ
  rw [intervalIntegrable_iff]
  exact Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    hmeas.aestronglyMeasurable hbound

/-- On the rising-to-falling plateau `(-arcsin β, π - arcsin β)`, the two-state hysteresis relay
equals `+M`. -/
theorem hysteresisRelayWave_eq_pos (M β : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.arcsin β) (Real.pi - Real.arcsin β)) :
    hysteresisRelayWave M β θ = M := by
  have hsin : 0 < Real.sin (θ + Real.arcsin β) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [hysteresisRelayWave, Real.sign_of_pos hsin, mul_one]

/-- On the falling-to-rising plateau `(π - arcsin β, 2π - arcsin β)`, the two-state hysteresis
relay equals `-M`. -/
theorem hysteresisRelayWave_eq_neg (M β : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (Real.pi - Real.arcsin β) (2 * Real.pi - Real.arcsin β)) :
    hysteresisRelayWave M β θ = -M := by
  have hsub : θ + Real.arcsin β - Real.pi ∈ Ioo 0 Real.pi :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsin : Real.sin (θ + Real.arcsin β) < 0 := by
    have hpos : 0 < Real.sin (θ + Real.arcsin β - Real.pi) := Real.sin_pos_of_mem_Ioo hsub
    have heq : θ + Real.arcsin β = (θ + Real.arcsin β - Real.pi) + Real.pi := by ring
    rw [heq, Real.sin_add_pi]
    linarith
  rw [hysteresisRelayWave, Real.sign_of_neg hsin, mul_neg_one]

private lemma integral_shifted_harmonicKernel_zero_pi (α : ℝ) :
    (∫ φ in (0 : ℝ)..Real.pi,
        ((Real.sin (φ - α) : ℂ) + Complex.I * (Real.cos (φ - α) : ℂ))) =
      2 * ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)) := by
  have hsin_int : IntervalIntegrable (fun φ ↦ Real.sin (φ - α)) volume 0 Real.pi :=
    (Real.continuous_sin.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hcos_int : IntervalIntegrable (fun φ ↦ Real.cos (φ - α)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hsinC : IntervalIntegrable (fun φ ↦ (Real.sin (φ - α) : ℂ)) volume 0 Real.pi :=
    intervalIntegrable_ofReal hsin_int
  have hcosC :
      IntervalIntegrable (fun φ ↦ Complex.I * (Real.cos (φ - α) : ℂ)) volume 0 Real.pi :=
    (intervalIntegrable_ofReal hcos_int).const_mul Complex.I
  rw [intervalIntegral.integral_add hsinC hcosC, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hs : (∫ φ in (0 : ℝ)..Real.pi, Real.sin (φ - α)) = 2 * Real.cos α := by
    have hcongr :
        (fun φ ↦ Real.sin (φ - α)) =
          fun φ ↦ Real.sin φ * Real.cos α - Real.cos φ * Real.sin α := by
      ext φ; exact Real.sin_sub φ α
    rw [hcongr, intervalIntegral.integral_sub
      (Real.continuous_sin.intervalIntegrable _ _ |>.mul_const _)
      (Real.continuous_cos.intervalIntegrable _ _ |>.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_sin, integral_cos, Real.cos_zero, Real.cos_pi, Real.sin_pi, Real.sin_zero]
    ring
  have hc : (∫ φ in (0 : ℝ)..Real.pi, Real.cos (φ - α)) = 2 * Real.sin α := by
    have hcongr :
        (fun φ ↦ Real.cos (φ - α)) =
          fun φ ↦ Real.cos φ * Real.cos α + Real.sin φ * Real.sin α := by
      ext φ; exact Real.cos_sub φ α
    rw [hcongr, intervalIntegral.integral_add
      (Real.continuous_cos.intervalIntegrable _ _ |>.mul_const _)
      (Real.continuous_sin.intervalIntegrable _ _ |>.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_cos, integral_sin, Real.cos_zero, Real.cos_pi, Real.sin_pi, Real.sin_zero]
    ring
  rw [hs, hc]
  push_cast
  ring

private lemma integral_shifted_harmonicKernel_pi_two_pi (α : ℝ) :
    (∫ φ in Real.pi..(2 * Real.pi),
        ((Real.sin (φ - α) : ℂ) + Complex.I * (Real.cos (φ - α) : ℂ))) =
      -(2 * ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ))) := by
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun φ ↦ ((Real.sin (φ - α) : ℂ) + Complex.I * (Real.cos (φ - α) : ℂ)))
    Real.pi (a := (0 : ℝ)) (b := Real.pi)
  have h1 : (0 : ℝ) + Real.pi = Real.pi := zero_add _
  have h2 : Real.pi + Real.pi = 2 * Real.pi := (two_mul Real.pi).symm
  rw [h1, h2] at hcomp
  have hcongr :
      (∫ u in (0 : ℝ)..Real.pi,
          ((Real.sin (u + Real.pi - α) : ℂ) + Complex.I * (Real.cos (u + Real.pi - α) : ℂ))) =
        ∫ u in (0 : ℝ)..Real.pi,
          -(((Real.sin (u - α) : ℂ) + Complex.I * (Real.cos (u - α) : ℂ))) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have heq : u + Real.pi - α = (u - α) + Real.pi := by ring
    rw [heq, Real.sin_add_pi, Real.cos_add_pi]
    push_cast
    ring
  rw [← hcomp, hcongr, intervalIntegral.integral_neg, integral_shifted_harmonicKernel_zero_pi]

/-- Exact sinusoidal-input describing function of the symmetric two-state hysteresis relay
`Optimization.Control.hysteresisRelayWave M β` for `β ∈ [-1, 1]`. -/
theorem describingFunction_hysteresisRelayWave {M β A : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    describingFunction (hysteresisRelayWave M β) A = hysteresisRelayDF M β A := by
  set α := Real.arcsin β
  let f : ℝ → ℂ := fun θ ↦ (hysteresisRelayWave M β θ : ℂ) * harmonicKernel θ
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    simp only [f, periodic_hysteresisRelayWave M β θ, periodic_harmonicKernel θ]
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
      ∫ θ in (-α)..(-α + 2 * Real.pi), f θ := by
    simpa using (hf_per.intervalIntegral_add_eq 0 (-α))
  let g : ℝ → ℂ := fun φ ↦
    ((M * Real.sign (Real.sin φ) : ℝ) : ℂ) *
      ((Real.sin (φ - α) : ℂ) + Complex.I * (Real.cos (φ - α) : ℂ))
  have hsub : (∫ θ in (-α)..(-α + 2 * Real.pi), f θ) = ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
    have hcomp := intervalIntegral.integral_comp_sub_right f α (a := (0 : ℝ)) (b := 2 * Real.pi)
    have ha : (0 : ℝ) - α = -α := zero_sub α
    have hb : 2 * Real.pi - α = -α + 2 * Real.pi := by ring
    rw [ha, hb] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp [f, g, hysteresisRelayWave, harmonicKernel]
    have hcancel : φ - α + Real.arcsin β = φ := sub_add_cancel φ α
    rw [hcancel]
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    have hwave0 : (fun φ ↦ M * Real.sign (Real.sin φ)) = hysteresisRelayWave M 0 := by
      ext φ
      simp [hysteresisRelayWave]
    have hsign_int : IntervalIntegrable (fun φ ↦ M * Real.sign (Real.sin φ)) volume a b := by
      rw [hwave0]
      exact intervalIntegrable_hysteresisRelayWave M 0 a b
    have htrig_cont :
        Continuous (fun φ ↦ ((Real.sin (φ - α) : ℂ) + Complex.I * (Real.cos (φ - α) : ℂ))) := by
      fun_prop
    exact (intervalIntegrable_ofReal hsign_int).mul_continuousOn htrig_cont.continuousOn
  have hsplit : (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) =
      (∫ φ in (0 : ℝ)..Real.pi, g φ) + ∫ φ in Real.pi..(2 * Real.pi), g φ :=
    (intervalIntegral.integral_add_adjacent_intervals (hg_int 0 Real.pi)
      (hg_int Real.pi (2 * Real.pi))).symm
  have hae₁ :
      (∫ φ in (0 : ℝ)..Real.pi, g φ) =
        (M : ℂ) * ∫ φ in (0 : ℝ)..Real.pi,
          ((Real.sin (φ - α) : ℂ) + Complex.I * (Real.cos (φ - α) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ φ : ℝ ∂volume, φ ≠ Real.pi := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with φ hφ hmem
    rw [uIoc_of_le Real.pi_pos.le] at hmem
    have hpos : 0 < Real.sin φ :=
      Real.sin_pos_of_mem_Ioo ⟨hmem.1, lt_of_le_of_ne hmem.2 hφ⟩
    simp [g, Real.sign_of_pos hpos]
  have hae₂ :
      (∫ φ in Real.pi..(2 * Real.pi), g φ) =
        -(M : ℂ) * ∫ φ in Real.pi..(2 * Real.pi),
          ((Real.sin (φ - α) : ℂ) + Complex.I * (Real.cos (φ - α) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ φ : ℝ ∂volume, φ ≠ 2 * Real.pi := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with φ hφ hmem
    have hle : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    rw [uIoc_of_le hle] at hmem
    have hlt : φ < 2 * Real.pi := lt_of_le_of_ne hmem.2 hφ
    have hsin_neg : Real.sin φ < 0 := by
      have hpos : 0 < Real.sin (φ - Real.pi) :=
        Real.sin_pos_of_mem_Ioo ⟨by linarith [hmem.1], by linarith [hlt]⟩
      have heq : φ = (φ - Real.pi) + Real.pi := by ring
      rw [heq, Real.sin_add_pi]
      linarith
    simp [g, Real.sign_of_neg hsin_neg]
  rw [describingFunction_eq_kernel]
  change ((1 / (Real.pi * A) : ℝ) : ℂ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) = _
  rw [hshift, hsub, hsplit, hae₁, hae₂, integral_shifted_harmonicKernel_zero_pi,
    integral_shifted_harmonicKernel_pi_two_pi]
  have hcos_α : Real.cos α = Real.sqrt (1 - β ^ 2) := Real.cos_arcsin β
  have hsin_α : Real.sin α = β := Real.sin_arcsin hβ.1 hβ.2
  rw [hcos_α, hsin_α, hysteresisRelayDF]
  have hcast : ((4 * M / (Real.pi * A) : ℝ) : ℂ) =
      ((1 / (Real.pi * A) : ℝ) : ℂ) * (4 : ℂ) * (M : ℂ) := by
    push_cast
    ring
  rw [hcast]
  ring

private lemma unit_circle_hysteresis_factor {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    ((Real.sqrt (1 - β ^ 2) : ℂ) + Complex.I * (β : ℂ)) *
        ((Real.sqrt (1 - β ^ 2) : ℂ) - Complex.I * (β : ℂ)) = 1 := by
  have h1 : 0 ≤ 1 - β ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hsq : (Real.sqrt (1 - β ^ 2)) ^ 2 + β ^ 2 = 1 := by
    rw [Real.sq_sqrt h1]
    ring
  calc
    ((Real.sqrt (1 - β ^ 2) : ℂ) + Complex.I * (β : ℂ)) *
        ((Real.sqrt (1 - β ^ 2) : ℂ) - Complex.I * (β : ℂ))
      = ((Real.sqrt (1 - β ^ 2)) ^ 2 + β ^ 2 : ℝ) := by
        push_cast
        ring_nf
        simp [Complex.I_sq]
    _ = 1 := by exact_mod_cast hsq

/-- For `M ≠ 0`, `A ≠ 0`, and `β ∈ [-1, 1]`, the two-state relay describing function is nonzero. -/
theorem hysteresisRelayDF_ne_zero {M β A : ℝ} (hM : M ≠ 0) (hA : A ≠ 0)
    (hβ : β ∈ Icc (-1 : ℝ) 1) :
    hysteresisRelayDF M β A ≠ 0 := by
  rw [hysteresisRelayDF]
  refine mul_ne_zero ?_ ?_
  · exact Complex.ofReal_ne_zero.mpr
      (div_ne_zero (mul_ne_zero four_ne_zero hM) (mul_ne_zero Real.pi_ne_zero hA))
  · intro hzero
    have h := unit_circle_hysteresis_factor hβ
    rw [hzero, zero_mul] at h
    exact zero_ne_one h

/-- Negative reciprocal of the symmetric two-state hysteresis relay describing function:
$$-N_{\mathrm{hyst}}(M, \beta, A)^{-1} = \frac{\pi A}{4M}\bigl(-\sqrt{1 - \beta^2} + i\beta\bigr).$$
-/
theorem neg_inv_hysteresisRelayDF {M β A : ℝ} (hM : M ≠ 0) (hA : A ≠ 0)
    (hβ : β ∈ Icc (-1 : ℝ) 1) :
    -(hysteresisRelayDF M β A)⁻¹ =
      ((Real.pi * A / (4 * M) : ℝ) : ℂ) *
        (-(Real.sqrt (1 - β ^ 2) : ℂ) + Complex.I * (β : ℂ)) := by
  have hunit := unit_circle_hysteresis_factor hβ
  have hpref : (4 * M / (Real.pi * A)) * (Real.pi * A / (4 * M)) = 1 := by
    field_simp [Real.pi_ne_zero]
  have hprod :
      hysteresisRelayDF M β A *
        -(((Real.pi * A / (4 * M) : ℝ) : ℂ) *
          (-(Real.sqrt (1 - β ^ 2) : ℂ) + Complex.I * (β : ℂ))) = 1 := by
    rw [hysteresisRelayDF]
    calc
      ((4 * M / (Real.pi * A) : ℝ) : ℂ) * ((Real.sqrt (1 - β ^ 2) : ℂ) + Complex.I * (β : ℂ)) *
          -(((Real.pi * A / (4 * M) : ℝ) : ℂ) *
            (-(Real.sqrt (1 - β ^ 2) : ℂ) + Complex.I * (β : ℂ)))
        = (((4 * M / (Real.pi * A)) * (Real.pi * A / (4 * M)) : ℝ) : ℂ) *
            (((Real.sqrt (1 - β ^ 2) : ℂ) + Complex.I * (β : ℂ)) *
              ((Real.sqrt (1 - β ^ 2) : ℂ) - Complex.I * (β : ℂ))) := by
          push_cast
          ring
      _ = 1 := by rw [hpref, hunit]; simp
  have hinv : (hysteresisRelayDF M β A)⁻¹ =
      -(((Real.pi * A / (4 * M) : ℝ) : ℂ) *
        (-(Real.sqrt (1 - β ^ 2) : ℂ) + Complex.I * (β : ℂ))) :=
    inv_eq_of_mul_eq_one_right hprod
  rw [hinv, neg_neg]

/-- Clockwise Nyquist ray angle identity for `β ∈ (-1, 1)`:
$$\arctan\!\left(-\frac{\beta}{\sqrt{1 - \beta^2}}\right) = -\arcsin\beta.$$ -/
theorem arctan_neg_div_sqrt_eq_neg_arcsin {β : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) :
    Real.arctan (-β / Real.sqrt (1 - β ^ 2)) = -Real.arcsin β := by
  rw [neg_div, Real.arctan_neg, ← Real.arcsin_eq_arctan hβ]

end HysteresisRelays

/-! ### Complex harmonic balance equation -/

section HarmonicBalance

/-- A pair `(A, ω)` of amplitude `A` and angular frequency `ω` satisfies the first-harmonic
*harmonic balance equation* for describing function `N : ℝ → ℂ` and linear frequency response
`G : ℝ → ℂ` if `N A * G ω + 1 = 0`. -/
def IsHarmonicBalanceSol (N G : ℝ → ℂ) (A ω : ℝ) : Prop :=
  N A * G ω + 1 = 0

/-- Definitional unfolding of `Optimization.Control.IsHarmonicBalanceSol`. -/
theorem isHarmonicBalanceSol_def (N G : ℝ → ℂ) (A ω : ℝ) :
    IsHarmonicBalanceSol N G A ω ↔ N A * G ω + 1 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isHarmonicBalanceSol_iff {N G : ℝ → ℂ} {A ω : ℝ} :
    IsHarmonicBalanceSol N G A ω ↔ N A * G ω + 1 = 0 :=
  Iff.rfl

/-- For any describing function satisfying `N A = C / A` at amplitude `A > 0`, the complex harmonic
balance equation `N A * G ω + 1 = 0` is equivalent to the phase-balance condition
`(C * G ω).im = 0`, the negative real-part condition `(C * G ω).re < 0`, and the modulus formula
`A = ‖C‖ * ‖G ω‖`. -/
theorem isHarmonicBalanceSol_div_iff {N G : ℝ → ℂ} {C : ℂ} {A ω : ℝ}
    (hA : 0 < A) (hN : N A = C / (A : ℂ)) :
    IsHarmonicBalanceSol N G A ω ↔
      (C * G ω).im = 0 ∧ (C * G ω).re < 0 ∧ A = ‖C‖ * ‖G ω‖ := by
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  rw [isHarmonicBalanceSol_iff, hN]
  have heq : C / (A : ℂ) * G ω + 1 = 0 ↔ C * G ω = -(A : ℂ) := by
    constructor
    · intro h
      have hmul : (C / (A : ℂ) * G ω + 1) * (A : ℂ) = 0 * (A : ℂ) :=
        congrArg (fun z : ℂ ↦ z * (A : ℂ)) h
      have hdiv : C / (A : ℂ) * G ω * (A : ℂ) = C * G ω := by field_simp [hAC]
      rw [add_mul, hdiv, one_mul, zero_mul] at hmul
      exact eq_neg_of_add_eq_zero_left hmul
    · intro h
      rw [div_mul_eq_mul_div, h, neg_div, div_self hAC, neg_add_cancel]
  rw [heq]
  constructor
  · intro hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hz, Complex.neg_im, Complex.ofReal_im, neg_zero]
    · rw [hz, Complex.neg_re, Complex.ofReal_re]
      linarith
    · rw [← norm_mul, hz, norm_neg, Complex.norm_of_nonneg hA.le]
  · rintro ⟨him, hre, hnorm⟩
    have hz_eq : C * G ω = ((C * G ω).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hnorm_z : ‖C * G ω‖ = -(C * G ω).re := by
      conv_lhs => rw [hz_eq]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre]
    have hA_re : (C * G ω).re = -A := by
      rw [← norm_mul, hnorm_z] at hnorm
      linarith
    rw [hz_eq, hA_re, Complex.ofReal_neg]

/-- Under `N A = C / A` and `0 < A`, any harmonic balance solution satisfies
`A = -(C * G ω).re`. -/
theorem eq_neg_re_of_isHarmonicBalanceSol_div {N G : ℝ → ℂ} {C : ℂ} {A ω : ℝ}
    (hA : 0 < A) (hN : N A = C / (A : ℂ)) (hsol : IsHarmonicBalanceSol N G A ω) :
    A = -(C * G ω).re := by
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  rw [isHarmonicBalanceSol_iff, hN] at hsol
  have hmul : (C / (A : ℂ) * G ω + 1) * (A : ℂ) = 0 * (A : ℂ) :=
    congrArg (fun z : ℂ ↦ z * (A : ℂ)) hsol
  have hdiv : C / (A : ℂ) * G ω * (A : ℂ) = C * G ω := by field_simp [hAC]
  rw [add_mul, hdiv, one_mul, zero_mul] at hmul
  have hz : C * G ω = -(A : ℂ) := eq_neg_of_add_eq_zero_left hmul
  rw [hz, Complex.neg_re, Complex.ofReal_re, neg_neg]

end HarmonicBalance

end Optimization.Control
