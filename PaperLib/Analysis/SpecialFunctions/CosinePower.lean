module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Real Cosine-Power Beta Integrals, Fourier Orthogonality, and Linear Independence

This module establishes three foundational real-analytic results for real powers of cosine
$\theta \mapsto (\cos \theta)^\alpha$ on $(-\pi/2, \pi/2)$:

1. **Cosine-power Beta integrals**: for every $\alpha > -1$, $(\cos \theta)^\alpha$ is
   integrable on $(-\pi/2, \pi/2)$ and on every subinterval of $[-\pi/2, \pi/2]$, with exact
   values expressed via Euler's beta function `ProbabilityTheory.beta`, together with rescaled
   and compactly supported full-line forms and concrete half-integer beta evaluations.
2. **Fourier cosine orthogonality at shifted frequency $\alpha + 2$**: for every $\alpha > -1$,
   $(\cos \theta)^\alpha$ is orthogonal on $[-\pi/2, \pi/2]$ to $\sin(\omega \theta)$ for every
   $\omega \in \mathbb{R}$ and to $\cos((\alpha + 2)\theta)$ (proved directly via the elementary
   antiderivative $(\cos \theta)^{\alpha + 1}\sin((\alpha + 1)\theta) / (\alpha + 1)$), yielding
   shifted full-line orthogonality against $\sin x$ and $\cos x$ and a non-vanishing sharpness
   witness at frequency $0$.
3. **Second derivative and linear independence**: explicit first and second derivatives of
   $\theta \mapsto (\cos \theta)^\gamma$ on $(-\pi/2, \pi/2)$, and linear independence of
   distinct real powers $\{(\cos \theta)^r : r \in s\}$ on $(-\pi/2, \pi/2)$ with two- and
   three-term corollaries.

## Main declarations

* `ProbabilityTheory.beta_three_halves_one_half`,
  `ProbabilityTheory.beta_one_one_half`, `ProbabilityTheory.beta_five_halves_one_half`,
  `ProbabilityTheory.beta_seven_halves_one_half`: concrete evaluations of
  `ProbabilityTheory.beta` at $(3/2, 1/2)$, $(1, 1/2)$, $(5/2, 1/2)$, and
  $(7/2, 1/2)$.
* `Real.integrableOn_cos_rpow_Ioo`, `Real.intervalIntegrable_cos_rpow`,
  `Real.integral_cos_rpow_neg_pi_div_two_pi_div_two`, `Real.integral_cos_rpow_zero_pi_div_two`,
  `Real.integral_cos_div_rpow_neg_pi_mul_div_two`,
  `Real.integrable_ite_abs_sub_le_cos_div_rpow`, `Real.integral_ite_abs_sub_le_cos_div_rpow`:
  integrability and Beta evaluations of $(\cos \theta)^\alpha$ and its rescaled compactly
  supported profiles for $\alpha > -1$.
* `Real.intervalIntegrable_cos_rpow_mul_sin`, `Real.intervalIntegrable_cos_rpow_mul_cos`,
  `Real.integral_cos_rpow_mul_sin_eq_zero`, `Real.integral_cos_rpow_mul_cos_add_two_eq_zero`,
  `Real.integral_cos_rpow_mul_cos_add_two_zero_pi_div_two`,
  `Real.integral_ite_abs_sub_le_cos_div_rpow_mul_sin_eq_zero`,
  `Real.integral_ite_abs_sub_le_cos_div_rpow_mul_cos_eq_zero`,
  `Real.integral_cos_rpow_mul_cos_zero_pos`: Fourier orthogonality of $(\cos \theta)^\alpha$
  against $\sin(\omega \theta)$ and $\cos((\alpha + 2)\theta)$, shifted full-line forms, and
  positivity at frequency $0$.
* `Real.hasDerivAt_cos_rpow`, `Real.hasDerivAt_deriv_cos_rpow`, `Real.linearIndependent_cos_rpow`,
  `Real.eq_zero_of_sum_two_cos_rpow_eq_zero`, `Real.eq_zero_of_sum_three_cos_rpow_eq_zero`:
  first and second derivatives of $(\cos \theta)^\gamma$ and linear independence of distinct
  cosine powers on $(-\pi/2, \pi/2)$.

## References

* Saulius Norvidas, *On large sieve inequalities involving pth powers of trigonometric
  polynomials*, arXiv:2209.12294 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-- Euler's beta function at `(3 / 2, 1 / 2)` equals `π / 2`. -/
theorem beta_three_halves_one_half : beta (3 / 2) (1 / 2) = Real.pi / 2 := by
  have h := beta_add_one_left (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, beta_one_half_one_half] at h; linarith

/-- Euler's beta function at `(1, 1 / 2)` equals `2`. -/
theorem beta_one_one_half : beta 1 (1 / 2) = 2 := by
  rw [beta_one_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num

/-- Euler's beta function at `(5 / 2, 1 / 2)` equals `3 * π / 8`. -/
theorem beta_five_halves_one_half : beta (5 / 2) (1 / 2) = 3 * Real.pi / 8 := by
  have h := beta_add_one_left (a := (3 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, beta_three_halves_one_half] at h; linarith

/-- Euler's beta function at `(7 / 2, 1 / 2)` equals `5 * π / 16`. -/
theorem beta_seven_halves_one_half : beta (7 / 2) (1 / 2) = 5 * Real.pi / 16 := by
  have h := beta_add_one_left (a := (5 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num, beta_five_halves_one_half] at h; linarith

end ProbabilityTheory

namespace Real

/-! ### Part 1: Cosine-power Beta integrals -/

private lemma cos_pos_of_mem_Ioo_neg_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩

private lemma image_sin_Ioo_neg_pi_div_two_pi_div_two :
    Real.sin '' Ioo (-Real.pi / 2) (Real.pi / 2) = Ioo (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨?_, ?_⟩
    · have h1 := Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.1], hθ.2.le⟩ (by linarith [hθ.1])
      simpa [Real.sin_neg, Real.sin_pi_div_two] using h1
    · have h2 := Real.strictMonoOn_sin ⟨by linarith [hθ.1], hθ.2.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
      simpa [Real.sin_pi_div_two] using h2
  · intro hx
    refine ⟨Real.arcsin x, ⟨?_, ?_⟩, Real.sin_arcsin hx.1.le hx.2.le⟩
    · rw [neg_div, ← Real.arcsin_neg_one]
      exact Real.strictMonoOn_arcsin ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    · rw [← Real.arcsin_one]
      exact Real.strictMonoOn_arcsin ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2

private lemma abs_cos_smul_one_sub_sin_sq_rpow (α : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    |Real.cos θ| • (1 - Real.sin θ ^ 2) ^ ((α + 1) / 2 - 1) = (Real.cos θ) ^ α := by
  have hcos : 0 < Real.cos θ := cos_pos_of_mem_Ioo_neg_pi_div_two hθ
  have hsq : 1 - Real.sin θ ^ 2 = Real.cos θ ^ (2 : ℝ) := by rw [Real.rpow_two, Real.cos_sq']
  rw [smul_eq_mul, abs_of_pos hcos, hsq, ← Real.rpow_mul hcos.le,
    show (2 : ℝ) * ((α + 1) / 2 - 1) = α - 1 by ring, mul_comm,
    ← Real.rpow_add_one hcos.ne', sub_add_cancel]

/-- For every `α > -1`, the cosine power `θ ↦ (Real.cos θ) ^ α` is integrable on
`(-π / 2, π / 2)`. -/
theorem integrableOn_cos_rpow_Ioo {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun θ : ℝ ↦ (Real.cos θ) ^ α) (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  have hinj : InjOn Real.sin (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
    rw [neg_div]; exact Real.strictMonoOn_sin.injOn.mono Ioo_subset_Icc_self
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt) hinj
    (fun x : ℝ ↦ (1 - x ^ 2) ^ ((α + 1) / 2 - 1))).1 (by
      rw [image_sin_Ioo_neg_pi_div_two_pi_div_two]
      exact TauCeti.integrableOn_Ioo_one_sub_sq_rpow (by linarith))
  exact h.congr_fun (fun θ hθ ↦ abs_cos_smul_one_sub_sin_sq_rpow α hθ) measurableSet_Ioo

/-- For every `α > -1`, the cosine power `θ ↦ (Real.cos θ) ^ α` is interval integrable between
any two points `u, v ∈ [-π / 2, π / 2]`. -/
theorem intervalIntegrable_cos_rpow {α : ℝ} (hα : -1 < α) {u v : ℝ}
    (hu : u ∈ Icc (-Real.pi / 2) (Real.pi / 2))
    (hv : v ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ α) volume u v := by
  have hall : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ α) volume
      (-Real.pi / 2) (Real.pi / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).2
      (integrableOn_cos_rpow_Ioo hα)
  refine hall.mono_set (uIcc_subset_uIcc ?_ ?_) <;>
    rw [uIcc_of_le (by linarith [Real.pi_pos])]
  exacts [hu, hv]

/-- For every `α > -1`, the integral of `(Real.cos θ) ^ α` over `[-π / 2, π / 2]` equals
`ProbabilityTheory.beta ((α + 1) / 2) (1 / 2)`. -/
theorem integral_cos_rpow_neg_pi_div_two_pi_div_two {α : ℝ} (hα : -1 < α) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ α =
      ProbabilityTheory.beta ((α + 1) / 2) (1 / 2) := by
  have hinj : InjOn Real.sin (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
    rw [neg_div]; exact Real.strictMonoOn_sin.injOn.mono Ioo_subset_Icc_self
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt) hinj
    (fun x : ℝ ↦ (1 - x ^ 2) ^ ((α + 1) / 2 - 1))
  rw [image_sin_Ioo_neg_pi_div_two_pi_div_two,
    TauCeti.integral_Ioo_one_sub_sq_rpow (by linarith : 0 < (α + 1) / 2),
    ProbabilityTheory.beta_comm,
    setIntegral_congr_fun measurableSet_Ioo
      (fun θ hθ ↦ abs_cos_smul_one_sub_sin_sq_rpow α hθ),
    setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at h
  exact h.symm

/-- For every `α > -1`, the integral of `(Real.cos θ) ^ α` over `[0, π / 2]` equals
`(1 / 2) * ProbabilityTheory.beta ((α + 1) / 2) (1 / 2)`. -/
theorem integral_cos_rpow_zero_pi_div_two {α : ℝ} (hα : -1 < α) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ α =
      (1 / 2) * ProbabilityTheory.beta ((α + 1) / 2) (1 / 2) := by
  have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ α) volume (-Real.pi / 2) 0 :=
    intervalIntegrable_cos_rpow hα ⟨le_rfl, by linarith⟩ ⟨by linarith, hpi⟩
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ α) volume 0 (Real.pi / 2) :=
    intervalIntegrable_cos_rpow hα ⟨by linarith, hpi⟩ ⟨by linarith, le_rfl⟩
  have hsym : (∫ θ in (-Real.pi / 2)..(0 : ℝ), (Real.cos θ) ^ α) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ α := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi / 2)
      (fun θ : ℝ ↦ (Real.cos θ) ^ α)
    simp only [Real.cos_neg, neg_zero] at hcomp
    rw [show -(Real.pi / 2) = -Real.pi / 2 by ring] at hcomp; exact hcomp.symm
  have htot := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [hsym, integral_cos_rpow_neg_pi_div_two_pi_div_two hα] at htot; linarith

/-- Rescaled cosine-power Beta integral: for `0 < ℓ` and `-1 < α`, the integral of
`(Real.cos (x / ℓ)) ^ α` over `[-π * ℓ / 2, π * ℓ / 2]` equals
`ℓ * ProbabilityTheory.beta ((α + 1) / 2) (1 / 2)`. -/
theorem integral_cos_div_rpow_neg_pi_mul_div_two {α ℓ : ℝ} (hα : -1 < α) (hℓ : 0 < ℓ) :
    ∫ x in (-Real.pi * ℓ / 2)..(Real.pi * ℓ / 2), (Real.cos (x / ℓ)) ^ α =
      ℓ * ProbabilityTheory.beta ((α + 1) / 2) (1 / 2) := by
  have h := intervalIntegral.integral_comp_div
    (a := -Real.pi * ℓ / 2) (b := Real.pi * ℓ / 2)
    (fun θ : ℝ ↦ (Real.cos θ) ^ α) hℓ.ne'
  rwa [show (-Real.pi * ℓ / 2) / ℓ = -Real.pi / 2 by field_simp,
    show (Real.pi * ℓ / 2) / ℓ = Real.pi / 2 by field_simp,
    smul_eq_mul, integral_cos_rpow_neg_pi_div_two_pi_div_two hα] at h

private lemma ite_abs_le_eq_indicator (L : ℝ) (f : ℝ → ℝ) :
    (fun y : ℝ ↦ if |y| ≤ L then f y else 0) = (Icc (-L) L).indicator f := by
  ext y
  by_cases hy : |y| ≤ L
  · rw [ite_eq_left hy, indicator_of_mem (abs_le.1 hy)]
  · rw [ite_eq_right hy, indicator_of_notMem (mt abs_le.2 hy)]

/-- Change-of-variables bridge turning a compactly supported shifted cosine-power integral on `ℝ`
weighted by `g` into an interval integral on `[-π / 2, π / 2]`. -/
private lemma integral_ite_abs_sub_le_cos_div_rpow_mul {α ℓ : ℝ} (hℓ : 0 < ℓ) (x₀ : ℝ)
    (g : ℝ → ℝ) :
    ∫ x : ℝ, (if |x - x₀| ≤ Real.pi * ℓ / 2
      then (Real.cos ((x - x₀) / ℓ)) ^ α else 0) * g x =
      ℓ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ α * g (x₀ + ℓ * θ) := by
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x : ℝ ↦ (if |x - x₀| ≤ Real.pi * ℓ / 2 then
      (Real.cos ((x - x₀) / ℓ)) ^ α else 0) * g x) x₀
  simp only [add_sub_cancel_right] at hshift
  rw [← hshift]
  have hmul_ite : (fun y : ℝ ↦
      (if |y| ≤ Real.pi * ℓ / 2 then (Real.cos (y / ℓ)) ^ α else 0) * g (y + x₀)) =
      fun y : ℝ ↦
        if |y| ≤ Real.pi * ℓ / 2 then (Real.cos (y / ℓ)) ^ α * g (y + x₀) else 0 := by
    ext y; split_ifs <;> simp
  rw [hmul_ite, ite_abs_le_eq_indicator, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos])]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (a := -Real.pi / 2) (b := Real.pi / 2)
    (fun y : ℝ ↦ (Real.cos (y / ℓ)) ^ α * g (y + x₀)) hℓ.ne'
  rw [show ℓ * (-Real.pi / 2) = -(Real.pi * ℓ / 2) by ring,
    show ℓ * (Real.pi / 2) = Real.pi * ℓ / 2 by ring, smul_eq_mul] at hcomp
  have heq : ∫ x in (-(Real.pi * ℓ / 2))..(Real.pi * ℓ / 2),
      (Real.cos (x / ℓ)) ^ α * g (x + x₀) =
      ℓ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (Real.cos (ℓ * θ / ℓ)) ^ α * g (ℓ * θ + x₀) := by
    rw [hcomp, mul_inv_cancel_left₀ hℓ.ne']
  rw [heq]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [mul_div_cancel_left₀ θ hℓ.ne', add_comm]

/-- For `0 < ℓ`, `-1 < α`, and any center `x₀ : ℝ`, the compactly supported cosine-power
profile is integrable on `ℝ`. -/
theorem integrable_ite_abs_sub_le_cos_div_rpow {α ℓ : ℝ} (hα : -1 < α) (hℓ : 0 < ℓ)
    (x₀ : ℝ) :
    Integrable fun x : ℝ ↦
      if |x - x₀| ≤ Real.pi * ℓ / 2 then (Real.cos ((x - x₀) / ℓ)) ^ α else 0 := by
  have hint : IntervalIntegrable (fun y : ℝ ↦ (Real.cos (y / ℓ)) ^ α) volume
      (-(Real.pi * ℓ / 2)) (Real.pi * ℓ / 2) := by
    have hbase := intervalIntegrable_cos_rpow hα
      ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hscaled := hbase.comp_mul_right (c := ℓ⁻¹)
    rw [show (-Real.pi / 2) / ℓ⁻¹ = -(Real.pi * ℓ / 2) by field_simp [hℓ.ne'],
      show (Real.pi / 2) / ℓ⁻¹ = Real.pi * ℓ / 2 by field_simp [hℓ.ne']] at hscaled
    simpa only [div_eq_mul_inv] using hscaled
  have hIcc : IntegrableOn (fun y : ℝ ↦ (Real.cos (y / ℓ)) ^ α)
      (Icc (-(Real.pi * ℓ / 2)) (Real.pi * ℓ / 2)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by nlinarith [Real.pi_pos])).1 hint
  have hind : Integrable (fun y : ℝ ↦
      if |y| ≤ Real.pi * ℓ / 2 then (Real.cos (y / ℓ)) ^ α else 0) := by
    rw [ite_abs_le_eq_indicator]
    exact hIcc.integrable_indicator measurableSet_Icc
  simpa using hind.comp_sub_right x₀

/-- Full-line Beta integral for the compactly supported shifted cosine-power profile:
for `0 < ℓ`, `-1 < α`, and any `x₀ : ℝ`, the integral over `ℝ` equals
`ℓ * ProbabilityTheory.beta ((α + 1) / 2) (1 / 2)`. -/
theorem integral_ite_abs_sub_le_cos_div_rpow {α ℓ : ℝ} (hα : -1 < α) (hℓ : 0 < ℓ)
    (x₀ : ℝ) :
    ∫ x : ℝ, (if |x - x₀| ≤ Real.pi * ℓ / 2
      then (Real.cos ((x - x₀) / ℓ)) ^ α else 0) =
      ℓ * ProbabilityTheory.beta ((α + 1) / 2) (1 / 2) := by
  have h := integral_ite_abs_sub_le_cos_div_rpow_mul (α := α) hℓ x₀ (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  rw [h, integral_cos_rpow_neg_pi_div_two_pi_div_two hα]

/-! ### Part 2: Fourier cosine orthogonality at shifted frequency `α + 2` -/

/-- For `-1 < α` and any `ω : ℝ`, `(Real.cos θ) ^ α * Real.sin (ω * θ)` is interval
integrable between any two points of `[-π / 2, π / 2]`. -/
theorem intervalIntegrable_cos_rpow_mul_sin {α : ℝ} (hα : -1 < α) (ω : ℝ) {u v : ℝ}
    (hu : u ∈ Icc (-Real.pi / 2) (Real.pi / 2))
    (hv : v ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ α * Real.sin (ω * θ)) volume u v :=
  (intervalIntegrable_cos_rpow hα hu hv).mul_continuousOn (by fun_prop)

/-- For `-1 < α` and any `ω : ℝ`, `(Real.cos θ) ^ α * Real.cos (ω * θ)` is interval
integrable between any two points of `[-π / 2, π / 2]`. -/
theorem intervalIntegrable_cos_rpow_mul_cos {α : ℝ} (hα : -1 < α) (ω : ℝ) {u v : ℝ}
    (hu : u ∈ Icc (-Real.pi / 2) (Real.pi / 2))
    (hv : v ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ α * Real.cos (ω * θ)) volume u v :=
  (intervalIntegrable_cos_rpow hα hu hv).mul_continuousOn (by fun_prop)

/-- Oddness orthogonality: for all `α, ω : ℝ`, the integral of
`(Real.cos θ) ^ α * Real.sin (ω * θ)` over `[-π / 2, π / 2]` vanishes. For `-1 < α`, the
integrand is genuinely integrable by `Real.intervalIntegrable_cos_rpow_mul_sin`. -/
theorem integral_cos_rpow_mul_sin_eq_zero (α ω : ℝ) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ α * Real.sin (ω * θ) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi / 2) (b := Real.pi / 2)
    (fun θ : ℝ ↦ (Real.cos θ) ^ α * Real.sin (ω * θ))
  rw [show -(-Real.pi / 2) = Real.pi / 2 by ring,
    show -(Real.pi / 2) = -Real.pi / 2 by ring] at h
  have hneg : (fun θ : ℝ ↦ (Real.cos (-θ)) ^ α * Real.sin (ω * -θ)) =
      fun θ : ℝ ↦ -((Real.cos θ) ^ α * Real.sin (ω * θ)) := by
    ext θ; rw [Real.cos_neg, mul_neg, Real.sin_neg, mul_neg]
  rw [hneg, intervalIntegral.integral_neg] at h
  linarith

/-- Primitive of `(Real.cos θ) ^ α * Real.cos ((α + 2) * θ)` on `(-π / 2, π / 2)`. -/
private lemma hasDerivAt_cos_rpow_add_one_mul_sin_div {α θ : ℝ} (hα : -1 < α)
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt
      (fun t : ℝ ↦ (Real.cos t) ^ (α + 1) * Real.sin ((α + 1) * t) / (α + 1))
      ((Real.cos θ) ^ α * Real.cos ((α + 2) * θ)) θ := by
  have hα1 : α + 1 ≠ 0 := by linarith
  have hcos : 0 < Real.cos θ := cos_pos_of_mem_Ioo_neg_pi_div_two hθ
  have h1 : HasDerivAt (fun t : ℝ ↦ (Real.cos t) ^ (α + 1))
      ((α + 1) * (Real.cos θ) ^ α * (-Real.sin θ)) θ :=
    ((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hcos.ne')).comp θ
      (Real.hasDerivAt_cos θ)).congr_deriv (by rw [add_sub_cancel_right])
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin ((α + 1) * t))
      (Real.cos ((α + 1) * θ) * (α + 1)) θ :=
    (Real.hasDerivAt_sin ((α + 1) * θ)).comp θ
      (by simpa using (hasDerivAt_id θ).const_mul (α + 1))
  refine ((h1.mul h2).div_const (α + 1)).congr_deriv ?_
  have hpow : (Real.cos θ) ^ (α + 1) = (Real.cos θ) ^ α * Real.cos θ :=
    Real.rpow_add_one hcos.ne' α
  have htrig : Real.cos ((α + 2) * θ) =
      Real.cos θ * Real.cos ((α + 1) * θ) - Real.sin θ * Real.sin ((α + 1) * θ) := by
    rw [show (α + 2) * θ = θ + (α + 1) * θ by ring, Real.cos_add]
  rw [hpow, htrig]
  field_simp [hα1]
  ring

private lemma continuousOn_cos_rpow_add_one_mul_sin_div {α : ℝ} (hα : -1 < α)
    (s : Set ℝ) :
    ContinuousOn
      (fun t : ℝ ↦ (Real.cos t) ^ (α + 1) * Real.sin ((α + 1) * t) / (α + 1)) s :=
  ((Real.continuous_cos.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
    (by fun_prop)).div_const (α + 1)

/-- Shifted-frequency Fourier cosine orthogonality on `[-π / 2, π / 2]`: for every `α > -1`,
`∫ θ in (-π / 2)..(π / 2), (Real.cos θ) ^ α * Real.cos ((α + 2) * θ) = 0`. -/
theorem integral_cos_rpow_mul_cos_add_two_eq_zero {α : ℝ} (hα : -1 < α) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (Real.cos θ) ^ α * Real.cos ((α + 2) * θ) = 0 := by
  have hα1 : α + 1 ≠ 0 := by linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ Real.pi / 2)
    (continuousOn_cos_rpow_add_one_mul_sin_div hα _)
    (fun θ hθ ↦ hasDerivAt_cos_rpow_add_one_mul_sin_div hα hθ)
    (intervalIntegrable_cos_rpow_mul_cos hα (α + 2)
      ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩)
  rw [hftc, show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg,
    Real.cos_pi_div_two, Real.zero_rpow hα1]
  ring

/-- Half-interval shifted-frequency Fourier cosine orthogonality on `[0, π / 2]`: for every
`α > -1`, `∫ θ in 0..(π / 2), (Real.cos θ) ^ α * Real.cos ((α + 2) * θ) = 0`. -/
theorem integral_cos_rpow_mul_cos_add_two_zero_pi_div_two {α : ℝ} (hα : -1 < α) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.cos θ) ^ α * Real.cos ((α + 2) * θ) = 0 := by
  have hα1 : α + 1 ≠ 0 := by linarith
  have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi
    (continuousOn_cos_rpow_add_one_mul_sin_div hα _)
    (fun θ hθ ↦ hasDerivAt_cos_rpow_add_one_mul_sin_div hα ⟨by linarith [hθ.1], hθ.2⟩)
    (intervalIntegrable_cos_rpow_mul_cos hα (α + 2)
      ⟨by linarith, hpi⟩ ⟨by linarith, le_rfl⟩)
  rw [hftc, Real.cos_pi_div_two, Real.zero_rpow hα1, mul_zero, Real.sin_zero]
  ring

private lemma integral_cos_rpow_mul_lincomb_eq_zero {α : ℝ} (hα : -1 < α) (c₁ c₂ : ℝ) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (c₁ * ((Real.cos θ) ^ α * Real.cos ((α + 2) * θ)) +
        c₂ * ((Real.cos θ) ^ α * Real.sin ((α + 2) * θ))) = 0 := by
  have h1 := (intervalIntegrable_cos_rpow_mul_cos hα (α + 2)
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩).const_mul c₁
  have h2 := (intervalIntegrable_cos_rpow_mul_sin hα (α + 2)
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩).const_mul c₂
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_rpow_mul_cos_add_two_eq_zero hα,
    integral_cos_rpow_mul_sin_eq_zero α (α + 2)]
  ring

/-- Full-line shifted sine orthogonality: for every `α > -1` and `x₀ : ℝ`, the compactly
supported cosine-power profile of half-width `π * (α + 2) / 2` centered at `x₀` is orthogonal
to `Real.sin` on `ℝ`. -/
theorem integral_ite_abs_sub_le_cos_div_rpow_mul_sin_eq_zero {α : ℝ} (hα : -1 < α)
    (x₀ : ℝ) :
    ∫ x : ℝ, (if |x - x₀| ≤ Real.pi * (α + 2) / 2
      then (Real.cos ((x - x₀) / (α + 2))) ^ α else 0) * Real.sin x = 0 := by
  rw [integral_ite_abs_sub_le_cos_div_rpow_mul (by linarith : 0 < α + 2) x₀ Real.sin]
  have hsin : (fun θ : ℝ ↦ (Real.cos θ) ^ α * Real.sin (x₀ + (α + 2) * θ)) =
      fun θ : ℝ ↦ Real.sin x₀ * ((Real.cos θ) ^ α * Real.cos ((α + 2) * θ)) +
        Real.cos x₀ * ((Real.cos θ) ^ α * Real.sin ((α + 2) * θ)) := by
    ext θ; rw [Real.sin_add]; ring
  rw [hsin, integral_cos_rpow_mul_lincomb_eq_zero hα, mul_zero]

/-- Full-line shifted cosine orthogonality: for every `α > -1` and `x₀ : ℝ`, the compactly
supported cosine-power profile of half-width `π * (α + 2) / 2` centered at `x₀` is orthogonal
to `Real.cos` on `ℝ`. -/
theorem integral_ite_abs_sub_le_cos_div_rpow_mul_cos_eq_zero {α : ℝ} (hα : -1 < α)
    (x₀ : ℝ) :
    ∫ x : ℝ, (if |x - x₀| ≤ Real.pi * (α + 2) / 2
      then (Real.cos ((x - x₀) / (α + 2))) ^ α else 0) * Real.cos x = 0 := by
  rw [integral_ite_abs_sub_le_cos_div_rpow_mul (by linarith : 0 < α + 2) x₀ Real.cos]
  have hcos : (fun θ : ℝ ↦ (Real.cos θ) ^ α * Real.cos (x₀ + (α + 2) * θ)) =
      fun θ : ℝ ↦ Real.cos x₀ * ((Real.cos θ) ^ α * Real.cos ((α + 2) * θ)) +
        (-Real.sin x₀) * ((Real.cos θ) ^ α * Real.sin ((α + 2) * θ)) := by
    ext θ; rw [Real.cos_add]; ring
  rw [hcos, integral_cos_rpow_mul_lincomb_eq_zero hα, mul_zero]

/-- Non-vanishing sharpness witness for cosine-power Fourier orthogonality: at frequency `0`,
the integral of `(Real.cos θ) ^ α * Real.cos (0 * θ)` over `[-π / 2, π / 2]` is strictly
positive for every `α > -1`. -/
theorem integral_cos_rpow_mul_cos_zero_pos {α : ℝ} (hα : -1 < α) :
    0 < ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ α * Real.cos (0 * θ) := by
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [integral_cos_rpow_neg_pi_div_two_pi_div_two hα]
  exact ProbabilityTheory.beta_pos (by linarith) (by norm_num)

/-! ### Part 3: Derivatives and linear independence of `θ ↦ (Real.cos θ) ^ γ` -/

/-- First derivative of `θ ↦ (Real.cos θ) ^ γ` on `(-π / 2, π / 2)`. -/
theorem hasDerivAt_cos_rpow (γ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (fun t : ℝ ↦ (Real.cos t) ^ γ)
      (-γ * (Real.cos θ) ^ (γ - 1) * Real.sin θ) θ := by
  have hcos : 0 < Real.cos θ := cos_pos_of_mem_Ioo_neg_pi_div_two hθ
  exact ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hcos.ne')).comp θ
    (Real.hasDerivAt_cos θ)).congr_deriv (by ring)

/-- Second derivative of `θ ↦ (Real.cos θ) ^ γ` on `(-π / 2, π / 2)`:
`d²/dθ² (cos θ)^γ = γ * (γ - 1) * (cos θ)^(γ - 2) - γ ^ 2 * (cos θ)^γ`. -/
theorem hasDerivAt_deriv_cos_rpow (γ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (deriv fun t : ℝ ↦ (Real.cos t) ^ γ)
      (γ * (γ - 1) * (Real.cos θ) ^ (γ - 2) - γ ^ 2 * (Real.cos θ) ^ γ) θ := by
  have hcos : 0 < Real.cos θ := cos_pos_of_mem_Ioo_neg_pi_div_two hθ
  have h1 := hasDerivAt_cos_rpow (γ - 1) hθ
  have h2 := Real.hasDerivAt_sin θ
  have hprod : HasDerivAt (fun t : ℝ ↦ -γ * (Real.cos t) ^ (γ - 1) * Real.sin t)
      (γ * (γ - 1) * (Real.cos θ) ^ (γ - 2) - γ ^ 2 * (Real.cos θ) ^ γ) θ := by
    refine (((h1.const_mul (-γ)).mul h2).congr_deriv ?_)
    have hpow1 : (Real.cos θ) ^ (γ - 1) * Real.cos θ = (Real.cos θ) ^ γ := by
      rw [← Real.rpow_add_one hcos.ne', sub_add_cancel]
    have hpow2 : (Real.cos θ) ^ (γ - 2) * Real.cos θ ^ 2 = (Real.cos θ) ^ γ := by
      rw [← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_add hcos]; norm_num
    rw [show γ - 1 - 1 = γ - 2 by ring]
    calc
      -γ * (-(γ - 1) * (Real.cos θ) ^ (γ - 2) * Real.sin θ) * Real.sin θ +
          -γ * (Real.cos θ) ^ (γ - 1) * Real.cos θ
          = γ * (γ - 1) * (Real.cos θ) ^ (γ - 2) * Real.sin θ ^ 2 -
              γ * ((Real.cos θ) ^ (γ - 1) * Real.cos θ) := by ring
      _ = γ * (γ - 1) * (Real.cos θ) ^ (γ - 2) * (1 - Real.cos θ ^ 2) -
            γ * (Real.cos θ) ^ γ := by rw [Real.sin_sq, hpow1]
      _ = γ * (γ - 1) * (Real.cos θ) ^ (γ - 2) -
            γ * (γ - 1) * ((Real.cos θ) ^ (γ - 2) * Real.cos θ ^ 2) -
            γ * (Real.cos θ) ^ γ := by ring
      _ = γ * (γ - 1) * (Real.cos θ) ^ (γ - 2) - γ ^ 2 * (Real.cos θ) ^ γ := by
          rw [hpow2]; ring
  have heq : (deriv fun t : ℝ ↦ (Real.cos t) ^ γ) =ᶠ[𝓝 θ]
      fun t : ℝ ↦ -γ * (Real.cos t) ^ (γ - 1) * Real.sin t := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact (hasDerivAt_cos_rpow γ ht).deriv
  exact hprod.congr_of_eventuallyEq heq

/-- Linear independence of distinct real powers of cosine on `(-π / 2, π / 2)`:
if `∑ r ∈ s, c r * (Real.cos θ) ^ r = 0` for all `θ ∈ (-π / 2, π / 2)`, then `c r = 0` for
every `r ∈ s`. -/
theorem linearIndependent_cos_rpow (s : Finset ℝ) (c : ℝ → ℝ)
    (h : ∀ θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      ∑ r ∈ s, c r * (Real.cos θ) ^ r = 0) :
    ∀ r ∈ s, c r = 0 := by
  suffices ∀ n : ℕ, ∀ s : Finset ℝ, s.card = n →
      (∀ θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2), ∑ r ∈ s, c r * (Real.cos θ) ^ r = 0) →
      ∀ r ∈ s, c r = 0 from this s.card s rfl h
  intro n
  induction n with
  | zero =>
    intro s hs _ r hr
    exact absurd (Finset.card_eq_zero.1 hs ▸ hr) (Finset.notMem_empty r)
  | succ n ih =>
    intro s hs hsum
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    let r₀ := s.min' hne
    have hr₀ : r₀ ∈ s := Finset.min'_mem s hne
    have hcos_lim : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
      have hc := (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (Real.pi / 2)))
      simpa only [Real.cos_pi_div_two] using hc
    have hterm_lim : ∀ r ∈ s.erase r₀,
        Tendsto (fun θ : ℝ ↦ c r * (Real.cos θ) ^ (r - r₀))
          (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
      intro r hr
      have hgt : 0 < r - r₀ := sub_pos.2 (lt_of_le_of_ne
        (Finset.min'_le s r (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr).symm)
      have hrpow : Tendsto (fun x : ℝ ↦ x ^ (r - r₀)) (𝓝 0) (𝓝 0) := by
        simpa only [Real.zero_rpow hgt.ne'] using
          (Real.continuousAt_rpow_const 0 (r - r₀) (Or.inr hgt.le)).tendsto
      simpa only [Function.comp_def, mul_zero] using (hrpow.comp hcos_lim).const_mul (c r)
    have hsum_lim : Tendsto
        (fun θ : ℝ ↦ c r₀ + ∑ r ∈ s.erase r₀, c r * (Real.cos θ) ^ (r - r₀))
        (𝓝[<] (Real.pi / 2)) (𝓝 (c r₀)) := by
      simpa only [Finset.sum_const_zero, add_zero] using
        tendsto_const_nhds.add (tendsto_finsetSum (s.erase r₀) hterm_lim)
    have hev_zero :
        (fun θ : ℝ ↦ c r₀ + ∑ r ∈ s.erase r₀, c r * (Real.cos θ) ^ (r - r₀))
          =ᶠ[𝓝[<] (Real.pi / 2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -Real.pi / 2 < Real.pi / 2)]
        with θ hθ
      have hcos : 0 < Real.cos θ := cos_pos_of_mem_Ioo_neg_pi_div_two hθ
      have hmul : (Real.cos θ) ^ (-r₀) * ∑ r ∈ s, c r * (Real.cos θ) ^ r = 0 := by
        rw [hsum θ hθ, mul_zero]
      rw [← Finset.add_sum_erase s _ hr₀, mul_add, Finset.mul_sum] at hmul
      have hfirst : (Real.cos θ) ^ (-r₀) * (c r₀ * (Real.cos θ) ^ r₀) = c r₀ := by
        rw [mul_left_comm, ← Real.rpow_add hcos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hrest : ∑ r ∈ s.erase r₀, (Real.cos θ) ^ (-r₀) * (c r * (Real.cos θ) ^ r) =
          ∑ r ∈ s.erase r₀, c r * (Real.cos θ) ^ (r - r₀) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_left_comm, ← Real.rpow_add hcos, neg_add_eq_sub]
      rw [hfirst, hrest] at hmul
      exact hmul
    have hcr₀ : c r₀ = 0 :=
      tendsto_nhds_unique hsum_lim (tendsto_const_nhds.congr' hev_zero.symm)
    have hsum' : ∀ θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
        ∑ r ∈ s.erase r₀, c r * (Real.cos θ) ^ r = 0 := by
      intro θ hθ
      have h0 := hsum θ hθ
      rw [← Finset.add_sum_erase s _ hr₀, hcr₀, zero_mul, zero_add] at h0
      exact h0
    have hcard : (s.erase r₀).card = n := by
      rw [Finset.card_erase_of_mem hr₀, hs, Nat.add_sub_cancel]
    intro r hr
    by_cases hrr₀ : r = r₀
    · exact hrr₀ ▸ hcr₀
    · exact ih (s.erase r₀) hcard hsum' r (Finset.mem_erase.2 ⟨hrr₀, hr⟩)

/-- Two-term linear independence of cosine powers on `(-π / 2, π / 2)`. -/
theorem eq_zero_of_sum_two_cos_rpow_eq_zero {a b r₁ r₂ : ℝ} (h12 : r₁ ≠ r₂)
    (h : ∀ θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      a * (Real.cos θ) ^ r₁ + b * (Real.cos θ) ^ r₂ = 0) :
    a = 0 ∧ b = 0 := by
  classical
  let c : ℝ → ℝ := fun r ↦ if r = r₁ then a else b
  have hlin := linearIndependent_cos_rpow {r₁, r₂} c fun θ hθ ↦ by
    rw [Finset.sum_pair h12]
    simpa only [c, ↓reduceIte, h12.symm] using h θ hθ
  refine ⟨?_, ?_⟩
  · simpa only [c, ↓reduceIte] using hlin r₁ (by simp)
  · simpa only [c, h12.symm, ↓reduceIte] using hlin r₂ (by simp)

/-- Three-term linear independence of cosine powers on `(-π / 2, π / 2)`. -/
theorem eq_zero_of_sum_three_cos_rpow_eq_zero {a b c r₁ r₂ r₃ : ℝ}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (h : ∀ θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      a * (Real.cos θ) ^ r₁ + b * (Real.cos θ) ^ r₂ + c * (Real.cos θ) ^ r₃ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  let coeff : ℝ → ℝ := fun r ↦ if r = r₁ then a else if r = r₂ then b else c
  have h1not : r₁ ∉ ({r₂, r₃} : Finset ℝ) := by simp [h12, h13]
  have hlin := linearIndependent_cos_rpow {r₁, r₂, r₃} coeff fun θ hθ ↦ by
    rw [Finset.sum_insert h1not, Finset.sum_pair h23, ← add_assoc]
    simpa only [coeff, ↓reduceIte, h12.symm, h13.symm, h23.symm] using h θ hθ
  refine ⟨?_, ?_, ?_⟩
  · simpa only [coeff, ↓reduceIte] using hlin r₁ (by simp)
  · simpa only [coeff, h12.symm, ↓reduceIte] using hlin r₂ (by simp)
  · simpa only [coeff, h13.symm, h23.symm, ↓reduceIte] using hlin r₃ (by simp)

end Real
