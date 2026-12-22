module

public import PaperLib.Analysis.SpecialFunctions.Mehler

/-!
# Improper Fresnel Tail Integrals and the UTD Fresnel Transition Function

This module defines the unnormalized improper Fresnel tail integrals `Real.fresnelCosTail` and
`Real.fresnelSinTail` in terms of `Real.fresnelC` and `Real.fresnelS`, proves improper-integral
convergence of `∫ y in a..b, cos (y ^ 2)`, `∫ y in a..b, sin (y ^ 2)`, and
`∫ y in a..b, exp (I * y ^ 2)` as `b → +∞`, establishes an explicit `O(a⁻³)` complex asymptotic
error bound via twofold integration by parts, and develops the Kouyoumjian–Pathak UTD Fresnel
transition function `Real.fresnelTransition` with its high-frequency limit `1` at `+∞`.

## Main declarations

* `Real.fresnelCosTail`, `Real.fresnelSinTail`, `Real.fresnelCosTail_def`,
  `Real.fresnelSinTail_def`, `Real.fresnelCosTail_zero`, `Real.fresnelSinTail_zero`,
  `Real.hasDerivAt_fresnelCosTail`, `Real.hasDerivAt_fresnelSinTail`,
  `Real.continuous_fresnelCosTail`, `Real.continuous_fresnelSinTail`:
  unnormalized Fresnel tail integrals, values at zero, derivatives, and regularity.
* `Real.intervalIntegral_cos_sq_eq`, `Real.intervalIntegral_sin_sq_eq`,
  `Real.tendsto_intervalIntegral_cos_sq_atTop`, `Real.tendsto_intervalIntegral_sin_sq_atTop`,
  `Real.tendsto_intervalIntegral_exp_I_sq_atTop`:
  change-of-variables formulas and convergence of improper Fresnel integrals.
* `Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le`,
  `Real.abs_two_mul_sqrt_fresnelTail_sq_sub_one_le`:
  asymptotic Fresnel tail bounds for `0 < a` via integration by parts.
* `Real.fresnelTransition`, `Real.fresnelTransition_def`, `Real.fresnelTransition_zero`,
  `Real.fresnelTransition_of_nonpos`, `Real.fresnelTransition_nonneg`,
  `Real.continuous_fresnelTransition`, `Real.fresnelTransition_eq_improper_limit`,
  `Real.abs_fresnelTransition_sub_one_le`, `Real.tendsto_fresnelTransition_atTop`,
  `Real.half_le_fresnelTransition_of_two_le`, `Real.exists_pos_fresnelTransition_pos`:
  Kouyoumjian–Pathak Fresnel transition function, improper-integral limit, high-frequency
  asymptotics, and non-degeneracy witnesses.

## References

* Davide Pradovera, Monica Nonino, Ilaria Perugia, *Geometry-based approximation of waves in
  complex domains*, arXiv:2301.13613 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Real

/-! ### Unnormalized Improper Fresnel Tail Integrals -/

/-- Unnormalized improper Fresnel cosine tail integral `∫_a^∞ cos (y ^ 2) dy`. -/
def fresnelCosTail (a : ℝ) : ℝ :=
  √(π / 2) * (1 / 2 - fresnelC (a * √(2 / π)))

/-- Unnormalized improper Fresnel sine tail integral `∫_a^∞ sin (y ^ 2) dy`. -/
def fresnelSinTail (a : ℝ) : ℝ :=
  √(π / 2) * (1 / 2 - fresnelS (a * √(2 / π)))

/-- Defining formula for `Real.fresnelCosTail`. -/
theorem fresnelCosTail_def (a : ℝ) :
    fresnelCosTail a = √(π / 2) * (1 / 2 - fresnelC (a * √(2 / π))) := by rfl

/-- Defining formula for `Real.fresnelSinTail`. -/
theorem fresnelSinTail_def (a : ℝ) :
    fresnelSinTail a = √(π / 2) * (1 / 2 - fresnelS (a * √(2 / π))) := by rfl

/-- Value of `Real.fresnelCosTail` at `0`: `√(π / 2) / 2`. -/
@[simp, grind =]
theorem fresnelCosTail_zero : fresnelCosTail 0 = √(π / 2) / 2 := by
  rw [fresnelCosTail_def, zero_mul, fresnelC_zero, sub_zero]; ring

/-- Value of `Real.fresnelSinTail` at `0`: `√(π / 2) / 2`. -/
@[simp, grind =]
theorem fresnelSinTail_zero : fresnelSinTail 0 = √(π / 2) / 2 := by
  rw [fresnelSinTail_def, zero_mul, fresnelS_zero, sub_zero]; ring

private lemma sqrt_pi_div_two_mul_sqrt_two_div_pi :
    √(π / 2) * √(2 / π) = 1 := by
  rw [← sqrt_mul (by positivity),
    show π / 2 * (2 / π) = 1 by field_simp [pi_ne_zero], sqrt_one]

private lemma pi_div_two_mul_mul_sqrt_two_div_pi_sq (a : ℝ) :
    π / 2 * (a * √(2 / π)) ^ 2 = a ^ 2 := by
  rw [mul_pow, sq_sqrt (by positivity)]; field_simp [pi_ne_zero]

/-- Derivative of `Real.fresnelCosTail`: `fresnelCosTail'(a) = -cos (a ^ 2)`. -/
theorem hasDerivAt_fresnelCosTail (a : ℝ) :
    HasDerivAt fresnelCosTail (-cos (a ^ 2)) a := by
  rw [show fresnelCosTail = fun x : ℝ ↦ √(π / 2) * (1 / 2 - fresnelC (x * √(2 / π))) from
    funext fresnelCosTail_def]
  have hlin : HasDerivAt (fun x : ℝ ↦ x * √(2 / π)) (√(2 / π)) a := by
    simpa using (hasDerivAt_id a).mul_const (√(2 / π))
  have hcomp : HasDerivAt (fun x : ℝ ↦ 1 / 2 - fresnelC (x * √(2 / π)))
      (-(cos (π / 2 * (a * √(2 / π)) ^ 2) * √(2 / π))) a :=
    ((hasDerivAt_fresnelC (a * √(2 / π))).comp a hlin).const_sub (1 / 2)
  refine (hcomp.const_mul (√(π / 2))).congr_deriv ?_
  rw [pi_div_two_mul_mul_sqrt_two_div_pi_sq]
  linear_combination -cos (a ^ 2) * sqrt_pi_div_two_mul_sqrt_two_div_pi

/-- Derivative of `Real.fresnelSinTail`: `fresnelSinTail'(a) = -sin (a ^ 2)`. -/
theorem hasDerivAt_fresnelSinTail (a : ℝ) :
    HasDerivAt fresnelSinTail (-sin (a ^ 2)) a := by
  rw [show fresnelSinTail = fun x : ℝ ↦ √(π / 2) * (1 / 2 - fresnelS (x * √(2 / π))) from
    funext fresnelSinTail_def]
  have hlin : HasDerivAt (fun x : ℝ ↦ x * √(2 / π)) (√(2 / π)) a := by
    simpa using (hasDerivAt_id a).mul_const (√(2 / π))
  have hcomp : HasDerivAt (fun x : ℝ ↦ 1 / 2 - fresnelS (x * √(2 / π)))
      (-(sin (π / 2 * (a * √(2 / π)) ^ 2) * √(2 / π))) a :=
    ((hasDerivAt_fresnelS (a * √(2 / π))).comp a hlin).const_sub (1 / 2)
  refine (hcomp.const_mul (√(π / 2))).congr_deriv ?_
  rw [pi_div_two_mul_mul_sqrt_two_div_pi_sq]
  linear_combination -sin (a ^ 2) * sqrt_pi_div_two_mul_sqrt_two_div_pi

/-- `deriv` form of the derivative of `Real.fresnelCosTail`. -/
@[simp]
theorem deriv_fresnelCosTail : deriv fresnelCosTail = fun a : ℝ ↦ -cos (a ^ 2) :=
  funext fun a ↦ (hasDerivAt_fresnelCosTail a).deriv

/-- `deriv` form of the derivative of `Real.fresnelSinTail`. -/
@[simp]
theorem deriv_fresnelSinTail : deriv fresnelSinTail = fun a : ℝ ↦ -sin (a ^ 2) :=
  funext fun a ↦ (hasDerivAt_fresnelSinTail a).deriv

/-- `Real.fresnelCosTail` is differentiable on `ℝ`. -/
theorem differentiable_fresnelCosTail : Differentiable ℝ fresnelCosTail := fun a ↦
  (hasDerivAt_fresnelCosTail a).differentiableAt

/-- `Real.fresnelSinTail` is differentiable on `ℝ`. -/
theorem differentiable_fresnelSinTail : Differentiable ℝ fresnelSinTail := fun a ↦
  (hasDerivAt_fresnelSinTail a).differentiableAt

/-- `Real.fresnelCosTail` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_fresnelCosTail : Continuous fresnelCosTail :=
  differentiable_fresnelCosTail.continuous

/-- `Real.fresnelSinTail` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_fresnelSinTail : Continuous fresnelSinTail :=
  differentiable_fresnelSinTail.continuous

/-- `Real.fresnelCosTail` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_fresnelCosTail : ContDiff ℝ ∞ fresnelCosTail := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨differentiable_fresnelCosTail, by rw [deriv_fresnelCosTail]; fun_prop⟩

/-- `Real.fresnelSinTail` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_fresnelSinTail : ContDiff ℝ ∞ fresnelSinTail := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨differentiable_fresnelSinTail, by rw [deriv_fresnelSinTail]; fun_prop⟩

/-- `Real.fresnelCosTail` vanishes at `+∞`. -/
theorem tendsto_fresnelCosTail_atTop : Tendsto fresnelCosTail atTop (𝓝 0) := by
  have hscale : Tendsto (fun a : ℝ ↦ a * √(2 / π)) atTop atTop :=
    tendsto_id.atTop_mul_const (sqrt_pos.mpr (by positivity))
  have hsub : Tendsto (fun a : ℝ ↦ √(π / 2) * (1 / 2 - fresnelC (a * √(2 / π)))) atTop
      (𝓝 (√(π / 2) * (1 / 2 - 1 / 2))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_fresnelC_atTop.comp hscale))
  rw [sub_self, mul_zero] at hsub
  exact hsub.congr fun a ↦ (fresnelCosTail_def a).symm

/-- `Real.fresnelSinTail` vanishes at `+∞`. -/
theorem tendsto_fresnelSinTail_atTop : Tendsto fresnelSinTail atTop (𝓝 0) := by
  have hscale : Tendsto (fun a : ℝ ↦ a * √(2 / π)) atTop atTop :=
    tendsto_id.atTop_mul_const (sqrt_pos.mpr (by positivity))
  have hsub : Tendsto (fun a : ℝ ↦ √(π / 2) * (1 / 2 - fresnelS (a * √(2 / π)))) atTop
      (𝓝 (√(π / 2) * (1 / 2 - 1 / 2))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_fresnelS_atTop.comp hscale))
  rw [sub_self, mul_zero] at hsub
  exact hsub.congr fun a ↦ (fresnelSinTail_def a).symm

/-! ### Improper Fresnel Integral Convergence -/

/-- Change-of-variables evaluation of `∫ y in a..b, cos (y ^ 2)` via `Real.fresnelC`. -/
theorem intervalIntegral_cos_sq_eq (a b : ℝ) :
    ∫ y in a..b, cos (y ^ 2) =
      √(π / 2) * (fresnelC (b * √(2 / π)) - fresnelC (a * √(2 / π))) := by
  have hderiv : ∀ y ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ -fresnelCosTail t) (cos (y ^ 2)) y :=
    fun y _ ↦ (hasDerivAt_fresnelCosTail y).neg.congr_deriv (neg_neg _)
  have hint : IntervalIntegrable (fun y : ℝ ↦ cos (y ^ 2)) volume a b :=
    (by fun_prop : Continuous fun y : ℝ ↦ cos (y ^ 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    fresnelCosTail_def, fresnelCosTail_def]
  ring

/-- Change-of-variables evaluation of `∫ y in a..b, sin (y ^ 2)` via `Real.fresnelS`. -/
theorem intervalIntegral_sin_sq_eq (a b : ℝ) :
    ∫ y in a..b, sin (y ^ 2) =
      √(π / 2) * (fresnelS (b * √(2 / π)) - fresnelS (a * √(2 / π))) := by
  have hderiv : ∀ y ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ -fresnelSinTail t) (sin (y ^ 2)) y :=
    fun y _ ↦ (hasDerivAt_fresnelSinTail y).neg.congr_deriv (neg_neg _)
  have hint : IntervalIntegrable (fun y : ℝ ↦ sin (y ^ 2)) volume a b :=
    (by fun_prop : Continuous fun y : ℝ ↦ sin (y ^ 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    fresnelSinTail_def, fresnelSinTail_def]
  ring

/-- Improper Fresnel cosine integral convergence:
`∫ y in a..b, cos (y ^ 2) → fresnelCosTail a` as `b → +∞`. -/
theorem tendsto_intervalIntegral_cos_sq_atTop (a : ℝ) :
    Tendsto (fun b : ℝ ↦ ∫ y in a..b, cos (y ^ 2)) atTop (𝓝 (fresnelCosTail a)) := by
  have hscale : Tendsto (fun b : ℝ ↦ b * √(2 / π)) atTop atTop :=
    tendsto_id.atTop_mul_const (sqrt_pos.mpr (by positivity))
  have hlim : Tendsto (fun b : ℝ ↦
      √(π / 2) * (fresnelC (b * √(2 / π)) - fresnelC (a * √(2 / π))))
      atTop (𝓝 (fresnelCosTail a)) := by
    rw [fresnelCosTail_def]
    exact tendsto_const_nhds.mul ((tendsto_fresnelC_atTop.comp hscale).sub tendsto_const_nhds)
  exact hlim.congr fun b ↦ (intervalIntegral_cos_sq_eq a b).symm

/-- Improper Fresnel sine integral convergence:
`∫ y in a..b, sin (y ^ 2) → fresnelSinTail a` as `b → +∞`. -/
theorem tendsto_intervalIntegral_sin_sq_atTop (a : ℝ) :
    Tendsto (fun b : ℝ ↦ ∫ y in a..b, sin (y ^ 2)) atTop (𝓝 (fresnelSinTail a)) := by
  have hscale : Tendsto (fun b : ℝ ↦ b * √(2 / π)) atTop atTop :=
    tendsto_id.atTop_mul_const (sqrt_pos.mpr (by positivity))
  have hlim : Tendsto (fun b : ℝ ↦
      √(π / 2) * (fresnelS (b * √(2 / π)) - fresnelS (a * √(2 / π))))
      atTop (𝓝 (fresnelSinTail a)) := by
    rw [fresnelSinTail_def]
    exact tendsto_const_nhds.mul ((tendsto_fresnelS_atTop.comp hscale).sub tendsto_const_nhds)
  exact hlim.congr fun b ↦ (intervalIntegral_sin_sq_eq a b).symm

private lemma intervalIntegral_exp_I_sq_eq (a b : ℝ) :
    ∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2) =
      ((∫ y in a..b, cos (y ^ 2) : ℝ) : ℂ) +
        Complex.I * ((∫ y in a..b, sin (y ^ 2) : ℝ) : ℂ) := by
  have hpt : ∀ y : ℝ, Complex.exp (Complex.I * (y : ℂ) ^ 2) =
      ((cos (y ^ 2) : ℝ) : ℂ) + Complex.I * ((sin (y ^ 2) : ℝ) : ℂ) := fun y ↦ by
    rw [show Complex.I * (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hc : IntervalIntegrable (fun y : ℝ ↦ ((cos (y ^ 2) : ℝ) : ℂ)) volume a b :=
    (by fun_prop : Continuous fun y : ℝ ↦ ((cos (y ^ 2) : ℝ) : ℂ)).intervalIntegrable a b
  have hs : IntervalIntegrable (fun y : ℝ ↦ Complex.I * ((sin (y ^ 2) : ℝ) : ℂ)) volume a b :=
    (by fun_prop : Continuous fun y : ℝ ↦ Complex.I * ((sin (y ^ 2) : ℝ) : ℂ)).intervalIntegrable
      a b
  simp_rw [hpt]
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]

/-- Improper complex Fresnel integral convergence:
`∫ y in a..b, exp (I * y ^ 2) → fresnelCosTail a + I * fresnelSinTail a` as `b → +∞`. -/
theorem tendsto_intervalIntegral_exp_I_sq_atTop (a : ℝ) :
    Tendsto (fun b : ℝ ↦ ∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2)) atTop
      (𝓝 ((fresnelCosTail a : ℂ) + Complex.I * (fresnelSinTail a : ℂ))) := by
  have hc : Tendsto (fun b : ℝ ↦ ((∫ y in a..b, cos (y ^ 2) : ℝ) : ℂ)) atTop
      (𝓝 (fresnelCosTail a : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_intervalIntegral_cos_sq_atTop a)
  have hs : Tendsto (fun b : ℝ ↦ Complex.I * ((∫ y in a..b, sin (y ^ 2) : ℝ) : ℂ)) atTop
      (𝓝 (Complex.I * (fresnelSinTail a : ℂ))) :=
    tendsto_const_nhds.mul
      ((Complex.continuous_ofReal.tendsto _).comp (tendsto_intervalIntegral_sin_sq_atTop a))
  exact (hc.add hs).congr fun b ↦ (intervalIntegral_exp_I_sq_eq a b).symm

/-! ### Asymptotic Tail Bound via Integration by Parts -/

private lemma hasDerivAt_fresnelTail_ibp {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) ^ 2) / (2 * Complex.I * (t : ℂ)) -
          Complex.exp (Complex.I * (t : ℂ) ^ 2) / (4 * (t : ℂ) ^ 3))
      (Complex.exp (Complex.I * (y : ℂ) ^ 2) +
        3 / 4 * (Complex.exp (Complex.I * (y : ℂ) ^ 2) / (y : ℂ) ^ 4)) y := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt (x := y)
  have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) ^ 2) (2 * Complex.I * (y : ℂ)) y := by
    refine ((hofReal.pow 2).const_mul Complex.I).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) ^ 2))
      (2 * Complex.I * (y : ℂ) * Complex.exp (Complex.I * (y : ℂ) ^ 2)) y :=
    (harg.cexp).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * Complex.I * (t : ℂ)) (2 * Complex.I) y := by
    simpa using hofReal.const_mul (2 * Complex.I)
  have hd2 : HasDerivAt (fun t : ℝ ↦ 4 * (t : ℂ) ^ 3) (12 * (y : ℂ) ^ 2) y := by
    refine ((hofReal.pow 3).const_mul 4).congr_deriv ?_
    simp; ring
  have hq1 := hexp.div hd1 (by simp [hyc, Complex.I_ne_zero])
  have hq2 := hexp.div hd2 (mul_ne_zero (by norm_num) (pow_ne_zero 3 hyc))
  refine (hq1.sub hq2).congr_deriv ?_
  field_simp [hyc, Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Asymptotic complex Fresnel tail bound**: for every `0 < a`,
`‖(fresnelCosTail a + I * fresnelSinTail a) - (-exp (I * a ^ 2) / (2 * I * a))‖ ≤
  1 / (2 * a ^ 3)`. -/
theorem norm_fresnelCosTail_add_im_fresnelSinTail_sub_le {a : ℝ} (ha : 0 < a) :
    ‖((fresnelCosTail a : ℂ) + Complex.I * (fresnelSinTail a : ℂ)) -
        (-Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ)))‖ ≤
      1 / (2 * a ^ 3) := by
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * (t : ℂ) ^ 2) / (2 * Complex.I * (t : ℂ)) -
      Complex.exp (Complex.I * (t : ℂ) ^ 2) / (4 * (t : ℂ) ^ 3)
  let rem : ℝ → ℂ := fun t ↦ 3 / 4 * (Complex.exp (Complex.I * (t : ℂ) ^ 2) / (t : ℂ) ^ 4)
  have hfinite : ∀ b : ℝ, a ≤ b →
      ‖(∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2)) -
          (-Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ)))‖ ≤
        1 / (2 * b) + 1 / (2 * a ^ 3) := by
    intro b hab
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have hpos_uIcc : ∀ y ∈ uIcc a b, 0 < y := fun y hy ↦ by
      rw [uIcc_of_le hab] at hy; exact lt_of_lt_of_le ha hy.1
    have hcont_exp : Continuous (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2)) := by
      fun_prop
    have hcont_rem : ContinuousOn rem (uIcc a b) := by
      refine ContinuousOn.mul continuousOn_const
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_)
      exact pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (hpos_uIcc y hy).ne')
    have hint_exp : IntervalIntegrable (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2))
        volume a b := hcont_exp.intervalIntegrable a b
    have hint_rem : IntervalIntegrable rem volume a b :=
      hcont_rem.intervalIntegrable
    have hftc : ∫ y in a..b, (Complex.exp (Complex.I * (y : ℂ) ^ 2) + rem y) = g b - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy ↦ hasDerivAt_fresnelTail_ibp (hpos_uIcc y hy).ne') (hint_exp.add hint_rem)
    rw [intervalIntegral.integral_add hint_exp hint_rem] at hftc
    have hid : (∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2)) -
          (-Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ))) =
        Complex.exp (Complex.I * (b : ℂ) ^ 2) / (2 * Complex.I * (b : ℂ)) -
          Complex.exp (Complex.I * (b : ℂ) ^ 2) / (4 * (b : ℂ) ^ 3) +
          Complex.exp (Complex.I * (a : ℂ) ^ 2) / (4 * (a : ℂ) ^ 3) -
          ∫ y in a..b, rem y := by
      dsimp only [g] at hftc
      linear_combination hftc
    have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) ^ 2)‖ = 1 := fun t ↦ by
      rw [show Complex.I * (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hrem_bound : ∀ y ∈ Ioc a b, ‖rem y‖ ≤ 3 / 4 * (1 / y ^ 4) := fun y hy ↦ by
      have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1.le
      dsimp only [rem]
      rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, norm_mul,
        Complex.norm_of_nonneg (by norm_num), norm_div, hnorm_exp, norm_pow,
        Complex.norm_of_nonneg hy_pos.le]
    have hmaj_cont : ContinuousOn (fun y : ℝ ↦ 3 / 4 * (1 / y ^ 4)) (uIcc a b) :=
      ContinuousOn.mul continuousOn_const
        (ContinuousOn.div continuousOn_const (by fun_prop) fun y hy ↦
          pow_ne_zero 4 (hpos_uIcc y hy).ne')
    have hmaj_eval : ∫ y in a..b, 3 / 4 * (1 / y ^ 4) = 1 / (4 * a ^ 3) - 1 / (4 * b ^ 3) := by
      have hd : ∀ y ∈ uIcc a b,
          HasDerivAt (fun t : ℝ ↦ -(4 * t ^ 3)⁻¹) (3 / 4 * (1 / y ^ 4)) y := by
        intro y hy
        have hy_ne : y ≠ 0 := (hpos_uIcc y hy).ne'
        refine ((((hasDerivAt_pow 3 y).const_mul 4).inv (by positivity)).neg).congr_deriv ?_
        field_simp [hy_ne]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hmaj_cont.intervalIntegrable]
      ring
    have hnorm_rem : ‖∫ y in a..b, rem y‖ ≤ 1 / (4 * a ^ 3) - 1 / (4 * b ^ 3) := by
      calc
        ‖∫ y in a..b, rem y‖
            ≤ ∫ y in a..b, 3 / 4 * (1 / y ^ 4) :=
          intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hrem_bound)
            hmaj_cont.intervalIntegrable
        _ = 1 / (4 * a ^ 3) - 1 / (4 * b ^ 3) := hmaj_eval
    have hb1 : ‖Complex.exp (Complex.I * (b : ℂ) ^ 2) / (2 * Complex.I * (b : ℂ))‖ =
        1 / (2 * b) := by
      rw [norm_div, hnorm_exp, norm_mul, norm_mul,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
        Complex.norm_I, mul_one, Complex.norm_of_nonneg hb.le]
    have hb3 : ‖Complex.exp (Complex.I * (b : ℂ) ^ 2) / (4 * (b : ℂ) ^ 3)‖ =
        1 / (4 * b ^ 3) := by
      rw [norm_div, hnorm_exp, norm_mul, norm_pow,
        show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
        Complex.norm_of_nonneg hb.le]
    have ha3 : ‖Complex.exp (Complex.I * (a : ℂ) ^ 2) / (4 * (a : ℂ) ^ 3)‖ =
        1 / (4 * a ^ 3) := by
      rw [norm_div, hnorm_exp, norm_mul, norm_pow,
        show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
        Complex.norm_of_nonneg ha.le]
    rw [hid]
    calc
      ‖Complex.exp (Complex.I * (b : ℂ) ^ 2) / (2 * Complex.I * (b : ℂ)) -
          Complex.exp (Complex.I * (b : ℂ) ^ 2) / (4 * (b : ℂ) ^ 3) +
          Complex.exp (Complex.I * (a : ℂ) ^ 2) / (4 * (a : ℂ) ^ 3) -
          ∫ y in a..b, rem y‖
          ≤ ‖Complex.exp (Complex.I * (b : ℂ) ^ 2) / (2 * Complex.I * (b : ℂ))‖ +
              ‖Complex.exp (Complex.I * (b : ℂ) ^ 2) / (4 * (b : ℂ) ^ 3)‖ +
              ‖Complex.exp (Complex.I * (a : ℂ) ^ 2) / (4 * (a : ℂ) ^ 3)‖ +
              ‖∫ y in a..b, rem y‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
      _ ≤ 1 / (2 * b) + 1 / (4 * b ^ 3) + 1 / (4 * a ^ 3) +
          (1 / (4 * a ^ 3) - 1 / (4 * b ^ 3)) := by
        rw [hb1, hb3, ha3]; gcongr
      _ = 1 / (2 * b) + 1 / (2 * a ^ 3) := by ring
  have hLHS : Tendsto (fun b : ℝ ↦
      ‖(∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2)) -
          (-Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ)))‖) atTop
      (𝓝 ‖((fresnelCosTail a : ℂ) + Complex.I * (fresnelSinTail a : ℂ)) -
          (-Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ)))‖) :=
    ((tendsto_intervalIntegral_exp_I_sq_atTop a).sub tendsto_const_nhds).norm
  have hRHS : Tendsto (fun b : ℝ ↦ 1 / (2 * b) + 1 / (2 * a ^ 3)) atTop
      (𝓝 (1 / (2 * a ^ 3))) := by
    have h1 : Tendsto (fun b : ℝ ↦ 1 / (2 * b)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    simpa using h1.add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hLHS hRHS (eventually_ge_atTop a |>.mono fun b hb ↦ hfinite b hb)

/-- **Asymptotic modulus bound for the Fresnel tail**: for every `0 < a`,
`|2 * a * √(fresnelCosTail a ^ 2 + fresnelSinTail a ^ 2) - 1| ≤ 1 / a ^ 2`. -/
theorem abs_two_mul_sqrt_fresnelTail_sq_sub_one_le {a : ℝ} (ha : 0 < a) :
    |2 * a * √(fresnelCosTail a ^ 2 + fresnelSinTail a ^ 2) - 1| ≤ 1 / a ^ 2 := by
  let z : ℂ := (fresnelCosTail a : ℂ) + Complex.I * (fresnelSinTail a : ℂ)
  let w : ℂ := -Complex.exp (Complex.I * (a : ℂ) ^ 2) / (2 * Complex.I * (a : ℂ))
  have hz_norm : ‖z‖ = √(fresnelCosTail a ^ 2 + fresnelSinTail a ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, sq]
  have hw_norm : ‖w‖ = 1 / (2 * a) := by
    dsimp only [w]
    rw [norm_div, norm_neg,
      show Complex.I * (a : ℂ) ^ 2 = ((a ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
      Complex.norm_I, mul_one, Complex.norm_of_nonneg ha.le]
  have hdiff := norm_fresnelCosTail_add_im_fresnelSinTail_sub_le ha
  have hrev : |‖z‖ - ‖w‖| ≤ 1 / (2 * a ^ 3) := (abs_norm_sub_norm_le z w).trans hdiff
  calc
    |2 * a * √(fresnelCosTail a ^ 2 + fresnelSinTail a ^ 2) - 1|
        = |2 * a * (‖z‖ - ‖w‖)| := by rw [hz_norm, hw_norm]; congr 1; field_simp [ha.ne']
    _ = 2 * a * |‖z‖ - ‖w‖| := by rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ 2 * a * (1 / (2 * a ^ 3)) := mul_le_mul_of_nonneg_left hrev (by positivity)
    _ = 1 / a ^ 2 := by field_simp [ha.ne']

/-! ### Kouyoumjian–Pathak / UTD Fresnel Transition Function -/

/-- Kouyoumjian–Pathak / UTD Fresnel transition function
`F_KP(x) = 2 * √x * √(fresnelCosTail (√x) ^ 2 + fresnelSinTail (√x) ^ 2)`. -/
def fresnelTransition (x : ℝ) : ℝ :=
  2 * √x * √(fresnelCosTail (√x) ^ 2 + fresnelSinTail (√x) ^ 2)

/-- Defining formula for `Real.fresnelTransition`. -/
theorem fresnelTransition_def (x : ℝ) :
    fresnelTransition x =
      2 * √x * √(fresnelCosTail (√x) ^ 2 + fresnelSinTail (√x) ^ 2) := by rfl

/-- `Real.fresnelTransition` vanishes at `0`. -/
@[simp, grind =]
theorem fresnelTransition_zero : fresnelTransition 0 = 0 := by
  rw [fresnelTransition_def, sqrt_zero, mul_zero, zero_mul]

/-- `Real.fresnelTransition` vanishes on `(-∞, 0]`. -/
theorem fresnelTransition_of_nonpos {x : ℝ} (hx : x ≤ 0) : fresnelTransition x = 0 := by
  rw [fresnelTransition_def, sqrt_eq_zero'.mpr hx, mul_zero, zero_mul]

/-- `Real.fresnelTransition` is everywhere non-negative. -/
theorem fresnelTransition_nonneg (x : ℝ) : 0 ≤ fresnelTransition x := by
  rw [fresnelTransition_def]; positivity

/-- `Real.fresnelTransition` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_fresnelTransition : Continuous fresnelTransition := by
  rw [show fresnelTransition = fun x : ℝ ↦
      2 * √x * √(fresnelCosTail (√x) ^ 2 + fresnelSinTail (√x) ^ 2) from
    funext fresnelTransition_def]
  fun_prop

/-- Improper-integral limit characterization of `Real.fresnelTransition` for every `x : ℝ`. -/
theorem fresnelTransition_eq_improper_limit (x : ℝ) :
    Tendsto
      (fun b : ℝ ↦
        2 * √x * √((∫ y in √x..b, cos (y ^ 2)) ^ 2 + (∫ y in √x..b, sin (y ^ 2)) ^ 2))
      atTop (𝓝 (fresnelTransition x)) := by
  rw [fresnelTransition_def]
  have hc := tendsto_intervalIntegral_cos_sq_atTop (√x)
  have hs := tendsto_intervalIntegral_sin_sq_atTop (√x)
  exact tendsto_const_nhds.mul (((hc.pow 2).add (hs.pow 2)).sqrt)

/-- High-frequency asymptotic bound for `Real.fresnelTransition`: for `0 < x`,
`|fresnelTransition x - 1| ≤ 1 / x`. -/
theorem abs_fresnelTransition_sub_one_le {x : ℝ} (hx : 0 < x) :
    |fresnelTransition x - 1| ≤ 1 / x := by
  rw [fresnelTransition_def]
  have h := abs_two_mul_sqrt_fresnelTail_sq_sub_one_le (sqrt_pos.mpr hx)
  rwa [sq_sqrt hx.le] at h

/-- **High-frequency / far-field limit**: `lim_{x → +∞} fresnelTransition x = 1`. -/
theorem tendsto_fresnelTransition_atTop : Tendsto fresnelTransition atTop (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simpa [Real.norm_eq_abs] using abs_fresnelTransition_sub_one_le hx

/-- Lower bound `1 / 2 ≤ fresnelTransition x` for `2 ≤ x`. -/
theorem half_le_fresnelTransition_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    1 / 2 ≤ fresnelTransition x := by
  have hx_pos : 0 < x := by linarith
  have hbound := abs_fresnelTransition_sub_one_le hx_pos
  have h1 : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
  linarith [(abs_le.mp hbound).1]

/-- Non-triviality witness: there exists `x > 0` with `0 < fresnelTransition x`. -/
theorem exists_pos_fresnelTransition_pos : ∃ x : ℝ, 0 < x ∧ 0 < fresnelTransition x :=
  ⟨2, by norm_num, by linarith [half_le_fresnelTransition_of_two_le (x := 2) le_rfl]⟩

end Real
