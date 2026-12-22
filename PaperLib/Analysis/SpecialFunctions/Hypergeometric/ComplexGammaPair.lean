module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Complex Hypergeometric Gamma Function Pair

This module defines and develops the basic analytic and algebraic properties of the complex
hypergeometric gamma function pair
$$\Gamma(x \mid n) := \frac{\Gamma\bigl(\frac{n + i x}{2}\bigr)}
  {\Gamma\bigl(1 + \frac{n - i x}{2}\bigr)} \qquad (x \in \mathbb{C},\; n \in \mathbb{Z}),$$
which serves as the fundamental building block of complex hypergeometric integrals and
Mellin--Barnes kernels.

## Main declarations

* `Complex.complexPairGamma`, `Complex.complexPairGamma_def`, `Complex.complexPairGamma_apply`:
  definition and unfolding API for `complexPairGamma x n`.
* `Complex.complexPairGamma_ne_zero`, `Complex.complexPairGamma_ne_zero_of_forall_ne_int`:
  nonvanishing criteria away from Gamma poles.
* `Complex.complexPairGamma_conj`: complex conjugation symmetry
  `starRingEnd ℂ (complexPairGamma x n) = complexPairGamma (-starRingEnd ℂ x) n`.
* `Complex.complexPairGamma_neg_sub_two_I`, `Complex.complexPairGamma_reflection`:
  inversion and second reflection identity
  `complexPairGamma x n * complexPairGamma (-x - 2 * I) n = 1`.
* `Complex.complexPairGamma_neg_right`: first reflection / index-negation identity
  `complexPairGamma x (-n) = (-1 : ℂ) ^ n * complexPairGamma x n` away from half-integer poles,
  derived from Euler's Gamma reflection formula.
* `Complex.complexPairGamma_add_two`, `Complex.complexPairGamma_sub_two_I`:
  difference equations in `n ↦ n + 2` and `x ↦ x - 2 * I`.
* `Complex.complexPairGamma_norm_of_im_eq_neg_one`: unit-modulus identity
  `‖complexPairGamma (-I + (t : ℂ)) (2 + y)‖ = 1` on the line `Im x = -1` for `t ≠ 0 ∨ -2 ≤ y`.
* `Complex.complexPairGamma_neg_two_I_four`, `Complex.complexPairGamma_neg_four_I_eight`,
  `Complex.complexPairGamma_neg_I_two`, `Complex.exists_complexPairGamma_ne_zero_and_ne_one`,
  `Complex.complexPairGamma_zero_two`, `Complex.complexPairGamma_zero_neg_two`,
  `Complex.complexPairGamma_neg_I_neg_one`: concrete evaluations, non-vacuity, and sharpness
  witnesses.

## References

* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

section Helpers

private lemma sin_int_mul_pi_sub (n : ℤ) (θ : ℂ) :
    sin ((n : ℂ) * Real.pi - θ) = -((-1 : ℂ) ^ n * sin θ) := by
  have hcos : cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
    have hR : Real.cos ((n : ℝ) * Real.pi) = (-1 : ℝ) ^ n := Real.cos_int_mul_pi n
    have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hR
    simpa [Complex.ofReal_cos] using hC
  rw [sin_sub, sin_int_mul_pi, hcos]
  ring

private lemma ne_neg_nat_of_forall_ne_int {z : ℂ} (hz : ∀ k : ℤ, z ≠ (k : ℂ)) (m : ℕ) :
    z ≠ -(m : ℂ) := by
  simpa using hz (-(m : ℤ))

private lemma one_sub_ne_neg_nat_of_forall_ne_int {z : ℂ} (hz : ∀ k : ℤ, z ≠ (k : ℂ))
    (m : ℕ) : 1 - z ≠ -(m : ℂ) := by
  intro h
  refine hz (1 + (m : ℤ)) ?_
  have hz' : z = 1 + (m : ℂ) := by linear_combination -h
  simpa [Int.cast_add, Int.cast_one, Int.cast_natCast] using hz'

private lemma sin_pi_mul_ne_zero_of_forall_ne_int {z : ℂ} (hz : ∀ k : ℤ, z ≠ (k : ℂ)) :
    sin (Real.pi * z) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h
  refine hz k ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ hpi
  rw [hk, mul_comm]

end Helpers

/-! ### Definition, Conjugation, and Nonvanishing -/

/-- The complex hypergeometric gamma function pair
`complexPairGamma x n = Γ((n + I * x) / 2) / Γ(1 + (n - I * x) / 2)` for `x : ℂ` and `n : ℤ`. -/
noncomputable def complexPairGamma (x : ℂ) (n : ℤ) : ℂ :=
  Gamma (((n : ℂ) + I * x) / 2) / Gamma (1 + ((n : ℂ) - I * x) / 2)

/-- Definitional unfolding of `Complex.complexPairGamma`. -/
theorem complexPairGamma_def :
    complexPairGamma = fun (x : ℂ) (n : ℤ) ↦
      Gamma (((n : ℂ) + I * x) / 2) / Gamma (1 + ((n : ℂ) - I * x) / 2) := by
  rfl

/-- Pointwise evaluation of `Complex.complexPairGamma`. -/
@[simp, grind =]
theorem complexPairGamma_apply (x : ℂ) (n : ℤ) :
    complexPairGamma x n =
      Gamma (((n : ℂ) + I * x) / 2) / Gamma (1 + ((n : ℂ) - I * x) / 2) := by
  rfl

/-- `complexPairGamma x n` is nonzero whenever both Gamma factors are nonzero. -/
theorem complexPairGamma_ne_zero {x : ℂ} {n : ℤ}
    (h₁ : Gamma (((n : ℂ) + I * x) / 2) ≠ 0)
    (h₂ : Gamma (1 + ((n : ℂ) - I * x) / 2) ≠ 0) :
    complexPairGamma x n ≠ 0 := by
  rw [complexPairGamma_apply]
  exact div_ne_zero h₁ h₂

/-- `complexPairGamma x n` is nonzero whenever `(n + I * x) / 2` avoids the integers. -/
theorem complexPairGamma_ne_zero_of_forall_ne_int {x : ℂ} {n : ℤ}
    (hx : ∀ k : ℤ, ((n : ℂ) + I * x) / 2 ≠ (k : ℂ)) :
    complexPairGamma x n ≠ 0 := by
  have hw₂ : ∀ k : ℤ, ((n : ℂ) - I * x) / 2 ≠ (k : ℂ) := by
    intro k hk
    have hxk := hx (n - k)
    rw [Int.cast_sub] at hxk
    refine hxk ?_
    have hsum : ((n : ℂ) + I * x) / 2 + ((n : ℂ) - I * x) / 2 = (n : ℂ) := by ring
    linear_combination hsum - hk
  have h₁ : Gamma (((n : ℂ) + I * x) / 2) ≠ 0 :=
    Gamma_ne_zero (ne_neg_nat_of_forall_ne_int hx)
  have h₂ : Gamma (1 + ((n : ℂ) - I * x) / 2) ≠ 0 := by
    refine Gamma_ne_zero fun m hm ↦ ?_
    have hwk := hw₂ (-(1 + (m : ℤ)))
    push_cast at hwk
    refine hwk ?_
    linear_combination hm
  exact complexPairGamma_ne_zero h₁ h₂

/-- Complex conjugation symmetry of `complexPairGamma`:
`conj (complexPairGamma x n) = complexPairGamma (-conj x) n`. -/
theorem complexPairGamma_conj (x : ℂ) (n : ℤ) :
    starRingEnd ℂ (complexPairGamma x n) = complexPairGamma (-starRingEnd ℂ x) n := by
  have hnum : starRingEnd ℂ (((n : ℂ) + I * x) / 2) =
      ((n : ℂ) + I * (-starRingEnd ℂ x)) / 2 := by
    simp only [map_div₀, map_add, map_mul, map_intCast, conj_I, map_ofNat]
    ring
  have hden : starRingEnd ℂ (1 + ((n : ℂ) - I * x) / 2) =
      1 + ((n : ℂ) - I * (-starRingEnd ℂ x)) / 2 := by
    simp only [map_add, map_one, map_div₀, map_sub, map_mul, map_intCast, conj_I, map_ofNat]
    ring
  rw [complexPairGamma_apply, complexPairGamma_apply, map_div₀, ← Gamma_conj, ← Gamma_conj,
    hnum, hden]

/-! ### Second Reflection Formula -/

/-- Unconditional argument-swap inversion identity for `complexPairGamma` under
`x ↦ -x - 2 * I`. -/
theorem complexPairGamma_neg_sub_two_I (x : ℂ) (n : ℤ) :
    complexPairGamma (-x - 2 * I) n = (complexPairGamma x n)⁻¹ := by
  have hnum : ((n : ℂ) + I * (-x - 2 * I)) / 2 = 1 + ((n : ℂ) - I * x) / 2 := by
    calc ((n : ℂ) + I * (-x - 2 * I)) / 2
        = ((n : ℂ) - I * x - 2 * (I * I)) / 2 := by ring
      _ = 1 + ((n : ℂ) - I * x) / 2 := by rw [I_mul_I]; ring
  have hden : 1 + ((n : ℂ) - I * (-x - 2 * I)) / 2 = ((n : ℂ) + I * x) / 2 := by
    calc 1 + ((n : ℂ) - I * (-x - 2 * I)) / 2
        = 1 + ((n : ℂ) + I * x + 2 * (I * I)) / 2 := by ring
      _ = ((n : ℂ) + I * x) / 2 := by rw [I_mul_I]; ring
  rw [complexPairGamma_apply, complexPairGamma_apply, hnum, hden, inv_div]

/-- **Second reflection formula**: away from Gamma poles,
`complexPairGamma x n * complexPairGamma (-x - 2 * I) n = 1`. -/
theorem complexPairGamma_reflection {x : ℂ} {n : ℤ}
    (h₁ : Gamma (((n : ℂ) + I * x) / 2) ≠ 0)
    (h₂ : Gamma (1 + ((n : ℂ) - I * x) / 2) ≠ 0) :
    complexPairGamma x n * complexPairGamma (-x - 2 * I) n = 1 := by
  rw [complexPairGamma_neg_sub_two_I]
  exact mul_inv_cancel₀ (complexPairGamma_ne_zero h₁ h₂)

/-! ### First Reflection Formula and Difference Equations -/

/-- **First reflection / index-negation formula**: whenever `(n + I * x) / 2` avoids `ℤ`,
`complexPairGamma x (-n) = (-1 : ℂ) ^ n * complexPairGamma x n`. -/
theorem complexPairGamma_neg_right {x : ℂ} {n : ℤ}
    (hx : ∀ k : ℤ, ((n : ℂ) + I * x) / 2 ≠ (k : ℂ)) :
    complexPairGamma x (-n) = (-1 : ℂ) ^ n * complexPairGamma x n := by
  set w₁ : ℂ := ((n : ℂ) + I * x) / 2
  set w₂ : ℂ := ((n : ℂ) - I * x) / 2
  have hw_sum : w₁ + w₂ = (n : ℂ) := by dsimp [w₁, w₂]; ring
  have hw₂ : ∀ k : ℤ, w₂ ≠ (k : ℂ) := by
    intro k hk
    have hxk := hx (n - k)
    change w₁ ≠ ((n - k : ℤ) : ℂ) at hxk
    rw [Int.cast_sub] at hxk
    refine hxk ?_
    linear_combination hw_sum - hk
  have hG1_ne : Gamma (1 + w₂) ≠ 0 := by
    refine Gamma_ne_zero fun m hm ↦ ?_
    have hwk := hw₂ (-(1 + (m : ℤ)))
    push_cast at hwk
    refine hwk ?_
    linear_combination hm
  have hG2_ne : Gamma (1 - w₁) ≠ 0 :=
    Gamma_ne_zero (one_sub_ne_neg_nat_of_forall_ne_int hx)
  have hsin₂ : sin (Real.pi * w₂) ≠ 0 := sin_pi_mul_ne_zero_of_forall_ne_int hw₂
  have hpow_ne : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
  have hrefl₁ : Gamma w₁ * Gamma (1 - w₁) = (Real.pi : ℂ) / sin (Real.pi * w₁) :=
    Gamma_mul_Gamma_one_sub w₁
  have hrefl₂ : Gamma (-w₂) * Gamma (1 + w₂) = -((Real.pi : ℂ) / sin (Real.pi * w₂)) := by
    have h := Gamma_mul_Gamma_one_sub (-w₂)
    rw [sub_neg_eq_add, mul_neg, sin_neg, div_neg] at h
    exact h
  have hsin_rel : sin (Real.pi * w₁) = -((-1 : ℂ) ^ n * sin (Real.pi * w₂)) := by
    have harg : (Real.pi : ℂ) * w₁ = (n : ℂ) * Real.pi - Real.pi * w₂ := by
      linear_combination (Real.pi : ℂ) * hw_sum
    rw [harg, sin_int_mul_pi_sub]
  have hnum_arg : (((-n : ℤ) : ℂ) + I * x) / 2 = -w₂ := by
    dsimp [w₂]; push_cast; ring
  have hden_arg : 1 + (((-n : ℤ) : ℂ) - I * x) / 2 = 1 - w₁ := by
    dsimp [w₁]; push_cast; ring
  have hmain : Gamma (-w₂) * Gamma (1 + w₂) = (-1 : ℂ) ^ n * (Gamma w₁ * Gamma (1 - w₁)) := by
    calc Gamma (-w₂) * Gamma (1 + w₂)
        = -((Real.pi : ℂ) / sin (Real.pi * w₂)) := hrefl₂
      _ = (-1 : ℂ) ^ n * ((Real.pi : ℂ) / (-((-1 : ℂ) ^ n * sin (Real.pi * w₂)))) := by
          field_simp [hpow_ne, hsin₂]
      _ = (-1 : ℂ) ^ n * (Gamma w₁ * Gamma (1 - w₁)) := by
          rw [← hsin_rel, ← hrefl₁]
  rw [complexPairGamma_apply, complexPairGamma_apply, hnum_arg, hden_arg]
  change Gamma (-w₂) / Gamma (1 - w₁) = (-1 : ℂ) ^ n * (Gamma w₁ / Gamma (1 + w₂))
  rw [div_eq_iff hG2_ne,
    show (-1 : ℂ) ^ n * (Gamma w₁ / Gamma (1 + w₂)) * Gamma (1 - w₁) =
      (-1 : ℂ) ^ n * (Gamma w₁ * Gamma (1 - w₁)) / Gamma (1 + w₂) by ring]
  exact (eq_div_iff hG1_ne).mpr hmain

/-- Difference equation in the discrete index `n ↦ n + 2`:
whenever `n + I * x ≠ 0` and `n + 2 - I * x ≠ 0`,
`complexPairGamma x (n + 2) = ((n + I * x) / (n + 2 - I * x)) * complexPairGamma x n`. -/
theorem complexPairGamma_add_two {x : ℂ} {n : ℤ}
    (h₁ : (n : ℂ) + I * x ≠ 0) (h₂ : (n : ℂ) + 2 - I * x ≠ 0) :
    complexPairGamma x (n + 2) =
      (((n : ℂ) + I * x) / ((n : ℂ) + 2 - I * x)) * complexPairGamma x n := by
  have hw₁ : ((n : ℂ) + I * x) / 2 ≠ 0 := div_ne_zero h₁ two_ne_zero
  have hs : 1 + ((n : ℂ) - I * x) / 2 = ((n : ℂ) + 2 - I * x) / 2 := by ring
  have hs₂ : 1 + ((n : ℂ) - I * x) / 2 ≠ 0 := by
    rw [hs]
    exact div_ne_zero h₂ two_ne_zero
  have hnum : (((n + 2 : ℤ) : ℂ) + I * x) / 2 = ((n : ℂ) + I * x) / 2 + 1 := by
    push_cast; ring
  have hden : 1 + (((n + 2 : ℤ) : ℂ) - I * x) / 2 = (1 + ((n : ℂ) - I * x) / 2) + 1 := by
    push_cast; ring
  rw [complexPairGamma_apply, complexPairGamma_apply, hnum, hden]
  rw [Gamma_add_one _ hw₁, Gamma_add_one _ hs₂, mul_div_mul_comm]
  congr 1
  rw [hs]
  field_simp [h₂]

/-- Difference equation in the continuous variable `x ↦ x - 2 * I`:
whenever `n + I * x ≠ 0` and `n - I * x ≠ 0`,
`complexPairGamma (x - 2 * I) n = ((n ^ 2 + x ^ 2) / 4) * complexPairGamma x n`. -/
theorem complexPairGamma_sub_two_I {x : ℂ} {n : ℤ}
    (h₁ : (n : ℂ) + I * x ≠ 0) (h₂ : (n : ℂ) - I * x ≠ 0) :
    complexPairGamma (x - 2 * I) n =
      (((n : ℂ) ^ 2 + x ^ 2) / 4) * complexPairGamma x n := by
  have hw₁ : ((n : ℂ) + I * x) / 2 ≠ 0 := div_ne_zero h₁ two_ne_zero
  have hw₂ : ((n : ℂ) - I * x) / 2 ≠ 0 := div_ne_zero h₂ two_ne_zero
  have hnum : ((n : ℂ) + I * (x - 2 * I)) / 2 = ((n : ℂ) + I * x) / 2 + 1 := by
    calc ((n : ℂ) + I * (x - 2 * I)) / 2
        = ((n : ℂ) + I * x - 2 * (I * I)) / 2 := by ring
      _ = ((n : ℂ) + I * x) / 2 + 1 := by rw [I_mul_I]; ring
  have hden : ((n : ℂ) - I * x) / 2 + 1 = 1 + ((n : ℂ) - I * x) / 2 := by ring
  have hden' : 1 + ((n : ℂ) - I * (x - 2 * I)) / 2 = ((n : ℂ) - I * x) / 2 := by
    calc 1 + ((n : ℂ) - I * (x - 2 * I)) / 2
        = 1 + ((n : ℂ) - I * x + 2 * (I * I)) / 2 := by ring
      _ = ((n : ℂ) - I * x) / 2 := by rw [I_mul_I]; ring
  have hGden : Gamma (1 + ((n : ℂ) - I * x) / 2) =
      (((n : ℂ) - I * x) / 2) * Gamma (((n : ℂ) - I * x) / 2) := by
    rw [← hden, Gamma_add_one _ hw₂]
  have hcoeff : (((n : ℂ) + I * x) / 2) * (((n : ℂ) - I * x) / 2) =
      ((n : ℂ) ^ 2 + x ^ 2) / 4 := by
    calc (((n : ℂ) + I * x) / 2) * (((n : ℂ) - I * x) / 2)
        = ((n : ℂ) ^ 2 - (I * I) * (x ^ 2)) / 4 := by ring
      _ = ((n : ℂ) ^ 2 + x ^ 2) / 4 := by rw [I_mul_I]; ring
  rw [complexPairGamma_apply, complexPairGamma_apply, hnum, hden', Gamma_add_one _ hw₁, hGden]
  by_cases hG : Gamma (((n : ℂ) - I * x) / 2) = 0
  · simp [hG]
  · rw [← hcoeff]
    field_simp [hw₂, hG]

/-! ### Unit-Modulus Identity on `Im x = -1` and Concrete Witnesses -/

/-- **Unit-modulus norm identity**: along the line `x = -I + t` (`t : ℝ`) with `n = 2 + y`,
if `t ≠ 0 ∨ -2 ≤ y`, then `‖complexPairGamma (-I + (t : ℂ)) (2 + y)‖ = 1`. -/
theorem complexPairGamma_norm_of_im_eq_neg_one {t : ℝ} {y : ℤ} (h : t ≠ 0 ∨ -2 ≤ y) :
    ‖complexPairGamma (-I + (t : ℂ)) (2 + y)‖ = 1 := by
  set s : ℂ := (((3 + y : ℤ) : ℂ) + I * (t : ℂ)) / 2
  have hnum : (((2 + y : ℤ) : ℂ) + I * (-I + (t : ℂ))) / 2 = s := by
    dsimp [s]
    calc (((2 + y : ℤ) : ℂ) + I * (-I + (t : ℂ))) / 2
        = ((2 : ℂ) + (y : ℂ) - (I * I) + I * (t : ℂ)) / 2 := by push_cast; ring
      _ = (((3 + y : ℤ) : ℂ) + I * (t : ℂ)) / 2 := by rw [I_mul_I]; push_cast; ring
  have hden : 1 + (((2 + y : ℤ) : ℂ) - I * (-I + (t : ℂ))) / 2 = starRingEnd ℂ s := by
    have hconj : starRingEnd ℂ s = (((3 + y : ℤ) : ℂ) - I * (t : ℂ)) / 2 := by
      dsimp [s]
      simp only [map_div₀, map_add, map_mul, map_intCast, conj_I, conj_ofReal, map_ofNat]
      ring
    rw [hconj]
    calc 1 + (((2 + y : ℤ) : ℂ) - I * (-I + (t : ℂ))) / 2
        = 1 + ((2 : ℂ) + (y : ℂ) + (I * I) - I * (t : ℂ)) / 2 := by push_cast; ring
      _ = (((3 + y : ℤ) : ℂ) - I * (t : ℂ)) / 2 := by rw [I_mul_I]; push_cast; ring
  have hs_ne : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m hm
    rcases h with ht | hy
    · have him := congrArg Complex.im hm
      have hs_im : s.im = t / 2 := by
        dsimp [s]
        simp [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
      rw [hs_im, Complex.neg_im, Complex.natCast_im, neg_zero] at him
      exact ht (by linarith)
    · have hre := congrArg Complex.re hm
      have hs_re : s.re = ((3 + y : ℤ) : ℝ) / 2 := by
        dsimp [s]
        simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hs_re, Complex.neg_re, Complex.natCast_re] at hre
      have hy_pos : (0 : ℝ) < ((3 + y : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < 3 + y)
      have hm_nonpos : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
      linarith
  have hGs_ne : Gamma s ≠ 0 := Gamma_ne_zero hs_ne
  rw [complexPairGamma_apply, hnum, hden, Gamma_conj, norm_div, RCLike.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr hGs_ne)

/-- Concrete evaluation witness at `(x, n) = (-2 * I, 4)`: `complexPairGamma (-2 * I) 4 = 2`. -/
theorem complexPairGamma_neg_two_I_four : complexPairGamma (-2 * I) 4 = 2 := by
  have hnum : (((4 : ℤ) : ℂ) + I * (-2 * I)) / 2 = ((2 : ℕ) : ℂ) + 1 := by
    calc (((4 : ℤ) : ℂ) + I * (-2 * I)) / 2
        = ((4 : ℂ) - 2 * (I * I)) / 2 := by push_cast; ring
      _ = ((2 : ℕ) : ℂ) + 1 := by rw [I_mul_I]; norm_num
  have hden : 1 + (((4 : ℤ) : ℂ) - I * (-2 * I)) / 2 = ((1 : ℕ) : ℂ) + 1 := by
    calc 1 + (((4 : ℤ) : ℂ) - I * (-2 * I)) / 2
        = 1 + ((4 : ℂ) + 2 * (I * I)) / 2 := by push_cast; ring
      _ = ((1 : ℕ) : ℂ) + 1 := by rw [I_mul_I]; norm_num
  rw [complexPairGamma_apply, hnum, hden, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- Concrete evaluation witness at `(x, n) = (-4 * I, 8)`:
`complexPairGamma (-4 * I) 8 = 60`. -/
theorem complexPairGamma_neg_four_I_eight : complexPairGamma (-4 * I) 8 = 60 := by
  have hnum : (((8 : ℤ) : ℂ) + I * (-4 * I)) / 2 = ((5 : ℕ) : ℂ) + 1 := by
    calc (((8 : ℤ) : ℂ) + I * (-4 * I)) / 2
        = ((8 : ℂ) - 4 * (I * I)) / 2 := by push_cast; ring
      _ = ((5 : ℕ) : ℂ) + 1 := by rw [I_mul_I]; norm_num
  have hden : 1 + (((8 : ℤ) : ℂ) - I * (-4 * I)) / 2 = ((2 : ℕ) : ℂ) + 1 := by
    calc 1 + (((8 : ℤ) : ℂ) - I * (-4 * I)) / 2
        = 1 + ((8 : ℂ) + 4 * (I * I)) / 2 := by push_cast; ring
      _ = ((2 : ℕ) : ℂ) + 1 := by rw [I_mul_I]; norm_num
  rw [complexPairGamma_apply, hnum, hden, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- Concrete evaluation witness at `(x, n) = (-I, 2)`: `complexPairGamma (-I) 2 = 1`. -/
theorem complexPairGamma_neg_I_two : complexPairGamma (-I) 2 = 1 := by
  have hnum : (((2 : ℤ) : ℂ) + I * (-I)) / 2 = 3 / 2 := by
    calc (((2 : ℤ) : ℂ) + I * (-I)) / 2
        = ((2 : ℂ) - (I * I)) / 2 := by push_cast; ring
      _ = 3 / 2 := by rw [I_mul_I]; norm_num
  have hden : 1 + (((2 : ℤ) : ℂ) - I * (-I)) / 2 = 3 / 2 := by
    calc 1 + (((2 : ℤ) : ℂ) - I * (-I)) / 2
        = 1 + ((2 : ℂ) + (I * I)) / 2 := by push_cast; ring
      _ = 3 / 2 := by rw [I_mul_I]; norm_num
  have hne : Gamma (3 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  rw [complexPairGamma_apply, hnum, hden, div_self hne]

/-- Non-vacuity / non-tautology witness: `complexPairGamma` takes a value distinct from `0` and
`1`. -/
theorem exists_complexPairGamma_ne_zero_and_ne_one :
    ∃ x : ℂ, ∃ n : ℤ, complexPairGamma x n ≠ 0 ∧ complexPairGamma x n ≠ 1 := by
  refine ⟨-2 * I, 4, ?_⟩
  rw [complexPairGamma_neg_two_I_four]
  norm_num

/-- Concrete evaluation at `(x, n) = (0, 2)`: `complexPairGamma 0 2 = 1`. -/
theorem complexPairGamma_zero_two : complexPairGamma 0 2 = 1 := by
  have hnum : (((2 : ℤ) : ℂ) + I * 0) / 2 = 1 := by norm_num
  have hden : 1 + (((2 : ℤ) : ℂ) - I * 0) / 2 = ((1 : ℕ) : ℂ) + 1 := by norm_num
  rw [complexPairGamma_apply, hnum, hden, Gamma_one, Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- Boundary evaluation at `(x, n) = (0, -2)`: `complexPairGamma 0 (-2) = 0` (showing the
non-integer assumption in `complexPairGamma_neg_right` is essential under totalized `Gamma`). -/
theorem complexPairGamma_zero_neg_two : complexPairGamma 0 (-2) = 0 := by
  have hnum : ((((-2 : ℤ) : ℂ) + I * 0) / 2) = -((1 : ℕ) : ℂ) := by norm_num
  have hG : Gamma ((((-2 : ℤ) : ℂ) + I * 0) / 2) = 0 := by
    rw [hnum]
    exact (Gamma_eq_zero_iff _).mpr ⟨1, rfl⟩
  rw [complexPairGamma_apply, hG, zero_div]

/-- Boundary evaluation at `(x, n) = (-I, -1)`: `complexPairGamma (-I) (-1) = 0` (showing the
bound `t ≠ 0 ∨ -2 ≤ y` in `complexPairGamma_norm_of_im_eq_neg_one` is sharp at `(0, -3)`). -/
theorem complexPairGamma_neg_I_neg_one : complexPairGamma (-I) (-1) = 0 := by
  have hnum : ((((-1 : ℤ) : ℂ) + I * (-I)) / 2) = -((0 : ℕ) : ℂ) := by
    calc ((((-1 : ℤ) : ℂ) + I * (-I)) / 2)
        = (-1 - (I * I)) / 2 := by push_cast; ring
      _ = -((0 : ℕ) : ℂ) := by rw [I_mul_I]; norm_num
  have hG : Gamma ((((-1 : ℤ) : ℂ) + I * (-I)) / 2) = 0 := by
    rw [hnum]
    exact (Gamma_eq_zero_iff _).mpr ⟨0, rfl⟩
  rw [complexPairGamma_apply, hG, zero_div]

end Complex
