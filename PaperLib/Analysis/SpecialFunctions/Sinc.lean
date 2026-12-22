module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Real Sinc Function: Derivatives, Monotonicity, and Cone Bounds

This module develops special values, monotonicity on the symmetric intervals $[-\pi, 0]$ and
$[0, \pi]$, radial comparisons on $[-\pi, \pi]$, positive cone lower bounds at $\pi - 2\delta$,
and sign-change / sharpness witnesses beyond $\pi$ for the real unnormalized sinc function
`Real.sinc`, building on `Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc` and
`TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc`.

## Main declarations

* `Real.sinc_pi`, `Real.sinc_neg_pi`, `Real.sinc_pi_div_two`,
  `Real.abs_sinc_eq_sinc_of_abs_le_pi`: boundary evaluations and absolute-value identity on
  $[-\pi, \pi]$.
* `Real.deriv_sinc_neg_of_mem_Ioo`, `Real.strictAntiOn_sinc_Icc`, `Real.antitoneOn_sinc_Icc`,
  `Real.strictMonoOn_sinc_neg_Icc`, `Real.monotoneOn_sinc_neg_Icc`: negative derivative on
  $(0, \pi)$ and strict monotonicity on $[-\pi, 0]$ and $[0, \pi]$.
* `Real.sinc_lt_sinc_of_abs_lt`, `Real.sinc_le_sinc_of_abs_le`,
  `Real.sinc_pi_sub_two_mul_le_sinc`, `Real.sinc_pi_sub_two_mul_pos`,
  `Real.sinc_pi_sub_two_mul_lt_one`, `Real.sinc_pi_sub_two_mul_le_sinc_sub_mul`,
  `Real.sin_pi_sub_two_mul_div_eq_sinc`: radial comparisons and angular cone bounds.
* `Real.sinc_one_lt_one`, `Real.sinc_three_pi_div_two_neg`,
  `Real.sinc_three_pi_div_two_lt_sinc_two_pi`: non-tautology and boundary-sharpness witnesses.
-/

@[expose] public section

open Set

namespace Real

private lemma sinc_abs (x : ℝ) : sinc |x| = sinc x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, sinc_neg]

/-- Boundary evaluation `sinc π = 0`. -/
@[simp, grind =]
theorem sinc_pi : sinc π = 0 := by
  rw [sinc_of_ne_zero pi_ne_zero, sin_pi, zero_div]

/-- Boundary evaluation `sinc (-π) = 0`. -/
@[grind =]
theorem sinc_neg_pi : sinc (-π) = 0 := by
  simp

/-- Half-period evaluation `sinc (π / 2) = 2 / π`. -/
theorem sinc_pi_div_two : sinc (π / 2) = 2 / π := by
  rw [sinc_of_ne_zero pi_div_two_pos.ne', sin_pi_div_two, one_div_div]

/-- On `[-π, π]`, `|sinc x| = sinc x`. -/
theorem abs_sinc_eq_sinc_of_abs_le_pi {x : ℝ} (hx : |x| ≤ π) : |sinc x| = sinc x :=
  abs_of_nonneg (sinc_nonneg hx)

private lemma mul_cos_sub_sin_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    x * cos x - sin x < 0 := by
  let g : ℝ → ℝ := fun t ↦ t * cos t - sin t
  have hcont : ContinuousOn g (Set.Icc 0 π) := by fun_prop
  have hderiv : ∀ t ∈ interior (Set.Icc 0 π), deriv g t < 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have hgt : HasDerivAt g (-t * sin t) t := by
      convert ((hasDerivAt_id' t).mul (hasDerivAt_cos t)).sub (hasDerivAt_sin t) using 1
      ring
    rw [hgt.deriv]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht.1) (sin_pos_of_mem_Ioo ht)
  have hanti : StrictAntiOn g (Set.Icc 0 π) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 π) hcont hderiv
  have h0 : g x < g 0 := hanti (left_mem_Icc.mpr pi_pos.le) ⟨hx.1.le, hx.2.le⟩ hx.1
  simpa [g] using h0

/-- On `(0, π)`, the derivative of `Real.sinc` is strictly negative. -/
theorem deriv_sinc_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 π) : deriv sinc x < 0 := by
  rw [(hasDerivAt_sinc_of_ne_zero hx.1.ne').deriv,
    show cos x / x - sin x / x ^ 2 = (x * cos x - sin x) / x ^ 2 by
      have hx0 : x ≠ 0 := hx.1.ne'
      field_simp]
  exact div_neg_of_neg_of_pos (mul_cos_sub_sin_neg_of_mem_Ioo hx) (sq_pos_of_pos hx.1)

/-- `Real.sinc` is strictly decreasing on `[0, π]`. -/
theorem strictAntiOn_sinc_Icc : StrictAntiOn sinc (Set.Icc 0 π) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 π) continuous_sinc.continuousOn
    fun _ hx ↦ deriv_sinc_neg_of_mem_Ioo (by rwa [interior_Icc] at hx)

/-- `Real.sinc` is antitone on `[0, π]`. -/
theorem antitoneOn_sinc_Icc : AntitoneOn sinc (Set.Icc 0 π) :=
  strictAntiOn_sinc_Icc.antitoneOn

/-- `Real.sinc` is strictly increasing on `[-π, 0]`. -/
theorem strictMonoOn_sinc_neg_Icc : StrictMonoOn sinc (Set.Icc (-π) 0) := by
  intro x hx y hy hxy
  rw [← sinc_neg x, ← sinc_neg y]
  exact strictAntiOn_sinc_Icc ⟨neg_nonneg.mpr hy.2, neg_le.mpr hy.1⟩
    ⟨neg_nonneg.mpr hx.2, neg_le.mpr hx.1⟩ (neg_lt_neg hxy)

/-- `Real.sinc` is monotone on `[-π, 0]`. -/
theorem monotoneOn_sinc_neg_Icc : MonotoneOn sinc (Set.Icc (-π) 0) :=
  strictMonoOn_sinc_neg_Icc.monotoneOn

/-- Radial strict comparison on `[-π, π]`: `|x| < |y| ≤ π` implies `sinc y < sinc x`. -/
theorem sinc_lt_sinc_of_abs_lt {x y : ℝ} (hxy : |x| < |y|) (hy : |y| ≤ π) :
    sinc y < sinc x := by
  rw [← sinc_abs x, ← sinc_abs y]
  exact strictAntiOn_sinc_Icc ⟨abs_nonneg x, hxy.le.trans hy⟩ ⟨abs_nonneg y, hy⟩ hxy

/-- Radial comparison on `[-π, π]`: `|x| ≤ |y| ≤ π` implies `sinc y ≤ sinc x`. -/
theorem sinc_le_sinc_of_abs_le {x y : ℝ} (hxy : |x| ≤ |y|) (hy : |y| ≤ π) :
    sinc y ≤ sinc x := by
  rw [← sinc_abs x, ← sinc_abs y]
  exact antitoneOn_sinc_Icc ⟨abs_nonneg x, hxy.trans hy⟩ ⟨abs_nonneg y, hy⟩ hxy

/-- Cone lower bound `sinc (π - 2 * δ) ≤ sinc x` for `0 ≤ δ ≤ π / 2` and `|x| ≤ π - 2 * δ`. -/
theorem sinc_pi_sub_two_mul_le_sinc {δ x : ℝ} (hδ₀ : 0 ≤ δ) (hδpi : δ ≤ π / 2)
    (hx : |x| ≤ π - 2 * δ) : sinc (π - 2 * δ) ≤ sinc x := by
  have hnonneg : 0 ≤ π - 2 * δ := by linarith only [hδpi]
  have hle_pi : π - 2 * δ ≤ π := by linarith only [hδ₀]
  exact sinc_le_sinc_of_abs_le (by rwa [abs_of_nonneg hnonneg]) (by rwa [abs_of_nonneg hnonneg])

/-- Strict positivity `0 < sinc (π - 2 * δ)` for `0 < δ ≤ π / 2`. -/
theorem sinc_pi_sub_two_mul_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδpi : δ ≤ π / 2) :
    0 < sinc (π - 2 * δ) := by
  have hnonneg : 0 ≤ π - 2 * δ := by linarith only [hδpi]
  have hlt_pi : π - 2 * δ < π := by linarith only [hδ₀]
  exact sinc_pos (by rwa [abs_of_nonneg hnonneg])

/-- Strict upper bound `sinc (π - 2 * δ) < 1` for `0 ≤ δ < π / 2`. -/
theorem sinc_pi_sub_two_mul_lt_one {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδpi : δ < π / 2) :
    sinc (π - 2 * δ) < 1 := by
  have hpos : 0 < π - 2 * δ := by linarith only [hδpi]
  have hle_pi : π - 2 * δ ≤ π := by linarith only [hδ₀]
  simpa using sinc_lt_sinc_of_abs_lt (x := 0) (y := π - 2 * δ)
    (by rw [abs_zero, abs_of_pos hpos]; exact hpos) (by rwa [abs_of_pos hpos])

/-- Bilinear cone lower bound `sinc (π - 2 * δ) ≤ sinc (θ₁ - s * θ₂)` for `0 ≤ δ ≤ π / 2`,
`|θ₁| ≤ π / 2 - δ`, `|θ₂| ≤ π / 2 - δ`, and `|s| ≤ 1`. -/
theorem sinc_pi_sub_two_mul_le_sinc_sub_mul {δ θ₁ θ₂ s : ℝ} (hδ₀ : 0 ≤ δ) (hδpi : δ ≤ π / 2)
    (h₁ : |θ₁| ≤ π / 2 - δ) (h₂ : |θ₂| ≤ π / 2 - δ) (hs : |s| ≤ 1) :
    sinc (π - 2 * δ) ≤ sinc (θ₁ - s * θ₂) := by
  have h_abs : |θ₁ - s * θ₂| ≤ π - 2 * δ := by
    have hmul : |s * θ₂| ≤ |θ₂| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg θ₂) hs
    calc
      |θ₁ - s * θ₂| ≤ |θ₁| + |s * θ₂| := abs_sub θ₁ (s * θ₂)
      _ ≤ |θ₁| + |θ₂| := add_le_add_right hmul |θ₁|
      _ ≤ (π / 2 - δ) + (π / 2 - δ) := add_le_add h₁ h₂
      _ = π - 2 * δ := by ring
  exact sinc_pi_sub_two_mul_le_sinc hδ₀ hδpi h_abs

/-- Nondegenerate quotient expression `sin (π - 2 * δ) / (π - 2 * δ) = sinc (π - 2 * δ)`
for `δ < π / 2`. -/
theorem sin_pi_sub_two_mul_div_eq_sinc {δ : ℝ} (hδpi : δ < π / 2) :
    sin (π - 2 * δ) / (π - 2 * δ) = sinc (π - 2 * δ) :=
  (sinc_of_ne_zero (by linarith only [hδpi] : π - 2 * δ ≠ 0)).symm

/-- Non-tautology witness: `sinc 1 < 1`. -/
theorem sinc_one_lt_one : sinc 1 < 1 :=
  sinc_lt_one one_ne_zero

/-- Sign-change witness beyond `π`: `sinc (3 * π / 2) < 0`. -/
theorem sinc_three_pi_div_two_neg : sinc (3 * π / 2) < 0 := by
  have hne : 3 * π / 2 ≠ 0 := by positivity [pi_pos]
  rw [sinc_of_ne_zero hne, show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity [pi_pos])

/-- Sharpness witness beyond `[0, π]`: `sinc (3 * π / 2) < sinc (2 * π)`. -/
theorem sinc_three_pi_div_two_lt_sinc_two_pi : sinc (3 * π / 2) < sinc (2 * π) := by
  have htwo : sinc (2 * π) = 0 := by
    rw [sinc_of_ne_zero two_pi_pos.ne', sin_two_pi, zero_div]
  rw [htwo]
  exact sinc_three_pi_div_two_neg

end Real
